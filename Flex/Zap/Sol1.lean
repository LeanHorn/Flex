import Lean
import Flex.Core

open Lean Meta Elab Tactic

/-! # Structure-preserving solution of one κ

`exprSol1Pres κ e` reads a solution for `κ` off the goal `e`
(the paper's `sol₁ ∘ scope′`, Fig. 3):

- `a ∧ b`              ↦ `sol a ∨ sol b`
- `∀ x, b`             ↦ `∃ x, sol b`
- `p → b` (`p : Prop`) ↦ `p ∧ sol b`
- `κ a₁ … aₙ`          ↦ `z₁ = a₁ ∧ … ∧ zₙ = aₙ`
- anything else        ↦ `False`

At `a ∧ b` with κ on one side only, the other side becomes `False`
but the `∨` stays, so the solution's `∨`s line up with the goal's `∧`s
(`nav` depends on this). This allows for preserving the
structure necessary to construct elimination proofs.

Each node is visited once: `solve` also returns whether κ occurs,
so `∧` does not re-scan its children. -/

/-- Takes the attempt result, and returns a bool representing presence of `κ` in `e`.
  If attempt led to failure, then run `e.containsMVar κ.mvarId` instead. -/
private def occursIn (κ : KVar) (e : Expr) : Except Exception (Expr × Bool) → Bool
  | .ok (_, has)  => has
  | .error _      => e.containsMVar κ.mvarId

/-- Take the result and return the solution if the side is not dropped, else `False`.
  A kept side that failed rethrows its error. -/
private def pick (result : Except Exception (Expr × Bool)) (dropped : Bool) : KM Expr :=
  if dropped then return mkConst ``False
  else Prod.fst <$> MonadExcept.ofExcept result

/-- Check if `e` is `p → q` with p : Prop -/
private def isGuard (e : Expr) : MetaM Bool := do
  if e.isForall
    then return (← whnf (← inferType e.bindingDomain!)).isProp
    else return false

/-- Create an existential term `∃ x. b` for the local `x: dom` -/
private def mkExistsOver (name : Name) (dom x b : Expr) : MetaM Expr := do
  return mkApp2 (mkConst ``Exists [← getLevel dom]) dom (.lam name dom (b.abstract #[x]) .default)

/-- `κ a₁ … aₙ` ↦ `z₁ = a₁ ∧ … ∧ zₙ = aₙ` (`True` when `n = 0`). -/
private def kappaEqs (κ : KVar) (args : Array Expr) : MetaM Expr := do
  -- `Eq`'s level is `ty`'s; a dependent `ty` (loose bvars) is measured through `ai` instead.
  let eqs ← (κ.params.zip (args.toList.zip κ.paramTypes)).mapM fun (pi, (ai, ty)) => do
    let lvl ← getLevel (← if ty.hasLooseBVars then inferType ai else pure ty)
    return mkApp3 (mkConst ``Eq [lvl]) ty (.fvar (FVarId.mk pi)) ai
  return match eqs with
    | []         => mkConst ``True
    | eq :: rest => rest.foldl mkAnd eq

mutual

/-- Solve the body after `whnf`; occurrence is that of the body before `whnf`. -/
private partial def exposed (κ : KVar) (raw : Expr) : KM (Expr × Bool) := do
  let body ← whnf raw
  let (solution, h) ← solve κ body
  return (solution, if body == raw then h else raw.containsMVar κ.mvarId)

/-- `solve κ e`, returning a failure as `.error` instead of throwing.
  Interrupts and runtime errors are rethrown. -/
private partial def attempt (κ : KVar) (e : Expr) : KM (Except Exception (Expr × Bool)) := do
  try
    return .ok (← solve κ e)
  catch error =>
    if error.isInterrupt || error.isRuntime then throw error
    return .error error

/-- `a ∧ b` ↦ `sol a ∨ sol b`. A κ-free side becomes `False` when the other side has κ. -/
private partial def solveAnd (κ : KVar) (l r : Expr) : KM (Expr × Bool) := do

  let (left, right)       := (← attempt κ l, ← attempt κ r)
  let (hasLeft, hasRight) := (occursIn κ l left, occursIn κ r right)

  let solLeft   ← pick left  (hasRight && !hasLeft)
  let solRight  ← pick right (hasLeft && !hasRight)

  return (mkOr solLeft solRight, hasLeft || hasRight)

/-- `p → b` ↦ `p ∧ sol b`, solving `b` with `sol`. -/
private partial def solveGuard (κ : KVar) (e : Expr) (sol : Expr → KM (Expr × Bool)) :
    KM (Expr × Bool) := do
  let p := e.bindingDomain!
  withLocalDeclD e.bindingName! p fun h => do
    let (inner, has) ← sol (e.bindingBody!.instantiate1 h)
    return (mkAnd p inner, p.containsMVar κ.mvarId || has)

/-- `∀ x, b` ↦ `∃ x, sol b`. A guard right under `x` keeps its body as is (no `whnf`). -/
private partial def solveForall (κ : KVar) (e : Expr) : KM (Expr × Bool) := do
  let dom := e.bindingDomain!
  withLocalDeclD e.bindingName! dom fun x => do
    let raw := e.bindingBody!.instantiate1 x
    let body ← whnf raw
    let (inner, has) ← if (← isGuard body) then solveGuard κ body (solve κ) else solve κ body
    let has := if body == raw then has else raw.containsMVar κ.mvarId
    return (← mkExistsOver e.bindingName! dom x inner, dom.containsMVar κ.mvarId || has)

/--
  The solution of `κ` in `e` and whether `κ` occurs
  in `e` (syntactically, before `whnf`).
-/
private partial def solve (κ : KVar) (e : Expr) : KM (Expr × Bool) := do
  -- Case: c₁ ∧ c₂
  if let some (l, r) := e.and? then solveAnd κ l r
  -- Case: p → q
  else if (← isGuard e) then solveGuard κ e (exposed κ)
  -- Case: ∀ x, b
  else if e.isForall then solveForall κ e
  -- Case: κ a₁ … aₙ
  else if e.getAppFn == .mvar κ.mvarId then return (← kappaEqs κ e.getAppArgs, true)
  else return (mkConst ``False, e.containsMVar κ.mvarId)

end

/--
  Structure-preserving solution of `κ` in `e`
-/
def exprSol1Pres (κ : KVar) (e : Expr) : KM Expr :=
  Prod.fst <$> solve κ e
