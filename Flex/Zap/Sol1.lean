import Lean
import Flex.Core
import Flex.Zap.Strip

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
so `∧` does not re-scan its children.

For a κ with dependent argument sorts (`KVar.isDependent`), a `∀ x` binder that fills
slot `i` of every κ-application below it stands for `zᵢ` (one-point rule): `folded` records
it, and its occurrences in the solution become `zᵢ`, so the equations of later slots, whose
types are stated over `zᵢ`, are well-typed. A slot whose dependency is not folded gets a
`HEq` (`KVar.argEq`). -/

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

/-- `κ a₁ … aₙ` ↦ `z₁ = a₁ ∧ … ∧ zₙ = aₙ` (`True` when `n = 0`); see `KVar.argEq`. -/
private def kappaEqs (κ : KVar) (folded : Array (Expr × Nat)) (args : Array Expr) :
    MetaM Expr := do
  let eqs ← (List.range (min args.size κ.params.length)).mapM (κ.argEq folded args ·)
  return match eqs with
    | []         => mkConst ``True
    | eq :: rest => rest.foldl mkAnd eq

/-- The slot that the binder `x : dom` stands for, if any (see the module documentation). -/
private def foldSlot (κ : KVar) (folded : Array (Expr × Nat)) (x dom body : Expr) :
    MetaM (Option Nat) := do
  unless κ.isDependent do return none
  let some i := findOuterBinderToParam κ x.fvarId! body | return none
  return if ← κ.canFold folded i dom then some i else none

mutual

/-- Solve the body after `whnf`; occurrence is that of the body before `whnf`. -/
private partial def exposed (κ : KVar) (folded : Array (Expr × Nat)) (raw : Expr) : KM (Expr × Bool) := do
  let body ← whnf raw
  let (solution, h) ← solve κ folded body
  return (solution, if body == raw then h else raw.containsMVar κ.mvarId)

/-- `solve κ e`, returning a failure as `.error` instead of throwing.
  Interrupts and runtime errors are rethrown. -/
private partial def attempt (κ : KVar) (folded : Array (Expr × Nat)) (e : Expr) : KM (Except Exception (Expr × Bool)) := do
  try
    return .ok (← solve κ folded e)
  catch error =>
    if error.isInterrupt || error.isRuntime then throw error
    return .error error

/-- `a ∧ b` ↦ `sol a ∨ sol b`. A κ-free side becomes `False` when the other side has κ. -/
private partial def solveAnd (κ : KVar) (folded : Array (Expr × Nat)) (l r : Expr) : KM (Expr × Bool) := do

  let (left, right)       := (← attempt κ folded l, ← attempt κ folded r)
  let (hasLeft, hasRight) := (occursIn κ l left, occursIn κ r right)

  let solLeft   ← pick left  (hasRight && !hasLeft)
  let solRight  ← pick right (hasLeft && !hasRight)

  return (mkOr solLeft solRight, hasLeft || hasRight)

/-- `p → b` ↦ `p ∧ sol b`, solving `b` with `sol`; `∃ h : p, sol b` when `sol b` uses the
proof `h` (a κ-argument `⟨n, h⟩`), which `p ∧ …` would leave free. -/
private partial def solveGuard (κ : KVar) (e : Expr) (sol : Expr → KM (Expr × Bool)) :
    KM (Expr × Bool) := do
  let p := e.bindingDomain!
  withLocalDeclD e.bindingName! p fun h => do
    let (inner, has) ← sol (e.bindingBody!.instantiate1 h)
    let sol := if inner.containsFVar h.fvarId! then
        mkApp2 (mkConst ``Exists [Level.zero]) p (.lam e.bindingName! p (inner.abstract #[h]) .default)
      else mkAnd p inner
    return (sol, p.containsMVar κ.mvarId || has)

/-- `∀ x, b` ↦ `∃ x, sol b`. A guard right under `x` keeps its body as is (no `whnf`). -/
private partial def solveForall (κ : KVar) (folded : Array (Expr × Nat)) (e : Expr) : KM (Expr × Bool) := do
  let dom := e.bindingDomain!
  withLocalDeclD e.bindingName! dom fun x => do
    let raw := e.bindingBody!.instantiate1 x
    let slot ← foldSlot κ folded x dom raw
    let folded := match slot with | some i => folded.push (x, i) | none => folded
    let body ← whnf raw
    let (inner, has) ← if (← isGuard body) then solveGuard κ body (solve κ folded)
      else solve κ folded body
    let has := if body == raw then has else raw.containsMVar κ.mvarId
    -- A folded binder's `∃` stays, unused, so `nav` still meets one `∃` per binder.
    let inner := match slot with | some i => inner.replaceFVar x (κ.param i) | none => inner
    return (← mkExistsOver e.bindingName! dom x inner, dom.containsMVar κ.mvarId || has)

/--
  The solution of `κ` in `e` and whether `κ` occurs
  in `e` (syntactically, before `whnf`).
-/
private partial def solve (κ : KVar) (folded : Array (Expr × Nat)) (e : Expr) : KM (Expr × Bool) := do
  -- Case: c₁ ∧ c₂
  if let some (l, r) := e.and? then solveAnd κ folded l r
  -- Case: p → q
  else if (← isGuard e) then solveGuard κ e (exposed κ folded)
  -- Case: ∀ x, b
  else if e.isForall then solveForall κ folded e
  -- Case: κ a₁ … aₙ
  else if e.getAppFn == .mvar κ.mvarId then return (← kappaEqs κ folded e.getAppArgs, true)
  else return (mkConst ``False, e.containsMVar κ.mvarId)

end

/-- Structure-preserving solution of `κ` in `e`. `folded` lists the expressions that the
caller replaces by κ's parameters afterwards. -/
def exprSol1Pres (κ : KVar) (e : Expr) (folded : Array (Expr × Nat) := #[]) : KM Expr :=
  Prod.fst <$> solve κ folded e
