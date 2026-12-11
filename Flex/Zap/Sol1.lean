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

mutual

/-- The solution of `κ` in `e` and whether `κ` occurs
  in `e` (syntactically, before `whnf`).
-/
private partial def solve (κ : KVar) (e : Expr) : KM (Expr × Bool) := do
  if let some (l, r) := e.and? then
    -- Both sides are solved before the κ-free one is known; a failure in a dropped side is
    -- ignored, as it was never visited before.
    let left    ← attempt κ l
    let right   ← attempt κ r

    let hasLeft   :=
      match left  with
        | .ok (_, h) => h
        | .error _   => l.containsMVar κ.mvarId
    let hasRight  :=
      match right with
        | .ok (_, h)  => h
        | .error _    => r.containsMVar κ.mvarId

    let pick (result : Except Exception (Expr × Bool)) (dropped : Bool) : KM Expr :=
      if dropped then return mkConst ``False else match result with
        | .ok (solution, _) => return solution
        | .error error => throw error
    let solLeft ← pick left (hasRight && !hasLeft)
    let solRight ← pick right (hasLeft && !hasRight)
    return (mkApp2 (mkConst ``Or) solLeft solRight, hasLeft || hasRight)
  else if e.isForall then
    let name := e.bindingName!
    let dom := e.bindingDomain!
    let domSort ← (inferType dom >>= whnf : MetaM Expr)
    if domSort.isProp then
      return ← withLocalDeclD name dom fun pfvar => do
        let (inner, h) ← exposed κ (e.bindingBody!.instantiate1 pfvar)
        return (mkApp2 (mkConst ``And) dom inner, dom.containsMVar κ.mvarId || h)
    else
      return ← withLocalDeclD name dom fun fvar => do
        let raw := e.bindingBody!.instantiate1 fvar
        let body ← whnf raw
        let (conjunct, h) ← do
          if body.isForall then
            let p := body.bindingDomain!
            let pSort ← (inferType p >>= whnf : MetaM Expr)
            if pSort.isProp then
              withLocalDeclD body.bindingName! p fun pfvar => do
                let (inner, h) ← solve κ (body.bindingBody!.instantiate1 pfvar)
                pure (mkApp2 (mkConst ``And) p inner, p.containsMVar κ.mvarId || h)
            else
              solve κ body
          else
            solve κ body
        let h := if body == raw then h else raw.containsMVar κ.mvarId
        let lam := Expr.lam name dom (conjunct.abstract #[fvar]) .default
        return (mkApp2 (mkConst ``Exists [← getLevel dom]) dom lam, dom.containsMVar κ.mvarId || h)
  else if e.getAppFn.isMVar && e.getAppFn.mvarId! == κ.mvarId then
    let args := e.getAppArgs.toList
    -- `Eq`'s level is `ty`'s; a dependent `ty` (loose bvars) is measured through `ai` instead.
    let eqs ← (κ.params.zip (args.zip κ.paramTypes)).mapM fun (pi, (ai, ty)) => do
      let lvl ← getLevel (← if ty.hasLooseBVars then inferType ai else pure ty)
      return mkApp3 (mkConst ``Eq [lvl]) ty (.fvar (FVarId.mk pi)) ai
    let solution := match eqs with
      | []      => mkConst ``True
      | [eq]    => eq
      | eq :: rest => rest.foldl (mkApp2 (mkConst ``And)) eq
    return (solution, true)
  else
    return (mkConst ``False, e.containsMVar κ.mvarId)

/-- Solve the body after `whnf`; occurrence is that of the body before `whnf`. -/
private partial def exposed (κ : KVar) (raw : Expr) : KM (Expr × Bool) := do
  let body ← whnf raw
  let (solution, h) ← solve κ body
  return (solution, if body == raw then h else raw.containsMVar κ.mvarId)

private partial def attempt (κ : KVar) (e : Expr) : KM (Except Exception (Expr × Bool)) := do
  try
    return .ok (← solve κ e)
  catch error =>
    if error.isInterrupt || error.isRuntime then throw error
    return .error error

end

/--
  Structure-preserving solution of `κ` in `e`
-/
def exprSol1Pres (κ : KVar) (e : Expr) : KM Expr :=
  Prod.fst <$> solve κ e
