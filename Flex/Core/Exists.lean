import Lean

open Lean Meta Elab Tactic

/-! # ∃-prefix helpers
Open a goal's head `∃`-chain as fvars, rebuild one, and read a κ's argument types. -/

/-- Peel ∃-binders, opening each with a fresh fvar. CPS so fvars stay
    in scope while `k` runs. Returns `(name, type, fvar)` per binder. -/
partial def withPeeledExists (e : Expr)
    (acc : Array (Name × Expr × Expr))
    (k : Array (Name × Expr × Expr) → Expr → TacticM Unit) :
    TacticM Unit := do
  let e ← whnf e
  if e.isAppOfArity ``Exists 2 then
    let α    := e.getArg! 0
    let pred := e.getArg! 1
    if pred.isLambda then
      withLocalDeclD pred.bindingName! α fun fvar =>
        withPeeledExists (pred.bindingBody!.instantiate1 fvar)
          (acc.push (pred.bindingName!, α, fvar)) k
    else k acc e
  else k acc e

/-- Build `∃ x₀ : T₀, ∃ x₁ : T₁, …, body` by abstracting `fvar` out of
    `body` for each binder, innermost first. -/
def mkExistsChain (binders : Array (Name × Expr × Expr))
    (body : Expr) : MetaM Expr := do
  let mut result := body
  for i in (List.range binders.size).reverse do
    let (_, _, fvar) := binders[i]!
    let pred ← mkLambdaFVars #[fvar] result
    result ← mkAppM ``Exists #[pred]
  return result

/-- Nav a curried function type `T₁ → T₂ → … → Tₙ → Sort` and return
    the parameter types `[T₁, …, Tₙ]`. -/
partial def collectArrowTypes (ty : Expr) : MetaM (List Expr) := do
  let ty ← whnf ty
  if ty.isForall then
    let dom := ty.bindingDomain!
    let rest ← collectArrowTypes ty.bindingBody!
    return dom :: rest
  else return []
