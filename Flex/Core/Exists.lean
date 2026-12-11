import Lean

open Lean Meta Elab Tactic

/-! # ∃-prefix helpers
Open a goal's head `∃`-chain as fvars, rebuild one, and read a κ's argument types. -/

/-- `MetaM` core of `withPeeledExists`. -/
private partial def withPeeledExistsImp (e : Expr) (acc : Array (Name × Expr × Expr))
    (k : Array (Name × Expr × Expr) → Expr → MetaM α) : MetaM α := do
  let e ← whnf e
  if e.isAppOfArity ``Exists 2 then
    let α    := e.getArg! 0
    let pred := e.getArg! 1
    if pred.isLambda then
      return ← withLocalDeclD pred.bindingName! α fun fvar =>
        withPeeledExistsImp (pred.bindingBody!.instantiate1 fvar)
          (acc.push (pred.bindingName!, α, fvar)) k
  k acc e

/-- Peel ∃-binders, opening each with a fresh fvar. CPS so fvars stay
    in scope while `k` runs. Returns `(name, type, fvar)` per binder.
    Works in any monad above `MetaM` (`MetaM`, `KM`, `TacticM`, …). -/
def withPeeledExists [MonadControlT MetaM m] [Monad m] (e : Expr)
    (acc : Array (Name × Expr × Expr))
    (k : Array (Name × Expr × Expr) → Expr → m α) : m α :=
  map2MetaM (fun k => withPeeledExistsImp e acc k) k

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

/-- A proof of the `∃`-chain `type` with witnesses `κs` and body proof `p`. -/
def introExists (type : Expr) (κs : List Expr) (p : Expr) : MetaM Expr := do
  match κs with
  | [] => return p
  | κ :: rest =>
    let type ← whnf type
    let pred := type.appArg!
    mkAppOptM ``Exists.intro
      #[type.appFn!.appArg!, pred, κ, ← introExists (pred.beta #[κ]) rest p]
