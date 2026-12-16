import Lean
import Flex.PA.Qualifier

open Lean Meta

register_option flex.qualifierSelf : Nat := {
  defValue := 0
  descr := "Bind a qualifier's first parameter only to one of the first N κ parameters, \
    as liquid-fixpoint does with `:self N`; zero allows any κ parameter."
}

/-- Collect the qualifier's parameter types. -/
private partial def qualifParamTypes (ty : Expr) : List Expr :=
  if ty.isForall then ty.bindingDomain! :: qualifParamTypes ty.bindingBody!
  else []

/-- Visit compatible assignments without repeating slots. The callback returns
    `false` to stop; assignments are visited in slot order.

    `slotVals[i]` is the expression slot `i` stands for (a κ's placeholder `zᵢ`), which the
    types of later slots may mention. A qualifier parameter whose type mentions an earlier one,
    `fun (q0 : Int) (q1 : Array (BitVec q0.toNat)) => …`, is matched after substituting the
    value of the slot chosen for that earlier parameter; without `slotVals` such a qualifier
    has no instance. The slot types' free variables must be in the local context. -/
def foldQualifierInstances {α} (q : Expr) (kvarParamTypes : List Expr)
    (init : α) (visit : α → List Nat → MetaM (α × Bool)) (slotVals : Array Expr := #[]) :
    MetaM α := do
  let qTy ← inferType q
  let paramTypes := qualifParamTypes qTy
  let slots := kvarParamTypes.toArray
  if paramTypes.length > slots.size then return init
  let self := flex.qualifierSelf.get (← getOptions)
  let compatible (j : Nat) (ty : Expr) : MetaM (Array Nat) := do
    let mut out := #[]
    for i in [:slots.size] do
      if j == 0 && self != 0 && i >= self then continue
      if ← isDefEq ty slots[i]! then
        out := out.push i
    return out
  -- Parameters whose types mention no earlier one: their choices do not depend on the path.
  let static ← paramTypes.toArray.mapIdxM fun j ty => do
    if ty.hasLooseBVars then return none else return some (← compatible j ty)
  let rec go (j : Nat) (ty : Expr) (selected : List Nat) (state : α) : MetaM (α × Bool) := do
    if h : paramTypes.length ≤ j then return ← visit state selected.reverse
    let dom := ty.bindingDomain!
    let choices ← match static[j]! with
      | some cs => pure cs
      | none => if dom.hasLooseBVars then pure #[] else compatible j dom
    let mut state := state
    for slot in choices do
      if selected.contains slot then continue
      let body := ty.bindingBody!
      let body ← if !body.hasLooseBVar 0 then pure (body.lowerLooseBVars 1 1)
        else if h : slot < slotVals.size then pure (body.instantiate1 slotVals[slot])
        else continue
      let (next, keepGoing) ← go (j + 1) body (slot :: selected) state
      state := next
      unless keepGoing do return (state, false)
    return (state, true)
  termination_by paramTypes.length - j
  return (← go 0 qTy [] init).1

/-- Instantiate `q` over compatible, distinct κ slots, up to the optional limit. -/
def instantiateQualifier
    (q : Expr) (kvarParamTypes : List Expr)
    (maxCandidates : Option Nat := none) (slotVals : Array Expr := #[])
    : MetaM (Array (Expr × List Nat)) := do
  if maxCandidates == some 0 then return #[]
  foldQualifierInstances q kvarParamTypes #[] (slotVals := slotVals) fun out slots => do
    let out := out.push (q, slots)
    return (out, !maxCandidates.any (out.size >= ·))
