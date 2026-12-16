import Lean

open Lean List

/-!
  # Refinement variables KVars

  κ of shape κ(x₁, ..., xₙ)
-/
structure KVar where
  name       : Name       -- κ
  params     : List Name  -- x₁, ..., xₙ (canonical param names)
  paramTypes : List Expr  -- types of each param (e.g. [Int, Int] or [BitVec 32])
  mvarId     : MVarId     -- actual FVarId from peeling ∃
deriving BEq, Repr, Inhabited

instance : Hashable KVar where
  hash k := hash k.name

/-!
  # Dependent parameter sorts

  `paramTypes[i]` is stated over the canonical placeholders of the earlier parameters: for
  `κ : (a : Array Int) → Fin a.size → Prop` it is `[Array Int, Fin z0.size]`, where `z0` is the
  placeholder fvar `.fvar ⟨z0⟩` that solutions use for κ's first parameter.
-/

/-- The placeholder fvar that stands for κ's `i`-th parameter inside a solution. -/
def KVar.param (κ : KVar) (i : Nat) : Expr := .fvar ⟨κ.params[i]!⟩

/-- The earlier parameters whose placeholders occur in the type of the `i`-th one. -/
def KVar.typeDeps (κ : KVar) (i : Nat) : List Nat :=
  (List.range i).filter fun j => κ.paramTypes[i]!.containsFVar ⟨κ.params[j]!⟩

/-- Whether some parameter type mentions an earlier parameter. -/
def KVar.isDependent (κ : KVar) : Bool :=
  (List.range κ.paramTypes.length).any fun i => !(κ.typeDeps i).isEmpty

open Lean Meta in
/-- Whether a clause binder of type `dom` may stand for κ's `i`-th parameter (one-point rule).
`folded` maps expressions of the current context to the parameter slots they stand for; they
are replaced by the placeholders once the solution is built. The type of slot `i`, with the
earlier placeholders read through `folded`, must be `dom`. A non-dependent κ always may. -/
def KVar.canFold (κ : KVar) (folded : Array (Expr × Nat)) (i : Nat) (dom : Expr) :
    MetaM Bool := do
  unless κ.isDependent do return true
  if folded.any (·.2 == i) then return false
  let deps := κ.typeDeps i
  let some stand := deps.mapM (fun j => (folded.find? (·.2 == j)).map (·.1)) | return false
  let expected := κ.paramTypes[i]!.replaceFVars (deps.map κ.param).toArray stand.toArray
  withNewMCtxDepth (isDefEq dom expected)

open Lean Meta in
/-- The equation `zᵢ = aᵢ` for the `i`-th argument of a κ-application `κ args`. When the type
of slot `i` depends on an earlier slot `j` whose argument is not folded into `zⱼ` (see
`KVar.canFold`), `zᵢ` and `aᵢ` have different types and the equation is a `HEq`. -/
def KVar.argEq (κ : KVar) (folded : Array (Expr × Nat)) (args : Array Expr) (i : Nat) :
    MetaM Expr := do
  let ty := κ.paramTypes[i]!
  let deps := κ.typeDeps i
  if deps.isEmpty then
    return mkApp3 (mkConst ``Eq [← getLevel ty]) ty (κ.param i) args[i]!
  -- Well-typedness of `κ args` makes this the type of `aᵢ`.
  let argTy := ty.replaceFVars (deps.map κ.param).toArray (deps.map (args[·]!)).toArray
  let u ← getLevel argTy
  if deps.all fun j => folded.contains (args[j]!, j) then
    -- Folding turns `argTy` into `ty`.
    return mkApp3 (mkConst ``Eq [u]) argTy (κ.param i) args[i]!
  return mkApp4 (mkConst ``HEq [u]) ty (κ.param i) argTy args[i]!

/-- Canonical parameter names `z0, …, z(n-1)` of an `n`-ary κ. -/
def kappaParamNames (n : Nat) : List Name :=
  (List.range n).map fun i => Name.mkSimple s!"z{i}"

open Lean Meta in
/-- Parameter types of a κ signature, e.g. `Int → Int → Prop ↦ [Int, Int]`, after `whnf` at each
    arrow. A dependent sort is stated over the canonical placeholders of the earlier parameters:
    `(a : Array Int) → Fin a.size → Prop ↦ [Array Int, Fin z0.size]`, never with a loose bound
    variable, which the binders of a solution would capture. -/
def kappaParamTypes (ty : Expr) : MetaM (List Expr) :=
  forallTelescopeReducing ty fun xs _ => do
    let zs := (kappaParamNames xs.size).toArray.map fun z => mkFVar ⟨z⟩
    let types ← xs.mapM inferType
    return (types.mapIdx fun i t => t.replaceFVars (xs.extract 0 i) (zs.extract 0 i)).toList

open Lean Meta in
/-- Run `k` with κ's placeholders `z0 …` declared at their types, so that its parameter types,
stated over them, can be inferred and compared. -/
def KVar.withParamDecls {α} (κ : KVar) (k : MetaM α) : MetaM α := do
  let lctx := (κ.params.zip κ.paramTypes).foldl (init := ← getLCtx) fun lctx (z, ty) =>
    if lctx.contains ⟨z⟩ then lctx else lctx.mkLocalDecl ⟨z⟩ z ty
  withLCtx lctx (← getLocalInstances) k
