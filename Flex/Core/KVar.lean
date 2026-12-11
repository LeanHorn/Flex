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
