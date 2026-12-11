import Flex.Core
import Flex.Fusion.Graph

open Lean Meta

/-- Collect ALL κ-applications in `e`, returning a list of their argument arrays.
    Skips into inner binders without instantiating, so args may contain loose bvars.
    The caller should filter for args matching intended free variables. -/
partial def collectKAppArgs (κ : KVar) (e : Expr) : List (Array Expr) :=
  -- Only record FULL applications (args count == κ arity). Partial-application
  -- sub-expressions (e.g., `k0 a` inside `k0 a b c d`) also satisfy
  -- `getAppFn.isMVar == κ.mvarId`, but they have fewer args and corrupt
  -- `findOuterBinderToParam`'s universal-position intersection.
  let hit : List (Array Expr) :=
    if e.getAppFn.isMVar && e.getAppFn.mvarId! == κ.mvarId
       && e.getAppArgs.size == κ.params.length then [e.getAppArgs]
    else []
  let rec childArgs (e : Expr) : List (Array Expr) :=
    collectKAppArgs κ e
  let childHits : List (Array Expr) :=
    match e with
    | .app f a         => childArgs f ++ childArgs a
    | .forallE _ d b _ => childArgs d ++ childArgs b
    | .lam _ d b _     => childArgs d ++ childArgs b
    | .letE _ t v b _  => childArgs t ++ childArgs v ++ childArgs b
    | .mdata _ e'      => childArgs e'
    | .proj _ _ e'     => childArgs e'
    | _                => []
  hit ++ childHits

/-- Find a κ-param position that `binderFvar` *consistently* fills across all
    κ-applications in `body`.

    For each κ-app, collect the set of positions where `binderFvar` appears.
    Then the **universal positions** are those present in *every* κ-app's set.
    If any universal position exists, return the smallest. Otherwise, fall back
    to the last bare occurrence across all calls (legacy compatibility with the
    pre-mvar-migration `resolveScopeParam`).

    This tolerates binders that appear at multiple positions within a single
    κ-app (common in FluxRS-generated VCs where the same value is passed both
    as a base param and as a `.elems`/`.len` accessor target). The fallback is
    restricted to that single-κ-app case: with several κ-apps (e.g. a
    hypothesis-position use of κ alongside its actual defining/head-position
    clause), an outer binder can legitimately fill a slot at one occurrence
    and be absent — or differ — at another (the defining clause may use a
    *different* outer variable, like a loop's "next" state, at the same
    position). Folding the binder there is unsound: it silently rewrites that
    *other* occurrence's variable wherever it appears in σ̂ (including inside
    embedded guards unrelated to κ's own args), producing an ill-typed proof
    that only the kernel catches. So with multiple κ-apps, "no universal
    position" must leave the binder unfolded (`none`), not guess. -/
def findOuterBinderToParam (κ : KVar) (binderFvar : FVarId) (body : Expr) : Option Nat :=
  let kArgsList := collectKAppArgs κ body
  let perCall : List (List Nat) := kArgsList.map fun args =>
    (List.range args.size).filter fun i => args[i]! == .fvar binderFvar
  let universal : List Nat :=
    match perCall with
    | []           => []
    | first :: rest => first.filter fun i => rest.all (·.contains i)
  match universal with
  | i :: _ => some i
  | []     =>
    match perCall with
    | [single] =>
      -- Single κ-app: fall back to its last bare occurrence (legacy behavior).
      single.foldl (fun _ i => some i) (none : Option Nat)
    | _ =>
      -- Multiple κ-apps disagreeing: unsound to guess — leave unfolded.
      none

/-- Struct-projection analog of `findOuterBinderToParam`. When a struct-typed
    scope binder `x` reaches κ only through projections (`Foo.field x`), `x`
    itself never appears as a κ-argument, so `findOuterBinderToParam` returns
    `none` and the descent stalls at `x` (leaking `x` plus every binder below
    it as `∃`). This finds the `(projExpr, slot)` pairs where a projection of
    `x` fills a slot in EVERY κ-app, so those projections fold to κ-params and
    `x` can be dropped.

    A slot qualifies iff every κ-app carries the *same* expression there and
    that expression is an application whose final argument is exactly `.fvar x`
    (e.g. `@Foo.field _ _ x`). Returns `[]` when no projection is universal. -/
def findOuterBinderProjFolds (κ : KVar) (binderFvar : FVarId) (body : Expr) :
    List (Expr × Nat) :=
  let kArgsList := collectKAppArgs κ body
  match kArgsList with
  | []         => []
  | first :: _ =>
    (List.range first.size).filterMap fun i =>
      let argi := first[i]!
      let isProjOfX := argi.isApp && argi.appArg! == .fvar binderFvar
                       && argi.getAppFn.isConst
      if isProjOfX && kArgsList.all (fun args => args[i]? == some argi)
      then some (argi, i) else none

/-- Partition predicates into `(elimVars, cutVars)`. Elimination variables are
ordered so their dependencies are eliminated first. Cut variables remain unknown;
removing them from the dependency graph makes the remaining graph acyclic. -/
def exprPartitionKVars (e : Expr) : KM (List KVar × List KVar) := do
  let allKs := (← exprKVarsOrdered e).eraseDups
  let deps  ← exprDeps e
  return classifyKVars allKs deps
