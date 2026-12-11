import Flex

/-!
  # UX walkthrough — one constraint, every tactic

  This file demonstrates the solver's tactic surface on a *single* refinement
  constraint, showing exactly what each tactic does to the goal. It is meant to
  be read top-to-bottom as a figure: the same `Prop` flows through every stage.

  The constraint `ex` packs both shapes the solver distinguishes:

    * `κseed` — **acyclic**: produced from `x`, consumed once by `κinv`.
                Solved by *zap* (Cosman–Jhala elimination).
    * `κinv`  — **cyclic**: has a self-loop (`κinv i → κinv (i-1)`).
                Solved by *predicate abstraction* (Houdini).

  Pipeline:  `zap` (acyclic) → `fix` (cyclic).  `flex` is all of it at once.
-/

-- Qualifier bank for predicate abstraction: the atoms PA may conjoin per κ.
@[qualif] def q_gez (v : Int) : Prop := 0 ≤ v

/-- The running example. `κseed` is acyclic, `κinv` is cyclic.
    A solution: `κseed ν x := ν = x`, `κinv ν x := 0 ≤ ν`. -/
def ex : Prop :=
  ∃ κseed : Int → Int → Prop,
  ∃ κinv  : Int → Int → Prop,
    ∀ x : Int, 0 ≤ x →
      (∀ ν : Int, ν = x → κseed ν x)                  -- seed:  κseed ⊒ {ν = x}
    ∧ (∀ v : Int, κseed v x → κinv v x)               -- entry: κseed ⊑ κinv
    ∧ (∀ i : Int, κinv i x ∧ 1 ≤ i →
        ∀ ν : Int, ν = i - 1 → κinv ν x)              -- loop:  κinv self-cycle
    ∧ (∀ i : Int, κinv i x → 0 ≤ i)                   -- check: κinv ⊑ {0 ≤ ν}

-- ───────────────────────────────────────────────────────────────────────────
-- 1.  `zap` (= the `elim` step) then `fix`.
--      `zap` eliminates ALL acyclic κ's at once (repeated sol+elim), leaving
--      the cyclic κ's as an existential; `fix` runs predicate abstraction.
-- ───────────────────────────────────────────────────────────────────────────
-- After `zap`:    ⊢ ∃ κinv, P''(κinv)
--   κseed is gone: head occurrences `… → κseed ν x` collapse to `True`, and
--   hypothesis occurrences `κseed v x → …` are replaced by κseed's solution.
-- After `fix`:  PA finds κinv := 0 ≤ ν, discharging everything.
example : ex := by
  unfold ex
  zap
  fix

-- ───────────────────────────────────────────────────────────────────────────
-- 2.  `flex` — zap ⨾ fix fused into one push-button tactic.
-- ───────────────────────────────────────────────────────────────────────────
example : ex := by
  unfold ex
  flex
