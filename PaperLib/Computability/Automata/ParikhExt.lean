/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Logic.Equiv.Fin.Basic
public import PaperLib.Combinatorics.LatticePolytope.PolyhedralSet
public import PaperLib.Computability.Automata.PiecewiseExcluding

import Mathlib.Algebra.BigOperators.Fin

/-!
# Parikh's Theorem for Finite Automata via Kirchhoff Flows

This module develops Parikh's theorem for deterministic finite automata and regular languages over
finite alphabets `Fin r`, producing **computable** polyhedral descriptions
(`PolyhedralSet.Desc`) of their Parikh images and arbitrary integral linear evaluations.

The combinatorial engine is a directed-multigraph Eulerian trail theorem proved by Hierholzer
cycle splicing: a transition-multiplicity function `f : Fin m × Fin r → ℕ` arises as the run of
a word from state `s` to state `t` if and only if `f` satisfies Kirchhoff flow conservation from
`s` to `t` and every active transition's source state is reachable from `s` along active
transitions.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
and every description constructor (`PaperLib.DFA.flowPolyhedralDesc`,
`PaperLib.DFA.parikhPolyhedralDesc`, `PaperLib.DFA.evalSumPolyhedralDesc`) is computable.

## Main definitions

* `PaperLib.DFA.parikhVector`: letter-multiplicity vector of a word over `Fin r` in `Fin r → ℤ`.
* `PaperLib.DFA.parikhImage`: Parikh image of a language over `Fin r` in `Fin r → ℤ`.
* `PaperLib.DFA.runCounts`: transition-multiplicity vector of a DFA run.
* `PaperLib.DFA.IsFlow`: Kirchhoff flow conservation from start state `s` to target state `t`.
* `PaperLib.DFA.activeEdges`: finite set of transitions with strictly positive multiplicity.
* `PaperLib.DFA.reachableFrom`: computable `m`-step forward reachability closure along active
  transitions.
* `PaperLib.DFA.flowPolyhedralDesc`, `PaperLib.DFA.parikhPolyhedralDesc`,
  `PaperLib.DFA.evalSumPolyhedralDesc`: computable polyhedral descriptions of accepting flows,
  Parikh images, and linear weight evaluations.

## Main results

* `PaperLib.DFA.sum_runCounts_eq_count`, `PaperLib.DFA.runCounts_isFlow`,
  `PaperLib.DFA.runCounts_reachable`: letter-count projection, Kirchhoff conservation, and
  active-edge reachability for automaton runs.
* `PaperLib.DFA.mem_reachableFrom_iff`: path characterization of `m`-step forward reachability.
* `PaperLib.DFA.exists_word_of_isFlow_of_reachable`: directed Eulerian trail theorem via
  Hierholzer cycle splicing.
* `PaperLib.DFA.toSet_flowPolyhedralDesc`, `PaperLib.DFA.toSet_parikhPolyhedralDesc`,
  `PaperLib.DFA.toSet_evalSumPolyhedralDesc`: exactness of the computable polyhedral
  descriptions.
* `PaperLib.DFA.isPolyhedral_parikhImage`, `PaperLib.DFA.isPolyhedral_evalSum`,
  `PaperLib.DFA.isPolyhedral_parikhImage_of_isRegular`,
  `PaperLib.DFA.isPolyhedral_evalSum_of_isRegular`: polyhedrality for finite-state DFAs and
  arbitrary regular languages over `Fin r`.

## References

* R. J. Parikh, *On context-free languages*, *J. ACM* **13** (1966), no. 4, 570–581,
  doi:10.1145/321356.321364, Zbl 0154.25801.
* S. Ginsburg and E. H. Spanier, *Semigroups, Presburger formulas, and languages*,
  *Pacific J. Math.* **16** (1966), no. 2, 285–296, doi:10.2140/pjm.1966.16.285.
* E. Kopczyński and A. W. To, *Parikh images of regular languages: complexity and applications*,
  arXiv:1002.1464 (2010), doi:10.48550/arxiv.1002.1464.
* J. Esparza, P. Ganty, S. Kiefer, and M. Luttenberger, *Parikh's theorem: a simple and direct
  automaton construction*, *Inform. Process. Lett.* **111** (2011), no. 12, 614–619,
  doi:10.1016/j.ipl.2011.03.019, Zbl 1260.68203, arXiv:1006.3825.
* Alex Evetts, Maarten Lathouwers, *Twisted conjugacy growth series of virtually abelian
  groups*, arXiv:2410.18753 (2025) (source licensed under CC BY 4.0).

## Tags

Parikh theorem, finite automaton, regular language, Kirchhoff flow, Eulerian trail, polyhedral set
-/

public section

namespace PaperLib.DFA

open _root_.PolyhedralSet

/-! ### Parikh vectors and Parikh images -/

section ParikhVectors

/-- The Parikh vector of a word over `Fin r`, recording the multiplicity of each letter in `ℤ`
as the integer cast of `List.countVec`. -/
def parikhVector {r : ℕ} (w : List (Fin r)) : Fin r → ℤ :=
  fun a ↦ (w.countVec a : ℤ)

/-- Definitional unfolding lemma for `PaperLib.DFA.parikhVector`. -/
theorem parikhVector_def {r : ℕ} (w : List (Fin r)) :
    parikhVector w = fun a ↦ (w.count a : ℤ) := by
  rfl

/-- Relating `PaperLib.DFA.parikhVector` to the canonical `ℕ`-valued `List.countVec`. -/
theorem parikhVector_eq_intCast_countVec {r : ℕ} (w : List (Fin r)) :
    parikhVector w = fun a ↦ (w.countVec a : ℤ) := by
  rfl

/-- Coordinatewise evaluation of `PaperLib.DFA.parikhVector`. -/
@[grind =]
theorem parikhVector_apply {r : ℕ} (w : List (Fin r)) (a : Fin r) :
    parikhVector w a = (w.count a : ℤ) := by
  rfl

/-- The Parikh vector of the empty word is `0`. -/
@[simp]
theorem parikhVector_nil {r : ℕ} : parikhVector ([] : List (Fin r)) = 0 := by
  ext a
  simp [parikhVector]

/-- Parikh vectors are additive under word concatenation. -/
@[simp]
theorem parikhVector_append {r : ℕ} (u v : List (Fin r)) :
    parikhVector (u ++ v) = parikhVector u + parikhVector v := by
  ext a
  simp [parikhVector_apply, List.count_append]

/-- The Parikh image of a language over `Fin r` inside `Fin r → ℤ`. -/
def parikhImage {r : ℕ} (L : Language (Fin r)) : Set (Fin r → ℤ) :=
  parikhVector '' L

/-- Definitional unfolding lemma for `PaperLib.DFA.parikhImage`. -/
theorem parikhImage_def {r : ℕ} (L : Language (Fin r)) :
    parikhImage L = parikhVector '' L := by
  rfl

/-- `PaperLib.DFA.parikhImage` is the coordinatewise `ℤ`-cast of the `List.countVec` image. -/
theorem parikhImage_eq_intCast_image_countVec {r : ℕ} (L : Language (Fin r)) :
    parikhImage L =
      (fun v : Fin r → ℕ ↦ fun a ↦ (v a : ℤ)) '' (List.countVec '' (L : Set (List (Fin r)))) := by
  ext z
  simp only [parikhImage, Set.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.countVec, ⟨w, hw, rfl⟩, rfl⟩
  · rintro ⟨v, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, rfl⟩

/-- Membership characterization for `PaperLib.DFA.parikhImage`. -/
@[grind =]
theorem mem_parikhImage {r : ℕ} {L : Language (Fin r)} {z : Fin r → ℤ} :
    z ∈ parikhImage L ↔ ∃ w ∈ L, parikhVector w = z := by
  rfl

end ParikhVectors

/-! ### Run transition counts and Kirchhoff flows -/

section RunCountsAndFlows

/-- Transition-multiplicity vector of the run of `M` starting at `s` on word `w`, counting how
many times each directed transition `(q, a)` is traversed. -/
def runCounts {r m : ℕ} (M : DFA (Fin r) (Fin m)) :
    Fin m → List (Fin r) → Fin m × Fin r → ℕ
  | _, [] => 0
  | s, a :: w => fun e ↦ (if e = (s, a) then 1 else 0) + runCounts M (M.step s a) w e

/-- Transition counts of the empty word are identically zero. -/
@[simp, grind =]
theorem runCounts_nil {r m : ℕ} (M : DFA (Fin r) (Fin m)) (s : Fin m) :
    runCounts M s [] = 0 := by
  rfl

/-- Transition counts of a non-empty word `a :: w` decompose into the first step `(s, a)` plus the
suffix run from `M.step s a`. -/
@[simp, grind =]
theorem runCounts_cons {r m : ℕ} (M : DFA (Fin r) (Fin m)) (s : Fin m) (a : Fin r)
    (w : List (Fin r)) (e : Fin m × Fin r) :
    runCounts M s (a :: w) e =
      (if e = (s, a) then 1 else 0) + runCounts M (M.step s a) w e := by
  rfl

/-- Transition counts are additive along concatenated runs. -/
@[simp]
theorem runCounts_append {r m : ℕ} (M : DFA (Fin r) (Fin m)) (s : Fin m)
    (u v : List (Fin r)) (e : Fin m × Fin r) :
    runCounts M s (u ++ v) e = runCounts M s u e + runCounts M (M.evalFrom s u) v e := by
  induction u generalizing s with
  | nil => simp
  | cons a u ih =>
      simp only [List.cons_append, runCounts_cons, DFA.evalFrom_cons, ih]
      omega

/-- Summing transition counts over all source states recovers the letter multiplicity in `w`. -/
theorem sum_runCounts_eq_count {r m : ℕ} (M : DFA (Fin r) (Fin m)) (s : Fin m)
    (w : List (Fin r)) (a : Fin r) :
    ∑ q : Fin m, runCounts M s w (q, a) = w.count a := by
  induction w generalizing s with
  | nil => simp
  | cons b w ih =>
      simp only [runCounts_cons, Finset.sum_add_distrib, ih, List.count_cons, beq_iff_eq]
      have h1 :
          (∑ q : Fin m, if (q, a) = (s, b) then (1 : ℕ) else 0) = if a = b then 1 else 0 := by
        by_cases hab : a = b
        · subst hab; simp [Prod.mk.injEq]
        · simp [Prod.mk.injEq, hab]
      rw [h1]
      split_ifs <;> omega

/-- Kirchhoff flow conservation for a transition-multiplicity function `f : Fin m × Fin r → ℕ`
from start state `s` to target state `t` in `M`: at every state `q`, total out-flow minus total
in-flow equals `δ_{q,s} - δ_{q,t}`. -/
def IsFlow {r m : ℕ} (M : DFA (Fin r) (Fin m)) (s t : Fin m)
    (f : Fin m × Fin r → ℕ) : Prop :=
  ∀ q : Fin m,
    (∑ a : Fin r, (f (q, a) : ℤ)) -
      (∑ p : Fin m, ∑ a : Fin r, if M.step p a = q then (f (p, a) : ℤ) else 0) =
      (if q = s then (1 : ℤ) else 0) - (if q = t then (1 : ℤ) else 0)

/-- Definitional equality lemma for `PaperLib.DFA.IsFlow`. -/
theorem isFlow_def {r m : ℕ} (M : DFA (Fin r) (Fin m)) (s t : Fin m)
    (f : Fin m × Fin r → ℕ) :
    IsFlow M s t f =
      ∀ q : Fin m,
        (∑ a : Fin r, (f (q, a) : ℤ)) -
          (∑ p : Fin m, ∑ a : Fin r, if M.step p a = q then (f (p, a) : ℤ) else 0) =
          (if q = s then (1 : ℤ) else 0) - (if q = t then (1 : ℤ) else 0) := by
  rfl

/-- Characterization of `PaperLib.DFA.IsFlow` via the statewise Kirchhoff conservation equations. -/
theorem isFlow_iff {r m : ℕ} {M : DFA (Fin r) (Fin m)} {s t : Fin m}
    {f : Fin m × Fin r → ℕ} :
    IsFlow M s t f ↔
      ∀ q : Fin m,
        (∑ a : Fin r, (f (q, a) : ℤ)) -
          (∑ p : Fin m, ∑ a : Fin r, if M.step p a = q then (f (p, a) : ℤ) else 0) =
          (if q = s then (1 : ℤ) else 0) - (if q = t then (1 : ℤ) else 0) := by
  rfl

private theorem sum_ite_step_single {r m : ℕ} (M : DFA (Fin r) (Fin m))
    (s q : Fin m) (a : Fin r) :
    (∑ p : Fin m, ∑ b : Fin r,
        if M.step p b = q ∧ (p, b) = (s, a) then (1 : ℤ) else 0) =
      if q = M.step s a then 1 else 0 := by
  rw [← Fintype.sum_prod_type', Finset.sum_eq_single (s, a)]
  · by_cases h : M.step s a = q
    · simp [h]
    · simp [h, Ne.symm h]
  · intro e _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem sum_outflow_single {r m : ℕ} (q s : Fin m) (a : Fin r) :
    (∑ b : Fin r, if (q, b) = (s, a) then (1 : ℤ) else 0) = if q = s then 1 else 0 := by
  by_cases hqs : q = s
  · subst hqs; simp [Prod.mk.injEq]
  · simp [Prod.mk.injEq, hqs]

/-- The transition-multiplicity vector of any run of `M` from `s` on `w` is a Kirchhoff flow from
`s` to `M.evalFrom s w`. -/
theorem runCounts_isFlow {r m : ℕ} (M : DFA (Fin r) (Fin m)) (s : Fin m)
    (w : List (Fin r)) : IsFlow M s (M.evalFrom s w) (runCounts M s w) := by
  induction w generalizing s with
  | nil =>
      intro q
      simp
      omega
  | cons a w ih =>
      intro q
      have hih := ih (M.step s a) q
      have hout :
          (∑ b : Fin r, (runCounts M s (a :: w) (q, b) : ℤ)) =
            (if q = s then (1 : ℤ) else 0) +
              ∑ b : Fin r, (runCounts M (M.step s a) w (q, b) : ℤ) := by
        simp only [runCounts_cons, Nat.cast_add, Finset.sum_add_distrib, Nat.cast_ite,
          Nat.cast_one, Nat.cast_zero, sum_outflow_single]
      have hin :
          (∑ p : Fin m, ∑ b : Fin r,
              if M.step p b = q then (runCounts M s (a :: w) (p, b) : ℤ) else 0) =
            (if q = M.step s a then (1 : ℤ) else 0) +
              ∑ p : Fin m, ∑ b : Fin r,
                if M.step p b = q then (runCounts M (M.step s a) w (p, b) : ℤ) else 0 := by
        have hstep :
            ∀ p : Fin m, ∀ b : Fin r,
              (if M.step p b = q then (runCounts M s (a :: w) (p, b) : ℤ) else 0) =
                (if M.step p b = q ∧ (p, b) = (s, a) then (1 : ℤ) else 0) +
                  (if M.step p b = q then (runCounts M (M.step s a) w (p, b) : ℤ) else 0) := by
          intro p b
          simp only [runCounts_cons, Nat.cast_add]
          split_ifs <;> simp_all
        simp only [hstep, Finset.sum_add_distrib, sum_ite_step_single]
      rw [DFA.evalFrom_cons, hout, hin]
      omega

end RunCountsAndFlows

/-! ### Active transitions and computable reachability -/

section Reachability

/-- The finite set of transitions with strictly positive multiplicity in `f`. -/
def activeEdges {r m : ℕ} (f : Fin m × Fin r → ℕ) : Finset (Fin m × Fin r) :=
  Finset.univ.filter fun e ↦ 0 < f e

/-- Definitional unfolding lemma for `PaperLib.DFA.activeEdges`. -/
theorem activeEdges_def {r m : ℕ} (f : Fin m × Fin r → ℕ) :
    activeEdges f = Finset.univ.filter fun e ↦ 0 < f e := by
  rfl

/-- Membership characterization for `PaperLib.DFA.activeEdges`. -/
@[simp, grind =]
theorem mem_activeEdges {r m : ℕ} {f : Fin m × Fin r → ℕ} {e : Fin m × Fin r} :
    e ∈ activeEdges f ↔ 0 < f e := by
  simp [activeEdges]

/-- One-step forward expansion of a state set `R` along transitions in `S`. -/
private def reachableStep {r m : ℕ} (M : DFA (Fin r) (Fin m))
    (S : Finset (Fin m × Fin r)) (R : Finset (Fin m)) : Finset (Fin m) :=
  R ∪ (S.filter fun e ↦ e.1 ∈ R).image fun e ↦ M.step e.1 e.2

private theorem subset_iterate_reachableStep {r m : ℕ} (M : DFA (Fin r) (Fin m))
    (S : Finset (Fin m × Fin r)) (R : Finset (Fin m)) (k : ℕ) :
    R ⊆ (reachableStep M S)^[k] R := by
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans Finset.subset_union_left

private theorem reachableStep_iterate_fixed {r m : ℕ} (M : DFA (Fin r) (Fin m))
    (S : Finset (Fin m × Fin r)) (s : Fin m) :
    reachableStep M S ((reachableStep M S)^[m] {s}) = (reachableStep M S)^[m] {s} := by
  by_contra hne
  have hstrict : ∀ k ≤ m,
      (reachableStep M S)^[k] {s} ≠ (reachableStep M S)^[k + 1] {s} := by
    intro k hk heq
    have hstep_fix : reachableStep M S ((reachableStep M S)^[k] {s}) =
        (reachableStep M S)^[k] {s} := by
      rw [← Function.iterate_succ_apply' (reachableStep M S) k {s}, ← heq]
    have hfix : ∀ j, (reachableStep M S)^[j] ((reachableStep M S)^[k] {s}) =
        (reachableStep M S)^[k] {s} := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, hstep_fix]
    have hm : (reachableStep M S)^[m] {s} = (reachableStep M S)^[k] {s} := by
      have h1 : (reachableStep M S)^[m] {s} = (reachableStep M S)^[m - k + k] {s} := by
        congr 1
        omega
      rw [h1, Function.iterate_add_apply, hfix]
    apply hne
    rw [hm, hstep_fix]
  have hcard : ∀ k ≤ m, k + 1 ≤ ((reachableStep M S)^[k] {s}).card := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        have hle : k ≤ m := Nat.le_of_succ_le hk
        have hsub : (reachableStep M S)^[k] {s} ⊆ (reachableStep M S)^[k + 1] {s} := by
          rw [Function.iterate_succ_apply']
          exact Finset.subset_union_left
        have hlt : (reachableStep M S)^[k] {s} ⊂ (reachableStep M S)^[k + 1] {s} :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hstrict k hle⟩
        have hc := Finset.card_lt_card hlt
        have hk' := ih hle
        omega
  have hm := hcard m le_rfl
  have hle : ((reachableStep M S)^[m] {s}).card ≤ m := by
    simpa using Finset.card_le_univ ((reachableStep M S)^[m] {s})
  omega

/-- The set of states reachable from `s` in `M` along transitions in `S`, computed by `m`-fold
forward breadth-first expansion. -/
def reachableFrom {r m : ℕ} (M : DFA (Fin r) (Fin m))
    (S : Finset (Fin m × Fin r)) (s : Fin m) : Finset (Fin m) :=
  (reachableStep M S)^[m] {s}

/-- The start state `s` always belongs to `reachableFrom M S s`. -/
theorem self_mem_reachableFrom {r m : ℕ} (M : DFA (Fin r) (Fin m))
    (S : Finset (Fin m × Fin r)) (s : Fin m) : s ∈ reachableFrom M S s :=
  subset_iterate_reachableStep M S {s} m (Finset.mem_singleton_self s)

/-- `reachableFrom M S s` is closed under stepping along transitions in `S`. -/
theorem step_mem_reachableFrom {r m : ℕ} (M : DFA (Fin r) (Fin m))
    (S : Finset (Fin m × Fin r)) (s q : Fin m) (a : Fin r)
    (hq : q ∈ reachableFrom M S s) (he : (q, a) ∈ S) :
    M.step q a ∈ reachableFrom M S s := by
  rw [reachableFrom, ← reachableStep_iterate_fixed M S s]
  refine Finset.mem_union_right _ ?_
  refine Finset.mem_image.mpr ⟨(q, a), Finset.mem_filter.mpr ⟨he, hq⟩, rfl⟩

private theorem evalFrom_mem_reachableFrom {r m : ℕ} (M : DFA (Fin r) (Fin m))
    (S : Finset (Fin m × Fin r)) (s q : Fin m) (u : List (Fin r))
    (hq : q ∈ reachableFrom M S s)
    (hu : ∀ e, 0 < runCounts M q u e → e ∈ S) :
    M.evalFrom q u ∈ reachableFrom M S s := by
  induction u generalizing q with
  | nil => simpa using hq
  | cons a u ih =>
      have hqa : (q, a) ∈ S := hu (q, a) (by simp)
      refine ih (M.step q a) (step_mem_reachableFrom M S s q a hq hqa) ?_
      intro e he
      exact hu e (by simp only [runCounts_cons]; omega)

/-- Path characterization of `reachableFrom M S s`: `q ∈ reachableFrom M S s` if and only if
some word `u` takes `s` to `q` using only transitions in `S`. -/
theorem mem_reachableFrom_iff {r m : ℕ} (M : DFA (Fin r) (Fin m))
    (S : Finset (Fin m × Fin r)) (s q : Fin m) :
    q ∈ reachableFrom M S s ↔
      ∃ u : List (Fin r), M.evalFrom s u = q ∧ ∀ e, 0 < runCounts M s u e → e ∈ S := by
  constructor
  · intro hq
    have hiter : ∀ k, ∀ v ∈ (reachableStep M S)^[k] {s},
        ∃ u : List (Fin r), M.evalFrom s u = v ∧ ∀ e, 0 < runCounts M s u e → e ∈ S := by
      intro k
      induction k with
      | zero =>
          intro v hv
          rw [Function.iterate_zero_apply, Finset.mem_singleton] at hv
          exact ⟨[], by simp [hv], by simp⟩
      | succ k ih =>
          intro v hv
          rw [Function.iterate_succ_apply', reachableStep, Finset.mem_union] at hv
          rcases hv with hv | hv
          · exact ih v hv
          · rcases Finset.mem_image.mp hv with ⟨⟨p, a⟩, hpa, rfl⟩
            rcases Finset.mem_filter.mp hpa with ⟨hS, hp⟩
            rcases ih p hp with ⟨u, hu, huS⟩
            refine ⟨u ++ [a], by rw [DFA.evalFrom_append_singleton, hu], ?_⟩
            intro e he
            rw [runCounts_append, hu] at he
            by_cases h1 : 0 < runCounts M s u e
            · exact huS e h1
            · simp only [runCounts_cons, runCounts_nil, Pi.zero_apply, add_zero] at he
              split_ifs at he with heq
              · simpa [heq] using hS
              · omega
    exact hiter m q hq
  · rintro ⟨u, rfl, hu⟩
    exact evalFrom_mem_reachableFrom M S s s u (self_mem_reachableFrom M S s) hu

end Reachability

/-! ### Hierholzer cycle splicing and directed Eulerian trails -/

section EulerianTrails

private def totalEdges {r m : ℕ} (f : Fin m × Fin r → ℕ) : ℕ :=
  ∑ e : Fin m × Fin r, f e

private def decEdge {r m : ℕ} (f : Fin m × Fin r → ℕ) (e₀ : Fin m × Fin r) :
    Fin m × Fin r → ℕ :=
  fun e ↦ if e = e₀ then f e - 1 else f e

private theorem decEdge_cast {r m : ℕ} {f : Fin m × Fin r → ℕ} {e₀ : Fin m × Fin r}
    (hpos : 0 < f e₀) (e : Fin m × Fin r) :
    (decEdge f e₀ e : ℤ) = (f e : ℤ) - if e = e₀ then 1 else 0 := by
  unfold decEdge
  split_ifs with h
  · subst h; omega
  · simp

private theorem totalEdges_decEdge_lt {r m : ℕ} {f : Fin m × Fin r → ℕ} {e₀ : Fin m × Fin r}
    (hpos : 0 < f e₀) : totalEdges (decEdge f e₀) < totalEdges f := by
  unfold totalEdges
  have hle : ∀ e ∈ (Finset.univ : Finset (Fin m × Fin r)), decEdge f e₀ e ≤ f e := by
    intro e _
    unfold decEdge
    split_ifs <;> omega
  refine Finset.sum_lt_sum hle ⟨e₀, Finset.mem_univ _, ?_⟩
  unfold decEdge
  simp only [↓reduceIte]
  omega

private theorem isFlow_decEdge {r m : ℕ} {M : DFA (Fin r) (Fin m)} {s t : Fin m}
    {f : Fin m × Fin r → ℕ} {a : Fin r}
    (hflow : IsFlow M s t f) (hpos : 0 < f (s, a)) :
    IsFlow M (M.step s a) t (decEdge f (s, a)) := by
  intro q
  have hq := hflow q
  have hout :
      (∑ b : Fin r, (decEdge f (s, a) (q, b) : ℤ)) =
        (∑ b : Fin r, (f (q, b) : ℤ)) - if q = s then 1 else 0 := by
    simp only [decEdge_cast hpos, Finset.sum_sub_distrib, sum_outflow_single]
  have hin :
      (∑ p : Fin m, ∑ b : Fin r,
          if M.step p b = q then (decEdge f (s, a) (p, b) : ℤ) else 0) =
        (∑ p : Fin m, ∑ b : Fin r, if M.step p b = q then (f (p, b) : ℤ) else 0) -
          if q = M.step s a then 1 else 0 := by
    have hstep :
        ∀ p : Fin m, ∀ b : Fin r,
          (if M.step p b = q then (decEdge f (s, a) (p, b) : ℤ) else 0) =
            (if M.step p b = q then (f (p, b) : ℤ) else 0) -
              if M.step p b = q ∧ (p, b) = (s, a) then (1 : ℤ) else 0 := by
      intro p b
      rw [decEdge_cast hpos]
      split_ifs <;> simp_all
    simp only [hstep, Finset.sum_sub_distrib, sum_ite_step_single]
  rw [hout, hin]
  omega

private theorem isFlow_balanced_change {r m : ℕ} {M : DFA (Fin r) (Fin m)}
    {f : Fin m × Fin r → ℕ} (v₁ v₂ : Fin m) (h : IsFlow M v₁ v₁ f) :
    IsFlow M v₂ v₂ f := by
  intro q
  simpa using h q

private theorem runCounts_cons_add_eq_of_decEdge {r m : ℕ} (M : DFA (Fin r) (Fin m))
    (q : Fin m) (a : Fin r) (w : List (Fin r)) (f f' : Fin m × Fin r → ℕ)
    (hpos : 0 < f (q, a))
    (hadd : ∀ e, runCounts M (M.step q a) w e + f' e = decEdge f (q, a) e) :
    ∀ e, runCounts M q (a :: w) e + f' e = f e := by
  intro e
  have he := hadd e
  simp only [runCounts_cons]
  unfold decEdge at he
  split_ifs at he ⊢ with h
  · subst h; omega
  · omega

/-- Greedy trail extraction from `s` to `t`, leaving a balanced residual flow `f'`. -/
private theorem exists_trail_and_balanced {r m : ℕ} (M : DFA (Fin r) (Fin m)) :
    ∀ n : ℕ, ∀ s t : Fin m, ∀ f : Fin m × Fin r → ℕ,
      totalEdges f = n → IsFlow M s t f →
      ∃ w : List (Fin r), ∃ f' : Fin m × Fin r → ℕ,
        M.evalFrom s w = t ∧ (∀ e, runCounts M s w e + f' e = f e) ∧ IsFlow M t t f' := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro s t f htot hflow
      by_cases hst : s = t
      · subst hst
        exact ⟨[], f, rfl, fun e ↦ by simp, hflow⟩
      · have hs := hflow s
        have hout_pos : 0 < ∑ a : Fin r, (f (s, a) : ℤ) := by
          have hin_nonneg :
              0 ≤ ∑ p : Fin m, ∑ a : Fin r, if M.step p a = s then (f (p, a) : ℤ) else 0 := by
            refine Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun a _ ↦ ?_
            split_ifs <;> omega
          simp only [↓reduceIte, hst] at hs
          omega
        have hex : ∃ a : Fin r, 0 < f (s, a) := by
          by_contra hall
          push Not at hall
          have hzero : ∑ a : Fin r, (f (s, a) : ℤ) = 0 :=
            Finset.sum_eq_zero fun a _ ↦ by have := hall a; omega
          omega
        rcases hex with ⟨a, ha⟩
        have hlt : totalEdges (decEdge f (s, a)) < n := by
          rw [← htot]; exact totalEdges_decEdge_lt ha
        rcases ih (totalEdges (decEdge f (s, a))) hlt (M.step s a) t (decEdge f (s, a))
            rfl (isFlow_decEdge hflow ha) with ⟨w₁, f', heval, hadd, hbal⟩
        exact ⟨a :: w₁, f', by simpa using heval,
          runCounts_cons_add_eq_of_decEdge M s a w₁ f f' ha hadd, hbal⟩

/-- A state `q` is visited along the run of `w` from `s`. -/
private def Visited {r m : ℕ} (M : DFA (Fin r) (Fin m)) (s : Fin m)
    (w : List (Fin r)) (q : Fin m) : Prop :=
  ∃ u v : List (Fin r), w = u ++ v ∧ M.evalFrom s u = q

private theorem visited_src_of_runCounts_pos {r m : ℕ} (M : DFA (Fin r) (Fin m))
    (s p : Fin m) (a : Fin r) (w : List (Fin r))
    (hpos : 0 < runCounts M s w (p, a)) : Visited M s w p := by
  induction w generalizing s with
  | nil => simp at hpos
  | cons b w ih =>
      by_cases heq : (p, a) = (s, b)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨[], a :: w, rfl, rfl⟩
      · simp only [runCounts_cons, heq, ↓reduceIte, zero_add] at hpos
        rcases ih (M.step s b) hpos with ⟨u, v, rfl, hu⟩
        exact ⟨b :: u, v, rfl, by simpa using hu⟩

private theorem visited_dst_of_runCounts_pos {r m : ℕ} (M : DFA (Fin r) (Fin m))
    (s p : Fin m) (a : Fin r) (w : List (Fin r))
    (hpos : 0 < runCounts M s w (p, a)) : Visited M s w (M.step p a) := by
  induction w generalizing s with
  | nil => simp at hpos
  | cons b w ih =>
      by_cases heq : (p, a) = (s, b)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨[a], w, rfl, by simp⟩
      · simp only [runCounts_cons, heq, ↓reduceIte, zero_add] at hpos
        rcases ih (M.step s b) hpos with ⟨u, v, rfl, hu⟩
        exact ⟨b :: u, v, rfl, by simpa using hu⟩

private theorem splice_cycle {r m : ℕ} (M : DFA (Fin r) (Fin m)) (s q : Fin m)
    (w c : List (Fin r)) (hvis : Visited M s w q) (hc : M.evalFrom q c = q) :
    ∃ w' : List (Fin r),
      M.evalFrom s w' = M.evalFrom s w ∧
      ∀ e, runCounts M s w' e = runCounts M s w e + runCounts M q c e := by
  rcases hvis with ⟨u, v, rfl, hu⟩
  refine ⟨u ++ c ++ v, ?_, fun e ↦ ?_⟩
  · simp [DFA.evalFrom_of_append, hu, hc]
  · simp only [List.append_assoc, runCounts_append, hu, hc]
    omega

private theorem exists_visited_residual_along_path {r m : ℕ} (M : DFA (Fin r) (Fin m))
    (s : Fin m) (w : List (Fin r)) (f f' : Fin m × Fin r → ℕ)
    (hadd : ∀ e, runCounts M s w e + f' e = f e)
    (q₀ : Fin m) (a₀ : Fin r) (hf' : 0 < f' (q₀, a₀)) :
    ∀ p : List (Fin r), ∀ v : Fin m,
      Visited M s w v → M.evalFrom v p = q₀ →
      (∀ e, 0 < runCounts M v p e → 0 < f e) →
      ∃ q : Fin m, ∃ a : Fin r, Visited M s w q ∧ 0 < f' (q, a) := by
  intro p
  induction p with
  | nil =>
      intro v hv hq _
      simp only [DFA.evalFrom_nil] at hq
      subst hq
      exact ⟨v, a₀, hv, hf'⟩
  | cons b p ih =>
      intro v hv hq hp
      have hfb : 0 < f (v, b) := hp (v, b) (by simp)
      by_cases hres : 0 < f' (v, b)
      · exact ⟨v, b, hv, hres⟩
      · have hrun : 0 < runCounts M s w (v, b) := by have := hadd (v, b); omega
        refine ih (M.step v b) (visited_dst_of_runCounts_pos M s v b w hrun)
          (by simpa using hq) ?_
        intro e he
        exact hp e (by simp only [runCounts_cons]; omega)

/-- Directed multigraph Eulerian trail theorem: every Kirchhoff flow from `s` to `t` whose active
transitions are reachable from `s` is realized as the run transition-multiplicity vector of a word
from `s` to `t`. -/
theorem exists_word_of_isFlow_of_reachable {r m : ℕ} (M : DFA (Fin r) (Fin m))
    (s t : Fin m) (f : Fin m × Fin r → ℕ)
    (hflow : IsFlow M s t f)
    (hreach : ∀ e ∈ activeEdges f, e.1 ∈ reachableFrom M (activeEdges f) s) :
    ∃ w : List (Fin r), M.evalFrom s w = t ∧ runCounts M s w = f := by
  -- Step 1: Extract an initial trail `w₀` from `s` to `t` leaving a balanced residual flow `f₀`.
  rcases exists_trail_and_balanced M (totalEdges f) s t f rfl hflow with
    ⟨w₀, f₀, hw₀, hadd₀, hbal₀⟩
  -- Step 2: Induct on total residual edges, splicing cycles along reachable residual edges.
  suffices hloop :
      ∀ n : ℕ, ∀ w : List (Fin r), ∀ f' : Fin m × Fin r → ℕ,
        totalEdges f' = n → M.evalFrom s w = t →
        (∀ e, runCounts M s w e + f' e = f e) → IsFlow M t t f' →
        ∃ w' : List (Fin r), M.evalFrom s w' = t ∧ runCounts M s w' = f by
    exact hloop (totalEdges f₀) w₀ f₀ rfl hw₀ hadd₀ hbal₀
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro w f' htot hw hadd hbal
      by_cases hn : n = 0
      · subst hn
        refine ⟨w, hw, funext fun e ↦ ?_⟩
        have hle : f' e ≤ totalEdges f' :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)
        have := hadd e
        omega
      · -- Step 2a: Locate a visited state `q` with a positive residual edge `(q, a)`.
        have hex₀ : ∃ e₀ : Fin m × Fin r, 0 < f' e₀ := by
          by_contra hall
          push Not at hall
          have hzero : totalEdges f' = 0 :=
            Finset.sum_eq_zero fun e _ ↦ Nat.eq_zero_of_le_zero (hall e)
          omega
        rcases hex₀ with ⟨⟨q₀, a₀⟩, hq₀⟩
        have hact₀ : (q₀, a₀) ∈ activeEdges f := by
          rw [mem_activeEdges]; have := hadd (q₀, a₀); omega
        rcases (mem_reachableFrom_iff M (activeEdges f) s q₀).mp (hreach (q₀, a₀) hact₀) with
          ⟨p, hp_eval, hp_edges⟩
        rcases exists_visited_residual_along_path M s w f f' hadd q₀ a₀ hq₀ p s
            ⟨[], w, rfl, rfl⟩ hp_eval
            (fun e he ↦ (mem_activeEdges).mp (hp_edges e he)) with
          ⟨q, a, hvis, hqa⟩
        -- Step 2b: Extract a closed cycle `a :: c₁` at `q` from the balanced residual flow `f'`.
        have hdec_flow : IsFlow M (M.step q a) q (decEdge f' (q, a)) :=
          isFlow_decEdge (isFlow_balanced_change t q hbal) hqa
        rcases exists_trail_and_balanced M (totalEdges (decEdge f' (q, a))) (M.step q a) q
            (decEdge f' (q, a)) rfl hdec_flow with
          ⟨c₁, f'', hc₁, hadd_c, hbal''⟩
        have hcycle_eval : M.evalFrom q (a :: c₁) = q := by simpa using hc₁
        have hcycle_add : ∀ e, runCounts M q (a :: c₁) e + f'' e = f' e :=
          runCounts_cons_add_eq_of_decEdge M q a c₁ f' f'' hqa hadd_c
        -- Step 2c: Splice the cycle into `w` and recurse on the strictly smaller residual flow.
        rcases splice_cycle M s q w (a :: c₁) hvis hcycle_eval with ⟨w₁, hw₁_eval, hw₁_cnt⟩
        have hlt : totalEdges f'' < n := by
          have hle : totalEdges f'' ≤ totalEdges (decEdge f' (q, a)) :=
            Finset.sum_le_sum fun e _ ↦ by have := hadd_c e; omega
          have hstrict := totalEdges_decEdge_lt hqa
          omega
        refine ih (totalEdges f'') hlt w₁ f'' rfl (by rw [hw₁_eval, hw]) (fun e ↦ ?_)
          (isFlow_balanced_change q t hbal'')
        have h1 := hw₁_cnt e
        have h2 := hcycle_add e
        have h3 := hadd e
        omega

/-- Every active transition in the run of a word `w` from `s` has its source state reachable from
`s` along active transitions of that run. -/
theorem runCounts_reachable {r m : ℕ} (M : DFA (Fin r) (Fin m)) (s : Fin m)
    (w : List (Fin r)) :
    ∀ e ∈ activeEdges (runCounts M s w),
      e.1 ∈ reachableFrom M (activeEdges (runCounts M s w)) s := by
  intro ⟨q, a⟩ hqa
  rw [mem_activeEdges] at hqa
  rcases visited_src_of_runCounts_pos M s q a w hqa with ⟨u, v, rfl, hu⟩
  rw [mem_reachableFrom_iff]
  refine ⟨u, hu, fun e he ↦ ?_⟩
  rw [mem_activeEdges, runCounts_append]
  omega

end EulerianTrails

/-! ### Computable polyhedral descriptions of flows, Parikh images, and linear evaluations -/

section PolyhedralDescriptions

/-- The basic polyhedral description cutting out all integral vectors `z : Fin (m * r) → ℤ`
whose active support is `S` and satisfying Kirchhoff flow conservation from `M.start` to `t`. -/
private def flowBasicDesc {r m : ℕ} (M : DFA (Fin r) (Fin m)) (t : Fin m)
    (S : Finset (Fin m × Fin r)) : BasicDesc (m * r) :=
  let supportConstrs : BasicDesc (m * r) :=
    (List.finRange (m * r)).map fun k ↦
      if finProdFinEquiv.symm k ∈ S then
        .gt (fun j ↦ if j = k then 1 else 0) 0
      else
        .eq (fun j ↦ if j = k then 1 else 0) 0
  let kirchhoffConstrs : BasicDesc (m * r) :=
    (List.finRange m).map fun q ↦
      .eq
        (fun k ↦
          let e := finProdFinEquiv.symm k
          (if e.1 = q then (1 : ℤ) else 0) - if M.step e.1 e.2 = q then 1 else 0)
        ((if q = M.start then (1 : ℤ) else 0) - if q = t then 1 else 0)
  supportConstrs ++ kirchhoffConstrs

/-- Computable polyhedral description of all transition-multiplicity vectors of accepting runs of
`M`, indexed by `finProdFinEquiv : Fin m × Fin r ≃ Fin (m * r)`. -/
def flowPolyhedralDesc {r m : ℕ} (M : DFA (Fin r) (Fin m))
    [DecidablePred (· ∈ M.accept)] : Desc (m * r) :=
  let acceptStates : List (Fin m) :=
    (List.finRange m).filter fun t ↦ decide (t ∈ M.accept)
  let validSubsets : List (Finset (Fin m × Fin r)) :=
    (((List.finRange (m * r)).sublists).map fun L ↦ (L.map finProdFinEquiv.symm).toFinset).filter
      fun S ↦ decide (∀ e ∈ S, e.1 ∈ reachableFrom M S M.start)
  acceptStates.flatMap fun t ↦ validSubsets.map fun S ↦ flowBasicDesc M t S

private theorem exists_sublist_toFinset_eq {r m : ℕ} (S : Finset (Fin m × Fin r)) :
    ∃ L ∈ (List.finRange (m * r)).sublists, (L.map finProdFinEquiv.symm).toFinset = S := by
  let L : List (Fin (m * r)) :=
    (List.finRange (m * r)).filter fun k ↦ decide (finProdFinEquiv.symm k ∈ S)
  refine ⟨L, List.mem_sublists.mpr (List.filter_sublist), ?_⟩
  ext e
  simp only [L, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange,
    decide_eq_true_eq, true_and]
  exact ⟨fun ⟨_, hk, h⟩ ↦ h ▸ hk, fun he ↦ ⟨finProdFinEquiv e, by simpa using he, by simp⟩⟩

private theorem kirchhoff_dot_eq {r m : ℕ} (M : DFA (Fin r) (Fin m)) (q : Fin m)
    (z : Fin (m * r) → ℤ) :
    (∑ k : Fin (m * r),
        ((if (finProdFinEquiv.symm k).1 = q then (1 : ℤ) else 0) -
          if M.step (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 = q
            then 1 else 0) * z k) =
      (∑ a : Fin r, z (finProdFinEquiv (q, a))) -
        (∑ p : Fin m, ∑ a : Fin r,
          if M.step p a = q then z (finProdFinEquiv (p, a)) else 0) := by
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply, sub_mul, Finset.sum_sub_distrib, Fintype.sum_prod_type]
  congr 1 <;> simp [ite_mul]

private theorem mem_basicToSet_flowBasicDesc {r m : ℕ} (M : DFA (Fin r) (Fin m)) (t : Fin m)
    (S : Finset (Fin m × Fin r)) (z : Fin (m * r) → ℤ) :
    z ∈ basicToSet (flowBasicDesc M t S) ↔
      (∀ k : Fin (m * r),
        if finProdFinEquiv.symm k ∈ S then 0 < z k else z k = 0) ∧
      ∀ q : Fin m,
        (∑ a : Fin r, z (finProdFinEquiv (q, a))) -
          (∑ p : Fin m, ∑ a : Fin r,
            if M.step p a = q then z (finProdFinEquiv (p, a)) else 0) =
          (if q = M.start then (1 : ℤ) else 0) - if q = t then 1 else 0 := by
  simp only [flowBasicDesc, basicToSet_append, Set.mem_inter_iff, mem_basicToSet,
    List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
    ElementaryConstraint.mem_toSet_eq, kirchhoff_dot_eq]
  refine and_congr ?_ Iff.rfl
  constructor <;> intro h k
  · have hk := h k; split_ifs at hk ⊢ <;> simpa using hk
  · have hk := h k; split_ifs at hk ⊢ <;> simpa using hk

/-- Exactness of `PaperLib.DFA.flowPolyhedralDesc`: its solution set is precisely the set of
transition-multiplicity vectors of accepting runs of `M`. -/
@[simp]
theorem toSet_flowPolyhedralDesc {r m : ℕ} (M : DFA (Fin r) (Fin m))
    [DecidablePred (· ∈ M.accept)] :
    (flowPolyhedralDesc M).toSet =
      {z : Fin (m * r) → ℤ | ∃ w ∈ M.accepts,
        ∀ k : Fin (m * r), z k = (runCounts M M.start w (finProdFinEquiv.symm k) : ℤ)} := by
  ext z
  simp only [flowPolyhedralDesc, Desc.mem_toSet, List.mem_flatMap, List.mem_map,
    List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Set.mem_ofPred_eq]
  constructor
  · -- Step 1: Realize any solution `z` of a valid flow block via
    -- `exists_word_of_isFlow_of_reachable`.
    rintro ⟨bs, ⟨t, ht, S, ⟨⟨L, _, rfl⟩, hreach⟩, rfl⟩, hbs⟩
    have hmem : z ∈ basicToSet (flowBasicDesc M t (L.map finProdFinEquiv.symm).toFinset) :=
      mem_basicToSet.mpr hbs
    rcases (mem_basicToSet_flowBasicDesc M t _ z).mp hmem with ⟨hsup, hkir⟩
    let f : Fin m × Fin r → ℕ := fun e ↦ (z (finProdFinEquiv e)).toNat
    have hf_cast : ∀ e : Fin m × Fin r, (f e : ℤ) = z (finProdFinEquiv e) := by
      intro e
      have hk := hsup (finProdFinEquiv e)
      simp only [Equiv.symm_apply_apply] at hk
      split_ifs at hk
      · exact Int.toNat_of_nonneg (le_of_lt hk)
      · simp [f, hk]
    have hact : activeEdges f = (L.map finProdFinEquiv.symm).toFinset := by
      ext e
      rw [mem_activeEdges]
      have hk := hsup (finProdFinEquiv e)
      have hcast := hf_cast e
      simp only [Equiv.symm_apply_apply] at hk
      split_ifs at hk with h
      · simp only [h, iff_true]; omega
      · simp only [h, iff_false]; omega
    have hflow : IsFlow M M.start t f := fun q ↦ by simpa only [hf_cast] using hkir q
    have hreach' : ∀ e ∈ activeEdges f, e.1 ∈ reachableFrom M (activeEdges f) M.start := by
      simpa only [hact] using hreach
    rcases exists_word_of_isFlow_of_reachable M M.start t f hflow hreach' with ⟨w, hw, hcnt⟩
    refine ⟨w, ?_, fun k ↦ ?_⟩
    · rw [M.mem_accepts]
      change M.evalFrom M.start w ∈ M.accept
      rwa [hw]
    · rw [hcnt, hf_cast, Equiv.apply_symm_apply]
  · -- Step 2: Embed the run counts of any accepted word `w` into the block `(t, activeEdges f)`.
    rintro ⟨w, hw, hz⟩
    let t : Fin m := M.evalFrom M.start w
    let f : Fin m × Fin r → ℕ := runCounts M M.start w
    let S : Finset (Fin m × Fin r) := activeEdges f
    rcases exists_sublist_toFinset_eq S with ⟨L, hL, hLS⟩
    refine ⟨flowBasicDesc M t S, ⟨t, M.mem_accepts.mp hw, S,
      ⟨⟨L, hL, hLS⟩, runCounts_reachable M M.start w⟩, rfl⟩, ?_⟩
    rw [← mem_basicToSet, mem_basicToSet_flowBasicDesc]
    refine ⟨fun k ↦ ?_, fun q ↦ by simpa [hz] using runCounts_isFlow M M.start w q⟩
    rw [hz k]
    split_ifs with h
    · exact Int.natCast_pos.mpr ((mem_activeEdges).mp h)
    · have hzero : f (finProdFinEquiv.symm k) = 0 := by
        have := (mem_activeEdges).not.mp h; omega
      simpa [f] using hzero

/-- Projection matrix mapping a flow vector in `ℤ^(m * r)` to its Parikh vector in `ℤ^r`. -/
private def parikhProjMat (m r : ℕ) : Matrix (Fin r) (Fin (m * r)) ℤ :=
  Matrix.of fun a k ↦ if (finProdFinEquiv.symm k).2 = a then 1 else 0

private theorem parikhProjMat_mulVec_runCounts {r m : ℕ} (M : DFA (Fin r) (Fin m))
    (w : List (Fin r)) (z : Fin (m * r) → ℤ)
    (hz : ∀ k : Fin (m * r), z k = (runCounts M M.start w (finProdFinEquiv.symm k) : ℤ)) :
    (parikhProjMat m r).mulVec z = parikhVector w := by
  ext a
  simp only [Matrix.mulVec, dotProduct, parikhProjMat, Matrix.of_apply, parikhVector_apply]
  have hsum :
      (∑ k : Fin (m * r),
          (if (finProdFinEquiv.symm k).2 = a then (1 : ℤ) else 0) * z k) =
        ∑ q : Fin m, (runCounts M M.start w (q, a) : ℤ) := by
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [hz, Equiv.symm_apply_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum, ← Nat.cast_sum, sum_runCounts_eq_count]

/-- Computable polyhedral description of the Parikh image `parikhImage M.accepts` of a DFA `M`. -/
def parikhPolyhedralDesc {r m : ℕ} (M : DFA (Fin r) (Fin m))
    [DecidablePred (· ∈ M.accept)] : Desc r :=
  (flowPolyhedralDesc M).image (parikhProjMat m r) 0

/-- Exactness of `PaperLib.DFA.parikhPolyhedralDesc`: its solution set equals
`parikhImage M.accepts`. -/
@[simp]
theorem toSet_parikhPolyhedralDesc {r m : ℕ} (M : DFA (Fin r) (Fin m))
    [DecidablePred (· ∈ M.accept)] :
    (parikhPolyhedralDesc M).toSet = parikhImage M.accepts := by
  ext y
  simp only [parikhPolyhedralDesc, Desc.toSet_image, toSet_flowPolyhedralDesc, Set.mem_image,
    Set.mem_ofPred_eq, mem_parikhImage, add_zero]
  constructor
  · rintro ⟨z, ⟨w, hw, hz⟩, rfl⟩
    exact ⟨w, hw, (parikhProjMat_mulVec_runCounts M w z hz).symm⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨fun k ↦ (runCounts M M.start w (finProdFinEquiv.symm k) : ℤ),
      ⟨w, hw, fun _ ↦ rfl⟩, parikhProjMat_mulVec_runCounts M w _ (fun _ ↦ rfl)⟩

/-- The Parikh image of the language accepted by any finite-state DFA over `Fin r` is
polyhedral. -/
theorem isPolyhedral_parikhImage {r m : ℕ} (M : DFA (Fin r) (Fin m)) :
    IsPolyhedral (parikhImage M.accepts) := by
  classical
  exact isPolyhedral_iff.mpr ⟨parikhPolyhedralDesc M, toSet_parikhPolyhedralDesc M⟩

/-- Computable polyhedral description of the set of linear weight evaluations
`{(w.map ψ).sum | w ∈ M.accepts}` in `Fin n → ℤ`. -/
def evalSumPolyhedralDesc {r m n : ℕ} (M : DFA (Fin r) (Fin m))
    [DecidablePred (· ∈ M.accept)] (ψ : Fin r → Fin n → ℤ) : Desc n :=
  (parikhPolyhedralDesc M).image (Matrix.of fun i a ↦ ψ a i) 0

private theorem list_map_sum_eq_mulVec_parikhVector {r n : ℕ} (ψ : Fin r → Fin n → ℤ)
    (w : List (Fin r)) :
    (w.map ψ).sum = (Matrix.of fun i a ↦ ψ a i).mulVec (parikhVector w) := by
  induction w with
  | nil =>
      ext i
      simp [Matrix.mulVec, dotProduct]
  | cons b w ih =>
      ext i
      simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih, Matrix.mulVec, dotProduct,
        Matrix.of_apply, parikhVector_apply, List.count_cons, beq_iff_eq]
      have hsplit :
          ∀ a : Fin r,
            ψ a i * ((w.count a + if b = a then 1 else 0 : ℕ) : ℤ) =
              ψ a i * (w.count a : ℤ) + if b = a then ψ a i else 0 := by
        intro a
        split_ifs <;> simp [mul_add]
      simp only [hsplit, Finset.sum_add_distrib]
      have hsingle : (∑ a : Fin r, if b = a then ψ a i else 0) = ψ b i := by simp
      rw [hsingle, add_comm]

/-- Exactness of `PaperLib.DFA.evalSumPolyhedralDesc`: its solution set is the image of
`M.accepts` under `w ↦ (w.map ψ).sum`. -/
@[simp]
theorem toSet_evalSumPolyhedralDesc {r m n : ℕ} (M : DFA (Fin r) (Fin m))
    [DecidablePred (· ∈ M.accept)] (ψ : Fin r → Fin n → ℤ) :
    (evalSumPolyhedralDesc M ψ).toSet = (fun w ↦ (w.map ψ).sum) '' M.accepts := by
  ext y
  simp only [evalSumPolyhedralDesc, Desc.toSet_image, toSet_parikhPolyhedralDesc,
    mem_parikhImage, Set.mem_image, add_zero]
  constructor
  · rintro ⟨x, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, list_map_sum_eq_mulVec_parikhVector ψ w⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨parikhVector w, ⟨w, hw, rfl⟩, (list_map_sum_eq_mulVec_parikhVector ψ w).symm⟩

/-- The set of integral linear weight evaluations of words accepted by a DFA over `Fin r` is
polyhedral. -/
theorem isPolyhedral_evalSum {r m n : ℕ} (M : DFA (Fin r) (Fin m)) (ψ : Fin r → Fin n → ℤ) :
    IsPolyhedral ((fun w ↦ (w.map ψ).sum) '' M.accepts) := by
  classical
  exact isPolyhedral_iff.mpr ⟨evalSumPolyhedralDesc M ψ, toSet_evalSumPolyhedralDesc M ψ⟩

end PolyhedralDescriptions

/-! ### Parikh's theorem for arbitrary regular languages -/

section RegularLanguages

private theorem exists_fin_dfa_of_isRegular {r : ℕ} {L : Language (Fin r)}
    (hL : L.IsRegular) : ∃ (m : ℕ) (M : DFA (Fin r) (Fin m)), M.accepts = L := by
  rcases (Language.isRegular_iff.{0, 0}).mp hL with ⟨σ, _, M, rfl⟩
  exact ⟨Fintype.card σ, M.reindex (Fintype.equivFin σ), M.accepts_reindex _⟩

/-- Parikh's theorem for regular languages: the Parikh image of any regular language over `Fin r`
is a polyhedral subset of `Fin r → ℤ`. -/
theorem isPolyhedral_parikhImage_of_isRegular {r : ℕ} {L : Language (Fin r)}
    (hL : L.IsRegular) : IsPolyhedral (parikhImage L) := by
  rcases exists_fin_dfa_of_isRegular hL with ⟨_, M, rfl⟩
  exact isPolyhedral_parikhImage M

/-- Integral linear evaluations of any regular language over `Fin r` form a polyhedral subset of
`Fin n → ℤ`. -/
theorem isPolyhedral_evalSum_of_isRegular {r n : ℕ} {L : Language (Fin r)}
    (hL : L.IsRegular) (ψ : Fin r → Fin n → ℤ) :
    IsPolyhedral ((fun w ↦ (w.map ψ).sum) '' L) := by
  rcases exists_fin_dfa_of_isRegular hL with ⟨_, M, rfl⟩
  exact isPolyhedral_evalSum M ψ

end RegularLanguages

/-! ### Non-vacuity and sharpness examples -/

section Examples

/-- Non-vacuity example: a 2-state DFA over `Fin 2` accepting words ending in `1` has a realized
Kirchhoff flow and a polyhedral Parikh image. -/
example :
    ∃ (M : DFA (Fin 2) (Fin 2)) (f : Fin 2 × Fin 2 → ℕ),
      IsFlow M M.start 1 f ∧
      (∀ e ∈ activeEdges f, e.1 ∈ reachableFrom M (activeEdges f) M.start) ∧
      (∃ w ∈ M.accepts, runCounts M M.start w = f) ∧
      IsPolyhedral (parikhImage M.accepts) := by
  let M : DFA (Fin 2) (Fin 2) :=
    { step := fun _ a ↦ a
      start := 0
      accept := {1} }
  let f : Fin 2 × Fin 2 → ℕ := fun e ↦ if e = (0, 1) then 1 else 0
  refine ⟨M, f, ?_, ?_, ?_, isPolyhedral_parikhImage M⟩
  · rw [isFlow_iff, Fin.forall_fin_two]
    simp [M, f]
  · intro e he
    rw [mem_activeEdges] at he
    have hact : e = (0, 1) := by
      by_contra hne
      simp [f, hne] at he
    subst hact
    exact self_mem_reachableFrom M (activeEdges f) M.start
  · refine ⟨[1], ?_, ?_⟩
    · simp [M, DFA.mem_accepts]
    · ext ⟨q, a⟩
      simp [M, f]

/-- Sharpness example: Kirchhoff flow conservation alone (even with `s = t = 0`) does not guarantee
existence of a realizing word when an active transition lies in an unreachable component. -/
example :
    ∃ (M : DFA (Fin 1) (Fin 2)) (f : Fin 2 × Fin 1 → ℕ),
      IsFlow M 0 0 f ∧ ¬ ∃ w : List (Fin 1), M.evalFrom 0 w = 0 ∧ runCounts M 0 w = f := by
  let M : DFA (Fin 1) (Fin 2) :=
    { step := fun q _ ↦ q
      start := 0
      accept := {0} }
  let f : Fin 2 × Fin 1 → ℕ := fun e ↦ if e = (1, 0) then 1 else 0
  refine ⟨M, f, ?_, ?_⟩
  · rw [isFlow_iff, Fin.forall_fin_two]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Fin.sum_univ_two, ↓reduceIte, sub_self, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, M, f]
    decide
  · rintro ⟨w, _, hcnt⟩
    have h1 : 0 < runCounts M 0 w (1, 0) := by simp [hcnt, f]
    have hreach := runCounts_reachable M 0 w (1, 0) ((mem_activeEdges).mpr h1)
    rcases (mem_reachableFrom_iff M _ 0 1).mp hreach with ⟨u, hu, _⟩
    have hev : ∀ u : List (Fin 1), M.evalFrom 0 u = 0 := by
      intro u
      induction u with
      | nil => rfl
      | cons _ _ ih => exact ih
    have h01 : (0 : Fin 2) = 1 := (hev u).symm.trans hu
    exact absurd h01 (by decide)

end Examples

end PaperLib.DFA
