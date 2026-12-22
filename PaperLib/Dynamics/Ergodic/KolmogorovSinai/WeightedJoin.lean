module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShannonMcMillan

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Weighted Dynamical Joins and Tail Conditional Information

This module defines the tail joins, weighted dynamical joins, blockwise interval decomposition,
and limiting tail conditional information functions for finitely many weights on a probability
space, supporting `PaperLib.Dynamics.Ergodic.KolmogorovSinai.WeightedEquipartition`:

- `Finpartition.tailJoin`: the tail refinement $\bigvee_{j \ge i} P_j$.
- `Finpartition.weightedDynJoin`: the weighted dynamical refinement
  $\bigvee_{i=0}^{k-1} (P_i)_T^{(\lceil (\sum_{j \le i} a_j) N \rceil_+)}$.
- `Finpartition.weightedDynJoin_eq_inf_tailJoin_interval`: blockwise decomposition over
  $[t_{i-1}(N), t_i(N))$ in terms of `Finpartition.tailJoin P i`.
- `MeasureTheory.weightedTailCondInfo`: the limiting tail conditional information
  $I_\mu\bigl(\bigvee_{j \ge i} P_j \mid \bigvee_{n \ge 1} T^{-n}(\bigvee_{j \ge i} P_j)\bigr)$.

## Main declarations

- `Finpartition.tailJoin`, `Finpartition.tailJoin_def`, `Finpartition.tailJoin_anti`,
  `Finpartition.measurableSet_of_mem_tailJoin`
- `Finpartition.weightedDynJoin`, `Finpartition.weightedDynJoin_def`,
  `Finpartition.weightedDynJoin_zero`, `Finpartition.measurableSet_of_mem_weightedDynJoin`,
  `Finpartition.inf_range_preimage_add_eq_preimage_dynamicalRefinement`,
  `Finpartition.weightedDynJoin_eq_inf_tailJoin_interval`
- `MeasureTheory.weightedTailCondInfo`, `MeasureTheory.weightedTailCondInfo_def`,
  `MeasureTheory.weightedTailCondInfo_nonneg`, `MeasureTheory.integrable_weightedTailCondInfo`,
  `MeasureTheory.integral_weightedTailCondInfo_eq_dynamicalPartitionEntropy`

## References

* Fangzhou Cai, *Local weighted topological pressure*, arXiv:2307.08021 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Function Set
open scoped ENNReal MeasureTheory Topology

namespace Finpartition

section WeightedJoins

variable {Ω : Type*}

/-- The tail join $\bigvee_{j \ge i} P_j$ of a family of finite partitions of `Set.univ`,
implemented as the common refinement `(Finset.univ.filter (i ≤ ·)).inf P`. -/
noncomputable def tailJoin {k : ℕ} (P : Fin k → Finpartition (Set.univ : Set Ω)) (i : Fin k) :
    Finpartition (Set.univ : Set Ω) :=
  (Finset.univ.filter (i ≤ ·)).inf P

/-- Definitional expansion of `Finpartition.tailJoin`. -/
lemma tailJoin_def {k : ℕ} (P : Fin k → Finpartition (Set.univ : Set Ω)) (i : Fin k) :
    tailJoin P i = (Finset.univ.filter (i ≤ ·)).inf P := rfl

/-- `Finpartition.tailJoin` is antitone in the starting index: if $i \le j$, then `tailJoin P i`
refines `tailJoin P j`. -/
lemma tailJoin_anti {k : ℕ} (P : Fin k → Finpartition (Set.univ : Set Ω)) :
    ∀ ⦃i j : Fin k⦄, i ≤ j → tailJoin P i ≤ tailJoin P j := fun i j hij ↦ by
  rw [tailJoin_def, tailJoin_def]
  refine Finset.le_inf fun x hx ↦ ?_
  have hmem : x ∈ Finset.univ.filter (i ≤ ·) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, hij.trans (Finset.mem_filter.mp hx).2⟩
  exact Finset.inf_le hmem

/-- Every part of `Finpartition.tailJoin P i` is measurable whenever every `P j` is measurable. -/
theorem measurableSet_of_mem_tailJoin [MeasurableSpace Ω] {k : ℕ}
    {P : Fin k → Finpartition (Set.univ : Set Ω)} (hP : ∀ j, ∀ A ∈ (P j).parts, MeasurableSet A)
    (i : Fin k) {A : Set Ω} (hA : A ∈ (tailJoin P i).parts) : MeasurableSet A := by
  classical
  rw [tailJoin_def] at hA
  have hmem : ∀ s : Finset (Fin k), ∀ B ∈ (s.inf P).parts, MeasurableSet B := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro B hB
      rw [Finset.inf_empty] at hB
      exact (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hB)) ▸
        MeasurableSet.univ
    | @insert a s _ ih =>
      intro B hB
      rw [Finset.inf_insert] at hB
      exact Finpartition.measurableSet_of_mem_inf (hP a) ih hB
  exact hmem _ A hA

/-- The weighted dynamical join $\bigvee_{i=0}^{k-1} (P_i)_T^{(\lceil (\sum_{j \le i} a_j) N
\rceil_+)}$ for a dynamical map $T : \Omega \to \Omega$, weight vector `a : Fin k → ℝ`, and
partition tuple `P : Fin k → Finpartition (Set.univ : Set Ω)`. -/
noncomputable def weightedDynJoin {k : ℕ} (T : Ω → Ω) (a : Fin k → ℝ)
    (P : Fin k → Finpartition (Set.univ : Set Ω)) (N : ℕ) : Finpartition (Set.univ : Set Ω) :=
  Finset.univ.inf fun i : Fin k ↦
    (P i).dynamicalRefinement T ⌈(∑ j ∈ Finset.univ.filter (· ≤ i), a j) * (N : ℝ)⌉₊

/-- Definitional expansion of `Finpartition.weightedDynJoin`. -/
lemma weightedDynJoin_def {k : ℕ} (T : Ω → Ω) (a : Fin k → ℝ)
    (P : Fin k → Finpartition (Set.univ : Set Ω)) (N : ℕ) :
    weightedDynJoin T a P N = Finset.univ.inf fun i : Fin k ↦
      (P i).dynamicalRefinement T ⌈(∑ j ∈ Finset.univ.filter (· ≤ i), a j) * (N : ℝ)⌉₊ := rfl

/-- At $N = 0$, the weighted dynamical join collapses to the indiscrete partition `⊤`. -/
@[simp]
lemma weightedDynJoin_zero {k : ℕ} (T : Ω → Ω) (a : Fin k → ℝ)
    (P : Fin k → Finpartition (Set.univ : Set Ω)) :
    weightedDynJoin T a P 0 = ⊤ := by
  rw [weightedDynJoin_def]
  simp [Finpartition.dynamicalRefinement_zero]

/-- Every part of `Finpartition.weightedDynJoin T a P N` is measurable whenever $T$ and every
`P i` are measurable. -/
theorem measurableSet_of_mem_weightedDynJoin [MeasurableSpace Ω] {k : ℕ} {T : Ω → Ω}
    (hT : Measurable T) (a : Fin k → ℝ) {P : Fin k → Finpartition (Set.univ : Set Ω)}
    (hP : ∀ i, ∀ A ∈ (P i).parts, MeasurableSet A) (N : ℕ) {A : Set Ω}
    (hA : A ∈ (weightedDynJoin T a P N).parts) : MeasurableSet A := by
  classical
  rw [weightedDynJoin_def] at hA
  have hmem : ∀ s : Finset (Fin k),
      ∀ B ∈ (s.inf fun i : Fin k ↦
        (P i).dynamicalRefinement T ⌈(∑ j ∈ Finset.univ.filter (· ≤ i), a j) * (N : ℝ)⌉₊).parts,
      MeasurableSet B := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro B hB
      rw [Finset.inf_empty] at hB
      exact (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hB)) ▸
        MeasurableSet.univ
    | @insert i s _ ih =>
      intro B hB
      rw [Finset.inf_insert] at hB
      exact Finpartition.measurableSet_of_mem_inf
        (fun _ hC ↦ (P i).measurableSet_of_mem_dynamicalRefinement (hP i) hT _ hC) ih hB
  exact hmem _ A hA

private noncomputable def intervalJoin (T : Ω → Ω) (Q : Finpartition (Set.univ : Set Ω))
    (m n : ℕ) : Finpartition (Set.univ : Set Ω) :=
  (Finset.Ico m n).inf fun r ↦ Q.preimage (T^[r])

private lemma intervalJoin_zero (T : Ω → Ω) (Q : Finpartition (Set.univ : Set Ω)) (n : ℕ) :
    intervalJoin T Q 0 n = Q.dynamicalRefinement T n := by
  rw [intervalJoin, Nat.Ico_zero_eq_range]
  induction n with
  | zero => simp [Finpartition.dynamicalRefinement_zero]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.inf_insert, ih, inf_comm,
      Finpartition.dynamicalRefinement_add, Finpartition.dynamicalRefinement_one]

private lemma intervalJoin_add_eq (T : Ω → Ω) (Q : Finpartition (Set.univ : Set Ω))
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    intervalJoin T Q a b ⊓ intervalJoin T Q b c = intervalJoin T Q a c := by
  rw [intervalJoin, intervalJoin, intervalJoin, ← Finset.inf_union,
    Finset.Ico_union_Ico_eq_Ico hab hbc]

private lemma intervalJoin_eq_preimage_dynamicalRefinement (T : Ω → Ω)
    (Q : Finpartition (Set.univ : Set Ω)) {a b : ℕ} (hab : a ≤ b) :
    intervalJoin T Q a b = (Q.dynamicalRefinement T (b - a)).preimage (T^[a]) := by
  rw [intervalJoin]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero =>
    rw [add_zero, Finset.Ico_self, Finset.inf_empty, Finpartition.dynamicalRefinement_zero,
      Finpartition.preimage_top]
  | succ d ih =>
    have hico : Finset.Ico a (a + (d + 1)) = insert (a + d) (Finset.Ico a (a + d)) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hico, Finset.inf_insert, ih (Nat.le_add_right a d), inf_comm,
      Finpartition.dynamicalRefinement_add, Finpartition.dynamicalRefinement_one,
      Finpartition.preimage_inf, ← Finpartition.preimage_comp, ← Function.iterate_add,
      Nat.add_comm d a]

/-- For $a \le b$, the range refinement $\bigvee_{r=0}^{b-a-1} T^{-(a+r)} Q$ equals
$T^{-a}(Q_T^{(b - a)})$. -/
lemma inf_range_preimage_add_eq_preimage_dynamicalRefinement (T : Ω → Ω)
    (Q : Finpartition (Set.univ : Set Ω)) {a b : ℕ} (hab : a ≤ b) :
    (Finset.range (b - a)).inf (fun r ↦ Q.preimage (T^[a + r])) =
      (Q.dynamicalRefinement T (b - a)).preimage (T^[a]) := by
  rw [← intervalJoin_eq_preimage_dynamicalRefinement T Q hab, intervalJoin]
  rw [show Finset.Ico a b = (Finset.range (b - a)).image (a + ·) by
    ext x; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    exact ⟨fun hx ↦ ⟨x - a, by omega, by omega⟩, by rintro ⟨r, hr, rfl⟩; omega⟩,
    Finset.inf_image]; rfl

private lemma intervalJoin_tailJoin (T : Ω → Ω) {k : ℕ}
    (P : Fin k → Finpartition (Set.univ : Set Ω)) (i : Fin k) (a b : ℕ) :
    intervalJoin T (tailJoin P i) a b =
      (Finset.univ.filter (i ≤ ·)).inf fun j ↦ intervalJoin T (P j) a b := by
  classical
  rw [intervalJoin, tailJoin_def]
  induction (Finset.univ.filter (i ≤ ·)) using Finset.induction with
  | empty =>
    simp only [Finset.inf_empty, Finpartition.preimage_top, Finset.inf_top]
  | @insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, ← ih]
    have hpre : (Finset.Ico a b).inf (fun r ↦ (P j ⊓ s.inf P).preimage (T^[r])) =
        (Finset.Ico a b).inf
          ((fun r ↦ (P j).preimage (T^[r])) ⊓ fun r ↦ (s.inf P).preimage (T^[r])) :=
      Finset.inf_congr rfl fun r _ ↦ Finpartition.preimage_inf _ _ _
    rw [hpre, Finset.inf_inf]
    rfl

private noncomputable def blockEndpoint {k : ℕ} (a : Fin k → ℝ) (N : ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 0
  else ⌈(∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < i), a j) * (N : ℝ)⌉₊

private lemma blockEndpoint_zero {k : ℕ} (a : Fin k → ℝ) (N : ℕ) :
    blockEndpoint a N 0 = 0 := by
  simp [blockEndpoint]

private lemma blockEndpoint_succ {k : ℕ} (a : Fin k → ℝ) (N : ℕ) (i : Fin k) :
    blockEndpoint a N (i.val + 1) = ⌈(∑ j ∈ Finset.univ.filter (· ≤ i), a j) * (N : ℝ)⌉₊ := by
  simp only [blockEndpoint, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  rw [show Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < i.val + 1) =
    Finset.univ.filter (· ≤ i) from by ext j; simp only [Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.le_def, Nat.lt_succ_iff]]

private lemma blockEndpoint_mono {k : ℕ} {a : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) (N : ℕ) :
    Monotone (blockEndpoint a N) := by
  intro m n hmn
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [blockEndpoint_zero]; exact Nat.zero_le _
  · have hn0 : n ≠ 0 := by omega
    simp only [blockEndpoint, hm0, hn0, ↓reduceIte]
    refine Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg N))
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.trans_le hmn⟩)
      fun j _ _ ↦ ha j

/-- **Interval decomposition of `weightedDynJoin`**: when `∀ i, 0 ≤ a i`, the weighted dynamical
join $\bigvee_{i=0}^{k-1} (P_i)_T^{(t_i(N))}$ decomposes blockwise over $[t_{i-1}(N), t_i(N))$
as $\bigvee_{i=0}^{k-1} \bigvee_{r = t_{i-1}(N)}^{t_i(N) - 1} T^{-r}(\mathrm{tailJoin}\, P\, i)$,
where $t_{-1}(N) = 0$ and $t_i(N) = \lceil (\sum_{j \le i} a_j) N \rceil_+$. -/
theorem weightedDynJoin_eq_inf_tailJoin_interval {k : ℕ} (T : Ω → Ω) {a : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (P : Fin k → Finpartition (Set.univ : Set Ω)) (N : ℕ) :
    weightedDynJoin T a P N = Finset.univ.inf fun i : Fin k ↦
      ((tailJoin P i).dynamicalRefinement T
        (⌈(∑ j ∈ Finset.univ.filter (· ≤ i), a j) * (N : ℝ)⌉₊ -
          if (i : ℕ) = 0 then 0
          else ⌈(∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < i), a j) * (N : ℝ)⌉₊)).preimage
        (T^[if (i : ℕ) = 0 then 0
          else ⌈(∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < i), a j) * (N : ℝ)⌉₊]) := by
  classical
  have hL : weightedDynJoin T a P N = Finset.univ.inf fun i : Fin k ↦
      (P i).dynamicalRefinement T (blockEndpoint a N (i.val + 1)) := by
    rw [weightedDynJoin_def]
    refine Finset.inf_congr rfl fun i _ ↦ ?_
    rw [blockEndpoint_succ]
  have hR : (Finset.univ.inf fun i : Fin k ↦
      ((tailJoin P i).dynamicalRefinement T
        (⌈(∑ j ∈ Finset.univ.filter (· ≤ i), a j) * (N : ℝ)⌉₊ -
          if (i : ℕ) = 0 then 0
          else ⌈(∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < i), a j) * (N : ℝ)⌉₊)).preimage
        (T^[if (i : ℕ) = 0 then 0
          else ⌈(∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < i), a j) * (N : ℝ)⌉₊])) =
      Finset.univ.inf fun i : Fin k ↦
        intervalJoin T (tailJoin P i) (blockEndpoint a N i.val) (blockEndpoint a N (i.val +
            1)) := by
    refine Finset.inf_congr rfl fun i _ ↦ ?_
    have hle : blockEndpoint a N i.val ≤ blockEndpoint a N (i.val + 1) :=
      blockEndpoint_mono ha N (Nat.le_succ i.val)
    rw [intervalJoin_eq_preimage_dynamicalRefinement T (tailJoin P i) hle, blockEndpoint_succ]
    rfl
  rw [hL, hR]
  have hL_int : Finset.univ.inf (fun i : Fin k ↦
      (P i).dynamicalRefinement T (blockEndpoint a N (i.val + 1))) =
      Finset.univ.inf fun j : Fin k ↦
        (Finset.univ.filter (· ≤ j)).inf fun i : Fin k ↦
          intervalJoin T (P j) (blockEndpoint a N i.val) (blockEndpoint a N (i.val + 1)) := by
    refine Finset.inf_congr rfl fun j _ ↦ ?_
    rw [← intervalJoin_zero T (P j) (blockEndpoint a N (j.val + 1))]
    have hsplit : ∀ m : ℕ, m ≤ k →
        intervalJoin T (P j) 0 (blockEndpoint a N m) =
          (Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < m)).inf fun i : Fin k ↦
            intervalJoin T (P j) (blockEndpoint a N i.val) (blockEndpoint a N (i.val + 1)) := by
      intro m hm
      induction m with
      | zero =>
        simp [blockEndpoint_zero, intervalJoin]
      | succ m ih =>
        have hm_le : m ≤ k := Nat.le_of_succ_le hm
        have hlt : m < k := hm
        have h0m : 0 ≤ blockEndpoint a N m := Nat.zero_le _
        have hmm : blockEndpoint a N m ≤ blockEndpoint a N (m + 1) :=
          blockEndpoint_mono ha N (Nat.le_succ m)
        rw [← intervalJoin_add_eq T (P j) h0m hmm, ih hm_le]
        have hf : Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < m + 1) =
            insert ⟨m, hlt⟩ (Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < m)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hf, Finset.inf_insert, inf_comm]
    have heq := hsplit (j.val + 1) j.isLt
    rw [heq]
    refine Finset.inf_congr ?_ fun _ _ ↦ rfl
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
  rw [hL_int]
  simp_rw [intervalJoin_tailJoin]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf fun i _ ↦ Finset.le_inf fun j hj ↦ ?_
    have hij : i ≤ j := (Finset.mem_filter.mp hj).2
    have h1 := Finset.inf_le (f := fun j : Fin k ↦ (Finset.univ.filter (· ≤ j)).inf fun i : Fin k ↦
      intervalJoin T (P j) (blockEndpoint a N i.val) (blockEndpoint a N (i.val + 1)))
      (Finset.mem_univ j)
    have h2 : (Finset.univ.filter (· ≤ j)).inf (fun i : Fin k ↦
        intervalJoin T (P j) (blockEndpoint a N i.val) (blockEndpoint a N (i.val + 1))) ≤
        intervalJoin T (P j) (blockEndpoint a N i.val) (blockEndpoint a N (i.val + 1)) :=
      Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩)
    exact h1.trans h2
  · refine Finset.le_inf fun j _ ↦ Finset.le_inf fun i hi ↦ ?_
    have hij : i ≤ j := (Finset.mem_filter.mp hi).2
    have h1 := Finset.inf_le (f := fun i : Fin k ↦ (Finset.univ.filter (i ≤ ·)).inf fun j : Fin k ↦
      intervalJoin T (P j) (blockEndpoint a N i.val) (blockEndpoint a N (i.val + 1)))
      (Finset.mem_univ i)
    have h2 := Finset.inf_le (f := fun j : Fin k ↦
      intervalJoin T (P j) (blockEndpoint a N i.val) (blockEndpoint a N (i.val + 1)))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)
    exact h1.trans h2

end WeightedJoins

end Finpartition

namespace MeasureTheory

section WeightedTailCondInfo

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Limiting tail conditional information function
$F_i(\omega) = I_\mu\bigl(\bigvee_{j \ge i} P_j \mid
\bigvee_{n \ge 1} T^{-n}(\bigvee_{j \ge i} P_j)\bigr)(\omega)$
for index $i : \mathrm{Fin}\, k$. -/
noncomputable def weightedTailCondInfo {k : ℕ} (T : Ω → Ω) (μ : Measure Ω)
    (P : Fin k → Finpartition (Set.univ : Set Ω)) (i : Fin k) : Ω → ℝ :=
  condInfoFun (⨆ n : ℕ, futureSigma T (Finpartition.tailJoin P i) n) μ
    (Finpartition.tailJoin P i)

/-- Definitional expansion of `MeasureTheory.weightedTailCondInfo`. -/
lemma weightedTailCondInfo_def {k : ℕ} (T : Ω → Ω) (μ : Measure Ω)
    (P : Fin k → Finpartition (Set.univ : Set Ω)) (i : Fin k) :
    weightedTailCondInfo T μ P i =
      condInfoFun (⨆ n : ℕ, futureSigma T (Finpartition.tailJoin P i) n) μ
        (Finpartition.tailJoin P i) := rfl

/-- `MeasureTheory.weightedTailCondInfo` is everywhere nonnegative. -/
lemma weightedTailCondInfo_nonneg {k : ℕ} (T : Ω → Ω) (μ : Measure Ω)
    (P : Fin k → Finpartition (Set.univ : Set Ω)) (i : Fin k) (ω : Ω) :
    0 ≤ weightedTailCondInfo T μ P i ω :=
  condInfoFun_nonneg _ μ _ ω

/-- `MeasureTheory.weightedTailCondInfo` is integrable on any probability space whenever $T$ and
every $P_j$ are measurable. -/
lemma integrable_weightedTailCondInfo {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℕ}
    {T : Ω → Ω} (hT : Measurable T) {P : Fin k → Finpartition (Set.univ : Set Ω)}
    (hP : ∀ j, ∀ A ∈ (P j).parts, MeasurableSet A) (i : Fin k) :
    Integrable (weightedTailCondInfo T μ P i) μ :=
  integrable_condInfoFun_iSup hT fun _ hA ↦ Finpartition.measurableSet_of_mem_tailJoin hP i hA

/-- Integrating `MeasureTheory.weightedTailCondInfo` recovers the dynamical partition entropy of
the tail join $\bigvee_{j \ge i} P_j$. -/
theorem integral_weightedTailCondInfo_eq_dynamicalPartitionEntropy {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {P : Fin k → Finpartition (Set.univ : Set Ω)}
    (hP : ∀ j, ∀ A ∈ (P j).parts, MeasurableSet A) (i : Fin k) :
    ∫ ω, weightedTailCondInfo T μ P i ω ∂μ =
      dynamicalPartitionEntropy T μ (Finpartition.tailJoin P i) :=
  hT.integral_condInfoFun_iSup_eq_dynamicalPartitionEntropy fun _ hA ↦
    Finpartition.measurableSet_of_mem_tailJoin hP i hA

end WeightedTailCondInfo

end MeasureTheory
