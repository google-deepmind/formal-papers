module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.WeightedDiscrepancy

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strip Partitioning and Rescaling for `(t, m, s)`-Nets

This module provides base-`b` coordinate strip rescaling (`QMC.stripNet`) for `(t, m, s)`-nets,
proves that each rescaled strip forms a `(t, m - 1, s)`-net (`QMC.stripNet_isTMSNet`), and
establishes the strip decomposition formulas (`QMC.localDiscrepancy_strip_decomp` and
`QMC.localDiscrepancy_strip_full_decomp`) used in both the 2D Bellman induction and the general
`s`-dimensional Faure--Kritzer induction.

## Main declarations

- `QMC.pointCount_mono`, `QMC.pointCount_axisBox_update_one`: box monotonicity and exact counts on
  elementary axis-aligned slabs.
- `QMC.stripNet`, `QMC.stripNet_isTMSNet`: rescaled base-`b` strip subconfigurations preserving
  the `(t, m - 1, s)`-net property.
- `QMC.localDiscrepancy_strip_decomp`, `QMC.localDiscrepancy_strip_full_decomp`: exact
  decomposition of `localDiscrepancy` across base-`b` strips along any coordinate `i₀`.

## References

* Vishnupriya Anupindi, Peter Kritzer, *Reduced digital nets*, arXiv:2501.13659 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace QMC

/-- Monotonicity of `pointCount` under set inclusion. -/
theorem pointCount_mono {d N : ℕ} (P : Fin N → Fin d → ℝ)
    {A B : Set (Fin d → ℝ)} (hAB : A ⊆ B) :
    NumberTheory.Discrepancy.pointCount P A ≤ NumberTheory.Discrepancy.pointCount P B := by
  classical
  simp only [NumberTheory.Discrepancy.pointCount_eq_card_filter]
  refine Finset.card_le_card fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact hAB hk

private lemma exists_orderEmbOfFin_eq {α : Type*} [LinearOrder α] {s : Finset α}
    {m : ℕ} (hm : s.card = m) {k : α} (hk : k ∈ s) :
    ∃ r : Fin m, s.orderEmbOfFin hm r = k := by
  let e := s.orderIsoOfFin hm
  refine ⟨e.symm ⟨k, hk⟩, ?_⟩
  rw [← Finset.coe_orderIsoOfFin_apply s hm (e.symm ⟨k, hk⟩)]
  exact congrArg Subtype.val (e.apply_symm_apply ⟨k, hk⟩)

/-- Exact point count of a `(t, m, s)`-net inside a full-unit box whose `i₀`-th coordinate is
restricted to `[0, K / b^r)` for `r ≤ m - t` and `K ≤ b^r`. -/
theorem pointCount_axisBox_update_one {b t m s : ℕ} {Q : Fin (b ^ m) → Fin s → ℝ}
    (hb : 1 < b) (hQ : IsTMSNet b t m s Q) (i₀ : Fin s) {r K : ℕ} (hr : r ≤ m - t)
    (hK : K ≤ b ^ r) :
    NumberTheory.Discrepancy.pointCount Q
        (NumberTheory.Discrepancy.axisBox 0
          (Function.update (fun _ ↦ (1 : ℝ)) i₀ ((K : ℝ) / (b : ℝ) ^ r))) =
      K * b ^ (m - r) := by
  classical
  have htm : t ≤ m := hQ.le
  have hbpos : (0 : ℝ) < b := by positivity
  have hbrpos : (0 : ℝ) < (b : ℝ) ^ r := by positivity
  have hQ' : IsTMSNet b (m - r) m s Q := hQ.mono hb (by omega) (Nat.sub_le m r)
  let S : ℕ → Finset (Fin (b ^ m)) := fun u ↦
    Finset.univ.filter fun k ↦
      Q k ∈ elemInterval b s (Function.update 0 i₀ u) (Function.update 0 i₀ r)
  have hS_card : ∀ u ∈ Finset.range K, (S u).card = b ^ (m - r) := by
    intro u hu
    rw [Finset.mem_range] at hu
    have ha : ∀ i, Function.update (0 : Fin s → ℕ) i₀ u i <
        b ^ Function.update (0 : Fin s → ℕ) i₀ r i := by
      intro i; by_cases hi : i = i₀
      · subst hi; simp [hu.trans_le hK]
      · simp [Function.update_of_ne hi]
    have hd : ∑ i : Fin s, Function.update (0 : Fin s → ℕ) i₀ r i = m - (m - r) := by
      rw [Finset.sum_update_of_mem (Finset.mem_univ i₀)]
      simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]
      omega
    have hpc := hQ'.pointCount_elemInterval ha hd
    rwa [NumberTheory.Discrepancy.pointCount_eq_card_filter] at hpc
  have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint S := by
    intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, mem_elemInterval,
      Set.mem_Ico] at hk₁ hk₂
    have h1 := hk₁ i₀
    have h2 := hk₂ i₀
    simp only [Function.update_self] at h1 h2
    rcases lt_trichotomy u₁ u₂ with hlt | heq | hgt
    · have hu12 : ((u₁ : ℝ) + 1) ≤ (u₂ : ℝ) := by exact_mod_cast hlt
      have hdiv : (((u₁ : ℝ) + 1) / (b : ℝ) ^ r) ≤ (u₂ : ℝ) / (b : ℝ) ^ r := by gcongr
      linarith [h1.2, h2.1]
    · exact hne heq
    · have hu21 : ((u₂ : ℝ) + 1) ≤ (u₁ : ℝ) := by exact_mod_cast hgt
      have hdiv : (((u₂ : ℝ) + 1) / (b : ℝ) ^ r) ≤ (u₁ : ℝ) / (b : ℝ) ^ r := by gcongr
      linarith [h1.1, h2.2]
  have hfilt :
      Finset.univ.filter (fun k : Fin (b ^ m) ↦
        Q k ∈ NumberTheory.Discrepancy.axisBox 0
          (Function.update (fun _ ↦ (1 : ℝ)) i₀ ((K : ℝ) / (b : ℝ) ^ r))) =
        (Finset.range K).biUnion S := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      S, NumberTheory.Discrepancy.mem_axisBox, mem_elemInterval, Pi.zero_apply, Set.mem_Ico]
    have hqk := hQ.mem_halfOpenUnitCube k
    rw [halfOpenUnitCube_def, Set.mem_pi] at hqk
    constructor
    · intro h
      have hi0 := h i₀
      rw [Function.update_self] at hi0
      let u := Nat.floor (Q k i₀ * (b : ℝ) ^ r)
      have hu_lt : u < K := by
        rw [Nat.floor_lt (mul_nonneg hi0.1 hbrpos.le)]
        exact (lt_div_iff₀ hbrpos).1 hi0.2
      refine ⟨u, hu_lt, fun i ↦ ?_⟩
      by_cases hi : i = i₀
      · subst hi
        simp only [Function.update_self]
        refine ⟨(div_le_iff₀ hbrpos).2 (Nat.floor_le (mul_nonneg hi0.1 hbrpos.le)),
          (lt_div_iff₀ hbrpos).2 (Nat.lt_floor_add_one _)⟩
      · simp only [Function.update_of_ne hi, Pi.zero_apply, pow_zero, Nat.cast_zero,
          zero_add, div_one]
        exact hqk i (Set.mem_univ _)
    · rintro ⟨u, hu_lt, hu_mem⟩ i
      have hui := hu_mem i
      by_cases hi : i = i₀
      · subst hi
        simp only [Function.update_self] at hui ⊢
        have hu1 : ((u : ℝ) + 1) ≤ (K : ℝ) := by exact_mod_cast hu_lt
        have hu_div : (0 : ℝ) ≤ (u : ℝ) / (b : ℝ) ^ r := by positivity
        have hu1_div : ((u : ℝ) + 1) / (b : ℝ) ^ r ≤ (K : ℝ) / (b : ℝ) ^ r := by gcongr
        exact ⟨hu_div.trans hui.1, hui.2.trans_le hu1_div⟩
      · simp only [Function.update_of_ne hi, Pi.zero_apply, pow_zero, Nat.cast_zero,
          zero_add, div_one] at hui ⊢
        exact hui
  rw [NumberTheory.Discrepancy.pointCount_eq_card_filter, hfilt, Finset.card_biUnion hdisj]
  calc ∑ u ∈ Finset.range K, (S u).card
      = ∑ _u ∈ Finset.range K, b ^ (m - r) := Finset.sum_congr rfl hS_card
    _ = K * b ^ (m - r) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private noncomputable def stripIndices {b m s : ℕ} (P : Fin (b ^ m) → Fin s → ℝ)
    (i₀ : Fin s) (u : ℕ) : Finset (Fin (b ^ m)) := by
  classical
  exact Finset.univ.filter fun k ↦
    P k ∈ elemInterval b s (Function.update 0 i₀ u) (Function.update 0 i₀ 1)

private lemma mem_stripIndices {b m s : ℕ} {P : Fin (b ^ m) → Fin s → ℝ}
    (hP : ∀ k, P k ∈ halfOpenUnitCube s) (i₀ : Fin s) (u : ℕ) (k : Fin (b ^ m)) :
    k ∈ stripIndices P i₀ u ↔
      (u : ℝ) / (b : ℝ) ≤ P k i₀ ∧ P k i₀ < ((u + 1 : ℕ) : ℝ) / (b : ℝ) := by
  classical
  simp only [stripIndices, Finset.mem_filter, Finset.mem_univ, true_and, mem_elemInterval,
    Set.mem_Ico]
  have hpk := hP k
  rw [halfOpenUnitCube_def, Set.mem_pi] at hpk
  constructor
  · intro h
    have hi := h i₀
    simp only [Function.update_self, pow_one] at hi
    push_cast; exact hi
  · intro h i
    by_cases hi : i = i₀
    · subst hi; simp only [Function.update_self, pow_one]; push_cast at h; exact h
    · simp only [Function.update_of_ne hi, Pi.zero_apply, pow_zero, Nat.cast_zero, zero_add,
        div_one]
      simpa only [zero_div] using Set.mem_Ico.1 (hpk i (Set.mem_univ _))

private lemma stripIndices_card {b t m s : ℕ} {P : Fin (b ^ m) → Fin s → ℝ}
    (hb : 1 < b) (htm : t < m) (hP : IsTMSNet b t m s P) (i₀ : Fin s) {u : ℕ} (hu : u < b) :
    (stripIndices P i₀ u).card = b ^ (m - 1) := by
  classical
  have hP' : IsTMSNet b (m - 1) m s P := hP.mono hb (by omega) (Nat.sub_le m 1)
  have ha : ∀ i, Function.update (0 : Fin s → ℕ) i₀ u i <
      b ^ Function.update (0 : Fin s → ℕ) i₀ 1 i := by
    intro i; by_cases hi : i = i₀
    · subst hi; simpa using hu
    · simp [Function.update_of_ne hi]
  have hd : ∑ i : Fin s, Function.update (0 : Fin s → ℕ) i₀ 1 i = m - (m - 1) := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ i₀)]
    simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]
    omega
  have hpc := hP'.pointCount_elemInterval ha hd
  rw [NumberTheory.Discrepancy.pointCount_eq_card_filter] at hpc
  exact hpc

/-- Rescaled `u`-th base-`b` strip of `P` along coordinate `i₀`, yielding `b ^ (m - 1)` points
in `[0, 1)^s` when `u < b` and `t < m`. -/
noncomputable def stripNet {b t m s : ℕ} {P : Fin (b ^ m) → Fin s → ℝ}
    (hb : 1 < b) (htm : t < m) (hP : IsTMSNet b t m s P) (i₀ : Fin s) (u : ℕ) :
    Fin (b ^ (m - 1)) → Fin s → ℝ :=
  if hu : u < b then
    let idx := (stripIndices P i₀ u).orderEmbOfFin (stripIndices_card hb htm hP i₀ hu)
    fun r i ↦ if i = i₀ then P (idx r) i₀ * (b : ℝ) - (u : ℝ) else P (idx r) i
  else fun _ _ ↦ 0

/-- Each rescaled strip `stripNet hb htm hP i₀ u` (`u < b`) is a `(t, m - 1, s)`-net in base `b`. -/
theorem stripNet_isTMSNet {b t m s : ℕ} {P : Fin (b ^ m) → Fin s → ℝ}
    (hb : 1 < b) (htm : t < m) (hP : IsTMSNet b t m s P) (i₀ : Fin s) {u : ℕ} (hu : u < b) :
    IsTMSNet b t (m - 1) s (stripNet hb htm hP i₀ u) := by
  classical
  have hbpos : (0 : ℝ) < b := by positivity
  have hcard := stripIndices_card hb htm hP i₀ hu
  let idx := (stripIndices P i₀ u).orderEmbOfFin hcard
  have hstrip_eq : ∀ r i, stripNet hb htm hP i₀ u r i =
      if i = i₀ then P (idx r) i₀ * (b : ℝ) - (u : ℝ) else P (idx r) i := fun r i ↦ by
    simp only [stripNet, dite_eq_left hu, idx]
  have hmem_cube : ∀ r, stripNet hb htm hP i₀ u r ∈ halfOpenUnitCube s := by
    intro r
    rw [halfOpenUnitCube_def, Set.mem_pi]
    intro i _
    rw [hstrip_eq]
    have hr_mem : idx r ∈ stripIndices P i₀ u := Finset.orderEmbOfFin_mem _ hcard r
    have hpk := hP.mem_halfOpenUnitCube (idx r)
    rw [halfOpenUnitCube_def, Set.mem_pi] at hpk
    by_cases hi : i = i₀
    · subst hi
      rw [ite_eq_left rfl]
      have hbounds := (mem_stripIndices hP.mem_halfOpenUnitCube i u (idx r)).1 hr_mem
      have hlo : (u : ℝ) ≤ P (idx r) i * b := (div_le_iff₀ hbpos).1 hbounds.1
      have hhi : P (idx r) i * b < (u : ℝ) + 1 := by
        have := (lt_div_iff₀ hbpos).1 hbounds.2
        push_cast at this; exact this
      exact ⟨by linarith, by linarith⟩
    · rw [ite_eq_right hi]
      exact hpk i (Set.mem_univ _)
  refine (isTMSNet_iff b t (m - 1) s _).2
    ⟨hP.one_le_dim, by omega, hmem_cube, fun a' d' ha' hd' ↦ ?_⟩
  let a := Function.update a' i₀ (u * b ^ d' i₀ + a' i₀)
  let d := Function.update d' i₀ (d' i₀ + 1)
  have ha : ∀ i, a i < b ^ d i := by
    intro i; by_cases hi : i = i₀
    · subst hi
      simp only [a, d, Function.update_self, pow_succ']
      have h1 : u * b ^ d' i + a' i < (u + 1) * b ^ d' i := by
        rw [add_mul, one_mul]; exact Nat.add_lt_add_left (ha' i) _
      have h2 : (u + 1) * b ^ d' i ≤ b * b ^ d' i := Nat.mul_le_mul_right _ hu
      omega
    · simp only [a, d, Function.update_of_ne hi]; exact ha' i
  have hd : ∑ i : Fin s, d i = m - t := by
    have hsum := Finset.sum_update_of_mem (Finset.mem_univ i₀) d' (d' i₀ + 1)
    have hsplit : ∑ i : Fin s, d' i = d' i₀ + ∑ i ∈ Finset.univ.erase i₀, d' i :=
      (Finset.add_sum_erase Finset.univ d' (Finset.mem_univ i₀)).symm
    dsimp only [d]
    rw [hsum, Finset.sdiff_singleton_eq_erase]
    omega
  have hpcP := hP.pointCount_elemInterval ha hd
  have hfilt_eq :
      (Finset.univ.filter fun r : Fin (b ^ (m - 1)) ↦
          stripNet hb htm hP i₀ u r ∈ elemInterval b s a' d').map idx.toEmbedding =
        Finset.univ.filter fun k : Fin (b ^ m) ↦ P k ∈ elemInterval b s a d := by
    ext k
    simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_elemInterval, Set.mem_Ico]
    have hbd0 : (0 : ℝ) < (b : ℝ) ^ d' i₀ := by positivity
    have hbd1 : (0 : ℝ) < (b : ℝ) ^ (d' i₀ + 1) := by positivity
    constructor
    · rintro ⟨r, hr, rfl⟩ i
      have hri := hr i
      rw [hstrip_eq] at hri
      by_cases hi : i = i₀
      · subst hi
        simp only [ite_true] at hri
        simp only [a, d, Function.update_self, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
          pow_succ']
        have hlo : (u : ℝ) * (b : ℝ) ^ d' i + (a' i : ℝ) ≤
            (P (idx r) i * b - u) * (b : ℝ) ^ d' i + u * (b : ℝ) ^ d' i := by
          linarith [(div_le_iff₀ hbd0).1 hri.1]
        have hhi : (P (idx r) i * b - u) * (b : ℝ) ^ d' i + u * (b : ℝ) ^ d' i <
            (u : ℝ) * (b : ℝ) ^ d' i + ((a' i : ℝ) + 1) := by
          have := (lt_div_iff₀ hbd0).1 hri.2
          linarith
        have hmul_eq : (P (idx r) i * b - u) * (b : ℝ) ^ d' i + u * (b : ℝ) ^ d' i =
            P (idx r) i * ((b : ℝ) * (b : ℝ) ^ d' i) := by ring
        rw [hmul_eq] at hlo hhi
        exact ⟨(div_le_iff₀ (by positivity)).2 hlo, (lt_div_iff₀ (by positivity)).2 (by linarith)⟩
      · simp only [ite_eq_right hi] at hri
        simpa only [a, d, Function.update_of_ne hi] using hri
    · intro hk
      have hk_i0 := hk i₀
      simp only [a, d, Function.update_self] at hk_i0
      have hk_strip : k ∈ stripIndices P i₀ u := by
        refine (mem_stripIndices hP.mem_halfOpenUnitCube i₀ u k).2 ⟨?_, ?_⟩
        · have hlow : (u : ℝ) / b ≤ ((u * b ^ d' i₀ + a' i₀ : ℕ) : ℝ) / (b : ℝ) ^ (d' i₀ + 1) := by
            rw [div_le_div_iff₀ hbpos hbd1, pow_succ']
            push_cast
            nlinarith [hbd0.le]
          exact hlow.trans hk_i0.1
        · have hup : (((u * b ^ d' i₀ + a' i₀ : ℕ) : ℝ) + 1) / (b : ℝ) ^ (d' i₀ + 1) ≤
              ((u + 1 : ℕ) : ℝ) / b := by
            rw [div_le_div_iff₀ hbd1 hbpos, pow_succ']
            push_cast
            have ha'_le : ((a' i₀ + 1 : ℕ) : ℝ) ≤ (b : ℝ) ^ d' i₀ := by exact_mod_cast ha' i₀
            push_cast at ha'_le
            nlinarith
          exact hk_i0.2.trans_le hup
      obtain ⟨r, hr_eq⟩ := exists_orderEmbOfFin_eq hcard hk_strip
      refine ⟨r, fun i ↦ ?_, hr_eq⟩
      rw [hstrip_eq]
      have hki := hk i
      by_cases hi : i = i₀
      · subst hi
        rw [ite_eq_left rfl, hr_eq]
        simp only [a, d, Function.update_self, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
          pow_succ'] at hki
        have hlo := (div_le_iff₀ (by positivity)).1 hki.1
        have hhi := (lt_div_iff₀ (by positivity)).1 hki.2
        have hlo' : (a' i : ℝ) ≤ (P k i * b - u) * (b : ℝ) ^ d' i := by linarith
        have hhi' : (P k i * b - u) * (b : ℝ) ^ d' i < (a' i : ℝ) + 1 := by linarith
        exact ⟨(div_le_iff₀ hbd0).2 hlo', (lt_div_iff₀ hbd0).2 hhi'⟩
      · rw [ite_eq_right hi, hr_eq]
        simpa only [a, d, Function.update_of_ne hi] using hki
  rw [NumberTheory.Discrepancy.pointCount_eq_card_filter, ← Finset.card_map idx.toEmbedding,
    hfilt_eq, ← NumberTheory.Discrepancy.pointCount_eq_card_filter]
  exact hpcP

private noncomputable def stripBoxFilter {b t m s : ℕ} {P : Fin (b ^ m) → Fin s → ℝ}
    (hb : 1 < b) (htm : t < m) (hP : IsTMSNet b t m s P) (i₀ : Fin s)
    (y : Fin s → ℝ) (r : ℕ) : Finset (Fin (b ^ m)) := by
  classical
  exact if hr : r < b then
    let idx := (stripIndices P i₀ r).orderEmbOfFin (stripIndices_card hb htm hP i₀ hr)
    (Finset.univ.filter fun q : Fin (b ^ (m - 1)) ↦
      stripNet hb htm hP i₀ r q ∈ NumberTheory.Discrepancy.axisBox 0 y).map idx.toEmbedding
  else ∅

private lemma stripBoxFilter_sub {b t m s : ℕ} {P : Fin (b ^ m) → Fin s → ℝ}
    (hb : 1 < b) (htm : t < m) (hP : IsTMSNet b t m s P) (i₀ : Fin s)
    {y : Fin s → ℝ} {r : ℕ} (hr : r < b) {k : Fin (b ^ m)}
    (hk : k ∈ stripBoxFilter hb htm hP i₀ y r) :
    k ∈ stripIndices P i₀ r ∧ ∀ i ≠ i₀, P k i ∈ Set.Ico 0 (y i) := by
  classical
  simp only [stripBoxFilter, dite_eq_left hr, Finset.mem_map, RelEmbedding.coe_toEmbedding,
    Finset.mem_filter, Finset.mem_univ, true_and] at hk
  rcases hk with ⟨q, hq, rfl⟩
  refine ⟨Finset.orderEmbOfFin_mem _ _ q, fun i hi ↦ ?_⟩
  have hqi := NumberTheory.Discrepancy.mem_axisBox.1 hq i
  simp only [Pi.zero_apply, stripNet, dite_eq_left hr, ite_eq_right hi] at hqi
  exact hqi

private lemma stripBoxFilter_disjoint {b t m s : ℕ} {P : Fin (b ^ m) → Fin s → ℝ}
    (hb : 1 < b) (htm : t < m) (hP : IsTMSNet b t m s P) (i₀ : Fin s) (y : Fin s → ℝ)
    {u : ℕ} (hu : u ≤ b) :
    (Finset.range u : Set ℕ).PairwiseDisjoint (stripBoxFilter hb htm hP i₀ y) := by
  intro r₁ hr₁ r₂ hr₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  have h1 := (stripBoxFilter_sub hb htm hP i₀ ((Finset.mem_range.1 hr₁).trans_le hu) hk₁).1
  have h2 := (stripBoxFilter_sub hb htm hP i₀ ((Finset.mem_range.1 hr₂).trans_le hu) hk₂).1
  rw [mem_stripIndices hP.mem_halfOpenUnitCube] at h1 h2
  rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
  · have : ((r₁ + 1 : ℕ) : ℝ) / b ≤ (r₂ : ℝ) / b := by gcongr; exact_mod_cast hlt
    linarith [h1.2, h2.1]
  · exact hne heq
  · have : ((r₂ + 1 : ℕ) : ℝ) / b ≤ (r₁ : ℝ) / b := by gcongr; exact_mod_cast hgt
    linarith [h1.1, h2.2]

private lemma pointCount_strip_cut {b t m s : ℕ} {P : Fin (b ^ m) → Fin s → ℝ}
    (hb : 1 < b) (htm : t < m) (hP : IsTMSNet b t m s P) (i₀ : Fin s)
    (y : Fin s → ℝ) {u : ℕ} (hu : u ≤ b) :
    NumberTheory.Discrepancy.pointCount P
        (NumberTheory.Discrepancy.axisBox 0 (Function.update y i₀ ((u : ℝ) / (b : ℝ)))) =
      ∑ r ∈ Finset.range u, NumberTheory.Discrepancy.pointCount (stripNet hb htm hP i₀ r)
        (NumberTheory.Discrepancy.axisBox 0 (Function.update y i₀ 1)) := by
  classical
  have hbpos : (0 : ℝ) < b := by positivity
  let yCut := Function.update y i₀ ((u : ℝ) / (b : ℝ))
  let yFull := Function.update y i₀ 1
  have hfilt :
      Finset.univ.filter (fun k : Fin (b ^ m) ↦ P k ∈ NumberTheory.Discrepancy.axisBox 0 yCut) =
        (Finset.range u).biUnion (stripBoxFilter hb htm hP i₀ yFull) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro hk
      have hk_box := NumberTheory.Discrepancy.mem_axisBox.1 hk
      have hi0 := hk_box i₀
      simp only [Pi.zero_apply, yCut, Function.update_self, Set.mem_Ico] at hi0
      let r := Nat.floor (P k i₀ * (b : ℝ))
      have hr_u : r < u := by
        rw [Nat.floor_lt (mul_nonneg hi0.1 hbpos.le)]
        exact (lt_div_iff₀ hbpos).1 hi0.2
      have hr_b : r < b := hr_u.trans_le hu
      have hr_mem : k ∈ stripIndices P i₀ r :=
        (mem_stripIndices hP.mem_halfOpenUnitCube i₀ r k).2
          ⟨(div_le_iff₀ hbpos).2 (Nat.floor_le (mul_nonneg hi0.1 hbpos.le)),
           (lt_div_iff₀ hbpos).2 (by push_cast; exact Nat.lt_floor_add_one _)⟩
      obtain ⟨q, hq_eq⟩ := exists_orderEmbOfFin_eq (stripIndices_card hb htm hP i₀ hr_b) hr_mem
      refine ⟨r, hr_u, ?_⟩
      simp only [stripBoxFilter, dite_eq_left hr_b, Finset.mem_map, RelEmbedding.coe_toEmbedding,
        Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨q, NumberTheory.Discrepancy.mem_axisBox.2 fun i ↦ ?_, hq_eq⟩
      by_cases hi : i = i₀
      · subst hi
        simp only [Pi.zero_apply, yFull, Function.update_self]
        exact (stripNet_isTMSNet hb htm hP i hr_b).mem_halfOpenUnitCube q i (Set.mem_univ _)
      · have hki := hk_box i
        simp only [Pi.zero_apply, yCut, Function.update_of_ne hi] at hki
        simp only [Pi.zero_apply, yFull, Function.update_of_ne hi, stripNet, dite_eq_left hr_b,
          ite_eq_right hi, hq_eq]
        exact hki
    · rintro ⟨r, hr_u, hkr⟩
      have hr_b : r < b := hr_u.trans_le hu
      rcases stripBoxFilter_sub hb htm hP i₀ hr_b hkr with ⟨hk_s, hk_other⟩
      refine NumberTheory.Discrepancy.mem_axisBox.2 fun i ↦ ?_
      by_cases hi : i = i₀
      · subst hi
        have hbounds := (mem_stripIndices hP.mem_halfOpenUnitCube i r k).1 hk_s
        have h0 : 0 ≤ P k i := (hP.mem_halfOpenUnitCube k i (Set.mem_univ _)).1
        have hru : ((r + 1 : ℕ) : ℝ) / b ≤ (u : ℝ) / b := by gcongr; exact_mod_cast hr_u
        simpa only [Pi.zero_apply, yCut, Function.update_self, Set.mem_Ico] using
          ⟨h0, hbounds.2.trans_le hru⟩
      · have hki := hk_other i hi
        simp only [yFull, Function.update_of_ne hi] at hki
        simpa only [Pi.zero_apply, yCut, Function.update_of_ne hi] using hki
  rw [NumberTheory.Discrepancy.pointCount_eq_card_filter, hfilt,
    Finset.card_biUnion (stripBoxFilter_disjoint hb htm hP i₀ yFull hu)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_b : r < b := (Finset.mem_range.1 hr).trans_le hu
  dsimp only [yFull]
  simp only [stripBoxFilter, dite_eq_left hr_b, Finset.card_map,
    NumberTheory.Discrepancy.pointCount_eq_card_filter]

/-- Strip decomposition of `localDiscrepancy` along coordinate `i₀` when `y i₀ < 1`. -/
theorem localDiscrepancy_strip_decomp {b t m s : ℕ} {P : Fin (b ^ m) → Fin s → ℝ}
    (hb : 1 < b) (htm : t < m) (hP : IsTMSNet b t m s P) (i₀ : Fin s)
    {y : Fin s → ℝ} (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (hy0 : y i₀ < 1) :
    let u := Nat.floor (y i₀ * (b : ℝ))
    NumberTheory.Discrepancy.localDiscrepancy P (NumberTheory.Discrepancy.axisBox 0 y) =
      (∑ r ∈ Finset.range u, NumberTheory.Discrepancy.localDiscrepancy
          (stripNet hb htm hP i₀ r)
          (NumberTheory.Discrepancy.axisBox 0 (Function.update y i₀ 1))) +
        NumberTheory.Discrepancy.localDiscrepancy (stripNet hb htm hP i₀ u)
          (NumberTheory.Discrepancy.axisBox 0
            (Function.update y i₀ (y i₀ * (b : ℝ) - (u : ℝ)))) := by
  classical
  intro u
  have hbpos : (0 : ℝ) < b := by positivity
  have hu_lt : u < b := by
    rw [Nat.floor_lt (mul_nonneg (hy i₀).1 hbpos.le)]
    exact_mod_cast (mul_lt_of_lt_one_left hbpos hy0)
  have hu_le : (u : ℝ) / (b : ℝ) ≤ y i₀ :=
    (div_le_iff₀ hbpos).2 (Nat.floor_le (mul_nonneg (hy i₀).1 hbpos.le))
  let yCut := Function.update y i₀ ((u : ℝ) / (b : ℝ))
  let yFull := Function.update y i₀ 1
  let yRem := Function.update y i₀ (y i₀ * (b : ℝ) - (u : ℝ))
  let Fu := stripBoxFilter hb htm hP i₀ yRem u
  have hFu_card :
      Fu.card = NumberTheory.Discrepancy.pointCount (stripNet hb htm hP i₀ u)
        (NumberTheory.Discrepancy.axisBox 0 yRem) := by
    simp only [Fu, stripBoxFilter, dite_eq_left hu_lt, Finset.card_map,
      NumberTheory.Discrepancy.pointCount_eq_card_filter]
  have hdisj : Disjoint
      (Finset.univ.filter fun k : Fin (b ^ m) ↦ P k ∈ NumberTheory.Discrepancy.axisBox 0 yCut)
      Fu := by
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    rw [Finset.mem_filter] at hk₁
    have hk1 := NumberTheory.Discrepancy.mem_axisBox.1 hk₁.2 i₀
    simp only [Pi.zero_apply, yCut, Function.update_self, Set.mem_Ico] at hk1
    have hk2 := (mem_stripIndices hP.mem_halfOpenUnitCube i₀ u k).1
      (stripBoxFilter_sub hb htm hP i₀ hu_lt hk₂).1
    linarith [hk1.2, hk2.1]
  have hfilt :
      Finset.univ.filter (fun k : Fin (b ^ m) ↦ P k ∈ NumberTheory.Discrepancy.axisBox 0 y) =
        (Finset.univ.filter fun k : Fin (b ^ m) ↦ P k ∈ NumberTheory.Discrepancy.axisBox 0 yCut) ∪
          Fu := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hk
      have hk_box := NumberTheory.Discrepancy.mem_axisBox.1 hk
      have hi0 := hk_box i₀
      simp only [Pi.zero_apply, Set.mem_Ico] at hi0
      by_cases hlt : P k i₀ < (u : ℝ) / (b : ℝ)
      · left
        refine NumberTheory.Discrepancy.mem_axisBox.2 fun i ↦ ?_
        by_cases hi : i = i₀
        · subst hi; simpa only [yCut, Function.update_self, Pi.zero_apply, Set.mem_Ico] using
            ⟨hi0.1, hlt⟩
        · simpa only [yCut, Function.update_of_ne hi] using hk_box i
      · right
        push Not at hlt
        have hlt_u1 : P k i₀ < ((u + 1 : ℕ) : ℝ) / (b : ℝ) := by
          have hy_lt : y i₀ < ((u + 1 : ℕ) : ℝ) / (b : ℝ) :=
            (lt_div_iff₀ hbpos).2 (by push_cast; exact Nat.lt_floor_add_one _)
          exact hi0.2.trans hy_lt
        have hk_s : k ∈ stripIndices P i₀ u :=
          (mem_stripIndices hP.mem_halfOpenUnitCube i₀ u k).2 ⟨hlt, hlt_u1⟩
        obtain ⟨q, hq_eq⟩ := exists_orderEmbOfFin_eq (stripIndices_card hb htm hP i₀ hu_lt) hk_s
        simp only [Fu, stripBoxFilter, dite_eq_left hu_lt, Finset.mem_map,
          RelEmbedding.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨q, NumberTheory.Discrepancy.mem_axisBox.2 fun i ↦ ?_, hq_eq⟩
        by_cases hi : i = i₀
        · subst hi
          simp only [Pi.zero_apply, yRem, Function.update_self, stripNet, dite_eq_left hu_lt,
            ite_true, hq_eq, Set.mem_Ico]
          have hlo := (div_le_iff₀ hbpos).1 hlt
          exact ⟨by linarith, by nlinarith [hi0.2]⟩
        · simpa only [Pi.zero_apply, yRem, Function.update_of_ne hi, stripNet,
            dite_eq_left hu_lt, ite_eq_right hi, hq_eq] using hk_box i
    · rintro (hk₁ | hk₂)
      · refine NumberTheory.Discrepancy.mem_axisBox.2 fun i ↦ ?_
        have hki := NumberTheory.Discrepancy.mem_axisBox.1 hk₁ i
        by_cases hi : i = i₀
        · subst hi
          simp only [yCut, Function.update_self, Pi.zero_apply, Set.mem_Ico] at hki ⊢
          exact ⟨hki.1, hki.2.trans_le hu_le⟩
        · simpa only [yCut, Function.update_of_ne hi] using hki
      · simp only [Fu, stripBoxFilter, dite_eq_left hu_lt, Finset.mem_map,
          RelEmbedding.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ, true_and] at hk₂
        rcases hk₂ with ⟨q, hq, rfl⟩
        refine NumberTheory.Discrepancy.mem_axisBox.2 fun i ↦ ?_
        have hqi := NumberTheory.Discrepancy.mem_axisBox.1 hq i
        by_cases hi : i = i₀
        · subst hi
          simp only [Pi.zero_apply, yRem, Function.update_self, stripNet, dite_eq_left hu_lt,
            ite_true, Set.mem_Ico] at hqi ⊢
          exact ⟨(hP.mem_halfOpenUnitCube _ i (Set.mem_univ _)).1, by nlinarith [hqi.2]⟩
        · simpa only [Pi.zero_apply, yRem, Function.update_of_ne hi, stripNet,
            dite_eq_left hu_lt, ite_eq_right hi] using hqi
  have hpc_eq :
      NumberTheory.Discrepancy.pointCount P (NumberTheory.Discrepancy.axisBox 0 y) =
        (∑ r ∈ Finset.range u, NumberTheory.Discrepancy.pointCount (stripNet hb htm hP i₀ r)
          (NumberTheory.Discrepancy.axisBox 0 yFull)) +
          NumberTheory.Discrepancy.pointCount (stripNet hb htm hP i₀ u)
            (NumberTheory.Discrepancy.axisBox 0 yRem) := by
    rw [NumberTheory.Discrepancy.pointCount_eq_card_filter, hfilt,
      Finset.card_union_of_disjoint hdisj, hFu_card,
      ← NumberTheory.Discrepancy.pointCount_eq_card_filter,
      pointCount_strip_cut hb htm hP i₀ y hu_lt.le]
  have hyFull_nonneg : ∀ i, 0 ≤ yFull i := fun i ↦ by
    by_cases hi : i = i₀ <;> simp [yFull, hi, (hy i).1]
  have hyRem_nonneg : ∀ i, 0 ≤ yRem i := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp only [yRem, Function.update_self]
      have := (div_le_iff₀ hbpos).1 hu_le; linarith
    · simp [yRem, hi, (hy i).1]
  let α := ∏ i ∈ Finset.univ.erase i₀, y i
  have hvol_y : MeasureTheory.volume.real (NumberTheory.Discrepancy.axisBox 0 y) = y i₀ * α := by
    rw [NumberTheory.Discrepancy.volume_real_axisBox_zero (fun i ↦ (hy i).1),
      ← Finset.mul_prod_erase Finset.univ y (Finset.mem_univ i₀)]
  have hvol_full : MeasureTheory.volume.real (NumberTheory.Discrepancy.axisBox 0 yFull) = α := by
    rw [NumberTheory.Discrepancy.volume_real_axisBox_zero hyFull_nonneg,
      ← Finset.mul_prod_erase Finset.univ yFull (Finset.mem_univ i₀),
      show yFull i₀ = 1 from Function.update_self _ _ _, one_mul]
    exact Finset.prod_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  have hvol_rem : MeasureTheory.volume.real (NumberTheory.Discrepancy.axisBox 0 yRem) =
      (y i₀ * (b : ℝ) - u) * α := by
    rw [NumberTheory.Discrepancy.volume_real_axisBox_zero hyRem_nonneg,
      ← Finset.mul_prod_erase Finset.univ yRem (Finset.mem_univ i₀),
      show yRem i₀ = y i₀ * (b : ℝ) - u from Function.update_self _ _ _]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  have hbm : (b : ℝ) ^ m = (b : ℝ) ^ (m - 1) * (b : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  dsimp only [yFull, yRem] at hpc_eq hvol_full hvol_rem
  simp only [NumberTheory.Discrepancy.localDiscrepancy_def, hpc_eq, hvol_y, hvol_full, hvol_rem]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  rw [hbm]
  ring

/-- Full-strip decomposition of `localDiscrepancy` along coordinate `i₀` when `y i₀ = 1`. -/
theorem localDiscrepancy_strip_full_decomp {b t m s : ℕ} {P : Fin (b ^ m) → Fin s → ℝ}
    (hb : 1 < b) (htm : t < m) (hP : IsTMSNet b t m s P) (i₀ : Fin s)
    {y : Fin s → ℝ} (hy1 : y i₀ = 1) :
    NumberTheory.Discrepancy.localDiscrepancy P (NumberTheory.Discrepancy.axisBox 0 y) =
      ∑ r ∈ Finset.range b, NumberTheory.Discrepancy.localDiscrepancy
        (stripNet hb htm hP i₀ r) (NumberTheory.Discrepancy.axisBox 0 y) := by
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  have hy_upd1 : Function.update y i₀ 1 = y := by
    ext i; by_cases hi : i = i₀ <;> simp [hi, hy1]
  have hy_updb : Function.update y i₀ ((b : ℝ) / (b : ℝ)) = y := by
    rw [div_self hb0]; exact hy_upd1
  have hpc_eq := pointCount_strip_cut hb htm hP i₀ y le_rfl
  rw [hy_updb, hy_upd1] at hpc_eq
  have hbm : (b : ℝ) ^ m = (b : ℝ) ^ (m - 1) * (b : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  simp only [NumberTheory.Discrepancy.localDiscrepancy_def, hpc_eq]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  rw [hbm]
  ring

end QMC
