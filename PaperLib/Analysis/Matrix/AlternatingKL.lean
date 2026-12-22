/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SinkhornStep

/-!
# Csiszár–Tusnády Five-Point Property and Sinkhorn Pair Convergence

This module establishes the Csiszár–Tusnády three-, four-, and five-point properties for the
Sinkhorn pair sequence (`Matrix.sinkhornPair`), monotonicity and `O(1 / ℓ)` sublinear objective
decay (both unconditionally via Klein's inequality and under `∑ j, b j ≤ ∑ i, a i`), fixed-point
equations and positive marginal structure of joint KL minimizers, and entrywise Csiszár–Tusnády
convergence under arbitrary, approximately scalable, and exactly scalable nonnegative kernels under
standard Lean axioms.

## Main declarations

* `Matrix.relEntropy_sinkhornPair_add_relEntropy`, `Matrix.relEntropy_sinkhornPair_succ_snd_le`,
  `Matrix.relEntropy_sinkhornPair_add_succ_snd_le`,
  `Matrix.extRelEntropy_sinkhornPair_add_succ_snd_le`: Csiszár–Tusnády three-, four-, and
  five-point properties.
* `Matrix.antitone_relEntropy_sinkhornPair`, `Matrix.mul_relEntropy_sinkhornPair_sub_le`,
  `Matrix.relEntropy_sinkhornPair_sub_le_div_of_isMinOn`,
  `Matrix.relEntropy_sinkhornPair_sub_le_div_of_sum_le`: monotonicity and `O(1 / ℓ)` sublinear
  objective decay.
* `Matrix.eq_zero_iff_and_scale_eq_of_isMinOn_extRelEntropy_prod`,
  `Matrix.exists_isMinOn_and_tendsto_sinkhornPair`,
  `Matrix.exists_unique_isMinOn_and_tendsto_sinkhornPair_of_approxScalable`,
  `Matrix.IsDiagonalScaling.tendsto_sinkhornPair`: Csiszár–Tusnády fixed-point and convergence
  theorems.

## References

* Koyo Hayashi, Hiroshi Hirai, Keiya Sakabe, *Finding Hall Blockers by Matrix Scaling*,
  arXiv:2204.07425 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Topology

namespace Matrix

section AuxHelpers
private lemma tendsto_sum_finset {α β : Type*} {s : Finset α} {f : α → β → ℝ} {l : Filter β}
    {g : α → ℝ} (h : ∀ a ∈ s, Filter.Tendsto (f a) l (𝓝 (g a))) :
    Filter.Tendsto (fun b ↦ ∑ a ∈ s, f a b) l (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx))

private lemma tendsto_relEntropy_right_of_support {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P Q : Matrix ι κ ℝ} {N_seq : ℕ → Matrix ι κ ℝ} (hsupp : ∀ i j, Q i j = 0 → P i j = 0)
    (htend : Filter.Tendsto N_seq Filter.atTop (𝓝 Q)) :
    Filter.Tendsto (fun n ↦ relEntropy P (N_seq n)) Filter.atTop (𝓝 (relEntropy P Q)) := by
  simp only [relEntropy_def]
  refine tendsto_sum_finset fun i _ ↦ tendsto_sum_finset fun j _ ↦ ?_
  by_cases hPij : P i j = 0
  · simp [hPij]
  · exact tendsto_const_nhds.sub (tendsto_const_nhds.mul
      ((Real.continuousAt_log fun h0 ↦ hPij (hsupp i j h0)).tendsto.comp
        (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 htend i) j)))

private lemma support_and_relEntropy_le_of_tendsto {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P Q : Matrix ι κ ℝ} {M_seq N_seq : ℕ → Matrix ι κ ℝ} {L : ℝ}
    (hP0 : ∀ i j, 0 ≤ P i j) (hQ0 : ∀ i j, 0 ≤ Q i j)
    (hM0 : ∀ n i j, 0 ≤ M_seq n i j) (hN0 : ∀ n i j, 0 ≤ N_seq n i j)
    (hsupp : ∀ n i j, N_seq n i j = 0 → M_seq n i j = 0)
    (htendM : Filter.Tendsto M_seq Filter.atTop (𝓝 P))
    (htendN : Filter.Tendsto N_seq Filter.atTop (𝓝 Q))
    (htendL : Filter.Tendsto (fun n ↦ relEntropy (M_seq n) (N_seq n)) Filter.atTop (𝓝 L)) :
    (∀ i j, Q i j = 0 → P i j = 0) ∧ relEntropy P Q ≤ L := by
  have hle_of_lt : ∀ r : ℝ, (r : WithTop ℝ) < extRelEntropy P Q → r ≤ L := fun r hr ↦ by
    let S : Set (Matrix ι κ ℝ × Matrix ι κ ℝ) :=
      {PQ | (∀ i j, 0 ≤ PQ.1 i j) ∧ ∀ i j, 0 ≤ PQ.2 i j}
    have htendS : Filter.Tendsto (fun n ↦ (M_seq n, N_seq n)) Filter.atTop (𝓝[S] (P, Q)) :=
      tendsto_nhdsWithin_iff.2
        ⟨htendM.prodMk_nhds htendN, Filter.Eventually.of_forall fun n ↦ ⟨hM0 n, hN0 n⟩⟩
    have hev := htendS.eventually
      (lowerSemicontinuousOn_extRelEntropy (P, Q) ⟨hP0, hQ0⟩ (r : WithTop ℝ) hr)
    refine ge_of_tendsto htendL (hev.mono fun n hn ↦ ?_)
    change (r : WithTop ℝ) < extRelEntropy (M_seq n) (N_seq n) at hn
    rw [extRelEntropy_eq_relEntropy (hsupp n), WithTop.coe_lt_coe] at hn; exact hn.le
  have hne_top : extRelEntropy P Q ≠ ⊤ := fun htop ↦ by
    linarith [hle_of_lt (L + 1) (htop ▸ WithTop.coe_lt_top (L + 1))]
  have hQP : ∀ i j, Q i j = 0 → P i j = 0 := (extRelEntropy_ne_top_iff P Q).1 hne_top
  refine ⟨hQP, le_of_not_gt fun hgt ↦ ?_⟩
  rw [extRelEntropy_eq_relEntropy hQP] at hle_of_lt
  linarith [hle_of_lt ((L + relEntropy P Q) / 2) (WithTop.coe_lt_coe.2 (by linarith))]
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {K M : Matrix ι κ ℝ} {a : ι → ℝ} {b : κ → ℝ}
private lemma extRelEntropy_sinkhornPair_fst_snd_eq (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (k m : ℕ) :
    extRelEntropy (sinkhornPair K a b k).1 (sinkhornPair K a b m).2 =
      ↑(relEntropy (sinkhornPair K a b k).1 (sinkhornPair K a b m).2) :=
  extRelEntropy_eq_relEntropy fun i j h0 ↦ (sinkhornPair_fst_eq_zero_iff hK hK_row hK_col ha hb k
    i j).2 ((sinkhornPair_snd_eq_zero_iff hK hK_row hK_col ha hb m i j).1 h0)

private lemma extRelEntropy_of_rowMarginSlice_fst_eq (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hM : M ∈ rowMarginSlice K a) (k : ℕ) :
    extRelEntropy M (sinkhornPair K a b k).1 = ↑(relEntropy M (sinkhornPair K a b k).1) :=
  extRelEntropy_eq_relEntropy fun i j h0 ↦ (mem_supportCone_iff.1 (mem_rowMarginSlice_iff.1 hM).1).2
    i j ((sinkhornPair_fst_eq_zero_iff hK hK_row hK_col ha hb k i j).1 h0)

private lemma extRelEntropy_of_rowMarginSlice_snd_eq (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hM : M ∈ rowMarginSlice K a) (k : ℕ) :
    extRelEntropy M (sinkhornPair K a b k).2 = ↑(relEntropy M (sinkhornPair K a b k).2) :=
  extRelEntropy_eq_relEntropy fun i j h0 ↦ (mem_supportCone_iff.1 (mem_rowMarginSlice_iff.1 hM).1).2
    i j ((sinkhornPair_snd_eq_zero_iff hK hK_row hK_col ha hb k i j).1 h0)
end AuxHelpers

section FivePoint

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {K M N : Matrix ι κ ℝ} {a : ι → ℝ} {b : κ → ℝ}
private lemma relEntropy_sub_relEntropy_sinkhornPair_fst (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hM : M ∈ rowMarginSlice K a) (k : ℕ) :
    relEntropy M (sinkhornPair K a b k).2 - relEntropy M (sinkhornPair K a b k).1 =
      ∑ i, a i * Real.log (a i / ∑ j, (sinkhornPair K a b k).2 i j) := by
  obtain ⟨⟨_, hMK⟩, hMa⟩ := mem_rowMarginSlice_iff.1 hM
  have hr_pos := sum_sinkhornPair_snd_row_pos hK hK_row hK_col ha hb k
  rw [relEntropy_def, relEntropy_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  have hcell : ∀ j, (M i j * Real.log (M i j) - M i j * Real.log ((sinkhornPair K a b k).2 i j)) -
      (M i j * Real.log (M i j) - M i j * Real.log ((sinkhornPair K a b k).1 i j)) =
      M i j * Real.log (a i / ∑ j', (sinkhornPair K a b k).2 i j') := fun j ↦ by
    by_cases hMij : M i j = 0
    · simp [hMij]
    · have hNk_ne : (sinkhornPair K a b k).2 i j ≠ 0 := fun h0 ↦
        hMij (hMK i j ((sinkhornPair_snd_eq_zero_iff hK hK_row hK_col ha hb k i j).1 h0))
      rw [sinkhornPair_fst, rowMargScale_apply_of_sum_ne_zero (hr_pos i).ne',
        Real.log_mul (div_pos (ha i) (hr_pos i)).ne' hNk_ne]; ring
  simp_rw [hcell, ← Finset.sum_mul, hMa i]

/-- **Csiszár–Tusnády three-point identity (`relEntropy` form).** -/
theorem relEntropy_sinkhornPair_add_relEntropy (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hM : M ∈ rowMarginSlice K a) (k : ℕ) :
    relEntropy (sinkhornPair K a b k).1 (sinkhornPair K a b k).2 +
      relEntropy M (sinkhornPair K a b k).1 = relEntropy M (sinkhornPair K a b k).2 := by
  have h1 := relEntropy_sub_relEntropy_sinkhornPair_fst hK hK_row hK_col ha hb hM k
  have h2 := relEntropy_sub_relEntropy_sinkhornPair_fst hK hK_row hK_col ha hb
    (sinkhornPair_fst_mem_rowMarginSlice hK hK_row hK_col ha hb k) k
  rw [relEntropy_self, sub_zero] at h2; linarith

/-- **Csiszár–Tusnády three-point identity (`extRelEntropy` form).** -/
theorem extRelEntropy_sinkhornPair_add_extRelEntropy (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hM : M ∈ rowMarginSlice K a) (k : ℕ) :
    extRelEntropy (sinkhornPair K a b k).1 (sinkhornPair K a b k).2 +
      extRelEntropy M (sinkhornPair K a b k).1 = extRelEntropy M (sinkhornPair K a b k).2 := by
  rw [extRelEntropy_sinkhornPair_fst_snd_eq hK hK_row hK_col ha hb k k,
    extRelEntropy_of_rowMarginSlice_fst_eq hK hK_row hK_col ha hb hM k,
    extRelEntropy_of_rowMarginSlice_snd_eq hK hK_row hK_col ha hb hM k,
    ← WithTop.coe_add, relEntropy_sinkhornPair_add_relEntropy hK hK_row hK_col ha hb hM k]

/-- **Csiszár–Tusnády four-point inequality (`relEntropy` form).** -/
theorem relEntropy_sinkhornPair_succ_snd_le (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hM : M ∈ rowMarginSlice K a) (hN : N ∈ colMarginSlice K b)
    (hMN : ∀ i j, N i j = 0 → M i j = 0) (k : ℕ) :
    relEntropy M (sinkhornPair K a b (k + 1)).2 ≤
      relEntropy M (sinkhornPair K a b k).1 + relEntropy M N := by
  obtain ⟨⟨hM0, hMK⟩, hMa⟩ := mem_rowMarginSlice_iff.1 hM
  obtain ⟨⟨hN0, _⟩, hNb⟩ := mem_colMarginSlice_iff.1 hN
  let m : κ → ℝ := fun j ↦ ∑ i, M i j
  let c : κ → ℝ := fun j ↦ ∑ i, (sinkhornPair K a b k).1 i j
  have hc_pos : ∀ j, 0 < c j := sum_sinkhornPair_fst_col_pos hK hK_row hK_col ha hb k
  have hdiff : relEntropy M (sinkhornPair K a b k).1 - relEntropy M (sinkhornPair K a b (k + 1)).2 =
      ∑ j, m j * (Real.log (b j) - Real.log (c j)) := by
    rw [relEntropy_def, relEntropy_def, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j ↦
      (M i j * Real.log (M i j) - M i j * Real.log ((sinkhornPair K a b k).1 i j)) -
        (M i j * Real.log (M i j) - M i j * Real.log ((sinkhornPair K a b (k + 1)).2 i j)))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcell : ∀ i, (M i j * Real.log (M i j) - M i j * Real.log ((sinkhornPair K a b k).1 i j)) -
        (M i j * Real.log (M i j) - M i j * Real.log ((sinkhornPair K a b (k + 1)).2 i j)) =
        M i j * (Real.log (b j) - Real.log (c j)) := fun i ↦ by
      by_cases hMij : M i j = 0
      · simp [hMij]
      · have hMk_ne : (sinkhornPair K a b k).1 i j ≠ 0 := fun h0 ↦
          hMij (hMK i j ((sinkhornPair_fst_eq_zero_iff hK hK_row hK_col ha hb k i j).1 h0))
        rw [sinkhornPair_succ_snd, colMargScale_apply_of_sum_ne_zero (hc_pos j).ne',
          Real.log_mul (div_pos (hb j) (hc_pos j)).ne' hMk_ne,
          Real.log_div (hb j).ne' (hc_pos j).ne']; ring
    simp_rw [hcell, ← Finset.sum_mul]; rfl
  have hcol_le : ∑ j, (m j * Real.log (m j) - m j * Real.log (b j)) ≤ relEntropy M N := by
    have h1 := klDivWithTop_colSum_le_extRelEntropy hM0 hN0
    rwa [show (fun j ↦ ∑ i, N i j) = b from funext hNb,
      InformationTheory.klDivWithTop_eq_coe_sum_sub (fun j hj ↦ absurd hj (hb j).ne'),
      extRelEntropy_eq_relEntropy hMN, WithTop.coe_le_coe] at h1
  have hmc_nonneg : 0 ≤ ∑ j, (m j * Real.log (m j) - m j * Real.log (c j)) := by
    have hm_sum : ∑ j, m j = ∑ i, a i := by
      change (∑ j, ∑ i, M i j) = ∑ i, a i
      rw [Finset.sum_comm (f := fun j i ↦ M i j)]; exact Finset.sum_congr rfl fun i _ ↦ hMa i
    have hc_sum : ∑ j, c j = ∑ i, a i := by
      change (∑ j, ∑ i, (sinkhornPair K a b k).1 i j) = ∑ i, a i
      rw [Finset.sum_comm (f := fun j i ↦ (sinkhornPair K a b k).1 i j)]
      exact Finset.sum_congr rfl fun i _ ↦ sum_sinkhornPair_fst_row hK hK_row hK_col ha hb k i
    have hkl := InformationTheory.klDivWithTop_nonneg_of_sum_le
      (fun j ↦ Finset.sum_nonneg fun i _ ↦ hM0 i j) (fun j ↦ (hc_pos j).le) (by rw [hm_sum, hc_sum])
    rwa [InformationTheory.klDivWithTop_eq_coe_sum_sub (fun j hj ↦ absurd hj (hc_pos j).ne'),
      WithTop.coe_nonneg] at hkl
  have hcomb : ∑ j, (m j * Real.log (m j) - m j * Real.log (c j)) =
      (∑ j, m j * (Real.log (b j) - Real.log (c j))) +
        ∑ j, (m j * Real.log (m j) - m j * Real.log (b j)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- **Csiszár–Tusnády four-point inequality (`extRelEntropy` form).** -/
theorem extRelEntropy_sinkhornPair_succ_snd_le (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hM : M ∈ rowMarginSlice K a) (hN : N ∈ colMarginSlice K b) (k : ℕ) :
    extRelEntropy M (sinkhornPair K a b (k + 1)).2 ≤
      extRelEntropy M (sinkhornPair K a b k).1 + extRelEntropy M N := by
  rw [extRelEntropy_of_rowMarginSlice_snd_eq hK hK_row hK_col ha hb hM (k + 1),
    extRelEntropy_of_rowMarginSlice_fst_eq hK hK_row hK_col ha hb hM k]
  by_cases htop : extRelEntropy M N = ⊤
  · rw [htop, WithTop.add_top]; exact le_top
  · have hMN := (extRelEntropy_ne_top_iff M N).1 htop
    rw [extRelEntropy_eq_relEntropy hMN, ← WithTop.coe_add, WithTop.coe_le_coe]
    exact relEntropy_sinkhornPair_succ_snd_le hK hK_row hK_col ha hb hM hN hMN k

/-- **Csiszár–Tusnády five-point inequality (`relEntropy` form).** -/
theorem relEntropy_sinkhornPair_add_succ_snd_le (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hM : M ∈ rowMarginSlice K a) (hN : N ∈ colMarginSlice K b)
    (hMN : ∀ i j, N i j = 0 → M i j = 0) (k : ℕ) :
    relEntropy (sinkhornPair K a b k).1 (sinkhornPair K a b k).2 +
      relEntropy M (sinkhornPair K a b (k + 1)).2 ≤
      relEntropy M N + relEntropy M (sinkhornPair K a b k).2 := by
  linarith [relEntropy_sinkhornPair_add_relEntropy hK hK_row hK_col ha hb hM k,
    relEntropy_sinkhornPair_succ_snd_le hK hK_row hK_col ha hb hM hN hMN k]

/-- **Csiszár–Tusnády five-point inequality (`extRelEntropy` form).** -/
theorem extRelEntropy_sinkhornPair_add_succ_snd_le (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hM : M ∈ rowMarginSlice K a) (hN : N ∈ colMarginSlice K b) (k : ℕ) :
    extRelEntropy (sinkhornPair K a b k).1 (sinkhornPair K a b k).2 +
      extRelEntropy M (sinkhornPair K a b (k + 1)).2 ≤
      extRelEntropy M N + extRelEntropy M (sinkhornPair K a b k).2 := by
  rw [extRelEntropy_sinkhornPair_fst_snd_eq hK hK_row hK_col ha hb k k,
    extRelEntropy_of_rowMarginSlice_snd_eq hK hK_row hK_col ha hb hM (k + 1),
    extRelEntropy_of_rowMarginSlice_snd_eq hK hK_row hK_col ha hb hM k, ← WithTop.coe_add]
  by_cases htop : extRelEntropy M N = ⊤
  · rw [htop, WithTop.top_add]; exact le_top
  · have hMN := (extRelEntropy_ne_top_iff M N).1 htop
    rw [extRelEntropy_eq_relEntropy hMN, ← WithTop.coe_add, WithTop.coe_le_coe]
    exact relEntropy_sinkhornPair_add_succ_snd_le hK hK_row hK_col ha hb hM hN hMN k
end FivePoint

/-! ### Monotonicity and `O(1 / ℓ)` sublinear objective decay -/

section SublinearRate

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {K M_star N_star : Matrix ι κ ℝ}
  {a : ι → ℝ} {b : κ → ℝ}

/-- Column-step monotonicity: `extRelEntropy M_k N_{k+1} ≤ extRelEntropy M_k N_k`. -/
theorem extRelEntropy_sinkhornPair_succ_snd_le_self (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (k : ℕ) :
    extRelEntropy (sinkhornPair K a b k).1 (sinkhornPair K a b (k + 1)).2 ≤
      extRelEntropy (sinkhornPair K a b k).1 (sinkhornPair K a b k).2 := by
  rw [sinkhornPair_succ_snd]
  exact isMinOn_iff.1 (isMinOn_extRelEntropy_colMarginSlice_colMargScale
    (mem_rowMarginSlice_iff.1 (sinkhornPair_fst_mem_rowMarginSlice hK hK_row hK_col ha hb k)).1 hb)
    (sinkhornPair K a b k).2 (sinkhornPair_snd_mem_colMarginSlice hK hK_row hK_col ha hb k)

/-- Column-step monotonicity in `relEntropy`: `relEntropy M_k N_{k+1} ≤ relEntropy M_k N_k`. -/
theorem relEntropy_sinkhornPair_succ_snd_le_self (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (k : ℕ) :
    relEntropy (sinkhornPair K a b k).1 (sinkhornPair K a b (k + 1)).2 ≤
      relEntropy (sinkhornPair K a b k).1 (sinkhornPair K a b k).2 := by
  have h := extRelEntropy_sinkhornPair_succ_snd_le_self hK hK_row hK_col ha hb k
  rwa [extRelEntropy_sinkhornPair_fst_snd_eq hK hK_row hK_col ha hb k (k + 1),
    extRelEntropy_sinkhornPair_fst_snd_eq hK hK_row hK_col ha hb k k, WithTop.coe_le_coe] at h

/-- Row-step monotonicity: `extRelEntropy M_{k+1} N_{k+1} ≤ extRelEntropy M_k N_{k+1}`. -/
theorem extRelEntropy_sinkhornPair_succ_le_succ_snd (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (k : ℕ) :
    extRelEntropy (sinkhornPair K a b (k + 1)).1 (sinkhornPair K a b (k + 1)).2 ≤
      extRelEntropy (sinkhornPair K a b k).1 (sinkhornPair K a b (k + 1)).2 := by
  have hcone := (mem_colMarginSlice_iff.1
    (sinkhornPair_snd_mem_colMarginSlice hK hK_row hK_col ha hb (k + 1))).1
  rw [sinkhornPair_fst]
  exact isMinOn_iff.1 (isMinOn_extRelEntropy_rowMarginSlice_rowMargScale hcone ha
    (sum_sinkhornPair_snd_row_pos hK hK_row hK_col ha hb (k + 1)))
    (sinkhornPair K a b k).1 (sinkhornPair_fst_mem_rowMarginSlice hK hK_row hK_col ha hb k)

/-- Row-step monotonicity in `relEntropy`: `relEntropy M_{k+1} N_{k+1} ≤ relEntropy M_k N_{k+1}`. -/
theorem relEntropy_sinkhornPair_succ_le_succ_snd (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (k : ℕ) :
    relEntropy (sinkhornPair K a b (k + 1)).1 (sinkhornPair K a b (k + 1)).2 ≤
      relEntropy (sinkhornPair K a b k).1 (sinkhornPair K a b (k + 1)).2 := by
  have h := extRelEntropy_sinkhornPair_succ_le_succ_snd hK hK_row hK_col ha hb k
  rwa [extRelEntropy_sinkhornPair_fst_snd_eq hK hK_row hK_col ha hb (k + 1) (k + 1),
    extRelEntropy_sinkhornPair_fst_snd_eq hK hK_row hK_col ha hb k (k + 1), WithTop.coe_le_coe] at h

/-- Full-step monotonicity of `k ↦ extRelEntropy M_k N_k`. -/
theorem antitone_extRelEntropy_sinkhornPair (hK : ∀ i j, 0 ≤ K i j) (hK_row : ∀ i, 0 < ∑ j, K i j)
    (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    Antitone fun k ↦ extRelEntropy (sinkhornPair K a b k).1 (sinkhornPair K a b k).2 :=
  antitone_nat_of_succ_le fun k ↦
    (extRelEntropy_sinkhornPair_succ_le_succ_snd hK hK_row hK_col ha hb k).trans
      (extRelEntropy_sinkhornPair_succ_snd_le_self hK hK_row hK_col ha hb k)

/-- Full-step monotonicity of `k ↦ relEntropy M_k N_k`. -/
theorem antitone_relEntropy_sinkhornPair (hK : ∀ i j, 0 ≤ K i j) (hK_row : ∀ i, 0 < ∑ j, K i j)
    (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    Antitone fun k ↦ relEntropy (sinkhornPair K a b k).1 (sinkhornPair K a b k).2 :=
  antitone_nat_of_succ_le fun k ↦ (relEntropy_sinkhornPair_succ_le_succ_snd hK hK_row hK_col ha hb
    k).trans (relEntropy_sinkhornPair_succ_snd_le_self hK hK_row hK_col ha hb k)

/-- Every joint minimizer on `rowMarginSlice K a ×ˢ colMarginSlice K b` is finite. -/
theorem extRelEntropy_ne_top_of_isMinOn_prod (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j)
    (hmin : IsMinOn (fun PQ : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ extRelEntropy PQ.1 PQ.2)
      (rowMarginSlice K a ×ˢ colMarginSlice K b) (M_star, N_star)) :
    extRelEntropy M_star N_star ≠ ⊤ := by
  have hle := isMinOn_iff.1 hmin (sinkhornPair K a b 0)
    ⟨sinkhornPair_fst_mem_rowMarginSlice hK hK_row hK_col ha hb 0,
      sinkhornPair_snd_mem_colMarginSlice hK hK_row hK_col ha hb 0⟩
  rw [extRelEntropy_sinkhornPair_fst_snd_eq hK hK_row hK_col ha hb 0 0] at hle
  exact ne_top_of_le_ne_top WithTop.coe_ne_top hle

/-- **Exact telescoping bound** for the Sinkhorn pair objective gap against any minimizer. -/
theorem mul_relEntropy_sinkhornPair_sub_le (hK : ∀ i j, 0 ≤ K i j) (hK_row : ∀ i, 0 < ∑ j, K i j)
    (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hM_star : M_star ∈ rowMarginSlice K a) (hN_star : N_star ∈ colMarginSlice K b)
    (hmin : IsMinOn (fun PQ : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ extRelEntropy PQ.1 PQ.2)
      (rowMarginSlice K a ×ˢ colMarginSlice K b) (M_star, N_star)) (ℓ : ℕ) :
    (ℓ : ℝ) * (relEntropy (sinkhornPair K a b ℓ).1 (sinkhornPair K a b ℓ).2 -
        relEntropy M_star N_star) ≤
      relEntropy M_star (sinkhornPair K a b 0).2 - relEntropy M_star (sinkhornPair K a b ℓ).2 := by
  have hsupp := (extRelEntropy_ne_top_iff _ _).1
    (extRelEntropy_ne_top_of_isMinOn_prod hK hK_row hK_col ha hb hmin)
  have hanti := antitone_relEntropy_sinkhornPair hK hK_row hK_col ha hb
  calc (ℓ : ℝ) * (relEntropy (sinkhornPair K a b ℓ).1 (sinkhornPair K a b ℓ).2 -
          relEntropy M_star N_star)
      = ∑ _k ∈ Finset.range ℓ, (relEntropy (sinkhornPair K a b ℓ).1 (sinkhornPair K a b ℓ).2 -
          relEntropy M_star N_star) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range ℓ, (relEntropy (sinkhornPair K a b k).1 (sinkhornPair K a b k).2 -
          relEntropy M_star N_star) :=
        Finset.sum_le_sum fun k hk ↦ sub_le_sub_right (hanti (Finset.mem_range.1 hk).le) _
    _ ≤ ∑ k ∈ Finset.range ℓ, (relEntropy M_star (sinkhornPair K a b k).2 -
          relEntropy M_star (sinkhornPair K a b (k + 1)).2) := Finset.sum_le_sum fun k _ ↦ by
        linarith [relEntropy_sinkhornPair_add_succ_snd_le hK hK_row hK_col ha hb hM_star hN_star
          hsupp k]
    _ = relEntropy M_star (sinkhornPair K a b 0).2 - relEntropy M_star (sinkhornPair K a b ℓ).2 :=
        Finset.sum_range_sub' (fun k ↦ relEntropy M_star (sinkhornPair K a b k).2) ℓ

/-- **Unconditional `O(1 / ℓ)` sublinear decay** via Klein's inequality for `1 ≤ ℓ`. -/
theorem relEntropy_sinkhornPair_sub_le_div_of_isMinOn (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hM_star : M_star ∈ rowMarginSlice K a)
    (hN_star : N_star ∈ colMarginSlice K b)
    (hmin : IsMinOn (fun PQ : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ extRelEntropy PQ.1 PQ.2)
      (rowMarginSlice K a ×ˢ colMarginSlice K b) (M_star, N_star)) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    relEntropy (sinkhornPair K a b ℓ).1 (sinkhornPair K a b ℓ).2 - relEntropy M_star N_star ≤
      (relEntropy M_star (sinkhornPair K a b 0).2 + ∑ j, b j - ∑ i, a i) / (ℓ : ℝ) := by
  obtain ⟨⟨hM0, _⟩, hMa⟩ := mem_rowMarginSlice_iff.1 hM_star
  obtain ⟨⟨hNℓ0, _⟩, hNℓb⟩ :=
    mem_colMarginSlice_iff.1 (sinkhornPair_snd_mem_colMarginSlice hK hK_row hK_col ha hb ℓ)
  have hklein : (∑ i, a i) - ∑ j, b j ≤ relEntropy M_star (sinkhornPair K a b ℓ).2 := by
    have h1 := InformationTheory.sum_sub_le_klDivWithTop (p := fun ij : ι × κ ↦ M_star ij.1 ij.2)
      (q := fun ij : ι × κ ↦ (sinkhornPair K a b ℓ).2 ij.1 ij.2)
      (fun ij ↦ hM0 ij.1 ij.2) (fun ij ↦ hNℓ0 ij.1 ij.2)
    rw [← extRelEntropy_def,
      extRelEntropy_of_rowMarginSlice_snd_eq hK hK_row hK_col ha hb hM_star ℓ,
      WithTop.coe_le_coe, Fintype.sum_prod_type] at h1
    have hsum_diff : ∑ i, ∑ j, (M_star i j - (sinkhornPair K a b ℓ).2 i j) =
        (∑ i, a i) - ∑ j, b j := by
      simp_rw [Finset.sum_sub_distrib, hMa]
      rw [Finset.sum_comm (f := fun i j ↦ (sinkhornPair K a b ℓ).2 i j)]; simp_rw [hNℓb]
    rwa [hsum_diff] at h1
  have htel := mul_relEntropy_sinkhornPair_sub_le hK hK_row hK_col ha hb hM_star hN_star hmin ℓ
  rw [le_div_iff₀ (Nat.cast_pos.2 hℓ)]; linarith

/-- **`O(1 / ℓ)` sublinear decay** when `∑ j, b j ≤ ∑ i, a i` and `1 ≤ ℓ`. -/
theorem relEntropy_sinkhornPair_sub_le_div_of_sum_le (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hsum : ∑ j, b j ≤ ∑ i, a i) (hM_star : M_star ∈ rowMarginSlice K a)
    (hN_star : N_star ∈ colMarginSlice K b)
    (hmin : IsMinOn (fun PQ : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ extRelEntropy PQ.1 PQ.2)
      (rowMarginSlice K a ×ˢ colMarginSlice K b) (M_star, N_star)) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    relEntropy (sinkhornPair K a b ℓ).1 (sinkhornPair K a b ℓ).2 - relEntropy M_star N_star ≤
      relEntropy M_star (sinkhornPair K a b 0).2 / (ℓ : ℝ) :=
  (relEntropy_sinkhornPair_sub_le_div_of_isMinOn hK hK_row hK_col ha hb hM_star hN_star
    hmin hℓ).trans (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg ℓ))
end SublinearRate

/-! ### Csiszár–Tusnády convergence of the Sinkhorn pair sequence -/

section CsiszarTusnady
private lemma tendsto_of_antitone_of_tendsto_subseq {f : ℕ → ℝ} {φ : ℕ → ℕ} {α : ℝ}
    (hf : Antitone f) (hφ : StrictMono φ)
    (hsub : Filter.Tendsto (f ∘ φ) Filter.atTop (𝓝 α)) :
    Filter.Tendsto f Filter.atTop (𝓝 α) := by
  rw [Metric.tendsto_atTop] at hsub ⊢; intro ε hε; obtain ⟨N, hN⟩ := hsub ε hε
  refine ⟨φ N, fun k hk ↦ ?_⟩
  have h1 : |f (φ N) - α| < ε := by simpa [Real.dist_eq] using hN N le_rfl
  have h2 : |f (φ k) - α| < ε := by simpa [Real.dist_eq] using hN k ((hφ.id_le N).trans hk)
  have hle1 : f k ≤ f (φ N) := hf hk
  have hle2 : f (φ k) ≤ f k := hf (hφ.id_le k)
  rw [Real.dist_eq, abs_lt]; rw [abs_lt] at h1 h2; exact ⟨by linarith, by linarith⟩

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {K M_star N_star P_star : Matrix ι κ ℝ}
  {a u : ι → ℝ} {b v : κ → ℝ}
private lemma extRelEntropy_eq_klDivWithTop_col_of_isMinOn (hK : ∀ i j, 0 ≤ K i j)
    (hK_col : ∀ j, 0 < ∑ i, K i j) (hb : ∀ j, 0 < b j) (hM_star : M_star ∈ rowMarginSlice K a)
    (hN_star : N_star ∈ colMarginSlice K b)
    (hmin : IsMinOn (fun PQ : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ extRelEntropy PQ.1 PQ.2)
      (rowMarginSlice K a ×ˢ colMarginSlice K b) (M_star, N_star)) :
    extRelEntropy M_star N_star =
      InformationTheory.klDivWithTop (fun j ↦ ∑ i, M_star i j) b := by
  obtain ⟨⟨N', hN', hN'_eq⟩, hlb⟩ :=
    isLeast_extRelEntropy_image_colMarginSlice hK hK_col hb (mem_rowMarginSlice_iff.1 hM_star).1
  rw [← extRelEntropy_colMargScale_eq_klDivWithTop (mem_rowMarginSlice_iff.1 hM_star).1 hb]
  exact le_antisymm (hN'_eq ▸ isMinOn_iff.1 hmin (M_star, N') ⟨hM_star, hN'⟩)
    (hlb ⟨N_star, hN_star, rfl⟩)

/-- Every joint minimizer `(M_star, N_star)` on `rowMarginSlice K a ×ˢ colMarginSlice K b` has
strictly positive row sums `∑ j, N_star i j > 0`. -/
theorem sum_row_pos_of_isMinOn_extRelEntropy_prod (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hM_star : M_star ∈ rowMarginSlice K a)
    (hN_star : N_star ∈ colMarginSlice K b)
    (hmin : IsMinOn (fun PQ : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ extRelEntropy PQ.1 PQ.2)
      (rowMarginSlice K a ×ˢ colMarginSlice K b) (M_star, N_star)) (i : ι) :
    0 < ∑ j, N_star i j := by
  have hsupp := (extRelEntropy_ne_top_iff _ _).1
    (extRelEntropy_ne_top_of_isMinOn_prod hK hK_row hK_col ha hb hmin)
  have hrow_a : 0 < ∑ j, M_star i j := (mem_rowMarginSlice_iff.1 hM_star).2 i ▸ ha i
  have ⟨j₀, hj₀⟩ : ∃ j, 0 < M_star i j := by
    by_contra! h; exact hrow_a.not_ge (Finset.sum_nonpos fun j _ ↦ h j)
  have hN0 := (mem_supportCone_iff.1 (mem_colMarginSlice_iff.1 hN_star).1).1
  exact lt_of_lt_of_le ((hN0 i j₀).lt_of_ne' fun hz ↦ hj₀.ne' (hsupp i j₀ hz))
    (Finset.single_le_sum (fun j _ ↦ hN0 i j) (Finset.mem_univ j₀))

/-- Every joint minimizer `(M_star, N_star)` on `rowMarginSlice K a ×ˢ colMarginSlice K b` has
strictly positive column sums `∑ i, M_star i j > 0`. -/
theorem sum_col_pos_of_isMinOn_extRelEntropy_prod (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hM_star : M_star ∈ rowMarginSlice K a)
    (hN_star : N_star ∈ colMarginSlice K b)
    (hmin : IsMinOn (fun PQ : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ extRelEntropy PQ.1 PQ.2)
      (rowMarginSlice K a ×ˢ colMarginSlice K b) (M_star, N_star)) (j : κ) :
    0 < ∑ i, M_star i j := by
  let L : Matrix ι κ ℝ → Matrix Unit κ ℝ := fun M ↦ of fun _ j' ↦ ∑ i, M i j'
  let B : Matrix Unit κ ℝ := of fun _ j' ↦ b j'
  let C : Set (Matrix Unit κ ℝ) := L '' rowMarginSlice K a
  have hC : Convex ℝ C := by
    rintro _ ⟨M₁, hM₁, rfl⟩ _ ⟨M₂, hM₂, rfl⟩ s t hs ht hst
    refine ⟨s • M₁ + t • M₂, convex_rowMarginSlice K a hM₁ hM₂ hs ht hst, ?_⟩
    ext _ j'; simp [L, Finset.sum_add_distrib, Finset.mul_sum]
  have hrel_eq : ∀ M ∈ rowMarginSlice K a, (↑(relEntropy (L M) B) : WithTop ℝ) =
      InformationTheory.klDivWithTop (fun j' ↦ ∑ i, M i j') b := fun M _ ↦ by
    rw [InformationTheory.klDivWithTop_eq_coe_sum_sub (fun j' hj' ↦ absurd hj' (hb j').ne'),
      WithTop.coe_inj, relEntropy_def, Fintype.sum_unique]; rfl
  have hM_star_val := extRelEntropy_eq_klDivWithTop_col_of_isMinOn hK hK_col hb hM_star hN_star hmin
  have hminC : IsMinOn (fun A ↦ relEntropy A B) C (L M_star) := by
    rw [isMinOn_iff]; rintro _ ⟨M, hM, rfl⟩
    obtain ⟨⟨N_M, hN_M, hNM_eq⟩, _⟩ :=
      isLeast_extRelEntropy_image_colMarginSlice hK hK_col hb (mem_rowMarginSlice_iff.1 hM).1
    have hle : (↑(relEntropy (L M_star) B) : WithTop ℝ) ≤ ↑(relEntropy (L M) B) := by
      rw [hrel_eq M_star hM_star, hrel_eq M hM, ← hM_star_val,
        ← extRelEntropy_colMargScale_eq_klDivWithTop (mem_rowMarginSlice_iff.1 hM).1 hb, ← hNM_eq]
      exact isMinOn_iff.1 hmin (M, N_M) ⟨hM, hN_M⟩
    exact WithTop.coe_le_coe.1 hle
  have hP0 : ∀ u j', 0 ≤ L M_star u j' := fun _ j' ↦
    Finset.sum_nonneg fun i _ ↦ (mem_supportCone_iff.1 (mem_rowMarginSlice_iff.1 hM_star).1).1 i j'
  have hQ0 : ∀ u j', 0 ≤ L (sinkhornPair K a b 0).1 u j' := fun _ j' ↦
    Finset.sum_nonneg fun i _ ↦ (mem_supportCone_iff.1 (mem_rowMarginSlice_iff.1
      (sinkhornPair_fst_mem_rowMarginSlice hK hK_row hK_col ha hb 0)).1).1 i j'
  exact pos_of_isMinOn_relEntropy (i := ()) hC hP0 hQ0 ⟨M_star, hM_star, rfl⟩ hminC
    ⟨(sinkhornPair K a b 0).1, sinkhornPair_fst_mem_rowMarginSlice hK hK_row hK_col ha hb 0, rfl⟩
    (sum_sinkhornPair_fst_col_pos hK hK_row hK_col ha hb 0 j)

/-- **Csiszár support equality, marginal positivity, and fixed-point equations** for every
minimizer `(M_star, N_star)` of `extRelEntropy` on `rowMarginSlice K a ×ˢ colMarginSlice K b`. -/
theorem eq_zero_iff_and_scale_eq_of_isMinOn_extRelEntropy_prod (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hM_star : M_star ∈ rowMarginSlice K a)
    (hN_star : N_star ∈ colMarginSlice K b)
    (hmin : IsMinOn (fun PQ : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ extRelEntropy PQ.1 PQ.2)
      (rowMarginSlice K a ×ˢ colMarginSlice K b) (M_star, N_star)) :
    extRelEntropy M_star N_star ≠ ⊤ ∧ (∀ i j, M_star i j = 0 ↔ N_star i j = 0) ∧
      (∀ i, 0 < ∑ j, N_star i j) ∧ (∀ j, 0 < ∑ i, M_star i j) ∧
      N_star = colMargScale b M_star ∧ M_star = rowMargScale a N_star := by
  classical
  have hne_top := extRelEntropy_ne_top_of_isMinOn_prod hK hK_row hK_col ha hb hmin
  have hsupp : ∀ i j, N_star i j = 0 → M_star i j = 0 := (extRelEntropy_ne_top_iff _ _).1 hne_top
  have hrowN_pos := sum_row_pos_of_isMinOn_extRelEntropy_prod hK hK_row hK_col ha hb hM_star hN_star
    hmin
  have hcolM_pos := sum_col_pos_of_isMinOn_extRelEntropy_prod hK hK_row hK_col ha hb hM_star hN_star
    hmin
  obtain ⟨⟨hM0, _⟩, _⟩ := mem_rowMarginSlice_iff.1 hM_star
  obtain ⟨⟨hN0, _⟩, hNb⟩ := mem_colMarginSlice_iff.1 hN_star
  have hcol_eq := extRelEntropy_eq_klDivWithTop_col_of_isMinOn hK hK_col hb hM_star hN_star hmin
  have hfib_col : ∀ M : Matrix ι κ ℝ,
      (fun j ↦ ∑ i, M i j) = fun j ↦ ∑ ij : ι × κ with ij.2 = j, M ij.1 ij.2 := fun M ↦
    funext fun j ↦ (Finset.sum_nbij (fun ij ↦ ij.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun x hx y hy h ↦ Prod.ext h ((Finset.mem_filter.1 hx).2.trans
        (Finset.mem_filter.1 hy).2.symm))
      (fun i _ ↦ ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      fun _ ha' ↦ by rw [(Finset.mem_filter.1 ha').2]).symm
  have hkl_col : InformationTheory.discreteKLDiv
      (fun j ↦ ∑ ij : ι × κ with ij.2 = j, M_star ij.1 ij.2)
      (fun j ↦ ∑ ij : ι × κ with ij.2 = j, N_star ij.1 ij.2) =
      InformationTheory.discreteKLDiv (fun ij : ι × κ ↦ M_star ij.1 ij.2)
        (fun ij : ι × κ ↦ N_star ij.1 ij.2) := by
    have hb_eq := (funext hNb).symm.trans (hfib_col N_star)
    have h1 := extRelEntropy_def M_star N_star ▸ InformationTheory.klDivWithTop_eq_coe
      (p := fun ij : ι × κ ↦ M_star ij.1 ij.2) (q := fun ij : ι × κ ↦ N_star ij.1 ij.2)
      (fun ij ↦ hsupp ij.1 ij.2)
    have h2 : InformationTheory.klDivWithTop (fun j ↦ ∑ i, M_star i j) b =
        ↑(InformationTheory.discreteKLDiv (fun j ↦ ∑ ij : ι × κ with ij.2 = j, M_star ij.1 ij.2)
          (fun j ↦ ∑ ij : ι × κ with ij.2 = j, N_star ij.1 ij.2)) := by
      rw [hfib_col M_star, ← hb_eq]
      exact InformationTheory.klDivWithTop_eq_coe fun j hj ↦ absurd hj (hb j).ne'
    exact WithTop.coe_inj.1 (h2.symm.trans (hcol_eq.symm.trans h1))
  have hprop_col := (InformationTheory.discreteKLDiv_fiberSum_eq_iff Prod.snd
    (fun ij ↦ hM0 ij.1 ij.2) (fun ij ↦ hN0 ij.1 ij.2) (fun ij ↦ hsupp ij.1 ij.2)).1 hkl_col
  have hMN_col : ∀ i j, M_star i j * b j = (∑ i', M_star i' j) * N_star i j := fun i j ↦ by
    have hsumN := (congrFun (hfib_col N_star) j).symm.trans (hNb j)
    have hp := hprop_col j (hsumN.symm ▸ hb j) (i, j) rfl
    rwa [hsumN, (congrFun (hfib_col M_star) j).symm] at hp
  have hN_eq_col : N_star = colMargScale b M_star := ext fun i j ↦ by
    rw [colMargScale_apply_of_sum_ne_zero (hcolM_pos j).ne', div_mul_eq_mul_div,
      eq_div_iff (hcolM_pos j).ne']; linarith [hMN_col i j]
  have hzero_iff : ∀ i j, M_star i j = 0 ↔ N_star i j = 0 := fun i j ↦ ⟨fun h0 ↦ by
    have h := hMN_col i j; rw [h0, zero_mul] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (hcolM_pos j).ne', hsupp i j⟩
  have hM_eq_row : M_star = rowMargScale a N_star := by
    by_contra hne_mat
    have hR_mem := rowMargScale_mem_rowMarginSlice (mem_colMarginSlice_iff.1 hN_star).1
      (fun i ↦ (ha i).le) hrowN_pos
    have hR_supp : rowMargScale a N_star ∈ supportCone N_star := mem_supportCone_iff.2
      ⟨(mem_supportCone_iff.1 (mem_rowMarginSlice_iff.1 hR_mem).1).1,
        fun i j hz ↦ by rw [rowMargScale_apply, hz, mul_zero, ite_self]⟩
    have hM_supp : M_star ∈ supportCone N_star := mem_supportCone_iff.2 ⟨hM0, hsupp⟩
    let M_mid : Matrix ι κ ℝ := (1 / 2 : ℝ) • M_star + (1 / 2 : ℝ) • rowMargScale a N_star
    have h12 : (0 : ℝ) < 1 / 2 := by norm_num
    have hmid_mem := convex_rowMarginSlice K a hM_star hR_mem h12.le h12.le (by norm_num)
    have hmid_supp := convex_supportCone N_star hM_supp hR_supp h12.le h12.le (by norm_num)
    have hlt := (strictConvexOn_relEntropy_left N_star).2 hM_supp hR_supp hne_mat h12 h12
      (by norm_num)
    have hR_le_M : relEntropy (rowMargScale a N_star) N_star ≤ relEntropy M_star N_star := by
      have h := isMinOn_iff.1 (isMinOn_extRelEntropy_rowMarginSlice_rowMargScale
        (mem_colMarginSlice_iff.1 hN_star).1 ha hrowN_pos) M_star hM_star
      rwa [extRelEntropy_eq_relEntropy hR_supp.2, extRelEntropy_eq_relEntropy hsupp,
        WithTop.coe_le_coe] at h
    have hM_le_mid : relEntropy M_star N_star ≤ relEntropy M_mid N_star := by
      have h := isMinOn_iff.1 hmin (M_mid, N_star) ⟨hmid_mem, hN_star⟩
      rwa [extRelEntropy_eq_relEntropy hsupp, extRelEntropy_eq_relEntropy hmid_supp.2,
        WithTop.coe_le_coe] at h
    dsimp only [M_mid, smul_eq_mul] at hlt hM_le_mid; linarith
  exact ⟨hne_top, hzero_iff, hrowN_pos, hcolM_pos, hN_eq_col, hM_eq_row⟩

/-- **Csiszár–Tusnády convergence of the Sinkhorn pair sequence.** -/
theorem exists_isMinOn_and_tendsto_sinkhornPair (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) :
    ∃ MN ∈ rowMarginSlice K a ×ˢ colMarginSlice K b,
      IsMinOn (fun PQ : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ extRelEntropy PQ.1 PQ.2)
        (rowMarginSlice K a ×ˢ colMarginSlice K b) MN ∧
      Filter.Tendsto (sinkhornPair K a b) Filter.atTop (𝓝 MN) ∧
      Filter.Tendsto (fun k ↦ relEntropy (sinkhornPair K a b k).1 (sinkhornPair K a b k).2)
        Filter.atTop (𝓝 (relEntropy MN.1 MN.2)) := by
  obtain ⟨⟨M₀, N₀⟩, hMN₀, hmin₀⟩ := exists_extRelEntropy_minOn_prod
    ⟨(sinkhornPair K a b 0).1, sinkhornPair_fst_mem_rowMarginSlice hK hK_row hK_col ha hb 0⟩
    ⟨(sinkhornPair K a b 0).2, sinkhornPair_snd_mem_colMarginSlice hK hK_row hK_col ha hb 0⟩
  have hM₀ : M₀ ∈ rowMarginSlice K a := hMN₀.1
  have hN₀ : N₀ ∈ colMarginSlice K b := hMN₀.2
  have hsupp₀ := (extRelEntropy_ne_top_iff _ _).1
    (extRelEntropy_ne_top_of_isMinOn_prod hK hK_row hK_col ha hb hmin₀)
  let α : ℝ := relEntropy M₀ N₀
  have hobj_ge : ∀ k, α ≤ relEntropy (sinkhornPair K a b k).1 (sinkhornPair K a b k).2 := fun k ↦ by
    have h := isMinOn_iff.1 hmin₀ (sinkhornPair K a b k)
      ⟨sinkhornPair_fst_mem_rowMarginSlice hK hK_row hK_col ha hb k,
        sinkhornPair_snd_mem_colMarginSlice hK hK_row hK_col ha hb k⟩
    rwa [extRelEntropy_eq_relEntropy hsupp₀,
      extRelEntropy_sinkhornPair_fst_snd_eq hK hK_row hK_col ha hb k k, WithTop.coe_le_coe] at h
  have hobj_tendsto : Filter.Tendsto
      (fun k ↦ relEntropy (sinkhornPair K a b k).1 (sinkhornPair K a b k).2)
      Filter.atTop (𝓝 α) := by
    set C_num : ℝ := relEntropy M₀ (sinkhornPair K a b 0).2 + ∑ j, b j - ∑ i, a i
    have hdiv : Filter.Tendsto (fun k : ℕ ↦ α + C_num / (k : ℝ)) Filter.atTop (𝓝 α) := by
      simpa [add_zero] using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := C_num)).div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
      (Filter.Eventually.of_forall hobj_ge) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have h := relEntropy_sinkhornPair_sub_le_div_of_isMinOn hK hK_row hK_col ha hb hM₀ hN₀ hmin₀ hk
    dsimp [α, C_num] at h ⊢; linarith
  have : FirstCountableTopology (Matrix ι κ ℝ) :=
    inferInstanceAs (FirstCountableTopology (ι → κ → ℝ))
  obtain ⟨⟨M_star, N_star⟩, hMN_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    ((isCompact_rowMarginSlice K a).prod (isCompact_colMarginSlice K b)).tendsto_subseq fun k ↦
      ⟨sinkhornPair_fst_mem_rowMarginSlice hK hK_row hK_col ha hb k,
        sinkhornPair_snd_mem_colMarginSlice hK hK_row hK_col ha hb k⟩
  have hM_star : M_star ∈ rowMarginSlice K a := hMN_mem.1
  have hN_star : N_star ∈ colMarginSlice K b := hMN_mem.2
  obtain ⟨hsupp_star, hrel_le_α⟩ := support_and_relEntropy_le_of_tendsto
    (mem_supportCone_iff.1 (mem_rowMarginSlice_iff.1 hM_star).1).1
    (mem_supportCone_iff.1 (mem_colMarginSlice_iff.1 hN_star).1).1
    (fun r ↦ (mem_supportCone_iff.1 (mem_rowMarginSlice_iff.1
      (sinkhornPair_fst_mem_rowMarginSlice hK hK_row hK_col ha hb (φ r))).1).1)
    (fun r ↦ (mem_supportCone_iff.1 (mem_colMarginSlice_iff.1
      (sinkhornPair_snd_mem_colMarginSlice hK hK_row hK_col ha hb (φ r))).1).1)
    (fun r i j h0 ↦ (sinkhornPair_fst_eq_zero_iff hK hK_row hK_col ha hb (φ r) i j).2
      ((sinkhornPair_snd_eq_zero_iff hK hK_row hK_col ha hb (φ r) i j).1 h0))
    (continuous_fst.continuousAt.tendsto.comp hφ_tendsto)
    (continuous_snd.continuousAt.tendsto.comp hφ_tendsto) (hobj_tendsto.comp hφ_mono.tendsto_atTop)
  have hα_le_rel : α ≤ relEntropy M_star N_star := by
    have h := isMinOn_iff.1 hmin₀ (M_star, N_star) ⟨hM_star, hN_star⟩
    rwa [extRelEntropy_eq_relEntropy hsupp₀, extRelEntropy_eq_relEntropy hsupp_star,
      WithTop.coe_le_coe] at h
  have hrel_eq_α : relEntropy M_star N_star = α := le_antisymm hrel_le_α hα_le_rel
  have hmin_star : IsMinOn (fun PQ : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ extRelEntropy PQ.1 PQ.2)
      (rowMarginSlice K a ×ˢ colMarginSlice K b) (M_star, N_star) := by
    rw [isMinOn_iff]; intro PQ hPQ; have h := isMinOn_iff.1 hmin₀ PQ hPQ
    rw [extRelEntropy_eq_relEntropy hsupp₀] at h
    change (↑α : WithTop ℝ) ≤ extRelEntropy PQ.1 PQ.2 at h
    rwa [← hrel_eq_α, ← extRelEntropy_eq_relEntropy hsupp_star] at h
  obtain ⟨_, hzero_iff, _, hcolM_pos, hN_eq_col, _⟩ :=
    eq_zero_iff_and_scale_eq_of_isMinOn_extRelEntropy_prod hK hK_row hK_col ha hb hM_star hN_star
      hmin_star
  have hMN_anti : Antitone fun k ↦ relEntropy M_star (sinkhornPair K a b k).2 :=
    antitone_nat_of_succ_le fun k ↦ by
      linarith [relEntropy_sinkhornPair_add_succ_snd_le hK hK_row hK_col ha hb hM_star hN_star
        hsupp_star k, hobj_ge k]
  have hMN_tendsto : Filter.Tendsto (fun k ↦ relEntropy M_star (sinkhornPair K a b k).2)
      Filter.atTop (𝓝 α) := tendsto_of_antitone_of_tendsto_subseq hMN_anti hφ_mono <| hrel_eq_α ▸
    tendsto_relEntropy_right_of_support (fun i j h0 ↦ (hzero_iff i j).2 h0)
      (continuous_snd.continuousAt.tendsto.comp hφ_tendsto)
  have hMM_tendsto : Filter.Tendsto (fun k ↦ relEntropy M_star (sinkhornPair K a b k).1)
      Filter.atTop (𝓝 0) := by
    have hsub := hMN_tendsto.sub hobj_tendsto; rw [sub_self] at hsub
    exact hsub.congr fun k ↦ by
      linarith [relEntropy_sinkhornPair_add_relEntropy hK hK_row hK_col ha hb hM_star k]
  have hM_tendsto : Filter.Tendsto (fun k ↦ (sinkhornPair K a b k).1) Filter.atTop (𝓝 M_star) := by
    obtain ⟨⟨hM_star0, hM_starK⟩, hM_stara⟩ := mem_rowMarginSlice_iff.1 hM_star
    refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
    have hupper : Filter.Tendsto
        (fun k ↦ √(2 * (∑ i', a i') * relEntropy M_star (sinkhornPair K a b k).1))
        Filter.atTop (𝓝 0) := by
      have h0 : √(2 * (∑ i', a i') * (0 : ℝ)) = 0 := by simp
      exact h0 ▸ Real.continuous_sqrt.continuousAt.tendsto.comp (hMM_tendsto.const_mul _)
    have hdist_tendsto : Filter.Tendsto
        (fun k ↦ |(sinkhornPair K a b k).1 i j - M_star i j|) Filter.atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun _ ↦ abs_nonneg _) fun k ↦ ?_
      obtain ⟨⟨hMk0, _⟩, hMka⟩ :=
        mem_rowMarginSlice_iff.1 (sinkhornPair_fst_mem_rowMarginSlice hK hK_row hK_col ha hb k)
      have hsupp_k : ∀ ij : ι × κ, (sinkhornPair K a b k).1 ij.1 ij.2 = 0 →
          M_star ij.1 ij.2 = 0 := fun ij h0 ↦
        hM_starK ij.1 ij.2 ((sinkhornPair_fst_eq_zero_iff hK hK_row hK_col ha hb k ij.1 ij.2).1 h0)
      have hmass_k : ∑ ij : ι × κ, M_star ij.1 ij.2 =
          ∑ ij : ι × κ, (sinkhornPair K a b k).1 ij.1 ij.2 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; simp_rw [hM_stara, hMka]
      have hpinsker := InformationTheory.sum_abs_sub_sq_le_two_mul_sum_mul_discreteKLDiv
        (p := fun ij : ι × κ ↦ M_star ij.1 ij.2)
        (q := fun ij : ι × κ ↦ (sinkhornPair K a b k).1 ij.1 ij.2)
        (fun ij ↦ hM_star0 ij.1 ij.2) (fun ij ↦ hMk0 ij.1 ij.2) hmass_k hsupp_k
      have hkl_eq : InformationTheory.discreteKLDiv (fun ij : ι × κ ↦ M_star ij.1 ij.2)
          (fun ij : ι × κ ↦ (sinkhornPair K a b k).1 ij.1 ij.2) =
          relEntropy M_star (sinkhornPair K a b k).1 := by
        rw [InformationTheory.discreteKLDiv_eq_sum_sub hsupp_k, Fintype.sum_prod_type,
          relEntropy_def]
      have hsum_a : ∑ ij : ι × κ, M_star ij.1 ij.2 = ∑ i', a i' := by
        rw [Fintype.sum_prod_type]; simp_rw [hM_stara]
      rw [hkl_eq, hsum_a] at hpinsker
      have hle_l1 : |(sinkhornPair K a b k).1 i j - M_star i j| ≤
          ∑ ij : ι × κ, |M_star ij.1 ij.2 - (sinkhornPair K a b k).1 ij.1 ij.2| := by
        rw [abs_sub_comm]; exact Finset.single_le_sum
          (f := fun ij : ι × κ ↦ |M_star ij.1 ij.2 - (sinkhornPair K a b k).1 ij.1 ij.2|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (i, j))
      exact hle_l1.trans (Real.le_sqrt_of_sq_le hpinsker)
    exact Metric.tendsto_nhds.2 fun ε hε ↦
      (Metric.tendsto_nhds.1 hdist_tendsto ε hε).mono fun k hk ↦ by simpa [Real.dist_eq] using hk
  have hN_succ_tendsto : Filter.Tendsto (fun k ↦ (sinkhornPair K a b (k + 1)).2)
      Filter.atTop (𝓝 N_star) := by
    rw [hN_eq_col]; refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
    have hcol_tendsto : Filter.Tendsto (fun k ↦ ∑ i', (sinkhornPair K a b k).1 i' j)
        Filter.atTop (𝓝 (∑ i', M_star i' j)) :=
      tendsto_sum_finset fun i' _ ↦ tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hM_tendsto i') j
    have hquot := ((tendsto_const_nhds (x := b j)).div hcol_tendsto (hcolM_pos j).ne').mul
      (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hM_tendsto i) j)
    rw [colMargScale_apply_of_sum_ne_zero (hcolM_pos j).ne']
    exact hquot.congr fun k ↦ by
      rw [sinkhornPair_succ_snd,
        colMargScale_apply_of_sum_ne_zero
          (sum_sinkhornPair_fst_col_pos hK hK_row hK_col ha hb k j).ne']
      rfl
  exact ⟨(M_star, N_star), ⟨hM_star, hN_star⟩, hmin_star,
    hM_tendsto.prodMk_nhds ((Filter.tendsto_add_atTop_iff_nat 1).1 hN_succ_tendsto),
    hrel_eq_α ▸ hobj_tendsto⟩

/-- **`I`-projection convergence under approximate scalability.** -/
theorem exists_unique_isMinOn_and_tendsto_sinkhornPair_of_approxScalable (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (happrox : ApproxScalable K a b) :
    ∃! P_star : Matrix ι κ ℝ, P_star ∈ rowMarginSlice K a ∩ colMarginSlice K b ∧
      (∀ Q ∈ rowMarginSlice K a ∩ colMarginSlice K b, relEntropy P_star K ≤ relEntropy Q K) ∧
      Filter.Tendsto (fun k ↦ (sinkhornPair K a b k).1) Filter.atTop (𝓝 P_star) ∧
      Filter.Tendsto (fun k ↦ (sinkhornPair K a b k).2) Filter.atTop (𝓝 P_star) ∧
      Filter.Tendsto (fun k ↦ relEntropy (sinkhornPair K a b k).1 (sinkhornPair K a b k).2)
        Filter.atTop (𝓝 0) := by
  obtain ⟨P₀, hP₀⟩ := (approxScalable_iff_nonempty_inter hK).1 happrox
  obtain ⟨⟨M_star, N_star⟩, hMN_mem, hmin_star, htend, hobj⟩ :=
    exists_isMinOn_and_tendsto_sinkhornPair hK hK_row hK_col ha hb
  have hM_star : M_star ∈ rowMarginSlice K a := hMN_mem.1
  have hN_star : N_star ∈ colMarginSlice K b := hMN_mem.2
  have hle0 : extRelEntropy M_star N_star ≤ 0 := by
    simpa [extRelEntropy_self] using isMinOn_iff.1 hmin_star (P₀, P₀) ⟨hP₀.1, hP₀.2⟩
  obtain ⟨⟨hM0, _⟩, hMa⟩ := mem_rowMarginSlice_iff.1 hM_star
  obtain ⟨⟨hN0, _⟩, hNb⟩ := mem_colMarginSlice_iff.1 hN_star
  have hmass : ∑ i, ∑ j, M_star i j = ∑ i, ∑ j, N_star i j := by
    simp_rw [hMa]; rw [happrox.sum_eq, Finset.sum_comm (f := fun i j ↦ N_star i j)]; simp_rw [hNb]
  have heq : M_star = N_star := (extRelEntropy_eq_zero_iff hM0 hN0 hmass).1
    (le_antisymm hle0 (extRelEntropy_nonneg_of_sum_eq hM0 hN0 hmass))
  subst heq
  have hM_inter : M_star ∈ rowMarginSlice K a ∩ colMarginSlice K b := ⟨hM_star, hN_star⟩
  have hM_tend := continuous_fst.continuousAt.tendsto.comp htend
  have hN_tend := continuous_snd.continuousAt.tendsto.comp htend
  have hIproj := (isMinOn_relEntropy_inter_of_tendsto_isDiagonalScaling
    (exists_isDiagonalScaling_sinkhornPair_fst hK hK_row hK_col ha hb) hM_tend hM_inter).1
  obtain ⟨_, _, huniq⟩ := exists_unique_relEntropy_minOn_inter ⟨M_star, hM_inter⟩
  rw [relEntropy_self] at hobj
  exact ⟨M_star, ⟨hM_inter, isMinOn_iff.1 hIproj, hM_tend, hN_tend, hobj⟩,
    fun P' ⟨hP', hminP', _, _, _⟩ ↦
      (huniq P' ⟨hP', hminP'⟩).trans (huniq M_star ⟨hM_inter, isMinOn_iff.1 hIproj⟩).symm⟩

/-- Direct `I`-projection convergence for any `I`-projection `P_star`. -/
theorem tendsto_sinkhornPair_of_isMinOn_relEntropy_inter (hK : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, 0 < ∑ j, K i j) (hK_col : ∀ j, 0 < ∑ i, K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hP_star : P_star ∈ rowMarginSlice K a ∩ colMarginSlice K b)
    (hmin : IsMinOn (fun M ↦ relEntropy M K) (rowMarginSlice K a ∩ colMarginSlice K b) P_star) :
    Filter.Tendsto (fun k ↦ (sinkhornPair K a b k).1) Filter.atTop (𝓝 P_star) ∧
      Filter.Tendsto (fun k ↦ (sinkhornPair K a b k).2) Filter.atTop (𝓝 P_star) := by
  obtain ⟨Q, ⟨hQ, hQmin, ht1, ht2, _⟩, _⟩ :=
    exists_unique_isMinOn_and_tendsto_sinkhornPair_of_approxScalable hK hK_row hK_col ha hb
      ((approxScalable_iff_nonempty_inter hK).2 ⟨P_star, hP_star⟩)
  obtain ⟨_, _, huniq⟩ := exists_unique_relEntropy_minOn_inter ⟨P_star, hP_star⟩
  exact ((huniq Q ⟨hQ, hQmin⟩).trans (huniq P_star ⟨hP_star, isMinOn_iff.1 hmin⟩).symm) ▸ ⟨ht1, ht2⟩

/-- **Sinkhorn–Knopp limit under exact scalability.** -/
theorem IsDiagonalScaling.tendsto_sinkhornPair (hP : IsDiagonalScaling P_star K u v)
    (hK : ∀ i j, 0 ≤ K i j) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hPm : HasMarginals P_star a b) :
    Filter.Tendsto (fun k ↦ (sinkhornPair K a b k).1) Filter.atTop (𝓝 P_star) ∧
      Filter.Tendsto (fun k ↦ (sinkhornPair K a b k).2) Filter.atTop (𝓝 P_star) := by
  have hK_row : ∀ i, 0 < ∑ j, K i j := fun i ↦ (Finset.sum_nonneg fun j _ ↦ hK i j).lt_of_ne'
    fun h0 ↦ (ha i).ne' <| (((hasMarginals_def _ _ _).1 hPm).1 i).symm.trans <|
      Finset.sum_eq_zero fun j _ ↦ by
        rw [(isDiagonalScaling_def _ _ _ _).1 hP i j,
          (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hK i j').1 h0 j (Finset.mem_univ j),
          mul_zero, zero_mul]
  have hK_col : ∀ j, 0 < ∑ i, K i j := fun j ↦ (Finset.sum_nonneg fun i _ ↦ hK i j).lt_of_ne'
    fun h0 ↦ (hb j).ne' <| (((hasMarginals_def _ _ _).1 hPm).2 j).symm.trans <|
      Finset.sum_eq_zero fun i _ ↦ by
        rw [(isDiagonalScaling_def _ _ _ _).1 hP i j,
          (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hK i' j).1 h0 i (Finset.mem_univ i),
          mul_zero, zero_mul]
  obtain ⟨hP_mem, hP_min⟩ := hP.isMinOn_relEntropy_inter_of_nonneg hK hu hv hPm
  exact tendsto_sinkhornPair_of_isMinOn_relEntropy_inter hK hK_row hK_col ha hb hP_mem hP_min
end CsiszarTusnady
end Matrix
