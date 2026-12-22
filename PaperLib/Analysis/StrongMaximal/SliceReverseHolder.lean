module

public import PaperLib.Analysis.StrongMaximal.StrongWeight

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Coordinate-Block Slice Inheritance, Biparameter Reverse Hölder, and Left-Openness

This module develops coordinate-block slice inheritance for dyadic strong Muckenhoupt weights
$A_p(\mathcal{R}_d)$ (`1 < p < ∞`) on `Fin d → ℝ`, together with the biparameter dyadic Reverse
Hölder inequality and quantitative left-openness on `Fin 2 → ℝ`:

1. **Coordinate-block splitting and almost-everywhere slice inheritance**:
   - `MeasureTheory.IsDyadicStrongMuckenhouptWeight.ae_restrict_piSubtype`: for any decidable
     coordinate predicate `P : Fin d → Prop`, Lebesgue-almost every complementary slice
     `y : {i // ¬ P i} → ℝ` induces a dyadic strong $A_p$ weight on
     `Fin (Fintype.card {i // P i}) → ℝ` with characteristic bounded by
     `dyadicStrongMuckenhouptConst 𝒟 p w`.
   - `MeasureTheory.IsDyadicStrongMuckenhouptWeight.ae_slice_one` and
     `MeasureTheory.IsDyadicStrongMuckenhouptWeight.ae_slice_two`: almost-everywhere inheritance
     for one-dimensional coordinate slices `t ↦ w (Function.update x i t)` and two-dimensional
     coordinate-pair slices `z ↦ w (Function.update (Function.update x i (z 0)) j (z 1))`
     (`i ≠ j`).
2. **Biparameter dyadic Reverse Hölder and quantitative left-openness on `Fin 2 → ℝ`**:
   - `MeasureTheory.IsDyadicStrongMuckenhouptWeight.dyadicMuckenhouptConst1D_setLAverage_fst_le`
     and
     `MeasureTheory.IsDyadicStrongMuckenhouptWeight.isDyadicMuckenhouptWeight1D_setLAverage_fst`:
     horizontal dyadic interval averages `y ↦ ⨍⁻ s in (𝒟 0).interval k₀ m₀, w ![s, y] ∂volume`
     belong to `IsDyadicMuckenhouptWeight1D (𝒟 1) p` with characteristic at most `K`.
   - `MeasureTheory.IsDyadicStrongMuckenhouptWeight.rpow_setLAverage_dyadicRect2_le_four_mul`:
     iterated one-dimensional dyadic Reverse Hölder on `Fin 2 → ℝ` with exponent
     `reverseHolderExponent p K` and constant `4`.
   - `MeasureTheory.leftOpenLowerConst`, `MeasureTheory.leftOpenUpperConst`, and
     `MeasureTheory.IsDyadicStrongMuckenhouptWeight.exists_left_open_two`: quantitative
     left-openness `w ∈ A_r(ℛ₂)` for `r = 1 + (p - 1) / (1 + δ) < p` with explicit constant
     `4 ^ ((p - 1) / (1 + δ)) * K` and two-sided asymptotic `p - r ~_p K ^ (-(1 / (p - 1)))`.

## Main declarations

* `MeasureTheory.IsDyadicStrongMuckenhouptWeight.ae_restrict_piSubtype`: general coordinate-block
  almost-everywhere slice inheritance for dyadic strong $A_p$ weights.
* `MeasureTheory.IsDyadicStrongMuckenhouptWeight.ae_slice_one`,
  `MeasureTheory.IsDyadicStrongMuckenhouptWeight.ae_slice_two`: one-dimensional and
  two-dimensional coordinate slice inheritance.
* `MeasureTheory.IsDyadicStrongMuckenhouptWeight.dyadicMuckenhouptConst1D_setLAverage_fst_le`,
  `MeasureTheory.IsDyadicStrongMuckenhouptWeight.isDyadicMuckenhouptWeight1D_setLAverage_fst`:
  one-dimensional dyadic $A_p$ property of horizontal dyadic interval averages.
* `MeasureTheory.IsDyadicStrongMuckenhouptWeight.rpow_setLAverage_dyadicRect2_le_four_mul`:
  biparameter dyadic Reverse Hölder inequality on `Fin 2 → ℝ`.
* `MeasureTheory.leftOpenLowerConst`, `MeasureTheory.leftOpenUpperConst`,
  `MeasureTheory.IsDyadicStrongMuckenhouptWeight.exists_left_open_two`: quantitative two-dimensional
  left-openness with explicit constants.

## References

* Sheldy Ombrosi, Guillermo Rey, *Improved weighted bounds for the strong maximal function*,
  arXiv:2609.17246 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Coordinate-Block Splitting and Almost-Everywhere Slice Inheritance -/

section SliceInheritance

private noncomputable def blockSplitEquiv {d : ℕ} (P : Fin d → Prop) [DecidablePred P] :
    (Fin d → ℝ) ≃ᵐ
      (Fin (Fintype.card {i // P i}) → ℝ) × (Fin (Fintype.card {i // ¬ P i}) → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) P).trans
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card {i // P i}) ↦ ℝ)
      (Fintype.equivFin {i // P i})).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card {i // ¬ P i}) ↦ ℝ)
        (Fintype.equivFin {i // ¬ P i})))

private lemma volume_preserving_blockSplitEquiv {d : ℕ} (P : Fin d → Prop) [DecidablePred P] :
    MeasurePreserving (blockSplitEquiv P) volume (volume.prod volume) :=
  (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) P).trans
    ((volume_measurePreserving_piCongrLeft
        (fun _ : Fin (Fintype.card {i // P i}) ↦ ℝ) (Fintype.equivFin {i // P i})).prod
      (volume_measurePreserving_piCongrLeft
        (fun _ : Fin (Fintype.card {i // ¬ P i}) ↦ ℝ) (Fintype.equivFin {i // ¬ P i})))

private noncomputable def mergeBlockIdx {d : ℕ} (P : Fin d → Prop) [DecidablePred P]
    (k₁ : Fin (Fintype.card {i // P i}) → ℤ)
    (k₂ : Fin (Fintype.card {i // ¬ P i}) → ℤ) : Fin d → ℤ :=
  fun i ↦ if hi : P i then k₁ (Fintype.equivFin {i // P i} ⟨i, hi⟩)
    else k₂ (Fintype.equivFin {i // ¬ P i} ⟨i, hi⟩)

private lemma blockSplitEquiv_symm_apply_of_pos {d : ℕ} (P : Fin d → Prop) [DecidablePred P]
    (x : Fin (Fintype.card {i // P i}) → ℝ) (y : Fin (Fintype.card {i // ¬ P i}) → ℝ)
    {i : Fin d} (hi : P i) :
    (blockSplitEquiv P).symm (x, y) i = x (Fintype.equivFin {i // P i} ⟨i, hi⟩) := by
  dsimp [blockSplitEquiv, MeasurableEquiv.piEquivPiSubtypeProd, MeasurableEquiv.piCongrLeft]
  exact dite_eq_left hi

private lemma blockSplitEquiv_symm_apply_of_neg {d : ℕ} (P : Fin d → Prop) [DecidablePred P]
    (x : Fin (Fintype.card {i // P i}) → ℝ) (y : Fin (Fintype.card {i // ¬ P i}) → ℝ)
    {i : Fin d} (hi : ¬ P i) :
    (blockSplitEquiv P).symm (x, y) i = y (Fintype.equivFin {i // ¬ P i} ⟨i, hi⟩) := by
  dsimp [blockSplitEquiv, MeasurableEquiv.piEquivPiSubtypeProd, MeasurableEquiv.piCongrLeft]
  exact dite_eq_right hi

private lemma preimage_blockSplitEquiv_symm_dyadicRect {d : ℕ} (𝒟 : Fin d → DyadicGrid)
    (P : Fin d → Prop) [DecidablePred P]
    (k₁ m₁ : Fin (Fintype.card {i // P i}) → ℤ)
    (k₂ m₂ : Fin (Fintype.card {i // ¬ P i}) → ℤ) :
    (blockSplitEquiv P).symm ⁻¹'
        dyadicRect 𝒟 (mergeBlockIdx P k₁ k₂) (mergeBlockIdx P m₁ m₂) =
      dyadicRect (fun a ↦ 𝒟 ((Fintype.equivFin {i // P i}).symm a).val) k₁ m₁ ×ˢ
        dyadicRect (fun b ↦ 𝒟 ((Fintype.equivFin {i // ¬ P i}).symm b).val) k₂ m₂ := by
  ext ⟨x, y⟩
  simp only [mem_preimage, mem_dyadicRect_iff, mem_prod]
  refine ⟨fun h ↦ ⟨fun a ↦ ?_, fun b ↦ ?_⟩, fun ⟨h₁, h₂⟩ i ↦ ?_⟩
  · have hi : P ((Fintype.equivFin {i // P i}).symm a).val :=
      ((Fintype.equivFin {i // P i}).symm a).property
    have h0 := h ((Fintype.equivFin {i // P i}).symm a).val
    rw [blockSplitEquiv_symm_apply_of_pos P x y hi] at h0
    simp only [mergeBlockIdx, dite_eq_left hi, Subtype.coe_eta, Equiv.apply_symm_apply] at h0
    exact h0
  · have hi : ¬ P ((Fintype.equivFin {i // ¬ P i}).symm b).val :=
      ((Fintype.equivFin {i // ¬ P i}).symm b).property
    have h0 := h ((Fintype.equivFin {i // ¬ P i}).symm b).val
    rw [blockSplitEquiv_symm_apply_of_neg P x y hi] at h0
    simp only [mergeBlockIdx, dite_eq_right hi, Subtype.coe_eta, Equiv.apply_symm_apply] at h0
    exact h0
  · by_cases hi : P i
    · rw [blockSplitEquiv_symm_apply_of_pos P x y hi]
      simp only [mergeBlockIdx, dite_eq_left hi]
      simpa only [Equiv.symm_apply_apply] using h₁ (Fintype.equivFin {i // P i} ⟨i, hi⟩)
    · rw [blockSplitEquiv_symm_apply_of_neg P x y hi]
      simp only [mergeBlockIdx, dite_eq_right hi]
      simpa only [Equiv.symm_apply_apply] using h₂ (Fintype.equivFin {i // ¬ P i} ⟨i, hi⟩)

private lemma setLAverage_dyadicRect_split {d : ℕ} (𝒟 : Fin d → DyadicGrid)
    (P : Fin d → Prop) [DecidablePred P]
    {g : (Fin d → ℝ) → ℝ≥0∞} (hg : AEMeasurable g volume)
    (k₁ m₁ : Fin (Fintype.card {i // P i}) → ℤ)
    (k₂ m₂ : Fin (Fintype.card {i // ¬ P i}) → ℤ) :
    ⨍⁻ z in dyadicRect 𝒟 (mergeBlockIdx P k₁ k₂) (mergeBlockIdx P m₁ m₂), g z ∂volume =
      ⨍⁻ y in dyadicRect (fun b ↦ 𝒟 ((Fintype.equivFin {i // ¬ P i}).symm b).val) k₂ m₂,
        (⨍⁻ x in dyadicRect (fun a ↦ 𝒟 ((Fintype.equivFin {i // P i}).symm a).val) k₁ m₁,
          g ((blockSplitEquiv P).symm (x, y)) ∂volume) ∂volume := by
  set 𝒟₁ : Fin (Fintype.card {i // P i}) → DyadicGrid :=
    fun a ↦ 𝒟 ((Fintype.equivFin {i // P i}).symm a).val
  set 𝒟₂ : Fin (Fintype.card {i // ¬ P i}) → DyadicGrid :=
    fun b ↦ 𝒟 ((Fintype.equivFin {i // ¬ P i}).symm b).val
  set R := dyadicRect 𝒟 (mergeBlockIdx P k₁ k₂) (mergeBlockIdx P m₁ m₂)
  set R₁ := dyadicRect 𝒟₁ k₁ m₁
  set R₂ := dyadicRect 𝒟₂ k₂ m₂
  have hΦ := (volume_preserving_blockSplitEquiv P).symm
  have hpre : (blockSplitEquiv P).symm ⁻¹' R = R₁ ×ˢ R₂ :=
    preimage_blockSplitEquiv_symm_dyadicRect 𝒟 P k₁ m₁ k₂ m₂
  have hvol : volume R = volume R₁ * volume R₂ := by
    rw [← hΦ.measure_preimage (measurableSet_dyadicRect _ _ _).nullMeasurableSet,
      hpre, Measure.prod_prod]
  have hg' : AEMeasurable (fun p ↦ g ((blockSplitEquiv P).symm p)) (volume.prod volume) :=
    hg.comp_quasiMeasurePreserving hΦ.quasiMeasurePreserving
  have hint : ∫⁻ z in R, g z ∂volume =
      ∫⁻ y in R₂, (∫⁻ x in R₁, g ((blockSplitEquiv P).symm (x, y)) ∂volume) ∂volume := by
    rw [← hΦ.setLIntegral_comp_preimage_emb (blockSplitEquiv P).symm.measurableEmbedding g R,
      hpre, setLIntegral_prod_symm _ hg'.restrict]
  have hR₁0 : volume R₁ ≠ 0 := (volume_dyadicRect_pos 𝒟₁ k₁ m₁).ne'
  have hR₁top : volume R₁ ≠ ∞ := volume_dyadicRect_ne_top 𝒟₁ k₁ m₁
  simp_rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
  rw [hint, hvol, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hR₁0),
    ENNReal.mul_inv (.inl hR₁0) (.inl hR₁top), mul_comm (volume R₁)⁻¹, mul_assoc]

private lemma setLAverage_dyadicRect_pos_of_ae_pos {m : ℕ} (𝒢 : Fin m → DyadicGrid)
    (k m₀ : Fin m → ℤ) {g : (Fin m → ℝ) → ℝ≥0∞}
    (hg_meas : AEMeasurable g volume) (hg_pos : ∀ᵐ x ∂volume, 0 < g x) :
    0 < ⨍⁻ x in dyadicRect 𝒢 k m₀, g x ∂volume := by
  rw [setLAverage_eq]
  refine ENNReal.div_pos ?_ (volume_dyadicRect_ne_top 𝒢 k m₀)
  rw [lintegral_congr_ae (ae_restrict_of_ae hg_meas.ae_eq_mk), ← pos_iff_ne_zero,
    lintegral_pos_iff_support hg_meas.measurable_mk]
  have hae : ∀ᵐ x ∂volume.restrict (dyadicRect 𝒢 k m₀),
      x ∈ Function.support (hg_meas.mk g) := by
    filter_upwards [ae_restrict_of_ae hg_pos, ae_restrict_of_ae hg_meas.ae_eq_mk] with x hx hmk
    exact Function.mem_support.mpr (hmk ▸ hx.ne')
  by_contra hle
  have huniv : (volume.restrict (dyadicRect 𝒢 k m₀)) univ = 0 := by
    rw [← union_compl_self (Function.support (hg_meas.mk g))]
    exact measure_union_null (nonpos_iff_eq_zero.mp (not_lt.mp hle)) (ae_iff.mp hae)
  rw [Measure.restrict_apply_univ] at huniv
  exact (volume_dyadicRect_pos 𝒢 k m₀).ne' huniv

private lemma ae_tendsto_setLAverage_dyadicCube {m : ℕ} (𝒢 : Fin m → DyadicGrid)
    {F : (Fin m → ℝ) → ℝ≥0∞} (hF_meas : AEMeasurable F volume)
    (hF_int : ∀ m₀ : Fin m → ℤ, ∫⁻ y in dyadicRect 𝒢 (fun _ ↦ 0) m₀, F y ∂volume < ∞) :
    ∀ᵐ y : Fin m → ℝ ∂volume,
      Tendsto (fun n : ℕ ↦
        ⨍⁻ z in dyadicRect 𝒢 (fun _ ↦ -(n : ℤ)) (fun j ↦ (𝒢 j).index (-(n : ℤ)) (y j)),
          F z ∂volume)
        atTop (𝓝 (F y)) := by
  have hN : ∀ N : ℕ, ∀ᵐ y : Fin m → ℝ ∂volume, y ∈ Metric.ball (0 : Fin m → ℝ) (N + 1) →
      Tendsto (fun n : ℕ ↦
        ⨍⁻ z in dyadicRect 𝒢 (fun _ ↦ -(n : ℤ)) (fun j ↦ (𝒢 j).index (-(n : ℤ)) (y j)),
          F z ∂volume)
        atTop (𝓝 (F y)) := by
    intro N
    let B : Set (Fin m → ℝ) := Metric.ball (0 : Fin m → ℝ) (N + 1)
    let FN : (Fin m → ℝ) → ℝ≥0∞ := B.indicator F
    have hFN_meas : AEMeasurable FN volume := hF_meas.indicator measurableSet_ball
    let lo : Fin m → ℤ := fun j ↦ ⌊-((N : ℝ) + 1) - (𝒢 j).origin 0⌋
    let hi : Fin m → ℤ := fun j ↦ ⌈((N : ℝ) + 1) - (𝒢 j).origin 0⌉
    let box : Finset (Fin m → ℤ) := Fintype.piFinset fun j ↦ Finset.Icc (lo j) (hi j)
    have hB_cov : B ⊆ ⋃ m₀ ∈ box, dyadicRect 𝒢 (fun _ ↦ 0) m₀ := by
      intro y hy
      have hy_norm : ‖y‖ < (N : ℝ) + 1 := by simpa [B, Metric.mem_ball] using hy
      refine mem_biUnion (Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ⟨?_, ?_⟩)
        (mem_dyadicRect_index 𝒢 (fun _ ↦ 0) y)
      · have h1 : -((N : ℝ) + 1) ≤ y j :=
          neg_le_of_abs_le ((Real.norm_eq_abs _ ▸ norm_le_pi_norm y j).trans hy_norm.le)
        have h2 : -((N : ℝ) + 1) - (𝒢 j).origin 0 ≤ (y j - (𝒢 j).origin 0) / (2 : ℝ) ^ (0 : ℤ) := by
          rw [zpow_zero, div_one]; linarith
        rw [DyadicGrid.index_def]
        exact Int.floor_mono h2
      · have h1 : y j ≤ (N : ℝ) + 1 :=
          (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ norm_le_pi_norm y j).trans hy_norm.le)
        have h2 : ((𝒢 j).index 0 (y j) : ℝ) ≤ y j - (𝒢 j).origin 0 := by
          rw [DyadicGrid.index_def, zpow_zero, div_one]
          exact Int.floor_le _
        exact Int.cast_le.mp (h2.trans ((sub_le_sub_right h1 _).trans (Int.le_ceil _)))
    have hFN_top : ∫⁻ y, FN y ∂volume ≠ ∞ := by
      rw [lintegral_indicator measurableSet_ball]
      exact (((lintegral_mono_set hB_cov).trans ((lintegral_biUnion_finset
        (fun _ _ _ _ hne ↦ disjoint_dyadicRect_iff.mpr hne)
        (fun _ _ ↦ measurableSet_dyadicRect _ _ _) F).le)).trans_lt
          (ENNReal.sum_lt_top.mpr fun m₀ _ ↦ hF_int m₀)).ne
    let v := IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure (Fin m → ℝ)) 1
    filter_upwards [v.ae_tendsto_lintegral_div hFN_meas hFN_top] with y hy_diff hyB
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hyB)
    let r : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-(n : ℤ)) / 2
    let c : ℕ → Fin m → ℝ := fun n j ↦
      (𝒢 j).origin (-(n : ℤ)) +
        (((𝒢 j).index (-(n : ℤ)) (y j) : ℝ) + 1 / 2) * (2 : ℝ) ^ (-(n : ℤ))
    let C : ℕ → Set (Fin m → ℝ) := fun n ↦
      dyadicRect 𝒢 (fun _ ↦ -(n : ℤ)) (fun j ↦ (𝒢 j).index (-(n : ℤ)) (y j))
    have hr_pos : ∀ n, 0 < r n := fun n ↦ by dsimp [r]; positivity
    have hr_tendsto : Tendsto r atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun n ↦ mem_Ioi.mpr (hr_pos n))
      have hpow : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ)) ^ n / 2) atTop (𝓝 (0 / 2)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).div_const 2
      rw [zero_div] at hpow
      refine hpow.congr fun n ↦ ?_
      dsimp [r]; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    have hC_sub_ball : ∀ n, C n ⊆ Metric.closedBall (c n) (r n) := fun n z hz ↦ by
      rw [closedBall_pi _ (hr_pos n).le]
      simp only [C, dyadicRect_def, DyadicGrid.interval_def, Set.mem_pi, mem_univ,
        forall_true_left, mem_Ico] at hz
      simp only [Set.mem_pi, mem_univ, forall_true_left, Real.closedBall_eq_Icc, mem_Icc, c, r]
      intro j
      exact ⟨by linarith [(hz j).1], by linarith [(hz j).2]⟩
    have hC_ae_ball : ∀ n, C n =ᵐ[volume] Metric.closedBall (c n) (r n) := fun n ↦ by
      have hB_eq : Metric.closedBall (c n) (r n) =
          Set.univ.pi fun j ↦ Icc (c n j - r n) (c n j + r n) := by
        rw [closedBall_pi _ (hr_pos n).le]
        exact Set.pi_congr rfl fun j _ ↦ Real.closedBall_eq_Icc
      have hvol_eq : volume (Metric.closedBall (c n) (r n)) = volume (C n) := by
        rw [hB_eq, volume_pi_pi, volume_dyadicRect]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Real.volume_Icc]
        congr 1
        dsimp [r]
        ring
      have hdiff_null : volume (Metric.closedBall (c n) (r n) \ C n) = 0 := by
        rw [measure_sdiff (hC_sub_ball n) (measurableSet_dyadicRect _ _ _).nullMeasurableSet
          (volume_dyadicRect_ne_top _ _ _), hvol_eq, tsub_self]
      change ∀ᵐ z ∂volume, z ∈ C n ↔ z ∈ Metric.closedBall (c n) (r n)
      rw [ae_iff]
      refine measure_mono_null (fun z hz ↦ ?_) hdiff_null
      refine ⟨?_, fun hC ↦ hz (iff_of_true hC (hC_sub_ball n hC))⟩
      by_contra hB
      exact hz (iff_of_false (fun hC ↦ hB (hC_sub_ball n hC)) hB)
    have hy_in_ball : ∀ n, dist y (c n) ≤ 1 * r n := fun n ↦ by
      rw [one_mul, ← mem_closedBall]
      exact hC_sub_ball n (mem_dyadicRect_index 𝒢 (fun _ ↦ -(n : ℤ)) y)
    have hlim_FN : Tendsto (fun n ↦ ⨍⁻ z in C n, FN z ∂volume) atTop (𝓝 (FN y)) := by
      have h1 := hy_diff.comp
        (IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt volume c r hr_tendsto
          (Eventually.of_forall hy_in_ball))
      refine h1.congr fun n ↦ ?_
      dsimp [Function.comp_def]
      rw [setLAverage_eq, measure_congr (hC_ae_ball n),
        Measure.restrict_congr_set (hC_ae_ball n)]
    have hev_eq : ∀ᶠ n in atTop, ⨍⁻ z in C n, FN z ∂volume = ⨍⁻ z in C n, F z ∂volume := by
      have hr2 : Tendsto (fun n ↦ 2 * r n) atTop (𝓝 (2 * 0)) :=
        tendsto_const_nhds.mul (tendsto_nhds_of_tendsto_nhdsWithin hr_tendsto)
      rw [mul_zero] at hr2
      filter_upwards [(tendsto_order.1 hr2).2 ε hε_pos] with n hn
      have hCn_sub_B : C n ⊆ B := fun z hz ↦ by
        refine hε_sub (Metric.mem_ball.mpr ?_)
        have hzc : dist z (c n) ≤ r n := Metric.mem_closedBall.mp (hC_sub_ball n hz)
        have hyc : dist (c n) y ≤ r n := by
          rw [dist_comm]; simpa only [one_mul] using hy_in_ball n
        linarith [dist_triangle z (c n) y]
      rw [setLAverage_eq, setLAverage_eq]
      congr 1
      refine setLIntegral_congr_fun (measurableSet_dyadicRect _ _ _) fun z hz ↦ ?_
      exact indicator_of_mem (hCn_sub_B hz) F
    dsimp only [FN] at hlim_FN
    rw [indicator_of_mem hyB] at hlim_FN
    exact hlim_FN.congr' hev_eq
  filter_upwards [ae_all_iff.mpr hN] with y hy
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ‖y‖
  exact hy N (Metric.mem_ball.mpr (by simpa using hN_gt.trans (by linarith)))

private lemma ae_slice_aemeasurable_and_pos {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {g : α × β → ℝ≥0∞} (hg_meas : AEMeasurable g (μ.prod ν))
    (hg_pos : ∀ᵐ p ∂(μ.prod ν), 0 < g p ∧ g p < ∞) :
    ∀ᵐ y ∂ν, AEMeasurable (fun x ↦ g (x, y)) μ ∧ ∀ᵐ x ∂μ, 0 < g (x, y) ∧ g (x, y) < ∞ := by
  have hswap_eq : ∀ᵐ q : β × α ∂(ν.prod μ), g q.swap = (hg_meas.mk g) q.swap :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg_meas.ae_eq_mk
  have hswap_pos : ∀ᵐ q : β × α ∂(ν.prod μ), 0 < g q.swap ∧ g q.swap < ∞ :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg_pos
  filter_upwards [Measure.ae_ae_of_ae_prod hswap_eq, Measure.ae_ae_of_ae_prod hswap_pos] with
    y hy_eq hy_pos
  refine ⟨(hg_meas.measurable_mk.comp (measurable_prodMk_right (y := y))).aemeasurable.congr ?_,
    hy_pos⟩
  filter_upwards [hy_eq] with x hx
  exact hx.symm

private lemma dyadicStrongMuckenhouptConst_piCongrLeft {m n : ℕ} (e : Fin m ≃ Fin n)
    (𝒟 : Fin n → DyadicGrid) (p : ℝ) (w : (Fin n → ℝ) → ℝ≥0∞) :
    dyadicStrongMuckenhouptConst (fun a ↦ 𝒟 (e a)) p (fun z ↦ w (fun b ↦ z (e.symm b))) =
      dyadicStrongMuckenhouptConst 𝒟 p w := by
  set φ : (Fin m → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) e
  have hφ : MeasurePreserving φ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) e
  have hφ_apply : ∀ z : Fin m → ℝ, φ z = fun b ↦ z (e.symm b) := fun z ↦ by
    ext b; simp [φ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']
  simp_rw [← hφ_apply]
  let idxEquiv : (Fin m → ℤ) ≃ (Fin n → ℤ) := Equiv.piCongrLeft (fun _ : Fin n ↦ ℤ) e
  rw [dyadicStrongMuckenhouptConst_def, dyadicStrongMuckenhouptConst_def, ← idxEquiv.iSup_comp]
  refine iSup_congr fun k ↦ ?_
  rw [← idxEquiv.iSup_comp]
  refine iSup_congr fun m' ↦ ?_
  have hpre : φ ⁻¹' dyadicRect 𝒟 (idxEquiv k) (idxEquiv m') =
      dyadicRect (fun a ↦ 𝒟 (e a)) k m' := by
    ext z
    simp only [mem_preimage, mem_dyadicRect_iff, hφ_apply, idxEquiv, Equiv.piCongrLeft,
      Equiv.piCongrLeft', Equiv.coe_fn_symm_mk, eq_rec_constant]
    exact ⟨fun h a ↦ by simpa using h (e a),
      fun h b ↦ by simpa only [Equiv.apply_symm_apply] using h (e.symm b)⟩
  have hvol : volume (dyadicRect 𝒟 (idxEquiv k) (idxEquiv m')) =
      volume (dyadicRect (fun a ↦ 𝒟 (e a)) k m') := by
    rw [← hpre, ← hφ.map_eq,
      Measure.map_apply φ.measurable (measurableSet_dyadicRect _ _ _)]
  have havg : ∀ g : (Fin n → ℝ) → ℝ≥0∞,
      ⨍⁻ x in dyadicRect 𝒟 (idxEquiv k) (idxEquiv m'), g x ∂volume =
        ⨍⁻ z in dyadicRect (fun a ↦ 𝒟 (e a)) k m', g (φ z) ∂volume := fun g ↦ by
    rw [setLAverage_eq, setLAverage_eq, hvol, ← hpre]
    congr 1
    exact (hφ.setLIntegral_comp_preimage_emb φ.measurableEmbedding g _).symm
  rw [havg w, havg (fun x ↦ w x ^ (-(1 / (p - 1))))]

private lemma isDyadicStrongMuckenhouptWeight_piCongrLeft {m n : ℕ} (e : Fin m ≃ Fin n)
    (𝒟 : Fin n → DyadicGrid) (p : ℝ) (w : (Fin n → ℝ) → ℝ≥0∞) :
    IsDyadicStrongMuckenhouptWeight (fun a ↦ 𝒟 (e a)) p (fun z ↦ w (fun b ↦ z (e.symm b))) ↔
      IsDyadicStrongMuckenhouptWeight 𝒟 p w := by
  set φ : (Fin m → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) e
  have hφ : MeasurePreserving φ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) e
  have hφ_apply : ∀ z : Fin m → ℝ, φ z = fun b ↦ z (e.symm b) := fun z ↦ by
    ext b; simp [φ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']
  rw [isDyadicStrongMuckenhouptWeight_iff, isDyadicStrongMuckenhouptWeight_iff,
    dyadicStrongMuckenhouptConst_piCongrLeft]
  simp_rw [← hφ_apply]
  refine ⟨fun h ↦ ⟨?_, ?_, h.2.2⟩, fun h ↦ ⟨?_, ?_, h.2.2⟩⟩
  · exact (h.1.comp_quasiMeasurePreserving hφ.symm.quasiMeasurePreserving).congr
      (.of_forall fun x ↦ by dsimp [Function.comp_def]; rw [φ.apply_symm_apply])
  · filter_upwards [hφ.symm.quasiMeasurePreserving.ae h.2.1] with x hx
    rwa [φ.apply_symm_apply] at hx
  · exact h.1.comp_quasiMeasurePreserving hφ.quasiMeasurePreserving
  · exact hφ.quasiMeasurePreserving.ae h.2.1

/-- **Coordinate-block almost-everywhere slice inheritance for dyadic strong $A_p$ weights.**
For any decidable coordinate predicate `P : Fin d → Prop`, Lebesgue-almost every complementary
slice `y : {i // ¬ P i} → ℝ` induces a dyadic strong $A_p$ weight on
`Fin (Fintype.card {i // P i}) → ℝ` with characteristic at most
`dyadicStrongMuckenhouptConst 𝒟 p w`. -/
theorem IsDyadicStrongMuckenhouptWeight.ae_restrict_piSubtype {d : ℕ}
    {𝒟 : Fin d → DyadicGrid} {p : ℝ} {w : (Fin d → ℝ) → ℝ≥0∞}
    (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w) (hp : 1 < p)
    (P : Fin d → Prop) [DecidablePred P] :
    ∀ᵐ y : {i // ¬ P i} → ℝ ∂volume,
      let e₁ := Fintype.equivFin {i // P i}
      let 𝒟₁ : Fin (Fintype.card {i // P i}) → DyadicGrid := fun i ↦ 𝒟 (e₁.symm i).val
      let w_y : (Fin (Fintype.card {i // P i}) → ℝ) → ℝ≥0∞ := fun x ↦
        w ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) P).symm (x ∘ e₁, y))
      dyadicStrongMuckenhouptConst 𝒟₁ p w_y ≤ dyadicStrongMuckenhouptConst 𝒟 p w ∧
        IsDyadicStrongMuckenhouptWeight 𝒟₁ p w_y := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hq : 1 < q := hpq.symm.lt
  let σ : (Fin d → ℝ) → ℝ≥0∞ := fun z ↦ w z ^ (-(1 / (p - 1)))
  have hσ : IsDyadicStrongMuckenhouptWeight 𝒟 q σ :=
    (isDyadicStrongMuckenhouptWeight_dual_iff 𝒟 hpq hw.1 hw.2.1).mpr hw
  set e₁ := Fintype.equivFin {i // P i}
  set e₂ := Fintype.equivFin {i // ¬ P i}
  set 𝒟₁ : Fin (Fintype.card {i // P i}) → DyadicGrid := fun a ↦ 𝒟 (e₁.symm a).val
  set 𝒟₂ : Fin (Fintype.card {i // ¬ P i}) → DyadicGrid := fun b ↦ 𝒟 (e₂.symm b).val
  have hΦ := (volume_preserving_blockSplitEquiv P).symm
  let W_prod : (Fin (Fintype.card {i // P i}) → ℝ) × (Fin (Fintype.card {i // ¬ P i}) → ℝ) →
      ℝ≥0∞ := fun p' ↦ w ((blockSplitEquiv P).symm p')
  have hW_meas : AEMeasurable W_prod (volume.prod volume) :=
    hw.1.comp_quasiMeasurePreserving hΦ.quasiMeasurePreserving
  have hW_pos : ∀ᵐ p' ∂(volume.prod volume), 0 < W_prod p' ∧ W_prod p' < ∞ :=
    hΦ.quasiMeasurePreserving.ae hw.2.1
  let F₁ : (Fin (Fintype.card {i // P i}) → ℤ) → (Fin (Fintype.card {i // P i}) → ℤ) →
      (Fin (Fintype.card {i // ¬ P i}) → ℝ) → ℝ≥0∞ :=
    fun k₁ m₁ y ↦ ⨍⁻ x in dyadicRect 𝒟₁ k₁ m₁, W_prod (x, y) ∂volume
  let F₂ : (Fin (Fintype.card {i // P i}) → ℤ) → (Fin (Fintype.card {i // P i}) → ℤ) →
      (Fin (Fintype.card {i // ¬ P i}) → ℝ) → ℝ≥0∞ :=
    fun k₁ m₁ y ↦ ⨍⁻ x in dyadicRect 𝒟₁ k₁ m₁, W_prod (x, y) ^ (-(1 / (p - 1))) ∂volume
  have hF₁_diff : ∀ (k₁ m₁ : Fin (Fintype.card {i // P i}) → ℤ),
      ∀ᵐ y : Fin (Fintype.card {i // ¬ P i}) → ℝ ∂volume,
        Tendsto (fun n : ℕ ↦
          ⨍⁻ z in dyadicRect 𝒟₂ (fun _ ↦ -(n : ℤ)) (fun j ↦ (𝒟₂ j).index (-(n : ℤ)) (y j)),
            F₁ k₁ m₁ z ∂volume)
          atTop (𝓝 (F₁ k₁ m₁ y)) := by
    intro k₁ m₁
    refine ae_tendsto_setLAverage_dyadicCube 𝒟₂ ?_ fun m₂ ↦ ?_
    · simp_rw [F₁, setLAverage_eq, ENNReal.div_eq_inv_mul]
      exact AEMeasurable.const_mul
        ((hW_meas.mono_measure
          (Measure.prod_mono Measure.restrict_le_self le_rfl)).lintegral_prod_left') _
    · have havg_eq := setLAverage_dyadicRect_split 𝒟 P hw.1 k₁ m₁ (fun _ ↦ 0) m₂
      change ⨍⁻ z in dyadicRect 𝒟 (mergeBlockIdx P k₁ (fun _ ↦ 0)) (mergeBlockIdx P m₁ m₂),
        w z ∂volume = ⨍⁻ y in dyadicRect 𝒟₂ (fun _ ↦ 0) m₂, F₁ k₁ m₁ y ∂volume at havg_eq
      have hlt : ⨍⁻ y in dyadicRect 𝒟₂ (fun _ ↦ 0) m₂, F₁ k₁ m₁ y ∂volume < ∞ := by
        rw [← havg_eq, setLAverage_eq, ← withDensity_apply w (measurableSet_dyadicRect _ _ _)]
        exact ENNReal.div_lt_top (hw.withDensity_dyadicRect_lt_top hp _ _).ne
          (volume_dyadicRect_pos _ _ _).ne'
      rw [setLAverage_eq] at hlt
      have hne_top : ∫⁻ y in dyadicRect 𝒟₂ (fun _ ↦ 0) m₂, F₁ k₁ m₁ y ∂volume ≠ ∞ := by
        intro htop
        rw [htop, ENNReal.top_div_of_ne_top (volume_dyadicRect_ne_top 𝒟₂ (fun _ ↦ 0) m₂)] at hlt
        exact lt_irrefl ∞ hlt
      exact hne_top.lt_top
  have hF₂_diff : ∀ (k₁ m₁ : Fin (Fintype.card {i // P i}) → ℤ),
      ∀ᵐ y : Fin (Fintype.card {i // ¬ P i}) → ℝ ∂volume,
        Tendsto (fun n : ℕ ↦
          ⨍⁻ z in dyadicRect 𝒟₂ (fun _ ↦ -(n : ℤ)) (fun j ↦ (𝒟₂ j).index (-(n : ℤ)) (y j)),
            F₂ k₁ m₁ z ∂volume)
          atTop (𝓝 (F₂ k₁ m₁ y)) := by
    intro k₁ m₁
    refine ae_tendsto_setLAverage_dyadicCube 𝒟₂ ?_ fun m₂ ↦ ?_
    · simp_rw [F₂, setLAverage_eq, ENNReal.div_eq_inv_mul]
      exact AEMeasurable.const_mul
        (((hW_meas.pow_const _).mono_measure
          (Measure.prod_mono Measure.restrict_le_self le_rfl)).lintegral_prod_left') _
    · have havg_eq := setLAverage_dyadicRect_split 𝒟 P hσ.1 k₁ m₁ (fun _ ↦ 0) m₂
      change ⨍⁻ z in dyadicRect 𝒟 (mergeBlockIdx P k₁ (fun _ ↦ 0)) (mergeBlockIdx P m₁ m₂),
        σ z ∂volume = ⨍⁻ y in dyadicRect 𝒟₂ (fun _ ↦ 0) m₂, F₂ k₁ m₁ y ∂volume at havg_eq
      have hlt : ⨍⁻ y in dyadicRect 𝒟₂ (fun _ ↦ 0) m₂, F₂ k₁ m₁ y ∂volume < ∞ := by
        rw [← havg_eq, setLAverage_eq, ← withDensity_apply σ (measurableSet_dyadicRect _ _ _)]
        exact ENNReal.div_lt_top (hσ.withDensity_dyadicRect_lt_top hq _ _).ne
          (volume_dyadicRect_pos _ _ _).ne'
      rw [setLAverage_eq] at hlt
      have hne_top : ∫⁻ y in dyadicRect 𝒟₂ (fun _ ↦ 0) m₂, F₂ k₁ m₁ y ∂volume ≠ ∞ := by
        intro htop
        rw [htop, ENNReal.top_div_of_ne_top (volume_dyadicRect_ne_top 𝒟₂ (fun _ ↦ 0) m₂)] at hlt
        exact lt_irrefl ∞ hlt
      exact hne_top.lt_top
  have hae_y2 : ∀ᵐ y : Fin (Fintype.card {i // ¬ P i}) → ℝ ∂volume,
      dyadicStrongMuckenhouptConst 𝒟₁ p (fun x ↦ W_prod (x, y)) ≤
        dyadicStrongMuckenhouptConst 𝒟 p w ∧
      IsDyadicStrongMuckenhouptWeight 𝒟₁ p (fun x ↦ W_prod (x, y)) := by
    filter_upwards [ae_slice_aemeasurable_and_pos hW_meas hW_pos,
      ae_all_iff.mpr fun p' : (Fin (Fintype.card {i // P i}) → ℤ) ×
        (Fin (Fintype.card {i // P i}) → ℤ) ↦ hF₁_diff p'.1 p'.2,
      ae_all_iff.mpr fun p' : (Fin (Fintype.card {i // P i}) → ℤ) ×
        (Fin (Fintype.card {i // P i}) → ℤ) ↦ hF₂_diff p'.1 p'.2] with
      y ⟨hy_meas, hy_pos⟩ hy_lim₁ hy_lim₂
    have hconst_le : dyadicStrongMuckenhouptConst 𝒟₁ p (fun x ↦ W_prod (x, y)) ≤
        dyadicStrongMuckenhouptConst 𝒟 p w := by
      refine dyadicStrongMuckenhouptConst_le_iff.mpr fun k₁ m₁ ↦ ?_
      let C : ℕ → Set (Fin (Fintype.card {i // ¬ P i}) → ℝ) := fun n ↦
        dyadicRect 𝒟₂ (fun _ ↦ -(n : ℤ)) (fun j ↦ (𝒟₂ j).index (-(n : ℤ)) (y j))
      have hF₁_pos : F₁ k₁ m₁ y ≠ 0 :=
        (setLAverage_dyadicRect_pos_of_ae_pos 𝒟₁ k₁ m₁ hy_meas
          (hy_pos.mono fun _ h ↦ h.1)).ne'
      have hF₂_pos : F₂ k₁ m₁ y ≠ 0 := by
        refine (setLAverage_dyadicRect_pos_of_ae_pos 𝒟₁ k₁ m₁ (hy_meas.pow_const _) ?_).ne'
        filter_upwards [hy_pos] with x ⟨hx0, hxtop⟩
        rw [ENNReal.rpow_neg]
        exact ENNReal.inv_pos.mpr (ENNReal.rpow_ne_top_of_nonneg (by positivity) hxtop.ne)
      have hF₂_pow_ne0 : (F₂ k₁ m₁ y) ^ (p - 1) ≠ 0 := fun h ↦ by
        rcases ENNReal.rpow_eq_zero_iff.mp h with ⟨h0, _⟩ | ⟨_, hneg⟩
        · exact hF₂_pos h0
        · linarith
      have hprod_lim : Tendsto
          (fun n : ℕ ↦ (⨍⁻ z in C n, F₁ k₁ m₁ z ∂volume) *
            (⨍⁻ z in C n, F₂ k₁ m₁ z ∂volume) ^ (p - 1))
          atTop (𝓝 (F₁ k₁ m₁ y * (F₂ k₁ m₁ y) ^ (p - 1))) :=
        ENNReal.Tendsto.mul (hy_lim₁ (k₁, m₁)) (.inl hF₁_pos)
          ((ENNReal.continuous_rpow_const.tendsto _).comp (hy_lim₂ (k₁, m₁))) (.inl hF₂_pow_ne0)
      refine le_of_tendsto' hprod_lim fun n ↦ ?_
      have h1 := setLAverage_dyadicRect_split 𝒟 P hw.1 k₁ m₁ (fun _ ↦ -(n : ℤ))
        (fun j ↦ (𝒟₂ j).index (-(n : ℤ)) (y j))
      have h2 := setLAverage_dyadicRect_split 𝒟 P hσ.1 k₁ m₁ (fun _ ↦ -(n : ℤ))
        (fun j ↦ (𝒟₂ j).index (-(n : ℤ)) (y j))
      change ⨍⁻ z in dyadicRect 𝒟 _ _, w z ∂volume = ⨍⁻ z in C n, F₁ k₁ m₁ z ∂volume at h1
      change ⨍⁻ z in dyadicRect 𝒟 _ _, σ z ∂volume = ⨍⁻ z in C n, F₂ k₁ m₁ z ∂volume at h2
      rw [← h1, ← h2]
      exact mul_rpow_setLAverage_dyadicRect_le 𝒟 p w _ _
    exact ⟨hconst_le, hy_meas, hy_pos, hconst_le.trans_lt hw.2.2⟩
  let c₂ : ({i // ¬ P i} → ℝ) ≃ᵐ (Fin (Fintype.card {i // ¬ P i}) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card {i // ¬ P i}) ↦ ℝ) e₂
  have hc₂ : MeasurePreserving c₂ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card {i // ¬ P i}) ↦ ℝ) e₂
  filter_upwards [hc₂.quasiMeasurePreserving.ae hae_y2] with y₀ hy₀
  have hslice_eq : (fun x : Fin (Fintype.card {i // P i}) → ℝ ↦
      w ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) P).symm (x ∘ e₁, y₀))) =
      fun x ↦ W_prod (x, c₂ y₀) := by
    ext x
    dsimp [W_prod]
    congr 1
    ext i
    by_cases hi : P i
    · rw [blockSplitEquiv_symm_apply_of_pos P x (c₂ y₀) hi]
      simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hi]
      rfl
    · rw [blockSplitEquiv_symm_apply_of_neg P x (c₂ y₀) hi]
      simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hi, c₂,
        MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']
      simp [e₂]
  dsimp only
  rw [hslice_eq]
  exact hy₀

/-- **One-dimensional coordinate slice inheritance.** For any coordinate `i : Fin d`,
Lebesgue-almost every `x : Fin d → ℝ` yields a one-dimensional dyadic $A_p(\mathcal{D}_i)$ slice
`t ↦ w (Function.update x i t)` with characteristic at most
`dyadicStrongMuckenhouptConst 𝒟 p w`. -/
theorem IsDyadicStrongMuckenhouptWeight.ae_slice_one {d : ℕ}
    {𝒟 : Fin d → DyadicGrid} {p : ℝ} {w : (Fin d → ℝ) → ℝ≥0∞}
    (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w) (hp : 1 < p) (i : Fin d) :
    ∀ᵐ x : Fin d → ℝ ∂volume,
      dyadicMuckenhouptConst1D (𝒟 i) p (fun t ↦ w (Function.update x i t)) ≤
        dyadicStrongMuckenhouptConst 𝒟 p w ∧
      IsDyadicMuckenhouptWeight1D (𝒟 i) p (fun t ↦ w (Function.update x i t)) := by
  let P : Fin d → Prop := fun k ↦ k = i
  let : Fintype {k // P k} := Subtype.fintype P
  have hcard : Fintype.card {k // P k} = 1 := by
    have : Unique {k // P k} := ⟨⟨⟨i, rfl⟩⟩, fun a ↦ Subtype.ext a.property⟩
    exact Fintype.card_unique
  let e₁ := Fintype.equivFin {k // P k}
  let 𝒟₁ : Fin (Fintype.card {k // P k}) → DyadicGrid := fun a ↦ 𝒟 (e₁.symm a).val
  let σ : Fin 1 ≃ Fin (Fintype.card {k // P k}) :=
    (Fintype.equivFinOfCardEq hcard).symm.trans e₁
  let w_x : (Fin d → ℝ) → (Fin (Fintype.card {k // P k}) → ℝ) → ℝ≥0∞ := fun x z ↦
    w ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) P).symm
      (z ∘ e₁, fun k : {k // ¬ P k} ↦ x k.val))
  have hproj : QuasiMeasurePreserving
      (fun x : Fin d → ℝ ↦ (fun k : {k // ¬ P k} ↦ x k.val)) volume volume :=
    Measure.quasiMeasurePreserving_snd.comp
      (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) P).quasiMeasurePreserving
  filter_upwards [hproj.ae (hw.ae_restrict_piSubtype hp P)] with x hx
  dsimp only at hx
  have hx' : dyadicStrongMuckenhouptConst 𝒟₁ p (w_x x) ≤ dyadicStrongMuckenhouptConst 𝒟 p w ∧
      IsDyadicStrongMuckenhouptWeight 𝒟₁ p (w_x x) := by
    dsimp only [e₁, 𝒟₁, w_x]
    exact hx
  have hgrid : (fun a : Fin 1 ↦ 𝒟₁ (σ a)) = fun _ ↦ 𝒟 i :=
    funext fun a ↦ congrArg 𝒟 (e₁.symm (σ a)).property
  have h0 : 𝒟₁ (σ 0) = 𝒟 i := congrFun hgrid 0
  have hfn : (fun t : ℝ ↦ w_x x (fun b ↦ (fun _ : Fin 1 ↦ t) (σ.symm b))) =
      fun t : ℝ ↦ w (Function.update x i t) := by
    ext t
    dsimp [w_x]
    congr 1
    ext k
    by_cases hk : k = i
    · subst hk
      simp [MeasurableEquiv.piEquivPiSubtypeProd, P]
    · simp [MeasurableEquiv.piEquivPiSubtypeProd, hk, P]
  have hconst1 : dyadicMuckenhouptConst1D (𝒟 i) p (fun t ↦ w (Function.update x i t)) =
      dyadicStrongMuckenhouptConst 𝒟₁ p (w_x x) := by
    rw [← hfn, ← h0,
      ← dyadicStrongMuckenhouptConst_fin_one_eq (fun a : Fin 1 ↦ 𝒟₁ (σ a)) p
        (fun a : Fin 1 → ℝ ↦ w_x x (fun b ↦ a (σ.symm b))),
      dyadicStrongMuckenhouptConst_piCongrLeft σ 𝒟₁ p (w_x x)]
  have hwt1 : IsDyadicMuckenhouptWeight1D (𝒟 i) p (fun t ↦ w (Function.update x i t)) := by
    have h1 := (isDyadicStrongMuckenhouptWeight_piCongrLeft σ 𝒟₁ p (w_x x)).mpr hx'.2
    rw [hgrid] at h1
    have h2 := (isDyadicStrongMuckenhouptWeight_fin_one_iff (fun _ : Fin 1 ↦ 𝒟 i) p _).mp h1
    rwa [hfn] at h2
  exact ⟨hconst1.trans_le hx'.1, hwt1⟩

/-- **Two-dimensional coordinate-pair slice inheritance.** For any distinct coordinates
`i ≠ j` in `Fin d`, Lebesgue-almost every `x : Fin d → ℝ` yields a two-variable dyadic strong
$A_p(\mathcal{D}_i \times \mathcal{D}_j)$ slice
`z ↦ w (Function.update (Function.update x i (z 0)) j (z 1))` with characteristic at most
`dyadicStrongMuckenhouptConst 𝒟 p w`. -/
theorem IsDyadicStrongMuckenhouptWeight.ae_slice_two {d : ℕ}
    {𝒟 : Fin d → DyadicGrid} {p : ℝ} {w : (Fin d → ℝ) → ℝ≥0∞}
    (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w) (hp : 1 < p)
    {i j : Fin d} (hij : i ≠ j) :
    ∀ᵐ x : Fin d → ℝ ∂volume,
      let w_x : (Fin 2 → ℝ) → ℝ≥0∞ :=
        fun z ↦ w (Function.update (Function.update x i (z 0)) j (z 1))
      dyadicStrongMuckenhouptConst ![𝒟 i, 𝒟 j] p w_x ≤ dyadicStrongMuckenhouptConst 𝒟 p w ∧
        IsDyadicStrongMuckenhouptWeight ![𝒟 i, 𝒟 j] p w_x := by
  let P : Fin d → Prop := fun k ↦ k = i ∨ k = j
  let e_two : {k // P k} ≃ Fin 2 :=
    { toFun := fun a ↦ if a.val = i then 0 else 1
      invFun := fun b ↦ if b = 0 then ⟨i, Or.inl rfl⟩ else ⟨j, Or.inr rfl⟩
      left_inv := by
        rintro ⟨k, rfl | rfl⟩
        · simp
        · simp [hij.symm]
      right_inv := by
        intro b
        fin_cases b <;> simp [hij.symm] }
  let σ : Fin 2 ≃ Fin (Fintype.card {k // P k}) :=
    e_two.symm.trans (Fintype.equivFin {k // P k})
  have hproj : QuasiMeasurePreserving
      (fun x : Fin d → ℝ ↦ (fun k : {k // ¬ P k} ↦ x k.val)) volume volume :=
    Measure.quasiMeasurePreserving_snd.comp
      (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) P).quasiMeasurePreserving
  filter_upwards [hproj.ae (hw.ae_restrict_piSubtype hp P)] with x hx
  dsimp only at hx ⊢
  set e₁ := Fintype.equivFin {k // P k}
  set 𝒟₁ : Fin (Fintype.card {k // P k}) → DyadicGrid := fun a ↦ 𝒟 (e₁.symm a).val
  set w_y : (Fin (Fintype.card {k // P k}) → ℝ) → ℝ≥0∞ := fun z ↦
    w ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) P).symm
      (z ∘ e₁, fun k : {k // ¬ P k} ↦ x k.val))
  have hgrid : (fun a : Fin 2 ↦ 𝒟₁ (σ a)) = ![𝒟 i, 𝒟 j] := by
    ext a
    fin_cases a <;> simp [𝒟₁, σ, e_two, e₁]
  have hfn : (fun z : Fin 2 → ℝ ↦ w_y (fun b ↦ z (σ.symm b))) =
      fun z : Fin 2 → ℝ ↦ w (Function.update (Function.update x i (z 0)) j (z 1)) := by
    ext z
    dsimp [w_y]
    congr 1
    ext k
    by_cases hki : k = i
    · subst hki
      simp [MeasurableEquiv.piEquivPiSubtypeProd, P, σ, e_two, e₁, hij]
    · by_cases hkj : k = j
      · subst hkj
        simp [MeasurableEquiv.piEquivPiSubtypeProd, P, σ, e_two, e₁, hij.symm]
      · have hnotP : ¬ P k := by simp [P, hki, hkj]
        simp [MeasurableEquiv.piEquivPiSubtypeProd, hnotP, hki, hkj]
  rw [← hfn, ← hgrid, dyadicStrongMuckenhouptConst_piCongrLeft σ 𝒟₁ p w_y,
    isDyadicStrongMuckenhouptWeight_piCongrLeft σ 𝒟₁ p w_y]
  exact hx

end SliceInheritance

/-! ### 2. Biparameter Dyadic Reverse Hölder and Quantitative Left-Openness -/

section BiparameterReverseHolder

private lemma preimage_finTwoArrow_symm_dyadicRect (𝒟 : Fin 2 → DyadicGrid)
    (k₀ m₀ k₁ m₁ : ℤ) :
    MeasurableEquiv.finTwoArrow.symm ⁻¹' dyadicRect 𝒟 ![k₀, k₁] ![m₀, m₁] =
      (𝒟 0).interval k₀ m₀ ×ˢ (𝒟 1).interval k₁ m₁ := by
  ext ⟨s, y⟩
  simp [dyadicRect_def, Fin.forall_fin_two]

private lemma setLAverage_dyadicRect2_eq_iterated (𝒟 : Fin 2 → DyadicGrid)
    {g : (Fin 2 → ℝ) → ℝ≥0∞} (hg : AEMeasurable g volume) (k₀ m₀ k₁ m₁ : ℤ) :
    ⨍⁻ x in dyadicRect 𝒟 ![k₀, k₁] ![m₀, m₁], g x ∂volume =
      ⨍⁻ y in (𝒟 1).interval k₁ m₁,
        (⨍⁻ s in (𝒟 0).interval k₀ m₀, g ![s, y] ∂volume) ∂volume := by
  set I₀ := (𝒟 0).interval k₀ m₀
  set I₁ := (𝒟 1).interval k₁ m₁
  set R := dyadicRect 𝒟 ![k₀, k₁] ![m₀, m₁]
  have hφ := (volume_preserving_finTwoArrow ℝ).symm
  have hpre : MeasurableEquiv.finTwoArrow.symm ⁻¹' R = I₀ ×ˢ I₁ :=
    preimage_finTwoArrow_symm_dyadicRect 𝒟 k₀ m₀ k₁ m₁
  have hvol : volume R = volume I₀ * volume I₁ := by
    rw [← hφ.measure_preimage (measurableSet_dyadicRect _ _ _).nullMeasurableSet,
      hpre, Measure.volume_eq_prod, Measure.prod_prod]
  have hg' : AEMeasurable (fun p : ℝ × ℝ ↦ g ![p.1, p.2]) (volume.prod volume) :=
    hg.comp_quasiMeasurePreserving hφ.quasiMeasurePreserving
  have hint : ∫⁻ x in R, g x ∂volume =
      ∫⁻ y in I₁, (∫⁻ s in I₀, g ![s, y] ∂volume) ∂volume := by
    rw [← hφ.setLIntegral_comp_preimage_emb
      MeasurableEquiv.finTwoArrow.symm.measurableEmbedding g R, hpre, Measure.volume_eq_prod]
    change ∫⁻ a in I₀ ×ˢ I₁, g ![a.1, a.2] ∂(volume.prod volume) = _
    rw [setLIntegral_prod_symm _ hg'.restrict]
  have hI₀0 : volume I₀ ≠ 0 := ((𝒟 0).volume_interval_pos k₀ m₀).ne'
  have hI₀top : volume I₀ ≠ ∞ := (𝒟 0).volume_interval_ne_top k₀ m₀
  simp_rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
  rw [hint, hvol, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hI₀0),
    ENNReal.mul_inv (.inl hI₀0) (.inl hI₀top), mul_comm (volume I₀)⁻¹, mul_assoc]

private lemma ae_slice_fst_two {𝒟 : Fin 2 → DyadicGrid} {p : ℝ} {w : (Fin 2 → ℝ) → ℝ≥0∞}
    (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w) (hp : 1 < p) :
    ∀ᵐ y : ℝ ∂volume,
      dyadicMuckenhouptConst1D (𝒟 0) p (fun s ↦ w ![s, y]) ≤
        dyadicStrongMuckenhouptConst 𝒟 p w ∧
      IsDyadicMuckenhouptWeight1D (𝒟 0) p (fun s ↦ w ![s, y]) := by
  have hφ := (volume_preserving_finTwoArrow ℝ).symm
  have hprod_ae : ∀ᵐ q : ℝ × ℝ ∂(volume.prod volume),
      dyadicMuckenhouptConst1D (𝒟 0) p (fun s ↦ w ![s, q.2]) ≤
        dyadicStrongMuckenhouptConst 𝒟 p w ∧
      IsDyadicMuckenhouptWeight1D (𝒟 0) p (fun s ↦ w ![s, q.2]) := by
    filter_upwards [hφ.quasiMeasurePreserving.ae (hw.ae_slice_one hp (0 : Fin 2))] with q hq
    have hupd : (fun s : ℝ ↦ w (Function.update (MeasurableEquiv.finTwoArrow.symm q) 0 s)) =
        fun s : ℝ ↦ w ![s, q.2] := by
      ext s
      congr 1
      ext i
      fin_cases i <;> rfl
    rwa [hupd] at hq
  have hswap_ae : ∀ᵐ q : ℝ × ℝ ∂(volume.prod volume),
      dyadicMuckenhouptConst1D (𝒟 0) p (fun s ↦ w ![s, q.1]) ≤
        dyadicStrongMuckenhouptConst 𝒟 p w ∧
      IsDyadicMuckenhouptWeight1D (𝒟 0) p (fun s ↦ w ![s, q.1]) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hswap_ae] with y hy
  exact hy.exists.choose_spec

private lemma one_le_mul_rpow_setLAverage_srh {p : ℝ} (hp : 1 < p) {w : ℝ → ℝ≥0∞}
    (hw_meas : AEMeasurable w volume) (hw_pos : ∀ᵐ y ∂volume, 0 < w y ∧ w y < ∞)
    {S : Set ℝ} (hS0 : 0 < volume S) (hStop : volume S ≠ ∞) :
    1 ≤ (⨍⁻ y in S, w y ∂volume) * (⨍⁻ y in S, w y ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  let f : ℝ → ℝ≥0∞ := fun y ↦ w y ^ (1 / p)
  let g : ℝ → ℝ≥0∞ := fun y ↦ w y ^ (-(1 / p))
  have h1_ae : (fun _ : ℝ ↦ (1 : ℝ≥0∞)) =ᵐ[volume.restrict S] f * g := by
    filter_upwards [ae_restrict_of_ae hw_pos] with y ⟨hy0, hytop⟩
    dsimp [f, g]
    rw [← ENNReal.rpow_add _ _ hy0.ne' hytop.ne, add_neg_cancel, ENNReal.rpow_zero]
  have hμS : volume S ≤ (∫⁻ y in S, w y ∂volume) ^ (1 / p) *
      (∫⁻ y in S, w y ^ (-(1 / (p - 1))) ∂volume) ^ ((p - 1) / p) := by
    calc volume S = ∫⁻ y in S, (f * g) y ∂volume :=
          (setLIntegral_one S).symm.trans (lintegral_congr_ae h1_ae)
      _ ≤ (∫⁻ y in S, f y ^ p ∂volume) ^ (1 / p) *
            (∫⁻ y in S, g y ^ (p / (p - 1)) ∂volume) ^ (1 / (p / (p - 1))) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) hpq
          (hw_meas.restrict.pow_const _) (hw_meas.restrict.pow_const _)
      _ = _ := by
        simp_rw [show ∀ y, f y ^ p = w y from fun y ↦ by
            dsimp [f]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one],
          show ∀ y, g y ^ (p / (p - 1)) = w y ^ (-(1 / (p - 1))) from fun y ↦ by
            dsimp [g]; rw [← ENNReal.rpow_mul]; congr 1; field_simp [hp_pos.ne', hp1.ne'],
          one_div_div]
  have hμSp : volume S ^ p ≤ (∫⁻ y in S, w y ∂volume) *
      (∫⁻ y in S, w y ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1) :=
    (ENNReal.rpow_le_rpow hμS hp_pos.le).trans_eq <| by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp_pos.ne', div_mul_cancel₀ _ hp_pos.ne', ENNReal.rpow_one]
  rw [setLAverage_eq, setLAverage_eq, ENNReal.div_rpow_of_nonneg _ _ hp1.le]
  calc (1 : ℝ≥0∞)
    _ = volume S ^ p / volume S ^ p := (ENNReal.div_self (ENNReal.rpow_pos hS0 hStop).ne'
          (ENNReal.rpow_ne_top_of_nonneg hp_pos.le hStop)).symm
    _ ≤ ((∫⁻ y in S, w y ∂volume) *
          (∫⁻ y in S, w y ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1)) / volume S ^ p :=
      ENNReal.div_le_div_right hμSp _
    _ = _ := by
      have hmul : volume S * volume S ^ (p - 1) = volume S ^ p := by
        have h := (ENNReal.rpow_add (x := volume S) 1 (p - 1) hS0.ne' hStop).symm
        rwa [ENNReal.rpow_one, add_sub_cancel] at h
      rw [← hmul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (.inl hS0.ne') (.inl hStop),
        ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      ring

/-- **Marginal dyadic $A_p$ characteristic bound on `Fin 2 → ℝ`.** For a dyadic strong
$A_p(\mathcal{R}_2)$ weight `w` (`1 < p`) with characteristic at most `K`, the horizontal dyadic
interval average `y ↦ ⨍⁻ s in (𝒟 0).interval k₀ m₀, w ![s, y] ∂volume` has one-dimensional
dyadic $A_p(\mathcal{D}_1)$ characteristic at most `K`. -/
theorem IsDyadicStrongMuckenhouptWeight.dyadicMuckenhouptConst1D_setLAverage_fst_le
    {𝒟 : Fin 2 → DyadicGrid} {p : ℝ} {w : (Fin 2 → ℝ) → ℝ≥0∞}
    (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w) (hp : 1 < p)
    {K : ℝ≥0} (hK : dyadicStrongMuckenhouptConst 𝒟 p w ≤ K) (k₀ m₀ : ℤ) :
    dyadicMuckenhouptConst1D (𝒟 1) p
      (fun y ↦ ⨍⁻ s in (𝒟 0).interval k₀ m₀, w ![s, y] ∂volume) ≤ K := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let I₀ : Set ℝ := (𝒟 0).interval k₀ m₀
  let W : ℝ → ℝ≥0∞ := fun y ↦ ⨍⁻ s in I₀, w ![s, y] ∂volume
  have hae_W : ∀ᵐ y : ℝ ∂volume,
      W y ^ (-(1 / (p - 1))) ≤ ⨍⁻ s in I₀, w ![s, y] ^ (-(1 / (p - 1))) ∂volume := by
    filter_upwards [ae_slice_fst_two hw hp] with y ⟨_, hy⟩
    have hWy_pos : 0 < W y := by
      dsimp [W]
      rw [setLAverage_eq, ← withDensity_apply _ ((𝒟 0).measurableSet_interval k₀ m₀)]
      exact ENNReal.div_pos (hy.withDensity_interval_pos k₀ m₀).ne'
        ((𝒟 0).volume_interval_ne_top k₀ m₀)
    have hWy_top : W y ≠ ∞ := by
      dsimp [W]
      rw [setLAverage_eq, ← withDensity_apply _ ((𝒟 0).measurableSet_interval k₀ m₀)]
      exact ENNReal.div_ne_top (hy.withDensity_interval_lt_top hp k₀ m₀).ne
        ((𝒟 0).volume_interval_pos k₀ m₀).ne'
    have h1 : 1 ≤ W y * (⨍⁻ s in I₀, w ![s, y] ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1) :=
      one_le_mul_rpow_setLAverage_srh hp hy.1 hy.2.1 ((𝒟 0).volume_interval_pos k₀ m₀)
        ((𝒟 0).volume_interval_ne_top k₀ m₀)
    have h2 : 1 ≤ W y ^ (1 / (p - 1)) *
        ⨍⁻ s in I₀, w ![s, y] ^ (-(1 / (p - 1))) ∂volume := by
      refine (ENNReal.one_rpow (1 / (p - 1))).symm.trans_le
        ((ENNReal.rpow_le_rpow h1 (by positivity)).trans_eq ?_)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp1.ne', ENNReal.rpow_one]
    calc W y ^ (-(1 / (p - 1)))
      _ = W y ^ (-(1 / (p - 1))) * 1 := (mul_one _).symm
      _ ≤ W y ^ (-(1 / (p - 1))) *
            (W y ^ (1 / (p - 1)) * ⨍⁻ s in I₀, w ![s, y] ^ (-(1 / (p - 1))) ∂volume) :=
          mul_le_mul_right h2 _
      _ = (W y ^ (-(1 / (p - 1))) * W y ^ (1 / (p - 1))) *
            ⨍⁻ s in I₀, w ![s, y] ^ (-(1 / (p - 1))) ∂volume := by ring
      _ = ⨍⁻ s in I₀, w ![s, y] ^ (-(1 / (p - 1))) ∂volume := by
          rw [← ENNReal.rpow_add _ _ hWy_pos.ne' hWy_top, neg_add_cancel, ENNReal.rpow_zero,
            one_mul]
  refine dyadicMuckenhouptConst1D_le_iff.mpr fun k₁ m₁ ↦ ?_
  have havg1 : ⨍⁻ y in (𝒟 1).interval k₁ m₁, W y ∂volume =
      ⨍⁻ x in dyadicRect 𝒟 ![k₀, k₁] ![m₀, m₁], w x ∂volume :=
    (setLAverage_dyadicRect2_eq_iterated 𝒟 hw.1 k₀ m₀ k₁ m₁).symm
  have havg2 : ⨍⁻ y in (𝒟 1).interval k₁ m₁, W y ^ (-(1 / (p - 1))) ∂volume ≤
      ⨍⁻ x in dyadicRect 𝒟 ![k₀, k₁] ![m₀, m₁], w x ^ (-(1 / (p - 1))) ∂volume :=
    (laverage_mono_ae (ae_restrict_of_ae hae_W)).trans_eq
      (setLAverage_dyadicRect2_eq_iterated 𝒟 (hw.1.pow_const _) k₀ m₀ k₁ m₁).symm
  rw [havg1]
  exact (mul_le_mul_right (ENNReal.rpow_le_rpow havg2 hp1.le) _).trans
    ((mul_rpow_setLAverage_dyadicRect_le 𝒟 p w ![k₀, k₁] ![m₀, m₁]).trans hK)

/-- **Marginal dyadic $A_p$ weight inheritance on `Fin 2 → ℝ`.** For a dyadic strong
$A_p(\mathcal{R}_2)$ weight `w` (`1 < p`), the horizontal dyadic interval average
`y ↦ ⨍⁻ s in (𝒟 0).interval k₀ m₀, w ![s, y] ∂volume` belongs to
`IsDyadicMuckenhouptWeight1D (𝒟 1) p`. -/
theorem IsDyadicStrongMuckenhouptWeight.isDyadicMuckenhouptWeight1D_setLAverage_fst
    {𝒟 : Fin 2 → DyadicGrid} {p : ℝ} {w : (Fin 2 → ℝ) → ℝ≥0∞}
    (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w) (hp : 1 < p) (k₀ m₀ : ℤ) :
    IsDyadicMuckenhouptWeight1D (𝒟 1) p
      (fun y ↦ ⨍⁻ s in (𝒟 0).interval k₀ m₀, w ![s, y] ∂volume) := by
  let I₀ : Set ℝ := (𝒟 0).interval k₀ m₀
  let W : ℝ → ℝ≥0∞ := fun y ↦ ⨍⁻ s in I₀, w ![s, y] ∂volume
  have hφ := (volume_preserving_finTwoArrow ℝ).symm
  have hW_meas : AEMeasurable W volume := by
    simp_rw [W, setLAverage_eq, ENNReal.div_eq_inv_mul]
    have hw' : AEMeasurable (fun q : ℝ × ℝ ↦ w ![q.1, q.2]) (volume.prod volume) :=
      hw.1.comp_quasiMeasurePreserving hφ.quasiMeasurePreserving
    exact AEMeasurable.const_mul
      ((hw'.mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)).lintegral_prod_left') _
  have hW_pos : ∀ᵐ y : ℝ ∂volume, 0 < W y ∧ W y < ∞ := by
    filter_upwards [ae_slice_fst_two hw hp] with y ⟨_, hy⟩
    dsimp [W]
    rw [setLAverage_eq, ← withDensity_apply _ ((𝒟 0).measurableSet_interval k₀ m₀)]
    exact ⟨ENNReal.div_pos (hy.withDensity_interval_pos k₀ m₀).ne'
        ((𝒟 0).volume_interval_ne_top k₀ m₀),
      ENNReal.div_lt_top (hy.withDensity_interval_lt_top hp k₀ m₀).ne
        ((𝒟 0).volume_interval_pos k₀ m₀).ne'⟩
  obtain ⟨K, hK⟩ := WithTop.ne_top_iff_exists.mp hw.2.2.ne
  exact ⟨hW_meas, hW_pos,
    (hw.dyadicMuckenhouptConst1D_setLAverage_fst_le hp hK.symm.le k₀ m₀).trans_lt
      ENNReal.coe_lt_top⟩

/-- **Biparameter dyadic Reverse Hölder inequality on `Fin 2 → ℝ`.** For `1 < p`,
`w ∈ IsDyadicStrongMuckenhouptWeight 𝒟 p` with `dyadicStrongMuckenhouptConst 𝒟 p w ≤ K`
(`K : ℝ≥0`), and `0 < δ ≤ reverseHolderExponent p K`,
`⨍⁻ x in dyadicRect 𝒟 k m, w x ^ (1 + δ) ∂volume ≤
4 * (⨍⁻ x in dyadicRect 𝒟 k m, w x ∂volume) ^ (1 + δ)`. -/
theorem IsDyadicStrongMuckenhouptWeight.rpow_setLAverage_dyadicRect2_le_four_mul
    {𝒟 : Fin 2 → DyadicGrid} {p : ℝ} {w : (Fin 2 → ℝ) → ℝ≥0∞}
    (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w) (hp : 1 < p)
    {K : ℝ≥0} (hK : dyadicStrongMuckenhouptConst 𝒟 p w ≤ K) (k m : Fin 2 → ℤ)
    {δ : ℝ} (hδ : δ ∈ Ioc 0 (reverseHolderExponent p K)) :
    ⨍⁻ x in dyadicRect 𝒟 k m, w x ^ (1 + δ) ∂volume ≤
      4 * (⨍⁻ x in dyadicRect 𝒟 k m, w x ∂volume) ^ (1 + δ) := by
  have h1δ : 0 < 1 + δ := by linarith [hδ.1]
  have hk_eq : k = ![k 0, k 1] := by ext i; fin_cases i <;> rfl
  have hm_eq : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
  rw [hk_eq, hm_eq]
  let I₀ : Set ℝ := (𝒟 0).interval (k 0) (m 0)
  let I₁ : Set ℝ := (𝒟 1).interval (k 1) (m 1)
  let W : ℝ → ℝ≥0∞ := fun y ↦ ⨍⁻ s in I₀, w ![s, y] ∂volume
  have hae_fst : ∀ᵐ y : ℝ ∂volume,
      ⨍⁻ s in I₀, w ![s, y] ^ (1 + δ) ∂volume ≤ 2 * W y ^ (1 + δ) := by
    filter_upwards [ae_slice_fst_two hw hp] with y ⟨hy_const, hy_wt⟩
    exact hy_wt.rpow_setLAverage_interval_le_two_mul hp (hy_const.trans hK) (k 0) (m 0) hδ
  have hW_wt : IsDyadicMuckenhouptWeight1D (𝒟 1) p W :=
    hw.isDyadicMuckenhouptWeight1D_setLAverage_fst hp (k 0) (m 0)
  have hW_K : dyadicMuckenhouptConst1D (𝒟 1) p W ≤ K :=
    hw.dyadicMuckenhouptConst1D_setLAverage_fst_le hp hK (k 0) (m 0)
  have hRH_snd : ⨍⁻ y in I₁, W y ^ (1 + δ) ∂volume ≤
      2 * (⨍⁻ y in I₁, W y ∂volume) ^ (1 + δ) :=
    hW_wt.rpow_setLAverage_interval_le_two_mul hp hW_K (k 1) (m 1) hδ
  rw [setLAverage_dyadicRect2_eq_iterated 𝒟 (hw.1.pow_const _) (k 0) (m 0) (k 1) (m 1),
    setLAverage_dyadicRect2_eq_iterated 𝒟 hw.1 (k 0) (m 0) (k 1) (m 1)]
  calc ⨍⁻ y in I₁, (⨍⁻ s in I₀, w ![s, y] ^ (1 + δ) ∂volume) ∂volume
    _ ≤ ⨍⁻ y in I₁, 2 * W y ^ (1 + δ) ∂volume :=
        laverage_mono_ae (ae_restrict_of_ae hae_fst)
    _ = 2 * ⨍⁻ y in I₁, W y ^ (1 + δ) ∂volume := by
        simp_rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
        rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
        ring
    _ ≤ 2 * (2 * (⨍⁻ y in I₁, W y ∂volume) ^ (1 + δ)) := mul_le_mul_right hRH_snd _
    _ = 4 * (⨍⁻ y in I₁, W y ∂volume) ^ (1 + δ) := by ring

/-- Explicit lower-bound constant `(p - 1) / (4 * Real.log 4 * 2 ^ (p / (p - 1) + 1))`
depending only on `p` for quantitative two-dimensional dyadic $A_p$ left-openness. -/
@[expose] noncomputable def leftOpenLowerConst (p : ℝ) : ℝ :=
  (p - 1) / (4 * Real.log 4 * (2 : ℝ) ^ (p / (p - 1) + 1))

theorem leftOpenLowerConst_def (p : ℝ) :
    leftOpenLowerConst p = (p - 1) / (4 * Real.log 4 * (2 : ℝ) ^ (p / (p - 1) + 1)) := rfl

/-- Explicit upper-bound constant `(p - 1) / (Real.log 4 * 2 ^ (p / (p - 1) + 1))`
depending only on `p` for quantitative two-dimensional dyadic $A_p$ left-openness. -/
@[expose] noncomputable def leftOpenUpperConst (p : ℝ) : ℝ :=
  (p - 1) / (Real.log 4 * (2 : ℝ) ^ (p / (p - 1) + 1))

theorem leftOpenUpperConst_def (p : ℝ) :
    leftOpenUpperConst p = (p - 1) / (Real.log 4 * (2 : ℝ) ^ (p / (p - 1) + 1)) := rfl

/-- Strict positivity of `leftOpenLowerConst p` whenever `1 < p`. -/
theorem leftOpenLowerConst_pos {p : ℝ} (hp : 1 < p) : 0 < leftOpenLowerConst p := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  rw [leftOpenLowerConst_def]
  positivity

/-- Strict positivity of `leftOpenUpperConst p` whenever `1 < p`. -/
theorem leftOpenUpperConst_pos {p : ℝ} (hp : 1 < p) : 0 < leftOpenUpperConst p := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  rw [leftOpenUpperConst_def]
  positivity

/-- **Quantitative left-openness of dyadic strong $A_p(\mathcal{R}_2)$ weights.**
For `1 < p` and `w ∈ IsDyadicStrongMuckenhouptWeight 𝒟 p` with
`dyadicStrongMuckenhouptConst 𝒟 p w ≤ K` (`K : ℝ≥0`), setting `q = p / (p - 1)`,
`Kq = Real.toNNReal ((K : ℝ) ^ (q - 1))`, `δ = reverseHolderExponent q Kq`, and
`r = 1 + (p - 1) / (1 + δ)`:
1. `1 < r < p`, `(p - 1) / 2 ≤ r - 1`, and `0 < p - r ≤ (p - 1) / 2`;
2. `w ∈ IsDyadicStrongMuckenhouptWeight 𝒟 r w` with
   `dyadicStrongMuckenhouptConst 𝒟 r w ≤ ENNReal.ofReal (4 ^ ((p - 1) / (1 + δ)) * K)`;
3. `leftOpenLowerConst p * K ^ (-(1 / (p - 1))) ≤ p - r ≤
   leftOpenUpperConst p * K ^ (-(1 / (p - 1)))`. -/
theorem IsDyadicStrongMuckenhouptWeight.exists_left_open_two {𝒟 : Fin 2 → DyadicGrid} {p : ℝ}
    {w : (Fin 2 → ℝ) → ℝ≥0∞} (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w) (hp : 1 < p)
    {K : ℝ≥0} (hK : dyadicStrongMuckenhouptConst 𝒟 p w ≤ K) :
    let q : ℝ := p / (p - 1)
    let Kq : ℝ≥0 := Real.toNNReal ((K : ℝ) ^ (q - 1))
    let δ : ℝ := reverseHolderExponent q Kq
    let r : ℝ := 1 + (p - 1) / (1 + δ)
    (1 < r ∧ r < p ∧ (p - 1) / 2 ≤ r - 1 ∧ 0 < p - r ∧ p - r ≤ (p - 1) / 2) ∧
      (IsDyadicStrongMuckenhouptWeight 𝒟 r w ∧
        dyadicStrongMuckenhouptConst 𝒟 r w ≤ ENNReal.ofReal (4 ^ ((p - 1) / (1 + δ)) * (K : ℝ))) ∧
      (0 < leftOpenLowerConst p ∧ 0 < leftOpenUpperConst p ∧
        leftOpenLowerConst p * (K : ℝ) ^ (-(1 / (p - 1))) ≤ p - r ∧
        p - r ≤ leftOpenUpperConst p * (K : ℝ) ^ (-(1 / (p - 1)))) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hK1 : 1 ≤ K :=
    ENNReal.coe_le_coe.mp ((one_le_dyadicStrongMuckenhouptConst hp hw.1 hw.2.1).trans hK)
  have hK1_real : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hK_real : 0 < (K : ℝ) := zero_lt_one.trans_le hK1_real
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hq : 1 < q := hpq.symm.lt
  have hq1 : 0 < q - 1 := hpq.symm.sub_one_pos
  have hq1_eq : q - 1 = 1 / (p - 1) := by
    dsimp [q]; field_simp [hp1.ne']; ring
  let Kq : ℝ≥0 := Real.toNNReal ((K : ℝ) ^ (q - 1))
  have hKq_coe : (Kq : ℝ) = (K : ℝ) ^ (q - 1) :=
    Real.coe_toNNReal _ (Real.rpow_nonneg hK_real.le _)
  have hKq1 : (1 : ℝ) ≤ (Kq : ℝ) :=
    hKq_coe ▸ Real.one_le_rpow hK1_real hq1.le
  have hKq_pos : 0 < Kq := NNReal.coe_pos.mp (zero_lt_one.trans_le hKq1)
  let δ : ℝ := reverseHolderExponent q Kq
  have hδ_pos : 0 < δ := reverseHolderExponent_pos q hKq_pos
  let u : ℝ := (2 ^ q * (Kq : ℝ))⁻¹ / 2
  have hu_pos : 0 < u :=
    div_pos (inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos two_pos q) (zero_lt_one.trans_le hKq1)))
      two_pos
  have hu_le_half : u ≤ 1 / 2 := by
    have h2q : (1 : ℝ) ≤ 2 ^ q := Real.one_le_rpow (by norm_num) (zero_le_one.trans hq.le)
    have hprod : (1 : ℝ) ≤ 2 ^ q * (Kq : ℝ) := by nlinarith
    have hinv : (2 ^ q * (Kq : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hprod
    dsimp [u]; linarith
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hδ_lt_one : δ < 1 := by
    rw [show δ = Real.log (1 + u) / Real.log 4 from rfl, div_lt_one hlog4]
    exact Real.log_lt_log (by linarith) (by linarith)
  let r : ℝ := 1 + (p - 1) / (1 + δ)
  have hr1_eq : r - 1 = (p - 1) / (1 + δ) := add_sub_cancel_left 1 _
  have hr1 : 0 < r - 1 := by rw [hr1_eq]; positivity
  have hr : 1 < r := by linarith
  have hrp : r < p := by
    have : (p - 1) / (1 + δ) < p - 1 := div_lt_self hp1 (by linarith)
    dsimp [r]; linarith
  have hr1_ge_half : (p - 1) / 2 ≤ r - 1 := by
    rw [hr1_eq]
    exact div_le_div_of_nonneg_left hp1.le (by linarith) (by linarith)
  have hpr_eq : p - r = (p - 1) * δ / (1 + δ) := by
    dsimp [r]; field_simp [show 1 + δ ≠ 0 by linarith]; ring
  have hpr_pos : 0 < p - r := sub_pos.mpr hrp
  have hpr_le_half : p - r ≤ (p - 1) / 2 := by
    rw [hpr_eq, div_le_div_iff₀ (by linarith) two_pos]
    nlinarith
  let σ : (Fin 2 → ℝ) → ℝ≥0∞ := fun x ↦ w x ^ (-(1 / (p - 1)))
  have hσ : IsDyadicStrongMuckenhouptWeight 𝒟 q σ :=
    (isDyadicStrongMuckenhouptWeight_dual_iff 𝒟 hpq hw.1 hw.2.1).mpr hw
  have hσ_K : dyadicStrongMuckenhouptConst 𝒟 q σ ≤ Kq := by
    rw [dyadicStrongMuckenhouptConst_dual_eq 𝒟 hpq hw.2.1]
    refine (ENNReal.rpow_le_rpow hK hq1.le).trans_eq ?_
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos hK_real, ← hKq_coe,
      ENNReal.ofReal_coe_nnreal]
  have hr_const : dyadicStrongMuckenhouptConst 𝒟 r w ≤
      ENNReal.ofReal (4 ^ ((p - 1) / (1 + δ)) * (K : ℝ)) := by
    refine dyadicStrongMuckenhouptConst_le_iff.mpr fun k m ↦ ?_
    have hexp_eq : -(1 / (r - 1)) = -(1 / (p - 1)) * (1 + δ) := by
      rw [hr1_eq]; field_simp [hp1.ne', show 1 + δ ≠ 0 by linarith]
    have hσ_pow : (fun x ↦ w x ^ (-(1 / (r - 1)))) = fun x ↦ σ x ^ (1 + δ) := by
      ext x; dsimp [σ]; rw [← ENNReal.rpow_mul, hexp_eq]
    have hRH := hσ.rpow_setLAverage_dyadicRect2_le_four_mul hq hσ_K k m ⟨hδ_pos, le_rfl⟩
    rw [hσ_pow]
    have hpow_le : (⨍⁻ x in dyadicRect 𝒟 k m, σ x ^ (1 + δ) ∂volume) ^ (r - 1) ≤
        ENNReal.ofReal (4 ^ ((p - 1) / (1 + δ))) *
          (⨍⁻ x in dyadicRect 𝒟 k m, σ x ∂volume) ^ (p - 1) :=
      (ENNReal.rpow_le_rpow hRH hr1.le).trans_eq <| by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr1.le, ← ENNReal.rpow_mul,
          show (1 + δ) * (r - 1) = p - 1 by rw [hr1_eq]; field_simp,
          hr1_eq, ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 4)]
        norm_num
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), ENNReal.ofReal_coe_nnreal]
    dsimp only [σ]
    refine (mul_le_mul_right hpow_le _).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_right ((mul_rpow_setLAverage_dyadicRect_le 𝒟 p w k m).trans hK) _
  have hlog_upper : Real.log (1 + u) ≤ u := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)]
  have hlog_lower : u / 2 ≤ Real.log (1 + u) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + u))
    rw [Real.log_inv] at h1
    have h2 : u / (1 + u) ≤ Real.log (1 + u) := by
      have : u / (1 + u) = 1 - (1 + u)⁻¹ := by
        field_simp [show 1 + u ≠ 0 by linarith]; ring
      linarith
    have h3 : u / 2 ≤ u / (1 + u) := by
      rw [div_le_div_iff₀ two_pos (by linarith)]
      nlinarith
    exact h3.trans h2
  have hu_eq : u = ((2 : ℝ) ^ (p / (p - 1) + 1))⁻¹ * (K : ℝ) ^ (-(1 / (p - 1))) := by
    have h2_add : (2 : ℝ) ^ (p / (p - 1) + 1) = (2 : ℝ) ^ q * 2 := by
      dsimp [q]; rw [Real.rpow_add two_pos, Real.rpow_one]
    dsimp [u]
    rw [h2_add, hKq_coe, hq1_eq, div_eq_mul_inv, mul_inv, mul_inv,
      Real.rpow_neg hK_real.le]
    ring
  have hlower_bound : leftOpenLowerConst p * (K : ℝ) ^ (-(1 / (p - 1))) ≤ p - r := by
    rw [hpr_eq, leftOpenLowerConst_def]
    have h1 : (p - 1) * (u / (2 * Real.log 4)) / 2 ≤ (p - 1) * δ / (1 + δ) := by
      have hδ_ge : u / (2 * Real.log 4) ≤ δ :=
        (div_div u 2 (Real.log 4)).symm.trans_le (div_le_div_of_nonneg_right hlog_lower hlog4.le)
      rw [div_le_div_iff₀ two_pos (by linarith)]
      nlinarith [mul_nonneg hp1.le (div_nonneg hu_pos.le (mul_nonneg two_pos.le hlog4.le))]
    refine le_trans ?_ h1
    rw [hu_eq]
    have h2pos : (2 : ℝ) ^ (p / (p - 1) + 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    field_simp [hlog4.ne', h2pos]
    norm_num
  have hupper_bound : p - r ≤ leftOpenUpperConst p * (K : ℝ) ^ (-(1 / (p - 1))) := by
    rw [hpr_eq, leftOpenUpperConst_def]
    have h1 : (p - 1) * δ / (1 + δ) ≤ (p - 1) * (u / Real.log 4) / 1 := by
      have hδ_le : δ ≤ u / Real.log 4 :=
        div_le_div_of_nonneg_right hlog_upper hlog4.le
      rw [div_le_div_iff₀ (by linarith) zero_lt_one]
      nlinarith [mul_nonneg hp1.le (div_nonneg hu_pos.le hlog4.le)]
    refine h1.trans ?_
    rw [hu_eq]
    have h2pos : (2 : ℝ) ^ (p / (p - 1) + 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    field_simp [hlog4.ne', h2pos]
    norm_num
  exact ⟨⟨hr, hrp, hr1_ge_half, hpr_pos, hpr_le_half⟩,
    ⟨⟨hw.1, hw.2.1, hr_const.trans_lt ENNReal.ofReal_lt_top⟩, hr_const⟩,
    ⟨leftOpenLowerConst_pos hp, leftOpenUpperConst_pos hp, hlower_bound, hupper_bound⟩⟩

end BiparameterReverseHolder

end MeasureTheory
