module

public import PaperLib.MeasureTheory.Geometric.MinkowskiContent.Basic
public import PaperLib.Topology.MetricSpace.LowerBoxDimension

import PaperLib.MeasureTheory.Covering.VolumetricCovering

/-!
# Volumetric Sandwich, Minkowski–Box Dimension Equivalence, and Bi-Lipschitz Invariance

This module establishes the volumetric sandwich between Euclidean closed-thickening volume and
internal covering numbers on `EuclideanSpace ℝ (Fin n)`, derives the classical equivalence between
upper/lower Minkowski–Bouligand dimensions and upper/lower box-counting dimensions (Falconer
Proposition 2.4; Pesin Chapter I.2), and proves bi-Lipschitz invariance of Minkowski
non-degeneracy across arbitrary Euclidean ambient dimensions, together with the canonical
isometry `MeasureTheory.euclideanSpaceFinOneIsometry : ℝ ≃ᵢ EuclideanSpace ℝ (Fin 1)`.

## Main declarations

- `MeasureTheory.coveringNumber_mul_le_volume_cthickening`,
  `MeasureTheory.volume_cthickening_le_coveringNumber_mul`: two-sided volumetric sandwich between
  `Metric.coveringNumber` and `volume (Metric.cthickening ε S)` in `EuclideanSpace ℝ (Fin n)`.
- `MeasureTheory.upperMinkowskiBouligandDim_eq_upperBoxDim`,
  `MeasureTheory.lowerMinkowskiBouligandDim_eq_lowerBoxDim`: exact equalities
  `upperMinkowskiBouligandDim S = Metric.upperBoxDim S` and
  `lowerMinkowskiBouligandDim S = Metric.lowerBoxDim S`
  for all subsets `S : Set (EuclideanSpace ℝ (Fin n))`.
- `MeasureTheory.IsMinkowskiNonDegenerate.upperBoxDim_eq`,
  `MeasureTheory.IsMinkowskiNonDegenerate.lowerBoxDim_eq`: box-counting dimension evaluation on
  $d$-Minkowski non-degenerate sets.
- `BiLipschitzOnWith.isMinkowskiNonDegenerate_image_iff`: bi-Lipschitz invariance of
  `MeasureTheory.IsMinkowskiNonDegenerate` across arbitrary Euclidean ambient dimensions `m, n`.
- `MeasureTheory.euclideanSpaceFinOneIsometry`,
  `MeasureTheory.euclideanSpaceFinOneIsometry_apply`,
  `MeasureTheory.euclideanSpaceFinOneIsometry_symm_apply`,
  `MeasureTheory.volume_cthickening_euclideanSpaceFinOne_image`,
  `BiLipschitzOnWith.isMinkowskiNonDegenerate_image_real_iff`: isometric identification of `ℝ`
  with `EuclideanSpace ℝ (Fin 1)`, preservation of sausage volume, and bi-Lipschitz transfer from
  `ℝ` to `EuclideanSpace ℝ (Fin n)`.

## References

* Siniša Miličić, *Box counting dimensions of generalised fractal nests*, arXiv:1802.00870
  (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Metric Set
open scoped ENNReal InnerProductSpace MeasureTheory NNReal Topology

namespace MeasureTheory

/-! ### Two-Sided Volumetric Sandwich -/

section VolumetricSandwich

/-- **Covering lower bound for Minkowski sausage volume:** for any subset `S` of
`EuclideanSpace ℝ (Fin n)` and any `ε : ℝ≥0`,
`(coveringNumber (2 * ε) S : ℝ≥0∞) * ENNReal.ofReal (unitBallVolConst n * (ε : ℝ) ^ n) ≤
volume (Metric.cthickening (ε : ℝ) S)`. -/
theorem coveringNumber_mul_le_volume_cthickening {n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ≥0) :
    (Metric.coveringNumber (2 * ε) S : ℝ≥0∞) *
        ENNReal.ofReal (unitBallVolConst n * (ε : ℝ) ^ n) ≤
      volume (Metric.cthickening (ε : ℝ) S) := by
  have h := TauCeti.coveringNumber_mul_le_measure_cthickening (A := S) (ε := 2 * ε)
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (m := ENNReal.ofReal (unitBallVolConst n * (ε : ℝ) ^ n))
    fun x _ ↦ by
      rw [NNReal.coe_mul, NNReal.coe_ofNat, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
        volume_closedBall_eq_unitBallVolConst x ε.coe_nonneg]
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h

/-- **Covering upper bound for Minkowski sausage volume:** for any subset `S` of
`EuclideanSpace ℝ (Fin n)` and `0 < ε`,
`volume (Metric.cthickening (ε : ℝ) S) ≤
(coveringNumber ε S : ℝ≥0∞) * ENNReal.ofReal (unitBallVolConst n * (2 * (ε : ℝ)) ^ n)`. -/
theorem volume_cthickening_le_coveringNumber_mul {n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n))) {ε : ℝ≥0} (hε : 0 < ε) :
    volume (Metric.cthickening (ε : ℝ) S) ≤
      (Metric.coveringNumber ε S : ℝ≥0∞) *
        ENNReal.ofReal (unitBallVolConst n * (2 * (ε : ℝ)) ^ n) := by
  rcases eq_or_ne (Metric.coveringNumber ε S) ⊤ with htop | hfin
  · have hpos : 0 < unitBallVolConst n * (2 * (ε : ℝ)) ^ n :=
      mul_pos (unitBallVolConst_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        (pow_pos (mul_pos two_pos (NNReal.coe_pos.mpr hε)) n)
    rw [htop, ENat.toENNReal_top, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hpos).ne']
    exact le_top
  · obtain ⟨C, _hCS, hCfin, hCcov, hCcard⟩ := Metric.exists_set_encard_eq_coveringNumber hfin
    let F : Finset (EuclideanSpace ℝ (Fin n)) := hCfin.toFinset
    have hcov_ball : S ⊆ ⋃ x ∈ F, Metric.closedBall x (ε : ℝ) := by
      intro s hs
      rw [Metric.isCover_iff_subset_iUnion_closedBall] at hCcov
      obtain ⟨x, hxC, hsx⟩ := mem_iUnion₂.mp (hCcov hs)
      exact mem_iUnion₂.mpr ⟨x, hCfin.mem_toFinset.mpr hxC, hsx⟩
    have hclosed : IsClosed (⋃ x ∈ F, Metric.closedBall x (ε : ℝ)) :=
      isClosed_biUnion_finset fun _ _ ↦ Metric.isClosed_closedBall
    have hcl_sub : closure S ⊆ ⋃ x ∈ F, Metric.closedBall x (ε : ℝ) :=
      hclosed.closure_subset_iff.mpr hcov_ball
    have hthick_sub :
        Metric.cthickening (ε : ℝ) S ⊆ ⋃ x ∈ F, Metric.closedBall x (2 * (ε : ℝ)) := by
      rw [Metric.cthickening_eq_biUnion_closedBall S ε.coe_nonneg]
      refine iUnion₂_subset fun s hs y hy ↦ ?_
      obtain ⟨x, hxF, hsx⟩ := mem_iUnion₂.mp (hcl_sub hs)
      refine mem_iUnion₂.mpr ⟨x, hxF, ?_⟩
      rw [Metric.mem_closedBall] at hy hsx ⊢
      linarith [dist_triangle y s x]
    calc
      volume (Metric.cthickening (ε : ℝ) S)
        ≤ volume (⋃ x ∈ F, Metric.closedBall x (2 * (ε : ℝ))) := measure_mono hthick_sub
      _ ≤ ∑ x ∈ F, volume (Metric.closedBall x (2 * (ε : ℝ))) := measure_biUnion_finset_le F _
      _ = ∑ _x ∈ F, ENNReal.ofReal (unitBallVolConst n * (2 * (ε : ℝ)) ^ n) :=
          Finset.sum_congr rfl fun x _ ↦
            volume_closedBall_eq_unitBallVolConst x (mul_nonneg zero_le_two ε.coe_nonneg)
      _ = (Metric.coveringNumber ε S : ℝ≥0∞) *
            ENNReal.ofReal (unitBallVolConst n * (2 * (ε : ℝ)) ^ n) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← hCcard, hCfin.encard_eq_coe_toFinset_card,
            ENat.toENNReal_coe]

end VolumetricSandwich

/-! ### Equivalence Between Minkowski–Bouligand and Box-Counting Dimensions -/

section BoxEquivalence

private lemma lowerMinkowskiBouligandDim_eq_top_of_not_isBounded {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : ¬ Bornology.IsBounded S) :
    lowerMinkowskiBouligandDim S = ⊤ := by
  rw [lowerMinkowskiBouligandDim_def, eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  obtain ⟨δ, hδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ha
  have htend :
      Filter.Tendsto (fun ε : ℝ ↦ minkowskiUnnormRatio (δ : ℝ) ε S) (𝓝[>] 0) (𝓝 ⊤) := by
    have hconst : Filter.Tendsto (fun _ : ℝ ↦ (⊤ : ℝ≥0∞)) (𝓝[>] 0) (𝓝 ⊤) := tendsto_const_nhds
    refine hconst.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
    dsimp only
    rw [minkowskiUnnormRatio_def, volume_cthickening_eq_top_of_not_isBounded hS hε,
      ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
  exact hδ.1.le.trans (le_iSup_of_le δ (le_iSup_of_le htend le_rfl))

private lemma upperMinkowskiBouligandDim_eq_top_of_not_isBounded {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : ¬ Bornology.IsBounded S) :
    upperMinkowskiBouligandDim S = ⊤ :=
  eq_top_iff.mpr ((lowerMinkowskiBouligandDim_eq_top_of_not_isBounded hS).symm.trans_le
    (lowerMinkowskiBouligandDim_le_upperMinkowskiBouligandDim S))

/-- Upper Minkowski–Bouligand dimension equals upper box-counting dimension on
`EuclideanSpace ℝ (Fin n)`. -/
theorem upperMinkowskiBouligandDim_eq_upperBoxDim {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) :
    upperMinkowskiBouligandDim S = Metric.upperBoxDim S := by
  by_cases hS : Bornology.IsBounded S
  · refine le_antisymm ?_ ?_
    · refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
      have hbox := (Metric.hasBoxScaling_iff.mp hC).2
      refine le_of_forall_gt fun b hb ↦ ?_
      obtain ⟨δ, hsδ, hδb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
      have hsδ_real : (s : ℝ) < (δ : ℝ) := by exact_mod_cast ENNReal.coe_lt_coe.mp hsδ
      have hγn : 0 < unitBallVolConst n :=
        unitBallVolConst_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      let K : ℝ := (C : ℝ) * unitBallVolConst n * (2 : ℝ) ^ n
      have hK_nn : 0 ≤ K := by positivity
      have hbound : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
          minkowskiUnnormRatio (δ : ℝ) ε S ≤ ENNReal.ofReal (K * ε ^ ((δ : ℝ) - s)) := by
        intro ε hε
        let ε_nn : ℝ≥0 := Real.toNNReal ε
        have hε_coe : (ε_nn : ℝ) = ε := Real.coe_toNNReal ε hε.1.le
        have hε_pos : 0 < ε_nn := Real.toNNReal_pos.mpr hε.1
        have hε_le : ε_nn ≤ 1 := by
          rw [← NNReal.coe_le_coe, hε_coe, NNReal.coe_one]
          exact hε.2.le
        have hvol := volume_cthickening_le_coveringNumber_mul S hε_pos
        rw [hε_coe] at hvol
        have hcov := hbox hε_pos hε_le
        have hcov_r : (Metric.coveringNumber ε_nn S : ℝ≥0∞) ≤
            ENNReal.ofReal ((C : ℝ) * ε ^ (-(s : ℝ))) := by
          refine hcov.trans_eq ?_
          rw [← ENNReal.ofReal_coe_nnreal]
          push_cast
          rw [hε_coe, Real.inv_rpow hε.1.le, Real.rpow_neg hε.1.le]
        have hden_pos : 0 < ε ^ ((n : ℝ) - δ) := Real.rpow_pos_of_pos hε.1 _
        have hmul_eq : (C : ℝ) * ε ^ (-(s : ℝ)) * (unitBallVolConst n * (2 * ε) ^ n) /
            ε ^ ((n : ℝ) - δ) = K * ε ^ ((δ : ℝ) - s) := by
          rw [mul_pow, ← Real.rpow_natCast ε n]
          have hexp : ε ^ (-(s : ℝ)) * ε ^ (n : ℝ) / ε ^ ((n : ℝ) - δ) = ε ^ ((δ : ℝ) - s) := by
            rw [← Real.rpow_add hε.1, ← Real.rpow_sub hε.1]
            ring_nf
          calc
            (C : ℝ) * ε ^ (-(s : ℝ)) * (unitBallVolConst n * ((2 : ℝ) ^ n * ε ^ (n : ℝ))) /
                ε ^ ((n : ℝ) - δ)
              = K * (ε ^ (-(s : ℝ)) * ε ^ (n : ℝ) / ε ^ ((n : ℝ) - δ)) := by
                  dsimp only [K]
                  ring
            _ = K * ε ^ ((δ : ℝ) - s) := by rw [hexp]
        rw [minkowskiUnnormRatio_def]
        refine (ENNReal.div_le_div_right (hvol.trans (mul_le_mul_of_nonneg_right hcov_r zero_le)) _
          ).trans_eq ?_
        have hnum_nn : 0 ≤ (C : ℝ) * ε ^ (-(s : ℝ)) :=
          mul_nonneg C.coe_nonneg (Real.rpow_nonneg hε.1.le _)
        rw [← ENNReal.ofReal_mul hnum_nn, ENNReal.div_eq_inv_mul,
          ← ENNReal.ofReal_inv_of_pos hden_pos,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le), mul_comm (ε ^ ((n : ℝ) - δ))⁻¹,
          ← div_eq_mul_inv, hmul_eq]
      have hdiff_pos : 0 < (δ : ℝ) - (s : ℝ) := sub_pos.mpr hsδ_real
      have htend_rpow : Filter.Tendsto (fun ε : ℝ ↦ ε ^ ((δ : ℝ) - s)) (𝓝[>] 0) (𝓝 0) := by
        have hcont := (Real.continuousAt_rpow_const 0 ((δ : ℝ) - s) (Or.inr hdiff_pos.le)).tendsto
        rw [Real.zero_rpow hdiff_pos.ne'] at hcont
        exact hcont.mono_left nhdsWithin_le_nhds
      have htend_mul :
          Filter.Tendsto (fun ε : ℝ ↦ K * ε ^ ((δ : ℝ) - s)) (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero] using htend_rpow.const_mul K
      have htend_enn :
          Filter.Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (K * ε ^ ((δ : ℝ) - s))) (𝓝[>] 0) (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp htend_mul
      have htend :
          Filter.Tendsto (fun ε : ℝ ↦ minkowskiUnnormRatio (δ : ℝ) ε S) (𝓝[>] 0) (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_enn
          (Eventually.of_forall fun _ ↦ zero_le) (Eventually.mono (Ioo_mem_nhdsGT one_pos) hbound)
      exact (iInf₂_le δ htend).trans_lt hδb
    · refine le_iInf₂ fun δ hδ ↦ ?_
      have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), minkowskiUnnormRatio (δ : ℝ) ε S < 1 :=
        hδ.eventually (gt_mem_nhds one_pos)
      obtain ⟨ε₀, hε₀_pos, hε₀⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hev
      have hγn : 0 < unitBallVolConst n :=
        unitBallVolConst_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      let C₁ : ℝ≥0 := Real.toNNReal ((unitBallVolConst n)⁻¹ * (2 : ℝ) ^ (δ : ℝ))
      have hsmall : ∀ ⦃ε : ℝ≥0⦄, 0 < ε → (ε : ℝ) < 2 * ε₀ →
          (Metric.coveringNumber ε S : ℝ≥0∞) ≤ ↑(C₁ * ε⁻¹ ^ (δ : ℝ)) := by
        intro ε hε0 hε_lt
        have hhalf_mem : (ε : ℝ) / 2 ∈ Set.Ioo (0 : ℝ) ε₀ :=
          ⟨half_pos (NNReal.coe_pos.mpr hε0), by linarith⟩
        have hratio_le : minkowskiUnnormRatio (δ : ℝ) ((ε : ℝ) / 2) S ≤ 1 := (hε₀ hhalf_mem).le
        have hden_pos : 0 < ((ε : ℝ) / 2) ^ ((n : ℝ) - δ) :=
          Real.rpow_pos_of_pos hhalf_mem.1 _
        have hden_ne0 : ENNReal.ofReal (((ε : ℝ) / 2) ^ ((n : ℝ) - δ)) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr hden_pos).ne'
        rw [minkowskiUnnormRatio_def,
          ENNReal.div_le_iff_le_mul (.inl hden_ne0) (.inl ENNReal.ofReal_ne_top),
          one_mul] at hratio_le
        have hsand := coveringNumber_mul_le_volume_cthickening S (ε / 2)
        have h2mul : 2 * (ε / 2) = ε := by
          ext
          push_cast
          ring
        rw [h2mul, NNReal.coe_div, NNReal.coe_ofNat] at hsand
        have hball_pos : 0 < unitBallVolConst n * ((ε : ℝ) / 2) ^ n :=
          mul_pos hγn (pow_pos hhalf_mem.1 n)
        have hball_ne0 : ENNReal.ofReal (unitBallVolConst n * ((ε : ℝ) / 2) ^ n) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr hball_pos).ne'
        have hcov_le : (Metric.coveringNumber ε S : ℝ≥0∞) ≤
            ENNReal.ofReal (((ε : ℝ) / 2) ^ ((n : ℝ) - δ)) /
              ENNReal.ofReal (unitBallVolConst n * ((ε : ℝ) / 2) ^ n) :=
          (ENNReal.le_div_iff_mul_le (.inl hball_ne0) (.inl ENNReal.ofReal_ne_top)).mpr
            (hsand.trans hratio_le)
        refine hcov_le.trans_eq ?_
        rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos hball_pos,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hball_pos.le), mul_comm _ (((ε : ℝ) / 2) ^ _),
          ← div_eq_mul_inv, ← ENNReal.ofReal_coe_nnreal]
        congr 1
        have hpow_eq : ((ε : ℝ) / 2) ^ ((n : ℝ) - δ) /
            (unitBallVolConst n * ((ε : ℝ) / 2) ^ n) =
            ((unitBallVolConst n)⁻¹ * (2 : ℝ) ^ (δ : ℝ)) * (ε : ℝ)⁻¹ ^ (δ : ℝ) := by
          rw [← Real.rpow_natCast ((ε : ℝ) / 2) n, Real.div_rpow (NNReal.coe_nonneg ε) zero_le_two,
            Real.div_rpow (NNReal.coe_nonneg ε) zero_le_two, Real.inv_rpow (NNReal.coe_nonneg ε)]
          have hεr : (ε : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hε0).ne'
          have hεn : (ε : ℝ) ^ (n : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hε0) _).ne'
          have h2n : (2 : ℝ) ^ (n : ℝ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
          have hpow1 : (ε : ℝ) ^ ((n : ℝ) - δ) = (ε : ℝ) ^ (n : ℝ) * ((ε : ℝ) ^ (δ : ℝ))⁻¹ := by
            rw [← Real.rpow_neg (NNReal.coe_nonneg ε), ← Real.rpow_add (NNReal.coe_pos.mpr hε0),
              ← sub_eq_add_neg]
          have hpow2 : (2 : ℝ) ^ ((n : ℝ) - δ) = (2 : ℝ) ^ (n : ℝ) * ((2 : ℝ) ^ (δ : ℝ))⁻¹ := by
            rw [← Real.rpow_neg zero_le_two, ← Real.rpow_add two_pos, ← sub_eq_add_neg]
          rw [hpow1, hpow2]
          field_simp [hγn.ne', hεn, h2n]
        rw [hpow_eq, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_inv,
          Real.coe_toNNReal _ (by positivity)]
      let ε₁ : ℝ≥0 := min 1 (Real.toNNReal (ε₀ / 2))
      have hε₁_pos : 0 < ε₁ := lt_min zero_lt_one (Real.toNNReal_pos.mpr (half_pos hε₀_pos))
      have hε₁_lt : (ε₁ : ℝ) < 2 * ε₀ := by
        have h1 : (ε₁ : ℝ) ≤ (Real.toNNReal (ε₀ / 2) : ℝ) :=
          NNReal.coe_le_coe.mpr (min_le_right _ _)
        rw [Real.coe_toNNReal _ (half_pos hε₀_pos).le] at h1
        linarith
      let C : ℝ≥0 := max C₁ (C₁ * ε₁⁻¹ ^ (δ : ℝ))
      refine Metric.upperBoxDim_le_of_hasBoxScaling (C := C)
        (Metric.hasBoxScaling_iff.mpr ⟨hS, fun ε hε0 hε1 ↦ ?_⟩)
      rcases lt_or_ge ε ε₁ with hlt | hge
      · have hε_lt : (ε : ℝ) < 2 * ε₀ := (NNReal.coe_lt_coe.mpr hlt).trans hε₁_lt
        exact (hsmall hε0 hε_lt).trans (ENNReal.coe_le_coe.mpr
          (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le))
      · have h1_le : (1 : ℝ≥0) ≤ ε⁻¹ ^ (δ : ℝ) := by
          simpa only [NNReal.one_rpow] using
            NNReal.rpow_le_rpow ((one_le_inv₀ hε0).mpr hε1) δ.coe_nonneg
        have hC_le : C₁ * ε₁⁻¹ ^ (δ : ℝ) ≤ C * ε⁻¹ ^ (δ : ℝ) :=
          (le_max_right _ _).trans
            ((mul_one C).symm.trans_le (mul_le_mul_of_nonneg_left h1_le zero_le))
        exact (ENat.toENNReal_mono (Metric.coveringNumber_anti hge)).trans
          ((hsmall hε₁_pos hε₁_lt).trans (ENNReal.coe_le_coe.mpr hC_le))
  · rw [upperMinkowskiBouligandDim_eq_top_of_not_isBounded hS,
      Metric.upperBoxDim_eq_top_of_not_isBounded hS]

/-- Lower Minkowski–Bouligand dimension equals lower box-counting dimension on
`EuclideanSpace ℝ (Fin n)`. -/
theorem lowerMinkowskiBouligandDim_eq_lowerBoxDim {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) :
    lowerMinkowskiBouligandDim S = Metric.lowerBoxDim S := by
  by_cases hS : Bornology.IsBounded S
  · have hγn : 0 < unitBallVolConst n :=
      unitBallVolConst_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hle1 : lowerMinkowskiBouligandDim S ≤ Metric.lowerBoxDim S := by
      by_contra! hlt
      rw [lowerMinkowskiBouligandDim_def] at hlt
      obtain ⟨δ, hδ_lt⟩ := lt_iSup_iff.mp hlt
      obtain ⟨htend, hδ_gt⟩ := lt_iSup_iff.mp hδ_lt
      obtain ⟨s, hsδ, C, hCs⟩ := Metric.exists_hasLowerBoxScaling_of_lowerBoxDim_lt hδ_gt
      have hsδ_real : (s : ℝ) < (δ : ℝ) := by exact_mod_cast ENNReal.coe_lt_coe.mp hsδ
      have hdiff_pos : 0 < (δ : ℝ) - s := sub_pos.mpr hsδ_real
      obtain ⟨r₁, hr₁_pos, hr₁⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp
        (htend.eventually (lt_mem_nhds (by simp : (1 : ℝ≥0∞) < ⊤)))
      let K : ℝ := (C : ℝ) * unitBallVolConst n * (2 : ℝ) ^ n
      have hK_nn : 0 ≤ K := by positivity
      have hKp_pos : 0 < K + 1 := by positivity
      let r₀_real : ℝ := min (r₁ / 2) ((K + 1) ^ (-(1 / ((δ : ℝ) - s))))
      have hr₀_real_pos : 0 < r₀_real :=
        lt_min (half_pos hr₁_pos) (Real.rpow_pos_of_pos hKp_pos _)
      have hr₀_pos : 0 < Real.toNNReal r₀_real := Real.toNNReal_pos.mpr hr₀_real_pos
      obtain ⟨ε, hε0, hε_le, hcov⟩ := (Metric.hasLowerBoxScaling_iff.mp hCs).2 hr₀_pos
      have hε_le_r₀ : (ε : ℝ) ≤ r₀_real :=
        (NNReal.coe_le_coe.mpr hε_le).trans_eq (Real.coe_toNNReal r₀_real hr₀_real_pos.le)
      have hε_mem : (ε : ℝ) ∈ Set.Ioo 0 r₁ := by
        refine ⟨NNReal.coe_pos.mpr hε0, ?_⟩
        have hle_half : (ε : ℝ) ≤ r₁ / 2 := hε_le_r₀.trans (min_le_left _ _)
        linarith
      have hgt1 : (1 : ℝ≥0∞) < minkowskiUnnormRatio (δ : ℝ) ε S := hr₁ hε_mem
      have hvol := volume_cthickening_le_coveringNumber_mul S hε0
      have hcov_r : (Metric.coveringNumber ε S : ℝ≥0∞) ≤
          ENNReal.ofReal ((C : ℝ) * (ε : ℝ) ^ (-(s : ℝ))) := by
        refine hcov.trans_eq ?_
        rw [← ENNReal.ofReal_coe_nnreal]
        push_cast
        rw [Real.inv_rpow (NNReal.coe_nonneg ε), Real.rpow_neg (NNReal.coe_nonneg ε)]
      have hden_pos : 0 < (ε : ℝ) ^ ((n : ℝ) - δ) :=
        Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hε0) _
      have hmul_eq : (C : ℝ) * (ε : ℝ) ^ (-(s : ℝ)) * (unitBallVolConst n * (2 * (ε : ℝ)) ^ n) /
          (ε : ℝ) ^ ((n : ℝ) - δ) = K * (ε : ℝ) ^ ((δ : ℝ) - s) := by
        rw [mul_pow, ← Real.rpow_natCast (ε : ℝ) n]
        have hexp : (ε : ℝ) ^ (-(s : ℝ)) * (ε : ℝ) ^ (n : ℝ) / (ε : ℝ) ^ ((n : ℝ) - δ) =
            (ε : ℝ) ^ ((δ : ℝ) - s) := by
          rw [← Real.rpow_add (NNReal.coe_pos.mpr hε0), ← Real.rpow_sub (NNReal.coe_pos.mpr hε0)]
          ring_nf
        calc
          (C : ℝ) * (ε : ℝ) ^ (-(s : ℝ)) *
              (unitBallVolConst n * ((2 : ℝ) ^ n * (ε : ℝ) ^ (n : ℝ))) /
              (ε : ℝ) ^ ((n : ℝ) - δ)
            = K * ((ε : ℝ) ^ (-(s : ℝ)) * (ε : ℝ) ^ (n : ℝ) / (ε : ℝ) ^ ((n : ℝ) - δ)) := by
                dsimp only [K]
                ring
          _ = K * (ε : ℝ) ^ ((δ : ℝ) - s) := by rw [hexp]
      have hratio_le : minkowskiUnnormRatio (δ : ℝ) ε S ≤
          ENNReal.ofReal (K * (ε : ℝ) ^ ((δ : ℝ) - s)) := by
        rw [minkowskiUnnormRatio_def]
        refine (ENNReal.div_le_div_right (hvol.trans (mul_le_mul_of_nonneg_right hcov_r zero_le)) _
          ).trans_eq ?_
        have hnum_nn : 0 ≤ (C : ℝ) * (ε : ℝ) ^ (-(s : ℝ)) :=
          mul_nonneg C.coe_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg ε) _)
        rw [← ENNReal.ofReal_mul hnum_nn, ENNReal.div_eq_inv_mul,
          ← ENNReal.ofReal_inv_of_pos hden_pos,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le), mul_comm ((ε : ℝ) ^ ((n : ℝ) - δ))⁻¹,
          ← div_eq_mul_inv, hmul_eq]
      have hε_rpow : (ε : ℝ) ^ ((δ : ℝ) - s) ≤ (K + 1)⁻¹ := by
        have hle_pow : (ε : ℝ) ≤ (K + 1) ^ (-(1 / ((δ : ℝ) - s))) :=
          hε_le_r₀.trans (min_le_right _ _)
        refine (Real.rpow_le_rpow (NNReal.coe_nonneg ε) hle_pow hdiff_pos.le).trans_eq ?_
        rw [← Real.rpow_mul hKp_pos.le, neg_mul, one_div_mul_cancel hdiff_pos.ne',
          Real.rpow_neg_one]
      have hK_le_one : K * (ε : ℝ) ^ ((δ : ℝ) - s) ≤ 1 := by
        calc
          K * (ε : ℝ) ^ ((δ : ℝ) - s) ≤ K * (K + 1)⁻¹ := mul_le_mul_of_nonneg_left hε_rpow hK_nn
          _ = K / (K + 1) := by rw [div_eq_mul_inv]
          _ ≤ 1 := (div_le_one hKp_pos).mpr (by linarith)
      have hle1' : minkowskiUnnormRatio (δ : ℝ) ε S ≤ 1 :=
        hratio_le.trans ((ENNReal.ofReal_le_ofReal hK_le_one).trans_eq ENNReal.ofReal_one)
      exact hgt1.not_ge hle1'
    have hle2 : Metric.lowerBoxDim S ≤ lowerMinkowskiBouligandDim S := by
      by_contra! hlt
      obtain ⟨s, hls, hs_box⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
      obtain ⟨δ, hδ_gt, hδs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hls
      have hδs_real : (δ : ℝ) < (s : ℝ) := by exact_mod_cast ENNReal.coe_lt_coe.mp hδs
      have hnot_scal : ¬ Metric.HasLowerBoxScaling 1 s S := fun hscal ↦
        hs_box.not_ge (Metric.lowerBoxDim_le_of_hasLowerBoxScaling hscal)
      rw [Metric.hasLowerBoxScaling_iff] at hnot_scal
      push Not at hnot_scal
      obtain ⟨r₀, hr₀_pos, hr₀⟩ := hnot_scal hS
      have hr₀_real_pos : 0 < (r₀ : ℝ) := NNReal.coe_pos.mpr hr₀_pos
      have hlower : ∀ ε' ∈ Set.Ioo (0 : ℝ) ((r₀ : ℝ) / 2),
          ENNReal.ofReal (unitBallVolConst n * (2 : ℝ) ^ (-(s : ℝ)) * ε' ^ ((δ : ℝ) - s)) ≤
            minkowskiUnnormRatio (δ : ℝ) ε' S := by
        intro ε' hε'
        have hε'pos : 0 < ε' := hε'.1
        have h2ε'pos : 0 < 2 * ε' := mul_pos two_pos hε'pos
        let ε'_nn : ℝ≥0 := Real.toNNReal ε'
        let ε : ℝ≥0 := 2 * ε'_nn
        have hε'_coe : (ε'_nn : ℝ) = ε' := Real.coe_toNNReal ε' hε'pos.le
        have hε_coe : (ε : ℝ) = 2 * ε' := by
          dsimp only [ε]
          rw [NNReal.coe_mul, NNReal.coe_ofNat, hε'_coe]
        have hε_pos : 0 < ε := mul_pos two_pos (Real.toNNReal_pos.mpr hε'pos)
        have hε_le : ε ≤ r₀ := by
          rw [← NNReal.coe_le_coe, hε_coe]
          linarith [hε'.2]
        have hcov_gt : ↑(1 * ε⁻¹ ^ (s : ℝ)) < (Metric.coveringNumber ε S : ℝ≥0∞) :=
          hr₀ ε hε_pos hε_le
        have hsand := coveringNumber_mul_le_volume_cthickening S ε'_nn
        rw [hε'_coe] at hsand
        have hcov_r : ENNReal.ofReal ((2 * ε') ^ (-(s : ℝ))) ≤
            (Metric.coveringNumber ε S : ℝ≥0∞) := by
          refine hcov_gt.le.trans_eq' ?_
          rw [← ENNReal.ofReal_coe_nnreal]
          push_cast
          rw [hε_coe, one_mul, Real.inv_rpow h2ε'pos.le, Real.rpow_neg h2ε'pos.le]
        have hvol_ge : ENNReal.ofReal ((2 * ε') ^ (-(s : ℝ)) * (unitBallVolConst n * ε' ^ n)) ≤
            volume (Metric.cthickening ε' S) := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg h2ε'pos.le _)]
          exact (mul_le_mul_of_nonneg_right hcov_r zero_le).trans hsand
        have hden_pos : 0 < ε' ^ ((n : ℝ) - δ) := Real.rpow_pos_of_pos hε'pos _
        have hmul_eq : (2 * ε') ^ (-(s : ℝ)) * (unitBallVolConst n * ε' ^ n) / ε' ^ ((n : ℝ) - δ) =
            unitBallVolConst n * (2 : ℝ) ^ (-(s : ℝ)) * ε' ^ ((δ : ℝ) - s) := by
          rw [Real.mul_rpow zero_le_two hε'pos.le, ← Real.rpow_natCast ε' n]
          have hexp : ε' ^ (-(s : ℝ)) * ε' ^ (n : ℝ) / ε' ^ ((n : ℝ) - δ) =
              ε' ^ ((δ : ℝ) - s) := by
            rw [← Real.rpow_add hε'pos, ← Real.rpow_sub hε'pos]
            ring_nf
          calc
            (2 : ℝ) ^ (-(s : ℝ)) * ε' ^ (-(s : ℝ)) * (unitBallVolConst n * ε' ^ (n : ℝ)) /
                ε' ^ ((n : ℝ) - δ)
              = unitBallVolConst n * (2 : ℝ) ^ (-(s : ℝ)) *
                  (ε' ^ (-(s : ℝ)) * ε' ^ (n : ℝ) / ε' ^ ((n : ℝ) - δ)) := by ring
            _ = unitBallVolConst n * (2 : ℝ) ^ (-(s : ℝ)) * ε' ^ ((δ : ℝ) - s) := by rw [hexp]
        rw [minkowskiUnnormRatio_def]
        refine le_trans ?_ (ENNReal.div_le_div_right hvol_ge _)
        rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos hden_pos,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le), mul_comm (ε' ^ _)⁻¹,
          ← div_eq_mul_inv, hmul_eq]
      have hdiff_neg : (δ : ℝ) - s < 0 := sub_neg.mpr hδs_real
      have htend_rpow : Filter.Tendsto (fun ε' : ℝ ↦ ε' ^ ((δ : ℝ) - s)) (𝓝[>] 0) atTop :=
        tendsto_rpow_neg_nhdsGT_zero hdiff_neg
      have hc_pos : 0 < unitBallVolConst n * (2 : ℝ) ^ (-(s : ℝ)) :=
        mul_pos hγn (Real.rpow_pos_of_pos two_pos _)
      have htend_enn :
          Filter.Tendsto
            (fun ε' : ℝ ↦
              ENNReal.ofReal (unitBallVolConst n * (2 : ℝ) ^ (-(s : ℝ)) * ε' ^ ((δ : ℝ) - s)))
            (𝓝[>] 0) (𝓝 ⊤) :=
        ENNReal.tendsto_ofReal_atTop.comp (Filter.Tendsto.const_mul_atTop hc_pos htend_rpow)
      have htend :
          Filter.Tendsto (fun ε' : ℝ ↦ minkowskiUnnormRatio (δ : ℝ) ε' S) (𝓝[>] 0) (𝓝 ⊤) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_enn tendsto_const_nhds
          (Eventually.mono (Ioo_mem_nhdsGT (half_pos hr₀_real_pos)) hlower)
          (Eventually.of_forall fun _ ↦ le_top)
      have hδ_le : (δ : ℝ≥0∞) ≤ lowerMinkowskiBouligandDim S := by
        rw [lowerMinkowskiBouligandDim_def]
        exact le_iSup_of_le δ (le_iSup_of_le htend le_rfl)
      exact hδ_gt.not_ge hδ_le
    exact le_antisymm hle1 hle2
  · rw [lowerMinkowskiBouligandDim_eq_top_of_not_isBounded hS,
      Metric.lowerBoxDim_eq_top_of_not_isBounded hS]

/-- A $d$-Minkowski non-degenerate set has upper box-counting dimension equal to `d`. -/
theorem IsMinkowskiNonDegenerate.upperBoxDim_eq {n : ℕ} {d : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (h : IsMinkowskiNonDegenerate d S) :
    Metric.upperBoxDim S = ENNReal.ofReal d := by
  rw [← upperMinkowskiBouligandDim_eq_upperBoxDim, h.upperMinkowskiBouligandDim_eq]

/-- A $d$-Minkowski non-degenerate set has lower box-counting dimension equal to `d`. -/
theorem IsMinkowskiNonDegenerate.lowerBoxDim_eq {n : ℕ} {d : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (h : IsMinkowskiNonDegenerate d S) :
    Metric.lowerBoxDim S = ENNReal.ofReal d := by
  rw [← lowerMinkowskiBouligandDim_eq_lowerBoxDim, h.lowerMinkowskiBouligandDim_eq]

end BoxEquivalence

/-! ### Bi-Lipschitz Invariance of Minkowski Non-Degeneracy -/

section BiLipschitzInvariance

private lemma isBounded_image_of_biLipschitzOnWith {m n : ℕ} {K₁ K₂ : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin m))} (hf : BiLipschitzOnWith K₁ K₂ f S)
    (hS : Bornology.IsBounded S) :
    Bornology.IsBounded (f '' S) := by
  rw [Metric.isBounded_iff] at hS ⊢
  obtain ⟨D, hD⟩ := hS
  refine ⟨(K₂ : ℝ) * max D 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact ((biLipschitzOnWith_iff_dist.mp hf) x hx y hy).2.trans
    (mul_le_mul_of_nonneg_left ((hD hx hy).trans (le_max_left D 0)) K₂.coe_nonneg)

private lemma isMinkowskiNonDegenerate_image_of_biLipschitzOnWith {m n : ℕ} {K₁ K₂ : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin m))} {d : ℝ}
    (hf : BiLipschitzOnWith K₁ K₂ f S) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hS : IsMinkowskiNonDegenerate d S) :
    IsMinkowskiNonDegenerate d (f '' S) := by
  have hd0 : 0 ≤ d := hS.nonneg
  have hdm : d ≤ (m : ℝ) := hS.le_dim
  have hS_bdd : Bornology.IsBounded S := hS.isBounded
  have hfS_bdd : Bornology.IsBounded (f '' S) := isBounded_image_of_biLipschitzOnWith hf hS_bdd
  have hγm : 0 < unitBallVolConst m :=
    unitBallVolConst_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hγn : 0 < unitBallVolConst n :=
    unitBallVolConst_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let L : ℝ := max (2 * (K₁ : ℝ)) ((2 * (K₂ : ℝ))⁻¹)
  have hK₁_pos : 0 < (K₁ : ℝ) := NNReal.coe_pos.mpr hK₁
  have hK₂_pos : 0 < (K₂ : ℝ) := NNReal.coe_pos.mpr hK₂
  have hL_pos : 0 < L := lt_max_of_lt_left (mul_pos two_pos hK₁_pos)
  obtain ⟨M, hM, hbounds⟩ :=
    volume_cthickening_two_sided_ennreal_of_isMinkowskiNonDegenerate hS hL_pos
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  let c' : ℝ := M⁻¹ * unitBallVolConst n * (unitBallVolConst m)⁻¹ * (2 : ℝ) ^ (-(m : ℝ)) *
    (2 * (K₁ : ℝ)) ^ (-d)
  let C' : ℝ := M * unitBallVolConst n * (unitBallVolConst m)⁻¹ * (2 : ℝ) ^ (n : ℝ) *
    (2 * (K₂ : ℝ)) ^ d
  have hc'_pos : 0 < c' := by positivity
  have hC'_pos : 0 < C' := by positivity
  have htwo_sided : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (c' * ε ^ ((n : ℝ) - d)) ≤ volume (Metric.cthickening ε (f '' S)) ∧
        volume (Metric.cthickening ε (f '' S)) ≤ ENNReal.ofReal (C' * ε ^ ((n : ℝ) - d)) := by
    intro ε hε
    let ε_nn : ℝ≥0 := Real.toNNReal ε
    have hε_coe : (ε_nn : ℝ) = ε := Real.coe_toNNReal ε hε.1.le
    have hε_pos : 0 < ε_nn := Real.toNNReal_pos.mpr hε.1
    constructor
    · let η : ℝ≥0 := 2 * K₁ * ε_nn
      have hη_coe : (η : ℝ) = 2 * (K₁ : ℝ) * ε := by
        dsimp only [η]
        rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat, hε_coe]
      have hη_pos : 0 < η := mul_pos (mul_pos two_pos hK₁) hε_pos
      have hη_mem : (η : ℝ) ∈ Set.Ioc 0 L := by
        rw [hη_coe]
        refine ⟨mul_pos (mul_pos two_pos hK₁_pos) hε.1, ?_⟩
        exact (mul_le_of_le_one_right (by positivity) hε.2.le).trans (le_max_left _ _)
      have hvol_S_lo := (hbounds (η : ℝ) hη_mem).1
      have hsand_S := volume_cthickening_le_coveringNumber_mul S hη_pos
      have hball_m_pos : 0 < unitBallVolConst m * (2 * (η : ℝ)) ^ m := by positivity
      have hball_m_ne0 : ENNReal.ofReal (unitBallVolConst m * (2 * (η : ℝ)) ^ m) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr hball_m_pos).ne'
      have hcov_S : ENNReal.ofReal (M⁻¹ * (η : ℝ) ^ ((m : ℝ) - d)) /
          ENNReal.ofReal (unitBallVolConst m * (2 * (η : ℝ)) ^ m) ≤
            (Metric.coveringNumber η S : ℝ≥0∞) := by
        rw [ENNReal.div_le_iff_le_mul (.inl hball_m_ne0) (.inl ENNReal.ofReal_ne_top)]
        exact hvol_S_lo.trans hsand_S
      have hanti_cov : Metric.coveringNumber η S ≤ Metric.coveringNumber (2 * ε_nn) (f '' S) := by
        rw [show η = K₁ * (2 * ε_nn) by dsimp only [η]; ring]
        exact Metric.coveringNumber_le_image_of_antilipschitzOnWith hf.antilipschitzOnWith
      have hsand_fS := coveringNumber_mul_le_volume_cthickening (f '' S) ε_nn
      rw [hε_coe] at hsand_fS
      have hcomb : ENNReal.ofReal (M⁻¹ * (η : ℝ) ^ ((m : ℝ) - d)) /
          ENNReal.ofReal (unitBallVolConst m * (2 * (η : ℝ)) ^ m) *
            ENNReal.ofReal (unitBallVolConst n * ε ^ n) ≤
              volume (Metric.cthickening ε (f '' S)) :=
        (mul_le_mul_of_nonneg_right (hcov_S.trans (ENat.toENNReal_mono hanti_cov)) zero_le).trans
          hsand_fS
      refine le_trans ?_ hcomb
      rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos hball_m_pos,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hball_m_pos.le),
        ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hball_m_pos.le)
          (mul_nonneg (inv_nonneg.mpr hM_pos.le) (Real.rpow_nonneg (NNReal.coe_nonneg η) _)))]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [hη_coe, mul_pow, mul_pow, ← Real.rpow_natCast (2 * (K₁ : ℝ)) m,
        ← Real.rpow_natCast ε n, ← Real.rpow_natCast ε m,
        Real.mul_rpow (mul_nonneg zero_le_two hK₁_pos.le) hε.1.le]
      have hpow_ε : ε ^ ((m : ℝ) - d) * ε ^ (n : ℝ) / ε ^ (m : ℝ) = ε ^ ((n : ℝ) - d) := by
        rw [← Real.rpow_add hε.1, ← Real.rpow_sub hε.1]
        ring_nf
      have hpow_2K : (2 * (K₁ : ℝ)) ^ ((m : ℝ) - d) / (2 * (K₁ : ℝ)) ^ (m : ℝ) =
          (2 * (K₁ : ℝ)) ^ (-d) := by
        rw [← Real.rpow_sub (mul_pos two_pos hK₁_pos)]
        ring_nf
      calc
        c' * ε ^ ((n : ℝ) - d)
          = M⁻¹ * unitBallVolConst n * (unitBallVolConst m)⁻¹ * (2 : ℝ) ^ (-(m : ℝ)) *
              (2 * (K₁ : ℝ)) ^ (-d) * (ε ^ ((m : ℝ) - d) * ε ^ (n : ℝ) / ε ^ (m : ℝ)) := by
              rw [hpow_ε]
        _ = (unitBallVolConst m * ((2 : ℝ) ^ m *
              ((2 * (K₁ : ℝ)) ^ (m : ℝ) * ε ^ (m : ℝ))))⁻¹ *
              (M⁻¹ * ((2 * (K₁ : ℝ)) ^ ((m : ℝ) - d) * ε ^ ((m : ℝ) - d))) *
              (unitBallVolConst n * ε ^ (n : ℝ)) := by
              rw [← hpow_2K, Real.rpow_neg zero_le_two, Real.rpow_natCast (2 : ℝ) m]
              have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
              have h2Km : (2 * (K₁ : ℝ)) ^ (m : ℝ) ≠ 0 :=
                (Real.rpow_pos_of_pos (mul_pos two_pos hK₁_pos) _).ne'
              have hεm : ε ^ (m : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hε.1 _).ne'
              field_simp [hγm.ne', h2m, h2Km, hεm]
    · let δ : ℝ≥0 := ε_nn / (2 * K₂)
      have hδ_coe : (δ : ℝ) = ε / (2 * (K₂ : ℝ)) := by
        dsimp only [δ]
        rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, hε_coe]
      have hδ_pos : 0 < δ := div_pos hε_pos (mul_pos two_pos hK₂)
      have hδ_mem : (δ : ℝ) ∈ Set.Ioc 0 L := by
        rw [hδ_coe]
        refine ⟨div_pos hε.1 (mul_pos two_pos hK₂_pos), ?_⟩
        have h1 : ε / (2 * (K₂ : ℝ)) ≤ 1 / (2 * (K₂ : ℝ)) :=
          div_le_div_of_nonneg_right hε.2.le (by positivity)
        rw [one_div] at h1
        exact h1.trans (le_max_right _ _)
      have hvol_S_hi := (hbounds (δ : ℝ) hδ_mem).2
      have hsand_S := coveringNumber_mul_le_volume_cthickening S δ
      have hball_m_pos : 0 < unitBallVolConst m * (δ : ℝ) ^ m := by positivity
      have hball_m_ne0 : ENNReal.ofReal (unitBallVolConst m * (δ : ℝ) ^ m) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr hball_m_pos).ne'
      have hcov_S : (Metric.coveringNumber (2 * δ) S : ℝ≥0∞) ≤
          ENNReal.ofReal (M * (δ : ℝ) ^ ((m : ℝ) - d)) /
            ENNReal.ofReal (unitBallVolConst m * (δ : ℝ) ^ m) :=
        (ENNReal.le_div_iff_mul_le (.inl hball_m_ne0) (.inl ENNReal.ofReal_ne_top)).mpr
          (hsand_S.trans hvol_S_hi)
      have hlip_cov : Metric.coveringNumber ε_nn (f '' S) ≤ Metric.coveringNumber (2 * δ) S := by
        have hε_eq : ε_nn = K₂ * (2 * δ) := by
          ext
          rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat, hδ_coe, hε_coe]
          field_simp [hK₂_pos.ne']
        rw [hε_eq]
        exact Metric.coveringNumber_image_le_of_lipschitzOnWith hf.lipschitzOnWith
      have hsand_fS := volume_cthickening_le_coveringNumber_mul (f '' S) hε_pos
      rw [hε_coe] at hsand_fS
      have hcomb : volume (Metric.cthickening ε (f '' S)) ≤
          ENNReal.ofReal (M * (δ : ℝ) ^ ((m : ℝ) - d)) /
            ENNReal.ofReal (unitBallVolConst m * (δ : ℝ) ^ m) *
              ENNReal.ofReal (unitBallVolConst n * (2 * ε) ^ n) :=
        hsand_fS.trans
          (mul_le_mul_of_nonneg_right ((ENat.toENNReal_mono hlip_cov).trans hcov_S) zero_le)
      refine hcomb.trans ?_
      rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos hball_m_pos,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hball_m_pos.le),
        ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hball_m_pos.le)
          (mul_nonneg hM_pos.le (Real.rpow_nonneg (NNReal.coe_nonneg δ) _)))]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [hδ_coe, mul_pow, ← Real.rpow_natCast ε n, div_pow,
        Real.div_rpow hε.1.le (by positivity),
        ← Real.rpow_natCast ε m, ← Real.rpow_natCast (2 * (K₂ : ℝ)) m]
      have hpow_ε : ε ^ ((m : ℝ) - d) * ε ^ (n : ℝ) / ε ^ (m : ℝ) = ε ^ ((n : ℝ) - d) := by
        rw [← Real.rpow_add hε.1, ← Real.rpow_sub hε.1]
        ring_nf
      have hpow_2K : (2 * (K₂ : ℝ)) ^ (m : ℝ) / (2 * (K₂ : ℝ)) ^ ((m : ℝ) - d) =
          (2 * (K₂ : ℝ)) ^ d := by
        rw [← Real.rpow_sub (mul_pos two_pos hK₂_pos)]
        ring_nf
      calc
        (unitBallVolConst m * (ε ^ (m : ℝ) / (2 * (K₂ : ℝ)) ^ (m : ℝ)))⁻¹ *
            (M * (ε ^ ((m : ℝ) - d) / (2 * (K₂ : ℝ)) ^ ((m : ℝ) - d))) *
            (unitBallVolConst n * ((2 : ℝ) ^ n * ε ^ (n : ℝ)))
          = M * unitBallVolConst n * (unitBallVolConst m)⁻¹ * (2 : ℝ) ^ n *
              ((2 * (K₂ : ℝ)) ^ (m : ℝ) / (2 * (K₂ : ℝ)) ^ ((m : ℝ) - d)) *
              (ε ^ ((m : ℝ) - d) * ε ^ (n : ℝ) / ε ^ (m : ℝ)) := by
              have h2Km : (2 * (K₂ : ℝ)) ^ (m : ℝ) ≠ 0 :=
                (Real.rpow_pos_of_pos (mul_pos two_pos hK₂_pos) _).ne'
              have hεm : ε ^ (m : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hε.1 _).ne'
              field_simp [hγm.ne', h2Km, hεm]
        _ = C' * ε ^ ((n : ℝ) - d) := by
              dsimp only [C']
              rw [hpow_2K, hpow_ε, Real.rpow_natCast]
  have hdn : d ≤ (n : ℝ) := by
    by_contra! hlt
    have hM_fS_top : volume (Metric.cthickening 1 (f '' S)) ≠ ⊤ :=
      volume_cthickening_ne_top_of_isBounded hfS_bdd 1
    have hle_top : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (c' * ε ^ ((n : ℝ) - d)) ≤ volume (Metric.cthickening 1 (f '' S)) :=
      fun ε hε ↦ (htwo_sided ε hε).1.trans (measure_mono (Metric.cthickening_mono hε.2.le _))
    have htend_rpow : Filter.Tendsto (fun ε : ℝ ↦ ε ^ ((n : ℝ) - d)) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hlt)
    have htend_enn :
        Filter.Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (c' * ε ^ ((n : ℝ) - d))) (𝓝[>] 0) (𝓝 ⊤) :=
      ENNReal.tendsto_ofReal_atTop.comp (Filter.Tendsto.const_mul_atTop hc'_pos htend_rpow)
    have htop_le : (⊤ : ℝ≥0∞) ≤ volume (Metric.cthickening 1 (f '' S)) :=
      le_of_tendsto_of_tendsto htend_enn tendsto_const_nhds
        (Eventually.mono (Ioo_mem_nhdsGT one_pos) hle_top)
    exact hM_fS_top (top_le_iff.mp htop_le)
  exact IsMinkowskiNonDegenerate.of_two_sided_eventually hdn hc'_pos one_pos
    (fun ε hε ↦ (htwo_sided ε hε).1) (fun ε hε ↦ (htwo_sided ε hε).2)

/-- Canonical isometric equivalence `ℝ ≃ᵢ EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def euclideanSpaceFinOneIsometry : ℝ ≃ᵢ EuclideanSpace ℝ (Fin 1) where
  toFun r := WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := by
    ext i
    fin_cases i
    rfl
  isometry_toFun := Isometry.of_dist_eq fun r₁ r₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

/-- Forward evaluation of `MeasureTheory.euclideanSpaceFinOneIsometry`. -/
@[simp]
theorem euclideanSpaceFinOneIsometry_apply (r : ℝ) :
    euclideanSpaceFinOneIsometry r = WithLp.toLp 2 (fun _ : Fin 1 ↦ r) :=
  rfl

/-- Inverse evaluation of `MeasureTheory.euclideanSpaceFinOneIsometry`. -/
@[simp]
theorem euclideanSpaceFinOneIsometry_symm_apply (x : EuclideanSpace ℝ (Fin 1)) :
    euclideanSpaceFinOneIsometry.symm x = x 0 :=
  rfl

/-- The canonical isometry `euclideanSpaceFinOneIsometry` preserves Lebesgue volume of closed
thickenings. -/
theorem volume_cthickening_euclideanSpaceFinOne_image (ε : ℝ) (S : Set ℝ) :
    volume (Metric.cthickening ε (euclideanSpaceFinOneIsometry '' S)) =
      volume (Metric.cthickening ε S) := by
  let e := euclideanSpaceFinOneIsometry
  have hcth : Metric.cthickening ε (e '' S) = e.symm ⁻¹' Metric.cthickening ε S := by
    ext z
    rw [Set.mem_preimage, Metric.mem_cthickening_iff, Metric.mem_cthickening_iff]
    have hinf : Metric.infEDist z (e '' S) = Metric.infEDist (e.symm z) S := by
      conv_lhs => rw [← e.apply_symm_apply z]
      exact Metric.infEDist_image e.isometry
    rw [hinf]
  let φ : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun r ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
      invFun := fun x ↦ x 0
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by
        ext i
        fin_cases i
        rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun r ↦ by
        rw [EuclideanSpace.norm_eq]
        change √(∑ i : Fin 1, ‖r‖ ^ 2) = ‖r‖
        simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] }
  have hmp : MeasurePreserving e.symm volume volume := φ.symm.measurePreserving
  rw [hcth, hmp.measure_preimage Metric.isClosed_cthickening.nullMeasurableSet]

end BiLipschitzInvariance

end MeasureTheory

section BiLipschitzMinkowski

open MeasureTheory

namespace BiLipschitzOnWith

/-- Bi-Lipschitz invariance of `MeasureTheory.IsMinkowskiNonDegenerate` across arbitrary Euclidean
ambient dimensions `m, n : ℕ`. -/
theorem isMinkowskiNonDegenerate_image_iff {m n : ℕ} {K₁ K₂ : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin m))} {d : ℝ}
    (hf : BiLipschitzOnWith K₁ K₂ f S) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    IsMinkowskiNonDegenerate d (f '' S) ↔ IsMinkowskiNonDegenerate d S := by
  refine ⟨fun hfS ↦ ?_, isMinkowskiNonDegenerate_image_of_biLipschitzOnWith hf hK₁ hK₂⟩
  classical
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun y ↦ if hy : y ∈ f '' S then hy.choose else 0
  have hg_mem : ∀ y, ∀ hy : y ∈ f '' S, g y ∈ S ∧ f (g y) = y := fun y hy ↦ by
    dsimp only [g]
    split_ifs
    exact hy.choose_spec
  have hg_bilip : BiLipschitzOnWith K₂ K₁ g (f '' S) := by
    rw [biLipschitzOnWith_iff_dist]
    intro y₁ hy₁ y₂ hy₂
    obtain ⟨hx₁S, hfx₁⟩ := hg_mem y₁ hy₁
    obtain ⟨hx₂S, hfx₂⟩ := hg_mem y₂ hy₂
    have hdist := (biLipschitzOnWith_iff_dist.mp hf) (g y₁) hx₁S (g y₂) hx₂S
    rw [hfx₁, hfx₂] at hdist
    exact ⟨hdist.2, hdist.1⟩
  have hg_img : g '' (f '' S) = S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hg_mem y hy).1
    · intro hx
      have hfx : f x ∈ f '' S := mem_image_of_mem f hx
      refine ⟨f x, hfx, ?_⟩
      obtain ⟨hx'S, hfx'⟩ := hg_mem (f x) hfx
      exact hf.injOn hx'S hx hfx'
  rw [← hg_img]
  exact isMinkowskiNonDegenerate_image_of_biLipschitzOnWith hg_bilip hK₂ hK₁ hfS

/-- Bi-Lipschitz invariance of `MeasureTheory.IsMinkowskiNonDegenerate` for maps from `ℝ` into
`EuclideanSpace ℝ (Fin n)`. -/
theorem isMinkowskiNonDegenerate_image_real_iff {n : ℕ} {K₁ K₂ : ℝ≥0}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {S : Set ℝ} {d : ℝ}
    (hf : BiLipschitzOnWith K₁ K₂ f S) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    IsMinkowskiNonDegenerate d (f '' S) ↔
      IsMinkowskiNonDegenerate d (euclideanSpaceFinOneIsometry '' S) := by
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin n) :=
    f ∘ euclideanSpaceFinOneIsometry.symm
  have hmaps : MapsTo euclideanSpaceFinOneIsometry.symm (euclideanSpaceFinOneIsometry '' S) S := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [IsometryEquiv.symm_apply_apply] using hx
  have hg_bilip : BiLipschitzOnWith (1 * K₁) (K₂ * 1) g (euclideanSpaceFinOneIsometry '' S) :=
    hf.comp euclideanSpaceFinOneIsometry.symm.isometry.biLipschitzOnWith hmaps
  rw [one_mul, mul_one] at hg_bilip
  have hg_img : g '' (euclideanSpaceFinOneIsometry '' S) = f '' S := by
    ext y
    simp [g]
  rw [← hg_img]
  exact hg_bilip.isMinkowskiNonDegenerate_image_iff hK₁ hK₂

end BiLipschitzOnWith

end BiLipschitzMinkowski

end
