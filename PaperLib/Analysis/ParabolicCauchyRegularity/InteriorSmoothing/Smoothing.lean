module

public import PaperLib.Analysis.ParabolicCauchyRegularity.SchauderEstimate

import PaperLib.Analysis.ParabolicCauchyRegularity.GlobalSchauder
import PaperLib.Analysis.ParabolicCauchyRegularity.InteriorSmoothing.Barrier
import PaperLib.Analysis.ParabolicCauchyRegularity.TemporalCutoff
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Positive-Time Variable-Coefficient Interior Parabolic Schauder Smoothing

This module combines temporal cubic Hermite cutoffs (`temporalHermiteCutoff`), the parabolic
cylinder barrier bound (`rpow_neg_mul_norm_euclideanParabolicOperatorL_le`), parabolic
`α`-Hölder value interpolation (`nnHolderNorm_valueHolderL_le_interpolate`), horizon-independent
unabsorbed Schauder bounds (`GlobalSchauder`), Young's inequality, and geometric-subinterval
absorption iteration (`exists_apply_add_le_mul_add_mul_rpow_neg`) to prove positive-time interior
parabolic Schauder smoothing on `[t₀ + τ, t₁]` (`0 < τ ≤ 1`) with singular weight
`τ ^ (-((2 + α) / (1 - α)))` and zero dependence on the initial `C_b^{2,α}` trace norm at
`t = t₀`.

## Main declarations

All declarations live in `TauCeti.ParabolicC2HolderSpace`:

* `exists_norm_restrictL_le_euclideanParabolicOperatorL_add_rpow_mul_norm_valueL`: positive-time
  variable-coefficient interior Schauder smoothing on `[t₀ + τ, t₁]` (`0 < τ ≤ 1`) with singular
  weight `τ ^ (-((2 + α) / (1 - α)))` and zero dependence on `‖spatialTraceL ⟨t₀, _⟩ u‖`.
* `exists_nontrivial_interior_smoothing_witness`: domain-authentic non-vacuity witness on
  `EuclideanSpace ℝ ι` (`[Nontrivial ι]`).
-/

public section
noncomputable section

open Set
open scoped BoundedContinuousFunction NNReal

namespace TauCeti.ParabolicC2HolderSpace

open ParabolicSpaceTime

/-! ### Restriction norm helpers -/

section RestrictionHelpers

private lemma norm_restrictL_eq_of_eq {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {a b a₁ a₂ b' : ℝ} {hab : a < b}
    (ha₁ : a ≤ a₁) (ha₂ : a ≤ a₂) (hb' : b' ≤ b) (hab₁ : a₁ < b') (hab₂ : a₂ < b')
    (heq : a₁ = a₂) (f : ParabolicC2HolderSpace α E F hab) :
    ‖restrictL ha₁ hb' hab₁ f‖ = ‖restrictL ha₂ hb' hab₂ f‖ := by
  have hle : ∀ {x₁ x₂ : ℝ} (hx₁ : a ≤ x₁) (hx₂ : a ≤ x₂) (hx₁b : x₁ < b') (hx₂b : x₂ < b'),
      x₁ = x₂ → ‖restrictL hx₁ hb' hx₁b f‖ ≤ ‖restrictL hx₂ hb' hx₂b f‖ := by
    intro x₁ x₂ hx₁ hx₂ hx₁b hx₂b hxeq
    have hcomp : restrictL hx₁ hb' hx₁b f =
        restrictL hxeq.symm.le le_rfl hx₁b (restrictL hx₂ hb' hx₂b f) := by ext p; simp
    rw [hcomp]
    exact norm_restrictL_le hxeq.symm.le le_rfl hx₁b _
  exact le_antisymm (hle ha₁ ha₂ hab₁ hab₂ heq) (hle ha₂ ha₁ hab₂ hab₁ heq.symm)

private def subSlabJetNorm {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {t₀ τ t₁ : ℝ} {ht : t₀ < t₁}
    (hτt₁ : t₀ + τ < t₁) (u : ParabolicC2HolderSpace α E F ht) (s : ℝ) : ℝ :=
  ‖restrictL (le_max_left t₀ (min s (t₀ + τ))) le_rfl
    (max_lt ht ((min_le_right s (t₀ + τ)).trans_lt hτt₁)) u‖

private lemma subSlabJetNorm_eq {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {t₀ τ t₁ s : ℝ} {ht : t₀ < t₁}
    (hτt₁ : t₀ + τ < t₁) (hs₀ : t₀ ≤ s) (hsτ : s ≤ t₀ + τ) (hst₁ : s < t₁)
    (u : ParabolicC2HolderSpace α E F ht) :
    subSlabJetNorm hτt₁ u s = ‖restrictL hs₀ le_rfl hst₁ u‖ :=
  norm_restrictL_eq_of_eq _ hs₀ le_rfl _ hst₁
    (by rw [min_eq_left hsτ, max_eq_right hs₀]) u

end RestrictionHelpers

/-! ### Temporal cutoff commutator and product estimates -/

section TemporalCutoffOperator

variable {α : ℝ≥0} {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma euclideanParabolicOperatorL_temporalHermiteCutoff_mul
    {s t₁ σ : ℝ} {hst₁ : s < t₁} (hα : α ≤ 1) (hσ : 0 < σ)
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) s t₁) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) s t₁) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) s t₁) ℝ)
    (v w : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hst₁)
    (hw : ∀ q, w q = temporalHermiteCutoff (E := EuclideanSpace ℝ ι) hα hst₁ hσ q * v q) :
    euclideanParabolicOperatorL hα a b c w =
    (ContinuousLinearMap.mul ℝ ℝ).compHolder₂
      (valueHolderL hα (temporalHermiteCutoff (E := EuclideanSpace ℝ ι) hα hst₁ hσ))
      (euclideanParabolicOperatorL hα a b c v) +
    (ContinuousLinearMap.mul ℝ ℝ).compHolder₂
      (timeDerivL (temporalHermiteCutoff (E := EuclideanSpace ℝ ι) hα hst₁ hσ))
      (valueHolderL hα v) := by
  obtain ⟨χ, hχ⟩ : ∃ χ, χ = temporalHermiteCutoff (E := EuclideanSpace ℝ ι) hα hst₁ hσ := ⟨_, rfl⟩
  rw [← hχ] at hw ⊢
  apply HolderSpace.ext
  intro p
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  have hχ_slice : ∀ y : EuclideanSpace ℝ ι, χ (slabMk y t) = χ (slabMk x t) := fun y ↦ by
    rw [hχ, temporalHermiteCutoff_apply, temporalHermiteCutoff_apply, time_slabMk, time_slabMk]
  have hw_slice : (fun y ↦ w (slabMk y t)) = fun y ↦ χ (slabMk x t) * v (slabMk y t) :=
    funext fun y ↦ (hw (slabMk y t)).trans (by rw [hχ_slice y])
  have h1 : ∀ y : EuclideanSpace ℝ ι,
      spatialFDerivL w (slabMk y t) = χ (slabMk x t) • spatialFDerivL v (slabMk y t) := fun y ↦ by
    have hd1 := w.hasSpatialFDerivAt t y
    rw [hw_slice] at hd1
    have hd2 : HasFDerivAt (fun z ↦ χ (slabMk x t) * v (slabMk z t))
        (χ (slabMk x t) • spatialFDerivL v (slabMk y t)) y := by
      simpa only [Pi.smul_def, smul_eq_mul] using
        (v.hasSpatialFDerivAt t y).const_smul (χ (slabMk x t))
    exact hd1.unique hd2
  have h2 : spatialSecondFDerivL w (slabMk x t) =
      χ (slabMk x t) • spatialSecondFDerivL v (slabMk x t) := by
    have hd1 := w.hasSpatialSecondFDerivAt t x
    have hfun : (fun y ↦ spatialFDerivL w (slabMk y t)) =
        fun y ↦ χ (slabMk x t) • spatialFDerivL v (slabMk y t) := funext h1
    rw [hfun] at hd1
    exact hd1.unique ((v.hasSpatialSecondFDerivAt t x).const_smul (χ (slabMk x t)))
  have hdt : timeDerivL w (slabMk x t) =
      χ (slabMk x t) * timeDerivL v (slabMk x t) + timeDerivL χ (slabMk x t) * v (slabMk x t) := by
    have htw : EqOn (timeExtension hst₁.le w x)
        (fun r ↦ timeExtension hst₁.le χ x r * timeExtension hst₁.le v x r) (Icc s t₁) := by
      intro r _
      simp only [timeExtension_def]
      exact hw _
    have hd1 := (w.hasTimeDerivWithinAt x t).congr_of_mem htw.symm t.property
    have hd2 : HasDerivWithinAt
        (fun r ↦ timeExtension hst₁.le χ x r * timeExtension hst₁.le v x r)
        (timeDerivL χ (slabMk x t) * v (slabMk x t) +
          χ (slabMk x t) * timeDerivL v (slabMk x t)) (Icc s t₁) t := by
      have hmul := (χ.hasTimeDerivWithinAt x t).mul (v.hasTimeDerivWithinAt x t)
      have hpt : timeExtension hst₁.le χ x t = χ (slabMk x t) ∧
          timeExtension hst₁.le v x t = v (slabMk x t) := ⟨by simp, by simp⟩
      rw [hpt.1, hpt.2] at hmul
      exact hmul
    exact ((uniqueDiffOn_Icc hst₁ (t : ℝ) t.property).eq_deriv _ hd1 hd2).trans (add_comm _ _)
  rw [euclideanParabolicOperatorL_apply, HolderSpace.add_apply,
    ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.compHolder₂_apply,
    ContinuousLinearMap.mul_apply', ContinuousLinearMap.mul_apply', valueHolderL_apply,
    valueHolderL_apply, euclideanParabolicOperatorL_apply, hw (slabMk x t), hdt, h1 x, h2]
  simp only [_root_.smul_apply, smul_eq_mul]
  have hs1 : ∑ i, b i (slabMk x t) * (χ (slabMk x t) * (spatialFDerivL v (slabMk x t))
        (EuclideanSpace.single i 1)) =
      χ (slabMk x t) * ∑ i, b i (slabMk x t) *
        (spatialFDerivL v (slabMk x t)) (EuclideanSpace.single i 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hs2 : ∑ i, ∑ j, a i j (slabMk x t) * (χ (slabMk x t) *
        ((spatialSecondFDerivL v (slabMk x t)) (EuclideanSpace.single i 1))
          (EuclideanSpace.single j 1)) =
      χ (slabMk x t) * ∑ i, ∑ j, a i j (slabMk x t) *
        ((spatialSecondFDerivL v (slabMk x t)) (EuclideanSpace.single i 1))
          (EuclideanSpace.single j 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hs1, hs2]
  ring

end TemporalCutoffOperator

section CutoffProductEstimates

variable {α : ℝ≥0}

private lemma norm_compHolder₂_mul_le_explicit {X : Type*} [MetricSpace X]
    (f g : HolderSpace α X ℝ) :
    ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ f g‖ ≤
      ‖f.toBoundedContinuousFunction‖ * ‖g.toBoundedContinuousFunction‖ +
      (‖f.toBoundedContinuousFunction‖ * (nnHolderNorm α (g : X → ℝ) : ℝ) +
        ‖g.toBoundedContinuousFunction‖ * (nnHolderNorm α (f : X → ℝ) : ℝ)) := by
  have h := (ContinuousLinearMap.mul ℝ ℝ).norm_compHolder₂_apply_le_of_eq_zero f g
    (s := Set.univ) (δ := ‖f.toBoundedContinuousFunction‖₊)
    (fun x _ ↦ by simpa using f.toBoundedContinuousFunction.norm_coe_le_norm x) (by simp)
  have hle := h.trans (mul_le_of_le_one_left (by positivity)
    (ContinuousLinearMap.opNorm_mul_le ℝ ℝ))
  rw [HolderSpace.norm_def g, HolderSpace.coe_toBoundedContinuousFunction, coe_nnNorm] at hle
  exact hle.trans_eq (by ring)

private lemma young_mul_rpow_le {C U K₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hC : 0 < C) (hU : 0 ≤ U) (hK₀ : 0 ≤ K₀) :
    C * K₀ ^ (1 - (α : ℝ)) * U ^ (α : ℝ) ≤
      1 / 2 * U + (2 * C) ^ ((1 - (α : ℝ))⁻¹) * K₀ := by
  have hα_pos : (0 : ℝ) < α := by exact_mod_cast hα₀
  have hα_lt : (α : ℝ) < 1 := by exact_mod_cast hα₁
  have h1α_pos : 0 < 1 - (α : ℝ) := sub_pos.2 hα_lt
  set p := 1 - (α : ℝ)
  set q := (α : ℝ)
  set A := (C * (2 * q) ^ q) ^ p⁻¹ * K₀
  set B := (2 * q)⁻¹ * U
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hyoung := Real.geom_mean_le_arith_mean2_weighted h1α_pos.le hα_pos.le hA hB
    (show p + q = 1 by dsimp [p, q]; ring)
  have hAp : A ^ p = C * (2 * q) ^ q * K₀ ^ p := by
    dsimp [A]
    rw [Real.mul_rpow (by positivity) hK₀, ← Real.rpow_mul (by positivity),
      inv_mul_cancel₀ h1α_pos.ne', Real.rpow_one]
  have hBq : B ^ q = (2 * q) ^ (-q) * U ^ q := by
    dsimp [B]
    rw [Real.mul_rpow (by positivity) hU, ← Real.rpow_neg_one (2 * q),
      ← Real.rpow_mul (by positivity), neg_one_mul]
  have hprod : C * K₀ ^ p * U ^ q = A ^ p * B ^ q := by
    rw [hAp, hBq]
    have hcancel : (2 * q) ^ q * (2 * q) ^ (-q) = 1 := by
      rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
    calc C * K₀ ^ p * U ^ q
        = C * ((2 * q) ^ q * (2 * q) ^ (-q)) * K₀ ^ p * U ^ q := by rw [hcancel, mul_one]
      _ = C * (2 * q) ^ q * K₀ ^ p * ((2 * q) ^ (-q) * U ^ q) := by ring
  have hqB : q * B = 1 / 2 * U := by dsimp [B]; have := hα_pos.ne'; field_simp
  have hpA_le : p * A ≤ (2 * C) ^ p⁻¹ * K₀ := by
    have h2q_le : (2 * q) ^ q ≤ 2 :=
      (Real.rpow_le_rpow (by positivity) (by linarith : 2 * q ≤ 2) hα_pos.le).trans
        ((Real.rpow_le_rpow_of_exponent_le one_le_two hα_lt.le).trans_eq (Real.rpow_one 2))
    have hrpow := Real.rpow_le_rpow (by positivity) (by nlinarith : C * (2 * q) ^ q ≤ 2 * C)
      (inv_nonneg.2 h1α_pos.le)
    calc p * A ≤ 1 * A := mul_le_mul_of_nonneg_right (by dsimp [p]; linarith) hA
      _ = (C * (2 * q) ^ q) ^ p⁻¹ * K₀ := by dsimp [A]; ring
      _ ≤ (2 * C) ^ p⁻¹ * K₀ := mul_le_mul_of_nonneg_right hrpow hK₀
  linarith

private lemma norm_cutoff_mul_rhs_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₀ s t₁ σ C₃ M₀ : ℝ} (hst₁ : s < t₁)
    (hα : α ≤ 1) (ht₀s : t₀ ≤ s) (hσ₀ : 0 < σ)
    (f_u : HolderSpace α (slab (E := E) t₀ t₁) ℝ)
    (f_v : HolderSpace α (slab (E := E) s t₁) ℝ)
    (hfv_eq : f_v = HolderSpace.compLipschitzL _
      (LipschitzWith.inclusion (slab_subset_slab (E := E) ht₀s le_rfl)) f_u)
    (hbar : σ ^ (-(α : ℝ) / 2) * ‖f_u.toBoundedContinuousFunction‖ ≤
      3 * (nnHolderNorm α (f_u : slab (E := E) t₀ t₁ → ℝ) : ℝ) +
        C₃ * σ ^ (-(1 + (α : ℝ) / 2)) * M₀) :
    ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂
        (valueHolderL hα (temporalHermiteCutoff (E := E) hα hst₁ hσ₀)) f_v‖ ≤
      11 / 2 * ‖f_u‖ + 3 / 2 * C₃ * σ ^ (-(1 + (α : ℝ) / 2)) * M₀ := by
  let inc := LipschitzWith.inclusion (slab_subset_slab (E := E) ht₀s (le_rfl : t₁ ≤ t₁))
  obtain ⟨χ, hχ_def⟩ : ∃ χ, χ = temporalHermiteCutoff (E := E) hα hst₁ hσ₀ := ⟨_, rfl⟩
  rw [← hχ_def]
  have hfv_sup_le : ‖f_v.toBoundedContinuousFunction‖ ≤ ‖f_u.toBoundedContinuousFunction‖ :=
    (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun q ↦ by
      rw [HolderSpace.toBoundedContinuousFunction_apply, hfv_eq, HolderSpace.compLipschitzL_apply,
        ← HolderSpace.toBoundedContinuousFunction_apply]
      exact f_u.toBoundedContinuousFunction.norm_coe_le_norm _
  have hfv_semi_le : (nnHolderNorm α (f_v : slab (E := E) s t₁ → ℝ) : ℝ) ≤
      (nnHolderNorm α (f_u : slab (E := E) t₀ t₁ → ℝ) : ℝ) := by
    have hH : HolderWith (nnHolderNorm α (f_u : slab (E := E) t₀ t₁ → ℝ)) α
        (f_v : slab (E := E) s t₁ → ℝ) := by
      have hfn : (f_v : slab (E := E) s t₁ → ℝ) =
          (f_u : slab (E := E) t₀ t₁ → ℝ) ∘ inclusion (slab_subset_slab ht₀s le_rfl) :=
        funext fun q ↦ by rw [hfv_eq, HolderSpace.compLipschitzL_apply]; rfl
      rw [hfn]
      have hc := f_u.holderWith.comp inc.holderWith
      rw [NNReal.one_rpow, mul_one, mul_one] at hc
      exact hc
    exact NNReal.coe_le_coe.2 hH.nnholderNorm_le
  have hexp1 := norm_compHolder₂_mul_le_explicit (valueHolderL hα χ) f_v
  have hχ_bcf : ‖(valueHolderL hα χ).toBoundedContinuousFunction‖ ≤ 1 := by
    rw [show (valueHolderL hα χ).toBoundedContinuousFunction = valueL χ by ext q; simp, hχ_def]
    exact norm_valueL_temporalHermiteCutoff_le hα hst₁ hσ₀
  have hχ_semi : (nnHolderNorm α (valueHolderL hα χ : slab (E := E) s t₁ → ℝ) : ℝ) ≤
      3 / 2 * σ ^ (-(α : ℝ) / 2) := by
    rw [hχ_def]
    exact nnHolderNorm_valueHolderL_temporalHermiteCutoff_le (E := E) hα hst₁ hσ₀
  have hfu_def : ‖f_u‖ = ‖f_u.toBoundedContinuousFunction‖ +
      (nnHolderNorm α (f_u : slab (E := E) t₀ t₁ → ℝ) : ℝ) := by
    rw [HolderSpace.norm_def, HolderSpace.coe_toBoundedContinuousFunction]
  have hp1 : ‖(valueHolderL hα χ).toBoundedContinuousFunction‖ *
      (‖f_v.toBoundedContinuousFunction‖ +
        (nnHolderNorm α (f_v : slab (E := E) s t₁ → ℝ) : ℝ)) ≤ ‖f_u‖ :=
    (mul_le_mul hχ_bcf (add_le_add hfv_sup_le hfv_semi_le) (by positivity) zero_le_one).trans_eq
      (by rw [one_mul, hfu_def])
  have hp2 : ‖f_v.toBoundedContinuousFunction‖ *
      (nnHolderNorm α (valueHolderL hα χ : slab (E := E) s t₁ → ℝ) : ℝ) ≤
      3 / 2 * (σ ^ (-(α : ℝ) / 2) * ‖f_u.toBoundedContinuousFunction‖) :=
    (mul_le_mul hfv_sup_le hχ_semi (NNReal.coe_nonneg _) (norm_nonneg _)).trans_eq (by ring)
  have hsemi_le : (nnHolderNorm α (f_u : slab (E := E) t₀ t₁ → ℝ) : ℝ) ≤ ‖f_u‖ := by
    rw [hfu_def]
    exact le_add_of_nonneg_left (norm_nonneg _)
  have hbar3 : 3 / 2 * (σ ^ (-(α : ℝ) / 2) * ‖f_u.toBoundedContinuousFunction‖) ≤
      9 / 2 * ‖f_u‖ + 3 / 2 * C₃ * σ ^ (-(1 + (α : ℝ) / 2)) * M₀ := by
    calc 3 / 2 * (σ ^ (-(α : ℝ) / 2) * ‖f_u.toBoundedContinuousFunction‖)
        ≤ 3 / 2 * (3 * (nnHolderNorm α (f_u : slab (E := E) t₀ t₁ → ℝ) : ℝ) +
            C₃ * σ ^ (-(1 + (α : ℝ) / 2)) * M₀) :=
          mul_le_mul_of_nonneg_left hbar (by positivity)
      _ ≤ 3 / 2 * (3 * ‖f_u‖ + C₃ * σ ^ (-(1 + (α : ℝ) / 2)) * M₀) := by gcongr
      _ = 9 / 2 * ‖f_u‖ + 3 / 2 * C₃ * σ ^ (-(1 + (α : ℝ) / 2)) * M₀ := by ring
  calc ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (valueHolderL hα χ) f_v‖
      ≤ ‖(valueHolderL hα χ).toBoundedContinuousFunction‖ *
          (‖f_v.toBoundedContinuousFunction‖ +
            (nnHolderNorm α (f_v : slab (E := E) s t₁ → ℝ) : ℝ)) +
          ‖f_v.toBoundedContinuousFunction‖ *
            (nnHolderNorm α (valueHolderL hα χ : slab (E := E) s t₁ → ℝ) : ℝ) := by
        refine hexp1.trans_eq ?_; ring
    _ ≤ ‖f_u‖ + (9 / 2 * ‖f_u‖ + 3 / 2 * C₃ * σ ^ (-(1 + (α : ℝ) / 2)) * M₀) :=
        add_le_add hp1 (hp2.trans hbar3)
    _ = 11 / 2 * ‖f_u‖ + 3 / 2 * C₃ * σ ^ (-(1 + (α : ℝ) / 2)) * M₀ := by ring

private lemma norm_timeDeriv_cutoff_mul_value_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s t₁ σ C₁ M₀ : ℝ} {hst₁ : s < t₁}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hC₁ : 0 < C₁) (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (hM₀ : 0 ≤ M₀)
    (v : ParabolicC2HolderSpace α E ℝ hst₁)
    (hv_val_le : ‖valueL v‖ ≤ M₀) :
    C₁ * ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂
        (timeDerivL (temporalHermiteCutoff (E := E) hα₁.le hst₁ hσ₀))
        (valueHolderL hα₁.le v)‖ ≤
      15 / 2 * C₁ * σ ^ (-(1 + (α : ℝ) / 2)) * M₀ + 1 / 2 * ‖v‖ +
        (6 * C₁) ^ ((1 - (α : ℝ))⁻¹) * σ ^ (-((2 + (α : ℝ)) / (1 - (α : ℝ)))) * M₀ := by
  have hα_pos : (0 : ℝ) < α := by exact_mod_cast hα₀
  have hα_lt : (α : ℝ) < 1 := by exact_mod_cast hα₁
  have h1α_pos : 0 < 1 - (α : ℝ) := sub_pos.2 hα_lt
  obtain ⟨χ, hχ_def⟩ : ∃ χ, χ = temporalHermiteCutoff (E := E) hα₁.le hst₁ hσ₀ := ⟨_, rfl⟩
  rw [← hχ_def]
  have hexp2 := norm_compHolder₂_mul_le_explicit (timeDerivL χ) (valueHolderL hα₁.le v)
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℝ, A₀ = ‖(timeDerivL χ).toBoundedContinuousFunction‖ := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = ‖(valueHolderL hα₁.le v).toBoundedContinuousFunction‖ :=
    ⟨_, rfl⟩
  obtain ⟨H₁, hH₁⟩ : ∃ H₁ : ℝ, H₁ = (nnHolderNorm α (timeDerivL χ : slab (E := E) s t₁ → ℝ) : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨H₂, hH₂⟩ : ∃ H₂ : ℝ,
      H₂ = (nnHolderNorm α (valueHolderL hα₁.le v : slab (E := E) s t₁ → ℝ) : ℝ) := ⟨_, rfl⟩
  have hB₀_nn : 0 ≤ B₀ := hB₀ ▸ norm_nonneg _
  have hH₁_nn : 0 ≤ H₁ := hH₁ ▸ NNReal.coe_nonneg _
  have hH₂_nn : 0 ≤ H₂ := hH₂ ▸ NNReal.coe_nonneg _
  rw [← hA₀, ← hB₀, ← hH₁, ← hH₂] at hexp2
  have hdt_sup : A₀ ≤ 3 / 2 * σ⁻¹ := by
    rw [hA₀, hχ_def]
    exact norm_timeDerivL_temporalHermiteCutoff_le (E := E) hα₁.le hst₁ hσ₀
  have hdt_semi : H₁ ≤ 6 * σ ^ (-(1 + (α : ℝ) / 2)) := by
    rw [hH₁, hχ_def]
    exact nnHolderNorm_timeDerivL_temporalHermiteCutoff_le (E := E) hα₁.le hst₁ hσ₀
  have hv_bcf : B₀ ≤ M₀ := by
    rw [hB₀, show (valueHolderL hα₁.le v).toBoundedContinuousFunction = valueL v by ext q; simp]
    exact hv_val_le
  have hv_semi : H₂ ≤ 2 * M₀ ^ (1 - (α : ℝ)) * ‖v‖ ^ (α : ℝ) := by
    rw [hH₂]
    exact (nnHolderNorm_valueHolderL_le_interpolate hα₁.le v).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hv_val_le h1α_pos.le)
          zero_le_two) (by positivity))
  have hσ_inv_le_mid : σ⁻¹ ≤ σ ^ (-(1 + (α : ℝ) / 2)) :=
    Real.rpow_neg_one σ ▸ Real.rpow_le_rpow_of_exponent_ge hσ₀ hσ₁ (by linarith)
  have hσ_inv_le_2α : σ⁻¹ ≤ σ ^ (-(2 + (α : ℝ))) :=
    Real.rpow_neg_one σ ▸ Real.rpow_le_rpow_of_exponent_ge hσ₀ hσ₁ (by linarith)
  have h1 : A₀ * B₀ ≤ 3 / 2 * σ ^ (-(1 + (α : ℝ) / 2)) * M₀ := by
    calc A₀ * B₀ ≤ (3 / 2 * σ⁻¹) * M₀ := mul_le_mul hdt_sup hv_bcf hB₀_nn (by positivity)
      _ ≤ (3 / 2 * σ ^ (-(1 + (α : ℝ) / 2))) * M₀ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hσ_inv_le_mid (by positivity)) hM₀
      _ = 3 / 2 * σ ^ (-(1 + (α : ℝ) / 2)) * M₀ := by ring
  have h2 : B₀ * H₁ ≤ 6 * σ ^ (-(1 + (α : ℝ) / 2)) * M₀ :=
    (mul_le_mul hv_bcf hdt_semi hH₁_nn hM₀).trans_eq (by ring)
  have hp_a : A₀ * B₀ + B₀ * H₁ ≤ 15 / 2 * σ ^ (-(1 + (α : ℝ) / 2)) * M₀ :=
    (add_le_add h1 h2).trans_eq (by ring)
  have hp_b : C₁ * (A₀ * H₂) ≤
      1 / 2 * ‖v‖ + (6 * C₁) ^ ((1 - (α : ℝ))⁻¹) *
        σ ^ (-((2 + (α : ℝ)) / (1 - (α : ℝ)))) * M₀ := by
    let γ : ℝ := (2 + (α : ℝ)) / (1 - (α : ℝ))
    let K₀ : ℝ := σ ^ (-γ) * M₀
    have hpow_id : σ ^ (-(2 + (α : ℝ))) * M₀ ^ (1 - (α : ℝ)) = K₀ ^ (1 - (α : ℝ)) := by
      dsimp [K₀, γ]; rw [Real.mul_rpow (by positivity) hM₀, ← Real.rpow_mul hσ₀.le]
      congr 2; have := h1α_pos.ne'; field_simp
    have hstep1 : C₁ * (A₀ * H₂) ≤ 3 * C₁ * K₀ ^ (1 - (α : ℝ)) * ‖v‖ ^ (α : ℝ) := by
      calc C₁ * (A₀ * H₂)
          ≤ C₁ * ((3 / 2 * σ⁻¹) * (2 * M₀ ^ (1 - (α : ℝ)) * ‖v‖ ^ (α : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hdt_sup hv_semi hH₂_nn (by positivity)) hC₁.le
        _ ≤ C₁ * ((3 / 2 * σ ^ (-(2 + (α : ℝ)))) *
            (2 * M₀ ^ (1 - (α : ℝ)) * ‖v‖ ^ (α : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hσ_inv_le_2α (by positivity)) (by positivity)) hC₁.le
        _ = 3 * C₁ * K₀ ^ (1 - (α : ℝ)) * ‖v‖ ^ (α : ℝ) := by rw [← hpow_id]; ring
    have hyoung := young_mul_rpow_le hα₀ hα₁ (by positivity : 0 < 3 * C₁) (norm_nonneg v)
      (by positivity : 0 ≤ K₀)
    rw [show 2 * (3 * C₁) = 6 * C₁ by ring] at hyoung
    exact (hstep1.trans hyoung).trans_eq (by dsimp [K₀, γ]; ring)
  calc C₁ * ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (timeDerivL χ) (valueHolderL hα₁.le v)‖
      ≤ C₁ * (A₀ * B₀ + (A₀ * H₂ + B₀ * H₁)) := mul_le_mul_of_nonneg_left hexp2 hC₁.le
    _ = C₁ * (A₀ * B₀ + B₀ * H₁) + C₁ * (A₀ * H₂) := by ring
    _ ≤ C₁ * (15 / 2 * σ ^ (-(1 + (α : ℝ) / 2)) * M₀) +
        (1 / 2 * ‖v‖ + (6 * C₁) ^ ((1 - (α : ℝ))⁻¹) *
          σ ^ (-((2 + (α : ℝ)) / (1 - (α : ℝ)))) * M₀) :=
      add_le_add (mul_le_mul_of_nonneg_left hp_a hC₁.le) hp_b
    _ = 15 / 2 * C₁ * σ ^ (-(1 + (α : ℝ) / 2)) * M₀ + 1 / 2 * ‖v‖ +
        (6 * C₁) ^ ((1 - (α : ℝ))⁻¹) * σ ^ (-((2 + (α : ℝ)) / (1 - (α : ℝ)))) * M₀ := by ring

private lemma rpow_le_rpow_gamma {σ : ℝ} (hα₁ : α < 1) (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) :
    (1 : ℝ) ≤ σ ^ (-((2 + (α : ℝ)) / (1 - (α : ℝ)))) ∧
      σ ^ (-(1 + (α : ℝ) / 2)) ≤ σ ^ (-((2 + (α : ℝ)) / (1 - (α : ℝ)))) := by
  have hα_lt : (α : ℝ) < 1 := by exact_mod_cast hα₁
  have h1α_pos : 0 < 1 - (α : ℝ) := sub_pos.2 hα_lt
  let γ : ℝ := (2 + (α : ℝ)) / (1 - (α : ℝ))
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  refine ⟨by simpa using Real.rpow_le_rpow_of_exponent_ge hσ₀ hσ₁ (neg_nonpos.2 hγ_pos.le),
    Real.rpow_le_rpow_of_exponent_ge hσ₀ hσ₁ ?_⟩
  have hα_nn : (0 : ℝ) ≤ α := α.coe_nonneg
  rw [neg_le_neg_iff, le_div_iff₀ h1α_pos]
  have hid : (2 + (α : ℝ)) - (1 + (α : ℝ) / 2) * (1 - (α : ℝ)) =
      1 + 3 / 2 * (α : ℝ) + 1 / 2 * (α : ℝ) ^ 2 := by ring
  have hnn : 0 ≤ 1 + 3 / 2 * (α : ℝ) + 1 / 2 * (α : ℝ) ^ 2 := by positivity
  linarith

end CutoffProductEstimates

/-! ### Positive-time interior Schauder smoothing -/

section InteriorSmoothingStep

variable {α : ℝ≥0} {ι : Type*} [Fintype ι] [DecidableEq ι]

private def barrierConst (n Lam K : ℝ) : ℝ :=
  Real.exp K * ((4 * n * Lam + 4 * √n * K) + 2 * (1 + 2 * n * Lam + 2 * √n * K + 2 * K))

private lemma barrierConst_nonneg {n Lam K : ℝ} (hnLam : 0 ≤ n * Lam) (hK : 0 ≤ K) :
    0 ≤ barrierConst n Lam K := by
  refine mul_nonneg (Real.exp_pos K).le ?_
  linarith [mul_nonneg (Real.sqrt_nonneg n) hK]

private lemma smoothing_sub_slab_step
    {t₀ t₁ s r lam Lam K C₁ : ℝ} {ht : t₀ < t₁} {hst₁ : s < t₁} {hrt₁ : r < t₁}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hK : 0 ≤ K) (hC₁ : 0 < C₁)
    (ht₀s : t₀ ≤ s) (hsr : s < r) (hr_sub : r - s ≤ 1)
    (hunabs : ∀ (a_s : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) s t₁) ℝ)
      (b_s : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) s t₁) ℝ)
      (c_s : HolderSpace α (slab (E := EuclideanSpace ℝ ι) s t₁) ℝ),
      IsUniformlyParabolic a_s lam Lam →
      (∀ i j, ‖a_s i j‖ ≤ K) → (∀ i, ‖b_s i‖ ≤ K) → ‖c_s‖ ≤ K →
      ∀ w : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hst₁,
        ‖w‖ ≤ C₁ * (‖euclideanParabolicOperatorL hα₁.le a_s b_s c_s w‖ +
          ‖spatialTraceL ⟨s, left_mem_Icc.2 hst₁.le⟩ w‖ + ‖valueL w‖))
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    (ha : IsUniformlyParabolic a lam Lam)
    (haK : ∀ i j, ‖a i j‖ ≤ K) (hbK : ∀ i, ‖b i‖ ≤ K) (hcK : ‖c‖ ≤ K)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht) :
    ‖restrictL (ht₀s.trans hsr.le) le_rfl hrt₁ u‖ ≤
      1 / 2 * ‖restrictL ht₀s le_rfl hst₁ u‖ +
      11 / 2 * C₁ * ‖euclideanParabolicOperatorL hα₁.le a b c u‖ +
      (C₁ * (3 / 2 * barrierConst (Fintype.card ι) Lam K + 15 / 2 + 1) +
        (6 * C₁) ^ ((1 - (α : ℝ))⁻¹)) *
        ‖valueL u‖ * (r - s) ^ (-((2 + (α : ℝ)) / (1 - (α : ℝ)))) := by
  let n : ℝ := Fintype.card ι
  let C₃ : ℝ := barrierConst n Lam K
  let C₄ : ℝ := (6 * C₁) ^ ((1 - (α : ℝ))⁻¹)
  let γ : ℝ := (2 + (α : ℝ)) / (1 - (α : ℝ))
  have hC₃_nn : 0 ≤ C₃ := barrierConst_nonneg (ha.card_mul_Lam_nonneg ht.le) hK
  have hσ₀ : 0 < r - s := sub_pos.2 hsr
  have hσt : r - s ≤ t₁ - t₀ := by linarith
  obtain ⟨v, hv_def⟩ : ∃ v, v = restrictL ht₀s le_rfl hst₁ u := ⟨_, rfl⟩
  obtain ⟨w, hw_def⟩ : ∃ w, w = (ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα₁.le
      (temporalHermiteCutoff (E := EuclideanSpace ℝ ι) hα₁.le hst₁ hσ₀) v := ⟨_, rfl⟩
  have hrest_eq : restrictL hsr.le le_rfl hrt₁ w = restrictL (ht₀s.trans hsr.le) le_rfl hrt₁ u := by
    ext p
    have hp_time : s + (r - s) ≤ (inclusion (slab_subset_slab hsr.le le_rfl) p :
        ParabolicSpaceTime (EuclideanSpace ℝ ι)).time := by
      have hp_r : r ≤ (p : ParabolicSpaceTime (EuclideanSpace ℝ ι)).time :=
          (mem_slab.1 p.property).1
      linarith
    rw [hw_def, hv_def, restrictL_apply, ContinuousLinearMap.compParabolicC2Holder₂_apply,
      temporalHermiteCutoff_eq_one_of_add_le hα₁.le hst₁ hσ₀ hp_time,
      ContinuousLinearMap.mul_apply', one_mul,
      ← restrictL_apply (ha := hsr.le) (hb := le_rfl) (hab' := hrt₁), restrictL_restrictL]
  have hu_r_le_w : ‖restrictL (ht₀s.trans hsr.le) le_rfl hrt₁ u‖ ≤ ‖w‖ := by
    rw [← hrest_eq]
    have h := norm_restrictL_le hsr.le le_rfl hrt₁ w
    rw [norm_eq, norm_eq w] at h ⊢
    exact h
  let inc := LipschitzWith.inclusion
    (slab_subset_slab (E := EuclideanSpace ℝ ι) ht₀s (le_rfl : t₁ ≤ t₁))
  let a_s : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) s t₁) ℝ :=
    fun i j ↦ HolderSpace.compLipschitzL _ inc (a i j)
  let b_s : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) s t₁) ℝ :=
    fun i ↦ HolderSpace.compLipschitzL _ inc (b i)
  let c_s : HolderSpace α (slab (E := EuclideanSpace ℝ ι) s t₁) ℝ :=
    HolderSpace.compLipschitzL _ inc c
  have hinc_le {f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ} (hf : ‖f‖ ≤ K) :
      ‖HolderSpace.compLipschitzL _ inc f‖ ≤ K :=
    ((HolderSpace.compLipschitzL _ inc).le_of_opNorm_le
      (HolderSpace.norm_compLipschitzL_le_one inc) f).trans ((one_mul _).trans_le hf)
  have htr_zero : spatialTraceL ⟨s, left_mem_Icc.2 hst₁.le⟩ w = 0 := by
    rw [hw_def, spatialTrace_compParabolicC2Holder₂_mul, spatialTrace_temporalHermiteCutoff_left,
      map_zero, _root_.zero_apply]
  have hw_unabs : ‖w‖ ≤ C₁ * (‖euclideanParabolicOperatorL hα₁.le a_s b_s c_s w‖ + ‖valueL w‖) := by
    have h := hunabs a_s b_s c_s (ha.compLipschitz_slab ht₀s le_rfl)
      (fun i j ↦ hinc_le (haK i j)) (fun i ↦ hinc_le (hbK i)) (hinc_le hcK) w
    rwa [htr_zero, norm_zero, add_zero] at h
  have hv_val_le : ‖valueL v‖ ≤ ‖valueL u‖ :=
    (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun q ↦ by
      rw [hv_def]
      simpa using (valueL u).norm_coe_le_norm (inclusion (slab_subset_slab ht₀s le_rfl) q)
  have hw_val_le : ‖valueL w‖ ≤ ‖valueL u‖ :=
    (hw_def ▸ norm_valueL_compParabolicC2Holder₂_mul_le_of_mem_Icc hα₁.le
      (temporalHermiteCutoff_mem_Icc hα₁.le hst₁ hσ₀) v).trans hv_val_le
  have hop_w_eq := euclideanParabolicOperatorL_temporalHermiteCutoff_mul hα₁.le hσ₀ a_s b_s c_s v w
    (fun q ↦ by rw [hw_def, ContinuousLinearMap.compParabolicC2Holder₂_apply,
      ContinuousLinearMap.mul_apply'])
  have hop_w_le : ‖euclideanParabolicOperatorL hα₁.le a_s b_s c_s w‖ ≤
      ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂
        (valueHolderL hα₁.le (temporalHermiteCutoff (E := EuclideanSpace ℝ ι) hα₁.le hst₁ hσ₀))
        (euclideanParabolicOperatorL hα₁.le a_s b_s c_s v)‖ +
      ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂
        (timeDerivL (temporalHermiteCutoff (E := EuclideanSpace ℝ ι) hα₁.le hst₁ hσ₀))
        (valueHolderL hα₁.le v)‖ := by
    rw [hop_w_eq]; exact norm_add_le _ _
  have hterm1 := norm_cutoff_mul_rhs_le hst₁ hα₁.le ht₀s hσ₀
    (euclideanParabolicOperatorL hα₁.le a b c u)
    (euclideanParabolicOperatorL hα₁.le a_s b_s c_s v)
    (by rw [hv_def]; exact euclideanParabolicOperatorL_restrictL hα₁.le ht₀s le_rfl hst₁ u)
    (rpow_neg_mul_norm_euclideanParabolicOperatorL_le hα₁ hσ₀ hr_sub hσt hK ha hbK hcK u)
  have hterm2 := norm_timeDeriv_cutoff_mul_value_le hα₀ hα₁ hC₁ hσ₀ hr_sub (norm_nonneg _) v
    hv_val_le
  obtain ⟨h1_le_σγ, hmid_le_σγ⟩ := rpow_le_rpow_gamma hα₁ hσ₀ hr_sub
  have h1M := mul_le_mul_of_nonneg_right h1_le_σγ (norm_nonneg (valueL u))
  rw [one_mul] at h1M
  have hmidM := mul_le_mul_of_nonneg_right hmid_le_σγ (norm_nonneg (valueL u))
  have hv_norm : ‖v‖ = ‖restrictL ht₀s le_rfl hst₁ u‖ := congrArg norm hv_def
  rw [hv_norm] at hterm2
  have hw_step1 : ‖w‖ ≤ C₁ * (11 / 2 * ‖euclideanParabolicOperatorL hα₁.le a b c u‖ +
      3 / 2 * C₃ * (r - s) ^ (-(1 + (α : ℝ) / 2)) * ‖valueL u‖) +
      (15 / 2 * C₁ * (r - s) ^ (-(1 + (α : ℝ) / 2)) * ‖valueL u‖ +
        1 / 2 * ‖restrictL ht₀s le_rfl hst₁ u‖ +
        C₄ * (r - s) ^ (-γ) * ‖valueL u‖) + C₁ * ‖valueL u‖ := by
    calc ‖w‖
        ≤ C₁ * (‖euclideanParabolicOperatorL hα₁.le a_s b_s c_s w‖ + ‖valueL w‖) := hw_unabs
      _ ≤ C₁ * ((‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂
            (valueHolderL hα₁.le (temporalHermiteCutoff (E := EuclideanSpace ℝ ι) hα₁.le hst₁ hσ₀))
            (euclideanParabolicOperatorL hα₁.le a_s b_s c_s v)‖ +
          ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂
            (timeDerivL (temporalHermiteCutoff (E := EuclideanSpace ℝ ι) hα₁.le hst₁ hσ₀))
            (valueHolderL hα₁.le v)‖) + ‖valueL u‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hop_w_le hw_val_le) hC₁.le
      _ = C₁ * ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂
            (valueHolderL hα₁.le (temporalHermiteCutoff (E := EuclideanSpace ℝ ι) hα₁.le hst₁ hσ₀))
            (euclideanParabolicOperatorL hα₁.le a_s b_s c_s v)‖ +
          C₁ * ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂
            (timeDerivL (temporalHermiteCutoff (E := EuclideanSpace ℝ ι) hα₁.le hst₁ hσ₀))
            (valueHolderL hα₁.le v)‖ + C₁ * ‖valueL u‖ := by ring
      _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hterm1 hC₁.le) hterm2) le_rfl
  have hm1 := mul_le_mul_of_nonneg_left hmidM (by positivity : 0 ≤ C₁ * (3 / 2 * C₃))
  have hm2 := mul_le_mul_of_nonneg_left hmidM (by positivity : 0 ≤ 15 / 2 * C₁)
  have hm3 := mul_le_mul_of_nonneg_left h1M hC₁.le
  calc ‖restrictL (ht₀s.trans hsr.le) le_rfl hrt₁ u‖
      ≤ ‖w‖ := hu_r_le_w
    _ ≤ _ := hw_step1
    _ = 1 / 2 * ‖restrictL ht₀s le_rfl hst₁ u‖ +
        11 / 2 * C₁ * ‖euclideanParabolicOperatorL hα₁.le a b c u‖ +
        ((C₁ * (3 / 2 * C₃)) * ((r - s) ^ (-(1 + (α : ℝ) / 2)) * ‖valueL u‖) +
          (15 / 2 * C₁) * ((r - s) ^ (-(1 + (α : ℝ) / 2)) * ‖valueL u‖) +
          C₁ * ‖valueL u‖ + C₄ * ((r - s) ^ (-γ) * ‖valueL u‖)) := by ring
    _ ≤ 1 / 2 * ‖restrictL ht₀s le_rfl hst₁ u‖ +
        11 / 2 * C₁ * ‖euclideanParabolicOperatorL hα₁.le a b c u‖ +
        ((C₁ * (3 / 2 * C₃)) * ((r - s) ^ (-γ) * ‖valueL u‖) +
          (15 / 2 * C₁) * ((r - s) ^ (-γ) * ‖valueL u‖) +
          C₁ * ((r - s) ^ (-γ) * ‖valueL u‖) + C₄ * ((r - s) ^ (-γ) * ‖valueL u‖)) :=
      add_le_add le_rfl (add_le_add (add_le_add (add_le_add hm1 hm2) hm3) le_rfl)
    _ = _ := by dsimp [C₃, C₄, γ, n]; ring

/-- **Positive-time variable-coefficient interior Schauder smoothing.** For `0 < α < 1`, `0 < lam`,
`Lam`, and `K ≥ 0`, there exists `C > 0` depending only on `(ι, α, lam, Lam, K)` such that whenever
`t₀ < t₀ + τ < t₁` with `τ ≤ 1`, `IsUniformlyParabolic a lam Lam`, `‖a i j‖ ≤ K`, `‖b i‖ ≤ K`,
`‖c‖ ≤ K`, and `u ∈ ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht`, the restricted norm on
`[t₀ + τ, t₁]` satisfies
`‖restrictL ... u‖ ≤ C * (‖euclideanParabolicOperatorL hα₁.le a b c u‖ +
  τ ^ (-((2 + α) / (1 - α))) * ‖valueL u‖)`, with no dependence on `‖spatialTraceL ⟨t₀, _⟩ u‖`. -/
theorem exists_norm_restrictL_le_euclideanParabolicOperatorL_add_rpow_mul_norm_valueL
    (hα₀ : 0 < α) (hα₁ : α < 1) {lam Lam K : ℝ} (hlam : 0 < lam) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t₀ τ t₁ : ℝ} (hτ₀ : 0 < τ), τ ≤ 1 → ∀ (hτt₁ : t₀ + τ < t₁)
      {ht : t₀ < t₁}
      (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
      (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
      (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ),
      IsUniformlyParabolic a lam Lam →
      (∀ i j, ‖a i j‖ ≤ K) →
      (∀ i, ‖b i‖ ≤ K) →
      ‖c‖ ≤ K →
      ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht,
        ‖restrictL (le_add_of_nonneg_right hτ₀.le) le_rfl hτt₁ u‖ ≤
          C * (‖euclideanParabolicOperatorL hα₁.le a b c u‖ +
            τ ^ (-((2 + (α : ℝ)) / (1 - (α : ℝ)))) * ‖valueL u‖) := by
  have hα_lt : (α : ℝ) < 1 := by exact_mod_cast hα₁
  have h1α_pos : 0 < 1 - (α : ℝ) := sub_pos.2 hα_lt
  let γ : ℝ := (2 + (α : ℝ)) / (1 - (α : ℝ))
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  obtain ⟨C₁, hC₁_pos, hunabs⟩ :=
    open PaperLib.Analysis.ParabolicCauchyRegularity in
    exists_norm_le_euclideanParabolicOperatorL_add_norm_valueL_global
      (ι := ι) hα₀ hα₁ (Lam := Lam) hlam hK
  obtain ⟨C_abs, hC_abs_pos, habs_iter⟩ :=
    exists_apply_add_le_mul_add_mul_rpow_neg (δ := 1 / 2) (γ := γ)
      (by norm_num) (by norm_num) hγ_pos
  let n : ℝ := Fintype.card ι
  let C₃ : ℝ := barrierConst n Lam K
  let C₄ : ℝ := (6 * C₁) ^ ((1 - (α : ℝ))⁻¹)
  let C₅ : ℝ := C₁ * (3 / 2 * C₃ + 15 / 2 + 1) + C₄
  let C_tot : ℝ := C_abs * max (11 / 2 * C₁) (max C₅ 1)
  have hC_tot_pos : 0 < C_tot :=
    mul_pos hC_abs_pos (lt_max_of_lt_right (lt_max_of_lt_right zero_lt_one))
  refine ⟨C_tot, hC_tot_pos, fun {t₀ τ t₁} hτ₀ hτ₁ hτt₁ {ht} a b c ha haK hbK hcK u ↦ ?_⟩
  have hC₃_nn : 0 ≤ C₃ := barrierConst_nonneg (ha.card_mul_Lam_nonneg ht.le) hK
  have hC₅_nn : 0 ≤ C₅ := by dsimp [C₅, C₄]; positivity
  have hΦ_bdd : ∃ M : ℝ, ∀ s ∈ Icc t₀ (t₀ + τ), subSlabJetNorm hτt₁ u s ≤ M :=
    ⟨‖u‖, fun s _ ↦ by
      have h := norm_restrictL_le (le_max_left t₀ (min s (t₀ + τ))) le_rfl
        (max_lt ht ((min_le_right s (t₀ + τ)).trans_lt hτt₁)) u
      dsimp [subSlabJetNorm]
      rw [norm_eq, norm_eq u] at h ⊢
      exact h⟩
  have hΦ_step : ∀ s r, t₀ ≤ s → s < r → r ≤ t₀ + τ →
      subSlabJetNorm hτt₁ u r ≤
        (1 / 2) * subSlabJetNorm hτt₁ u s +
          (11 / 2 * C₁ * ‖euclideanParabolicOperatorL hα₁.le a b c u‖) +
          (C₅ * ‖valueL u‖) * (r - s) ^ (-γ) := by
    intro s r hs₀ hsr hr_tau
    have hst₁ : s < t₁ := by linarith
    have hrt₁ : r < t₁ := by linarith
    have hstep := smoothing_sub_slab_step (hst₁ := hst₁) (hrt₁ := hrt₁)
      hα₀ hα₁ hK hC₁_pos hs₀ hsr (by linarith [hτ₁])
      (fun a_s b_s c_s ha_s ha_sK hb_sK hc_sK w ↦
        hunabs hst₁ a_s b_s c_s ha_s ha_sK hb_sK hc_sK w) ha haK hbK hcK u
    rw [subSlabJetNorm_eq hτt₁ (hs₀.trans hsr.le) hr_tau hrt₁ u,
      subSlabJetNorm_eq hτt₁ hs₀ (hsr.le.trans hr_tau) hst₁ u]
    exact hstep
  have hiter := habs_iter hτ₀ (by positivity) (mul_nonneg hC₅_nn (norm_nonneg _)) hΦ_bdd hΦ_step
  have heq_tau := subSlabJetNorm_eq hτt₁ (le_add_of_nonneg_right hτ₀.le) le_rfl hτt₁ u
  set D := max (11 / 2 * C₁) (max C₅ 1)
  have hinner : 11 / 2 * C₁ * ‖euclideanParabolicOperatorL hα₁.le a b c u‖ +
      C₅ * ‖valueL u‖ * τ ^ (-γ) ≤
      D * (‖euclideanParabolicOperatorL hα₁.le a b c u‖ + τ ^ (-γ) * ‖valueL u‖) := by
    rw [mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) ?_
    rw [show C₅ * ‖valueL u‖ * τ ^ (-γ) = C₅ * (τ ^ (-γ) * ‖valueL u‖) by ring]
    exact mul_le_mul_of_nonneg_right ((le_max_left C₅ 1).trans (le_max_right _ _)) (by positivity)
  have hmul_D := (mul_le_mul_of_nonneg_left hinner hC_abs_pos.le).trans_eq
    (by dsimp [C_tot, γ]; ring :
      C_abs * (D * (‖euclideanParabolicOperatorL hα₁.le a b c u‖ + τ ^ (-γ) * ‖valueL u‖)) =
        C_tot * (‖euclideanParabolicOperatorL hα₁.le a b c u‖ +
          τ ^ (-((2 + (α : ℝ)) / (1 - (α : ℝ)))) * ‖valueL u‖))
  exact heq_tau.symm.trans_le (hiter.trans hmul_D)

/-- Non-vacuity witness on nontrivial Euclidean space `EuclideanSpace ℝ ι` (`[Nontrivial ι]`): for
any `0 < α < 1` and any `0 < τ ≤ 1` with `0 + τ < 2`, the Laplacian (`a = 1`, `b = 0`, `c = 0`) on
`ℝⁿ × [0, 2]` satisfies all hypotheses of
`exists_norm_restrictL_le_euclideanParabolicOperatorL_add_rpow_mul_norm_valueL` with
`(lam, Lam, K) = (1, 1, 1)`, across distinct spatial points `x ≠ y` in `EuclideanSpace ℝ ι`. -/
theorem exists_nontrivial_interior_smoothing_witness [Nontrivial ι]
    (hα₀ : 0 < α) (hα₁ : α < 1) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) (hτ2 : 0 + τ < 2) :
    ∃ (x y : EuclideanSpace ℝ ι) (C : ℝ)
      (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 2) ℝ)
      (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ zero_lt_two),
      x ≠ y ∧
      0 < C ∧
      IsUniformlyParabolic a 1 1 ∧
      (∀ i j, ‖a i j‖ ≤ 1) ∧
      u (slabMk x ⟨0, by norm_num⟩) = 1 ∧
      u (slabMk y ⟨2, by norm_num⟩) = 1 ∧
      euclideanParabolicOperatorL hα₁.le a 0 0 u = 0 ∧
      ‖restrictL (le_add_of_nonneg_right hτ₀.le) le_rfl hτ2 u‖ ≤
        C * (τ ^ (-((2 + (α : ℝ)) / (1 - (α : ℝ)))) * ‖valueL u‖) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have hxy : (EuclideanSpace.single i (1 : ℝ)) ≠ EuclideanSpace.single j (1 : ℝ) := by
    intro heq
    have h1 : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ ι) i =
        (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ ι) i := congrArg (fun v ↦ v i) heq
    simp [hij] at h1
  obtain ⟨C, hC_pos, hest⟩ :=
    exists_norm_restrictL_le_euclideanParabolicOperatorL_add_rpow_mul_norm_valueL
      (ι := ι) hα₀ hα₁ (lam := 1) (Lam := 1) (K := 1) one_pos zero_le_one
  let a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 2) ℝ :=
    fun i' j' ↦ HolderSpace.const ((1 : Matrix ι ι ℝ) i' j')
  obtain ⟨u, hu_def⟩ : ∃ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ zero_lt_two,
      u = const 1 := ⟨_, rfl⟩
  have ha_par : IsUniformlyParabolic a 1 1 := isUniformlyParabolic_one
  have ha_norm : ∀ i' j', ‖a i' j'‖ ≤ 1 := fun i' j' ↦ by
    refine (HolderSpace.norm_const_le _).trans ?_
    by_cases hij' : i' = j' <;> simp [Matrix.one_apply, hij']
  have hop_zero : euclideanParabolicOperatorL hα₁.le a 0 0 u = 0 := by rw [hu_def]; ext p; simp
  have hbound : ‖restrictL (le_add_of_nonneg_right hτ₀.le) le_rfl hτ2 u‖ ≤
      C * (τ ^ (-((2 + (α : ℝ)) / (1 - (α : ℝ)))) * ‖valueL u‖) := by
    have h := hest hτ₀ hτ₁ hτ2 (ht := zero_lt_two) a 0 0 ha_par ha_norm
      (fun _ ↦ by simp) (by simp) u
    rw [hop_zero, norm_zero, norm_eq] at h
    rw [norm_eq]
    linarith
  have hu0 : u (slabMk (EuclideanSpace.single i 1) ⟨0, by norm_num⟩) = 1 := by
    rw [hu_def, const_apply]
  have hu2 : u (slabMk (EuclideanSpace.single j 1) ⟨2, by norm_num⟩) = 1 := by
    rw [hu_def, const_apply]
  exact ⟨EuclideanSpace.single i 1, EuclideanSpace.single j 1, C, a, u, hxy, hC_pos, ha_par,
    ha_norm, hu0, hu2, hop_zero, hbound⟩

end InteriorSmoothingStep

end TauCeti.ParabolicC2HolderSpace
