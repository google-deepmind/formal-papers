module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

/-!
# Box Poincaré Inequality for Strongly Convex Potentials

This module establishes an unnormalized box Poincaré inequality on `[-L, L]^m` for strongly convex
potentials `V : EuclideanSpace ℝ (Fin m) → ℝ`. The proof proceeds directly from the
Prékopa–Leindler inequality restricted to the convex box `[-L, L]^m` via the Bobkov–Ledoux method
for `C^1` functions, followed by `ContDiffBump` mollification to cover all bounded differentiable
functions with bounded gradient.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open scoped Topology Convolution ContDiff RealInnerProductSpace
open Filter MeasureTheory

namespace MeasureTheory

private lemma exp_lower_cubic {u : ℝ} (hu : |u| ≤ 1) :
    1 + u + u ^ 2 / 2 - |u| ^ 3 ≤ Real.exp u := by
  have hb := Real.exp_bound hu (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb
  norm_num [Nat.factorial] at hb
  have hle : |u| ^ 3 * (2 / 9 : ℝ) ≤ |u| ^ 3 :=
    mul_le_of_le_one_right (pow_nonneg (abs_nonneg u) 3) (by norm_num)
  linarith [(abs_le.mp (hb.trans hle)).1]

private lemma exp_upper_quad {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have hb := Real.exp_bound (by rwa [abs_of_nonneg hu0] : |u| ≤ 1) (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb
  rw [abs_of_nonneg hu0] at hb
  norm_num [Nat.factorial] at hb
  have hle : u ^ 2 * (3 / 4 : ℝ) ≤ u ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg u) (by norm_num)
  linarith [(abs_le.mp (hb.trans hle)).2]

private lemma isCompact_box {m : ℕ} (L : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, x i ∈ Set.Icc (-L) L} := by
  have hpi : {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, x i ∈ Set.Icc (-L) L} =
      (EuclideanSpace.equiv (Fin m) ℝ) ⁻¹' Set.univ.pi (fun _ ↦ Set.Icc (-L) L) := by
    ext x; simp [Set.mem_Icc, Pi.le_def, forall_and]
  rw [hpi]
  exact (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

private lemma convex_box {m : ℕ} (L : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, x i ∈ Set.Icc (-L) L} :=
  fun _ hx _ hy _ _ ha hb hab i ↦ convex_Icc (-L) L (hx i) (hy i) ha hb hab

private lemma strongConvexOn_continuous {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    {V : EuclideanSpace ℝ (Fin m) → ℝ} (hV : StrongConvexOn Set.univ κ V) :
    Continuous V := by
  have hconv : ConvexOn ℝ Set.univ V := ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ by
    have h := hV.2 hx hy ha hb hab
    have hnn : 0 ≤ κ / 2 * a * b * ‖x - y‖ ^ 2 := by positivity
    simp only [smul_eq_mul] at h ⊢; linarith⟩
  exact continuousOn_univ.mp (hconv.continuousOn isOpen_univ)

private lemma prekopaLeindler_box_sq {m : ℕ} {L : ℝ}
    {g₁ g₂ g₃ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (hg₃ : Continuous g₃)
    (hnn₁ : ∀ x, 0 ≤ g₁ x) (hnn₂ : ∀ y, 0 ≤ g₂ y) (hnn₃ : ∀ z, 0 ≤ g₃ z)
    (hpw : ∀ x ∈ {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, x i ∈ Set.Icc (-L) L},
      ∀ y ∈ {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, x i ∈ Set.Icc (-L) L},
      (g₁ x) ^ (1 / 2 : ℝ) * (g₂ y) ^ (1 / 2 : ℝ) ≤ g₃ ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) :
    let B : Set (EuclideanSpace ℝ (Fin m)) := {x | ∀ i : Fin m, x i ∈ Set.Icc (-L) L}
    (∫ x in B, g₁ x) * (∫ y in B, g₂ y) ≤ (∫ z in B, g₃ z) ^ 2 := by
  intro B
  have hBc := isCompact_box (m := m) L
  have hBm := hBc.measurableSet
  have hBv := convex_box (m := m) L
  have hPL := ((TauCeti.hasPrekopaLeindler_volume (EuclideanSpace ℝ (Fin m))
      (θ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).restrict (by norm_num) (by norm_num)
      hBm hBv).lintegral (by norm_num) (by norm_num)
    (f := fun x ↦ ENNReal.ofReal (B.indicator g₁ x))
    (g := fun y ↦ ENNReal.ofReal (B.indicator g₂ y))
    (h := fun z ↦ ENNReal.ofReal (B.indicator g₃ z))
    ((hg₃.measurable.indicator hBm).ennreal_ofReal.aemeasurable)
    (fun x y ↦ by
      by_cases hx : x ∈ B
      · by_cases hy : y ∈ B
        · have hz : (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y ∈ B :=
            hBv hx hy (by norm_num) (by norm_num) (by norm_num)
          have hhalf : (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
          rw [hhalf] at hz ⊢
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Set.indicator_of_mem hz,
            ENNReal.ofReal_rpow_of_nonneg (hnn₁ x) (by norm_num : (0 : ℝ) ≤ 1 / 2),
            ENNReal.ofReal_rpow_of_nonneg (hnn₂ y) (by norm_num : (0 : ℝ) ≤ 1 / 2),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (hnn₁ x) (1 / 2 : ℝ))]
          exact ENNReal.ofReal_le_ofReal (hpw x hx y hy)
        · rw [Set.indicator_of_notMem hy, ENNReal.ofReal_zero,
            ENNReal.zero_rpow_of_pos (by norm_num), mul_zero]; exact zero_le
      · rw [Set.indicator_of_notMem hx, ENNReal.ofReal_zero,
          ENNReal.zero_rpow_of_pos (by norm_num), zero_mul]; exact zero_le)
  have hlint : ∀ (g : EuclideanSpace ℝ (Fin m) → ℝ), Continuous g → (∀ x, 0 ≤ g x) →
      ∫⁻ x in B, ENNReal.ofReal (B.indicator g x) = ENNReal.ofReal (∫ x in B, g x) := by
    intro g hg hgnn
    rw [setLIntegral_congr_fun hBm (fun x hx ↦ by rw [Set.indicator_of_mem hx])]
    exact (ofReal_integral_eq_lintegral_ofReal (hg.continuousOn.integrableOn_compact hBc)
      (Filter.Eventually.of_forall hgnn)).symm
  have hhalf : (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
  rw [hhalf, hlint g₁ hg₁ hnn₁, hlint g₂ hg₂ hnn₂, hlint g₃ hg₃ hnn₃] at hPL
  have hI1 : 0 ≤ ∫ x in B, g₁ x := setIntegral_nonneg hBm fun x _ ↦ hnn₁ x
  have hI2 : 0 ≤ ∫ y in B, g₂ y := setIntegral_nonneg hBm fun y _ ↦ hnn₂ y
  have hI3 : 0 ≤ ∫ z in B, g₃ z := setIntegral_nonneg hBm fun z _ ↦ hnn₃ z
  rw [ENNReal.ofReal_rpow_of_nonneg hI1 (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.ofReal_rpow_of_nonneg hI2 (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hI1 (1 / 2 : ℝ))] at hPL
  have hsq := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hI1 (1 / 2 : ℝ))
    (Real.rpow_nonneg hI2 (1 / 2 : ℝ)))
    ((ENNReal.ofReal_le_ofReal_iff hI3).mp hPL) 2
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hI1,
    ← Real.rpow_natCast, ← Real.rpow_mul hI2] at hsq
  norm_num at hsq; exact hsq

private lemma box_poincare_of_strongConvexOn_of_continuous_gradient {m : ℕ} {L κ : ℝ}
    (hκ : 0 < κ)
    {V : EuclideanSpace ℝ (Fin m) → ℝ} (hV : StrongConvexOn Set.univ κ V)
    {F : EuclideanSpace ℝ (Fin m) → ℝ} (hF : Differentiable ℝ F)
    (hgrad_cont : Continuous (gradient F)) :
    let B : Set (EuclideanSpace ℝ (Fin m)) := {x | ∀ i : Fin m, x i ∈ Set.Icc (-L) L}
    let w : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ Real.exp (-V x)
    let Z : ℝ := ∫ x in B, w x
    (∫ x in B, w x * F x ^ 2) * Z - (∫ x in B, w x * F x) ^ 2 ≤
      κ⁻¹ * (∫ x in B, w x * ‖gradient F x‖ ^ 2) * Z := by
  intro B w Z
  have hBc := isCompact_box (m := m) L
  have hBm := hBc.measurableSet
  have hBv := convex_box (m := m) L
  have hw_cont : Continuous w := Real.continuous_exp.comp (strongConvexOn_continuous hκ.le hV).neg
  have hF_cont : Continuous F := hF.continuous
  have hZ_nn : 0 ≤ Z := setIntegral_nonneg hBm fun _ _ ↦ (Real.exp_pos _).le
  rcases hBc.exists_bound_of_continuousOn hF_cont.continuousOn with ⟨C₁, hC₁⟩
  set M₁ : ℝ := max C₁ 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM₁ : ∀ x ∈ B, |F x| ≤ M₁ := fun x hx ↦ by
    rw [← Real.norm_eq_abs]; exact (hC₁ x hx).trans (le_max_left C₁ 1)
  rcases hBc.exists_bound_of_continuousOn hgrad_cont.continuousOn with ⟨C₂, hC₂⟩
  set M₂ : ℝ := max C₂ 0
  have hM₂ : ∀ x ∈ B, ‖gradient F x‖ ≤ M₂ := fun x hx ↦ (hC₂ x hx).trans (le_max_left C₂ 0)
  set m₁ : ℝ := ∫ x in B, w x * F x
  set m₂ : ℝ := ∫ x in B, w x * F x ^ 2
  have hm₁_abs : |m₁| ≤ M₁ * Z := by
    calc |∫ x in B, w x * F x| ≤ ∫ x in B, |w x * F x| := abs_integral_le_integral_abs
      _ ≤ ∫ x in B, w x * M₁ := setIntegral_mono_on
          ((hw_cont.mul hF_cont).abs.continuousOn.integrableOn_compact hBc)
          ((hw_cont.mul continuous_const).continuousOn.integrableOn_compact hBc) hBm fun x hx ↦ by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_left (hM₁ x hx) (Real.exp_pos _).le
      _ = M₁ * Z := by rw [integral_mul_const]; ring
  have hm₂_nn : 0 ≤ m₂ :=
    setIntegral_nonneg hBm fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hw_i : IntegrableOn w B volume := hw_cont.continuousOn.integrableOn_compact hBc
  have hwf_i : IntegrableOn (fun x ↦ w x * F x) B volume :=
    (hw_cont.mul hF_cont).continuousOn.integrableOn_compact hBc
  have hwf2_i : IntegrableOn (fun x ↦ w x * F x ^ 2) B volume :=
    (hw_cont.mul (hF_cont.pow 2)).continuousOn.integrableOn_compact hBc
  -- Perturbed inequality with (‖∇F‖ + η)^2 for every η > 0
  have hpert : ∀ η : ℝ, 0 < η →
      m₂ * Z - m₁ ^ 2 ≤ κ⁻¹ * (∫ x in B, w x * (‖gradient F x‖ + η) ^ 2) * Z := by
    intro η hη
    rcases (Metric.uniformContinuousOn_iff.mp
      (hBc.uniformContinuousOn_of_continuous hgrad_cont.continuousOn)) η hη with ⟨r, hr_pos, hr⟩
    set B_G : ℝ := max ((M₂ + η) ^ 2 / (2 * κ)) 1
    have hBG_pos : 0 < B_G := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hBG_le : ∀ z ∈ B, (‖gradient F z‖ + η) ^ 2 / (2 * κ) ≤ B_G := fun z hz ↦
      le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀
        (by linarith [norm_nonneg (gradient F z)]) (by linarith [hM₂ z hz]) 2) (by positivity))
        (le_max_left _ _)
    set ε₀ : ℝ := min (κ * (r / 2) ^ 2 / (8 * M₁)) (min (1 / (3 * M₁)) (1 / Real.sqrt B_G))
    have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    set G_η : ℝ := ∫ z in B, w z * (‖gradient F z‖ + η) ^ 2
    have hstep : ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        (Z + ε * m₁ + ε ^ 2 / 2 * m₂ - ε ^ 3 * M₁ ^ 3 * Z) *
          (Z - ε * m₁ + ε ^ 2 / 2 * m₂ - ε ^ 3 * M₁ ^ 3 * Z) ≤
        (Z + ε ^ 2 / (2 * κ) * G_η + ε ^ 4 * B_G ^ 2 * Z) ^ 2 := by
      intro ε hε_pos hε_lt
      have hε_r : ε * M₁ ≤ κ * (r / 2) ^ 2 / 8 := by
        have h1 : ε ≤ κ * (r / 2) ^ 2 / (8 * M₁) := (lt_of_lt_of_le hε_lt (min_le_left _ _)).le
        have h2 := mul_le_mul_of_nonneg_right h1 hM₁_pos.le
        convert h2 using 1; field_simp [hM₁_pos.ne']
      have hεM₁3 : ε * M₁ ≤ 1 / 3 := by
        have h1 : ε ≤ 1 / (3 * M₁) :=
          (lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _))).le
        have h2 := mul_le_mul_of_nonneg_right h1 hM₁_pos.le
        convert h2 using 1; field_simp [hM₁_pos.ne']
      have hεM₁ : ε * M₁ ≤ 1 := hεM₁3.trans (by norm_num)
      have hεBG : ε ^ 2 * B_G ≤ 1 := by
        have h1 : ε ≤ 1 / Real.sqrt B_G :=
          (lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_right _ _))).le
        have hsq := pow_le_pow_left₀ hε_pos.le h1 2
        rw [div_pow, one_pow, Real.sq_sqrt hBG_pos.le] at hsq
        simpa [one_div, inv_mul_cancel₀ hBG_pos.ne'] using mul_le_mul_of_nonneg_right hsq hBG_pos.le
      let g₁ : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ w x * Real.exp (ε * F x)
      let g₂ : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ w y * Real.exp (-ε * F y)
      let g₃ : EuclideanSpace ℝ (Fin m) → ℝ :=
        fun z ↦ w z * Real.exp (ε ^ 2 / (2 * κ) * (‖gradient F z‖ + η) ^ 2)
      have hsq_pl : (∫ x in B, g₁ x) * (∫ y in B, g₂ y) ≤ (∫ z in B, g₃ z) ^ 2 := by
        refine prekopaLeindler_box_sq (L := L)
          (hw_cont.mul (Real.continuous_exp.comp (continuous_const.mul hF_cont)))
          (hw_cont.mul (Real.continuous_exp.comp (continuous_const.mul hF_cont)))
          (hw_cont.mul (Real.continuous_exp.comp
            (continuous_const.mul ((hgrad_cont.norm.add continuous_const).pow 2))))
          (fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          (fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          (fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          fun x hx y hy ↦ ?_
        set z : EuclideanSpace ℝ (Fin m) := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
        have hzB : z ∈ B := hBv hx hy (by norm_num) (by norm_num) (by norm_num)
        have hV_mid : V z ≤ (V x + V y) / 2 - (κ / 8) * ‖x - y‖ ^ 2 := by
          have hv := hV.2 (Set.mem_univ x) (Set.mem_univ y)
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          simp only [smul_eq_mul] at hv; linarith
        have hF_diff : (ε / 2) * (F x - F y) - (κ / 8) * ‖x - y‖ ^ 2 ≤
            ε ^ 2 / (2 * κ) * (‖gradient F z‖ + η) ^ 2 := by
          by_cases hdist : r / 2 < ‖x - y‖
          · have hsub : F x - F y ≤ 2 * M₁ := by
              linarith [(abs_le.mp (hM₁ x hx)).2, (abs_le.mp (hM₁ y hy)).1]
            have hnsq : (r / 2) ^ 2 ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ (by positivity) hdist.le 2
            have hRnn : 0 ≤ ε ^ 2 / (2 * κ) * (‖gradient F z‖ + η) ^ 2 := by positivity
            nlinarith
          · push Not at hdist
            set v : EuclideanSpace ℝ (Fin m) := (1 / 2 : ℝ) • (x - y)
            have hxy : ‖x - y‖ = 2 * ‖v‖ := by
              have : x - y = (2 : ℝ) • v := by simp only [v, smul_smul]; norm_num
              rw [this, norm_smul, Real.norm_ofNat]
            have hFx_eq : z + v = x := by simp only [z, v, smul_sub]; module
            have hFy_eq : z - v = y := by simp only [z, v, smul_sub]; module
            let φ : ℝ → ℝ := fun t ↦ F (z + t • v)
            have hφ_deriv : ∀ t : ℝ, HasDerivAt φ ⟪gradient F (z + t • v), v⟫ t := fun t ↦ by
              have hline : HasDerivAt (fun s : ℝ ↦ z + s • v) v t := by
                simpa using (hasDerivAt_id t |>.smul_const v).const_add z
              have hcomp :=
                (hasGradientAt_iff_hasFDerivAt.mp (hF (z + t • v)).hasGradientAt).comp_hasDerivAt
                  t hline
              rw [InnerProductSpace.toDual_apply_apply] at hcomp
              exact hcomp
            rcases exists_hasDerivAt_eq_slope φ (fun t ↦ ⟪gradient F (z + t • v), v⟫)
                (by norm_num : (-1 : ℝ) < 1)
                (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
                (fun t _ ↦ hφ_deriv t) with ⟨c, hc, hc_eq⟩
            have hc_mem : z + c • v ∈ B := by
              have hcomb : z + c • v = ((1 + c) / 2) • x + ((1 - c) / 2) • y := by
                simp only [z, v]; module
              rw [hcomb]
              exact hBv hx hy (by linarith [hc.1]) (by linarith [hc.2]) (by ring)
            have hc_dist : dist (z + c • v) z < r := by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
              calc |c| * ‖v‖ ≤ 1 * ‖v‖ :=
                    mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hc.1.le, hc.2.le⟩) (norm_nonneg v)
                _ = ‖v‖ := one_mul _
                _ ≤ r / 4 := by linarith
                _ < r := by linarith
            have hgrad_le : ‖gradient F (z + c • v)‖ ≤ ‖gradient F z‖ + η := by
              have hcl : ‖gradient F (z + c • v) - gradient F z‖ < η := by
                simpa [dist_eq_norm] using hr (z + c • v) hc_mem z hzB hc_dist
              linarith [norm_sub_norm_le (gradient F (z + c • v)) (gradient F z)]
            have hslope_le : ⟪gradient F (z + c • v), v⟫ ≤ (‖gradient F z‖ + η) * ‖v‖ :=
              (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgrad_le (norm_nonneg v))
            have hFsub : F x - F y ≤ 2 * (‖gradient F z‖ + η) * ‖v‖ := by
              have hφ1 : φ 1 = F x := by simp [φ, hFx_eq]
              have hφm1 : φ (-1) = F y := by
                change F (z + (-1 : ℝ) • v) = F y
                rw [neg_one_smul, ← sub_eq_add_neg, hFy_eq]
              rw [hφ1, hφm1, show (1 : ℝ) - (-1) = 2 by norm_num] at hc_eq; linarith
            have hsq_comp : ε * (‖gradient F z‖ + η) * ‖v‖ - (κ / 2) * ‖v‖ ^ 2 ≤
                ε ^ 2 / (2 * κ) * (‖gradient F z‖ + η) ^ 2 := by
              have hnn : 0 ≤ (κ / 2) * (‖v‖ - ε * (‖gradient F z‖ + η) / κ) ^ 2 := by positivity
              have hid : ε ^ 2 / (2 * κ) * (‖gradient F z‖ + η) ^ 2 -
                  (ε * (‖gradient F z‖ + η) * ‖v‖ - (κ / 2) * ‖v‖ ^ 2) =
                  (κ / 2) * (‖v‖ - ε * (‖gradient F z‖ + η) / κ) ^ 2 := by
                field_simp [hκ.ne']; ring
              linarith
            have hkv : (κ / 8) * ‖x - y‖ ^ 2 = (κ / 2) * ‖v‖ ^ 2 := by rw [hxy]; ring
            rw [hkv]; nlinarith
        have hg1_eq : (g₁ x) ^ (1 / 2 : ℝ) = Real.exp ((-V x + ε * F x) / 2) := by
          simp only [g₁, w, ← Real.exp_add, ← Real.exp_mul]; congr 1; ring
        have hg2_eq : (g₂ y) ^ (1 / 2 : ℝ) = Real.exp ((-V y - ε * F y) / 2) := by
          simp only [g₂, w, ← Real.exp_add, ← Real.exp_mul]; congr 1; ring
        have hg3_eq : g₃ z = Real.exp (-V z + ε ^ 2 / (2 * κ) * (‖gradient F z‖ + η) ^ 2) := by
          simp only [g₃, w, ← Real.exp_add]
        rw [hg1_eq, hg2_eq, ← Real.exp_add, hg3_eq]
        exact Real.exp_le_exp.mpr (by linarith)
      have hI_lower : ∀ (s : ℝ), |s| = 1 →
          Z + (s * ε) * m₁ + ε ^ 2 / 2 * m₂ - ε ^ 3 * M₁ ^ 3 * Z ≤
            ∫ x in B, w x * Real.exp ((s * ε) * F x) := by
        intro s hs
        have hi1 : IntegrableOn (fun x ↦ w x + (s * ε) * (w x * F x)) B volume :=
          hw_i.add (hwf_i.const_mul _)
        have hi2 : IntegrableOn
            (fun x ↦ w x + (s * ε) * (w x * F x) + ε ^ 2 / 2 * (w x * F x ^ 2)) B volume :=
          hi1.add (hwf2_i.const_mul _)
        have hLHS : ∫ x in B, (w x + (s * ε) * (w x * F x) + ε ^ 2 / 2 * (w x * F x ^ 2) -
            ε ^ 3 * M₁ ^ 3 * w x) = Z + (s * ε) * m₁ + ε ^ 2 / 2 * m₂ - ε ^ 3 * M₁ ^ 3 * Z := by
          rw [integral_sub hi2 (hw_i.const_mul _), integral_add hi1 (hwf2_i.const_mul _),
            integral_add hw_i (hwf_i.const_mul _), integral_const_mul, integral_const_mul,
            integral_const_mul]
        rw [← hLHS]
        refine setIntegral_mono_on (hi2.sub (hw_i.const_mul _))
          ((hw_cont.mul (Real.continuous_exp.comp
            (continuous_const.mul hF_cont))).continuousOn.integrableOn_compact hBc)
          hBm fun x hx ↦ ?_
        have hs2 : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
        have hu : |(s * ε) * F x| ≤ 1 := by
          rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos hε_pos]
          exact (mul_le_mul_of_nonneg_left (hM₁ x hx) hε_pos.le).trans hεM₁
        have hcub : |(s * ε) * F x| ^ 3 ≤ ε ^ 3 * M₁ ^ 3 := by
          rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos hε_pos, mul_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (hM₁ x hx) 3) (by positivity)
        have hexp := exp_lower_cubic hu
        have hsq_eq : ((s * ε) * F x) ^ 2 = ε ^ 2 * F x ^ 2 := by
          calc ((s * ε) * F x) ^ 2 = s ^ 2 * (ε ^ 2 * F x ^ 2) := by ring
            _ = ε ^ 2 * F x ^ 2 := by rw [hs2, one_mul]
        rw [hsq_eq] at hexp
        have hmul := mul_le_mul_of_nonneg_left
          (by linarith : 1 + (s * ε) * F x + ε ^ 2 * F x ^ 2 / 2 - ε ^ 3 * M₁ ^ 3 ≤
            Real.exp ((s * ε) * F x)) (Real.exp_pos (-V x)).le
        calc w x + (s * ε) * (w x * F x) + ε ^ 2 / 2 * (w x * F x ^ 2) - ε ^ 3 * M₁ ^ 3 * w x
            = w x * (1 + (s * ε) * F x + ε ^ 2 * F x ^ 2 / 2 - ε ^ 3 * M₁ ^ 3) := by ring
          _ ≤ w x * Real.exp ((s * ε) * F x) := hmul
      have hI1_ge : Z + ε * m₁ + ε ^ 2 / 2 * m₂ - ε ^ 3 * M₁ ^ 3 * Z ≤ ∫ x in B, g₁ x := by
        simpa [g₁] using hI_lower 1 (by norm_num)
      have hI2_ge : Z - ε * m₁ + ε ^ 2 / 2 * m₂ - ε ^ 3 * M₁ ^ 3 * Z ≤ ∫ y in B, g₂ y := by
        simpa [g₂, sub_eq_add_neg] using hI_lower (-1) (by norm_num)
      have hI3_le : ∫ z in B, g₃ z ≤ Z + ε ^ 2 / (2 * κ) * G_η + ε ^ 4 * B_G ^ 2 * Z := by
        have hwg_i : IntegrableOn (fun z ↦ w z * (‖gradient F z‖ + η) ^ 2) B volume :=
          (hw_cont.mul
            ((hgrad_cont.norm.add continuous_const).pow 2)).continuousOn.integrableOn_compact hBc
        have hi3 : IntegrableOn
            (fun z ↦ w z + ε ^ 2 / (2 * κ) * (w z * (‖gradient F z‖ + η) ^ 2)) B volume :=
          hw_i.add (hwg_i.const_mul _)
        have hRHS : ∫ z in B, (w z + ε ^ 2 / (2 * κ) * (w z * (‖gradient F z‖ + η) ^ 2) +
            ε ^ 4 * B_G ^ 2 * w z) = Z + ε ^ 2 / (2 * κ) * G_η + ε ^ 4 * B_G ^ 2 * Z := by
          rw [integral_add hi3 (hw_i.const_mul _),
            integral_add hw_i (hwg_i.const_mul _), integral_const_mul, integral_const_mul]
        rw [← hRHS]
        refine setIntegral_mono_on
          ((hw_cont.mul (Real.continuous_exp.comp
            (continuous_const.mul
              ((hgrad_cont.norm.add continuous_const).pow 2)))).continuousOn.integrableOn_compact
            hBc)
          (hi3.add (hw_i.const_mul _)) hBm fun z hz ↦ ?_
        set u : ℝ := ε ^ 2 / (2 * κ) * (‖gradient F z‖ + η) ^ 2
        have hu0 : 0 ≤ u := by positivity
        have hu_le : u ≤ ε ^ 2 * B_G := by
          rw [show u = ε ^ 2 * ((‖gradient F z‖ + η) ^ 2 / (2 * κ)) by simp only [u]; ring]
          exact mul_le_mul_of_nonneg_left (hBG_le z hz) (sq_nonneg ε)
        have hu2 : u ^ 2 ≤ ε ^ 4 * B_G ^ 2 := by
          simpa [mul_pow, ← pow_mul] using pow_le_pow_left₀ hu0 hu_le 2
        have hexp := exp_upper_quad hu0 (hu_le.trans hεBG)
        have hmul := mul_le_mul_of_nonneg_left
          (by linarith : Real.exp u ≤ 1 + u + ε ^ 4 * B_G ^ 2) (Real.exp_pos (-V z)).le
        calc g₃ z = w z * Real.exp u := rfl
          _ ≤ w z * (1 + u + ε ^ 4 * B_G ^ 2) := hmul
          _ = w z + ε ^ 2 / (2 * κ) * (w z * (‖gradient F z‖ + η) ^ 2) +
                ε ^ 4 * B_G ^ 2 * w z := by
              simp only [u]; ring
      have hL2_nn : 0 ≤ Z - ε * m₁ + ε ^ 2 / 2 * m₂ - ε ^ 3 * M₁ ^ 3 * Z := by
        have h1 : ε * |m₁| ≤ (1 / 3 : ℝ) * Z := by
          calc ε * |m₁| ≤ ε * (M₁ * Z) := mul_le_mul_of_nonneg_left hm₁_abs hε_pos.le
            _ = (ε * M₁) * Z := by ring
            _ ≤ (1 / 3 : ℝ) * Z := mul_le_mul_of_nonneg_right hεM₁3 hZ_nn
        have h2 : ε ^ 3 * M₁ ^ 3 * Z ≤ (1 / 27 : ℝ) * Z := by
          have hcub : (ε * M₁) ^ 3 ≤ (1 / 3 : ℝ) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hεM₁3 3
          rw [show ε ^ 3 * M₁ ^ 3 = (ε * M₁) ^ 3 by ring]; nlinarith
        nlinarith [le_abs_self m₁, mul_nonneg (sq_nonneg ε) hm₂_nn]
      have hI1_nn : 0 ≤ ∫ x in B, g₁ x :=
        setIntegral_nonneg hBm fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      have hI3_nn : 0 ≤ ∫ z in B, g₃ z :=
        setIntegral_nonneg hBm fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      exact (mul_le_mul hI1_ge hI2_ge hL2_nn hI1_nn).trans
        (hsq_pl.trans (pow_le_pow_left₀ hI3_nn hI3_le 2))
    let RL : ℝ → ℝ := fun ε ↦
      -2 * M₁ ^ 3 * Z ^ 2 + ε * (m₂ ^ 2 / 4 - ε * M₁ ^ 3 * Z * m₂ + ε ^ 2 * M₁ ^ 6 * Z ^ 2)
    let RR : ℝ → ℝ := fun ε ↦
      (G_η / (2 * κ)) ^ 2 + 2 * B_G ^ 2 * Z ^ 2 +
        ε ^ 2 * (B_G ^ 2 * Z * G_η / κ + ε ^ 2 * B_G ^ 4 * Z ^ 2)
    have hdiv : ∀ n : ℕ, let ε : ℝ := ε₀ / ((n : ℝ) + 2)
        m₂ * Z - m₁ ^ 2 + ε * RL ε ≤ κ⁻¹ * G_η * Z + ε ^ 2 * RR ε := by
      intro n ε
      have hε_pos : 0 < ε := by positivity
      have hε_lt : ε < ε₀ := by rw [div_lt_iff₀ (by positivity)]; nlinarith
      have h := hstep ε hε_pos hε_lt
      have hL_id : (Z + ε * m₁ + ε ^ 2 / 2 * m₂ - ε ^ 3 * M₁ ^ 3 * Z) *
          (Z - ε * m₁ + ε ^ 2 / 2 * m₂ - ε ^ 3 * M₁ ^ 3 * Z) - Z ^ 2 =
          ε ^ 2 * (m₂ * Z - m₁ ^ 2 + ε * RL ε) := by simp only [RL]; ring
      have hR_id : (Z + ε ^ 2 / (2 * κ) * G_η + ε ^ 4 * B_G ^ 2 * Z) ^ 2 - Z ^ 2 =
          ε ^ 2 * (κ⁻¹ * G_η * Z + ε ^ 2 * RR ε) := by
        simp only [RR]; field_simp [hκ.ne']; ring
      exact le_of_mul_le_mul_left (by linarith) (sq_pos_of_pos hε_pos)
    have hε0 : Tendsto (fun n : ℕ ↦ ε₀ / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul h1
    have htL : Tendsto (fun n : ℕ ↦ let ε := ε₀ / ((n : ℝ) + 2); m₂ * Z - m₁ ^ 2 + ε * RL ε)
        atTop (𝓝 (m₂ * Z - m₁ ^ 2)) := by
      have hRL : Continuous RL := by unfold RL; fun_prop
      simpa using tendsto_const_nhds.add (hε0.mul (hRL.continuousAt.tendsto.comp hε0))
    have htR : Tendsto (fun n : ℕ ↦ let ε := ε₀ / ((n : ℝ) + 2); κ⁻¹ * G_η * Z + ε ^ 2 * RR ε)
        atTop (𝓝 (κ⁻¹ * G_η * Z)) := by
      have hRR : Continuous RR := by unfold RR; fun_prop
      simpa using tendsto_const_nhds.add ((hε0.pow 2).mul (hRR.continuousAt.tendsto.comp hε0))
    exact le_of_tendsto_of_tendsto htL htR (Filter.Eventually.of_forall hdiv)
  -- Send η → 0⁺
  have hquad : ∀ η : ℝ, 0 < η →
      m₂ * Z - m₁ ^ 2 ≤ κ⁻¹ * (∫ x in B, w x * ‖gradient F x‖ ^ 2) * Z +
        η * (2 * κ⁻¹ * (∫ x in B, w x * ‖gradient F x‖) * Z) + η ^ 2 * (κ⁻¹ * Z * Z) := by
    intro η hη
    have hexp : ∫ x in B, w x * (‖gradient F x‖ + η) ^ 2 =
        (∫ x in B, w x * ‖gradient F x‖ ^ 2) +
        2 * η * (∫ x in B, w x * ‖gradient F x‖) + η ^ 2 * Z := by
      simp_rw [show ∀ x, w x * (‖gradient F x‖ + η) ^ 2 =
          w x * ‖gradient F x‖ ^ 2 + (2 * η) * (w x * ‖gradient F x‖) + η ^ 2 * w x from
        fun _ ↦ by ring]
      have h1 : IntegrableOn (fun x ↦ w x * ‖gradient F x‖ ^ 2) B volume :=
        (hw_cont.mul (hgrad_cont.norm.pow 2)).continuousOn.integrableOn_compact hBc
      have h2 : IntegrableOn (fun x ↦ w x * ‖gradient F x‖) B volume :=
        (hw_cont.mul hgrad_cont.norm).continuousOn.integrableOn_compact hBc
      have h12 : IntegrableOn
          (fun x ↦ w x * ‖gradient F x‖ ^ 2 + (2 * η) * (w x * ‖gradient F x‖))
          B volume := h1.add (h2.const_mul _)
      rw [integral_add h12 (hw_i.const_mul _),
        integral_add h1 (h2.const_mul _), integral_const_mul, integral_const_mul]
    have h := hpert η hη; rw [hexp] at h; linarith
  have htend : Tendsto (fun n : ℕ ↦
      κ⁻¹ * (∫ x in B, w x * ‖gradient F x‖ ^ 2) * Z +
      (1 / ((n : ℝ) + 1)) * (2 * κ⁻¹ * (∫ x in B, w x * ‖gradient F x‖) * Z) +
      (1 / ((n : ℝ) + 1)) ^ 2 * (κ⁻¹ * Z * Z))
      atTop (𝓝 (κ⁻¹ * (∫ x in B, w x * ‖gradient F x‖ ^ 2) * Z)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds.add (h0.mul_const _)).add ((h0.pow 2).mul_const _)
  exact ge_of_tendsto' htend fun n ↦ hquad (1 / ((n : ℝ) + 1)) (by positivity)

/-- Unnormalized box Poincaré inequality on `[-L, L]^m` for a `κ`-strongly convex potential `V`
and a bounded differentiable function `F` with bounded gradient. -/
theorem box_poincare_of_strongConvexOn {m : ℕ} {L κ : ℝ} (hκ : 0 < κ)
    {V : EuclideanSpace ℝ (Fin m) → ℝ} (hV : StrongConvexOn Set.univ κ V)
    {F : EuclideanSpace ℝ (Fin m) → ℝ} (hF : Differentiable ℝ F)
    (hF_bdd : ∃ M : ℝ, ∀ x, |F x| ≤ M)
    (hgrad_bdd : ∃ M : ℝ, ∀ x, ‖gradient F x‖ ≤ M) :
    let B : Set (EuclideanSpace ℝ (Fin m)) := {x | ∀ i : Fin m, x i ∈ Set.Icc (-L) L}
    let w : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ Real.exp (-V x)
    let Z : ℝ := ∫ x in B, w x
    (∫ x in B, w x * F x ^ 2) * Z - (∫ x in B, w x * F x) ^ 2 ≤
      κ⁻¹ * (∫ x in B, w x * ‖gradient F x‖ ^ 2) * Z := by
  intro B w Z
  rcases hF_bdd with ⟨M₁, hM₁⟩
  rcases hgrad_bdd with ⟨M₂, hM₂⟩
  have hM₂_nn : 0 ≤ M₂ := le_trans (norm_nonneg (gradient F 0)) (hM₂ 0)
  have hBc := isCompact_box (m := m) L
  have hBm := hBc.measurableSet
  have hw_cont : Continuous w := Real.continuous_exp.comp (strongConvexOn_continuous hκ.le hV).neg
  have hF_cont : Continuous F := hF.continuous
  have hgrad_meas : Measurable (gradient F) := TauCeti.measurable_gradient F
  have hfderiv_eq : ∀ y, fderiv ℝ F y =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (gradient F y) := fun y ↦
    (hasGradientAt_iff_hasFDerivAt.mp (hF y).hasGradientAt).fderiv
  have hfderiv_norm : ∀ y, ‖fderiv ℝ F y‖ ≤ M₂ := fun y ↦ by
    rw [hfderiv_eq y, LinearIsometryEquiv.norm_map]; exact hM₂ y
  let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) :=
    fun n ↦ ContDiffBump.shrinking zero_lt_one n
  let Fn : ℕ → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun n ↦ (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F
  have hFn_c1 : ∀ n, Differentiable ℝ (Fn n) ∧ Continuous (gradient (Fn n)) := fun n ↦ by
    have hcd : ContDiff ℝ ∞ (Fn n) :=
      (ρ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (ρ n).contDiff_normed hF_cont.locallyIntegrable
    refine ⟨hcd.differentiable (by simp), ?_⟩
    have hgeq : gradient (Fn n) = fun x ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm (fderiv ℝ (Fn n) x) := rfl
    rw [hgeq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.continuous.comp
      (hcd.continuous_fderiv (by simp))
  have hgrad_Fn : ∀ n x, gradient (Fn n) x =
      ((ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gradient F) x := by
    intro n x₀
    let Φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ :=
      fun x t ↦ (ρ n).normed volume t * F (x - t)
    let Φ' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →
        EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
      fun x t ↦ (ρ n).normed volume t • fderiv ℝ F (x - t)
    have hρ_int : Integrable (fun t ↦ |(ρ n).normed volume t|) volume :=
      (ρ n).integrable_normed.abs
    have hΦ'_meas : Measurable (Φ' x₀) := by
      have hfun : Φ' x₀ = fun t ↦ (ρ n).normed volume t •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (gradient F (x₀ - t)) :=
        funext fun t ↦ congrArg ((ρ n).normed volume t • ·) (hfderiv_eq (x₀ - t))
      rw [hfun]
      exact (ρ n).continuous_normed.measurable.smul
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).continuous.measurable.comp
          (hgrad_meas.comp (measurable_const.sub measurable_id)))
    have hfd : HasFDerivAt (fun x ↦ ∫ t, Φ x t) (∫ t, Φ' x₀ t) x₀ :=
      hasFDerivAt_integral_of_dominated_of_fderiv_le (F := Φ) (F' := Φ')
        (s := Metric.ball x₀ 1) (bound := fun t ↦ |(ρ n).normed volume t| * M₂)
        (Metric.ball_mem_nhds x₀ zero_lt_one)
        (Filter.Eventually.of_forall fun x ↦
          ((ρ n).continuous_normed.mul
            (hF_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
        ((hρ_int.mul_const M₁).mono'
          ((ρ n).continuous_normed.mul
            (hF_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun t ↦ by
            change |(ρ n).normed volume t * F (x₀ - t)| ≤ |(ρ n).normed volume t| * M₁
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM₁ _) (abs_nonneg _)))
        hΦ'_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun t x _ ↦ by
          simp only [Φ', norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hfderiv_norm _) (abs_nonneg _))
        (hρ_int.mul_const M₂)
        (Filter.Eventually.of_forall fun t x _ ↦ by
          simpa [Φ, Φ'] using ((hF (x - t)).hasFDerivAt.comp x
            ((hasFDerivAt_id x).sub_const t)).const_mul ((ρ n).normed volume t))
    have hΦ'_int : Integrable (Φ' x₀) volume :=
      (hρ_int.mul_const M₂).mono' hΦ'_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun t ↦ by
          simp only [Φ', norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hfderiv_norm _) (abs_nonneg _))
    have hfderiv_Fn : fderiv ℝ (Fn n) x₀ = ∫ t, Φ' x₀ t := by
      rw [show Fn n = fun x ↦ ∫ t, Φ x t by ext x; simp [Fn, Φ, convolution_def]]; exact hfd.fderiv
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm (fderiv ℝ (Fn n) x₀) = _
    rw [hfderiv_Fn]
    have hcomm :=
      (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin m))).symm.toContinuousLinearMap.integral_comp_comm hΦ'_int
    change ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.toContinuousLinearMap)
      (∫ t, Φ' x₀ t) = _
    rw [← hcomm]
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
      ((ρ n).normed volume t • fderiv ℝ F (x₀ - t)) = (ρ n).normed volume t • gradient F (x₀ - t)
    rw [map_smul, hfderiv_eq (x₀ - t), LinearIsometryEquiv.symm_apply_apply]
  have hstep : ∀ n,
      (∫ x in B, w x * Fn n x ^ 2) * Z - (∫ x in B, w x * Fn n x) ^ 2 ≤
        κ⁻¹ * (∫ x in B, w x * ‖gradient (Fn n) x‖ ^ 2) * Z := fun n ↦
    box_poincare_of_strongConvexOn_of_continuous_gradient hκ hV (hFn_c1 n).1 (hFn_c1 n).2
  have hLip : LipschitzWith ⟨M₂, hM₂_nn⟩ F :=
    lipschitzWith_of_nnNorm_fderiv_le hF fun x ↦ hfderiv_norm x
  have hFn_tend : ∀ x, Tendsto (fun n ↦ Fn n x) atTop (𝓝 (F x)) :=
    (ContDiffBump.tendstoUniformly_normed_convolution (μ := volume)
      (ContDiffBump.tendsto_rOut_shrinking (c := (0 : EuclideanSpace ℝ (Fin m))) zero_lt_one)
      hLip.uniformContinuous).tendsto_at
  have hFn_bdd : ∀ n x, |Fn n x| ≤ M₁ := fun n x ↦ by
    simpa [Fn, Real.norm_eq_abs] using
      (ρ n).norm_normed_convolution_le (μ := volume) (g := F)
        (Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hM₁ y) x
  have htF : Tendsto (fun n ↦ ∫ x in B, w x * Fn n x) atTop (𝓝 (∫ x in B, w x * F x)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ w x * M₁)
      (fun n ↦ (hw_cont.mul (hFn_c1 n).1.continuous).aestronglyMeasurable)
      ((hw_cont.mul continuous_const).continuousOn.integrableOn_compact hBc)
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hFn_bdd n x) (Real.exp_pos _).le)
      (Filter.Eventually.of_forall fun x ↦ tendsto_const_nhds.mul (hFn_tend x))
  have htF2 : Tendsto (fun n ↦ ∫ x in B, w x * Fn n x ^ 2) atTop
      (𝓝 (∫ x in B, w x * F x ^ 2)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ w x * M₁ ^ 2)
      (fun n ↦ (hw_cont.mul ((hFn_c1 n).1.continuous.pow 2)).aestronglyMeasurable)
      ((hw_cont.mul continuous_const).continuousOn.integrableOn_compact hBc)
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg _),
          ← sq_abs]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hFn_bdd n x) 2)
          (Real.exp_pos _).le)
      (Filter.Eventually.of_forall fun x ↦ tendsto_const_nhds.mul ((hFn_tend x).pow 2))
  have htG : Tendsto (fun n ↦ ∫ x in B, w x * ‖gradient (Fn n) x‖ ^ 2) atTop
      (𝓝 (∫ x in B, w x * ‖gradient F x‖ ^ 2)) := by
    have hgrad_loc : LocallyIntegrable (gradient F) volume :=
      locallyIntegrable_iff.mpr fun K hK ↦
        IntegrableOn.of_bound hK.measure_lt_top hgrad_meas.aestronglyMeasurable M₂
          (Filter.Eventually.of_forall hM₂)
    have hgrad_Fn_bdd : ∀ n x, ‖gradient (Fn n) x‖ ≤ M₂ := fun n x ↦ by
      rw [hgrad_Fn n x]
      exact (ρ n).norm_normed_convolution_le (μ := volume) (g := gradient F)
        (Filter.Eventually.of_forall hM₂) x
    rcases hBc.exists_bound_of_continuousOn hw_cont.continuousOn with ⟨W₀, hW₀⟩
    set W : ℝ := max W₀ 0
    have hW_nn : 0 ≤ W := le_max_right _ _
    have hw_le : ∀ x ∈ B, w x ≤ W := fun x hx ↦ by
      have := hW₀ x hx; rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
      exact this.trans (le_max_left _ _)
    have hL1 : Tendsto (fun n ↦ (∫⁻ x in B, ‖gradient (Fn n) x - gradient F x‖ₑ ∂volume).toReal)
        atTop (𝓝 0) := by
      have h0 := TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub (mu := volume)
        (ContDiffBump.tendsto_rOut_shrinking (c := (0 : EuclideanSpace ℝ (Fin m))) zero_lt_one)
        hgrad_loc hBc
      have h0' : Tendsto (fun n ↦ ∫⁻ x in B, ‖gradient (Fn n) x - gradient F x‖ₑ ∂volume)
          atTop (𝓝 0) := by
        convert h0 using 1
        ext n; exact setLIntegral_congr_fun hBm fun x _ ↦ by rw [hgrad_Fn n x]
      simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h0'
    have hdiff_le : ∀ n,
        |(∫ x in B, w x * ‖gradient (Fn n) x‖ ^ 2) - (∫ x in B, w x * ‖gradient F x‖ ^ 2)| ≤
          W * (2 * M₂) * (∫⁻ x in B, ‖gradient (Fn n) x - gradient F x‖ₑ ∂volume).toReal := by
      intro n
      have hi1 : IntegrableOn (fun x ↦ w x * ‖gradient (Fn n) x‖ ^ 2) B volume :=
        (hw_cont.mul ((hFn_c1 n).2.norm.pow 2)).continuousOn.integrableOn_compact hBc
      have hi2 : IntegrableOn (fun x ↦ w x * ‖gradient F x‖ ^ 2) B volume :=
        IntegrableOn.of_bound hBc.measure_lt_top
          (hw_cont.aestronglyMeasurable.mul (hgrad_meas.norm.pow_const 2).aestronglyMeasurable)
          (W * M₂ ^ 2) ((ae_restrict_mem hBm).mono fun x hx ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
              abs_of_nonneg (sq_nonneg _)]
            exact mul_le_mul (hw_le x hx) (pow_le_pow_left₀ (norm_nonneg _) (hM₂ x) 2)
              (sq_nonneg _) hW_nn)
      have hdiff_int : IntegrableOn (fun x ↦ ‖gradient (Fn n) x - gradient F x‖) B volume :=
        IntegrableOn.of_bound hBc.measure_lt_top
          (((hFn_c1 n).2.measurable.sub hgrad_meas).norm.aestronglyMeasurable) (2 * M₂)
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
            exact (norm_sub_le _ _).trans (by linarith [hgrad_Fn_bdd n x, hM₂ x]))
      rw [← integral_sub hi1 hi2]
      calc |∫ x in B, (w x * ‖gradient (Fn n) x‖ ^ 2 - w x * ‖gradient F x‖ ^ 2)|
          ≤ ∫ x in B, |w x * ‖gradient (Fn n) x‖ ^ 2 - w x * ‖gradient F x‖ ^ 2| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x in B, (W * (2 * M₂)) * ‖gradient (Fn n) x - gradient F x‖ := by
            refine setIntegral_mono_on (hi1.sub hi2).abs (hdiff_int.const_mul _) hBm fun x hx ↦ ?_
            rw [show w x * ‖gradient (Fn n) x‖ ^ 2 - w x * ‖gradient F x‖ ^ 2 =
                w x * (‖gradient (Fn n) x‖ - ‖gradient F x‖) *
                  (‖gradient (Fn n) x‖ + ‖gradient F x‖) by ring,
              abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
              abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
            calc w x * |‖gradient (Fn n) x‖ - ‖gradient F x‖| *
                  (‖gradient (Fn n) x‖ + ‖gradient F x‖)
                ≤ W * ‖gradient (Fn n) x - gradient F x‖ * (2 * M₂) :=
                  mul_le_mul
                    (mul_le_mul (hw_le x hx) (abs_norm_sub_norm_le _ _) (abs_nonneg _) hW_nn)
                    (by linarith [hgrad_Fn_bdd n x, hM₂ x])
                    (add_nonneg (norm_nonneg _) (norm_nonneg _))
                    (mul_nonneg hW_nn (norm_nonneg _))
              _ = (W * (2 * M₂)) * ‖gradient (Fn n) x - gradient F x‖ := by ring
        _ = W * (2 * M₂) * ∫ x in B, ‖gradient (Fn n) x - gradient F x‖ := integral_const_mul _ _
        _ = W * (2 * M₂) * (∫⁻ x in B, ‖gradient (Fn n) x - gradient F x‖ₑ ∂volume).toReal := by
            congr 1
            rw [integral_eq_lintegral_of_nonneg_ae
              (f := fun x ↦ ‖gradient (Fn n) x - gradient F x‖)
              (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              (((hFn_c1 n).2.measurable.sub hgrad_meas).norm.aestronglyMeasurable)]
            congr 1
            exact setLIntegral_congr_fun hBm fun x _ ↦
              (Real.eNorm_eq_ofReal (norm_nonneg _)).symm.trans (eNorm_norm _)
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases (Metric.tendsto_atTop.mp (by simpa using tendsto_const_nhds.mul hL1 :
      Tendsto (fun n ↦ W * (2 * M₂) *
        (∫⁻ x in B, ‖gradient (Fn n) x - gradient F x‖ₑ ∂volume).toReal) atTop (𝓝 0))) ε hε
      with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hlt := hN₀ n hn
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg)] at hlt
    rw [Real.dist_eq]; exact lt_of_le_of_lt (hdiff_le n) hlt
  exact le_of_tendsto_of_tendsto ((htF2.mul_const Z).sub (htF.pow 2))
    ((tendsto_const_nhds.mul htG).mul_const Z) (Filter.Eventually.of_forall hstep)

end MeasureTheory
