module

public import PaperLib.Analysis.PDE.FractionalHeatOperator
public import Mathlib.Topology.UniformSpace.Equicontinuity

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Global Spatial Hölder Regularity for the Fractional Heat Master Operator

For a finite-dimensional real inner product space `E` of dimension `n = Module.finrank ℝ E` and
fractional order `s ∈ (0, 1)`, this module establishes global spatial `C^s` regularity and uniform
spatial equicontinuity for bounded functions `u: E × ℝ → ℝ` belonging to
`ParabolicHolder.IsLocalParabolicHolder α Set.univ` (`s < α`) whose fractional heat master
operator `FractionalHeat.masterOperator s u` is globally bounded on `E × ℝ`, under standard Lean
axioms:

1. **Smooth compactly supported master-operator bounds**:
   every smooth compactly supported space-time function `η: E × ℝ → ℝ` has globally bounded
   `masterOperator s η` via parabolic rescaling into the unit cylinder and the quantitative
   `C^{2, 1}` cutoff bound.
2. **Global spatial `C^s` regularity via reflection–synchronous coupling**:
   adapting the Priola–Wang coupling method to the parabolic Riesz–heat kernel `masterKernel s`,
   subtracting a localized smooth space-time bump to attain a global maximum on `E × E × ℝ`, and
   combining reflection coupling on the slab `{|⟨z, e⟩| ≤ ρ / 2}` with synchronous coupling on
   its complement yields a uniform constant `L ≥ 0` (depending only on `E`, `s`, `Mu`, `MF`) such
   that `|u (x, t) - u (y, t)| ≤ L * ‖x - y‖ ^ s` for all `x, y ∈ E` and `t ∈ ℝ`.
3. **Uniform spatial equicontinuity**:
   deduction of `UniformEquicontinuous (fun (p: E × ℝ) (z: E) ↦ u (z + p.1, p.2))` across all
   space-time translates.
4. **Base-case non-vacuity and hypothesis sharpness**:
   unconditional spatial `C^s` bounds on constants and non-constant `C_c^∞(E × ℝ)` cutoffs, paired
   with the bounded smooth counterexample `u (x, t) = sin ((1 + t ^ 2) * x)` showing that dropping
   global boundedness of `masterOperator s u` destroys global uniform-in-time spatial `C^γ`
   regularity for every `γ > 0`.

## Main declarations

* `FractionalHeat.exists_bdd_masterOperator_of_contDiff_hasCompactSupport`.
* `FractionalHeat.exists_uniform_spatial_holder_of_bdd_masterOperator`,
  `FractionalHeat.exists_spatial_holder_of_bdd_masterOperator`.
* `FractionalHeat.uniformEquicontinuous_of_bdd_masterOperator`.
* `FractionalHeat.spatial_holder_const`,
  `FractionalHeat.exists_spatial_holder_of_contDiff_hasCompactSupport`,
  `FractionalHeat.exists_nonconst_bdd_masterOperator_spatial_holder`.
* `FractionalHeat.isLocalParabolicHolder_sin_one_add_sq_mul`,
  `FractionalHeat.not_exists_spatial_holder_of_unbdd_time`,
  `FractionalHeat.not_bdd_masterOperator_sin_one_add_sq_mul`.

## Source correspondence

* Literature references: E. Priola & F.-Y. Wang, *J. Funct. Anal.* 236 (2006), 474--509;
  L. Caffarelli & L. Silvestre, in *Advances in Analysis: The Legacy of Elias M. Stein*,
  Princeton Mathematical Series, vol. 50, Princeton University Press, Princeton, NJ, 2014,
  63--83; P. R. Stinga & J. L. Torrea, *SIAM J. Math. Anal.* 49 (2017), 3893--3924.
*
  `FractionalHeat.exists_bdd_masterOperator_of_contDiff_hasCompactSupport`.
*
  `FractionalHeat.exists_uniform_spatial_holder_of_bdd_masterOperator`,
  `FractionalHeat.exists_spatial_holder_of_bdd_masterOperator`.
*
  `FractionalHeat.uniformEquicontinuous_of_bdd_masterOperator`.
*
  `FractionalHeat.spatial_holder_const`,
  `FractionalHeat.exists_spatial_holder_of_contDiff_hasCompactSupport`,
  `FractionalHeat.exists_nonconst_bdd_masterOperator_spatial_holder`.
*
  `FractionalHeat.isLocalParabolicHolder_sin_one_add_sq_mul`,
  `FractionalHeat.not_exists_spatial_holder_of_unbdd_time`,
  `FractionalHeat.not_bdd_masterOperator_sin_one_add_sq_mul`.

## References

* Wenxiong Chen, Lingwei Ma, *Gibbons' conjecture for entire solutions of master equations*,
  arXiv:2304.07888 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace FractionalHeat

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology

/-! ### Internal Concavity, Reflection, and Partial-Derivative Helpers -/

section Helpers

private def concaveGapConst (s : ℝ) : ℝ :=
  1 - ((1 / 2 : ℝ) ^ s + (3 / 2 : ℝ) ^ s) / 2

private theorem concaveGapConst_pos {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    0 < concaveGapConst s := by
  have hsc := (Real.strictConcaveOn_rpow hs₀ hs₁).2
    (show (1 / 2 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (3 / 2 : ℝ) ∈ Set.Ici 0 by norm_num)
    (by norm_num : (1 / 2 : ℝ) ≠ 3 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hsc
  rw [show (1 / 2 : ℝ) * (1 / 2) + (1 / 2) * (3 / 2) = 1 by norm_num, Real.one_rpow] at hsc
  dsimp only [concaveGapConst]
  linarith

private theorem rpow_symm_nonneg {s ρ a : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (ha : |a| ≤ ρ) :
    0 ≤ ρ ^ s - ((ρ - a) ^ s + (ρ + a) ^ s) / 2 := by
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  have h1 : ρ - a ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; linarith
  have h2 : ρ + a ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; linarith
  have hc := (Real.concaveOn_rpow hs₀.le hs₁.le).2 h1 h2
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hc
  rw [show (1 / 2 : ℝ) * (ρ - a) + (1 / 2) * (ρ + a) = ρ by ring] at hc
  linarith

private theorem concaveGapConst_le_unit {s ξ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hξ₁ : 1 / 2 ≤ ξ) (hξ₂ : ξ ≤ 1) :
    concaveGapConst s ≤ 1 - ((1 - ξ) ^ s + (1 + ξ) ^ s) / 2 := by
  have hξ_pos : 0 < ξ := by linarith
  have h4ξ_pos : 0 < 4 * ξ := by positivity
  set w₁ : ℝ := (2 * ξ + 1) / (4 * ξ)
  set w₂ : ℝ := (2 * ξ - 1) / (4 * ξ)
  have hw₁ : 0 ≤ w₁ := div_nonneg (by linarith) h4ξ_pos.le
  have hw₂ : 0 ≤ w₂ := div_nonneg (by linarith) h4ξ_pos.le
  have hw_sum : w₁ + w₂ = 1 := by
    dsimp only [w₁, w₂]; field_simp [h4ξ_pos.ne']; ring
  have hm₁ : 1 - ξ ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; linarith
  have hm₂ : 1 + ξ ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; linarith
  have hc₁ := (Real.concaveOn_rpow hs₀.le hs₁.le).2 hm₁ hm₂ hw₁ hw₂ hw_sum
  have hc₂ := (Real.concaveOn_rpow hs₀.le hs₁.le).2 hm₁ hm₂ hw₂ hw₁
    (by rw [add_comm]; exact hw_sum)
  simp only [smul_eq_mul] at hc₁ hc₂
  have hcomb₁ : w₁ * (1 - ξ) + w₂ * (1 + ξ) = 1 / 2 := by
    dsimp only [w₁, w₂]; field_simp [h4ξ_pos.ne']; ring
  have hcomb₂ : w₂ * (1 - ξ) + w₁ * (1 + ξ) = 3 / 2 := by
    dsimp only [w₁, w₂]; field_simp [h4ξ_pos.ne']; ring
  rw [hcomb₁] at hc₁
  rw [hcomb₂] at hc₂
  have hsum : (1 - ξ) ^ s + (1 + ξ) ^ s ≤ (1 / 2 : ℝ) ^ s + (3 / 2 : ℝ) ^ s := by
    calc (1 - ξ) ^ s + (1 + ξ) ^ s
        = (w₁ + w₂) * (1 - ξ) ^ s + (w₂ + w₁) * (1 + ξ) ^ s := by
            rw [hw_sum, add_comm w₂ w₁, hw_sum, one_mul, one_mul]
      _ = (w₁ * (1 - ξ) ^ s + w₂ * (1 + ξ) ^ s) +
            (w₂ * (1 - ξ) ^ s + w₁ * (1 + ξ) ^ s) := by ring
      _ ≤ (1 / 2 : ℝ) ^ s + (3 / 2 : ℝ) ^ s := add_le_add hc₁ hc₂
  dsimp only [concaveGapConst]
  linarith

private theorem concaveGap_scale_ge {s ρ a : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hρ : 0 < ρ) (ha₁ : ρ / 2 ≤ a) (ha₂ : a ≤ ρ) :
    concaveGapConst s * ρ ^ s ≤ ρ ^ s - ((ρ - a) ^ s + (ρ + a) ^ s) / 2 := by
  set ξ : ℝ := a / ρ
  have hξ₁ : 1 / 2 ≤ ξ := by
    dsimp only [ξ]; rw [le_div_iff₀ hρ]; linarith
  have hξ₂ : ξ ≤ 1 := by
    dsimp only [ξ]; rw [div_le_one hρ]; exact ha₂
  have hunit := concaveGapConst_le_unit hs₀ hs₁ hξ₁ hξ₂
  have hsub : ρ - a = ρ * (1 - ξ) := by dsimp only [ξ]; field_simp [hρ.ne']
  have hadd : ρ + a = ρ * (1 + ξ) := by dsimp only [ξ]; field_simp [hρ.ne']
  have h1 : (ρ - a) ^ s = ρ ^ s * (1 - ξ) ^ s := by
    rw [hsub, Real.mul_rpow hρ.le (by linarith)]
  have h2 : (ρ + a) ^ s = ρ ^ s * (1 + ξ) ^ s := by
    rw [hadd, Real.mul_rpow hρ.le (by linarith)]
  rw [h1, h2,
    show ρ ^ s - (ρ ^ s * (1 - ξ) ^ s + ρ ^ s * (1 + ξ) ^ s) / 2 =
      (1 - ((1 - ξ) ^ s + (1 + ξ) ^ s) / 2) * ρ ^ s by ring]
  exact mul_le_mul_of_nonneg_right hunit (Real.rpow_nonneg hρ.le s)

section Reflection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def reflectionLinearMap (e : E) : E →ₗ[ℝ] E where
  toFun z := z - (2 * inner ℝ z e) • e
  map_add' x y := by
    simp only [inner_add_left, mul_add, add_smul]
    abel
  map_smul' c x := by
    simp only [real_inner_smul_left, RingHom.id_apply, smul_sub]
    rw [mul_left_comm, mul_smul]

private theorem inner_reflectionLinearMap {e : E} (he : ‖e‖ = 1) (z : E) :
    inner ℝ (reflectionLinearMap e z) e = -inner ℝ z e := by
  change inner ℝ (z - (2 * inner ℝ z e) • e) e = -inner ℝ z e
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  ring

private theorem reflectionLinearMap_involutive {e : E} (he : ‖e‖ = 1) (z : E) :
    reflectionLinearMap e (reflectionLinearMap e z) = z := by
  have h1 := inner_reflectionLinearMap he z
  change reflectionLinearMap e z - (2 * inner ℝ (reflectionLinearMap e z) e) • e = z
  rw [h1]
  change (z - (2 * inner ℝ z e) • e) - (2 * -inner ℝ z e) • e = z
  rw [mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]

private theorem norm_reflectionLinearMap {e : E} (he : ‖e‖ = 1) (z : E) :
    ‖reflectionLinearMap e z‖ = ‖z‖ := by
  have hsq : ‖reflectionLinearMap e z‖ ^ 2 = ‖z‖ ^ 2 := by
    change ‖z - (2 * inner ℝ z e) • e‖ ^ 2 = ‖z‖ ^ 2
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, he, one_pow, mul_one]
    ring
  nlinarith [norm_nonneg (reflectionLinearMap e z), norm_nonneg z]

private def reflectionLIE {e : E} (he : ‖e‖ = 1) : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv := LinearEquiv.ofInvolutive (reflectionLinearMap e)
    (reflectionLinearMap_involutive he)
  norm_map' := norm_reflectionLinearMap he

private theorem reflectionLIE_apply {e : E} (he : ‖e‖ = 1) (z : E) :
    reflectionLIE he z = z - (2 * inner ℝ z e) • e := rfl

private theorem inner_reflectionLIE {e : E} (he : ‖e‖ = 1) (z : E) :
    inner ℝ (reflectionLIE he z) e = -inner ℝ z e :=
  inner_reflectionLinearMap he z

end Reflection

section PartialBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_inl_prod_real_le_one :
    ‖ContinuousLinearMap.inl ℝ E ℝ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  simp [Prod.norm_def]

private theorem exists_partial_bounds_of_contDiff_hasCompactSupport
    {η : E × ℝ → ℝ} (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η) (hη_cpt : HasCompactSupport η) :
    ∃ M₀ Mt Mxx : ℝ, 0 ≤ M₀ ∧ 0 ≤ Mt ∧ 0 ≤ Mxx ∧
      (∀ q : E × ℝ, |η q| ≤ M₀) ∧
      (∀ q : E × ℝ, |deriv (fun τ ↦ η (q.1, τ)) q.2| ≤ Mt) ∧
      (∀ q : E × ℝ, ‖iteratedFDeriv ℝ 2 (fun y ↦ η (y, q.2)) q.1‖ ≤ Mxx) := by
  obtain ⟨B₀, hB₀⟩ := hη_cpt.exists_bound_of_continuous hη_smooth.continuous
  obtain ⟨B, hB_nn, hB⟩ := hη_cpt.exists_bound_iteratedFDeriv hη_smooth 2
  refine ⟨max 0 B₀, B, B, le_max_left 0 B₀, hB_nn, hB_nn,
    fun q ↦ ?_, fun ⟨x, t⟩ ↦ ?_, fun q ↦ ?_⟩
  · exact (Real.norm_eq_abs (η q)).symm.trans_le ((hB₀ q).trans (le_max_right 0 B₀))
  · have hdu : HasFDerivAt η (fderiv ℝ η (x, t)) (x, t) :=
      (hη_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hdt : HasDerivAt (fun τ : ℝ ↦ (x, τ)) ((0 : E), (1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hderiv_eq : deriv (fun τ : ℝ ↦ η (x, τ)) t = fderiv ℝ η (x, t) (0, 1) :=
      (hdu.comp_hasDerivAt t hdt).deriv
    dsimp only
    rw [hderiv_eq, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ η (x, t) (0, 1)‖
        ≤ ‖fderiv ℝ η (x, t)‖ * ‖((0 : E), (1 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 1 η (x, t)‖ := by
          rw [show ‖((0 : E), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one,
            norm_iteratedFDeriv_one]
      _ ≤ B := hB 1 (by omega) (x, t)
  · let inl := ContinuousLinearMap.inl ℝ E ℝ
    let f : E × ℝ → ℝ := fun r ↦ η (r + ((0 : E), q.2))
    have hf : ContDiff ℝ 2 f :=
      (hη_smooth.comp (contDiff_id.add contDiff_const)).of_le (by simp)
    have hfun : (fun y : E ↦ η (y, q.2)) = f ∘ inl := by
      funext y; simp [f, inl]
    have hcomp := inl.iteratedFDeriv_comp_right hf q.1 (i := 2) le_rfl
    have hshift := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := η) 2 ((0 : E), q.2) (inl q.1)
    have hpt : inl q.1 + ((0 : E), q.2) = q := by ext <;> simp [inl]
    rw [hfun, hcomp]
    have hf_eq : iteratedFDeriv ℝ 2 f (inl q.1) = iteratedFDeriv ℝ 2 η q := by
      simpa only [f, hpt] using hshift
    rw [hf_eq]
    calc ‖(iteratedFDeriv ℝ 2 η q).compContinuousLinearMap (fun _ : Fin 2 ↦ inl)‖
        ≤ ‖iteratedFDeriv ℝ 2 η q‖ * ∏ _ : Fin 2, ‖inl‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ ‖iteratedFDeriv ℝ 2 η q‖ * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [Fin.prod_univ_two]
          exact (mul_le_mul norm_inl_prod_real_le_one norm_inl_prod_real_le_one
            (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
      _ ≤ B := by rw [mul_one]; exact hB 2 le_rfl q

end PartialBounds

end Helpers

/-! ### Smooth Compactly Supported Cutoffs and Master Operator Bounds -/

section SmoothCompactCutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every smooth compactly supported space-time function `η : E × ℝ → ℝ` has globally bounded
`masterOperator s η` on `E × ℝ` for `s ∈ (0, 1)`. -/
theorem exists_bdd_masterOperator_of_contDiff_hasCompactSupport
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {η : E × ℝ → ℝ}
    (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η) (hη_cpt : HasCompactSupport η) :
    ∃ MF ≥ 0, ∀ p : E × ℝ, |masterOperator s η p| ≤ MF := by
  obtain ⟨R, hR_sub⟩ := hη_cpt.isBounded.subset_ball (0 : E × ℝ)
  set r : ℝ := max R 1
  have hr₁ : 1 ≤ r := le_max_right R 1
  have hr₀ : 0 < r := zero_lt_one.trans_le hr₁
  have hR_le : R ≤ r := le_max_left R 1
  have hr_sq : r ≤ r ^ 2 := by nlinarith
  let η_r : E × ℝ → ℝ := fun q ↦ η (r • q.1, r ^ 2 * q.2)
  have hη_r_smooth : ContDiff ℝ (⊤ : ℕ∞) η_r :=
    hη_smooth.comp ((contDiff_const.smul contDiff_fst).prodMk
      (contDiff_const.mul contDiff_snd))
  have hη_r_supp : Function.support η_r ⊆ Metric.ball (0 : E) 1 ×ˢ Set.Ioo (-1) 1 := by
    intro q hq
    rw [Function.mem_support] at hq
    have hmem : (r • q.1, r ^ 2 * q.2) ∈ tsupport η :=
      subset_tsupport η (Function.mem_support.mpr hq)
    have hball := Metric.mem_ball.mp (hR_sub hmem)
    rw [dist_zero_right, Prod.norm_def] at hball
    have hx_lt : ‖r • q.1‖ < r := (le_max_left _ _).trans_lt (hball.trans_le hR_le)
    have ht_lt : |r ^ 2 * q.2| < r ^ 2 := by
      have h1 : ‖r ^ 2 * q.2‖ < r := (le_max_right _ _).trans_lt (hball.trans_le hR_le)
      rw [Real.norm_eq_abs] at h1
      exact h1.trans_le hr_sq
    rw [norm_smul, Real.norm_of_nonneg hr₀.le] at hx_lt
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hr₀)] at ht_lt
    have hq1 : ‖q.1‖ < 1 := lt_of_mul_lt_mul_left (by simpa using hx_lt) hr₀.le
    have hq2 : |q.2| < 1 :=
      lt_of_mul_lt_mul_left (by simpa using ht_lt) (sq_pos_of_pos hr₀).le
    exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hq1, abs_lt.mp hq2⟩
  have hη_r_cpt : HasCompactSupport η_r :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : E) 1).prod isCompact_Icc)
      (hη_r_supp.trans (prod_mono Metric.ball_subset_closedBall Ioo_subset_Icc_self))
  obtain ⟨M₀, Mt, Mxx, hM₀, hMt, hMxx, hb₀, hbt, hbxx⟩ :=
    exists_partial_bounds_of_contDiff_hasCompactSupport hη_r_smooth hη_r_cpt
  set C_r : ℝ := cutoffBoundFactor (Module.finrank ℝ E) s * (M₀ + Mt + Mxx)
  have hC_r_nn : 0 ≤ C_r :=
    mul_nonneg (cutoffBoundFactor_pos (Module.finrank ℝ E) hs₀ hs₁).le (by linarith)
  refine ⟨r ^ (-(2 * s)) * C_r, mul_nonneg (Real.rpow_nonneg hr₀.le _) hC_r_nn, fun p ↦ ?_⟩
  let q : E × ℝ := (r⁻¹ • p.1, (r ^ 2)⁻¹ * p.2)
  have hscale := masterOperator_parabolicScale s hr₀ η q
  have hqp : (r • q.1, r ^ 2 * q.2) = p := by
    ext
    · exact smul_inv_smul₀ hr₀.ne' p.1
    · exact mul_inv_cancel_left₀ (sq_pos_of_pos hr₀).ne' p.2
  rw [hqp] at hscale
  have hbound := abs_masterOperator_cutoff_le hs₀ hs₁ hη_r_smooth hη_r_supp
    hM₀ hMt hMxx hb₀ hbt hbxx q
  have hpos_pow : 0 < r ^ (2 * s) := Real.rpow_pos_of_pos hr₀ (2 * s)
  have hp_eq : masterOperator s η p = r ^ (-(2 * s)) * masterOperator s η_r q := by
    rw [Real.rpow_neg hr₀.le, hscale, inv_mul_cancel_left₀ hpos_pow.ne']
  rw [hp_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr₀ _)]
  exact mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hr₀.le _)

end SmoothCompactCutoff

/-! ### Global Spatial `C^s` Regularity via Reflection–Synchronous Coupling -/

section CouplingRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem integrable_shifted_slice {s : ℝ} {w : E × ℝ → ℝ}
    (hw_cont : Continuous w) {M : ℝ} (hw_bdd : ∀ p : E × ℝ, |w p| ≤ M)
    (x : E) {t τ : ℝ} (hτ : τ < t) :
    Integrable (fun z : E ↦ (w (x, t) - w (x - z, τ)) * masterKernel s (t - τ) z) volume := by
  have hδ : 0 < t - τ := sub_pos.mpr hτ
  have hM₀ : 0 ≤ M := (abs_nonneg (w (0, 0))).trans (hw_bdd (0, 0))
  have hcont : Continuous
      (fun z : E ↦ (w (x, t) - w (x - z, τ)) * masterKernel s (t - τ) z) :=
    (continuous_const.sub (hw_cont.comp ((continuous_const.sub continuous_id).prodMk
      continuous_const))).mul (continuous_masterKernel s (t - τ))
  refine ((integrable_masterKernel (E := E) s hδ).const_mul (2 * M)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (masterKernel_pos hδ z)]
  refine mul_le_mul_of_nonneg_right ?_ (masterKernel_nonneg hδ.le z)
  obtain ⟨h1l, h1u⟩ := abs_le.mp (hw_bdd (x, t))
  obtain ⟨h2l, h2u⟩ := abs_le.mp (hw_bdd (x - z, τ))
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private theorem slice_coupling_ge_setIntegral
    {s L : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {v u : E × ℝ → ℝ} (hv_cont : Continuous v) (hu_cont : Continuous u)
    {Mv Mu : ℝ} (hv_bdd : ∀ p : E × ℝ, |v p| ≤ Mv) (hu_bdd : ∀ p : E × ℝ, |u p| ≤ Mu)
    {xb yb : E} {tb : ℝ} (hxy : xb ≠ yb)
    (hmax : ∀ x y : E, ∀ τ : ℝ,
      v (x, τ) - u (y, τ) - L * ‖x - y‖ ^ s ≤
        v (xb, tb) - u (yb, tb) - L * ‖xb - yb‖ ^ s)
    {τ : ℝ} (hτ : τ < tb) :
    L * (∫ z in {z : E | |inner ℝ z (‖xb - yb‖⁻¹ • (xb - yb))| ≤ ‖xb - yb‖ / 2},
        (‖xb - yb‖ ^ s -
          ((‖xb - yb‖ - 2 * inner ℝ z (‖xb - yb‖⁻¹ • (xb - yb))) ^ s +
            (‖xb - yb‖ + 2 * inner ℝ z (‖xb - yb‖⁻¹ • (xb - yb))) ^ s) / 2) *
          masterKernel s (tb - τ) z) ≤
      (∫ y : E, (v (xb, tb) - v (y, τ)) * masterKernel s (tb - τ) (xb - y)) -
        (∫ y : E, (u (yb, tb) - u (y, τ)) * masterKernel s (tb - τ) (yb - y)) := by
  set ρ : ℝ := ‖xb - yb‖
  have hρ : 0 < ρ := norm_sub_pos_iff.mpr hxy
  set e : E := ρ⁻¹ • (xb - yb)
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ]
    exact inv_mul_cancel₀ hρ.ne'
  have hρe : ρ • e = xb - yb := smul_inv_smul₀ hρ.ne' (xb - yb)
  set A : Set E := {z : E | |inner ℝ z e| ≤ ρ / 2}
  have hmA : MeasurableSet A :=
    (isClosed_le (continuous_id.inner continuous_const).abs continuous_const).measurableSet
  set δ : ℝ := tb - τ
  have hδ : 0 < δ := sub_pos.mpr hτ
  set fv : E → ℝ := fun z ↦ (v (xb, tb) - v (xb - z, τ)) * masterKernel s δ z
  set fu : E → ℝ := fun z ↦ (u (yb, tb) - u (yb - z, τ)) * masterKernel s δ z
  have hfv_int : Integrable fv volume := integrable_shifted_slice hv_cont hv_bdd xb hτ
  have hfu_int : Integrable fu volume := integrable_shifted_slice hu_cont hu_bdd yb hτ
  have hshift_v :
      (∫ y : E, (v (xb, tb) - v (y, τ)) * masterKernel s δ (xb - y)) = ∫ z : E, fv z := by
    rw [← integral_sub_left_eq_self
      (fun y : E ↦ (v (xb, tb) - v (y, τ)) * masterKernel s δ (xb - y)) volume xb]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      dsimp only [fv]; rw [sub_sub_cancel])
  have hshift_u :
      (∫ y : E, (u (yb, tb) - u (y, τ)) * masterKernel s δ (yb - y)) = ∫ z : E, fu z := by
    rw [← integral_sub_left_eq_self
      (fun y : E ↦ (u (yb, tb) - u (y, τ)) * masterKernel s δ (yb - y)) volume yb]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      dsimp only [fu]; rw [sub_sub_cancel])
  rw [hshift_v, hshift_u, ← setIntegral_univ (f := fv), ← setIntegral_univ (f := fu),
    ← union_compl_self A,
    setIntegral_union disjoint_compl_right hmA.compl hfv_int.integrableOn hfv_int.integrableOn,
    setIntegral_union disjoint_compl_right hmA.compl hfu_int.integrableOn hfu_int.integrableOn]
  have hAc_nonneg : 0 ≤ (∫ z in Aᶜ, fv z) - (∫ z in Aᶜ, fu z) := by
    rw [← integral_sub hfv_int.integrableOn hfu_int.integrableOn]
    refine setIntegral_nonneg hmA.compl fun z _ ↦ ?_
    dsimp only [fv, fu]
    rw [← sub_mul]
    refine mul_nonneg ?_ (masterKernel_nonneg hδ.le z)
    have hm := hmax (xb - z) (yb - z) τ
    have hdiff : (xb - z) - (yb - z) = xb - yb := sub_sub_sub_cancel_right xb yb z
    rw [hdiff] at hm
    linarith
  let R := reflectionLIE he
  have hR_pre : R ⁻¹' A = A := by
    ext z
    change |inner ℝ (R z) e| ≤ ρ / 2 ↔ |inner ℝ z e| ≤ ρ / 2
    rw [inner_reflectionLIE he z, abs_neg]
  have hR_mp : MeasurePreserving R (volume.restrict A) (volume.restrict A) := by
    have h := R.measurePreserving.restrict_preimage hmA
    rwa [hR_pre] at h
  have hfu_R : (∫ z in A, fu z) =
      ∫ z in A, (u (yb, tb) - u (yb - R z, τ)) * masterKernel s δ z := by
    rw [← hR_mp.integral_comp R.toHomeomorph.measurableEmbedding fu]
    exact setIntegral_congr_fun hmA fun z _ ↦ by
      dsimp only [Function.comp_def, fu]
      rw [masterKernel_comp_lie s δ R z]
  set h₁ : E → ℝ := fun z ↦ (ρ ^ s - |ρ - 2 * inner ℝ z e| ^ s) * masterKernel s δ z
  have hh₁_int : Integrable h₁ volume := by
    have hcont : Continuous h₁ :=
      (continuous_const.sub (((continuous_const.sub (continuous_const.mul
        (continuous_id.inner continuous_const))).abs).rpow_const
        fun _ ↦ Or.inr hs₀.le)).mul (continuous_masterKernel s δ)
    set K_dom : E → ℝ := fun z ↦
      (ρ ^ s + (2 : ℝ) ^ s * (ρ ^ s + ‖z‖ ^ s)) * masterKernel s δ z
    have hdom_int : Integrable K_dom volume := by
      have hi1 := (integrable_masterKernel (E := E) s hδ).const_mul
        (ρ ^ s + (2 : ℝ) ^ s * ρ ^ s)
      have hi2 := (integrable_norm_rpow_mul_masterKernel (E := E) s hs₀.le hδ).const_mul
        ((2 : ℝ) ^ s)
      exact (hi1.add hi2).congr (Filter.Eventually.of_forall fun z ↦ by
        change (ρ ^ s + (2 : ℝ) ^ s * ρ ^ s) * masterKernel s δ z +
            (2 : ℝ) ^ s * (‖z‖ ^ s * masterKernel s δ z) = K_dom z
        dsimp only [K_dom]; ring)
    refine hdom_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [h₁, K_dom]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (masterKernel_pos hδ z)]
    refine mul_le_mul_of_nonneg_right ?_ (masterKernel_nonneg hδ.le z)
    have hcs : |inner ℝ z e| ≤ ‖z‖ := by
      simpa [he] using abs_real_inner_le_norm z e
    have habs_le : |ρ - 2 * inner ℝ z e| ≤ 2 * (ρ + ‖z‖) := by
      obtain ⟨h1, h2⟩ := abs_le.mp hcs
      rw [abs_le]; exact ⟨by linarith [norm_nonneg z], by linarith [norm_nonneg z]⟩
    have hrpow_le : |ρ - 2 * inner ℝ z e| ^ s ≤ (2 : ℝ) ^ s * (ρ ^ s + ‖z‖ ^ s) := by
      calc |ρ - 2 * inner ℝ z e| ^ s
          ≤ (2 * (ρ + ‖z‖)) ^ s :=
            Real.rpow_le_rpow (abs_nonneg _) habs_le hs₀.le
        _ = (2 : ℝ) ^ s * (ρ + ‖z‖) ^ s :=
            Real.mul_rpow zero_le_two (by positivity)
        _ ≤ (2 : ℝ) ^ s * (ρ ^ s + ‖z‖ ^ s) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_add_le_add_rpow hρ.le (norm_nonneg z) hs₀.le hs₁.le)
              (Real.rpow_nonneg zero_le_two s)
    have hnn1 : 0 ≤ ρ ^ s := Real.rpow_nonneg hρ.le s
    have hnn2 : 0 ≤ |ρ - 2 * inner ℝ z e| ^ s := Real.rpow_nonneg (abs_nonneg _) s
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hA_ge : L * (∫ z in A, h₁ z) ≤ (∫ z in A, fv z) - (∫ z in A, fu z) := by
    rw [hfu_R]
    have hfuR_int : IntegrableOn
        (fun z : E ↦ (u (yb, tb) - u (yb - R z, τ)) * masterKernel s δ z) A volume := by
      have hcomp : Integrable (fu ∘ R) (volume.restrict A) :=
        hR_mp.integrable_comp_of_integrable hfu_int.integrableOn
      exact hcomp.congr (Filter.Eventually.of_forall fun z ↦ by
        dsimp only [Function.comp_def, fu]; rw [masterKernel_comp_lie s δ R z])
    rw [← integral_sub hfv_int.integrableOn hfuR_int, ← integral_const_mul]
    refine setIntegral_mono_on (hh₁_int.integrableOn.const_mul L)
      (hfv_int.integrableOn.sub hfuR_int) hmA fun z _ ↦ ?_
    dsimp only [fv, h₁]
    have hm := hmax (xb - z) (yb - R z) τ
    have hvec : (xb - z) - (yb - R z) = (ρ - 2 * inner ℝ z e) • e := by
      calc (xb - z) - (yb - R z)
          = (xb - yb) - (z - (z - (2 * inner ℝ z e) • e)) := by
              rw [reflectionLIE_apply]; abel
        _ = ρ • e - (2 * inner ℝ z e) • e := by rw [hρe]; abel_nf
        _ = (ρ - 2 * inner ℝ z e) • e := (sub_smul ρ (2 * inner ℝ z e) e).symm
    have hnorm_eq : ‖(xb - z) - (yb - R z)‖ = |ρ - 2 * inner ℝ z e| := by
      rw [hvec, norm_smul, Real.norm_eq_abs, he, mul_one]
    rw [hnorm_eq] at hm
    have hpt : L * (ρ ^ s - |ρ - 2 * inner ℝ z e| ^ s) ≤
        (v (xb, tb) - v (xb - z, τ)) - (u (yb, tb) - u (yb - R z, τ)) := by linarith
    calc L * ((ρ ^ s - |ρ - 2 * inner ℝ z e| ^ s) * masterKernel s δ z)
        = (L * (ρ ^ s - |ρ - 2 * inner ℝ z e| ^ s)) * masterKernel s δ z := by ring
      _ ≤ ((v (xb, tb) - v (xb - z, τ)) - (u (yb, tb) - u (yb - R z, τ))) *
            masterKernel s δ z :=
          mul_le_mul_of_nonneg_right hpt (masterKernel_nonneg hδ.le z)
      _ = (v (xb, tb) - v (xb - z, τ)) * masterKernel s δ z -
            (u (yb, tb) - u (yb - R z, τ)) * masterKernel s δ z := by ring
  let N := LinearIsometryEquiv.neg ℝ (E := E)
  have hN_pre : N ⁻¹' A = A := by
    ext z; change |inner ℝ (-z) e| ≤ ρ / 2 ↔ |inner ℝ z e| ≤ ρ / 2
    rw [inner_neg_left, abs_neg]
  have hN_mp : MeasurePreserving N (volume.restrict A) (volume.restrict A) := by
    have h := N.measurePreserving.restrict_preimage hmA
    rwa [hN_pre] at h
  have hh₁_neg : (∫ z in A, h₁ z) = ∫ z in A, h₁ (-z) := by
    rw [← hN_mp.integral_comp N.toHomeomorph.measurableEmbedding h₁]
    rfl
  have hh₁_symm : (∫ z in A, h₁ z) =
      ∫ z in A,
        (ρ ^ s - ((ρ - 2 * inner ℝ z e) ^ s + (ρ + 2 * inner ℝ z e) ^ s) / 2) *
          masterKernel s δ z := by
    have hsum : (∫ z in A, h₁ z) =
        (1 / 2 : ℝ) * ((∫ z in A, h₁ z) + (∫ z in A, h₁ (-z))) := by
      rw [← hh₁_neg]; ring
    have hh₁_neg_int : IntegrableOn (fun z : E ↦ h₁ (-z)) A volume :=
      hh₁_int.comp_neg.integrableOn
    rw [hsum, ← integral_add hh₁_int.integrableOn hh₁_neg_int, ← integral_const_mul]
    refine setIntegral_congr_fun hmA fun z hz ↦ ?_
    have hz' : |inner ℝ z e| ≤ ρ / 2 := hz
    obtain ⟨hz₁, hz₂⟩ := abs_le.mp hz'
    have ha₁ : 0 ≤ ρ - 2 * inner ℝ z e := by linarith
    have ha₂ : 0 ≤ ρ + 2 * inner ℝ z e := by linarith
    dsimp only [h₁]
    rw [inner_neg_left, mul_neg, sub_neg_eq_add, masterKernel_neg,
      abs_of_nonneg ha₁, abs_of_nonneg ha₂]
    ring
  rw [← hh₁_symm]
  linarith

private theorem slice_coupling_nonneg
    {s L : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hL : 0 ≤ L)
    {v u : E × ℝ → ℝ} (hv_cont : Continuous v) (hu_cont : Continuous u)
    {Mv Mu : ℝ} (hv_bdd : ∀ p : E × ℝ, |v p| ≤ Mv) (hu_bdd : ∀ p : E × ℝ, |u p| ≤ Mu)
    {xb yb : E} {tb : ℝ} (hxy : xb ≠ yb)
    (hmax : ∀ x y : E, ∀ τ : ℝ,
      v (x, τ) - u (y, τ) - L * ‖x - y‖ ^ s ≤
        v (xb, tb) - u (yb, tb) - L * ‖xb - yb‖ ^ s)
    {τ : ℝ} (hτ : τ < tb) :
    0 ≤ (∫ y : E, (v (xb, tb) - v (y, τ)) * masterKernel s (tb - τ) (xb - y)) -
      (∫ y : E, (u (yb, tb) - u (y, τ)) * masterKernel s (tb - τ) (yb - y)) := by
  have hge := slice_coupling_ge_setIntegral hs₀ hs₁ hv_cont hu_cont hv_bdd hu_bdd
    hxy hmax hτ
  set ρ : ℝ := ‖xb - yb‖
  set e : E := ρ⁻¹ • (xb - yb)
  set A : Set E := {z : E | |inner ℝ z e| ≤ ρ / 2}
  have hmA : MeasurableSet A :=
    (isClosed_le (continuous_id.inner continuous_const).abs continuous_const).measurableSet
  refine le_trans ?_ hge
  refine mul_nonneg hL (setIntegral_nonneg hmA fun z hz ↦ ?_)
  have hz' : |inner ℝ z e| ≤ ρ / 2 := hz
  have ha : |2 * inner ℝ z e| ≤ ρ := by
    rw [abs_mul, abs_of_pos two_pos]; linarith
  exact mul_nonneg (rpow_symm_nonneg hs₀ hs₁ ha) (masterKernel_nonneg (sub_pos.mpr hτ).le z)

private theorem slice_coupling_Icc_ge
    {s L : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hL : 0 ≤ L)
    {v u : E × ℝ → ℝ} (hv_cont : Continuous v) (hu_cont : Continuous u)
    {Mv Mu : ℝ} (hv_bdd : ∀ p : E × ℝ, |v p| ≤ Mv) (hu_bdd : ∀ p : E × ℝ, |u p| ≤ Mu)
    {xb yb : E} {tb : ℝ} (hxy : xb ≠ yb)
    (hmax : ∀ x y : E, ∀ τ : ℝ,
      v (x, τ) - u (y, τ) - L * ‖x - y‖ ^ s ≤
        v (xb, tb) - u (yb, tb) - L * ‖xb - yb‖ ^ s)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (tb - ‖xb - yb‖ ^ 2) (tb - ‖xb - yb‖ ^ 2 / 4)) :
    L * concaveGapConst s * Real.exp (-1 / 4) *
        (volume (Metric.ball (0 : E) (1 / 8))).toReal * ‖xb - yb‖ ^ (-2 - s) ≤
      (∫ y : E, (v (xb, tb) - v (y, τ)) * masterKernel s (tb - τ) (xb - y)) -
        (∫ y : E, (u (yb, tb) - u (y, τ)) * masterKernel s (tb - τ) (yb - y)) := by
  set n : ℕ := Module.finrank ℝ E
  set ρ : ℝ := ‖xb - yb‖
  have hρ_pos : 0 < ρ := norm_sub_pos_iff.mpr hxy
  have hτ_lt : τ < tb := by nlinarith [hτ.2, sq_pos_of_pos hρ_pos]
  have hδ_lo : ρ ^ 2 / 4 ≤ tb - τ := by linarith [hτ.2]
  have hδ_hi : tb - τ ≤ ρ ^ 2 := by linarith [hτ.1]
  have hδ_pos : 0 < tb - τ := sub_pos.mpr hτ_lt
  have hge := slice_coupling_ge_setIntegral hs₀ hs₁ hv_cont hu_cont
    hv_bdd hu_bdd hxy hmax hτ_lt
  set e : E := ρ⁻¹ • (xb - yb)
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ_pos]
    exact inv_mul_cancel₀ hρ_pos.ne'
  set A : Set E := {z : E | |inner ℝ z e| ≤ ρ / 2}
  have hmA : MeasurableSet A :=
    (isClosed_le (continuous_id.inner continuous_const).abs continuous_const).measurableSet
  set B : Set E := Metric.ball ((3 / 8 * ρ) • e) (ρ / 8)
  have hBA : B ⊆ A := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hinner_diff : inner ℝ z e - 3 / 8 * ρ = inner ℝ (z - (3 / 8 * ρ) • e) e := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he,
        one_pow, mul_one]
    have hcs : |inner ℝ z e - 3 / 8 * ρ| < ρ / 8 := by
      rw [hinner_diff]
      exact (abs_real_inner_le_norm _ e).trans_lt (by rw [he, mul_one]; exact hz)
    obtain ⟨h1, h2⟩ := abs_lt.mp hcs
    change |inner ℝ z e| ≤ ρ / 2
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  set φ_int : E → ℝ := fun z ↦
    (ρ ^ s - ((ρ - 2 * inner ℝ z e) ^ s + (ρ + 2 * inner ℝ z e) ^ s) / 2) *
      masterKernel s (tb - τ) z
  have hφ_int_A : IntegrableOn φ_int A volume := by
    have hcont : ContinuousOn φ_int A := by
      refine ContinuousOn.mul ?_ (continuous_masterKernel s (tb - τ)).continuousOn
      refine continuousOn_const.sub (ContinuousOn.div_const (ContinuousOn.add ?_ ?_) 2)
      · exact (continuousOn_const.sub (continuousOn_const.mul
          (continuous_id.inner continuous_const).continuousOn)).rpow_const
          fun _ _ ↦ Or.inr hs₀.le
      · exact (continuousOn_const.add (continuousOn_const.mul
          (continuous_id.inner continuous_const).continuousOn)).rpow_const
          fun _ _ ↦ Or.inr hs₀.le
    refine ((integrable_masterKernel (E := E) s hδ_pos).const_mul (ρ ^ s)).integrableOn.mono'
      (hcont.aestronglyMeasurable hmA)
      ((ae_restrict_iff' hmA).mpr (Filter.Eventually.of_forall fun z hz ↦ ?_))
    have hz' : |inner ℝ z e| ≤ ρ / 2 := hz
    have ha : |2 * inner ℝ z e| ≤ ρ := by
      rw [abs_mul, abs_of_pos two_pos]; linarith
    have hnn := rpow_symm_nonneg hs₀ hs₁ ha
    have hle : ρ ^ s - ((ρ - 2 * inner ℝ z e) ^ s + (ρ + 2 * inner ℝ z e) ^ s) / 2 ≤
        ρ ^ s := by
      obtain ⟨ha1, ha2⟩ := abs_le.mp ha
      have hp1 : 0 ≤ (ρ - 2 * inner ℝ z e) ^ s := Real.rpow_nonneg (by linarith) s
      have hp2 : 0 ≤ (ρ + 2 * inner ℝ z e) ^ s := Real.rpow_nonneg (by linarith) s
      linarith
    dsimp only [φ_int]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn,
      abs_of_pos (masterKernel_pos hδ_pos z)]
    exact mul_le_mul_of_nonneg_right hle (masterKernel_nonneg hδ_pos.le z)
  have hφ_nn_A : 0 ≤ᵐ[volume.restrict A] φ_int :=
    (ae_restrict_iff' hmA).mpr (Filter.Eventually.of_forall fun z hz ↦ by
      have hz' : |inner ℝ z e| ≤ ρ / 2 := hz
      have ha : |2 * inner ℝ z e| ≤ ρ := by
        rw [abs_mul, abs_of_pos two_pos]; linarith
      exact mul_nonneg (rpow_symm_nonneg hs₀ hs₁ ha) (masterKernel_nonneg hδ_pos.le z))
  have hAB_mono : ∫ z in B, φ_int z ≤ ∫ z in A, φ_int z :=
    setIntegral_mono_set hφ_int_A hφ_nn_A (EventuallySubset.of_subset hBA)
  have hc_s : 0 < concaveGapConst s := concaveGapConst_pos hs₀ hs₁
  set K_pt : ℝ := concaveGapConst s * Real.exp (-1 / 4) * ρ ^ (-((n : ℝ) + 2 + s))
  have hpt_B : ∀ z ∈ B, K_pt ≤ φ_int z := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hinner_diff : inner ℝ z e - 3 / 8 * ρ = inner ℝ (z - (3 / 8 * ρ) • e) e := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he,
        one_pow, mul_one]
    have hcs : |inner ℝ z e - 3 / 8 * ρ| < ρ / 8 := by
      rw [hinner_diff]
      exact (abs_real_inner_le_norm _ e).trans_lt (by rw [he, mul_one]; exact hz)
    obtain ⟨h1, h2⟩ := abs_lt.mp hcs
    have hgap := concaveGap_scale_ge hs₀ hs₁ hρ_pos (a := 2 * inner ℝ z e)
      (by linarith) (by linarith)
    have hnorm_z : ‖z‖ ≤ ρ / 2 := by
      calc ‖z‖ = ‖(3 / 8 * ρ) • e + (z - (3 / 8 * ρ) • e)‖ := by abel_nf
        _ ≤ ‖(3 / 8 * ρ) • e‖ + ‖z - (3 / 8 * ρ) • e‖ := norm_add_le _ _
        _ = 3 / 8 * ρ + ‖z - (3 / 8 * ρ) • e‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), he, mul_one]
        _ ≤ 3 / 8 * ρ + ρ / 8 := by linarith
        _ = ρ / 2 := by ring
    have hnorm_sq : ‖z‖ ^ 2 ≤ ρ ^ 2 / 4 := by
      nlinarith [norm_nonneg z]
    have hexp_ge : Real.exp (-1 / 4) ≤ Real.exp (-‖z‖ ^ 2 / (4 * (tb - τ))) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv : ‖z‖ ^ 2 / (4 * (tb - τ)) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      rw [neg_div, neg_div]
      exact neg_le_neg hdiv
    set γ : ℝ := (n : ℝ) / 2 + 1 + s
    have hγ_nn : 0 ≤ γ := by positivity
    have hden_le : (tb - τ) ^ γ ≤ ρ ^ ((n : ℝ) + 2 + 2 * s) := by
      calc (tb - τ) ^ γ ≤ (ρ ^ 2) ^ γ := Real.rpow_le_rpow hδ_pos.le hδ_hi hγ_nn
        _ = (ρ ^ (2 : ℝ)) ^ γ := by rw [Real.rpow_two]
        _ = ρ ^ ((n : ℝ) + 2 + 2 * s) := by
            rw [← Real.rpow_mul hρ_pos.le]; congr 1; dsimp only [γ]; ring
    have hker_ge : Real.exp (-1 / 4) * ρ ^ (-((n : ℝ) + 2 + 2 * s)) ≤
        masterKernel s (tb - τ) z := by
      rw [masterKernel_apply, Real.rpow_neg hρ_pos.le, ← div_eq_mul_inv]
      calc Real.exp (-1 / 4) / ρ ^ ((n : ℝ) + 2 + 2 * s)
          ≤ Real.exp (-1 / 4) / (tb - τ) ^ γ :=
            div_le_div_of_nonneg_left (Real.exp_nonneg _)
              (Real.rpow_pos_of_pos hδ_pos γ) hden_le
        _ ≤ Real.exp (-‖z‖ ^ 2 / (4 * (tb - τ))) / (tb - τ) ^ γ :=
            div_le_div_of_nonneg_right hexp_ge (Real.rpow_nonneg hδ_pos.le γ)
    have hgap_nn : 0 ≤ ρ ^ s - ((ρ - 2 * inner ℝ z e) ^ s + (ρ + 2 * inner ℝ z e) ^ s) / 2 :=
      (mul_nonneg hc_s.le (Real.rpow_nonneg hρ_pos.le s)).trans hgap
    have hmul := mul_le_mul hgap hker_ge (by positivity) hgap_nn
    calc K_pt
        = concaveGapConst s * Real.exp (-1 / 4) *
            (ρ ^ s * ρ ^ (-((n : ℝ) + 2 + 2 * s))) := by
            dsimp only [K_pt]
            rw [← Real.rpow_add hρ_pos]
            congr 2; ring
      _ = (concaveGapConst s * ρ ^ s) *
            (Real.exp (-1 / 4) * ρ ^ (-((n : ℝ) + 2 + 2 * s))) := by ring
      _ ≤ φ_int z := hmul
  have hB_fin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hconst_int : IntegrableOn (fun _ : E ↦ K_pt) B volume :=
    integrableOn_const (hs := hB_fin)
  have hB_ge : K_pt * (volume B).toReal ≤ ∫ z in B, φ_int z := by
    have h1 := setIntegral_mono_on hconst_int (hφ_int_A.mono_set hBA) measurableSet_ball hpt_B
    rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm] at h1
    exact h1
  set ω : ℝ := (volume (Metric.ball (0 : E) (1 / 8))).toReal
  have hvol_B : (volume B).toReal = ρ ^ (n : ℝ) * ω := by
    have hhaar := Measure.addHaar_ball_mul_of_pos (μ := (volume : Measure E))
      ((3 / 8 * ρ) • e) hρ_pos (1 / 8)
    rw [show ρ * (1 / 8) = ρ / 8 by ring] at hhaar
    change (volume (Metric.ball ((3 / 8 * ρ) • e) (ρ / 8))).toReal = _
    rw [hhaar, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hρ_pos.le n),
      Real.rpow_natCast]
  have hC_eq : L * (K_pt * (volume B).toReal) =
      L * concaveGapConst s * Real.exp (-1 / 4) * ω * ρ ^ (-2 - s) := by
    rw [hvol_B]
    dsimp only [K_pt]
    calc L * (concaveGapConst s * Real.exp (-1 / 4) * ρ ^ (-((n : ℝ) + 2 + s)) *
            (ρ ^ (n : ℝ) * ω))
        = L * concaveGapConst s * Real.exp (-1 / 4) * ω *
            (ρ ^ (-((n : ℝ) + 2 + s)) * ρ ^ (n : ℝ)) := by ring
      _ = L * concaveGapConst s * Real.exp (-1 / 4) * ω * ρ ^ (-2 - s) := by
          rw [← Real.rpow_add hρ_pos]; congr 2; ring
  have hmul_L := mul_le_mul_of_nonneg_left (hB_ge.trans hAB_mono) hL
  rw [hC_eq] at hmul_L
  exact hmul_L.trans hge

private theorem coupling_contradiction
    {s α MF C_η L : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α) (hL_pos : 0 < L)
    (hκL : 2 * MF + C_η + 1 ≤
      (masterConst (Module.finrank ℝ E) s * concaveGapConst s * Real.exp (-1 / 4) *
        (volume (Metric.ball (0 : E) (1 / 8))).toReal * (3 / 4)) * L)
    {v u : E × ℝ → ℝ}
    (hv_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ v)
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ u)
    (hv_slow : MemSlowlyIncreasing s v) (hu_slow : MemSlowlyIncreasing s u)
    {Mv Mu : ℝ} (hv_bdd : ∀ p : E × ℝ, |v p| ≤ Mv) (hu_bdd : ∀ p : E × ℝ, |u p| ≤ Mu)
    {xb yb : E} {tb : ℝ} (hxy_ne : xb ≠ yb) (hρ_lt_one : ‖xb - yb‖ < 1)
    (hmax : ∀ x y : E, ∀ τ : ℝ,
      v (x, τ) - u (y, τ) - L * ‖x - y‖ ^ s ≤
        v (xb, tb) - u (yb, tb) - L * ‖xb - yb‖ ^ s)
    (hupper : masterOperator s v (xb, tb) - masterOperator s u (yb, tb) ≤ 2 * MF + C_η) :
    False := by
  set n : ℕ := Module.finrank ℝ E
  set ρ : ℝ := ‖xb - yb‖
  have hρ_pos : 0 < ρ := norm_sub_pos_iff.mpr hxy_ne
  set c_s : ℝ := concaveGapConst s
  set ω : ℝ := (volume (Metric.ball (0 : E) (1 / 8))).toReal
  have hv_cont : Continuous v := continuousOn_univ.mp hv_loc.continuousOn
  have hu_cont : Continuous u := continuousOn_univ.mp hu_loc.continuousOn
  have hmc_pos : 0 < masterConst n s := masterConst_pos n hs₀ hs₁
  set gv : ℝ → ℝ := fun τ ↦
    ∫ y : E, (v (xb, tb) - v (y, τ)) * masterKernel s (tb - τ) (xb - y)
  set gu : ℝ → ℝ := fun τ ↦
    ∫ y : E, (u (yb, tb) - u (y, τ)) * masterKernel s (tb - τ) (yb - y)
  have hgv_int : IntegrableOn gv (Set.Iio tb) volume :=
    integrableOn_masterOperator_slices hs₀ hs₁ hα hv_loc hv_slow (mem_univ (xb, tb))
  have hgu_int : IntegrableOn gu (Set.Iio tb) volume :=
    integrableOn_masterOperator_slices hs₀ hs₁ hα hu_loc hu_slow (mem_univ (yb, tb))
  have hg_diff_int : IntegrableOn (fun τ ↦ gv τ - gu τ) (Set.Iio tb) volume :=
    hgv_int.sub hgu_int
  have hslice_nn : ∀ τ ∈ Set.Iio tb, 0 ≤ gv τ - gu τ := fun τ hτ ↦
    slice_coupling_nonneg hs₀ hs₁ hL_pos.le hv_cont hu_cont hv_bdd hu_bdd hxy_ne hmax hτ
  set Iρ : Set ℝ := Set.Icc (tb - ρ ^ 2) (tb - ρ ^ 2 / 4)
  have hIρ_sub : Iρ ⊆ Set.Iio tb := fun τ hτ ↦ by
    rw [mem_Iio]; nlinarith [hτ.2, sq_pos_of_pos hρ_pos]
  set C_slice : ℝ := L * c_s * Real.exp (-1 / 4) * ω * ρ ^ (-2 - s)
  have hslice_Iρ : ∀ τ ∈ Iρ, C_slice ≤ gv τ - gu τ := fun τ hτ ↦
    slice_coupling_Icc_ge hs₀ hs₁ hL_pos.le hv_cont hu_cont hv_bdd hu_bdd hxy_ne hmax hτ
  have htime_mono : ∫ τ in Iρ, (gv τ - gu τ) ≤ ∫ τ in Set.Iio tb, (gv τ - gu τ) :=
    setIntegral_mono_set hg_diff_int
      ((ae_restrict_iff' measurableSet_Iio).mpr (Filter.Eventually.of_forall hslice_nn))
      (EventuallySubset.of_subset hIρ_sub)
  have hIρ_int : C_slice * ((3 / 4) * ρ ^ 2) ≤ ∫ τ in Iρ, (gv τ - gu τ) := by
    have hconst_Iρ : IntegrableOn (fun _ : ℝ ↦ C_slice) Iρ volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have h1 := setIntegral_mono_on hconst_Iρ (hg_diff_int.mono_set hIρ_sub)
      measurableSet_Icc hslice_Iρ
    have hvol_Iρ : (volume Iρ).toReal = (3 / 4) * ρ ^ 2 := by
      dsimp only [Iρ]
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by nlinarith [sq_nonneg ρ])]
      ring
    rw [setIntegral_const, Measure.real, smul_eq_mul, hvol_Iρ, mul_comm] at h1
    exact h1
  have hmaster_diff :
      masterOperator s v (xb, tb) - masterOperator s u (yb, tb) =
        masterConst n s * ∫ τ in Set.Iio tb, (gv τ - gu τ) := by
    rw [masterOperator_apply, masterOperator_apply, ← mul_sub, ← integral_sub hgv_int hgu_int]
  have hρ_inv_s : 1 ≤ ρ ^ (-s) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ_pos hρ_lt_one.le (by linarith)
  have hc_s_nn : 0 ≤ c_s := (concaveGapConst_pos hs₀ hs₁).le
  have hω_nn : 0 ≤ ω := ENNReal.toReal_nonneg
  have hκ_prod_nn : 0 ≤ (masterConst n s * c_s * Real.exp (-1 / 4) * ω * (3 / 4)) * L := by
    have hmc_nn : 0 ≤ masterConst n s := hmc_pos.le
    positivity
  have hlower : 2 * MF + C_η + 1 ≤
      masterOperator s v (xb, tb) - masterOperator s u (yb, tb) := by
    calc 2 * MF + C_η + 1
        ≤ (masterConst n s * c_s * Real.exp (-1 / 4) * ω * (3 / 4)) * L := hκL
      _ ≤ (masterConst n s * c_s * Real.exp (-1 / 4) * ω * (3 / 4)) * L * ρ ^ (-s) :=
          le_mul_of_one_le_right hκ_prod_nn hρ_inv_s
      _ = masterConst n s * (C_slice * ((3 / 4) * ρ ^ 2)) := by
          dsimp only [C_slice]
          have hpow : ρ ^ (-2 - s) * ρ ^ 2 = ρ ^ (-s) := by
            rw [← Real.rpow_two, ← Real.rpow_add hρ_pos]; congr 1; ring
          calc (masterConst n s * c_s * Real.exp (-1 / 4) * ω * (3 / 4)) * L * ρ ^ (-s)
              = masterConst n s * L * c_s * Real.exp (-1 / 4) * ω * (3 / 4) *
                  (ρ ^ (-2 - s) * ρ ^ 2) := by rw [hpow]; ring
            _ = masterConst n s *
                  (L * c_s * Real.exp (-1 / 4) * ω * ρ ^ (-2 - s) * ((3 / 4) * ρ ^ 2)) := by
                ring
      _ ≤ masterConst n s * ∫ τ in Set.Iio tb, (gv τ - gu τ) :=
          mul_le_mul_of_nonneg_left (hIρ_int.trans htime_mono) hmc_pos.le
      _ = masterOperator s v (xb, tb) - masterOperator s u (yb, tb) := hmaster_diff.symm
  linarith

/-- **Uniform global spatial `C^s` regularity**: for `s ∈ (0, 1)` and bounds `Mu, MF ≥ 0`, there
exists a constant `L ≥ 0` depending only on `E`, `s`, `Mu`, and `MF` such that every function
`u : E × ℝ → ℝ` belonging to `ParabolicHolder.IsLocalParabolicHolder α Set.univ` (for any `α > s`)
with `|u| ≤ Mu` and `|masterOperator s u| ≤ MF` satisfies
`|u (x, t) - u (y, t)| ≤ L * ‖x - y‖ ^ s` for all `x, y ∈ E` and `t ∈ ℝ`. -/
theorem exists_uniform_spatial_holder_of_bdd_masterOperator
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Mu MF : ℝ} (hMu : 0 ≤ Mu) (hMF : 0 ≤ MF) :
    ∃ L ≥ 0, ∀ {α : ℝ}, s < α → ∀ {u : E × ℝ → ℝ},
      ParabolicHolder.IsLocalParabolicHolder α Set.univ u →
      (∀ p : E × ℝ, |u p| ≤ Mu) →
      (∀ p : E × ℝ, |masterOperator s u p| ≤ MF) →
      ∀ x y : E, ∀ t : ℝ, |u (x, t) - u (y, t)| ≤ L * ‖x - y‖ ^ s := by
  by_cases hE : Nontrivial E
  · have : Nontrivial E := hE
    obtain ⟨η₀, hη₀_smooth, hη₀_cpt, hη₀_tsupp, hη₀_Icc, hη₀_one⟩ :=
      exists_smooth_spacetime_cutoff (E := E)
    obtain ⟨C_η, hC_η₀, hC_η⟩ :=
      exists_bdd_masterOperator_of_contDiff_hasCompactSupport hs₀ hs₁ hη₀_smooth hη₀_cpt
    set n : ℕ := Module.finrank ℝ E
    set c_s : ℝ := concaveGapConst s
    have hc_s : 0 < c_s := concaveGapConst_pos hs₀ hs₁
    set ω : ℝ := (volume (Metric.ball (0 : E) (1 / 8))).toReal
    have hω : 0 < ω :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) (by norm_num)).ne'
        measure_ball_lt_top.ne
    set κ : ℝ := masterConst n s * c_s * Real.exp (-1 / 4) * ω * (3 / 4)
    have hmc_pos : 0 < masterConst n s := masterConst_pos n hs₀ hs₁
    have hκ_pos : 0 < κ := by positivity
    set L : ℝ := max (2 * Mu + 2) ((2 * MF + C_η + 1) / κ)
    have hL_ge_Mu : 2 * Mu + 2 ≤ L := le_max_left _ _
    have hL_ge_MF : (2 * MF + C_η + 1) / κ ≤ L := le_max_right _ _
    have hnum_pos : 0 < 2 * MF + C_η + 1 := by linarith
    have hL_pos : 0 < L := (div_pos hnum_pos hκ_pos).trans_le hL_ge_MF
    refine ⟨L, hL_pos.le, fun {α} hα {u} hu_loc hu_bdd hF_bdd ↦ ?_⟩
    suffices hone : ∀ x y : E, ∀ t : ℝ, u (x, t) - u (y, t) ≤ L * ‖x - y‖ ^ s by
      intro x y t
      rw [abs_le]
      refine ⟨?_, hone x y t⟩
      have hsym := hone y x t
      rw [norm_sub_rev] at hsym
      linarith
    by_contra hnot
    push Not at hnot
    obtain ⟨x₁, y₁, t₁, hgt₁⟩ := hnot
    let Φ₀ : E × E × ℝ → ℝ := fun q ↦
      u (q.1, q.2.2) - u (q.2.1, q.2.2) - L * ‖q.1 - q.2.1‖ ^ s
    have hΦ₀_pos : 0 < Φ₀ (x₁, y₁, t₁) := by dsimp only [Φ₀]; linarith
    have hΦ₀_bdd : BddAbove (Set.range Φ₀) := by
      refine ⟨2 * Mu, ?_⟩
      rintro _ ⟨q, rfl⟩
      dsimp only [Φ₀]
      have h1 := (le_abs_self _).trans (hu_bdd (q.1, q.2.2))
      have h2 := (neg_le_abs _).trans (hu_bdd (q.2.1, q.2.2))
      have h3 : 0 ≤ L * ‖q.1 - q.2.1‖ ^ s :=
        mul_nonneg hL_pos.le (Real.rpow_nonneg (norm_nonneg _) s)
      linarith
    set S : ℝ := sSup (Set.range Φ₀)
    have hS_pos : 0 < S := hΦ₀_pos.trans_le (le_csSup hΦ₀_bdd ⟨(x₁, y₁, t₁), rfl⟩)
    set ε : ℝ := min (S / 2) 1
    have hε_pos : 0 < ε := lt_min (half_pos hS_pos) zero_lt_one
    have hε_le_half : ε ≤ S / 2 := min_le_left _ _
    have hε_le_one : ε ≤ 1 := min_le_right _ _
    have hrange_ne : (Set.range Φ₀).Nonempty := ⟨Φ₀ (x₁, y₁, t₁), ⟨(x₁, y₁, t₁), rfl⟩⟩
    obtain ⟨_, ⟨⟨x₀, y₀, t₀⟩, rfl⟩, hq₀_gt⟩ :=
      exists_lt_of_lt_csSup hrange_ne (by linarith : S - ε < S)
    let η_shift : E × ℝ → ℝ := fun p ↦ η₀ (p.1 + (-x₀), p.2 + (-t₀))
    let v : E × ℝ → ℝ := u + ε • η_shift
    let Ψ : E × E × ℝ → ℝ := fun q ↦
      v (q.1, q.2.2) - u (q.2.1, q.2.2) - L * ‖q.1 - q.2.1‖ ^ s
    have hη₀_zero : η₀ (0, 0) = 1 :=
      hη₀_one (0, 0) ⟨Metric.mem_ball_self (by norm_num), by norm_num⟩
    have hΨ_q₀ : S < Ψ (x₀, y₀, t₀) := by
      have hv_q₀ : v (x₀, t₀) = u (x₀, t₀) + ε := by
        simp [v, η_shift, hη₀_zero]
      dsimp only [Ψ]
      rw [hv_q₀]
      dsimp only [Φ₀] at hq₀_gt
      linarith
    let ΦK : E × E × ℝ → E × E × ℝ := fun r ↦ (r.1, r.1 + r.2.1, r.2.2)
    set K₀ : Set (E × E × ℝ) :=
      Metric.closedBall x₀ 1 ×ˢ Metric.closedBall (0 : E) 1 ×ˢ Set.Icc (t₀ - 1) (t₀ + 1)
    set K : Set (E × E × ℝ) := ΦK '' K₀
    have hK_cpt : IsCompact K := by
      have hK₀_cpt : IsCompact K₀ :=
        (isCompact_closedBall x₀ 1).prod ((isCompact_closedBall (0 : E) 1).prod isCompact_Icc)
      have hΦK_cont : Continuous ΦK :=
        continuous_fst.prodMk ((continuous_fst.add (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd))
      exact hK₀_cpt.image hΦK_cont
    have hΨ_outside : ∀ q : E × E × ℝ, q ∉ K → Ψ q ≤ S := fun q hqK ↦ by
      by_cases hcyl : q.1 ∈ Metric.closedBall x₀ 1 ∧ q.2.2 ∈ Set.Icc (t₀ - 1) (t₀ + 1)
      · have hdist_gt : 1 < ‖q.1 - q.2.1‖ := by
          by_contra hle
          push Not at hle
          apply hqK
          refine ⟨(q.1, q.2.1 - q.1, q.2.2), ⟨hcyl.1, ?_, hcyl.2⟩, ?_⟩
          · rw [Metric.mem_closedBall, dist_zero_right, norm_sub_rev]; exact hle
          · ext <;> simp [ΦK]
        have hrpow_ge : 1 ≤ ‖q.1 - q.2.1‖ ^ s := Real.one_le_rpow hdist_gt.le hs₀.le
        have hL_le : L ≤ L * ‖q.1 - q.2.1‖ ^ s := by nlinarith
        have hv_le : v (q.1, q.2.2) ≤ Mu + 1 := by
          have h1 := (le_abs_self _).trans (hu_bdd (q.1, q.2.2))
          have h2 := (hη₀_Icc (q.1 + -x₀, q.2.2 + -t₀)).2
          have h3 := (hη₀_Icc (q.1 + -x₀, q.2.2 + -t₀)).1
          dsimp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, η_shift]
          nlinarith
        have hu_le := (neg_le_abs _).trans (hu_bdd (q.2.1, q.2.2))
        dsimp only [Ψ]
        linarith
      · have hη_eq_zero : η_shift (q.1, q.2.2) = 0 := by
          by_contra hne
          have hmem := hη₀_tsupp (subset_tsupport η₀ (Function.mem_support.mpr hne))
          obtain ⟨hx_b, ht_b⟩ := hmem
          rw [Metric.mem_ball, dist_zero_right, ← sub_eq_add_neg, ← dist_eq_norm] at hx_b
          rw [mem_Ioo, ← sub_eq_add_neg] at ht_b
          exact hcyl ⟨Metric.mem_closedBall.mpr hx_b.le, ⟨by linarith, by linarith⟩⟩
        have hΨ_eq : Ψ q = Φ₀ q := by
          dsimp only [Ψ, Φ₀, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [hη_eq_zero, mul_zero, add_zero]
        rw [hΨ_eq]
        exact le_csSup hΦ₀_bdd ⟨q, rfl⟩
    have hq₀_mem_K : (x₀, y₀, t₀) ∈ K := by
      by_contra hnotK
      linarith [hΨ_outside (x₀, y₀, t₀) hnotK]
    have hu_cont : Continuous u := continuousOn_univ.mp hu_loc.continuousOn
    have hη_shift_smooth : ContDiff ℝ (⊤ : ℕ∞) η_shift :=
      hη₀_smooth.comp ((contDiff_fst.add contDiff_const).prodMk
        (contDiff_snd.add contDiff_const))
    have hv_cont : Continuous v :=
      hu_cont.add (continuous_const.mul hη_shift_smooth.continuous)
    have hΨ_cont : Continuous Ψ :=
      ((hv_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).sub
        (hu_cont.comp ((continuous_fst.comp continuous_snd).prodMk
          (continuous_snd.comp continuous_snd)))).sub
        (continuous_const.mul (((continuous_fst.sub
          (continuous_fst.comp continuous_snd)).norm).rpow_const fun _ ↦ Or.inr hs₀.le))
    obtain ⟨⟨xb, yb, tb⟩, _, hqb_max_K⟩ :=
      hK_cpt.exists_isMaxOn ⟨(x₀, y₀, t₀), hq₀_mem_K⟩ hΨ_cont.continuousOn
    have hΨ_qb_gt : S < Ψ (xb, yb, tb) :=
      hΨ_q₀.trans_le (hqb_max_K hq₀_mem_K)
    have hΨ_global_max : ∀ x y : E, ∀ τ : ℝ, Ψ (x, y, τ) ≤ Ψ (xb, yb, tb) := fun x y τ ↦ by
      by_cases hmem : (x, y, τ) ∈ K
      · exact hqb_max_K hmem
      · exact (hΨ_outside (x, y, τ) hmem).trans hΨ_qb_gt.le
    have hxy_ne : xb ≠ yb := by
      intro heq
      subst heq
      have h0 : Ψ (xb, xb, tb) ≤ ε := by
        dsimp only [Ψ, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [sub_self, norm_zero, Real.zero_rpow hs₀.ne', mul_zero, sub_zero]
        have hη_le := (hη₀_Icc (xb + -x₀, tb + -t₀)).2
        nlinarith
      linarith
    set ρ : ℝ := ‖xb - yb‖
    have hρ_lt_one : ρ < 1 := by
      by_contra hge
      push Not at hge
      have hrpow_ge : 1 ≤ ρ ^ s := Real.one_le_rpow hge hs₀.le
      have hL_le : L ≤ L * ρ ^ s := by nlinarith
      have hv_le : v (xb, tb) ≤ Mu + 1 := by
        have h1 := (le_abs_self _).trans (hu_bdd (xb, tb))
        have h2 := (hη₀_Icc (xb + -x₀, tb + -t₀)).2
        have h3 := (hη₀_Icc (xb + -x₀, tb + -t₀)).1
        dsimp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, η_shift]
        nlinarith
      have hu_le := (neg_le_abs _).trans (hu_bdd (yb, tb))
      have hΨ_le : Ψ (xb, yb, tb) ≤ -1 := by
        dsimp only [Ψ, ρ] at hL_le ⊢
        linarith
      linarith
    have hu_slow : MemSlowlyIncreasing s u :=
      MemSlowlyIncreasing.of_bounded hs₀ hu_cont.aestronglyMeasurable hu_bdd
    have hη_shift_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ η_shift :=
      ParabolicHolder.IsLocalParabolicHolder.of_contDiff (hs₀.trans hα) hη_shift_smooth
    have hη_shift_bdd : ∀ p : E × ℝ, |η_shift p| ≤ 1 := fun p ↦ by
      obtain ⟨h1, h2⟩ := hη₀_Icc (p.1 + -x₀, p.2 + -t₀)
      exact abs_le.mpr ⟨by linarith, h2⟩
    have hη_shift_slow : MemSlowlyIncreasing s η_shift :=
      MemSlowlyIncreasing.of_bounded hs₀ hη_shift_smooth.continuous.aestronglyMeasurable
        hη_shift_bdd
    have hv_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ v :=
      hu_loc.add (hη_shift_loc.smul ε)
    have hv_slow : MemSlowlyIncreasing s v :=
      hu_slow.add (hη_shift_slow.smul ε)
    have hv_bdd : ∀ p : E × ℝ, |v p| ≤ Mu + 1 := fun p ↦ by
      obtain ⟨h1, h2⟩ := abs_le.mp (hu_bdd p)
      obtain ⟨h3, h4⟩ := abs_le.mp (hη_shift_bdd p)
      dsimp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [abs_le]
      exact ⟨by nlinarith, by nlinarith⟩
    have hupper : masterOperator s v (xb, tb) - masterOperator s u (yb, tb) ≤ 2 * MF + C_η := by
      have hadd := masterOperator_add hs₀ hs₁ hα hu_loc hu_slow
        (hη_shift_loc.smul ε) (hη_shift_slow.smul ε) (mem_univ (xb, tb))
      have hsmul := masterOperator_smul s ε η_shift (xb, tb)
      have hshift := masterOperator_comp_add_right s (-x₀) (-t₀) η₀ (xb, tb)
      change masterOperator s v (xb, tb) = _ at hadd
      rw [hadd, hsmul, hshift]
      have h1 := (le_abs_self _).trans (hF_bdd (xb, tb))
      have h2 := (neg_le_abs _).trans (hF_bdd (yb, tb))
      have h3 := (le_abs_self _).trans (hC_η (xb + -x₀, tb + -t₀))
      nlinarith
    have hκL : 2 * MF + C_η + 1 ≤ κ * L := by
      have h1 : 2 * MF + C_η + 1 ≤ L * κ := (div_le_iff₀ hκ_pos).mp hL_ge_MF
      linarith
    exact coupling_contradiction hs₀ hs₁ hα hL_pos hκL hv_loc hu_loc hv_slow hu_slow
      hv_bdd hu_bdd hxy_ne hρ_lt_one hΨ_global_max hupper
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hE
    refine ⟨0, le_rfl, fun {_} _ {u} _ _ _ x y t ↦ ?_⟩
    rw [Subsingleton.elim x y, sub_self, abs_zero, zero_mul]

/-- **Global spatial `C^s` regularity**: if `0 < s < 1`, `s < α`, `u : E × ℝ → ℝ` belongs to
`ParabolicHolder.IsLocalParabolicHolder α Set.univ`, and both `u` and `masterOperator s u` are
globally bounded on `E × ℝ`, then `u` is globally spatially `s`-Hölder uniformly in time. -/
theorem exists_spatial_holder_of_bdd_masterOperator
    {s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {u : E × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ u)
    {Mu MF : ℝ} (hMu : 0 ≤ Mu) (hMF : 0 ≤ MF)
    (hu_bdd : ∀ p : E × ℝ, |u p| ≤ Mu)
    (hF_bdd : ∀ p : E × ℝ, |masterOperator s u p| ≤ MF) :
    ∃ L ≥ 0, ∀ x y : E, ∀ t : ℝ, |u (x, t) - u (y, t)| ≤ L * ‖x - y‖ ^ s := by
  obtain ⟨L, hL₀, hL⟩ :=
    exists_uniform_spatial_holder_of_bdd_masterOperator (E := E) hs₀ hs₁ hMu hMF
  exact ⟨L, hL₀, hL hα hu_loc hu_bdd hF_bdd⟩

end CouplingRegularity

/-! ### Uniform Spatial Equicontinuity Across Space-Time Translates -/

section Equicontinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Uniform spatial equicontinuity**: under the hypotheses of
`exists_spatial_holder_of_bdd_masterOperator`, the family of space-time translates
`(p : E × ℝ) ↦ (z : E) ↦ u (z + p.1, p.2)` is uniformly equicontinuous on `E`. -/
theorem uniformEquicontinuous_of_bdd_masterOperator
    {s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {u : E × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ u)
    {Mu MF : ℝ} (hMu : 0 ≤ Mu) (hMF : 0 ≤ MF)
    (hu_bdd : ∀ p : E × ℝ, |u p| ≤ Mu)
    (hF_bdd : ∀ p : E × ℝ, |masterOperator s u p| ≤ MF) :
    UniformEquicontinuous (fun (p : E × ℝ) (z : E) ↦ u (z + p.1, p.2)) := by
  obtain ⟨L, hL₀, hL⟩ :=
    exists_spatial_holder_of_bdd_masterOperator hs₀ hs₁ hα hu_loc hMu hMF hu_bdd hF_bdd
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  have hden_pos : 0 < 2 * (L + 1) := by positivity
  have hquot_pos : 0 < ε / (2 * (L + 1)) := div_pos hε hden_pos
  set δ : ℝ := (ε / (2 * (L + 1))) ^ (1 / s)
  refine ⟨δ, Real.rpow_pos_of_pos hquot_pos (1 / s), fun z₁ z₂ hz p ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hz
  have hshift : ‖(z₁ + p.1) - (z₂ + p.1)‖ = ‖z₁ - z₂‖ := add_sub_add_right_eq_sub z₁ z₂ p.1 ▸ rfl
  have hδ_pow : δ ^ s = ε / (2 * (L + 1)) := by
    dsimp only [δ]
    rw [← Real.rpow_mul hquot_pos.le, one_div_mul_cancel hs₀.ne', Real.rpow_one]
  calc |u (z₁ + p.1, p.2) - u (z₂ + p.1, p.2)|
      ≤ L * ‖(z₁ + p.1) - (z₂ + p.1)‖ ^ s := hL (z₁ + p.1) (z₂ + p.1) p.2
    _ = L * ‖z₁ - z₂‖ ^ s := by rw [hshift]
    _ ≤ (L + 1) * δ ^ s := by
        have hr : ‖z₁ - z₂‖ ^ s ≤ δ ^ s :=
          Real.rpow_le_rpow (norm_nonneg _) hz.le hs₀.le
        exact mul_le_mul (by linarith) hr (Real.rpow_nonneg (norm_nonneg _) s) (by linarith)
    _ = ε / 2 := by rw [hδ_pow]; field_simp [hden_pos.ne']
    _ < ε := half_lt_self hε

end Equicontinuity

/-! ### Base-Case Witnesses and Hypothesis Sharpness -/

section BaseCasesAndSharpness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Base-case check: every constant space-time function satisfies the global spatial `s`-Hölder
bound with constant `0`. -/
theorem spatial_holder_const (s c : ℝ) :
    ∀ x y : E, ∀ t : ℝ,
      |(fun _ : E × ℝ ↦ c) (x, t) - (fun _ : E × ℝ ↦ c) (y, t)| ≤ 0 * ‖x - y‖ ^ s := by
  intro x y _
  simp

/-- Every smooth compactly supported space-time function `η : E × ℝ → ℝ` satisfies the global
spatial `C^s` estimate uniformly in time (`s ∈ (0, 1)`), instantiating
`exists_spatial_holder_of_bdd_masterOperator` unconditionally. -/
theorem exists_spatial_holder_of_contDiff_hasCompactSupport
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {η : E × ℝ → ℝ}
    (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η) (hη_cpt : HasCompactSupport η) :
    ∃ L ≥ 0, ∀ x y : E, ∀ t : ℝ, |η (x, t) - η (y, t)| ≤ L * ‖x - y‖ ^ s := by
  have hη_loc : ParabolicHolder.IsLocalParabolicHolder 1 Set.univ η :=
    ParabolicHolder.IsLocalParabolicHolder.of_contDiff zero_lt_one hη_smooth
  obtain ⟨M₀, hM₀⟩ := hη_cpt.exists_bound_of_continuous hη_smooth.continuous
  obtain ⟨MF, hMF₀, hMF⟩ :=
    exists_bdd_masterOperator_of_contDiff_hasCompactSupport hs₀ hs₁ hη_smooth hη_cpt
  exact exists_spatial_holder_of_bdd_masterOperator hs₀ hs₁ hs₁ hη_loc
    (le_max_left 0 M₀) hMF₀
    (fun p ↦ (Real.norm_eq_abs (η p)).symm.trans_le ((hM₀ p).trans (le_max_right 0 M₀)))
    hMF

/-- Over any nontrivial space `E`, there exists a spatially non-constant smooth function
`u : E × ℝ → ℝ` (`u (0, 0) = 1` and `u (x, 0) = 0` for some `x : E`, vanishing outside the unit
parabolic cylinder) that jointly satisfies all hypotheses and the conclusion of
`exists_spatial_holder_of_bdd_masterOperator`. -/
theorem exists_nonconst_bdd_masterOperator_spatial_holder [Nontrivial E]
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ u : E × ℝ → ℝ,
      u (0, 0) = 1 ∧ (∃ x : E, u (x, 0) = 0) ∧
      ParabolicHolder.IsLocalParabolicHolder 1 Set.univ u ∧
      (∀ p : E × ℝ, |u p| ≤ 1) ∧
      (∃ MF ≥ 0, ∀ p : E × ℝ, |masterOperator s u p| ≤ MF) ∧
      (∃ L ≥ 0, ∀ x y : E, ∀ t : ℝ, |u (x, t) - u (y, t)| ≤ L * ‖x - y‖ ^ s) := by
  obtain ⟨η₀, hη₀_smooth, hη₀_cpt, hη₀_tsupp, hη₀_Icc, hη₀_one⟩ :=
    exists_smooth_spacetime_cutoff (E := E)
  have hη₀_loc : ParabolicHolder.IsLocalParabolicHolder 1 Set.univ η₀ :=
    ParabolicHolder.IsLocalParabolicHolder.of_contDiff zero_lt_one hη₀_smooth
  have hη₀_bdd : ∀ p : E × ℝ, |η₀ p| ≤ 1 := fun p ↦
    abs_le.mpr ⟨by linarith [(hη₀_Icc p).1], (hη₀_Icc p).2⟩
  obtain ⟨MF, hMF₀, hMF⟩ :=
    exists_bdd_masterOperator_of_contDiff_hasCompactSupport hs₀ hs₁ hη₀_smooth hη₀_cpt
  have hzero : ∃ x : E, η₀ (x, 0) = 0 := by
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
    refine ⟨(2 / ‖x₀‖) • x₀, ?_⟩
    by_contra hne
    have hmem := hη₀_tsupp (subset_tsupport η₀ (Function.mem_support.mpr hne))
    have hnorm : ‖(2 / ‖x₀‖) • x₀‖ = 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hx₀_pos.ne']
    have hlt := Metric.mem_ball.mp hmem.1
    rw [dist_zero_right, hnorm] at hlt
    linarith
  exact ⟨η₀, hη₀_one (0, 0) ⟨Metric.mem_ball_self (by norm_num), by norm_num⟩, hzero,
    hη₀_loc, hη₀_bdd, ⟨MF, hMF₀, hMF⟩,
    exists_spatial_holder_of_bdd_masterOperator hs₀ hs₁ hs₁ hη₀_loc zero_le_one hMF₀
      hη₀_bdd hMF⟩

/-- The bounded smooth oscillating function `p ↦ Real.sin ((1 + p.2 ^ 2) * p.1)` on `ℝ × ℝ`
belongs to `ParabolicHolder.IsLocalParabolicHolder α Set.univ` for every `α > 0`. -/
theorem isLocalParabolicHolder_sin_one_add_sq_mul {α : ℝ} (hα : 0 < α) :
    ParabolicHolder.IsLocalParabolicHolder α Set.univ
      (fun p : ℝ × ℝ ↦ Real.sin ((1 + p.2 ^ 2) * p.1)) :=
  ParabolicHolder.IsLocalParabolicHolder.of_contDiff hα
    (Real.contDiff_sin.comp ((contDiff_const.add (contDiff_snd.pow 2)).mul contDiff_fst))

/-- **Hypothesis sharpness (`not_exists_spatial_holder_of_unbdd_time`)**: although
`(x, t) ↦ Real.sin ((1 + t ^ 2) * x)` is globally bounded by `1` and locally parabolically Hölder
of every order `α > 0` on `ℝ × ℝ`, it fails to satisfy a global uniform-in-time spatial `C^γ`
bound for every `γ > 0`. -/
theorem not_exists_spatial_holder_of_unbdd_time {γ : ℝ} (hγ : 0 < γ) :
    ¬ ∃ L ≥ 0, ∀ x y t : ℝ,
      |Real.sin ((1 + t ^ 2) * x) - Real.sin ((1 + t ^ 2) * y)| ≤ L * |x - y| ^ γ := by
  rintro ⟨L, hL₀, hL⟩
  have hden_pos : 0 < 2 * (L + 1) := by positivity
  have hquot_pos : 0 < 1 / (2 * (L + 1)) := div_pos zero_lt_one hden_pos
  set δ : ℝ := (1 / (2 * (L + 1))) ^ (1 / γ)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hquot_pos (1 / γ)
  set t : ℝ := (Real.pi / 2) / δ + 1
  have ht_gt : (Real.pi / 2) / δ < 1 + t ^ 2 := by
    have hq_pos : 0 < (Real.pi / 2) / δ := div_pos Real.pi_div_two_pos hδ_pos
    dsimp only [t]
    nlinarith
  have h1t_pos : 0 < 1 + t ^ 2 := by positivity
  set x : ℝ := (Real.pi / 2) / (1 + t ^ 2)
  have hx_pos : 0 < x := div_pos Real.pi_div_two_pos h1t_pos
  have hx_lt_δ : x < δ := by
    dsimp only [x]
    rw [div_lt_iff₀ h1t_pos]
    have hmul := (div_lt_iff₀ hδ_pos).mp ht_gt
    linarith
  have hval := hL x 0 t
  have hlhs : |Real.sin ((1 + t ^ 2) * x) - Real.sin ((1 + t ^ 2) * 0)| = 1 := by
    have hmul : (1 + t ^ 2) * x = Real.pi / 2 := by
      dsimp only [x]; exact mul_div_cancel₀ (Real.pi / 2) h1t_pos.ne'
    rw [hmul, mul_zero, Real.sin_pi_div_two, Real.sin_zero, sub_zero, abs_one]
  have hδ_pow : δ ^ γ = 1 / (2 * (L + 1)) := by
    dsimp only [δ]
    rw [← Real.rpow_mul hquot_pos.le, one_div_mul_cancel hγ.ne', Real.rpow_one]
  have hrhs : L * |x - 0| ^ γ ≤ 1 / 2 := by
    rw [sub_zero, abs_of_pos hx_pos]
    calc L * x ^ γ ≤ (L + 1) * δ ^ γ :=
          mul_le_mul (by linarith) (Real.rpow_le_rpow hx_pos.le hx_lt_δ.le hγ.le)
            (Real.rpow_nonneg hx_pos.le γ) (by linarith)
      _ = 1 / 2 := by rw [hδ_pow]; field_simp [hden_pos.ne']
  linarith

/-- Consequently, for every `s ∈ (0, 1)` and `MF ≥ 0`, `masterOperator s` applied to
`q ↦ Real.sin ((1 + q.2 ^ 2) * q.1)` is not globally bounded by `MF` on `ℝ × ℝ`. -/
theorem not_bdd_masterOperator_sin_one_add_sq_mul {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {MF : ℝ} (hMF : 0 ≤ MF) :
    ¬ ∀ p : ℝ × ℝ,
      |masterOperator s (fun q : ℝ × ℝ ↦ Real.sin ((1 + q.2 ^ 2) * q.1)) p| ≤ MF := by
  intro hF
  obtain ⟨L, hL₀, hL⟩ := exists_spatial_holder_of_bdd_masterOperator (E := ℝ) hs₀ hs₁ hs₁
    (isLocalParabolicHolder_sin_one_add_sq_mul zero_lt_one) zero_le_one hMF
    (fun p ↦ Real.abs_sin_le_one _) hF
  exact not_exists_spatial_holder_of_unbdd_time hs₀ ⟨L, hL₀, fun x y t ↦ by
    simpa [Real.norm_eq_abs] using hL x y t⟩

end BaseCasesAndSharpness

end FractionalHeat
