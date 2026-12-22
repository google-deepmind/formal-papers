module

public import PaperLib.Probability.RandomMatrixUniversality.AiryFredholmCore
public import PaperLib.Probability.RandomMatrixUniversality.AiryGoeDet
public import PaperLib.Probability.RandomMatrixUniversality.AiryGoeOde
public import PaperLib.Probability.RandomMatrixUniversality.FredholmDyadic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# GOE Airy Fredholm Determinant Equals the Square of the Airy Hankel Determinant

This module completes the proof of the Tracy–Widom / Ferrari–Spohn identities for all `s : ℝ`:
* `ProbabilityTheory.goeAiryFredholmDet_eq_airyHankelCdf_sq`:
  `goeAiryFredholmDet s = (airyHankelCdf s) ^ 2` for all `s : ℝ`, obtained by analytic
  continuation of `goeAiryFredholmDetC` and `airyHankelCdfC ^ 2` from the large-`s` identity
  `goeAiryFredholmDet_eq_airyHankelCdf_sq_of_large`.
* `ProbabilityTheory.airyHankelCdf_nonneg`:
  `0 ≤ airyHankelCdf s` for all `s : ℝ`, proved via Plancherel's theorem on the shifted-contour
  Airy integral, smooth bump approximation of dyadic step functions, positive semidefiniteness
  of the finite-dimensional matrix `1 - A_n`, and dominated convergence of step-kernel Fredholm
  determinants.
* `ProbabilityTheory.sqrt_goeAiryFredholmDet_eq_airyHankelCdf`:
  `Real.sqrt (goeAiryFredholmDet s) = airyHankelCdf s` for all `s : ℝ`.
* `ProbabilityTheory.airyGOERankOneKernel`,
  `ProbabilityTheory.measureFredholmDet_airyGOERankOneKernel_eq_sq`:
  the Ferrari–Spohn rank-one perturbed Airy kernel `K_Ai(x, y) + Ai(x) (1 - ∫_y^∞ Ai)` and its
  Fredholm determinant factorization `det(I - K_Ai^FS)_{L²(s, ∞)} = (airyHankelCdf s) ^ 2`.
-/

open scoped BigOperators Topology FourierTransform Matrix Real
open MeasureTheory Set Filter

public section

noncomputable section

namespace ProbabilityTheory

/-- For any `s : ℝ` and smooth compactly supported `φ` vanishing on `(-∞, 0]`, the Airy Hankel
quadratic form is bounded in magnitude by the `L²` norm squared `∫ x in Ioi 0, φ x ^ 2`. -/
private lemma abs_quadForm_airyHankel_schwartz (s : ℝ) {φ : ℝ → ℝ}
    (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (hφ_pos : ∀ x ≤ 0, φ x = 0) :
    |∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), Real.airyAi (x + y + s) * φ x * φ y| ≤
      ∫ x in Ioi (0 : ℝ), φ x ^ 2 := by
  have hφ_ct : Continuous φ := hφ_smooth.continuous
  have hφ_int : Integrable φ := hφ_ct.integrable_of_hasCompactSupport hφ_supp
  have hφ_sq_int : Integrable (fun x ↦ φ x ^ 2) :=
    (hφ_ct.pow 2).integrable_of_hasCompactSupport (hφ_supp.comp_left (zero_pow two_ne_zero))
  have hbound : ∀ σ > 0,
      |∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), Real.airyAi (x + y + s) * φ x * φ y| ≤
        Real.exp (σ ^ 3 / 3 - σ * s) * ∫ x in Ioi (0 : ℝ), φ x ^ 2 := fun σ hσ ↦ by
    let g : ℝ → ℂ := fun x ↦ ((Real.exp (-σ * x) * φ x : ℝ) : ℂ)
    have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
      Complex.ofRealCLM.contDiff.comp
        ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul hφ_smooth)
    have hg_supp : HasCompactSupport g :=
      (hφ_supp.mul_left).comp_left Complex.ofReal_zero
    let G : SchwartzMap ℝ ℂ := hg_supp.toSchwartzMap hg_smooth
    have hG_apply : ∀ x : ℝ, G x = g x := fun _ ↦ rfl
    have hRe_phase : ∀ a t : ℝ,
        (Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) ^ 3 / 3 +
          Complex.I * (a : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I)).re =
        -σ * t ^ 2 + σ ^ 3 / 3 - a * σ := fun a t ↦ by
      have h1 : Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) ^ 3 / 3 +
          Complex.I * (a : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I) =
          ((-σ * t ^ 2 + σ ^ 3 / 3 - a * σ : ℝ) : ℂ) +
            ((t ^ 3 / 3 - σ ^ 2 * t + a * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring_nf; simp [Complex.I_sq]; ring
      rw [h1, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
        add_zero]
    have hnorm_phase (a t : ℝ) :
        ‖twAiContourInt₁ σ a t‖ = Real.exp (-σ * t ^ 2 + σ ^ 3 / 3 - a * σ) := by
      rw [tw_aiContourInt_def₁, Complex.norm_exp, hRe_phase]
    have hfactor (x y t : ℝ) :
        twAiContourInt₁ σ (x + y + s) t * ((φ x : ℝ) : ℂ) * ((φ y : ℝ) : ℂ) =
        twAiContourInt₁ σ s t * (Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) * g x) *
          (Complex.exp (Complex.I * (y : ℂ) * (t : ℂ)) * g y) := by
      have hexp_z (z : ℝ) :
          Complex.exp (Complex.I * (z : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I)) =
            Complex.exp (Complex.I * (z : ℂ) * (t : ℂ)) *
              ((Real.exp (-σ * z) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
        push_cast; ring_nf; simp [Complex.I_sq]; ring
      let w : ℂ := (t : ℂ) + (σ : ℂ) * Complex.I
      rw [tw_aiContourInt_def₁, tw_aiContourInt_def₁, show Complex.I * w ^ 3 / 3 +
          Complex.I * ((x + y + s : ℝ) : ℂ) * w =
          (Complex.I * w ^ 3 / 3 + Complex.I * (s : ℂ) * w) +
          Complex.I * (x : ℂ) * w + Complex.I * (y : ℂ) * w by push_cast; ring,
        Complex.exp_add, Complex.exp_add, hexp_z x, hexp_z y]
      dsimp only [g]; push_cast; ring
    have hg_norm_le : ∀ x : ℝ, ‖g x‖ ≤ |φ x| := fun x ↦ by
      dsimp only [g]; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      by_cases hx : x ≤ 0
      · rw [hφ_pos x hx, abs_zero, mul_zero]
      · exact mul_le_of_le_one_left (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [not_le.mp hx]))
    have hF_int : Integrable (fun p : (ℝ × ℝ) × ℝ ↦
        twAiContourInt₁ σ (p.1.1 + p.1.2 + s) p.2 *
          ((φ p.1.1 : ℝ) : ℂ) * ((φ p.1.2 : ℝ) : ℂ)) := by
      have hct1 : Continuous fun p : (ℝ × ℝ) × ℝ ↦
          twAiContourInt₁ σ (p.1.1 + p.1.2 + s) p.2 := by
        simp_rw [tw_aiContourInt_def₁]; fun_prop
      have hct : Continuous fun p : (ℝ × ℝ) × ℝ ↦
          twAiContourInt₁ σ (p.1.1 + p.1.2 + s) p.2 *
            ((φ p.1.1 : ℝ) : ℂ) * ((φ p.1.2 : ℝ) : ℂ) :=
        (hct1.mul (Complex.continuous_ofReal.comp
          (hφ_ct.comp (continuous_fst.comp continuous_fst)))).mul
          (Complex.continuous_ofReal.comp (hφ_ct.comp (continuous_snd.comp continuous_fst)))
      have hdom : Integrable fun p : (ℝ × ℝ) × ℝ ↦
          (Real.exp (σ ^ 3 / 3 - σ * s) * (|φ p.1.1| * |φ p.1.2|)) * Real.exp (-σ * p.2 ^ 2) :=
        (((hφ_int.norm.mul_prod hφ_int.norm).const_mul (Real.exp (σ ^ 3 / 3 - σ * s))).mul_prod
          (integrable_exp_neg_mul_sq hσ))
      refine hdom.mono' hct.aestronglyMeasurable (.of_forall fun ⟨⟨x, y⟩, t⟩ ↦ ?_)
      rw [hfactor x y t, norm_mul, norm_mul, norm_mul, norm_mul, hnorm_phase s t,
        show Real.exp (-σ * t ^ 2 + σ ^ 3 / 3 - s * σ) =
          Real.exp (σ ^ 3 / 3 - σ * s) * Real.exp (-σ * t ^ 2) from
          by rw [← Real.exp_add]; congr 1; ring,
        show ‖Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))‖ = 1 by
          rw [show Complex.I * (x : ℂ) * (t : ℂ) = ((x * t : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I],
        show ‖Complex.exp (Complex.I * (y : ℂ) * (t : ℂ))‖ = 1 by
          rw [show Complex.I * (y : ℂ) * (t : ℂ) = ((y * t : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I],
        one_mul, one_mul]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hg_norm_le x) (by positivity))
        (hg_norm_le y) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hlhs :
        (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), Real.airyAi (x + y + s) * φ x * φ y) =
        ((2 * Real.pi)⁻¹ : ℝ) *
          (∫ t : ℝ, twAiContourInt₁ σ s t *
            (∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) * g x) ^ 2).re := by
      have hR1 : ∀ x : ℝ, (∫ y in Ioi (0 : ℝ), Real.airyAi (x + y + s) * φ x * φ y) =
          ∫ y : ℝ, Real.airyAi (x + y + s) * φ x * φ y := fun x ↦
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
          rw [hφ_pos y (not_lt.mp hy), mul_zero]
      simp_rw [hR1]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [hφ_pos x (not_lt.mp hx)]]
      have hre : ∀ x y : ℝ, Real.airyAi (x + y + s) * φ x * φ y =
          ((2 * Real.pi)⁻¹ : ℝ) * (∫ t : ℝ, twAiContourInt₁ σ (x + y + s) t *
            ((φ x : ℝ) : ℂ) * ((φ y : ℝ) : ℂ)).re := fun x y ↦ by
        rw [tw_ai_eq_contourInt₁ hσ (x + y + s)]
        simp_rw [mul_assoc, integral_mul_const]
        rw [← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
      simp_rw [hre, integral_const_mul]; congr 1
      have hswap1 : ∫ x : ℝ, ∫ y : ℝ, (∫ t : ℝ, twAiContourInt₁ σ (x + y + s) t *
          ((φ x : ℝ) : ℂ) * ((φ y : ℝ) : ℂ)).re =
          (∫ p : ℝ × ℝ, ∫ t : ℝ, twAiContourInt₁ σ (p.1 + p.2 + s) t *
            ((φ p.1 : ℝ) : ℂ) * ((φ p.2 : ℝ) : ℂ)).re := by
        simp_rw [← Complex.reCLM_apply]
        rw [← (integral_prod (fun p : ℝ × ℝ ↦ Complex.reCLM (∫ t : ℝ,
            twAiContourInt₁ σ (p.1 + p.2 + s) t * ((φ p.1 : ℝ) : ℂ) *
              ((φ p.2 : ℝ) : ℂ)))
          (Complex.reCLM.integrable_comp hF_int.integral_prod_left)),
          ← Complex.reCLM.integral_comp_comm hF_int.integral_prod_left]; rfl
      rw [hswap1, integral_integral_swap hF_int]
      congr 1; congr 1; funext t; simp_rw [hfactor]
      rw [show (fun p : ℝ × ℝ ↦ twAiContourInt₁ σ s t *
            (Complex.exp (Complex.I * (p.1 : ℂ) * (t : ℂ)) * g p.1) *
            (Complex.exp (Complex.I * (p.2 : ℂ) * (t : ℂ)) * g p.2)) =
          fun p : ℝ × ℝ ↦ twAiContourInt₁ σ s t *
            ((Complex.exp (Complex.I * (p.1 : ℂ) * (t : ℂ)) * g p.1) *
            (Complex.exp (Complex.I * (p.2 : ℂ) * (t : ℂ)) * g p.2)) from
          funext fun _ ↦ mul_assoc _ _ _, integral_const_mul, Measure.volume_eq_prod,
        integral_prod_mul (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) * g x)
          (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ) * (t : ℂ)) * g y), sq]
    have hsub : ((2 * Real.pi)⁻¹ : ℝ) • (∫ t : ℝ, twAiContourInt₁ σ s t *
          (∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) * g x) ^ 2) =
        ∫ ξ : ℝ, twAiContourInt₁ σ s (-2 * Real.pi * ξ) * (𝓕 G ξ) ^ 2 := by
      have hsc := Measure.integral_comp_mul_left (fun t : ℝ ↦ twAiContourInt₁ σ s t *
        (∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) * g x) ^ 2) (-2 * Real.pi)
      rw [show |(-2 * Real.pi)⁻¹| = (2 * Real.pi)⁻¹ from by
        rw [abs_inv, show -2 * Real.pi = -(2 * Real.pi) by ring, abs_neg,
          abs_of_pos Real.two_pi_pos]] at hsc
      rw [← hsc]; congr 1; funext ξ; congr 2
      rw [SchwartzMap.fourier_coe, Real.fourier_eq']
      congr 1; funext x; rw [hG_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      congr 2; push_cast; ring
    have hre_eq : ((2 * Real.pi)⁻¹ : ℝ) * (∫ t : ℝ, twAiContourInt₁ σ s t *
          (∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) * g x) ^ 2).re =
        (∫ ξ : ℝ, twAiContourInt₁ σ s (-2 * Real.pi * ξ) * (𝓕 G ξ) ^ 2).re := by
      simpa [Complex.real_smul] using congrArg Complex.re hsub
    rw [hlhs, hre_eq]
    have hPl := G.integral_norm_sq_fourier
    have hF_sq_int : Integrable fun ξ : ℝ ↦ ‖𝓕 G ξ‖ ^ 2 :=
      ((𝓕 G).integrable.norm.const_mul (∫ x : ℝ, ‖G x‖)).mono'
        ((𝓕 G).continuous.norm.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
          exact mul_le_mul_of_nonneg_right (by
            simpa [SchwartzMap.fourier_coe] using
              Real.norm_fourier_le_integral_norm (G : ℝ → ℂ) ξ) (norm_nonneg _))
    have hnorm_le :
        |(∫ ξ : ℝ, twAiContourInt₁ σ s (-2 * Real.pi * ξ) * (𝓕 G ξ) ^ 2).re| ≤
          Real.exp (σ ^ 3 / 3 - σ * s) * ∫ ξ : ℝ, ‖𝓕 G ξ‖ ^ 2 := by
      refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
        (hF_sq_int.const_mul _) (.of_forall fun ξ ↦ ?_)
      dsimp only; rw [norm_mul, norm_pow, hnorm_phase s (-2 * Real.pi * ξ)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (by nlinarith [sq_nonneg (-2 * Real.pi * ξ)])) (sq_nonneg _)
    refine hnorm_le.trans (hPl ▸ mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))
      (f := fun x ↦ φ x ^ 2) fun x hx ↦ by rw [hφ_pos x (not_lt.mp hx), zero_pow two_ne_zero]]
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hφ_sq_int
      (.of_forall fun x ↦ ?_)
    calc ‖G x‖ ^ 2 ≤ |φ x| ^ 2 := by rw [hG_apply]; gcongr; exact hg_norm_le x
      _ = φ x ^ 2 := sq_abs (φ x)
  have htend :
      Tendsto (fun σ : ℝ ↦ Real.exp (σ ^ 3 / 3 - σ * s) * ∫ x in Ioi (0 : ℝ), φ x ^ 2)
        (𝓝[>] 0) (𝓝 (∫ x in Ioi (0 : ℝ), φ x ^ 2)) := by
    simpa using ((by fun_prop : Continuous fun σ : ℝ ↦ Real.exp (σ ^ 3 / 3 - σ * s) *
      ∫ x in Ioi (0 : ℝ), φ x ^ 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun σ hσ ↦ hbound σ hσ)

/-- For every dyadic mesh `n` and every `s : ℝ`, the cell-averaged Airy Hankel matrix `A_n`
satisfies `0 ≤ (1 - A_n).det`. -/
private lemma det_one_sub_dyadicAvg_nonneg (s : ℝ) (n : ℕ) :
    let h : ℝ := (2 : ℝ) ^ (-(n : ℤ))
    let A : Matrix (Fin (4 ^ n)) (Fin (4 ^ n)) ℝ :=
      Matrix.of fun i j ↦
        h⁻¹ * ∫ x in dyadicCell n i, ∫ y in dyadicCell n j, Real.airyAi (x + y + s)
    0 ≤ (1 - A).det := by
  intro h A
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hcell_eq : ∀ i : Fin (4 ^ n),
      dyadicCell n i = Ioc ((i.val : ℝ) * h) (((i.val : ℝ) + 1) * h) := fun i ↦ by
    rw [dyadicCell_def]; dsimp only [h]
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv, div_eq_mul_inv]
  let I : Fin (4 ^ n) → Set ℝ := fun i ↦ Ioo ((i.val : ℝ) * h) (((i.val : ℝ) + 1) * h)
  let U : Set ℝ := Ioo (0 : ℝ) ((2 : ℝ) ^ n)
  have hcell_oo (i : Fin (4 ^ n)) :
      Metric.ball (((i.val : ℝ) + 1 / 2) * h) (h / 2) = I i := by
    ext x; simp only [I, Metric.mem_ball, Real.dist_eq, mem_Ioo, abs_lt]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hcell_sub (i : Fin (4 ^ n)) : I i ⊆ U := fun x hx ↦ by
    have hi_le : ((i.val : ℝ) + 1) * h ≤ (2 : ℝ) ^ n := by
      have hi_r : ((i.val : ℝ) + 1) ≤ (4 : ℝ) ^ n := by exact_mod_cast i.isLt
      calc ((i.val : ℝ) + 1) * h ≤ (4 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ)) :=
            mul_le_mul_of_nonneg_right hi_r hh_pos.le
        _ = (2 : ℝ) ^ n := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, zpow_neg, zpow_natCast,
              show 2 * n = n + n by omega, pow_add, mul_assoc,
              mul_inv_cancel₀ (pow_ne_zero n two_ne_zero), mul_one]
    exact ⟨by nlinarith [hx.1, (Nat.cast_nonneg i.val : (0 : ℝ) ≤ i.val)],
      lt_of_lt_of_le hx.2 hi_le⟩
  have hA_symm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [Matrix.transpose_apply, A, Matrix.of_apply]
    congr 1
    have hcont : Continuous (Function.uncurry fun x y : ℝ ↦ Real.airyAi (x + y + s)) :=
      Real.continuous_airyAi.comp ((continuous_fst.add continuous_snd).add continuous_const)
    have hmem_int : Integrable (Function.uncurry fun x y : ℝ ↦ Real.airyAi (x + y + s))
        ((volume.restrict (dyadicCell n i)).prod (volume.restrict (dyadicCell n j))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (hcont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono (by rw [hcell_eq]; exact Ioc_subset_Icc_self)
          (by rw [hcell_eq]; exact Ioc_subset_Icc_self))
    rw [integral_integral_swap hmem_int]
    exact setIntegral_congr_fun (by rw [hcell_eq]; exact measurableSet_Ioc) fun y _ ↦
      setIntegral_congr_fun (by rw [hcell_eq]; exact measurableSet_Ioc) fun x _ ↦ by
        congr 1; ring
  have h1A_herm : (1 - A).IsHermitian := Matrix.isHermitian_one.sub hA_symm
  refine Matrix.PosSemidef.det_nonneg ?_
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨h1A_herm, fun v ↦ ?_⟩
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg]
  have hint_ind : ∀ (a b c : ℝ),
      IntegrableOn (fun x : ℝ ↦ c * (Ioo a b).indicator 1 x) (Ioi 0) := fun a b c ↦
    (((integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const (hs := measure_Ioo_lt_top.ne))).const_mul c).mono_measure
      Measure.restrict_le_self
  -- Approximate `f(x) = ∑ i, (v i / √h) * 1_{I_i}(x)` by smooth bump functions `φ_k`.
  let cb : ∀ i : Fin (4 ^ n), ℕ → ContDiffBump (((i.val : ℝ) + 1 / 2) * h) := fun i k ↦
    ⟨(h / 2) * (1 - 1 / ((k : ℝ) + 2)), h / 2,
      mul_pos (half_pos hh_pos) (sub_pos.mpr (div_lt_one (by positivity) |>.mpr (by linarith))),
      mul_lt_of_lt_one_right (half_pos hh_pos) (by
        have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
        linarith)⟩
  let b : Fin (4 ^ n) → ℕ → ℝ → ℝ := fun i k x ↦ cb i k x
  have hb_smooth : ∀ i k, ContDiff ℝ (⊤ : ℕ∞) (b i k) := fun i k ↦ (cb i k).contDiff
  have hb_supp : ∀ i k, HasCompactSupport (b i k) := fun i k ↦ (cb i k).hasCompactSupport
  have hb_le : ∀ i k x, 0 ≤ b i k x ∧ b i k x ≤ (I i).indicator 1 x := fun i k x ↦ by
    refine ⟨(cb i k).nonneg, ?_⟩
    by_cases hx : x ∈ I i
    · rw [indicator_of_mem hx, Pi.one_apply]; exact (cb i k).le_one
    · rw [indicator_of_notMem hx]
      have hns : x ∉ Function.support (b i k) := by
        dsimp only [b]; rw [(cb i k).support_eq]
        change x ∉ Metric.ball (((i.val : ℝ) + 1 / 2) * h) (h / 2)
        rw [hcell_oo i]; exact hx
      rw [Function.notMem_support.mp hns]
  have hb_lim (i : Fin (4 ^ n)) (x : ℝ) :
      Tendsto (fun k ↦ b i k x) atTop (𝓝 ((I i).indicator 1 x)) := by
    by_cases hx : x ∈ I i
    · rw [indicator_of_mem hx, Pi.one_apply]
      have hd : |x - ((i.val : ℝ) + 1 / 2) * h| < h / 2 := by
        rw [← Real.dist_eq, ← Metric.mem_ball, hcell_oo i]; exact hx
      have hε : 0 < 1 - |x - ((i.val : ℝ) + 1 / 2) * h| / (h / 2) := by
        rw [sub_pos, div_lt_one (half_pos hh_pos)]; exact hd
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / (1 - |x - ((i.val : ℝ) + 1 / 2) * h| / (h / 2)))
      refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦
        (cb i k).one_of_mem_closedBall ?_
      have hk1 : 1 / ((k : ℝ) + 2) ≤ 1 - |x - ((i.val : ℝ) + 1 / 2) * h| / (h / 2) := by
        have hk_gt : 1 / (1 - |x - ((i.val : ℝ) + 1 / 2) * h| / (h / 2)) < (k : ℝ) + 2 := by
          have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
        have := (div_lt_iff₀ hε).mp hk_gt; linarith
      rw [Metric.mem_closedBall, Real.dist_eq]
      have := mul_le_mul_of_nonneg_left hk1 (half_pos hh_pos).le
      have hsimp : h / 2 * (1 - |x - ((i.val : ℝ) + 1 / 2) * h| / (h / 2)) =
          h / 2 - |x - ((i.val : ℝ) + 1 / 2) * h| := by field_simp [(half_pos hh_pos).ne']
      have hr : (cb i k).rIn = h / 2 - h / 2 * (1 / ((k : ℝ) + 2)) := by dsimp only [cb]; ring
      linarith
    · rw [indicator_of_notMem hx]
      refine tendsto_const_nhds.congr fun k ↦ (Function.notMem_support.mp ?_).symm
      dsimp only [b]; rw [(cb i k).support_eq]
      change x ∉ Metric.ball (((i.val : ℝ) + 1 / 2) * h) (h / 2)
      rw [hcell_oo i]; exact hx
  let φ : ℕ → ℝ → ℝ := fun k x ↦ ∑ i : Fin (4 ^ n), (v i / Real.sqrt h) * b i k x
  let f : ℝ → ℝ := fun x ↦ ∑ i : Fin (4 ^ n), (v i / Real.sqrt h) * (I i).indicator 1 x
  have hφ_ineq (k : ℕ) :
      |∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
          Real.airyAi (x + y + s) * φ k x * φ k y| ≤
        ∫ x in Ioi (0 : ℝ), φ k x ^ 2 :=
    abs_quadForm_airyHankel_schwartz s
      (ContDiff.sum fun i _ ↦ contDiff_const.mul (hb_smooth i k))
      (by
        have hfun : φ k = ∑ i : Fin (4 ^ n), fun x ↦ (v i / Real.sqrt h) * b i k x :=
          funext fun x ↦ by simp [φ]
        exact hfun ▸ HasCompactSupport.finset_sum fun i _ ↦ (hb_supp i k).mul_left)
      (fun x hx ↦ Finset.sum_eq_zero fun i _ ↦ by
        have hnot : x ∉ I i := fun hmem ↦ not_lt.mpr hx (hcell_sub i hmem).1
        have h0 := hb_le i k x; rw [indicator_of_notMem hnot] at h0
        rw [le_antisymm h0.2 h0.1, mul_zero])
  let V : ℝ := ∑ i : Fin (4 ^ n), |v i / Real.sqrt h|
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hφ_bd : ∀ k x, |φ k x| ≤ V * U.indicator 1 x := fun k x ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (hb_le i k x).1]
      exact mul_le_of_le_one_right (abs_nonneg _)
        ((hb_le i k x).2.trans (by by_cases h' : x ∈ I i <;> simp [h']))
    · rw [indicator_of_notMem hx, mul_zero]
      exact (Finset.sum_eq_zero fun i _ ↦ by
        have hnot : x ∉ I i := fun hmem ↦ hx (hcell_sub i hmem)
        have hle := hb_le i k x; rw [indicator_of_notMem hnot] at hle
        rw [le_antisymm hle.2 hle.1, mul_zero, abs_zero]).le
  have hφ_lim : ∀ x, Tendsto (fun k ↦ φ k x) atTop (𝓝 (f x)) := fun x ↦
    tendsto_finsetSum _ fun i _ ↦ (hb_lim i x).const_mul _
  -- RHS limit: `∫ x in Ioi 0, φ k x ^ 2 → v ⬝ᵥ v`
  have hrhs_lim : Tendsto (fun k ↦ ∫ x in Ioi (0 : ℝ), φ k x ^ 2) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), f x ^ 2)) :=
    tendsto_integral_of_dominated_convergence
      (fun x ↦ V ^ 2 * U.indicator 1 x)
      (fun k ↦ ((continuous_finsetSum _ fun i _ ↦
        continuous_const.mul (hb_smooth i k).continuous).pow 2).aestronglyMeasurable)
      (hint_ind 0 ((2 : ℝ) ^ n) (V ^ 2))
      (fun k ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 := hφ_bd k x
        by_cases hx : x ∈ U
        · rw [indicator_of_mem hx, Pi.one_apply, mul_one] at h1 ⊢
          exact (sq_abs (φ k x)).symm.le.trans (by gcongr)
        · rw [indicator_of_notMem hx, mul_zero] at h1 ⊢
          rw [abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _)), zero_pow two_ne_zero])
      (.of_forall fun x ↦ (hφ_lim x).pow 2)
  have hrhs_val : ∫ x in Ioi (0 : ℝ), f x ^ 2 = v ⬝ᵥ v := by
    have hsq (x : ℝ) : f x ^ 2 = ∑ i : Fin (4 ^ n), (v i ^ 2 / h) * (I i).indicator 1 x := by
      dsimp only [f]; rw [sq, Finset.sum_mul_sum]
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_eq_single i (fun j _ hji ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hx : x ∈ I i
        · simp only [indicator_of_mem hx, Pi.one_apply, mul_one]
          rw [div_mul_div_comm, Real.mul_self_sqrt hh_pos.le, sq]
        · simp [indicator_of_notMem hx]
      · by_cases hxi : x ∈ I i
        · have hxj : x ∉ I j := fun hxj ↦
            Set.disjoint_left.mp (dyadicCell_pairwise_disjoint n hji.symm)
              (by rw [hcell_eq]; exact Ioo_subset_Ioc_self hxi)
              (by rw [hcell_eq]; exact Ioo_subset_Ioc_self hxj)
          simp [indicator_of_notMem hxj]
        · simp [indicator_of_notMem hxi]
    simp_rw [hsq]
    rw [integral_finsetSum _ fun i _ ↦ hint_ind _ _ _, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, integral_indicator measurableSet_Ioo, Measure.restrict_restrict
      measurableSet_Ioo, inter_eq_left.mpr fun x hx ↦ (hcell_sub i hx).1]
    simp only [I, Pi.one_apply, integral_const, smul_eq_mul, mul_one, Measure.real,
      Measure.restrict_apply_univ, Real.volume_Ioo,
      show ((i.val : ℝ) + 1) * h - (i.val : ℝ) * h = h by ring, ENNReal.toReal_ofReal hh_pos.le]
    field_simp [hh_pos.ne']
  -- LHS limit: `∫ x in Ioi 0, ∫ y in Ioi 0, Ai(x+y+s) φ k x φ k y → v ⬝ᵥ (A *ᵥ v)`
  obtain ⟨C, hC, hAi⟩ := abs_airyAi_le_exp_mul (σ := 1) zero_lt_one
  have hAi_bd : ∀ t ≥ s, |Real.airyAi t| ≤ C * Real.exp (-s) := fun t ht ↦ by
    have h1 := hAi t; rw [neg_one_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC.le)
  have hlhs_lim : Tendsto (fun k ↦ ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
      Real.airyAi (x + y + s) * φ k x * φ k y) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ),
        ∫ y in Ioi (0 : ℝ), Real.airyAi (x + y + s) * f x * f y)) := by
    have hinner (x : ℝ) (_ : x > 0) : Tendsto (fun k ↦ ∫ y in Ioi (0 : ℝ),
        Real.airyAi (x + y + s) * φ k x * φ k y) atTop
        (𝓝 (∫ y in Ioi (0 : ℝ), Real.airyAi (x + y + s) * f x * f y)) :=
      tendsto_integral_of_dominated_convergence
        (fun y ↦ C * Real.exp (-s) * V ^ 2 * U.indicator 1 y)
        (fun k ↦ ((Real.continuous_airyAi.comp
          ((continuous_const.add continuous_id).add continuous_const)).mul continuous_const |>.mul
          (continuous_finsetSum _ fun i _ ↦
            continuous_const.mul (hb_smooth i k).continuous)).aestronglyMeasurable)
        (hint_ind 0 ((2 : ℝ) ^ n) _)
        (fun k ↦ (ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have h1' : |φ k x| ≤ V := (hφ_bd k x).trans (mul_le_of_le_one_right hV_nn
            (by by_cases h' : x ∈ U <;> simp [h']))
          calc _ ≤ (C * Real.exp (-s)) * V * (V * U.indicator 1 y) :=
                mul_le_mul (mul_le_mul (hAi_bd (x + y + s) (by linarith [hy.out])) h1'
                  (abs_nonneg _) (by positivity)) (hφ_bd k y) (abs_nonneg _) (by positivity)
            _ = _ := by ring)
        (.of_forall fun y ↦ (tendsto_const_nhds.mul (hφ_lim x)).mul (hφ_lim y))
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ (C * Real.exp (-s) * V ^ 2 * (2 : ℝ) ^ n) * U.indicator 1 x) (fun k ↦ ?_)
      (hint_ind 0 ((2 : ℝ) ^ n) _)
      (fun k ↦ (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ by
        rw [Real.norm_eq_abs]
        have hdom_y : IntegrableOn (fun y ↦ C * Real.exp (-s) * |φ k x| *
            (V * U.indicator 1 y)) (Ioi 0) := (hint_ind 0 ((2 : ℝ) ^ n) V).const_mul _
        have hle := (norm_integral_le_integral_norm
            (f := fun y ↦ Real.airyAi (x + y + s) * φ k x * φ k y)).trans
          (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hdom_y
            ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ by
              dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_mul]
              exact mul_le_mul (mul_le_mul_of_nonneg_right
                (hAi_bd (x + y + s) (by linarith [hx.out, hy.out])) (abs_nonneg _))
                (hφ_bd k y) (abs_nonneg _) (by positivity)))
        rw [integral_const_mul, integral_const_mul, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.mpr fun y (hy : y ∈ U) ↦ hy.1] at hle
        simp only [U, Pi.one_apply, integral_const, smul_eq_mul, mul_one, Measure.real,
          Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)] at hle
        rw [Real.norm_eq_abs] at hle
        have h1 := hφ_bd k x
        exact hle.trans (by
          calc C * Real.exp (-s) * |φ k x| * (V * (2 : ℝ) ^ n)
              ≤ C * Real.exp (-s) * (V * U.indicator 1 x) * (V * (2 : ℝ) ^ n) := by gcongr
            _ = _ := by ring))
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ hinner x hx.out)
    have hct2 :
        Continuous fun p : ℝ × ℝ ↦ Real.airyAi (p.1 + p.2 + s) * φ k p.1 * φ k p.2 :=
      ((Real.continuous_airyAi.comp ((continuous_fst.add continuous_snd).add continuous_const)).mul
        ((continuous_finsetSum _ fun i _ ↦
          continuous_const.mul (hb_smooth i k).continuous).comp continuous_fst)).mul
        ((continuous_finsetSum _ fun i _ ↦
          continuous_const.mul (hb_smooth i k).continuous).comp continuous_snd)
    exact (hct2.aestronglyMeasurable).integral_prod_right'
  have hlhs_val : (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
      Real.airyAi (x + y + s) * f x * f y) = v ⬝ᵥ (A *ᵥ v) := by
    have hprod (x y : ℝ) : Real.airyAi (x + y + s) * f x * f y = ∑ i : Fin (4 ^ n),
        ∑ j : Fin (4 ^ n), (v i * v j / h) * (Real.airyAi (x + y + s) *
          (I i).indicator 1 x * (I j).indicator 1 y) := by
      dsimp only [f]; rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have : (v i / Real.sqrt h) * (v j / Real.sqrt h) = v i * v j / h := by
        rw [div_mul_div_comm, Real.mul_self_sqrt hh_pos.le]
      rw [← this]; ring
    have hint_ij (i j : Fin (4 ^ n)) (x : ℝ) : IntegrableOn (fun y ↦
        (v i * v j / h) * (Real.airyAi (x + y + s) *
          (I i).indicator 1 x * (I j).indicator 1 y)) (Ioi 0) := by
      have hf : (fun y ↦ Real.airyAi (x + y + s) * (I i).indicator 1 x * (I j).indicator 1 y) =
          (I j).indicator (fun y ↦ Real.airyAi (x + y + s) * (I i).indicator 1 x) :=
        funext fun y ↦ by by_cases hy : y ∈ I j <;> simp [hy]
      refine Integrable.const_mul ?_ _; rw [hf]
      have hct : Continuous fun y : ℝ ↦ Real.airyAi (x + y + s) * (I i).indicator 1 x :=
        (Real.continuous_airyAi.comp
          ((continuous_const.add continuous_id).add continuous_const)).mul continuous_const
      exact ((integrable_indicator_iff measurableSet_Ioo).mpr
        (hct.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).mono_measure Measure.restrict_le_self
    simp_rw [hprod]
    have hinner_eq (x : ℝ) : (∫ y in Ioi (0 : ℝ), ∑ i : Fin (4 ^ n), ∑ j : Fin (4 ^ n),
        (v i * v j / h) * (Real.airyAi (x + y + s) * (I i).indicator 1 x * (I j).indicator 1 y)) =
        ∑ i : Fin (4 ^ n), ∑ j : Fin (4 ^ n), (v i * v j / h) * ((I i).indicator 1 x *
          ∫ y in dyadicCell n j, Real.airyAi (x + y + s)) := by
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j x]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hint_ij i j x]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]; congr 1
      have hf : (fun y ↦ Real.airyAi (x + y + s) * (I i).indicator 1 x * (I j).indicator 1 y) =
          (I j).indicator (fun y ↦ (I i).indicator 1 x * Real.airyAi (x + y + s)) :=
        funext fun y ↦ by by_cases hy : y ∈ I j <;> simp [hy, mul_comm]
      rw [hf, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr fun y hy ↦ (hcell_sub j hy).1, integral_const_mul, hcell_eq j,
        setIntegral_congr_set Ioo_ae_eq_Ioc]
    simp_rw [hinner_eq]
    have hout_int (i j : Fin (4 ^ n)) : IntegrableOn (fun x ↦
        (v i * v j / h) * ((I i).indicator 1 x *
          ∫ y in dyadicCell n j, Real.airyAi (x + y + s))) (Ioi 0) := by
      have hf : (fun x ↦ (I i).indicator 1 x * ∫ y in dyadicCell n j, Real.airyAi (x + y + s)) =
          (I i).indicator (fun x ↦ ∫ y in dyadicCell n j, Real.airyAi (x + y + s)) :=
        funext fun x ↦ by by_cases hx : x ∈ I i <;> simp [hx]
      have hct : Continuous fun x : ℝ ↦ ∫ y in dyadicCell n j, Real.airyAi (x + y + s) := by
        refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
        obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (f := fun p : ℝ × ℝ ↦ Real.airyAi (p.1 + p.2 + s))
          (Real.continuous_airyAi.comp ((continuous_fst.add continuous_snd).add
            continuous_const)).continuousOn
            (s := Icc (x₀ - 1) (x₀ + 1) ×ˢ Icc ((j.val : ℝ) * h) (((j.val : ℝ) + 1) * h))
        refine continuousAt_of_dominated (bound := fun _ ↦ M)
          (.of_forall fun x ↦ (Real.continuous_airyAi.comp
            ((continuous_const.add continuous_id).add continuous_const)).aestronglyMeasurable)
          (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ zero_lt_one) fun x hx ↦
            (ae_restrict_mem (by rw [hcell_eq]; exact measurableSet_Ioc)).mono fun y hy ↦ by
              have h1 : |x - x₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
              have hxI : x ∈ Icc (x₀ - 1) (x₀ + 1) :=
                ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
              have hyI : y ∈ Icc ((j.val : ℝ) * h) (((j.val : ℝ) + 1) * h) := by
                rw [hcell_eq] at hy; exact Ioc_subset_Icc_self hy
              exact hM (x, y) ⟨hxI, hyI⟩)
          (integrableOn_const (hs := by rw [hcell_eq]; exact measure_Ioc_lt_top.ne))
          (.of_forall fun y ↦ (Real.continuous_airyAi.comp
            ((continuous_id.add continuous_const).add continuous_const)).continuousAt)
      refine Integrable.const_mul ?_ _; rw [hf]
      exact ((integrable_indicator_iff measurableSet_Ioo).mpr
        (hct.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).mono_measure Measure.restrict_le_self
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hout_int i j]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, A, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hout_int i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hf : (fun x ↦ (I i).indicator 1 x * ∫ y in dyadicCell n j, Real.airyAi (x + y + s)) =
        (I i).indicator (fun x ↦ ∫ y in dyadicCell n j, Real.airyAi (x + y + s)) :=
      funext fun x ↦ by by_cases hx : x ∈ I i <;> simp [hx]
    rw [integral_const_mul, hf, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr fun x hx ↦ (hcell_sub i hx).1, hcell_eq i,
      setIntegral_congr_set Ioo_ae_eq_Ioc]
    ring
  have habs_le : |v ⬝ᵥ (A *ᵥ v)| ≤ v ⬝ᵥ v := by
    rw [← hlhs_val, ← hrhs_val]
    exact le_of_tendsto_of_tendsto hlhs_lim.abs hrhs_lim (.of_forall hφ_ineq)
  exact (le_abs_self _).trans habs_le

private lemma dyadicCell_eq_Ioc' (n : ℕ) (k : Fin (4 ^ n)) :
    dyadicCell n k = Ioc ((k.val : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))
      (((k.val : ℝ) + 1) * (2 : ℝ) ^ (-(n : ℤ))) := by
  rw [dyadicCell_def, zpow_neg, zpow_natCast, div_eq_mul_inv, div_eq_mul_inv]

private lemma dyadicCell_mem_Ioi_pow {n : ℕ} {k : Fin (4 ^ n)} {z : ℝ}
    (hz : z ∈ dyadicCell n k) : 0 < z ∧ z ≤ (2 : ℝ) ^ n := by
  rw [dyadicCell_eq_Ioc'] at hz
  have hh : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
  have hk : ((k.val : ℝ) + 1) * (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ n := by
    have hk' : ((k.val : ℝ) + 1) ≤ (4 : ℝ) ^ n := by exact_mod_cast k.isLt
    calc _ ≤ (4 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ)) := mul_le_mul_of_nonneg_right hk' hh.le
      _ = (2 : ℝ) ^ n := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, zpow_neg, zpow_natCast,
            show 2 * n = n + n by omega, pow_add, mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero n two_ne_zero), mul_one]
  exact ⟨lt_of_le_of_lt (by positivity) hz.1, hz.2.trans hk⟩

private lemma measurable_twStepKer_dyadic {n : ℕ} (M : Matrix (Fin (4 ^ n)) (Fin (4 ^ n)) ℝ) :
    Measurable (Function.uncurry (twStepKer (dyadicCell n) M)) := by
  have hEm : ∀ i : Fin (4 ^ n), MeasurableSet (dyadicCell n i) := fun i ↦ by
    rw [dyadicCell_eq_Ioc']; exact measurableSet_Ioc
  have hf : Function.uncurry (twStepKer (dyadicCell n) M) = fun p : ℝ × ℝ ↦
      ∑ i : Fin (4 ^ n), ∑ j : Fin (4 ^ n),
        M i j * (dyadicCell n i).indicator 1 p.1 * (dyadicCell n j).indicator 1 p.2 :=
    funext fun ⟨_, _⟩ ↦ twStepKer_def _ _ _ _
  rw [hf]
  exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    ((measurable_const.mul ((measurable_const.indicator (hEm i)).comp measurable_fst)).mul
      ((measurable_const.indicator (hEm j)).comp measurable_snd))

private lemma measureFredholmDet_twStepKer_dyadic (n : ℕ)
    (M : Matrix (Fin (4 ^ n)) (Fin (4 ^ n)) ℝ) :
    let h : ℝ := (2 : ℝ) ^ (-(n : ℤ))
    measureFredholmDet (volume.restrict (Ioi (0 : ℝ))) (twStepKer (dyadicCell n) (h⁻¹ • M)) =
      (1 - M).det := by
  intro h
  have hh : 0 < h := by dsimp only [h]; positivity
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hEm : ∀ i : Fin (4 ^ n), MeasurableSet (dyadicCell n i) := fun i ↦ by
    rw [dyadicCell_eq_Ioc']; exact measurableSet_Ioc
  have hE_meas : ∀ i : Fin (4 ^ n), μ (dyadicCell n i) = ENNReal.ofReal h := fun i ↦ by
    have hsub : dyadicCell n i ⊆ Ioi (0 : ℝ) := fun x hx ↦ (dyadicCell_mem_Ioi_pow hx).1
    rw [Measure.restrict_apply (hEm i), inter_eq_left.mpr hsub, dyadicCell_eq_Ioc', Real.volume_Ioc]
    congr 1; ring
  have hEf : ∀ i : Fin (4 ^ n), μ (dyadicCell n i) ≠ ⊤ := fun i ↦ by
    rw [hE_meas i]; exact ENNReal.ofReal_ne_top
  rw [measureFredholmDet_step hEm (dyadicCell_pairwise_disjoint n) hEf (h⁻¹ • M)]
  congr 2; ext i j
  simp only [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, hE_meas j,
    ENNReal.toReal_ofReal hh.le]
  field_simp [hh.ne']

private lemma twStepKer_dyadic_eq_zero_of_not_mem {n : ℕ}
    (M : Matrix (Fin (4 ^ n)) (Fin (4 ^ n)) ℝ) {x y : ℝ}
    (hxy : ¬ ((0 < x ∧ x ≤ (2 : ℝ) ^ n) ∧ (0 < y ∧ y ≤ (2 : ℝ) ^ n))) :
    twStepKer (dyadicCell n) M x y = 0 := by
  rw [twStepKer_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hi : x ∈ dyadicCell n i
  · have hj : y ∉ dyadicCell n j := fun hj ↦
      hxy ⟨dyadicCell_mem_Ioi_pow hi, dyadicCell_mem_Ioi_pow hj⟩
    simp [Set.indicator_of_notMem hj]
  · simp [Set.indicator_of_notMem hi]

/-- **Nonnegativity of the Airy Hankel Fredholm determinant**: `0 ≤ airyHankelCdf s` for all
`s : ℝ`. -/
theorem airyHankelCdf_nonneg (s : ℝ) : 0 ≤ airyHankelCdf s := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let h : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-(n : ℤ))
  have hcell_eq := dyadicCell_eq_Ioc'
  have hvol (n : ℕ) (k : Fin (4 ^ n)) : (volume (dyadicCell n k)).toReal = h n := by
    have hh : 0 < h n := by dsimp only [h]; positivity
    rw [hcell_eq n k, Real.volume_Ioc,
      show ((k.val : ℝ) + 1) * h n - (k.val : ℝ) * h n = h n by ring, ENNReal.toReal_ofReal hh.le]
  have hcell_lt : ∀ (n : ℕ) (k : Fin (4 ^ n)), volume (dyadicCell n k) < ⊤ := fun n k ↦ by
    rw [hcell_eq]; exact measure_Ioc_lt_top
  let A : ∀ n : ℕ, Matrix (Fin (4 ^ n)) (Fin (4 ^ n)) ℝ := fun n ↦
    Matrix.of fun i j ↦
      (h n)⁻¹ * ∫ x in dyadicCell n i, ∫ y in dyadicCell n j, Real.airyAi (x + y + s)
  let M : ∀ n : ℕ, Matrix (Fin (4 ^ n)) (Fin (4 ^ n)) ℝ := fun n ↦ (h n)⁻¹ • A n
  let K : ℕ → ℝ → ℝ → ℝ := fun n ↦ twStepKer (dyadicCell n) (M n)
  have hdet_nn : ∀ n : ℕ, 0 ≤ measureFredholmDet μ (K n) := fun n ↦ by
    dsimp only [K, M]
    rw [measureFredholmDet_twStepKer_dyadic]
    exact det_one_sub_dyadicAvg_nonneg s n
  obtain ⟨C, hC, hAi1⟩ := abs_airyAi_le_exp_mul (σ := 1) zero_lt_one
  have hAi : ∀ t : ℝ, |Real.airyAi t| ≤ C * Real.exp (-t) := fun t ↦ by simpa using hAi1 t
  let w : ℝ → ℝ := fun x ↦ Real.sqrt (C * Real.exp (2 - s)) * Real.exp (-x)
  have hw_nn : ∀ x : ℝ, 0 ≤ w x := fun _ ↦ by positivity
  have hw_int : Integrable (fun x ↦ w x * w x) μ := by
    have hf : (fun x : ℝ ↦ w x * w x) = fun x ↦ (C * Real.exp (2 - s)) * Real.exp (-2 * x) :=
      funext fun x ↦ by
        dsimp only [w]
        rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity), ← Real.exp_add]; congr 2; ring
    exact hf ▸ (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul _
  have hKm (n : ℕ) : Measurable (Function.uncurry (K n)) := measurable_twStepKer_dyadic _
  have hK_bd : ∀ n x y, |K n x y| ≤ w x * w y := fun n x y ↦ by
    have hh : 0 < h n := by dsimp only [h]; positivity
    have hh_le : h n ≤ 1 := by
      dsimp only [h]; rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    by_cases hxy : (0 < x ∧ x ≤ (2 : ℝ) ^ n) ∧ (0 < y ∧ y ≤ (2 : ℝ) ^ n)
    · obtain ⟨i, hi, _⟩ := dyadicCell_mem_iff hxy.1.1 hxy.1.2
      obtain ⟨j, hj, _⟩ := dyadicCell_mem_iff hxy.2.1 hxy.2.2
      dsimp only [K]; rw [stepKernel_dyadic_eq_of_mem hi hj]
      dsimp only [M, A]; rw [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        ← mul_assoc, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hh)]
      let c := C * Real.exp (2 - s) * Real.exp (-x) * Real.exp (-y)
      have hbd_in : ∀ u ∈ dyadicCell n i, ∀ v ∈ dyadicCell n j,
          |Real.airyAi (u + v + s)| ≤ c := fun u hu v hv ↦ by
        rw [hcell_eq] at hi hj hu hv
        have hux : x - 1 ≤ u := by linarith [hi.2, hu.1, hh_le]
        have hvy : y - 1 ≤ v := by linarith [hj.2, hv.1, hh_le]
        refine (hAi (u + v + s)).trans ?_
        dsimp only [c]; rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC.le
      have hnorm_in : ∀ u ∈ dyadicCell n i,
          |∫ v in dyadicCell n j, Real.airyAi (u + v + s)| ≤ h n * c := fun u hu ↦ by
        have hle := norm_setIntegral_le_of_norm_le_const (hcell_lt n j) (C := c)
          fun v hv ↦ by rw [Real.norm_eq_abs]; exact hbd_in u hu v hv
        rw [Real.norm_eq_abs, Measure.real, hvol n j] at hle; exact hle.trans_eq (mul_comm _ _)
      have hnorm_out :
          |∫ u in dyadicCell n i, ∫ v in dyadicCell n j, Real.airyAi (u + v + s)| ≤
            h n * (h n * c) := by
        have hle := norm_setIntegral_le_of_norm_le_const (hcell_lt n i) (C := h n * c)
          fun u hu ↦ by rw [Real.norm_eq_abs]; exact hnorm_in u hu
        rw [Real.norm_eq_abs, Measure.real, hvol n i] at hle; exact hle.trans_eq (mul_comm _ _)
      have hw_eq : w x * w y = c := by
        dsimp only [w, c]; rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]; ring
      rw [hw_eq]
      calc (h n)⁻¹ * (h n)⁻¹ * _ ≤ (h n)⁻¹ * (h n)⁻¹ * (h n * (h n * c)) := by gcongr
        _ = c := by field_simp [hh.ne']
    · dsimp only [K]; rw [twStepKer_dyadic_eq_zero_of_not_mem _ hxy, abs_zero]
      exact mul_nonneg (hw_nn x) (hw_nn y)
  have hK_lim : ∀ x y : ℝ, Tendsto (fun n ↦ K n x y) atTop
      (𝓝 (if 0 < x ∧ 0 < y then airyHankelShift s x y else 0)) := fun x y ↦ by
    split_ifs with hpos
    · rw [airyHankelShift_def, Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
        (Real.continuous_airyAi.continuousAt (x := x + y + s)) (ε / 2) (half_pos hε)
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max x y)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / δ)
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have hh : 0 < h n := by dsimp only [h]; positivity
      have h2n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      have hxn : x ≤ (2 : ℝ) ^ n := by
        have : (N₁ : ℝ) ≤ n := by exact_mod_cast (le_max_left N₁ N₂).trans hn
        linarith [le_max_left x y]
      have hyn : y ≤ (2 : ℝ) ^ n := by
        have : (N₁ : ℝ) ≤ n := by exact_mod_cast (le_max_left N₁ N₂).trans hn
        linarith [le_max_right x y]
      have hhn : h n < δ / 2 := by
        have hn2 : 2 / δ < (2 : ℝ) ^ n := by
          have : (N₂ : ℝ) ≤ n := by exact_mod_cast (le_max_right N₁ N₂).trans hn
          linarith
        dsimp only [h]; rw [zpow_neg, zpow_natCast,
          inv_lt_comm₀ (pow_pos zero_lt_two n) (half_pos hδ)]
        have := (div_lt_iff₀ hδ).mp hn2
        linarith [show (δ / 2)⁻¹ = 2 / δ by field_simp [hδ.ne']]
      obtain ⟨i, hi, _⟩ := dyadicCell_mem_iff hpos.1 hxn
      obtain ⟨j, hj, _⟩ := dyadicCell_mem_iff hpos.2 hyn
      dsimp only [K]; rw [stepKernel_dyadic_eq_of_mem hi hj, Real.dist_eq]
      dsimp only [M, A]; rw [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, ← mul_assoc]
      have hsub : (h n)⁻¹ * (h n)⁻¹ *
          (∫ u in dyadicCell n i, ∫ v in dyadicCell n j, Real.airyAi (u + v + s)) -
          Real.airyAi (x + y + s) =
          (h n)⁻¹ * (h n)⁻¹ * ∫ u in dyadicCell n i, ∫ v in dyadicCell n j,
            (Real.airyAi (u + v + s) - Real.airyAi (x + y + s)) := by
        have hsub1 : ∀ u : ℝ, ∫ v in dyadicCell n j,
            (Real.airyAi (u + v + s) - Real.airyAi (x + y + s)) =
            (∫ v in dyadicCell n j, Real.airyAi (u + v + s)) - h n * Real.airyAi (x + y + s) :=
          fun u ↦ by
            have hct_v : Continuous fun v : ℝ ↦ Real.airyAi (u + v + s) :=
              Real.continuous_airyAi.comp
                ((continuous_const.add continuous_id).add continuous_const)
            rw [integral_sub
              (hct_v.integrableOn_Icc.mono_set (by rw [hcell_eq]; exact Ioc_subset_Icc_self))
              (integrableOn_const (hs := (hcell_lt n j).ne))]
            simp only [integral_const, Measure.real, Measure.restrict_apply_univ, hvol n j,
              smul_eq_mul]
        simp_rw [hsub1]
        have hint_u : IntegrableOn (fun u ↦ ∫ v in dyadicCell n j, Real.airyAi (u + v + s))
            (dyadicCell n i) := by
          have hct : Continuous fun p : ℝ × ℝ ↦ Real.airyAi (p.1 + p.2 + s) :=
            Real.continuous_airyAi.comp ((continuous_fst.add continuous_snd).add continuous_const)
          have hp : IntegrableOn (fun p : ℝ × ℝ ↦ Real.airyAi (p.1 + p.2 + s))
              (dyadicCell n i ×ˢ dyadicCell n j) :=
            (hct.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
              (Set.prod_mono (by rw [hcell_eq]; exact Ioc_subset_Icc_self)
                (by rw [hcell_eq]; exact Ioc_subset_Icc_self))
          rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hp
          exact hp.integral_prod_left
        rw [integral_sub hint_u (integrableOn_const (hs := (hcell_lt n i).ne))]
        simp only [integral_const, Measure.real, Measure.restrict_apply_univ, hvol n i, smul_eq_mul]
        field_simp [hh.ne']
      rw [hsub, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hh)]
      have hdiff_lt : ∀ u ∈ dyadicCell n i, ∀ v ∈ dyadicCell n j,
          |Real.airyAi (u + v + s) - Real.airyAi (x + y + s)| ≤ ε / 2 := fun u hu v hv ↦ by
        rw [hcell_eq] at hi hj hu hv
        have hd1 : |(u + v + s) - (x + y + s)| < δ := by
          rw [show (u + v + s) - (x + y + s) = (u - x) + (v - y) by ring]
          exact (abs_add_le _ _).trans_lt (by
            have hux : |u - x| ≤ h n :=
              abs_le.mpr ⟨by linarith [hi.2, hu.1], by linarith [hi.1, hu.2]⟩
            have hvy : |v - y| ≤ h n :=
              abs_le.mpr ⟨by linarith [hj.2, hv.1], by linarith [hj.1, hv.2]⟩
            linarith)
        exact (Real.dist_eq _ _ ▸ hcont (x := u + v + s) (by rw [Real.dist_eq]; exact hd1)).le
      have hin : ∀ u ∈ dyadicCell n i,
          |∫ v in dyadicCell n j, (Real.airyAi (u + v + s) - Real.airyAi (x + y + s))| ≤
            h n * (ε / 2) := fun u hu ↦ by
        have hle := norm_setIntegral_le_of_norm_le_const (hcell_lt n j) (C := ε / 2)
          fun v hv ↦ by rw [Real.norm_eq_abs]; exact hdiff_lt u hu v hv
        rw [Real.norm_eq_abs, Measure.real, hvol n j] at hle; exact hle.trans_eq (mul_comm _ _)
      have hout : |∫ u in dyadicCell n i, ∫ v in dyadicCell n j,
          (Real.airyAi (u + v + s) - Real.airyAi (x + y + s))| ≤ h n * (h n * (ε / 2)) := by
        have hle := norm_setIntegral_le_of_norm_le_const (hcell_lt n i) (C := h n * (ε / 2))
          fun u hu ↦ by rw [Real.norm_eq_abs]; exact hin u hu
        rw [Real.norm_eq_abs, Measure.real, hvol n i] at hle; exact hle.trans_eq (mul_comm _ _)
      calc (h n)⁻¹ * (h n)⁻¹ * _ ≤
            (h n)⁻¹ * (h n)⁻¹ * (h n * (h n * (ε / 2))) := by gcongr
        _ = ε / 2 := by field_simp [hh.ne']
        _ < ε := half_lt_self hε
    · refine tendsto_const_nhds.congr fun n ↦ (stepKernel_dyadic_eq_zero_of_nonpos
        (by by_contra h'; push Not at h'; exact hpos h')).symm
  have hlim := tendsto_measureFredholmDet_of_dominated hKm hw_nn hw_nn hK_bd hw_int hK_lim
  have hdet_eq :
      measureFredholmDet μ (fun x y ↦ if 0 < x ∧ 0 < y then airyHankelShift s x y else 0) =
        airyHankelCdf s := by
    rw [airyHankelCdf_eq_measureFredholmDet]
    exact measureFredholmDet_congr_ae_Ioi fun x hx y hy ↦ by simp [hx, hy, airyHankelShift_def]
  rw [hdet_eq] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall hdet_nn)

/-- **Tracy–Widom / Ferrari–Spohn determinant identity**: for all `s : ℝ`,
`goeAiryFredholmDet s = (airyHankelCdf s) ^ 2`. -/
theorem goeAiryFredholmDet_eq_airyHankelCdf_sq (s : ℝ) :
    goeAiryFredholmDet s = (airyHankelCdf s) ^ 2 := by
  obtain ⟨s₀, hs₀⟩ := goeAiryFredholmDet_eq_airyHankelCdf_sq_of_large
  let f : ℂ → ℂ := goeAiryFredholmDetC
  let g : ℂ → ℂ := fun z ↦ (airyHankelCdfC z) ^ 2
  have hf : AnalyticOnNhd ℂ f Set.univ :=
    differentiable_goeAiryFredholmDetC.differentiableOn.analyticOnNhd isOpen_univ
  have hg : AnalyticOnNhd ℂ g Set.univ :=
    (differentiable_airyHankelCdfC.pow 2).differentiableOn.analyticOnNhd isOpen_univ
  have hfreq : ∃ᶠ z in 𝓝[≠] ((s₀ + 1 : ℝ) : ℂ), f z = g z := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨V, hVo, hVm, hVU⟩ := mem_nhdsWithin.mp hU
    obtain ⟨r, hr0, hrV⟩ := Metric.isOpen_iff.mp hVo _ hVm
    let t : ℝ := s₀ + 1 + min (r / 2) 1
    have hmin : 0 < min (r / 2) 1 := lt_min (half_pos hr0) zero_lt_one
    have ht_ne : (t : ℂ) ≠ ((s₀ + 1 : ℝ) : ℂ) := fun h ↦ by
      have := Complex.ofReal_injective h; linarith
    have ht_V : (t : ℂ) ∈ V := hrV (by
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, show t - (s₀ + 1) = min (r / 2) 1 by dsimp only [t]; ring,
        abs_of_pos hmin]
      linarith [min_le_left (r / 2) 1])
    refine ⟨(t : ℂ), hVU ⟨ht_V, ht_ne⟩, ?_⟩
    dsimp only [f, g]
    rw [goeAiryFredholmDetC_ofReal, airyHankelCdfC_ofReal, ← Complex.ofReal_pow,
      hs₀ t (by linarith)]
  have heq : f (s : ℂ) = g (s : ℂ) :=
    hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_univ (Set.mem_univ _) hfreq
      (Set.mem_univ _)
  dsimp only [f, g] at heq
  rw [goeAiryFredholmDetC_ofReal, airyHankelCdfC_ofReal, ← Complex.ofReal_pow] at heq
  exact Complex.ofReal_injective heq

/-- **Square-root GOE Airy identity**: for all `s : ℝ`,
`Real.sqrt (goeAiryFredholmDet s) = airyHankelCdf s`. -/
theorem sqrt_goeAiryFredholmDet_eq_airyHankelCdf (s : ℝ) :
    Real.sqrt (goeAiryFredholmDet s) = airyHankelCdf s := by
  rw [goeAiryFredholmDet_eq_airyHankelCdf_sq, Real.sqrt_sq (airyHankelCdf_nonneg s)]

/-- Nonnegativity of `goeAiryFredholmDet s` for all `s : ℝ`. -/
theorem goeAiryFredholmDet_nonneg (s : ℝ) : 0 ≤ goeAiryFredholmDet s := by
  rw [goeAiryFredholmDet_eq_airyHankelCdf_sq]; positivity

/-- Right-tail limit `goeAiryFredholmDet s → 1` as `s → +∞`. -/
theorem tendsto_goeAiryFredholmDet_atTop : Tendsto goeAiryFredholmDet atTop (𝓝 1) := by
  have hfun : goeAiryFredholmDet = fun s ↦ (airyHankelCdf s) ^ 2 :=
    funext goeAiryFredholmDet_eq_airyHankelCdf_sq
  rw [hfun]
  simpa using tendsto_airyHankelCdf_atTop.pow 2

/-- Explicit Fredholm series expansion of `airyHankelCdf s`, matching
`EdgeUniversality.tracyWidomGOECdf s` term-by-term. -/
theorem airyHankelCdf_eq_series (s : ℝ) :
    airyHankelCdf s =
      ∑' k : ℕ, (-1 : ℝ) ^ k / (k.factorial : ℝ) *
        ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (0 : ℝ)),
          (Matrix.of fun i j : Fin k ↦ (TauCeti.airyAi (x i + x j + s)).re).det := by
  rw [airyHankelCdf_def]
  simp_rw [airyHankelTerm_def]

/-! ### Ferrari–Spohn rank-one perturbed Airy kernel and factorization -/

/-- The Ferrari--Spohn rank-one perturbed Airy kernel
`K_Ai(x, y) + Ai(x) * (1 - ∫_y^∞ Ai(u) du)`. -/
def airyGOERankOneKernel (x y : ℝ) : ℝ :=
  (airyKernel (x : ℂ) (y : ℂ)).re +
    Real.airyAi x * (1 - ∫ u in Ioi y, Real.airyAi u)

/-- Definitional expansion of `ProbabilityTheory.airyGOERankOneKernel`. -/
theorem airyGOERankOneKernel_def (x y : ℝ) :
    airyGOERankOneKernel x y =
      (airyKernel (x : ℂ) (y : ℂ)).re +
        Real.airyAi x * (1 - ∫ u in Ioi y, Real.airyAi u) := (rfl)

private lemma hankel_ferrari_spohn_matrix_det {N : ℕ} (b : ℕ → ℝ)
    (hb : ∀ m ≥ N, b m = 0) :
    let B : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ b (i.val + j.val)
    let Bp : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ b (i.val + j.val + 1)
    let R : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i _ ↦ b i.val
    (1 - (B - Bp + Bp * B + R * (1 - B))).det = (1 - B).det ^ 2 := by
  intro B Bp R
  let J : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ if i ≤ j then 1 else 0
  have hJ_det : J.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (fun i j hij ↦ by
      simp only [J, Matrix.of_apply]; exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hij h).elim)]
    simp [J]
  have hcomm : J * (R - Bp) = B * J := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.sub_apply, J, B, Bp, R, Matrix.of_apply]
    have hL : ∑ r : Fin N, (if i ≤ r then (1 : ℝ) else 0) * (b r.val - b (r.val + k.val + 1)) =
        (∑ r ∈ Finset.Ico i.val N, b r) - ∑ r ∈ Finset.Ico i.val N, b (r + k.val + 1) := by
      rw [← Finset.sum_sub_distrib, show (∑ r : Fin N, (if i ≤ r then (1 : ℝ) else 0) *
          (b r.val - b (r.val + k.val + 1))) = ∑ r ∈ Finset.univ.filter (i ≤ ·),
          (b r.val - b (r.val + k.val + 1)) from by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring]
      refine Finset.sum_nbij Fin.val (fun r hr ↦ Finset.mem_Ico.mpr
        ⟨(Finset.mem_filter.mp hr).2, r.isLt⟩) (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
        (fun _ _ ↦ rfl)
      simp only [Finset.mem_coe, Finset.mem_Ico] at hm
      exact ⟨⟨m, hm.2⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩), rfl⟩
    have hR : ∑ j : Fin N, b (i.val + j.val) * (if j ≤ k then (1 : ℝ) else 0) =
        ∑ m ∈ Finset.Ico i.val (i.val + k.val + 1), b m := by
      rw [show (∑ j : Fin N, b (i.val + j.val) * (if j ≤ k then (1 : ℝ) else 0)) =
          ∑ j ∈ Finset.univ.filter (· ≤ k), b (i.val + j.val) from by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring]
      refine Finset.sum_nbij (fun j : Fin N ↦ i.val + j.val) (fun j hj ↦ Finset.mem_Ico.mpr
        ⟨Nat.le_add_right _ _, by have := (Finset.mem_filter.mp hj).2; omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by dsimp only at h; omega)) (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
      simp only [Finset.mem_coe, Finset.mem_Ico] at hm
      refine ⟨⟨m - i.val, by have := k.isLt; omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by change m - i.val ≤ k.val; omega⟩), by dsimp only; omega⟩
    have hshift : ∑ r ∈ Finset.Ico i.val N, b (r + k.val + 1) =
        ∑ m ∈ Finset.Ico (i.val + k.val + 1) (N + k.val + 1), b m :=
      Finset.sum_nbij (· + k.val + 1) (fun r hr ↦ by rw [Finset.mem_Ico] at hr ⊢; omega)
        (fun _ _ _ _ h ↦ by dsimp only at h; omega) (fun m hm ↦ by
          simp only [Finset.mem_coe, Finset.mem_Ico] at hm
          exact ⟨m - k.val - 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr (by omega)),
            by dsimp only; omega⟩) (fun _ _ ↦ rfl)
    have hpad1 : ∑ m ∈ Finset.Ico i.val N, b m = ∑ m ∈ Finset.Ico i.val (N + k.val + 1), b m :=
      Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega)) fun m hm hnot ↦ by
        rw [Finset.mem_Ico] at hm hnot; exact hb m (by omega)
    have hsplit := Finset.sum_Ico_consecutive b (m := i.val) (n := i.val + k.val + 1)
      (k := N + k.val + 1) (by omega) (by have := i.isLt; omega)
    linarith
  have hsim : J * (1 + Bp - R) = (1 - B) * J := by
    calc J * (1 + Bp - R) = J - J * (R - Bp) := by noncomm_ring
      _ = J - B * J := by rw [hcomm]
      _ = (1 - B) * J := by noncomm_ring
  have hdet_eq : (1 + Bp - R).det = (1 - B).det := by
    simpa [Matrix.det_mul, hJ_det] using congrArg Matrix.det hsim
  rw [show 1 - (B - Bp + Bp * B + R * (1 - B)) = (1 + Bp - R) * (1 - B) by noncomm_ring,
    Matrix.det_mul, hdet_eq, sq]

private lemma dyadic_geom_sum_exp_le (n : ℕ) :
    let h : ℝ := (2 : ℝ) ^ (-(n : ℤ))
    ∑ j : Fin (4 ^ n), h * Real.exp (-((j.val : ℝ) * h)) ≤ Real.exp 1 := by
  intro h
  have hh : 0 < h := by dsimp only [h]; positivity
  have hh_le : h ≤ 1 := by
    dsimp only [h]; rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  let r : ℝ := Real.exp (-h)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh)
  have hsum : ∑ j : Fin (4 ^ n), h * Real.exp (-((j.val : ℝ) * h)) =
      h * ∑ j ∈ Finset.range (4 ^ n), r ^ j := by
    rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦ h * Real.exp (-((k : ℝ) * h)))]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Real.exp_natCast_mul]; congr 2; ring
  have hhr : h * r ≤ 1 - r := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp h) hr_pos.le
    rw [show r * (h + 1) = h * r + r by ring, show r * Real.exp h = 1 by
      dsimp only [r]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]] at this
    linarith
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  have hfrac : (r ^ (4 ^ n) - 1) / (r - 1) ≤ (h * r)⁻¹ := by
    rw [show (r ^ (4 ^ n) - 1) / (r - 1) = (1 - r ^ (4 ^ n)) / (1 - r) from by
      rw [← neg_div_neg_eq]; congr 1 <;> ring]
    exact ((div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le (4 ^ n)])
      h1r_pos.le).trans (one_div_le_one_div_of_le (by positivity) hhr)).trans_eq (one_div _)
  calc ∑ j : Fin (4 ^ n), h * Real.exp (-((j.val : ℝ) * h))
      = h * ((r ^ (4 ^ n) - 1) / (r - 1)) := by rw [hsum, geom_sum_eq hr_lt.ne]
    _ ≤ h * (h * r)⁻¹ := mul_le_mul_of_nonneg_left hfrac hh.le
    _ = r⁻¹ := by field_simp [hh.ne', hr_pos.ne']
    _ = Real.exp h := by dsimp only [r]; rw [Real.exp_neg, inv_inv]
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hh_le

private lemma dyadic_sum_eq_integral_Ioi (n : ℕ) (f : ℕ → ℝ) :
    let h : ℝ := (2 : ℝ) ^ (-(n : ℤ))
    ∑ j : Fin (4 ^ n), h * f j.val =
      ∫ t in Ioi (0 : ℝ),
        ∑ j : Fin (4 ^ n), (dyadicCell n j).indicator (fun _ ↦ f j.val) t := by
  intro h
  have hh : 0 < h := by dsimp only [h]; positivity
  have hint : ∀ j : Fin (4 ^ n),
      IntegrableOn (fun t ↦ (dyadicCell n j).indicator (fun _ ↦ f j.val) t) (Ioi (0 : ℝ)) :=
    fun j ↦ ((integrable_indicator_iff (by rw [dyadicCell_eq_Ioc']; exact measurableSet_Ioc)).mpr
      (integrableOn_const (hs := by
        rw [dyadicCell_eq_Ioc']; exact measure_Ioc_lt_top.ne))).mono_measure
      Measure.restrict_le_self
  rw [integral_finsetSum _ fun j _ ↦ hint j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hEm : MeasurableSet (dyadicCell n j) := by
    rw [dyadicCell_eq_Ioc']; exact measurableSet_Ioc
  rw [integral_indicator hEm, Measure.restrict_restrict hEm,
    inter_eq_left.mpr (fun t ht ↦ (dyadicCell_mem_Ioi_pow ht).1),
    setIntegral_const, smul_eq_mul, Measure.real, dyadicCell_eq_Ioc', Real.volume_Ioc,
    show ((j.val : ℝ) + 1) * h - (j.val : ℝ) * h = h by ring, ENNReal.toReal_ofReal hh.le]

private lemma dyadic_ind_sum_eval {n : ℕ} (f : ℕ → ℝ) {t : ℝ} (ht0 : 0 < t)
    (htn : t ≤ (2 : ℝ) ^ n) :
    ∃ k : Fin (4 ^ n), t ∈ dyadicCell n k ∧
      (∑ j : Fin (4 ^ n), (dyadicCell n j).indicator (fun _ ↦ f j.val) t) = f k.val := by
  obtain ⟨k, hk, _⟩ := dyadicCell_mem_iff ht0 htn
  refine ⟨k, hk, ?_⟩
  rw [Finset.sum_eq_single k (fun j _ hj ↦ Set.indicator_of_notMem
    (Set.disjoint_left.mp (dyadicCell_pairwise_disjoint n hj.symm) hk) _)
    (fun h ↦ absurd (Finset.mem_univ k) h), Set.indicator_of_mem hk]

private lemma dyadic_ind_sum_eval_outside {n : ℕ} (f : ℕ → ℝ) {t : ℝ}
    (ht : ¬ (0 < t ∧ t ≤ (2 : ℝ) ^ n)) :
    (∑ j : Fin (4 ^ n), (dyadicCell n j).indicator (fun _ ↦ f j.val) t) = 0 :=
  Finset.sum_eq_zero fun _ _ ↦
    Set.indicator_of_notMem (fun hm ↦ ht (dyadicCell_mem_Ioi_pow hm)) _

private noncomputable def dyadicIdx (n : ℕ) (z : ℝ) : ℕ :=
  if hz : 0 < z ∧ z ≤ (2 : ℝ) ^ n then (dyadicCell_mem_iff hz.1 hz.2).choose.val else 0

private lemma dyadicIdx_eq_of_mem {n : ℕ} {i : Fin (4 ^ n)} {z : ℝ}
    (hz : z ∈ dyadicCell n i) : dyadicIdx n z = i.val ∧
      (i.val : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) = twDyadicR n z - (2 : ℝ) ^ (-(n : ℤ)) := by
  have hz' := dyadicCell_mem_Ioi_pow hz
  obtain ⟨hk, hkR⟩ := (dyadicCell_mem_iff hz'.1 hz'.2).choose_spec
  have heq : (dyadicCell_mem_iff hz'.1 hz'.2).choose = i :=
    by_contra fun hne ↦ Set.disjoint_left.mp (dyadicCell_pairwise_disjoint n hne) hk hz
  refine ⟨?_, by rw [← hkR, heq, zpow_neg, zpow_natCast]; ring⟩
  dsimp only [dyadicIdx]
  split_ifs with h
  · exact congrArg Fin.val heq
  · exact absurd hz' h

private lemma tendsto_integral_Ioi_dyadic_step {f : ℕ → ℕ → ℝ} {bound lim : ℝ → ℝ}
    (hbd_nn : ∀ t, 0 ≤ bound t) (hbd_int : IntegrableOn bound (Ioi (0 : ℝ)))
    (hbd : ∀ n, ∀ t > 0, ∀ k : Fin (4 ^ n), t ∈ dyadicCell n k → |f n k.val| ≤ bound t)
    (hlim : ∀ t > 0, Tendsto (fun n ↦ f n (dyadicIdx n t)) atTop (𝓝 (lim t))) :
    Tendsto (fun n ↦ ∫ t in Ioi (0 : ℝ),
        ∑ k : Fin (4 ^ n), (dyadicCell n k).indicator (fun _ ↦ f n k.val) t)
      atTop (𝓝 (∫ t in Ioi (0 : ℝ), lim t)) := by
  refine tendsto_integral_of_dominated_convergence bound
    (fun n ↦ (Finset.measurable_sum _ fun k _ ↦ measurable_const.indicator
      (by rw [dyadicCell_eq_Ioc']; exact measurableSet_Ioc)).aestronglyMeasurable)
    hbd_int ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht0
    by_cases ht : t ≤ (2 : ℝ) ^ n
    · obtain ⟨k, hk, heq⟩ := dyadic_ind_sum_eval (f n) ht0 ht
      rw [heq, Real.norm_eq_abs]; exact hbd n t ht0 k hk
    · rw [dyadic_ind_sum_eval_outside (f n) (by tauto), norm_zero]; exact hbd_nn t
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht0
    have h2 : ∀ᶠ n : ℕ in atTop, t ≤ (2 : ℝ) ^ n :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
        (eventually_ge_atTop t)
    refine (hlim t ht0).congr' (h2.mono fun n hn ↦ ?_)
    obtain ⟨k, hk, heq⟩ := dyadic_ind_sum_eval (f n) ht0 hn
    dsimp only; rw [heq, (dyadicIdx_eq_of_mem hk).1]

private lemma measureFredholmDet_Ioi_shift (K : ℝ → ℝ → ℝ) (s : ℝ) :
    measureFredholmDet (volume.restrict (Ioi s)) K =
      measureFredholmDet (volume.restrict (Ioi (0 : ℝ))) (fun x y ↦ K (x + s) (y + s)) := by
  rw [measureFredholmDet_def, measureFredholmDet_def]
  congr 1; funext k; congr 1
  rw [measureFredholmTerm_def, measureFredholmTerm_def]
  let e : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ ↦ MeasurableEquiv.addRight s
  have hmp : MeasurePreserving e (Measure.pi (fun _ : Fin k ↦ volume.restrict (Ioi (0 : ℝ))))
      (Measure.pi (fun _ : Fin k ↦ volume.restrict (Ioi s))) := by
    refine ⟨e.measurable, (Measure.pi_eq fun t ht ↦ ?_).symm⟩
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi ht)]
    have hpre :
        e ⁻¹' Set.univ.pi t = Set.univ.pi (fun i ↦ (fun x : ℝ ↦ x + s) ⁻¹' (t i)) := by
      ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]; rfl
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Measure.map_apply (measurable_add_const s) (ht i),
      (measurePreserving_add_right_Ioi s).map_eq]
  rw [← hmp.integral_comp']
  simp_rw [show ∀ (x : Fin k → ℝ) (i : Fin k), e x i = x i + s from fun _ _ ↦ rfl]

/-- **Ferrari--Spohn rank-one Fredholm factorization**: for every `s : ℝ`,
`measureFredholmDet (volume.restrict (Ioi s)) airyGOERankOneKernel = (airyHankelCdf s) ^ 2`. -/
theorem measureFredholmDet_airyGOERankOneKernel_eq_sq (s : ℝ) :
    measureFredholmDet (volume.restrict (Ioi s)) airyGOERankOneKernel =
      (airyHankelCdf s) ^ 2 := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let h : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-(n : ℤ))
  have hh_pos (n : ℕ) : 0 < h n := by dsimp only [h]; positivity
  have hh_le_one (n : ℕ) : h n ≤ 1 := by
    dsimp only [h]; rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hh_lim : Tendsto h atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 2))).congr fun n ↦ by
        dsimp only [Function.comp_apply, h]; rw [zpow_neg, zpow_natCast]
  have h2_top : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have h4n_mul (n : ℕ) : (4 ^ n : ℕ) * h n = (2 : ℝ) ^ n := by
    dsimp only [h]; push_cast
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, zpow_neg, zpow_natCast,
      show 2 * n = n + n by omega, pow_add, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero n two_ne_zero), mul_one]
  let p : ℕ → ℝ → ℝ := fun n x ↦ twDyadicR n x - h n
  have hp_lim {x : ℝ} (hx : 0 < x) : Tendsto (fun n ↦ p n x) atTop (𝓝 x) := by
    simpa [p] using (tendsto_dyadicRight hx).sub hh_lim
  let b : ℕ → ℕ → ℝ := fun n m ↦
    if m < 4 ^ n then h n * Real.airyAi ((m : ℝ) * h n + s) else 0
  let B : (n : ℕ) → Matrix (Fin (4 ^ n)) (Fin (4 ^ n)) ℝ := fun n ↦
    Matrix.of fun i j ↦ b n (i.val + j.val)
  let Bp : (n : ℕ) → Matrix (Fin (4 ^ n)) (Fin (4 ^ n)) ℝ := fun n ↦
    Matrix.of fun i j ↦ b n (i.val + j.val + 1)
  let R : (n : ℕ) → Matrix (Fin (4 ^ n)) (Fin (4 ^ n)) ℝ := fun n ↦
    Matrix.of fun i _ ↦ b n i.val
  let M₂ : (n : ℕ) → Matrix (Fin (4 ^ n)) (Fin (4 ^ n)) ℝ := fun n ↦
    B n - Bp n + Bp n * B n + R n * (1 - B n)
  have hdet_sq (n : ℕ) : (1 - M₂ n).det = (1 - B n).det ^ 2 :=
    hankel_ferrari_spohn_matrix_det (b n) fun m hm ↦ by simp [b, not_lt.mpr hm]
  obtain ⟨C, hC, hAi1⟩ := abs_airyAi_le_exp_mul (σ := 1) zero_lt_one
  have hAi (t : ℝ) : |Real.airyAi t| ≤ C * Real.exp (-t) := by simpa using hAi1 t
  have hb_le (n m : ℕ) : |b n m| ≤ h n * (C * Real.exp (-((m : ℝ) * h n + s))) := by
    dsimp only [b]; split_ifs
    · rw [abs_mul, abs_of_pos (hh_pos n)]; exact mul_le_mul_of_nonneg_left (hAi _) (hh_pos n).le
    · rw [abs_zero]; positivity
  have hinv_b_le (n m : ℕ) {a : ℝ} (ha : a ≤ (m : ℝ) * h n) :
      (h n)⁻¹ * |b n m| ≤ C * Real.exp (-a - s) := by
    calc (h n)⁻¹ * |b n m|
        ≤ (h n)⁻¹ * (h n * (C * Real.exp (-((m : ℝ) * h n + s)))) :=
          mul_le_mul_of_nonneg_left (hb_le n m) (by positivity)
      _ = C * Real.exp (-((m : ℝ) * h n + s)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (hh_pos n).ne', one_mul]
      _ ≤ C * Real.exp (-a - s) := by gcongr; linarith
  have hstepB_lim :
      Tendsto (fun n ↦ measureFredholmDet μ (twStepKer (dyadicCell n) ((h n)⁻¹ • B n)))
        atTop (𝓝 (airyHankelCdf s)) := by
    let w : ℝ → ℝ := fun x ↦ Real.sqrt (C * Real.exp (2 - s)) * Real.exp (-x)
    have hw_nn (x : ℝ) : 0 ≤ w x := by positivity
    have hw_int : Integrable (fun x ↦ w x * w x) μ := by
      have hf : (fun x : ℝ ↦ w x * w x) =
          fun x ↦ (C * Real.exp (2 - s)) * Real.exp (-2 * x) := funext fun x ↦ by
        dsimp only [w]
        rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity), ← Real.exp_add]; congr 2; ring
      exact hf ▸ (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul _
    have hK_bd (n : ℕ) (x y : ℝ) :
        |twStepKer (dyadicCell n) ((h n)⁻¹ • B n) x y| ≤ w x * w y := by
      by_cases hxy : (0 < x ∧ x ≤ (2 : ℝ) ^ n) ∧ (0 < y ∧ y ≤ (2 : ℝ) ^ n)
      · obtain ⟨i, hi, _⟩ := dyadicCell_mem_iff hxy.1.1 hxy.1.2
        obtain ⟨j, hj, _⟩ := dyadicCell_mem_iff hxy.2.1 hxy.2.2
        rw [stepKernel_dyadic_eq_of_mem hi hj, Matrix.smul_apply, smul_eq_mul,
          abs_mul, abs_of_pos (inv_pos.mpr (hh_pos n))]
        rw [dyadicCell_eq_Ioc'] at hi hj
        have hix : x - 1 ≤ (i.val : ℝ) * h n := by linarith [hi.2, hh_le_one n]
        have hjy : y - 1 ≤ (j.val : ℝ) * h n := by linarith [hj.2, hh_le_one n]
        rw [show w x * w y = C * Real.exp (2 - s) * Real.exp (-x) * Real.exp (-y) from by
          dsimp only [w]; rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]; ring]
        refine (hinv_b_le n (i.val + j.val) (a := (x - 1) + (y - 1))
          (by push_cast; linarith)).trans_eq ?_
        rw [show -(x - 1 + (y - 1)) - s = (2 - s) + (-x) + (-y) by ring,
          Real.exp_add, Real.exp_add]; ring
      · rw [twStepKer_dyadic_eq_zero_of_not_mem _ hxy, abs_zero]
        exact mul_nonneg (hw_nn x) (hw_nn y)
    have hK_lim (x y : ℝ) :
        Tendsto (fun n ↦ twStepKer (dyadicCell n) ((h n)⁻¹ • B n) x y) atTop
          (𝓝 (if 0 < x ∧ 0 < y then Real.airyAi (x + y + s) else 0)) := by
      split_ifs with hpos
      · have hev : ∀ᶠ n : ℕ in atTop,
            twStepKer (dyadicCell n) ((h n)⁻¹ • B n) x y =
              Real.airyAi (p n x + p n y + s) := by
          filter_upwards [h2_top.eventually (eventually_ge_atTop (x + y + 2))] with n hn
          obtain ⟨i, hi, _⟩ := dyadicCell_mem_iff hpos.1 (by linarith)
          obtain ⟨j, hj, _⟩ := dyadicCell_mem_iff hpos.2 (by linarith)
          have hpx := (dyadicIdx_eq_of_mem hi).2; have hpy := (dyadicIdx_eq_of_mem hj).2
          have hsum_lt : i.val + j.val < 4 ^ n := by
            rw [dyadicCell_eq_Ioc'] at hi hj
            exact_mod_cast lt_of_mul_lt_mul_right (by
              rw [h4n_mul n]; push_cast; linarith [hi.1, hj.1] :
              ((i.val + j.val : ℕ) : ℝ) * h n < (4 ^ n : ℕ) * h n) (hh_pos n).le
          rw [stepKernel_dyadic_eq_of_mem hi hj, Matrix.smul_apply, smul_eq_mul]
          simp only [B, Matrix.of_apply, b, ite_eq_left_iff.mpr fun hc ↦ (hc hsum_lt).elim]
          rw [← mul_assoc, inv_mul_cancel₀ (hh_pos n).ne', one_mul]
          congr 1; push_cast; linarith
        exact (Real.continuous_airyAi.continuousAt.tendsto.comp
          (((hp_lim hpos.1).add (hp_lim hpos.2)).add (tendsto_const_nhds (x := s)))).congr'
          (hev.mono fun _ hn ↦ hn.symm)
      · exact tendsto_const_nhds.congr fun n ↦
          (stepKernel_dyadic_eq_zero_of_nonpos
            (by by_contra h'; push Not at h'; exact hpos h')).symm
    have hlim := tendsto_measureFredholmDet_of_dominated
      (fun n ↦ measurable_twStepKer_dyadic _) hw_nn hw_nn hK_bd hw_int hK_lim
    have heq : measureFredholmDet μ
        (fun x y ↦ if 0 < x ∧ 0 < y then Real.airyAi (x + y + s) else 0) = airyHankelCdf s := by
      rw [airyHankelCdf_eq_measureFredholmDet]
      exact measureFredholmDet_congr_ae_Ioi fun x hx y hy ↦ by simp [hx, hy]
    exact heq ▸ hlim
  have hstepM2_lim :
      Tendsto (fun n ↦ measureFredholmDet μ (twStepKer (dyadicCell n) ((h n)⁻¹ • M₂ n)))
        atTop (𝓝 (measureFredholmDet (volume.restrict (Ioi s)) airyGOERankOneKernel)) := by
    let A₂ : ℝ := 2 * C * Real.exp (2 - s) + C ^ 2 * Real.exp (3 - 2 * s) +
      C * Real.exp (1 - s) * (1 + C * Real.exp (1 - s))
    let w₁ : ℝ → ℝ := fun x ↦ A₂ * Real.exp (-x)
    let w₂ : ℝ → ℝ := fun _ ↦ 1
    have hw₁_nn (x : ℝ) : 0 ≤ w₁ x := by positivity
    have hw₂_nn (y : ℝ) : 0 ≤ w₂ y := zero_le_one
    have hw_int : Integrable (fun x ↦ w₁ x * w₂ x) μ :=
      ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul A₂).congr
        (.of_forall fun x ↦ by dsimp only [w₁, w₂]; ring_nf)
    have hK_bd (n : ℕ) (x y : ℝ) :
        |twStepKer (dyadicCell n) ((h n)⁻¹ • M₂ n) x y| ≤ w₁ x * w₂ y := by
      by_cases hxy : (0 < x ∧ x ≤ (2 : ℝ) ^ n) ∧ (0 < y ∧ y ≤ (2 : ℝ) ^ n)
      · obtain ⟨i, hi, _⟩ := dyadicCell_mem_iff hxy.1.1 hxy.1.2
        obtain ⟨j, hj, _⟩ := dyadicCell_mem_iff hxy.2.1 hxy.2.2
        rw [stepKernel_dyadic_eq_of_mem hi hj, Matrix.smul_apply, smul_eq_mul]
        rw [dyadicCell_eq_Ioc'] at hi hj
        have hix_lo : x - 1 ≤ (i.val : ℝ) * h n := by linarith [hi.2, hh_le_one n]
        have hj0 : 0 ≤ (j.val : ℝ) * h n := by positivity
        have hsum_exp := dyadic_geom_sum_exp_le n
        have h1 : |(h n)⁻¹ * B n i j| ≤ C * Real.exp (2 - s) * Real.exp (-x) := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr (hh_pos n))]
          refine (hinv_b_le n (i.val + j.val) (a := x - 2) (by push_cast; linarith)).trans_eq ?_
          rw [show -(x - 2) - s = (2 - s) + (-x) by ring, Real.exp_add]; ring
        have h2 : |(h n)⁻¹ * Bp n i j| ≤ C * Real.exp (2 - s) * Real.exp (-x) := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr (hh_pos n))]
          refine (hinv_b_le n (i.val + j.val + 1) (a := x - 2)
            (by push_cast; linarith [hh_pos n])).trans_eq ?_
          rw [show -(x - 2) - s = (2 - s) + (-x) by ring, Real.exp_add]; ring
        have h3 :
            |(h n)⁻¹ * (Bp n * B n) i j| ≤ C ^ 2 * Real.exp (3 - 2 * s) * Real.exp (-x) := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr (hh_pos n)), Matrix.mul_apply]
          simp only [Bp, B, Matrix.of_apply]
          have hsum_le : |∑ k : Fin (4 ^ n), b n (i.val + k.val + 1) * b n (k.val + j.val)| ≤
              h n * (C ^ 2 * Real.exp (2 - 2 * s) * Real.exp (-x)) *
                ∑ k : Fin (4 ^ n), h n * Real.exp (-((k.val : ℝ) * h n)) := by
            rw [Finset.mul_sum]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
            have hk0 : 0 ≤ (k.val : ℝ) * h n := by positivity
            have hex : Real.exp (-(((i.val + k.val + 1 : ℕ) : ℝ) * h n + s)) *
                  Real.exp (-(((k.val + j.val : ℕ) : ℝ) * h n + s)) ≤
                Real.exp (2 - 2 * s) * Real.exp (-x) * Real.exp (-((k.val : ℝ) * h n)) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              exact Real.exp_le_exp.mpr (by push_cast; linarith [hh_pos n])
            rw [abs_mul]
            refine (mul_le_mul (hb_le n _) (hb_le n _) (abs_nonneg _) (by positivity)).trans ?_
            exact (le_of_eq (by ring : _ = h n ^ 2 * C ^ 2 *
                (Real.exp (-(((i.val + k.val + 1 : ℕ) : ℝ) * h n + s)) *
                  Real.exp (-(((k.val + j.val : ℕ) : ℝ) * h n + s))))).trans
              ((mul_le_mul_of_nonneg_left hex (by positivity)).trans_eq (by ring))
          calc (h n)⁻¹ * _ ≤
                (h n)⁻¹ * (h n * (C ^ 2 * Real.exp (2 - 2 * s) * Real.exp (-x)) *
                  ∑ k : Fin (4 ^ n), h n * Real.exp (-((k.val : ℝ) * h n))) := by gcongr
            _ = C ^ 2 * Real.exp (2 - 2 * s) * Real.exp (-x) *
                  ∑ k : Fin (4 ^ n), h n * Real.exp (-((k.val : ℝ) * h n)) := by
                rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hh_pos n).ne', one_mul]
            _ ≤ C ^ 2 * Real.exp (2 - 2 * s) * Real.exp (-x) * Real.exp 1 := by gcongr
            _ = _ := by
                rw [mul_right_comm _ (Real.exp (-x)), mul_assoc (C ^ 2), ← Real.exp_add]; ring_nf
        have h4 : |(h n)⁻¹ * (R n * (1 - B n)) i j| ≤
            C * Real.exp (1 - s) * (1 + C * Real.exp (1 - s)) * Real.exp (-x) := by
          have hentry : (R n * (1 - B n)) i j =
              b n i.val * (1 - ∑ k : Fin (4 ^ n), b n (k.val + j.val)) := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply]
            simp only [R, B, Matrix.of_apply]; rw [← Finset.mul_sum]; ring
          have hrx : (h n)⁻¹ * |b n i.val| ≤ C * Real.exp (1 - s) * Real.exp (-x) := by
            refine (hinv_b_le n i.val (a := x - 1) hix_lo).trans_eq ?_
            rw [show -(x - 1) - s = (1 - s) + (-x) by ring, Real.exp_add]; ring
          have hsum_b : |∑ k : Fin (4 ^ n), b n (k.val + j.val)| ≤ C * Real.exp (1 - s) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have h1 : ∑ k : Fin (4 ^ n), |b n (k.val + j.val)| ≤
                C * Real.exp (-s) * ∑ k : Fin (4 ^ n), h n * Real.exp (-((k.val : ℝ) * h n)) := by
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ (hb_le n _).trans ?_
              have hex : Real.exp (-(((k.val + j.val : ℕ) : ℝ) * h n + s)) ≤
                  Real.exp (-s) * Real.exp (-((k.val : ℝ) * h n)) := by
                rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by push_cast; linarith)
              calc h n * (C * Real.exp _) ≤ h n * (C * (Real.exp (-s) * Real.exp _)) := by gcongr
                _ = _ := by ring
            calc _ ≤ C * Real.exp (-s) *
                    ∑ k : Fin (4 ^ n), h n * Real.exp (-((k.val : ℝ) * h n)) := h1
              _ ≤ C * Real.exp (-s) * Real.exp 1 := by gcongr
              _ = C * Real.exp (1 - s) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          have hry : |1 - ∑ k : Fin (4 ^ n), b n (k.val + j.val)| ≤ 1 + C * Real.exp (1 - s) :=
            (abs_sub 1 _).trans (by rw [abs_one]; linarith)
          rw [hentry, ← mul_assoc, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (hh_pos n))]
          exact (mul_le_mul hrx hry (abs_nonneg _) (by positivity)).trans_eq (by ring)
        rw [show (h n)⁻¹ * M₂ n i j = (h n)⁻¹ * B n i j - (h n)⁻¹ * Bp n i j +
            (h n)⁻¹ * (Bp n * B n) i j + (h n)⁻¹ * (R n * (1 - B n)) i j by
          dsimp only [M₂]; simp only [Matrix.add_apply, Matrix.sub_apply]; ring]
        dsimp only [w₁, w₂, A₂]
        linarith [abs_add_le ((h n)⁻¹ * B n i j - (h n)⁻¹ * Bp n i j +
            (h n)⁻¹ * (Bp n * B n) i j) ((h n)⁻¹ * (R n * (1 - B n)) i j),
          abs_add_le ((h n)⁻¹ * B n i j - (h n)⁻¹ * Bp n i j) ((h n)⁻¹ * (Bp n * B n) i j),
          abs_sub ((h n)⁻¹ * B n i j) ((h n)⁻¹ * Bp n i j)]
      · rw [twStepKer_dyadic_eq_zero_of_not_mem _ hxy, abs_zero]
        exact mul_nonneg (hw₁_nn x) (hw₂_nn y)
    have hK_lim (x y : ℝ) :
        Tendsto (fun n ↦ twStepKer (dyadicCell n) ((h n)⁻¹ • M₂ n) x y) atTop
          (𝓝 (if 0 < x ∧ 0 < y then airyGOERankOneKernel (x + s) (y + s) else 0)) := by
      split_ifs with hpos
      · have hev_idx : ∀ᶠ n : ℕ in atTop,
            ∃ i j : Fin (4 ^ n), x ∈ dyadicCell n i ∧ y ∈ dyadicCell n j ∧
              i.val + j.val + 1 < 4 ^ n := by
          filter_upwards [h2_top.eventually (eventually_ge_atTop (x + y + 3))] with n hn
          obtain ⟨i, hi, _⟩ := dyadicCell_mem_iff hpos.1 (by linarith)
          obtain ⟨j, hj, _⟩ := dyadicCell_mem_iff hpos.2 (by linarith)
          have hsum_lt : i.val + j.val + 1 < 4 ^ n := by
            rw [dyadicCell_eq_Ioc'] at hi hj
            exact_mod_cast lt_of_mul_lt_mul_right (by
              rw [h4n_mul n]; push_cast; linarith [hi.1, hj.1, hh_le_one n] :
              ((i.val + j.val + 1 : ℕ) : ℝ) * h n < (4 ^ n : ℕ) * h n) (hh_pos n).le
          exact ⟨i, j, hi, hj, hsum_lt⟩
        have hterm1 : Tendsto (fun n ↦
            twStepKer (dyadicCell n) ((h n)⁻¹ • (B n - Bp n)) x y) atTop (𝓝 0) := by
          have hev_diff : ∀ᶠ n : ℕ in atTop,
              twStepKer (dyadicCell n) ((h n)⁻¹ • (B n - Bp n)) x y =
                Real.airyAi (p n x + p n y + s) - Real.airyAi (p n x + p n y + h n + s) := by
            filter_upwards [hev_idx] with n ⟨i, j, hi, hj, hsum_lt⟩
            have hpx := (dyadicIdx_eq_of_mem hi).2; have hpy := (dyadicIdx_eq_of_mem hj).2
            rw [stepKernel_dyadic_eq_of_mem hi hj, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
            simp only [B, Bp, Matrix.of_apply, b,
              ite_eq_left_iff.mpr fun hc ↦ (hc (by omega : i.val + j.val < 4 ^ n)).elim,
              ite_eq_left_iff.mpr fun hc ↦ (hc hsum_lt).elim]
            rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ (hh_pos n).ne', one_mul,
              ← mul_assoc, inv_mul_cancel₀ (hh_pos n).ne', one_mul]
            congr 2 <;> (push_cast; linarith)
          have hl1 := Real.continuous_airyAi.continuousAt.tendsto.comp
            (((hp_lim hpos.1).add (hp_lim hpos.2)).add (tendsto_const_nhds (x := s)))
          have hl2 := Real.continuous_airyAi.continuousAt.tendsto.comp
            ((((hp_lim hpos.1).add (hp_lim hpos.2)).add hh_lim).add (tendsto_const_nhds (x := s)))
          simpa using (hl1.sub hl2).congr' (hev_diff.mono fun _ hn ↦ hn.symm)
        have hterm2 : Tendsto (fun n ↦
            twStepKer (dyadicCell n) ((h n)⁻¹ • (Bp n * B n)) x y) atTop
            (𝓝 ((airyKernel ((x + s : ℝ) : ℂ) ((y + s : ℝ) : ℂ)).re)) := by
          rw [tw_re_aiKer_eq_int_Ioi₁]
          let fF : ℕ → ℕ → ℝ := fun n m ↦
            (if dyadicIdx n x + m + 1 < 4 ^ n then
              Real.airyAi (((dyadicIdx n x + m + 1 : ℕ) : ℝ) * h n + s) else 0) *
            (if m + dyadicIdx n y < 4 ^ n then
              Real.airyAi (((m + dyadicIdx n y : ℕ) : ℝ) * h n + s) else 0)
          have heq_int : ∀ᶠ n : ℕ in atTop,
              twStepKer (dyadicCell n) ((h n)⁻¹ • (Bp n * B n)) x y =
                ∫ t in Ioi (0 : ℝ), ∑ k : Fin (4 ^ n), (dyadicCell n k).indicator
                  (fun _ ↦ fF n k.val) t := by
            filter_upwards [hev_idx] with n ⟨i, j, hi, hj, _⟩
            rw [stepKernel_dyadic_eq_of_mem hi hj, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
            simp only [Bp, B, Matrix.of_apply, ← (dyadicIdx_eq_of_mem hi).1,
              ← (dyadicIdx_eq_of_mem hj).1]
            rw [show (h n)⁻¹ * ∑ k : Fin (4 ^ n),
                  b n (dyadicIdx n x + k.val + 1) * b n (k.val + dyadicIdx n y) =
                ∑ k : Fin (4 ^ n), h n * fF n k.val from by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
              dsimp only [b, fF]; split_ifs <;> [field_simp [(hh_pos n).ne']; simp; simp; simp],
              dyadic_sum_eq_integral_Ioi n (fF n)]
          have hF_lim := tendsto_integral_Ioi_dyadic_step (f := fF)
            (bound := fun t : ℝ ↦ C ^ 2 * Real.exp (2 - 2 * s) * Real.exp (-2 * t))
            (fun _ ↦ by positivity)
            ((integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul _)
            (fun n t _ k hk ↦ by
              dsimp only [fF]; split_ifs
              · rw [dyadicCell_eq_Ioc'] at hk
                have hkt : t - 1 ≤ (k.val : ℝ) * h n := by linarith [hk.2, hh_le_one n]
                have hx0 : 0 ≤ (dyadicIdx n x : ℝ) * h n := by positivity
                have hy0 : 0 ≤ (dyadicIdx n y : ℝ) * h n := by positivity
                rw [abs_mul]
                calc |Real.airyAi _| * |Real.airyAi _|
                    ≤ (C * Real.exp _) * (C * Real.exp _) :=
                      mul_le_mul (hAi _) (hAi _) (abs_nonneg _) (by positivity)
                  _ = C ^ 2 * Real.exp (-(((dyadicIdx n x + k.val + 1 : ℕ) : ℝ) * h n + s) +
                      -(((k.val + dyadicIdx n y : ℕ) : ℝ) * h n + s)) := by
                      rw [mul_mul_mul_comm, ← Real.exp_add, ← sq]
                  _ ≤ C ^ 2 * Real.exp ((2 - 2 * s) + (-2 * t)) :=
                      mul_le_mul_of_nonneg_left
                        (Real.exp_le_exp.mpr (by push_cast; linarith [hh_pos n])) (by positivity)
                  _ = _ := by rw [Real.exp_add]; ring
              · simp only [abs_zero, mul_zero]; positivity
              · simp only [abs_zero, zero_mul]; positivity
              · simp only [abs_zero, mul_zero]; positivity)
            (fun t ht0 ↦ by
              have hev_t : ∀ᶠ n : ℕ in atTop,
                  fF n (dyadicIdx n t) = Real.airyAi (p n x + p n t + h n + s) *
                    Real.airyAi (p n t + p n y + s) := by
                filter_upwards [hev_idx, h2_top.eventually (eventually_ge_atTop (x + y + t + 3))]
                  with n ⟨i, j, hi, hj, _⟩ hn
                obtain ⟨k, hk, _⟩ := dyadicCell_mem_iff ht0 (by linarith [hpos.1, hpos.2])
                have hix := (dyadicIdx_eq_of_mem hi).1; have hiy := (dyadicIdx_eq_of_mem hj).1
                have hpx := (dyadicIdx_eq_of_mem hi).2; have hpy := (dyadicIdx_eq_of_mem hj).2
                have hkt := (dyadicIdx_eq_of_mem hk).1; have hpt := (dyadicIdx_eq_of_mem hk).2
                rw [dyadicCell_eq_Ioc'] at hi hj hk
                have hlt1 : dyadicIdx n x + k.val + 1 < 4 ^ n := by
                  rw [hix]; exact_mod_cast lt_of_mul_lt_mul_right (by
                    rw [h4n_mul n]; push_cast; linarith [hi.1, hk.1, hh_le_one n] :
                    ((i.val + k.val + 1 : ℕ) : ℝ) * h n < (4 ^ n : ℕ) * h n) (hh_pos n).le
                have hlt2 : k.val + dyadicIdx n y < 4 ^ n := by
                  rw [hiy]; exact_mod_cast lt_of_mul_lt_mul_right (by
                    rw [h4n_mul n]; push_cast; linarith [hk.1, hj.1] :
                    ((k.val + j.val : ℕ) : ℝ) * h n < (4 ^ n : ℕ) * h n) (hh_pos n).le
                dsimp only [fF]; rw [hkt, ite_eq_left_iff.mpr fun hc ↦ (hc hlt1).elim,
                  ite_eq_left_iff.mpr fun hc ↦ (hc hlt2).elim]
                dsimp only [p, h]; rw [hix, hiy]
                congr 2 <;> (push_cast; linarith)
              have hl1 := Real.continuous_airyAi.continuousAt.tendsto.comp
                ((((hp_lim hpos.1).add (hp_lim ht0)).add hh_lim).add (tendsto_const_nhds (x := s)))
              have hl2 := Real.continuous_airyAi.continuousAt.tendsto.comp
                (((hp_lim ht0).add (hp_lim hpos.2)).add (tendsto_const_nhds (x := s)))
              have hl := hl1.mul hl2
              rw [show x + t + 0 + s = x + s + t by ring, show t + y + s = y + s + t by ring] at hl
              exact hl.congr' (hev_t.mono fun _ hn ↦ by
                dsimp only [Function.comp_apply]; rw [hn]))
          exact hF_lim.congr' (heq_int.mono fun _ hn ↦ hn.symm)
        have hterm3 : Tendsto (fun n ↦
            twStepKer (dyadicCell n) ((h n)⁻¹ • (R n * (1 - B n))) x y) atTop
            (𝓝 (Real.airyAi (x + s) * (1 - ∫ u in Ioi (y + s), Real.airyAi u))) := by
          let fG : ℕ → ℕ → ℝ := fun n m ↦
            if m + dyadicIdx n y < 4 ^ n then
              Real.airyAi (((m + dyadicIdx n y : ℕ) : ℝ) * h n + s) else 0
          have heq_prod : ∀ᶠ n : ℕ in atTop,
              twStepKer (dyadicCell n) ((h n)⁻¹ • (R n * (1 - B n))) x y =
                Real.airyAi (p n x + s) * (1 - ∫ t in Ioi (0 : ℝ),
                  ∑ k : Fin (4 ^ n), (dyadicCell n k).indicator (fun _ ↦ fG n k.val) t) := by
            filter_upwards [hev_idx] with n ⟨i, j, hi, hj, _⟩
            have hiy := (dyadicIdx_eq_of_mem hj).1; have hpx := (dyadicIdx_eq_of_mem hi).2
            rw [stepKernel_dyadic_eq_of_mem hi hj, Matrix.smul_apply, smul_eq_mul]
            have hentry :
                (R n * (1 - B n)) i j =
                    b n i.val * (1 - ∑ k : Fin (4 ^ n), b n (k.val + j.val)) := by
              rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply]
              simp only [R, B, Matrix.of_apply]; rw [← Finset.mul_sum]; ring
            rw [hentry, ← mul_assoc, show (h n)⁻¹ * b n i.val = Real.airyAi (p n x + s) from by
              simp only [b, ite_eq_left_iff.mpr fun hc ↦ (hc i.isLt).elim]
              rw [← mul_assoc, inv_mul_cancel₀ (hh_pos n).ne', one_mul]; congr 1; linarith]
            congr 2
            rw [show ∑ k : Fin (4 ^ n), b n (k.val + j.val) =
                ∑ k : Fin (4 ^ n), h n * fG n k.val from
              Finset.sum_congr rfl fun k _ ↦ by dsimp only [b, fG]; rw [hiy]; split_ifs <;> simp,
              dyadic_sum_eq_integral_Ioi n (fG n)]
          have hG_lim : Tendsto (fun n ↦ ∫ t in Ioi (0 : ℝ),
              ∑ k : Fin (4 ^ n), (dyadicCell n k).indicator (fun _ ↦ fG n k.val) t) atTop
              (𝓝 (∫ u in Ioi (y + s), Real.airyAi u)) := by
            have hshift : ∫ u in Ioi (y + s), Real.airyAi u =
                ∫ t in Ioi (0 : ℝ), Real.airyAi (t + (y + s)) := by
              have h1 := (measurePreserving_add_right volume (y + s)).setIntegral_preimage_emb
                (MeasurableEquiv.addRight (y + s)).measurableEmbedding Real.airyAi (Ioi (y + s))
              rw [show (fun t : ℝ ↦ t + (y + s)) ⁻¹' Ioi (y + s) = Ioi 0 from by
                ext t; simp] at h1
              exact h1.symm
            rw [hshift]
            refine tendsto_integral_Ioi_dyadic_step (f := fG)
              (bound := fun t : ℝ ↦ C * Real.exp (1 - s) * Real.exp (-t))
              (fun _ ↦ by positivity)
              (((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul
                (C * Real.exp (1 - s))).congr (.of_forall fun t ↦ by ring_nf))
              (fun n t _ k hk ↦ by
                dsimp only [fG]; split_ifs
                · rw [dyadicCell_eq_Ioc'] at hk
                  have hkt : t - 1 ≤ (k.val : ℝ) * h n := by linarith [hk.2, hh_le_one n]
                  have hy0 : 0 ≤ (dyadicIdx n y : ℝ) * h n := by positivity
                  calc |Real.airyAi _|
                      ≤ C * Real.exp (-(((k.val + dyadicIdx n y : ℕ) : ℝ) * h n + s)) := hAi _
                    _ ≤ C * Real.exp ((1 - s) + (-t)) := by gcongr; push_cast; linarith
                    _ = _ := by rw [Real.exp_add]; ring
                · rw [abs_zero]; positivity)
              (fun t ht0 ↦ by
                have hev_t : ∀ᶠ n : ℕ in atTop,
                    fG n (dyadicIdx n t) = Real.airyAi (p n t + p n y + s) := by
                  filter_upwards [hev_idx, h2_top.eventually (eventually_ge_atTop (y + t + 2))]
                    with n ⟨_, j, _, hj, _⟩ hn
                  obtain ⟨k, hk, _⟩ := dyadicCell_mem_iff ht0 (by linarith [hpos.2])
                  have hiy := (dyadicIdx_eq_of_mem hj).1; have hpy := (dyadicIdx_eq_of_mem hj).2
                  have hkt := (dyadicIdx_eq_of_mem hk).1; have hpt := (dyadicIdx_eq_of_mem hk).2
                  rw [dyadicCell_eq_Ioc'] at hj hk
                  have hlt : k.val + dyadicIdx n y < 4 ^ n := by
                    rw [hiy]; exact_mod_cast lt_of_mul_lt_mul_right (by
                      rw [h4n_mul n]; push_cast; linarith [hk.1, hj.1] :
                      ((k.val + j.val : ℕ) : ℝ) * h n < (4 ^ n : ℕ) * h n) (hh_pos n).le
                  dsimp only [fG]; rw [hkt, ite_eq_left_iff.mpr fun hc ↦ (hc hlt).elim]
                  dsimp only [p, h]; rw [hiy]; congr 1; push_cast; linarith
                have hl := Real.continuous_airyAi.continuousAt.tendsto.comp
                  (((hp_lim ht0).add (hp_lim hpos.2)).add (tendsto_const_nhds (x := s)))
                rw [add_assoc] at hl
                exact hl.congr' (hev_t.mono fun _ hn ↦ by
                  dsimp only [Function.comp_apply]; rw [hn]))
          have hAi_x := Real.continuous_airyAi.continuousAt.tendsto.comp
            ((hp_lim hpos.1).add (tendsto_const_nhds (x := s)))
          have hl := hAi_x.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hG_lim)
          exact hl.congr' (heq_prod.mono fun _ hn ↦ hn.symm)
        have htot := ((hterm1.add hterm2).add hterm3)
        rw [zero_add] at htot
        refine htot.congr' (hev_idx.mono fun n ⟨i, j, hi, hj, _⟩ ↦ ?_)
        simp only [stepKernel_dyadic_eq_of_mem hi hj, Matrix.smul_apply, smul_eq_mul, M₂,
          Matrix.add_apply, Matrix.sub_apply]
        ring
      · exact tendsto_const_nhds.congr fun n ↦
          (stepKernel_dyadic_eq_zero_of_nonpos
            (by by_contra h'; push Not at h'; exact hpos h')).symm
    have hlim := tendsto_measureFredholmDet_of_dominated
      (fun n ↦ measurable_twStepKer_dyadic _) hw₁_nn hw₂_nn hK_bd hw_int hK_lim
    have heq : measureFredholmDet μ
        (fun x y ↦ if 0 < x ∧ 0 < y then airyGOERankOneKernel (x + s) (y + s) else 0) =
        measureFredholmDet (volume.restrict (Ioi s)) airyGOERankOneKernel := by
      rw [measureFredholmDet_Ioi_shift airyGOERankOneKernel s]
      exact measureFredholmDet_congr_ae_Ioi fun x hx y hy ↦ by simp [hx, hy]
    exact heq ▸ hlim
  have hsq_lim :
      Tendsto (fun n ↦ measureFredholmDet μ (twStepKer (dyadicCell n) ((h n)⁻¹ • M₂ n)))
        atTop (𝓝 ((airyHankelCdf s) ^ 2)) := by
    refine (hstepB_lim.pow 2).congr fun n ↦ ?_
    rw [measureFredholmDet_twStepKer_dyadic, measureFredholmDet_twStepKer_dyadic, hdet_sq n]
  exact tendsto_nhds_unique hstepM2_lim hsq_lim

end ProbabilityTheory

end
