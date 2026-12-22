module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Fourier Frequency-Cutoff Affine Approximation Energy for Dorronsoro Packing

This module implements the (under standard Lean axioms) Fourier-analytic core of Dorronsoro's
Carleson packing
theorem for compactly supported Lipschitz functions $f : \mathbb{R}^n \to \mathbb{R}$:

1. An $L^2$ gradient bound
   $\int_{\mathbb{R}^n} \|\xi\|^2 |\widehat{f}(\xi)|^2 \, d\xi \le C(n) L_1^2$
   via finite-difference quotients, Plancherel's theorem, and Fatou's lemma.
2. A dyadic frequency decomposition comparing $f$ to the tangent plane at $x_0$ of its sharp
   ball low-pass truncation $f_t = \mathcal{F}^{-1}(\mathbf{1}_{B(0, t^{-1})} \widehat{f})$.
3. A local $L^2$ domination of the affine approximation error on any set $D$ of $\ell^\infty$
   diameter at most $3 t$ by the scale-$t$ local energy `MeasureTheory.fourierApproxEnergy`,
   together with a uniform Carleson-type sum bound over arbitrary finite sets of dyadic scales.
-/

@[expose] public section

open scoped BigOperators ENNReal FourierTransform NNReal RealInnerProductSpace Topology
open Filter MeasureTheory Set

namespace MeasureTheory

/-- The closed $\ell^\infty$-box $[-t, t]^n$ in `EuclideanSpace ℝ (Fin n)`. -/
def closedBox {n : ℕ} (t : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {y | ∀ i, |y i| ≤ t}

/-- Membership characterization for `closedBox`. -/
@[simp]
theorem mem_closedBox_iff {n : ℕ} {t : ℝ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ closedBox t ↔ ∀ i, |y i| ≤ t := Iff.rfl

/-- The closed $\ell^\infty$-box `closedBox t` is compact. -/
theorem isCompact_closedBox {n : ℕ} (t : ℝ) : IsCompact (closedBox (n := n) t) := by
  have hcl : IsClosed (closedBox (n := n) t) := by
    have : closedBox (n := n) t = ⋂ i : Fin n, {u : EuclideanSpace ℝ (Fin n) | |u i| ≤ t} := by
      ext u; simp [closedBox]
    rw [this]
    exact isClosed_iInter fun i ↦
      isClosed_le (PiLp.continuous_apply 2 _ i).abs continuous_const
  refine Metric.isCompact_of_isClosed_isBounded hcl ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt n * max 0 t, fun u hu ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
    EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin n, u i ^ 2
      ≤ ∑ _i : Fin n, (max 0 t) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((hu i).trans (le_max_right 0 t)) 2
    _ = (Real.sqrt n * max 0 t) ^ 2 := by simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- The Lebesgue volume of `closedBox t` equals $(2 t)^n$ for $t \ge 0$. -/
theorem volume_closedBox {n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    volume (closedBox (n := n) t) = ENNReal.ofReal ((2 * t) ^ n) := by
  have hpre : closedBox (n := n) t =
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ : Fin n ↦ Set.Icc (-t) t) := by
    ext u; simp [closedBox, abs_le, Pi.le_def, forall_and]
  rw [hpre,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage_equiv,
    volume_pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]

/-- Any point in `closedBox t` ($t \ge 0$) has Euclidean norm at most $\sqrt{n} \, t$. -/
theorem norm_le_of_mem_closedBox {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closedBox t) : ‖y‖ ≤ Real.sqrt n * t := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin n, y i ^ 2
      ≤ ∑ _i : Fin n, t ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hy i) 2
    _ = (Real.sqrt n * t) ^ 2 := by simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

private lemma continuous_fourierChar_coe : Continuous fun t : ℝ ↦ (Real.fourierChar t : ℂ) :=
  continuous_subtypeVal.comp Real.continuous_fourierChar

private lemma coeFn_fourierInv_toLp {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2) :
    ⇑(𝓕⁻ (hf₂.toLp f) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) =ᵐ[volume] 𝓕⁻ f := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hf.continuous_fourierInv.locallyIntegrable
    fun φ ↦ ?_
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply _ hf hf₂.coeFn_toLp φ

private lemma lintegral_enorm_sq_eq_eLpNorm_sq {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f : E → ℂ} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = eLpNorm f 2 μ ^ (2 : ℝ) := by
  have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num) hf
  rw [h, ← ENNReal.rpow_mul]
  norm_num

private lemma lintegral_enorm_sq_fourier_eq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2) :
    ∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  rw [lintegral_enorm_sq_eq_eLpNorm_sq hf.continuous_fourier.aestronglyMeasurable,
    lintegral_enorm_sq_eq_eLpNorm_sq hf₂.aestronglyMeasurable, hf.eLpNorm_fourier_two_eq hf₂]

private lemma lintegral_enorm_sq_fourierInv_eq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2) :
    ∫⁻ x, ‖𝓕⁻ f x‖ₑ ^ 2 = ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 := by
  have h1 : eLpNorm (𝓕⁻ f) 2 volume = eLpNorm f 2 volume := by
    rw [← eLpNorm_congr_ae (coeFn_fourierInv_toLp hf hf₂), ← eLpNorm_congr_ae hf₂.coeFn_toLp,
      ← ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _),
      ← Lp.norm_def, ← Lp.norm_def]
    exact (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).symm.norm_map (hf₂.toLp f)
  rw [lintegral_enorm_sq_eq_eLpNorm_sq hf.continuous_fourierInv.aestronglyMeasurable,
    lintegral_enorm_sq_eq_eLpNorm_sq hf₂.aestronglyMeasurable, h1]

private lemma norm_fourierChar_sub_one_sq (t : ℝ) :
    ‖(Real.fourierChar t : ℂ) - 1‖ ^ 2 = 4 * Real.sin (Real.pi * t) ^ 2 := by
  rw [Real.fourierChar_apply, ← Complex.normSq_eq_norm_sq, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im,
    Complex.one_im, mul_zero, sub_zero, mul_one, zero_add]
  have h2 : 2 * Real.pi * t = 2 * (Real.pi * t) := by ring
  rw [h2, Real.cos_two_mul, Real.sin_two_mul]
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * t)
  nlinarith

private lemma norm_fourierChar_sub_one_sub_linear (t : ℝ) :
    ‖(Real.fourierChar t : ℂ) - 1 - 2 * Real.pi * Complex.I * (t : ℂ)‖ ≤
      2 * Real.pi ^ 2 * t ^ 2 := by
  have hpt : ∀ s : ℝ, ‖Complex.I * (Complex.exp (s * Complex.I) - 1)‖ ≤ |s| := fun s ↦ by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hsq : ‖Complex.exp (s * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (s / 2) ^ 2 := by
      have hch := norm_fourierChar_sub_one_sq (s / (2 * Real.pi))
      rw [Real.fourierChar_apply] at hch
      have h1 : 2 * Real.pi * (s / (2 * Real.pi)) = s := mul_div_cancel₀ s (by positivity)
      have h2 : Real.pi * (s / (2 * Real.pi)) = s / 2 := by field_simp [Real.pi_ne_zero]
      rwa [h1, h2] at hch
    have hsin : |Real.sin (s / 2)| ≤ |s| / 2 :=
      Real.abs_sin_le_abs.trans_eq (by rw [abs_div]; norm_num)
    have hle : ‖Complex.exp (s * Complex.I) - 1‖ ^ 2 ≤ |s| ^ 2 := by
      rw [hsq, ← sq_abs (Real.sin (s / 2))]
      have hsq2 : |Real.sin (s / 2)| ^ 2 ≤ (|s| / 2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hsin 2
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hle
  have hexp_bound : ∀ θ : ℝ, ‖Complex.exp (θ * Complex.I) - 1 - θ * Complex.I‖ ≤ θ ^ 2 / 2 := by
    intro θ
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) θ,
        HasDerivAt (fun r : ℝ ↦ Complex.exp (r * Complex.I) - 1 - r * Complex.I)
          (Complex.I * (Complex.exp (s * Complex.I) - 1)) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * Complex.I) Complex.I s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I
      convert (h1.cexp.sub (hasDerivAt_const s (1 : ℂ))).sub h1 using 1; ring
    have hcont : Continuous (fun s : ℝ ↦ Complex.I * (Complex.exp (s * Complex.I) - 1)) := by
      fun_prop
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 θ)
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_self, sub_zero] at hint
    rw [← hint]
    rcases le_or_gt 0 θ with hθ | hθ
    · calc ‖∫ s in (0 : ℝ)..θ, Complex.I * (Complex.exp (s * Complex.I) - 1)‖
          ≤ ∫ s in (0 : ℝ)..θ, s :=
            intervalIntegral.norm_integral_le_of_norm_le hθ
              (ae_of_all _ fun s hs ↦ (hpt s).trans_eq (abs_of_nonneg hs.1.le))
              (continuous_id.intervalIntegrable 0 θ)
        _ = θ ^ 2 / 2 := by rw [integral_id]; ring
    · rw [intervalIntegral.integral_symm, norm_neg]
      calc ‖∫ s in θ..(0 : ℝ), Complex.I * (Complex.exp (s * Complex.I) - 1)‖
          ≤ ∫ s in θ..(0 : ℝ), (-s) :=
            intervalIntegral.norm_integral_le_of_norm_le hθ.le
              (ae_of_all _ fun s hs ↦ (hpt s).trans_eq (abs_of_nonpos hs.2))
              (continuous_neg.intervalIntegrable θ 0)
        _ = θ ^ 2 / 2 := by rw [intervalIntegral.integral_neg, integral_id]; ring
  have hspec := hexp_bound (2 * Real.pi * t)
  rw [Real.fourierChar_apply]
  have hcast : ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * Complex.I * (t : ℂ) := by push_cast; ring
  rw [hcast] at hspec ⊢
  calc ‖Complex.exp (2 * ↑Real.pi * Complex.I * ↑t) - 1 - 2 * ↑Real.pi * Complex.I * ↑t‖
      ≤ (2 * Real.pi * t) ^ 2 / 2 := hspec
    _ = 2 * Real.pi ^ 2 * t ^ 2 := by ring

private lemma lintegral_norm_sq_mul_fourier_le {n : ℕ} {L₁ : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_lip : LipschitzWith L₁ f)
    (hf_supp : ∀ x, x ∉ closedBox 6 → f x = 0) :
    ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2) * ‖𝓕 (fun x ↦ (f x : ℂ)) ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal ((n : ℝ) * (L₁ : ℝ) ^ 2 * 14 ^ n / (4 * Real.pi ^ 2)) := by
  let fC : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ (f x : ℂ)
  have hfC_cont : Continuous fC := Complex.continuous_ofReal.comp hf_lip.continuous
  have hfC_supp : HasCompactSupport fC :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBox 6) fun x hx ↦ by
      by_contra hnb; exact hx (by simp [fC, hf_supp x hnb])
  have hfC_int : Integrable fC := hfC_cont.integrable_of_hasCompactSupport hfC_supp
  have hHat_meas : Measurable (fun ξ ↦ ‖𝓕 fC ξ‖ₑ ^ 2) :=
    hfC_int.continuous_fourier.eNorm.measurable.pow_const 2
  have hcoord : ∀ j : Fin n,
      ∫⁻ ξ, ENNReal.ofReal (4 * Real.pi ^ 2 * ξ j ^ 2) * ‖𝓕 fC ξ‖ₑ ^ 2 ≤
        ENNReal.ofReal ((L₁ : ℝ) ^ 2 * 14 ^ n) := fun j ↦ by
    let s : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hs_pos : ∀ k, 0 < s k := fun k ↦ by positivity
    have hs_le : ∀ k, s k ≤ 1 := fun k ↦
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    let F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun k ξ ↦
      ENNReal.ofReal (4 * Real.sin (Real.pi * s k * ξ j) ^ 2 / s k ^ 2) * ‖𝓕 fC ξ‖ₑ ^ 2
    have hF_meas : ∀ k, Measurable (F k) := fun k ↦ by
      have hj : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ξ j) := PiLp.continuous_apply 2 _ j
      exact (ENNReal.continuous_ofReal.comp (by fun_prop)).measurable.mul hHat_meas
    have hF_le : ∀ k, ∫⁻ ξ, F k ξ ≤ ENNReal.ofReal ((L₁ : ℝ) ^ 2 * 14 ^ n) := fun k ↦ by
      let h : EuclideanSpace ℝ (Fin n) := s k • EuclideanSpace.single j (1 : ℝ)
      let g : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ (s k : ℂ)⁻¹ * (fC (x + h) - fC x)
      have hg_supp : ∀ x, x ∉ closedBox 7 → g x = 0 := fun x hx ↦ by
        simp only [closedBox, mem_ofPred_eq, not_forall, not_le] at hx; obtain ⟨i, hi⟩ := hx
        have hx6 : x ∉ closedBox 6 := fun h6 ↦ by linarith [h6 i]
        have hxh6 : x + h ∉ closedBox 6 := fun h6 ↦ by
          have hhi : |h i| ≤ 1 := by
            simp only [h, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
            split_ifs <;> simp [abs_of_pos (hs_pos k), hs_le k]
          have htri : |x i| ≤ |x i + h i| + |h i| := by
            simpa [add_sub_cancel_right] using abs_sub (x i + h i) (h i)
          have h6' : |x i + h i| ≤ 6 := h6 i
          linarith
        simp [g, fC, hf_supp x hx6, hf_supp (x + h) hxh6]
      have hg_cont : Continuous g :=
        continuous_const.mul ((hfC_cont.comp (continuous_id.add continuous_const)).sub hfC_cont)
      have hg_cs : HasCompactSupport g :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBox 7) fun x hx ↦ by
          by_contra hnb; exact hx (hg_supp x hnb)
      have hFg : ∀ ξ, 𝓕 g ξ =
          ((s k : ℂ)⁻¹ * ((Real.fourierChar (s k * ξ j) : ℂ) - 1)) * 𝓕 fC ξ := fun ξ ↦ by
        have h1 : 𝓕 (fun x ↦ fC (x + h)) ξ = (Real.fourierChar ⟪h, ξ⟫ : ℂ) * 𝓕 fC ξ := by
          rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
          have hsh := MeasureTheory.integral_add_right_eq_self (μ := volume)
            (fun x ↦ (Real.fourierChar (-⟪x - h, ξ⟫)) • fC x) h
          simp only [add_sub_cancel_right] at hsh
          rw [hsh]
          congr 1; ext x
          rw [Circle.smul_def, Circle.smul_def, inner_sub_left, neg_sub, sub_eq_add_neg,
            Real.fourierChar.map_add_eq_mul, Circle.coe_mul, smul_eq_mul, smul_eq_mul, mul_assoc]
        have h2 : ⟪h, ξ⟫ = s k * ξ j := by
          simp [h, inner_smul_left, EuclideanSpace.inner_single_left]
        have hint_sh : Integrable (fun x ↦ (Real.fourierChar (-⟪x, ξ⟫)) • fC (x + h)) := by
          refine Integrable.mono' (hfC_int.comp_add_right h).norm ?_ (ae_of_all _ fun x ↦ ?_)
          · exact ((continuous_fourierChar_coe.comp
              (continuous_id.inner continuous_const).neg).mul
              (hfC_cont.comp (continuous_id.add continuous_const))).aestronglyMeasurable
          · simp [Circle.smul_def]
        have hint_0 : Integrable (fun x ↦ (Real.fourierChar (-⟪x, ξ⟫)) • fC x) := by
          refine Integrable.mono' hfC_int.norm ?_ (ae_of_all _ fun x ↦ ?_)
          · exact ((continuous_fourierChar_coe.comp
              (continuous_id.inner continuous_const).neg).mul hfC_cont).aestronglyMeasurable
          · simp [Circle.smul_def]
        have h3 : 𝓕 (fun x ↦ fC (x + h) - fC x) ξ =
            ((Real.fourierChar (s k * ξ j) : ℂ) - 1) * 𝓕 fC ξ := by
          have heq : 𝓕 (fun x ↦ fC (x + h) - fC x) ξ =
              𝓕 (fun x ↦ fC (x + h)) ξ - 𝓕 fC ξ := by
            simp only [Real.fourier_eq, smul_sub]
            exact integral_sub hint_sh hint_0
          rw [heq, h1, h2]; ring
        have hsmul : 𝓕 g ξ = (s k : ℂ)⁻¹ * 𝓕 (fun x ↦ fC (x + h) - fC x) ξ := by
          simp only [Real.fourier_eq, g, ← integral_const_mul]
          congr 1; ext x; simp [Circle.smul_def]; ring
        rw [hsmul, h3, mul_assoc]
      have hFg_norm : ∀ ξ, ‖𝓕 g ξ‖ₑ ^ 2 = F k ξ := fun ξ ↦ by
        rw [hFg ξ, eNorm_mul, mul_pow]; congr 1
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_mul, norm_inv,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hs_pos k), mul_pow, inv_pow,
          norm_fourierChar_sub_one_sq, ← div_eq_inv_mul, ← mul_assoc]
      have hpl := lintegral_enorm_sq_fourier_eq
        (hg_cont.integrable_of_hasCompactSupport hg_cs)
        (hg_cont.memLp_of_hasCompactSupport hg_cs)
      simp_rw [hFg_norm] at hpl; rw [hpl]
      have hh_norm : ‖h‖ = s k := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos k),
          EuclideanSpace.orthonormal_single.1 j, mul_one]
      have hg_bdd : ∀ x, ‖g x‖ₑ ^ 2 ≤
          (closedBox 7).indicator (fun _ ↦ ENNReal.ofReal ((L₁ : ℝ) ^ 2)) x := fun x ↦ by
        by_cases hx : x ∈ closedBox 7
        · rw [Set.indicator_of_mem hx, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hs_pos k),
            ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, inv_mul_le_iff₀ (hs_pos k)]
          have hd := hf_lip.dist_le_mul (x + h) x
          rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, hh_norm] at hd; linarith
        · rw [Set.indicator_of_notMem hx, hg_supp x hx, eNorm_zero, zero_pow two_ne_zero]
      calc ∫⁻ x, ‖g x‖ₑ ^ 2
          ≤ ∫⁻ x, (closedBox 7).indicator (fun _ ↦ ENNReal.ofReal ((L₁ : ℝ) ^ 2)) x :=
            lintegral_mono hg_bdd
        _ = ENNReal.ofReal ((L₁ : ℝ) ^ 2) * volume (closedBox (n := n) 7) := by
            rw [lintegral_indicator (isCompact_closedBox 7).measurableSet, setLIntegral_const]
        _ = ENNReal.ofReal ((L₁ : ℝ) ^ 2 * 14 ^ n) := by
            rw [volume_closedBox (by norm_num), ← ENNReal.ofReal_mul (sq_nonneg _)]; norm_num
    have hlim : ∀ ξ,
        ENNReal.ofReal (4 * Real.pi ^ 2 * ξ j ^ 2) * ‖𝓕 fC ξ‖ₑ ^ 2 ≤ liminf (fun k ↦ F k ξ) atTop :=
      fun ξ ↦ by
        have hderiv : HasDerivAt (fun r : ℝ ↦ Real.sin (Real.pi * ξ j * r)) (Real.pi * ξ j) 0 := by
          have hd := (Real.hasDerivAt_sin (Real.pi * ξ j * 0)).comp (0 : ℝ)
            ((hasDerivAt_id (0 : ℝ)).const_mul (Real.pi * ξ j))
          convert hd using 1
          · ext r; rfl
          · simp
        have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s
            tendsto_one_div_add_atTop_nhds_zero_nat
            (Eventually.of_forall fun k ↦ (hs_pos k).ne'))
        have hsin_div : Tendsto (fun k ↦ Real.sin (Real.pi * s k * ξ j) / s k) atTop
            (𝓝 (Real.pi * ξ j)) := hslope.congr fun k ↦ by
          simp only [Function.comp_apply, zero_add, mul_zero, Real.sin_zero, sub_zero, smul_eq_mul,
            div_eq_inv_mul, mul_right_comm Real.pi (ξ j) (s k)]
        have hratio : Tendsto (fun k ↦ 4 * Real.sin (Real.pi * s k * ξ j) ^ 2 / s k ^ 2) atTop
            (𝓝 (4 * Real.pi ^ 2 * ξ j ^ 2)) := by
          have hsq : Tendsto (fun k ↦ 4 * (Real.sin (Real.pi * s k * ξ j) / s k) ^ 2) atTop
              (𝓝 (4 * (Real.pi * ξ j) ^ 2)) := (hsin_div.pow 2).const_mul 4
          have h1 : (fun k ↦ 4 * (Real.sin (Real.pi * s k * ξ j) / s k) ^ 2) =
              fun k ↦ 4 * Real.sin (Real.pi * s k * ξ j) ^ 2 / s k ^ 2 := by ext k; ring
          have h2 : 4 * (Real.pi * ξ j) ^ 2 = 4 * Real.pi ^ 2 * ξ j ^ 2 := by ring
          rwa [h1, h2] at hsq
        exact (ENNReal.Tendsto.mul_const
          (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hratio)
          (Or.inr (ENNReal.pow_lt_top (eNorm_lt_top (x := 𝓕 fC ξ))).ne)).liminf_eq.ge
    calc ∫⁻ ξ, ENNReal.ofReal (4 * Real.pi ^ 2 * ξ j ^ 2) * ‖𝓕 fC ξ‖ₑ ^ 2
        ≤ ∫⁻ ξ, liminf (fun k ↦ F k ξ) atTop := lintegral_mono hlim
      _ ≤ liminf (fun k ↦ ∫⁻ ξ, F k ξ) atTop := MeasureTheory.lintegral_liminf_le hF_meas
      _ ≤ ENNReal.ofReal ((L₁ : ℝ) ^ 2 * 14 ^ n) :=
          liminf_le_of_frequently_le' (Frequently.of_forall hF_le)
  have hsum : ∫⁻ ξ, ENNReal.ofReal (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ‖𝓕 fC ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal ((n : ℝ) * (L₁ : ℝ) ^ 2 * 14 ^ n) := by
    have heq : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ‖𝓕 fC ξ‖ₑ ^ 2) =
        fun ξ ↦ ∑ j : Fin n, ENNReal.ofReal (4 * Real.pi ^ 2 * ξ j ^ 2) * ‖𝓕 fC ξ‖ₑ ^ 2 := by
      ext ξ
      rw [← Finset.sum_mul, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum,
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    rw [heq, lintegral_finsetSum Finset.univ
      (f := fun j ξ ↦ ENNReal.ofReal (4 * Real.pi ^ 2 * ξ j ^ 2) * ‖𝓕 fC ξ‖ₑ ^ 2) fun j _ ↦
        (ENNReal.continuous_ofReal.comp (continuous_const.mul
          ((PiLp.continuous_apply 2 _ j).pow 2))).measurable.mul hHat_meas]
    calc ∑ j : Fin n, ∫⁻ ξ, ENNReal.ofReal (4 * Real.pi ^ 2 * ξ j ^ 2) * ‖𝓕 fC ξ‖ₑ ^ 2
        ≤ ∑ _j : Fin n, ENNReal.ofReal ((L₁ : ℝ) ^ 2 * 14 ^ n) :=
          Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = ENNReal.ofReal ((n : ℝ) * (L₁ : ℝ) ^ 2 * 14 ^ n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n), mul_assoc]
  have hpi : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
  have hfac : ∫⁻ ξ, ENNReal.ofReal (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ‖𝓕 fC ξ‖ₑ ^ 2 =
      ENNReal.ofReal (4 * Real.pi ^ 2) * ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2) * ‖𝓕 fC ξ‖ₑ ^ 2 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; ext ξ; rw [ENNReal.ofReal_mul hpi.le, mul_assoc]
  rw [hfac] at hsum
  rw [ENNReal.ofReal_div_of_pos hpi,
    ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hpi).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hsum

private lemma geom_quarter_sum_le (S : Finset ℕ) :
    ∑ m ∈ S, ((1 / 4 : ℝ) ^ m) ≤ 4 / 3 := by
  let N := S.sup id + 1
  have hsub : S ⊆ Finset.range N := fun m hm ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
  calc ∑ m ∈ S, (1 / 4 : ℝ) ^ m
      ≤ ∑ m ∈ Finset.range N, (1 / 4 : ℝ) ^ m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ((1 / 4 : ℝ) ^ N - 1) / (1 / 4 - 1) := geom_sum_eq (by norm_num) N
    _ = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ N) := by ring
    _ ≤ 4 / 3 := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) N]

private lemma sum_dyadic_freq_le {n : ℕ} (K : Finset ℤ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ∑ k ∈ K,
      ((((2 : ℝ) ^ k) ^ 2)⁻¹ * (if ((2 : ℝ) ^ k)⁻¹ < ‖ξ‖ then (1 : ℝ) else 0) +
       ((2 : ℝ) ^ k) ^ 2 * ‖ξ‖ ^ 4 * (if ‖ξ‖ ≤ ((2 : ℝ) ^ k)⁻¹ then (1 : ℝ) else 0)) ≤
      (8 / 3 : ℝ) * ‖ξ‖ ^ 2 := by
  by_cases hξ : ξ = 0
  · subst hξ
    have h0 : ∀ k : ℤ, ¬((2 : ℝ) ^ k)⁻¹ < 0 := fun k ↦
      not_lt.mpr (inv_nonneg.mpr (zpow_nonneg (zero_le_two (α := ℝ)) k))
    simp [h0]
  · have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    let k₀ : ℤ := ⌊Real.log ‖ξ‖⁻¹ / Real.log 2⌋
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hk₀_le : (2 : ℝ) ^ k₀ ≤ ‖ξ‖⁻¹ := by
      have h1 : (k₀ : ℝ) * Real.log 2 ≤ Real.log ‖ξ‖⁻¹ :=
        (le_div_iff₀ hlog2).mp (Int.floor_le _)
      rw [← Real.exp_le_exp, Real.exp_log (inv_pos.mpr hpos)] at h1
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos two_pos, mul_comm]; exact h1
    have hlt_k₀ : ‖ξ‖⁻¹ < (2 : ℝ) ^ (k₀ + 1) := by
      have h1 : Real.log ‖ξ‖⁻¹ < ((k₀ : ℝ) + 1) * Real.log 2 :=
        (div_lt_iff₀ hlog2).mp (Int.lt_floor_add_one _)
      rw [← Real.exp_lt_exp, Real.exp_log (inv_pos.mpr hpos)] at h1
      have hcast : ((k₀ + 1 : ℤ) : ℝ) = (k₀ : ℝ) + 1 := by push_cast; rfl
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos two_pos, hcast, mul_comm]; exact h1
    have hiff_le : ∀ k : ℤ, ‖ξ‖ ≤ ((2 : ℝ) ^ k)⁻¹ ↔ k ≤ k₀ := fun k ↦ by
      rw [le_inv_comm₀ hpos (zpow_pos two_pos k)]
      refine ⟨fun h ↦ ?_, fun h ↦ (zpow_le_zpow_right₀ (one_le_two (α := ℝ)) h).trans hk₀_le⟩
      by_contra hnot
      linarith [hlt_k₀, zpow_le_zpow_right₀ (one_le_two (α := ℝ)) (by omega : k₀ + 1 ≤ k)]
    have hiff_lt : ∀ k : ℤ, ((2 : ℝ) ^ k)⁻¹ < ‖ξ‖ ↔ k₀ < k := fun k ↦ by
      rw [← not_le, hiff_le k, not_le]
    rw [Finset.sum_add_distrib]
    have hsum1 : ∑ k ∈ K, (((2 : ℝ) ^ k) ^ 2)⁻¹ *
        (if ((2 : ℝ) ^ k)⁻¹ < ‖ξ‖ then (1 : ℝ) else 0) ≤ (4 / 3 : ℝ) * ‖ξ‖ ^ 2 := by
      let K₁ := K.filter (fun k ↦ k₀ < k)
      have heq1 : ∑ k ∈ K, (((2 : ℝ) ^ k) ^ 2)⁻¹ *
            (if ((2 : ℝ) ^ k)⁻¹ < ‖ξ‖ then (1 : ℝ) else 0) =
          ∑ k ∈ K₁, (((2 : ℝ) ^ k) ^ 2)⁻¹ := by
        simp_rw [hiff_lt, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]; rfl
      rw [heq1]
      let φ : ℤ → ℕ := fun k ↦ (k - (k₀ + 1)).toNat
      have hinj : Set.InjOn φ K₁ := fun a ha b hb hab ↦ by
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        simp only [φ] at hab; omega
      have hrew : ∀ k ∈ K₁, (((2 : ℝ) ^ k) ^ 2)⁻¹ =
          (((2 : ℝ) ^ (k₀ + 1)) ^ 2)⁻¹ * (1 / 4 : ℝ) ^ φ k := fun k hk ↦ by
        have hk' := (Finset.mem_filter.mp hk).2
        have hkeq : k = (k₀ + 1) + (φ k : ℤ) := by simp only [φ]; omega
        conv_lhs => rw [hkeq]
        rw [zpow_add₀ two_ne_zero, mul_pow, mul_inv, zpow_natCast, ← pow_mul,
          mul_comm (φ k) 2, pow_mul, one_div, inv_pow]
        norm_num
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, ← Finset.sum_image hinj]
      have hbase : (((2 : ℝ) ^ (k₀ + 1)) ^ 2)⁻¹ ≤ ‖ξ‖ ^ 2 := by
        rw [inv_le_comm₀ (pow_pos (zpow_pos two_pos _) 2) (sq_pos_of_pos hpos), ← inv_pow]
        exact pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hlt_k₀.le 2
      calc (((2 : ℝ) ^ (k₀ + 1)) ^ 2)⁻¹ * ∑ m ∈ K₁.image φ, (1 / 4 : ℝ) ^ m
          ≤ ‖ξ‖ ^ 2 * (4 / 3 : ℝ) :=
            mul_le_mul hbase (geom_quarter_sum_le _)
              (Finset.sum_nonneg fun _ _ ↦ by positivity) (sq_nonneg _)
        _ = (4 / 3 : ℝ) * ‖ξ‖ ^ 2 := mul_comm _ _
    have hsum2 : ∑ k ∈ K, ((2 : ℝ) ^ k) ^ 2 * ‖ξ‖ ^ 4 *
        (if ‖ξ‖ ≤ ((2 : ℝ) ^ k)⁻¹ then (1 : ℝ) else 0) ≤ (4 / 3 : ℝ) * ‖ξ‖ ^ 2 := by
      let K₂ := K.filter (fun k ↦ k ≤ k₀)
      have heq2 : ∑ k ∈ K, ((2 : ℝ) ^ k) ^ 2 * ‖ξ‖ ^ 4 *
            (if ‖ξ‖ ≤ ((2 : ℝ) ^ k)⁻¹ then (1 : ℝ) else 0) =
          ∑ k ∈ K₂, ((2 : ℝ) ^ k) ^ 2 * ‖ξ‖ ^ 4 := by
        simp_rw [hiff_le, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]; rfl
      rw [heq2, ← Finset.sum_mul]
      let φ : ℤ → ℕ := fun k ↦ (k₀ - k).toNat
      have hinj : Set.InjOn φ K₂ := fun a ha b hb hab ↦ by
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        simp only [φ] at hab; omega
      have hrew : ∀ k ∈ K₂, ((2 : ℝ) ^ k) ^ 2 =
          ((2 : ℝ) ^ k₀) ^ 2 * (1 / 4 : ℝ) ^ φ k := fun k hk ↦ by
        have hk' := (Finset.mem_filter.mp hk).2
        have hkeq : k = k₀ - (φ k : ℤ) := by simp only [φ]; omega
        conv_lhs => rw [hkeq]
        rw [zpow_sub₀ two_ne_zero, div_pow, zpow_natCast, ← pow_mul, mul_comm (φ k) 2,
          pow_mul, div_eq_mul_inv, ← inv_pow]
        norm_num
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, ← Finset.sum_image hinj]
      have hbase : ((2 : ℝ) ^ k₀) ^ 2 * ‖ξ‖ ^ 4 ≤ ‖ξ‖ ^ 2 := by
        have hsq : ((2 : ℝ) ^ k₀) ^ 2 ≤ (‖ξ‖⁻¹) ^ 2 :=
          pow_le_pow_left₀ (zpow_nonneg zero_le_two _) hk₀_le 2
        calc ((2 : ℝ) ^ k₀) ^ 2 * ‖ξ‖ ^ 4 ≤ (‖ξ‖⁻¹) ^ 2 * ‖ξ‖ ^ 4 :=
              mul_le_mul_of_nonneg_right hsq (by positivity)
          _ = ‖ξ‖ ^ 2 := by field_simp [hpos.ne']
      calc ((2 : ℝ) ^ k₀) ^ 2 * (∑ m ∈ K₂.image φ, (1 / 4 : ℝ) ^ m) * ‖ξ‖ ^ 4
          = (((2 : ℝ) ^ k₀) ^ 2 * ‖ξ‖ ^ 4) * ∑ m ∈ K₂.image φ, (1 / 4 : ℝ) ^ m := by ring
        _ ≤ ‖ξ‖ ^ 2 * (4 / 3 : ℝ) :=
            mul_le_mul hbase (geom_quarter_sum_le _)
              (Finset.sum_nonneg fun _ _ ↦ by positivity) (sq_nonneg _)
        _ = (4 / 3 : ℝ) * ‖ξ‖ ^ 2 := mul_comm _ _
    linarith

/-- Sharp frequency-ball low-pass truncation of $f$ at spatial scale $t$. -/
noncomputable def fourierLowPass {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  𝓕⁻ ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) t⁻¹).indicator
    (𝓕 (fun u ↦ (f u : ℂ)))) x

/-- Formal $i$-th partial derivative of `fourierLowPass f t` at $x_0$. -/
noncomputable def fourierLowGrad {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℂ :=
  ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) t⁻¹,
    (2 * Real.pi * Complex.I * (ξ i : ℂ)) * (Real.fourierChar ⟪x₀, ξ⟫ : ℂ) *
      𝓕 (fun u ↦ (f u : ℂ)) ξ

/-- First-order Taylor remainder of `fourierLowPass f t` at $x_0$ with increment $h$. -/
noncomputable def fourierLowRem {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x₀ h : EuclideanSpace ℝ (Fin n)) : ℂ :=
  fourierLowPass f t (x₀ + h) -
    (fourierLowPass f t x₀ + ∑ i : Fin n, fourierLowGrad f t x₀ i * ((h i : ℝ) : ℂ))

/-- Scale-$t$ local $L^2$ affine approximation energy density for a scalar function $f$. -/
noncomputable def fourierApproxEnergy {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ‖(f w : ℂ) - fourierLowPass f t w‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2) +
    (volume (closedBox (n := n) (3 * t)))⁻¹ *
      ∫⁻ h in closedBox (3 * t), ‖fourierLowRem f t w h‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2)

private lemma integrable_ofReal_of_supp {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : Continuous f) (hf_supp : ∀ x, x ∉ closedBox 6 → f x = 0) :
    Integrable (fun u ↦ (f u : ℂ)) :=
  (Complex.continuous_ofReal.comp hf_cont).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBox 6) fun x hx ↦ by
      by_contra hnb; exact hx (by simp [hf_supp x hnb]))

private lemma integrable_indicator_fourier_of_supp {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : Continuous f) (hf_supp : ∀ x, x ∉ closedBox 6 → f x = 0) (t : ℝ) :
    Integrable ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) t⁻¹).indicator
      (𝓕 (fun u ↦ (f u : ℂ)))) :=
  (integrable_indicator_iff measurableSet_closedBall).mpr
    (((integrable_ofReal_of_supp hf_cont hf_supp).continuous_fourier).continuousOn
      |>.integrableOn_compact (isCompact_closedBall _ _))

/-- The low-pass truncation `fourierLowPass f t` is continuous when $f$ is continuous and
vanishes outside `closedBox 6`. -/
theorem continuous_fourierLowPass {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : Continuous f) (hf_supp : ∀ x, x ∉ closedBox 6 → f x = 0) (t : ℝ) :
    Continuous (fourierLowPass f t) :=
  (integrable_indicator_fourier_of_supp hf_cont hf_supp t).continuous_fourierInv

/-- Each formal partial derivative `fourierLowGrad f t · i` is continuous when $f$ is continuous
and vanishes outside `closedBox 6`. -/
theorem continuous_fourierLowGrad {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : Continuous f) (hf_supp : ∀ x, x ∉ closedBox 6 → f x = 0) (t : ℝ) (i : Fin n) :
    Continuous (fun w ↦ fourierLowGrad f t w i) := by
  have hHat_cont : Continuous (𝓕 (fun u ↦ (f u : ℂ))) :=
    (integrable_ofReal_of_supp hf_cont hf_supp).continuous_fourier
  let ψ : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun ξ ↦ (2 * Real.pi * Complex.I * (ξ i : ℂ)) * 𝓕 (fun u ↦ (f u : ℂ)) ξ
  have hψ_cont : Continuous ψ :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (PiLp.continuous_apply 2 _ i))).mul hHat_cont
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) t⁻¹).image
    (continuous_norm.comp hψ_cont)).isBounded.subset_closedBall 0
  refine continuous_of_dominated (bound := fun _ ↦ max 0 M) ?_ ?_
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne) ?_
  · intro w
    exact (((continuous_const.mul (Complex.continuous_ofReal.comp
      (PiLp.continuous_apply 2 _ i))).mul
      (continuous_fourierChar_coe.comp (continuous_const.inner continuous_id))).mul
      hHat_cont).aestronglyMeasurable
  · intro w
    refine (ae_restrict_iff' measurableSet_closedBall).mpr (ae_of_all _ fun ξ hξ ↦ ?_)
    have h1 : ‖(2 * Real.pi * Complex.I * (ξ i : ℂ)) * (Real.fourierChar ⟪w, ξ⟫ : ℂ) *
        𝓕 (fun u ↦ (f u : ℂ)) ξ‖ = ‖ψ ξ‖ := by simp only [ψ, norm_mul, Circle.norm_coe, mul_one]
    rw [h1]
    have hmem := Metric.mem_closedBall.mp (hM ⟨ξ, hξ, rfl⟩)
    simp only [dist_zero_right, Function.comp_apply, Real.norm_eq_abs, abs_norm] at hmem
    exact hmem.trans (le_max_right _ _)
  · refine ae_of_all _ fun ξ ↦ ?_
    exact (continuous_const.mul (continuous_fourierChar_coe.comp
      (continuous_id.inner continuous_const))).mul continuous_const

private lemma continuous_fourierLowRem {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : Continuous f) (hf_supp : ∀ x, x ∉ closedBox 6 → f x = 0) (t : ℝ) :
    Continuous (Function.uncurry (fourierLowRem f t)) := by
  have hlow_c := continuous_fourierLowPass hf_cont hf_supp t
  refine (hlow_c.comp (continuous_fst.add continuous_snd)).sub ((hlow_c.comp continuous_fst).add
    (continuous_finsetSum _ fun i _ ↦
      ((continuous_fourierLowGrad hf_cont hf_supp t i).comp continuous_fst).mul
        (Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ i).comp continuous_snd))))

private lemma fourierLowRem_eq_fourierInv {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : Continuous f) (hf_supp : ∀ x, x ∉ closedBox 6 → f x = 0) {t : ℝ}
    (x₀ h : EuclideanSpace ℝ (Fin n)) :
    fourierLowRem f t x₀ h =
      𝓕⁻ ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) t⁻¹).indicator
        (fun ξ ↦ ((Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1 - 2 * Real.pi * Complex.I * (⟪h, ξ⟫ : ℂ)) *
          𝓕 (fun u ↦ (f u : ℂ)) ξ)) x₀ := by
  let fC : EuclideanSpace ℝ (Fin n) → ℂ := fun u ↦ (f u : ℂ)
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) t⁻¹
  have hHat_cont : Continuous (𝓕 fC) :=
    (integrable_ofReal_of_supp hf_cont hf_supp).continuous_fourier
  have hfLow_eq : ∀ y, fourierLowPass f t y =
      ∫ ξ in B, (Real.fourierChar ⟪y, ξ⟫ : ℂ) * 𝓕 fC ξ := fun y ↦ by
    rw [fourierLowPass, Real.fourierInv_eq, ← integral_indicator measurableSet_closedBall]
    congr 1; ext ξ
    by_cases hξ : ξ ∈ B
    · simp [hξ, Circle.smul_def, real_inner_comm, fC, B]
    · simp [hξ, B]
  have hint_B : ∀ (ψ : EuclideanSpace ℝ (Fin n) → ℂ), Continuous ψ → IntegrableOn ψ B :=
    fun ψ hψ ↦ hψ.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hint1 : IntegrableOn (fun ξ ↦ (Real.fourierChar ⟪x₀ + h, ξ⟫ : ℂ) * 𝓕 fC ξ) B :=
    hint_B _ ((continuous_fourierChar_coe.comp (continuous_const.inner continuous_id)).mul
      hHat_cont)
  have hint2 : IntegrableOn (fun ξ ↦ (Real.fourierChar ⟪x₀, ξ⟫ : ℂ) * 𝓕 fC ξ) B :=
    hint_B _ ((continuous_fourierChar_coe.comp (continuous_const.inner continuous_id)).mul
      hHat_cont)
  have hint3 : ∀ i : Fin n, IntegrableOn (fun ξ ↦
      (2 * Real.pi * Complex.I * (ξ i : ℂ)) * (Real.fourierChar ⟪x₀, ξ⟫ : ℂ) * 𝓕 fC ξ *
        ((h i : ℝ) : ℂ)) B := fun i ↦
    hint_B _ ((((continuous_const.mul (Complex.continuous_ofReal.comp
      (PiLp.continuous_apply 2 _ i))).mul
      (continuous_fourierChar_coe.comp (continuous_const.inner continuous_id))).mul hHat_cont).mul
      continuous_const)
  rw [fourierLowRem, hfLow_eq (x₀ + h), hfLow_eq x₀]
  have hsum : ∑ i : Fin n, fourierLowGrad f t x₀ i * ((h i : ℝ) : ℂ) =
      ∫ ξ in B, ∑ i : Fin n,
        (2 * Real.pi * Complex.I * (ξ i : ℂ)) * (Real.fourierChar ⟪x₀, ξ⟫ : ℂ) * 𝓕 fC ξ *
          ((h i : ℝ) : ℂ) := by
    rw [integral_finsetSum _ fun i _ ↦ hint3 i]
    exact Finset.sum_congr rfl fun i _ ↦ (integral_mul_const _ _).symm
  have hint_sum : IntegrableOn (fun ξ ↦ ∑ i : Fin n,
      (2 * Real.pi * Complex.I * (ξ i : ℂ)) * (Real.fourierChar ⟪x₀, ξ⟫ : ℂ) * 𝓕 fC ξ *
        ((h i : ℝ) : ℂ)) B := integrable_finsetSum _ fun i _ ↦ hint3 i
  have hint_23 : IntegrableOn (fun ξ ↦ (Real.fourierChar ⟪x₀, ξ⟫ : ℂ) * 𝓕 fC ξ +
      ∑ i : Fin n, (2 * Real.pi * Complex.I * (ξ i : ℂ)) * (Real.fourierChar ⟪x₀, ξ⟫ : ℂ) *
        𝓕 fC ξ * ((h i : ℝ) : ℂ)) B := hint2.add hint_sum
  rw [hsum, ← integral_add hint2 hint_sum, ← integral_sub hint1 hint_23, Real.fourierInv_eq]
  have hrhs : ∫ ξ, (Real.fourierChar ⟪ξ, x₀⟫) • B.indicator
        (fun ξ ↦ ((Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1 - 2 * Real.pi * Complex.I * (⟪h, ξ⟫ : ℂ)) *
          𝓕 fC ξ) ξ =
      ∫ ξ in B, (Real.fourierChar ⟪x₀, ξ⟫ : ℂ) *
        (((Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1 - 2 * Real.pi * Complex.I * (⟪h, ξ⟫ : ℂ)) *
          𝓕 fC ξ) := by
    rw [← integral_indicator measurableSet_closedBall]
    congr 1; ext ξ
    by_cases hξ : ξ ∈ B
    · simp [hξ, Circle.smul_def, real_inner_comm, B]
    · simp [hξ, B]
  rw [hrhs]
  refine setIntegral_congr_fun measurableSet_closedBall fun ξ _ ↦ ?_
  have hchar : (Real.fourierChar ⟪x₀ + h, ξ⟫ : ℂ) =
      (Real.fourierChar ⟪x₀, ξ⟫ : ℂ) * (Real.fourierChar ⟪h, ξ⟫ : ℂ) := by
    rw [inner_add_left, ← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul]
  have hinner : (⟪h, ξ⟫ : ℂ) = ∑ i : Fin n, (ξ i : ℂ) * ((h i : ℝ) : ℂ) := by
    rw [PiLp.inner_apply]; push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  rw [hchar, hinner]
  have hfac : ∑ i : Fin n,
      (2 * Real.pi * Complex.I * (ξ i : ℂ)) * (Real.fourierChar ⟪x₀, ξ⟫ : ℂ) * 𝓕 fC ξ *
        ((h i : ℝ) : ℂ) =
      (Real.fourierChar ⟪x₀, ξ⟫ : ℂ) *
        (2 * Real.pi * Complex.I * ∑ i : Fin n, (ξ i : ℂ) * ((h i : ℝ) : ℂ)) * 𝓕 fC ξ := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfac]; ring

/-- On any measurable set $D$ of $\ell^\infty$-diameter at most $3 t$, the double $L^2$ error of
the tangent plane to `fourierLowPass f t` is dominated by `fourierApproxEnergy f t` integrated over
$D$. -/
theorem lintegral_fourierAffine_sq_le_energy {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : Continuous f) (hf_supp : ∀ x, x ∉ closedBox 6 → f x = 0)
    {t : ℝ} (ht : 0 < t) {D : Set (EuclideanSpace ℝ (Fin n))} (hD : MeasurableSet D)
    (hdiam : ∀ x₀ ∈ D, ∀ u ∈ D, u - x₀ ∈ closedBox (3 * t)) :
    ∫⁻ x₀ in D, ∫⁻ u in D,
        ‖f u - (fourierLowPass f t x₀ +
          ∑ i : Fin n, fourierLowGrad f t x₀ i * ((u i - x₀ i : ℝ) : ℂ)).re‖ₑ ^ 2 /
          ENNReal.ofReal (t ^ 2) ≤
      2 * (volume D + volume (closedBox (n := n) (3 * t))) *
        ∫⁻ w in D, fourierApproxEnergy f t w := by
  have h1_meas : Measurable (fun u ↦ ‖(f u : ℂ) - fourierLowPass f t u‖ₑ ^ 2 /
      ENNReal.ofReal (t ^ 2)) :=
    (((Complex.continuous_ofReal.comp hf_cont).sub
      (integrable_indicator_fourier_of_supp hf_cont hf_supp t).continuous_fourierInv).eNorm
        |>.measurable.pow_const 2).div_const _
  have hrem_meas : Measurable (Function.uncurry fun x₀ h ↦
      ‖fourierLowRem f t x₀ h‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2)) :=
    ((continuous_fourierLowRem hf_cont hf_supp t).eNorm.measurable.pow_const 2).div_const _
  have hpt : ∀ x₀ u : EuclideanSpace ℝ (Fin n),
      ‖f u - (fourierLowPass f t x₀ +
          ∑ i : Fin n, fourierLowGrad f t x₀ i * ((u i - x₀ i : ℝ) : ℂ)).re‖ₑ ^ 2 /
          ENNReal.ofReal (t ^ 2) ≤
        2 * (‖(f u : ℂ) - fourierLowPass f t u‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2)) +
          2 * (‖fourierLowRem f t x₀ (u - x₀)‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2)) := fun x₀ u ↦ by
    have hsplit : ((f u : ℂ) - (fourierLowPass f t x₀ +
        ∑ i : Fin n, fourierLowGrad f t x₀ i * ((u i - x₀ i : ℝ) : ℂ))) =
        ((f u : ℂ) - fourierLowPass f t u) + fourierLowRem f t x₀ (u - x₀) := by
      simp only [fourierLowRem, add_sub_cancel, PiLp.sub_apply]; ring
    have hre : ‖f u - (fourierLowPass f t x₀ +
          ∑ i : Fin n, fourierLowGrad f t x₀ i * ((u i - x₀ i : ℝ) : ℂ)).re‖ ≤
        ‖(f u : ℂ) - fourierLowPass f t u‖ + ‖fourierLowRem f t x₀ (u - x₀)‖ := by
      have hre1 : (f u - (fourierLowPass f t x₀ +
            ∑ i : Fin n, fourierLowGrad f t x₀ i * ((u i - x₀ i : ℝ) : ℂ)).re) =
          ((f u : ℂ) - (fourierLowPass f t x₀ +
            ∑ i : Fin n, fourierLowGrad f t x₀ i * ((u i - x₀ i : ℝ) : ℂ))).re := by simp
      rw [Real.norm_eq_abs, hre1]
      exact (Complex.abs_re_le_norm _).trans (by rw [hsplit]; exact norm_add_le _ _)
    have hsq : ‖f u - (fourierLowPass f t x₀ +
          ∑ i : Fin n, fourierLowGrad f t x₀ i * ((u i - x₀ i : ℝ) : ℂ)).re‖ ^ 2 ≤
        2 * ‖(f u : ℂ) - fourierLowPass f t u‖ ^ 2 +
          2 * ‖fourierLowRem f t x₀ (u - x₀)‖ ^ 2 := by
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hre 2
      have hab : (‖(f u : ℂ) - fourierLowPass f t u‖ + ‖fourierLowRem f t x₀ (u - x₀)‖) ^ 2 ≤
          2 * ‖(f u : ℂ) - fourierLowPass f t u‖ ^ 2 +
            2 * ‖fourierLowRem f t x₀ (u - x₀)‖ ^ 2 := by
        nlinarith [sq_nonneg (‖(f u : ℂ) - fourierLowPass f t u‖ - ‖fourierLowRem f t x₀ (u - x₀)‖)]
      exact h2.trans hab
    have hen : ‖f u - (fourierLowPass f t x₀ +
          ∑ i : Fin n, fourierLowGrad f t x₀ i * ((u i - x₀ i : ℝ) : ℂ)).re‖ₑ ^ 2 ≤
        2 * ‖(f u : ℂ) - fourierLowPass f t u‖ₑ ^ 2 +
          2 * ‖fourierLowRem f t x₀ (u - x₀)‖ₑ ^ 2 := by
      calc _ = ENNReal.ofReal (‖f u - (fourierLowPass f t x₀ +
              ∑ i : Fin n, fourierLowGrad f t x₀ i * ((u i - x₀ i : ℝ) : ℂ)).re‖ ^ 2) := by
            rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        _ ≤ ENNReal.ofReal (2 * ‖(f u : ℂ) - fourierLowPass f t u‖ ^ 2 +
              2 * ‖fourierLowRem f t x₀ (u - x₀)‖ ^ 2) := ENNReal.ofReal_le_ofReal hsq
        _ = 2 * ‖(f u : ℂ) - fourierLowPass f t u‖ₑ ^ 2 +
              2 * ‖fourierLowRem f t x₀ (u - x₀)‖ₑ ^ 2 := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two,
              ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (norm_nonneg _),
              ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm]
    calc _ ≤ (2 * ‖(f u : ℂ) - fourierLowPass f t u‖ₑ ^ 2 +
              2 * ‖fourierLowRem f t x₀ (u - x₀)‖ₑ ^ 2) / ENNReal.ofReal (t ^ 2) :=
          ENNReal.div_le_div_right hen _
      _ = _ := by rw [ENNReal.add_div, mul_div_assoc, mul_div_assoc]
  have hvol_pos : volume (closedBox (n := n) (3 * t)) ≠ 0 := by
    rw [volume_closedBox (by positivity)]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hvol_top : volume (closedBox (n := n) (3 * t)) ≠ ⊤ := by
    rw [volume_closedBox (by positivity)]; exact ENNReal.ofReal_ne_top
  have hT1 : ∫⁻ _x₀ in D, ∫⁻ u in D,
        2 * (‖(f u : ℂ) - fourierLowPass f t u‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2)) ≤
      2 * volume D * ∫⁻ w in D, fourierApproxEnergy f t w := by
    rw [setLIntegral_const, lintegral_const_mul _ h1_meas]
    calc (2 * ∫⁻ u in D, ‖(f u : ℂ) - fourierLowPass f t u‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2)) *
          volume D
        = 2 * volume D * ∫⁻ u in D, ‖(f u : ℂ) - fourierLowPass f t u‖ₑ ^ 2 /
            ENNReal.ofReal (t ^ 2) := by ring
      _ ≤ 2 * volume D * ∫⁻ w in D, fourierApproxEnergy f t w :=
          mul_le_mul_of_nonneg_left (setLIntegral_mono' hD fun _ _ ↦ le_self_add) zero_le
  have hT2 : ∫⁻ x₀ in D, ∫⁻ u in D,
        2 * (‖fourierLowRem f t x₀ (u - x₀)‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2)) ≤
      2 * volume (closedBox (n := n) (3 * t)) * ∫⁻ w in D, fourierApproxEnergy f t w := by
    have hinner : ∀ x₀ ∈ D, ∫⁻ u in D,
          2 * (‖fourierLowRem f t x₀ (u - x₀)‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2)) ≤
        2 * volume (closedBox (n := n) (3 * t)) * fourierApproxEnergy f t x₀ := fun x₀ hx₀ ↦ by
      rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      have hshift : ∫⁻ u in D, ‖fourierLowRem f t x₀ (u - x₀)‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2) ≤
          ∫⁻ h in closedBox (3 * t), ‖fourierLowRem f t x₀ h‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2) := by
        rw [← lintegral_indicator hD, ← lintegral_indicator (isCompact_closedBox _).measurableSet,
          ← lintegral_add_right_eq_self _ x₀]
        refine lintegral_mono fun h ↦ ?_
        by_cases hh : h + x₀ ∈ D
        · rw [Set.indicator_of_mem hh, add_sub_cancel_right]
          have hmem : h ∈ closedBox (3 * t) := by
            simpa [add_sub_cancel_right] using hdiam x₀ hx₀ (h + x₀) hh
          rw [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hh]; exact zero_le
      calc 2 * ∫⁻ u in D, ‖fourierLowRem f t x₀ (u - x₀)‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2)
          ≤ 2 * ∫⁻ h in closedBox (3 * t),
              ‖fourierLowRem f t x₀ h‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2) :=
            mul_le_mul_of_nonneg_left hshift zero_le
        _ = 2 * volume (closedBox (n := n) (3 * t)) *
              ((volume (closedBox (n := n) (3 * t)))⁻¹ *
                ∫⁻ h in closedBox (3 * t),
                  ‖fourierLowRem f t x₀ h‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2)) := by
            rw [mul_assoc, ← mul_assoc (volume _), ENNReal.mul_inv_cancel hvol_pos hvol_top,
              one_mul]
        _ ≤ 2 * volume (closedBox (n := n) (3 * t)) * fourierApproxEnergy f t x₀ :=
            mul_le_mul_of_nonneg_left le_add_self zero_le
    calc _ ≤ ∫⁻ x₀ in D, 2 * volume (closedBox (n := n) (3 * t)) * fourierApproxEnergy f t x₀ :=
          setLIntegral_mono' hD hinner
      _ = 2 * volume (closedBox (n := n) (3 * t)) * ∫⁻ w in D, fourierApproxEnergy f t w :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hvol_top)
  calc ∫⁻ x₀ in D, ∫⁻ u in D,
        ‖f u - (fourierLowPass f t x₀ +
          ∑ i : Fin n, fourierLowGrad f t x₀ i * ((u i - x₀ i : ℝ) : ℂ)).re‖ₑ ^ 2 /
          ENNReal.ofReal (t ^ 2)
      ≤ ∫⁻ x₀ in D, ∫⁻ u in D,
          (2 * (‖(f u : ℂ) - fourierLowPass f t u‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2)) +
            2 * (‖fourierLowRem f t x₀ (u - x₀)‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2))) :=
        setLIntegral_mono' hD fun x₀ _ ↦ setLIntegral_mono' hD fun u _ ↦ hpt x₀ u
    _ = ∫⁻ x₀ in D,
          ((∫⁻ u in D,
              2 * (‖(f u : ℂ) - fourierLowPass f t u‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2))) +
           (∫⁻ u in D,
              2 * (‖fourierLowRem f t x₀ (u - x₀)‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2)))) := by
        refine setLIntegral_congr_fun hD fun x₀ _ ↦ lintegral_add_left (h1_meas.const_mul 2) _
    _ = (∫⁻ _x₀ in D, ∫⁻ u in D,
            2 * (‖(f u : ℂ) - fourierLowPass f t u‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2))) +
        (∫⁻ x₀ in D, ∫⁻ u in D,
            2 * (‖fourierLowRem f t x₀ (u - x₀)‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2))) :=
        lintegral_add_left measurable_const _
    _ ≤ (2 * volume D * ∫⁻ w in D, fourierApproxEnergy f t w) +
        (2 * volume (closedBox (n := n) (3 * t)) * ∫⁻ w in D, fourierApproxEnergy f t w) :=
        add_le_add hT1 hT2
    _ = 2 * (volume D + volume (closedBox (n := n) (3 * t))) *
        ∫⁻ w in D, fourierApproxEnergy f t w := by ring

/-- The scale-$t$ local energy density `fourierApproxEnergy f t` is measurable. -/
theorem measurable_fourierApproxEnergy {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : Continuous f) (hf_supp : ∀ x, x ∉ closedBox 6 → f x = 0) (t : ℝ) :
    Measurable (fourierApproxEnergy f t) := by
  have h1 : Measurable (fun w ↦
      ‖(f w : ℂ) - fourierLowPass f t w‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2)) :=
    (((Complex.continuous_ofReal.comp hf_cont).sub
      (integrable_indicator_fourier_of_supp hf_cont hf_supp t).continuous_fourierInv).eNorm
        |>.measurable.pow_const 2).div_const _
  have h2 : Measurable (Function.uncurry fun w h ↦
      ‖fourierLowRem f t w h‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2)) :=
    ((continuous_fourierLowRem hf_cont hf_supp t).eNorm.measurable.pow_const 2).div_const _
  exact h1.add (h2.lintegral_prod_right'.const_mul _)

/-- Global dyadic Carleson energy bound for a compactly supported $L_1$-Lipschitz scalar
function $f$ vanishing outside `closedBox 6`. -/
theorem sum_lintegral_fourierApproxEnergy_le {n : ℕ} {L₁ : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_lip : LipschitzWith L₁ f)
    (hf_supp : ∀ x, x ∉ closedBox 6 → f x = 0) (K : Finset ℤ) :
    ∑ k ∈ K, ∫⁻ w, fourierApproxEnergy f ((2 : ℝ) ^ k) w ≤
      ENNReal.ofReal ((8 / 3 : ℝ) * (1 + (18 * Real.pi ^ 2 * (n : ℝ)) ^ 2) *
        ((n : ℝ) * (L₁ : ℝ) ^ 2 * 14 ^ n / (4 * Real.pi ^ 2))) := by
  let fC : EuclideanSpace ℝ (Fin n) → ℂ := fun u ↦ (f u : ℂ)
  have hfC_cont : Continuous fC := Complex.continuous_ofReal.comp hf_lip.continuous
  have hfC_cs : HasCompactSupport fC :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBox 6) fun x hx ↦ by
      by_contra hnb; exact hx (by simp [fC, hf_supp x hnb])
  have hfC_int : Integrable fC := hfC_cont.integrable_of_hasCompactSupport hfC_cs
  have hfC_lp2 : MemLp fC 2 := hfC_cont.memLp_of_hasCompactSupport hfC_cs
  have hHat_cont : Continuous (𝓕 fC) := hfC_int.continuous_fourier
  have hHat_lp2 : MemLp (𝓕 fC) 2 := hfC_int.memLp_fourier_two hfC_lp2
  have hHat_meas : Measurable (fun ξ ↦ ‖𝓕 fC ξ‖ₑ ^ 2) := hHat_cont.eNorm.measurable.pow_const 2
  let C_rem : ℝ := (18 * Real.pi ^ 2 * (n : ℝ)) ^ 2
  have hsingle : ∀ k : ℤ,
      let t := (2 : ℝ) ^ k
      ∫⁻ w, fourierApproxEnergy f t w ≤
        ∫⁻ ξ, ENNReal.ofReal ((t ^ 2)⁻¹ * (if t⁻¹ < ‖ξ‖ then 1 else 0) +
          C_rem * t ^ 2 * ‖ξ‖ ^ 4 * (if ‖ξ‖ ≤ t⁻¹ then 1 else 0)) * ‖𝓕 fC ξ‖ₑ ^ 2 := by
    intro k t
    have ht : 0 < t := zpow_pos two_pos k
    let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) t⁻¹
    let gLow := B.indicator (𝓕 fC)
    have hgLow_int : Integrable gLow :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (hHat_cont.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    have hgLow_lp2 : MemLp gLow 2 := hHat_lp2.indicator measurableSet_closedBall.nullMeasurableSet
    have hA : ∫⁻ w, ‖fC w - fourierLowPass f t w‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2) =
        ∫⁻ ξ, ENNReal.ofReal ((t ^ 2)⁻¹ * (if t⁻¹ < ‖ξ‖ then 1 else 0)) * ‖𝓕 fC ξ‖ₑ ^ 2 := by
      have hdiff_lp : (hfC_lp2.toLp fC - 𝓕⁻ (hgLow_lp2.toLp gLow) :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) =
          𝓕⁻ (hHat_lp2.toLp (𝓕 fC) - hgLow_lp2.toLp gLow) := by
        have h1 : 𝓕 (hfC_lp2.toLp fC) = hHat_lp2.toLp (𝓕 fC) :=
          Lp.ext ((hfC_int.coeFn_fourier_toLp hfC_lp2).trans hHat_lp2.coeFn_toLp.symm)
        have h2 : hfC_lp2.toLp fC = 𝓕⁻ (hHat_lp2.toLp (𝓕 fC)) := by
          rw [← h1]
          exact ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).symm_apply_apply _).symm
        rw [h2]
        exact (map_sub (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).symm _ _).symm
      have hae_L : (⇑(hfC_lp2.toLp fC - 𝓕⁻ (hgLow_lp2.toLp gLow))) =ᵐ[volume]
          fun w ↦ fC w - fourierLowPass f t w := by
        filter_upwards [Lp.coeFn_sub (hfC_lp2.toLp fC) (𝓕⁻ (hgLow_lp2.toLp gLow)),
          hfC_lp2.coeFn_toLp, coeFn_fourierInv_toLp hgLow_int hgLow_lp2] with w h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]; rfl
      have hae_R : (⇑(hHat_lp2.toLp (𝓕 fC) - hgLow_lp2.toLp gLow)) =ᵐ[volume]
          Bᶜ.indicator (𝓕 fC) := by
        filter_upwards [Lp.coeFn_sub (hHat_lp2.toLp (𝓕 fC)) (hgLow_lp2.toLp gLow),
          hHat_lp2.coeFn_toLp, hgLow_lp2.coeFn_toLp] with ξ h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
        by_cases hξ : ξ ∈ B <;> simp [gLow, hξ]
      have heLp : eLpNorm (fun w ↦ fC w - fourierLowPass f t w) 2 volume =
          eLpNorm (Bᶜ.indicator (𝓕 fC)) 2 volume := by
        rw [← eLpNorm_congr_ae hae_L, ← eLpNorm_congr_ae hae_R,
          ← ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _),
          ← Lp.norm_def, ← Lp.norm_def, hdiff_lp]
        exact (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).symm.norm_map _
      have hdiff_cont : Continuous fun w ↦ fC w - fourierLowPass f t w :=
        hfC_cont.sub hgLow_int.continuous_fourierInv
      have hl : ∫⁻ w, ‖fC w - fourierLowPass f t w‖ₑ ^ 2 =
          ∫⁻ ξ, ‖Bᶜ.indicator (𝓕 fC) ξ‖ₑ ^ 2 := by
        rw [lintegral_enorm_sq_eq_eLpNorm_sq (f := fun w ↦ fC w - fourierLowPass f t w)
              hdiff_cont.aestronglyMeasurable,
          lintegral_enorm_sq_eq_eLpNorm_sq
            (hHat_cont.aestronglyMeasurable.indicator measurableSet_closedBall.compl), heLp]
      simp_rw [div_eq_mul_inv]
      rw [lintegral_mul_const'' _ (hdiff_cont.eNorm.measurable.pow_const 2).aemeasurable, hl,
        ← lintegral_mul_const'' _
          ((hHat_cont.aestronglyMeasurable.indicator measurableSet_closedBall.compl).eNorm.pow_const
            2)]
      refine lintegral_congr fun ξ ↦ ?_
      have htinv : (ENNReal.ofReal (t ^ 2))⁻¹ = ENNReal.ofReal (t ^ 2)⁻¹ :=
        (ENNReal.ofReal_inv_of_pos (sq_pos_of_pos ht)).symm
      by_cases hξ : t⁻¹ < ‖ξ‖
      · have hmem : ξ ∈ Bᶜ := by simp [B, Metric.mem_closedBall, not_le.mpr hξ]
        rw [Set.indicator_of_mem hmem]; simp [hξ, htinv, mul_comm]
      · have hmem : ξ ∉ Bᶜ := by simp [B, Metric.mem_closedBall, not_lt.mp hξ]
        rw [Set.indicator_of_notMem hmem]; simp [hξ]
    have hrem_meas : Measurable (Function.uncurry fun w h ↦
        ‖fourierLowRem f t w h‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2)) :=
      ((continuous_fourierLowRem hf_lip.continuous hf_supp t).eNorm.measurable.pow_const
        2).div_const _
    have hvol_pos : volume (closedBox (n := n) (3 * t)) ≠ 0 := by
      rw [volume_closedBox (by positivity)]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hvol_top : volume (closedBox (n := n) (3 * t)) ≠ ⊤ := by
      rw [volume_closedBox (by positivity)]; exact ENNReal.ofReal_ne_top
    have hB : ∫⁻ w, (volume (closedBox (n := n) (3 * t)))⁻¹ *
          ∫⁻ h in closedBox (3 * t), ‖fourierLowRem f t w h‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2) ≤
        ∫⁻ ξ, ENNReal.ofReal (C_rem * t ^ 2 * ‖ξ‖ ^ 4 * (if ‖ξ‖ ≤ t⁻¹ then 1 else 0)) *
          ‖𝓕 fC ξ‖ₑ ^ 2 := by
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hvol_pos),
        lintegral_lintegral_swap hrem_meas.aemeasurable]
      have hinner : ∀ h ∈ closedBox (n := n) (3 * t),
          ∫⁻ w, ‖fourierLowRem f t w h‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2) ≤
            ∫⁻ ξ, ENNReal.ofReal (C_rem * t ^ 2 * ‖ξ‖ ^ 4 * (if ‖ξ‖ ≤ t⁻¹ then 1 else 0)) *
              ‖𝓕 fC ξ‖ₑ ^ 2 := fun h hh ↦ by
        let sym : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦
          ((Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1 - 2 * Real.pi * Complex.I * (⟪h, ξ⟫ : ℂ)) * 𝓕 fC ξ
        have hsym_cont : Continuous sym :=
          (((continuous_fourierChar_coe.comp (continuous_const.inner continuous_id)).sub
            continuous_const).sub (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).mul hHat_cont
        have hsym_int : Integrable (B.indicator sym) :=
          (integrable_indicator_iff measurableSet_closedBall).mpr
            (hsym_cont.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
        have hsym_lp2 : MemLp (B.indicator sym) 2 := by
          refine (memLp_two_iff_integrable_sq_norm hsym_int.aestronglyMeasurable).mpr ?_
          have hsq_eq : (fun ξ ↦ ‖B.indicator sym ξ‖ ^ 2) = B.indicator (fun ξ ↦ ‖sym ξ‖ ^ 2) := by
            ext ξ; by_cases hξ : ξ ∈ B <;> simp [hξ]
          rw [hsq_eq, integrable_indicator_iff measurableSet_closedBall]
          exact (hsym_cont.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
        simp_rw [fourierLowRem_eq_fourierInv hf_lip.continuous hf_supp, div_eq_mul_inv]
        rw [lintegral_mul_const'' _ (hsym_int.continuous_fourierInv.eNorm.measurable.pow_const
              2).aemeasurable,
          lintegral_enorm_sq_fourierInv_eq hsym_int hsym_lp2,
          ← lintegral_mul_const'' _ (hsym_int.aestronglyMeasurable.eNorm.pow_const 2)]
        refine lintegral_mono fun ξ ↦ ?_
        by_cases hξ : ‖ξ‖ ≤ t⁻¹
        · have hmem : ξ ∈ B := by simpa [B, Metric.mem_closedBall] using hξ
          rw [Set.indicator_of_mem hmem]
          simp only [hξ, ↓reduceIte, mul_one]
          rw [eNorm_mul, mul_pow, mul_right_comm, ← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos ht),
            ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
            ← ENNReal.ofReal_mul (sq_nonneg _)]
          refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
          have hcs : |⟪h, ξ⟫| ≤ 3 * Real.sqrt n * t * ‖ξ‖ := by
            calc |⟪h, ξ⟫| ≤ ‖h‖ * ‖ξ‖ := abs_real_inner_le_norm h ξ
              _ ≤ (Real.sqrt n * (3 * t)) * ‖ξ‖ :=
                  mul_le_mul_of_nonneg_right (norm_le_of_mem_closedBox (by positivity) hh)
                    (norm_nonneg _)
              _ = 3 * Real.sqrt n * t * ‖ξ‖ := by ring
          have hsq_in : ⟪h, ξ⟫ ^ 2 ≤ (3 * Real.sqrt n * t * ‖ξ‖) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
          have hlin2 : ‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1 -
              2 * Real.pi * Complex.I * (⟪h, ξ⟫ : ℂ)‖ ≤
              (18 * Real.pi ^ 2 * (n : ℝ)) * t ^ 2 * ‖ξ‖ ^ 2 := by
            calc _ ≤ 2 * Real.pi ^ 2 * ⟪h, ξ⟫ ^ 2 := norm_fourierChar_sub_one_sub_linear ⟪h, ξ⟫
              _ ≤ 2 * Real.pi ^ 2 * (3 * Real.sqrt n * t * ‖ξ‖) ^ 2 :=
                  mul_le_mul_of_nonneg_left hsq_in (by positivity)
              _ = (18 * Real.pi ^ 2 * (n : ℝ)) * t ^ 2 * ‖ξ‖ ^ 2 := by
                  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
          calc ‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1 - 2 * Real.pi * Complex.I * (⟪h, ξ⟫ : ℂ)‖ ^ 2 *
                (t ^ 2)⁻¹
              ≤ ((18 * Real.pi ^ 2 * (n : ℝ)) * t ^ 2 * ‖ξ‖ ^ 2) ^ 2 * (t ^ 2)⁻¹ :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hlin2 2)
                  (by positivity)
            _ = C_rem * t ^ 2 * ‖ξ‖ ^ 4 := by simp only [C_rem]; field_simp [ht.ne']
        · have hmem : ξ ∉ B := by simpa [B, Metric.mem_closedBall] using hξ
          simp [Set.indicator_of_notMem hmem, hξ]
      calc (volume (closedBox (n := n) (3 * t)))⁻¹ *
            ∫⁻ h in closedBox (3 * t),
              ∫⁻ w, ‖fourierLowRem f t w h‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2)
          ≤ (volume (closedBox (n := n) (3 * t)))⁻¹ *
            ∫⁻ _h in closedBox (3 * t),
              ∫⁻ ξ, ENNReal.ofReal (C_rem * t ^ 2 * ‖ξ‖ ^ 4 *
                  (if ‖ξ‖ ≤ t⁻¹ then 1 else 0)) *
                ‖𝓕 fC ξ‖ₑ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (setLIntegral_mono' (isCompact_closedBox _).measurableSet hinner) zero_le
        _ = (volume (closedBox (n := n) (3 * t)))⁻¹ * (volume (closedBox (n := n) (3 * t)) *
              ∫⁻ ξ, ENNReal.ofReal (C_rem * t ^ 2 * ‖ξ‖ ^ 4 * (if ‖ξ‖ ≤ t⁻¹ then 1 else 0)) *
                ‖𝓕 fC ξ‖ₑ ^ 2) := by
            rw [setLIntegral_const, mul_comm (∫⁻ _, _)]
        _ = ∫⁻ ξ, ENNReal.ofReal (C_rem * t ^ 2 * ‖ξ‖ ^ 4 * (if ‖ξ‖ ≤ t⁻¹ then 1 else 0)) *
              ‖𝓕 fC ξ‖ₑ ^ 2 := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hvol_pos hvol_top, one_mul]
    simp_rw [fourierApproxEnergy]
    have hA_meas : Measurable (fun w ↦
        ‖(f w : ℂ) - fourierLowPass f t w‖ₑ ^ 2 / ENNReal.ofReal (t ^ 2)) :=
      ((hfC_cont.sub hgLow_int.continuous_fourierInv).eNorm.measurable.pow_const 2).div_const _
    rw [lintegral_add_left hA_meas]
    calc _ ≤ (∫⁻ ξ, ENNReal.ofReal ((t ^ 2)⁻¹ * (if t⁻¹ < ‖ξ‖ then 1 else 0)) * ‖𝓕 fC ξ‖ₑ ^ 2) +
            (∫⁻ ξ, ENNReal.ofReal (C_rem * t ^ 2 * ‖ξ‖ ^ 4 * (if ‖ξ‖ ≤ t⁻¹ then 1 else 0)) *
              ‖𝓕 fC ξ‖ₑ ^ 2) := add_le_add hA.le hB
      _ = ∫⁻ ξ, ENNReal.ofReal ((t ^ 2)⁻¹ * (if t⁻¹ < ‖ξ‖ then 1 else 0) +
            C_rem * t ^ 2 * ‖ξ‖ ^ 4 * (if ‖ξ‖ ≤ t⁻¹ then 1 else 0)) * ‖𝓕 fC ξ‖ₑ ^ 2 := by
          rw [← lintegral_add_left]
          · refine lintegral_congr fun ξ ↦ ?_
            rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          · exact (ENNReal.continuous_ofReal.measurable.comp
              (measurable_const.mul (measurable_const.ite
                (measurableSet_lt measurable_const continuous_norm.measurable)
                measurable_const))).mul hHat_meas
  calc ∑ k ∈ K, ∫⁻ w, fourierApproxEnergy f ((2 : ℝ) ^ k) w
      ≤ ∑ k ∈ K, ∫⁻ ξ, ENNReal.ofReal ((((2 : ℝ) ^ k) ^ 2)⁻¹ *
            (if ((2 : ℝ) ^ k)⁻¹ < ‖ξ‖ then 1 else 0) +
          C_rem * ((2 : ℝ) ^ k) ^ 2 * ‖ξ‖ ^ 4 *
            (if ‖ξ‖ ≤ ((2 : ℝ) ^ k)⁻¹ then 1 else 0)) * ‖𝓕 fC ξ‖ₑ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hsingle k
    _ = ∫⁻ ξ, (∑ k ∈ K, ENNReal.ofReal ((((2 : ℝ) ^ k) ^ 2)⁻¹ *
            (if ((2 : ℝ) ^ k)⁻¹ < ‖ξ‖ then 1 else 0) +
          C_rem * ((2 : ℝ) ^ k) ^ 2 * ‖ξ‖ ^ 4 *
            (if ‖ξ‖ ≤ ((2 : ℝ) ^ k)⁻¹ then 1 else 0))) * ‖𝓕 fC ξ‖ₑ ^ 2 := by
        rw [← lintegral_finsetSum]
        · refine lintegral_congr fun ξ ↦ by rw [Finset.sum_mul]
        · intro k _
          exact (ENNReal.continuous_ofReal.measurable.comp (Measurable.add
            (measurable_const.mul (measurable_const.ite
              (measurableSet_lt measurable_const continuous_norm.measurable) measurable_const))
            ((measurable_const.mul (continuous_norm.measurable.pow_const 4)).mul
              (measurable_const.ite
                (measurableSet_le continuous_norm.measurable measurable_const)
                measurable_const)))).mul hHat_meas
    _ ≤ ∫⁻ ξ, ENNReal.ofReal ((8 / 3 : ℝ) * (1 + C_rem) * ‖ξ‖ ^ 2) * ‖𝓕 fC ξ‖ₑ ^ 2 := by
        refine lintegral_mono fun ξ ↦ mul_le_mul_of_nonneg_right ?_ zero_le
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpt : ∀ k ∈ K,
            (((2 : ℝ) ^ k) ^ 2)⁻¹ * (if ((2 : ℝ) ^ k)⁻¹ < ‖ξ‖ then (1 : ℝ) else 0) +
            C_rem * ((2 : ℝ) ^ k) ^ 2 * ‖ξ‖ ^ 4 * (if ‖ξ‖ ≤ ((2 : ℝ) ^ k)⁻¹ then 1 else 0) ≤
            (1 + C_rem) *
              ((((2 : ℝ) ^ k) ^ 2)⁻¹ * (if ((2 : ℝ) ^ k)⁻¹ < ‖ξ‖ then 1 else 0) +
               ((2 : ℝ) ^ k) ^ 2 * ‖ξ‖ ^ 4 * (if ‖ξ‖ ≤ ((2 : ℝ) ^ k)⁻¹ then 1 else 0)) :=
          fun k _ ↦ by
            have ha : 0 ≤ (((2 : ℝ) ^ k) ^ 2)⁻¹ *
                (if ((2 : ℝ) ^ k)⁻¹ < ‖ξ‖ then (1 : ℝ) else 0) := by positivity
            have hb : 0 ≤ ((2 : ℝ) ^ k) ^ 2 * ‖ξ‖ ^ 4 *
                (if ‖ξ‖ ≤ ((2 : ℝ) ^ k)⁻¹ then (1 : ℝ) else 0) := by positivity
            nlinarith [sq_nonneg (18 * Real.pi ^ 2 * (n : ℝ))]
        calc _ ≤ (1 + C_rem) * ∑ k ∈ K,
              ((((2 : ℝ) ^ k) ^ 2)⁻¹ * (if ((2 : ℝ) ^ k)⁻¹ < ‖ξ‖ then (1 : ℝ) else 0) +
               ((2 : ℝ) ^ k) ^ 2 * ‖ξ‖ ^ 4 * (if ‖ξ‖ ≤ ((2 : ℝ) ^ k)⁻¹ then 1 else 0)) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
          _ ≤ (1 + C_rem) * ((8 / 3 : ℝ) * ‖ξ‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (sum_dyadic_freq_le K ξ) (by positivity)
          _ = (8 / 3 : ℝ) * (1 + C_rem) * ‖ξ‖ ^ 2 := by ring
    _ = ENNReal.ofReal ((8 / 3 : ℝ) * (1 + C_rem)) *
          ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2) * ‖𝓕 fC ξ‖ₑ ^ 2 := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ξ ↦ by rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
    _ ≤ ENNReal.ofReal ((8 / 3 : ℝ) * (1 + C_rem)) *
          ENNReal.ofReal ((n : ℝ) * (L₁ : ℝ) ^ 2 * 14 ^ n / (4 * Real.pi ^ 2)) :=
        mul_le_mul_of_nonneg_left (lintegral_norm_sq_mul_fourier_le hf_lip hf_supp) zero_le
    _ = ENNReal.ofReal ((8 / 3 : ℝ) * (1 + C_rem) *
          ((n : ℝ) * (L₁ : ℝ) ^ 2 * 14 ^ n / (4 * Real.pi ^ 2))) :=
        (ENNReal.ofReal_mul (by positivity)).symm

end MeasureTheory
