module

public import PaperLib.Probability.CentralLimitTheorem.ProfileEdgeworth.Polynomials

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Saddle-Point Coordinates, Cauchy Taylor Bounds, and Gaussian Tail Estimates

This module establishes the analytical saddle-point building blocks for the
Kabluchko--Marynych--Sulzbach (2017) lattice Edgeworth expansion:

1. **Scaled saddle-point coordinates and Edgeworth approximants**: definitions of
   `ProbabilityTheory.kmsScaledCoord` and `ProbabilityTheory.kmsEdgeworthTerm`, together with
   simplification rules for the exponential cumulant generator `Complex.exp` and zero-order unit
   amplitudes.
2. **Quantitative complex Cauchy Taylor remainder bound**: explicit uniform bound
   `ProbabilityTheory.norm_sub_taylor_sum_le_of_differentiableOn_closedBall` for holomorphic
   functions on closed complex disks via Cauchy's integral formula.
3. **Saddle-point regularity, continuity, and Gaussian Fourier evaluation**: Weierstrass
   holomorphicity and real-axis reality of limit amplitudes, continuity of `kmsJetPoly`
   coefficients in the saddle parameter, Gaussian tail bounds outside `[-T, T]`, and exact
   full-line Gaussian Fourier evaluation producing `kmsEdgeworthTerm`.

## Main declarations

* `ProbabilityTheory.kmsScaledCoord`, `ProbabilityTheory.kmsEdgeworthTerm`: rescaled lattice
  saddle-point coordinate `x(k; β)` and `r`-th order Edgeworth approximant.
* `ProbabilityTheory.norm_sub_taylor_sum_le_of_differentiableOn_closedBall`: quantitative complex
  Taylor remainder bound on `Metric.closedBall 0 R`.
* `ProbabilityTheory.differentiableOn_and_im_eq_zero_of_laplace_tendsto`,
  `ProbabilityTheory.continuousOn_kmsJetPoly_coeff`: strip holomorphicity and saddle-parameter
  continuity of `kmsJetPoly` coefficients.
* `ProbabilityTheory.intervalIntegral_exp_neg_mul_sq_le`,
  `ProbabilityTheory.norm_gaussian_hermite_tail_le`,
  `ProbabilityTheory.kms_taylor_sum_fourier_eq_kmsEdgeworthTerm`,
  `ProbabilityTheory.kms_inner_saddle_integral_bound`: Gaussian integral bounds, Fourier
  evaluation of the truncated saddle-point Taylor polynomial, and central saddle-point integral
  approximation.

## References

* Emmanuel Kammerer, *Depth profile of depth-weighted trees with bounded weights*,
  arXiv:2607.05366 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology ENNReal BigOperators
open Filter MeasureTheory Set

namespace ProbabilityTheory

/-! ### Scaled Saddle-Point Coordinates and Edgeworth Approximants -/

/-- Rescaled saddle-point coordinate
$x(k; \beta) = \frac{k - w \, \mathrm{Re}(\varphi'(\beta))}{\sqrt{\mathrm{Re}(\varphi''(\beta))}
\sqrt{w}}$. -/
noncomputable def kmsScaledCoord (φ : ℂ → ℂ) (w β : ℝ) (k : ℤ) : ℝ :=
  ((k : ℝ) - w * (deriv φ (β : ℂ)).re) /
    (Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re * Real.sqrt w)

theorem kmsScaledCoord_def (φ : ℂ → ℂ) (w β : ℝ) (k : ℤ) :
    kmsScaledCoord φ w β k =
      ((k : ℝ) - w * (deriv φ (β : ℂ)).re) /
        (Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re * Real.sqrt w) :=
  kmsScaledCoord.eq_1 φ w β k

private lemma sqrt_iteratedDeriv_two_cexp_re (β : ℝ) :
    Real.sqrt (iteratedDeriv 2 Complex.exp (β : ℂ)).re = Real.exp (β / 2) := by
  have h2 : iteratedDeriv 2 Complex.exp = Complex.exp := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, Complex.deriv_exp,
      Complex.deriv_exp]
  have hsq : Real.exp β = (Real.exp (β / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [h2, ← Complex.ofReal_exp, Complex.ofReal_re, hsq, Real.sqrt_sq (Real.exp_pos _).le]

/-- Specialization of `kmsScaledCoord` to `φ = Complex.exp`:
$x(k; \beta) = \frac{k - w e^\beta}{e^{\beta / 2} \sqrt{w}}$. -/
@[simp]
theorem kmsScaledCoord_cexp (w β : ℝ) (k : ℤ) :
    kmsScaledCoord Complex.exp w β k =
      ((k : ℝ) - w * Real.exp β) / (Real.exp (β / 2) * Real.sqrt w) := by
  rw [kmsScaledCoord_def, Complex.deriv_exp, ← Complex.ofReal_exp, Complex.ofReal_re,
    sqrt_iteratedDeriv_two_cexp_re]

/-- Order-`r` Kabluchko--Marynych--Sulzbach Edgeworth approximant
$\frac{\mathrm{Re}(W_\infty(\beta)) e^{-x^2 / 2}}{\sqrt{\mathrm{Re}(\varphi''(\beta))}
\sqrt{2\pi w}} \sum_{j = 0}^r \frac{G_j(x; \beta)}{w^{j / 2}}$. -/
noncomputable def kmsEdgeworthTerm (φ W_inf : ℂ → ℂ) (w β : ℝ) (r : ℕ) (k : ℤ) : ℝ :=
  let x := kmsScaledCoord φ w β k
  ((W_inf (β : ℂ)).re * Real.exp (-x ^ 2 / 2) /
      (Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re * Real.sqrt (2 * Real.pi * w))) *
    ∑ j ∈ Finset.range (r + 1),
      (kmsEdgeworthPoly φ W_inf β j).eval x / w ^ ((j : ℝ) / 2)

theorem kmsEdgeworthTerm_def (φ W_inf : ℂ → ℂ) (w β : ℝ) (r : ℕ) (k : ℤ) :
    kmsEdgeworthTerm φ W_inf w β r k =
      (let x := kmsScaledCoord φ w β k
      ((W_inf (β : ℂ)).re * Real.exp (-x ^ 2 / 2) /
          (Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re * Real.sqrt (2 * Real.pi * w))) *
        ∑ j ∈ Finset.range (r + 1),
          (kmsEdgeworthPoly φ W_inf β j).eval x / w ^ ((j : ℝ) / 2)) :=
  kmsEdgeworthTerm.eq_1 φ W_inf w β r k

/-- Zero-order simplification of `kmsEdgeworthTerm` for unit amplitude $W_\infty \equiv 1$. -/
@[simp]
theorem kmsEdgeworthTerm_one_zero (φ : ℂ → ℂ) (w β : ℝ) (k : ℤ) :
    kmsEdgeworthTerm φ (fun _ ↦ 1) w β 0 k =
      Real.exp (-kmsScaledCoord φ w β k ^ 2 / 2) /
        (Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re * Real.sqrt (2 * Real.pi * w)) := by
  rw [kmsEdgeworthTerm_def]
  simp

/-! ### Quantitative Complex Cauchy Taylor Remainder Bound -/

/-- Quantitative complex Taylor remainder estimate on `Metric.closedBall 0 R`: if `f` is complex
differentiable on the closed disk of radius `R > 0` with `‖f z‖ ≤ M` on the boundary sphere and
`‖s‖ ≤ R / 2`, then the `(r + 1)`-st Taylor remainder at `s` has norm at most
`2 M (‖s‖ / R)^(r + 1)`. -/
theorem norm_sub_taylor_sum_le_of_differentiableOn_closedBall {f : ℂ → ℂ} {R M : ℝ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.closedBall 0 R))
    (hb : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z‖ ≤ M) {s : ℂ} (hs : ‖s‖ ≤ R / 2) (r : ℕ) :
    ‖f s - ∑ j ∈ Finset.range (r + 1),
        ((Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j f 0) * s ^ j‖ ≤
      2 * M * (‖s‖ / R) ^ (r + 1) := by
  have hs_lt : ‖s‖ < R := by linarith
  have hs_ball : s ∈ Metric.ball (0 : ℂ) R := by simpa using hs_lt
  have hf_cont : ContinuousOn f (Metric.sphere (0 : ℂ) R) :=
    hf.continuousOn.mono Metric.sphere_subset_closedBall
  have hz_ne : ∀ z ∈ Metric.sphere (0 : ℂ) R, z ≠ 0 := fun z hz h0 ↦ by
    have hnorm : ‖z‖ = R := by simpa using hz
    subst h0; simp at hnorm; linarith
  have hzs_sub_ge : ∀ z ∈ Metric.sphere (0 : ℂ) R, R / 2 ≤ ‖z - s‖ := fun z hz ↦ by
    have hnorm : ‖z‖ = R := by simpa using hz
    have htri := norm_sub_norm_le z s
    linarith
  have hzs_ne : ∀ z ∈ Metric.sphere (0 : ℂ) R, z - s ≠ 0 := fun z hz hsub ↦ by
    have hge := hzs_sub_ge z hz
    rw [hsub, norm_zero] at hge
    linarith
  have hcauchy_s := hf.circleIntegral_sub_inv_smul hs_ball
  simp only [smul_eq_mul] at hcauchy_s
  have hcauchy_j : ∀ j : ℕ,
      (∮ z in C(0, R), s ^ j * ((1 / z ^ (j + 1)) * f z)) =
        (2 * (Real.pi : ℂ) * Complex.I) *
          (((Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j f 0) * s ^ j) := fun j ↦ by
    have hj := hf.circleIntegral_one_div_sub_center_pow_smul hR j
    simp only [sub_zero, smul_eq_mul] at hj
    rw [circleIntegral.integral_const_mul, hj]
    ring
  have hint_main : CircleIntegrable (fun z ↦ (z - s)⁻¹ * f z) 0 R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    exact (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) hzs_ne).mul hf_cont
  have hint_j : ∀ j ∈ Finset.range (r + 1),
      CircleIntegrable (fun z ↦ s ^ j * ((1 / z ^ (j + 1)) * f z)) 0 R := fun j _ ↦ by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine continuousOn_const.mul ((continuousOn_const.div (continuousOn_id.pow (j + 1)) ?_).mul
      hf_cont)
    intro z hz
    exact pow_ne_zero (j + 1) (hz_ne z hz)
  have hsum_int : CircleIntegrable
      (fun z ↦ ∑ j ∈ Finset.range (r + 1), s ^ j * ((1 / z ^ (j + 1)) * f z)) 0 R := by
    rw [circleIntegrable_def]
    refine (IntervalIntegrable.sum (Finset.range (r + 1)) fun j hj ↦
      (circleIntegrable_def _ 0 R).mp (hint_j j hj)).congr ?_
    intro θ _
    exact Finset.sum_apply θ _ _
  have h2piI_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hdiff_eq : f s - ∑ j ∈ Finset.range (r + 1),
      ((Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j f 0) * s ^ j =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∮ z in C(0, R), ((z - s)⁻¹ * f z -
          ∑ j ∈ Finset.range (r + 1), s ^ j * ((1 / z ^ (j + 1)) * f z)) := by
    rw [circleIntegral.integral_sub hint_main hsum_int, circleIntegral.integral_fun_sum hint_j,
      hcauchy_s, Finset.sum_congr rfl fun j _ ↦ hcauchy_j j, ← Finset.mul_sum, smul_eq_mul]
    field_simp [h2piI_ne]
  have hgeom : ∀ z ∈ Metric.sphere (0 : ℂ) R,
      (z - s)⁻¹ - ∑ j ∈ Finset.range (r + 1), s ^ j * (1 / z ^ (j + 1)) =
        (s / z) ^ (r + 1) / (z - s) := fun z hz ↦ by
    have hzne : z ≠ 0 := hz_ne z hz
    have hzsne : z - s ≠ 0 := hzs_ne z hz
    have htel : (1 - s / z) * ∑ j ∈ Finset.range (r + 1), (s / z) ^ j =
        1 - (s / z) ^ (r + 1) := by
      have h := mul_geom_sum (s / z) (r + 1)
      linear_combination -h
    have hsum_eq : ∑ j ∈ Finset.range (r + 1), s ^ j * (1 / z ^ (j + 1)) =
        z⁻¹ * ∑ j ∈ Finset.range (r + 1), (s / z) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_pow, pow_succ]
      field_simp [hzne]
    rw [hsum_eq]
    have h1 : 1 - s / z = (z - s) / z := by field_simp [hzne]
    rw [h1] at htel
    apply mul_left_cancel₀ hzsne
    have hmul : (z - s) * (z⁻¹ * ∑ j ∈ Finset.range (r + 1), (s / z) ^ j) =
        1 - (s / z) ^ (r + 1) := by
      calc (z - s) * (z⁻¹ * ∑ j ∈ Finset.range (r + 1), (s / z) ^ j)
          = ((z - s) / z) * ∑ j ∈ Finset.range (r + 1), (s / z) ^ j := by ring
        _ = 1 - (s / z) ^ (r + 1) := htel
    rw [mul_sub, mul_inv_cancel₀ hzsne, hmul, mul_div_cancel₀ _ hzsne]
    ring
  have hcongr : ∮ z in C(0, R), ((z - s)⁻¹ * f z -
      ∑ j ∈ Finset.range (r + 1), s ^ j * ((1 / z ^ (j + 1)) * f z)) =
      ∮ z in C(0, R), ((s / z) ^ (r + 1) / (z - s)) * f z := by
    refine circleIntegral.integral_congr hR.le fun z hz ↦ ?_
    have hpull : (z - s)⁻¹ * f z -
        ∑ j ∈ Finset.range (r + 1), s ^ j * ((1 / z ^ (j + 1)) * f z) =
        ((z - s)⁻¹ - ∑ j ∈ Finset.range (r + 1), s ^ j * (1 / z ^ (j + 1))) * f z := by
      rw [sub_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpull, hgeom z hz]
  rw [hdiff_eq, hcongr]
  have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) R,
      ‖((s / z) ^ (r + 1) / (z - s)) * f z‖ ≤ (2 * M / R) * (‖s‖ / R) ^ (r + 1) := fun z hz ↦ by
    have hnormz : ‖z‖ = R := by simpa using hz
    have hinv_le : ‖z - s‖⁻¹ ≤ (R / 2)⁻¹ :=
      inv_anti₀ (by positivity) (hzs_sub_ge z hz)
    rw [norm_mul, norm_div, norm_pow, norm_div, hnormz, div_eq_mul_inv]
    calc (‖s‖ / R) ^ (r + 1) * ‖z - s‖⁻¹ * ‖f z‖
        ≤ (‖s‖ / R) ^ (r + 1) * (R / 2)⁻¹ * M := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hinv_le (by positivity)) (hb z hz)
            (norm_nonneg _) (by positivity)
      _ = (2 * M / R) * (‖s‖ / R) ^ (r + 1) := by field_simp [hR.ne']
  calc ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∮ z in C(0, R), ((s / z) ^ (r + 1) / (z - s)) * f z‖
      ≤ R * ((2 * M / R) * (‖s‖ / R) ^ (r + 1)) :=
        circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hbound
    _ = 2 * M * (‖s‖ / R) ^ (r + 1) := by field_simp [hR.ne']

/-! ### Saddle-Point Regularity, Continuity, and Gaussian Tail Bounds -/

/-- Compactness and `complexStrip` inclusion for closed rectangles `[b₁, b₂] ×ℂ [-d, d]`. -/
theorem compact_reProdIm_subset_complexStrip {β₁ β₂ b₁ b₂ d η : ℝ}
    (hb₁ : β₁ < b₁) (hb₂ : b₂ < β₂) (hd : d < η) :
    IsCompact (Set.Icc b₁ b₂ ×ℂ Set.Icc (-d) d) ∧
      (Set.Icc b₁ b₂ ×ℂ Set.Icc (-d) d) ⊆ complexStrip β₁ β₂ η := by
  have heq : (Set.Icc b₁ b₂ ×ℂ Set.Icc (-d) d) =
      ((fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
        (Set.Icc b₁ b₂ ×ˢ Set.Icc (-d) d)) := by
    ext z
    simp only [Complex.mem_reProdIm, Set.mem_image, Set.mem_prod, Prod.exists]
    refine ⟨fun h ↦ ⟨z.re, z.im, h, Complex.re_add_im z⟩, fun ⟨x, y, hxy, hz⟩ ↦ ?_⟩
    subst hz
    simpa using hxy
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  · simp only [Complex.mem_reProdIm, Set.mem_Icc] at hz
    rw [mem_complexStrip]
    exact ⟨hb₁.trans_le hz.1.1, hz.1.2.trans_lt hb₂,
      abs_lt.mpr ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩

/-- Strip holomorphicity and real-axis reality of the limiting amplitude `W_inf` under locally
uniform convergence of cumulant-modulated bilateral Laplace transforms. -/
theorem differentiableOn_and_im_eq_zero_of_laplace_tendsto {μ : ℕ → ℤ → ℝ} {w : ℕ → ℝ}
    {φ W_inf : ℂ → ℂ} {β₁ β₂ η : ℝ} {r : ℕ} (hη : 0 < η)
    (hφ_diff : DifferentiableOn ℂ φ (complexStrip β₁ β₂ η))
    (hφ_real : ∀ x ∈ Set.Ioo β₁ β₂, (φ (x : ℂ)).im = 0)
    (hw : Filter.Tendsto w Filter.atTop Filter.atTop)
    (hA1 : ∀ᶠ n in Filter.atTop, ∀ β ∈ Set.Ioo β₁ β₂,
      Summable fun k : ℤ ↦ |μ n k| * Real.exp (β * k))
    (hA23 : ∀ L ⊆ complexStrip β₁ β₂ η, IsCompact L → ∀ ε > 0, ∀ᶠ n in Filter.atTop,
      ∀ z ∈ L, (w n) ^ ((r : ℝ) / 2) *
        ‖Complex.exp (-(w n : ℂ) * φ z) * bilateralLatticeLaplace (μ n) z - W_inf z‖ ≤ ε) :
    DifferentiableOn ℂ W_inf (complexStrip β₁ β₂ η) ∧
      ∀ x ∈ Set.Ioo β₁ β₂, (W_inf (x : ℂ)).im = 0 := by
  let S := complexStrip β₁ β₂ η
  let W_seq : ℕ → ℂ → ℂ := fun n z ↦
    Complex.exp (-(w n : ℂ) * φ z) * bilateralLatticeLaplace (μ n) z
  have hloc : TendstoLocallyUniformlyOn W_seq W_inf Filter.atTop S := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_complexStrip β₁ β₂ η)]
    intro L hLS hL
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hw.eventually_ge_atTop 1, hA23 L hLS hL (ε / 2) (half_pos hε)] with n hwn hbd
      z hz
    have hrpow : 1 ≤ (w n) ^ ((r : ℝ) / 2) :=
      Real.one_le_rpow hwn (div_nonneg (Nat.cast_nonneg r) zero_le_two)
    have hnorm_le : ‖W_seq n z - W_inf z‖ ≤ ε / 2 := by
      have h := hbd z hz
      nlinarith [norm_nonneg (W_seq n z - W_inf z)]
    rw [dist_comm, dist_eq_norm]
    linarith
  have hW_diff : DifferentiableOn ℂ W_inf S := by
    refine hloc.differentiableOn ?_ (isOpen_complexStrip β₁ β₂ η)
    filter_upwards [hA1] with n hn
    exact ((hφ_diff.const_mul (-(w n : ℂ))).cexp).mul
      (differentiableOn_bilateralLatticeLaplace_complexStrip hn)
  refine ⟨hW_diff, fun x hx ↦ ?_⟩
  have hpt : Filter.Tendsto (fun n ↦ (W_seq n (x : ℂ)).im) Filter.atTop
      (𝓝 (W_inf (x : ℂ)).im) :=
    (Complex.continuous_im.tendsto _).comp
      (hloc.tendsto_at (ofReal_mem_complexStrip hx hη))
  have him0 : ∀ n : ℕ, (W_seq n (x : ℂ)).im = 0 := fun n ↦ by
    dsimp only [W_seq]
    have hφx : φ (x : ℂ) = ((φ (x : ℂ)).re : ℂ) :=
      Complex.ext rfl (by simp [hφ_real x hx])
    have hLx : bilateralLatticeLaplace (μ n) (x : ℂ) =
        ((bilateralLatticeLaplace (μ n) (x : ℂ)).re : ℂ) :=
      Complex.ext rfl (by simp [bilateralLatticeLaplace_ofReal_im])
    rw [hφx, hLx, show -(w n : ℂ) * ((φ (x : ℂ)).re : ℂ) =
      ((-w n * (φ (x : ℂ)).re : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul, Complex.ofReal_im]
  exact tendsto_nhds_unique hpt (by simp [him0])

private lemma analyticAt_iteratedDeriv_aux {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (k : ℕ) :
    AnalyticAt ℂ (iteratedDeriv k f) z := by
  induction k generalizing f with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih => simpa only [iteratedDeriv_succ'] using ih hf.deriv

private lemma continuousOn_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `β ↦ (kmsJetPoly φ W_inf β j).coeff m` across `(β₁, β₂)`. -/
theorem continuousOn_kmsJetPoly_coeff {φ W_inf : ℂ → ℂ} {β₁ β₂ η : ℝ} (hη : 0 < η)
    (hφ : DifferentiableOn ℂ φ (complexStrip β₁ β₂ η))
    (hW : DifferentiableOn ℂ W_inf (complexStrip β₁ β₂ η))
    (hφ2 : ∀ x ∈ Set.Ioo β₁ β₂, 0 < (iteratedDeriv 2 φ (x : ℂ)).re)
    (hW_ne : ∀ x ∈ Set.Ioo β₁ β₂, W_inf (x : ℂ) ≠ 0) (j m : ℕ) :
    ContinuousOn (fun β : ℝ ↦ (kmsJetPoly φ W_inf β j).coeff m) (Set.Ioo β₁ β₂) := by
  have hS_open : IsOpen (complexStrip β₁ β₂ η) := isOpen_complexStrip β₁ β₂ η
  have hφ_an : AnalyticOnNhd ℂ φ (complexStrip β₁ β₂ η) := hφ.analyticOnNhd hS_open
  have hW_an : AnalyticOnNhd ℂ W_inf (complexStrip β₁ β₂ η) := hW.analyticOnNhd hS_open
  have hder_cont : ∀ (f : ℂ → ℂ), AnalyticOnNhd ℂ f (complexStrip β₁ β₂ η) → ∀ k : ℕ,
      ContinuousOn (fun β : ℝ ↦ iteratedDeriv k f (β : ℂ)) (Set.Ioo β₁ β₂) := fun f hf k ↦ by
    have hc : ContinuousOn (iteratedDeriv k f) (complexStrip β₁ β₂ η) := fun z hz ↦
      (analyticAt_iteratedDeriv_aux (hf z hz) k).continuousAt.continuousWithinAt
    exact hc.comp Complex.continuous_ofReal.continuousOn fun β hβ ↦ ofReal_mem_complexStrip hβ hη
  have hσ_cont : ContinuousOn (fun β : ℝ ↦ Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re)
      (Set.Ioo β₁ β₂) :=
    Real.continuous_sqrt.comp_continuousOn
      (Complex.continuous_re.comp_continuousOn (hder_cont φ hφ_an 2))
  have hσ_ne : ∀ β ∈ Set.Ioo β₁ β₂, Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re ≠ 0 :=
    fun β hβ ↦ (Real.sqrt_pos.mpr (hφ2 β hβ)).ne'
  have hα_cont : ∀ k : ℕ, ContinuousOn (fun β : ℝ ↦
      (iteratedDeriv k W_inf (β : ℂ) /
        ((Nat.factorial k : ℂ) *
          (Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re : ℂ) ^ k * W_inf (β : ℂ))).re)
      (Set.Ioo β₁ β₂) := fun k ↦ by
    refine Complex.continuous_re.comp_continuousOn ?_
    refine (hder_cont W_inf hW_an k).div ?_ ?_
    · exact (continuousOn_const.mul
        ((Complex.continuous_ofReal.comp_continuousOn hσ_cont).pow k)).mul
        (by simpa using hder_cont W_inf hW_an 0)
    · intro β hβ
      exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
        (pow_ne_zero k (Complex.ofReal_ne_zero.mpr (hσ_ne β hβ)))) (hW_ne β hβ)
  have hγ_cont : ∀ k : ℕ, ContinuousOn (fun β : ℝ ↦
      (iteratedDeriv (k + 3) φ (β : ℂ)).re /
        ((Nat.factorial (k + 3) : ℝ) *
          (Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re) ^ (k + 3))) (Set.Ioo β₁ β₂) := fun k ↦ by
    refine (Complex.continuous_re.comp_continuousOn (hder_cont φ hφ_an (k + 3))).div
      (continuousOn_const.mul (hσ_cont.pow (k + 3))) ?_
    intro β hβ
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (pow_ne_zero _ (hσ_ne β hβ))
  have hmul_c : ∀ {P Q : ℝ → Polynomial (Polynomial ℝ)},
      (∀ n l : ℕ, ContinuousOn (fun β : ℝ ↦ ((P β).coeff n).coeff l) (Set.Ioo β₁ β₂)) →
      (∀ n l : ℕ, ContinuousOn (fun β : ℝ ↦ ((Q β).coeff n).coeff l) (Set.Ioo β₁ β₂)) →
      ∀ n l : ℕ, ContinuousOn (fun β : ℝ ↦ (((P β) * (Q β)).coeff n).coeff l) (Set.Ioo β₁ β₂) := by
    intro P Q hP hQ n l
    simp only [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
    exact continuousOn_sum_aux _ fun p _ ↦
      continuousOn_sum_aux _ fun q _ ↦ (hP p.1 q.1).mul (hQ p.2 q.2)
  have hpow_c : ∀ {P : ℝ → Polynomial (Polynomial ℝ)},
      (∀ n l : ℕ, ContinuousOn (fun β : ℝ ↦ ((P β).coeff n).coeff l) (Set.Ioo β₁ β₂)) →
      ∀ (d n l : ℕ), ContinuousOn (fun β : ℝ ↦ (((P β) ^ d).coeff n).coeff l) (Set.Ioo β₁ β₂) := by
    intro P hP d
    induction d with
    | zero => intro n l; simp only [pow_zero]; exact continuousOn_const
    | succ d ih => intro n l; simp only [pow_succ]; exact hmul_c ih hP n l
  have hconst_c : ∀ R : Polynomial (Polynomial ℝ),
      ∀ n l : ℕ, ContinuousOn (fun _ : ℝ ↦ (R.coeff n).coeff l) (Set.Ioo β₁ β₂) :=
    fun _ _ _ ↦ continuousOn_const
  have hCC_c : ∀ {g : ℝ → ℝ}, ContinuousOn g (Set.Ioo β₁ β₂) →
      ∀ n l : ℕ, ContinuousOn
        (fun β : ℝ ↦
          (((Polynomial.C (Polynomial.C (g β)) : Polynomial (Polynomial ℝ))).coeff n).coeff l)
        (Set.Ioo β₁ β₂) := by
    intro g hg n l
    by_cases hn : n = 0 <;> by_cases hl : l = 0
    · subst hn hl; simpa using hg
    · simp [hn, hl, Polynomial.coeff_C, continuousOn_const]
    · simp [hn, Polynomial.coeff_C, continuousOn_const]
    · simp [hn, Polynomial.coeff_C, continuousOn_const]
  let ZW : Polynomial (Polynomial ℝ) := Polynomial.C Polynomial.X * Polynomial.X
  let Z3W : Polynomial (Polynomial ℝ) := Polynomial.C (Polynomial.X ^ 3) * Polynomial.X
  have hA_c : ∀ n l : ℕ, ContinuousOn (fun β : ℝ ↦
      (((∑ k ∈ Finset.range (j + 1),
        Polynomial.C (Polynomial.C ((iteratedDeriv k W_inf (β : ℂ) /
          ((Nat.factorial k : ℂ) * (Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re : ℂ) ^ k *
            W_inf (β : ℂ))).re)) * ZW ^ k)).coeff n).coeff l) (Set.Ioo β₁ β₂) := by
    intro n l
    simp only [Polynomial.finsetSum_coeff]
    exact continuousOn_sum_aux _ fun k _ ↦ hmul_c (hCC_c (hα_cont k)) (hconst_c (ZW ^ k)) n l
  have hB_c : ∀ n l : ℕ, ContinuousOn (fun β : ℝ ↦
      (((∑ k ∈ Finset.range j,
        Polynomial.C (Polynomial.C ((iteratedDeriv (k + 3) φ (β : ℂ)).re /
          ((Nat.factorial (k + 3) : ℝ) *
            (Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re) ^ (k + 3)))) * ZW ^ k)).coeff n).coeff l)
      (Set.Ioo β₁ β₂) := by
    intro n l
    simp only [Polynomial.finsetSum_coeff]
    exact continuousOn_sum_aux _ fun k _ ↦ hmul_c (hCC_c (hγ_cont k)) (hconst_c (ZW ^ k)) n l
  have hE_c : ∀ n l : ℕ, ContinuousOn (fun β : ℝ ↦
      (((∑ d ∈ Finset.range (j + 1),
        Polynomial.C (Polynomial.C ((Nat.factorial d : ℝ)⁻¹)) *
          (Z3W * ∑ k ∈ Finset.range j,
            Polynomial.C (Polynomial.C ((iteratedDeriv (k + 3) φ (β : ℂ)).re /
              ((Nat.factorial (k + 3) : ℝ) *
                (Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re) ^ (k + 3)))) * ZW ^ k) ^ d)).coeff
            n).coeff l) (Set.Ioo β₁ β₂) := by
    intro n l
    simp only [Polynomial.finsetSum_coeff]
    exact continuousOn_sum_aux _ fun d _ ↦
      hmul_c (hCC_c continuousOn_const) (hpow_c (hmul_c (hconst_c Z3W) hB_c) d) n l
  simpa only [kmsJetPoly_def] using hmul_c hA_c hE_c j m

/-- Truncated Gaussian integral bound
$\int_{-\delta}^{\delta} e^{-c u^2} \, du \le \sqrt{\pi / c}$. -/
theorem intervalIntegral_exp_neg_mul_sq_le {c δ : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ) :
    ∫ u in (-δ)..δ, Real.exp (-c * u ^ 2) ≤ Real.sqrt (Real.pi / c) := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  have hint : Integrable (fun u : ℝ ↦ Real.exp (-c * u ^ 2)) :=
    integrable_exp_neg_mul_sq hc
  calc ∫ u in Set.Ioc (-δ) δ, Real.exp (-c * u ^ 2)
      ≤ ∫ u : ℝ, Real.exp (-c * u ^ 2) :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall fun u ↦ (Real.exp_pos _).le)
    _ = Real.sqrt (Real.pi / c) := integral_gaussian c

/-- Exponentially small Gaussian tail bound outside `[-T, T]` for polynomial-weighted Fourier
integrands $(i t)^m e^{-t^2 / 2} e^{-i t x}$. -/
theorem norm_gaussian_hermite_tail_le (m : ℕ) {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    ‖(∫ t : ℝ, (Complex.I * (t : ℂ)) ^ m * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
          Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))) -
        ∫ t in (-T)..T, (Complex.I * (t : ℂ)) ^ m * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
          Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))‖ ≤
      (∫ t : ℝ, |t| ^ m * Real.exp (-(1 / 4) * t ^ 2)) * Real.exp (-T ^ 2 / 4) := by
  let g : ℝ → ℂ := fun t ↦ (Complex.I * (t : ℂ)) ^ m * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
    Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))
  have hg_int : Integrable g :=
    ((integrable_pow_mul_cexp_neg_half_sq m x).const_mul (Complex.I ^ m)).congr
      (Filter.Eventually.of_forall fun t ↦ by dsimp only [g]; rw [mul_pow]; ring)
  have hsub : (∫ t : ℝ, g t) - (∫ t in (-T)..T, g t) = ∫ t in (Set.Ioc (-T) T)ᶜ, g t := by
    rw [intervalIntegral.integral_of_le (by linarith),
      ← integral_add_compl measurableSet_Ioc hg_int]
    ring
  rw [hsub]
  have hdom_int : Integrable (fun t : ℝ ↦ |t| ^ m * Real.exp (-(1 / 4) * t ^ 2)) := by
    have h0 := (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
      (by linarith [Nat.cast_nonneg (α := ℝ) m] : (-1 : ℝ) < (m : ℝ))).norm
    exact h0.congr (Filter.Eventually.of_forall fun t ↦ by
      dsimp only
      rw [Real.rpow_natCast, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)])
  have hpt : ∀ t ∈ (Set.Ioc (-T) T)ᶜ,
      ‖g t‖ ≤ Real.exp (-T ^ 2 / 4) * (|t| ^ m * Real.exp (-(1 / 4) * t ^ 2)) := fun t ht ↦ by
    have hTabs : T ≤ |t| := by
      rw [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with ht1 | ht2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · exact (le_abs_self t).trans' ht2.le
    have hTsq : T ^ 2 ≤ t ^ 2 := by
      have h := pow_le_pow_left₀ hT hTabs 2
      rwa [sq_abs] at h
    have hexp : Real.exp (-t ^ 2 / 2) ≤ Real.exp (-T ^ 2 / 4) * Real.exp (-(1 / 4) * t ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hre : (-((t : ℂ) ^ 2 / 2)).re = -t ^ 2 / 2 := by
      rw [Complex.neg_re, ← Complex.ofReal_pow, show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl,
        ← Complex.ofReal_div, Complex.ofReal_re]
      ring
    have hnormg : ‖g t‖ = |t| ^ m * Real.exp (-t ^ 2 / 2) := by
      dsimp only [g]
      rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_exp, hre, Complex.norm_exp,
        show (-Complex.I * (t : ℂ) * (x : ℂ)).re = 0 by simp [Complex.mul_re],
        Real.exp_zero, mul_one]
    rw [hnormg]
    calc |t| ^ m * Real.exp (-t ^ 2 / 2)
        ≤ |t| ^ m * (Real.exp (-T ^ 2 / 4) * Real.exp (-(1 / 4) * t ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = Real.exp (-T ^ 2 / 4) * (|t| ^ m * Real.exp (-(1 / 4) * t ^ 2)) := by ring
  calc ‖∫ t in (Set.Ioc (-T) T)ᶜ, g t‖
      ≤ ∫ t in (Set.Ioc (-T) T)ᶜ, ‖g t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in (Set.Ioc (-T) T)ᶜ,
          Real.exp (-T ^ 2 / 4) * (|t| ^ m * Real.exp (-(1 / 4) * t ^ 2)) :=
        setIntegral_mono_on hg_int.norm.integrableOn (hdom_int.const_mul _).integrableOn
          measurableSet_Ioc.compl hpt
    _ ≤ ∫ t : ℝ, Real.exp (-T ^ 2 / 4) * (|t| ^ m * Real.exp (-(1 / 4) * t ^ 2)) :=
        setIntegral_le_integral (hdom_int.const_mul _)
          (Filter.Eventually.of_forall fun t ↦ by positivity)
    _ = (∫ t : ℝ, |t| ^ m * Real.exp (-(1 / 4) * t ^ 2)) * Real.exp (-T ^ 2 / 4) := by
        rw [integral_const_mul, mul_comm]

private lemma integrable_finsetSum_aux {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun t : ℝ ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Full-line Gaussian Fourier evaluation of the order-`r` KMS jet polynomial sum into
`kmsEdgeworthTerm`. -/
theorem kms_taylor_sum_fourier_eq_kmsEdgeworthTerm {φ W_inf : ℂ → ℂ} {w β : ℝ}
    (hw : 0 < w) (hφ2 : 0 < (iteratedDeriv 2 φ (β : ℂ)).re)
    (hW_im : (W_inf (β : ℂ)).im = 0) (r : ℕ) (k : ℤ) :
    (2 * (Real.pi : ℂ))⁻¹ *
        (((Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re * Real.sqrt w : ℝ) : ℂ)⁻¹ *
          ∫ t : ℝ,
            (∑ j ∈ Finset.range (r + 1),
              W_inf (β : ℂ) * Polynomial.aeval (Complex.I * (t : ℂ)) (kmsJetPoly φ W_inf β j) *
                ((w ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) ^ j) *
              Complex.exp (-((t : ℂ) ^ 2 / 2)) *
                Complex.exp (-Complex.I * (t : ℂ) * (kmsScaledCoord φ w β k : ℂ))) =
      ((kmsEdgeworthTerm φ W_inf w β r k : ℝ) : ℂ) := by
  let σ : ℝ := Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hφ2
  let s_w : ℝ := w ^ (-(1 / 2 : ℝ))
  let x_coord : ℝ := kmsScaledCoord φ w β k
  have hint_j : ∀ j ∈ Finset.range (r + 1), Integrable (fun t : ℝ ↦
      (W_inf (β : ℂ) * (s_w : ℂ) ^ j) *
        (Polynomial.aeval (Complex.I * (t : ℂ)) (kmsJetPoly φ W_inf β j) *
          Complex.exp (-((t : ℂ) ^ 2 / 2)) *
            Complex.exp (-Complex.I * (t : ℂ) * (x_coord : ℂ)))) := fun j _ ↦ by
    let P := kmsJetPoly φ W_inf β j
    have hP : (fun t : ℝ ↦ Polynomial.aeval (Complex.I * (t : ℂ)) P *
        Complex.exp (-((t : ℂ) ^ 2 / 2)) *
          Complex.exp (-Complex.I * (t : ℂ) * (x_coord : ℂ))) =
        fun t : ℝ ↦ ∑ m ∈ Finset.range (3 * j + 1),
          (((P.coeff m : ℝ) : ℂ) * Complex.I ^ m) *
            ((t : ℂ) ^ m * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
              Complex.exp (-Complex.I * (t : ℂ) * (x_coord : ℂ))) := by
      ext t
      have hpoly : P = ∑ m ∈ Finset.range (3 * j + 1), Polynomial.monomial m (P.coeff m) :=
        Polynomial.as_sum_range' P (3 * j + 1)
          (Nat.lt_succ_of_le (natDegree_kmsJetPoly_le φ W_inf β j))
      conv_lhs => rw [hpoly]
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_sum, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow]; ring
    refine Integrable.const_mul ?_ _
    change Integrable (fun t : ℝ ↦ Polynomial.aeval (Complex.I * (t : ℂ)) P *
      Complex.exp (-((t : ℂ) ^ 2 / 2)) *
        Complex.exp (-Complex.I * (t : ℂ) * (x_coord : ℂ))) volume
    rw [hP]
    exact integrable_finsetSum_aux _ fun m _ ↦
      (integrable_pow_mul_cexp_neg_half_sq m x_coord).const_mul _
  have hrew_sum : (fun t : ℝ ↦ (∑ j ∈ Finset.range (r + 1),
      W_inf (β : ℂ) * Polynomial.aeval (Complex.I * (t : ℂ)) (kmsJetPoly φ W_inf β j) *
        (s_w : ℂ) ^ j) *
      Complex.exp (-((t : ℂ) ^ 2 / 2)) * Complex.exp (-Complex.I * (t : ℂ) * (x_coord : ℂ))) =
      fun t : ℝ ↦ ∑ j ∈ Finset.range (r + 1), (W_inf (β : ℂ) * (s_w : ℂ) ^ j) *
        (Polynomial.aeval (Complex.I * (t : ℂ)) (kmsJetPoly φ W_inf β j) *
          Complex.exp (-((t : ℂ) ^ 2 / 2)) *
            Complex.exp (-Complex.I * (t : ℂ) * (x_coord : ℂ))) := by
    ext t; rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  change (2 * (Real.pi : ℂ))⁻¹ * (((σ * Real.sqrt w : ℝ) : ℂ)⁻¹ * _) = _
  rw [hrew_sum, MeasureTheory.integral_finsetSum _ hint_j]
  have hWβ_real : W_inf (β : ℂ) = ((W_inf (β : ℂ)).re : ℂ) :=
    Complex.ext rfl (by simp [hW_im])
  have hterm_eval : ∀ j ∈ Finset.range (r + 1),
      ∫ t : ℝ, (W_inf (β : ℂ) * (s_w : ℂ) ^ j) *
        (Polynomial.aeval (Complex.I * (t : ℂ)) (kmsJetPoly φ W_inf β j) *
          Complex.exp (-((t : ℂ) ^ 2 / 2)) *
            Complex.exp (-Complex.I * (t : ℂ) * (x_coord : ℂ))) =
      ((W_inf (β : ℂ)).re : ℂ) * (s_w : ℂ) ^ j * (Real.sqrt (2 * Real.pi) : ℂ) *
        (((kmsEdgeworthPoly φ W_inf β j).eval x_coord *
          Real.exp (-x_coord ^ 2 / 2) : ℝ) : ℂ) := fun j _ ↦ by
    rw [integral_const_mul]
    have hg := gaussian_fourier_kmsJetPoly φ W_inf β x_coord j
    have hsq_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hg' : ∫ t : ℝ, Polynomial.aeval (Complex.I * (t : ℂ)) (kmsJetPoly φ W_inf β j) *
        Complex.exp (-((t : ℂ) ^ 2 / 2)) *
          Complex.exp (-Complex.I * (t : ℂ) * (x_coord : ℂ)) =
        (Real.sqrt (2 * Real.pi) : ℂ) *
          (((kmsEdgeworthPoly φ W_inf β j).eval x_coord *
            Real.exp (-x_coord ^ 2 / 2) : ℝ) : ℂ) := by
      rw [← hg, ← mul_assoc, mul_inv_cancel₀ hsq_ne, one_mul]
    rw [hg', ← hWβ_real]; ring
  rw [Finset.sum_congr rfl hterm_eval, kmsEdgeworthTerm_def]
  dsimp only
  have hsw_pow : ∀ j : ℕ, s_w ^ j = (w ^ ((j : ℝ) / 2))⁻¹ := fun j ↦ by
    dsimp only [s_w]
    rw [← Real.rpow_natCast _ j, ← Real.rpow_mul hw.le, ← Real.rpow_neg hw.le]
    congr 1; ring
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
  have hsq2pi : (2 : ℝ) * Real.pi = Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) :=
    (Real.mul_self_sqrt (by positivity)).symm
  have hne_s2pi : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hne_σ : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
  have hne_sw : (Real.sqrt w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  simp_rw [show ∀ j : ℕ, (s_w : ℂ) ^ j = (((s_w ^ j : ℝ) : ℂ)) from fun j ↦ by push_cast; rfl,
    hsw_pow]
  dsimp only [σ, x_coord] at hne_σ ⊢
  push_cast
  rw [show (2 * (Real.pi : ℂ)) =
    (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) by exact_mod_cast hsq2pi]
  simp_rw [div_eq_mul_inv]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  field_simp [hne_s2pi, hne_σ, hne_sw]

private lemma continuous_finsetSum_aux {ι : Type*}
    (s : Finset ι) {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t : ℝ ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp_rw [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_one_add_abs_cube_pow_mul_gauss (r : ℕ) :
    Integrable (fun t : ℝ ↦ (1 + |t| ^ 3) ^ (r + 1) * Real.exp (-t ^ 2 / 2)) := by
  have hexpand : (fun t : ℝ ↦ (1 + |t| ^ 3) ^ (r + 1) * Real.exp (-t ^ 2 / 2)) =
      fun t : ℝ ↦ ∑ m ∈ Finset.range (r + 2),
        ((r + 1).choose m : ℝ) * (|t| ^ (3 * m) * Real.exp (-(1 / 2) * t ^ 2)) := by
    ext t; rw [add_comm 1, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [one_pow, mul_one, ← pow_mul, show -t ^ 2 / 2 = -(1 / 2) * t ^ 2 by ring]; ring
  rw [hexpand]
  refine integrable_finsetSum_aux _ fun m _ ↦ Integrable.const_mul ?_ _
  have h0 := (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    (by linarith [Nat.cast_nonneg (α := ℝ) (3 * m)] : (-1 : ℝ) < ((3 * m : ℕ) : ℝ))).norm
  exact h0.congr (Filter.Eventually.of_forall fun t ↦ by
    dsimp only
    rw [Real.rpow_natCast, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)])

/-- Quantitative saddle-point error bound on the central rescaled frequency window `[-u_n, u_n]`
(`u_n = w^{1/12} / (σ(β) √w)`), combining the complex Cauchy Taylor remainder on shrinking disks
with completion of the truncated Gaussian Fourier integrals to `ℝ`. -/
theorem kms_inner_saddle_integral_bound {φ W_inf : ℂ → ℂ}
    {β₁ β₂ η δ_s σ_min M₃ MW CP w_val β u_n ρ₀ CF : ℝ} (r : ℕ) (k : ℤ)
    (hη : 0 < η) (hβ_Ioo : β ∈ Set.Ioo β₁ β₂)
    (hφ_diff : DifferentiableOn ℂ φ (complexStrip β₁ β₂ η))
    (hW_diff : DifferentiableOn ℂ W_inf (complexStrip β₁ β₂ η))
    (hφ_real : ∀ x ∈ Set.Ioo β₁ β₂, (φ (x : ℂ)).im = 0)
    (hW_real : ∀ x ∈ Set.Ioo β₁ β₂, (W_inf (x : ℂ)).im = 0)
    (hφ2_pos : 0 < (iteratedDeriv 2 φ (β : ℂ)).re) (hW_ne : W_inf (β : ℂ) ≠ 0)
    (hδs_pos : 0 < δ_s) (hσ_min_pos : 0 < σ_min) (hMW_pos : 0 < MW) (hCP_pos : 0 < CP)
    (hσ_ge : σ_min ≤ Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re)
    (hmem_S_ball : ∀ v : ℂ, ‖v‖ ≤ δ_s → (β : ℂ) + v ∈ complexStrip β₁ β₂ η)
    (hh_bd : ∀ v : ℂ, ‖v‖ ≤ δ_s → ‖cubicTaylorRemainder φ β v‖ ≤ M₃)
    (hMW_bd : ∀ v : ℂ, ‖v‖ ≤ δ_s → ‖W_inf ((β : ℂ) + v)‖ ≤ MW)
    (hCP_bd : ∀ j ∈ Finset.range (r + 1), ∀ m ∈ Finset.range (3 * j + 1),
      |(W_inf (β : ℂ)).re * (kmsJetPoly φ W_inf β j).coeff m| ≤ CP)
    (hw_ge1 : 1 ≤ w_val)
    (hu_n : u_n = w_val ^ (1 / 12 : ℝ) /
      (Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re * Real.sqrt w_val))
    (hρ₀ : ρ₀ = σ_min * (δ_s / 2))
    (hCF : CF = MW * Real.exp (ρ₀ * M₃ / σ_min ^ 3))
    (hs_le_R : w_val ^ (-(1 / 2 : ℝ)) ≤ ρ₀ / (4 * w_val ^ (1 / 4 : ℝ))) :
    ‖(∫ u in (-u_n)..u_n,
        W_inf ((β : ℂ) + Complex.I * (u : ℂ)) *
          Complex.exp ((w_val : ℂ) * (φ ((β : ℂ) + Complex.I * (u : ℂ)) - φ (β : ℂ)) -
            Complex.I * (k : ℂ) * (u : ℂ))) -
      (2 * (Real.pi : ℂ)) * ((kmsEdgeworthTerm φ W_inf w_val β r k : ℝ) : ℂ)‖ ≤
      (σ_min * Real.sqrt w_val)⁻¹ *
        (2 * CF * ρ₀⁻¹ ^ (r + 1) * (w_val ^ (-(1 / 2 : ℝ))) ^ (r + 1) *
          ∫ t : ℝ, (1 + |t| ^ 3) ^ (r + 1) * Real.exp (-t ^ 2 / 2)) +
      (σ_min * Real.sqrt w_val)⁻¹ *
        (∑ j ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (3 * j + 1),
          CP * ∫ t : ℝ, |t| ^ m * Real.exp (-(1 / 4) * t ^ 2)) *
        Real.exp (-(1 / 4) * w_val ^ (1 / 6 : ℝ)) := by
  let σ_β : ℝ := Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re
  have hw_pos : 0 < w_val := lt_of_lt_of_le zero_lt_one hw_ge1
  have hσ_pos : 0 < σ_β := Real.sqrt_pos.mpr hφ2_pos
  have hρ₀_pos : 0 < ρ₀ := by rw [hρ₀]; positivity
  have hCF_pos : 0 < CF := by rw [hCF]; positivity
  let T_n : ℝ := w_val ^ (1 / 12 : ℝ)
  have hTn_pos : 0 < T_n := Real.rpow_pos_of_pos hw_pos _
  have hu_n_eq : u_n = T_n / (σ_β * Real.sqrt w_val) := hu_n
  let s_n : ℝ := w_val ^ (-(1 / 2 : ℝ))
  have hsn_eq : s_n = (Real.sqrt w_val)⁻¹ := by
    dsimp only [s_n]; rw [Real.sqrt_eq_rpow, Real.rpow_neg hw_pos.le]
  let x_coord : ℝ := kmsScaledCoord φ w_val β k
  let Ig_inf : ℝ → ℂ := fun u ↦ W_inf ((β : ℂ) + Complex.I * (u : ℂ)) *
    Complex.exp ((w_val : ℂ) * (φ ((β : ℂ) + Complex.I * (u : ℂ)) - φ (β : ℂ)) -
      Complex.I * (k : ℂ) * (u : ℂ))
  let F_saddle : ℝ → ℂ → ℂ := fun t wc ↦
    W_inf ((β : ℂ) + (Complex.I * (t : ℂ)) * wc / (σ_β : ℂ)) *
      Complex.exp (((Complex.I * (t : ℂ)) ^ 3 * wc / (σ_β : ℂ) ^ 3) *
        cubicTaylorRemainder φ β ((Complex.I * (t : ℂ)) * wc / (σ_β : ℂ)))
  let P_sum : ℝ → ℂ := fun t ↦ ∑ j ∈ Finset.range (r + 1),
    W_inf (β : ℂ) * Polynomial.aeval (Complex.I * (t : ℂ)) (kmsJetPoly φ W_inf β j) * (s_n : ℂ) ^ j
  let J_approx : ℂ := ((σ_β * Real.sqrt w_val : ℝ) : ℂ)⁻¹ *
    ∫ t : ℝ, P_sum t * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
      Complex.exp (-Complex.I * (t : ℂ) * (x_coord : ℂ))
  have hJ_eq : J_approx =
      (2 * (Real.pi : ℂ)) * ((kmsEdgeworthTerm φ W_inf w_val β r k : ℝ) : ℂ) := by
    have h := kms_taylor_sum_fourier_eq_kmsEdgeworthTerm hw_pos hφ2_pos (hW_real β hβ_Ioo) r k
    have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    calc J_approx = (2 * (Real.pi : ℂ)) * ((2 * (Real.pi : ℂ))⁻¹ * J_approx) := by
          rw [← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul]
      _ = (2 * (Real.pi : ℂ)) * ((kmsEdgeworthTerm φ W_inf w_val β r k : ℝ) : ℂ) := by
          rw [← h]
  have hIg_eq_Fsaddle : ∀ t ∈ Set.Icc (-T_n) T_n,
      Ig_inf ((σ_β * Real.sqrt w_val)⁻¹ * t) =
        F_saddle t (s_n : ℂ) * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
          Complex.exp (-Complex.I * (t : ℂ) * (x_coord : ℂ)) := fun t ht ↦ by
    let sc : ℝ := (σ_β * Real.sqrt w_val)⁻¹
    have habs_t : |t| ≤ T_n := abs_le.mpr ht
    have h1t3_le : 1 + |t| ^ 3 ≤ 2 * w_val ^ (1 / 4 : ℝ) := by
      have ht3 : |t| ^ 3 ≤ w_val ^ (1 / 4 : ℝ) := by
        calc |t| ^ 3 ≤ T_n ^ 3 := pow_le_pow_left₀ (abs_nonneg t) habs_t 3
          _ = w_val ^ (1 / 4 : ℝ) := by
              dsimp only [T_n]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hw_pos.le]
              congr 1; norm_num
      linarith [Real.one_le_rpow hw_ge1 (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have ht_le_1t3 : |t| ≤ 1 + |t| ^ 3 := by
      rcases le_or_gt |t| 1 with hle | hgt
      · linarith [pow_nonneg (abs_nonneg t) 3]
      · linarith [pow_one |t| ▸ pow_le_pow_right₀ hgt.le (by omega : 1 ≤ 3)]
    have hu_δs : ‖Complex.I * ((sc * t : ℝ) : ℂ)‖ ≤ δ_s := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : 0 < sc)]
      have hsc_s : sc = s_n / σ_β := by rw [hsn_eq]; dsimp only [sc]; ring
      rw [hsc_s, div_mul_eq_mul_div, mul_comm]
      have hs_le : s_n ≤ ρ₀ / (2 * (1 + |t| ^ 3)) :=
        hs_le_R.trans (div_le_div_of_nonneg_left hρ₀_pos.le (by positivity) (by linarith))
      calc |t| * s_n / σ_β
          ≤ (1 + |t| ^ 3) * (ρ₀ / (2 * (1 + |t| ^ 3))) / σ_min :=
            div_le_div₀ (by positivity)
              (mul_le_mul ht_le_1t3 hs_le (by dsimp only [s_n]; positivity) (by positivity))
              hσ_min_pos hσ_ge
        _ = δ_s / 4 := by
            rw [hρ₀]
            field_simp [(by positivity : (1 : ℝ) + |t| ^ 3 ≠ 0), hσ_min_pos.ne']; ring
        _ ≤ δ_s := by linarith
    have htay :=
      sub_taylor2_eq_cube_mul_cubicTaylorRemainder hη hβ_Ioo hφ_diff (hmem_S_ball _ hu_δs)
    have hd1_im : (deriv φ (β : ℂ)).im = 0 := by
      simpa only [iteratedDeriv_one] using
        iteratedDeriv_im_eq_zero_of_real_on hη hφ_diff hφ_real 1 β hβ_Ioo
    have hd2_im : (iteratedDeriv 2 φ (β : ℂ)).im = 0 :=
      iteratedDeriv_im_eq_zero_of_real_on hη hφ_diff hφ_real 2 β hβ_Ioo
    have hd2_re : (iteratedDeriv 2 φ (β : ℂ)).re = σ_β ^ 2 := (Real.sq_sqrt hφ2_pos.le).symm
    have hd1_eq : deriv φ (β : ℂ) = ((deriv φ (β : ℂ)).re : ℂ) :=
      Complex.ext rfl (by simp [hd1_im])
    have hd2_eq : iteratedDeriv 2 φ (β : ℂ) = ((σ_β ^ 2 : ℝ) : ℂ) :=
      Complex.ext (by rw [hd2_re, Complex.ofReal_re]) (by rw [hd2_im, Complex.ofReal_im])
    have h1 : (σ_β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
    have h2 : (Real.sqrt w_val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hw_ne : (w_val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
    have hsw2 : (Real.sqrt w_val : ℂ) ^ 2 = (w_val : ℂ) := by exact_mod_cast Real.sq_sqrt hw_pos.le
    have harg_eq : (Complex.I * (t : ℂ)) * (s_n : ℂ) / (σ_β : ℂ) =
        Complex.I * ((sc * t : ℝ) : ℂ) := by
      rw [hsn_eq]; dsimp only [sc]; push_cast; field_simp [h1, h2]
    have hcub_arg : (Complex.I * (t : ℂ)) ^ 3 * (s_n : ℂ) / (σ_β : ℂ) ^ 3 =
        (w_val : ℂ) * (Complex.I * ((sc * t : ℝ) : ℂ)) ^ 3 := by
      rw [← harg_eq, div_pow]
      have hsn2 : (w_val : ℂ) * (s_n : ℂ) ^ 2 = 1 := by
        rw [hsn_eq, Complex.ofReal_inv, inv_pow, hsw2, mul_inv_cancel₀ hw_ne]
      calc (Complex.I * (t : ℂ)) ^ 3 * (s_n : ℂ) / (σ_β : ℂ) ^ 3
          = 1 * ((Complex.I * (t : ℂ)) ^ 3 * (s_n : ℂ) / (σ_β : ℂ) ^ 3) := (one_mul _).symm
        _ = ((w_val : ℂ) * (s_n : ℂ) ^ 2) *
              ((Complex.I * (t : ℂ)) ^ 3 * (s_n : ℂ) / (σ_β : ℂ) ^ 3) := by rw [hsn2]
        _ = (w_val : ℂ) * (((Complex.I * (t : ℂ)) * (s_n : ℂ)) ^ 3 / (σ_β : ℂ) ^ 3) := by ring
    dsimp only [Ig_inf, F_saddle, sc] at harg_eq hcub_arg ⊢
    rw [harg_eq, hcub_arg]
    have hexp_rhs : ∀ (W A B C : ℂ),
        W * Complex.exp A * Complex.exp B * Complex.exp C = W * Complex.exp (A + B + C) :=
      fun W A B C ↦ by rw [mul_assoc W, mul_assoc W, ← Complex.exp_add, ← Complex.exp_add]
    rw [hexp_rhs]
    congr 2
    have hlin : φ ((β : ℂ) + Complex.I * (((σ_β * Real.sqrt w_val)⁻¹ * t : ℝ) : ℂ)) - φ (β : ℂ) =
        deriv φ (β : ℂ) * (Complex.I * (((σ_β * Real.sqrt w_val)⁻¹ * t : ℝ) : ℂ)) +
          (iteratedDeriv 2 φ (β : ℂ) / 2) *
            (Complex.I * (((σ_β * Real.sqrt w_val)⁻¹ * t : ℝ) : ℂ)) ^ 2 +
          (Complex.I * (((σ_β * Real.sqrt w_val)⁻¹ * t : ℝ) : ℂ)) ^ 3 *
            cubicTaylorRemainder φ β
              (Complex.I * (((σ_β * Real.sqrt w_val)⁻¹ * t : ℝ) : ℂ)) := by
      dsimp only [sc] at htay; linear_combination htay
    rw [hlin, hd1_eq, hd2_eq]
    dsimp only [x_coord, kmsScaledCoord, σ_β] at h1 ⊢
    push_cast; simp only [mul_pow, Complex.I_sq, ← hsw2]; field_simp [h1, h2]; ring
  have hcauchy_pt : ∀ t ∈ Set.Icc (-T_n) T_n,
      ‖F_saddle t (s_n : ℂ) - P_sum t‖ ≤
        2 * CF * ρ₀⁻¹ ^ (r + 1) * (1 + |t| ^ 3) ^ (r + 1) * s_n ^ (r + 1) := fun t ht ↦ by
    let Rt : ℝ := ρ₀ / (1 + |t| ^ 3)
    have hRt_pos : 0 < Rt := by positivity
    have habs_t : |t| ≤ T_n := abs_le.mpr ht
    have ht_le_1t3 : |t| ≤ 1 + |t| ^ 3 := by
      rcases le_or_gt |t| 1 with hle | hgt
      · linarith [pow_nonneg (abs_nonneg t) 3]
      · linarith [pow_one |t| ▸ pow_le_pow_right₀ hgt.le (by omega : 1 ≤ 3)]
    have h1t3_le : 1 + |t| ^ 3 ≤ 2 * w_val ^ (1 / 4 : ℝ) := by
      have ht3 : |t| ^ 3 ≤ w_val ^ (1 / 4 : ℝ) := by
        calc |t| ^ 3 ≤ T_n ^ 3 := pow_le_pow_left₀ (abs_nonneg t) habs_t 3
          _ = w_val ^ (1 / 4 : ℝ) := by
              dsimp only [T_n]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hw_pos.le]
              congr 1; norm_num
      linarith [Real.one_le_rpow hw_ge1 (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hsn_pos : 0 < s_n := by dsimp only [s_n]; positivity
    have hsn_le_Rt : ‖(s_n : ℂ)‖ ≤ Rt / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsn_pos]
      calc s_n ≤ ρ₀ / (4 * w_val ^ (1 / 4 : ℝ)) := hs_le_R
        _ ≤ ρ₀ / (2 * (1 + |t| ^ 3)) :=
            div_le_div_of_nonneg_left hρ₀_pos.le (by positivity) (by linarith)
        _ = Rt / 2 := by
            dsimp only [Rt]; field_simp [(by positivity : (1 : ℝ) + |t| ^ 3 ≠ 0)]
    have hw_in_ball : ∀ wc ∈ Metric.closedBall (0 : ℂ) Rt,
        ‖(Complex.I * (t : ℂ)) * wc / (σ_β : ℂ)‖ ≤ δ_s := fun wc hwc ↦ by
      have hwc_le : ‖wc‖ ≤ Rt := by simpa using hwc
      rw [norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ_pos]
      calc |t| * ‖wc‖ / σ_β
          ≤ (1 + |t| ^ 3) * Rt / σ_min :=
            div_le_div₀ (by positivity)
              (mul_le_mul ht_le_1t3 hwc_le (norm_nonneg _) (by positivity)) hσ_min_pos hσ_ge
        _ = ρ₀ / σ_min := by dsimp only [Rt]; field_simp [(by positivity : (1 : ℝ) + |t| ^ 3 ≠ 0)]
        _ = δ_s / 2 := by rw [hρ₀]; field_simp [hσ_min_pos.ne']
        _ ≤ δ_s := by linarith
    have hF_diff : DifferentiableOn ℂ (F_saddle t) (Metric.closedBall 0 Rt) := by
      intro wc hwc
      let lin : ℂ → ℂ := fun y ↦ (Complex.I * (t : ℂ)) * y / (σ_β : ℂ)
      have hlin_d : DifferentiableAt ℂ lin wc := by fun_prop
      have hmem_wc : (β : ℂ) + lin wc ∈ complexStrip β₁ β₂ η := hmem_S_ball _ (hw_in_ball wc hwc)
      have hS_op : IsOpen (complexStrip β₁ β₂ η) := isOpen_complexStrip β₁ β₂ η
      have hU_op : IsOpen {u : ℂ | (β : ℂ) + u ∈ complexStrip β₁ β₂ η} :=
        (continuous_const.add continuous_id).isOpen_preimage _ hS_op
      have h1 : DifferentiableAt ℂ (fun y ↦ W_inf ((β : ℂ) + lin y)) wc :=
        (hW_diff.differentiableAt (hS_op.mem_nhds hmem_wc)).comp wc (hlin_d.const_add (β : ℂ))
      have h2 : DifferentiableAt ℂ (fun y ↦
          (((Complex.I * (t : ℂ)) ^ 3 / (σ_β : ℂ) ^ 3) * y) *
            cubicTaylorRemainder φ β (lin y)) wc :=
        (differentiableAt_id.const_mul _).mul
          (((differentiableOn_cubicTaylorRemainder hη hβ_Ioo hφ_diff).differentiableAt
            (hU_op.mem_nhds hmem_wc)).comp wc hlin_d)
      exact ((h1.mul h2.cexp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
        simp only [Pi.mul_apply]; dsimp only [F_saddle, lin]; ring_nf)).differentiableWithinAt
    have hF_bd : ∀ wc ∈ Metric.sphere (0 : ℂ) Rt, ‖F_saddle t wc‖ ≤ CF := fun wc hwc ↦ by
      have harg_le := hw_in_ball wc (Metric.sphere_subset_closedBall hwc)
      have hwc_norm : ‖wc‖ = Rt := by simpa using hwc
      dsimp only [F_saddle]; rw [norm_mul, Complex.norm_exp, hCF]
      have hexp_b : (((Complex.I * (t : ℂ)) ^ 3 * wc / (σ_β : ℂ) ^ 3) *
          cubicTaylorRemainder φ β ((Complex.I * (t : ℂ)) * wc / (σ_β : ℂ))).re ≤
          ρ₀ * M₃ / σ_min ^ 3 := by
        calc (((Complex.I * (t : ℂ)) ^ 3 * wc / (σ_β : ℂ) ^ 3) *
              cubicTaylorRemainder φ β ((Complex.I * (t : ℂ)) * wc / (σ_β : ℂ))).re
            ≤ ‖((Complex.I * (t : ℂ)) ^ 3 * wc / (σ_β : ℂ) ^ 3) *
                cubicTaylorRemainder φ β ((Complex.I * (t : ℂ)) * wc / (σ_β : ℂ))‖ :=
              Complex.re_le_norm _
          _ = (|t| ^ 3 * Rt / σ_β ^ 3) *
              ‖cubicTaylorRemainder φ β ((Complex.I * (t : ℂ)) * wc / (σ_β : ℂ))‖ := by
              rw [norm_mul, norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
                Complex.norm_real, Real.norm_eq_abs, hwc_norm, norm_pow, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos hσ_pos]
          _ ≤ (ρ₀ / σ_min ^ 3) * M₃ := by
              have ht3Rt : |t| ^ 3 * Rt ≤ ρ₀ := by
                dsimp only [Rt]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
                nlinarith [hρ₀_pos]
              exact mul_le_mul (div_le_div₀ hρ₀_pos.le ht3Rt (by positivity)
                (pow_le_pow_left₀ hσ_min_pos.le hσ_ge 3)) (hh_bd _ harg_le)
                (norm_nonneg _) (by positivity)
          _ = ρ₀ * M₃ / σ_min ^ 3 := by ring
      exact mul_le_mul (hMW_bd _ harg_le) (Real.exp_le_exp.mpr hexp_b) (by positivity) hMW_pos.le
    have hjet_eq : ∑ j ∈ Finset.range (r + 1),
        ((Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j (F_saddle t) 0) * (s_n : ℂ) ^ j = P_sum t := by
      dsimp only [P_sum, F_saddle]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [iteratedDeriv_mul_cexp_cubicTaylorRemainder_eq_kmsJetPoly hη hβ_Ioo hφ_diff hW_diff
        hφ_real hW_real hφ2_pos hW_ne j (Complex.I * (t : ℂ))]
    have hcau := norm_sub_taylor_sum_le_of_differentiableOn_closedBall hRt_pos
      hF_diff hF_bd hsn_le_Rt r
    rw [hjet_eq] at hcau
    have hrhs_eq : 2 * CF * (‖(s_n : ℂ)‖ / Rt) ^ (r + 1) =
        2 * CF * ρ₀⁻¹ ^ (r + 1) * (1 + |t| ^ 3) ^ (r + 1) * s_n ^ (r + 1) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsn_pos]
      dsimp only [Rt]; rw [div_div_eq_mul_div, div_eq_mul_inv, mul_pow, mul_pow]; ring
    rwa [hrhs_eq] at hcau
  have hIg_inf_cont : ContinuousOn Ig_inf (Set.Icc (-u_n) u_n) := by
    have hmap_S : ∀ u ∈ Set.Icc (-u_n) u_n, (β : ℂ) + Complex.I * (u : ℂ) ∈
        complexStrip β₁ β₂ η := fun u hu ↦ by
      apply hmem_S_ball
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hu_le : |u| ≤ u_n := abs_le.mpr hu
      have h3 : T_n ≤ 2 * w_val ^ (1 / 4 : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le hw_ge1 (by norm_num : (1 / 12 : ℝ) ≤ 1 / 4)
        dsimp only [T_n]; linarith [Real.rpow_pos_of_pos hw_pos (1 / 4 : ℝ)]
      calc |u| ≤ u_n := hu_le
        _ = T_n * s_n / σ_β := by rw [hu_n_eq, hsn_eq]; ring
        _ ≤ (2 * w_val ^ (1 / 4 : ℝ)) * (ρ₀ / (4 * w_val ^ (1 / 4 : ℝ))) / σ_min :=
            div_le_div₀ (by positivity)
              (mul_le_mul h3 hs_le_R (by dsimp only [s_n]; positivity) (by positivity))
              hσ_min_pos hσ_ge
        _ = δ_s / 4 := by
            rw [hρ₀]
            field_simp [(Real.rpow_pos_of_pos hw_pos (1 / 4 : ℝ)).ne', hσ_min_pos.ne']
        _ ≤ δ_s := by linarith
    dsimp only [Ig_inf]
    have hlin : Continuous fun u : ℝ ↦ (β : ℂ) + Complex.I * (u : ℂ) := by fun_prop
    exact (hW_diff.continuousOn.comp hlin.continuousOn hmap_S).mul
      (Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul ((hφ_diff.continuousOn.comp hlin.continuousOn hmap_S).sub
          continuousOn_const)).sub (Continuous.continuousOn (by fun_prop))))
  have hun_pos : 0 < u_n := by rw [hu_n_eq]; positivity
  have hsub_t : ∫ u in (-u_n)..u_n, Ig_inf u =
      ((σ_β * Real.sqrt w_val : ℝ) : ℂ)⁻¹ *
        ∫ t in (-T_n)..T_n, F_saddle t (s_n : ℂ) *
          Complex.exp (-((t : ℂ) ^ 2 / 2)) *
            Complex.exp (-Complex.I * (t : ℂ) * (x_coord : ℂ)) := by
    let sc : ℝ := (σ_β * Real.sqrt w_val)⁻¹
    have hmul := intervalIntegral.integral_comp_mul_left (a := -T_n) (b := T_n) (f := Ig_inf)
      (inv_ne_zero (by positivity) : sc ≠ 0)
    have ha_eq : sc * (-T_n) = -u_n := by rw [hu_n_eq]; dsimp only [sc]; ring
    have hb_eq : sc * T_n = u_n := by rw [hu_n_eq]; dsimp only [sc]; ring
    rw [ha_eq, hb_eq, show sc⁻¹ = σ_β * Real.sqrt w_val from inv_inv _, Complex.real_smul] at hmul
    have h1 : ∫ u in (-u_n)..u_n, Ig_inf u =
        ((σ_β * Real.sqrt w_val : ℝ) : ℂ)⁻¹ *
          ∫ t in (-T_n)..T_n, Ig_inf ((σ_β * Real.sqrt w_val)⁻¹ * t) := by
      rw [hmul, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)),
        one_mul]
    rw [h1]
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact hIg_eq_Fsaddle t ht
  have hFsaddle_prod_cont : ContinuousOn (fun t : ℝ ↦
      F_saddle t (s_n : ℂ) * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
        Complex.exp (-Complex.I * (t : ℂ) * (x_coord : ℂ))) (Set.Icc (-T_n) T_n) := by
    refine ContinuousOn.congr (f := fun t : ℝ ↦ Ig_inf ((σ_β * Real.sqrt w_val)⁻¹ * t)) ?_
      (fun t ht ↦ (hIg_eq_Fsaddle t ht).symm)
    refine hIg_inf_cont.comp (Continuous.continuousOn (by fun_prop)) fun t ht ↦ ?_
    have habs : |(σ_β * Real.sqrt w_val)⁻¹ * t| ≤ u_n := by
      rw [abs_mul, abs_of_pos (by positivity)]
      calc (σ_β * Real.sqrt w_val)⁻¹ * |t|
          ≤ (σ_β * Real.sqrt w_val)⁻¹ * T_n :=
            mul_le_mul_of_nonneg_left (abs_le.mpr ht) (by positivity)
        _ = u_n := by rw [hu_n_eq]; ring
    exact abs_le.mp habs
  let J_trunc : ℂ := ((σ_β * Real.sqrt w_val : ℝ) : ℂ)⁻¹ *
    ∫ t in (-T_n)..T_n, P_sum t * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
      Complex.exp (-Complex.I * (t : ℂ) * (x_coord : ℂ))
  have hcauchy_int_err : ‖(∫ u in (-u_n)..u_n, Ig_inf u) - J_trunc‖ ≤
      (σ_min * Real.sqrt w_val)⁻¹ * (2 * CF * ρ₀⁻¹ ^ (r + 1) * s_n ^ (r + 1) *
        ∫ t : ℝ, (1 + |t| ^ 3) ^ (r + 1) * Real.exp (-t ^ 2 / 2)) := by
    rw [hsub_t]; dsimp only [J_trunc]
    have hP_cont : Continuous P_sum := by
      dsimp only [P_sum]
      refine continuous_finsetSum_aux _ fun j _ ↦
        (continuous_const.mul ?_).mul continuous_const
      let P := kmsJetPoly φ W_inf β j
      have hpoly : (fun t : ℝ ↦ Polynomial.aeval (Complex.I * (t : ℂ)) P) =
          fun t : ℝ ↦ ∑ m ∈ Finset.range (P.natDegree + 1),
            ((P.coeff m : ℝ) : ℂ) * (Complex.I * (t : ℂ)) ^ m := by
        ext t; conv_lhs => rw [Polynomial.as_sum_range P]
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_sum, map_mul, map_pow,
          Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap]
      rw [hpoly]; fun_prop
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ F_saddle t (s_n : ℂ) *
        Complex.exp (-((t : ℂ) ^ 2 / 2)) *
          Complex.exp (-Complex.I * (t : ℂ) * (x_coord : ℂ))) volume (-T_n) T_n :=
      (hFsaddle_prod_cont.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ P_sum t *
        Complex.exp (-((t : ℂ) ^ 2 / 2)) *
          Complex.exp (-Complex.I * (t : ℂ) * (x_coord : ℂ))) volume (-T_n) T_n :=
      Continuous.intervalIntegrable ((hP_cont.mul (by fun_prop)).mul (by fun_prop)) (-T_n) T_n
    rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hi2, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < σ_β * Real.sqrt w_val)]
    have hinv_le : (σ_β * Real.sqrt w_val)⁻¹ ≤ (σ_min * Real.sqrt w_val)⁻¹ :=
      inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hσ_ge (Real.sqrt_nonneg _))
    have hI_rem_int := integrable_one_add_abs_cube_pow_mul_gauss r
    have hint_le : ‖∫ t in (-T_n)..T_n,
        (F_saddle t (s_n : ℂ) * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
          Complex.exp (-Complex.I * (t : ℂ) * (x_coord : ℂ)) -
        P_sum t * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
          Complex.exp (-Complex.I * (t : ℂ) * (x_coord : ℂ)))‖ ≤
        2 * CF * ρ₀⁻¹ ^ (r + 1) * s_n ^ (r + 1) *
          ∫ t : ℝ, (1 + |t| ^ 3) ^ (r + 1) * Real.exp (-t ^ 2 / 2) := by
      have hpt : ∀ t ∈ Set.Icc (-T_n) T_n,
          ‖F_saddle t (s_n : ℂ) * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
              Complex.exp (-Complex.I * (t : ℂ) * (x_coord : ℂ)) -
            P_sum t * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
              Complex.exp (-Complex.I * (t : ℂ) * (x_coord : ℂ))‖ ≤
            (2 * CF * ρ₀⁻¹ ^ (r + 1) * s_n ^ (r + 1)) *
              ((1 + |t| ^ 3) ^ (r + 1) * Real.exp (-t ^ 2 / 2)) := fun t ht ↦ by
        have hre_t2 : (-((t : ℂ) ^ 2 / 2)).re = -t ^ 2 / 2 := by
          rw [Complex.neg_re, ← Complex.ofReal_pow, show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl,
            ← Complex.ofReal_div, Complex.ofReal_re]
          ring
        have hre_ix : (-Complex.I * (t : ℂ) * (x_coord : ℂ)).re = 0 := by simp [Complex.mul_re]
        rw [← sub_mul, ← sub_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
          hre_t2, hre_ix, Real.exp_zero, mul_one]
        calc ‖F_saddle t (s_n : ℂ) - P_sum t‖ * Real.exp (-t ^ 2 / 2)
            ≤ (2 * CF * ρ₀⁻¹ ^ (r + 1) * (1 + |t| ^ 3) ^ (r + 1) * s_n ^ (r + 1)) *
                Real.exp (-t ^ 2 / 2) :=
              mul_le_mul_of_nonneg_right (hcauchy_pt t ht) (Real.exp_pos _).le
          _ = (2 * CF * ρ₀⁻¹ ^ (r + 1) * s_n ^ (r + 1)) *
                ((1 + |t| ^ 3) ^ (r + 1) * Real.exp (-t ^ 2 / 2)) := by ring
      calc ‖∫ t in (-T_n)..T_n, _‖
          ≤ ∫ t in (-T_n)..T_n, ‖F_saddle t (s_n : ℂ) * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
              Complex.exp (-Complex.I * (t : ℂ) * (x_coord : ℂ)) -
            P_sum t * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
              Complex.exp (-Complex.I * (t : ℂ) * (x_coord : ℂ))‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ t in (-T_n)..T_n, (2 * CF * ρ₀⁻¹ ^ (r + 1) * s_n ^ (r + 1)) *
              ((1 + |t| ^ 3) ^ (r + 1) * Real.exp (-t ^ 2 / 2)) :=
            intervalIntegral.integral_mono_on (by linarith) (hi1.sub hi2).norm
              ((hI_rem_int.const_mul _).intervalIntegrable) hpt
        _ = (2 * CF * ρ₀⁻¹ ^ (r + 1) * s_n ^ (r + 1)) *
              ∫ t in Set.Ioc (-T_n) T_n, (1 + |t| ^ 3) ^ (r + 1) * Real.exp (-t ^ 2 / 2) := by
            rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_of_le (by linarith)]
        _ ≤ 2 * CF * ρ₀⁻¹ ^ (r + 1) * s_n ^ (r + 1) *
              ∫ t : ℝ, (1 + |t| ^ 3) ^ (r + 1) * Real.exp (-t ^ 2 / 2) := by
            have hsn_nn : 0 ≤ s_n := by dsimp only [s_n]; positivity
            exact mul_le_mul_of_nonneg_left
              (setIntegral_le_integral hI_rem_int
                (Filter.Eventually.of_forall fun t ↦ by positivity))
              (by positivity)
    exact mul_le_mul hinv_le hint_le (norm_nonneg _) (by positivity)
  have hgtail_err : ‖J_trunc - J_approx‖ ≤
      (σ_min * Real.sqrt w_val)⁻¹ *
        (∑ j ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (3 * j + 1),
          CP * ∫ t : ℝ, |t| ^ m * Real.exp (-(1 / 4) * t ^ 2)) *
        Real.exp (-(1 / 4) * w_val ^ (1 / 6 : ℝ)) := by
    dsimp only [J_trunc, J_approx]
    rw [← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < σ_β * Real.sqrt w_val), norm_sub_rev]
    have hinv_le : (σ_β * Real.sqrt w_val)⁻¹ ≤ (σ_min * Real.sqrt w_val)⁻¹ :=
      inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hσ_ge (Real.sqrt_nonneg _))
    have hexp_P : ∀ t : ℝ, P_sum t * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
        Complex.exp (-Complex.I * (t : ℂ) * (x_coord : ℂ)) =
        ∑ j ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (3 * j + 1),
          (W_inf (β : ℂ) * ((kmsJetPoly φ W_inf β j).coeff m : ℂ) * (s_n : ℂ) ^ j) *
            ((Complex.I * (t : ℂ)) ^ m * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
              Complex.exp (-Complex.I * (t : ℂ) * (x_coord : ℂ))) := fun t ↦ by
      dsimp only [P_sum]; rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      let P := kmsJetPoly φ W_inf β j
      have hpoly : Polynomial.aeval (Complex.I * (t : ℂ)) P =
          ∑ m ∈ Finset.range (3 * j + 1), ((P.coeff m : ℝ) : ℂ) * (Complex.I * (t : ℂ)) ^ m := by
        conv_lhs => rw [Polynomial.as_sum_range' P (3 * j + 1)
          (Nat.lt_succ_of_le (natDegree_kmsJetPoly_le φ W_inf β j))]
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_sum, map_mul, map_pow,
          Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap]
      rw [hpoly, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    simp_rw [hexp_P]
    have hint_jm : ∀ (j m : ℕ), Integrable (fun t : ℝ ↦
        (W_inf (β : ℂ) * ((kmsJetPoly φ W_inf β j).coeff m : ℂ) * (s_n : ℂ) ^ j) *
          ((Complex.I * (t : ℂ)) ^ m * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
            Complex.exp (-Complex.I * (t : ℂ) * (x_coord : ℂ)))) := fun j m ↦
      (((integrable_pow_mul_cexp_neg_half_sq m x_coord).const_mul (Complex.I ^ m)).congr
        (Filter.Eventually.of_forall fun t ↦ by dsimp only; rw [mul_pow]; ring)).const_mul _
    have hi_sum_j : ∀ j ∈ Finset.range (r + 1), IntervalIntegrable (fun t : ℝ ↦
        ∑ m ∈ Finset.range (3 * j + 1),
          (W_inf (β : ℂ) * ((kmsJetPoly φ W_inf β j).coeff m : ℂ) * (s_n : ℂ) ^ j) *
            ((Complex.I * (t : ℂ)) ^ m * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
              Complex.exp (-Complex.I * (t : ℂ) * (x_coord : ℂ)))) volume (-T_n) T_n :=
      fun j _ ↦ (integrable_finsetSum_aux _ fun m _ ↦ hint_jm j m).intervalIntegrable
    rw [MeasureTheory.integral_finsetSum _ (fun j _ ↦
          integrable_finsetSum_aux _ fun m _ ↦ hint_jm j m),
      intervalIntegral.integral_finsetSum hi_sum_j,
      ← Finset.sum_sub_distrib]
    let C_gtail : ℝ := ∑ j ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (3 * j + 1),
      CP * ∫ t : ℝ, |t| ^ m * Real.exp (-(1 / 4) * t ^ 2)
    have hCg_nn : 0 ≤ C_gtail := Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg hCP_pos.le (integral_nonneg fun t ↦ by positivity)
    have hsum_bd : ‖∑ j ∈ Finset.range (r + 1),
        ((∫ t : ℝ, ∑ m ∈ Finset.range (3 * j + 1),
            (W_inf (β : ℂ) * ((kmsJetPoly φ W_inf β j).coeff m : ℂ) * (s_n : ℂ) ^ j) *
              ((Complex.I * (t : ℂ)) ^ m * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
                Complex.exp (-Complex.I * (t : ℂ) * (x_coord : ℂ)))) -
          ∫ t in (-T_n)..T_n, ∑ m ∈ Finset.range (3 * j + 1),
            (W_inf (β : ℂ) * ((kmsJetPoly φ W_inf β j).coeff m : ℂ) * (s_n : ℂ) ^ j) *
              ((Complex.I * (t : ℂ)) ^ m * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
                Complex.exp (-Complex.I * (t : ℂ) * (x_coord : ℂ))))‖ ≤
        C_gtail * Real.exp (-T_n ^ 2 / 4) := by
      refine (norm_sum_le _ _).trans ?_
      dsimp only [C_gtail]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [MeasureTheory.integral_finsetSum _ (fun m _ ↦ hint_jm j m),
        intervalIntegral.integral_finsetSum
          (fun m _ ↦ (hint_jm j m).intervalIntegrable),
        ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
      rw [integral_const_mul, intervalIntegral.integral_const_mul, ← mul_sub, norm_mul]
      have hWβ_real : W_inf (β : ℂ) = ((W_inf (β : ℂ)).re : ℂ) :=
        Complex.ext rfl (by simp [hW_real β hβ_Ioo])
      have hsn_le1 : |s_n| ^ j ≤ 1 := by
        refine pow_le_one₀ (abs_nonneg _) ?_
        dsimp only [s_n]; rw [abs_of_pos (by positivity), Real.rpow_neg hw_pos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hw_ge1 (by norm_num))
      have hcoef_le : ‖W_inf (β : ℂ) * ((kmsJetPoly φ W_inf β j).coeff m : ℂ) *
          (s_n : ℂ) ^ j‖ ≤ CP := by
        rw [hWβ_real, ← Complex.ofReal_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) hsn_le1).trans (hCP_bd j hj m hm)
      calc ‖W_inf (β : ℂ) * ((kmsJetPoly φ W_inf β j).coeff m : ℂ) * (s_n : ℂ) ^ j‖ * _
          ≤ CP * ((∫ t : ℝ, |t| ^ m * Real.exp (-(1 / 4) * t ^ 2)) *
              Real.exp (-T_n ^ 2 / 4)) :=
            mul_le_mul hcoef_le (norm_gaussian_hermite_tail_le m hTn_pos.le x_coord)
              (norm_nonneg _) hCP_pos.le
        _ = CP * (∫ t : ℝ, |t| ^ m * Real.exp (-(1 / 4) * t ^ 2)) *
              Real.exp (-T_n ^ 2 / 4) := by ring
    have hTn_sq : -T_n ^ 2 / 4 = -(1 / 4) * w_val ^ (1 / 6 : ℝ) := by
      dsimp only [T_n]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hw_pos.le]; ring_nf
    rw [hTn_sq] at hsum_bd
    calc (σ_β * Real.sqrt w_val)⁻¹ * _
        ≤ (σ_min * Real.sqrt w_val)⁻¹ * (C_gtail * Real.exp (-(1 / 4) * w_val ^ (1 / 6 : ℝ))) :=
          mul_le_mul hinv_le hsum_bd (norm_nonneg _) (by positivity)
      _ = (σ_min * Real.sqrt w_val)⁻¹ * C_gtail *
            Real.exp (-(1 / 4) * w_val ^ (1 / 6 : ℝ)) := by ring
  rw [← hJ_eq]
  calc ‖(∫ u in (-u_n)..u_n, Ig_inf u) - J_approx‖
      = ‖((∫ u in (-u_n)..u_n, Ig_inf u) - J_trunc) + (J_trunc - J_approx)‖ := by
        congr 1; ring
    _ ≤ ‖(∫ u in (-u_n)..u_n, Ig_inf u) - J_trunc‖ + ‖J_trunc - J_approx‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hcauchy_int_err hgtail_err

end ProbabilityTheory
