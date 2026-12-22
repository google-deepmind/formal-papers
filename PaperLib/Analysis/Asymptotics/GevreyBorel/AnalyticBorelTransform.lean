module

public import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelDisc

import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Analytic Borel Transform and Direction 2 of the Nevanlinna--Sokal Theorem

Constructs `Asymptotics.borelVerticalDeriv` and `Asymptotics.analyticBorelTransform` for a
holomorphic function with a uniform Gevrey-$1$ asymptotic expansion on
`Asymptotics.borelDisc θ R`, and proves Direction 2 of the Nevanlinna--Sokal theorem under
standard Lean axioms.

## Main declarations

- `Asymptotics.borelVerticalDeriv`, `Asymptotics.borelVerticalDeriv_apply`,
  `Asymptotics.borelVerticalDeriv_def`, `Asymptotics.borelVerticalDeriv_rotate`: vertical Borel
  derivative integrals and rotation covariance.
- `Asymptotics.analyticBorelTransform`, `Asymptotics.analyticBorelTransform_apply`,
  `Asymptotics.analyticBorelTransform_def`, `Asymptotics.analyticBorelTransform_rotate`: explicit
  analytic Borel transform in direction $\theta$ and diameter $R$.
- `Asymptotics.norm_coeff_le_of_hasUniformGevrey1On_borelDisc`,
  `Asymptotics.norm_borelVerticalDeriv_le`, `Asymptotics.borelVerticalDeriv_zero_at_zero`,
  `Asymptotics.continuous_borelVerticalDeriv`, `Asymptotics.hasDerivAt_borelVerticalDeriv`:
  coefficient growth, vertical derivative norm estimates, vanishing at $t_0 = 0$, continuity, and
  ray differentiation.
- `Asymptotics.differentiableOn_analyticBorelTransform`,
  `Asymptotics.norm_analyticBorelTransform_le`, `Asymptotics.hasSum_analyticBorelTransform`,
  `Asymptotics.eq_add_laplaceTransformDir_analyticBorelTransform`,
  `Asymptotics.exists_borelTransform_of_hasUniformGevrey1On_borelDisc`,
  `Asymptotics.exists_borelTransform_of_hasUniformGevrey1On_laplaceHalfPlane`,
  `Asymptotics.differentiableOn_analyticBorelTransform_param`: holomorphy on ray tubes,
  exponential growth, power series representation at $0$, Laplace recovery, existential theorem,
  and parametric holomorphy.

## References

* G. N. Watson, *A theory of asymptotic series*, Philos. Trans. R. Soc. Lond. Ser. A **211**
  (1912), DOI `10.1098/rsta.1912.0007`.
* A. D. Sokal, *An improvement of Watson's theorem on Borel summability*, J. Math. Phys. **21**
  (1980), DOI `10.1063/1.524408`.
* B. L. J. Braaksma, *Multisummability and Stokes multipliers of linear meromorphic differential
  equations*, J. Differential Equations **92** (1991), DOI `10.1016/0022-0396(91)90063-f`.
* W. Balser, *From Divergent Power Series to Analytic Functions*, Springer, 1994,
  DOI `10.1007/bfb0073564`.
* O. Costin, *Asymptotics and Borel Summability*, Chapman & Hall/CRC, 2008,
  DOI `10.1201/9781420070323`.
-/

public section
open Filter Finset MeasureTheory Metric Set Real
open scoped Topology BigOperators Interval

namespace Asymptotics

private abbrev HasGevrey1Bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (θ R C M : ℝ)
    (f : ℂ → E) (c : ℕ → E) : Prop := ∀ n : ℕ, ∀ z ∈ borelDisc θ R,
  ‖f z - ∑ k ∈ Finset.range n, z ^ k • c k‖ ≤ C * M ^ n * (n.factorial : ℝ) * ‖z‖ ^ n

private noncomputable abbrev eI (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

private noncomputable abbrev eNegI (θ : ℝ) : ℂ := Complex.exp (-((θ : ℂ) * Complex.I))

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The $n$-th vertical Borel derivative integral along $\mathrm{Re}\,u = \sigma$ in direction
$\theta$ evaluated at ray coordinate $t_0 \in \mathbb{R}$. -/
noncomputable def borelVerticalDeriv (θ σ : ℝ) (f : ℂ → E) (c : ℕ → E) (n : ℕ) (t₀ : ℝ) : E :=
  c (n + 1) + (Complex.exp (-((n + 1 : ℂ) * (θ : ℂ) * Complex.I)) / (2 * Real.pi : ℂ)) •
    ∫ s : ℝ, Complex.exp ((t₀ : ℂ) * ((σ : ℂ) + (s : ℂ) * Complex.I)) • (((σ : ℂ) + (s : ℂ) *
      Complex.I) ^ n • (f (Complex.exp ((θ : ℂ) * Complex.I) / ((σ : ℂ) + (s : ℂ) * Complex.I)) -
      ∑ k ∈ Finset.range (n + 2), (Complex.exp ((θ : ℂ) * Complex.I) /
      ((σ : ℂ) + (s : ℂ) * Complex.I)) ^ k • c k))

/-- Evaluation formula for `borelVerticalDeriv`. -/
@[simp, grind =] lemma borelVerticalDeriv_apply (θ σ : ℝ) (f : ℂ → E) (c : ℕ → E) (n : ℕ)
    (t₀ : ℝ) : borelVerticalDeriv θ σ f c n t₀ = c (n + 1) + (Complex.exp (-((n + 1 : ℂ) *
      (θ : ℂ) * Complex.I)) / (2 * Real.pi : ℂ)) • ∫ s : ℝ, Complex.exp ((t₀ : ℂ) *
      ((σ : ℂ) + (s : ℂ) * Complex.I)) • (((σ : ℂ) + (s : ℂ) * Complex.I) ^ n •
      (f (Complex.exp ((θ : ℂ) * Complex.I) / ((σ : ℂ) + (s : ℂ) * Complex.I)) - ∑ k ∈
      Finset.range (n + 2), (Complex.exp ((θ : ℂ) * Complex.I) /
      ((σ : ℂ) + (s : ℂ) * Complex.I)) ^ k • c k)) := by rfl

/-- Definitional unfolding of `borelVerticalDeriv`. -/
lemma borelVerticalDeriv_def : borelVerticalDeriv (E := E) = fun (θ σ : ℝ) (f : ℂ → E)
      (c : ℕ → E) (n : ℕ) (t₀ : ℝ) ↦ c (n + 1) + (Complex.exp (-((n + 1 : ℂ) * (θ : ℂ) *
      Complex.I)) / (2 * Real.pi : ℂ)) • ∫ s : ℝ, Complex.exp ((t₀ : ℂ) * ((σ : ℂ) + (s : ℂ) *
      Complex.I)) • (((σ : ℂ) + (s : ℂ) * Complex.I) ^ n • (f (Complex.exp ((θ : ℂ) * Complex.I) /
      ((σ : ℂ) + (s : ℂ) * Complex.I)) - ∑ k ∈ Finset.range (n + 2), (Complex.exp ((θ : ℂ) *
      Complex.I) / ((σ : ℂ) + (s : ℂ) * Complex.I)) ^ k • c k)) := by rfl

/-- The explicit analytic Borel transform in direction $\theta$ and diameter $R > 0$, defined by
expanding around $t_0(\xi) = \max(\mathrm{Re}(e^{-i\theta}\xi), 0)$. -/
noncomputable def analyticBorelTransform (θ R : ℝ) (f : ℂ → E) (c : ℕ → E) (ξ : ℂ) : E :=
  ∑' n : ℕ, (((ξ - ((max ((Complex.exp (-((θ : ℂ) * Complex.I)) * ξ).re) 0 : ℝ) : ℂ) *
    Complex.exp ((θ : ℂ) * Complex.I)) ^ n / (n.factorial : ℂ)) • borelVerticalDeriv θ (2 / R) f
    c n (max ((Complex.exp (-((θ : ℂ) * Complex.I)) * ξ).re) 0))

/-- Evaluation formula for `analyticBorelTransform`. -/
@[simp, grind =] lemma analyticBorelTransform_apply (θ R : ℝ) (f : ℂ → E) (c : ℕ → E) (ξ : ℂ) :
    analyticBorelTransform θ R f c ξ = ∑' n : ℕ, (((ξ - ((max ((Complex.exp (-((θ : ℂ) *
      Complex.I)) * ξ).re) 0 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n / (n.factorial :
      ℂ)) • borelVerticalDeriv θ (2 / R) f c n (max ((Complex.exp (-((θ : ℂ) * Complex.I)) *
      ξ).re) 0)) := by rfl

/-- Definitional unfolding of `analyticBorelTransform`. -/
lemma analyticBorelTransform_def : analyticBorelTransform (E := E) = fun (θ R : ℝ) (f : ℂ → E)
      (c : ℕ → E) (ξ : ℂ) ↦ ∑' n : ℕ, (((ξ - ((max ((Complex.exp (-((θ : ℂ) * Complex.I)) *
      ξ).re) 0 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n / (n.factorial : ℂ)) •
      borelVerticalDeriv θ (2 / R) f c n (max ((Complex.exp (-((θ : ℂ) * Complex.I)) *
      ξ).re) 0)) := by rfl

/-- Rotation covariance of `borelVerticalDeriv`, reducing direction $\theta$ to direction $0$. -/
lemma borelVerticalDeriv_rotate (θ σ : ℝ) (f : ℂ → E) (c : ℕ → E) (n : ℕ) (t₀ : ℝ) :
    borelVerticalDeriv θ σ f c n t₀ = (Complex.exp ((θ : ℂ) * Complex.I) ^ (n + 1))⁻¹ •
      borelVerticalDeriv 0 σ (fun w ↦ f (Complex.exp ((θ : ℂ) * Complex.I) * w))
        (fun k ↦ (Complex.exp ((θ : ℂ) * Complex.I)) ^ k • c k) n t₀ := by
  rw [borelVerticalDeriv_apply, borelVerticalDeriv_apply, smul_add, smul_smul, smul_smul,
    show Complex.exp (-((n + 1 : ℂ) * (θ : ℂ) * Complex.I)) = (eI θ ^ (n + 1))⁻¹ by
      rw [← Complex.exp_natCast_mul, ← Complex.exp_neg]; congr 1; push_cast; ring,
    inv_mul_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)), one_smul]
  simp only [Complex.ofReal_zero, zero_mul, mul_zero, neg_zero, Complex.exp_zero, one_div]
  rw [div_eq_mul_inv, mul_comm ((eI θ ^ (n + 1))⁻¹)]; congr 2
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only; rw [div_eq_mul_inv]; congr 3
  exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, mul_pow, mul_comm (_ ^ k)]

private lemma norm_cexp_neg_mul_I (θ : ℝ) : ‖eNegI θ‖ = 1 := by
  simpa using Complex.norm_exp_ofReal_mul_I (-θ)

private lemma cexp_mul_I_mul_neg (θ : ℝ) : eI θ * eNegI θ = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private lemma borelTerm_rotate (θ σ : ℝ) (f : ℂ → E) (c : ℕ → E) (n : ℕ) (t₀ : ℝ) (ξ : ℂ) :
    ((ξ - (t₀ : ℂ) * eI θ) ^ n / (n.factorial : ℂ)) • borelVerticalDeriv θ σ f c n t₀ =
      eNegI θ • ((((eNegI θ * ξ) - (t₀ : ℂ)) ^ n / (n.factorial : ℂ)) •
        borelVerticalDeriv 0 σ (fun w ↦ f (eI θ * w)) (fun k ↦ eI θ ^ k • c k) n t₀) := by
  rw [borelVerticalDeriv_rotate, smul_smul, smul_smul]; congr 1
  rw [show ξ - (t₀ : ℂ) * eI θ = eI θ * (eNegI θ * ξ - (t₀ : ℂ)) by
    rw [mul_sub, ← mul_assoc, cexp_mul_I_mul_neg, one_mul, mul_comm (eI θ)], mul_pow, pow_succ',
    mul_inv]; dsimp [eI, eNegI]; rw [Complex.exp_neg]; field_simp [Complex.exp_ne_zero _]

/-- Rotation covariance of `analyticBorelTransform`, reducing direction $\theta$ to $0$. -/
lemma analyticBorelTransform_rotate (θ R : ℝ) (f : ℂ → E) (c : ℕ → E) (ξ : ℂ) :
    analyticBorelTransform θ R f c ξ = Complex.exp (-((θ : ℂ) * Complex.I)) •
      analyticBorelTransform 0 R (fun w ↦ f (Complex.exp ((θ : ℂ) * Complex.I) * w))
        (fun k ↦ (Complex.exp ((θ : ℂ) * Complex.I)) ^ k • c k)
        (Complex.exp (-((θ : ℂ) * Complex.I)) * ξ) := by
  rw [analyticBorelTransform_apply, analyticBorelTransform_apply, ← tsum_const_smul'' _]
  refine tsum_congr fun n ↦ ?_; simpa [Complex.exp_zero, one_mul, mul_one] using
    borelTerm_rotate θ (2 / R) f c n (max (Complex.exp (-((θ : ℂ) * Complex.I)) * ξ).re 0) ξ

end Definitions

section VerticalDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma norm_sq_add_mul_I (σ s : ℝ) : ‖(σ : ℂ) + (s : ℂ) * Complex.I‖ ^ 2 = s ^ 2 + σ ^ 2 :=
  by rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

private lemma borelDisc_ofReal_mul_exp_mem {θ R b : ℝ} (hR : 0 < R) (hb : 0 < b)
    (hb_le : b ≤ R / 2) (k : ℕ) : ((b / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
      Complex.exp ((θ : ℂ) * Complex.I) ∈ borelDisc θ R := ofReal_mul_exp_mem_borelDisc
  (div_pos hb (Nat.cast_pos.mpr (Nat.succ_pos k))) ((div_le_self hb.le (Nat.one_le_cast.mpr
    (Nat.succ_pos k))).trans_lt (hb_le.trans_lt (half_lt_self hR)))

/-- Gevrey-$1$ coefficient bound implied by a uniform Gevrey-$1$ asymptotic expansion on
`borelDisc θ R` ($R > 0$): $\|c_k\| \le 2 C M^k k!$. -/
theorem norm_coeff_le_of_hasUniformGevrey1On_borelDisc {θ R C M : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hM : 0 < M) {f : ℂ → E} {c : ℕ → E}
    (hf_gev : ∀ n : ℕ, ∀ z ∈ borelDisc θ R,
      ‖f z - ∑ k ∈ Finset.range n, z ^ k • c k‖ ≤ C * M ^ n * (n.factorial : ℝ) * ‖z‖ ^ n)
    (k : ℕ) : ‖c k‖ ≤ 2 * C * M ^ k * (k.factorial : ℝ) := by
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  let r := min (R / 2) (1 / M) / ((k + 1 : ℕ) : ℝ); let z := (r : ℂ) * eI θ
  have hr : 0 < r := div_pos (lt_min (half_pos hR) (one_div_pos.mpr hM)) hk1
  have hz_mem := borelDisc_ofReal_mul_exp_mem (θ := θ) hR
    (lt_min (half_pos hR) (one_div_pos.mpr hM)) (min_le_left _ _) k
  have hz_norm : ‖z‖ = r := by simp [z, Real.norm_of_nonneg hr.le]
  have hbd_sum : ‖c k‖ * r ^ k ≤ C * M ^ k * (k.factorial : ℝ) * r ^ k + C * M ^ (k + 1) *
      ((k + 1).factorial : ℝ) * r ^ (k + 1) := by
    rw [← show ‖z ^ k • c k‖ = ‖c k‖ * r ^ k by rw [norm_smul, norm_pow, hz_norm, mul_comm],
      show z ^ k • c k = (f z - ∑ j ∈ Finset.range k, z ^ j • c j) -
        (f z - ∑ j ∈ Finset.range (k + 1), z ^ j • c j) by rw [Finset.sum_range_succ]; abel]
    exact (norm_sub_le _ _).trans (by
      simpa [hz_norm] using add_le_add (hf_gev k z hz_mem) (hf_gev (k + 1) z hz_mem))
  have hnext : C * M ^ (k + 1) * ((k + 1).factorial : ℝ) * r ^ (k + 1) ≤ C * M ^ k *
      (k.factorial : ℝ) * r ^ k := by
    have hMr : M * (((k + 1 : ℕ) : ℝ) * r) ≤ 1 := by
      rw [show ((k + 1 : ℕ) : ℝ) * r = min (R / 2) (1 / M) by dsimp [r]; field_simp [hk1.ne'] ]
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le).trans_eq
        (mul_one_div_cancel hM.ne')
    rw [pow_succ M, pow_succ r, Nat.factorial_succ, Nat.cast_mul]
    exact le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_left hMr
      (by positivity)).trans_eq (mul_one _))
  exact le_of_mul_le_mul_right ((by linarith : ‖c k‖ * r ^ k ≤ 2 * (C * M ^ k *
    (k.factorial : ℝ) * r ^ k)).trans_eq (by ring)) (pow_pos hr k)

private lemma integrable_and_integral_inv_sq_add {σ : ℝ} (hσ : 0 < σ) : Integrable (fun s : ℝ ↦
    (s ^ 2 + σ ^ 2)⁻¹) volume ∧ ∫ s : ℝ, (s ^ 2 + σ ^ 2)⁻¹ = Real.pi / σ := by
  rw [show (fun s : ℝ ↦ (s ^ 2 + σ ^ 2)⁻¹) = fun s : ℝ ↦ (σ ^ 2)⁻¹ * (1 + (σ⁻¹ * s) ^ 2)⁻¹ by
    ext s; rw [show s ^ 2 + σ ^ 2 = σ ^ 2 * (1 + (σ⁻¹ * s) ^ 2) by
      field_simp [hσ.ne']; ring, mul_inv] ]
  refine ⟨(integrable_inv_one_add_mul_sq (inv_ne_zero hσ.ne')).const_mul _, ?_⟩
  rw [integral_const_mul, integral_univ_inv_one_add_mul_sq σ⁻¹, abs_inv, abs_of_pos hσ]
  field_simp [hσ.ne']

private lemma add_mul_I_ne_zero {σ : ℝ} (hσ : 0 < σ) (s : ℝ) :
    (σ : ℂ) + (s : ℂ) * Complex.I ≠ 0 := fun h0 ↦ hσ.ne' (by simpa using congrArg Complex.re h0)

private lemma mem_borelDisc_zero_inv_of_re_gt {R : ℝ} (hR : 0 < R) {u : ℂ} (hu : 1 / R < u.re) :
    u ≠ 0 ∧ u⁻¹ ∈ borelDisc 0 R :=
  have hu0 : u ≠ 0 := fun h0 ↦ (one_div_pos.mpr hR).not_gt (by simpa [h0] using hu)
  ⟨hu0, mem_borelDisc_iff.mpr ⟨inv_ne_zero hu0, by simpa [one_div] using hu⟩⟩

private lemma isInHalfPlaneHardy_shift_of_norm_le_div_sq {σ K : ℝ} (hσ : 0 < σ) (hK : 0 ≤ K)
    {H : ℂ → E} (hH_diff : ∀ u : ℂ, σ ≤ u.re → DifferentiableAt ℂ H u)
    (hH_norm : ∀ u : ℂ, σ ≤ u.re → ‖H u‖ ≤ K / ‖u‖ ^ 2) :
    Complex.IsInHalfPlaneHardy (fun z : ℂ ↦ H ((σ : ℂ) + z)) ∧
      Complex.IsInHalfPlaneHardy (fun z : ℂ ↦ (1 - z) • H ((σ : ℂ) + z)) := by
  let δ := min σ 1; have hδ : 0 < δ := lt_min hσ zero_lt_one; let C₀ := 2 * K / δ ^ 2
  have hbd : ∀ z ∈ Complex.closedRightHalfPlane, ‖H ((σ : ℂ) + z)‖ ≤ C₀ / (1 + ‖z‖) ^ 2 := by
    intro z hz; have hz0 : 0 ≤ z.re := Complex.mem_closedRightHalfPlane_iff.mp hz
    have hsq : δ ^ 2 / 2 * (1 + ‖z‖) ^ 2 ≤ ‖(σ : ℂ) + z‖ ^ 2 := by
      have h2 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.add_re, Complex.ofReal_re,
        Complex.add_im, Complex.ofReal_im]
      nlinarith [sq_nonneg (1 - ‖z‖), show (0 : ℝ) < δ ^ 2 by positivity,
        pow_le_pow_left₀ hδ.le (min_le_left σ 1) 2, mul_nonneg hσ.le hz0,
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le (min_le_right σ 1) 2) (sq_nonneg ‖z‖)]
    exact (hH_norm _ (by simp [hz0])).trans ((div_le_div_of_nonneg_left hK (by positivity)
      hsq).trans_eq (by dsimp [C₀]; field_simp [hδ.ne']))
  have hd : ∀ z ∈ Complex.closedRightHalfPlane, DifferentiableAt ℂ (fun w ↦ H ((σ : ℂ) + w)) z :=
    fun z hz ↦ (hH_diff _ (by simp [Complex.mem_closedRightHalfPlane_iff.mp hz])).comp z
      (differentiableAt_id.const_add (σ : ℂ))
  have hc₁ : ContinuousOn (fun z ↦ H ((σ : ℂ) + z)) Complex.closedRightHalfPlane := fun z hz ↦
    (hd z hz).continuousAt.continuousWithinAt
  have hd₁ : DifferentiableOn ℂ (fun z ↦ H ((σ : ℂ) + z)) Complex.openRightHalfPlane := fun z hz ↦
    (hd z (Complex.openRightHalfPlane_subset_closedRightHalfPlane hz)).differentiableWithinAt
  refine ⟨Complex.isInHalfPlaneHardy_of_norm_le_div hc₁ hd₁ ⟨C₀, fun z hz ↦ (hbd z hz).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [norm_nonneg z]))⟩,
    Complex.isInHalfPlaneHardy_of_norm_le_div ((continuousOn_const.sub continuousOn_id).smul hc₁)
      (((differentiableOn_const 1).sub differentiableOn_id).smul hd₁) ⟨C₀, fun z hz ↦ by
        rw [norm_smul, le_div_iff₀ (by positivity)]
        calc ‖1 - z‖ * ‖H ((σ : ℂ) + z)‖ * (1 + ‖z‖)
            ≤ (1 + ‖z‖) * (C₀ / (1 + ‖z‖) ^ 2) * (1 + ‖z‖) := mul_le_mul_of_nonneg_right
              (mul_le_mul ((norm_sub_le (1 : ℂ) z).trans (by simp)) (hbd z hz) (norm_nonneg _)
                (by positivity)) (by positivity)
          _ = C₀ := by field_simp [show 1 + ‖z‖ ≠ 0 by positivity]⟩⟩

private lemma integral_vert_eq_zero_of_norm_le_div_sq [CompleteSpace E] {σ K : ℝ}
    (hσ : 0 < σ) (hK : 0 ≤ K) {H : ℂ → E} (hH_diff : ∀ u : ℂ, σ ≤ u.re → DifferentiableAt ℂ H u)
    (hH_norm : ∀ u : ℂ, σ ≤ u.re → ‖H u‖ ≤ K / ‖u‖ ^ 2) :
    ∫ s : ℝ, H ((σ : ℂ) + (s : ℂ) * Complex.I) = 0 := by
  have h0 := Complex.integral_inv_star_sub_smul_imagAxisMeasure
    (isInHalfPlaneHardy_shift_of_norm_le_div_sq hσ hK hH_diff hH_norm).2 (lam := -1)
    (by simp [Complex.mem_openLeftHalfPlane_iff])
  rw [Complex.integral_imagAxisMeasure_eq, show -star (-1 : ℂ) = 1 by simp, sub_self, zero_smul,
    show (fun ω : ℝ ↦ (star (Complex.I * (ω : ℂ) - (-1 : ℂ)))⁻¹ • ((1 - Complex.I * (ω : ℂ)) •
      H ((σ : ℂ) + Complex.I * (ω : ℂ)))) = fun ω : ℝ ↦ H ((σ : ℂ) + (ω : ℂ) * Complex.I) from
      funext fun ω ↦ by rw [show star (Complex.I * (ω : ℂ) - (-1 : ℂ)) = 1 - Complex.I * (ω : ℂ)
        by simp [sub_eq_add_neg, add_comm], smul_smul, inv_mul_cancel₀ fun h ↦ one_ne_zero
        (α := ℝ) (by simpa using congrArg Complex.re h), one_smul, mul_comm] ] at h0
  exact (smul_eq_zero.mp h0).resolve_left (inv_ne_zero (by positivity))

private lemma integral_vert_sub_inv_smul_of_norm_le_div_sq [CompleteSpace E] {σ K : ℝ} {u₀ : ℂ}
    (hσ : 0 < σ) (hσ_lt : σ < u₀.re) (hK : 0 ≤ K) {H : ℂ → E}
    (hH_diff : ∀ u : ℂ, σ ≤ u.re → DifferentiableAt ℂ H u)
    (hH_norm : ∀ u : ℂ, σ ≤ u.re → ‖H u‖ ≤ K / ‖u‖ ^ 2) :
    ∫ s : ℝ, (u₀ - ((σ : ℂ) + (s : ℂ) * Complex.I))⁻¹ • H ((σ : ℂ) + (s : ℂ) * Complex.I) =
      (2 * (Real.pi : ℂ)) • H u₀ := by
  have h1 := Complex.integral_inv_sub_imagAxisMeasure_eq
    (isInHalfPlaneHardy_shift_of_norm_le_div_sq hσ hK hH_diff hH_norm).1 (s₀ := u₀ - (σ : ℂ))
    (by simp [Complex.mem_openRightHalfPlane_iff, hσ_lt])
  rw [show (fun ω : ℝ ↦ (Complex.I * (ω : ℂ) - (u₀ - (σ : ℂ)))⁻¹ • H ((σ : ℂ) + Complex.I *
      (ω : ℂ))) = fun ω : ℝ ↦ -((u₀ - ((σ : ℂ) + (ω : ℂ) * Complex.I))⁻¹ • H ((σ : ℂ) +
      (ω : ℂ) * Complex.I)) from funext fun ω ↦ by rw [mul_comm Complex.I,
        show (ω : ℂ) * Complex.I - (u₀ - (σ : ℂ)) = -(u₀ - ((σ : ℂ) + (ω : ℂ) * Complex.I)) by
          ring, inv_neg, neg_smul], MeasureTheory.integral_neg, add_sub_cancel, neg_smul, neg_inj,
    ← Complex.coe_smul] at h1; simpa using h1

private lemma integral_univ_cexp_sub_one_div_sq {t σ : ℝ} (ht : 0 < t) (hσ : 0 < σ) :
    ∫ s : ℝ, (Complex.exp ((t : ℂ) * ((σ : ℂ) + (s : ℂ) * Complex.I)) - 1) /
      ((σ : ℂ) + (s : ℂ) * Complex.I) ^ 2 = 2 * (Real.pi : ℂ) * (t : ℂ) := by
  let ψ : ℂ → ℂ := dslope (fun w : ℂ ↦ Complex.exp ((t : ℂ) * w)) 0
  have hψ_diff : Differentiable ℂ ψ := fun w ↦ ((((differentiable_const (t : ℂ)).mul
    differentiable_id).cexp.differentiableOn.analyticOnNhd isOpen_univ).dslope 0 w
    trivial).differentiableAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hψ_diff.continuous.continuousOn
  have hF_hardy : Complex.IsInHalfPlaneHardy (fun z ↦ ψ ((σ : ℂ) - z)) :=
    Complex.isInHalfPlaneHardy_of_norm_le_div (hψ_diff.continuous.comp
      (continuous_const.sub continuous_id)).continuousOn (hψ_diff.comp
        ((differentiable_const _).sub differentiable_id)).differentiableOn
      ⟨(Real.exp (t * σ) + 1 + max B 0) * (2 + σ), fun z hz ↦ by
        set w : ℂ := (σ : ℂ) - z
        have hψ_max : ‖ψ w‖ * max ‖w‖ 1 ≤ Real.exp (t * σ) + 1 + max B 0 := by
          rcases le_or_gt ‖w‖ 1 with hw1 | hw1
          · rw [max_eq_right hw1, mul_one]
            linarith [hB w (by simpa using hw1), le_max_left B 0, Real.exp_pos (t * σ)]
          · have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw1)
            rw [max_eq_left hw1.le]; dsimp [ψ]; rw [dslope_of_ne _ hw0, slope_def_field, sub_zero,
              mul_zero, Complex.exp_zero, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw0)]
            have hnum : ‖Complex.exp ((t : ℂ) * w) - 1‖ ≤ Real.exp (t * σ) + 1 := by
              refine (norm_sub_le _ _).trans ?_; rw [Complex.norm_exp, norm_one]; gcongr
              have hwre : w.re ≤ σ := by simp [w, Complex.mem_closedRightHalfPlane_iff.mp hz]
              simpa [w] using mul_le_mul_of_nonneg_left hwre ht.le
            linarith [le_max_right B 0]
        rw [le_div_iff₀ (by positivity)]; have hz_w : ‖z‖ ≤ σ + ‖w‖ := by
          simpa [w, Complex.norm_real, abs_of_pos hσ] using norm_sub_le (σ : ℂ) w
        nlinarith [mul_le_mul_of_nonneg_left (show 1 + ‖z‖ ≤ (2 + σ) * max ‖w‖ 1 by
          nlinarith [le_max_right ‖w‖ 1, le_max_left ‖w‖ 1]) (norm_nonneg (ψ w))]⟩
  have h1 := Complex.integral_inv_sub_imagAxisMeasure_eq hF_hardy (s₀ := (σ : ℂ))
    (by simpa [Complex.mem_openRightHalfPlane_iff] using hσ)
  rw [← MeasureTheory.integral_neg_eq_self, show (fun s : ℝ ↦ (Complex.I * ((-s : ℝ) : ℂ) -
      (σ : ℂ))⁻¹ • ψ ((σ : ℂ) - Complex.I * ((-s : ℝ) : ℂ))) = fun s : ℝ ↦ -((Complex.exp
      ((t : ℂ) * ((σ : ℂ) + (s : ℂ) * Complex.I)) - 1) / ((σ : ℂ) + (s : ℂ) * Complex.I) ^ 2)
      from funext fun s ↦ by set u : ℂ := (σ : ℂ) + (s : ℂ) * Complex.I; dsimp [ψ]
                             rw [show Complex.I * ((-s : ℝ) : ℂ) - (σ : ℂ) = -u by
                                 dsimp [u]; push_cast; ring,
                               show (σ : ℂ) - Complex.I * ((-s : ℝ) : ℂ) = u by
                                 dsimp [u]; push_cast; ring,
                               dslope_of_ne _ (add_mul_I_ne_zero hσ s), slope_def_field]
                             simp only [sub_zero, mul_zero, Complex.exp_zero, inv_neg]
                             rw [neg_mul, neg_inj, inv_mul_eq_div, div_div, sq],
    MeasureTheory.integral_neg, show ψ ((σ : ℂ) - (σ : ℂ)) = (t : ℂ) by
      dsimp [ψ]; rw [sub_self, dslope_same]
      exact (((hasDerivAt_id (0 : ℂ)).const_mul (t : ℂ)).cexp.congr_deriv (by simp)).deriv,
    neg_smul, neg_inj, Algebra.smul_def, Complex.coe_algebraMap] at h1
  simpa [mul_assoc] using h1

private lemma rotate_to_zero_setup {θ R C M : ℝ} {f : ℂ → E} {c : ℕ → E}
    (hf_diff : DifferentiableOn ℂ f (borelDisc θ R)) (hf_gev : HasGevrey1Bound θ R C M f c) :
    DifferentiableOn ℂ (fun w ↦ f (Complex.exp ((θ : ℂ) * Complex.I) * w)) (borelDisc 0 R) ∧
      HasGevrey1Bound 0 R C M (fun w ↦ f (Complex.exp ((θ : ℂ) * Complex.I) * w))
        (fun k ↦ (Complex.exp ((θ : ℂ) * Complex.I)) ^ k • c k) := by
  have hmaps : MapsTo (fun w : ℂ ↦ Complex.exp ((θ : ℂ) * Complex.I) * w) (borelDisc 0 R)
      (borelDisc θ R) := fun w hw ↦ by rwa [mem_borelDisc_rotate_iff, ← mul_assoc, mul_comm
    (Complex.exp (-((θ : ℂ) * Complex.I))), cexp_mul_I_mul_neg, one_mul]
  refine ⟨hf_diff.comp ((differentiable_const _).mul differentiable_id).differentiableOn hmaps,
    fun m w hw ↦ ?_⟩
  rw [show (∑ k ∈ Finset.range m, w ^ k • ((Complex.exp ((θ : ℂ) * Complex.I)) ^ k • c k)) =
      ∑ k ∈ Finset.range m, (Complex.exp ((θ : ℂ) * Complex.I) * w) ^ k • c k from
    Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, mul_pow, mul_comm (w ^ k)] ]
  simpa [norm_mul, Complex.norm_exp_ofReal_mul_I] using hf_gev m _ (hmaps hw)

private noncomputable def borelVerticalIntegrand (θ σ : ℝ) (f : ℂ → E) (c : ℕ → E) (n : ℕ)
    (t₀ s : ℝ) : E := Complex.exp ((t₀ : ℂ) * ((σ : ℂ) + (s : ℂ) * Complex.I)) • (((σ : ℂ) +
  (s : ℂ) * Complex.I) ^ n • (f (Complex.exp ((θ : ℂ) * Complex.I) / ((σ : ℂ) + (s : ℂ) *
  Complex.I)) - ∑ k ∈ Finset.range (n + 2), (Complex.exp ((θ : ℂ) * Complex.I) / ((σ : ℂ) +
  (s : ℂ) * Complex.I)) ^ k • c k))

private lemma mem_borelDisc_div_line {θ R σ : ℝ} (hR : 0 < R) (hσ : 1 / R < σ) (s : ℝ) :
    eI θ / ((σ : ℂ) + (s : ℂ) * Complex.I) ∈ borelDisc θ R := mem_borelDisc_iff.mpr
  ⟨div_ne_zero (Complex.exp_ne_zero _) (add_mul_I_ne_zero ((one_div_pos.mpr hR).trans hσ) s),
    by simpa [eI, div_div_cancel₀ (Complex.exp_ne_zero _)] using hσ⟩

private lemma borelVerticalIntegrand_norm_le {θ R C M σ : ℝ} (hR : 0 < R) (hC : 0 < C)
    (hM : 0 < M) (hσ : 1 / R < σ) {f : ℂ → E} {c : ℕ → E}
    (hf_gev : HasGevrey1Bound θ R C M f c) (n : ℕ) (t₀ s : ℝ) :
    ‖borelVerticalIntegrand θ σ f c n t₀ s‖ ≤ (Real.exp (t₀ * σ) * C * M ^ (n + 2) *
      ((n + 2).factorial : ℝ)) * (s ^ 2 + σ ^ 2)⁻¹ := by
  have hu_pos : 0 < ‖(σ : ℂ) + (s : ℂ) * Complex.I‖ :=
    norm_pos_iff.mpr (add_mul_I_ne_zero ((one_div_pos.mpr hR).trans hσ) s)
  have hrem := hf_gev (n + 2) _ (mem_borelDisc_div_line hR hσ s)
  rw [norm_div, Complex.norm_exp_ofReal_mul_I, one_div, inv_pow] at hrem
  dsimp [borelVerticalIntegrand]; rw [norm_smul, norm_smul, norm_pow, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.I_re,
    mul_zero, Complex.I_im, mul_one, add_zero, sub_zero, zero_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrem (by positivity))
    (by positivity)).trans_eq ?_
  rw [pow_add ‖(σ : ℂ) + (s : ℂ) * Complex.I‖ n 2, norm_sq_add_mul_I]; field_simp [hu_pos.ne']

private lemma borelVerticalIntegrand_continuous {θ R σ : ℝ} (hR : 0 < R) (hσ : 1 / R < σ)
    {f : ℂ → E} {c : ℕ → E} (hf_diff : DifferentiableOn ℂ f (borelDisc θ R)) (n : ℕ) (t₀ : ℝ) :
    Continuous (borelVerticalIntegrand θ σ f c n t₀) := by
  have hu_c : Continuous fun s : ℝ ↦ (σ : ℂ) + (s : ℂ) * Complex.I := by fun_prop
  have hu_ne := add_mul_I_ne_zero ((one_div_pos.mpr hR).trans hσ)
  exact (Complex.continuous_exp.comp (continuous_const.mul hu_c)).smul ((hu_c.pow n).smul
    ((hf_diff.continuousOn.comp_continuous (continuous_const.div hu_c hu_ne)
      (mem_borelDisc_div_line hR hσ)).sub (by fun_prop (disch := intro _ _; exact hu_ne _))))

private lemma borelVerticalIntegrand_integrable {θ R C M σ : ℝ} (hR : 0 < R) (hC : 0 < C)
    (hM : 0 < M) (hσ : 1 / R < σ) {f : ℂ → E} {c : ℕ → E}
    (hf_diff : DifferentiableOn ℂ f (borelDisc θ R)) (hf_gev : HasGevrey1Bound θ R C M f c)
    (n : ℕ) (t₀ : ℝ) : Integrable (borelVerticalIntegrand θ σ f c n t₀) :=
  ((integrable_and_integral_inv_sq_add ((one_div_pos.mpr hR).trans hσ)).1.const_mul _).mono'
    (borelVerticalIntegrand_continuous hR hσ hf_diff n t₀).aestronglyMeasurable
    (Eventually.of_forall (borelVerticalIntegrand_norm_le hR hC hM hσ hf_gev n t₀))

/-- Norm bound on `borelVerticalDeriv θ σ f c n t₀` for $\sigma > 1 / R$:
$\|B_n(t_0)\| \le (2 + \frac{M e^{t_0 \sigma}}{2\sigma}(n + 2)) C M^{n+1} (n+1)!$. -/
theorem norm_borelVerticalDeriv_le {θ R C M σ : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hM : 0 < M) (hσ : 1 / R < σ) {f : ℂ → E} {c : ℕ → E}
    (hf_diff : DifferentiableOn ℂ f (borelDisc θ R)) (hf_gev : ∀ n : ℕ, ∀ z ∈ borelDisc θ R,
      ‖f z - ∑ k ∈ Finset.range n, z ^ k • c k‖ ≤ C * M ^ n * (n.factorial : ℝ) * ‖z‖ ^ n)
    (n : ℕ) (t₀ : ℝ) : ‖borelVerticalDeriv θ σ f c n t₀‖ ≤ (2 + M * Real.exp (t₀ * σ) *
      ((n + 2 : ℕ) : ℝ) / (2 * σ)) * C * M ^ (n + 1) * ((n + 1).factorial : ℝ) := by
  have hσ_pos : 0 < σ := (one_div_pos.mpr hR).trans hσ
  obtain ⟨hint_sq, hval_sq⟩ := integrable_and_integral_inv_sq_add hσ_pos
  have hint_norm : ‖∫ s : ℝ, borelVerticalIntegrand θ σ f c n t₀ s‖ ≤ (Real.exp (t₀ * σ) * C *
      M ^ (n + 2) * ((n + 2).factorial : ℝ)) * (Real.pi / σ) :=
    (norm_integral_le_integral_norm _).trans ((integral_mono_ae
      (borelVerticalIntegrand_integrable hR hC hM hσ hf_diff hf_gev n t₀).norm
      (hint_sq.const_mul _) (Eventually.of_forall (borelVerticalIntegrand_norm_le hR hC hM hσ
        hf_gev n t₀))).trans_eq (by rw [integral_const_mul, hval_sq]))
  have hpref : ‖Complex.exp (-((n + 1 : ℂ) * (θ : ℂ) * Complex.I)) / (2 * Real.pi : ℂ)‖ =
      (2 * Real.pi)⁻¹ := by
    rw [norm_div, show ‖Complex.exp (-((n + 1 : ℂ) * (θ : ℂ) * Complex.I))‖ = 1 by
      simpa [mul_assoc] using Complex.norm_exp_ofReal_mul_I (-(((n + 1 : ℕ) : ℝ) * θ)), one_div,
      norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [borelVerticalDeriv_apply]; refine (norm_add_le _ _).trans ?_; rw [norm_smul, hpref]
  refine (add_le_add (norm_coeff_le_of_hasUniformGevrey1On_borelDisc hR hC hM hf_gev (n + 1))
    (mul_le_mul_of_nonneg_left hint_norm (by positivity))).trans_eq ?_
  rw [pow_succ M (n + 1), Nat.factorial_succ (n + 1), Nat.cast_mul]
  field_simp [hσ_pos.ne', Real.pi_pos.ne']

/-- At $t_0 = 0$, `borelVerticalDeriv θ σ f c n 0 = c (n + 1)` by Cauchy's theorem. -/
theorem borelVerticalDeriv_zero_at_zero [CompleteSpace E] {θ R C M σ : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hM : 0 < M) (hσ : 1 / R < σ) {f : ℂ → E} {c : ℕ → E}
    (hf_diff : DifferentiableOn ℂ f (borelDisc θ R)) (hf_gev : ∀ n : ℕ, ∀ z ∈ borelDisc θ R,
      ‖f z - ∑ k ∈ Finset.range n, z ^ k • c k‖ ≤ C * M ^ n * (n.factorial : ℝ) * ‖z‖ ^ n)
    (n : ℕ) : borelVerticalDeriv θ σ f c n 0 = c (n + 1) := by
  let g : ℂ → E := fun w ↦ f (eI θ * w); let d : ℕ → E := fun k ↦ eI θ ^ k • c k
  rw [borelVerticalDeriv_rotate]; suffices h0 : borelVerticalDeriv 0 σ g d n 0 = d (n + 1) by
    rw [h0, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)), one_smul]
  obtain ⟨hg_diff, hg_gev⟩ := rotate_to_zero_setup hf_diff hf_gev
  rw [borelVerticalDeriv_apply]; simp only [Complex.ofReal_zero]
  suffices hint0 : ∫ s : ℝ, borelVerticalIntegrand 0 σ g d n 0 s = 0 by
    simpa [borelVerticalIntegrand] using hint0
  let F : ℂ → E := fun u ↦ u ^ n • (g u⁻¹ - ∑ k ∈ Finset.range (n + 2), u⁻¹ ^ k • d k)
  have hinv : DifferentiableOn ℂ (fun u : ℂ ↦ u⁻¹) {u : ℂ | 1 / R < u.re} := fun u hu ↦
    (differentiableAt_inv (mem_borelDisc_zero_inv_of_re_gt hR hu).1).differentiableWithinAt
  have hF_diff : DifferentiableOn ℂ F {u : ℂ | 1 / R < u.re} := (differentiableOn_id.pow n).smul
    ((hg_diff.comp hinv fun _ hu ↦ (mem_borelDisc_zero_inv_of_re_gt hR hu).2).sub
      (DifferentiableOn.fun_sum fun k _ ↦ (hinv.pow k).smul_const (d k)))
  rw [show (fun s : ℝ ↦ borelVerticalIntegrand 0 σ g d n 0 s) = fun s : ℝ ↦ F ((σ : ℂ) +
      (s : ℂ) * Complex.I) from funext fun s ↦ by simp [borelVerticalIntegrand, F, one_div] ]
  refine integral_vert_eq_zero_of_norm_le_div_sq (K := C * M ^ (n + 2) * ((n + 2).factorial : ℝ))
    ((one_div_pos.mpr hR).trans hσ) (by positivity) (fun u hu ↦ hF_diff.differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (hσ.trans_le hu))) fun u hu ↦ ?_
  have hu_pos : 0 < ‖u‖ := (((one_div_pos.mpr hR).trans hσ).trans_le hu).trans_le
    (Complex.re_le_norm u)
  have hrem := hg_gev (n + 2) u⁻¹ (mem_borelDisc_zero_inv_of_re_gt hR (hσ.trans_le hu)).2
  rw [norm_inv, inv_pow] at hrem; dsimp [F]; rw [norm_smul, norm_pow]
  refine (mul_le_mul_of_nonneg_left hrem (by positivity)).trans_eq ?_
  rw [pow_add ‖u‖ n 2, mul_inv]; field_simp [hu_pos.ne']

/-- Continuity of $t \mapsto B_n(t)$ on $\mathbb{R}$ by dominated convergence. -/
theorem continuous_borelVerticalDeriv {θ R C M σ : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hM : 0 < M) (hσ : 1 / R < σ) {f : ℂ → E} {c : ℕ → E}
    (hf_diff : DifferentiableOn ℂ f (borelDisc θ R)) (hf_gev : ∀ n : ℕ, ∀ z ∈ borelDisc θ R,
      ‖f z - ∑ k ∈ Finset.range n, z ^ k • c k‖ ≤ C * M ^ n * (n.factorial : ℝ) * ‖z‖ ^ n)
    (n : ℕ) : Continuous (borelVerticalDeriv θ σ f c n) := by
  have hσ_pos : 0 < σ := (one_div_pos.mpr hR).trans hσ
  obtain ⟨hint_sq, _⟩ := integrable_and_integral_inv_sq_add hσ_pos
  rw [continuous_iff_continuousAt]; intro t₁
  have hcont_dom : Continuous fun t : {t : ℝ // t < t₁ + 1} ↦
      ∫ s : ℝ, borelVerticalIntegrand θ σ f c n t.val s := MeasureTheory.continuous_of_dominated
    (fun t ↦ (borelVerticalIntegrand_continuous hR hσ hf_diff n t.val).aestronglyMeasurable)
    (fun t ↦ Eventually.of_forall fun s ↦ (borelVerticalIntegrand_norm_le hR hC hM hσ hf_gev n
      t.val s).trans (by have := hσ_pos.le; gcongr; exact t.property.le))
    (hint_sq.const_mul (Real.exp ((t₁ + 1) * σ) * C * M ^ (n + 2) * ((n + 2).factorial : ℝ)))
    (Eventually.of_forall fun s ↦ (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      continuous_subtypeVal).mul continuous_const)).smul continuous_const)
  exact continuousAt_const.add (continuousAt_const.smul ((hcont_dom.comp (Continuous.subtype_mk
    (continuous_id.min continuous_const) fun t ↦ (min_le_right t (t₁ + 1 / 2)).trans_lt
      (by linarith))).continuousAt.congr_of_eventuallyEq (Filter.Eventually.mono (Iio_mem_nhds
        (by linarith : t₁ < t₁ + 1 / 2)) fun t ht ↦ by
        dsimp [Function.comp, borelVerticalIntegrand]; rw [min_eq_left ht.le])))

private lemma borelVerticalIntegrand_integrable_prod {R C M σ T : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hM : 0 < M) (hσ : 1 / R < σ) (hT : 0 < T)
    {g : ℂ → E} {d : ℕ → E} (hg_diff : DifferentiableOn ℂ g (borelDisc 0 R))
    (hg_gev : HasGevrey1Bound 0 R C M g d) (m : ℕ) : Integrable (Function.uncurry
      (borelVerticalIntegrand 0 σ g d m)) ((volume.restrict (uIoc 0 T)).prod volume) := by
  have hσ_pos : 0 < σ := (one_div_pos.mpr hR).trans hσ
  obtain ⟨hint_sq, hint_sq_val⟩ := integrable_and_integral_inv_sq_add hσ_pos
  let B : ℝ := Real.exp (T * σ) * C * M ^ (m + 2) * ((m + 2).factorial : ℝ)
  have hcont_p : Continuous (Function.uncurry (borelVerticalIntegrand 0 σ g d m)) :=
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ Complex.exp ((p.1 : ℂ) * ((σ : ℂ) + (p.2 : ℂ) *
        Complex.I))).smul ((borelVerticalIntegrand_continuous (f := g) (c := d) hR hσ hg_diff
        m 0).comp continuous_snd)).congr fun ⟨τ, s⟩ ↦ by simp [borelVerticalIntegrand]
  refine (MeasureTheory.integrable_prod_iff hcont_p.aestronglyMeasurable).mpr
    ⟨Eventually.mono (ae_restrict_mem measurableSet_uIoc) fun τ _ ↦
      borelVerticalIntegrand_integrable (f := g) hR hC hM hσ hg_diff hg_gev m τ,
    (integrableOn_const (C := B * (Real.pi / σ)) (hs := measure_Ioc_lt_top.ne)).mono'
      hcont_p.norm.aestronglyMeasurable.integral_prod_right' (Eventually.mono
        (ae_restrict_mem measurableSet_uIoc) fun τ hτ ↦ by
        have hτT : τ ≤ T := (mem_Ioc.mp hτ).2.trans (max_eq_right hT.le).le
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hint_sq.const_mul B) (Eventually.of_forall fun s ↦ by
            have := hσ_pos.le
            simpa [B] using (borelVerticalIntegrand_norm_le (f := g) hR hC hM hσ hg_gev m τ
              s).trans (mul_le_mul_of_nonneg_right (by gcongr) (by positivity)))).trans_eq
          (by rw [integral_const_mul, hint_sq_val]))⟩

/-- For $t > 0$, $\frac{d}{dt} B_n(t) = e^{i\theta} B_{n+1}(t)$. -/
theorem hasDerivAt_borelVerticalDeriv [CompleteSpace E] {θ R C M σ : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hM : 0 < M) (hσ : 1 / R < σ) {f : ℂ → E} {c : ℕ → E}
    (hf_diff : DifferentiableOn ℂ f (borelDisc θ R)) (hf_gev : ∀ n : ℕ, ∀ z ∈ borelDisc θ R,
      ‖f z - ∑ k ∈ Finset.range n, z ^ k • c k‖ ≤ C * M ^ n * (n.factorial : ℝ) * ‖z‖ ^ n)
    (n : ℕ) {t : ℝ} (ht : 0 < t) : HasDerivAt (borelVerticalDeriv θ σ f c n)
      (Complex.exp ((θ : ℂ) * Complex.I) • borelVerticalDeriv θ σ f c (n + 1) t) t := by
  let g : ℂ → E := fun w ↦ f (eI θ * w); let d : ℕ → E := fun k ↦ eI θ ^ k • c k
  obtain ⟨hg_diff, hg_gev⟩ := rotate_to_zero_setup hf_diff hf_gev
  suffices h0 : HasDerivAt (borelVerticalDeriv 0 σ g d n) (borelVerticalDeriv 0 σ g d (n + 1) t) t
      by
    rw [show borelVerticalDeriv θ σ f c n = fun τ : ℝ ↦ ((eI θ) ^ (n + 1))⁻¹ •
        borelVerticalDeriv 0 σ g d n τ from funext (borelVerticalDeriv_rotate θ σ f c n)]
    refine (h0.const_smul ((eI θ) ^ (n + 1))⁻¹).congr_deriv ?_
    rw [borelVerticalDeriv_rotate θ σ f c (n + 1) t, smul_smul, pow_succ', mul_inv]
    congr 1; field_simp [Complex.exp_ne_zero ((θ : ℂ) * Complex.I)]; ring
  have hσ_pos : 0 < σ := (one_div_pos.mpr hR).trans hσ
  have hcont1 :=
    continuous_borelVerticalDeriv (f := g) (c := d) hR hC hM hσ hg_diff hg_gev (n + 1)
  have hint_eq : ∀ T : ℝ, 0 < T → (∫ τ in (0 : ℝ)..T, borelVerticalDeriv 0 σ g d (n + 1) τ) =
      borelVerticalDeriv 0 σ g d n T - d (n + 1) := fun T hT ↦ by
    obtain ⟨hint_sq, _⟩ := integrable_and_integral_inv_sq_add hσ_pos
    let tail : ℝ → E := fun s ↦ ((Complex.exp ((T : ℂ) * ((σ : ℂ) + (s : ℂ) * Complex.I)) - 1) /
      ((σ : ℂ) + (s : ℂ) * Complex.I) ^ 2) • d (n + 2)
    have hsplit_s : (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..T, borelVerticalIntegrand 0 σ g d (n + 1) τ s) =
        fun s : ℝ ↦ borelVerticalIntegrand 0 σ g d n T s - borelVerticalIntegrand 0 σ g d n 0 s -
          tail s := funext fun s ↦ by
      set u : ℂ := (σ : ℂ) + (s : ℂ) * Complex.I; have hu0 := add_mul_I_ne_zero hσ_pos s
      have hexp : (∫ τ in (0 : ℝ)..T, Complex.exp ((τ : ℂ) * u)) =
          (Complex.exp ((T : ℂ) * u) - 1) / u := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦
          (((Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const u).cexp.div_const u).congr_deriv
            (by dsimp; rw [one_mul]; exact mul_div_cancel_right₀ _ hu0))
          ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp ((x : ℂ) * u)).intervalIntegrable 0
            T)]; simp [sub_div]
      change (∫ τ in (0 : ℝ)..T, Complex.exp ((τ : ℂ) * u) • (u ^ (n + 1) • (g (Complex.exp ((0 :
        ℂ) * Complex.I) / u) - ∑ k ∈ Finset.range (n + 3), (Complex.exp ((0 : ℂ) * Complex.I) / u)
        ^ k • d k))) = _
      rw [intervalIntegral.integral_smul_const, hexp]; dsimp [borelVerticalIntegrand, tail]
      simp only [zero_mul, Complex.exp_zero, one_div, one_smul]
      rw [Finset.sum_range_succ _ (n + 2), ← sub_sub, smul_sub, smul_sub, smul_smul, smul_smul,
        smul_smul, show ((Complex.exp ((T : ℂ) * u) - 1) / u) * u ^ (n + 1) =
          (Complex.exp ((T : ℂ) * u) - 1) * u ^ n by rw [pow_succ', div_eq_mul_inv, mul_assoc,
            inv_mul_cancel_left₀ hu0], show ((Complex.exp ((T : ℂ) * u) - 1) * u ^ n) * u⁻¹ ^
          (n + 2) = (Complex.exp ((T : ℂ) * u) - 1) / u ^ 2 by rw [pow_add u⁻¹ n 2, ← mul_assoc,
            mul_assoc (_ - 1), ← mul_pow, mul_inv_cancel₀ hu0, one_pow, mul_one, div_eq_mul_inv,
            inv_pow], ← smul_smul, sub_smul (Complex.exp ((T : ℂ) * u)) 1, one_smul]
    have hint_T := borelVerticalIntegrand_integrable hR hC hM hσ hg_diff hg_gev n T
    have hint_0 := borelVerticalIntegrand_integrable hR hC hM hσ hg_diff hg_gev n 0
    have hint_tail : Integrable tail := (hint_sq.const_mul ((Real.exp (T * σ) + 1) *
      ‖d (n + 2)‖)).mono' ((((by fun_prop : Continuous fun s : ℝ ↦ Complex.exp ((T : ℂ) *
        ((σ : ℂ) + (s : ℂ) * Complex.I)) - 1).div (by fun_prop : Continuous fun s : ℝ ↦
        ((σ : ℂ) + (s : ℂ) * Complex.I) ^ 2) fun s ↦ pow_ne_zero 2
        (add_mul_I_ne_zero hσ_pos s)).smul continuous_const).aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ by
        dsimp [tail]; rw [norm_smul, norm_div, norm_pow, div_eq_mul_inv, norm_sq_add_mul_I]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
          (by rw [Complex.norm_exp, norm_one, show ((T : ℂ) * ((σ : ℂ) + (s : ℂ) * Complex.I)).re
            = T * σ by simp])) (by positivity)) (norm_nonneg _)).trans_eq (by ring))
    have hval_0 : ∫ s : ℝ, borelVerticalIntegrand 0 σ g d n 0 s = 0 := by
      have hz := borelVerticalDeriv_zero_at_zero hR hC hM hσ hg_diff hg_gev n
      rw [borelVerticalDeriv_apply] at hz
      exact (smul_eq_zero.mp (add_eq_left.mp hz)).resolve_left (div_ne_zero (Complex.exp_ne_zero
        _) (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')))
    have hint_split : (∫ s : ℝ, borelVerticalIntegrand 0 σ g d n T s -
        borelVerticalIntegrand 0 σ g d n 0 s - tail s) = (∫ s : ℝ, borelVerticalIntegrand 0 σ g
          d n T s) - (2 * (Real.pi : ℂ) * (T : ℂ)) • d (n + 2) := by
      rw [integral_sub (f := fun s : ℝ ↦ borelVerticalIntegrand 0 σ g d n T s -
          borelVerticalIntegrand 0 σ g d n 0 s) (g := tail) (hint_T.sub hint_0) hint_tail,
        integral_sub hint_T hint_0, integral_smul_const,
        integral_univ_cexp_sub_one_div_sq hT hσ_pos, hval_0, sub_zero]
    rw [intervalIntegral.integral_congr (fun τ _ ↦ by
        rw [borelVerticalDeriv_apply]; simp [borelVerticalIntegrand] : EqOn
        (borelVerticalDeriv 0 σ g d (n + 1)) (fun τ : ℝ ↦ d (n + 2) + (2 * (Real.pi : ℂ))⁻¹ •
        ∫ s : ℝ, borelVerticalIntegrand 0 σ g d (n + 1) τ s) (uIcc 0 T)),
      intervalIntegral.integral_add intervalIntegrable_const ((hcont1.sub continuous_const).congr
        (fun τ ↦ by dsimp; rw [borelVerticalDeriv_apply]; simp [borelVerticalIntegrand]; abel)
        |>.intervalIntegrable 0 T), intervalIntegral.integral_const, sub_zero,
      intervalIntegral.integral_smul, MeasureTheory.intervalIntegral_integral_swap
        (borelVerticalIntegrand_integrable_prod hR hC hM hσ hT hg_diff hg_gev (n + 1)),
      hsplit_s, hint_split, smul_sub, show (2 * (Real.pi : ℂ))⁻¹ • ∫ s : ℝ,
        borelVerticalIntegrand 0 σ g d n T s = borelVerticalDeriv 0 σ g d n T - d (n + 1) by
          rw [borelVerticalDeriv_apply]; simp [borelVerticalIntegrand, one_div], smul_smul,
      show (2 * (Real.pi : ℂ))⁻¹ * (2 * (Real.pi : ℂ) * (T : ℂ)) = (T : ℂ) by
        field_simp [mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')],
      ← Complex.coe_smul]; abel
  simpa only [sub_add_cancel] using ((intervalIntegral.integral_hasDerivAt_right
    (hcont1.intervalIntegrable 0 t) (hcont1.stronglyMeasurableAtFilter _ _)
    hcont1.continuousAt).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds ht) fun T hT ↦
      (hint_eq T hT).symm)).add_const (d (n + 1))

end VerticalDerivatives

section LocalPowerSeries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private noncomputable def borelPowerSeries (R : ℝ) (g : ℂ → E) (d : ℕ → E) (t₀ : ℝ) (ξ : ℂ) : E :=
  ∑' n : ℕ, (((ξ - (t₀ : ℂ)) ^ n / (n.factorial : ℂ)) • borelVerticalDeriv 0 (2 / R) g d n t₀)

private noncomputable def borelSeriesMajorant (R C M t r : ℝ) (n : ℕ) : ℝ :=
  ((2 + M * Real.exp (t * (2 / R)) * ((n + 3 : ℕ) : ℝ) * R / 4) *
    (C * (M + M ^ 2)) * (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))) * (M * r) ^ n

private lemma borelSeriesMajorant_nonneg {R C M t r : ℝ} (hR : 0 < R) (hC : 0 < C) (hM : 0 < M)
    (hr : 0 ≤ r) (n : ℕ) : 0 ≤ borelSeriesMajorant R C M t r n := by
  dsimp [borelSeriesMajorant]; positivity

private lemma borelSeriesMajorant_summable {R C M t r : ℝ} (hM : 0 < M) (hr0 : 0 ≤ r)
    (hrM : r < 1 / M) : Summable (borelSeriesMajorant R C M t r) := by
  have hMr : ‖M * r‖ < 1 := by rw [Real.norm_of_nonneg (mul_nonneg hM.le hr0)]; exact
    (mul_lt_mul_of_pos_left hrM hM).trans_eq (mul_one_div_cancel hM.ne')
  set A : ℝ := C * (M + M ^ 2); set B : ℝ := M * Real.exp (t * (2 / R)) * R / 4 * A
  rw [show borelSeriesMajorant R C M t r = fun n : ℕ ↦ (4 * A + 6 * B) * ((n : ℝ) ^ 0 *
      (M * r) ^ n) + (6 * A + 11 * B) * ((n : ℝ) ^ 1 * (M * r) ^ n) + (2 * A + 6 * B) *
      ((n : ℝ) ^ 2 * (M * r) ^ n) + B * ((n : ℝ) ^ 3 * (M * r) ^ n) by
    ext n; dsimp [borelSeriesMajorant, A, B]; push_cast; ring]
  exact ((((summable_pow_mul_geometric_of_norm_lt_one 0 hMr).mul_left _).add
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hMr).mul_left _)).add
    ((summable_pow_mul_geometric_of_norm_lt_one 2 hMr).mul_left _)).add
    ((summable_pow_mul_geometric_of_norm_lt_one 3 hMr).mul_left _)

private lemma borelPowerSeries_term_norm_le {R C M t r : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hM : 0 < M) (hr : 0 ≤ r) {g : ℂ → E} {d : ℕ → E}
    (hg_diff : DifferentiableOn ℂ g (borelDisc 0 R)) (hg_gev : HasGevrey1Bound 0 R C M g d)
    (n m : ℕ) (hm : m = n ∨ m = n + 1) {ξ : ℂ} (hξ : ‖ξ - (t : ℂ)‖ ≤ r) :
    ‖((ξ - (t : ℂ)) ^ n / (n.factorial : ℂ)) • borelVerticalDeriv 0 (2 / R) g d m t‖ ≤
      borelSeriesMajorant R C M t r n := by
  have hbd := norm_borelVerticalDeriv_le hR hC hM (div_lt_div_of_pos_right one_lt_two hR)
    hg_diff hg_gev m t
  have hpow : ‖ξ - (t : ℂ)‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg _) hξ n
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hfac_div : ((m + 1).factorial : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) *
      (n.factorial : ℝ) := (Nat.cast_le.mpr (Nat.factorial_le (show m + 1 ≤ n + 2 by
    rcases hm with rfl | rfl <;> omega))).trans_eq
    (by rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]; push_cast; ring)
  have hMpow : M ^ (m + 1) ≤ (M + M ^ 2) * M ^ n := by
    rcases hm with rfl | rfl
    · rw [pow_succ' M m]; nlinarith [pow_pos hM m]
    · rw [show M ^ (n + 1 + 1) = M ^ 2 * M ^ n by ring]; nlinarith [pow_pos hM n]
  have hm3 : ((m + 2 : ℕ) : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by
    rcases hm with rfl | rfl <;> exact Nat.cast_le.mpr (by omega)
  rw [norm_smul, norm_div, norm_pow, Complex.norm_natCast]
  calc ‖ξ - (t : ℂ)‖ ^ n / (n.factorial : ℝ) * ‖borelVerticalDeriv 0 (2 / R) g d m t‖
      ≤ (r ^ n / (n.factorial : ℝ)) * ((2 + M * Real.exp (t * (2 / R)) * ((m + 2 : ℕ) : ℝ) /
          (2 * (2 / R))) * C * M ^ (m + 1) * ((m + 1).factorial : ℝ)) := by gcongr
    _ ≤ (r ^ n / (n.factorial : ℝ)) * ((2 + M * Real.exp (t * (2 / R)) * ((n + 3 : ℕ) : ℝ) /
          (2 * (2 / R))) * C * ((M + M ^ 2) * M ^ n) *
            (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * (n.factorial : ℝ))) := by gcongr
    _ = borelSeriesMajorant R C M t r n := by
        dsimp [borelSeriesMajorant]; rw [mul_pow]; field_simp [hfac.ne', hR.ne']; ring

private lemma differentiableOn_borelPowerSeries [CompleteSpace E] {R C M : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hM : 0 < M) {g : ℂ → E} {d : ℕ → E}
    (hg_diff : DifferentiableOn ℂ g (borelDisc 0 R)) (hg_gev : HasGevrey1Bound 0 R C M g d)
    (t₀ : ℝ) : DifferentiableOn ℂ (borelPowerSeries R g d t₀) (Metric.ball (t₀ : ℂ) (1 / M)) := by
  intro ξ₀ hξ₀; rw [Metric.mem_ball, dist_eq_norm] at hξ₀
  let r : ℝ := (‖ξ₀ - (t₀ : ℂ)‖ + 1 / M) / 2
  have hr_gt : ‖ξ₀ - (t₀ : ℂ)‖ < r := by dsimp [r]; linarith
  have hr_lt : r < 1 / M := by dsimp [r]; linarith
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hr_gt.le; let term : ℕ → ℂ → E := fun n ξ ↦
    ((ξ - (t₀ : ℂ)) ^ n / (n.factorial : ℂ)) • borelVerticalDeriv 0 (2 / R) g d n t₀
  let term' : ℕ → ℂ → E := fun n ξ ↦ Nat.casesOn n 0 fun m ↦
    ((ξ - (t₀ : ℂ)) ^ m / (m.factorial : ℂ)) • borelVerticalDeriv 0 (2 / R) g d (m + 1) t₀
  let maj : ℕ → ℝ := fun n ↦ borelSeriesMajorant R C M t₀ r (Nat.pred n)
  have hsum' : Summable maj := by
    dsimp [maj]; rw [← summable_nat_add_iff 1]
    simpa using borelSeriesMajorant_summable hM hr0 hr_lt
  have hderiv : ∀ n ξ, ξ ∈ Metric.ball (t₀ : ℂ) r → HasDerivAt (term n) (term' n ξ) ξ :=
    fun n ξ _ ↦ match n with
    | 0 => by simpa [term, term'] using hasDerivAt_const ξ (borelVerticalDeriv 0 (2 / R) g d 0 t₀)
    | m + 1 => (((((hasDerivAt_id ξ).sub_const (t₀ : ℂ)).pow (m + 1)).div_const
          (((m + 1).factorial : ℕ) : ℂ)).smul_const _).congr_deriv (by
        dsimp [term']; congr 1; rw [Nat.factorial_succ m, Nat.cast_mul]
        push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)])
  have hbd : ∀ n ξ, ξ ∈ Metric.ball (t₀ : ℂ) r → ‖term' n ξ‖ ≤ maj n := fun n ξ hξ ↦ match n with
    | 0 => by simpa [term', maj] using borelSeriesMajorant_nonneg hR hC hM hr0 0
    | m + 1 => borelPowerSeries_term_norm_le hR hC hM hr0 hg_diff hg_gev m (m + 1) (Or.inr rfl)
        (by rw [Metric.mem_ball, dist_eq_norm] at hξ; exact hξ.le)
  have hsumm : Summable fun n ↦ term n ξ₀ := Summable.of_norm
    ((borelSeriesMajorant_summable hM hr0 hr_lt).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦
      borelPowerSeries_term_norm_le hR hC hM hr0 hg_diff hg_gev n n (Or.inl rfl) hr_gt.le)
  have hξ₀_r : ξ₀ ∈ Metric.ball (t₀ : ℂ) r :=
    Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hr_gt)
  exact (hasDerivAt_tsum_of_isPreconnected hsum' Metric.isOpen_ball (convex_ball (t₀ : ℂ)
    r).isPreconnected hderiv hbd hξ₀_r hsumm hξ₀_r).differentiableAt.differentiableWithinAt

private lemma borelPowerSeries_eq_of_uIcc [CompleteSpace E] {R C M t₁ t₂ : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hM : 0 < M) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    {g : ℂ → E} {d : ℕ → E} (hg_diff : DifferentiableOn ℂ g (borelDisc 0 R))
    (hg_gev : HasGevrey1Bound 0 R C M g d)
    {ξ : ℂ} (hξ₁ : ξ ∈ Metric.ball (t₁ : ℂ) (1 / M)) (hξ₂ : ξ ∈ Metric.ball (t₂ : ℂ) (1 / M)) :
    borelPowerSeries R g d t₁ ξ = borelPowerSeries R g d t₂ ξ := by
  by_cases hteq : t₁ = t₂; · rw [hteq]
  rw [Metric.mem_ball, dist_eq_norm] at hξ₁ hξ₂
  let a := min t₁ t₂; let b := max t₁ t₂; let r := max ‖ξ - (t₁ : ℂ)‖ ‖ξ - (t₂ : ℂ)‖
  have hab : a < b := min_lt_max.mpr hteq; have ha0 : 0 ≤ a := le_min ht₁ ht₂
  have hr0 : 0 ≤ r := le_max_of_le_left (norm_nonneg _); have hrM : r < 1 / M := max_lt hξ₁ hξ₂
  have hσ : 1 / R < 2 / R := div_lt_div_of_pos_right one_lt_two hR
  have hdist : ∀ t ∈ Icc a b, ‖ξ - (t : ℂ)‖ ≤ r ∧ t ≤ b := fun t ht ↦ ⟨by
    have hpos : 0 < b - a := sub_pos.mpr hab; let s := (t - a) / (b - a)
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr ht.1) hpos.le
    have hs1 : s ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right ht.2 a)
    have hab_r : ‖ξ - (a : ℂ)‖ ≤ r ∧ ‖ξ - (b : ℂ)‖ ≤ r := by
      rcases le_total t₁ t₂ with h | h <;> simp [a, b, r, h]
    exact ((show ξ - (t : ℂ) = ((1 - s : ℝ) : ℂ) * (ξ - (a : ℂ)) + (s : ℂ) * (ξ - (b : ℂ)) by
        rw [show t = (1 - s) * a + s * b by dsimp [s]; field_simp [hpos.ne']; ring]
        push_cast; ring) ▸ norm_add_le _ _).trans (by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr hs1), Real.norm_of_nonneg hs0]
      linarith [mul_le_mul_of_nonneg_left hab_r.1 (sub_nonneg.mpr hs1),
        mul_le_mul_of_nonneg_left hab_r.2 hs0]), ht.2⟩
  let term : ℕ → ℝ → E := fun n t ↦ ((ξ - (t : ℂ)) ^ n / (n.factorial : ℂ)) •
    borelVerticalDeriv 0 (2 / R) g d n t
  let S : ℕ → ℝ → E := fun n t ↦ ((ξ - (t : ℂ)) ^ n / (n.factorial : ℂ)) •
    borelVerticalDeriv 0 (2 / R) g d (n + 1) t
  let term' : ℕ → ℝ → E := fun n t ↦ Nat.casesOn n (S 0 t) fun m ↦ S (m + 1) t - S m t
  have hterm_bd : ∀ n t, t ∈ Icc a b → ‖term n t‖ ≤ borelSeriesMajorant R C M b r n :=
    fun n t ht ↦ (borelPowerSeries_term_norm_le hR hC hM hr0 hg_diff hg_gev n n (Or.inl rfl)
      (hdist t ht).1).trans (by have := (hdist t ht).2; dsimp [borelSeriesMajorant]; gcongr)
  have hS_bd : ∀ n t, t ∈ Icc a b → ‖S n t‖ ≤ borelSeriesMajorant R C M b r n :=
    fun n t ht ↦ (borelPowerSeries_term_norm_le hR hC hM hr0 hg_diff hg_gev n (n + 1) (Or.inr rfl)
      (hdist t ht).1).trans (by have := (hdist t ht).2; dsimp [borelSeriesMajorant]; gcongr)
  have hsum_maj := borelSeriesMajorant_summable (R := R) (C := C) (t := b) hM hr0 hrM
  have hcont_Icc : ContinuousOn (fun t : ℝ ↦ borelPowerSeries R g d t ξ) (Icc a b) :=
    continuousOn_tsum (fun n ↦ (((continuous_const.sub Complex.continuous_ofReal).pow
      n).div_const _).continuousOn.smul (continuous_borelVerticalDeriv hR hC hM hσ hg_diff
      hg_gev n).continuousOn) hsum_maj hterm_bd
  have hderiv_Ioo : ∀ t ∈ Ioo a b, HasDerivAt (fun τ : ℝ ↦ borelPowerSeries R g d τ ξ) 0 t := by
    intro t ht
    have hbd_deriv : ∀ n : ℕ, ∀ τ ∈ Ioo a b, ‖term' n τ‖ ≤ borelSeriesMajorant R C M b r n +
        borelSeriesMajorant R C M b r (Nat.pred n) := fun n τ hτ ↦ match n with
      | 0 => (hS_bd 0 τ (Ioo_subset_Icc_self hτ)).trans
          (le_add_of_nonneg_right (borelSeriesMajorant_nonneg hR hC hM hr0 0))
      | m + 1 => (norm_sub_le _ _).trans (add_le_add (hS_bd (m + 1) τ (Ioo_subset_Icc_self hτ))
          (hS_bd m τ (Ioo_subset_Icc_self hτ)))
    have hsum_d : Summable fun n : ℕ ↦ borelSeriesMajorant R C M b r n +
        borelSeriesMajorant R C M b r (Nat.pred n) :=
      hsum_maj.add ((summable_nat_add_iff 1).mp (by simpa using hsum_maj))
    have htsum_d := hasDerivAt_tsum_of_isPreconnected (y₀ := t) (y := t) hsum_d isOpen_Ioo
      isPreconnected_Ioo (fun n τ hτ ↦ by
        have hB := hasDerivAt_borelVerticalDeriv hR hC hM hσ hg_diff hg_gev n (ha0.trans_lt hτ.1)
        simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at hB; cases n with
        | zero => rw [show term 0 = borelVerticalDeriv 0 (2 / R) g d 0 from funext fun y ↦ by
            simp [term], show term' 0 τ = borelVerticalDeriv 0 (2 / R) g d (0 + 1) τ from by
            simp [term', S] ]; exact hB
        | succ m =>
          have hsub : HasDerivAt (fun τ : ℝ ↦ ξ - (τ : ℂ)) (-1) τ :=
            ((hasDerivAt_const τ ξ).sub Complex.ofRealCLM.hasDerivAt).congr_deriv (by simp)
          refine (((hsub.pow (m + 1)).div_const (((m + 1).factorial : ℕ) : ℂ)).smul
            hB).congr_deriv ?_
          dsimp [term', S]; rw [show (((m + 1 : ℕ) : ℂ) * (ξ - (τ : ℂ)) ^ m * (-1)) /
              (((m + 1).factorial : ℕ) : ℂ) = -((ξ - (τ : ℂ)) ^ m / (m.factorial : ℂ)) by
            rw [Nat.factorial_succ m, Nat.cast_mul]
            field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)], neg_smul]; abel)
      hbd_deriv ht (Summable.of_norm (hsum_maj.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun n ↦ hterm_bd n t (Ioo_subset_Icc_self ht))) ht
    have hpart : ∀ N : ℕ, (∑ n ∈ Finset.range (N + 1), term' n t) = S N t := fun N ↦ by
      induction N with
      | zero => simp [term']
      | succ k ih => rw [Finset.sum_range_succ, ih]; dsimp [term']; abel
    rwa [(hasSum_iff_tendsto_nat_of_summable_norm
      (hsum_d.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ hbd_deriv n t ht) |>.mpr
      ((tendsto_add_atTop_iff_nat 1).mp (by simpa [hpart] using
        tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun N ↦ hS_bd N t (Ioo_subset_Icc_self ht)) hsum_maj.tendsto_atTop_zero)))).tsum_eq]
      at htsum_d
  let m := (a + b) / 2; have hm : m ∈ Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have heq_m : ∀ {e : ℝ} (he : e ∈ Icc a b) {l : Filter ℝ} [NeBot l], l ≤ 𝓝[Ioo a b] e →
      borelPowerSeries R g d e ξ = borelPowerSeries R g d m ξ := fun {e} he {l} _ hl ↦
    tendsto_nhds_unique ((hcont_Icc e he).mono_left (hl.trans (nhdsWithin_mono e
      Ioo_subset_Icc_self))) (tendsto_const_nhds.congr' ((eventually_nhdsWithin_of_forall fun t
      ht ↦ (isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo (fun τ hτ ↦ (hderiv_Ioo τ
      hτ).differentiableAt.differentiableWithinAt) (fun τ hτ ↦ (hderiv_Ioo τ hτ).deriv) ht
      hm).symm).filter_mono hl))
  have ha_eq := heq_m (left_mem_Icc.mpr hab.le) (le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr (Ioo_mem_nhdsGT hab)) : 𝓝[>] a ≤ 𝓝[Ioo a b] a)
  have hb_eq := heq_m (right_mem_Icc.mpr hab.le) (le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr (Ioo_mem_nhdsLT hab)) : 𝓝[<] b ≤ 𝓝[Ioo a b] b)
  rcases le_total t₁ t₂ with h | h
  · rw [show t₁ = a from (min_eq_left h).symm, show t₂ = b from (max_eq_right h).symm,
      ha_eq, hb_eq]
  · rw [show t₁ = b from (max_eq_left h).symm, show t₂ = a from (min_eq_right h).symm,
      ha_eq, hb_eq]

private lemma analyticBorelTransform_zero_eq_borelPowerSeries_near [CompleteSpace E] {R C M : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hM : 0 < M) {g : ℂ → E} {d : ℕ → E}
    (hg_diff : DifferentiableOn ℂ g (borelDisc 0 R)) (hg_gev : HasGevrey1Bound 0 R C M g d)
    {η₀ : ℂ} (hη₀ : η₀ ∈ rayTube 0 (1 / (2 * M))) {η : ℂ} (hη : η ∈ Metric.ball η₀
      (min ((1 / (2 * M) - ‖η₀ - ((max η₀.re 0 : ℝ) : ℂ)‖) / 2) (1 / (4 * M)))) :
    ‖η - ((max η₀.re 0 : ℝ) : ℂ)‖ < 1 / (2 * M) ∧
      analyticBorelTransform 0 R g d η = borelPowerSeries R g d (max η₀.re 0) η := by
  let t₀ := max η₀.re 0; let t₁ := max η.re 0; rw [Metric.mem_ball, dist_eq_norm] at hη
  have hr_lt : 1 / (2 * M) < 1 / M := one_div_lt_one_div_of_lt hM (by linarith)
  have hη_t₀ : ‖η - (t₀ : ℂ)‖ < 1 / (2 * M) := (norm_sub_le_norm_sub_add_norm_sub _ η₀ _).trans_lt
    (by linarith [hη, min_le_left ((1 / (2 * M) - ‖η₀ - (t₀ : ℂ)‖) / 2) (1 / (4 * M)),
      norm_sub_proj_lt_of_mem_rayTube_zero hη₀])
  have hη_t₁ : ‖η - (t₁ : ℂ)‖ < 1 / M := by
    have hmax : |t₁ - t₀| ≤ |η.re - η₀.re| := by
      dsimp [t₁, t₀]; rw [abs_le]; constructor <;> cases le_total η.re 0 <;>
        cases le_total η₀.re 0 <;> simp only [max_eq_left, max_eq_right, *] <;>
        linarith [abs_nonneg (η.re - η₀.re), le_abs_self (η.re - η₀.re),
          neg_le_abs (η.re - η₀.re)]
    have ht_diff : |t₁ - t₀| ≤ 1 / (4 * M) := hmax.trans ((by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (η - η₀) :
        |η.re - η₀.re| ≤ ‖η - η₀‖).trans (hη.le.trans (min_le_right _ _)))
    have hsum : 1 / (2 * M) + 1 / (4 * M) < 1 / M := by
      rw [show 1 / (2 * M) + 1 / (4 * M) = 3 / 4 * (1 / M) by ring]
      nlinarith [one_div_pos.mpr hM]
    exact ((norm_sub_le_norm_sub_add_norm_sub _ (t₀ : ℂ) _).trans_eq (by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm])).trans_lt
      (by linarith)
  refine ⟨hη_t₀, ?_⟩; rw [analyticBorelTransform_apply, show borelPowerSeries R g d t₀ η = _ from
    rfl]; simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, mul_one]
  exact borelPowerSeries_eq_of_uIcc hR hC hM (le_max_right _ _) (le_max_right _ _) hg_diff hg_gev
    (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hη_t₁))
    (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hη_t₀.trans hr_lt))

private lemma integral_Ioi_cexp_neg_mul {α : ℂ} (hα : 0 < α.re) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-((t : ℂ) * α))) = α⁻¹ := by
  have hα0 : α ≠ 0 := fun h0 ↦ hα.ne' (by simp [h0])
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun t : ℝ ↦ (-α⁻¹) * Complex.exp (-((t : ℂ) * α)))
    (f' := fun t : ℝ ↦ Complex.exp (-((t : ℂ) * α)))
    (fun t _ ↦ ((((Complex.ofRealCLM.hasDerivAt).mul_const α).neg).cexp.const_mul
      (-α⁻¹)).congr_deriv (by
        simp only [Complex.ofRealCLM_apply, Pi.neg_apply, Complex.ofReal_one, one_mul, mul_neg,
          neg_mul, neg_neg]; rw [mul_comm _ α, inv_mul_cancel_left₀ hα0]))
    ((exp_neg_integrableOn_Ioi 0 hα).mono' ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.mul continuous_const).neg)).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ by rw [Complex.norm_exp]; simp [mul_comm]))
    (tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa [norm_mul, Complex.norm_exp, mul_comm] using (tendsto_const_nhds (x := ‖α⁻¹‖)).mul
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)))))

private lemma differentiableOn_gevreyCoeff [CompleteSpace E] {U : Set ℂ} (hU : IsOpen U)
    {θ R C M : ℝ} (hR : 0 < R) {f : ℂ × ℂ → E} {c : ℂ → ℕ → E}
    (hf_diff : DifferentiableOn ℂ f (U ×ˢ borelDisc θ R))
    (hf_gev : ∀ x ∈ U, HasGevrey1Bound θ R C M (fun z ↦ f (x, z)) (c x)) (k : ℕ) :
    DifferentiableOn ℂ (fun x : ℂ ↦ c x k) U := by
  induction k using Nat.strong_induction_on with | ind k ih =>
    let r : ℕ → ℝ := fun m ↦ min (R / 2) 1 / ((m + 1 : ℕ) : ℝ)
    let z : ℕ → ℂ := fun m ↦ (r m : ℂ) * eI θ; have hr_pos : ∀ m : ℕ, 0 < r m := fun m ↦
      div_pos (lt_min (half_pos hR) zero_lt_one) (Nat.cast_pos.mpr (Nat.succ_pos m))
    have hz_mem : ∀ m : ℕ, z m ∈ borelDisc θ R := fun m ↦
      borelDisc_ofReal_mul_exp_mem hR (lt_min (half_pos hR) zero_lt_one) (min_le_left _ _) m
    have hz_norm : ∀ m : ℕ, ‖z m‖ = r m := fun m ↦ by simp [z, Real.norm_of_nonneg (hr_pos m).le]
    have hq_unif : TendstoUniformlyOn (fun m x ↦ (z m ^ k)⁻¹ •
        (f (x, z m) - ∑ j ∈ Finset.range k, z m ^ j • c x j)) (fun x ↦ c x k) atTop U := by
      refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ Filter.Eventually.mono
        ((by simpa [r] using tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))) :
          Tendsto (fun m : ℕ ↦ (C * M ^ (k + 1) * ((k + 1).factorial : ℝ)) * r m) atTop (𝓝 0)
          ).eventually (gt_mem_nhds hε)) fun m hm x hx ↦ ?_
      rw [dist_comm, dist_eq_norm, show (z m ^ k)⁻¹ • (f (x, z m) - ∑ j ∈ Finset.range k,
          z m ^ j • c x j) - c x k = (z m ^ k)⁻¹ • (f (x, z m) - ∑ j ∈ Finset.range (k + 1),
          z m ^ j • c x j) by symm; rw [Finset.sum_range_succ, ← sub_sub, smul_sub, smul_smul,
            inv_mul_cancel₀ (pow_ne_zero _ (norm_pos_iff.mp ((hz_norm m).symm ▸ hr_pos m))),
            one_smul], norm_smul, norm_inv, norm_pow, hz_norm]
      have hrem := hf_gev x hx (k + 1) (z m) (hz_mem m); rw [hz_norm] at hrem
      refine (mul_le_mul_of_nonneg_left hrem (by positivity)).trans_lt ?_
      rw [pow_succ (r m) k]; exact (le_of_eq (by field_simp [(hr_pos m).ne'])).trans_lt hm
    exact hq_unif.differentiableOn (Eventually.of_forall fun m ↦ (((hf_diff.comp
      (differentiable_id.prodMk (differentiable_const (z m))).differentiableOn
      fun x hx ↦ ⟨hx, hz_mem m⟩).sub (DifferentiableOn.fun_sum fun j hj ↦
      (ih j (Finset.mem_range.mp hj)).const_smul (z m ^ j))).const_smul (z m ^ k)⁻¹)) hU

end LocalPowerSeries

section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Nevanlinna--Sokal Theorem (Direction 2, Holomorphy)**: if $f$ is holomorphic on
`borelDisc θ R` with uniform Gevrey-$1$ expansion $(c_n)$ and constants $(C, M)$, then
`analyticBorelTransform θ R f c` is holomorphic on `rayTube θ (1 / (2 * M))`. -/
theorem differentiableOn_analyticBorelTransform {θ R C M : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hM : 0 < M) {f : ℂ → E} {c : ℕ → E}
    (hf_diff : DifferentiableOn ℂ f (borelDisc θ R)) (hf_gev : ∀ n : ℕ, ∀ z ∈ borelDisc θ R,
      ‖f z - ∑ k ∈ Finset.range n, z ^ k • c k‖ ≤ C * M ^ n * (n.factorial : ℝ) * ‖z‖ ^ n) :
    DifferentiableOn ℂ (analyticBorelTransform θ R f c) (rayTube θ (1 / (2 * M))) := by
  obtain ⟨hg_diff, hg_gev⟩ := rotate_to_zero_setup hf_diff hf_gev
  suffices h0 : DifferentiableOn ℂ (analyticBorelTransform 0 R _ _) (rayTube 0 (1 / (2 * M))) by
    rw [show analyticBorelTransform θ R f c = fun ξ : ℂ ↦ eNegI θ • analyticBorelTransform 0 R
      _ _ (eNegI θ * ξ) from funext (analyticBorelTransform_rotate θ R f c)]
    exact fun ξ hξ ↦ ((h0 _ (mem_rayTube_rotate_iff.mp hξ)).comp ξ (differentiableAt_id.const_mul
      _).differentiableWithinAt fun _ hz ↦ mem_rayTube_rotate_iff.mp hz).const_smul _
  intro η₀ hη₀; have hball : η₀ ∈ Metric.ball ((max η₀.re 0 : ℝ) : ℂ) (1 / M) :=
    Metric.mem_ball.mpr (by
      simpa [dist_eq_norm] using (norm_sub_proj_lt_of_mem_rayTube_zero hη₀).trans
        (one_div_lt_one_div_of_lt hM (by linarith)))
  exact ((differentiableOn_borelPowerSeries hR hC hM hg_diff hg_gev _).differentiableAt
    (Metric.isOpen_ball.mem_nhds hball)).congr_of_eventuallyEq (Filter.Eventually.mono
      (Metric.ball_mem_nhds η₀ (lt_min (by linarith [norm_sub_proj_lt_of_mem_rayTube_zero hη₀])
        (by positivity))) fun η hη ↦ (analyticBorelTransform_zero_eq_borelPowerSeries_near
        hR hC hM hg_diff hg_gev hη₀ hη).2) |>.differentiableWithinAt

omit [CompleteSpace E] in
/-- **Nevanlinna--Sokal Theorem (Direction 2, Exponential Growth)**: on `rayTube θ (1 / (2 * M))`,
$\|\mathcal{B}_\theta f(\xi)\| \le K e^{(2 / R) \|\xi\|}$ for $K > 0$ depending only on
$(R, C, M)$. -/
theorem norm_analyticBorelTransform_le {θ R C M : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hM : 0 < M) {f : ℂ → E} {c : ℕ → E}
    (hf_diff : DifferentiableOn ℂ f (borelDisc θ R)) (hf_gev : ∀ n : ℕ, ∀ z ∈ borelDisc θ R,
      ‖f z - ∑ k ∈ Finset.range n, z ^ k • c k‖ ≤ C * M ^ n * (n.factorial : ℝ) * ‖z‖ ^ n) :
    ∃ K : ℝ, 0 < K ∧ ∀ ξ ∈ rayTube θ (1 / (2 * M)),
      ‖analyticBorelTransform θ R f c ξ‖ ≤ K * Real.exp ((2 / R) * ‖ξ‖) := by
  obtain ⟨hg_diff, hg_gev⟩ := rotate_to_zero_setup hf_diff hf_gev
  have hr_pos : 0 < 1 / (2 * M) := by positivity
  have hsum_K := borelSeriesMajorant_summable (R := R) (C := C) (t := 0) hM hr_pos.le
    (one_div_lt_one_div_of_lt hM (by linarith))
  refine ⟨_, hsum_K.tsum_pos (borelSeriesMajorant_nonneg hR hC hM hr_pos.le) 0
    (by dsimp [borelSeriesMajorant]; positivity), fun ξ hξ ↦ ?_⟩
  rw [analyticBorelTransform_rotate, norm_smul, norm_cexp_neg_mul_I, one_mul]
  set η : ℂ := eNegI θ * ξ; let t₀ : ℝ := max η.re 0
  have hη : η ∈ rayTube 0 (1 / (2 * M)) := mem_rayTube_rotate_iff.mp hξ
  have hη_norm : ‖η‖ = ‖ξ‖ := by dsimp [η]; rw [norm_mul, norm_cexp_neg_mul_I, one_mul]
  have ht₀_le : t₀ ≤ ‖η‖ := max_le (Complex.re_le_norm η) (norm_nonneg η)
  rw [analyticBorelTransform_apply, ← hη_norm]
  simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, mul_one]
  have hterm : ∀ n : ℕ, ‖((η - (t₀ : ℂ)) ^ n / (n.factorial : ℂ)) •
      borelVerticalDeriv 0 (2 / R) _ _ n t₀‖ ≤ borelSeriesMajorant R C M 0 (1 / (2 * M)) n *
        Real.exp ((2 / R) * ‖η‖) := fun n ↦ by
    refine (borelPowerSeries_term_norm_le hR hC hM hr_pos.le hg_diff hg_gev n n (Or.inl rfl)
      (norm_sub_proj_lt_of_mem_rayTube_zero hη).le).trans ?_
    dsimp [borelSeriesMajorant]; simp only [zero_mul, Real.exp_zero, mul_one]
    have hfac : 2 + M * Real.exp (t₀ * (2 / R)) * ((n + 3 : ℕ) : ℝ) * R / 4 ≤
        (2 + M * ((n + 3 : ℕ) : ℝ) * R / 4) * Real.exp ((2 / R) * ‖η‖) := by
      have : Real.exp (t₀ * (2 / R)) ≤ Real.exp ((2 / R) * ‖η‖) :=
        Real.exp_le_exp.mpr (by rw [mul_comm t₀]; gcongr)
      nlinarith [Real.one_le_exp (show 0 ≤ (2 / R) * ‖η‖ by positivity),
        show 0 ≤ M * ((n + 3 : ℕ) : ℝ) * R / 4 by positivity]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      hfac (by positivity)) (by positivity)) (by positivity)).trans_eq (by ring)
  have hsum_rhs := hsum_K.mul_right (Real.exp ((2 / R) * ‖η‖))
  exact ((norm_tsum_le_tsum_norm (hsum_rhs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)).trans
    (Summable.tsum_le_tsum hterm (hsum_rhs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)
      hsum_rhs)).trans_eq tsum_mul_right

/-- **Nevanlinna--Sokal Theorem (Direction 2, Power Series at the Origin)**: on
`Metric.ball 0 (1 / (2 * M))`, `analyticBorelTransform θ R f c ξ` is the sum of
$\sum_{n=0}^\infty \frac{\xi^n}{n!} c_{n+1}$. -/
theorem hasSum_analyticBorelTransform {θ R C M : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hM : 0 < M) {f : ℂ → E} {c : ℕ → E}
    (hf_diff : DifferentiableOn ℂ f (borelDisc θ R)) (hf_gev : ∀ n : ℕ, ∀ z ∈ borelDisc θ R,
      ‖f z - ∑ k ∈ Finset.range n, z ^ k • c k‖ ≤ C * M ^ n * (n.factorial : ℝ) * ‖z‖ ^ n)
    {ξ : ℂ} (hξ : ξ ∈ Metric.ball 0 (1 / (2 * M))) :
    HasSum (fun n : ℕ ↦ (ξ ^ n / (n.factorial : ℂ)) • c (n + 1))
      (analyticBorelTransform θ R f c ξ) := by
  let g : ℂ → E := fun w ↦ f (eI θ * w); let d : ℕ → E := fun k ↦ eI θ ^ k • c k
  obtain ⟨hg_diff, hg_gev⟩ := rotate_to_zero_setup hf_diff hf_gev
  have hr_pos : 0 < 1 / (2 * M) := by positivity
  have hr_lt : 1 / (2 * M) < 1 / M := one_div_lt_one_div_of_lt hM (by linarith)
  set η : ℂ := eNegI θ * ξ; have hη_ball : η ∈ Metric.ball (0 : ℂ) (1 / (2 * M)) := by
    rw [Metric.mem_ball, dist_zero_right] at hξ ⊢; dsimp [η]
    rwa [norm_mul, norm_cexp_neg_mul_I, one_mul]
  have hsum0 : HasSum (fun n : ℕ ↦ (η ^ n / (n.factorial : ℂ)) • d (n + 1))
      (analyticBorelTransform 0 R g d η) := by
    rw [analyticBorelTransform_apply]
    simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, mul_one]
    rw [show ∑' n : ℕ, ((η - ((max η.re 0 : ℝ) : ℂ)) ^ n / (n.factorial : ℂ)) •
        borelVerticalDeriv 0 (2 / R) g d n (max η.re 0) = borelPowerSeries R g d (max η.re 0) η
        from rfl, borelPowerSeries_eq_of_uIcc hR hC hM (le_max_right _ _) le_rfl hg_diff hg_gev
        (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using (norm_sub_proj_lt_of_mem_rayTube_zero
          (ball_subset_rayTube (0 : ℝ) (1 / (2 * M)) hη_ball)).trans hr_lt)) (Metric.mem_ball.mpr
          (by rw [dist_eq_norm, Complex.ofReal_zero, sub_zero, ← dist_zero_right]
              exact (Metric.mem_ball.mp hη_ball).trans hr_lt)),
      show (fun n : ℕ ↦ (η ^ n / (n.factorial : ℂ)) • d (n + 1)) = fun n : ℕ ↦ ((η - ((0 : ℝ) :
        ℂ)) ^ n / (n.factorial : ℂ)) • borelVerticalDeriv 0 (2 / R) g d n 0 from funext fun n ↦
        by rw [borelVerticalDeriv_zero_at_zero hR hC hM (div_lt_div_of_pos_right one_lt_two hR)
          hg_diff hg_gev n]; simp [d] ]
    exact (Summable.of_norm ((borelSeriesMajorant_summable (R := R) (C := C) (t := 0) hM
      hr_pos.le hr_lt).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      simpa only [Complex.ofReal_zero, sub_zero] using borelPowerSeries_term_norm_le (t := 0)
        hR hC hM hr_pos.le hg_diff hg_gev n n (Or.inl rfl)
        (by simpa [dist_zero_right] using (Metric.mem_ball.mp hη_ball).le))).hasSum
  have hrot := hsum0.const_smul (eNegI θ); rw [← analyticBorelTransform_rotate] at hrot
  refine hrot.congr_fun fun n ↦ ?_; dsimp [η, d, eI, eNegI]; rw [smul_smul, smul_smul, mul_pow,
    Complex.exp_neg, pow_succ', inv_pow]; congr 1; field_simp [Complex.exp_ne_zero _]

omit [CompleteSpace E] in
private lemma borelVertical_cexp_neg_integrable_prod {R C M σ : ℝ} {u₀ : ℂ}
    (hR : 0 < R) (hC : 0 < C) (hM : 0 < M) (hσ : 1 / R < σ) (hσ_lt : σ < u₀.re)
    {g : ℂ → E} {d : ℕ → E} (hg_diff : DifferentiableOn ℂ g (borelDisc 0 R))
    (hg_gev : HasGevrey1Bound 0 R C M g d) : Integrable (Function.uncurry fun t s : ℝ ↦
      Complex.exp (-((t : ℂ) * u₀)) • borelVerticalIntegrand 0 σ g d 0 t s)
      ((volume.restrict (Ioi 0)).prod volume) := by
  obtain ⟨hint_sq, hint_sq_val⟩ :=
    integrable_and_integral_inv_sq_add ((one_div_pos.mpr hR).trans hσ)
  have hcont_p : Continuous (Function.uncurry fun t s : ℝ ↦ Complex.exp (-((t : ℂ) * u₀)) •
      borelVerticalIntegrand 0 σ g d 0 t s) :=
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ Complex.exp (-((p.1 : ℂ) * u₀)) * Complex.exp
      ((p.1 : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * Complex.I))).smul ((borelVerticalIntegrand_continuous
        (c := d) hR hσ hg_diff 0 0).comp continuous_snd)).congr fun ⟨t, s⟩ ↦ by
      simp [borelVerticalIntegrand, mul_smul]
  refine (MeasureTheory.integrable_prod_iff hcont_p.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun t ↦ (borelVerticalIntegrand_integrable (f := g) hR hC hM hσ hg_diff
      hg_gev 0 t).smul (Complex.exp (-((t : ℂ) * u₀))),
    ((exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hσ_lt)).const_mul (C * M ^ 2 * 2 * (Real.pi / σ))
      ).mono' hcont_p.norm.aestronglyMeasurable.integral_prod_right' (Eventually.of_forall
      fun t ↦ by
        rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)]
        refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hint_sq.const_mul (Real.exp (-(u₀.re - σ) * t) * (C * M ^ 2 * 2)))
          (Eventually.of_forall fun s ↦ by
            have hbd := borelVerticalIntegrand_norm_le (f := g) hR hC hM hσ hg_gev 0 t s
            simp only [zero_add, Nat.factorial_two, Nat.cast_ofNat] at hbd
            dsimp [Function.uncurry]; rw [norm_smul, Complex.norm_exp, Complex.neg_re]
            refine (mul_le_mul_of_nonneg_left hbd (Real.exp_nonneg _)).trans_eq ?_
            rw [← (show -((t : ℂ) * u₀).re + t * σ = -(u₀.re - σ) * t by simp; ring),
              Real.exp_add]; ring)).trans_eq (by rw [integral_const_mul, hint_sq_val]; ring))⟩

/-- **Nevanlinna--Sokal Theorem (Direction 2, Laplace Inversion)**: for every
$z \in \mathrm{borelDisc}\,\theta\,(R / 2)$,
$f(z) = c_0 + \mathcal{L}_\theta(\mathcal{B}_\theta f)(z)$. -/
theorem eq_add_laplaceTransformDir_analyticBorelTransform {θ R C M : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hM : 0 < M) {f : ℂ → E} {c : ℕ → E}
    (hf_diff : DifferentiableOn ℂ f (borelDisc θ R)) (hf_gev : ∀ n : ℕ, ∀ z ∈ borelDisc θ R,
      ‖f z - ∑ k ∈ Finset.range n, z ^ k • c k‖ ≤ C * M ^ n * (n.factorial : ℝ) * ‖z‖ ^ n)
    {z : ℂ} (hz : z ∈ borelDisc θ (R / 2)) :
    f z = c 0 + laplaceTransformDir θ (analyticBorelTransform θ R f c) z := by
  let g : ℂ → E := fun w ↦ f (eI θ * w); let d : ℕ → E := fun k ↦ eI θ ^ k • c k
  obtain ⟨hg_diff, hg_gev⟩ := rotate_to_zero_setup hf_diff hf_gev; set w : ℂ := eNegI θ * z
  have hzw : eI θ * w = z := by dsimp [w]; rw [← mul_assoc, cexp_mul_I_mul_neg, one_mul]
  rw [show laplaceTransformDir θ (analyticBorelTransform θ R f c) z = laplaceTransformDir 0
      (analyticBorelTransform 0 R g d) w by
    rw [← hzw, laplaceTransformDir_rotate, show (fun ξ : ℂ ↦ eI θ • analyticBorelTransform θ R f c
      (eI θ * ξ)) = analyticBorelTransform 0 R g d from funext fun ξ ↦ by
        rw [analyticBorelTransform_rotate, smul_smul, cexp_mul_I_mul_neg, one_smul]
        congr 2; rw [← mul_assoc, mul_comm (eNegI θ), cexp_mul_I_mul_neg, one_mul], hzw],
    show c 0 = d 0 by simp [d], show f z = g w by simp [g, hzw] ]
  obtain ⟨_, hw_re⟩ := mem_borelDisc_iff.mp (mem_borelDisc_rotate_iff.mp hz)
  change 1 / (R / 2) < (Complex.exp ((0 : ℂ) * Complex.I) / w).re at hw_re
  set u₀ : ℂ := w⁻¹; set σ : ℝ := 2 / R; have hσ_pos : 0 < σ := by positivity
  have hσ_gt : 1 / R < σ := div_lt_div_of_pos_right one_lt_two hR; have hσ_lt : σ < u₀.re := by
    simpa [u₀, one_div, show 1 / (R / 2) = σ by dsimp [σ]; field_simp [hR.ne'] ] using hw_re
  have hl_eq : laplaceTransformDir 0 (analyticBorelTransform 0 R g d) w = ∫ t in Ioi (0 : ℝ),
      Complex.exp (-((t : ℂ) * u₀)) • borelVerticalDeriv 0 σ g d 0 t := by
    rw [laplaceTransformDir_apply]; simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_smul, mul_one, div_eq_mul_inv]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [analyticBorelTransform_apply]; simp only [Complex.ofReal_zero, zero_mul, neg_zero,
      Complex.exp_zero, one_mul, mul_one, Complex.ofReal_re, max_eq_left ht.le, sub_self]
    rw [tsum_eq_single 0]; · simp [σ, u₀]
    · intro n hn; simp [zero_pow hn]
  have hprod_int := borelVertical_cexp_neg_integrable_prod hR hC hM hσ_gt hσ_lt hg_diff hg_gev
  let H : ℂ → E := fun u ↦ g u⁻¹ - d 0 - u⁻¹ • d 1
  have hvert := integral_vert_sub_inv_smul_of_norm_le_div_sq (K := C * M ^ 2 * 2) hσ_pos hσ_lt
    (by positivity) (H := H) (fun u hu ↦
      have hm := mem_borelDisc_zero_inv_of_re_gt hR (hσ_gt.trans_le hu)
      (((hg_diff.differentiableAt ((isOpen_borelDisc 0 R).mem_nhds hm.2)).comp u
        (differentiableAt_inv hm.1)).sub (differentiableAt_const _)).sub
        ((differentiableAt_inv hm.1).smul_const _)) (fun u hu ↦ by
      have hrem := hg_gev 2 u⁻¹ (mem_borelDisc_zero_inv_of_re_gt hR (hσ_gt.trans_le hu)).2
      rw [Finset.sum_range_succ, Finset.sum_range_one, norm_inv, inv_pow, ← sub_sub] at hrem
      dsimp only [H, g, d]; simpa [div_eq_mul_inv] using hrem)
  have hint_d1 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-((t : ℂ) * u₀)) • d 1) (Ioi 0) :=
    ((exp_neg_integrableOn_Ioi 0 (hσ_pos.trans hσ_lt)).const_mul ‖d 1‖).mono' ((by fun_prop :
      Continuous fun t : ℝ ↦ Complex.exp (-((t : ℂ) * u₀)) • d 1).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ by rw [norm_smul, Complex.norm_exp]; simp [mul_comm])
  have hsplit_t : ∀ t : ℝ, Complex.exp (-((t : ℂ) * u₀)) • borelVerticalDeriv 0 σ g d 0 t =
      Complex.exp (-((t : ℂ) * u₀)) • d 1 + (2 * (Real.pi : ℂ))⁻¹ •
        ∫ s : ℝ, Complex.exp (-((t : ℂ) * u₀)) • borelVerticalIntegrand 0 σ g d 0 t s :=
    fun t ↦ by rw [borelVerticalDeriv_apply, show Complex.exp (-((((0 : ℕ) : ℂ) + 1) * ((0 : ℝ) :
      ℂ) * Complex.I)) / (2 * (Real.pi : ℂ)) = (2 * (Real.pi : ℂ))⁻¹ by simp [one_div], smul_add,
      smul_comm (Complex.exp (-((t : ℂ) * u₀))) (2 * (Real.pi : ℂ))⁻¹, ← integral_smul]; rfl
  rw [hl_eq, setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hsplit_t t,
    integral_add (f := fun t : ℝ ↦ Complex.exp (-((t : ℂ) * u₀)) • d 1) (g := fun t : ℝ ↦
      (2 * (Real.pi : ℂ))⁻¹ • ∫ s : ℝ, Complex.exp (-((t : ℂ) * u₀)) •
        borelVerticalIntegrand 0 σ g d 0 t s) hint_d1 (hprod_int.integral_prod_left.smul _),
    integral_smul_const, integral_Ioi_cexp_neg_mul (hσ_pos.trans hσ_lt), integral_smul,
    MeasureTheory.integral_integral_swap hprod_int,
    integral_congr_ae (Eventually.of_forall fun s ↦ by
      set us : ℂ := (σ : ℂ) + (s : ℂ) * Complex.I
      rw [show (fun t : ℝ ↦ Complex.exp (-((t : ℂ) * u₀)) •
          borelVerticalIntegrand 0 σ g d 0 t s) = fun t : ℝ ↦ Complex.exp (-((t : ℂ) *
          (u₀ - us))) • (g us⁻¹ - d 0 - us⁻¹ • d 1) from funext fun t ↦ by
            dsimp [borelVerticalIntegrand, us]; rw [smul_smul, ← Complex.exp_add,
              Finset.sum_range_succ, Finset.sum_range_one]; simp [one_div,
              show -((t : ℂ) * u₀) + (t : ℂ) * ((σ : ℂ) + (s : ℂ) * Complex.I) =
                -((t : ℂ) * (u₀ - ((σ : ℂ) + (s : ℂ) * Complex.I))) by ring, sub_add_eq_sub_sub],
        integral_smul_const, integral_Ioi_cexp_neg_mul (by simp [us, hσ_lt])]),
    show (∫ s : ℝ, (u₀ - ((σ : ℂ) + (s : ℂ) * Complex.I))⁻¹ • (g (((σ : ℂ) + (s : ℂ) *
      Complex.I)⁻¹) - d 0 - ((σ : ℂ) + (s : ℂ) * Complex.I)⁻¹ • d 1)) = (2 * (Real.pi : ℂ)) •
      H u₀ from hvert, smul_smul ((2 * (Real.pi : ℂ))⁻¹), inv_mul_cancel₀ (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')), one_smul]
  dsimp [H, u₀, g, d]; rw [inv_inv, smul_smul]; abel

/-- **Nevanlinna--Sokal Theorem (Direction 2, Existential Form)**: if $f$ is holomorphic on
`borelDisc θ R` ($R > 0$) with uniform Gevrey-$1$ expansion $(c_n)$, then there exist
$\varepsilon > 0$ and $\varphi$ holomorphic on `rayTube θ ε` of exponential type $\le 2 / R$
expanding as $\sum \frac{\xi^n}{n!} c_{n+1}$ at $0$ with
$f(z) = c_0 + \mathcal{L}_\theta \varphi(z)$ on `borelDisc θ (R / 2)`. -/
theorem exists_borelTransform_of_hasUniformGevrey1On_borelDisc {θ R : ℝ} (hR : 0 < R) {f : ℂ → E}
    {c : ℕ → E} (hf_diff : DifferentiableOn ℂ f (borelDisc θ R))
    (hf_gev : HasUniformGevrey1On (borelDisc θ R) f c) : ∃ ε > 0, ∃ M₀ L : ℝ, L ≤ 2 / R ∧
      ∃ φ : ℂ → E, DifferentiableOn ℂ φ (rayTube θ ε) ∧
      (∀ ξ ∈ rayTube θ ε, ‖φ ξ‖ ≤ M₀ * Real.exp (L * ‖ξ‖)) ∧ (∀ ξ ∈ Metric.ball 0 ε,
        HasSum (fun n : ℕ ↦ (ξ ^ n / (n.factorial : ℂ)) • c (n + 1)) (φ ξ)) ∧
      ∀ z ∈ borelDisc θ (R / 2), f z = c 0 + laplaceTransformDir θ φ z := by
  obtain ⟨C, hC, M, hM, hgev⟩ := hasUniformGevrey1On_iff.mp hf_gev
  obtain ⟨K, _, hK_bd⟩ := norm_analyticBorelTransform_le hR hC hM hf_diff hgev
  exact ⟨1 / (2 * M), by positivity, K, 2 / R, le_rfl, analyticBorelTransform θ R f c,
    differentiableOn_analyticBorelTransform hR hC hM hf_diff hgev, hK_bd,
    fun ξ hξ ↦ hasSum_analyticBorelTransform hR hC hM hf_diff hgev hξ,
    fun z hz ↦ eq_add_laplaceTransformDir_analyticBorelTransform hR hC hM hf_diff hgev hz⟩

/-- **Nevanlinna--Sokal Theorem (Direction 2, $\theta = 0$ on `laplaceHalfPlane R⁻¹`)**: if $f$
is holomorphic on `laplaceHalfPlane R⁻¹` ($R > 0$) with uniform Gevrey-$1$ expansion $(c_n)$, then
there exist $\varepsilon > 0$ and $\varphi$ holomorphic on `rayTube 0 ε` of exponential type
$\le 2 / R$ expanding as $\sum \frac{\xi^n}{n!} c_{n+1}$ at $0$ with
$f(z) = c_0 + \mathcal{L}_0 \varphi(z)$ on `laplaceHalfPlane (R / 2)⁻¹`. -/
theorem exists_borelTransform_of_hasUniformGevrey1On_laplaceHalfPlane {R : ℝ} (hR : 0 < R)
    {f : ℂ → E} {c : ℕ → E} (hf_diff : DifferentiableOn ℂ f (laplaceHalfPlane R⁻¹))
    (hf_gev : HasUniformGevrey1On (laplaceHalfPlane R⁻¹) f c) : ∃ ε > 0, ∃ M₀ L : ℝ,
      L ≤ 2 / R ∧ ∃ φ : ℂ → E, DifferentiableOn ℂ φ (rayTube 0 ε) ∧
      (∀ ξ ∈ rayTube 0 ε, ‖φ ξ‖ ≤ M₀ * Real.exp (L * ‖ξ‖)) ∧ (∀ ξ ∈ Metric.ball 0 ε,
        HasSum (fun n : ℕ ↦ (ξ ^ n / (n.factorial : ℂ)) • c (n + 1)) (φ ξ)) ∧
      ∀ z ∈ laplaceHalfPlane (R / 2)⁻¹, f z = c 0 + laplaceTransformDir 0 φ z := by
  have hdisc : borelDisc 0 R = laplaceHalfPlane R⁻¹ := by
    rw [borelDisc_zero_eq_laplaceHalfPlane, one_div]
  have hdisc2 : borelDisc 0 (R / 2) = laplaceHalfPlane (R / 2)⁻¹ := by
    rw [borelDisc_zero_eq_laplaceHalfPlane, one_div]
  rw [← hdisc] at hf_diff hf_gev
  obtain ⟨ε, hε, M₀, L, hLR, φ, hφ_diff, hφ_exp, hφ_sum, hrec⟩ :=
    exists_borelTransform_of_hasUniformGevrey1On_borelDisc hR hf_diff hf_gev
  exact ⟨ε, hε, M₀, L, hLR, φ, hφ_diff, hφ_exp, hφ_sum,
    fun z hz ↦ hrec z (hdisc2 ▸ hz)⟩

omit [CompleteSpace E] in
private lemma borelDisc_slice_diff {U : Set ℂ} {θ R : ℝ} {f : ℂ × ℂ → E} (hf_diff :
    DifferentiableOn ℂ f (U ×ˢ borelDisc θ R)) {x : ℂ} (hx : x ∈ U) : DifferentiableOn ℂ
    (fun z ↦ f (x, z)) (borelDisc θ R) := hf_diff.comp
  ((differentiable_const x).prodMk differentiable_id).differentiableOn fun _ hz ↦ ⟨hx, hz⟩

private lemma differentiableOn_borelVerticalDeriv_param {U : Set ℂ} (hU : IsOpen U) {θ R C M : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hM : 0 < M) {f : ℂ × ℂ → E} {c : ℂ → ℕ → E}
    (hf_diff : DifferentiableOn ℂ f (U ×ˢ borelDisc θ R))
    (hf_gev : ∀ x ∈ U, HasGevrey1Bound θ R C M (fun z ↦ f (x, z)) (c x)) :
    ∀ (n : ℕ) {t₀ : ℝ}, 0 ≤ t₀ → DifferentiableOn ℂ
      (fun x : ℂ ↦ borelVerticalDeriv θ (2 / R) (fun z ↦ f (x, z)) (c x) n t₀) U := by
  have hc_diff := differentiableOn_gevreyCoeff hU hR hf_diff hf_gev
  have hσ : 1 / R < 2 / R := div_lt_div_of_pos_right one_lt_two hR; intro n t₀ ht₀
  obtain ⟨hint_sq, _⟩ := integrable_and_integral_inv_sq_add (by positivity : 0 < 2 / R)
  rw [show (fun x : ℂ ↦ borelVerticalDeriv θ (2 / R) (fun z ↦ f (x, z)) (c x) n t₀) = fun x : ℂ ↦
      c x (n + 1) + (Complex.exp (-((n + 1 : ℂ) * (θ : ℂ) * Complex.I)) / (2 * Real.pi : ℂ)) •
        ∫ s : ℝ, borelVerticalIntegrand θ (2 / R) (fun z ↦ f (x, z)) (c x) n t₀ s from
    funext fun x ↦ by rw [borelVerticalDeriv_apply]; rfl]
  refine (hc_diff (n + 1)).add (DifferentiableOn.const_smul (fun x₀ hx₀ ↦ ?_) _)
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let F : ℂ → ℝ → E := fun x s ↦ borelVerticalIntegrand θ (2 / R) (fun z ↦ f (x, z)) (c x) n t₀ s
  have hF_diff : ∀ s : ℝ, DifferentiableOn ℂ (fun x : ℂ ↦ F x s) U := fun s ↦
    (((hf_diff.comp (differentiable_id.prodMk (differentiable_const _)).differentiableOn
      fun x hx ↦ ⟨hx, mem_borelDisc_div_line hR hσ s⟩).sub
      (DifferentiableOn.fun_sum fun k _ ↦ (hc_diff k).const_smul _)).const_smul _).const_smul _
  have hF'_meas : AEStronglyMeasurable (fun s : ℝ ↦ deriv (fun y : ℂ ↦ F y s) x₀) volume := by
    let h : ℕ → ℂ := fun m ↦ ((min (δ / 2) 1 / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ)
    refine aestronglyMeasurable_of_tendsto_ae (f := fun m s ↦ (h m)⁻¹ • (F (x₀ + h m) s - F x₀ s))
      atTop (fun m ↦ (continuous_const.smul ((borelVerticalIntegrand_continuous hR hσ
        (borelDisc_slice_diff hf_diff (hδU (Metric.mem_ball.mpr (by
          rw [dist_eq_norm, add_sub_cancel_left]; dsimp [h]
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact (div_le_self (lt_min (half_pos hδ) zero_lt_one).le (Nat.one_le_cast.mpr
            (Nat.succ_pos m))).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ)))))) n
          t₀).sub (borelVerticalIntegrand_continuous hR hσ (borelDisc_slice_diff hf_diff hx₀) n
          t₀))).aestronglyMeasurable) (Eventually.of_forall fun s ↦ ?_)
    have hd0 := ((hF_diff s).differentiableAt (hU.mem_nhds hx₀)).hasDerivAt; rw [hd0.deriv]
    exact hd0.tendsto_slope_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_ofReal.tendsto' 0 0 (by simp) |>.comp ((tendsto_const_nhds (x := min
        (δ / 2) 1)).div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat
        1)))) (Eventually.of_forall fun m ↦ Complex.ofReal_ne_zero.mpr (div_pos (lt_min (half_pos
        hδ) zero_lt_one) (Nat.cast_pos.mpr (Nat.succ_pos m))).ne'))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x₀ (half_pos hδ))
    (Filter.Eventually.mono (Metric.ball_mem_nhds x₀ (half_pos hδ)) fun x hx ↦
      (borelVerticalIntegrand_continuous hR hσ (borelDisc_slice_diff hf_diff (hδU
        (Metric.ball_subset_ball (half_le_self hδ.le) hx))) n t₀).aestronglyMeasurable)
    (borelVerticalIntegrand_integrable hR hC hM hσ (borelDisc_slice_diff hf_diff hx₀)
      (hf_gev x₀ hx₀) n t₀) hF'_meas (Eventually.of_forall fun s x hx ↦ by
      have hsub : Metric.ball x (δ / 2) ⊆ U :=
        (Metric.ball_subset_ball' (by have := Metric.mem_ball.mp hx; linarith)).trans hδU
      rw [norm_deriv_eq_norm_fderiv]; exact (TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
        ((hF_diff s).mono hsub) (half_pos hδ) fun y hy ↦ borelVerticalIntegrand_norm_le
        hR hC hM hσ (hf_gev y (hsub hy)) n t₀ s).trans_eq (by ring))
    (hint_sq.const_mul (4 / δ * (Real.exp (t₀ * (2 / R)) * C * M ^ (n + 2) * ((n + 2).factorial :
      ℝ)))) (Eventually.of_forall fun s x hx ↦ ((hF_diff s).differentiableAt (hU.mem_nhds (hδU
      (Metric.ball_subset_ball (half_le_self hδ.le) hx)))).hasDerivAt)
    ).2.differentiableAt.differentiableWithinAt

/-- **Parametric Holomorphy of the Analytic Borel Transform**: if $U \subseteq \mathbb{C}$ is
open, $f$ is holomorphic on $U \times \mathrm{borelDisc}\,\theta\,R$, and $f(x, \cdot)$ admits a
uniform Gevrey-$1$ expansion $(c_k(x))$ with $(C, M)$ uniform in $x \in U$, then
$(x, \xi) \mapsto \mathcal{B}_\theta[f(x, \cdot)](\xi)$ is holomorphic on
$U \times \mathrm{rayTube}\,\theta\,(2 M)^{-1}$. -/
theorem differentiableOn_analyticBorelTransform_param {U : Set ℂ} (hU : IsOpen U) {θ R C M : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hM : 0 < M) {f : ℂ × ℂ → E} {c : ℂ → ℕ → E}
    (hf_diff : DifferentiableOn ℂ f (U ×ˢ borelDisc θ R)) (hf_gev : ∀ x ∈ U, ∀ n : ℕ,
      ∀ z ∈ borelDisc θ R, ‖f (x, z) - ∑ k ∈ Finset.range n, z ^ k • c x k‖ ≤
        C * M ^ n * (n.factorial : ℝ) * ‖z‖ ^ n) : DifferentiableOn ℂ
      (fun p : ℂ × ℂ ↦ analyticBorelTransform θ R (fun z ↦ f (p.1, z)) (c p.1) p.2)
      (U ×ˢ rayTube θ (1 / (2 * M))) := by
  have hB_diff := differentiableOn_borelVerticalDeriv_param hU hR hC hM hf_diff hf_gev
  rintro ⟨x₀, ξ₀⟩ ⟨hx₀, hξ₀⟩; set uθ : ℂ := eI θ; set uθ_inv : ℂ := eNegI θ; set η₀ := uθ_inv * ξ₀
  have hη₀ : η₀ ∈ rayTube 0 (1 / (2 * M)) := mem_rayTube_rotate_iff.mp hξ₀
  let t₀ : ℝ := max η₀.re 0; let δ := min ((1 / (2 * M) - ‖η₀ - (t₀ : ℂ)‖) / 2) (1 / (4 * M))
  have hδ : 0 < δ :=
    lt_min (by linarith [norm_sub_proj_lt_of_mem_rayTube_zero hη₀]) (by positivity)
  let V : Set (ℂ × ℂ) := U ×ˢ Metric.ball ξ₀ δ
  have hV_open : IsOpen V := hU.prod Metric.isOpen_ball
  let term : ℕ → ℂ × ℂ → E := fun n p ↦ (((p.2 - (t₀ : ℂ) * uθ) ^ n / (n.factorial : ℂ)) •
    borelVerticalDeriv θ (2 / R) (fun z ↦ f (p.1, z)) (c p.1) n t₀)
  have hη_near : ∀ {ξ : ℂ}, ξ ∈ Metric.ball ξ₀ δ → uθ_inv * ξ ∈ Metric.ball η₀ δ := fun {ξ} hξ ↦
    by rw [Metric.mem_ball, dist_eq_norm] at hξ ⊢; rwa [show uθ_inv * ξ - η₀ = uθ_inv *
      (ξ - ξ₀) by dsimp [η₀]; ring, norm_mul, norm_cexp_neg_mul_I, one_mul]
  have hrot_x : ∀ {x : ℂ}, x ∈ U → DifferentiableOn ℂ (fun w ↦ f (x, uθ * w)) (borelDisc 0 R) ∧
      HasGevrey1Bound 0 R C M (fun w ↦ f (x, uθ * w)) (fun k ↦ uθ ^ k • c x k) := fun {x} hx ↦
    rotate_to_zero_setup (borelDisc_slice_diff hf_diff hx) (hf_gev x hx)
  have hV_diff := (tendstoUniformlyOn_tsum_nat (f := term) (borelSeriesMajorant_summable (R := R)
    (C := C) (t := t₀) (r := 1 / (2 * M)) hM (by positivity) (one_div_lt_one_div_of_lt hM
    (by linarith))) fun n ⟨x, ξ⟩ ⟨hx, hξ⟩ ↦ by
      obtain ⟨hgx_diff, hgx_gev⟩ := hrot_x hx
      rw [show term n (x, ξ) = _ from borelTerm_rotate θ (2 / R) (fun z ↦ f (x, z)) (c x) n t₀ ξ,
        norm_smul, norm_cexp_neg_mul_I, one_mul]
      exact (borelPowerSeries_term_norm_le hR hC hM (by positivity) hgx_diff hgx_gev n n
        (Or.inl rfl) (analyticBorelTransform_zero_eq_borelPowerSeries_near hR hC hM hgx_diff
          hgx_gev hη₀ (hη_near hξ)).1.le)).differentiableOn (Eventually.of_forall fun N ↦
      DifferentiableOn.fun_sum fun n _ ↦ ((by fun_prop : DifferentiableOn ℂ
        (fun p : ℂ × ℂ ↦ (p.2 - (t₀ : ℂ) * uθ) ^ n / (n.factorial : ℂ)) V).smul
        ((hB_diff n (le_max_right _ _)).comp differentiableOn_fst fun p hp ↦ hp.1))) hV_open
  refine ((hV_diff.differentiableAt (hV_open.mem_nhds ⟨hx₀, Metric.mem_ball_self hδ⟩)
    ).congr_of_eventuallyEq (Filter.Eventually.mono (hV_open.mem_nhds
      ⟨hx₀, Metric.mem_ball_self hδ⟩) fun ⟨x, ξ⟩ ⟨hx, hξ⟩ ↦ by
      obtain ⟨hgx_diff, hgx_gev⟩ := hrot_x hx
      rw [analyticBorelTransform_rotate, (analyticBorelTransform_zero_eq_borelPowerSeries_near
        hR hC hM hgx_diff hgx_gev hη₀ (hη_near hξ)).2]; dsimp [borelPowerSeries]
      rw [← tsum_const_smul'' uθ_inv]; exact tsum_congr fun n ↦ (borelTerm_rotate θ (2 / R)
        (fun z ↦ f (x, z)) (c x) n t₀ ξ).symm)).differentiableWithinAt

end MainTheorems

end Asymptotics
