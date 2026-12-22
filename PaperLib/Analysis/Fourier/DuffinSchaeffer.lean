module

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Fourier.BandLimited
import Mathlib.Analysis.Complex.JensenFormula
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Complex.PhragmenLindelof.Basic

/-!
# The Duffin–Schaeffer Nonharmonic Fourier Frame Theorem

This module proves the Duffin–Schaeffer (1952) nonharmonic Fourier frame theorem on
$L^2([-\pi, \pi], \mathbb{C})$: every uniformly discrete sequence $(x_j)_{j \in \mathbb{Z}}$ in
$\mathbb{R}$ with uniform density strictly exceeding the Nyquist rate $1$, i.e. satisfying
$|x_j - x_k| \ge \alpha > 0$ ($j \ne k$) and $|x_j - j\varepsilon| \le L$ for fixed
$0 < \varepsilon < 1$, generates a Hilbert frame $(e^{i x_j t})_{j \in \mathbb{Z}}$ in
$L^2([-\pi, \pi], \mathbb{C})$ with frame bounds $0 < A \le B$ depending only on
$(\alpha, L, \varepsilon)$.

The proof uses only standard Lean axioms and follows the
Beurling–Jensen–Montel–Phragmén–Lindelöf
architecture:
1. **Bessel upper bound**: the Fourier–Laplace transform
   $F_u(z) = \int_{-\pi}^{\pi} e^{-izt} u(t)\,dt$ satisfies Plancherel identities on $\mathbb{R}$
   for both $F_u$ and $F_u'$; a 1D Sobolev evaluation estimate on pairwise disjoint intervals
   $(x_j - \alpha/2, x_j + \alpha/2)$ gives the uniform Bessel bound
   $B(\alpha) = 4\pi(\alpha^{-1} + \alpha\pi^2)$.
2. **Beurling uniqueness**: Jensen's formula on closed disks $\overline{B}(0, R)$ together with an
   explicit telescoping zero-sum lower bound forces any entire function of exponential type
   $\sigma < \pi / \varepsilon$ vanishing on a uniform-density sequence to vanish identically.
3. **Uniform $L^\infty$ sampling**: rescaling via the upper/lower half-plane Phragmén–Lindelöf
   principle and passing to a locally uniform Montel limit and Tychonoff sequence limit yields a
   uniform constant $C(\alpha, L, \varepsilon) > 0$ controlling $\sup_{\mathbb{R}} |F|$ by
   $\sup_j |F(x_j)|$ for entire functions of exponential type
   $\sigma = \frac{\pi}{2}(1 + \varepsilon^{-1})$.
4. **Lower $L^2$ frame bound**: multiplying $F_u$ by the entire sinc window
   $h(z - s) = \mathrm{sinc}((\sigma - \pi)(z - s))$ and integrating over $s \in \mathbb{R}$ via
   Tonelli and Plancherel yields the uniform lower frame bound $A(\alpha, L, \varepsilon) > 0$.

## Main declarations

* `Fourier.expIccPiLp`: complex exponential $t \mapsto e^{ixt}$ as an element of
  `Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi))`, with `memLp_expIccPi`, `_def`,
  `coeFn_expIccPiLp`, `inner_expIccPiLp_eq_integral`, `norm_expIccPiLp_sq`, and
  `expIccPiLp_ne_zero`.
* `Fourier.IsUniformDensitySeq`: predicate encoding $\alpha$-separation and $L$-bounded deviation
  from the oversampled lattice $j \mapsto j\varepsilon$, with `_def`, `_iff`, monotonicity, and
  perturbation stability.
* `Fourier.isBesselFamily_expIccPiLp_of_separated`: uniform Bessel upper bound for any
  $\alpha$-separated real sequence.
* `Fourier.eq_zero_of_differentiable_exp_type_of_isUniformDensitySeq`: Beurling uniqueness theorem
  for entire functions of exponential type $\sigma < \pi / \varepsilon$.
* `Fourier.exists_sup_sampling_bound_of_isUniformDensitySeq`: uniform $L^\infty$ sampling
  inequality on entire functions of exponential type $\frac{\pi}{2}(1 + \varepsilon^{-1})$.
* `Fourier.exists_frame_bounds_duffinSchaeffer`: the Duffin–Schaeffer nonharmonic Fourier frame
  theorem with uniform bounds depending only on $(\alpha, L, \varepsilon)$.
* `Fourier.exists_frame_bounds_duffinSchaeffer_perturbation`: uniform perturbation stability for
  $t_j \in [x_j - \delta, x_j + \delta]$ with $0 < \delta < \alpha / 2$.
* `Fourier.isUniformDensitySeq_half_lattice`, `Fourier.exists_frame_bounds_half_lattice`,
  `Fourier.not_isUniformDensitySeq_const`, `Fourier.not_isBesselFamily_expIccPiLp_zero`,
  `Fourier.not_isHilbertFrame_expIccPiLp_zero`: nontrivial positive and negative witnesses.
-/

public noncomputable section

open MeasureTheory Complex Real Set Filter Topology Metric
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Fourier

/-! ### Complex exponentials in `L²([-π, π], ℂ)` and uniform-density sequences -/

section Defs

private lemma isFiniteMeasure_iccPi :
    IsFiniteMeasure (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
  ⟨by simp⟩

/-- Square-integrability of `t ↦ exp (i x t)` on `[-π, π]`. -/
theorem memLp_expIccPi (x : ℝ) :
    MemLp (fun t : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))) 2
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := by
  have := isFiniteMeasure_iccPi
  refine MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun t ↦ ?_)
  rw [Complex.norm_exp, show (Complex.I * (x : ℂ) * (t : ℂ)).re = 0 by simp, Real.exp_zero]

/-- The complex exponential `t ↦ exp (i x t)` viewed as an element of
`Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi))`. -/
def expIccPiLp (x : ℝ) : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
  (memLp_expIccPi x).toLp _

/-- Definitional equation for `Fourier.expIccPiLp`. -/
theorem expIccPiLp_def (x : ℝ) :
    expIccPiLp x =
      (memLp_expIccPi x).toLp (fun t : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))) := by rfl

/-- Almost-everywhere evaluation of `Fourier.expIccPiLp` on `[-π, π]`. -/
theorem coeFn_expIccPiLp (x : ℝ) :
    (expIccPiLp x : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)]
      fun t : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) :=
  (memLp_expIccPi x).coeFn_toLp

/-- Inner product identity `⟪expIccPiLp x, u⟫_ℂ = ∫ t in [-π, π], exp (-i x t) * u t`. -/
theorem inner_expIccPiLp_eq_integral (x : ℝ)
    (u : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi))) :
    ⟪expIccPiLp x, u⟫_ℂ =
      ∫ t in Set.Icc (-Real.pi) Real.pi, Complex.exp (-Complex.I * (x : ℂ) * (t : ℂ)) * u t := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_expIccPiLp x] with t ht
  rw [ht, RCLike.inner_apply, ← Complex.exp_conj]; simp [mul_comm]

/-- Squared `L²([-π, π])` norm `‖expIccPiLp x‖ ^ 2 = 2 * π`. -/
@[simp, grind =]
theorem norm_expIccPiLp_sq (x : ℝ) : ‖expIccPiLp x‖ ^ 2 = 2 * Real.pi := by
  have hre : ‖expIccPiLp x‖ ^ 2 = RCLike.re ⟪expIccPiLp x, expIccPiLp x⟫_ℂ :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) (expIccPiLp x)).symm
  rw [hre, inner_expIccPiLp_eq_integral]
  have hint :
      (∫ t in Set.Icc (-Real.pi) Real.pi,
        Complex.exp (-Complex.I * (x : ℂ) * (t : ℂ)) * (expIccPiLp x) t) =
      ∫ _ in Set.Icc (-Real.pi) Real.pi, (1 : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_expIccPiLp x] with t ht
    rw [ht, ← Complex.exp_add,
      show -Complex.I * (x : ℂ) * (t : ℂ) + Complex.I * (x : ℂ) * (t : ℂ) = 0 by ring,
      Complex.exp_zero]
  rw [hint, setIntegral_const, Complex.real_smul, mul_one,
    Real.volume_real_Icc_of_le (by linarith [Real.pi_pos])]
  simp [two_mul]

/-- Every complex exponential `expIccPiLp x` is a nonzero element of `L²([-π, π], ℂ)`. -/
theorem expIccPiLp_ne_zero (x : ℝ) : expIccPiLp x ≠ 0 := fun h ↦ by
  have hsq := norm_expIccPiLp_sq x
  rw [h, norm_zero, zero_pow two_ne_zero] at hsq
  linarith [Real.pi_pos]

/-- A real sequence `x : ℤ → ℝ` is an `(α, L, ε)`-uniform-density sequence if distinct terms are
separated by at least `α` and every term lies within distance `L` of `j * ε`. -/
def IsUniformDensitySeq (α L ε : ℝ) (x : ℤ → ℝ) : Prop :=
  (∀ j k : ℤ, j ≠ k → α ≤ |x j - x k|) ∧ (∀ j : ℤ, |x j - (j : ℝ) * ε| ≤ L)

/-- Definitional equation for `Fourier.IsUniformDensitySeq`. -/
theorem isUniformDensitySeq_def (α L ε : ℝ) (x : ℤ → ℝ) :
    IsUniformDensitySeq α L ε x =
      ((∀ j k : ℤ, j ≠ k → α ≤ |x j - x k|) ∧ (∀ j : ℤ, |x j - (j : ℝ) * ε| ≤ L)) := by rfl

/-- Characterization of `Fourier.IsUniformDensitySeq`. -/
@[simp, grind =]
theorem isUniformDensitySeq_iff {α L ε : ℝ} {x : ℤ → ℝ} :
    IsUniformDensitySeq α L ε x ↔
      (∀ j k : ℤ, j ≠ k → α ≤ |x j - x k|) ∧ (∀ j : ℤ, |x j - (j : ℝ) * ε| ≤ L) := by rfl

/-- Separation bound `α ≤ |x j - x k|` for `j ≠ k`. -/
theorem IsUniformDensitySeq.sep {α L ε : ℝ} {x : ℤ → ℝ} (hx : IsUniformDensitySeq α L ε x)
    {j k : ℤ} (hjk : j ≠ k) : α ≤ |x j - x k| := hx.1 j k hjk

/-- Lattice deviation bound `|x j - j * ε| ≤ L`. -/
theorem IsUniformDensitySeq.dev {α L ε : ℝ} {x : ℤ → ℝ} (hx : IsUniformDensitySeq α L ε x)
    (j : ℤ) : |x j - (j : ℝ) * ε| ≤ L := hx.2 j

/-- Monotonicity of `IsUniformDensitySeq` in decreasing `α` and increasing `L`. -/
theorem IsUniformDensitySeq.mono {α α' L L' ε : ℝ} {x : ℤ → ℝ}
    (hx : IsUniformDensitySeq α L ε x) (hα : α' ≤ α) (hL : L ≤ L') :
    IsUniformDensitySeq α' L' ε x :=
  ⟨fun j k hjk ↦ hα.trans (hx.1 j k hjk), fun j ↦ (hx.2 j).trans hL⟩

/-- Bounded perturbation stability of `IsUniformDensitySeq`. -/
theorem IsUniformDensitySeq.perturb {α L ε δ : ℝ} {x t : ℤ → ℝ}
    (hx : IsUniformDensitySeq α L ε x) (ht : ∀ j : ℤ, t j ∈ Set.Icc (x j - δ) (x j + δ)) :
    IsUniformDensitySeq (α - 2 * δ) (L + δ) ε t := by
  have hd : ∀ j : ℤ, |t j - x j| ≤ δ := fun j ↦
    abs_le.mpr ⟨by linarith [(ht j).1], by linarith [(ht j).2]⟩
  refine ⟨fun j k hjk ↦ ?_, fun j ↦ ?_⟩
  · have htri : |x j - x k| ≤ |t j - x j| + |t j - t k| + |t k - x k| := by
      rw [show x j - x k = -(t j - x j) + (t j - t k) + (t k - x k) by ring]
      calc |-(t j - x j) + (t j - t k) + (t k - x k)|
          ≤ |-(t j - x j) + (t j - t k)| + |t k - x k| := abs_add_le _ _
        _ ≤ |-(t j - x j)| + |t j - t k| + |t k - x k| := by gcongr; exact abs_add_le _ _
        _ = |t j - x j| + |t j - t k| + |t k - x k| := by rw [abs_neg]
    linarith [hx.1 j k hjk, hd j, hd k]
  · calc |t j - (j : ℝ) * ε| = |(t j - x j) + (x j - (j : ℝ) * ε)| := by ring_nf
      _ ≤ |t j - x j| + |x j - (j : ℝ) * ε| := abs_add_le _ _
      _ ≤ L + δ := by linarith [hd j, hx.2 j]

end Defs

/-! ### Fourier–Laplace transform, Plancherel identities, and Bessel upper bound -/

section BesselBound

private lemma norm_exp_I_mul_le {c R : ℝ} (z : ℂ) {t : ℝ} (ht : t ∈ Set.Icc (-R) R) :
    ‖Complex.exp ((c : ℂ) * Complex.I * z * (t : ℂ))‖ ≤ Real.exp (|c| * R * |z.im|) := by
  rw [Complex.norm_exp, show ((c : ℂ) * Complex.I * z * (t : ℂ)).re = -c * z.im * t by simp]
  refine Real.exp_le_exp.mpr ?_
  calc -c * z.im * t ≤ |-c * z.im * t| := le_abs_self _
    _ = |c| * |z.im| * |t| := by rw [abs_mul, abs_mul, abs_neg]
    _ ≤ |c| * |z.im| * R := mul_le_mul_of_nonneg_left (abs_le.mpr ht) (by positivity)
    _ = |c| * R * |z.im| := by ring

/-- Shared parametric differentiation lemma for compactly supported exponential integrals
`z ↦ ∫ t in [-R, R], exp (c * I * z * t) * f t`. -/
private lemma hasDerivAt_integral_exp_I_mul {c R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℂ}
    (hf : Integrable f (volume.restrict (Set.Icc (-R) R))) (z₀ : ℂ) :
    HasDerivAt
      (fun z : ℂ ↦ ∫ t in Set.Icc (-R) R, Complex.exp ((c : ℂ) * Complex.I * z * (t : ℂ)) * f t)
      (∫ t in Set.Icc (-R) R,
        ((c : ℂ) * Complex.I * (t : ℂ)) * Complex.exp ((c : ℂ) * Complex.I * z₀ * (t : ℂ)) * f t)
      z₀ := by
  let μ := (volume : Measure ℝ).restrict (Set.Icc (-R) R)
  let F : ℂ → ℝ → ℂ := fun z t ↦ Complex.exp ((c : ℂ) * Complex.I * z * (t : ℂ)) * f t
  let F' : ℂ → ℝ → ℂ := fun z t ↦
    ((c : ℂ) * Complex.I * (t : ℂ)) * Complex.exp ((c : ℂ) * Complex.I * z * (t : ℂ)) * f t
  let bound : ℝ → ℝ := fun t ↦ |c| * R * Real.exp (|c| * R * (|z₀.im| + 1)) * ‖f t‖
  have h_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) μ :=
    Eventually.of_forall fun _ ↦
      (Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable
  have h_int : Integrable (F z₀) μ := by
    refine (hf.norm.const_mul (Real.exp (|c| * R * |z₀.im|))).mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_exp_I_mul_le z₀ ht) (norm_nonneg _)
  have h_meas' : AEStronglyMeasurable (F' z₀) μ :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball z₀ 1, ‖F' z t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht z hz
    have hz_im : |z.im| ≤ |z₀.im| + 1 := by
      have h1 : |z.im - z₀.im| ≤ 1 := by
        calc |z.im - z₀.im| = |(z - z₀).im| := by simp
          _ ≤ ‖z - z₀‖ := Complex.abs_im_le_norm _
          _ ≤ 1 := by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hz).le
      calc |z.im| = |(z.im - z₀.im) + z₀.im| := by ring_nf
        _ ≤ |z.im - z₀.im| + |z₀.im| := abs_add_le _ _
        _ ≤ |z₀.im| + 1 := by linarith
    have h1 : ‖(c : ℂ) * Complex.I * (t : ℂ)‖ ≤ |c| * R := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ht) (abs_nonneg _)
    have h2 : ‖Complex.exp ((c : ℂ) * Complex.I * z * (t : ℂ))‖ ≤
        Real.exp (|c| * R * (|z₀.im| + 1)) :=
      (norm_exp_I_mul_le z ht).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz_im (by positivity)))
    dsimp only [F', bound]
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) (norm_nonneg _)
  have h_diff : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (fun w ↦ F w t) (F' z t) z :=
    Eventually.of_forall fun t z _ ↦ by
      have hlin : HasDerivAt (fun w : ℂ ↦ (c : ℂ) * Complex.I * w * (t : ℂ))
          ((c : ℂ) * Complex.I * (t : ℂ)) z := by
        simpa [mul_assoc, mul_comm] using
          ((hasDerivAt_id z).const_mul ((c : ℂ) * Complex.I)).mul_const (t : ℂ)
      simpa [F, F', mul_assoc, mul_comm, mul_left_comm] using hlin.cexp.mul_const (f t)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ zero_lt_one) h_meas h_int h_meas' h_bound (hf.norm.const_mul _)
    h_diff).2

private def fourierLaplace
    (u : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi))) (z : ℂ) : ℂ :=
  ∫ t in Set.Icc (-Real.pi) Real.pi, Complex.exp (-Complex.I * z * (t : ℂ)) * u t

private lemma integrable_u_iccPi
    (u : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi))) :
    Integrable (u : ℝ → ℂ) (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := by
  have := isFiniteMeasure_iccPi
  exact (Lp.memLp u).integrable one_le_two

private lemma norm_fourierLaplace_le
    (u : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi))) (z : ℂ) :
    ‖fourierLaplace u z‖ ≤
      (∫ t in Set.Icc (-Real.pi) Real.pi, ‖u t‖) * Real.exp (Real.pi * |z.im|) := by
  have hint := (integrable_u_iccPi u).norm
  have hpt : ∀ᵐ (t : ℝ) ∂(volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi),
      ‖Complex.exp (-Complex.I * z * (t : ℂ)) * u t‖ ≤ Real.exp (Real.pi * |z.im|) * ‖u t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul]
    have h1 := norm_exp_I_mul_le (c := -1) z ht
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, abs_neg, abs_one, one_mul] at h1
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  calc ‖fourierLaplace u z‖
      ≤ ∫ t in Set.Icc (-Real.pi) Real.pi, ‖Complex.exp (-Complex.I * z * (t : ℂ)) * u t‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Icc (-Real.pi) Real.pi, Real.exp (Real.pi * |z.im|) * ‖u t‖ :=
        integral_mono_ae ((hint.const_mul _).mono'
          (((Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable u)).norm)
          (hpt.mono fun _ h ↦ by simpa using h)) (hint.const_mul _) hpt
    _ = (∫ t in Set.Icc (-Real.pi) Real.pi, ‖u t‖) * Real.exp (Real.pi * |z.im|) := by
        rw [integral_const_mul, mul_comm]

private lemma hasDerivAt_fourierLaplace
    (u : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi))) (z₀ : ℂ) :
    HasDerivAt (fourierLaplace u)
      (∫ t in Set.Icc (-Real.pi) Real.pi,
        (-Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * z₀ * (t : ℂ)) * u t) z₀ := by
  have hd := hasDerivAt_integral_exp_I_mul (c := -1) Real.pi_pos.le (integrable_u_iccPi u) z₀
  have hEq : (fun z : ℂ ↦ ∫ t in Set.Icc (-Real.pi) Real.pi,
      Complex.exp (((-1 : ℝ) : ℂ) * Complex.I * z * (t : ℂ)) * u t) = fourierLaplace u := by
    ext z; dsimp only [fourierLaplace]
    exact integral_congr_ae (.of_forall fun t ↦ by push_cast; ring_nf)
  rw [hEq] at hd
  convert hd using 1
  exact integral_congr_ae (.of_forall fun t ↦ by push_cast; ring_nf)

private lemma lp_iccPi_norm_sq
    (u : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi))) :
    ‖u‖ ^ 2 = ∫ t in Set.Icc (-Real.pi) Real.pi, ‖u t‖ ^ 2 := by
  rw [(inner_self_eq_norm_sq (𝕜 := ℂ) u).symm, L2.inner_def,
    ← integral_re (L2.integrable_inner u u)]
  exact integral_congr_ae (.of_forall fun t ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (u t))

private lemma indicator_fourier_plancherel
    {f : ℝ → ℂ} (hf_int : Integrable f (volume.restrict (Set.Icc (-Real.pi) Real.pi)))
    (hf_lp : MemLp f 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi))) :
    Integrable (fun s : ℝ ↦
        ‖∫ t in Set.Icc (-Real.pi) Real.pi,
          Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ)) * f t‖ ^ 2) volume ∧
    (∫ s : ℝ,
        ‖∫ t in Set.Icc (-Real.pi) Real.pi,
          Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ)) * f t‖ ^ 2) =
      2 * Real.pi * ∫ t in Set.Icc (-Real.pi) Real.pi, ‖f t‖ ^ 2 := by
  let f₀ : ℝ → ℂ := (Set.Icc (-Real.pi) Real.pi).indicator f
  have hf₀_int : Integrable f₀ volume := (integrable_indicator_iff measurableSet_Icc).mpr hf_int
  have hf₀_lp : MemLp f₀ 2 volume := by
    have hsq : Integrable (fun t : ℝ ↦ ‖f t‖ ^ 2) (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
      (memLp_two_iff_integrable_sq_norm hf_lp.aestronglyMeasurable).mp hf_lp
    refine (memLp_two_iff_integrable_sq_norm hf₀_int.aestronglyMeasurable).mpr
      (((integrable_indicator_iff measurableSet_Icc).mpr hsq).congr (.of_forall fun t ↦ ?_))
    by_cases ht : t ∈ Set.Icc (-Real.pi) Real.pi <;> simp [f₀, ht]
  have hbf : ∀ s : ℝ,
      bochnerFourier f₀ s =
        ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
          ∫ t in Set.Icc (-Real.pi) Real.pi,
            Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ)) * f t := by
    intro s
    rw [bochnerFourier_def, show (Module.finrank ℝ ℝ : ℝ) = 1 by simp]
    congr 1; rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Icc (-Real.pi) Real.pi
    · simp only [f₀, Set.indicator_of_mem ht, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      congr 2; push_cast; ring
    · simp [f₀, ht]
  have hbf_lp := hf₀_int.memLp_bochnerFourier_two hf₀_lp
  have hbf_sq_int : Integrable (fun s : ℝ ↦ ‖bochnerFourier f₀ s‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hbf_lp.aestronglyMeasurable).mp hbf_lp
  have hbf_planch := hf₀_int.integral_norm_sq_bochnerFourier_eq hf₀_lp
  have hscale : ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) ^ 2 = (2 * Real.pi)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have h1 : (-(1 : ℝ) / 2) * (2 : ℕ) = -1 := by norm_num
    rw [h1, Real.rpow_neg_one]
  have hnorm_bf : ∀ s : ℝ, ‖bochnerFourier f₀ s‖ ^ 2 = (2 * Real.pi)⁻¹ *
      ‖∫ t in Set.Icc (-Real.pi) Real.pi,
        Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ)) * f t‖ ^ 2 := fun s ↦ by
    rw [hbf s, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_pow, hscale]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine ⟨(hbf_sq_int.const_mul (2 * Real.pi)).congr (.of_forall fun s ↦ by
    dsimp only; rw [hnorm_bf s, ← mul_assoc, mul_inv_cancel₀ h2pi, one_mul]), ?_⟩
  have hR : ∫ t : ℝ, ‖f₀ t‖ ^ 2 = ∫ t in Set.Icc (-Real.pi) Real.pi, ‖f t‖ ^ 2 := by
    rw [← integral_indicator measurableSet_Icc]
    exact integral_congr_ae (.of_forall fun t ↦ by
      by_cases ht : t ∈ Set.Icc (-Real.pi) Real.pi <;> simp [f₀, ht])
  have hL : ∫ s : ℝ, ‖bochnerFourier f₀ s‖ ^ 2 = (2 * Real.pi)⁻¹ * ∫ s : ℝ,
      ‖∫ t in Set.Icc (-Real.pi) Real.pi,
        Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ)) * f t‖ ^ 2 := by
    simp_rw [hnorm_bf]; exact integral_const_mul _ _
  rw [hL, hR] at hbf_planch
  calc ∫ s : ℝ, ‖∫ t in Set.Icc (-Real.pi) Real.pi,
        Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ)) * f t‖ ^ 2
      = (2 * Real.pi) * ((2 * Real.pi)⁻¹ * ∫ s : ℝ, ‖∫ t in Set.Icc (-Real.pi) Real.pi,
          Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ)) * f t‖ ^ 2) := by
        rw [← mul_assoc, mul_inv_cancel₀ h2pi, one_mul]
    _ = 2 * Real.pi * ∫ t in Set.Icc (-Real.pi) Real.pi, ‖f t‖ ^ 2 := by rw [hbf_planch]

private lemma fourierLaplace_plancherel
    (u : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi))) :
    Integrable (fun s : ℝ ↦ ‖fourierLaplace u (s : ℂ)‖ ^ 2) volume ∧
    (∫ s : ℝ, ‖fourierLaplace u (s : ℂ)‖ ^ 2) = 2 * Real.pi * ‖u‖ ^ 2 := by
  simpa [fourierLaplace, lp_iccPi_norm_sq u] using
    indicator_fourier_plancherel (integrable_u_iccPi u) (Lp.memLp u)

private lemma fourierLaplace_deriv_plancherel
    (u : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi))) :
    Integrable (fun s : ℝ ↦ ‖deriv (fun r : ℝ ↦ fourierLaplace u (r : ℂ)) s‖ ^ 2) volume ∧
    (∫ s : ℝ, ‖deriv (fun r : ℝ ↦ fourierLaplace u (r : ℂ)) s‖ ^ 2) ≤
      2 * Real.pi * Real.pi ^ 2 * ‖u‖ ^ 2 := by
  let μ := (volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi)
  let v : ℝ → ℂ := fun t ↦ (-Complex.I * (t : ℂ)) * u t
  have hv_meas : AEStronglyMeasurable v μ :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable u)
  have hu_sq : Integrable (fun t : ℝ ↦ ‖u t‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hv_pt : ∀ᵐ t ∂μ, ‖v t‖ ≤ Real.pi * ‖u t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (by simp [abs_le.mpr ht]) (norm_nonneg _)
  have hv_int : Integrable v μ :=
    ((integrable_u_iccPi u).norm.const_mul Real.pi).mono' hv_meas hv_pt
  have hv_sq_pt : ∀ᵐ t ∂μ, ‖v t‖ ^ 2 ≤ Real.pi ^ 2 * ‖u t‖ ^ 2 :=
    hv_pt.mono fun t ht ↦ by
      calc ‖v t‖ ^ 2 ≤ (Real.pi * ‖u t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
        _ = Real.pi ^ 2 * ‖u t‖ ^ 2 := mul_pow _ _ 2
  have hv_lp : MemLp v 2 μ :=
    (memLp_two_iff_integrable_sq_norm hv_meas).mpr
      ((hu_sq.const_mul (Real.pi ^ 2)).mono' (hv_meas.norm.pow 2)
        (hv_sq_pt.mono fun _ h ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)]))
  have hderiv : ∀ s : ℝ, deriv (fun r : ℝ ↦ fourierLaplace u (r : ℂ)) s =
      ∫ t in Set.Icc (-Real.pi) Real.pi, Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ)) * v t :=
    fun s ↦ by
      rw [((hasDerivAt_fourierLaplace u (s : ℂ)).comp_ofReal).deriv]
      exact integral_congr_ae (.of_forall fun t ↦ by dsimp only [v]; ring)
  have hp := indicator_fourier_plancherel hv_int hv_lp
  simp_rw [← hderiv] at hp
  refine ⟨hp.1, ?_⟩
  rw [hp.2, lp_iccPi_norm_sq u]
  have hle : (∫ t in Set.Icc (-Real.pi) Real.pi, ‖v t‖ ^ 2) ≤
      Real.pi ^ 2 * ∫ t in Set.Icc (-Real.pi) Real.pi, ‖u t‖ ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono_ae ((memLp_two_iff_integrable_sq_norm hv_meas).mp hv_lp)
      (hu_sq.const_mul _) hv_sq_pt
  calc 2 * Real.pi * ∫ t in Set.Icc (-Real.pi) Real.pi, ‖v t‖ ^ 2
      ≤ 2 * Real.pi * (Real.pi ^ 2 * ∫ t in Set.Icc (-Real.pi) Real.pi, ‖u t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 2 * Real.pi * Real.pi ^ 2 * ∫ t in Set.Icc (-Real.pi) Real.pi, ‖u t‖ ^ 2 := by ring

private lemma sq_intervalIntegral_le_length_mul_integral_sq {a b : ℝ} (hab : a ≤ b)
    {h : ℝ → ℝ} (hh : Continuous h) :
    (∫ s in a..b, h s) ^ 2 ≤ (b - a) * ∫ s in a..b, (h s) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  let c : ℝ := (∫ s in a..b, h s) / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hlt
  have h0 : 0 ≤ ∫ s in a..b, (h s - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hexp : (∫ s in a..b, (h s - c) ^ 2) =
      (∫ s in a..b, (h s) ^ 2) - 2 * c * (∫ s in a..b, h s) + c ^ 2 * (b - a) := by
    have h1 : (fun s ↦ (h s - c) ^ 2) = fun s ↦ (h s) ^ 2 - 2 * c * h s + c ^ 2 := by
      ext s; ring
    rw [h1,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      mul_comm (b - a)]
  have hsimp : (∫ s in a..b, (h s) ^ 2) - 2 * c * (∫ s in a..b, h s) + c ^ 2 * (b - a) =
      (∫ s in a..b, (h s) ^ 2) - (∫ s in a..b, h s) ^ 2 / (b - a) := by
    dsimp only [c]; field_simp [hba.ne']; ring
  have hdiv : (∫ s in a..b, h s) ^ 2 / (b - a) ≤ ∫ s in a..b, (h s) ^ 2 := by linarith
  exact (div_le_iff₀' hba).mp hdiv

private lemma sobolev_point_eval_sq {g g' : ℝ → ℂ}
    (hg : ∀ s : ℝ, HasDerivAt g (g' s) s) (hg' : Continuous g')
    (x₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    ‖g x₀‖ ^ 2 ≤
      (1 / r) * (∫ t in Set.Ioc (x₀ - r) (x₀ + r), ‖g t‖ ^ 2) +
      (4 * r) * (∫ s in Set.Ioc (x₀ - r) (x₀ + r), ‖g' s‖ ^ 2) := by
  have hcont_g : Continuous g := continuous_iff_continuousAt.mpr fun s ↦ (hg s).continuousAt
  have hab : x₀ - r ≤ x₀ + r := by linarith
  have hpt : ∀ t ∈ Set.Icc (x₀ - r) (x₀ + r),
      ‖g x₀‖ ^ 2 ≤ 2 * ‖g t‖ ^ 2 + 4 * r * ∫ s in (x₀ - r)..(x₀ + r), ‖g' s‖ ^ 2 := fun t ht ↦ by
    have hftc : (∫ s in t..x₀, g' s) = g x₀ - g t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg s) (hg'.intervalIntegrable _ _)
    have hnorm : ‖g x₀‖ ≤ ‖g t‖ + ∫ s in (x₀ - r)..(x₀ + r), ‖g' s‖ := by
      have h1 : ‖g x₀‖ ≤ ‖g t‖ + ‖g x₀ - g t‖ := by
        simpa [add_sub_cancel] using norm_add_le (g t) (g x₀ - g t)
      have h2 : ‖g x₀ - g t‖ ≤ |∫ s in t..x₀, ‖g' s‖| := by
        rw [← hftc]; exact intervalIntegral.norm_integral_le_abs_integral_norm
      have h3 : |∫ s in t..x₀, ‖g' s‖| ≤ ∫ s in (x₀ - r)..(x₀ + r), ‖g' s‖ := by
        have hint_Ioc : IntegrableOn (fun s ↦ ‖g' s‖) (Set.Ioc (x₀ - r) (x₀ + r)) volume :=
          hg'.norm.integrableOn_Ioc
        rcases le_total t x₀ with htx | hxt
        · rw [abs_of_nonneg (intervalIntegral.integral_nonneg htx fun _ _ ↦ norm_nonneg _),
            intervalIntegral.integral_of_le htx, intervalIntegral.integral_of_le hab]
          exact setIntegral_mono_set hint_Ioc (.of_forall fun _ ↦ norm_nonneg _)
            (.of_forall fun s hs ↦ ⟨lt_of_le_of_lt ht.1 hs.1, hs.2.trans (by linarith)⟩)
        · rw [intervalIntegral.integral_symm, abs_neg,
            abs_of_nonneg (intervalIntegral.integral_nonneg hxt fun _ _ ↦ norm_nonneg _),
            intervalIntegral.integral_of_le hxt, intervalIntegral.integral_of_le hab]
          exact setIntegral_mono_set hint_Ioc (.of_forall fun _ ↦ norm_nonneg _)
            (.of_forall fun s hs ↦ ⟨lt_of_le_of_lt (by linarith) hs.1, hs.2.trans ht.2⟩)
      linarith
    have hsq1 : ‖g x₀‖ ^ 2 ≤ (‖g t‖ + ∫ s in (x₀ - r)..(x₀ + r), ‖g' s‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hcs := sq_intervalIntegral_le_length_mul_integral_sq hab hg'.norm
    rw [show (x₀ + r) - (x₀ - r) = 2 * r by ring] at hcs
    nlinarith [sq_nonneg (‖g t‖ - ∫ s in (x₀ - r)..(x₀ + r), ‖g' s‖)]
  have hint_mono := intervalIntegral.integral_mono_on (μ := volume) hab
    (continuous_const.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    show (x₀ + r) - (x₀ - r) = 2 * r by ring] at hint_mono
  have h1 : ‖g x₀‖ ^ 2 ≤
      (1 / r) * (∫ t in (x₀ - r)..(x₀ + r), ‖g t‖ ^ 2) +
      (4 * r) * (∫ s in (x₀ - r)..(x₀ + r), ‖g' s‖ ^ 2) := by
    have hdiv := (le_div_iff₀' (by positivity : 0 < 2 * r)).mpr hint_mono
    calc ‖g x₀‖ ^ 2
        ≤ (2 * (∫ t in (x₀ - r)..(x₀ + r), ‖g t‖ ^ 2) +
            2 * r * (4 * r * ∫ s in (x₀ - r)..(x₀ + r), ‖g' s‖ ^ 2)) / (2 * r) := hdiv
      _ = (1 / r) * (∫ t in (x₀ - r)..(x₀ + r), ‖g t‖ ^ 2) +
          (4 * r) * (∫ s in (x₀ - r)..(x₀ + r), ‖g' s‖ ^ 2) := by field_simp [hr.ne']
  rwa [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab] at h1

/-- **Uniform Bessel upper bound**: for any `α > 0` and any `α`-separated sequence `x : ℤ → ℝ`,
the exponential family `(expIccPiLp (x j))_{j ∈ ℤ}` is a Bessel family in `L²([-π, π], ℂ)` with
bound `4 * π * (1 / α + α * π ^ 2)` depending only on `α`. -/
theorem isBesselFamily_expIccPiLp_of_separated {α : ℝ} (hα : 0 < α) {x : ℤ → ℝ}
    (hsep : ∀ j k : ℤ, j ≠ k → α ≤ |x j - x k|) :
    InnerProductSpace.IsBesselFamily ℂ (fun j ↦ expIccPiLp (x j))
      (4 * Real.pi * (1 / α + α * Real.pi ^ 2)) := by
  refine InnerProductSpace.isBesselFamily_iff.mpr ⟨by positivity, fun u ↦ ?_⟩
  let g : ℝ → ℂ := fun s ↦ fourierLaplace u (s : ℂ)
  let g' : ℝ → ℂ := fun s ↦ deriv g s
  have hF_diff : Differentiable ℂ (fourierLaplace u) :=
    fun z ↦ (hasDerivAt_fourierLaplace u z).differentiableAt
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦
    ((hasDerivAt_fourierLaplace u (s : ℂ)).comp_ofReal).differentiableAt.hasDerivAt
  have hg'_cont : Continuous g' := by
    have hEq : g' = fun s : ℝ ↦ deriv (fourierLaplace u) (s : ℂ) :=
      funext fun s ↦ ((hasDerivAt_fourierLaplace u (s : ℂ)).comp_ofReal).deriv.trans
        (hasDerivAt_fourierLaplace u (s : ℂ)).deriv.symm
    rw [hEq]
    exact ((hF_diff.contDiff (n := 2)).continuous_deriv (by norm_num)).comp
      Complex.continuous_ofReal
  obtain ⟨hg_int, hg_planch⟩ := fourierLaplace_plancherel u
  obtain ⟨hg'_int, hg'_planch⟩ := fourierLaplace_deriv_plancherel u
  have hinner : ∀ j : ℤ, ‖⟪expIccPiLp (x j), u⟫_ℂ‖ ^ 2 = ‖g (x j)‖ ^ 2 := fun j ↦ by
    rw [inner_expIccPiLp_eq_integral]; rfl
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set ℤ)
      (fun j ↦ Set.Ioc (x j - α / 2) (x j + α / 2)) := fun j _ k _ hjk ↦
    Set.disjoint_left.mpr fun _ htj htk ↦ by
      rw [Set.mem_Ioc] at htj htk
      exact not_lt_of_ge (hsep j k hjk)
        (abs_lt.mpr ⟨by linarith [htj.1, htk.2], by linarith [htj.2, htk.1]⟩)
  have hfin : ∀ S : Finset ℤ,
      ∑ j ∈ S, ‖⟪expIccPiLp (x j), u⟫_ℂ‖ ^ 2 ≤
        4 * Real.pi * (1 / α + α * Real.pi ^ 2) * ‖u‖ ^ 2 := fun S ↦ by
    have hsum_le :
        ∑ j ∈ S, ‖g (x j)‖ ^ 2 ≤
          (2 / α) * (∑ j ∈ S, ∫ t in Set.Ioc (x j - α / 2) (x j + α / 2), ‖g t‖ ^ 2) +
          (2 * α) * (∑ j ∈ S, ∫ s in Set.Ioc (x j - α / 2) (x j + α / 2), ‖g' s‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hpt := sobolev_point_eval_sq hg_deriv hg'_cont (x j) (half_pos hα)
      rwa [show 1 / (α / 2) = 2 / α by ring, show 4 * (α / 2) = 2 * α by ring] at hpt
    have hsum_int : ∀ {f : ℝ → ℝ}, Integrable f volume → (∀ t, 0 ≤ f t) →
        (∑ j ∈ S, ∫ t in Set.Ioc (x j - α / 2) (x j + α / 2), f t) ≤ ∫ t : ℝ, f t :=
      fun hf hnn ↦ by
        rw [← integral_biUnion_finset S (fun _ _ ↦ measurableSet_Ioc)
          (hdisj.subset (Set.subset_univ _)) (fun _ _ ↦ hf.integrableOn)]
        exact setIntegral_le_integral hf (.of_forall hnn)
    have h1 : (∑ j ∈ S, ∫ t in Set.Ioc (x j - α / 2) (x j + α / 2), ‖g t‖ ^ 2) ≤
        ∫ t : ℝ, ‖g t‖ ^ 2 := hsum_int hg_int (fun _ ↦ sq_nonneg _)
    have h2 : (∑ j ∈ S, ∫ s in Set.Ioc (x j - α / 2) (x j + α / 2), ‖g' s‖ ^ 2) ≤
        ∫ s : ℝ, ‖g' s‖ ^ 2 := hsum_int hg'_int (fun _ ↦ sq_nonneg _)
    simp_rw [hinner]
    calc ∑ j ∈ S, ‖g (x j)‖ ^ 2
        ≤ (2 / α) * (∫ t : ℝ, ‖g t‖ ^ 2) + (2 * α) * (∫ s : ℝ, ‖g' s‖ ^ 2) := by
          have h1' := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / α)
          have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * α)
          linarith
      _ ≤ (2 / α) * (2 * Real.pi * ‖u‖ ^ 2) + (2 * α) * (2 * Real.pi * Real.pi ^ 2 * ‖u‖ ^ 2) := by
          rw [show (∫ t : ℝ, ‖g t‖ ^ 2) = 2 * Real.pi * ‖u‖ ^ 2 from hg_planch]
          have h2' : (∫ s : ℝ, ‖g' s‖ ^ 2) ≤ 2 * Real.pi * Real.pi ^ 2 * ‖u‖ ^ 2 := hg'_planch
          gcongr
      _ = 4 * Real.pi * (1 / α + α * Real.pi ^ 2) * ‖u‖ ^ 2 := by ring
  have hsum := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

end BesselBound

/-! ### Beurling uniqueness via Jensen's formula -/

section BeurlingUniqueness

private lemma circleAverage_abs_im (R : ℝ) (hR : 0 ≤ R) :
    circleAverage (fun w : ℂ ↦ |w.im|) 0 R = (2 / Real.pi) * R := by
  have hsin : ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.sin θ| = 4 := by
    rw [(intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_sin.abs.intervalIntegrable 0 Real.pi)
      (Real.continuous_sin.abs.intervalIntegrable Real.pi (2 * Real.pi))).symm]
    have h1 : (∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ|) = 2 := by
      have hc : EqOn (fun θ ↦ |Real.sin θ|) Real.sin (Set.uIcc 0 Real.pi) := fun θ hθ ↦ by
        rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
        exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hθ)
      rw [intervalIntegral.integral_congr hc, integral_sin]
      simp [Real.cos_pi, Real.cos_zero]; norm_num
    have h2 : (∫ θ in Real.pi..(2 * Real.pi), |Real.sin θ|) = 2 := by
      have hc : EqOn (fun θ ↦ |Real.sin θ|) (fun θ ↦ -Real.sin θ)
          (Set.uIcc Real.pi (2 * Real.pi)) := fun θ hθ ↦ by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        have h := Real.sin_nonneg_of_mem_Icc
          (x := θ - Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        rw [Real.sin_sub_pi] at h; exact abs_of_nonpos (by linarith)
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_neg, integral_sin]
      simp [Real.cos_two_pi, Real.cos_pi]; norm_num
    linarith
  rw [circleAverage_def, smul_eq_mul]
  have hcongr : ∀ θ : ℝ, |(circleMap 0 R θ).im| = R * |Real.sin θ| := fun θ ↦ by
    simp [circleMap, Complex.exp_mul_I, Complex.sin_ofReal_re, abs_mul, abs_of_nonneg hR]
  simp_rw [hcongr, intervalIntegral.integral_const_mul, hsin]
  field_simp [Real.pi_pos.ne']; ring

private lemma telescope_Ico (F : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Ico 1 (N + 1), (F (k + 1) - F k) = F (N + 1) - F 1 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (Nat.le_add_left 1 n), ih]; ring

private lemma sum_log_div_ge {ε K R : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) (hR : K + 2 * ε < R) :
    R / ε - 1 - ε / R - ((ε + K) / ε) * (Real.log (R / (ε + K)) + 1) ≤
      ∑ k ∈ Finset.Ico 1 (Nat.floor ((R - K) / ε) + 1), Real.log (R / ((k : ℝ) * ε + K)) := by
  set N : ℕ := Nat.floor ((R - K) / ε)
  have hR_pos : 0 < R := by linarith
  have hN_le : (N : ℝ) * ε + K ≤ R := by
    have h1 := (le_div_iff₀ hε).mp
      (Nat.floor_le (a := (R - K) / ε) (div_nonneg (by linarith) hε.le))
    linarith
  set B : ℝ := ((N + 1 : ℕ) : ℝ) * ε + K
  have hR_lt : R < B := by
    have := (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one ((R - K) / ε))
    dsimp only [B]; push_cast; linarith
  have hB_pos : 0 < B := hR_pos.trans hR_lt
  have hB_le : B ≤ R + ε := by dsimp only [B]; push_cast; linarith
  let F : ℕ → ℝ := fun k ↦ (((k : ℝ) * ε + K) / ε) * (Real.log (R / ((k : ℝ) * ε + K)) + 1)
  have htele : F (N + 1) - F 1 ≤ ∑ k ∈ Finset.Ico 1 (N + 1), Real.log (R / ((k : ℝ) * ε + K)) := by
    rw [← telescope_Ico F N]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_pos : (0 : ℝ) < k := by
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Ico.mp hk).1)
    set a := (k : ℝ) * ε + K
    set b := a + ε
    have ha : 0 < a := by positivity
    have hb : 0 < b := by linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb)
    have hmul : b * (Real.log a - Real.log b) ≤ a - b := by
      rw [← Real.log_div ha.ne' hb.ne']
      calc b * Real.log (a / b) ≤ b * (a / b - 1) := mul_le_mul_of_nonneg_left hlog hb.le
        _ = a - b := by field_simp [hb.ne']
    have hstep : b / ε * (Real.log (R / b) + 1) - a / ε * (Real.log (R / a) + 1) ≤
        Real.log (R / a) := by
      rw [Real.log_div hR_pos.ne' hb.ne', Real.log_div hR_pos.ne' ha.ne']
      have h1 : b * (Real.log R - Real.log b + 1) - a * (Real.log R - Real.log a + 1) ≤
          (Real.log R - Real.log a) * ε := by
        have hba : b - a = ε := by dsimp only [b]; ring
        nlinarith [hmul, hba]
      calc b / ε * (Real.log R - Real.log b + 1) - a / ε * (Real.log R - Real.log a + 1)
          = (b * (Real.log R - Real.log b + 1) - a * (Real.log R - Real.log a + 1)) / ε := by
            field_simp [hε.ne']
        _ ≤ Real.log R - Real.log a := (div_le_iff₀ hε).mpr h1
    have hcast : ((k + 1 : ℕ) : ℝ) * ε + K = b := by dsimp only [b, a]; push_cast; ring
    dsimp only [F]; rw [hcast]; exact hstep
  have hlog_B : -(ε / R) ≤ Real.log (R / B) := by
    have h2 : Real.log (B / R) ≤ ε / R := by
      calc Real.log (B / R) ≤ B / R - 1 := Real.log_le_sub_one_of_pos (div_pos hB_pos hR_pos)
        _ = (B - R) / R := by field_simp [hR_pos.ne']
        _ ≤ ε / R := div_le_div_of_nonneg_right (by linarith) hR_pos.le
    have h3 : Real.log (R / B) = -Real.log (B / R) := by
      rw [Real.log_div hR_pos.ne' hB_pos.ne', Real.log_div hB_pos.ne' hR_pos.ne']; ring
    linarith
  have hFN : R / ε - 1 - ε / R ≤ F (N + 1) := by
    change R / ε - 1 - ε / R ≤ (B / ε) * (Real.log (R / B) + 1)
    have h1 : (B / ε) * (1 - ε / R) ≤ (B / ε) * (Real.log (R / B) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hB_pos.le hε.le)
    have h2 : (B / ε) * (1 - ε / R) = B / ε - B / R := by field_simp [hε.ne', hR_pos.ne']
    have h3 : R / ε ≤ B / ε := div_le_div_of_nonneg_right hR_lt.le hε.le
    have h4 : B / R ≤ 1 + ε / R := by
      calc B / R ≤ (R + ε) / R := div_le_div_of_nonneg_right hB_le hR_pos.le
        _ = 1 + ε / R := by field_simp [hR_pos.ne']
    linarith
  have hF1 : F 1 = ((ε + K) / ε) * (Real.log (R / (ε + K)) + 1) := by dsimp only [F]; simp
  linarith

private lemma jensen_radius_ineq {ε σ M' K R : ℝ} (hε : 0 < ε) (hσ0 : 0 ≤ σ)
    (hM'_ge : 1 ≤ M') (hK : 0 ≤ K) (hR : K + 2 * ε < R)
    {Gt : ℂ → ℂ} (hGt_an : AnalyticOnNhd ℂ Gt Set.univ) (hGt_zero : Gt 0 ≠ 0)
    (hGt_bd : ∀ w : ℂ, ‖Gt w‖ ≤ M' * Real.exp (σ * |w.im|))
    {u : ℤ → ℂ} (hu_inj : Function.Injective u) (hu_zero : ∀ j : ℤ, Gt (u j) = 0)
    (hu_norm : ∀ j : ℤ, ‖u j‖ ≤ |(j : ℝ)| * ε + K) :
    (2 / ε - 2 * σ / Real.pi) * R ≤
      Real.log M' - Real.log ‖Gt 0‖ + 2 + 2 * ε / R +
        2 * ((ε + K) / ε) * (Real.log (R / (ε + K)) + 1) := by
  have hR_pos : 0 < R := by linarith
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one hM'_ge
  have hu_ne : ∀ j : ℤ, u j ≠ 0 := fun j h ↦ hGt_zero (h ▸ hu_zero j)
  have hGt_cb : AnalyticOnNhd ℂ Gt (closedBall 0 R) := hGt_an.mono (Set.subset_univ _)
  have hGt_cb' : AnalyticOnNhd ℂ Gt (closedBall 0 |R|) := hGt_an.mono (Set.subset_univ _)
  have hjensen := hGt_cb'.circleAverage_log_norm hGt_zero
  rw [abs_of_pos hR_pos] at hjensen
  have havg_le : circleAverage (fun w : ℂ ↦ Real.log ‖Gt w‖) 0 R ≤
      Real.log M' + (2 * σ / Real.pi) * R := by
    have hmono : circleAverage (fun w : ℂ ↦ Real.log ‖Gt w‖) 0 R ≤
        circleAverage (fun w : ℂ ↦ Real.log M' + σ * |w.im|) 0 R := by
      refine circleAverage_mono
        (hGt_cb'.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun w _ ↦ ?_
      rcases eq_or_ne (Gt w) 0 with h0 | h0
      · rw [h0, norm_zero, Real.log_zero]
        exact add_nonneg (Real.log_nonneg hM'_ge) (mul_nonneg hσ0 (abs_nonneg _))
      · calc Real.log ‖Gt w‖ ≤ Real.log (M' * Real.exp (σ * |w.im|)) :=
              Real.log_le_log (norm_pos_iff.mpr h0) (hGt_bd w)
          _ = Real.log M' + σ * |w.im| := by
              rw [Real.log_mul hM'_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    have havg_rhs : circleAverage (fun w : ℂ ↦ Real.log M' + σ * |w.im|) 0 R =
        Real.log M' + (2 * σ / Real.pi) * R := by
      have hadd := circleAverage_add (c := (0 : ℂ)) (R := R)
        (f₁ := fun _ : ℂ ↦ Real.log M') (f₂ := fun w : ℂ ↦ σ • |w.im|)
        (circleIntegrable_const _ _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
      change circleAverage ((fun _ : ℂ ↦ Real.log M') + fun w : ℂ ↦ σ • |w.im|) 0 R = _
      rw [hadd, circleAverage_const,
        circleAverage_fun_smul (a := σ) (f := fun w : ℂ ↦ |w.im|),
        smul_eq_mul, circleAverage_abs_im R hR_pos.le]; ring
    linarith
  set N : ℕ := Nat.floor ((R - K) / ε)
  have hN_le : (N : ℝ) * ε + K ≤ R := by
    have h1 := (le_div_iff₀ hε).mp
      (Nat.floor_le (a := (R - K) / ε) (div_nonneg (by linarith) hε.le))
    linarith
  let J : Finset ℤ :=
    (Finset.Ico 1 (N + 1)).image (fun k : ℕ ↦ (k : ℤ)) ∪
    (Finset.Ico 1 (N + 1)).image (fun k : ℕ ↦ -(k : ℤ))
  have hJ_disj : Disjoint
      ((Finset.Ico 1 (N + 1)).image (fun k : ℕ ↦ (k : ℤ)))
      ((Finset.Ico 1 (N + 1)).image (fun k : ℕ ↦ -(k : ℤ))) :=
    Finset.disjoint_left.mpr fun _ hj1 hj2 ↦ by
      obtain ⟨k1, hk1, rfl⟩ := Finset.mem_image.mp hj1
      obtain ⟨k2, hk2, heq⟩ := Finset.mem_image.mp hj2
      have := (Finset.mem_Ico.mp hk1).1; have := (Finset.mem_Ico.mp hk2).1; omega
  have hu_cb : ∀ j ∈ J, u j ∈ closedBall (0 : ℂ) R := fun j hj ↦ by
    rw [mem_closedBall, dist_zero_right]
    rcases Finset.mem_union.mp hj with hj1 | hj2
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj1
      have hkN : (k : ℝ) ≤ N := by exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2)
      exact (hu_norm k).trans (by simp only [Int.cast_natCast, Nat.abs_cast]; nlinarith)
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj2
      have hkN : (k : ℝ) ≤ N := by exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2)
      exact (hu_norm (-k)).trans
        (by simp only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]; nlinarith)
  have hdiv_ge : ∀ j ∈ J, (1 : ℝ) ≤ MeromorphicOn.divisor Gt (closedBall 0 R) (u j) := fun j hj ↦ by
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hGt_cb (hu_cb j hj)]
    have hntop : analyticOrderAt Gt (u j) ≠ ⊤ := fun htop ↦
      hGt_zero (hGt_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (Set.mem_univ (u j)) (analyticOrderAt_eq_top.mp htop) (Set.mem_univ 0))
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hntop
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun hm0 ↦ by
      have hne0 : analyticOrderAt Gt (u j) ≠ 0 := by
        rw [ne_eq, (hGt_cb (u j) (hu_cb j hj)).analyticOrderAt_eq_zero]
        exact not_not.mpr (hu_zero j)
      exact hne0 (by rw [← hm, hm0]; rfl)
    rw [← hm, ENat.map_natCast, WithTop.untop₀_coe, Int.cast_natCast]
    exact_mod_cast hm1
  let term : ℂ → ℝ := fun w ↦
    (MeromorphicOn.divisor Gt (closedBall 0 R) w : ℝ) * Real.log (R * ‖0 - w‖⁻¹)
  have hterm_nn : ∀ w : ℂ, 0 ≤ term w := fun w ↦ by
    dsimp only [term]
    by_cases hw : w ∈ closedBall (0 : ℂ) R
    · by_cases hw0 : w = 0
      · subst hw0
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hGt_cb hw,
          (hGt_cb 0 hw).analyticOrderAt_eq_zero.mpr hGt_zero]; simp
      · refine mul_nonneg (mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hGt_cb w)
          (Real.log_nonneg ?_)
        rw [zero_sub, norm_neg, ← div_eq_mul_inv, one_le_div (norm_pos_iff.mpr hw0)]
        simpa [mem_closedBall, dist_zero_right] using hw
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hw, Int.cast_zero, zero_mul]
  have hsupp : term.support.Finite :=
    ((MeromorphicOn.divisor Gt (closedBall 0 R)).finiteSupport (isCompact_closedBall 0 R)).subset
      fun w hw h0 ↦ hw (by dsimp only [term]; rw [h0, Int.cast_zero, zero_mul])
  have hsum_le_finsum : ∑ j ∈ J, Real.log (R / ‖u j‖) ≤ ∑ᶠ w, term w := by
    let S : Finset ℂ := hsupp.toFinset ∪ J.image u
    rw [finsum_eq_sum_of_support_subset _ (fun w hw ↦
      Finset.mem_coe.mpr (Finset.mem_union_left _ (hsupp.mem_toFinset.mpr hw)))]
    calc ∑ j ∈ J, Real.log (R / ‖u j‖)
        ≤ ∑ w ∈ J.image u, term w := by
          rw [Finset.sum_image (fun a _ b _ hab ↦ hu_inj hab)]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hlog_nn : 0 ≤ Real.log (R / ‖u j‖) := Real.log_nonneg
            ((one_le_div (norm_pos_iff.mpr (hu_ne j))).mpr
              (by simpa [mem_closedBall, dist_zero_right] using hu_cb j hj))
          dsimp only [term]; rw [zero_sub, norm_neg, ← div_eq_mul_inv]
          simpa using mul_le_mul_of_nonneg_right (hdiv_ge j hj) hlog_nn
      _ ≤ ∑ w ∈ S, term w := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
          fun w _ _ ↦ hterm_nn w
  have hsum_ge_two :
      2 * ∑ k ∈ Finset.Ico 1 (N + 1), Real.log (R / ((k : ℝ) * ε + K)) ≤
        ∑ j ∈ J, Real.log (R / ‖u j‖) := by
    rw [Finset.sum_union hJ_disj,
      Finset.sum_image (fun a _ b _ hab ↦ by exact_mod_cast hab),
      Finset.sum_image (fun a _ b _ hab ↦ by omega)]
    have hp : ∑ k ∈ Finset.Ico 1 (N + 1), Real.log (R / ((k : ℝ) * ε + K)) ≤
        ∑ k ∈ Finset.Ico 1 (N + 1), Real.log (R / ‖u (k : ℤ)‖) :=
      Finset.sum_le_sum fun k hk ↦ by
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        refine Real.log_le_log (div_pos hR_pos (by positivity))
          (div_le_div_of_nonneg_left hR_pos.le (norm_pos_iff.mpr (hu_ne _)) ?_)
        simpa using hu_norm (k : ℤ)
    have hn : ∑ k ∈ Finset.Ico 1 (N + 1), Real.log (R / ((k : ℝ) * ε + K)) ≤
        ∑ k ∈ Finset.Ico 1 (N + 1), Real.log (R / ‖u (-(k : ℤ))‖) :=
      Finset.sum_le_sum fun k hk ↦ by
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        refine Real.log_le_log (div_pos hR_pos (by positivity))
          (div_le_div_of_nonneg_left hR_pos.le (norm_pos_iff.mpr (hu_ne _)) ?_)
        simpa using hu_norm (-(k : ℤ))
    linarith
  have hlow := sum_log_div_ge hε hK hR
  change R / ε - 1 - ε / R - ((ε + K) / ε) * (Real.log (R / (ε + K)) + 1) ≤
    ∑ k ∈ Finset.Ico 1 (N + 1), Real.log (R / ((k : ℝ) * ε + K)) at hlow
  have halg1 : (2 / ε - 2 * σ / Real.pi) * R = 2 * (R / ε) - (2 * σ / Real.pi) * R := by ring
  have halg2 : 2 * (ε / R) = 2 * ε / R := by ring
  have halg3 : 2 * (((ε + K) / ε) * (Real.log (R / (ε + K)) + 1)) =
      2 * ((ε + K) / ε) * (Real.log (R / (ε + K)) + 1) := by ring
  linarith [hjensen, havg_le, hsum_le_finsum, hsum_ge_two, hlow, halg1, halg2, halg3]

/-- **Beurling Uniqueness Theorem**: an entire function `G : ℂ → ℂ` of exponential type
`σ < π / ε` (satisfying `‖G z‖ ≤ M * exp (σ * |z.im|)`) that vanishes on an
`(α, L, ε)`-uniform-density sequence (`0 < α`, `0 < ε`) vanishes identically on `ℂ`. -/
theorem eq_zero_of_differentiable_exp_type_of_isUniformDensitySeq
    {α L ε σ M : ℝ} (hα : 0 < α) (hL : 0 ≤ L) (hε : 0 < ε)
    (hσ0 : 0 ≤ σ) (hσ : σ < Real.pi / ε)
    {y : ℤ → ℝ} (hy : IsUniformDensitySeq α L ε y)
    {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hbound : ∀ z : ℂ, ‖G z‖ ≤ M * Real.exp (σ * |z.im|))
    (hzero : ∀ j : ℤ, G (y j) = 0) :
    ∀ z : ℂ, G z = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨z₀, hz₀⟩ := hne
  let Gt : ℂ → ℂ := fun w ↦ G (w + z₀)
  have hGt_an : AnalyticOnNhd ℂ Gt Set.univ :=
    (hG.comp (differentiable_id.add_const z₀)).differentiableOn.analyticOnNhd isOpen_univ
  have hGt_zero : Gt 0 ≠ 0 := by simpa [Gt] using hz₀
  let M' : ℝ := max 1 (M * Real.exp (σ * |z₀.im|))
  have hM'_ge : 1 ≤ M' := le_max_left _ _
  have hM_nn : 0 ≤ M := by
    have h0 := hbound 0
    simp only [Complex.zero_im, abs_zero, mul_zero, Real.exp_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have hGt_bd : ∀ w : ℂ, ‖Gt w‖ ≤ M' * Real.exp (σ * |w.im|) := fun w ↦ by
    have him : |(w + z₀).im| ≤ |w.im| + |z₀.im| := by simpa using abs_add_le w.im z₀.im
    calc ‖G (w + z₀)‖ ≤ M * Real.exp (σ * |(w + z₀).im|) := hbound (w + z₀)
      _ ≤ M * Real.exp (σ * (|w.im| + |z₀.im|)) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left him hσ0)) hM_nn
      _ = (M * Real.exp (σ * |z₀.im|)) * Real.exp (σ * |w.im|) := by
          rw [mul_add, Real.exp_add]; ring
      _ ≤ M' * Real.exp (σ * |w.im|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  let u : ℤ → ℂ := fun j ↦ (y j : ℂ) - z₀
  have hu_inj : Function.Injective u := fun j k hjk ↦ by
    by_contra hne_jk
    have h2 : y j = y k := Complex.ofReal_injective (sub_left_inj.mp hjk)
    have h3 := hy.1 j k hne_jk; rw [h2, sub_self, abs_zero] at h3; linarith
  let K : ℝ := L + ‖z₀‖
  have hK : 0 ≤ K := by positivity
  have hu_norm : ∀ j : ℤ, ‖u j‖ ≤ |(j : ℝ)| * ε + K := fun j ↦ by
    have hyj : |y j| ≤ |(j : ℝ)| * ε + L := by
      calc |y j| = |(y j - (j : ℝ) * ε) + (j : ℝ) * ε| := by ring_nf
        _ ≤ |y j - (j : ℝ) * ε| + |(j : ℝ) * ε| := abs_add_le _ _
        _ ≤ |(j : ℝ)| * ε + L := by rw [abs_mul, abs_of_pos hε]; linarith [hy.2 j]
    calc ‖u j‖ ≤ ‖(y j : ℂ)‖ + ‖z₀‖ := norm_sub_le _ _
      _ = |y j| + ‖z₀‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |(j : ℝ)| * ε + K := by dsimp only [K]; linarith
  have hgap : 0 < 2 / ε - 2 * σ / Real.pi := by
    have h1 : σ * ε < Real.pi := (lt_div_iff₀ hε).mp hσ
    have h2 : 2 * σ / Real.pi < 2 / ε := (div_lt_div_iff₀ Real.pi_pos hε).mpr (by linarith)
    linarith
  let c₁ : ℝ := 2 * ((ε + K) / ε)
  have hc₁ : 0 < c₁ := by positivity
  let η : ℝ := (2 / ε - 2 * σ / Real.pi) / (2 * c₁)
  have hη : 0 < η := by positivity
  let C₀ : ℝ := Real.log M' - Real.log ‖Gt 0‖ + 4 + c₁ * (1 - Real.log (η * (ε + K)))
  let R₀ : ℝ := max (K + 2 * ε + 1) (max (ε + 1) (2 * (|C₀| + 1) / (2 / ε - 2 * σ / Real.pi)))
  have hR₀_gt : K + 2 * ε < R₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR₀_pos : 0 < R₀ := by linarith
  have hR₀_eps : ε < R₀ :=
    lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
  have hM0 := jensen_radius_ineq hε hσ0 hM'_ge hK hR₀_gt hGt_an hGt_zero hGt_bd hu_inj
    (fun j ↦ by dsimp only [Gt, u]; rw [sub_add_cancel]; exact hzero j) hu_norm
  have hdiv_le : 2 * ε / R₀ ≤ 2 := (div_le_iff₀ hR₀_pos).mpr (by linarith)
  have hlin : Real.log (R₀ / (ε + K)) ≤ η * R₀ - Real.log (η * (ε + K)) := by
    have h1 := Real.log_le_sub_one_of_pos (mul_pos hη hR₀_pos)
    have h2 : Real.log (R₀ / (ε + K)) = Real.log (η * R₀) - Real.log (η * (ε + K)) := by
      rw [Real.log_div hR₀_pos.ne' (by positivity), Real.log_mul hη.ne' hR₀_pos.ne',
        Real.log_mul hη.ne' (by positivity)]; ring
    linarith
  have hmul_c₁ : c₁ * (η * R₀) = ((2 / ε - 2 * σ / Real.pi) / 2) * R₀ := by
    dsimp only [η]; field_simp [hc₁.ne']
  have hstep : c₁ * (Real.log (R₀ / (ε + K)) + 1) ≤
      c₁ * (1 - Real.log (η * (ε + K))) + c₁ * (η * R₀) := by nlinarith [hlin, hc₁]
  have hcontra : |C₀| + 1 ≤ ((2 / ε - 2 * σ / Real.pi) / 2) * R₀ := by
    have := (div_le_iff₀ hgap).mp ((le_max_right _ _).trans (le_max_right _ _) :
      2 * (|C₀| + 1) / (2 / ε - 2 * σ / Real.pi) ≤ R₀)
    linarith
  dsimp only [C₀, c₁] at hstep hmul_c₁ hcontra ⊢
  linarith [le_abs_self C₀]

end BeurlingUniqueness

/-! ### Phragmén–Lindelöf normalization and uniform `L^∞` sampling via Montel -/

section SupSampling

private lemma norm_le_exp_mul_abs_im_of_bdd_real {σ M C : ℝ} {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hM : ∀ z : ℂ, ‖F z‖ ≤ M * Real.exp (σ * |z.im|))
    (hC : ∀ t : ℝ, ‖F t‖ ≤ C) (z : ℂ) :
    ‖F z‖ ≤ C * Real.exp (σ * |z.im|) := by
  have hupper : ∀ (H : ℂ → ℂ), Differentiable ℂ H →
      (∀ w : ℂ, ‖H w‖ ≤ M * Real.exp (σ * |w.im|)) →
      (∀ t : ℝ, ‖H t‖ ≤ C) →
      ∀ w : ℂ, 0 ≤ w.im → ‖H w‖ ≤ C * Real.exp (σ * w.im) := fun H hH hHM hHC w hw ↦ by
    let g : ℂ → ℂ := fun ζ ↦ Complex.exp (Complex.I * (σ : ℂ) * ζ) * H ζ
    have hg_norm : ∀ ζ : ℂ, ‖g ζ‖ = Real.exp (-σ * ζ.im) * ‖H ζ‖ := fun ζ ↦ by
      dsimp only [g]
      rw [norm_mul, Complex.norm_exp, show (Complex.I * (σ : ℂ) * ζ).re = -σ * ζ.im by simp]
    have hg_bdd : Bornology.IsBounded (g '' {ζ : ℂ | 0 < ζ.im}) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨M, ?_⟩
      rintro _ ⟨ζ, hζ, rfl⟩
      rw [hg_norm]
      have h1 := hHM ζ; rw [abs_of_pos hζ] at h1
      calc Real.exp (-σ * ζ.im) * ‖H ζ‖
          ≤ Real.exp (-σ * ζ.im) * (M * Real.exp (σ * ζ.im)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = M * (Real.exp (-σ * ζ.im) * Real.exp (σ * ζ.im)) := by ring
        _ = M := by
            rw [← Real.exp_add, show -σ * ζ.im + σ * ζ.im = 0 by ring, Real.exp_zero, mul_one]
    have hg_diff : DiffContOnCl ℂ g {ζ : ℂ | 0 < ζ.im} :=
      (((differentiable_id.const_mul (Complex.I * (σ : ℂ))).cexp).mul hH).diffContOnCl
    have hpl := TauCeti.PhragmenLindelof.upper_half_plane_of_isBounded
      hg_diff hg_bdd (fun t ↦ by rw [hg_norm]; simpa using hHC t) hw
    rw [hg_norm] at hpl
    calc ‖H w‖ = Real.exp (σ * w.im) * (Real.exp (-σ * w.im) * ‖H w‖) := by
          rw [← mul_assoc, ← Real.exp_add, show σ * w.im + -σ * w.im = 0 by ring,
            Real.exp_zero, one_mul]
      _ ≤ C * Real.exp (σ * w.im) := by
          rw [mul_comm C]; exact mul_le_mul_of_nonneg_left hpl (Real.exp_pos _).le
  rcases le_total 0 z.im with hz | hz
  · rw [abs_of_nonneg hz]; exact hupper F hF hM hC z hz
  · rw [abs_of_nonpos hz]
    simpa using hupper (fun w ↦ F (-w)) (hF.comp differentiable_neg)
      (fun w ↦ by simpa using hM (-w))
      (fun t ↦ by simpa [← Complex.ofReal_neg] using hC (-t)) (-z) (by simpa using hz)

private lemma exists_sup_sampling_const_normalized {α L ε : ℝ}
    (hα : 0 < α) (hL : 0 ≤ L) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℤ → ℝ), IsUniformDensitySeq α L ε x →
      ∀ (F : ℂ → ℂ), Differentiable ℂ F →
        (∀ z : ℂ, ‖F z‖ ≤ Real.exp ((Real.pi * (1 + 1 / ε) / 2) * |z.im|)) →
        ∀ (M_samp : ℝ), (∀ j : ℤ, ‖F (x j)‖ ≤ M_samp) →
        ∀ t : ℝ, ‖F t‖ ≤ C * M_samp := by
  let σ : ℝ := Real.pi * (1 + 1 / ε) / 2
  have hσ_pos : 0 < σ := by positivity
  have hσ_lt : σ < Real.pi / ε := by
    have h1 : 1 < 1 / ε := (one_lt_div hε0).mpr hε1
    have h2 : 1 + 1 / ε < 2 / ε := by linarith [show 2 / ε = 1 / ε + 1 / ε by ring]
    have h3 : Real.pi * (1 + 1 / ε) < Real.pi * (2 / ε) := mul_lt_mul_of_pos_left h2 Real.pi_pos
    dsimp only [σ]; linarith [show Real.pi * (2 / ε) / 2 = Real.pi / ε by ring]
  by_contra hno
  push Not at hno
  have hex : ∀ n : ℕ, ∃ (G : ℂ → ℂ) (w : ℤ → ℝ),
      Differentiable ℂ G ∧ (∀ z : ℂ, ‖G z‖ ≤ Real.exp (σ * |z.im|)) ∧
      (1 / 2 : ℝ) ≤ ‖G 0‖ ∧ IsUniformDensitySeq α (L + ε) ε w ∧
      (∀ j : ℤ, ‖G (w j)‖ ≤ ((n : ℝ) + 1)⁻¹) := fun n ↦ by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    obtain ⟨x, hx, F, hF, hF_bd, M_samp, hMs, s₀, hs₀⟩ := hno ((n : ℝ) + 1) hn1
    have hFs₀_pos : 0 < ‖F s₀‖ :=
      lt_of_le_of_lt (mul_nonneg hn1.le ((norm_nonneg _).trans (hMs 0))) hs₀
    let S : ℝ := sSup (Set.range fun t : ℝ ↦ ‖F t‖)
    have hbdd : BddAbove (Set.range fun t : ℝ ↦ ‖F t‖) :=
      ⟨1, by rintro _ ⟨t, rfl⟩; simpa using hF_bd t⟩
    have hFs₀_le_S : ‖F s₀‖ ≤ S := le_csSup hbdd ⟨s₀, rfl⟩
    have hS_pos : 0 < S := hFs₀_pos.trans_le hFs₀_le_S
    obtain ⟨_, ⟨t₀, rfl⟩, ht₀⟩ :=
      exists_lt_of_lt_csSup (s := Set.range fun t : ℝ ↦ ‖F t‖) ⟨‖F 0‖, 0, rfl⟩ (half_lt_self hS_pos)
    let Ft : ℂ → ℂ := fun z ↦ (S : ℂ)⁻¹ * F z
    have hFt_diff : Differentiable ℂ Ft := hF.const_mul _
    have hFt_M : ∀ w : ℂ, ‖Ft w‖ ≤ S⁻¹ * Real.exp (σ * |w.im|) := fun w ↦ by
      dsimp only [Ft]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hS_pos.le]
      exact mul_le_mul_of_nonneg_left (hF_bd w) (inv_nonneg.mpr hS_pos.le)
    have hFt_re : ∀ t : ℝ, ‖Ft t‖ ≤ 1 := fun t ↦ by
      dsimp only [Ft]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hS_pos.le]
      calc S⁻¹ * ‖F t‖ ≤ S⁻¹ * S :=
            mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨t, rfl⟩) (inv_nonneg.mpr hS_pos.le)
        _ = 1 := inv_mul_cancel₀ hS_pos.ne'
    have hFt_bd : ∀ z : ℂ, ‖Ft z‖ ≤ Real.exp (σ * |z.im|) := fun z ↦ by
      simpa using norm_le_exp_mul_abs_im_of_bdd_real hFt_diff hFt_M hFt_re z
    let m : ℤ := Int.floor (t₀ / ε)
    refine ⟨fun z ↦ Ft (z + (t₀ : ℂ)), fun j ↦ x (j + m) - t₀,
      hFt_diff.comp (differentiable_id.add_const _),
      fun z ↦ by simpa using hFt_bd (z + (t₀ : ℂ)), ?_, ?_, fun j ↦ ?_⟩
    · dsimp only [Ft]
      rw [zero_add, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hS_pos.le]
      calc (1 / 2 : ℝ) = S⁻¹ * (S / 2) := by field_simp [hS_pos.ne']
        _ ≤ S⁻¹ * ‖F t₀‖ := mul_le_mul_of_nonneg_left ht₀.le (inv_nonneg.mpr hS_pos.le)
    · refine ⟨fun j k hjk ↦ by
        simpa [sub_sub_sub_cancel_right] using
          hx.1 (j + m) (k + m) (fun h ↦ hjk (add_right_cancel h)),
        fun j ↦ ?_⟩
      have hmt : |(m : ℝ) * ε - t₀| ≤ ε := abs_le.mpr
        ⟨by linarith [(div_lt_iff₀ hε0).mp (Int.lt_floor_add_one (t₀ / ε))],
         by linarith [(le_div_iff₀ hε0).mp (Int.floor_le (t₀ / ε))]⟩
      calc |x (j + m) - t₀ - (j : ℝ) * ε|
          = |(x (j + m) - ((j + m : ℤ) : ℝ) * ε) + ((m : ℝ) * ε - t₀)| := by push_cast; ring_nf
        _ ≤ |x (j + m) - ((j + m : ℤ) : ℝ) * ε| + |(m : ℝ) * ε - t₀| := abs_add_le _ _
        _ ≤ L + ε := add_le_add (hx.2 (j + m)) hmt
    · dsimp only [Ft]
      rw [show ((x (j + m) - t₀ : ℝ) : ℂ) + (t₀ : ℂ) = (x (j + m) : ℂ) by push_cast; ring,
        norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hS_pos.le]
      have h1 : S⁻¹ * M_samp ≤ ((n : ℝ) + 1)⁻¹ := by
        rw [inv_mul_eq_div, div_le_iff₀ hS_pos, inv_mul_eq_div, le_div_iff₀ hn1]; linarith
      exact (mul_le_mul_of_nonneg_left (hMs (j + m)) (inv_nonneg.mpr hS_pos.le)).trans h1
  choose Gn wn hGn_diff hGn_bd hGn_zero hwn_dens hwn_small using hex
  have hGn_lb : TauCeti.IsLocallyBoundedOn Gn Set.univ :=
    TauCeti.isLocallyBoundedOn_def.mpr fun K _ hK ↦ by
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      refine ⟨Real.exp (σ * max 0 R), fun n z hz ↦ (hGn_bd n z).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hσ_pos.le))⟩
      have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hz
      exact (Complex.abs_im_le_norm z).trans (hzR.trans (le_max_right _ _))
  obtain ⟨φ₁, G, hφ₁, hG_diffOn, hG_unif⟩ :=
    TauCeti.montel isOpen_univ (fun n ↦ (hGn_diff n).differentiableOn) hGn_lb
  let Kseq : Set (ℤ → ℝ) :=
    Set.univ.pi fun j : ℤ ↦ Set.Icc ((j : ℝ) * ε - (L + ε)) ((j : ℝ) * ε + (L + ε))
  have hwn_mem : ∀ n : ℕ, wn (φ₁ n) ∈ Kseq := fun n j _ ↦ by
    have h := abs_le.mp ((hwn_dens (φ₁ n)).2 j)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  obtain ⟨w_lim, -, φ₂, hφ₂, hw_tendsto⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc : IsCompact Kseq).tendsto_subseq hwn_mem
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁.comp hφ₂
  have hG_diff : Differentiable ℂ G := differentiableOn_univ.mp hG_diffOn
  have hG_unif_sub : TendstoLocallyUniformlyOn (fun n ↦ Gn (φ n)) G atTop Set.univ :=
    fun u hu x hx ↦ let ⟨t, ht, h⟩ := hG_unif u hu x hx; ⟨t, ht, hφ₂.tendsto_atTop.eventually h⟩
  have hG_pt : ∀ z : ℂ, Tendsto (fun n ↦ Gn (φ n) z) atTop (𝓝 (G z)) := fun z ↦
    hG_unif_sub.tendsto_at (Set.mem_univ z)
  have hw_pt : ∀ j : ℤ, Tendsto (fun n ↦ wn (φ n) j) atTop (𝓝 (w_lim j)) := fun j ↦
    (tendsto_pi_nhds.mp hw_tendsto) j
  have hw_dens : IsUniformDensitySeq α (L + ε) ε w_lim :=
    ⟨fun j k hjk ↦ ge_of_tendsto ((hw_pt j).sub (hw_pt k)).abs
      (.of_forall fun n ↦ (hwn_dens (φ n)).1 j k hjk),
     fun j ↦ le_of_tendsto ((hw_pt j).sub tendsto_const_nhds).abs
      (.of_forall fun n ↦ (hwn_dens (φ n)).2 j)⟩
  have hG_vanish : ∀ j : ℤ, G (w_lim j) = 0 := fun j ↦ by
    have hw_c : Tendsto (fun n ↦ (wn (φ n) j : ℂ)) atTop (𝓝 (w_lim j : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (hw_pt j)
    have hunif_cb : TendstoUniformlyOn (fun n ↦ Gn (φ n)) G atTop (closedBall (w_lim j : ℂ) 1) :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hG_unif_sub _
        (Set.subset_univ _) (isCompact_closedBall (w_lim j : ℂ) 1)
    have hcomp : Tendsto (fun n ↦ Gn (φ n) (wn (φ n) j : ℂ)) atTop (𝓝 (G (w_lim j))) := by
      rw [Metric.tendsto_nhds]; intro δ hδ
      have h1 : ∀ᶠ n in atTop, ∀ z ∈ closedBall (w_lim j : ℂ) 1, ‖Gn (φ n) z - G z‖ < δ / 2 := by
        filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_cb (δ / 2) (half_pos hδ)] with
          n hn z hz
        simpa [dist_eq_norm, norm_sub_rev] using hn z hz
      have h2 := Metric.tendsto_nhds.mp (hG_diff.continuous.continuousAt.tendsto.comp hw_c)
        (δ / 2) (half_pos hδ)
      filter_upwards [hw_c.eventually (closedBall_mem_nhds _ zero_lt_one), h1, h2] with
        n hnb h1n h2n
      rw [dist_eq_norm] at h2n ⊢
      calc ‖Gn (φ n) (wn (φ n) j : ℂ) - G (w_lim j : ℂ)‖
          = ‖(Gn (φ n) (wn (φ n) j : ℂ) - G (wn (φ n) j : ℂ)) +
              (G (wn (φ n) j : ℂ) - G (w_lim j : ℂ))‖ := by ring_nf
        _ ≤ ‖Gn (φ n) (wn (φ n) j : ℂ) - G (wn (φ n) j : ℂ)‖ +
            ‖G (wn (φ n) j : ℂ) - G (w_lim j : ℂ)‖ := norm_add_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add (h1n _ hnb) h2n
        _ = δ := add_halves δ
    have hto0 : Tendsto (fun n ↦ ‖Gn (φ n) (wn (φ n) j : ℂ)‖) atTop (𝓝 0) :=
      squeeze_zero (g := fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) (fun _ ↦ norm_nonneg _)
        (fun n ↦ (hwn_small (φ n) j).trans (by
          have : (n : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hφ_mono.id_le n
          gcongr))
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact norm_eq_zero.mp (tendsto_nhds_unique hcomp.norm hto0)
  have hG0 := eq_zero_of_differentiable_exp_type_of_isUniformDensitySeq (M := 1) hα (by linarith)
    hε0 hσ_pos.le hσ_lt hw_dens hG_diff
    (fun z ↦ by simpa using le_of_tendsto (hG_pt z).norm (.of_forall fun n ↦ hGn_bd (φ n) z))
    hG_vanish 0
  have hge := ge_of_tendsto (hG_pt 0).norm (.of_forall fun n ↦ hGn_zero (φ n))
  rw [hG0, norm_zero] at hge; linarith

/-- **Uniform `L^∞` Sampling Inequality**: for `0 < α`, `0 ≤ L`, `0 < ε < 1`, setting
`σ = π * (1 + 1 / ε) / 2`, there exists a constant `C > 0` depending only on `(α, L, ε)` such that
for every `(α, L, ε)`-uniform-density sequence `x`, every entire function `F` satisfying
`‖F z‖ ≤ M * exp (σ * |z.im|)`, and every upper bound `M_samp` on `‖F (x j)‖`, we have
`‖F t‖ ≤ C * M_samp` for all `t : ℝ`. -/
theorem exists_sup_sampling_bound_of_isUniformDensitySeq {α L ε : ℝ}
    (hα : 0 < α) (hL : 0 ≤ L) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℤ → ℝ), IsUniformDensitySeq α L ε x →
      ∀ (F : ℂ → ℂ), Differentiable ℂ F →
        ∀ (M : ℝ), (∀ z : ℂ, ‖F z‖ ≤ M * Real.exp ((Real.pi * (1 + 1 / ε) / 2) * |z.im|)) →
        ∀ (M_samp : ℝ), (∀ j : ℤ, ‖F (x j)‖ ≤ M_samp) →
        ∀ t : ℝ, ‖F t‖ ≤ C * M_samp := by
  obtain ⟨C, hC, hC_spec⟩ := exists_sup_sampling_const_normalized hα hL hε0 hε1
  refine ⟨C, hC, fun x hx F hF M hM M_samp hMs t ↦ ?_⟩
  have hM_nn : 0 ≤ M := by
    have h0 := hM 0
    simp only [Complex.zero_im, abs_zero, mul_zero, Real.exp_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  rcases eq_or_lt_of_le hM_nn with rfl | hM_pos
  · rw [le_antisymm (by simpa using hM t) (norm_nonneg _)]
    exact mul_nonneg hC.le ((norm_nonneg _).trans (hMs 0))
  · have hres := hC_spec x hx (fun z ↦ (M : ℂ)⁻¹ * F z) (hF.const_mul _)
      (fun z ↦ by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
        calc M⁻¹ * ‖F z‖ ≤ M⁻¹ * (M * Real.exp _) :=
              mul_le_mul_of_nonneg_left (hM z) (inv_nonneg.mpr hM_pos.le)
          _ = Real.exp _ := by rw [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul])
      (M⁻¹ * M_samp)
      (fun j ↦ by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
        exact mul_le_mul_of_nonneg_left (hMs j) (inv_nonneg.mpr hM_pos.le)) t
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM_pos.le] at hres
    calc ‖F t‖ = M * (M⁻¹ * ‖F t‖) := by rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
      _ ≤ M * (C * (M⁻¹ * M_samp)) := mul_le_mul_of_nonneg_left hres hM_pos.le
      _ = C * M_samp := by field_simp [hM_pos.ne']

end SupSampling

/-! ### Entire sinc window and the Duffin–Schaeffer frame theorem -/

section DuffinSchaeffer

private def sincC (w : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * ∫ s in Set.Icc (-1 : ℝ) 1, Complex.exp (Complex.I * w * (s : ℂ))

private lemma differentiable_sincC : Differentiable ℂ sincC := fun w₀ ↦ by
  have hint : Integrable (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
    have : IsFiniteMeasure (volume.restrict (Set.Icc (-1 : ℝ) 1)) := ⟨by simp⟩
    exact integrable_const _
  have hd := (hasDerivAt_integral_exp_I_mul (c := 1) zero_le_one hint w₀).const_mul (2 : ℂ)⁻¹
  have hEq : (fun z : ℂ ↦ (2 : ℂ)⁻¹ * ∫ t in Set.Icc (-1 : ℝ) 1,
      Complex.exp ((1 : ℝ) * Complex.I * z * (t : ℂ)) * 1) = sincC := by
    ext z; simp [sincC]
  rw [hEq] at hd
  exact hd.differentiableAt

private lemma norm_sincC_le (w : ℂ) : ‖sincC w‖ ≤ Real.exp |w.im| := by
  dsimp only [sincC]
  rw [norm_mul, norm_inv, RCLike.norm_ofNat]
  have hbd : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ‖Complex.exp (Complex.I * w * (s : ℂ))‖ ≤ Real.exp |w.im| :=
    fun s hs ↦ by simpa using norm_exp_I_mul_le (c := 1) w hs
  have hle : ‖∫ s in Set.Icc (-1 : ℝ) 1, Complex.exp (Complex.I * w * (s : ℂ))‖ ≤
      2 * Real.exp |w.im| := by
    calc ‖∫ s in Set.Icc (-1 : ℝ) 1, Complex.exp (Complex.I * w * (s : ℂ))‖
        ≤ Real.exp |w.im| * (volume : Measure ℝ).real (Set.Icc (-1 : ℝ) 1) := by
          simpa [mul_comm] using MeasureTheory.norm_setIntegral_le_of_norm_le_const
            (μ := (volume : Measure ℝ))
            (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).measure_lt_top hbd
      _ = 2 * Real.exp |w.im| := by rw [Real.volume_real_Icc_of_le (by norm_num)]; ring
  calc (2 : ℝ)⁻¹ * ‖∫ s in Set.Icc (-1 : ℝ) 1, Complex.exp (Complex.I * w * (s : ℂ))‖
      ≤ (2 : ℝ)⁻¹ * (2 * Real.exp |w.im|) := by gcongr
    _ = Real.exp |w.im| := by ring

private lemma sincC_ofReal (r : ℝ) : sincC (r : ℂ) = (Real.sinc r : ℂ) := by
  dsimp only [sincC]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rcases eq_or_ne r 0 with rfl | hr
  · simp [Real.sinc_zero]; norm_num
  · have hir : Complex.I * (r : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hr)
    let G : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * (r : ℂ) * (s : ℂ)) / (Complex.I * (r : ℂ))
    have hG : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt G (Complex.exp (Complex.I * (r : ℂ) * (s : ℂ))) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (r : ℂ) * (t : ℂ))
          (Complex.I * (r : ℂ)) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (Complex.I * (r : ℂ))
      simpa [G, mul_div_cancel_right₀ _ hir] using hlin.cexp.div_const (Complex.I * (r : ℂ))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp only [G]
    rw [← sub_div, Real.sinc_of_ne_zero hr]
    push_cast
    rw [show Complex.I * (r : ℂ) * (1 : ℂ) = (r : ℂ) * Complex.I by ring,
      show Complex.I * (r : ℂ) * (-1 : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    rw [show (Complex.cos r + Complex.sin r * Complex.I) -
        (Complex.cos r + -Complex.sin r * Complex.I) = 2 * Complex.I * Complex.sin r by ring,
      ← Complex.ofReal_sin]
    field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hr]

/-- **Duffin–Schaeffer Nonharmonic Fourier Frame Theorem**: for `0 < α`, `0 ≤ L`, `0 < ε`, and
`ε < 1`, there exist uniform frame bounds `0 < A ≤ B` depending only on `(α, L, ε)` such that
for every `(α, L, ε)`-uniform-density sequence `x : ℤ → ℝ`, the exponential family
`(expIccPiLp (x j))_{j ∈ ℤ}` is an `(A, B)`-Hilbert frame in `L²([-π, π], ℂ)`. -/
theorem exists_frame_bounds_duffinSchaeffer {α L ε : ℝ}
    (hα : 0 < α) (hL : 0 ≤ L) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ x : ℤ → ℝ, IsUniformDensitySeq α L ε x →
      InnerProductSpace.IsHilbertFrame ℂ (fun j ↦ expIccPiLp (x j)) A B := by
  obtain ⟨C, hC_pos, hC_samp⟩ := exists_sup_sampling_bound_of_isUniformDensitySeq hα hL hε0 hε1
  let σ : ℝ := Real.pi * (1 + 1 / ε) / 2
  let η : ℝ := σ - Real.pi
  have hη_pos : 0 < η := by
    have : 2 < 1 + 1 / ε := by linarith [(one_lt_div hε0).mpr hε1]
    dsimp only [η, σ]; nlinarith [Real.pi_pos]
  let B : ℝ := 4 * Real.pi * (1 / α + α * Real.pi ^ 2)
  let A₀ : ℝ := 2 * η / C ^ 2
  let A : ℝ := min A₀ B
  have hA_pos : 0 < A := lt_min (by positivity) (by positivity)
  have hAB : A ≤ B := min_le_right _ _
  refine ⟨A, B, hA_pos, hAB, fun x hx ↦ ?_⟩
  have hbes := isBesselFamily_expIccPiLp_of_separated hα hx.1
  refine InnerProductSpace.isHilbertFrame_iff.mpr
    ⟨hA_pos, hAB, fun u ↦ ⟨hbes.summable u, ?_, hbes.tsum_le u⟩⟩
  suffices hlow : A₀ * ‖u‖ ^ 2 ≤ ∑' j : ℤ, ‖⟪expIccPiLp (x j), u⟫_ℂ‖ ^ 2 by
    exact (mul_le_mul_of_nonneg_right (min_le_left A₀ B) (sq_nonneg ‖u‖)).trans hlow
  let h : ℂ → ℂ := fun z ↦ sincC ((η : ℂ) * z)
  have hh_diff : Differentiable ℂ h := differentiable_sincC.comp (differentiable_id.const_mul _)
  have hh_meas : Measurable h := hh_diff.continuous.measurable
  have hh_zero : h 0 = 1 := by
    dsimp only [h]
    rw [mul_zero, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, sincC_ofReal, Real.sinc_zero]; simp
  have hh_bd : ∀ z : ℂ, ‖h z‖ ≤ Real.exp (η * |z.im|) := fun z ↦ by
    dsimp only [h]
    have him : |((η : ℂ) * z).im| = η * |z.im| := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        abs_mul, abs_of_pos hη_pos]
    simpa [him, abs_of_pos hη_pos] using norm_sincC_le ((η : ℂ) * z)
  have hh_real : ∀ t : ℝ, ‖h (t : ℂ)‖ = |Real.sinc (η * t)| := fun t ↦ by
    dsimp only [h]; rw [← Complex.ofReal_mul, sincC_ofReal, Complex.norm_real, Real.norm_eq_abs]
  have hinner : ∀ j : ℤ, ‖⟪expIccPiLp (x j), u⟫_ℂ‖ ^ 2 = ‖fourierLaplace u (x j : ℂ)‖ ^ 2 :=
    fun j ↦ by rw [inner_expIccPiLp_eq_integral]; rfl
  have hsum_F : Summable (fun j : ℤ ↦ ‖fourierLaplace u (x j : ℂ)‖ ^ 2) := by
    simpa [hinner] using hbes.summable u
  have hsum_s : ∀ s : ℝ, Summable (fun j : ℤ ↦
      ‖fourierLaplace u (x j : ℂ)‖ ^ 2 * ‖h ((x j - s : ℝ) : ℂ)‖ ^ 2) := fun s ↦
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ by
      have h1 : ‖h ((x j - s : ℝ) : ℂ)‖ ≤ 1 := by simpa using hh_bd ((x j - s : ℝ) : ℂ)
      have hh1 : ‖h ((x j - s : ℝ) : ℂ)‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (h ((x j - s : ℝ) : ℂ))]
      simpa using mul_le_mul_of_nonneg_left hh1 (sq_nonneg ‖fourierLaplace u (x j : ℂ)‖)) hsum_F
  have hF_diff : Differentiable ℂ (fourierLaplace u) :=
    fun z ↦ (hasDerivAt_fourierLaplace u z).differentiableAt
  have hpt_sq : ∀ s : ℝ, ‖fourierLaplace u (s : ℂ)‖ ^ 2 ≤
      C ^ 2 * ∑' j : ℤ, ‖fourierLaplace u (x j : ℂ)‖ ^ 2 * ‖h ((x j - s : ℝ) : ℂ)‖ ^ 2 := fun s ↦ by
    let Fs : ℂ → ℂ := fun z ↦ fourierLaplace u z * h (z - (s : ℂ))
    let Mu : ℝ := ∫ t in Set.Icc (-Real.pi) Real.pi, ‖u t‖
    let Ms : ℝ := Real.sqrt (∑' j : ℤ,
      ‖fourierLaplace u (x j : ℂ)‖ ^ 2 * ‖h ((x j - s : ℝ) : ℂ)‖ ^ 2)
    have hFs_bd : ∀ z : ℂ, ‖Fs z‖ ≤ Mu * Real.exp (σ * |z.im|) := fun z ↦ by
      dsimp only [Fs]; rw [norm_mul]
      have h2 := hh_bd (z - (s : ℂ)); rw [show (z - (s : ℂ)).im = z.im by simp] at h2
      calc ‖fourierLaplace u z‖ * ‖h (z - (s : ℂ))‖
          ≤ (Mu * Real.exp (Real.pi * |z.im|)) * Real.exp (η * |z.im|) :=
            mul_le_mul (norm_fourierLaplace_le u z) h2 (norm_nonneg _)
              (mul_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _)
                (Real.exp_pos _).le)
        _ = Mu * Real.exp (σ * |z.im|) := by
            rw [mul_assoc, ← Real.exp_add, ← add_mul]; dsimp only [η]; ring_nf
    have hFs_samp : ∀ j : ℤ, ‖Fs (x j : ℂ)‖ ≤ Ms := fun j ↦
      (Real.le_sqrt (norm_nonneg _) (tsum_nonneg fun _ ↦ by positivity)).mpr <| by
        have heq : ‖Fs (x j : ℂ)‖ ^ 2 =
            ‖fourierLaplace u (x j : ℂ)‖ ^ 2 * ‖h ((x j - s : ℝ) : ℂ)‖ ^ 2 := by
          dsimp only [Fs]; rw [norm_mul, mul_pow, Complex.ofReal_sub]
        rw [heq]; exact (hsum_s s).le_tsum j (fun _ _ ↦ by positivity)
    have hres := hC_samp x hx Fs
      (hF_diff.mul (hh_diff.comp (differentiable_id.sub_const _))) Mu hFs_bd Ms hFs_samp s
    have hFs_s : Fs (s : ℂ) = fourierLaplace u (s : ℂ) := by
      dsimp only [Fs]; rw [sub_self, hh_zero, mul_one]
    rw [hFs_s] at hres
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hres 2
    rwa [mul_pow, Real.sq_sqrt (tsum_nonneg fun _ ↦ by positivity)] at hsq
  have hh_sq_int : Integrable (fun t : ℝ ↦ ‖h (t : ℂ)‖ ^ 2) volume ∧
      (∫ t : ℝ, ‖h (t : ℂ)‖ ^ 2) = Real.pi / η := by
    rw [show (fun t : ℝ ↦ ‖h (t : ℂ)‖ ^ 2) = fun t : ℝ ↦ (Real.sinc (η * t)) ^ 2 from
      funext fun t ↦ by rw [hh_real t, sq_abs]]
    have hsinc_sq : Integrable (fun t : ℝ ↦ (Real.sinc t) ^ 2) volume := by
      simpa [Real.norm_eq_abs, sq_abs] using (memLp_two_iff_integrable_sq_norm
        MeasureTheory.memLp_two_sinc.aestronglyMeasurable).mp MeasureTheory.memLp_two_sinc
    refine ⟨hsinc_sq.comp_mul_left' hη_pos.ne', ?_⟩
    rw [Measure.integral_comp_mul_left (fun t : ℝ ↦ (Real.sinc t) ^ 2) η,
      abs_inv, abs_of_pos hη_pos, smul_eq_mul, MeasureTheory.integral_sinc_sq, inv_mul_eq_div]
  have hm_h : Measurable (fun t : ℝ ↦ ENNReal.ofReal (‖h (t : ℂ)‖ ^ 2)) :=
    ((hh_meas.comp Complex.continuous_ofReal.measurable).norm.pow_const 2).ennreal_ofReal
  have hm_hs : ∀ j : ℤ, Measurable (fun s : ℝ ↦ ENNReal.ofReal (‖h ((x j - s : ℝ) : ℂ)‖ ^ 2)) :=
    fun j ↦ hm_h.comp (measurable_const.sub measurable_id)
  have hm_term : ∀ j : ℤ, Measurable (fun s : ℝ ↦
      ENNReal.ofReal (‖fourierLaplace u (x j : ℂ)‖ ^ 2 * ‖h ((x j - s : ℝ) : ℂ)‖ ^ 2)) := fun j ↦
    ((measurable_const.mul
      ((hh_meas.comp (Complex.continuous_ofReal.measurable.comp
        (measurable_const.sub measurable_id))).norm.pow_const 2))).ennreal_ofReal
  have hlint_h : ∀ j : ℤ,
      (∫⁻ s : ℝ, ENNReal.ofReal (‖h ((x j - s : ℝ) : ℂ)‖ ^ 2)) =
        ENNReal.ofReal (Real.pi / η) := fun j ↦ by
    have h1 := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (x j)).lintegral_comp
      (f := fun t : ℝ ↦ ENNReal.ofReal (‖h (t : ℂ)‖ ^ 2)) hm_h
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hh_sq_int.1 (.of_forall fun _ ↦ sq_nonneg _),
      hh_sq_int.2]
  obtain ⟨hF_sq_int, hF_planch⟩ := fourierLaplace_plancherel u
  have hlint_ineq : ENNReal.ofReal (2 * Real.pi * ‖u‖ ^ 2) ≤
      ENNReal.ofReal (C ^ 2 * (Real.pi / η) * ∑' j : ℤ, ‖fourierLaplace u (x j : ℂ)‖ ^ 2) := by
    rw [← hF_planch, ofReal_integral_eq_lintegral_ofReal hF_sq_int (.of_forall fun _ ↦ sq_nonneg _)]
    calc ∫⁻ s : ℝ, ENNReal.ofReal (‖fourierLaplace u (s : ℂ)‖ ^ 2)
        ≤ ∫⁻ s : ℝ, ENNReal.ofReal (C ^ 2) * ∑' j : ℤ,
            ENNReal.ofReal (‖fourierLaplace u (x j : ℂ)‖ ^ 2 * ‖h ((x j - s : ℝ) : ℂ)‖ ^ 2) :=
          lintegral_mono fun s ↦ by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum_s s),
              ← ENNReal.ofReal_mul (sq_nonneg C)]
            exact ENNReal.ofReal_le_ofReal (hpt_sq s)
      _ = ENNReal.ofReal (C ^ 2) * ∑' j : ℤ, ∫⁻ s : ℝ,
            ENNReal.ofReal (‖fourierLaplace u (x j : ℂ)‖ ^ 2 * ‖h ((x j - s : ℝ) : ℂ)‖ ^ 2) := by
          rw [lintegral_const_mul _ (Measurable.tsum hm_term),
            lintegral_tsum fun j ↦ (hm_term j).aemeasurable]
      _ = ENNReal.ofReal (C ^ 2) * ∑' j : ℤ,
            ENNReal.ofReal (‖fourierLaplace u (x j : ℂ)‖ ^ 2) * ENNReal.ofReal (Real.pi / η) := by
          congr 1; refine tsum_congr fun j ↦ ?_
          simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
          rw [lintegral_const_mul _ (hm_hs j), hlint_h j]
      _ = ENNReal.ofReal (C ^ 2 * (Real.pi / η) * ∑' j : ℤ, ‖fourierLaplace u (x j : ℂ)‖ ^ 2) := by
          rw [ENNReal.tsum_mul_right,
            ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_F,
            ← mul_assoc, mul_comm (ENNReal.ofReal (C ^ 2)), mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hreal_ineq : 2 * Real.pi * ‖u‖ ^ 2 ≤
      C ^ 2 * (Real.pi / η) * ∑' j : ℤ, ‖⟪expIccPiLp (x j), u⟫_ℂ‖ ^ 2 := by
    simpa [hinner] using
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
        (tsum_nonneg fun j : ℤ ↦ sq_nonneg ‖fourierLaplace u (x j : ℂ)‖))).mp hlint_ineq
  calc A₀ * ‖u‖ ^ 2
      = (2 * Real.pi * ‖u‖ ^ 2) / (C ^ 2 * (Real.pi / η)) := by
        dsimp only [A₀]; field_simp [hC_pos.ne', Real.pi_pos.ne', hη_pos.ne']
    _ ≤ ∑' j : ℤ, ‖⟪expIccPiLp (x j), u⟫_ℂ‖ ^ 2 := (div_le_iff₀' (by positivity)).mpr hreal_ineq

/-- **Uniform Perturbation Stability of Duffin–Schaeffer Frames**: for `0 ≤ L`, `0 < ε < 1`, and
`0 < δ < α / 2` (which in particular implies `0 < α`), there exist uniform frame bounds `0 < A ≤ B`
depending only on `(α, L, ε, δ)` such that every sequence `t : ℤ → ℝ` with
`t j ∈ [x j - δ, x j + δ]` for some `(α, L, ε)`-uniform-density sequence `x` generates an
`(A, B)`-Hilbert frame in `L²([-π, π], ℂ)`. -/
theorem exists_frame_bounds_duffinSchaeffer_perturbation {α L ε δ : ℝ}
    (hL : 0 ≤ L) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ : δ < α / 2) :
    ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ x : ℤ → ℝ, IsUniformDensitySeq α L ε x →
      ∀ t : ℤ → ℝ, (∀ j : ℤ, t j ∈ Set.Icc (x j - δ) (x j + δ)) →
        InnerProductSpace.IsHilbertFrame ℂ (fun j ↦ expIccPiLp (t j)) A B := by
  obtain ⟨A, B, hA, hAB, hframe⟩ :=
    exists_frame_bounds_duffinSchaeffer (by linarith : 0 < α - 2 * δ) (by linarith : 0 ≤ L + δ)
      hε0 hε1
  exact ⟨A, B, hA, hAB, fun x hx t ht ↦ hframe t (hx.perturb ht)⟩

end DuffinSchaeffer

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

/-- The oversampled half-integer lattice `j ↦ j * (1 / 2)` is a `(1 / 2, 0, 1 / 2)`-uniform-density
sequence. -/
theorem isUniformDensitySeq_half_lattice :
    IsUniformDensitySeq (1 / 2) 0 (1 / 2) (fun j : ℤ ↦ (j : ℝ) * (1 / 2)) := by
  refine ⟨fun j k hjk ↦ ?_, fun j ↦ by simp⟩
  have habs_real : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hjk)
  calc (1 / 2 : ℝ) = 1 * (1 / 2) := (one_mul _).symm
    _ ≤ |(j : ℝ) - (k : ℝ)| * (1 / 2) := by gcongr
    _ = |(j : ℝ) * (1 / 2) - (k : ℝ) * (1 / 2)| := by
      rw [← sub_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Positive witness: the oversampled exponential family `(expIccPiLp (j / 2))_{j ∈ ℤ}` forms a
Hilbert frame on `L²([-π, π], ℂ)`. -/
theorem exists_frame_bounds_half_lattice :
    ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
      (fun j : ℤ ↦ expIccPiLp ((j : ℝ) * (1 / 2))) A B := by
  obtain ⟨A, B, _, _, hframe⟩ :=
    exists_frame_bounds_duffinSchaeffer (α := 1 / 2) (L := 0) (ε := 1 / 2)
      (by norm_num) le_rfl (by norm_num) (by norm_num)
  exact ⟨A, B, hframe _ isUniformDensitySeq_half_lattice⟩

/-- Negative witness: no constant sequence `j ↦ c` satisfies `IsUniformDensitySeq α L ε` when
`0 < α`. -/
theorem not_isUniformDensitySeq_const {α L ε : ℝ} (hα : 0 < α) (c : ℝ) :
    ¬ IsUniformDensitySeq α L ε (fun _ : ℤ ↦ c) := fun hx ↦ by
  have h := hx.1 0 1 zero_ne_one; simp only [sub_self, abs_zero] at h; linarith

/-- Negative witness: the constant exponential family `j ↦ expIccPiLp 0` is not a `B`-Bessel
family for any `B : ℝ`. -/
theorem not_isBesselFamily_expIccPiLp_zero (B : ℝ) :
    ¬ InnerProductSpace.IsBesselFamily ℂ (fun _ : ℤ ↦ expIccPiLp 0) B := fun hbes ↦ by
  have hsum := hbes.summable (expIccPiLp 0)
  have hconst : (fun _ : ℤ ↦ ‖⟪expIccPiLp 0, expIccPiLp 0⟫_ℂ‖ ^ 2) =
      fun _ : ℤ ↦ (2 * Real.pi) ^ 2 := funext fun _ ↦ by
    simp [inner_self_eq_norm_sq_to_K, norm_expIccPiLp_sq]
  rw [hconst] at hsum
  have h0 : (2 * Real.pi) ^ 2 = 0 := tendsto_nhds_unique tendsto_const_nhds
    (hsum.comp_injective Int.ofNat_injective).tendsto_atTop_zero
  nlinarith [Real.pi_pos]

/-- Negative witness: the constant exponential family `j ↦ expIccPiLp 0` is not a Hilbert frame
for any bounds `A, B : ℝ`. -/
theorem not_isHilbertFrame_expIccPiLp_zero (A B : ℝ) :
    ¬ InnerProductSpace.IsHilbertFrame ℂ (fun _ : ℤ ↦ expIccPiLp 0) A B :=
  fun hf ↦ not_isBesselFamily_expIccPiLp_zero B hf.isBesselFamily

end Witnesses

end Fourier
