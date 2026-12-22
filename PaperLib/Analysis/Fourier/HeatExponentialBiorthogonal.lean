module

public import PaperLib.Analysis.LaplaceTransform.PaleyWiener.TwoSided
public import PaperLib.Analysis.SpecialFunctions.ComplexSinc
public import Mathlib.Analysis.Fourier.LpSpace

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Biorthogonal Systems for Heat Exponentials via Paley--Wiener Multipliers

This module constructs biorthogonal families in $L^2([0, t_2], \mathbb{C})$ for the heat
exponential sequence $\{e^{(n+1)^2 \pi^2 t}\}_{n \in \mathbb{N}}$ ($t_2 > 0$) satisfying the
Fattorini--Russell subexponential norm bound $\|w_n\|_{L^2([0,t_2])} < K_\varepsilon
e^{\varepsilon (n+1)^2 \pi^2}$ for every $\varepsilon > 0$.

The construction combines:
1. The entire square-root sinc function `Fourier.entireSincSqrt` ($S(w) = \sum_{k=0}^\infty
   (-w)^k/(2k+1)!$, satisfying $S(z^2) = \mathrm{sinc}(z)$) and its divided-difference
   interpolants `Fourier.heatSlope` annihilating every node $\zeta_m = \frac{i}{2}(m+1)^2 \pi$
   with $m \ne n$.
2. An infinite $\mathrm{sinc}$ decay product `Fourier.sincDecayProduct` with telescoping weights
   $\beta_j(c) = c ((j+1)^{-1/2} - (j+2)^{-1/2})$, which is entire of exponential type $c$,
   satisfies $|M_c(iy)| \ge 1$ along the imaginary axis, and decays like
   $\exp(-a_c |\zeta|^{2/3})$ in horizontal strips.
3. Two-sided rapid Paley--Wiener inversion
   (`PaleyWiener.fourierLaplaceInterval_fourierInv_schwartz`) and Plancherel's isometry
   (`Lp.fourierTransformₗᵢ`).

## Main declarations

- `Fourier.entireSincSqrt`, `Fourier.entireSincSqrt_sq`, `Fourier.analyticAt_entireSincSqrt`,
  `Fourier.differentiable_entireSincSqrt`, `Fourier.norm_entireSincSqrt_le`
- `Fourier.heatExponential`, `Fourier.heatExponentialLp`, `Fourier.heatNode`, `Fourier.heatSlope`,
  `Fourier.differentiable_heatSlope`, `Fourier.heatSlope_node_ne`, `Fourier.norm_heatSlope_self`,
  `Fourier.norm_heatSlope_real_le`, `Fourier.exists_norm_heatSlope_le`
- `Fourier.sincTelescopingWeight`, `Fourier.sincDecayProduct`,
  `Fourier.hasSum_sincTelescopingWeight`, `Fourier.differentiable_sincDecayProduct`,
  `Fourier.one_le_norm_sincDecayProduct_I_mul`, `Fourier.norm_sincDecayProduct_le`
- `Fourier.exists_biorthogonal_heatExponential`, `Fourier.exists_biorthogonal_heatExponentialLp`

## References

* B. Shklyar, *On Zero Controllability of Evolution Equations*, arXiv:0906.3303 (2009) (source
  licensed under CC BY 3.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped InnerProductSpace ENNReal FourierTransform Real SchwartzMap

namespace Fourier

/-! ### 1. Entire square-root sinc function and divided-difference interpolants -/

section EntireSincSqrt

/-- Entire function $S(w) = \sum_{k=0}^{\infty} (-w)^k / (2k + 1)!$ satisfying
$S(z^2) = \mathrm{sinc}(z)$ for all $z \in \mathbb{C}$. -/
def entireSincSqrt (w : ℂ) : ℂ :=
  ∑' k : ℕ, (-w) ^ k / (Nat.factorial (2 * k + 1) : ℂ)

/-- Definitional unfolding of `Fourier.entireSincSqrt`. -/
lemma entireSincSqrt_def (w : ℂ) :
    entireSincSqrt w = ∑' k : ℕ, (-w) ^ k / (Nat.factorial (2 * k + 1) : ℂ) := by
  rw [entireSincSqrt]

private def entireSincSqrtSeries : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ fun k : ℕ ↦
    (-1 : ℂ) ^ k / (Nat.factorial (2 * k + 1) : ℂ)

private lemma entireSincSqrtSeries_radius_eq_top : entireSincSqrtSeries.radius = ⊤ := by
  refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ ?_
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  simp only [entireSincSqrtSeries, FormalMultilinearSeries.ofScalars_norm, norm_div, norm_pow,
    norm_neg, norm_one, one_pow, Complex.norm_natCast]
  have hle : (Nat.factorial k : ℝ) ≤ (Nat.factorial (2 * k + 1) : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega : k ≤ 2 * k + 1)
  have hk_pos : (0 : ℝ) < Nat.factorial k := by positivity
  rw [one_div]
  calc (Nat.factorial (2 * k + 1) : ℝ)⁻¹ * (r : ℝ) ^ k
      ≤ (Nat.factorial k : ℝ)⁻¹ * (r : ℝ) ^ k := by gcongr
    _ = (r : ℝ) ^ k / Nat.factorial k := by ring

private lemma hasFPowerSeriesOnBall_entireSincSqrt :
    HasFPowerSeriesOnBall entireSincSqrt entireSincSqrtSeries 0 ⊤ := by
  refine ⟨entireSincSqrtSeries_radius_eq_top ▸ le_rfl, WithTop.top_pos, fun {y} _ ↦ ?_⟩
  rw [zero_add]
  have hs : Summable fun k : ℕ ↦ ‖((-1 : ℂ) ^ k / (Nat.factorial (2 * k + 1) : ℂ)) * y ^ k‖ := by
    refine (Real.summable_pow_div_factorial ‖y‖).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast, norm_pow]
    have hle : (Nat.factorial k : ℝ) ≤ (Nat.factorial (2 * k + 1) : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : k ≤ 2 * k + 1)
    have hk_pos : (0 : ℝ) < Nat.factorial k := by positivity
    calc (1 / (Nat.factorial (2 * k + 1) : ℝ)) * ‖y‖ ^ k
        ≤ (1 / (Nat.factorial k : ℝ)) * ‖y‖ ^ k := by gcongr
      _ = ‖y‖ ^ k / Nat.factorial k := by ring
  have h_eq : (fun k : ℕ ↦ (-y) ^ k / (Nat.factorial (2 * k + 1) : ℂ)) =
      fun k : ℕ ↦ ((-1 : ℂ) ^ k / (Nat.factorial (2 * k + 1) : ℂ)) * y ^ k := by
    ext k
    rw [neg_eq_neg_one_mul, mul_pow]
    ring
  have hhas : HasSum (fun k : ℕ ↦ ((-1 : ℂ) ^ k / (Nat.factorial (2 * k + 1) : ℂ)) * y ^ k)
      (entireSincSqrt y) := by
    rw [entireSincSqrt_def, h_eq]
    exact hs.of_norm.hasSum
  refine hhas.congr_fun fun k ↦ ?_
  simp [entireSincSqrtSeries, FormalMultilinearSeries.ofScalars]

/-- At $w = z^2$, `entireSincSqrt (z ^ 2)` equals `PaperLib.Complex.sinc z`. -/
@[simp]
theorem entireSincSqrt_sq (z : ℂ) : entireSincSqrt (z ^ 2) = PaperLib.Complex.sinc z := by
  rw [entireSincSqrt_def]
  have hhas : HasSum (fun k : ℕ ↦ (-(z ^ 2)) ^ k / (Nat.factorial (2 * k + 1) : ℂ))
      (PaperLib.Complex.sinc z) :=
    (PaperLib.Complex.hasSum_sinc z).congr_fun fun k ↦ by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
  exact hhas.tsum_eq

/-- `Fourier.entireSincSqrt` is complex analytic at every point of `ℂ`. -/
@[fun_prop]
theorem analyticAt_entireSincSqrt (w : ℂ) : AnalyticAt ℂ entireSincSqrt w :=
  hasFPowerSeriesOnBall_entireSincSqrt.analyticAt_of_mem (by simp)

/-- `Fourier.entireSincSqrt` is entire on `ℂ`. -/
@[fun_prop]
theorem differentiable_entireSincSqrt : Differentiable ℂ entireSincSqrt :=
  fun w ↦ (analyticAt_entireSincSqrt w).differentiableAt

/-- Global bound `‖entireSincSqrt w‖ ≤ Real.exp (Real.sqrt ‖w‖)` on `ℂ`. -/
theorem norm_entireSincSqrt_le (w : ℂ) : ‖entireSincSqrt w‖ ≤ Real.exp (Real.sqrt ‖w‖) := by
  let a : ℕ → ℂ := fun k ↦ (-w) ^ k / (Nat.factorial (2 * k + 1) : ℂ)
  have hsum_norm : Summable fun k : ℕ ↦ ‖a k‖ := by
    refine (Real.summable_pow_div_factorial ‖w‖).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    simp only [a, norm_div, norm_pow, norm_neg, Complex.norm_natCast]
    have hle : (Nat.factorial k : ℝ) ≤ (Nat.factorial (2 * k + 1) : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : k ≤ 2 * k + 1)
    have hk_pos : (0 : ℝ) < Nat.factorial k := by positivity
    exact div_le_div_of_nonneg_left (by positivity) hk_pos hle
  have hsum_exp : HasSum (fun m : ℕ ↦ (Real.sqrt ‖w‖) ^ m / (Nat.factorial m : ℝ))
      (Real.exp (Real.sqrt ‖w‖)) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [NormedSpace.exp_eq_tsum_div] using
      (NormedSpace.expSeries_div_summable (𝔸 := ℝ) (Real.sqrt ‖w‖)).hasSum
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun m n h ↦ by
    dsimp at h; omega
  have hsum_even : Summable fun k : ℕ ↦ (Real.sqrt ‖w‖) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) :=
    hsum_exp.summable.comp_injective hinj
  have htsum_even_le : ∑' k : ℕ, (Real.sqrt ‖w‖) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) ≤
      Real.exp (Real.sqrt ‖w‖) := by
    rw [← hsum_exp.tsum_eq]
    exact tsum_comp_le_tsum_of_inj hsum_exp.summable (fun m ↦ by positivity) hinj
  calc ‖entireSincSqrt w‖
      = ‖∑' k : ℕ, a k‖ := by rw [entireSincSqrt_def]
    _ ≤ ∑' k : ℕ, ‖a k‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, (Real.sqrt ‖w‖) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) := by
      refine hsum_norm.tsum_le_tsum (fun k ↦ ?_) hsum_even
      simp only [a, norm_div, norm_pow, norm_neg, Complex.norm_natCast]
      rw [pow_mul, Real.sq_sqrt (norm_nonneg w)]
      have hfac : (Nat.factorial (2 * k) : ℝ) ≤ (Nat.factorial (2 * k + 1) : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ (2 * k))
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
    _ ≤ Real.exp (Real.sqrt ‖w‖) := htsum_even_le

end EntireSincSqrt

section HeatNodesAndSlope

private lemma memLp_two_Icc_of_continuous {a b : ℝ} {f : ℝ → ℂ} (hc : Continuous f) :
    MemLp f 2 (volume.restrict (Icc a b)) :=
  (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    ((hc.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)

/-- The $m$-th heat exponential function $t \mapsto \exp\bigl(((m + 1)\pi)^2 t\bigr)$. -/
def heatExponential (m : ℕ) (t : ℝ) : ℂ :=
  Complex.exp ((((m + 1 : ℕ) : ℝ) * π) ^ 2 * (t : ℂ))

/-- Function-level unfolding of `Fourier.heatExponential`. -/
lemma heatExponential_def (m : ℕ) :
    heatExponential m = fun t : ℝ ↦ Complex.exp ((((m + 1 : ℕ) : ℝ) * π) ^ 2 * (t : ℂ)) := by
  ext t; rw [heatExponential]

/-- Pointwise evaluation lemma for `Fourier.heatExponential`. -/
@[simp]
lemma heatExponential_apply (m : ℕ) (t : ℝ) :
    heatExponential m t = Complex.exp ((((m + 1 : ℕ) : ℝ) * π) ^ 2 * (t : ℂ)) := by
  rw [heatExponential]

private lemma continuous_heatExponential (m : ℕ) : Continuous (heatExponential m) := by
  rw [heatExponential_def]
  fun_prop

/-- The $m$-th heat exponential embedded into $L^2([0, t_1], \mathbb{C})$. -/
def heatExponentialLp (t₁ : ℝ) (m : ℕ) : Lp ℂ 2 (volume.restrict (Icc 0 t₁)) :=
  (memLp_two_Icc_of_continuous (continuous_heatExponential m)).toLp (heatExponential m)

/-- Almost-everywhere evaluation of `Fourier.heatExponentialLp`. -/
lemma coeFn_heatExponentialLp (t₁ : ℝ) (m : ℕ) :
    (heatExponentialLp t₁ m : ℝ → ℂ) =ᵐ[volume.restrict (Icc 0 t₁)] heatExponential m := by
  rw [heatExponentialLp]
  exact MemLp.coeFn_toLp (memLp_two_Icc_of_continuous (continuous_heatExponential m))

/-- Spectral Fourier--Laplace node $\zeta_m = \frac{i}{2}(m + 1)^2 \pi \in \mathbb{C}$. -/
def heatNode (m : ℕ) : ℂ :=
  Complex.I * (((((m + 1 : ℕ) : ℝ) * π) ^ 2 / (2 * π) : ℝ) : ℂ)

/-- Definitional unfolding of `Fourier.heatNode`. -/
lemma heatNode_def (m : ℕ) :
    heatNode m = Complex.I * (((((m + 1 : ℕ) : ℝ) * π) ^ 2 / (2 * π) : ℝ) : ℂ) := by
  rw [heatNode]

private lemma neg_two_pi_I_mul_heatNode (m : ℕ) :
    -2 * (π : ℂ) * Complex.I * heatNode m = ((((m + 1 : ℕ) : ℂ) * (π : ℂ)) ^ 2) := by
  rw [heatNode_def]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma heatNode_im (m : ℕ) :
    (heatNode m).im = ((m + 1 : ℕ) : ℝ) ^ 2 * π / 2 := by
  rw [heatNode_def]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  simp only [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul,
    Complex.ofReal_re, zero_add]
  field_simp [hpi]

private lemma heatNode_injective : Function.Injective heatNode := by
  intro m n hmn
  have him : (heatNode m).im = (heatNode n).im := congrArg Complex.im hmn
  rw [heatNode_im, heatNode_im] at him
  have hsq : ((m + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have hpi : (0 : ℝ) < π := Real.pi_pos
    exact mul_right_cancel₀ hpi.ne' (by linarith)
  have hmn_nat : (m + 1 : ℕ) = n + 1 := by
    exact_mod_cast (sq_eq_sq₀ (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
      (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))).mp hsq
  omega

private def heatBase (ζ : ℂ) : ℂ :=
  entireSincSqrt (-2 * (π : ℂ) * Complex.I * ζ)

private lemma analyticAt_heatBase (ζ : ℂ) : AnalyticAt ℂ heatBase ζ :=
  (analyticAt_entireSincSqrt _).comp (by fun_prop)

private lemma heatBase_heatNode (m : ℕ) : heatBase (heatNode m) = 0 := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hne : (((m + 1 : ℕ) : ℂ) * (π : ℂ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) hpi
  rw [heatBase, neg_two_pi_I_mul_heatNode, entireSincSqrt_sq, PaperLib.Complex.sinc_of_ne_zero hne]
  have hsin : Complex.sin (((m + 1 : ℕ) : ℂ) * (π : ℂ)) = 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sin,
      Real.sin_nat_mul_pi, Complex.ofReal_zero]
  rw [hsin, zero_div]

/-- The $n$-th divided-difference interpolant
$Q_n(\zeta) = \mathrm{dslope}(B, \zeta_n)(\zeta)$ where $B(\zeta) = S(-2\pi i \zeta)$. -/
def heatSlope (n : ℕ) (ζ : ℂ) : ℂ :=
  dslope (fun z ↦ entireSincSqrt (-2 * (π : ℂ) * Complex.I * z)) (heatNode n) ζ

/-- Definitional unfolding of `Fourier.heatSlope`. -/
lemma heatSlope_def (n : ℕ) (ζ : ℂ) :
    heatSlope n ζ =
      dslope (fun z ↦ entireSincSqrt (-2 * (π : ℂ) * Complex.I * z)) (heatNode n) ζ := by
  rw [heatSlope]

private lemma heatSlope_eq_dslope_heatBase (n : ℕ) :
    heatSlope n = dslope heatBase (heatNode n) := by
  ext ζ; rw [heatSlope_def]; rfl

/-- Each divided-difference interpolant `heatSlope n` is entire on `ℂ`. -/
@[fun_prop]
theorem differentiable_heatSlope (n : ℕ) : Differentiable ℂ (heatSlope n) := fun ζ ↦ by
  rw [heatSlope_eq_dslope_heatBase]
  exact ((analyticAt_heatBase _).dslope (heatNode n) (z := ζ)).differentiableAt

/-- `heatSlope n` vanishes at every spectral node `heatNode m` with `m ≠ n`. -/
theorem heatSlope_node_ne {m n : ℕ} (hmn : m ≠ n) : heatSlope n (heatNode m) = 0 := by
  have hne : heatNode m ≠ heatNode n := fun h ↦ hmn (heatNode_injective h)
  rw [heatSlope_eq_dslope_heatBase, dslope_of_ne _ hne, slope_def_field, heatBase_heatNode,
    heatBase_heatNode, sub_zero, zero_div]

/-- Exact modulus at the $n$-th node:
`‖heatSlope n (heatNode n)‖ = 1 / (((n + 1 : ℕ) : ℝ) ^ 2 * π)`. -/
theorem norm_heatSlope_self (n : ℕ) :
    ‖heatSlope n (heatNode n)‖ = 1 / (((n + 1 : ℕ) : ℝ) ^ 2 * π) := by
  let z₀ : ℂ := ((n + 1 : ℕ) : ℝ) * (π : ℂ)
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz₀ : z₀ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) hpi
  have hcomp :
      (fun z : ℂ ↦ heatBase (Complex.I * z ^ 2 / (2 * (π : ℂ)))) = PaperLib.Complex.sinc := by
    ext z
    have hmul : -2 * (π : ℂ) * Complex.I * (Complex.I * z ^ 2 / (2 * (π : ℂ))) = z ^ 2 := by
      field_simp [hpi]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [heatBase, hmul, entireSincSqrt_sq]
  have hnode_z₀ : Complex.I * z₀ ^ 2 / (2 * (π : ℂ)) = heatNode n := by
    rw [heatNode_def]
    push_cast [z₀]
    ring
  have hd_sinc : HasDerivAt PaperLib.Complex.sinc (((-1 : ℂ) ^ (n + 1)) / z₀) z₀ := by
    have hne : ∀ᶠ z in 𝓝 z₀, PaperLib.Complex.sinc z = Complex.sin z / z := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz₀] with z hz
      exact PaperLib.Complex.sinc_of_ne_zero hz
    have hq : HasDerivAt (fun z : ℂ ↦ Complex.sin z / z)
        ((Complex.cos z₀ * z₀ - Complex.sin z₀ * 1) / z₀ ^ 2) z₀ :=
      (Complex.hasDerivAt_sin z₀).div (hasDerivAt_id z₀) hz₀
    have hsin0 : Complex.sin z₀ = 0 := by
      dsimp [z₀]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sin,
        Real.sin_nat_mul_pi, Complex.ofReal_zero]
    have hcos0 : Complex.cos z₀ = (-1 : ℂ) ^ (n + 1) := by
      dsimp [z₀]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos,
        Real.cos_nat_mul_pi]
      push_cast
      rfl
    refine hq.congr_of_eventuallyEq hne |>.congr_deriv ?_
    rw [hsin0, hcos0, mul_one, sub_zero, sq, mul_div_mul_right _ _ hz₀]
  have hd_quad : HasDerivAt (fun z : ℂ ↦ Complex.I * z ^ 2 / (2 * (π : ℂ)))
      (Complex.I * z₀ / (π : ℂ)) z₀ := by
    have h := (hasDerivAt_pow 2 z₀).const_mul Complex.I |>.div_const (2 * (π : ℂ))
    refine h.congr_deriv ?_
    ring
  have hd_base : HasDerivAt heatBase (deriv heatBase (heatNode n)) (heatNode n) :=
    (analyticAt_heatBase (heatNode n)).differentiableAt.hasDerivAt
  have hd_comp : HasDerivAt PaperLib.Complex.sinc
      (deriv heatBase (heatNode n) * (Complex.I * z₀ / (π : ℂ))) z₀ := by
    have hd_comp0 :
        HasDerivAt (heatBase ∘ fun z : ℂ ↦ Complex.I * z ^ 2 / (2 * (π : ℂ)))
          (deriv heatBase (heatNode n) * (Complex.I * z₀ / (π : ℂ))) z₀ :=
      HasDerivAt.comp z₀ (hnode_z₀.symm ▸ hd_base) hd_quad
    exact (show (heatBase ∘ fun z : ℂ ↦ Complex.I * z ^ 2 / (2 * (π : ℂ))) =
      PaperLib.Complex.sinc from hcomp) ▸ hd_comp0
  have heq_deriv : deriv heatBase (heatNode n) * (Complex.I * z₀ / (π : ℂ)) =
      (-1 : ℂ) ^ (n + 1) / z₀ :=
    hd_comp.unique hd_sinc
  have hsame : heatSlope n (heatNode n) = deriv heatBase (heatNode n) := by
    rw [heatSlope_eq_dslope_heatBase, dslope_same]
  rw [hsame]
  have hderiv_eq : deriv heatBase (heatNode n) =
      (-1 : ℂ) ^ (n + 1) * (π : ℂ) / (Complex.I * z₀ ^ 2) := by
    calc deriv heatBase (heatNode n)
        = (deriv heatBase (heatNode n) * (Complex.I * z₀ / (π : ℂ))) *
            ((π : ℂ) / (Complex.I * z₀)) := by
          field_simp [hpi, hz₀]
      _ = ((-1 : ℂ) ^ (n + 1) / z₀) * ((π : ℂ) / (Complex.I * z₀)) := by rw [heq_deriv]
      _ = (-1 : ℂ) ^ (n + 1) * (π : ℂ) / (Complex.I * z₀ ^ 2) := by ring
  rw [hderiv_eq, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_mul, Complex.norm_I, one_mul,
    norm_pow]
  have hz₀_norm : ‖z₀‖ = ((n + 1 : ℕ) : ℝ) * π := by
    dsimp [z₀]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity [Real.pi_pos])]
  rw [hz₀_norm]
  have hpi_r : (0 : ℝ) < π := Real.pi_pos
  have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  field_simp [hpi_r.ne', hn_pos.ne']

/-- Uniform exponential bound on the real axis independent of `n`:
`‖heatSlope n (ξ : ℂ)‖ ≤ Real.exp (Real.sqrt (2 * π * |ξ|))`. -/
theorem norm_heatSlope_real_le (n : ℕ) (ξ : ℝ) :
    ‖heatSlope n (ξ : ℂ)‖ ≤ Real.exp (Real.sqrt (2 * π * |ξ|)) := by
  have hdist : 1 ≤ ‖(ξ : ℂ) - heatNode n‖ := by
    have him : 1 ≤ |((ξ : ℂ) - heatNode n).im| := by
      rw [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, heatNode_im,
        abs_of_pos (by positivity [Real.pi_pos])]
      have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
        nlinarith
      nlinarith [Real.pi_gt_three]
    exact him.trans (Complex.abs_im_le_norm _)
  have hne : (ξ : ℂ) ≠ heatNode n := by
    intro h
    rw [h, sub_self, norm_zero] at hdist
    linarith
  rw [heatSlope_eq_dslope_heatBase, dslope_of_ne _ hne, slope_def_field, heatBase_heatNode,
    sub_zero, norm_div]
  calc ‖heatBase (ξ : ℂ)‖ / ‖(ξ : ℂ) - heatNode n‖
      ≤ ‖heatBase (ξ : ℂ)‖ / 1 := by gcongr
    _ = ‖heatBase (ξ : ℂ)‖ := div_one _
    _ ≤ Real.exp (Real.sqrt ‖-2 * (π : ℂ) * Complex.I * (ξ : ℂ)‖) := norm_entireSincSqrt_le _
    _ = Real.exp (Real.sqrt (2 * π * |ξ|)) := by
      congr 2
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]

/-- Global exponential-type bound `‖heatSlope n ζ‖ ≤ C * Real.exp (Real.sqrt (2 * π * ‖ζ‖))`. -/
theorem exists_norm_heatSlope_le (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ζ : ℂ, ‖heatSlope n ζ‖ ≤ C * Real.exp (Real.sqrt (2 * π * ‖ζ‖)) := by
  have hcont : ContinuousOn (heatSlope n) (Metric.closedBall (heatNode n) 1) :=
    (differentiable_heatSlope n).continuous.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_closedBall (heatNode n) 1).exists_bound_of_continuousOn hcont
  refine ⟨max B 1, le_max_right B 1, fun ζ ↦ ?_⟩
  by_cases hmem : ζ ∈ Metric.closedBall (heatNode n) 1
  · have hb : ‖heatSlope n ζ‖ ≤ B := hB ζ hmem
    have hexp : 1 ≤ Real.exp (Real.sqrt (2 * π * ‖ζ‖)) :=
      Real.one_le_exp (Real.sqrt_nonneg _)
    calc ‖heatSlope n ζ‖
        ≤ B := hb
      _ ≤ max B 1 := le_max_left B 1
      _ = max B 1 * 1 := (mul_one _).symm
      _ ≤ max B 1 * Real.exp (Real.sqrt (2 * π * ‖ζ‖)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
  · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hmem
    have hne : ζ ≠ heatNode n := fun h ↦ by rw [h, sub_self, norm_zero] at hmem; linarith
    rw [heatSlope_eq_dslope_heatBase, dslope_of_ne _ hne, slope_def_field, heatBase_heatNode,
      sub_zero, norm_div]
    have hle_exp : ‖heatBase ζ‖ / ‖ζ - heatNode n‖ ≤ Real.exp (Real.sqrt (2 * π * ‖ζ‖)) := by
      calc ‖heatBase ζ‖ / ‖ζ - heatNode n‖
          ≤ ‖heatBase ζ‖ / 1 := by gcongr
        _ = ‖heatBase ζ‖ := div_one _
        _ ≤ Real.exp (Real.sqrt ‖-2 * (π : ℂ) * Complex.I * ζ‖) := norm_entireSincSqrt_le _
        _ = Real.exp (Real.sqrt (2 * π * ‖ζ‖)) := by
          congr 2
          rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    calc ‖heatBase ζ‖ / ‖ζ - heatNode n‖
        ≤ 1 * Real.exp (Real.sqrt (2 * π * ‖ζ‖)) := by simpa using hle_exp
      _ ≤ max B 1 * Real.exp (Real.sqrt (2 * π * ‖ζ‖)) :=
        mul_le_mul_of_nonneg_right (le_max_right B 1) (Real.exp_pos _).le

end HeatNodesAndSlope

/-! ### 2. Telescoping sinc product multiplier -/

section SincProductMultiplier

/-- Telescoping weight $\beta_j(c) = c \bigl((j+1)^{-1/2} - (j+2)^{-1/2}\bigr)$. -/
def sincTelescopingWeight (c : ℝ) (j : ℕ) : ℝ :=
  c * ((Real.sqrt ((j + 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt ((j + 2 : ℕ) : ℝ))⁻¹)

/-- Definitional unfolding of `Fourier.sincTelescopingWeight`. -/
lemma sincTelescopingWeight_def (c : ℝ) (j : ℕ) :
    sincTelescopingWeight c j =
      c * ((Real.sqrt ((j + 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt ((j + 2 : ℕ) : ℝ))⁻¹) := by
  rw [sincTelescopingWeight]

private lemma sincTelescopingWeight_pos {c : ℝ} (hc : 0 < c) (j : ℕ) :
    0 < sincTelescopingWeight c j := by
  rw [sincTelescopingWeight_def]
  refine mul_pos hc (sub_pos.mpr ?_)
  exact inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_lt_sqrt (by positivity) (by norm_cast; omega))

private lemma sincTelescopingWeight_le {c : ℝ} (hc : 0 ≤ c) (j : ℕ) :
    sincTelescopingWeight c j ≤ c := by
  rw [sincTelescopingWeight_def]
  refine mul_le_of_le_one_right hc ?_
  have h1 : (1 : ℝ) ≤ Real.sqrt ((j + 1 : ℕ) : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_cast; omega)
  have hinv : (Real.sqrt ((j + 1 : ℕ) : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have h2 : (0 : ℝ) ≤ (Real.sqrt ((j + 2 : ℕ) : ℝ))⁻¹ := by positivity
  linarith

/-- The telescoping weights sum to `c`: `HasSum (sincTelescopingWeight c) c`. -/
theorem hasSum_sincTelescopingWeight (c : ℝ) : HasSum (sincTelescopingWeight c) c := by
  let g : ℕ → ℝ := fun k ↦ c * (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹
  have hg_zero : Tendsto g atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun k : ℕ ↦ Real.sqrt ((k + 1 : ℕ) : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa [g] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsqrt)
  have hg0 : g 0 = c := by simp [g]
  have hmono : ∀ j : ℕ,
      (Real.sqrt ((j + 1 + 1 : ℕ) : ℝ))⁻¹ ≤ (Real.sqrt ((j + 1 : ℕ) : ℝ))⁻¹ := fun j ↦
    inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by norm_cast; omega))
  have htend_sub : Tendsto (fun N : ℕ ↦ ∑ j ∈ range N, (g j - g (j + 1))) atTop (𝓝 (g 0 - 0)) := by
    have hsum_eq : (fun N : ℕ ↦ ∑ j ∈ range N, (g j - g (j + 1))) = fun N ↦ g 0 - g N := by
      ext N; exact sum_range_sub' g N
    rw [hsum_eq]
    exact tendsto_const_nhds.sub hg_zero
  rcases le_or_gt 0 c with hc | hc
  · have htel : HasSum (fun j : ℕ ↦ g j - g (j + 1)) (g 0 - 0) :=
      (hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ sub_nonneg.mpr
        (mul_le_mul_of_nonneg_left (hmono j) hc)) _).mpr htend_sub
    rw [hg0, sub_zero] at htel
    refine htel.congr_fun fun j ↦ ?_
    rw [sincTelescopingWeight_def, show j + 2 = j + 1 + 1 from rfl]
    dsimp [g]; ring
  · have htel_neg : HasSum (fun j : ℕ ↦ -(g j - g (j + 1))) (-(g 0 - 0)) := by
      refine (hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ ?_) _).mpr ?_
      · rw [neg_sub, sub_nonneg]
        dsimp [g]
        exact mul_le_mul_of_nonpos_left (hmono j) hc.le
      · simpa only [Finset.sum_neg_distrib] using htend_sub.neg
    have htel := htel_neg.neg
    simp only [neg_neg] at htel
    rw [hg0, sub_zero] at htel
    refine htel.congr_fun fun j ↦ ?_
    rw [sincTelescopingWeight_def, show j + 2 = j + 1 + 1 from rfl]
    dsimp [g]; ring

/-- Square summability of `sincTelescopingWeight c`. -/
theorem summable_sincTelescopingWeight_sq {c : ℝ} (hc : 0 ≤ c) :
    Summable fun j : ℕ ↦ sincTelescopingWeight c j ^ 2 := by
  refine ((hasSum_sincTelescopingWeight c).summable.mul_left c).of_nonneg_of_le
    (fun _ ↦ sq_nonneg _) fun j ↦ ?_
  rw [sq]
  rcases eq_or_lt_of_le hc with rfl | hcp
  · simp [sincTelescopingWeight_def]
  · rw [mul_comm c (sincTelescopingWeight c j)]
    exact mul_le_mul_of_nonneg_left (sincTelescopingWeight_le hc j)
      (sincTelescopingWeight_pos hcp j).le

/-- Asymptotic lower bound
`c / (2 * ((j + 2 : ℕ) : ℝ) * Real.sqrt ((j + 2 : ℕ) : ℝ)) ≤ sincTelescopingWeight c j`. -/
theorem sincTelescopingWeight_lower {c : ℝ} (hc : 0 ≤ c) (j : ℕ) :
    c / (2 * ((j + 2 : ℕ) : ℝ) * Real.sqrt ((j + 2 : ℕ) : ℝ)) ≤
      sincTelescopingWeight c j := by
  let a : ℝ := Real.sqrt ((j + 1 : ℕ) : ℝ)
  let b : ℝ := Real.sqrt ((j + 2 : ℕ) : ℝ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by norm_cast; omega)
  have hdiff_sq : b ^ 2 - a ^ 2 = 1 := by
    dsimp [a, b]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    push_cast; ring
  have hid : a⁻¹ - b⁻¹ = 1 / (a * b * (a + b)) := by
    have hdiff : b - a = 1 / (a + b) := by
      have habp : a + b ≠ 0 := by positivity
      rw [eq_div_iff habp]
      nlinarith [hdiff_sq]
    field_simp [ha_pos.ne', hb_pos.ne']
    nlinarith [hdiff_sq]
  have hden : a * b * (a + b) ≤ 2 * ((j + 2 : ℕ) : ℝ) * b := by
    have hb_sq : b * b = ((j + 2 : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
    calc a * b * (a + b)
        ≤ b * b * (b + b) := by gcongr
      _ = 2 * (b * b) * b := by ring
      _ = 2 * ((j + 2 : ℕ) : ℝ) * b := by rw [hb_sq]
  rw [sincTelescopingWeight_def, hid]
  have hlow : (2 * ((j + 2 : ℕ) : ℝ) * b)⁻¹ ≤ (a * b * (a + b))⁻¹ :=
    inv_anti₀ (by positivity) hden
  calc c / (2 * ((j + 2 : ℕ) : ℝ) * b)
      = c * (2 * ((j + 2 : ℕ) : ℝ) * b)⁻¹ := div_eq_mul_inv _ _
    _ ≤ c * (a * b * (a + b))⁻¹ := by gcongr
    _ = c * (1 / (a * b * (a + b))) := by rw [one_div]

/-- Infinite sinc decay product $M_c(\zeta) = \prod_{j=0}^\infty \mathrm{sinc}(\beta_j(c)\zeta)$. -/
def sincDecayProduct (c : ℝ) (ζ : ℂ) : ℂ :=
  ∏' j : ℕ, PaperLib.Complex.sinc ((sincTelescopingWeight c j : ℂ) * ζ)

/-- Definitional unfolding of `Fourier.sincDecayProduct`. -/
lemma sincDecayProduct_def (c : ℝ) (ζ : ℂ) :
    sincDecayProduct c ζ =
      ∏' j : ℕ, PaperLib.Complex.sinc ((sincTelescopingWeight c j : ℂ) * ζ) := by
  rw [sincDecayProduct]

private lemma norm_complexSinc_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖PaperLib.Complex.sinc z - 1‖ ≤ Real.exp 1 * ‖z‖ ^ 2 := by
  let term : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n * z ^ (2 * n) / (Nat.factorial (2 * n + 1) : ℂ)
  have hsum : HasSum term (PaperLib.Complex.sinc z) := PaperLib.Complex.hasSum_sinc z
  have ht0 : term 0 = 1 := by simp [term]
  have hshift : HasSum (fun k : ℕ ↦ term (k + 1)) (PaperLib.Complex.sinc z - 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr hsum
    simpa only [Finset.sum_range_one, ht0] using h
  have hbound : Summable fun k : ℕ ↦ ‖z‖ ^ 2 * ((1 : ℝ) ^ k / (Nat.factorial k : ℝ)) :=
    (Real.summable_pow_div_factorial 1).mul_left (‖z‖ ^ 2)
  have hterm_le : ∀ k : ℕ,
      ‖term (k + 1)‖ ≤ ‖z‖ ^ 2 * ((1 : ℝ) ^ k / (Nat.factorial k : ℝ)) := fun k ↦ by
    simp only [term, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast]
    have hp : ‖z‖ ^ (2 * (k + 1)) ≤ ‖z‖ ^ 2 := by
      rw [show 2 * (k + 1) = 2 + 2 * k by ring, pow_add]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
    have hfac : (Nat.factorial k : ℝ) ≤ (Nat.factorial (2 * (k + 1) + 1) : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    calc ‖z‖ ^ (2 * (k + 1)) / (Nat.factorial (2 * (k + 1) + 1) : ℝ)
        ≤ ‖z‖ ^ 2 / (Nat.factorial k : ℝ) :=
          div_le_div₀ (sq_nonneg _) hp (by positivity) hfac
      _ = ‖z‖ ^ 2 * (1 / (Nat.factorial k : ℝ)) := by ring
  have hnorm_sum : Summable fun k : ℕ ↦ ‖term (k + 1)‖ :=
    hbound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  have hexp : ∑' k : ℕ, ((1 : ℝ) ^ k / (Nat.factorial k : ℝ)) = Real.exp 1 := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  calc ‖PaperLib.Complex.sinc z - 1‖
      = ‖∑' k : ℕ, term (k + 1)‖ := by rw [hshift.tsum_eq]
    _ ≤ ∑' k : ℕ, ‖term (k + 1)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, ‖z‖ ^ 2 * ((1 : ℝ) ^ k / (Nat.factorial k : ℝ)) :=
        hnorm_sum.tsum_le_tsum hterm_le hbound
    _ = ‖z‖ ^ 2 * ∑' k : ℕ, ((1 : ℝ) ^ k / (Nat.factorial k : ℝ)) := tsum_mul_left
    _ = Real.exp 1 * ‖z‖ ^ 2 := by rw [hexp, mul_comm]

private lemma complex_sinc_eq_half_integral_cexp (z : ℂ) :
    PaperLib.Complex.sinc z =
      (2 : ℂ)⁻¹ * ∫ u in (-1 : ℝ)..1, Complex.exp (Complex.I * (u : ℂ) * z) := by
  by_cases hz : z = 0
  · subst hz; norm_num [PaperLib.Complex.sinc_zero]
  · rw [PaperLib.Complex.sinc_of_ne_zero hz]
    have hftc : ∫ u in (-1 : ℝ)..1, Complex.exp (Complex.I * (u : ℂ) * z) =
        Complex.exp (Complex.I * z) / (Complex.I * z) -
          Complex.exp (-Complex.I * z) / (Complex.I * z) := by
      have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * z) / (Complex.I * z))
            (Complex.exp (Complex.I * (u : ℂ) * z)) u := by
        intro u _
        have hd1 : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ) * z) (Complex.I * z) u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul Complex.I |>.mul_const z
        have hd2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * z))
            (Complex.exp (Complex.I * (u : ℂ) * z) * (Complex.I * z)) u :=
          (Complex.hasDerivAt_exp _).comp u hd1
        have hne : Complex.I * z ≠ 0 := mul_ne_zero Complex.I_ne_zero hz
        refine (hd2.div_const (Complex.I * z)).congr_deriv ?_
        rw [mul_div_cancel_right₀ _ hne]
      have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * z))
          volume (-1) 1 :=
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp
    rw [hftc, Complex.sin, div_eq_mul_inv]
    have hne : Complex.I * z ≠ 0 := mul_ne_zero Complex.I_ne_zero hz
    field_simp [hz]
    rw [Complex.I_sq]
    ring

private lemma norm_complexSinc_le_exp_abs_im (z : ℂ) :
    ‖PaperLib.Complex.sinc z‖ ≤ Real.exp |z.im| := by
  rw [complex_sinc_eq_half_integral_cexp, norm_mul, norm_inv, Complex.norm_ofNat]
  have hint : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ) * z))
      volume (-1) 1 :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hle : ‖∫ u in (-1 : ℝ)..1, Complex.exp (Complex.I * (u : ℂ) * z)‖ ≤
      ∫ u in (-1 : ℝ)..1, Real.exp |z.im| := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (-1 : ℝ) ≤ 1)).trans ?_
    refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) hint.norm
      intervalIntegrable_const fun u hu ↦ ?_
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (Complex.I * (u : ℂ) * z).re = -u * z.im := by simp
    rw [hre, ← neg_mul_eq_neg_mul]
    calc -(u * z.im) ≤ |u * z.im| := neg_le_abs _
      _ = |u| * |z.im| := abs_mul _ _
      _ ≤ 1 * |z.im| := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hu.1], hu.2⟩)
        (abs_nonneg _)
      _ = |z.im| := one_mul _
  calc (2 : ℝ)⁻¹ * ‖∫ u in (-1 : ℝ)..1, Complex.exp (Complex.I * (u : ℂ) * z)‖
      ≤ (2 : ℝ)⁻¹ * ∫ u in (-1 : ℝ)..1, Real.exp |z.im| := by gcongr
    _ = (2 : ℝ)⁻¹ * (2 * Real.exp |z.im|) := by simp; ring
    _ = Real.exp |z.im| := by ring

private lemma norm_complexSinc_le_exp_sub_one {z : ℂ} (hz : Real.exp 1 ≤ ‖z‖) :
    ‖PaperLib.Complex.sinc z‖ ≤ Real.exp (-1) * Real.exp |z.im| := by
  have hz_ne : z ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hz
    linarith [Real.exp_pos 1]
  rw [PaperLib.Complex.sinc_of_ne_zero hz_ne, norm_div]
  have hsin : ‖Complex.sin z‖ ≤ Real.cosh z.im := PaperLib.Complex.norm_sin_le_cosh_im z
  have hcosh : Real.cosh z.im ≤ Real.exp |z.im| := by
    rw [Real.cosh_eq]
    have h1 : Real.exp z.im ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (le_abs_self z.im)
    have h2 : Real.exp (-z.im) ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (neg_le_abs z.im)
    linarith
  have hdiv : ‖Complex.sin z‖ / ‖z‖ ≤ Real.exp |z.im| / Real.exp 1 :=
    div_le_div₀ (Real.exp_nonneg _) (hsin.trans hcosh) (Real.exp_pos 1) hz
  simpa [Real.exp_neg, div_eq_mul_inv, mul_comm] using hdiv

private lemma one_le_re_complexSinc_I_mul (y : ℝ) :
    1 ≤ (PaperLib.Complex.sinc (Complex.I * (y : ℂ))).re ∧
      (PaperLib.Complex.sinc (Complex.I * (y : ℂ))).im = 0 := by
  have hsum := PaperLib.Complex.hasSum_sinc (Complex.I * (y : ℂ))
  have hterm : ∀ n : ℕ,
      (-1 : ℂ) ^ n * (Complex.I * (y : ℂ)) ^ (2 * n) / (Nat.factorial (2 * n + 1) : ℂ) =
        ((y ^ (2 * n) / (Nat.factorial (2 * n + 1) : ℝ) : ℝ) : ℂ) := fun n ↦ by
    rw [mul_pow, pow_mul, Complex.I_sq, ← mul_assoc, ← mul_pow]
    simp only [mul_neg, mul_one, neg_neg, one_pow, one_mul]
    push_cast
    rfl
  have hreal_sum : HasSum (fun n : ℕ ↦ y ^ (2 * n) / (Nat.factorial (2 * n + 1) : ℝ))
      (PaperLib.Complex.sinc (Complex.I * (y : ℂ))).re := by
    have hre := Complex.reCLM.hasSum hsum
    refine hre.congr_fun fun n ↦ ?_
    simp only [Complex.reCLM_apply]
    rw [hterm n, Complex.ofReal_re]
  have him_sum :
      HasSum (fun _ : ℕ ↦ (0 : ℝ)) (PaperLib.Complex.sinc (Complex.I * (y : ℂ))).im := by
    have him := Complex.imCLM.hasSum hsum
    refine him.congr_fun fun n ↦ ?_
    simp only [Complex.imCLM_apply]
    rw [hterm n, Complex.ofReal_im]
  have him0 : (PaperLib.Complex.sinc (Complex.I * (y : ℂ))).im = 0 :=
    (hasSum_zero.unique him_sum).symm
  have h0_le : y ^ (2 * 0) / (Nat.factorial (2 * 0 + 1) : ℝ) ≤
      (PaperLib.Complex.sinc (Complex.I * (y : ℂ))).re := by
    rw [← hreal_sum.tsum_eq]
    exact hreal_sum.summable.le_tsum 0 fun n _ ↦ by
      rw [pow_mul]
      positivity
  norm_num at h0_le
  exact ⟨h0_le, him0⟩

private lemma hasProdUniformlyOn_sincDecayProduct {c : ℝ} (hc : 0 ≤ c) {K : Set ℂ}
    (hK : IsCompact K) :
    HasProdUniformlyOn (fun j ζ ↦ PaperLib.Complex.sinc ((sincTelescopingWeight c j : ℂ) * ζ))
      (sincDecayProduct c) K := by
  obtain ⟨R₀, hKR₀⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hKR : ∀ ζ ∈ K, ‖ζ‖ ≤ R := fun ζ hζ ↦
    (by simpa using hKR₀ ζ hζ : ‖ζ‖ ≤ R₀).trans (le_max_left _ _)
  have hu : Summable fun j : ℕ ↦ Real.exp 1 * R ^ 2 * sincTelescopingWeight c j ^ 2 :=
    (summable_sincTelescopingWeight_sq hc).mul_left (Real.exp 1 * R ^ 2)
  let f : ℕ → ℂ → ℂ := fun j ζ ↦ PaperLib.Complex.sinc ((sincTelescopingWeight c j : ℂ) * ζ) - 1
  have hcts : ∀ j : ℕ, ContinuousOn (f j) K := fun j ↦
    ((PaperLib.Complex.continuous_sinc.comp (continuous_const.mul continuous_id)).sub
      continuous_const).continuousOn
  have htend_w : Tendsto (sincTelescopingWeight c) atTop (𝓝 0) :=
    (hasSum_sincTelescopingWeight c).summable.tendsto_cofinite_zero.comp
      Nat.cofinite_eq_atTop.symm.le
  have hR1 : ∀ᶠ j in atTop, sincTelescopingWeight c j * R ≤ 1 := by
    rcases eq_or_lt_of_le hR with hR0 | hRp
    · exact Eventually.of_forall fun j ↦ by simp [← hR0]
    · have htend_mul : Tendsto (fun j : ℕ ↦ sincTelescopingWeight c j * R) atTop (𝓝 0) := by
        simpa [zero_mul] using htend_w.mul_const R
      exact htend_mul.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  have hbound : ∀ᶠ j in atTop, ∀ ζ ∈ K,
      ‖f j ζ‖ ≤ Real.exp 1 * R ^ 2 * sincTelescopingWeight c j ^ 2 := by
    filter_upwards [hR1] with j hj ζ hζ
    have hw_nn : 0 ≤ sincTelescopingWeight c j := by
      rcases eq_or_lt_of_le hc with rfl | hcp
      · simp [sincTelescopingWeight_def]
      · exact (sincTelescopingWeight_pos hcp j).le
    have hnorm_w : ‖(sincTelescopingWeight c j : ℂ) * ζ‖ ≤ sincTelescopingWeight c j * R := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nn]
      exact mul_le_mul_of_nonneg_left (hKR ζ hζ) hw_nn
    calc ‖f j ζ‖
        ≤ Real.exp 1 * ‖(sincTelescopingWeight c j : ℂ) * ζ‖ ^ 2 :=
          norm_complexSinc_sub_one_le (hnorm_w.trans hj)
      _ ≤ Real.exp 1 * (sincTelescopingWeight c j * R) ^ 2 := by gcongr
      _ = Real.exp 1 * R ^ 2 * sincTelescopingWeight c j ^ 2 := by ring
  have hprod := Summable.hasProdUniformlyOn_nat_one_add hK hu hbound hcts
  have h1 : (fun j ζ ↦ 1 + f j ζ) =
      (fun j ζ ↦ PaperLib.Complex.sinc ((sincTelescopingWeight c j : ℂ) * ζ)) := by
    ext j ζ; simp [f]
  have h2 : (fun ζ ↦ ∏' j : ℕ, (1 + f j ζ)) = sincDecayProduct c := by
    ext ζ; simp [f, sincDecayProduct_def]
  rwa [h1, h2] at hprod

private lemma hasProd_sincDecayProduct {c : ℝ} (hc : 0 ≤ c) (ζ : ℂ) :
    HasProd (fun j : ℕ ↦ PaperLib.Complex.sinc ((sincTelescopingWeight c j : ℂ) * ζ))
      (sincDecayProduct c ζ) :=
  (hasProdUniformlyOn_sincDecayProduct hc isCompact_singleton).hasProd (mem_singleton ζ)

private lemma multipliable_sincDecayProduct {c : ℝ} (hc : 0 ≤ c) (ζ : ℂ) :
    Multipliable fun j : ℕ ↦ PaperLib.Complex.sinc ((sincTelescopingWeight c j : ℂ) * ζ) :=
  ⟨sincDecayProduct c ζ, hasProd_sincDecayProduct hc ζ⟩

/-- For any `c ≥ 0`, `sincDecayProduct c` is entire on `ℂ`. -/
@[fun_prop]
theorem differentiable_sincDecayProduct {c : ℝ} (hc : 0 ≤ c) :
    Differentiable ℂ (sincDecayProduct c) := fun ζ₀ ↦ by
  have hunif : TendstoLocallyUniformlyOn
      (fun N ζ ↦ ∏ j ∈ range N, PaperLib.Complex.sinc ((sincTelescopingWeight c j : ℂ) * ζ))
      (sincDecayProduct c) atTop (Metric.ball ζ₀ 1) :=
    ((hasProdUniformlyOn_sincDecayProduct hc
      (isCompact_closedBall ζ₀ 1)).tendstoUniformlyOn_finsetRange.mono
      Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hdiff : ∀ᶠ N in atTop, DifferentiableOn ℂ
      (fun ζ ↦ ∏ j ∈ range N, PaperLib.Complex.sinc ((sincTelescopingWeight c j : ℂ) * ζ))
      (Metric.ball ζ₀ 1) :=
    Eventually.of_forall fun N ↦ (Differentiable.fun_finsetProd fun j _ ↦
      PaperLib.Complex.differentiable_sinc.comp (differentiable_id.const_mul _)).differentiableOn
  exact (hunif.differentiableOn hdiff Metric.isOpen_ball).differentiableAt
    (Metric.ball_mem_nhds ζ₀ zero_lt_one)

/-- On the imaginary axis, `1 ≤ ‖sincDecayProduct c (Complex.I * y)‖`. -/
theorem one_le_norm_sincDecayProduct_I_mul {c : ℝ} (hc : 0 ≤ c) (y : ℝ) :
    1 ≤ ‖sincDecayProduct c (Complex.I * (y : ℂ))‖ := by
  have htend :=
    ((multipliable_sincDecayProduct hc (Complex.I * (y : ℂ))).hasProd_iff_tendsto_nat).mp
      (hasProd_sincDecayProduct hc (Complex.I * (y : ℂ)))
  have hnorm_tend : Tendsto (fun N : ℕ ↦ ‖∏ j ∈ range N,
      PaperLib.Complex.sinc ((sincTelescopingWeight c j : ℂ) * (Complex.I * (y : ℂ)))‖)
      atTop (𝓝 ‖sincDecayProduct c (Complex.I * (y : ℂ))‖) :=
    htend.norm
  refine ge_of_tendsto hnorm_tend (Eventually.of_forall fun N ↦ ?_)
  rw [norm_prod]
  refine Finset.one_le_prod₀ fun j _ ↦ ?_
  have hmul : (sincTelescopingWeight c j : ℂ) * (Complex.I * (y : ℂ)) =
      Complex.I * ((sincTelescopingWeight c j * y : ℝ) : ℂ) := by push_cast; ring
  rw [hmul]
  exact (one_le_re_complexSinc_I_mul (sincTelescopingWeight c j * y)).1.trans (Complex.re_le_norm _)

/-- Global stretched-exponential + strip bound for `sincDecayProduct c` (`c > 0`):
`‖sincDecayProduct c ζ‖ ≤ Real.exp 3 * Real.exp (-a * ‖ζ‖ ^ (2 / 3 : ℝ)) * Real.exp (c * |ζ.im|)`
where `a = (c / (2 * Real.exp 1)) ^ (2 / 3 : ℝ)`. -/
theorem norm_sincDecayProduct_le {c : ℝ} (hc : 0 < c) (ζ : ℂ) :
    ‖sincDecayProduct c ζ‖ ≤
      Real.exp 3 * Real.exp (-((c / (2 * Real.exp 1)) ^ ((2 : ℝ) / 3) *
        ‖ζ‖ ^ ((2 : ℝ) / 3))) * Real.exp (c * |ζ.im|) := by
  let a : ℝ := (c / (2 * Real.exp 1)) ^ ((2 : ℝ) / 3)
  let K : ℕ := Nat.floor (a * ‖ζ‖ ^ ((2 : ℝ) / 3))
  have ha_nonneg : 0 ≤ a := by positivity
  have hsum_w_le : ∀ N : ℕ, ∑ j ∈ range N, sincTelescopingWeight c j ≤ c := fun N ↦
    ((hasSum_sincTelescopingWeight c).summable.sum_le_tsum (range N)
      fun j _ ↦ (sincTelescopingWeight_pos hc j).le).trans_eq
      (hasSum_sincTelescopingWeight c).tsum_eq
  have hprod_le : ∀ N : ℕ, K ≤ N →
      ‖∏ j ∈ range N, PaperLib.Complex.sinc ((sincTelescopingWeight c j : ℂ) * ζ)‖ ≤
        Real.exp 3 * Real.exp (-(a * ‖ζ‖ ^ ((2 : ℝ) / 3))) * Real.exp (c * |ζ.im|) := by
    intro N hKN
    rw [norm_prod]
    let Ssmall : Finset ℕ := (range N).filter fun j ↦ j + 2 ≤ K
    let Sbig : Finset ℕ := (range N).filter fun j ↦ ¬ j + 2 ≤ K
    have hsplit := Finset.prod_filter_mul_prod_filter_not (range N) (fun j ↦ j + 2 ≤ K)
      (fun j ↦ ‖PaperLib.Complex.sinc ((sincTelescopingWeight c j : ℂ) * ζ)‖)
    rw [← hsplit]
    have him_eq : ∀ j : ℕ, |((sincTelescopingWeight c j : ℂ) * ζ).im| =
        sincTelescopingWeight c j * |ζ.im| := fun j ↦ by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, abs_mul,
        abs_of_pos (sincTelescopingWeight_pos hc j)]
    have hsmall : ∀ j ∈ Ssmall,
        ‖PaperLib.Complex.sinc ((sincTelescopingWeight c j : ℂ) * ζ)‖ ≤
          Real.exp (-1) * Real.exp (sincTelescopingWeight c j * |ζ.im|) := by
      intro j hj
      have hjK : j + 2 ≤ K := (mem_filter.mp hj).2
      have hK_le : ((j + 2 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hjK
      have hK_floor : (K : ℝ) ≤ a * ‖ζ‖ ^ ((2 : ℝ) / 3) :=
        Nat.floor_le (mul_nonneg ha_nonneg (Real.rpow_nonneg (norm_nonneg _) _))
      have hpow3 : ((j + 2 : ℕ) : ℝ) ^ (3 : ℝ) ≤ (a * ‖ζ‖ ^ ((2 : ℝ) / 3)) ^ (3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (hK_le.trans hK_floor) (by norm_num)
      have ha3 : (a * ‖ζ‖ ^ ((2 : ℝ) / 3)) ^ (3 : ℝ) = (c * ‖ζ‖ / (2 * Real.exp 1)) ^ 2 := by
        rw [Real.mul_rpow ha_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        dsimp [a]
        rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (norm_nonneg _),
          show ((2 : ℝ) / 3 * 3) = 2 by norm_num, Real.rpow_two, Real.rpow_two]
        ring
      rw [ha3, Real.rpow_ofNat] at hpow3
      have hj2_pos : (0 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by positivity
      have hsqrt_le : 2 * ((j + 2 : ℕ) : ℝ) * Real.sqrt ((j + 2 : ℕ) : ℝ) ≤
          c * ‖ζ‖ / Real.exp 1 := by
        have hsq : (2 * ((j + 2 : ℕ) : ℝ) * Real.sqrt ((j + 2 : ℕ) : ℝ)) ^ 2 ≤
            (c * ‖ζ‖ / Real.exp 1) ^ 2 := by
          have h1 : (2 * ((j + 2 : ℕ) : ℝ) * Real.sqrt ((j + 2 : ℕ) : ℝ)) ^ 2 =
              4 * ((j + 2 : ℕ) : ℝ) ^ 3 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hj2_pos]; ring
          have h4 : 4 * (c * ‖ζ‖ / (2 * Real.exp 1)) ^ 2 = (c * ‖ζ‖ / Real.exp 1) ^ 2 := by ring
          rw [h1, ← h4]
          nlinarith
        exact le_of_sq_le_sq hsq (by positivity)
      have hprod_ge : Real.exp 1 ≤ ‖(sincTelescopingWeight c j : ℂ) * ζ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sincTelescopingWeight_pos hc j).le]
        have hlow := sincTelescopingWeight_lower hc.le j
        have h1 : Real.exp 1 ≤
            (c / (2 * ((j + 2 : ℕ) : ℝ) * Real.sqrt ((j + 2 : ℕ) : ℝ))) * ‖ζ‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          rw [le_div_iff₀ (Real.exp_pos 1)] at hsqrt_le
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_right hlow (norm_nonneg _))
      have hns := norm_complexSinc_le_exp_sub_one hprod_ge
      rwa [him_eq j] at hns
    have hbig : ∀ j ∈ Sbig,
        ‖PaperLib.Complex.sinc ((sincTelescopingWeight c j : ℂ) * ζ)‖ ≤
          Real.exp (sincTelescopingWeight c j * |ζ.im|) := fun j _ ↦ by
      have hns := norm_complexSinc_le_exp_abs_im ((sincTelescopingWeight c j : ℂ) * ζ)
      rwa [him_eq j] at hns
    have hprod_small :
        ∏ j ∈ Ssmall, ‖PaperLib.Complex.sinc ((sincTelescopingWeight c j : ℂ) * ζ)‖ ≤
          ∏ j ∈ Ssmall, (Real.exp (-1) * Real.exp (sincTelescopingWeight c j * |ζ.im|)) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hsmall
    have hprod_big :
        ∏ j ∈ Sbig, ‖PaperLib.Complex.sinc ((sincTelescopingWeight c j : ℂ) * ζ)‖ ≤
          ∏ j ∈ Sbig, Real.exp (sincTelescopingWeight c j * |ζ.im|) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hbig
    have hmerge :
        (∏ j ∈ Ssmall, Real.exp (sincTelescopingWeight c j * |ζ.im|)) *
          (∏ j ∈ Sbig, Real.exp (sincTelescopingWeight c j * |ζ.im|)) =
          ∏ j ∈ range N, Real.exp (sincTelescopingWeight c j * |ζ.im|) :=
      Finset.prod_filter_mul_prod_filter_not (range N) (fun j ↦ j + 2 ≤ K)
        (fun j ↦ Real.exp (sincTelescopingWeight c j * |ζ.im|))
    have hexp_sum :
        ∏ j ∈ range N, Real.exp (sincTelescopingWeight c j * |ζ.im|) ≤ Real.exp (c * |ζ.im|) := by
      rw [← Real.exp_sum]
      refine Real.exp_le_exp.mpr ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hsum_w_le N) (abs_nonneg _)
    have hcard : K ≤ Ssmall.card + 2 := by
      by_cases hK2 : K < 2
      · omega
      · have hsub : range (K - 2) ⊆ Ssmall := fun j hj ↦ by
          rw [Finset.mem_range] at hj
          exact mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
        have hcl := Finset.card_le_card hsub
        rw [card_range] at hcl
        omega
    have hpow_neg1 : Real.exp (-1) ^ Ssmall.card ≤
        Real.exp 3 * Real.exp (-(a * ‖ζ‖ ^ ((2 : ℝ) / 3))) := by
      rw [← Real.exp_natCast_mul, mul_neg, mul_one, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hfloor_lt : a * ‖ζ‖ ^ ((2 : ℝ) / 3) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
      have hcard_r : (K : ℝ) ≤ (Ssmall.card : ℝ) + 2 := by exact_mod_cast hcard
      linarith
    calc (∏ j ∈ Ssmall, ‖PaperLib.Complex.sinc ((sincTelescopingWeight c j : ℂ) * ζ)‖) *
          (∏ j ∈ Sbig, ‖PaperLib.Complex.sinc ((sincTelescopingWeight c j : ℂ) * ζ)‖)
        ≤ (∏ j ∈ Ssmall, (Real.exp (-1) * Real.exp (sincTelescopingWeight c j * |ζ.im|))) *
            (∏ j ∈ Sbig, Real.exp (sincTelescopingWeight c j * |ζ.im|)) :=
          mul_le_mul hprod_small hprod_big (by positivity) (by positivity)
      _ = Real.exp (-1) ^ Ssmall.card *
            ((∏ j ∈ Ssmall, Real.exp (sincTelescopingWeight c j * |ζ.im|)) *
              (∏ j ∈ Sbig, Real.exp (sincTelescopingWeight c j * |ζ.im|))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, card_eq_sum_ones]; ring
      _ = Real.exp (-1) ^ Ssmall.card *
            ∏ j ∈ range N, Real.exp (sincTelescopingWeight c j * |ζ.im|) := by rw [hmerge]
      _ ≤ (Real.exp 3 * Real.exp (-(a * ‖ζ‖ ^ ((2 : ℝ) / 3)))) * Real.exp (c * |ζ.im|) :=
          mul_le_mul hpow_neg1 hexp_sum (by positivity) (by positivity)
  have htend := ((multipliable_sincDecayProduct hc.le ζ).hasProd_iff_tendsto_nat).mp
    (hasProd_sincDecayProduct hc.le ζ)
  exact le_of_tendsto htend.norm (eventually_atTop.mpr ⟨K, hprod_le⟩)

end SincProductMultiplier

/-! ### 3. Biorthogonal system and exponential bound via Paley--Wiener -/

section BiorthogonalConstruction

private lemma sqrt_two_pi_mul_le_of_gt {b r : ℝ} (hb : 0 < b)
    (hr : max 1 ((Real.sqrt (2 * π) / b) ^ 6) < r) :
    Real.sqrt (2 * π * r) ≤ b * r ^ ((2 : ℝ) / 3) := by
  have h1 : 1 < r := (le_max_left _ _).trans_lt hr
  have hratio : (Real.sqrt (2 * π) / b) ^ 6 < r := (le_max_right _ _).trans_lt hr
  have hr_nn : 0 ≤ r := zero_le_one.trans h1.le
  have hrpow : Real.sqrt (2 * π) / b ≤ r ^ ((1 : ℝ) / 6) := by
    rw [← Real.rpow_le_rpow_iff (by positivity) (Real.rpow_nonneg hr_nn _)
      (by norm_num : (0 : ℝ) < 6)]
    rw [← Real.rpow_mul hr_nn, show ((1 : ℝ) / 6 * 6) = 1 by norm_num, Real.rpow_one,
      Real.rpow_ofNat]
    exact hratio.le
  have hmul := mul_le_mul_of_nonneg_right hrpow
    (mul_nonneg hb.le (Real.rpow_nonneg hr_nn ((1 : ℝ) / 2)))
  rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow r]
  have hsum_exp : r ^ ((1 : ℝ) / 6) * r ^ ((1 : ℝ) / 2) = r ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add (zero_lt_one.trans h1)]
    congr 1; norm_num
  have hlhs : Real.sqrt (2 * π) * r ^ ((1 : ℝ) / 2) =
      (Real.sqrt (2 * π) / b) * (b * r ^ ((1 : ℝ) / 2)) := by
    field_simp [hb.ne']
  have hrhs : r ^ ((1 : ℝ) / 6) * (b * r ^ ((1 : ℝ) / 2)) =
      b * (r ^ ((1 : ℝ) / 6) * r ^ ((1 : ℝ) / 2)) := by ring
  rw [← hlhs, hrhs, hsum_exp] at hmul
  exact hmul

private lemma integrable_stretchedExp_real {a : ℝ} (ha : 0 < a) :
    Integrable (fun ξ : ℝ ↦
      Real.exp (2 * Real.sqrt (2 * π * |ξ|) - 2 * a * |ξ| ^ ((2 : ℝ) / 3))) volume := by
  let R₀ : ℝ := max 1 ((Real.sqrt (2 * π) / (a / 2)) ^ 6)
  have hcont : Continuous fun ξ : ℝ ↦
      Real.exp (2 * Real.sqrt (2 * π * |ξ|) - 2 * a * |ξ| ^ ((2 : ℝ) / 3)) := by
    refine Real.continuous_exp.comp ?_
    have h1 : Continuous fun ξ : ℝ ↦ 2 * Real.sqrt (2 * π * |ξ|) := by fun_prop
    have h2 : Continuous fun ξ : ℝ ↦ 2 * a * |ξ| ^ ((2 : ℝ) / 3) :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)).const_mul (2 * a)
    exact h1.sub h2
  let M₀ : ℝ := max (2 * (6 / a ^ 3))
    (Real.exp (2 * Real.sqrt (2 * π * R₀)) * (1 + R₀ ^ 2))
  have hdom : Integrable (fun ξ : ℝ ↦ M₀ * (1 + ξ ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.const_mul M₀
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  by_cases hle : |ξ| ≤ R₀
  · have hexp_le : Real.exp (2 * Real.sqrt (2 * π * |ξ|) - 2 * a * |ξ| ^ ((2 : ℝ) / 3)) ≤
        Real.exp (2 * Real.sqrt (2 * π * R₀)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : 2 * Real.sqrt (2 * π * |ξ|) ≤ 2 * Real.sqrt (2 * π * R₀) := by gcongr
      have h2 : 0 ≤ 2 * a * |ξ| ^ ((2 : ℝ) / 3) := by positivity
      linarith
    have hden : 1 + ξ ^ 2 ≤ 1 + R₀ ^ 2 := by
      have : ξ ^ 2 ≤ R₀ ^ 2 := by
        rw [← sq_abs ξ]
        exact sq_le_sq' (by linarith [abs_nonneg ξ]) hle
      linarith
    have hden_pos : (0 : ℝ) < 1 + ξ ^ 2 := by positivity
    calc Real.exp (2 * Real.sqrt (2 * π * |ξ|) - 2 * a * |ξ| ^ ((2 : ℝ) / 3))
        ≤ Real.exp (2 * Real.sqrt (2 * π * R₀)) := hexp_le
      _ = (Real.exp (2 * Real.sqrt (2 * π * R₀)) * (1 + ξ ^ 2)) * (1 + ξ ^ 2)⁻¹ := by
        field_simp [hden_pos.ne']
      _ ≤ (Real.exp (2 * Real.sqrt (2 * π * R₀)) * (1 + R₀ ^ 2)) * (1 + ξ ^ 2)⁻¹ := by gcongr
      _ ≤ M₀ * (1 + ξ ^ 2)⁻¹ := by gcongr; exact le_max_right _ _
  · rw [not_le] at hle
    have h1_lt : 1 < |ξ| := (le_max_left _ _).trans_lt hle
    have hsqrt_le : 2 * Real.sqrt (2 * π * |ξ|) ≤ a * |ξ| ^ ((2 : ℝ) / 3) := by
      have h := sqrt_two_pi_mul_le_of_gt (half_pos ha) hle
      linarith
    have hexp_tail : 2 * Real.sqrt (2 * π * |ξ|) - 2 * a * |ξ| ^ ((2 : ℝ) / 3) ≤
        -(a * |ξ| ^ ((2 : ℝ) / 3)) := by linarith
    have hpow_fac := Real.pow_div_factorial_le_exp (a * |ξ| ^ ((2 : ℝ) / 3)) (by positivity) 3
    have hcube : (a * |ξ| ^ ((2 : ℝ) / 3)) ^ 3 / (Nat.factorial 3 : ℝ) = a ^ 3 * ξ ^ 2 / 6 := by
      rw [mul_pow, ← Real.rpow_natCast (|ξ| ^ ((2 : ℝ) / 3)) 3,
        ← Real.rpow_mul (abs_nonneg _), show ((2 : ℝ) / 3 * ((3 : ℕ) : ℝ)) = 2 by norm_num,
        Real.rpow_two, sq_abs]
      norm_num [Nat.factorial]
    rw [hcube] at hpow_fac
    have hξ_ne : ξ ≠ 0 := by rintro rfl; simp at h1_lt; linarith
    have hξ2_pos : 0 < ξ ^ 2 := by positivity
    have h2sq : 1 + ξ ^ 2 ≤ 2 * ξ ^ 2 := by nlinarith [sq_abs ξ]
    have hinv_exp : Real.exp (-(a * |ξ| ^ ((2 : ℝ) / 3))) ≤ (6 / a ^ 3) / (ξ ^ 2) := by
      rw [Real.exp_neg, le_div_iff₀ hξ2_pos]
      have hpow_inv : (Real.exp (a * |ξ| ^ ((2 : ℝ) / 3)))⁻¹ ≤ (a ^ 3 * ξ ^ 2 / 6)⁻¹ :=
        inv_anti₀ (by positivity) hpow_fac
      calc (Real.exp (a * |ξ| ^ ((2 : ℝ) / 3)))⁻¹ * ξ ^ 2
          ≤ (a ^ 3 * ξ ^ 2 / 6)⁻¹ * ξ ^ 2 := mul_le_mul_of_nonneg_right hpow_inv hξ2_pos.le
        _ = 6 / a ^ 3 := by field_simp [ha.ne', hξ_ne]
    have h2inv : (ξ ^ 2)⁻¹ ≤ 2 * (1 + ξ ^ 2)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hξ2_pos, mul_assoc, mul_comm (1 + ξ ^ 2)⁻¹, ← mul_assoc]
      rw [le_mul_inv_iff₀ (by positivity : 0 < 1 + ξ ^ 2)]
      linarith
    calc Real.exp (2 * Real.sqrt (2 * π * |ξ|) - 2 * a * |ξ| ^ ((2 : ℝ) / 3))
        ≤ Real.exp (-(a * |ξ| ^ ((2 : ℝ) / 3))) := Real.exp_le_exp.mpr hexp_tail
      _ ≤ (6 / a ^ 3) / ξ ^ 2 := hinv_exp
      _ = (6 / a ^ 3) * (ξ ^ 2)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (6 / a ^ 3) * (2 * (1 + ξ ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h2inv (by positivity)
      _ = 2 * (6 / a ^ 3) * (1 + ξ ^ 2)⁻¹ := by ring
      _ ≤ M₀ * (1 + ξ ^ 2)⁻¹ := by gcongr; exact le_max_left _ _

private lemma norm_pow_mul_exp_stretched_bdd {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℝ, 0 ≤ r →
      r ^ k * Real.exp (Real.sqrt (2 * π * r) - a * r ^ ((2 : ℝ) / 3)) ≤ D := by
  let n : ℕ := 2 * k
  let R₀ : ℝ := max 1 ((Real.sqrt (2 * π) / (a / 2)) ^ 6)
  let B₀ : ℝ := R₀ ^ k * Real.exp (Real.sqrt (2 * π * R₀))
  let C₁ : ℝ := (n.factorial : ℝ) / (a / 2) ^ n + 1
  refine ⟨max B₀ C₁, le_max_of_le_right (by positivity), fun r hr ↦ ?_⟩
  by_cases hle : r ≤ R₀
  · have hexp_le : Real.exp (Real.sqrt (2 * π * r) - a * r ^ ((2 : ℝ) / 3)) ≤
        Real.exp (Real.sqrt (2 * π * R₀)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : Real.sqrt (2 * π * r) ≤ Real.sqrt (2 * π * R₀) := by gcongr
      have h2 : 0 ≤ a * r ^ ((2 : ℝ) / 3) := by positivity
      linarith
    calc r ^ k * Real.exp (Real.sqrt (2 * π * r) - a * r ^ ((2 : ℝ) / 3))
        ≤ R₀ ^ k * Real.exp (Real.sqrt (2 * π * R₀)) := by gcongr
      _ ≤ max B₀ C₁ := le_max_left _ _
  · rw [not_le] at hle
    have h1_lt : 1 < r := (le_max_left _ _).trans_lt hle
    have hsqrt_le : Real.sqrt (2 * π * r) ≤ (a / 2) * r ^ ((2 : ℝ) / 3) :=
      sqrt_two_pi_mul_le_of_gt (half_pos ha) hle
    have hexp_neg : Real.sqrt (2 * π * r) - a * r ^ ((2 : ℝ) / 3) ≤
        -((a / 2) * r ^ ((2 : ℝ) / 3)) := by linarith
    have hrk : r ^ k ≤ (r ^ ((2 : ℝ) / 3)) ^ n := by
      rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hr, ← Real.rpow_natCast r k]
      refine Real.rpow_le_rpow_of_exponent_le h1_lt.le ?_
      push_cast [n]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hfac := Real.pow_div_factorial_le_exp ((a / 2) * r ^ ((2 : ℝ) / 3)) (by positivity) n
    have hprod_le : (r ^ ((2 : ℝ) / 3)) ^ n * Real.exp (-((a / 2) * r ^ ((2 : ℝ) / 3))) ≤
        (n.factorial : ℝ) / (a / 2) ^ n := by
      rw [Real.exp_neg, le_div_iff₀ (by positivity)]
      rw [mul_pow] at hfac
      rw [div_le_iff₀ (by positivity)] at hfac
      calc (r ^ ((2 : ℝ) / 3)) ^ n * (Real.exp ((a / 2) * r ^ ((2 : ℝ) / 3)))⁻¹ * (a / 2) ^ n
          = ((a / 2) ^ n * (r ^ ((2 : ℝ) / 3)) ^ n) *
              (Real.exp ((a / 2) * r ^ ((2 : ℝ) / 3)))⁻¹ := by ring
        _ ≤ (Real.exp ((a / 2) * r ^ ((2 : ℝ) / 3)) * (n.factorial : ℝ)) *
              (Real.exp ((a / 2) * r ^ ((2 : ℝ) / 3)))⁻¹ :=
            mul_le_mul_of_nonneg_right hfac (by positivity)
        _ = (n.factorial : ℝ) := by
          have hexp_ne : Real.exp ((a / 2) * r ^ ((2 : ℝ) / 3)) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hexp_ne]
    calc r ^ k * Real.exp (Real.sqrt (2 * π * r) - a * r ^ ((2 : ℝ) / 3))
        ≤ (r ^ ((2 : ℝ) / 3)) ^ n * Real.exp (-((a / 2) * r ^ ((2 : ℝ) / 3))) :=
          mul_le_mul hrk (Real.exp_le_exp.mpr hexp_neg) (Real.exp_pos _).le (by positivity)
      _ ≤ (n.factorial : ℝ) / (a / 2) ^ n := hprod_le
      _ ≤ C₁ := by linarith
      _ ≤ max B₀ C₁ := le_max_right _ _

private lemma toLp_norm_sq_eq_integral {μ : Measure ℝ} {f : ℝ → ℂ} (hmem : MemLp f 2 μ) :
    ‖hmem.toLp f‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 ∂μ := by
  have hre : ‖hmem.toLp f‖ ^ 2 = RCLike.re ⟪hmem.toLp f, hmem.toLp f⟫_ℂ :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  have hre_int : RCLike.re (∫ x : ℝ, ⟪(hmem.toLp f) x, (hmem.toLp f) x⟫_ℂ ∂μ) =
      ∫ x : ℝ, ‖(hmem.toLp f) x‖ ^ 2 ∂μ := by
    rw [← integral_re (L2.integrable_inner _ _)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    exact inner_self_eq_norm_sq (𝕜 := ℂ) ((hmem.toLp f) x)
  rw [hre, L2.inner_def, hre_int]
  refine integral_congr_ae ?_
  filter_upwards [hmem.coeFn_toLp] with x hx
  rw [hx]

/-- **Fattorini--Russell biorthogonal theorem for heat exponentials**: for any `t₂ > 0` and
`ε > 0`, there exist continuous functions `w : ℕ → ℝ → ℂ` supported in `[0, t₂]` and `K > 0`
such that `∫ t in Icc 0 t₂, star (w n t) * heatExponential m t = if m = n then 1 else 0` and
`Real.sqrt (∫ t in Icc 0 t₂, ‖w n t‖ ^ 2) < K * Real.exp (ε * (((n + 1 : ℕ) : ℝ) * π) ^ 2)`
for all `m, n : ℕ`. -/
theorem exists_biorthogonal_heatExponential {t₂ ε : ℝ} (ht₂ : 0 < t₂) (hε : 0 < ε) :
    ∃ (w : ℕ → ℝ → ℂ) (K : ℝ), 0 < K ∧
      (∀ n : ℕ, Continuous (w n)) ∧
      (∀ n : ℕ, ∀ t : ℝ, t ∉ Icc 0 t₂ → w n t = 0) ∧
      (∀ m n : ℕ, (∫ t in Icc 0 t₂, star (w n t) * heatExponential m t) =
        if m = n then 1 else 0) ∧
      (∀ n : ℕ, Real.sqrt (∫ t in Icc 0 t₂, ‖w n t‖ ^ 2) <
        K * Real.exp (ε * (((n + 1 : ℕ) : ℝ) * π) ^ 2)) := by
  let R : ℝ := t₂ / 2
  let c : ℝ := π * t₂
  let a : ℝ := (c / (2 * Real.exp 1)) ^ ((2 : ℝ) / 3)
  have hR : 0 < R := half_pos ht₂
  have hc : 0 < c := mul_pos Real.pi_pos ht₂
  have ha : 0 < a := by positivity
  let F₀ : ℕ → ℂ → ℂ := fun n ζ ↦ heatSlope n ζ * sincDecayProduct c ζ
  let κ : ℕ → ℂ := fun n ↦ (heatSlope n (heatNode n) * sincDecayProduct c (heatNode n))⁻¹
  let F : ℕ → ℂ → ℂ := fun n ζ ↦ κ n * F₀ n ζ
  have hκ_norm : ∀ n : ℕ, ‖κ n‖ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * π := fun n ↦ by
    have hM : 1 ≤ ‖sincDecayProduct c (heatNode n)‖ := by
      have heq : heatNode n = Complex.I * (((((n + 1 : ℕ) : ℝ) * π) ^ 2 / (2 * π) : ℝ) : ℂ) := by
        rw [heatNode_def]
      rw [heq]
      exact one_le_norm_sincDecayProduct_I_mul hc.le _
    have hQ : ‖heatSlope n (heatNode n)‖ = 1 / (((n + 1 : ℕ) : ℝ) ^ 2 * π) :=
      norm_heatSlope_self n
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 * π := by positivity [Real.pi_pos]
    dsimp [κ]
    rw [norm_inv, norm_mul, hQ]
    have hprod_ge : 1 / (((n + 1 : ℕ) : ℝ) ^ 2 * π) ≤
        (1 / (((n + 1 : ℕ) : ℝ) ^ 2 * π)) * ‖sincDecayProduct c (heatNode n)‖ :=
      le_mul_of_one_le_right (by positivity) hM
    exact (inv_anti₀ (by positivity) hprod_ge).trans_eq (by simp [one_div])
  have hF_pw : ∀ n : ℕ, PaleyWiener.IsRapidPaleyWiener R (F n) := fun n k ↦ by
    rw [PaleyWiener.isPaleyWienerEntire_iff]
    refine ⟨?_, ?_⟩
    · exact (differentiable_id.pow k).mul
        (((differentiable_heatSlope n).mul (differentiable_sincDecayProduct hc.le)).const_mul (κ n))
    · obtain ⟨Cn, _, hCn⟩ := exists_norm_heatSlope_le n
      obtain ⟨Dk, hDk, hDk_bdd⟩ := norm_pow_mul_exp_stretched_bdd ha k
      refine ⟨‖κ n‖ * Cn * Real.exp 3 * Dk, by positivity, fun ζ ↦ ?_⟩
      have hQ := hCn ζ
      have hM := norm_sincDecayProduct_le hc ζ
      have hD := hDk_bdd ‖ζ‖ (norm_nonneg ζ)
      have h2piR : 2 * π * R = c := by dsimp [R, c]; ring
      calc ‖ζ ^ k * F n ζ‖
          = ‖κ n‖ * (‖ζ‖ ^ k * ‖heatSlope n ζ‖ * ‖sincDecayProduct c ζ‖) := by
            simp only [F, F₀, norm_mul, norm_pow]; ring
        _ ≤ ‖κ n‖ * (‖ζ‖ ^ k * (Cn * Real.exp (Real.sqrt (2 * π * ‖ζ‖))) *
              (Real.exp 3 * Real.exp (-(a * ‖ζ‖ ^ ((2 : ℝ) / 3))) * Real.exp (c * |ζ.im|))) := by
            gcongr
        _ = ‖κ n‖ * Cn * Real.exp 3 *
              (‖ζ‖ ^ k * Real.exp (Real.sqrt (2 * π * ‖ζ‖) - a * ‖ζ‖ ^ ((2 : ℝ) / 3))) *
              Real.exp (c * |ζ.im|) := by
            rw [Real.exp_sub, div_eq_mul_inv, Real.exp_neg]; ring
        _ ≤ ‖κ n‖ * Cn * Real.exp 3 * Dk * Real.exp (2 * π * R * |ζ.im|) := by
            rw [h2piR]; gcongr
  let hSch : ℕ → 𝓢(ℝ, ℂ) := fun n ↦ PaleyWiener.schwartzOfRapidPaleyWiener hR.le (hF_pw n)
  let g : ℕ → ℝ → ℂ := fun n ↦ ⇑(𝓕⁻ (hSch n) : 𝓢(ℝ, ℂ))
  let w : ℕ → ℝ → ℂ := fun n t ↦
    star (Complex.exp (-((((n + 1 : ℕ) : ℝ) * π) ^ 2 : ℂ) * (R : ℂ)) * g n (t - R))
  have hint_str := integrable_stretchedExp_real ha
  let I₀ : ℝ := ∫ ξ : ℝ,
    Real.exp (2 * Real.sqrt (2 * π * |ξ|) - 2 * a * |ξ| ^ ((2 : ℝ) / 3))
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  let C₀ : ℝ := Real.exp 3 * Real.sqrt I₀
  let K : ℝ := C₀ * π / (ε * π ^ 2) + 1
  have hK_pos : 0 < K := by positivity [Real.pi_pos]
  refine ⟨w, K, hK_pos, ?_, ?_, ?_, ?_⟩
  · intro n
    have hg_cont : Continuous (g n) := (𝓕⁻ (hSch n)).continuous
    exact continuous_star.comp
      (continuous_const.mul (hg_cont.comp (continuous_id.sub continuous_const)))
  · intro n t ht
    have hg_supp : PaleyWiener.IsSupportedInIcc R (g n) :=
      PaleyWiener.isSupportedInIcc_fourierInv_schwartz hR.le (hF_pw n)
    have hgt : g n (t - R) = 0 := by
      refine hg_supp (t - R) ?_
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with hlt | hgt
      · have hneg : t - R < 0 := by linarith
        rw [abs_of_neg hneg]; linarith
      · have hpos : 0 < t - R := by dsimp [R]; linarith
        rw [abs_of_pos hpos]; dsimp [R]; linarith
    simp [w, hgt]
  · intro m n
    have hstar : (fun t : ℝ ↦ star (w n t) * heatExponential m t) = fun t : ℝ ↦
        Complex.exp (-((((n + 1 : ℕ) : ℝ) * π) ^ 2 : ℂ) * (R : ℂ)) *
          g n (t - R) * Complex.exp ((((m + 1 : ℕ) : ℝ) * π) ^ 2 * (t : ℂ)) := by
      ext t; simp [w, heatExponential_apply]
    rw [hstar, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht₂.le]
    have hshift : ∫ t in (0 : ℝ)..t₂,
        Complex.exp (-((((n + 1 : ℕ) : ℝ) * π) ^ 2 : ℂ) * (R : ℂ)) *
          g n (t - R) * Complex.exp ((((m + 1 : ℕ) : ℝ) * π) ^ 2 * (t : ℂ)) =
        Complex.exp (((((m + 1 : ℕ) : ℝ) * π) ^ 2 - ((((n + 1 : ℕ) : ℝ) * π) ^ 2)) * (R : ℂ)) *
          PaleyWiener.fourierLaplaceInterval R (g n) (heatNode m) := by
      have hsub := intervalIntegral.integral_comp_sub_right (a := 0) (b := t₂) (d := R)
        (fun x : ℝ ↦
          Complex.exp (-((((n + 1 : ℕ) : ℝ) * π) ^ 2 : ℂ) * (R : ℂ)) *
            g n x * Complex.exp ((((m + 1 : ℕ) : ℝ) * π) ^ 2 * ((x + R : ℝ) : ℂ)))
      have heq_in : ∫ t in (0 : ℝ)..t₂,
          Complex.exp (-((((n + 1 : ℕ) : ℝ) * π) ^ 2 : ℂ) * (R : ℂ)) *
            g n (t - R) * Complex.exp ((((m + 1 : ℕ) : ℝ) * π) ^ 2 * (t : ℂ)) =
          ∫ t in (0 : ℝ)..t₂,
            Complex.exp (-((((n + 1 : ℕ) : ℝ) * π) ^ 2 : ℂ) * (R : ℂ)) *
              g n (t - R) * Complex.exp ((((m + 1 : ℕ) : ℝ) * π) ^ 2 * (((t - R) + R : ℝ) : ℂ)) :=
        intervalIntegral.integral_congr fun t _ ↦ by congr 2; push_cast; ring
      rw [heq_in, hsub, zero_sub, show t₂ - R = R by dsimp [R]; ring]
      rw [PaleyWiener.fourierLaplaceInterval_eq_intervalIntegral hR.le,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [PaleyWiener.fourierLaplacePhase_apply]
      have hnode_x : -2 * (π : ℂ) * Complex.I * heatNode m * (x : ℂ) =
          ((((m + 1 : ℕ) : ℂ) * (π : ℂ)) ^ 2) * (x : ℂ) := by
        rw [neg_two_pi_I_mul_heatNode m]
      rw [hnode_x]
      have hexp1 : Complex.exp ((((m + 1 : ℕ) : ℝ) * π) ^ 2 * ((x + R : ℝ) : ℂ)) =
          Complex.exp ((((m + 1 : ℕ) : ℝ) * π) ^ 2 * (R : ℂ)) *
            Complex.exp (((((m + 1 : ℕ) : ℂ) * (π : ℂ)) ^ 2) * (x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hexp2 : Complex.exp (((((m + 1 : ℕ) : ℝ) * π) ^ 2 - ((((n + 1 : ℕ) : ℝ) * π) ^ 2)) *
          (R : ℂ)) =
          Complex.exp (-((((n + 1 : ℕ) : ℝ) * π) ^ 2 : ℂ) * (R : ℂ)) *
            Complex.exp ((((m + 1 : ℕ) : ℝ) * π) ^ 2 * (R : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp1, hexp2]
      ring
    rw [hshift, PaleyWiener.fourierLaplaceInterval_fourierInv_schwartz hR.le (hF_pw n)]
    by_cases hmn : m = n
    · subst hmn
      have hFnn : F m (heatNode m) = 1 := by
        dsimp [F, F₀, κ]
        have hM0 : sincDecayProduct c (heatNode m) ≠ 0 := by
          intro hz
          have h1 := one_le_norm_sincDecayProduct_I_mul hc.le
            ((((m + 1 : ℕ) : ℝ) * π) ^ 2 / (2 * π))
          have heq : heatNode m =
              Complex.I * (((((m + 1 : ℕ) : ℝ) * π) ^ 2 / (2 * π) : ℝ) : ℂ) := by
            rw [heatNode_def]
          rw [← heq, hz, norm_zero] at h1
          linarith
        have hQ0 : heatSlope m (heatNode m) ≠ 0 := by
          intro hz
          have h1 := norm_heatSlope_self m
          rw [hz, norm_zero] at h1
          have hpos : (0 : ℝ) < 1 / (((m + 1 : ℕ) : ℝ) ^ 2 * π) := by positivity [Real.pi_pos]
          linarith
        exact inv_mul_cancel₀ (mul_ne_zero hQ0 hM0)
      simp [hFnn]
    · have hFmn : F n (heatNode m) = 0 := by
        simp [F, F₀, heatSlope_node_ne hmn]
      simp [hFmn, hmn]
  · intro n
    have hg_memLp : MemLp (g n) 2 volume := (𝓕⁻ (hSch n)).memLp 2 two_ne_zero
    have hnorm_sq : ∫ t in Icc 0 t₂, ‖w n t‖ ^ 2 ≤
        Real.exp (-2 * (((n + 1 : ℕ) : ℝ) * π) ^ 2 * R) * ∫ x : ℝ, ‖g n x‖ ^ 2 := by
      have heq_w : ∫ t in Icc 0 t₂, ‖w n t‖ ^ 2 =
          Real.exp (-2 * (((n + 1 : ℕ) : ℝ) * π) ^ 2 * R) *
            ∫ t in Icc 0 t₂, ‖g n (t - R)‖ ^ 2 := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
        rw [norm_star, norm_mul, Complex.norm_exp]
        have hre : (-((((n + 1 : ℕ) : ℝ) * π) ^ 2 : ℂ) * (R : ℂ)).re =
            -((((n + 1 : ℕ) : ℝ) * π) ^ 2 * R) := by
          rw [show (-((((n + 1 : ℕ) : ℝ) * π) ^ 2 : ℂ) * (R : ℂ)) =
              ((-((((n + 1 : ℕ) : ℝ) * π) ^ 2 * R) : ℝ) : ℂ) from by push_cast; ring,
            Complex.ofReal_re]
        rw [hre, mul_pow, ← Real.exp_natCast_mul 2]
        congr 2; ring
      rw [heq_w]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hshift_g : ∫ t in Icc 0 t₂, ‖g n (t - R)‖ ^ 2 = ∫ x in Icc (-R) R, ‖g n x‖ ^ 2 := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht₂.le]
        have hs := intervalIntegral.integral_comp_sub_right (a := 0) (b := t₂) (d := R)
          (fun x : ℝ ↦ ‖g n x‖ ^ 2)
        rw [hs, zero_sub, show t₂ - R = R by dsimp [R]; ring,
          intervalIntegral.integral_of_le (by linarith : -R ≤ R), ← integral_Icc_eq_integral_Ioc]
      rw [hshift_g]
      exact setIntegral_le_integral
        ((memLp_two_iff_integrable_sq_norm hg_memLp.aestronglyMeasurable).mp hg_memLp)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hplanch : ∫ x : ℝ, ‖g n x‖ ^ 2 = ∫ ξ : ℝ, ‖F n (ξ : ℂ)‖ ^ 2 := by
      have h1 := SchwartzMap.integral_norm_sq_fourier (𝓕⁻ (hSch n))
      have h2 : 𝓕 (𝓕⁻ (hSch n)) = hSch n := FourierInvPair.fourier_fourierInv_eq (hSch n)
      rw [h2] at h1
      simp [g, hSch, PaleyWiener.schwartzOfRapidPaleyWiener_apply]
    have hpt_F : ∀ ξ : ℝ, ‖F n (ξ : ℂ)‖ ^ 2 ≤
        ((((n + 1 : ℕ) : ℝ) ^ 2 * π) ^ 2 * Real.exp 6) *
          Real.exp (2 * Real.sqrt (2 * π * |ξ|) - 2 * a * |ξ| ^ ((2 : ℝ) / 3)) := fun ξ ↦ by
      have hQ : ‖heatSlope n (ξ : ℂ)‖ ≤ Real.exp (Real.sqrt (2 * π * |ξ|)) :=
        norm_heatSlope_real_le n ξ
      have hM : ‖sincDecayProduct c (ξ : ℂ)‖ ≤
          Real.exp 3 * Real.exp (-(a * |ξ| ^ ((2 : ℝ) / 3))) := by
        simpa [Complex.ofReal_im, abs_zero, mul_zero, Real.exp_zero, mul_one,
          Complex.norm_real, Real.norm_eq_abs] using norm_sincDecayProduct_le hc (ξ : ℂ)
      have hnorm_F : ‖F n (ξ : ℂ)‖ ≤ (((n + 1 : ℕ) : ℝ) ^ 2 * π) * Real.exp 3 *
          Real.exp (Real.sqrt (2 * π * |ξ|) - a * |ξ| ^ ((2 : ℝ) / 3)) := by
        have h1 : ‖F n (ξ : ℂ)‖ =
            ‖κ n‖ * ‖heatSlope n (ξ : ℂ)‖ * ‖sincDecayProduct c (ξ : ℂ)‖ := by
          simp only [F, F₀, norm_mul]; ring
        rw [h1]
        calc ‖κ n‖ * ‖heatSlope n (ξ : ℂ)‖ * ‖sincDecayProduct c (ξ : ℂ)‖
            ≤ (((n + 1 : ℕ) : ℝ) ^ 2 * π) * Real.exp (Real.sqrt (2 * π * |ξ|)) *
                (Real.exp 3 * Real.exp (-(a * |ξ| ^ ((2 : ℝ) / 3)))) := by
              gcongr; exact hκ_norm n
          _ = (((n + 1 : ℕ) : ℝ) ^ 2 * π) * Real.exp 3 *
                Real.exp (Real.sqrt (2 * π * |ξ|) - a * |ξ| ^ ((2 : ℝ) / 3)) := by
              rw [Real.exp_sub, div_eq_mul_inv, Real.exp_neg]; ring
      calc ‖F n (ξ : ℂ)‖ ^ 2
          ≤ ((((n + 1 : ℕ) : ℝ) ^ 2 * π) * Real.exp 3 *
              Real.exp (Real.sqrt (2 * π * |ξ|) - a * |ξ| ^ ((2 : ℝ) / 3))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_F 2
        _ = (((n + 1 : ℕ) : ℝ) ^ 2 * π) ^ 2 * Real.exp 6 *
              Real.exp (2 * Real.sqrt (2 * π * |ξ|) - 2 * a * |ξ| ^ ((2 : ℝ) / 3)) := by
            rw [mul_pow, mul_pow, ← Real.exp_natCast_mul 2 3, ← Real.exp_natCast_mul 2,
              show ((2 : ℕ) : ℝ) * 3 = 6 by norm_num,
              show ((2 : ℕ) : ℝ) * (Real.sqrt (2 * π * |ξ|) - a * |ξ| ^ ((2 : ℝ) / 3)) =
                2 * Real.sqrt (2 * π * |ξ|) - 2 * a * |ξ| ^ ((2 : ℝ) / 3) by push_cast; ring]
    have hF_int : ∫ ξ : ℝ, ‖F n (ξ : ℂ)‖ ^ 2 ≤
        ((((n + 1 : ℕ) : ℝ) ^ 2 * π) ^ 2 * Real.exp 6) * I₀ := by
      have hmul_int : Integrable (fun ξ : ℝ ↦
          ((((n + 1 : ℕ) : ℝ) ^ 2 * π) ^ 2 * Real.exp 6) *
            Real.exp (2 * Real.sqrt (2 * π * |ξ|) - 2 * a * |ξ| ^ ((2 : ℝ) / 3))) volume :=
        hint_str.const_mul _
      have hint_F : Integrable (fun ξ : ℝ ↦ ‖F n (ξ : ℂ)‖ ^ 2) volume := by
        have hcont_F : Continuous fun ξ : ℝ ↦ ‖F n (ξ : ℂ)‖ ^ 2 :=
          ((hF_pw n).differentiable.continuous.comp Complex.continuous_ofReal).norm.pow 2
        refine hmul_int.mono' hcont_F.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hpt_F ξ
      rw [← integral_const_mul]
      exact integral_mono hint_F hmul_int hpt_F
    have hsq_le : ∫ t in Icc 0 t₂, ‖w n t‖ ^ 2 ≤
        ((((n + 1 : ℕ) : ℝ) ^ 2 * π) * C₀) ^ 2 := by
      have hexp1 : Real.exp (-2 * (((n + 1 : ℕ) : ℝ) * π) ^ 2 * R) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul, neg_nonpos]; positivity [hR.le])
      calc ∫ t in Icc 0 t₂, ‖w n t‖ ^ 2
          ≤ 1 * ∫ ξ : ℝ, ‖F n (ξ : ℂ)‖ ^ 2 := by
            rw [← hplanch]
            exact hnorm_sq.trans
              (mul_le_mul_of_nonneg_right hexp1 (integral_nonneg fun _ ↦ sq_nonneg _))
        _ ≤ ((((n + 1 : ℕ) : ℝ) ^ 2 * π) ^ 2 * Real.exp 6) * I₀ := by simpa using hF_int
        _ = ((((n + 1 : ℕ) : ℝ) ^ 2 * π) * C₀) ^ 2 := by
          dsimp [C₀]
          rw [mul_pow (((n + 1 : ℕ) : ℝ) ^ 2 * π), mul_pow (Real.exp 3),
            ← Real.exp_natCast_mul 2 3, Real.sq_sqrt hI₀, show ((2 : ℕ) : ℝ) * 3 = 6 by norm_num]
          ring
    have hsqrt_le : Real.sqrt (∫ t in Icc 0 t₂, ‖w n t‖ ^ 2) ≤
        ((n + 1 : ℕ) : ℝ) ^ 2 * π * C₀ :=
      (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
    have hadd_one := Real.add_one_le_exp (ε * (((n + 1 : ℕ) : ℝ) * π) ^ 2)
    have hpoly_le : ((n + 1 : ℕ) : ℝ) ^ 2 ≤
        (ε * π ^ 2)⁻¹ * Real.exp (ε * (((n + 1 : ℕ) : ℝ) * π) ^ 2) := by
      rw [le_inv_mul_iff₀ (by positivity [Real.pi_pos] : 0 < ε * π ^ 2)]
      have hmul_eq : ε * (((n + 1 : ℕ) : ℝ) * π) ^ 2 = (ε * π ^ 2) * ((n + 1 : ℕ) : ℝ) ^ 2 := by
        ring
      linarith [hmul_eq]
    calc Real.sqrt (∫ t in Icc 0 t₂, ‖w n t‖ ^ 2)
        ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * π * C₀ := hsqrt_le
      _ ≤ ((ε * π ^ 2)⁻¹ * Real.exp (ε * (((n + 1 : ℕ) : ℝ) * π) ^ 2)) * π * C₀ := by
          gcongr
      _ = (C₀ * π / (ε * π ^ 2)) * Real.exp (ε * (((n + 1 : ℕ) : ℝ) * π) ^ 2) := by
          rw [div_eq_mul_inv]; ring
      _ < K * Real.exp (ε * (((n + 1 : ℕ) : ℝ) * π) ^ 2) := by
          dsimp [K]; gcongr; linarith

/-- `Lp` formulation of `Fourier.exists_biorthogonal_heatExponential`: for any `t₂ > 0` and
`ε > 0`, there exist `w : ℕ → Lp ℂ 2 (volume.restrict (Icc 0 t₂))` and `K > 0` such that
`⟪w n, heatExponentialLp t₂ m⟫_ℂ = if m = n then 1 else 0` and
`‖w n‖ < K * Real.exp (ε * (((n + 1 : ℕ) : ℝ) * π) ^ 2)` for all `m, n : ℕ`. -/
theorem exists_biorthogonal_heatExponentialLp {t₂ ε : ℝ} (ht₂ : 0 < t₂) (hε : 0 < ε) :
    ∃ (w : ℕ → Lp ℂ 2 (volume.restrict (Icc 0 t₂))) (K : ℝ), 0 < K ∧
      (∀ m n : ℕ, ⟪w n, heatExponentialLp t₂ m⟫_ℂ = if m = n then 1 else 0) ∧
      (∀ n : ℕ, ‖w n‖ < K * Real.exp (ε * (((n + 1 : ℕ) : ℝ) * π) ^ 2)) := by
  obtain ⟨wfn, K, hK, hw_cont, _, hw_bio, hw_norm⟩ :=
    exists_biorthogonal_heatExponential ht₂ hε
  have hmem : ∀ n : ℕ, MemLp (wfn n) 2 (volume.restrict (Icc 0 t₂)) := fun n ↦
    memLp_two_Icc_of_continuous (hw_cont n)
  let wLp : ℕ → Lp ℂ 2 (volume.restrict (Icc 0 t₂)) := fun n ↦ (hmem n).toLp (wfn n)
  refine ⟨wLp, K, hK, fun m n ↦ ?_, fun n ↦ ?_⟩
  · rw [L2.inner_def]
    have hae : (fun t : ℝ ↦ ⟪(wLp n : ℝ → ℂ) t, (heatExponentialLp t₂ m : ℝ → ℂ) t⟫_ℂ) =ᵐ[
        volume.restrict (Icc 0 t₂)] fun t : ℝ ↦ star (wfn n t) * heatExponential m t := by
      filter_upwards [(hmem n).coeFn_toLp, coeFn_heatExponentialLp t₂ m] with t ht1 ht2
      rw [ht1, ht2, RCLike.inner_apply, Complex.star_def, mul_comm]
    rw [integral_congr_ae hae, hw_bio m n]
  · have hnorm_sq : ‖wLp n‖ ^ 2 = ∫ t in Icc 0 t₂, ‖wfn n t‖ ^ 2 :=
      toLp_norm_sq_eq_integral (hmem n)
    have hnorm_eq : ‖wLp n‖ = Real.sqrt (∫ t in Icc 0 t₂, ‖wfn n t‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg (wLp n)), hnorm_sq]
    rw [hnorm_eq]
    exact hw_norm n

end BiorthogonalConstruction

end Fourier

end
