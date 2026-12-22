module

public import TauCeti.Analysis.Sobolev.Circle.Algebra
public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Normed.Lp.DiscreteConvolution
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Free Schrödinger Propagator, Tame Cubic Estimates, and Duhamel Contraction on `CircleSobolev`

Unitary free Schrödinger group, complex conjugation, cubic nonlinearity, tame Sobolev product
estimates, 1D $2\pi$-periodic Gagliardo–Nirenberg interpolation, and local Duhamel contraction
with gluing on `TauCeti.CircleSobolev s ℂ`.

## Main declarations

* `TauCeti.PDE.circleSchrodinger`, `TauCeti.PDE.norm_circleSchrodinger`,
  `TauCeti.PDE.circleSchrodinger_zero`, `TauCeti.PDE.circleSchrodinger_add`,
  `TauCeti.PDE.continuous_circleSchrodinger_apply`,
  `TauCeti.PDE.continuous_circleSchrodinger_uncurry`,
  `TauCeti.PDE.hasDerivAt_inclusion_circleSchrodinger`,
  `TauCeti.PDE.hasDerivAt_inclusion_circleSchrodinger_comp`: unitary free Schrödinger propagator
  on `TauCeti.CircleSobolev s ℂ` with strong/joint continuity and $H^{s+2} \to H^s$ generator.
* `TauCeti.PDE.circleConj`, `TauCeti.PDE.circleConjCLM`, `TauCeti.PDE.circleCubic`,
  `TauCeti.PDE.continuous_circleCubic`, `TauCeti.PDE.norm_circleCubic_le`,
  `TauCeti.PDE.norm_circleCubic_sub_le`, `TauCeti.PDE.tameConst`,
  `TauCeti.PDE.norm_mul_tame_le`, `TauCeti.PDE.norm_circleCubic_tame_le`: complex conjugation,
  cubic nonlinearity, local Lipschitz bound, and tame product estimate on `CircleSobolev s ℂ`.
* `TauCeti.PDE.periodic_norm_sq_le_gagliardoNirenberg`,
  `TauCeti.PDE.periodic_integral_norm_pow_four_le`: 1D $2\pi$-periodic Gagliardo–Nirenberg
  interpolation inequalities.
* `TauCeti.PDE.circleDuhamel`, `TauCeti.PDE.localMildTime`,
  `TauCeti.PDE.exists_local_circleSobolev_mild`, `TauCeti.PDE.exists_glue_circleDuhamel`:
  Duhamel fixed-point operator, local mild existence in `CircleSobolev s ℂ` ($s > 1/2$), and
  interval gluing for mild solutions.

## References

* D. Bambusi, A. Carati, T. Penati, *Boundary effects on the dynamics of chains of coupled
  oscillators*, arXiv:0802.2211 (2008) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti TauCeti.CircleSobolev
open scoped ENNReal Real DiscreteConvolution NNReal

namespace TauCeti.PDE

/-- Positivity of the period `2π`. -/
local instance instFactTwoPiPosSemiclassicalProp : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Sobolev threshold `1/2 < 1` for 1D circle algebra. -/
local instance instFactHalfLtOneSemiclassicalProp : Fact ((1 / 2 : ℝ) < 1) := ⟨by norm_num⟩

/-! ### Part 1: Unitary Schrödinger propagator on `CircleSobolev` -/

section Propagator

variable {s t : ℝ}

private def schrodingerPhase (ε τ : ℝ) (k : ℤ) : ℂ :=
  Complex.exp (-Complex.I * ((ε / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 * (τ : ℂ))

private lemma norm_schrodingerPhase (ε τ : ℝ) (k : ℤ) :
    ‖schrodingerPhase ε τ k‖ = 1 := by
  rw [schrodingerPhase, show -Complex.I * ((ε / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 * (τ : ℂ) =
      ((-(ε / 2) * (k : ℝ) ^ 2 * τ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma memℓp_circleSchrodinger (ε τ : ℝ) (a : CircleSobolev s ℂ) :
    Memℓp (fun k : ℤ ↦ weight s k • (schrodingerPhase ε τ k * a.coeff k)) 2 :=
  memℓp_of_forall_le (C := 1) (a := a) fun k ↦ by
    rw [norm_mul, norm_schrodingerPhase, one_mul, one_mul]

private lemma norm_circleSchrodinger_aux (ε τ : ℝ) (a : CircleSobolev s ℂ) :
    ‖(⟨fun k ↦ schrodingerPhase ε τ k * a.coeff k,
      memℓp_circleSchrodinger ε τ a⟩ : CircleSobolev s ℂ)‖ = ‖a‖ := by
  have h1 := hasSum_sq_weight_mul_norm_coeff
    (⟨fun k ↦ schrodingerPhase ε τ k * a.coeff k,
      memℓp_circleSchrodinger ε τ a⟩ : CircleSobolev s ℂ)
  rw [show (fun k : ℤ ↦ (weight s k * ‖schrodingerPhase ε τ k * a.coeff k‖) ^ 2) =
      fun k : ℤ ↦ (weight s k * ‖a.coeff k‖) ^ 2 from funext fun k ↦ by
        rw [norm_mul, norm_schrodingerPhase, one_mul]] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (h1.unique (hasSum_sq_weight_mul_norm_coeff a))

/-- The unitary free Schrödinger propagator $e^{i t (\varepsilon / 2) \partial_{xx}}$ on
`CircleSobolev s ℂ`, multiplying the $k$-th Fourier coefficient by
$\exp(-i (\varepsilon / 2) k^2 t)$. -/
def circleSchrodinger (ε τ : ℝ) : CircleSobolev s ℂ →L[ℂ] CircleSobolev s ℂ :=
  LinearMap.mkContinuous
    { toFun a := ⟨fun k ↦ schrodingerPhase ε τ k * a.coeff k,
        memℓp_circleSchrodinger ε τ a⟩
      map_add' a b := CircleSobolev.ext <| funext fun k ↦ by simp [mul_add]
      map_smul' c a := CircleSobolev.ext <| funext fun k ↦ by simp [mul_left_comm] }
    1 fun a ↦ by rw [one_mul]; exact (norm_circleSchrodinger_aux ε τ a).le

@[simp, grind =]
theorem coeff_circleSchrodinger (ε τ : ℝ) (a : CircleSobolev s ℂ) (k : ℤ) :
    (circleSchrodinger ε τ a).coeff k =
      Complex.exp (-Complex.I * ((ε / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 * (τ : ℂ)) * a.coeff k :=
  (rfl)

/-- `circleSchrodinger ε τ` is an exact isometry on `CircleSobolev s ℂ`. -/
@[simp]
theorem norm_circleSchrodinger (ε τ : ℝ) (a : CircleSobolev s ℂ) :
    ‖circleSchrodinger ε τ a‖ = ‖a‖ := norm_circleSchrodinger_aux ε τ a

@[simp]
theorem circleSchrodinger_zero (ε : ℝ) :
    (circleSchrodinger (s := s) ε 0 : CircleSobolev s ℂ →L[ℂ] CircleSobolev s ℂ) =
      ContinuousLinearMap.id ℂ _ := by ext a k; simp

/-- Group law for the unitary Schrödinger propagator on `CircleSobolev s ℂ`. -/
theorem circleSchrodinger_add (ε τ₁ τ₂ : ℝ) (a : CircleSobolev s ℂ) :
    circleSchrodinger ε (τ₁ + τ₂) a =
      circleSchrodinger ε τ₁ (circleSchrodinger ε τ₂ a) := by
  ext k; simp only [coeff_circleSchrodinger, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

@[simp]
theorem inclusion_circleSchrodinger (h : t ≤ s) (ε τ : ℝ) (a : CircleSobolev s ℂ) :
    inclusion h (circleSchrodinger ε τ a) = circleSchrodinger ε τ (inclusion h a) := by
  ext k; simp

@[simp]
theorem derivative_circleSchrodinger {T : ℝ} [Fact (0 < T)] (h : t + 1 ≤ s) (ε τ : ℝ)
    (a : CircleSobolev s ℂ) :
    derivative T h (circleSchrodinger ε τ a) = circleSchrodinger ε τ (derivative T h a) := by
  ext k; simp [smul_eq_mul, mul_left_comm]

/-- Strong continuity of `t ↦ circleSchrodinger ε t a` on `CircleSobolev s ℂ`. -/
theorem continuous_circleSchrodinger_apply (ε : ℝ) (a : CircleSobolev s ℂ) :
    Continuous fun τ : ℝ ↦ circleSchrodinger ε τ a := by
  rw [continuous_iff_continuousAt]; intro τ₀
  refine tendsto_of_tendsto_coeff (bound := fun k ↦ 4 * (weight s k * ‖a.coeff k‖) ^ 2)
    ((hasSum_sq_weight_mul_norm_coeff a).summable.mul_left 4) (fun k ↦ ?_)
    (Eventually.of_forall fun τ k ↦ ?_)
  · simp only [coeff_circleSchrodinger]; exact (by fun_prop : Continuous _).continuousAt
  · simp only [coeff_circleSchrodinger, ← sub_mul, norm_mul]
    have hdiff : ‖schrodingerPhase ε τ k - schrodingerPhase ε τ₀ k‖ ≤ 2 :=
      (norm_sub_le _ _).trans_eq (by rw [norm_schrodingerPhase, norm_schrodingerPhase]; norm_num)
    have hle : weight s k *
        (‖schrodingerPhase ε τ k - schrodingerPhase ε τ₀ k‖ * ‖a.coeff k‖) ≤
        2 * (weight s k * ‖a.coeff k‖) := by
      nlinarith [mul_nonneg (weight_nonneg s k) (norm_nonneg (a.coeff k))]
    exact (pow_le_pow_left₀ (mul_nonneg (weight_nonneg s k) (by positivity)) hle 2).trans_eq
      (by ring)

/-- Joint continuity of `(τ, a) ↦ circleSchrodinger ε τ a` on `ℝ × CircleSobolev s ℂ`. -/
theorem continuous_circleSchrodinger_uncurry (ε : ℝ) :
    Continuous fun p : ℝ × CircleSobolev s ℂ ↦ circleSchrodinger ε p.1 p.2 := by
  rw [Metric.continuous_iff]; intro ⟨τ₀, a₀⟩ δ hδ
  obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.1
    (continuous_circleSchrodinger_apply ε a₀).continuousAt (δ / 2) (half_pos hδ)
  refine ⟨min η (δ / 2), lt_min hη (half_pos hδ), fun ⟨τ, a⟩ h ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at h
  have h1 : dist (circleSchrodinger ε τ a) (circleSchrodinger ε τ a₀) < δ / 2 := by
    rw [dist_eq_norm, ← map_sub, norm_circleSchrodinger, ← dist_eq_norm]
    exact h.2.trans_le (min_le_right _ _)
  exact (dist_triangle _ (circleSchrodinger ε τ a₀) _).trans_lt
    (by linarith [hcont (h.1.trans_le (min_le_left _ _))])

private lemma norm_exp_I_ofReal_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have hder (r : ℝ) : HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (r : ℂ))) r := by
    have h1 : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ)) Complex.I r := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_id r)).const_mul
        Complex.I
    simpa [mul_comm] using h1.cexp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := θ)
    (fun r _ ↦ hder r) ((by fun_prop : Continuous _).intervalIntegrable 0 θ)
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hftc
  rw [← hftc]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (f := fun r : ℝ ↦ Complex.I * Complex.exp (Complex.I * (r : ℂ))) (a := 0) (b := θ)
    fun r _ ↦ by rw [norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I]

/-- Infinitesimal generator formula for `circleSchrodinger` from `H^{s + 2}` into `H^s`:
$$\frac{d}{dt} e^{i t (\varepsilon / 2) \partial_{xx}} a
  = i \frac{\varepsilon}{2} \partial_{xx}
      \bigl(e^{i t (\varepsilon / 2) \partial_{xx}} a\bigr).$$ -/
theorem hasDerivAt_inclusion_circleSchrodinger (ε τ : ℝ) (a : CircleSobolev (s + 2) ℂ) :
    HasDerivAt
      (fun r : ℝ ↦ inclusion (show s ≤ s + 2 by linarith) (circleSchrodinger ε r a))
      ((Complex.I * ((ε / 2 : ℝ) : ℂ)) •
        derivative (2 * Real.pi) (show s + 1 ≤ s + 1 by linarith)
          (derivative (2 * Real.pi) (show s + 1 + 1 ≤ s + 2 by linarith)
            (circleSchrodinger ε τ a))) τ := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  set b := circleSchrodinger ε τ a
  have hcoeff_rhs (k : ℤ) :
      ((Complex.I * ((ε / 2 : ℝ) : ℂ)) •
        derivative (2 * Real.pi) (show s + 1 ≤ s + 1 by linarith)
          (derivative (2 * Real.pi) (show s + 1 + 1 ≤ s + 2 by linarith) b)).coeff k =
      (-Complex.I * ((ε / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2) * b.coeff k := by
    simp only [coeff_smul, Pi.smul_apply, coeff_derivative, smul_eq_mul]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    field_simp [hpi]; ring_nf; simp [Complex.I_sq]; ring
  have hslope_coeff (h : ℝ) (k : ℤ) :
      (h⁻¹ • (inclusion (show s ≤ s + 2 by linarith) (circleSchrodinger ε (τ + h) a) -
        inclusion (show s ≤ s + 2 by linarith) (circleSchrodinger ε τ a))).coeff k =
      ((h : ℂ)⁻¹ * (schrodingerPhase ε h k - 1)) * b.coeff k := by
    rw [show τ + h = h + τ by ring, circleSchrodinger_add ε h τ a,
      ← algebraMap_smul ℂ h⁻¹, ← coeffCLM_apply (s := s) k, map_smul, map_sub,
      coeffCLM_apply, coeffCLM_apply, coeff_inclusion, coeff_inclusion,
      Complex.coe_algebraMap, Complex.ofReal_inv, smul_eq_mul]
    change (h : ℂ)⁻¹ * (schrodingerPhase ε h k * b.coeff k - b.coeff k) = _; ring
  refine tendsto_of_tendsto_coeff
    (bound := fun k ↦ ε ^ 2 * (weight (s + 2) k * ‖a.coeff k‖) ^ 2)
    ((hasSum_sq_weight_mul_norm_coeff a).summable.mul_left (ε ^ 2)) (fun k ↦ ?_) ?_
  · rw [show (fun h : ℝ ↦ (h⁻¹ • (inclusion (show s ≤ s + 2 by linarith)
        (circleSchrodinger ε (τ + h) a) -
        inclusion (show s ≤ s + 2 by linarith) (circleSchrodinger ε τ a))).coeff k) =
        fun h : ℝ ↦ ((h : ℂ)⁻¹ * (schrodingerPhase ε h k - 1)) * b.coeff k from
          funext fun h ↦ hslope_coeff h k, hcoeff_rhs k]
    set c : ℂ := -Complex.I * ((ε / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2
    have hder : HasDerivAt (fun r : ℝ ↦ schrodingerPhase ε r k) c 0 := by
      have hlin : HasDerivAt (fun r : ℝ ↦ c * (r : ℂ)) c 0 := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
          (hasDerivAt_id 0)).const_mul c
      simpa [schrodingerPhase, c, mul_assoc] using hlin.cexp
    have hlim : Tendsto (fun h : ℝ ↦ (h : ℂ)⁻¹ * (schrodingerPhase ε h k - 1))
        (𝓝[≠] 0) (𝓝 c) := by
      simpa [zero_add, Complex.real_smul, Complex.ofReal_inv, schrodingerPhase] using
        hasDerivAt_iff_tendsto_slope_zero.1 hder
    exact hlim.mul_const (b.coeff k)
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0) k
    rw [hslope_coeff, hcoeff_rhs, ← sub_mul, norm_mul]
    have hnorm_b : ‖b.coeff k‖ = ‖a.coeff k‖ := by
      change ‖schrodingerPhase ε τ k * a.coeff k‖ = ‖a.coeff k‖
      rw [norm_mul, norm_schrodingerPhase, one_mul]
    rw [hnorm_b]
    have h1 : ‖(h : ℂ)⁻¹ * (schrodingerPhase ε h k - 1)‖ ≤
        |ε| / 2 * (k : ℝ) ^ 2 := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      have hexp := norm_exp_I_ofReal_sub_one_le (-(ε / 2) * (k : ℝ) ^ 2 * h)
      rw [show Complex.I * ((-(ε / 2) * (k : ℝ) ^ 2 * h : ℝ) : ℂ) =
          -Complex.I * ((ε / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 * (h : ℂ) by
            push_cast; ring] at hexp
      dsimp only [schrodingerPhase]
      calc |h|⁻¹ * ‖Complex.exp
              (-Complex.I * ((ε / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 * (h : ℂ)) - 1‖
          ≤ |h|⁻¹ * |-(ε / 2) * (k : ℝ) ^ 2 * h| := by gcongr
        _ = |ε| / 2 * (k : ℝ) ^ 2 := by
            rw [abs_mul, abs_mul, abs_neg, abs_div,
              abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sq]
            field_simp [abs_ne_zero.mpr hh]
    have h2 : ‖-Complex.I * ((ε / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2‖ =
        |ε| / 2 * (k : ℝ) ^ 2 := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), norm_pow,
        Complex.norm_intCast, sq_abs]
    have hdiff : ‖(h : ℂ)⁻¹ * (schrodingerPhase ε h k - 1) -
        (-Complex.I * ((ε / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2)‖ ≤ |ε| * (k : ℝ) ^ 2 :=
      (norm_sub_le _ _).trans (by linarith)
    have hw0 := weight_nonneg s k
    have hw : weight s k * (k : ℝ) ^ 2 ≤ weight (s + 2) k := by
      rw [weight_add, weight_def 2, Real.rpow_two]
      exact mul_le_mul_of_nonneg_left
        (by rw [← sq_abs (k : ℝ)]; nlinarith [abs_nonneg (k : ℝ)]) hw0
    have hle : weight s k * (‖(h : ℂ)⁻¹ * (schrodingerPhase ε h k - 1) -
        -Complex.I * ((ε / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2‖ * ‖a.coeff k‖) ≤
        |ε| * (weight (s + 2) k * ‖a.coeff k‖) :=
      calc _ ≤ weight s k * ((|ε| * (k : ℝ) ^ 2) * ‖a.coeff k‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)) hw0
        _ = |ε| * ((weight s k * (k : ℝ) ^ 2) * ‖a.coeff k‖) := by ring
        _ ≤ |ε| * (weight (s + 2) k * ‖a.coeff k‖) := by gcongr
    simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (mul_nonneg hw0 (by positivity)) hle 2

/-- Product rule for `r ↦ inclusion (circleSchrodinger ε r (w r))` along a differentiable
$H^{s+2}$-valued curve `w`. -/
theorem hasDerivAt_inclusion_circleSchrodinger_comp {s : ℝ} (ε : ℝ)
    {w : ℝ → CircleSobolev (s + 2) ℂ} {w' : CircleSobolev (s + 2) ℂ} {τ : ℝ}
    (hw : HasDerivAt w w' τ) :
    HasDerivAt
      (fun r : ℝ ↦ inclusion (show s ≤ s + 2 by linarith) (circleSchrodinger ε r (w r)))
      (inclusion (show s ≤ s + 2 by linarith) (circleSchrodinger ε τ w') +
        (Complex.I * ((ε / 2 : ℝ) : ℂ)) •
          derivative (2 * Real.pi) (show s + 1 ≤ s + 1 from le_rfl)
            (derivative (2 * Real.pi) (show (s + 1) + 1 ≤ s + 2 by linarith)
              (circleSchrodinger ε τ (w τ))))
      τ := by
  have h1 : Tendsto (fun h : ℝ ↦
      circleSchrodinger ε (τ + h) (h⁻¹ • (w (τ + h) - w τ)))
      (𝓝[≠] 0) (𝓝 (circleSchrodinger ε τ w')) := by
    have hpair : Tendsto (fun h : ℝ ↦ (τ + h, h⁻¹ • (w (τ + h) - w τ)))
        (𝓝[≠] 0) (𝓝 (τ, w')) :=
      ((by simpa using ((continuous_const (y := τ) |>.fun_add continuous_id).continuousAt
          (x := 0)).tendsto : Tendsto (fun h : ℝ ↦ τ + h) (𝓝 0) (𝓝 τ)).mono_left
        nhdsWithin_le_nhds).prodMk_nhds (by
          simpa [slope_def_field] using hasDerivAt_iff_tendsto_slope_zero.1 hw)
    exact ((continuous_circleSchrodinger_uncurry ε).continuousAt.tendsto).comp hpair
  have h1i : Tendsto (fun h : ℝ ↦
      inclusion (show s ≤ s + 2 by linarith)
        (circleSchrodinger ε (τ + h) (h⁻¹ • (w (τ + h) - w τ))))
      (𝓝[≠] 0) (𝓝 (inclusion (show s ≤ s + 2 by linarith) (circleSchrodinger ε τ w'))) :=
    ((CircleSobolev.inclusion (show s ≤ s + 2 by linarith)).continuous.continuousAt.tendsto).comp h1
  have h2 := hasDerivAt_iff_tendsto_slope_zero.1
    (hasDerivAt_inclusion_circleSchrodinger ε τ (w τ))
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (h1i.add h2).congr fun h ↦ ?_
  simp only [← algebraMap_smul ℂ h⁻¹, map_smul, map_sub, smul_sub]
  abel

end Propagator

/-! ### Part 2: Complex conjugation, cubic nonlinearity, and tame Sobolev estimates -/

section Nonlinearity

variable {s t : ℝ}

private lemma memℓp_circleConj (a : CircleSobolev s ℂ) :
    Memℓp (fun k : ℤ ↦ weight s k • star (a.coeff (-k))) 2 :=
  (memℓp_weight_smul_iff _).2 <|
    ((Equiv.neg ℤ).summable_iff.2 (hasSum_sq_weight_mul_norm_coeff a).summable).congr fun k ↦ by
      simp only [Function.comp_apply, Equiv.neg_apply, weight_neg_right, norm_star]

/-- Pointwise complex conjugation on `CircleSobolev s ℂ`, sending Fourier coefficients
`k ↦ star (a.coeff (-k))`. -/
def circleConj (a : CircleSobolev s ℂ) : CircleSobolev s ℂ :=
  ⟨fun k ↦ star (a.coeff (-k)), memℓp_circleConj a⟩

@[simp, grind =]
theorem coeff_circleConj (a : CircleSobolev s ℂ) (k : ℤ) :
    (circleConj a).coeff k = star (a.coeff (-k)) := (rfl)

@[simp]
theorem norm_circleConj (a : CircleSobolev s ℂ) : ‖circleConj a‖ = ‖a‖ := by
  have h1 := hasSum_sq_weight_mul_norm_coeff (circleConj a)
  rw [show (fun k : ℤ ↦ (weight s k * ‖(circleConj a).coeff k‖) ^ 2) =
      fun k : ℤ ↦ (weight s (-k) * ‖a.coeff (-k)‖) ^ 2 from funext fun k ↦ by
        rw [coeff_circleConj, weight_neg_right, norm_star]] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (h1.unique ((Equiv.neg ℤ).hasSum_iff.2 (hasSum_sq_weight_mul_norm_coeff a)))

@[simp] theorem circleConj_zero : circleConj (0 : CircleSobolev s ℂ) = 0 := by ext k; simp

@[simp] theorem circleConj_add (a b : CircleSobolev s ℂ) :
    circleConj (a + b) = circleConj a + circleConj b := by ext k; simp

@[simp] theorem circleConj_sub (a b : CircleSobolev s ℂ) :
    circleConj (a - b) = circleConj a - circleConj b := by ext k; simp

@[simp] theorem circleConj_neg (a : CircleSobolev s ℂ) : circleConj (-a) = -circleConj a := by
  ext k; simp

@[simp] theorem circleConj_smul_real (r : ℝ) (a : CircleSobolev s ℂ) :
    circleConj (r • a) = r • circleConj a := by ext k; simp [Complex.real_smul]

@[simp] theorem inclusion_circleConj (h : t ≤ s) (a : CircleSobolev s ℂ) :
    inclusion h (circleConj a) = circleConj (inclusion h a) := by ext k; simp

/-- `circleConj` as a continuous `ℝ`-linear map on `CircleSobolev s ℂ`. -/
def circleConjCLM : CircleSobolev s ℂ →L[ℝ] CircleSobolev s ℂ :=
  LinearMap.mkContinuous
    { toFun := circleConj, map_add' := circleConj_add, map_smul' := circleConj_smul_real }
    1 fun a ↦ by simp

@[simp] theorem circleConjCLM_apply (a : CircleSobolev s ℂ) :
    circleConjCLM a = circleConj a := (rfl)

/-- On continuous representatives, `circleConj` is pointwise complex conjugation. -/
@[simp]
theorem toContinuousMap_circleConj (T : ℝ) [Fact (0 < T)] (hs : 1 / 2 < s)
    (a : CircleSobolev s ℂ) (x : AddCircle T) :
    toContinuousMap T hs (circleConj a) x = star (toContinuousMap T hs a x) := by
  rw [toContinuousMap_apply, toContinuousMap_apply]
  have hsum : HasSum (fun k : ℤ ↦ AddCircle.fourier k x • a.coeff k)
      (∑' k : ℤ, AddCircle.fourier k x • a.coeff k) :=
    ((summable_norm_coeff hs a).of_norm_bounded fun k ↦ by
      rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]).hasSum
  have hneg := (Equiv.neg ℤ).hasSum_iff.2 (hsum.mapL (Complex.conjCLE : ℂ →L[ℝ] ℂ))
  exact (hneg.congr_fun fun k ↦ by
    simp only [Equiv.neg_apply, Function.comp_apply, smul_eq_mul, coeff_circleConj,
      Complex.star_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul,
      AddCircle.fourier_neg, starRingEnd_self_apply]).tsum_eq

/-- The cubic NLS nonlinearity $a \mapsto |a|^2 a$ on `CircleSobolev s ℂ` for $s > 1/2$. -/
def circleCubic [Fact (1 / 2 < s)] (a : CircleSobolev s ℂ) : CircleSobolev s ℂ :=
  a * circleConj a * a

theorem circleCubic_def [Fact (1 / 2 < s)] (a : CircleSobolev s ℂ) :
    circleCubic a = a * circleConj a * a := (rfl)

@[simp] theorem circleCubic_zero [Fact (1 / 2 < s)] :
    circleCubic (0 : CircleSobolev s ℂ) = 0 := by simp [circleCubic_def]

theorem continuous_circleCubic [Fact (1 / 2 < s)] :
    Continuous (circleCubic (s := s)) := by
  have h1 : Continuous fun a : CircleSobolev s ℂ ↦ a * circleConjCLM a :=
    continuous_id.mul circleConjCLM.continuous
  have h2 : Continuous fun a : CircleSobolev s ℂ ↦ (a * circleConjCLM a) * a :=
    h1.mul continuous_id
  exact h2.congr fun _ ↦ rfl

theorem inclusion_circleCubic [ht : Fact (1 / 2 < t)] [Fact (1 / 2 < s)] (h : t ≤ s)
    (a : CircleSobolev s ℂ) :
    inclusion h (circleCubic a) = circleCubic (inclusion h a) := by
  simp only [circleCubic_def, mul_def]
  rw [← convolution_inclusion ht.out h, ← convolution_inclusion ht.out h, inclusion_circleConj]

/-- On continuous representatives, `circleCubic` acts pointwise by $z \mapsto |z|^2 z$. -/
@[simp]
theorem toContinuousMap_circleCubic_apply (T : ℝ) [Fact (0 < T)] [hs : Fact (1 / 2 < s)]
    (a : CircleSobolev s ℂ) (x : AddCircle T) :
    toContinuousMap T hs.out (circleCubic a) x =
      ((‖toContinuousMap T hs.out a x‖ ^ 2 : ℝ) : ℂ) * toContinuousMap T hs.out a x := by
  simp only [circleCubic_def, toContinuousMap_mul, mul_apply,
    toContinuousMap_circleConj, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma norm_triple_mul_le [Fact (1 / 2 < s)] (x y z : CircleSobolev s ℂ) :
    ‖x * y * z‖ ≤ mulConst s ^ 2 * ‖x‖ * ‖y‖ * ‖z‖ := by
  have hc : 0 ≤ mulConst s := zero_le_one.trans one_le_mulConst
  calc ‖x * y * z‖ ≤ mulConst s * ‖x * y‖ * ‖z‖ := norm_mul_le_mulConst _ _
    _ ≤ mulConst s * (mulConst s * ‖x‖ * ‖y‖) * ‖z‖ := by
          gcongr; exact norm_mul_le_mulConst _ _
    _ = mulConst s ^ 2 * ‖x‖ * ‖y‖ * ‖z‖ := by ring

/-- Norm bound for `circleCubic` in `CircleSobolev s ℂ`. -/
theorem norm_circleCubic_le [Fact (1 / 2 < s)] (a : CircleSobolev s ℂ) :
    ‖circleCubic a‖ ≤ mulConst s ^ 2 * ‖a‖ ^ 3 :=
  (norm_triple_mul_le a (circleConj a) a).trans_eq (by rw [norm_circleConj]; ring)

/-- Local Lipschitz estimate for `circleCubic` in `CircleSobolev s ℂ`. -/
theorem norm_circleCubic_sub_le [Fact (1 / 2 < s)] (a b : CircleSobolev s ℂ) :
    ‖circleCubic a - circleCubic b‖ ≤
      mulConst s ^ 2 * (‖a‖ ^ 2 + ‖a‖ * ‖b‖ + ‖b‖ ^ 2) * ‖a - b‖ := by
  rw [show circleCubic a - circleCubic b =
      (a - b) * circleConj a * a + b * circleConj (a - b) * a + b * circleConj b * (a - b) by
        simp only [circleCubic_def, circleConj_sub]; ring]
  calc _ ≤ ‖(a - b) * circleConj a * a‖ + ‖b * circleConj (a - b) * a‖ +
          ‖b * circleConj b * (a - b)‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ mulConst s ^ 2 * ‖a - b‖ * ‖circleConj a‖ * ‖a‖ +
          mulConst s ^ 2 * ‖b‖ * ‖circleConj (a - b)‖ * ‖a‖ +
          mulConst s ^ 2 * ‖b‖ * ‖circleConj b‖ * ‖a - b‖ := by
        gcongr <;> exact norm_triple_mul_le _ _ _
    _ = mulConst s ^ 2 * (‖a‖ ^ 2 + ‖a‖ * ‖b‖ + ‖b‖ ^ 2) * ‖a - b‖ := by
        simp only [norm_circleConj]; ring

/-- The constant $\sqrt{2 \cdot 4^s \sum_{n \in \mathbb{Z}} (1 + |n|)^{-2}}$ in the tame
Sobolev product estimate for $s \ge 1$. -/
def tameConst (s : ℝ) : ℝ :=
  Real.sqrt (2 * (4 : ℝ) ^ s * ∑' n : ℤ, weight (-2) n)

theorem tameConst_nonneg (s : ℝ) : 0 ≤ tameConst s := Real.sqrt_nonneg _

/-- **Tame product estimate on `CircleSobolev s ℂ`** ($s \ge 1$):
$$\|a b\|_{H^s} \le C_{\mathrm{tame}}(s) \bigl(\|a\|_{H^1} \|b\|_{H^s}
  + \|a\|_{H^s} \|b\|_{H^1}\bigr).$$ -/
theorem norm_mul_tame_le [hs : Fact (1 / 2 < s)] (hs1 : 1 ≤ s)
    (a b : CircleSobolev s ℂ) :
    ‖a * b‖ ≤
      tameConst s * (‖inclusion hs1 a‖ * ‖b‖ + ‖a‖ * ‖inclusion hs1 b‖) := by
  have hs0 : 0 ≤ s := by linarith
  set K₁ : ℝ := ∑' n : ℤ, weight (-2) n
  have hK₁_nonneg : 0 ≤ K₁ := tsum_nonneg fun n ↦ weight_nonneg _ n
  set ω : ℤ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (weight s n)
  have hω (m n : ℤ) : ω (m + n) ≤ ENNReal.ofReal (2 ^ s) * (ω m + ω n) := by
    simp only [ω, weight_def]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [Int.norm_eq_abs] using TauCeti.one_add_norm_add_rpow_le hs0 m n)
  have hL : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
  have hconv : ∑' n : ℤ, (ω n * ‖(a * b).coeff n‖ₑ) ^ 2 ≤
      2 * ENNReal.ofReal (2 ^ s) ^ 2 *
        ((∑' n, ‖b.coeff n‖ₑ) ^ 2 * (∑' n, (ω n * ‖a.coeff n‖ₑ) ^ 2) +
          (∑' n, ‖a.coeff n‖ₑ) ^ 2 * (∑' n, (ω n * ‖b.coeff n‖ₑ) ^ 2)) :=
    (_root_.tsum_le_tsum fun n ↦ by
      have h1 : ‖(a * b).coeff n‖ₑ ≤
          ((fun k ↦ ‖a.coeff k‖ₑ) ⋆ᵣ₊ (fun k ↦ ‖b.coeff k‖ₑ)) n := by
        rw [mul_def, coeff_convolution]
        exact (DiscreteConvolution.enorm_addConvolution_le (.mul ℂ ℂ) a.coeff b.coeff n).trans
          (mul_le_of_le_one_left' hL)
      gcongr).trans (DiscreteConvolution.tsum_sq_mul_addRingConvolution_le hω _ _)
  have hnorm_enn (u : CircleSobolev s ℂ) :
      ∑' n : ℤ, (ω n * ‖u.coeff n‖ₑ) ^ 2 = ENNReal.ofReal (‖u‖ ^ 2) := by
    rw [← (hasSum_sq_weight_mul_norm_coeff u).tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
        (hasSum_sq_weight_mul_norm_coeff u).summable]
    exact tsum_congr fun n ↦ by
      rw [ENNReal.ofReal_pow (mul_nonneg (weight_nonneg s n) (norm_nonneg _)),
        ENNReal.ofReal_mul (weight_nonneg s n), ofReal_norm]
  have hl1_enn (u : CircleSobolev s ℂ) :
      (∑' n : ℤ, ‖u.coeff n‖ₑ) ^ 2 ≤
        ENNReal.ofReal (K₁ * ‖inclusion hs1 u‖ ^ 2) := by
    rw [show ∑' n : ℤ, ‖u.coeff n‖ₑ = ENNReal.ofReal (∑' n : ℤ, ‖u.coeff n‖) by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _)
            (summable_norm_coeff hs.out u)]
          exact tsum_congr fun n ↦ (ofReal_norm (u.coeff n)).symm,
      ← ENNReal.ofReal_pow (tsum_nonneg fun _ ↦ norm_nonneg _)]
    have hle1 : ∑' n : ℤ, ‖u.coeff n‖ ≤ Real.sqrt K₁ * ‖inclusion hs1 u‖ := by
      simpa only [coeff_inclusion, show -(2 * (1 : ℝ)) = (-2 : ℝ) by norm_num, K₁] using
        tsum_norm_coeff_le (by norm_num : (1 / 2 : ℝ) < 1) (inclusion hs1 u)
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq := pow_le_pow_left₀ (tsum_nonneg fun _ ↦ norm_nonneg _) hle1 2
    rwa [mul_pow, Real.sq_sqrt hK₁_nonneg] at hsq
  have h4s : (2 : ℝ≥0∞) * ENNReal.ofReal (2 ^ s) ^ 2 =
      ENNReal.ofReal (2 * (4 : ℝ) ^ s) := by
    have h4 : (4 : ℝ) ^ s = (2 ^ s) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm s,
        Real.rpow_mul zero_le_two]; norm_num
    rw [h4, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_ofNat]
  have hrhs : ENNReal.ofReal (‖a * b‖ ^ 2) ≤ ENNReal.ofReal (2 * (4 : ℝ) ^ s * K₁ *
      (‖inclusion hs1 b‖ ^ 2 * ‖a‖ ^ 2 + ‖inclusion hs1 a‖ ^ 2 * ‖b‖ ^ 2)) := by
    rw [← hnorm_enn (a * b)]
    calc ∑' n : ℤ, (ω n * ‖(a * b).coeff n‖ₑ) ^ 2
        ≤ ENNReal.ofReal (2 * (4 : ℝ) ^ s) *
            (ENNReal.ofReal (K₁ * ‖inclusion hs1 b‖ ^ 2) * ENNReal.ofReal (‖a‖ ^ 2) +
            ENNReal.ofReal (K₁ * ‖inclusion hs1 a‖ ^ 2) * ENNReal.ofReal (‖b‖ ^ 2)) := by
          refine hconv.trans ?_
          rw [h4s, hnorm_enn a, hnorm_enn b]; gcongr; exacts [hl1_enn b, hl1_enn a]
      _ = ENNReal.ofReal (2 * (4 : ℝ) ^ s * K₁ *
          (‖inclusion hs1 b‖ ^ 2 * ‖a‖ ^ 2 + ‖inclusion hs1 a‖ ^ 2 * ‖b‖ ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hrhs
  have hsq : ‖a * b‖ ^ 2 ≤
      (tameConst s * (‖inclusion hs1 a‖ * ‖b‖ + ‖a‖ * ‖inclusion hs1 b‖)) ^ 2 := by
    rw [mul_pow, tameConst, Real.sq_sqrt (by positivity)]
    have hcross : 0 ≤ ‖inclusion hs1 a‖ * ‖b‖ * (‖a‖ * ‖inclusion hs1 b‖) :=
      by positivity
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 * (4 : ℝ) ^ s * K₁ by positivity) hcross]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (tameConst_nonneg s) (by positivity)) two_ne_zero).1 hsq

/-- Tame cubic estimate on `CircleSobolev s ℂ` ($s \ge 1$):
$$\|\mathrm{circleCubic}(a)\|_{H^s} \le C_{\mathrm{tame}}(s) (C_{\mathrm{mul}}(1)
  + 2 C_{\mathrm{tame}}(s)) \|a\|_{H^1}^2 \|a\|_{H^s}.$$ -/
theorem norm_circleCubic_tame_le [Fact (1 / 2 < s)] (hs1 : 1 ≤ s) (a : CircleSobolev s ℂ) :
    ‖circleCubic a‖ ≤
      tameConst s * (mulConst 1 + 2 * tameConst s) * ‖inclusion hs1 a‖ ^ 2 * ‖a‖ := by
  have h1 : ‖a * circleConj a‖ ≤ 2 * tameConst s * ‖inclusion hs1 a‖ * ‖a‖ := by
    have h := norm_mul_tame_le hs1 a (circleConj a)
    rw [inclusion_circleConj, norm_circleConj, norm_circleConj] at h; linarith
  have hinc : ‖inclusion hs1 (a * circleConj a)‖ ≤
      mulConst 1 * ‖inclusion hs1 a‖ ^ 2 := by
    rw [show inclusion hs1 (a * circleConj a) = inclusion hs1 a * circleConj (inclusion hs1 a) by
      simp only [mul_def, ← convolution_inclusion (by norm_num : (1 / 2 : ℝ) < 1) hs1,
        inclusion_circleConj]]
    exact (norm_mul_le_mulConst _ _).trans_eq (by rw [norm_circleConj]; ring)
  have ht0 := tameConst_nonneg s
  calc ‖circleCubic a‖
      ≤ tameConst s * (‖inclusion hs1 (a * circleConj a)‖ * ‖a‖ +
          ‖a * circleConj a‖ * ‖inclusion hs1 a‖) := norm_mul_tame_le hs1 _ a
    _ ≤ tameConst s * ((mulConst 1 * ‖inclusion hs1 a‖ ^ 2) * ‖a‖ +
          (2 * tameConst s * ‖inclusion hs1 a‖ * ‖a‖) * ‖inclusion hs1 a‖) := by gcongr
    _ = tameConst s * (mulConst 1 + 2 * tameConst s) *
          ‖inclusion hs1 a‖ ^ 2 * ‖a‖ := by ring

end Nonlinearity

/-! ### Part 3: 1D periodic Gagliardo–Nirenberg interpolation -/

section GagliardoNirenberg

private lemma reduce_mod_two_pi (x y : ℝ) :
    ∃ y₀ : ℝ, y₀ ≤ x ∧ x ≤ y₀ + 2 * Real.pi ∧
      ∀ {g : ℝ → ℂ}, Function.Periodic g (2 * Real.pi) → g y₀ = g y := by
  let k : ℤ := ⌊(x - y) / (2 * Real.pi)⌋
  refine ⟨y + 2 * Real.pi * k, ?_, ?_, fun {g} hg ↦ ?_⟩
  · linarith [(le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le ((x - y) / (2 * Real.pi)))]
  · linarith [(div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one ((x - y) / (2 * Real.pi)))]
  · rw [show y + 2 * Real.pi * (k : ℝ) = y + (k : ℝ) * (2 * Real.pi) by ring, hg.int_mul k y]

private lemma periodic_deriv_two_pi {f : ℝ → ℂ} (hf : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (deriv f) (2 * Real.pi) := fun x ↦ by
  rw [← deriv_comp_add_const f (2 * Real.pi) x]; congr 1; ext z; exact hf z

private lemma intervalIntegral_cauchy_schwarz {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ z in a..b, f z * g z) ^ 2 ≤ (∫ z in a..b, f z ^ 2) * (∫ z in a..b, g z ^ 2) := by
  set A := ∫ z in a..b, f z ^ 2
  set B := ∫ z in a..b, f z * g z
  set C := ∫ z in a..b, g z ^ 2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hquad (t : ℝ) : 0 ≤ A * t ^ 2 + 2 * B * t + C := by
    have hnn : 0 ≤ ∫ z in a..b, (t * f z + g z) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    rw [intervalIntegral.integral_congr (g := fun z ↦
        t ^ 2 * f z ^ 2 + 2 * t * (f z * g z) + g z ^ 2) fun z _ ↦ by ring] at hnn
    have h1 : IntervalIntegrable (fun z ↦ t ^ 2 * f z ^ 2) volume a b :=
      (continuous_const.mul (hf.pow 2)).intervalIntegrable a b
    have h2 : IntervalIntegrable (fun z ↦ 2 * t * (f z * g z)) volume a b :=
      (continuous_const.mul (hf.mul hg)).intervalIntegrable a b
    have h3 : IntervalIntegrable (fun z ↦ g z ^ 2) volume a b := (hg.pow 2).intervalIntegrable a b
    rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul (t ^ 2),
      intervalIntegral.integral_const_mul (2 * t)] at hnn
    linarith
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have hlin (t : ℝ) : 0 ≤ 2 * B * t + C := by simpa [← hA0] using hquad t
    have hB0 : B = 0 := by
      by_contra hB
      linarith [hlin (-(C + 1) / (2 * B)),
        show 2 * B * (-(C + 1) / (2 * B)) + C = -1 by field_simp; ring]
    rw [hB0, ← hA0]; norm_num
  · have h := hquad (-B / A)
    rw [show A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A by field_simp; ring,
      div_nonneg_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

private lemma periodic_norm_sq_sub_mean_le {f : ℝ → ℂ}
    (hper : Function.Periodic f (2 * Real.pi)) (hf : ContDiff ℝ 1 f) (x y : ℝ) :
    ‖f x‖ ^ 2 - ‖f y‖ ^ 2 ≤
      2 * Real.sqrt (∫ z in (0 : ℝ)..(2 * Real.pi), ‖f z‖ ^ 2) *
        Real.sqrt (∫ z in (0 : ℝ)..(2 * Real.pi), ‖deriv f z‖ ^ 2) := by
  obtain ⟨y₀, hy₀_le, hx_lt, hper_y⟩ := reduce_mod_two_pi x y
  have hcont_f : Continuous f := hf.continuous
  have hcont_df : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y₀) (b := x)
    (fun z _ ↦ by
      have hd := ((hf.differentiable one_ne_zero z).hasDerivAt).norm_sq
      rwa [Complex.inner, mul_comm (deriv f z) (starRingEnd ℂ (f z))] at hd)
    ((by fun_prop : Continuous _).intervalIntegrable y₀ x)
  have hbd1 : ∫ z in y₀..x, 2 * (starRingEnd ℂ (f z) * deriv f z).re ≤
      ∫ z in y₀..x, 2 * (‖f z‖ * ‖deriv f z‖) :=
    intervalIntegral.integral_mono_on hy₀_le ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun z _ ↦ by
        have hre : (starRingEnd ℂ (f z) * deriv f z).re ≤ ‖f z‖ * ‖deriv f z‖ :=
          (Complex.re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
        linarith
  have hbd2 : ∫ z in y₀..x, 2 * (‖f z‖ * ‖deriv f z‖) ≤
      2 * ∫ z in y₀..(y₀ + 2 * Real.pi), ‖f z‖ * ‖deriv f z‖ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_interval le_rfl hy₀_le hx_lt
      (Eventually.of_forall fun z ↦ by positivity)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
  have hshift := (show Function.Periodic (fun z ↦ ‖f z‖ * ‖deriv f z‖) (2 * Real.pi) from
    fun z ↦ by dsimp only; rw [hper z, periodic_deriv_two_pi hper z]).intervalIntegral_add_eq
      y₀ 0
  rw [zero_add] at hshift
  have hle_int : ‖f x‖ ^ 2 - ‖f y‖ ^ 2 ≤
      2 * ∫ z in (0 : ℝ)..(2 * Real.pi), ‖f z‖ * ‖deriv f z‖ := by
    rw [← hper_y hper, ← hftc, ← hshift]; exact hbd1.trans hbd2
  have hcs : ∫ z in (0 : ℝ)..(2 * Real.pi), ‖f z‖ * ‖deriv f z‖ ≤
      Real.sqrt (∫ z in (0 : ℝ)..(2 * Real.pi), ‖f z‖ ^ 2) *
        Real.sqrt (∫ z in (0 : ℝ)..(2 * Real.pi), ‖deriv f z‖ ^ 2) := by
    have hsq := intervalIntegral_cauchy_schwarz Real.two_pi_pos.le hcont_f.norm hcont_df.norm
    have hI₁ : 0 ≤ ∫ z in (0 : ℝ)..(2 * Real.pi), ‖f z‖ ^ 2 :=
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
    have hI₂ : 0 ≤ ∫ z in (0 : ℝ)..(2 * Real.pi), ‖deriv f z‖ ^ 2 :=
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
    rw [← Real.sq_sqrt hI₁, ← Real.sq_sqrt hI₂, ← mul_pow] at hsq
    have hab := (abs_le.1 (sq_le_sq.1 hsq)).2
    rwa [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hab
  nlinarith

/-- **1D $2\pi$-periodic Gagliardo–Nirenberg inequality**: for any $2\pi$-periodic $C^1$ function
$f : \mathbb{R} \to \mathbb{C}$,
$$\|f(x)\|^2 \le \frac{1}{2\pi} \int_0^{2\pi} \|f(y)\|^2\,dy
  + 2 \left(\int_0^{2\pi} \|f(y)\|^2\,dy\right)^{1/2}
      \left(\int_0^{2\pi} \|f'(y)\|^2\,dy\right)^{1/2}.$$ -/
theorem periodic_norm_sq_le_gagliardoNirenberg {f : ℝ → ℂ}
    (hper : Function.Periodic f (2 * Real.pi)) (hf : ContDiff ℝ 1 f) (x : ℝ) :
    ‖f x‖ ^ 2 ≤ (1 / (2 * Real.pi)) * (∫ y in (0 : ℝ)..(2 * Real.pi), ‖f y‖ ^ 2) +
      2 * Real.sqrt (∫ y in (0 : ℝ)..(2 * Real.pi), ‖f y‖ ^ 2) *
        Real.sqrt (∫ y in (0 : ℝ)..(2 * Real.pi), ‖deriv f y‖ ^ 2) := by
  set C := 2 * Real.sqrt (∫ z in (0 : ℝ)..(2 * Real.pi), ‖f z‖ ^ 2) *
    Real.sqrt (∫ z in (0 : ℝ)..(2 * Real.pi), ‖deriv f z‖ ^ 2)
  have hcont : Continuous fun y : ℝ ↦ ‖f y‖ ^ 2 := hf.continuous.norm.pow 2
  have hint := intervalIntegral.integral_mono_on Real.two_pi_pos.le
    (intervalIntegrable_const (μ := volume))
    ((hcont.fun_add continuous_const).intervalIntegrable 0 (2 * Real.pi))
    (fun y _ ↦ by
      have h := periodic_norm_sq_sub_mean_le hper hf x y
      change ‖f x‖ ^ 2 ≤ ‖f y‖ ^ 2 + C; linarith)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_add (hcont.intervalIntegrable 0 (2 * Real.pi))
      (intervalIntegrable_const (μ := volume)),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
  have hdiv := div_le_div_of_nonneg_right hint Real.two_pi_pos.le
  rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne', add_div,
    mul_div_cancel_left₀ _ Real.two_pi_pos.ne'] at hdiv
  linarith [show (∫ y in (0 : ℝ)..(2 * Real.pi), ‖f y‖ ^ 2) / (2 * Real.pi) =
    (1 / (2 * Real.pi)) * (∫ y in (0 : ℝ)..(2 * Real.pi), ‖f y‖ ^ 2) by ring]

/-- $L^4$ Gagliardo–Nirenberg bound on $[0, 2\pi]$ for $2\pi$-periodic $C^1$ functions. -/
theorem periodic_integral_norm_pow_four_le {f : ℝ → ℂ}
    (hper : Function.Periodic f (2 * Real.pi)) (hf : ContDiff ℝ 1 f) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), ‖f x‖ ^ 4 ≤
      ((1 / (2 * Real.pi)) * (∫ y in (0 : ℝ)..(2 * Real.pi), ‖f y‖ ^ 2) +
        2 * Real.sqrt (∫ y in (0 : ℝ)..(2 * Real.pi), ‖f y‖ ^ 2) *
          Real.sqrt (∫ y in (0 : ℝ)..(2 * Real.pi), ‖deriv f y‖ ^ 2)) *
        (∫ x in (0 : ℝ)..(2 * Real.pi), ‖f x‖ ^ 2) := by
  set M := (1 / (2 * Real.pi)) * (∫ y in (0 : ℝ)..(2 * Real.pi), ‖f y‖ ^ 2) +
    2 * Real.sqrt (∫ y in (0 : ℝ)..(2 * Real.pi), ‖f y‖ ^ 2) *
      Real.sqrt (∫ y in (0 : ℝ)..(2 * Real.pi), ‖deriv f y‖ ^ 2)
  have hcont : Continuous f := hf.continuous
  exact (intervalIntegral.integral_mono_on (μ := volume) Real.two_pi_pos.le
    ((hcont.norm.pow 4).intervalIntegrable 0 (2 * Real.pi))
    ((continuous_const.mul (hcont.norm.pow 2)).intervalIntegrable 0 (2 * Real.pi))
    fun x _ ↦ by
      change ‖f x‖ ^ 4 ≤ M * ‖f x‖ ^ 2
      rw [show ‖f x‖ ^ 4 = ‖f x‖ ^ 2 * ‖f x‖ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (periodic_norm_sq_le_gagliardoNirenberg hper hf x)
        (sq_nonneg _)).trans_eq
    (intervalIntegral.integral_const_mul M (fun x : ℝ ↦ ‖f x‖ ^ 2))

end GagliardoNirenberg

/-! ### Part 4: Duhamel contraction and interval gluing in `CircleSobolev` -/

section LocalMild

variable {s : ℝ} [Fact (1 / 2 < s)]

/-- The Duhamel integral operator on $C([t_0, t_1], H^s)$ for the 1D periodic semiclassical
cubic NLS. -/
def circleDuhamel (ε lam t₀ t₁ : ℝ) (ht : t₀ ≤ t₁) (u₀ : CircleSobolev s ℂ)
    (u : C(Set.Icc t₀ t₁, CircleSobolev s ℂ)) :
    C(Set.Icc t₀ t₁, CircleSobolev s ℂ) where
  toFun t :=
    circleSchrodinger ε (t.val - t₀) u₀ - (Complex.I * (lam : ℂ)) •
      circleSchrodinger ε t.val (∫ τ in t₀..t.val,
        circleSchrodinger ε (-τ) (circleCubic (u (Set.projIcc t₀ t₁ ht τ))))
  continuous_toFun := by
    have hg : Continuous fun τ : ℝ ↦
        circleSchrodinger ε (-τ) (circleCubic (u (Set.projIcc t₀ t₁ ht τ))) :=
      (continuous_circleSchrodinger_uncurry ε).comp
        (continuous_neg.prodMk
          (continuous_circleCubic.comp (u.continuous.comp continuous_projIcc)))
    have hint : Continuous fun r : ℝ ↦ ∫ τ in t₀..r,
        circleSchrodinger ε (-τ) (circleCubic (u (Set.projIcc t₀ t₁ ht τ))) :=
      continuous_iff_continuousAt.2 fun r ↦
        (hg.integral_hasStrictDerivAt t₀ r).hasDerivAt.continuousAt
    have hlin : Continuous fun t : Set.Icc t₀ t₁ ↦ circleSchrodinger ε (t.val - t₀) u₀ :=
      (continuous_circleSchrodinger_apply ε u₀).comp
        (continuous_subtypeVal.sub continuous_const)
    have hnl : Continuous fun t : Set.Icc t₀ t₁ ↦
        circleSchrodinger ε t.val (∫ τ in t₀..t.val,
          circleSchrodinger ε (-τ) (circleCubic (u (Set.projIcc t₀ t₁ ht τ)))) :=
      (continuous_circleSchrodinger_uncurry ε).comp
        (continuous_subtypeVal.prodMk (hint.comp continuous_subtypeVal))
    exact hlin.sub (hnl.const_smul (Complex.I * (lam : ℂ)))

@[simp]
theorem circleDuhamel_apply (ε lam t₀ t₁ : ℝ) (ht : t₀ ≤ t₁) (u₀ : CircleSobolev s ℂ)
    (u : C(Set.Icc t₀ t₁, CircleSobolev s ℂ)) (t : Set.Icc t₀ t₁) :
    circleDuhamel ε lam t₀ t₁ ht u₀ u t =
      circleSchrodinger ε (t.val - t₀) u₀ - (Complex.I * (lam : ℂ)) •
        circleSchrodinger ε t.val (∫ τ in t₀..t.val,
          circleSchrodinger ε (-τ) (circleCubic (u (Set.projIcc t₀ t₁ ht τ)))) := (rfl)

/-- Explicit local-in-time existence horizon for the Duhamel contraction on `CircleSobolev s ℂ`. -/
def localMildTime (lam s normU₀ : ℝ) : ℝ :=
  (8 * max |lam| 1 * mulConst s ^ 2 * (2 * normU₀ + 1) ^ 2 + 1)⁻¹

theorem localMildTime_pos (lam s normU₀ : ℝ) :
    0 < localMildTime lam s normU₀ := by
  unfold localMildTime; positivity

theorem localMildTime_le_of_le (lam s : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    localMildTime lam s b ≤ localMildTime lam s a := by
  unfold localMildTime
  have hdenA : 0 < 8 * max |lam| 1 * mulConst s ^ 2 * (2 * a + 1) ^ 2 + 1 := by positivity
  refine inv_anti₀ hdenA ?_
  have hsq : (2 * a + 1) ^ 2 ≤ (2 * b + 1) ^ 2 := by nlinarith
  have hmul : 0 ≤ 8 * max |lam| 1 * mulConst s ^ 2 := by positivity
  nlinarith

/-- Local mild existence for the 1D periodic semiclassical cubic NLS in `CircleSobolev s ℂ`
($s > 1/2$) via the Banach contraction principle. -/
theorem exists_local_circleSobolev_mild (ε lam t₀ t₁ : ℝ) (ht : t₀ ≤ t₁)
    (u₀ : CircleSobolev s ℂ) (hδ : t₁ - t₀ ≤ localMildTime lam s ‖u₀‖) :
    ∃ u : C(Set.Icc t₀ t₁, CircleSobolev s ℂ),
      u = circleDuhamel ε lam t₀ t₁ ht u₀ u := by
  let R : ℝ := 2 * ‖u₀‖ + 1
  have hR : 0 < R := by positivity
  let S : Set C(Set.Icc t₀ t₁, CircleSobolev s ℂ) := Metric.closedBall 0 R
  have hmc : 0 ≤ mulConst s := zero_le_one.trans one_le_mulConst
  have hdenom : 0 < 8 * max |lam| 1 * mulConst s ^ 2 * R ^ 2 + 1 := by positivity
  have hmul_le : |lam| * mulConst s ^ 2 * R ^ 2 * (t₁ - t₀) ≤ 1 / 8 := by
    have h1 : |lam| * mulConst s ^ 2 * R ^ 2 * (t₁ - t₀) ≤
        max |lam| 1 * mulConst s ^ 2 * R ^ 2 *
          (8 * max |lam| 1 * mulConst s ^ 2 * R ^ 2 + 1)⁻¹ :=
      mul_le_mul (by gcongr; exact le_max_left _ _) hδ (sub_nonneg.mpr ht) (by positivity)
    refine h1.trans ?_
    rw [← div_eq_mul_inv, div_le_div_iff₀ hdenom (by norm_num : (0 : ℝ) < 8)]
    nlinarith [show (0 : ℝ) ≤ max |lam| 1 * mulConst s ^ 2 * R ^ 2 by positivity]
  have hnorm_I : ‖Complex.I * (lam : ℂ)‖ = |lam| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hself : ∀ u ∈ S, circleDuhamel ε lam t₀ t₁ ht u₀ u ∈ S := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
    rw [ContinuousMap.norm_le _ hR.le]; intro t
    have hbd : ∀ τ ∈ Set.uIoc t₀ t.val,
        ‖circleSchrodinger ε (-τ) (circleCubic (u (Set.projIcc t₀ t₁ ht τ)))‖ ≤
          mulConst s ^ 2 * R ^ 3 := fun τ _ ↦ by
      rw [norm_circleSchrodinger]
      have huτ : ‖u (Set.projIcc t₀ t₁ ht τ)‖ ≤ R :=
        (ContinuousMap.norm_coe_le_norm u _).trans hu
      exact (norm_circleCubic_le _).trans (by gcongr)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hdt : |t.val - t₀| ≤ t₁ - t₀ := by
      rw [abs_of_nonneg (sub_nonneg.mpr t.property.1)]; linarith [t.property.2]
    have hnl : ‖(Complex.I * (lam : ℂ)) • circleSchrodinger ε t.val (∫ τ in t₀..t.val,
        circleSchrodinger ε (-τ) (circleCubic (u (Set.projIcc t₀ t₁ ht τ))))‖ ≤
        R / 8 := by
      rw [norm_smul, hnorm_I, norm_circleSchrodinger]
      calc |lam| * ‖∫ τ in t₀..t.val, _‖
          ≤ |lam| * (mulConst s ^ 2 * R ^ 3 * |t.val - t₀|) :=
            mul_le_mul_of_nonneg_left hint (abs_nonneg _)
        _ ≤ |lam| * (mulConst s ^ 2 * R ^ 3 * (t₁ - t₀)) := by gcongr
        _ = (|lam| * mulConst s ^ 2 * R ^ 2 * (t₁ - t₀)) * R := by ring
        _ ≤ (1 / 8) * R := mul_le_mul_of_nonneg_right hmul_le hR.le
        _ = R / 8 := by ring
    calc ‖circleDuhamel ε lam t₀ t₁ ht u₀ u t‖
        ≤ ‖circleSchrodinger ε (t.val - t₀) u₀‖ +
            ‖(Complex.I * (lam : ℂ)) • circleSchrodinger ε t.val (∫ τ in t₀..t.val,
              circleSchrodinger ε (-τ) (circleCubic (u (Set.projIcc t₀ t₁ ht τ))))‖ :=
          norm_sub_le _ _
      _ ≤ ‖u₀‖ + R / 8 := by rw [norm_circleSchrodinger]; linarith
      _ ≤ R := by dsimp only [R]; linarith [norm_nonneg u₀]
  have hlip : LipschitzOnWith (1 / 2 : ℝ≥0) (circleDuhamel ε lam t₀ t₁ ht u₀) S :=
    lipschitzOnWith_iff_dist_le_mul.2 fun u hu v hv ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hu hv
      have hd0 : 0 ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist u v := by positivity
      rw [ContinuousMap.dist_le hd0]; intro t
      have hg (w : C(Set.Icc t₀ t₁, CircleSobolev s ℂ)) :
          IntervalIntegrable (fun τ ↦ circleSchrodinger ε (-τ)
            (circleCubic (w (Set.projIcc t₀ t₁ ht τ)))) volume t₀ t.val :=
        ((continuous_circleSchrodinger_uncurry ε).comp (continuous_neg.prodMk
          (continuous_circleCubic.comp (w.continuous.comp continuous_projIcc)))).intervalIntegrable
          _ _
      have hdiff : circleDuhamel ε lam t₀ t₁ ht u₀ u t -
            circleDuhamel ε lam t₀ t₁ ht u₀ v t =
          (Complex.I * (lam : ℂ)) • circleSchrodinger ε t.val (∫ τ in t₀..t.val,
            circleSchrodinger ε (-τ) (circleCubic (v (Set.projIcc t₀ t₁ ht τ)) -
              circleCubic (u (Set.projIcc t₀ t₁ ht τ)))) := by
        simp only [circleDuhamel, ContinuousMap.coe_mk, sub_sub_sub_cancel_left, ← smul_sub,
          ← map_sub, ← intervalIntegral.integral_sub (hg v) (hg u)]
      rw [dist_eq_norm, hdiff, norm_smul, hnorm_I, norm_circleSchrodinger]
      have hbd : ∀ τ ∈ Set.uIoc t₀ t.val,
          ‖circleSchrodinger ε (-τ) (circleCubic (v (Set.projIcc t₀ t₁ ht τ)) -
            circleCubic (u (Set.projIcc t₀ t₁ ht τ)))‖ ≤
            mulConst s ^ 2 * (3 * R ^ 2) * dist u v := fun τ _ ↦ by
        rw [norm_circleSchrodinger]
        have huτ : ‖u (Set.projIcc t₀ t₁ ht τ)‖ ≤ R :=
          (ContinuousMap.norm_coe_le_norm u _).trans hu
        have hvτ : ‖v (Set.projIcc t₀ t₁ ht τ)‖ ≤ R :=
          (ContinuousMap.norm_coe_le_norm v _).trans hv
        have hdτ : ‖v (Set.projIcc t₀ t₁ ht τ) - u (Set.projIcc t₀ t₁ ht τ)‖ ≤
            dist u v := by
          rw [dist_eq_norm, norm_sub_rev]
          exact ContinuousMap.norm_coe_le_norm (u - v) _
        calc ‖circleCubic (v (Set.projIcc t₀ t₁ ht τ)) -
              circleCubic (u (Set.projIcc t₀ t₁ ht τ))‖
            ≤ mulConst s ^ 2 * (‖v (Set.projIcc t₀ t₁ ht τ)‖ ^ 2 +
                ‖v (Set.projIcc t₀ t₁ ht τ)‖ * ‖u (Set.projIcc t₀ t₁ ht τ)‖ +
                ‖u (Set.projIcc t₀ t₁ ht τ)‖ ^ 2) *
                ‖v (Set.projIcc t₀ t₁ ht τ) - u (Set.projIcc t₀ t₁ ht τ)‖ :=
              norm_circleCubic_sub_le _ _
          _ ≤ mulConst s ^ 2 * (R ^ 2 + R * R + R ^ 2) * dist u v := by gcongr
          _ = mulConst s ^ 2 * (3 * R ^ 2) * dist u v := by ring
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      have hdt : |t.val - t₀| ≤ t₁ - t₀ := by
        rw [abs_of_nonneg (sub_nonneg.mpr t.property.1)]; linarith [t.property.2]
      calc |lam| * ‖∫ τ in t₀..t.val, _‖
          ≤ |lam| * (mulConst s ^ 2 * (3 * R ^ 2) * dist u v * |t.val - t₀|) :=
            mul_le_mul_of_nonneg_left hint (abs_nonneg _)
        _ ≤ |lam| * (mulConst s ^ 2 * (3 * R ^ 2) * dist u v * (t₁ - t₀)) := by gcongr
        _ = 3 * (|lam| * mulConst s ^ 2 * R ^ 2 * (t₁ - t₀)) * dist u v := by ring
        _ ≤ 3 * (1 / 8) * dist u v := by gcongr
        _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist u v := by
            norm_num; linarith [dist_nonneg (x := u) (y := v)]
  have hmaps : Set.MapsTo (circleDuhamel ε lam t₀ t₁ ht u₀) S S := fun x hx ↦ hself x hx
  have hcontr : ContractingWith (1 / 2 : ℝ≥0)
      (hmaps.restrict (circleDuhamel ε lam t₀ t₁ ht u₀) S S) :=
    ⟨by norm_num, fun x y ↦ hlip x.property y.property⟩
  obtain ⟨u, _, hfix, _⟩ := ContractingWith.exists_fixedPoint'
    (s := S) (Metric.isClosed_closedBall.isComplete) hmaps hcontr
    (x := (0 : C(Set.Icc t₀ t₁, CircleSobolev s ℂ)))
    (Metric.mem_closedBall_self hR.le) (edist_ne_top _ _)
  exact ⟨u, hfix.symm⟩

/-- Gluing lemma for mild Duhamel solutions on adjacent intervals `[0, t₁]` and `[t₁, t₂]`. -/
theorem exists_glue_circleDuhamel {ε lam t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    {u₀ : CircleSobolev s ℂ}
    {u₁ : C(Set.Icc 0 t₁, CircleSobolev s ℂ)}
    (hu₁ : u₁ = circleDuhamel ε lam 0 t₁ ht₁ u₀ u₁)
    {u₂ : C(Set.Icc t₁ t₂, CircleSobolev s ℂ)}
    (hu₂ : u₂ = circleDuhamel ε lam t₁ t₂ ht₁₂ (u₁ ⟨t₁, ht₁, le_rfl⟩) u₂) :
    ∃ u : C(Set.Icc 0 t₂, CircleSobolev s ℂ),
      u = circleDuhamel ε lam 0 t₂ (ht₁.trans ht₁₂) u₀ u := by
  have hmatch : u₂ ⟨t₁, le_rfl, ht₁₂⟩ = u₁ ⟨t₁, ht₁, le_rfl⟩ := by
    have h := congrArg (fun f : C(Set.Icc t₁ t₂, CircleSobolev s ℂ) ↦ f ⟨t₁, le_rfl, ht₁₂⟩) hu₂
    simpa [circleDuhamel_apply] using h
  let u : C(Set.Icc 0 t₂, CircleSobolev s ℂ) :=
    ⟨fun t ↦ if t.val ≤ t₁ then u₁ (Set.projIcc 0 t₁ ht₁ t.val)
        else u₂ (Set.projIcc t₁ t₂ ht₁₂ t.val), by
      refine Continuous.if_le
        (u₁.continuous.comp (continuous_projIcc.comp continuous_subtypeVal))
        (u₂.continuous.comp (continuous_projIcc.comp continuous_subtypeVal))
        continuous_subtypeVal continuous_const fun t ht ↦ ?_
      have h1 : Set.projIcc 0 t₁ ht₁ t.val = ⟨t₁, ht₁, le_rfl⟩ := by ext; simp [ht]
      have h2 : Set.projIcc t₁ t₂ ht₁₂ t.val = ⟨t₁, le_rfl, ht₁₂⟩ := by ext; simp [ht]
      rw [h1, h2, hmatch]⟩
  have hu_le : ∀ τ ∈ Set.Icc 0 t₁,
      u (Set.projIcc 0 t₂ (ht₁.trans ht₁₂) τ) = u₁ (Set.projIcc 0 t₁ ht₁ τ) := fun τ hτ ↦ by
    have hmem : τ ∈ Set.Icc 0 t₂ := ⟨hτ.1, hτ.2.trans ht₁₂⟩
    have hproj : Set.projIcc 0 t₂ (ht₁.trans ht₁₂) τ = ⟨τ, hmem⟩ :=
      Set.projIcc_of_mem (ht₁.trans ht₁₂) hmem
    change (if (Set.projIcc 0 t₂ (ht₁.trans ht₁₂) τ).val ≤ t₁ then _ else _) = _
    simp only [hproj, hτ.2, ↓reduceIte]
  have hu_ge : ∀ τ ∈ Set.Icc t₁ t₂,
      u (Set.projIcc 0 t₂ (ht₁.trans ht₁₂) τ) = u₂ (Set.projIcc t₁ t₂ ht₁₂ τ) := fun τ hτ ↦ by
    have hmem : τ ∈ Set.Icc 0 t₂ := ⟨ht₁.trans hτ.1, hτ.2⟩
    have hproj : Set.projIcc 0 t₂ (ht₁.trans ht₁₂) τ = ⟨τ, hmem⟩ :=
      Set.projIcc_of_mem (ht₁.trans ht₁₂) hmem
    change (if (Set.projIcc 0 t₂ (ht₁.trans ht₁₂) τ).val ≤ t₁ then _ else _) = _
    rw [hproj]
    by_cases hle : τ ≤ t₁
    · have hτeq : τ = t₁ := le_antisymm hle hτ.1
      have h1 : Set.projIcc 0 t₁ ht₁ t₁ = ⟨t₁, ht₁, le_rfl⟩ :=
        Set.projIcc_of_mem ht₁ ⟨ht₁, le_rfl⟩
      have h2 : Set.projIcc t₁ t₂ ht₁₂ t₁ = ⟨t₁, le_rfl, ht₁₂⟩ :=
        Set.projIcc_of_mem ht₁₂ ⟨le_rfl, ht₁₂⟩
      simp only [hτeq, le_rfl, ↓reduceIte, h1, h2, hmatch]
    · simp only [hle, ↓reduceIte]
  refine ⟨u, ContinuousMap.ext fun t ↦ ?_⟩
  by_cases ht : t.val ≤ t₁
  · have h1 := congrArg (fun f : C(Set.Icc 0 t₁, CircleSobolev s ℂ) ↦ f ⟨t.val, t.property.1,
    ht⟩) hu₁
    have hproj : Set.projIcc 0 t₁ ht₁ t.val = ⟨t.val, t.property.1, ht⟩ :=
      Set.projIcc_of_mem ht₁ ⟨t.property.1, ht⟩
    change (if t.val ≤ t₁ then u₁ (Set.projIcc 0 t₁ ht₁ t.val) else _) = _
    simp only [ht, ↓reduceIte, hproj]
    rw [h1]
    simp only [circleDuhamel_apply, sub_zero]
    congr 3
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le t.property.1] at hτ
    rw [hu_le τ ⟨hτ.1, hτ.2.trans ht⟩]
  · have hgt : t₁ ≤ t.val := le_of_not_ge ht
    have h2 := congrArg (fun f : C(Set.Icc t₁ t₂, CircleSobolev s ℂ) ↦ f ⟨t.val, hgt,
      t.property.2⟩) hu₂
    have h1 := congrArg (fun f : C(Set.Icc 0 t₁, CircleSobolev s ℂ) ↦ f ⟨t₁, ht₁, le_rfl⟩) hu₁
    have hproj : Set.projIcc t₁ t₂ ht₁₂ t.val = ⟨t.val, hgt, t.property.2⟩ :=
      Set.projIcc_of_mem ht₁₂ ⟨hgt, t.property.2⟩
    change (if t.val ≤ t₁ then _ else u₂ (Set.projIcc t₁ t₂ ht₁₂ t.val)) = _
    simp only [ht, ↓reduceIte, hproj]
    rw [h2, h1]
    simp only [circleDuhamel_apply, sub_zero, map_sub, map_smul, ← circleSchrodinger_add,
      sub_add_cancel]
    have hg_cont : Continuous fun τ : ℝ ↦
        circleSchrodinger ε (-τ) (circleCubic (u (Set.projIcc 0 t₂ (ht₁.trans ht₁₂) τ))) :=
      (continuous_circleSchrodinger_uncurry ε).comp (continuous_neg.prodMk
        (continuous_circleCubic.comp (u.continuous.comp continuous_projIcc)))
    have hint1 : ∫ τ in (0 : ℝ)..t₁,
          circleSchrodinger ε (-τ) (circleCubic (u₁ (Set.projIcc 0 t₁ ht₁ τ))) =
        ∫ τ in (0 : ℝ)..t₁,
          circleSchrodinger ε (-τ) (circleCubic (u (Set.projIcc 0 t₂ (ht₁.trans ht₁₂) τ))) :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [Set.uIcc_of_le ht₁] at hτ; rw [hu_le τ hτ]
    have hint2 : ∫ τ in t₁..t.val,
          circleSchrodinger ε (-τ) (circleCubic (u₂ (Set.projIcc t₁ t₂ ht₁₂ τ))) =
        ∫ τ in t₁..t.val,
          circleSchrodinger ε (-τ) (circleCubic (u (Set.projIcc 0 t₂ (ht₁.trans ht₁₂) τ))) :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [Set.uIcc_of_le hgt] at hτ; rw [hu_ge τ ⟨hτ.1, hτ.2.trans t.property.2⟩]
    rw [hint1, hint2, sub_sub, ← smul_add, ← map_add,
      intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 t₁) (hg_cont.intervalIntegrable t₁ t.val)]

end LocalMild

/-! ### Part 5: Nontrivial Fourier-mode witnesses -/

/-- **Nontrivial witness**: on a single Fourier mode `e^{ikx}` (`CircleSobolev.single k 1`),
`circleSchrodinger ε τ` multiplies by the nontrivial oscillatory phase `e^{-i(ε/2)k²τ}` while
preserving the Sobolev norm, and `circleCubic` preserves the mode with unit amplitude. -/
theorem circleSchrodinger_and_circleCubic_single_witness (s : ℝ) [Fact (1 / 2 < s)]
    (ε τ : ℝ) (k : ℤ) :
    let e : CircleSobolev s ℂ := CircleSobolev.single k (1 : ℂ)
    (circleSchrodinger ε τ e).coeff k =
        Complex.exp (-Complex.I * ((ε / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 * (τ : ℂ)) ∧
      ‖circleSchrodinger ε τ e‖ = weight s k ∧
      (circleCubic e).coeff k = 1 := by
  intro e
  refine ⟨by simp [e], ?_, ?_⟩
  · rw [norm_circleSchrodinger]; simp [e]
  · have he_eval (x : AddCircle (2 * Real.pi)) :
        toContinuousMap (2 * Real.pi) (Fact.out : 1 / 2 < s) e x = AddCircle.fourier k x := by
      rw [toContinuousMap_apply, tsum_eq_single k]
      · simp [e]
      · intro n hn; simp [e, hn]
    have hcubic : toContinuousMap (2 * Real.pi) (Fact.out : 1 / 2 < s) (circleCubic e) =
        toContinuousMap (2 * Real.pi) (Fact.out : 1 / 2 < s) e := by
      ext x
      rw [toContinuousMap_circleCubic_apply, he_eval x, AddCircle.fourier_apply, Circle.norm_coe]
      simp
    have hcoeff := fourierCoeff_toContinuousMap (2 * Real.pi) (Fact.out : 1 / 2 < s)
      (circleCubic e) k
    rw [hcubic, fourierCoeff_toContinuousMap] at hcoeff
    simpa [e] using hcoeff.symm

end TauCeti.PDE
