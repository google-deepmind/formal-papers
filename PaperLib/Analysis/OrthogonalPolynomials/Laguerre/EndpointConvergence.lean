module

public import PaperLib.Analysis.Complex.HardySpace.Disk
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.HilbertBasis
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre
public import TauCeti.Analysis.Fourier.Hardy.DiskFunction
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic

import PaperLib.Analysis.Complex.HardySpace.PaleyWiener
import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.Hardy.Basic
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.MeasureTheory.Integral.Circle.Haar
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Szego's Uniform Bound, Endpoint Convergence, and Cayley Series for Laguerre Functions

Uniform pointwise, endpoint, and spectral-plane theory of the exponentially weighted Laguerre
functions `u ↦ Lₙ(u) e^{-u/2}` on `(0, ∞)` and their image under the Fourier-Laplace transform
and Cayley conformal map from the upper half-plane to the unit disk, under standard Lean axioms.

## Main declarations

- **Szego's bound (`namespace Polynomial`)**: `Polynomial.laguerreExpFun`,
  `Polynomial.integral_hermiteFunction_mul_shift`, `Polynomial.abs_laguerreExpFun_le_one`,
  `Polynomial.abs_aeval_laguerre_le_exp_div_two`.
- **Fourier-Laguerre expansion & endpoint convergence (`namespace Polynomial`)**:
  `Polynomial.hasDerivAt_laguerreExpFun_sub`, `Polynomial.laguerreExpCoeff`,
  `Polynomial.tsum_norm_laguerreExpCoeff_sq`, `Polynomial.laguerreExpPartialSum`,
  `Polynomial.integral_norm_sub_laguerreExpPartialSum_sq`,
  `Polynomial.tendsto_eLpNorm_sub_laguerreExpPartialSum`,
  `Polynomial.tendsto_laguerreExpCoeff_zero_of_integrableOn`,
  `Polynomial.sum_laguerreExpCoeff_add_half_eq`, `Polynomial.tendsto_sum_laguerreExpCoeff_zero`.
- **Cayley map, remainder bounds & Hardy space (`namespace Complex`)**:
  `Complex.cayleyUpperToDisk`, `Complex.cayleyDiskToUpper`,
  `Complex.integral_laguerreExpFun_mul_exp`, `Complex.integral_mul_exp_eq_cayley_tsum`,
  `Complex.norm_integral_mul_exp_sub_partialSum_le`,
  `Complex.integral_real_norm_sub_partialSum_sq`, `Complex.eLpNorm_real_sub_partialSum_eq`,
  `Complex.sppsHardyElement`, `Complex.diskFunction_sppsHardyElement`, `Complex.hardySpaceDiskExt`,
  `Complex.isInUnitDiskHardy_hardySpaceDiskExt`, `Complex.unitDiskHardyNormSq_hardySpaceDiskExt`.

## References

* Vladislav V. Kravchenko, *Spectral parameter power series for Zakharov-Shabat direct and
  inverse scattering problems*, arXiv:2505.02169 (2025) (source licensed under CC BY 4.0).
-/

public section

open PaperLib.Polynomial

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal FourierTransform InnerProductSpace

namespace Polynomial

/-- The real exponentially weighted Laguerre basis function `u ↦ Lₙ(u) e^{-u/2}` on `ℝ`. -/
noncomputable def laguerreExpFun (n : ℕ) (u : ℝ) : ℝ := aeval u (laguerre n) * Real.exp (-u / 2)

theorem laguerreExpFun_def :
    laguerreExpFun = fun n u ↦ aeval u (laguerre n) * Real.exp (-u / 2) := by rfl

theorem laguerreExpFun_apply (n : ℕ) (u : ℝ) :
    laguerreExpFun n u = aeval u (laguerre n) * Real.exp (-u / 2) := by rfl

@[simp] theorem laguerreExpFun_zero_right (n : ℕ) : laguerreExpFun n 0 = 1 := by
  simp [laguerreExpFun_apply]

@[simp] theorem laguerreExpFun_zero_left (u : ℝ) : laguerreExpFun 0 u = Real.exp (-u / 2) := by
  simp [laguerreExpFun_apply]

/-- Relation between `orthonormalLaguerrePoly 1 1 n` and `laguerre n`. -/
theorem eval_orthonormalLaguerrePoly_one_one (n : ℕ) (u : ℝ) :
    (orthonormalLaguerrePoly 1 1 n).eval u = (-1 : ℝ) ^ n * aeval u (laguerre n) := by
  rw [orthonormalLaguerrePoly_def, add_sub_cancel_right, Ring.choose_natCast,
    Nat.choose_self, Nat.cast_one, Real.sqrt_one, div_one, sub_self, genLaguerre_zero_param,
    map_one, one_mul, comp_X, eval_mul, eval_C, eval_map, aeval_def]

@[continuity, fun_prop]
theorem continuous_laguerreExpFun (n : ℕ) : Continuous (laguerreExpFun n) :=
  laguerreExpFun_def ▸ ((by simpa only [aeval_def, ← eval_map] using
    ((laguerre n).map (algebraMap ℚ ℝ)).continuous :
      Continuous (fun u : ℝ ↦ aeval u (laguerre n))).mul (by fun_prop))

private lemma integrable_hermite_sq (n : ℕ) :
    Integrable (fun y : ℝ ↦ TauCeti.hermiteFunction n y ^ 2) volume := by
  simpa only [Real.norm_eq_abs, sq_abs] using (memLp_two_iff_integrable_sq_norm
    (TauCeti.continuous_hermiteFunction n).aestronglyMeasurable).mp
    (TauCeti.memLp_two_hermiteFunction n)

private lemma integrable_hermite_shift (m k : ℕ) (b : ℝ) :
    Integrable (fun y : ℝ ↦ TauCeti.hermiteFunction m y * TauCeti.hermiteFunction k (y + b))
      volume := by
  refine (((integrable_hermite_sq m).add ((integrable_hermite_sq k).comp_add_right b)).div_const
    2).mono' (((TauCeti.continuous_hermiteFunction m).mul
      ((TauCeti.continuous_hermiteFunction k).comp (by fun_prop))).aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_le]; constructor <;>
    nlinarith [sq_nonneg (TauCeti.hermiteFunction m y - TauCeti.hermiteFunction k (y + b)),
      sq_nonneg (TauCeti.hermiteFunction m y + TauCeti.hermiteFunction k (y + b))]

private lemma integrable_deriv_hermite_shift (m k : ℕ) (b : ℝ) :
    Integrable (fun y : ℝ ↦ deriv (TauCeti.hermiteFunction m) y *
      TauCeti.hermiteFunction k (y + b)) volume :=
  (((integrable_hermite_shift (m - 1) k b).const_mul (Real.sqrt ((m : ℝ) / 2))).sub
    ((integrable_hermite_shift (m + 1) k b).const_mul (Real.sqrt (((m : ℝ) + 1) / 2)))).congr
    (Eventually.of_forall fun y ↦ by simp only [Pi.sub_apply, TauCeti.deriv_hermiteFunction]; ring)

private lemma integral_deriv_hermite_add_eq_zero (m k : ℕ) (b : ℝ) :
    (∫ y : ℝ, (deriv (TauCeti.hermiteFunction m) y * TauCeti.hermiteFunction k (y + b) +
      TauCeti.hermiteFunction m y * deriv (TauCeti.hermiteFunction k) (y + b))) = 0 := by
  have hd : ∀ y : ℝ, HasDerivAt
      (fun t ↦ TauCeti.hermiteFunction m t * TauCeti.hermiteFunction k (t + b))
      (deriv (TauCeti.hermiteFunction m) y * TauCeti.hermiteFunction k (y + b) +
        TauCeti.hermiteFunction m y * deriv (TauCeti.hermiteFunction k) (y + b)) y := fun y ↦
    (TauCeti.deriv_hermiteFunction m y ▸ TauCeti.hasDerivAt_hermiteFunction m y).mul (by
      rw [TauCeti.deriv_hermiteFunction]; simpa [Function.comp_def] using HasDerivAt.comp y
        (TauCeti.hasDerivAt_hermiteFunction k (y + b)) ((hasDerivAt_id y).add_const b))
  have hH' : Integrable (fun y : ℝ ↦
      deriv (TauCeti.hermiteFunction m) y * TauCeti.hermiteFunction k (y + b) +
      TauCeti.hermiteFunction m y * deriv (TauCeti.hermiteFunction k) (y + b)) volume :=
    ((integrable_deriv_hermite_shift m k b).add
      ((integrable_deriv_hermite_shift k m (-b)).comp_add_right b)).congr
      (Eventually.of_forall fun y ↦ by dsimp only [Pi.add_apply]; rw [add_neg_cancel_right]; ring)
  simpa using MeasureTheory.integral_of_hasDerivAt_of_tendsto hd hH'
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0) (fun x _ ↦ hd x)
      hH'.integrableOn (integrable_hermite_shift m k b).integrableOn)
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun x _ ↦ hd x)
      hH'.integrableOn (integrable_hermite_shift m k b).integrableOn)

private lemma integral_hermite_lin_zero (m₀ k₀ m₁ k₁ m₂ k₂ m₃ k₃ : ℕ) (c₁ c₂ c₃ b : ℝ)
    (heq : ∀ y : ℝ, -(c₁ * (TauCeti.hermiteFunction m₁ y * TauCeti.hermiteFunction k₁ (y + b)) +
      c₂ * (TauCeti.hermiteFunction m₂ y * TauCeti.hermiteFunction k₂ (y + b)) +
      c₃ * (TauCeti.hermiteFunction m₃ y * TauCeti.hermiteFunction k₃ (y + b))) =
      deriv (TauCeti.hermiteFunction m₀) y * TauCeti.hermiteFunction k₀ (y + b) +
      TauCeti.hermiteFunction m₀ y * deriv (TauCeti.hermiteFunction k₀) (y + b)) :
    c₁ * (∫ y, TauCeti.hermiteFunction m₁ y * TauCeti.hermiteFunction k₁ (y + b)) +
      c₂ * (∫ y, TauCeti.hermiteFunction m₂ y * TauCeti.hermiteFunction k₂ (y + b)) +
      c₃ * (∫ y, TauCeti.hermiteFunction m₃ y * TauCeti.hermiteFunction k₃ (y + b)) = 0 := by
  have h₁ := (integrable_hermite_shift m₁ k₁ b).const_mul c₁
  have h₂ := (integrable_hermite_shift m₂ k₂ b).const_mul c₂
  have h₃ := (integrable_hermite_shift m₃ k₃ b).const_mul c₃
  have h12 : Integrable (fun y ↦
      c₁ * (TauCeti.hermiteFunction m₁ y * TauCeti.hermiteFunction k₁ (y + b)) +
      c₂ * (TauCeti.hermiteFunction m₂ y * TauCeti.hermiteFunction k₂ (y + b))) volume := h₁.add h₂
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add h₁ h₂,
    ← integral_add h12 h₃, ← neg_eq_zero, ← integral_neg]
  exact (integral_congr_ae (Eventually.of_forall heq)).trans
    (integral_deriv_hermite_add_eq_zero m₀ k₀ b)

/-- **Feldheim-Wigner overlap identity** for orthonormal Hermite functions. -/
theorem integral_hermiteFunction_mul_shift (n : ℕ) (b : ℝ) :
    (∫ y : ℝ, TauCeti.hermiteFunction n y * TauCeti.hermiteFunction n (y + b)) =
      laguerreExpFun n (b ^ 2 / 2) := by
  let F : ℕ → ℝ := fun m ↦ ∫ y : ℝ, TauCeti.hermiteFunction m y * TauCeti.hermiteFunction m (y + b)
  let D : ℕ → ℝ := fun m ↦ Real.sqrt (2 * ((m : ℝ) + 1)) *
    ∫ y : ℝ, TauCeti.hermiteFunction m y * TauCeti.hermiteFunction (m + 1) (y + b)
  have hF_step (m : ℕ) : 2 * ((m : ℝ) + 1) * F (m + 1) = 2 * ((m : ℝ) + 1) * F m - b * D m := by
    let c : ℝ := Real.sqrt (2 * ((m : ℝ) + 1))
    have hc2 : c * c = 2 * ((m : ℝ) + 1) := Real.mul_self_sqrt (by positivity)
    have h0 := congrArg (c * ·) (integral_hermite_lin_zero m (m + 1) (m + 1) (m + 1) m m m (m + 1)
      c (-c) b b fun y ↦ by
        have hu := TauCeti.mul_sub_deriv_hermiteFunction m y
        have hd := TauCeti.mul_add_deriv_hermiteFunction (m + 1) (y + b)
        simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right] at hd
        dsimp only [c] at hu ⊢
        linear_combination TauCeti.hermiteFunction (m + 1) (y + b) * hu -
          TauCeti.hermiteFunction m y * hd)
    dsimp only [F, D, c] at h0 ⊢
    rw [mul_zero, mul_add, mul_add, ← mul_assoc, hc2, ← mul_assoc c (-c),
      show c * -c = -(2 * ((m : ℝ) + 1)) by linarith, mul_left_comm c b] at h0
    linarith
  have hD_step (m : ℕ) : D m = b * F m + Real.sqrt (2 * (m : ℝ)) *
      ∫ y : ℝ, TauCeti.hermiteFunction (m - 1) y * TauCeti.hermiteFunction m (y + b) := by
    have h0 := integral_hermite_lin_zero m m m (m + 1) m m (m - 1) m
      (Real.sqrt (2 * ((m : ℝ) + 1))) (-b) (-Real.sqrt (2 * (m : ℝ))) b fun y ↦ by
        linear_combination
          TauCeti.hermiteFunction m y * TauCeti.mul_sub_deriv_hermiteFunction m (y + b) -
          TauCeti.hermiteFunction m (y + b) * TauCeti.mul_add_deriv_hermiteFunction m y
    dsimp only [D, F]; linarith
  have hF0 : F 0 = laguerreExpFun 0 (b ^ 2 / 2) := by
    have hpt : (fun y : ℝ ↦ TauCeti.hermiteFunction 0 y * TauCeti.hermiteFunction 0 (y + b)) =
        fun y : ℝ ↦ Real.exp (-(b ^ 2 / 2) / 2) *
          (TauCeti.hermiteFunction 0 (y + b / 2) * TauCeti.hermiteFunction 0 (y + b / 2)) := by
      ext y; simp only [TauCeti.hermiteFunction_zero]
      rw [div_mul_div_comm, div_mul_div_comm, mul_div_assoc']
      congr 1; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    dsimp only [F]; rw [hpt, integral_const_mul, MeasureTheory.integral_add_right_eq_self
      (fun z : ℝ ↦ TauCeti.hermiteFunction 0 z * TauCeti.hermiteFunction 0 z) (b / 2),
      TauCeti.integral_hermiteFunction_zero_mul_self, mul_one, laguerreExpFun_zero_left]
  have hF1 : F 1 = laguerreExpFun 1 (b ^ 2 / 2) := by
    have hs0 := hF_step 0; have hd0 := hD_step 0
    simp only [Nat.cast_zero, zero_add, mul_one, mul_zero, Real.sqrt_zero, zero_mul, add_zero]
      at hs0 hd0
    rw [hd0] at hs0; rw [show F 1 = (1 - b ^ 2 / 2) * F 0 by linarith, hF0,
      laguerreExpFun_zero_left, laguerreExpFun_apply, aeval_laguerre_one]
  suffices hpair : ∀ m : ℕ, F m = laguerreExpFun m (b ^ 2 / 2) ∧
      F (m + 1) = laguerreExpFun (m + 1) (b ^ 2 / 2) from (hpair n).1
  intro m; induction m with
  | zero => exact ⟨hF0, hF1⟩
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have hs1 : 2 * ((m : ℝ) + 2) * F (m + 2) = 2 * ((m : ℝ) + 2) * F (m + 1) - b * D (m + 1) := by
      have h := hF_step (m + 1)
      rwa [show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 by push_cast; ring] at h
    have hd1 : D (m + 1) = b * F (m + 1) + D m := by
      simpa only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right] using hD_step (m + 1)
    have hrec_F : 2 * ((m : ℝ) + 2) * F (m + 2) =
        (4 * (m : ℝ) + 6 - b ^ 2) * F (m + 1) - 2 * ((m : ℝ) + 1) * F m := by
      linear_combination hs1 - b * hd1 - hF_step m
    have hrec_LE : ((m : ℝ) + 2) * laguerreExpFun (m + 2) (b ^ 2 / 2) =
        (2 * (m : ℝ) + 3 - b ^ 2 / 2) * laguerreExpFun (m + 1) (b ^ 2 / 2) -
          ((m : ℝ) + 1) * laguerreExpFun m (b ^ 2 / 2) := by
      simp only [laguerreExpFun_apply]
      linear_combination Real.exp (-(b ^ 2 / 2) / 2) * aeval_laguerre_mul_add_two m (b ^ 2 / 2)
    rw [ih.1, ih.2] at hrec_F; nlinarith [show (0 : ℝ) < (m : ℝ) + 2 by positivity]

/-- **Szego's uniform bound**: `|laguerreExpFun n u| ≤ 1` for `0 ≤ u`. -/
theorem abs_laguerreExpFun_le_one (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : |laguerreExpFun n u| ≤ 1 := by
  set b : ℝ := Real.sqrt (2 * u)
  rw [← show b ^ 2 / 2 = u by rw [Real.sq_sqrt (by positivity)]; ring,
    ← integral_hermiteFunction_mul_shift n b]
  refine abs_integral_le_integral_abs.trans ((integral_mono (integrable_hermite_shift n n b).abs
    (((integrable_hermite_sq n).add ((integrable_hermite_sq n).comp_add_right b)).div_const 2)
    fun y ↦ ?_).trans_eq ?_)
  · simp only [Pi.add_apply, abs_mul]; nlinarith [sq_nonneg (|TauCeti.hermiteFunction n y| -
      |TauCeti.hermiteFunction n (y + b)|), sq_abs (TauCeti.hermiteFunction n y),
      sq_abs (TauCeti.hermiteFunction n (y + b))]
  · dsimp only [Pi.add_apply]; rw [integral_div, integral_add (integrable_hermite_sq n)
      ((integrable_hermite_sq n).comp_add_right b),
      MeasureTheory.integral_add_right_eq_self (fun z : ℝ ↦ TauCeti.hermiteFunction n z ^ 2) b]
    have hn1 := TauCeti.integral_hermiteFunction_mul_hermiteFunction n n
    simp only [↓reduceIte] at hn1; simp only [sq, hn1]; norm_num

/-- Szego's exponential growth bound `|Lₙ(u)| ≤ e^{u/2}` for `0 ≤ u`. -/
private theorem abs_aeval_laguerre_le_exp_div_two (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |aeval u (laguerre n)| ≤ Real.exp (u / 2) := by
  have h := abs_laguerreExpFun_le_one n hu
  rw [laguerreExpFun_apply, abs_mul, abs_of_pos (Real.exp_pos _)] at h
  have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (u / 2)).le
  rwa [mul_assoc, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul

/-- Derivative-difference identity for `laguerreExpFun n - laguerreExpFun (n + 1)`. -/
theorem hasDerivAt_laguerreExpFun_sub (n : ℕ) (u : ℝ) :
    HasDerivAt (fun t ↦ laguerreExpFun n t - laguerreExpFun (n + 1) t)
      ((laguerreExpFun n u + laguerreExpFun (n + 1) u) / 2) u := by
  set P₀ : ℝ[X] := (laguerre n).map (algebraMap ℚ ℝ)
  set P₁ : ℝ[X] := (laguerre (n + 1)).map (algebraMap ℚ ℝ)
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / 2)) ((-1 / 2) * Real.exp (-u / 2)) u := by
    simpa [div_eq_mul_inv, mul_comm] using (((hasDerivAt_id u).neg).div_const (2 : ℝ)).exp
  refine (((P₀ - P₁).hasDerivAt u).mul hd).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    simp only [Pi.mul_apply, laguerreExpFun_apply, P₀, P₁, eval_sub, eval_map, aeval_def]; ring)
    |>.congr_deriv ?_
  rw [show (P₀ - P₁).derivative = P₀ by
    dsimp only [P₀, P₁]; rw [derivative_sub, derivative_map_laguerre_succ]; abel]
  simp only [laguerreExpFun_apply, P₀, P₁, eval_sub, eval_map, aeval_def]; ring

private lemma hasDerivAt_neg_laguerreExpFun_succ (N : ℕ) (u : ℝ) :
    HasDerivAt (fun t ↦ -laguerreExpFun (N + 1) t)
      ((∑ n ∈ range (N + 1), laguerreExpFun n u) + laguerreExpFun (N + 1) u / 2) u := by
  induction N with
  | zero =>
    refine ((hasDerivAt_laguerreExpFun_sub 0 u).sub (by
      simpa [laguerreExpFun_def, div_eq_mul_inv, mul_comm] using
        (((hasDerivAt_id u).neg).div_const (2 : ℝ)).exp :
        HasDerivAt (laguerreExpFun 0) ((-1 / 2) * laguerreExpFun 0 u) u)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp only [Pi.sub_apply]; ring) |>.congr_deriv ?_
    rw [Finset.range_one, Finset.sum_singleton]; ring
  | succ N ih =>
    refine (ih.add (hasDerivAt_laguerreExpFun_sub (N + 1) u)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp only [Pi.add_apply]; ring) |>.congr_deriv ?_
    rw [Finset.sum_range_succ (f := fun n ↦ laguerreExpFun n u) (n := N + 1)]; ring

/-- The `n`-th Fourier-Laguerre coefficient of `f : ℝ → ℂ` on `(0, ∞)`. -/
noncomputable def laguerreExpCoeff (f : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), f u * (laguerreExpFun n u : ℂ)

theorem laguerreExpCoeff_def :
    laguerreExpCoeff = fun f n ↦ ∫ u in Ioi (0 : ℝ), f u * (laguerreExpFun n u : ℂ) := by rfl

theorem laguerreExpCoeff_apply (f : ℝ → ℂ) (n : ℕ) :
    laguerreExpCoeff f n = ∫ u in Ioi (0 : ℝ), f u * (laguerreExpFun n u : ℂ) := by rfl

@[simp] theorem laguerreExpCoeff_zero (n : ℕ) : laguerreExpCoeff (0 : ℝ → ℂ) n = 0 := by
  simp [laguerreExpCoeff_apply]

@[simp] theorem laguerreExpCoeff_smul (c : ℂ) (f : ℝ → ℂ) (n : ℕ) :
    laguerreExpCoeff (c • f) n = c * laguerreExpCoeff f n := by
  simp only [laguerreExpCoeff_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← integral_const_mul]

@[simp] theorem laguerreExpCoeff_neg (f : ℝ → ℂ) (n : ℕ) :
    laguerreExpCoeff (-f) n = -laguerreExpCoeff f n := by
  simp only [laguerreExpCoeff_apply, Pi.neg_apply, neg_mul, integral_neg]

theorem laguerreExpCoeff_star (f : ℝ → ℂ) (n : ℕ) :
    laguerreExpCoeff (fun u ↦ star (f u)) n = star (laguerreExpCoeff f n) := by
  rw [laguerreExpCoeff_apply, laguerreExpCoeff_apply, RCLike.star_def, ← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by simp)

private lemma gammaWeight_one_one (u : ℝ) :
    (1 : ℝ) ^ (1 : ℝ) / Real.Gamma 1 * u ^ ((1 : ℝ) - 1) * Real.exp (-((1 : ℝ) * u)) =
      Real.exp (-u) := by simp [Real.Gamma_one]

/-- Integrability of `laguerreExpFun n` on `(0, ∞)`. -/
theorem integrableOn_laguerreExpFun (n : ℕ) :
    IntegrableOn (laguerreExpFun n) (Ioi (0 : ℝ)) volume := by
  have hint := (TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi
    zero_lt_one zero_lt_one _).mp (integrable_cexp_neg_mul_orthonormalLaguerrePoly
    zero_lt_one zero_lt_one (s := (-1 / 2 : ℂ)) (by norm_num) n)
  refine hint.norm.mono' (continuous_laguerreExpFun n).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [gammaWeight_one_one, norm_smul, norm_mul, Complex.norm_exp, Complex.norm_real,
    eval_orthonormalLaguerrePoly_one_one, laguerreExpFun_apply, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _), Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    show (-(-1 / 2 : ℂ) * (u : ℂ)).re = u / 2 by simp; ring]
  exact le_of_eq (by
    rw [show Real.exp (-u / 2) = Real.exp (-u) * Real.exp (u / 2) by
      rw [← Real.exp_add]; congr 1; ring]; ring)

/-- Square-integrability of `laguerreExpFun n` on `(0, ∞)`. -/
theorem memLp_laguerreExpFun (n : ℕ) :
    MemLp (laguerreExpFun n) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_laguerreExpFun n).aestronglyMeasurable]
  refine (integrableOn_laguerreExpFun n).norm.mono'
    ((continuous_laguerreExpFun n).norm.pow 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  nlinarith [abs_laguerreExpFun_le_one n hu.le, abs_nonneg (laguerreExpFun n u)]

private lemma memLp_complex_laguerreExpFun (n : ℕ) :
    MemLp (fun u : ℝ ↦ (laguerreExpFun n u : ℂ)) 2 (volume.restrict (Ioi (0 : ℝ))) :=
  Complex.ofRealCLM.comp_memLp' (memLp_laguerreExpFun n)

private lemma integrableOn_mul_laguerreExpFun {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) (n : ℕ) :
    IntegrableOn (fun u : ℝ ↦ f u * (laguerreExpFun n u : ℂ)) (Ioi (0 : ℝ)) volume :=
  hf.integrable_mul (memLp_complex_laguerreExpFun n)

theorem laguerreExpCoeff_add {f g : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ))))
    (hg : MemLp g 2 (volume.restrict (Ioi (0 : ℝ)))) (n : ℕ) :
    laguerreExpCoeff (f + g) n = laguerreExpCoeff f n + laguerreExpCoeff g n := by
  simp only [laguerreExpCoeff_apply, Pi.add_apply, add_mul]
  exact integral_add (integrableOn_mul_laguerreExpFun hf n) (integrableOn_mul_laguerreExpFun hg n)

theorem laguerreExpCoeff_sub {f g : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ))))
    (hg : MemLp g 2 (volume.restrict (Ioi (0 : ℝ)))) (n : ℕ) :
    laguerreExpCoeff (f - g) n = laguerreExpCoeff f n - laguerreExpCoeff g n := by
  simp only [laguerreExpCoeff_apply, Pi.sub_apply, sub_mul]
  exact integral_sub (integrableOn_mul_laguerreExpFun hf n) (integrableOn_mul_laguerreExpFun hg n)

/-- Orthonormality of `laguerreExpFun` on `(0, ∞)`. -/
theorem laguerreExpCoeff_laguerreExpFun (m n : ℕ) :
    laguerreExpCoeff (fun u ↦ (laguerreExpFun m u : ℂ)) n = if m = n then 1 else 0 := by
  have horth := integral_orthonormalLaguerrePoly_mul_gammaMeasure zero_lt_one zero_lt_one m n
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi zero_lt_one zero_lt_one,
    show (∫ x in Ioi (0 : ℝ),
        ((1 : ℝ) ^ (1 : ℝ) / Real.Gamma 1 * x ^ ((1 : ℝ) - 1) * Real.exp (-((1 : ℝ) * x))) •
          ((orthonormalLaguerrePoly 1 1 m).eval x * (orthonormalLaguerrePoly 1 1 n).eval x)) =
      ((-1 : ℝ) ^ m * (-1 : ℝ) ^ n) *
        ∫ u in Ioi (0 : ℝ), laguerreExpFun m u * laguerreExpFun n u by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [gammaWeight_one_one, smul_eq_mul, eval_orthonormalLaguerrePoly_one_one,
        eval_orthonormalLaguerrePoly_one_one, laguerreExpFun_apply, laguerreExpFun_apply,
        show Real.exp (-u) = Real.exp (-u / 2) * Real.exp (-u / 2) by
          rw [← Real.exp_add]; congr 1; ring]; ring] at horth
  have hreal : (∫ u in Ioi (0 : ℝ), laguerreExpFun m u * laguerreExpFun n u) =
      if m = n then 1 else 0 := by
    split_ifs at horth ⊢ with hmn
    · subst hmn; rwa [← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_mul] at horth
    · exact (mul_eq_zero.mp horth).resolve_left
        (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
  rw [laguerreExpCoeff_apply]; simp_rw [← Complex.ofReal_mul]
  rw [integral_complex_ofReal, hreal]; split_ifs <;> simp

private lemma exp_neg_mul_norm_sq (z : ℂ) (u : ℝ) :
    Real.exp (-u) * ‖z * (Real.exp (u / 2) : ℂ)‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
    ← Real.exp_natCast_mul, show Real.exp (-u) * (‖z‖ ^ 2 * Real.exp ((2 : ℕ) * (u / 2))) =
      (Real.exp (-u) * Real.exp ((2 : ℕ) * (u / 2))) * ‖z‖ ^ 2 by ring, ← Real.exp_add,
    show -u + (2 : ℕ) * (u / 2) = 0 by push_cast; ring, Real.exp_zero, one_mul]

private lemma memLp_mul_exp_div_two_gammaMeasure {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) :
    MemLp (fun u : ℝ ↦ f u * (Real.exp (u / 2) : ℂ)) 2 (gammaMeasure 1 1) := by
  have hac : gammaMeasure 1 1 ≪ volume.restrict (Ioi (0 : ℝ)) :=
    TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi 1 1 ▸
      withDensity_absolutelyContinuous _ _
  have hm : AEStronglyMeasurable (fun u : ℝ ↦ f u * (Real.exp (u / 2) : ℂ)) (gammaMeasure 1 1) :=
    (hf.aestronglyMeasurable.mono_ac hac).mul (Continuous.aestronglyMeasurable (by fun_prop))
  rw [memLp_two_iff_integrable_sq_norm hm,
    TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi zero_lt_one zero_lt_one]
  exact IntegrableOn.congr_fun ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
    (fun u _ ↦ by rw [gammaWeight_one_one, smul_eq_mul, exp_neg_mul_norm_sq]) measurableSet_Ioi

private lemma repr_laguerreHilbertBasis_eq_coeff {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) (n : ℕ) :
    (laguerreHilbertBasis ℂ zero_lt_one zero_lt_one).repr
        ((memLp_mul_exp_div_two_gammaMeasure hf).toLp
          (fun u ↦ f u * (Real.exp (u / 2) : ℂ))) n = (-1 : ℂ) ^ n * laguerreExpCoeff f n := by
  set hb := laguerreHilbertBasis ℂ zero_lt_one zero_lt_one
  set hg := memLp_mul_exp_div_two_gammaMeasure hf
  rw [hb.repr_apply_apply, L2.inner_def,
    show (∫ u, inner ℂ (hb n u) (hg.toLp _ u) ∂gammaMeasure 1 1) =
        ∫ u, (((orthonormalLaguerrePoly 1 1 n).eval u : ℝ) : ℂ) *
          (f u * (Real.exp (u / 2) : ℂ)) ∂gammaMeasure 1 1 by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_laguerreHilbertBasis ℂ zero_lt_one zero_lt_one n, hg.coeFn_toLp]
        with u hu1 hu2; rw [hu1, hu2]; simp [RCLike.inner_apply, mul_comm],
    TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi zero_lt_one zero_lt_one,
    laguerreExpCoeff_apply, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [gammaWeight_one_one, Complex.real_smul, eval_orthonormalLaguerrePoly_one_one,
    laguerreExpFun_apply]
  have hexpC : (Real.exp (-u) : ℂ) * (Real.exp (u / 2) : ℂ) = (Real.exp (-u / 2) : ℂ) := by
    exact_mod_cast (by rw [← Real.exp_add]; congr 1; ring :
      Real.exp (-u) * Real.exp (u / 2) = Real.exp (-u / 2))
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_mul]
  linear_combination (-1 : ℂ) ^ n * f u * (aeval u (laguerre n) : ℂ) * hexpC

/-- **Bessel/Parseval summability** for Fourier-Laguerre coefficients on `L²(0, ∞)`. -/
theorem summable_norm_laguerreExpCoeff_sq {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) :
    Summable (fun n : ℕ ↦ ‖laguerreExpCoeff f n‖ ^ 2) := by
  set hb := laguerreHilbertBasis ℂ zero_lt_one zero_lt_one
  set G := (memLp_mul_exp_div_two_gammaMeasure hf).toLp (fun u ↦ f u * (Real.exp (u / 2) : ℂ))
  have hmem : Summable (fun n : ℕ ↦ ‖(hb.repr G) n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (hb.repr G)).summable (by norm_num)
  exact hmem.congr fun n ↦ by
    rw [repr_laguerreHilbertBasis_eq_coeff hf n, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]

/-- **Parseval identity** for Fourier-Laguerre coefficients on `L²(0, ∞)`. -/
theorem tsum_norm_laguerreExpCoeff_sq {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) :
    (∑' n : ℕ, ‖laguerreExpCoeff f n‖ ^ 2) = ∫ u in Ioi (0 : ℝ), ‖f u‖ ^ 2 := by
  set hb := laguerreHilbertBasis ℂ zero_lt_one zero_lt_one
  set hg := memLp_mul_exp_div_two_gammaMeasure hf
  set G := hg.toLp (fun u ↦ f u * (Real.exp (u / 2) : ℂ))
  have hnorm_G : ‖G‖ ^ 2 = ∫ u in Ioi (0 : ℝ), ‖f u‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq G, integral_congr_ae (hg.coeFn_toLp.mono fun _ hu ↦
      congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hu),
      TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi zero_lt_one zero_lt_one]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      rw [gammaWeight_one_one, smul_eq_mul, exp_neg_mul_norm_sq]
  have hnorm_repr : ‖hb.repr G‖ ^ 2 = ∑' n : ℕ, ‖hb.repr G n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (hb.repr G)
  rw [LinearIsometryEquiv.norm_map, hnorm_G] at hnorm_repr
  rw [hnorm_repr]; exact tsum_congr fun n ↦ by
    rw [repr_laguerreHilbertBasis_eq_coeff hf n, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]

/-- The `N`-th Fourier-Laguerre partial sum `∑_{n=0}^{N-1} cₙ(f) Lₙ(u) e^{-u/2}`. -/
noncomputable def laguerreExpPartialSum (f : ℝ → ℂ) (N : ℕ) (u : ℝ) : ℂ :=
  ∑ n ∈ range N, laguerreExpCoeff f n * (laguerreExpFun n u : ℂ)

theorem laguerreExpPartialSum_def :
    laguerreExpPartialSum =
      fun f N u ↦ ∑ n ∈ range N, laguerreExpCoeff f n * (laguerreExpFun n u : ℂ) := by rfl

theorem laguerreExpPartialSum_apply (f : ℝ → ℂ) (N : ℕ) (u : ℝ) :
    laguerreExpPartialSum f N u =
      ∑ n ∈ range N, laguerreExpCoeff f n * (laguerreExpFun n u : ℂ) := by rfl

@[simp] theorem laguerreExpPartialSum_zero (f : ℝ → ℂ) (u : ℝ) :
    laguerreExpPartialSum f 0 u = 0 := by simp [laguerreExpPartialSum_apply]

theorem laguerreExpPartialSum_succ (f : ℝ → ℂ) (N : ℕ) (u : ℝ) :
    laguerreExpPartialSum f (N + 1) u =
      laguerreExpPartialSum f N u + laguerreExpCoeff f N * (laguerreExpFun N u : ℂ) := by
  simp [laguerreExpPartialSum_apply, Finset.sum_range_succ]

theorem memLp_laguerreExpPartialSum (f : ℝ → ℂ) (N : ℕ) :
    MemLp (laguerreExpPartialSum f N) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  induction N with
  | zero =>
    exact MemLp.zero.ae_eq (Eventually.of_forall fun u ↦ (laguerreExpPartialSum_zero f u).symm)
  | succ N ih =>
    exact (ih.add ((memLp_complex_laguerreExpFun N).const_mul (laguerreExpCoeff f N))).ae_eq
      (Eventually.of_forall fun u ↦ (laguerreExpPartialSum_succ f N u).symm)

theorem integrableOn_laguerreExpPartialSum (f : ℝ → ℂ) (N : ℕ) :
    IntegrableOn (laguerreExpPartialSum f N) (Ioi (0 : ℝ)) volume := by
  rw [laguerreExpPartialSum_def]
  exact integrable_finsetSum (range N) fun n _ ↦
    (Complex.ofRealCLM.integrable_comp (integrableOn_laguerreExpFun n)).const_mul _

private lemma laguerreExpCoeff_sub_partialSum {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) (N m : ℕ) :
    laguerreExpCoeff (f - laguerreExpPartialSum f N) m =
      if m < N then 0 else laguerreExpCoeff f m := by
  rw [laguerreExpCoeff_sub hf (memLp_laguerreExpPartialSum f N) m]
  have hps : laguerreExpCoeff (laguerreExpPartialSum f N) m =
      ∑ n ∈ range N, laguerreExpCoeff f n *
        laguerreExpCoeff (fun u ↦ (laguerreExpFun n u : ℂ)) m := by
    rw [laguerreExpCoeff_apply, laguerreExpPartialSum_def]; simp only [sum_mul, mul_assoc]
    rw [integral_finsetSum (range N) fun n _ ↦
      (integrableOn_mul_laguerreExpFun (memLp_complex_laguerreExpFun n) m).const_mul _]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [integral_const_mul, ← laguerreExpCoeff_apply]
  rw [hps]; simp_rw [laguerreExpCoeff_laguerreExpFun]; split_ifs with hm
  · rw [Finset.sum_eq_single m (fun n _ hnm ↦ by simp [hnm])
      (fun hm_not ↦ absurd (Finset.mem_range.mpr hm) hm_not)]; simp
  · rw [Finset.sum_eq_zero fun n hn ↦ by
      have hnm : n ≠ m := fun h ↦ hm (h ▸ Finset.mem_range.mp hn); simp [hnm]]; simp

/-- **Tail Parseval identity** for Fourier-Laguerre partial sums on `(0, ∞)`. -/
theorem integral_norm_sub_laguerreExpPartialSum_sq {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) (N : ℕ) :
    (∫ u in Ioi (0 : ℝ), ‖f u - laguerreExpPartialSum f N u‖ ^ 2) =
      ∑' k : ℕ, ‖laguerreExpCoeff f (N + k)‖ ^ 2 := by
  have hsub_mem := hf.sub (memLp_laguerreExpPartialSum f N)
  have htsum := (tsum_norm_laguerreExpCoeff_sq hsub_mem).symm; simp only [Pi.sub_apply] at htsum
  rw [htsum, ← (summable_norm_laguerreExpCoeff_sq hsub_mem).sum_add_tsum_nat_add N,
    Finset.sum_eq_zero fun n hn ↦ by
      rw [laguerreExpCoeff_sub_partialSum hf N n, ite_eq_left_iff.mpr fun h ↦
        absurd (Finset.mem_range.mp hn) h, norm_zero, sq, mul_zero], zero_add]
  exact tsum_congr fun k ↦ by
    rw [show k + N = N + k by omega, laguerreExpCoeff_sub_partialSum hf N (N + k),
      ite_eq_right_iff.mpr fun h ↦ by omega]

/-- `L²(0, ∞)` convergence of Fourier-Laguerre partial sums. -/
theorem tendsto_eLpNorm_sub_laguerreExpPartialSum {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) :
    Tendsto (fun N : ℕ ↦ eLpNorm (f - laguerreExpPartialSum f N) 2
      (volume.restrict (Ioi (0 : ℝ)))) atTop (nhds 0) := by
  have htail : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, ‖laguerreExpCoeff f (N + k)‖ ^ 2) atTop (nhds 0) := by
    simpa only [Nat.add_comm] using tendsto_sum_nat_add (fun n ↦ ‖laguerreExpCoeff f n‖ ^ 2)
  refine (by simpa using ENNReal.tendsto_ofReal htail.sqrt : Tendsto (fun N : ℕ ↦
    ENNReal.ofReal (Real.sqrt (∑' k : ℕ, ‖laguerreExpCoeff f (N + k)‖ ^ 2))) atTop (nhds 0)).congr
    fun N ↦ ?_
  rw [(hf.sub (memLp_laguerreExpPartialSum f N)).eLpNorm_eq_integral_rpow_norm
    two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Pi.sub_apply,
    integral_norm_sub_laguerreExpPartialSum_sq hf N, Real.sqrt_eq_rpow, one_div]

private lemma integrableOn_mul_of_integrableOn {ψ : ℝ → ℂ}
    (hψ : IntegrableOn ψ (Ioi (0 : ℝ)) volume) (n : ℕ) :
    IntegrableOn (fun u ↦ ψ u * (laguerreExpFun n u : ℂ)) (Ioi (0 : ℝ)) volume :=
  hψ.norm.mono' (hψ.aestronglyMeasurable.mul
    (Complex.continuous_ofReal.comp (continuous_laguerreExpFun n)).aestronglyMeasurable)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (norm_nonneg _) (abs_laguerreExpFun_le_one n hu.le))

/-- **Riemann-Lebesgue decay**: for `h ∈ L¹(0, ∞)`, `laguerreExpCoeff h n → 0` as `n → ∞`. -/
theorem tendsto_laguerreExpCoeff_zero_of_integrableOn {h : ℝ → ℂ}
    (hh : IntegrableOn h (Ioi (0 : ℝ)) volume) :
    Tendsto (fun n : ℕ ↦ laguerreExpCoeff h n) atTop (nhds 0) := by
  let q : ℕ → ℂ → ℂ := fun M z ↦ (((M : ℝ) + 1) / ((M : ℝ) + 1 + ‖z‖)) • z
  have hden (M : ℕ) (z : ℂ) : 0 < (M : ℝ) + 1 + ‖z‖ := by have := norm_nonneg z; positivity
  let g : ℕ → ℝ → ℂ := fun M u ↦ q M (h u)
  have hg_meas (M : ℕ) : AEStronglyMeasurable (g M) (volume.restrict (Ioi (0 : ℝ))) :=
    (Continuous.smul (Continuous.div continuous_const
      (Continuous.add continuous_const continuous_norm) fun z ↦ (hden M z).ne')
      continuous_id).comp_aestronglyMeasurable hh.aestronglyMeasurable
  have hg_le (M : ℕ) (u : ℝ) : ‖g M u‖ ≤ ‖h u‖ ∧ ‖g M u‖ ≤ (M : ℝ) + 1 := by
    have hn : ‖g M u‖ = ((M : ℝ) + 1) / ((M : ℝ) + 1 + ‖h u‖) * ‖h u‖ := by
      dsimp only [g, q]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine ⟨hn ▸ mul_le_of_le_one_left (norm_nonneg _)
        (div_le_one_of_le₀ (by linarith [norm_nonneg (h u)]) (by positivity)), ?_⟩
    rw [hn, div_mul_eq_mul_div, div_le_iff₀ (hden M (h u))]; nlinarith [norm_nonneg (h u)]
  have hg_memLp (M : ℕ) : MemLp (g M) 2 (volume.restrict (Ioi (0 : ℝ))) :=
    (memLp_two_iff_integrable_sq_norm (hg_meas M)).mpr ((hh.norm.const_mul ((M : ℝ) + 1)).mono'
      ((hg_meas M).norm.pow 2) (Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), sq]
        exact mul_le_mul (hg_le M u).2 (hg_le M u).1 (norm_nonneg _) (by positivity)))
  have hsub_norm (M : ℕ) (z : ℂ) : ‖z - q M z‖ = ‖z‖ / ((M : ℝ) + 1 + ‖z‖) * ‖z‖ := by
    have h1 : z - q M z = (‖z‖ / ((M : ℝ) + 1 + ‖z‖)) • z := by
      dsimp only [q]; rw [show ‖z‖ / ((M : ℝ) + 1 + ‖z‖) =
        1 - ((M : ℝ) + 1) / ((M : ℝ) + 1 + ‖z‖) by
          rw [one_sub_div (hden M z).ne', add_sub_cancel_left], sub_smul, one_smul]
    rw [h1, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hl1 : Tendsto (fun M : ℕ ↦ ∫ u in Ioi (0 : ℝ), ‖h u - g M u‖) atTop (nhds 0) := by
    conv_rhs => rw [show (0 : ℝ) = ∫ _ in Ioi (0 : ℝ), (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun u ↦ ‖h u‖)
      (fun M ↦ (hh.aestronglyMeasurable.sub (hg_meas M)).norm) hh.norm
      (fun M ↦ Eventually.of_forall fun u ↦ ?_) (Eventually.of_forall fun u ↦ ?_)
    · rw [Real.norm_of_nonneg (norm_nonneg _)]; dsimp only [g]; rw [hsub_norm]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (div_le_one_of_le₀ (by linarith [norm_nonneg (h u)]) (by positivity))
    · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_)
        ((tendsto_const_div_atTop_nhds_zero_nat (‖h u‖ ^ 2)).comp (tendsto_add_atTop_nat 1))
      dsimp only [g]; rw [hsub_norm, Function.comp_apply, div_mul_eq_mul_div, ← sq]; push_cast
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (by linarith [norm_nonneg (h u)])
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hl1 (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_zero_iff_norm_tendsto_zero.mpr (by
    simpa [Real.sqrt_sq (norm_nonneg _)] using
      (summable_norm_laguerreExpCoeff_sq (hg_memLp M)).tendsto_atTop_zero.sqrt) :
    Tendsto (fun n ↦ laguerreExpCoeff (g M) n) atTop (nhds 0)) (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩; rw [dist_zero_right]
  have hg_int := hh.norm.mono' (hg_meas M) (Eventually.of_forall fun u ↦ (hg_le M u).1)
  have hdiff : laguerreExpCoeff h n - laguerreExpCoeff (g M) n =
      ∫ u in Ioi (0 : ℝ), (h u - g M u) * (laguerreExpFun n u : ℂ) := by
    rw [laguerreExpCoeff_apply, laguerreExpCoeff_apply, ← integral_sub
      (integrableOn_mul_of_integrableOn hh n) (integrableOn_mul_of_integrableOn hg_int n)]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ (sub_mul _ _ _).symm
  have hdiff_le : ‖laguerreExpCoeff h n - laguerreExpCoeff (g M) n‖ < ε / 2 :=
    (le_trans (hdiff ▸ norm_integral_le_integral_norm _)
      (setIntegral_mono_on (integrableOn_mul_of_integrableOn (hh.sub hg_int) n).norm
        (hh.sub hg_int).norm measurableSet_Ioi fun u (hu : 0 < u) ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (abs_laguerreExpFun_le_one n hu.le))).trans_lt (by
      have h0 := hM M le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun u ↦ norm_nonneg _)] at h0)
  have htri := norm_add_le
    (laguerreExpCoeff h n - laguerreExpCoeff (g M) n) (laguerreExpCoeff (g M) n)
  rw [sub_add_cancel] at htri; linarith [show ‖laguerreExpCoeff (g M) n‖ < ε / 2 by
    simpa [dist_zero_right] using hN₀ n hn]

/-- **Exact finite-`N` integration-by-parts identity** at `u = 0`. -/
theorem sum_laguerreExpCoeff_add_half_eq {f f' : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ))))
    (hf' : IntegrableOn f' (Ioi (0 : ℝ)) volume)
    (hftc : ∀ b : ℝ, 0 ≤ b → f b - f 0 = ∫ u in (0 : ℝ)..b, f' u) (N : ℕ) :
    (∑ n ∈ range (N + 1), laguerreExpCoeff f n) + laguerreExpCoeff f (N + 1) / 2 =
      f 0 + laguerreExpCoeff f' (N + 1) := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  set ψ : ℝ → ℝ := fun u ↦ -laguerreExpFun (N + 1) u
  set ψ' : ℝ → ℝ := fun u ↦
    (∑ n ∈ range (N + 1), laguerreExpFun n u) + laguerreExpFun (N + 1) u / 2
  have hψ'_int : IntegrableOn ψ' (Ioi (0 : ℝ)) volume :=
    (integrable_finsetSum (range (N + 1)) fun n _ ↦ integrableOn_laguerreExpFun n).add
      ((integrableOn_laguerreExpFun (N + 1)).div_const 2)
  have hψ'_intC : Integrable (fun u ↦ (ψ' u : ℂ)) μ := Complex.ofRealCLM.integrable_comp hψ'_int
  have hψ_Ioi : ∀ a : ℝ, 0 ≤ a → (∫ u in Ioi a, ψ' u) = -ψ a := fun a ha ↦
    (MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
      (continuous_laguerreExpFun (N + 1)).neg.continuousWithinAt
      (fun x _ ↦ hasDerivAt_neg_laguerreExpFun_succ N x)
      (hψ'_int.mono_set (Ioi_subset_Ioi ha))
      (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
        (fun x _ ↦ hasDerivAt_neg_laguerreExpFun_succ N x) hψ'_int
        (integrableOn_laguerreExpFun (N + 1)).neg)).trans (zero_sub (ψ a))
  let K : ℝ × ℝ → ℂ := {p : ℝ × ℝ | p.1 ≤ p.2}.indicator fun p ↦ f' p.1 * (ψ' p.2 : ℂ)
  have hK_int : Integrable K (μ.prod μ) :=
    (hf'.mul_prod hψ'_intC).indicator (isClosed_le continuous_fst continuous_snd).measurableSet
  have hfψ'_eq : (fun u ↦ f u * (ψ' u : ℂ)) = fun u ↦
      (∑ n ∈ range (N + 1), f u * (laguerreExpFun n u : ℂ)) +
        (f u * (laguerreExpFun (N + 1) u : ℂ)) / 2 := by
    ext u; dsimp only [ψ']; push_cast; rw [mul_add, mul_sum]; ring
  have hfψ' : Integrable (fun u ↦ f u * (ψ' u : ℂ)) μ := hfψ'_eq ▸
    (integrable_finsetSum _ fun n _ ↦ integrableOn_mul_laguerreExpFun hf n).add
      ((integrableOn_mul_laguerreExpFun hf (N + 1)).div_const 2)
  have hiter1 : (∫ p, K p ∂(μ.prod μ)) = (∫ u in Ioi (0 : ℝ), f u * (ψ' u : ℂ)) - f 0 := by
    rw [MeasureTheory.integral_prod_symm K hK_int, show (∫ u, (∫ s, K (s, u) ∂μ) ∂μ) =
        ∫ u, ((f u - f 0) * (ψ' u : ℂ)) ∂μ by
      refine integral_congr_ae ?_; filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [show (fun s : ℝ ↦ K (s, u)) = (Iic u).indicator fun s ↦ f' s * (ψ' u : ℂ) by
        ext s; dsimp only [K]; by_cases hs : s ≤ u <;> simp [hs],
        integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        Iic_inter_Ioi, integral_mul_const, ← intervalIntegral.integral_of_le (mem_Ioi.mp hu).le,
        hftc u (mem_Ioi.mp hu).le]]
    simp_rw [sub_mul]
    rw [integral_sub hfψ' (hψ'_intC.const_mul (f 0)), integral_const_mul, integral_complex_ofReal,
      hψ_Ioi 0 le_rfl]
    dsimp only [ψ]; rw [laguerreExpFun_zero_right, neg_neg, Complex.ofReal_one, mul_one]
  have hiter2 : (∫ p, K p ∂(μ.prod μ)) = laguerreExpCoeff f' (N + 1) := by
    rw [MeasureTheory.integral_prod K hK_int, laguerreExpCoeff_apply]; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [show (fun u : ℝ ↦ K (s, u)) = (Ici s).indicator fun u ↦ f' s * (ψ' u : ℂ) by
      ext u; dsimp only [K]; by_cases hu : s ≤ u <;> simp [hu],
      integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      show Ici s ∩ Ioi (0 : ℝ) = Ici s from inter_eq_left.mpr (Ici_subset_Ioi.mpr hs),
      integral_Ici_eq_integral_Ioi, integral_const_mul, integral_complex_ofReal, hψ_Ioi s hs.le]
    dsimp only [ψ]; rw [neg_neg]
  have hlhs : (∫ u in Ioi (0 : ℝ), f u * (ψ' u : ℂ)) =
      (∑ n ∈ range (N + 1), laguerreExpCoeff f n) + laguerreExpCoeff f (N + 1) / 2 := by
    rw [hfψ'_eq,
      integral_add (integrable_finsetSum _ fun n _ ↦ integrableOn_mul_laguerreExpFun hf n)
        ((integrableOn_mul_laguerreExpFun hf (N + 1)).div_const 2),
      integral_finsetSum _ fun n _ ↦ integrableOn_mul_laguerreExpFun hf n, integral_div]
    simp only [laguerreExpCoeff_apply]
  rw [hlhs] at hiter1; linear_combination hiter2 - hiter1

/-- **Endpoint convergence theorem for Fourier-Laguerre expansions at `u = 0`**. -/
theorem tendsto_sum_laguerreExpCoeff_zero {f f' : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ))))
    (hf' : IntegrableOn f' (Ioi (0 : ℝ)) volume)
    (hftc : ∀ b : ℝ, 0 ≤ b → f b - f 0 = ∫ u in (0 : ℝ)..b, f' u) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ range (N + 1), laguerreExpCoeff f n) atTop (nhds (f 0)) := by
  have hc_zero0 : Tendsto (fun N : ℕ ↦ laguerreExpCoeff f N) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| by
      simpa [Real.sqrt_sq (norm_nonneg _)] using
        (summable_norm_laguerreExpCoeff_sq hf).tendsto_atTop_zero.sqrt
  have hc_zero : Tendsto (fun N : ℕ ↦ laguerreExpCoeff f (N + 1)) atTop (nhds 0) :=
    hc_zero0.comp (tendsto_add_atTop_nat 1)
  have hc'_zero :=
    (tendsto_laguerreExpCoeff_zero_of_integrableOn hf').comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun N : ℕ ↦
      f 0 + laguerreExpCoeff f' (N + 1) - laguerreExpCoeff f (N + 1) / 2) atTop (nhds (f 0)) := by
    simpa using ((tendsto_const_nhds (x := f 0)).add hc'_zero).sub (hc_zero.div_const (2 : ℂ))
  exact hlim.congr fun N ↦ by linear_combination -(sum_laguerreExpCoeff_add_half_eq hf hf' hftc N)

/-- Fourier-Laguerre coefficients of `u ↦ exp (-u / 2)`. -/
theorem laguerreExpCoeff_exp_neg_div_two (n : ℕ) :
    laguerreExpCoeff (fun u : ℝ ↦ (Real.exp (-u / 2) : ℂ)) n = if n = 0 then 1 else 0 := by
  simpa only [laguerreExpFun_zero_left, eq_comm (a := (0 : ℕ))] using
    laguerreExpCoeff_laguerreExpFun 0 n

end Polynomial

namespace Complex

/-- The `1/2`-scaled (Laguerre) Cayley conformal map `ρ ↦ (1/2 + iρ) / (1/2 - iρ)`
from `{ρ : ℂ | 0 < ρ.im}` to `𝔻`. -/
noncomputable def cayleyUpperToDisk (ρ : ℂ) : ℂ := ((1 / 2 : ℂ) + I * ρ) / ((1 / 2 : ℂ) - I * ρ)

theorem cayleyUpperToDisk_def :
    cayleyUpperToDisk = fun ρ ↦ ((1 / 2 : ℂ) + I * ρ) / ((1 / 2 : ℂ) - I * ρ) := by rfl

theorem cayleyUpperToDisk_apply (ρ : ℂ) :
    cayleyUpperToDisk ρ = ((1 / 2 : ℂ) + I * ρ) / ((1 / 2 : ℂ) - I * ρ) := by rfl

/-- The inverse `1/2`-scaled (Laguerre) Cayley map `z ↦ (z - 1) / (2i(z + 1))`
from the open unit disk `𝔻` to `{ρ : ℂ | 0 < ρ.im}`. -/
noncomputable def cayleyDiskToUpper (z : ℂ) : ℂ := (z - 1) / (2 * I * (z + 1))

theorem cayleyDiskToUpper_def : cayleyDiskToUpper = fun z ↦ (z - 1) / (2 * I * (z + 1)) := by rfl

theorem cayleyDiskToUpper_apply (z : ℂ) :
    cayleyDiskToUpper z = (z - 1) / (2 * I * (z + 1)) := by rfl

theorem one_div_two_sub_I_mul_ne_zero {ρ : ℂ} (hρ : 0 ≤ ρ.im) : (1 / 2 : ℂ) - I * ρ ≠ 0 := by
  intro h; have hre := congrArg Complex.re h
  simp only [sub_re, one_div, inv_re, re_ofNat, normSq_ofNat, mul_re, I_re, zero_mul, I_im,
    one_mul, zero_sub, sub_neg_eq_add, zero_re] at hre; linarith

@[simp] theorem cayleyUpperToDisk_I_div_two : cayleyUpperToDisk (I / 2) = 0 := by
  rw [cayleyUpperToDisk_apply, show (1 / 2 : ℂ) + I * (I / 2) = 0 by
    rw [show (1 / 2 : ℂ) + I * (I / 2) = (1 + I * I) / 2 by ring, I_mul_I]; norm_num, zero_div]

private lemma cayleyUpperToDisk_add_one_of_ne {ρ : ℂ} (hne : (1 / 2 : ℂ) - I * ρ ≠ 0) :
    cayleyUpperToDisk ρ + 1 = ((1 / 2 : ℂ) - I * ρ)⁻¹ := by
  rw [cayleyUpperToDisk_apply, div_add_one hne,
    show (1 / 2 : ℂ) + I * ρ + ((1 / 2 : ℂ) - I * ρ) = 1 by ring, one_div]

theorem cayleyUpperToDisk_add_one {ρ : ℂ} (hρ : 0 ≤ ρ.im) :
    cayleyUpperToDisk ρ + 1 = ((1 / 2 : ℂ) - I * ρ)⁻¹ :=
  cayleyUpperToDisk_add_one_of_ne (one_div_two_sub_I_mul_ne_zero hρ)

theorem one_sub_norm_cayleyUpperToDisk_sq {ρ : ℂ} (hne : (1 / 2 : ℂ) - I * ρ ≠ 0) :
    1 - ‖cayleyUpperToDisk ρ‖ ^ 2 = 2 * ρ.im / ‖(1 / 2 : ℂ) - I * ρ‖ ^ 2 := by
  have hden : ‖(1 / 2 : ℂ) - I * ρ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have hdiff : ‖(1 / 2 : ℂ) - I * ρ‖ ^ 2 - ‖(1 / 2 : ℂ) + I * ρ‖ ^ 2 = 2 * ρ.im := by
    simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, add_re, mul_re, I_re, I_im,
      sub_im, add_im, mul_im, one_div, inv_re, inv_im, re_ofNat, im_ofNat]; ring
  rw [cayleyUpperToDisk_apply, norm_div, div_pow, one_sub_div hden, hdiff]

/-- Characterization of the open unit disk under `cayleyUpperToDisk`. -/
theorem norm_cayleyUpperToDisk_lt_one_iff {ρ : ℂ} (hne : (1 / 2 : ℂ) - I * ρ ≠ 0) :
    ‖cayleyUpperToDisk ρ‖ < 1 ↔ 0 < ρ.im := by
  have hpos : 0 < ‖(1 / 2 : ℂ) - I * ρ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hsq := one_sub_norm_cayleyUpperToDisk_sq hne; constructor
  · intro hlt
    have h1 : 0 < 1 - ‖cayleyUpperToDisk ρ‖ ^ 2 :=
      sub_pos.mpr (by nlinarith [norm_nonneg (cayleyUpperToDisk ρ)])
    rw [hsq, div_pos_iff_of_pos_right hpos] at h1; linarith
  · intro him; have h1 : 0 < 1 - ‖cayleyUpperToDisk ρ‖ ^ 2 := by rw [hsq]; positivity
    nlinarith [norm_nonneg (cayleyUpperToDisk ρ)]

theorem norm_cayleyUpperToDisk_lt_one {ρ : ℂ} (hρ : 0 < ρ.im) : ‖cayleyUpperToDisk ρ‖ < 1 :=
  (norm_cayleyUpperToDisk_lt_one_iff (one_div_two_sub_I_mul_ne_zero hρ.le)).mpr hρ

theorem norm_cayleyUpperToDisk_le_one {ρ : ℂ} (hρ : 0 ≤ ρ.im) : ‖cayleyUpperToDisk ρ‖ ≤ 1 := by
  have hnn : 0 ≤ 1 - ‖cayleyUpperToDisk ρ‖ ^ 2 := by
    rw [one_sub_norm_cayleyUpperToDisk_sq (one_div_two_sub_I_mul_ne_zero hρ)]; positivity
  nlinarith [norm_nonneg (cayleyUpperToDisk ρ)]

@[simp] theorem norm_cayleyUpperToDisk_ofReal (r : ℝ) : ‖cayleyUpperToDisk (r : ℂ)‖ = 1 := by
  have hsq := one_sub_norm_cayleyUpperToDisk_sq
    (one_div_two_sub_I_mul_ne_zero (by simp : 0 ≤ (r : ℂ).im))
  simp only [ofReal_im, mul_zero, zero_div] at hsq
  nlinarith [norm_nonneg (cayleyUpperToDisk (r : ℂ))]

theorem cayleyUpperToDisk_ofReal_ne_neg_one (r : ℝ) : cayleyUpperToDisk (r : ℂ) ≠ -1 := by
  intro h; have h1 := cayleyUpperToDisk_add_one (by simp : 0 ≤ (r : ℂ).im)
  rw [h, neg_add_cancel] at h1
  exact inv_ne_zero (one_div_two_sub_I_mul_ne_zero (by simp : 0 ≤ (r : ℂ).im)) h1.symm

@[simp] theorem star_cayleyUpperToDisk (ρ : ℂ) :
    star (cayleyUpperToDisk ρ) = cayleyUpperToDisk (-star ρ) := by
  simp only [cayleyUpperToDisk_apply, RCLike.star_def, map_div₀, map_add, map_sub, map_mul,
    conj_I, map_ofNat, map_one]; ring_nf

theorem star_cayleyUpperToDisk_ofReal (r : ℝ) :
    star (cayleyUpperToDisk (r : ℂ)) = cayleyUpperToDisk (-(r : ℂ)) := by
  rw [star_cayleyUpperToDisk]; simp

/-- Geometric scaling identity `|z + 1| / √(1 - |z|²) = 1 / √(2 Im ρ)` for `cayleyUpperToDisk ρ`. -/
theorem norm_cayleyUpperToDisk_add_one_div_sqrt {ρ : ℂ} (hρ : 0 < ρ.im) :
    ‖cayleyUpperToDisk ρ + 1‖ / Real.sqrt (1 - ‖cayleyUpperToDisk ρ‖ ^ 2) =
      1 / Real.sqrt (2 * ρ.im) := by
  have hne := one_div_two_sub_I_mul_ne_zero hρ.le
  have hD : 0 < ‖(1 / 2 : ℂ) - I * ρ‖ := norm_pos_iff.mpr hne
  rw [cayleyUpperToDisk_add_one hρ.le, norm_inv, one_sub_norm_cayleyUpperToDisk_sq hne,
    Real.sqrt_div (by positivity), Real.sqrt_sq hD.le]
  set D := ‖(1 / 2 : ℂ) - I * ρ‖
  field_simp [hD.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * ρ.im)).ne']

/-- Left-inverse property of `cayleyDiskToUpper`. -/
theorem cayleyDiskToUpper_cayleyUpperToDisk {ρ : ℂ} (hne : (1 / 2 : ℂ) - I * ρ ≠ 0) :
    cayleyDiskToUpper (cayleyUpperToDisk ρ) = ρ := by
  have hsub : cayleyUpperToDisk ρ - 1 = (2 * I * ρ) / ((1 / 2 : ℂ) - I * ρ) := by
    rw [cayleyUpperToDisk_apply, div_sub_one hne]; congr 1; ring
  rw [cayleyDiskToUpper_apply, hsub, cayleyUpperToDisk_add_one_of_ne hne]
  set D : ℂ := (1 / 2 : ℂ) - I * ρ; field_simp [hne, two_ne_zero, I_ne_zero]

private lemma one_div_two_sub_I_mul_cayleyDiskToUpper {z : ℂ} (hz : z ≠ -1) :
    (1 / 2 : ℂ) - I * cayleyDiskToUpper z = (z + 1)⁻¹ := by
  have hz1 : z + 1 ≠ 0 := add_eq_zero_iff_eq_neg.not.mpr hz
  rw [cayleyDiskToUpper_apply]; field_simp [hz1, I_ne_zero]; ring

/-- Right-inverse property of `cayleyDiskToUpper` away from `-1`. -/
theorem cayleyUpperToDisk_cayleyDiskToUpper {z : ℂ} (hz : z ≠ -1) :
    cayleyUpperToDisk (cayleyDiskToUpper z) = z := by
  have hz1 : z + 1 ≠ 0 := add_eq_zero_iff_eq_neg.not.mpr hz
  rw [cayleyUpperToDisk_apply, one_div_two_sub_I_mul_cayleyDiskToUpper hz,
    show (1 / 2 : ℂ) + I * cayleyDiskToUpper z = z * (z + 1)⁻¹ by
      rw [cayleyDiskToUpper_apply]; field_simp [hz1, I_ne_zero]; ring,
    mul_div_cancel_right₀ _ (inv_ne_zero hz1)]

/-- `cayleyDiskToUpper` maps the open unit disk into the open upper half-plane. -/
theorem im_cayleyDiskToUpper_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (cayleyDiskToUpper z).im := by
  have hzne : z ≠ -1 := fun h ↦ by rw [h, norm_neg, norm_one] at hz; exact lt_irrefl 1 hz
  have hden : (1 / 2 : ℂ) - I * cayleyDiskToUpper z ≠ 0 := by
    rw [one_div_two_sub_I_mul_cayleyDiskToUpper hzne]
    exact inv_ne_zero (add_eq_zero_iff_eq_neg.not.mpr hzne)
  rwa [← norm_cayleyUpperToDisk_lt_one_iff hden, cayleyUpperToDisk_cayleyDiskToUpper hzne]

theorem integrableOn_laguerreExpFun_mul_exp {ρ : ℂ} (hρ : 0 ≤ ρ.im) (n : ℕ) :
    IntegrableOn (fun u : ℝ ↦ (Polynomial.laguerreExpFun n u : ℂ) * exp (I * ρ * (u : ℂ)))
      (Ioi (0 : ℝ)) volume := by
  refine (Polynomial.integrableOn_laguerreExpFun n).norm.mono'
    ((Complex.continuous_ofReal.comp (Polynomial.continuous_laguerreExpFun n)).mul
      (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [norm_mul, Complex.norm_real, Complex.norm_exp, show (I * ρ * (u : ℂ)).re = -ρ.im * u by simp]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))

private lemma laguerreExpPartialSum_mul_exp_eq (f : ℝ → ℂ) (M : ℕ) (ρ : ℂ) :
    (fun u : ℝ ↦ Polynomial.laguerreExpPartialSum f M u * exp (I * ρ * (u : ℂ))) =
      fun u : ℝ ↦ ∑ n ∈ range M, Polynomial.laguerreExpCoeff f n *
        ((Polynomial.laguerreExpFun n u : ℂ) * exp (I * ρ * (u : ℂ))) := funext fun u ↦ by
  rw [Polynomial.laguerreExpPartialSum_apply, sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

theorem integrableOn_laguerreExpPartialSum_mul_exp (f : ℝ → ℂ) (N : ℕ) {ρ : ℂ} (hρ : 0 ≤ ρ.im) :
    IntegrableOn (fun u : ℝ ↦ Polynomial.laguerreExpPartialSum f N u * exp (I * ρ * (u : ℂ)))
      (Ioi (0 : ℝ)) volume :=
  (laguerreExpPartialSum_mul_exp_eq f N ρ).symm ▸
    integrable_finsetSum _ fun n _ ↦ (integrableOn_laguerreExpFun_mul_exp hρ n).const_mul _

/-- **Fourier-Laplace transform of `laguerreExpFun`** on `0 ≤ ρ.im`. -/
theorem integral_laguerreExpFun_mul_exp {ρ : ℂ} (hρ : 0 ≤ ρ.im) (n : ℕ) :
    (∫ u in Ioi (0 : ℝ), (Polynomial.laguerreExpFun n u : ℂ) * exp (I * ρ * (u : ℂ))) =
      (cayleyUpperToDisk ρ + 1) * (-1 : ℂ) ^ n * (cayleyUpperToDisk ρ) ^ n := by
  set s : ℂ := (-1 / 2 : ℂ) - I * ρ
  have hlap := Polynomial.integral_cexp_neg_mul_orthonormalLaguerrePoly_gammaMeasure
    zero_lt_one zero_lt_one (s := s) (by simp only [s]; simp; linarith) n
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi zero_lt_one zero_lt_one] at hlap
  have hlhs : (∫ x in Ioi (0 : ℝ),
        ((1 : ℝ) ^ (1 : ℝ) / Real.Gamma 1 * x ^ ((1 : ℝ) - 1) * Real.exp (-((1 : ℝ) * x))) •
          (exp (-s * (x : ℂ)) * (((Polynomial.orthonormalLaguerrePoly 1 1 n).eval x : ℝ) : ℂ))) =
      (-1 : ℂ) ^ n *
        ∫ u in Ioi (0 : ℝ), (Polynomial.laguerreExpFun n u : ℂ) * exp (I * ρ * (u : ℂ)) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp only [Real.Gamma_one, Real.one_rpow, div_one, sub_self, Real.rpow_zero, one_mul,
      Complex.real_smul, Polynomial.eval_orthonormalLaguerrePoly_one_one,
      Polynomial.laguerreExpFun_apply]
    have hexp : (Real.exp (-u) : ℂ) * exp (-s * (u : ℂ)) =
        (Real.exp (-u / 2) : ℂ) * exp (I * ρ * (u : ℂ)) := by
      rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; dsimp only [s]; push_cast; ring
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_mul]
    linear_combination (-1 : ℂ) ^ n * (Polynomial.aeval u (laguerre n) : ℂ) * hexp
  have h1s : (1 : ℂ) + s = (1 / 2 : ℂ) - I * ρ := by dsimp only [s]; ring
  rw [hlhs, add_sub_cancel_right, Ring.choose_natCast, Nat.choose_self, Nat.cast_one,
    Real.sqrt_one, Complex.ofReal_one, mul_one, cpow_one,
    show s / ((1 : ℂ) + s) = -cayleyUpperToDisk ρ by
      rw [h1s, cayleyUpperToDisk_apply]; dsimp only [s]
      rw [show (-1 / 2 : ℂ) - I * ρ = -((1 / 2 : ℂ) + I * ρ) by ring, neg_div],
    h1s, one_div, ← cayleyUpperToDisk_add_one hρ, ← neg_one_mul (cayleyUpperToDisk ρ),
    mul_pow] at hlap
  have h1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hmul := congrArg ((-1 : ℂ) ^ n * ·) hlap
  rw [← mul_assoc, h1, one_mul] at hmul; rw [hmul]
  linear_combination (cayleyUpperToDisk ρ + 1) * (-1 : ℂ) ^ n * (cayleyUpperToDisk ρ) ^ n * h1

private lemma integral_laguerreExpPartialSum_mul_exp (f : ℝ → ℂ) (M : ℕ) {ρ : ℂ} (hρ : 0 ≤ ρ.im) :
    (∫ u in Ioi (0 : ℝ), Polynomial.laguerreExpPartialSum f M u * exp (I * ρ * (u : ℂ))) =
      (cayleyUpperToDisk ρ + 1) * ∑ n ∈ range M,
        (-1 : ℂ) ^ n * (cayleyUpperToDisk ρ) ^ n * Polynomial.laguerreExpCoeff f n := by
  rw [laguerreExpPartialSum_mul_exp_eq,
    integral_finsetSum _ fun n _ ↦ (integrableOn_laguerreExpFun_mul_exp hρ n).const_mul _, mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [integral_const_mul, integral_laguerreExpFun_mul_exp hρ n]; ring

private lemma summable_alt_pow_mul {z : ℂ} (hz : ‖z‖ < 1) {c : ℕ → ℂ}
    (hc : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2)) :
    Summable (fun n : ℕ ↦ (-1 : ℂ) ^ n * z ^ n * c n) := by
  refine Summable.of_norm ((((summable_geometric_of_lt_one (sq_nonneg _)
    (by nlinarith [norm_nonneg z])).add hc).div_const 2).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    ← pow_mul, mul_comm 2 n, pow_mul]; nlinarith [sq_nonneg (‖z‖ ^ n - ‖c n‖)]

/-- Summability of the Cayley-Laguerre power series in the open upper half-plane. -/
theorem summable_cayley_mul_laguerreExpCoeff {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) {ρ : ℂ} (hρ : 0 < ρ.im) :
    Summable (fun n : ℕ ↦
      (-1 : ℂ) ^ n * (cayleyUpperToDisk ρ) ^ n * Polynomial.laguerreExpCoeff f n) :=
  summable_alt_pow_mul (norm_cayleyUpperToDisk_lt_one hρ)
    (Polynomial.summable_norm_laguerreExpCoeff_sq hf)

/-- **Upper-half-plane Fourier-Laguerre remainder estimate** for `f ∈ L²(0, ∞)` and `0 < ρ.im`. -/
theorem norm_integral_mul_exp_sub_partialSum_le {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) (N : ℕ) {ρ : ℂ} (hρ : 0 < ρ.im) :
    ‖(∫ u in Ioi (0 : ℝ), f u * exp (I * ρ * (u : ℂ))) -
        (cayleyUpperToDisk ρ + 1) * ∑ n ∈ range (N + 1),
          (-1 : ℂ) ^ n * (cayleyUpperToDisk ρ) ^ n * Polynomial.laguerreExpCoeff f n‖ ≤
      Real.sqrt (∑' k : ℕ, ‖Polynomial.laguerreExpCoeff f (N + 1 + k)‖ ^ 2) /
        Real.sqrt (2 * ρ.im) := by
  have hfn : (fun u : ℝ ↦ ‖exp (I * ρ * (u : ℂ))‖ ^ 2) = fun u : ℝ ↦ Real.exp ((-2 * ρ.im) * u) :=
    funext fun u ↦ by rw [Complex.norm_exp, ← Real.exp_natCast_mul]; congr 1; simp; ring
  have hexp_mem : MemLp (fun u : ℝ ↦ exp (I * ρ * (u : ℂ))) 2 (volume.restrict (Ioi (0 : ℝ))) :=
    (memLp_two_iff_integrable_sq_norm (Continuous.aestronglyMeasurable (by fun_prop))).mpr
      (hfn ▸ integrableOn_exp_mul_Ioi (by linarith) 0)
  have hsub : (∫ u in Ioi (0 : ℝ), f u * exp (I * ρ * (u : ℂ))) -
      (cayleyUpperToDisk ρ + 1) * ∑ n ∈ range (N + 1),
        (-1 : ℂ) ^ n * (cayleyUpperToDisk ρ) ^ n * Polynomial.laguerreExpCoeff f n =
      ∫ u in Ioi (0 : ℝ),
        (f - Polynomial.laguerreExpPartialSum f (N + 1)) u * exp (I * ρ * (u : ℂ)) := by
    have hint_f : IntegrableOn (fun u : ℝ ↦ f u * exp (I * ρ * (u : ℂ))) (Ioi (0 : ℝ)) volume :=
      hf.integrable_mul hexp_mem
    rw [← integral_laguerreExpPartialSum_mul_exp f (N + 1) hρ.le,
      ← integral_sub hint_f (integrableOn_laguerreExpPartialSum_mul_exp f (N + 1) hρ.le)]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ (sub_mul _ _ _).symm
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (h2.symm ▸ hf.sub (Polynomial.memLp_laguerreExpPartialSum f (N + 1))) (h2.symm ▸ hexp_mem)
  rw [hsub]; refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs ⊢
  refine hcs.trans_eq ?_
  rw [show (∫ u in Ioi (0 : ℝ), ‖(f - Polynomial.laguerreExpPartialSum f (N + 1)) u‖ ^ 2) =
      ∑' k : ℕ, ‖Polynomial.laguerreExpCoeff f (N + 1 + k)‖ ^ 2 from
      Polynomial.integral_norm_sub_laguerreExpPartialSum_sq hf (N + 1),
    hfn, integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, Real.exp_zero]
  rw [show -1 / (-2 * ρ.im) = 1 / (2 * ρ.im) by field_simp [hρ.ne'],
    Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div]

/-- **Cayley power-series representation of the unilateral Fourier-Laplace transform**. -/
theorem integral_mul_exp_eq_cayley_tsum {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) {ρ : ℂ} (hρ : 0 < ρ.im) :
    (∫ u in Ioi (0 : ℝ), f u * exp (I * ρ * (u : ℂ))) =
      (cayleyUpperToDisk ρ + 1) * ∑' n : ℕ,
        (-1 : ℂ) ^ n * (cayleyUpperToDisk ρ) ^ n * Polynomial.laguerreExpCoeff f n := by
  have hzero : Tendsto (fun N : ℕ ↦
      Real.sqrt (∑' k : ℕ, ‖Polynomial.laguerreExpCoeff f (N + 1 + k)‖ ^ 2) / Real.sqrt (2 * ρ.im))
      atTop (nhds 0) := by
    simpa [Nat.add_comm] using ((tendsto_sum_nat_add (fun n ↦
      ‖Polynomial.laguerreExpCoeff f n‖ ^ 2)).comp (tendsto_add_atTop_nat 1)).sqrt.div_const
      (Real.sqrt (2 * ρ.im))
  exact tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
      (fun _ ↦ norm_nonneg _)
      (fun N ↦ by rw [norm_sub_rev]; exact norm_integral_mul_exp_sub_partialSum_le hf N hρ) hzero))
    ((((summable_cayley_mul_laguerreExpCoeff hf hρ).hasSum.tendsto_sum_nat).comp
      (tendsto_add_atTop_nat 1)).const_mul _)

private lemma real_remainder_eq_fourier {f : ℝ → ℂ}
    (hf1 : IntegrableOn f (Ioi (0 : ℝ)) volume) (N : ℕ) (r : ℝ) :
    (∫ u in Ioi (0 : ℝ), f u * exp (I * (r : ℂ) * (u : ℂ))) -
        (cayleyUpperToDisk (r : ℂ) + 1) * ∑ n ∈ range (N + 1),
          (-1 : ℂ) ^ n * (cayleyUpperToDisk (r : ℂ)) ^ n * Polynomial.laguerreExpCoeff f n =
      𝓕 ((Ioi (0 : ℝ)).indicator (f - Polynomial.laguerreExpPartialSum f (N + 1)))
        (r / -(2 * Real.pi)) := by
  have hf_exp : IntegrableOn (fun u : ℝ ↦ f u * exp (I * (r : ℂ) * (u : ℂ)))
      (Ioi (0 : ℝ)) volume :=
    hf1.norm.mono' (hf1.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
      (Eventually.of_forall fun u ↦ by
        rw [norm_mul, Complex.norm_exp, show (I * (r : ℂ) * (u : ℂ)).re = 0 by simp,
          Real.exp_zero, mul_one])
  rw [← integral_laguerreExpPartialSum_mul_exp f (N + 1) (by simp : 0 ≤ (r : ℂ).im),
    ← integral_sub hf_exp (integrableOn_laguerreExpPartialSum_mul_exp f (N + 1) (by simp)),
    Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]; rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ Ioi (0 : ℝ)
  · simp only [indicator_of_mem hu, Pi.sub_apply]
    rw [show -2 * Real.pi * u * (r / -(2 * Real.pi)) = r * u by field_simp [Real.two_pi_pos.ne']]
    push_cast; ring_nf
  · simp [hu]

private lemma fourier_remainder_props {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ))))
    (hf1 : IntegrableOn f (Ioi (0 : ℝ)) volume) (N : ℕ) :
    let g₀ : ℝ → ℂ := (Ioi (0 : ℝ)).indicator (f - Polynomial.laguerreExpPartialSum f (N + 1))
    MemLp (fun r : ℝ ↦ 𝓕 g₀ (r / -(2 * Real.pi))) 2 volume ∧
      (∫ r : ℝ, ‖𝓕 g₀ (r / -(2 * Real.pi))‖ ^ 2) =
        2 * Real.pi * ∑' k : ℕ, ‖Polynomial.laguerreExpCoeff f (N + 1 + k)‖ ^ 2 := by
  intro g₀
  have hg₀_int : Integrable g₀ volume := (integrable_indicator_iff measurableSet_Ioi).mpr
    (hf1.sub (Polynomial.integrableOn_laguerreExpPartialSum f (N + 1)))
  have hg₀_mem : MemLp g₀ 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr
      (hf.sub (Polynomial.memLp_laguerreExpPartialSum f (N + 1)))
  have hF_mem : MemLp (𝓕 g₀) 2 volume := hg₀_int.memLp_fourier_two hg₀_mem
  have hne : -(2 * Real.pi) ≠ 0 := neg_ne_zero.mpr Real.two_pi_pos.ne'
  have hqp : QuasiMeasurePreserving (fun r : ℝ ↦ r / -(2 * Real.pi)) volume volume := by
    refine ⟨by fun_prop, ?_⟩
    rw [show (fun r : ℝ ↦ r / -(2 * Real.pi)) = fun r : ℝ ↦ (-(2 * Real.pi))⁻¹ • r by
      ext r; simp [div_eq_mul_inv, mul_comm], Measure.map_addHaar_smul volume (inv_ne_zero hne)]
    exact Measure.AbsolutelyContinuous.rfl.smul_left _
  have hns : ∀ {w : ℝ → ℂ} (hw : MemLp w 2 volume),
      (∫ x : ℝ, ‖w x‖ ^ 2) = (eLpNorm w 2 volume).toReal ^ 2 := fun {w} hw ↦ by
    rw [← Lp.norm_toLp w hw, ← Lp.integral_norm_sq_eq_norm_sq (hw.toLp w)]
    exact integral_congr_ae (hw.coeFn_toLp.mono fun _ hx ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hx.symm)
  refine ⟨(memLp_two_iff_integrable_sq_norm
    (hF_mem.aestronglyMeasurable.comp_quasiMeasurePreserving hqp)).mpr
      (((memLp_two_iff_integrable_sq_norm hF_mem.aestronglyMeasurable).mp hF_mem).comp_div hne), ?_⟩
  rw [Measure.integral_comp_div (fun ξ : ℝ ↦ ‖𝓕 g₀ ξ‖ ^ 2) (-(2 * Real.pi)), smul_eq_mul,
    abs_neg, abs_of_pos Real.two_pi_pos, hns hF_mem, hg₀_int.eLpNorm_fourier_two_eq hg₀_mem,
    ← hns hg₀_mem, show (∫ x : ℝ, ‖g₀ x‖ ^ 2) =
      ∫ u in Ioi (0 : ℝ), ‖f u - Polynomial.laguerreExpPartialSum f (N + 1) u‖ ^ 2 by
      rw [← integral_indicator measurableSet_Ioi]; congr 1; ext u
      by_cases hu : u ∈ Ioi (0 : ℝ) <;> simp [g₀, hu],
    Polynomial.integral_norm_sub_laguerreExpPartialSum_sq hf (N + 1)]

/-- `L²(ℝ)` membership of the boundary Fourier-Laguerre remainder. -/
theorem memLp_real_sub_partialSum {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ))))
    (hf1 : IntegrableOn f (Ioi (0 : ℝ)) volume) (N : ℕ) :
    MemLp (fun r : ℝ ↦ (∫ u in Ioi (0 : ℝ), f u * exp (I * (r : ℂ) * (u : ℂ))) -
        (cayleyUpperToDisk (r : ℂ) + 1) * ∑ n ∈ range (N + 1),
          (-1 : ℂ) ^ n * (cayleyUpperToDisk (r : ℂ)) ^ n * Polynomial.laguerreExpCoeff f n)
      2 volume :=
  (fourier_remainder_props hf hf1 N).1.ae_eq
    (Eventually.of_forall fun r ↦ (real_remainder_eq_fourier hf1 N r).symm)

/-- **Exact real-line Plancherel identity for the Fourier-Laguerre remainder**. -/
theorem integral_real_norm_sub_partialSum_sq {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ))))
    (hf1 : IntegrableOn f (Ioi (0 : ℝ)) volume) (N : ℕ) :
    (∫ r : ℝ, ‖(∫ u in Ioi (0 : ℝ), f u * exp (I * (r : ℂ) * (u : ℂ))) -
        (cayleyUpperToDisk (r : ℂ) + 1) * ∑ n ∈ range (N + 1),
          (-1 : ℂ) ^ n * (cayleyUpperToDisk (r : ℂ)) ^ n *
            Polynomial.laguerreExpCoeff f n‖ ^ 2) =
      2 * Real.pi * ∑' k : ℕ, ‖Polynomial.laguerreExpCoeff f (N + 1 + k)‖ ^ 2 := by
  simpa only [real_remainder_eq_fourier hf1 N] using (fourier_remainder_props hf hf1 N).2

/-- Exact `L²(ℝ)` `eLpNorm` of the boundary Fourier-Laguerre remainder. -/
theorem eLpNorm_real_sub_partialSum_eq {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ))))
    (hf1 : IntegrableOn f (Ioi (0 : ℝ)) volume) (N : ℕ) :
    eLpNorm (fun r : ℝ ↦ (∫ u in Ioi (0 : ℝ), f u * exp (I * (r : ℂ) * (u : ℂ))) -
        (cayleyUpperToDisk (r : ℂ) + 1) * ∑ n ∈ range (N + 1),
          (-1 : ℂ) ^ n * (cayleyUpperToDisk (r : ℂ)) ^ n * Polynomial.laguerreExpCoeff f n)
      2 volume =
    ENNReal.ofReal (Real.sqrt (2 * Real.pi) *
      Real.sqrt (∑' k : ℕ, ‖Polynomial.laguerreExpCoeff f (N + 1 + k)‖ ^ 2)) := by
  rw [(memLp_real_sub_partialSum hf hf1 N).eLpNorm_eq_integral_rpow_norm
    two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, integral_real_norm_sub_partialSum_sq hf hf1 N]
  rw [← Real.sqrt_mul Real.two_pi_pos.le, Real.sqrt_eq_rpow, one_div]

/-- Taylor coefficients of `c₀ + (z + 1) * ∑' n, (-1) ^ n * z ^ n * c n`. -/
def sppsTaylorCoeff (c₀ : ℂ) (c : ℕ → ℂ) : ℕ → ℂ
  | 0 => c₀ + c 0
  | n + 1 => (-1 : ℂ) ^ (n + 1) * c (n + 1) + (-1 : ℂ) ^ n * c n

@[simp] theorem sppsTaylorCoeff_zero (c₀ : ℂ) (c : ℕ → ℂ) :
    sppsTaylorCoeff c₀ c 0 = c₀ + c 0 := by rfl

@[simp] theorem sppsTaylorCoeff_succ (c₀ : ℂ) (c : ℕ → ℂ) (n : ℕ) :
    sppsTaylorCoeff c₀ c (n + 1) = (-1 : ℂ) ^ (n + 1) * c (n + 1) + (-1 : ℂ) ^ n * c n := by rfl

theorem summable_norm_sppsTaylorCoeff_sq (c₀ : ℂ) {c : ℕ → ℂ}
    (hc : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2)) :
    Summable (fun m : ℕ ↦ ‖sppsTaylorCoeff c₀ c m‖ ^ 2) := by
  rw [← summable_nat_add_iff 1]
  refine ((((summable_nat_add_iff 1).mpr hc).mul_left 2).add (hc.mul_left 2)).of_nonneg_of_le
    (fun _ ↦ sq_nonneg _) fun n ↦ ?_
  have ha := norm_add_le ((-1 : ℂ) ^ (n + 1) * c (n + 1)) ((-1 : ℂ) ^ n * c n)
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at ha
  rw [sppsTaylorCoeff_succ]; nlinarith [sq_nonneg (‖c (n + 1)‖ - ‖c n‖),
    norm_nonneg ((-1 : ℂ) ^ (n + 1) * c (n + 1) + (-1 : ℂ) ^ n * c n)]

/-- The unit-disk Hardy-space element in `TauCeti.HardySpace` built from `c₀` and `c ∈ ℓ²(ℕ)`. -/
noncomputable def sppsHardyElement (c₀ : ℂ) (c : ℕ → ℂ)
    (hc : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2)) : TauCeti.HardySpace :=
  TauCeti.hardyBasis.repr.symm ⟨sppsTaylorCoeff c₀ c, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using summable_norm_sppsTaylorCoeff_sq c₀ hc)⟩

@[simp] theorem fourierCoeff_sppsHardyElement (c₀ : ℂ) (c : ℕ → ℂ)
    (hc : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2)) (m : ℕ) :
    AddCircle.fourierCoeff ((sppsHardyElement c₀ c hc : TauCeti.HardySpace) :
      Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) m = sppsTaylorCoeff c₀ c m := by
  rw [← TauCeti.hardyBasis_repr, sppsHardyElement, LinearIsometryEquiv.apply_symm_apply, lp.coe_mk]

/-- Disk-function formula `(sppsHardyElement c₀ c hc).diskFunction z` for `z ∈ openUnitDisk`. -/
theorem diskFunction_sppsHardyElement (c₀ : ℂ) (c : ℕ → ℂ)
    (hc : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2)) {z : ℂ} (hz : z ∈ openUnitDisk) :
    (sppsHardyElement c₀ c hc).diskFunction z =
      c₀ + (z + 1) * ∑' n : ℕ, (-1 : ℂ) ^ n * z ^ n * c n := by
  have hz1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have hsum_a := summable_alt_pow_mul hz1 hc
  have hsum_d : Summable (fun m : ℕ ↦ sppsTaylorCoeff c₀ c m * z ^ m) := by
    simpa only [fourierCoeff_sppsHardyElement c₀ c hc] using
      ((sppsHardyElement c₀ c hc).hasSum_diskFunction hz1).summable
  rw [TauCeti.HardySpace.diskFunction_def]; simp_rw [fourierCoeff_sppsHardyElement c₀ c hc]
  rw [← hsum_d.sum_add_tsum_nat_add 1, Finset.range_one, Finset.sum_singleton,
    sppsTaylorCoeff_zero, pow_zero, mul_one]
  have hsplit_a := (hsum_a.sum_add_tsum_nat_add 1).symm
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul] at hsplit_a
  have hmul_z : z * (∑' n : ℕ, (-1 : ℂ) ^ n * z ^ n * c n) =
      ∑' n : ℕ, (-1 : ℂ) ^ n * z ^ (n + 1) * c n :=
    tsum_mul_left.symm.trans (tsum_congr fun n ↦ by rw [pow_succ]; ring)
  rw [show (∑' n : ℕ, sppsTaylorCoeff c₀ c (n + 1) * z ^ (n + 1)) =
      (∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * z ^ (n + 1) * c (n + 1)) +
        ∑' n : ℕ, (-1 : ℂ) ^ n * z ^ (n + 1) * c n by
    rw [← Summable.tsum_add ((summable_nat_add_iff 1).mpr hsum_a)
      ((hsum_a.mul_left z).congr fun n ↦ by rw [pow_succ]; ring)]
    exact tsum_congr fun n ↦ by rw [sppsTaylorCoeff_succ]; ring, ← hmul_z]
  linear_combination -hsplit_a

/-- Totalized extension of `x : TauCeti.HardySpace` to `ℂ` via `x.diskFunction` on `openUnitDisk`
and the `L²` boundary trace on `unitCircleSet`. -/
noncomputable def hardySpaceDiskExt (x : TauCeti.HardySpace) (z : ℂ) : ℂ :=
  if ‖z‖ < 1 then x.diskFunction z
  else if ‖z‖ = 1 then
    (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
      (((Complex.arg z / (2 * Real.pi) : ℝ) : UnitAddCircle))
  else 0

theorem hardySpaceDiskExt_def :
    hardySpaceDiskExt = fun (x : TauCeti.HardySpace) (z : ℂ) ↦
      if ‖z‖ < 1 then x.diskFunction z
      else if ‖z‖ = 1 then
        (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
          (((Complex.arg z / (2 * Real.pi) : ℝ) : UnitAddCircle))
      else 0 := by rfl

@[simp] theorem hardySpaceDiskExt_of_mem_openUnitDisk (x : TauCeti.HardySpace) {z : ℂ}
    (hz : z ∈ openUnitDisk) : hardySpaceDiskExt x z = x.diskFunction z := by
  rw [hardySpaceDiskExt_def]; dsimp only
  exact ite_eq_left_iff.mpr fun h ↦ absurd (mem_openUnitDisk_iff.mp hz) h

theorem hardySpaceDiskExt_unitCircleParam (x : TauCeti.HardySpace) (θ : ℝ) :
    hardySpaceDiskExt x (unitCircleParam θ) =
      (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
        (((θ / (2 * Real.pi) : ℝ) : UnitAddCircle)) := by
  have hn : ‖unitCircleParam θ‖ = 1 := norm_unitCircleParam θ
  rw [hardySpaceDiskExt_def]; dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by rw [hn]; exact lt_irrefl 1),
    ite_eq_left_iff.mpr fun h ↦ absurd hn h]; congr 1
  apply AddCircle.injective_toCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  rw [AddCircle.toCircle_apply_mk, AddCircle.toCircle_apply_mk, div_one,
    mul_div_cancel₀ _ Real.two_pi_pos.ne', mul_div_cancel₀ _ Real.two_pi_pos.ne',
    unitCircleParam_def, show exp (I * (θ : ℂ)) = (Circle.exp θ : ℂ) by
      rw [Circle.coe_exp, mul_comm], Circle.exp_arg]

private lemma haarAddCircle_unit_eq_volume :
    (AddCircle.haarAddCircle (T := 1)) = (volume : Measure UnitAddCircle) := by
  simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := 1)).symm

private lemma map_div_two_pi_restrict :
    Measure.map (fun θ : ℝ ↦ θ / (2 * Real.pi)) (volume.restrict (Ioc 0 (2 * Real.pi))) =
      ENNReal.ofReal (2 * Real.pi) • volume.restrict (Ioc 0 1) := by
  have hm : Measurable (fun θ : ℝ ↦ θ / (2 * Real.pi)) := (continuous_id.div_const _).measurable
  have hsmul : Measure.map (fun θ : ℝ ↦ θ / (2 * Real.pi)) volume =
      ENNReal.ofReal (2 * Real.pi) • volume := by
    rw [show (fun θ : ℝ ↦ θ / (2 * Real.pi)) = fun θ : ℝ ↦ (2 * Real.pi)⁻¹ • θ by
      ext θ; simp [div_eq_mul_inv, mul_comm],
      Measure.map_addHaar_smul volume (inv_ne_zero Real.two_pi_pos.ne')]
    simp [abs_of_pos Real.two_pi_pos]
  ext s hs
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hs.preimage hm), smul_apply,
    Measure.restrict_apply hs, smul_eq_mul,
    show (fun θ : ℝ ↦ θ / (2 * Real.pi)) ⁻¹' s ∩ Ioc 0 (2 * Real.pi) =
        (fun θ : ℝ ↦ θ / (2 * Real.pi)) ⁻¹' (s ∩ Ioc 0 1) by
      ext θ; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
      exact and_congr_right' ⟨fun ⟨h0, h1⟩ ↦ ⟨div_pos h0 Real.two_pi_pos,
        (div_le_one Real.two_pi_pos).mpr h1⟩, fun ⟨h0, h1⟩ ↦
        ⟨by have := mul_pos h0 Real.two_pi_pos; nlinarith [div_mul_cancel₀ θ Real.two_pi_pos.ne'],
         (div_le_one Real.two_pi_pos).mp h1⟩⟩,
    ← Measure.map_apply hm (hs.inter measurableSet_Ioc), hsmul, smul_apply, smul_eq_mul]

private lemma intervalIntegral_comp_angleToUnit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : UnitAddCircle → E) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), g (((θ / (2 * Real.pi) : ℝ) : UnitAddCircle))) =
      (2 * Real.pi) • ∫ t : UnitAddCircle, g t ∂AddCircle.haarAddCircle := by
  have h1 := intervalIntegral.integral_comp_div
    (fun u : ℝ ↦ g (u : UnitAddCircle)) Real.two_pi_pos.ne' (a := 0) (b := 2 * Real.pi)
  simp only [zero_div, div_self Real.two_pi_pos.ne'] at h1
  rw [h1, show (∫ a in (0 : ℝ)..1, g (a : UnitAddCircle)) = ∫ b : UnitAddCircle, g b by
    simpa only [zero_add] using UnitAddCircle.intervalIntegral_preimage 0 g,
    haarAddCircle_unit_eq_volume]

private lemma circle_integral_comp_unitCircleParam (g : ℂ → ℝ) (r : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), g ((r : ℂ) * unitCircleParam θ)) =
      (2 * Real.pi) * Real.circleAverage g 0 r := by
  have heq : ∀ θ : ℝ, (r : ℂ) * unitCircleParam θ =
      (r : ℂ) * (AddCircle.toCircle (((θ / (2 * Real.pi) : ℝ) : UnitAddCircle)) : ℂ) := fun θ ↦ by
    rw [AddCircle.toCircle_apply_mk, div_one, mul_div_cancel₀ _ Real.two_pi_pos.ne',
      unitCircleParam_def, Circle.coe_exp, mul_comm I]
  simp_rw [heq]; rw [intervalIntegral_comp_angleToUnit (fun t : UnitAddCircle ↦
    g ((r : ℂ) * (AddCircle.toCircle t : ℂ))), smul_eq_mul]
  congr 1; simpa only [add_zero] using
    AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) g 0 r

/-- Every `x : TauCeti.HardySpace` extends via `hardySpaceDiskExt x` to a function satisfying
`Complex.IsInUnitDiskHardy`. -/
theorem isInUnitDiskHardy_hardySpaceDiskExt (x : TauCeti.HardySpace) :
    IsInUnitDiskHardy (hardySpaceDiskExt x) := by
  let Lx : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) := x
  have hqp : QuasiMeasurePreserving (fun θ : ℝ ↦ (((θ / (2 * Real.pi) : ℝ) : UnitAddCircle)))
      (volume.restrict (Ioc 0 (2 * Real.pi))) (AddCircle.haarAddCircle (T := 1)) := by
    rw [haarAddCircle_unit_eq_volume]
    exact (UnitAddCircle.measurePreserving_mk 0).quasiMeasurePreserving.comp
      ⟨(continuous_id.div_const _).aemeasurable, by
        rw [zero_add, map_div_two_pi_restrict]; exact Measure.AbsolutelyContinuous.rfl.smul_left _⟩
  have hdiff : DifferentiableOn ℂ (hardySpaceDiskExt x) openUnitDisk :=
    (openUnitDisk_def ▸ x.differentiableOn_diskFunction).congr
      fun z hz ↦ hardySpaceDiskExt_of_mem_openUnitDisk x hz
  have hmeas : AEStronglyMeasurable (fun θ : ℝ ↦ hardySpaceDiskExt x (unitCircleParam θ))
      (volume.restrict (Ioc 0 (2 * Real.pi))) := by
    simp_rw [hardySpaceDiskExt_unitCircleParam]
    exact (Lp.aestronglyMeasurable Lx).comp_quasiMeasurePreserving hqp
  have hint_sq : IntegrableOn (fun θ : ℝ ↦ ‖hardySpaceDiskExt x (unitCircleParam θ)‖ ^ 2)
      (Ioc 0 (2 * Real.pi)) volume := by
    simp_rw [hardySpaceDiskExt_unitCircleParam]
    have hg_int : Integrable (fun t : UnitAddCircle ↦ ‖Lx t‖ ^ 2)
        (volume : Measure UnitAddCircle) := haarAddCircle_unit_eq_volume ▸
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable Lx)).mp (Lp.memLp Lx))
    have hIoc1 : Integrable (fun u : ℝ ↦ ‖Lx (u : UnitAddCircle)‖ ^ 2)
        (volume.restrict (Ioc 0 1)) := by
      simpa only [zero_add, Function.comp_def] using
        ((UnitAddCircle.measurePreserving_mk 0).integrable_comp
          hg_int.aestronglyMeasurable).mpr hg_int
    have hmap : Integrable (fun u : ℝ ↦ ‖Lx (u : UnitAddCircle)‖ ^ 2)
        (Measure.map (fun θ : ℝ ↦ θ / (2 * Real.pi))
          (volume.restrict (Ioc 0 (2 * Real.pi)))) := by
      rw [map_div_two_pi_restrict]
      exact hIoc1.smul_measure ENNReal.ofReal_ne_top
    exact (integrable_map_measure hmap.aestronglyMeasurable
      (continuous_id.div_const _).aemeasurable).mp hmap
  have hdisk_eval {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
      hardySpaceDiskExt x ((r : ℂ) * unitCircleParam θ) =
        x.diskFunction ((r : ℂ) * unitCircleParam θ) :=
    hardySpaceDiskExt_of_mem_openUnitDisk x (by
      rw [mem_openUnitDisk_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        norm_unitCircleParam, mul_one]; exact hr1)
  have hbound : ∃ M : ℝ, ∀ r : ℝ, 0 < r → r < 1 →
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖hardySpaceDiskExt x ((r : ℂ) * unitCircleParam θ)‖ ^ 2) ≤ M := by
    obtain ⟨δ, hδ, hnear⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      x.tendsto_circleAverage_norm_sq_diskFunction 1 zero_lt_one
    set r₀ : ℝ := max (1 / 2) (1 - δ / 2)
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) r₀).exists_bound_of_continuousOn
      ((x.differentiableOn_diskFunction.continuousOn.norm.pow 2).mono
        (Metric.closedBall_subset_ball (max_lt (by norm_num) (by linarith))))
    refine ⟨max (2 * Real.pi * (‖x‖ ^ 2 + 1)) (2 * Real.pi * max C 0), fun r hr0 hr1 ↦ ?_⟩
    simp_rw [hdisk_eval hr0 hr1]; rcases lt_or_ge r₀ r with hgt | hle
    · have havg : Real.circleAverage (fun w ↦ ‖x.diskFunction w‖ ^ 2) 0 r < ‖x‖ ^ 2 + 1 := by
          have h := hnear hr1 (by
            rw [Real.dist_eq, abs_of_neg (by linarith)]
            have : 1 - δ / 2 < r := lt_of_le_of_lt (le_max_right _ _) hgt; linarith)
          rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).2]
      exact ((circle_integral_comp_unitCircleParam (fun w ↦ ‖x.diskFunction w‖ ^ 2) r).trans_le
        (mul_le_mul_of_nonneg_left havg.le Real.two_pi_pos.le)).trans (le_max_left _ _)
    · have hcont_θ : Continuous (fun θ : ℝ ↦ ‖x.diskFunction ((r : ℂ) * unitCircleParam θ)‖ ^ 2) :=
        (x.differentiableOn_diskFunction.continuousOn.comp_continuous
          (Continuous.mul continuous_const continuous_unitCircleParam) fun θ ↦ by
            rw [Metric.mem_ball, dist_zero_right, Pi.mul_apply, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hr0.le, norm_unitCircleParam, mul_one]; exact hr1).norm.pow 2
      have hint_le := intervalIntegral.integral_mono_on Real.two_pi_pos.le
        (hcont_θ.intervalIntegrable _ _) (intervalIntegrable_const (μ := volume)) fun θ _ ↦
          (Real.norm_of_nonneg (sq_nonneg _) ▸ hC _ (by
            rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hr0.le, norm_unitCircleParam, mul_one]; exact hle)).trans
            (le_max_left C 0)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
      exact hint_le.trans (le_max_right _ _)
  have hrad : Tendsto (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖hardySpaceDiskExt x ((r : ℂ) * unitCircleParam θ) -
        hardySpaceDiskExt x (unitCircleParam θ)‖ ^ 2) (𝓝[<] 1) (𝓝 0) := by
    have help :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp x.tendsto_eLpNorm_diskFunction_sub
    refine (by simpa [Function.comp_def] using (help.pow 2).const_mul (2 * Real.pi) :
      Tendsto (fun r : ℝ ↦ (2 * Real.pi) *
        (eLpNorm (fun t : UnitAddCircle ↦ x.diskFunction ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
          Lx t) 2 AddCircle.haarAddCircle).toReal ^ 2) (𝓝[<] 1) (𝓝 0)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    simp_rw [hdisk_eval hr0 hr1, hardySpaceDiskExt_unitCircleParam,
      show ∀ θ : ℝ, (r : ℂ) * unitCircleParam θ =
        (r : ℂ) * (AddCircle.toCircle (((θ / (2 * Real.pi) : ℝ) : UnitAddCircle)) : ℂ) from
        fun θ ↦ by rw [AddCircle.toCircle_apply_mk, div_one,
          mul_div_cancel₀ _ Real.two_pi_pos.ne', unitCircleParam_def, Circle.coe_exp, mul_comm I]]
    rw [intervalIntegral_comp_angleToUnit (fun t : UnitAddCircle ↦
      ‖x.diskFunction ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - Lx t‖ ^ 2), smul_eq_mul]; congr 1
    have hcont_t : Continuous (fun t : UnitAddCircle ↦
        x.diskFunction ((r : ℂ) * (AddCircle.toCircle t : ℂ))) :=
      x.differentiableOn_diskFunction.continuousOn.comp_continuous (by fun_prop) fun t ↦ by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr0.le, Circle.norm_coe, mul_one]; exact hr1
    have hm : MemLp (fun t : UnitAddCircle ↦
        x.diskFunction ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - Lx t) 2 AddCircle.haarAddCircle :=
      ((memLp_two_iff_integrable_sq_norm hcont_t.aestronglyMeasurable).mpr
        ((hcont_t.norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))).sub (Lp.memLp Lx)
    rw [← Lp.norm_toLp _ hm, ← Lp.integral_norm_sq_eq_norm_sq (hm.toLp _)]
    exact integral_congr_ae (hm.coeFn_toLp.mono fun _ ht ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) ht)
  exact ⟨hdiff, hbound, hmeas, hint_sq, hrad⟩

/-- `unitDiskHardyNormSq (hardySpaceDiskExt x)` equals the Hilbert-space norm squared `‖x‖ ^ 2`. -/
theorem unitDiskHardyNormSq_hardySpaceDiskExt (x : TauCeti.HardySpace) :
    unitDiskHardyNormSq (hardySpaceDiskExt x) = ‖x‖ ^ 2 := by
  rw [unitDiskHardyNormSq_eq_intervalIntegral]; simp_rw [hardySpaceDiskExt_unitCircleParam]
  rw [intervalIntegral_comp_angleToUnit (fun t : UnitAddCircle ↦
      ‖(x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t‖ ^ 2), smul_eq_mul,
    inv_mul_cancel_left₀ Real.two_pi_pos.ne', Lp.integral_norm_sq_eq_norm_sq, Submodule.norm_coe]

/-- The SPPS Hardy element belongs to `IsInUnitDiskHardy` via `hardySpaceDiskExt`. -/
theorem isInUnitDiskHardy_sppsHardyElement (c₀ : ℂ) (c : ℕ → ℂ)
    (hc : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2)) :
    IsInUnitDiskHardy (hardySpaceDiskExt (sppsHardyElement c₀ c hc)) :=
  isInUnitDiskHardy_hardySpaceDiskExt (sppsHardyElement c₀ c hc)

/-- Concrete Cayley-Laguerre evaluation on `f(u) = e^{-u/2}` for `0 ≤ ρ.im`. -/
theorem cayley_tsum_exp_neg_div_two {ρ : ℂ} (hρ : 0 ≤ ρ.im) :
    (cayleyUpperToDisk ρ + 1) * ∑' n : ℕ, (-1 : ℂ) ^ n * (cayleyUpperToDisk ρ) ^ n *
      Polynomial.laguerreExpCoeff (fun u : ℝ ↦ (Real.exp (-u / 2) : ℂ)) n =
    ((1 / 2 : ℂ) - I * ρ)⁻¹ := by
  rw [tsum_eq_single 0 fun n hn ↦ by
      rw [Polynomial.laguerreExpCoeff_exp_neg_div_two, ite_eq_right_iff.mpr fun h ↦ absurd h hn,
        mul_zero],
    Polynomial.laguerreExpCoeff_exp_neg_div_two, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  simp [cayleyUpperToDisk_add_one hρ]

/-- Sharpness witness: at `ρ = -i / 2`, `L₀(u)e^{-u/2} e^{iρu} = 1` is non-integrable on `(0, ∞)`.
-/
theorem not_integrableOn_laguerreExpFun_zero_neg_I_div_two :
    ¬ IntegrableOn
      (fun u : ℝ ↦ (Polynomial.laguerreExpFun 0 u : ℂ) * exp (I * (-I / 2) * (u : ℂ)))
      (Ioi (0 : ℝ)) volume := by
  intro hint
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℂ)) (Ioi (0 : ℝ)) volume :=
    hint.congr_fun (fun u _ ↦ by
      dsimp only; rw [Polynomial.laguerreExpFun_zero_left, Complex.ofReal_exp, ← Complex.exp_add,
        show ((-u / 2 : ℝ) : ℂ) + I * (-I / 2) * (u : ℂ) = 0 by
          rw [show ((-u / 2 : ℝ) : ℂ) + I * (-I / 2) * (u : ℂ) =
            (-(u : ℂ) - I * I * (u : ℂ)) / 2 by push_cast; ring, I_mul_I]; ring,
        Complex.exp_zero]) measurableSet_Ioi
  rw [integrableOn_const_iff] at h1
  have hfin := h1.resolve_left (by simp); simp [Real.volume_Ioi] at hfin

/-- Sharpness witness: on `ρ = 0`, `cₙ = (-1)^n / (n + 1)` is `ℓ²` yet the Cayley sum diverges. -/
theorem not_summable_cayley_harmonic_real_zero :
    Summable (fun n : ℕ ↦ ‖((-1 : ℂ) ^ n / ((n : ℂ) + 1))‖ ^ 2) ∧
      ¬ Summable (fun n : ℕ ↦ (-1 : ℂ) ^ n * (cayleyUpperToDisk (0 : ℂ)) ^ n *
        ((-1 : ℂ) ^ n / ((n : ℂ) + 1))) := by
  refine ⟨?_, fun hsum ↦ ?_⟩
  · refine ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr fun n ↦ ?_
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, div_pow, one_pow,
      ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg hn1.le, Nat.cast_add, Nat.cast_one]
  · have hc0 : cayleyUpperToDisk (0 : ℂ) = 1 := by rw [cayleyUpperToDisk_apply]; simp
    have hre : Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) : ℝ)) :=
      (Complex.reCLM.summable hsum).congr fun n ↦ by
        dsimp only [Complex.reCLM_apply]
        rw [hc0, one_pow, mul_one, mul_div_assoc', ← mul_pow, show (-1 : ℂ) * -1 = 1 by norm_num,
          one_pow, show (1 : ℂ) / ((n : ℂ) + 1) = (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ) by
            push_cast; rfl, Complex.ofReal_re]
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by
      simpa only [Nat.cast_add, Nat.cast_one] using hre))

end Complex
