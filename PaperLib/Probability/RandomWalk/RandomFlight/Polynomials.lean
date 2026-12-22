module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Sphere Projection Moments and Kolesnik Radial Polynomials for Markov Random Flights

This module develops the rising-factorial moment formulas for linear projections of the uniform
probability measure on the Euclidean unit sphere, the power-series expansion of the single-step
free-flight characteristic function, and the Kolesnik radial polynomials `Θ_n` and `Γ_n` governing
the time-series expansion of the characteristic function of a multidimensional symmetric Markov
random flight.

## Main definitions

* `PaperLib.ProbabilityTheory.flightThetaPoly`, `PaperLib.ProbabilityTheory.flightTheta`: the
  free-flight monomial polynomial `Θ_n(X)` and radial evaluation `θ_n(r) = Θ_n(r^2)`.
* `PaperLib.ProbabilityTheory.flightGammaPoly`, `PaperLib.ProbabilityTheory.flightGamma`:
  Kolesnik's recursively defined radial polynomials `Γ_n(X)` and `γ_n(r) = Γ_n(r^2)`.

## Main results

* `PaperLib.ProbabilityTheory.ascPochhammer_eval_eq_gamma_div`,
  `PaperLib.ProbabilityTheory.ascPochhammer_eval_pos`,
  `PaperLib.ProbabilityTheory.ascPochhammer_half_div_nonneg`,
  `PaperLib.ProbabilityTheory.ascPochhammer_half_div_pos`,
  `PaperLib.ProbabilityTheory.ascPochhammer_half_div_le_one`: Gamma-ratio representation,
  positivity, and unit-interval bounds for half-integer rising-factorial ratios
  `(1/2)_k / (d/2)_k`.
* `PaperLib.ProbabilityTheory.integral_inner_pow_odd_uniformSphereMeasure`,
  `PaperLib.ProbabilityTheory.integral_inner_pow_even_uniformSphereMeasure`: odd and even moments
  of linear observables `u ↦ ⟪α, u⟫_ℝ` against `TauCeti.Probability.uniformSphereMeasure`.
* `PaperLib.ProbabilityTheory.hasSum_charFun_smul_uniformSphereMeasure`: Maclaurin expansion in
  `t` of the characteristic function of a free-flight displacement `(c * t) • u` with `u` uniform
  on the unit sphere.
* `PaperLib.ProbabilityTheory.flightGammaPoly_of_two_le`,
  `PaperLib.ProbabilityTheory.flightGammaPoly_two_mul`,
  `PaperLib.ProbabilityTheory.flightGammaPoly_two_mul_add_one`,
  `PaperLib.ProbabilityTheory.natDegree_flightGammaPoly_le`,
  `PaperLib.ProbabilityTheory.flightGamma_eq_sum_coeff`,
  `PaperLib.ProbabilityTheory.eq_flightGammaPoly_of_eval_sq_eq`,
  `PaperLib.ProbabilityTheory.coeff_flightGammaPoly_zero`,
  `PaperLib.ProbabilityTheory.flightGamma_at_zero`: convolution and parity recurrences, degree
  bounds, coefficient expansion, uniqueness, and zero-radius evaluations.
* `PaperLib.ProbabilityTheory.sum_abs_coeff_flightGammaPoly_mul_pow_le`,
  `PaperLib.ProbabilityTheory.abs_coeff_flightGammaPoly_mul_pow_le`,
  `PaperLib.ProbabilityTheory.abs_flightGamma_le`: sharp coefficient-sum and pointwise majorant
  bounds.

## References

* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Cambridge University Press (1999),
  DOI: 10.1017/cbo9781107325937.
* B. D. Hughes, *Random Walks and Random Environments*, Oxford University Press (1995),
  DOI: 10.1093/oso/9780198537885.001.0001.
* A. D. Kolesnik, *Random Motions at Finite Speed in Higher Dimensions*, Journal of Statistical
  Physics (2008), DOI: 10.1007/s10955-008-9532-0.
* E. Orsingher and A. De Gregorio, *Random Flights in Higher Spaces*, Journal of Theoretical
  Probability (2007), DOI: 10.1007/s10959-007-0093-y.
* W. Stadje, *The exact probability distribution of a two-dimensional random walk*, Journal of
  Statistical Physics (1987), DOI: 10.1007/bf01010341.
* Alexander D. Kolesnik, *Exact formula for the 2-marginal second moment function of the
  multidimensional symmetric Markov random flight*, arXiv:2604.26432 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Real Set
open scoped ENNReal InnerProductSpace Nat

namespace PaperLib.ProbabilityTheory

/-! ### Rising factorial Gamma ratios and bounds -/

/-- For every positive real `a` and natural `k`, the rising factorial `(a)_k` equals the Gamma
quotient `Γ(a + k) / Γ(a)`. -/
theorem ascPochhammer_eval_eq_gamma_div {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (ascPochhammer ℝ k).eval a = Real.Gamma (a + k) / Real.Gamma a :=
  (Real.Gamma_add_nat_div_Gamma_eq a fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]).symm

/-- Evaluating `ascPochhammer ℝ k` at a positive real argument yields a strictly positive real
number. -/
theorem ascPochhammer_eval_pos {a : ℝ} (ha : 0 < a) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval a := by
  rw [ascPochhammer_eval_eq_gamma_div ha]
  exact div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos ha)

private lemma ascPochhammer_eval_nonneg_of_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    0 ≤ (ascPochhammer ℝ k).eval a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast]
    exact mul_nonneg ih (by positivity)

private lemma ascPochhammer_eval_mono_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (k : ℕ) :
    (ascPochhammer ℝ k).eval a ≤ (ascPochhammer ℝ k).eval b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast]
    exact mul_le_mul ih (by linarith) (by positivity)
      (ascPochhammer_eval_nonneg_of_nonneg (ha.trans hab) k)

/-- The half-integer Pochhammer ratio `(1/2)_k / (d/2)_k` is nonnegative for all `d, k : ℕ`
(including `d = 0`, where division by `0` vanishes for `k ≥ 1`). -/
theorem ascPochhammer_half_div_nonneg (d k : ℕ) :
    0 ≤ (ascPochhammer ℝ k).eval (1 / 2) / (ascPochhammer ℝ k).eval ((d : ℝ) / 2) :=
  div_nonneg (ascPochhammer_eval_nonneg_of_nonneg (by positivity) k)
    (ascPochhammer_eval_nonneg_of_nonneg (by positivity) k)

/-- In positive dimension `d ≥ 1`, the half-integer Pochhammer ratio `(1/2)_k / (d/2)_k` is
strictly positive. -/
theorem ascPochhammer_half_div_pos {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval (1 / 2) / (ascPochhammer ℝ k).eval ((d : ℝ) / 2) := by
  have hd_pos : 0 < (d : ℝ) / 2 := div_pos (by exact_mod_cast hd) two_pos
  exact div_pos (ascPochhammer_eval_pos (by norm_num) k) (ascPochhammer_eval_pos hd_pos k)

/-- In positive dimension `d ≥ 1`, the half-integer Pochhammer ratio `(1/2)_k / (d/2)_k` is at
most `1`. -/
theorem ascPochhammer_half_div_le_one {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (ascPochhammer ℝ k).eval (1 / 2) / (ascPochhammer ℝ k).eval ((d : ℝ) / 2) ≤ 1 := by
  have hd_pos : 0 < (d : ℝ) / 2 := div_pos (by exact_mod_cast hd) two_pos
  have hd_ge : (1 / 2 : ℝ) ≤ (d : ℝ) / 2 := by
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  exact (div_le_one (ascPochhammer_eval_pos hd_pos k)).mpr
    (ascPochhammer_eval_mono_of_nonneg (by positivity) hd_ge k)

/-! ### Uniform-sphere projection moments -/

section SphereMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every odd moment of a real linear observable `u ↦ ⟪α, u⟫_ℝ` under the uniform sphere measure
vanishes by antipodal symmetry. -/
theorem integral_inner_pow_odd_uniformSphereMeasure (α : E) (k : ℕ) :
    ∫ u : Metric.sphere (0 : E) 1, ⟪α, (u : E)⟫_ℝ ^ (2 * k + 1)
      ∂TauCeti.Probability.uniformSphereMeasure E = 0 := by
  let f : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  let g : sphere (0 : E) 1 → sphere (0 : E) 1 := Subtype.map f fun x hx ↦ by simpa using hx
  have hg : Measurable g := f.continuous.measurable.subtype_map _
  have hmap := integral_map (μ := TauCeti.Probability.uniformSphereMeasure E) hg.aemeasurable
    (f := fun u : sphere (0 : E) 1 ↦ ⟪α, (u : E)⟫_ℝ ^ (2 * k + 1)) (by fun_prop)
  rw [f.map_uniformSphereMeasure] at hmap
  have hodd : ∀ u : sphere (0 : E) 1,
      ⟪α, (g u : E)⟫_ℝ ^ (2 * k + 1) = -(⟪α, (u : E)⟫_ℝ ^ (2 * k + 1)) := fun u ↦ by
    have hcoe : (g u : E) = -(u : E) := by
      simp only [g]
      rw [Subtype.map_coe]
      simp [f]
    rw [hcoe, inner_neg_right, Odd.neg_pow ⟨k, rfl⟩]
  simp_rw [hodd, integral_neg] at hmap
  linarith

/-- In dimension `d = Module.finrank ℝ E ≥ 1`, the `(2k)`-th moment of `u ↦ ⟪α, u⟫_ℝ` under the
uniform sphere probability measure equals `((1/2)_k / (d/2)_k) ‖α‖^(2k)`. -/
theorem integral_inner_pow_even_uniformSphereMeasure (hd : 1 ≤ Module.finrank ℝ E) (α : E)
    (k : ℕ) :
    ∫ u : Metric.sphere (0 : E) 1, ⟪α, (u : E)⟫_ℝ ^ (2 * k)
      ∂TauCeti.Probability.uniformSphereMeasure E =
      (ascPochhammer ℝ k).eval (1 / 2) /
        (ascPochhammer ℝ k).eval ((Module.finrank ℝ E : ℝ) / 2) * ‖α‖ ^ (2 * k) := by
  by_cases hd1 : Module.finrank ℝ E = 1
  · have hmeas :=
      TauCeti.Probability.map_inner_uniformSphereMeasure_eq_map_rademacher_of_finrank_eq_one hd1 α
    rw [← integral_map (f := fun y : ℝ ↦ y ^ (2 * k)) (by fun_prop) (by fun_prop), hmeas,
      integral_map (by fun_prop) (by fun_prop)]
    simp_rw [mul_pow]
    rw [integral_const_mul, TauCeti.Probability.integral_pow_rademacherMeasure,
      ite_eq_left ⟨k, by ring⟩, hd1, Nat.cast_one,
      div_self (ascPochhammer_eval_pos (by norm_num) k).ne']
    ring
  · have hd2 : 2 ≤ Module.finrank ℝ E := by omega
    set b : ℝ := (Module.finrank ℝ E : ℝ) / 2 with hb_def
    have h2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd2
    have ha : 0 < ((Module.finrank ℝ E : ℝ) - 1) / 2 := by linarith
    have hb : 0 < b := by linarith
    have hab : (1 / 2 : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) / 2 = b := by
      rw [hb_def]
      ring
    simp_rw [pow_mul]
    rw [← integral_map (f := fun y : ℝ ↦ y ^ k) (by fun_prop) (by fun_prop),
      TauCeti.Probability.map_sq_inner_uniformSphereMeasure hd2 α,
      integral_map (by fun_prop) (by fun_prop)]
    simp_rw [mul_pow]
    rw [integral_const_mul, TauCeti.Probability.integral_pow_betaMeasure (by norm_num) ha, hab,
      ascPochhammer_eval_eq_gamma_div (by norm_num : (0 : ℝ) < 1 / 2) k,
      ascPochhammer_eval_eq_gamma_div hb k]
    have hG1 : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
    have hGbk : Real.Gamma (b + k) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    field_simp [hG1, hGb, hGbk]

end SphereMoments

/-! ### Kolesnik free-flight polynomials `flightThetaPoly` and `flightTheta` -/

/-- The free-flight monomial polynomial `Θ_n(X)` in dimension parameter `d` with speed `c`:
zero for even `n`, and `(-1)^k ((1/2)_k / (d/2)_k) c^(2k) X^k` for `n = 2k + 1`. -/
def flightThetaPoly (d : ℕ) (c : ℝ) (n : ℕ) : Polynomial ℝ :=
  if n % 2 = 0 then 0
  else
    Polynomial.C ((-1 : ℝ) ^ (n / 2) *
      ((ascPochhammer ℝ (n / 2)).eval (1 / 2) /
        (ascPochhammer ℝ (n / 2)).eval ((d : ℝ) / 2)) *
      c ^ (2 * (n / 2))) * Polynomial.X ^ (n / 2)

/-- Definitional unfolding of `flightThetaPoly`. -/
theorem flightThetaPoly_def (d : ℕ) (c : ℝ) (n : ℕ) :
    flightThetaPoly d c n =
      if n % 2 = 0 then 0
      else
        Polynomial.C ((-1 : ℝ) ^ (n / 2) *
          ((ascPochhammer ℝ (n / 2)).eval (1 / 2) /
            (ascPochhammer ℝ (n / 2)).eval ((d : ℝ) / 2)) *
          c ^ (2 * (n / 2))) * Polynomial.X ^ (n / 2) := by
  rfl

/-- The radial free-flight coefficient function `θ_n(r) = Θ_n(r^2)`. -/
def flightTheta (d : ℕ) (c : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  (flightThetaPoly d c n).eval (r ^ 2)

/-- Definitional unfolding of `flightTheta`. -/
theorem flightTheta_def (d : ℕ) (c : ℝ) (n : ℕ) (r : ℝ) :
    flightTheta d c n r = (flightThetaPoly d c n).eval (r ^ 2) := by
  rfl

@[simp, grind =]
theorem flightThetaPoly_zero (d : ℕ) (c : ℝ) : flightThetaPoly d c 0 = 0 := by
  simp [flightThetaPoly_def]

@[simp, grind =]
theorem flightThetaPoly_two_mul (d : ℕ) (c : ℝ) (k : ℕ) :
    flightThetaPoly d c (2 * k) = 0 := by
  simp [flightThetaPoly_def]

@[simp, grind =]
theorem flightThetaPoly_two_mul_add_one (d : ℕ) (c : ℝ) (k : ℕ) :
    flightThetaPoly d c (2 * k + 1) =
      Polynomial.C ((-1 : ℝ) ^ k *
        ((ascPochhammer ℝ k).eval (1 / 2) /
          (ascPochhammer ℝ k).eval ((d : ℝ) / 2)) *
        c ^ (2 * k)) * Polynomial.X ^ k := by
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [flightThetaPoly_def, ite_eq_right hmod, hdiv]

@[simp]
theorem flightThetaPoly_one (d : ℕ) (c : ℝ) : flightThetaPoly d c 1 = 1 := by
  simpa using flightThetaPoly_two_mul_add_one d c 0

@[simp, grind =]
theorem flightTheta_zero (d : ℕ) (c r : ℝ) : flightTheta d c 0 r = 0 := by
  simp [flightTheta_def]

@[simp, grind =]
theorem flightTheta_two_mul (d : ℕ) (c : ℝ) (k : ℕ) (r : ℝ) :
    flightTheta d c (2 * k) r = 0 := by
  simp [flightTheta_def]

@[simp, grind =]
theorem flightTheta_two_mul_add_one (d : ℕ) (c : ℝ) (k : ℕ) (r : ℝ) :
    flightTheta d c (2 * k + 1) r =
      (-1 : ℝ) ^ k *
        ((ascPochhammer ℝ k).eval (1 / 2) /
          (ascPochhammer ℝ k).eval ((d : ℝ) / 2)) *
        (c * r) ^ (2 * k) := by
  rw [flightTheta_def, flightThetaPoly_two_mul_add_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, ← pow_mul, mul_pow]
  ring

@[simp]
theorem flightTheta_one (d : ℕ) (c r : ℝ) : flightTheta d c 1 r = 1 := by
  simp [flightTheta_def]

/-- The degree in `X = r^2` of `flightThetaPoly d c n` is at most `n / 2`. -/
theorem natDegree_flightThetaPoly_le (d : ℕ) (c : ℝ) (n : ℕ) :
    (flightThetaPoly d c n).natDegree ≤ n / 2 := by
  rw [flightThetaPoly_def]
  split_ifs
  · simp
  · exact Polynomial.natDegree_C_mul_X_pow_le _ _

/-- Explicit `k`-th coefficient of `flightThetaPoly d c n`: supported solely at `n = 2k + 1`. -/
theorem coeff_flightThetaPoly (d : ℕ) (c : ℝ) (n k : ℕ) :
    (flightThetaPoly d c n).coeff k =
      if n = 2 * k + 1 then
        (-1 : ℝ) ^ k *
          ((ascPochhammer ℝ k).eval (1 / 2) /
            (ascPochhammer ℝ k).eval ((d : ℝ) / 2)) *
          c ^ (2 * k)
      else 0 := by
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · have hne : 2 * j ≠ 2 * k + 1 := by omega
    rw [flightThetaPoly_two_mul, Polynomial.coeff_zero, ite_eq_right hne]
  · rw [flightThetaPoly_two_mul_add_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hjk : j = k
    · subst hjk
      simp
    · have hne : 2 * j + 1 ≠ 2 * k + 1 := by omega
      rw [ite_eq_right (Ne.symm hjk), mul_zero, ite_eq_right hne]

/-! ### Free-flight characteristic function series -/

section FreeFlightCharFun

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- In positive dimension `Module.finrank ℝ E ≥ 1`, the characteristic function at `α` of the
free-flight displacement `(c * t) • u` (with `u` uniform on the unit sphere) admits the convergent
power series `∑_{n ≥ 0} (θ_{n+1}(‖α‖) / n!) t^n`. -/
theorem hasSum_charFun_smul_uniformSphereMeasure (hd : 1 ≤ Module.finrank ℝ E) (c t : ℝ) (α : E) :
    HasSum
      (fun n : ℕ ↦
        (((flightTheta (Module.finrank ℝ E) c (n + 1) ‖α‖ / (n.factorial : ℝ) * t ^ n : ℝ)) : ℂ))
      (MeasureTheory.charFun
        ((TauCeti.Probability.uniformSphereMeasure E).map
          fun u : Metric.sphere (0 : E) 1 ↦ (c * t) • (u : E))
        α) := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let F : ℕ → sphere (0 : E) 1 → ℂ := fun n u ↦
    (((c * t * ⟪α, (u : E)⟫_ℝ : ℝ) : ℂ) * Complex.I) ^ n / (n.factorial : ℂ)
  have hF_norm_le (n : ℕ) (u : sphere (0 : E) 1) :
      ‖F n u‖ ≤ (|c * t| * ‖α‖) ^ n / (n.factorial : ℝ) := by
    have hu_norm : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
    have hinner : |⟪α, (u : E)⟫_ℝ| ≤ ‖α‖ := by
      simpa [hu_norm] using abs_real_inner_le_norm α (u : E)
    have hprod : |c| * |t| * |⟪α, (u : E)⟫_ℝ| ≤ |c * t| * ‖α‖ := by
      rw [← abs_mul c t]
      exact mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
    simp only [F, norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hprod n) (by positivity)
  have hF_int (n : ℕ) : Integrable (F n) (TauCeti.Probability.uniformSphereMeasure E) :=
    Integrable.of_bound (by fun_prop) ((|c * t| * ‖α‖) ^ n / (n.factorial : ℝ))
      (Filter.Eventually.of_forall (hF_norm_le n))
  have hF_sum : Summable fun n ↦ ∫ u, ‖F n u‖ ∂TauCeti.Probability.uniformSphereMeasure E := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ integral_nonneg fun u ↦ norm_nonneg _)
      (fun n ↦ ?_)
      (NormedSpace.expSeries_div_hasSum_exp (|c * t| * ‖α‖)).summable
    calc
      ∫ u, ‖F n u‖ ∂TauCeti.Probability.uniformSphereMeasure E ≤
          ∫ _u, (|c * t| * ‖α‖) ^ n / (n.factorial : ℝ)
            ∂TauCeti.Probability.uniformSphereMeasure E :=
        integral_mono (hF_int n).norm (integrable_const _) (hF_norm_le n)
      _ = (|c * t| * ‖α‖) ^ n / (n.factorial : ℝ) := by simp
  have hchar : MeasureTheory.charFun
      ((TauCeti.Probability.uniformSphereMeasure E).map
        fun u : sphere (0 : E) 1 ↦ (c * t) • (u : E)) α =
      ∫ u, (∑' n, F n u) ∂TauCeti.Probability.uniformSphereMeasure E := by
    rw [MeasureTheory.charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    have hinner : ⟪(c * t) • (u : E), α⟫_ℝ = c * t * ⟪α, (u : E)⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_comm]
    dsimp only
    rw [hinner, Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq.symm
  have hterm (n : ℕ) : ∫ u, F n u ∂TauCeti.Probability.uniformSphereMeasure E =
      (((flightTheta (Module.finrank ℝ E) c (n + 1) ‖α‖ / (n.factorial : ℝ) * t ^ n : ℝ)) : ℂ) := by
    have hpull : ∫ u, F n u ∂TauCeti.Probability.uniformSphereMeasure E =
        (Complex.I ^ n * ((c * t : ℝ) : ℂ) ^ n / (n.factorial : ℂ)) *
          ((∫ u, ⟪α, (u : E)⟫_ℝ ^ n ∂TauCeti.Probability.uniformSphereMeasure E : ℝ) : ℂ) := by
      have hF_eq : F n = fun u : sphere (0 : E) 1 ↦
          (Complex.I ^ n * ((c * t : ℝ) : ℂ) ^ n / (n.factorial : ℂ)) *
            ((⟪α, (u : E)⟫_ℝ ^ n : ℝ) : ℂ) := by
        ext u
        simp only [F, Complex.ofReal_mul, Complex.ofReal_pow]
        ring
      rw [hF_eq, integral_const_mul, integral_complex_ofReal]
    rw [hpull]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hI : Complex.I ^ (2 * k) = (-1 : ℂ) ^ k := by
        rw [pow_mul, Complex.I_sq]
      rw [hI, integral_inner_pow_even_uniformSphereMeasure hd α k, flightTheta_two_mul_add_one]
      push_cast
      ring
    · have heven : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
      rw [integral_inner_pow_odd_uniformSphereMeasure α k, heven, flightTheta_two_mul]
      simp
  rw [hchar]
  simpa only [hterm] using hasSum_integral_of_summable_integral_norm hF_int hF_sum

end FreeFlightCharFun

/-! ### Kolesnik radial polynomials `flightGammaPoly` and `flightGamma` -/

/-- Kolesnik's radial polynomial `Γ_n(X)` in dimension parameter `d` with speed `c` and switching
intensity `lam`, defined recursively by `Γ_0 = 0`, `Γ_1 = 1`, and
`Γ_{n+2} = Θ_{n+2} + lam * ∑_{k=1}^{n+1} Γ_{n+2-k} * Θ_k`. -/
def flightGammaPoly (d : ℕ) (c lam : ℝ) : ℕ → Polynomial ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    flightThetaPoly d c (n + 2) +
      Polynomial.C lam *
        (Finset.Icc 1 (n + 1)).attach.sum fun ⟨k, _⟩ ↦
          flightGammaPoly d c lam (n + 2 - k) * flightThetaPoly d c k
termination_by n => n
decreasing_by
  rename_i hk
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  omega

/-- Definitional case split of `flightGammaPoly`. -/
theorem flightGammaPoly_def (d : ℕ) (c lam : ℝ) (n : ℕ) :
    flightGammaPoly d c lam n =
      match n with
      | 0 => 0
      | 1 => 1
      | m + 2 =>
        flightThetaPoly d c (m + 2) +
          Polynomial.C lam *
            ∑ k ∈ Finset.Icc 1 (m + 1),
              flightGammaPoly d c lam (m + 2 - k) * flightThetaPoly d c k := by
  cases n with
  | zero => rw [flightGammaPoly]
  | succ m =>
    cases m with
    | zero => rw [flightGammaPoly]
    | succ m =>
      rw [flightGammaPoly]
      congr 2
      exact Finset.sum_attach (Finset.Icc 1 (m + 1)) fun k ↦
        flightGammaPoly d c lam (m + 2 - k) * flightThetaPoly d c k

@[simp]
theorem flightGammaPoly_zero (d : ℕ) (c lam : ℝ) : flightGammaPoly d c lam 0 = 0 := by
  rw [flightGammaPoly_def]

@[simp]
theorem flightGammaPoly_one (d : ℕ) (c lam : ℝ) : flightGammaPoly d c lam 1 = 1 := by
  rw [flightGammaPoly_def]

/-- Convolution recurrence for `flightGammaPoly` for indices `n ≥ 2`. -/
theorem flightGammaPoly_of_two_le (d : ℕ) (c lam : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    flightGammaPoly d c lam n =
      flightThetaPoly d c n +
        Polynomial.C lam *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            flightGammaPoly d c lam (n - k) * flightThetaPoly d c k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using flightGammaPoly_def d c lam (m + 2)

/-- Kolesnik's radial function `γ_n(r) = Γ_n(r^2)` of the `d`-dimensional symmetric Markov random
flight with speed `c` and switching intensity `lam`. -/
def flightGamma (d : ℕ) (c lam : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  (flightGammaPoly d c lam n).eval (r ^ 2)

/-- Definitional unfolding of `flightGamma`. -/
theorem flightGamma_def (d : ℕ) (c lam : ℝ) (n : ℕ) (r : ℝ) :
    flightGamma d c lam n r = (flightGammaPoly d c lam n).eval (r ^ 2) := by
  rfl

@[simp]
theorem flightGamma_zero (d : ℕ) (c lam r : ℝ) : flightGamma d c lam 0 r = 0 := by
  simp [flightGamma_def]

@[simp]
theorem flightGamma_one (d : ℕ) (c lam r : ℝ) : flightGamma d c lam 1 r = 1 := by
  simp [flightGamma_def]

/-- Convolution recurrence for `flightGamma` for indices `n ≥ 2`. -/
theorem flightGamma_of_two_le (d : ℕ) (c lam : ℝ) {n : ℕ} (hn : 2 ≤ n) (r : ℝ) :
    flightGamma d c lam n r =
      flightTheta d c n r +
        lam * ∑ k ∈ Finset.Icc 1 (n - 1),
          flightGamma d c lam (n - k) r * flightTheta d c k r := by
  rw [flightGamma_def, flightGammaPoly_of_two_le d c lam hn, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, ← flightTheta_def, ← flightGamma_def]

private lemma sum_Icc_mul_flightThetaPoly (d : ℕ) (c : ℝ) (m : ℕ) (f : ℕ → Polynomial ℝ) :
    ∑ j ∈ Finset.Icc 1 m, f j * flightThetaPoly d c j =
      ∑ k ∈ Finset.range ((m + 1) / 2), f (2 * k + 1) * flightThetaPoly d c (2 * k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
    rcases Nat.even_or_odd' (m + 1) with ⟨k, hm | hm⟩
    · have hdiv : (m + 1 + 1) / 2 = (m + 1) / 2 := by omega
      rw [hdiv, hm, flightThetaPoly_two_mul, mul_zero, add_zero]
    · have hdiv1 : (m + 1) / 2 = k := by omega
      have hdiv2 : (m + 1 + 1) / 2 = k + 1 := by omega
      rw [hdiv1, hdiv2, Finset.sum_range_succ, hm]

/-- Even-index split recurrence for `flightGammaPoly` (`n ≥ 1`). -/
theorem flightGammaPoly_two_mul (d : ℕ) (c lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    flightGammaPoly d c lam (2 * n) =
      Polynomial.C lam *
        ∑ k ∈ Finset.range n,
          flightGammaPoly d c lam (2 * n - 2 * k - 1) * flightThetaPoly d c (2 * k + 1) := by
  have h2 : 2 ≤ 2 * n := by omega
  have hdiv : (2 * n - 1 + 1) / 2 = n := by omega
  rw [flightGammaPoly_of_two_le d c lam h2, flightThetaPoly_two_mul, zero_add,
    sum_Icc_mul_flightThetaPoly, hdiv]
  congr 1

/-- Odd-index split recurrence for `flightGammaPoly` (`n ≥ 1`). -/
theorem flightGammaPoly_two_mul_add_one (d : ℕ) (c lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    flightGammaPoly d c lam (2 * n + 1) =
      flightThetaPoly d c (2 * n + 1) +
        Polynomial.C lam *
          ∑ k ∈ Finset.range n,
            flightGammaPoly d c lam (2 * n - 2 * k) * flightThetaPoly d c (2 * k + 1) := by
  have h2 : 2 ≤ 2 * n + 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [flightGammaPoly_of_two_le d c lam h2]
  simp only [Nat.add_sub_cancel, sum_Icc_mul_flightThetaPoly, hdiv]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : 2 * n + 1 - (2 * k + 1) = 2 * n - 2 * k := by omega
  rw [hsub]

/-- Even-index split recurrence for `flightGamma` (`n ≥ 1`). -/
theorem flightGamma_two_mul (d : ℕ) (c lam : ℝ) {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    flightGamma d c lam (2 * n) r =
      lam *
        ∑ k ∈ Finset.range n,
          flightGamma d c lam (2 * n - 2 * k - 1) r * flightTheta d c (2 * k + 1) r := by
  rw [flightGamma_def, flightGammaPoly_two_mul d c lam hn, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, ← flightTheta_def, ← flightGamma_def]

/-- Odd-index split recurrence for `flightGamma` (`n ≥ 1`). -/
theorem flightGamma_two_mul_add_one (d : ℕ) (c lam : ℝ) {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    flightGamma d c lam (2 * n + 1) r =
      flightTheta d c (2 * n + 1) r +
        lam *
          ∑ k ∈ Finset.range n,
            flightGamma d c lam (2 * n - 2 * k) r * flightTheta d c (2 * k + 1) r := by
  rw [flightGamma_def, flightGammaPoly_two_mul_add_one d c lam hn, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, ← flightTheta_def, ← flightGamma_def]

/-- For `n ≥ 1`, `flightGammaPoly d c lam n` has degree in `X = r^2` at most `(n - 1) / 2`. -/
theorem natDegree_flightGammaPoly_le (d : ℕ) (c lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (flightGammaPoly d c lam n).natDegree ≤ (n - 1) / 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      simp
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm : 1 ≤ m := by omega
        rw [flightGammaPoly_two_mul d c lam hm]
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        refine (Polynomial.natDegree_mul_le).trans ?_
        have h1 : (flightGammaPoly d c lam (2 * m - 2 * k - 1)).natDegree ≤
            (2 * m - 2 * k - 1 - 1) / 2 :=
          ih (2 * m - 2 * k - 1) (by omega) (by omega)
        have h2 : (flightThetaPoly d c (2 * k + 1)).natDegree ≤ (2 * k + 1) / 2 :=
          natDegree_flightThetaPoly_le d c (2 * k + 1)
        omega
      · have hm : 1 ≤ m := by omega
        rw [flightGammaPoly_two_mul_add_one d c lam hm]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · have htheta := natDegree_flightThetaPoly_le d c (2 * m + 1)
          omega
        · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          refine (Polynomial.natDegree_mul_le).trans ?_
          have h1 : (flightGammaPoly d c lam (2 * m - 2 * k)).natDegree ≤
              (2 * m - 2 * k - 1) / 2 :=
            ih (2 * m - 2 * k) (by omega) (by omega)
          have h2 : (flightThetaPoly d c (2 * k + 1)).natDegree ≤ (2 * k + 1) / 2 :=
            natDegree_flightThetaPoly_le d c (2 * k + 1)
          omega

/-- Expansion of `flightGamma d c lam n r` (`n ≥ 1`) in even powers `r^(2k)` up to
`k = (n - 1) / 2`. -/
theorem flightGamma_eq_sum_coeff (d : ℕ) (c lam : ℝ) {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    flightGamma d c lam n r =
      ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
        (flightGammaPoly d c lam n).coeff k * r ^ (2 * k) := by
  rw [flightGamma_def,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_flightGammaPoly_le d c lam hn))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← pow_mul]

/-- Uniqueness of radial polynomial coefficients: if `p : Polynomial ℝ` agrees with
`flightGamma d c lam n` at `r^2` for every `r ≥ 0`, then `p = flightGammaPoly d c lam n`. -/
theorem eq_flightGammaPoly_of_eval_sq_eq {d : ℕ} {c lam : ℝ} {n : ℕ} {p : Polynomial ℝ}
    (hp : ∀ r : ℝ, 0 ≤ r → p.eval (r ^ 2) = flightGamma d c lam n r) :
    p = flightGammaPoly d c lam n := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hinj : Function.Injective fun m : ℕ ↦ (m : ℝ) ^ 2 := fun a b hab ↦ by
    have hsq : (a : ℝ) = (b : ℝ) :=
      (sq_eq_sq₀ (Nat.cast_nonneg a) (Nat.cast_nonneg b)).mp hab
    exact_mod_cast hsq
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨m, rfl⟩
  exact hp m (Nat.cast_nonneg m)

private lemma flightTheta_at_zero_of_two_le (d : ℕ) (c : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    flightTheta d c k 0 = 0 := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · exact flightTheta_two_mul d c j 0
  · have hj : 2 * j ≠ 0 := by omega
    rw [flightTheta_two_mul_add_one, mul_zero, zero_pow hj, mul_zero]

/-- Evaluating `flightGamma d c lam n` at `r = 0` (`n ≥ 1`) gives `lam ^ (n - 1)`. -/
@[simp]
theorem flightGamma_at_zero (d : ℕ) (c lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    flightGamma d c lam n 0 = lam ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 ≤ m + 2 := by omega
    rw [flightGamma_of_two_le d c lam h2, flightTheta_at_zero_of_two_le d c h2, zero_add]
    have hsplit : ∑ k ∈ Finset.Icc 1 (m + 2 - 1),
        flightGamma d c lam (m + 2 - k) 0 * flightTheta d c k 0 =
        flightGamma d c lam (m + 1) 0 := by
      have hsub : m + 2 - 1 = m + 1 := by omega
      rw [hsub, ← Finset.insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ m + 1),
        Finset.sum_insert (by simp)]
      have hrest : ∑ k ∈ Finset.Icc (1 + 1) (m + 1),
          flightGamma d c lam (m + 2 - k) 0 * flightTheta d c k 0 = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [flightTheta_at_zero_of_two_le d c (Finset.mem_Icc.mp hk).1, mul_zero]
      rw [hrest, add_zero, flightTheta_one, mul_one]
      rfl
    rw [hsplit, ih (by omega)]
    simp [pow_succ']

/-- For `n ≥ 1`, the constant coefficient of `flightGammaPoly d c lam n` equals `lam ^ (n - 1)`. -/
@[simp]
theorem coeff_flightGammaPoly_zero (d : ℕ) (c lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (flightGammaPoly d c lam n).coeff 0 = lam ^ (n - 1) := by
  rw [Polynomial.coeff_zero_eq_eval_zero, ← zero_pow two_ne_zero, ← flightGamma_def,
    flightGamma_at_zero d c lam hn]

/-! ### Sharp coefficient and value bounds for `flightGammaPoly` and `flightGamma` -/

section MajorantBounds

private def polyAbsEval (p : Polynomial ℝ) (s : ℝ) : ℝ :=
  p.sum fun k a ↦ |a| * s ^ k

private lemma polyAbsEval_eq_sum_range (p : Polynomial ℝ) (s : ℝ) {N : ℕ}
    (hN : p.natDegree < N) :
    polyAbsEval p s = ∑ k ∈ Finset.range N, |p.coeff k| * s ^ k :=
  Polynomial.sum_over_range' p (fun k ↦ by simp) N hN

private lemma polyAbsEval_nonneg (p : Polynomial ℝ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ polyAbsEval p s := by
  rw [polyAbsEval_eq_sum_range p s (Nat.lt_succ_self _)]
  exact Finset.sum_nonneg fun k _ ↦ by positivity

private lemma polyAbsEval_zero (s : ℝ) : polyAbsEval 0 s = 0 := by
  simp [polyAbsEval]

private lemma polyAbsEval_one (s : ℝ) : polyAbsEval 1 s = 1 := by
  rw [polyAbsEval_eq_sum_range 1 s (by simp : (1 : Polynomial ℝ).natDegree < 1)]
  simp

private lemma polyAbsEval_C_mul_X_pow (a : ℝ) (k : ℕ) (s : ℝ) :
    polyAbsEval (Polynomial.C a * Polynomial.X ^ k) s = |a| * s ^ k := by
  rw [Polynomial.C_mul_X_pow_eq_monomial, polyAbsEval,
    Polynomial.sum_monomial_index a (fun k a ↦ |a| * s ^ k) (by simp)]

private lemma polyAbsEval_add_le (p q : Polynomial ℝ) {s : ℝ} (hs : 0 ≤ s) :
    polyAbsEval (p + q) s ≤ polyAbsEval p s + polyAbsEval q s := by
  let N := max p.natDegree q.natDegree + 1
  have hpq : (p + q).natDegree < N := Nat.lt_succ_of_le (Polynomial.natDegree_add_le p q)
  have hp : p.natDegree < N := Nat.lt_succ_of_le (le_max_left _ _)
  have hq : q.natDegree < N := Nat.lt_succ_of_le (le_max_right _ _)
  rw [polyAbsEval_eq_sum_range (p + q) s hpq, polyAbsEval_eq_sum_range p s hp,
    polyAbsEval_eq_sum_range q s hq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Polynomial.coeff_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hs k)

private lemma polyAbsEval_sum_le {ι : Type*} (t : Finset ι) (f : ι → Polynomial ℝ) {s : ℝ}
    (hs : 0 ≤ s) :
    polyAbsEval (∑ i ∈ t, f i) s ≤ ∑ i ∈ t, polyAbsEval (f i) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [polyAbsEval_zero]
  | insert i t hit ih =>
    rw [Finset.sum_insert hit, Finset.sum_insert hit]
    exact (polyAbsEval_add_le _ _ hs).trans (add_le_add_right ih _)

private lemma polyAbsEval_C_mul (a : ℝ) (p : Polynomial ℝ) (s : ℝ) :
    polyAbsEval (Polynomial.C a * p) s = |a| * polyAbsEval p s := by
  let N := p.natDegree + 1
  have hap : (Polynomial.C a * p).natDegree < N :=
    Nat.lt_succ_of_le (Polynomial.natDegree_C_mul_le a p)
  rw [polyAbsEval_eq_sum_range _ s hap, polyAbsEval_eq_sum_range p s (Nat.lt_succ_self _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coeff_C_mul, abs_mul, mul_assoc]

private lemma polyAbsEval_mul_le (p q : Polynomial ℝ) {s : ℝ} (hs : 0 ≤ s) :
    polyAbsEval (p * q) s ≤ polyAbsEval p s * polyAbsEval q s := by
  have hexp : p * q = ∑ i ∈ Finset.range (p.natDegree + 1),
      ∑ j ∈ Finset.range (q.natDegree + 1),
        Polynomial.C (p.coeff i * q.coeff j) * Polynomial.X ^ (i + j) := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p, Polynomial.as_sum_range_C_mul_X_pow q]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.C_mul, pow_add]
    ring
  calc
    polyAbsEval (p * q) s ≤ ∑ i ∈ Finset.range (p.natDegree + 1),
        polyAbsEval (∑ j ∈ Finset.range (q.natDegree + 1),
          Polynomial.C (p.coeff i * q.coeff j) * Polynomial.X ^ (i + j)) s := by
      rw [hexp]
      exact polyAbsEval_sum_le _ _ hs
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1),
          ∑ j ∈ Finset.range (q.natDegree + 1),
            polyAbsEval (Polynomial.C (p.coeff i * q.coeff j) * Polynomial.X ^ (i + j)) s :=
      Finset.sum_le_sum fun i _ ↦ polyAbsEval_sum_le _ _ hs
    _ = polyAbsEval p s * polyAbsEval q s := by
      rw [polyAbsEval_eq_sum_range p s (Nat.lt_succ_self _),
        polyAbsEval_eq_sum_range q s (Nat.lt_succ_self _), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [polyAbsEval_C_mul_X_pow, abs_mul, pow_add]
      ring

private lemma polyAbsEval_flightThetaPoly_le {d : ℕ} (hd : 1 ≤ d) (c : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (k : ℕ) :
    polyAbsEval (flightThetaPoly d c (2 * k + 1)) (R ^ 2) ≤ (|c| * R) ^ (2 * k) := by
  rw [flightThetaPoly_two_mul_add_one, polyAbsEval_C_mul_X_pow]
  have hratio_nonneg : 0 ≤ (ascPochhammer ℝ k).eval (1 / 2) /
      (ascPochhammer ℝ k).eval ((d : ℝ) / 2) := ascPochhammer_half_div_nonneg d k
  have hratio_le : (ascPochhammer ℝ k).eval (1 / 2) /
      (ascPochhammer ℝ k).eval ((d : ℝ) / 2) ≤ 1 := ascPochhammer_half_div_le_one hd k
  rw [abs_mul, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg hratio_nonneg, abs_pow,
    ← pow_mul, mul_pow]
  have hpow_nonneg : 0 ≤ |c| ^ (2 * k) * R ^ (2 * k) := by positivity
  calc
    (ascPochhammer ℝ k).eval (1 / 2) / (ascPochhammer ℝ k).eval ((d : ℝ) / 2) *
        |c| ^ (2 * k) * R ^ (2 * k) =
        ((ascPochhammer ℝ k).eval (1 / 2) / (ascPochhammer ℝ k).eval ((d : ℝ) / 2)) *
          (|c| ^ (2 * k) * R ^ (2 * k)) := by ring
    _ ≤ 1 * (|c| ^ (2 * k) * R ^ (2 * k)) :=
      mul_le_mul_of_nonneg_right hratio_le hpow_nonneg
    _ = |c| ^ (2 * k) * R ^ (2 * k) := one_mul _

private lemma sub_mul_geom_sum_two (x y : ℝ) (m : ℕ) :
    (x - y) * ∑ j ∈ Finset.range m, x ^ (m - 1 - j) * y ^ j = x ^ m - y ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : ∑ j ∈ Finset.range (m + 1), x ^ (m - j) * y ^ j =
        x * (∑ j ∈ Finset.range m, x ^ (m - 1 - j) * y ^ j) + y ^ m := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hexp : m - j = m - 1 - j + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [Nat.add_sub_cancel, hsplit]
    calc
      (x - y) * (x * ∑ j ∈ Finset.range m, x ^ (m - 1 - j) * y ^ j + y ^ m) =
          x * ((x - y) * ∑ j ∈ Finset.range m, x ^ (m - 1 - j) * y ^ j) + (x - y) * y ^ m := by
        ring
      _ = x * (x ^ m - y ^ m) + (x - y) * y ^ m := by rw [ih]
      _ = x ^ (m + 1) - y ^ (m + 1) := by ring

/-- **Sharp coefficient-sum bound for `flightGammaPoly`.** In positive dimension `d ≥ 1`, for
every `n ≥ 1` and `R ≥ 0`, the weighted `ℓ¹` sum of the coefficients of `flightGammaPoly d c lam n`
is bounded by `(|lam| + |c| * R) ^ (n - 1)`. -/
theorem sum_abs_coeff_flightGammaPoly_mul_pow_le {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n)
    (c lam : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
      |(flightGammaPoly d c lam n).coeff k| * R ^ (2 * k) ≤
      (|lam| + |c| * R) ^ (n - 1) := by
  suffices hmain : ∀ m : ℕ, 1 ≤ m →
      polyAbsEval (flightGammaPoly d c lam m) (R ^ 2) ≤ (|lam| + |c| * R) ^ (m - 1) by
    have hdeg := Nat.lt_succ_of_le (natDegree_flightGammaPoly_le d c lam hn)
    have hsum := polyAbsEval_eq_sum_range (flightGammaPoly d c lam n) (R ^ 2) hdeg
    simp_rw [← pow_mul] at hsum
    exact hsum ▸ hmain n hn
  intro m hm
  set u : ℝ := |lam|
  set v : ℝ := |c| * R
  set A : ℝ := u + v
  have hu : 0 ≤ u := abs_nonneg lam
  have hv : 0 ≤ v := mul_nonneg (abs_nonneg c) hR
  have hA : 0 ≤ A := add_nonneg hu hv
  have hs : 0 ≤ R ^ 2 := sq_nonneg R
  have huA : u * A ≤ A ^ 2 - v ^ 2 := by
    have hdiff : A ^ 2 - v ^ 2 - u * A = u * v := by
      dsimp [A]
      ring
    linarith [hdiff, mul_nonneg hu hv]
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      simp [polyAbsEval_one]
    · rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
      · have hr : 1 ≤ r := by omega
        rw [flightGammaPoly_two_mul d c lam hr, polyAbsEval_C_mul]
        have hsum_le : polyAbsEval
            (∑ k ∈ Finset.range r,
              flightGammaPoly d c lam (2 * r - 2 * k - 1) * flightThetaPoly d c (2 * k + 1))
            (R ^ 2) ≤
            ∑ k ∈ Finset.range r, (A ^ 2) ^ (r - 1 - k) * (v ^ 2) ^ k := by
          refine (polyAbsEval_sum_le _ _ hs).trans (Finset.sum_le_sum fun k hk ↦ ?_)
          rw [Finset.mem_range] at hk
          refine (polyAbsEval_mul_le _ _ hs).trans ?_
          have h1 := ih (2 * r - 2 * k - 1) (by omega) (by omega)
          have h2 := polyAbsEval_flightThetaPoly_le hd c hR k
          have hexp1 : 2 * r - 2 * k - 1 - 1 = 2 * (r - 1 - k) := by omega
          rw [hexp1, pow_mul] at h1
          rw [pow_mul] at h2
          exact mul_le_mul h1 h2 (polyAbsEval_nonneg _ hs) (by positivity)
        have hG_nonneg : 0 ≤ ∑ k ∈ Finset.range r, (A ^ 2) ^ (r - 1 - k) * (v ^ 2) ^ k :=
          Finset.sum_nonneg fun k _ ↦ by positivity
        have hstep1 : u * polyAbsEval
            (∑ k ∈ Finset.range r,
              flightGammaPoly d c lam (2 * r - 2 * k - 1) * flightThetaPoly d c (2 * k + 1))
            (R ^ 2) ≤ u * ∑ k ∈ Finset.range r, (A ^ 2) ^ (r - 1 - k) * (v ^ 2) ^ k :=
          mul_le_mul_of_nonneg_left hsum_le hu
        refine hstep1.trans ?_
        by_cases hA0 : A = 0
        · have hu0 : u = 0 := by linarith
          simp [hu0, hA0, zero_pow (by omega : 2 * r - 1 ≠ 0)]
        · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
          refine le_of_mul_le_mul_left ?_ hA_pos
          calc
            A * (u * ∑ k ∈ Finset.range r, (A ^ 2) ^ (r - 1 - k) * (v ^ 2) ^ k) =
                (u * A) * ∑ k ∈ Finset.range r, (A ^ 2) ^ (r - 1 - k) * (v ^ 2) ^ k := by ring
            _ ≤ (A ^ 2 - v ^ 2) * ∑ k ∈ Finset.range r, (A ^ 2) ^ (r - 1 - k) * (v ^ 2) ^ k :=
              mul_le_mul_of_nonneg_right huA hG_nonneg
            _ = (A ^ 2) ^ r - (v ^ 2) ^ r := sub_mul_geom_sum_two (A ^ 2) (v ^ 2) r
            _ ≤ (A ^ 2) ^ r := sub_le_self _ (by positivity)
            _ = A * A ^ (2 * r - 1) := by
              rw [← pow_mul, ← pow_succ']
              congr 1
              omega
      · have hr : 1 ≤ r := by omega
        rw [flightGammaPoly_two_mul_add_one d c lam hr]
        refine (polyAbsEval_add_le _ _ hs).trans ?_
        rw [polyAbsEval_C_mul]
        have htheta := polyAbsEval_flightThetaPoly_le hd c hR r
        have hsum_le : polyAbsEval
            (∑ k ∈ Finset.range r,
              flightGammaPoly d c lam (2 * r - 2 * k) * flightThetaPoly d c (2 * k + 1))
            (R ^ 2) ≤
            A * ∑ k ∈ Finset.range r, (A ^ 2) ^ (r - 1 - k) * (v ^ 2) ^ k := by
          rw [Finset.mul_sum]
          refine (polyAbsEval_sum_le _ _ hs).trans (Finset.sum_le_sum fun k hk ↦ ?_)
          rw [Finset.mem_range] at hk
          refine (polyAbsEval_mul_le _ _ hs).trans ?_
          have h1 := ih (2 * r - 2 * k) (by omega) (by omega)
          have h2 := polyAbsEval_flightThetaPoly_le hd c hR k
          have hexp1 : 2 * r - 2 * k - 1 = 2 * (r - 1 - k) + 1 := by omega
          rw [hexp1, pow_succ A, pow_mul A] at h1
          rw [pow_mul] at h2
          calc
            polyAbsEval (flightGammaPoly d c lam (2 * r - 2 * k)) (R ^ 2) *
                polyAbsEval (flightThetaPoly d c (2 * k + 1)) (R ^ 2) ≤
                ((A ^ 2) ^ (r - 1 - k) * A) * (v ^ 2) ^ k :=
              mul_le_mul h1 h2 (polyAbsEval_nonneg _ hs) (by positivity)
            _ = A * ((A ^ 2) ^ (r - 1 - k) * (v ^ 2) ^ k) := by ring
        have hG_nonneg : 0 ≤ ∑ k ∈ Finset.range r, (A ^ 2) ^ (r - 1 - k) * (v ^ 2) ^ k :=
          Finset.sum_nonneg fun k _ ↦ by positivity
        calc
          polyAbsEval (flightThetaPoly d c (2 * r + 1)) (R ^ 2) +
              u * polyAbsEval
                (∑ k ∈ Finset.range r,
                  flightGammaPoly d c lam (2 * r - 2 * k) * flightThetaPoly d c (2 * k + 1))
                (R ^ 2) ≤
              v ^ (2 * r) +
                u * (A * ∑ k ∈ Finset.range r, (A ^ 2) ^ (r - 1 - k) * (v ^ 2) ^ k) :=
            add_le_add htheta (mul_le_mul_of_nonneg_left hsum_le hu)
          _ = (v ^ 2) ^ r +
                (u * A) * ∑ k ∈ Finset.range r, (A ^ 2) ^ (r - 1 - k) * (v ^ 2) ^ k := by
            rw [pow_mul]
            ring
          _ ≤ (v ^ 2) ^ r +
                (A ^ 2 - v ^ 2) * ∑ k ∈ Finset.range r, (A ^ 2) ^ (r - 1 - k) * (v ^ 2) ^ k :=
            add_le_add_right (mul_le_mul_of_nonneg_right huA hG_nonneg) _
          _ = (v ^ 2) ^ r + ((A ^ 2) ^ r - (v ^ 2) ^ r) := by
            rw [sub_mul_geom_sum_two (A ^ 2) (v ^ 2) r]
          _ = A ^ (2 * r + 1 - 1) := by
            rw [add_sub_cancel, ← pow_mul, Nat.add_sub_cancel]

/-- **Sharp individual-coefficient bound for `flightGammaPoly`.** In positive dimension `d ≥ 1`,
for every `n ≥ 1`, `k : ℕ`, and `R ≥ 0`,
`|(flightGammaPoly d c lam n).coeff k| * R^(2k) ≤ (|lam| + |c| * R)^(n - 1)`. -/
theorem abs_coeff_flightGammaPoly_mul_pow_le {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n)
    (c lam : ℝ) (k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    |(flightGammaPoly d c lam n).coeff k| * R ^ (2 * k) ≤ (|lam| + |c| * R) ^ (n - 1) := by
  by_cases hk : k < (n - 1) / 2 + 1
  · refine (Finset.single_le_sum
        (f := fun j ↦ |(flightGammaPoly d c lam n).coeff j| * R ^ (2 * j))
        (fun j _ ↦ by positivity) (Finset.mem_range.mpr hk)).trans ?_
    exact sum_abs_coeff_flightGammaPoly_mul_pow_le hd hn c lam hR
  · have hdeg : (flightGammaPoly d c lam n).natDegree < k :=
      lt_of_le_of_lt (natDegree_flightGammaPoly_le d c lam hn) (by omega)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, abs_zero, zero_mul]
    positivity

/-- **Sharp pointwise bound for `flightGamma`.** In positive dimension `d ≥ 1`, for every `n ≥ 1`
and `c, lam, r : ℝ`, `|flightGamma d c lam n r| ≤ (|lam| + |c| * |r|)^(n - 1)`. -/
theorem abs_flightGamma_le {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) (c lam r : ℝ) :
    |flightGamma d c lam n r| ≤ (|lam| + |c| * |r|) ^ (n - 1) := by
  rw [flightGamma_eq_sum_coeff d c lam hn r]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul, abs_pow]
  exact sum_abs_coeff_flightGammaPoly_mul_pow_le hd hn c lam (abs_nonneg r)

end MajorantBounds

end PaperLib.ProbabilityTheory
