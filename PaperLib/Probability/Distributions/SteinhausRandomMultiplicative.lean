module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Steinhaus Random Multiplicative Functions and Even-Moment Orthogonality

This module formalizes the Steinhaus random multiplicative function on canonical Mathlib
`MeasureTheory` and `ProbabilityTheory` carriers, together with its character orthogonality
relation, general weighted and unweighted $2k$-th moment identities, and an explicit infinite
product-space realization with positive and negative non-vacuity witnesses.

## Main declarations

- `PaperLib.ProbabilityTheory.unitCircleUniformMeasure`,
  `PaperLib.ProbabilityTheory.unitCircleUniformMeasure_def`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_unitCircleUniformMeasure`,
  `PaperLib.ProbabilityTheory.ae_norm_eq_one_unitCircleUniformMeasure`,
  `PaperLib.ProbabilityTheory.integral_unitCircleUniformMeasure`,
  `PaperLib.ProbabilityTheory.integral_pow_mul_conj_pow_unitCircleUniformMeasure`:
  canonical uniform probability measure on the complex unit circle `S¹ ⊂ ℂ` and orthogonality of
  monomials `z ^ a * (star z) ^ b`.
- `PaperLib.ProbabilityTheory.IsSteinhausRMF`,
  `PaperLib.ProbabilityTheory.isSteinhausRMF_def`,
  `PaperLib.ProbabilityTheory.IsSteinhausRMF.isProbabilityMeasure`,
  `PaperLib.ProbabilityTheory.IsSteinhausRMF.ae_norm_eq_one_of_ne_zero`,
  `PaperLib.ProbabilityTheory.IsSteinhausRMF.aemeasurable`,
  `PaperLib.ProbabilityTheory.IsSteinhausRMF.integrable`,
  `PaperLib.ProbabilityTheory.IsSteinhausRMF.integral_prime_pow_mul_conj_pow`:
  completely multiplicative complex random functions whose prime values are independent and
  uniformly distributed on the unit circle.
- `PaperLib.ProbabilityTheory.IsSteinhausRMF.integral_mul_conj_eq_ite`,
  `PaperLib.ProbabilityTheory.IsSteinhausRMF.integral_eq_ite`:
  orthogonality `∫ ω, f m ω * star (f n ω) ∂μ = if m = n ∧ m ≠ 0 then 1 else 0` for all
  `m, n : ℕ`.
- `PaperLib.ProbabilityTheory.IsSteinhausRMF.integral_norm_sum_pow_two_mul`,
  `PaperLib.ProbabilityTheory.IsSteinhausRMF.integral_norm_sum_pow_two_mul_eq_card`,
  `PaperLib.ProbabilityTheory.IsSteinhausRMF.integral_norm_div_sqrt_sum_pow_two_mul`:
  exact weighted, unweighted cardinality, and `N ^ (-1 / 2)`-normalized $2k$-th moment identities
  relating moments of finite Steinhaus sums to multiplicative product-equation solution counts.
- `PaperLib.ProbabilityTheory.steinhausSpace`,
  `PaperLib.ProbabilityTheory.nontrivial_steinhausSpace`,
  `PaperLib.ProbabilityTheory.steinhausMeasure`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_steinhausMeasure`,
  `PaperLib.ProbabilityTheory.steinhausRMF`,
  `PaperLib.ProbabilityTheory.isSteinhausRMF_steinhausRMF`,
  `PaperLib.ProbabilityTheory.exists_isSteinhausRMF`,
  `PaperLib.ProbabilityTheory.not_isSteinhausRMF_const_one`,
  `PaperLib.ProbabilityTheory.exists_not_isSteinhausRMF`:
  canonical infinite-product construction via `Measure.infinitePi` and positive/negative
  non-vacuity witnesses on a nontrivial probability space.

## References

* William Verreault, *Almost sure upper bound for sums of random multiplicative functions and
  critical chaos*, arXiv:2608.21354 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter ProbabilityTheory
open scoped Finset

namespace PaperLib.ProbabilityTheory

/-! ### Uniform Measure on the Complex Unit Circle -/

section UnitCircleUniform

private lemma isProbabilityMeasure_volume_restrict_Ioc_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) where
  measure_univ := by simp [Real.volume_Ioc]

private lemma continuous_unitCircleParam :
    Continuous (fun t : ℝ ↦ Complex.exp (2 * Real.pi * t * Complex.I)) := by
  fun_prop

private lemma measurable_unitCircleParam :
    Measurable (fun t : ℝ ↦ Complex.exp (2 * Real.pi * t * Complex.I)) :=
  continuous_unitCircleParam.measurable

/-- The canonical uniform probability measure on the complex unit circle, defined as the
pushforward of Lebesgue measure on `(0, 1]` along `t ↦ exp (2 * π * i * t)`. -/
noncomputable def unitCircleUniformMeasure : Measure ℂ :=
  (volume.restrict (Set.Ioc (0 : ℝ) 1)).map
    (fun t : ℝ ↦ Complex.exp (2 * Real.pi * t * Complex.I))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.unitCircleUniformMeasure`. -/
lemma unitCircleUniformMeasure_def :
    unitCircleUniformMeasure =
      (volume.restrict (Set.Ioc (0 : ℝ) 1)).map
        (fun t : ℝ ↦ Complex.exp (2 * Real.pi * t * Complex.I)) := by
  rfl

/-- `PaperLib.ProbabilityTheory.unitCircleUniformMeasure` is a probability measure on `ℂ`. -/
instance isProbabilityMeasure_unitCircleUniformMeasure :
    IsProbabilityMeasure unitCircleUniformMeasure := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_Ioc_zero_one
  rw [unitCircleUniformMeasure_def]
  infer_instance

/-- Almost every point with respect to `PaperLib.ProbabilityTheory.unitCircleUniformMeasure` has
modulus `1`. -/
theorem ae_norm_eq_one_unitCircleUniformMeasure :
    ∀ᵐ z ∂unitCircleUniformMeasure, ‖z‖ = 1 := by
  rw [unitCircleUniformMeasure_def,
    ae_map_iff measurable_unitCircleParam.aemeasurable
      (measurableSet_eq_fun continuous_norm.measurable measurable_const)]
  refine Eventually.of_forall fun t ↦ ?_
  have h : (2 * Real.pi * t : ℂ) * Complex.I = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    rfl
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

/-- Integration against `PaperLib.ProbabilityTheory.unitCircleUniformMeasure` equals the interval
integral over `[0, 1]` along `t ↦ exp (2 * π * i * t)`. -/
theorem integral_unitCircleUniformMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℂ → E} (hg : AEStronglyMeasurable g unitCircleUniformMeasure) :
    ∫ z, g z ∂unitCircleUniformMeasure =
      ∫ t in (0 : ℝ)..1, g (Complex.exp (2 * Real.pi * t * Complex.I)) := by
  have hg' : AEStronglyMeasurable g
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).map
        (fun t : ℝ ↦ Complex.exp (2 * Real.pi * t * Complex.I))) := by
    simpa [unitCircleUniformMeasure_def] using hg
  rw [unitCircleUniformMeasure_def, integral_map measurable_unitCircleParam.aemeasurable hg',
    ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]

/-- Character orthogonality on the complex unit circle: the integral of `z ^ a * (star z) ^ b`
against `PaperLib.ProbabilityTheory.unitCircleUniformMeasure` equals `1` if `a = b` and `0`
otherwise. -/
theorem integral_pow_mul_conj_pow_unitCircleUniformMeasure (a b : ℕ) :
    ∫ z : ℂ, z ^ a * (star z) ^ b ∂unitCircleUniformMeasure = if a = b then 1 else 0 := by
  have hcont : Continuous (fun z : ℂ ↦ z ^ a * (star z) ^ b) := by fun_prop
  rw [integral_unitCircleUniformMeasure hcont.aestronglyMeasurable]
  have hrew : ∀ t : ℝ,
      (Complex.exp (2 * Real.pi * t * Complex.I)) ^ a *
        (star (Complex.exp (2 * Real.pi * t * Complex.I))) ^ b =
        Complex.exp ((((a : ℂ) - (b : ℂ)) * (2 * Real.pi * Complex.I)) * (t : ℂ)) := by
    intro t
    have hstar : star (Complex.exp (2 * Real.pi * t * Complex.I)) =
        Complex.exp (-(2 * Real.pi * t * Complex.I)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hstar, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    ring
  simp_rw [hrew]
  split_ifs with hab
  · subst hab
    simp
  · set c : ℂ := ((a : ℂ) - (b : ℂ)) * (2 * Real.pi * Complex.I)
    have hsub : (a : ℂ) - (b : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
    have hc : c ≠ 0 := by
      refine mul_ne_zero hsub ?_
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [integral_exp_mul_complex hc]
    have hexp1 : Complex.exp (c * (1 : ℝ)) = 1 := by
      have hcast : c * (1 : ℝ) = (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        simp [c]
      rw [hcast]
      exact Complex.exp_int_mul_two_pi_mul_I ((a : ℤ) - (b : ℤ))
    rw [hexp1]
    simp

end UnitCircleUniform

/-! ### Steinhaus Random Multiplicative Functions -/

section IsSteinhausRMF

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ}

/-- A family `f : ℕ → Ω → ℂ` on `(Ω, μ)` is a *Steinhaus random multiplicative function* if
`f · ω` is completely multiplicative with `f 0 ω = 0` and `f 1 ω = 1`, each prime value `f p` is
a.e.-measurable with law `PaperLib.ProbabilityTheory.unitCircleUniformMeasure`, and the prime
values `(f p)_{p prime}` are mutually independent. -/
@[expose] def IsSteinhausRMF (μ : Measure Ω) (f : ℕ → Ω → ℂ) : Prop :=
  (∀ ω, f 0 ω = 0) ∧
  (∀ ω, f 1 ω = 1) ∧
  (∀ ω m n, f (m * n) ω = f m ω * f n ω) ∧
  (∀ p : ℕ, p.Prime → AEMeasurable (f p) μ) ∧
  (∀ p : ℕ, p.Prime → μ.map (f p) = unitCircleUniformMeasure) ∧
  iIndepFun (fun p : {p : ℕ // p.Prime} ↦ f p.val) μ

/-- Definitional characterization of `PaperLib.ProbabilityTheory.IsSteinhausRMF`. -/
lemma isSteinhausRMF_def :
    IsSteinhausRMF μ f ↔
      (∀ ω, f 0 ω = 0) ∧
      (∀ ω, f 1 ω = 1) ∧
      (∀ ω m n, f (m * n) ω = f m ω * f n ω) ∧
      (∀ p : ℕ, p.Prime → AEMeasurable (f p) μ) ∧
      (∀ p : ℕ, p.Prime → μ.map (f p) = unitCircleUniformMeasure) ∧
      iIndepFun (fun p : {p : ℕ // p.Prime} ↦ f p.val) μ :=
  Iff.rfl

/-- A Steinhaus random multiplicative function vanishes at `0`. -/
lemma IsSteinhausRMF.map_zero (hf : IsSteinhausRMF μ f) (ω : Ω) : f 0 ω = 0 :=
  hf.1 ω

/-- A Steinhaus random multiplicative function evaluates to `1` at `1`. -/
lemma IsSteinhausRMF.map_one (hf : IsSteinhausRMF μ f) (ω : Ω) : f 1 ω = 1 :=
  hf.2.1 ω

/-- Complete multiplicativity of a Steinhaus random multiplicative function. -/
lemma IsSteinhausRMF.map_mul (hf : IsSteinhausRMF μ f) (ω : Ω) (m n : ℕ) :
    f (m * n) ω = f m ω * f n ω :=
  hf.2.2.1 ω m n

/-- Prime values of a Steinhaus random multiplicative function are a.e.-measurable. -/
lemma IsSteinhausRMF.aemeasurable_prime (hf : IsSteinhausRMF μ f) {p : ℕ} (hp : p.Prime) :
    AEMeasurable (f p) μ :=
  hf.2.2.2.1 p hp

/-- Prime values of a Steinhaus random multiplicative function are uniformly distributed on the
complex unit circle. -/
lemma IsSteinhausRMF.map_prime (hf : IsSteinhausRMF μ f) {p : ℕ} (hp : p.Prime) :
    μ.map (f p) = unitCircleUniformMeasure :=
  hf.2.2.2.2.1 p hp

/-- The prime values of a Steinhaus random multiplicative function are mutually independent. -/
lemma IsSteinhausRMF.iIndepFun (hf : IsSteinhausRMF μ f) :
    _root_.ProbabilityTheory.iIndepFun (fun p : {p : ℕ // p.Prime} ↦ f p.val) μ :=
  hf.2.2.2.2.2

/-- The ambient measure of a Steinhaus random multiplicative function is automatically a
probability measure. -/
theorem IsSteinhausRMF.isProbabilityMeasure (hf : IsSteinhausRMF μ f) :
    IsProbabilityMeasure μ := by
  constructor
  have h2 := hf.map_prime Nat.prime_two
  have hm2 := hf.aemeasurable_prime Nat.prime_two
  have h1 : (μ.map (f 2)) Set.univ = 1 := by rw [h2, measure_univ]
  rwa [Measure.map_apply_of_aemeasurable hm2 MeasurableSet.univ, Set.preimage_univ] at h1

/-- Complete multiplicativity of a Steinhaus random multiplicative function on natural powers. -/
lemma IsSteinhausRMF.map_pow (hf : IsSteinhausRMF μ f) (ω : Ω) (n k : ℕ) :
    f (n ^ k) ω = (f n ω) ^ k := by
  induction k with
  | zero => simp [hf.map_one]
  | succ k ih => rw [pow_succ, pow_succ, hf.map_mul, ih]

/-- Complete multiplicativity of a Steinhaus random multiplicative function on finite products. -/
lemma IsSteinhausRMF.map_prod {ι : Type*} (hf : IsSteinhausRMF μ f) (ω : Ω)
    (s : Finset ι) (g : ι → ℕ) :
    f (∏ i ∈ s, g i) ω = ∏ i ∈ s, f (g i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf.map_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hf.map_mul, ih]

/-- Prime-power factorization of `f n ω` for `n ≠ 0`. -/
theorem IsSteinhausRMF.eq_prod_primeFactors (hf : IsSteinhausRMF μ f) {n : ℕ} (hn : n ≠ 0)
    (ω : Ω) :
    f n ω = ∏ p ∈ n.primeFactors, (f p ω) ^ (n.factorization p) := by
  have hfac : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
    rw [← Nat.support_factorization, ← Finsupp.prod]
    exact Nat.prod_factorization_pow_eq_self hn
  conv_lhs => rw [← hfac]
  rw [hf.map_prod]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  exact hf.map_pow ω p (n.factorization p)

/-- Prime-power factorization of `f n ω` over any finite superset `S ⊇ n.primeFactors` (`n ≠ 0`). -/
theorem IsSteinhausRMF.eq_prod_of_primeFactors_subset (hf : IsSteinhausRMF μ f)
    {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : n.primeFactors ⊆ S) (ω : Ω) :
    f n ω = ∏ p ∈ S, (f p ω) ^ (n.factorization p) := by
  rw [hf.eq_prod_primeFactors hn ω]
  refine Finset.prod_subset hS fun p _ hp_not ↦ ?_
  have hzero : n.factorization p = 0 := by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp_not
  rw [hzero, pow_zero]

/-- For every prime `p`, `‖f p ω‖ = 1` almost surely. -/
theorem IsSteinhausRMF.ae_norm_eq_one_prime (hf : IsSteinhausRMF μ f) {p : ℕ} (hp : p.Prime) :
    ∀ᵐ ω ∂μ, ‖f p ω‖ = 1 := by
  have h := ae_norm_eq_one_unitCircleUniformMeasure
  rw [← hf.map_prime hp,
    ae_map_iff (hf.aemeasurable_prime hp)
      (measurableSet_eq_fun continuous_norm.measurable measurable_const)] at h
  exact h

/-- For every nonzero natural number `n`, `‖f n ω‖ = 1` almost surely. -/
theorem IsSteinhausRMF.ae_norm_eq_one_of_ne_zero (hf : IsSteinhausRMF μ f) {n : ℕ} (hn : n ≠ 0) :
    ∀ᵐ ω ∂μ, ‖f n ω‖ = 1 := by
  have hall : ∀ᵐ ω ∂μ, ∀ p ∈ n.primeFactors, ‖f p ω‖ = 1 :=
    (ae_ball_iff n.primeFactors.countable_toSet).mpr fun p hp ↦
      hf.ae_norm_eq_one_prime (Nat.prime_of_mem_primeFactors hp)
  filter_upwards [hall] with ω hω
  rw [hf.eq_prod_primeFactors hn ω, norm_prod]
  refine Finset.prod_eq_one fun p hp ↦ ?_
  rw [norm_pow, hω p hp, one_pow]

/-- For every natural number `n`, `‖f n ω‖ ≤ 1` almost surely. -/
theorem IsSteinhausRMF.ae_norm_le_one (hf : IsSteinhausRMF μ f) (n : ℕ) :
    ∀ᵐ ω ∂μ, ‖f n ω‖ ≤ 1 := by
  by_cases hn : n = 0
  · subst hn
    exact Eventually.of_forall fun ω ↦ by simp [hf.map_zero]
  · filter_upwards [hf.ae_norm_eq_one_of_ne_zero hn] with ω hω
    exact hω.le

/-- Every value `f n` (`n : ℕ`) of a Steinhaus random multiplicative function is a.e.-measurable. -/
theorem IsSteinhausRMF.aemeasurable (hf : IsSteinhausRMF μ f) (n : ℕ) :
    AEMeasurable (f n) μ := by
  by_cases hn : n = 0
  · subst hn
    have h0 : f 0 = fun _ ↦ (0 : ℂ) := funext hf.map_zero
    rw [h0]
    exact aemeasurable_const
  · have hfn : f n = fun ω ↦ ∏ p ∈ n.primeFactors, (f p ω) ^ (n.factorization p) :=
      funext (hf.eq_prod_primeFactors hn)
    rw [hfn]
    refine (Finset.aestronglyMeasurable_fun_prod n.primeFactors fun p hp ↦ ?_).aemeasurable
    exact ((hf.aemeasurable_prime (Nat.prime_of_mem_primeFactors hp)).pow_const
      (n.factorization p)).aestronglyMeasurable

/-- Every value `f n` (`n : ℕ`) of a Steinhaus random multiplicative function is integrable. -/
theorem IsSteinhausRMF.integrable (hf : IsSteinhausRMF μ f) (n : ℕ) :
    Integrable (f n) μ := by
  have : IsProbabilityMeasure μ := hf.isProbabilityMeasure
  exact Integrable.of_bound (hf.aemeasurable n).aestronglyMeasurable 1 (hf.ae_norm_le_one n)

/-- Products `f m ω * star (f n ω)` of a Steinhaus random multiplicative function are integrable. -/
theorem IsSteinhausRMF.integrable_mul_conj (hf : IsSteinhausRMF μ f) (m n : ℕ) :
    Integrable (fun ω ↦ f m ω * star (f n ω)) μ := by
  have : IsProbabilityMeasure μ := hf.isProbabilityMeasure
  refine Integrable.of_bound
    ((hf.aemeasurable m).aestronglyMeasurable.mul
      (continuous_star.comp_aestronglyMeasurable (hf.aemeasurable n).aestronglyMeasurable)) 1 ?_
  filter_upwards [hf.ae_norm_le_one m, hf.ae_norm_le_one n] with ω hm hn
  rw [norm_mul, norm_star]
  calc ‖f m ω‖ * ‖f n ω‖
      ≤ 1 * 1 := mul_le_mul hm hn (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Single-prime character orthogonality for a Steinhaus random multiplicative function. -/
theorem IsSteinhausRMF.integral_prime_pow_mul_conj_pow (hf : IsSteinhausRMF μ f)
    {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    ∫ ω, (f p ω) ^ a * (star (f p ω)) ^ b ∂μ = if a = b then 1 else 0 := by
  have hcont : Continuous (fun z : ℂ ↦ z ^ a * (star z) ^ b) := by fun_prop
  have hmap := integral_map (hf.aemeasurable_prime hp) hcont.aestronglyMeasurable
  rw [hf.map_prime hp] at hmap
  rw [← hmap]
  exact integral_pow_mul_conj_pow_unitCircleUniformMeasure a b

/-! ### Orthogonality and Even-Moment Identities -/

/-- **Orthogonality of Steinhaus random multiplicative functions**: for all `m, n : ℕ`,
`∫ ω, f m ω * star (f n ω) ∂μ = 1` if `m = n` and `m ≠ 0`, and `0` otherwise. -/
theorem IsSteinhausRMF.integral_mul_conj_eq_ite (hf : IsSteinhausRMF μ f) (m n : ℕ) :
    ∫ ω, f m ω * star (f n ω) ∂μ = if m = n ∧ m ≠ 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [hf.map_zero]
  by_cases hn : n = 0
  · subst hn
    have hfalse : ¬ (m = 0 ∧ m ≠ 0) := fun h ↦ h.2 h.1
    simp [hf.map_zero, hfalse]
  let S : Finset ℕ := m.primeFactors ∪ n.primeFactors
  have hS_prime : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpm | hpn
    · exact Nat.prime_of_mem_primeFactors hpm
    · exact Nat.prime_of_mem_primeFactors hpn
  let ι : {p : ℕ // p ∈ S} → {p : ℕ // p.Prime} := fun p ↦ ⟨p.val, hS_prime p.val p.property⟩
  have hι_inj : Function.Injective ι := fun a b hab ↦
    Subtype.ext (by simpa [ι] using congrArg Subtype.val hab)
  have hind : _root_.ProbabilityTheory.iIndepFun (fun p : {p : ℕ // p ∈ S} ↦ f p.val) μ :=
    hf.iIndepFun.precomp hι_inj
  have hprod_eq : ∀ ω, f m ω * star (f n ω) =
      ∏ p : {p : ℕ // p ∈ S},
        (f p.val ω) ^ (m.factorization p.val) * (star (f p.val ω)) ^ (n.factorization p.val) := by
    intro ω
    rw [hf.eq_prod_of_primeFactors_subset hm Finset.subset_union_left ω,
      hf.eq_prod_of_primeFactors_subset hn Finset.subset_union_right ω,
      star_prod, ← Finset.prod_mul_distrib, ← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [star_pow]
  simp_rw [hprod_eq]
  rw [hind.integral_fun_prod_comp
    (f := fun p : {p : ℕ // p ∈ S} ↦
      fun z : ℂ ↦ z ^ (m.factorization p.val) * (star z) ^ (n.factorization p.val))
    (fun p ↦ hf.aemeasurable_prime (hS_prime p.val p.property))
    (fun p ↦ (by fun_prop : Continuous fun z : ℂ ↦
      z ^ (m.factorization p.val) * (star z) ^ (n.factorization p.val)).aestronglyMeasurable)]
  have hfac_eval : ∀ p : {p : ℕ // p ∈ S},
      ∫ ω, (f p.val ω) ^ (m.factorization p.val) * (star (f p.val ω)) ^ (n.factorization p.val) ∂μ =
        if m.factorization p.val = n.factorization p.val then 1 else 0 :=
    fun p ↦ hf.integral_prime_pow_mul_conj_pow (hS_prime p.val p.property) _ _
  simp_rw [hfac_eval]
  by_cases hmn : m = n
  · subst hmn
    simp [hm]
  · have hcond : ¬ (m = n ∧ m ≠ 0) := fun h ↦ hmn h.1
    rw [ite_eq_right hcond]
    have hfac_ne : m.factorization ≠ n.factorization := fun heq ↦
      hmn (Nat.factorization_inj hm hn heq)
    obtain ⟨p, hp⟩ : ∃ p : ℕ, m.factorization p ≠ n.factorization p := by
      by_contra hall
      push Not at hall
      exact hfac_ne (Finsupp.ext hall)
    have hpS : p ∈ S := by
      by_cases hmp : m.factorization p = 0
      · have hnp : n.factorization p ≠ 0 := by rwa [hmp, ne_comm] at hp
        exact Finset.mem_union_right _
          (by rwa [← Nat.support_factorization, Finsupp.mem_support_iff])
      · exact Finset.mem_union_left _
          (by rwa [← Nat.support_factorization, Finsupp.mem_support_iff])
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨p, hpS⟩ : {p : ℕ // p ∈ S})) (ite_eq_right hp)

/-- Mean of a Steinhaus random multiplicative function: `∫ ω, f n ω ∂μ = 1` if `n = 1` and `0`
otherwise. -/
theorem IsSteinhausRMF.integral_eq_ite (hf : IsSteinhausRMF μ f) (n : ℕ) :
    ∫ ω, f n ω ∂μ = if n = 1 then 1 else 0 := by
  have h := hf.integral_mul_conj_eq_ite n 1
  simp only [hf.map_one, star_one, mul_one] at h
  rw [h]
  by_cases hn : n = 1
  · simp [hn]
  · simp [hn]

/-- **Weighted $2k$-th moment identity**: the $2k$-th moment of any finite linear combination
`∑ i ∈ s, c i * f (a i) ω` equals the weighted sum over pairs of $k$-tuples in `s` with equal
nonzero products of indices `a (x r)`. -/
theorem IsSteinhausRMF.integral_norm_sum_pow_two_mul {ι : Type*} (hf : IsSteinhausRMF μ f)
    (s : Finset ι) (a : ι → ℕ) (c : ι → ℂ) (k : ℕ) :
    ((∫ ω, ‖∑ i ∈ s, c i * f (a i) ω‖ ^ (2 * k) ∂μ : ℝ) : ℂ) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin k ↦ s),
        ∑ y ∈ Fintype.piFinset (fun _ : Fin k ↦ s),
          if (∏ r : Fin k, a (x r)) = (∏ r : Fin k, a (y r)) ∧ (∏ r : Fin k, a (x r)) ≠ 0 then
            (∏ r : Fin k, c (x r)) * star (∏ r : Fin k, c (y r))
          else 0 := by
  rw [show ((∫ ω, ‖∑ i ∈ s, c i * f (a i) ω‖ ^ (2 * k) ∂μ : ℝ) : ℂ) =
      ∫ ω, ((‖∑ i ∈ s, c i * f (a i) ω‖ ^ (2 * k) : ℝ) : ℂ) ∂μ from
    (integral_ofReal (𝕜 := ℂ)).symm]
  let T : Finset (Fin k → ι) := Fintype.piFinset (fun _ : Fin k ↦ s)
  have hpoint : ∀ ω : Ω,
      ((‖∑ i ∈ s, c i * f (a i) ω‖ ^ (2 * k) : ℝ) : ℂ) =
        ∑ x ∈ T, ∑ y ∈ T,
          ((∏ r : Fin k, c (x r)) * star (∏ r : Fin k, c (y r))) *
            (f (∏ r : Fin k, a (x r)) ω * star (f (∏ r : Fin k, a (y r)) ω)) := by
    intro ω
    set Z : ℂ := ∑ i ∈ s, c i * f (a i) ω
    have hnorm : ((‖Z‖ ^ (2 * k) : ℝ) : ℂ) = Z ^ k * star (Z ^ k) := by
      have hsq : ((‖Z‖ ^ 2 : ℝ) : ℂ) = Z * star Z := by
        rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
      rw [pow_mul, Complex.ofReal_pow, hsq, mul_pow, star_pow]
    have hpow : Z ^ k = ∑ x ∈ T, (∏ r : Fin k, c (x r)) * f (∏ r : Fin k, a (x r)) ω := by
      rw [Finset.sum_pow']
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.prod_mul_distrib, hf.map_prod]
    rw [hnorm, hpow, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [star_mul']
    ring
  simp_rw [hpoint]
  rw [integral_finsetSum T fun x _ ↦
    integrable_finsetSum T fun y _ ↦
      (hf.integrable_mul_conj (∏ r : Fin k, a (x r)) (∏ r : Fin k, a (y r))).const_mul _]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_finsetSum T fun y _ ↦
    (hf.integrable_mul_conj (∏ r : Fin k, a (x r)) (∏ r : Fin k, a (y r))).const_mul _]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [integral_const_mul, hf.integral_mul_conj_eq_ite]
  split_ifs <;> simp

/-- **Unweighted $2k$-th moment cardinality identity**: the $2k$-th moment of
`∑ i ∈ s, f (a i) ω` equals the number of pairs of $k$-tuples in `s` with equal nonzero products
`∏ r, a (x r) = ∏ r, a (y r) ≠ 0`. -/
theorem IsSteinhausRMF.integral_norm_sum_pow_two_mul_eq_card {ι : Type*} (hf : IsSteinhausRMF μ f)
    (s : Finset ι) (a : ι → ℕ) (k : ℕ) :
    ∫ ω, ‖∑ i ∈ s, f (a i) ω‖ ^ (2 * k) ∂μ =
      (#{p ∈ Fintype.piFinset (fun _ : Fin k ↦ s) ×ˢ Fintype.piFinset (fun _ : Fin k ↦ s) |
        (∏ r : Fin k, a (p.1 r)) = (∏ r : Fin k, a (p.2 r)) ∧
          (∏ r : Fin k, a (p.1 r)) ≠ 0} : ℝ) := by
  apply Complex.ofReal_injective
  have h1 := hf.integral_norm_sum_pow_two_mul s a (fun _ ↦ (1 : ℂ)) k
  simp only [one_mul, Finset.prod_const_one, star_one, mul_one] at h1
  rw [h1, ← Finset.sum_product', Finset.sum_boole]
  simp

/-- **Normalized $2k$-th moment identity**: for any `N > 0`, the $2k$-th moment of
`N ^ (-1 / 2) * ∑ i ∈ s, f (a i) ω` equals the product-equation solution count divided by
`N ^ k`. -/
theorem IsSteinhausRMF.integral_norm_div_sqrt_sum_pow_two_mul {ι : Type*}
    (hf : IsSteinhausRMF μ f) (s : Finset ι) (a : ι → ℕ) (k : ℕ) {N : ℕ} (hN : 0 < N) :
    ∫ ω, ‖((N : ℝ).sqrt⁻¹ : ℂ) * ∑ i ∈ s, f (a i) ω‖ ^ (2 * k) ∂μ =
      (#{p ∈ Fintype.piFinset (fun _ : Fin k ↦ s) ×ˢ Fintype.piFinset (fun _ : Fin k ↦ s) |
        (∏ r : Fin k, a (p.1 r)) = (∏ r : Fin k, a (p.2 r)) ∧
          (∏ r : Fin k, a (p.1 r)) ≠ 0} : ℝ) / (N : ℝ) ^ k := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hscale : ∀ ω,
      ‖((N : ℝ).sqrt⁻¹ : ℂ) * ∑ i ∈ s, f (a i) ω‖ ^ (2 * k) =
        ((N : ℝ) ^ k)⁻¹ * ‖∑ i ∈ s, f (a i) ω‖ ^ (2 * k) := by
    intro ω
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le,
      mul_pow, inv_pow, pow_mul, Real.sq_sqrt hN_pos.le]
  simp_rw [hscale]
  rw [integral_const_mul, hf.integral_norm_sum_pow_two_mul_eq_card s a k, div_eq_inv_mul]

end IsSteinhausRMF

/-! ### Canonical Infinite-Product Realization and Non-Vacuity Witnesses -/

section CanonicalRealization

/-- Canonical sample space `{p : ℕ // p.Prime} → ℝ` of independent real phase coordinates
indexed by all rational primes. -/
abbrev steinhausSpace : Type :=
  {p : ℕ // p.Prime} → ℝ

/-- Canonical infinite product probability measure on
`PaperLib.ProbabilityTheory.steinhausSpace` with Lebesgue marginals restricted to `(0, 1]`. -/
noncomputable def steinhausMeasure : Measure steinhausSpace :=
  Measure.infinitePi (fun _ : {p : ℕ // p.Prime} ↦ volume.restrict (Set.Ioc (0 : ℝ) 1))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.steinhausMeasure`. -/
lemma steinhausMeasure_def :
    steinhausMeasure =
      Measure.infinitePi (fun _ : {p : ℕ // p.Prime} ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  rfl

/-- `PaperLib.ProbabilityTheory.steinhausMeasure` is a probability measure on
`PaperLib.ProbabilityTheory.steinhausSpace`. -/
instance isProbabilityMeasure_steinhausMeasure :
    IsProbabilityMeasure steinhausMeasure := by
  have : ∀ _ : {p : ℕ // p.Prime}, IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    fun _ ↦ isProbabilityMeasure_volume_restrict_Ioc_zero_one
  rw [steinhausMeasure_def]
  infer_instance

/-- Canonical Steinhaus random multiplicative function on
`PaperLib.ProbabilityTheory.steinhausSpace`, sending `0 ↦ 0` and each `n ≠ 0` to
`∏ p ∈ n.primeFactors, exp (2 * π * i * ω p) ^ (v_p(n))`. -/
noncomputable def steinhausRMF (n : ℕ) (ω : steinhausSpace) : ℂ :=
  if n = 0 then 0
  else ∏ p ∈ n.primeFactors.attach,
    Complex.exp (2 * Real.pi * ω ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩ * Complex.I) ^
      (n.factorization p.val)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.steinhausRMF`. -/
lemma steinhausRMF_def (n : ℕ) (ω : steinhausSpace) :
    steinhausRMF n ω =
      if n = 0 then 0
      else ∏ p ∈ n.primeFactors.attach,
        Complex.exp (2 * Real.pi * ω ⟨p.val,
          Nat.prime_of_mem_primeFactors p.property⟩ * Complex.I) ^
          (n.factorization p.val) := by
  rfl

private noncomputable def steinhausPrimePhase (ω : steinhausSpace) (p : ℕ) : ℂ :=
  if hp : p.Prime then Complex.exp (2 * Real.pi * ω ⟨p, hp⟩ * Complex.I) else 1

private lemma steinhausRMF_eq_prod_primePhase {n : ℕ} (hn : n ≠ 0) (ω : steinhausSpace) :
    steinhausRMF n ω = ∏ p ∈ n.primeFactors, (steinhausPrimePhase ω p) ^ (n.factorization p) := by
  rw [steinhausRMF_def, ite_eq_right hn, ← Finset.prod_attach n.primeFactors]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  simp [steinhausPrimePhase, Nat.prime_of_mem_primeFactors p.property]

@[simp, grind =]
lemma steinhausRMF_zero (ω : steinhausSpace) : steinhausRMF 0 ω = 0 := by
  simp [steinhausRMF_def]

@[simp, grind =]
lemma steinhausRMF_one (ω : steinhausSpace) : steinhausRMF 1 ω = 1 := by
  simp [steinhausRMF_def]

/-- Evaluation of `PaperLib.ProbabilityTheory.steinhausRMF` at a prime `p`. -/
theorem steinhausRMF_prime {p : ℕ} (hp : p.Prime) (ω : steinhausSpace) :
    steinhausRMF p ω = Complex.exp (2 * Real.pi * ω ⟨p, hp⟩ * Complex.I) := by
  rw [steinhausRMF_eq_prod_primePhase hp.ne_zero ω, hp.primeFactors, Finset.prod_singleton,
    hp.factorization_self, pow_one]
  simp [steinhausPrimePhase, hp]

/-- Complete multiplicativity of `PaperLib.ProbabilityTheory.steinhausRMF`. -/
@[simp, grind =]
theorem steinhausRMF_mul (m n : ℕ) (ω : steinhausSpace) :
    steinhausRMF (m * n) ω = steinhausRMF m ω * steinhausRMF n ω := by
  by_cases hm : m = 0
  · subst hm
    simp
  by_cases hn : n = 0
  · subst hn
    simp
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  rw [steinhausRMF_eq_prod_primePhase hmn ω, steinhausRMF_eq_prod_primePhase hm ω,
    steinhausRMF_eq_prod_primePhase hn ω, Nat.primeFactors_mul hm hn]
  have hm_sub : ∏ p ∈ m.primeFactors, (steinhausPrimePhase ω p) ^ (m.factorization p) =
      ∏ p ∈ m.primeFactors ∪ n.primeFactors, (steinhausPrimePhase ω p) ^ (m.factorization p) := by
    refine Finset.prod_subset Finset.subset_union_left fun p _ hp_not ↦ ?_
    have hzero : m.factorization p = 0 := by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp_not
    rw [hzero, pow_zero]
  have hn_sub : ∏ p ∈ n.primeFactors, (steinhausPrimePhase ω p) ^ (n.factorization p) =
      ∏ p ∈ m.primeFactors ∪ n.primeFactors, (steinhausPrimePhase ω p) ^ (n.factorization p) := by
    refine Finset.prod_subset Finset.subset_union_right fun p _ hp_not ↦ ?_
    have hzero : n.factorization p = 0 := by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp_not
    rw [hzero, pow_zero]
  rw [hm_sub, hn_sub, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [Nat.factorization_mul hm hn, add_apply, pow_add]

/-- **Canonical Steinhaus realization**: `PaperLib.ProbabilityTheory.steinhausRMF` on
`(PaperLib.ProbabilityTheory.steinhausSpace, PaperLib.ProbabilityTheory.steinhausMeasure)`
satisfies `PaperLib.ProbabilityTheory.IsSteinhausRMF`. -/
theorem isSteinhausRMF_steinhausRMF :
    IsSteinhausRMF steinhausMeasure steinhausRMF := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_Ioc_zero_one
  refine ⟨steinhausRMF_zero, steinhausRMF_one, fun ω m n ↦ steinhausRMF_mul m n ω, ?_, ?_, ?_⟩
  · intro p hp
    have heq : steinhausRMF p =
        (fun t : ℝ ↦ Complex.exp (2 * Real.pi * t * Complex.I)) ∘
          (fun ω : steinhausSpace ↦ ω ⟨p, hp⟩) :=
      funext (steinhausRMF_prime hp)
    rw [heq]
    exact (measurable_unitCircleParam.comp
      (measurable_pi_apply (⟨p, hp⟩ : {p : ℕ // p.Prime}))).aemeasurable
  · intro p hp
    have heq : steinhausRMF p =
        (fun t : ℝ ↦ Complex.exp (2 * Real.pi * t * Complex.I)) ∘
          (fun ω : steinhausSpace ↦ ω ⟨p, hp⟩) :=
      funext (steinhausRMF_prime hp)
    rw [heq, ← Measure.map_map measurable_unitCircleParam
        (measurable_pi_apply (⟨p, hp⟩ : {p : ℕ // p.Prime})),
      steinhausMeasure_def, Measure.infinitePi_map_eval, unitCircleUniformMeasure_def]
  · have hfam : (fun p : {p : ℕ // p.Prime} ↦ steinhausRMF p.val) =
        fun p ω ↦ Complex.exp (2 * Real.pi * ω p * Complex.I) := by
      ext p ω
      exact steinhausRMF_prime p.property ω
    rw [hfam, steinhausMeasure_def]
    exact iIndepFun_infinitePi
      (P := fun _ : {p : ℕ // p.Prime} ↦ volume.restrict (Set.Ioc (0 : ℝ) 1))
      (X := fun _ t ↦ Complex.exp (2 * Real.pi * t * Complex.I))
      (fun _ ↦ measurable_unitCircleParam)

/-- Positive non-vacuity witness: there exists a Steinhaus random multiplicative function on the
nontrivial probability space
`(PaperLib.ProbabilityTheory.steinhausSpace, PaperLib.ProbabilityTheory.steinhausMeasure)`. -/
theorem exists_isSteinhausRMF :
    ∃ f : ℕ → steinhausSpace → ℂ, IsSteinhausRMF steinhausMeasure f :=
  ⟨steinhausRMF, isSteinhausRMF_steinhausRMF⟩

/-- The deterministic completely multiplicative function `n ↦ if n = 0 then 0 else 1` fails to be
a Steinhaus random multiplicative function with respect to any measure `μ`. -/
theorem not_isSteinhausRMF_const_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    ¬ IsSteinhausRMF μ (fun n _ ↦ if n = 0 then 0 else 1) := by
  intro h
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have h2 := h.integral_prime_pow_mul_conj_pow Nat.prime_two 1 0
  simp at h2

/-- Negative witness: there exists a deterministic completely multiplicative function on
`(PaperLib.ProbabilityTheory.steinhausSpace, PaperLib.ProbabilityTheory.steinhausMeasure)` that
is not a Steinhaus random multiplicative function. -/
theorem exists_not_isSteinhausRMF :
    ∃ f : ℕ → steinhausSpace → ℂ, ¬ IsSteinhausRMF steinhausMeasure f :=
  ⟨fun n _ ↦ if n = 0 then 0 else 1, not_isSteinhausRMF_const_one steinhausMeasure⟩

/-- `PaperLib.ProbabilityTheory.steinhausSpace` is nontrivial, confirming that the canonical
realization witnesses live on a non-degenerate probability space. -/
instance nontrivial_steinhausSpace : Nontrivial steinhausSpace := by
  refine ⟨⟨fun _ ↦ 0, fun _ ↦ 1, ?_⟩⟩
  intro h
  have h2 : (0 : ℝ) = 1 := congrFun h ⟨2, Nat.prime_two⟩
  exact zero_ne_one h2

end CanonicalRealization

end PaperLib.ProbabilityTheory
