module

public import PaperLib.Probability.Distributions.SteinhausRandomMultiplicative
public import TauCeti.RepresentationTheory.Compact.Haar
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.Probability.ConditionalExpectation

import PaperLib.Topology.Algebra.PontryaginDual.CompactAbelian
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Steinhaus and Rademacher Random Multiplicative Function Models

Probabilistic foundations for Steinhaus and Rademacher random multiplicative functions
$f : \mathbb{N} \to \Omega \to \mathbb{C}$, canonical realizations on $\mathbb{T}^{\mathbb{N}}$ and
$(\pm 1)^{\mathbb{N}}$, joint-law uniqueness, `IsSteinhausRMF` bridges, and non-vacuity witnesses.

## Main declarations

- `IsSteinhausRandomMult`, `IsRademacherRandomMult`, `IsRandomMultiplicative`: predicates & API.
- `canonicalSteinhaus`, `rademacherUnitMeasure`, `rademacherMeasure`, `canonicalRademacher`:
  canonical realizations on `ℕ → Circle` and `ℕ → ℤˣ`, plus sign-flip equivariance.
- `seqMap`, `IsSteinhausRandomMult.map_seqMap_eq`, `IsRademacherRandomMult.map_seqMap_eq`:
  joint-law uniqueness on `ℕ → ℂ`.
- `unitCircleUniformMeasure_eq_map_haarProb`, `IsSteinhausRandomMult.isSteinhausRMF`,
  `exists_ae_eq_isSteinhausRandomMult_of_isSteinhausRMF`, `not_isSteinhausRandomMult_const_one`,
  `not_isRademacherRandomMult_const_one`: `IsSteinhausRMF` bridges and negative witnesses.

## References

* William Verreault, *Almost sure upper bound for sums of random multiplicative functions and
  critical chaos*, arXiv:2608.21354 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Topology
open scoped ENNReal Real

namespace RandomMultiplicative

private lemma measurableSet_intUnits (s : Set ℤˣ) : MeasurableSet s :=
  ⟨Units.val '' s, MeasurableSet.of_discrete, Units.val_injective.preimage_image s⟩

private lemma measurable_of_intUnits {α : Type*} [MeasurableSpace α] (g : ℤˣ → α) :
    Measurable g := fun s _ ↦ measurableSet_intUnits (g ⁻¹' s)

private lemma measurable_intUnits_castComplex : Measurable (fun u : ℤˣ ↦ ((u : ℤ) : ℂ)) :=
  Measurable.of_discrete.comp (measurable_iff_comap_le.mpr le_rfl : Measurable (Units.val : ℤˣ → ℤ))

private def circleRetract (z : ℂ) : Circle :=
  if hz : ‖z‖ = 1 then ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩ else 1

private lemma measurable_circleRetract : Measurable circleRetract := by
  rw [Circle.measurable_iff, show (fun z : ℂ ↦ (circleRetract z : ℂ)) =
    fun z ↦ if ‖z‖ = 1 then z else 1 from funext fun z ↦ by
      by_cases hz : ‖z‖ = 1 <;> simp [circleRetract, hz]]
  exact Measurable.ite (measurable_norm (measurableSet_singleton 1)) measurable_id measurable_const

private lemma circleRetract_coe (u : Circle) : circleRetract (u : ℂ) = u :=
  Circle.ext (by simp [circleRetract])

private def nthPrime (k : ℕ) : ℕ := Nat.nth Nat.Prime k

private lemma prime_nthPrime (k : ℕ) : (nthPrime k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

private lemma nthPrime_strictMono : StrictMono nthPrime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma nthPrime_subtype_inj : Function.Injective
    (fun k : ℕ ↦ (⟨nthPrime k, prime_nthPrime k⟩ : {p : ℕ // p.Prime})) :=
  fun _ _ h ↦ nthPrime_strictMono.injective (Subtype.ext_iff.mp h)

private def primeExpFinsupp (n : ℕ) : ℕ →₀ ℤ :=
  (n.factorization.comapDomain nthPrime nthPrime_strictMono.injective.injOn).mapRange Int.ofNat rfl

private def steinhausChar (n : ℕ) : PontryaginDual (ℕ → Circle) :=
  PontryaginDual.piCircleMonomial (primeExpFinsupp n)

private lemma steinhausChar_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    steinhausChar (a * b) = steinhausChar a * steinhausChar b := by
  simp [steinhausChar, show primeExpFinsupp (a * b) = primeExpFinsupp a + primeExpFinsupp b by
    ext k; simp [primeExpFinsupp, Nat.factorization_mul ha hb]]

private lemma steinhausChar_nthPrime_apply (k : ℕ) (z : ℕ → Circle) :
    steinhausChar (nthPrime k) z = z k := by
  simp [steinhausChar, show primeExpFinsupp (nthPrime k) = Finsupp.single k 1 by
    ext j; by_cases hkj : k = j
    · subst hkj; simp [primeExpFinsupp, (prime_nthPrime k).factorization]
    · simp [primeExpFinsupp, (prime_nthPrime k).factorization, hkj]]

private lemma steinhausChar_coe_eq_prod (n : ℕ) (z : ℕ → Circle) :
    (steinhausChar n z : ℂ) =
      ∏ p ∈ n.primeFactors, (z (Nat.count Nat.Prime p) : ℂ) ^ n.factorization p := by
  rw [steinhausChar, PontryaginDual.piCircleMonomial_apply, Finsupp.prod]
  have hcoe : ((∏ k ∈ (primeExpFinsupp n).support, z k ^ primeExpFinsupp n k : Circle) : ℂ) =
      ∏ k ∈ (primeExpFinsupp n).support, ((z k ^ primeExpFinsupp n k : Circle) : ℂ) := by
    induction (primeExpFinsupp n).support using Finset.induction_on with
    | empty => simp | insert a s ha ih => simp [Finset.prod_insert ha, Circle.coe_mul, ih]
  have hk_mem : ∀ k, k ∈ (primeExpFinsupp n).support ↔ nthPrime k ∈ n.primeFactors := fun k ↦ by
    rw [Finsupp.mem_support_iff, ← Nat.support_factorization n, Finsupp.mem_support_iff]
    simp [primeExpFinsupp]
  rw [hcoe]
  refine Finset.prod_bij (fun k _ ↦ nthPrime k) (fun k hk ↦ (hk_mem k).mp hk)
    (fun _ _ _ _ h ↦ nthPrime_strictMono.injective h) (fun p hp ↦ ⟨Nat.count Nat.Prime p,
      (hk_mem _).mpr (by rwa [nthPrime, Nat.nth_count (Nat.prime_of_mem_primeFactors hp)]),
      Nat.nth_count (Nat.prime_of_mem_primeFactors hp)⟩) fun k _ ↦ ?_
  simp [primeExpFinsupp, zpow_natCast, Circle.coe_pow, nthPrime,
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]

private lemma factorization_le_one_of_squarefree {n : ℕ} (hn : Squarefree n) (p : ℕ) :
    n.factorization p ≤ 1 := by
  by_cases hp : p.Prime
  · by_contra hgt
    have hdvd : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hn.ne_zero).mpr (by omega)
    exact hp.ne_one (Nat.isUnit_iff.mp (hn p (by simpa [sq] using hdvd)))
  · simp [Nat.factorization_eq_zero_of_not_prime n hp]

/-! ### 1. Probability-Space Predicates, Projections, Norms, and Prime Expectations -/

section Models
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Predicate asserting that $f : \mathbb{N} \to \Omega \to \mathbb{C}$ is a Steinhaus random
multiplicative function under $\mu$. -/
def IsSteinhausRandomMult (μ : Measure Ω) (f : ℕ → Ω → ℂ) : Prop :=
  (∀ n, Measurable (f n)) ∧ (∀ ω, f 0 ω = 0) ∧ (∀ ω, f 1 ω = 1) ∧
    (∀ m n ω, f (m * n) ω = f m ω * f n ω) ∧ (∀ p, p.Prime → ∀ ω, ‖f p ω‖ = 1) ∧
    ProbabilityTheory.iIndepFun (fun p : {p : ℕ // p.Prime} ↦ f p.val) μ ∧
    (∀ p : {p : ℕ // p.Prime},
      Measure.map (f p.val) μ = Measure.map ((↑) : Circle → ℂ) (TauCeti.haarProb Circle))

theorem isSteinhausRandomMult_def (μ : Measure Ω) (f : ℕ → Ω → ℂ) :
    IsSteinhausRandomMult μ f = ((∀ n, Measurable (f n)) ∧ (∀ ω, f 0 ω = 0) ∧ (∀ ω, f 1 ω = 1) ∧
      (∀ m n ω, f (m * n) ω = f m ω * f n ω) ∧ (∀ p, p.Prime → ∀ ω, ‖f p ω‖ = 1) ∧
      ProbabilityTheory.iIndepFun (fun p : {p : ℕ // p.Prime} ↦ f p.val) μ ∧
      (∀ p : {p : ℕ // p.Prime}, Measure.map (f p.val) μ =
        Measure.map ((↑) : Circle → ℂ) (TauCeti.haarProb Circle))) := by rfl

@[simp, grind =] theorem isSteinhausRandomMult_iff {μ : Measure Ω} {f : ℕ → Ω → ℂ} :
    IsSteinhausRandomMult μ f ↔ (∀ n, Measurable (f n)) ∧ (∀ ω, f 0 ω = 0) ∧ (∀ ω, f 1 ω = 1) ∧
      (∀ m n ω, f (m * n) ω = f m ω * f n ω) ∧ (∀ p, p.Prime → ∀ ω, ‖f p ω‖ = 1) ∧
      ProbabilityTheory.iIndepFun (fun p : {p : ℕ // p.Prime} ↦ f p.val) μ ∧
      (∀ p : {p : ℕ // p.Prime}, Measure.map (f p.val) μ =
        Measure.map ((↑) : Circle → ℂ) (TauCeti.haarProb Circle)) := by rfl

/-- Predicate asserting that $f : \mathbb{N} \to \Omega \to \mathbb{C}$ is a Rademacher random
multiplicative function under $\mu$. -/
def IsRademacherRandomMult (μ : Measure Ω) (f : ℕ → Ω → ℂ) : Prop :=
  (∀ n, Measurable (f n)) ∧ (∀ ω, f 0 ω = 0) ∧ (∀ ω, f 1 ω = 1) ∧
    (∀ m n, Nat.Coprime m n → ∀ ω, f (m * n) ω = f m ω * f n ω) ∧
    (∀ n, ¬ Squarefree n → ∀ ω, f n ω = 0) ∧ (∀ p, p.Prime → ∀ ω, f p ω = 1 ∨ f p ω = -1) ∧
    ProbabilityTheory.iIndepFun (fun p : {p : ℕ // p.Prime} ↦ f p.val) μ ∧
    (∀ p : {p : ℕ // p.Prime},
      μ {ω | f p.val ω = 1} = (1 / 2 : ℝ≥0∞) ∧ μ {ω | f p.val ω = -1} = (1 / 2 : ℝ≥0∞))

theorem isRademacherRandomMult_def (μ : Measure Ω) (f : ℕ → Ω → ℂ) :
    IsRademacherRandomMult μ f = ((∀ n, Measurable (f n)) ∧ (∀ ω, f 0 ω = 0) ∧ (∀ ω, f 1 ω = 1) ∧
      (∀ m n, Nat.Coprime m n → ∀ ω, f (m * n) ω = f m ω * f n ω) ∧
      (∀ n, ¬ Squarefree n → ∀ ω, f n ω = 0) ∧ (∀ p, p.Prime → ∀ ω, f p ω = 1 ∨ f p ω = -1) ∧
      ProbabilityTheory.iIndepFun (fun p : {p : ℕ // p.Prime} ↦ f p.val) μ ∧
      (∀ p : {p : ℕ // p.Prime},
        μ {ω | f p.val ω = 1} = (1 / 2 : ℝ≥0∞) ∧ μ {ω | f p.val ω = -1} = (1 / 2 : ℝ≥0∞))) := by rfl

@[simp, grind =] theorem isRademacherRandomMult_iff {μ : Measure Ω} {f : ℕ → Ω → ℂ} :
    IsRademacherRandomMult μ f ↔ (∀ n, Measurable (f n)) ∧ (∀ ω, f 0 ω = 0) ∧ (∀ ω, f 1 ω = 1) ∧
      (∀ m n, Nat.Coprime m n → ∀ ω, f (m * n) ω = f m ω * f n ω) ∧
      (∀ n, ¬ Squarefree n → ∀ ω, f n ω = 0) ∧ (∀ p, p.Prime → ∀ ω, f p ω = 1 ∨ f p ω = -1) ∧
      ProbabilityTheory.iIndepFun (fun p : {p : ℕ // p.Prime} ↦ f p.val) μ ∧
      (∀ p : {p : ℕ // p.Prime},
        μ {ω | f p.val ω = 1} = (1 / 2 : ℝ≥0∞) ∧ μ {ω | f p.val ω = -1} = (1 / 2 : ℝ≥0∞)) := by rfl

/-- Unified predicate asserting that $f$ is a Steinhaus or Rademacher random multiplicative
function under $\mu$. -/
def IsRandomMultiplicative (μ : Measure Ω) (f : ℕ → Ω → ℂ) : Prop :=
  IsSteinhausRandomMult μ f ∨ IsRademacherRandomMult μ f

theorem isRandomMultiplicative_def (μ : Measure Ω) (f : ℕ → Ω → ℂ) :
    IsRandomMultiplicative μ f = (IsSteinhausRandomMult μ f ∨ IsRademacherRandomMult μ f) := by
  rfl

@[simp, grind =] theorem isRandomMultiplicative_iff {μ : Measure Ω} {f : ℕ → Ω → ℂ} :
    IsRandomMultiplicative μ f ↔ IsSteinhausRandomMult μ f ∨ IsRademacherRandomMult μ f := by rfl

namespace IsSteinhausRandomMult
variable {μ : Measure Ω} {f : ℕ → Ω → ℂ}
theorem measurable (hf : IsSteinhausRandomMult μ f) (n : ℕ) : Measurable (f n) := hf.1 n

theorem apply_zero (hf : IsSteinhausRandomMult μ f) (ω : Ω) : f 0 ω = 0 := hf.2.1 ω

theorem apply_one (hf : IsSteinhausRandomMult μ f) (ω : Ω) : f 1 ω = 1 := hf.2.2.1 ω

theorem map_mul (hf : IsSteinhausRandomMult μ f) (m n : ℕ) (ω : Ω) :
    f (m * n) ω = f m ω * f n ω := hf.2.2.2.1 m n ω

theorem norm_prime (hf : IsSteinhausRandomMult μ f) {p : ℕ} (hp : p.Prime) (ω : Ω) :
    ‖f p ω‖ = 1 := hf.2.2.2.2.1 p hp ω

theorem iIndepFun_prime (hf : IsSteinhausRandomMult μ f) :
    ProbabilityTheory.iIndepFun (fun p : {p : ℕ // p.Prime} ↦ f p.val) μ := hf.2.2.2.2.2.1

theorem map_prime (hf : IsSteinhausRandomMult μ f) {p : ℕ} (hp : p.Prime) :
    Measure.map (f p) μ = Measure.map ((↑) : Circle → ℂ) (TauCeti.haarProb Circle) :=
  hf.2.2.2.2.2.2 ⟨p, hp⟩

theorem isRandomMultiplicative (hf : IsSteinhausRandomMult μ f) : IsRandomMultiplicative μ f :=
  Or.inl hf

theorem isProbabilityMeasure (hf : IsSteinhausRandomMult μ f) : IsProbabilityMeasure μ :=
  hf.iIndepFun_prime.isProbabilityMeasure

theorem map_pow (hf : IsSteinhausRandomMult μ f) (n k : ℕ) (ω : Ω) : f (n ^ k) ω = f n ω ^ k := by
  induction k with
  | zero => simp [hf.apply_one]
  | succ k ih => rw [pow_succ, hf.map_mul, ih, pow_succ]

theorem map_prod {ι : Type*} (hf : IsSteinhausRandomMult μ f) (s : Finset ι) (g : ι → ℕ) (ω : Ω) :
    f (∏ i ∈ s, g i) ω = ∏ i ∈ s, f (g i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf.apply_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, hf.map_mul, ih, Finset.prod_insert ha]

/-- Prime-factorization formula `f n ω = ∏ p ∈ n.primeFactors, f p ω ^ n.factorization p`. -/
theorem eq_prod_primeFactors (hf : IsSteinhausRandomMult μ f) {n : ℕ} (hn : n ≠ 0) (ω : Ω) :
    f n ω = ∏ p ∈ n.primeFactors, f p ω ^ n.factorization p := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization, hf.map_prod]
  exact Finset.prod_congr rfl fun p _ ↦ hf.map_pow p _ ω

/-- Every positive integer `n` satisfies `‖f n ω‖ = 1` in the Steinhaus model. -/
theorem norm_eq_one_of_pos (hf : IsSteinhausRandomMult μ f) {n : ℕ} (hn : 0 < n) (ω : Ω) :
    ‖f n ω‖ = 1 := by
  rw [hf.eq_prod_primeFactors hn.ne', norm_prod]; exact Finset.prod_eq_one fun _ hp ↦ by
    rw [norm_pow, hf.norm_prime (Nat.prime_of_mem_primeFactors hp), one_pow]

/-- Pointwise bound `‖f n ω‖ ≤ 1` for all `n : ℕ` in the Steinhaus model. -/
theorem norm_le_one (hf : IsSteinhausRandomMult μ f) (n : ℕ) (ω : Ω) : ‖f n ω‖ ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn; · simp [hf.apply_zero]
  exact (hf.norm_eq_one_of_pos (Nat.pos_of_ne_zero hn) ω).le

/-- Vanishing of positive prime-power moments $\int (f(p))^k\,d\mu = 0$ for prime $p$ and
$k \ge 1$ in the Steinhaus model. -/
theorem integral_prime_pow_eq_zero (hf : IsSteinhausRandomMult μ f) {p k : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) : ∫ ω, f p ω ^ k ∂μ = 0 := by
  have hint : ∫ ω, f p ω ^ k ∂μ = ∫ u : Circle, (u : ℂ) ^ k ∂TauCeti.haarProb Circle := by
    rw [← integral_map (hf.measurable p).aemeasurable (continuous_pow k).aestronglyMeasurable,
      show Measure.map (f p) μ =
          Measure.map (fun u : Circle ↦ (u : ℂ)) (TauCeti.haarProb Circle) from hf.map_prime hp,
      integral_map Circle.measurable_coe.aemeasurable (continuous_pow k).aestronglyMeasurable]
  rw [hint]; set I : ℂ := ∫ u : Circle, (u : ℂ) ^ k ∂TauCeti.haarProb Circle
  let u₀ : Circle := Circle.exp (Real.pi / (k : ℝ))
  have hu₀ : (u₀ : ℂ) ^ k = -1 := by
    rw [← Circle.coe_pow, ← zpow_natCast, ← Circle.exp_zsmul, zsmul_eq_mul, Int.cast_natCast,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)), Circle.coe_exp, Complex.exp_pi_mul_I]
  have hshift := integral_mul_left_eq_self (fun u : Circle ↦ (u : ℂ) ^ k) u₀
    (μ := TauCeti.haarProb Circle)
  simp_rw [show ∀ u : Circle, ((u₀ * u : Circle) : ℂ) ^ k = -((u : ℂ) ^ k) from
    fun u ↦ by rw [Circle.coe_mul, mul_pow, hu₀, neg_one_mul], integral_neg] at hshift
  exact (mul_eq_zero.mp (show (2 : ℂ) * I = 0 by linear_combination -hshift)).resolve_left
    two_ne_zero
end IsSteinhausRandomMult

namespace IsRademacherRandomMult
variable {μ : Measure Ω} {f : ℕ → Ω → ℂ}
theorem measurable (hf : IsRademacherRandomMult μ f) (n : ℕ) : Measurable (f n) := hf.1 n

theorem apply_zero (hf : IsRademacherRandomMult μ f) (ω : Ω) : f 0 ω = 0 := hf.2.1 ω

theorem apply_one (hf : IsRademacherRandomMult μ f) (ω : Ω) : f 1 ω = 1 := hf.2.2.1 ω

theorem map_mul_of_coprime (hf : IsRademacherRandomMult μ f) {m n : ℕ} (hmn : Nat.Coprime m n)
    (ω : Ω) : f (m * n) ω = f m ω * f n ω := hf.2.2.2.1 m n hmn ω

theorem apply_of_not_squarefree (hf : IsRademacherRandomMult μ f) {n : ℕ} (hn : ¬ Squarefree n)
    (ω : Ω) : f n ω = 0 := hf.2.2.2.2.1 n hn ω

theorem prime_eq_one_or_neg_one (hf : IsRademacherRandomMult μ f) {p : ℕ} (hp : p.Prime) (ω : Ω) :
    f p ω = 1 ∨ f p ω = -1 := hf.2.2.2.2.2.1 p hp ω

theorem norm_prime (hf : IsRademacherRandomMult μ f) {p : ℕ} (hp : p.Prime) (ω : Ω) :
    ‖f p ω‖ = 1 := by rcases hf.prime_eq_one_or_neg_one hp ω with h | h <;> simp [h]

theorem sq_prime (hf : IsRademacherRandomMult μ f) {p : ℕ} (hp : p.Prime) (ω : Ω) :
    f p ω ^ 2 = 1 := by rcases hf.prime_eq_one_or_neg_one hp ω with h | h <;> simp [h]

theorem iIndepFun_prime (hf : IsRademacherRandomMult μ f) :
    ProbabilityTheory.iIndepFun (fun p : {p : ℕ // p.Prime} ↦ f p.val) μ := hf.2.2.2.2.2.2.1

theorem measure_prime_eq_one (hf : IsRademacherRandomMult μ f) {p : ℕ} (hp : p.Prime) :
    μ {ω | f p ω = 1} = (1 / 2 : ℝ≥0∞) := (hf.2.2.2.2.2.2.2 ⟨p, hp⟩).1

theorem measure_prime_eq_neg_one (hf : IsRademacherRandomMult μ f) {p : ℕ} (hp : p.Prime) :
    μ {ω | f p ω = -1} = (1 / 2 : ℝ≥0∞) := (hf.2.2.2.2.2.2.2 ⟨p, hp⟩).2

theorem isRandomMultiplicative (hf : IsRademacherRandomMult μ f) : IsRandomMultiplicative μ f :=
  Or.inr hf

theorem isProbabilityMeasure (hf : IsRademacherRandomMult μ f) : IsProbabilityMeasure μ :=
  hf.iIndepFun_prime.isProbabilityMeasure

theorem map_prod_of_pairwise_coprime {ι : Type*} (hf : IsRademacherRandomMult μ f) (s : Finset ι)
    (g : ι → ℕ) (hcop : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (g i) (g j)) (ω : Ω) :
    f (∏ i ∈ s, g i) ω = ∏ i ∈ s, f (g i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf.apply_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hf.map_mul_of_coprime (Nat.coprime_prod_right_iff.mpr fun b hb ↦
        hcop (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun hab ↦ ha (hab ▸ hb))),
      ih (hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))), Finset.prod_insert ha]

/-- For squarefree `n`, `f n ω = ∏ p ∈ n.primeFactors, f p ω` in the Rademacher model. -/
theorem eq_prod_primeFactors_of_squarefree (hf : IsRademacherRandomMult μ f) {n : ℕ}
    (hn : Squarefree n) (ω : Ω) : f n ω = ∏ p ∈ n.primeFactors, f p ω := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hn]
  exact hf.map_prod_of_pairwise_coprime n.primeFactors id (fun _ hp _ hq hpq ↦
    (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq) ω

/-- For squarefree `n`, `f n ω = 1 ∨ f n ω = -1` in the Rademacher model. -/
theorem eq_one_or_neg_one_of_squarefree (hf : IsRademacherRandomMult μ f) {n : ℕ}
    (hn : Squarefree n) (ω : Ω) : f n ω = 1 ∨ f n ω = -1 := by
  rw [hf.eq_prod_primeFactors_of_squarefree hn ω]
  exact Finset.prod_induction _ (fun z : ℂ ↦ z = 1 ∨ z = -1)
    (by rintro a b (rfl | rfl) (rfl | rfl) <;> simp) (Or.inl rfl)
    fun p hp ↦ hf.prime_eq_one_or_neg_one (Nat.prime_of_mem_primeFactors hp) ω

/-- Pointwise self-conjugacy `starRingEnd ℂ (f n ω) = f n ω` in the Rademacher model. -/
theorem conj_eq_self (hf : IsRademacherRandomMult μ f) (n : ℕ) (ω : Ω) :
    starRingEnd ℂ (f n ω) = f n ω := by
  by_cases hn : Squarefree n
  · rcases hf.eq_one_or_neg_one_of_squarefree hn ω with h | h <;> simp [h]
  · simp [hf.apply_of_not_squarefree hn ω]

/-- In the Rademacher model, `‖f n ω‖ = if Squarefree n then 1 else 0`. -/
theorem norm_eq_ite_squarefree (hf : IsRademacherRandomMult μ f) (n : ℕ) (ω : Ω) :
    ‖f n ω‖ = if Squarefree n then 1 else 0 := by
  by_cases hn : Squarefree n
  · rcases hf.eq_one_or_neg_one_of_squarefree hn ω with h | h <;> simp [hn, h]
  · simp [hn, hf.apply_of_not_squarefree hn ω]

/-- In the Rademacher model, `‖f n ω‖` equals `{m | Squarefree m}.indicator 1 n`. -/
theorem norm_eq_indicator_squarefree (hf : IsRademacherRandomMult μ f) (n : ℕ) (ω : Ω) :
    ‖f n ω‖ = ({m : ℕ | Squarefree m}.indicator (1 : ℕ → ℝ)) n := by
  by_cases hn : Squarefree n <;> simp [hf.norm_eq_ite_squarefree, hn]

/-- Pointwise bound `‖f n ω‖ ≤ 1` for all `n : ℕ` in the Rademacher model. -/
theorem norm_le_one (hf : IsRademacherRandomMult μ f) (n : ℕ) (ω : Ω) : ‖f n ω‖ ≤ 1 := by
  rw [hf.norm_eq_ite_squarefree]; split_ifs <;> norm_num

/-- Mean zero $\int f(p)\,d\mu = 0$ at every prime $p$ in the Rademacher model. -/
theorem integral_prime_eq_zero (hf : IsRademacherRandomMult μ f) {p : ℕ} (hp : p.Prime) :
    ∫ ω, f p ω ∂μ = 0 := by
  have := hf.isProbabilityMeasure
  let A₁ : Set Ω := {ω | f p ω = 1}; let A₂ : Set Ω := {ω | f p ω = -1}
  have hA₁ : MeasurableSet A₁ := hf.measurable p (measurableSet_singleton 1)
  have hA₂ : MeasurableSet A₂ := hf.measurable p (measurableSet_singleton (-1))
  simp_rw [show ∀ ω : Ω, f p ω = A₁.indicator (fun _ ↦ (1 : ℂ)) ω +
      A₂.indicator (fun _ ↦ (-1 : ℂ)) ω from fun ω ↦ by
    rcases hf.prime_eq_one_or_neg_one hp ω with h | h <;>
      simp [A₁, A₂, h, show (1 : ℂ) ≠ -1 by norm_num, show (-1 : ℂ) ≠ 1 by norm_num]]
  rw [integral_add ((integrable_const _).indicator hA₁) ((integrable_const _).indicator hA₂),
    integral_indicator_const _ hA₁, integral_indicator_const _ hA₂, measureReal_def,
    hf.measure_prime_eq_one hp, measureReal_def, hf.measure_prime_eq_neg_one hp]; norm_num
end IsRademacherRandomMult

namespace IsRandomMultiplicative
variable {μ : Measure Ω} {f : ℕ → Ω → ℂ}
theorem measurable (hf : IsRandomMultiplicative μ f) (n : ℕ) : Measurable (f n) :=
  hf.elim (fun h ↦ h.measurable n) (fun h ↦ h.measurable n)

theorem apply_zero (hf : IsRandomMultiplicative μ f) (ω : Ω) : f 0 ω = 0 :=
  hf.elim (fun h ↦ h.apply_zero ω) (fun h ↦ h.apply_zero ω)

theorem apply_one (hf : IsRandomMultiplicative μ f) (ω : Ω) : f 1 ω = 1 :=
  hf.elim (fun h ↦ h.apply_one ω) (fun h ↦ h.apply_one ω)

theorem map_mul_of_coprime (hf : IsRandomMultiplicative μ f) {m n : ℕ} (hmn : Nat.Coprime m n)
    (ω : Ω) : f (m * n) ω = f m ω * f n ω :=
  hf.elim (fun h ↦ h.map_mul m n ω) (fun h ↦ h.map_mul_of_coprime hmn ω)

theorem norm_prime (hf : IsRandomMultiplicative μ f) {p : ℕ} (hp : p.Prime) (ω : Ω) :
    ‖f p ω‖ = 1 := hf.elim (fun h ↦ h.norm_prime hp ω) (fun h ↦ h.norm_prime hp ω)

theorem norm_le_one (hf : IsRandomMultiplicative μ f) (n : ℕ) (ω : Ω) : ‖f n ω‖ ≤ 1 :=
  hf.elim (fun h ↦ h.norm_le_one n ω) (fun h ↦ h.norm_le_one n ω)

theorem iIndepFun_prime (hf : IsRandomMultiplicative μ f) :
    ProbabilityTheory.iIndepFun (fun p : {p : ℕ // p.Prime} ↦ f p.val) μ :=
  hf.elim (fun h ↦ h.iIndepFun_prime) (fun h ↦ h.iIndepFun_prime)

theorem isProbabilityMeasure (hf : IsRandomMultiplicative μ f) : IsProbabilityMeasure μ :=
  hf.elim (fun h ↦ h.isProbabilityMeasure) (fun h ↦ h.isProbabilityMeasure)

/-- Integrability of `f n` under `μ` in either model. -/
theorem integrable (hf : IsRandomMultiplicative μ f) (n : ℕ) : Integrable (f n) μ := by
  have := hf.isProbabilityMeasure; exact Integrable.of_bound
    (hf.measurable n).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ hf.norm_le_one n ω)

/-- Mean zero $\int f(p)\,d\mu = 0$ at every prime $p$ in either model. -/
theorem integral_prime_eq_zero (hf : IsRandomMultiplicative μ f) {p : ℕ} (hp : p.Prime) :
    ∫ ω, f p ω ∂μ = 0 :=
  hf.elim (fun h ↦ by simpa using h.integral_prime_pow_eq_zero hp le_rfl)
    (fun h ↦ h.integral_prime_eq_zero hp)
end IsRandomMultiplicative

end Models

/-! ### 2. Canonical Concrete Realizations and Pushforward Joint-Law Uniqueness -/

section CanonicalRealizations

private lemma haarProb_nat_pi_eq_infinitePi (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] :
    TauCeti.haarProb (ℕ → G) = Measure.infinitePi (fun _ : ℕ ↦ TauCeti.haarProb G) := by
  let ν : Measure (ℕ → G) := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.haarProb G)
  have : ν.IsMulLeftInvariant := ⟨fun z₀ ↦ eq_infinitePi _ fun s t ht ↦ by
    rw [Measure.map_apply (measurable_const_mul z₀)
        (MeasurableSet.pi s.countable_toSet fun i hi ↦ ht i hi),
      show (fun z : ℕ → G ↦ z₀ * z) ⁻¹' Set.pi (s : Set ℕ) t =
        Set.pi (s : Set ℕ) (fun i ↦ (fun g : G ↦ z₀ i * g) ⁻¹' t i) by ext z; simp [Set.mem_pi],
      infinitePi_pi _ (fun i hi ↦ (ht i hi).preimage (measurable_const_mul (z₀ i)))]
    exact Finset.prod_congr rfl fun i _ ↦ measure_preimage_mul (TauCeti.haarProb G) (z₀ i) (t i)⟩
  exact (isMulLeftInvariant_eq_of_measure_univ_eq ν (TauCeti.haarProb (ℕ → G))
    (by rw [measure_univ, measure_univ])).symm

private lemma prime_count_injective :
    Function.Injective (fun p : {p : ℕ // p.Prime} ↦ Nat.count Nat.Prime p.val) := fun p q h ↦ by
  ext; have h' :=
      congrArg (Nat.nth Nat.Prime) h; rwa [Nat.nth_count p.property, Nat.nth_count q.property] at h'

/-- Canonical Steinhaus random multiplicative function on `ℕ → Circle`. -/
def canonicalSteinhaus (n : ℕ) (z : ℕ → Circle) : ℂ :=
  if n = 0 then 0 else (steinhausChar n z : ℂ)

theorem canonicalSteinhaus_def (n : ℕ) (z : ℕ → Circle) :
    canonicalSteinhaus n z = if n = 0 then 0
      else ∏ p ∈ n.primeFactors, (z (Nat.count Nat.Prime p) : ℂ) ^ n.factorization p := by
  by_cases hn : n = 0 <;> simp [canonicalSteinhaus, hn, steinhausChar_coe_eq_prod n]

@[simp, grind =] theorem canonicalSteinhaus_apply (n : ℕ) (z : ℕ → Circle) :
    canonicalSteinhaus n z = if n = 0 then 0
      else ∏ p ∈ n.primeFactors, (z (Nat.count Nat.Prime p) : ℂ) ^ n.factorization p :=
  canonicalSteinhaus_def n z

private lemma canonicalSteinhaus_prime_eq (p : ℕ) (hp : p.Prime) (z : ℕ → Circle) :
    canonicalSteinhaus p z = (z (Nat.count Nat.Prime p) : ℂ) := by
  simp only [canonicalSteinhaus, hp.ne_zero, ↓reduceIte]
  rw [← steinhausChar_nthPrime_apply (Nat.count Nat.Prime p) z, nthPrime, Nat.nth_count hp]

/-- `canonicalSteinhaus` is Steinhaus under `TauCeti.haarProb (ℕ → Circle)`. -/
theorem isSteinhausRandomMult_canonicalSteinhaus :
    IsSteinhausRandomMult (TauCeti.haarProb (ℕ → Circle)) canonicalSteinhaus := by
  rw [isSteinhausRandomMult_iff]
  refine ⟨?_, fun _ ↦ by simp, fun _ ↦ by simp, ?_, fun p hp _ ↦ by simp [hp.ne_zero], ?_, ?_⟩
  · intro n; by_cases hn : n = 0
    · rw [show canonicalSteinhaus n = fun _ ↦ 0 from funext fun _ ↦ by simp [hn]]
      exact measurable_const
    · rw [show canonicalSteinhaus n = fun z ↦ (steinhausChar n z : ℂ) from
        funext fun _ ↦ by simp [canonicalSteinhaus, hn]]
      exact Circle.measurable_coe.comp (steinhausChar n).continuous.measurable
  · intro m n z; rcases eq_or_ne m 0 with rfl | hm; · simp
    rcases eq_or_ne n 0 with rfl | hn; · simp
    simp only [canonicalSteinhaus, hm, hn, mul_ne_zero hm hn, ↓reduceIte,
      steinhausChar_mul hm hn, PontryaginDual.mul_apply, Circle.coe_mul]
  · rw [haarProb_nat_pi_eq_infinitePi Circle,
      show (fun p : {p : ℕ // p.Prime} ↦ canonicalSteinhaus p.val) =
        fun p z ↦ (z (Nat.count Nat.Prime p.val) : ℂ) from
        funext fun p ↦ funext fun z ↦ canonicalSteinhaus_prime_eq p.val p.property z]
    exact (ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ TauCeti.haarProb Circle)
      (X := fun _ (u : Circle) ↦ (u : ℂ)) (fun _ ↦ Circle.measurable_coe)).precomp
      prime_count_injective
  · intro p
    rw [show canonicalSteinhaus p.val = (fun u : Circle ↦ (u : ℂ)) ∘
        (fun z : ℕ → Circle ↦ z (Nat.count Nat.Prime p.val)) from
        funext fun z ↦ canonicalSteinhaus_prime_eq p.val p.property z,
      ← Measure.map_map Circle.measurable_coe (measurable_pi_apply (Nat.count Nat.Prime p.val)),
      haarProb_nat_pi_eq_infinitePi Circle,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ TauCeti.haarProb Circle)]; rfl

/-- Symmetric Rademacher probability measure $\frac{1}{2}(\delta_1 + \delta_{-1})$ on `ℤˣ`. -/
def rademacherUnitMeasure : Measure ℤˣ :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac (1 : ℤˣ) + Measure.dirac (-1 : ℤˣ))

theorem rademacherUnitMeasure_def : rademacherUnitMeasure =
    (1 / 2 : ℝ≥0∞) • (Measure.dirac (1 : ℤˣ) + Measure.dirac (-1 : ℤˣ)) := by rfl

/-- `rademacherUnitMeasure` is a probability measure on `ℤˣ`. -/
instance isProbabilityMeasure_rademacherUnitMeasure :
    IsProbabilityMeasure rademacherUnitMeasure :=
  ⟨by rw [rademacherUnitMeasure_def, smul_apply, add_apply, Measure.dirac_apply_of_mem (mem_univ _),
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, one_add_one_eq_two, one_div,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

/-- Every singleton in `ℤˣ` has `rademacherUnitMeasure` equal to `1 / 2`. -/
theorem rademacherUnitMeasure_singleton (u : ℤˣ) :
    rademacherUnitMeasure {u} = (1 / 2 : ℝ≥0∞) := by
  have hs : MeasurableSet ({u} : Set ℤˣ) := measurableSet_intUnits {u}
  rw [rademacherUnitMeasure_def, smul_apply, add_apply, Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ hs, smul_eq_mul]
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    simp [show (-1 : ℤˣ) ∉ ({(1 : ℤˣ)} : Set ℤˣ) by decide,
      show (1 : ℤˣ) ∉ ({(-1 : ℤˣ)} : Set ℤˣ) by decide]

private lemma eq_rademacherUnitMeasure_of_singleton {ν : Measure ℤˣ}
    (h1 : ν {1} = (1 / 2 : ℝ≥0∞)) (hm1 : ν {-1} = (1 / 2 : ℝ≥0∞)) :
    ν = rademacherUnitMeasure := by
  classical
  ext s _
  have hsplit (μ' : Measure ℤˣ) : μ' s =
      (if (1 : ℤˣ) ∈ s then μ' {1} else 0) + (if (-1 : ℤˣ) ∈ s then μ' {-1} else 0) := by
    have huniv : s = (s ∩ {1}) ∪ (s ∩ {-1}) := Set.Subset.antisymm (fun u hu ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact Or.inl ⟨hu, rfl⟩
      · exact Or.inr ⟨hu, rfl⟩) (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
    have hdisj : Disjoint (s ∩ {(1 : ℤˣ)}) (s ∩ {(-1 : ℤˣ)}) := Set.disjoint_left.mpr
      fun u hu1 hu2 ↦ absurd (hu1.2.symm.trans hu2.2) (by decide)
    have hsub (u : ℤˣ) : μ' (s ∩ {u}) = if u ∈ s then μ' {u} else 0 := by
      by_cases h : u ∈ s
      · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h)]; simp [h]
      · rw [Set.eq_empty_of_forall_notMem fun x (hx : x ∈ s ∩ {u}) ↦ h (hx.2 ▸ hx.1),
          measure_empty]; simp [h]
    rw [← hsub 1, ← hsub (-1), ← measure_union hdisj (measurableSet_intUnits _), ← huniv]
  rw [hsplit ν, hsplit rademacherUnitMeasure, h1, hm1, rademacherUnitMeasure_singleton 1,
    rademacherUnitMeasure_singleton (-1)]

/-- Left multiplication on `ℤˣ` preserves `rademacherUnitMeasure`. -/
theorem rademacherUnitMeasure_map_mul_left (u : ℤˣ) :
    Measure.map (u * ·) rademacherUnitMeasure = rademacherUnitMeasure := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [one_mul]
  · refine eq_rademacherUnitMeasure_of_singleton ?_ ?_ <;>
      rw [Measure.map_apply (measurable_of_intUnits _) (measurableSet_intUnits _)]
    · rw [show (fun x : ℤˣ ↦ -1 * x) ⁻¹' {1} = {-1} by
          ext x; rcases Int.units_eq_one_or x with rfl | rfl <;> simp,
        rademacherUnitMeasure_singleton]
    · rw [show (fun x : ℤˣ ↦ -1 * x) ⁻¹' {-1} = {1} by
          ext x; rcases Int.units_eq_one_or x with rfl | rfl <;> simp,
        rademacherUnitMeasure_singleton]

/-- Infinite product Rademacher probability measure on `ℕ → ℤˣ`. -/
def rademacherMeasure : Measure (ℕ → ℤˣ) :=
  Measure.infinitePi (fun _ : ℕ ↦ rademacherUnitMeasure)

theorem rademacherMeasure_def :
    rademacherMeasure = Measure.infinitePi (fun _ : ℕ ↦ rademacherUnitMeasure) := by rfl

/-- `rademacherMeasure` is a probability measure on `ℕ → ℤˣ`. -/
instance isProbabilityMeasure_rademacherMeasure : IsProbabilityMeasure rademacherMeasure := by
  rw [rademacherMeasure_def]; infer_instance

/-- Coordinatewise left multiplication on `ℕ → ℤˣ` preserves `rademacherMeasure`. -/
theorem rademacherMeasure_map_mul_left (z₀ : ℕ → ℤˣ) :
    Measure.map (z₀ * ·) rademacherMeasure = rademacherMeasure := by
  have hm : Measurable (z₀ * ·) :=
    measurable_pi_iff.mpr fun k ↦ (measurable_of_intUnits (z₀ k * ·)).comp (measurable_pi_apply k)
  rw [rademacherMeasure_def]
  refine eq_infinitePi (fun _ : ℕ ↦ rademacherUnitMeasure) fun s t ht ↦ ?_
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i hi ↦ ht i hi),
    show (fun z : ℕ → ℤˣ ↦ z₀ * z) ⁻¹' Set.pi (s : Set ℕ) t =
      Set.pi (s : Set ℕ) (fun i ↦ (fun u : ℤˣ ↦ z₀ i * u) ⁻¹' t i) by ext z; simp [Set.mem_pi],
    infinitePi_pi _ fun i hi ↦ (ht i hi).preimage (measurable_of_intUnits (z₀ i * ·))]
  exact Finset.prod_congr rfl fun i hi ↦ by
    rw [← Measure.map_apply (measurable_of_intUnits (z₀ i * ·)) (ht i hi),
      rademacherUnitMeasure_map_mul_left]

/-- Coordinate evaluation `ε ↦ ε k` pushes `rademacherMeasure` forward to
`rademacherUnitMeasure`. -/
theorem rademacherMeasure_map_eval (k : ℕ) :
    Measure.map (fun ε : ℕ → ℤˣ ↦ ε k) rademacherMeasure = rademacherUnitMeasure := by
  rw [rademacherMeasure_def]; exact Measure.infinitePi_map_eval _ k

/-- Canonical Rademacher random multiplicative function on `ℕ → ℤˣ`. -/
def canonicalRademacher (n : ℕ) (ε : ℕ → ℤˣ) : ℂ :=
  if Squarefree n then ∏ p ∈ n.primeFactors, ((ε (Nat.count Nat.Prime p) : ℤ) : ℂ) else 0

theorem canonicalRademacher_def (n : ℕ) (ε : ℕ → ℤˣ) : canonicalRademacher n ε =
    if Squarefree n then ∏ p ∈ n.primeFactors, ((ε (Nat.count Nat.Prime p) : ℤ) : ℂ) else 0 := by
  rfl

@[simp, grind =] theorem canonicalRademacher_apply (n : ℕ) (ε : ℕ → ℤˣ) : canonicalRademacher n ε =
    if Squarefree n then ∏ p ∈ n.primeFactors, ((ε (Nat.count Nat.Prime p) : ℤ) : ℂ) else 0 :=
  canonicalRademacher_def n ε

private lemma canonicalRademacher_prime_eq (p : ℕ) (hp : p.Prime) (ε : ℕ → ℤˣ) :
    canonicalRademacher p ε = ((ε (Nat.count Nat.Prime p) : ℤ) : ℂ) := by
  simp only [canonicalRademacher_apply, hp.squarefree, ↓reduceIte, hp.primeFactors,
    Finset.prod_singleton]

/-- `canonicalRademacher` is Rademacher under `rademacherMeasure`. -/
theorem isRademacherRandomMult_canonicalRademacher :
    IsRademacherRandomMult rademacherMeasure canonicalRademacher := by
  rw [isRademacherRandomMult_iff]
  refine ⟨?_, fun _ ↦ by simp [not_squarefree_zero], fun _ ↦ by simp,
    ?_, fun n hn _ ↦ by simp [hn], ?_, ?_, ?_⟩
  · intro n; by_cases hn : Squarefree n
    · rw [show canonicalRademacher n = fun ε ↦ ∏ p ∈ n.primeFactors,
        ((ε (Nat.count Nat.Prime p) : ℤ) : ℂ) from funext fun _ ↦ by simp [hn]]
      exact Finset.measurable_prod _ fun _ _ ↦
        measurable_intUnits_castComplex.comp (measurable_pi_apply _)
    · rw [show canonicalRademacher n = fun _ ↦ 0 from funext fun _ ↦ by simp [hn]]
      exact measurable_const
  · intro m n hmn ε; by_cases hmn_sq : Squarefree (m * n)
    · obtain ⟨hm_sq, hn_sq⟩ := (Nat.squarefree_mul hmn).mp hmn_sq
      simp only [canonicalRademacher_apply, hmn_sq, hm_sq, hn_sq, ↓reduceIte,
        Nat.primeFactors_mul hm_sq.ne_zero hn_sq.ne_zero,
        Finset.prod_union hmn.disjoint_primeFactors]
    · simp only [canonicalRademacher_apply, hmn_sq, ↓reduceIte]
      rw [Nat.squarefree_mul hmn, not_and_or] at hmn_sq; rcases hmn_sq with h | h <;> simp [h]
  · intro p hp ε; rw [canonicalRademacher_prime_eq p hp]
    rcases Int.units_eq_one_or (ε (Nat.count Nat.Prime p)) with h | h <;> simp [h]
  · rw [rademacherMeasure_def,
      show (fun p : {p : ℕ // p.Prime} ↦ canonicalRademacher p.val) =
        fun p ε ↦ ((ε (Nat.count Nat.Prime p.val) : ℤ) : ℂ) from
        funext fun p ↦ funext fun ε ↦ canonicalRademacher_prime_eq p.val p.property ε]
    exact (ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ rademacherUnitMeasure)
      (X := fun _ (u : ℤˣ) ↦ ((u : ℤ) : ℂ))
      (fun _ ↦ measurable_intUnits_castComplex)).precomp prime_count_injective
  · intro p; set k := Nat.count Nat.Prime p.val
    have hm (u : ℤˣ) : rademacherMeasure
        {ε : ℕ → ℤˣ | canonicalRademacher p.val ε = ((u : ℤ) : ℂ)} = (1 / 2 : ℝ≥0∞) := by
      rw [show {ε : ℕ → ℤˣ | canonicalRademacher p.val ε = ((u : ℤ) : ℂ)} =
          (fun ε ↦ ε k) ⁻¹' {u} by
        ext ε; simp only [mem_ofPred_eq, canonicalRademacher_prime_eq p.val p.property,
            mem_preimage,
          mem_singleton_iff]
        rcases Int.units_eq_one_or (ε k) with h | h <;>
          rcases Int.units_eq_one_or u with rfl | rfl <;>
          simp [k, h, show (1 : ℂ) ≠ -1 by norm_num, show (-1 : ℂ) ≠ 1 by norm_num],
        ← Measure.map_apply (measurable_pi_apply k) (measurableSet_intUnits {u}),
        rademacherMeasure_map_eval k, rademacherUnitMeasure_singleton]
    exact ⟨by simpa using hm 1, by simpa using hm (-1)⟩

/-- Sign-flip equivariance of `canonicalRademacher` at a prime coordinate on `ℕ → ℤˣ`. -/
theorem canonicalRademacher_mul_update_neg_one {n : ℕ} (hn : Squarefree n) {p : ℕ} (hp : p.Prime)
    (ε : ℕ → ℤˣ) :
    canonicalRademacher n (Function.update (1 : ℕ → ℤˣ) (Nat.count Nat.Prime p) (-1) * ε) =
      (-1 : ℂ) ^ (n.factorization p) * canonicalRademacher n ε := by
  classical
  set z₀ : ℕ → ℤˣ := Function.update 1 (Nat.count Nat.Prime p) (-1)
  have hne_c {q} (hq : q ∈ n.primeFactors) (hqp : q ≠ p) :
      Nat.count Nat.Prime q ≠ Nat.count Nat.Prime p := fun hc ↦ hqp (Subtype.ext_iff.mp
    (@prime_count_injective ⟨q, Nat.prime_of_mem_primeFactors hq⟩ ⟨p, hp⟩ hc))
  simp only [canonicalRademacher_apply, hn, ↓reduceIte]
  by_cases hmem : p ∈ n.primeFactors
  · have hfac : n.factorization p = 1 := by
      have := factorization_le_one_of_squarefree hn p
      have := hp.factorization_pos_of_dvd hn.ne_zero (Nat.dvd_of_mem_primeFactors hmem); omega
    rw [hfac, pow_one, ← Finset.prod_erase_mul _ _ hmem,
      ← Finset.prod_erase_mul n.primeFactors _ hmem,
      Finset.prod_congr rfl (g := fun q ↦ ((ε (Nat.count Nat.Prime q) : ℤ) : ℂ)) fun q hq ↦ by
        simp [Pi.mul_apply, z₀, Function.update_of_ne
          (hne_c (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq))]]
    simp [Pi.mul_apply, z₀]
  · rw [Finsupp.notMem_support_iff.mp (Nat.support_factorization n ▸ hmem), pow_zero, one_mul]
    exact Finset.prod_congr rfl fun q hq ↦ by
      simp [Pi.mul_apply, z₀, Function.update_of_ne (hne_c hq fun h ↦ hmem (h ▸ hq))]

/-- Sequence-space evaluation map `ω ↦ (n ↦ f n ω)` into `ℕ → ℂ`. -/
def seqMap {Ω : Type*} (f : ℕ → Ω → ℂ) (ω : Ω) : ℕ → ℂ := fun n ↦ f n ω

theorem seqMap_def {Ω : Type*} (f : ℕ → Ω → ℂ) (ω : Ω) : seqMap f ω = fun n ↦ f n ω := by rfl

@[simp, grind =] theorem seqMap_apply {Ω : Type*} (f : ℕ → Ω → ℂ) (ω : Ω) (n : ℕ) :
    seqMap f ω n = f n ω := by rfl

/-- Measurability of `seqMap f` whenever each coordinate `f n` is measurable. -/
theorem measurable_seqMap {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℂ}
    (hf : ∀ n, Measurable (f n)) : Measurable (seqMap f) := measurable_pi_iff.mpr hf

/-- **Joint-law uniqueness (Steinhaus):** `seqMap f` has the same law on `ℕ → ℂ` as
`canonicalSteinhaus` under `TauCeti.haarProb (ℕ → Circle)`. -/
theorem IsSteinhausRandomMult.map_seqMap_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRandomMult μ f) :
    Measure.map (seqMap f) μ =
      Measure.map (seqMap canonicalSteinhaus) (TauCeti.haarProb (ℕ → Circle)) := by
  have := hf.isProbabilityMeasure
  let X : ℕ → Ω → Circle := fun k ω ↦ circleRetract (f (nthPrime k) ω)
  have hX_m : ∀ k, Measurable (X k) := fun k ↦ measurable_circleRetract.comp (hf.measurable _)
  have hX_i : iIndepFun X μ := (hf.iIndepFun_prime.precomp nthPrime_subtype_inj).comp
    (fun _ ↦ circleRetract) (fun _ ↦ measurable_circleRetract)
  have hX_map : ∀ k : ℕ, Measure.map (X k) μ = TauCeti.haarProb Circle := fun k ↦ by
    rw [show X k = circleRetract ∘ f (nthPrime k) from rfl,
      ← Measure.map_map measurable_circleRetract (hf.measurable (nthPrime k)),
      show Measure.map (f (nthPrime k)) μ =
          Measure.map (fun u : Circle ↦ (u : ℂ)) (TauCeti.haarProb Circle) from
        hf.map_prime (prime_nthPrime k),
      Measure.map_map measurable_circleRetract Circle.measurable_coe,
      show (circleRetract ∘ fun u : Circle ↦ (u : ℂ)) = id from funext circleRetract_coe,
      Measure.map_id]
  have hseq : seqMap f = seqMap canonicalSteinhaus ∘ (fun ω k ↦ X k ω) := by
    funext ω n; simp only [Function.comp_apply, seqMap_apply]
    rcases eq_or_ne n 0 with rfl | hn0; · simp [hf.apply_zero]
    rw [hf.eq_prod_primeFactors hn0 ω,
      isSteinhausRandomMult_canonicalSteinhaus.eq_prod_primeFactors hn0]
    exact Finset.prod_congr rfl fun p hp ↦ by
      rw [canonicalSteinhaus_prime_eq p (Nat.prime_of_mem_primeFactors hp),
        show (X (Nat.count Nat.Prime p) ω : ℂ) = f (nthPrime (Nat.count Nat.Prime p)) ω from by
          simp [X, circleRetract, hf.norm_prime (prime_nthPrime _) ω],
        nthPrime, Nat.nth_count (Nat.prime_of_mem_primeFactors hp)]
  rw [hseq, ← Measure.map_map
    (measurable_seqMap isSteinhausRandomMult_canonicalSteinhaus.measurable)
    (measurable_pi_iff.mpr hX_m), hX_i.map_fun_eq_infinitePi_map hX_m,
    haarProb_nat_pi_eq_infinitePi Circle]; simp_rw [hX_map]

/-- **Joint-law uniqueness (Rademacher):** `seqMap f` has the same law on `ℕ → ℂ` as
`canonicalRademacher` under `rademacherMeasure`. -/
theorem IsRademacherRandomMult.map_seqMap_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsRademacherRandomMult μ f) :
    Measure.map (seqMap f) μ = Measure.map (seqMap canonicalRademacher) rademacherMeasure := by
  have := hf.isProbabilityMeasure
  let Y : ℕ → Ω → ℤˣ := fun k ω ↦ if f (nthPrime k) ω = 1 then 1 else -1
  have hY_m : ∀ k, Measurable (Y k) := fun k ↦
    Measurable.ite (hf.measurable _ (measurableSet_singleton 1)) measurable_const measurable_const
  have hY_i : iIndepFun Y μ := (hf.iIndepFun_prime.precomp nthPrime_subtype_inj).comp
    (fun _ z ↦ if z = 1 then (1 : ℤˣ) else -1)
    (fun _ ↦ Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const)
  have hY_map : ∀ k : ℕ, Measure.map (Y k) μ = rademacherUnitMeasure := fun k ↦ by
    have hp_k := prime_nthPrime k
    refine eq_rademacherUnitMeasure_of_singleton ?_ ?_ <;>
      rw [Measure.map_apply (hY_m k) (measurableSet_intUnits _)]
    · rw [show Y k ⁻¹' {1} = {ω | f (nthPrime k) ω = 1} by
        ext ω; rcases hf.prime_eq_one_or_neg_one hp_k ω with h | h <;>
          simp [Y, h, show (-1 : ℂ) ≠ 1 by norm_num, show (-1 : ℤˣ) ≠ 1 by decide]]
      exact hf.measure_prime_eq_one hp_k
    · rw [show Y k ⁻¹' {-1} = {ω | f (nthPrime k) ω = -1} by
        ext ω; rcases hf.prime_eq_one_or_neg_one hp_k ω with h | h <;>
          simp [Y, h, show (1 : ℂ) ≠ -1 by norm_num, show (-1 : ℂ) ≠ 1 by norm_num,
            show (1 : ℤˣ) ≠ -1 by decide]]
      exact hf.measure_prime_eq_neg_one hp_k
  have hseq : seqMap f = seqMap canonicalRademacher ∘ (fun ω k ↦ Y k ω) := by
    funext ω n; simp only [Function.comp_apply, seqMap_apply]
    by_cases hn : Squarefree n
    · simp only [hf.eq_prod_primeFactors_of_squarefree hn ω, canonicalRademacher_apply, hn,
        ↓reduceIte]
      exact Finset.prod_congr rfl fun p hp ↦ by
        have hk := prime_nthPrime (Nat.count Nat.Prime p)
        have hY : ((Y (Nat.count Nat.Prime p) ω : ℤ) : ℂ) =
            f (nthPrime (Nat.count Nat.Prime p)) ω := by
          rcases hf.prime_eq_one_or_neg_one hk ω with h | h <;>
            simp [Y, h, show (-1 : ℂ) ≠ 1 by norm_num]
        rw [hY, nthPrime, Nat.nth_count (Nat.prime_of_mem_primeFactors hp)]
    · simp [hn, hf.apply_of_not_squarefree hn ω]
  rw [hseq, ← Measure.map_map
    (measurable_seqMap isRademacherRandomMult_canonicalRademacher.measurable)
    (measurable_pi_iff.mpr hY_m), hY_i.map_fun_eq_infinitePi_map hY_m, rademacherMeasure_def]
  simp_rw [hY_map]

end CanonicalRealizations

/-! ### 3. Bridges with `PaperLib.ProbabilityTheory.IsSteinhausRMF` and Non-Vacuity Witnesses -/

section SteinhausBridges

/-- **Circle-Haar bridge:** `PaperLib.ProbabilityTheory.unitCircleUniformMeasure` equals the
pushforward of `TauCeti.haarProb Circle` along `((↑) : Circle → ℂ)`. -/
theorem unitCircleUniformMeasure_eq_map_haarProb :
    PaperLib.ProbabilityTheory.unitCircleUniformMeasure =
      Measure.map ((↑) : Circle → ℂ) (TauCeti.haarProb Circle) := by
  let φ : ℝ → Circle := fun t ↦ Circle.exp (2 * Real.pi * t)
  have hφ_meas : Measurable φ := Circle.measurable_iff.mpr <| by
    simpa [φ, Circle.coe_exp] using
      (by fun_prop : Measurable fun t : ℝ ↦ Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))
  let μ₁ : Measure Circle := (volume.restrict (Set.Ioc (0 : ℝ) 1)).map φ
  have : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioc]⟩
  have : IsProbabilityMeasure μ₁ := inferInstance
  have hφ_per : ∀ x : ℝ, φ (x + 1) = φ x := fun x ↦
    Circle.ext <| by simp [φ, Circle.coe_exp, mul_add]
  have hμ₁_inv : μ₁.IsMulLeftInvariant := ⟨fun u₀ ↦ by
    let k₀ : ℤ := ⌊Complex.arg (u₀ : ℂ) / (2 * Real.pi)⌋
    let α : ℝ := Int.fract (Complex.arg (u₀ : ℂ) / (2 * Real.pi))
    have hα0 : 0 ≤ α := Int.fract_nonneg _; have hα1 : α < 1 := Int.fract_lt_one _
    have hu₀ : Circle.exp (2 * Real.pi * α) = u₀ := Circle.ext <| by
      rw [show 2 * Real.pi * α = Complex.arg (u₀ : ℂ) - (k₀ : ℝ) * (2 * Real.pi) by
          simp only [α, k₀, Int.fract]; rw [mul_sub, mul_div_cancel₀ _ Real.two_pi_pos.ne']; ring,
        Circle.coe_exp, show ((Complex.arg (u₀ : ℂ) - (k₀ : ℝ) * (2 * Real.pi) : ℝ) : ℂ) *
            Complex.I = (Complex.arg (u₀ : ℂ) : ℂ) * Complex.I -
          (k₀ : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
      simpa [Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I (u₀ : ℂ)
    have hφ_shift : Measurable (fun t : ℝ ↦ φ (t + α)) := hφ_meas.comp (measurable_id.add_const α)
    rw [show μ₁ = (volume.restrict (Set.Ioc (0 : ℝ) 1)).map φ from rfl,
      Measure.map_map (measurable_const_mul u₀) hφ_meas,
      show (fun x : Circle ↦ u₀ * x) ∘ φ = fun t : ℝ ↦ φ (t + α) from funext fun t ↦ by
        simp only [Function.comp_apply, φ, ← hu₀, ← Circle.exp_add]; congr 1; ring]
    ext s hs; rw [Measure.map_apply hφ_shift hs, Measure.map_apply hφ_meas hs,
      Measure.restrict_apply (hφ_shift hs), Measure.restrict_apply (hφ_meas hs)]
    let A₁ : Set ℝ := φ ⁻¹' s ∩ Set.Ioc α 1; let A₂ : Set ℝ := φ ⁻¹' s ∩ Set.Ioc 0 α
    have hper : ∀ t : ℝ, φ (t + (α - 1)) = φ (t + α) := fun t ↦ by
      simpa [add_assoc] using (hφ_per (t + (α - 1))).symm
    have hsrc : (fun t ↦ φ (t + α)) ⁻¹' s ∩ Set.Ioc 0 1 =
        ((fun t ↦ t + α) ⁻¹' A₁) ∪ ((fun t ↦ t + (α - 1)) ⁻¹' A₂) := by
      ext t; simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_union, A₁, A₂]
      exact ⟨fun ⟨hs, h0, h1⟩ ↦ if h : t ≤ 1 - α then Or.inl ⟨hs, by linarith, by linarith⟩ else
          Or.inr ⟨by rwa [hper], by linarith, by linarith⟩,
        fun h ↦ h.elim (fun ⟨hs, _, h1⟩ ↦ ⟨hs, by linarith, by linarith⟩)
          (fun ⟨hs, h0, _⟩ ↦ ⟨by rwa [← hper], by linarith, by linarith⟩)⟩
    have hdst : φ ⁻¹' s ∩ Set.Ioc 0 1 = A₂ ∪ A₁ := by
      ext t; simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_union, A₁, A₂]
      exact ⟨fun ⟨hs, h0, h1⟩ ↦ if h : t ≤ α then Or.inl ⟨hs, h0, h⟩ else
          Or.inr ⟨hs, lt_of_not_ge h, h1⟩,
        fun h ↦ h.elim (fun ⟨hs, h0, hl⟩ ↦ ⟨hs, h0, hl.trans hα1.le⟩)
          (fun ⟨hs, hg, h1⟩ ↦ ⟨hs, hα0.trans_lt hg, h1⟩)⟩
    rw [hsrc, measure_union (Set.disjoint_left.mpr fun t h1 h2 ↦ by linarith [h1.2.2, h2.2.1])
        (((hφ_meas hs).inter measurableSet_Ioc).preimage (measurable_add_const (α - 1))),
      measure_preimage_add_right volume α A₁, measure_preimage_add_right volume (α - 1) A₂, hdst,
      measure_union (Set.disjoint_left.mpr fun t h1 h2 ↦ by linarith [h1.2.2, h2.2.1])
        ((hφ_meas hs).inter measurableSet_Ioc), add_comm]⟩
  rw [← isMulLeftInvariant_eq_of_measure_univ_eq μ₁ (TauCeti.haarProb Circle)
    (by rw [measure_univ, measure_univ])]
  change PaperLib.ProbabilityTheory.unitCircleUniformMeasure =
    Measure.map (fun u : Circle ↦ (u : ℂ)) ((volume.restrict (Set.Ioc (0 : ℝ) 1)).map φ)
  rw [Measure.map_map Circle.measurable_coe hφ_meas,
    PaperLib.ProbabilityTheory.unitCircleUniformMeasure_def]
  congr 1; funext t; simp [φ, Circle.coe_exp, mul_assoc]

/-- Every `IsSteinhausRandomMult` is a `PaperLib.ProbabilityTheory.IsSteinhausRMF`. -/
theorem IsSteinhausRandomMult.isSteinhausRMF {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRandomMult μ f) :
    PaperLib.ProbabilityTheory.IsSteinhausRMF μ f :=
  ⟨hf.apply_zero, hf.apply_one, fun ω m n ↦ hf.map_mul m n ω,
    fun _ _ ↦ (hf.measurable _).aemeasurable,
    fun _ hp ↦ (hf.map_prime hp).trans unitCircleUniformMeasure_eq_map_haarProb.symm,
    hf.iIndepFun_prime⟩

/-- `canonicalSteinhaus` satisfies `PaperLib.ProbabilityTheory.IsSteinhausRMF`. -/
theorem isSteinhausRMF_canonicalSteinhaus :
    PaperLib.ProbabilityTheory.IsSteinhausRMF (TauCeti.haarProb (ℕ → Circle)) canonicalSteinhaus :=
  isSteinhausRandomMult_canonicalSteinhaus.isSteinhausRMF

/-- Every `IsSteinhausRMF` agrees a.e. at each `n` with an `IsSteinhausRandomMult`. -/
theorem exists_ae_eq_isSteinhausRandomMult_of_isSteinhausRMF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : PaperLib.ProbabilityTheory.IsSteinhausRMF μ f) :
    ∃ g : ℕ → Ω → ℂ, IsSteinhausRandomMult μ g ∧ ∀ n, g n =ᵐ[μ] f n := by
  classical
  let gP : ℕ → Ω → ℂ := fun p ω ↦
    if hp : p.Prime then (circleRetract ((hf.aemeasurable_prime hp).mk (f p) ω) : ℂ) else 1
  let g : ℕ → Ω → ℂ := fun n ω ↦
    if n = 0 then 0 else ∏ p ∈ n.primeFactors, gP p ω ^ n.factorization p
  have hgP_m : ∀ p, Measurable (gP p) := fun p ↦ by
    by_cases hp : p.Prime
    · rw [show gP p = fun ω ↦ (circleRetract ((hf.aemeasurable_prime hp).mk (f p) ω) : ℂ) from
        funext fun _ ↦ by simp [gP, hp]]
      exact Circle.measurable_coe.comp
        (measurable_circleRetract.comp (hf.aemeasurable_prime hp).measurable_mk)
    · rw [show gP p = fun _ ↦ 1 from funext fun _ ↦ by simp [gP, hp]]; exact measurable_const
  have hgP_ae : ∀ {p : ℕ}, p.Prime → gP p =ᵐ[μ] f p := fun {p} hp ↦ by
    filter_upwards [(hf.aemeasurable_prime hp).ae_eq_mk, hf.ae_norm_eq_one_prime hp] with ω hm hn
    simp only [gP, hp, ↓reduceDIte, ← hm, circleRetract, hn, ↓reduceDIte]
  have hg_p {p : ℕ} (hp : p.Prime) (ω : Ω) : g p ω = gP p ω := by
    simp [g, hp.ne_zero, hp.primeFactors, hp.factorization_self]
  have hg_mul : ∀ m n ω, g (m * n) ω = g m ω * g n ω := fun m n ω ↦ by
    by_cases hm : m = 0; · subst hm; simp [g]
    by_cases hn : n = 0; · subst hn; simp [g]
    have hsub {a : ℕ} {s : Finset ℕ} (hs : a.primeFactors ⊆ s) :
        ∏ p ∈ a.primeFactors, gP p ω ^ a.factorization p = ∏ p ∈ s, gP p ω ^ a.factorization p :=
      Finset.prod_subset hs fun p _ hnot ↦ by
        rw [Finsupp.notMem_support_iff.mp (Nat.support_factorization a ▸ hnot), pow_zero]
    simp only [g, mul_ne_zero hm hn, hm, hn, ↓reduceIte, Nat.primeFactors_mul hm hn]
    rw [hsub Finset.subset_union_left, hsub Finset.subset_union_right, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ ↦ by
      rw [Nat.factorization_mul hm hn, add_apply, pow_add]
  have hg_m : ∀ n, Measurable (g n) := fun n ↦ by
    by_cases hn : n = 0
    · rw [show g n = fun _ ↦ 0 from funext fun _ ↦ by simp [g, hn]]; exact measurable_const
    · rw [show g n = fun ω ↦ ∏ p ∈ n.primeFactors, gP p ω ^ n.factorization p from
        funext fun ω ↦ by simp [g, hn]]
      exact Finset.measurable_prod _ fun p _ ↦ (hgP_m p).pow_const _
  have hg_ae_p : ∀ p : {p : ℕ // p.Prime}, g p.val =ᵐ[μ] f p.val := fun p ↦
    (hgP_ae p.property).mono fun ω hω ↦ by rwa [hg_p p.property]
  refine ⟨g, isSteinhausRandomMult_iff.mpr ⟨hg_m, fun _ ↦ by simp [g], fun _ ↦ by simp [g],
    hg_mul, fun p hp ω ↦ by simp [hg_p hp, gP, hp],
    hf.iIndepFun.congr fun p ↦ (hg_ae_p p).symm, fun p ↦ by
      rw [Measure.map_congr (hg_ae_p p), hf.map_prime p.property,
        unitCircleUniformMeasure_eq_map_haarProb]⟩, fun n ↦ ?_⟩
  by_cases hn : n = 0; · subst hn; exact Eventually.of_forall fun ω ↦ by simp [g, hf.map_zero]
  filter_upwards [(ae_ball_iff n.primeFactors.countable_toSet).mpr fun p hp ↦
    hgP_ae (Nat.prime_of_mem_primeFactors hp)] with ω hω
  simp only [g, hn, ↓reduceIte, hf.eq_prod_primeFactors hn ω]
  exact Finset.prod_congr rfl fun p hp ↦ by rw [hω p hp]

/-- Negative non-vacuity witness: `n ↦ if n = 0 then 0 else 1` is never Steinhaus. -/
theorem not_isSteinhausRandomMult_const_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    ¬ IsSteinhausRandomMult μ (fun n _ ↦ if n = 0 then 0 else 1) := fun h ↦ by
  have := h.isProbabilityMeasure
  have h2 := h.integral_prime_pow_eq_zero Nat.prime_two le_rfl; simp at h2

/-- Negative non-vacuity witness: `n ↦ if n = 0 then 0 else 1` is never Rademacher. -/
theorem not_isRademacherRandomMult_const_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    ¬ IsRademacherRandomMult μ (fun n _ ↦ if n = 0 then 0 else 1) := fun h ↦ by
  have := h.isProbabilityMeasure; have h2 := h.integral_prime_eq_zero Nat.prime_two; simp at h2

end SteinhausBridges
end RandomMultiplicative
end
end
