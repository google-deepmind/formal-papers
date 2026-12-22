module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.RingTheory.PowerSeries.Catalan
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic
public import TauCeti.RingTheory.PowerSeries.Radius

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Module.Ray
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Nonnegative Generating Series, the Daffodil Lemma, and the Vivanti–Pringsheim Theorem

Formal univariate generating series arising from combinatorial enumeration carry nonnegative real
coefficients. This module formalizes the coefficientwise nonnegativity predicate
`PowerSeries.HasNonnegCoeffs`, its algebraic and differential closure properties, real radial
monotonicity and complex open-disc dominance, Flajolet and Sedgewick's Daffodil strict dominance
lemma off the positive real ray, and the Vivanti–Pringsheim singularity theorem establishing that
every finite positive radius of convergence is an analytic singularity on the positive real axis.

## Main declarations

* `PowerSeries.HasNonnegCoeffs`: mixin predicate asserting that every coefficient of a formal power
  series is nonnegative (`PowerSeries.hasNonnegCoeffs_def`, `PowerSeries.hasNonnegCoeffs_iff`,
  `PowerSeries.coeff_nonneg`).
* Algebraic and differential closure of `PowerSeries.HasNonnegCoeffs`:
  `PowerSeries.instHasNonnegCoeffsZero`, `PowerSeries.instHasNonnegCoeffsOne`,
  `PowerSeries.instHasNonnegCoeffsX`, `PowerSeries.hasNonnegCoeffs_C`,
  `PowerSeries.hasNonnegCoeffs_monomial`, `PowerSeries.instHasNonnegCoeffsAdd`,
  `PowerSeries.instHasNonnegCoeffsMul`, `PowerSeries.instHasNonnegCoeffsPow`,
  `PowerSeries.HasNonnegCoeffs.smul`, `PowerSeries.instHasNonnegCoeffsDerivative`,
  `PowerSeries.instHasNonnegCoeffsMapNatCast`, `PowerSeries.hasNonnegCoeffs_catalanSeries_map`,
  `PowerSeries.hasNonnegCoeffs_exp`, `PowerSeries.instHasNonnegCoeffsExpReal`,
  `PowerSeries.exists_hasNonnegCoeffs_real`, and `PowerSeries.exists_not_hasNonnegCoeffs_real`.
* Real monotonicity and complex open-disc dominance:
  `PowerSeries.onOpenDisc_map_ofReal_iff`, `PowerSeries.OnOpenDisc.map_ofReal`,
  `PowerSeries.evalAt_complex_ofReal`, `PowerSeries.evalAt_nonneg`, `PowerSeries.evalAt_mono`,
  `PowerSeries.norm_evalAt_complex_le`, and `PowerSeries.norm_evalAt_map_ofReal_le`.
* Daffodil strict dominance off the positive real ray:
  `PowerSeries.norm_evalAt_complex_lt_of_unit_pow_ne`,
  `PowerSeries.norm_evalAt_map_ofReal_lt_of_unit_pow_ne`,
  `PowerSeries.norm_evalAt_complex_lt_of_consecutive_pos`, and
  `PowerSeries.norm_evalAt_map_ofReal_lt_of_consecutive_pos`.
* Vivanti–Pringsheim singularity theorem and positive real dominant singularities:
  `PowerSeries.not_exists_analyticAt_radius_of_hasNonnegCoeffs`,
  `PowerSeries.not_exists_analyticAt_radius_eqOn_ball`, and
  `PowerSeries.mem_singularSet_of_hasNonnegCoeffs`.
-/

public section

open scoped NNReal ENNReal Topology

namespace PowerSeries

/-! ### Power Series with Nonnegative Coefficients -/

section Preorder

/-- A formal power series `f` over a type equipped with `0` and `≤` has *nonnegative coefficients*
when every univariate monomial evaluation `f (Finsupp.single () n)` is at least `0`. Over a
semiring `R`, this is equivalent to `0 ≤ coeff n f` for all `n : ℕ`
(`PowerSeries.hasNonnegCoeffs_iff`). -/
class HasNonnegCoeffs {R : Type*} [Zero R] [LE R] (f : R⟦X⟧) : Prop where
  /-- Every univariate index evaluates to a nonnegative element. -/
  apply_single_nonneg : ∀ n : ℕ, 0 ≤ f (Finsupp.single () n)

/-- Unfolding characterization of `PowerSeries.HasNonnegCoeffs` over `[Zero R] [LE R]`. -/
theorem hasNonnegCoeffs_def {R : Type*} [Zero R] [LE R] {f : R⟦X⟧} :
    HasNonnegCoeffs f ↔ ∀ n : ℕ, 0 ≤ f (Finsupp.single () n) :=
  ⟨fun h ↦ h.apply_single_nonneg, fun h ↦ ⟨h⟩⟩

/-- The zero formal power series has nonnegative coefficients over any preordered type with zero. -/
instance instHasNonnegCoeffsZero {R : Type*} [Zero R] [Preorder R] :
    HasNonnegCoeffs (0 : R⟦X⟧) :=
  ⟨fun _ ↦ le_rfl⟩

end Preorder

section SemiringLE

variable {R : Type*} [Semiring R] [LE R]

/-- Over a semiring, `f` has nonnegative coefficients if and only if `0 ≤ coeff n f` for every
`n : ℕ`. -/
@[simp, grind =]
theorem hasNonnegCoeffs_iff {f : R⟦X⟧} :
    HasNonnegCoeffs f ↔ ∀ n : ℕ, 0 ≤ coeff n f :=
  hasNonnegCoeffs_def

/-- Every coefficient of a formal power series satisfying `HasNonnegCoeffs` is nonnegative. -/
theorem coeff_nonneg (f : R⟦X⟧) [hf : HasNonnegCoeffs f] (n : ℕ) :
    0 ≤ coeff n f :=
  hf.apply_single_nonneg n

/-- Dot-notation projection extracting `0 ≤ coeff n f` from `hf : HasNonnegCoeffs f`. -/
theorem HasNonnegCoeffs.coeff_nonneg {f : R⟦X⟧} (hf : HasNonnegCoeffs f) (n : ℕ) :
    0 ≤ coeff n f :=
  hf.apply_single_nonneg n

/-- Constructor for `HasNonnegCoeffs` on `PowerSeries.mk` from pointwise nonnegativity. -/
@[grind =]
theorem hasNonnegCoeffs_mk_iff {a : ℕ → R} :
    HasNonnegCoeffs (mk a) ↔ ∀ n : ℕ, 0 ≤ a n := by
  simp [hasNonnegCoeffs_iff]

end SemiringLE

section SemiringPreorder

variable {R : Type*} [Semiring R] [Preorder R]

/-- A constant power series `C c` has nonnegative coefficients whenever `0 ≤ c`. -/
theorem hasNonnegCoeffs_C {c : R} (hc : 0 ≤ c) : HasNonnegCoeffs (C c : R⟦X⟧) := by
  rw [hasNonnegCoeffs_iff]; intro n; rw [coeff_C]; split_ifs <;> [exact hc; exact le_rfl]

/-- A monomial `monomial n c` has nonnegative coefficients whenever `0 ≤ c`. -/
theorem hasNonnegCoeffs_monomial (n : ℕ) {c : R} (hc : 0 ≤ c) :
    HasNonnegCoeffs (monomial n c : R⟦X⟧) := by
  rw [hasNonnegCoeffs_iff]; intro m; rw [coeff_monomial]; split_ifs <;> [exact hc; exact le_rfl]

/-- Mapping coefficients along an order-preserving ring homomorphism preserves
`HasNonnegCoeffs`. -/
theorem HasNonnegCoeffs.map {S : Type*} [Semiring S] [Preorder S] {f : R⟦X⟧}
    (hf : HasNonnegCoeffs f) (φ : R →+* S) (hφ : ∀ x : R, 0 ≤ x → 0 ≤ φ x) :
    HasNonnegCoeffs (f.map φ) := by
  rw [hasNonnegCoeffs_iff]
  intro n
  rw [coeff_map]
  exact hφ _ (hf.coeff_nonneg n)

end SemiringPreorder

section OrderedSemiring

variable {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]

/-- The multiplicative identity `1 : R⟦X⟧` has nonnegative coefficients over any ordered
semiring. -/
instance instHasNonnegCoeffsOne : HasNonnegCoeffs (1 : R⟦X⟧) := by
  rw [hasNonnegCoeffs_iff]; intro n; rw [coeff_one]
  split_ifs <;> [exact zero_le_one; exact le_rfl]

/-- The indeterminate `X : R⟦X⟧` has nonnegative coefficients over any ordered semiring. -/
instance instHasNonnegCoeffsX : HasNonnegCoeffs (X : R⟦X⟧) := by
  rw [hasNonnegCoeffs_iff]; intro n; rw [coeff_X]
  split_ifs <;> [exact zero_le_one; exact le_rfl]

/-- Nonnegative-coefficient formal power series are closed under addition. -/
instance instHasNonnegCoeffsAdd (f g : R⟦X⟧) [HasNonnegCoeffs f] [HasNonnegCoeffs g] :
    HasNonnegCoeffs (f + g) := by
  rw [hasNonnegCoeffs_iff]
  intro n
  rw [map_add]
  exact add_nonneg (coeff_nonneg f n) (coeff_nonneg g n)

/-- A finite sum of nonnegative-coefficient power series has nonnegative coefficients. -/
theorem hasNonnegCoeffs_sum {ι : Type*} (s : Finset ι) {f : ι → R⟦X⟧}
    (hf : ∀ i ∈ s, HasNonnegCoeffs (f i)) : HasNonnegCoeffs (∑ i ∈ s, f i) := by
  rw [hasNonnegCoeffs_iff]
  intro n
  rw [map_sum]
  exact Finset.sum_nonneg fun i hi ↦ (hf i hi).coeff_nonneg n

/-- Nonnegative-coefficient formal power series are closed under Cauchy multiplication. -/
instance instHasNonnegCoeffsMul (f g : R⟦X⟧) [HasNonnegCoeffs f] [HasNonnegCoeffs g] :
    HasNonnegCoeffs (f * g) := by
  rw [hasNonnegCoeffs_iff]
  intro n
  rw [coeff_mul]
  exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (coeff_nonneg f p.1) (coeff_nonneg g p.2)

/-- Nonnegative-coefficient formal power series are closed under natural-number powers. -/
instance instHasNonnegCoeffsPow (f : R⟦X⟧) [HasNonnegCoeffs f] (n : ℕ) :
    HasNonnegCoeffs (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; infer_instance
  | succ n _ => rw [pow_succ]; infer_instance

/-- Scaling a nonnegative-coefficient power series by a nonnegative scalar preserves
`HasNonnegCoeffs`. -/
theorem HasNonnegCoeffs.smul {c : R} (hc : 0 ≤ c) {f : R⟦X⟧} (hf : HasNonnegCoeffs f) :
    HasNonnegCoeffs (c • f) := by
  rw [hasNonnegCoeffs_iff]
  intro n
  rw [coeff_smul, smul_eq_mul]
  exact mul_nonneg hc (hf.coeff_nonneg n)

/-- Every formal power series with natural-number coefficients casts to a nonnegative-coefficient
power series over any ordered semiring. -/
instance instHasNonnegCoeffsMapNatCast (g : ℕ⟦X⟧) :
    HasNonnegCoeffs (g.map (Nat.castRingHom R)) := by
  rw [hasNonnegCoeffs_iff]
  intro n
  rw [coeff_map]
  exact Nat.cast_nonneg _

/-- The Catalan ordinary generating series mapped into any ordered semiring has nonnegative
coefficients. -/
theorem hasNonnegCoeffs_catalanSeries_map :
    HasNonnegCoeffs (catalanSeries.map (Nat.castRingHom R)) :=
  inferInstance

end OrderedSemiring

section OrderedCommSemiring

variable {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]

/-- Formal differentiation `d⁄dX` preserves `HasNonnegCoeffs` over any ordered commutative
semiring. -/
instance instHasNonnegCoeffsDerivative (f : R⟦X⟧) [HasNonnegCoeffs f] :
    HasNonnegCoeffs (d⁄dX f) := by
  rw [hasNonnegCoeffs_iff]
  intro n
  rw [coeff_derivative]
  exact mul_nonneg (coeff_nonneg f (n + 1)) (add_nonneg (Nat.cast_nonneg n) zero_le_one)

/-- Rescaling the variable by a nonnegative scalar `a ≥ 0` preserves `HasNonnegCoeffs`. -/
theorem HasNonnegCoeffs.rescale {a : R} (ha : 0 ≤ a) {f : R⟦X⟧} (hf : HasNonnegCoeffs f) :
    HasNonnegCoeffs (PowerSeries.rescale a f) := by
  rw [hasNonnegCoeffs_iff]
  intro n
  rw [coeff_rescale]
  exact mul_nonneg (pow_nonneg ha n) (hf.coeff_nonneg n)

end OrderedCommSemiring

section ExpAndWitnesses

/-- Over a partially ordered commutative `ℚ`-algebra in which nonnegative rationals map to
nonnegative elements, the formal exponential series `exp R` has nonnegative coefficients. -/
theorem hasNonnegCoeffs_exp {R : Type*} [CommRing R] [PartialOrder R]
    [Algebra ℚ R] (hQ : ∀ q : ℚ, 0 ≤ q → 0 ≤ algebraMap ℚ R q) : HasNonnegCoeffs (exp R) := by
  rw [hasNonnegCoeffs_iff]
  intro n
  rw [coeff_exp]
  exact hQ _ (by positivity)

/-- The real formal exponential series `exp ℝ` has nonnegative coefficients. -/
instance instHasNonnegCoeffsExpReal : HasNonnegCoeffs (exp ℝ) :=
  hasNonnegCoeffs_exp fun _ hq ↦ by simpa using hq

/-- The rational formal exponential series `exp ℚ` has nonnegative coefficients. -/
instance instHasNonnegCoeffsExpRat : HasNonnegCoeffs (exp ℚ) :=
  hasNonnegCoeffs_exp fun _ hq ↦ hq

/-- Over any strictly ordered ring, `-1 : R⟦X⟧` does not have nonnegative coefficients. -/
theorem not_hasNonnegCoeffs_neg_one {R : Type*} [Ring R] [PartialOrder R] [IsStrictOrderedRing R] :
    ¬HasNonnegCoeffs (-1 : R⟦X⟧) := by
  rw [hasNonnegCoeffs_iff]
  intro h
  have h0 := h 0
  rw [map_neg, coeff_zero_eq_constantCoeff, map_one] at h0
  exact not_le_of_gt (neg_neg_of_pos zero_lt_one) h0

/-- Non-vacuity witness: there exists a real formal power series with nonnegative coefficients. -/
theorem exists_hasNonnegCoeffs_real : ∃ f : ℝ⟦X⟧, HasNonnegCoeffs f :=
  ⟨exp ℝ, inferInstance⟩

/-- Non-tautology witness: there exists a real formal power series whose coefficients are not all
nonnegative. -/
theorem exists_not_hasNonnegCoeffs_real : ∃ f : ℝ⟦X⟧, ¬HasNonnegCoeffs f :=
  ⟨-1, not_hasNonnegCoeffs_neg_one⟩

end ExpAndWitnesses

/-! ### Real Monotonicity and Complex Open-Disc Dominance -/

section OpenDiscDominance

/-- Complexification `ℝ⟦X⟧ → ℂ⟦X⟧` preserves the open-disc convergence condition at every radius
`R₀ : ℝ`. -/
@[simp]
theorem onOpenDisc_map_ofReal_iff {f : ℝ⟦X⟧} {R₀ : ℝ} :
    (f.map (algebraMap ℝ ℂ)).OnOpenDisc R₀ ↔ f.OnOpenDisc R₀ := by
  simp only [onOpenDisc_iff, isRestricted_iff', coeff_map]
  have hnorm : ∀ x : ℝ, ‖algebraMap ℝ ℂ x‖ = ‖x‖ := Complex.norm_real
  simp_rw [hnorm]

/-- If `f : ℝ⟦X⟧` lies on the open disc of radius `R₀`, then so does its complexification
`f.map (algebraMap ℝ ℂ)`. -/
theorem OnOpenDisc.map_ofReal {f : ℝ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀) :
    (f.map (algebraMap ℝ ℂ)).OnOpenDisc R₀ :=
  onOpenDisc_map_ofReal_iff.mpr hf

/-- Evaluating a real formal power series `f : ℝ⟦X⟧` at a real point coerced to `ℂ` agrees with
coercing its real evaluation `f.evalAt x` to `ℂ`. -/
@[simp]
theorem evalAt_complex_ofReal (f : ℝ⟦X⟧) (x : ℝ) :
    f.evalAt (x : ℂ) = ((f.evalAt x : ℝ) : ℂ) := by
  rw [evalAt_def f (x : ℂ), evalAt_def f x, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  simp [Algebra.smul_def]

variable {f : ℝ⟦X⟧} [HasNonnegCoeffs f] {R₀ : ℝ}

/-- A real power series with nonnegative coefficients on the open disc of radius `R₀` takes
nonnegative values at every real point `0 ≤ r < R₀`. -/
theorem evalAt_nonneg (hf : f.OnOpenDisc R₀) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < R₀) :
    0 ≤ f.evalAt r := by
  have hrR : ‖r‖ < R₀ := by rwa [Real.norm_of_nonneg hr0]
  exact (hf.hasSum_evalAt hrR).nonneg fun n ↦ smul_nonneg (coeff_nonneg f n) (pow_nonneg hr0 n)

/-- A real power series with nonnegative coefficients on the open disc of radius `R₀` is monotone
on `[0, R₀)`. -/
theorem evalAt_mono (hf : f.OnOpenDisc R₀) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂)
    (hr₂ : r₂ < R₀) : f.evalAt r₁ ≤ f.evalAt r₂ := by
  have hr₁R : ‖r₁‖ < R₀ := (Real.norm_of_nonneg hr₁).trans_lt (hr₁₂.trans_lt hr₂)
  have hr₂R : ‖r₂‖ < R₀ := (Real.norm_of_nonneg (hr₁.trans hr₁₂)).trans_lt hr₂
  exact hasSum_le (fun n ↦ smul_le_smul_of_nonneg_left (pow_le_pow_left₀ hr₁ hr₁₂ n)
    (coeff_nonneg f n)) (hf.hasSum_evalAt hr₁R) (hf.hasSum_evalAt hr₂R)

/-- **Complex open-disc dominance** (`evalAt` form): for `f : ℝ⟦X⟧` with nonnegative coefficients
on the open disc of radius `R₀`, `‖f.evalAt z‖ ≤ f.evalAt ‖z‖` whenever `‖z‖ < R₀`. -/
theorem norm_evalAt_complex_le (hf : f.OnOpenDisc R₀) {z : ℂ} (hz : ‖z‖ < R₀) :
    ‖f.evalAt z‖ ≤ f.evalAt ‖z‖ := by
  have hsum : Summable fun n ↦ ‖coeff n f • z ^ n‖ := hf.summable_norm_smul_pow hz
  rw [evalAt_def f z, evalAt_def f ‖z‖]
  refine (norm_tsum_le_tsum_norm hsum).trans_eq ?_
  refine tsum_congr fun n ↦ ?_
  rw [norm_smul, norm_pow, Real.norm_of_nonneg (coeff_nonneg f n), smul_eq_mul]

/-- **Complex open-disc dominance** (complexified series form): for `f : ℝ⟦X⟧` with nonnegative
coefficients on the open disc of radius `R₀`, `‖(f.map (algebraMap ℝ ℂ)).evalAt z‖ ≤ f.evalAt ‖z‖`
whenever `‖z‖ < R₀`. -/
theorem norm_evalAt_map_ofReal_le (hf : f.OnOpenDisc R₀) {z : ℂ} (hz : ‖z‖ < R₀) :
    ‖(f.map (algebraMap ℝ ℂ)).evalAt z‖ ≤ f.evalAt ‖z‖ := by
  rw [evalAt_map_algebraMap]
  exact norm_evalAt_complex_le hf hz

end OpenDiscDominance

/-! ### The Daffodil Strict Dominance Lemma -/

private lemma inv_norm_smul_term {z : ℂ} (hz0 : 0 < ‖z‖) {a : ℝ} (ha : 0 < a) (p : ℕ) :
    ‖a • z ^ p‖⁻¹ • (a • z ^ p) = z ^ p / (‖z‖ : ℂ) ^ p := by
  rw [norm_smul, norm_pow, Real.norm_of_nonneg ha.le, mul_inv, mul_smul,
    Complex.real_smul, Complex.real_smul, Complex.real_smul]
  push_cast
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hzp : (‖z‖ : ℂ) ^ p ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hz0.ne')
  field_simp

private lemma not_sameRay_terms {f : ℝ⟦X⟧} {z : ℂ} {p q : ℕ} (hz0 : 0 < ‖z‖)
    (hp : 0 < coeff p f) (hq : 0 < coeff q f)
    (hne : z ^ p / (‖z‖ : ℂ) ^ p ≠ z ^ q / (‖z‖ : ℂ) ^ q) :
    ¬SameRay ℝ (coeff p f • z ^ p) (coeff q f • z ^ q) := by
  rw [sameRay_iff_inv_norm_smul_eq]
  push Not
  have hup : 0 < ‖coeff p f • z ^ p‖ := by
    rw [norm_smul, norm_pow, Real.norm_of_nonneg hp.le]
    positivity
  have hvq : 0 < ‖coeff q f • z ^ q‖ := by
    rw [norm_smul, norm_pow, Real.norm_of_nonneg hq.le]
    positivity
  refine ⟨norm_pos_iff.mp hup, norm_pos_iff.mp hvq, ?_⟩
  rwa [inv_norm_smul_term hz0 hp p, inv_norm_smul_term hz0 hq q]

section Daffodil

variable {f : ℝ⟦X⟧} [HasNonnegCoeffs f] {R₀ : ℝ}

/-- **Daffodil strict dominance lemma** (general non-aligned exponent form, `evalAt` version): if
`f : ℝ⟦X⟧` has nonnegative coefficients on the open disc of radius `R₀`, `0 < ‖z‖ < R₀`, and
two positive coefficients `coeff p f > 0`, `coeff q f > 0` have distinct unit directions
`z ^ p / ‖z‖ ^ p ≠ z ^ q / ‖z‖ ^ q`, then `‖f.evalAt z‖ < f.evalAt ‖z‖`. -/
theorem norm_evalAt_complex_lt_of_unit_pow_ne (hf : f.OnOpenDisc R₀) {z : ℂ}
    (hz0 : 0 < ‖z‖) (hzR : ‖z‖ < R₀) {p q : ℕ}
    (hp : 0 < coeff p f) (hq : 0 < coeff q f)
    (hne : z ^ p / (‖z‖ : ℂ) ^ p ≠ z ^ q / (‖z‖ : ℂ) ^ q) :
    ‖f.evalAt z‖ < f.evalAt ‖z‖ := by
  have hpq : p ≠ q := fun h ↦ hne (h ▸ rfl)
  have hlt : ‖coeff p f • z ^ p + coeff q f • z ^ q‖ <
      ‖coeff p f • z ^ p‖ + ‖coeff q f • z ^ q‖ :=
    not_sameRay_iff_norm_add_lt.mp (not_sameRay_terms hz0 hp hq hne)
  let s : Finset ℕ := {p, q}
  have hsum_z : Summable fun n ↦ ‖coeff n f • z ^ n‖ := hf.summable_norm_smul_pow hzR
  have hsum_r : Summable fun n ↦ coeff n f • ‖z‖ ^ n := by
    have hnorm : ‖(‖z‖ : ℝ)‖ < R₀ := by rwa [Real.norm_of_nonneg (norm_nonneg z)]
    exact (hf.hasSum_evalAt hnorm).summable
  rw [evalAt_def f z, ← hsum_z.of_norm.sum_add_tsum_compl (s := s),
    evalAt_def f ‖z‖, ← hsum_r.sum_add_tsum_compl (s := s),
    Finset.sum_pair hpq, Finset.sum_pair hpq]
  have hs_r : coeff p f • ‖z‖ ^ p + coeff q f • ‖z‖ ^ q =
      ‖coeff p f • z ^ p‖ + ‖coeff q f • z ^ q‖ := by
    rw [norm_smul, norm_pow, Real.norm_of_nonneg hp.le,
      norm_smul, norm_pow, Real.norm_of_nonneg hq.le, smul_eq_mul, smul_eq_mul]
  have htail : ‖∑' n : ((s : Set ℕ)ᶜ : Set ℕ), coeff (n : ℕ) f • z ^ (n : ℕ)‖ ≤
      ∑' n : ((s : Set ℕ)ᶜ : Set ℕ), coeff (n : ℕ) f • ‖z‖ ^ (n : ℕ) := by
    refine (norm_tsum_le_tsum_norm (hsum_z.subtype _)).trans_eq ?_
    refine tsum_congr fun n ↦ ?_
    rw [norm_smul, norm_pow, Real.norm_of_nonneg (coeff_nonneg f n), smul_eq_mul]
  rw [hs_r]
  exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hlt htail)

/-- **Daffodil strict dominance lemma** (general non-aligned exponent form, complexified series
version): if `0 < coeff p f`, `0 < coeff q f`, and `z ^ p / ‖z‖ ^ p ≠ z ^ q / ‖z‖ ^ q` for
`0 < ‖z‖ < R₀`, then `‖(f.map (algebraMap ℝ ℂ)).evalAt z‖ < f.evalAt ‖z‖`. -/
theorem norm_evalAt_map_ofReal_lt_of_unit_pow_ne (hf : f.OnOpenDisc R₀) {z : ℂ}
    (hz0 : 0 < ‖z‖) (hzR : ‖z‖ < R₀) {p q : ℕ}
    (hp : 0 < coeff p f) (hq : 0 < coeff q f)
    (hne : z ^ p / (‖z‖ : ℂ) ^ p ≠ z ^ q / (‖z‖ : ℂ) ^ q) :
    ‖(f.map (algebraMap ℝ ℂ)).evalAt z‖ < f.evalAt ‖z‖ := by
  rw [evalAt_map_algebraMap]
  exact norm_evalAt_complex_lt_of_unit_pow_ne hf hz0 hzR hp hq hne

/-- **Daffodil strict dominance lemma** (consecutive positive coefficients, `evalAt` version): if
`0 < coeff p f` and `0 < coeff (p + 1) f`, then `‖f.evalAt z‖ < f.evalAt ‖z‖` for every `z : ℂ`
with `0 < ‖z‖ < R₀` and `z ≠ ‖z‖` (off the positive real ray). -/
theorem norm_evalAt_complex_lt_of_consecutive_pos (hf : f.OnOpenDisc R₀) {z : ℂ}
    (hz0 : 0 < ‖z‖) (hzR : ‖z‖ < R₀) (hz : z ≠ (‖z‖ : ℂ)) {p : ℕ}
    (hp : 0 < coeff p f) (hp1 : 0 < coeff (p + 1) f) :
    ‖f.evalAt z‖ < f.evalAt ‖z‖ := by
  refine norm_evalAt_complex_lt_of_unit_pow_ne hf hz0 hzR hp hp1 ?_
  have hzr0 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz0.ne'
  have hu1 : z / (‖z‖ : ℂ) ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq hzr0]
    exact hz
  have hup0 : z ^ p / (‖z‖ : ℂ) ^ p ≠ 0 :=
    div_ne_zero (pow_ne_zero p (norm_pos_iff.mp hz0)) (pow_ne_zero p hzr0)
  intro heq
  apply hu1
  apply mul_left_cancel₀ hup0
  rw [mul_one, ← mul_div_mul_comm, ← pow_succ, ← pow_succ, heq]

/-- **Daffodil strict dominance lemma** (consecutive positive coefficients, complexified series
version): if `0 < coeff p f` and `0 < coeff (p + 1) f`, then
`‖(f.map (algebraMap ℝ ℂ)).evalAt z‖ < f.evalAt ‖z‖` for every `z : ℂ` with `0 < ‖z‖ < R₀` and
`z ≠ ‖z‖`. -/
theorem norm_evalAt_map_ofReal_lt_of_consecutive_pos (hf : f.OnOpenDisc R₀) {z : ℂ}
    (hz0 : 0 < ‖z‖) (hzR : ‖z‖ < R₀) (hz : z ≠ (‖z‖ : ℂ)) {p : ℕ}
    (hp : 0 < coeff p f) (hp1 : 0 < coeff (p + 1) f) :
    ‖(f.map (algebraMap ℝ ℂ)).evalAt z‖ < f.evalAt ‖z‖ := by
  rw [evalAt_map_algebraMap]
  exact norm_evalAt_complex_lt_of_consecutive_pos hf hz0 hzR hz hp hp1

end Daffodil

/-! ### The Vivanti–Pringsheim Singularity Theorem -/

private lemma changeOriginSeries_apply_const (f : ℝ⟦X⟧) (x₀ Δ : ℝ) (k l : ℕ) :
    ((FormalMultilinearSeries.ofScalars ℂ fun n ↦ ((coeff n f : ℝ) : ℂ)).changeOriginSeries
      k l (fun _ ↦ (x₀ : ℂ))) (fun _ ↦ (Δ : ℂ)) =
      ((((k + l).choose k : ℝ) * coeff (k + l) f * x₀ ^ l * Δ ^ k : ℝ) : ℂ) := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ ((coeff n f : ℝ) : ℂ)
  rw [FormalMultilinearSeries.changeOriginSeries, sum_apply, sum_apply]
  simp only [FormalMultilinearSeries.changeOriginSeriesTerm_apply]
  have hpiece : ∀ s : Finset (Fin (k + l)),
      p (k + l) (s.piecewise (fun _ ↦ (x₀ : ℂ)) (fun _ ↦ (Δ : ℂ))) =
      ((coeff (k + l) f : ℝ) : ℂ) * (x₀ : ℂ) ^ s.card * (Δ : ℂ) ^ (k + l - s.card) := by
    intro s
    simp only [p, FormalMultilinearSeries.ofScalars, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, Fin.prod_ofFn, Finset.prod_piecewise,
      Finset.prod_const, Finset.univ_inter, Finset.sdiff_eq_inter_compl,
      Finset.card_compl, Fintype.card_fin, smul_eq_mul]
    ring
  have hcard : Fintype.card {s : Finset (Fin (k + l)) // s.card = l} = (k + l).choose k := by
    have heq : Fintype.card {s : Finset (Fin (k + l)) // s.card = l} =
        ((Finset.univ : Finset (Fin (k + l))).powersetCard l).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        ⟨fun s ↦ ⟨s.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.property⟩⟩,
         fun s ↦ ⟨s.val, (Finset.mem_powersetCard.mp s.property).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      ← Nat.choose_symm_add]
  calc
    ∑ s : {s : Finset (Fin (k + l)) // s.card = l},
        p (k + l) (s.val.piecewise (fun _ ↦ (x₀ : ℂ)) (fun _ ↦ (Δ : ℂ)))
      = ∑ _s : {s : Finset (Fin (k + l)) // s.card = l},
          ((coeff (k + l) f : ℝ) : ℂ) * (x₀ : ℂ) ^ l * (Δ : ℂ) ^ k := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hpiece s.val, s.property, add_tsub_cancel_right]
    _ = (Fintype.card {s : Finset (Fin (k + l)) // s.card = l} : ℕ) •
          (((coeff (k + l) f : ℝ) : ℂ) * (x₀ : ℂ) ^ l * (Δ : ℂ) ^ k) := Finset.sum_const _
    _ = ((((k + l).choose k : ℝ) * coeff (k + l) f * x₀ ^ l * Δ ^ k : ℝ) : ℂ) := by
        rw [hcard, nsmul_eq_mul]
        push_cast
        ring

private lemma ofScalars_changeOrigin_apply (f : ℝ⟦X⟧) (x₀ Δ : ℝ) (k : ℕ)
    (hx₀ : (‖(x₀ : ℂ)‖₊ : ℝ≥0∞) <
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ ((coeff n f : ℝ) : ℂ)).radius) :
    ((FormalMultilinearSeries.ofScalars ℂ fun n ↦ ((coeff n f : ℝ) : ℂ)).changeOrigin (x₀ : ℂ) k)
      (fun _ ↦ (Δ : ℂ)) =
      (((∑' l : ℕ, ((k + l).choose k : ℝ) * coeff (k + l) f * x₀ ^ l) * Δ ^ k : ℝ) : ℂ) := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ ((coeff n f : ℝ) : ℂ)
  have hmem : (x₀ : ℂ) ∈ Metric.eball (0 : ℂ) (p.changeOriginSeries k).radius := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact hx₀.trans_le (p.le_changeOriginSeries_radius k)
  have hsum_eval := hasSum_apply
    ((p.changeOriginSeries k).hasSum hmem) (fun _ ↦ (Δ : ℂ))
  have hcongr : (fun l ↦ (p.changeOriginSeries k l (fun _ ↦ (x₀ : ℂ))) (fun _ ↦ (Δ : ℂ))) =
      fun l ↦ ((((k + l).choose k : ℝ) * coeff (k + l) f * x₀ ^ l * Δ ^ k : ℝ) : ℂ) :=
    funext (changeOriginSeries_apply_const f x₀ Δ k)
  rw [hcongr] at hsum_eval
  rw [FormalMultilinearSeries.changeOrigin, ← hsum_eval.tsum_eq, ← Complex.ofReal_tsum,
    tsum_mul_right]

private lemma partial_sum_le_tsum_changeOrigin (f : ℝ⟦X⟧) [HasNonnegCoeffs f]
    {x₀ Δ : ℝ} (hx₀ : 0 ≤ x₀) (hΔ : 0 ≤ Δ)
    (hinner : ∀ k : ℕ, Summable fun l : ℕ ↦ ((k + l).choose k : ℝ) * coeff (k + l) f * x₀ ^ l)
    (houter : Summable fun k : ℕ ↦
      (∑' l : ℕ, ((k + l).choose k : ℝ) * coeff (k + l) f * x₀ ^ l) * Δ ^ k)
    (N : ℕ) :
    ∑ n ∈ Finset.range N, coeff n f * (x₀ + Δ) ^ n ≤
      ∑' k : ℕ, (∑' l : ℕ, ((k + l).choose k : ℝ) * coeff (k + l) f * x₀ ^ l) * Δ ^ k := by
  have hswap : ∀ M : ℕ, ∑ n ∈ Finset.range M, coeff n f * (x₀ + Δ) ^ n =
      ∑ k ∈ Finset.range M, (∑ l ∈ Finset.range (M - k),
        ((k + l).choose k : ℝ) * coeff (k + l) f * x₀ ^ l) * Δ ^ k := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, add_comm x₀ Δ, add_pow, Finset.mul_sum]
      rw [Finset.sum_range_succ _ M, Finset.sum_range_succ _ M]
      have hsub0 : M + 1 - M = 1 := by omega
      rw [hsub0, Finset.sum_range_one, add_zero, Nat.sub_self, pow_zero, Nat.choose_self,
        Nat.cast_one, one_mul, mul_one, mul_one, mul_one, ← add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkM : k < M := Finset.mem_range.mp hk
      have hM1 : M + 1 - k = (M - k) + 1 := by omega
      have hadd : k + (M - k) = M := by omega
      rw [hM1, Finset.sum_range_succ, add_mul, hadd]
      ring
  rw [hswap N]
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
    (houter.sum_le_tsum (Finset.range N) fun k _ ↦
      mul_nonneg (tsum_nonneg fun l ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (coeff_nonneg f (k + l))) (pow_nonneg hx₀ l))
        (pow_nonneg hΔ k))
  exact mul_le_mul_of_nonneg_right
    ((hinner k).sum_le_tsum (Finset.range (N - k)) fun l _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (coeff_nonneg f (k + l))) (pow_nonneg hx₀ l))
    (pow_nonneg hΔ k)

private lemma eventuallyEq_evalAt_of_eqOn_Ioo {f : ℝ⟦X⟧} {r δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_r : δ < r) {g : ℂ → ℂ}
    (hg_ball : AnalyticOnNhd ℂ g (Metric.ball (r : ℂ) δ))
    (hF_an : AnalyticOnNhd ℂ (f.map (algebraMap ℝ ℂ)).evalAt (Metric.ball (0 : ℂ) r))
    (hg_eq : ∀ x ∈ Set.Ioo (0 : ℝ) r, g x = f.evalAt x) :
    g =ᶠ[𝓝 ((r - δ / 4 : ℝ) : ℂ)] (f.map (algebraMap ℝ ℂ)).evalAt := by
  let F : ℂ → ℂ := (f.map (algebraMap ℝ ℂ)).evalAt
  let U : Set ℂ := Metric.ball (0 : ℂ) r ∩ Metric.ball (r : ℂ) δ
  have hU_open : IsOpen U := Metric.isOpen_ball.inter Metric.isOpen_ball
  have hU_pre : IsPreconnected U :=
    ((convex_ball (0 : ℂ) r).inter (convex_ball (r : ℂ) δ)).isPreconnected
  set x₀ : ℝ := r - δ / 4 with hx₀_def
  have hx₀_pos : 0 < x₀ := by linarith
  have hx₀_lt_r : x₀ < r := by linarith
  have hx₀_U : (x₀ : ℂ) ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx₀_pos.le]
      exact hx₀_lt_r
    · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, show x₀ - r = -(δ / 4) by linarith, abs_neg, abs_of_pos (by positivity)]
      linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] (x₀ : ℂ), g z = F z := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    obtain ⟨W, hW_open, hx₀W, hWV⟩ := hV
    obtain ⟨ε, hε_pos, hεW⟩ := Metric.isOpen_iff.mp hW_open (x₀ : ℂ) hx₀W
    set y : ℝ := x₀ + min (ε / 2) (δ / 8) with hy_def
    have hy_gt : x₀ < y := lt_add_of_pos_right x₀ (lt_min (half_pos hε_pos) (by positivity))
    have hy_lt_r : y < r := by
      have h1 : min (ε / 2) (δ / 8) ≤ δ / 8 := min_le_right _ _
      linarith
    have hy_pos : 0 < y := hx₀_pos.trans hy_gt
    have hy_W : (y : ℂ) ∈ W := by
      apply hεW
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hy_gt)]
      have h1 : min (ε / 2) (δ / 8) ≤ ε / 2 := min_le_left _ _
      linarith
    have hy_ne : (y : ℂ) ≠ (x₀ : ℂ) := Complex.ofReal_inj.not.mpr hy_gt.ne'
    refine ⟨(y : ℂ), hWV ⟨hy_W, hy_ne⟩, ?_⟩
    rw [hg_eq y ⟨hy_pos, hy_lt_r⟩]
    simp only [F, evalAt_map_algebraMap, evalAt_complex_ofReal]
  have heqOn : Set.EqOn g F U :=
    (hg_ball.mono Set.inter_subset_right).eqOn_of_preconnected_of_frequently_eq
      (hF_an.mono Set.inter_subset_left) hU_pre hx₀_U hfreq
  exact Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hx₀_U, heqOn⟩

/-- **Vivanti–Pringsheim singularity theorem** (real-interval form): if `f : ℝ⟦X⟧` has nonnegative
coefficients and finite positive radius of convergence `f.radius = ENNReal.ofReal r` (`0 < r`),
then there exists no function `g : ℂ → ℂ` complex-analytic at `(r : ℂ)` that agrees with
`f.evalAt` on the open real interval `(0, r)`. -/
theorem not_exists_analyticAt_radius_of_hasNonnegCoeffs {f : ℝ⟦X⟧} [HasNonnegCoeffs f]
    {r : ℝ} (hr : 0 < r) (hrad : f.radius = ENNReal.ofReal r) :
    ¬∃ g : ℂ → ℂ, AnalyticAt ℂ g (r : ℂ) ∧ ∀ x ∈ Set.Ioo (0 : ℝ) r, g x = f.evalAt x := by
  rintro ⟨g, hg_an, hg_eq⟩
  obtain ⟨δ₀, hδ₀_pos, hg_ball₀⟩ := hg_an.exists_ball_analyticOnNhd
  set δ : ℝ := min δ₀ (r / 2) with hδ_def
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (half_pos hr)
  have hδ_lt_r : δ < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  have hg_ball : AnalyticOnNhd ℂ g (Metric.ball (r : ℂ) δ) :=
    hg_ball₀.mono (Metric.ball_subset_ball (min_le_left _ _))
  let fc : ℂ⟦X⟧ := f.map (algebraMap ℝ ℂ)
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n fc
  have hp_eq : p = FormalMultilinearSeries.ofScalars ℂ fun n ↦ ((coeff n f : ℝ) : ℂ) := by
    ext n; simp [p, fc]
  have hfc_rad : fc.radius = ENNReal.ofReal r := by rw [radius_map _ Complex.norm_real, hrad]
  have hp_rad : p.radius = ENNReal.ofReal r := by rw [← radius_eq_radius_ofScalars ℂ fc, hfc_rad]
  have hp_pos : 0 < p.radius := hp_rad ▸ ENNReal.ofReal_pos.mpr hr
  let F : ℂ → ℂ := fc.evalAt
  have hF_sum : F = p.sum := funext fun z ↦ evalAt_eq_ofScalarsSum fc z
  have hF_series : HasFPowerSeriesOnBall F p 0 (ENNReal.ofReal r) :=
    hF_sum ▸ hp_rad ▸ p.hasFPowerSeriesOnBall hp_pos
  have hF_an : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) r) :=
    Metric.eball_ofReal (x := (0 : ℂ)) (ε := r) ▸ hF_series.analyticOnNhd
  set x₀ : ℝ := r - δ / 4 with hx₀_def
  have hx₀_pos : 0 < x₀ := by linarith
  have hx₀_lt_r : x₀ < r := by linarith
  have hev : g =ᶠ[𝓝 (x₀ : ℂ)] F :=
    eventuallyEq_evalAt_of_eqOn_Ioo hδ_pos hδ_lt_r hg_ball hF_an hg_eq
  let R' : ℝ≥0 := ⟨7 * δ / 16, by positivity⟩
  have hR'_pos : 0 < R' := Nonneg.mk_lt_mk.mpr (by positivity)
  have hclosed_sub : Metric.closedBall (x₀ : ℂ) R' ⊆ Metric.ball (r : ℂ) δ := by
    intro w hw
    rw [Metric.mem_closedBall] at hw
    rw [Metric.mem_ball]
    have hdist : dist (x₀ : ℂ) (r : ℂ) = δ / 4 := by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show x₀ - r = -(δ / 4) by linarith, abs_neg, abs_of_pos (by positivity)]
    calc dist w (r : ℂ) ≤ dist w (x₀ : ℂ) + dist (x₀ : ℂ) (r : ℂ) := dist_triangle _ _ _
      _ ≤ (7 * δ / 16) + δ / 4 := add_le_add hw hdist.le
      _ < δ := by linarith
  have hg_diff : DifferentiableOn ℂ g (Metric.closedBall (x₀ : ℂ) R') :=
    (hg_ball.mono hclosed_sub).differentiableOn
  have hg_cauchy : HasFPowerSeriesOnBall g (cauchyPowerSeries g (x₀ : ℂ) R') (x₀ : ℂ) R' :=
    hg_diff.hasFPowerSeriesOnBall hR'_pos
  have hx₀_nnnorm : (‖(x₀ : ℂ)‖₊ : ℝ≥0∞) < ENNReal.ofReal r := by
    have hnn : (‖(x₀ : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal x₀ := by
      rw [ENNReal.ofReal_eq_coe_nnreal hx₀_pos.le]
      congr 1
      ext
      simp [abs_of_pos hx₀_pos]
    rw [hnn]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hx₀_lt_r
  have hF_x₀ : HasFPowerSeriesOnBall F (p.changeOrigin (x₀ : ℂ)) (x₀ : ℂ)
      (ENNReal.ofReal r - ‖(x₀ : ℂ)‖₊) := by
    simpa only [zero_add] using hF_series.changeOrigin hx₀_nnnorm
  have hg_x₀_at : HasFPowerSeriesAt g (p.changeOrigin (x₀ : ℂ)) (x₀ : ℂ) :=
    hF_x₀.hasFPowerSeriesAt.congr hev.symm
  rcases hg_x₀_at with ⟨r₁, hg_x₀_ball⟩
  have hg_p_R' : HasFPowerSeriesOnBall g (p.changeOrigin (x₀ : ℂ)) (x₀ : ℂ) R' :=
    hg_x₀_ball.exchange_radius hg_cauchy
  set Δ : ℝ := 3 * δ / 8 with hΔ_def
  have hΔ_pos : 0 < Δ := by positivity
  have hΔ_mem : (Δ : ℂ) ∈ Metric.eball (0 : ℂ) R' := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe,
      ← NNReal.coe_lt_coe]
    have h1 : (‖(Δ : ℂ)‖₊ : ℝ) = Δ := by simp [abs_of_pos hΔ_pos]
    have h2 : (R' : ℝ) = 7 * δ / 16 := rfl
    linarith
  have hsum_Δ : Summable fun k : ℕ ↦ (p.changeOrigin (x₀ : ℂ) k) (fun _ ↦ (Δ : ℂ)) :=
    (hg_p_R'.hasSum hΔ_mem).summable
  have hx₀_rad' : (‖(x₀ : ℂ)‖₊ : ℝ≥0∞) <
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ ((coeff n f : ℝ) : ℂ)).radius := by
    rwa [← hp_eq, hp_rad]
  have houter : Summable fun k : ℕ ↦
      (∑' l : ℕ, ((k + l).choose k : ℝ) * coeff (k + l) f * x₀ ^ l) * Δ ^ k := by
    have hre : Summable fun k : ℕ ↦
        Complex.re ((p.changeOrigin (x₀ : ℂ) k) (fun _ ↦ (Δ : ℂ))) :=
      Complex.reCLM.summable hsum_Δ
    refine hre.congr fun k ↦ ?_
    change ((p.changeOrigin (x₀ : ℂ) k) (fun _ ↦ (Δ : ℂ))).re = _
    rw [hp_eq, ofScalars_changeOrigin_apply f x₀ Δ k hx₀_rad', Complex.ofReal_re]
  have hinner : ∀ k : ℕ, Summable fun l : ℕ ↦
      ((k + l).choose k : ℝ) * coeff (k + l) f * x₀ ^ l := by
    intro k
    let p₀ := FormalMultilinearSeries.ofScalars ℂ fun n ↦ ((coeff n f : ℝ) : ℂ)
    have hmem : (x₀ : ℂ) ∈ Metric.eball (0 : ℂ) (p₀.changeOriginSeries k).radius := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
      exact hx₀_rad'.trans_le (p₀.le_changeOriginSeries_radius k)
    have hclm := hasSum_apply
      ((p₀.changeOriginSeries k).hasSum hmem) (fun _ ↦ (1 : ℂ))
    have hre := (Complex.reCLM.hasSum hclm).summable
    refine hre.congr fun l ↦ ?_
    change ((p₀.changeOriginSeries k l (fun _ ↦ (x₀ : ℂ))) (fun _ ↦ ((1 : ℝ) : ℂ))).re = _
    rw [changeOriginSeries_apply_const f x₀ 1 k l, one_pow, mul_one, Complex.ofReal_re]
  set x₁ : ℝ := x₀ + Δ with hx₁_def
  have hx₁_pos : 0 < x₁ := add_pos hx₀_pos hΔ_pos
  have hx₁_gt : r < x₁ := by linarith
  have hsum_x₁ : Summable fun n : ℕ ↦ coeff n f * x₁ ^ n :=
    summable_of_sum_range_le (fun n ↦ mul_nonneg (coeff_nonneg f n) (pow_nonneg hx₁_pos.le n))
      (partial_sum_le_tsum_changeOrigin f hx₀_pos.le hΔ_pos.le hinner houter)
  let x₁_nn : ℝ≥0 := ⟨x₁, hx₁_pos.le⟩
  have hbound : ∀ n : ℕ, ‖coeff n f‖ * (x₁_nn : ℝ) ^ n ≤ ∑' n, coeff n f * x₁ ^ n := by
    intro n
    rw [Real.norm_of_nonneg (coeff_nonneg f n)]
    exact hsum_x₁.le_tsum n fun m _ ↦ mul_nonneg (coeff_nonneg f m) (pow_nonneg hx₁_pos.le m)
  have hrad_ge : (x₁_nn : ℝ≥0∞) ≤ f.radius :=
    le_radius_of_bound (∑' n, coeff n f * x₁ ^ n) hbound
  rw [hrad, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff hr.le] at hrad_ge
  exact hx₁_gt.not_ge hrad_ge

/-- **Vivanti–Pringsheim singularity theorem** (complex open-disc form): if `f : ℝ⟦X⟧` has
nonnegative coefficients and finite positive radius of convergence `f.radius = ENNReal.ofReal r`
(`0 < r`), then there exists no function `g : ℂ → ℂ` complex-analytic at `(r : ℂ)` that agrees
with `(f.map (algebraMap ℝ ℂ)).evalAt` on the open disc `Metric.ball 0 r`. -/
theorem not_exists_analyticAt_radius_eqOn_ball {f : ℝ⟦X⟧} [HasNonnegCoeffs f]
    {r : ℝ} (hr : 0 < r) (hrad : f.radius = ENNReal.ofReal r) :
    ¬∃ g : ℂ → ℂ, AnalyticAt ℂ g (r : ℂ) ∧
      Set.EqOn g (f.map (algebraMap ℝ ℂ)).evalAt (Metric.ball (0 : ℂ) r) := by
  rintro ⟨g, hg_an, hg_eq⟩
  refine not_exists_analyticAt_radius_of_hasNonnegCoeffs hr hrad ⟨g, hg_an, fun x hx ↦ ?_⟩
  have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
    exact hx.2
  rw [hg_eq hx_ball, evalAt_map_algebraMap, evalAt_complex_ofReal]

/-- **Location of dominant singularities on the positive real axis**: if `f : ℝ⟦X⟧` has
nonnegative coefficients and finite positive convergence radius `f.radius = ENNReal.ofReal r`
(`0 < r < R`), and `g : ℂ → ℂ` is complex-analytic at every point of `Metric.ball 0 R \ S` and
agrees with `f.evalAt` on `(0, r)`, then `(r : ℂ) ∈ S`. -/
theorem mem_singularSet_of_hasNonnegCoeffs {f : ℝ⟦X⟧} [HasNonnegCoeffs f]
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hrad : f.radius = ENNReal.ofReal r)
    {S : Set ℂ} {g : ℂ → ℂ}
    (hg_an : ∀ z ∈ Metric.ball (0 : ℂ) R \ S, AnalyticAt ℂ g z)
    (hg_eq : ∀ x ∈ Set.Ioo (0 : ℝ) r, g x = f.evalAt x) :
    (r : ℂ) ∈ S := by
  by_contra hrS
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact hrR
  exact not_exists_analyticAt_radius_of_hasNonnegCoeffs hr hrad
    ⟨g, hg_an (r : ℂ) ⟨hr_ball, hrS⟩, hg_eq⟩

/-- Non-vacuity witness for the Vivanti–Pringsheim singularity theorem and dominant positive
singularity corollary: the geometric series `mk 1 : ℝ⟦X⟧` has nonnegative coefficients, finite
positive convergence radius `1`, and meromorphic continuation `(1 - z)⁻¹` on `Metric.ball 0 2 \ {1}`
with pole at `1`. -/
theorem exists_radius_pos_and_mem_singularSet :
    ∃ (f : ℝ⟦X⟧) (_ : HasNonnegCoeffs f) (g : ℂ → ℂ),
      f.radius = ENNReal.ofReal 1 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 2 \ {(1 : ℂ)}, AnalyticAt ℂ g z) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, g x = f.evalAt x) := by
  refine ⟨mk fun _ ↦ (1 : ℝ), hasNonnegCoeffs_mk_iff.mpr fun _ ↦ zero_le_one,
    fun z ↦ (1 - z)⁻¹, ?_, ?_, ?_⟩
  · simpa using radius_mk_pow (1 : ℝ)
  · intro z hz
    exact (analyticAt_const.sub analyticAt_id).inv (sub_ne_zero.mpr (Ne.symm hz.2))
  · intro x hx
    dsimp only
    rw [evalAt_def, ← (by push_cast; rfl : (((1 - x)⁻¹ : ℝ) : ℂ) = (1 - (x : ℂ))⁻¹),
      ← (hasSum_geometric_of_lt_one hx.1.le hx.2).tsum_eq]
    congr 1
    exact tsum_congr fun n ↦ by simp

end PowerSeries
