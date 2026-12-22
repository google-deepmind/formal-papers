/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic
public import TauCeti.RingTheory.PowerSeries.Radius
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import TauCeti.RingTheory.PowerSeries.Geometric.Subst
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Rational Power Series, Convergence Radius, and Natural Boundaries

Over a commutative ring `R`, a formal power series `f : R⟦X⟧` is *rational*
(`PowerSeries.IsRational`) if there exist polynomials `p, q : R[X]` with `q ≠ 0` such that
`(q : R⟦X⟧) * f = (p : R⟦X⟧)`. Every rational power series is algebraic over `R[X]`; over an
integral domain `R`, the rational power series are closed under addition, negation, subtraction,
multiplication, scalar multiplication, powers, and inversion of units
(`PowerSeries.IsRational.invOfUnit`, and `PowerSeries.IsRational.inv` over a field `K` when
`constantCoeff f ≠ 0`). Over a field `K`, a power series `f : K⟦X⟧` is rational if and only if
its image in `LaurentSeries K` belongs to the range of the canonical embedding of the rational
function field `RatFunc K` (`PowerSeries.isRational_iff_mem_range_ratFunc`).

For complex formal power series `f : ℂ⟦X⟧`, we study the complex power series sum
`PowerSeries.evalSeries f z = ∑' n, coeff n f * z ^ n`, which agrees with TauCeti's
`PowerSeries.evalAt` and Mathlib's `FormalMultilinearSeries.ofScalarsSum`. A positive real number
`R` is the convergence radius of `f` (`PowerSeries.HasConvergenceRadius f R`) when `f` converges at
every `z` with `‖z‖ < R` and diverges at every `z` with `R < ‖z‖`. We establish the exact
equivalence with TauCeti's `PowerSeries.radius`:
`f.HasConvergenceRadius R ↔ 0 < R ∧ f.radius = ENNReal.ofReal R`.
Inside `Metric.ball 0 R`, `f.evalSeries` is represented by its formal power series and is therefore
analytic (`AnalyticOnNhd ℂ f.evalSeries (Metric.ball 0 R)`) and continuous, and any polynomial
relation `(q : ℂ⟦X⟧) * f = (p : ℂ⟦X⟧)` evaluates to `q.eval z * f.evalSeries z = p.eval z`.

A point `z₀ : ℂ` admits an *analytic continuation* of `f` across `Metric.ball 0 R`
(`PowerSeries.HasAnalyticContinuationAt f R z₀`) if there is an open neighborhood `U` of `z₀` and
an analytic function `g` on `U` agreeing with `f.evalSeries` on `U ∩ Metric.ball 0 R`. The circle
of convergence `{z | ‖z‖ = R}` is a *natural boundary* (`PowerSeries.HasNaturalBoundary f`) when
`f` has finite positive convergence radius `R` and admits no analytic continuation at any point of
modulus `R`. Every rational complex power series has analytic continuation at every point where its
denominator does not vanish; because a nonzero complex polynomial has only finitely many roots
while the circle `{z : ℂ | ‖z‖ = R}` (`0 < R`) is infinite, no rational complex power series has a
natural boundary.

As concrete positive and negative witnesses:
* The geometric series `PowerSeries.geomSeries := (1 - X : ℂ⟦X⟧)⁻¹` is rational, has convergence
  radius `1`, admits analytic continuation at every `z₀ ≠ 1` (in particular at `Complex.I`), and
  has no natural boundary.
* Mahler's lacunary series `PowerSeries.mahlerSeries := ∑ k, X ^ (2 ^ k)` has convergence radius
  `1`, satisfies the functional equation `f(z) = z + f(z ^ 2)` on the open unit disc, blows up
  radially at every dyadic root of unity `ζ` (`ζ ^ (2 ^ m) = 1`), and since dyadic roots of unity
  are dense on the unit circle (`PowerSeries.exists_dyadic_root_norm_sub_lt`), `mahlerSeries` has
  the unit circle as a natural boundary (`PowerSeries.hasNaturalBoundary_mahlerSeries`) and is
  therefore irrational (`PowerSeries.not_isRational_mahlerSeries`).

## Main declarations

* `PowerSeries.IsRational`, `PowerSeries.isRational_def`: rationality of formal power series.
* `PowerSeries.isRational_zero`, `PowerSeries.isRational_one`, `PowerSeries.isRational_C`,
  `PowerSeries.isRational_X`, `PowerSeries.isRational_polynomial`, `PowerSeries.IsRational.add`,
  `PowerSeries.IsRational.neg`, `PowerSeries.IsRational.sub`, `PowerSeries.IsRational.mul`,
  `PowerSeries.IsRational.smul`, `PowerSeries.IsRational.pow`, `PowerSeries.IsRational.invOfUnit`,
  `PowerSeries.IsRational.inv`, `PowerSeries.IsRational.map_of_injective`,
  `PowerSeries.IsRational.map`, `PowerSeries.isRational_mk_pow`,
  `PowerSeries.isRational_inv_one_sub_C_mul_X`: closure API for rational power series.
* `PowerSeries.IsRational.isAlgebraic`: every rational power series is algebraic over `R[X]`.
* `PowerSeries.isRational_iff_mem_range_ratFunc`: identification with `RatFunc K` inside
  `LaurentSeries K`.
* `PowerSeries.evalSeries`, `PowerSeries.evalSeries_def`, `PowerSeries.evalSeries_eq_evalAt`,
  `PowerSeries.evalSeries_eq_ofScalarsSum`: complex power series evaluation.
* `PowerSeries.HasConvergenceRadius`, `PowerSeries.hasConvergenceRadius_def`,
  `PowerSeries.hasConvergenceRadius_iff_radius_eq`: exact bridge to `PowerSeries.radius`.
* `PowerSeries.HasConvergenceRadius.analyticOnNhd_ball`,
  `PowerSeries.HasConvergenceRadius.continuousOn_ball`,
  `PowerSeries.HasConvergenceRadius.rescale`,
  `PowerSeries.HasConvergenceRadius.evalSeries_eq_of_poly_mul`: analyticity and algebraic
  evaluation on the disc of convergence.
* `PowerSeries.HasAnalyticContinuationAt`, `PowerSeries.hasAnalyticContinuationAt_def`,
  `PowerSeries.HasNaturalBoundary`, `PowerSeries.hasNaturalBoundary_def`: analytic continuation and
  natural boundaries.
* `PowerSeries.IsRational.hasAnalyticContinuationAt_of_eval_ne_zero`,
  `PowerSeries.IsRational.exists_hasAnalyticContinuationAt`,
  `PowerSeries.IsRational.not_hasNaturalBoundary`: rational series cannot have natural boundaries.
* `PowerSeries.geomSeries`, `PowerSeries.isRational_geomSeries`,
  `PowerSeries.hasConvergenceRadius_geomSeries`, `PowerSeries.hasAnalyticContinuationAt_geomSeries`,
  `PowerSeries.not_hasNaturalBoundary_geomSeries`: negative witness.
* `PowerSeries.mahlerSeries`, `PowerSeries.hasConvergenceRadius_mahlerSeries`,
  `PowerSeries.evalSeries_mahlerSeries`, `PowerSeries.evalSeries_mahlerSeries_eq`,
  `PowerSeries.evalSeries_mahlerSeries_iterate`,
  `PowerSeries.mahlerSeries_unbounded_near_dyadic_root`,
  `PowerSeries.mahlerSeries_unbounded_of_dyadic_root`, `PowerSeries.exists_dyadic_root_norm_sub_lt`,
  `PowerSeries.hasNaturalBoundary_mahlerSeries`, `PowerSeries.not_isRational_mahlerSeries`:
  positive witness (Mahler's lacunary series).
-/

public section

namespace PowerSeries

open scoped ENNReal NNReal Polynomial Topology

/-! ### Rational formal power series -/

section IsRationalCommRing

variable {R : Type*} [CommRing R]

/-- A formal power series `f : R⟦X⟧` is *rational* if there exist polynomials `p, q : R[X]` with
`q ≠ 0` such that `(q : R⟦X⟧) * f = (p : R⟦X⟧)`. -/
def IsRational (f : R⟦X⟧) : Prop :=
  ∃ (p q : R[X]), q ≠ 0 ∧ (q : R⟦X⟧) * f = (p : R⟦X⟧)

/-- Definitional unfolding of `PowerSeries.IsRational`. -/
theorem isRational_def {f : R⟦X⟧} :
    f.IsRational ↔ ∃ (p q : R[X]), q ≠ 0 ∧ (q : R⟦X⟧) * f = (p : R⟦X⟧) :=
  Iff.rfl

/-- Every polynomial, viewed as a formal power series over a nontrivial commutative ring, is
rational. -/
theorem isRational_polynomial [Nontrivial R] (p : R[X]) : (p : R⟦X⟧).IsRational :=
  ⟨p, 1, one_ne_zero, by simp⟩

/-- The zero power series is rational over any nontrivial commutative ring. -/
@[simp]
theorem isRational_zero [Nontrivial R] : (0 : R⟦X⟧).IsRational := by
  simpa using isRational_polynomial (0 : R[X])

/-- The unit power series `1` is rational over any nontrivial commutative ring. -/
@[simp]
theorem isRational_one [Nontrivial R] : (1 : R⟦X⟧).IsRational := by
  simpa using isRational_polynomial (1 : R[X])

/-- Every constant power series `C r` is rational over any nontrivial commutative ring. -/
@[simp]
theorem isRational_C [Nontrivial R] (r : R) : (C r : R⟦X⟧).IsRational := by
  simpa using isRational_polynomial (Polynomial.C r)

/-- The indeterminate `X` is rational over any nontrivial commutative ring. -/
@[simp]
theorem isRational_X [Nontrivial R] : (X : R⟦X⟧).IsRational := by
  simpa using isRational_polynomial (Polynomial.X : R[X])

/-- Negation preserves rationality of formal power series. -/
theorem IsRational.neg {f : R⟦X⟧} (hf : f.IsRational) : (-f).IsRational := by
  obtain ⟨p, q, hq, hmul⟩ := hf
  refine ⟨-p, q, hq, ?_⟩
  rw [mul_neg, hmul, Polynomial.coe_neg]

/-- Scalar multiplication by `r : R` preserves rationality of formal power series. -/
theorem IsRational.smul {f : R⟦X⟧} (hf : f.IsRational) (r : R) : (r • f).IsRational := by
  obtain ⟨p, q, hq, hmul⟩ := hf
  refine ⟨r • p, q, hq, ?_⟩
  rw [mul_smul_comm, hmul]
  ext n
  simp

/-- Every rational formal power series is algebraic over the polynomial ring `R[X]`. -/
theorem IsRational.isAlgebraic {f : R⟦X⟧} (hf : f.IsRational) : IsAlgebraic R[X] f := by
  obtain ⟨p, q, hq, hmul⟩ := hf
  refine ⟨Polynomial.C q * Polynomial.X - Polynomial.C p, ?_, ?_⟩
  · intro hzero
    have h1 := congrArg (fun P : (R[X])[X] ↦ P.coeff 1) hzero
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
      one_ne_zero, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at h1
    exact hq h1
  · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    change (q : R⟦X⟧) * f - (p : R⟦X⟧) = 0
    exact sub_eq_zero.mpr hmul

/-- An injective ring homomorphism `ι : R →+* S` preserves rationality of formal power series. -/
theorem IsRational.map_of_injective {S : Type*} [CommRing S] {ι : R →+* S}
    (hι : Function.Injective ι) {f : R⟦X⟧} (hf : f.IsRational) : (f.map ι).IsRational := by
  obtain ⟨p, q, hq, hmul⟩ := hf
  refine ⟨p.map ι, q.map ι, ?_, ?_⟩
  · intro hzero
    exact hq (Polynomial.map_injective ι hι (by rw [hzero, Polynomial.map_zero]))
  · have h := congrArg (PowerSeries.map ι) hmul
    rw [map_mul] at h
    simpa [Polynomial.coe_mapRingHom] using h

/-- Over any nontrivial commutative ring `R`, the geometric power series `∑ cⁿ Xⁿ` is rational,
witnessed by `(1 - c X) * (∑ cⁿ Xⁿ) = 1`. -/
theorem isRational_mk_pow [Nontrivial R] (c : R) : (mk fun n ↦ c ^ n).IsRational := by
  refine ⟨1, 1 - Polynomial.C c * Polynomial.X, ?_, ?_⟩
  · intro hzero
    have h0 := congrArg (fun p : R[X] ↦ p.coeff 0) hzero
    simp at h0
  · rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, mul_comm]
    simpa using TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one c

end IsRationalCommRing

section IsRationalDomain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The sum of two rational power series over an integral domain is rational. -/
theorem IsRational.add {f g : R⟦X⟧} (hf : f.IsRational) (hg : g.IsRational) :
    (f + g).IsRational := by
  obtain ⟨p₁, q₁, hq₁, hm₁⟩ := hf
  obtain ⟨p₂, q₂, hq₂, hm₂⟩ := hg
  refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
  push_cast
  calc
    (q₁ : R⟦X⟧) * (q₂ : R⟦X⟧) * (f + g)
      = (q₂ : R⟦X⟧) * ((q₁ : R⟦X⟧) * f) + (q₁ : R⟦X⟧) * ((q₂ : R⟦X⟧) * g) := by ring
    _ = (q₂ : R⟦X⟧) * (p₁ : R⟦X⟧) + (q₁ : R⟦X⟧) * (p₂ : R⟦X⟧) := by rw [hm₁, hm₂]
    _ = (p₁ : R⟦X⟧) * (q₂ : R⟦X⟧) + (p₂ : R⟦X⟧) * (q₁ : R⟦X⟧) := by ring

/-- The difference of two rational power series over an integral domain is rational. -/
theorem IsRational.sub {f g : R⟦X⟧} (hf : f.IsRational) (hg : g.IsRational) :
    (f - g).IsRational := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- The product of two rational power series over an integral domain is rational. -/
theorem IsRational.mul {f g : R⟦X⟧} (hf : f.IsRational) (hg : g.IsRational) :
    (f * g).IsRational := by
  obtain ⟨p₁, q₁, hq₁, hm₁⟩ := hf
  obtain ⟨p₂, q₂, hq₂, hm₂⟩ := hg
  refine ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
  push_cast
  calc
    (q₁ : R⟦X⟧) * (q₂ : R⟦X⟧) * (f * g)
      = ((q₁ : R⟦X⟧) * f) * ((q₂ : R⟦X⟧) * g) := by ring
    _ = (p₁ : R⟦X⟧) * (p₂ : R⟦X⟧) := by rw [hm₁, hm₂]

/-- Natural-number powers of a rational power series over an integral domain are rational. -/
theorem IsRational.pow {f : R⟦X⟧} (hf : f.IsRational) (n : ℕ) : (f ^ n).IsRational := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact ih.mul hf

/-- Over an integral domain `R`, if `f` is rational with unit constant term `u : Rˣ`, then its
formal inverse `PowerSeries.invOfUnit f u` is rational. -/
theorem IsRational.invOfUnit {f : R⟦X⟧} (hf : f.IsRational) (u : Rˣ)
    (hu : constantCoeff f = u) : (PowerSeries.invOfUnit f u).IsRational := by
  obtain ⟨p, q, hq, hmul⟩ := hf
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hu
    exact u.ne_zero hu.symm
  have hp : p ≠ 0 := by
    intro hp0
    rw [hp0, Polynomial.coe_zero] at hmul
    rcases mul_eq_zero.mp hmul with hq0 | hf0
    · exact hq (Polynomial.coe_injective R (by simpa using hq0 : (q : R⟦X⟧) = ((0 : R[X]) : R⟦X⟧)))
    · exact hf_ne hf0
  refine ⟨q, p, hp, ?_⟩
  calc
    (p : R⟦X⟧) * PowerSeries.invOfUnit f u
      = ((q : R⟦X⟧) * f) * PowerSeries.invOfUnit f u := by rw [hmul]
    _ = (q : R⟦X⟧) * (f * PowerSeries.invOfUnit f u) := mul_assoc _ _ _
    _ = (q : R⟦X⟧) := by rw [PowerSeries.mul_invOfUnit f u hu, mul_one]

end IsRationalDomain

section IsRationalField

open scoped LaurentSeries RatFunc

variable {K : Type*} [Field K]

/-- Over a field `K`, if `f` is rational and has nonzero constant coefficient, then `f⁻¹` is
rational. -/
theorem IsRational.inv {f : K⟦X⟧} (hf : f.IsRational) (h0 : constantCoeff f ≠ 0) :
    f⁻¹.IsRational := by
  have hu : constantCoeff f = Units.mk0 (constantCoeff f) h0 := rfl
  simpa [PowerSeries.invOfUnit_eq' f _ hu] using hf.invOfUnit (Units.mk0 (constantCoeff f) h0) hu

/-- Any ring homomorphism `ι : K →+* L` from a field into a nontrivial commutative ring preserves
rationality of formal power series. -/
theorem IsRational.map {L : Type*} [CommRing L] [Nontrivial L] (ι : K →+* L)
    {f : K⟦X⟧} (hf : f.IsRational) : (f.map ι).IsRational :=
  hf.map_of_injective ι.injective

/-- Over a field `K`, the formal geometric inverse `(1 - C c * X)⁻¹` is rational. -/
theorem isRational_inv_one_sub_C_mul_X (c : K) :
    ((1 - C c * X : K⟦X⟧)⁻¹).IsRational := by
  have h1 : (1 - C c * X : K⟦X⟧).IsRational :=
    isRational_one.sub ((isRational_C c).mul isRational_X)
  have h0 : constantCoeff (1 - C c * X : K⟦X⟧) ≠ 0 := by simp
  exact h1.inv h0

/-- A formal power series `f : K⟦X⟧` over a field `K` is rational if and only if its image in the
field of formal Laurent series `LaurentSeries K` lies in the range of the canonical embedding
`RatFunc K →+* LaurentSeries K`. -/
theorem isRational_iff_mem_range_ratFunc {f : K⟦X⟧} :
    f.IsRational ↔
      (f : LaurentSeries K) ∈ Set.range (fun r : RatFunc K ↦ (r : LaurentSeries K)) := by
  constructor
  · rintro ⟨p, q, hq, hmul⟩
    refine ⟨algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q, ?_⟩
    change algebraMap (RatFunc K) (LaurentSeries K)
      (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) = (f : LaurentSeries K)
    rw [RatFunc.algebraMap_apply_div]
    have hq_ne : algebraMap K[X] (LaurentSeries K) q ≠ 0 := by
      intro h0
      exact hq ((FaithfulSMul.algebraMap_injective K[X] (LaurentSeries K)) (by simpa using h0))
    have hmul' : algebraMap K[X] (LaurentSeries K) q * (f : LaurentSeries K) =
        algebraMap K[X] (LaurentSeries K) p := by
      have h := congrArg (fun s : K⟦X⟧ ↦ (s : LaurentSeries K)) hmul
      rw [PowerSeries.coe_mul] at h
      simpa [RatFunc.coe_coe, IsScalarTower.algebraMap_apply K[X] (RatFunc K) (LaurentSeries K)]
        using h
    exact (div_eq_iff hq_ne).mpr (by rw [mul_comm]; exact hmul'.symm)
  · rintro ⟨r, hr⟩
    refine ⟨r.num, r.denom, RatFunc.denom_ne_zero r, ?_⟩
    have hdiv : r = algebraMap K[X] (RatFunc K) r.num / algebraMap K[X] (RatFunc K) r.denom :=
      (RatFunc.num_div_denom r).symm
    have hr' : algebraMap (RatFunc K) (LaurentSeries K)
        (algebraMap K[X] (RatFunc K) r.num / algebraMap K[X] (RatFunc K) r.denom) =
        (f : LaurentSeries K) := by
      have h1 : algebraMap K[X] (RatFunc K) r.num / algebraMap K[X] (RatFunc K) r.denom = r :=
        hdiv.symm
      rw [h1]
      exact hr
    rw [RatFunc.algebraMap_apply_div] at hr'
    have hq_ne : algebraMap K[X] (LaurentSeries K) r.denom ≠ 0 := by
      intro h0
      exact RatFunc.denom_ne_zero r
        ((FaithfulSMul.algebraMap_injective K[X] (LaurentSeries K)) (by simpa using h0))
    have hmul' : algebraMap K[X] (LaurentSeries K) r.denom * (f : LaurentSeries K) =
        algebraMap K[X] (LaurentSeries K) r.num := by
      rw [← hr', mul_div_cancel₀ _ hq_ne]
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    have hcoe (s : K[X]) :
        HahnSeries.ofPowerSeries ℤ K (s : K⟦X⟧) = algebraMap K[X] (LaurentSeries K) s := by
      rw [show HahnSeries.ofPowerSeries ℤ K (s : K⟦X⟧) = ((s : K⟦X⟧) : LaurentSeries K) from rfl,
        RatFunc.coe_coe]
      exact (IsScalarTower.algebraMap_apply K[X] (RatFunc K) (LaurentSeries K) s).symm
    change HahnSeries.ofPowerSeries ℤ K ((r.denom : K⟦X⟧) * f) =
      HahnSeries.ofPowerSeries ℤ K (r.num : K⟦X⟧)
    rw [map_mul, hcoe, hcoe, hmul']

end IsRationalField

/-! ### Complex power series evaluation and convergence radius -/

section ComplexRadius

/-- Evaluation of a complex formal power series `f = ∑ aₙ Xⁿ` at `z : ℂ` as the infinite sum
`∑' n, coeff n f * z ^ n` (taking the default value `0` when the series does not converge). -/
noncomputable def evalSeries (f : ℂ⟦X⟧) (z : ℂ) : ℂ :=
  ∑' n : ℕ, coeff n f * z ^ n

/-- Definitional unfolding of `PowerSeries.evalSeries`. -/
theorem evalSeries_def (f : ℂ⟦X⟧) (z : ℂ) :
    f.evalSeries z = ∑' n : ℕ, coeff n f * z ^ n := by
  rfl

/-- `PowerSeries.evalSeries` agrees with TauCeti's `PowerSeries.evalAt` over `ℂ`. -/
theorem evalSeries_eq_evalAt (f : ℂ⟦X⟧) (z : ℂ) : f.evalSeries z = f.evalAt z := by
  rw [evalSeries_def, evalAt_def]
  simp

/-- `PowerSeries.evalSeries` agrees with Mathlib's `FormalMultilinearSeries.ofScalarsSum`. -/
theorem evalSeries_eq_ofScalarsSum (f : ℂ⟦X⟧) (z : ℂ) :
    f.evalSeries z = FormalMultilinearSeries.ofScalarsSum (E := ℂ) (fun n ↦ coeff n f) z := by
  rw [evalSeries_eq_evalAt]
  exact evalAt_eq_ofScalarsSum f z

/-- Evaluation of the zero series vanishes everywhere. -/
@[simp]
theorem evalSeries_zero (z : ℂ) : (0 : ℂ⟦X⟧).evalSeries z = 0 := by
  simp [evalSeries_def]

/-- Evaluation of any complex power series at `0` recovers its constant coefficient. -/
@[simp]
theorem evalSeries_at_zero (f : ℂ⟦X⟧) : f.evalSeries 0 = constantCoeff f := by
  rw [evalSeries_def, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-- On a polynomial `p : ℂ[X]`, `evalSeries` agrees with `Polynomial.eval`. -/
@[simp]
theorem evalSeries_coe (p : ℂ[X]) (z : ℂ) : (p : ℂ⟦X⟧).evalSeries z = p.eval z := by
  rw [evalSeries_eq_evalAt, evalAt_coe, Polynomial.aeval_def]
  rfl

/-- Rescaling the indeterminate multiplies the evaluation point by the same scalar. -/
theorem evalSeries_rescale (f : ℂ⟦X⟧) (a z : ℂ) :
    (rescale a f).evalSeries z = f.evalSeries (a * z) := by
  simp [evalSeries_eq_evalAt, evalAt_rescale]

/-- A complex power series `f : ℂ⟦X⟧` has *finite positive convergence radius* `R : ℝ` if `0 < R`,
the series `∑ aₙ zⁿ` is summable for all `z : ℂ` with `‖z‖ < R`, and not summable for all `z : ℂ`
with `R < ‖z‖`. -/
def HasConvergenceRadius (f : ℂ⟦X⟧) (R : ℝ) : Prop :=
  0 < R ∧
    (∀ z : ℂ, ‖z‖ < R → Summable fun n ↦ coeff n f * z ^ n) ∧
    (∀ z : ℂ, R < ‖z‖ → ¬ Summable fun n ↦ coeff n f * z ^ n)

/-- Definitional unfolding of `PowerSeries.HasConvergenceRadius`. -/
theorem hasConvergenceRadius_def {f : ℂ⟦X⟧} {R : ℝ} :
    f.HasConvergenceRadius R ↔
      0 < R ∧
        (∀ z : ℂ, ‖z‖ < R → Summable fun n ↦ coeff n f * z ^ n) ∧
        (∀ z : ℂ, R < ‖z‖ → ¬ Summable fun n ↦ coeff n f * z ^ n) :=
  Iff.rfl

private theorem isRestricted_of_summable_coeff_mul_pow {f : ℂ⟦X⟧} {z : ℂ}
    (h : Summable fun n ↦ coeff n f * z ^ n) : f.IsRestricted ‖z‖ := by
  rw [PowerSeries.isRestricted_iff']
  have ht : Filter.Tendsto (fun n ↦ ‖coeff n f * z ^ n‖) Filter.atTop (𝓝 0) :=
    h.tendsto_atTop_zero.norm.trans (by simp)
  exact ht.congr fun n ↦ by rw [norm_mul, norm_pow]

/-- **Canonical bridge to `TauCeti.RingTheory.PowerSeries.Radius`**: a complex power series `f` has
finite positive convergence radius `R` if and only if `0 < R` and `f.radius = ENNReal.ofReal R`. -/
theorem hasConvergenceRadius_iff_radius_eq {f : ℂ⟦X⟧} {R : ℝ} :
    f.HasConvergenceRadius R ↔ 0 < R ∧ f.radius = ENNReal.ofReal R := by
  constructor
  · rintro ⟨hR, h_in, h_out⟩
    refine ⟨hR, le_antisymm ?_ ?_⟩
    · refine le_of_not_gt fun hlt ↦ ?_
      obtain ⟨r, hRr, hrf⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
      have hr_pos : 0 < (r : ℝ) := by
        have hpos : (0 : ℝ≥0∞) < r := (ENNReal.ofReal_pos.mpr hR).trans hRr
        simpa using hpos
      have hRr' : R < (r : ℝ) := by
        rw [← ENNReal.ofReal_coe_nnreal] at hRr
        exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hRr
      have hrestr : f.IsRestricted (r : ℝ) := isRestricted_of_lt_radius (by simpa using hrf)
      obtain ⟨s, hRs, hsr⟩ := exists_between hRr'
      have hs_pos : 0 < s := hR.trans hRs
      have habs : |s| < |(r : ℝ)| := by
        rw [abs_of_pos hs_pos, abs_of_pos (hs_pos.trans hsr)]
        exact hsr
      have hsum_norm : Summable fun n ↦ ‖coeff n f‖ * s ^ n :=
        hrestr.summable_norm_coeff_mul_pow habs
      have hsum : Summable fun n ↦ coeff n f * (s : ℂ) ^ n := by
        refine Summable.of_norm ?_
        refine hsum_norm.congr fun n ↦ ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      exact h_out (s : ℂ) (by simpa [Real.norm_of_nonneg hs_pos.le] using hRs) hsum
    · refine le_of_not_gt fun hlt ↦ ?_
      obtain ⟨r, hfr, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
      have hrR' : (r : ℝ) < R := by
        rw [← ENNReal.ofReal_coe_nnreal] at hrR
        exact (ENNReal.ofReal_lt_ofReal_iff hR).mp hrR
      have hsum : Summable fun n ↦ coeff n f * (r : ℂ) ^ n :=
        h_in (r : ℂ) (by simpa [Real.norm_of_nonneg (NNReal.coe_nonneg r)] using hrR')
      have hrestr : f.IsRestricted (r : ℝ) := by
        simpa [Real.norm_of_nonneg (NNReal.coe_nonneg r)] using
          isRestricted_of_summable_coeff_mul_pow hsum
      have hle : (r : ℝ≥0∞) ≤ f.radius := by simpa using le_radius_of_isRestricted hrestr
      exact hfr.not_ge hle
  · rintro ⟨hR, hrad⟩
    refine ⟨hR, ?_, ?_⟩
    · intro z hz
      have hon : f.OnOpenDisc R := by
        rw [onOpenDisc_iff]
        intro r hr hrR
        apply isRestricted_of_lt_radius
        rw [hrad, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
          Real.norm_of_nonneg hr.le]
        exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr hrR
      exact hon.summable_coeff_mul_pow hz
    · intro z hz hsum
      have hrestr : f.IsRestricted ‖z‖ := isRestricted_of_summable_coeff_mul_pow hsum
      have hle : ‖‖z‖‖ₑ ≤ f.radius := le_radius_of_isRestricted hrestr
      rw [hrad, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
        Real.norm_of_nonneg (norm_nonneg z)] at hle
      have hle' : ‖z‖ ≤ R := (ENNReal.ofReal_le_ofReal_iff hR.le).mp hle
      exact hz.not_ge hle'

/-- A convergence radius is strictly positive. -/
theorem HasConvergenceRadius.pos {f : ℂ⟦X⟧} {R : ℝ} (hf : f.HasConvergenceRadius R) : 0 < R :=
  hf.1

/-- If `f` has convergence radius `R`, then `f.radius = ENNReal.ofReal R`. -/
theorem HasConvergenceRadius.radius_eq {f : ℂ⟦X⟧} {R : ℝ} (hf : f.HasConvergenceRadius R) :
    f.radius = ENNReal.ofReal R :=
  (hasConvergenceRadius_iff_radius_eq.mp hf).2

/-- The convergence radius of a complex power series is unique. -/
theorem HasConvergenceRadius.unique {f : ℂ⟦X⟧} {R₁ R₂ : ℝ}
    (h₁ : f.HasConvergenceRadius R₁) (h₂ : f.HasConvergenceRadius R₂) : R₁ = R₂ := by
  have heq : ENNReal.ofReal R₁ = ENNReal.ofReal R₂ := h₁.radius_eq.symm.trans h₂.radius_eq
  exact (ENNReal.ofReal_eq_ofReal_iff h₁.pos.le h₂.pos.le).mp heq

/-- A series with convergence radius `R` is summable inside the open disc `‖z‖ < R`. -/
theorem HasConvergenceRadius.summable_of_norm_lt {f : ℂ⟦X⟧} {R : ℝ}
    (hf : f.HasConvergenceRadius R) {z : ℂ} (hz : ‖z‖ < R) :
    Summable fun n ↦ coeff n f * z ^ n :=
  hf.2.1 z hz

/-- A series with convergence radius `R` diverges outside the closed disc `‖z‖ ≤ R`. -/
theorem HasConvergenceRadius.not_summable_of_lt_norm {f : ℂ⟦X⟧} {R : ℝ}
    (hf : f.HasConvergenceRadius R) {z : ℂ} (hz : R < ‖z‖) :
    ¬ Summable fun n ↦ coeff n f * z ^ n :=
  hf.2.2 z hz

/-- A series with convergence radius `R` lies on the open disc of radius `R`. -/
theorem HasConvergenceRadius.onOpenDisc {f : ℂ⟦X⟧} {R : ℝ} (hf : f.HasConvergenceRadius R) :
    f.OnOpenDisc R := by
  rw [onOpenDisc_iff]
  intro r hr hrR
  apply isRestricted_of_lt_radius
  rw [hf.radius_eq, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
    Real.norm_of_nonneg hr.le]
  exact (ENNReal.ofReal_lt_ofReal_iff hf.pos).mpr hrR

/-- A series with convergence radius `R` has `FormalMultilinearSeries.ofScalars ℂ (coeff · f)` as
its power series expansion on the open ball of radius `ENNReal.ofReal R` around `0`. -/
theorem HasConvergenceRadius.hasFPowerSeriesOnBall {f : ℂ⟦X⟧} {R : ℝ}
    (hf : f.HasConvergenceRadius R) :
    HasFPowerSeriesOnBall f.evalSeries
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f) 0 (ENNReal.ofReal R) := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f
  have hp_rad : p.radius = ENNReal.ofReal R := by
    rw [← radius_eq_radius_ofScalars ℂ f, hf.radius_eq]
  have hp_pos : 0 < p.radius := by
    rw [hp_rad]
    exact ENNReal.ofReal_pos.mpr hf.pos
  have hball : HasFPowerSeriesOnBall p.sum p 0 (ENNReal.ofReal R) := by
    simpa [hp_rad] using p.hasFPowerSeriesOnBall hp_pos
  have hfun : p.sum = f.evalSeries := by
    ext z
    exact (evalSeries_eq_ofScalarsSum f z).symm
  rwa [hfun] at hball

/-- A complex power series with convergence radius `R` defines an analytic function on the open
disc `Metric.ball 0 R`. -/
theorem HasConvergenceRadius.analyticOnNhd_ball {f : ℂ⟦X⟧} {R : ℝ}
    (hf : f.HasConvergenceRadius R) : AnalyticOnNhd ℂ f.evalSeries (Metric.ball 0 R) := by
  have hset : Metric.ball (0 : ℂ) R = Metric.eball (0 : ℂ) (ENNReal.ofReal R) := by
    ext z
    simp [Metric.mem_ball]
  rw [hset]
  exact hf.hasFPowerSeriesOnBall.analyticOnNhd

/-- A complex power series with convergence radius `R` defines a continuous function on the open
disc `Metric.ball 0 R`. -/
theorem HasConvergenceRadius.continuousOn_ball {f : ℂ⟦X⟧} {R : ℝ}
    (hf : f.HasConvergenceRadius R) : ContinuousOn f.evalSeries (Metric.ball 0 R) :=
  hf.analyticOnNhd_ball.continuousOn

/-- Rescaling the variable by a nonzero complex number `a` divides the convergence radius by
`‖a‖`. -/
theorem HasConvergenceRadius.rescale {f : ℂ⟦X⟧} {R : ℝ} (hf : f.HasConvergenceRadius R)
    {a : ℂ} (ha : a ≠ 0) : (PowerSeries.rescale a f).HasConvergenceRadius (R / ‖a‖) := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  refine ⟨div_pos hf.pos ha_pos, ?_, ?_⟩
  · intro z hz
    have hlt : ‖a * z‖ < R := by
      rw [norm_mul, mul_comm ‖a‖ ‖z‖]
      exact (lt_div_iff₀ ha_pos).mp hz
    have hsum := hf.summable_of_norm_lt hlt
    refine hsum.congr fun n ↦ ?_
    rw [coeff_rescale, mul_pow]
    ring
  · intro z hz hsum
    have hgt : R < ‖a * z‖ := by
      rw [norm_mul, mul_comm ‖a‖ ‖z‖]
      exact (div_lt_iff₀ ha_pos).mp hz
    apply hf.not_summable_of_lt_norm hgt
    refine hsum.congr fun n ↦ ?_
    rw [coeff_rescale, mul_pow]
    ring

/-- If `(q : ℂ⟦X⟧) * f = (p : ℂ⟦X⟧)` for polynomials `p, q : ℂ[X]` and `f` has convergence radius
`R`, then `q.eval z * f.evalSeries z = p.eval z` for every `z : ℂ` with `‖z‖ < R`. -/
theorem HasConvergenceRadius.evalSeries_eq_of_poly_mul {f : ℂ⟦X⟧} {R : ℝ} {p q : ℂ[X]}
    (hf : f.HasConvergenceRadius R) (hmul : (q : ℂ⟦X⟧) * f = (p : ℂ⟦X⟧))
    {z : ℂ} (hz : ‖z‖ < R) : q.eval z * f.evalSeries z = p.eval z := by
  have hq_disc : (q : ℂ⟦X⟧).OnOpenDisc R :=
    (TauCeti.PowerSeries.isRestricted_polynomial q (c := R)).onOpenDisc
  have heval := hq_disc.evalAt_mul hf.onOpenDisc hz
  rw [hmul] at heval
  simpa [evalSeries_eq_evalAt, evalAt_coe] using heval.symm

end ComplexRadius

/-! ### Analytic continuation and natural boundaries -/

section NaturalBoundary

/-- A complex power series `f` admits an *analytic continuation* at `z₀ : ℂ` from the disc of
radius `R` if there exist an open set `U` containing `z₀` and an analytic function `g` on `U`
agreeing with `f.evalSeries` on `U ∩ Metric.ball 0 R`. -/
def HasAnalyticContinuationAt (f : ℂ⟦X⟧) (R : ℝ) (z₀ : ℂ) : Prop :=
  ∃ (U : Set ℂ) (g : ℂ → ℂ),
    IsOpen U ∧ z₀ ∈ U ∧ AnalyticOnNhd ℂ g U ∧
      ∀ z ∈ U ∩ Metric.ball 0 R, g z = f.evalSeries z

/-- Definitional unfolding of `PowerSeries.HasAnalyticContinuationAt`. -/
theorem hasAnalyticContinuationAt_def {f : ℂ⟦X⟧} {R : ℝ} {z₀ : ℂ} :
    f.HasAnalyticContinuationAt R z₀ ↔
      ∃ (U : Set ℂ) (g : ℂ → ℂ),
        IsOpen U ∧ z₀ ∈ U ∧ AnalyticOnNhd ℂ g U ∧
          ∀ z ∈ U ∩ Metric.ball 0 R, g z = f.evalSeries z :=
  Iff.rfl

/-- A complex power series `f` has its circle of convergence as a *natural boundary* if `f` has a
finite positive convergence radius `R` and admits no analytic continuation at any point `z₀` of
modulus `R`. -/
def HasNaturalBoundary (f : ℂ⟦X⟧) : Prop :=
  ∃ R : ℝ, f.HasConvergenceRadius R ∧ ∀ z₀ : ℂ, ‖z₀‖ = R → ¬ f.HasAnalyticContinuationAt R z₀

/-- Definitional unfolding of `PowerSeries.HasNaturalBoundary`. -/
theorem hasNaturalBoundary_def {f : ℂ⟦X⟧} :
    f.HasNaturalBoundary ↔
      ∃ R : ℝ, f.HasConvergenceRadius R ∧ ∀ z₀ : ℂ, ‖z₀‖ = R → ¬ f.HasAnalyticContinuationAt R z₀ :=
  Iff.rfl

/-- If `(q : ℂ⟦X⟧) * f = (p : ℂ⟦X⟧)` and `f` has convergence radius `R`, then `f` admits an
analytic continuation at every point `z₀` where `q.eval z₀ ≠ 0`, given explicitly by
`z ↦ p.eval z / q.eval z` on the open set `{z | q.eval z ≠ 0}`. -/
theorem IsRational.hasAnalyticContinuationAt_of_eval_ne_zero {f : ℂ⟦X⟧} {R : ℝ}
    {p q : ℂ[X]} {z₀ : ℂ} (hf : f.HasConvergenceRadius R)
    (hmul : (q : ℂ⟦X⟧) * f = (p : ℂ⟦X⟧)) (hz₀ : q.eval z₀ ≠ 0) :
    f.HasAnalyticContinuationAt R z₀ := by
  refine ⟨{z : ℂ | q.eval z ≠ 0}, fun z ↦ p.eval z / q.eval z, ?_, hz₀, ?_, ?_⟩
  · exact isOpen_ne.preimage (Polynomial.continuous q)
  · have hp : AnalyticOnNhd ℂ (fun x ↦ p.eval x) {z : ℂ | q.eval z ≠ 0} :=
      (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) p).mono (Set.subset_univ _)
    have hq : AnalyticOnNhd ℂ (fun x ↦ q.eval x) {z : ℂ | q.eval z ≠ 0} :=
      (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) q).mono (Set.subset_univ _)
    exact hp.div hq fun z hz ↦ hz
  · intro z ⟨hzU, hzB⟩
    have hz_lt : ‖z‖ < R := by simpa [Metric.mem_ball] using hzB
    have heq := hf.evalSeries_eq_of_poly_mul hmul hz_lt
    exact (div_eq_iff hzU).mpr (by rw [mul_comm]; exact heq.symm)

private theorem infinite_circle_of_pos {R : ℝ} (hR : 0 < R) : {z : ℂ | ‖z‖ = R}.Infinite := by
  let γ : ℝ → ℂ := fun t ↦ (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  have hsub : γ '' Set.Icc 0 1 ⊆ {z : ℂ | ‖z‖ = R} := by
    rintro _ ⟨t, -, rfl⟩
    simp only [Set.mem_ofPred_eq, γ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hinj : Set.InjOn γ (Set.Icc 0 1) := by
    intro s hs t ht hst
    have him := congrArg Complex.im hst
    simp only [γ, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im] at him
    have hsin : Real.sin s = Real.sin t := mul_left_cancel₀ hR.ne' him
    have hmono : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      intro x hx
      refine ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_gt_three]⟩
    exact Real.strictMonoOn_sin.injOn (hmono hs) (hmono ht) hsin
  exact ((Set.Icc_infinite (zero_lt_one' ℝ)).image hinj).mono hsub

/-- Every rational complex power series with finite positive convergence radius `R` admits an
analytic continuation across at least one point (in fact all but finitely many points) of the circle
`‖z₀‖ = R`. -/
theorem IsRational.exists_hasAnalyticContinuationAt {f : ℂ⟦X⟧} {R : ℝ}
    (hrat : f.IsRational) (hf : f.HasConvergenceRadius R) :
    ∃ z₀ : ℂ, ‖z₀‖ = R ∧ f.HasAnalyticContinuationAt R z₀ := by
  obtain ⟨p, q, hq, hmul⟩ := hrat
  have hinf : {z : ℂ | ‖z‖ = R}.Infinite := infinite_circle_of_pos hf.pos
  obtain ⟨z₀, hz₀_norm, hz₀_not_root⟩ := hinf.exists_notMem_finset q.roots.toFinset
  have hne : q.eval z₀ ≠ 0 := by
    intro hzero
    apply hz₀_not_root
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq]
    exact hzero
  exact ⟨z₀, hz₀_norm, IsRational.hasAnalyticContinuationAt_of_eval_ne_zero hf hmul hne⟩

/-- No rational complex power series has a natural boundary. -/
theorem IsRational.not_hasNaturalBoundary {f : ℂ⟦X⟧} (hrat : f.IsRational) :
    ¬ f.HasNaturalBoundary := by
  rintro ⟨R, hR, hnb⟩
  obtain ⟨z₀, hz₀, hcont⟩ := hrat.exists_hasAnalyticContinuationAt hR
  exact hnb z₀ hz₀ hcont

end NaturalBoundary

/-! ### Negative witness: the geometric series -/

section GeomSeries

/-- The complex geometric series `(1 - X)⁻¹ = ∑ Xⁿ`, a rational power series with convergence
radius `1` and no natural boundary. -/
noncomputable def geomSeries : ℂ⟦X⟧ :=
  (1 - X : ℂ⟦X⟧)⁻¹

/-- Definitional unfolding of `PowerSeries.geomSeries`. -/
theorem geomSeries_def : geomSeries = (1 - X : ℂ⟦X⟧)⁻¹ := by
  rfl

/-- `geomSeries` has all coefficients equal to `1`. -/
theorem geomSeries_eq_mk_one : geomSeries = mk 1 := by
  rw [geomSeries_def, PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
  have h := TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (1 : ℂ)
  rw [show (fun n : ℕ ↦ (1 : ℂ) ^ n) = (1 : ℕ → ℂ) from by funext n; simp] at h
  simpa using h

/-- The geometric series is rational. -/
theorem isRational_geomSeries : geomSeries.IsRational := by
  simpa [geomSeries_def] using isRational_inv_one_sub_C_mul_X (1 : ℂ)

/-- The geometric series has convergence radius `1`. -/
theorem hasConvergenceRadius_geomSeries : geomSeries.HasConvergenceRadius 1 := by
  rw [hasConvergenceRadius_iff_radius_eq]
  refine ⟨zero_lt_one, ?_⟩
  have hmk : geomSeries = mk fun n ↦ (1 : ℂ) ^ n := by
    rw [geomSeries_eq_mk_one]
    ext n
    simp
  rw [hmk, radius_mk_pow (1 : ℂ)]
  simp

/-- The geometric series admits an analytic continuation at every complex number `z₀ ≠ 1`. -/
theorem hasAnalyticContinuationAt_geomSeries {z₀ : ℂ} (hz₀ : z₀ ≠ 1) :
    geomSeries.HasAnalyticContinuationAt 1 z₀ := by
  have hmul : ((1 - Polynomial.X : ℂ[X]) : ℂ⟦X⟧) * geomSeries = ((1 : ℂ[X]) : ℂ⟦X⟧) := by
    rw [geomSeries_def, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
    exact PowerSeries.mul_inv_cancel (1 - X : ℂ⟦X⟧) (by simp)
  have hne : (1 - Polynomial.X : ℂ[X]).eval z₀ ≠ 0 := by
    simp [sub_ne_zero, hz₀.symm]
  exact IsRational.hasAnalyticContinuationAt_of_eval_ne_zero
    hasConvergenceRadius_geomSeries hmul hne

/-- The geometric series admits an analytic continuation at `Complex.I` on the unit circle. -/
theorem hasAnalyticContinuationAt_geomSeries_I :
    geomSeries.HasAnalyticContinuationAt 1 Complex.I :=
  hasAnalyticContinuationAt_geomSeries (by intro h; simpa using congrArg Complex.im h)

/-- The geometric series does not have a natural boundary. -/
theorem not_hasNaturalBoundary_geomSeries : ¬ geomSeries.HasNaturalBoundary :=
  isRational_geomSeries.not_hasNaturalBoundary

end GeomSeries

/-! ### Positive witness: Mahler's lacunary series -/

section MahlerSeries

/-- Mahler's lacunary power series `∑_{k ≥ 0} X ^ (2 ^ k) ∈ ℂ⟦X⟧`. -/
noncomputable def mahlerSeries : ℂ⟦X⟧ :=
  mk fun n ↦ if ∃ k ≤ n, n = 2 ^ k then (1 : ℂ) else 0

/-- Definitional unfolding of `PowerSeries.mahlerSeries`. -/
theorem mahlerSeries_def :
    mahlerSeries = mk fun n ↦ if ∃ k ≤ n, n = 2 ^ k then (1 : ℂ) else 0 := by
  rfl

/-- Every power-of-two coefficient of `mahlerSeries` equals `1`. -/
@[simp]
theorem coeff_mahlerSeries_pow_two (k : ℕ) : coeff (2 ^ k) mahlerSeries = 1 := by
  rw [mahlerSeries_def, coeff_mk]
  split_ifs with h
  · rfl
  · exact absurd ⟨k, (Nat.lt_two_pow_self (n := k)).le, rfl⟩ h

/-- Every coefficient of `mahlerSeries` whose index is not a power of `2` vanishes. -/
theorem coeff_mahlerSeries_eq_zero_of_ne_pow_two {n : ℕ} (h : ∀ k : ℕ, n ≠ 2 ^ k) :
    coeff n mahlerSeries = 0 := by
  rw [mahlerSeries_def, coeff_mk]
  exact ite_eq_right fun ⟨k, _, hk⟩ ↦ h k hk

/-- Characterization of the `1`-coefficients of `mahlerSeries`. -/
theorem coeff_mahlerSeries_eq_one_iff {n : ℕ} :
    coeff n mahlerSeries = 1 ↔ ∃ k : ℕ, n = 2 ^ k := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    rw [coeff_mahlerSeries_eq_zero_of_ne_pow_two hne] at h
    exact zero_ne_one h
  · rintro ⟨k, rfl⟩
    exact coeff_mahlerSeries_pow_two k

private theorem norm_coeff_mahlerSeries_le_one (n : ℕ) : ‖coeff n mahlerSeries‖ ≤ 1 := by
  rw [mahlerSeries_def, coeff_mk]
  split_ifs <;> simp

/-- Mahler's lacunary series has convergence radius `1`. -/
theorem hasConvergenceRadius_mahlerSeries : mahlerSeries.HasConvergenceRadius 1 := by
  rw [hasConvergenceRadius_iff_radius_eq]
  refine ⟨zero_lt_one, le_antisymm ?_ ?_⟩
  · refine le_of_not_gt fun hlt ↦ ?_
    have hrestr : mahlerSeries.IsRestricted 1 :=
      isRestricted_of_lt_radius (by simpa using hlt)
    rw [PowerSeries.isRestricted_iff'] at hrestr
    have hmono : StrictMono (fun k : ℕ ↦ 2 ^ k) :=
      fun a b hab ↦ Nat.pow_lt_pow_right (by decide : 1 < 2) hab
    have hsub := hrestr.comp hmono.tendsto_atTop
    have hconst : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (𝓝 0) :=
      hsub.congr fun k ↦ by simp
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hconst)
  · simpa using le_radius_of_bound (1 : ℝ) (r := 1) fun n ↦ by
      simpa using norm_coeff_mahlerSeries_le_one n

/-- Reindexing `mahlerSeries.evalSeries z` over the sparse support `{2 ^ k | k : ℕ}`. -/
theorem evalSeries_mahlerSeries (z : ℂ) :
    mahlerSeries.evalSeries z = ∑' k : ℕ, z ^ (2 ^ k) := by
  rw [evalSeries_def]
  have hinj : Function.Injective (fun k : ℕ ↦ 2 ^ k) :=
    Nat.pow_right_injective (by decide : 1 < 2)
  have hsupp : Function.support (fun n : ℕ ↦ coeff n mahlerSeries * z ^ n) ⊆
      Set.range (fun k : ℕ ↦ 2 ^ k) := by
    intro n hn
    by_contra hnot
    apply hn
    have hne : ∀ k : ℕ, n ≠ 2 ^ k := fun k hk ↦ hnot ⟨k, hk.symm⟩
    change coeff n mahlerSeries * z ^ n = 0
    rw [coeff_mahlerSeries_eq_zero_of_ne_pow_two hne, zero_mul]
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun k ↦ ?_
  simp

private theorem summable_pow_two_pow {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun k : ℕ ↦ z ^ (2 ^ k) := by
  have hinj : Function.Injective (fun k : ℕ ↦ 2 ^ k) :=
    Nat.pow_right_injective (by decide : 1 < 2)
  have h := (hasConvergenceRadius_mahlerSeries.summable_of_norm_lt hz).comp_injective hinj
  exact h.congr fun k ↦ by simp

/-- Functional equation of Mahler's series on the open unit disc: `f(z) = z + f(z ^ 2)`. -/
theorem evalSeries_mahlerSeries_eq {z : ℂ} (hz : ‖z‖ < 1) :
    mahlerSeries.evalSeries z = z + mahlerSeries.evalSeries (z ^ 2) := by
  rw [evalSeries_mahlerSeries, evalSeries_mahlerSeries,
    (summable_pow_two_pow hz).tsum_eq_zero_add]
  congr 1
  · simp
  · refine tsum_congr fun k ↦ ?_
    rw [pow_succ', pow_mul]

/-- Iterated functional equation of Mahler's series on the open unit disc:
`f(z) = (∑ j ∈ Finset.range m, z ^ (2 ^ j)) + f(z ^ (2 ^ m))`. -/
theorem evalSeries_mahlerSeries_iterate {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    mahlerSeries.evalSeries z =
      (∑ j ∈ Finset.range m, z ^ (2 ^ j)) + mahlerSeries.evalSeries (z ^ (2 ^ m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow_lt : ‖z ^ (2 ^ m)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) hz (by positivity)
    rw [ih, evalSeries_mahlerSeries_eq hpow_lt, Finset.sum_range_succ, ← pow_mul,
      ← mul_comm 2 (2 ^ m), ← pow_succ']
    ring

private theorem summable_real_pow_two_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Summable fun k : ℕ ↦ t ^ (2 ^ k) := by
  have h := summable_pow_two_pow (z := (t : ℂ)) (by simpa [Real.norm_of_nonneg ht0] using ht1)
  have hre : Summable (fun k : ℕ ↦ Complex.re ((t : ℂ) ^ (2 ^ k))) :=
    Complex.reCLM.summable h
  exact hre.congr fun k ↦ by norm_cast

private theorem evalSeries_mahlerSeries_ofReal {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    mahlerSeries.evalSeries (t : ℂ) = ((∑' k : ℕ, t ^ (2 ^ k) : ℝ) : ℂ) := by
  rw [evalSeries_mahlerSeries]
  have hsum : HasSum (fun k : ℕ ↦ t ^ (2 ^ k)) (∑' k : ℕ, t ^ (2 ^ k)) :=
    (summable_real_pow_two_pow ht0 ht1).hasSum
  have hc := hsum.map Complex.ofRealCLM Complex.ofRealCLM.continuous
  simpa using hc.tsum_eq

/-- Radial blowup of Mahler's series near any dyadic root of unity `ζ` (`ζ ^ (2 ^ m) = 1`): for
every `r₀ < 1` and every real threshold `M`, there is `r ∈ (max r₀ 0, 1)` such that
`M < ‖mahlerSeries.evalSeries (r * ζ)‖`. -/
theorem mahlerSeries_unbounded_near_dyadic_root {m : ℕ} {ζ : ℂ} (hζ : ζ ^ (2 ^ m) = 1)
    {r₀ : ℝ} (hr₀ : r₀ < 1) (M : ℝ) :
    ∃ r ∈ Set.Ioo (max r₀ 0) 1, M < ‖mahlerSeries.evalSeries ((r : ℂ) * ζ)‖ := by
  have hζ_norm : ‖ζ‖ = 1 := by
    have hpow : ‖ζ‖ ^ (2 ^ m) = 1 := by
      rw [← norm_pow, hζ, norm_one]
    have hpos : 2 ^ m ≠ 0 := by positivity
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hpos).mp hpow
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * (max M 0 + m))
  let N : ℕ := 2 ^ (m + K)
  have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (m + K))
  let s : ℝ := 1 - 1 / (2 * (N : ℝ))
  have hs_nonneg : 0 ≤ s := by
    have : 1 / (2 * (N : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hs_lt : s < 1 := by
    have : 0 < 1 / (2 * (N : ℝ)) := by positivity
    linarith
  let r : ℝ := max ((max r₀ 0 + 1) / 2) s
  have hr_gt : max r₀ 0 < r := by
    have h1 : max r₀ 0 < 1 := max_lt hr₀ zero_lt_one
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr_pos : 0 < r := lt_of_le_of_lt (le_max_right r₀ 0) hr_gt
  have hr_lt : r < 1 := by
    have h1 : (max r₀ 0 + 1) / 2 < 1 := by linarith [max_lt hr₀ zero_lt_one]
    exact max_lt h1 hs_lt
  refine ⟨r, ⟨hr_gt, hr_lt⟩, ?_⟩
  have hrz_norm : ‖(r : ℂ) * ζ‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hζ_norm, mul_one]
    exact hr_lt
  have hiter := evalSeries_mahlerSeries_iterate hrz_norm m
  have hpow_eq : ((r : ℂ) * ζ) ^ (2 ^ m) = ((r ^ (2 ^ m) : ℝ) : ℂ) := by
    rw [mul_pow, hζ, mul_one]
    norm_cast
  let t : ℝ := r ^ (2 ^ m)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := pow_lt_one₀ hr_pos.le hr_lt (by positivity)
  have hbern : (1 / 2 : ℝ) ≤ s ^ N := by
    have hbase : (-2 : ℝ) ≤ -(1 / (2 * (N : ℝ))) := by
      have : 1 / (2 * (N : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have h1 := one_add_mul_le_pow hbase N
    have hlhs : 1 + (N : ℝ) * -(1 / (2 * (N : ℝ))) = 1 / 2 := by
      have hN0 : (N : ℝ) ≠ 0 := by linarith
      field_simp [hN0]
      ring
    have hrhs : 1 + -(1 / (2 * (N : ℝ))) = s := by simp [s, sub_eq_add_neg]
    linarith [hlhs ▸ hrhs ▸ h1]
  have ht_pow : (1 / 2 : ℝ) ≤ t ^ (2 ^ K) := by
    have hsr : s ≤ r := le_max_right _ _
    have hpow_le : s ^ N ≤ r ^ N := pow_le_pow_left₀ hs_nonneg hsr N
    have hN_eq : t ^ (2 ^ K) = r ^ N := by
      rw [← pow_mul, ← pow_add]
    exact hbern.trans (hpow_le.trans_eq hN_eq.symm)
  have hterm_ge : ∀ k ∈ Finset.range K, (1 / 2 : ℝ) ≤ t ^ (2 ^ k) := by
    intro k hk
    have hk_le : 2 ^ k ≤ 2 ^ K := Nat.pow_le_pow_right (by decide : 0 < 2)
      (Finset.mem_range.mp hk).le
    exact ht_pow.trans (pow_le_pow_of_le_one ht0 ht1.le hk_le)
  have hsum_ge : (K : ℝ) / 2 ≤ ∑ k ∈ Finset.range K, t ^ (2 ^ k) := by
    calc
      (K : ℝ) / 2 = ∑ _k ∈ Finset.range K, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ ∑ k ∈ Finset.range K, t ^ (2 ^ k) := Finset.sum_le_sum hterm_ge
  have htsum_ge : (K : ℝ) / 2 ≤ ∑' k : ℕ, t ^ (2 ^ k) :=
    hsum_ge.trans ((summable_real_pow_two_pow ht0 ht1).sum_le_tsum (Finset.range K)
      fun k _ ↦ by positivity)
  have htsum_nonneg : 0 ≤ ∑' k : ℕ, t ^ (2 ^ k) :=
    tsum_nonneg fun k ↦ by positivity
  have heval_t_norm : (K : ℝ) / 2 ≤ ‖mahlerSeries.evalSeries (t : ℂ)‖ := by
    rw [evalSeries_mahlerSeries_ofReal ht0 ht1, Complex.norm_real,
      Real.norm_of_nonneg htsum_nonneg]
    exact htsum_ge
  have hpref_le : ‖∑ j ∈ Finset.range m, ((r : ℂ) * ζ) ^ (2 ^ j)‖ ≤ m := by
    calc
      ‖∑ j ∈ Finset.range m, ((r : ℂ) * ζ) ^ (2 ^ j)‖
        ≤ ∑ j ∈ Finset.range m, ‖((r : ℂ) * ζ) ^ (2 ^ j)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range m, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_pow]
          exact pow_le_one₀ (norm_nonneg _) hrz_norm.le
      _ = m := by simp
  have htri : ‖mahlerSeries.evalSeries (t : ℂ)‖ -
      ‖∑ j ∈ Finset.range m, ((r : ℂ) * ζ) ^ (2 ^ j)‖ ≤
      ‖mahlerSeries.evalSeries ((r : ℂ) * ζ)‖ := by
    have hsub : mahlerSeries.evalSeries (t : ℂ) =
        mahlerSeries.evalSeries ((r : ℂ) * ζ) - ∑ j ∈ Finset.range m, ((r : ℂ) * ζ) ^ (2 ^ j) := by
      rw [hiter, hpow_eq]
      change mahlerSeries.evalSeries (t : ℂ) =
        ∑ j ∈ Finset.range m, ((r : ℂ) * ζ) ^ (2 ^ j) + mahlerSeries.evalSeries (t : ℂ) -
        ∑ j ∈ Finset.range m, ((r : ℂ) * ζ) ^ (2 ^ j)
      ring
    have h := norm_sub_le (mahlerSeries.evalSeries ((r : ℂ) * ζ))
      (∑ j ∈ Finset.range m, ((r : ℂ) * ζ) ^ (2 ^ j))
    rw [← hsub] at h
    linarith
  have hM : M + m < (K : ℝ) / 2 := by
    have : M ≤ max M 0 := le_max_left M 0
    linarith
  linarith

/-- Radial blowup of Mahler's series along the unit-disc ray ending at any dyadic root of unity
`ζ` (`ζ ^ (2 ^ m) = 1`). -/
theorem mahlerSeries_unbounded_of_dyadic_root {m : ℕ} {ζ : ℂ} (hζ : ζ ^ (2 ^ m) = 1) (M : ℝ) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, M < ‖mahlerSeries.evalSeries ((r : ℂ) * ζ)‖ := by
  simpa using mahlerSeries_unbounded_near_dyadic_root hζ zero_lt_one M

/-- Density of dyadic roots of unity on the complex unit circle: for every `z₀` with `‖z₀‖ = 1`
and `ε > 0`, there exist `m, j : ℕ` such that `‖exp (2 * π * I * j / 2 ^ m) - z₀‖ < ε`. -/
theorem exists_dyadic_root_norm_sub_lt {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ m j : ℕ, ‖Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (2 ^ m : ℂ)) - z₀‖ < ε := by
  let φ : ℝ := if 0 ≤ z₀.arg then z₀.arg else z₀.arg + 2 * Real.pi
  have hφ_nonneg : 0 ≤ φ := by
    simp only [φ]
    split_ifs with h
    · exact h
    · linarith [Complex.neg_pi_lt_arg z₀]
  have hφ_exp : Complex.exp ((φ : ℂ) * Complex.I) = z₀ := by
    have hbase : Complex.exp ((z₀.arg : ℂ) * Complex.I) = z₀ := by
      have h := Complex.norm_mul_exp_arg_mul_I z₀
      rw [hz₀, Complex.ofReal_one, one_mul] at h
      exact h
    simp only [φ]
    split_ifs with h
    · exact hbase
    · push_cast
      rw [add_mul, Complex.exp_add,
        show (2 : ℂ) * (Real.pi : ℂ) * Complex.I = (2 * Real.pi : ℂ) * Complex.I by ring,
        Complex.exp_two_pi_mul_I, mul_one]
      exact hbase
  have hcont : Continuous fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I) := by fun_prop
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := φ)) ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * Real.pi / δ)
  have hm_pow : 2 * Real.pi / (2 ^ m : ℝ) < δ := by
    have hlt : (m : ℝ) < (2 ^ m : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := m)
    have h1 : 2 * Real.pi < δ * (m : ℝ) := by
      have := (div_lt_iff₀ hδ_pos).mp hm
      linarith
    have h2 : 2 * Real.pi < δ * (2 ^ m : ℝ) := h1.trans (mul_lt_mul_of_pos_left hlt hδ_pos)
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  let x : ℝ := φ * (2 ^ m : ℝ) / (2 * Real.pi)
  have hx_nonneg : 0 ≤ x := by positivity
  let j : ℕ := ⌊x⌋₊
  let α : ℝ := 2 * Real.pi * (j : ℝ) / (2 ^ m : ℝ)
  have hj_le : (j : ℝ) ≤ x := Nat.floor_le hx_nonneg
  have hx_lt : x < (j : ℝ) + 1 := Nat.lt_floor_add_one x
  have hα_le : α ≤ φ := by
    have hpi : 0 < 2 * Real.pi := by positivity
    have hmul : (j : ℝ) * (2 * Real.pi) ≤ φ * (2 ^ m : ℝ) :=
      (le_div_iff₀ hpi).mp hj_le
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ m)).mpr (by linarith)
  have hφ_lt : φ < α + 2 * Real.pi / (2 ^ m : ℝ) := by
    have hpi : 0 < 2 * Real.pi := by positivity
    have hmul : φ * (2 ^ m : ℝ) < ((j : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ hpi).mp hx_lt
    have hpow_pos : (0 : ℝ) < 2 ^ m := by positivity
    rw [show α + 2 * Real.pi / (2 ^ m : ℝ) = ((j : ℝ) + 1) * (2 * Real.pi) / (2 ^ m : ℝ) by
      simp only [α]; ring]
    exact (lt_div_iff₀ hpow_pos).mpr hmul
  have hdist : dist α φ < δ := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hα_le)]
    linarith
  have hres := hδ hdist
  rw [hφ_exp, dist_eq_norm] at hres
  refine ⟨m, j, ?_⟩
  have harg : (α : ℂ) * Complex.I = 2 * Real.pi * Complex.I * (j : ℂ) / (2 ^ m : ℂ) := by
    simp only [α]
    push_cast
    ring
  rwa [← harg]

/-- **Natural boundary theorem for Mahler's series**: the unit circle `{z : ℂ | ‖z‖ = 1}` is a
natural boundary for `mahlerSeries`. -/
theorem hasNaturalBoundary_mahlerSeries : mahlerSeries.HasNaturalBoundary := by
  refine ⟨1, hasConvergenceRadius_mahlerSeries, fun z₀ hz₀ hcont ↦ ?_⟩
  obtain ⟨U, g, hU_open, hz₀U, hg_an, hg_eq⟩ := hcont
  obtain ⟨ε, hε_pos, hball_U⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀U
  obtain ⟨m, j, hζ_close⟩ := exists_dyadic_root_norm_sub_lt hz₀ hε_pos
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (2 ^ m : ℂ))
  have hζ_mem : ζ ∈ U := hball_U (by simpa [Metric.mem_ball, dist_eq_norm] using hζ_close)
  have hζ_pow : ζ ^ (2 ^ m) = 1 := by
    simp only [ζ, ← Complex.exp_natCast_mul]
    have hpow_ne : ((2 ^ m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero m (by decide : 2 ≠ 0))
    have hexp : ((2 ^ m : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (j : ℂ) / (2 ^ m : ℂ)) =
        (j : ℂ) * (2 * Real.pi * Complex.I) := by
      have hcast : ((2 ^ m : ℕ) : ℂ) = (2 ^ m : ℂ) := by norm_cast
      rw [hcast]
      field_simp [hcast ▸ hpow_ne]
    rw [hexp, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hζ_norm : ‖ζ‖ = 1 := by
    have hpow : ‖ζ‖ ^ (2 ^ m) = 1 := by rw [← norm_pow, hζ_pow, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (by positivity)).mp hpow
  obtain ⟨η₁, hη₁_pos, hball₁⟩ := Metric.isOpen_iff.mp hU_open ζ hζ_mem
  obtain ⟨η₂, hη₂_pos, hcont_g⟩ :=
    Metric.continuousAt_iff.mp (hg_an ζ hζ_mem).continuousAt 1 zero_lt_one
  let η : ℝ := min η₁ η₂
  have hη_pos : 0 < η := lt_min hη₁_pos hη₂_pos
  have hr₀_lt : 1 - η < 1 := by linarith
  obtain ⟨r, ⟨hr_lo, hr_hi⟩, hblow⟩ :=
    mahlerSeries_unbounded_near_dyadic_root hζ_pow hr₀_lt (‖g ζ‖ + 1)
  have hr_pos : 0 < r := lt_of_le_of_lt (le_max_right _ _) hr_lo
  have h1_sub_r : 1 - r < η := by
    have : 1 - η < r := lt_of_le_of_lt (le_max_left _ _) hr_lo
    linarith
  let w : ℂ := (r : ℂ) * ζ
  have hw_dist : dist w ζ < η := by
    rw [dist_eq_norm]
    have hsub : w - ζ = (((r - 1 : ℝ) : ℂ)) * ζ := by
      simp only [w]
      push_cast
      ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith),
      hζ_norm, mul_one]
    linarith
  have hw_U : w ∈ U := hball₁ (Metric.mem_ball.mpr (hw_dist.trans_le (min_le_left _ _)))
  have hw_B : w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    simpa [w, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hζ_norm] using hr_hi
  have hgw_eq : g w = mahlerSeries.evalSeries w := hg_eq w ⟨hw_U, hw_B⟩
  have hgw_close : dist (g w) (g ζ) < 1 :=
    hcont_g (Metric.mem_ball.mpr (hw_dist.trans_le (min_le_right _ _)))
  have hgw_bound : ‖g w‖ < ‖g ζ‖ + 1 := by
    rw [dist_eq_norm] at hgw_close
    linarith [norm_sub_norm_le (g w) (g ζ)]
  linarith [hgw_eq ▸ hblow]

/-- Mahler's lacunary series is not a rational formal power series over `ℂ`. -/
theorem not_isRational_mahlerSeries : ¬ mahlerSeries.IsRational :=
  fun h ↦ h.not_hasNaturalBoundary hasNaturalBoundary_mahlerSeries

end MahlerSeries

end PowerSeries
