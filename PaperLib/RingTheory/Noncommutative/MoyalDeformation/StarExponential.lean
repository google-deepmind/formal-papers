module

public import PaperLib.RingTheory.Noncommutative.MoyalDeformation.ExpBidiffStar
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.Algebra.Lie.Derivation.Basic

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp

/-!
# Formal Series Exponentials, Gauge Variations, and Star Exponentials

Given an associative unital (not necessarily commutative) `ℚ`-algebra `A`, the formal series
exponential `PowerSeries.formalExp f = ∑_{k ≥ 0} (k!)⁻¹ f^k` is well-defined at every order `n`
whenever `constantCoeff f = 0`, since `(f^k).coeff n = 0` for all `k > n`.

This module develops:
- `PowerSeries.formalExp` over arbitrary `[Ring A] [Algebra ℚ A]` with truncated finite-sum
  extraction `PowerSeries.coeff_formalExp_of_le`, commutativity law
  `PowerSeries.formalExp_add_of_commute`, multiplicative inverse laws
  `PowerSeries.formalExp_mul_neg` / `PowerSeries.formalExp_neg_mul`, invertibility
  `PowerSeries.isUnit_formalExp`, and scalar specialization to `PowerSeries.exp`;
- coefficientwise lifting of associative derivations `D : TauCeti.derivationLieAlgebra R A` to
  `PowerSeries.mapDerivation`, together with the first-order `U(1)` gauge transformation formula
  `PowerSeries.coeff_one_gaugeTransform_formalExp` computing
  `e^{X g} a e^{-X g} + γ e^{X g} D(e^{-X g})` at order `X¹`;
- `FormalStarSeries.starExp` over arbitrary star-product deformation rings `FormalStarSeries c`,
  with the same finite-order truncation law, the functional equation
  `FormalStarSeries.starExp_add_of_commute` for commuting exponents, `star`-unit invertibility, and
  a noncommutative separation witness on `MvPolynomial (Fin 2) R`.

## Main declarations

* `PowerSeries.formalExp`: formal exponential `∑_{k=0}^n (k!)⁻¹ (f^k)_n` on `PowerSeries A`.
* `PowerSeries.formalExp_add_of_commute`, `PowerSeries.formalExp_mul_neg`,
  `PowerSeries.isUnit_formalExp`: functional equation and invertibility over noncommutative rings.
* `PowerSeries.mapDerivation`, `PowerSeries.coeff_one_gaugeTransform_formalExp`: coefficientwise
  derivation lift and first-order noncommutative `U(1)` gauge variation.
* `FormalStarSeries.starExp`, `FormalStarSeries.starExp_add_of_commute`,
  `FormalStarSeries.starExp_mul_neg`, `FormalStarSeries.isUnit_starExp`: star exponential in
  `FormalStarSeries c`.
* `FormalStarSeries.starExp_mvPolynomial_nonComm`: noncommutative BCH separation witness.

## References

* S. Hasibul Hassan Chowdhury, Talal Ahmed Chowdhury, *On a charged spinless point particle
  minimally coupled to a constant magnetic field in a noncommutative plane*, arXiv:2211.07192
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

open scoped Nat

namespace PowerSeries

section FormalExp

variable {A : Type*} [Ring A] [Algebra ℚ A]

private theorem coeff_pow_eq_zero_of_lt {B : Type*} [Ring B] {f : PowerSeries B}
    (hf : constantCoeff f = 0) : ∀ {k n : ℕ}, n < k → coeff n (f ^ k) = 0
  | 0, _, hnk => (Nat.not_lt_zero _ hnk).elim
  | k + 1, n, hnk => by
    rw [pow_succ', coeff_mul]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    by_cases h0 : ij.1 = 0
    · rw [h0, coeff_zero_eq_constantCoeff, hf, zero_mul]
    · rw [coeff_pow_eq_zero_of_lt hf (k := k) (n := ij.2) (by omega), mul_zero]

/-- Formal exponential of a power series `f : PowerSeries A`, whose `n`-th coefficient is
`∑_{k=0}^n (k!)⁻¹ (f^k)_n`. This agrees with the infinite sum `∑_{k ≥ 0} (k!)⁻¹ f^k` whenever
`constantCoeff f = 0`. -/
noncomputable def formalExp (f : PowerSeries A) : PowerSeries A :=
  mk fun n ↦ ∑ k ∈ Finset.range (n + 1), algebraMap ℚ A (k ! : ℚ)⁻¹ * coeff n (f ^ k)

theorem formalExp_def (f : PowerSeries A) :
    formalExp f =
      mk fun n ↦ ∑ k ∈ Finset.range (n + 1), algebraMap ℚ A (k ! : ℚ)⁻¹ * coeff n (f ^ k) :=
  (rfl)

@[grind =]
theorem coeff_formalExp (f : PowerSeries A) (n : ℕ) :
    coeff n (formalExp f) =
      ∑ k ∈ Finset.range (n + 1), algebraMap ℚ A (k ! : ℚ)⁻¹ * coeff n (f ^ k) :=
  coeff_mk n _

/-- Truncated sum expansion for `coeff n (formalExp f)` at any upper bound `m ≥ n`, when
`constantCoeff f = 0`. -/
theorem coeff_formalExp_of_le {f : PowerSeries A} (hf : constantCoeff f = 0)
    {n m : ℕ} (hm : n ≤ m) :
    coeff n (formalExp f) =
      ∑ k ∈ Finset.range (m + 1), algebraMap ℚ A (k ! : ℚ)⁻¹ * coeff n (f ^ k) := by
  rw [coeff_formalExp]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
  have hlt : n < k := by
    rw [Finset.mem_range, not_lt] at hk
    exact hk
  rw [coeff_pow_eq_zero_of_lt hf hlt, mul_zero]

@[simp, grind =]
theorem constantCoeff_formalExp (f : PowerSeries A) : constantCoeff (formalExp f) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_formalExp, Finset.range_one,
    Finset.sum_singleton]
  simp

@[simp, grind =]
theorem coeff_one_formalExp (f : PowerSeries A) :
    coeff 1 (formalExp f) = coeff 1 f := by
  rw [coeff_formalExp]
  have h2 : Finset.range 2 = {0, 1} := by decide
  rw [h2, Finset.sum_pair (by decide)]
  simp [coeff_one]

@[simp]
theorem formalExp_zero : formalExp (0 : PowerSeries A) = 1 := by
  ext n
  rcases n with _ | n
  · simp [coeff_zero_eq_constantCoeff]
  · rw [coeff_formalExp, coeff_one]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases k with _ | k <;> simp [coeff_one]

@[simp]
theorem formalExp_X : formalExp (X : PowerSeries A) = exp A := by
  ext n
  rw [coeff_formalExp, coeff_exp, Finset.sum_eq_single n]
  · simp [one_div]
  · intro k _ hkn
    simp [coeff_X_pow, hkn.symm]
  · exact fun hn ↦ (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

/-- Multiplicative law `formalExp f * formalExp g = formalExp (f + g)` for commuting formal
exponents with vanishing constant term over an arbitrary (noncommutative) `ℚ`-algebra `A`. -/
theorem formalExp_add_of_commute {f g : PowerSeries A}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) (hfg : Commute f g) :
    formalExp f * formalExp g = formalExp (f + g) := by
  ext n
  rw [coeff_mul, coeff_formalExp]
  have hL :
      (∑ ab ∈ antidiagonal n, coeff ab.1 (formalExp f) * coeff ab.2 (formalExp g)) =
        ∑ ij ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
          (algebraMap ℚ A (ij.1 ! : ℚ)⁻¹ * algebraMap ℚ A (ij.2 ! : ℚ)⁻¹) *
            coeff n (f ^ ij.1 * g ^ ij.2) := by
    have hext : ∀ ab ∈ antidiagonal n,
        coeff ab.1 (formalExp f) * coeff ab.2 (formalExp g) =
          (∑ i ∈ Finset.range (n + 1), algebraMap ℚ A (i ! : ℚ)⁻¹ * coeff ab.1 (f ^ i)) *
            (∑ j ∈ Finset.range (n + 1), algebraMap ℚ A (j ! : ℚ)⁻¹ * coeff ab.2 (g ^ j)) := by
      intro ab hab
      rw [mem_antidiagonal] at hab
      rw [coeff_formalExp_of_le hf (m := n) (by omega),
        coeff_formalExp_of_le hg (m := n) (by omega)]
    rw [Finset.sum_congr rfl hext]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner :
        (∑ i ∈ Finset.range (n + 1), ∑ ab ∈ antidiagonal n, ∑ j ∈ Finset.range (n + 1),
          (algebraMap ℚ A (i ! : ℚ)⁻¹ * coeff ab.1 (f ^ i)) *
            (algebraMap ℚ A (j ! : ℚ)⁻¹ * coeff ab.2 (g ^ j))) =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          (algebraMap ℚ A (i ! : ℚ)⁻¹ * algebraMap ℚ A (j ! : ℚ)⁻¹) *
            coeff n (f ^ i * g ^ j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coeff_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      rw [mul_assoc _ (coeff ab.1 (f ^ i)), ← mul_assoc (coeff ab.1 (f ^ i)),
        (Algebra.commutes _ (coeff ab.1 (f ^ i))).symm, mul_assoc (algebraMap ℚ A _),
        ← mul_assoc (algebraMap ℚ A _)]
    rw [hinner, Finset.sum_product]
  rw [hL]
  have hvan : ∀ ij ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
      ij.1 + ij.2 ∉ Finset.range (n + 1) →
        (algebraMap ℚ A (ij.1 ! : ℚ)⁻¹ * algebraMap ℚ A (ij.2 ! : ℚ)⁻¹) *
          coeff n (f ^ ij.1 * g ^ ij.2) = 0 := by
    intro ⟨i, j⟩ _ hk
    rw [Finset.mem_range, not_lt] at hk
    have hmul0 : coeff n (f ^ i * g ^ j) = 0 := by
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      rw [mem_antidiagonal] at hab
      by_cases h1 : ab.1 < i
      · rw [coeff_pow_eq_zero_of_lt hf h1, zero_mul]
      · rw [coeff_pow_eq_zero_of_lt hg (k := j) (n := ab.2) (by omega), mul_zero]
    rw [hmul0, mul_zero]
  have hsplit :
      (∑ ij ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
        (algebraMap ℚ A (ij.1 ! : ℚ)⁻¹ * algebraMap ℚ A (ij.2 ! : ℚ)⁻¹) *
          coeff n (f ^ ij.1 * g ^ ij.2)) =
      ∑ k ∈ Finset.range (n + 1), ∑ ij ∈ antidiagonal k,
        (algebraMap ℚ A (ij.1 ! : ℚ)⁻¹ * algebraMap ℚ A (ij.2 ! : ℚ)⁻¹) *
          coeff n (f ^ ij.1 * g ^ ij.2) := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun ij : ℕ × ℕ ↦ ij.1 + ij.2 < n + 1)
        (Finset.range (n + 1) ×ˢ Finset.range (n + 1)))]
    · rw [Finset.sum_sigma']
      refine Finset.sum_nbij'
        (fun ij ↦ ⟨ij.1 + ij.2, ij⟩)
        (fun x ↦ x.2)
        (fun ⟨i, j⟩ hij ↦ by
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_sigma, mem_antidiagonal] at hij ⊢
          exact ⟨hij.2, trivial⟩)
        (fun ⟨k, ⟨i, j⟩⟩ hx ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range, mem_antidiagonal,
            Finset.mem_filter, Finset.mem_product] at hx ⊢
          refine ⟨⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ ↦ rfl)
        (fun ⟨k, ⟨i, j⟩⟩ hx ↦ by
          simp only [Finset.mem_sigma, mem_antidiagonal] at hx
          exact Sigma.ext hx.2 (heq_of_eq rfl))
        (fun _ _ ↦ rfl)
    · intro ij hij hnot
      refine hvan ij hij ?_
      rw [Finset.mem_filter] at hnot
      rw [Finset.mem_range]
      exact fun hlt ↦ hnot ⟨hij, hlt⟩
  rw [hsplit]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hfg.add_pow' k, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [mem_antidiagonal] at hij
  subst k
  have hfac : ((ij.1 + ij.2).choose ij.1 * ij.1 ! * ij.2 ! : ℚ) = ((ij.1 + ij.2)! : ℚ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right ij.1 ij.2)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  have hpos : ((ij.1 + ij.2).choose ij.1 : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right ij.1 ij.2)).ne'
  have hinv : ((ij.1 + ij.2)! : ℚ)⁻¹ * ((ij.1 + ij.2).choose ij.1 : ℚ) =
      (ij.1 ! : ℚ)⁻¹ * (ij.2 ! : ℚ)⁻¹ := by
    rw [← hfac]
    field_simp
  rw [map_nsmul, nsmul_eq_mul, ← mul_assoc]
  congr 1
  rw [← map_natCast (algebraMap ℚ A), ← map_mul, ← hinv, map_mul,
    map_natCast, Algebra.commutes]

theorem formalExp_mul_neg {f : PowerSeries A} (hf : constantCoeff f = 0) :
    formalExp f * formalExp (-f) = 1 := by
  have hneg : constantCoeff (-f) = 0 := by rw [map_neg, hf, neg_zero]
  rw [formalExp_add_of_commute hf hneg (Commute.neg_right rfl), add_neg_cancel, formalExp_zero]

theorem formalExp_neg_mul {f : PowerSeries A} (hf : constantCoeff f = 0) :
    formalExp (-f) * formalExp f = 1 := by
  have hneg : constantCoeff (-f) = 0 := by rw [map_neg, hf, neg_zero]
  rw [formalExp_add_of_commute hneg hf (Commute.neg_left rfl), neg_add_cancel, formalExp_zero]

/-- Every `formalExp f` is a unit in `PowerSeries A`. When `constantCoeff f = 0`, its inverse is
`formalExp (-f)`. -/
theorem isUnit_formalExp (f : PowerSeries A) : IsUnit (formalExp f) :=
  isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_formalExp]; exact isUnit_one)

theorem formalExp_inv_eq_formalExp_neg {f : PowerSeries A} (hf : constantCoeff f = 0) :
    ((isUnit_formalExp f).unit⁻¹ : Units (PowerSeries A)).val = formalExp (-f) := by
  have h := congrArg (· * formalExp (-f)) (isUnit_formalExp f).unit.inv_mul
  have h1 : (((isUnit_formalExp f).unit⁻¹ : Units (PowerSeries A)).val * formalExp f) *
      formalExp (-f) = formalExp (-f) := by
    simpa only [IsUnit.unit_spec, one_mul] using h
  rw [mul_assoc, formalExp_mul_neg hf, mul_one] at h1
  exact h1

/-- Specialization of `formalExp` to commutative rings recovers `rescale a (exp R)`. -/
theorem formalExp_C_mul_X {R : Type*} [CommRing R] [Algebra ℚ R] (a : R) :
    formalExp (C a * X : PowerSeries R) = rescale a (exp R) := by
  ext n
  rw [coeff_formalExp, coeff_rescale, coeff_exp, Finset.sum_eq_single n]
  · rw [mul_pow, ← map_pow, coeff_C_mul, coeff_X_pow_self, mul_one, one_div]
    ring
  · intro k _ hkn
    simp [mul_pow, ← map_pow, coeff_C_mul, coeff_X_pow, hkn.symm]
  · exact fun hn ↦ (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

end FormalExp

section GaugeVariation

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Lifting an associative derivation `D : TauCeti.derivationLieAlgebra R A` coefficientwise to
a derivation in `TauCeti.derivationLieAlgebra R (PowerSeries A)`. -/
noncomputable def mapDerivation (D : TauCeti.derivationLieAlgebra R A) :
    TauCeti.derivationLieAlgebra R (PowerSeries A) where
  val :=
    { toFun := fun f ↦ mk fun n ↦ (D : Module.End R A) (coeff n f)
      map_add' := fun f g ↦ by ext n; simp
      map_smul' := fun r f ↦ by ext n; simp }
  property := TauCeti.mem_derivationLieAlgebra.mpr fun f g ↦ by
    ext n
    simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, map_add, coeff_mul, map_sum,
      TauCeti.derivationLieAlgebra.leibniz, Finset.sum_add_distrib]

@[simp, grind =]
theorem coeff_mapDerivation (D : TauCeti.derivationLieAlgebra R A) (n : ℕ) (f : PowerSeries A) :
    coeff n ((mapDerivation D : Module.End R (PowerSeries A)) f) =
      (D : Module.End R A) (coeff n f) := by
  dsimp only [mapDerivation, LinearMap.coe_mk, AddHom.coe_mk]
  exact coeff_mk n _

@[simp, grind =]
theorem mapDerivation_C (D : TauCeti.derivationLieAlgebra R A) (a : A) :
    (mapDerivation D : Module.End R (PowerSeries A)) (C a) =
      C ((D : Module.End R A) a) := by
  ext n
  rcases n with _ | n <;> simp

@[simp, grind =]
theorem mapDerivation_X (D : TauCeti.derivationLieAlgebra R A) :
    (mapDerivation D : Module.End R (PowerSeries A)) X = 0 := by
  ext n
  rcases n with _ | _ | n <;> simp [coeff_X]

/-- First-order gauge variation formula in `PowerSeries A`: for `U = formalExp (X * C g)` and any
`γ, g, a : A`, `D : TauCeti.derivationLieAlgebra R A`, the order-`X¹` term of
`U * C a * U⁻¹ + C γ * (U * D(U⁻¹))` equals `(g * a - a * g) - γ * D g`. -/
theorem coeff_one_gaugeTransform_formalExp [Algebra ℚ A]
    (D : TauCeti.derivationLieAlgebra R A) (γ g a : A) :
    coeff 1 (formalExp (X * C g) * C a * formalExp (-(X * C g)) +
      C γ * (formalExp (X * C g) *
        (mapDerivation D : Module.End R (PowerSeries A)) (formalExp (-(X * C g))))) =
      (g * a - a * g) - γ * (D : Module.End R A) g := by
  have ha1 : antidiagonal 1 = {(1, 0), (0, 1)} := by decide
  have hu0 : coeff 0 (formalExp (X * C g)) = 1 := by
    rw [coeff_zero_eq_constantCoeff, constantCoeff_formalExp]
  have hv0 : coeff 0 (formalExp (-(X * C g))) = 1 := by
    rw [coeff_zero_eq_constantCoeff, constantCoeff_formalExp]
  have h1 : coeff 1 (formalExp (X * C g)) = g := by
    rw [coeff_one_formalExp, coeff_mul, ha1, Finset.sum_pair (by decide)]
    simp [coeff_X, coeff_C]
  have h1n : coeff 1 (formalExp (-(X * C g))) = -g := by
    rw [coeff_one_formalExp, map_neg, coeff_mul, ha1, Finset.sum_pair (by decide)]
    simp [coeff_X, coeff_C]
  have hc1 : coeff 1 (formalExp (X * C g) * C a * formalExp (-(X * C g))) = g * a - a * g := by
    have hca0 : coeff 0 (C a : PowerSeries A) = a := by simp
    have hca1 : coeff 1 (C a : PowerSeries A) = 0 := by simp
    have hua0 : coeff 0 (formalExp (X * C g) * C a) = a := by
      rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_formalExp, constantCoeff_C, one_mul]
    have hua1 : coeff 1 (formalExp (X * C g) * C a) = g * a := by
      rw [coeff_mul, ha1, Finset.sum_pair (by decide)]
      dsimp only
      rw [h1, hca0, hu0, hca1, mul_zero, add_zero]
    rw [coeff_mul, ha1, Finset.sum_pair (by decide)]
    dsimp only
    rw [hua1, hv0, hua0, h1n, mul_one, mul_neg, sub_eq_add_neg]
  have hd0 : coeff 0 ((mapDerivation D : Module.End R (PowerSeries A))
      (formalExp (-(X * C g)))) = 0 := by
    rw [coeff_mapDerivation, coeff_zero_eq_constantCoeff, constantCoeff_formalExp,
      TauCeti.derivationLieAlgebra.apply_one_eq_zero]
  have hd1 : coeff 1 ((mapDerivation D : Module.End R (PowerSeries A))
      (formalExp (-(X * C g)))) = -((D : Module.End R A) g) := by
    rw [coeff_mapDerivation, h1n, map_neg]
  have h2 : coeff 1 (formalExp (X * C g) *
      (mapDerivation D : Module.End R (PowerSeries A)) (formalExp (-(X * C g)))) =
      -((D : Module.End R A) g) := by
    rw [coeff_mul, ha1, Finset.sum_pair (by decide)]
    dsimp only
    rw [hd0, mul_zero, zero_add, hu0, one_mul, hd1]
  rw [map_add, hc1, coeff_C_mul, h2, mul_neg, sub_eq_add_neg]
  abel

end GaugeVariation

end PowerSeries

namespace FormalStarSeries

section StarExp

variable {R P : Type*} [CommRing R] [Algebra ℚ R] [CommRing P] [Algebra R P]
  {c : ℕ → P →ₗ[R] P →ₗ[R] P} [Fact (LinearMap.IsStarProductCoeffs c)]

omit [Algebra ℚ R] in
private theorem coeff_pow_eq_zero_of_lt {f : FormalStarSeries c} (hf : f.coeff 0 = 0) :
    ∀ {k n : ℕ}, n < k → (f ^ k).coeff n = 0
  | 0, _, hnk => (Nat.not_lt_zero _ hnk).elim
  | k + 1, n, hnk => by
    rw [pow_succ', coeff_mul]
    refine Finset.sum_eq_zero fun ij hij ↦ Finset.sum_eq_zero fun rs hrs ↦ ?_
    rw [mem_antidiagonal] at hij hrs
    by_cases h0 : rs.1 = 0
    · rw [h0, hf, map_zero, LinearMap.zero_apply]
    · rw [coeff_pow_eq_zero_of_lt hf (k := k) (n := rs.2) (by omega), map_zero]

omit [Algebra ℚ R] in
private theorem coeff_nsmul_star (n m : ℕ) (f : FormalStarSeries c) :
    (m • f).coeff n = m • f.coeff n := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul, succ_nsmul, coeff_add, ih]

/-- Formal star exponential `exp_⋆(f) = ∑_{k ≥ 0} (k!)⁻¹ f^{*k}` in `FormalStarSeries c`.
Whenever `f.coeff 0 = 0`, the series matches the finite sum up to order `n` in coefficient `n`. -/
noncomputable def starExp (f : FormalStarSeries c) : FormalStarSeries c :=
  ⟨PowerSeries.mk fun n ↦
    ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R (k ! : ℚ)⁻¹ • (f ^ k).coeff n⟩

theorem starExp_def (f : FormalStarSeries c) :
    starExp f = ⟨PowerSeries.mk fun n ↦
      ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R (k ! : ℚ)⁻¹ • (f ^ k).coeff n⟩ :=
  (rfl)

@[grind =]
theorem coeff_starExp (f : FormalStarSeries c) (n : ℕ) :
    (starExp f).coeff n =
      ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R (k ! : ℚ)⁻¹ • (f ^ k).coeff n :=
  (coeff_mk n _).trans (PowerSeries.coeff_mk n _)

/-- Truncated sum formula for `(starExp f).coeff n` up to any bound `m ≥ n` when
`f.coeff 0 = 0`. -/
theorem coeff_starExp_of_le {f : FormalStarSeries c} (hf : f.coeff 0 = 0)
    {n m : ℕ} (hm : n ≤ m) :
    (starExp f).coeff n =
      ∑ k ∈ Finset.range (m + 1), algebraMap ℚ R (k ! : ℚ)⁻¹ • (f ^ k).coeff n := by
  rw [coeff_starExp]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
  have hlt : n < k := by
    rw [Finset.mem_range, not_lt] at hk
    exact hk
  rw [coeff_pow_eq_zero_of_lt hf hlt, smul_zero]

@[simp, grind =]
theorem coeff_zero_starExp (f : FormalStarSeries c) : (starExp f).coeff 0 = 1 := by
  rw [coeff_starExp, Finset.range_one, Finset.sum_singleton]
  simp

@[simp, grind =]
theorem coeff_one_starExp (f : FormalStarSeries c) :
    (starExp f).coeff 1 = f.coeff 1 := by
  rw [coeff_starExp]
  have h2 : Finset.range 2 = {0, 1} := by decide
  rw [h2, Finset.sum_pair (by decide)]
  simp

@[simp]
theorem starExp_zero : starExp (0 : FormalStarSeries c) = 1 := by
  refine ext_coeff fun n ↦ ?_
  rcases n with _ | n
  · rw [coeff_zero_starExp, coeff_zero_one]
  · rw [coeff_starExp, coeff_succ_one]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases k with _ | k <;> simp

@[simp]
theorem coeff_starExp_formalParam (n : ℕ) :
    (starExp (formalParam c)).coeff n = algebraMap ℚ R (n ! : ℚ)⁻¹ • (1 : P) := by
  rw [coeff_starExp]
  have hpow : ∀ k : ℕ, (formalParam c ^ k).coeff n = if n = k then 1 else 0 := fun k ↦ by
    have hts : (formalParam c ^ k).toPowerSeries = (PowerSeries.X : PowerSeries P) ^ k := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', formalParam_mul_eq, ih, pow_succ']
    rw [coeff_def, hts, PowerSeries.coeff_X_pow]
  simp_rw [hpow]
  rw [Finset.sum_eq_single n]
  · simp
  · intro k _ hkn
    simp [hkn.symm]
  · exact fun hn ↦ (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

@[simp]
theorem starExp_formalParam [Algebra ℚ P] [IsScalarTower ℚ R P] :
    starExp (formalParam c) = ⟨PowerSeries.exp P⟩ := by
  refine ext_coeff fun n ↦ ?_
  rw [coeff_starExp_formalParam, coeff_mk, PowerSeries.coeff_exp, one_div,
    Algebra.smul_def, mul_one, ← IsScalarTower.algebraMap_apply ℚ R P]

/-- Multiplicative law `starExp f * starExp g = starExp (f + g)` for star-commuting formal
exponents with vanishing zeroth term in `FormalStarSeries c`. -/
theorem starExp_add_of_commute {f g : FormalStarSeries c}
    (hf : f.coeff 0 = 0) (hg : g.coeff 0 = 0) (hfg : Commute f g) :
    starExp f * starExp g = starExp (f + g) := by
  refine ext_coeff fun n ↦ ?_
  rw [coeff_mul, coeff_starExp]
  have hL :
      (∑ d ∈ antidiagonal n, ∑ ab ∈ antidiagonal d.2,
        c d.1 ((starExp f).coeff ab.1) ((starExp g).coeff ab.2)) =
        ∑ ij ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
          (algebraMap ℚ R (ij.1 ! : ℚ)⁻¹ * algebraMap ℚ R (ij.2 ! : ℚ)⁻¹) •
            (f ^ ij.1 * g ^ ij.2).coeff n := by
    have hext : ∀ d ∈ antidiagonal n,
        (∑ ab ∈ antidiagonal d.2, c d.1 ((starExp f).coeff ab.1) ((starExp g).coeff ab.2)) =
          ∑ ab ∈ antidiagonal d.2,
            ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
              (algebraMap ℚ R (i ! : ℚ)⁻¹ * algebraMap ℚ R (j ! : ℚ)⁻¹) •
                c d.1 ((f ^ i).coeff ab.1) ((g ^ j).coeff ab.2) := by
      intro d hd
      rw [mem_antidiagonal] at hd
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      rw [mem_antidiagonal] at hab
      rw [coeff_starExp_of_le hf (m := n) (by omega),
        coeff_starExp_of_le hg (m := n) (by omega)]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm]
    rw [Finset.sum_congr rfl hext]
    simp_rw [Finset.sum_sigma']
    have hswap :
        (∑ x ∈ (antidiagonal n).sigma fun d ↦ (antidiagonal d.2).sigma fun _ ↦
            (Finset.range (n + 1)).sigma fun _ ↦ Finset.range (n + 1),
          (algebraMap ℚ R (x.2.2.1 ! : ℚ)⁻¹ * algebraMap ℚ R (x.2.2.2 ! : ℚ)⁻¹) •
            c x.1.1 ((f ^ x.2.2.1).coeff x.2.1.1) ((g ^ x.2.2.2).coeff x.2.1.2)) =
        ∑ y ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).sigma fun _ ↦
            (antidiagonal n).sigma fun d ↦ antidiagonal d.2,
          (algebraMap ℚ R (y.1.1 ! : ℚ)⁻¹ * algebraMap ℚ R (y.1.2 ! : ℚ)⁻¹) •
            c y.2.1.1 ((f ^ y.1.1).coeff y.2.2.1) ((g ^ y.1.2).coeff y.2.2.2) :=
      Finset.sum_nbij'
        (fun x ↦ ⟨(x.2.2.1, x.2.2.2), ⟨x.1, x.2.1⟩⟩)
        (fun y ↦ ⟨y.2.1, ⟨y.2.2, ⟨y.1.1, y.1.2⟩⟩⟩)
        (fun x hx ↦ by
          simp only [Finset.mem_sigma, mem_antidiagonal, Finset.mem_product,
            Finset.mem_range] at hx ⊢
          exact ⟨⟨hx.2.2.1, hx.2.2.2⟩, ⟨hx.1, hx.2.1⟩⟩)
        (fun y hy ↦ by
          simp only [Finset.mem_sigma, mem_antidiagonal, Finset.mem_product,
            Finset.mem_range] at hy ⊢
          exact ⟨hy.2.1, ⟨hy.2.2, ⟨hy.1.1, hy.1.2⟩⟩⟩)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
    rw [hswap, Finset.sum_sigma (Finset.range (n + 1) ×ˢ Finset.range (n + 1)) _]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [Finset.sum_sigma (antidiagonal n) (fun d ↦ antidiagonal d.2),
      coeff_mul, smul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [smul_sum]
  rw [hL]
  have hvan : ∀ ij ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
      ij.1 + ij.2 ∉ Finset.range (n + 1) →
        (algebraMap ℚ R (ij.1 ! : ℚ)⁻¹ * algebraMap ℚ R (ij.2 ! : ℚ)⁻¹) •
          (f ^ ij.1 * g ^ ij.2).coeff n = 0 := by
    intro ⟨i, j⟩ _ hk
    rw [Finset.mem_range, not_lt] at hk
    have hmul0 : (f ^ i * g ^ j).coeff n = 0 := by
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun d hd ↦ Finset.sum_eq_zero fun ab hab ↦ ?_
      rw [mem_antidiagonal] at hd hab
      by_cases h1 : ab.1 < i
      · rw [coeff_pow_eq_zero_of_lt hf h1, map_zero, LinearMap.zero_apply]
      · rw [coeff_pow_eq_zero_of_lt hg (k := j) (n := ab.2) (by omega), map_zero]
    rw [hmul0, smul_zero]
  have hsplit :
      (∑ ij ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
        (algebraMap ℚ R (ij.1 ! : ℚ)⁻¹ * algebraMap ℚ R (ij.2 ! : ℚ)⁻¹) •
          (f ^ ij.1 * g ^ ij.2).coeff n) =
      ∑ k ∈ Finset.range (n + 1), ∑ ij ∈ antidiagonal k,
        (algebraMap ℚ R (ij.1 ! : ℚ)⁻¹ * algebraMap ℚ R (ij.2 ! : ℚ)⁻¹) •
          (f ^ ij.1 * g ^ ij.2).coeff n := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun ij : ℕ × ℕ ↦ ij.1 + ij.2 < n + 1)
        (Finset.range (n + 1) ×ˢ Finset.range (n + 1)))]
    · rw [Finset.sum_sigma']
      refine Finset.sum_nbij'
        (fun ij ↦ ⟨ij.1 + ij.2, ij⟩)
        (fun x ↦ x.2)
        (fun ⟨i, j⟩ hij ↦ by
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_sigma, mem_antidiagonal] at hij ⊢
          exact ⟨hij.2, trivial⟩)
        (fun ⟨k, ⟨i, j⟩⟩ hx ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range, mem_antidiagonal,
            Finset.mem_filter, Finset.mem_product] at hx ⊢
          refine ⟨⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ ↦ rfl)
        (fun ⟨k, ⟨i, j⟩⟩ hx ↦ by
          simp only [Finset.mem_sigma, mem_antidiagonal] at hx
          exact Sigma.ext hx.2 (heq_of_eq rfl))
        (fun _ _ ↦ rfl)
    · intro ij hij hnot
      refine hvan ij hij ?_
      rw [Finset.mem_filter] at hnot
      rw [Finset.mem_range]
      exact fun hlt ↦ hnot ⟨hij, hlt⟩
  rw [hsplit]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsum : ∀ (s : Finset (ℕ × ℕ)) (t : ℕ × ℕ → FormalStarSeries c),
      (∑ x ∈ s, t x).coeff n = ∑ x ∈ s, (t x).coeff n := fun s t ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]
  rw [hfg.add_pow' k, hsum (antidiagonal k) _, smul_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [mem_antidiagonal] at hij
  subst k
  have hfac : ((ij.1 + ij.2).choose ij.1 * ij.1 ! * ij.2 ! : ℚ) = ((ij.1 + ij.2)! : ℚ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right ij.1 ij.2)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  have hpos : ((ij.1 + ij.2).choose ij.1 : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right ij.1 ij.2)).ne'
  have hinv : ((ij.1 + ij.2)! : ℚ)⁻¹ * ((ij.1 + ij.2).choose ij.1 : ℚ) =
      (ij.1 ! : ℚ)⁻¹ * (ij.2 ! : ℚ)⁻¹ := by
    rw [← hfac]
    field_simp
  rw [coeff_nsmul_star, ← Nat.cast_smul_eq_nsmul R, smul_smul,
    ← map_natCast (algebraMap ℚ R)]
  congr 1
  rw [← map_mul (algebraMap ℚ R), ← map_mul (algebraMap ℚ R), hinv]

theorem starExp_mul_neg {f : FormalStarSeries c} (hf : f.coeff 0 = 0) :
    starExp f * starExp (-f) = 1 := by
  have hneg : (-f).coeff 0 = 0 := by rw [coeff_neg, hf, neg_zero]
  rw [starExp_add_of_commute hf hneg (Commute.neg_right rfl), add_neg_cancel, starExp_zero]

theorem starExp_neg_mul {f : FormalStarSeries c} (hf : f.coeff 0 = 0) :
    starExp (-f) * starExp f = 1 := by
  have hneg : (-f).coeff 0 = 0 := by rw [coeff_neg, hf, neg_zero]
  rw [starExp_add_of_commute hneg hf (Commute.neg_left rfl), neg_add_cancel, starExp_zero]

/-- `starExp f` is a unit in `FormalStarSeries c`, with two-sided inverse `starExp (-f)` when
`f.coeff 0 = 0`. -/
theorem isUnit_starExp {f : FormalStarSeries c} (hf : f.coeff 0 = 0) : IsUnit (starExp f) :=
  ⟨⟨starExp f, starExp (-f), starExp_mul_neg hf, starExp_neg_mul hf⟩, rfl⟩

end StarExp

section StarExpWitness

open LinearMap MvPolynomial

/-- When `α ≠ β`, the star exponentials of `ħ X₀` and `ħ X₁` in
`FormalStarSeries (expBidiffCoeffs (pderiv 0) (pderiv 1) α β)` do not commute, separating `starExp`
from commutative power-series exponentials. -/
theorem starExp_mvPolynomial_nonComm {R : Type*} [CommRing R] [Algebra ℚ R]
    {α β : R} (hαβ : α ≠ β) :
    let c := expBidiffCoeffs (pderiv (R := R) (0 : Fin 2)) (pderiv 1) α β
    let f := formalParam c * constLinear c (X 0)
    let g := formalParam c * constLinear c (X 1)
    starExp f * starExp g ≠ starExp g * starExp f := by
  intro c f g hcomm
  have hf1 : f.coeff 1 = X 0 := by rw [coeff_succ_formalParam_mul, coeff_zero_constLinear]
  have hg1 : g.coeff 1 = X 1 := by rw [coeff_succ_formalParam_mul, coeff_zero_constLinear]
  have hcomm3 := congrArg (coeff 3) hcomm
  have ha3 : antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  have ha2 : antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have ha1 : antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have ha0 : antidiagonal 0 = {(0, 0)} := by decide
  have hmul3 : ∀ u v : FormalStarSeries c,
      (starExp u * starExp v).coeff 3 =
        (starExp u).coeff 0 * (starExp v).coeff 3 +
          (starExp u).coeff 1 * (starExp v).coeff 2 +
          (starExp u).coeff 2 * (starExp v).coeff 1 +
          (starExp u).coeff 3 * (starExp v).coeff 0 +
          c 1 (u.coeff 1) (v.coeff 1) := by
    intro u v
    have hc0 : LinearMap.IsStarProductCoeffs c := Fact.out
    rw [coeff_mul, ha3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only
    rw [ha3, ha2, ha1, ha0]
    repeat rw [Finset.sum_insert (by decide)]
    repeat rw [Finset.sum_singleton]
    dsimp only
    simp only [coeff_zero_starExp, coeff_one_starExp, hc0.coeff_zero_apply,
      hc0.one_left_succ, hc0.one_right_succ]
    ring
  rw [hmul3 f g, hmul3 g f, coeff_zero_starExp, coeff_zero_starExp,
    coeff_one_starExp, coeff_one_starExp, hf1, hg1] at hcomm3
  have hsub : c 1 (X 0) (X 1) - c 1 (X 1) (X 0) = 0 := by
    have hpt : (starExp f).coeff 0 * (starExp g).coeff 3 + X 0 * (starExp g).coeff 2 +
        (starExp f).coeff 2 * X 1 + (starExp f).coeff 3 * (starExp g).coeff 0 =
        (starExp g).coeff 0 * (starExp f).coeff 3 + X 1 * (starExp f).coeff 2 +
        (starExp g).coeff 2 * X 0 + (starExp g).coeff 3 * (starExp f).coeff 0 := by
      simp only [coeff_zero_starExp, one_mul, mul_one]
      ring
    linear_combination hcomm3 - hpt
  rw [← starPoissonBracket_apply, starPoissonBracket_expBidiffCoeffs_mvPolynomial] at hsub
  exact hαβ (sub_eq_zero.mp (MvPolynomial.C_injective (R := R) (σ := Fin 2)
    (hsub.trans (map_zero C).symm)))

end StarExpWitness

end FormalStarSeries
