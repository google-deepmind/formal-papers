module

public import TauCeti.RingTheory.PowerSeries.Binomial
public import PaperLib.RingTheory.MvPowerSeries.ExpLog
public import Mathlib.RingTheory.PowerSeries.Binomial

import TauCeti.RingTheory.MvPowerSeries.Basic

/-!
# Characteristic-Free Multivariate Binomial Power Series and Discrete Infinite Summability

This module develops the characteristic-free formal binomial power series `(1 + f) ^ r` for
multivariate formal power series `f : MvPowerSeries σ A` over an `R`-algebra `A`, where `R` is a
commutative binomial ring (`BinomialRing R`, in particular `R = ℤ` for any commutative ring `A`
with zero `ℚ`-algebra requirement), together with its canonical principal unit lift, `zpow`
characterization, algebraic coefficient formulas, naturality, agreement with `formalBinom` over
`ℚ`-algebras, and infinite series / double-series convergence in `WithPiTopology`:

1. **Characteristic-free formal binomial series (`MvPowerSeries.binomialPow`)**: defined over any
   commutative binomial ring `R`, commutative `R`-algebra `A`, and arbitrary variable index set `σ`
   by substituting `f` into `PowerSeries.binomialSeries A r`. Satisfies the addition-to-product law
   `binomialPow (r + s) f = binomialPow r f * binomialPow s f`, natural-power law
   `binomialPow (n : R) f = (1 + f) ^ n`, explicit coefficient expansions (`coeff_binomialPow`,
   `coeff_binomialPow_eq_sum_range`), formal substitution and homomorphism naturality
   (`subst_binomialPow`, `map_binomialPow`, `map_int_binomialPow`), and exact agreement
   `binomialPow r f = formalBinom (algebraMap R A r) f` over commutative `ℚ`-algebras (with
   same-ring corollary `binomialPow_eq_formalBinom_self`).
2. **Canonical principal unit lift and integer-power bridge (`MvPowerSeries.binomialUnit`,
   `MvPowerSeries.coe_zpow_eq_binomialPow`)**: for `constantCoeff f = 0`, `binomialPow r f` and
   `binomialPow (-r) f` assemble into an explicit principal unit `binomialUnit r hf`, and every
   unit `u : (MvPowerSeries σ A)ˣ` with `(u : MvPowerSeries σ A) = 1 + f` satisfies
   `((u ^ m : (MvPowerSeries σ A)ˣ) : MvPowerSeries σ A) = binomialPow m f` for all `m : ℤ`.
3. **Discrete `WithPiTopology` infinite series and double-series summability
   (`MvPowerSeries.WithPiTopology.hasSum_binomialPow`,
   `MvPowerSeries.WithPiTopology.tsum_binomialPow`,
   `MvPowerSeries.WithPiTopology.summable_iff_finite_support_coeff`,
   `MvPowerSeries.WithPiTopology.hasSum_iff_finsum_coeff`,
   `MvPowerSeries.WithPiTopology.hasSum_sigma_of_finite_coeff_support`,
   `MvPowerSeries.WithPiTopology.hasSum_prod_of_summable`)**: topological series expansion
   `∑' m : ℕ, Ring.choose r m • f ^ m = binomialPow r f` for `constantCoeff f = 0`, finite-support
   characterization of `Summable` and `HasSum` over discrete cancellative coefficient semirings
   (in particular over any discrete ring, such as `ℤ` or `ℕ`), and Fubini reassembly of sigma- and
   product-indexed double series under coefficientwise finite support.
4. **Concrete `ℤ`-coefficient witnesses**: non-polynomiality of `binomialPow (-1 : ℤ) (X 0)` in
   `MvPowerSeries (Fin 2) ℤ`, inverse relation for `1 + X 0 + X 1`, and explicit degree-`3`
   negative-binomial coefficient computation `-12`.

## Main declarations

* `MvPowerSeries.binomialPow`: characteristic-free formal binomial power series `(1 + f) ^ r` in
  `MvPowerSeries σ A`.
* `MvPowerSeries.binomialPow_add_of_isNilpotent`, `MvPowerSeries.binomialPow_add`,
  `MvPowerSeries.binomialPow_natCast_of_isNilpotent`, `MvPowerSeries.binomialPow_natCast`:
  exponent-addition and natural-number power laws for `binomialPow`.
* `MvPowerSeries.binomialUnit`, `MvPowerSeries.coe_zpow_eq_binomialPow`: canonical lift of
  `binomialPow r f` to `(MvPowerSeries σ A)ˣ` (lying in `principalUnitSubgroup σ A`) and
  identification of unit integer powers `(1 + f) ^ m` (`m : ℤ`) with `binomialPow m f`.
* `MvPowerSeries.coeff_binomialPow`, `MvPowerSeries.coeff_binomialPow_eq_sum_range`,
  `MvPowerSeries.subst_binomialPow`, `MvPowerSeries.map_binomialPow`,
  `MvPowerSeries.map_int_binomialPow`, `MvPowerSeries.binomialPow_eq_formalBinom`,
  `MvPowerSeries.binomialPow_eq_formalBinom_self`: coefficient formulas, substitution and
  ring-homomorphism naturality, and compatibility with `formalBinom`.
* `MvPowerSeries.WithPiTopology.summable_iff_finite_support_coeff`,
  `MvPowerSeries.WithPiTopology.hasSum_iff_finsum_coeff`,
  `MvPowerSeries.WithPiTopology.hasSum_binomialPow`,
  `MvPowerSeries.WithPiTopology.tsum_binomialPow`,
  `MvPowerSeries.WithPiTopology.hasSum_sigma_of_finite_coeff_support`,
  `MvPowerSeries.WithPiTopology.hasSum_prod_of_summable`: discrete `WithPiTopology` summability
  criteria, infinite binomial series expansion, and double-series flattening theorems.
* `MvPowerSeries.binomialPow_neg_one_X0_add_X1_mul`,
  `MvPowerSeries.coeff_binomialPow_neg_two_X0_add_X1`,
  `MvPowerSeries.binomialPow_neg_one_X0_notMem_range_coe`: concrete `ℤ`-coefficient witnesses on
  `MvPowerSeries (Fin 2) ℤ`.

## References

* Feiyang Lin, Gregg Musiker, Tomoki Nakanishi, *Two Formulas for $F$-Polynomials*,
  arXiv:2112.11839 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MvPowerSeries

/-! ### Characteristic-Free Formal Binomial Power Series -/

section BinomialPow

variable {σ τ R A B : Type*} [CommRing R] [BinomialRing R] [CommRing A] [Algebra R A]
  [CommRing B] [Algebra R B]

/-- The characteristic-free multivariate formal binomial power series `(1 + f) ^ r`, defined for
an exponent `r : R` in a commutative binomial ring `R` and a series `f : MvPowerSeries σ A` over a
commutative `R`-algebra `A` by substituting `f` into `PowerSeries.binomialSeries A r`. Because `ℤ`
is a `BinomialRing` and every commutative ring is a `ℤ`-algebra, `binomialPow (m : ℤ) f` applies
over any commutative ring `A` without `ℚ`-algebra denominators. -/
def binomialPow (r : R) (f : MvPowerSeries σ A) : MvPowerSeries σ A :=
  (PowerSeries.binomialSeries A r).subst f

/-- Explicit formula for `MvPowerSeries.binomialPow` in terms of `PowerSeries.binomialSeries`. -/
theorem binomialPow_def (r : R) (f : MvPowerSeries σ A) :
    binomialPow r f = (PowerSeries.binomialSeries A r).subst f :=
  (rfl)

/-- If `constantCoeff f = 0`, then `constantCoeff (binomialPow r f) = 1`. -/
@[simp, grind =]
theorem constantCoeff_binomialPow {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) (r : R) :
    constantCoeff (binomialPow r f) = 1 := by
  rw [binomialPow_def, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hf,
    PowerSeries.binomialSeries_constantCoeff, map_one]

/-- At exponent `0 : R`, `binomialPow (0 : R) f = 1` whenever `constantCoeff f` is nilpotent. -/
theorem binomialPow_zero_left_of_isNilpotent {f : MvPowerSeries σ A}
    (hf : IsNilpotent (constantCoeff f)) :
    binomialPow (0 : R) f = 1 := by
  rw [binomialPow_def, PowerSeries.binomialSeries_zero, ← PowerSeries.coe_substAlgHom hf, map_one]

/-- At exponent `0 : R`, `binomialPow (0 : R) f = 1` whenever `constantCoeff f = 0`. -/
@[simp]
theorem binomialPow_zero_left {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    binomialPow (0 : R) f = 1 :=
  binomialPow_zero_left_of_isNilpotent (hf ▸ IsNilpotent.zero)

/-- Evaluating `binomialPow r` at `0 : MvPowerSeries σ A` yields `1`. -/
@[simp, grind =]
theorem binomialPow_zero_right (r : R) :
    binomialPow r (0 : MvPowerSeries σ A) = 1 := by
  rw [binomialPow_def, PowerSeries.subst_zero_eq_C_constantCoeff,
    PowerSeries.binomialSeries_constantCoeff, map_one, map_one]

/-- At exponent `1 : R`, `binomialPow (1 : R) f = 1 + f` whenever `constantCoeff f` is nilpotent. -/
theorem binomialPow_one_left_of_isNilpotent {f : MvPowerSeries σ A}
    (hf : IsNilpotent (constantCoeff f)) :
    binomialPow (1 : R) f = 1 + f := by
  rw [binomialPow_def, PowerSeries.binomialSeries_one, PowerSeries.subst_add hf,
    PowerSeries.subst_X hf, ← PowerSeries.coe_substAlgHom hf, map_one]

/-- At exponent `1 : R`, `binomialPow (1 : R) f = 1 + f` whenever `constantCoeff f = 0`. -/
@[simp]
theorem binomialPow_one_left {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    binomialPow (1 : R) f = 1 + f :=
  binomialPow_one_left_of_isNilpotent (hf ▸ IsNilpotent.zero)

/-- Exponent-addition law `binomialPow (r + s) f = binomialPow r f * binomialPow s f` whenever
`constantCoeff f` is nilpotent. -/
theorem binomialPow_add_of_isNilpotent (r s : R) {f : MvPowerSeries σ A}
    (hf : IsNilpotent (constantCoeff f)) :
    binomialPow (r + s) f = binomialPow r f * binomialPow s f := by
  rw [binomialPow_def, PowerSeries.binomialSeries_add, PowerSeries.subst_mul hf,
    ← binomialPow_def, ← binomialPow_def]

/-- Exponent-addition law `binomialPow (r + s) f = binomialPow r f * binomialPow s f` for
constant-free series `constantCoeff f = 0`. -/
theorem binomialPow_add (r s : R) {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    binomialPow (r + s) f = binomialPow r f * binomialPow s f :=
  binomialPow_add_of_isNilpotent r s (hf ▸ IsNilpotent.zero)

/-- Left-inverse relation `binomialPow (-r) f * binomialPow r f = 1` whenever `constantCoeff f` is
nilpotent. -/
theorem binomialPow_neg_mul_self_of_isNilpotent (r : R) {f : MvPowerSeries σ A}
    (hf : IsNilpotent (constantCoeff f)) :
    binomialPow (-r) f * binomialPow r f = 1 := by
  rw [← binomialPow_add_of_isNilpotent (-r) r hf, neg_add_cancel,
    binomialPow_zero_left_of_isNilpotent hf]

/-- Right-inverse relation `binomialPow r f * binomialPow (-r) f = 1` whenever `constantCoeff f` is
nilpotent. -/
theorem binomialPow_mul_neg_self_of_isNilpotent (r : R) {f : MvPowerSeries σ A}
    (hf : IsNilpotent (constantCoeff f)) :
    binomialPow r f * binomialPow (-r) f = 1 := by
  rw [mul_comm, binomialPow_neg_mul_self_of_isNilpotent r hf]

/-- Left-inverse relation `binomialPow (-r) f * binomialPow r f = 1` for constant-free series
`constantCoeff f = 0`. -/
theorem binomialPow_neg_mul_self (r : R) {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    binomialPow (-r) f * binomialPow r f = 1 :=
  binomialPow_neg_mul_self_of_isNilpotent r (hf ▸ IsNilpotent.zero)

/-- Right-inverse relation `binomialPow r f * binomialPow (-r) f = 1` for constant-free series
`constantCoeff f = 0`. -/
theorem binomialPow_mul_neg_self (r : R) {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    binomialPow r f * binomialPow (-r) f = 1 :=
  binomialPow_mul_neg_self_of_isNilpotent r (hf ▸ IsNilpotent.zero)

/-- If `constantCoeff f` is nilpotent, then `binomialPow r f` is a unit in `MvPowerSeries σ A`. -/
theorem isUnit_binomialPow_of_isNilpotent (r : R) {f : MvPowerSeries σ A}
    (hf : IsNilpotent (constantCoeff f)) :
    IsUnit (binomialPow r f) :=
  .of_mul_eq_one (binomialPow (-r) f) (binomialPow_mul_neg_self_of_isNilpotent r hf)

/-- If `constantCoeff f = 0`, then `binomialPow r f` is a unit in `MvPowerSeries σ A`. -/
theorem isUnit_binomialPow (r : R) {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    IsUnit (binomialPow r f) :=
  isUnit_binomialPow_of_isNilpotent r (hf ▸ IsNilpotent.zero)

/-- On natural-number exponents `n : ℕ`, `binomialPow (n : R) f = (1 + f) ^ n` whenever
`constantCoeff f` is nilpotent. -/
theorem binomialPow_natCast_of_isNilpotent (n : ℕ) {f : MvPowerSeries σ A}
    (hf : IsNilpotent (constantCoeff f)) :
    binomialPow (n : R) f = (1 + f) ^ n := by
  rw [binomialPow_def, PowerSeries.binomialSeries_nat, PowerSeries.subst_pow hf,
    PowerSeries.subst_add hf, PowerSeries.subst_X hf, ← PowerSeries.coe_substAlgHom hf, map_one]

/-- On natural-number exponents `n : ℕ`, `binomialPow (n : R) f = (1 + f) ^ n` when
`constantCoeff f = 0`. -/
@[simp]
theorem binomialPow_natCast (n : ℕ) {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    binomialPow (n : R) f = (1 + f) ^ n :=
  binomialPow_natCast_of_isNilpotent n (hf ▸ IsNilpotent.zero)

/-! ### Canonical Principal Unit Lift and `zpow` Characterization -/

/-- The canonical lift of `binomialPow r f` (for `constantCoeff f = 0`) to the group of units
`(MvPowerSeries σ A)ˣ`, with explicit inverse `binomialPow (-r) f`. -/
def binomialUnit (r : R) {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    (MvPowerSeries σ A)ˣ where
  val := binomialPow r f
  inv := binomialPow (-r) f
  val_inv := binomialPow_mul_neg_self r hf
  inv_val := binomialPow_neg_mul_self r hf

/-- The underlying power series of `binomialUnit r hf` is `binomialPow r f`. -/
@[simp, grind =]
theorem binomialUnit_val (r : R) {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    ((binomialUnit r hf : (MvPowerSeries σ A)ˣ) : MvPowerSeries σ A) = binomialPow r f :=
  (rfl)

/-- The inverse of `binomialUnit r hf` in `(MvPowerSeries σ A)ˣ` is `binomialUnit (-r) hf`. -/
@[simp, grind =]
theorem binomialUnit_inv (r : R) {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    (binomialUnit r hf)⁻¹ = binomialUnit (-r) hf :=
  Units.ext rfl

/-- For any `r : R` and `hf : constantCoeff f = 0`, `binomialUnit r hf` belongs to the subgroup
`principalUnitSubgroup σ A` of principal units. -/
theorem mem_principalUnitSubgroup_binomialUnit (r : R) {f : MvPowerSeries σ A}
    (hf : constantCoeff f = 0) :
    binomialUnit r hf ∈ principalUnitSubgroup σ A := by
  rw [mem_principalUnitSubgroup_iff, binomialUnit_val, constantCoeff_binomialPow hf]

/-- At `r = 0`, `binomialUnit (0 : R) hf` is the identity unit `1`. -/
@[simp]
theorem binomialUnit_zero {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    binomialUnit (0 : R) hf = 1 :=
  Units.ext (binomialPow_zero_left hf)

/-- At `r = 1`, the underlying power series of `binomialUnit (1 : R) hf` is `1 + f`. -/
theorem binomialUnit_one {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    ((binomialUnit (1 : R) hf : (MvPowerSeries σ A)ˣ) : MvPowerSeries σ A) = 1 + f := by
  rw [binomialUnit_val, binomialPow_one_left hf]

/-- `binomialUnit` converts addition in the binomial ring `R` into unit multiplication:
`binomialUnit (r + s) hf = binomialUnit r hf * binomialUnit s hf`. -/
theorem binomialUnit_add (r s : R) {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    binomialUnit (r + s) hf = binomialUnit r hf * binomialUnit s hf :=
  Units.ext (binomialPow_add r s hf)

/-- **Integer-power characterization (`zpow` bridge)**: if `u : (MvPowerSeries σ A)ˣ` is any unit
satisfying `(u : MvPowerSeries σ A) = 1 + f` with `constantCoeff f = 0`, then for every `m : ℤ`,
the `m`-th integer power `u ^ m` has underlying power series `binomialPow m f`. -/
theorem coe_zpow_eq_binomialPow {u : (MvPowerSeries σ A)ˣ} {f : MvPowerSeries σ A}
    (hf : constantCoeff f = 0) (hu : (u : MvPowerSeries σ A) = 1 + f) (m : ℤ) :
    ((u ^ m : (MvPowerSeries σ A)ˣ) : MvPowerSeries σ A) = binomialPow m f := by
  have hu_eq : u = binomialUnit (1 : ℤ) hf :=
    Units.ext (hu.trans (binomialUnit_one (R := ℤ) hf).symm)
  let Φ : Multiplicative ℤ →* (MvPowerSeries σ A)ˣ :=
    { toFun := fun x ↦ binomialUnit x.toAdd hf
      map_one' := binomialUnit_zero hf
      map_mul' := fun x y ↦ binomialUnit_add x.toAdd y.toAdd hf }
  have hpow : (Multiplicative.ofAdd (1 : ℤ)) ^ m = Multiplicative.ofAdd m := by
    rw [← ofAdd_zsmul]
    simp
  have hΦ : Φ (.ofAdd m) = (Φ (.ofAdd 1)) ^ m := by
    rw [← map_zpow, hpow]
  rw [hu_eq]
  change ((Φ (.ofAdd 1) ^ m : (MvPowerSeries σ A)ˣ) : MvPowerSeries σ A) =
    (Φ (.ofAdd m) : MvPowerSeries σ A)
  rw [hΦ]

/-! ### Algebraic Coefficient Formulas and Naturality -/

/-- Algebraic coefficient expansion of `binomialPow r f` for `hf : IsNilpotent (constantCoeff f)`:
`coeff d (binomialPow r f) = ∑ᶠ m : ℕ, Ring.choose r m • coeff d (f ^ m)`. -/
theorem coeff_binomialPow {f : MvPowerSeries σ A} (hf : IsNilpotent (constantCoeff f))
    (r : R) (d : σ →₀ ℕ) :
    coeff d (binomialPow r f) = ∑ᶠ m : ℕ, Ring.choose r m • coeff d (f ^ m) := by
  rw [binomialPow_def, PowerSeries.coeff_subst hf]
  refine finsum_congr fun m ↦ ?_
  rw [PowerSeries.binomialSeries_coeff, smul_eq_mul, smul_mul_assoc, one_mul]

/-- Finite-range coefficient formula for `binomialPow r f` when `constantCoeff f = 0`: every
summand with `m > d.degree` vanishes because `order (f ^ m) ≥ m`, leaving the finite sum over
`Finset.range (d.degree + 1)`. -/
theorem coeff_binomialPow_eq_sum_range {f : MvPowerSeries σ A} (hf : constantCoeff f = 0)
    (r : R) (d : σ →₀ ℕ) :
    coeff d (binomialPow r f) =
      ∑ m ∈ Finset.range (d.degree + 1), Ring.choose r m • coeff d (f ^ m) := by
  rw [coeff_binomialPow (hf ▸ IsNilpotent.zero), finsum_eq_sum_of_support_subset]
  intro m hm
  rw [Function.mem_support] at hm
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra! hle
  have hlt : (d.degree : ℕ∞) < (f ^ m).order :=
    lt_of_lt_of_le (Nat.cast_lt.mpr hle) (le_order_pow_of_constantCoeff_eq_zero m hf)
  exact hm (by rw [coeff_of_lt_order hlt, smul_zero])

/-- Multivariate formal substitution commutes with `binomialPow` whenever `hb : HasSubst b` and
`constantCoeff f` is nilpotent. -/
theorem subst_binomialPow {b : σ → MvPowerSeries τ A} (hb : HasSubst b) (r : R)
    {f : MvPowerSeries σ A} (hf : IsNilpotent (constantCoeff f)) :
    subst b (binomialPow r f) = binomialPow r (subst b f) := by
  rw [binomialPow_def, binomialPow_def, subst_powerSeriesSubst hb hf]

/-- `R`-algebra homomorphisms `φ : A →ₐ[R] B` commute coefficientwise with `binomialPow` on series
with nilpotent constant coefficient. -/
theorem map_binomialPow (φ : A →ₐ[R] B) (r : R) {f : MvPowerSeries σ A}
    (hf : IsNilpotent (constantCoeff f)) :
    map φ.toRingHom (binomialPow r f) = binomialPow r (map φ.toRingHom f) := by
  rw [binomialPow_def, binomialPow_def, PowerSeries.map_subst hf]
  congr 1
  ext n
  simp

/-- For integer exponents `m : ℤ`, *every* ring homomorphism `φ : A →+* B` between arbitrary
commutative rings commutes with `binomialPow m`. -/
theorem map_int_binomialPow {A' B' : Type*} [CommRing A'] [CommRing B'] (φ : A' →+* B') (m : ℤ)
    {f : MvPowerSeries σ A'} (hf : IsNilpotent (constantCoeff f)) :
    map φ (binomialPow m f) = binomialPow m (map φ f) :=
  map_binomialPow φ.toIntAlgHom m hf

end BinomialPow

/-! ### Agreement of `binomialPow` and `formalBinom` over `ℚ`-Algebras -/

section FormalBinomAgreement

/-- Over any commutative `ℚ`-algebra `A` that is also an `R`-algebra for a commutative binomial
ring `R`, the characteristic-free binomial power series `binomialPow r f` agrees with the
exponential-logarithm power series `formalBinom (algebraMap R A r) f` whenever
`constantCoeff f = 0`. -/
theorem binomialPow_eq_formalBinom {σ R A : Type*} [CommRing R] [BinomialRing R]
    [CommRing A] [Algebra R A] [Algebra ℚ A] (r : R)
    {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    binomialPow r f = formalBinom (algebraMap R A r) f := by
  have hlog : PowerSeries.HasSubst (algebraMap R A r • PowerSeries.log A) :=
    PowerSeries.HasSubst.log.smul' (algebraMap R A r)
  have hf' : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero hf
  rw [binomialPow_def, ← PowerSeries.subst_exp_smul_log (A := A) r,
    ← algebraMap_smul A r (PowerSeries.log A),
    PowerSeries.subst_comp_subst_apply hlog hf', PowerSeries.subst_smul hf',
    formalBinom_def, formalExp_def, formalLog_def, add_sub_cancel_left]

/-- Same-ring specialization of `binomialPow_eq_formalBinom`: over a commutative `ℚ`-algebra
binomial ring `A`, `binomialPow a f = formalBinom a f` whenever `constantCoeff f = 0`. -/
theorem binomialPow_eq_formalBinom_self {σ A : Type*} [CommRing A] [BinomialRing A] [Algebra ℚ A]
    (a : A) {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    binomialPow a f = formalBinom a f := by
  simpa using binomialPow_eq_formalBinom (R := A) (A := A) a hf

end FormalBinomAgreement

/-! ### Discrete `WithPiTopology` Infinite Series and Double-Series Summability -/

namespace WithPiTopology

open scoped Topology

section DiscreteSummability

variable {σ ι κ A : Type*} [Semiring A] [IsCancelAdd A] [TopologicalSpace A] [DiscreteTopology A]

private theorem summable_discrete_iff_finite_support {u : ι → A} :
    Summable u ↔ {i : ι | u i ≠ 0}.Finite := by
  classical
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, summable_of_hasFiniteSupport⟩
  change Filter.Tendsto (fun s : Finset ι ↦ ∑ b ∈ s, u b) Filter.atTop (𝓝 a) at ha
  rw [nhds_discrete, Filter.tendsto_pure, Filter.eventually_atTop] at ha
  obtain ⟨s, hs⟩ := ha
  refine s.finite_toSet.subset fun i hi ↦ ?_
  rw [Set.mem_ofPred_eq] at hi
  by_contra his
  have his' : i ∉ s := his
  have h1 := hs s Finset.Subset.rfl
  have h2 := hs (insert i s) (Finset.subset_insert i s)
  rw [Finset.sum_insert his', h1] at h2
  exact hi (add_eq_right.mp h2)

omit [IsCancelAdd A] in
private theorem hasSum_discrete_iff_finsum {u : ι → A} (hu : {i : ι | u i ≠ 0}.Finite) {a : A} :
    HasSum u a ↔ ∑ᶠ i, u i = a := by
  have hsum : HasSum u (∑ i ∈ hu.toFinset, u i) :=
    hasSum_sum_of_ne_finset_zero fun i hi ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hi
      exact hi
  rw [finsum_eq_sum u hu]
  exact ⟨fun h ↦ hsum.unique h, fun h ↦ h ▸ hsum⟩

/-- Over a discrete additively cancellative coefficient semiring `A` (in particular over any
discrete ring), a family `u : ι → MvPowerSeries σ A` is summable in `WithPiTopology` if and only
if for every multi-index `d : σ →₀ ℕ`, only finitely many indices `i : ι` have
`coeff d (u i) ≠ 0`. -/
theorem summable_iff_finite_support_coeff {u : ι → MvPowerSeries σ A} :
    Summable u ↔ ∀ d : σ →₀ ℕ, {i : ι | coeff d (u i) ≠ 0}.Finite := by
  rw [summable_iff_summable_coeff]
  exact forall_congr' fun _ ↦ summable_discrete_iff_finite_support

/-- Over a discrete additively cancellative coefficient semiring `A`, a summable family
`u : ι → MvPowerSeries σ A` has topological sum `S` in `WithPiTopology` if and only if every
multi-index coefficient of `S` equals the `finsum` of the corresponding coefficients of `u`. -/
theorem hasSum_iff_finsum_coeff {u : ι → MvPowerSeries σ A} (hu : Summable u)
    {S : MvPowerSeries σ A} :
    HasSum u S ↔ ∀ d : σ →₀ ℕ, ∑ᶠ i, coeff d (u i) = coeff d S := by
  have hfin := summable_iff_finite_support_coeff.mp hu
  rw [hasSum_iff_hasSum_coeff]
  exact forall_congr' fun d ↦ hasSum_discrete_iff_finsum (hfin d)

/-- **Fubini theorem for sigma-indexed series in discrete `WithPiTopology`**: if `HasSum F S` for
`F : ι → MvPowerSeries σ A`, `∀ i, HasSum (G i) (F i)` for `G : (i : ι) → κ' i → MvPowerSeries σ A`,
and for every multi-index `d : σ →₀ ℕ` the joint coefficient support
`{p : Σ i, κ' i | coeff d (G p.1 p.2) ≠ 0}` is finite, then
`HasSum (fun p : Σ i, κ' i ↦ G p.1 p.2) S`. -/
theorem hasSum_sigma_of_finite_coeff_support {κ' : ι → Type*}
    {F : ι → MvPowerSeries σ A} {G : (i : ι) → κ' i → MvPowerSeries σ A} {S : MvPowerSeries σ A}
    (hF : HasSum F S) (hG : ∀ i, HasSum (G i) (F i))
    (hfin : ∀ d : σ →₀ ℕ, {p : Σ i, κ' i | coeff d (G p.1 p.2) ≠ 0}.Finite) :
    HasSum (fun p : Σ i, κ' i ↦ G p.1 p.2) S := by
  classical
  have hsumG : Summable (fun p : Σ i, κ' i ↦ G p.1 p.2) :=
    summable_iff_finite_support_coeff.mpr hfin
  rw [hasSum_iff_finsum_coeff hsumG]
  intro d
  have hS_eq := (hasSum_iff_finsum_coeff hF.summable).mp hF d
  have hF_eq : ∀ i, ∑ᶠ j, coeff d (G i j) = coeff d (F i) :=
    fun i ↦ (hasSum_iff_finsum_coeff (hG i).summable).mp (hG i) d
  have hfin_supp : (Function.support (fun p : Σ i, κ' i ↦ coeff d (G p.1 p.2))).Finite := hfin d
  let s : Finset (Σ i, κ' i) := hfin_supp.toFinset
  let s₁ : Finset ι := s.image Sigma.fst
  let fib : ι → Finset (Σ i, κ' i) := fun i ↦ s.filter (fun p ↦ p.1 = i)
  have hfib_sum (i : ι) :
      ∑ p ∈ fib i, coeff d (G p.1 p.2) = coeff d (F i) := by
    have hfib_inj : Function.Injective (Sigma.mk i : κ' i → Σ i, κ' i) := sigma_mk_injective
    have hsupp_i : Function.support (fun j ↦ coeff d (G i j)) ⊆
        ((fib i).preimage (Sigma.mk i) hfib_inj.injOn : Set (κ' i)) := by
      intro j hj
      rw [Finset.mem_coe, Finset.mem_preimage, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨hj, rfl⟩
    rw [← hF_eq i, finsum_eq_finsetSum_of_support_subset _ hsupp_i,
      ← Finset.sum_preimage (Sigma.mk i) (fib i) hfib_inj.injOn
        (fun p ↦ coeff d (G p.1 p.2))]
    rintro ⟨i', j⟩ hp hrange
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨_, rfl⟩
    exact (hrange ⟨j, rfl⟩).elim
  have hsplit : ∑ p ∈ s, coeff d (G p.1 p.2) = ∑ i ∈ s₁, ∑ p ∈ fib i, coeff d (G p.1 p.2) :=
    (Finset.sum_fiberwise_of_maps_to (fun p hp ↦ Finset.mem_image_of_mem Sigma.fst hp)
      (fun p ↦ coeff d (G p.1 p.2))).symm
  have hsupp_F : Function.support (fun i ↦ coeff d (F i)) ⊆ (s₁ : Set ι) := by
    intro i hi
    rw [Function.mem_support, ← hF_eq i] at hi
    by_contra his
    have hzero : ∀ j, coeff d (G i j) = 0 := by
      intro j
      by_contra hj
      have hmem : (⟨i, j⟩ : Σ i, κ' i) ∈ s := hfin_supp.mem_toFinset.mpr hj
      exact his (Finset.mem_image_of_mem Sigma.fst hmem)
    exact hi (finsum_eq_zero_of_forall_eq_zero hzero)
  rw [finsum_eq_sum _ hfin_supp]
  change ∑ p ∈ s, coeff d (G p.1 p.2) = coeff d S
  rw [hsplit]
  calc
    ∑ i ∈ s₁, ∑ p ∈ fib i, coeff d (G p.1 p.2)
        = ∑ i ∈ s₁, coeff d (F i) := Finset.sum_congr rfl fun i _ ↦ hfib_sum i
    _ = ∑ᶠ i, coeff d (F i) := (finsum_eq_finsetSum_of_support_subset _ hsupp_F).symm
    _ = coeff d S := hS_eq

/-- **Fubini theorem for product-indexed double series in discrete `WithPiTopology`**: if
`HasSum F S`, `∀ i, HasSum (G i) (F i)`, and `Summable (Function.uncurry G)`, then
`HasSum (Function.uncurry G) S`. -/
theorem hasSum_prod_of_summable {F : ι → MvPowerSeries σ A} {G : ι → κ → MvPowerSeries σ A}
    {S : MvPowerSeries σ A} (hF : HasSum F S) (hG : ∀ i, HasSum (G i) (F i))
    (hsum : Summable (Function.uncurry G)) :
    HasSum (Function.uncurry G) S := by
  have hfin : ∀ d : σ →₀ ℕ, {p : Σ _ : ι, κ | coeff d (G p.1 p.2) ≠ 0}.Finite := by
    intro d
    have hp := summable_iff_finite_support_coeff.mp hsum d
    have heq : {p : Σ _ : ι, κ | coeff d (G p.1 p.2) ≠ 0} =
        (Equiv.sigmaEquivProd ι κ) ⁻¹' {q : ι × κ | coeff d (Function.uncurry G q) ≠ 0} := rfl
    rw [heq]
    exact hp.preimage (Equiv.sigmaEquivProd ι κ).injective.injOn
  exact (Equiv.sigmaEquivProd ι κ).hasSum_iff.mp
    (hasSum_sigma_of_finite_coeff_support hF hG hfin)

end DiscreteSummability

section BinomialInfiniteSum

variable {σ R A : Type*} [CommRing R] [BinomialRing R] [CommRing A] [Algebra R A]
  [TopologicalSpace A]

/-- Over a topological commutative `R`-algebra `A` (with `WithPiTopology` on `MvPowerSeries σ A`),
if `constantCoeff f = 0`, then the series `m ↦ Ring.choose r m • f ^ m` unconditionally converges
to `binomialPow r f`. Note: this holds without assuming `DiscreteTopology A`, since for each
multi-index `d` only finitely many terms `m ≤ d.degree` contribute to `coeff d`. -/
theorem hasSum_binomialPow (r : R) {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    HasSum (fun m : ℕ ↦ Ring.choose r m • f ^ m) (binomialPow r f) := by
  rw [hasSum_iff_hasSum_coeff]
  intro d
  rw [coeff_binomialPow_eq_sum_range hf]
  refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
  rw [Finset.mem_range, not_lt] at hm
  have hlt_nat : d.degree < m := by omega
  have hlt : (d.degree : ℕ∞) < (f ^ m).order :=
    lt_of_lt_of_le (Nat.cast_lt.mpr hlt_nat) (le_order_pow_of_constantCoeff_eq_zero m hf)
  have hcoeff : coeff d (Ring.choose r m • f ^ m) = Ring.choose r m • coeff d (f ^ m) := by
    rw [Algebra.smul_def, Algebra.smul_def, MvPowerSeries.algebraMap_apply, coeff_C_mul]
  rw [hcoeff, coeff_of_lt_order hlt, smul_zero]

/-- In a `T2Space` topological commutative `R`-algebra `A`, the `tsum` of
`m ↦ Ring.choose r m • f ^ m` equals `binomialPow r f` whenever `constantCoeff f = 0`. -/
theorem tsum_binomialPow [T2Space A] (r : R) {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    ∑' m : ℕ, Ring.choose r m • f ^ m = binomialPow r f :=
  (hasSum_binomialPow r hf).tsum_eq

end BinomialInfiniteSum

end WithPiTopology

/-! ### Concrete `ℤ`-Coefficient Witnesses -/

section Witnesses

/-- Positive witness in `MvPowerSeries (Fin 2) ℤ`: `binomialPow (-1 : ℤ) (X 0 + X 1)` is the
multiplicative inverse of `1 + X 0 + X 1`. -/
theorem binomialPow_neg_one_X0_add_X1_mul :
    binomialPow (-1 : ℤ) (X 0 + X 1 : MvPowerSeries (Fin 2) ℤ) * (1 + (X 0 + X 1)) = 1 := by
  have hf : constantCoeff (X 0 + X 1 : MvPowerSeries (Fin 2) ℤ) = 0 := by simp
  have h1 := binomialPow_neg_mul_self (1 : ℤ) hf
  rwa [binomialPow_one_left hf] at h1

/-- Concrete degree-`3` coefficient witness in `MvPowerSeries (Fin 2) ℤ`: the coefficient of
`X₀^2 * X₁` in `(1 + X₀ + X₁) ^ (-2)` is `(-2).choose 3 * 3.choose 2 = (-4) * 3 = -12`. -/
theorem coeff_binomialPow_neg_two_X0_add_X1 :
    coeff (Finsupp.single 0 2 + Finsupp.single 1 1)
        (binomialPow (-2 : ℤ) (X 0 + X 1 : MvPowerSeries (Fin 2) ℤ)) = -12 := by
  have hf : constantCoeff (X 0 + X 1 : MvPowerSeries (Fin 2) ℤ) = 0 := by simp
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
  have hdeg : d.degree = 3 := by simp [d]
  rw [coeff_binomialPow_eq_sum_range hf, hdeg, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hc (m : ℕ) :
      coeff d ((X 0 + X 1 : MvPowerSeries (Fin 2) ℤ) ^ m) = if 3 = m then (3 : ℤ) else 0 := by
    rw [coeff_X_add_X_pow]
    have hd0 : d 0 = 2 := by simp [d]
    have hd1 : d 1 = 1 := by simp [d]
    rw [hd0, hd1]
    split_ifs with h
    · subst h; norm_num
    · rfl
  rw [hc 0, hc 1, hc 2, hc 3]
  norm_num
  have hch : Ring.choose (-2 : ℤ) 3 = -4 := by
    rw [Ring.choose_neg (r := (2 : ℤ)) 3, show (2 : ℤ) + (3 : ℕ) - 1 = (4 : ℕ) by norm_num,
      Ring.choose_natCast, Units.smul_def, Int.coe_negOnePow_natCast]
    norm_num
  rw [hch]
  norm_num

/-- Negative (non-polynomiality) witness in `MvPowerSeries (Fin 2) ℤ`: `binomialPow (-1 : ℤ) (X 0)`
does not lie in the range of `MvPolynomial.coeToMvPowerSeries`. -/
theorem binomialPow_neg_one_X0_notMem_range_coe :
    binomialPow (-1 : ℤ) (X 0 : MvPowerSeries (Fin 2) ℤ) ∉
      Set.range (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin 2) (R := ℤ)) := by
  rintro ⟨p, hp⟩
  let N : ℕ := p.totalDegree + 1
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 N
  have hzero : coeff d (p : MvPowerSeries (Fin 2) ℤ) = 0 := by
    rw [MvPolynomial.coeff_coe]
    refine MvPolynomial.coeff_eq_zero_of_totalDegree_lt ?_
    have hsum : ∑ i ∈ d.support, d i = N := by
      simp [d]
    omega
  have hf : constantCoeff (X 0 : MvPowerSeries (Fin 2) ℤ) = 0 := by simp
  have hcoeff : coeff d (binomialPow (-1 : ℤ) (X 0 : MvPowerSeries (Fin 2) ℤ)) = (-1 : ℤ) ^ N := by
    have hdeg : d.degree = N := by simp [d]
    rw [coeff_binomialPow_eq_sum_range hf, hdeg, Finset.sum_range_succ]
    have hlt : ∑ m ∈ Finset.range N, Ring.choose (-1 : ℤ) m •
        coeff d ((X 0 : MvPowerSeries (Fin 2) ℤ) ^ m) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      have hne : d ≠ Finsupp.single 0 m := by
        intro heq
        have := congrArg (fun x : Fin 2 →₀ ℕ ↦ x 0) heq
        simp [d] at this
        omega
      rw [coeff_X_pow, ite_eq_right hne, smul_zero]
    rw [hlt, zero_add, coeff_X_pow, ite_eq_left rfl, smul_eq_mul, mul_one,
      show (-1 : ℤ) = -((0 : ℕ) + 1) by norm_num, Ring.choose_neg]
    simp [Ring.choose_natCast, Units.smul_def, Int.coe_negOnePow_natCast]
  have hcongr := congrArg (coeff d) hp
  change coeff d (p : MvPowerSeries (Fin 2) ℤ) =
    coeff d (binomialPow (-1 : ℤ) (X 0 : MvPowerSeries (Fin 2) ℤ)) at hcongr
  rw [hzero, hcoeff] at hcongr
  rcases neg_one_pow_eq_or ℤ N with h | h <;> omega

end Witnesses

end MvPowerSeries

end

end
