module

public import PaperLib.NumberTheory.Analytic.ArithmeticSemigroup.Summation
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Norm
public import TauCeti.Order.Northcott.Basic
public import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.RingTheory.UniqueFactorizationDomain.Finite
import TauCeti.NumberTheory.NumberField.DedekindZeta

/-!
# Ideal-Counting Functions, Prime-Power Carriers, and Knopfmacher's Axiom A

This module develops ideal-counting, prime-counting, von Mangoldt, Chebyshev summatory functions,
and Knopfmacher's Axiom A for any Dedekind domain `D` with finite quotients
(`Ring.HasFiniteQuotients D`), and realizes `(Ideal D)⁰` as an instance
`PaperLib.IsDedekindDomain.idealArithmeticSemigroup D` of `NumberTheory.ArithmeticSemigroup`:

1. **Northcott carriers and counting functions**: establishes
   `PaperLib.IsDedekindDomain.instNorthcottAbsNormNonZeroDivisors` on `(Ideal D)⁰`, defines the
   bounded-norm carriers `PaperLib.IsDedekindDomain.idealsLE`,
   `PaperLib.IsDedekindDomain.primesLE`, and `PaperLib.IsDedekindDomain.normFiber`, together with
   the counting functions `PaperLib.IsDedekindDomain.idealCount`,
   `PaperLib.IsDedekindDomain.primeCount`, and `PaperLib.IsDedekindDomain.idealNormCount`, and
   proves the norm-fiber partition identity
   `PaperLib.IsDedekindDomain.sum_Icc_idealNormCount_eq_idealCount`.
2. **Prime-power ideals, Chebyshev functions, and the arithmetic semigroup bridge**: defines
   `PaperLib.IsDedekindDomain.PrimeIdealPow`, `PaperLib.IsDedekindDomain.primePowerBase`,
   `PaperLib.IsDedekindDomain.primePowerExponent`, `PaperLib.IsDedekindDomain.primePowersLE`, the
   summatory wrappers `PaperLib.IsDedekindDomain.idealSummatory`,
   `PaperLib.IsDedekindDomain.primeSummatory`, and
   `PaperLib.IsDedekindDomain.primePowerSummatory`, the ideal von Mangoldt function
   `PaperLib.IsDedekindDomain.idealVonMangoldt`, Chebyshev's `PaperLib.IsDedekindDomain.idealPsi`
   and `PaperLib.IsDedekindDomain.idealTheta` with their explicit difference bound
   `PaperLib.IsDedekindDomain.idealPsi_sub_idealTheta_le`, instantiates
   `PaperLib.IsDedekindDomain.idealArithmeticSemigroup D` with bridge lemmas, and transfers the
   logarithmic divisor-sum identity
   `PaperLib.IsDedekindDomain.sum_idealVonMangoldt_dvd_eq_log_absNorm` over
   `PaperLib.IsDedekindDomain.idealDivisorsAntidiagonal`.
3. **Knopfmacher's Axiom A and standard witnesses**: defines `PaperLib.IsDedekindDomain.IsAxiomA`
   and `PaperLib.IsDedekindDomain.axiomAConstant`, transfers Axiom A consequences via
   `PaperLib.IsDedekindDomain.IsAxiomA.satisfiesAxiomA`, and certifies the positive witnesses `ℤ`
   (`PaperLib.IsDedekindDomain.isAxiomA_int`, `PaperLib.IsDedekindDomain.axiomAConstant_int`) and
   `𝓞 K` for any number field `K` (`PaperLib.IsDedekindDomain.isAxiomA_ringOfIntegers`,
   `PaperLib.IsDedekindDomain.axiomAConstant_ringOfIntegers`) alongside the negative sharpness
   witness for fields (`PaperLib.IsDedekindDomain.not_isAxiomA_field`).

## Main declarations

- `PaperLib.IsDedekindDomain.instNorthcottAbsNormNonZeroDivisors`,
  `PaperLib.IsDedekindDomain.idealsLE`, `PaperLib.IsDedekindDomain.idealCount`,
  `PaperLib.IsDedekindDomain.primesLE`, `PaperLib.IsDedekindDomain.primeCount`,
  `PaperLib.IsDedekindDomain.normFiber`, `PaperLib.IsDedekindDomain.idealNormCount`,
  `PaperLib.IsDedekindDomain.sum_Icc_idealNormCount_eq_idealCount`: bounded-norm carriers,
  counting functions, and norm-fiber regrouping over a Dedekind domain with finite quotients.
- `PaperLib.IsDedekindDomain.PrimeIdealPow`,
  `PaperLib.IsDedekindDomain.instNorthcottPrimeIdealPow`,
  `PaperLib.IsDedekindDomain.primePowersLE`, `PaperLib.IsDedekindDomain.primePowerBase`,
  `PaperLib.IsDedekindDomain.primePowerExponent`, `PaperLib.IsDedekindDomain.idealSummatory`,
  `PaperLib.IsDedekindDomain.primeSummatory`, `PaperLib.IsDedekindDomain.primePowerSummatory`,
  `PaperLib.IsDedekindDomain.idealVonMangoldt`,
  `PaperLib.IsDedekindDomain.idealVonMangoldtNormCoeff`, `PaperLib.IsDedekindDomain.idealPsi`,
  `PaperLib.IsDedekindDomain.idealTheta`, `PaperLib.IsDedekindDomain.idealPsi_sub_idealTheta_le`:
  prime-power ideals, summatory functions, von Mangoldt weights, and Chebyshev functions.
- `PaperLib.IsDedekindDomain.idealArithmeticSemigroup`,
  `PaperLib.IsDedekindDomain.idealDivisorsAntidiagonal`,
  `PaperLib.IsDedekindDomain.sum_idealVonMangoldt_dvd_eq_log_absNorm`: canonical
  `ArithmeticSemigroup` instance on `(Ideal D)⁰`, ideal factorizations, and transferred
  logarithmic divisor-sum identity.
- `PaperLib.IsDedekindDomain.IsAxiomA`, `PaperLib.IsDedekindDomain.axiomAConstant`,
  `PaperLib.IsDedekindDomain.IsAxiomA.satisfiesAxiomA`,
  `PaperLib.IsDedekindDomain.IsAxiomA.tendsto_idealCount_div_rpow`,
  `PaperLib.IsDedekindDomain.IsAxiomA.axiomAConstant_pos`,
  `PaperLib.IsDedekindDomain.IsAxiomA.isBigO_sub`,
  `PaperLib.IsDedekindDomain.IsAxiomA.exists_abs_sub_le`,
  `PaperLib.IsDedekindDomain.IsAxiomA.idealCount_isBigO_rpow`,
  `PaperLib.IsDedekindDomain.IsAxiomA.not_isField`,
  `PaperLib.IsDedekindDomain.isAxiomA_int`, `PaperLib.IsDedekindDomain.axiomAConstant_int`,
  `PaperLib.IsDedekindDomain.isAxiomA_ringOfIntegers`,
  `PaperLib.IsDedekindDomain.axiomAConstant_ringOfIntegers`,
  `PaperLib.IsDedekindDomain.not_isAxiomA_field`: Axiom A predicate, limiting density constant,
  general consequences, and positive/negative witnesses.

## References

- J. Knopfmacher, *Abstract Analytic Number Theory*, North-Holland, 1975, Chapters 4 and 6.
* Jihui Chen, *Weighted density bounds for covering systems over Dedekind domains*,
  arXiv:2610.35139 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.IsDedekindDomain

open _root_.IsDedekindDomain
open Filter
open scoped Asymptotics nonZeroDivisors NumberField Topology

/-! ### Northcott instances, bounded-norm carriers, and counting functions -/

section NorthcottAndBounds

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- The absolute norm on nonzero ideals of a Dedekind domain with finite quotients is
Northcott. -/
scoped instance instNorthcottAbsNormNonZeroDivisors :
    Northcott (fun I : (Ideal D)⁰ ↦ Ideal.absNorm (I : Ideal D)) :=
  ⟨Ring.HasFiniteQuotients.finite_absNorm_le₀⟩

/-- The absolute norm of a nonzero ideal is at least `1`, as a real number. -/
theorem one_le_absNorm_real (I : (Ideal D)⁰) :
    (1 : ℝ) ≤ Ideal.absNorm (I : Ideal D) := by
  exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I

/-- The absolute norm of a height-one prime ideal is at least `2`. -/
theorem two_le_absNorm_asIdeal (P : HeightOneSpectrum D) : 2 ≤ P.asIdeal.absNorm := by
  have hne0 : P.asIdeal.absNorm ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr P.ne_bot
  have hne1 : P.asIdeal.absNorm ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr P.isPrime.ne_top
  omega

/-- The absolute norm of a height-one prime ideal is at least `2`, as a real number. -/
theorem two_le_absNorm_asIdeal_real (P : HeightOneSpectrum D) :
    (2 : ℝ) ≤ Ideal.absNorm P.asIdeal := by
  exact_mod_cast two_le_absNorm_asIdeal P

end NorthcottAndBounds

section IdealAndPrimeCounting

variable (D : Type*) [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- The finite set of nonzero ideals of `D` with absolute norm at most `x`. -/
noncomputable def idealsLE (x : ℝ) : Finset ((Ideal D)⁰) :=
  TauCeti.normLE (fun I : (Ideal D)⁰ ↦ Ideal.absNorm (I : Ideal D)) x

/-- Definitional equality for `PaperLib.IsDedekindDomain.idealsLE`. -/
theorem idealsLE_def (x : ℝ) :
    idealsLE D x = TauCeti.normLE (fun I : (Ideal D)⁰ ↦ Ideal.absNorm (I : Ideal D)) x := by rfl

/-- Bounded-norm ideal sets grow monotonically with the cutoff. -/
theorem idealsLE_mono : Monotone (idealsLE D) := TauCeti.normLE_mono _

/-- Below `1`, no nonzero ideal has norm at most `x`. -/
theorem idealsLE_eq_empty_of_lt_one {x : ℝ} (hx : x < 1) : idealsLE D x = ∅ :=
  TauCeti.normLE_eq_empty_of_lt _ one_le_absNorm_real hx

/-- The ideal-counting function $N_D(x) = \#\{I \in (\mathrm{Ideal}\ D)^0 : N(I) \le x\}$. -/
noncomputable def idealCount (x : ℝ) : ℕ := (idealsLE D x).card

/-- Definitional equality for `PaperLib.IsDedekindDomain.idealCount`. -/
theorem idealCount_def (x : ℝ) : idealCount D x = (idealsLE D x).card := by rfl

/-- The ideal-counting function is monotone in the cutoff. -/
theorem idealCount_mono : Monotone (idealCount D) :=
  fun _ _ hxy ↦ Finset.card_le_card (idealsLE_mono D hxy)

/-- For `x < 1`, no nonzero ideal is counted, so `idealCount D x = 0`. -/
theorem idealCount_eq_zero_of_lt_one {x : ℝ} (hx : x < 1) : idealCount D x = 0 := by
  rw [idealCount_def, idealsLE_eq_empty_of_lt_one D hx, Finset.card_empty]

/-- Identification of `PaperLib.IsDedekindDomain.idealCount` with `Nat.card` on the bounded
subtype. -/
theorem idealCount_eq_natCard (x : ℝ) :
    idealCount D x = Nat.card {I : (Ideal D)⁰ // (Ideal.absNorm (I : Ideal D) : ℝ) ≤ x} :=
  (TauCeti.Nat.card_coe_normLE _ x).symm

/-- The finite set of height-one prime ideals of `D` with absolute norm at most `x`. -/
noncomputable def primesLE (x : ℝ) : Finset (HeightOneSpectrum D) :=
  TauCeti.normLE (fun P : HeightOneSpectrum D ↦ Ideal.absNorm P.asIdeal) x

/-- Definitional equality for `PaperLib.IsDedekindDomain.primesLE`. -/
theorem primesLE_def (x : ℝ) :
    primesLE D x = TauCeti.normLE (fun P : HeightOneSpectrum D ↦ Ideal.absNorm P.asIdeal) x := by
  rfl

/-- Bounded-norm prime sets grow monotonically with the cutoff. -/
theorem primesLE_mono : Monotone (primesLE D) := TauCeti.normLE_mono _

/-- Below `2`, no height-one prime ideal has norm at most `x`. -/
theorem primesLE_eq_empty_of_lt_two {x : ℝ} (hx : x < 2) : primesLE D x = ∅ :=
  TauCeti.normLE_eq_empty_of_lt _ two_le_absNorm_asIdeal_real hx

/-- The prime-counting function $\pi_D(x) = \#\{\mathfrak{p} : N(\mathfrak{p}) \le x\}$. -/
noncomputable def primeCount (x : ℝ) : ℕ := (primesLE D x).card

/-- Definitional equality for `PaperLib.IsDedekindDomain.primeCount`. -/
theorem primeCount_def (x : ℝ) : primeCount D x = (primesLE D x).card := by rfl

/-- The prime-counting function is monotone in the cutoff. -/
theorem primeCount_mono : Monotone (primeCount D) :=
  fun _ _ hxy ↦ Finset.card_le_card (primesLE_mono D hxy)

/-- Below `2`, no prime ideal is counted, so `primeCount D x = 0`. -/
theorem primeCount_eq_zero_of_lt_two {x : ℝ} (hx : x < 2) : primeCount D x = 0 := by
  rw [primeCount_def, primesLE_eq_empty_of_lt_two D hx, Finset.card_empty]

/-- Only finitely many nonzero ideals of `D` have a given absolute norm `n`. -/
theorem finite_normFiber (n : ℕ) :
    {I : (Ideal D)⁰ | Ideal.absNorm (I : Ideal D) = n}.Finite :=
  (Ring.HasFiniteQuotients.finite_absNorm_eq n).preimage Subtype.val_injective.injOn

/-- The finite set of nonzero ideals of `D` with absolute norm equal to `n`. -/
noncomputable def normFiber (n : ℕ) : Finset ((Ideal D)⁰) := (finite_normFiber D n).toFinset

/-- Definitional equality for `PaperLib.IsDedekindDomain.normFiber`. -/
theorem normFiber_def (n : ℕ) : normFiber D n = (finite_normFiber D n).toFinset := by rfl

/-- The number of nonzero ideals of `D` having absolute norm equal to `n`. -/
noncomputable def idealNormCount (n : ℕ) : ℕ := (normFiber D n).card

/-- Definitional equality for `PaperLib.IsDedekindDomain.idealNormCount`. -/
theorem idealNormCount_def (n : ℕ) : idealNormCount D n = (normFiber D n).card := by rfl

end IdealAndPrimeCounting

section IdealAndPrimeCountingMem

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- Membership characterization for `PaperLib.IsDedekindDomain.idealsLE`. -/
@[simp, grind =]
theorem mem_idealsLE {x : ℝ} {I : (Ideal D)⁰} :
    I ∈ idealsLE D x ↔ (Ideal.absNorm (I : Ideal D) : ℝ) ≤ x :=
  TauCeti.mem_normLE _

/-- Membership characterization for `PaperLib.IsDedekindDomain.primesLE`. -/
@[simp, grind =]
theorem mem_primesLE {x : ℝ} {P : HeightOneSpectrum D} :
    P ∈ primesLE D x ↔ (Ideal.absNorm P.asIdeal : ℝ) ≤ x :=
  TauCeti.mem_normLE _

/-- Membership characterization for `PaperLib.IsDedekindDomain.normFiber`. -/
@[simp, grind =]
theorem mem_normFiber {I : (Ideal D)⁰} {n : ℕ} :
    I ∈ normFiber D n ↔ Ideal.absNorm (I : Ideal D) = n := by
  simp [normFiber]

end IdealAndPrimeCountingMem

section IdealAndPrimeCountingProps

variable (D : Type*) [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- For `x ≥ 1`, the unit ideal is counted, so `1 ≤ idealCount D x`. -/
theorem one_le_idealCount {x : ℝ} (hx : 1 ≤ x) : 1 ≤ idealCount D x :=
  Finset.card_pos.mpr ⟨1, mem_idealsLE.mpr (by simpa using hx)⟩

/-- Every height-one prime ideal is a nonzero ideal, so `primeCount D x ≤ idealCount D x`. -/
theorem primeCount_le_idealCount (x : ℝ) : primeCount D x ≤ idealCount D x := by
  rw [primeCount_def, idealCount_def]
  exact Finset.card_le_card_of_injOn
    (fun P ↦ ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩)
    (fun P hP ↦ mem_idealsLE.mpr (mem_primesLE.mp hP))
    (fun _ _ _ _ h ↦ HeightOneSpectrum.ext (congrArg Subtype.val h))

/-- No nonzero ideal has absolute norm `0`. -/
@[simp]
theorem normFiber_zero : normFiber D 0 = ∅ := by
  ext I
  simp only [mem_normFiber, Finset.notMem_empty, iff_false]
  exact (Ideal.absNorm_pos_of_nonZeroDivisors I).ne'

/-- The unit ideal is the unique nonzero ideal of absolute norm `1`. -/
@[simp]
theorem normFiber_one : normFiber D 1 = {1} := by
  ext I
  simp [Ideal.absNorm_eq_one_iff, Subtype.ext_iff]

/-- At the cutoff `1`, only the unit ideal belongs to `idealsLE D 1`. -/
theorem idealsLE_one : idealsLE D 1 = {1} := by
  rw [← normFiber_one D]
  ext I
  rw [mem_idealsLE, mem_normFiber]
  exact ⟨fun hI ↦ le_antisymm (by exact_mod_cast hI) (Ideal.absNorm_pos_of_nonZeroDivisors I),
    fun hI ↦ by simp [hI]⟩

/-- There are no nonzero ideals of norm `0`. -/
@[simp]
theorem idealNormCount_zero : idealNormCount D 0 = 0 := by
  rw [idealNormCount_def, normFiber_zero, Finset.card_empty]

/-- The unit ideal is the unique ideal of norm `1`. -/
@[simp]
theorem idealNormCount_one : idealNormCount D 1 = 1 := by
  rw [idealNormCount_def, normFiber_one, Finset.card_singleton]

/-- Partitioning `idealsLE D x` by absolute norm equates `∑ k ∈ Icc 1 ⌊x⌋₊, idealNormCount D k`
with `idealCount D x` for all `x ≥ 0`. -/
theorem sum_Icc_idealNormCount_eq_idealCount {x : ℝ} (hx : 0 ≤ x) :
    ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, idealNormCount D k = idealCount D x := by
  classical
  rw [idealCount_def]
  have hmaps : ∀ I ∈ idealsLE D x, Ideal.absNorm (I : Ideal D) ∈ Finset.Icc 1 ⌊x⌋₊ :=
    fun I hI ↦ Finset.mem_Icc.mpr
      ⟨Ideal.absNorm_pos_of_nonZeroDivisors I, Nat.le_floor (mem_idealsLE.mp hI)⟩
  refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans
    (Finset.card_eq_sum_card_fiberwise hmaps).symm
  rw [idealNormCount_def]
  congr 1
  ext I
  simp only [mem_normFiber, Finset.mem_filter, mem_idealsLE]
  refine ⟨fun hI ↦ ⟨?_, hI⟩, fun hI ↦ hI.2⟩
  rw [hI]
  exact (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (Nat.floor_le hx)

end IdealAndPrimeCountingProps

/-! ### Prime-power ideals, summatory functions, and Chebyshev functions -/

section PrimePowerCarriers

/-- A nonzero ideal of `D` which is a positive power of a prime ideal. -/
abbrev PrimeIdealPow (D : Type*) [CommRing D] : Type _ :=
  {A : (Ideal D)⁰ // IsPrimePow (A : Ideal D)}

/-- The **exponent** of a prime-power ideal `A`: the unique `k ≥ 1` with `A = P ^ k`. -/
noncomputable def primePowerExponent {D : Type*} [CommRing D] (A : PrimeIdealPow D) : ℕ :=
  A.property.choose_spec.choose

/-- The exponent of a prime-power ideal is positive. -/
theorem primePowerExponent_pos {D : Type*} [CommRing D] (A : PrimeIdealPow D) :
    0 < primePowerExponent A :=
  A.property.choose_spec.choose_spec.2.1

end PrimePowerCarriers

section PrimePowerBaseExponent

variable {D : Type*} [CommRing D] [IsDedekindDomain D]

/-- The **prime base** of a prime-power ideal `A`: the unique height-one prime `P` with
`A = P ^ k` for some `k ≥ 1`. -/
noncomputable def primePowerBase (A : PrimeIdealPow D) : HeightOneSpectrum D where
  asIdeal := A.property.choose
  isPrime := Ideal.isPrime_of_prime A.property.choose_spec.choose_spec.1
  ne_bot := A.property.choose_spec.choose_spec.1.ne_zero

/-- The ideal underlying the prime base of a prime-power ideal is prime. -/
theorem prime_primePowerBase (A : PrimeIdealPow D) : Prime (primePowerBase A).asIdeal :=
  A.property.choose_spec.choose_spec.1

/-- The defining factorization of a prime-power ideal. -/
theorem primePowerBase_pow_primePowerExponent (A : PrimeIdealPow D) :
    (primePowerBase A).asIdeal ^ primePowerExponent A = (A : Ideal D) :=
  A.property.choose_spec.choose_spec.2.2

/-- The prime base is determined by any factorization `P ^ k = A` with `P` prime. -/
theorem primePowerBase_asIdeal_eq {A : PrimeIdealPow D} {P : Ideal D} (hP : Prime P)
    {k : ℕ} (hpow : P ^ k = (A : Ideal D)) :
    (primePowerBase A).asIdeal = P :=
  eq_of_prime_pow_eq (prime_primePowerBase A) hP (primePowerExponent_pos A)
    ((primePowerBase_pow_primePowerExponent A).trans hpow.symm)

/-- The exponent is determined by any factorization `P ^ k = A` with `P` prime. -/
theorem primePowerExponent_eq {A : PrimeIdealPow D} {P : Ideal D} (hP : Prime P)
    {k : ℕ} (hpow : P ^ k = (A : Ideal D)) :
    primePowerExponent A = k := by
  have hbase : (primePowerBase A).asIdeal = P := primePowerBase_asIdeal_eq hP hpow
  have hpowEq : (primePowerBase A).asIdeal ^ primePowerExponent A =
      (primePowerBase A).asIdeal ^ k := by
    rw [primePowerBase_pow_primePowerExponent A, ← hpow, ← hbase]
  exact pow_injective_of_not_isUnit (prime_primePowerBase A).not_isUnit
    (prime_primePowerBase A).ne_zero hpowEq

/-- A prime-power ideal is determined by its prime base and exponent. -/
theorem idealPrimePower_eq_of_base_eq_of_exponent_eq {A B : PrimeIdealPow D}
    (hbase : primePowerBase A = primePowerBase B)
    (hexp : primePowerExponent A = primePowerExponent B) : A = B := by
  refine Subtype.ext (Subtype.ext ?_)
  rw [← primePowerBase_pow_primePowerExponent A, ← primePowerBase_pow_primePowerExponent B,
    hbase, hexp]

/-- A prime-power ideal has exponent `1` if and only if its underlying ideal is prime. -/
@[simp]
theorem primePowerExponent_eq_one_iff (A : PrimeIdealPow D) :
    primePowerExponent A = 1 ↔ Prime (A : Ideal D) := by
  refine ⟨fun h ↦ ?_, fun h ↦ primePowerExponent_eq h (pow_one _)⟩
  rw [← primePowerBase_pow_primePowerExponent A, h, pow_one]
  exact prime_primePowerBase A

/-- A prime-power ideal which is not prime has exponent at least `2`. -/
theorem two_le_primePowerExponent {A : PrimeIdealPow D} (hA : ¬ Prime (A : Ideal D)) :
    2 ≤ primePowerExponent A := by
  have hpos := primePowerExponent_pos A
  have hne1 : primePowerExponent A ≠ 1 := fun h ↦ hA ((primePowerExponent_eq_one_iff A).mp h)
  omega

/-- The absolute norm of a prime-power ideal equals the corresponding power of the norm of its
prime base. -/
theorem absNorm_eq_absNorm_primePowerBase_pow (A : PrimeIdealPow D) :
    Ideal.absNorm (A : Ideal D) =
      Ideal.absNorm (primePowerBase A).asIdeal ^ primePowerExponent A := by
  rw [← primePowerBase_pow_primePowerExponent A, map_pow]

end PrimePowerBaseExponent

section PrimePowerCounting

section Implicit

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- Absolute norm is Northcott on prime-power ideals, by restriction from nonzero ideals. -/
instance instNorthcottPrimeIdealPow :
    Northcott (fun A : PrimeIdealPow D ↦ Ideal.absNorm (A : Ideal D)) :=
  ⟨fun B ↦ (Northcott.finite_le
    (h := fun I : (Ideal D)⁰ ↦ Ideal.absNorm (I : Ideal D)) B).preimage
      fun _ _ _ _ h ↦ Subtype.ext h⟩

/-- The absolute norm of a prime-power ideal is at least `2`, as a real number. -/
theorem two_le_absNorm_primeIdealPow_real (A : PrimeIdealPow D) :
    (2 : ℝ) ≤ Ideal.absNorm (A : Ideal D) := by
  have hne0 : Ideal.absNorm (A : Ideal D) ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors A.val
  have hne1 : Ideal.absNorm (A : Ideal D) ≠ 1 := fun h ↦
    A.property.not_isUnit (Ideal.isUnit_iff.mpr (Ideal.absNorm_eq_one_iff.mp h))
  have h2 : 2 ≤ Ideal.absNorm (A : Ideal D) := by omega
  exact_mod_cast h2

end Implicit

variable (D : Type*) [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- The finite set of prime-power ideals of `D` with absolute norm at most `x`. -/
noncomputable def primePowersLE (x : ℝ) : Finset (PrimeIdealPow D) :=
  TauCeti.normLE (fun A : PrimeIdealPow D ↦ Ideal.absNorm (A : Ideal D)) x

/-- Definitional equality for `PaperLib.IsDedekindDomain.primePowersLE`. -/
theorem primePowersLE_def (x : ℝ) :
    primePowersLE D x =
      TauCeti.normLE (fun A : PrimeIdealPow D ↦ Ideal.absNorm (A : Ideal D)) x := by rfl

/-- Inclusive summatory function of a real weight on nonzero ideals of `D`. -/
noncomputable def idealSummatory (w : (Ideal D)⁰ → ℝ) (x : ℝ) : ℝ :=
  TauCeti.summatory (fun I : (Ideal D)⁰ ↦ Ideal.absNorm (I : Ideal D)) w x

/-- Definitional equality for `PaperLib.IsDedekindDomain.idealSummatory`. -/
theorem idealSummatory_def (w : (Ideal D)⁰ → ℝ) (x : ℝ) :
    idealSummatory D w x =
      TauCeti.summatory (fun I : (Ideal D)⁰ ↦ Ideal.absNorm (I : Ideal D)) w x := by rfl

/-- Evaluation of `PaperLib.IsDedekindDomain.idealSummatory` as a sum over
`PaperLib.IsDedekindDomain.idealsLE`. -/
@[simp, grind =]
theorem idealSummatory_apply (w : (Ideal D)⁰ → ℝ) (x : ℝ) :
    idealSummatory D w x = ∑ I ∈ idealsLE D x, w I :=
  TauCeti.summatory_apply _ w x

/-- Inclusive summatory function of a real weight on height-one primes of `D`. -/
noncomputable def primeSummatory (w : HeightOneSpectrum D → ℝ) (x : ℝ) : ℝ :=
  TauCeti.summatory (fun P : HeightOneSpectrum D ↦ Ideal.absNorm P.asIdeal) w x

/-- Definitional equality for `PaperLib.IsDedekindDomain.primeSummatory`. -/
theorem primeSummatory_def (w : HeightOneSpectrum D → ℝ) (x : ℝ) :
    primeSummatory D w x =
      TauCeti.summatory (fun P : HeightOneSpectrum D ↦ Ideal.absNorm P.asIdeal) w x := by rfl

/-- Evaluation of `PaperLib.IsDedekindDomain.primeSummatory` as a sum over
`PaperLib.IsDedekindDomain.primesLE`. -/
@[simp, grind =]
theorem primeSummatory_apply (w : HeightOneSpectrum D → ℝ) (x : ℝ) :
    primeSummatory D w x = ∑ P ∈ primesLE D x, w P :=
  TauCeti.summatory_apply _ w x

/-- Inclusive summatory function of a real weight on prime-power ideals of `D`. -/
noncomputable def primePowerSummatory (w : PrimeIdealPow D → ℝ) (x : ℝ) : ℝ :=
  TauCeti.summatory (fun A : PrimeIdealPow D ↦ Ideal.absNorm (A : Ideal D)) w x

/-- Definitional equality for `PaperLib.IsDedekindDomain.primePowerSummatory`. -/
theorem primePowerSummatory_def (w : PrimeIdealPow D → ℝ) (x : ℝ) :
    primePowerSummatory D w x =
      TauCeti.summatory (fun A : PrimeIdealPow D ↦ Ideal.absNorm (A : Ideal D)) w x := by rfl

/-- Evaluation of `PaperLib.IsDedekindDomain.primePowerSummatory` as a sum over
`PaperLib.IsDedekindDomain.primePowersLE`. -/
@[simp, grind =]
theorem primePowerSummatory_apply (w : PrimeIdealPow D → ℝ) (x : ℝ) :
    primePowerSummatory D w x = ∑ A ∈ primePowersLE D x, w A :=
  TauCeti.summatory_apply _ w x

end PrimePowerCounting

section PrimePowersLEMem

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- Membership characterization for `PaperLib.IsDedekindDomain.primePowersLE`. -/
@[simp, grind =]
theorem mem_primePowersLE {x : ℝ} {A : PrimeIdealPow D} :
    A ∈ primePowersLE D x ↔ (Ideal.absNorm (A : Ideal D) : ℝ) ≤ x :=
  TauCeti.mem_normLE _

/-- Membership in `primePowersLE` expressed via base norm and exponent. -/
theorem mem_primePowersLE_iff {x : ℝ} {A : PrimeIdealPow D} :
    A ∈ primePowersLE D x ↔
      ((Ideal.absNorm (primePowerBase A).asIdeal : ℝ)) ^ primePowerExponent A ≤ x := by
  rw [mem_primePowersLE, absNorm_eq_absNorm_primePowerBase_pow, Nat.cast_pow]

private theorem card_mul_log_absNorm_le_of_base_eq {x : ℝ} (hx : 1 ≤ x)
    {P : HeightOneSpectrum D} {F : Finset (PrimeIdealPow D)}
    (hF : ∀ A ∈ F, ((Ideal.absNorm P.asIdeal : ℝ)) ^ primePowerExponent A ≤ x)
    (hbase : ∀ A ∈ F, primePowerBase A = P) :
    (F.card : ℝ) * Real.log (Ideal.absNorm P.asIdeal) ≤ Real.log x := by
  classical
  have hP2 : (2 : ℝ) ≤ Ideal.absNorm P.asIdeal := two_le_absNorm_asIdeal_real P
  have hLpos : 0 < Real.log (Ideal.absNorm P.asIdeal) := Real.log_pos (by linarith)
  have hexpbound : ∀ A ∈ F,
      primePowerExponent A ∈ Finset.Icc 1 ⌊Real.log x / Real.log (Ideal.absNorm P.asIdeal)⌋₊ := by
    intro A hA
    have hlog : (primePowerExponent A : ℝ) * Real.log (Ideal.absNorm P.asIdeal) ≤ Real.log x :=
      Real.le_log_of_pow_le (by linarith) (hF A hA)
    exact Finset.mem_Icc.mpr
      ⟨primePowerExponent_pos A, Nat.le_floor ((le_div_iff₀ hLpos).mpr hlog)⟩
  have hcard : F.card ≤ ⌊Real.log x / Real.log (Ideal.absNorm P.asIdeal)⌋₊ := by
    refine le_trans (Finset.card_le_card_of_injOn primePowerExponent hexpbound ?_) ?_
    · exact fun A hA B hB h ↦
        idealPrimePower_eq_of_base_eq_of_exponent_eq ((hbase A hA).trans (hbase B hB).symm) h
    · rw [Nat.card_Icc]; omega
  calc (F.card : ℝ) * Real.log (Ideal.absNorm P.asIdeal)
      ≤ (⌊Real.log x / Real.log (Ideal.absNorm P.asIdeal)⌋₊ : ℝ) *
          Real.log (Ideal.absNorm P.asIdeal) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hLpos.le
    _ ≤ Real.log x := by
        rw [← le_div_iff₀ hLpos]
        exact Nat.floor_le (div_nonneg (Real.log_nonneg hx) hLpos.le)

end PrimePowersLEMem

/-- There are at most as many prime-power ideals as nonzero ideals below any cutoff. -/
theorem card_primePowersLE_le_idealCount (D : Type*) [CommRing D] [IsDedekindDomain D]
    [Ring.HasFiniteQuotients D] (x : ℝ) :
    (primePowersLE D x).card ≤ idealCount D x := by
  rw [idealCount_def]
  exact Finset.card_le_card_of_injOn (fun A : PrimeIdealPow D ↦ (A : (Ideal D)⁰))
    (fun A hA ↦ mem_idealsLE.mpr (mem_primePowersLE.mp hA))
    (fun _ _ _ _ h ↦ Subtype.ext h)

/-! ### Ideal von Mangoldt function and Chebyshev functions -/

section VonMangoldt

variable {D : Type*} [CommRing D] [IsDedekindDomain D]

variable (D) in
/-- The real-valued ideal von Mangoldt function on `(Ideal D)⁰`: equal to
`Real.log (Ideal.absNorm (primePowerBase ⟨I, hI⟩).asIdeal)` when `hI : IsPrimePow (I : Ideal D)`,
and `0` otherwise. -/
noncomputable def idealVonMangoldt (I : (Ideal D)⁰) : ℝ := by
  classical
  exact if hI : IsPrimePow (I : Ideal D) then
    Real.log (Ideal.absNorm (primePowerBase (⟨I, hI⟩ : PrimeIdealPow D)).asIdeal)
  else 0

/-- Definitional equality for `PaperLib.IsDedekindDomain.idealVonMangoldt`. -/
theorem idealVonMangoldt_def (I : (Ideal D)⁰) :
    idealVonMangoldt D I = by
      classical
      exact if hI : IsPrimePow (I : Ideal D) then
        Real.log (Ideal.absNorm (primePowerBase (⟨I, hI⟩ : PrimeIdealPow D)).asIdeal)
      else 0 := by rfl

/-- The ideal von Mangoldt function is nonnegative. -/
theorem idealVonMangoldt_nonneg (I : (Ideal D)⁰) : 0 ≤ idealVonMangoldt D I := by
  classical
  rw [idealVonMangoldt_def]
  split_ifs with hI
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

/-- Choice-free evaluation of `PaperLib.IsDedekindDomain.idealVonMangoldt` at any prime power
`P ^ k = I` with `P` prime and `k > 0`. -/
theorem idealVonMangoldt_of_eq_prime_pow {I : (Ideal D)⁰} {P : Ideal D} (hP : Prime P)
    {k : ℕ} (hk : 0 < k) (hpow : P ^ k = (I : Ideal D)) :
    idealVonMangoldt D I = Real.log (Ideal.absNorm P) := by
  classical
  have hI : IsPrimePow (I : Ideal D) := ⟨P, k, hP, hk, hpow⟩
  rw [idealVonMangoldt_def, dite_eq_left hI, primePowerBase_asIdeal_eq hP hpow]

/-- Evaluation of `PaperLib.IsDedekindDomain.idealVonMangoldt` on `P.primeIdealPow k` for
`0 < k`. -/
theorem idealVonMangoldt_of_pow (P : HeightOneSpectrum D) {k : ℕ} (hk : 0 < k) :
    idealVonMangoldt D (P.primeIdealPow k) = Real.log (Ideal.absNorm P.asIdeal) :=
  idealVonMangoldt_of_eq_prime_pow (Ideal.prime_of_isPrime P.ne_bot P.isPrime) hk
    (HeightOneSpectrum.coe_primeIdealPow P k).symm

/-- The ideal von Mangoldt function vanishes away from prime-power ideals. -/
@[simp]
theorem idealVonMangoldt_eq_zero_of_not_isPrimePow {I : (Ideal D)⁰}
    (hI : ¬ IsPrimePow (I : Ideal D)) : idealVonMangoldt D I = 0 := by
  classical
  rw [idealVonMangoldt_def, dite_eq_right hI]

/-- The ideal von Mangoldt function vanishes at the unit ideal. -/
@[simp]
theorem idealVonMangoldt_one : idealVonMangoldt D 1 = 0 :=
  idealVonMangoldt_eq_zero_of_not_isPrimePow (by simpa using not_isPrimePow_one (R := Ideal D))

/-- The ideal von Mangoldt function is bounded above by `Real.log (Ideal.absNorm (I : Ideal D))`. -/
theorem idealVonMangoldt_le_log_absNorm (I : (Ideal D)⁰) :
    idealVonMangoldt D I ≤ Real.log (Ideal.absNorm (I : Ideal D)) := by
  by_cases hI : IsPrimePow (I : Ideal D)
  · let A : PrimeIdealPow D := ⟨I, hI⟩
    have hpow : (primePowerBase A).asIdeal ^ primePowerExponent A = (I : Ideal D) :=
      primePowerBase_pow_primePowerExponent A
    rw [idealVonMangoldt_of_eq_prime_pow (prime_primePowerBase A) (primePowerExponent_pos A) hpow,
      ← hpow, map_pow, Nat.cast_pow, Real.log_pow]
    exact le_mul_of_one_le_left (Real.log_natCast_nonneg _)
      (by exact_mod_cast primePowerExponent_pos A)
  · rw [idealVonMangoldt_eq_zero_of_not_isPrimePow hI]
    exact Real.log_natCast_nonneg _

end VonMangoldt

section ChebyshevFunctions

variable (D : Type*) [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- The norm-fiber sum of `idealVonMangoldt` at norm `n`. -/
noncomputable def idealVonMangoldtNormCoeff (n : ℕ) : ℝ :=
  ∑ I ∈ normFiber D n, idealVonMangoldt D I

/-- Definitional equality for `PaperLib.IsDedekindDomain.idealVonMangoldtNormCoeff`. -/
theorem idealVonMangoldtNormCoeff_def (n : ℕ) :
    idealVonMangoldtNormCoeff D n = ∑ I ∈ normFiber D n, idealVonMangoldt D I := by rfl

/-- The norm-fiber sum of `idealVonMangoldt` vanishes at `0`. -/
@[simp]
theorem idealVonMangoldtNormCoeff_zero : idealVonMangoldtNormCoeff D 0 = 0 := by
  rw [idealVonMangoldtNormCoeff_def, normFiber_zero, Finset.sum_empty]

/-- The norm-fiber sum of `idealVonMangoldt` vanishes at `1`. -/
@[simp]
theorem idealVonMangoldtNormCoeff_one : idealVonMangoldtNormCoeff D 1 = 0 := by
  rw [idealVonMangoldtNormCoeff_def, normFiber_one, Finset.sum_singleton, idealVonMangoldt_one]

/-- Each norm-fiber sum of `idealVonMangoldt` is nonnegative. -/
theorem idealVonMangoldtNormCoeff_nonneg (n : ℕ) : 0 ≤ idealVonMangoldtNormCoeff D n :=
  Finset.sum_nonneg fun I _ ↦ idealVonMangoldt_nonneg I

/-- Chebyshev's ideal summatory function $\psi_D(x) = \sum_{N(I) \le x} \Lambda_D(I)$. -/
noncomputable def idealPsi (x : ℝ) : ℝ :=
  idealSummatory D (idealVonMangoldt D) x

/-- Definitional equality for `PaperLib.IsDedekindDomain.idealPsi`. -/
theorem idealPsi_def (x : ℝ) :
    idealPsi D x = idealSummatory D (idealVonMangoldt D) x := by rfl

/-- Evaluation of `PaperLib.IsDedekindDomain.idealPsi` over `PaperLib.IsDedekindDomain.idealsLE`.
-/
theorem idealPsi_apply (x : ℝ) :
    idealPsi D x = ∑ I ∈ idealsLE D x, idealVonMangoldt D I := by
  rw [idealPsi_def, idealSummatory_apply]

/-- Chebyshev's `ψ_D` expressed as a sum over `PaperLib.IsDedekindDomain.primePowersLE`. -/
theorem idealPsi_eq_primePowerSummatory (x : ℝ) :
    idealPsi D x =
      primePowerSummatory D (fun A ↦ Real.log (Ideal.absNorm (primePowerBase A).asIdeal)) x := by
  classical
  have hmem {I : (Ideal D)⁰} :
      I ∈ (primePowersLE D x).image (fun A : PrimeIdealPow D ↦ (A : (Ideal D)⁰)) ↔
        IsPrimePow (I : Ideal D) ∧ (Ideal.absNorm (I : Ideal D) : ℝ) ≤ x := by
    simp only [Finset.mem_image, mem_primePowersLE]
    exact ⟨fun ⟨A, hA, hAI⟩ ↦ ⟨hAI ▸ A.property, hAI ▸ hA⟩, fun ⟨h, hI⟩ ↦ ⟨⟨I, h⟩, hI, rfl⟩⟩
  rw [idealPsi_apply, primePowerSummatory_apply]
  calc ∑ I ∈ idealsLE D x, idealVonMangoldt D I
      = ∑ I ∈ (primePowersLE D x).image (fun A : PrimeIdealPow D ↦ (A : (Ideal D)⁰)),
          idealVonMangoldt D I := by
        refine (Finset.sum_subset (fun I hI ↦ mem_idealsLE.mpr (hmem.mp hI).2)
          fun I hI hI' ↦ idealVonMangoldt_eq_zero_of_not_isPrimePow
            fun h ↦ hI' (hmem.mpr ⟨h, mem_idealsLE.mp hI⟩)).symm
    _ = ∑ A ∈ primePowersLE D x, idealVonMangoldt D (A : (Ideal D)⁰) :=
        Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h
    _ = ∑ A ∈ primePowersLE D x, Real.log (Ideal.absNorm (primePowerBase A).asIdeal) :=
        Finset.sum_congr rfl fun A _ ↦ idealVonMangoldt_of_eq_prime_pow
          (prime_primePowerBase A) (primePowerExponent_pos A)
          (primePowerBase_pow_primePowerExponent A)

/-- Chebyshev's `ψ_D` is nonnegative. -/
theorem idealPsi_nonneg (x : ℝ) : 0 ≤ idealPsi D x :=
  TauCeti.summatory_nonneg _ idealVonMangoldt_nonneg x

/-- Chebyshev's `ψ_D` is monotone in the cutoff. -/
theorem idealPsi_mono : Monotone (idealPsi D) :=
  TauCeti.summatory_mono _ idealVonMangoldt_nonneg

/-- Below `2`, Chebyshev's `ψ_D` vanishes. -/
theorem idealPsi_eq_zero_of_lt_two {x : ℝ} (hx : x < 2) : idealPsi D x = 0 := by
  rw [idealPsi_eq_primePowerSummatory, primePowerSummatory_apply,
    primePowersLE_def, TauCeti.normLE_eq_empty_of_lt _ two_le_absNorm_primeIdealPow_real hx,
    Finset.sum_empty]

/-- Chebyshev's prime summatory function $\vartheta_D(x) = \sum_{N(\mathfrak{p}) \le x}
\log N(\mathfrak{p})$. -/
noncomputable def idealTheta (x : ℝ) : ℝ :=
  primeSummatory D (fun P ↦ Real.log (Ideal.absNorm P.asIdeal)) x

/-- Definitional equality for `PaperLib.IsDedekindDomain.idealTheta`. -/
theorem idealTheta_def (x : ℝ) :
    idealTheta D x = primeSummatory D (fun P ↦ Real.log (Ideal.absNorm P.asIdeal)) x := by rfl

/-- Evaluation of `PaperLib.IsDedekindDomain.idealTheta` over
`PaperLib.IsDedekindDomain.primesLE`. -/
theorem idealTheta_apply (x : ℝ) :
    idealTheta D x = ∑ P ∈ primesLE D x, Real.log (Ideal.absNorm P.asIdeal) := by
  rw [idealTheta_def, primeSummatory_apply]

/-- Chebyshev's `ϑ_D` is nonnegative. -/
theorem idealTheta_nonneg (x : ℝ) : 0 ≤ idealTheta D x :=
  TauCeti.summatory_nonneg _ (fun _ ↦ Real.log_natCast_nonneg _) x

/-- Chebyshev's `ϑ_D` is monotone in the cutoff. -/
theorem idealTheta_mono : Monotone (idealTheta D) :=
  TauCeti.summatory_mono _ (fun _ ↦ Real.log_natCast_nonneg _)

/-- Below `2`, Chebyshev's `ϑ_D` vanishes. -/
theorem idealTheta_eq_zero_of_lt_two {x : ℝ} (hx : x < 2) : idealTheta D x = 0 := by
  rw [idealTheta_apply, primesLE_eq_empty_of_lt_two D hx, Finset.sum_empty]

/-- Chebyshev's `ϑ_D` is bounded above by `ψ_D`. -/
theorem idealTheta_le_idealPsi (x : ℝ) : idealTheta D x ≤ idealPsi D x := by
  classical
  rw [idealTheta_apply, idealPsi_apply]
  have himg : ∑ P ∈ primesLE D x, Real.log (Ideal.absNorm P.asIdeal) =
      ∑ I ∈ (primesLE D x).image (fun P : HeightOneSpectrum D ↦ P.primeIdealPow 1),
        idealVonMangoldt D I := by
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun P _ ↦ (idealVonMangoldt_of_pow P zero_lt_one).symm
    · exact fun P _ Q _ hPQ ↦ HeightOneSpectrum.primeIdealPow_one_injective hPQ
  rw [himg]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun I _ _ ↦ idealVonMangoldt_nonneg I
  intro I hI
  obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hI
  rw [mem_idealsLE, HeightOneSpectrum.coe_primeIdealPow, pow_one]
  exact mem_primesLE.mp hP

/-- Regrouping `idealPsi` by absolute norm into partial sums of `idealVonMangoldtNormCoeff`. -/
theorem idealPsi_eq_sum_Icc_idealVonMangoldtNormCoeff (x : ℝ) :
    idealPsi D x = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, idealVonMangoldtNormCoeff D k := by
  classical
  rcases lt_or_ge x 1 with hx | hx
  · rw [idealPsi_eq_zero_of_lt_two D (hx.trans one_lt_two), Nat.floor_eq_zero.mpr hx]
    simp
  · rw [idealPsi_apply]
    have hmaps : ∀ I ∈ idealsLE D x, Ideal.absNorm (I : Ideal D) ∈ Finset.Icc 1 ⌊x⌋₊ :=
      fun I hI ↦ Finset.mem_Icc.mpr
        ⟨Ideal.absNorm_pos_of_nonZeroDivisors I, Nat.le_floor (mem_idealsLE.mp hI)⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (idealVonMangoldt D)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [idealVonMangoldtNormCoeff_def]
    congr 1
    ext I
    simp only [Finset.mem_filter, mem_idealsLE, mem_normFiber]
    refine ⟨fun hI ↦ hI.2, fun hI ↦ ⟨?_, hI⟩⟩
    rw [hI]
    exact (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (Nat.floor_le (zero_le_one.trans hx))

/-- Bounding the higher prime-power gap `ψ_D(x) - ϑ_D(x)` by `idealCount D √x · log x`. -/
theorem idealPsi_sub_idealTheta_le {x : ℝ} (hx : 1 ≤ x) :
    idealPsi D x - idealTheta D x ≤ (idealCount D (Real.sqrt x) : ℝ) * Real.log x := by
  classical
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  let ofP : HeightOneSpectrum D → PrimeIdealPow D := fun P ↦
    ⟨P.primeIdealPow 1, P.asIdeal, 1, Ideal.prime_of_isPrime P.ne_bot P.isPrime,
      zero_lt_one, by simp⟩
  set T := (primePowersLE D x).filter (fun A : PrimeIdealPow D ↦ 2 ≤ primePowerExponent A)
    with hTdef
  have hprime :
      (primePowersLE D x).filter (fun A : PrimeIdealPow D ↦ ¬ 2 ≤ primePowerExponent A) =
        (primesLE D x).image ofP := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_image, mem_primePowersLE, mem_primesLE, not_le]
    constructor
    · rintro ⟨hle, hlt⟩
      have hexp1 : primePowerExponent A = 1 := by have := primePowerExponent_pos A; omega
      refine ⟨primePowerBase A, ?_, Subtype.ext (Subtype.ext ?_)⟩
      · rwa [absNorm_eq_absNorm_primePowerBase_pow, hexp1, pow_one] at hle
      · rw [HeightOneSpectrum.coe_primeIdealPow, pow_one,
          ← primePowerBase_pow_primePowerExponent A, hexp1, pow_one]
    · rintro ⟨P, hPle, rfl⟩
      have hPprime : Prime (P.primeIdealPow 1 : Ideal D) := by
        simpa using Ideal.prime_of_isPrime P.ne_bot P.isPrime
      have hexp : primePowerExponent (ofP P) = 1 :=
        (primePowerExponent_eq_one_iff (ofP P)).mpr hPprime
      exact ⟨by simpa [ofP] using hPle, by omega⟩
  have htheta_sum :
      idealTheta D x =
        ∑ A ∈ (primePowersLE D x).filter
          (fun A : PrimeIdealPow D ↦ ¬ 2 ≤ primePowerExponent A),
          Real.log (Ideal.absNorm (primePowerBase A).asIdeal) := by
    rw [idealTheta_apply, hprime, Finset.sum_image]
    · refine Finset.sum_congr rfl fun P _ ↦ ?_
      have hbase : primePowerBase (ofP P) = P := HeightOneSpectrum.ext
        (primePowerBase_asIdeal_eq (Ideal.prime_of_isPrime P.ne_bot P.isPrime)
          (k := 1) (by simp [ofP]))
      rw [hbase]
    · exact fun P _ Q _ hPQ ↦
        HeightOneSpectrum.primeIdealPow_one_injective (congrArg Subtype.val hPQ)
  have hdiff : idealPsi D x - idealTheta D x =
      ∑ A ∈ T, Real.log (Ideal.absNorm (primePowerBase A).asIdeal) := by
    rw [idealPsi_eq_primePowerSummatory, primePowerSummatory_apply, htheta_sum, hTdef,
      ← Finset.sum_filter_add_sum_filter_not (primePowersLE D x)
        (fun A : PrimeIdealPow D ↦ 2 ≤ primePowerExponent A), add_sub_cancel_right]
  have hmaps : ∀ A ∈ T, primePowerBase A ∈ primesLE D (Real.sqrt x) := by
    intro A hA
    rw [hTdef, Finset.mem_filter] at hA
    have hq : (2 : ℝ) ≤ Ideal.absNorm (primePowerBase A).asIdeal := two_le_absNorm_asIdeal_real _
    rw [mem_primesLE, Real.le_sqrt (by linarith) hx0.le]
    exact le_trans (pow_le_pow_right₀ (by linarith) hA.2) (mem_primePowersLE_iff.mp hA.1)
  have hfib : idealPsi D x - idealTheta D x ≤ (primeCount D (Real.sqrt x) : ℝ) * Real.log x := by
    rw [hdiff, ← Finset.sum_fiberwise_of_maps_to' hmaps
      (fun P ↦ Real.log (Ideal.absNorm P.asIdeal)), primeCount_def]
    refine (Finset.sum_le_card_nsmul _ _ (Real.log x) ?_).trans_eq (by rw [nsmul_eq_mul])
    intro P _
    rw [Finset.sum_const, nsmul_eq_mul]
    refine card_mul_log_absNorm_le_of_base_eq hx (fun A hA ↦ ?_)
      (fun A hA ↦ (Finset.mem_filter.mp hA).2)
    have hAT := (Finset.mem_filter.mp hA).1
    rw [hTdef, Finset.mem_filter] at hAT
    have hle := mem_primePowersLE_iff.mp hAT.1
    rwa [(Finset.mem_filter.mp hA).2] at hle
  exact hfib.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast primeCount_le_idealCount D (Real.sqrt x)) (Real.log_nonneg hx))

end ChebyshevFunctions

/-! ### Canonical `ArithmeticSemigroup` instance on `(Ideal D)⁰` -/

section ArithmeticSemigroupBridge

/-- Canonical `NumberTheory.ArithmeticSemigroup` structure on `(Ideal D)⁰` with prime generators
`{I : (Ideal D)⁰ | Prime (I : Ideal D)}` and real-valued norm `Ideal.absNorm (I : Ideal D)`. -/
@[expose] noncomputable def idealArithmeticSemigroup (D : Type*) [CommRing D] [IsDedekindDomain D]
    [Ring.HasFiniteQuotients D] : NumberTheory.ArithmeticSemigroup ((Ideal D)⁰) where
  primes := {I : (Ideal D)⁰ | Prime (I : Ideal D)}
  norm I := (Ideal.absNorm (I : Ideal D) : ℝ)
  norm_one := by simp
  one_lt_norm_prime {p} hp := by
    let P : HeightOneSpectrum D :=
      ⟨(p : Ideal D), Ideal.isPrime_of_prime hp, nonZeroDivisors.coe_ne_zero p⟩
    simpa using one_lt_two.trans_le (two_le_absNorm_asIdeal_real P)
  norm_mul f g := by rw [Submonoid.coe_mul, map_mul, Nat.cast_mul]
  finite_norm_le x := by
    have hset : {I : (Ideal D)⁰ | (Ideal.absNorm (I : Ideal D) : ℝ) ≤ x} =
        (idealsLE D x : Set ((Ideal D)⁰)) := by
      ext I
      exact mem_idealsLE.symm
    rw [hset]
    exact (idealsLE D x).finite_toSet
  bijective_factorization := by
    classical
    let Pset : Set ((Ideal D)⁰) := {I : (Ideal D)⁰ | Prime (I : Ideal D)}
    let normFn : (Ideal D)⁰ → ℝ := fun I ↦ (Ideal.absNorm (I : Ideal D) : ℝ)
    have h1 : normFn 1 = 1 := by simp [normFn]
    have hp1 : ∀ {p : (Ideal D)⁰}, p ∈ Pset → 1 < normFn p := fun {p} hp ↦ by
      let P : HeightOneSpectrum D :=
        ⟨(p : Ideal D), Ideal.isPrime_of_prime hp, nonZeroDivisors.coe_ne_zero p⟩
      simpa [normFn] using (one_lt_two.trans_le (two_le_absNorm_asIdeal_real P))
    have hmul : ∀ f g : (Ideal D)⁰, normFn (f * g) = normFn f * normFn g := fun f g ↦ by
      simp [normFn, Submonoid.coe_mul, map_mul]
    refine (NumberTheory.ArithmeticSemigroup.bijective_factorization_iff_unique_prime_prod Pset
      normFn h1 hp1 hmul).mpr fun I hI1 ↦ ?_
    obtain ⟨S, e, hI⟩ := Ideal.exists_eq_prod_pow (nonZeroDivisors.coe_ne_zero I)
    let toH : Pset → HeightOneSpectrum D :=
      fun p ↦ ⟨(p.val : Ideal D), Ideal.isPrime_of_prime p.property, nonZeroDivisors.coe_ne_zero
          p.val⟩
    let ofH : HeightOneSpectrum D → Pset :=
      fun P ↦ ⟨⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩,
        Ideal.prime_of_isPrime P.ne_bot P.isPrime⟩
    let s : Finset Pset := (S.filter fun P ↦ 0 < e P).image ofH
    let a : Pset → ℕ := fun p ↦ if toH p ∈ S then e (toH p) else 0
    have ha1 : ∀ p ∈ s, 1 ≤ a p := by
      intro p hp
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hp
      rw [Finset.mem_filter] at hP
      simp only [a, toH, ofH, hP.1, ↓reduceIte]
      exact hP.2
    have ha0 : ∀ p ∉ s, a p = 0 := by
      intro p hp
      dsimp only [a]
      split_ifs with hS
      · by_contra hne
        apply hp
        exact Finset.mem_image.mpr
          ⟨toH p, Finset.mem_filter.mpr ⟨hS, Nat.pos_of_ne_zero hne⟩, rfl⟩
      · rfl
    have hprod : (∏ p ∈ s, (p : (Ideal D)⁰) ^ a p) = I := by
      have hinj : Set.InjOn ofH (S.filter fun P ↦ 0 < e P) := fun P _ Q _ hPQ ↦
        HeightOneSpectrum.ext (congrArg (fun x : Pset ↦ (x.val : Ideal D)) hPQ)
      refine Subtype.ext ?_
      rw [Submonoid.coe_finsetProd, Finset.prod_image hinj]
      calc ∏ P ∈ S.filter fun P ↦ 0 < e P, ((ofH P : (Ideal D)⁰) : Ideal D) ^ a (ofH P)
          = ∏ P ∈ S.filter fun P ↦ 0 < e P, P.asIdeal ^ e P := by
            refine Finset.prod_congr rfl fun P hP ↦ ?_
            rw [Finset.mem_filter] at hP
            simp only [ofH, a, toH, hP.1, ↓reduceIte]
        _ = ∏ P ∈ S, P.asIdeal ^ e P :=
            Finset.prod_filter_of_ne fun P _ hne ↦ by
              by_contra hpos
              exact hne (by rw [Nat.eq_zero_of_not_pos hpos, pow_zero])
        _ = (I : Ideal D) := hI.symm
    have hsne : s.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hemp
      apply hI1
      rw [← hprod, hemp, Finset.prod_empty]
    refine ⟨s, a, hsne, ha1, ha0, hprod, fun s' a' _ ha'1 ha'0 hprod' ↦ ?_⟩
    have hnotdvd (p : Pset) (t : Finset Pset) (c : Pset → ℕ) :
        ¬ ((p : (Ideal D)⁰) : Ideal D) ∣
          ∏ q ∈ t.erase p, ((q : (Ideal D)⁰) : Ideal D) ^ c q := by
      have hind : ∀ u : Finset Pset, p ∉ u →
          ¬ ((p : (Ideal D)⁰) : Ideal D) ∣
            ∏ q ∈ u, ((q : (Ideal D)⁰) : Ideal D) ^ c q := by
        intro u hu
        induction u using Finset.induction_on with
        | empty =>
          rw [Finset.prod_empty]
          intro hd
          exact p.property.not_isUnit (isUnit_of_dvd_one hd)
        | @insert q u hqu ih =>
          rw [Finset.prod_insert hqu]
          intro hd
          rcases p.property.dvd_mul.mp hd with hdq | hdu
          · have hqp : (p.val : Ideal D) = (q.val : Ideal D) :=
              (prime_dvd_prime_iff_eq p.property q.property).mp
                  (Prime.dvd_of_dvd_pow p.property hdq)
            exact hu (Subtype.ext (Subtype.ext hqp) ▸ Finset.mem_insert_self q u)
          · exact ih (fun hp ↦ hu (Finset.mem_insert_of_mem hp)) hdu
      exact hind (t.erase p) (Finset.notMem_erase p t)
    have hsplit (p : Pset) (t : Finset Pset) (c : Pset → ℕ) (hc0 : ∀ q ∉ t, c q = 0) :
        (∏ q ∈ t, ((q : (Ideal D)⁰) : Ideal D) ^ c q) =
          ((p : (Ideal D)⁰) : Ideal D) ^ c p *
            ∏ q ∈ t.erase p, ((q : (Ideal D)⁰) : Ideal D) ^ c q := by
      by_cases hp : p ∈ t
      · exact (Finset.mul_prod_erase t (fun q ↦ ((q : (Ideal D)⁰) : Ideal D) ^ c q) hp).symm
      · rw [hc0 p hp, pow_zero, Ideal.one_eq_top, Ideal.top_mul, Finset.erase_eq_of_notMem hp]
    have ha_eq : a' = a := by
      funext p
      have heq : ((p : (Ideal D)⁰) : Ideal D) ^ a' p *
            ∏ q ∈ s'.erase p, ((q : (Ideal D)⁰) : Ideal D) ^ a' q =
          ((p : (Ideal D)⁰) : Ideal D) ^ a p *
            ∏ q ∈ s.erase p, ((q : (Ideal D)⁰) : Ideal D) ^ a q := by
        rw [← hsplit p s' a' ha'0, ← hsplit p s a ha0]
        have h1' : (∏ q ∈ s', ((q : (Ideal D)⁰) : Ideal D) ^ a' q) = (I : Ideal D) := by
          simpa [Submonoid.coe_finsetProd] using congrArg Subtype.val hprod'
        have h2' : (∏ q ∈ s, ((q : (Ideal D)⁰) : Ideal D) ^ a q) = (I : Ideal D) := by
          simpa [Submonoid.coe_finsetProd] using congrArg Subtype.val hprod
        exact h1'.trans h2'.symm
      exact (Ideal.eq_and_eq_of_pow_mul_eq_pow_mul (nonZeroDivisors.coe_ne_zero p.val)
        (hnotdvd p s' a') (hnotdvd p s a) heq).1
    refine ⟨?_, ha_eq⟩
    ext p
    constructor
    · intro hp
      have hpos : 0 < a p := ha_eq ▸ ha'1 p hp
      by_contra hns
      exact hpos.ne' (ha0 p hns)
    · intro hp
      have hpos : 0 < a' p := ha_eq ▸ ha1 p hp
      by_contra hns
      exact hpos.ne' (ha'0 p hns)

section BridgeLemmas

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- Membership in `(idealArithmeticSemigroup D).primes` is primality of the underlying ideal. -/
@[simp]
theorem idealArithmeticSemigroup_primes (I : (Ideal D)⁰) :
    I ∈ (idealArithmeticSemigroup D).primes ↔ Prime (I : Ideal D) :=
  Iff.rfl

/-- Norm evaluation for `PaperLib.IsDedekindDomain.idealArithmeticSemigroup`. -/
@[simp]
theorem idealArithmeticSemigroup_norm (I : (Ideal D)⁰) :
    (idealArithmeticSemigroup D).norm I = (Ideal.absNorm (I : Ideal D) : ℝ) :=
  rfl

/-- Canonical equivalence between `HeightOneSpectrum D` and
`(idealArithmeticSemigroup D).primes`. -/
@[expose] def heightOneSpectrumEquivPrimes (D : Type*) [CommRing D] [IsDedekindDomain D]
    [Ring.HasFiniteQuotients D] :
    HeightOneSpectrum D ≃ (idealArithmeticSemigroup D).primes where
  toFun P := ⟨⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩,
    Ideal.prime_of_isPrime P.ne_bot P.isPrime⟩
  invFun p := ⟨(p.val : Ideal D), Ideal.isPrime_of_prime p.property, nonZeroDivisors.coe_ne_zero
      p.val⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward coercion of `heightOneSpectrumEquivPrimes`. -/
@[simp]
theorem heightOneSpectrumEquivPrimes_coe (P : HeightOneSpectrum D) :
    ((heightOneSpectrumEquivPrimes D P : (idealArithmeticSemigroup D).primes) : (Ideal D)⁰) =
      ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩ :=
  rfl

/-- Inverse evaluation of `heightOneSpectrumEquivPrimes`. -/
@[simp]
theorem heightOneSpectrumEquivPrimes_symm_asIdeal
    (p : (idealArithmeticSemigroup D).primes) :
    ((heightOneSpectrumEquivPrimes D).symm p).asIdeal = (p.val : Ideal D) :=
  rfl

/-- Bounded-norm ideal finsets coincide with `(idealArithmeticSemigroup D).elemFinset`. -/
theorem idealArithmeticSemigroup_elemFinset (x : ℝ) :
    (idealArithmeticSemigroup D).elemFinset x = idealsLE D x := by
  ext I
  simp [NumberTheory.ArithmeticSemigroup.mem_elemFinset, mem_idealsLE]

/-- `elemCount` on `idealArithmeticSemigroup D` agrees with `idealCount D`. -/
theorem idealArithmeticSemigroup_elemCount (x : ℝ) :
    (idealArithmeticSemigroup D).elemCount x = idealCount D x := by
  rw [NumberTheory.ArithmeticSemigroup.elemCount_def, idealArithmeticSemigroup_elemFinset,
    idealCount_def]

/-- Reindexing finite sums over `(idealArithmeticSemigroup D).primeFinset x` onto
`primesLE D x`. -/
theorem sum_idealArithmeticSemigroup_primeFinset_eq {M : Type*} [AddCommMonoid M]
    (f : (Ideal D)⁰ → M) (x : ℝ) :
    ∑ p ∈ (idealArithmeticSemigroup D).primeFinset x, f p =
      ∑ P ∈ primesLE D x, f ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩ := by
  classical
  let g : HeightOneSpectrum D → (Ideal D)⁰ :=
    fun P ↦ ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩
  have himg : (primesLE D x).image g = (idealArithmeticSemigroup D).primeFinset x := by
    ext p
    simp only [Finset.mem_image, mem_primesLE, NumberTheory.ArithmeticSemigroup.mem_primeFinset,
      idealArithmeticSemigroup_primes, idealArithmeticSemigroup_norm, g]
    constructor
    · rintro ⟨P, hPx, rfl⟩
      exact ⟨Ideal.prime_of_isPrime P.ne_bot P.isPrime, hPx⟩
    · rintro ⟨hp, hpx⟩
      exact ⟨⟨(p : Ideal D), Ideal.isPrime_of_prime hp, nonZeroDivisors.coe_ne_zero p⟩, hpx, rfl⟩
  rw [← himg, Finset.sum_image]
  exact fun _ _ _ _ h ↦ HeightOneSpectrum.ext (congrArg Subtype.val h)

/-- `primeCount` on `idealArithmeticSemigroup D` agrees with `primeCount D`. -/
theorem idealArithmeticSemigroup_primeCount (x : ℝ) :
    (idealArithmeticSemigroup D).primeCount x = primeCount D x := by
  rw [NumberTheory.ArithmeticSemigroup.primeCount_def, primeCount_def,
    Finset.card_eq_sum_ones, Finset.card_eq_sum_ones,
    sum_idealArithmeticSemigroup_primeFinset_eq]

/-- `vonMangoldt` on `idealArithmeticSemigroup D` agrees with `idealVonMangoldt D`. -/
theorem idealArithmeticSemigroup_vonMangoldt (I : (Ideal D)⁰) :
    (idealArithmeticSemigroup D).vonMangoldt I = idealVonMangoldt D I := by
  by_cases hI : IsPrimePow (I : Ideal D)
  · let A : PrimeIdealPow D := ⟨I, hI⟩
    let P := primePowerBase A
    let k := primePowerExponent A
    let p : (Ideal D)⁰ := ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩
    have hp : p ∈ (idealArithmeticSemigroup D).primes :=
      Ideal.prime_of_isPrime P.ne_bot P.isPrime
    have hpk : p ^ k = I := by
      refine Subtype.ext ?_
      rw [SubmonoidClass.coe_pow]
      exact primePowerBase_pow_primePowerExponent A
    have hvmI : idealVonMangoldt D I = Real.log (Ideal.absNorm P.asIdeal) :=
      idealVonMangoldt_of_eq_prime_pow (prime_primePowerBase A) (primePowerExponent_pos A)
        (primePowerBase_pow_primePowerExponent A)
    rw [hvmI, ← hpk,
      (idealArithmeticSemigroup D).vonMangoldt_prime_pow hp (primePowerExponent_pos A),
      idealArithmeticSemigroup_norm]
  · have hnot : ¬ ∃ p ∈ (idealArithmeticSemigroup D).primes, ∃ k : ℕ, 1 ≤ k ∧ p ^ k = I := by
      rintro ⟨p, hp, k, hk, rfl⟩
      exact hI ⟨(p : Ideal D), k, (idealArithmeticSemigroup_primes p).mp hp, hk, rfl⟩
    rw [(idealArithmeticSemigroup D).vonMangoldt_eq_zero_of_not_prime_pow hnot,
      idealVonMangoldt_eq_zero_of_not_isPrimePow hI]

/-- `chebyshevPsi` on `idealArithmeticSemigroup D` agrees with `idealPsi D`. -/
theorem idealArithmeticSemigroup_chebyshevPsi (x : ℝ) :
    (idealArithmeticSemigroup D).chebyshevPsi x = idealPsi D x := by
  rw [NumberTheory.ArithmeticSemigroup.chebyshevPsi_def, idealArithmeticSemigroup_elemFinset,
    idealPsi_apply]
  exact Finset.sum_congr rfl fun I _ ↦ idealArithmeticSemigroup_vonMangoldt I

/-- `chebyshevTheta` on `idealArithmeticSemigroup D` agrees with `idealTheta D`. -/
theorem idealArithmeticSemigroup_chebyshevTheta (x : ℝ) :
    (idealArithmeticSemigroup D).chebyshevTheta x = idealTheta D x := by
  rw [NumberTheory.ArithmeticSemigroup.chebyshevTheta_def, idealTheta_apply,
    sum_idealArithmeticSemigroup_primeFinset_eq]
  simp only [idealArithmeticSemigroup_norm]

end BridgeLemmas

end ArithmeticSemigroupBridge

/-! ### Ideal factorizations and the logarithmic divisor-sum identity -/

section DivisorSum

variable {D : Type*} [CommRing D] [IsDedekindDomain D]

/-- A nonzero ideal of `D` admits only finitely many factorizations into two nonzero ideals. -/
theorem finite_idealDivisorsAntidiagonal (I : (Ideal D)⁰) :
    {p : (Ideal D)⁰ × (Ideal D)⁰ | p.1 * p.2 = I}.Finite := by
  let hfin : Fintype {J : Ideal D // J ∣ (I : Ideal D)} :=
    UniqueFactorizationMonoid.fintypeSubtypeDvd _ (nonZeroDivisors.coe_ne_zero I)
  have hdvd : {J : Ideal D | J ∣ (I : Ideal D)}.Finite :=
    Set.Finite.ofFinset
      (Finset.univ.image (Subtype.val : {J : Ideal D // J ∣ (I : Ideal D)} → _)) (by simp)
  refine Set.Finite.of_finite_image (f := fun p : (Ideal D)⁰ × (Ideal D)⁰ ↦ (p.1 : Ideal D))
    (hdvd.subset ?_) ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(p.2 : Ideal D), by simpa using congrArg Subtype.val hp.symm⟩
  · rintro p hp q hq hpq
    have h1 : p.1 = q.1 := Subtype.ext hpq
    exact Prod.ext h1 (mul_left_cancel (a := p.1) (by rw [hp, ← hq, h1]))

/-- The antidiagonal of a nonzero ideal `I`: the finite set of pairs `(B, C)` of nonzero ideals
with `B * C = I`. -/
noncomputable def idealDivisorsAntidiagonal (I : (Ideal D)⁰) :
    Finset ((Ideal D)⁰ × (Ideal D)⁰) :=
  (finite_idealDivisorsAntidiagonal I).toFinset

/-- Definitional equality for `PaperLib.IsDedekindDomain.idealDivisorsAntidiagonal`. -/
theorem idealDivisorsAntidiagonal_def (I : (Ideal D)⁰) :
    idealDivisorsAntidiagonal I = (finite_idealDivisorsAntidiagonal I).toFinset := by rfl

/-- Membership characterization for `PaperLib.IsDedekindDomain.idealDivisorsAntidiagonal`. -/
@[simp, grind =]
theorem mem_idealDivisorsAntidiagonal {I : (Ideal D)⁰} {p : (Ideal D)⁰ × (Ideal D)⁰} :
    p ∈ idealDivisorsAntidiagonal I ↔ p.1 * p.2 = I := by
  simp [idealDivisorsAntidiagonal]

/-- The antidiagonal of the unit ideal is the singleton `{(1, 1)}`. -/
@[simp]
theorem idealDivisorsAntidiagonal_one :
    idealDivisorsAntidiagonal (1 : (Ideal D)⁰) = {(1, 1)} := by
  ext p
  simp only [mem_idealDivisorsAntidiagonal, Finset.mem_singleton, Prod.ext_iff]
  constructor
  · intro h
    have hmul : (p.1 : Ideal D) * (p.2 : Ideal D) = ⊤ := by
      simpa [Submonoid.coe_mul] using congrArg Subtype.val h
    exact ⟨Subtype.ext (by simpa [Ideal.one_eq_top] using top_unique (hmul ▸ Ideal.mul_le_left)),
      Subtype.ext (by simpa [Ideal.one_eq_top] using top_unique (hmul ▸ Ideal.mul_le_right))⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2, mul_one]

/-- The first component of a pair in `idealDivisorsAntidiagonal I` divides `I`. -/
theorem fst_dvd_of_mem_idealDivisorsAntidiagonal {I : (Ideal D)⁰} {p : (Ideal D)⁰ × (Ideal D)⁰}
    (hp : p ∈ idealDivisorsAntidiagonal I) : (p.1 : Ideal D) ∣ (I : Ideal D) :=
  ⟨(p.2 : Ideal D), by simpa using congrArg Subtype.val (mem_idealDivisorsAntidiagonal.mp hp).symm⟩

/-- The second component of a pair in `idealDivisorsAntidiagonal I` divides `I`. -/
theorem snd_dvd_of_mem_idealDivisorsAntidiagonal {I : (Ideal D)⁰} {p : (Ideal D)⁰ × (Ideal D)⁰}
    (hp : p ∈ idealDivisorsAntidiagonal I) : (p.2 : Ideal D) ∣ (I : Ideal D) :=
  ⟨(p.1 : Ideal D), by
    simpa [mul_comm] using congrArg Subtype.val (mem_idealDivisorsAntidiagonal.mp hp).symm⟩

/-- **Divisor-sum identity on `(Ideal D)⁰`**: summing `idealVonMangoldt D B` over factorizations
`B * C = I` recovers `Real.log (Ideal.absNorm (I : Ideal D))`, transferred from
`NumberTheory.ArithmeticSemigroup.sum_vonMangoldt_dvd_eq_log_norm`. -/
theorem sum_idealVonMangoldt_dvd_eq_log_absNorm [Ring.HasFiniteQuotients D] (I : (Ideal D)⁰) :
    ∑ p ∈ idealDivisorsAntidiagonal I, idealVonMangoldt D p.1 =
      Real.log (Ideal.absNorm (I : Ideal D)) := by
  classical
  let A := idealArithmeticSemigroup D
  have hdiv :
      (∑ p ∈ idealDivisorsAntidiagonal I, idealVonMangoldt D p.1) =
        ∑ d ∈ A.elemFinset (A.norm I) with d ∣ I, A.vonMangoldt d := by
    refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ fun p _ ↦
      (idealArithmeticSemigroup_vonMangoldt p.1).symm
    · intro p hp
      have hpI : p.1 * p.2 = I := mem_idealDivisorsAntidiagonal.mp hp
      rw [Finset.mem_filter, NumberTheory.ArithmeticSemigroup.mem_elemFinset]
      refine ⟨?_, ⟨p.2, hpI.symm⟩⟩
      calc A.norm p.1 ≤ A.norm p.1 * A.norm p.2 :=
            le_mul_of_one_le_right (A.norm_pos p.1).le (A.one_le_norm p.2)
        _ = A.norm I := by rw [← A.norm_mul, hpI]
    · intro p hp q hq hpq
      exact Prod.ext hpq (mul_left_cancel (a := p.1)
        ((mem_idealDivisorsAntidiagonal.mp hp).trans
          (hpq ▸ (mem_idealDivisorsAntidiagonal.mp hq).symm)))
    · intro d hd
      rw [Finset.mem_filter] at hd
      obtain ⟨c, hc⟩ := hd.2
      exact ⟨(d, c), mem_idealDivisorsAntidiagonal.mpr hc.symm, rfl⟩
  rw [hdiv, A.sum_vonMangoldt_dvd_eq_log_norm I, idealArithmeticSemigroup_norm]

end DivisorSum

/-! ### Knopfmacher's Axiom A and concrete witnesses -/

section AxiomADefs

variable (D : Type*) [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- **Knopfmacher's Axiom A** with exponent `ρ > 0`: there exist `κ > 0` and `η ∈ [0, ρ)` such
that `idealCount D x - κ * x ^ ρ = O(x ^ η)` as `x → ∞`. -/
def IsAxiomA (ρ : ℝ) : Prop :=
  0 < ρ ∧ ∃ κ > 0, ∃ η ∈ Set.Ico 0 ρ,
    (fun x : ℝ ↦ (idealCount D x : ℝ) - κ * x ^ ρ) =O[Filter.atTop] fun x ↦ x ^ η

/-- Definitional equality for `PaperLib.IsDedekindDomain.IsAxiomA`. -/
theorem isAxiomA_def (ρ : ℝ) :
    IsAxiomA D ρ = (0 < ρ ∧ ∃ κ > 0, ∃ η ∈ Set.Ico 0 ρ,
      (fun x : ℝ ↦ (idealCount D x : ℝ) - κ * x ^ ρ) =O[Filter.atTop] fun x ↦ x ^ η) := by rfl

/-- Characterization of `PaperLib.IsDedekindDomain.IsAxiomA`. -/
@[grind =]
theorem isAxiomA_iff (ρ : ℝ) :
    IsAxiomA D ρ ↔ 0 < ρ ∧ ∃ κ > 0, ∃ η ∈ Set.Ico 0 ρ,
      (fun x : ℝ ↦ (idealCount D x : ℝ) - κ * x ^ ρ) =O[Filter.atTop] fun x ↦ x ^ η :=
  Iff.rfl

/-- The limiting ideal-counting density constant $\kappa_D = \lim_{x \to \infty} N_D(x) / x^\rho$
under Axiom A with exponent `ρ`. -/
noncomputable def axiomAConstant (ρ : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop fun x : ℝ ↦ (idealCount D x : ℝ) / x ^ ρ

/-- Definitional equality for `PaperLib.IsDedekindDomain.axiomAConstant`. -/
theorem axiomAConstant_def (ρ : ℝ) :
    axiomAConstant D ρ =
      Filter.limUnder Filter.atTop fun x : ℝ ↦ (idealCount D x : ℝ) / x ^ ρ := by rfl

end AxiomADefs

section AxiomAProps

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- Whenever `(idealCount D x : ℝ) - κ * x ^ ρ = O(x ^ η)` with `η < ρ`, `axiomAConstant D ρ`
equals `κ`. -/
theorem IsAxiomA.axiomAConstant_eq_of_isBigO {ρ κ η : ℝ} (hηρ : η < ρ)
    (hO : (fun x : ℝ ↦ (idealCount D x : ℝ) - κ * x ^ ρ) =O[atTop] fun x ↦ x ^ η) :
    axiomAConstant D ρ = κ := by
  have ho_rpow : (fun x : ℝ ↦ x ^ η) =o[atTop] fun x : ℝ ↦ x ^ ρ := by
    refine Asymptotics.isLittleO_of_tendsto'
      (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx h0 ↦ absurd h0 (Real.rpow_pos_of_pos hx ρ).ne')
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hηρ)).congr'
        (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦ by rw [neg_sub, Real.rpow_sub hx]))
  have hzero : Tendsto (fun x : ℝ ↦ ((idealCount D x : ℝ) - κ * x ^ ρ) / x ^ ρ) atTop (𝓝 0) :=
    (hO.trans_isLittleO ho_rpow).tendsto_div_nhds_zero
  have hsub : Tendsto (fun x : ℝ ↦ (idealCount D x : ℝ) / x ^ ρ - κ) atTop (𝓝 0) :=
    hzero.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦ by
      rw [sub_div, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hx ρ).ne'])
  exact (by simpa using hsub.add_const κ :
    Tendsto (fun x : ℝ ↦ (idealCount D x : ℝ) / x ^ ρ) atTop (𝓝 κ)).limUnder_eq

/-- Under `IsAxiomA D ρ`, `(idealArithmeticSemigroup D)` satisfies
`NumberTheory.ArithmeticSemigroup.SatisfiesAxiomA (axiomAConstant D ρ) ρ η` for some
`η ∈ [0, ρ)`. -/
theorem IsAxiomA.satisfiesAxiomA {ρ : ℝ} (h : IsAxiomA D ρ) :
    ∃ η ∈ Set.Ico 0 ρ,
      (idealArithmeticSemigroup D).SatisfiesAxiomA (axiomAConstant D ρ) ρ η := by
  obtain ⟨hρ, κ, hκ, η, hη, hO⟩ := (isAxiomA_iff D ρ).mp h
  have hκ_eq : axiomAConstant D ρ = κ := IsAxiomA.axiomAConstant_eq_of_isBigO hη.2 hO
  refine ⟨η, hη, hκ_eq.symm ▸ hκ, hρ, hη.1, hη.2, ?_⟩
  simpa only [idealArithmeticSemigroup_elemCount, hκ_eq] using hO

/-- Under Axiom A with exponent `ρ`, `idealCount D x / x ^ ρ` tends to `axiomAConstant D ρ`. -/
theorem IsAxiomA.tendsto_idealCount_div_rpow {ρ : ℝ} (h : IsAxiomA D ρ) :
    Tendsto (fun x : ℝ ↦ (idealCount D x : ℝ) / x ^ ρ) atTop (𝓝 (axiomAConstant D ρ)) := by
  obtain ⟨η, -, hS⟩ := h.satisfiesAxiomA
  simpa only [idealArithmeticSemigroup_elemCount] using hS.tendsto_elemCount_div_rpow

/-- Under Axiom A with exponent `ρ`, the limiting density constant `axiomAConstant D ρ` is
positive. -/
theorem IsAxiomA.axiomAConstant_pos {ρ : ℝ} (h : IsAxiomA D ρ) : 0 < axiomAConstant D ρ :=
  h.satisfiesAxiomA.choose_spec.2.1

/-- Under Axiom A with exponent `ρ`, there exists `η ∈ [0, ρ)` with
`(idealCount D x : ℝ) - axiomAConstant D ρ * x ^ ρ = O(x ^ η)`. -/
theorem IsAxiomA.isBigO_sub {ρ : ℝ} (h : IsAxiomA D ρ) :
    ∃ η ∈ Set.Ico 0 ρ,
      (fun x : ℝ ↦ (idealCount D x : ℝ) - axiomAConstant D ρ * x ^ ρ) =O[atTop]
        fun x ↦ x ^ η := by
  obtain ⟨η, hη, hS⟩ := h.satisfiesAxiomA
  exact ⟨η, hη, by simpa only [idealArithmeticSemigroup_elemCount] using hS.2.2.2.2⟩

/-- Uniform error bound on `[1, ∞)` under Axiom A, transferred from
`NumberTheory.ArithmeticSemigroup.SatisfiesAxiomA.exists_abs_elemCount_sub_le`. -/
theorem IsAxiomA.exists_abs_sub_le {ρ : ℝ} (h : IsAxiomA D ρ) :
    ∃ η ∈ Set.Ico 0 ρ, ∃ C ≥ 0, ∀ y ≥ 1,
      |(idealCount D y : ℝ) - axiomAConstant D ρ * y ^ ρ| ≤ C * y ^ η := by
  obtain ⟨η, hη, hS⟩ := h.satisfiesAxiomA
  obtain ⟨C, hC0, hC⟩ := hS.exists_abs_elemCount_sub_le
  exact ⟨η, hη, C, hC0, by simpa only [idealArithmeticSemigroup_elemCount] using hC⟩

/-- Under Axiom A with exponent `ρ`, `idealCount D x = O(x ^ ρ)` as `x → ∞`, transferred from
`NumberTheory.ArithmeticSemigroup.SatisfiesAxiomA.elemCount_isBigO_rpow`. -/
theorem IsAxiomA.idealCount_isBigO_rpow {ρ : ℝ} (h : IsAxiomA D ρ) :
    (fun x : ℝ ↦ (idealCount D x : ℝ)) =O[atTop] fun x ↦ x ^ ρ := by
  obtain ⟨η, -, hS⟩ := h.satisfiesAxiomA
  simpa only [idealArithmeticSemigroup_elemCount] using hS.elemCount_isBigO_rpow

/-- A Dedekind domain satisfying Axiom A cannot be a field: a field has only one nonzero ideal,
whereas `(idealArithmeticSemigroup D).primes` is nonempty under Axiom A. -/
theorem IsAxiomA.not_isField {ρ : ℝ} (h : IsAxiomA D ρ) : ¬ IsField D := by
  intro hF
  let _ := hF.toField
  obtain ⟨η, -, hS⟩ := h.satisfiesAxiomA
  obtain ⟨p, hp⟩ := hS.nonempty_primes
  rcases Ideal.eq_bot_or_top (p : Ideal D) with hbot | htop
  · exact nonZeroDivisors.coe_ne_zero p hbot
  · exact ((idealArithmeticSemigroup_primes p).mp hp).not_isUnit (Ideal.isUnit_iff.mpr htop)

end AxiomAProps

/-! ### Under standard Lean axioms positive and negative witnesses -/

section Witnesses

private theorem isBigO_idealCount_int_sub :
    (fun x : ℝ ↦ (idealCount ℤ x : ℝ) - 1 * x ^ (1 : ℝ)) =O[atTop] fun x ↦ x ^ (0 : ℝ) := by
  have hcount : ∀ x ≥ (0 : ℝ), idealCount ℤ x = ⌊x⌋₊ := by
    intro x hx
    rw [idealCount_def]
    refine Finset.card_eq_of_bijective
      (fun k _ ↦ ⟨Ideal.span {((k + 1 : ℕ) : ℤ)}, mem_nonZeroDivisors_of_ne_zero
        (Ideal.span_singleton_eq_bot.not.mpr (by positivity))⟩) ?_ ?_ ?_
    · intro I hI
      have hIpos : 0 < Ideal.absNorm (I : Ideal ℤ) := Ideal.absNorm_pos_of_nonZeroDivisors I
      have hIle : Ideal.absNorm (I : Ideal ℤ) ≤ ⌊x⌋₊ := Nat.le_floor (mem_idealsLE.mp hI)
      refine ⟨Ideal.absNorm (I : Ideal ℤ) - 1, by omega, Subtype.ext ?_⟩
      dsimp only
      rw [Nat.sub_add_cancel hIpos]
      exact Int.ideal_span_absNorm_eq_self (I : Ideal ℤ)
    · intro k hk
      rw [mem_idealsLE, Ideal.absNorm_span_natCast, Module.finrank_self, pow_one]
      have hk1 : (k + 1 : ℕ) ≤ ⌊x⌋₊ := by omega
      exact (Nat.cast_le.mpr hk1).trans (Nat.floor_le hx)
    · intro i j _ _ hij
      have hspan : Ideal.span {((i + 1 : ℕ) : ℤ)} = Ideal.span {((j + 1 : ℕ) : ℤ)} :=
        congrArg Subtype.val hij
      have habs := congrArg Ideal.absNorm hspan
      simp only [Ideal.absNorm_span_natCast, Module.finrank_self, pow_one] at habs
      omega
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  rw [hcount x hx0, one_mul, Real.rpow_one, Real.rpow_zero, norm_one, mul_one,
    Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hx0))]
  linarith [Nat.lt_floor_add_one x]

/-- The ring of rational integers satisfies Axiom A with exponent `1`. -/
theorem isAxiomA_int : IsAxiomA ℤ 1 :=
  (isAxiomA_iff ℤ 1).mpr
    ⟨zero_lt_one, 1, zero_lt_one, 0, ⟨le_rfl, zero_lt_one⟩, isBigO_idealCount_int_sub⟩

/-- The Axiom A constant of `ℤ` at exponent `1` is `1`. -/
theorem axiomAConstant_int : axiomAConstant ℤ 1 = 1 :=
  IsAxiomA.axiomAConstant_eq_of_isBigO zero_lt_one isBigO_idealCount_int_sub

private theorem idealCount_ringOfIntegers_eq (K : Type*) [Field K] [NumberField K] (x : ℝ) :
    idealCount (𝓞 K) x = (TauCeti.idealsLE K x).card := by
  rw [idealCount_def]
  exact congrArg Finset.card
    (Finset.ext fun I ↦ by rw [mem_idealsLE, TauCeti.mem_normLE])

/-- The ring of integers `𝓞 K` of any number field `K` satisfies Axiom A with exponent `1`. -/
theorem isAxiomA_ringOfIntegers (K : Type*) [Field K] [NumberField K] : IsAxiomA (𝓞 K) 1 := by
  refine (isAxiomA_iff (𝓞 K) 1).mpr ⟨zero_lt_one, NumberField.dedekindZeta_residue K,
    NumberField.dedekindZeta_residue_pos K, 1 - (Module.finrank ℚ K : ℝ)⁻¹, ?_, ?_⟩
  · have hd : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
    exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hd),
      sub_lt_self 1 (inv_pos.mpr (zero_lt_one.trans_le hd))⟩
  · simpa only [idealCount_ringOfIntegers_eq, Real.rpow_one] using
      TauCeti.isBigO_card_idealsLE_sub K

/-- The Axiom A constant of `𝓞 K` at exponent `1` is `NumberField.dedekindZeta_residue K`. -/
theorem axiomAConstant_ringOfIntegers (K : Type*) [Field K] [NumberField K] :
    axiomAConstant (𝓞 K) 1 = NumberField.dedekindZeta_residue K := by
  have hη : 1 - (Module.finrank ℚ K : ℝ)⁻¹ < 1 :=
    sub_lt_self 1 (inv_pos.mpr (by exact_mod_cast Module.finrank_pos))
  have hO : (fun x : ℝ ↦ (idealCount (𝓞 K) x : ℝ) -
      NumberField.dedekindZeta_residue K * x ^ (1 : ℝ)) =O[atTop]
      fun x ↦ x ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
    simpa only [idealCount_ringOfIntegers_eq, Real.rpow_one] using
      TauCeti.isBigO_card_idealsLE_sub K
  exact IsAxiomA.axiomAConstant_eq_of_isBigO hη hO

/-- Sharpness witness: no field with finite quotients can satisfy Knopfmacher's Axiom A for any
exponent `ρ`. -/
theorem not_isAxiomA_field (F : Type*) [Field F] [Ring.HasFiniteQuotients F] (ρ : ℝ) :
    ¬ IsAxiomA F ρ :=
  fun h ↦ h.not_isField (Field.toIsField F)

end Witnesses

end PaperLib.IsDedekindDomain
