module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

import Mathlib.Algebra.Field.Equiv
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Units, Maximal Ideals, and Local Structure of Integer Residue Rings

Unit and zero-divisor cardinalities of finite rings and integer residue rings `ZMod n`, field
characterization of `ZMod n`, explicit bijection between distinct prime factors of `n ≠ 0` and
maximal ideals of `ZMod n` via `p ↦ (p)` and residue-field characteristic, prime-power
characterization of local residue rings `ZMod n`, and Chinese remainder unit-sum /
zero-divisor-product triangles for odd composite moduli that are not prime powers.

## Main declarations

- `Nat.card_isUnit`, `Ring.notMem_nonZeroDivisors_iff_not_isUnit_of_finite`,
  `Ring.card_isUnit_add_card_notMem_nonZeroDivisors`, `Ring.card_notMem_nonZeroDivisors`:
  unit / non-regular partition and `Nat.card` identities for finite rings.
- `ZMod.nontrivial_of_two_le`, `ZMod.card_isUnit`, `ZMod.card_notMem_nonZeroDivisors`,
  `ZMod.not_isUnit_two_of_even`, `ZMod.isField_iff_prime`,
  `ZMod.exists_isMaximal_card_quotient_eq_two_of_even`: unit and zero-divisor counts, field
  characterization, and index-two maximal ideals of `ZMod n`.
- `ZMod.ker_castHom_eq_span`, `ZMod.isMaximal_span_of_prime`,
  `Ideal.IsPrime.natPrime_of_natCast_mem_of_lt_not_mem`,
  `Ideal.dvd_of_natCast_mem_of_lt_not_mem`,
  `ZMod.exists_prime_mem_primeFactors_of_isMaximal`,
  `ZMod.primeFactorsToMaximalIdeal`, `ZMod.ringChar_quotient_span`,
  `ZMod.ringChar_quotient_mem_primeFactors_of_isMaximal`,
  `ZMod.span_ringChar_quotient_of_isMaximal`, `ZMod.maximalIdealToPrimeFactors`,
  `ZMod.primeFactorsEquivMaximalIdeal`, `ZMod.bijective_primeFactorsToMaximalIdeal`,
  `ZMod.card_maximalIdeal_eq_card_primeFactors`: classification and canonical equivalence between
  `n.primeFactors` and `{m : Ideal (ZMod n) // m.IsMaximal}` for `n ≠ 0`.
- `ZMod.isLocalRing_prime_pow`, `ZMod.card_isUnit_prime_pow`,
  `ZMod.card_notMem_nonZeroDivisors_prime_pow`, `ZMod.isLocalRing_iff_isPrimePow`:
  local-ring structure, prime-power counts, and prime-power characterization of `ZMod n`.
- `Nat.exists_coprime_odd_mul_of_odd_not_isPrimePow`, `ZMod.isUnit_two_of_odd`,
  `RingEquiv.unit_sum_notMem_nonZeroDivisors_mul_triangle`,
  `RingEquiv.unit_sum_zero_divisor_mul_triangle`,
  `RingEquiv.exists_unit_sum_notMem_nonZeroDivisors_mul_triangle`,
  `RingEquiv.exists_unit_sum_zero_divisor_mul_triangle`,
  `ZMod.exists_crt_triangle_of_odd_not_isPrimePow`,
  `ZMod.exists_crt_triangle_of_odd_forall_ne_prime_pow`: coprime odd factorization and Chinese
  remainder unit-sum / zero-divisor-product triangles.
- `ZMod.isLocalRing_nine_witness`, `ZMod.not_isLocalRing_six_witness`,
  `ZMod.crt_triangle_fifteen_witness`: concrete nontrivial witnesses in `ZMod 9`, `ZMod 6`, and
  `ZMod 15`.

## References

* Gaurav Mittal, *Non trivial idempotents of the matrix rings over polynomial ring Z_{pqr}[x]*,
  arXiv:1910.06297 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped nonZeroDivisors

section FiniteRingPartition

namespace Nat

/-- In any monoid `M`, `{x : M // IsUnit x}` has the same `Nat.card` as `Mˣ`. -/
theorem card_isUnit {M : Type*} [Monoid M] :
    Nat.card {x : M // IsUnit x} = Nat.card Mˣ :=
  (Nat.card_congr Submonoid.unitsTypeEquivIsUnitSubmonoid.toEquiv).symm

end Nat

namespace Ring

/-- In a finite ring `R`, an element lies outside `R⁰` if and only if it is not a unit. -/
theorem notMem_nonZeroDivisors_iff_not_isUnit_of_finite {R : Type*} [Ring R] [Finite R]
    {a : R} : a ∉ R⁰ ↔ ¬ IsUnit a :=
  isUnit_iff_mem_nonZeroDivisors_of_finite.symm.not

/-- In a finite ring `R`, `Nat.card {x : R // IsUnit x}` and `Nat.card {x : R // x ∉ R⁰}` sum to
`Nat.card R`. -/
theorem card_isUnit_add_card_notMem_nonZeroDivisors {R : Type*} [Ring R] [Finite R] :
    Nat.card {x : R // IsUnit x} + Nat.card {x : R // x ∉ R⁰} = Nat.card R := by
  classical
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
    notMem_nonZeroDivisors_iff_not_isUnit_of_finite),
    ← Nat.card_sum, Nat.card_congr (Equiv.sumCompl (IsUnit : R → Prop))]

/-- In a finite ring `R`, `Nat.card {x : R // x ∉ R⁰}` equals
`Nat.card R - Nat.card {x : R // IsUnit x}`. -/
theorem card_notMem_nonZeroDivisors {R : Type*} [Ring R] [Finite R] :
    Nat.card {x : R // x ∉ R⁰} = Nat.card R - Nat.card {x : R // IsUnit x} :=
  Nat.eq_sub_of_add_eq' card_isUnit_add_card_notMem_nonZeroDivisors

end Ring

end FiniteRingPartition

section ZModUnitsAndField

namespace ZMod

/-- For any natural number `n ≥ 2`, the residue ring `ZMod n` is nontrivial. -/
theorem nontrivial_of_two_le {n : ℕ} (hn : 2 ≤ n) : Nontrivial (ZMod n) :=
  have : Fact (1 < n) := ⟨hn⟩
  inferInstance

/-- For `n ≥ 1`, `Nat.card {x : ZMod n // IsUnit x}` equals Euler's totient `n.totient`. -/
theorem card_isUnit {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {x : ZMod n // IsUnit x} = n.totient := by
  have : NeZero n := ⟨by omega⟩
  rw [Nat.card_isUnit, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

/-- For `n ≥ 2`, `Nat.card {x : ZMod n // x ∉ (ZMod n)⁰}` equals `n - n.totient`. -/
theorem card_notMem_nonZeroDivisors {n : ℕ} (hn : 2 ≤ n) :
    Nat.card {x : ZMod n // x ∉ (ZMod n)⁰} = n - n.totient := by
  have : NeZero n := ⟨by omega⟩
  rw [Ring.card_notMem_nonZeroDivisors, Nat.card_zmod, card_isUnit (by omega)]

/-- If `n` is an even natural number, then `(2 : ZMod n)` is not a unit in `ZMod n`. -/
theorem not_isUnit_two_of_even {n : ℕ} (hn : Even n) : ¬ IsUnit (2 : ZMod n) := by
  rw [← Nat.cast_ofNat, ZMod.isUnit_iff_coprime]
  intro hcop
  have h1 : 2 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (even_iff_two_dvd.mp hn)
  omega

/-- For any natural number `n`, the ring `ZMod n` is a field if and only if `n` is prime. -/
theorem isField_iff_prime {n : ℕ} : IsField (ZMod n) ↔ n.Prime := by
  refine ⟨fun hF ↦ ?_, fun hp ↦ ?_⟩
  · obtain rfl | hn0 := eq_or_ne n 0
    · obtain ⟨y, hy⟩ := hF.mul_inv_cancel (show (2 : ZMod 0) ≠ 0 by decide)
      exact (not_isUnit_two_of_even Even.zero (IsUnit.of_mul_eq_one y hy)).elim
    · let : Field (ZMod n) := hF.toField
      have : NeZero n := ⟨hn0⟩
      by_contra hnp
      have hn2 : 2 ≤ n := by
        by_contra hlt
        obtain rfl : n = 1 := by omega
        exact not_subsingleton (ZMod 1) inferInstance
      obtain ⟨d, hd, hd1, hdn⟩ := Nat.exists_dvd_of_not_prime2 hn2 hnp
      have hd_zero : (d : ZMod n) * ((n / d : ℕ) : ZMod n) = 0 := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hd, ZMod.natCast_self]
      have hd_ne : (d : ZMod n) ≠ 0 := fun h0 ↦
        not_le_of_gt hdn (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff d n).mp h0))
      have hq_ne : ((n / d : ℕ) : ZMod n) ≠ 0 := fun h0 ↦ by
        have hle := Nat.le_of_dvd (Nat.div_pos hdn.le (by omega))
          ((ZMod.natCast_eq_zero_iff (n / d) n).mp h0)
        exact not_lt_of_ge hle (Nat.div_lt_self (by omega) hd1)
      exact mul_ne_zero hd_ne hq_ne hd_zero
  · have : Fact n.Prime := ⟨hp⟩
    exact Field.toIsField (ZMod n)

/-- If `n` is even, `ZMod n` possesses a maximal ideal `M` whose quotient `ZMod n ⧸ M` is
ring-isomorphic to `ZMod 2` and has `Nat.card` equal to `2`. -/
theorem exists_isMaximal_card_quotient_eq_two_of_even {n : ℕ} (hn : Even n) :
    ∃ M : Ideal (ZMod n),
      M.IsMaximal ∧ Nonempty ((ZMod n ⧸ M) ≃+* ZMod 2) ∧ Nat.card (ZMod n ⧸ M) = 2 := by
  have hdvd : 2 ∣ n := even_iff_two_dvd.mp hn
  let f : ZMod n →+* ZMod 2 := ZMod.castHom hdvd (ZMod 2)
  let e : (ZMod n ⧸ RingHom.ker f) ≃+* ZMod 2 :=
    RingHom.quotientKerEquivOfSurjective (ZMod.castHom_surjective hdvd)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨RingHom.ker f,
    Ideal.Quotient.maximal_of_isField _ (e.toMulEquiv.isField (Field.toIsField (ZMod 2))),
    ⟨e⟩, (Nat.card_congr e.toEquiv).trans (Nat.card_zmod 2)⟩

end ZMod

end ZModUnitsAndField

section ZModMaximalIdeals

namespace ZMod

/-- For `n ≠ 0` and `d ∣ n`, the kernel of `ZMod.castHom hd (ZMod d) : ZMod n →+* ZMod d` is the
principal ideal `Ideal.span {(d : ZMod n)}`. -/
theorem ker_castHom_eq_span {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    RingHom.ker (ZMod.castHom hd (ZMod d)) = Ideal.span ({(d : ZMod n)} : Set (ZMod n)) := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hval : ((x.val : ℕ) : ZMod d) = 0 := by
      simpa using (by rwa [ZMod.natCast_zmod_val] :
        ZMod.castHom hd (ZMod d) ((x.val : ℕ) : ZMod n) = 0)
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff x.val d).mp hval
    refine ⟨(q : ZMod n), ?_⟩
    conv_lhs => rw [← ZMod.natCast_zmod_val x, hq, Nat.cast_mul]
  · rintro ⟨y, rfl⟩
    simp only [map_mul, map_natCast, ZMod.natCast_self, zero_mul]

/-- For `n ≠ 0` and prime `p ∣ n`, `Ideal.span {(p : ZMod n)}` is a maximal ideal of `ZMod n`. -/
theorem isMaximal_span_of_prime {n p : ℕ} [NeZero n] (hp : p.Prime) (hpn : p ∣ n) :
    (Ideal.span ({(p : ZMod n)} : Set (ZMod n))).IsMaximal := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ker_castHom_eq_span hpn]
  let e : (ZMod n ⧸ RingHom.ker (ZMod.castHom hpn (ZMod p))) ≃+* ZMod p :=
    RingHom.quotientKerEquivOfSurjective (ZMod.castHom_surjective hpn)
  exact Ideal.Quotient.maximal_of_isField _ (e.toMulEquiv.isField (Field.toIsField (ZMod p)))

end ZMod

namespace Ideal

/-- If `p` is the least positive natural number whose natural cast lies in a prime ideal `P` of a
commutative ring `R`, then `p` is prime. -/
theorem IsPrime.natPrime_of_natCast_mem_of_lt_not_mem {R : Type*} [CommRing R] {P : Ideal R}
    (hP : P.IsPrime) {p : ℕ} (hp_pos : 0 < p) (hp_mem : (p : R) ∈ P)
    (hp_min : ∀ m < p, 0 < m → (m : R) ∉ P) : p.Prime := by
  have hp1 : p ≠ 1 := fun h1 ↦
    hP.ne_top (P.eq_top_of_isUnit_mem (by simpa [h1] using hp_mem) isUnit_one)
  rw [Nat.prime_def_lt]
  refine ⟨by omega, fun m hmp ⟨q, hq⟩ ↦ ?_⟩
  by_contra hm1
  have hm2 : 2 ≤ m := by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [zero_mul] at hq; omega
    · omega
  have hmul : (m : R) * (q : R) ∈ P := by rw [← Nat.cast_mul, ← hq]; exact hp_mem
  exact (hP.mem_or_mem hmul).elim
    (hp_min m hmp (by omega)) (hp_min q (by nlinarith) (by nlinarith))

/-- If `p` is the least positive natural number whose natural cast lies in an ideal `I` of a ring
`R`, then `p` divides every natural number `k` whose cast lies in `I`. -/
theorem dvd_of_natCast_mem_of_lt_not_mem {R : Type*} [Ring R] {I : Ideal R} {p k : ℕ}
    (hp_pos : 0 < p) (hp_mem : (p : R) ∈ I) (hp_min : ∀ m < p, 0 < m → (m : R) ∉ I)
    (hk_mem : (k : R) ∈ I) : p ∣ k := by
  by_contra hndvd
  have hmod_pos : 0 < k % p := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hndvd)
  have hdiv : (k : R) = ((k / p : ℕ) : R) * (p : R) + ((k % p : ℕ) : R) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod']
  have hsub : (k : R) - ((k / p : ℕ) : R) * (p : R) ∈ I :=
    I.sub_mem hk_mem (I.mul_mem_left _ hp_mem)
  rw [hdiv, add_sub_cancel_left] at hsub
  exact hp_min (k % p) (Nat.mod_lt k hp_pos) hmod_pos hsub

end Ideal

namespace ZMod

/-- Every maximal ideal of `ZMod n` (`n ≠ 0`) is generated by `(p : ZMod n)` for some
`p ∈ n.primeFactors`. -/
theorem exists_prime_mem_primeFactors_of_isMaximal {n : ℕ} (hn : n ≠ 0)
    {M : Ideal (ZMod n)} (hM : M.IsMaximal) :
    ∃ p ∈ n.primeFactors, M = Ideal.span ({(p : ZMod n)} : Set (ZMod n)) := by
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ (k : ZMod n) ∈ M :=
    ⟨n, Nat.pos_of_ne_zero hn, by rw [ZMod.natCast_self]; exact M.zero_mem⟩
  let p := Nat.find hex
  have hp_spec : 0 < p ∧ (p : ZMod n) ∈ M := Nat.find_spec hex
  have hp_min : ∀ m < p, 0 < m → (m : ZMod n) ∉ M :=
    fun m hm hm_pos hm_mem ↦ Nat.find_min hex hm ⟨hm_pos, hm_mem⟩
  have hp_prime : p.Prime :=
    hM.isPrime.natPrime_of_natCast_mem_of_lt_not_mem hp_spec.1 hp_spec.2 hp_min
  have hpn : p ∣ n := Ideal.dvd_of_natCast_mem_of_lt_not_mem hp_spec.1 hp_spec.2 hp_min
    (by rw [ZMod.natCast_self]; exact M.zero_mem)
  refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp_prime, hpn, hn⟩, le_antisymm ?_ ?_⟩
  · intro x hx
    have : NeZero n := ⟨hn⟩
    have hxval : ((x.val : ℕ) : ZMod n) ∈ M := by rwa [ZMod.natCast_zmod_val]
    obtain ⟨q, hq⟩ := Ideal.dvd_of_natCast_mem_of_lt_not_mem hp_spec.1 hp_spec.2 hp_min hxval
    rw [Ideal.mem_span_singleton]
    refine ⟨(q : ZMod n), ?_⟩
    conv_lhs => rw [← ZMod.natCast_zmod_val x, hq, Nat.cast_mul]
  · exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_spec.2))

/-- Canonical assignment mapping a prime factor `p ∈ n.primeFactors` (`n ≠ 0`) to the maximal
ideal `Ideal.span {(p : ZMod n)}` of `ZMod n`. -/
def primeFactorsToMaximalIdeal {n : ℕ} [NeZero n] (p : n.primeFactors) :
    {m : Ideal (ZMod n) // m.IsMaximal} :=
  ⟨Ideal.span ({(p.val : ZMod n)} : Set (ZMod n)),
    isMaximal_span_of_prime (Nat.prime_of_mem_primeFactors p.property)
      (Nat.dvd_of_mem_primeFactors p.property)⟩

/-- Definitional expansion of `ZMod.primeFactorsToMaximalIdeal`. -/
theorem primeFactorsToMaximalIdeal_def {n : ℕ} [NeZero n] (p : n.primeFactors) :
    primeFactorsToMaximalIdeal p =
      ⟨Ideal.span ({(p.val : ZMod n)} : Set (ZMod n)),
        isMaximal_span_of_prime (Nat.prime_of_mem_primeFactors p.property)
          (Nat.dvd_of_mem_primeFactors p.property)⟩ :=
  rfl

/-- Underlying ideal of `ZMod.primeFactorsToMaximalIdeal p` is `Ideal.span {(p.1 : ZMod n)}`. -/
@[simp, grind =]
theorem primeFactorsToMaximalIdeal_coe {n : ℕ} [NeZero n] (p : n.primeFactors) :
    (primeFactorsToMaximalIdeal p : Ideal (ZMod n)) =
      Ideal.span ({(p.val : ZMod n)} : Set (ZMod n)) :=
  rfl

/-- For `n ≠ 0` and `d ∣ n`, `ZMod n ⧸ Ideal.span {(d : ZMod n)}` has ring characteristic `d`. -/
theorem ringChar_quotient_span {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    ringChar (ZMod n ⧸ Ideal.span ({(d : ZMod n)} : Set (ZMod n))) = d := by
  let : CharP (ZMod n ⧸ Ideal.span ({(d : ZMod n)} : Set (ZMod n))) d :=
    ⟨fun x ↦ by
      rw [← map_natCast (Ideal.Quotient.mk _) x, Ideal.Quotient.eq_zero_iff_mem,
        ← ker_castHom_eq_span hd, RingHom.mem_ker, map_natCast, ZMod.natCast_eq_zero_iff]⟩
  exact ringChar.eq _ d

/-- For `n ≠ 0` and a maximal ideal `M` of `ZMod n`, `ringChar (ZMod n ⧸ M)` belongs to
`n.primeFactors`. -/
theorem ringChar_quotient_mem_primeFactors_of_isMaximal {n : ℕ} [NeZero n]
    {M : Ideal (ZMod n)} (hM : M.IsMaximal) :
    ringChar (ZMod n ⧸ M) ∈ n.primeFactors := by
  obtain ⟨p, hp, rfl⟩ := exists_prime_mem_primeFactors_of_isMaximal (NeZero.ne n) hM
  rwa [ringChar_quotient_span (Nat.dvd_of_mem_primeFactors hp)]

/-- Every maximal ideal `M` of `ZMod n` (`n ≠ 0`) is generated by `ringChar (ZMod n ⧸ M)`. -/
theorem span_ringChar_quotient_of_isMaximal {n : ℕ} [NeZero n]
    {M : Ideal (ZMod n)} (hM : M.IsMaximal) :
    Ideal.span ({((ringChar (ZMod n ⧸ M) : ℕ) : ZMod n)} : Set (ZMod n)) = M := by
  obtain ⟨p, hp, rfl⟩ := exists_prime_mem_primeFactors_of_isMaximal (NeZero.ne n) hM
  rw [ringChar_quotient_span (Nat.dvd_of_mem_primeFactors hp)]

/-- Canonical assignment mapping a maximal ideal `m` of `ZMod n` (`n ≠ 0`) to
`ringChar (ZMod n ⧸ m.1)` in `n.primeFactors`. -/
noncomputable def maximalIdealToPrimeFactors {n : ℕ} [NeZero n]
    (m : {m : Ideal (ZMod n) // m.IsMaximal}) : n.primeFactors :=
  ⟨ringChar (ZMod n ⧸ m.val), ringChar_quotient_mem_primeFactors_of_isMaximal m.property⟩

/-- Definitional expansion of `ZMod.maximalIdealToPrimeFactors`. -/
theorem maximalIdealToPrimeFactors_def {n : ℕ} [NeZero n]
    (m : {m : Ideal (ZMod n) // m.IsMaximal}) :
    maximalIdealToPrimeFactors m =
      ⟨ringChar (ZMod n ⧸ m.val), ringChar_quotient_mem_primeFactors_of_isMaximal m.property⟩ :=
  rfl

/-- Underlying natural number of `ZMod.maximalIdealToPrimeFactors m` is
`ringChar (ZMod n ⧸ m.1)`. -/
@[simp, grind =]
theorem maximalIdealToPrimeFactors_coe {n : ℕ} [NeZero n]
    (m : {m : Ideal (ZMod n) // m.IsMaximal}) :
    (maximalIdealToPrimeFactors m : ℕ) = ringChar (ZMod n ⧸ m.val) :=
  rfl

/-- Canonical equivalence between `n.primeFactors` (`n ≠ 0`) and maximal ideals of `ZMod n`,
mapping `p ↦ Ideal.span {(p : ZMod n)}` with inverse `m ↦ ringChar (ZMod n ⧸ m.1)`. -/
noncomputable def primeFactorsEquivMaximalIdeal {n : ℕ} [NeZero n] :
    n.primeFactors ≃ {m : Ideal (ZMod n) // m.IsMaximal} where
  toFun := primeFactorsToMaximalIdeal
  invFun := maximalIdealToPrimeFactors
  left_inv p := Subtype.ext (ringChar_quotient_span (Nat.dvd_of_mem_primeFactors p.property))
  right_inv m := Subtype.ext (span_ringChar_quotient_of_isMaximal m.property)

/-- Definitional expansion of `ZMod.primeFactorsEquivMaximalIdeal`. -/
theorem primeFactorsEquivMaximalIdeal_def {n : ℕ} [NeZero n] :
    primeFactorsEquivMaximalIdeal (n := n) =
      { toFun := primeFactorsToMaximalIdeal
        invFun := maximalIdealToPrimeFactors
        left_inv := fun p ↦
          Subtype.ext (ringChar_quotient_span (Nat.dvd_of_mem_primeFactors p.property))
        right_inv := fun m ↦ Subtype.ext (span_ringChar_quotient_of_isMaximal m.property) } :=
  rfl

/-- Forward evaluation of `ZMod.primeFactorsEquivMaximalIdeal`:
`primeFactorsEquivMaximalIdeal p = primeFactorsToMaximalIdeal p`. -/
@[simp, grind =]
theorem primeFactorsEquivMaximalIdeal_apply {n : ℕ} [NeZero n] (p : n.primeFactors) :
    primeFactorsEquivMaximalIdeal p = primeFactorsToMaximalIdeal p :=
  rfl

/-- Underlying ideal of `ZMod.primeFactorsEquivMaximalIdeal p` is
`Ideal.span {(p.1 : ZMod n)}`. -/
theorem primeFactorsEquivMaximalIdeal_apply_coe {n : ℕ} [NeZero n] (p : n.primeFactors) :
    (primeFactorsEquivMaximalIdeal p : Ideal (ZMod n)) =
      Ideal.span ({(p.val : ZMod n)} : Set (ZMod n)) :=
  rfl

/-- Inverse evaluation of `ZMod.primeFactorsEquivMaximalIdeal`:
`primeFactorsEquivMaximalIdeal.symm m = maximalIdealToPrimeFactors m`. -/
@[simp, grind =]
theorem primeFactorsEquivMaximalIdeal_symm_apply {n : ℕ} [NeZero n]
    (m : {m : Ideal (ZMod n) // m.IsMaximal}) :
    primeFactorsEquivMaximalIdeal.symm m = maximalIdealToPrimeFactors m :=
  rfl

/-- Underlying natural number of `ZMod.primeFactorsEquivMaximalIdeal.symm m` is
`ringChar (ZMod n ⧸ m.1)`. -/
theorem primeFactorsEquivMaximalIdeal_symm_apply_coe {n : ℕ} [NeZero n]
    (m : {m : Ideal (ZMod n) // m.IsMaximal}) :
    (primeFactorsEquivMaximalIdeal.symm m : ℕ) = ringChar (ZMod n ⧸ m.val) :=
  rfl

/-- The prime factor `ZMod.primeFactorsEquivMaximalIdeal.symm m` generates the maximal ideal `m`. -/
theorem span_primeFactorsEquivMaximalIdeal_symm {n : ℕ} [NeZero n]
    (m : {m : Ideal (ZMod n) // m.IsMaximal}) :
    Ideal.span ({((primeFactorsEquivMaximalIdeal.symm m : ℕ) : ZMod n)} : Set (ZMod n)) =
      m.val :=
  span_ringChar_quotient_of_isMaximal m.property

/-- For a maximal ideal `m` of `ZMod n` (`n ≠ 0`) and `p ∈ n.primeFactors`,
`ZMod.primeFactorsEquivMaximalIdeal.symm m = p` holds if and only if `(p.1 : ZMod n) ∈ m.1`. -/
theorem primeFactorsEquivMaximalIdeal_symm_eq_iff {n : ℕ} [NeZero n]
    (m : {m : Ideal (ZMod n) // m.IsMaximal}) (p : n.primeFactors) :
    primeFactorsEquivMaximalIdeal.symm m = p ↔ (p.val : ZMod n) ∈ m.val := by
  rw [Equiv.symm_apply_eq]
  refine ⟨by rintro rfl; exact Ideal.subset_span (Set.mem_singleton _), fun hp_mem ↦ ?_⟩
  ext1
  have hm_eq := (span_ringChar_quotient_of_isMaximal m.property).symm
  set q := ringChar (ZMod n ⧸ m.val)
  have hq_mem : q ∈ n.primeFactors := ringChar_quotient_mem_primeFactors_of_isMaximal m.property
  rw [hm_eq, ← ker_castHom_eq_span (Nat.dvd_of_mem_primeFactors hq_mem), RingHom.mem_ker,
    map_natCast] at hp_mem
  have hqp_eq : q = p.val :=
    ((Nat.dvd_prime (Nat.prime_of_mem_primeFactors p.property)).mp
      ((ZMod.natCast_eq_zero_iff p.val q).mp hp_mem)).resolve_left
      (Nat.prime_of_mem_primeFactors hq_mem).ne_one
  rw [primeFactorsEquivMaximalIdeal_apply_coe, ← hqp_eq, ← hm_eq]

/-- For a maximal ideal `m` of `ZMod n` (`n ≠ 0`) and `p ∈ n.primeFactors`,
`ZMod.maximalIdealToPrimeFactors m = p` holds if and only if `(p.1 : ZMod n) ∈ m.1`. -/
@[simp]
theorem maximalIdealToPrimeFactors_eq_iff {n : ℕ} [NeZero n]
    (m : {m : Ideal (ZMod n) // m.IsMaximal}) (p : n.primeFactors) :
    maximalIdealToPrimeFactors m = p ↔ (p.val : ZMod n) ∈ m.val :=
  primeFactorsEquivMaximalIdeal_symm_eq_iff m p

/-- For `n ≠ 0`, `ZMod.primeFactorsToMaximalIdeal` is bijective. -/
theorem bijective_primeFactorsToMaximalIdeal {n : ℕ} [NeZero n] :
    Function.Bijective (primeFactorsToMaximalIdeal (n := n)) :=
  primeFactorsEquivMaximalIdeal.bijective

/-- For `n ≠ 0`, `Nat.card {m : Ideal (ZMod n) // m.IsMaximal}` equals `n.primeFactors.card`. -/
theorem card_maximalIdeal_eq_card_primeFactors {n : ℕ} (hn : n ≠ 0) :
    Nat.card {m : Ideal (ZMod n) // m.IsMaximal} = n.primeFactors.card := by
  have : NeZero n := ⟨hn⟩
  rw [← Nat.card_congr primeFactorsEquivMaximalIdeal, Nat.card_eq_fintype_card,
    Fintype.card_coe]

end ZMod

end ZModMaximalIdeals

section ZModLocalRings

namespace ZMod

/-- For every prime `p` and integer `k ≥ 1`, the ring `ZMod (p ^ k)` is a local ring. -/
theorem isLocalRing_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    IsLocalRing (ZMod (p ^ k)) :=
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero k := ⟨by omega⟩
  inferInstance

/-- For prime `p` and `k ≥ 1`, `Nat.card {x : ZMod (p ^ k) // IsUnit x}` equals
`p ^ (k - 1) * (p - 1)`. -/
theorem card_isUnit_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Nat.card {x : ZMod (p ^ k) // IsUnit x} = p ^ (k - 1) * (p - 1) := by
  rw [card_isUnit (Nat.one_le_pow k p hp.pos), Nat.totient_prime_pow hp hk]

/-- For prime `p` and `k ≥ 1`, `Nat.card {x : ZMod (p ^ k) // x ∉ (ZMod (p ^ k))⁰}` equals
`p ^ (k - 1)`. -/
theorem card_notMem_nonZeroDivisors_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Nat.card {x : ZMod (p ^ k) // x ∉ (ZMod (p ^ k))⁰} = p ^ (k - 1) := by
  rw [card_notMem_nonZeroDivisors (one_lt_pow₀ hp.one_lt (by omega)),
    Nat.totient_prime_pow hp hk]
  have hpow : p ^ k = p ^ (k - 1) * p := by conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  have hp2 : 2 ≤ p := hp.two_le
  rw [hpow, ← Nat.mul_sub_left_distrib, show p - (p - 1) = 1 by omega, mul_one]

/-- For `n ≥ 2`, the ring `ZMod n` is a local ring if and only if `n` is a prime power. -/
theorem isLocalRing_iff_isPrimePow {n : ℕ} (hn : 2 ≤ n) :
    IsLocalRing (ZMod n) ↔ IsPrimePow n := by
  refine ⟨fun _ ↦ ?_, fun hpp ↦ ?_⟩
  · have : Unique {m : Ideal (ZMod n) // m.IsMaximal} :=
      { default := ⟨IsLocalRing.maximalIdeal (ZMod n), IsLocalRing.maximalIdeal.isMaximal _⟩
        uniq := fun ⟨m, hm⟩ ↦ Subtype.ext (IsLocalRing.eq_maximalIdeal hm) }
    have hcard : n.primeFactors.card = 1 :=
      (card_maximalIdeal_eq_card_primeFactors (by omega)).symm.trans Nat.card_unique
    exact isPrimePow_iff_card_primeFactors_eq_one.mpr hcard
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    exact isLocalRing_prime_pow hp hk

end ZMod

end ZModLocalRings

section ZModChineseRemainderTriangles

namespace Nat

/-- Every odd natural number `n ≥ 2` that is not a prime power factors as `a * b = n` for coprime
odd natural numbers `a ≥ 2` and `b ≥ 2`. -/
theorem exists_coprime_odd_mul_of_odd_not_isPrimePow {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n)
    (hnp : ¬ IsPrimePow n) :
    ∃ a b : ℕ, a * b = n ∧ 2 ≤ a ∧ 2 ≤ b ∧ a.Coprime b ∧ Odd a ∧ Odd b := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn1
  set a := ordProj[p] n
  set b := ordCompl[p] n
  have hab : a * b = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have ha2 : 2 ≤ a := hp.two_le.trans
    (Nat.le_self_pow (hp.factorization_pos_of_dvd hn0 (Nat.minFac_dvd n)).ne' p)
  have hb_pos : 0 < b := Nat.ordCompl_pos p hn0
  have hb_ne1 : b ≠ 1 := fun hb1 ↦
    hnp (isPrimePow_of_minFac_pow_factorization_eq (by simpa [hb1] using hab) hn1)
  exact ⟨a, b, hab, ha2, by omega, (Nat.coprime_ordCompl hp hn0).pow_left _,
    hodd.of_dvd_nat ⟨b, hab.symm⟩, hodd.of_dvd_nat ⟨a, by rw [mul_comm, hab]⟩⟩

end Nat

namespace ZMod

/-- If `n` is an odd natural number, then `(2 : ZMod n)` is a unit in `ZMod n`. -/
theorem isUnit_two_of_odd {n : ℕ} (hn : Odd n) : IsUnit (2 : ZMod n) := by
  rw [← Nat.cast_ofNat, ZMod.isUnit_iff_coprime]
  exact Nat.prime_two.coprime_iff_not_dvd.mpr
    (mt even_iff_two_dvd.mpr (Nat.not_even_iff_odd.mpr hn))

end ZMod

namespace RingEquiv

/-- Given a ring isomorphism `e : R ≃+* A × B` onto a product of nontrivial commutative rings in
which `2` is invertible, the explicit preimages `x = e.symm (0, 1)` and `y = e.symm (1, 0)`
satisfy pairwise distinctness of `1, x, y`, invertibility of `1 + x, 1 + y, x + y`, and
non-regularity (`∉ R⁰`) of `1 * x, 1 * y, x * y`. -/
theorem unit_sum_notMem_nonZeroDivisors_mul_triangle {R A B : Type*}
    [CommRing R] [CommRing A] [CommRing B] [Nontrivial A] [Nontrivial B]
    (e : R ≃+* A × B) (huA : IsUnit (2 : A)) (huB : IsUnit (2 : B)) :
    (1 : R) ≠ e.symm (0, 1) ∧ (1 : R) ≠ e.symm (1, 0) ∧ e.symm (0, 1) ≠ e.symm (1, 0) ∧
      IsUnit (1 + e.symm (0, 1)) ∧ IsUnit (1 + e.symm (1, 0)) ∧
      IsUnit (e.symm (0, 1) + e.symm (1, 0)) ∧
      1 * e.symm (0, 1) ∉ R⁰ ∧ 1 * e.symm (1, 0) ∉ R⁰ ∧
      (e.symm (0, 1) * e.symm (1, 0)) ∉ R⁰ := by
  have hmem : ∀ r : R, r ∈ R⁰ ↔ e r ∈ (A × B)⁰ := fun r ↦ by
    rw [← MulEquivClass.map_nonZeroDivisors e, Submonoid.mem_map_iff_mem e.injective]
  refine ⟨fun h ↦ one_ne_zero (α := A) (by simpa using congrArg (Prod.fst ∘ e) h),
    fun h ↦ one_ne_zero (α := B) (by simpa using congrArg (Prod.snd ∘ e) h),
    fun h ↦ zero_ne_one (α := A) (by simpa using congrArg (Prod.fst ∘ e) h),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hu : IsUnit (e (1 + e.symm (0, 1))) := by
      rw [map_add, map_one, e.apply_symm_apply]
      have hpair : (1 : A × B) + (0, 1) = (1, 2) := by ext <;> simp [one_add_one_eq_two]
      exact hpair ▸ Prod.isUnit_iff.mpr ⟨isUnit_one, huB⟩
    simpa using hu.map e.symm
  · have hu : IsUnit (e (1 + e.symm (1, 0))) := by
      rw [map_add, map_one, e.apply_symm_apply]
      have hpair : (1 : A × B) + (1, 0) = (2, 1) := by ext <;> simp [one_add_one_eq_two]
      exact hpair ▸ Prod.isUnit_iff.mpr ⟨huA, isUnit_one⟩
    simpa using hu.map e.symm
  · have hsum : e.symm ((0 : A), (1 : B)) + e.symm (1, 0) = 1 := e.injective (by
      rw [map_add, map_one, e.apply_symm_apply, e.apply_symm_apply]; ext <;> simp)
    exact hsum ▸ isUnit_one
  · rw [one_mul, hmem, e.apply_symm_apply, notMem_nonZeroDivisors_iff_left]
    exact ⟨(1, 0), by ext <;> simp, fun h0 ↦ one_ne_zero (congrArg Prod.fst h0)⟩
  · rw [one_mul, hmem, e.apply_symm_apply, notMem_nonZeroDivisors_iff_left]
    exact ⟨(0, 1), by ext <;> simp, fun h0 ↦ one_ne_zero (congrArg Prod.snd h0)⟩
  · rw [hmem, map_mul, e.apply_symm_apply, e.apply_symm_apply]
    have hmul : ((0 : A), (1 : B)) * (1, 0) = 0 := by ext <;> simp
    exact hmul ▸ zero_notMem_nonZeroDivisors

/-- Explicit annihilator-witness formulation of
`RingEquiv.unit_sum_notMem_nonZeroDivisors_mul_triangle` for the preimages `e.symm (0, 1)` and
`e.symm (1, 0)` of a ring isomorphism `e : R ≃+* A × B`. -/
theorem unit_sum_zero_divisor_mul_triangle {R A B : Type*}
    [CommRing R] [CommRing A] [CommRing B] [Nontrivial A] [Nontrivial B]
    (e : R ≃+* A × B) (huA : IsUnit (2 : A)) (huB : IsUnit (2 : B)) :
    (1 : R) ≠ e.symm (0, 1) ∧ (1 : R) ≠ e.symm (1, 0) ∧ e.symm (0, 1) ≠ e.symm (1, 0) ∧
      IsUnit (1 + e.symm (0, 1)) ∧ IsUnit (1 + e.symm (1, 0)) ∧
      IsUnit (e.symm (0, 1) + e.symm (1, 0)) ∧
      (∃ z : R, z ≠ 0 ∧ (1 * e.symm (0, 1)) * z = 0) ∧
      (∃ z : R, z ≠ 0 ∧ (1 * e.symm (1, 0)) * z = 0) ∧
      (∃ z : R, z ≠ 0 ∧ (e.symm (0, 1) * e.symm (1, 0)) * z = 0) := by
  obtain ⟨h1x, h1y, hxy, hu1, hu2, hu3, hz1, hz2, hz3⟩ :=
    e.unit_sum_notMem_nonZeroDivisors_mul_triangle huA huB
  obtain ⟨z1, hz1_mul, hz1_ne⟩ := notMem_nonZeroDivisors_iff_left.mp hz1
  obtain ⟨z2, hz2_mul, hz2_ne⟩ := notMem_nonZeroDivisors_iff_left.mp hz2
  obtain ⟨z3, hz3_mul, hz3_ne⟩ := notMem_nonZeroDivisors_iff_left.mp hz3
  exact ⟨h1x, h1y, hxy, hu1, hu2, hu3,
    ⟨z1, hz1_ne, hz1_mul⟩, ⟨z2, hz2_ne, hz2_mul⟩, ⟨z3, hz3_ne, hz3_mul⟩⟩

/-- Given a ring isomorphism `e : R ≃+* A × B` onto a product of nontrivial commutative rings in
which `2` is invertible, there exist elements `x, y : R` such that `1, x, y` are pairwise
distinct, `1 + x, 1 + y, x + y` are units, and `1 * x, 1 * y, x * y ∉ R⁰`. -/
theorem exists_unit_sum_notMem_nonZeroDivisors_mul_triangle {R A B : Type*}
    [CommRing R] [CommRing A] [CommRing B] [Nontrivial A] [Nontrivial B]
    (e : R ≃+* A × B) (huA : IsUnit (2 : A)) (huB : IsUnit (2 : B)) :
    ∃ x y : R,
      (1 : R) ≠ x ∧ (1 : R) ≠ y ∧ x ≠ y ∧
      IsUnit (1 + x) ∧ IsUnit (1 + y) ∧ IsUnit (x + y) ∧
      1 * x ∉ R⁰ ∧ 1 * y ∉ R⁰ ∧ x * y ∉ R⁰ :=
  ⟨e.symm (0, 1), e.symm (1, 0), e.unit_sum_notMem_nonZeroDivisors_mul_triangle huA huB⟩

/-- Existential annihilator-witness corollary of `RingEquiv.unit_sum_zero_divisor_mul_triangle`:
given `e : R ≃+* A × B` onto a product of nontrivial commutative rings with `2` invertible, there
exist pairwise-distinct `1, x, y : R` whose pairwise sums are units and whose pairwise products
admit nonzero annihilators in `R`. -/
theorem exists_unit_sum_zero_divisor_mul_triangle {R A B : Type*}
    [CommRing R] [CommRing A] [CommRing B] [Nontrivial A] [Nontrivial B]
    (e : R ≃+* A × B) (huA : IsUnit (2 : A)) (huB : IsUnit (2 : B)) :
    ∃ x y : R,
      (1 : R) ≠ x ∧ (1 : R) ≠ y ∧ x ≠ y ∧
      IsUnit (1 + x) ∧ IsUnit (1 + y) ∧ IsUnit (x + y) ∧
      (∃ z : R, z ≠ 0 ∧ (1 * x) * z = 0) ∧
      (∃ z : R, z ≠ 0 ∧ (1 * y) * z = 0) ∧
      (∃ z : R, z ≠ 0 ∧ (x * y) * z = 0) :=
  ⟨e.symm (0, 1), e.symm (1, 0), e.unit_sum_zero_divisor_mul_triangle huA huB⟩

end RingEquiv

namespace ZMod

/-- If `n ≥ 2` is an odd natural number that is not a prime power, then there exist `x, y : ZMod n`
such that `1, x, y` are pairwise distinct, `1 + x, 1 + y, x + y` are units, and
`1 * x, 1 * y, x * y ∉ (ZMod n)⁰`. -/
theorem exists_crt_triangle_of_odd_not_isPrimePow {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n)
    (hnp : ¬ IsPrimePow n) :
    ∃ x y : ZMod n,
      (1 : ZMod n) ≠ x ∧ (1 : ZMod n) ≠ y ∧ x ≠ y ∧
      IsUnit (1 + x) ∧ IsUnit (1 + y) ∧ IsUnit (x + y) ∧
      1 * x ∉ (ZMod n)⁰ ∧ 1 * y ∉ (ZMod n)⁰ ∧ x * y ∉ (ZMod n)⁰ := by
  obtain ⟨a, b, hab, ha2, hb2, hcop, hodda, hoddb⟩ :=
    Nat.exists_coprime_odd_mul_of_odd_not_isPrimePow hn hodd hnp
  have : Nontrivial (ZMod a) := nontrivial_of_two_le ha2
  have : Nontrivial (ZMod b) := nontrivial_of_two_le hb2
  let e : ZMod n ≃+* ZMod a × ZMod b :=
    (ZMod.ringEquivCongr hab.symm).trans (ZMod.chineseRemainder hcop)
  exact e.exists_unit_sum_notMem_nonZeroDivisors_mul_triangle
    (isUnit_two_of_odd hodda) (isUnit_two_of_odd hoddb)

/-- If `n ≥ 2` is an odd natural number satisfying `n ≠ p ^ k` for all primes `p` and all `k : ℕ`,
then there exist `x, y : ZMod n` such that `1, x, y` are pairwise distinct, `1 + x, 1 + y, x + y`
are units, and `1 * x, 1 * y, x * y ∉ (ZMod n)⁰`. -/
theorem exists_crt_triangle_of_odd_forall_ne_prime_pow {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n)
    (hnp : ∀ p k : ℕ, p.Prime → n ≠ p ^ k) :
    ∃ x y : ZMod n,
      (1 : ZMod n) ≠ x ∧ (1 : ZMod n) ≠ y ∧ x ≠ y ∧
      IsUnit (1 + x) ∧ IsUnit (1 + y) ∧ IsUnit (x + y) ∧
      1 * x ∉ (ZMod n)⁰ ∧ 1 * y ∉ (ZMod n)⁰ ∧ x * y ∉ (ZMod n)⁰ := by
  refine exists_crt_triangle_of_odd_not_isPrimePow hn hodd ?_
  rw [isPrimePow_nat_iff]
  rintro ⟨p, k, hp, _, hpk⟩
  exact hnp p k hp hpk.symm

end ZMod

end ZModChineseRemainderTriangles

section ConcreteWitnesses

namespace ZMod

/-- The nontrivial residue ring `ZMod 9` (`9 = 3 ^ 2`) is a local ring with `6` units and `3` zero
divisors. -/
theorem isLocalRing_nine_witness :
    Nontrivial (ZMod 9) ∧ IsLocalRing (ZMod 9) ∧
      Nat.card {x : ZMod 9 // IsUnit x} = 6 ∧
      Nat.card {x : ZMod 9 // x ∉ (ZMod 9)⁰} = 3 := by
  have hloc : IsLocalRing (ZMod (3 ^ 2)) := isLocalRing_prime_pow Nat.prime_three (by omega)
  have hu : Nat.card {x : ZMod (3 ^ 2) // IsUnit x} = 3 ^ (2 - 1) * (3 - 1) :=
    card_isUnit_prime_pow Nat.prime_three (by omega)
  have hz : Nat.card {x : ZMod (3 ^ 2) // x ∉ (ZMod (3 ^ 2))⁰} = 3 ^ (2 - 1) :=
    card_notMem_nonZeroDivisors_prime_pow Nat.prime_three (by omega)
  exact ⟨nontrivial_of_two_le (by omega), hloc, hu, hz⟩

/-- The nontrivial residue ring `ZMod 6` (`6 = 2 * 3`) has `2` maximal ideals and is not local. -/
theorem not_isLocalRing_six_witness :
    Nontrivial (ZMod 6) ∧ ¬ IsLocalRing (ZMod 6) ∧
      Nat.card {m : Ideal (ZMod 6) // m.IsMaximal} = 2 := by
  have hpf : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.Coprime.primeFactors_mul (by decide),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    rfl
  have hcard : (6 : ℕ).primeFactors.card = 2 := hpf ▸ by decide
  have hmax : Nat.card {m : Ideal (ZMod 6) // m.IsMaximal} = 2 :=
    (card_maximalIdeal_eq_card_primeFactors (by decide)).trans hcard
  have hnloc : ¬ IsLocalRing (ZMod 6) := by
    rw [isLocalRing_iff_isPrimePow (by omega), isPrimePow_iff_card_primeFactors_eq_one, hcard]
    omega
  exact ⟨nontrivial_of_two_le (by omega), hnloc, hmax⟩

/-- In the nontrivial residue ring `ZMod 15` (`15 = 3 * 5`), `(6 : ZMod 15)` and `(10 : ZMod 15)`
form a Chinese remainder unit-sum and zero-divisor-product triangle with `(1 : ZMod 15)`. -/
theorem crt_triangle_fifteen_witness :
    Nontrivial (ZMod 15) ∧
      (1 : ZMod 15) ≠ 6 ∧ (1 : ZMod 15) ≠ 10 ∧ (6 : ZMod 15) ≠ 10 ∧
      IsUnit ((1 : ZMod 15) + 6) ∧ IsUnit ((1 : ZMod 15) + 10) ∧
      IsUnit ((6 : ZMod 15) + 10) ∧
      (1 : ZMod 15) * 6 ∉ (ZMod 15)⁰ ∧
      (1 : ZMod 15) * 10 ∉ (ZMod 15)⁰ ∧
      (6 : ZMod 15) * 10 ∉ (ZMod 15)⁰ := by
  have : Nontrivial (ZMod 15) := nontrivial_of_two_le (by omega)
  have hu7 : IsUnit ((1 : ZMod 15) + 6) := (ZMod.isUnit_iff_coprime 7 15).mpr (by decide)
  have hu11 : IsUnit ((1 : ZMod 15) + 10) := (ZMod.isUnit_iff_coprime 11 15).mpr (by decide)
  have hu16 : IsUnit ((6 : ZMod 15) + 10) :=
    (show (6 : ZMod 15) + 10 = 1 by decide) ▸ isUnit_one
  have hz6 : (1 : ZMod 15) * 6 ∉ (ZMod 15)⁰ :=
    notMem_nonZeroDivisors_iff_left.mpr ⟨5, by decide, by decide⟩
  have hz10 : (1 : ZMod 15) * 10 ∉ (ZMod 15)⁰ :=
    notMem_nonZeroDivisors_iff_left.mpr ⟨3, by decide, by decide⟩
  have hz60 : (6 : ZMod 15) * 10 ∉ (ZMod 15)⁰ :=
    (show (6 : ZMod 15) * 10 = 0 by decide) ▸ zero_notMem_nonZeroDivisors
  exact ⟨this, by decide, by decide, by decide, hu7, hu11, hu16, hz6, hz10, hz60⟩

end ZMod

end ConcreteWitnesses
