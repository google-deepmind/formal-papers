module

public import PaperLib.Combinatorics.Additive.WeightedZeroSum
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Modular Unit-Power Weight Sets and Divisibility Reductions for Weighted Zero-Sums

This module develops modular arithmetic, multiplicative supermultiplicativity, Chinese Remainder
Theorem decompositions, prime-divisibility lifting, and modulo-`3` prime-power factorizations
for `A`-weighted zero-sum sequences and consecutive zero-sum constants `C_A(n)` over `ZMod n`.

## Main declarations

- **Unit-power weight sets (`ZMod.unitPowSet`)**:
  `ZMod.unitPowSet`, `ZMod.unitPowSet_def`, `ZMod.mem_unitPowSet_iff`,
  `ZMod.unitPowSet_one_exponent`, `ZMod.unitPowSet_one_eq_ne_zero_of_prime`,
  `ZMod.unitPowSet_zero_exponent`, `ZMod.one_mem_unitPowSet`,
  `ZMod.pow_mem_unitPowSet`, `ZMod.neg_one_mem_unitPowSet_of_odd`, `ZMod.unitPowSet_nonempty`,
  `ZMod.mul_mem_unitPowSet`, `ZMod.zero_notMem_unitPowSet`, `ZMod.unitPowSet_subset_isUnit`,
  `ZMod.coe_mem_unitPowSet_iff`, `ZMod.castHom_mem_unitPowSet`,
  `ZMod.castHom_image_unitPowSet_subset`, `ZMod.castHom_image_unitPowSet_eq`,
  `ZMod.index_powMonoidHom_two_of_prime`, `ZMod.index_powMonoidHom_three_of_prime`,
  `ZMod.natCard_unitPowSet_two_of_prime`, `ZMod.natCard_unitPowSet_three_of_prime`,
  `ZMod.unitPowSet_eq_one_of_coprime_totient`, and `ZMod.unitPowSet_three_eq_one_of_prime_pow`.
- **Multiplicative supermultiplicativity & CRT reductions**:
  `ZMod.weightedConsecZeroSum_mul_ge`, `ZMod.weightedConsecZeroSum_unitPowSet_mul_ge`,
  `ZMod.weightedConsecZeroSum_unitPowSet_one_ge_two_pow`,
  `ZMod.isWeightedZeroSum_unitPowSet_iff_forall_primeFactors`, and
  `ZMod.isWeightedZeroSum_unitPowSet_one_iff_forall_primeFactors`.
- **Divisible-block lifting & equal-block pigeonhole**:
  `List.exists_infix_forall_not_of_countP_lt`, `List.natCard_subtype_eq_countP`,
  `ZMod.isUnit_castHom_primePow_iff_not_dvd`, `ZMod.dvd_val_iff_prime_dvd`,
  `ZMod.isWeightedZeroSum_unitPowSet_of_dvd_val`, and
  `ZMod.hasWeightedConsecZeroSum_unitPowSet_of_dvd_val`.
- **Prime-residue factorization modulo `3` (`Nat.oneModThreePart`, `Nat.nonOneModThreePart`)**:
  canonical split of `n` into prime powers with `p ≡ 1 (mod 3)` vs `p ≢ 1 (mod 3)` together with
  multiplicative, coprimality, prime-divisibility, division, and `Ω` identities.
- **Concrete non-vacuity and sharpness witnesses**:
  `ZMod.fifteen_crt_weightedZeroSum_witnesses`, `ZMod.nine_cubic_unitPowSet_sharpness`, and
  `Nat.modThree_factorization_witnesses`.

## References

* Santanu Mondal, Krishnendu Paul, Shameek Paul, *On a different weighted zero-sum constant*,
  arXiv:2110.02539 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ArithmeticFunction.Omega Pointwise

section Helpers

private lemma exists_infix_of_infix_map {α β : Type*} (f : α → β) {S : List α} {T' : List β}
    (h : T' <:+: S.map f) : ∃ T, T <:+: S ∧ T.map f = T' := by
  rcases h with ⟨L', R', hLR⟩
  refine ⟨(S.drop L'.length).take T'.length, ?_, ?_⟩
  · exact List.infix_iff_prefix_suffix.mpr
      ⟨S.drop L'.length, List.take_prefix _ _, List.drop_suffix _ _⟩
  · rw [List.map_take, List.map_drop, ← hLR, List.append_assoc, List.drop_left, List.take_left]

end Helpers

/-! ### 1. Unit-Power Weight Sets in `ZMod n` -/

namespace ZMod

/-- The set of `j`-th powers of units in `ZMod n`: `U(n)^j = {x ^ j : x ∈ (ZMod n)ˣ}`. -/
def unitPowSet (n j : ℕ) : Set (ZMod n) :=
  {a : ZMod n | ∃ u : (ZMod n)ˣ, (u : ZMod n) ^ j = a}

theorem unitPowSet_def (n j : ℕ) :
    unitPowSet n j = {a : ZMod n | ∃ u : (ZMod n)ˣ, (u : ZMod n) ^ j = a} := rfl

@[simp, grind =]
theorem mem_unitPowSet_iff {n j : ℕ} {a : ZMod n} :
    a ∈ unitPowSet n j ↔ ∃ u : (ZMod n)ˣ, (u : ZMod n) ^ j = a := Iff.rfl

@[simp]
theorem unitPowSet_one_exponent (n : ℕ) : unitPowSet n 1 = {a : ZMod n | IsUnit a} := by
  ext a
  simp only [mem_unitPowSet_iff, pow_one, Set.mem_ofPred_eq, IsUnit]

/-- For a prime `p`, the unit set `U(p)` equals `ZMod p \ {0}`. -/
theorem unitPowSet_one_eq_ne_zero_of_prime {p : ℕ} (hp : p.Prime) :
    unitPowSet p 1 = {x : ZMod p | x ≠ 0} := by
  have : Fact p.Prime := ⟨hp⟩
  ext x
  simp [isUnit_iff_ne_zero]

@[simp]
theorem unitPowSet_zero_exponent (n : ℕ) : unitPowSet n 0 = {(1 : ZMod n)} := by
  ext a
  simp only [mem_unitPowSet_iff, pow_zero, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨1, h.symm⟩⟩

theorem one_mem_unitPowSet (n j : ℕ) : (1 : ZMod n) ∈ unitPowSet n j :=
  ⟨1, by simp⟩

theorem pow_mem_unitPowSet {n : ℕ} (j : ℕ) (u : (ZMod n)ˣ) :
    (u : ZMod n) ^ j ∈ unitPowSet n j :=
  ⟨u, rfl⟩

theorem neg_one_mem_unitPowSet_of_odd {n j : ℕ} (hj : Odd j) :
    (-1 : ZMod n) ∈ unitPowSet n j :=
  ⟨-1, by simp [hj.neg_one_pow]⟩

theorem unitPowSet_nonempty (n j : ℕ) : (unitPowSet n j).Nonempty :=
  ⟨1, one_mem_unitPowSet n j⟩

theorem mul_mem_unitPowSet {n j : ℕ} {a b : ZMod n} (ha : a ∈ unitPowSet n j)
    (hb : b ∈ unitPowSet n j) : a * b ∈ unitPowSet n j := by
  rcases ha with ⟨u, rfl⟩
  rcases hb with ⟨v, rfl⟩
  exact ⟨u * v, by simp [mul_pow]⟩

theorem zero_notMem_unitPowSet {n j : ℕ} [Nontrivial (ZMod n)] :
    (0 : ZMod n) ∉ unitPowSet n j := by
  rintro ⟨u, hu⟩
  exact (u ^ j).ne_zero (by simpa using hu)

theorem unitPowSet_subset_isUnit (n j : ℕ) : unitPowSet n j ⊆ {a : ZMod n | IsUnit a} := by
  rintro a ⟨u, rfl⟩
  exact (u ^ j).isUnit

/-- A unit `u : (ZMod n)ˣ` coerces into `unitPowSet n j` if and only if `u` lies in the range
of `powMonoidHom j`. -/
theorem coe_mem_unitPowSet_iff {n j : ℕ} {u : (ZMod n)ˣ} :
    (u : ZMod n) ∈ unitPowSet n j ↔ u ∈ (powMonoidHom j : (ZMod n)ˣ →* (ZMod n)ˣ).range := by
  simp [mem_unitPowSet_iff, powMonoidHom_apply, Units.ext_iff, eq_comm]

theorem castHom_mem_unitPowSet {m n j : ℕ} (hm : m ∣ n) {a : ZMod n} (ha : a ∈ unitPowSet n j) :
    castHom hm (ZMod m) a ∈ unitPowSet m j := by
  rcases ha with ⟨u, rfl⟩
  refine ⟨unitsMap hm u, ?_⟩
  rw [unitsMap_val, map_pow, ZMod.castHom_apply]

theorem castHom_image_unitPowSet_subset {m n j : ℕ} (hm : m ∣ n) :
    castHom hm (ZMod m) '' unitPowSet n j ⊆ unitPowSet m j := by
  rintro _ ⟨a, ha, rfl⟩
  exact castHom_mem_unitPowSet hm ha

/-- When `n ≠ 0` and `m ∣ n`, the canonical quotient map `ZMod n →+* ZMod m` maps `U(n)^j`
surjectively onto `U(m)^j`. -/
theorem castHom_image_unitPowSet_eq {m n j : ℕ} [NeZero n] (hm : m ∣ n) :
    castHom hm (ZMod m) '' unitPowSet n j = unitPowSet m j := by
  apply Set.Subset.antisymm (castHom_image_unitPowSet_subset hm)
  rintro _ ⟨v, rfl⟩
  obtain ⟨u, rfl⟩ := unitsMap_surjective hm v
  refine ⟨(u : ZMod n) ^ j, ⟨u, rfl⟩, ?_⟩
  rw [unitsMap_val, map_pow, ZMod.castHom_apply]

private lemma card_unitPowSet_eq_natCard_range {n j : ℕ} :
    Nat.card (unitPowSet n j) =
      Nat.card (powMonoidHom j : (ZMod n)ˣ →* (ZMod n)ˣ).range := by
  let G := (powMonoidHom j : (ZMod n)ˣ →* (ZMod n)ˣ).range
  refine Nat.card_congr ?_
  refine Equiv.symm (Equiv.ofBijective (fun u : G ↦ ⟨(u.val : ZMod n), ?_⟩) ⟨?_, ?_⟩)
  · exact coe_mem_unitPowSet_iff.mpr u.property
  · intro u v h
    exact Subtype.ext (Units.ext (congrArg Subtype.val h))
  · rintro ⟨a, ha⟩
    rcases ha with ⟨w, rfl⟩
    exact ⟨⟨w ^ j, ⟨w, rfl⟩⟩, rfl⟩

/-- For an odd prime `p`, the quadratic residue subgroup `(powMonoidHom 2).range` has index `2`
in `(ZMod p)ˣ`. -/
theorem index_powMonoidHom_two_of_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (powMonoidHom 2 : (ZMod p)ˣ →* (ZMod p)ˣ).range.index = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [IsCyclic.index_powMonoidHom_range, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime hp]
  have hp_odd := hp.eq_two_or_odd.resolve_left hp2
  have hdvd : 2 ∣ p - 1 := Nat.dvd_of_mod_eq_zero (by omega)
  exact Nat.gcd_eq_right hdvd

/-- For a prime `p ≡ 1 [MOD 3]`, the cubic residue subgroup `(powMonoidHom 3).range` has index `3`
in `(ZMod p)ˣ`. -/
theorem index_powMonoidHom_three_of_prime {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    (powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ).range.index = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [IsCyclic.index_powMonoidHom_range, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime hp]
  have hdvd : 3 ∣ p - 1 := by omega
  exact Nat.gcd_eq_right hdvd

/-- For an odd prime `p`, `|U(p)^2| = (p - 1) / 2`. -/
theorem natCard_unitPowSet_two_of_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card (unitPowSet p 2) = (p - 1) / 2 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [card_unitPowSet_eq_natCard_range]
  set G := (powMonoidHom 2 : (ZMod p)ˣ →* (ZMod p)ˣ).range
  have hmul : Nat.card G * G.index = Nat.card (ZMod p)ˣ := Subgroup.card_mul_index G
  rw [index_powMonoidHom_two_of_prime hp hp2] at hmul
  rw [Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units_eq_totient,
    Nat.totient_prime hp] at hmul
  omega

/-- For a prime `p ≡ 1 [MOD 3]`, `|U(p)^3| = (p - 1) / 3`. -/
theorem natCard_unitPowSet_three_of_prime {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    Nat.card (unitPowSet p 3) = (p - 1) / 3 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [card_unitPowSet_eq_natCard_range]
  set G := (powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ).range
  have hmul : Nat.card G * G.index = Nat.card (ZMod p)ˣ := Subgroup.card_mul_index G
  rw [index_powMonoidHom_three_of_prime hp hp3] at hmul
  rw [Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units_eq_totient,
    Nat.totient_prime hp] at hmul
  omega

/-- When `j` is coprime to `φ(n)`, every unit in `ZMod n` is a `j`-th power of a unit, so
`U(n)^j = U(n)`. -/
theorem unitPowSet_eq_one_of_coprime_totient {n j : ℕ} (hcop : Nat.Coprime j n.totient) :
    unitPowSet n j = unitPowSet n 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.totient_zero, Nat.coprime_zero_right] at hcop
    subst hcop; rfl
  · have : NeZero n := ⟨hn⟩
    apply Set.Subset.antisymm
    · rw [unitPowSet_one_exponent]
      exact unitPowSet_subset_isUnit n j
    · rintro _ ⟨u, rfl⟩
      have hkpos : 0 < n.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
      have : NeZero n.totient := ⟨hkpos.ne'⟩
      rcases eq_or_ne n.totient 1 with hk1 | hk1
      · have hcardU : Nat.card (ZMod n)ˣ = 1 := by
          rw [Nat.card_eq_fintype_card, card_units_eq_totient, hk1]
        have hu : u = 1 := by
          have hpow := pow_card_eq_one' (x := u)
          rwa [hcardU, pow_one] at hpow
        rw [pow_one, hu, Units.val_one]
        exact one_mem_unitPowSet n j
      · let d : ℕ := ((j : ZMod n.totient)⁻¹).val
        have hjd : ((d * j : ℕ) : ZMod n.totient) = 1 := by
          dsimp only [d]
          rw [Nat.cast_mul, mul_comm, ZMod.mul_val_inv hcop]
        have hmod : d * j ≡ 1 [MOD n.totient] := by
          rw [← ZMod.natCast_eq_natCast_iff]
          simpa using hjd
        have hmod' : (d * j) % n.totient = 1 := by
          rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < n.totient)] at hmod
          exact hmod
        let q : ℕ := d * j / n.totient
        have hdjeq : d * j = n.totient * q + 1 := by
          have hdiv := Nat.div_add_mod (d * j) n.totient
          rw [hmod'] at hdiv
          exact hdiv.symm
        have huk : u ^ n.totient = 1 := by
          have hcardU : Nat.card (ZMod n)ˣ = n.totient := by
            rw [Nat.card_eq_fintype_card, card_units_eq_totient]
          simpa [hcardU] using pow_card_eq_one' (x := u)
        have hu_pow : (u ^ d) ^ j = u := by
          rw [← pow_mul, hdjeq, pow_add, pow_mul, huk, one_pow, one_mul, pow_one]
        refine ⟨u ^ d, ?_⟩
        rw [← Units.val_pow_eq_pow_val, hu_pow, pow_one]

/-- When `p` is prime with `p ≠ 3` and `p % 3 ≠ 1` (i.e., `p = 2` or `p ≡ 2 [MOD 3]`),
`U(p ^ r)^3 = U(p ^ r)` for every `r : ℕ`. -/
theorem unitPowSet_three_eq_one_of_prime_pow {p r : ℕ} (hp : p.Prime) (hp3 : p % 3 ≠ 1)
    (hpne3 : p ≠ 3) : unitPowSet (p ^ r) 3 = unitPowSet (p ^ r) 1 := by
  apply unitPowSet_eq_one_of_coprime_totient
  rcases r with _ | r
  · simp
  · rw [Nat.totient_prime_pow hp (Nat.succ_pos r)]
    refine Nat.Coprime.mul_right ?_ ?_
    · refine Nat.Coprime.pow_right r ?_
      rw [Nat.prime_three.coprime_iff_not_dvd]
      intro hdvd
      exact hpne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hdvd).symm
    · have := hp.one_lt
      rw [Nat.prime_three.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
      omega

end ZMod

/-! ### 2. Supermultiplicativity of `C_A(n)` and CRT Characterization -/

namespace ZMod

section SupermultHelpers

private lemma isWeightedZeroSum_castHom_of_mul {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    {A : Set (ZMod (m₁ * m₂))} {A₁ : Set (ZMod m₁)}
    (hf₁ : castHom (dvd_mul_right m₁ m₂) (ZMod m₁) '' A ⊆ A₁)
    {U : List (ZMod (m₁ * m₂))}
    (hU : (U.map fun x ↦ (m₂ : ZMod (m₁ * m₂)) * x).IsWeightedZeroSum A) :
    (U.map (castHom (dvd_mul_right m₁ m₂) (ZMod m₁))).IsWeightedZeroSum A₁ := by
  have : NeZero (m₁ * m₂) := NeZero.mul
  rcases hU with ⟨a, ha, hzero⟩
  have hlen : (U.map fun x ↦ (m₂ : ZMod (m₁ * m₂)) * x).length = U.length := List.length_map _
  have hlen1 : (U.map (castHom (dvd_mul_right m₁ m₂) (ZMod m₁))).length = U.length :=
    List.length_map _
  refine ⟨fun i ↦ castHom (dvd_mul_right m₁ m₂) (ZMod m₁) (a (i.cast (hlen1.trans hlen.symm))),
    fun i ↦ hf₁ ⟨_, ha _, rfl⟩, ?_⟩
  have hsum_cast :
      ((m₂ * ∑ i : Fin U.length,
          (a (i.cast hlen.symm)).val * U[i].val : ℕ) : ZMod (m₁ * m₂)) = 0 := by
    calc
      ((m₂ * ∑ i : Fin U.length,
          (a (i.cast hlen.symm)).val * U[i].val : ℕ) : ZMod (m₁ * m₂))
          = ∑ i : Fin U.length,
              a (i.cast hlen.symm) * ((m₂ : ZMod (m₁ * m₂)) * U[i]) := by
            push_cast
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [ZMod.natCast_zmod_val]
            ring
      _ = ∑ i : Fin (U.map fun x ↦ (m₂ : ZMod (m₁ * m₂)) * x).length,
            a i * (U.map fun x ↦ (m₂ : ZMod (m₁ * m₂)) * x)[i] := by
          exact Fintype.sum_equiv (finCongr hlen.symm) _
            (fun i ↦ a i * (U.map fun x ↦ (m₂ : ZMod (m₁ * m₂)) * x)[i]) fun i ↦ by
              simp [List.getElem_map]
      _ = 0 := by simpa [smul_eq_mul] using hzero
  have hdvd_mul : m₁ * m₂ ∣ m₂ * ∑ i : Fin U.length, (a (i.cast hlen.symm)).val * U[i].val :=
    (ZMod.natCast_eq_zero_iff _ (m₁ * m₂)).mp hsum_cast
  have hm2_pos : 0 < m₂ := Nat.pos_of_ne_zero (NeZero.ne m₂)
  have hdvd : m₁ ∣ ∑ i : Fin U.length, (a (i.cast hlen.symm)).val * U[i].val :=
    (Nat.mul_dvd_mul_iff_left hm2_pos).mp (dvd_trans (dvd_of_eq (mul_comm m₂ m₁)) hdvd_mul)
  have hzero1 :
      ((∑ i : Fin U.length, (a (i.cast hlen.symm)).val * U[i].val : ℕ) : ZMod m₁) = 0 :=
    (ZMod.natCast_eq_zero_iff _ m₁).mpr hdvd
  have hcast_mul : ∀ x y : ZMod (m₁ * m₂),
      castHom (dvd_mul_right m₁ m₂) (ZMod m₁) x *
        castHom (dvd_mul_right m₁ m₂) (ZMod m₁) y = ((x.val * y.val : ℕ) : ZMod m₁) := by
    intro x y
    conv_lhs => rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y]
    rw [ZMod.castHom_apply, ZMod.castHom_apply, ZMod.cast_natCast (dvd_mul_right m₁ m₂),
      ZMod.cast_natCast (dvd_mul_right m₁ m₂), Nat.cast_mul]
  refine (Fintype.sum_equiv (finCongr hlen1) _
    (fun i : Fin U.length ↦
      castHom (dvd_mul_right m₁ m₂) (ZMod m₁) (a (i.cast hlen.symm)) •
        castHom (dvd_mul_right m₁ m₂) (ZMod m₁) U[i]) fun i ↦ by simp).trans ?_
  calc
    ∑ i : Fin U.length,
        castHom (dvd_mul_right m₁ m₂) (ZMod m₁) (a (i.cast hlen.symm)) •
          castHom (dvd_mul_right m₁ m₂) (ZMod m₁) U[i]
        = ((∑ i : Fin U.length, (a (i.cast hlen.symm)).val * U[i].val : ℕ) : ZMod m₁) := by
          push_cast
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_eq_mul, hcast_mul, Nat.cast_mul]
    _ = 0 := hzero1

private def taggedInterleave {M : Type*} (G₁ : List M) : List M → List (M ⊕ M)
  | [] => G₁.map Sum.inl
  | y :: ys => G₁.map Sum.inl ++ [Sum.inr y] ++ taggedInterleave G₁ ys

private lemma taggedInterleave_length_add_one {M : Type*} (G₁ S₂ : List M) :
    (taggedInterleave G₁ S₂).length + 1 = (S₂.length + 1) * (G₁.length + 1) := by
  induction S₂ with
  | nil => simp [taggedInterleave]
  | cons y ys ih =>
    simp only [taggedInterleave, List.length_append, List.length_map, List.length_cons]
    calc
      G₁.length + 1 + (taggedInterleave G₁ ys).length + 1
          = (G₁.length + 1) + ((taggedInterleave G₁ ys).length + 1) := by omega
      _ = (G₁.length + 1) + (ys.length + 1) * (G₁.length + 1) := by rw [ih]
      _ = (ys.length + 1 + 1) * (G₁.length + 1) := by ring

private lemma filterMap_taggedInterleave_getRight {M : Type*} (G₁ S₂ : List M) :
    (taggedInterleave G₁ S₂).filterMap (@Sum.getRight? M M) = S₂ := by
  induction S₂ with
  | nil => simp [taggedInterleave, List.filterMap_map]
  | cons y ys ih =>
    simp only [taggedInterleave, List.filterMap_append, List.filterMap_map]
    have hnone : G₁.filterMap (@Sum.getRight? M M ∘ Sum.inl) = [] := by
      simp [Function.comp_def]
    simp [hnone, ih]

private lemma infix_taggedInterleave_of_no_inr {M : Type*} (G₁ : List M) :
    ∀ {S₂ : List M} {T : List (M ⊕ M)},
      T <:+: taggedInterleave G₁ S₂ → (∀ y, Sum.inr y ∉ T) → T <:+: G₁.map Sum.inl
  | [], _, hinf, _ => hinf
  | y :: ys, T, hinf, hno => by
    simp only [taggedInterleave] at hinf
    rcases hinf with ⟨L, R, hLR⟩
    set G := G₁.map (Sum.inl : M → M ⊕ M)
    by_cases h1 : L.length + T.length ≤ G.length
    · refine ⟨L, R.take (G.length - (L.length + T.length)), ?_⟩
      have hs : (G ++ [Sum.inr y] ++ taggedInterleave G₁ ys).take G.length = G := by
        rw [List.append_assoc, List.take_left]
      have hlt : (L ++ T).length ≤ G.length := by simpa [List.length_append] using h1
      conv_rhs => rw [← hs, ← hLR, List.take_append, List.take_of_length_le hlt, List.length_append]
    · by_cases h2 : G.length + 1 ≤ L.length
      · refine infix_taggedInterleave_of_no_inr G₁ (S₂ := ys)
          ⟨L.drop (G.length + 1), R, ?_⟩ hno
        have hs : (G ++ [Sum.inr y] ++ taggedInterleave G₁ ys).drop (G.length + 1) =
            taggedInterleave G₁ ys := by
          have hlen : (G ++ [Sum.inr y]).length = G.length + 1 := by simp
          rw [← hlen, List.drop_left]
        rw [← hs, ← hLR, List.append_assoc L T R, List.drop_append_of_le_length h2,
          List.append_assoc]
      · exfalso
        have hpos : G.length - L.length < T.length := by omega
        have hLle : L.length ≤ G.length := by omega
        have hget : (G ++ [Sum.inr y] ++ taggedInterleave G₁ ys)[G.length]? = some (Sum.inr y) := by
          simp [List.append_assoc]
        have hget' : (L ++ T ++ R)[G.length]? = some (T[G.length - L.length]'hpos) := by
          rw [List.append_assoc, List.getElem?_append_right hLle,
            List.getElem?_append_left (by omega), List.getElem?_eq_getElem hpos]
        have heq_opt : some (T[G.length - L.length]'hpos) = some (Sum.inr y) := by
          rw [← hget', hLR, hget]
        exact hno y (Option.some.inj heq_opt ▸ List.getElem_mem hpos)

private lemma filterMap_getRight_sum_eq {R R' : Type*} [Ring R] [Ring R']
    (σ : R →+* R') {A : Set R} {A' : Set R'} (hA : σ '' A ⊆ A') :
    ∀ {L : List (R ⊕ R)} (a : Fin L.length → R),
      (∀ i, a i ∈ A) → (∀ z, Sum.inl z ∈ L → σ z = 0) →
      ∃ b : Fin ((L.filterMap (@Sum.getRight? R R)).map σ).length → R',
        (∀ j, b j ∈ A') ∧
        ∑ j, b j * ((L.filterMap (@Sum.getRight? R R)).map σ)[j] =
          σ (∑ i : Fin L.length, a i * (L.map (Sum.elim id id))[i.cast (List.length_map _).symm])
  | [], _, _, _ => ⟨Fin.elim0, fun i ↦ i.elim0, by
      change (∑ j : Fin 0, _) = σ (∑ i : Fin 0, _)
      rw [Fin.sum_univ_zero, Fin.sum_univ_zero, map_zero]⟩
  | Sum.inl z :: L, a, ha, hzero => by
    have hz : σ z = 0 := hzero z (by simp)
    obtain ⟨b, hb, hsum⟩ := filterMap_getRight_sum_eq σ hA (fun i ↦ a i.succ)
      (fun i ↦ ha _) (fun w hw ↦ hzero w (by simp [hw]))
    refine ⟨b, hb, ?_⟩
    calc
      ∑ j, b j * (((Sum.inl z :: L).filterMap (@Sum.getRight? R R)).map σ)[j]
          = ∑ j, b j * ((L.filterMap (@Sum.getRight? R R)).map σ)[j] := rfl
      _ = σ (∑ i : Fin L.length,
            a i.succ * (L.map (Sum.elim id id))[i.cast (List.length_map _).symm]) := hsum
      _ = σ (a 0 * z + ∑ i : Fin L.length,
            a i.succ * (L.map (Sum.elim id id))[i.cast (List.length_map _).symm]) := by
          simp [map_add, map_mul, hz]
      _ = σ (∑ i : Fin (Sum.inl z :: L).length,
            a i * ((Sum.inl z :: L).map (Sum.elim id id))[i.cast (List.length_map _).symm]) := by
          congr 1
          change _ = ∑ i : Fin (L.length + 1),
            a i * (z :: L.map (Sum.elim id id))[i.cast (by simp)]
          rw [Fin.sum_univ_succ]
          rfl
  | Sum.inr y :: L, a, ha, hzero => by
    obtain ⟨b, hb, hsum⟩ := filterMap_getRight_sum_eq σ hA (fun i ↦ a i.succ)
      (fun i ↦ ha _) (fun w hw ↦ hzero w (by simp [hw]))
    let b' : Fin (((Sum.inr y :: L).filterMap (@Sum.getRight? R R)).map σ).length → R' :=
      Fin.cons (σ (a 0)) b
    refine ⟨b', Fin.cases (hA ⟨_, ha 0, rfl⟩) hb, ?_⟩
    calc
      ∑ j, b' j * (((Sum.inr y :: L).filterMap (@Sum.getRight? R R)).map σ)[j]
          = σ (a 0) * σ y + ∑ j, b j * ((L.filterMap (@Sum.getRight? R R)).map σ)[j] := by
            change ∑ j : Fin (((L.filterMap (@Sum.getRight? R R)).map σ).length + 1),
                b' j * (σ y :: (L.filterMap (@Sum.getRight? R R)).map σ)[j] = _
            rw [Fin.sum_univ_succ]
            rfl
      _ = σ (a 0 * y + ∑ i : Fin L.length,
            a i.succ * (L.map (Sum.elim id id))[i.cast (List.length_map _).symm]) := by
          rw [hsum, map_add, map_mul]
      _ = σ (∑ i : Fin (Sum.inr y :: L).length,
            a i * ((Sum.inr y :: L).map (Sum.elim id id))[i.cast (List.length_map _).symm]) := by
          congr 1
          change _ = ∑ i : Fin (L.length + 1),
            a i * (y :: L.map (Sum.elim id id))[i.cast (by simp)]
          rw [Fin.sum_univ_succ]
          rfl

private lemma isWeightedZeroSum_filterMap_getRight {R R' : Type*} [Ring R] [Ring R']
    (σ : R →+* R') {A : Set R} {A' : Set R'} (hA : σ '' A ⊆ A') {L : List (R ⊕ R)}
    (hzero : ∀ z, Sum.inl z ∈ L → σ z = 0) (hL : (L.map (Sum.elim id id)).IsWeightedZeroSum A) :
    ((L.filterMap (@Sum.getRight? R R)).map σ).IsWeightedZeroSum A' := by
  rcases hL with ⟨a, ha, hsum⟩
  let aL : Fin L.length → R := fun i ↦ a (i.cast (List.length_map _).symm)
  obtain ⟨b, hb, hbeq⟩ := filterMap_getRight_sum_eq σ hA aL (fun i ↦ ha _) hzero
  refine ⟨b, hb, ?_⟩
  simp_rw [smul_eq_mul] at hbeq hsum ⊢
  rw [hbeq]
  have hsum_eq : ∑ i : Fin L.length,
        aL i * (L.map (Sum.elim id id))[i.cast (List.length_map _).symm] =
      ∑ i : Fin (L.map (Sum.elim id id)).length, a i * (L.map (Sum.elim id id))[i] :=
    Fintype.sum_equiv (finCongr (List.length_map (Sum.elim id id)).symm) _ _ fun i ↦ rfl
  rw [hsum_eq, hsum, map_zero]

private lemma mem_inl_taggedInterleave {M : Type*} {G₁ : List M} :
    ∀ {S₂ : List M} {z : M}, Sum.inl z ∈ taggedInterleave G₁ S₂ → z ∈ G₁
  | [], _, hz => by simpa [taggedInterleave] using hz
  | _ :: _, _, hz => by
    simp only [taggedInterleave, List.mem_append, List.mem_map, List.mem_singleton,
      Sum.inl.injEq, exists_eq_right, reduceCtorEq] at hz
    rcases hz with (hz | hbad) | hz
    · exact hz
    · exact False.elim hbad
    · exact mem_inl_taggedInterleave hz

end SupermultHelpers

/-- **Multiplicative supermultiplicativity of `C_A(n)`**: if `n = m₁ * m₂` with `m₁, m₂ ≠ 0`,
`A, A₁, A₂` are nonempty weight sets with `f_{n,m₁}(A) ⊆ A₁` and `f_{n,m₂}(A) ⊆ A₂`, then
`C_{A₁}(m₁) * C_{A₂}(m₂) ≤ C_A(m₁ * m₂)`. -/
theorem weightedConsecZeroSum_mul_ge {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    {A : Set (ZMod (m₁ * m₂))} (hA : A.Nonempty)
    {A₁ : Set (ZMod m₁)} (hA₁ : A₁.Nonempty)
    {A₂ : Set (ZMod m₂)} (hA₂ : A₂.Nonempty)
    (hf₁ : castHom (dvd_mul_right m₁ m₂) (ZMod m₁) '' A ⊆ A₁)
    (hf₂ : castHom (dvd_mul_left m₂ m₁) (ZMod m₂) '' A ⊆ A₂) :
    Module.weightedConsecZeroSum (ZMod m₁) (ZMod m₁) A₁ *
        Module.weightedConsecZeroSum (ZMod m₂) (ZMod m₂) A₂ ≤
      Module.weightedConsecZeroSum (ZMod (m₁ * m₂)) (ZMod (m₁ * m₂)) A := by
  have : NeZero (m₁ * m₂) := NeZero.mul
  set k := Module.weightedConsecZeroSum (ZMod m₁) (ZMod m₁) A₁
  set l := Module.weightedConsecZeroSum (ZMod m₂) (ZMod m₂) A₂
  have hk_pos : 0 < k := Module.weightedConsecZeroSum_pos (ZMod m₁) (ZMod m₁) hA₁
  have hl_pos : 0 < l := Module.weightedConsecZeroSum_pos (ZMod m₂) (ZMod m₂) hA₂
  obtain ⟨S₁', hlen₁, hno₁⟩ :=
    Module.exists_not_hasWeightedConsecZeroSum_sub_one (ZMod m₁) (ZMod m₁) hA₁
  obtain ⟨S₂', hlen₂, hno₂⟩ :=
    Module.exists_not_hasWeightedConsecZeroSum_sub_one (ZMod m₂) (ZMod m₂) hA₂
  have hsurj₁ : Function.Surjective (castHom (dvd_mul_right m₁ m₂) (ZMod m₁)) :=
    castHom_surjective (dvd_mul_right m₁ m₂)
  have hsurj₂ : Function.Surjective (castHom (dvd_mul_left m₂ m₁) (ZMod m₂)) :=
    castHom_surjective (dvd_mul_left m₂ m₁)
  obtain ⟨S₁, hS₁_len, hS₁_map⟩ : ∃ S₁ : List (ZMod (m₁ * m₂)),
      S₁.length = k - 1 ∧ S₁.map (castHom (dvd_mul_right m₁ m₂) (ZMod m₁)) = S₁' := by
    let g₁ : ZMod m₁ → ZMod (m₁ * m₂) := fun x ↦ (hsurj₁ x).choose
    refine ⟨S₁'.map g₁, by simpa using hlen₁, ?_⟩
    rw [List.map_map]
    conv_rhs => rw [← List.map_id S₁']
    refine List.map_congr_left fun x _ ↦ (hsurj₁ x).choose_spec
  obtain ⟨S₂, hS₂_len, hS₂_map⟩ : ∃ S₂ : List (ZMod (m₁ * m₂)),
      S₂.length = l - 1 ∧ S₂.map (castHom (dvd_mul_left m₂ m₁) (ZMod m₂)) = S₂' := by
    let g₂ : ZMod m₂ → ZMod (m₁ * m₂) := fun y ↦ (hsurj₂ y).choose
    refine ⟨S₂'.map g₂, by simpa using hlen₂, ?_⟩
    rw [List.map_map]
    conv_rhs => rw [← List.map_id S₂']
    refine List.map_congr_left fun y _ ↦ (hsurj₂ y).choose_spec
  let G₁ : List (ZMod (m₁ * m₂)) := S₁.map fun x ↦ (m₂ : ZMod (m₁ * m₂)) * x
  let Tseq : List (ZMod (m₁ * m₂) ⊕ ZMod (m₁ * m₂)) := taggedInterleave G₁ S₂
  let S : List (ZMod (m₁ * m₂)) := Tseq.map (Sum.elim id id)
  have hS_len : S.length = k * l - 1 := by
    have h1 := taggedInterleave_length_add_one G₁ S₂
    have hG1 : G₁.length + 1 = k := by simp [G₁, hS₁_len]; omega
    have hS2 : S₂.length + 1 = l := by omega
    have hS1 : S.length + 1 = k * l := by
      calc
        S.length + 1 = Tseq.length + 1 := by simp [S]
        _ = (S₂.length + 1) * (G₁.length + 1) := h1
        _ = l * k := by rw [hG1, hS2]
        _ = k * l := mul_comm l k
    omega
  suffices hnot : ¬ S.HasWeightedConsecZeroSum A by
    have hlt := (Module.lt_weightedConsecZeroSum_iff (R := ZMod (m₁ * m₂)) (M := ZMod (m₁ * m₂))
      hA).mpr ⟨S, hS_len, hnot⟩
    omega
  rintro ⟨T, hTne, hTinf, hTsum⟩
  obtain ⟨T_tag, hT_inf_tag, hT_map⟩ := exists_infix_of_infix_map (Sum.elim id id) hTinf
  classical
  by_cases hinr : ∃ y, Sum.inr y ∈ T_tag
  · rcases hinr with ⟨y, hy⟩
    let U := T_tag.filterMap Sum.getRight?
    have hUne : U ≠ [] := List.ne_nil_of_mem (List.mem_filterMap.mpr ⟨Sum.inr y, hy, rfl⟩)
    have hUinf : U <:+: S₂ := by
      rcases hT_inf_tag with ⟨L, R, hLR⟩
      refine ⟨L.filterMap Sum.getRight?, R.filterMap Sum.getRight?, ?_⟩
      rw [← List.filterMap_append, ← List.filterMap_append, hLR]
      exact filterMap_taggedInterleave_getRight G₁ S₂
    have hUzero : ∀ z, Sum.inl z ∈ T_tag → castHom (dvd_mul_left m₂ m₁) (ZMod m₂) z = 0 := by
      intro z hz
      have hzG₁ : z ∈ G₁ := mem_inl_taggedInterleave (hT_inf_tag.subset hz)
      rcases List.mem_map.mp hzG₁ with ⟨x, _, rfl⟩
      simp [castHom_apply]
    have hUwzs : (U.map (castHom (dvd_mul_left m₂ m₁) (ZMod m₂))).IsWeightedZeroSum A₂ :=
      isWeightedZeroSum_filterMap_getRight (castHom (dvd_mul_left m₂ m₁) (ZMod m₂)) hf₂
        hUzero (hT_map.symm ▸ hTsum)
    exact hno₂ ⟨U.map (castHom (dvd_mul_left m₂ m₁) (ZMod m₂)), by simpa using hUne,
      hS₂_map ▸ hUinf.map _, hUwzs⟩
  · push Not at hinr
    have hT_G1 : T_tag <:+: G₁.map Sum.inl :=
      infix_taggedInterleave_of_no_inr G₁ hT_inf_tag hinr
    obtain ⟨U₀, hU₀_inf, hU₀_map⟩ := exists_infix_of_infix_map Sum.inl hT_G1
    have hTU₀ : T = U₀ := by
      rw [← hT_map, ← hU₀_map, List.map_map]
      simp
    have hU₀_ne : U₀ ≠ [] := hTU₀ ▸ hTne
    obtain ⟨U, hU_inf, hU_map⟩ :=
      exists_infix_of_infix_map (fun x ↦ (m₂ : ZMod (m₁ * m₂)) * x) hU₀_inf
    have hUne : U ≠ [] := fun h ↦ hU₀_ne (by rw [← hU_map, h, List.map_nil])
    have hUwzs : (U.map (castHom (dvd_mul_right m₁ m₂) (ZMod m₁))).IsWeightedZeroSum A₁ :=
      isWeightedZeroSum_castHom_of_mul hf₁ (hU_map.symm ▸ hTU₀ ▸ hTsum)
    exact hno₁ ⟨U.map (castHom (dvd_mul_right m₁ m₂) (ZMod m₁)), by simpa using hUne,
      hS₁_map ▸ hU_inf.map _, hUwzs⟩

/-- **Unit-power supermultiplicativity**: for any `m₁, m₂ ≠ 0` and exponent `j : ℕ`,
`C_{U(m₁)^j}(m₁) * C_{U(m₂)^j}(m₂) ≤ C_{U(m₁ * m₂)^j}(m₁ * m₂)`. -/
theorem weightedConsecZeroSum_unitPowSet_mul_ge (m₁ m₂ j : ℕ) [NeZero m₁] [NeZero m₂] :
    Module.weightedConsecZeroSum (ZMod m₁) (ZMod m₁) (unitPowSet m₁ j) *
        Module.weightedConsecZeroSum (ZMod m₂) (ZMod m₂) (unitPowSet m₂ j) ≤
      Module.weightedConsecZeroSum (ZMod (m₁ * m₂)) (ZMod (m₁ * m₂)) (unitPowSet (m₁ * m₂) j) :=
  weightedConsecZeroSum_mul_ge (unitPowSet_nonempty (m₁ * m₂) j)
    (unitPowSet_nonempty m₁ j) (unitPowSet_nonempty m₂ j)
    (castHom_image_unitPowSet_subset _) (castHom_image_unitPowSet_subset _)

private lemma weightedConsecZeroSum_unitPowSet_one_ge_two_pow_of_prime {p : ℕ} (hp : p.Prime) :
    2 ≤ Module.weightedConsecZeroSum (ZMod p) (ZMod p) (unitPowSet p 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hlt : 1 < Module.weightedConsecZeroSum (ZMod p) (ZMod p) (unitPowSet p 1) := by
    rw [Module.lt_weightedConsecZeroSum_iff (unitPowSet_nonempty p 1)]
    refine ⟨[1], rfl, ?_⟩
    simp only [List.hasWeightedConsecZeroSum_singleton, smul_eq_mul, mul_one]
    rintro ⟨a, ha, rfl⟩
    have : Nontrivial (ZMod p) := nontrivial_iff.mpr hp.ne_one
    exact zero_notMem_unitPowSet ha
  exact hlt

/-- For every nonzero natural number `n`, `C_{U(n)}(n) ≥ 2 ^ Ω(n)`. -/
theorem weightedConsecZeroSum_unitPowSet_one_ge_two_pow :
    ∀ n : ℕ, n ≠ 0 →
      2 ^ Ω n ≤ Module.weightedConsecZeroSum (ZMod n) (ZMod n) (unitPowSet n 1) := by
  intro n hn
  induction hlen : Ω n generalizing n with
  | zero =>
    have hn1 : n = 1 :=
      (ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp hlen).resolve_left hn
    subst hn1
    have : NeZero 1 := ⟨one_ne_zero⟩
    rw [pow_zero]
    exact Module.one_le_weightedConsecZeroSum (ZMod 1) (ZMod 1) (unitPowSet_nonempty 1 1)
  | succ k ih =>
    have h1lt : 1 < n := ArithmeticFunction.cardFactors_pos_iff_one_lt.mp (by omega)
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    rcases hdvd with ⟨m, rfl⟩
    have hp0 : p ≠ 0 := hp.ne_zero
    have hm0 : m ≠ 0 := right_ne_zero_of_mul hn
    have hΩ : Ω (p * m) = 1 + Ω m := by
      rw [ArithmeticFunction.cardFactors_mul hp0 hm0, ArithmeticFunction.cardFactors_apply_prime hp]
    have hmk : Ω m = k := by omega
    have : NeZero p := ⟨hp0⟩
    have : NeZero m := ⟨hm0⟩
    have hsub₁ := weightedConsecZeroSum_unitPowSet_one_ge_two_pow_of_prime hp
    have hsub₂ := ih m hm0 hmk
    have hmul := weightedConsecZeroSum_unitPowSet_mul_ge p m 1
    calc
      2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      _ ≤ Module.weightedConsecZeroSum (ZMod p) (ZMod p) (unitPowSet p 1) *
            Module.weightedConsecZeroSum (ZMod m) (ZMod m) (unitPowSet m 1) :=
          Nat.mul_le_mul hsub₁ hsub₂
      _ ≤ Module.weightedConsecZeroSum (ZMod (p * m)) (ZMod (p * m)) (unitPowSet (p * m) 1) := hmul

private lemma equivPi_apply_eq_castHom {n : ℕ} (hn : n ≠ 0) (p : n.primeFactors) (x : ZMod n) :
    equivPi n hn x p = castHom (Nat.ordProj_dvd n p.val) (ZMod (p.val ^ n.factorization p.val)) x :=
  congrArg (fun φ : ZMod n →+* ZMod (p.val ^ n.factorization p.val) ↦ φ x)
    (Subsingleton.elim ((Pi.evalRingHom _ p).comp (equivPi n hn).toRingHom)
      (castHom (Nat.ordProj_dvd n p.val) _))

/-- **Chinese Remainder characterization**: for `n ≠ 0` and any exponent `j : ℕ`, a sequence `S`
over `ZMod n` is `U(n)^j`-weighted zero-sum if and only if for every prime divisor `p` of `n`,
its reduction modulo `p ^ v_p(n)` is `U(p ^ v_p(n))^j`-weighted zero-sum. -/
theorem isWeightedZeroSum_unitPowSet_iff_forall_primeFactors {n : ℕ} (hn : n ≠ 0) (j : ℕ)
    {S : List (ZMod n)} :
    S.IsWeightedZeroSum (unitPowSet n j) ↔
      ∀ p ∈ n.primeFactors,
        (S.map (castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)))).IsWeightedZeroSum
          (unitPowSet (p ^ n.factorization p) j) := by
  constructor
  · intro hS p _
    exact hS.map_ringHom _ (castHom_image_unitPowSet_subset _)
  · intro hS
    classical
    let e := equivPi n hn
    choose a_p ha_p hsum_p using fun p : n.primeFactors ↦ hS p.val p.property
    choose u_p hu_p using fun (p : n.primeFactors)
        (i : Fin (S.map (castHom (Nat.ordProj_dvd n p.val)
          (ZMod (p.val ^ n.factorization p.val)))).length) ↦
      ha_p p i
    let u : Fin S.length → (ZMod n)ˣ := fun i ↦
      { val := e.symm (fun p ↦ (u_p p (i.cast (List.length_map _).symm) :
          ZMod (p.val ^ n.factorization p.val)))
        inv := e.symm (fun p ↦ ((u_p p (i.cast (List.length_map _).symm))⁻¹ :
          (ZMod (p.val ^ n.factorization p.val))ˣ))
        val_inv := by
          rw [← map_mul, ← map_one e.symm]
          congr 1
          ext p
          simp [Units.mul_inv]
        inv_val := by
          rw [← map_mul, ← map_one e.symm]
          congr 1
          ext p
          simp [Units.inv_mul] }
    refine ⟨fun i ↦ (u i : ZMod n) ^ j, fun i ↦ ⟨u i, rfl⟩, e.injective ?_⟩
    rw [map_zero]
    ext p
    rw [Pi.zero_apply, map_sum, Finset.sum_apply]
    have hcoord : ∀ i : Fin S.length,
        e (((u i : ZMod n) ^ j) • S[i]) p =
          a_p p (i.cast (List.length_map _).symm) •
            (S.map (castHom (Nat.ordProj_dvd n p.val)
              (ZMod (p.val ^ n.factorization p.val))))[i.cast (List.length_map _).symm] := by
      intro i
      rw [smul_eq_mul, map_mul, map_pow, Pi.mul_apply, Pi.pow_apply]
      dsimp only [e]
      rw [equivPi_apply_eq_castHom hn p S[i]]
      have heu : equivPi n hn (u i : ZMod n) p =
          (u_p p (i.cast (List.length_map _).symm) : ZMod (p.val ^ n.factorization p.val)) := by
        simp [u, e]
      rw [heu, hu_p p (i.cast (List.length_map _).symm), smul_eq_mul]
      simp
    have hsum_eq :
        ∑ i : Fin S.length, e (((u i : ZMod n) ^ j) • S[i]) p =
          ∑ i : Fin (S.map (castHom (Nat.ordProj_dvd n p.val)
              (ZMod (p.val ^ n.factorization p.val)))).length,
            a_p p i • (S.map (castHom (Nat.ordProj_dvd n p.val)
              (ZMod (p.val ^ n.factorization p.val))))[i] := by
      refine (Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun i ↦ ?_)
      simpa using hcoord i
    exact hsum_eq.trans (hsum_p p)

/-- Specialization of the CRT characterization to `U(n)`-weighted zero-sum sequences (`j = 1`). -/
theorem isWeightedZeroSum_unitPowSet_one_iff_forall_primeFactors {n : ℕ} (hn : n ≠ 0)
    {S : List (ZMod n)} :
    S.IsWeightedZeroSum (unitPowSet n 1) ↔
      ∀ p ∈ n.primeFactors,
        (S.map (castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)))).IsWeightedZeroSum
          (unitPowSet (p ^ n.factorization p) 1) :=
  isWeightedZeroSum_unitPowSet_iff_forall_primeFactors hn 1

end ZMod

/-! ### 3. Divisible-Block Lifting & Equal-Block Pigeonhole -/

namespace List

/-- Every list of length `d * q` (`0 < d`) having fewer than `d` terms satisfying `P` contains a
contiguous block of length `q` all of whose terms fail `P`. -/
theorem exists_infix_forall_not_of_countP_lt {α : Type*} (P : α → Prop) [DecidablePred P]
    {d q : ℕ} (hd : 0 < d) {S : List α} (hlen : S.length = d * q)
    (hcnt : S.countP (fun x ↦ decide (P x)) < d) :
    ∃ T : List α, T.length = q ∧ T <:+: S ∧ ∀ x ∈ T, ¬ P x := by
  induction d generalizing S with
  | zero => exact (Nat.not_lt_zero 0 hd).elim
  | succ m ih =>
    let H := S.take q
    let R := S.drop q
    have hS_eq : H ++ R = S := List.take_append_drop q S
    have hq_le : q ≤ S.length := by rw [hlen, Nat.succ_mul]; exact Nat.le_add_left q (m * q)
    have hH_len : H.length = q := List.length_take_of_le hq_le
    have hR_len : R.length = m * q := by
      have hsum : H.length + R.length = S.length := by rw [← List.length_append, hS_eq]
      rw [hH_len, hlen, Nat.succ_mul] at hsum
      omega
    have hcnt_sum :
        H.countP (fun x ↦ decide (P x)) + R.countP (fun x ↦ decide (P x)) =
          S.countP (fun x ↦ decide (P x)) := by
      rw [← List.countP_append, hS_eq]
    by_cases hH0 : H.countP (fun x ↦ decide (P x)) = 0
    · refine ⟨H, hH_len, (List.take_prefix q S).isInfix, fun x hx hPx ↦ ?_⟩
      exact absurd (decide_eq_true hPx) (List.countP_eq_zero.mp hH0 x hx)
    · have hm_pos : 0 < m := by omega
      have hR_cnt : R.countP (fun x ↦ decide (P x)) < m := by omega
      obtain ⟨T, hT_len, hT_inf, hT_not⟩ := ih hm_pos hR_len hR_cnt
      exact ⟨T, hT_len, hT_inf.trans (List.drop_suffix q S).isInfix, hT_not⟩

/-- The cardinality of indices in `S` satisfying `P` equals `S.countP (fun x ↦ decide (P x))`. -/
theorem natCard_subtype_eq_countP {α : Type*} (P : α → Prop) [DecidablePred P] (S : List α) :
    Nat.card {i : Fin S.length // P S[i]} = S.countP (fun x ↦ decide (P x)) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  induction S with
  | nil => simp
  | cons a tl ih =>
    simp only [List.length_cons, List.countP_cons]
    have hsplit : (Finset.univ.filter fun i : Fin (tl.length + 1) ↦ P (a :: tl)[i]).card =
        (if P a then 1 else 0) +
          (Finset.univ.filter fun i : Fin tl.length ↦ P tl[i]).card := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
      rfl
    rw [hsplit, ih]
    by_cases ha : P a <;> simp [ha, add_comm]

end List

namespace ZMod

/-- For `p ∈ n.primeFactors`, `castHom ... x : ZMod (p ^ v_p(n))` is a unit if and only if
`¬ p ∣ x.val`. -/
theorem isUnit_castHom_primePow_iff_not_dvd {n p : ℕ} (hp : p ∈ n.primeFactors) (x : ZMod n) :
    IsUnit (castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)) x) ↔ ¬ p ∣ x.val := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have hr_pos : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd hp_prime hn0
    (Nat.dvd_of_mem_primeFactors hp)
  have : NeZero n := ⟨hn0⟩
  have hcast :
      castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)) x =
        ((x.val : ℕ) : ZMod (p ^ n.factorization p)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [ZMod.castHom_apply, ZMod.cast_natCast (Nat.ordProj_dvd n p)]
  rw [hcast, ZMod.isUnit_natCast_iff_not_dvd_pow hp_prime hr_pos]

/-- When `p ∣ n` and `n ≠ 0`, `p ∣ x.val` if and only if `(p : ZMod n) ∣ x`. -/
theorem dvd_val_iff_prime_dvd {n p : ℕ} (hn : n ≠ 0) (hdvd : p ∣ n) (x : ZMod n) :
    p ∣ x.val ↔ (p : ZMod n) ∣ x := by
  have : NeZero n := ⟨hn⟩
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨(q : ZMod n), ?_⟩
    calc
      x = (x.val : ZMod n) := (ZMod.natCast_zmod_val x).symm
      _ = ((p * q : ℕ) : ZMod n) := by rw [hq]
      _ = (p : ZMod n) * (q : ZMod n) := Nat.cast_mul p q
  · rintro ⟨y, rfl⟩
    have hval : ((p : ZMod n) * y).val = (p * y.val) % n := by
      have hy : (p : ZMod n) * y = ((p * y.val : ℕ) : ZMod n) := by
        simp [Nat.cast_mul]
      rw [hy, ZMod.val_natCast]
    rw [hval]
    exact Nat.dvd_mod_iff hdvd |>.mpr (dvd_mul_right p y.val)

/-- **Divisible-block lifting (sequence level)**: if `n ≠ 0`, `p ∣ n`, every term `x` of `S`
over `ZMod n` has `p ∣ x.val`, and the divided sequence in `ZMod (n / p)` is
`U(n / p)^j`-weighted zero-sum, then `S` is `U(n)^j`-weighted zero-sum. -/
theorem isWeightedZeroSum_unitPowSet_of_dvd_val {n p j : ℕ} (hn : n ≠ 0) (hp : p ∣ n)
    {S : List (ZMod n)} (hdiv : ∀ x ∈ S, p ∣ x.val)
    (hS' : (S.map fun x ↦ ((x.val / p : ℕ) : ZMod (n / p))).IsWeightedZeroSum
      (unitPowSet (n / p) j)) :
    S.IsWeightedZeroSum (unitPowSet n j) := by
  have : NeZero n := ⟨hn⟩
  set n' := n / p
  have hn'dvd : n' ∣ n := Nat.div_dvd_of_dvd hp
  have hpn' : p * n' = n := Nat.mul_div_cancel' hp
  rcases hS' with ⟨a', ha', hzero'⟩
  have hsurj := castHom_image_unitPowSet_eq (m := n') (n := n) (j := j) hn'dvd
  have hlens : (S.map fun x ↦ ((x.val / p : ℕ) : ZMod n')).length = S.length := List.length_map _
  have ha_ex : ∀ i : Fin S.length,
      ∃ a ∈ unitPowSet n j,
        castHom hn'dvd (ZMod n') a = a' (i.cast hlens.symm) := by
    intro i
    have hmem : a' (i.cast hlens.symm) ∈ castHom hn'dvd (ZMod n') '' unitPowSet n j := by
      rw [hsurj]; exact ha' _
    rcases hmem with ⟨a, ha, heq⟩
    exact ⟨a, ha, heq⟩
  choose a ha hcast using ha_ex
  refine ⟨a, ha, ?_⟩
  have ha_cast : ∀ i : Fin S.length,
      ((a i).val : ZMod n') = castHom hn'dvd (ZMod n') (a i) := by
    intro i
    conv_rhs => rw [← ZMod.natCast_zmod_val (a i)]
    rw [ZMod.castHom_apply, ZMod.cast_natCast hn'dvd]
  have hsum_cast' :
      ((∑ i : Fin S.length, (a i).val * (S[i].val / p) : ℕ) : ZMod n') = 0 := by
    calc
      ((∑ i : Fin S.length, (a i).val * (S[i].val / p) : ℕ) : ZMod n')
          = ∑ i : Fin S.length,
              a' (i.cast hlens.symm) * ((S[i].val / p : ℕ) : ZMod n') := by
            push_cast
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [ha_cast i, hcast i]
      _ = ∑ i : Fin (S.map fun x ↦ ((x.val / p : ℕ) : ZMod n')).length,
            a' i * (S.map fun x ↦ ((x.val / p : ℕ) : ZMod n'))[i] := by
          exact Fintype.sum_equiv (finCongr hlens.symm) _ _ fun i ↦ by
            simp
      _ = 0 := by simpa [smul_eq_mul] using hzero'
  have hdvd' : n' ∣ ∑ i : Fin S.length, (a i).val * (S[i].val / p) :=
    (ZMod.natCast_eq_zero_iff _ n').mp hsum_cast'
  have hdvd_mul : p * n' ∣ p * ∑ i : Fin S.length, (a i).val * (S[i].val / p) :=
    Nat.mul_dvd_mul_left p hdvd'
  have hsum_eq : p * ∑ i : Fin S.length, (a i).val * (S[i].val / p) =
      ∑ i : Fin S.length, (a i).val * S[i].val := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpi : p ∣ S[i].val := hdiv S[i] (List.getElem_mem _)
    calc
      p * ((a i).val * (S[i].val / p)) = (a i).val * (p * (S[i].val / p)) := by ring
      _ = (a i).val * S[i].val := by rw [Nat.mul_div_cancel' hpi]
  rw [hpn', hsum_eq] at hdvd_mul
  have hzero_nat : ((∑ i : Fin S.length, (a i).val * S[i].val : ℕ) : ZMod n) = 0 :=
    (ZMod.natCast_eq_zero_iff _ n).mpr hdvd_mul
  simpa only [smul_eq_mul, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val] using hzero_nat

/-- **Divisible-block lifting (consecutive subsequence level)**: if `n ≠ 0`, `p ∣ n`, every
term `x` of `S` over `ZMod n` has `p ∣ x.val`, and the divided sequence in `ZMod (n / p)` has a
consecutive `U(n / p)^j`-weighted zero-sum subsequence, then `S` has a consecutive
`U(n)^j`-weighted zero-sum subsequence. -/
theorem hasWeightedConsecZeroSum_unitPowSet_of_dvd_val {n p j : ℕ} (hn : n ≠ 0) (hp : p ∣ n)
    {S : List (ZMod n)} (hdiv : ∀ x ∈ S, p ∣ x.val)
    (hS' : (S.map fun x ↦ ((x.val / p : ℕ) : ZMod (n / p))).HasWeightedConsecZeroSum
      (unitPowSet (n / p) j)) :
    S.HasWeightedConsecZeroSum (unitPowSet n j) := by
  rcases hS' with ⟨T', hT'ne, hT'inf, hT'wzs⟩
  obtain ⟨T, hTinf, hTmap⟩ := exists_infix_of_infix_map _ hT'inf
  have hTne : T ≠ [] := fun h ↦ hT'ne (by simp [← hTmap, h])
  have hTdiv : ∀ x ∈ T, p ∣ x.val := fun x hx ↦ hdiv x (hTinf.subset hx)
  exact ⟨T, hTne, hTinf, isWeightedZeroSum_unitPowSet_of_dvd_val hn hp hTdiv (hTmap ▸ hT'wzs)⟩

end ZMod

/-! ### 4. Prime-Residue Factorization Modulo `3` -/

namespace Nat

/-- The product of prime-power factors `p ^ v_p(n)` of `n` with `p ≡ 1 [MOD 3]`. -/
def oneModThreePart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors with p % 3 = 1, p ^ n.factorization p

/-- The product of prime-power factors `p ^ v_p(n)` of `n` with `p % 3 ≠ 1`. -/
def nonOneModThreePart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors with p % 3 ≠ 1, p ^ n.factorization p

theorem oneModThreePart_def (n : ℕ) :
    oneModThreePart n = ∏ p ∈ n.primeFactors with p % 3 = 1, p ^ n.factorization p := rfl

theorem nonOneModThreePart_def (n : ℕ) :
    nonOneModThreePart n = ∏ p ∈ n.primeFactors with p % 3 ≠ 1, p ^ n.factorization p := rfl

@[simp]
theorem oneModThreePart_zero : oneModThreePart 0 = 1 := by simp [oneModThreePart]

@[simp]
theorem nonOneModThreePart_zero : nonOneModThreePart 0 = 1 := by simp [nonOneModThreePart]

@[simp]
theorem oneModThreePart_one : oneModThreePart 1 = 1 := by simp [oneModThreePart]

@[simp]
theorem nonOneModThreePart_one : nonOneModThreePart 1 = 1 := by simp [nonOneModThreePart]

theorem oneModThreePart_ne_zero (n : ℕ) : n.oneModThreePart ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero

theorem nonOneModThreePart_ne_zero (n : ℕ) : n.nonOneModThreePart ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero

theorem oneModThreePart_mul_nonOneModThreePart {n : ℕ} (hn : n ≠ 0) :
    n.oneModThreePart * n.nonOneModThreePart = n := by
  rw [oneModThreePart_def, nonOneModThreePart_def, Finset.prod_filter_mul_prod_filter_not,
    ← Nat.support_factorization n]
  exact Nat.prod_factorization_pow_eq_self hn

theorem oneModThreePart_dvd (n : ℕ) : n.oneModThreePart ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  · exact ⟨n.nonOneModThreePart, (oneModThreePart_mul_nonOneModThreePart hn).symm⟩

theorem nonOneModThreePart_dvd (n : ℕ) : n.nonOneModThreePart ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  · refine ⟨n.oneModThreePart, ?_⟩
    rw [mul_comm, oneModThreePart_mul_nonOneModThreePart hn]

theorem oneModThreePart_coprime_nonOneModThreePart (n : ℕ) :
    n.oneModThreePart.Coprime n.nonOneModThreePart := by
  rw [oneModThreePart_def, nonOneModThreePart_def]
  refine Nat.coprime_prod_left_iff.mpr fun p hp ↦ Nat.coprime_prod_right_iff.mpr fun q hq ↦ ?_
  have hp_mem := Finset.mem_filter.mp hp
  have hq_mem := Finset.mem_filter.mp hq
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem.1
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
  have hne : p ≠ q := fun h ↦ hq_mem.2 (h ▸ hp_mem.2)
  exact (hp_prime.coprime_iff_not_dvd.mpr (fun hd ↦
    hne ((Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hd))).pow _ _

theorem prime_dvd_oneModThreePart_iff_mem {n p : ℕ} (hp : p.Prime) :
    p ∣ n.oneModThreePart ↔ p ∈ n.primeFactors ∧ p % 3 = 1 := by
  rw [oneModThreePart_def, (Nat.prime_iff.mp hp).dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hdvd⟩
    have hq_mem := Finset.mem_filter.mp hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp (hp.dvd_of_dvd_pow hdvd)
    subst hpq
    exact hq_mem
  · rintro ⟨hmem, hmod⟩
    have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hmem).2.2
    refine ⟨p, Finset.mem_filter.mpr ⟨hmem, hmod⟩, ?_⟩
    exact dvd_pow_self p (Nat.Prime.factorization_pos_of_dvd hp hn0
      (Nat.dvd_of_mem_primeFactors hmem)).ne'

theorem prime_dvd_nonOneModThreePart_iff_mem {n p : ℕ} (hp : p.Prime) :
    p ∣ n.nonOneModThreePart ↔ p ∈ n.primeFactors ∧ p % 3 ≠ 1 := by
  rw [nonOneModThreePart_def, (Nat.prime_iff.mp hp).dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hdvd⟩
    have hq_mem := Finset.mem_filter.mp hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp (hp.dvd_of_dvd_pow hdvd)
    subst hpq
    exact hq_mem
  · rintro ⟨hmem, hmod⟩
    have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hmem).2.2
    refine ⟨p, Finset.mem_filter.mpr ⟨hmem, hmod⟩, ?_⟩
    exact dvd_pow_self p (Nat.Prime.factorization_pos_of_dvd hp hn0
      (Nat.dvd_of_mem_primeFactors hmem)).ne'

theorem prime_dvd_oneModThreePart_iff {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    p ∣ n.oneModThreePart ↔ p ∣ n ∧ p % 3 = 1 := by
  rw [prime_dvd_oneModThreePart_iff_mem hp, Nat.mem_primeFactors_iff_mem_primeFactorsList,
    Nat.mem_primeFactorsList hn, and_assoc]
  exact and_iff_right hp

theorem prime_dvd_nonOneModThreePart_iff {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    p ∣ n.nonOneModThreePart ↔ p ∣ n ∧ p % 3 ≠ 1 := by
  rw [prime_dvd_nonOneModThreePart_iff_mem hp, Nat.mem_primeFactors_iff_mem_primeFactorsList,
    Nat.mem_primeFactorsList hn, and_assoc]
  exact and_iff_right hp

private lemma prod_filter_primeFactors_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (P : ℕ → Prop)
    [DecidablePred P] :
    (∏ p ∈ (a * b).primeFactors with P p, p ^ (a * b).factorization p) =
      (∏ p ∈ a.primeFactors with P p, p ^ a.factorization p) *
        (∏ p ∈ b.primeFactors with P p, p ^ b.factorization p) := by
  have hsubA : (a.primeFactors.filter P) ⊆ (a * b).primeFactors.filter P := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpa, hP⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hpa, dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hpa) b,
        mul_ne_zero ha hb⟩, hP⟩
  have hsubB : (b.primeFactors.filter P) ⊆ (a * b).primeFactors.filter P := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpb, hP⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hpb, dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hpb) a,
        mul_ne_zero ha hb⟩, hP⟩
  have hprodA :
      (∏ p ∈ (a * b).primeFactors with P p, p ^ a.factorization p) =
        ∏ p ∈ a.primeFactors with P p, p ^ a.factorization p := by
    symm
    refine Finset.prod_subset hsubA fun p hp hnot ↦ ?_
    have hnotA : p ∉ a.primeFactors := fun hpa ↦
      hnot (Finset.mem_filter.mpr ⟨hpa, (Finset.mem_filter.mp hp).2⟩)
    have ha0 : a.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    rw [ha0, pow_zero]
  have hprodB :
      (∏ p ∈ (a * b).primeFactors with P p, p ^ b.factorization p) =
        ∏ p ∈ b.primeFactors with P p, p ^ b.factorization p := by
    symm
    refine Finset.prod_subset hsubB fun p hp hnot ↦ ?_
    have hnotB : p ∉ b.primeFactors := fun hpb ↦
      hnot (Finset.mem_filter.mpr ⟨hpb, (Finset.mem_filter.mp hp).2⟩)
    have hb0 : b.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    rw [hb0, pow_zero]
  calc
    (∏ p ∈ (a * b).primeFactors with P p, p ^ (a * b).factorization p)
        = ∏ p ∈ (a * b).primeFactors with P p, p ^ (a.factorization p + b.factorization p) := by
          refine Finset.prod_congr rfl fun p _ ↦ ?_
          rw [Nat.factorization_mul ha hb, FunLike.coe_add, Pi.add_apply]
    _ = ∏ p ∈ (a * b).primeFactors with P p, p ^ a.factorization p * p ^ b.factorization p := by
          refine Finset.prod_congr rfl fun p _ ↦ pow_add _ _ _
    _ = (∏ p ∈ (a * b).primeFactors with P p, p ^ a.factorization p) *
          (∏ p ∈ (a * b).primeFactors with P p, p ^ b.factorization p) := Finset.prod_mul_distrib
    _ = (∏ p ∈ a.primeFactors with P p, p ^ a.factorization p) *
          (∏ p ∈ b.primeFactors with P p, p ^ b.factorization p) := by rw [hprodA, hprodB]

theorem oneModThreePart_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).oneModThreePart = a.oneModThreePart * b.oneModThreePart :=
  prod_filter_primeFactors_mul ha hb (fun p ↦ p % 3 = 1)

theorem nonOneModThreePart_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).nonOneModThreePart = a.nonOneModThreePart * b.nonOneModThreePart :=
  prod_filter_primeFactors_mul ha hb (fun p ↦ p % 3 ≠ 1)

theorem oneModThreePart_prime_of_modEq {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    p.oneModThreePart = p := by
  rw [oneModThreePart_def, hp.primeFactors, Finset.filter_singleton]
  simp [hp3, hp.factorization_self]

theorem nonOneModThreePart_prime_of_modEq {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    p.nonOneModThreePart = 1 := by
  rw [nonOneModThreePart_def, hp.primeFactors, Finset.filter_singleton]
  simp [hp3]

theorem oneModThreePart_prime_of_ne {p : ℕ} (hp : p.Prime) (hp3 : p % 3 ≠ 1) :
    p.oneModThreePart = 1 := by
  rw [oneModThreePart_def, hp.primeFactors, Finset.filter_singleton]
  simp [hp3]

theorem nonOneModThreePart_prime_of_ne {p : ℕ} (hp : p.Prime) (hp3 : p % 3 ≠ 1) :
    p.nonOneModThreePart = p := by
  rw [nonOneModThreePart_def, hp.primeFactors, Finset.filter_singleton]
  simp [hp3, hp.factorization_self]

theorem cardFactors_oneModThreePart_add_nonOneModThreePart {n : ℕ} (hn : n ≠ 0) :
    Ω n.oneModThreePart + Ω n.nonOneModThreePart = Ω n := by
  rw [← ArithmeticFunction.cardFactors_mul (oneModThreePart_ne_zero n)
    (nonOneModThreePart_ne_zero n), oneModThreePart_mul_nonOneModThreePart hn]

theorem cardFactors_oneModThreePart_div_prime {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hdvd : p ∣ n) (hp3 : p % 3 = 1) :
    Ω (n / p).oneModThreePart = Ω n.oneModThreePart - 1 ∧
      Ω (n / p).nonOneModThreePart = Ω n.nonOneModThreePart := by
  have hn'0 : n / p ≠ 0 :=
    Nat.div_ne_zero_iff.mpr ⟨hp.ne_zero, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd⟩
  have hmul : p * (n / p) = n := Nat.mul_div_cancel' hdvd
  have h1 : n.oneModThreePart = p * (n / p).oneModThreePart := by
    conv_lhs =>
      rw [← hmul, oneModThreePart_mul hp.ne_zero hn'0, oneModThreePart_prime_of_modEq hp hp3]
  have h2 : n.nonOneModThreePart = (n / p).nonOneModThreePart := by
    conv_lhs =>
      rw [← hmul, nonOneModThreePart_mul hp.ne_zero hn'0, nonOneModThreePart_prime_of_modEq hp hp3,
        one_mul]
  refine ⟨?_, by rw [h2]⟩
  rw [h1, ArithmeticFunction.cardFactors_mul hp.ne_zero (oneModThreePart_ne_zero _),
    ArithmeticFunction.cardFactors_apply_prime hp]
  omega

theorem cardFactors_nonOneModThreePart_div_prime {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hdvd : p ∣ n) (hp3 : p % 3 ≠ 1) :
    Ω (n / p).oneModThreePart = Ω n.oneModThreePart ∧
      Ω (n / p).nonOneModThreePart = Ω n.nonOneModThreePart - 1 := by
  have hn'0 : n / p ≠ 0 :=
    Nat.div_ne_zero_iff.mpr ⟨hp.ne_zero, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd⟩
  have hmul : p * (n / p) = n := Nat.mul_div_cancel' hdvd
  have h1 : n.oneModThreePart = (n / p).oneModThreePart := by
    conv_lhs =>
      rw [← hmul, oneModThreePart_mul hp.ne_zero hn'0, oneModThreePart_prime_of_ne hp hp3, one_mul]
  have h2 : n.nonOneModThreePart = p * (n / p).nonOneModThreePart := by
    conv_lhs =>
      rw [← hmul, nonOneModThreePart_mul hp.ne_zero hn'0, nonOneModThreePart_prime_of_ne hp hp3]
  refine ⟨by rw [h1], ?_⟩
  rw [h2, ArithmeticFunction.cardFactors_mul hp.ne_zero (nonOneModThreePart_ne_zero _),
    ArithmeticFunction.cardFactors_apply_prime hp]
  omega

end Nat

/-! ### 5. Concrete Non-Vacuity & Sharpness Witnesses -/

section Witnesses

namespace ZMod

/-- Authentic composite CRT non-vacuity witness on `ZMod 15`: `[1, 4]` has a `U(15)`-weighted
zero-sum (with weights `1` and `11`, matching modulo `3` and modulo `5`), while `[1, 3]` fails
`U(15)`-weighted zero-sum because reducing modulo `3` leaves `3 ≡ 0 (mod 3)` and forces the unit
weight on `1` to vanish. -/
theorem fifteen_crt_weightedZeroSum_witnesses :
    ([1, 4] : List (ZMod 15)).IsWeightedZeroSum (unitPowSet 15 1) ∧
      ¬ ([1, 3] : List (ZMod 15)).IsWeightedZeroSum (unitPowSet 15 1) ∧
      (∀ p ∈ (15 : ℕ).primeFactors,
        (([1, 4] : List (ZMod 15)).map
          (castHom (Nat.ordProj_dvd 15 p) (ZMod (p ^ (15 : ℕ).factorization p)))).IsWeightedZeroSum
            (unitPowSet (p ^ (15 : ℕ).factorization p) 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.isWeightedZeroSum_pair]
    refine ⟨1, one_mem_unitPowSet 15 1, 11, ⟨unitOfCoprime 11 (by decide), by decide⟩, by decide⟩
  · rw [List.isWeightedZeroSum_pair]
    rintro ⟨a, ha, b, _, hsum⟩
    have ha3 : (a.cast : ZMod 3) ∈ unitPowSet 3 1 := by
      simpa using castHom_mem_unitPowSet (show 3 ∣ 15 by decide) ha
    have hzero : (a.cast : ZMod 3) = 0 := by
      have h' := congrArg (castHom (show 3 ∣ 15 by decide) (ZMod 3)) hsum
      have h30 : ((3 : ZMod 15).cast : ZMod 3) = 0 := by decide
      simpa [smul_eq_mul, h30] using h'
    exact zero_notMem_unitPowSet (hzero ▸ ha3)
  · rw [← isWeightedZeroSum_unitPowSet_one_iff_forall_primeFactors (by decide)]
    rw [List.isWeightedZeroSum_pair]
    refine ⟨1, one_mem_unitPowSet 15 1, 11, ⟨unitOfCoprime 11 (by decide), by decide⟩, by decide⟩

/-- Sharpness of `p ≠ 3` in `unitPowSet_three_eq_one_of_prime_pow`: for `p = 3` and `r = 2`,
`(2 : ZMod 9)` is a unit in `ZMod 9`, yet `(2 : ZMod 9) ∉ U(9)^3 = {1, -1}`. -/
theorem nine_cubic_unitPowSet_sharpness :
    (2 : ZMod 9) ∈ unitPowSet 9 1 ∧ (2 : ZMod 9) ∉ unitPowSet 9 3 := by
  refine ⟨⟨unitOfCoprime 2 (by decide), by decide⟩, ?_⟩
  rintro ⟨u, hu⟩
  revert u hu
  decide

end ZMod

namespace Nat

/-- Concrete verification of the modulo-`3` prime-power decomposition at `n = 140 = 4 * 5 * 7`:
`oneModThreePart 140 = 7`, `nonOneModThreePart 140 = 20`, and `Ω 7 + Ω 20 = Ω 140`. -/
theorem modThree_factorization_witnesses :
    (140 : ℕ).oneModThreePart = 7 ∧ (140 : ℕ).nonOneModThreePart = 20 ∧
      Ω (140 : ℕ).oneModThreePart + Ω (140 : ℕ).nonOneModThreePart = Ω (140 : ℕ) := by
  have h140 : (140 : ℕ) = 2 * 2 * 5 * 7 := by norm_num
  have h2 : (2 : ℕ).oneModThreePart = 1 := oneModThreePart_prime_of_ne Nat.prime_two (by decide)
  have h5 : (5 : ℕ).oneModThreePart = 1 :=
    oneModThreePart_prime_of_ne (by decide) (by decide)
  have h7 : (7 : ℕ).oneModThreePart = 7 :=
    oneModThreePart_prime_of_modEq (by decide) (by decide)
  have h1 : (140 : ℕ).oneModThreePart = 7 := by
    rw [h140, oneModThreePart_mul (by decide) (by decide),
      oneModThreePart_mul (by decide) (by decide),
      oneModThreePart_mul (by decide) (by decide), h2, h5, h7, mul_one, mul_one, one_mul]
  have h20 : (140 : ℕ).nonOneModThreePart = 20 := by
    have hmul := oneModThreePart_mul_nonOneModThreePart (n := 140) (by decide)
    rw [h1] at hmul
    omega
  exact ⟨h1, h20, cardFactors_oneModThreePart_add_nonOneModThreePart (by decide)⟩

end Nat

end Witnesses

end
