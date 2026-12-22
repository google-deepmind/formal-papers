module

public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Zolotarev's Permutation-Sign Criterion and the Frobenius–Zolotarev Theorem

This module formalizes Zolotarev's permutation-sign homomorphism on `ZMod n`, translation parity on
odd finite additive groups, Zolotarev's lemma for odd primes, and the Frobenius–Zolotarev theorem
identifying the permutation sign of multiplication modulo any odd positive integer with the Jacobi
symbol without appealing to quadratic reciprocity:

1. **Cycle lengths and evenness of translations on odd finite additive groups** (`Equiv.Perm`,
   `ZMod`): for any finite group `A` written additively and `b : A`, every disjoint cycle in
   `(Equiv.addRight b).cycleFactorsFinset` has support cardinality dividing `Fintype.card A`; when
   `Fintype.card A` is odd (in particular on `ZMod m` for odd `m`), both `Equiv.addRight b` and
   `Equiv.addLeft b` have permutation sign `1`.
2. **Unit left-multiplication permutations and Zolotarev's sign homomorphism** (`ZMod`):
   `ZMod.mulLeftPerm n : (ZMod n)ˣ →* Equiv.Perm (ZMod n)`, its restriction
   `ZMod.mulLeftNeZeroPerm n u` to `{x : ZMod n // x ≠ 0}`, and Zolotarev's homomorphism
   `ZMod.zolotarevHom n : (ZMod n)ˣ →* ℤˣ` given by `Equiv.Perm.sign ∘ ZMod.mulLeftPerm n`.
3. **Zolotarev's lemma for odd primes**: if `p ≠ 2` is prime and `g : (ZMod p)ˣ` has multiplicative
   order `p - 1`, then `ZMod.mulLeftPerm p g` is a single `(p - 1)`-cycle of sign `-1`; hence
   `ZMod.zolotarevHom p` is surjective with index-`2` kernel equal to `{u | IsSquare u}`, and its
   coercion to `ℤ` agrees with `quadraticChar (ZMod p)` and `legendreSym p`.
4. **Frobenius–Zolotarev theorem on odd moduli**: mixed-radix decomposition on
   `ZMod b₁ × ZMod b₂` proves denominator multiplicativity of `ZMod.zolotarevHom` across arbitrary
   odd positive factors `b₁, b₂`, yielding
   `(ZMod.zolotarevHom n u : ℤ) = jacobiSym (u : ZMod n).val n` and
   `(ZMod.zolotarevHom n (ZMod.unitOfIsCoprime a ha) : ℤ) = jacobiSym a n` for every odd `n`,
   accompanied by concrete sharpness witnesses at `n = 2`, `n = 4`, and `n = 15`.

## Main declarations

- `Equiv.Perm.support_card_dvd_card_of_mem_cycleFactorsFinset_addRight`,
  `Equiv.Perm.sign_addRight_of_odd_card`, `Equiv.Perm.sign_addLeft_of_odd_card`: cycle-length
  divisibility and evenness of translations on odd-cardinality finite additive groups.
- `ZMod.support_card_dvd_of_mem_cycleFactorsFinset_addRight`, `ZMod.sign_addRight_of_odd`,
  `ZMod.sign_addLeft_of_odd`: modular specializations of translation cycle-length divisibility and
  parity on `ZMod m`.
- `ZMod.mulLeftPerm`, `ZMod.mulLeftNeZeroPerm`, `ZMod.zolotarevHom`: unit left-multiplication
  permutations on `ZMod n` and `{x : ZMod n // x ≠ 0}` and Zolotarev's sign homomorphism.
- `ZMod.isCycle_mulLeftPerm_of_orderOf_eq`, `ZMod.card_support_mulLeftPerm_of_orderOf_eq`,
  `ZMod.zolotarevHom_eq_neg_one_of_orderOf_eq`, `ZMod.zolotarevHom_surjective`,
  `ZMod.mem_ker_zolotarevHom_iff_isSquare`, `ZMod.index_ker_zolotarevHom`,
  `ZMod.coe_zolotarevHom_prime_eq_quadraticChar`, `ZMod.coe_zolotarevHom_unitOfIsCoprime_prime`,
  `ZMod.coe_zolotarevHom_unitOfCoprime_prime`: Zolotarev's lemma for odd primes.
- `ZMod.zolotarevHom_mul_of_odd`, `ZMod.coe_zolotarevHom_unitOfIsCoprime_eq_jacobiSym`,
  `ZMod.coe_zolotarevHom_unitOfCoprime_eq_jacobiSym`, `ZMod.coe_zolotarevHom_eq_jacobiSym_val`:
  Frobenius–Zolotarev odd-modulus multiplicativity and Jacobi-symbol evaluation.
- `ZMod.sign_addRight_one_zmod_two`, `ZMod.not_surjective_zolotarevHom_two`,
  `ZMod.zolotarevHom_four_neg_one`, `ZMod.coe_zolotarevHom_four_sharpness`,
  `ZMod.zolotarevHom_fifteen_two`, `ZMod.zolotarevHom_fifteen_two_sharpness`: concrete
  composite-modulus and even-modulus sharpness witnesses.

## References

* Matthew Baker, *Zolotarev's Magical Proof of Quadratic Reciprocity*, arXiv:2603.00278 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace Equiv.Perm

private lemma perm_addRight_pow_apply {A : Type*} [AddGroup A] (b : A) (n : ℕ) (x : A) :
    ((Equiv.addRight b) ^ n) x = x + n • b := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.coe_addRight, add_assoc, succ_nsmul]

/-- Every disjoint cycle in the cycle decomposition of right translation `Equiv.addRight b` on a
finite additive group `A` has support cardinality dividing `Fintype.card A`. -/
theorem support_card_dvd_card_of_mem_cycleFactorsFinset_addRight
    {A : Type*} [AddGroup A] [Fintype A] [DecidableEq A] (b : A)
    {c : Equiv.Perm A} (hc : c ∈ (Equiv.addRight b).cycleFactorsFinset) :
    c.supportFinset.card ∣ Fintype.card A := by
  obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_supportFinset
  refine ((isCycleOn_supportFinset_of_mem_cycleFactorsFinset hc).pow_apply_eq hx).mp ?_
  rw [perm_addRight_pow_apply, card_nsmul_eq_zero, add_zero]

/-- On a finite additive group `A` of odd cardinality, right translation `Equiv.addRight b` is an
even permutation (`Equiv.Perm.sign = 1`). -/
theorem sign_addRight_of_odd_card
    {A : Type*} [AddGroup A] [Fintype A] [DecidableEq A]
    (hA : Odd (Fintype.card A)) (b : A) :
    Equiv.Perm.sign (Equiv.addRight b) = 1 := by
  rw [← cycleFactorsFinset_noncommProd (Equiv.addRight b)]
  refine Finset.noncommProd_induction (Equiv.addRight b).cycleFactorsFinset id
    (cycleFactorsFinset_mem_commute (Equiv.addRight b))
    (fun σ ↦ Equiv.Perm.sign σ = 1)
    (fun σ τ hσ hτ ↦ by rw [sign_mul, hσ, hτ, one_mul]) sign_one ?_
  intro c hc
  have hc_cyc : c.IsCycle := (mem_cycleFactorsFinset_iff.mp hc).1
  have hodd : Odd c.supportFinset.card :=
    hA.of_dvd_nat (support_card_dvd_card_of_mem_cycleFactorsFinset_addRight b hc)
  rw [id_eq, hc_cyc.sign, hodd.neg_one_pow, neg_neg]

/-- On a finite additive group `A` of odd cardinality, left translation `Equiv.addLeft b` is an
even permutation (`Equiv.Perm.sign = 1`). -/
theorem sign_addLeft_of_odd_card
    {A : Type*} [AddGroup A] [Fintype A] [DecidableEq A]
    (hA : Odd (Fintype.card A)) (b : A) :
    Equiv.Perm.sign (Equiv.addLeft b) = 1 := by
  have hconj :
      Equiv.Perm.sign (Equiv.addLeft b) = Equiv.Perm.sign (Equiv.addRight (-b)) :=
    sign_eq_sign_of_equiv (Equiv.addLeft b) (Equiv.addRight (-b)) (Equiv.neg A) fun x ↦ by
      simp [neg_add_rev]
  rw [hconj, sign_addRight_of_odd_card hA (-b)]

end Equiv.Perm

namespace ZMod

section TranslationParity

/-- Every disjoint cycle of right translation `Equiv.addRight b` on `ZMod m` (`m ≠ 0`) has support
cardinality dividing `m`. -/
theorem support_card_dvd_of_mem_cycleFactorsFinset_addRight
    {m : ℕ} [NeZero m] (b : ZMod m) {c : Equiv.Perm (ZMod m)}
    (hc : c ∈ (Equiv.addRight b).cycleFactorsFinset) :
    c.supportFinset.card ∣ m := by
  simpa only [ZMod.card] using
    Equiv.Perm.support_card_dvd_card_of_mem_cycleFactorsFinset_addRight b hc

/-- Right translation by any `b : ZMod m` has permutation sign `1` whenever `m` is odd. -/
theorem sign_addRight_of_odd {m : ℕ} [NeZero m] (hm : Odd m) (b : ZMod m) :
    Equiv.Perm.sign (Equiv.addRight b) = 1 :=
  Equiv.Perm.sign_addRight_of_odd_card (by rwa [ZMod.card]) b

/-- Left translation by any `b : ZMod m` has permutation sign `1` whenever `m` is odd. -/
theorem sign_addLeft_of_odd {m : ℕ} [NeZero m] (hm : Odd m) (b : ZMod m) :
    Equiv.Perm.sign (Equiv.addLeft b) = 1 :=
  Equiv.Perm.sign_addLeft_of_odd_card (by rwa [ZMod.card]) b

end TranslationParity

section ZolotarevHom

/-- Group homomorphism sending a unit `u : (ZMod n)ˣ` to the left-multiplication permutation
`x ↦ (u : ZMod n) * x` of `ZMod n`. -/
def mulLeftPerm (n : ℕ) : (ZMod n)ˣ →* Equiv.Perm (ZMod n) :=
  MulAction.toPermHom (ZMod n)ˣ (ZMod n)

/-- Definitional unfolding of `ZMod.mulLeftPerm` as `MulAction.toPermHom`. -/
theorem mulLeftPerm_def (n : ℕ) :
    mulLeftPerm n = MulAction.toPermHom (ZMod n)ˣ (ZMod n) := by
  rfl

@[simp, grind =]
theorem mulLeftPerm_apply (n : ℕ) (u : (ZMod n)ˣ) (x : ZMod n) :
    mulLeftPerm n u x = (u : ZMod n) * x := by
  rfl

@[simp, grind =]
theorem symm_mulLeftPerm_apply (n : ℕ) (u : (ZMod n)ˣ) (x : ZMod n) :
    (mulLeftPerm n u).symm x = ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * x := by
  rfl

@[simp high]
theorem mulLeftPerm_zero (n : ℕ) (u : (ZMod n)ˣ) :
    mulLeftPerm n u 0 = 0 := by
  rw [mulLeftPerm_apply, mul_zero]

/-- Restriction of unit left multiplication `x ↦ (u : ZMod n) * x` to the nonzero elements
`{x : ZMod n // x ≠ 0}`. -/
def mulLeftNeZeroPerm (n : ℕ) (u : (ZMod n)ˣ) : Equiv.Perm {x : ZMod n // x ≠ 0} :=
  (mulLeftPerm n u).subtypePerm fun x ↦ by
    simp only [mulLeftPerm_apply, ne_eq, Units.mul_right_eq_zero]

/-- Definitional unfolding of `ZMod.mulLeftNeZeroPerm` via `Equiv.Perm.subtypePerm`. -/
theorem mulLeftNeZeroPerm_def (n : ℕ) (u : (ZMod n)ˣ) :
    mulLeftNeZeroPerm n u =
      (mulLeftPerm n u).subtypePerm
        (fun x ↦ by simp only [mulLeftPerm_apply, ne_eq, Units.mul_right_eq_zero]) := by
  rfl

@[simp, grind =]
theorem coe_mulLeftNeZeroPerm_apply (n : ℕ) (u : (ZMod n)ˣ) (x : {x : ZMod n // x ≠ 0}) :
    (mulLeftNeZeroPerm n u x : ZMod n) = (u : ZMod n) * x.val := by
  rfl

/-- **Zolotarev's sign homomorphism** `ζ_n : (ZMod n)ˣ →* ℤˣ`, mapping each unit `u : (ZMod n)ˣ`
to the permutation sign of left multiplication by `u` on `ZMod n`. -/
def zolotarevHom (n : ℕ) [NeZero n] : (ZMod n)ˣ →* ℤˣ :=
  Equiv.Perm.sign.comp (mulLeftPerm n)

/-- Definitional unfolding of `ZMod.zolotarevHom`. -/
theorem zolotarevHom_def (n : ℕ) [NeZero n] :
    zolotarevHom n = Equiv.Perm.sign.comp (mulLeftPerm n) := by
  rfl

/-- Evaluation of `ZMod.zolotarevHom` as the permutation sign of `ZMod.mulLeftPerm`. -/
theorem zolotarevHom_apply (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) :
    zolotarevHom n u = Equiv.Perm.sign (mulLeftPerm n u) := by
  rfl

@[simp]
theorem sign_mulLeftPerm {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) :
    Equiv.Perm.sign (mulLeftPerm n u) = zolotarevHom n u := by
  rfl

@[simp]
theorem zolotarevHom_mod_one (u : (ZMod 1)ˣ) :
    zolotarevHom 1 u = 1 :=
  Subsingleton.elim u 1 ▸ map_one (zolotarevHom 1)

@[simp]
theorem sign_mulLeftNeZeroPerm {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) :
    Equiv.Perm.sign (mulLeftNeZeroPerm n u) = zolotarevHom n u := by
  rw [mulLeftNeZeroPerm_def, Equiv.Perm.sign_subtypePerm, sign_mulLeftPerm]
  intro x hx
  rintro rfl
  exact hx (mulLeftPerm_zero n u)

end ZolotarevHom

section ZolotarevLemma

private lemma mulLeftPerm_injective (n : ℕ) : Function.Injective (mulLeftPerm n) := by
  intro u v huv
  ext
  simpa using Equiv.Perm.ext_iff.mp huv 1

private lemma zpowers_eq_top_of_orderOf_eq {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : orderOf g = p - 1) : Subgroup.zpowers g = ⊤ := by
  apply Subgroup.eq_top_of_card_eq
  rw [Nat.card_zpowers, hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime (Fact.out : p.Prime)]

/-- If `p` is an odd prime and `g : (ZMod p)ˣ` is a primitive root (`orderOf g = p - 1`), then left
multiplication `ZMod.mulLeftPerm p g` on `ZMod p` is a single cycle. -/
theorem isCycle_mulLeftPerm_of_orderOf_eq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {g : (ZMod p)ˣ} (hg : orderOf g = p - 1) :
    (mulLeftPerm p g).IsCycle := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hg1 : mulLeftPerm p g 1 ≠ 1 := by
    rw [mulLeftPerm_apply, mul_one]
    intro h1
    have hge1 : g = 1 := Units.ext h1
    rw [hge1, orderOf_one] at hg
    omega
  refine ⟨1, hg1, fun y hy ↦ ?_⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hy (mulLeftPerm_zero p g)
  have hmem : Units.mk0 y hy0 ∈ Subgroup.zpowers g := by
    rw [zpowers_eq_top_of_orderOf_eq hg]
    trivial
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  refine ⟨k, ?_⟩
  rw [← map_zpow, hk, mulLeftPerm_apply, Units.val_mk0, mul_one]

/-- If `p` is an odd prime and `g : (ZMod p)ˣ` has multiplicative order `p - 1`, then the support of
`ZMod.mulLeftPerm p g` has cardinality `p - 1`. -/
theorem card_support_mulLeftPerm_of_orderOf_eq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {g : (ZMod p)ˣ} (hg : orderOf g = p - 1) :
    (mulLeftPerm p g).supportFinset.card = p - 1 := by
  rw [← (isCycle_mulLeftPerm_of_orderOf_eq hp hg).orderOf,
    orderOf_injective (mulLeftPerm p) (mulLeftPerm_injective p) g, hg]

/-- If `p` is an odd prime and `g : (ZMod p)ˣ` is a primitive root (`orderOf g = p - 1`), then
`ZMod.zolotarevHom p g = -1`. -/
theorem zolotarevHom_eq_neg_one_of_orderOf_eq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {g : (ZMod p)ˣ} (hg : orderOf g = p - 1) :
    zolotarevHom p g = -1 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  have hp_even : Even (p - 1) := by
    rcases hp_odd with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  rw [zolotarevHom_apply, (isCycle_mulLeftPerm_of_orderOf_eq hp hg).sign,
    card_support_mulLeftPerm_of_orderOf_eq hp hg, hp_even.neg_one_pow]

/-- For every odd prime `p`, Zolotarev's homomorphism `ZMod.zolotarevHom p : (ZMod p)ˣ →* ℤˣ` is
surjective. -/
theorem zolotarevHom_surjective {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    Function.Surjective (zolotarevHom p) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime (Fact.out : p.Prime)] at hg
  intro ε
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨1, map_one (zolotarevHom p)⟩
  · exact ⟨g, zolotarevHom_eq_neg_one_of_orderOf_eq hp hg⟩

/-- For every odd prime `p` and unit `u : (ZMod p)ˣ`, `u` lies in the kernel of
`ZMod.zolotarevHom p` if and only if `u` is a square in `(ZMod p)ˣ`. -/
theorem mem_ker_zolotarevHom_iff_isSquare {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (u : (ZMod p)ˣ) :
    u ∈ (zolotarevHom p).ker ↔ IsSquare u := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hu
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime (Fact.out : p.Prime)] at hg
    have hmem : u ∈ Subgroup.zpowers g := by
      rw [zpowers_eq_top_of_orderOf_eq hg]
      trivial
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hmem
    rw [map_zpow, zolotarevHom_eq_neg_one_of_orderOf_eq hp hg] at hu
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨g ^ m, zpow_add g m m⟩
    · rw [zpow_add, zpow_mul, show (-1 : ℤˣ) ^ (2 : ℤ) = 1 by decide, one_zpow,
        one_mul, zpow_one] at hu
      exact absurd hu (by decide)
  · rintro ⟨v, rfl⟩
    rw [map_mul, Int.units_mul_self]

/-- For every odd prime `p`, the kernel of `ZMod.zolotarevHom p` has subgroup index `2` in
`(ZMod p)ˣ`. -/
theorem index_ker_zolotarevHom {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (zolotarevHom p).ker.index = 2 := by
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (zolotarevHom_surjective hp),
    Subgroup.card_top, Nat.card_eq_fintype_card]
  decide

/-- **Zolotarev's lemma (unit form)**: for any odd prime `p` and unit `u : (ZMod p)ˣ`, the integer
value of `ZMod.zolotarevHom p u` equals `quadraticChar (ZMod p) (u : ZMod p)`. -/
theorem coe_zolotarevHom_prime_eq_quadraticChar {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (u : (ZMod p)ˣ) :
    (zolotarevHom p u : ℤ) = quadraticChar (ZMod p) (u : ZMod p) := by
  have hsq : IsSquare (u : ZMod p) ↔ IsSquare u := by
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ⟨v, by simp [hv]⟩⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact u.ne_zero (by simp [hy])
    exact ⟨Units.mk0 y hy0, Units.ext (by simpa using hy)⟩
  rcases Int.units_eq_one_or (zolotarevHom p u) with h1 | hneg1
  · have hu_sq : IsSquare (u : ZMod p) :=
      hsq.mpr ((mem_ker_zolotarevHom_iff_isSquare hp u).mp (MonoidHom.mem_ker.mpr h1))
    rw [h1, Units.val_one, (quadraticChar_one_iff_isSquare u.ne_zero).mpr hu_sq]
  · have hu_nsq : ¬ IsSquare (u : ZMod p) := by
      rw [hsq, ← mem_ker_zolotarevHom_iff_isSquare hp u, MonoidHom.mem_ker, hneg1]
      decide
    rw [hneg1, Units.val_neg, Units.val_one, quadraticChar_neg_one_iff_not_isSquare.mpr hu_nsq]

/-- **Zolotarev's lemma (`ℤ` form)**: for any odd prime `p` and integer `a` coprime to `p`, the
permutation sign `ZMod.zolotarevHom p (ZMod.unitOfIsCoprime a ha)` equals `legendreSym p a`. -/
theorem coe_zolotarevHom_unitOfIsCoprime_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a : ℤ} (ha : IsCoprime a p) :
    (zolotarevHom p (ZMod.unitOfIsCoprime a ha) : ℤ) = legendreSym p a := by
  rw [coe_zolotarevHom_prime_eq_quadraticChar hp, ZMod.coe_unitOfIsCoprime]
  rfl

/-- **Zolotarev's lemma (`ℕ` form)**: for any odd prime `p` and natural number `a` coprime to `p`,
the permutation sign `ZMod.zolotarevHom p (ZMod.unitOfCoprime a ha)` equals `legendreSym p a`. -/
theorem coe_zolotarevHom_unitOfCoprime_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a : ℕ} (ha : a.Coprime p) :
    (zolotarevHom p (ZMod.unitOfCoprime a ha) : ℤ) = legendreSym p a := by
  have heq : ZMod.unitOfCoprime a ha = ZMod.unitOfIsCoprime (a : ℤ) ha.isCoprime := by
    ext
    simp
  rw [heq, coe_zolotarevHom_unitOfIsCoprime_prime hp]

end ZolotarevLemma

section FrobeniusZolotarev

private def mixedRadixEquiv (b₁ b₂ : ℕ) [NeZero b₁] [NeZero b₂] :
    ZMod b₁ × ZMod b₂ ≃ ZMod (b₁ * b₂) where
  toFun qr := ((b₂ * qr.1.val + qr.2.val : ℕ) : ZMod (b₁ * b₂))
  invFun x := (((x.val / b₂ : ℕ) : ZMod b₁), ((x.val % b₂ : ℕ) : ZMod b₂))
  left_inv := by
    rintro ⟨q, r⟩
    have hb₂_pos : 0 < b₂ := NeZero.pos b₂
    have hlt : b₂ * q.val + r.val < b₁ * b₂ := by
      calc
        b₂ * q.val + r.val < b₂ * q.val + b₂ := Nat.add_lt_add_left r.val_lt _
        _ = b₂ * (q.val + 1) := by ring
        _ ≤ b₂ * b₁ := Nat.mul_le_mul_left b₂ (Nat.succ_le_of_lt q.val_lt)
        _ = b₁ * b₂ := Nat.mul_comm b₂ b₁
    dsimp only
    ext
    · dsimp only
      rw [ZMod.val_natCast_of_lt hlt, Nat.mul_add_div hb₂_pos,
        Nat.div_eq_of_lt r.val_lt, add_zero, ZMod.natCast_zmod_val]
    · dsimp only
      rw [ZMod.val_natCast_of_lt hlt, Nat.mul_add_mod,
        Nat.mod_eq_of_lt r.val_lt, ZMod.natCast_zmod_val]
  right_inv x := by
    have : NeZero (b₁ * b₂) := NeZero.mul
    have hb₂_pos : 0 < b₂ := NeZero.pos b₂
    have hdiv_lt : x.val / b₂ < b₁ :=
      Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using x.val_lt)
    have hmod_lt : x.val % b₂ < b₂ := Nat.mod_lt x.val hb₂_pos
    dsimp only
    rw [ZMod.val_natCast_of_lt hdiv_lt, ZMod.val_natCast_of_lt hmod_lt,
      Nat.div_add_mod, ZMod.natCast_zmod_val]

@[simp]
private lemma mixedRadixEquiv_apply (b₁ b₂ : ℕ) [NeZero b₁] [NeZero b₂]
    (q : ZMod b₁) (r : ZMod b₂) :
    mixedRadixEquiv b₁ b₂ (q, r) = ((b₂ * q.val + r.val : ℕ) : ZMod (b₁ * b₂)) :=
  rfl

private lemma mul_val_natCast_eq_mul_natCast (b₁ b₂ m : ℕ) :
    ((b₂ * ((m : ZMod b₁).val) : ℕ) : ZMod (b₁ * b₂)) = ((b₂ * m : ℕ) : ZMod (b₁ * b₂)) := by
  have hm : b₂ * (m % b₁) + (b₁ * b₂) * (m / b₁) = b₂ * m := by
    calc
      b₂ * (m % b₁) + (b₁ * b₂) * (m / b₁)
        = b₂ * (b₁ * (m / b₁) + m % b₁) := by ring
      _ = b₂ * m := by rw [Nat.div_add_mod]
  calc
    ((b₂ * ((m : ZMod b₁).val) : ℕ) : ZMod (b₁ * b₂))
      = ((b₂ * (m % b₁) : ℕ) : ZMod (b₁ * b₂)) := by rw [ZMod.val_natCast]
    _ = ((b₂ * (m % b₁) + (b₁ * b₂) * (m / b₁) : ℕ) : ZMod (b₁ * b₂)) := by
      rw [Nat.cast_add, Nat.cast_mul (b₁ * b₂), ZMod.natCast_self, zero_mul, add_zero]
    _ = ((b₂ * m : ℕ) : ZMod (b₁ * b₂)) := by rw [hm]

private lemma units_int_pow_odd (z : ℤˣ) {m : ℕ} (hm : Odd m) : z ^ m = z := by
  rcases Int.units_eq_one_or z with rfl | rfl
  · exact one_pow m
  · exact hm.neg_one_pow

/-- **Odd-modulus denominator multiplicativity of Zolotarev's homomorphism**: for any odd positive
integers `b₁, b₂` (not necessarily coprime) and any integer `a` coprime to `b₁ * b₂`,
`ZMod.zolotarevHom (b₁ * b₂)` at `a` factors as the product of `ZMod.zolotarevHom b₁` at `a` and
`ZMod.zolotarevHom b₂` at `a`. -/
theorem zolotarevHom_mul_of_odd {b₁ b₂ : ℕ} [NeZero b₁] [NeZero b₂]
    (hb₁ : Odd b₁) (hb₂ : Odd b₂) {a : ℤ} (ha : IsCoprime a ((b₁ * b₂ : ℕ) : ℤ)) :
    zolotarevHom (b₁ * b₂) (ZMod.unitOfIsCoprime a ha) =
      zolotarevHom b₁
          (ZMod.unitOfIsCoprime a ((Nat.cast_mul (α := ℤ) b₁ b₂ ▸ ha).of_mul_right_left)) *
        zolotarevHom b₂
          (ZMod.unitOfIsCoprime a ((Nat.cast_mul (α := ℤ) b₁ b₂ ▸ ha).of_mul_right_right)) := by
  have : NeZero (b₁ * b₂) := NeZero.mul
  set u := ZMod.unitOfIsCoprime a ha
  set k : ℕ := (u : ZMod (b₁ * b₂)).val
  have hk_cop : k.Coprime (b₁ * b₂) := ZMod.val_coe_unit_coprime u
  have hk₁ : k.Coprime b₁ := hk_cop.coprime_mul_right_right
  have hk₂ : k.Coprime b₂ := hk_cop.coprime_mul_left_right
  set u₁ := ZMod.unitOfCoprime k hk₁
  set u₂ := ZMod.unitOfCoprime k hk₂
  have hu_eq : u = ZMod.unitOfCoprime k hk_cop := by
    ext
    simp [k]
  have hk_mod : ((k : ℕ) : ZMod (b₁ * b₂)) = (a : ZMod (b₁ * b₂)) := by
    simp [k, u]
  have hu₁_eq :
      ZMod.unitOfIsCoprime a ((Nat.cast_mul (α := ℤ) b₁ b₂ ▸ ha).of_mul_right_left) = u₁ := by
    ext
    have hcast := congrArg (ZMod.castHom (dvd_mul_right b₁ b₂) (ZMod b₁)) hk_mod
    simpa [u₁] using hcast.symm
  have hu₂_eq :
      ZMod.unitOfIsCoprime a ((Nat.cast_mul (α := ℤ) b₁ b₂ ▸ ha).of_mul_right_right) = u₂ := by
    ext
    have hcast := congrArg (ZMod.castHom (dvd_mul_left b₂ b₁) (ZMod b₂)) hk_mod
    simpa [u₂] using hcast.symm
  rw [hu₁_eq, hu₂_eq, zolotarevHom_apply]
  let τ₁ : Equiv.Perm (ZMod b₁ × ZMod b₂) :=
    Equiv.prodCongrLeft fun r : ZMod b₂ ↦
      Equiv.addRight (((k * r.val / b₂ : ℕ) : ZMod b₁)) * mulLeftPerm b₁ u₁
  let τ₂ : Equiv.Perm (ZMod b₁ × ZMod b₂) :=
    Equiv.prodCongrRight fun _ : ZMod b₁ ↦ mulLeftPerm b₂ u₂
  have hconj :
      Equiv.Perm.sign (τ₂ * τ₁) = Equiv.Perm.sign (mulLeftPerm (b₁ * b₂) u) := by
    refine Equiv.Perm.sign_eq_sign_of_equiv (τ₂ * τ₁) (mulLeftPerm (b₁ * b₂) u)
      (mixedRadixEquiv b₁ b₂) ?_
    rintro ⟨q, r⟩
    have hq' :
        mulLeftPerm b₁ u₁ q + ((k * r.val / b₂ : ℕ) : ZMod b₁) =
          ((k * q.val + k * r.val / b₂ : ℕ) : ZMod b₁) := by
      simp [u₁, mul_comm]
    have hr' : (mulLeftPerm b₂ u₂ r).val = (k * r.val) % b₂ := by
      have hmr : mulLeftPerm b₂ u₂ r = ((k * r.val : ℕ) : ZMod b₂) := by
        simp [u₂]
      rw [hmr, ZMod.val_natCast]
    have hdiv : b₂ * (k * q.val + k * r.val / b₂) + (k * r.val) % b₂ =
        k * (b₂ * q.val + r.val) := by
      calc
        b₂ * (k * q.val + k * r.val / b₂) + (k * r.val) % b₂
          = k * (b₂ * q.val) + (b₂ * (k * r.val / b₂) + (k * r.val) % b₂) := by ring
        _ = k * (b₂ * q.val) + k * r.val := by rw [Nat.div_add_mod]
        _ = k * (b₂ * q.val + r.val) := by ring
    change mixedRadixEquiv b₁ b₂
        (mulLeftPerm b₁ u₁ q + ((k * r.val / b₂ : ℕ) : ZMod b₁), mulLeftPerm b₂ u₂ r) =
      mulLeftPerm (b₁ * b₂) u (mixedRadixEquiv b₁ b₂ (q, r))
    rw [mixedRadixEquiv_apply, mixedRadixEquiv_apply, hq', hr', Nat.cast_add,
      mul_val_natCast_eq_mul_natCast, ← Nat.cast_add, hdiv, Nat.cast_mul,
      hu_eq, mulLeftPerm_apply, ZMod.coe_unitOfCoprime]
  have hsign₁ : Equiv.Perm.sign τ₁ = zolotarevHom b₁ u₁ := by
    rw [Equiv.Perm.sign_prodCongrLeft]
    have hterm : ∀ r : ZMod b₂,
        Equiv.Perm.sign
            (Equiv.addRight (((k * r.val / b₂ : ℕ) : ZMod b₁)) * mulLeftPerm b₁ u₁) =
          zolotarevHom b₁ u₁ := fun r ↦ by
      rw [Equiv.Perm.sign_mul, sign_addRight_of_odd hb₁, one_mul, sign_mulLeftPerm]
    simp_rw [hterm]
    rw [Finset.prod_const, Finset.card_univ, ZMod.card, units_int_pow_odd _ hb₂]
  have hsign₂ : Equiv.Perm.sign τ₂ = zolotarevHom b₂ u₂ := by
    rw [Equiv.Perm.sign_prodCongrRight]
    simp_rw [sign_mulLeftPerm]
    rw [Finset.prod_const, Finset.card_univ, ZMod.card, units_int_pow_odd _ hb₁]
  rw [← hconj, Equiv.Perm.sign_mul, hsign₂, hsign₁, mul_comm]

/-- **Frobenius–Zolotarev theorem (`ℤ` form)**: for every odd positive integer `n` and integer `a`
coprime to `n`, the permutation sign `ZMod.zolotarevHom n (ZMod.unitOfIsCoprime a ha)` equals the
Jacobi symbol `jacobiSym a n`. -/
theorem coe_zolotarevHom_unitOfIsCoprime_eq_jacobiSym
    {n : ℕ} [NeZero n] (hn : Odd n) {a : ℤ} (ha : IsCoprime a n) :
    (zolotarevHom n (ZMod.unitOfIsCoprime a ha) : ℤ) = jacobiSym a n := by
  refine Nat.recOnMul
    (motive := fun x ↦ ∀ [NeZero x], Odd x → ∀ hx : IsCoprime a x,
      (zolotarevHom x (ZMod.unitOfIsCoprime a hx) : ℤ) = jacobiSym a x)
    ?_ ?_ ?_ ?_ n hn ha
  · intro hne hodd hcop
    exact absurd rfl hne.out
  · intro hne hodd hcop
    rw [zolotarevHom_mod_one, Units.val_one, jacobiSym.one_right]
  · intro p hp hne hodd hcop
    have : Fact p.Prime := ⟨hp⟩
    have hp_ne_two : p ≠ 2 := fun h2 ↦ by
      rw [h2] at hodd
      exact absurd hodd (by decide)
    rw [coe_zolotarevHom_unitOfIsCoprime_prime hp_ne_two hcop, jacobiSym.legendreSym.to_jacobiSym]
  · intro b₁ b₂ ih₁ ih₂ hne hodd hcop
    have hb₁ : Odd b₁ := hodd.of_dvd_nat ⟨b₂, rfl⟩
    have hb₂ : Odd b₂ := hodd.of_dvd_nat ⟨b₁, mul_comm b₁ b₂⟩
    have : NeZero b₁ := ⟨hb₁.pos.ne'⟩
    have : NeZero b₂ := ⟨hb₂.pos.ne'⟩
    have ha₁ : IsCoprime a b₁ := (Nat.cast_mul (α := ℤ) b₁ b₂ ▸ hcop).of_mul_right_left
    have ha₂ : IsCoprime a b₂ := (Nat.cast_mul (α := ℤ) b₁ b₂ ▸ hcop).of_mul_right_right
    rw [zolotarevHom_mul_of_odd hb₁ hb₂ hcop, Units.val_mul, ih₁ hb₁ ha₁, ih₂ hb₂ ha₂,
      ← jacobiSym.mul_right]

/-- **Frobenius–Zolotarev theorem (`ℕ` form)**: for every odd positive integer `n` and natural
number `a` coprime to `n`, the permutation sign `ZMod.zolotarevHom n (ZMod.unitOfCoprime a ha)`
equals `jacobiSym a n`. -/
theorem coe_zolotarevHom_unitOfCoprime_eq_jacobiSym
    {n : ℕ} [NeZero n] (hn : Odd n) {a : ℕ} (ha : a.Coprime n) :
    (zolotarevHom n (ZMod.unitOfCoprime a ha) : ℤ) = jacobiSym a n := by
  have heq : ZMod.unitOfCoprime a ha = ZMod.unitOfIsCoprime (a : ℤ) ha.isCoprime := by
    ext
    simp
  rw [heq, coe_zolotarevHom_unitOfIsCoprime_eq_jacobiSym hn]

/-- **Frobenius–Zolotarev theorem (unit form)**: for every odd positive integer `n` and unit
`u : (ZMod n)ˣ`, the permutation sign `(ZMod.zolotarevHom n u : ℤ)` equals
`jacobiSym (u : ZMod n).val n`. -/
theorem coe_zolotarevHom_eq_jacobiSym_val
    {n : ℕ} [NeZero n] (hn : Odd n) (u : (ZMod n)ˣ) :
    (zolotarevHom n u : ℤ) = jacobiSym (u : ZMod n).val n := by
  have hcop : (u : ZMod n).val.Coprime n := ZMod.val_coe_unit_coprime u
  have hu : u = ZMod.unitOfCoprime (u : ZMod n).val hcop := by
    ext
    simp
  nth_rw 1 [hu]
  exact coe_zolotarevHom_unitOfCoprime_eq_jacobiSym hn hcop

end FrobeniusZolotarev

section SharpnessWitnesses

/-- Sharpness of `ZMod.sign_addRight_of_odd`: on `ZMod 2`, right translation by `1` is the
transposition `(0 1)` and has permutation sign `-1`. -/
theorem sign_addRight_one_zmod_two :
    Equiv.Perm.sign (Equiv.addRight (1 : ZMod 2)) = -1 := by
  have hswap : Equiv.addRight (1 : ZMod 2) = Equiv.swap 0 1 := by decide
  rw [hswap, Equiv.Perm.sign_swap (by decide)]

/-- Sharpness of `p ≠ 2` in `ZMod.zolotarevHom_surjective`: on `ZMod 2`, `(ZMod 2)ˣ` is trivial
and `ZMod.zolotarevHom 2` is not surjective. -/
theorem not_surjective_zolotarevHom_two :
    ¬ Function.Surjective (zolotarevHom 2) := by
  intro hsurj
  obtain ⟨u, hu⟩ := hsurj (-1)
  rw [Subsingleton.elim u 1, map_one] at hu
  exact absurd hu (by decide)

/-- Sharpness of `Odd n` in `ZMod.coe_zolotarevHom_unitOfIsCoprime_eq_jacobiSym`: on `ZMod 4`,
multiplication by `-1` swaps `1` and `3` and fixes `0` and `2`, giving `ZMod.zolotarevHom 4 (-1) =
-1` whereas `jacobiSym (-1) 4 = 1`. -/
theorem zolotarevHom_four_neg_one :
    zolotarevHom 4 (-1) = -1 := by
  have hswap : mulLeftPerm 4 (-1) = Equiv.swap (1 : ZMod 4) 3 := by
    ext x
    simp only [mulLeftPerm_apply]
    revert x
    decide
  rw [zolotarevHom_apply, hswap, Equiv.Perm.sign_swap (by decide)]

/-- Even-modulus sharpness witness on `ZMod 4` contrasting Zolotarev's permutation sign with the
Jacobi symbol: `(ZMod.zolotarevHom 4 (-1) : ℤ) = -1`, whereas `jacobiSym (-1) 4 = 1` and
`jacobiSym 3 4 = 1`, so Zolotarev's sign disagrees with the Jacobi symbol at both `-1` and `3`
modulo `4` when `Odd n` is omitted. -/
theorem coe_zolotarevHom_four_sharpness :
    (zolotarevHom 4 (-1) : ℤ) = -1 ∧
      jacobiSym (-1) 4 = 1 ∧
      jacobiSym 3 4 = 1 ∧
      (zolotarevHom 4 (-1) : ℤ) ≠ jacobiSym (-1) 4 ∧
      (zolotarevHom 4 (ZMod.unitOfCoprime 3 (by decide)) : ℤ) ≠ jacobiSym 3 4 := by
  have hzol : (zolotarevHom 4 (-1) : ℤ) = -1 := by
    rw [zolotarevHom_four_neg_one]
    rfl
  have hjac_neg1 : jacobiSym (-1) 4 = 1 := by
    have hne : ((-1 : ℤ) : ZMod 2) ≠ 0 := by decide
    have hsq : IsSquare ((-1 : ℤ) : ZMod 2) := ⟨1, by decide⟩
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    have hleg : legendreSym 2 (-1) = 1 := (quadraticChar_one_iff_isSquare hne).mpr hsq
    change jacobiSym (-1) (2 * 2) = 1
    rw [jacobiSym.mul_right, ← jacobiSym.legendreSym.to_jacobiSym, hleg, one_mul]
  have hjac_3 : jacobiSym 3 4 = 1 := by
    have hne : ((3 : ℤ) : ZMod 2) ≠ 0 := by decide
    have hsq : IsSquare ((3 : ℤ) : ZMod 2) := ⟨1, by decide⟩
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    have hleg : legendreSym 2 3 = 1 := (quadraticChar_one_iff_isSquare hne).mpr hsq
    change jacobiSym 3 (2 * 2) = 1
    rw [jacobiSym.mul_right, ← jacobiSym.legendreSym.to_jacobiSym, hleg, one_mul]
  have hu3 : ZMod.unitOfCoprime 3 (by decide) = (-1 : (ZMod 4)ˣ) := by
    ext
    decide
  refine ⟨hzol, hjac_neg1, hjac_3, ?_, ?_⟩
  · rw [hzol, hjac_neg1]
    decide
  · rw [hu3, hzol, hjac_3]
    decide

/-- Composite odd-modulus witness on `ZMod 15`: multiplication by `2` has even permutation sign
`ZMod.zolotarevHom 15 (ZMod.unitOfCoprime 2 _) = 1` even though `2` is not a square modulo `15`. -/
theorem zolotarevHom_fifteen_two :
    zolotarevHom 15 (ZMod.unitOfCoprime 2 (by decide)) = 1 := by
  have hnsq3 : ¬ IsSquare ((2 : ℕ) : ZMod 3) := by decide
  have hnsq5 : ¬ IsSquare ((2 : ℕ) : ZMod 5) := by decide
  ext
  rw [coe_zolotarevHom_unitOfCoprime_eq_jacobiSym (by decide) (by decide)]
  change jacobiSym 2 (3 * 5) = 1
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h3 : legendreSym 3 (2 : ℕ) = -1 := (legendreSym.eq_neg_one_iff' 3).mpr hnsq3
  have h5 : legendreSym 5 (2 : ℕ) = -1 := (legendreSym.eq_neg_one_iff' 5).mpr hnsq5
  rw [jacobiSym.mul_right, ← jacobiSym.legendreSym.to_jacobiSym,
    ← jacobiSym.legendreSym.to_jacobiSym]
  change legendreSym 3 (2 : ℕ) * legendreSym 5 (2 : ℕ) = 1
  rw [h3, h5]
  norm_num

/-- Composite odd-modulus sharpness witness on `ZMod 15`: multiplication by `2` has even
permutation sign `ZMod.zolotarevHom 15 (ZMod.unitOfCoprime 2 _) = 1` and Jacobi symbol
`jacobiSym 2 15 = 1`, even though `2` is a nonsquare in both `ZMod 15` and `(ZMod 15)ˣ`. -/
theorem zolotarevHom_fifteen_two_sharpness :
    zolotarevHom 15 (ZMod.unitOfCoprime 2 (by decide)) = 1 ∧
      jacobiSym 2 15 = 1 ∧
      ¬ IsSquare ((2 : ℕ) : ZMod 15) ∧
      ¬ IsSquare (ZMod.unitOfCoprime (n := 15) 2 (by decide)) := by
  have hjac : jacobiSym 2 15 = 1 := by
    have h := coe_zolotarevHom_unitOfCoprime_eq_jacobiSym (by decide : Odd 15)
      (by decide : Nat.Coprime 2 15)
    rw [zolotarevHom_fifteen_two, Units.val_one, Nat.cast_ofNat] at h
    exact h.symm
  have hnsq : ¬ IsSquare ((2 : ℕ) : ZMod 15) := by decide
  have hnsq_unit : ¬ IsSquare (ZMod.unitOfCoprime (n := 15) 2 (by decide)) := by
    rintro ⟨u, hu⟩
    have hv := congrArg Units.val hu
    rw [Units.val_mul, ZMod.coe_unitOfCoprime] at hv
    exact hnsq ⟨u, hv⟩
  exact ⟨zolotarevHom_fifteen_two, hjac, hnsq, hnsq_unit⟩

end SharpnessWitnesses

end ZMod
