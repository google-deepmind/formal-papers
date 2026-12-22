module

public import PaperLib.RingTheory.DedekindDomain.HalfFactorial

import Mathlib.Data.Nat.Prime.Int

/-!
# Unique Factorization Classes and Absolutely Irreducible Atoms

This module develops the monoid-theoretic notions of unique irreducible factorization,
factorization equivalence classes, absolutely irreducible atoms, and prime-power product
factorizations over commutative monoids and cancellative commutative monoids with zero.

## Main declarations

* `Factorization.HasUniqueIrreducibleFactorization`: predicate asserting that `x : M` has an
  irreducible factorization and all irreducible factorizations of `x` agree up to permutation and
  associates.
* `Factorization.factorizationSetoid`, `Factorization.FactorizationClass`,
  `Factorization.natCard_factorizationClass_eq_one_iff`,
  `Factorization.natCard_factorizationClass_eq_two_iff`: quotient of irreducible factorizations
  modulo permutation and elementwise `Associated` equivalence, with cardinality `1` and `2`
  characterizations.
* `Factorization.IsAbsolutelyIrreducibleAtom`, `Prime.isAbsolutelyIrreducibleAtom`,
  `Factorization.isAbsolutelyIrreducibleAtom_two_int`: irreducible elements all of whose powers
  factor uniquely.
* `Factorization.exists_associated_prime_pow_mul`,
  `Factorization.exists_associated_prod_pow_of_dvd`, `Factorization.pow_dvd_prod_pow_iff`,
  `Factorization.eq_of_associated_prod_pow`,
  `Factorization.hasUniqueIrreducibleFactorization_pow_of_forall_rel`: reusable prime-power product
  factorization lemmas.

## References

* Sarah Nakato, Roswitha Rissner, *Irreducible integer-valued polynomials with prescribed
  minimal power that factors non-uniquely*, arXiv:2405.16131 (2025) (source licensed under CC BY
  4.0).
-/

public section

namespace Factorization

section UniqueFactorizationElement

variable {M : Type*} [CommMonoid M]

/-- An element `x : M` has *unique irreducible factorization* if it admits at least one irreducible
factorization and any two irreducible factorizations of `x` agree up to permutation and
associates. -/
@[expose] def HasUniqueIrreducibleFactorization (x : M) : Prop :=
  IsAtomicElement x ∧
    ∀ L₁ L₂ : Multiset M, IsIrreducibleFactorization x L₁ → IsIrreducibleFactorization x L₂ →
      Multiset.Rel Associated L₁ L₂

/-- Definitional unfolding of `Factorization.HasUniqueIrreducibleFactorization`. -/
theorem hasUniqueIrreducibleFactorization_def (x : M) :
    HasUniqueIrreducibleFactorization x =
      (IsAtomicElement x ∧
        ∀ L₁ L₂ : Multiset M, IsIrreducibleFactorization x L₁ → IsIrreducibleFactorization x L₂ →
          Multiset.Rel Associated L₁ L₂) :=
  rfl

/-- Logical characterization of `Factorization.HasUniqueIrreducibleFactorization`. -/
@[simp, grind =]
theorem hasUniqueIrreducibleFactorization_iff {x : M} :
    HasUniqueIrreducibleFactorization x ↔
      IsAtomicElement x ∧
        ∀ L₁ L₂ : Multiset M, IsIrreducibleFactorization x L₁ → IsIrreducibleFactorization x L₂ →
          Multiset.Rel Associated L₁ L₂ :=
  Iff.rfl

/-- Any element with a unique irreducible factorization is atomic. -/
theorem HasUniqueIrreducibleFactorization.isAtomicElement {x : M}
    (hx : HasUniqueIrreducibleFactorization x) : IsAtomicElement x :=
  hx.1

/-- Any two irreducible factorizations of an element satisfying `HasUniqueIrreducibleFactorization`
are related elementwise by `Associated`. -/
theorem HasUniqueIrreducibleFactorization.rel_associated {x : M}
    (hx : HasUniqueIrreducibleFactorization x) {L₁ L₂ : Multiset M}
    (h₁ : IsIrreducibleFactorization x L₁) (h₂ : IsIrreducibleFactorization x L₂) :
    Multiset.Rel Associated L₁ L₂ :=
  hx.2 L₁ L₂ h₁ h₂

/-- An element with a unique irreducible factorization has at most one factorization length. -/
theorem HasUniqueIrreducibleFactorization.subsingleton_factorizationLengths {x : M}
    (hx : HasUniqueIrreducibleFactorization x) : (factorizationLengths x).Subsingleton := by
  rintro _ ⟨L₁, h₁, rfl⟩ _ ⟨L₂, h₂, rfl⟩
  exact Multiset.card_eq_card_of_rel (hx.rel_associated h₁ h₂)

/-- Setoid on irreducible factorizations of `x : M` identifying factorizations that agree up to
permutation and elementwise `Associated` equivalence. -/
def factorizationSetoid (x : M) : Setoid {L : Multiset M // IsIrreducibleFactorization x L} where
  r L₁ L₂ := Multiset.Rel Associated L₁.val L₂.val
  iseqv :=
    { refl := fun _ ↦ Associates.rel_associated_iff_map_eq_map.mpr rfl
      symm := fun h ↦
        Associates.rel_associated_iff_map_eq_map.mpr
          (Associates.rel_associated_iff_map_eq_map.mp h).symm
      trans := fun h₁ h₂ ↦
        Associates.rel_associated_iff_map_eq_map.mpr
          ((Associates.rel_associated_iff_map_eq_map.mp h₁).trans
            (Associates.rel_associated_iff_map_eq_map.mp h₂)) }

/-- Definitional relation characterization for `Factorization.factorizationSetoid`. -/
theorem factorizationSetoid_rel {x : M}
    {L₁ L₂ : {L : Multiset M // IsIrreducibleFactorization x L}} :
    (factorizationSetoid x).r L₁ L₂ ↔ Multiset.Rel Associated L₁.val L₂.val :=
  Iff.rfl

/-- Equivalence classes of irreducible factorizations of `x : M` up to permutation and associates.
-/
abbrev FactorizationClass (x : M) : Type _ :=
  Quotient (factorizationSetoid x)

/-- Two irreducible factorizations of `x` represent the same `FactorizationClass` if and only if
they are related by `Multiset.Rel Associated`. -/
@[simp]
theorem factorizationClass_mk_eq_iff {x : M}
    {L₁ L₂ : {L : Multiset M // IsIrreducibleFactorization x L}} :
    (Quotient.mk (factorizationSetoid x) L₁ : FactorizationClass x) =
      Quotient.mk (factorizationSetoid x) L₂ ↔ Multiset.Rel Associated L₁.val L₂.val :=
  Quotient.eq

/-- `x : M` has a unique irreducible factorization if and only if `FactorizationClass x` is both
nonempty and a subsingleton. -/
theorem hasUniqueIrreducibleFactorization_iff_nonempty_and_subsingleton {x : M} :
    HasUniqueIrreducibleFactorization x ↔
      Nonempty (FactorizationClass x) ∧ Subsingleton (FactorizationClass x) := by
  constructor
  · intro hx
    obtain ⟨L, hL⟩ := hx.isAtomicElement
    refine ⟨⟨Quotient.mk (factorizationSetoid x) ⟨L, hL⟩⟩, ⟨fun q₁ q₂ ↦ ?_⟩⟩
    refine Quotient.inductionOn₂ q₁ q₂ fun L₁ L₂ ↦ ?_
    exact Quotient.sound (hx.rel_associated L₁.property L₂.property)
  · rintro ⟨⟨q⟩, hsub⟩
    obtain ⟨⟨L, hL⟩, _⟩ := Quotient.exists_rep q
    refine ⟨⟨L, hL⟩, fun L₁ L₂ h₁ h₂ ↦ ?_⟩
    exact Quotient.exact (Subsingleton.elim
      (Quotient.mk (factorizationSetoid x) ⟨L₁, h₁⟩)
      (Quotient.mk (factorizationSetoid x) ⟨L₂, h₂⟩))

/-- Witness `Unique (FactorizationClass x)` whenever `HasUniqueIrreducibleFactorization x`. -/
@[instance_reducible]
noncomputable def HasUniqueIrreducibleFactorization.uniqueFactorizationClass {x : M}
    (hx : HasUniqueIrreducibleFactorization x) : Unique (FactorizationClass x) :=
  let ⟨hne, hsub⟩ := hasUniqueIrreducibleFactorization_iff_nonempty_and_subsingleton.mp hx
  @uniqueOfSubsingleton _ hsub hne.some

/-- `FactorizationClass x` has cardinality `1` if and only if `x` has a unique irreducible
factorization. -/
theorem natCard_factorizationClass_eq_one_iff {x : M} :
    Nat.card (FactorizationClass x) = 1 ↔ HasUniqueIrreducibleFactorization x :=
  Nat.card_eq_one_iff_unique.trans
    (and_comm.trans hasUniqueIrreducibleFactorization_iff_nonempty_and_subsingleton.symm)

/-- `FactorizationClass x` has cardinality `2` if and only if `x` admits two non-associated
irreducible factorizations `L₁` and `L₂` such that every irreducible factorization of `x` is
elementwise associated to either `L₁` or `L₂`. -/
theorem natCard_factorizationClass_eq_two_iff {x : M} :
    Nat.card (FactorizationClass x) = 2 ↔
      ∃ L₁ L₂ : Multiset M,
        IsIrreducibleFactorization x L₁ ∧
        IsIrreducibleFactorization x L₂ ∧
        ¬ Multiset.Rel Associated L₁ L₂ ∧
        ∀ L, IsIrreducibleFactorization x L →
          Multiset.Rel Associated L L₁ ∨ Multiset.Rel Associated L L₂ := by
  rw [Nat.card_eq_two_iff]
  constructor
  · rintro ⟨q₁, q₂, hne, huniv⟩
    obtain ⟨⟨L₁, h₁⟩, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨⟨L₂, h₂⟩, rfl⟩ := Quotient.exists_rep q₂
    refine ⟨L₁, L₂, h₁, h₂, fun hrel ↦ hne (factorizationClass_mk_eq_iff.mpr hrel), fun L hL ↦ ?_⟩
    have hmem : Quotient.mk (factorizationSetoid x) ⟨L, hL⟩ ∈
        ({Quotient.mk (factorizationSetoid x) ⟨L₁, h₁⟩,
          Quotient.mk (factorizationSetoid x) ⟨L₂, h₂⟩} : Set (FactorizationClass x)) := by
      rw [huniv]
      exact Set.mem_univ _
    rcases hmem with hq₁ | hq₂
    · exact Or.inl (factorizationClass_mk_eq_iff.mp hq₁)
    · exact Or.inr (factorizationClass_mk_eq_iff.mp hq₂)
  · rintro ⟨L₁, L₂, h₁, h₂, hne, hall⟩
    refine ⟨Quotient.mk (factorizationSetoid x) ⟨L₁, h₁⟩,
      Quotient.mk (factorizationSetoid x) ⟨L₂, h₂⟩,
      fun heq ↦ hne (factorizationClass_mk_eq_iff.mp heq), Set.eq_univ_iff_forall.mpr fun q ↦ ?_⟩
    obtain ⟨⟨L, hL⟩, rfl⟩ := Quotient.exists_rep q
    rcases hall L hL with hL₁ | hL₂
    · exact Or.inl (factorizationClass_mk_eq_iff.mpr hL₁)
    · exact Or.inr (factorizationClass_mk_eq_iff.mpr hL₂)

end UniqueFactorizationElement

section AbsolutelyIrreducibleAtom

variable {M : Type*} [CommMonoid M]

/-- An element `x : M` is an *absolutely irreducible atom* (also called completely irreducible or
strong atom) if `x` is irreducible and every power `x ^ n` has a unique irreducible factorization.
-/
@[expose] def IsAbsolutelyIrreducibleAtom (x : M) : Prop :=
  Irreducible x ∧ ∀ n : ℕ, HasUniqueIrreducibleFactorization (x ^ n)

/-- Definitional unfolding of `Factorization.IsAbsolutelyIrreducibleAtom`. -/
theorem isAbsolutelyIrreducibleAtom_def (x : M) :
    IsAbsolutelyIrreducibleAtom x =
      (Irreducible x ∧ ∀ n : ℕ, HasUniqueIrreducibleFactorization (x ^ n)) :=
  rfl

/-- Logical characterization of `Factorization.IsAbsolutelyIrreducibleAtom`. -/
@[grind =]
theorem isAbsolutelyIrreducibleAtom_iff {x : M} :
    IsAbsolutelyIrreducibleAtom x ↔
      Irreducible x ∧ ∀ n : ℕ, HasUniqueIrreducibleFactorization (x ^ n) :=
  Iff.rfl

/-- Every absolutely irreducible atom is irreducible. -/
theorem IsAbsolutelyIrreducibleAtom.irreducible {x : M}
    (hx : IsAbsolutelyIrreducibleAtom x) : Irreducible x :=
  hx.1

/-- Every power `x ^ n` of an absolutely irreducible atom `x` has a unique irreducible
factorization. -/
theorem IsAbsolutelyIrreducibleAtom.hasUniqueIrreducibleFactorization_pow {x : M}
    (hx : IsAbsolutelyIrreducibleAtom x) (n : ℕ) :
    HasUniqueIrreducibleFactorization (x ^ n) :=
  hx.2 n

/-- The multiplicative identity `1 : M` is not an absolutely irreducible atom. -/
theorem not_isAbsolutelyIrreducibleAtom_one : ¬ IsAbsolutelyIrreducibleAtom (1 : M) :=
  fun h ↦ h.irreducible.not_isUnit isUnit_one

/-- Zero is not an absolutely irreducible atom in a nontrivial zero-divisor-free commutative
monoid with zero. -/
theorem not_isAbsolutelyIrreducibleAtom_zero {M₀ : Type*} [CommMonoidWithZero M₀]
    [NoZeroDivisors M₀] [Nontrivial M₀] : ¬ IsAbsolutelyIrreducibleAtom (0 : M₀) :=
  fun h ↦ not_isAtomicElement_zero <| by
    simpa only [pow_one] using (h.hasUniqueIrreducibleFactorization_pow 1).isAtomicElement

end AbsolutelyIrreducibleAtom

section PrimePowHelpers

/-- If every irreducible factorization of `F ^ n` is elementwise associated to `replicate n F`,
then `F ^ n` has a unique irreducible factorization. -/
theorem hasUniqueIrreducibleFactorization_pow_of_forall_rel {M : Type*} [CommMonoid M]
    {F : M} (hF : Irreducible F) (n : ℕ)
    (hrel : ∀ L : Multiset M, IsIrreducibleFactorization (F ^ n) L →
      Multiset.Rel Associated L (Multiset.replicate n F)) :
    HasUniqueIrreducibleFactorization (F ^ n) :=
  ⟨⟨Multiset.replicate n F,
    ⟨fun _ hq ↦ (Multiset.mem_replicate.mp hq).2 ▸ hF, by rw [Multiset.prod_replicate]⟩⟩,
    fun L₁ L₂ hL₁ hL₂ ↦ Associates.rel_associated_iff_map_eq_map.mpr
      ((Associates.rel_associated_iff_map_eq_map.mp (hrel L₁ hL₁)).trans
        (Associates.rel_associated_iff_map_eq_map.mp (hrel L₂ hL₂)).symm)⟩

/-- If `L.card = n` and every member of `L` is associated to `F`, then `L` is elementwise
associated to `Multiset.replicate n F`. -/
theorem rel_associated_replicate_of_forall_associated {M : Type*} [CommMonoid M]
    {F : M} {L : Multiset M} {n : ℕ} (hcard : L.card = n) (hmem : ∀ H ∈ L, Associated H F) :
    Multiset.Rel Associated L (Multiset.replicate n F) := by
  induction L using Multiset.induction_on generalizing n with
  | empty => obtain rfl : n = 0 := hcard.symm; exact Multiset.Rel.zero
  | cons H L ih =>
    cases n with
    | zero => simp at hcard
    | succ n =>
      rw [Multiset.card_cons, Nat.succ_inj] at hcard
      rw [Multiset.replicate_succ]
      exact Multiset.Rel.cons (hmem H (Multiset.mem_cons_self H L))
        (ih hcard fun K hK ↦ hmem K (Multiset.mem_cons_of_mem hK))

/-- If every member of `L` is associated to `F`, then `L.prod` is associated to `F ^ L.card`. -/
theorem associated_prod_pow_of_forall_associated {M : Type*} [CommMonoid M]
    {F : M} (L : Multiset M) (hmem : ∀ H ∈ L, Associated H F) : Associated L.prod (F ^ L.card) := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons H L ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact (hmem H (Multiset.mem_cons_self H L)).mul_mul
      (ih fun K hK ↦ hmem K (Multiset.mem_cons_of_mem hK))

/-- Multiplicative association across a multiset product of prime-power products. -/
theorem associated_multiset_prod_pow_of_forall_associated {M ι α : Type*} [CommMonoid M]
    (L : Multiset α) (s : Finset ι) (g : ι → M) (h : α → M) (e : α → ι → ℕ)
    (he : ∀ x ∈ L, Associated (h x) (∏ i ∈ s, g i ^ e x i)) :
    Associated (L.map h).prod (∏ i ∈ s, g i ^ (L.map fun x ↦ e x i).sum) := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons x L ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine ((he x (Multiset.mem_cons_self x L)).mul_mul
      (ih fun y hy ↦ he y (Multiset.mem_cons_of_mem hy))).trans ?_
    rw [← Finset.prod_mul_distrib]
    exact Associated.of_eq (Finset.prod_congr rfl fun i _ ↦ by
      rw [← pow_add, Multiset.map_cons, Multiset.sum_cons])

/-- If `H` and `F` are irreducible and `Associated H (F ^ c)`, then `c = 1`. -/
theorem eq_one_of_associated_pow {M : Type*} [CommMonoid M] {F H : M}
    (hF : Irreducible F) (hH : Irreducible H) {c : ℕ} (hHFc : Associated H (F ^ c)) : c = 1 := by
  rcases lt_trichotomy c 1 with hc0 | hc1 | hc2
  · rw [show c = 0 by omega, pow_zero] at hHFc
    exact absurd (hHFc.isUnit_iff.mpr isUnit_one) hH.not_isUnit
  · exact hc1
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hc2
    have hFac : F ^ c = F * F ^ (1 + d) := by
      rw [hd, show 2 + d = 1 + (1 + d) by omega, pow_add, pow_one]
    exact ((hHFc.irreducible hH).isUnit_or_isUnit hFac).elim (absurd · hF.not_isUnit)
      fun hFdu ↦ absurd (isUnit_of_dvd_unit (dvd_pow_self F (by omega)) hFdu) hF.not_isUnit

/-- Any divisor of `p ^ m * B` in a cancellative commutative monoid with zero is associated to
`p ^ a * y` with `a ≤ m` and `y ∣ B`. -/
theorem exists_associated_prime_pow_mul {R : Type*} [CommMonoidWithZero R] [IsCancelMulZero R]
    {p B : R} (hp : Prime p) :
    ∀ (m : ℕ) {x : R}, x ∣ p ^ m * B → ∃ a ≤ m, ∃ y : R, y ∣ B ∧ Associated x (p ^ a * y)
  | 0, x, hx => ⟨0, le_rfl, x, by simpa using hx, by simp⟩
  | m + 1, x, hx => by
    obtain ⟨z, hz⟩ := hx
    by_cases hpx : p ∣ x
    · obtain ⟨x', rfl⟩ := hpx
      have hx' : x' ∣ p ^ m * B :=
        ⟨z, mul_left_cancel₀ hp.ne_zero (by rw [← mul_assoc, ← pow_succ', hz, mul_assoc])⟩
      obtain ⟨a, ha, y, hyB, hassoc⟩ := exists_associated_prime_pow_mul hp m hx'
      exact ⟨a + 1, Nat.add_le_add_right ha 1, y, hyB,
        by rw [pow_succ', mul_assoc]; exact hassoc.mul_left p⟩
    · obtain ⟨z', rfl⟩ := (hp.dvd_or_dvd ⟨p ^ m * B,
        by rw [← hz, pow_succ', mul_assoc]⟩).resolve_left hpx
      have hx' : x ∣ p ^ m * B := ⟨z', mul_left_cancel₀ hp.ne_zero
        (by rw [← mul_assoc, ← pow_succ', hz, mul_left_comm x p z'])⟩
      obtain ⟨a, ha, y, hyB, hassoc⟩ := exists_associated_prime_pow_mul hp m hx'
      exact ⟨a, ha.trans (Nat.le_succ m), y, hyB, hassoc⟩

/-- Any divisor of a finite product of prime powers `∏ i ∈ s, g i ^ e i` is associated to
`∏ i ∈ s, g i ^ α i` with `α i ≤ e i`. -/
theorem exists_associated_prod_pow_of_dvd {R ι : Type*} [CommMonoidWithZero R]
    [IsCancelMulZero R] (s : Finset ι) (g : ι → R) (e : ι → ℕ) (hg : ∀ i ∈ s, Prime (g i)) :
    ∀ {x : R}, x ∣ ∏ i ∈ s, g i ^ e i →
      ∃ α : ι → ℕ, (∀ i ∈ s, α i ≤ e i) ∧ Associated x (∏ i ∈ s, g i ^ α i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    rw [Finset.prod_empty] at hx
    simp only [Finset.prod_empty, Finset.notMem_empty, false_implies, implies_true, true_and]
    exact ⟨fun _ ↦ 0, associated_one_iff_isUnit.mpr (isUnit_of_dvd_one hx)⟩
  | insert i₀ s hi₀ ih =>
    intro x hx
    rw [Finset.prod_insert hi₀] at hx
    obtain ⟨a, ha, y, hy, hassoc_x⟩ := exists_associated_prime_pow_mul
      (hg i₀ (Finset.mem_insert_self i₀ s)) (e i₀) hx
    obtain ⟨α, hα_le, hassoc_y⟩ := ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)) hy
    refine ⟨Function.update α i₀ a, fun i hi ↦ (Finset.mem_insert.mp hi).elim
        (fun h ↦ by simpa [h] using ha)
        (fun his ↦ by simpa [show i ≠ i₀ from by rintro rfl; exact hi₀ his] using hα_le i his), ?_⟩
    rw [Finset.prod_insert hi₀, Function.update_self, Finset.prod_congr rfl fun i his ↦ by
      rw [Function.update_of_ne (by rintro rfl; exact hi₀ his)]]
    exact hassoc_x.trans (hassoc_y.mul_left _)

/-- Divisibility of a prime power `g i₀ ^ c` into a product of pairwise non-associated prime powers
is equivalent to `c ≤ α i₀`. -/
theorem pow_dvd_prod_pow_iff {R ι : Type*} [CommMonoidWithZero R] [IsCancelMulZero R]
    {s : Finset ι} {g : ι → R} {α : ι → ℕ} (hg : ∀ i ∈ s, Prime (g i))
    (hpair : (s : Set ι).Pairwise fun i₁ i₂ ↦ ¬ Associated (g i₁) (g i₂))
    {i₀ : ι} (hi₀ : i₀ ∈ s) {c : ℕ} : g i₀ ^ c ∣ ∏ i ∈ s, g i ^ α i ↔ c ≤ α i₀ := by
  classical
  refine ⟨fun hdvd ↦ ?_, fun hle ↦ (pow_dvd_pow (g i₀) hle).trans (Finset.dvd_prod_of_mem _ hi₀)⟩
  by_contra! hlt
  rw [(Finset.mul_prod_erase s (fun i ↦ g i ^ α i) hi₀).symm] at hdvd
  obtain ⟨w, hw⟩ := (pow_dvd_pow (g i₀) hlt).trans hdvd
  have hgi₀_dvd : g i₀ ∣ ∏ i ∈ s.erase i₀, g i ^ α i :=
    ⟨w, mul_left_cancel₀ (pow_ne_zero (α i₀) (hg i₀ hi₀).ne_zero)
      (by rw [hw, pow_succ, mul_assoc])⟩
  obtain ⟨i₁, hi₁, hdiv⟩ := (hg i₀ hi₀).exists_mem_finset_dvd hgi₀_dvd
  rw [Finset.mem_erase] at hi₁
  exact hpair hi₀ hi₁.2 hi₁.1.symm ((hg i₀ hi₀).irreducible.associated_of_dvd
    (hg i₁ hi₁.2).irreducible ((hg i₀ hi₀).dvd_of_dvd_pow hdiv))

/-- Associated products of pairwise non-associated prime powers have identical exponents. -/
theorem eq_of_associated_prod_pow {R ι : Type*} [CommMonoidWithZero R] [IsCancelMulZero R]
    {s : Finset ι} {g : ι → R} {α β : ι → ℕ} (hg : ∀ i ∈ s, Prime (g i))
    (hpair : (s : Set ι).Pairwise fun i₁ i₂ ↦ ¬ Associated (g i₁) (g i₂))
    (hassoc : Associated (∏ i ∈ s, g i ^ α i) (∏ i ∈ s, g i ^ β i)) :
    ∀ i ∈ s, α i = β i := fun _ hi ↦ le_antisymm
  ((pow_dvd_prod_pow_iff hg hpair hi).mp ((Finset.dvd_prod_of_mem _ hi).trans hassoc.dvd))
  ((pow_dvd_prod_pow_iff hg hpair hi).mp ((Finset.dvd_prod_of_mem _ hi).trans hassoc.symm.dvd))

end PrimePowHelpers

end Factorization

section MathlibDotExtensions

open Factorization

/-- Associated elements simultaneously have or fail to have unique irreducible factorization. -/
theorem Associated.hasUniqueIrreducibleFactorization_iff {M : Type*} [CommMonoid M]
    {x y : M} (h : Associated x y) :
    HasUniqueIrreducibleFactorization x ↔ HasUniqueIrreducibleFactorization y := by
  rw [Factorization.hasUniqueIrreducibleFactorization_iff,
    Factorization.hasUniqueIrreducibleFactorization_iff]
  refine and_congr h.isAtomicElement_iff ?_
  constructor
  · intro hx L₁ L₂ h₁ h₂
    exact hx L₁ L₂ (h.isIrreducibleFactorization_iff.mpr h₁)
      (h.isIrreducibleFactorization_iff.mpr h₂)
  · intro hy L₁ L₂ h₁ h₂
    exact hy L₁ L₂ (h.isIrreducibleFactorization_iff.mp h₁)
      (h.isIrreducibleFactorization_iff.mp h₂)

private lemma rel_associated_of_map_symm {M N : Type*} [CommMonoid M] [CommMonoid N]
    (e : M ≃* N) {L₁ L₂ : Multiset N}
    (h : Multiset.Rel Associated (L₁.map e.symm) (L₂.map e.symm)) :
    Multiset.Rel Associated L₁ L₂ :=
  (Multiset.rel_map.mp h).mono fun _ _ _ _ ha ↦ by simpa using ha.map e

/-- Multiplicative equivalences preserve `HasUniqueIrreducibleFactorization`. -/
theorem MulEquiv.hasUniqueIrreducibleFactorization_iff {M N : Type*} [CommMonoid M]
    [CommMonoid N] (e : M ≃* N) {x : M} :
    HasUniqueIrreducibleFactorization (e x) ↔ HasUniqueIrreducibleFactorization x := by
  rw [Factorization.hasUniqueIrreducibleFactorization_iff,
    Factorization.hasUniqueIrreducibleFactorization_iff]
  refine and_congr e.isAtomicElement_iff ⟨fun hx L₁ L₂ h₁ h₂ ↦ ?_, fun hx L₁ L₂ h₁ h₂ ↦ ?_⟩
  · have h' := hx (L₁.map e) (L₂.map e) (e.isIrreducibleFactorization_map_iff.mpr h₁)
      (e.isIrreducibleFactorization_map_iff.mpr h₂)
    exact (Multiset.rel_map.mp h').mono fun _ _ _ _ ha ↦ by simpa using ha.map e.symm
  · have h₁' : IsIrreducibleFactorization x (L₁.map e.symm) :=
      e.isIrreducibleFactorization_map_iff.mp (by simpa [Multiset.map_map] using h₁)
    have h₂' : IsIrreducibleFactorization x (L₂.map e.symm) :=
      e.isIrreducibleFactorization_map_iff.mp (by simpa [Multiset.map_map] using h₂)
    exact rel_associated_of_map_symm e (hx _ _ h₁' h₂')

/-- Every unit has a unique (empty) irreducible factorization. -/
theorem IsUnit.hasUniqueIrreducibleFactorization {M : Type*} [CommMonoid M]
    {x : M} (hx : IsUnit x) : HasUniqueIrreducibleFactorization x := by
  refine ⟨⟨0, isIrreducibleFactorization_zero_iff.mpr hx⟩, fun L₁ L₂ h₁ h₂ ↦ ?_⟩
  rw [h₁.eq_zero_of_isUnit hx, h₂.eq_zero_of_isUnit hx]
  exact Multiset.Rel.zero

private lemma exists_associated_eq_singleton_of_irreducible {M : Type*} [CommMonoid M]
    {x : M} (hx : Irreducible x) {L : Multiset M} (hL : IsIrreducibleFactorization x L) :
    ∃ a : M, Associated a x ∧ L = {a} := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (hL.ne_zero_of_not_isUnit hx.not_isUnit)
  obtain ⟨L', rfl⟩ := Multiset.exists_cons_of_mem ha
  have hprod : Irreducible (a * L'.prod) := Multiset.prod_cons a L' ▸ hL.2.symm.irreducible hx
  have hu : IsUnit L'.prod := (hprod.isUnit_or_isUnit rfl).resolve_left
    (hL.1 a (Multiset.mem_cons_self a L')).not_isUnit
  have hL' : L' = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun b hb ↦
    (hL.1 b (Multiset.mem_cons_of_mem hb)).not_isUnit (isUnit_of_dvd_unit (Multiset.dvd_prod hb) hu)
  refine ⟨a, ?_, by simp [hL']⟩
  simpa [hL'] using hL.2

/-- Every irreducible element has a unique (singleton) irreducible factorization. -/
theorem Irreducible.hasUniqueIrreducibleFactorization {M : Type*} [CommMonoid M]
    {x : M} (hx : Irreducible x) : HasUniqueIrreducibleFactorization x := by
  refine ⟨⟨{x}, hx.isIrreducibleFactorization_singleton⟩, fun L₁ L₂ h₁ h₂ ↦ ?_⟩
  obtain ⟨a₁, ha₁, rfl⟩ := exists_associated_eq_singleton_of_irreducible hx h₁
  obtain ⟨a₂, ha₂, rfl⟩ := exists_associated_eq_singleton_of_irreducible hx h₂
  exact Multiset.Rel.cons (ha₁.trans ha₂.symm) Multiset.Rel.zero

/-- In a unique factorization monoid, every nonzero element has a unique irreducible factorization.
-/
theorem UniqueFactorizationMonoid.hasUniqueIrreducibleFactorization {M₀ : Type*}
    [CommMonoidWithZero M₀] [UniqueFactorizationMonoid M₀] {x : M₀} (hx : x ≠ 0) :
    HasUniqueIrreducibleFactorization x :=
  ⟨IsAtomicMonoid.isAtomicElement hx, fun _ _ h₁ h₂ ↦
    UniqueFactorizationMonoid.factors_unique h₁.1 h₂.1 (h₁.2.trans h₂.2.symm)⟩

private lemma prime_dvd_of_not_isUnit_of_dvd_prime_pow {M₀ : Type*} [CommMonoidWithZero M₀]
    [IsCancelMulZero M₀] {p : M₀} (hp : Prime p) :
    ∀ k : ℕ, ∀ x : M₀, ¬ IsUnit x → x ∣ p ^ k → p ∣ x
  | 0, _, hxu, hx => absurd (isUnit_of_dvd_one (by simpa using hx)) hxu
  | k + 1, x, hxu, ⟨y, hy⟩ => by
    rw [pow_succ'] at hy
    rcases hp.dvd_or_dvd ⟨p ^ k, hy.symm⟩ with hpx | ⟨z, rfl⟩
    · exact hpx
    · have hmul : p * p ^ k = p * (x * z) := by rw [hy, mul_left_comm]
      exact prime_dvd_of_not_isUnit_of_dvd_prime_pow hp k x hxu
        ⟨z, mul_left_cancel₀ hp.ne_zero hmul⟩

private lemma prime_of_mem_isIrreducibleFactorization_prime_pow {M₀ : Type*}
    [CommMonoidWithZero M₀] [IsCancelMulZero M₀] {p : M₀} (hp : Prime p) {n : ℕ}
    {L : Multiset M₀} (hL : IsIrreducibleFactorization (p ^ n) L) {a : M₀} (ha : a ∈ L) :
    Prime a := by
  have hirr : Irreducible a := hL.1 a ha
  have hadvd : a ∣ p ^ n := (Multiset.dvd_prod ha).trans hL.2.dvd
  obtain ⟨c, hc⟩ := prime_dvd_of_not_isUnit_of_dvd_prime_pow hp n a hirr.not_isUnit hadvd
  rcases hirr.isUnit_or_isUnit hc with hpu | ⟨u, hu⟩
  · exact absurd hpu hp.not_isUnit
  · exact Associated.prime ⟨u, by rw [hu, hc]⟩ hp

/-- Every prime element in a cancellative commutative monoid with zero is an absolutely
irreducible atom. -/
theorem Prime.isAbsolutelyIrreducibleAtom {M₀ : Type*} [CommMonoidWithZero M₀]
    [IsCancelMulZero M₀] {p : M₀} (hp : Prime p) : IsAbsolutelyIrreducibleAtom p := by
  refine ⟨hp.irreducible, fun n ↦ ⟨⟨Multiset.replicate n p, ?_, ?_⟩, fun L₁ L₂ h₁ h₂ ↦ ?_⟩⟩
  · intro q hq
    rw [Multiset.mem_replicate] at hq
    exact hq.2 ▸ hp.irreducible
  · rw [Multiset.prod_replicate]
    exact Associated.rfl
  · exact prime_factors_unique
      (fun a ha ↦ prime_of_mem_isIrreducibleFactorization_prime_pow hp h₁ ha)
      (fun a ha ↦ prime_of_mem_isIrreducibleFactorization_prime_pow hp h₂ ha)
      (h₁.2.trans h₂.2.symm)

/-- Associated elements are simultaneously absolutely irreducible atoms. -/
theorem Associated.isAbsolutelyIrreducibleAtom_iff {M : Type*} [CommMonoid M]
    {x y : M} (h : Associated x y) :
    IsAbsolutelyIrreducibleAtom x ↔ IsAbsolutelyIrreducibleAtom y := by
  rw [Factorization.isAbsolutelyIrreducibleAtom_iff,
    Factorization.isAbsolutelyIrreducibleAtom_iff]
  refine and_congr ⟨h.irreducible, h.symm.irreducible⟩ ?_
  exact forall_congr' fun n ↦ (h.pow_pow (n := n)).hasUniqueIrreducibleFactorization_iff

/-- Multiplicative equivalences preserve `IsAbsolutelyIrreducibleAtom`. -/
theorem MulEquiv.isAbsolutelyIrreducibleAtom_iff {M N : Type*} [CommMonoid M] [CommMonoid N]
    (e : M ≃* N) {x : M} :
    IsAbsolutelyIrreducibleAtom (e x) ↔ IsAbsolutelyIrreducibleAtom x := by
  rw [Factorization.isAbsolutelyIrreducibleAtom_iff,
    Factorization.isAbsolutelyIrreducibleAtom_iff, MulEquiv.irreducible_iff]
  refine and_congr_right' (forall_congr' fun n ↦ ?_)
  rw [← map_pow]
  exact e.hasUniqueIrreducibleFactorization_iff

/-- Concrete witness on `ℤ`: `2` is an absolutely irreducible atom in `ℤ`. -/
theorem Factorization.isAbsolutelyIrreducibleAtom_two_int :
    IsAbsolutelyIrreducibleAtom (2 : ℤ) :=
  (Int.prime_two).isAbsolutelyIrreducibleAtom

end MathlibDotExtensions
