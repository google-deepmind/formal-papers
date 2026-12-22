module

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic

import Mathlib.Basic.ENNReal.Inv
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat

/-!
# Irreducible Factorizations, Atomic Monoids, Half-Factorial Monoids, and Elasticities

This module develops the arithmetic factorization theory of commutative monoids and commutative
monoids with zero: irreducible factorizations, atomic elements, and factorization length sets
`factorizationLengths x ⊆ ℕ`; the global factorization hierarchy (`IsAtomicMonoid`,
`IsBoundedFactorizationMonoid`, `IsHalfFactorialMonoid`, `IsLengthFactorial`, `WfDvdMonoid`,
`UniqueFactorizationMonoid`, and `IsDedekindDomain`); extended `ℝ≥0∞`-valued element and monoid
elasticities (`elementElasticity`, `monoidElasticity`); invariance under associates and
multiplicative equivalences; and elasticity characterizations of half-factoriality.

## Main declarations

- `IsIrreducibleFactorization`, `IsAtomicElement`, `factorizationLengths`: irreducible
  factorizations, atomic elements, and length sets $\mathsf{L}(x) \subseteq \mathbb{N}$.
- `IsAtomicMonoid`, `IsBoundedFactorizationMonoid`, `IsHalfFactorialMonoid`, `IsLengthFactorial`:
  atomic, bounded factorization, half-factorial, and length-factorial monoids with zero.
- `bfmMaxLength`: `WithTop ℕ`-valued maximum factorization length witnessing ACCP on bounded
  factorization monoids.
- `elementElasticity`, `monoidElasticity`: `ℝ≥0∞`-valued element elasticity $\rho(x)$ and global
  monoid elasticity $\rho(M_0)$.

## References

* William Gasarch, *Fermat's Last Theorem, Schur's Theorem (in Ramsey Theory), and the
  infinitude of the primes*, arXiv:2302.04755 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

section IrreducibleFactorization

variable {M : Type*} [CommMonoid M]

/-- A multiset $L$ of elements of $M$ is an *irreducible factorization* of $x \in M$ if every
$a \in L$ is irreducible and $\prod_{a \in L} a$ is associated to $x$. -/
def IsIrreducibleFactorization (x : M) (L : Multiset M) : Prop :=
  (∀ a ∈ L, Irreducible a) ∧ Associated L.prod x

/-- Unfolding characterization of `IsIrreducibleFactorization x L`: every element of `L` is
irreducible and `L.prod` is associated to `x`. -/
@[grind =] lemma isIrreducibleFactorization_iff {x : M} {L : Multiset M} :
    IsIrreducibleFactorization x L ↔ (∀ a ∈ L, Irreducible a) ∧ Associated L.prod x := Iff.rfl

/-- Associated elements in $M$ admit the exact same irreducible factorizations. -/
lemma Associated.isIrreducibleFactorization_iff {x y : M} (h : Associated x y) {L : Multiset M} :
    IsIrreducibleFactorization x L ↔ IsIrreducibleFactorization y L :=
  and_congr_right' ⟨fun hL ↦ hL.trans h, fun hL ↦ hL.trans h.symm⟩

/-- The empty multiset $0$ factors $x \in M$ into irreducibles if and only if $x$ is a unit. -/
lemma isIrreducibleFactorization_zero_iff {x : M} :
    IsIrreducibleFactorization x 0 ↔ IsUnit x := by
  simp [isIrreducibleFactorization_iff, Associated.comm, associated_one_iff_isUnit]

/-- For any irreducible $x \in M$, the singleton $\{x\}$ is an irreducible factorization of $x$. -/
lemma Irreducible.isIrreducibleFactorization_singleton {x : M} (hx : Irreducible x) :
    IsIrreducibleFactorization x {x} := ⟨by simp [hx], by simp⟩

/-- Every irreducible factorization of a unit $x \in M^\times$ is the empty multiset $0$. -/
lemma IsIrreducibleFactorization.eq_zero_of_isUnit {x : M} {L : Multiset M}
    (hx : IsUnit x) (hL : IsIrreducibleFactorization x L) : L = 0 :=
  Multiset.eq_zero_iff_forall_notMem.mpr fun a ha ↦
    (hL.1 a ha).not_isUnit (isUnit_of_dvd_unit (Multiset.dvd_prod ha) (hL.2.symm.isUnit hx))

/-- Every irreducible factorization of a nonunit $x \notin M^\times$ is nonempty. -/
lemma IsIrreducibleFactorization.ne_zero_of_not_isUnit {x : M} {L : Multiset M}
    (hx : ¬ IsUnit x) (hL : IsIrreducibleFactorization x L) : L ≠ 0 := by
  rintro rfl; exact hx (isIrreducibleFactorization_zero_iff.mp hL)

/-- Every irreducible factorization $L$ of a nonunit $x \notin M^\times$ has $|L| > 0$. -/
lemma IsIrreducibleFactorization.card_pos_of_not_isUnit {x : M} {L : Multiset M}
    (hx : ¬ IsUnit x) (hL : IsIrreducibleFactorization x L) : 0 < L.card :=
  Multiset.card_pos.mpr (hL.ne_zero_of_not_isUnit hx)

/-- Multiplicative equivalences preserve irreducible factorizations of elements. -/
lemma MulEquiv.isIrreducibleFactorization_map_iff {N : Type*} [CommMonoid N]
    (e : M ≃* N) {x : M} {L : Multiset M} :
    IsIrreducibleFactorization (e x) (L.map e) ↔ IsIrreducibleFactorization x L := by
  simp only [isIrreducibleFactorization_iff, Multiset.forall_mem_map_iff,
    MulEquiv.irreducible_iff, ← map_multiset_prod]
  exact and_congr_right' ⟨fun h ↦ by simpa using h.map e.symm, fun h ↦ h.map e⟩

/-- In a nontrivial zero-divisor-free monoid with zero, $0$ has no irreducible factorization. -/
lemma not_isIrreducibleFactorization_zero {M₀ : Type*} [CommMonoidWithZero M₀]
    [NoZeroDivisors M₀] [Nontrivial M₀] (L : Multiset M₀) :
    ¬ IsIrreducibleFactorization (0 : M₀) L := fun ⟨h₁, h₂⟩ ↦
  not_irreducible_zero (h₁ 0 (Multiset.prod_eq_zero_iff.mp (associated_zero_iff.mp h₂)))

/-- There exists a nontrivial commutative monoid with an element admitting an irreducible
factorization (witnessed by $2 \in \mathbb{N}$ factored by $\{2\}$). -/
lemma exists_isIrreducibleFactorization :
    ∃ (M : Type) (_ : CommMonoid M) (_ : Nontrivial M) (x : M) (L : Multiset M),
      IsIrreducibleFactorization x L :=
  ⟨ℕ, inferInstance, inferInstance, 2, {2}, Nat.prime_two.isIrreducibleFactorization_singleton⟩

/-- There exists a nontrivial commutative monoid with an element and a multiset that is not an
irreducible factorization of it (witnessed by $2 \in \mathbb{N}$ and $\emptyset$). -/
lemma exists_not_isIrreducibleFactorization :
    ∃ (M : Type) (_ : CommMonoid M) (_ : Nontrivial M) (x : M) (L : Multiset M),
      ¬ IsIrreducibleFactorization x L :=
  ⟨ℕ, inferInstance, inferInstance, 2, 0,
    isIrreducibleFactorization_zero_iff.not.mpr Nat.prime_two.not_isUnit⟩

/-- An element $x \in M$ is *atomic* if it possesses at least one irreducible factorization. -/
def IsAtomicElement (x : M) : Prop := ∃ L : Multiset M, IsIrreducibleFactorization x L

/-- An element `x : M` is atomic if and only if it admits an irreducible factorization
`L : Multiset M`. -/
@[grind =] lemma isAtomicElement_iff {x : M} :
    IsAtomicElement x ↔ ∃ L : Multiset M, IsIrreducibleFactorization x L := Iff.rfl

/-- Associated elements in $M$ are simultaneously atomic or non-atomic. -/
lemma Associated.isAtomicElement_iff {x y : M} (h : Associated x y) :
    IsAtomicElement x ↔ IsAtomicElement y :=
  exists_congr fun _ ↦ h.isIrreducibleFactorization_iff

/-- Multiplicative equivalences preserve atomicity of elements. -/
lemma MulEquiv.isAtomicElement_iff {N : Type*} [CommMonoid N] (e : M ≃* N) {x : M} :
    IsAtomicElement (e x) ↔ IsAtomicElement x :=
  ⟨fun ⟨L, hL⟩ ↦ ⟨L.map e.symm, e.isIrreducibleFactorization_map_iff.mp
    (by simpa [Multiset.map_map] using hL)⟩,
   fun ⟨L, hL⟩ ↦ ⟨L.map e, e.isIrreducibleFactorization_map_iff.mpr hL⟩⟩

/-- In a nontrivial zero-divisor-free commutative monoid with zero, $0$ is not atomic. -/
lemma not_isAtomicElement_zero {M₀ : Type*} [CommMonoidWithZero M₀] [NoZeroDivisors M₀]
    [Nontrivial M₀] : ¬ IsAtomicElement (0 : M₀) :=
  fun ⟨L, hL⟩ ↦ not_isIrreducibleFactorization_zero L hL

/-- There exists a nontrivial commutative monoid with an atomic element (witnessed by
$2 \in \mathbb{N}$). -/
lemma exists_isAtomicElement :
    ∃ (M : Type) (_ : CommMonoid M) (_ : Nontrivial M) (x : M), IsAtomicElement x :=
  ⟨ℕ, inferInstance, inferInstance, 2, ⟨{2}, Nat.prime_two.isIrreducibleFactorization_singleton⟩⟩

/-- There exists a nontrivial commutative monoid with zero possessing a non-atomic element
(witnessed by $0 \in \mathbb{N}$). -/
lemma exists_not_isAtomicElement :
    ∃ (M₀ : Type) (_ : CommMonoidWithZero M₀) (_ : Nontrivial M₀) (x : M₀), ¬ IsAtomicElement x :=
  ⟨ℕ, inferInstance, inferInstance, 0, not_isAtomicElement_zero⟩

/-- The set $\mathsf{L}(x) \subseteq \mathbb{N}$ of irreducible factorization lengths of $x$. -/
def factorizationLengths (x : M) : Set ℕ :=
  { n : ℕ | ∃ L : Multiset M, IsIrreducibleFactorization x L ∧ L.card = n }

/-- Unfolding equation for `factorizationLengths x`. -/
lemma factorizationLengths_def (x : M) : factorizationLengths x =
    { n : ℕ | ∃ L : Multiset M, IsIrreducibleFactorization x L ∧ L.card = n } := rfl

/-- A natural number `n` belongs to `factorizationLengths x` if and only if `x` admits an
irreducible factorization of cardinality `n`. -/
@[simp, grind =] lemma mem_factorizationLengths_iff {x : M} {n : ℕ} :
    n ∈ factorizationLengths x ↔
      ∃ L : Multiset M, IsIrreducibleFactorization x L ∧ L.card = n := Iff.rfl

/-- The length set $\mathsf{L}(x)$ is nonempty if and only if $x$ is an atomic element. -/
@[simp] lemma factorizationLengths_nonempty_iff {x : M} :
    (factorizationLengths x).Nonempty ↔ IsAtomicElement x :=
  ⟨fun ⟨_, L, hL, _⟩ ↦ ⟨L, hL⟩, fun ⟨L, hL⟩ ↦ ⟨L.card, L, hL, rfl⟩⟩

/-- Associated elements in $M$ have equal factorization length sets. -/
lemma Associated.factorizationLengths_eq {x y : M} (h : Associated x y) :
    factorizationLengths x = factorizationLengths y := by
  ext n; exact exists_congr fun L ↦ and_congr_left fun _ ↦ h.isIrreducibleFactorization_iff

/-- Multiplicative equivalences preserve factorization length sets. -/
@[simp] lemma MulEquiv.factorizationLengths_apply {N : Type*} [CommMonoid N]
    (e : M ≃* N) (x : M) : factorizationLengths (e x) = factorizationLengths x := by
  ext n; simp only [mem_factorizationLengths_iff]
  exact ⟨fun ⟨L, hL, hcard⟩ ↦ ⟨L.map e.symm, e.isIrreducibleFactorization_map_iff.mp
      (by simpa [Multiset.map_map] using hL), by simpa using hcard⟩,
    fun ⟨L, hL, hcard⟩ ↦ ⟨L.map e, e.isIrreducibleFactorization_map_iff.mpr hL,
      by simpa using hcard⟩⟩

/-- In a nontrivial zero-divisor-free commutative monoid with zero, $\mathsf{L}(0) = \emptyset$. -/
@[simp] lemma factorizationLengths_zero {M₀ : Type*} [CommMonoidWithZero M₀] [NoZeroDivisors M₀]
    [Nontrivial M₀] : factorizationLengths (0 : M₀) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨L, hL, _⟩ ↦ not_isIrreducibleFactorization_zero L hL

/-- Every factorization length $n \in \mathsf{L}(x)$ of a nonunit $x \notin M^\times$ is
positive. -/
lemma pos_of_mem_factorizationLengths {x : M} (hx : ¬ IsUnit x) {n : ℕ}
    (hn : n ∈ factorizationLengths x) : 0 < n := by
  rcases hn with ⟨L, hL, rfl⟩; exact hL.card_pos_of_not_isUnit hx

/-- Every unit $x \in M^\times$ has factorization length set $\mathsf{L}(x) = \{0\}$. -/
lemma IsUnit.factorizationLengths_eq {x : M} (hx : IsUnit x) : factorizationLengths x = {0} := by
  ext n; simp only [mem_factorizationLengths_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨L, hL, hcard⟩ ↦ by rw [← hcard, hL.eq_zero_of_isUnit hx, Multiset.card_zero],
    fun hn ↦ ⟨0, isIrreducibleFactorization_zero_iff.mpr hx, hn.symm⟩⟩

/-- The multiplicative identity $1 \in M$ has factorization length set $\mathsf{L}(1) = \{0\}$. -/
@[simp] lemma factorizationLengths_one : factorizationLengths (1 : M) = {0} :=
  isUnit_one.factorizationLengths_eq

/-- Every irreducible element $x \in M$ has factorization length set $\mathsf{L}(x) = \{1\}$. -/
lemma Irreducible.factorizationLengths_eq {x : M} (hx : Irreducible x) :
    factorizationLengths x = {1} := by
  ext n; simp only [mem_factorizationLengths_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨L, hL, hcard⟩ ↦ ?_,
    fun hn ↦ ⟨{x}, hx.isIrreducibleFactorization_singleton, by simp [hn]⟩⟩
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (hL.ne_zero_of_not_isUnit hx.not_isUnit)
  obtain ⟨L', rfl⟩ := Multiset.exists_cons_of_mem ha
  have hprod : Irreducible (a * L'.prod) := Multiset.prod_cons a L' ▸ hL.2.symm.irreducible hx
  have hu := (hprod.isUnit_or_isUnit rfl).resolve_left
    (hL.1 a (Multiset.mem_cons_self a L')).not_isUnit
  have hL' : L' = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun b hb ↦
    (hL.1 b (Multiset.mem_cons_of_mem hb)).not_isUnit (isUnit_of_dvd_unit (Multiset.dvd_prod hb) hu)
  simp [← hcard, hL']

/-- Superadditivity of length sets: $n \in \mathsf{L}(x)$ and $m \in \mathsf{L}(y)$ imply
$n + m \in \mathsf{L}(xy)$. -/
lemma add_mem_factorizationLengths_mul {x y : M} {n m : ℕ}
    (hn : n ∈ factorizationLengths x) (hm : m ∈ factorizationLengths y) :
    n + m ∈ factorizationLengths (x * y) := by
  rcases hn with ⟨L₁, h₁, rfl⟩; rcases hm with ⟨L₂, h₂, rfl⟩
  exact ⟨L₁ + L₂, ⟨fun a ha ↦ (Multiset.mem_add.mp ha).elim (h₁.1 a) (h₂.1 a),
    Multiset.prod_add L₁ L₂ ▸ h₁.2.mul_mul h₂.2⟩, Multiset.card_add L₁ L₂⟩

end IrreducibleFactorization

section FactorizationClasses

/-- A commutative monoid with zero $M_0$ is *atomic* if every nonzero nonunit element admits an
irreducible factorization. -/
class IsAtomicMonoid (M₀ : Type*) [CommMonoidWithZero M₀] : Prop where
  /-- Every nonzero nonunit element $a \in M_0$ admits an irreducible factorization. -/
  exists_factors : ∀ a : M₀, a ≠ 0 → ¬ IsUnit a → IsAtomicElement a

/-- A commutative monoid with zero $M_0$ is a *bounded factorization monoid* if it is atomic and
every nonzero nonunit has bounded factorization lengths. -/
class IsBoundedFactorizationMonoid (M₀ : Type*) [CommMonoidWithZero M₀] : Prop
    extends IsAtomicMonoid M₀ where
  /-- For every nonzero nonunit $a \in M_0$, $\mathsf{L}(a)$ is bounded above. -/
  bddAbove_factorizationLengths : ∀ a : M₀, a ≠ 0 → ¬ IsUnit a → BddAbove (factorizationLengths a)

/-- An atomic monoid with zero $M_0$ is *half-factorial* if any two multisets of irreducibles with
equal products have equal cardinality. -/
class IsHalfFactorialMonoid (M₀ : Type*) [CommMonoidWithZero M₀] : Prop
    extends IsAtomicMonoid M₀ where
  /-- Multisets of irreducibles in $M_0$ with equal products have equal cardinality. -/
  card_eq_card_of_irreducible_prod_eq :
    ∀ ⦃L₁ L₂ : Multiset M₀⦄, (∀ p ∈ L₁, Irreducible p) → (∀ q ∈ L₂, Irreducible q) →
      L₁.prod = L₂.prod → L₁.card = L₂.card

/-- An atomic monoid with zero $M_0$ is *length-factorial* if multisets of irreducibles of equal
cardinality and associated products match up to `Multiset.Rel Associated`. -/
class IsLengthFactorial (M₀ : Type*) [CommMonoidWithZero M₀] : Prop
    extends IsAtomicMonoid M₀ where
  /-- Multisets of irreducibles of equal length and associated products match up to associates. -/
  rel_associated_of_card_eq :
    ∀ ⦃f g : Multiset M₀⦄, (∀ x ∈ f, Irreducible x) → (∀ y ∈ g, Irreducible y) →
      f.card = g.card → Associated f.prod g.prod → Multiset.Rel Associated f g

variable {M₀ : Type*} [CommMonoidWithZero M₀]

/-- A commutative monoid with zero `M₀` is atomic if and only if every nonzero nonunit element is
atomic. -/
@[grind =] lemma isAtomicMonoid_iff :
    IsAtomicMonoid M₀ ↔ ∀ a : M₀, a ≠ 0 → ¬ IsUnit a → IsAtomicElement a :=
  ⟨fun h ↦ h.exists_factors, fun h ↦ ⟨h⟩⟩

/-- Multiplicative equivalences between commutative monoids with zero preserve `IsAtomicMonoid`. -/
lemma MulEquiv.isAtomicMonoid_iff {N₀ : Type*} [CommMonoidWithZero N₀] (e : M₀ ≃* N₀) :
    IsAtomicMonoid M₀ ↔ IsAtomicMonoid N₀ := by
  rw [_root_.isAtomicMonoid_iff, _root_.isAtomicMonoid_iff]
  exact ⟨fun h b hb0 hbu ↦ e.symm.isAtomicElement_iff.mp
      (h (e.symm b) ((map_ne_zero_iff e.symm e.symm.injective).mpr hb0)
        (mt (MulEquiv.isUnit_map e.symm).mp hbu)),
    fun h a ha0 hau ↦ e.isAtomicElement_iff.mp
      (h (e a) ((map_ne_zero_iff e e.injective).mpr ha0)
        (mt (MulEquiv.isUnit_map e).mp hau))⟩

/-- Every nonzero element $a \ne 0$ of an atomic monoid with zero is atomic. -/
lemma IsAtomicMonoid.isAtomicElement [IsAtomicMonoid M₀] {a : M₀} (ha : a ≠ 0) :
    IsAtomicElement a := by
  classical exact if hu : IsUnit a then ⟨0, isIrreducibleFactorization_zero_iff.mpr hu⟩
    else IsAtomicMonoid.exists_factors a ha hu

/-- In an atomic monoid with zero, $\mathsf{L}(x)$ is nonempty for every $x \ne 0$. -/
lemma IsAtomicMonoid.factorizationLengths_nonempty [IsAtomicMonoid M₀] {x : M₀} (hx : x ≠ 0) :
    (factorizationLengths x).Nonempty :=
  factorizationLengths_nonempty_iff.mpr (IsAtomicMonoid.isAtomicElement hx)

/-- In an atomic monoid with zero, $\inf \mathsf{L}(x)$ is the least element of $\mathsf{L}(x)$ for
every $x \ne 0$. -/
lemma IsAtomicMonoid.isLeast_sInf_factorizationLengths [IsAtomicMonoid M₀] {x : M₀} (hx : x ≠ 0) :
    IsLeast (factorizationLengths x) (sInf (factorizationLengths x)) :=
  ⟨Nat.sInf_mem (IsAtomicMonoid.factorizationLengths_nonempty hx), fun _ ↦ Nat.sInf_le⟩

namespace WfDvdMonoid

/-- Every `WfDvdMonoid` (monoid satisfying ACCP) is an atomic monoid. -/
instance instIsAtomicMonoid [WfDvdMonoid M₀] : IsAtomicMonoid M₀ where
  exists_factors a ha _ := WfDvdMonoid.exists_factors a ha

end WfDvdMonoid

private lemma card_le_card_normalizedFactors_span {R : Type*} [CommRing R] [IsDedekindDomain R]
    {L : Multiset R} (hL : ∀ p ∈ L, Irreducible p) :
    L.card ≤
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({L.prod} : Set R))).card := by
  induction L using Multiset.induction_on with
  | empty => exact Nat.zero_le _
  | cons p s ih =>
    have hp : Irreducible p := hL p (Multiset.mem_cons_self p s)
    have hs : ∀ q ∈ s, Irreducible q := fun q hq ↦ hL q (Multiset.mem_cons_of_mem hq)
    have hpI0 : Ideal.span ({p} : Set R) ≠ 0 := by
      rw [Submodule.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]; exact hp.ne_zero
    have hs0 : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h0 ↦ (hs 0 h0).ne_zero rfl)
    have hsI0 : Ideal.span ({s.prod} : Set R) ≠ 0 := by
      rw [Submodule.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]; exact hs0
    obtain ⟨P, hP⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors hpI0
      (mt Ideal.isUnit_iff.mp (mt Ideal.span_singleton_eq_top.mp hp.not_isUnit))
    have hp_pos : 0 < (UniqueFactorizationMonoid.normalizedFactors
        (Ideal.span ({p} : Set R))).card := Multiset.card_pos_iff_exists_mem.mpr ⟨P, hP⟩
    rw [Multiset.prod_cons, ← Ideal.span_singleton_mul_span_singleton,
      UniqueFactorizationMonoid.normalizedFactors_mul hpI0 hsI0, Multiset.card_add,
      Multiset.card_cons]
    have hih := ih hs; omega

namespace IsDedekindDomain

/-- Every Dedekind domain is a bounded factorization monoid, with factorization lengths of any
nonzero $a \in R$ bounded by the number of prime-ideal factors of $a R$ counted with
multiplicity. -/
instance instIsBoundedFactorizationMonoid {R : Type*} [CommRing R]
    [IsDedekindDomain R] : IsBoundedFactorizationMonoid R where
  bddAbove_factorizationLengths a _ _ :=
    ⟨(UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({a} : Set R))).card, by
      rintro _ ⟨L, ⟨hL₁, hL₂⟩, rfl⟩
      rw [← Ideal.span_singleton_eq_span_singleton.mpr hL₂]
      exact card_le_card_normalizedFactors_span hL₁⟩

end IsDedekindDomain

/-- A commutative monoid with zero `M₀` is a bounded factorization monoid if and only if it is
atomic and every nonzero nonunit has a bounded factorization length set. -/
@[grind =] lemma isBoundedFactorizationMonoid_iff :
    IsBoundedFactorizationMonoid M₀ ↔
      IsAtomicMonoid M₀ ∧ ∀ a : M₀, a ≠ 0 → ¬ IsUnit a → BddAbove (factorizationLengths a) :=
  ⟨fun h ↦ ⟨h.toIsAtomicMonoid, h.bddAbove_factorizationLengths⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsAtomicMonoid := h₁, bddAbove_factorizationLengths := h₂ }⟩

/-- Multiplicative equivalences between commutative monoids with zero preserve
`IsBoundedFactorizationMonoid`. -/
lemma MulEquiv.isBoundedFactorizationMonoid_iff {N₀ : Type*} [CommMonoidWithZero N₀]
    (e : M₀ ≃* N₀) : IsBoundedFactorizationMonoid M₀ ↔ IsBoundedFactorizationMonoid N₀ := by
  rw [_root_.isBoundedFactorizationMonoid_iff, _root_.isBoundedFactorizationMonoid_iff,
    e.isAtomicMonoid_iff]
  exact and_congr_right' ⟨fun h b hb0 hbu ↦ e.symm.factorizationLengths_apply b ▸
      h (e.symm b) ((map_ne_zero_iff e.symm e.symm.injective).mpr hb0)
        (mt (MulEquiv.isUnit_map e.symm).mp hbu),
    fun h a ha0 hau ↦ e.factorizationLengths_apply a ▸
      h (e a) ((map_ne_zero_iff e e.injective).mpr ha0)
        (mt (MulEquiv.isUnit_map e).mp hau)⟩

/-- In a bounded factorization monoid with zero, $\mathsf{L}(a)$ is bounded above for every
$a \ne 0$. -/
lemma IsBoundedFactorizationMonoid.bddAbove_factorizationLengths_of_ne_zero
    [IsBoundedFactorizationMonoid M₀] {a : M₀} (ha : a ≠ 0) :
    BddAbove (factorizationLengths a) := by
  classical exact if hu : IsUnit a then Set.Finite.bddAbove (by simp [hu.factorizationLengths_eq])
    else IsBoundedFactorizationMonoid.bddAbove_factorizationLengths a ha hu

/-- In a bounded factorization monoid with zero, $\mathsf{L}(x)$ is finite for every $x \ne 0$. -/
lemma IsBoundedFactorizationMonoid.finite_factorizationLengths
    [IsBoundedFactorizationMonoid M₀] {x : M₀} (hx : x ≠ 0) : (factorizationLengths x).Finite :=
  Set.finite_iff_bddAbove.mpr
    (IsBoundedFactorizationMonoid.bddAbove_factorizationLengths_of_ne_zero hx)

/-- In a bounded factorization monoid with zero, $\sup \mathsf{L}(x)$ is the greatest element of
$\mathsf{L}(x)$ for every $x \ne 0$. -/
lemma IsBoundedFactorizationMonoid.isGreatest_sSup_factorizationLengths
    [IsBoundedFactorizationMonoid M₀] {x : M₀} (hx : x ≠ 0) :
    IsGreatest (factorizationLengths x) (sSup (factorizationLengths x)) :=
  have hbdd := IsBoundedFactorizationMonoid.bddAbove_factorizationLengths_of_ne_zero hx
  ⟨Nat.sSup_mem (IsAtomicMonoid.factorizationLengths_nonempty hx) hbdd,
    fun _ hn ↦ le_csSup hbdd hn⟩

/-- In a bounded factorization monoid with zero, $1 \le \inf \mathsf{L}(x)$ for every nonzero
nonunit $x \in M_0$. -/
theorem IsBoundedFactorizationMonoid.one_le_sInf_factorizationLengths
    [IsBoundedFactorizationMonoid M₀] {x : M₀} (hx0 : x ≠ 0) (hxu : ¬ IsUnit x) :
    1 ≤ sInf (factorizationLengths x) :=
  pos_of_mem_factorizationLengths hxu (IsAtomicMonoid.isLeast_sInf_factorizationLengths hx0).1

/-- In a bounded factorization monoid with zero, $\inf \mathsf{L}(x) \le \sup \mathsf{L}(x)$ for
every $x \ne 0$. -/
theorem IsBoundedFactorizationMonoid.sInf_le_sSup_factorizationLengths
    [IsBoundedFactorizationMonoid M₀] {x : M₀} (hx : x ≠ 0) :
    sInf (factorizationLengths x) ≤ sSup (factorizationLengths x) :=
  (IsAtomicMonoid.isLeast_sInf_factorizationLengths hx).2
    (IsBoundedFactorizationMonoid.isGreatest_sSup_factorizationLengths hx).1

/-- `WithTop`-valued length bound mapping $0$ to $\top$ and $a \ne 0$ to $\sup \mathsf{L}(a)$. -/
noncomputable def bfmMaxLength (a : M₀) : WithTop ℕ := by
  classical exact if a = 0 then ⊤ else ↑(sSup (factorizationLengths a))

/-- Unfolding equation for `bfmMaxLength a`. -/
lemma bfmMaxLength_def (a : M₀) : bfmMaxLength a =
    @ite (WithTop ℕ) (a = 0) (Classical.propDecidable _) ⊤ ↑(sSup (factorizationLengths a)) := (rfl)

/-- The maximum factorization length of $0$ is $\top$. -/
@[simp] lemma bfmMaxLength_zero : bfmMaxLength (0 : M₀) = ⊤ := by simp [bfmMaxLength]

/-- For every nonzero $a \in M_0$, `bfmMaxLength a` equals $\sup \mathsf{L}(a)$ coerced to
`WithTop ℕ`. -/
@[simp] lemma bfmMaxLength_of_ne_zero {a : M₀} (ha : a ≠ 0) :
    bfmMaxLength a = ↑(sSup (factorizationLengths a)) := by simp [bfmMaxLength, ha]

namespace IsBoundedFactorizationMonoid

/-- Every bounded factorization monoid with zero satisfies ACCP (`WfDvdMonoid`). -/
instance instWfDvdMonoid [IsBoundedFactorizationMonoid M₀] :
    WfDvdMonoid M₀ := by
  refine Subrelation.wf (r := InvImage (· < ·) bfmMaxLength) (fun {a b} h ↦ ?_)
    (InvImage.wf bfmMaxLength wellFounded_lt)
  rw [InvImage]; have ha : a ≠ 0 := h.1
  by_cases hb : b = 0
  · simp [ha, hb]
  · rcases h with ⟨_, x, hxu, rfl⟩
    obtain ⟨L, hL⟩ := IsAtomicMonoid.exists_factors x (right_ne_zero_of_mul hb) hxu
    have hm : L.card ∈ factorizationLengths x := ⟨L, hL, rfl⟩
    have hm_pos := pos_of_mem_factorizationLengths hxu hm
    have hmem_a := (IsBoundedFactorizationMonoid.isGreatest_sSup_factorizationLengths ha).1
    have hle := (IsBoundedFactorizationMonoid.isGreatest_sSup_factorizationLengths hb).2
      (add_mem_factorizationLengths_mul hmem_a hm)
    have hlt : sSup (factorizationLengths a) < sSup (factorizationLengths (a * x)) := by omega
    simp [ha, hb, hlt]

end IsBoundedFactorizationMonoid

/-- A commutative monoid with zero `M₀` is half-factorial if and only if it is atomic and any two
multisets of irreducibles with equal products have equal cardinality. -/
@[grind =] lemma isHalfFactorialMonoid_iff :
    IsHalfFactorialMonoid M₀ ↔ IsAtomicMonoid M₀ ∧
      ∀ ⦃L₁ L₂ : Multiset M₀⦄, (∀ p ∈ L₁, Irreducible p) → (∀ q ∈ L₂, Irreducible q) →
        L₁.prod = L₂.prod → L₁.card = L₂.card :=
  ⟨fun h ↦ ⟨h.toIsAtomicMonoid, h.card_eq_card_of_irreducible_prod_eq⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsAtomicMonoid := h₁, card_eq_card_of_irreducible_prod_eq := h₂ }⟩

/-- In a half-factorial monoid, multisets of irreducibles with associated products have equal
cardinality. -/
lemma IsHalfFactorialMonoid.card_eq_card_of_associated_prod [IsHalfFactorialMonoid M₀]
    {L₁ L₂ : Multiset M₀} (h₁ : ∀ p ∈ L₁, Irreducible p) (h₂ : ∀ q ∈ L₂, Irreducible q)
    (hprod : Associated L₁.prod L₂.prod) : L₁.card = L₂.card := by
  rcases L₁.empty_or_exists_mem with rfl | ⟨a, ha⟩
  · rw [IsIrreducibleFactorization.eq_zero_of_isUnit isUnit_one ⟨h₂, by simpa using hprod.symm⟩]
  · obtain ⟨u, hu⟩ := hprod; obtain ⟨L₀, rfl⟩ := Multiset.exists_cons_of_mem ha
    have h₁' : ∀ p ∈ (a * u) ::ₘ L₀, Irreducible p := fun p hp ↦ (Multiset.mem_cons.mp hp).elim
      (fun hpa ↦ hpa ▸ (associated_mul_unit_left a u u.isUnit).symm.irreducible (h₁ a ha))
      (fun hp₀ ↦ h₁ p (Multiset.mem_cons_of_mem hp₀))
    simpa using IsHalfFactorialMonoid.card_eq_card_of_irreducible_prod_eq h₁' h₂
      (by rw [Multiset.prod_cons, mul_right_comm, ← Multiset.prod_cons, hu])

/-- Multiplicative equivalences between commutative monoids with zero preserve
`IsHalfFactorialMonoid`. -/
lemma MulEquiv.isHalfFactorialMonoid_iff {N₀ : Type*} [CommMonoidWithZero N₀] (e : M₀ ≃* N₀) :
    IsHalfFactorialMonoid M₀ ↔ IsHalfFactorialMonoid N₀ := by
  rw [_root_.isHalfFactorialMonoid_iff, _root_.isHalfFactorialMonoid_iff, e.isAtomicMonoid_iff]
  refine and_congr_right' ⟨fun h L₁ L₂ h₁ h₂ hprod ↦ ?_, fun h L₁ L₂ h₁ h₂ hprod ↦ ?_⟩
  · simpa using h (L₁ := L₁.map e.symm) (L₂ := L₂.map e.symm)
      (by simpa [Multiset.forall_mem_map_iff, MulEquiv.irreducible_iff] using h₁)
      (by simpa [Multiset.forall_mem_map_iff, MulEquiv.irreducible_iff] using h₂)
      (by simpa [map_multiset_prod] using congrArg e.symm hprod)
  · simpa using h (L₁ := L₁.map e) (L₂ := L₂.map e)
      (by simpa [Multiset.forall_mem_map_iff, MulEquiv.irreducible_iff] using h₁)
      (by simpa [Multiset.forall_mem_map_iff, MulEquiv.irreducible_iff] using h₂)
      (by simpa [map_multiset_prod] using congrArg e hprod)

/-- In a half-factorial monoid with zero, $|\mathsf{L}(x)| \le 1$ for every $x \in M_0$. -/
lemma IsHalfFactorialMonoid.subsingleton_factorizationLengths [IsHalfFactorialMonoid M₀] (x : M₀) :
    (factorizationLengths x).Subsingleton := by
  rintro _ ⟨L₁, h₁, rfl⟩ _ ⟨L₂, h₂, rfl⟩
  exact IsHalfFactorialMonoid.card_eq_card_of_associated_prod h₁.1 h₂.1 (h₁.2.trans h₂.2.symm)

namespace IsHalfFactorialMonoid

/-- Every half-factorial monoid with zero is a bounded factorization monoid. -/
instance instIsBoundedFactorizationMonoid [IsHalfFactorialMonoid M₀] :
    IsBoundedFactorizationMonoid M₀ where
  bddAbove_factorizationLengths a _ _ :=
    (IsHalfFactorialMonoid.subsingleton_factorizationLengths a).finite.bddAbove

end IsHalfFactorialMonoid

/-- A commutative monoid with zero `M₀` is length-factorial if and only if it is atomic and any
two multisets of irreducibles with equal cardinality and associated products are elementwise
associated. -/
@[grind =] lemma isLengthFactorial_iff :
    IsLengthFactorial M₀ ↔ IsAtomicMonoid M₀ ∧
      ∀ ⦃f g : Multiset M₀⦄, (∀ x ∈ f, Irreducible x) → (∀ y ∈ g, Irreducible y) →
        f.card = g.card → Associated f.prod g.prod → Multiset.Rel Associated f g :=
  ⟨fun h ↦ ⟨h.toIsAtomicMonoid, h.rel_associated_of_card_eq⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsAtomicMonoid := h₁, rel_associated_of_card_eq := h₂ }⟩

private lemma rel_associated_of_map_symm {N₀ : Type*} [CommMonoidWithZero N₀] (e : M₀ ≃* N₀)
    {f g : Multiset N₀} (h : Multiset.Rel Associated (f.map e.symm) (g.map e.symm)) :
    Multiset.Rel Associated f g :=
  (Multiset.rel_map.mp h).mono fun _ _ _ _ ha ↦ by simpa using ha.map e

/-- Multiplicative equivalences between commutative monoids with zero preserve
`IsLengthFactorial`. -/
lemma MulEquiv.isLengthFactorial_iff {N₀ : Type*} [CommMonoidWithZero N₀] (e : M₀ ≃* N₀) :
    IsLengthFactorial M₀ ↔ IsLengthFactorial N₀ := by
  rw [_root_.isLengthFactorial_iff, _root_.isLengthFactorial_iff, e.isAtomicMonoid_iff]
  refine and_congr_right' ⟨fun h f g hf hg hcard hprod ↦ rel_associated_of_map_symm e (h
      (by simpa [Multiset.forall_mem_map_iff, MulEquiv.irreducible_iff] using hf)
      (by simpa [Multiset.forall_mem_map_iff, MulEquiv.irreducible_iff] using hg)
      (by simpa using hcard) (by simpa [← map_multiset_prod] using hprod.map e.symm)),
    fun h f g hf hg hcard hprod ↦ rel_associated_of_map_symm e.symm (h
      (by simpa [Multiset.forall_mem_map_iff, MulEquiv.irreducible_iff] using hf)
      (by simpa [Multiset.forall_mem_map_iff, MulEquiv.irreducible_iff] using hg)
      (by simpa using hcard) (by simpa [← map_multiset_prod] using hprod.map e))⟩

namespace UniqueFactorizationMonoid

/-- Every `UniqueFactorizationMonoid` is an `IsHalfFactorialMonoid`. -/
instance instIsHalfFactorialMonoid [UniqueFactorizationMonoid M₀] :
    IsHalfFactorialMonoid M₀ where
  card_eq_card_of_irreducible_prod_eq _ _ h₁ h₂ hprod :=
    Multiset.card_eq_card_of_rel (UniqueFactorizationMonoid.factors_unique h₁ h₂ (by rw [hprod]))

/-- Every `UniqueFactorizationMonoid` is length-factorial. -/
instance instIsLengthFactorial [UniqueFactorizationMonoid M₀] :
    IsLengthFactorial M₀ where
  exists_factors := IsAtomicMonoid.exists_factors
  rel_associated_of_card_eq _ _ hf hg _ hprod :=
    UniqueFactorizationMonoid.factors_unique hf hg hprod

end UniqueFactorizationMonoid
/-- A cancellative monoid with zero is a `UniqueFactorizationMonoid` iff it is both half-factorial
and length-factorial. -/
theorem uniqueFactorizationMonoid_iff_isHalfFactorialMonoid_and_isLengthFactorial
    [IsCancelMulZero M₀] :
    UniqueFactorizationMonoid M₀ ↔ IsHalfFactorialMonoid M₀ ∧ IsLengthFactorial M₀ :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨hHFM, hLFM⟩ ↦
    { irreducible_iff_prime := fun {p} ↦ irreducible_iff_prime_of_existsUnique_irreducible_factors
        (fun a ha ↦ @IsAtomicMonoid.isAtomicElement M₀ _ hHFM.toIsAtomicMonoid a ha)
        (fun _ _ hf hg hprod ↦ hLFM.rel_associated_of_card_eq hf hg
          (hHFM.card_eq_card_of_associated_prod hf hg hprod) hprod) p }⟩

/-- $\mathbb{Z}/6\mathbb{Z}$ is not an atomic monoid, since $2$ has no irreducible factorization. -/
lemma not_isAtomicMonoid_zmod_six : ¬ IsAtomicMonoid (ZMod 6) := by
  intro h; have h2u : ¬ IsUnit (2 : ZMod 6) := by decide
  obtain ⟨L, hL⟩ := h.exists_factors 2 (by decide) h2u
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (hL.ne_zero_of_not_isUnit h2u)
  have hx := hL.1 a ha; have hcube : ∀ y : ZMod 6, y = y * (y * y) := by decide
  exact (hx.isUnit_or_isUnit (hcube a)).elim hx.not_isUnit
    (fun hu ↦ hx.not_isUnit (isUnit_of_mul_isUnit_left hu))

/-- There exists a nontrivial atomic commutative monoid with zero (witnessed by $\mathbb{N}$). -/
lemma exists_isAtomicMonoid :
    ∃ (M₀ : Type) (_ : CommMonoidWithZero M₀) (_ : Nontrivial M₀), IsAtomicMonoid M₀ :=
  ⟨ℕ, inferInstance, inferInstance, inferInstance⟩

/-- There exists a nontrivial commutative monoid with zero that is not atomic (witnessed by
$\mathbb{Z}/6\mathbb{Z}$). -/
lemma exists_not_isAtomicMonoid :
    ∃ (M₀ : Type) (_ : CommMonoidWithZero M₀) (_ : Nontrivial M₀), ¬ IsAtomicMonoid M₀ :=
  ⟨ZMod 6, inferInstance, ⟨⟨0, 1, by decide⟩⟩, not_isAtomicMonoid_zmod_six⟩

/-- There exists a nontrivial bounded factorization monoid with zero (witnessed by $\mathbb{N}$). -/
lemma exists_isBoundedFactorizationMonoid :
    ∃ (M₀ : Type) (_ : CommMonoidWithZero M₀) (_ : Nontrivial M₀),
      IsBoundedFactorizationMonoid M₀ := ⟨ℕ, inferInstance, inferInstance, inferInstance⟩

/-- There exists a nontrivial commutative monoid with zero that is not a bounded factorization
monoid (witnessed by $\mathbb{Z}/6\mathbb{Z}$). -/
lemma exists_not_isBoundedFactorizationMonoid :
    ∃ (M₀ : Type) (_ : CommMonoidWithZero M₀) (_ : Nontrivial M₀),
      ¬ IsBoundedFactorizationMonoid M₀ :=
  ⟨ZMod 6, inferInstance, ⟨⟨0, 1, by decide⟩⟩,
    fun h ↦ not_isAtomicMonoid_zmod_six h.toIsAtomicMonoid⟩

/-- There exists a nontrivial half-factorial monoid with zero (witnessed by $\mathbb{N}$). -/
lemma exists_isHalfFactorialMonoid :
    ∃ (M₀ : Type) (_ : CommMonoidWithZero M₀) (_ : Nontrivial M₀), IsHalfFactorialMonoid M₀ :=
  ⟨ℕ, inferInstance, inferInstance, inferInstance⟩

/-- There exists a nontrivial commutative monoid with zero that is not half-factorial (witnessed by
$\mathbb{Z}/6\mathbb{Z}$). -/
lemma exists_not_isHalfFactorialMonoid :
    ∃ (M₀ : Type) (_ : CommMonoidWithZero M₀) (_ : Nontrivial M₀), ¬ IsHalfFactorialMonoid M₀ :=
  ⟨ZMod 6, inferInstance, ⟨⟨0, 1, by decide⟩⟩,
    fun h ↦ not_isAtomicMonoid_zmod_six h.toIsAtomicMonoid⟩

/-- There exists a nontrivial length-factorial monoid with zero (witnessed by $\mathbb{N}$). -/
lemma exists_isLengthFactorial :
    ∃ (M₀ : Type) (_ : CommMonoidWithZero M₀) (_ : Nontrivial M₀), IsLengthFactorial M₀ :=
  ⟨ℕ, inferInstance, inferInstance, inferInstance⟩

/-- There exists a nontrivial commutative monoid with zero that is not length-factorial (witnessed
by $\mathbb{Z}/6\mathbb{Z}$). -/
lemma exists_not_isLengthFactorial :
    ∃ (M₀ : Type) (_ : CommMonoidWithZero M₀) (_ : Nontrivial M₀), ¬ IsLengthFactorial M₀ :=
  ⟨ZMod 6, inferInstance, ⟨⟨0, 1, by decide⟩⟩,
    fun h ↦ not_isAtomicMonoid_zmod_six h.toIsAtomicMonoid⟩

end FactorizationClasses

section Elasticity

open scoped ENNReal

/-- Element elasticity $\rho(x) := \sup_{n, m \in \mathsf{L}(x)} (n / m)$ in `ℝ≥0∞`. -/
noncomputable def elementElasticity {M : Type*} [CommMonoid M] (x : M) : ℝ≥0∞ :=
  ⨆ n ∈ factorizationLengths x, ⨆ m ∈ factorizationLengths x, (n : ℝ≥0∞) / (m : ℝ≥0∞)

/-- Unfolding equation for `elementElasticity x`. -/
lemma elementElasticity_def {M : Type*} [CommMonoid M] (x : M) : elementElasticity x =
    ⨆ n ∈ factorizationLengths x, ⨆ m ∈ factorizationLengths x, (n : ℝ≥0∞) / (m : ℝ≥0∞) := rfl

/-- Global elasticity $\rho(M_0) \in [0, \infty]$ over all nonzero nonunits $x \in M_0$. -/
noncomputable def monoidElasticity (M₀ : Type*) [CommMonoidWithZero M₀] : ℝ≥0∞ :=
  ⨆ (x : M₀) (_ : x ≠ 0) (_ : ¬ IsUnit x), elementElasticity x

/-- Unfolding equation for `monoidElasticity M₀`. -/
lemma monoidElasticity_def (M₀ : Type*) [CommMonoidWithZero M₀] :
    monoidElasticity M₀ = ⨆ (x : M₀) (_ : x ≠ 0) (_ : ¬ IsUnit x), elementElasticity x := rfl

/-- Upper-bound characterization of `elementElasticity x` in `ℝ≥0∞`: $\rho(x) \le c$ if and only if
$n / m \le c$ for all $n, m \in \mathsf{L}(x)$. -/
lemma elementElasticity_le_iff {M : Type*} [CommMonoid M] {x : M} {c : ℝ≥0∞} :
    elementElasticity x ≤ c ↔
      ∀ n ∈ factorizationLengths x, ∀ m ∈ factorizationLengths x, (n : ℝ≥0∞) / (m : ℝ≥0∞) ≤ c := by
  simp [elementElasticity_def]

/-- Every ratio $n / m$ of lengths $n, m \in \mathsf{L}(x)$ is bounded above by
`elementElasticity x`. -/
lemma div_le_elementElasticity {M : Type*} [CommMonoid M] {x : M} {n m : ℕ}
    (hn : n ∈ factorizationLengths x) (hm : m ∈ factorizationLengths x) :
    (n : ℝ≥0∞) / (m : ℝ≥0∞) ≤ elementElasticity x :=
  elementElasticity_le_iff.mp le_rfl n hn m hm

/-- Associated elements in a commutative monoid have equal element elasticity. -/
lemma Associated.elementElasticity_eq {M : Type*} [CommMonoid M] {x y : M} (h : Associated x y) :
    elementElasticity x = elementElasticity y := by
  simp [elementElasticity_def, h.factorizationLengths_eq]

/-- Multiplicative equivalences between commutative monoids preserve element elasticities. -/
@[simp] theorem MulEquiv.elementElasticity_apply {M N : Type*} [CommMonoid M] [CommMonoid N]
    (e : M ≃* N) (x : M) : elementElasticity (e x) = elementElasticity x := by
  simp [elementElasticity_def, e.factorizationLengths_apply]

/-- Every unit $x \in M^\times$ has element elasticity $\rho(x) = 0$. -/
lemma IsUnit.elementElasticity_eq_zero {M : Type*} [CommMonoid M] {x : M} (hx : IsUnit x) :
    elementElasticity x = 0 := by simp [elementElasticity_def, hx.factorizationLengths_eq]

/-- In a zero-divisor-free commutative monoid with zero, $\rho(0) = 0$. -/
@[simp] lemma elementElasticity_zero {M₀ : Type*} [CommMonoidWithZero M₀] [NoZeroDivisors M₀] :
    elementElasticity (0 : M₀) = 0 := by
  rcases subsingleton_or_nontrivial M₀ with _ | _
  · exact (Subsingleton.elim (0 : M₀) 1 ▸ isUnit_one).elementElasticity_eq_zero
  · simp [elementElasticity_def, factorizationLengths_zero]

/-- The multiplicative identity $1 \in M$ has element elasticity $\rho(1) = 0$. -/
@[simp] lemma elementElasticity_one {M : Type*} [CommMonoid M] : elementElasticity (1 : M) = 0 :=
  isUnit_one.elementElasticity_eq_zero

/-- Every irreducible element $x \in M$ has element elasticity $\rho(x) = 1$. -/
lemma Irreducible.elementElasticity_eq_one {M : Type*} [CommMonoid M] {x : M} (hx : Irreducible x) :
    elementElasticity x = 1 := by simp [elementElasticity_def, hx.factorizationLengths_eq]

/-- Every nonunit atomic element $x \in M$ satisfies $1 \le \rho(x)$. -/
theorem IsAtomicElement.one_le_elementElasticity {M : Type*} [CommMonoid M] {x : M}
    (hx : IsAtomicElement x) (hxu : ¬ IsUnit x) : 1 ≤ elementElasticity x := by
  obtain ⟨L, hL⟩ := hx
  have hn : L.card ∈ factorizationLengths x := ⟨L, hL, rfl⟩
  have hpos : 0 < L.card := pos_of_mem_factorizationLengths hxu hn
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top L.card) ▸
    div_le_elementElasticity hn hn

/-- For a nonunit atomic element $x \in M$, $\rho(x) = 1$ iff $|\mathsf{L}(x)| \le 1$. -/
theorem IsAtomicElement.elementElasticity_eq_one_iff_subsingleton {M : Type*} [CommMonoid M]
    {x : M} (hx : IsAtomicElement x) (hxu : ¬ IsUnit x) :
    elementElasticity x = 1 ↔ (factorizationLengths x).Subsingleton := by
  refine ⟨fun heq n hn m hm ↦ ?_, fun hsub ↦ le_antisymm ?_ (hx.one_le_elementElasticity hxu)⟩
  · have hle : ∀ {a b : ℕ}, a ∈ factorizationLengths x → b ∈ factorizationLengths x → a ≤ b := by
      intro a b ha hb
      have hb0 : b ≠ 0 := (pos_of_mem_factorizationLengths hxu hb).ne'
      have hdiv : (a : ℝ≥0∞) / (b : ℝ≥0∞) ≤ 1 := heq ▸ div_le_elementElasticity ha hb
      rw [ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr hb0))
        (Or.inl (ENNReal.natCast_ne_top b)), one_mul] at hdiv
      exact_mod_cast hdiv
    exact le_antisymm (hle hn hm) (hle hm hn)
  · rw [elementElasticity_le_iff]; intro n hn m hm; rw [hsub hn hm]
    have hm0 : m ≠ 0 := (pos_of_mem_factorizationLengths hxu hm).ne'
    exact (ENNReal.div_self (Nat.cast_ne_zero.mpr hm0) (ENNReal.natCast_ne_top m)).le

/-- In a bounded factorization monoid, every nonzero nonunit $x$ satisfies $1 \le \rho(x)$. -/
theorem IsBoundedFactorizationMonoid.one_le_elementElasticity {M₀ : Type*}
    [CommMonoidWithZero M₀] [IsBoundedFactorizationMonoid M₀] {x : M₀}
    (hx0 : x ≠ 0) (hxu : ¬ IsUnit x) : 1 ≤ elementElasticity x :=
  (IsAtomicMonoid.isAtomicElement hx0).one_le_elementElasticity hxu

/-- In a bounded factorization monoid, a nonzero nonunit $x$ has $\rho(x) = 1$ iff
$|\mathsf{L}(x)| \le 1$. -/
theorem IsBoundedFactorizationMonoid.elementElasticity_eq_one_iff_subsingleton {M₀ : Type*}
    [CommMonoidWithZero M₀] [IsBoundedFactorizationMonoid M₀] {x : M₀}
    (hx0 : x ≠ 0) (hxu : ¬ IsUnit x) :
    elementElasticity x = 1 ↔ (factorizationLengths x).Subsingleton :=
  (IsAtomicMonoid.isAtomicElement hx0).elementElasticity_eq_one_iff_subsingleton hxu

/-- In a bounded factorization monoid, every $x \ne 0$ satisfies
$\rho(x) = (\sup \mathsf{L}(x)) / (\inf \mathsf{L}(x))$ in `ℝ≥0∞`. -/
theorem IsBoundedFactorizationMonoid.elementElasticity_eq_sSup_div_sInf {M₀ : Type*}
    [CommMonoidWithZero M₀] [IsBoundedFactorizationMonoid M₀] {x : M₀} (hx : x ≠ 0) :
    elementElasticity x = (↑(sSup (factorizationLengths x)) : ℝ≥0∞) /
      (↑(sInf (factorizationLengths x)) : ℝ≥0∞) := by
  have hmin := IsAtomicMonoid.isLeast_sInf_factorizationLengths hx
  have hmax := IsBoundedFactorizationMonoid.isGreatest_sSup_factorizationLengths hx
  refine le_antisymm (elementElasticity_le_iff.mpr fun n hn m hm ↦ ?_)
    (div_le_elementElasticity hmax.1 hmin.1)
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' (Nat.cast_le.mpr (hmax.2 hn))
    (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hmin.2 hm)))

private lemma isHalfFactorialMonoid_of_forall_subsingleton_factorizationLengths {M₀ : Type*}
    [CommMonoidWithZero M₀] [NoZeroDivisors M₀] (hA : IsAtomicMonoid M₀)
    (hsub : ∀ x : M₀, x ≠ 0 → ¬ IsUnit x → (factorizationLengths x).Subsingleton) :
    IsHalfFactorialMonoid M₀ :=
  { toIsAtomicMonoid := hA
    card_eq_card_of_irreducible_prod_eq := fun {L₁ L₂} h₁ h₂ hprod ↦ by
      rcases subsingleton_or_nontrivial M₀ with _ | _
      · have hemp : ∀ L : Multiset M₀, (∀ p ∈ L, Irreducible p) → L = 0 := fun L hL ↦
          Multiset.eq_zero_iff_forall_notMem.mpr fun p hp ↦
            (hL p hp).not_isUnit (Subsingleton.elim p 1 ▸ isUnit_one)
        rw [hemp L₁ h₁, hemp L₂ h₂]
      · have hx0 : L₁.prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦ not_irreducible_zero (h₁ 0 h0)
        have hF₁ : IsIrreducibleFactorization L₁.prod L₁ := ⟨h₁, Associated.refl _⟩
        have hF₂ : IsIrreducibleFactorization L₁.prod L₂ := ⟨h₂, hprod ▸ Associated.refl _⟩
        by_cases hxu : IsUnit L₁.prod
        · rw [hF₁.eq_zero_of_isUnit hxu, hF₂.eq_zero_of_isUnit hxu]
        · exact hsub L₁.prod hx0 hxu ⟨L₁, hF₁, rfl⟩ ⟨L₂, hF₂, rfl⟩ }

/-- A zero-divisor-free bounded factorization monoid is half-factorial iff every nonzero nonunit has
`elementElasticity` equal to $1$. -/
theorem IsBoundedFactorizationMonoid.isHalfFactorialMonoid_iff_elementElasticity_eq_one
    {M₀ : Type*} [CommMonoidWithZero M₀] [NoZeroDivisors M₀] [IsBoundedFactorizationMonoid M₀] :
    IsHalfFactorialMonoid M₀ ↔ ∀ x : M₀, x ≠ 0 → ¬ IsUnit x → elementElasticity x = 1 :=
  ⟨fun h x hx0 hxu ↦ (IsBoundedFactorizationMonoid.elementElasticity_eq_one_iff_subsingleton
    hx0 hxu).mpr (@IsHalfFactorialMonoid.subsingleton_factorizationLengths M₀ _ h x),
   fun h ↦ isHalfFactorialMonoid_of_forall_subsingleton_factorizationLengths inferInstance
    fun x hx0 hxu ↦ (IsBoundedFactorizationMonoid.elementElasticity_eq_one_iff_subsingleton
      hx0 hxu).mp (h x hx0 hxu)⟩

/-- Upper-bound characterization of `monoidElasticity M₀` in `ℝ≥0∞`: $\rho(M_0) \le c$ if and only
if $\rho(x) \le c$ for every nonzero nonunit $x \in M_0$. -/
lemma monoidElasticity_le_iff {M₀ : Type*} [CommMonoidWithZero M₀] {c : ℝ≥0∞} :
    monoidElasticity M₀ ≤ c ↔ ∀ x : M₀, x ≠ 0 → ¬ IsUnit x → elementElasticity x ≤ c := by
  simp [monoidElasticity_def]

/-- Every nonzero nonunit $x \in M_0$ satisfies $\rho(x) \le \rho(M_0)$. -/
lemma elementElasticity_le_monoidElasticity {M₀ : Type*} [CommMonoidWithZero M₀] {x : M₀}
    (hx0 : x ≠ 0) (hxu : ¬ IsUnit x) : elementElasticity x ≤ monoidElasticity M₀ :=
  monoidElasticity_le_iff.mp le_rfl x hx0 hxu

private lemma monoidElasticity_le_of_mulEquiv {M₀ N₀ : Type*} [CommMonoidWithZero M₀]
    [CommMonoidWithZero N₀] (e : M₀ ≃* N₀) : monoidElasticity M₀ ≤ monoidElasticity N₀ :=
  monoidElasticity_le_iff.mpr fun x hx0 hxu ↦
    e.elementElasticity_apply x ▸ elementElasticity_le_monoidElasticity
      ((map_ne_zero_iff e e.injective).mpr hx0) (mt (MulEquiv.isUnit_map e).mp hxu)

/-- Multiplicative equivalences between commutative monoids with zero preserve global monoid
elasticity. -/
theorem MulEquiv.monoidElasticity_congr {M₀ N₀ : Type*} [CommMonoidWithZero M₀]
    [CommMonoidWithZero N₀] (e : M₀ ≃* N₀) : monoidElasticity M₀ = monoidElasticity N₀ :=
  le_antisymm (monoidElasticity_le_of_mulEquiv e) (monoidElasticity_le_of_mulEquiv e.symm)

/-- An atomic monoid with zero possessing a nonzero nonunit satisfies $1 \le \rho(M_0)$. -/
theorem IsAtomicMonoid.one_le_monoidElasticity {M₀ : Type*} [CommMonoidWithZero M₀]
    [IsAtomicMonoid M₀] (h : ∃ x : M₀, x ≠ 0 ∧ ¬ IsUnit x) : 1 ≤ monoidElasticity M₀ := by
  rcases h with ⟨x, hx0, hxu⟩
  exact ((IsAtomicMonoid.isAtomicElement hx0).one_le_elementElasticity hxu).trans
    (elementElasticity_le_monoidElasticity hx0 hxu)

/-- Every half-factorial monoid with zero has global monoid elasticity at most $1$. -/
theorem IsHalfFactorialMonoid.monoidElasticity_le_one {M₀ : Type*} [CommMonoidWithZero M₀]
    [IsHalfFactorialMonoid M₀] : monoidElasticity M₀ ≤ 1 :=
  monoidElasticity_le_iff.mpr fun x hx0 hxu ↦
    (((IsAtomicMonoid.isAtomicElement hx0).elementElasticity_eq_one_iff_subsingleton hxu).mpr
      (IsHalfFactorialMonoid.subsingleton_factorizationLengths x)).le

/-- A zero-divisor-free commutative monoid with zero is half-factorial iff it is atomic and has
global elasticity at most $1$. -/
theorem isHalfFactorialMonoid_iff_monoidElasticity_le_one {M₀ : Type*} [CommMonoidWithZero M₀]
    [NoZeroDivisors M₀] :
    IsHalfFactorialMonoid M₀ ↔ IsAtomicMonoid M₀ ∧ monoidElasticity M₀ ≤ 1 := by
  refine ⟨fun h ↦ ⟨h.toIsAtomicMonoid, @IsHalfFactorialMonoid.monoidElasticity_le_one M₀ _ h⟩,
    fun ⟨hA, hle⟩ ↦ isHalfFactorialMonoid_of_forall_subsingleton_factorizationLengths hA
      fun x hx0 hxu ↦ ?_⟩
  have hxA : IsAtomicElement x := @IsAtomicMonoid.isAtomicElement M₀ _ hA x hx0
  exact (hxA.elementElasticity_eq_one_iff_subsingleton hxu).mp
    (le_antisymm (monoidElasticity_le_iff.mp hle x hx0 hxu) (hxA.one_le_elementElasticity hxu))

/-- A zero-divisor-free monoid with zero possessing a nonzero nonunit is half-factorial iff it is
atomic and has global elasticity equal to $1$. -/
theorem isHalfFactorialMonoid_iff_monoidElasticity_eq_one {M₀ : Type*} [CommMonoidWithZero M₀]
    [NoZeroDivisors M₀] (h : ∃ x : M₀, x ≠ 0 ∧ ¬ IsUnit x) :
    IsHalfFactorialMonoid M₀ ↔ IsAtomicMonoid M₀ ∧ monoidElasticity M₀ = 1 := by
  rw [isHalfFactorialMonoid_iff_monoidElasticity_le_one]
  exact ⟨fun ⟨hA, hle⟩ ↦ ⟨hA, le_antisymm hle (@IsAtomicMonoid.one_le_monoidElasticity M₀ _ hA h)⟩,
    fun ⟨hA, heq⟩ ↦ ⟨hA, heq.le⟩⟩

end Elasticity
