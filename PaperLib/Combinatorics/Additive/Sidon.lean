module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Combinatorics.Additive.Convolution
public import Mathlib.Combinatorics.Additive.Energy

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Sym

/-!
# Sidon Sets, Difference-Set Rigidity, Erdős–Turán Bounds, and Parabola Constructions

This module develops the theory of multiplicative and additive Sidon sets ($B_2$-sets) in
commutative monoids and groups, their equivalent formulations on finite sets via product-set
size, difference-set size, convolution, and additive/multiplicative energy, the Singer and
Erdős–Turán upper bounds, and the algebraic parabola Sidon constructions.

## Main declarations

* `Set.IsMulSidon`, `Set.IsAddSidon`, `Set.isMulSidon_def`, `Set.isAddSidon_def`,
  `Set.isMulSidon_iff`, `Set.isAddSidon_iff`: multiplicative and additive Sidon sets in a
  commutative monoid and their definitional unfoldings.
* `Set.parabolaSidon`, `Finset.parabolaSidonFinset`, `Finset.erdosParabolaSidon`: algebraic and
  modular parabola constructions.
* `Set.isMulSidon_pair_iff`, `Set.isAddSidon_pair_iff`, `IsMulFreimanIso.isMulSidon_congr`,
  `IsAddFreimanIso.isAddSidon_congr`, `Set.IsMulSidon.threeGPFree`, `Set.IsAddSidon.threeAPFree`:
  pair characterization, Freiman $2$-isomorphism invariance, and progression-freeness.
* `Finset.card_mul_self_le_choose`, `Finset.card_add_self_le_choose`,
  `Finset.card_mul_self_eq_choose_iff_isMulSidon`,
  `Finset.card_add_self_eq_choose_iff_isAddSidon`: sumset and product-set cardinality
  characterization of Sidon sets.
* `Set.isMulSidon_iff_div_eq_div`, `Set.isAddSidon_iff_sub_eq_sub`, `Finset.card_div_self_le`,
  `Finset.card_sub_self_le`, `Finset.card_div_self_eq_iff_isMulSidon`,
  `Finset.card_sub_self_eq_iff_isAddSidon`: difference-set cardinality characterization.
* `Finset.isMulSidon_coe_iff_convolution_inv_le_one`,
  `Finset.isAddSidon_coe_iff_addConvolution_neg_le_one`: difference-convolution characterization.
* `Finset.two_mul_card_sq_le_mulEnergy_add_card`, `Finset.two_mul_card_sq_le_addEnergy_add_card`,
  `Finset.mulEnergy_add_card_eq_two_mul_card_sq_iff_isMulSidon`,
  `Finset.addEnergy_add_card_eq_two_mul_card_sq_iff_isAddSidon`: energy characterization.
* `Finset.card_mul_pred_add_one_le_card_of_isMulSidon`,
  `Finset.card_mul_pred_add_one_le_card_of_isAddSidon`,
  `Finset.mul_card_sq_le_erdos_turan`, `Finset.card_lt_sqrt_add_rpow_quarter_add_one`: Singer
  finite-group bound and Erdős–Turán interval bounds.
* `Set.isAddSidon_parabolaSidon`, `ZMod.isAddSidon_parabolaSidonFinset`,
  `ZMod.card_parabolaSidonFinset`, `Finset.erdosParabolaSidon_subset_range`,
  `Finset.card_erdosParabolaSidon`, `Finset.isAddSidon_erdosParabolaSidon`: parabola Sidon
  constructions.

## References

* Raffaele Salvia, *A New Lower Bound for the Distinct Distance Constant*, arXiv:1412.7157
  (2014) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Finset
open scoped Pointwise Combinatorics.Additive

namespace Set

section CommMonoid

variable {α : Type*} [CommMonoid α]

/-- A subset `S` of a commutative monoid `α` is a *multiplicative Sidon set* (or $B_2$-set) if
all pairwise products of elements of `S` are distinct up to permuting the factors: whenever
`a, b, c, d ∈ S` satisfy `a * b = c * d`, either `a = c ∧ b = d` or `a = d ∧ b = c`. -/
@[to_additive
/-- A subset `S` of an additive commutative monoid `α` is an *additive Sidon set* (or $B_2$-set) if
all pairwise sums of elements of `S` are distinct up to permuting the summands: whenever
`a, b, c, d ∈ S` satisfy `a + b = c + d`, either `a = c ∧ b = d` or `a = d ∧ b = c`. -/]
def IsMulSidon (S : Set α) : Prop :=
  ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S → ∀ ⦃d⦄, d ∈ S →
    a * b = c * d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Definitional equality unfolding `Set.IsMulSidon` on a subset of a commutative monoid. -/
@[to_additive
/-- Definitional equality unfolding `Set.IsAddSidon` on a subset of an additive commutative
monoid. -/]
theorem isMulSidon_def (S : Set α) :
    IsMulSidon S = (∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S → ∀ ⦃d⦄, d ∈ S →
      a * b = c * d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) :=
  rfl

/-- Logical characterization of `Set.IsMulSidon` on a subset of a commutative monoid by pairwise
products. -/
@[to_additive (attr := grind =)
/-- Logical characterization of `Set.IsAddSidon` on a subset of an additive commutative monoid by
pairwise sums. -/]
theorem isMulSidon_iff {S : Set α} :
    IsMulSidon S ↔ ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S → ∀ ⦃d⦄, d ∈ S →
      a * b = c * d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  Iff.rfl

/-- Whether a finite subset of a commutative monoid with decidable equality is a multiplicative
Sidon set is decidable. -/
@[to_additive
/-- Whether a finite subset of an additive commutative monoid with decidable equality is an
additive Sidon set is decidable. -/]
instance IsMulSidon.instDecidable [DecidableEq α] {A : Finset α} :
    Decidable (IsMulSidon (A : Set α)) :=
  decidable_of_iff
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a * b = c * d → (a = c ∧ b = d) ∨ (a = d ∧ b = c))
    Iff.rfl

/-- Subsets of multiplicative Sidon sets in a commutative monoid are multiplicative Sidon sets. -/
@[to_additive
/-- Subsets of additive Sidon sets in an additive commutative monoid are additive Sidon sets. -/]
theorem IsMulSidon.mono {S T : Set α} (hST : S ⊆ T) (hT : IsMulSidon T) : IsMulSidon S :=
  fun _ ha _ hb _ hc _ hd habcd ↦ hT (hST ha) (hST hb) (hST hc) (hST hd) habcd

/-- The empty subset of a commutative monoid is a multiplicative Sidon set. -/
@[to_additive (attr := simp)
/-- The empty subset of an additive commutative monoid is an additive Sidon set. -/]
theorem isMulSidon_empty : IsMulSidon (∅ : Set α) :=
  fun _ ha ↦ ha.elim

/-- Every subsingleton subset of a commutative monoid is a multiplicative Sidon set. -/
@[to_additive /-- Every subsingleton subset of an additive commutative monoid is an additive Sidon
set. -/]
theorem Subsingleton.isMulSidon {S : Set α} (hS : S.Subsingleton) : IsMulSidon S :=
  fun _ ha _ hb _ hc _ hd _ ↦ Or.inl ⟨hS ha hc, hS hb hd⟩

/-- Every singleton subset of a commutative monoid is a multiplicative Sidon set. -/
@[to_additive (attr := simp)
/-- Every singleton subset of an additive commutative monoid is an additive Sidon set. -/]
theorem isMulSidon_singleton (a : α) : IsMulSidon ({a} : Set α) :=
  subsingleton_singleton.isMulSidon

/-- Every multiplicative Sidon subset of a commutative monoid is $3$-geometric-progression-free. -/
@[to_additive
/-- Every additive Sidon subset of an additive commutative monoid is
$3$-arithmetic-progression-free. -/]
theorem IsMulSidon.threeGPFree {S : Set α} (hS : IsMulSidon S) : ThreeGPFree S :=
  fun _ ha _ hb _ hc habc ↦ (hS ha hc hb hb habc).elim And.left And.left

end CommMonoid

section CancelCommMonoid

variable {α : Type*} [CancelCommMonoid α]

/-- A pair `{a, b}` in a cancellative commutative monoid is a multiplicative Sidon set if and only
if `a * a = b * b` implies `a = b`. -/
@[to_additive /-- A pair `{a, b}` in a cancellative additive commutative monoid is an additive
Sidon set if and only if `a + a = b + b` implies `a = b`. -/]
theorem isMulSidon_pair_iff {a b : α} :
    IsMulSidon ({a, b} : Set α) ↔ (a * a = b * b → a = b) := by
  refine ⟨fun h hab ↦ ?_, fun hab x hx y hy z hz w hw hxyzw ↦ ?_⟩
  · rcases h (mem_insert a _) (mem_insert a _)
        (mem_insert_of_mem a (mem_singleton b))
        (mem_insert_of_mem a (mem_singleton b)) hab with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
  · by_cases hxz : x = z
    · exact Or.inl ⟨hxz, mul_left_cancel (hxz ▸ hxyzw)⟩
    · by_cases hxw : x = w
      · have hyz : x * y = x * z := by rw [hxyzw, ← hxw, mul_comm]
        exact Or.inr ⟨hxw, mul_left_cancel hyz⟩
      · by_cases hyz : y = z
        · have hxw' : x * y = w * y := by rw [hxyzw, ← hyz, mul_comm]
          exact Or.inr ⟨mul_right_cancel hxw', hyz⟩
        · by_cases hyw : y = w
          · exact Or.inl ⟨mul_right_cancel (hyw ▸ hxyzw), hyw⟩
          · simp only [mem_insert_iff, mem_singleton_iff] at hx hy hz hw
            rcases hx with rfl | rfl <;> rcases hz with rfl | rfl
            · exact (hxz rfl).elim
            · have hyx : y = x := hy.resolve_right hyz
              have hwz : w = z := hw.resolve_left (Ne.symm hxw)
              subst hyx hwz
              exact (hxz (hab hxyzw)).elim
            · have hyx : y = x := hy.resolve_left hyz
              have hwz : w = z := hw.resolve_right (Ne.symm hxw)
              subst hyx hwz
              exact (hxz (hab hxyzw.symm).symm).elim
            · exact (hxz rfl).elim

end CancelCommMonoid

section CommGroup

variable {G : Type*} [CommGroup G] {S : Set G}

/-- Multiplicative Sidon sets in a commutative group are invariant under translation. -/
@[to_additive /-- Additive Sidon sets in an additive commutative group are invariant under
translation. -/]
theorem IsMulSidon.smul_set (hS : IsMulSidon S) (g : G) : IsMulSidon (g • S) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ h
  have habcd : a * b = c * d := by
    apply mul_left_cancel (a := g * g)
    calc
      g * g * (a * b) = g • a * (g • b) := by simp [smul_eq_mul, mul_mul_mul_comm]
      _ = g • c * (g • d) := h
      _ = g * g * (c * d) := by simp [smul_eq_mul, mul_mul_mul_comm]
  rcases hS ha hb hc hd habcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- A translate `g • S` of a subset `S` of a commutative group is a multiplicative Sidon set if
and only if `S` is a multiplicative Sidon set. -/
@[to_additive (attr := simp)
/-- A translate `g +ᵥ S` of a subset `S` of an additive commutative group is an additive Sidon set
if and only if `S` is an additive Sidon set. -/]
theorem isMulSidon_smul_set {g : G} : IsMulSidon (g • S) ↔ IsMulSidon S :=
  ⟨fun h ↦ by simpa using h.smul_set g⁻¹, fun h ↦ h.smul_set g⟩

/-- Multiplicative Sidon sets in a commutative group are invariant under pointwise inversion. -/
@[to_additive /-- Additive Sidon sets in an additive commutative group are invariant under
pointwise negation. -/]
theorem IsMulSidon.inv (hS : IsMulSidon S) : IsMulSidon S⁻¹ := by
  intro a ha b hb c hc d hd h
  have habcd : a⁻¹ * b⁻¹ = c⁻¹ * d⁻¹ := by
    rw [← mul_inv, ← mul_inv, h]
  rcases hS (mem_inv.mp ha) (mem_inv.mp hb) (mem_inv.mp hc) (mem_inv.mp hd) habcd with
    ⟨hac, hbd⟩ | ⟨had, hbc⟩
  · exact Or.inl ⟨inv_injective hac, inv_injective hbd⟩
  · exact Or.inr ⟨inv_injective had, inv_injective hbc⟩

/-- The pointwise inverse `S⁻¹` of a subset `S` of a commutative group is a multiplicative Sidon
set if and only if `S` is a multiplicative Sidon set. -/
@[to_additive (attr := simp)
/-- The pointwise negation `-S` of a subset `S` of an additive commutative group is an additive
Sidon set if and only if `S` is an additive Sidon set. -/]
theorem isMulSidon_inv : IsMulSidon S⁻¹ ↔ IsMulSidon S :=
  ⟨fun h ↦ by simpa using h.inv, fun h ↦ h.inv⟩

/-- A subset of a commutative group is a multiplicative Sidon set if and only if all non-identity
ratios of its elements have unique representations. -/
@[to_additive /-- A subset of an additive commutative group is an additive Sidon set if and only if
all nonzero differences of its elements have unique representations. -/]
theorem isMulSidon_iff_div_eq_div :
    IsMulSidon S ↔ ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S → ∀ ⦃d⦄, d ∈ S →
      a ≠ b → a / b = c / d → a = c ∧ b = d := by
  refine ⟨fun hS a ha b hb c hc d hd hab hdiv ↦ ?_, fun h a ha b hb c hc d hd hmul ↦ ?_⟩
  · have hmul : a * d = c * b := by
      rwa [div_eq_div_iff_mul_eq_mul] at hdiv
    rcases hS ha hd hc hb hmul with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact (hab rfl).elim
  · by_cases had : a = d
    · subst had
      exact Or.inr ⟨rfl, mul_left_cancel (hmul.trans (mul_comm c a))⟩
    · have hdiv : a / d = c / b := by
        rw [div_eq_div_iff_mul_eq_mul]
        exact hmul
      obtain ⟨rfl, rfl⟩ := h ha hd hc hb had hdiv
      exact Or.inl ⟨rfl, rfl⟩

end CommGroup

section Witnesses

/-- Non-vacuity witness: `{1, 2, 5}` is a $3$-element multiplicative Sidon set in `ℕ`. -/
theorem exists_isMulSidon_nat : ∃ A : Finset ℕ, 3 ≤ #A ∧ Set.IsMulSidon (A : Set ℕ) :=
  ⟨{1, 2, 5}, by decide⟩

/-- Non-tautology witness: `{1, 2, 4}` is a $3$-element subset of `ℕ` that is not a multiplicative
Sidon set. -/
theorem exists_not_isMulSidon_nat : ∃ A : Finset ℕ, #A = 3 ∧ ¬ Set.IsMulSidon (A : Set ℕ) :=
  ⟨{1, 2, 4}, by decide⟩

/-- Non-vacuity witness: `{0, 1, 3}` is a $3$-element additive Sidon set in `ℤ`. -/
theorem exists_isAddSidon_int : ∃ A : Finset ℤ, 3 ≤ #A ∧ Set.IsAddSidon (A : Set ℤ) :=
  ⟨{0, 1, 3}, by decide⟩

/-- Non-tautology witness: `{0, 1, 2}` is a $3$-element subset of `ℤ` that is not an additive Sidon
set. -/
theorem exists_not_isAddSidon_int : ∃ A : Finset ℤ, #A = 3 ∧ ¬ Set.IsAddSidon (A : Set ℤ) :=
  ⟨{0, 1, 2}, by decide⟩

end Witnesses

section Parabola

variable (R : Type*) [Semiring R]

/-- The algebraic parabola `{(x, x ^ 2) | x : R}` in `R × R` over a semiring `R`. -/
def parabolaSidon : Set (R × R) :=
  {p | p.2 = p.1 ^ 2}

/-- Definitional equality unfolding `Set.parabolaSidon R`. -/
theorem parabolaSidon_def : parabolaSidon R = {p : R × R | p.2 = p.1 ^ 2} :=
  rfl

/-- The algebraic parabola `Set.parabolaSidon R` over a semiring `R` equals the range of
`x ↦ (x, x ^ 2)`. -/
theorem parabolaSidon_eq_range : parabolaSidon R = Set.range fun x : R ↦ (x, x ^ 2) := by
  ext ⟨x, y⟩
  simp only [parabolaSidon_def, mem_ofPred_eq, mem_range, Prod.mk.injEq]
  exact ⟨fun h ↦ ⟨x, rfl, h.symm⟩, by rintro ⟨z, rfl, rfl⟩; rfl⟩

variable {R}

/-- A pair `p : R × R` belongs to `Set.parabolaSidon R` if and only if `p.2 = p.1 ^ 2`. -/
@[simp, grind =]
theorem mem_parabolaSidon_iff {p : R × R} : p ∈ parabolaSidon R ↔ p.2 = p.1 ^ 2 :=
  Iff.rfl

end Parabola

section ParabolaDomain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over an integral domain `R` in which `(2 : R) ≠ 0`, the algebraic parabola
`Set.parabolaSidon R` is an additive Sidon set in `R × R`. -/
theorem isAddSidon_parabolaSidon (h2 : (2 : R) ≠ 0) : Set.IsAddSidon (Set.parabolaSidon R) := by
  rintro ⟨a, a₂⟩ (rfl : a₂ = a ^ 2) ⟨b, b₂⟩ (rfl : b₂ = b ^ 2)
    ⟨c, c₂⟩ (rfl : c₂ = c ^ 2) ⟨d, d₂⟩ (rfl : d₂ = d ^ 2) habcd
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at habcd
  rcases habcd with ⟨hsum, hsq⟩
  have hprod : 2 * (a - c) * (a - d) = 0 := by
    linear_combination (a - b - c - d) * hsum + hsq
  rcases mul_eq_zero.mp hprod with h2ac | had
  · have hac : a = c := sub_eq_zero.mp ((mul_eq_zero.mp h2ac).resolve_left h2)
    subst hac
    have hbd : b = d := add_left_cancel hsum
    subst hbd
    exact Or.inl ⟨rfl, rfl⟩
  · have had' : a = d := sub_eq_zero.mp had
    subst had'
    have hbc : b = c := add_left_cancel (hsum.trans (add_comm c a))
    subst hbc
    exact Or.inr ⟨rfl, rfl⟩

end ParabolaDomain

end Set

section Freiman

variable {α β : Type*} [CommMonoid α] [CommMonoid β] {S : Set α} {T : Set β} {f : α → β}

@[to_additive]
private lemma IsMulFreimanIso.isMulSidon_of_target (hf : IsMulFreimanIso 2 S T f)
    (hT : Set.IsMulSidon T) : Set.IsMulSidon S := by
  intro a ha b hb c hc d hd habcd
  have hfabcd : f a * f b = f c * f d := (hf.mul_eq_mul ha hb hc hd).mpr habcd
  rcases hT (hf.bijOn.mapsTo ha) (hf.bijOn.mapsTo hb)
      (hf.bijOn.mapsTo hc) (hf.bijOn.mapsTo hd) hfabcd with ⟨hac, hbd⟩ | ⟨had, hbc⟩
  · exact Or.inl ⟨hf.bijOn.injOn ha hc hac, hf.bijOn.injOn hb hd hbd⟩
  · exact Or.inr ⟨hf.bijOn.injOn ha hd had, hf.bijOn.injOn hb hc hbc⟩

/-- Multiplicative Sidon sets in commutative monoids are preserved under Freiman
$2$-isomorphisms. -/
@[to_additive
/-- Additive Sidon sets in additive commutative monoids are preserved under additive Freiman
$2$-isomorphisms. -/]
theorem IsMulFreimanIso.isMulSidon_congr (hf : IsMulFreimanIso 2 S T f) :
    Set.IsMulSidon S ↔ Set.IsMulSidon T :=
  ⟨hf.invFunOn.isMulSidon_of_target, hf.isMulSidon_of_target⟩

end Freiman

namespace Finset

section Parabola

variable (R : Type*) [Semiring R] [Fintype R]

/-- The finite parabola `{(x, x ^ 2) | x ∈ R}` as a `Finset (R × R)` over a finite semiring `R`. -/
def parabolaSidonFinset : Finset (R × R) :=
  Finset.univ.map ⟨fun x : R ↦ (x, x ^ 2), fun _ _ h ↦ (Prod.mk.inj h).1⟩

/-- Definitional equality unfolding `Finset.parabolaSidonFinset R`. -/
theorem parabolaSidonFinset_def :
    parabolaSidonFinset R =
      Finset.univ.map ⟨fun x : R ↦ (x, x ^ 2), fun _ _ h ↦ (Prod.mk.inj h).1⟩ :=
  rfl

variable {R}

/-- A pair `p : R × R` over a finite semiring `R` belongs to `Finset.parabolaSidonFinset R` if and
only if `p.2 = p.1 ^ 2`. -/
@[simp, grind =]
theorem mem_parabolaSidonFinset_iff {p : R × R} :
    p ∈ parabolaSidonFinset R ↔ p.2 = p.1 ^ 2 := by
  simp only [parabolaSidonFinset, mem_map, mem_univ, true_and]
  exact ⟨by rintro ⟨x, rfl⟩; rfl, fun h ↦ ⟨p.1, Prod.ext rfl h.symm⟩⟩

/-- Coercing `Finset.parabolaSidonFinset R` to `Set (R × R)` recovers `Set.parabolaSidon R`. -/
@[simp]
theorem coe_parabolaSidonFinset :
    (parabolaSidonFinset R : Set (R × R)) = Set.parabolaSidon R := by
  ext p
  simp

/-- The finite parabola `Finset.parabolaSidonFinset R` over a finite semiring `R` has cardinality
`Fintype.card R`. -/
@[simp, grind =]
theorem card_parabolaSidonFinset : #(parabolaSidonFinset R) = Fintype.card R := by
  simp [parabolaSidonFinset]

end Parabola

section ErdosParabola

/-- Erdős's integer parabola set `{2 * p * x + x ^ 2 % p | 0 ≤ x < p}` as a `Finset ℕ`. -/
def erdosParabolaSidon (p : ℕ) : Finset ℕ :=
  (Finset.range p).image fun x ↦ 2 * p * x + x ^ 2 % p

/-- Definitional equality unfolding `Finset.erdosParabolaSidon p`. -/
theorem erdosParabolaSidon_def (p : ℕ) :
    erdosParabolaSidon p = (Finset.range p).image fun x ↦ 2 * p * x + x ^ 2 % p :=
  rfl

/-- At `p = 0`, Erdős's integer parabola set `Finset.erdosParabolaSidon 0` is empty. -/
@[simp, grind =]
theorem erdosParabolaSidon_zero : erdosParabolaSidon 0 = ∅ :=
  rfl

/-- A natural number `n` belongs to `Finset.erdosParabolaSidon p` if and only if
`n = 2 * p * x + x ^ 2 % p` for some `x < p`. -/
@[simp, grind =]
theorem mem_erdosParabolaSidon_iff {p n : ℕ} :
    n ∈ erdosParabolaSidon p ↔ ∃ x < p, 2 * p * x + x ^ 2 % p = n := by
  simp [erdosParabolaSidon]

/-- For every `p : ℕ`, every element of `Finset.erdosParabolaSidon p` lies in
`Finset.range (2 * p ^ 2)`. -/
theorem erdosParabolaSidon_subset_range (p : ℕ) :
    erdosParabolaSidon p ⊆ Finset.range (2 * p ^ 2) := by
  intro n hn
  rw [mem_erdosParabolaSidon_iff] at hn
  rcases hn with ⟨x, hx, rfl⟩
  rw [mem_range]
  have hmod : x ^ 2 % p < p := Nat.mod_lt _ (Nat.zero_le x |>.trans_lt hx)
  have hle : 2 * p * x + 2 * p ≤ 2 * p ^ 2 := by
    calc
      2 * p * x + 2 * p = 2 * p * (x + 1) := by ring
      _ ≤ 2 * p * p := Nat.mul_le_mul_left (2 * p) hx
      _ = 2 * p ^ 2 := by ring
  omega

/-- For every `p : ℕ`, Erdős's integer parabola set `Finset.erdosParabolaSidon p` has cardinality
`p`. -/
theorem card_erdosParabolaSidon (p : ℕ) : #(erdosParabolaSidon p) = p := by
  rw [erdosParabolaSidon, card_image_of_injOn, card_range]
  intro x hx y hy hxy
  rw [mem_coe, mem_range] at hx hy
  dsimp only at hxy
  have hxm : x ^ 2 % p < p := Nat.mod_lt _ (Nat.zero_le x |>.trans_lt hx)
  have hym : y ^ 2 % p < p := Nat.mod_lt _ (Nat.zero_le y |>.trans_lt hy)
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have : 2 * p * x + 2 * p ≤ 2 * p * y := by
      rw [← mul_add_one]
      exact Nat.mul_le_mul_left (2 * p) hlt
    omega
  · rfl
  · have : 2 * p * y + 2 * p ≤ 2 * p * x := by
      rw [← mul_add_one]
      exact Nat.mul_le_mul_left (2 * p) hgt
    omega

end ErdosParabola

section MulSelf

variable {α : Type*} [CommMonoid α] [DecidableEq α]

@[to_additive]
private lemma image_mulSym2_sym2 (A : Finset α) :
    A.sym2.image (Sym2.lift ⟨(· * ·), mul_comm⟩) = A * A := by
  ext x
  simp only [mem_image, Sym2.exists, mk_mem_sym2_iff, Sym2.lift_mk, mem_mul]
  tauto

/-- For any finite subset `A` of a commutative monoid, `#(A * A) ≤ (#A + 1).choose 2`. -/
@[to_additive
/-- For any finite subset `A` of an additive commutative monoid, `#(A + A) ≤ (#A + 1).choose 2`. -/]
theorem card_mul_self_le_choose (A : Finset α) : #(A * A) ≤ (#A + 1).choose 2 := by
  rw [← image_mulSym2_sym2, ← card_sym2]
  exact card_image_le

/-- A finite subset `A` of a commutative monoid achieves `#(A * A) = (#A + 1).choose 2` if and only
if `A` is a multiplicative Sidon set. -/
@[to_additive
/-- A finite subset `A` of an additive commutative monoid achieves `#(A + A) = (#A + 1).choose 2` if
and only if `A` is an additive Sidon set. -/]
theorem card_mul_self_eq_choose_iff_isMulSidon {A : Finset α} :
    #(A * A) = (#A + 1).choose 2 ↔ Set.IsMulSidon (A : Set α) := by
  rw [← image_mulSym2_sym2, ← card_sym2, card_image_iff]
  refine ⟨fun h a ha b hb c hc d hd habcd ↦ ?_, fun h ↦ ?_⟩
  · exact Sym2.eq_iff.mp
      (h (mk_mem_sym2_iff.mpr ⟨ha, hb⟩) (mk_mem_sym2_iff.mpr ⟨hc, hd⟩) habcd)
  · rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd habcd
    rw [mem_coe, mk_mem_sym2_iff] at hab hcd
    exact Sym2.eq_iff.mpr (h hab.1 hab.2 hcd.1 hcd.2 habcd)

end MulSelf

section DivSelf

variable {G : Type*} [CommGroup G] [DecidableEq G] {A : Finset G}

@[to_additive]
private lemma div_self_eq_insert_image_offDiag (hA : A.Nonempty) :
    A / A = insert 1 (A.offDiag.image fun p ↦ p.1 / p.2) := by
  ext x
  simp only [mem_div, mem_insert, mem_image, mem_offDiag, Prod.exists]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    by_cases hab : a = b
    · subst hab; exact Or.inl (div_self' a)
    · exact Or.inr ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩
  · rintro (rfl | ⟨a, b, ⟨ha, hb, _⟩, rfl⟩)
    · obtain ⟨a, ha⟩ := hA
      exact ⟨a, ha, a, ha, div_self' a⟩
    · exact ⟨a, ha, b, hb, rfl⟩

@[to_additive]
private lemma one_notMem_image_div_offDiag (A : Finset G) :
    (1 : G) ∉ A.offDiag.image fun p ↦ p.1 / p.2 := by
  simp only [mem_image, mem_offDiag, Prod.exists, not_exists, not_and]
  rintro a b ⟨_, _, hab⟩ hdiv
  exact hab (div_eq_one.mp hdiv)

@[to_additive]
private lemma card_div_self_eq_card_image_offDiag_add_one (hA : A.Nonempty) :
    #(A / A) = #(A.offDiag.image fun p ↦ p.1 / p.2) + 1 := by
  rw [div_self_eq_insert_image_offDiag hA, card_insert_of_notMem (one_notMem_image_div_offDiag A)]

/-- For any nonempty finite subset `A` of a commutative group, `#(A / A) ≤ #A * (#A - 1) + 1`. -/
@[to_additive
/-- For any nonempty finite subset `A` of an additive commutative group,
`#(A - A) ≤ #A * (#A - 1) + 1`. -/]
theorem card_div_self_le (hA : A.Nonempty) : #(A / A) ≤ #A * (#A - 1) + 1 := by
  rw [card_div_self_eq_card_image_offDiag_add_one hA]
  gcongr
  exact card_image_le.trans_eq (by rw [offDiag_card, mul_tsub, mul_one])

/-- A nonempty finite subset `A` of a commutative group achieves `#(A / A) = #A * (#A - 1) + 1`
if and only if `A` is a multiplicative Sidon set. -/
@[to_additive
/-- A nonempty finite subset `A` of an additive commutative group achieves
`#(A - A) = #A * (#A - 1) + 1` if and only if `A` is an additive Sidon set. -/]
theorem card_div_self_eq_iff_isMulSidon (hA : A.Nonempty) :
    #(A / A) = #A * (#A - 1) + 1 ↔ Set.IsMulSidon (A : Set G) := by
  rw [card_div_self_eq_card_image_offDiag_add_one hA,
    show #A * (#A - 1) = #A.offDiag by rw [offDiag_card, mul_tsub, mul_one],
    add_left_inj, card_image_iff, Set.isMulSidon_iff_div_eq_div]
  refine ⟨fun h a ha b hb c hc d hd hab hdiv ↦ ?_, fun h ↦ ?_⟩
  · by_cases hcd : c = d
    · subst hcd
      rw [div_self'] at hdiv
      exact (hab (div_eq_one.mp hdiv)).elim
    · exact Prod.mk.inj
        (h (mem_offDiag.mpr ⟨ha, hb, hab⟩) (mem_offDiag.mpr ⟨hc, hd, hcd⟩) hdiv)
  · rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd hdiv
    rw [mem_coe, mem_offDiag] at hab hcd
    obtain ⟨rfl, rfl⟩ := h hab.1 hab.2.1 hcd.1 hcd.2.1 hab.2.2 hdiv
    rfl

/-- A finite subset `A` of a commutative group is a multiplicative Sidon set if and only if the
difference convolution `A.convolution A⁻¹ x` is at most $1$ for every `x ≠ 1`. -/
@[to_additive isAddSidon_coe_iff_addConvolution_neg_le_one
/-- A finite subset `A` of an additive commutative group is an additive Sidon set if and only if
the difference convolution `A.addConvolution (-A) x` is at most $1$ for every `x ≠ 0`. -/]
theorem isMulSidon_coe_iff_convolution_inv_le_one :
    Set.IsMulSidon (A : Set G) ↔ ∀ x : G, x ≠ 1 → A.convolution A⁻¹ x ≤ 1 := by
  rw [Set.isMulSidon_iff_div_eq_div]
  simp only [← card_div_eq, card_le_one_iff, mem_filter, mem_product, mem_coe, Prod.forall,
    Prod.mk.injEq]
  refine ⟨fun h x hx a b c d ⟨⟨ha, hb⟩, habx⟩ ⟨⟨hc, hd⟩, hcdx⟩ ↦ ?_,
    fun h a ha b hb c hc d hd hab hdiv ↦ ?_⟩
  · refine h ha hb hc hd ?_ (habx.trans hcdx.symm)
    rintro rfl
    exact hx (habx.symm.trans (div_self' a))
  · exact h (a / b) (div_ne_one.mpr hab) a b c d ⟨⟨ha, hb⟩, rfl⟩ ⟨⟨hc, hd⟩, hdiv.symm⟩

end DivSelf

section TrivialQuadruples

variable {α : Type*} [DecidableEq α]

private def trivialQuadruples (A : Finset α) : Finset ((α × α) × α × α) :=
  ((A ×ˢ A) ×ˢ A ×ˢ A).filter fun x ↦ x.1 = x.2 ∨ x.1 = x.2.swap

private lemma card_trivialQuadruples_add_card (A : Finset α) :
    #(trivialQuadruples A) + #A = 2 * #A ^ 2 := by
  let U := (A ×ˢ A) ×ˢ A ×ˢ A
  let T₁ := U.filter fun x ↦ x.1 = x.2
  let T₂ := U.filter fun x ↦ x.1 = x.2.swap
  have h_union : trivialQuadruples A = T₁ ∪ T₂ := filter_or _ _ U
  have h_inter : T₁ ∩ T₂ = U.filter fun x ↦ x.1 = x.2 ∧ x.1 = x.2.swap :=
    (filter_and _ _ U).symm
  have hT₁ : #T₁ = #A ^ 2 := by
    rw [sq, ← card_product]
    exact card_nbij' (fun x ↦ x.1) (fun p ↦ (p, p))
      (by simp +contextual [Set.MapsTo, T₁, U])
      (by simp +contextual [Set.MapsTo, T₁, U])
      (by simp +contextual [Set.LeftInvOn, T₁, U])
      (by simp +contextual [Set.LeftInvOn])
  have hT₂ : #T₂ = #A ^ 2 := by
    rw [sq, ← card_product]
    exact card_nbij' (fun x ↦ x.1) (fun p ↦ (p, p.swap))
      (by simp +contextual [Set.MapsTo, T₂, U])
      (by intro ⟨a, b⟩; simp +contextual [T₂, U])
      (by intro ⟨p, q⟩; simp +contextual [T₂, U])
      (by simp +contextual [Set.LeftInvOn])
  have hT₁₂ : #(T₁ ∩ T₂) = #A := by
    rw [h_inter]
    exact card_nbij' (fun x ↦ x.1.1) (fun a ↦ ((a, a), a, a))
      (by intro ⟨⟨a, b⟩, c, d⟩; simp +contextual [U])
      (by simp +contextual [Set.MapsTo, U])
      (by rintro ⟨⟨a, b⟩, c, d⟩ h
          simp only [mem_coe, mem_filter, mem_product, Prod.mk.injEq, Prod.swap_prod_mk, U] at h
          rcases h with ⟨_, ⟨rfl, rfl⟩, rfl, _⟩
          rfl)
      (by simp +contextual [Set.LeftInvOn])
  have hcard : #(T₁ ∪ T₂) + #(T₁ ∩ T₂) = #T₁ + #T₂ := card_union_add_card_inter T₁ T₂
  rw [h_union]
  omega

end TrivialQuadruples

section Energy

variable {α : Type*} [CommMonoid α] [DecidableEq α]

@[to_additive]
private lemma trivialQuadruples_subset_mulEnergyFilter (A : Finset α) :
    trivialQuadruples A ⊆
      ((A ×ˢ A) ×ˢ A ×ˢ A).filter fun x ↦ x.1.1 * x.1.2 = x.2.1 * x.2.2 := by
  intro x hx
  simp only [trivialQuadruples, mem_filter] at hx ⊢
  refine ⟨hx.1, ?_⟩
  rcases hx.2 with h1 | h2
  · rw [h1]
  · rw [h2]
    exact mul_comm _ _

/-- For any finite subset `A` of a commutative monoid, `2 * #A ^ 2 ≤ Eₘ[A] + #A`. -/
@[to_additive two_mul_card_sq_le_addEnergy_add_card
/-- For any finite subset `A` of an additive commutative monoid, `2 * #A ^ 2 ≤ E[A] + #A`. -/]
theorem two_mul_card_sq_le_mulEnergy_add_card (A : Finset α) : 2 * #A ^ 2 ≤ Eₘ[A] + #A := by
  rw [← card_trivialQuadruples_add_card, mulEnergy_eq_card_filter]
  exact Nat.add_le_add_right (card_le_card (trivialQuadruples_subset_mulEnergyFilter A)) #A

/-- A finite subset `A` of a commutative monoid satisfies `Eₘ[A] + #A = 2 * #A ^ 2` if and only if
`A` is a multiplicative Sidon set. -/
@[to_additive addEnergy_add_card_eq_two_mul_card_sq_iff_isAddSidon
/-- A finite subset `A` of an additive commutative monoid satisfies `E[A] + #A = 2 * #A ^ 2` if and
only if `A` is an additive Sidon set. -/]
theorem mulEnergy_add_card_eq_two_mul_card_sq_iff_isMulSidon {A : Finset α} :
    Eₘ[A] + #A = 2 * #A ^ 2 ↔ Set.IsMulSidon (A : Set α) := by
  rw [← card_trivialQuadruples_add_card, add_left_inj, mulEnergy_eq_card_filter]
  refine ⟨fun h a ha b hb c hc d hd habcd ↦ ?_, fun h ↦ ?_⟩
  · have h_eq :=
      (eq_of_subset_of_card_le (trivialQuadruples_subset_mulEnergyFilter A) h.le).symm
    have hmem : ((a, b), c, d) ∈
        ((A ×ˢ A) ×ˢ A ×ˢ A).filter (fun x ↦ x.1.1 * x.1.2 = x.2.1 * x.2.2) := by
      simp [mem_coe.mp ha, mem_coe.mp hb, mem_coe.mp hc, mem_coe.mp hd, habcd]
    rw [h_eq] at hmem
    simp only [trivialQuadruples, mem_filter, Prod.mk.injEq, Prod.swap_prod_mk] at hmem
    exact hmem.2
  · refine le_antisymm ?_ (card_le_card (trivialQuadruples_subset_mulEnergyFilter A))
    refine card_le_card fun ⟨⟨a, b⟩, c, d⟩ hx ↦ ?_
    simp only [trivialQuadruples, mem_filter, mem_product, Prod.mk.injEq,
      Prod.swap_prod_mk] at hx ⊢
    exact ⟨hx.1, h hx.1.1.1 hx.1.1.2 hx.1.2.1 hx.1.2.2 hx.2⟩

end Energy

section Singer

variable {G : Type*} [CommGroup G] [Fintype G]

/-- Singer's finite-group Sidon bound: any nonempty multiplicative Sidon subset `A` of a finite
commutative group `G` satisfies `#A * (#A - 1) + 1 ≤ Fintype.card G`. -/
@[to_additive card_mul_pred_add_one_le_card_of_isAddSidon
/-- Singer's finite-group Sidon bound: any nonempty additive Sidon subset `A` of a finite additive
commutative group `G` satisfies `#A * (#A - 1) + 1 ≤ Fintype.card G`. -/]
theorem card_mul_pred_add_one_le_card_of_isMulSidon {A : Finset G} (hA : A.Nonempty)
    (hS : Set.IsMulSidon (A : Set G)) : #A * (#A - 1) + 1 ≤ Fintype.card G := by
  classical
  rw [← (card_div_self_eq_iff_isMulSidon hA).mpr hS]
  exact card_le_univ (A / A)

variable [DecidableEq G]

/-- A nonempty multiplicative Sidon subset `A` of a finite commutative group `G` achieves
`#A * (#A - 1) + 1 = Fintype.card G` if and only if `A / A = Finset.univ` (i.e., `A` is a planar
difference set). -/
@[to_additive card_mul_pred_add_one_eq_card_iff_sub_self_eq_univ
/-- A nonempty additive Sidon subset `A` of a finite additive commutative group `G` achieves
`#A * (#A - 1) + 1 = Fintype.card G` if and only if `A - A = Finset.univ` (i.e., `A` is a planar
difference set). -/]
theorem card_mul_pred_add_one_eq_card_iff_div_self_eq_univ {A : Finset G} (hA : A.Nonempty)
    (hS : Set.IsMulSidon (A : Set G)) :
    #A * (#A - 1) + 1 = Fintype.card G ↔ A / A = Finset.univ := by
  rw [← (card_div_self_eq_iff_isMulSidon hA).mpr hS, card_eq_iff_eq_univ]

end Singer

section ErdosTuran

private lemma sq_card_eq_card_add_two_mul_card_lt (S : Finset ℕ) :
    #S ^ 2 = #S + 2 * #{x ∈ S ×ˢ S | x.1 < x.2} := by
  set u : Finset (ℕ × ℕ) := {x ∈ S ×ˢ S | x.1 < x.2}
  set v : Finset (ℕ × ℕ) := {x ∈ S ×ˢ S | x.2 < x.1}
  have disj : Disjoint u v := by grind [disjoint_left]
  have union : u.disjUnion v disj = S.offDiag := by grind
  have swap : #u = #v := Finset.card_equiv (Equiv.prodComm ℕ ℕ) (by grind)
  have hcard : #u + #v = #S * #S - #S := by rw [← card_disjUnion u v disj, union, offDiag_card]
  have hle : #S ≤ #S * #S := Nat.le_mul_self #S
  have hsq : #S ^ 2 = #S * #S := sq #S
  omega

/-- The Erdős–Turán windowed inequality for an additive Sidon subset `A ⊆ Finset.range N`:
for every `N : ℕ` and every window length `m ≥ 1`, `m * #A ^ 2 ≤ (N + m - 1) * (#A + m - 1)`. -/
theorem mul_card_sq_le_erdos_turan {N m : ℕ} {A : Finset ℕ} (hm : 1 ≤ m)
    (hAN : A ⊆ Finset.range N) (hS : Set.IsAddSidon (A : Set ℕ)) :
    m * #A ^ 2 ≤ (N + m - 1) * (#A + m - 1) := by
  let M := N + m - 1
  let W (j : ℕ) : Finset ℕ := A.filter fun a ↦ a ≤ j ∧ j < a + m
  let P : Finset (ℕ × ℕ) := (A ×ˢ A).filter fun p ↦ p.1 < p.2 ∧ p.2 < p.1 + m
  have h_filter_a : ∀ a ∈ A, #{j ∈ range M | a ≤ j ∧ j < a + m} = m := by
    intro a ha
    have haN : a < N := mem_range.mp (hAN ha)
    have h_eq : {j ∈ range M | a ≤ j ∧ j < a + m} = Ico a (a + m) := by
      ext j
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    rw [h_eq, Nat.card_Ico, Nat.add_sub_cancel_left]
  have h_sum_W : ∑ j ∈ range M, #(W j) = m * #A := by
    simp_rw [W, card_filter]
    rw [sum_comm]
    simp_rw [← card_filter]
    rw [sum_congr rfl h_filter_a, sum_const, smul_eq_mul, mul_comm]
  have h_filter_W (j : ℕ) :
      {x ∈ W j ×ˢ W j | x.1 < x.2} = {p ∈ P | p.2 ≤ j ∧ j < p.1 + m} := by
    ext ⟨a, b⟩
    simp only [W, P, mem_filter, mem_product]
    exact ⟨fun ⟨⟨⟨ha, _, hjam⟩, hb, hbj, _⟩, hab⟩ ↦
      ⟨⟨⟨ha, hb⟩, hab, by omega⟩, hbj, hjam⟩,
      fun ⟨⟨⟨ha, hb⟩, hab, _⟩, hbj, hjam⟩ ↦
      ⟨⟨⟨ha, by omega, hjam⟩, hb, hbj, by omega⟩, hab⟩⟩
  have h_filter_p : ∀ p ∈ P, #{j ∈ range M | p.2 ≤ j ∧ j < p.1 + m} = p.1 + m - p.2 := by
    rintro ⟨a, b⟩ hp
    simp only [P, mem_filter, mem_product] at hp
    have haN : a < N := mem_range.mp (hAN hp.1.1)
    have h_eq : {j ∈ range M | b ≤ j ∧ j < a + m} = Ico b (a + m) := by
      ext j
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    rw [h_eq, Nat.card_Ico]
  have h_sum_pairs :
      ∑ j ∈ range M, #{x ∈ W j ×ˢ W j | x.1 < x.2} = ∑ p ∈ P, (p.1 + m - p.2) := by
    simp_rw [h_filter_W, card_filter]
    rw [sum_comm]
    simp_rw [← card_filter]
    exact sum_congr rfl h_filter_p
  let f : ℕ × ℕ → ℕ := fun p ↦ p.1 + m - p.2
  have hf_inj : (P : Set (ℕ × ℕ)).InjOn f := by
    rintro ⟨a, b⟩ hp ⟨c, d⟩ hq hfeq
    simp only [P, mem_coe, mem_filter, mem_product] at hp hq
    simp only [f] at hfeq
    have habcd : a + d = c + b := by omega
    rcases hS hp.1.1 hq.1.2 hq.1.1 hp.1.2 habcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · omega
  have hf_sub : P.image f ⊆ range m := by
    intro k hk
    rcases mem_image.mp hk with ⟨⟨a, b⟩, hp, rfl⟩
    simp only [P, mem_filter, mem_product] at hp
    simp only [f, mem_range]
    omega
  have h_two_sum : 2 * ∑ p ∈ P, (p.1 + m - p.2) ≤ m * (m - 1) := by
    have h1 : ∑ p ∈ P, (p.1 + m - p.2) = ∑ k ∈ P.image f, k :=
      (sum_image (f := id) hf_inj).symm
    have h2 : ∑ k ∈ P.image f, k ≤ ∑ k ∈ range m, k :=
      sum_le_sum_of_subset hf_sub
    have h3 := sum_range_id_mul_two m
    omega
  have h_sum_sq : ∑ j ∈ range M, #(W j) ^ 2 ≤ m * (#A + m - 1) := by
    simp_rw [sq_card_eq_card_add_two_mul_card_lt]
    rw [sum_add_distrib, ← mul_sum, h_sum_W, h_sum_pairs]
    calc
      m * #A + 2 * ∑ p ∈ P, (p.1 + m - p.2) ≤ m * #A + m * (m - 1) :=
        Nat.add_le_add_left h_two_sum (m * #A)
      _ = m * (#A + m - 1) := by
        rw [← mul_add, Nat.add_sub_assoc hm]
  have h_cs : (m * #A) ^ 2 ≤ M * ∑ j ∈ range M, #(W j) ^ 2 := by
    simpa [h_sum_W] using sum_mul_sq_le_sq_mul_sq (range M) 1 (fun j ↦ #(W j))
  have h_mul : m * (m * #A ^ 2) ≤ m * (M * (#A + m - 1)) := by
    calc
      m * (m * #A ^ 2) = (m * #A) ^ 2 := by ring
      _ ≤ M * ∑ j ∈ range M, #(W j) ^ 2 := h_cs
      _ ≤ M * (m * (#A + m - 1)) := Nat.mul_le_mul_left M h_sum_sq
      _ = m * (M * (#A + m - 1)) := by ring
  exact Nat.le_of_mul_le_mul_left h_mul hm

/-- The Erdős–Turán upper bound on the size of an additive Sidon subset of `{0, ..., N - 1}`:
`(#A : ℝ) < Real.sqrt N + (N : ℝ) ^ (1 / 4 : ℝ) + 1`. -/
theorem card_lt_sqrt_add_rpow_quarter_add_one {N : ℕ} {A : Finset ℕ} (hN : 1 ≤ N)
    (hAN : A ⊆ Finset.range N) (hS : Set.IsAddSidon (A : Set ℕ)) :
    (#A : ℝ) < Real.sqrt N + (N : ℝ) ^ (1 / 4 : ℝ) + 1 := by
  let u : ℝ := (N : ℝ) ^ (1 / 4 : ℝ)
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hu1 : 1 ≤ u := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have hu0 : 0 < u := by linarith
  have hu2 : u ^ 2 = Real.sqrt N := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast u 2, ← Real.rpow_mul hN0]
    norm_num
  have hu4 : u ^ 4 = (N : ℝ) := by
    rw [← Real.rpow_natCast u 4, ← Real.rpow_mul hN0]
    norm_num
  let k : ℕ := ⌊u ^ 3⌋₊
  let t : ℝ := (k : ℝ)
  let s : ℝ := u ^ 3 - t
  have ht_le : t ≤ u ^ 3 := Nat.floor_le (by positivity)
  have hu3_lt : u ^ 3 < t + 1 := Nat.lt_floor_add_one (u ^ 3)
  have hs0 : 0 ≤ s := sub_nonneg.mpr ht_le
  have hs1 : 0 < 1 - s := by linarith
  have ht_nonneg : 0 ≤ t := Nat.cast_nonneg k
  have het_nat := mul_card_sq_le_erdos_turan (Nat.le_add_left 1 k) hAN hS
  rw [Nat.add_succ_sub_one, Nat.add_succ_sub_one] at het_nat
  have het : (t + 1) * (#A : ℝ) ^ 2 ≤ (u ^ 4 + t) * ((#A : ℝ) + t) := by
    have hcast : ((k + 1 : ℕ) : ℝ) * (#A : ℝ) ^ 2 ≤
        ((N + k : ℕ) : ℝ) * ((#A + k : ℕ) : ℝ) := by exact_mod_cast het_nat
    push_cast at hcast
    rwa [← hu4] at hcast
  rw [← hu2]
  by_contra! hge
  let y : ℝ := u ^ 2 + u + 1
  let d : ℝ := (#A : ℝ) - y
  have hd0 : 0 ≤ d := sub_nonneg.mpr hge
  have h_id :
      (t + 1) * (#A : ℝ) ^ 2 - (u ^ 4 + t) * ((#A : ℝ) + t) =
        (1 - s) * (u ^ 5 + u ^ 4 + 2 * u ^ 3 + 3 * u ^ 2 + 2 * u + 1) +
          s * (u ^ 5 + u ^ 4 + 2 * u ^ 3 + u ^ 2 + u) + s * (1 - s) +
          d * (2 * u ^ 5 + u ^ 4 + u ^ 3 + 2 * (1 - s) * (u ^ 2 + u + 1) + s + (t + 1) * d) := by
    dsimp [y, d, s]
    ring
  have h_pos : 0 < (t + 1) * (#A : ℝ) ^ 2 - (u ^ 4 + t) * ((#A : ℝ) + t) := by
    rw [h_id]
    positivity
  linarith

end ErdosTuran

end Finset

namespace ZMod

/-- For any positive modulus `p`, the finite parabola `Finset.parabolaSidonFinset (ZMod p)` in
`ZMod p × ZMod p` has cardinality `p`. -/
theorem card_parabolaSidonFinset (p : ℕ) [NeZero p] :
    #(Finset.parabolaSidonFinset (ZMod p)) = p := by
  simp

/-- For any odd prime `p`, the finite parabola `Finset.parabolaSidonFinset (ZMod p)` is an additive
Sidon set in `ZMod p × ZMod p`. -/
theorem isAddSidon_parabolaSidonFinset {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Set.IsAddSidon (Finset.parabolaSidonFinset (ZMod p) : Set (ZMod p × ZMod p)) := by
  rw [Finset.coe_parabolaSidonFinset]
  refine Set.isAddSidon_parabolaSidon ?_
  intro h2
  have hp_dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) hp_dvd
  have hp_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
  exact hp2 (le_antisymm hp_le hp_ge)

end ZMod

namespace Finset

/-- For any odd prime `p`, Erdős's parabola construction `erdosParabolaSidon p` is an additive
Sidon set in `ℕ`. -/
theorem isAddSidon_erdosParabolaSidon {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Set.IsAddSidon (erdosParabolaSidon p : Set ℕ) := by
  intro n₁ hn₁ n₂ hn₂ n₃ hn₃ n₄ hn₄ hsum
  rw [mem_coe, mem_erdosParabolaSidon_iff] at hn₁ hn₂ hn₃ hn₄
  rcases hn₁ with ⟨x₁, hx₁, rfl⟩
  rcases hn₂ with ⟨x₂, hx₂, rfl⟩
  rcases hn₃ with ⟨x₃, hx₃, rfl⟩
  rcases hn₄ with ⟨x₄, hx₄, rfl⟩
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hr₁ : x₁ ^ 2 % p < p := Nat.mod_lt _ hp0
  have hr₂ : x₂ ^ 2 % p < p := Nat.mod_lt _ hp0
  have hr₃ : x₃ ^ 2 % p < p := Nat.mod_lt _ hp0
  have hr₄ : x₄ ^ 2 % p < p := Nat.mod_lt _ hp0
  have hx_sum : x₁ + x₂ = x₃ + x₄ := by
    rcases lt_trichotomy (x₁ + x₂) (x₃ + x₄) with hlt | heq | hgt
    · have hle : 2 * p * x₁ + 2 * p * x₂ + 2 * p ≤ 2 * p * x₃ + 2 * p * x₄ := by
        calc
          2 * p * x₁ + 2 * p * x₂ + 2 * p = 2 * p * (x₁ + x₂ + 1) := by ring
          _ ≤ 2 * p * (x₃ + x₄) := Nat.mul_le_mul_left (2 * p) hlt
          _ = 2 * p * x₃ + 2 * p * x₄ := by ring
      omega
    · exact heq
    · have hle : 2 * p * x₃ + 2 * p * x₄ + 2 * p ≤ 2 * p * x₁ + 2 * p * x₂ := by
        calc
          2 * p * x₃ + 2 * p * x₄ + 2 * p = 2 * p * (x₃ + x₄ + 1) := by ring
          _ ≤ 2 * p * (x₁ + x₂) := Nat.mul_le_mul_left (2 * p) hgt
          _ = 2 * p * x₁ + 2 * p * x₂ := by ring
      omega
  have hr_sum : x₁ ^ 2 % p + x₂ ^ 2 % p = x₃ ^ 2 % p + x₄ ^ 2 % p := by
    have : 2 * p * x₁ + 2 * p * x₂ = 2 * p * x₃ + 2 * p * x₄ := by
      calc
        2 * p * x₁ + 2 * p * x₂ = 2 * p * (x₁ + x₂) := by ring
        _ = 2 * p * (x₃ + x₄) := congrArg (2 * p * ·) hx_sum
        _ = 2 * p * x₃ + 2 * p * x₄ := by ring
    omega
  have hpar :
      ((x₁ : ZMod p), (x₁ : ZMod p) ^ 2) + ((x₂ : ZMod p), (x₂ : ZMod p) ^ 2) =
        ((x₃ : ZMod p), (x₃ : ZMod p) ^ 2) + ((x₄ : ZMod p), (x₄ : ZMod p) ^ 2) := by
    ext
    · simpa [Nat.cast_add] using congrArg (Nat.cast : ℕ → ZMod p) hx_sum
    · have hcast := congrArg (Nat.cast : ℕ → ZMod p) hr_sum
      simpa [Nat.cast_add, ZMod.natCast_mod, Nat.cast_pow] using hcast
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h20
    have hp_dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hp_dvd) (Fact.out : p.Prime).two_le)
  rcases Set.isAddSidon_parabolaSidon h2
      (Set.mem_parabolaSidon_iff.mpr rfl) (Set.mem_parabolaSidon_iff.mpr rfl)
      (Set.mem_parabolaSidon_iff.mpr rfl) (Set.mem_parabolaSidon_iff.mpr rfl) hpar with
    ⟨h13, h24⟩ | ⟨h14, h23⟩
  · have hx13 : x₁ = x₃ := by
      have := congrArg ZMod.val (Prod.mk.inj h13).1
      rwa [ZMod.val_natCast_of_lt hx₁, ZMod.val_natCast_of_lt hx₃] at this
    have hx24 : x₂ = x₄ := by
      have := congrArg ZMod.val (Prod.mk.inj h24).1
      rwa [ZMod.val_natCast_of_lt hx₂, ZMod.val_natCast_of_lt hx₄] at this
    subst hx13 hx24
    exact Or.inl ⟨rfl, rfl⟩
  · have hx14 : x₁ = x₄ := by
      have := congrArg ZMod.val (Prod.mk.inj h14).1
      rwa [ZMod.val_natCast_of_lt hx₁, ZMod.val_natCast_of_lt hx₄] at this
    have hx23 : x₂ = x₃ := by
      have := congrArg ZMod.val (Prod.mk.inj h23).1
      rwa [ZMod.val_natCast_of_lt hx₂, ZMod.val_natCast_of_lt hx₃] at this
    subst hx14 hx23
    exact Or.inr ⟨rfl, rfl⟩

end Finset
