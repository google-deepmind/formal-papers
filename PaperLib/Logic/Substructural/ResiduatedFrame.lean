/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Order.ResiduatedGroupoid

import Mathlib.Order.BooleanAlgebra.Set

/-!
# Residuated Frames, Complex Residuated Boolean Algebras, and Prime Filter Representation

Under standard Lean axioms, this module formalizes unital ternary residuated frames (Lambek
frames), their complex residuated Boolean algebras, and the Jónsson–Tarski / Urquhart prime filter
frame representation theorem for nonassociative residuated Boolean algebras:

1. **Residuated frames and complex algebras (`PaperLib.ResiduatedFrame`,
   `PaperLib.ResiduatedFrame.ComplexAlgebra`,
   `PaperLib.ResiduatedFrame.ComplexAlgebra.instResiduatedBooleanAlgebra`)**: ternary relational
   frames `𝔉 = (P, I, R)` with two-sided relational unit subset `I ⊆ P` whose powerset carries a
   generally nonassociative `ResiduatedBooleanAlgebra` structure via relational product and
   residuals.
2. **Prime filter frame relation (`PaperLib.ResiduatedBooleanAlgebra.primeRel`)**: equivalences
   between the multiplicative clause `∀ a ∈ F, ∀ b ∈ G, a * b ∈ H` and the left/right residual
   clauses, existence of left and right unital prime filters (`exists_unital_primes`), and
   witness lemmas (`primeRel_exists_mul`, `primeRel_exists_ldiv`, `primeRel_exists_rdiv`).
3. **Prime filter representation (`PaperLib.ResiduatedBooleanAlgebra.associatedFrame`,
   `PaperLib.ResiduatedBooleanAlgebra.toComplexAlgebra`)**: embeds every residuated Boolean algebra
   `B` injectively and order-isomorphically onto a subalgebra of the complex residuated Boolean
   algebra of its prime filter frame via `a ↦ {F | a ∈ F}`.

## Main definitions

* `PaperLib.ResiduatedFrame`: ternary relational frame `(P, I, R)` with two-sided unit subset `I`.
* `PaperLib.ResiduatedFrame.ComplexAlgebra`: powerset complex residuated Boolean algebra of a
  residuated frame.
* `PaperLib.ResiduatedBooleanAlgebra.primeRel`: ternary relation `∀ a b, a ∈ F → b ∈ G → a * b ∈ H`
  on order filters of a residuated Boolean algebra.
* `PaperLib.ResiduatedBooleanAlgebra.associatedFrame`: prime filter residuated frame of a
  residuated Boolean algebra.
* `PaperLib.ResiduatedBooleanAlgebra.toComplexAlgebra`: canonical representation map
  `a ↦ ⟨{F | a ∈ F.1}⟩` into the complex algebra of `associatedFrame B`.

## Main results

* `PaperLib.ResiduatedBooleanAlgebra.primeRel_iff_ldiv`,
  `PaperLib.ResiduatedBooleanAlgebra.primeRel_iff_rdiv`: residual characterizations of `primeRel`.
* `PaperLib.ResiduatedBooleanAlgebra.exists_unital_primes`: existence of left and right unit prime
  filters for every prime filter.
* `PaperLib.ResiduatedBooleanAlgebra.exists_primes_primeRel`,
  `PaperLib.ResiduatedBooleanAlgebra.primeRel_exists_mul`,
  `PaperLib.ResiduatedBooleanAlgebra.primeRel_exists_ldiv`,
  `PaperLib.ResiduatedBooleanAlgebra.primeRel_exists_rdiv`: relational witness theorems for `*`,
  `ldiv`, and `rdiv`.
* `PaperLib.ResiduatedBooleanAlgebra.toComplexAlgebra_injective`,
  `PaperLib.ResiduatedBooleanAlgebra.toComplexAlgebra_le_iff`,
  `PaperLib.ResiduatedBooleanAlgebra.toComplexAlgebra_mul`,
  `PaperLib.ResiduatedBooleanAlgebra.toComplexAlgebra_ldiv`,
  `PaperLib.ResiduatedBooleanAlgebra.toComplexAlgebra_rdiv`: full homomorphism and order-embedding
  properties of the prime filter representation.

## References

* B. Jónsson and A. Tarski, *Boolean algebras with operators. Part I*, American Journal of
  Mathematics **73** (1951), 891–939, doi:10.2307/2372123.
* C. J. Van Alten, *Representable biresiduated lattices*, Journal of Algebra **322** (2009),
  2054–2070, doi:10.1016/j.jalgebra.2009.06.017.
* N. Galatos and P. Jipsen, *Distributive residuated frames and generalized bunched implication
  algebras*, Algebra Universalis **78** (2017), 303–336, doi:10.1007/s00012-017-0456-x.
* Paweł Płaczek, *Complexity of Nonassociative Lambek Calculus with classical logic*,
  arXiv:2501.00493 (2024) (source licensed under CC BY 4.0).

## Tags

residuated frame, complex algebra, prime filter representation, Lambek frame, Boolean algebra with
operators
-/

public section

namespace PaperLib

universe u

/-- A unital residuated frame `𝔉 = (P, I, R)` consisting of a world carrier `P`, a unit subset
`I ⊆ P`, and a ternary accessibility relation `R ⊆ P × P × P` such that every world admits left
and right unit witnesses in `I` and acting by any unit fixes the world. -/
@[ext]
structure ResiduatedFrame where
  /-- World carrier `P`. -/
  carrier : Type u
  /-- Distinguished unit subset `I ⊆ P`. -/
  unit : Set carrier
  /-- Ternary accessibility relation `R ⊆ P × P × P`. -/
  rel : Set (carrier × carrier × carrier)
  /-- Every world has right and left unit witnesses in `unit`. -/
  unit_exists : ∀ x : carrier, ∃ y ∈ unit, ∃ z ∈ unit, (x, y, x) ∈ rel ∧ (z, x, x) ∈ rel
  /-- Acting on the right or left by an element of `unit` fixes the world. -/
  unit_eq : ∀ {x y z : carrier}, y ∈ unit → ((x, y, z) ∈ rel ∨ (y, x, z) ∈ rel) → x = z

namespace ResiduatedFrame

/-- The complex Boolean algebra `B_𝔉` of a residuated frame `𝔉`, wrapping subsets of `𝔉.carrier`. -/
@[ext]
structure ComplexAlgebra (𝔉 : ResiduatedFrame.{u}) where
  /-- Underlying subset of `𝔉.carrier`. -/
  val : Set 𝔉.carrier

namespace ComplexAlgebra

/-- Relational product `X * Y = {z | ∃ x ∈ X, ∃ y ∈ Y, (x, y, z) ∈ R}`. -/
@[expose]
def mul {𝔉 : ResiduatedFrame.{u}} (X Y : ComplexAlgebra 𝔉) : ComplexAlgebra 𝔉 :=
  ⟨{z | ∃ x ∈ X.val, ∃ y ∈ Y.val, (x, y, z) ∈ 𝔉.rel}⟩

/-- Relational left residual `X \ Y = {y | ∀ x z, (x, y, z) ∈ R → x ∈ X → z ∈ Y}`. -/
@[expose]
def ldiv {𝔉 : ResiduatedFrame.{u}} (X Y : ComplexAlgebra 𝔉) : ComplexAlgebra 𝔉 :=
  ⟨{y | ∀ x z, (x, y, z) ∈ 𝔉.rel → x ∈ X.val → z ∈ Y.val}⟩

/-- Relational right residual `Y / X = {x | ∀ y z, (x, y, z) ∈ R → y ∈ X → z ∈ Y}`. -/
@[expose]
def rdiv {𝔉 : ResiduatedFrame.{u}} (Y X : ComplexAlgebra 𝔉) : ComplexAlgebra 𝔉 :=
  ⟨{x | ∀ y z, (x, y, z) ∈ 𝔉.rel → y ∈ X.val → z ∈ Y.val}⟩

/-- The complex algebra of any residuated frame is a (generally nonassociative) residuated Boolean
algebra. -/
instance instResiduatedBooleanAlgebra (𝔉 : ResiduatedFrame.{u}) :
    ResiduatedBooleanAlgebra (ComplexAlgebra 𝔉) where
  toBooleanAlgebra :=
    { le := fun X Y ↦ X.val ⊆ Y.val
      le_refl := fun _ ↦ Set.Subset.rfl
      le_trans := fun _ _ _ h₁ h₂ ↦ h₁.trans h₂
      le_antisymm := fun _ _ h₁ h₂ ↦ ComplexAlgebra.ext (Set.Subset.antisymm h₁ h₂)
      sup := fun X Y ↦ ⟨X.val ∪ Y.val⟩
      le_sup_left := fun _ _ ↦ Set.subset_union_left
      le_sup_right := fun _ _ ↦ Set.subset_union_right
      sup_le := fun _ _ _ h₁ h₂ ↦ Set.union_subset h₁ h₂
      inf := fun X Y ↦ ⟨X.val ∩ Y.val⟩
      inf_le_left := fun _ _ ↦ Set.inter_subset_left
      inf_le_right := fun _ _ ↦ Set.inter_subset_right
      le_inf := fun _ _ _ h₁ h₂ ↦ Set.subset_inter h₁ h₂
      le_sup_inf := fun X Y Z ↦ by
        change (X.val ∪ Y.val) ∩ (X.val ∪ Z.val) ⊆ X.val ∪ (Y.val ∩ Z.val)
        rw [← Set.union_inter_distrib_left]
      top := ⟨Set.univ⟩
      le_top := fun _ ↦ Set.subset_univ _
      bot := ⟨∅⟩
      bot_le := fun _ ↦ Set.empty_subset _
      compl := fun X ↦ ⟨X.valᶜ⟩
      sdiff := fun X Y ↦ ⟨X.val \ Y.val⟩
      himp := fun X Y ↦ ⟨Y.val ∪ X.valᶜ⟩
      inf_compl_le_bot := fun X ↦ by
        change X.val ∩ X.valᶜ ⊆ ∅
        simp
      top_le_sup_compl := fun X ↦ by
        change Set.univ ⊆ X.val ∪ X.valᶜ
        simp
      sdiff_eq := fun _ _ ↦ ComplexAlgebra.ext rfl
      himp_eq := fun _ _ ↦ ComplexAlgebra.ext rfl }
  toMul := ⟨ComplexAlgebra.mul⟩
  toOne := ⟨⟨𝔉.unit⟩⟩
  ldiv := ComplexAlgebra.ldiv
  rdiv := ComplexAlgebra.rdiv
  mul_le_iff_le_ldiv X Y Z :=
    ⟨fun h _ hy x z hrel hx ↦ h ⟨x, hx, _, hy, hrel⟩,
     fun h _ ⟨x, hx, _, hy, hrel⟩ ↦ h hy x _ hrel hx⟩
  mul_le_iff_le_rdiv X Y Z :=
    ⟨fun h _ hx y z hrel hy ↦ h ⟨_, hx, y, hy, hrel⟩,
     fun h _ ⟨_, hx, y, hy, hrel⟩ ↦ h hx y _ hrel hy⟩
  one_mul X := by
    apply ComplexAlgebra.ext
    ext z
    constructor
    · rintro ⟨u, hu, y, hy, hrel⟩
      have hyz : y = z := 𝔉.unit_eq hu (Or.inr hrel)
      rwa [← hyz]
    · intro hz
      rcases 𝔉.unit_exists z with ⟨_, _, u, hu, _, hrel⟩
      exact ⟨u, hu, z, hz, hrel⟩
  mul_one X := by
    apply ComplexAlgebra.ext
    ext z
    constructor
    · rintro ⟨x, hx, u, hu, hrel⟩
      have hxz : x = z := 𝔉.unit_eq hu (Or.inl hrel)
      rwa [← hxz]
    · intro hz
      rcases 𝔉.unit_exists z with ⟨u, hu, _, _, hrel, _⟩
      exact ⟨z, hz, u, hu, hrel⟩

/-- Order characterization on `ComplexAlgebra 𝔉`. -/
theorem le_iff {𝔉 : ResiduatedFrame.{u}} (X Y : ComplexAlgebra 𝔉) :
    X ≤ Y ↔ X.val ⊆ Y.val :=
  Iff.rfl

@[simp, grind =]
theorem val_top {𝔉 : ResiduatedFrame.{u}} : (⊤ : ComplexAlgebra 𝔉).val = Set.univ := rfl

@[simp, grind =]
theorem val_bot {𝔉 : ResiduatedFrame.{u}} : (⊥ : ComplexAlgebra 𝔉).val = ∅ := rfl

@[simp, grind =]
theorem val_one {𝔉 : ResiduatedFrame.{u}} : (1 : ComplexAlgebra 𝔉).val = 𝔉.unit := rfl

@[simp, grind =]
theorem val_sup {𝔉 : ResiduatedFrame.{u}} (X Y : ComplexAlgebra 𝔉) :
    (X ⊔ Y).val = X.val ∪ Y.val := rfl

@[simp, grind =]
theorem val_inf {𝔉 : ResiduatedFrame.{u}} (X Y : ComplexAlgebra 𝔉) :
    (X ⊓ Y).val = X.val ∩ Y.val := rfl

@[simp, grind =]
theorem val_compl {𝔉 : ResiduatedFrame.{u}} (X : ComplexAlgebra 𝔉) :
    (Xᶜ).val = (X.val)ᶜ := rfl

@[simp, grind =]
theorem val_mul {𝔉 : ResiduatedFrame.{u}} (X Y : ComplexAlgebra 𝔉) :
    (X * Y).val = {z | ∃ x ∈ X.val, ∃ y ∈ Y.val, (x, y, z) ∈ 𝔉.rel} := rfl

@[simp, grind =]
theorem val_ldiv {𝔉 : ResiduatedFrame.{u}} (X Y : ComplexAlgebra 𝔉) :
    (ResiduatedGroupoid.ldiv X Y).val =
      {y | ∀ x z, (x, y, z) ∈ 𝔉.rel → x ∈ X.val → z ∈ Y.val} := rfl

@[simp, grind =]
theorem val_rdiv {𝔉 : ResiduatedFrame.{u}} (Y X : ComplexAlgebra 𝔉) :
    (ResiduatedGroupoid.rdiv Y X).val =
      {x | ∀ y z, (x, y, z) ∈ 𝔉.rel → y ∈ X.val → z ∈ Y.val} := rfl

end ComplexAlgebra

-- Private nonassociative 3-world witness verifying genuine nonassociativity of ComplexAlgebra.
private abbrev sampleNonAssocFrame : ResiduatedFrame.{0} where
  carrier := Fin 3
  unit := {0}
  rel := {t | (t.1 = 0 ∧ t.2.1 = t.2.2) ∨ (t.2.1 = 0 ∧ t.1 = t.2.2) ∨
    (t.1 = 1 ∧ t.2.1 = 1 ∧ t.2.2 = 2) ∨ (t.1 = 2 ∧ t.2.1 = 1 ∧ t.2.2 = 1)}
  unit_exists x := ⟨0, rfl, 0, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inl ⟨rfl, rfl⟩⟩
  unit_eq {x y z} hy h := by
    have hy0 : y = 0 := hy
    subst hy0
    rcases h with (⟨hx0, hz⟩ | ⟨_, hxz⟩ | ⟨_, h10, _⟩ | ⟨_, h10, _⟩) |
      (⟨_, hxz⟩ | ⟨hx0, hz⟩ | ⟨h10, _, _⟩ | ⟨h20, _, _⟩)
    · exact hx0.trans hz
    · exact hxz
    · cases h10
    · cases h10
    · exact hxz
    · exact hx0.trans hz
    · cases h10
    · cases h20

private theorem sampleNonAssocFrame_not_assoc :
    ∃ a b c : ComplexAlgebra sampleNonAssocFrame, (a * b) * c ≠ a * (b * c) := by
  let a : ComplexAlgebra sampleNonAssocFrame := ⟨{(1 : Fin 3)}⟩
  refine ⟨a, a, a, fun heq ↦ ?_⟩
  have h1_lhs : (1 : Fin 3) ∈ ((a * a) * a).val :=
    ⟨2, ⟨1, rfl, 1, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩,
      1, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
  have h1_rhs : (1 : Fin 3) ∈ (a * (a * a)).val := heq ▸ h1_lhs
  rcases h1_rhs with ⟨x, hx, y, ⟨u, hu, v, hv, huv⟩, hxy⟩
  have hx1 : x = 1 := hx
  have hu1 : u = 1 := hu
  have hv1 : v = 1 := hv
  subst hx1 hu1 hv1
  have hy2 : y = 2 := by
    simp only [sampleNonAssocFrame, Set.mem_ofPred_eq] at huv
    rcases huv with ⟨h10, _⟩ | ⟨h10, _⟩ | ⟨_, _, hy⟩ | ⟨h12, _, _⟩
    · exact absurd h10 (by decide)
    · exact absurd h10 (by decide)
    · exact hy
    · exact absurd h12 (by decide)
  subst hy2
  simp only [sampleNonAssocFrame, Set.mem_ofPred_eq] at hxy
  rcases hxy with ⟨h10, _⟩ | ⟨h20, _⟩ | ⟨_, h21, _⟩ | ⟨h12, _, _⟩
  · exact absurd h10 (by decide)
  · exact absurd h20 (by decide)
  · exact absurd h21 (by decide)
  · exact absurd h12 (by decide)

end ResiduatedFrame

namespace ResiduatedBooleanAlgebra

/-- Ternary accessibility relation `ℛ_B(F, G, H)` on order filters of a residuated Boolean
algebra: `∀ a ∈ F, ∀ b ∈ G, a * b ∈ H`. -/
def primeRel {B : Type u} [ResiduatedBooleanAlgebra B] (F G H : Order.PFilter B) : Prop :=
  ∀ a b : B, a ∈ F → b ∈ G → a * b ∈ H

/-- Equivalence of `primeRel` with the left-residual condition `a ∈ F → a \ b ∈ G → b ∈ H`. -/
theorem primeRel_iff_ldiv {B : Type u} [ResiduatedBooleanAlgebra B] (F G H : Order.PFilter B) :
    primeRel F G H ↔ ∀ a b : B, a ∈ F → ResiduatedGroupoid.ldiv a b ∈ G → b ∈ H :=
  ⟨fun h a b ha hab ↦ H.mem_of_le (ResiduatedGroupoid.mul_ldiv_le a b) (h a _ ha hab),
   fun h a b ha hb ↦ h a (a * b) ha (G.mem_of_le (ResiduatedGroupoid.le_ldiv_mul a b) hb)⟩

/-- Equivalence of `primeRel` with the right-residual condition `b / a ∈ F → a ∈ G → b ∈ H`. -/
theorem primeRel_iff_rdiv {B : Type u} [ResiduatedBooleanAlgebra B] (F G H : Order.PFilter B) :
    primeRel F G H ↔ ∀ a b : B, ResiduatedGroupoid.rdiv b a ∈ F → a ∈ G → b ∈ H :=
  ⟨fun h a b hba ha ↦ H.mem_of_le (ResiduatedGroupoid.rdiv_mul_le b a) (h _ a hba ha),
   fun h a b ha hb ↦ h b (a * b) (F.mem_of_le (ResiduatedGroupoid.le_rdiv_mul a b) ha) hb⟩

/-- Every prime filter `F` of a residuated Boolean algebra admits prime filters `P, Q` containing
`1` such that `primeRel F P F` and `primeRel Q F F`. -/
theorem exists_unital_primes {B : Type u} [ResiduatedBooleanAlgebra B]
    {F : Order.PFilter B} (hF : F.IsPrime) :
    ∃ P Q : Order.PFilter B, P.IsPrime ∧ Q.IsPrime ∧ (1 : B) ∈ P ∧ (1 : B) ∈ Q ∧
      primeRel F P F ∧ primeRel Q F F := by
  have h1_right : ∀ x ∈ F, ∀ y ∈ Order.PFilter.principal (1 : B), x * y ∈ F := fun x hx y hy ↦ by
    have hy' : (1 : B) ≤ y := Order.PFilter.mem_principal.mp hy
    exact F.mem_of_le (by simpa using ResiduatedGroupoid.mul_le_mul_left' (a := x) hy') hx
  have h1_left : ∀ x ∈ Order.PFilter.principal (1 : B), ∀ y ∈ F, x * y ∈ F := fun x hx y hy ↦ by
    have hx' : (1 : B) ≤ x := Order.PFilter.mem_principal.mp hx
    exact F.mem_of_le (by simpa using ResiduatedGroupoid.mul_le_mul_right' (c := y) hx') hy
  obtain ⟨P, hPp, h1P, hPmul⟩ := exists_prime_mul_right hF h1_right
  obtain ⟨Q, hQp, h1Q, hQmul⟩ := exists_prime_mul_left hF h1_left
  exact ⟨P, Q, hPp, hQp, Order.PFilter.principal_le_iff.mp h1P,
    Order.PFilter.principal_le_iff.mp h1Q,
    fun a b ha hb ↦ hPmul a ha b hb, fun a b ha hb ↦ hQmul a ha b hb⟩

/-- If `F * G ⊆ H` for order filters `F, G` and a prime filter `H`, then `F` and `G` extend
simultaneously to prime filters `F' ≥ F` and `G' ≥ G` satisfying `primeRel F' G' H`. -/
theorem exists_primes_primeRel {B : Type u} [ResiduatedBooleanAlgebra B]
    {F G H : Order.PFilter B} (hH : H.IsPrime) (hmul : ∀ x ∈ F, ∀ y ∈ G, x * y ∈ H) :
    ∃ F' G' : Order.PFilter B, F'.IsPrime ∧ G'.IsPrime ∧ F ≤ F' ∧ G ≤ G' ∧
      primeRel F' G' H := by
  obtain ⟨F', hF'p, hFF', hF'mul⟩ := exists_prime_mul_left hH hmul
  obtain ⟨G', hG'p, hGG', hG'mul⟩ := exists_prime_mul_right hH hF'mul
  exact ⟨F', G', hF'p, hG'p, hFF', hGG', fun a b ha hb ↦ hG'mul a ha b hb⟩

/-- Multiplicative witness theorem: if `a * b ∈ H` for a prime filter `H`, there exist prime
filters `F, G` with `a ∈ F`, `b ∈ G`, and `primeRel F G H`. -/
theorem primeRel_exists_mul {B : Type u} [ResiduatedBooleanAlgebra B]
    {H : Order.PFilter B} (hH : H.IsPrime) {a b : B} (hab : a * b ∈ H) :
    ∃ F G : Order.PFilter B, F.IsPrime ∧ G.IsPrime ∧ a ∈ F ∧ b ∈ G ∧ primeRel F G H := by
  have hmul : ∀ x ∈ Order.PFilter.principal a, ∀ y ∈ Order.PFilter.principal b, x * y ∈ H :=
    fun _ hx _ hy ↦ H.mem_of_le
      (ResiduatedGroupoid.mul_le_mul' (Order.PFilter.mem_principal.mp hx)
        (Order.PFilter.mem_principal.mp hy)) hab
  obtain ⟨F, G, hFp, hGp, haF, hbG, hrel⟩ := exists_primes_primeRel hH hmul
  exact ⟨F, G, hFp, hGp, Order.PFilter.principal_le_iff.mp haF,
    Order.PFilter.principal_le_iff.mp hbG, hrel⟩

/-- Left-residual witness theorem: if `a \ b ∉ G` for an order filter `G`, there exist prime
filters `F, H` with `a ∈ F`, `b ∉ H`, and `primeRel F G H`. -/
theorem primeRel_exists_ldiv {B : Type u} [ResiduatedBooleanAlgebra B]
    {G : Order.PFilter B} {a b : B} (hnot : ResiduatedGroupoid.ldiv a b ∉ G) :
    ∃ F H : Order.PFilter B, F.IsPrime ∧ H.IsPrime ∧ a ∈ F ∧ b ∉ H ∧ primeRel F G H := by
  let Q : Order.PFilter B :=
    (Order.IsPFilter.of_def (F := {x : B | ∃ g ∈ G, a * g ≤ x})
      (let ⟨g, hg⟩ := G.nonempty; ⟨a * g, g, hg, le_rfl⟩)
      (fun x₁ ⟨g₁, hg₁, h₁⟩ x₂ ⟨g₂, hg₂, h₂⟩ ↦
        ⟨x₁ ⊓ x₂, ⟨g₁ ⊓ g₂, G.inf_mem hg₁ hg₂,
          le_inf ((ResiduatedGroupoid.mul_le_mul_left' inf_le_left).trans h₁)
            ((ResiduatedGroupoid.mul_le_mul_left' inf_le_right).trans h₂)⟩,
          inf_le_left, inf_le_right⟩)
      (fun hxy ⟨g, hg, hag⟩ ↦ ⟨g, hg, hag.trans hxy⟩)).toPFilter
  have hbQ : b ∉ Q := by
    rintro ⟨g, hg, hle⟩
    exact hnot (G.mem_of_le ((ResiduatedGroupoid.mul_le_iff_le_ldiv a g b).mp hle) hg)
  obtain ⟨H, hHp, hQH, hbH⟩ := PFilter.exists_prime_ge_notMem Q hbQ
  have hmul : ∀ x ∈ Order.PFilter.principal a, ∀ y ∈ G, x * y ∈ H := fun _ hx y hy ↦
    hQH ⟨y, hy, ResiduatedGroupoid.mul_le_mul_right' (Order.PFilter.mem_principal.mp hx)⟩
  obtain ⟨F, hFp, haF, hrel⟩ := exists_prime_mul_left hHp hmul
  exact ⟨F, H, hFp, hHp, Order.PFilter.principal_le_iff.mp haF, hbH,
    fun x y hx hy ↦ hrel x hx y hy⟩

/-- Right-residual witness theorem: if `b / a ∉ F` for an order filter `F`, there exist prime
filters `G, H` with `a ∈ G`, `b ∉ H`, and `primeRel F G H`. -/
theorem primeRel_exists_rdiv {B : Type u} [ResiduatedBooleanAlgebra B]
    {F : Order.PFilter B} {a b : B} (hnot : ResiduatedGroupoid.rdiv b a ∉ F) :
    ∃ G H : Order.PFilter B, G.IsPrime ∧ H.IsPrime ∧ a ∈ G ∧ b ∉ H ∧ primeRel F G H := by
  let Q : Order.PFilter B :=
    (Order.IsPFilter.of_def (F := {x : B | ∃ f ∈ F, f * a ≤ x})
      (let ⟨f, hf⟩ := F.nonempty; ⟨f * a, f, hf, le_rfl⟩)
      (fun x₁ ⟨f₁, hf₁, h₁⟩ x₂ ⟨f₂, hf₂, h₂⟩ ↦
        ⟨x₁ ⊓ x₂, ⟨f₁ ⊓ f₂, F.inf_mem hf₁ hf₂,
          le_inf ((ResiduatedGroupoid.mul_le_mul_right' inf_le_left).trans h₁)
            ((ResiduatedGroupoid.mul_le_mul_right' inf_le_right).trans h₂)⟩,
          inf_le_left, inf_le_right⟩)
      (fun hxy ⟨f, hf, hfa⟩ ↦ ⟨f, hf, hfa.trans hxy⟩)).toPFilter
  have hbQ : b ∉ Q := by
    rintro ⟨f, hf, hle⟩
    exact hnot (F.mem_of_le ((ResiduatedGroupoid.mul_le_iff_le_rdiv f a b).mp hle) hf)
  obtain ⟨H, hHp, hQH, hbH⟩ := PFilter.exists_prime_ge_notMem Q hbQ
  have hmul : ∀ x ∈ F, ∀ y ∈ Order.PFilter.principal a, x * y ∈ H := fun x hx _ hy ↦
    hQH ⟨x, hx, ResiduatedGroupoid.mul_le_mul_left' (Order.PFilter.mem_principal.mp hy)⟩
  obtain ⟨G, hGp, haG, hrel⟩ := exists_prime_mul_right hHp hmul
  exact ⟨G, H, hGp, hHp, Order.PFilter.principal_le_iff.mp haG, hbH,
    fun x y hx hy ↦ hrel x hx y hy⟩

/-- Associated prime-filter residuated frame `𝔉_B` of a residuated Boolean algebra `B`. -/
@[expose]
def associatedFrame (B : Type u) [ResiduatedBooleanAlgebra B] : ResiduatedFrame.{u} where
  carrier := {F : Order.PFilter B // F.IsPrime}
  unit := {F | (1 : B) ∈ F.val}
  rel := {t | primeRel t.1.val t.2.1.val t.2.2.val}
  unit_exists F := by
    obtain ⟨P, Q, hPp, hQp, h1P, h1Q, hFPF, hQFF⟩ := exists_unital_primes F.property
    exact ⟨⟨P, hPp⟩, h1P, ⟨Q, hQp⟩, h1Q, hFPF, hQFF⟩
  unit_eq {F U H} hU hrel := by
    apply Subtype.ext
    apply PFilter.eq_of_le_of_isPrime _ F.property (PFilter.isProper_of_isPrime H.property)
    intro a ha
    rcases hrel with hFUH | hUFH
    · simpa using hFUH a 1 ha hU
    · simpa using hUFH 1 a hU ha

/-- Canonical prime-filter representation map `a ↦ {F | a ∈ F}` embedding `B` into the complex
residuated Boolean algebra of `associatedFrame B`. -/
@[expose]
def toComplexAlgebra {B : Type u} [ResiduatedBooleanAlgebra B] (a : B) :
    (associatedFrame B).ComplexAlgebra :=
  ⟨{F | a ∈ F.val}⟩

@[simp, grind =]
theorem val_toComplexAlgebra {B : Type u} [ResiduatedBooleanAlgebra B] (a : B) :
    (toComplexAlgebra a).val = {F | a ∈ F.val} := rfl

/-- `toComplexAlgebra` reflects and preserves the partial order. -/
theorem toComplexAlgebra_le_iff {B : Type u} [ResiduatedBooleanAlgebra B] (a b : B) :
    toComplexAlgebra a ≤ toComplexAlgebra b ↔ a ≤ b := by
  constructor
  · intro hsub
    by_contra hnot
    obtain ⟨F, hFp, haF, hbF⟩ := PFilter.exists_prime_separating hnot
    exact hbF (hsub (a := ⟨F, hFp⟩) haF)
  · intro hab F haF
    exact F.val.mem_of_le hab haF

/-- `toComplexAlgebra` is injective. -/
theorem toComplexAlgebra_injective (B : Type u) [ResiduatedBooleanAlgebra B] :
    Function.Injective (toComplexAlgebra (B := B)) := fun a b hab ↦
  le_antisymm ((toComplexAlgebra_le_iff a b).mp (le_of_eq hab))
    ((toComplexAlgebra_le_iff b a).mp (le_of_eq hab.symm))

@[simp]
theorem toComplexAlgebra_one (B : Type u) [ResiduatedBooleanAlgebra B] :
    toComplexAlgebra (1 : B) = 1 :=
  ResiduatedFrame.ComplexAlgebra.ext rfl

@[simp]
theorem toComplexAlgebra_top (B : Type u) [ResiduatedBooleanAlgebra B] :
    toComplexAlgebra (⊤ : B) = ⊤ :=
  ResiduatedFrame.ComplexAlgebra.ext (Set.eq_univ_of_forall fun _ ↦ Order.PFilter.top_mem)

@[simp]
theorem toComplexAlgebra_bot (B : Type u) [ResiduatedBooleanAlgebra B] :
    toComplexAlgebra (⊥ : B) = ⊥ :=
  ResiduatedFrame.ComplexAlgebra.ext (Set.eq_empty_of_forall_notMem fun F ↦
    PFilter.bot_notMem_of_isPrime F.property)

@[simp]
theorem toComplexAlgebra_sup {B : Type u} [ResiduatedBooleanAlgebra B] (a b : B) :
    toComplexAlgebra (a ⊔ b) = toComplexAlgebra a ⊔ toComplexAlgebra b := by
  apply ResiduatedFrame.ComplexAlgebra.ext
  ext F
  exact ⟨fun h ↦ PFilter.mem_or_mem_of_isPrime F.property h,
    fun h ↦ h.elim (F.val.mem_of_le le_sup_left) (F.val.mem_of_le le_sup_right)⟩

@[simp]
theorem toComplexAlgebra_inf {B : Type u} [ResiduatedBooleanAlgebra B] (a b : B) :
    toComplexAlgebra (a ⊓ b) = toComplexAlgebra a ⊓ toComplexAlgebra b := by
  apply ResiduatedFrame.ComplexAlgebra.ext
  ext F
  exact Order.PFilter.inf_mem_iff

@[simp]
theorem toComplexAlgebra_compl {B : Type u} [ResiduatedBooleanAlgebra B] (a : B) :
    toComplexAlgebra aᶜ = (toComplexAlgebra a)ᶜ := by
  apply ResiduatedFrame.ComplexAlgebra.ext
  ext F
  exact (PFilter.isPrime_iff_compl_mem_iff_notMem
    (PFilter.isProper_of_isPrime F.property)).mp F.property a

@[simp]
theorem toComplexAlgebra_mul {B : Type u} [ResiduatedBooleanAlgebra B] (a b : B) :
    toComplexAlgebra (a * b) = toComplexAlgebra a * toComplexAlgebra b := by
  apply ResiduatedFrame.ComplexAlgebra.ext
  ext H
  constructor
  · intro habH
    obtain ⟨F, G, hFp, hGp, haF, hbG, hrel⟩ := primeRel_exists_mul H.property habH
    exact ⟨⟨F, hFp⟩, haF, ⟨G, hGp⟩, hbG, hrel⟩
  · rintro ⟨F, haF, G, hbG, hrel⟩
    exact hrel a b haF hbG

@[simp]
theorem toComplexAlgebra_ldiv {B : Type u} [ResiduatedBooleanAlgebra B] (a b : B) :
    toComplexAlgebra (ResiduatedGroupoid.ldiv a b) =
      ResiduatedGroupoid.ldiv (toComplexAlgebra a) (toComplexAlgebra b) := by
  apply ResiduatedFrame.ComplexAlgebra.ext
  ext G
  constructor
  · intro hG F H hrel haF
    exact (primeRel_iff_ldiv F.val G.val H.val).mp hrel a b haF hG
  · intro hG
    by_contra hnot
    obtain ⟨F, H, hFp, hHp, haF, hbH, hrel⟩ := primeRel_exists_ldiv hnot
    exact hbH (hG ⟨F, hFp⟩ ⟨H, hHp⟩ hrel haF)

@[simp]
theorem toComplexAlgebra_rdiv {B : Type u} [ResiduatedBooleanAlgebra B] (a b : B) :
    toComplexAlgebra (ResiduatedGroupoid.rdiv a b) =
      ResiduatedGroupoid.rdiv (toComplexAlgebra a) (toComplexAlgebra b) := by
  apply ResiduatedFrame.ComplexAlgebra.ext
  ext F
  constructor
  · intro hF G H hrel hbG
    exact (primeRel_iff_rdiv F.val G.val H.val).mp hrel b a hF hbG
  · intro hF
    by_contra hnot
    obtain ⟨G, H, hGp, hHp, hbG, haH, hrel⟩ := primeRel_exists_rdiv hnot
    exact haH (hF ⟨G, hGp⟩ ⟨H, hHp⟩ hrel hbG)

end ResiduatedBooleanAlgebra

end PaperLib

end
