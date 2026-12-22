module

public import PaperLib.Combinatorics.Quiver.ResolvingMorphism
public import Mathlib.Order.Setoid.Basic

import Mathlib.Data.Fintype.EquivFin

/-!
# Minimal Right-Resolving Factors of Finite Quivers

This module develops the Ashley–Marcus–Tuncel theory of right-resolving congruences and minimal
right-resolving factors `M(V)` (with canonical quotient resolver `Σ_V : V ⥤q M(V)`) over
arbitrary universe-polymorphic finite quivers:

1. **Right-resolving congruences and quotient quivers** (`Quiver.IsRightResolvingCongruence`,
   `Quiver.CongruenceQuotient`, `Quiver.congruenceQuotientMap`,
   `Quiver.sSup_isRightResolvingCongruence`): characterization of right-resolving equivalence
   relations, quotient quiver construction with canonical right-resolving projection, and closure
   under arbitrary suprema on finite quivers.
2. **Minimal right-resolving factor `M(V)` and `Σ_V`** (`Quiver.maxRightResolvingSetoid`,
   `Quiver.MinimalResolvingFactor`, `Quiver.minimalResolvingMap`,
   `Quiver.minimalResolvingPrefunctor`, `Quiver.isRightResolvingFactor_minimalResolvingFactor`):
   existence of the coarsest right-resolving congruence and quotient factor.
3. **Universality, uniqueness, and automorphism rigidity**
   (`Quiver.minimalResolvingFactor_le_of_isRightResolvingFactor`,
   `Quiver.exists_unique_minimalResolvingFactor`,
   `Quiver.MinimalResolvingFactor.eq_bot_of_isRightResolvingCongruence`,
   `Quiver.MinimalResolvingFactor.equiv_obj_eq_id`, `Quiver.obj_eq_minimalResolvingMap`):
   pushforward of right-resolving congruences along right resolvers, `≤_R`-minimality and
   uniqueness up to quiver isomorphism, absence of nontrivial congruences on `M(V)`, vertex-map
   rigidity of quiver automorphisms of `M(V)`, and uniqueness of the vertex map of any right
   resolver `V ⥤q M(V)`.
4. **Functoriality, constant out-degree, and strong connectivity**
   (`Quiver.MinimalResolvingFactor.equivOfFactor`,
   `Quiver.MinimalResolvingFactor.equivSingleObj`,
   `Quiver.MinimalResolvingFactor.equivSingleObjOfConstantOutDegree`,
   `Quiver.MinimalResolvingFactor.isStronglyConnected`): canonical isomorphism induced by any
   right resolver, collapse to `SingleObj (Fin k)` in the constant out-degree case, and
   preservation of strong connectivity.
5. **Concrete finite checks** (`Quiver.card_minimalResolvingFactor_twoResetVertex`,
   `Quiver.card_minimalResolvingFactor_twoCycleVertex`, `Quiver.TwoAsymVertex`,
   `Quiver.card_minimalResolvingFactor_twoAsymVertex`).

## References

* Theo Morrison, *A note on conjectures generalizing the road colouring theorem*,
  arXiv:2209.06304 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u v u₁ v₁ u₂ v₂

namespace Quiver

section Congruence

/-- An equivalence relation `S : Setoid V` is a *right-resolving congruence* if `S`-equivalent
vertices have the same number of outgoing arrows into every `S`-equivalence class. -/
def IsRightResolvingCongruence (V : Type u) [Quiver.{v} V] (S : Setoid V) : Prop :=
  ∀ ⦃I J : V⦄, S.r I J →
    ∀ C : Quotient S,
      Nat.card {e : Star I // Quotient.mk S e.1 = C} =
        Nat.card {e : Star J // Quotient.mk S e.1 = C}

lemma isRightResolvingCongruence_def (V : Type u) [Quiver.{v} V] (S : Setoid V) :
    IsRightResolvingCongruence V S =
      (∀ ⦃I J : V⦄, S.r I J →
        ∀ C : Quotient S,
          Nat.card {e : Star I // Quotient.mk S e.1 = C} =
            Nat.card {e : Star J // Quotient.mk S e.1 = C}) := by
  rfl

@[simp, grind =] theorem isRightResolvingCongruence_iff (V : Type u) [Quiver.{v} V]
    (S : Setoid V) :
    IsRightResolvingCongruence V S ↔
      ∀ ⦃I J : V⦄, S.r I J →
        ∀ C : Quotient S,
          Nat.card {e : Star I // Quotient.mk S e.1 = C} =
            Nat.card {e : Star J // Quotient.mk S e.1 = C} :=
  Iff.rfl

/-- The discrete equality relation `⊥ : Setoid V` is always a right-resolving congruence. -/
theorem bot_isRightResolvingCongruence (V : Type u) [Quiver.{v} V] :
    IsRightResolvingCongruence V ⊥ := by
  intro I J hIJ C
  obtain rfl : I = J := hIJ
  rfl

/-- The vertex-fiber equivalence relation `Setoid.ker φ.obj` of any right resolver `φ : V ⥤q W`
is a right-resolving congruence on `V`. -/
theorem ker_obj_isRightResolvingCongruence {V : Type u} [Quiver.{v} V]
    {W : Type u₁} [Quiver.{v₁} W] {φ : V ⥤q W} (hφ : φ.IsRightResolver) :
    IsRightResolvingCongruence V (Setoid.ker φ.obj) := by
  intro I J hIJ C
  obtain ⟨K, rfl⟩ := Quotient.exists_rep C
  have hmk : ∀ u : V,
      Quotient.mk (Setoid.ker φ.obj) u = Quotient.mk (Setoid.ker φ.obj) K ↔
        φ.obj u = φ.obj K :=
    fun u ↦ Quotient.eq
  let eI : Star I ≃ Star (φ.obj I) := _root_.Equiv.ofBijective (φ.star I) (hφ.star_bijective I)
  let eJ : Star J ≃ Star (φ.obj J) := _root_.Equiv.ofBijective (φ.star J) (hφ.star_bijective J)
  have hstarI : {e : Star I // Quotient.mk (Setoid.ker φ.obj) e.1 =
        Quotient.mk (Setoid.ker φ.obj) K} ≃
      {f : Star (φ.obj I) // f.1 = φ.obj K} :=
    _root_.Equiv.subtypeEquiv eI fun e ↦ by
      change Quotient.mk (Setoid.ker φ.obj) e.1 = Quotient.mk (Setoid.ker φ.obj) K ↔
        (φ.star I e).1 = φ.obj K
      rw [hmk, Prefunctor.star_apply]
  have hstarJ : {e : Star J // Quotient.mk (Setoid.ker φ.obj) e.1 =
        Quotient.mk (Setoid.ker φ.obj) K} ≃
      {f : Star (φ.obj J) // f.1 = φ.obj K} :=
    _root_.Equiv.subtypeEquiv eJ fun e ↦ by
      change Quotient.mk (Setoid.ker φ.obj) e.1 = Quotient.mk (Setoid.ker φ.obj) K ↔
        (φ.star J e).1 = φ.obj K
      rw [hmk, Prefunctor.star_apply]
  have hIJ' : φ.obj I = φ.obj J := hIJ
  have hW : {f : Star (φ.obj I) // f.1 = φ.obj K} ≃ {f : Star (φ.obj J) // f.1 = φ.obj K} :=
    Equiv.cast (congrArg (fun x ↦ {f : Star x // f.1 = φ.obj K}) hIJ')
  exact Nat.card_congr ((hstarI.trans hW).trans hstarJ.symm)

private noncomputable def equivFinOfFinite (α : Type*) [Finite α] : α ≃ Fin (Nat.card α) := by
  let _ := Fintype.ofFinite α
  exact (Fintype.equivFin α).trans (finCongr Nat.card_eq_fintype_card.symm)

private lemma natCard_sigma_eq_of_natCard_eq {ι : Type*} [Finite ι]
    {α β : ι → Type*} [∀ i, Finite (α i)] [∀ i, Finite (β i)]
    (h : ∀ i, Nat.card (α i) = Nat.card (β i)) :
    Nat.card (Σ i, α i) = Nat.card (Σ i, β i) := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := fun i ↦ Fintype.ofFinite (α i)
  let _ := fun i ↦ Fintype.ofFinite (β i)
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [← Nat.card_eq_fintype_card] using h i

private noncomputable def starFiberSigmaEquiv {V : Type u} [Quiver.{v} V] {S : Setoid V}
    {β : Type*} (q : Quotient S → β) (I : V) (D : β) :
    {e : Star I // q (Quotient.mk S e.1) = D} ≃
      Σ B : {B : Quotient S // q B = D}, {e : Star I // Quotient.mk S e.1 = B.val} where
  toFun e := ⟨⟨Quotient.mk S e.val.1, e.property⟩, ⟨e.val, rfl⟩⟩
  invFun p := ⟨p.2.val, p.2.property.symm ▸ p.1.property⟩
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨B, hB⟩, ⟨e, he⟩⟩
    cases he
    rfl

private lemma natCard_star_fiber_eq_of_comp {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {S : Setoid V} {β : Type*} (q : Quotient S → β)
    {I J : V}
    (h : ∀ B : Quotient S,
      Nat.card {e : Star I // Quotient.mk S e.1 = B} =
        Nat.card {e : Star J // Quotient.mk S e.1 = B}) (D : β) :
    Nat.card {e : Star I // q (Quotient.mk S e.1) = D} =
      Nat.card {e : Star J // q (Quotient.mk S e.1) = D} := by
  have hQ : Finite (Quotient S) := Finite.of_surjective (Quotient.mk S) Quotient.mk_surjective
  rw [Nat.card_congr (starFiberSigmaEquiv q I D), Nat.card_congr (starFiberSigmaEquiv q J D)]
  exact natCard_sigma_eq_of_natCard_eq fun B ↦ h B.val

/-- The quotient vertex set of `V` modulo an equivalence relation `S : Setoid V`. -/
@[expose] def CongruenceQuotient (V : Type u) (S : Setoid V) : Type u :=
  Quotient S

/-- Quiver structure on `CongruenceQuotient V S`, where arrows `x ⟶ y` are indexed by
`Fin (Nat.card {e : Star x.out // Quotient.mk S e.1 = y})`. -/
noncomputable instance instQuiverCongruenceQuotient (V : Type u) [Quiver.{v} V]
    (S : Setoid V) : Quiver.{0} (CongruenceQuotient V S) where
  Hom x y := Fin (Nat.card {e : Star x.out // Quotient.mk S e.1 = y})

/-- `CongruenceQuotient V S` is finite whenever `V` is finite. -/
instance instFiniteCongruenceQuotient (V : Type u) (S : Setoid V) [Finite V] :
    Finite (CongruenceQuotient V S) :=
  Finite.of_surjective (Quotient.mk S) Quotient.mk_surjective

/-- Hom-types in `CongruenceQuotient V S` are always finite. -/
instance instFiniteHomCongruenceQuotient (V : Type u) [Quiver.{v} V] (S : Setoid V)
    (x y : CongruenceQuotient V S) : Finite (x ⟶ y) := by
  change Finite (Fin _)
  infer_instance

private def congruenceQuotientMk {V : Type u} (S : Setoid V) (I : V) :
    CongruenceQuotient V S :=
  Quotient.mk S I

private noncomputable def congruenceQuotientStarEquiv {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {S : Setoid V} (hS : IsRightResolvingCongruence V S)
    (I : V) (y : CongruenceQuotient V S) :
    {e : Star I // Quotient.mk S e.1 = y} ≃ (congruenceQuotientMk S I ⟶ y) :=
  (equivFinOfFinite _).trans
    (finCongr (hS (Setoid.symm' S (Quotient.mk_out (s := S) I)) y))

private lemma congruenceQuotientStarEquiv_heq {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {S : Setoid V} (hS : IsRightResolvingCongruence V S)
    (I : V) {y₁ y₂ : CongruenceQuotient V S} (hy : y₁ = y₂) (e : Star I)
    (h₁ : Quotient.mk S e.1 = y₁) (h₂ : Quotient.mk S e.1 = y₂) :
    HEq (congruenceQuotientStarEquiv hS I y₁ ⟨e, h₁⟩)
      (congruenceQuotientStarEquiv hS I y₂ ⟨e, h₂⟩) := by
  subst hy
  rfl

/-- Canonical quotient prefunctor `V ⥤q CongruenceQuotient V S` associated to a right-resolving
congruence `S` on a finite quiver `V`. -/
noncomputable def congruenceQuotientMap {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {S : Setoid V} (hS : IsRightResolvingCongruence V S) :
    V ⥤q CongruenceQuotient V S where
  obj I := Quotient.mk S I
  map {I J} f := congruenceQuotientStarEquiv hS I (Quotient.mk S J) ⟨⟨J, f⟩, rfl⟩

@[simp, grind =] theorem congruenceQuotientMap_obj {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {S : Setoid V} (hS : IsRightResolvingCongruence V S) (I : V) :
    (congruenceQuotientMap hS).obj I = Quotient.mk S I := by
  rfl

/-- The canonical quotient prefunctor `congruenceQuotientMap hS` is a right resolver. -/
theorem congruenceQuotientMap_isRightResolver {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {S : Setoid V} (hS : IsRightResolvingCongruence V S) :
    (congruenceQuotientMap hS).IsRightResolver := by
  rw [Prefunctor.isRightResolver_iff]
  refine ⟨Quotient.mk_surjective, fun I ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨J₁, f₁⟩ ⟨J₂, f₂⟩ hstar
    simp only [Prefunctor.star_apply, Sigma.mk.inj_iff, congruenceQuotientMap_obj] at hstar
    obtain ⟨hJ, hfg⟩ := hstar
    have h12 : (⟨⟨J₁, f₁⟩, hJ⟩ : {e : Star I // Quotient.mk S e.1 = Quotient.mk S J₂}) =
        ⟨⟨J₂, f₂⟩, rfl⟩ := by
      apply (congruenceQuotientStarEquiv hS I (Quotient.mk S J₂)).injective
      change congruenceQuotientStarEquiv hS I (Quotient.mk S J₂) ⟨⟨J₁, f₁⟩, hJ⟩ =
        congruenceQuotientStarEquiv hS I (Quotient.mk S J₂) ⟨⟨J₂, f₂⟩, rfl⟩
      have hcongr := congruenceQuotientStarEquiv_heq hS I hJ ⟨J₁, f₁⟩ rfl hJ
      exact eq_of_heq (hcongr.symm.trans hfg)
    exact congrArg Subtype.val h12
  · rintro ⟨y, g⟩
    obtain ⟨⟨⟨J, f⟩, hJ⟩, hg⟩ := (congruenceQuotientStarEquiv hS I y).surjective g
    refine ⟨⟨J, f⟩, ?_⟩
    simp only [Prefunctor.star_apply, congruenceQuotientMap_obj, Sigma.mk.inj_iff]
    refine ⟨hJ, ?_⟩
    have hcongr := congruenceQuotientStarEquiv_heq hS I hJ ⟨J, f⟩ rfl hJ
    exact hcongr.trans (heq_of_eq hg)

/-- On a finite quiver `V`, the supremum `sSup ℱ` of any family `ℱ` of right-resolving
congruences is again a right-resolving congruence. -/
theorem sSup_isRightResolvingCongruence {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] (ℱ : Set (Setoid V))
    (hℱ : ∀ S ∈ ℱ, IsRightResolvingCongruence V S) :
    IsRightResolvingCongruence V (sSup ℱ) := by
  intro I J hIJ C
  rw [Setoid.sSup_eq_eqvGen] at hIJ
  change Relation.EqvGen (fun x y ↦ ∃ S ∈ ℱ, S.r x y) I J at hIJ
  induction hIJ using Relation.EqvGen.rec generalizing C with
  | rel x y hxy =>
      obtain ⟨S, hSℱ, hSxy⟩ := hxy
      let q : Quotient S → Quotient (sSup ℱ) := Setoid.map_of_le (le_sSup hSℱ)
      have hq : ∀ u : V, q (Quotient.mk S u) = Quotient.mk (sSup ℱ) u := fun _ ↦ rfl
      simpa only [hq] using natCard_star_fiber_eq_of_comp q (hℱ S hSℱ hSxy) C
  | refl _ => rfl
  | symm _ _ _ ih => exact (ih C).symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact (ih₁ C).trans (ih₂ C)

end Congruence

section MinimalFactor

/-- The coarsest right-resolving congruence on `V`: the supremum of all right-resolving
congruences on `V`. -/
def maxRightResolvingSetoid (V : Type u) [Quiver.{v} V] : Setoid V :=
  sSup {S : Setoid V | IsRightResolvingCongruence V S}

lemma maxRightResolvingSetoid_def (V : Type u) [Quiver.{v} V] :
    maxRightResolvingSetoid V = sSup {S : Setoid V | IsRightResolvingCongruence V S} := by
  rfl

/-- Every right-resolving congruence on `V` is bounded above by `maxRightResolvingSetoid V`. -/
theorem le_maxRightResolvingSetoid {V : Type u} [Quiver.{v} V] {S : Setoid V}
    (hS : IsRightResolvingCongruence V S) :
    S ≤ maxRightResolvingSetoid V :=
  le_sSup hS

/-- On a finite quiver `V`, `maxRightResolvingSetoid V` is itself a right-resolving congruence. -/
theorem maxRightResolvingSetoid_isRightResolvingCongruence (V : Type u) [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] :
    IsRightResolvingCongruence V (maxRightResolvingSetoid V) :=
  sSup_isRightResolvingCongruence _ fun _ h ↦ h

/-- The *minimal right-resolving factor* `M(V)` of a quiver `V`: the quotient quiver of `V`
modulo `maxRightResolvingSetoid V`. -/
@[expose] def MinimalResolvingFactor (V : Type u) [Quiver.{v} V] : Type u :=
  CongruenceQuotient V (maxRightResolvingSetoid V)

/-- Quiver structure on `MinimalResolvingFactor V`, inherited from `CongruenceQuotient`. -/
noncomputable instance instQuiverMinimalResolvingFactor (V : Type u) [Quiver.{v} V] :
    Quiver.{0} (MinimalResolvingFactor V) :=
  instQuiverCongruenceQuotient V (maxRightResolvingSetoid V)

/-- `MinimalResolvingFactor V` is finite whenever `V` is finite. -/
instance instFiniteMinimalResolvingFactor (V : Type u) [Quiver.{v} V] [Finite V] :
    Finite (MinimalResolvingFactor V) :=
  instFiniteCongruenceQuotient V (maxRightResolvingSetoid V)

/-- Hom-types in `MinimalResolvingFactor V` are finite. -/
instance instFiniteHomMinimalResolvingFactor (V : Type u) [Quiver.{v} V]
    (x y : MinimalResolvingFactor V) : Finite (x ⟶ y) :=
  instFiniteHomCongruenceQuotient V (maxRightResolvingSetoid V) x y

/-- The canonical quotient vertex map `Σ_V : V → MinimalResolvingFactor V`. -/
def minimalResolvingMap (V : Type u) [Quiver.{v} V] : V → MinimalResolvingFactor V :=
  Quotient.mk (maxRightResolvingSetoid V)

lemma minimalResolvingMap_def (V : Type u) [Quiver.{v} V] :
    minimalResolvingMap V = Quotient.mk (maxRightResolvingSetoid V) := by
  rfl

/-- `minimalResolvingMap V` is surjective onto `MinimalResolvingFactor V`. -/
theorem minimalResolvingMap_surjective (V : Type u) [Quiver.{v} V] :
    Function.Surjective (minimalResolvingMap V) :=
  Quotient.mk_surjective

/-- Two vertices have the same image under `minimalResolvingMap V` iff they are related by
`maxRightResolvingSetoid V`. -/
theorem minimalResolvingMap_eq_iff (V : Type u) [Quiver.{v} V] (I J : V) :
    minimalResolvingMap V I = minimalResolvingMap V J ↔ (maxRightResolvingSetoid V).r I J :=
  Quotient.eq

/-- The canonical right-resolving quotient prefunctor `Σ_V : V ⥤q MinimalResolvingFactor V`. -/
noncomputable def minimalResolvingPrefunctor (V : Type u) [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] : V ⥤q MinimalResolvingFactor V :=
  congruenceQuotientMap (maxRightResolvingSetoid_isRightResolvingCongruence V)

@[simp, grind =] theorem minimalResolvingPrefunctor_obj (V : Type u) [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] (I : V) :
    (minimalResolvingPrefunctor V).obj I = minimalResolvingMap V I := by
  rfl

/-- `minimalResolvingPrefunctor V` is a right-resolving morphism. -/
theorem minimalResolvingPrefunctor_isRightResolver (V : Type u) [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] :
    (minimalResolvingPrefunctor V).IsRightResolver :=
  congruenceQuotientMap_isRightResolver (maxRightResolvingSetoid_isRightResolvingCongruence V)

/-- `MinimalResolvingFactor V` is a right-resolving factor of any finite quiver `V`. -/
theorem isRightResolvingFactor_minimalResolvingFactor (V : Type u) [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] :
    IsRightResolvingFactor (MinimalResolvingFactor V) V :=
  (isRightResolvingFactor_iff _ _).mpr
    ⟨minimalResolvingPrefunctor V, minimalResolvingPrefunctor_isRightResolver V⟩

end MinimalFactor

section Universality

private def pushSetoid {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    (φ : V ⥤q W) (S : Setoid V) : Setoid W :=
  Relation.EqvGen.setoid fun x₁ x₂ ↦ ∃ I₁ I₂ : V, φ.obj I₁ = x₁ ∧ φ.obj I₂ = x₂ ∧ S.r I₁ I₂

private lemma pushSetoid_rel_of_rel {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    (φ : V ⥤q W) {S : Setoid V} {I₁ I₂ : V} (h : S.r I₁ I₂) :
    (pushSetoid φ S).r (φ.obj I₁) (φ.obj I₂) :=
  Relation.EqvGen.rel _ _ ⟨I₁, I₂, rfl, rfl, h⟩

private lemma pushSetoid_isRightResolvingCongruence {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {W : Type u₁} [Quiver.{v₁} W] {φ : V ⥤q W}
    (hφ : φ.IsRightResolver) {S : Setoid V} (hS : IsRightResolvingCongruence V S) :
    IsRightResolvingCongruence W (pushSetoid φ S) := by
  intro x₁ x₂ hx C
  let R := pushSetoid φ S
  let q : Quotient S → Quotient R :=
    Quotient.lift (fun I ↦ Quotient.mk R (φ.obj I)) fun _ _ h ↦
      Quotient.sound (pushSetoid_rel_of_rel φ h)
  have hq : ∀ I : V, q (Quotient.mk S I) = Quotient.mk R (φ.obj I) := fun _ ↦ rfl
  change Relation.EqvGen _ x₁ x₂ at hx
  induction hx using Relation.EqvGen.rec generalizing C with
  | rel x y hxy =>
      obtain ⟨I, J, rfl, rfl, hSIJ⟩ := hxy
      let eI : Star I ≃ Star (φ.obj I) := _root_.Equiv.ofBijective (φ.star I) (hφ.star_bijective I)
      let eJ : Star J ≃ Star (φ.obj J) := _root_.Equiv.ofBijective (φ.star J) (hφ.star_bijective J)
      have eqI : {e : Star I // q (Quotient.mk S e.1) = C} ≃
          {f : Star (φ.obj I) // Quotient.mk R f.1 = C} :=
        _root_.Equiv.subtypeEquiv eI fun e ↦ by
          change q (Quotient.mk S e.1) = C ↔ Quotient.mk R (φ.obj e.1) = C
          rw [hq]
      have eqJ : {e : Star J // q (Quotient.mk S e.1) = C} ≃
          {f : Star (φ.obj J) // Quotient.mk R f.1 = C} :=
        _root_.Equiv.subtypeEquiv eJ fun e ↦ by
          change q (Quotient.mk S e.1) = C ↔ Quotient.mk R (φ.obj e.1) = C
          rw [hq]
      rw [← Nat.card_congr eqI, ← Nat.card_congr eqJ]
      exact natCard_star_fiber_eq_of_comp q (hS hSIJ) C
  | refl _ => rfl
  | symm _ _ _ ih => exact (ih C).symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact (ih₁ C).trans (ih₂ C)

/-- **Ashley–Marcus–Tuncel minimality**: for any finite quiver `W` that is a right-resolving factor
of a finite quiver `V`, `MinimalResolvingFactor V` is a right-resolving factor of `W`. -/
theorem minimalResolvingFactor_le_of_isRightResolvingFactor
    {V : Type u} [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    {W : Type u₁} [Quiver.{v₁} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)]
    (hWV : IsRightResolvingFactor W V) :
    IsRightResolvingFactor (MinimalResolvingFactor V) W := by
  obtain ⟨φ, hφ⟩ := (isRightResolvingFactor_iff W V).mp hWV
  let S := maxRightResolvingSetoid V
  have hS : IsRightResolvingCongruence V S := maxRightResolvingSetoid_isRightResolvingCongruence V
  let R := pushSetoid φ S
  have hR : IsRightResolvingCongruence W R := pushSetoid_isRightResolvingCongruence hφ hS
  let πW : W ⥤q CongruenceQuotient W R := congruenceQuotientMap hR
  have hπW : πW.IsRightResolver := congruenceQuotientMap_isRightResolver hR
  let ψ : V ⥤q CongruenceQuotient W R := φ ⋙q πW
  have hψ : ψ.IsRightResolver := hφ.comp hπW
  have hK : Setoid.ker ψ.obj ≤ S :=
    le_maxRightResolvingSetoid (ker_obj_isRightResolvingCongruence hψ)
  let qFun : MinimalResolvingFactor V → CongruenceQuotient W R :=
    Quotient.lift (fun I ↦ Quotient.mk R (φ.obj I)) fun _ _ h ↦
      Quotient.sound (pushSetoid_rel_of_rel φ h)
  have hqFun_mk : ∀ I : V, qFun (Quotient.mk S I) = Quotient.mk R (φ.obj I) := fun _ ↦ rfl
  have hq_inj : Function.Injective qFun := by
    intro a b hab
    obtain ⟨I, rfl⟩ := Quotient.exists_rep a
    obtain ⟨J, rfl⟩ := Quotient.exists_rep b
    apply Quotient.sound
    exact hK hab
  have hq_surj : Function.Surjective qFun := by
    intro y
    obtain ⟨w, rfl⟩ := Quotient.exists_rep y
    obtain ⟨I, rfl⟩ := hφ.obj_surjective w
    exact ⟨Quotient.mk S I, rfl⟩
  let qEquiv : MinimalResolvingFactor V ≃ CongruenceQuotient W R :=
    _root_.Equiv.ofBijective qFun ⟨hq_inj, hq_surj⟩
  have hcard : ∀ a b : MinimalResolvingFactor V,
      Nat.card {e : Star a.out // Quotient.mk S e.1 = b} =
        Nat.card {f : Star (qEquiv a).out // Quotient.mk R f.1 = qEquiv b} := by
    intro a b
    let I := a.out
    have hI : (Quotient.mk S I : MinimalResolvingFactor V) = a := Quotient.out_eq a
    have hRI : R.r (φ.obj I) (qEquiv a).out := by
      apply Quotient.exact (s := R)
      exact (show (Quotient.mk R (φ.obj I) : CongruenceQuotient W R) = qEquiv a from
        (hqFun_mk I).symm.trans (congrArg qEquiv hI)).trans (Quotient.out_eq (qEquiv a)).symm
    have h1 := hR hRI (qEquiv b)
    let eI : Star I ≃ Star (φ.obj I) := _root_.Equiv.ofBijective (φ.star I) (hφ.star_bijective I)
    have h2 : {e : Star I // Quotient.mk S e.1 = b} ≃
        {f : Star (φ.obj I) // Quotient.mk R f.1 = qEquiv b} :=
      _root_.Equiv.subtypeEquiv eI fun e ↦ by
        change Quotient.mk S e.1 = b ↔ Quotient.mk R (φ.obj e.1) = qEquiv b
        rw [← hqFun_mk e.1]
        exact qEquiv.injective.eq_iff.symm
    exact (Nat.card_congr h2).trans h1
  let iso : Quiver.Equiv (MinimalResolvingFactor V) (CongruenceQuotient W R) :=
    { objEquiv := qEquiv
      homEquiv := fun {a b} ↦ finCongr (hcard a b) }
  exact (isRightResolvingFactor_iff _ _).mpr
    ⟨πW ⋙q iso.symm.toPrefunctor, hπW.comp iso.symm.toPrefunctor_isIso.isRightResolver⟩

/-- **Existence and uniqueness of the minimal right-resolving factor (Ashley–Marcus–Tuncel)**:
`MinimalResolvingFactor V` is a right-resolving factor of `V` preceding every finite
right-resolving factor `W` of `V`, and any finite `≤_R`-minimal right-resolving factor of `V` is
quiver-isomorphic to `MinimalResolvingFactor V`. -/
theorem exists_unique_minimalResolvingFactor (V : Type u) [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] :
    IsRightResolvingFactor (MinimalResolvingFactor V) V ∧
      (∀ {W : Type u₁} [Quiver.{v₁} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)],
        IsRightResolvingFactor W V → IsRightResolvingFactor (MinimalResolvingFactor V) W) ∧
      (∀ {W : Type u₁} [Quiver.{v₁} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)],
        IsRightResolvingFactor W V →
        (∀ {U : Type u} [Quiver.{0} U] [Finite U] [∀ a b : U, Finite (a ⟶ b)],
          IsRightResolvingFactor U V → IsRightResolvingFactor W U) →
        Nonempty (Quiver.Equiv W (MinimalResolvingFactor V))) := by
  refine ⟨isRightResolvingFactor_minimalResolvingFactor V,
    fun hWV ↦ minimalResolvingFactor_le_of_isRightResolvingFactor hWV,
    fun hWV hmin ↦ ?_⟩
  exact (minimalResolvingFactor_le_of_isRightResolvingFactor hWV).antisymm
    (hmin (isRightResolvingFactor_minimalResolvingFactor V))

namespace MinimalResolvingFactor

/-- Every right-resolving congruence on `MinimalResolvingFactor V` is the equality relation `⊥`. -/
theorem eq_bot_of_isRightResolvingCongruence {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {S : Setoid (MinimalResolvingFactor V)}
    (hS : IsRightResolvingCongruence (MinimalResolvingFactor V) S) :
    S = ⊥ := by
  let π := minimalResolvingPrefunctor V
  have hπ : π.IsRightResolver := minimalResolvingPrefunctor_isRightResolver V
  let q := congruenceQuotientMap hS
  have hq : q.IsRightResolver := congruenceQuotientMap_isRightResolver hS
  have hK : Setoid.ker (π ⋙q q).obj ≤ maxRightResolvingSetoid V :=
    le_maxRightResolvingSetoid (ker_obj_isRightResolvingCongruence (hπ.comp hq))
  rw [← le_bot_iff]
  intro x y hxy
  obtain ⟨I, rfl⟩ := minimalResolvingMap_surjective V x
  obtain ⟨J, rfl⟩ := minimalResolvingMap_surjective V y
  apply Quotient.sound
  exact hK (Quotient.sound hxy)

/-- Every quiver automorphism of `MinimalResolvingFactor V` acts as the identity on vertices. -/
theorem equiv_obj_eq_id {V : Type u} [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    (e : Quiver.Equiv (MinimalResolvingFactor V) (MinimalResolvingFactor V)) :
    (e.objEquiv : MinimalResolvingFactor V → MinimalResolvingFactor V) = id := by
  let M := MinimalResolvingFactor V
  let S : Setoid M := Relation.EqvGen.setoid fun x y ↦ e.objEquiv x = y
  have hstep : ∀ (C : Quotient S) (z : M),
      Nat.card {f : Star z // Quotient.mk S f.1 = C} =
        Nat.card {g : Star (e.objEquiv z) // Quotient.mk S g.1 = C} := by
    intro C z
    refine Nat.card_congr (_root_.Equiv.subtypeEquiv (e.starEquiv z) fun f ↦ ?_)
    have hf : Quotient.mk S (e.objEquiv f.1) = Quotient.mk S f.1 :=
      (Quotient.sound (Relation.EqvGen.rel f.1 (e.objEquiv f.1) rfl)).symm
    change Quotient.mk S f.1 = C ↔ Quotient.mk S (e.objEquiv f.1) = C
    rw [hf]
  have hS : IsRightResolvingCongruence M S := by
    intro x y hxy C
    change Relation.EqvGen _ x y at hxy
    induction hxy using Relation.EqvGen.rec with
    | rel a b hab => subst hab; exact hstep C a
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hbot : S = ⊥ := eq_bot_of_isRightResolvingCongruence hS
  ext x
  have hrx : S.r x (e.objEquiv x) := Relation.EqvGen.rel x (e.objEquiv x) rfl
  rw [hbot] at hrx
  exact hrx.symm

/-- Every quiver automorphism of `MinimalResolvingFactor V` induces `Equiv.refl` on vertices. -/
theorem equiv_objEquiv_eq_refl {V : Type u} [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    (e : Quiver.Equiv (MinimalResolvingFactor V) (MinimalResolvingFactor V)) :
    e.objEquiv = _root_.Equiv.refl (MinimalResolvingFactor V) :=
  _root_.Equiv.ext fun x ↦ congrFun (equiv_obj_eq_id e) x

end MinimalResolvingFactor

private noncomputable def starFiberHomEquiv {W : Type u₁} [Quiver.{v₁} W] (a b : W) :
    (a ⟶ b) ≃ {s : Star a // s.1 = b} where
  toFun g := ⟨⟨b, g⟩, rfl⟩
  invFun s := s.val.2.cast rfl s.property
  left_inv _ := rfl
  right_inv s := by
    rcases s with ⟨⟨b', g⟩, rfl⟩
    rfl

/-- **Uniqueness of the canonical vertex projection `Σ_V`**: for *any* right resolver
`φ : V ⥤q MinimalResolvingFactor V` on a finite quiver `V`, `φ.obj = minimalResolvingMap V`. -/
theorem obj_eq_minimalResolvingMap {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {φ : V ⥤q MinimalResolvingFactor V} (hφ : φ.IsRightResolver) :
    φ.obj = minimalResolvingMap V := by
  classical
  let M := MinimalResolvingFactor V
  let π := minimalResolvingPrefunctor V
  have hπ : π.IsRightResolver := minimalResolvingPrefunctor_isRightResolver V
  have hK : Setoid.ker φ.obj ≤ maxRightResolvingSetoid V :=
    le_maxRightResolvingSetoid (ker_obj_isRightResolvingCongruence hφ)
  let f : M → M := fun x ↦ minimalResolvingMap V (hφ.obj_surjective x).choose
  have hf_comp : ∀ I : V, f (φ.obj I) = minimalResolvingMap V I := fun I ↦ by
    apply Quotient.sound
    exact hK (hφ.obj_surjective (φ.obj I)).choose_spec
  have hf_surj : Function.Surjective f := fun y ↦ by
    obtain ⟨I, rfl⟩ := minimalResolvingMap_surjective V y
    exact ⟨φ.obj I, hf_comp I⟩
  have hf_bij : Function.Bijective f := hf_surj.bijective_of_finite
  let fEquiv : M ≃ M := _root_.Equiv.ofBijective f hf_bij
  have hhom : ∀ x y : M, (x ⟶ y) ≃ (fEquiv x ⟶ fEquiv y) := fun x y ↦ by
    let I := (hφ.obj_surjective x).choose
    have hIx : φ.obj I = x := (hφ.obj_surjective x).choose_spec
    have hπIx : π.obj I = fEquiv x := (hf_comp I).symm.trans (congrArg f hIx)
    let e1 : (x ⟶ y) ≃ {s : Star (φ.obj I) // s.1 = y} :=
      (starFiberHomEquiv x y).trans
        (Equiv.cast (congrArg (fun z ↦ {s : Star z // s.1 = y}) hIx.symm))
    let e2 : {s : Star (φ.obj I) // s.1 = y} ≃ {e : Star I // φ.obj e.1 = y} :=
      _root_.Equiv.subtypeEquiv (_root_.Equiv.ofBijective (φ.star I) (hφ.star_bijective I)).symm
        fun s ↦ by
          have hst : φ.star I ((_root_.Equiv.ofBijective (φ.star I)
              (hφ.star_bijective I)).symm s) = s :=
            (_root_.Equiv.ofBijective (φ.star I) (hφ.star_bijective I)).apply_symm_apply s
          have h1 : φ.obj ((_root_.Equiv.ofBijective (φ.star I)
              (hφ.star_bijective I)).symm s).1 = s.1 :=
            congrArg Sigma.fst hst
          change s.1 = y ↔ φ.obj ((_root_.Equiv.ofBijective (φ.star I)
            (hφ.star_bijective I)).symm s).1 = y
          rw [h1]
    let e3 : {e : Star I // φ.obj e.1 = y} ≃ {e : Star I // π.obj e.1 = fEquiv y} :=
      _root_.Equiv.subtypeEquiv (_root_.Equiv.refl (Star I)) fun e ↦ by
        change φ.obj e.1 = y ↔ π.obj e.1 = fEquiv y
        rw [minimalResolvingPrefunctor_obj, ← hf_comp e.1]
        exact fEquiv.injective.eq_iff.symm
    let e4 : {e : Star I // π.obj e.1 = fEquiv y} ≃ {s : Star (π.obj I) // s.1 = fEquiv y} :=
      _root_.Equiv.subtypeEquiv (_root_.Equiv.ofBijective (π.star I) (hπ.star_bijective I))
        fun _ ↦ Iff.rfl
    let e5 : {s : Star (π.obj I) // s.1 = fEquiv y} ≃ (fEquiv x ⟶ fEquiv y) :=
      (Equiv.cast (congrArg (fun z ↦ {s : Star z // s.1 = fEquiv y}) hπIx)).trans
        (starFiberHomEquiv (fEquiv x) (fEquiv y)).symm
    exact (((e1.trans e2).trans e3).trans e4).trans e5
  let e : Quiver.Equiv M M := { objEquiv := fEquiv, homEquiv := fun {x y} ↦ hhom x y }
  have hid : f = id := MinimalResolvingFactor.equiv_obj_eq_id e
  ext I
  calc
    φ.obj I = id (φ.obj I) := rfl
    _ = f (φ.obj I) := by rw [← hid]
    _ = minimalResolvingMap V I := hf_comp I

end Universality

local instance instFiniteHomSingleObjFin (k : ℕ) (a b : SingleObj (Fin k)) : Finite (a ⟶ b) := by
  obtain rfl : a = SingleObj.star (Fin k) := SingleObj.ext
  obtain rfl : b = SingleObj.star (Fin k) := SingleObj.ext
  exact Finite.of_equiv (Fin k) (SingleObj.toHom (α := Fin k))

section Functoriality

namespace MinimalResolvingFactor

/-- Any quiver isomorphism `e : MinimalResolvingFactor V ≃q MinimalResolvingFactor W` intertwines
the canonical quotient maps `minimalResolvingMap V` and `minimalResolvingMap W` across any right
resolver `φ : V ⥤q W`. -/
theorem equiv_objEquiv_minimalResolvingMap {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {W : Type u₁} [Quiver.{v₁} W] [Finite W]
    [∀ a b : W, Finite (a ⟶ b)] {φ : V ⥤q W} (hφ : φ.IsRightResolver)
    (e : Quiver.Equiv (MinimalResolvingFactor V) (MinimalResolvingFactor W)) (I : V) :
    e.objEquiv (minimalResolvingMap V I) = minimalResolvingMap W (φ.obj I) := by
  let ψ : V ⥤q MinimalResolvingFactor V :=
    (φ ⋙q minimalResolvingPrefunctor W) ⋙q e.symm.toPrefunctor
  have hψ : ψ.IsRightResolver :=
    (hφ.comp (minimalResolvingPrefunctor_isRightResolver W)).comp
      e.symm.toPrefunctor_isIso.isRightResolver
  have hobj : e.symm.objEquiv (minimalResolvingMap W (φ.obj I)) = minimalResolvingMap V I :=
    congrFun (obj_eq_minimalResolvingMap hψ) I
  calc
    e.objEquiv (minimalResolvingMap V I)
        = e.objEquiv (e.objEquiv.symm (minimalResolvingMap W (φ.obj I))) := by
          change e.objEquiv (minimalResolvingMap V I) =
            e.objEquiv (e.symm.objEquiv (minimalResolvingMap W (φ.obj I)))
          rw [hobj]
    _ = minimalResolvingMap W (φ.obj I) := e.objEquiv.apply_symm_apply _

/-- Canonical quiver isomorphism `MinimalResolvingFactor V ≃q MinimalResolvingFactor W` induced by
any right resolver `φ : V ⥤q W` between finite quivers. -/
noncomputable def equivOfFactor {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {W : Type u₁} [Quiver.{v₁} W] [Finite W]
    [∀ a b : W, Finite (a ⟶ b)] {φ : V ⥤q W} (hφ : φ.IsRightResolver) :
    Quiver.Equiv (MinimalResolvingFactor V) (MinimalResolvingFactor W) := by
  let hVW : IsRightResolvingFactor (MinimalResolvingFactor V) W :=
    minimalResolvingFactor_le_of_isRightResolvingFactor
      ((isRightResolvingFactor_iff W V).mpr ⟨φ, hφ⟩)
  let hWV : IsRightResolvingFactor (MinimalResolvingFactor W) V :=
    (isRightResolvingFactor_iff _ V).mpr
      ⟨φ ⋙q minimalResolvingPrefunctor W, hφ.comp (minimalResolvingPrefunctor_isRightResolver W)⟩
  let h1 : IsRightResolvingFactor (MinimalResolvingFactor W) (MinimalResolvingFactor V) :=
    minimalResolvingFactor_le_of_isRightResolvingFactor hVW
  let h2 : IsRightResolvingFactor (MinimalResolvingFactor V) (MinimalResolvingFactor W) :=
    minimalResolvingFactor_le_of_isRightResolvingFactor hWV
  exact ((isRightResolvingFactor_iff _ _).mp h1 |>.choose_spec.isIso_of_isRightResolver
    ((isRightResolvingFactor_iff _ _).mp h2 |>.choose_spec)).equiv

/-- The canonical isomorphism `equivOfFactor hφ` commutes with `minimalResolvingMap` and
`φ.obj`. -/
@[simp] theorem equivOfFactor_objEquiv_minimalResolvingMap
    {V : Type u} [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    {W : Type u₁} [Quiver.{v₁} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)]
    {φ : V ⥤q W} (hφ : φ.IsRightResolver) (I : V) :
    (equivOfFactor hφ).objEquiv (minimalResolvingMap V I) = minimalResolvingMap W (φ.obj I) :=
  equiv_objEquiv_minimalResolvingMap hφ (equivOfFactor hφ) I

/-- Canonical quiver isomorphism `MinimalResolvingFactor (SingleObj (Fin k)) ≃q SingleObj (Fin k)`.
-/
noncomputable def equivSingleObj (k : ℕ) :
    Quiver.Equiv (MinimalResolvingFactor (SingleObj (Fin k))) (SingleObj (Fin k)) where
  objEquiv :=
    { toFun := fun _ ↦ SingleObj.star (Fin k)
      invFun := fun _ ↦ minimalResolvingMap (SingleObj (Fin k)) (SingleObj.star (Fin k))
      left_inv := fun x ↦ by
        obtain ⟨u, rfl⟩ := minimalResolvingMap_surjective (SingleObj (Fin k)) x
        obtain rfl : u = SingleObj.star (Fin k) := SingleObj.ext
        rfl
      right_inv := fun y ↦ SingleObj.ext }
  homEquiv {x y} := by
    have hcard : Nat.card {e : Star x.out //
        Quotient.mk (maxRightResolvingSetoid (SingleObj (Fin k))) e.1 = y} = k := by
      have heq : {e : Star x.out //
          Quotient.mk (maxRightResolvingSetoid (SingleObj (Fin k))) e.1 = y} ≃
          Star x.out :=
        { toFun := fun s ↦ s.val
          invFun := fun e ↦ ⟨e, by
            obtain ⟨u, rfl⟩ := Quotient.exists_rep y
            exact congrArg (Quotient.mk _) SingleObj.ext⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr heq, Nat.card_congr (SingleObj.starEquiv (Fin k) x.out), Nat.card_fin]
    exact finCongr hcard

/-- If a nonempty finite quiver `V` has constant out-degree `k`, then its minimal right-resolving
factor `MinimalResolvingFactor V` is quiver-isomorphic to `SingleObj (Fin k)`. -/
theorem equivSingleObjOfConstantOutDegree {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {k : ℕ} (hne : Nonempty V) (hdeg : HasConstantOutDegree V k) :
    Nonempty (Quiver.Equiv (MinimalResolvingFactor V) (SingleObj (Fin k))) := by
  let _ := hne
  have hdeg' : ∀ i : V, Nat.card (Star i) = k := (hasConstantOutDegree_iff V k).mp hdeg
  let φ : V ⥤q SingleObj (Fin k) :=
    { obj := fun _ ↦ SingleObj.star (Fin k)
      map := fun {u v} f ↦
        SingleObj.toHom (finCongr (hdeg' u) (equivFinOfFinite (Star u) ⟨v, f⟩)) }
  have hφ : φ.IsRightResolver := by
    rw [Prefunctor.isRightResolver_iff]
    refine ⟨fun x ↦ ⟨Classical.arbitrary V, SingleObj.ext⟩, fun u ↦ ?_⟩
    let eu : Star u ≃ Fin k := (equivFinOfFinite (Star u)).trans (finCongr (hdeg' u))
    have hstar : φ.star u = (SingleObj.starEquiv (Fin k) (φ.obj u)).symm ∘ eu :=
      funext fun ⟨v, f⟩ ↦ by simp [φ, eu]
    rw [hstar]
    exact (SingleObj.starEquiv (Fin k) (φ.obj u)).symm.bijective.comp eu.bijective
  exact ⟨(equivOfFactor hφ).trans (equivSingleObj k)⟩

/-- `MinimalResolvingFactor V` is strongly connected whenever `V` is strongly connected. -/
theorem isStronglyConnected {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] (hV : IsStronglyConnected V) :
    IsStronglyConnected (MinimalResolvingFactor V) :=
  (minimalResolvingPrefunctor_isRightResolver V).isStronglyConnected hV

end MinimalResolvingFactor

end Functoriality

section Examples

local instance instFiniteHomTwoResetVertex (a b : TwoResetVertex) : Finite (a ⟶ b) :=
  Finite.of_injective _ twoResetPrefunctor_isRightResolver.map_injective

local instance instFiniteHomTwoCycleVertex (a b : TwoCycleVertex) : Finite (a ⟶ b) :=
  Finite.of_injective _ twoCyclePrefunctor_isBiResolver.isRightResolver.map_injective

/-- `MinimalResolvingFactor TwoResetVertex` is quiver-isomorphic to `SingleObj (Fin 2)`. -/
theorem minimalResolvingFactor_twoResetVertex_equiv :
    Nonempty (Quiver.Equiv (MinimalResolvingFactor TwoResetVertex) (SingleObj (Fin 2))) :=
  MinimalResolvingFactor.equivSingleObjOfConstantOutDegree
    ⟨TwoResetVertex.zero⟩ hasConstantOutDegree_twoResetVertex

/-- `MinimalResolvingFactor TwoResetVertex` has cardinality `1`. -/
theorem card_minimalResolvingFactor_twoResetVertex :
    Nat.card (MinimalResolvingFactor TwoResetVertex) = 1 := by
  obtain ⟨e⟩ := minimalResolvingFactor_twoResetVertex_equiv
  rw [Nat.card_congr e.objEquiv, Nat.card_eq_one_iff_unique]
  exact ⟨inferInstance, ⟨SingleObj.star (Fin 2)⟩⟩

/-- `MinimalResolvingFactor TwoCycleVertex` is quiver-isomorphic to `SingleObj (Fin 1)`. -/
theorem minimalResolvingFactor_twoCycleVertex_equiv :
    Nonempty (Quiver.Equiv (MinimalResolvingFactor TwoCycleVertex) (SingleObj (Fin 1))) :=
  MinimalResolvingFactor.equivSingleObjOfConstantOutDegree
    ⟨TwoCycleVertex.zero⟩ hasConstantOutDegree_twoCycleVertex

/-- `MinimalResolvingFactor TwoCycleVertex` has cardinality `1`. -/
theorem card_minimalResolvingFactor_twoCycleVertex :
    Nat.card (MinimalResolvingFactor TwoCycleVertex) = 1 := by
  obtain ⟨e⟩ := minimalResolvingFactor_twoCycleVertex_equiv
  rw [Nat.card_congr e.objEquiv, Nat.card_eq_one_iff_unique]
  exact ⟨inferInstance, ⟨SingleObj.star (Fin 1)⟩⟩

/-- Two-vertex strongly connected quiver with non-constant out-degree (`out-deg(0) = 2`,
`out-deg(1) = 1`). -/
inductive TwoAsymVertex : Type
  | zero
  | one
  deriving DecidableEq

/-- Arrow family of `TwoAsymVertex`: `0 ⟶ 0`, `0 ⟶ 1`, and `1 ⟶ 0` are unique, while `1 ⟶ 1`
is empty. -/
@[expose] def TwoAsymHom : TwoAsymVertex → TwoAsymVertex → Type
  | .zero, .zero => Unit
  | .zero, .one => Unit
  | .one, .zero => Unit
  | .one, .one => _root_.Empty

instance instQuiverTwoAsymVertex : Quiver.{0} TwoAsymVertex where
  Hom := TwoAsymHom

instance instFiniteTwoAsymVertex : Finite TwoAsymVertex :=
  Finite.of_equiv Bool
    ⟨fun b ↦ if b then .one else .zero,
     fun | .zero => false | .one => true,
     fun b ↦ by cases b <;> rfl,
     fun v ↦ by cases v <;> rfl⟩

instance instFiniteHomTwoAsymVertex (a b : TwoAsymVertex) : Finite (a ⟶ b) := by
  change Finite (TwoAsymHom a b)
  cases a <;> cases b <;> dsimp [TwoAsymHom] <;> exact Finite.of_fintype _

/-- `TwoAsymVertex` is strongly connected. -/
theorem isStronglyConnected_twoAsymVertex : IsStronglyConnected TwoAsymVertex := by
  intro u v
  cases u <;> cases v
  · exact ⟨Path.nil⟩
  · exact ⟨Quiver.Hom.toPath (V := TwoAsymVertex) (a := .zero) (b := .one) ()⟩
  · exact ⟨Quiver.Hom.toPath (V := TwoAsymVertex) (a := .one) (b := .zero) ()⟩
  · exact ⟨Path.nil⟩

/-- `TwoAsymVertex` does not have constant out-degree (`2 ≠ 1`). -/
theorem not_isConstantOutDegree_twoAsymVertex : ¬ IsConstantOutDegree TwoAsymVertex := by
  intro hk_ex
  obtain ⟨k, hk⟩ := (isConstantOutDegree_iff TwoAsymVertex).mp hk_ex
  have hk' := (hasConstantOutDegree_iff TwoAsymVertex k).mp hk
  have h0 : Star TwoAsymVertex.zero ≃ Bool :=
    { toFun := fun s ↦ match s.1 with | .zero => false | .one => true
      invFun := fun b ↦ if b then ⟨.one, ()⟩ else ⟨.zero, ()⟩
      left_inv := fun ⟨v, f⟩ ↦ by cases v <;> rfl
      right_inv := fun b ↦ by cases b <;> rfl }
  have h1 : Star TwoAsymVertex.one ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨.zero, ()⟩
      left_inv := fun ⟨v, f⟩ ↦ by
        cases v
        · rfl
        · exact f.elim
      right_inv := fun _ ↦ rfl }
  have c0 : Nat.card (Star TwoAsymVertex.zero) = 2 := by
    rw [Nat.card_congr h0, Nat.card_eq_fintype_card, Fintype.card_bool]
  have c1 : Nat.card (Star TwoAsymVertex.one) = 1 := by
    rw [Nat.card_congr h1, Nat.card_eq_fintype_card, Fintype.card_unit]
  have h0k := hk' TwoAsymVertex.zero
  have h1k := hk' TwoAsymVertex.one
  omega

/-- The canonical quotient resolver `minimalResolvingPrefunctor TwoAsymVertex` is a quiver
isomorphism. -/
theorem minimalResolvingPrefunctor_twoAsymVertex_isIso :
    (minimalResolvingPrefunctor TwoAsymVertex).IsIso := by
  have hres := minimalResolvingPrefunctor_isRightResolver TwoAsymVertex
  refine hres.isIso_of_obj_bijective ⟨?_, hres.obj_surjective⟩
  intro a b hab
  have hstar : Nat.card (Star a) = Nat.card (Star b) := by
    let π := minimalResolvingPrefunctor TwoAsymVertex
    have h1 := Nat.card_congr (_root_.Equiv.ofBijective (π.star a) (hres.star_bijective a))
    have h2 := Nat.card_congr (_root_.Equiv.ofBijective (π.star b) (hres.star_bijective b))
    have hπeq : π.obj a = π.obj b := hab
    rw [h1, h2, hπeq]
  cases a <;> cases b
  · rfl
  · exfalso
    apply not_isConstantOutDegree_twoAsymVertex
    refine (isConstantOutDegree_iff TwoAsymVertex).mpr
      ⟨Nat.card (Star TwoAsymVertex.zero), ?_⟩
    exact (hasConstantOutDegree_iff TwoAsymVertex _).mpr fun v ↦ by
      cases v
      · rfl
      · exact hstar.symm
  · exfalso
    apply not_isConstantOutDegree_twoAsymVertex
    refine (isConstantOutDegree_iff TwoAsymVertex).mpr
      ⟨Nat.card (Star TwoAsymVertex.zero), ?_⟩
    exact (hasConstantOutDegree_iff TwoAsymVertex _).mpr fun v ↦ by
      cases v
      · rfl
      · exact hstar
  · rfl

/-- `MinimalResolvingFactor TwoAsymVertex` has cardinality `2` (a non-constant-outdegree quiver
that does not collapse to a single-vertex bouquet). -/
theorem card_minimalResolvingFactor_twoAsymVertex :
    Nat.card (MinimalResolvingFactor TwoAsymVertex) = 2 := by
  have hiso := minimalResolvingPrefunctor_twoAsymVertex_isIso
  rw [← Nat.card_congr hiso.equiv.objEquiv]
  have eBool : TwoAsymVertex ≃ Bool :=
    { toFun := fun | .zero => false | .one => true
      invFun := fun b ↦ if b then .one else .zero
      left_inv := fun v ↦ by cases v <;> rfl
      right_inv := fun b ↦ by cases b <;> rfl }
  rw [Nat.card_congr eBool, Nat.card_eq_fintype_card, Fintype.card_bool]

end Examples

end Quiver
