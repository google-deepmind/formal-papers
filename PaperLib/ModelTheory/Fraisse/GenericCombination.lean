module

public import PaperLib.ModelTheory.TypeSpace.RyllNardzewski
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Generic Combinations of Countable $\omega$-Categorical Structures

This module defines generic combinations of countably infinite $\omega$-categorical structures over
disjoint relational signatures `L₁` and `L₂`, and proves their oligomorphicity,
$\omega$-categoricity, parameter-orbit intersection lemma, and uniqueness up to isomorphism:

1. **Generic combinations (`IsGenericCombination`)**: a countable nonempty `(L₁.sum L₂)`-structure
   modelling `L₁.completeTheory M₁` and `L₂.completeTheory M₂` on its reducts whose reduct orbits
   meet on all pairs of injective $k$-tuples and whose joint automorphism orbits on injective
   $k$-tuples coincide with the intersection of its reduct orbits.
2. **Oligomorphicity, $\omega$-categoricity, parameter-orbit intersection, and uniqueness**:
   `IsGenericCombination.hasFinitelyManyOrbits`, `IsGenericCombination.isOmegaCategorical`,
   orbit intersection over finite parameter tuples
   (`IsGenericCombination.exists_orbit_inter_over_params`), and uniqueness up to
   `(L₁.sum L₂)`-isomorphism (`IsGenericCombination.nonempty_equiv`).

For the Bodirsky–Greiner existence characterization in terms of `HasNoAlgebraicity` and
`IsPreservedByAllPermutations`, see
`PaperLib.ModelTheory.Fraisse.GenericCombinationExistence`.

## Main definitions

* `PaperLib.ModelTheory.sumStructure`: builds an `(L₁.sum L₂)`-structure on a common carrier from
  `L₁.Structure M` and `L₂.Structure M`.
* `PaperLib.ModelTheory.leftReduct`, `PaperLib.ModelTheory.rightReduct`: the `L₁`- and `L₂`-reducts
  of an `(L₁.sum L₂)`-structure.
* `PaperLib.ModelTheory.IsGenericCombination`: predicate that an `(L₁.sum L₂)`-structure `M` is a
  generic combination of `M₁` and `M₂`.

## Main results

* `PaperLib.ModelTheory.IsGenericCombination.isOmegaCategorical`: every generic combination of
  $\omega$-categorical structures over countable relational signatures is $\omega$-categorical.
* `PaperLib.ModelTheory.IsGenericCombination.exists_orbit_inter_over_params`: tuples outside a
  finite parameter set with identical equality kernels share a common realization in their
  respective parameter-stabilizer orbits.
* `PaperLib.ModelTheory.IsGenericCombination.nonempty_equiv`: any two generic combinations of `M₁`
  and `M₂` are `(L₁.sum L₂)`-isomorphic.

## References

* M. Bodirsky and J. Greiner, "Complexity of combinations of qualitative constraint satisfaction
  problems", *Logical Methods in Computer Science* 16(1), 2020, Lemma 2.7 and Lemma 2.8.
-/

public section

universe u₁ v₁ u₂ v₂ w₁ w₂ w w'

namespace PaperLib.ModelTheory

open FirstOrder FirstOrder.Language

/-- Combines an `L₁`-structure and an `L₂`-structure on the same carrier `M` into an
`(L₁.sum L₂)`-structure. -/
@[expose, instance_reducible]
def sumStructure {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} (M : Type w)
    [s₁ : Language.Structure L₁ M] [s₂ : Language.Structure L₂ M] :
    (L₁.sum L₂).Structure M where
  funMap | .inl f, xs => @Structure.funMap L₁ M s₁ _ f xs
         | .inr f, xs => @Structure.funMap L₂ M s₂ _ f xs
  RelMap | .inl R, xs => @Structure.RelMap L₁ M s₁ _ R xs
         | .inr R, xs => @Structure.RelMap L₂ M s₂ _ R xs

/-- Left reduct `M^{\tau_1}` of an `(L₁.sum L₂)`-structure `M`. -/
@[expose, instance_reducible]
def leftReduct (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂}) (M : Type w)
    [(L₁.sum L₂).Structure M] : L₁.Structure M :=
  (LHom.sumInl : L₁ →ᴸ L₁.sum L₂).reduct M

/-- Right reduct `M^{\tau_2}` of an `(L₁.sum L₂)`-structure `M`. -/
@[expose, instance_reducible]
def rightReduct (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂}) (M : Type w)
    [(L₁.sum L₂).Structure M] : L₂.Structure M :=
  (LHom.sumInr : L₂ →ᴸ L₁.sum L₂).reduct M

@[simp] theorem sumStructure_relMap_inl {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {M : Type w} [s₁ : Language.Structure L₁ M] [s₂ : Language.Structure L₂ M]
    {k : ℕ} (R : L₁.Relations k) (xs : Fin k → M) :
    @Structure.RelMap (L₁.sum L₂) M (sumStructure M) k (.inl R) xs ↔
      @Structure.RelMap L₁ M s₁ k R xs := Iff.rfl

@[simp] theorem sumStructure_relMap_inr {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {M : Type w} [s₁ : Language.Structure L₁ M] [s₂ : Language.Structure L₂ M]
    {k : ℕ} (R : L₂.Relations k) (xs : Fin k → M) :
    @Structure.RelMap (L₁.sum L₂) M (sumStructure M) k (.inr R) xs ↔
      @Structure.RelMap L₂ M s₂ k R xs := Iff.rfl

@[simp] theorem leftReduct_relMap {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {M : Type w} [st : (L₁.sum L₂).Structure M] {k : ℕ} (R : L₁.Relations k) (xs : Fin k → M) :
    @Structure.RelMap L₁ M (leftReduct L₁ L₂ M) k R xs ↔
      @Structure.RelMap (L₁.sum L₂) M st k (.inl R) xs := Iff.rfl

@[simp] theorem rightReduct_relMap {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {M : Type w} [st : (L₁.sum L₂).Structure M] {k : ℕ} (R : L₂.Relations k) (xs : Fin k → M) :
    @Structure.RelMap L₂ M (rightReduct L₁ L₂ M) k R xs ↔
      @Structure.RelMap (L₁.sum L₂) M st k (.inr R) xs := Iff.rfl

theorem leftReduct_sumStructure {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {M : Type w} [s₁ : Language.Structure L₁ M] [s₂ : Language.Structure L₂ M] :
    @leftReduct L₁ L₂ M (sumStructure M) = s₁ := by
  cases s₁; rfl

theorem rightReduct_sumStructure {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {M : Type w} [s₁ : Language.Structure L₁ M] [s₂ : Language.Structure L₂ M] :
    @rightReduct L₁ L₂ M (sumStructure M) = s₂ := by
  cases s₂; rfl

theorem sumStructure_leftReduct_rightReduct (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂})
    (M : Type w) [S : (L₁.sum L₂).Structure M] :
    @sumStructure L₁ L₂ M (leftReduct L₁ L₂ M) (rightReduct L₁ L₂ M) = S := by
  cases S; dsimp [sumStructure, leftReduct, rightReduct, LHom.reduct]
  ext <;> rename_i f _ <;> cases f <;> rfl

/-- A countable nonempty `(L₁.sum L₂)`-structure `M` is a **generic combination** of `M₁` and `M₂`
if its reducts model `L₁.completeTheory M₁` and `L₂.completeTheory M₂`, for all injective $k$-tuples
`a, b : Fin k → M` the `L₁`-orbit of `a` meets the `L₂`-orbit of `b`, and on every injective
$k$-tuple `a : Fin k → M` the `(L₁.sum L₂)`-orbit equals the intersection of its `L₁`- and
`L₂`-orbits. -/
structure IsGenericCombination (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂})
    (M₁ : Type w₁) [L₁.Structure M₁] (M₂ : Type w₂) [L₂.Structure M₂]
    (M : Type w) [(L₁.sum L₂).Structure M] : Prop where
  /-- `M` is countable. -/
  countable : Countable M
  /-- `M` is nonempty. -/
  nonempty : Nonempty M
  /-- `M^{\tau_1}` models `Th(M₁)`. -/
  models_left : @Theory.Model L₁ M (leftReduct L₁ L₂ M) (L₁.completeTheory M₁)
  /-- `M^{\tau_2}` models `Th(M₂)`. -/
  models_right : @Theory.Model L₂ M (rightReduct L₁ L₂ M) (L₂.completeTheory M₂)
  /-- Orbit intersection on all pairs of injective $k$-tuples. -/
  orbit_inter_nonempty : ∀ (k : ℕ) (a b : Fin k → M),
    Function.Injective a → Function.Injective b →
      (@autOrbit L₁ M (leftReduct L₁ L₂ M) (Fin k) a ∩
        @autOrbit L₂ M (rightReduct L₁ L₂ M) (Fin k) b).Nonempty
  /-- Coincidence of joint orbit and intersection of reduct orbits on injective $k$-tuples. -/
  orbit_inter_eq : ∀ (k : ℕ) (a : Fin k → M),
    Function.Injective a →
      @autOrbit L₁ M (leftReduct L₁ L₂ M) (Fin k) a ∩
        @autOrbit L₂ M (rightReduct L₁ L₂ M) (Fin k) a =
      autOrbit (L₁.sum L₂) a

section BasicProperties

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
  {M₁ : Type w₁} [L₁.Structure M₁] {M₂ : Type w₂} [L₂.Structure M₂]
  {M : Type w} [(L₁.sum L₂).Structure M]

/-- Every `(L₁.sum L₂)`-automorphism of `M` restricts to an `L₁`-automorphism of `leftReduct M`. -/
@[expose] def equivLeftReduct (g : M ≃[L₁.sum L₂] M) :
    @Language.Equiv L₁ M M (leftReduct L₁ L₂ M) (leftReduct L₁ L₂ M) :=
  let _ : L₁.Structure M := leftReduct L₁ L₂ M
  { toEquiv := g.toEquiv
    map_fun' := fun f xs => g.map_fun (Sum.inl f) xs
    map_rel' := fun R xs => g.map_rel (Sum.inl R) xs }

@[simp]
theorem equivLeftReduct_apply (g : M ≃[L₁.sum L₂] M) (x : M) :
    equivLeftReduct g x = g x := rfl

/-- Every `(L₁.sum L₂)`-automorphism of `M` restricts to an `L₂`-automorphism of `rightReduct M`. -/
@[expose] def equivRightReduct (g : M ≃[L₁.sum L₂] M) :
    @Language.Equiv L₂ M M (rightReduct L₁ L₂ M) (rightReduct L₁ L₂ M) :=
  let _ : L₂.Structure M := rightReduct L₁ L₂ M
  { toEquiv := g.toEquiv
    map_fun' := fun f xs => g.map_fun (Sum.inr f) xs
    map_rel' := fun R xs => g.map_rel (Sum.inr R) xs }

@[simp]
theorem equivRightReduct_apply (g : M ≃[L₁.sum L₂] M) (x : M) :
    equivRightReduct g x = g x := rfl

/-- A bijection `M ≃ M` that underlies both an `L₁`-automorphism of `leftReduct M` and an
`L₂`-automorphism of `rightReduct M` underlies an `(L₁.sum L₂)`-automorphism of `M`. -/
@[expose] def equivSumOfReducts
    (g₁ : @Language.Equiv L₁ M M (leftReduct L₁ L₂ M) (leftReduct L₁ L₂ M))
    (g₂ : @Language.Equiv L₂ M M (rightReduct L₁ L₂ M) (rightReduct L₁ L₂ M))
    (heq : ∀ x : M, g₁ x = g₂ x) : M ≃[L₁.sum L₂] M :=
  let _ : L₁.Structure M := leftReduct L₁ L₂ M
  let _ : L₂.Structure M := rightReduct L₁ L₂ M
  { toEquiv := g₁.toEquiv
    map_fun' := fun f xs => by
      rcases f with f₁ | f₂
      · exact g₁.map_fun f₁ xs
      · have hcomp : g₁ ∘ xs = g₂ ∘ xs := funext fun i => heq (xs i)
        change g₁ (@Structure.funMap L₂ M (rightReduct L₁ L₂ M) _ f₂ xs) =
          @Structure.funMap L₂ M (rightReduct L₁ L₂ M) _ f₂ (g₁ ∘ xs)
        rw [heq, hcomp]
        exact g₂.map_fun f₂ xs
    map_rel' := fun R xs => by
      rcases R with R₁ | R₂
      · exact g₁.map_rel R₁ xs
      · have hcomp : g₁ ∘ xs = g₂ ∘ xs := funext fun i => heq (xs i)
        change @Structure.RelMap L₂ M (rightReduct L₁ L₂ M) _ R₂ (g₁ ∘ xs) ↔
          @Structure.RelMap L₂ M (rightReduct L₁ L₂ M) _ R₂ xs
        rw [hcomp]
        exact g₂.map_rel R₂ xs }

theorem IsGenericCombination.models_unionTheory
    (h : IsGenericCombination L₁ L₂ M₁ M₂ M) :
    M ⊨ ((LHom.sumInl : L₁ →ᴸ L₁.sum L₂).onTheory (L₁.completeTheory M₁) ∪
      (LHom.sumInr : L₂ →ᴸ L₁.sum L₂).onTheory (L₂.completeTheory M₂)) := by
  rw [Theory.model_union_iff]
  have : @LHom.IsExpansionOn L₁ (L₁.sum L₂) LHom.sumInl M (leftReduct L₁ L₂ M) _ :=
    LHom.isExpansionOn_reduct LHom.sumInl M
  have : @LHom.IsExpansionOn L₂ (L₁.sum L₂) LHom.sumInr M (rightReduct L₁ L₂ M) _ :=
    LHom.isExpansionOn_reduct LHom.sumInr M
  exact ⟨(@LHom.onTheory_model L₁ (L₁.sum L₂) M (leftReduct L₁ L₂ M) _ LHom.sumInl _
      (L₁.completeTheory M₁)).mpr h.models_left,
    (@LHom.onTheory_model L₂ (L₁.sum L₂) M (rightReduct L₁ L₂ M) _ LHom.sumInr _
      (L₂.completeTheory M₂)).mpr h.models_right⟩

/-- In a generic combination `M` of $\omega$-categorical structures `M₁` and `M₂`, the reducts of
`M` are isomorphic to `M₁` and `M₂`. -/
theorem IsGenericCombination.reduct_equivs (h : IsGenericCombination L₁ L₂ M₁ M₂ M)
    (hcat₁ : IsOmegaCategorical L₁ M₁) (hcat₂ : IsOmegaCategorical L₂ M₂) :
    Nonempty (@Language.Equiv L₁ M M₁ (leftReduct L₁ L₂ M) _) ∧
      Nonempty (@Language.Equiv L₂ M M₂ (rightReduct L₁ L₂ M) _) := by
  have := h.countable
  exact ⟨@IsOmegaCategorical.nonempty_equiv_univ L₁ M₁ _ hcat₁ M (leftReduct L₁ L₂ M) _
      h.models_left,
    @IsOmegaCategorical.nonempty_equiv_univ L₂ M₂ _ hcat₂ M (rightReduct L₁ L₂ M) _
      h.models_right⟩

private theorem factor_tuple_injective {X : Type*} {n : ℕ} (x : Fin n → X) :
    ∃ (k : ℕ) (p : Fin n → Fin k) (a : Fin k → X),
      Function.Surjective p ∧ Function.Injective a ∧ x = a ∘ p := by
  classical
  let s : Finset X := Finset.univ.image x
  let e : Fin s.card ≃ s := s.equivFin.symm
  let a : Fin s.card → X := fun j => (e j).val
  let p : Fin n → Fin s.card :=
    fun i => e.symm ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
  refine ⟨s.card, p, a, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e j).property
    refine ⟨i, ?_⟩
    dsimp [p]
    apply e.injective
    simp [hi]
  · intro j₁ j₂ hj
    exact e.injective (Subtype.ext hj)
  · ext i
    simp [a, p]

/-- Every generic combination has `(L₁.sum L₂)`-orbits coinciding with the intersection of its
reduct orbits on *all* tuples `Fin n → M` (with or without repeated entries). -/
theorem IsGenericCombination.orbit_inter_eq_all (h : IsGenericCombination L₁ L₂ M₁ M₂ M)
    {n : ℕ} (x : Fin n → M) :
    @autOrbit L₁ M (leftReduct L₁ L₂ M) (Fin n) x ∩
      @autOrbit L₂ M (rightReduct L₁ L₂ M) (Fin n) x =
    autOrbit (L₁.sum L₂) x := by
  ext y
  constructor
  · rintro ⟨⟨g₁, rfl⟩, ⟨g₂, hg₂⟩⟩
    obtain ⟨k, p, a, hp_surj, ha_inj, rfl⟩ := factor_tuple_injective x
    have hg12 : g₁ ∘ a = g₂ ∘ a := by
      ext j
      obtain ⟨i, rfl⟩ := hp_surj j
      exact (congrFun hg₂ i).symm
    have hmem : g₁ ∘ a ∈
        @autOrbit L₁ M (leftReduct L₁ L₂ M) (Fin k) a ∩
          @autOrbit L₂ M (rightReduct L₁ L₂ M) (Fin k) a :=
      ⟨⟨g₁, rfl⟩, ⟨g₂, hg12.symm⟩⟩
    rw [h.orbit_inter_eq k a ha_inj] at hmem
    rcases hmem with ⟨g, hg⟩
    exact ⟨g, funext fun i => congrFun hg (p i)⟩
  · rintro ⟨g, rfl⟩
    exact ⟨⟨equivLeftReduct g, rfl⟩, ⟨equivRightReduct g, rfl⟩⟩

theorem IsGenericCombination.hasFinitelyManyOrbits [L₁.IsRelational] [L₂.IsRelational]
    (h : IsGenericCombination L₁ L₂ M₁ M₂ M)
    (hcat₁ : IsOmegaCategorical L₁ M₁) (hcat₂ : IsOmegaCategorical L₂ M₂)
    [Countable (Σ l, L₁.Relations l)] [Countable (Σ l, L₂.Relations l)] :
    HasFinitelyManyOrbits (L₁.sum L₂) M := by
  obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := h.reduct_equivs hcat₁ hcat₂
  have horb₁ := hcat₁.hasFinitelyManyOrbits
  have horb₂ := hcat₂.hasFinitelyManyOrbits
  intro n
  let Q₁ := Quotient (@autOrbitSetoid L₁ M₁ _ (Fin n))
  let Q₂ := Quotient (@autOrbitSetoid L₂ M₂ _ (Fin n))
  have : Finite Q₁ := horb₁ n
  have : Finite Q₂ := horb₂ n
  let _ : L₁.Structure M := leftReduct L₁ L₂ M
  let _ : L₂.Structure M := rightReduct L₁ L₂ M
  let mapPair : Quotient (autOrbitSetoid (L₁.sum L₂) M (Fin n)) → Q₁ × Q₂ :=
    Quotient.lift (fun x => (Quotient.mk _ (e₁ ∘ x), Quotient.mk _ (e₂ ∘ x)))
      fun x y hxy => by
        rcases hxy with ⟨g, rfl⟩
        exact Prod.ext
          (Quotient.sound ⟨(e₁.comp (equivLeftReduct g)).comp e₁.symm,
            funext fun i => by simp⟩)
          (Quotient.sound ⟨(e₂.comp (equivRightReduct g)).comp e₂.symm,
            funext fun i => by simp⟩)
  have hinj : Function.Injective mapPair := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun x y hxy => ?_) hq
    have hx₁ : e₁ ∘ y ∈ autOrbit L₁ (e₁ ∘ x) := Quotient.exact (congrArg Prod.fst hxy)
    have hx₂ : e₂ ∘ y ∈ autOrbit L₂ (e₂ ∘ x) := Quotient.exact (congrArg Prod.snd hxy)
    rcases hx₁ with ⟨g₁, hg₁⟩
    rcases hx₂ with ⟨g₂, hg₂⟩
    have hy₁ : y ∈ @autOrbit L₁ M (leftReduct L₁ L₂ M) (Fin n) x :=
      ⟨(e₁.symm.comp g₁).comp e₁, funext fun i => by
        have := congrFun hg₁ i
        simpa using congrArg e₁.symm this⟩
    have hy₂ : y ∈ @autOrbit L₂ M (rightReduct L₁ L₂ M) (Fin n) x :=
      ⟨(e₂.symm.comp g₂).comp e₂, funext fun i => by
        have := congrFun hg₂ i
        simpa using congrArg e₂.symm this⟩
    have hy : y ∈ autOrbit (L₁.sum L₂) x := by
      rw [← h.orbit_inter_eq_all x]
      exact ⟨hy₁, hy₂⟩
    exact Quotient.sound hy
  exact Finite.of_injective mapPair hinj

/-- Every generic combination of $\omega$-categorical structures over countable relational
signatures is itself $\omega$-categorical. -/
theorem IsGenericCombination.isOmegaCategorical [L₁.IsRelational] [L₂.IsRelational]
    (h : IsGenericCombination L₁ L₂ M₁ M₂ M)
    (hcat₁ : IsOmegaCategorical L₁ M₁) (hcat₂ : IsOmegaCategorical L₂ M₂)
    [Countable (Σ l, L₁.Relations l)] [Countable (Σ l, L₂.Relations l)] :
    IsOmegaCategorical (L₁.sum L₂) M := by
  have := h.countable
  have : Infinite M₁ := hcat₁.2.1
  have : @Theory.Model L₁ M (leftReduct L₁ L₂ M) (L₁.completeTheory M₁) := h.models_left
  have : Infinite M :=
    @infinite_of_models_completeTheory L₁ M₁ _ _ M (leftReduct L₁ L₂ M) h.models_left
  have : Countable (Σ l, (L₁.sum L₂).Relations l) := by
    let eqv : (Σ l, L₁.Relations l ⊕ L₂.Relations l) ≃
        (Σ l, L₁.Relations l) ⊕ (Σ l, L₂.Relations l) :=
      { toFun := fun ⟨l, r⟩ => r.elim (fun r₁ => .inl ⟨l, r₁⟩) (fun r₂ => .inr ⟨l, r₂⟩)
        invFun := Sum.elim (fun ⟨l, r₁⟩ => ⟨l, .inl r₁⟩) (fun ⟨l, r₂⟩ => ⟨l, .inr r₂⟩)
        left_inv := fun ⟨_, r⟩ => by cases r <;> rfl
        right_inv := fun s => by cases s <;> rfl }
    exact Countable.of_equiv _ eqv.symm
  exact (h.hasFinitelyManyOrbits hcat₁ hcat₂).isOmegaCategorical

/-- **Parameter-Orbit Intersection Lemma ([BG20], Lemma 2.7(1)).** In a generic combination `M`,
given any parameter tuple `c : Fin m → M` and two $r$-tuples `t₁, t₂ : Fin r → M` disjoint from
`Set.range c` that have the same equality kernel (`∀ i j, t₁ i = t₁ j ↔ t₂ i = t₂ j`), there exist
`g₁ ∈ Aut(M^{\tau_1})` and `g₂ ∈ Aut(M^{\tau_2})` fixing `c` pointwise such that
`g₁ ∘ t₁ = g₂ ∘ t₂`. -/
theorem IsGenericCombination.exists_orbit_inter_over_params
    (h : IsGenericCombination L₁ L₂ M₁ M₂ M)
    {m r : ℕ} (c : Fin m → M) (t₁ t₂ : Fin r → M)
    (hdisj₁ : ∀ i, t₁ i ∉ Set.range c)
    (hdisj₂ : ∀ i, t₂ i ∉ Set.range c)
    (hker : ∀ i j, t₁ i = t₁ j ↔ t₂ i = t₂ j) :
    ∃ (g₁ : @Language.Equiv L₁ M M (leftReduct L₁ L₂ M) (leftReduct L₁ L₂ M))
      (g₂ : @Language.Equiv L₂ M M (rightReduct L₁ L₂ M) (rightReduct L₁ L₂ M)),
      g₁ ∘ c = c ∧ g₂ ∘ c = c ∧ g₁ ∘ t₁ = g₂ ∘ t₂ := by
  classical
  let _ : L₁.Structure M := leftReduct L₁ L₂ M
  let _ : L₂.Structure M := rightReduct L₁ L₂ M
  obtain ⟨m', pc, c', hpc_surj, hc'_inj, rfl⟩ := factor_tuple_injective c
  obtain ⟨r', pt, u₁, hpt_surj, hu₁_inj, rfl⟩ := factor_tuple_injective t₁
  choose invPt hinvPt using (show ∀ j, ∃ i, pt i = j from hpt_surj)
  let u₂ : Fin r' → M := fun j => t₂ (invPt j)
  have ht₂_eq : t₂ = u₂ ∘ pt := by
    ext i
    dsimp [u₂]
    symm
    apply (hker (invPt (pt i)) i).mp
    simp [Function.comp_apply, hinvPt (pt i)]
  have hu₂_inj : Function.Injective u₂ := by
    intro j₁ j₂ hj
    have h12 : (u₁ ∘ pt) (invPt j₁) = (u₁ ∘ pt) (invPt j₂) := (hker _ _).mpr hj
    simpa [Function.comp_apply, hinvPt] using hu₁_inj h12
  have happend_inj : ∀ (u : Fin r' → M), Function.Injective u →
      (∀ j, u j ∉ Set.range (c' ∘ pc)) → Function.Injective (Fin.append c' u) := by
    intro u hu_inj hu_disj x y hxy
    have hsplit : ∀ z : Fin (m' + r'),
        (∃ i, z = Fin.castAdd r' i) ∨ (∃ j, z = Fin.natAdd m' j) :=
      Fin.addCases (fun i => Or.inl ⟨i, rfl⟩) (fun j => Or.inr ⟨j, rfl⟩)
    rcases hsplit x with ⟨i₁, rfl⟩ | ⟨j₁, rfl⟩ <;> rcases hsplit y with ⟨i₂, rfl⟩ | ⟨j₂, rfl⟩
    · simp only [Fin.append_left] at hxy
      exact congrArg (Fin.castAdd r') (hc'_inj hxy)
    · simp only [Fin.append_left, Fin.append_right] at hxy
      obtain ⟨ic, rfl⟩ := hpc_surj i₁
      exact False.elim (hu_disj j₂ ⟨ic, hxy⟩)
    · simp only [Fin.append_right, Fin.append_left] at hxy
      obtain ⟨ic, rfl⟩ := hpc_surj i₂
      exact False.elim (hu_disj j₁ ⟨ic, hxy.symm⟩)
    · simp only [Fin.append_right] at hxy
      exact congrArg (Fin.natAdd m') (hu_inj hxy)
  have hcu₁_inj : Function.Injective (Fin.append c' u₁) :=
    happend_inj u₁ hu₁_inj fun j => by
      obtain ⟨it, rfl⟩ := hpt_surj j
      exact hdisj₁ it
  have hcu₂_inj : Function.Injective (Fin.append c' u₂) :=
    happend_inj u₂ hu₂_inj fun j => hdisj₂ (invPt j)
  obtain ⟨d, ⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ :=
    h.orbit_inter_nonempty (m' + r') (Fin.append c' u₁) (Fin.append c' u₂) hcu₁_inj hcu₂_inj
  let dLeft : Fin m' → M := d ∘ Fin.castAdd r'
  have hdLeft₁ : g₁ ∘ c' = dLeft := funext fun i => by
    simpa [dLeft] using congrFun hg₁ (Fin.castAdd r' i)
  have hdLeft₂ : g₂ ∘ c' = dLeft := funext fun i => by
    simpa [dLeft] using congrFun hg₂ (Fin.castAdd r' i)
  have hd_mem : dLeft ∈
      @autOrbit L₁ M (leftReduct L₁ L₂ M) (Fin m') c' ∩
        @autOrbit L₂ M (rightReduct L₁ L₂ M) (Fin m') c' :=
    ⟨⟨g₁, hdLeft₁⟩, ⟨g₂, hdLeft₂⟩⟩
  rw [h.orbit_inter_eq m' c' hc'_inj] at hd_mem
  rcases hd_mem with ⟨g, hg⟩
  refine ⟨(equivLeftReduct g.symm).comp g₁, (equivRightReduct g.symm).comp g₂, ?_, ?_, ?_⟩
  · ext i
    have h1 := congrFun hdLeft₁ (pc i)
    have h2 := congrFun hg (pc i)
    change g.symm (g₁ (c' (pc i))) = c' (pc i)
    rw [Function.comp_apply] at h1 h2
    rw [h1, ← h2, g.symm_apply_apply]
  · ext i
    have h1 := congrFun hdLeft₂ (pc i)
    have h2 := congrFun hg (pc i)
    change g.symm (g₂ (c' (pc i))) = c' (pc i)
    rw [Function.comp_apply] at h1 h2
    rw [h1, ← h2, g.symm_apply_apply]
  · rw [ht₂_eq]
    ext i
    have h1 := congrFun hg₁ (Fin.natAdd m' (pt i))
    have h2 := congrFun hg₂ (Fin.natAdd m' (pt i))
    simp only [Function.comp_apply, Fin.append_right] at h1 h2
    change g.symm (g₁ (u₁ (pt i))) = g.symm (g₂ (u₂ (pt i)))
    rw [h1, h2]

end BasicProperties

section Uniqueness

private theorem nonempty_equiv_of_backAndForth
    {L : Language.{u₁, v₁}} [L.IsRelational]
    {M : Type w} [L.Structure M] [Countable M] [Nonempty M]
    {N : Type w'} [L.Structure N] [Countable N] [Nonempty N]
    (P : ∀ {k : ℕ}, (Fin k → M) → (Fin k → N) → Prop)
    (h0 : P Fin.elim0 Fin.elim0)
    (hP : ∀ {k : ℕ} {a : Fin k → M} {b : Fin k → N}, P a b →
      Function.Injective a ∧ Function.Injective b ∧
        ∀ {r : ℕ} (R : L.Relations r) (xs : Fin r → Fin k),
          Structure.RelMap R (b ∘ xs) ↔ Structure.RelMap R (a ∘ xs))
    (hforth : ∀ {k : ℕ} {a : Fin k → M} {b : Fin k → N}, P a b →
      ∀ m : M, m ∉ Set.range a → ∃ n : N, P (Fin.snoc a m) (Fin.snoc b n))
    (hback : ∀ {k : ℕ} {a : Fin k → M} {b : Fin k → N}, P a b →
      ∀ n : N, n ∉ Set.range b → ∃ m : M, P (Fin.snoc a m) (Fin.snoc b n)) :
    Nonempty (M ≃[L] N) := by
  classical
  obtain ⟨m₀⟩ := ‹Nonempty M›
  obtain ⟨n₀⟩ := ‹Nonempty N›
  obtain ⟨fM, hfM⟩ := exists_injective_nat M
  obtain ⟨fN, hfN⟩ := exists_injective_nat N
  have hexM : ∀ k : ℕ, ∃ m : M, (∃ m' : M, fM m' = k) → fM m = k := fun k => by
    by_cases h : ∃ m' : M, fM m' = k
    · rcases h with ⟨m', hm'⟩
      exact ⟨m', fun _ => hm'⟩
    · exact ⟨m₀, fun h' => False.elim (h h')⟩
  have hexN : ∀ k : ℕ, ∃ x : N, (∃ x' : N, fN x' = k) → fN x = k := fun k => by
    by_cases h : ∃ x' : N, fN x' = k
    · rcases h with ⟨x', hx'⟩
      exact ⟨x', fun _ => hx'⟩
    · exact ⟨n₀, fun h' => False.elim (h h')⟩
  let enumM : ℕ → M := fun k => (hexM k).choose
  let enumN : ℕ → N := fun k => (hexN k).choose
  have henumM : Function.Surjective enumM := fun m =>
    ⟨fM m, hfM ((hexM (fM m)).choose_spec ⟨m, rfl⟩)⟩
  have henumN : Function.Surjective enumN := fun x =>
    ⟨fN x, hfN ((hexN (fN x)).choose_spec ⟨x, rfl⟩)⟩
  let State := Σ k : ℕ, { p : (Fin k → M) × (Fin k → N) // P p.1 p.2 }
  let Extends (s t : State) : Prop :=
    ∃ hle : s.1 ≤ t.1,
      (∀ i : Fin s.1, t.2.val.1 (Fin.castLE hle i) = s.2.val.1 i) ∧
      (∀ i : Fin s.1, t.2.val.2 (Fin.castLE hle i) = s.2.val.2 i)
  have hExt_refl : ∀ s : State, Extends s s := fun _ => ⟨le_rfl, fun _ => rfl, fun _ => rfl⟩
  have hExt_trans : ∀ {s t u : State}, Extends s t → Extends t u → Extends s u := by
    rintro _ _ _ ⟨h₁, ha₁, hb₁⟩ ⟨h₂, ha₂, hb₂⟩
    exact ⟨h₁.trans h₂,
      fun i => (ha₂ (Fin.castLE h₁ i)).trans (ha₁ i),
      fun i => (hb₂ (Fin.castLE h₁ i)).trans (hb₁ i)⟩
  have hstepForth : ∀ (s : State) (m : M),
      ∃ t : State, m ∈ Set.range t.2.val.1 ∧ Extends s t := by
    intro ⟨k, ⟨⟨a, b⟩, hp⟩⟩ m
    by_cases hmem : m ∈ Set.range a
    · exact ⟨⟨k, ⟨⟨a, b⟩, hp⟩⟩, hmem, hExt_refl _⟩
    · obtain ⟨n, hp'⟩ := hforth hp m hmem
      refine ⟨⟨k + 1, ⟨⟨Fin.snoc a m, Fin.snoc b n⟩, hp'⟩⟩,
        ⟨Fin.last k, by simp⟩,
        ⟨Nat.le_succ k,
          fun i => by change Fin.snoc (α := fun _ => M) a m i.castSucc = a i; simp,
          fun i => by change Fin.snoc (α := fun _ => N) b n i.castSucc = b i; simp⟩⟩
  have hstepBack : ∀ (s : State) (x : N),
      ∃ t : State, x ∈ Set.range t.2.val.2 ∧ Extends s t := by
    intro ⟨k, ⟨⟨a, b⟩, hp⟩⟩ x
    by_cases hmem : x ∈ Set.range b
    · exact ⟨⟨k, ⟨⟨a, b⟩, hp⟩⟩, hmem, hExt_refl _⟩
    · obtain ⟨m, hp'⟩ := hback hp x hmem
      refine ⟨⟨k + 1, ⟨⟨Fin.snoc a m, Fin.snoc b x⟩, hp'⟩⟩,
        ⟨Fin.last k, by simp⟩,
        ⟨Nat.le_succ k,
          fun i => by change Fin.snoc (α := fun _ => M) a m i.castSucc = a i; simp,
          fun i => by change Fin.snoc (α := fun _ => N) b x i.castSucc = b i; simp⟩⟩
  let s0 : State := ⟨0, ⟨⟨Fin.elim0, Fin.elim0⟩, h0⟩⟩
  let step : ℕ → State → State := fun n s =>
    let s₁ := (hstepForth s (enumM n)).choose
    (hstepBack s₁ (enumN n)).choose
  let chain : ℕ → State := Nat.rec s0 step
  have hstep_ext : ∀ n s, Extends s (step n s) := fun n s =>
    hExt_trans (hstepForth s (enumM n)).choose_spec.2
      (hstepBack (hstepForth s (enumM n)).choose (enumN n)).choose_spec.2
  have hchain_ext : ∀ {p q : ℕ}, p ≤ q → Extends (chain p) (chain q) := by
    intro p q hpq
    induction hpq with
    | refl => exact hExt_refl (chain p)
    | @step q _ ih => exact hExt_trans ih (hstep_ext q (chain q))
  have hcovM : ∀ m : M, ∃ n : ℕ, m ∈ Set.range (chain n).2.val.1 := by
    intro m
    obtain ⟨n, rfl⟩ := henumM m
    let s₁ := (hstepForth (chain n) (enumM n)).choose
    obtain ⟨i, hi⟩ := (hstepForth (chain n) (enumM n)).choose_spec.1
    obtain ⟨hle, ha, _⟩ := (hstepBack s₁ (enumN n)).choose_spec.2
    exact ⟨n + 1, Fin.castLE hle i, (ha i).trans hi⟩
  have hcovN : ∀ x : N, ∃ n : ℕ, x ∈ Set.range (chain n).2.val.2 := by
    intro x
    obtain ⟨n, rfl⟩ := henumN x
    exact ⟨n + 1, (hstepBack (hstepForth (chain n) (enumM n)).choose (enumN n)).choose_spec.1⟩
  have hcoh_le : ∀ {p q : ℕ}, p ≤ q → ∀ (i : Fin (chain p).1) (j : Fin (chain q).1),
      (chain p).2.val.1 i = (chain q).2.val.1 j → (chain p).2.val.2 i = (chain q).2.val.2 j := by
    intro p q hpq i j hij
    obtain ⟨hle, ha, hb⟩ := hchain_ext hpq
    have hq_inj : Function.Injective (chain q).2.val.1 := (hP (chain q).2.property).1
    have hidx : Fin.castLE hle i = j := hq_inj ((ha i).trans hij)
    rw [← hb i, hidx]
  have hcoh : ∀ (p q : ℕ) (i : Fin (chain p).1) (j : Fin (chain q).1),
      (chain p).2.val.1 i = (chain q).2.val.1 j → (chain p).2.val.2 i = (chain q).2.val.2 j := by
    intro p q i j hij
    rcases le_total p q with hpq | hqp
    · exact hcoh_le hpq i j hij
    · exact (hcoh_le hqp j i hij.symm).symm
  have hcoh_inv_le : ∀ {p q : ℕ}, p ≤ q → ∀ (i : Fin (chain p).1) (j : Fin (chain q).1),
      (chain p).2.val.2 i = (chain q).2.val.2 j → (chain p).2.val.1 i = (chain q).2.val.1 j := by
    intro p q hpq i j hij
    obtain ⟨hle, ha, hb⟩ := hchain_ext hpq
    have hq_inj : Function.Injective (chain q).2.val.2 := (hP (chain q).2.property).2.1
    have hidx : Fin.castLE hle i = j := hq_inj ((hb i).trans hij)
    rw [← ha i, hidx]
  have hcoh_inv : ∀ (p q : ℕ) (i : Fin (chain p).1) (j : Fin (chain q).1),
      (chain p).2.val.2 i = (chain q).2.val.2 j → (chain p).2.val.1 i = (chain q).2.val.1 j := by
    intro p q i j hij
    rcases le_total p q with hpq | hqp
    · exact hcoh_inv_le hpq i j hij
    · exact (hcoh_inv_le hqp j i hij.symm).symm
  let toFun : M → N := fun m =>
    (chain (hcovM m).choose).2.val.2 (hcovM m).choose_spec.choose
  let invFun : N → M := fun x =>
    (chain (hcovN x).choose).2.val.1 (hcovN x).choose_spec.choose
  have htoFun_eq : ∀ (n : ℕ) (i : Fin (chain n).1),
      toFun ((chain n).2.val.1 i) = (chain n).2.val.2 i := by
    intro n i
    let m := (chain n).2.val.1 i
    exact hcoh (hcovM m).choose n (hcovM m).choose_spec.choose i
      (hcovM m).choose_spec.choose_spec
  have hinvFun_eq : ∀ (n : ℕ) (i : Fin (chain n).1),
      invFun ((chain n).2.val.2 i) = (chain n).2.val.1 i := by
    intro n i
    let x := (chain n).2.val.2 i
    exact hcoh_inv (hcovN x).choose n (hcovN x).choose_spec.choose i
      (hcovN x).choose_spec.choose_spec
  have hbound : ∀ {r : ℕ} (f : Fin r → ℕ), ∃ N₀ : ℕ, ∀ c : Fin r, f c ≤ N₀ := by
    intro r
    induction r with
    | zero => intro _; exact ⟨0, fun c => c.elim0⟩
    | succ r ih =>
      intro f
      obtain ⟨N₀, hN₀⟩ := ih (fun c => f c.castSucc)
      refine ⟨max N₀ (f (Fin.last r)), fun c => ?_⟩
      cases c using Fin.lastCases with
      | last => exact le_max_right _ _
      | cast i => exact (hN₀ i).trans (le_max_left _ _)
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := fun m => by
      obtain ⟨n, i, rfl⟩ := hcovM m
      rw [htoFun_eq, hinvFun_eq]
    right_inv := fun x => by
      obtain ⟨n, i, rfl⟩ := hcovN x
      rw [hinvFun_eq, htoFun_eq]
    map_fun' := fun f => isEmptyElim f
    map_rel' := fun {r} R xs => by
      obtain ⟨N₀, hN₀⟩ := hbound (fun c : Fin r => (hcovM (xs c)).choose)
      have hxs : ∀ c : Fin r, ∃ i : Fin (chain N₀).1, (chain N₀).2.val.1 i = xs c := by
        intro c
        obtain ⟨hle, ha, _⟩ := hchain_ext (hN₀ c)
        exact ⟨Fin.castLE hle (hcovM (xs c)).choose_spec.choose,
          (ha _).trans (hcovM (xs c)).choose_spec.choose_spec⟩
      let idx : Fin r → Fin (chain N₀).1 := fun c => (hxs c).choose
      have hxs_eq : (chain N₀).2.val.1 ∘ idx = xs := funext fun c => (hxs c).choose_spec
      have hto_eq : toFun ∘ xs = (chain N₀).2.val.2 ∘ idx := funext fun c => by
        change toFun (xs c) = (chain N₀).2.val.2 (idx c)
        rw [← (hxs c).choose_spec]
        exact htoFun_eq N₀ (idx c)
      rw [hto_eq, ← hxs_eq]
      exact (hP (chain N₀).2.property).2.2 R idx
  }⟩

private theorem snoc_injective {X : Type*} {k : ℕ} {a : Fin k → X} {m : X}
    (ha : Function.Injective a) (hm : m ∉ Set.range a) :
    Function.Injective (Fin.snoc a m) := by
  intro i j hij
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · rfl
  · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
    exact False.elim (hm ⟨_, hij.symm⟩)
  · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
    exact False.elim (hm ⟨_, hij⟩)
  · simp only [Fin.snoc_castSucc] at hij
    exact congrArg Fin.castSucc (ha hij)

/-- **Uniqueness of Generic Combinations ([BG20], Lemma 2.8).** Any two generic combinations of
$\omega$-categorical relational structures `M₁` and `M₂` are `(L₁.sum L₂)`-isomorphic. -/
theorem IsGenericCombination.nonempty_equiv
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    [L₁.IsRelational] [L₂.IsRelational]
    {M₁ : Type w₁} [L₁.Structure M₁] {M₂ : Type w₂} [L₂.Structure M₂]
    (hcat₁ : IsOmegaCategorical L₁ M₁) (hcat₂ : IsOmegaCategorical L₂ M₂)
    {M : Type w} [(L₁.sum L₂).Structure M] {N : Type w'} [(L₁.sum L₂).Structure N]
    (hM : IsGenericCombination L₁ L₂ M₁ M₂ M) (hN : IsGenericCombination L₁ L₂ M₁ M₂ N) :
    Nonempty (M ≃[L₁.sum L₂] N) := by
  have := hM.countable
  have := hN.countable
  have := hM.nonempty
  have := hN.nonempty
  obtain ⟨⟨eM₁⟩, ⟨eM₂⟩⟩ := hM.reduct_equivs hcat₁ hcat₂
  obtain ⟨⟨eN₁⟩, ⟨eN₂⟩⟩ := hN.reduct_equivs hcat₁ hcat₂
  let _ : L₁.Structure M := leftReduct L₁ L₂ M
  let _ : L₂.Structure M := rightReduct L₁ L₂ M
  let _ : L₁.Structure N := leftReduct L₁ L₂ N
  let _ : L₂.Structure N := rightReduct L₁ L₂ N
  let iso₁ : @Language.Equiv L₁ M N (leftReduct L₁ L₂ M) (leftReduct L₁ L₂ N) := eN₁.symm.comp eM₁
  let iso₂ : @Language.Equiv L₂ M N (rightReduct L₁ L₂ M) (rightReduct L₁ L₂ N) := eN₂.symm.comp eM₂
  let RelMatch {k : ℕ} (a : Fin k → M) (b : Fin k → N) : Prop :=
    Function.Injective a ∧ Function.Injective b ∧
      b ∈ @autOrbit L₁ N (leftReduct L₁ L₂ N) (Fin k) (iso₁ ∘ a) ∧
      b ∈ @autOrbit L₂ N (rightReduct L₁ L₂ N) (Fin k) (iso₂ ∘ a)
  have hrel_of_match : ∀ {k : ℕ} {a : Fin k → M} {b : Fin k → N}, RelMatch a b →
      ∀ {r : ℕ} (R : (L₁.sum L₂).Relations r) (xs : Fin r → Fin k),
        Structure.RelMap R (b ∘ xs) ↔ Structure.RelMap R (a ∘ xs) := by
    intro k a b ⟨_, _, ⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ r R xs
    rcases R with R₁ | R₂
    · rw [← hg₁]
      exact (g₁.comp iso₁).map_rel R₁ (a ∘ xs)
    · rw [← hg₂]
      exact (g₂.comp iso₂).map_rel R₂ (a ∘ xs)
  have h0 : RelMatch (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) :=
    ⟨fun i => i.elim0, fun i => i.elim0,
      ⟨@Language.Equiv.refl L₁ N (leftReduct L₁ L₂ N), funext fun i => i.elim0⟩,
      ⟨@Language.Equiv.refl L₂ N (rightReduct L₁ L₂ N), funext fun i => i.elim0⟩⟩
  have hforth : ∀ {k : ℕ} {a : Fin k → M} {b : Fin k → N}, RelMatch a b →
      ∀ m : M, m ∉ Set.range a → ∃ n' : N, RelMatch (Fin.snoc a m) (Fin.snoc b n') := by
    intro k a b hm m hmem
    rcases hm with ⟨ha_inj, hb_inj, ⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩
    have ha'_inj : Function.Injective (Fin.snoc a m) := snoc_injective ha_inj hmem
    have hb₁_inj : Function.Injective (Fin.snoc b (g₁ (iso₁ m))) := by
      have heq : Fin.snoc b (g₁ (iso₁ m)) = (g₁.comp iso₁) ∘ Fin.snoc a m := by
        ext j
        cases j using Fin.lastCases with
        | last => simp
        | cast i => simpa using (congrFun hg₁ i).symm
      rw [heq]
      exact (g₁.comp iso₁).injective.comp ha'_inj
    have hb₂_inj : Function.Injective (Fin.snoc b (g₂ (iso₂ m))) := by
      have heq : Fin.snoc b (g₂ (iso₂ m)) = (g₂.comp iso₂) ∘ Fin.snoc a m := by
        ext j
        cases j using Fin.lastCases with
        | last => simp
        | cast i => simpa using (congrFun hg₂ i).symm
      rw [heq]
      exact (g₂.comp iso₂).injective.comp ha'_inj
    obtain ⟨d, ⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩ :=
      hN.orbit_inter_nonempty (k + 1)
        (Fin.snoc b (g₁ (iso₁ m))) (Fin.snoc b (g₂ (iso₂ m))) hb₁_inj hb₂_inj
    let dInit : Fin k → N := d ∘ Fin.castSucc
    have hd_mem : dInit ∈
        @autOrbit L₁ N (leftReduct L₁ L₂ N) (Fin k) b ∩
          @autOrbit L₂ N (rightReduct L₁ L₂ N) (Fin k) b :=
      ⟨⟨h₁, funext fun i => by simpa [dInit] using congrFun hh₁ i.castSucc⟩,
       ⟨h₂, funext fun i => by simpa [dInit] using congrFun hh₂ i.castSucc⟩⟩
    rw [hN.orbit_inter_eq k b hb_inj] at hd_mem
    rcases hd_mem with ⟨h, hh⟩
    let n' : N := h.symm (d (Fin.last k))
    have hsnoc_eq : h.symm ∘ d = Fin.snoc b n' := by
      ext j
      cases j using Fin.lastCases with
      | last => simp [n']
      | cast i =>
        have hi := congrFun hh i
        simpa [dInit] using (congrArg h.symm hi).symm.trans (h.symm_apply_apply (b i))
    have hb'_inj : Function.Injective (Fin.snoc b n') := by
      rw [← hsnoc_eq, ← hh₁]
      exact h.symm.injective.comp (h₁.injective.comp hb₁_inj)
    have hm' : RelMatch (Fin.snoc a m) (Fin.snoc b n') := by
      refine ⟨ha'_inj, hb'_inj, ?_, ?_⟩
      · refine ⟨((equivLeftReduct h.symm).comp h₁).comp g₁, ?_⟩
        rw [← hsnoc_eq, ← hh₁]
        ext j
        cases j using Fin.lastCases with
        | last => simp
        | cast i =>
          have hi := congrFun hg₁ i
          simp only [Function.comp_apply, Fin.snoc_castSucc] at hi ⊢
          change h.symm (h₁ (g₁ (iso₁ (a i)))) = h.symm (h₁ (b i))
          rw [hi]
      · refine ⟨((equivRightReduct h.symm).comp h₂).comp g₂, ?_⟩
        rw [← hsnoc_eq, ← hh₂]
        ext j
        cases j using Fin.lastCases with
        | last => simp
        | cast i =>
          have hi := congrFun hg₂ i
          simp only [Function.comp_apply, Fin.snoc_castSucc] at hi ⊢
          change h.symm (h₂ (g₂ (iso₂ (a i)))) = h.symm (h₂ (b i))
          rw [hi]
    exact ⟨n', hm'⟩
  have hback : ∀ {k : ℕ} {a : Fin k → M} {b : Fin k → N}, RelMatch a b →
      ∀ n : N, n ∉ Set.range b → ∃ m' : M, RelMatch (Fin.snoc a m') (Fin.snoc b n) := by
    intro k a b hm n hmem
    rcases hm with ⟨ha_inj, hb_inj, ⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩
    have hb'_inj : Function.Injective (Fin.snoc b n) := snoc_injective hb_inj hmem
    have ha₁_inj : Function.Injective (Fin.snoc a (iso₁.symm (g₁.symm n))) := by
      have heq : Fin.snoc a (iso₁.symm (g₁.symm n)) =
          (iso₁.symm.comp g₁.symm) ∘ Fin.snoc b n := by
        ext j
        cases j using Fin.lastCases with
        | last => simp
        | cast i =>
          have hi := congrFun hg₁ i
          simp only [Function.comp_apply, Fin.snoc_castSucc, ← hi]
          exact (iso₁.symm_apply_apply (a i)).symm.trans
            (congrArg iso₁.symm (g₁.symm_apply_apply _).symm)
      rw [heq]
      exact (iso₁.symm.comp g₁.symm).injective.comp hb'_inj
    have ha₂_inj : Function.Injective (Fin.snoc a (iso₂.symm (g₂.symm n))) := by
      have heq : Fin.snoc a (iso₂.symm (g₂.symm n)) =
          (iso₂.symm.comp g₂.symm) ∘ Fin.snoc b n := by
        ext j
        cases j using Fin.lastCases with
        | last => simp
        | cast i =>
          have hi := congrFun hg₂ i
          simp only [Function.comp_apply, Fin.snoc_castSucc, ← hi]
          exact (iso₂.symm_apply_apply (a i)).symm.trans
            (congrArg iso₂.symm (g₂.symm_apply_apply _).symm)
      rw [heq]
      exact (iso₂.symm.comp g₂.symm).injective.comp hb'_inj
    obtain ⟨d, ⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩ :=
      hM.orbit_inter_nonempty (k + 1)
        (Fin.snoc a (iso₁.symm (g₁.symm n)))
        (Fin.snoc a (iso₂.symm (g₂.symm n))) ha₁_inj ha₂_inj
    let dInit : Fin k → M := d ∘ Fin.castSucc
    have hd_mem : dInit ∈
        @autOrbit L₁ M (leftReduct L₁ L₂ M) (Fin k) a ∩
          @autOrbit L₂ M (rightReduct L₁ L₂ M) (Fin k) a :=
      ⟨⟨h₁, funext fun i => by simpa [dInit] using congrFun hh₁ i.castSucc⟩,
       ⟨h₂, funext fun i => by simpa [dInit] using congrFun hh₂ i.castSucc⟩⟩
    rw [hM.orbit_inter_eq k a ha_inj] at hd_mem
    rcases hd_mem with ⟨h, hh⟩
    let m' : M := h.symm (d (Fin.last k))
    have hsnoc_eq : h.symm ∘ d = Fin.snoc a m' := by
      ext j
      cases j using Fin.lastCases with
      | last => simp [m']
      | cast i =>
        have hi := congrFun hh i
        simpa [dInit] using (congrArg h.symm hi).symm.trans (h.symm_apply_apply (a i))
    have ha'_inj : Function.Injective (Fin.snoc a m') := by
      rw [← hsnoc_eq, ← hh₁]
      exact h.symm.injective.comp (h₁.injective.comp ha₁_inj)
    have hm' : RelMatch (Fin.snoc a m') (Fin.snoc b n) := by
      refine ⟨ha'_inj, hb'_inj, ?_, ?_⟩
      · refine ⟨(((g₁.comp iso₁).comp h₁.symm).comp (equivLeftReduct h)).comp iso₁.symm, ?_⟩
        have hd_eq : h₁.symm ∘ ((equivLeftReduct h) ∘ Fin.snoc a m') =
            Fin.snoc a (iso₁.symm (g₁.symm n)) := by
          rw [← hsnoc_eq, ← hh₁]
          ext j
          change h₁.symm (h (h.symm (h₁ _))) = _
          rw [h.apply_symm_apply, h₁.symm_apply_apply]
        ext j
        have hj := congrFun hd_eq j
        cases j using Fin.lastCases with
        | last =>
          simp only [Function.comp_apply, Fin.snoc_last] at hj ⊢
          change g₁ (iso₁ (h₁.symm (h (iso₁.symm (iso₁ m'))))) = n
          rw [iso₁.symm_apply_apply]
          have hj' : h₁.symm (h m') = iso₁.symm (g₁.symm n) := hj
          rw [hj', iso₁.apply_symm_apply, g₁.apply_symm_apply]
        | cast i =>
          simp only [Function.comp_apply, Fin.snoc_castSucc] at hj ⊢
          change g₁ (iso₁ (h₁.symm (h (iso₁.symm (iso₁ (a i)))))) = b i
          rw [iso₁.symm_apply_apply]
          have hj' : h₁.symm (h (a i)) = a i := hj
          rw [hj']
          exact congrFun hg₁ i
      · refine ⟨(((g₂.comp iso₂).comp h₂.symm).comp (equivRightReduct h)).comp iso₂.symm, ?_⟩
        have hd_eq : h₂.symm ∘ ((equivRightReduct h) ∘ Fin.snoc a m') =
            Fin.snoc a (iso₂.symm (g₂.symm n)) := by
          rw [← hsnoc_eq, ← hh₂]
          ext j
          change h₂.symm (h (h.symm (h₂ _))) = _
          rw [h.apply_symm_apply, h₂.symm_apply_apply]
        ext j
        have hj := congrFun hd_eq j
        cases j using Fin.lastCases with
        | last =>
          simp only [Function.comp_apply, Fin.snoc_last] at hj ⊢
          change g₂ (iso₂ (h₂.symm (h (iso₂.symm (iso₂ m'))))) = n
          rw [iso₂.symm_apply_apply]
          have hj' : h₂.symm (h m') = iso₂.symm (g₂.symm n) := hj
          rw [hj', iso₂.apply_symm_apply, g₂.apply_symm_apply]
        | cast i =>
          simp only [Function.comp_apply, Fin.snoc_castSucc] at hj ⊢
          change g₂ (iso₂ (h₂.symm (h (iso₂.symm (iso₂ (a i)))))) = b i
          rw [iso₂.symm_apply_apply]
          have hj' : h₂.symm (h (a i)) = a i := hj
          rw [hj']
          exact congrFun hg₂ i
    exact ⟨m', hm'⟩
  exact nonempty_equiv_of_backAndForth (L := L₁.sum L₂) (fun {_} a b => RelMatch a b) h0
    (fun hm => ⟨hm.1, hm.2.1, hrel_of_match hm⟩) hforth hback

-- Non-vacuity check: the empty-signature structure on `ℕ` is a generic combination with itself.
example :
    @IsGenericCombination Language.empty Language.empty
      ℕ { funMap := fun f => isEmptyElim f, RelMap := fun r => isEmptyElim r }
      ℕ { funMap := fun f => isEmptyElim f, RelMap := fun r => isEmptyElim r }
      ℕ (@sumStructure Language.empty Language.empty ℕ
        { funMap := fun f => isEmptyElim f, RelMap := fun r => isEmptyElim r }
        { funMap := fun f => isEmptyElim f, RelMap := fun r => isEmptyElim r }) := by
  let _ : Language.empty.Structure ℕ :=
    { funMap := fun f => isEmptyElim f, RelMap := fun r => isEmptyElim r }
  let _ : (Language.empty.sum Language.empty).Structure ℕ := sumStructure ℕ
  refine ⟨inferInstance, inferInstance,
    Theory.model_iff_subset_completeTheory.mpr Set.Subset.rfl,
    Theory.model_iff_subset_completeTheory.mpr Set.Subset.rfl, ?_, ?_⟩
  · intro k a b ha hb
    classical
    let sA : Finset ℕ := Finset.univ.image a
    let sB : Finset ℕ := Finset.univ.image b
    let A : Set ℕ := (sA : Set ℕ)
    let B : Set ℕ := (sB : Set ℕ)
    have hmemA : ∀ x : A, ∃ i : Fin k, a i = x.val :=
      fun x => Finset.mem_image.mp x.property |>.imp fun _ h => h.2
    have hmemB : ∀ y : B, ∃ i : Fin k, b i = y.val :=
      fun y => Finset.mem_image.mp y.property |>.imp fun _ h => h.2
    let eFinFun : A → B :=
      fun x => ⟨b (hmemA x).choose, Finset.mem_image_of_mem b (Finset.mem_univ _)⟩
    let eFinInv : B → A :=
      fun y => ⟨a (hmemB y).choose, Finset.mem_image_of_mem a (Finset.mem_univ _)⟩
    let eFin : A ≃ B :=
      { toFun := eFinFun
        invFun := eFinInv
        left_inv := fun x => Subtype.ext <| by
          have h1 : (hmemB (eFinFun x)).choose = (hmemA x).choose :=
            hb (hmemB (eFinFun x)).choose_spec
          change a (hmemB (eFinFun x)).choose = x.val; rw [h1]; exact (hmemA x).choose_spec
        right_inv := fun y => Subtype.ext <| by
          have h1 : (hmemA (eFinInv y)).choose = (hmemB y).choose :=
            ha (hmemA (eFinInv y)).choose_spec
          change b (hmemA (eFinInv y)).choose = y.val; rw [h1]; exact (hmemB y).choose_spec }
    have : Infinite (Aᶜ : Set ℕ) := sA.finite_toSet.infinite_compl.to_subtype
    have : Infinite (Bᶜ : Set ℕ) := sB.finite_toSet.infinite_compl.to_subtype
    let eCompl : (Aᶜ : Set ℕ) ≃ (Bᶜ : Set ℕ) :=
      (Denumerable.ofEncodableOfInfinite _).eqv.trans
        (Denumerable.ofEncodableOfInfinite _).eqv.symm
    let σ : ℕ ≃ ℕ :=
      (_root_.Equiv.Set.sumCompl A).symm.trans
        ((_root_.Equiv.sumCongr eFin eCompl).trans (_root_.Equiv.Set.sumCompl B))
    refine ⟨b, ⟨{ toEquiv := σ, map_fun' := isEmptyElim, map_rel' := isEmptyElim }, ?_⟩,
      ⟨@Language.Equiv.refl Language.empty ℕ (rightReduct Language.empty Language.empty ℕ), rfl⟩⟩
    ext i
    have hai : a i ∈ A := Finset.mem_image_of_mem a (Finset.mem_univ i)
    change σ (a i) = b i
    dsimp [σ]
    rw [_root_.Equiv.Set.sumCompl_symm_apply_of_mem hai]
    change (eFin ⟨a i, hai⟩).val = b i
    exact congrArg b (ha (hmemA ⟨a i, hai⟩).choose_spec)
  · intro k a _
    ext x
    refine ⟨?_, fun ⟨g, hg⟩ => ⟨⟨equivLeftReduct g, hg⟩, ⟨equivRightReduct g, hg⟩⟩⟩
    rintro ⟨⟨g₁, rfl⟩, _⟩
    exact ⟨{ toEquiv := g₁.toEquiv
             map_fun' := fun f => isEmptyElim f
             map_rel' := fun R => by rcases R with r₁ | r₂ <;> exact isEmptyElim ‹_› }, rfl⟩

end Uniqueness

end PaperLib.ModelTheory
