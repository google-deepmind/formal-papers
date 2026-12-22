/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.FinitelyPresentedGroup

import PaperLib.GroupTheory.Presentation.Basic
import TauCeti.GroupTheory.PresentedGroup

/-!
# Relative Finite Presentations of Groups and Fibered Products

This module develops the foundational definitions, characterizations, and carrier constructions for
relative finite presentations and finite-kernel fibered products of groups:

1. **Unpointed relative finite presentability
   (`PresentedGroup.IsFinitelyPresentedOverPresentation`)**: a presentation `(X, R)` is finitely
   presented over `(Y, S)` if `PresentedGroup R` is isomorphic to
   `PresentedGroup ((FreeGroup.map Sum.inl '' S) ∪ B)` for some `m : ℕ` and finite
   `B : Set (FreeGroup (Y ⊕ Fin m))`. We establish reflexivity and transport across isomorphisms on
   the left.
2. **Pointed relative finite presentability (`MonoidHom.IsFinitelyPresentedOver` and
   `Subgroup.IsFinitelyPresentedOver`)**: a homomorphism `ι : H →* G` is finitely presented over
   `H` if there exist `m : ℕ` and `f : Fin m → G` such that
   `Monoid.Coprod.lift ι (FreeGroup.lift f) : Monoid.Coprod H (FreeGroup (Fin m)) →* G` is
   surjective with finitely normally generated kernel. We prove transport across domain and
   codomain isomorphisms, range characterization for injective homomorphisms, equivalence with
   pointed presentation extensions over any (equivalently some) presentation of `H`, and the
   forgetful implication to unpointed relative finite presentability.
3. **Fibered products (`Subgroup.fiberedProduct`, `Subgroup.fiberedProduct.diagHom`,
   `Subgroup.fiberedProduct.coordSubgroup`)**: for a normal subgroup `L : Subgroup H` and `t : ℕ`,
   the $t$-fold fibered product of `H` over `H ⧸ L`, its diagonal homomorphism `diagHom L t`, and
   its normal coordinate subgroups `coordSubgroup L t i`.

## Main definitions

* `PresentedGroup.IsFinitelyPresentedOverPresentation`: unpointed relative finite presentability
  of a group presentation `(X, R)` over `(Y, S)`.
* `MonoidHom.IsFinitelyPresentedOver`, `Subgroup.IsFinitelyPresentedOver`: pointed relative finite
  presentability of a group homomorphism `ι : H →* G` and of a subgroup `H : Subgroup G`.
* `Subgroup.fiberedProduct`: the $t$-fold fibered product of `H` over `H ⧸ L` as a subgroup of
  `Fin t → H`.
* `Subgroup.fiberedProduct.diagHom`: the diagonal homomorphism `H →* Subgroup.fiberedProduct L t`.
* `Subgroup.fiberedProduct.coordSubgroup`: the $i$-th normal coordinate subgroup of
  `Subgroup.fiberedProduct L t`.

## Main results

* `PresentedGroup.IsFinitelyPresentedOverPresentation.refl`,
  `PresentedGroup.IsFinitelyPresentedOverPresentation.of_mulEquiv_left`: reflexivity and left
  isomorphism invariance for unpointed relative finite presentations.
* `MonoidHom.isFinitelyPresentedOver_of_surjective_of_isFinitelyNormallyGenerated_ker`,
  `MonoidHom.isFinitelyPresentedOver_id`, `Subgroup.isFinitelyPresentedOver_top`,
  `MonoidHom.isFinitelyPresentedOver_of_mulEquiv`,
  `MonoidHom.IsFinitelyPresentedOver.comp_mulEquiv_right`,
  `MonoidHom.IsFinitelyPresentedOver.comp_mulEquiv_left`,
  `MonoidHom.isFinitelyPresentedOver_iff_range`,
  `Subgroup.IsFinitelyPresentedOver.map_equiv`: functoriality, kernel criteria, and range
  characterizations for pointed relative finite presentability.
* `MonoidHom.isFinitelyPresentedOver_iff_of_presentation`,
  `MonoidHom.isFinitelyPresentedOver_iff_forall_presentation`,
  `MonoidHom.isFinitelyPresentedOver_iff_exists_presentation`,
  `MonoidHom.IsFinitelyPresentedOver.to_isFinitelyPresentedOverPresentation`: equivalence between
  the coproduct and presentation-extension definitions of pointed relative finite presentability and
  the forgetful implication to unpointed relative presentability.
* `Subgroup.mem_fiberedProduct_iff_quotient`, `Subgroup.fiberedProduct.diagHom_injective`,
  `Subgroup.fiberedProduct.coordSubgroup_normal`: quotient characterization, diagonal injectivity
  for `0 < t`, and normality of coordinate subgroups.

## References

* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Classics in Mathematics,
  Springer-Verlag, Berlin, 2001, `doi:10.1007/978-3-642-61896-3`.
* D. J. S. Robinson, *A Course in the Theory of Groups*, Graduate Texts in Mathematics **80**,
  Springer-Verlag, New York, 1982, `doi:10.1007/978-1-4684-0128-8`.
* D. V. Osin, *Relatively hyperbolic groups: intrinsic geometry, algebraic properties, and
  algorithmic problems*, Mem. Amer. Math. Soc. **179** (2006), no. 843, `doi:10.1090/memo/0843`.
* Filipp D. Denissov, *Finite normal subgroups of strongly verbally closed groups*,
  arXiv:2301.02752 (2023) (source licensed under CC BY 4.0).

## Tags

group theory, group presentation, relative presentation, finitely presented group, fibered product
-/

public section

universe u v w

/-! ### 1. Unpointed Relative Finite Presentability of Presentations -/

namespace PresentedGroup

/-- A presentation `(X, R)` is **finitely presented over** `(Y, S)` (in the unpointed sense) if
`PresentedGroup R` is isomorphic to the presented group obtained from `(Y, S)` by adjoining
finitely many new generators `Fin m` and finitely many new relators `B`. -/
def IsFinitelyPresentedOverPresentation {X : Type u} {Y : Type v}
    (R : Set (FreeGroup X)) (S : Set (FreeGroup Y)) : Prop :=
  ∃ (m : ℕ) (B : Set (FreeGroup (Y ⊕ Fin m))), B.Finite ∧
    Nonempty (PresentedGroup R ≃* PresentedGroup ((FreeGroup.map Sum.inl '' S) ∪ B))

/-- Definitional unfolding of `PresentedGroup.IsFinitelyPresentedOverPresentation`. -/
theorem isFinitelyPresentedOverPresentation_def {X : Type u} {Y : Type v}
    (R : Set (FreeGroup X)) (S : Set (FreeGroup Y)) :
    IsFinitelyPresentedOverPresentation R S =
      (∃ (m : ℕ) (B : Set (FreeGroup (Y ⊕ Fin m))), B.Finite ∧
        Nonempty (PresentedGroup R ≃* PresentedGroup ((FreeGroup.map Sum.inl '' S) ∪ B))) := by
  rw [IsFinitelyPresentedOverPresentation]

/-- Logical equivalence unfolding `PresentedGroup.IsFinitelyPresentedOverPresentation`. -/
theorem isFinitelyPresentedOverPresentation_iff {X : Type u} {Y : Type v}
    {R : Set (FreeGroup X)} {S : Set (FreeGroup Y)} :
    IsFinitelyPresentedOverPresentation R S ↔
      ∃ (m : ℕ) (B : Set (FreeGroup (Y ⊕ Fin m))), B.Finite ∧
        Nonempty (PresentedGroup R ≃* PresentedGroup ((FreeGroup.map Sum.inl '' S) ∪ B)) := by
  rw [IsFinitelyPresentedOverPresentation]

/-- Every presentation is finitely presented over itself (adjoining `0` generators and `∅`
relators). -/
theorem IsFinitelyPresentedOverPresentation.refl {X : Type u} (R : Set (FreeGroup X)) :
    IsFinitelyPresentedOverPresentation R R := by
  refine ⟨0, ∅, Set.finite_empty, ?_⟩
  let e : X ≃ X ⊕ Fin 0 := (Equiv.sumEmpty X (Fin 0)).symm
  have hmap : (FreeGroup.map (Sum.inl : X → X ⊕ Fin 0) '' R) ∪ ∅ =
      FreeGroup.freeGroupCongr e '' R := by
    rw [Set.union_empty]
    have hEq : FreeGroup.map (Sum.inl : X → X ⊕ Fin 0) =
        (FreeGroup.freeGroupCongr e).toMonoidHom :=
      FreeGroup.ext_hom _ _ fun x ↦ by simp [e]
    rw [hEq]; rfl
  exact ⟨(equivPresentedGroup R e).trans
    (equivOfNormalClosureEq (congrArg Subgroup.normalClosure hmap.symm))⟩

/-- Transport of `PresentedGroup.IsFinitelyPresentedOverPresentation` along an isomorphism on the
left presentation. -/
theorem IsFinitelyPresentedOverPresentation.of_mulEquiv_left {X : Type u} {X' : Type w}
    {Y : Type v} {R : Set (FreeGroup X)} {R' : Set (FreeGroup X')} {S : Set (FreeGroup Y)}
    (h : IsFinitelyPresentedOverPresentation R S)
    (e : PresentedGroup R ≃* PresentedGroup R') :
    IsFinitelyPresentedOverPresentation R' S := by
  obtain ⟨m, B, hBfin, ⟨eG⟩⟩ := h
  exact ⟨m, B, hBfin, ⟨e.symm.trans eG⟩⟩

end PresentedGroup

/-! ### 2. Pointed / Relative Finite Presentability of Homomorphisms and Subgroups -/

namespace MonoidHom

/-- A group homomorphism `ι : H →* G` is **finitely presented over** `H` if `G` is generated over
`ι(H)` by finitely many elements `f : Fin m → G` such that the induced surjection
`Monoid.Coprod.lift ι (FreeGroup.lift f) : Monoid.Coprod H (FreeGroup (Fin m)) →* G` has finitely
normally generated kernel. -/
def IsFinitelyPresentedOver {H : Type u} {G : Type v} [Group H] [Group G] (ι : H →* G) : Prop :=
  ∃ (m : ℕ) (f : Fin m → G),
    let φ : Monoid.Coprod H (FreeGroup (Fin m)) →* G :=
      Monoid.Coprod.lift ι (FreeGroup.lift f)
    Function.Surjective φ ∧ Subgroup.IsFinitelyNormallyGenerated φ.ker

/-- Definitional unfolding of `MonoidHom.IsFinitelyPresentedOver`. -/
theorem isFinitelyPresentedOver_def {H : Type u} {G : Type v} [Group H] [Group G]
    (ι : H →* G) :
    ι.IsFinitelyPresentedOver =
      (∃ (m : ℕ) (f : Fin m → G),
        let φ : Monoid.Coprod H (FreeGroup (Fin m)) →* G :=
          Monoid.Coprod.lift ι (FreeGroup.lift f)
        Function.Surjective φ ∧ Subgroup.IsFinitelyNormallyGenerated φ.ker) := by
  rw [IsFinitelyPresentedOver]

/-- Logical equivalence unfolding `MonoidHom.IsFinitelyPresentedOver`. -/
theorem isFinitelyPresentedOver_iff {H : Type u} {G : Type v} [Group H] [Group G]
    {ι : H →* G} :
    ι.IsFinitelyPresentedOver ↔
      ∃ (m : ℕ) (f : Fin m → G),
        let φ : Monoid.Coprod H (FreeGroup (Fin m)) →* G :=
          Monoid.Coprod.lift ι (FreeGroup.lift f)
        Function.Surjective φ ∧ Subgroup.IsFinitelyNormallyGenerated φ.ker := by
  rw [IsFinitelyPresentedOver]

end MonoidHom

namespace Subgroup

/-- A subgroup `H : Subgroup G` is **finitely presented over** (equivalently, `G` is finitely
presented over `H`) if its inclusion `H.subtype : H →* G` satisfies
`MonoidHom.IsFinitelyPresentedOver`. -/
def IsFinitelyPresentedOver {G : Type u} [Group G] (H : Subgroup G) : Prop :=
  H.subtype.IsFinitelyPresentedOver

/-- Definitional unfolding of `Subgroup.IsFinitelyPresentedOver`. -/
theorem isFinitelyPresentedOver_def {G : Type u} [Group G] (H : Subgroup G) :
    H.IsFinitelyPresentedOver = H.subtype.IsFinitelyPresentedOver := by
  rw [IsFinitelyPresentedOver]

/-- Logical equivalence unfolding `Subgroup.IsFinitelyPresentedOver`. -/
@[simp, grind =]
theorem isFinitelyPresentedOver_iff {G : Type u} [Group G] {H : Subgroup G} :
    H.IsFinitelyPresentedOver ↔ H.subtype.IsFinitelyPresentedOver := by
  rw [IsFinitelyPresentedOver]

end Subgroup

section PointedBasicAPI

/-- Any surjective homomorphism with finitely normally generated kernel is finitely presented over
its domain (with `0` extra generators). -/
theorem MonoidHom.isFinitelyPresentedOver_of_surjective_of_isFinitelyNormallyGenerated_ker
    {H : Type u} {G : Type v} [Group H] [Group G]
    {ι : H →* G} (hsurj : Function.Surjective ι)
    (hker : ι.ker.IsFinitelyNormallyGenerated) : ι.IsFinitelyPresentedOver := by
  have hinl_surj : Function.Surjective
      (Monoid.Coprod.inl : H →* Monoid.Coprod H (FreeGroup (Fin 0))) := by
    intro w
    refine ⟨Monoid.Coprod.fst w, ?_⟩
    induction w using Monoid.Coprod.induction_on with
    | inl h => simp
    | inr u => simp [Subsingleton.elim u 1]
    | mul u v hu hv => simp [hu, hv]
  refine ⟨0, Fin.elim0, ?_, ?_⟩
  · intro g
    obtain ⟨h, rfl⟩ := hsurj g
    exact ⟨Monoid.Coprod.inl h, by simp⟩
  · have heq : (Monoid.Coprod.lift ι (FreeGroup.lift (Fin.elim0 : Fin 0 → G))).ker =
        ι.ker.map (Monoid.Coprod.inl : H →* Monoid.Coprod H (FreeGroup (Fin 0))) := by
      ext w
      obtain ⟨h, rfl⟩ := hinl_surj w
      simp only [MonoidHom.mem_ker, Monoid.Coprod.lift_apply_inl, Subgroup.mem_map]
      exact ⟨fun hh ↦ ⟨h, hh, rfl⟩,
        fun ⟨h', hh', he⟩ ↦ Monoid.Coprod.inl_injective he ▸ hh'⟩
    rw [heq]
    exact hker.map hinl_surj

/-- The identity homomorphism is finitely presented over its domain. -/
theorem MonoidHom.isFinitelyPresentedOver_id (H : Type u) [Group H] :
    (MonoidHom.id H).IsFinitelyPresentedOver :=
  isFinitelyPresentedOver_of_surjective_of_isFinitelyNormallyGenerated_ker Function.surjective_id
    (by rw [MonoidHom.ker_id]; exact Subgroup.IsFinitelyNormallyGenerated.bot)

/-- The whole group `⊤ : Subgroup G` is finitely presented over itself. -/
theorem Subgroup.isFinitelyPresentedOver_top (G : Type u) [Group G] :
    (⊤ : Subgroup G).IsFinitelyPresentedOver := by
  rw [Subgroup.isFinitelyPresentedOver_iff]
  exact MonoidHom.isFinitelyPresentedOver_of_surjective_of_isFinitelyNormallyGenerated_ker
    (fun g ↦ ⟨⟨g, trivial⟩, rfl⟩)
    (by
      rw [(MonoidHom.ker_eq_bot_iff _).mpr (Subgroup.subtype_injective ⊤)]
      exact Subgroup.IsFinitelyNormallyGenerated.bot)

variable {H : Type u} {G : Type v} {H' : Type w} {G' : Type*}
  [Group H] [Group G] [Group H'] [Group G']

/-- Every multiplicative isomorphism `e : H ≃* G` is finitely presented over `H`. -/
theorem MonoidHom.isFinitelyPresentedOver_of_mulEquiv (e : H ≃* G) :
    e.toMonoidHom.IsFinitelyPresentedOver :=
  isFinitelyPresentedOver_of_surjective_of_isFinitelyNormallyGenerated_ker e.surjective
    (by
      rw [(MonoidHom.ker_eq_bot_iff _).mpr e.injective]
      exact Subgroup.IsFinitelyNormallyGenerated.bot)

/-- Precomposing a relatively finitely presented homomorphism with an isomorphism on the domain
preserves `MonoidHom.IsFinitelyPresentedOver`. -/
theorem MonoidHom.IsFinitelyPresentedOver.comp_mulEquiv_right {ι : H →* G}
    (hι : ι.IsFinitelyPresentedOver) (e : H' ≃* H) :
    (ι.comp e.toMonoidHom).IsFinitelyPresentedOver := by
  obtain ⟨m, f, hsurj, hker⟩ := hι
  let E : Monoid.Coprod H' (FreeGroup (Fin m)) ≃* Monoid.Coprod H (FreeGroup (Fin m)) :=
    MulEquiv.coprodCongr e (MulEquiv.refl _)
  have hcomp : Monoid.Coprod.lift (ι.comp e.toMonoidHom) (FreeGroup.lift f) =
      (Monoid.Coprod.lift ι (FreeGroup.lift f)).comp E.toMonoidHom :=
    Monoid.Coprod.hom_ext (MonoidHom.ext fun _ ↦ by simp [E])
      (FreeGroup.ext_hom _ _ fun _ ↦ by simp [E])
  refine ⟨m, f, ?_, ?_⟩
  · rw [hcomp]
    exact hsurj.comp E.surjective
  · have hker_eq : (Monoid.Coprod.lift (ι.comp e.toMonoidHom) (FreeGroup.lift f)).ker =
        (Monoid.Coprod.lift ι (FreeGroup.lift f)).ker.map E.symm.toMonoidHom := by
      rw [hcomp]
      ext w
      simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.mem_map]
      exact ⟨fun hw ↦ ⟨E w, hw, E.symm_apply_apply w⟩, fun ⟨u, hu, heu⟩ ↦ by
        simpa [← heu] using hu⟩
    rw [hker_eq]
    exact hker.map E.symm.surjective

/-- Postcomposing a relatively finitely presented homomorphism with an isomorphism on the codomain
preserves `MonoidHom.IsFinitelyPresentedOver`. -/
theorem MonoidHom.IsFinitelyPresentedOver.comp_mulEquiv_left {ι : H →* G}
    (hι : ι.IsFinitelyPresentedOver) (e : G ≃* G') :
    (e.toMonoidHom.comp ι).IsFinitelyPresentedOver := by
  obtain ⟨m, f, hsurj, hker⟩ := hι
  have hcomp : Monoid.Coprod.lift (e.toMonoidHom.comp ι) (FreeGroup.lift (e ∘ f)) =
      e.toMonoidHom.comp (Monoid.Coprod.lift ι (FreeGroup.lift f)) :=
    Monoid.Coprod.hom_ext (MonoidHom.ext fun _ ↦ by simp)
      (FreeGroup.ext_hom _ _ fun _ ↦ by simp)
  refine ⟨m, e ∘ f, ?_, ?_⟩
  · rw [hcomp]
    exact e.surjective.comp hsurj
  · have hker_eq : (e.toMonoidHom.comp (Monoid.Coprod.lift ι (FreeGroup.lift f))).ker =
        (Monoid.Coprod.lift ι (FreeGroup.lift f)).ker := by
      ext w; simp [MonoidHom.mem_ker]
    rw [hcomp, hker_eq]
    exact hker

/-- For an injective homomorphism `ι : H →* G`, `ι` is finitely presented over `H` if and only if
its range `ι.range : Subgroup G` is finitely presented over. -/
theorem MonoidHom.isFinitelyPresentedOver_iff_range {ι : H →* G}
    (hι : Function.Injective ι) :
    ι.IsFinitelyPresentedOver ↔ ι.range.IsFinitelyPresentedOver := by
  let e : H ≃* ι.range := MonoidHom.ofInjective hι
  have hcomp : ι.range.subtype.comp e.toMonoidHom = ι := by ext; rfl
  have hcomp' : ι.comp e.symm.toMonoidHom = ι.range.subtype := by
    ext ⟨_, h, rfl⟩
    change ι (e.symm (e h)) = ι h
    rw [e.symm_apply_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [Subgroup.isFinitelyPresentedOver_iff, ← hcomp']
    exact h.comp_mulEquiv_right e.symm
  · rw [← hcomp]
    exact (Subgroup.isFinitelyPresentedOver_iff.mp h).comp_mulEquiv_right e

/-- Transport of `Subgroup.IsFinitelyPresentedOver` across an isomorphism `e : G ≃* G'`. -/
theorem Subgroup.IsFinitelyPresentedOver.map_equiv {K : Subgroup G}
    (hK : K.IsFinitelyPresentedOver) (e : G ≃* G') :
    (K.map e.toMonoidHom).IsFinitelyPresentedOver := by
  have hcomp : (K.map e.toMonoidHom).subtype.comp (MulEquiv.subgroupMap e K).toMonoidHom =
      e.toMonoidHom.comp K.subtype := by ext; rfl
  have h1 : (e.toMonoidHom.comp K.subtype).IsFinitelyPresentedOver :=
    (Subgroup.isFinitelyPresentedOver_iff.mp hK).comp_mulEquiv_left e
  rw [← hcomp] at h1
  have h2 := h1.comp_mulEquiv_right (MulEquiv.subgroupMap e K).symm
  have h3 : ((K.map e.toMonoidHom).subtype.comp (MulEquiv.subgroupMap e K).toMonoidHom).comp
      (MulEquiv.subgroupMap e K).symm.toMonoidHom = (K.map e.toMonoidHom).subtype := by
    ext x
    change ((MulEquiv.subgroupMap e K ((MulEquiv.subgroupMap e K).symm x) : _) : G') = x
    rw [(MulEquiv.subgroupMap e K).apply_symm_apply]
  rw [h3] at h2
  exact Subgroup.isFinitelyPresentedOver_iff.mpr h2

end PointedBasicAPI

/-! ### 3. Equivalence Between Pointed Coproduct and Presentation Extensions -/

section PresentationEquivalence

variable {H : Type u} {G : Type v} [Group H] [Group G]

/-- Canonical isomorphism from `PresentedGroup (FreeGroup.map Sum.inl '' S)` to
`Monoid.Coprod H (FreeGroup (Fin m))` induced by `eH : PresentedGroup S ≃* H`. -/
private def coprodOfPresentationEquiv {Y : Type w} {S : Set (FreeGroup Y)}
    (eH : PresentedGroup S ≃* H) (m : ℕ) :
    PresentedGroup (FreeGroup.map (Sum.inl : Y → Y ⊕ Fin m) '' S) ≃*
      Monoid.Coprod H (FreeGroup (Fin m)) :=
  (PresentedGroup.equivCoprodFreeGroup S (Equiv.refl (Y ⊕ Fin m))).trans
    (MulEquiv.coprodCongr eH (MulEquiv.refl _))

/-- Canonical surjection `FreeGroup (Y ⊕ Fin m) →* Monoid.Coprod H (FreeGroup (Fin m))` associated
to a presentation `eH : PresentedGroup S ≃* H`. -/
private def coprodOfPresentationHom {Y : Type w} {S : Set (FreeGroup Y)}
    (eH : PresentedGroup S ≃* H) (m : ℕ) :
    FreeGroup (Y ⊕ Fin m) →* Monoid.Coprod H (FreeGroup (Fin m)) :=
  (coprodOfPresentationEquiv eH m).toMonoidHom.comp (PresentedGroup.mk _)

private lemma coprodOfPresentationHom_comp_inl {Y : Type w} {S : Set (FreeGroup Y)}
    (eH : PresentedGroup S ≃* H) (m : ℕ) :
    (coprodOfPresentationHom eH m).comp (FreeGroup.map Sum.inl) =
      (Monoid.Coprod.inl : H →* Monoid.Coprod H (FreeGroup (Fin m))).comp
        (eH.toMonoidHom.comp (PresentedGroup.mk S)) :=
  FreeGroup.ext_hom _ _ fun y ↦ by
    change (eH.coprodCongr (MulEquiv.refl _))
        (PresentedGroup.equivCoprodFreeGroup S (Equiv.refl (Y ⊕ Fin m))
          (PresentedGroup.of (Sum.inl y))) =
      Monoid.Coprod.inl (eH (PresentedGroup.of y))
    rw [PresentedGroup.equivCoprodFreeGroup_of]
    simp

private lemma coprodOfPresentationHom_comp_inr {Y : Type w} {S : Set (FreeGroup Y)}
    (eH : PresentedGroup S ≃* H) (m : ℕ) :
    (coprodOfPresentationHom eH m).comp (FreeGroup.map Sum.inr) =
      (Monoid.Coprod.inr : FreeGroup (Fin m) →* Monoid.Coprod H (FreeGroup (Fin m))) :=
  FreeGroup.ext_hom _ _ fun i ↦ by
    change (eH.coprodCongr (MulEquiv.refl _))
        (PresentedGroup.equivCoprodFreeGroup S (Equiv.refl (Y ⊕ Fin m))
          (PresentedGroup.of (Sum.inr i))) =
      Monoid.Coprod.inr (FreeGroup.of i)
    rw [PresentedGroup.equivCoprodFreeGroup_of]
    simp

private lemma coprodOfPresentationHom_surjective {Y : Type w} {S : Set (FreeGroup Y)}
    (eH : PresentedGroup S ≃* H) (m : ℕ) :
    Function.Surjective (coprodOfPresentationHom eH m) :=
  (coprodOfPresentationEquiv eH m).surjective.comp (PresentedGroup.mk_surjective _)

private lemma coprodOfPresentationHom_ker {Y : Type w} {S : Set (FreeGroup Y)}
    (eH : PresentedGroup S ≃* H) (m : ℕ) :
    (coprodOfPresentationHom eH m).ker = Subgroup.normalClosure (FreeGroup.map Sum.inl '' S) := by
  ext w
  simp [coprodOfPresentationHom, PresentedGroup.mk_eq_one_iff]

/-- Pointed presentation extension characterization of `MonoidHom.IsFinitelyPresentedOver` for a
fixed presentation `eH : PresentedGroup S ≃* H`. -/
theorem MonoidHom.isFinitelyPresentedOver_iff_of_presentation {ι : H →* G}
    {Y : Type w} {S : Set (FreeGroup Y)} (eH : PresentedGroup S ≃* H) :
    ι.IsFinitelyPresentedOver ↔
      ∃ (m : ℕ) (B : Set (FreeGroup (Y ⊕ Fin m))), B.Finite ∧
        ∃ eG : PresentedGroup ((FreeGroup.map Sum.inl '' S) ∪ B) ≃* G,
          ∀ w : FreeGroup Y,
            eG (PresentedGroup.mk _ (FreeGroup.map Sum.inl w)) =
              ι (eH (PresentedGroup.mk S w)) := by
  constructor
  · rintro ⟨m, f, hsurj, B₀, hB₀fin, hB₀⟩
    let φ : Monoid.Coprod H (FreeGroup (Fin m)) →* G := Monoid.Coprod.lift ι (FreeGroup.lift f)
    let ψ := coprodOfPresentationHom eH m
    have hψ_surj : Function.Surjective ψ := coprodOfPresentationHom_surjective eH m
    choose liftB hliftB using fun b : B₀ ↦ hψ_surj b.val
    let B : Set (FreeGroup (Y ⊕ Fin m)) := Set.range liftB
    have : Finite B₀ := hB₀fin.to_subtype
    have hBfin : B.Finite := Set.finite_range liftB
    have hψB : ψ '' B = B₀ := by
      ext x
      simp only [B, Set.mem_image, Set.mem_range, exists_exists_eq_and]
      exact ⟨fun ⟨b, hb⟩ ↦ hb ▸ (hliftB b).symm ▸ b.property, fun hx ↦ ⟨⟨x, hx⟩, hliftB ⟨x, hx⟩⟩⟩
    have hker : (φ.comp ψ).ker =
        Subgroup.normalClosure ((FreeGroup.map Sum.inl '' S) ∪ B) := by
      rw [← MonoidHom.comap_ker, ← hB₀, ← hψB,
        ← Subgroup.map_normalClosure B ψ hψ_surj, Subgroup.comap_map_eq,
        coprodOfPresentationHom_ker eH m, Subgroup.normalClosure_union, sup_comm]
    let eQ : PresentedGroup ((FreeGroup.map Sum.inl '' S) ∪ B) ≃*
        (FreeGroup (Y ⊕ Fin m) ⧸ (φ.comp ψ).ker) :=
      QuotientGroup.quotientMulEquivOfEq hker.symm
    let eG : PresentedGroup ((FreeGroup.map Sum.inl '' S) ∪ B) ≃* G :=
      eQ.trans (QuotientGroup.quotientKerEquivOfSurjective (φ.comp ψ) (hsurj.comp hψ_surj))
    refine ⟨m, B, hBfin, eG, fun w ↦ ?_⟩
    change (φ.comp ψ) (FreeGroup.map Sum.inl w) = ι (eH (PresentedGroup.mk S w))
    rw [MonoidHom.comp_apply,
      show ψ (FreeGroup.map Sum.inl w) = Monoid.Coprod.inl (eH (PresentedGroup.mk S w)) from
        DFunLike.congr_fun (coprodOfPresentationHom_comp_inl eH m) w]
    simp [φ]
  · rintro ⟨m, B, hBfin, eG, heG⟩
    let T : Set (FreeGroup (Y ⊕ Fin m)) := (FreeGroup.map Sum.inl '' S) ∪ B
    let f : Fin m → G := fun i ↦ eG (PresentedGroup.of (Sum.inr i))
    let φ : Monoid.Coprod H (FreeGroup (Fin m)) →* G := Monoid.Coprod.lift ι (FreeGroup.lift f)
    let ψ := coprodOfPresentationHom eH m
    have hψ_surj : Function.Surjective ψ := coprodOfPresentationHom_surjective eH m
    have hcomp : φ.comp ψ = eG.toMonoidHom.comp (PresentedGroup.mk T) := by
      refine FreeGroup.ext_hom _ _ (Sum.rec (fun y ↦ ?_) (fun i ↦ ?_))
      · have hy := (heG (FreeGroup.of y)).symm
        calc (φ.comp ψ) (FreeGroup.of (Sum.inl y))
            = φ (Monoid.Coprod.inl (eH (PresentedGroup.of y))) := by
              rw [MonoidHom.comp_apply]
              exact congrArg φ (DFunLike.congr_fun (coprodOfPresentationHom_comp_inl eH m)
                (FreeGroup.of y))
          _ = ι (eH (PresentedGroup.of y)) := by simp [φ]
          _ = eG (PresentedGroup.of (Sum.inl y)) := hy
      · change (φ.comp (ψ.comp (FreeGroup.map Sum.inr))) (FreeGroup.of i) =
          eG (PresentedGroup.of (Sum.inr i))
        rw [coprodOfPresentationHom_comp_inr]
        simp [φ, f]
    have hsurj : Function.Surjective φ := by
      intro g
      obtain ⟨q, rfl⟩ := eG.surjective g
      obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective T q
      exact ⟨ψ w, DFunLike.congr_fun hcomp w⟩
    have hker_comp : (φ.comp ψ).ker = Subgroup.normalClosure T := by
      rw [hcomp]
      ext w
      simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        EmbeddingLike.map_eq_one_iff]
      exact PresentedGroup.mk_eq_one_iff
    have hker : φ.ker = Subgroup.normalClosure (ψ '' B) := by
      have hmap : ((φ.comp ψ).ker).map ψ = φ.ker := by
        rw [← MonoidHom.comap_ker]
        exact Subgroup.map_comap_eq_self_of_surjective hψ_surj φ.ker
      rw [← hmap, hker_comp, Subgroup.map_normalClosure T ψ hψ_surj, Set.image_union]
      have hS_img : ψ '' (FreeGroup.map Sum.inl '' S) ⊆ {1} := by
        rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        rw [Set.mem_singleton_iff]
        change (ψ.comp (FreeGroup.map Sum.inl)) s = 1
        rw [coprodOfPresentationHom_comp_inl, MonoidHom.comp_apply, MonoidHom.comp_apply,
          PresentedGroup.one_of_mem hs, map_one, map_one]
      rw [Subgroup.normalClosure_union]
      have hbot : Subgroup.normalClosure (ψ '' (FreeGroup.map Sum.inl '' S)) = ⊥ :=
        le_bot_iff.mp (Subgroup.normalClosure_le_normal fun x hx ↦
          Subgroup.mem_bot.mpr (Set.mem_singleton_iff.mp (hS_img hx)))
      rw [hbot, bot_sup_eq]
    exact ⟨m, f, hsurj, ψ '' B, hBfin.image ψ, hker.symm⟩

/-- **Pointed Presentation Extension Characterization (universal form)**: `ι : H →* G` is finitely
presented over `H` if and only if for *every* presentation `eH : PresentedGroup S ≃* H` with
`Y : Type max u w`, `G` admits a presentation extending `(Y, S)` by finitely many generators
`Fin m` and finitely many relators `B` whose canonical map on `Y` agrees with `ι ∘ eH`. See
`MonoidHom.isFinitelyPresentedOver_iff_of_presentation` for the fixed-presentation form in an
arbitrary universe `w`. -/
theorem MonoidHom.isFinitelyPresentedOver_iff_forall_presentation {ι : H →* G} :
    ι.IsFinitelyPresentedOver ↔
      ∀ (Y : Type max u w) (S : Set (FreeGroup Y)) (eH : PresentedGroup S ≃* H),
        ∃ (m : ℕ) (B : Set (FreeGroup (Y ⊕ Fin m))), B.Finite ∧
          ∃ eG : PresentedGroup ((FreeGroup.map Sum.inl '' S) ∪ B) ≃* G,
            ∀ w : FreeGroup Y,
              eG (PresentedGroup.mk _ (FreeGroup.map Sum.inl w)) =
                ι (eH (PresentedGroup.mk S w)) := by
  refine ⟨fun h Y S eH ↦ (MonoidHom.isFinitelyPresentedOver_iff_of_presentation eH).mp h,
    fun h ↦ ?_⟩
  let e : H ≃* ULift.{w} H := MulEquiv.ulift.symm
  let Y : Type max u w := ULift.{w} H
  let S : Set (FreeGroup Y) := Group.mulTableRelators Y
  let eH : PresentedGroup S ≃* H := (Group.presentedGroupMulTableEquiv Y).trans e.symm
  exact (MonoidHom.isFinitelyPresentedOver_iff_of_presentation eH).mpr (h Y S eH)

/-- **Pointed Presentation Extension Characterization (existential form)**: `ι : H →* G` is
finitely presented over `H` if and only if there exists *some* presentation
`eH : PresentedGroup S ≃* H` that extends to `G` by finitely many generators and relators
compatibly with `ι`. -/
theorem MonoidHom.isFinitelyPresentedOver_iff_exists_presentation {ι : H →* G} :
    ι.IsFinitelyPresentedOver ↔
      ∃ (Y : Type u) (S : Set (FreeGroup Y)) (eH : PresentedGroup S ≃* H)
        (m : ℕ) (B : Set (FreeGroup (Y ⊕ Fin m))), B.Finite ∧
          ∃ eG : PresentedGroup ((FreeGroup.map Sum.inl '' S) ∪ B) ≃* G,
            ∀ w : FreeGroup Y,
              eG (PresentedGroup.mk _ (FreeGroup.map Sum.inl w)) =
                ι (eH (PresentedGroup.mk S w)) := by
  constructor
  · intro h
    let S : Set (FreeGroup H) := Group.mulTableRelators H
    let eH : PresentedGroup S ≃* H := Group.presentedGroupMulTableEquiv H
    obtain ⟨m, B, hBfin, eG, heG⟩ :=
      (MonoidHom.isFinitelyPresentedOver_iff_of_presentation eH).mp h
    exact ⟨H, S, eH, m, B, hBfin, eG, heG⟩
  · rintro ⟨Y, S, eH, m, B, hBfin, eG, heG⟩
    exact (MonoidHom.isFinitelyPresentedOver_iff_of_presentation eH).mpr ⟨m, B, hBfin, eG, heG⟩

/-- Pointed relative finite presentability `ι.IsFinitelyPresentedOver` implies unpointed relative
finite presentability `PresentedGroup.IsFinitelyPresentedOverPresentation R S` for any
presentations of `G` and `H`. -/
theorem MonoidHom.IsFinitelyPresentedOver.to_isFinitelyPresentedOverPresentation {ι : H →* G}
    (hι : ι.IsFinitelyPresentedOver) {X : Type*} {Y : Type*}
    {R : Set (FreeGroup X)} {S : Set (FreeGroup Y)}
    (eG : PresentedGroup R ≃* G) (eH : PresentedGroup S ≃* H) :
    PresentedGroup.IsFinitelyPresentedOverPresentation R S := by
  obtain ⟨m, B, hBfin, eG', _⟩ :=
    (MonoidHom.isFinitelyPresentedOver_iff_of_presentation eH).mp hι
  exact ⟨m, B, hBfin, ⟨eG.trans eG'.symm⟩⟩

end PresentationEquivalence

/-! ### 4. Fibered Products and Diagonal Embeddings -/

namespace Subgroup

section FiberedProduct

variable {H : Type u} [Group H]

/-- The $t$-fold **fibered product** of `H` over `H ⧸ L` for a normal subgroup `L : Subgroup H`:
the subgroup of `Fin t → H` consisting of tuples `f` whose pairwise ratios `f i * (f j)⁻¹` lie in
`L`. -/
def fiberedProduct (L : Subgroup H) [L.Normal] (t : ℕ) : Subgroup (Fin t → H) where
  carrier := { f : Fin t → H | ∀ i j : Fin t, f i * (f j)⁻¹ ∈ L }
  one_mem' _ _ := by simp
  mul_mem' {a b} ha hb i j := by
    change a i * b i * (a j * b j)⁻¹ ∈ L
    have h1 : a i * b i * (a j * b j)⁻¹ =
        (a i * (a j)⁻¹) * (a j * (b i * (b j)⁻¹) * (a j)⁻¹) := by
      simp [mul_assoc]
    rw [h1]
    exact L.mul_mem (ha i j) (Subgroup.Normal.conj_mem _ (hb i j) (a j))
  inv_mem' {a} ha i j := by
    change (a i)⁻¹ * ((a j)⁻¹)⁻¹ ∈ L
    have h1 : (a i)⁻¹ * ((a j)⁻¹)⁻¹ = (a i)⁻¹ * ((a i * (a j)⁻¹)⁻¹) * a i := by
      simp [mul_assoc]
    rw [h1]
    exact Subgroup.Normal.conj_mem' inferInstance _ (L.inv_mem (ha i j)) (a i)

/-- Definitional unfolding of `Subgroup.fiberedProduct`. -/
theorem fiberedProduct_def (L : Subgroup H) [L.Normal] (t : ℕ) :
    (fiberedProduct L t : Set (Fin t → H)) =
      { f : Fin t → H | ∀ i j : Fin t, f i * (f j)⁻¹ ∈ L } := by
  rw [fiberedProduct]; rfl

/-- Membership characterization for `Subgroup.fiberedProduct`. -/
@[simp, grind =]
theorem mem_fiberedProduct_iff (L : Subgroup H) [L.Normal] (t : ℕ) {f : Fin t → H} :
    f ∈ fiberedProduct L t ↔ ∀ i j : Fin t, f i * (f j)⁻¹ ∈ L := by
  rw [fiberedProduct]; exact Iff.rfl

/-- Equivalently, `f ∈ fiberedProduct L t` iff all coordinates of `f` have the same image in
`H ⧸ L`. -/
theorem mem_fiberedProduct_iff_quotient (L : Subgroup H) [L.Normal] (t : ℕ) {f : Fin t → H} :
    f ∈ fiberedProduct L t ↔
      ∀ i j : Fin t, QuotientGroup.mk' L (f i) = QuotientGroup.mk' L (f j) := by
  simp only [mem_fiberedProduct_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]

namespace fiberedProduct

/-- The diagonal embedding `H →* fiberedProduct L t` sending `h ↦ fun _ ↦ h`. -/
def diagHom (L : Subgroup H) [L.Normal] (t : ℕ) : H →* fiberedProduct L t where
  toFun h := ⟨fun _ ↦ h, fun _ _ ↦ by simp⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `Subgroup.fiberedProduct.diagHom` at any coordinate. -/
@[simp, grind =]
theorem diagHom_apply (L : Subgroup H) [L.Normal] (t : ℕ) (h : H) (i : Fin t) :
    (diagHom L t h : Fin t → H) i = h := by
  rw [diagHom]; rfl

/-- For `0 < t`, the diagonal homomorphism `diagHom L t : H →* fiberedProduct L t` is injective. -/
theorem diagHom_injective (L : Subgroup H) [L.Normal] {t : ℕ} (ht : 0 < t) :
    Function.Injective (diagHom L t) := fun h₁ h₂ heq ↦ by
  have h := congrFun (congrArg Subtype.val heq) ⟨0, ht⟩
  simpa using h

/-- The `i`-th coordinate subgroup `L_i ≤ fiberedProduct L t`, consisting of tuples supported at
coordinate `i` with value in `L`. -/
def coordSubgroup (L : Subgroup H) [L.Normal] (t : ℕ) (i : Fin t) :
    Subgroup (fiberedProduct L t) where
  carrier := { f : fiberedProduct L t | (f : Fin t → H) i ∈ L ∧ ∀ j, j ≠ i → (f : Fin t → H) j = 1 }
  one_mem' := ⟨L.one_mem, fun _ _ ↦ rfl⟩
  mul_mem' {a b} ha hb :=
    ⟨L.mul_mem ha.1 hb.1, fun j hj ↦ by
      change (a : Fin t → H) j * (b : Fin t → H) j = 1
      rw [ha.2 j hj, hb.2 j hj, mul_one]⟩
  inv_mem' {a} ha :=
    ⟨L.inv_mem ha.1, fun j hj ↦ by
      change ((a : Fin t → H) j)⁻¹ = 1
      rw [ha.2 j hj, inv_one]⟩

/-- Membership characterization for `Subgroup.fiberedProduct.coordSubgroup`. -/
@[simp, grind =]
theorem mem_coordSubgroup_iff (L : Subgroup H) [L.Normal] (t : ℕ) (i : Fin t)
    {f : fiberedProduct L t} :
    f ∈ coordSubgroup L t i ↔
      (f : Fin t → H) i ∈ L ∧ ∀ j, j ≠ i → (f : Fin t → H) j = 1 := by
  rw [coordSubgroup]; exact Iff.rfl

/-- Each coordinate subgroup `coordSubgroup L t i` is normal in `fiberedProduct L t`. -/
instance coordSubgroup_normal (L : Subgroup H) [L.Normal] (t : ℕ) (i : Fin t) :
    (coordSubgroup L t i).Normal := ⟨fun f hf g ↦ by
  rw [mem_coordSubgroup_iff] at hf ⊢
  refine ⟨Subgroup.Normal.conj_mem _ hf.1 ((g : Fin t → H) i), fun j hj ↦ ?_⟩
  change (g : Fin t → H) j * (f : Fin t → H) j * ((g : Fin t → H) j)⁻¹ = 1
  rw [hf.2 j hj, mul_one, mul_inv_cancel]⟩

end fiberedProduct

end FiberedProduct

end Subgroup

end
