module

public import PaperLib.CategoryTheory.Logic.ClassifierAlgebra
public import PaperLib.CategoryTheory.Logic.ElementaryTopos

import Mathlib.CategoryTheory.ExtremalEpi

/-!
# Exactness of Elementary Topoi and Power-Object Functor Calculus

This module derives colimit-free exactness properties for categories with finite limits and power
objects (and hence for all Lawvere–Tierney elementary topoi), together with the predicate,
image, and quantifier adjunction calculus on `CategoryTheory.PowerObject`:

- **Exactness without colimits**: pullback stability of epimorphisms
  (`CategoryTheory.epi_pullback_snd_of_epi_of_hasPowerObjects`), impredicative
  strong-epimorphism–monomorphism factorizations and images
  (`CategoryTheory.hasStrongEpiMonoFactorisations_of_hasPowerObjects`,
  `CategoryTheory.hasImagesOfHasPowerObjects`), coequalizers of kernel pairs
  (`CategoryTheory.hasCoequalizer_of_isKernelPair_of_hasPowerObjects`), and regularity
  (`CategoryTheory.regularOfHasPowerObjects`, `CategoryTheory.regularOfIsElementaryTopos`,
  `CategoryTheory.isRegularEpiCategory_of_hasPowerObjects`).
- **Power-object predicate calculus and quantifier adjunctions**: predicate membership
  `CategoryTheory.PowerObject.memPred`, natural predicate transposition
  `CategoryTheory.PowerObject.predEquiv`, internal conjunction `PowerObject.conjHom`,
  implication `PowerObject.impHom`, truth `PowerObject.topHom`, and order predicate
  `PowerObject.lePred`, inverse image `PowerObject.invImage`, existential direct image
  `PowerObject.existsImage`, universal image `PowerObject.forallImage`, adjoint laws
  `∃_f ⊣ P(f) ⊣ ∀_f`, the sharp inverse/direct image membership laws, and closed quantifiers
  `PowerObject.existsMor` and `PowerObject.forallMor`.

## Main declarations

- `CategoryTheory.forall_prod_fst_factors_iff`, `CategoryTheory.forall_prod_snd_factors_iff`
- `CategoryTheory.epi_pullback_snd_of_epi_of_hasPowerObjects`,
  `CategoryTheory.epi_pullback_fst_of_epi_of_hasPowerObjects`
- `CategoryTheory.strongEpiMonoFactorisationOfHasPowerObjects`,
  `CategoryTheory.hasStrongEpiMonoFactorisations_of_hasPowerObjects`,
  `CategoryTheory.hasImagesOfHasPowerObjects`,
  `CategoryTheory.hasCoequalizer_of_isKernelPair_of_hasPowerObjects`,
  `CategoryTheory.regularOfHasPowerObjects`,
  `CategoryTheory.isRegularEpiCategory_of_hasPowerObjects`,
  `CategoryTheory.hasImagesOfIsElementaryTopos`,
  `CategoryTheory.regularOfIsElementaryTopos`
- `CategoryTheory.PowerObject.memPred`, `CategoryTheory.PowerObject.predTranspose`,
  `CategoryTheory.PowerObject.predEquiv`, `CategoryTheory.PowerObject.conjHom`,
  `CategoryTheory.PowerObject.impHom`, `CategoryTheory.PowerObject.topHom`,
  `CategoryTheory.PowerObject.leRel`, `CategoryTheory.PowerObject.lePred`,
  `CategoryTheory.PowerObject.prod_lift_lePred_eq_trueConst_iff`
- `CategoryTheory.PowerObject.invImage`, `CategoryTheory.PowerObject.existsImage`,
  `CategoryTheory.PowerObject.forallImage`,
  `CategoryTheory.PowerObject.relEquiv_invImage`,
  `CategoryTheory.PowerObject.relEquiv_existsImage`,
  `CategoryTheory.PowerObject.relEquiv_forallImage`,
  `CategoryTheory.PowerObject.existsImage_le_iff`,
  `CategoryTheory.PowerObject.le_forallImage_iff`,
  `CategoryTheory.PowerObject.memPred_invImage`,
  `CategoryTheory.PowerObject.predEquiv_memPred_le_existsImage`,
  `CategoryTheory.PowerObject.predEquiv_memPred_existsImage_of_mono`,
  `CategoryTheory.PowerObject.existsMor`, `CategoryTheory.PowerObject.forallMor`

## References

* Michael J. Lambert, *A Topos-Theoretic Semantics of Intuitionistic Modal Logic with an
  Application to the Logic of Branching Spacetime*, arXiv:2410.13078 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Category Limits

/-! ### 1. Exactness of Elementary Topoi and Categories with Power Objects -/

section ToposExactness

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

omit [HasFiniteLimits C] in
private lemma mk_factors_iff_exists {U X W : C} (m : U ⟶ X) [Mono m] (g : W ⟶ X) :
    (Subobject.mk m).Factors g ↔ ∃ k : W ⟶ U, k ≫ m = g := Iff.rfl

private lemma forall_obj_eq_equalizer [HasPowerObjects C] {X Y : C} (f : X ⟶ Y)
    (Q : Subobject X) :
    (Subobject.forall f).obj Q =
      Subobject.mk (equalizer.ι ((PowerObject.of X).fiberTranspose f)
        ((PowerObject.of X).transpose (Q.arrow ≫ graphHom f))) := by
  let P : PowerObject X := PowerObject.of X
  let fib := P.fiberTranspose f
  let t := P.transpose (Q.arrow ≫ graphHom f)
  refine le_antisymm ?_ ?_
  · have hpb : (Subobject.pullback f).obj ((Subobject.forall f).obj Q) ≤ Q :=
      Subobject.pullback_forall_le f Q
    let S := (Subobject.forall f).obj Q
    have hS_comm : (Subobject.pullback (Limits.prod.map (𝟙 X) S.arrow)).obj
        (Subobject.mk (graphHom f)) =
        (Subobject.pullback (Limits.prod.map (𝟙 X) S.arrow)).obj
          (Subobject.mk (Q.arrow ≫ graphHom f)) := by
      let S' := (Subobject.pullback f).obj S
      have hsq_S : IsPullback S'.arrow (Subobject.pullbackπ f S) f S.arrow :=
        (Subobject.isPullback f S).flip
      let i := Limits.prod.lift S'.arrow (Subobject.pullbackπ f S)
      have hi_pb : IsPullback i S'.arrow (Limits.prod.map (𝟙 X) S.arrow) (graphHom f) := by
        refine IsPullback.of_isLimit' ⟨by apply Limits.prod.hom_ext <;> simp [i, hsq_S.w]⟩ ?_
        refine PullbackCone.IsLimit.mk _
          (fun c ↦ hsq_S.lift c.snd (c.fst ≫ Limits.prod.snd) (by
            have hc2 : (c.fst ≫ Limits.prod.snd) ≫ S.arrow = c.snd ≫ f := by
              simpa using c.condition =≫ Limits.prod.snd
            exact hc2.symm))
          (fun c ↦ by
            have hc1 : c.fst ≫ Limits.prod.fst = c.snd := by
              simpa using c.condition =≫ Limits.prod.fst
            apply Limits.prod.hom_ext
            · simp [i, hsq_S.lift_fst, hc1]
            · simp [i, hsq_S.lift_snd])
          (fun c ↦ hsq_S.lift_fst _ _ _)
          (fun c m hm1 hm2 ↦ by
            have hm1_snd : m ≫ Subobject.pullbackπ f S = c.fst ≫ Limits.prod.snd := by
              simpa [i] using hm1 =≫ Limits.prod.snd
            exact hsq_S.hom_ext (hm2.trans (hsq_S.lift_fst _ _ _).symm)
              (hm1_snd.trans (hsq_S.lift_snd _ _ _).symm))
      have hmono_i : Mono i := ⟨fun {W} u v huv ↦ by
        have h1 : u ≫ S'.arrow = v ≫ S'.arrow := by
          simpa [i, assoc] using huv =≫ Limits.prod.fst
        exact (cancel_mono S'.arrow).mp h1⟩
      have hpb_left : (Subobject.pullback (Limits.prod.map (𝟙 X) S.arrow)).obj
          (Subobject.mk (graphHom f)) = Subobject.mk i :=
        Subobject.pullback_obj_mk hi_pb.flip
      refine le_antisymm ?_ ((Subobject.pullback _).monotone
        (Subobject.mk_le_mk_of_comm Q.arrow rfl))
      rw [hpb_left]
      refine Subobject.le_of_factors ?_
      rw [pullback_factors_iff, mk_factors_iff_exists]
      refine ⟨(Subobject.underlyingIso i).hom ≫ Subobject.ofLE S' Q hpb, ?_⟩
      have h1 : (Subobject.underlyingIso i).hom ≫ i = (Subobject.mk i).arrow :=
        Subobject.underlyingIso_hom_comp_eq_mk i
      rw [← h1]
      apply Limits.prod.hom_ext
      · simp [i]
      · simp [i, ← hsq_S.w]
    have hEq : S.arrow ≫ fib = S.arrow ≫ t := by
      apply (P.relEquiv (S : C)).injective
      rw [P.relEquiv_comp, P.relEquiv_comp, P.relEquiv_fiberTranspose, P.relEquiv_transpose]
      exact hS_comm
    exact Subobject.le_of_comm (equalizer.lift S.arrow hEq ≫ (Subobject.underlyingIso _).inv)
      (by rw [assoc, Subobject.underlyingIso_arrow, equalizer.lift_ι])
  · rw [Subobject.le_forall_iff]
    let E := Subobject.mk (equalizer.ι fib t)
    have hEq : E.arrow ≫ fib = E.arrow ≫ t := by
      have h1 := Subobject.underlyingIso_hom_comp_eq_mk (equalizer.ι fib t)
      calc E.arrow ≫ fib
        _ = ((Subobject.underlyingIso (equalizer.ι fib t)).hom ≫ equalizer.ι fib t) ≫ fib := by
          rw [h1]
        _ = (Subobject.underlyingIso _).hom ≫ (equalizer.ι fib t ≫ fib) := assoc _ _ _
        _ = (Subobject.underlyingIso _).hom ≫ (equalizer.ι fib t ≫ t) := by
          rw [equalizer.condition]
        _ = ((Subobject.underlyingIso _).hom ≫ equalizer.ι fib t) ≫ t := (assoc _ _ _).symm
        _ = E.arrow ≫ t := by rw [h1]
    have hrel := congrArg (P.relEquiv (E : C)) hEq
    rw [P.relEquiv_comp, P.relEquiv_comp, P.relEquiv_fiberTranspose, P.relEquiv_transpose] at hrel
    let E' := (Subobject.pullback f).obj E
    have hsq_E : IsPullback E'.arrow (Subobject.pullbackπ f E) f E.arrow :=
      (Subobject.isPullback f E).flip
    let i := Limits.prod.lift E'.arrow (Subobject.pullbackπ f E)
    have hi_pb : IsPullback i E'.arrow (Limits.prod.map (𝟙 X) E.arrow) (graphHom f) := by
      refine IsPullback.of_isLimit' ⟨by apply Limits.prod.hom_ext <;> simp [i, hsq_E.w]⟩ ?_
      refine PullbackCone.IsLimit.mk _
        (fun c ↦ hsq_E.lift c.snd (c.fst ≫ Limits.prod.snd) (by
          have hc2 : (c.fst ≫ Limits.prod.snd) ≫ E.arrow = c.snd ≫ f := by
            simpa using c.condition =≫ Limits.prod.snd
          exact hc2.symm))
        (fun c ↦ by
          have hc1 : c.fst ≫ Limits.prod.fst = c.snd := by
            simpa using c.condition =≫ Limits.prod.fst
          apply Limits.prod.hom_ext
          · simp [i, hsq_E.lift_fst, hc1]
          · simp [i, hsq_E.lift_snd])
        (fun c ↦ hsq_E.lift_fst _ _ _)
        (fun c m hm1 hm2 ↦ by
          have hm1_snd : m ≫ Subobject.pullbackπ f E = c.fst ≫ Limits.prod.snd := by
            simpa [i] using hm1 =≫ Limits.prod.snd
          exact hsq_E.hom_ext (hm2.trans (hsq_E.lift_fst _ _ _).symm)
            (hm1_snd.trans (hsq_E.lift_snd _ _ _).symm))
    have hmono_i : Mono i := ⟨fun {W} u v huv ↦ by
      have h1 : u ≫ E'.arrow = v ≫ E'.arrow := by
        simpa [i, assoc] using huv =≫ Limits.prod.fst
      exact (cancel_mono E'.arrow).mp h1⟩
    have hpb_left : (Subobject.pullback (Limits.prod.map (𝟙 X) E.arrow)).obj
        (Subobject.mk (graphHom f)) = Subobject.mk i :=
      Subobject.pullback_obj_mk hi_pb.flip
    have hle_pb : Subobject.mk i ≤ (Subobject.pullback (Limits.prod.map (𝟙 X) E.arrow)).obj
        (Subobject.mk (Q.arrow ≫ graphHom f)) := by
      rw [← hpb_left, hrel]
    have hfac := Subobject.factors_of_le _ hle_pb (Subobject.mk_factors_self i)
    rw [pullback_factors_iff, mk_factors_iff_exists] at hfac
    obtain ⟨k, hk⟩ := hfac
    exact Subobject.le_of_comm k (by simpa [i, assoc] using hk =≫ Limits.prod.fst)

/-- **Projection Quantification Criterion (First Projection)**: in a category with finite limits and
power objects, a morphism `h : W ⟶ B` factors through `((Subobject.forall Limits.prod.fst).obj Φ)`
if and only if `Limits.prod.map h (𝟙 A) : W ⨯ A ⟶ B ⨯ A` factors through `Φ`. -/
theorem forall_prod_fst_factors_iff [HasPowerObjects C] {B A W : C}
    (Φ : Subobject (Limits.prod B A)) (h : W ⟶ B) :
    ((Subobject.forall (Limits.prod.fst : Limits.prod B A ⟶ B)).obj Φ).Factors h ↔
      Φ.Factors (Limits.prod.map h (𝟙 A)) := by
  let P : PowerObject (Limits.prod B A) := PowerObject.of (Limits.prod B A)
  let fib := P.fiberTranspose (Limits.prod.fst : Limits.prod B A ⟶ B)
  let t := P.transpose (Φ.arrow ≫ graphHom Limits.prod.fst)
  have heq_sub := forall_obj_eq_equalizer (Limits.prod.fst : Limits.prod B A ⟶ B) Φ
  have hfac_iff : ((Subobject.forall Limits.prod.fst).obj Φ).Factors h ↔ h ≫ fib = h ≫ t := by
    rw [heq_sub]
    exact equalizerSubobject_factors_iff _ _ _
  rw [hfac_iff, ← (P.relEquiv W).apply_eq_iff_eq, P.relEquiv_comp, P.relEquiv_comp,
    P.relEquiv_fiberTranspose, P.relEquiv_transpose]
  let i : Limits.prod W A ⟶ Limits.prod (Limits.prod B A) W :=
    Limits.prod.lift (Limits.prod.map h (𝟙 A)) Limits.prod.fst
  have hi_pb : IsPullback i (Limits.prod.map h (𝟙 A))
      (Limits.prod.map (𝟙 (Limits.prod B A)) h) (graphHom Limits.prod.fst) := by
    refine IsPullback.of_isLimit' ⟨by apply Limits.prod.hom_ext <;> simp [i]⟩ ?_
    refine PullbackCone.IsLimit.mk _
      (fun c ↦ Limits.prod.lift (c.fst ≫ Limits.prod.snd) (c.snd ≫ Limits.prod.snd))
      (fun c ↦ by
        have h1 : c.fst ≫ Limits.prod.fst = c.snd := by
          simpa using c.condition =≫ Limits.prod.fst
        have h2 : c.fst ≫ Limits.prod.snd ≫ h = c.snd ≫ Limits.prod.fst := by
          simpa using c.condition =≫ Limits.prod.snd
        apply Limits.prod.hom_ext
        · dsimp [i]
          rw [assoc, Limits.prod.lift_fst, h1]
          apply Limits.prod.hom_ext <;> simp [h2]
        · dsimp [i]
          simp)
      (fun c ↦ by
        have h2 : c.fst ≫ Limits.prod.snd ≫ h = c.snd ≫ Limits.prod.fst := by
          simpa using c.condition =≫ Limits.prod.snd
        apply Limits.prod.hom_ext <;> simp [h2])
      (fun c m hm1 hm2 ↦ by
        apply Limits.prod.hom_ext
        · simpa [i] using hm1 =≫ Limits.prod.snd
        · simpa using hm2 =≫ Limits.prod.snd)
  have hmono_i : Mono i := ⟨fun {Z} u v huv ↦ Limits.prod.hom_ext
    (by simpa [i, assoc] using huv =≫ Limits.prod.snd)
    (by simpa [i, assoc] using (huv =≫ Limits.prod.fst) =≫ Limits.prod.snd)⟩
  have hpb_left : (Subobject.pullback (Limits.prod.map (𝟙 (Limits.prod B A)) h)).obj
      (Subobject.mk (graphHom Limits.prod.fst)) = Subobject.mk i :=
    Subobject.pullback_obj_mk hi_pb.flip
  have hle_rhs : (Subobject.pullback (Limits.prod.map (𝟙 (Limits.prod B A)) h)).obj
      (Subobject.mk (Φ.arrow ≫ graphHom Limits.prod.fst)) ≤ Subobject.mk i := by
    rw [← hpb_left]
    exact (Subobject.pullback _).monotone (Subobject.mk_le_mk_of_comm Φ.arrow rfl)
  rw [hpb_left]
  constructor
  · intro heq
    have hle : Subobject.mk i ≤
        (Subobject.pullback (Limits.prod.map (𝟙 (Limits.prod B A)) h)).obj
          (Subobject.mk (Φ.arrow ≫ graphHom Limits.prod.fst)) := heq.le
    have hfac := Subobject.factors_of_le _ hle (Subobject.mk_factors_self i)
    rw [pullback_factors_iff, mk_factors_iff_exists] at hfac
    obtain ⟨k, hk⟩ := hfac
    rw [← Subobject.mk_arrow Φ, mk_factors_iff_exists]
    refine ⟨k, ?_⟩
    simpa [i, assoc] using hk =≫ Limits.prod.fst
  · intro hfac
    rw [← Subobject.mk_arrow Φ, mk_factors_iff_exists] at hfac
    obtain ⟨k, hk⟩ := hfac
    refine le_antisymm ?_ hle_rhs
    refine Subobject.le_of_factors ?_
    rw [pullback_factors_iff, mk_factors_iff_exists]
    refine ⟨(Subobject.underlyingIso i).hom ≫ k, ?_⟩
    have h1 : (Subobject.underlyingIso i).hom ≫ i = (Subobject.mk i).arrow :=
      Subobject.underlyingIso_hom_comp_eq_mk i
    rw [← h1]
    apply Limits.prod.hom_ext
    · simp [i, hk]
    · simp only [assoc, graphHom_snd, Limits.prod.map_snd]
      rw [← assoc k Φ.arrow, hk]
      simp [i]

/-- **Projection Quantification Criterion (Second Projection)**: symmetric version of
`forall_prod_fst_factors_iff` for `Limits.prod.snd : Limits.prod B A ⟶ A`. -/
theorem forall_prod_snd_factors_iff [HasPowerObjects C] {B A W : C}
    (Φ : Subobject (Limits.prod B A)) (h : W ⟶ A) :
    ((Subobject.forall (Limits.prod.snd : Limits.prod B A ⟶ A)).obj Φ).Factors h ↔
      Φ.Factors (Limits.prod.map (𝟙 B) h) := by
  let swap : Limits.prod B A ≅ Limits.prod A B := Limits.prod.braiding B A
  have hcomp_snd : (Limits.prod.snd : Limits.prod B A ⟶ A) = swap.hom ≫ Limits.prod.fst := by
    simp [swap]
  have hcomp_fst : (Limits.prod.fst : Limits.prod A B ⟶ A) = swap.inv ≫ Limits.prod.snd := by
    simp [swap]
  let Ψ : Subobject (Limits.prod A B) := (Subobject.pullback swap.inv).obj Φ
  have hΦ : Φ = (Subobject.pullback swap.hom).obj Ψ := by
    change Φ = (Subobject.pullback swap.hom).obj ((Subobject.pullback swap.inv).obj Φ)
    rw [← Subobject.pullback_comp, swap.hom_inv_id, Subobject.pullback_id]
  have hforall_eq : (Subobject.forall (Limits.prod.snd : Limits.prod B A ⟶ A)).obj Φ =
      (Subobject.forall Limits.prod.fst).obj Ψ := by
    refine le_antisymm ?_ ?_
    · rw [Subobject.le_forall_iff, hcomp_fst, Subobject.pullback_comp]
      exact (Subobject.pullback swap.inv).monotone (Subobject.pullback_forall_le Limits.prod.snd Φ)
    · rw [Subobject.le_forall_iff, hcomp_snd, Subobject.pullback_comp, hΦ]
      exact (Subobject.pullback swap.hom).monotone (Subobject.pullback_forall_le Limits.prod.fst Ψ)
  rw [hforall_eq, forall_prod_fst_factors_iff Ψ h]
  have hbraid₁ : (Limits.prod.braiding B W).hom ≫ Limits.prod.map h (𝟙 B) ≫ swap.inv =
      Limits.prod.map (𝟙 B) h := by
    apply Limits.prod.hom_ext <;> simp [swap]
  have hbraid₂ : (Limits.prod.braiding W B).hom ≫ Limits.prod.map (𝟙 B) h =
      Limits.prod.map h (𝟙 B) ≫ swap.inv := by
    apply Limits.prod.hom_ext <;> simp [swap]
  constructor
  · intro hfac
    rw [← hbraid₁]
    exact Subobject.factors_of_factors_right _ ((pullback_factors_iff swap.inv Φ _).mp hfac)
  · intro hfac
    refine (pullback_factors_iff swap.inv Φ _).mpr ?_
    rw [← hbraid₂]
    exact Subobject.factors_of_factors_right _ hfac

/-- **Universal Epimorphisms**: in any category with finite limits and power objects (in particular
every elementary topos), epimorphisms are stable under pullback along arbitrary morphisms. -/
theorem epi_pullback_snd_of_epi_of_hasPowerObjects [HasPowerObjects C]
    {X Y W : C} (e : X ⟶ Y) [Epi e] (u : W ⟶ Y) :
    Epi (pullback.snd e u) := by
  have _ : HasSubobjectClassifier C := HasPowerObjects.hasSubobjectClassifier
  constructor
  intro Z f₁ f₂ hf
  let m : equalizer f₁ f₂ ⟶ W := equalizer.ι f₁ f₂
  let Q : Subobject W := Subobject.mk m
  let P : PowerObject W := PowerObject.of W
  let fib := P.fiberTranspose u
  let t := P.transpose (Q.arrow ≫ graphHom u)
  let p₁ := pullback.fst e u
  let p₂ := pullback.snd e u
  let i : pullback e u ⟶ Limits.prod W X := Limits.prod.lift p₂ p₁
  have hi_pb : IsPullback i p₂ (Limits.prod.map (𝟙 W) e) (graphHom u) := by
    refine IsPullback.of_isLimit' ⟨by apply Limits.prod.hom_ext <;>
      simp [i, p₁, p₂, pullback.condition]⟩ ?_
    refine PullbackCone.IsLimit.mk _
      (fun c ↦ pullback.lift (c.fst ≫ Limits.prod.snd) c.snd (by
        have h2 : (c.fst ≫ Limits.prod.snd) ≫ e = c.snd ≫ u := by
          simpa [assoc] using c.condition =≫ Limits.prod.snd
        exact h2))
      (fun c ↦ by
        have h1 : c.fst ≫ Limits.prod.fst = c.snd := by
          simpa using c.condition =≫ Limits.prod.fst
        apply Limits.prod.hom_ext
        · simp [i, p₂, h1]
        · simp [i, p₁])
      (fun c ↦ pullback.lift_snd _ _ _)
      (fun c g hg1 hg2 ↦ by
        apply pullback.hom_ext
        · simpa [i, p₁] using hg1 =≫ Limits.prod.snd
        · simpa [p₂] using hg2)
  have hmono_i : Mono i := ⟨fun {V} g₁ g₂ hg ↦ pullback.hom_ext
    (by simpa [i, p₁, assoc] using hg =≫ Limits.prod.snd)
    (by simpa [i, p₂, assoc] using hg =≫ Limits.prod.fst)⟩
  have heq : e ≫ fib = e ≫ t := by
    apply (P.relEquiv X).injective
    rw [P.relEquiv_comp, P.relEquiv_comp, P.relEquiv_fiberTranspose, P.relEquiv_transpose]
    have hpb_left : (Subobject.pullback (Limits.prod.map (𝟙 W) e)).obj
        (Subobject.mk (graphHom u)) = Subobject.mk i :=
      Subobject.pullback_obj_mk hi_pb.flip
    have hle_rhs : (Subobject.pullback (Limits.prod.map (𝟙 W) e)).obj
        (Subobject.mk (Q.arrow ≫ graphHom u)) ≤ Subobject.mk i := by
      rw [← hpb_left]
      exact (Subobject.pullback _).monotone (Subobject.mk_le_mk_of_comm Q.arrow rfl)
    rw [hpb_left]
    refine le_antisymm ?_ hle_rhs
    refine Subobject.le_of_factors ?_
    rw [pullback_factors_iff, mk_factors_iff_exists]
    refine ⟨(Subobject.underlyingIso i).hom ≫ equalizer.lift p₂ hf ≫
      (Subobject.underlyingIso m).inv, ?_⟩
    have h1 : (Subobject.underlyingIso i).hom ≫ i = (Subobject.mk i).arrow :=
      Subobject.underlyingIso_hom_comp_eq_mk i
    have h2 : (Subobject.underlyingIso m).inv ≫ Q.arrow = m := by
      rw [← Subobject.underlyingIso_hom_comp_eq_mk m, Iso.inv_hom_id_assoc]
    rw [assoc, assoc, ← assoc _ Q.arrow (graphHom u), h2, ← h1]
    apply Limits.prod.hom_ext
    · simp [i, m]
    · simp [i, m, p₂, p₁, pullback.condition]
  let R := (Subobject.forall u).obj Q
  have hR_eq := forall_obj_eq_equalizer u Q
  have hfac : R.Factors e := by
    dsimp only [R]
    rw [hR_eq]
    exact (equalizerSubobject_factors_iff _ _ e).mpr heq
  have hR_epi : Epi R.arrow := epi_of_epi_fac (Subobject.factorThru_arrow R e hfac)
  have hR_iso : IsIso R.arrow := isIso_of_mono_of_epi R.arrow
  have hR_top : R = ⊤ := (Subobject.isIso_arrow_iff_eq_top R).mp hR_iso
  have hQ_top : Q = ⊤ := top_le_iff.mp <| by
    rw [← Subobject.pullback_top u, ← Subobject.le_forall_iff]
    exact hR_top.ge
  have hm_iso : IsIso m := by
    have hQ_iso : IsIso Q.arrow := (Subobject.isIso_arrow_iff_eq_top Q).mpr hQ_top
    have hm_eq : m = (Subobject.underlyingIso m).inv ≫ Q.arrow := by
      rw [← Subobject.underlyingIso_hom_comp_eq_mk m, Iso.inv_hom_id_assoc]
    rw [hm_eq]
    infer_instance
  rw [← cancel_epi m, equalizer.condition]

/-- Symmetric pullback stability of epimorphisms in the first variable. -/
theorem epi_pullback_fst_of_epi_of_hasPowerObjects [HasPowerObjects C]
    {X Y W : C} (u : W ⟶ Y) (e : X ⟶ Y) [Epi e] :
    Epi (pullback.fst u e) := by
  have _ : Epi (pullback.snd e u) := epi_pullback_snd_of_epi_of_hasPowerObjects e u
  have hcomp : pullback.fst u e = (pullbackSymmetry u e).hom ≫ pullback.snd e u := by simp
  rw [hcomp]
  infer_instance

private lemma factors_iff_pullback_eq_top {X W : C} (S : Subobject X) (f : W ⟶ X) :
    S.Factors f ↔ (Subobject.pullback f).obj S = ⊤ := by
  constructor
  · intro h
    rw [eq_top_iff]
    refine Subobject.le_of_factors ((pullback_factors_iff f S _).mpr ?_)
    exact Subobject.factors_of_factors_right _ h
  · intro heq
    have htop : ((Subobject.pullback f).obj S).Factors (𝟙 W) := by
      rw [heq, Subobject.top_eq_id]
      exact Subobject.mk_factors_self (𝟙 W)
    simpa using (pullback_factors_iff f S (𝟙 W)).mp htop

/-- **Impredicative Image Factorization**: in any category with finite limits and power objects,
every morphism `f : X ⟶ Y` admits a canonical `StrongEpiMonoFactorisation` constructed as the
intersection of all subobjects of `Y` containing `f`. -/
noncomputable def strongEpiMonoFactorisationOfHasPowerObjects [HasPowerObjects C]
    {X Y : C} (f : X ⟶ Y) : StrongEpiMonoFactorisation f :=
  let _ : HasSubobjectClassifier C := HasPowerObjects.hasSubobjectClassifier
  let 𝒞 : Subobject.Classifier C := HasSubobjectClassifier.exists_classifier.some
  let P : PowerObject Y := PowerObject.of Y
  let mem : Subobject (Limits.prod Y P.obj) := P.memSubobject
  let f_mem : Subobject (Limits.prod X P.obj) :=
    (Subobject.pullback (Limits.prod.map f (𝟙 P.obj))).obj mem
  let contains_f : Subobject P.obj := (Subobject.forall Limits.prod.snd).obj f_mem
  let H : Subobject (Limits.prod Y P.obj) := (Subobject.pullback Limits.prod.snd).obj contains_f
  let Φ : Subobject (Limits.prod Y P.obj) := 𝒞.subobjectHimp H mem
  let I : Subobject Y := (Subobject.forall Limits.prod.fst).obj Φ
  have hI_fac : I.Factors f := by
    rw [forall_prod_fst_factors_iff Φ f, factors_iff_pullback_eq_top,
      𝒞.pullback_subobjectHimp (Limits.prod.map f (𝟙 P.obj)) H mem, eq_top_iff,
      𝒞.le_subobjectHimp_iff, top_inf_eq]
    change (Subobject.pullback (Limits.prod.map f (𝟙 P.obj))).obj
        ((Subobject.pullback Limits.prod.snd).obj contains_f) ≤ f_mem
    rw [← Subobject.pullback_comp]
    have hcomp : Limits.prod.map f (𝟙 P.obj) ≫ Limits.prod.snd =
        (Limits.prod.snd : Limits.prod X P.obj ⟶ P.obj) := by simp
    rw [hcomp]
    exact Subobject.pullback_forall_le Limits.prod.snd f_mem
  let e : X ⟶ (I : C) := I.factorThru f hI_fac
  have he_ext : ExtremalEpi e := ExtremalEpi.mk_of_hasEqualizers e fun {Z} p i hpi _ ↦ by
    let m' : Z ⟶ Y := i ≫ I.arrow
    have hm'_fac : p ≫ m' = f := by rw [← assoc, hpi, Subobject.factorThru_arrow]
    let s : ⊤_ C ⟶ P.obj := P.transpose (Limits.prod.lift m' (terminal.from Z))
    have hrel_s : P.relEquiv (⊤_ C) s = Subobject.mk (Limits.prod.lift m' (terminal.from Z)) :=
      P.relEquiv_transpose _
    have hcontains : contains_f.Factors s := by
      rw [forall_prod_snd_factors_iff f_mem s, pullback_factors_iff]
      have hmap : Limits.prod.map (𝟙 X) s ≫ Limits.prod.map f (𝟙 P.obj) =
          Limits.prod.map f (𝟙 (⊤_ C)) ≫ Limits.prod.map (𝟙 Y) s := by
        apply Limits.prod.hom_ext <;> simp
      dsimp only [mem]
      rw [hmap, ← pullback_factors_iff, ← P.relEquiv_apply, hrel_s,
        mk_factors_iff_exists]
      refine ⟨Limits.prod.fst ≫ p, ?_⟩
      apply Limits.prod.hom_ext
      · simp [assoc, hm'_fac]
      · exact Subsingleton.elim _ _
    have hI_arr : Φ.Factors (Limits.prod.map I.arrow (𝟙 P.obj)) :=
      (forall_prod_fst_factors_iff Φ I.arrow).mp I.factors_self
    let g_I : (I : C) ⟶ Limits.prod Y P.obj :=
      Limits.prod.lift I.arrow (terminal.from (I : C) ≫ s)
    have hH_top : (Subobject.pullback g_I).obj H = ⊤ := by
      change (Subobject.pullback g_I).obj ((Subobject.pullback Limits.prod.snd).obj contains_f) =
        ⊤
      rw [← Subobject.pullback_comp]
      have hg : g_I ≫ Limits.prod.snd = terminal.from (I : C) ≫ s := by simp [g_I]
      rw [hg, Subobject.pullback_comp, (factors_iff_pullback_eq_top _ _).mp hcontains,
        Subobject.pullback_top]
    have hΦ_fac : Φ.Factors g_I := by
      have hg_fac : g_I = Limits.prod.lift (𝟙 (I : C)) (terminal.from (I : C) ≫ s) ≫
          Limits.prod.map I.arrow (𝟙 P.obj) := by
        apply Limits.prod.hom_ext <;> simp [g_I]
      rw [hg_fac]
      exact Subobject.factors_of_factors_right _ hI_arr
    have hmem_fac : mem.Factors g_I := by
      have h1 : (Subobject.pullback g_I).obj Φ = ⊤ :=
        (factors_iff_pullback_eq_top _ _).mp hΦ_fac
      rw [𝒞.pullback_subobjectHimp g_I H mem, hH_top, eq_top_iff, 𝒞.le_subobjectHimp_iff,
        top_inf_eq, top_le_iff] at h1
      exact (factors_iff_pullback_eq_top _ _).mpr h1
    have hfac_m' : ((Subobject.pullback (Limits.prod.map (𝟙 Y) s)).obj mem).Factors
        (Limits.prod.lift I.arrow (terminal.from (I : C))) := by
      rw [pullback_factors_iff]
      convert hmem_fac using 1
      apply Limits.prod.hom_ext <;> simp [g_I]
    dsimp only [mem] at hfac_m'
    rw [← P.relEquiv_apply, hrel_s, mk_factors_iff_exists] at hfac_m'
    obtain ⟨k, hk⟩ := hfac_m'
    have hk_eq : k ≫ m' = I.arrow := by simpa [assoc] using hk =≫ Limits.prod.fst
    have hi_epi : Epi i := ⟨fun u v huv ↦ by
      have hk_id : k ≫ i = 𝟙 (I : C) := by
        rw [← cancel_mono I.arrow, assoc]
        exact hk_eq.trans (id_comp I.arrow).symm
      calc u = (k ≫ i) ≫ u := by rw [hk_id, id_comp]
        _ = k ≫ (i ≫ u) := assoc _ _ _
        _ = k ≫ (i ≫ v) := by rw [huv]
        _ = (k ≫ i) ≫ v := (assoc _ _ _).symm
        _ = v := by rw [hk_id, id_comp]⟩
    exact isIso_of_mono_of_epi i
  have _ : StrongEpi e := (extremalEpi_iff_strongEpi_of_hasPullbacks e).mp he_ext
  { I := (I : C)
    m := I.arrow
    e := e
    fac := I.factorThru_arrow f hI_fac }

/-- Any category with finite limits and power objects admits strong-epimorphism–monomorphism
factorizations. -/
theorem hasStrongEpiMonoFactorisations_of_hasPowerObjects [HasPowerObjects C] :
    HasStrongEpiMonoFactorisations C :=
  ⟨fun f ↦ ⟨strongEpiMonoFactorisationOfHasPowerObjects f⟩⟩

/-- Canonical `HasImages C` property on any category with finite limits and power objects, kept as
a `theorem` rather than an `instance` to avoid redundant typeclass searches against `Type u` and
functor categories. -/
theorem hasImagesOfHasPowerObjects [HasPowerObjects C] : HasImages C :=
  have _ := hasStrongEpiMonoFactorisations_of_hasPowerObjects (C := C)
  inferInstance

private noncomputable def kernelPairDesc [HasPowerObjects C] {X Y K Z : C} {f : X ⟶ Y}
    {k₁ k₂ : K ⟶ X} (hk : IsKernelPair f k₁ k₂) (g : X ⟶ Z) (hg : k₁ ≫ g = k₂ ≫ g) :
    let F := strongEpiMonoFactorisationOfHasPowerObjects f
    { h : F.I ⟶ Z // F.e ≫ h = g } :=
  let _ : HasSubobjectClassifier C := HasPowerObjects.hasSubobjectClassifier
  let F := strongEpiMonoFactorisationOfHasPowerObjects f
  let G := strongEpiMonoFactorisationOfHasPowerObjects (Limits.prod.lift F.e g)
  let p₁ : G.I ⟶ F.I := G.m ≫ Limits.prod.fst
  let p₂ : G.I ⟶ Z := G.m ≫ Limits.prod.snd
  have hp₁_fac : G.e ≫ p₁ = F.e := by
    dsimp [p₁]
    rw [← assoc, G.fac, Limits.prod.lift_fst]
  have hp₂_fac : G.e ≫ p₂ = g := by
    dsimp [p₂]
    rw [← assoc, G.fac, Limits.prod.lift_snd]
  have hp₁_epi : Epi p₁ := epi_of_epi_fac hp₁_fac
  have hp₁_mono : Mono p₁ := ⟨fun {W} a b hab ↦ by
    let W₁ := pullback G.e a
    let x₁ : W₁ ⟶ X := pullback.fst G.e a
    let e₁ : W₁ ⟶ W := pullback.snd G.e a
    have he₁ : Epi e₁ := epi_pullback_snd_of_epi_of_hasPowerObjects G.e a
    let W₂ := pullback G.e (e₁ ≫ b)
    let x₂ : W₂ ⟶ X := pullback.fst G.e (e₁ ≫ b)
    let e₂ : W₂ ⟶ W₁ := pullback.snd G.e (e₁ ≫ b)
    have he₂ : Epi e₂ := epi_pullback_snd_of_epi_of_hasPowerObjects G.e (e₁ ≫ b)
    have hpb1 : x₁ ≫ G.e = e₁ ≫ a := pullback.condition
    have hpb2 : x₂ ≫ G.e = e₂ ≫ e₁ ≫ b := pullback.condition
    have hf_eq : (e₂ ≫ x₁) ≫ f = x₂ ≫ f := by
      rw [← F.fac, ← assoc, ← assoc]
      congr 1
      calc (e₂ ≫ x₁) ≫ F.e
        _ = e₂ ≫ (x₁ ≫ G.e) ≫ p₁ := by simp [assoc, hp₁_fac]
        _ = e₂ ≫ (e₁ ≫ a) ≫ p₁ := by rw [hpb1]
        _ = (e₂ ≫ e₁ ≫ b) ≫ p₁ := by simp [assoc, hab]
        _ = (x₂ ≫ G.e) ≫ p₁ := by rw [hpb2]
        _ = x₂ ≫ F.e := by rw [assoc, hp₁_fac]
    have hg_eq : (e₂ ≫ x₁) ≫ g = x₂ ≫ g := by
      rw [← hk.lift_fst (e₂ ≫ x₁) x₂ hf_eq, assoc, hg, ← assoc,
        hk.lift_snd (e₂ ≫ x₁) x₂ hf_eq]
    have hm_eq : (e₂ ≫ e₁ ≫ a) ≫ G.m = (e₂ ≫ e₁ ≫ b) ≫ G.m := by
      apply Limits.prod.hom_ext
      · simp [p₁, hab]
      · simp only [assoc]
        calc e₂ ≫ e₁ ≫ a ≫ p₂
          _ = e₂ ≫ (e₁ ≫ a) ≫ p₂ := by simp only [assoc]
          _ = e₂ ≫ (x₁ ≫ G.e) ≫ p₂ := by rw [hpb1]
          _ = (e₂ ≫ x₁) ≫ g := by simp [assoc, hp₂_fac]
          _ = x₂ ≫ g := hg_eq
          _ = (x₂ ≫ G.e) ≫ p₂ := by rw [assoc, hp₂_fac]
          _ = e₂ ≫ e₁ ≫ b ≫ p₂ := by rw [hpb2]; simp only [assoc]
    exact (cancel_epi e₁).mp ((cancel_epi e₂).mp ((cancel_mono G.m).mp hm_eq))⟩
  have _ : IsIso p₁ := isIso_of_mono_of_epi p₁
  ⟨inv p₁ ≫ p₂, by
    calc F.e ≫ inv p₁ ≫ p₂
      _ = (G.e ≫ p₁) ≫ inv p₁ ≫ p₂ := by rw [hp₁_fac]
      _ = G.e ≫ (p₁ ≫ inv p₁) ≫ p₂ := by simp [assoc]
      _ = G.e ≫ p₂ := by simp
      _ = g := hp₂_fac⟩

private noncomputable def regularEpiStrongFac [HasPowerObjects C] {X Y : C} (f : X ⟶ Y) :
    let F := strongEpiMonoFactorisationOfHasPowerObjects f
    RegularEpi F.e :=
  let F := strongEpiMonoFactorisationOfHasPowerObjects f
  let k₁ : pullback f f ⟶ X := pullback.fst f f
  let k₂ : pullback f f ⟶ X := pullback.snd f f
  have hk : IsKernelPair f k₁ k₂ := IsKernelPair.of_hasPullback f
  have hk_e : k₁ ≫ F.e = k₂ ≫ F.e := by
    rw [← cancel_mono F.m, assoc, assoc, F.fac]
    exact hk.w
  { W := pullback f f
    left := k₁
    right := k₂
    w := hk_e
    isColimit := Cofork.IsColimit.mk _
      (fun s ↦ (kernelPairDesc hk s.π s.condition).val)
      (fun s ↦ (kernelPairDesc hk s.π s.condition).property)
      (fun s m hm ↦ (cancel_epi F.e).mp
        (hm.trans (kernelPairDesc hk s.π s.condition).property.symm)) }

/-- **Coequalizers of Kernel Pairs**: in any category with finite limits and power objects, every
kernel pair admits a coequalizer. -/
theorem hasCoequalizer_of_isKernelPair_of_hasPowerObjects [HasPowerObjects C]
    {X Y K : C} {f : X ⟶ Y} {k₁ k₂ : K ⟶ X} (hk : IsKernelPair f k₁ k₂) :
    HasCoequalizer k₁ k₂ := by
  let F := strongEpiMonoFactorisationOfHasPowerObjects f
  have hk_e : k₁ ≫ F.e = k₂ ≫ F.e := by
    rw [← cancel_mono F.m, assoc, assoc, F.fac]
    exact hk.w
  exact ⟨⟨⟨Cofork.ofπ F.e hk_e, Cofork.IsColimit.mk _
    (fun s ↦ (kernelPairDesc hk s.π s.condition).val)
    (fun s ↦ (kernelPairDesc hk s.π s.condition).property)
    (fun s m hm ↦ (cancel_epi F.e).mp
      (hm.trans (kernelPairDesc hk s.π s.condition).property.symm))⟩⟩⟩

/-- **Regularity from Power Objects**: any category with finite limits and power objects is a
regular category (kept as a `theorem` rather than an `instance` to avoid redundant typeclass
searches against `Type u` and functor categories). -/
theorem regularOfHasPowerObjects [HasPowerObjects C] : Regular C where
  hasCoequalizer_of_isKernelPair hk := hasCoequalizer_of_isKernelPair_of_hasPowerObjects hk
  regularEpiIsStableUnderBaseChange :=
    { of_isPullback := fun {P A B X f g p₁ p₂} hsq hg ↦ by
        rw [MorphismProperty.regularEpi_iff] at hg ⊢
        have _ : HasSubobjectClassifier C := HasPowerObjects.hasSubobjectClassifier
        have _ : IsRegularEpi g := hg
        have _ : Epi g := (IsRegularEpi.getStruct g).epi
        have _ : Epi (pullback.snd g f) := epi_pullback_snd_of_epi_of_hasPowerObjects g f
        have hcomp : p₂ = (hsq.isoPullback).hom ≫ pullback.snd g f := by simp
        have _ : Epi p₂ := by rw [hcomp]; infer_instance
        let F := strongEpiMonoFactorisationOfHasPowerObjects p₂
        have hm_epi : Epi F.m := epi_of_epi_fac F.fac
        have _ : IsIso F.m := isIso_of_mono_of_epi F.m
        exact ⟨⟨RegularEpi.ofArrowIso
          (Arrow.isoMk (f := Arrow.mk F.e) (g := Arrow.mk p₂) (Iso.refl B) (asIso F.m)
            (by simp [F.fac]))
          (regularEpiStrongFac p₂)⟩⟩ }

/-- Every category with finite limits and power objects has regular epimorphisms coinciding with
epimorphisms. -/
theorem isRegularEpiCategory_of_hasPowerObjects [HasPowerObjects C] :
    IsRegularEpiCategory C :=
  have _ : Regular C := regularOfHasPowerObjects (C := C)
  have _ : HasSubobjectClassifier C := HasPowerObjects.hasSubobjectClassifier
  isRegularEpiCategory_of_regular_of_hasSubobjectClassifier

/-- Every elementary topos admits images. -/
theorem hasImagesOfIsElementaryTopos (D : Type u) [Category.{v} D]
    [IsElementaryTopos D] : HasImages D :=
  hasImagesOfHasPowerObjects

/-- Every elementary topos is a regular category. -/
theorem regularOfIsElementaryTopos (D : Type u) [Category.{v} D]
    [IsElementaryTopos D] : Regular D :=
  regularOfHasPowerObjects

end ToposExactness

/-! ### 2. Power-Object Predicate Calculus, Image Functors, and Quantifier Adjunctions -/

namespace PowerObject

section PredicateCalculus

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

/-- The membership predicate `Limits.prod B P.obj ⟶ 𝒞.Ω` classifying `P.mem : P.memDom ⟶ B ⨯ PB`. -/
noncomputable def memPred (𝒞 : Subobject.Classifier C) {B : C} (P : PowerObject B) :
    Limits.prod B P.obj ⟶ 𝒞.Ω :=
  𝒞.χ P.mem

/-- Definitional unfolding of `P.memPred 𝒞`. -/
theorem memPred_def (𝒞 : Subobject.Classifier C) {B : C} (P : PowerObject B) :
    P.memPred 𝒞 = 𝒞.χ P.mem := rfl

/-- The subobject classified by `P.memPred 𝒞` is `P.memSubobject`. -/
@[simp, grind =]
theorem predEquiv_memPred (𝒞 : Subobject.Classifier C) {B : C} (P : PowerObject B) :
    𝒞.predEquiv (Limits.prod B P.obj) (P.memPred 𝒞) = P.memSubobject :=
  𝒞.predEquiv_χ P.mem

/-- Relational transpose of a predicate `f : Limits.prod B A ⟶ 𝒞.Ω` as a morphism `A ⟶ P.obj`. -/
noncomputable def predTranspose (𝒞 : Subobject.Classifier C) {B A : C} (P : PowerObject B)
    (f : Limits.prod B A ⟶ 𝒞.Ω) : A ⟶ P.obj :=
  P.transpose (𝒞.predEquiv (Limits.prod B A) f).arrow

/-- Definitional unfolding of `P.predTranspose 𝒞 f`. -/
theorem predTranspose_def (𝒞 : Subobject.Classifier C) {B A : C} (P : PowerObject B)
    (f : Limits.prod B A ⟶ 𝒞.Ω) :
    P.predTranspose 𝒞 f = P.transpose (𝒞.predEquiv (Limits.prod B A) f).arrow := rfl

/-- Evaluating membership along `P.predTranspose 𝒞 f` recovers `f`. -/
@[simp, grind =]
theorem prod_map_id_predTranspose_comp_memPred (𝒞 : Subobject.Classifier C) {B A : C}
    (P : PowerObject B) (f : Limits.prod B A ⟶ 𝒞.Ω) :
    Limits.prod.map (𝟙 B) (P.predTranspose 𝒞 f) ≫ P.memPred 𝒞 = f := by
  apply (𝒞.predEquiv (Limits.prod B A)).injective
  rw [𝒞.predEquiv_comp, predEquiv_memPred, ← P.relEquiv_apply, predTranspose,
    P.relEquiv_transpose, Subobject.mk_arrow]

/-- Uniqueness of predicate transposition: if `Limits.prod.map (𝟙 B) g ≫ P.memPred 𝒞 = f`, then
`g = P.predTranspose 𝒞 f`. -/
theorem predTranspose_comp_memPred_unique (𝒞 : Subobject.Classifier C) {B A : C}
    (P : PowerObject B) {f : Limits.prod B A ⟶ 𝒞.Ω} {g : A ⟶ P.obj}
    (hg : Limits.prod.map (𝟙 B) g ≫ P.memPred 𝒞 = f) :
    g = P.predTranspose 𝒞 f := by
  apply (P.relEquiv A).injective
  rw [predTranspose, P.relEquiv_transpose, Subobject.mk_arrow, ← hg, 𝒞.predEquiv_comp,
    predEquiv_memPred, P.relEquiv_apply]

/-- Natural bijection `(A ⟶ P.obj) ≃ (Limits.prod B A ⟶ 𝒞.Ω)` sending `g` to
`Limits.prod.map (𝟙 B) g ≫ P.memPred 𝒞` and `f` to `P.predTranspose 𝒞 f`. -/
noncomputable def predEquiv (𝒞 : Subobject.Classifier C) {B : C} (P : PowerObject B) (A : C) :
    (A ⟶ P.obj) ≃ (Limits.prod B A ⟶ 𝒞.Ω) where
  toFun g := Limits.prod.map (𝟙 B) g ≫ P.memPred 𝒞
  invFun f := P.predTranspose 𝒞 f
  left_inv _ := (P.predTranspose_comp_memPred_unique 𝒞 rfl).symm
  right_inv f := P.prod_map_id_predTranspose_comp_memPred 𝒞 f

/-- Evaluation of `P.predEquiv 𝒞 A` on a morphism `g : A ⟶ P.obj`. -/
@[simp, grind =]
theorem predEquiv_apply (𝒞 : Subobject.Classifier C) {B A : C} (P : PowerObject B)
    (g : A ⟶ P.obj) :
    P.predEquiv 𝒞 A g = Limits.prod.map (𝟙 B) g ≫ P.memPred 𝒞 := rfl

/-- Evaluation of the inverse `(P.predEquiv 𝒞 A).symm` on a predicate `f`. -/
@[simp, grind =]
theorem predEquiv_symm_apply (𝒞 : Subobject.Classifier C) {B A : C} (P : PowerObject B)
    (f : Limits.prod B A ⟶ 𝒞.Ω) :
    (P.predEquiv 𝒞 A).symm f = P.predTranspose 𝒞 f := rfl

/-- Contravariant naturality of `P.predTranspose` under precomposition in the parameter object. -/
theorem comp_predTranspose (𝒞 : Subobject.Classifier C) {B A W : C} (P : PowerObject B)
    (h : W ⟶ A) (f : Limits.prod B A ⟶ 𝒞.Ω) :
    h ≫ P.predTranspose 𝒞 f = P.predTranspose 𝒞 (Limits.prod.map (𝟙 B) h ≫ f) := by
  refine P.predTranspose_comp_memPred_unique 𝒞 ?_
  have hmap : Limits.prod.map (𝟙 B) (h ≫ P.predTranspose 𝒞 f) =
      Limits.prod.map (𝟙 B) h ≫ Limits.prod.map (𝟙 B) (P.predTranspose 𝒞 f) := by
    apply Limits.prod.hom_ext <;> simp
  rw [hmap, assoc, prod_map_id_predTranspose_comp_memPred]

/-- Internal conjunction `P.obj ⨯ P.obj ⟶ P.obj` on a power object `P`. -/
noncomputable def conjHom (𝒞 : Subobject.Classifier C) {B : C} (P : PowerObject B) :
    Limits.prod P.obj P.obj ⟶ P.obj :=
  P.predTranspose 𝒞
    (Limits.prod.lift
      (Limits.prod.map (𝟙 B) Limits.prod.fst ≫ P.memPred 𝒞)
      (Limits.prod.map (𝟙 B) Limits.prod.snd ≫ P.memPred 𝒞) ≫ 𝒞.conjHom)

/-- Definitional unfolding of `P.conjHom 𝒞`. -/
theorem conjHom_def (𝒞 : Subobject.Classifier C) {B : C} (P : PowerObject B) :
    P.conjHom 𝒞 = P.predTranspose 𝒞
      (Limits.prod.lift
        (Limits.prod.map (𝟙 B) Limits.prod.fst ≫ P.memPred 𝒞)
        (Limits.prod.map (𝟙 B) Limits.prod.snd ≫ P.memPred 𝒞) ≫ 𝒞.conjHom) := rfl

/-- Relational characterization of `P.conjHom 𝒞`: `Limits.prod.lift g₁ g₂ ≫ P.conjHom 𝒞`
classifies the intersection `P.relEquiv W g₁ ⊓ P.relEquiv W g₂`. -/
@[simp, grind =]
theorem relEquiv_prod_lift_conjHom (𝒞 : Subobject.Classifier C) {B W : C} (P : PowerObject B)
    (g₁ g₂ : W ⟶ P.obj) :
    P.relEquiv W (Limits.prod.lift g₁ g₂ ≫ P.conjHom 𝒞) =
      P.relEquiv W g₁ ⊓ P.relEquiv W g₂ := by
  have hpred : Limits.prod.map (𝟙 B) (Limits.prod.lift g₁ g₂ ≫ P.conjHom 𝒞) ≫ P.memPred 𝒞 =
      Limits.prod.lift
        (Limits.prod.map (𝟙 B) g₁ ≫ P.memPred 𝒞)
        (Limits.prod.map (𝟙 B) g₂ ≫ P.memPred 𝒞) ≫ 𝒞.conjHom := by
    have hmap : Limits.prod.map (𝟙 B) (Limits.prod.lift g₁ g₂ ≫ P.conjHom 𝒞) =
        Limits.prod.map (𝟙 B) (Limits.prod.lift g₁ g₂) ≫
          Limits.prod.map (𝟙 B) (P.conjHom 𝒞) := by
      apply Limits.prod.hom_ext <;> simp
    rw [hmap, assoc, conjHom, prod_map_id_predTranspose_comp_memPred, ← assoc]
    congr 1
    apply Limits.prod.hom_ext <;> simp [← assoc]
  have heq := congrArg (𝒞.predEquiv (Limits.prod B W)) hpred
  rw [𝒞.predEquiv_comp, predEquiv_memPred, 𝒞.predEquiv_conjHom, 𝒞.predEquiv_comp,
    𝒞.predEquiv_comp, predEquiv_memPred] at heq
  simpa only [P.relEquiv_apply] using heq

/-- Internal Heyting implication `P.obj ⨯ P.obj ⟶ P.obj` on a power object `P`. -/
noncomputable def impHom (𝒞 : Subobject.Classifier C) {B : C} (P : PowerObject B) :
    Limits.prod P.obj P.obj ⟶ P.obj :=
  P.predTranspose 𝒞
    (Limits.prod.lift
      (Limits.prod.map (𝟙 B) Limits.prod.fst ≫ P.memPred 𝒞)
      (Limits.prod.map (𝟙 B) Limits.prod.snd ≫ P.memPred 𝒞) ≫ 𝒞.impHom)

/-- Definitional unfolding of `P.impHom 𝒞`. -/
theorem impHom_def (𝒞 : Subobject.Classifier C) {B : C} (P : PowerObject B) :
    P.impHom 𝒞 = P.predTranspose 𝒞
      (Limits.prod.lift
        (Limits.prod.map (𝟙 B) Limits.prod.fst ≫ P.memPred 𝒞)
        (Limits.prod.map (𝟙 B) Limits.prod.snd ≫ P.memPred 𝒞) ≫ 𝒞.impHom) := rfl

/-- Relational characterization of `P.impHom 𝒞`: `Limits.prod.lift g₁ g₂ ≫ P.impHom 𝒞`
classifies the Heyting implication `𝒞.subobjectHimp (P.relEquiv W g₁) (P.relEquiv W g₂)`. -/
@[simp, grind =]
theorem relEquiv_prod_lift_impHom (𝒞 : Subobject.Classifier C) {B W : C} (P : PowerObject B)
    (g₁ g₂ : W ⟶ P.obj) :
    P.relEquiv W (Limits.prod.lift g₁ g₂ ≫ P.impHom 𝒞) =
      𝒞.subobjectHimp (P.relEquiv W g₁) (P.relEquiv W g₂) := by
  have hpred : Limits.prod.map (𝟙 B) (Limits.prod.lift g₁ g₂ ≫ P.impHom 𝒞) ≫ P.memPred 𝒞 =
      Limits.prod.lift
        (Limits.prod.map (𝟙 B) g₁ ≫ P.memPred 𝒞)
        (Limits.prod.map (𝟙 B) g₂ ≫ P.memPred 𝒞) ≫ 𝒞.impHom := by
    have hmap : Limits.prod.map (𝟙 B) (Limits.prod.lift g₁ g₂ ≫ P.impHom 𝒞) =
        Limits.prod.map (𝟙 B) (Limits.prod.lift g₁ g₂) ≫
          Limits.prod.map (𝟙 B) (P.impHom 𝒞) := by
      apply Limits.prod.hom_ext <;> simp
    rw [hmap, assoc, impHom, prod_map_id_predTranspose_comp_memPred, ← assoc]
    congr 1
    apply Limits.prod.hom_ext <;> simp [← assoc]
  have heq := congrArg (𝒞.predEquiv (Limits.prod B W)) hpred
  rw [𝒞.predEquiv_comp, predEquiv_memPred, 𝒞.predEquiv_impHom, 𝒞.predEquiv_comp,
    𝒞.predEquiv_comp, predEquiv_memPred] at heq
  simpa only [P.relEquiv_apply] using heq

/-- Internal top morphism `W ⟶ P.obj` classifying `⊤ : Subobject (Limits.prod B W)`. -/
noncomputable def topHom (𝒞 : Subobject.Classifier C) {B : C} (P : PowerObject B) (W : C) :
    W ⟶ P.obj :=
  P.predTranspose 𝒞 (𝒞.trueConst (Limits.prod B W))

/-- `P.topHom 𝒞 W` classifies `⊤ : Subobject (Limits.prod B W)`. -/
@[simp, grind =]
theorem relEquiv_topHom (𝒞 : Subobject.Classifier C) {B : C} (P : PowerObject B) (W : C) :
    P.relEquiv W (P.topHom 𝒞 W) = ⊤ := by
  rw [topHom, predTranspose, P.relEquiv_transpose, Subobject.mk_arrow, 𝒞.predEquiv_trueConst]

/-- Internal inclusion equalizer `equalizer.ι (P.conjHom 𝒞) Limits.prod.fst` in `P.obj ⨯ P.obj`.
-/
noncomputable def leRel (𝒞 : Subobject.Classifier C) {B : C} (P : PowerObject B) :
    equalizer (P.conjHom 𝒞) Limits.prod.fst ⟶ Limits.prod P.obj P.obj :=
  equalizer.ι (P.conjHom 𝒞) Limits.prod.fst

/-- Definitional unfolding of `P.leRel 𝒞`. -/
theorem leRel_def (𝒞 : Subobject.Classifier C) {B : C} (P : PowerObject B) :
    P.leRel 𝒞 = equalizer.ι (P.conjHom 𝒞) Limits.prod.fst := rfl

instance mono_leRel (𝒞 : Subobject.Classifier C) {B : C} (P : PowerObject B) :
    Mono (P.leRel 𝒞) := by
  dsimp [leRel]
  infer_instance

/-- The internal inclusion order predicate `P.obj ⨯ P.obj ⟶ 𝒞.Ω` classifying `P.leRel 𝒞`. -/
noncomputable def lePred (𝒞 : Subobject.Classifier C) {B : C} (P : PowerObject B) :
    Limits.prod P.obj P.obj ⟶ 𝒞.Ω :=
  𝒞.χ (P.leRel 𝒞)

/-- Definitional unfolding of `P.lePred 𝒞`. -/
theorem lePred_def (𝒞 : Subobject.Classifier C) {B : C} (P : PowerObject B) :
    P.lePred 𝒞 = 𝒞.χ (P.leRel 𝒞) := rfl

/-- Characterization of internal inclusion on generalized elements:
`Limits.prod.lift g₁ g₂ ≫ P.lePred 𝒞 = 𝒞.trueConst W` if and only if
`P.relEquiv W g₁ ≤ P.relEquiv W g₂`. -/
theorem prod_lift_lePred_eq_trueConst_iff (𝒞 : Subobject.Classifier C) {B W : C}
    (P : PowerObject B) (g₁ g₂ : W ⟶ P.obj) :
    Limits.prod.lift g₁ g₂ ≫ P.lePred 𝒞 = 𝒞.trueConst W ↔
      P.relEquiv W g₁ ≤ P.relEquiv W g₂ := by
  have h1 : Limits.prod.lift g₁ g₂ ≫ P.lePred 𝒞 = 𝒞.trueConst W ↔
      ∃ k : W ⟶ equalizer (P.conjHom 𝒞) Limits.prod.fst,
        k ≫ P.leRel 𝒞 = Limits.prod.lift g₁ g₂ := by
    constructor
    · intro h
      refine ⟨(𝒞.isPullback (P.leRel 𝒞)).lift (Limits.prod.lift g₁ g₂) (𝒞.χ₀ W)
        (by simpa [lePred, 𝒞.trueConst_def] using h), ?_⟩
      exact (𝒞.isPullback (P.leRel 𝒞)).lift_fst _ _ _
    · intro ⟨k, hk⟩
      have hcomp := hk =≫ P.lePred 𝒞
      rw [assoc, lePred, (𝒞.isPullback (P.leRel 𝒞)).w, ← assoc,
        Subsingleton.elim (k ≫ 𝒞.χ₀ _) (𝒞.χ₀ W), ← 𝒞.trueConst_def] at hcomp
      exact hcomp.symm
  rw [h1]
  have h2 : (∃ k, k ≫ P.leRel 𝒞 = Limits.prod.lift g₁ g₂) ↔
      Limits.prod.lift g₁ g₂ ≫ P.conjHom 𝒞 = g₁ := by
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hcond ↦ ⟨equalizer.lift _ (by simpa using hcond),
      equalizer.lift_ι _ _⟩⟩
    calc Limits.prod.lift g₁ g₂ ≫ P.conjHom 𝒞
      _ = k ≫ P.leRel 𝒞 ≫ P.conjHom 𝒞 := by rw [← hk, assoc]
      _ = k ≫ P.leRel 𝒞 ≫ Limits.prod.fst := by rw [leRel, equalizer.condition]
      _ = (k ≫ P.leRel 𝒞) ≫ Limits.prod.fst := (assoc _ _ _).symm
      _ = g₁ := by rw [hk, Limits.prod.lift_fst]
  rw [h2, ← (P.relEquiv W).apply_eq_iff_eq, relEquiv_prod_lift_conjHom, inf_eq_left]

end PredicateCalculus

section FunctorialOperations

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

/-- The contravariant inverse image morphism `P_Y.obj ⟶ P_X.obj` induced by `f : X ⟶ Y`. -/
noncomputable def invImage {X Y : C} (P_X : PowerObject X) (P_Y : PowerObject Y) (f : X ⟶ Y) :
    P_Y.obj ⟶ P_X.obj :=
  P_X.transpose ((Subobject.pullback (Limits.prod.map f (𝟙 P_Y.obj))).obj P_Y.memSubobject).arrow

/-- Definitional unfolding of `PowerObject.invImage`. -/
theorem invImage_def {X Y : C} (P_X : PowerObject X) (P_Y : PowerObject Y) (f : X ⟶ Y) :
    P_X.invImage P_Y f =
      P_X.transpose
        ((Subobject.pullback (Limits.prod.map f (𝟙 P_Y.obj))).obj P_Y.memSubobject).arrow := rfl

/-- Relational characterization of `invImage`: `P_X.relEquiv W (g ≫ P_X.invImage P_Y f)` equals
`(Subobject.pullback (Limits.prod.map f (𝟙 W))).obj (P_Y.relEquiv W g)`. -/
@[simp, grind =]
theorem relEquiv_invImage {X Y W : C} (P_X : PowerObject X) (P_Y : PowerObject Y)
    (f : X ⟶ Y) (g : W ⟶ P_Y.obj) :
    P_X.relEquiv W (g ≫ P_X.invImage P_Y f) =
      (Subobject.pullback (Limits.prod.map f (𝟙 W))).obj (P_Y.relEquiv W g) := by
  rw [P_X.relEquiv_comp, invImage, P_X.relEquiv_transpose, Subobject.mk_arrow,
    ← Subobject.pullback_comp, P_Y.relEquiv_apply, ← Subobject.pullback_comp]
  congr 2
  apply Limits.prod.hom_ext <;> simp

/-- **Inverse Image Membership**: for any `a : W ⟶ X` and `s : W ⟶ P_Y.obj`,
`a ∈_X P(f)(s) = f(a) ∈_Y s` as predicates into `𝒞.Ω`. -/
@[simp, grind =]
theorem memPred_invImage (𝒞 : Subobject.Classifier C) {X Y W : C}
    (P_X : PowerObject X) (P_Y : PowerObject Y) (f : X ⟶ Y) (a : W ⟶ X) (s : W ⟶ P_Y.obj) :
    Limits.prod.lift a (s ≫ P_X.invImage P_Y f) ≫ P_X.memPred 𝒞 =
      Limits.prod.lift (a ≫ f) s ≫ P_Y.memPred 𝒞 := by
  apply (𝒞.predEquiv W).injective
  have h1 : Limits.prod.lift a (s ≫ P_X.invImage P_Y f) =
      Limits.prod.lift a (𝟙 W) ≫ Limits.prod.map (𝟙 X) (s ≫ P_X.invImage P_Y f) := by
    apply Limits.prod.hom_ext <;> simp
  have h2 : Limits.prod.lift (a ≫ f) s =
      Limits.prod.lift a (𝟙 W) ≫ (Limits.prod.map f (𝟙 W) ≫ Limits.prod.map (𝟙 Y) s) := by
    apply Limits.prod.hom_ext <;> simp
  conv_lhs =>
    rw [h1, assoc, 𝒞.predEquiv_comp, 𝒞.predEquiv_comp, predEquiv_memPred,
      ← P_X.relEquiv_apply, relEquiv_invImage]
  conv_rhs =>
    rw [h2, assoc, assoc, 𝒞.predEquiv_comp, 𝒞.predEquiv_comp, 𝒞.predEquiv_comp,
      predEquiv_memPred, ← P_Y.relEquiv_apply]

/-- Inverse image preserves identities (`P(𝟙 X) = 𝟙 P_X`). -/
@[simp, grind =]
theorem invImage_id {X : C} (P_X : PowerObject X) :
    P_X.invImage P_X (𝟙 X) = 𝟙 P_X.obj := by
  apply (P_X.relEquiv P_X.obj).injective
  have hid : Limits.prod.map (𝟙 X) (𝟙 P_X.obj) = 𝟙 (Limits.prod X P_X.obj) := by
    apply Limits.prod.hom_ext <;> simp
  rw [P_X.relEquiv_id, ← id_comp (P_X.invImage P_X (𝟙 X)), relEquiv_invImage, P_X.relEquiv_id,
    hid, Subobject.pullback_id]

/-- Contravariant functoriality of inverse image: `P(f ≫ g) = P(g) ≫ P(f)`. -/
theorem invImage_comp {X Y Z : C} (P_X : PowerObject X) (P_Y : PowerObject Y)
    (P_Z : PowerObject Z) (f : X ⟶ Y) (g : Y ⟶ Z) :
    P_X.invImage P_Z (f ≫ g) = P_Y.invImage P_Z g ≫ P_X.invImage P_Y f := by
  apply (P_X.relEquiv P_Z.obj).injective
  have hid : P_X.invImage P_Z (f ≫ g) = 𝟙 P_Z.obj ≫ P_X.invImage P_Z (f ≫ g) := (id_comp _).symm
  rw [hid, relEquiv_invImage, relEquiv_invImage, ← id_comp (P_Y.invImage P_Z g),
    relEquiv_invImage]
  have hcomp : Limits.prod.map (f ≫ g) (𝟙 P_Z.obj) =
      Limits.prod.map f (𝟙 P_Z.obj) ≫ Limits.prod.map g (𝟙 P_Z.obj) := by
    apply Limits.prod.hom_ext <;> simp
  rw [hcomp, Subobject.pullback_comp]

/-- The covariant existential direct image morphism `P_X.obj ⟶ P_Y.obj` induced by `f : X ⟶ Y`. -/
noncomputable def existsImage [HasImages C] {X Y : C} (P_X : PowerObject X) (P_Y : PowerObject Y)
    (f : X ⟶ Y) : P_X.obj ⟶ P_Y.obj :=
  P_Y.transpose (imageSubobject (P_X.mem ≫ Limits.prod.map f (𝟙 P_X.obj))).arrow

/-- Definitional unfolding of `PowerObject.existsImage`. -/
theorem existsImage_def [HasImages C] {X Y : C} (P_X : PowerObject X) (P_Y : PowerObject Y)
    (f : X ⟶ Y) :
    P_X.existsImage P_Y f =
      P_Y.transpose (imageSubobject (P_X.mem ≫ Limits.prod.map f (𝟙 P_X.obj))).arrow := rfl

/-- **Sharp Direct Image Membership (Unconditional Inequality)**: for any morphism `f : X ⟶ Y`,
`a : W ⟶ X`, and `s : W ⟶ P_X.obj`, `(a ∈_X s) ≤ (f(a) ∈_Y ∃_f(s))`. -/
theorem predEquiv_memPred_le_existsImage (𝒞 : Subobject.Classifier C) [HasImages C] {X Y W : C}
    (P_X : PowerObject X) (P_Y : PowerObject Y) (f : X ⟶ Y) (a : W ⟶ X) (s : W ⟶ P_X.obj) :
    𝒞.predEquiv W (Limits.prod.lift a s ≫ P_X.memPred 𝒞) ≤
      𝒞.predEquiv W (Limits.prod.lift (a ≫ f) (s ≫ P_X.existsImage P_Y f) ≫ P_Y.memPred 𝒞) := by
  have h1 : Limits.prod.lift a s =
      Limits.prod.lift a (𝟙 W) ≫ Limits.prod.map (𝟙 X) s := by
    apply Limits.prod.hom_ext <;> simp
  have h2 : Limits.prod.lift (a ≫ f) (s ≫ P_X.existsImage P_Y f) =
      Limits.prod.lift a (𝟙 W) ≫ Limits.prod.map (𝟙 X) s ≫
        Limits.prod.map f (𝟙 P_X.obj) ≫ Limits.prod.map (𝟙 Y) (P_X.existsImage P_Y f) := by
    apply Limits.prod.hom_ext <;> simp
  conv_lhs =>
    rw [h1, assoc, 𝒞.predEquiv_comp, 𝒞.predEquiv_comp, predEquiv_memPred]
  conv_rhs =>
    rw [h2, assoc, assoc, assoc, 𝒞.predEquiv_comp, 𝒞.predEquiv_comp, 𝒞.predEquiv_comp,
      𝒞.predEquiv_comp, predEquiv_memPred, ← P_Y.relEquiv_apply, existsImage,
      P_Y.relEquiv_transpose, Subobject.mk_arrow]
  refine (Subobject.pullback (Limits.prod.lift a (𝟙 W))).monotone
    ((Subobject.pullback (Limits.prod.map (𝟙 X) s)).monotone ?_)
  rw [← Subobject.exists_mk_eq_imageSubobject P_X.mem (Limits.prod.map f (𝟙 P_X.obj)),
    ← P_X.memSubobject_def]
  exact Subobject.le_pullback_exists _ _

/-- **Sharp Direct Image Membership (Equality for Monomorphisms)**: when `Mono f`,
`(a ∈_X s) = (f(a) ∈_Y ∃_f(s))`. -/
theorem predEquiv_memPred_existsImage_of_mono (𝒞 : Subobject.Classifier C) [HasImages C]
    {X Y W : C} (P_X : PowerObject X) (P_Y : PowerObject Y) (f : X ⟶ Y) [Mono f]
    (a : W ⟶ X) (s : W ⟶ P_X.obj) :
    Limits.prod.lift a s ≫ P_X.memPred 𝒞 =
      Limits.prod.lift (a ≫ f) (s ≫ P_X.existsImage P_Y f) ≫ P_Y.memPred 𝒞 := by
  apply (𝒞.predEquiv W).injective
  have h1 : Limits.prod.lift a s =
      Limits.prod.lift a (𝟙 W) ≫ Limits.prod.map (𝟙 X) s := by
    apply Limits.prod.hom_ext <;> simp
  have h2 : Limits.prod.lift (a ≫ f) (s ≫ P_X.existsImage P_Y f) =
      Limits.prod.lift a (𝟙 W) ≫ Limits.prod.map (𝟙 X) s ≫
        Limits.prod.map f (𝟙 P_X.obj) ≫ Limits.prod.map (𝟙 Y) (P_X.existsImage P_Y f) := by
    apply Limits.prod.hom_ext <;> simp
  have hmono_map : Mono (Limits.prod.map f (𝟙 P_X.obj)) := by
    refine ⟨fun u v huv ↦ Limits.prod.hom_ext ?_ ?_⟩
    · have hf := huv =≫ Limits.prod.fst
      simp only [assoc, Limits.prod.map_fst] at hf
      rw [← assoc, ← assoc] at hf
      exact (cancel_mono f).mp hf
    · simpa [assoc] using huv =≫ Limits.prod.snd
  have _ : Mono (P_X.mem ≫ Limits.prod.map f (𝟙 P_X.obj)) := mono_comp _ _
  conv_lhs =>
    rw [h1, assoc, 𝒞.predEquiv_comp, 𝒞.predEquiv_comp, predEquiv_memPred]
  conv_rhs =>
    rw [h2, assoc, assoc, assoc, 𝒞.predEquiv_comp, 𝒞.predEquiv_comp, 𝒞.predEquiv_comp,
      𝒞.predEquiv_comp, predEquiv_memPred, ← P_Y.relEquiv_apply, existsImage,
      P_Y.relEquiv_transpose, Subobject.mk_arrow,
      imageSubobject_mono (P_X.mem ≫ Limits.prod.map f (𝟙 P_X.obj))]
  have hmap : Subobject.mk (P_X.mem ≫ Limits.prod.map f (𝟙 P_X.obj)) =
      (Subobject.map (Limits.prod.map f (𝟙 P_X.obj))).obj P_X.memSubobject := by
    rw [P_X.memSubobject_def]
    symm
    exact Subobject.map_mk P_X.mem (Limits.prod.map f (𝟙 P_X.obj))
  rw [hmap, Subobject.pullback_map_self]

/-- The covariant universal direct image morphism `P_X.obj ⟶ P_Y.obj` induced by `f : X ⟶ Y`. -/
noncomputable def forallImage [HasUniversalSubobject C] {X Y : C}
    (P_X : PowerObject X) (P_Y : PowerObject Y) (f : X ⟶ Y) : P_X.obj ⟶ P_Y.obj :=
  P_Y.transpose ((Subobject.forall (Limits.prod.map f (𝟙 P_X.obj))).obj P_X.memSubobject).arrow

/-- Definitional unfolding of `PowerObject.forallImage`. -/
theorem forallImage_def [HasUniversalSubobject C] {X Y : C}
    (P_X : PowerObject X) (P_Y : PowerObject Y) (f : X ⟶ Y) :
    P_X.forallImage P_Y f =
      P_Y.transpose
        ((Subobject.forall (Limits.prod.map f (𝟙 P_X.obj))).obj P_X.memSubobject).arrow := rfl

/-- Closed existential quantifier `P_X.obj ⟶ 𝒞.Ω` classifying `∃_π₂ (∈_X)`. -/
noncomputable def existsMor (𝒞 : Subobject.Classifier C) [HasImages C] {X : C}
    (P_X : PowerObject X) : P_X.obj ⟶ 𝒞.Ω :=
  𝒞.χ ((Subobject.exists (Limits.prod.snd : Limits.prod X P_X.obj ⟶ P_X.obj)).obj
    P_X.memSubobject).arrow

/-- Definitional unfolding of `P_X.existsMor 𝒞`. -/
theorem existsMor_def (𝒞 : Subobject.Classifier C) [HasImages C] {X : C}
    (P_X : PowerObject X) :
    P_X.existsMor 𝒞 =
      𝒞.χ ((Subobject.exists (Limits.prod.snd : Limits.prod X P_X.obj ⟶ P_X.obj)).obj
        P_X.memSubobject).arrow := rfl

/-- Closed universal quantifier `P_X.obj ⟶ 𝒞.Ω` classifying `∀_π₂ (∈_X)`. -/
noncomputable def forallMor (𝒞 : Subobject.Classifier C) [HasUniversalSubobject C] {X : C}
    (P_X : PowerObject X) : P_X.obj ⟶ 𝒞.Ω :=
  𝒞.χ ((Subobject.forall (Limits.prod.snd : Limits.prod X P_X.obj ⟶ P_X.obj)).obj
    P_X.memSubobject).arrow

/-- Definitional unfolding of `P_X.forallMor 𝒞`. -/
theorem forallMor_def (𝒞 : Subobject.Classifier C) [HasUniversalSubobject C] {X : C}
    (P_X : PowerObject X) :
    P_X.forallMor 𝒞 =
      𝒞.χ ((Subobject.forall (Limits.prod.snd : Limits.prod X P_X.obj ⟶ P_X.obj)).obj
        P_X.memSubobject).arrow := rfl

/-- Canonical isomorphism `P₁.obj ≅ 𝒞.Ω` between any power object of the terminal object `⊤_ C`
and any subobject classifier `𝒞`. -/
noncomputable def toOmegaIso (𝒞 : Subobject.Classifier C) (P₁ : PowerObject (⊤_ C)) :
    P₁.obj ≅ 𝒞.Ω :=
  P₁.toClassifier.uniqueUpToIso 𝒞

/-- Definitional unfolding of `PowerObject.toOmegaIso`. -/
theorem toOmegaIso_def (𝒞 : Subobject.Classifier C) (P₁ : PowerObject (⊤_ C)) :
    P₁.toOmegaIso 𝒞 = P₁.toClassifier.uniqueUpToIso 𝒞 := rfl

end FunctorialOperations

section RegularOperations

variable {C : Type u} [Category.{v} C] [Regular C]

private lemma isPullback_prod_map_id {X Y W A : C} (f : X ⟶ Y) (g : W ⟶ A) :
    IsPullback (Limits.prod.map f (𝟙 W)) (Limits.prod.map (𝟙 X) g)
      (Limits.prod.map (𝟙 Y) g) (Limits.prod.map f (𝟙 A)) := by
  refine IsPullback.of_isLimit' ⟨by apply Limits.prod.hom_ext <;> simp⟩ ?_
  refine PullbackCone.IsLimit.mk _
    (fun c ↦ Limits.prod.lift (c.snd ≫ Limits.prod.fst) (c.fst ≫ Limits.prod.snd))
    (fun c ↦ by
      have h1 : c.fst ≫ Limits.prod.fst = c.snd ≫ Limits.prod.fst ≫ f := by
        simpa using c.condition =≫ Limits.prod.fst
      apply Limits.prod.hom_ext
      · simp [h1]
      · simp)
    (fun c ↦ by
      have h2 : c.fst ≫ Limits.prod.snd ≫ g = c.snd ≫ Limits.prod.snd := by
        simpa using c.condition =≫ Limits.prod.snd
      apply Limits.prod.hom_ext
      · simp
      · simp [h2])
    (fun c m hm1 hm2 ↦ by
      apply Limits.prod.hom_ext
      · simpa using hm2 =≫ Limits.prod.fst
      · simpa using hm1 =≫ Limits.prod.snd)

private lemma isPullback_prod_snd_map_id {X W A : C} (s : W ⟶ A) :
    IsPullback (Limits.prod.snd : Limits.prod X W ⟶ W) (Limits.prod.map (𝟙 X) s) s
      Limits.prod.snd := by
  refine IsPullback.of_isLimit' ⟨by simp⟩ ?_
  refine PullbackCone.IsLimit.mk _ (fun c ↦ Limits.prod.lift (c.snd ≫ Limits.prod.fst) c.fst)
    (fun c ↦ by simp)
    (fun c ↦ by
      apply Limits.prod.hom_ext
      · simp
      · simp [c.condition])
    (fun c m hm1 hm2 ↦ by
      apply Limits.prod.hom_ext
      · simpa using hm2 =≫ Limits.prod.fst
      · simpa using hm1)

/-- Relational characterization of `existsImage` in a regular category: `P_Y.relEquiv W
(g ≫ P_X.existsImage P_Y f)` equals `(Subobject.exists (Limits.prod.map f (𝟙 W))).obj
(P_X.relEquiv W g)`. -/
@[simp, grind =]
theorem relEquiv_existsImage {X Y W : C} (P_X : PowerObject X) (P_Y : PowerObject Y)
    (f : X ⟶ Y) (g : W ⟶ P_X.obj) :
    P_Y.relEquiv W (g ≫ P_X.existsImage P_Y f) =
      (Subobject.exists (Limits.prod.map f (𝟙 W))).obj (P_X.relEquiv W g) := by
  rw [P_Y.relEquiv_comp, existsImage, P_Y.relEquiv_transpose, Subobject.mk_arrow]
  have h_ex : imageSubobject (P_X.mem ≫ Limits.prod.map f (𝟙 P_X.obj)) =
      (Subobject.exists (Limits.prod.map f (𝟙 P_X.obj))).obj P_X.memSubobject := by
    rw [P_X.memSubobject_def, Subobject.exists_mk_eq_imageSubobject]
  rw [h_ex, (isPullback_prod_map_id f g).flip.subobject_pullback_exists, P_X.relEquiv_apply]

/-- Existential-inverse image adjunction `∃_f ⊣ P(f)` on generalized elements:
`P_Y.relEquiv W (g ≫ existsImage P_X P_Y f) ≤ P_Y.relEquiv W q` if and only if
`P_X.relEquiv W g ≤ P_X.relEquiv W (q ≫ invImage P_X P_Y f)`. -/
theorem existsImage_le_iff {X Y W : C} (P_X : PowerObject X) (P_Y : PowerObject Y)
    (f : X ⟶ Y) (g : W ⟶ P_X.obj) (q : W ⟶ P_Y.obj) :
    P_Y.relEquiv W (g ≫ P_X.existsImage P_Y f) ≤ P_Y.relEquiv W q ↔
      P_X.relEquiv W g ≤ P_X.relEquiv W (q ≫ P_X.invImage P_Y f) := by
  rw [relEquiv_existsImage, relEquiv_invImage, (Subobject.existsPullbackAdj _).gc.le_iff_le]

/-- Covariant functoriality of `existsImage`: `existsImage (f ≫ g) = existsImage f ≫ existsImage g`.
-/
theorem existsImage_comp {X Y Z : C} (P_X : PowerObject X) (P_Y : PowerObject Y)
    (P_Z : PowerObject Z) (f : X ⟶ Y) (g : Y ⟶ Z) :
    P_X.existsImage P_Z (f ≫ g) = P_X.existsImage P_Y f ≫ P_Y.existsImage P_Z g := by
  apply (P_Z.relEquiv P_X.obj).injective
  have hid : P_X.existsImage P_Z (f ≫ g) = 𝟙 P_X.obj ≫ P_X.existsImage P_Z (f ≫ g) :=
    (id_comp _).symm
  rw [hid, relEquiv_existsImage, relEquiv_existsImage, ← id_comp (P_X.existsImage P_Y f),
    relEquiv_existsImage, ← Subobject.exists_comp]
  have hcomp : Limits.prod.map (f ≫ g) (𝟙 P_X.obj) =
      Limits.prod.map f (𝟙 P_X.obj) ≫ Limits.prod.map g (𝟙 P_X.obj) := by
    apply Limits.prod.hom_ext <;> simp
  rw [hcomp]

/-- Relational characterization of `forallImage` in a regular category: `P_Y.relEquiv W
(g ≫ P_X.forallImage P_Y f)` equals `(Subobject.forall (Limits.prod.map f (𝟙 W))).obj
(P_X.relEquiv W g)`. -/
@[simp, grind =]
theorem relEquiv_forallImage [HasUniversalSubobject C] {X Y W : C}
    (P_X : PowerObject X) (P_Y : PowerObject Y) (f : X ⟶ Y) (g : W ⟶ P_X.obj) :
    P_Y.relEquiv W (g ≫ P_X.forallImage P_Y f) =
      (Subobject.forall (Limits.prod.map f (𝟙 W))).obj (P_X.relEquiv W g) := by
  rw [P_Y.relEquiv_comp, forallImage, P_Y.relEquiv_transpose, Subobject.mk_arrow]
  exact ((isPullback_prod_map_id f g).flip.subobject_pullback_forall P_X.memSubobject).trans
    (by rw [P_X.relEquiv_apply])

/-- Inverse-universal image adjunction `P(f) ⊣ ∀_f` on generalized elements:
`P_X.relEquiv W (q ≫ invImage P_X P_Y f) ≤ P_X.relEquiv W g` if and only if
`P_Y.relEquiv W q ≤ P_Y.relEquiv W (g ≫ forallImage P_X P_Y f)`. -/
theorem le_forallImage_iff [HasUniversalSubobject C] {X Y W : C}
    (P_X : PowerObject X) (P_Y : PowerObject Y) (f : X ⟶ Y)
    (q : W ⟶ P_Y.obj) (g : W ⟶ P_X.obj) :
    P_X.relEquiv W (q ≫ P_X.invImage P_Y f) ≤ P_X.relEquiv W g ↔
      P_Y.relEquiv W q ≤ P_Y.relEquiv W (g ≫ P_X.forallImage P_Y f) := by
  rw [relEquiv_invImage, relEquiv_forallImage, Subobject.le_forall_iff]

/-- Pulling back the closed existential quantifier along `s : W ⟶ P_X.obj` gives
`(Subobject.exists Limits.prod.snd).obj (P_X.relEquiv W s)`. -/
@[simp, grind =]
theorem predEquiv_comp_existsMor (𝒞 : Subobject.Classifier C) {X W : C}
    (P_X : PowerObject X) (s : W ⟶ P_X.obj) :
    𝒞.predEquiv W (s ≫ P_X.existsMor 𝒞) =
      (Subobject.exists (Limits.prod.snd : Limits.prod X W ⟶ W)).obj (P_X.relEquiv W s) := by
  rw [𝒞.predEquiv_comp, existsMor, 𝒞.predEquiv_χ, Subobject.mk_arrow,
    (isPullback_prod_snd_map_id s).flip.subobject_pullback_exists, P_X.relEquiv_apply]

/-- Pulling back the closed universal quantifier along `s : W ⟶ P_X.obj` gives
`(Subobject.forall Limits.prod.snd).obj (P_X.relEquiv W s)`. -/
@[simp, grind =]
theorem predEquiv_comp_forallMor (𝒞 : Subobject.Classifier C) [HasUniversalSubobject C]
    {X W : C} (P_X : PowerObject X) (s : W ⟶ P_X.obj) :
    𝒞.predEquiv W (s ≫ P_X.forallMor 𝒞) =
      (Subobject.forall (Limits.prod.snd : Limits.prod X W ⟶ W)).obj (P_X.relEquiv W s) := by
  rw [𝒞.predEquiv_comp, forallMor, 𝒞.predEquiv_χ, Subobject.mk_arrow,
    (isPullback_prod_snd_map_id s).flip.subobject_pullback_forall, P_X.relEquiv_apply]

/-- Monotonicity of `existsMor`: if `P_X.relEquiv W s₁ ≤ P_X.relEquiv W s₂`, then
`𝒞.predEquiv W (s₁ ≫ P_X.existsMor 𝒞) ≤ 𝒞.predEquiv W (s₂ ≫ P_X.existsMor 𝒞)`. -/
theorem predEquiv_existsMor_mono (𝒞 : Subobject.Classifier C) {X W : C}
    (P_X : PowerObject X) {s₁ s₂ : W ⟶ P_X.obj}
    (h : P_X.relEquiv W s₁ ≤ P_X.relEquiv W s₂) :
    𝒞.predEquiv W (s₁ ≫ P_X.existsMor 𝒞) ≤ 𝒞.predEquiv W (s₂ ≫ P_X.existsMor 𝒞) := by
  rw [predEquiv_comp_existsMor, predEquiv_comp_existsMor]
  exact (Subobject.exists _).monotone h

/-- Monotonicity of `forallMor`: if `P_X.relEquiv W s₁ ≤ P_X.relEquiv W s₂`, then
`𝒞.predEquiv W (s₁ ≫ P_X.forallMor 𝒞) ≤ 𝒞.predEquiv W (s₂ ≫ P_X.forallMor 𝒞)`. -/
theorem predEquiv_forallMor_mono (𝒞 : Subobject.Classifier C) [HasUniversalSubobject C]
    {X W : C} (P_X : PowerObject X) {s₁ s₂ : W ⟶ P_X.obj}
    (h : P_X.relEquiv W s₁ ≤ P_X.relEquiv W s₂) :
    𝒞.predEquiv W (s₁ ≫ P_X.forallMor 𝒞) ≤ 𝒞.predEquiv W (s₂ ≫ P_X.forallMor 𝒞) := by
  rw [predEquiv_comp_forallMor, predEquiv_comp_forallMor]
  exact (Subobject.forall _).monotone h

/-- Characterization of `s ≫ forallMor 𝒞 P_X = 𝒞.trueConst W` in a regular category:
`s : W ⟶ P_X.obj` satisfies `∀ x, x ∈_X s` iff `P_X.relEquiv W s = ⊤`. -/
theorem comp_forallMor_eq_trueConst_iff (𝒞 : Subobject.Classifier C) [HasUniversalSubobject C]
    {X W : C} (P_X : PowerObject X) (s : W ⟶ P_X.obj) :
    s ≫ P_X.forallMor 𝒞 = 𝒞.trueConst W ↔ P_X.relEquiv W s = ⊤ := by
  rw [← (𝒞.predEquiv W).apply_eq_iff_eq, predEquiv_comp_forallMor, 𝒞.predEquiv_trueConst,
    eq_top_iff, Subobject.le_forall_iff, Subobject.pullback_top, eq_top_iff]

end RegularOperations

end PowerObject

end CategoryTheory
