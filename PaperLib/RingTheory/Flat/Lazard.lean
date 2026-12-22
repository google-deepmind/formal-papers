module

public import TauCeti.RingTheory.Flat.Colimit

import PaperLib.Algebra.Algebra.Colimit.Exact
import Mathlib.CategoryTheory.Presentable.Directed
import TauCeti.RingTheory.Flat.FractionRing

/-!
# The Ungraded Govorov–Lazard Theorem and Finite Free Presentation Categories

This module develops the category of finite free presentations of a module and establishes the
ungraded Govorov–Lazard theorem characterizing flat modules over a commutative ring `R` as small
filtered colimits—and equivalently directed-poset direct limits—of finitely generated free
`R`-modules:

1. **Flatness of directed-poset direct limits**: over any commutative semiring `R` and directed
   preorder `ι`, `Module.Flat.directLimit` and `Module.Flat.of_directLimit_linearEquiv` prove that
   `Module.DirectLimit G f` (and any `R`-module linearly equivalent to it) is flat over `R`
   whenever every stage `G i` is flat over `R`.
2. **Category of finite free presentations and canonical colimit**: over any semiring `R`,
   `Module.FiniteFreePresentation R M` forms a category (`Hom`, `instCategory`, `zero`, `single`,
   `singleGen`, `singleHom`, `prodEquivAdd`, `coprod`, `inl`, `inr`) of finite-rank free
   presentations `(Fin rank →₀ R) →ₗ[R] M`. Over any ring `R`, the canonical diagram functor
   `Module.FiniteFreePresentation.diagram` into `ModuleCat R` and tautological cocone
   `Module.FiniteFreePresentation.targetCocone` exhibit `M` as the colimit of its finite free
   presentations (`isColimitTargetCocone`, `colimitLinearEquiv`).
3. **Ungraded Govorov–Lazard theorem**: over a commutative ring `R`, `Module.Flat.colimit` extends
   `TauCeti`'s `Module.Flat.of_isColimit` to `Limits.colimit F`, flatness of `M` makes
   `Module.FiniteFreePresentation R M` filtered (`exists_coeq_of_flat`, `instIsFiltered`,
   `filteredColimitLinearEquiv`), pulling back along a final functor from a nonempty directed
   poset yields an `R`-linear equivalence `directLimitLinearEquiv` (`pullbackTransition`,
   `instDirectedSystemPullback`, `pullbackLift`, `bijective_pullbackLift`), and
   `Module.Flat.iff_isFiltered_finiteFreePresentation`,
   `Module.Flat.iff_exists_filtered_colimit_finite_free`,
   `Module.Flat.iff_exists_directLimit_fin_finsupp`, and `Module.Flat.tfae_lazard` establish the
   four-way Govorov–Lazard characterization.
4. **Non-free flat and non-flat integer witnesses**: `Module.not_free_int_of_two_divisible` proves
   that no nontrivial `2`-divisible `ℤ`-module is free, furnishing the non-free flat witnesses `ℚ`
   and `Localization.Away (2 : ℤ)` (`Module.not_free_int_rat`, `Module.flat_int_rat`,
   `Module.isFiltered_finiteFreePresentation_int_rat`, `Module.nontrivial_localizationAway_two`,
   `Module.flat_int_localizationAway_two`, `Module.not_free_int_localizationAway_two`,
   `Module.isFiltered_finiteFreePresentation_int_localizationAway_two`,
   `Module.exists_nontrivial_flat_not_free_int`) alongside the non-flat torsion witness `ℤ / 2ℤ`
   (`Module.not_flat_int_quot_two`, `Module.not_isFiltered_finiteFreePresentation_int_quot_two`).

## Main declarations

* `Module.Flat.directLimit`, `Module.Flat.of_directLimit_linearEquiv`: flatness of directed-poset
  direct limits of flat modules over a commutative semiring.
* `Module.FiniteFreePresentation`, `Module.FiniteFreePresentation.Hom`,
  `Module.FiniteFreePresentation.diagram`, `Module.FiniteFreePresentation.targetCocone`: the
  category of finite free presentations over `M` and its canonical `ModuleCat R` diagram and cocone.
* `Module.FiniteFreePresentation.isColimitTargetCocone`,
  `Module.FiniteFreePresentation.colimitLinearEquiv`: universal colimit property of `targetCocone`
  and induced `R`-linear equivalence `Limits.colimit (diagram R M) ≃ₗ[R] M`.
* `Module.Flat.colimit`, `Module.FiniteFreePresentation.exists_coeq_of_flat`,
  `Module.FiniteFreePresentation.instIsFiltered`,
  `Module.FiniteFreePresentation.filteredColimitLinearEquiv`,
  `Module.FiniteFreePresentation.directLimitLinearEquiv`: filteredness of
  `Module.FiniteFreePresentation R M` for flat `M` and pullback along final directed posets.
* `Module.Flat.iff_isFiltered_finiteFreePresentation`,
  `Module.Flat.iff_exists_filtered_colimit_finite_free`,
  `Module.Flat.iff_exists_directLimit_fin_finsupp`, `Module.Flat.tfae_lazard`: the ungraded
  Govorov–Lazard equivalences.
* `Module.not_free_int_of_two_divisible`, `Module.exists_nontrivial_flat_not_free_int`,
  `Module.not_isFiltered_finiteFreePresentation_int_quot_two`: non-free flat and non-flat `ℤ`-module
  witnesses.
-/

@[expose] public section

section DirectLimitFlatness

open TensorProduct

variable {R : Type*} [CommSemiring R] {ι : Type*} [Preorder ι] [DecidableEq ι]

namespace Module.Flat

/-- Over a commutative semiring `R`, the direct limit of a directed system of flat `R`-modules over
a directed preorder `ι` is flat over `R`. -/
instance directLimit {G : ι → Type*}
    [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)]
    (f : ∀ i j, i ≤ j → G i →ₗ[R] G j) [IsDirectedOrder ι] [DirectedSystem G (f · · ·)]
    [∀ i, Module.Flat R (G i)] :
    Module.Flat R (Module.DirectLimit G f) := by
  rw [Module.Flat.iff_lTensor_injectiveₛ]
  intro P _ _ N
  let tA := TensorProduct.directLimitLeft f N
  let tB := TensorProduct.directLimitLeft f P
  let nat : ∀ i j (h : i ≤ j),
      N.subtype.lTensor (G j) ∘ₗ (f i j h).rTensor N =
        (f i j h).rTensor P ∘ₗ N.subtype.lTensor (G i) :=
    fun _ _ _ ↦ by ext g n; simp
  have hcomp : tB.toLinearMap ∘ₗ N.subtype.lTensor (Module.DirectLimit G f) =
      Module.DirectLimit.map (fun i ↦ N.subtype.lTensor (G i)) nat ∘ₗ tA.toLinearMap := by
    refine TensorProduct.ext (LinearMap.ext fun m ↦ LinearMap.ext fun n ↦ ?_)
    cases isEmpty_or_nonempty ι
    · exact Subsingleton.elim _ _
    · induction m using Module.DirectLimit.induction_on with
      | ih i g => simp [tA, tB]
  have hinj_map : Function.Injective
      (Module.DirectLimit.map (fun i ↦ N.subtype.lTensor (G i)) nat) :=
    PaperLib.Module.DirectLimit.map_injective _ nat fun i ↦
      Module.Flat.lTensor_preserves_injective_linearMap N.subtype N.injective_subtype
  intro x y hxy
  have hxy' : (tB.toLinearMap ∘ₗ N.subtype.lTensor (Module.DirectLimit G f)) x =
      (tB.toLinearMap ∘ₗ N.subtype.lTensor (Module.DirectLimit G f)) y := by
    simp [hxy]
  rw [hcomp] at hxy'
  exact tA.injective (hinj_map hxy')

end Module.Flat

/-- Any `R`-module linearly equivalent to a directed-poset direct limit of flat `R`-modules over a
commutative semiring `R` is flat over `R`. -/
theorem Module.Flat.of_directLimit_linearEquiv {M : Type*} [AddCommMonoid M] [Module R M]
    {G : ι → Type*} [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)]
    (f : ∀ i j, i ≤ j → G i →ₗ[R] G j) [IsDirectedOrder ι] [DirectedSystem G (f · · ·)]
    [∀ i, Module.Flat R (G i)] (e : Module.DirectLimit G f ≃ₗ[R] M) :
    Module.Flat R M :=
  Module.Flat.of_linearEquiv e.symm

end DirectLimitFlatness

section PresentationCategory

open CategoryTheory

universe u v w

/-- A finite free presentation over an `R`-module `M` consists of a natural number `rank : ℕ` and
an `R`-linear homomorphism `(Fin rank →₀ R) →ₗ[R] M`. -/
structure Module.FiniteFreePresentation (R : Type u) [Semiring R]
    (M : Type v) [AddCommMonoid M] [Module R M] : Type (max u v) where
  /-- The finite rank `n : ℕ` of the free domain `Fin rank →₀ R`. -/
  rank : ℕ
  /-- The presenting `R`-linear homomorphism `(Fin rank →₀ R) →ₗ[R] M`. -/
  hom : (Fin rank →₀ R) →ₗ[R] M

namespace Module.FiniteFreePresentation

section Semiring

variable {R : Type u} [Semiring R] {M : Type v} [AddCommMonoid M] [Module R M]

/-- A morphism of finite free presentations `P → Q` over `M` is an `R`-linear map between the
underlying finite free modules making the triangle over `M` commute. -/
@[ext]
structure Hom (P Q : FiniteFreePresentation R M) : Type u where
  /-- The underlying `R`-linear map from `Fin P.rank →₀ R` to `Fin Q.rank →₀ R`. -/
  linearMap : (Fin P.rank →₀ R) →ₗ[R] (Fin Q.rank →₀ R)
  /-- Commutativity of the triangle `Q.hom.comp linearMap = P.hom`. -/
  comm : Q.hom.comp linearMap = P.hom

/-- Category structure on `Module.FiniteFreePresentation R M` via commutative triangles over `M`. -/
noncomputable instance instCategory : Category.{u} (FiniteFreePresentation R M) where
  Hom := Hom
  id P := { linearMap := LinearMap.id, comm := LinearMap.comp_id P.hom }
  comp u v :=
    { linearMap := v.linearMap.comp u.linearMap
      comm := by rw [← LinearMap.comp_assoc, v.comm, u.comm] }

/-- Two morphisms in `Module.FiniteFreePresentation R M` are equal if their underlying `R`-linear
maps coincide. -/
@[ext]
lemma hom_ext {P Q : FiniteFreePresentation R M} {u v : P ⟶ Q}
    (h : u.linearMap = v.linearMap) : u = v :=
  Hom.ext h

/-- The underlying `R`-linear map of the identity morphism `𝟙 P` is `LinearMap.id`. -/
@[simp, grind =]
lemma id_linearMap (P : FiniteFreePresentation R M) :
    (𝟙 P : P ⟶ P).linearMap = LinearMap.id := rfl

/-- The underlying `R`-linear map of a composite morphism `u ≫ v` is `v.linearMap.comp u.linearMap`.
-/
@[simp, grind =]
lemma comp_linearMap {P Q W : FiniteFreePresentation R M} (u : P ⟶ Q) (v : Q ⟶ W) :
    (u ≫ v).linearMap = v.linearMap.comp u.linearMap := rfl

/-- Pointwise commutativity of a morphism `u : P ⟶ Q` with the presenting maps into `M`. -/
@[simp]
lemma hom_comp_linearMap_apply {P Q : FiniteFreePresentation R M} (u : P ⟶ Q)
    (x : Fin P.rank →₀ R) : Q.hom (u.linearMap x) = P.hom x :=
  DFunLike.congr_fun u.comm x

variable (R M) in
/-- The zero presentation `0 : (Fin n →₀ R) →ₗ[R] M` of rank `n`. -/
noncomputable def zero (n : ℕ) : FiniteFreePresentation R M where
  rank := n
  hom := 0

/-- Definitional expansion of `Module.FiniteFreePresentation.zero`. -/
lemma zero_def (n : ℕ) : zero R M n = ⟨n, 0⟩ := rfl

/-- The rank of `zero R M n` is `n`. -/
@[simp, grind =]
lemma zero_rank (n : ℕ) : (zero R M n).rank = n := rfl

/-- The presenting map of `zero R M n` is `0`. -/
@[simp, grind =]
lemma zero_hom (n : ℕ) : (zero R M n).hom = 0 := rfl

/-- `Module.FiniteFreePresentation R M` is inhabited by the rank-`0` zero presentation. -/
noncomputable instance instInhabited : Inhabited (FiniteFreePresentation R M) := ⟨zero R M 0⟩

variable (R) in
/-- The rank-`1` presentation `(Fin 1 →₀ R) →ₗ[R] M` sending the single basis generator to
`m : M`. -/
noncomputable def single (m : M) : FiniteFreePresentation R M where
  rank := 1
  hom := Finsupp.linearCombination R fun _ : Fin 1 ↦ m

/-- Definitional expansion of `Module.FiniteFreePresentation.single`. -/
lemma single_def (m : M) :
    single R m = ⟨1, Finsupp.linearCombination R fun _ : Fin 1 ↦ m⟩ := rfl

-- Not `@[simp]`: rewriting `(single R m).rank` inside implicit `DFunLike.coe` types breaks `simpNF`
-- on `single_hom_singleGen` and `singleHom_linearMap_singleGen`.
/-- The rank of `single R m` is `1`. -/
@[grind =]
lemma single_rank (m : M) : (single R m).rank = 1 := rfl

/-- The presenting map of `single R m` is `Finsupp.linearCombination R (fun _ : Fin 1 ↦ m)`. -/
lemma single_hom (m : M) :
    (single R m).hom = Finsupp.linearCombination R fun _ : Fin 1 ↦ m := rfl

variable (R) in
/-- The canonical basis generator `Finsupp.single 0 1` in `Fin (single R m).rank →₀ R`. -/
noncomputable def singleGen (m : M) : Fin (single R m).rank →₀ R :=
  Finsupp.single (0 : Fin 1) 1

/-- Definitional expansion of `Module.FiniteFreePresentation.singleGen`. -/
lemma singleGen_def (m : M) : singleGen R m = Finsupp.single (0 : Fin 1) 1 := rfl

/-- Evaluating the presenting map of `single R m` on `singleGen R m` yields `m`. -/
@[simp, grind =]
lemma single_hom_singleGen (m : M) :
    (single R m).hom (singleGen R m) = m :=
  (Finsupp.linearCombination_single R (v := fun _ : Fin 1 ↦ m) (1 : R) (0 : Fin 1)).trans
    (one_smul R m)

/-- For any presentation `P` and vector `x : Fin P.rank →₀ R`, the canonical morphism from
`single R (P.hom x)` to `P` sending `singleGen R (P.hom x)` to `x`. -/
noncomputable def singleHom (P : FiniteFreePresentation R M) (x : Fin P.rank →₀ R) :
    single R (P.hom x) ⟶ P where
  linearMap := Finsupp.linearCombination R fun _ : Fin 1 ↦ x
  comm := by
    change P.hom.comp (Finsupp.linearCombination R fun _ : Fin 1 ↦ x) =
      Finsupp.linearCombination R fun _ : Fin 1 ↦ P.hom x
    apply Finsupp.lhom_ext
    intro _ _
    simp

/-- Definitional expansion of `Module.FiniteFreePresentation.singleHom`. -/
lemma singleHom_def (P : FiniteFreePresentation R M) (x : Fin P.rank →₀ R) :
    singleHom P x = ⟨Finsupp.linearCombination R (fun _ : Fin 1 ↦ x), (singleHom P x).comm⟩ := rfl

/-- The underlying `R`-linear map of `singleHom P x` sends the single generator to `x`. -/
lemma singleHom_linearMap (P : FiniteFreePresentation R M) (x : Fin P.rank →₀ R) :
    (singleHom P x).linearMap = Finsupp.linearCombination R fun _ : Fin 1 ↦ x := rfl

/-- Applying `(singleHom P x).linearMap` to `singleGen R (P.hom x)` recovers `x`. -/
@[simp, grind =]
lemma singleHom_linearMap_singleGen (P : FiniteFreePresentation R M) (x : Fin P.rank →₀ R) :
    (singleHom P x).linearMap (singleGen R (P.hom x)) = x :=
  (Finsupp.linearCombination_single R (v := fun _ : Fin 1 ↦ x) (1 : R) (0 : Fin 1)).trans
    (one_smul R x)

variable (R) in
/-- Canonical `R`-linear equivalence between `(Fin m →₀ R) × (Fin n →₀ R)` and
`Fin (m + n) →₀ R`. -/
noncomputable def prodEquivAdd (m n : ℕ) :
    ((Fin m →₀ R) × (Fin n →₀ R)) ≃ₗ[R] (Fin (m + n) →₀ R) :=
  (Finsupp.sumFinsuppLEquivProdFinsupp R).symm.trans (Finsupp.domLCongr finSumFinEquiv)

/-- Definitional expansion of `Module.FiniteFreePresentation.prodEquivAdd`. -/
lemma prodEquivAdd_def (m n : ℕ) :
    prodEquivAdd R m n =
      (Finsupp.sumFinsuppLEquivProdFinsupp R).symm.trans (Finsupp.domLCongr finSumFinEquiv) := rfl

/-- Binary direct sum of two finite free presentations `P` and `Q` over `M`, of rank
`P.rank + Q.rank`. -/
noncomputable def coprod (P Q : FiniteFreePresentation R M) : FiniteFreePresentation R M where
  rank := P.rank + Q.rank
  hom := (P.hom.coprod Q.hom).comp (prodEquivAdd R P.rank Q.rank).symm.toLinearMap

/-- Definitional expansion of `Module.FiniteFreePresentation.coprod`. -/
lemma coprod_def (P Q : FiniteFreePresentation R M) :
    P.coprod Q =
      ⟨P.rank + Q.rank,
        (P.hom.coprod Q.hom).comp (prodEquivAdd R P.rank Q.rank).symm.toLinearMap⟩ := rfl

/-- The rank of `P.coprod Q` is `P.rank + Q.rank`. -/
@[simp, grind =]
lemma coprod_rank (P Q : FiniteFreePresentation R M) :
    (P.coprod Q).rank = P.rank + Q.rank := rfl

/-- The presenting map of `P.coprod Q` is `(P.hom.coprod Q.hom)` composed with
`(prodEquivAdd R P.rank Q.rank).symm`. -/
lemma coprod_hom (P Q : FiniteFreePresentation R M) :
    (P.coprod Q).hom =
      (P.hom.coprod Q.hom).comp (prodEquivAdd R P.rank Q.rank).symm.toLinearMap := rfl

/-- Left canonical inclusion morphism `P ⟶ P.coprod Q` in `Module.FiniteFreePresentation R M`. -/
noncomputable def inl (P Q : FiniteFreePresentation R M) : P ⟶ P.coprod Q where
  linearMap := (prodEquivAdd R P.rank Q.rank).toLinearMap.comp
    (LinearMap.inl R (Fin P.rank →₀ R) (Fin Q.rank →₀ R))
  comm := by ext x; simp [coprod_hom]

/-- Definitional expansion of `Module.FiniteFreePresentation.inl`. -/
lemma inl_def (P Q : FiniteFreePresentation R M) :
    P.inl Q =
      ⟨(prodEquivAdd R P.rank Q.rank).toLinearMap.comp
        (LinearMap.inl R (Fin P.rank →₀ R) (Fin Q.rank →₀ R)), (P.inl Q).comm⟩ := rfl

/-- The underlying `R`-linear map of `P.inl Q`. -/
lemma inl_linearMap (P Q : FiniteFreePresentation R M) :
    (P.inl Q).linearMap =
      (prodEquivAdd R P.rank Q.rank).toLinearMap.comp
        (LinearMap.inl R (Fin P.rank →₀ R) (Fin Q.rank →₀ R)) := rfl

/-- Commutativity of `P.inl Q` with the presenting maps of `P` and `P.coprod Q`. -/
lemma inl_comm (P Q : FiniteFreePresentation R M) :
    (P.coprod Q).hom.comp (P.inl Q).linearMap = P.hom :=
  (P.inl Q).comm

/-- Right canonical inclusion morphism `Q ⟶ P.coprod Q` in `Module.FiniteFreePresentation R M`. -/
noncomputable def inr (P Q : FiniteFreePresentation R M) : Q ⟶ P.coprod Q where
  linearMap := (prodEquivAdd R P.rank Q.rank).toLinearMap.comp
    (LinearMap.inr R (Fin P.rank →₀ R) (Fin Q.rank →₀ R))
  comm := by ext x; simp [coprod_hom]

/-- Definitional expansion of `Module.FiniteFreePresentation.inr`. -/
lemma inr_def (P Q : FiniteFreePresentation R M) :
    P.inr Q =
      ⟨(prodEquivAdd R P.rank Q.rank).toLinearMap.comp
        (LinearMap.inr R (Fin P.rank →₀ R) (Fin Q.rank →₀ R)), (P.inr Q).comm⟩ := rfl

/-- The underlying `R`-linear map of `P.inr Q`. -/
lemma inr_linearMap (P Q : FiniteFreePresentation R M) :
    (P.inr Q).linearMap =
      (prodEquivAdd R P.rank Q.rank).toLinearMap.comp
        (LinearMap.inr R (Fin P.rank →₀ R) (Fin Q.rank →₀ R)) := rfl

/-- Commutativity of `P.inr Q` with the presenting maps of `Q` and `P.coprod Q`. -/
lemma inr_comm (P Q : FiniteFreePresentation R M) :
    (P.coprod Q).hom.comp (P.inr Q).linearMap = Q.hom :=
  (P.inr Q).comm

/-- Transition maps between finite free `R`-modules `Fin (F.obj a).rank →₀ R` obtained by pulling
back `Module.FiniteFreePresentation R M` along a functor `F` from a preordered type `α`. -/
noncomputable def pullbackTransition {α : Type w} [Preorder α]
    (F : α ⥤ FiniteFreePresentation R M) (a b : α) (hab : a ≤ b) :
    (Fin (F.obj a).rank →₀ R) →ₗ[R] (Fin (F.obj b).rank →₀ R) :=
  (F.map (homOfLE hab)).linearMap

/-- Definitional expansion of `Module.FiniteFreePresentation.pullbackTransition`. -/
lemma pullbackTransition_def {α : Type w} [Preorder α]
    (F : α ⥤ FiniteFreePresentation R M) (a b : α) (hab : a ≤ b) :
    pullbackTransition F a b hab = (F.map (homOfLE hab)).linearMap := rfl

/-- Evaluating `pullbackTransition F a b hab` on `x` equals `(F.map (homOfLE hab)).linearMap x`. -/
@[simp, grind =]
lemma pullbackTransition_apply {α : Type w} [Preorder α]
    (F : α ⥤ FiniteFreePresentation R M) (a b : α) (hab : a ≤ b)
    (x : Fin (F.obj a).rank →₀ R) :
    pullbackTransition F a b hab x = (F.map (homOfLE hab)).linearMap x := rfl

/-- `pullbackTransition F` forms a `DirectedSystem` of finite free `R`-modules. -/
instance instDirectedSystemPullback {α : Type w} [Preorder α]
    (F : α ⥤ FiniteFreePresentation R M) :
    DirectedSystem (fun a ↦ Fin (F.obj a).rank →₀ R) (pullbackTransition F · · ·) where
  map_self a x := by
    have hid : homOfLE (le_refl a) = 𝟙 a := rfl
    rw [pullbackTransition_apply, hid, F.map_id, id_linearMap, LinearMap.id_apply]
  map_map c b a hab hbc x := by
    have hcomp : homOfLE (hab.trans hbc) = homOfLE hab ≫ homOfLE hbc := rfl
    rw [pullbackTransition_apply F a c, hcomp, F.map_comp, comp_linearMap, LinearMap.comp_apply,
      ← pullbackTransition_apply, ← pullbackTransition_apply]

/-- The canonical `R`-linear map out of `Module.DirectLimit` of the pulled-back finite free
modules along `F : α ⥤ FiniteFreePresentation R M` into `M`. -/
noncomputable def pullbackLift {α : Type w} [Preorder α] [DecidableEq α]
    (F : α ⥤ FiniteFreePresentation R M) :
    Module.DirectLimit (fun a ↦ Fin (F.obj a).rank →₀ R) (pullbackTransition F) →ₗ[R] M :=
  Module.DirectLimit.lift R α (fun a ↦ Fin (F.obj a).rank →₀ R) (pullbackTransition F)
    (fun a ↦ (F.obj a).hom)
    (fun _ _ hab x ↦ hom_comp_linearMap_apply (F.map (homOfLE hab)) x)

/-- Definitional expansion of `Module.FiniteFreePresentation.pullbackLift`. -/
lemma pullbackLift_def {α : Type w} [Preorder α] [DecidableEq α]
    (F : α ⥤ FiniteFreePresentation R M) :
    pullbackLift F =
      Module.DirectLimit.lift R α (fun a ↦ Fin (F.obj a).rank →₀ R) (pullbackTransition F)
        (fun a ↦ (F.obj a).hom)
        (fun _ _ hab x ↦ hom_comp_linearMap_apply (F.map (homOfLE hab)) x) := rfl

/-- Evaluating `pullbackLift F` on a direct-limit generator `Module.DirectLimit.of _ _ _ _ a x`
recovers `(F.obj a).hom x`. -/
@[simp]
lemma pullbackLift_of {α : Type w} [Preorder α] [DecidableEq α]
    (F : α ⥤ FiniteFreePresentation R M) (a : α) (x : Fin (F.obj a).rank →₀ R) :
    pullbackLift F
      (Module.DirectLimit.of R α (fun b ↦ Fin (F.obj b).rank →₀ R) (pullbackTransition F) a x) =
      (F.obj a).hom x :=
  Module.DirectLimit.lift_of (G := fun b ↦ Fin (F.obj b).rank →₀ R)
    (f := pullbackTransition F) _ _ x

/-- When `α` is a nonempty directed preorder and `F : α ⥤ FiniteFreePresentation R M` is final,
`pullbackLift F` is bijective. -/
theorem bijective_pullbackLift {α : Type w} [Preorder α] [IsDirectedOrder α]
    [Nonempty α] [DecidableEq α] (F : α ⥤ FiniteFreePresentation R M) [F.Final] :
    Function.Bijective (pullbackLift F) := by
  refine ⟨?_, ?_⟩
  · intro z₁ z₂ hz
    obtain ⟨a, x, y, rfl, rfl⟩ := Module.DirectLimit.exists_of₂ z₁ z₂
    simp only [pullbackLift_of] at hz
    let s : single R ((F.obj a).hom x) ⟶ F.obj a := singleHom (F.obj a) x
    let s' : single R ((F.obj a).hom x) ⟶ F.obj a :=
      { linearMap := Finsupp.linearCombination R fun _ : Fin 1 ↦ y
        comm := by
          change (F.obj a).hom.comp (Finsupp.linearCombination R fun _ : Fin 1 ↦ y) =
            Finsupp.linearCombination R fun _ : Fin 1 ↦ (F.obj a).hom x
          apply Finsupp.lhom_ext
          intro _ _
          simp [hz] }
    obtain ⟨b, t, hcoeq⟩ := Functor.Final.exists_coeq F s s'
    have hab : a ≤ b := leOfHom t
    have ht : t = homOfLE hab := rfl
    rw [ht] at hcoeq
    have hfx : pullbackTransition F a b hab x = pullbackTransition F a b hab y := by
      have happ :=
        DFunLike.congr_fun (congrArg Hom.linearMap hcoeq) (singleGen R ((F.obj a).hom x))
      simp only [comp_linearMap, LinearMap.coe_comp, Function.comp_apply,
        s, singleHom_linearMap_singleGen, ← pullbackTransition_apply] at happ
      have hs' : s'.linearMap (singleGen R ((F.obj a).hom x)) = y :=
        (Finsupp.linearCombination_single R (v := fun _ : Fin 1 ↦ y) (1 : R) (0 : Fin 1)).trans
          (one_smul R y)
      rwa [hs'] at happ
    rw [← Module.DirectLimit.of_f (R := R) (G := fun c ↦ Fin (F.obj c).rank →₀ R)
      (f := pullbackTransition F) (hij := hab) (x := x), hfx, Module.DirectLimit.of_f]
  · intro m
    obtain ⟨a, ⟨u⟩⟩ := ((Functor.final_iff_of_isFiltered F).mp inferInstance).1 (single R m)
    refine ⟨Module.DirectLimit.of R α (fun b ↦ Fin (F.obj b).rank →₀ R) (pullbackTransition F)
      a (u.linearMap (singleGen R m)), ?_⟩
    simp

/-- Given a final functor `F : α ⥤ FiniteFreePresentation R M` from a nonempty directed preorder
`α`, the canonical `R`-linear equivalence between `Module.DirectLimit` of the pulled-back finite
free modules and `M`. -/
noncomputable def directLimitLinearEquiv {α : Type w} [Preorder α] [IsDirectedOrder α]
    [Nonempty α] [DecidableEq α] (F : α ⥤ FiniteFreePresentation R M) [F.Final] :
    Module.DirectLimit (fun a ↦ Fin (F.obj a).rank →₀ R) (pullbackTransition F) ≃ₗ[R] M :=
  LinearEquiv.ofBijective (pullbackLift F) (bijective_pullbackLift F)

/-- Definitional expansion of `Module.FiniteFreePresentation.directLimitLinearEquiv`. -/
lemma directLimitLinearEquiv_def {α : Type w} [Preorder α] [IsDirectedOrder α]
    [Nonempty α] [DecidableEq α] (F : α ⥤ FiniteFreePresentation R M) [F.Final] :
    directLimitLinearEquiv F =
      LinearEquiv.ofBijective (pullbackLift F) (bijective_pullbackLift F) := rfl

/-- Evaluating `directLimitLinearEquiv F` on a direct-limit generator at stage `a` yields
`(F.obj a).hom x`. -/
@[simp]
lemma directLimitLinearEquiv_of_apply {α : Type w} [Preorder α] [IsDirectedOrder α]
    [Nonempty α] [DecidableEq α] (F : α ⥤ FiniteFreePresentation R M) [F.Final]
    (a : α) (x : Fin (F.obj a).rank →₀ R) :
    directLimitLinearEquiv F
      (Module.DirectLimit.of R α (fun b ↦ Fin (F.obj b).rank →₀ R) (pullbackTransition F) a x) =
      (F.obj a).hom x := by
  simp [directLimitLinearEquiv_def]

end Semiring

section RingColimit

variable (R M : Type u) [Ring R] [AddCommGroup M] [Module R M]

/-- The canonical diagram functor sending each finite free presentation `(n, h)` over `M` to its
domain `Fin n →₀ R` in `ModuleCat R`. -/
noncomputable def diagram : FiniteFreePresentation R M ⥤ ModuleCat.{u} R where
  obj P := ModuleCat.of R (Fin P.rank →₀ R)
  map u := ModuleCat.ofHom u.linearMap

/-- Definitional expansion of `Module.FiniteFreePresentation.diagram`. -/
lemma diagram_def :
    diagram R M =
      { obj := fun P ↦ ModuleCat.of R (Fin P.rank →₀ R)
        map := fun u ↦ ModuleCat.ofHom u.linearMap } := rfl

/-- On objects, `diagram R M` maps a presentation `P` to `ModuleCat.of R (Fin P.rank →₀ R)`. -/
@[simp, grind =]
lemma diagram_obj (P : FiniteFreePresentation R M) :
    (diagram R M).obj P = ModuleCat.of R (Fin P.rank →₀ R) := rfl

/-- On morphisms, `diagram R M` maps `u : P ⟶ Q` to `ModuleCat.ofHom u.linearMap`. -/
@[simp, grind =]
lemma diagram_map {P Q : FiniteFreePresentation R M} (u : P ⟶ Q) :
    (diagram R M).map u = ModuleCat.ofHom u.linearMap := rfl

/-- Every object in the image of `Module.FiniteFreePresentation.diagram` is a free `R`-module. -/
instance instFreeDiagramObj (P : FiniteFreePresentation R M) :
    Module.Free R ((diagram R M).obj P) :=
  inferInstanceAs (Module.Free R (Fin P.rank →₀ R))

/-- Every object in the image of `Module.FiniteFreePresentation.diagram` is a finitely generated
`R`-module. -/
instance instFiniteDiagramObj (P : FiniteFreePresentation R M) :
    Module.Finite R ((diagram R M).obj P) :=
  inferInstanceAs (Module.Finite R (Fin P.rank →₀ R))

/-- The tautological cocone with vertex `M` over `Module.FiniteFreePresentation.diagram R M`. -/
noncomputable def targetCocone : Limits.Cocone (diagram R M) where
  pt := ModuleCat.of R M
  ι :=
    { app := fun P ↦ ModuleCat.ofHom P.hom
      naturality := fun _ _ u ↦ by ext x; exact hom_comp_linearMap_apply u x }

/-- Definitional expansion of `Module.FiniteFreePresentation.targetCocone`. -/
lemma targetCocone_def :
    targetCocone R M =
      { pt := ModuleCat.of R M
        ι :=
          { app := fun P ↦ ModuleCat.ofHom P.hom
            naturality := (targetCocone R M).ι.naturality } } := rfl

/-- The cocone point of `targetCocone R M` is `ModuleCat.of R M`. -/
@[simp, grind =]
lemma targetCocone_pt : (targetCocone R M).pt = ModuleCat.of R M := rfl

/-- The `P`-th cocone leg of `targetCocone R M` is `ModuleCat.ofHom P.hom`. -/
@[simp, grind =]
lemma targetCocone_ι_app (P : FiniteFreePresentation R M) :
    (targetCocone R M).ι.app P = ModuleCat.ofHom P.hom := rfl

variable {R M} in
private lemma cocone_app_eq_single_app (s : Limits.Cocone (diagram R M))
    (P : FiniteFreePresentation R M) (x : Fin P.rank →₀ R) :
    (s.ι.app P).hom x = (s.ι.app (single R (P.hom x))).hom (singleGen R (P.hom x)) :=
  (congrArg (s.ι.app P).hom (singleHom_linearMap_singleGen P x).symm).trans <|
    DFunLike.congr_fun
      ((ModuleCat.hom_comp ((diagram R M).map (singleHom P x)) (s.ι.app P)).symm.trans
        (ModuleCat.hom_ext_iff.mp (s.w (singleHom P x))))
      (singleGen R (P.hom x))

/-- For every `R`-module `M` over a ring `R`, `Module.FiniteFreePresentation.targetCocone R M` is a
colimit cocone in `ModuleCat R`. -/
noncomputable def isColimitTargetCocone : Limits.IsColimit (targetCocone R M) where
  desc s := ModuleCat.ofHom
    { toFun := fun m ↦ (s.ι.app (single R m)).hom (singleGen R m)
      map_add' := fun m₁ m₂ ↦ by
        let P := coprod (single R m₁) (single R m₂)
        let x₁ := (inl (single R m₁) (single R m₂)).linearMap (singleGen R m₁)
        let x₂ := (inr (single R m₁) (single R m₂)).linearMap (singleGen R m₂)
        have hx₁ : P.hom x₁ = m₁ :=
          (hom_comp_linearMap_apply (inl _ _) _).trans (single_hom_singleGen m₁)
        have hx₂ : P.hom x₂ = m₂ :=
          (hom_comp_linearMap_apply (inr _ _) _).trans (single_hom_singleGen m₂)
        have hx12 : P.hom (x₁ + x₂) = m₁ + m₂ :=
          (P.hom.map_add x₁ x₂).trans (congrArg₂ _ hx₁ hx₂)
        let φ : M → s.pt := fun m ↦ (s.ι.app (single R m)).hom (singleGen R m)
        change φ (m₁ + m₂) = φ m₁ + φ m₂
        calc
          φ (m₁ + m₂) = φ (P.hom (x₁ + x₂)) := congrArg φ hx12.symm
          _ = (s.ι.app P).hom (x₁ + x₂) := (cocone_app_eq_single_app s P (x₁ + x₂)).symm
          _ = (s.ι.app P).hom x₁ + (s.ι.app P).hom x₂ := (s.ι.app P).hom.map_add x₁ x₂
          _ = φ (P.hom x₁) + φ (P.hom x₂) :=
            congrArg₂ _ (cocone_app_eq_single_app s P x₁) (cocone_app_eq_single_app s P x₂)
          _ = φ m₁ + φ m₂ := congrArg₂ _ (congrArg φ hx₁) (congrArg φ hx₂)
      map_smul' := fun r m ↦ by
        let P := single R m
        let x := r • singleGen R m
        have hx : P.hom x = r • m :=
          (P.hom.map_smul r (singleGen R m)).trans (congrArg (r • ·) (single_hom_singleGen m))
        let φ : M → s.pt := fun m' ↦ (s.ι.app (single R m')).hom (singleGen R m')
        change φ (r • m) = r • φ m
        calc
          φ (r • m) = φ (P.hom x) := congrArg φ hx.symm
          _ = (s.ι.app P).hom x := (cocone_app_eq_single_app s P x).symm
          _ = r • (s.ι.app P).hom (singleGen R m) := (s.ι.app P).hom.map_smul r (singleGen R m)
          _ = r • φ m := rfl }
  fac s P := by ext x; exact (cocone_app_eq_single_app s P x).symm
  uniq s g hg :=
    ModuleCat.hom_ext <| LinearMap.ext fun m : M ↦
      (congrArg g.hom (single_hom_singleGen m).symm).trans <|
        DFunLike.congr_fun
          ((ModuleCat.hom_comp ((targetCocone R M).ι.app (single R m)) g).symm.trans
            (ModuleCat.hom_ext_iff.mp (hg (single R m))))
          (singleGen R m)

/-- Canonical `R`-linear equivalence between `Limits.colimit (diagram R M)` and `M`. -/
noncomputable def colimitLinearEquiv :
    (Limits.colimit (diagram R M) : ModuleCat.{u} R) ≃ₗ[R] M :=
  ((Limits.colimit.isColimit (diagram R M)).coconePointUniqueUpToIso
    (isColimitTargetCocone R M)).toLinearEquiv

/-- Definitional expansion of `Module.FiniteFreePresentation.colimitLinearEquiv`. -/
lemma colimitLinearEquiv_def :
    colimitLinearEquiv R M =
      ((Limits.colimit.isColimit (diagram R M)).coconePointUniqueUpToIso
        (isColimitTargetCocone R M)).toLinearEquiv := rfl

-- Not `@[simp]`: `diagram_obj` simplifies the implicit domain of `ModuleCat.Hom.hom` (`simpNF`).
/-- Evaluating `colimitLinearEquiv R M` on the colimit leg image of `x : Fin P.rank →₀ R` at a
presentation `P` returns `P.hom x`. -/
@[grind =]
lemma colimitLinearEquiv_ι_apply (P : FiniteFreePresentation R M) (x : Fin P.rank →₀ R) :
    colimitLinearEquiv R M ((Limits.colimit.ι (diagram R M) P).hom x) = P.hom x := by
  have h := (Limits.colimit.isColimit (diagram R M)).comp_coconePointUniqueUpToIso_hom
    (isColimitTargetCocone R M) P
  exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp h) x

/-- The inverse of `colimitLinearEquiv R M` sends `m : M` to the colimit leg image of
`singleGen R m` in the rank-one presentation `single R m`. -/
@[simp]
lemma colimitLinearEquiv_symm_apply (m : M) :
    (colimitLinearEquiv R M).symm m =
      (Limits.colimit.ι (diagram R M) (single R m)).hom (singleGen R m) := by
  apply (colimitLinearEquiv R M).injective
  rw [LinearEquiv.apply_symm_apply, colimitLinearEquiv_ι_apply, single_hom_singleGen]

end RingColimit

end Module.FiniteFreePresentation

end PresentationCategory

section UngradedLazard

open CategoryTheory Limits

universe u v

section FilteredPresentation

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

namespace Module.FiniteFreePresentation

/-- Over a flat `R`-module `M`, every pair of parallel morphisms `u, v : P ⟶ Q` in
`Module.FiniteFreePresentation R M` admits a coequalizing morphism `w : Q ⟶ W`. -/
theorem exists_coeq_of_flat [Module.Flat R M] {P Q : FiniteFreePresentation R M}
    (u v : P ⟶ Q) :
    ∃ (W : FiniteFreePresentation R M) (w : Q ⟶ W), u ≫ w = v ≫ w := by
  have hd : Q.hom ∘ₗ (u.linearMap - v.linearMap) = 0 := by
    rw [LinearMap.comp_sub, u.comm, v.comm, sub_self]
  obtain ⟨k, a, y, hya, had⟩ := Module.Flat.exists_factorization_of_comp_eq_zero_of_free hd
  refine ⟨⟨k, y⟩, ⟨a, hya.symm⟩, ?_⟩
  apply hom_ext
  apply LinearMap.ext
  intro x
  have hx := DFunLike.congr_fun had x
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply, map_sub,
    LinearMap.zero_apply, sub_eq_zero] at hx
  simpa using hx

/-- When `M` is a flat `R`-module over a commutative ring `R`, the canonical presentation category
`Module.FiniteFreePresentation R M` is filtered (`CategoryTheory.IsFiltered`). -/
instance instIsFiltered [Module.Flat R M] : IsFiltered (FiniteFreePresentation R M) where
  cocone_objs P Q := ⟨coprod P Q, inl P Q, inr P Q, trivial⟩
  cocone_maps _ _ u v := exists_coeq_of_flat u v
  nonempty := ⟨zero R M 0⟩

end Module.FiniteFreePresentation

end FilteredPresentation

section SmallColimit

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

/-- Over a commutative ring `R`, the colimit `Limits.colimit F` in `ModuleCat R` of a small
filtered diagram of flat `R`-modules is flat over `R`. -/
theorem Module.Flat.colimit {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ ModuleCat.{u} R) [∀ j : J, Module.Flat R (F.obj j)] :
    Module.Flat R (Limits.colimit F : ModuleCat.{u} R) :=
  Module.Flat.of_isColimit (Limits.colimit.isColimit F)

namespace Module.FiniteFreePresentation

variable (R M) in
/-- When `M` is flat over a commutative ring `R`, the explicit filtered colimit
`ModuleCat.FilteredColimits.colimit (diagram R M)` is canonically `R`-linearly equivalent to `M`. -/
noncomputable def filteredColimitLinearEquiv [Module.Flat R M] :
    (ModuleCat.FilteredColimits.colimit (diagram R M) : ModuleCat.{u} R) ≃ₗ[R] M :=
  ((ModuleCat.FilteredColimits.colimitCoconeIsColimit
    (diagram R M)).coconePointUniqueUpToIso (isColimitTargetCocone R M)).toLinearEquiv

/-- Definitional expansion of `Module.FiniteFreePresentation.filteredColimitLinearEquiv`. -/
lemma filteredColimitLinearEquiv_def [Module.Flat R M] :
    filteredColimitLinearEquiv R M =
      ((ModuleCat.FilteredColimits.colimitCoconeIsColimit
        (diagram R M)).coconePointUniqueUpToIso (isColimitTargetCocone R M)).toLinearEquiv := rfl

/-- Evaluating `filteredColimitLinearEquiv R M` on the filtered-colimit leg image of `x` at `P`
returns `P.hom x`. -/
@[grind =]
lemma filteredColimitLinearEquiv_apply [Module.Flat R M]
    (P : FiniteFreePresentation R M) (x : Fin P.rank →₀ R) :
    filteredColimitLinearEquiv R M
      ((ModuleCat.FilteredColimits.coconeMorphism (diagram R M) P).hom x) = P.hom x := by
  have h := (ModuleCat.FilteredColimits.colimitCoconeIsColimit
    (diagram R M)).comp_coconePointUniqueUpToIso_hom (isColimitTargetCocone R M) P
  exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp h) x

/-- The inverse of `filteredColimitLinearEquiv R M` sends `m : M` to the filtered-colimit leg image
of `singleGen R m` in `single R m`. -/
@[simp]
lemma filteredColimitLinearEquiv_symm_apply [Module.Flat R M] (m : M) :
    (filteredColimitLinearEquiv R M).symm m =
      (ModuleCat.FilteredColimits.coconeMorphism (diagram R M) (single R m)).hom
        (singleGen R m) := by
  apply (filteredColimitLinearEquiv R M).injective
  rw [LinearEquiv.apply_symm_apply, filteredColimitLinearEquiv_apply]; simp

end Module.FiniteFreePresentation

/-- An `R`-module `M` over a commutative ring `R` is flat if and only if its canonical finite free
presentation category `Module.FiniteFreePresentation R M` is filtered. -/
theorem Module.Flat.iff_isFiltered_finiteFreePresentation :
    Module.Flat R M ↔ IsFiltered (Module.FiniteFreePresentation R M) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦
    Module.Flat.of_isColimit (Module.FiniteFreePresentation.isColimitTargetCocone R M)⟩

/-- **Govorov–Lazard Theorem** (categorical filtered colimit form): an `R`-module `M` over a
commutative ring `R` is flat if and only if `M` is `R`-linearly equivalent to the colimit of a
small filtered diagram of finitely generated free `R`-modules in `ModuleCat R`. -/
theorem Module.Flat.iff_exists_filtered_colimit_finite_free :
    Module.Flat R M ↔
      ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ ModuleCat.{u} R),
        (∀ j : J, Module.Finite R (F.obj j) ∧ Module.Free R (F.obj j)) ∧
          Nonempty ((Limits.colimit F : ModuleCat.{u} R) ≃ₗ[R] M) := by
  refine ⟨fun _ ↦ ?_, ?_⟩
  · exact ⟨Module.FiniteFreePresentation R M, inferInstance, inferInstance,
      Module.FiniteFreePresentation.diagram R M,
      fun P ↦ ⟨inferInstance, inferInstance⟩,
      ⟨Module.FiniteFreePresentation.colimitLinearEquiv R M⟩⟩
  · rintro ⟨J, _, _, F, hfree, ⟨e⟩⟩
    have : ∀ j : J, Module.Flat R (F.obj j) := fun j ↦ by
      have := (hfree j).2
      infer_instance
    have : Module.Flat R (Limits.colimit F : ModuleCat.{u} R) := Module.Flat.colimit F
    exact Module.Flat.of_linearEquiv e.symm

/-- **Govorov–Lazard Theorem** (directed-poset `Module.DirectLimit` form): an `R`-module `M` over a
commutative ring `R` is flat if and only if `M` is `R`-linearly equivalent to the direct limit of a
nonempty directed system of finite free modules `Fin (n i) →₀ R`. -/
theorem Module.Flat.iff_exists_directLimit_fin_finsupp :
    Module.Flat R M ↔
      ∃ (ι : Type u) (_ : PartialOrder ι) (_ : IsDirectedOrder ι) (_ : Nonempty ι)
        (_ : DecidableEq ι) (n : ι → ℕ)
        (f : ∀ i j, i ≤ j → (Fin (n i) →₀ R) →ₗ[R] (Fin (n j) →₀ R))
        (_ : DirectedSystem (fun i ↦ Fin (n i) →₀ R) (f · · ·)),
          Nonempty (Module.DirectLimit (fun i ↦ Fin (n i) →₀ R) f ≃ₗ[R] M) := by
  refine ⟨fun _ ↦ ?_, ?_⟩
  · obtain ⟨α, hpo, hdir_rel, hne, F, hfinal⟩ :=
      IsFiltered.exists_directed (Module.FiniteFreePresentation R M)
    let _ : PartialOrder α := hpo
    have hdir : IsDirectedOrder α := ⟨hdir_rel.directed⟩
    let _ : Nonempty α := hne
    let _ : F.Final := hfinal
    classical
    exact ⟨α, hpo, hdir, hne, inferInstance, fun a ↦ (F.obj a).rank,
      Module.FiniteFreePresentation.pullbackTransition F,
      Module.FiniteFreePresentation.instDirectedSystemPullback F,
      ⟨Module.FiniteFreePresentation.directLimitLinearEquiv F⟩⟩
  · rintro ⟨ι, hpo, hdir, _, hdec, n, f, hsys, ⟨e⟩⟩
    let _ : PartialOrder ι := hpo
    let _ : IsDirectedOrder ι := hdir
    let _ : DecidableEq ι := hdec
    let _ : DirectedSystem (fun i ↦ Fin (n i) →₀ R) (f · · ·) := hsys
    exact Module.Flat.of_directLimit_linearEquiv f e

variable (R M) in
/-- **Govorov–Lazard Theorem** (`List.TFAE` combined form): for an `R`-module `M` over a
commutative ring `R`, flatness of `M`, filteredness of `Module.FiniteFreePresentation R M`,
filtered colimit presentation by finitely generated free `R`-modules, and directed-poset
`Module.DirectLimit` presentation by finite free modules `Fin (n i) →₀ R` are all equivalent. -/
theorem Module.Flat.tfae_lazard :
    List.TFAE [
      Module.Flat R M,
      IsFiltered (Module.FiniteFreePresentation R M),
      ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ ModuleCat.{u} R),
        (∀ j : J, Module.Finite R (F.obj j) ∧ Module.Free R (F.obj j)) ∧
          Nonempty ((Limits.colimit F : ModuleCat.{u} R) ≃ₗ[R] M),
      ∃ (ι : Type u) (_ : PartialOrder ι) (_ : IsDirectedOrder ι) (_ : Nonempty ι)
        (_ : DecidableEq ι) (n : ι → ℕ)
        (f : ∀ i j, i ≤ j → (Fin (n i) →₀ R) →ₗ[R] (Fin (n j) →₀ R))
        (_ : DirectedSystem (fun i ↦ Fin (n i) →₀ R) (f · · ·)),
          Nonempty (Module.DirectLimit (fun i ↦ Fin (n i) →₀ R) f ≃ₗ[R] M)] := by
  tfae_have 1 ↔ 2 := Module.Flat.iff_isFiltered_finiteFreePresentation
  tfae_have 1 ↔ 3 := Module.Flat.iff_exists_filtered_colimit_finite_free
  tfae_have 1 ↔ 4 := Module.Flat.iff_exists_directLimit_fin_finsupp
  tfae_finish

end SmallColimit

end UngradedLazard

section NonVacuityWitnesses

open CategoryTheory

/-- No nontrivial `2`-divisible `ℤ`-module is free over `ℤ`. -/
theorem Module.not_free_int_of_two_divisible {M : Type*} [AddCommMonoid M] [Module ℤ M]
    [Nontrivial M] (hdiv : ∀ m : M, ∃ m' : M, (2 : ℤ) • m' = m) :
    ¬ Module.Free ℤ M := by
  intro hfree
  let b := Module.Free.chooseBasis ℤ M
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  have hrepr : b.repr m₀ ≠ 0 := fun h ↦ hm₀ (b.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨i, _⟩ := Finsupp.support_nonempty_iff.mpr hrepr
  obtain ⟨m', hm'⟩ := hdiv (b i)
  rw [show (2 : ℤ) = 1 + 1 from rfl, add_smul, one_smul] at hm'
  have hc := congrArg (fun v : _ →₀ ℤ ↦ v i) (congrArg b.repr hm')
  simp only [map_add, FunLike.coe_add, Pi.add_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same] at hc
  omega

/-- The rational numbers `ℚ` are not a free `ℤ`-module. -/
theorem Module.not_free_int_rat : ¬ Module.Free ℤ ℚ :=
  Module.not_free_int_of_two_divisible fun q ↦ ⟨q / 2, by rw [two_zsmul]; ring⟩

/-- The rational numbers `ℚ` are flat over `ℤ`. -/
theorem Module.flat_int_rat : Module.Flat ℤ ℚ :=
  IsFractionRing.flat ℤ ℚ

/-- The rational numbers `ℚ` have a filtered finite free presentation category over `ℤ`. -/
theorem Module.isFiltered_finiteFreePresentation_int_rat :
    IsFiltered (Module.FiniteFreePresentation ℤ ℚ) := by
  have := Module.flat_int_rat
  infer_instance

/-- The dyadic rationals `Localization.Away (2 : ℤ)` are nontrivial. -/
theorem Module.nontrivial_localizationAway_two : Nontrivial (Localization.Away (2 : ℤ)) := by
  rw [← not_subsingleton_iff_nontrivial]
  intro hsub
  obtain ⟨n, hn⟩ := (IsLocalization.subsingleton_iff (M := Submonoid.powers (2 : ℤ))
    (S := Localization.Away (2 : ℤ))).mp hsub
  exact pow_ne_zero n (by decide : (2 : ℤ) ≠ 0) hn

/-- The dyadic rationals `Localization.Away (2 : ℤ)` are flat over `ℤ`. -/
theorem Module.flat_int_localizationAway_two :
    Module.Flat ℤ (Localization.Away (2 : ℤ)) := by
  let S := Localization.Away (2 : ℤ)
  have hsmul : ∀ (r : ℤ) (x : S),
      @SMul.smul ℤ S Algebra.toModule.toSMul r x = r • x := fun r x ↦
    (@Algebra.smul_def ℤ S _ _ _ r x).trans (by simp [zsmul_eq_mul])
  let f : @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) S S
      NonUnitalNonAssocSemiring.toAddCommMonoid _ Algebra.toModule _ :=
    @LinearMap.mk ℤ ℤ _ _ (RingHom.id ℤ) S S
      NonUnitalNonAssocSemiring.toAddCommMonoid _ Algebra.toModule _
      ⟨id, fun _ _ ↦ rfl⟩ hsmul
  exact @Module.Flat.of_linearEquiv ℤ S S _
    NonUnitalNonAssocSemiring.toAddCommMonoid Algebra.toModule _ _
    (IsLocalization.flat S (Submonoid.powers (2 : ℤ)))
    (LinearEquiv.ofBijective f ⟨fun _ _ h ↦ h, fun x ↦ ⟨x, rfl⟩⟩).symm

/-- The dyadic rationals `Localization.Away (2 : ℤ)` are not a free `ℤ`-module. -/
theorem Module.not_free_int_localizationAway_two :
    ¬ Module.Free ℤ (Localization.Away (2 : ℤ)) := by
  have := Module.nontrivial_localizationAway_two
  refine Module.not_free_int_of_two_divisible fun s ↦
    ⟨IsLocalization.Away.invSelf (2 : ℤ) * s, ?_⟩
  rw [two_zsmul, ← two_mul, ← mul_assoc]
  have h2 : (2 : Localization.Away (2 : ℤ)) *
      IsLocalization.Away.invSelf (S := Localization.Away (2 : ℤ)) (2 : ℤ) = 1 := by
    simpa using IsLocalization.Away.mul_invSelf (S := Localization.Away (2 : ℤ)) (2 : ℤ)
  rw [h2, one_mul]

/-- The dyadic rationals `Localization.Away (2 : ℤ)` have a filtered finite free presentation
category over `ℤ`. -/
theorem Module.isFiltered_finiteFreePresentation_int_localizationAway_two :
    IsFiltered (Module.FiniteFreePresentation ℤ (Localization.Away (2 : ℤ))) := by
  have := Module.flat_int_localizationAway_two
  infer_instance

/-- Joint non-vacuity witness: there exists a nontrivial flat `ℤ`-module that is not free over
`ℤ`. -/
theorem Module.exists_nontrivial_flat_not_free_int :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℤ M) (_ : Nontrivial M)
      (_ : Module.Flat ℤ M), ¬ Module.Free ℤ M :=
  ⟨ℚ, inferInstance, inferInstance, inferInstance, Module.flat_int_rat, Module.not_free_int_rat⟩

/-- The nontrivial torsion quotient `ℤ ⧸ Ideal.span {(2 : ℤ)}` is not flat over `ℤ`. -/
theorem Module.not_flat_int_quot_two :
    ¬ Module.Flat ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) := by
  intro hflat
  let Q₂ := ℤ ⧸ Ideal.span {(2 : ℤ)}
  let q₁ : Q₂ := Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) 1
  let x : (Fin 1 →₀ ℤ) →ₗ[ℤ] Q₂ := Finsupp.linearCombination ℤ fun _ : Fin 1 ↦ q₁
  have hxf : x (Finsupp.single 0 (2 : ℤ)) = 0 := by
    simp only [x, Finsupp.linearCombination_single]
    rw [two_zsmul, ← map_add, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self (2 : ℤ)
  obtain ⟨k, a, y, hxy, haf⟩ :=
    (Module.Flat.iff_forall_exists_factorization (R := ℤ) (M := Q₂)).mp hflat hxf
  have ha0 : a (Finsupp.single 0 1) = 0 := by
    have h11 : Finsupp.single (0 : Fin 1) (2 : ℤ) =
        Finsupp.single 0 1 + Finsupp.single 0 1 := by
      rw [← Finsupp.single_add]
      rfl
    rw [h11, map_add] at haf
    ext i
    have hi := congrArg (FunLike.evalLinearMap ℤ (Fin k →₀ ℤ) i) haf
    rw [map_add, map_zero, FunLike.evalLinearMap_apply] at hi
    rw [zero_apply]
    omega
  have hq1_zero : q₁ = 0 := by
    have h1 := DFunLike.congr_fun hxy (Finsupp.single 0 1)
    simpa [x, ha0] using h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq1_zero)
  omega

/-- Non-tautology witness: the nontrivial quotient `ℤ ⧸ Ideal.span {(2 : ℤ)}` does not have a
filtered finite free presentation category over `ℤ`. -/
theorem Module.not_isFiltered_finiteFreePresentation_int_quot_two :
    ¬ IsFiltered (Module.FiniteFreePresentation ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})) := by
  rw [← Module.Flat.iff_isFiltered_finiteFreePresentation]
  exact Module.not_flat_int_quot_two

end NonVacuityWitnesses

end
