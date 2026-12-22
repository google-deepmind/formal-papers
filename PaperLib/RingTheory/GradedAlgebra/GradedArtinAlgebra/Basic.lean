module

public import Mathlib.CategoryTheory.Retract
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.Defs
public import TauCeti.Algebra.Category.GradedModuleCat.Free
public import TauCeti.Algebra.Module.MinimalProjectivePresentation.Basic

import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.Algebra.Category.ModuleCat.KrullSchmidt
import TauCeti.Algebra.Module.Projective.Local
import TauCeti.Algebra.Module.Submodule.Superfluous
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Elementary
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Opposite
import TauCeti.CategoryTheory.Preadditive.Endomorphism
import TauCeti.CategoryTheory.Preadditive.Indecomposable
import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Semiperfect
import TauCeti.RingTheory.GradedAlgebra.Trivial
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Jacobson.Semiprimary
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Graded Artin Algebras and Gordon–Green Foundations

Foundational representation theory of `ℤ`-graded Artin `R`-algebras `Λ` over a commutative
Artinian ring `R`, following Gordon and Green (1982), on `TauCeti.GradedModuleCat 𝒜`.

## Main definitions
* `PaperLib.GradedModuleCat.homShiftDirectSumEquivRing`, `PaperLib.GradedModuleCat.endGrading`
* `PaperLib.GradedModuleCat.radGradedObj`, `PaperLib.GradedModuleCat.radGradedIncl`
* `PaperLib.GradedModuleCat.IsGradable`, `PaperLib.GradedModuleCat.gradedSupport`,
  `PaperLib.GradedModuleCat.gradedLength`, `PaperLib.GradedModuleCat.gradedLengthAlg`

## Main results
* `PaperLib.GradedAlgebra.isHomogeneous_jacobson_of_isArtinianRing`,
  `PaperLib.GradedAlgebra.isLocalRing_and_mem_jacobson_of_isLocalRing_gradeZero`
* `PaperLib.GradedModuleCat.indecomposable_iff_toModuleCat`,
  `PaperLib.GradedModuleCat.isGradable_of_retract`,
  `PaperLib.GradedModuleCat.exists_shiftObj_iso_of_toModuleCat_iso`
* `PaperLib.GradedModuleCat.exists_graded_projectiveCover`,
  `PaperLib.GradedModuleCat.exists_graded_minimalProjectivePresentation`
* `PaperLib.GradedModuleCat.gradedLength_le_length_mul_gradedLengthAlg`

## References
* R. Gordon, E. L. Green, *Graded Artin algebras*, J. Algebra 76 (1982), 111–137,
  DOI `10.1016/0021-8693(82)90240-x`.
* R. Gordon, E. L. Green, *Representation theory of graded Artin algebras*, J. Algebra 76 (1982),
  138–152, DOI `10.1016/0021-8693(82)90241-1`.
-/

public section

open CategoryTheory hiding hom_id hom_comp epi_iff_surjective mono_iff_injective
  isIso_iff_bijective
open CategoryTheory.Limits DirectSum
open scoped ZeroObject

/-! ### 1. Homogeneous Decomposition of Morphisms and Graded Endomorphism Algebras (GG4) -/

namespace PaperLib.GradedModuleCat

open TauCeti TauCeti.GradedModuleCat

universe u

section HomDecomposition
variable {R : Type u} [CommRing R] {Λ : Type u} [Ring Λ] [Algebra R Λ] {𝒜 : ℤ → Submodule R Λ}

scoped instance instHasFiniteBiproducts : HasFiniteBiproducts (GradedModuleCat.{u} 𝒜) :=
  HasFiniteBiproducts.of_hasFiniteProducts

scoped instance instHasBinaryBiproducts : HasBinaryBiproducts (GradedModuleCat.{u} 𝒜) :=
  hasBinaryBiproducts_of_finite_biproducts _

scoped instance instPreservesBinaryBiproductsToModuleCat :
    PreservesBinaryBiproducts (toModuleCat.{u} (𝒜 := 𝒜)) :=
  preservesBinaryBiproducts_of_preservesBinaryProducts _

scoped instance instPreservesBiproductsToModuleCat (J : Type) [Finite J] :
    PreservesBiproductsOfShape J (toModuleCat.{u} (𝒜 := 𝒜)) :=
  preservesBiproductsOfShape_of_preservesProductsOfShape _

/-- Every graded `𝒜`-module finite over `Λ` is finite over `R` whenever `Λ` is finite over `R`. -/
scoped instance instModuleFiniteBaseOfFinite (M : GradedModuleCat.{u} 𝒜) [Module.Finite R Λ]
    [Module.Finite Λ M] : Module.Finite R M := Module.Finite.trans Λ M

scoped instance instModuleFiniteToModuleCat (M : GradedModuleCat.{u} 𝒜) [Module.Finite Λ M] :
    Module.Finite Λ (toModuleCat.obj M) := ‹Module.Finite Λ M›

/-- A `Λ`-finite graded `𝒜`-module over an `R`-finite algebra `Λ` has finite degree support. -/
theorem finite_piece_ne_bot_of_finite (M : GradedModuleCat.{u} 𝒜) [Module.Finite R Λ]
    [Module.Finite Λ M] : {p | M.grading.piece p ≠ ⊥}.Finite :=
  let _ := instModuleFiniteBaseOfFinite M; M.grading.finite_piece_ne_bot

/-- Over a Noetherian commutative ring `R`, graded morphisms between `R`-finite graded modules
form a finitely generated `R`-module. -/
scoped instance instModuleFiniteHom (M N : GradedModuleCat.{u} 𝒜) [IsNoetherianRing R]
    [Module.Finite R M] [Module.Finite R N] : Module.Finite R (M ⟶ N) := by
  obtain ⟨_, g, hg⟩ := Module.Finite.exists_fin' R M
  have : Module.Finite R (M →ₗ[R] N) :=
    Module.Finite.of_injective (g.lcomp R N) (LinearMap.lcomp_injective_of_surjective g hg)
  exact Module.Finite.of_injective
    ({ toFun f := f.hom.restrictScalars R, map_add' _ _ := rfl, map_smul' _ _ := rfl } :
      (M ⟶ N) →ₗ[R] (M →ₗ[R] N))
    fun _ _ h ↦ hom_ext (LinearMap.ext fun x ↦ LinearMap.congr_fun h x)

private def homShiftDirectSumMapRing (M N : GradedModuleCat.{u} 𝒜) :
    DirectSum ℤ (fun j ↦ (M ⟶ N.shiftObj j)) →ₗ[R] (M →ₗ[Λ] N) :=
  DirectSum.toModule R ℤ _ fun _ ↦ { toFun f := f.hom, map_add' _ _ := rfl, map_smul' _ _ := rfl }

private theorem homShiftDirectSumMapRing_of (M N : GradedModuleCat.{u} 𝒜) (j : ℤ)
    (f : M ⟶ N.shiftObj j) :
    homShiftDirectSumMapRing M N (DirectSum.of (fun j : ℤ ↦ M ⟶ N.shiftObj j) j f) = f.hom := by
  classical rw [← DirectSum.lof_eq_of R, homShiftDirectSumMapRing, DirectSum.toModule_lof]; rfl

private theorem isHomogeneous_hom_to_shiftRing (M N : GradedModuleCat.{u} 𝒜) {j : ℤ}
    (f : M ⟶ N.shiftObj j) :
    LinearMap.IsHomogeneous f.hom M.grading.piece N.grading.piece (-j) := by
  simpa only [zero_sub] using
    (_root_.LinearMap.isHomogeneous_shiftObj_iff (M := M) (N := N) f.hom j 0).1 f.isHomogeneous

section GradedAlgebra
variable [GradedAlgebra 𝒜]

private theorem homogeneousPart_homShiftDirectSumMapRing
    (M N : GradedModuleCat.{u} 𝒜) (y : DirectSum ℤ (fun j ↦ (M ⟶ N.shiftObj j))) (j : ℤ) :
    M.grading.homogeneousPartOfGradedSMul N.grading 𝒜 (homShiftDirectSumMapRing M N y) (-j) =
      (y j).hom := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | of i f =>
      classical rw [homShiftDirectSumMapRing_of]; by_cases hij : i = j
      · subst i; simp only [DirectSum.of_apply, dite_true]
        exact M.grading.homogeneousPartOfGradedSMul_eq_self N.grading 𝒜 f.hom (-j)
          (isHomogeneous_hom_to_shiftRing M N f)
      · simp only [DirectSum.of_apply, hij, dite_false, hom_zero]
        exact M.grading.homogeneousPartOfGradedSMul_eq_zero_of_ne N.grading 𝒜 f.hom
          (isHomogeneous_hom_to_shiftRing M N f) (by omega)
  | add _ _ hx hy =>
      rw [map_add, M.grading.homogeneousPartOfGradedSMul_add, hx, hy, DirectSum.add_apply, hom_add]

/-- Over an arbitrary commutative ring `R`, the `R`-linear direct sum of `M ⟶ N.shiftObj j` over
`j : ℤ` is `R`-linearly equivalent to `M →ₗ[Λ] N` whenever `M` is finite over `Λ` (GG4). -/
noncomputable def homShiftDirectSumEquivRing (M N : GradedModuleCat.{u} 𝒜) [Module.Finite Λ M] :
    DirectSum ℤ (fun j ↦ (M ⟶ N.shiftObj j)) ≃ₗ[R] (M →ₗ[Λ] N) :=
  LinearEquiv.ofBijective (homShiftDirectSumMapRing M N)
    ⟨fun _ _ h ↦ DirectSum.ext fun j ↦ hom_ext <| by
      rw [← homogeneousPart_homShiftDirectSumMapRing, h, homogeneousPart_homShiftDirectSumMapRing],
      fun f ↦ by
        classical
        obtain ⟨d, hd⟩ := M.grading.exists_finset_homogeneousPartOfGradedSMul_eq_zero N.grading 𝒜 f
        refine ⟨∑ r ∈ d, DirectSum.of (fun j : ℤ ↦ M ⟶ N.shiftObj j) (-r)
            (ofHom (M.grading.homogeneousPartOfGradedSMul N.grading 𝒜 f r) <|
              LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ by
                rw [mem_shiftObj_piece_iff, sub_neg_eq_add]
                simpa only [add_zero] using
                  (M.grading.isHomogeneous_homogeneousPartOfGradedSMul N.grading 𝒜 f r).map_mem hx),
            M.grading.linearMap_ext fun p x hx ↦ ?_⟩
        simp only [map_sum, homShiftDirectSumMapRing_of, LinearMap.sum_apply,
          M.grading.homogeneousPartOfGradedSMul_apply_of_mem N.grading 𝒜 f _ hx]
        have hsub : (DirectSum.decompose N.grading.piece (f x)).support ⊆ d.image (p + ·) :=
          fun q hq ↦ Finset.mem_image.2 ⟨q - p, by
            by_contra hqd; have h := LinearMap.congr_fun (hd (q - p) hqd) x
            rw [M.grading.homogeneousPartOfGradedSMul_apply_of_mem N.grading 𝒜 f _ hx,
              add_sub_cancel, LinearMap.zero_apply] at h
            exact DFinsupp.mem_support_iff.1 hq (Subtype.ext h), add_sub_cancel p q⟩
        exact (Finset.sum_image (f := fun q ↦ (DirectSum.decompose N.grading.piece (f x) q : N))
          fun _ _ _ _ ↦ add_left_cancel).symm.trans <|
          (Finset.sum_subset hsub fun q _ hq ↦ by
            simp [DFinsupp.notMem_support_iff.1 hq]).symm.trans
            (DirectSum.sum_support_decompose N.grading.piece (f x))⟩

@[simp] theorem homShiftDirectSumEquivRing_of (M N : GradedModuleCat.{u} 𝒜) [Module.Finite Λ M]
    (j : ℤ) (f : M ⟶ N.shiftObj j) :
    homShiftDirectSumEquivRing M N (DirectSum.of (fun j : ℤ ↦ M ⟶ N.shiftObj j) j f) = f.hom :=
  homShiftDirectSumMapRing_of M N j f

theorem homShiftDirectSumEquivRing_apply (M N : GradedModuleCat.{u} 𝒜) [Module.Finite Λ M]
    (y : DirectSum ℤ (fun j ↦ (M ⟶ N.shiftObj j))) :
    homShiftDirectSumEquivRing M N y = DirectSum.toModule R ℤ (M →ₗ[Λ] N)
      (fun _ ↦ { toFun f := f.hom, map_add' _ _ := rfl, map_smul' _ _ := rfl }) y := (rfl)

@[simp] theorem homShiftDirectSumEquivRing_symm_apply_hom (M N : GradedModuleCat.{u} 𝒜)
    [Module.Finite Λ M] (f : M →ₗ[Λ] N) (j : ℤ) :
    ((homShiftDirectSumEquivRing M N).symm f j).hom =
      M.grading.homogeneousPartOfGradedSMul N.grading 𝒜 f (-j) := by
  conv_rhs => rw [← (homShiftDirectSumEquivRing M N).apply_symm_apply f]
  exact (homogeneousPart_homShiftDirectSumMapRing M N _ j).symm

@[simp] theorem homShiftDirectSumEquivRing_symm_hom (M N : GradedModuleCat.{u} 𝒜)
    [Module.Finite Λ M] (j : ℤ) (f : M ⟶ N.shiftObj j) :
    (homShiftDirectSumEquivRing M N).symm f.hom =
      DirectSum.of (fun j : ℤ ↦ M ⟶ N.shiftObj j) j f :=
  (homShiftDirectSumEquivRing M N).symm_apply_eq.2 (homShiftDirectSumEquivRing_of M N j f).symm

end GradedAlgebra

/-- The canonical `ℤ`-grading on `Module.End Λ M` whose degree-`i` piece consists of `Λ`-linear
endomorphisms homogeneous of internal degree `i` (equivalently, `M ⟶ M.shiftObj (-i)`). -/
def endGrading (M : GradedModuleCat.{u} 𝒜) (i : ℤ) : Submodule R (Module.End Λ M) where
  carrier := {f : Module.End Λ M | LinearMap.IsHomogeneous f M.grading.piece M.grading.piece i}
  zero_mem' := LinearMap.isHomogeneous_zero _ _ i
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

theorem endGrading_def (M : GradedModuleCat.{u} 𝒜) (i : ℤ) :
    endGrading M i =
      { carrier := {f | LinearMap.IsHomogeneous f M.grading.piece M.grading.piece i},
        zero_mem' := LinearMap.isHomogeneous_zero _ _ i, add_mem' := fun hf hg ↦ hf.add hg,
        smul_mem' := fun c _ hf ↦ hf.smul c } := (rfl)

@[simp, grind =] theorem mem_endGrading_iff (M : GradedModuleCat.{u} 𝒜) (i : ℤ)
    (f : Module.End Λ M) :
    f ∈ endGrading M i ↔ LinearMap.IsHomogeneous f M.grading.piece M.grading.piece i := Iff.rfl

instance instGradedMonoidEndGrading (M : GradedModuleCat.{u} 𝒜) :
    SetLike.GradedMonoid (endGrading M) where
  one_mem := LinearMap.isHomogeneous_id _
  mul_mem {_ _} f g hf hg := by
    change LinearMap.IsHomogeneous (f ∘ₗ g) M.grading.piece M.grading.piece _
    rw [add_comm]; exact hf.comp hg

private def endGradingEquivHomShift (M : GradedModuleCat.{u} 𝒜) (i : ℤ) :
    endGrading M i ≃ₗ[R] (M ⟶ M.shiftObj (-i)) where
  toFun f := ofHom f.val <| by
    rw [_root_.LinearMap.isHomogeneous_shiftObj_iff, zero_sub, neg_neg]; exact f.property
  invFun g := ⟨g.hom, by simpa only [mem_endGrading_iff, neg_neg] using
    isHomogeneous_hom_to_shiftRing M M g⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := hom_ext rfl
  map_add' _ _ := hom_ext rfl
  map_smul' _ _ := hom_ext rfl

private def endRingEquivEndGradingZero (M : GradedModuleCat.{u} 𝒜) : End M ≃+* endGrading M 0 where
  toFun f := ⟨f.asHom.hom, f.asHom.isHomogeneous⟩
  invFun g := End.of (ofHom g.val g.property)
  left_inv _ := End.ext (hom_ext rfl)
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

/-- For `Λ`-finite `M`, `endGrading M` is an internal direct sum decomposition of `End Λ M`. -/
theorem isInternal_endGrading (M : GradedModuleCat.{u} 𝒜) [GradedAlgebra 𝒜]
    [Module.Finite Λ M] : DirectSum.IsInternal (endGrading M) := by
  have hpart : ∀ (x : ⨁ i, endGrading M i) (j : ℤ),
      M.grading.homogeneousPartOfGradedSMul M.grading 𝒜
        (DirectSum.coeAddMonoidHom (endGrading M) x) j = (x j : Module.End Λ M) := fun x j ↦ by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i f =>
        classical rw [DirectSum.coeAddMonoidHom_of]; by_cases hij : i = j
        · subst i; simp only [DirectSum.of_apply, dite_true]
          exact M.grading.homogeneousPartOfGradedSMul_eq_self M.grading 𝒜 f.val j f.property
        · simp only [DirectSum.of_apply, hij, dite_false, ZeroMemClass.coe_zero]
          exact M.grading.homogeneousPartOfGradedSMul_eq_zero_of_ne M.grading 𝒜 f.val f.property
            (Ne.symm hij)
    | add _ _ hx hy =>
        rw [map_add, M.grading.homogeneousPartOfGradedSMul_add, hx, hy, DirectSum.add_apply,
          AddMemClass.coe_add]
  refine ⟨fun x y h ↦ DirectSum.ext fun j ↦ Subtype.ext (by rw [← hpart, h, hpart]), fun f ↦ ?_⟩
  classical
  let y := (homShiftDirectSumEquivRing M M).symm f
  refine ⟨∑ k ∈ y.support, DirectSum.of (fun i ↦ endGrading M i) (-k)
    ⟨(y k).hom, isHomogeneous_hom_to_shiftRing M M (y k)⟩, ?_⟩
  simpa only [map_sum, DirectSum.coeAddMonoidHom_of, homShiftDirectSumEquivRing_of,
    LinearEquiv.apply_symm_apply, y] using
      congrArg (homShiftDirectSumEquivRing M M) (DirectSum.sum_support_of y)

/-- For `Λ`-finite `M`, `Module.End Λ M` is internally `ℤ`-graded over `R` via `endGrading`. -/
noncomputable instance instGradedAlgebraEndGrading (M : GradedModuleCat.{u} 𝒜)
    [GradedAlgebra 𝒜] [Module.Finite Λ M] : GradedAlgebra (endGrading M) :=
  let _ := (isInternal_endGrading M).chooseDecomposition; {}

/-- If `Λ` is finite over `R` and `M` is finite over `Λ`, `endGrading M` has finite support. -/
theorem finite_endGrading_ne_bot (M : GradedModuleCat.{u} 𝒜) [GradedAlgebra 𝒜]
    [Module.Finite R Λ] [Module.Finite Λ M] : {i | endGrading M i ≠ ⊥}.Finite := by
  classical
  obtain ⟨I, hI, d, π, hπ⟩ := exists_finite_free_surjection M
  let _ : Fintype I := Fintype.ofFinite I
  have hM := finite_piece_ne_bot_of_finite M
  refine (Finset.univ.biUnion fun k : I ↦ hM.toFinset.image (· - d k)).finite_toSet.subset ?_
  intro i hi; obtain ⟨f, hf_mem, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  have hex : ∃ k : I, f (π.hom (freeGenerator k)) ≠ 0 := by
    by_contra! hall; apply hf0; ext x; obtain ⟨z, rfl⟩ := hπ x
    have hcomp : ofHom (M := free 𝒜 d) (N := M.shiftObj (-i)) (f.comp π.hom) (by
        rw [_root_.LinearMap.isHomogeneous_shiftObj_iff, zero_sub, neg_neg]
        simpa using hf_mem.comp π.isHomogeneous) = 0 := free_hom_ext fun k ↦ by simpa using hall k
    exact LinearMap.congr_fun (congrArg Hom.hom hcomp) z
  obtain ⟨k, hk⟩ := hex
  have hne : M.grading.piece (d k + i) ≠ ⊥ := fun hb ↦ hk <| (Submodule.mem_bot R).1 <|
    hb ▸ hf_mem.map_mem (map_mem π (freeGenerator_mem_free_piece k))
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k,
    Finset.mem_image.2 ⟨d k + i, hM.mem_toFinset.2 hne, by omega⟩⟩)

end HomDecomposition

end PaperLib.GradedModuleCat

/-! ### 2. Homogeneity of the Jacobson Radical and Nilpotent Homogeneous Ideals -/

namespace PaperLib.GradedAlgebra

section Helpers

private lemma list_prod_closure_aux {A : Type*} [Ring A] {S : Set A} :
    ∀ (l₁ l₂ : List A),
      (∀ r : List A, r.length = l₂.length → (∀ x ∈ r, x ∈ S) → (l₁ ++ r).prod = 0) →
      (∀ x ∈ l₂, x ∈ AddSubgroup.closure S) → (l₁ ++ l₂).prod = 0
  | l₁, [], hb, _ => by simpa using hb [] rfl (by simp)
  | l₁, a :: l₂, hb, hl => by
      let φ : A →+ A := AddMonoidHom.mk' (fun x ↦ l₁.prod * x * l₂.prod) fun _ _ ↦ by
        simp [mul_add, add_mul]
      have hker : S ⊆ φ.ker := fun s hs ↦ by
        simpa [φ, List.prod_append, mul_assoc] using list_prod_closure_aux (l₁ ++ [s]) l₂
          (fun r hr hrS ↦ by
            simpa using hb (s :: r) (by simp [hr]) (List.forall_mem_cons.2 ⟨hs, hrS⟩))
          fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
      simpa [φ, List.prod_append, mul_assoc] using
        (AddSubgroup.closure_le φ.ker).2 hker (hl a List.mem_cons_self)

private lemma list_prod_eq_zero_of_mem_closure {A : Type*} [Ring A] {S : Set A} {m : ℕ}
    (hS : ∀ f : Fin m → A, (∀ t, f t ∈ S) → (List.ofFn f).prod = 0)
    (g : Fin m → A) (hg : ∀ t, g t ∈ AddSubgroup.closure S) : (List.ofFn g).prod = 0 := by
  simpa using list_prod_closure_aux (S := S) [] (List.ofFn g)
    (fun r hr hrS ↦ by
      have hr' : r.length = m := hr.trans List.length_ofFn
      let f : Fin m → A := fun t ↦ r.get (t.cast hr'.symm)
      have hrf : List.ofFn f = r := List.ext_getElem (by simp [hr']) fun _ _ _ ↦ by simp [f]
      rw [List.nil_append, ← hrf]; exact hS f fun _ ↦ hrS _ (List.get_mem _ _))
    fun x hx ↦ by obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hx; exact hg t

private lemma ideal_mul_pow_eq_zero_of_ofFn {E : Type*} [Ring E] (L : Ideal E) :
    ∀ {m : ℕ} (x : E), (∀ g : Fin (m + 1) → E, (∀ j, g j ∈ L) → x * (List.ofFn g).prod = 0) →
      ∀ z ∈ L ^ (m + 1), x * z = 0
  | 0, x, hx, z, hz => by rw [L.pow_one] at hz; simpa using hx (fun _ ↦ z) fun _ ↦ hz
  | m + 1, x, hx, z, hz => by
      rw [L.pow_succ' (Nat.succ_ne_zero m)] at hz
      refine Submodule.mul_induction_on hz (fun a ha b hb ↦ ?_)
        fun _ _ hu hv ↦ by rw [mul_add, hu, hv, add_zero]
      rw [← mul_assoc]; exact ideal_mul_pow_eq_zero_of_ofFn L (x * a)
        (fun g hg ↦ by simpa [List.ofFn_succ, mul_assoc] using hx (Fin.cons a g) (Fin.cases ha hg))
        b hb

private lemma list_prod_mem_of_ne_nil {E : Type*} [Ring E] {L : AddSubgroup E}
    (hmul : ∀ ⦃x y⦄, x ∈ L → y ∈ L → x * y ∈ L) :
    ∀ {l : List E}, l ≠ [] → (∀ x ∈ l, x ∈ L) → l.prod ∈ L
  | [], hne, _ => absurd rfl hne
  | [x], _, hl => by simpa using hl x List.mem_cons_self
  | x :: y :: zs, _, hl => hmul (hl x List.mem_cons_self)
      (list_prod_mem_of_ne_nil hmul (List.cons_ne_nil y zs)
        fun z hz ↦ hl z (List.mem_cons_of_mem x hz))

private lemma list_slice_consecutive {α : Type*} (l : List α) :
    ∀ {k : ℕ} (idx : Fin (k + 1) → ℕ), (∀ r : Fin k, idx r.castSucc ≤ idx r.succ) →
      idx 0 ≤ idx (Fin.last k) ∧
      (List.ofFn fun j : Fin k ↦
        (l.drop (idx j.castSucc)).take (idx j.succ - idx j.castSucc)).flatten =
        (l.drop (idx 0)).take (idx (Fin.last k) - idx 0)
  | 0, _, _ => ⟨le_rfl, by simp⟩
  | k + 1, idx, hm => by
      obtain ⟨h0, hp⟩ := list_slice_consecutive l (fun r ↦ idx r.castSucc) fun r ↦ hm r.castSucc
      have h1 : idx (Fin.last k).castSucc ≤ idx (Fin.last (k + 1)) := Fin.succ_last k ▸ hm _
      rw [Fin.castSucc_zero] at h0 hp; refine ⟨h0.trans h1, ?_⟩
      rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
      simp only [Fin.castSucc_succ] at hp; rw [hp, Fin.succ_last]
      have hdrop : l.drop (idx (Fin.last k).castSucc) =
          (l.drop (idx 0)).drop (idx (Fin.last k).castSucc - idx 0) := by
        rw [List.drop_drop, Nat.add_sub_of_le h0]
      rw [hdrop, ← List.take_add, show idx (Fin.last k).castSucc - idx 0 +
        (idx (Fin.last (k + 1)) - idx (Fin.last k).castSucc) =
          idx (Fin.last (k + 1)) - idx 0 by omega]

end Helpers

section GradedRingLemmas
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜]

private lemma decompose_eq_same {p : ℤ} {x : A} (hx : x ∈ 𝒜 p) :
    DirectSum.decompose 𝒜 x p = ⟨x, hx⟩ :=
  Subtype.ext (DirectSum.decompose_of_mem_same 𝒜 hx)

private lemma decompose_eq_zero_of_ne {p q : ℤ} {x : A} (hx : x ∈ 𝒜 p) (hne : p ≠ q) :
    DirectSum.decompose 𝒜 x q = 0 :=
  Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 hx hne)

private def DegLe (d : ℤ) (x : A) : Prop := ∀ q, d < q → DirectSum.decompose 𝒜 x q = 0

private lemma degLe_of_mem {d : ℤ} {u : A} (hu : u ∈ 𝒜 d) : DegLe 𝒜 d u :=
  fun _ hq ↦ decompose_eq_zero_of_ne 𝒜 hu hq.ne

private lemma mul_degLe {dx dy : ℤ} {x y : A} (hx : DegLe 𝒜 dx x) (hy : DegLe 𝒜 dy y) :
    DegLe 𝒜 (dx + dy) (x * y) := fun q hq ↦ by
  classical
  rw [← DirectSum.sum_support_decompose 𝒜 x, Finset.sum_mul, ← DirectSum.sum_support_decompose 𝒜 y]
  simp_rw [Finset.mul_sum, DirectSum.decompose_sum, DirectSum.sum_apply]
  refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
  have : i ≤ dx := not_lt.1 fun hlt ↦ DFinsupp.mem_support_iff.1 hi (hx i hlt)
  have : j ≤ dy := not_lt.1 fun hlt ↦ DFinsupp.mem_support_iff.1 hj (hy j hlt)
  exact decompose_eq_zero_of_ne 𝒜
    (SetLike.GradedMul.mul_mem (DirectSum.decompose 𝒜 x i).property
      (DirectSum.decompose 𝒜 y j).property)
    (by omega)

private def HasLeadingIn (J : Ideal A) (d : ℤ) (u : A) : Prop :=
  u ∈ 𝒜 d ∧ ∃ r, DegLe 𝒜 (d - 1) r ∧ u + r ∈ J

private lemma prod_hasLeadingIn (J : Ideal A) [J.IsTwoSided] :
    ∀ {m : ℕ} (d : Fin m → ℤ) (u : Fin m → A), (∀ t, HasLeadingIn 𝒜 J (d t) (u t)) →
      ∃ rem, DegLe 𝒜 ((∑ t, d t) - 1) rem ∧
        (List.ofFn u).prod + rem ∈ J ^ m ∧ (List.ofFn u).prod ∈ 𝒜 (∑ t, d t)
  | 0, _, _, _ => ⟨0, fun _ _ ↦ by simp,
      by rw [J.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top,
      by simpa using SetLike.GradedOne.one_mem (A := 𝒜)⟩
  | m + 1, d, u, hu => by
      obtain ⟨rem', hrem', hz', hu_deg'⟩ :=
        prod_hasLeadingIn J (fun t : Fin m ↦ d t.succ) (fun t : Fin m ↦ u t.succ) fun t ↦ hu t.succ
      rcases hu 0 with ⟨hu0_deg, r0, hr0, hur0⟩
      let tp := (List.ofFn fun t : Fin m ↦ u t.succ).prod
      have htp_le : DegLe 𝒜 (∑ t : Fin m, d t.succ) (tp + rem') := fun q hq ↦ by
        rw [DirectSum.decompose_add, DirectSum.add_apply, degLe_of_mem 𝒜 hu_deg' q hq,
          hrem' q (by omega), add_zero]
      refine ⟨u 0 * rem' + r0 * (tp + rem'), fun q hq ↦ ?_, ?_, ?_⟩
      · rw [Fin.sum_univ_succ] at hq
        rw [DirectSum.decompose_add, DirectSum.add_apply,
          mul_degLe 𝒜 (degLe_of_mem 𝒜 hu0_deg) hrem' q (by omega),
          mul_degLe 𝒜 hr0 htp_le q (by omega), add_zero]
      · convert (Ideal.IsTwoSided.pow_succ (I := J) m).symm ▸ Submodule.mul_mem_mul hur0 hz' using 1
        rw [List.ofFn_succ, List.prod_cons]; dsimp only [tp]; noncomm_ring
      · rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
        exact SetLike.GradedMul.mul_mem hu0_deg hu_deg'

private lemma mem_jacobson_of_hasLeadingIn (hJ : IsNilpotent (Ring.jacobson A))
    {d : ℤ} {u : A} (hu : HasLeadingIn 𝒜 (Ring.jacobson A) d u) : u ∈ Ring.jacobson A := by
  obtain ⟨n, hn⟩ := hJ
  let S : Set A := {w : A | ∃ deg : ℤ, HasLeadingIn 𝒜 (Ring.jacobson A) deg w}
  have hS_prod : ∀ f : Fin n → A, (∀ t, f t ∈ S) → (List.ofFn f).prod = 0 := fun f hf ↦ by
    choose deg hdeg using hf
    obtain ⟨rem, hrem, hz, hf_deg⟩ := prod_hasLeadingIn 𝒜 (Ring.jacobson A) deg f hdeg
    rw [hn, Ideal.zero_eq_bot, Submodule.mem_bot] at hz
    have hdec := congrArg (fun w ↦ (DirectSum.decompose 𝒜 w (∑ t, deg t) : A)) hz
    rwa [DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add,
      DirectSum.decompose_of_mem_same 𝒜 hf_deg, hrem _ (by omega), ZeroMemClass.coe_zero,
      add_zero, DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero] at hdec
  refine TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦ ⟨n, ?_⟩
  have hyu : y * u ∈ AddSubgroup.closure S := by
    classical
    rw [← DirectSum.sum_support_decompose 𝒜 y, Finset.sum_mul]
    refine sum_mem fun i _ ↦ AddSubgroup.subset_closure ⟨i + d, ?_⟩
    rcases hu with ⟨hu_deg, r, hr, hur⟩
    have hai : (DirectSum.decompose 𝒜 y i : A) ∈ 𝒜 i := (DirectSum.decompose 𝒜 y i).property
    exact ⟨SetLike.GradedMul.mul_mem hai hu_deg, _ * r,
      fun q hq ↦ mul_degLe 𝒜 (degLe_of_mem 𝒜 hai) hr q (by omega),
      mul_add _ u r ▸ (Ring.jacobson A).mul_mem_left _ hur⟩
  have h0 := list_prod_eq_zero_of_mem_closure hS_prod (fun _ : Fin n ↦ y * u) fun _ ↦ hyu
  rwa [List.ofFn_const, List.prod_replicate] at h0

/-- In any `ℤ`-graded `R`-algebra `A` with nilpotent `Ring.jacobson A`, `Ring.jacobson A` is
homogeneous. -/
theorem isHomogeneous_jacobson_of_isNilpotent (hJ : IsNilpotent (Ring.jacobson A)) :
    SetLike.IsHomogeneous 𝒜 (Ring.jacobson A) := by
  classical
  suffices ∀ (c : ℕ) (x : A), x ∈ Ring.jacobson A → (DirectSum.decompose 𝒜 x).support.card = c →
      ∀ p : ℤ, (DirectSum.decompose 𝒜 x p : A) ∈ Ring.jacobson A from fun p x hx ↦ this _ x hx rfl p
  intro c; induction c using Nat.strong_induction_on with | _ c ih => ?_
  intro x hx hcard p; by_cases hne : (DirectSum.decompose 𝒜 x).support.Nonempty
  · let d := (DirectSum.decompose 𝒜 x).support.max' hne
    let u : A := DirectSum.decompose 𝒜 x d; let r : A := x - u
    have hu_mem : u ∈ 𝒜 d := (DirectSum.decompose 𝒜 x d).property
    have hr_apply (q : ℤ) :
        DirectSum.decompose 𝒜 r q = if q = d then 0 else DirectSum.decompose 𝒜 x q := by
      rw [DirectSum.decompose_sub, DirectSum.sub_apply]; split_ifs with hqd
      · subst q; rw [decompose_eq_same 𝒜 hu_mem, sub_self]
      · rw [decompose_eq_zero_of_ne 𝒜 hu_mem (Ne.symm hqd), sub_zero]
    have huJ : u ∈ Ring.jacobson A := mem_jacobson_of_hasLeadingIn 𝒜 hJ ⟨hu_mem, r, fun q hq ↦ by
        rw [hr_apply]; split_ifs with hqd
        · rfl
        · exact DFinsupp.notMem_support_iff.1 fun hmem ↦
            ((DirectSum.decompose 𝒜 x).support.le_max' q hmem).not_gt
              (lt_of_le_of_ne (by omega) (Ne.symm hqd)),
        by simpa [u, r] using hx⟩
    by_cases hpd : p = d
    · subst p; exact huJ
    · have hsub : (DirectSum.decompose 𝒜 r).support ⊆
          (DirectSum.decompose 𝒜 x).support.erase d := fun q hq ↦ by
        rw [DFinsupp.mem_support_iff, hr_apply] at hq; split_ifs at hq with hqd
        · exact absurd rfl hq
        · exact Finset.mem_erase.2 ⟨hqd, DFinsupp.mem_support_iff.2 hq⟩
      have hlt : (DirectSum.decompose 𝒜 r).support.card < c := hcard ▸
        (Finset.card_le_card hsub).trans_lt
          (Finset.card_erase_lt_of_mem ((DirectSum.decompose 𝒜 x).support.max'_mem hne))
      have hrp := ih _ hlt r ((Ring.jacobson A).sub_mem hx huJ) rfl p
      rw [hr_apply] at hrp; split_ifs at hrp; exact hrp
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [DFinsupp.notMem_support_iff.1 (by simp [hne])]; exact (Ring.jacobson A).zero_mem

/-- In any left Artinian `ℤ`-graded `R`-algebra `A`, `Ring.jacobson A` is homogeneous. -/
theorem isHomogeneous_jacobson_of_isArtinianRing [IsArtinianRing A] :
    SetLike.IsHomogeneous 𝒜 (Ring.jacobson A) :=
  isHomogeneous_jacobson_of_isNilpotent 𝒜 (IsArtinianRing.isNilpotent_jacobson A)

/-- **Pigeonhole nilpotency for finitely supported `ℤ`-graded algebras**: if `{i | 𝒜 i ≠ ⊥}` is
finite and `L` is a homogeneous additive subgroup of `A` closed under multiplication whose
degree-zero part `L ∩ 𝒜 0` is nilpotent, then `L` is nilpotent of bounded index `N ≥ 1`. -/
theorem exists_list_prod_eq_zero_of_isHomogeneous_mul (hfin : {i | 𝒜 i ≠ ⊥}.Finite)
    {L : AddSubgroup A} (hL : SetLike.IsHomogeneous 𝒜 L)
    (hmul : ∀ ⦃x y⦄, x ∈ L → y ∈ L → x * y ∈ L)
    (hzero : ∃ k, ∀ f : Fin k → A, (∀ j, f j ∈ L ∧ f j ∈ 𝒜 0) → (List.ofFn f).prod = 0) :
    ∃ N, 0 < N ∧ ∀ g : Fin N → A, (∀ j, g j ∈ L) → (List.ofFn g).prod = 0 := by
  classical
  obtain ⟨k₀, hk₀⟩ := hzero; let k : ℕ := k₀ + 1
  have hk : ∀ f : Fin k → A, (∀ j, f j ∈ L ∧ f j ∈ 𝒜 0) → (List.ofFn f).prod = 0 := fun f hf ↦ by
    rw [List.ofFn_succ, List.prod_cons, hk₀ (fun j ↦ f j.succ) fun j ↦ hf j.succ, mul_zero]
  let B : ℕ := (hfin.toFinset.image Int.natAbs).sup id
  have hB : ∀ i : ℤ, 𝒜 i ≠ ⊥ → -(B : ℤ) ≤ i ∧ i ≤ B := fun i hi ↦ by
    have := Finset.le_sup (f := (id : ℕ → ℕ))
      (Finset.mem_image_of_mem Int.natAbs (hfin.mem_toFinset.2 hi))
    dsimp only [id] at this; omega
  let N : ℕ := (2 * B + 1) * k; let S : Set A := {x : A | x ∈ L ∧ ∃ d : ℤ, x ∈ 𝒜 d}
  have hS_prod : ∀ a : Fin N → A, (∀ t, a t ∈ S) → (List.ofFn a).prod = 0 := fun a ha ↦ by
    by_contra hne; choose d hd using fun t ↦ (ha t).2
    let lF : List (Fin N) := List.finRange N
    have hfull : (lF.map a).prod = (List.ofFn a).prod := by rw [← List.ofFn_eq_map]
    let s : Fin (N + 1) → ℤ := fun m ↦ ((lF.take m.val).map d).sum
    have hs_mem : ∀ m : Fin (N + 1), s m ∈ Finset.Icc (-(B : ℤ)) B := fun m ↦ by
      have hpre_ne : ((lF.take m.val).map a).prod ≠ 0 := fun h0 ↦ hne <| by
        rw [← hfull, ← List.take_append_drop m.val lF, List.map_append, List.prod_append, h0,
          zero_mul]
      have hpre_mem := SetLike.list_prod_map_mem_graded (A := 𝒜) (lF.take m.val) d a fun j _ ↦ hd j
      exact Finset.mem_Icc.2
        (hB (s m) fun hb0 ↦ hpre_ne (by rwa [hb0, Submodule.mem_bot] at hpre_mem))
    have hcard_lt : (Finset.Icc (-(B : ℤ)) B).card * k <
        (Finset.univ : Finset (Fin (N + 1))).card := by
      rw [show (Finset.Icc (-(B : ℤ)) B).card = 2 * B + 1 by rw [Int.card_Icc]; omega,
        Finset.card_univ, Fintype.card_fin]
      exact Nat.lt_succ_self N
    obtain ⟨v, -, hfib⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (fun m _ ↦ hs_mem m) hcard_lt
    let F := Finset.filter (fun m : Fin (N + 1) ↦ s m = v) Finset.univ
    let emb := F.orderEmbOfFin rfl
    let idx : Fin (k + 1) → ℕ := fun r ↦ (emb ⟨r.val, lt_of_lt_of_le r.isLt hfib⟩).val
    have hidx_strict : ∀ r : Fin k, idx r.castSucc < idx r.succ := fun r ↦
      Fin.lt_def.1 (emb.strictMono (by simp [Fin.lt_def]))
    have hidx_val : ∀ r : Fin (k + 1), ((lF.take (idx r)).map d).sum = v := fun r ↦
      (Finset.mem_filter.1 (F.orderEmbOfFin_mem rfl ⟨r.val, lt_of_lt_of_le r.isLt hfib⟩)).2
    let sl : Fin k → List (Fin N) :=
      fun j ↦ (lF.drop (idx j.castSucc)).take (idx j.succ - idx j.castSucc)
    let u : Fin k → A := fun j ↦ ((sl j).map a).prod
    have hu_mem : ∀ j : Fin k, u j ∈ L ∧ u j ∈ 𝒜 0 := fun j ↦ by
      have hj_lt := hidx_strict j
      have hj_le : idx j.succ ≤ N := Nat.le_of_lt_succ
        (emb ⟨j.val + 1, lt_of_lt_of_le (Nat.add_lt_add_right j.isLt 1) hfib⟩).isLt
      have hsl_len : (sl j).length = idx j.succ - idx j.castSucc := by
        simp [sl, lF, List.length_finRange]; omega
      have huL : u j ∈ L := list_prod_mem_of_ne_nil hmul
        (List.ne_nil_of_length_pos (by rw [List.length_map, hsl_len]; omega))
        fun x hx ↦ by obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx; exact (ha t).1
      have htake_eq : lF.take (idx j.castSucc) ++ sl j = lF.take (idx j.succ) := by
        dsimp only [sl]; rw [← List.take_add, Nat.add_sub_of_le hj_lt.le]
      have hsum_eq := congrArg (fun w ↦ (w.map d).sum) htake_eq
      rw [List.map_append, List.sum_append, hidx_val j.castSucc, hidx_val j.succ] at hsum_eq
      have h0 : ((sl j).map d).sum = 0 := by omega
      exact ⟨huL, h0 ▸ SetLike.list_prod_map_mem_graded (A := 𝒜) (sl j) d a fun t _ ↦ hd t⟩
    obtain ⟨h0last, hcons⟩ := list_slice_consecutive lF idx fun r ↦ (hidx_strict r).le
    have hprod_cons : (List.ofFn u).prod =
        (((lF.drop (idx 0)).take (idx (Fin.last k) - idx 0)).map a).prod := by
      have hfl := congrArg (fun w ↦ (w.map a).prod) hcons
      rw [List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn] at hfl
      exact hfl
    have hu_zero : (((lF.drop (idx 0)).take (idx (Fin.last k) - idx 0)).map a).prod = 0 :=
      hprod_cons ▸ hk u hu_mem
    have hdecomp : lF = lF.take (idx 0) ++
        ((lF.drop (idx 0)).take (idx (Fin.last k) - idx 0) ++ lF.drop (idx (Fin.last k))) := by
      have hd0 :
          lF.drop (idx (Fin.last k)) = (lF.drop (idx 0)).drop (idx (Fin.last k) - idx 0) := by
        rw [List.drop_drop, Nat.add_sub_of_le h0last]
      rw [hd0, List.take_append_drop, List.take_append_drop]
    have hprod0 := congrArg (fun w ↦ (w.map a).prod) hdecomp
    rw [List.map_append, List.map_append, List.prod_append, List.prod_append, hu_zero, zero_mul,
      mul_zero, hfull] at hprod0
    exact hne hprod0
  refine ⟨N, Nat.mul_pos (by omega) (Nat.succ_pos _),
    fun g hg ↦ list_prod_eq_zero_of_mem_closure hS_prod g fun j ↦ ?_⟩
  rw [← DirectSum.sum_support_decompose 𝒜 (g j)]
  exact sum_mem fun p _ ↦ AddSubgroup.subset_closure
    ⟨hL p (hg j), p, (DirectSum.decompose 𝒜 (g j) p).property⟩

/-- **Pigeonhole nilpotency for homogeneous left ideals**: any homogeneous left ideal `L` of a
finitely supported `ℤ`-graded algebra `A` with nilpotent `L ∩ 𝒜 0` is nilpotent and
`≤ Ring.jacobson A`. -/
theorem isNilpotent_and_le_jacobson_of_isHomogeneous_leftIdeal (hfin : {i | 𝒜 i ≠ ⊥}.Finite)
    {L : Ideal A} (hL : L.IsHomogeneous 𝒜)
    (hzero : ∃ k, ∀ f : Fin k → A, (∀ j, f j ∈ L ∧ f j ∈ 𝒜 0) → (List.ofFn f).prod = 0) :
    IsNilpotent L ∧ L ≤ Ring.jacobson A := by
  obtain ⟨N, hN_pos, hN⟩ := exists_list_prod_eq_zero_of_isHomogeneous_mul 𝒜 hfin
    (L := L.toAddSubgroup) hL (fun _ _ _ hy ↦ L.mul_mem_left _ hy) hzero
  refine ⟨⟨N, ?_⟩, fun x hx ↦ TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦ ⟨N, ?_⟩⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN_pos.ne'
    rw [Ideal.zero_eq_bot, eq_bot_iff]; intro z hz; rw [Submodule.mem_bot, ← one_mul z]
    exact ideal_mul_pow_eq_zero_of_ofFn L 1 (fun g hg ↦ by rw [one_mul, hN g hg]) z hz
  · have h0 := hN (fun _ ↦ y * x) fun _ ↦ L.mul_mem_left y hx
    rwa [List.ofFn_const, List.prod_replicate] at h0

/-- **Pigeonhole nilpotency for homogeneous right ideals**: every element of a homogeneous right
ideal `L` of a finitely supported `ℤ`-graded algebra `A` with nilpotent `L ∩ 𝒜 0` lies in
`Ring.jacobson A`. -/
theorem mem_jacobson_of_isHomogeneous_rightIdeal (hfin : {i | 𝒜 i ≠ ⊥}.Finite)
    {L : AddSubgroup A} (hL : SetLike.IsHomogeneous 𝒜 L) (hright : ∀ x ∈ L, ∀ e : A, x * e ∈ L)
    (hzero : ∃ k, ∀ f : Fin k → A, (∀ j, f j ∈ L ∧ f j ∈ 𝒜 0) → (List.ofFn f).prod = 0)
    ⦃x : A⦄ (hx : x ∈ L) : x ∈ Ring.jacobson A := by
  obtain ⟨N, -, hN⟩ := exists_list_prod_eq_zero_of_isHomogeneous_mul 𝒜 hfin hL
    (fun a b ha _ ↦ hright a ha b) hzero
  refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.2 fun y ↦ ?_
  have h0 := hN (fun _ ↦ x * y) fun _ ↦ hright x hx y
  rw [List.ofFn_const, List.prod_replicate] at h0; exact IsNilpotent.isUnit_one_add ⟨N, h0⟩

private lemma mem_jacobson_of_not_isUnit {R₀ : Type*} [Ring R₀] [IsLocalRing R₀] {x : R₀}
    (hx : ¬ IsUnit x) : x ∈ Ring.jacobson R₀ :=
  TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.2 fun y ↦
    TauCeti.isUnit_add_of_isUnit_of_not_isUnit isUnit_one fun ⟨u, hu⟩ ↦ hx <|
      let hleft : (↑u⁻¹ * y) * x = 1 := by rw [mul_assoc, ← hu, Units.inv_mul]
      isUnit_iff_exists_and_exists.2 ⟨⟨_, mul_eq_one_symm hleft⟩, ⟨_, hleft⟩⟩

private lemma pow_mul_pow_eq_one {M : Type*} [Monoid M] {u y : M} (h : u * y = 1) :
    ∀ n : ℕ, u ^ n * y ^ n = 1
  | 0 => by simp
  | n + 1 => by rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc u y, h, one_mul,
      pow_mul_pow_eq_one h n]

/-- In a finitely supported `ℤ`-graded `R`-algebra `A` whose degree-zero subring `𝒜 0` is local
with nilpotent Jacobson radical, `A` is local and `∀ d ≠ 0, ∀ x ∈ 𝒜 d, x ∈ Ring.jacobson A`. -/
theorem isLocalRing_and_mem_jacobson_of_isLocalRing_gradeZero (hfin : {i | 𝒜 i ≠ ⊥}.Finite)
    [IsLocalRing (𝒜 0)] (hJ₀ : IsNilpotent (Ring.jacobson (𝒜 0))) :
    IsLocalRing A ∧ ∀ d ≠ 0, ∀ x ∈ 𝒜 d, x ∈ Ring.jacobson A := by
  classical
  have h1_ne : (1 : A) ≠ 0 := fun h10 ↦ one_ne_zero (α := 𝒜 0) (Subtype.ext h10)
  have : Nontrivial A := ⟨⟨1, 0, h1_ne⟩⟩
  let B : ℕ := (hfin.toFinset.image Int.natAbs).sup id
  have hB : ∀ i : ℤ, 𝒜 i ≠ ⊥ → i.natAbs ≤ B := fun i hi ↦
    Finset.le_sup (f := (id : ℕ → ℕ)) (Finset.mem_image_of_mem Int.natAbs (hfin.mem_toFinset.2 hi))
  have hnonunit_opp : ∀ {d : ℤ}, d ≠ 0 → ∀ {x y : A} (hx : x ∈ 𝒜 d) (hy : y ∈ 𝒜 (-d)),
      ¬ IsUnit (⟨x * y, by simpa using SetLike.GradedMul.mul_mem hx hy⟩ : 𝒜 0) := by
    rintro d hd x y hx hy ⟨v, hv⟩; let v_inv : 𝒜 0 := ↑v⁻¹
    have hwx : (v_inv : A) * x ∈ 𝒜 d := by simpa using SetLike.GradedMul.mul_mem v_inv.property hx
    have hwxy : ((v_inv : A) * x) * y = 1 := by
      have hval := congrArg (Subtype.val : 𝒜 0 → A) (Units.inv_mul v)
      rw [SetLike.GradeZero.coe_mul, SetLike.GradeZero.coe_one, hv] at hval
      simpa [v_inv, mul_assoc] using hval
    have hpow1 := pow_mul_pow_eq_one hwxy (B + 1)
    have hpow_deg : ((v_inv : A) * x) ^ (B + 1) ∈ 𝒜 ((B + 1 : ℕ) • d) :=
      SetLike.pow_mem_graded (B + 1) hwx
    have hbot : 𝒜 ((B + 1 : ℕ) • d) = ⊥ := by
      by_contra hne_bot; have habs := hB _ hne_bot
      rw [nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] at habs
      have := Nat.le_mul_of_pos_right (B + 1) (Int.natAbs_pos.2 hd); omega
    rw [hbot, Submodule.mem_bot] at hpow_deg; rw [hpow_deg, zero_mul] at hpow1
    exact h1_ne hpow1.symm
  let I : Ideal A :=
    { carrier := {z : A | DirectSum.decompose 𝒜 z 0 ∈ Ring.jacobson (𝒜 0)},
      zero_mem' := by simp,
      add_mem' := fun {a b} ha hb ↦ by
        change DirectSum.decompose 𝒜 (a + b) 0 ∈ Ring.jacobson (𝒜 0)
        rw [DirectSum.decompose_add, DirectSum.add_apply]
        exact (Ring.jacobson (𝒜 0)).add_mem ha hb,
      smul_mem' := fun a z hz ↦ by
        change DirectSum.decompose 𝒜 (a * z) 0 ∈ Ring.jacobson (𝒜 0)
        rw [← DirectSum.sum_support_decompose 𝒜 a, Finset.sum_mul, DirectSum.decompose_sum,
          DirectSum.sum_apply]
        refine (Ring.jacobson (𝒜 0)).sum_mem fun p _ ↦ ?_
        by_cases hp0 : p = 0
        · subst hp0
          rw [show DirectSum.decompose 𝒜 ((DirectSum.decompose 𝒜 a 0 : A) * z) 0 =
            DirectSum.decompose 𝒜 a 0 * DirectSum.decompose 𝒜 z 0 from Subtype.ext
              (DirectSum.coe_decompose_mul_of_left_mem_zero 𝒜 (DirectSum.decompose 𝒜 a 0).property)]
          exact (Ring.jacobson (𝒜 0)).mul_mem_left _ hz
        · have hmem0 : (DirectSum.decompose 𝒜 a p : A) *
              (DirectSum.decompose 𝒜 z (-p) : A) ∈ 𝒜 0 := by
            simpa using SetLike.GradedMul.mul_mem (DirectSum.decompose 𝒜 a p).property
              (DirectSum.decompose 𝒜 z (-p)).property
          have hcoe := DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (b := z) (j := -p)
            (DirectSum.decompose 𝒜 a p).property
          rw [add_neg_cancel] at hcoe
          rw [show DirectSum.decompose 𝒜 ((DirectSum.decompose 𝒜 a p : A) * z) 0 =
            ⟨_, hmem0⟩ from Subtype.ext hcoe]
          exact mem_jacobson_of_not_isUnit
            (hnonunit_opp hp0 (DirectSum.decompose 𝒜 a p).property (DirectSum.decompose 𝒜 z
              (-p)).property) }
  have hI_hom : I.IsHomogeneous 𝒜 := fun p z hz ↦ by
    change DirectSum.decompose 𝒜 (DirectSum.decompose 𝒜 z p : A) 0 ∈ Ring.jacobson (𝒜 0)
    by_cases hp0 : p = 0
    · subst hp0; rwa [decompose_eq_same 𝒜 (DirectSum.decompose 𝒜 z 0).property]
    · rw [decompose_eq_zero_of_ne 𝒜 (DirectSum.decompose 𝒜 z p).property hp0]
      exact (Ring.jacobson (𝒜 0)).zero_mem
  have hpow : ∀ (m : ℕ) (f : Fin m → A), (∀ j, f j ∈ I ∧ f j ∈ 𝒜 0) →
      ∃ w ∈ Ring.jacobson (𝒜 0) ^ m, (w : A) = (List.ofFn f).prod := by
    intro m; induction m with
    | zero => exact fun _ _ ↦
        ⟨1, by rw [(Ring.jacobson (𝒜 0)).pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top, rfl⟩
    | succ m ih =>
        intro f hf; obtain ⟨w, hw, hweq⟩ := ih (fun j ↦ f j.succ) fun j ↦ hf j.succ
        have hf0 : ⟨f 0, (hf 0).2⟩ ∈ Ring.jacobson (𝒜 0) :=
          decompose_eq_same 𝒜 (hf 0).2 ▸ (hf 0).1
        exact ⟨⟨f 0, (hf 0).2⟩ * w, (Ideal.IsTwoSided.pow_succ (I := Ring.jacobson (𝒜 0)) m).symm ▸
          Submodule.mul_mem_mul hf0 hw, by simp [List.ofFn_succ, SetLike.GradeZero.coe_mul, hweq]⟩
  obtain ⟨k, hk⟩ := hJ₀
  have hI_le : I ≤ Ring.jacobson A :=
    (isNilpotent_and_le_jacobson_of_isHomogeneous_leftIdeal 𝒜 hfin hI_hom ⟨k, fun f hf ↦ by
      obtain ⟨w, hw, hweq⟩ := hpow k f hf; rw [hk, Ideal.zero_eq_bot, Submodule.mem_bot] at hw
      rw [← hweq, hw, ZeroMemClass.coe_zero]⟩).2
  let incl : 𝒜 0 →* A := { toFun x := x.val, map_one' := rfl, map_mul' _ _ := rfl }
  have isUnit_of_degZero {z : A} (hz : IsUnit (DirectSum.decompose 𝒜 z 0)) : IsUnit z := by
    obtain ⟨v, hv⟩ := hz
    have hdiff : z - (v : A) ∈ Ring.jacobson A := hI_le <| by
      change DirectSum.decompose 𝒜 (z - (v : A)) 0 ∈ Ring.jacobson (𝒜 0)
      rw [DirectSum.decompose_sub, DirectSum.sub_apply, ← hv,
        decompose_eq_same 𝒜 (v : 𝒜 0).property,
        sub_self]
      exact (Ring.jacobson (𝒜 0)).zero_mem
    exact isUnit_of_map_unit (Ideal.Quotient.mk (Ring.jacobson A)) z
      ((Ideal.Quotient.eq.2 hdiff : Ideal.Quotient.mk (Ring.jacobson A) z = _) ▸
        (v.isUnit.map incl).map _)
  refine ⟨⟨fun {a b} hab ↦ ?_⟩, fun d hd x hx ↦ hI_le ?_⟩
  · have hab0 : DirectSum.decompose 𝒜 a 0 + DirectSum.decompose 𝒜 b 0 = 1 := by
      rw [← DirectSum.add_apply, ← DirectSum.decompose_add, hab]
      exact decompose_eq_same 𝒜 (SetLike.GradedOne.one_mem (A := 𝒜))
    exact (IsLocalRing.isUnit_or_isUnit_of_add_one hab0).imp isUnit_of_degZero isUnit_of_degZero
  · change DirectSum.decompose 𝒜 x 0 ∈ Ring.jacobson (𝒜 0)
    rw [decompose_eq_zero_of_ne 𝒜 hx hd]; exact (Ring.jacobson (𝒜 0)).zero_mem

/-- In a finitely supported `ℤ`-graded `R`-algebra `A` whose degree-zero subring `𝒜 0` is local
with nilpotent Jacobson radical, `A` is a local ring. -/
theorem isLocalRing_of_isLocalRing_gradeZero (hfin : {i | 𝒜 i ≠ ⊥}.Finite) [IsLocalRing (𝒜 0)]
    (hJ₀ : IsNilpotent (Ring.jacobson (𝒜 0))) : IsLocalRing A :=
  (isLocalRing_and_mem_jacobson_of_isLocalRing_gradeZero 𝒜 hfin hJ₀).1

/-- In a finitely supported `ℤ`-graded `R`-algebra `A` whose degree-zero subring `𝒜 0` is local
and left Artinian, `A` is a local ring. -/
theorem isLocalRing_of_isArtinianRing_gradeZero (hfin : {i | 𝒜 i ≠ ⊥}.Finite) [IsLocalRing (𝒜 0)]
    [IsArtinianRing (𝒜 0)] : IsLocalRing A :=
  isLocalRing_of_isLocalRing_gradeZero 𝒜 hfin (IsArtinianRing.isNilpotent_jacobson (𝒜 0))

end GradedRingLemmas

end PaperLib.GradedAlgebra

/-! ### 3. Graded Jacobson Radical (GG5) -/

namespace PaperLib.GradedModuleCat

open TauCeti TauCeti.GradedModuleCat
open scoped PaperLib.GradedModuleCat

universe u

section GradedJacobson
variable {R : Type u} [CommRing R] [IsArtinianRing R] {Λ : Type u} [Ring Λ] [Algebra R Λ]
  [Module.Finite R Λ] {𝒜 : ℤ → Submodule R Λ} [GradedAlgebra 𝒜]

omit [GradedAlgebra 𝒜] in
/-- Over an Artin `R`-algebra `Λ`, `Module.jacobson Λ X = Ring.jacobson Λ • ⊤` (GG5). -/
theorem jacobson_eq_jacobson_smul_top (X : GradedModuleCat.{u} 𝒜) :
    Module.jacobson Λ X = Ring.jacobson Λ • (⊤ : Submodule Λ X) := by
  have : IsArtinianRing Λ := IsArtinianRing.of_finite R Λ
  have := TauCeti.isSemisimpleModule_quotient_jacobson_smul_top Λ X
  exact le_antisymm (Module.jacobson_le_of_eq_bot (IsSemisimpleModule.jacobson_eq_bot Λ _))
    (Ring.jacobson_smul_top_le Λ X)

/-- Over a `ℤ`-graded Artin `R`-algebra `Λ`, `Module.jacobson Λ X` is homogeneous (GG5). -/
theorem isHomogeneous_jacobson (X : GradedModuleCat.{u} 𝒜) :
    SetLike.IsHomogeneous X.grading.piece (Module.jacobson Λ X) := by
  classical
  have : IsArtinianRing Λ := IsArtinianRing.of_finite R Λ
  have hJ_hom := PaperLib.GradedAlgebra.isHomogeneous_jacobson_of_isArtinianRing 𝒜
  rw [jacobson_eq_jacobson_smul_top X]; intro p z hz
  refine Submodule.smul_induction_on hz (fun a ha x _ ↦ ?_) (fun _ _ hu hv ↦ ?_)
  · rw [← DirectSum.sum_support_decompose 𝒜 a, Finset.sum_smul, DirectSum.decompose_sum,
      DirectSum.sum_apply, Submodule.coe_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hf : LinearMap.IsHomogeneous (Algebra.lsmul R R X (DirectSum.decompose 𝒜 a i : Λ))
        X.grading.piece X.grading.piece i :=
      LinearMap.isHomogeneous_def.2 fun _ _ hy ↦ by
        simpa [add_comm] using SetLike.GradedSMul.smul_mem (DirectSum.decompose 𝒜 a i).property hy
    have hmap := hf.map_decompose (p - i) x; rw [sub_add_cancel] at hmap
    simpa only [Algebra.lsmul_coe] using
      hmap ▸ Submodule.smul_mem_smul (hJ_hom i ha) Submodule.mem_top
  · rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
    exact Submodule.add_mem _ hu hv

/-- The graded Jacobson radical `rad X` as an object of `GradedModuleCat 𝒜` (GG5). -/
noncomputable abbrev radGradedObj (X : GradedModuleCat.{u} 𝒜) : GradedModuleCat.{u} 𝒜 where
  carrier := Module.jacobson Λ X
  grading := X.grading.submodule (Module.jacobson Λ X) (isHomogeneous_jacobson X)
  gradedSMul := ⟨fun {_ _} _ _ ha hx ↦ by
    rw [InternalGrading.mem_submodule_piece] at hx ⊢
    exact SetLike.GradedSMul.smul_mem (B := X.grading.piece) ha hx⟩

theorem mem_radGradedObj_piece_iff (X : GradedModuleCat.{u} 𝒜) (p : ℤ) (x : radGradedObj X) :
    x ∈ (radGradedObj X).grading.piece p ↔ (x : X) ∈ X.grading.piece p :=
  X.grading.mem_submodule_piece (Module.jacobson Λ X) (isHomogeneous_jacobson X)

/-- The canonical graded monomorphism `radGradedObj X ⟶ X` given by submodule inclusion. -/
noncomputable def radGradedIncl (X : GradedModuleCat.{u} 𝒜) : radGradedObj X ⟶ X :=
  ofHom (M := radGradedObj X) (Module.jacobson Λ X).subtype <|
    X.grading.isHomogeneous_subtype (Module.jacobson Λ X) (isHomogeneous_jacobson X)

theorem radGradedIncl_def (X : GradedModuleCat.{u} 𝒜) :
    radGradedIncl X = ofHom (M := radGradedObj X) (Module.jacobson Λ X).subtype
      (X.grading.isHomogeneous_subtype (Module.jacobson Λ X) (isHomogeneous_jacobson X)) := (rfl)

@[simp] theorem hom_radGradedIncl (X : GradedModuleCat.{u} 𝒜) :
    (radGradedIncl X).hom = (Module.jacobson Λ X).subtype := (rfl)

/-- Forgetting the grading carries `radGradedIncl X` to `(Module.jacobson Λ X).subtype` (GG5). -/
theorem toModuleCat_map_radGradedIncl_hom (X : GradedModuleCat.{u} 𝒜) :
    (toModuleCat.map (radGradedIncl X)).hom = (Module.jacobson Λ X).subtype := hom_radGradedIncl X

instance instMonoRadGradedIncl (X : GradedModuleCat.{u} 𝒜) : Mono (radGradedIncl X) :=
  (mono_iff_injective (radGradedIncl X)).2 (by rw [hom_radGradedIncl]; exact Subtype.val_injective)

/-- If `X` is finite over `Λ`, then `radGradedObj X` is finite over `Λ`. -/
instance instModuleFiniteRadGradedObj (X : GradedModuleCat.{u} 𝒜) [Module.Finite Λ X] :
    Module.Finite Λ (radGradedObj X) := by
  have : IsArtinianRing Λ := IsArtinianRing.of_finite R Λ
  exact inferInstanceAs (Module.Finite Λ (Module.jacobson Λ X))

end GradedJacobson

/-! ### 4. Gradability, Indecomposability, Direct Summands, and Shift Uniqueness (GG2 & GG3) -/

section GradabilityAndKrullSchmidt

private noncomputable def biproductAppendIso {C : Type*} [Category* C] [HasZeroMorphisms C]
    [HasFiniteBiproducts C] [HasBinaryBiproducts C] {n₁ n₂ : ℕ} (W₁ : Fin n₁ → C)
    (W₂ : Fin n₂ → C) : biproduct W₁ ⊞ biproduct W₂ ≅ biproduct (Fin.append W₁ W₂) :=
  (TauCeti.biproductSumIso W₁ W₂).symm ≪≫ (biproduct.whiskerEquiv finSumFinEquiv fun
    | .inl _ => eqToIso (by simp [finSumFinEquiv_apply_left])
    | .inr _ => eqToIso (by simp [finSumFinEquiv_apply_right]))

private lemma fin_append_forall {α : Type*} (P : α → Prop) {n₁ n₂ : ℕ} {W₁ : Fin n₁ → α}
    {W₂ : Fin n₂ → α} (h₁ : ∀ i, P (W₁ i)) (h₂ : ∀ j, P (W₂ j)) (idx : Fin (n₁ + n₂)) :
    P (Fin.append W₁ W₂ idx) :=
  idx.addCases (fun i ↦ by rw [Fin.append_left]; exact h₁ i)
    fun j ↦ by rw [Fin.append_right]; exact h₂ j

variable {R : Type u} [CommRing R] {Λ : Type u} [Ring Λ] [Algebra R Λ]

/-- An ungraded `Λ`-module `M : ModuleCat.{u} Λ` is gradable with respect to `𝒜` if it is
isomorphic in `ModuleCat Λ` to `toModuleCat.obj X` for some `Λ`-finite `X : GradedModuleCat 𝒜`. -/
def IsGradable (𝒜 : ℤ → Submodule R Λ) (M : ModuleCat.{u} Λ) : Prop :=
  ∃ X : GradedModuleCat.{u} 𝒜, Module.Finite Λ X ∧ Nonempty (toModuleCat.obj X ≅ M)

theorem isGradable_def (𝒜 : ℤ → Submodule R Λ) (M : ModuleCat.{u} Λ) :
    IsGradable 𝒜 M =
      ∃ X : GradedModuleCat.{u} 𝒜, Module.Finite Λ X ∧ Nonempty (toModuleCat.obj X ≅ M) := (rfl)

theorem isGradable_iff (𝒜 : ℤ → Submodule R Λ) (M : ModuleCat.{u} Λ) :
    IsGradable 𝒜 M ↔
      ∃ X : GradedModuleCat.{u} 𝒜, Module.Finite Λ X ∧ Nonempty (toModuleCat.obj X ≅ M) := Iff.rfl

section GeneralGradability
variable {𝒜 : ℤ → Submodule R Λ}

private theorem hom_finset_sum {ι : Type*} (s : Finset ι) {M N : GradedModuleCat.{u} 𝒜}
    (f : ι → (M ⟶ N)) : (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom :=
  map_sum ({ toFun g := g.hom, map_zero' := rfl, map_add' _ _ := rfl } : (M ⟶ N) →+ (M →ₗ[Λ] N)) f s

theorem IsGradable.of_iso {M N : ModuleCat.{u} Λ} (hM : IsGradable 𝒜 M) (e : M ≅ N) :
    IsGradable 𝒜 N := let ⟨X, hX, ⟨eX⟩⟩ := hM; ⟨X, hX, ⟨eX ≪≫ e⟩⟩

theorem isGradable_toModuleCat (X : GradedModuleCat.{u} 𝒜) [Module.Finite Λ X] :
    IsGradable 𝒜 (toModuleCat.obj X) := ⟨X, inferInstance, ⟨Iso.refl _⟩⟩

theorem isGradable_of_isZero {M : ModuleCat.{u} Λ} (hM : IsZero M) : IsGradable 𝒜 M := by
  have : Subsingleton (0 : GradedModuleCat.{u} 𝒜) :=
    ModuleCat.subsingleton_of_isZero (toModuleCat.map_isZero (isZero_zero _))
  exact ⟨0, inferInstance, ⟨(toModuleCat.map_isZero (isZero_zero _)).iso hM⟩⟩

theorem isGradable_zero : IsGradable 𝒜 (0 : ModuleCat.{u} Λ) := isGradable_of_isZero (isZero_zero _)

private theorem moduleFinite_biproduct {J : Type} [Finite J] (Y : J → GradedModuleCat.{u} 𝒜)
    (hY : ∀ j, Module.Finite Λ (Y j)) : Module.Finite Λ (biproduct Y : GradedModuleCat.{u} 𝒜) := by
  let _ := Fintype.ofFinite J
  let e := toModuleCat.mapBiproduct Y ≪≫ ModuleCat.biproductIsoPi fun j ↦ toModuleCat.obj (Y j)
  exact Module.Finite.equiv
    (e.symm.toLinearEquiv : (∀ j, Y j) ≃ₗ[Λ] (biproduct Y : GradedModuleCat.{u} 𝒜))

theorem IsGradable.biprod {M N : ModuleCat.{u} Λ} (hM : IsGradable 𝒜 M) (hN : IsGradable 𝒜 N) :
    IsGradable 𝒜 (M ⊞ N) := by
  obtain ⟨X, _, ⟨eX⟩⟩ := hM; obtain ⟨Y, _, ⟨eY⟩⟩ := hN
  let e := toModuleCat.mapBiprod X Y ≪≫ ModuleCat.biprodIsoProd (toModuleCat.obj X)
    (toModuleCat.obj Y)
  have : Module.Finite Λ (ModuleCat.of Λ (toModuleCat.obj X × toModuleCat.obj Y)) :=
    inferInstanceAs (Module.Finite Λ (X × Y))
  exact ⟨X ⊞ Y, Module.Finite.equiv e.symm.toLinearEquiv,
    ⟨toModuleCat.mapBiprod X Y ≪≫ biprod.mapIso eX eY⟩⟩

theorem IsGradable.biproduct {J : Type} [Finite J] {M : J → ModuleCat.{u} Λ}
    (hM : ∀ j, IsGradable 𝒜 (M j)) : IsGradable 𝒜 (biproduct M) := by
  let _ := Fintype.ofFinite J; choose X hX eX using hM
  exact ⟨Limits.biproduct X, moduleFinite_biproduct X hX,
    ⟨toModuleCat.mapBiproduct X ≪≫ biproduct.mapIso fun j ↦ (eX j).some⟩⟩

/-- Indecomposability in `GradedModuleCat 𝒜` is invariant under degree shift. -/
theorem indecomposable_shiftObj {X : GradedModuleCat.{u} 𝒜} (hX : Indecomposable X) (i : ℤ) :
    Indecomposable (X.shiftObj i) :=
  (((shift 𝒜) ^ i).functor.indecomposable_obj_of_map_bijective hX
    (((shift 𝒜) ^ i).fullyFaithfulFunctor.map_bijective X X)).of_iso ((shiftPowIso 𝒜 i).app X)

@[simp] theorem indecomposable_shiftObj_iff (X : GradedModuleCat.{u} 𝒜) (i : ℤ) :
    Indecomposable (X.shiftObj i) ↔ Indecomposable X :=
  ⟨fun h ↦ (indecomposable_shiftObj h (-i)).of_iso
      (isoMk (LinearEquiv.refl Λ X) fun _ _ ↦ by simp), fun h ↦ indecomposable_shiftObj h i⟩

end GeneralGradability

section ArtinAlgebra
variable [IsArtinianRing R] [Module.Finite R Λ] {𝒜 : ℤ → Submodule R Λ} [GradedAlgebra 𝒜]

/-- For any `Λ`-finite indecomposable `X : GradedModuleCat 𝒜` over a `ℤ`-graded Artin `R`-algebra,
the ungraded endomorphism ring `Module.End Λ X` is local. -/
theorem isLocalRing_moduleEnd_of_indecomposable (X : GradedModuleCat.{u} 𝒜) [Module.Finite Λ X]
    (hX : Indecomposable X) : IsLocalRing (Module.End Λ X) := by
  have : IsLocalRing (End X) := TauCeti.isLocalRing_end_of_indecomposable (R := R) hX
  have : Nontrivial (endGrading X 0) := (endRingEquivEndGradingZero X).symm.toEquiv.nontrivial
  have : IsLocalRing (endGrading X 0) := IsLocalRing.of_surjective'
    (endRingEquivEndGradingZero X).toRingHom (endRingEquivEndGradingZero X).surjective
  have : Module.Finite R (endGrading X 0) := Module.Finite.equiv (endGradingEquivHomShift X 0).symm
  have : IsScalarTower R (endGrading X 0) (endGrading X 0) :=
    ⟨fun r f g ↦ Subtype.ext (smul_mul_assoc r f.val g.val)⟩
  have := IsArtinianRing.of_finite R (endGrading X 0)
  exact PaperLib.GradedAlgebra.isLocalRing_of_isArtinianRing_gradeZero (endGrading X)
    (finite_endGrading_ne_bot X)

/-- **GG2(a)**: A `Λ`-finite `X : GradedModuleCat 𝒜` is indecomposable iff `toModuleCat.obj X` is
indecomposable in `ModuleCat Λ`. -/
theorem indecomposable_iff_toModuleCat (X : GradedModuleCat.{u} 𝒜) [Module.Finite Λ X] :
    Indecomposable X ↔ Indecomposable (toModuleCat.obj X) := by
  refine ⟨fun hX ↦ ?_, fun hM ↦ ⟨fun hz ↦ hM.1 (toModuleCat.map_isZero hz), fun Y Z e ↦ ?_⟩⟩
  · have := isLocalRing_moduleEnd_of_indecomposable X hX
    exact TauCeti.indecomposable_of_injective_of_isLocalRing (R := Module.End Λ X)
      ModuleCat.Hom.hom (fun _ _ ↦ ModuleCat.hom_ext) rfl rfl fun _ ↦ rfl
  · have liftZero {W : GradedModuleCat.{u} 𝒜} (hW : IsZero (toModuleCat.obj W)) : IsZero W :=
      (IsZero.iff_id_eq_zero W).2 (toModuleCat.map_injective <| by
        rw [toModuleCat.map_id, toModuleCat.map_zero]; exact (IsZero.iff_id_eq_zero _).1 hW)
    exact (hM.2 _ _ (toModuleCat.mapIso e ≪≫ toModuleCat.mapBiprod Y Z)).imp liftZero liftZero

omit [GradedAlgebra 𝒜] in
/-- **Graded Krull–Schmidt existence**: every `Λ`-finite `X : GradedModuleCat 𝒜` is isomorphic to
a finite biproduct `⨁ i : Fin n, Y i` of `Λ`-finite indecomposable graded modules. -/
theorem exists_indecomposable_biproduct_iso (X : GradedModuleCat.{u} 𝒜) [Module.Finite Λ X] :
    ∃ (n : ℕ) (Y : Fin n → GradedModuleCat.{u} 𝒜),
      (∀ i, Module.Finite Λ (Y i)) ∧ (∀ i, Indecomposable (Y i)) ∧ Nonempty (X ≅ ⨁ Y) := by
  obtain ⟨n, f, hf, hloc⟩ := TauCeti.exists_completeOrthogonalIdempotents_isLocalRing_corner_end R X
  obtain ⟨Y, hYloc, ⟨e⟩⟩ := hf.exists_iso_biproduct_of_isLocalRing_corner hloc
  exact ⟨n, Y, fun i ↦ Module.Finite.of_surjective (e.hom ≫ biproduct.π Y i).hom
    ((epi_iff_surjective (e.hom ≫ biproduct.π Y i)).1 inferInstance),
    fun i ↦ by have := hYloc i; exact TauCeti.indecomposable_of_isLocalRing_end, ⟨e⟩⟩

/-- **GG2(b)**: In `ModuleCat Λ` over a `ℤ`-graded Artin `R`-algebra `Λ`, any retract (direct
summand) of a gradable module is gradable. -/
theorem isGradable_of_retract {M N : ModuleCat.{u} Λ} (r : Retract M N) (hN : IsGradable 𝒜 N) :
    IsGradable 𝒜 M := by
  have : IsArtinianRing Λ := IsArtinianRing.of_finite R Λ
  obtain ⟨X, _, ⟨eXN⟩⟩ := hN
  have : Module.Finite Λ N := Module.Finite.equiv (eXN.toLinearEquiv : X ≃ₗ[Λ] N)
  have : Module.Finite Λ M := Module.Finite.of_surjective r.r.hom
    fun x ↦ ⟨r.i.hom x, LinearMap.congr_fun (congrArg ModuleCat.Hom.hom r.retract) x⟩
  have hidem : (𝟙 N - r.r ≫ r.i) ≫ (𝟙 N - r.r ≫ r.i) = 𝟙 N - r.r ≫ r.i := by
    simp [Preadditive.sub_comp, Preadditive.comp_sub, reassoc_of% r.retract]
  obtain ⟨K, iK, rK, hK1, hK2⟩ := IsIdempotentComplete.idempotents_split N _ hidem
  have : Module.Finite Λ K := Module.Finite.of_surjective rK.hom
    fun x ↦ ⟨iK.hom x, LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hK1) x⟩
  obtain ⟨_, PM, hPM, ⟨eM⟩⟩ := TauCeti.exists_indecomposable_iso_biproduct M
  obtain ⟨mK, PK, hPK, ⟨eK⟩⟩ := TauCeti.exists_indecomposable_iso_biproduct K
  obtain ⟨_, Y, hYfin, hYind, ⟨eX⟩⟩ := exists_indecomposable_biproduct_iso X
  obtain ⟨σ, hσ⟩ := TauCeti.exists_equiv_iso_of_iso_biproduct
    (TauCeti.isoBiprodOfRetracts r.i r.r iK rK r.retract hK1 (by rw [hK2]; abel) ≪≫
      biprod.mapIso eM eK ≪≫ biproductAppendIso PM PK)
    (eXN.symm ≪≫ toModuleCat.mapIso eX ≪≫ toModuleCat.mapBiproduct Y)
    (fin_append_forall Indecomposable hPM hPK)
    fun i ↦ (indecomposable_iff_toModuleCat (Y i)).1 (hYind i)
  refine IsGradable.of_iso (IsGradable.biproduct fun i ↦ ?_) eM.symm
  have := hYfin (σ (Fin.castAdd mK i)); have hi := (hσ (Fin.castAdd mK i)).some
  rw [Fin.append_left] at hi
  exact IsGradable.of_iso (isGradable_toModuleCat (Y (σ (Fin.castAdd mK i)))) hi.symm

/-- **GG3 (Gordon–Green shift uniqueness)**: if `X, Y : GradedModuleCat 𝒜` are indecomposable
with `X` finite over `Λ` and `toModuleCat.obj X ≅ toModuleCat.obj Y`, then `X ≅ Y.shiftObj i` for
some `i : ℤ`. -/
theorem exists_shiftObj_iso_of_toModuleCat_iso (X Y : GradedModuleCat.{u} 𝒜)
    [Module.Finite Λ X] (hX : Indecomposable X) (hY : Indecomposable Y)
    (e : toModuleCat.obj X ≅ toModuleCat.obj Y) : ∃ i : ℤ, Nonempty (X ≅ Y.shiftObj i) := by
  classical
  let φ : X →ₗ[Λ] Y := e.hom.hom; let ψ : Y →ₗ[Λ] X := e.inv.hom
  let y := (homShiftDirectSumEquivRing X Y).symm φ; let S := y.support
  have hy_sum : ∑ j ∈ S, (y j).hom = φ := by
    simpa only [map_sum, homShiftDirectSumEquivRing_of, LinearEquiv.apply_symm_apply, y] using
      congrArg (homShiftDirectSumEquivRing X Y) (DirectSum.sum_support_of y)
  let θ : ∀ j : ℤ, Y.shiftObj j ⟶ X := fun j ↦
    ofHom (Y.grading.homogeneousPartOfGradedSMul X.grading 𝒜 ψ j) <| LinearMap.isHomogeneous_def.2
      fun _ _ hz ↦ by
        rw [mem_shiftObj_piece_iff] at hz
        simpa only [add_zero, sub_add_cancel] using
          (Y.grading.isHomogeneous_homogeneousPartOfGradedSMul X.grading 𝒜 ψ j).map_mem hz
  have hid_hom : ψ ∘ₗ φ = LinearMap.id := LinearMap.ext fun x ↦
    congrArg (fun f : toModuleCat.obj X ⟶ toModuleCat.obj X ↦ f.hom x) e.hom_inv_id
  let compΨ : (X →ₗ[Λ] Y) →+ (X →ₗ[Λ] X) := AddMonoidHom.mk' (ψ ∘ₗ ·) fun _ _ ↦ by ext; simp
  let part0 : (X →ₗ[Λ] X) →+ (X →ₗ[Λ] X) := AddMonoidHom.mk'
    (X.grading.homogeneousPartOfGradedSMul X.grading 𝒜 · 0)
    (X.grading.homogeneousPartOfGradedSMul_add X.grading 𝒜 · · 0)
  have hsum_id : ∑ j ∈ S, y j ≫ θ j = 𝟙 X := hom_ext <| by
    rw [hom_id, ← X.grading.homogeneousPartOfGradedSMul_eq_self X.grading 𝒜 LinearMap.id 0
      (LinearMap.isHomogeneous_id _), ← hid_hom, ← hy_sum, hom_finset_sum]
    change ∑ j ∈ S, (y j ≫ θ j).hom = part0 (compΨ (∑ j ∈ S, (y j).hom))
    rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcomp := X.grading.homogeneousPartOfGradedSMul_comp Y.grading 𝒜 X.grading ψ j
      (isHomogeneous_hom_to_shiftRing X Y (y j))
    rw [neg_add_cancel] at hcomp; rw [hom_comp]
    simpa only [θ, part0, compΨ, hom_ofHom, AddMonoidHom.mk'_apply] using hcomp.symm
  have : IsLocalRing (End X) := TauCeti.isLocalRing_end_of_indecomposable (R := R) hX
  obtain ⟨i, -, hi⟩ := IsLocalRing.exists_of_isUnit_sum (s := S) (f := fun j ↦ End.of (y j ≫ θ j))
    (by convert isUnit_one (M := End X)
        exact End.ext (by simpa only [End.sum_asHom, End.one_asHom] using hsum_id))
  have hYi : Indecomposable (Y.shiftObj i) := indecomposable_shiftObj hY i
  have : IsIso (y i) := TauCeti.isIso_of_isIso_comp
    (fun h ↦ hX.1 ((IsZero.iff_id_eq_zero X).2 h))
    (fun _ hf ↦ TauCeti.idempotent_eq_zero_or_id_of_indecomposable hYi hf) (y i) (θ i)
    ((isUnit_iff_isIso _).1 hi)
  exact ⟨i, ⟨asIso (y i)⟩⟩

end ArtinAlgebra

end GradabilityAndKrullSchmidt

/-! ### 5. Graded Projectives, Projective Covers, and Minimal Presentations (GG6) -/

section GradedProjectiveCovers
variable {R : Type u} [CommRing R] {Λ : Type u} [Ring Λ] [Algebra R Λ]
  {𝒜 : ℤ → Submodule R Λ} [GradedAlgebra 𝒜]

/-- Over any `ℤ`-graded `R`-algebra `Λ`, `P : GradedModuleCat 𝒜` is projective iff its underlying
module is projective over `Λ` (GG6). -/
theorem projective_iff_module_projective (P : GradedModuleCat.{u} 𝒜) :
    Projective P ↔ Module.Projective Λ P := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ projective_of_module_projective P⟩
  let x : ∀ i : (Σ p : ℤ, P.grading.piece p), P.grading.piece i.1 := Sigma.snd
  have : Epi (freeLift x) := (epi_iff_surjective _).2 <| (freeLift_surjective_iff x).2 <| by
    classical rw [eq_top_iff]; intro y _; rw [← DirectSum.sum_support_decompose P.grading.piece y]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.subset_span ⟨⟨p, _⟩, rfl⟩
  refine Module.Projective.of_split (Projective.factorThru (𝟙 P) (freeLift x)).hom
    (freeLift x).hom (LinearMap.ext fun z ↦ ?_)
  simpa only [hom_comp, LinearMap.comp_apply, hom_id, LinearMap.id_apply] using
    congrArg (fun f ↦ f.hom z) (Projective.factorThru_comp (𝟙 P) (freeLift x))

section ArtinCovers
variable [IsArtinianRing R] [Module.Finite R Λ]

/-- **GG6 (Graded projective covers)**: every `Λ`-finite `X : GradedModuleCat 𝒜` admits a
`Λ`-finite graded projective `P` and `p : P ⟶ X` with `Epi p` and
`TauCeti.IsProjectiveCover p.hom`. -/
theorem exists_graded_projectiveCover (X : GradedModuleCat.{u} 𝒜) [Module.Finite Λ X] :
    ∃ (P : GradedModuleCat.{u} 𝒜) (p : P ⟶ X),
      Module.Finite Λ P ∧ Projective P ∧ Epi p ∧ TauCeti.IsProjectiveCover p.hom := by
  classical
  have : IsArtinianRing Λ := IsArtinianRing.of_finite R Λ
  suffices ∀ (n : ℕ) {ι : Type} [Fintype ι], Fintype.card ι = n →
      ∀ (Y : ι → GradedModuleCat.{u} 𝒜) (p : biproduct Y ⟶ X),
        (∀ i, Module.Finite Λ (Y i)) → (∀ i, Projective (Y i)) → (∀ i, Indecomposable (Y i)) →
        Epi p → ∃ (P : GradedModuleCat.{u} 𝒜) (q : P ⟶ X),
          Module.Finite Λ P ∧ Projective P ∧ Epi q ∧ TauCeti.IsProjectiveCover q.hom by
    obtain ⟨I, hI, d, f, hf⟩ := exists_finite_free_surjection X; let _ : Finite I := hI
    obtain ⟨n, Y, hYfin, hYind, ⟨φ⟩⟩ := exists_indecomposable_biproduct_iso (free 𝒜 d)
    have hYproj : ∀ i, Projective (Y i) := fun i ↦ (projective_iff_module_projective (Y i)).2 <|
      Module.Projective.of_split (biproduct.ι Y i ≫ φ.inv).hom (φ.hom ≫ biproduct.π Y i).hom <|
        LinearMap.ext fun z ↦ by
          simpa only [hom_comp, LinearMap.comp_apply, hom_id, LinearMap.id_apply] using
            congrArg (fun g ↦ g.hom z)
              (show (biproduct.ι Y i ≫ φ.inv) ≫ (φ.hom ≫ biproduct.π Y i) = 𝟙 (Y i) by simp)
    exact this n (Fintype.card_fin n) Y (φ.inv ≫ f) hYfin hYproj hYind ((epi_iff_surjective _).2 <|
      by rw [hom_comp]; exact hf.comp ((isIso_iff_bijective φ.inv).1 inferInstance).2)
  intro n; induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro ι _ hcard Y p hYfin hYproj hYind hp
  let Q : GradedModuleCat.{u} 𝒜 := biproduct Y
  have : Module.Finite Λ Q := moduleFinite_biproduct Y hYfin
  have hmod : ∀ i, Module.Projective Λ (Y i) := fun i ↦
    (projective_iff_module_projective (Y i)).1 (hYproj i)
  have hQmod : Module.Projective Λ Q := Module.Projective.of_equiv
    ((DirectSum.linearEquivFunOnFintype Λ ι fun i ↦ (Y i : Type u)).trans
      (toModuleCat.mapBiproduct Y ≪≫
        ModuleCat.biproductIsoPi fun i ↦ toModuleCat.obj (Y i)).symm.toLinearEquiv)
  by_cases hle : LinearMap.ker p.hom ≤ Module.jacobson Λ Q
  · exact ⟨Q, p, inferInstance, projective_of_module_projective Q, hp,
      ⟨hQmod, (epi_iff_surjective p).1 hp, TauCeti.isSuperfluous_of_le_jacobson hle⟩⟩
  · obtain ⟨w, hw_ker, hw_rad⟩ := Set.not_subset.1 hle
    have hex_deg : ∃ d : ℤ,
        (DirectSum.decompose Q.grading.piece w d : Q) ∉ Module.jacobson Λ Q := by
      by_contra! hall; apply hw_rad; rw [← DirectSum.sum_support_decompose Q.grading.piece w]
      exact Submodule.sum_mem _ fun d _ ↦ hall d
    obtain ⟨d, hwd_rad⟩ := hex_deg
    let x : Q := DirectSum.decompose Q.grading.piece w d
    have hx_deg : x ∈ Q.grading.piece d := (DirectSum.decompose Q.grading.piece w d).property
    have hx_ker : x ∈ LinearMap.ker p.hom := p.isHomogeneous.isHomogeneous_ker d hw_ker
    have hex_i : ∃ i₀ : ι, (biproduct.π Y i₀).hom x ∉ Module.jacobson Λ (Y i₀) := by
      by_contra! hall; apply hwd_rad; change x ∈ Module.jacobson Λ Q
      have hx_sum : x = ∑ i : ι, (biproduct.π Y i ≫ biproduct.ι Y i).hom x := by
        have h1 := (LinearMap.congr_fun (congrArg Hom.hom (biproduct.total (f := Y))) x).symm
        rwa [hom_id, LinearMap.id_apply, hom_finset_sum, LinearMap.sum_apply] at h1
      rw [hx_sum]; refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [hom_comp, LinearMap.comp_apply]
      exact Module.map_jacobson_le (biproduct.ι Y i).hom (Submodule.mem_map_of_mem (hall i))
    obtain ⟨i₀, hi₀⟩ := hex_i
    let α : (regular (𝒜 := 𝒜)).shiftObj d ⟶ Q := (regularShiftHomEquiv Q d).symm ⟨x, hx_deg⟩
    have hα1 : α.hom 1 = x := by rw [← regularShiftHomEquiv_apply_coe Q d α]; simp [α]
    have hαp : α ≫ p = 0 := (regularShiftHomEquiv X d).injective <| Subtype.ext <| by
      rw [regularShiftHomEquiv_apply_coe, hom_comp, LinearMap.comp_apply, hα1,
        LinearMap.mem_ker.1 hx_ker, regularShiftHomEquiv_apply_coe, hom_zero, LinearMap.zero_apply]
    let β : (regular (𝒜 := 𝒜)).shiftObj d ⟶ Y i₀ := α ≫ biproduct.π Y i₀
    have := hYfin i₀; have := hYproj i₀; have := hmod i₀
    have := isLocalRing_moduleEnd_of_indecomposable (Y i₀) (hYind i₀)
    have : Epi β := (epi_iff_surjective β).2 <| by
      rw [← LinearMap.range_eq_top]; by_contra hne_top
      exact hi₀ (Module.Projective.le_jacobson_of_isLocalRing_end hne_top
        ⟨1, by simp [β, hom_comp, hα1]⟩)
    let σ : Y i₀ ⟶ (regular (𝒜 := 𝒜)).shiftObj d := Projective.factorThru (𝟙 (Y i₀)) β
    have hσβ : σ ≫ β = 𝟙 (Y i₀) := Projective.factorThru_comp (𝟙 (Y i₀)) β
    let qpred : ι → Prop := (· ≠ i₀)
    let p' : biproduct (Subtype.restrict qpred Y) ⟶ X := biproduct.fromSubtype Y qpred ≫ p
    have hp'_epi : Epi p' := (epi_iff_surjective p').2 fun t ↦ by
      obtain ⟨z, rfl⟩ := (epi_iff_surjective p).1 hp t
      let z' : Q := z - (biproduct.π Y i₀ ≫ σ ≫ α).hom z
      have hz'_p : p.hom z' = p.hom z := by
        have h0 := congrArg (fun g ↦ g.hom ((biproduct.π Y i₀ ≫ σ).hom z)) hαp
        simp only [z', map_sub, hom_comp, LinearMap.comp_apply, hom_zero,
          LinearMap.zero_apply] at h0 ⊢
        rw [h0, sub_zero]
      have hz'_i0 : (biproduct.π Y i₀).hom z' = 0 := by
        have hcomp : (biproduct.π Y i₀ ≫ σ ≫ α) ≫ biproduct.π Y i₀ = biproduct.π Y i₀ := by
          simp [β, Category.assoc, hσβ]
        simpa [z', hom_comp] using
          sub_eq_zero.2 (LinearMap.congr_fun (congrArg Hom.hom hcomp) z).symm
      have hz'_eq : (biproduct.fromSubtype Y qpred).hom
          ((biproduct.toSubtype Y qpred).hom z') = z' := by
        simpa only [qpred, hom_add, hom_comp, LinearMap.add_apply, LinearMap.comp_apply, hz'_i0,
          map_zero, zero_add, hom_id, LinearMap.id_apply] using LinearMap.congr_fun
            (congrArg Hom.hom (TauCeti.biproduct_π_ι_add_toSubtype_fromSubtype Y i₀)) z'
      exact ⟨(biproduct.toSubtype Y qpred).hom z',
        by dsimp only [p']; rw [hom_comp, LinearMap.comp_apply, hz'_eq, hz'_p]⟩
    have hn_pos : 0 < n := hcard ▸ Fintype.card_pos_iff.2 ⟨i₀⟩
    exact ih (n - 1) (Nat.sub_lt hn_pos Nat.one_pos) (by simp [qpred, Fintype.card_subtype_compl,
      hcard]) (Subtype.restrict qpred Y) p' (fun j ↦ hYfin j.val) (fun j ↦ hYproj j.val)
      (fun j ↦ hYind j.val) hp'_epi

/-- **GG6 (Minimal graded projective presentations)**: every `Λ`-finite `X : GradedModuleCat 𝒜`
admits `Λ`-finite graded projectives `P₁, P₀` and `f : P₁ ⟶ P₀`, `π : P₀ ⟶ X` such that
`TauCeti.IsMinimalProjectivePresentation f.hom π.hom`. -/
theorem exists_graded_minimalProjectivePresentation (X : GradedModuleCat.{u} 𝒜)
    [Module.Finite Λ X] :
    ∃ (P₁ P₀ : GradedModuleCat.{u} 𝒜) (f : P₁ ⟶ P₀) (π : P₀ ⟶ X),
      Module.Finite Λ P₁ ∧ Module.Finite Λ P₀ ∧ Projective P₁ ∧ Projective P₀ ∧
        TauCeti.IsMinimalProjectivePresentation f.hom π.hom := by
  have : IsArtinianRing Λ := IsArtinianRing.of_finite R Λ
  obtain ⟨P₀, π, hF₀, hP₀, -, hcov₀⟩ := exists_graded_projectiveCover X
  have : Module.Finite Λ (kernelObj π) := inferInstanceAs (Module.Finite Λ (LinearMap.ker π.hom))
  obtain ⟨P₁, c, hF₁, hP₁, -, hcov₁⟩ := exists_graded_projectiveCover (kernelObj π)
  exact ⟨P₁, P₀, c ≫ kernelι π, π, hF₁, hF₀, hP₁, hP₀, by
    rw [hom_comp, hom_kernelι]; exact hcov₀.isMinimalProjectivePresentation hcov₁⟩

end ArtinCovers

end GradedProjectiveCovers

/-! ### 6. Graded Support, Graded Length, and the Gordon–Green Length Bound (GG9) -/

section GradedLength
variable {R : Type u} [CommRing R] {Λ : Type u} [Ring Λ] [Algebra R Λ] {𝒜 : ℤ → Submodule R Λ}

/-- The degree support `{p : ℤ | X.grading.piece p ≠ ⊥}` of `X : GradedModuleCat 𝒜`. -/
def gradedSupport (X : GradedModuleCat.{u} 𝒜) : Set ℤ := {p | X.grading.piece p ≠ ⊥}

theorem gradedSupport_def (X : GradedModuleCat.{u} 𝒜) :
    gradedSupport X = {p | X.grading.piece p ≠ ⊥} := (rfl)

@[simp, grind =] theorem mem_gradedSupport_iff (X : GradedModuleCat.{u} 𝒜) (p : ℤ) :
    p ∈ gradedSupport X ↔ X.grading.piece p ≠ ⊥ := Iff.rfl

theorem finite_gradedSupport (X : GradedModuleCat.{u} 𝒜) [Module.Finite R X] :
    (gradedSupport X).Finite := X.grading.finite_piece_ne_bot

theorem gradedSupport_eq_empty_iff (X : GradedModuleCat.{u} 𝒜) :
    gradedSupport X = ∅ ↔ Subsingleton X := by
  classical
  refine ⟨fun h ↦ ⟨fun x y ↦ sub_eq_zero.1 ?_⟩, fun _ ↦ Set.eq_empty_of_forall_notMem fun _ hp ↦
    hp (Subsingleton.elim _ _)⟩
  rw [← DirectSum.sum_support_decompose X.grading.piece (x - y)]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hp : X.grading.piece p = ⊥ := by by_contra hne; exact Set.notMem_empty p (h ▸ hne)
  exact (Submodule.mem_bot R).1 (hp ▸ (DirectSum.decompose X.grading.piece (x - y) p).property)

/-- The graded length `ℓ_gr(X)` of an `R`-finite graded module `X`: `0` if `Subsingleton X`, and
`(max(supp X) - min(supp X)).toNat + 1` otherwise (GG9). -/
noncomputable def gradedLength (X : GradedModuleCat.{u} 𝒜) [Module.Finite R X] : ℕ := by
  classical
  exact if h : (finite_gradedSupport X).toFinset.Nonempty then
    ((finite_gradedSupport X).toFinset.max' h -
      (finite_gradedSupport X).toFinset.min' h).toNat + 1 else 0

/-- The graded length `ℓ_gr(Λ)` of `Λ` as the regular graded `𝒜`-module. -/
noncomputable def gradedLengthAlg (𝒜 : ℤ → Submodule R Λ) [GradedAlgebra 𝒜]
    [Module.Finite R Λ] : ℕ := gradedLength (regular (𝒜 := 𝒜))

theorem gradedLengthAlg_def (𝒜 : ℤ → Submodule R Λ) [GradedAlgebra 𝒜] [Module.Finite R Λ] :
    gradedLengthAlg 𝒜 = gradedLength (regular (𝒜 := 𝒜)) := (rfl)

@[simp] theorem gradedLength_eq_zero_iff (X : GradedModuleCat.{u} 𝒜) [Module.Finite R X] :
    gradedLength X = 0 ↔ Subsingleton X := by
  classical
  rw [gradedLength]; split_ifs with h
  · refine ⟨(fun h0 ↦ nomatch h0), fun hsub ↦ ?_⟩
    obtain ⟨p, hp⟩ := h
    exact Set.notMem_empty p ((gradedSupport_eq_empty_iff X).2 hsub ▸
      (finite_gradedSupport X).mem_toFinset.1 hp)
  · simp only [true_iff, ← gradedSupport_eq_empty_iff]
    rwa [Finset.not_nonempty_iff_eq_empty, Set.Finite.toFinset_eq_empty] at h

theorem gradedLength_pos_of_nontrivial (X : GradedModuleCat.{u} 𝒜) [Module.Finite R X]
    [Nontrivial X] : 0 < gradedLength X :=
  Nat.pos_of_ne_zero fun h ↦ not_subsingleton X ((gradedLength_eq_zero_iff X).1 h)

private theorem gradedLength_eq_of_nontrivial (X : GradedModuleCat.{u} 𝒜) [Module.Finite R X]
    [Nontrivial X] : ∃ h : (finite_gradedSupport X).toFinset.Nonempty,
      gradedLength X = ((finite_gradedSupport X).toFinset.max' h -
        (finite_gradedSupport X).toFinset.min' h).toNat + 1 := by
  classical
  have hpos := gradedLength_pos_of_nontrivial X
  rw [gradedLength] at hpos ⊢; split_ifs at hpos ⊢ with h
  · exact ⟨h, rfl⟩
  · exact absurd hpos (lt_irrefl 0)

@[simp] theorem gradedSupport_shiftObj (X : GradedModuleCat.{u} 𝒜) (i : ℤ) :
    gradedSupport (X.shiftObj i) = (· + i) '' gradedSupport X := by
  ext p; simp only [mem_gradedSupport_iff, Set.mem_image, ne_eq, Submodule.eq_bot_iff]
  refine ⟨fun h ↦ ⟨p - i, fun h0 ↦ h fun x hx ↦ h0 x ((mem_shiftObj_piece_iff X i p x).1 hx),
      sub_add_cancel p i⟩, ?_⟩
  rintro ⟨q, hq, rfl⟩ h0
  exact hq fun x hx ↦ h0 x ((mem_shiftObj_piece_iff X i (q + i) x).2 (by simpa using hx))

@[simp] theorem gradedLength_shiftObj (X : GradedModuleCat.{u} 𝒜) [Module.Finite R X] (i : ℤ) :
    gradedLength (X.shiftObj i) = gradedLength X := by
  classical
  have : Module.Finite R (X.shiftObj i) := ‹Module.Finite R X›
  let s := (finite_gradedSupport X).toFinset
  let si := (finite_gradedSupport (X.shiftObj i)).toFinset
  have hsi : si = s.image (· + i) := by ext p; simp [s, si, gradedSupport_shiftObj]
  have hmono : Monotone (· + i : ℤ → ℤ) := fun _ _ h ↦ Int.add_le_add_right h i
  rw [gradedLength, gradedLength]; split_ifs with h1 h2 h2
  · have hmax : si.max' h1 = s.max' h2 + i := by
      have hm := Finset.max'_image hmono s (hsi ▸ h1); simp only [← hsi] at hm; exact hm
    have hmin : si.min' h1 = s.min' h2 + i := by
      have hm := Finset.min'_image hmono s (hsi ▸ h1); simp only [← hsi] at hm; exact hm
    change (si.max' h1 - si.min' h1).toNat + 1 = (s.max' h2 - s.min' h2).toNat + 1
    rw [hmax, hmin]; omega
  · change si.Nonempty at h1; rw [hsi] at h1; exact absurd h1.of_image h2
  · have h2' : si.Nonempty := hsi ▸ Finset.Nonempty.image h2 (· + i); exact absurd h2' h1
  · rfl

theorem gradedLength_of_iso {X Y : GradedModuleCat.{u} 𝒜} [Module.Finite R X] [Module.Finite R Y]
    (e : X ≅ Y) : gradedLength X = gradedLength Y := by
  classical
  have hsupp : gradedSupport X = gradedSupport Y := by
    ext p; simp only [mem_gradedSupport_iff, ne_eq, Submodule.eq_bot_iff]
    refine ⟨fun hX hY ↦ hX fun x hx ↦ ?_, fun hY hX ↦ hY fun y hy ↦ ?_⟩
    · simpa only [hom_comp, LinearMap.comp_apply, hom_id, LinearMap.id_apply, map_zero] using
        (LinearMap.congr_fun (congrArg Hom.hom e.hom_inv_id) x).symm.trans
          (congrArg e.inv.hom (hY _ (map_mem e.hom hx)))
    · simpa only [hom_comp, LinearMap.comp_apply, hom_id, LinearMap.id_apply, map_zero] using
        (LinearMap.congr_fun (congrArg Hom.hom e.inv_hom_id) y).symm.trans
          (congrArg e.hom.hom (hX _ (map_mem e.inv hy)))
  have hfin : (finite_gradedSupport X).toFinset = (finite_gradedSupport Y).toFinset := by
    ext p; simp [hsupp]
  simp only [gradedLength, hfin]

/-- Any nontrivial `R`-finite graded module `X` with `gradedLength X ≤ d` can be shifted so that
all its nonzero homogeneous pieces lie in `[0, d - 1]`. -/
theorem exists_shiftObj_supported_in_Icc (X : GradedModuleCat.{u} 𝒜) [Module.Finite R X]
    [Nontrivial X] {d : ℕ} (hd : gradedLength X ≤ d) :
    ∃ i : ℤ, ∀ p, (X.shiftObj i).grading.piece p ≠ ⊥ → 0 ≤ p ∧ p ≤ (d - 1 : ℕ) := by
  classical
  obtain ⟨hs, hL⟩ := gradedLength_eq_of_nontrivial X; rw [hL] at hd
  refine ⟨-(finite_gradedSupport X).toFinset.min' hs, fun p hp ↦ ?_⟩
  have hp' : p ∈ gradedSupport (X.shiftObj _) := hp
  rw [gradedSupport_shiftObj] at hp'; obtain ⟨q, hq, rfl⟩ := hp'
  have hqs := (finite_gradedSupport X).mem_toFinset.2 hq
  have := (finite_gradedSupport X).toFinset.min'_le q hqs
  have := (finite_gradedSupport X).toFinset.le_max' q hqs
  dsimp only; omega

private noncomputable abbrev homogSubObj (X : GradedModuleCat.{u} 𝒜) (M : Submodule Λ X)
    (hM : SetLike.IsHomogeneous X.grading.piece M) : GradedModuleCat.{u} 𝒜 where
  carrier := M
  grading := X.grading.submodule M hM
  gradedSMul := ⟨fun {_ _} _ _ ha hx ↦ by
    rw [InternalGrading.mem_submodule_piece] at hx ⊢
    exact SetLike.GradedSMul.smul_mem (B := X.grading.piece) ha hx⟩

/-- **GG9 (Gordon–Green length bound)**: for any `Λ`-finite indecomposable `X : GradedModuleCat 𝒜`
over a module-finite `ℤ`-graded `R`-algebra `Λ` with `Module.length Λ X ≤ K`,
`gradedLength X ≤ K * gradedLengthAlg 𝒜`. -/
theorem gradedLength_le_length_mul_gradedLengthAlg [Module.Finite R Λ] [GradedAlgebra 𝒜]
    (X : GradedModuleCat.{u} 𝒜) [Module.Finite Λ X] (hX : Indecomposable X) {K : ℕ}
    (hlen : Module.length Λ X ≤ K) : gradedLength X ≤ K * gradedLengthAlg 𝒜 := by
  classical
  have : Nontrivial X := not_subsingleton_iff_nontrivial.1 fun _ ↦
    hX.1 ((IsZero.iff_id_eq_zero _).2 (hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)))
  have : Nontrivial (regular (𝒜 := 𝒜)) := ⟨⟨1, 0, fun h10 ↦ not_subsingleton X ⟨fun x y ↦ by
    have h1 : (1 : Λ) = 0 := h10; rw [← one_smul Λ x, ← one_smul Λ y, h1, zero_smul, zero_smul]⟩⟩⟩
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.1
    (Module.length_ne_top_iff.1 (lt_of_le_of_lt hlen (ENat.natCast_lt_top K)).ne)
  have htop_le : Order.height (⊤ : Submodule Λ X) ≤ K := by
    rwa [← Module.length_submodule, Module.length_top]
  have hgen_aux : ∀ (m : ℕ) (U : Submodule Λ X), K - (Order.height U).toNat = m →
      ∃ (r : ℕ) (x : Fin r → X) (d : Fin r → ℤ), r ≤ m ∧ (∀ t, x t ∈ X.grading.piece (d t)) ∧
        U ⊔ Submodule.span Λ (Set.range x) = ⊤ := by
    intro m; induction m using Nat.strong_induction_on with | _ m ihm => ?_
    intro U hm; by_cases hUtop : U = ⊤
    · exact ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun t ↦ t.elim0, by simp [hUtop]⟩
    have hex_y : ∃ y : X, y ∉ U := by by_contra! hall; exact hUtop (eq_top_iff.2 fun y _ ↦ hall y)
    obtain ⟨y, hy⟩ := hex_y
    have hex_p : ∃ p₀ : ℤ, (DirectSum.decompose X.grading.piece y p₀ : X) ∉ U := by
      by_contra! hall; apply hy; rw [← DirectSum.sum_support_decompose X.grading.piece y]
      exact U.sum_mem fun p _ ↦ hall p
    obtain ⟨p₀, hp₀⟩ := hex_p; let z : X := DirectSum.decompose X.grading.piece y p₀
    let U' : Submodule Λ X := U ⊔ Submodule.span Λ {z}
    have hlt_h : Order.height U < Order.height U' := Submodule.height_strictMono <|
      lt_of_le_of_ne le_sup_left fun h ↦
        hp₀ (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))
    have hle_K : Order.height U' ≤ K := (Order.height_mono le_top).trans htop_le
    have hU'_fin : Order.height U' ≠ ⊤ := (lt_of_le_of_lt hle_K (ENat.natCast_lt_top K)).ne
    have hU_fin : Order.height U ≠ ⊤ :=
      (lt_trans hlt_h (lt_of_le_of_lt hle_K (ENat.natCast_lt_top K))).ne
    have hlt_nat : (Order.height U).toNat < (Order.height U').toNat := by
      rwa [← Nat.cast_lt (α := ℕ∞), ENat.natCast_toNat hU_fin, ENat.natCast_toNat hU'_fin]
    have := ENat.toNat_le_of_le_natCast hle_K
    obtain ⟨r', x', d', hr', hd', hsup'⟩ := ihm (K - (Order.height U').toNat) (by omega) U' rfl
    exact ⟨r' + 1, Fin.cons z x', Fin.cons p₀ d', by omega,
      Fin.cases (DirectSum.decompose X.grading.piece y p₀).property hd',
      by rw [Fin.range_cons, Submodule.span_insert, ← sup_assoc, hsup']⟩
  obtain ⟨r, x, d, hrK, hd, hspan_top⟩ := hgen_aux K ⊥ (by simp)
  rw [bot_sup_eq] at hspan_top
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by
    have : IsEmpty (Fin r) := hr0 ▸ inferInstance
    rw [Set.range_eq_empty, Submodule.span_empty] at hspan_top
    exact not_subsingleton X ⟨fun y z ↦ by
      rw [(Submodule.mem_bot Λ).1 (hspan_top ▸ Submodule.mem_top : y ∈ ⊥),
        (Submodule.mem_bot Λ).1 (hspan_top ▸ Submodule.mem_top : z ∈ ⊥)]⟩
  obtain ⟨hsX, hLX⟩ := gradedLength_eq_of_nontrivial X
  obtain ⟨hsA, hLA⟩ := gradedLength_eq_of_nontrivial (regular (𝒜 := 𝒜))
  let sX := (finite_gradedSupport X).toFinset
  let sA := (finite_gradedSupport (regular (𝒜 := 𝒜))).toFinset
  let pmin := sX.min' hsX; let pmax := sX.max' hsX; let α := sA.min' hsA; let β := sA.max' hsA
  have hdec_smul : ∀ (t : Fin r) (a : Λ) (q : ℤ),
      (DirectSum.decompose X.grading.piece (a • x t) q : X) =
        (DirectSum.decompose 𝒜 a (q - d t) : Λ) • x t := fun t a q ↦ by
    let φ : Λ →ₗ[R] X :=
      { toFun b := b • x t, map_add' _ _ := add_smul _ _ _, map_smul' _ _ := by simp [smul_assoc] }
    have hf : LinearMap.IsHomogeneous φ 𝒜 X.grading.piece (d t) :=
      LinearMap.isHomogeneous_def.2 fun _ _ ha ↦ by
        simpa [φ] using SetLike.GradedSMul.smul_mem ha (hd t)
    have h := hf.map_decompose (q - d t) a; rw [sub_add_cancel] at h; exact h.symm
  have hspan_prop : ∀ (P : Fin r → Prop),
      let M := Submodule.span Λ (Set.range fun t : {t : Fin r // P t} ↦ x t.val)
      SetLike.IsHomogeneous X.grading.piece M ∧
        ∀ w ∈ M, ∀ q : ℤ, (DirectSum.decompose X.grading.piece w q : X) ≠ 0 →
          pmin ≤ q ∧ q ≤ pmax ∧ ∃ t : Fin r, P t ∧ α ≤ q - d t ∧ q - d t ≤ β := fun P ↦ by
    intro M
    have hsum_dec : ∀ (f : {t : Fin r // P t} →₀ Λ) (q : ℤ),
        (DirectSum.decompose X.grading.piece (f.sum fun t a ↦ a • x t.val) q : X) =
          ∑ t ∈ f.support, (DirectSum.decompose 𝒜 (f t) (q - d t.val) : Λ) • x t.val := fun f q ↦ by
      rw [Finsupp.sum, DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun t _ ↦ hdec_smul t.val (f t) q
    refine ⟨fun q w hw ↦ ?_, fun w hw q hne ↦ ?_⟩
    · obtain ⟨f, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hw
      rw [hsum_dec]; exact M.sum_mem fun t _ ↦ M.smul_mem _ (Submodule.subset_span ⟨t, rfl⟩)
    · have hqsX : q ∈ sX := (finite_gradedSupport X).mem_toFinset.2 fun hb ↦
        hne ((Submodule.mem_bot R).1 (hb ▸ (DirectSum.decompose X.grading.piece w q).property))
      obtain ⟨f, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hw; rw [hsum_dec] at hne
      obtain ⟨t, -, ht_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hsA_mem : q - d t.val ∈ sA := (finite_gradedSupport (regular (𝒜 := 𝒜))).mem_toFinset.2
        fun hb ↦ ht_ne <| by
          have hp_eq := congrFun (InternalGrading.ofDecomposition_piece 𝒜) (q - d t.val)
          have h0 : (DirectSum.decompose 𝒜 (f t) (q - d t.val) : Λ) = 0 := (Submodule.mem_bot R).1
            (by rw [← hb, hp_eq]; exact (DirectSum.decompose 𝒜 (f t) (q - d t.val)).property)
          rw [h0, zero_smul]
      exact ⟨sX.min'_le q hqsX, sX.le_max' q hqsX, t.val, t.property, sA.min'_le _ hsA_mem,
        sA.le_max' _ hsA_mem⟩
  let A_int : Fin r → ℤ := fun t ↦ max pmin (d t + α)
  let B_int : Fin r → ℤ := fun t ↦ min pmax (d t + β)
  have hcover : Finset.Ico pmin pmax ⊆
      Finset.univ.biUnion fun t : Fin r ↦ Finset.Ico (A_int t) (B_int t) := by
    intro c hc; rw [Finset.mem_Ico] at hc; by_contra hnot
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Ico, not_exists,
      not_and, not_lt] at hnot
    let M₁ : Submodule Λ X := Submodule.span Λ (Set.range fun t : {t // B_int t ≤ c} ↦ x t.val)
    let M₂ : Submodule Λ X := Submodule.span Λ (Set.range fun t : {t // c + 1 ≤ A_int t} ↦ x t.val)
    have hM₁ := hspan_prop (fun t ↦ B_int t ≤ c); have hM₂ := hspan_prop (fun t ↦ c + 1 ≤ A_int t)
    have hM₁_below : ∀ w ∈ M₁, ∀ q > c, (DirectSum.decompose X.grading.piece w q : X) = 0 :=
      fun w hw q hqc ↦ by
        by_contra hne; obtain ⟨_, hqx, t, hBt, -, hβ⟩ := hM₁.2 w hw q hne
        have : q ≤ B_int t := le_min hqx (by omega); omega
    have hM₂_above : ∀ w ∈ M₂, ∀ q ≤ c, (DirectSum.decompose X.grading.piece w q : X) = 0 :=
      fun w hw q hqc ↦ by
        by_contra hne; obtain ⟨hqx, _, t, hAt, hα, -⟩ := hM₂.2 w hw q hne
        have : A_int t ≤ q := max_le hqx (by omega); omega
    have hsup : M₁ ⊔ M₂ = ⊤ := eq_top_iff.2 <| hspan_top ▸ Submodule.span_le.2 <| by
      rintro _ ⟨t, rfl⟩; by_cases hA : A_int t ≤ c
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨t, hnot t hA⟩, rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨t, by omega⟩, rfl⟩)
    have hdisj : M₁ ⊓ M₂ = ⊥ := eq_bot_iff.2 fun w ⟨hw₁, hw₂⟩ ↦ by
      rw [Submodule.mem_bot, ← DirectSum.sum_support_decompose X.grading.piece w]
      exact Finset.sum_eq_zero fun q _ ↦
        if hqc : q ≤ c then hM₂_above w hw₂ q hqc else hM₁_below w hw₁ q (by omega)
    let O₁ := homogSubObj X M₁ hM₁.1; let O₂ := homogSubObj X M₂ hM₂.1
    let ι₁ : O₁ ⟶ X := ofHom (M := O₁) M₁.subtype (X.grading.isHomogeneous_subtype M₁ hM₁.1)
    let ι₂ : O₂ ⟶ X := ofHom (M := O₂) M₂.subtype (X.grading.isHomogeneous_subtype M₂ hM₂.1)
    have : IsIso (biprod.desc ι₁ ι₂) := isIso_biprod_desc_of_bijective ι₁ ι₂
      (M₁.prodEquivOfIsCompl M₂ (IsCompl.of_eq hdisj hsup)).bijective
    rcases hX.2 O₁ O₂ (asIso (biprod.desc ι₁ ι₂)).symm with hO₁ | hO₂
    · obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        ((finite_gradedSupport X).mem_toFinset.1 (sX.min'_mem hsX))
      obtain ⟨u₁, hu₁, u₂, hu₂, hu_eq⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : u ∈ _)
      have hu₁0 : u₁ = 0 := congrArg Subtype.val
        (congrArg (fun f ↦ (f.hom ⟨u₁, hu₁⟩ : O₁)) ((IsZero.iff_id_eq_zero O₁).1 hO₁))
      rw [hu₁0, zero_add] at hu_eq; have hdec := hM₂_above u (hu_eq ▸ hu₂) pmin hc.1
      rw [DirectSum.decompose_of_mem_same X.grading.piece hu] at hdec; exact hu0 hdec
    · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        ((finite_gradedSupport X).mem_toFinset.1 (sX.max'_mem hsX))
      obtain ⟨v₁, hv₁, v₂, hv₂, hv_eq⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : v ∈ _)
      have hv₂0 : v₂ = 0 := congrArg Subtype.val
        (congrArg (fun f ↦ (f.hom ⟨v₂, hv₂⟩ : O₂)) ((IsZero.iff_id_eq_zero O₂).1 hO₂))
      rw [hv₂0, add_zero] at hv_eq; have hdec := hM₁_below v (hv_eq ▸ hv₁) pmax hc.2
      rw [DirectSum.decompose_of_mem_same X.grading.piece hv] at hdec; exact hv0 hdec
  have hterm_le : ∀ t : Fin r, (Finset.Ico (A_int t) (B_int t)).card ≤ (β - α).toNat := fun t ↦ by
    rw [Int.card_Ico]
    have : d t + α ≤ A_int t := le_max_right _ _; have : B_int t ≤ d t + β := min_le_right _ _
    omega
  have hsum_le : (pmax - pmin).toNat ≤ r * (β - α).toNat := by
    rw [← Int.card_Ico pmin pmax]
    exact (Finset.card_le_card hcover).trans
      (Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun t _ ↦ hterm_le t).trans (by simp)))
  rw [hLX, gradedLengthAlg, hLA]
  calc (pmax - pmin).toNat + 1 ≤ r * (β - α).toNat + 1 := Nat.add_le_add_right hsum_le 1
    _ ≤ r * (β - α).toNat + r := Nat.add_le_add_left hr_pos _
    _ = r * ((β - α).toNat + 1) := by ring
    _ ≤ K * ((β - α).toNat + 1) := Nat.mul_le_mul_right _ hrK

end GradedLength

/-! ### 7. Concrete `[Nontrivial]` Witnesses -/

/-- Concrete `[Nontrivial]` witness on trivially graded `ℚ`: the regular module is nontrivial,
indecomposable, projective, of graded length `1`, `ModuleCat.of ℚ ℚ` is gradable, while the
infinite-dimensional `[Nontrivial]` vector space `ModuleCat.of ℚ (ℕ →₀ ℚ)` is not gradable. -/
private theorem trivialGrading_rat_witness :
    let 𝒜 := TauCeti.trivialGrading ℚ ℚ
    Nontrivial (regular (𝒜 := 𝒜)) ∧ Indecomposable (regular (𝒜 := 𝒜)) ∧
      Projective (regular (𝒜 := 𝒜)) ∧ gradedLengthAlg 𝒜 = 1 ∧ IsGradable 𝒜 (ModuleCat.of ℚ ℚ) ∧
      (Nontrivial (ModuleCat.of ℚ (ℕ →₀ ℚ)) ∧ ¬ IsGradable 𝒜 (ModuleCat.of ℚ (ℕ →₀ ℚ))) := by
  intro 𝒜
  have hsupp : gradedSupport (regular (𝒜 := 𝒜)) = {0} := by
    ext p; simp only [mem_gradedSupport_iff, InternalGrading.ofDecomposition_piece, 𝒜]
    by_cases hp : p = 0
    · subst hp; simp [TauCeti.trivialGrading_zero]
    · simp [TauCeti.trivialGrading_eq_bot ℚ ℚ hp, hp]
  have hlen : gradedLengthAlg 𝒜 = 1 := by
    classical rw [gradedLengthAlg, gradedLength]
    have hfin : (finite_gradedSupport (regular (𝒜 := 𝒜))).toFinset = {0} := by ext p; simp [hsupp]
    simp [hfin]
  have hind : Indecomposable (regular (𝒜 := 𝒜)) := (indecomposable_iff_toModuleCat _).2 <|
    TauCeti.indecomposable_of_finrank_end_eq_one (k := ℚ) <| by
      rw [LinearEquiv.finrank_eq (ModuleCat.homLinearEquiv.trans
        (LinearMap.ringLmapEquivSelf ℚ ℚ ℚ)), Module.finrank_self]
  refine ⟨inferInstanceAs (Nontrivial ℚ), hind, projective_of_module_projective _, hlen,
    isGradable_toModuleCat (regular (𝒜 := 𝒜)),
    ⟨⟨⟨Finsupp.single 0 1, 0, Finsupp.single_ne_zero.2 one_ne_zero⟩⟩, fun ⟨X, _, ⟨e⟩⟩ ↦ ?_⟩⟩
  have : Module.Finite ℚ (ℕ →₀ ℚ) := Module.Finite.equiv e.toLinearEquiv
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℚ _)
  exact not_finite ℕ

end PaperLib.GradedModuleCat
