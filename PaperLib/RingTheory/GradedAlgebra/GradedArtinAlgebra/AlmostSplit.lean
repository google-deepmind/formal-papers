module

public import PaperLib.RepresentationTheory.ArtinAlgebra.AuslanderReiten
public import PaperLib.RingTheory.GradedAlgebra.GradedArtinAlgebra.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Basic
public import TauCeti.Algebra.Module.GradedModule.Opposite

import Mathlib.RingTheory.ZMod.LocalRing
import TauCeti.Algebra.Category.FGModuleCat.AlmostSplit.Basic
import TauCeti.Algebra.Category.FGModuleCat.AlmostSplit.Duality
import TauCeti.Algebra.Category.FGModuleCat.AlmostSplit.Functor
import TauCeti.Algebra.Category.FGModuleCat.AlmostSplit.Irreducible
import TauCeti.Algebra.Category.FGModuleCat.AlmostSplit.Sequence
import TauCeti.Algebra.Category.FGModuleCat.AlmostSplit.SourceSink
import TauCeti.Algebra.Category.FGModuleCat.MatlisDuality.Basic
import TauCeti.Algebra.Category.FGModuleCat.MatlisDuality.Ext
import TauCeti.Algebra.Category.FGModuleCat.MatlisDuality.Injective
import TauCeti.Algebra.Category.FGModuleCat.MatlisDuality.Nakayama
import TauCeti.Algebra.Homology.Ext.Realization
import TauCeti.Algebra.Module.Injective.Cogenerator.Basic
import TauCeti.Algebra.Module.Projective.Local
import TauCeti.CategoryTheory.AlmostSplit.Equivalence
import TauCeti.CategoryTheory.AlmostSplit.Ext
import TauCeti.CategoryTheory.AlmostSplit.Minimal
import TauCeti.RingTheory.GradedAlgebra.Trivial
import TauCeti.RingTheory.MatlisDuality.Cogenerator

/-!
# Graded Auslander–Reiten Translate and Graded Almost-Split Sequences

For an internally `ℤ`-graded Artin `R`-algebra `Λ = ⨁_{i ∈ ℤ} 𝒜 i` over a commutative Artinian
ring `R`, this module constructs the graded Auslander–Reiten translate on
`TauCeti.GradedModuleCat 𝒜`, proves the existence and forgetful-functor invariance of graded
almost-split sequences, and establishes graded right almost split morphisms lifting ungraded
right almost split morphisms in `FGModuleCat Λ`.

## Main definitions
* `PaperLib.GradedModuleCat.dualGradingPiece`, `PaperLib.GradedModuleCat.dualGrading`,
  `PaperLib.GradedModuleCat.transposeQuotLinearEquivR`, `PaperLib.GradedModuleCat.transposeGrading`
* `PaperLib.GradedModuleCat.matlisDualPiece`, `PaperLib.GradedModuleCat.matlisDualGrading`,
  `PaperLib.GradedModuleCat.gradedMatlisARTranslate`

## Main results
* `PaperLib.GradedModuleCat.projective_toModuleCat_obj_iff`,
  `PaperLib.GradedModuleCat.injective_of_module_injective`,
  `PaperLib.GradedModuleCat.injective_iff_module_injective`,
  `PaperLib.GradedModuleCat.injective_toModuleCat_obj_iff`
* `PaperLib.GradedModuleCat.exists_homogeneous_dualBasis`,
  `PaperLib.GradedModuleCat.matlisARCocyclePairing_apply_mk_eq_zero_of_add_ne_zero`
* `PaperLib.GradedModuleCat.isSplitEpi_toModuleCat_map_iff`,
  `PaperLib.GradedModuleCat.isSplitMono_toModuleCat_map_iff`,
  `PaperLib.GradedModuleCat.isRightAlmostSplit_of_toModuleCat`,
  `PaperLib.GradedModuleCat.isLeftAlmostSplit_of_toModuleCat`,
  `PaperLib.GradedModuleCat.isAlmostSplit_of_map_toModuleCat`
* `PaperLib.GradedModuleCat.exists_graded_isAlmostSplit_of_minimalProjectivePresentation`,
  `PaperLib.GradedModuleCat.exists_graded_isAlmostSplit_of_not_projective`,
  `PaperLib.GradedModuleCat.isAlmostSplit_map_toModuleCat_iff`,
  `PaperLib.GradedModuleCat.exists_graded_isAlmostSplit_starting_at_of_not_injective`
* `PaperLib.GradedModuleCat.isRightAlmostSplit_toModuleCat_radGradedIncl`,
  `PaperLib.GradedModuleCat.isRightAlmostSplit_radGradedIncl`,
  `PaperLib.GradedModuleCat.exists_graded_isRightAlmostSplit_toModuleCat`

## References
* R. Gordon, E. L. Green, *Graded Artin algebras*, J. Algebra 76 (1982), 111–137,
  DOI `10.1016/0021-8693(82)90240-x`.
* R. Gordon, E. L. Green, *Representation theory of graded Artin algebras*, J. Algebra 76 (1982),
  138–152, DOI `10.1016/0021-8693(82)90241-1`.
* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  Studies in Advanced Mathematics 36, Cambridge University Press, 1995,
  DOI `10.1017/cbo9780511623608`.
-/

public section

open CategoryTheory hiding hom_id hom_comp epi_iff_surjective mono_iff_injective
  isIso_iff_bijective
open CategoryTheory.Abelian CategoryTheory.Limits DirectSum MulOpposite
open TauCeti TauCeti.MatlisDual
open scoped DirectSum ModuleCat.Algebra ZeroObject PaperLib.GradedModuleCat

namespace PaperLib.GradedModuleCat

open TauCeti.GradedModuleCat

universe u

section GradedDualAndTranspose
variable {R : Type u} [CommRing R] {Λ : Type u} [Ring Λ] [Algebra R Λ] {𝒜 : ℤ → Submodule R Λ}

/-- The degree-`d` homogeneous `R`-submodule of `Module.Dual Λ P = (P →ₗ[Λ] Λ)`. -/
def dualGradingPiece (P : GradedModuleCat.{u} 𝒜) (d : ℤ) : Submodule R (Module.Dual Λ P) where
  carrier := {ψ : Module.Dual Λ P | LinearMap.IsHomogeneous ψ P.grading.piece 𝒜 d}
  zero_mem' := LinearMap.isHomogeneous_zero _ _ d
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

@[simp, grind =] theorem mem_dualGradingPiece_iff (P : GradedModuleCat.{u} 𝒜) (d : ℤ)
    (ψ : Module.Dual Λ P) : ψ ∈ dualGradingPiece P d ↔
      LinearMap.IsHomogeneous ψ P.grading.piece 𝒜 d := Iff.rfl

section GradedAlgebra
variable [GradedAlgebra 𝒜]

/-- For a `Λ`-finite `P`, `dualGradingPiece P` is internal on `Module.Dual Λ P`. -/
theorem isInternal_dualGradingPiece (P : GradedModuleCat.{u} 𝒜) [Module.Finite Λ P] :
    DirectSum.IsInternal (dualGradingPiece P) := by
  have := P.gradedSMul; have := (regular (𝒜 := 𝒜)).gradedSMul
  have hpart (x : ⨁ i, dualGradingPiece P i) (j : ℤ) :
      P.grading.homogeneousPartOfGradedSMul (regular (𝒜 := 𝒜)).grading 𝒜
        (DirectSum.coeAddMonoidHom (dualGradingPiece P) x) j = (x j : Module.Dual Λ P) := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i ψ =>
      classical rw [DirectSum.coeAddMonoidHom_of]
      have hψ : LinearMap.IsHomogeneous ψ.val P.grading.piece (regular (𝒜 := 𝒜)).grading.piece i :=
        LinearMap.isHomogeneous_def.2 fun _ _ hz ↦ by
          rw [InternalGrading.ofDecomposition_piece]
          exact ((mem_dualGradingPiece_iff P i ψ.val).1 ψ.property).map_mem hz
      by_cases hij : i = j
      · subst i; simp only [DirectSum.of_apply, dite_true]
        exact P.grading.homogeneousPartOfGradedSMul_eq_self _ 𝒜 ψ.val j hψ
      · simp only [DirectSum.of_apply, hij, dite_false, ZeroMemClass.coe_zero]
        exact P.grading.homogeneousPartOfGradedSMul_eq_zero_of_ne _ 𝒜 ψ.val hψ (Ne.symm hij)
    | add _ _ hx hy => rw [map_add, P.grading.homogeneousPartOfGradedSMul_add, hx, hy,
        DirectSum.add_apply, AddMemClass.coe_add]
  refine ⟨fun x y h ↦ DirectSum.ext fun j ↦ Subtype.ext (by rw [← hpart, h, hpart]), fun ψ ↦ ?_⟩
  classical
  let y := (homShiftDirectSumEquivRing P (regular (𝒜 := 𝒜))).symm ψ
  refine ⟨∑ k ∈ y.support, DirectSum.of (fun i ↦ dualGradingPiece P i) (-k) ⟨(y k).hom,
    LinearMap.isHomogeneous_def.2 fun _ _ hz ↦ by
      have h := (y k).isHomogeneous.map_mem hz
      rwa [mem_shiftObj_piece_iff, add_zero, sub_eq_add_neg,
        InternalGrading.ofDecomposition_piece] at h⟩, ?_⟩
  have h1 := congrArg (homShiftDirectSumEquivRing P (regular (𝒜 := 𝒜))) (DirectSum.sum_support_of y)
  rw [map_sum, LinearEquiv.apply_symm_apply] at h1; rw [map_sum, ← h1]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [DirectSum.coeAddMonoidHom_of, homShiftDirectSumEquivRing_of]

/-- The canonical internal `R`-grading on `Module.Dual Λ P` for a `Λ`-finite `P`. -/
noncomputable def dualGrading (P : GradedModuleCat.{u} 𝒜) [Module.Finite Λ P] :
    InternalGrading R (Module.Dual Λ P) ℤ := ⟨dualGradingPiece P, isInternal_dualGradingPiece P⟩

@[simp] theorem dualGrading_piece (P : GradedModuleCat.{u} 𝒜) [Module.Finite Λ P] (d : ℤ) :
    (dualGrading P).piece d = dualGradingPiece P d := (rfl)

private theorem decompose_dualGrading_eq_homogeneousPart (P : GradedModuleCat.{u} 𝒜)
    [Module.Finite Λ P] (ψ : Module.Dual Λ P) (d : ℤ) [SetLike.GradedSMul 𝒜 P.grading.piece]
    [SetLike.GradedSMul 𝒜 (regular (𝒜 := 𝒜)).grading.piece] :
    (DirectSum.decompose (dualGrading P).piece ψ d : Module.Dual Λ P) =
      P.grading.homogeneousPartOfGradedSMul (regular (𝒜 := 𝒜)).grading 𝒜 ψ d := by
  classical
  let F : Module.Dual Λ P →+ Module.Dual Λ P :=
    { toFun := fun φ ↦ P.grading.homogeneousPartOfGradedSMul (regular (𝒜 := 𝒜)).grading 𝒜 φ d
      map_zero' := P.grading.homogeneousPartOfGradedSMul_eq_self _ 𝒜 0 d
        (LinearMap.isHomogeneous_zero _ _ d)
      map_add' := fun φ₁ φ₂ ↦
        P.grading.homogeneousPartOfGradedSMul_add (regular (𝒜 := 𝒜)).grading 𝒜 φ₁ φ₂ d }
  have hhom (i : ℤ) : LinearMap.IsHomogeneous
      (DirectSum.decompose (dualGrading P).piece ψ i : Module.Dual Λ P) P.grading.piece
      (regular (𝒜 := 𝒜)).grading.piece i := LinearMap.isHomogeneous_def.2 fun _ _ hz ↦ by
    rw [InternalGrading.ofDecomposition_piece]; exact ((mem_dualGradingPiece_iff P i _).1
      (DirectSum.decompose (dualGrading P).piece ψ i).property).map_mem hz
  have hsum := congrArg F (DirectSum.sum_support_decompose (dualGrading P).piece ψ).symm
  rw [map_sum] at hsum; symm; refine hsum.trans ?_
  rw [← P.grading.homogeneousPartOfGradedSMul_eq_self _ 𝒜 _ d (hhom d)]
  exact Finset.sum_eq_single d
    (fun i _ hid ↦ P.grading.homogeneousPartOfGradedSMul_eq_zero_of_ne _ 𝒜 _ (hhom i) hid.symm)
    fun hd ↦ by rw [DFinsupp.notMem_support_iff.mp hd, ZeroMemClass.coe_zero, F.map_zero]

/-- Right multiplication on `Module.Dual Λ P` shifts functional degree by the degree of `a`. -/
instance instGradedSMulOppositeDualGrading (P : GradedModuleCat.{u} 𝒜) [Module.Finite Λ P] :
    SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece
      (dualGrading P).piece where
  smul_mem {i d} a ψ ha hψ := by
    rw [InternalGrading.mem_opposite_piece_iff, InternalGrading.ofDecomposition_piece] at ha
    rw [dualGrading_piece, mem_dualGradingPiece_iff] at hψ
    rw [vadd_eq_add, dualGrading_piece, mem_dualGradingPiece_iff]
    refine LinearMap.isHomogeneous_def.2 fun q x hx ↦ ?_; change ψ x * a.unop ∈ 𝒜 (q + (i + d))
    rw [show q + (i + d) = (q + d) + i by omega]; exact SetLike.GradedMul.mul_mem (hψ.map_mem hx) ha

/-- Over an `R`-finite `ℤ`-graded algebra `Λ`, `dualGrading P` has finite support. -/
theorem finite_dualGrading_piece_ne_bot (P : GradedModuleCat.{u} 𝒜) [Module.Finite R Λ]
    [Module.Finite Λ P] : {d | (dualGrading P).piece d ≠ ⊥}.Finite := by
  classical obtain ⟨I, hI, q, π, hπ⟩ := exists_finite_free_surjection P
  let : Fintype I := Fintype.ofFinite I
  have h𝒜 := finite_piece_ne_bot_of_finite (regular (𝒜 := 𝒜))
  refine (Finset.univ.biUnion fun k : I ↦ h𝒜.toFinset.image (· - q k)).finite_toSet.subset ?_
  intro d hd; obtain ⟨ψ, hψ_mem, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hd
  have hex : ∃ k : I, ψ (π.hom (freeGenerator k)) ≠ 0 := by
    by_contra! hall; apply hψ0; ext x; obtain ⟨z, rfl⟩ := hπ x
    have hcomp : ofHom (M := free 𝒜 q) (N := (regular (𝒜 := 𝒜)).shiftObj (-d)) (ψ.comp π.hom)
      (LinearMap.isHomogeneous_def.2 fun _ _ hy ↦ by
        rw [mem_shiftObj_piece_iff, add_zero, sub_neg_eq_add, InternalGrading.ofDecomposition_piece]
        exact hψ_mem.map_mem (map_mem π hy)) = 0 := free_hom_ext fun k ↦ by simpa using hall k
    exact LinearMap.congr_fun (congrArg Hom.hom hcomp) z
  obtain ⟨k, hk⟩ := hex
  have hne : (regular (𝒜 := 𝒜)).grading.piece (q k + d) ≠ ⊥ := fun hb ↦ hk <|
    (Submodule.mem_bot R).1 <| by
      rw [← hb, InternalGrading.ofDecomposition_piece]
      exact hψ_mem.map_mem (map_mem π (freeGenerator_mem_free_piece k))
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k,
    Finset.mem_image.2 ⟨q k + d, h𝒜.mem_toFinset.2 hne, by omega⟩⟩)

/-- For `f : P₁ ⟶ P₀` with finite `P₁`, `LinearMap.range (f.hom.lcomp Λᵐᵒᵖ Λ)` is homogeneous. -/
theorem isHomogeneous_range_lcomp_dualGrading {P₁ P₀ : GradedModuleCat.{u} 𝒜} [Module.Finite Λ P₁]
    (f : P₁ ⟶ P₀) :
    SetLike.IsHomogeneous (dualGrading P₁).piece (LinearMap.range (f.hom.lcomp Λᵐᵒᵖ Λ)) := by
  rintro d _ ⟨ξ, rfl⟩; have := P₁.gradedSMul; have := P₀.gradedSMul
  have := (regular (𝒜 := 𝒜)).gradedSMul; rw [decompose_dualGrading_eq_homogeneousPart]
  refine ⟨P₀.grading.homogeneousPartOfGradedSMul (regular (𝒜 := 𝒜)).grading 𝒜 ξ d, ?_⟩
  simpa only [LinearMap.lcomp_apply', zero_add] using
    (P₁.grading.homogeneousPartOfGradedSMul_comp P₀.grading 𝒜 (regular (𝒜 := 𝒜)).grading ξ d
      f.isHomogeneous).symm

/-- `R`-linear equivalence between the dual cokernel of `f` and `AuslanderReitenTranspose f.hom`. -/
noncomputable def transposeQuotLinearEquivR {P₁ P₀ : GradedModuleCat.{u} 𝒜} (f : P₁ ⟶ P₀) :
    (Module.Dual Λ P₁ ⧸ LinearMap.range (f.hom.lcomp Λᵐᵒᵖ Λ)) ≃ₗ[R]
      AuslanderReitenTranspose f.hom :=
  let e := (AuslanderReitenTranspose.quotientEquiv f.hom (LinearMap.range (f.hom.lcomp Λᵐᵒᵖ Λ))
    (LinearEquiv.refl Λᵐᵒᵖ (Module.Dual Λ P₁)) (Submodule.map_id _)).symm
  { e.toAddEquiv with
    map_smul' := fun r x ↦ by
      induction x using Submodule.Quotient.induction_on with | _ ψ =>
      have hr : r • (Submodule.Quotient.mk ψ :
          Module.Dual Λ P₁ ⧸ LinearMap.range (f.hom.lcomp Λᵐᵒᵖ Λ)) =
          op (algebraMap R Λ r) • Submodule.Quotient.mk ψ := by
        change Submodule.Quotient.mk (r • ψ) = Submodule.Quotient.mk (op (algebraMap R Λ r) • ψ)
        congr 1; ext z; change r • ψ z = ψ z * algebraMap R Λ r
        rw [Algebra.smul_def, Algebra.commutes]
      change e (r • Submodule.Quotient.mk ψ) = r • e (Submodule.Quotient.mk ψ)
      rw [hr, e.map_smul, AuslanderReitenTranspose.op_algebraMap_smul] }

omit [GradedAlgebra 𝒜] in
@[simp] theorem transposeQuotLinearEquivR_apply {P₁ P₀ : GradedModuleCat.{u} 𝒜} (f : P₁ ⟶ P₀)
    (ψ : Module.Dual Λ P₁) :
    transposeQuotLinearEquivR f (Submodule.Quotient.mk ψ) =
      AuslanderReitenTranspose.mk f.hom ψ :=
  AuslanderReitenTranspose.quotientEquiv_symm_mk f.hom _ _ _ ψ

/-- The canonical internal `R`-grading on `AuslanderReitenTranspose f.hom`. -/
noncomputable def transposeGrading {P₁ P₀ : GradedModuleCat.{u} 𝒜} [Module.Finite Λ P₁]
    (f : P₁ ⟶ P₀) : InternalGrading R (AuslanderReitenTranspose f.hom) ℤ :=
  ((dualGrading P₁).quotient (LinearMap.range (f.hom.lcomp Λᵐᵒᵖ Λ))
    (isHomogeneous_range_lcomp_dualGrading f)).map (transposeQuotLinearEquivR f)

/-- Membership characterization for degree-`d` homogeneous elements of `transposeGrading f`. -/
theorem mem_transposeGrading_piece_iff {P₁ P₀ : GradedModuleCat.{u} 𝒜} [Module.Finite Λ P₁]
    (f : P₁ ⟶ P₀) (d : ℤ) (y : AuslanderReitenTranspose f.hom) : y ∈ (transposeGrading f).piece d ↔
      ∃ ψ ∈ dualGradingPiece P₁ d, AuslanderReitenTranspose.mk f.hom ψ = y := by
  rw [transposeGrading, InternalGrading.mem_map_piece_iff,
    InternalGrading.mem_quotient_piece_iff]
  refine ⟨fun ⟨ψ, hψ, hmk⟩ ↦ ⟨ψ, hψ, ?_⟩, fun ⟨ψ, hψ, hmk⟩ ↦ ⟨ψ, hψ, ?_⟩⟩
  · have h := congrArg (transposeQuotLinearEquivR f) hmk; rw [LinearEquiv.apply_symm_apply] at h
    exact (AuslanderReitenTranspose.quotientEquiv_symm_mk f.hom _ _ _ ψ).symm.trans h
  · subst hmk; exact (AuslanderReitenTranspose.quotientEquiv_mk f.hom
      (LinearMap.range (f.hom.lcomp Λᵐᵒᵖ Λ)) (LinearEquiv.refl Λᵐᵒᵖ (Module.Dual Λ P₁))
      (Submodule.map_id _) ψ).symm

/-- The graded `Λᵐᵒᵖ`-action on `AuslanderReitenTranspose f.hom` respects `transposeGrading f`. -/
instance instGradedSMulOppositeTransposeGrading {P₁ P₀ : GradedModuleCat.{u} 𝒜} [Module.Finite Λ P₁]
    (f : P₁ ⟶ P₀) : SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece
      (transposeGrading f).piece where
  smul_mem {i d} a y ha hy := by
    rw [mem_transposeGrading_piece_iff] at hy; rw [vadd_eq_add, mem_transposeGrading_piece_iff]
    obtain ⟨ψ, hψ, rfl⟩ := hy
    exact ⟨a • ψ, SetLike.GradedSMul.smul_mem (B := (dualGrading P₁).piece) ha hψ,
      (AuslanderReitenTranspose.mk f.hom).map_smul a ψ⟩

/-- Over an `R`-finite `ℤ`-graded algebra `Λ`, `transposeGrading f` has finite support. -/
theorem finite_transposeGrading_piece_ne_bot [Module.Finite R Λ] {P₁ P₀ : GradedModuleCat.{u} 𝒜}
    [Module.Finite Λ P₁] (f : P₁ ⟶ P₀) : {d | (transposeGrading f).piece d ≠ ⊥}.Finite :=
  (finite_dualGrading_piece_ne_bot P₁).subset fun d hd ↦ by
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hd
    obtain ⟨ψ, hψ, rfl⟩ := (mem_transposeGrading_piece_iff f d y).1 hy
    exact (Submodule.ne_bot_iff _).2 ⟨ψ, hψ, fun h0 ↦ hy0 (by rw [h0, map_zero])⟩

end GradedAlgebra
end GradedDualAndTranspose

section GradedMatlisDual
variable {R : Type u} [CommRing R] (E : Type u) [AddCommGroup E] [Module R E]

/-- The degree-`p` `R`-submodule of `MatlisDual R E N` concentrated on `G.piece (-p)`. -/
def matlisDualPiece {N : Type u} [AddCommGroup N] [Module R N] (G : InternalGrading R N ℤ)
    (p : ℤ) : Submodule R (MatlisDual R E N) where
  carrier := {φ | ∀ q (y : N), y ∈ G.piece q → q ≠ -p → equivLinearMap R E N φ y = 0}
  zero_mem' _ _ _ _ := by simp
  add_mem' h₁ h₂ q y hy hq := by simp [h₁ q y hy hq, h₂ q y hy hq]
  smul_mem' c φ hφ q y hy hq := by rw [map_smul, LinearMap.smul_apply, hφ q y hy hq, smul_zero]

/-- Membership characterization for degree-`p` elements of `matlisDualPiece E G p`. -/
theorem mem_matlisDualPiece_iff {N : Type u} [AddCommGroup N] [Module R N]
    (G : InternalGrading R N ℤ) (p : ℤ) (φ : MatlisDual R E N) : φ ∈ matlisDualPiece E G p ↔
      ∀ q (y : N), y ∈ G.piece q → q ≠ -p → equivLinearMap R E N φ y = 0 := Iff.rfl

/-- Evaluation of `φ ∈ matlisDualPiece E G p` on `y ∈ G.piece q` vanishes whenever `p + q ≠ 0`. -/
theorem matlisDualPiece_apply_eq_zero_of_add_ne_zero {N : Type u} [AddCommGroup N] [Module R N]
    {G : InternalGrading R N ℤ} {p q : ℤ} {φ : MatlisDual R E N} {y : N}
    (hφ : φ ∈ matlisDualPiece E G p) (hy : y ∈ G.piece q) (hpq : p + q ≠ 0) :
    equivLinearMap R E N φ y = 0 := hφ q y hy (by omega)

/-- For any finitely supported `(N, G)`, `matlisDualPiece E G` is internal on `MatlisDual R E N`. -/
theorem isInternal_matlisDualPiece {N : Type u} [AddCommGroup N] [Module R N]
    (G : InternalGrading R N ℤ) (hG : {d | G.piece d ≠ ⊥}.Finite) :
    DirectSum.IsInternal (matlisDualPiece E G) := by
  refine ⟨fun a b hab ↦ ?_, ?_⟩
  · ext p y; change (equivLinearMap R E N (a p)).toAddMonoidHom y =
      (equivLinearMap R E N (b p)).toAddMonoidHom y
    rw [G.map_eq_map_decompose (equivLinearMap R E N (a p)).toAddMonoidHom
        (fun q z hz hq ↦ (a p).property q z hz hq) y,
      G.map_eq_map_decompose (equivLinearMap R E N (b p)).toAddMonoidHom
        (fun q z hz hq ↦ (b p).property q z hz hq) y]
    change equivLinearMap R E N (a p) _ = equivLinearMap R E N (b p) _
    have hcomp (c : ⨁ q, matlisDualPiece E G q) :
        equivLinearMap R E N (DirectSum.coeAddMonoidHom (matlisDualPiece E G) c)
          (DirectSum.decompose G.piece y (-p) : N) = equivLinearMap R E N (c p : MatlisDual R E N)
            (DirectSum.decompose G.piece y (-p) : N) := by
      induction c using DirectSum.induction_on with
      | zero => simp
      | of q φ =>
        classical by_cases hqp : q = p
        · subst q; simp
        · rw [DirectSum.coeAddMonoidHom_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hqp)]
          simp only [ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply]
          exact matlisDualPiece_apply_eq_zero_of_add_ne_zero E φ.property
            (DirectSum.decompose G.piece y (-p)).property (by omega)
      | add _ _ hc₁ hc₂ => simp [hc₁, hc₂]
    rw [← hcomp a, hab, hcomp b]
  · change Function.Surjective (DirectSum.coeLinearMap (matlisDualPiece E G)); classical
    rw [← LinearMap.range_eq_top, DirectSum.range_coeLinearMap, eq_top_iff]; intro φ _
    let proj (q : ℤ) : N →ₗ[R] N := (G.piece q).subtype.comp
      (DirectSum.component R ℤ (fun i ↦ G.piece i) q ∘ₗ
        (DirectSum.decomposeLinearEquiv G.piece).toLinearMap)
    let φp (p : ℤ) : matlisDualPiece E G p :=
      ⟨(equivLinearMap R E N).symm ((equivLinearMap R E N φ).comp (proj (-p))), fun q y hy hq ↦ by
        simp only [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, proj, Submodule.coe_subtype]
        change equivLinearMap R E N φ (DirectSum.decompose G.piece y (-p) : N) = 0
        rw [DirectSum.decompose_of_mem_ne G.piece hy hq, map_zero]⟩
    let S : Finset ℤ := hG.toFinset.image Neg.neg
    have hsum : ∑ p ∈ S, (φp p : MatlisDual R E N) = φ := by
      apply (equivLinearMap R E N).injective; refine G.linearMap_ext fun q y hy ↦ ?_
      rw [map_sum, LinearMap.sum_apply]; by_cases hq : G.piece q = ⊥
      · rw [show y = 0 from (Submodule.mem_bot R).1 (hq ▸ hy)]; simp
      · have hmemS : -q ∈ S := Finset.mem_image.2 ⟨q, hG.mem_toFinset.2 hq, rfl⟩
        refine Finset.sum_eq_single (-q)
          (fun p _ hp ↦
            matlisDualPiece_apply_eq_zero_of_add_ne_zero E (φp p).property hy (by omega))
          (fun hnot ↦ absurd hmemS hnot) |>.trans ?_
        simp only [φp, LinearEquiv.apply_symm_apply, LinearMap.comp_apply, proj]
        change equivLinearMap R E N φ (DirectSum.decompose G.piece y (- -q) : N) = _
        rw [neg_neg, DirectSum.decompose_of_mem_same G.piece hy]
    rw [← hsum]; exact Submodule.sum_mem _ fun p _ ↦ le_iSup (matlisDualPiece E G) p (φp p).property

/-- The canonical internal `R`-grading on `MatlisDual R E N` for finitely supported `G`. -/
noncomputable def matlisDualGrading {N : Type u} [AddCommGroup N] [Module R N]
    (G : InternalGrading R N ℤ) (hG : {d | G.piece d ≠ ⊥}.Finite) :
    InternalGrading R (MatlisDual R E N) ℤ :=
  ⟨matlisDualPiece E G, isInternal_matlisDualPiece E G hG⟩

@[simp] theorem matlisDualGrading_piece {N : Type u} [AddCommGroup N] [Module R N]
    (G : InternalGrading R N ℤ) (hG : {d | G.piece d ≠ ⊥}.Finite) (p : ℤ) :
    (matlisDualGrading E G hG).piece p = matlisDualPiece E G p := (rfl)

section GradedAlgebraAction
variable {E} {Λ : Type u} [Ring Λ] [Algebra R Λ] {𝒜 : ℤ → Submodule R Λ} [GradedAlgebra 𝒜]

/-- Left `Λ`-multiplication on `MatlisDual R E N` shifts degree by the degree of `a`. -/
instance instGradedSMulMatlisDualPiece {N : Type u} [AddCommGroup N] [Module R N] [Module Λᵐᵒᵖ N]
    [IsScalarTower R Λᵐᵒᵖ N] (G : InternalGrading R N ℤ)
    [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece G.piece] :
    SetLike.GradedSMul 𝒜 (matlisDualPiece E G) where
  smul_mem {i p} a φ ha hφ := by
    rw [vadd_eq_add, mem_matlisDualPiece_iff]; intro q y hy hq; rw [MatlisDual.smul_apply]
    exact hφ (q + i) (op a • y) (op_smul_mem_of_mem_graded ha hy) (by omega)

/-- Right `Λ`-multiplication on `MatlisDual R E M` shifts degree by the degree of `a`. -/
instance instGradedSMulOppositeMatlisDualPiece (M : GradedModuleCat.{u} 𝒜) :
    SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece
      (matlisDualPiece E M.grading) where
  smul_mem {i p} a φ ha hφ := by
    have := M.gradedSMul
    rw [InternalGrading.mem_opposite_piece_iff, InternalGrading.ofDecomposition_piece] at ha
    rw [vadd_eq_add, mem_matlisDualPiece_iff]; intro q x hx hq; rw [MatlisDual.smul_op_apply]
    exact hφ (i + q) (a.unop • x) (SetLike.GradedSMul.smul_mem ha hx) (by omega)

end GradedAlgebraAction
end GradedMatlisDual

section GradedTranslate
variable (R : Type u) [CommRing R] (E : Type u) [AddCommGroup E] [Module R E]
  {Λ : Type u} [Ring Λ] [Algebra R Λ] [Module.Finite R Λ] {𝒜 : ℤ → Submodule R Λ} [GradedAlgebra 𝒜]

/-- The **graded Matlis Auslander–Reiten translate** `D_R Tr(f)` of `f : P₁ ⟶ P₀`. -/
@[expose] noncomputable def gradedMatlisARTranslate {P₁ P₀ : GradedModuleCat.{u} 𝒜}
    [Module.Finite Λ P₁] (f : P₁ ⟶ P₀) : GradedModuleCat.{u} 𝒜 where
  carrier := TauCeti.ArtinAlgebra.MatlisARTranslate R E f.hom
  grading := matlisDualGrading E (transposeGrading f) (finite_transposeGrading_piece_ne_bot f)
  gradedSMul := inferInstanceAs (SetLike.GradedSMul 𝒜 (matlisDualPiece E (transposeGrading f)))

@[simp] theorem gradedMatlisARTranslate_carrier {P₁ P₀ : GradedModuleCat.{u} 𝒜} [Module.Finite Λ P₁]
    (f : P₁ ⟶ P₀) : (gradedMatlisARTranslate R E f).carrier =
      TauCeti.ArtinAlgebra.MatlisARTranslate R E f.hom := (rfl)

@[simp] theorem gradedMatlisARTranslate_grading {P₁ P₀ : GradedModuleCat.{u} 𝒜} [Module.Finite Λ P₁]
    (f : P₁ ⟶ P₀) : (gradedMatlisARTranslate R E f).grading =
      matlisDualGrading E (transposeGrading f) (finite_transposeGrading_piece_ne_bot f) := (rfl)

/-- Membership in degree `p` of `gradedMatlisARTranslate R E f`. -/
theorem mem_gradedMatlisARTranslate_piece_iff {P₁ P₀ : GradedModuleCat.{u} 𝒜} [Module.Finite Λ P₁]
    (f : P₁ ⟶ P₀) (p : ℤ) (φ : gradedMatlisARTranslate R E f) :
    φ ∈ (gradedMatlisARTranslate R E f).grading.piece p ↔
      ∀ q (ψ : Module.Dual Λ P₁), ψ ∈ dualGradingPiece P₁ q → q ≠ -p →
        equivLinearMap R E (AuslanderReitenTranspose f.hom) φ
          (AuslanderReitenTranspose.mk f.hom ψ) = 0 := by
  let φ' : MatlisDual R E (AuslanderReitenTranspose f.hom) := φ
  change φ' ∈ matlisDualPiece E (transposeGrading f) p ↔ _; rw [mem_matlisDualPiece_iff]
  refine ⟨fun h q ψ hψ hq ↦ h q _ ((mem_transposeGrading_piece_iff f q _).2 ⟨ψ, hψ, rfl⟩) hq,
    fun h q y hy hq ↦ ?_⟩
  obtain ⟨ψ, hψ, rfl⟩ := (mem_transposeGrading_piece_iff f q y).1 hy; exact h q ψ hψ hq

/-- Forgetting the grading on `gradedMatlisARTranslate R E f` recovers `D_R Tr(f)`. -/
theorem toModuleCat_obj_gradedMatlisARTranslate {P₁ P₀ : GradedModuleCat.{u} 𝒜} [Module.Finite Λ P₁]
    (f : P₁ ⟶ P₀) : toModuleCat.obj (gradedMatlisARTranslate R E f) =
      ModuleCat.of Λ (TauCeti.ArtinAlgebra.MatlisARTranslate R E f.hom) := (rfl)

/-- Canonical isomorphism `toModuleCat.obj (gradedMatlisARTranslate R E f) ≅ D_R Tr(f)`. -/
@[expose] noncomputable def toModuleCatGradedMatlisARTranslateIso {P₁ P₀ : GradedModuleCat.{u} 𝒜}
    [Module.Finite Λ P₁] (f : P₁ ⟶ P₀) : toModuleCat.obj (gradedMatlisARTranslate R E f) ≅
      ModuleCat.of Λ (TauCeti.ArtinAlgebra.MatlisARTranslate R E f.hom) := Iso.refl _

end GradedTranslate

section ProjectiveAndInjective
variable {R : Type u} [CommRing R] {Λ : Type u} [Ring Λ] [Algebra R Λ]
  {𝒜 : ℤ → Submodule R Λ} [GradedAlgebra 𝒜]

/-- `toModuleCat.obj P` is projective in `ModuleCat Λ` iff `P` is projective. -/
@[grind =] theorem projective_toModuleCat_obj_iff (P : GradedModuleCat.{u} 𝒜) :
    Projective (toModuleCat.obj P) ↔ Projective P :=
  (IsProjective.iff_projective (R := Λ) (toModuleCat.obj P)).symm.trans
    (projective_iff_module_projective P).symm

/-- Every graded `𝒜`-module with injective underlying `Λ`-module is injective. -/
theorem injective_of_module_injective (I : GradedModuleCat.{u} 𝒜) [Module.Injective Λ I] :
    Injective I where
  factors {K L} u i hi := by
    have := K.gradedSMul; have := L.gradedSMul; have := I.gradedSMul
    obtain ⟨v, hv⟩ := Module.Injective.extension_property Λ I K L i.hom
      ((mono_iff_injective i).1 hi) u.hom
    refine ⟨ofHom (L.grading.homogeneousPartOfGradedSMul I.grading 𝒜 v 0)
      (L.grading.isHomogeneous_homogeneousPartOfGradedSMul I.grading 𝒜 v 0), hom_ext ?_⟩
    rw [hom_comp]; simpa only [zero_add] using
      (K.grading.homogeneousPartOfGradedSMul_comp L.grading 𝒜 I.grading v 0 i.isHomogeneous).symm
        |>.trans ((congrArg (K.grading.homogeneousPartOfGradedSMul I.grading 𝒜 · 0) hv).trans
          (K.grading.homogeneousPartOfGradedSMul_eq_self I.grading 𝒜 u.hom 0 u.isHomogeneous))

/-- Instance form of `injective_of_module_injective`. -/
scoped instance instInjectiveOfModuleInjective (I : GradedModuleCat.{u} 𝒜)
    [Module.Injective Λ I] : Injective I := injective_of_module_injective I

section ArtinInjective
variable [IsArtinianRing R] [Module.Finite R Λ]

/-- Over a `ℤ`-graded Artin `R`-algebra `Λ`, a `Λ`-finite `I` is injective iff
`Module.Injective Λ I`. -/
theorem injective_iff_module_injective (I : GradedModuleCat.{u} 𝒜) [Module.Finite Λ I] :
    Injective I ↔ Module.Injective Λ I := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ injective_of_module_injective I⟩; classical
  obtain ⟨E, _, _, ι, hι, -⟩ := exists_isInjectiveEnvelope_quotient_jacobson R
  have := IsArtinianRing.of_finite R Λ
  have := hι.moduleInjective
  obtain ⟨n, g, hg⟩ := exists_injective_linearMap_pi_matlisDual (A := Λ) (N := I)
    (MatlisDual.injective_evalₗ
      (nontrivial_linearMap_of_isMaximal hι.length_quotient_linearMap_eq_one))
  have h𝒜_fin : {d | (InternalGrading.ofDecomposition 𝒜).piece d ≠ ⊥}.Finite := by
    simpa only [InternalGrading.ofDecomposition_piece] using
      finite_piece_ne_bot_of_finite (regular (𝒜 := 𝒜))
  let J₀ : GradedModuleCat.{u} 𝒜 :=
    { carrier := MatlisDual R E Λ
      grading := matlisDualGrading E (InternalGrading.ofDecomposition 𝒜) h𝒜_fin
      gradedSMul := ⟨fun {_ _} a φ ha hφ ↦ by
        rw [vadd_eq_add, matlisDualGrading_piece, mem_matlisDualPiece_iff]; intro q y hy hq
        rw [InternalGrading.ofDecomposition_piece] at hy; rw [MatlisDual.smul_apply]
        exact hφ _ (op a • y) (by
          rw [InternalGrading.ofDecomposition_piece]; exact SetLike.GradedMul.mul_mem hy ha)
          (by omega)⟩ }
  let e_op : Λᵐᵒᵖ ≃ₗ[Λᵐᵒᵖ] Λ := LinearEquiv.ofBijective (LinearMap.toSpanSingleton Λᵐᵒᵖ Λ (1 : Λ))
    ⟨fun _ _ h ↦ MulOpposite.unop_injective (by simpa using h), fun x ↦ ⟨op x, by simp⟩⟩
  have : Module.Finite Λᵐᵒᵖ Λ := Module.Finite.equiv e_op
  have : Module.Projective Λᵐᵒᵖ Λ := Module.Projective.of_equiv e_op
  have : Module.Injective Λ J₀ :=
    (hι.moduleInjective_matlisDual_iff_projective_op (A := Λ) (N := Λ)).2 inferInstance
  let y (k : Fin n) := (homShiftDirectSumEquivRing I J₀).symm ((LinearMap.proj k).comp g)
  let S : Finset (Fin n × ℤ) := Finset.univ.biUnion fun k ↦ (y k).support.map
    ⟨fun j ↦ (k, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let emb : I ⟶ biproduct (fun p : S ↦ J₀.shiftObj p.val.2) :=
    biproduct.lift fun p ↦ y p.val.1 p.val.2
  have : Mono emb := (mono_iff_injective emb).2 fun x₁ x₂ hx ↦ by
    apply sub_eq_zero.1; apply hg; rw [map_zero]; funext k
    have h1 := congrArg (homShiftDirectSumEquivRing I J₀) (DirectSum.sum_support_of (y k))
    rw [map_sum, LinearEquiv.apply_symm_apply] at h1
    have h2 := congrArg (fun φ : I →ₗ[Λ] J₀ ↦ φ (x₁ - x₂)) h1; rw [LinearMap.sum_apply] at h2
    change ((LinearMap.proj k).comp g) (x₁ - x₂) = 0
    rw [← (Finset.sum_congr rfl fun j _ ↦ by rw [homShiftDirectSumEquivRing_of]).trans h2]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hp : (k, j) ∈ S := Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k,
      Finset.mem_map.2 ⟨j, hj, rfl⟩⟩
    have hcomp := congrArg (fun z ↦ (biproduct.π (fun p : S ↦ J₀.shiftObj p.val.2)
      ⟨(k, j), hp⟩).hom z) hx
    simp only [emb, ← LinearMap.comp_apply, ← hom_comp, biproduct.lift_π] at hcomp
    rw [map_sub, hcomp, sub_self]
  let ret := Injective.factorThru (𝟙 I) emb
  have hret : ret.hom ∘ₗ emb.hom = LinearMap.id :=
    congrArg Hom.hom (Injective.comp_factorThru (𝟙 I) emb)
  let eBip := toModuleCat.mapBiproduct (fun p : S ↦ J₀.shiftObj p.val.2) ≪≫
    ModuleCat.biproductIsoPi (fun p : S ↦ toModuleCat.obj (J₀.shiftObj p.val.2))
  have hBip_inj : Module.Injective Λ (biproduct (fun p : S ↦ J₀.shiftObj p.val.2) :
      GradedModuleCat.{u} 𝒜) :=
    (Module.Baer.of_injective (Module.Injective.pi Λ (fun _ : S ↦ (J₀ : Type u)))).of_equiv
      eBip.symm.toLinearEquiv |>.injective
  exact (show Module.Baer Λ I from fun L φ ↦ by
    obtain ⟨ψ, hψ⟩ := Module.Baer.of_injective hBip_inj L (emb.hom.comp φ)
    refine ⟨ret.hom.comp ψ, fun x hx ↦ ?_⟩
    rw [LinearMap.comp_apply, hψ x hx, LinearMap.comp_apply]
    exact LinearMap.congr_fun hret (φ ⟨x, hx⟩)).injective

/-- Over a `ℤ`-graded Artin `R`-algebra `Λ`, `toModuleCat.obj I` is injective iff `I` is. -/
@[grind =] theorem injective_toModuleCat_obj_iff (I : GradedModuleCat.{u} 𝒜)
    [Module.Finite Λ I] : Injective (toModuleCat.obj I) ↔ Injective I :=
  (Module.injective_iff_injective_object Λ (toModuleCat.obj I)).symm.trans
    (injective_iff_module_injective I).symm

end ArtinInjective
end ProjectiveAndInjective

section TranslateProperties
variable {R : Type u} [CommRing R] [IsArtinianRing R] {E : Type u} [AddCommGroup E] [Module R E]
  {ι : R ⧸ Ring.jacobson R →ₗ[R] E} {Λ : Type u} [Ring Λ] [Algebra R Λ] [Module.Finite R Λ]
  {𝒜 : ℤ → Submodule R Λ} [GradedAlgebra 𝒜]

/-- `gradedMatlisARTranslate R E f` is finite over `Λ` when `P₁` is `Λ`-finite and projective. -/
theorem finite_gradedMatlisARTranslate (hι : IsInjectiveEnvelope ι)
    {P₁ P₀ : GradedModuleCat.{u} 𝒜} [Module.Finite Λ P₁] [Projective P₁] (f : P₁ ⟶ P₀) :
    Module.Finite Λ (gradedMatlisARTranslate R E f) := by
  have := (projective_iff_module_projective P₁).1 ‹_›
  exact hι.finite_matlisDual_of_finite_op (A := Λ) (N := AuslanderReitenTranspose f.hom)

/-- For a minimal graded projective presentation of an indecomposable non-projective `C`,
`gradedMatlisARTranslate R E f` is indecomposable. -/
theorem indecomposable_gradedMatlisARTranslate (hι : IsInjectiveEnvelope ι)
    {C P₁ P₀ : GradedModuleCat.{u} 𝒜} [Module.Finite Λ C] [Module.Finite Λ P₁] [Module.Finite Λ P₀]
    [Projective P₁] [Projective P₀] (hiC : Indecomposable C) (hpC : ¬ Projective C) (f : P₁ ⟶ P₀)
    (π : P₀ ⟶ C) (hpres : IsMinimalProjectivePresentation f.hom π.hom) :
    Indecomposable (gradedMatlisARTranslate R E f) := by
  have := (projective_iff_module_projective P₁).1 ‹_›
  have := (projective_iff_module_projective P₀).1 ‹_›; have := finite_gradedMatlisARTranslate hι f
  exact (indecomposable_iff_toModuleCat (gradedMatlisARTranslate R E f)).2 <|
    TauCeti.ArtinAlgebra.isIndecomposable_matlisARTranslate hι
      ((indecomposable_iff_toModuleCat C).1 hiC) (mt (projective_toModuleCat_obj_iff C).1 hpC)
      ⟨ModuleCat.of Λ P₀, ModuleCat.of Λ P₁, f.hom, π.hom, hpres.exact, hpres.surjective⟩ hpres

/-- For a minimal graded projective presentation of a non-projective `C`,
`toModuleCat.obj (gradedMatlisARTranslate R E f)` is not injective in `ModuleCat Λ`. -/
theorem not_injective_toModuleCat_gradedMatlisARTranslate (hι : IsInjectiveEnvelope ι)
    {C P₁ P₀ : GradedModuleCat.{u} 𝒜} [Module.Finite Λ P₁] [Module.Finite Λ P₀]
    [Projective P₁] [Projective P₀] (hpC : ¬ Projective C) (f : P₁ ⟶ P₀) (π : P₀ ⟶ C)
    (hpres : IsMinimalProjectivePresentation f.hom π.hom) :
    ¬ Injective (toModuleCat.obj (gradedMatlisARTranslate R E f)) := by
  have := (projective_iff_module_projective P₁).1 ‹_›
  have := (projective_iff_module_projective P₀).1 ‹_›
  exact TauCeti.ArtinAlgebra.not_injective_matlisARTranslate hι
    (mt (projective_toModuleCat_obj_iff C).1 hpC)
    ⟨ModuleCat.of Λ P₀, ModuleCat.of Λ P₁, f.hom, π.hom, hpres.exact, hpres.surjective⟩ hpres

/-- For a minimal graded projective presentation of a non-projective `C`,
`gradedMatlisARTranslate R E f` is not injective in `GradedModuleCat 𝒜`. -/
theorem not_injective_gradedMatlisARTranslate (hι : IsInjectiveEnvelope ι)
    {C P₁ P₀ : GradedModuleCat.{u} 𝒜} [Module.Finite Λ P₁] [Module.Finite Λ P₀]
    [Projective P₁] [Projective P₀] (hpC : ¬ Projective C) (f : P₁ ⟶ P₀) (π : P₀ ⟶ C)
    (hpres : IsMinimalProjectivePresentation f.hom π.hom) :
    ¬ Injective (gradedMatlisARTranslate R E f) := by
  have := finite_gradedMatlisARTranslate hι f; exact (injective_toModuleCat_obj_iff _).not.1
    (not_injective_toModuleCat_gradedMatlisARTranslate hι hpC f π hpres)

end TranslateProperties

section HomogeneousDualBasis
variable {R : Type u} [CommRing R] {Λ : Type u} [Ring Λ] [Algebra R Λ]
  {𝒜 : ℤ → Submodule R Λ} [GradedAlgebra 𝒜]

/-- Every finitely generated projective `P : GradedModuleCat 𝒜` admits a finite homogeneous dual
basis `bᵢ ∈ P_{qᵢ}`, `φᵢ ∈ (P*)_{-qᵢ}` satisfying `∑ i, φᵢ x • bᵢ = x` for all `x : P`. -/
theorem exists_homogeneous_dualBasis (P : GradedModuleCat.{u} 𝒜) [Module.Finite Λ P]
    [Projective P] : ∃ (n : ℕ) (q : Fin n → ℤ) (b : Fin n → P) (φ : Fin n → Module.Dual Λ P),
      (∀ i, b i ∈ P.grading.piece (q i)) ∧ (∀ i, φ i ∈ dualGradingPiece P (-q i)) ∧
      ∀ x : P, ∑ i, φ i x • b i = x := by
  classical
  obtain ⟨I, hI, d, π, hπ⟩ := exists_finite_free_surjection P
  let : Fintype I := Fintype.ofFinite I; have : Epi π := (epi_iff_surjective π).2 hπ
  let σ : P ⟶ free 𝒜 d := Projective.factorThru (𝟙 P) π; let eqv := Fintype.equivFin I
  refine ⟨Fintype.card I, d ∘ eqv.symm, fun i ↦ π.hom (freeGenerator (eqv.symm i)),
    fun i ↦ (DirectSum.component Λ I (fun _ ↦ Λ) (eqv.symm i)).comp σ.hom,
    fun i ↦ map_mem π (freeGenerator_mem_free_piece (eqv.symm i)),
    fun i ↦ LinearMap.isHomogeneous_def.2 fun p x hx ↦ ?_, fun x ↦ ?_⟩
  · have hmem := (mem_free_piece_iff (𝒜 := 𝒜) (d := d) p (σ.hom x)).1 (map_mem σ hx) (eqv.symm i)
    change (σ.hom x) (eqv.symm i) ∈ 𝒜 (p + -(d (eqv.symm i))); rwa [← sub_eq_add_neg]
  · have hfree (z : free 𝒜 d) : ∑ k : I, z k • π.hom (freeGenerator k) = π.hom z := by
      induction z using DirectSum.induction_on with
      | zero => simp
      | of k a =>
        have hlof : DirectSum.of (fun _ : I ↦ Λ) k a = a • freeGenerator (𝒜 := 𝒜) (d := d) k := by
          ext j; change (DirectSum.of (fun _ : I ↦ Λ) k a) j = a * (freeGenerator (𝒜 := 𝒜) k) j
          rw [DirectSum.of_apply, freeGenerator_apply]; split_ifs <;> simp
        rw [hlof, map_smul, Finset.sum_eq_single k]
        · change (a * (freeGenerator (𝒜 := 𝒜) (d := d) k) k) • _ = _
          rw [freeGenerator_apply]; simp
        · intro j _ hjk; change (a * (freeGenerator (𝒜 := 𝒜) (d := d) k) j) • _ = 0
          rw [freeGenerator_apply]; simp [hjk.symm]
        · exact fun hk ↦ absurd (Finset.mem_univ k) hk
      | add _ _ hz₁ hz₂ =>
        simp only [DirectSum.add_apply, add_smul, Finset.sum_add_distrib, hz₁, hz₂, map_add]
    change ∑ i : Fin (Fintype.card I), σ.hom x (eqv.symm i) • π.hom (freeGenerator (eqv.symm i)) = x
    rw [eqv.symm.sum_comp (fun k : I ↦ σ.hom x k • π.hom (freeGenerator k)), hfree (σ.hom x)]
    exact congrArg (fun g : P ⟶ P ↦ g.hom x) (Projective.factorThru_comp (𝟙 P) π)

end HomogeneousDualBasis

section CocycleDegreeOrthogonality
variable {R : Type u} [CommRing R] {E : Type u} [AddCommGroup E] [Module R E]
  {Λ : Type u} [Ring Λ] [Algebra R Λ] [Module.Finite R Λ] {𝒜 : ℤ → Submodule R Λ} [GradedAlgebra 𝒜]

private theorem isHomogeneous_matlisARTranslateToNakayama {P₁ P₀ : GradedModuleCat.{u} 𝒜}
    [Module.Finite Λ P₁] (f : P₁ ⟶ P₀) :
    LinearMap.IsHomogeneous (TauCeti.ArtinAlgebra.matlisARTranslateToNakayama R E f.hom)
      (gradedMatlisARTranslate R E f).grading.piece (matlisDualPiece E (dualGrading P₁)) 0 :=
  LinearMap.isHomogeneous_def.2 fun p φ hφ ↦ by
    rw [add_zero, mem_matlisDualPiece_iff]; intro q ψ hψ hq
    rw [TauCeti.ArtinAlgebra.matlisARTranslateToNakayama_apply]
    exact (mem_gradedMatlisARTranslate_piece_iff R E f p φ).1 hφ q ψ hψ hq

private theorem matlisARCocyclePairing_apply_mk_eq_zero_aux {P₁ P₀ : GradedModuleCat.{u} 𝒜}
    [Module.Finite Λ P₁] [Module.Finite Λ P₀] [Module.Projective Λ P₁] [Module.Projective Λ P₀]
    (f : P₁ ⟶ P₀) {d e : ℤ} {N : Type u} [AddCommGroup N] [Module Λ N] [Module R N]
    [IsScalarTower R Λ N] {u : N →ₗ[Λ] TauCeti.ArtinAlgebra.MatlisARTranslate R E f.hom}
    (g : LinearMap.ker ((LinearMap.ker f.hom).subtype.lcomp R N))
    (hug : LinearMap.IsHomogeneous (u.comp g.val) P₁.grading.piece
      (gradedMatlisARTranslate R E f).grading.piece (e + d)) (hde : d + e ≠ 0) :
    equivLinearMap R E _ (TauCeti.ArtinAlgebra.matlisARCocyclePairing R E f.hom u)
      (Submodule.Quotient.mk g) = 0 := by
  have : Projective P₁ := projective_of_module_projective P₁
  rw [TauCeti.ArtinAlgebra.matlisARCocyclePairing_apply_mk]
  obtain ⟨_, q, b, φ, hb, hφ, hsum⟩ := exists_homogeneous_dualBasis P₁
  rw [TauCeti.ArtinAlgebra.matlisNakayamaHomEquiv_apply_of_dualBasis R E Λ b φ hsum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hUbi : TauCeti.ArtinAlgebra.matlisARTranslateToNakayama R E f.hom (u (g.val (b i))) ∈
      matlisDualPiece E (dualGrading P₁) (q i + (e + d)) := by
    simpa only [add_zero, LinearMap.comp_apply] using
      (isHomogeneous_matlisARTranslateToNakayama (R := R) (E := E) f).map_mem (hug.map_mem (hb i))
  simpa only [LinearMap.comp_apply] using
    matlisDualPiece_apply_eq_zero_of_add_ne_zero E hUbi (hφ i) (by omega)

/-- **Degree-orthogonality of the Matlis Auslander–Reiten cocycle pairing.** -/
theorem matlisARCocyclePairing_apply_mk_eq_zero_of_add_ne_zero {P₁ P₀ : GradedModuleCat.{u} 𝒜}
    [Module.Finite Λ P₁] [Module.Finite Λ P₀] [Module.Projective Λ P₁] [Module.Projective Λ P₀]
    (f : P₁ ⟶ P₀) {d e : ℤ} {u : Module.End Λ (TauCeti.ArtinAlgebra.MatlisARTranslate R E f.hom)}
    (hu : u ∈ endGrading (gradedMatlisARTranslate R E f) d)
    (g : LinearMap.ker ((LinearMap.ker f.hom).subtype.lcomp R
      (TauCeti.ArtinAlgebra.MatlisARTranslate R E f.hom)))
    (hg : LinearMap.IsHomogeneous g.val P₁.grading.piece
      (gradedMatlisARTranslate R E f).grading.piece e) (hde : d + e ≠ 0) :
    equivLinearMap R E _ (TauCeti.ArtinAlgebra.matlisARCocyclePairing R E f.hom u)
      (Submodule.Quotient.mk g) = 0 :=
  matlisARCocyclePairing_apply_mk_eq_zero_aux f g (LinearMap.isHomogeneous_def.2 fun q x hx ↦ by
    rw [← add_assoc]
    exact ((mem_endGrading_iff (gradedMatlisARTranslate R E f) d u).1 hu).map_mem (hg.map_mem hx))
    hde

end CocycleDegreeOrthogonality

section ReflectionAndDescent
variable {R : Type u} [CommRing R] {Λ : Type u} [Ring Λ] [Algebra R Λ]
  {𝒜 : ℤ → Submodule R Λ} [GradedAlgebra 𝒜]

private noncomputable def homPart0 {M N : GradedModuleCat.{u} 𝒜} (u : M →ₗ[Λ] N) : M ⟶ N := by
  have := M.gradedSMul; have := N.gradedSMul
  exact ofHom (M.grading.homogeneousPartOfGradedSMul N.grading 𝒜 u 0)
    (M.grading.isHomogeneous_homogeneousPartOfGradedSMul N.grading 𝒜 u 0)

private theorem comp_homPart0 {M N P : GradedModuleCat.{u} 𝒜} (u : M →ₗ[Λ] N) (f : N ⟶ P)
    (g : M ⟶ P) (h : f.hom.comp u = g.hom) : homPart0 u ≫ f = g := by
  have := M.gradedSMul; have := N.gradedSMul; have := P.gradedSMul
  refine hom_ext ?_; rw [hom_comp]; simpa only [homPart0, hom_ofHom, add_zero] using
    (M.grading.comp_homogeneousPartOfGradedSMul N.grading 𝒜 P.grading u 0 f.isHomogeneous).trans
      ((congrArg (M.grading.homogeneousPartOfGradedSMul P.grading 𝒜 · 0) h).trans
        (M.grading.homogeneousPartOfGradedSMul_eq_self P.grading 𝒜 g.hom 0 g.isHomogeneous))

private theorem homPart0_comp {M N P : GradedModuleCat.{u} 𝒜} (f : M ⟶ N) (u : N →ₗ[Λ] P)
    (g : M ⟶ P) (h : u.comp f.hom = g.hom) : f ≫ homPart0 u = g := by
  have := M.gradedSMul; have := N.gradedSMul; have := P.gradedSMul
  refine hom_ext ?_; rw [hom_comp]; simpa only [homPart0, hom_ofHom, zero_add] using
    (M.grading.homogeneousPartOfGradedSMul_comp N.grading 𝒜 P.grading u 0 f.isHomogeneous).symm
      |>.trans ((congrArg (M.grading.homogeneousPartOfGradedSMul P.grading 𝒜 · 0) h).trans
        (M.grading.homogeneousPartOfGradedSMul_eq_self P.grading 𝒜 g.hom 0 g.isHomogeneous))

/-- `toModuleCat` preserves and reflects split epimorphisms in `GradedModuleCat 𝒜`. -/
@[grind =] theorem isSplitEpi_toModuleCat_map_iff {M N : GradedModuleCat.{u} 𝒜} (f : M ⟶ N) :
    IsSplitEpi (toModuleCat.map f) ↔ IsSplitEpi f :=
  ⟨fun _ ↦ .mk' ⟨homPart0 (section_ (toModuleCat.map f)).hom,
    comp_homPart0 _ f (𝟙 N) (congrArg ModuleCat.Hom.hom (IsSplitEpi.id (toModuleCat.map f)))⟩,
   fun _ ↦ inferInstance⟩

/-- `ModuleCat.ofHom f.hom` is a split epimorphism iff `f` is a split epimorphism. -/
@[grind =] theorem isSplitEpi_ofHom_hom_iff {M N : GradedModuleCat.{u} 𝒜} (f : M ⟶ N) :
    IsSplitEpi (ModuleCat.ofHom f.hom) ↔ IsSplitEpi f :=
  isSplitEpi_toModuleCat_map_iff f

/-- `toModuleCat` preserves and reflects split monomorphisms in `GradedModuleCat 𝒜`. -/
@[grind =] theorem isSplitMono_toModuleCat_map_iff {M N : GradedModuleCat.{u} 𝒜} (f : M ⟶ N) :
    IsSplitMono (toModuleCat.map f) ↔ IsSplitMono f :=
  ⟨fun _ ↦ .mk' ⟨homPart0 (retraction (toModuleCat.map f)).hom,
    homPart0_comp f _ (𝟙 M) (congrArg ModuleCat.Hom.hom (IsSplitMono.id (toModuleCat.map f)))⟩,
   fun _ ↦ inferInstance⟩

/-- `ModuleCat.ofHom f.hom` is a split monomorphism iff `f` is a split monomorphism. -/
@[grind =] theorem isSplitMono_ofHom_hom_iff {M N : GradedModuleCat.{u} 𝒜} (f : M ⟶ N) :
    IsSplitMono (ModuleCat.ofHom f.hom) ↔ IsSplitMono f :=
  isSplitMono_toModuleCat_map_iff f

/-- Any graded morphism whose image in `ModuleCat Λ` is right almost split is right almost split. -/
theorem isRightAlmostSplit_of_toModuleCat {M N : GradedModuleCat.{u} 𝒜} {f : M ⟶ N}
    (hf : IsRightAlmostSplit (toModuleCat.map f)) : IsRightAlmostSplit f := by
  refine isRightAlmostSplit_iff.2 ⟨fun hs ↦ hf.not_isSplitEpi
    ((isSplitEpi_toModuleCat_map_iff f).2 hs), fun Z g hg ↦ ?_⟩
  obtain ⟨h, hh⟩ := hf.factors (toModuleCat.obj Z) (toModuleCat.map g)
    (mt (isSplitEpi_toModuleCat_map_iff g).1 hg)
  exact ⟨homPart0 h.hom, comp_homPart0 h.hom f g (congrArg ModuleCat.Hom.hom hh)⟩

/-- Any graded morphism whose image in `ModuleCat Λ` is left almost split is left almost split. -/
theorem isLeftAlmostSplit_of_toModuleCat {M N : GradedModuleCat.{u} 𝒜} {f : M ⟶ N}
    (hf : IsLeftAlmostSplit (toModuleCat.map f)) : IsLeftAlmostSplit f := by
  refine isLeftAlmostSplit_iff.2 ⟨fun hs ↦ hf.not_isSplitMono
    ((isSplitMono_toModuleCat_map_iff f).2 hs), fun Z g hg ↦ ?_⟩
  obtain ⟨h, hh⟩ := hf.factors (toModuleCat.obj Z) (toModuleCat.map g)
    (mt (isSplitMono_toModuleCat_map_iff g).1 hg)
  exact ⟨homPart0 h.hom, homPart0_comp f h.hom g (congrArg ModuleCat.Hom.hom hh)⟩

/-- Any short complex in `GradedModuleCat 𝒜` whose image in `ModuleCat Λ` is almost split is
almost split in `GradedModuleCat 𝒜`. -/
theorem isAlmostSplit_of_map_toModuleCat {S : ShortComplex (GradedModuleCat.{u} 𝒜)}
    (hS : (S.map toModuleCat).IsAlmostSplit) : S.IsAlmostSplit where
  shortExact :=
    { exact := (S.exact_map_iff_of_faithful toModuleCat).1 hS.shortExact.exact
      mono_f := (mono_iff_injective S.f).2
        ((ModuleCat.mono_iff_injective (toModuleCat.map S.f)).1 hS.shortExact.mono_f)
      epi_g := (epi_iff_surjective S.g).2
        ((ModuleCat.epi_iff_surjective (toModuleCat.map S.g)).1 hS.shortExact.epi_g) }
  isLeftAlmostSplit_f := isLeftAlmostSplit_of_toModuleCat hS.isLeftAlmostSplit_f
  isRightAlmostSplit_g := isRightAlmostSplit_of_toModuleCat hS.isRightAlmostSplit_g

end ReflectionAndDescent

section GradedAlmostSplit
variable {R : Type u} [CommRing R] [IsArtinianRing R]
  {Λ : Type u} [Ring Λ] [Algebra R Λ] [Module.Finite R Λ] {𝒜 : ℤ → Submodule R Λ} [GradedAlgebra 𝒜]

private theorem isRightAlmostSplit_fullSubcategory {C : Type*} [Category* C] (P : ObjectProperty C)
    {X Y : P.FullSubcategory} {f : X ⟶ Y} (hf : IsRightAlmostSplit (P.ι.map f)) :
    IsRightAlmostSplit f :=
  isRightAlmostSplit_iff.2 ⟨fun _ ↦ hf.not_isSplitEpi (.mk' ⟨P.ι.map (section_ f),
      by rw [← Functor.map_comp, IsSplitEpi.id, CategoryTheory.Functor.map_id]⟩), fun W g hg ↦ by
    obtain ⟨l, hl⟩ := hf.factors W.obj (P.ι.map g) fun _ ↦ hg (.mk'
      ⟨ObjectProperty.homMk (section_ (P.ι.map g)),
        ObjectProperty.hom_ext _ (IsSplitEpi.id (P.ι.map g))⟩)
    exact ⟨ObjectProperty.homMk l, ObjectProperty.hom_ext _ hl⟩⟩

private theorem isAlmostSplit_fgModuleCat {A : Type u} [Ring A] [IsNoetherianRing A]
    {S : ShortComplex (FGModuleCat.{u} A)}
    (hS : (S.map (forget₂ (FGModuleCat.{u} A) (ModuleCat.{u} A))).IsAlmostSplit) :
    S.IsAlmostSplit :=
  let F := forget₂ (FGModuleCat.{u} A) (ModuleCat.{u} A)
  { shortExact := { exact := (S.exact_map_iff_of_faithful F).1 hS.shortExact.exact
                    mono_f := F.mono_of_mono_map hS.shortExact.mono_f
                    epi_g := F.epi_of_epi_map hS.shortExact.epi_g }
    isLeftAlmostSplit_f := isLeftAlmostSplit_iff.2 ⟨fun _ ↦ hS.isLeftAlmostSplit_f.not_isSplitMono
        (.mk' ⟨F.map (retraction S.f), congrArg F.map (IsSplitMono.id S.f)⟩), fun W k hk ↦ by
      obtain ⟨l, hl⟩ := hS.isLeftAlmostSplit_f.factors W.obj (F.map k) fun _ ↦ hk (.mk'
        ⟨ObjectProperty.homMk (retraction (F.map k)),
          ObjectProperty.hom_ext _ (IsSplitMono.id (F.map k))⟩)
      exact ⟨ObjectProperty.homMk l, ObjectProperty.hom_ext _ hl⟩⟩
    isRightAlmostSplit_g := isRightAlmostSplit_fullSubcategory (ModuleCat.isFG A)
      hS.isRightAlmostSplit_g }

private theorem mem_jacobsonRadical_of_endGrading_ne_zero (X : GradedModuleCat.{u} 𝒜)
    [Module.Finite Λ X] (hiX : Indecomposable X) {d : ℤ} (hd : d ≠ 0) {u : Module.End Λ X}
    (hu : u ∈ endGrading X d) : (ModuleCat.ofHom u : toModuleCat.obj X ⟶ toModuleCat.obj X) ∈
      jacobsonRadical (toModuleCat.obj X) (toModuleCat.obj X) := by
  classical have : IsLocalRing (End (toModuleCat.obj X)) :=
    isLocalRing_end_of_indecomposable (R := R) ((indecomposable_iff_toModuleCat X).1 hiX)
  let u_hom : toModuleCat.obj X ⟶ toModuleCat.obj X := ModuleCat.ofHom u
  change u_hom ∈ jacobsonRadical (toModuleCat.obj X) (toModuleCat.obj X)
  rw [mem_jacobsonRadical_self_iff_not_isUnit (f := End.of u_hom)]; rintro ⟨v, hv⟩
  let hfin := finite_endGrading_ne_bot X; let B : ℕ := (hfin.toFinset.image Int.natAbs).sup id
  have hpow : u ^ (B + 1) ∈ endGrading X ((B + 1 : ℕ) • d) := SetLike.pow_mem_graded (B + 1) hu
  have hbot : endGrading X ((B + 1 : ℕ) • d) = ⊥ := by
    by_contra hne; have habs : ((B + 1 : ℕ) • d).natAbs ≤ B := Finset.le_sup (f := (id : ℕ → ℕ))
      (Finset.mem_image_of_mem Int.natAbs (hfin.mem_toFinset.2 hne))
    rw [nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] at habs
    have := Nat.le_mul_of_pos_right (B + 1) (Int.natAbs_pos.2 hd); omega
  rw [hbot, Submodule.mem_bot] at hpow
  have hv_pow : (v : End (toModuleCat.obj X)) ^ (B + 1) = 0 :=
    (toModuleCat.obj X).endRingEquiv.injective (by rw [map_pow, map_zero, hv]; exact hpow)
  exact Units.ne_zero (v ^ (B + 1)) (by rwa [Units.val_pow_eq_pow_val])

omit [GradedAlgebra 𝒜] in
private theorem isFiniteLength_ext_of_finite {P₁ P₀ : GradedModuleCat.{u} 𝒜} [Module.Finite Λ P₁]
    [Module.Projective Λ P₀] (f : P₁ ⟶ P₀) (N : ModuleCat.{u} Λ)
    [Module.Finite Λ N] :
    IsFiniteLength R (Ext (ModuleCat.of Λ (P₀ ⧸ LinearMap.range f.hom)) N 1) := by
  have : Module.Finite R N := Module.Finite.trans Λ N
  obtain ⟨_, p_gen, hp_gen⟩ := Module.Finite.exists_fin' Λ P₁
  have : Module.Finite R (P₁ →ₗ[Λ] N) := Module.Finite.of_injective (p_gen.lcomp R N)
    (LinearMap.lcomp_injective_of_surjective p_gen hp_gen)
  have : IsNoetherian R (P₁ →ₗ[Λ] N) := isNoetherian_of_isNoetherianRing_of_finite R _
  let Z : Submodule R (P₁ →ₗ[Λ] N) := LinearMap.ker ((LinearMap.ker f.hom).subtype.lcomp R N)
  have : Module.Finite R Z := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  let Ksub : Submodule R Z := (LinearMap.range (f.hom.lcomp R N)).comap Z.subtype
  have : Module.Finite R (LinearMap.HomCocycleQuotient (k := R) f.hom N) :=
    Module.Finite.of_surjective Ksub.mkQ (Submodule.mkQ_surjective Ksub)
  have : Module.Finite R (Ext (ModuleCat.of Λ (P₀ ⧸ LinearMap.range f.hom)) N 1) :=
    Module.Finite.equiv (LinearMap.homCocycleQuotientEquivExt (k := R) f.hom N)
  exact isFiniteLength_of_finite R _

private noncomputable def rangeHomOfCocycle {P₁ P₀ : GradedModuleCat.{u} 𝒜} (f : P₁ ⟶ P₀)
    (N : ModuleCat.{u} Λ) (g : LinearMap.ker ((LinearMap.ker f.hom).subtype.lcomp R N)) :
    LinearMap.range f.hom →ₗ[Λ] N :=
  (LinearMap.rangeHomEquivCocycles (k := R) (N := N) f.hom).symm g

omit [IsArtinianRing R] [Module.Finite R Λ] [GradedAlgebra 𝒜] in
private theorem rangeHomOfCocycle_apply_rangeRestrict {P₁ P₀ : GradedModuleCat.{u} 𝒜} (f : P₁ ⟶ P₀)
    (N : ModuleCat.{u} Λ) (g : LinearMap.ker ((LinearMap.ker f.hom).subtype.lcomp R N)) (x : P₁) :
    rangeHomOfCocycle f N g (f.hom.rangeRestrict x) = g.val x :=
  LinearMap.rangeHomEquivCocycles_symm_apply_rangeRestrict (k := R) (N := N) f.hom g x

omit [IsArtinianRing R] [Module.Finite R Λ] [GradedAlgebra 𝒜] in
private theorem homCocycleQuotientEquivExt_mk_rangeHomOfCocycle {P₁ P₀ : GradedModuleCat.{u} 𝒜}
    [Module.Projective Λ P₀] (f : P₁ ⟶ P₀) (N : ModuleCat.{u} Λ)
    (g : LinearMap.ker ((LinearMap.ker f.hom).subtype.lcomp R N)) :
    ((LinearMap.range f.hom).shortExact_quotientShortComplex).extClass.comp
        (Ext.mk₀ (ModuleCat.ofHom (rangeHomOfCocycle f N g) :
          (LinearMap.range f.hom).quotientShortComplex.X₁ ⟶ N)) (add_zero 1) =
      LinearMap.homCocycleQuotientEquivExt (k := R) f.hom N (Submodule.Quotient.mk g) := by
  have hmk := LinearMap.homCocycleQuotientEquivExt_mk (k := R) f.hom N (rangeHomOfCocycle f N g)
  dsimp only [rangeHomOfCocycle] at hmk; rw [LinearEquiv.apply_symm_apply] at hmk; exact hmk.symm

omit [IsArtinianRing R] [Module.Finite R Λ] in
private theorem homogeneousPart_mem_cocycleKer {P₁ P₀ X : GradedModuleCat.{u} 𝒜}
    [Module.Finite Λ P₁] (f : P₁ ⟶ P₀) (g : P₁ →ₗ[Λ] X)
    (hg : ∀ z : LinearMap.ker f.hom, g z.val = 0) (j : ℤ) (z : LinearMap.ker f.hom) :
    ((homShiftDirectSumEquivRing P₁ X).symm g j).hom z.val = 0 := by
  classical
  have := P₁.gradedSMul; have := X.gradedSMul
  rw [homShiftDirectSumEquivRing_symm_apply_hom,
    ← DirectSum.sum_support_decompose P₁.grading.piece z.val, map_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [P₁.grading.homogeneousPartOfGradedSMul_apply_of_mem X.grading 𝒜 g (-j)
    (DirectSum.decompose P₁.grading.piece z.val p).property,
    hg ⟨_, f.isHomogeneous.isHomogeneous_ker p z.property⟩,
    DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]

omit [IsArtinianRing R] [Module.Finite R Λ] [GradedAlgebra 𝒜] in
private theorem matlisARExtEquiv_map_mk_eq_cocyclePairing {E : Type u} [AddCommGroup E] [Module R E]
    {ι : R ⧸ Ring.jacobson R →ₗ[R] E} (hι : IsInjectiveEnvelope ι) {P₁ P₀ : GradedModuleCat.{u} 𝒜}
    [Module.Finite Λ P₁] [Module.Finite Λ P₀] [Module.Projective Λ P₁] [Module.Projective Λ P₀]
    (f : P₁ ⟶ P₀) (N : ModuleCat.{u} Λ)
    (v : N ⟶ ModuleCat.of Λ (TauCeti.ArtinAlgebra.MatlisARTranslate R E f.hom))
    (g : LinearMap.HomCocycleQuotient (k := R) f.hom N) :
    equivLinearMap R E _ (TauCeti.ArtinAlgebra.matlisARExtEquiv hι f.hom N
        ((ExactStructure.abelian (ModuleCat.{u} Λ)).injectiveStableFunctor.map v))
      (LinearMap.homCocycleQuotientEquivExt (k := R) f.hom N g) =
      equivLinearMap R E _ (TauCeti.ArtinAlgebra.matlisARCocyclePairing R E f.hom v.hom) g := by
  rw [TauCeti.ArtinAlgebra.matlisARExtEquiv_apply, TauCeti.ArtinAlgebra.matlisARStableHomEquiv_map]

omit [IsArtinianRing R] [Module.Finite R Λ] [GradedAlgebra 𝒜] in
private theorem endGrading_decompose_sum_hom (X : GradedModuleCat.{u} 𝒜)
    [DirectSum.Decomposition (endGrading X)] [∀ i : ℤ, DecidableEq (endGrading X i)]
    (u : toModuleCat.obj X ⟶ toModuleCat.obj X) :
    u = ∑ d ∈ (DirectSum.decompose (endGrading X) (u.hom : Module.End Λ X)).support,
      ModuleCat.ofHom (DirectSum.decompose (endGrading X) (u.hom : Module.End Λ X) d :
        Module.End Λ X) := by
  let u_end : Module.End Λ X := u.hom
  have hcoe : ∀ t : Finset ℤ, (∑ d ∈ t, (DirectSum.decompose (endGrading X) u_end d :
      Module.End Λ X) : Module.End Λ X) = (∑ d ∈ t, (ModuleCat.ofHom
      (DirectSum.decompose (endGrading X) u_end d : Module.End Λ X) :
        toModuleCat.obj X ⟶ toModuleCat.obj X)).hom := fun t ↦ by
    induction t using Finset.cons_induction with
    | empty => rfl
    | cons _ _ _ ih => rw [Finset.sum_cons, Finset.sum_cons, ModuleCat.hom_add, ← ih]; rfl
  exact ModuleCat.hom_ext
    ((DirectSum.sum_support_decompose (endGrading X) u_end).symm.trans (hcoe _))

omit [IsArtinianRing R] in
private theorem cocyclePairing_eq_homPart0 {E : Type u} [AddCommGroup E] [Module R E]
    {P₁ P₀ : GradedModuleCat.{u} 𝒜} [Module.Finite Λ P₁] [Module.Finite Λ P₀]
    [Module.Projective Λ P₁] [Module.Projective Λ P₀] (f : P₁ ⟶ P₀) (N : ModuleCat.{u} Λ)
    (hN : N = toModuleCat.obj (gradedMatlisARTranslate R E f))
    (g_coc : LinearMap.ker ((LinearMap.ker f.hom).subtype.lcomp R N))
    (g₀_gr : P₁ ⟶ gradedMatlisARTranslate R E f)
    (hg₀_def : (g₀_gr.hom : P₁ →ₗ[Λ] gradedMatlisARTranslate R E f) =
      (homPart0 (cast (by rw [hN]; rfl) g_coc.val :
        P₁ →ₗ[Λ] gradedMatlisARTranslate R E f)).hom) :
    ∃ hg₀ : (cast (by rw [hN]; rfl) (g₀_gr.hom : P₁ →ₗ[Λ] gradedMatlisARTranslate R E f) :
        P₁ →ₗ[Λ] N) ∈ LinearMap.ker ((LinearMap.ker f.hom).subtype.lcomp R N),
      (∀ u₀ : N ⟶ ModuleCat.of Λ (TauCeti.ArtinAlgebra.MatlisARTranslate R E f.hom),
        (cast (by rw [hN]; rfl) u₀.hom : Module.End Λ (gradedMatlisARTranslate R E f)) ∈
          endGrading (gradedMatlisARTranslate R E f) 0 →
        equivLinearMap R E _ (TauCeti.ArtinAlgebra.matlisARCocyclePairing R E f.hom u₀.hom)
          (Submodule.Quotient.mk ⟨_, hg₀⟩) =
        equivLinearMap R E _ (TauCeti.ArtinAlgebra.matlisARCocyclePairing R E f.hom u₀.hom)
          (Submodule.Quotient.mk g_coc)) ∧
      (∀ (d : ℤ), d ≠ 0 →
        ∀ ud : N ⟶ ModuleCat.of Λ (TauCeti.ArtinAlgebra.MatlisARTranslate R E f.hom),
          (cast (by rw [hN]; rfl) ud.hom : Module.End Λ (gradedMatlisARTranslate R E f)) ∈
            endGrading (gradedMatlisARTranslate R E f) d →
          equivLinearMap R E _ (TauCeti.ArtinAlgebra.matlisARCocyclePairing R E f.hom ud.hom)
            (Submodule.Quotient.mk ⟨_, hg₀⟩) = 0) := by
  classical
  subst hN; let X := gradedMatlisARTranslate R E f
  let y_g := (homShiftDirectSumEquivRing P₁ X).symm (g_coc.val : P₁ →ₗ[Λ] X)
  have hpart (j : ℤ) : (((y_g j).hom : P₁ →ₗ[Λ] X) : P₁ →ₗ[Λ] toModuleCat.obj X) ∈
      LinearMap.ker ((LinearMap.ker f.hom).subtype.lcomp R (toModuleCat.obj X)) := by
    let fj : P₁ →ₗ[Λ] toModuleCat.obj X := ((y_g j).hom : P₁ →ₗ[Λ] X)
    change fj ∈ LinearMap.ker ((LinearMap.ker f.hom).subtype.lcomp R (toModuleCat.obj X))
    exact LinearMap.mem_ker.2 (LinearMap.ext fun z ↦ homogeneousPart_mem_cocycleKer f (X := X)
      (g_coc.val : P₁ →ₗ[Λ] X) (fun w ↦ LinearMap.congr_fun (LinearMap.mem_ker.1 g_coc.property) w)
      j z)
  have hg₀_hom : (g₀_gr.hom : P₁ →ₗ[Λ] toModuleCat.obj X) = ((y_g 0).hom : P₁ →ₗ[Λ] X) :=
    hg₀_def.trans (homShiftDirectSumEquivRing_symm_apply_hom P₁ X (g_coc.val : P₁ →ₗ[Λ] X) 0).symm
  let hg₀ : (g₀_gr.hom : P₁ →ₗ[Λ] toModuleCat.obj X) ∈
      LinearMap.ker ((LinearMap.ker f.hom).subtype.lcomp R (toModuleCat.obj X)) := hg₀_hom ▸ hpart 0
  refine ⟨hg₀, fun u₀ hu₀ ↦ ?_, fun d hd0 ud hud ↦ ?_⟩
  · let Z := LinearMap.ker ((LinearMap.ker f.hom).subtype.lcomp R (toModuleCat.obj X))
    let Ksub : Submodule R Z :=
      (LinearMap.range (f.hom.lcomp R (toModuleCat.obj X))).comap Z.subtype
    have hg_sum : g_coc = ∑ j ∈ y_g.support, (⟨((y_g j).hom : P₁ →ₗ[Λ] X), hpart j⟩ : Z) := by
      refine Subtype.ext (LinearMap.ext fun x ↦ ?_); rw [Submodule.coe_sum, LinearMap.sum_apply]
      have h1 := LinearMap.congr_fun
        (congrArg (homShiftDirectSumEquivRing P₁ X) (DirectSum.sum_support_of y_g)).symm x
      have h2 : homShiftDirectSumEquivRing P₁ X y_g = (g_coc.val : P₁ →ₗ[Λ] X) :=
        LinearEquiv.apply_symm_apply _ _
      rw [h2, map_sum, LinearMap.sum_apply] at h1; exact h1.trans (Finset.sum_congr rfl fun j _ ↦
        LinearMap.congr_fun (homShiftDirectSumEquivRing_of P₁ X j (y_g j)) x)
    have hq_sum : (Submodule.Quotient.mk g_coc :
        LinearMap.HomCocycleQuotient (k := R) f.hom (toModuleCat.obj X)) =
        ∑ j ∈ y_g.support, Submodule.Quotient.mk ⟨((y_g j).hom : P₁ →ₗ[Λ] X), hpart j⟩ := by
      change Ksub.mkQ g_coc = ∑ j ∈ y_g.support, Ksub.mkQ ⟨((y_g j).hom : P₁ →ₗ[Λ] X), hpart j⟩
      rw [hg_sum, map_sum]
    rw [hq_sum, map_sum]; symm
    have hvan_ne (j : ℤ) (hj0 : j ≠ 0) :
        equivLinearMap R E _ (TauCeti.ArtinAlgebra.matlisARCocyclePairing R E f.hom u₀.hom)
          (Submodule.Quotient.mk ⟨((y_g j).hom : P₁ →ₗ[Λ] X), hpart j⟩) = 0 := by
      have hyj : LinearMap.IsHomogeneous (y_g j).hom P₁.grading.piece X.grading.piece (-j) := by
        simpa only [zero_sub] using
          (_root_.LinearMap.isHomogeneous_shiftObj_iff (M := P₁) (N := X) (y_g j).hom j 0).1
            (y_g j).isHomogeneous
      exact matlisARCocyclePairing_apply_mk_eq_zero_aux f (d := 0) (e := -j) (u := u₀.hom)
        ⟨((y_g j).hom : P₁ →ₗ[Λ] X), hpart j⟩ (LinearMap.isHomogeneous_def.2 fun q x hx ↦ by
          rw [← add_assoc]
          exact ((mem_endGrading_iff X 0 _).1 hu₀).map_mem (hyj.map_mem hx)) (by omega)
    by_cases h0mem : (0 : ℤ) ∈ y_g.support
    · rw [Finset.sum_eq_single 0 (fun j _ hj0 ↦ hvan_ne j hj0) (fun h ↦ absurd h0mem h)]
      congr 2; exact Subtype.ext hg₀_hom.symm
    · rw [Finset.sum_eq_zero fun j hj ↦ hvan_ne j (fun h ↦ h0mem (h ▸ hj))]
      have hg0_eq : (⟨cast rfl g₀_gr.hom, hg₀⟩ : Z) = 0 := Subtype.ext <| by
        change (g₀_gr.hom : P₁ →ₗ[Λ] toModuleCat.obj X) = 0; rw [hg₀_hom]
        change ((y_g 0).hom : P₁ →ₗ[Λ] X) = 0; rw [DFinsupp.notMem_support_iff.1 h0mem, hom_zero]
      exact (by rw [hg0_eq, Submodule.Quotient.mk_zero, map_zero] :
        equivLinearMap R E _ (TauCeti.ArtinAlgebra.matlisARCocyclePairing R E f.hom u₀.hom)
          (Submodule.Quotient.mk ⟨cast rfl g₀_gr.hom, hg₀⟩) = 0).symm
  · refine matlisARCocyclePairing_apply_mk_eq_zero_aux f (d := d) (e := 0) (u := ud.hom)
      ⟨(g₀_gr.hom : P₁ →ₗ[Λ] toModuleCat.obj X), hg₀⟩
      (LinearMap.isHomogeneous_def.2 fun q x hx ↦ ?_) (by omega)
    rw [← add_assoc]
    exact ((mem_endGrading_iff X d _).1 hud).map_mem (g₀_gr.isHomogeneous.map_mem hx)

private theorem ext_eq_of_homogeneousPart_zero {E : Type u} [AddCommGroup E] [Module R E]
    {ι : R ⧸ Ring.jacobson R →ₗ[R] E} (hι : IsInjectiveEnvelope ι) {P₁ P₀ : GradedModuleCat.{u} 𝒜}
    [Module.Finite Λ P₁] [Module.Finite Λ P₀] [Module.Projective Λ P₁] [Module.Projective Λ P₀]
    (f : P₁ ⟶ P₀) (hiX : Indecomposable (gradedMatlisARTranslate R E f))
    (φ : MatlisDual R E ((ExactStructure.abelian (ModuleCat.{u} Λ)).injectiveStableFunctor.obj
          (ModuleCat.of Λ (TauCeti.ArtinAlgebra.MatlisARTranslate R E f.hom)) ⟶
        (ExactStructure.abelian (ModuleCat.{u} Λ)).injectiveStableFunctor.obj
          (ModuleCat.of Λ (TauCeti.ArtinAlgebra.MatlisARTranslate R E f.hom))))
    (hφ_rad : ∀ r ∈ jacobsonRadical
        (ModuleCat.of Λ (TauCeti.ArtinAlgebra.MatlisARTranslate R E f.hom))
        (ModuleCat.of Λ (TauCeti.ArtinAlgebra.MatlisARTranslate R E f.hom)),
      equivLinearMap R E _ φ
        ((ExactStructure.abelian (ModuleCat.{u} Λ)).injectiveStableFunctor.map r) = 0)
    (α : Ext (ModuleCat.of Λ (P₀ ⧸ LinearMap.range f.hom))
      (ModuleCat.of Λ (TauCeti.ArtinAlgebra.MatlisARTranslate R E f.hom)) 1)
    (hα_pair : ∀ h, equivLinearMap R E _ (TauCeti.ArtinAlgebra.matlisARExtEquiv hι f.hom
        (ModuleCat.of Λ (TauCeti.ArtinAlgebra.MatlisARTranslate R E f.hom)) h) α =
      equivLinearMap R E _ φ h) :
    ∃ (g₀ : P₁ ⟶ gradedMatlisARTranslate R E f) (hg₀ : (g₀.hom : P₁ →ₗ[Λ]
        ModuleCat.of Λ (TauCeti.ArtinAlgebra.MatlisARTranslate R E f.hom)) ∈
      LinearMap.ker ((LinearMap.ker f.hom).subtype.lcomp R
        (ModuleCat.of Λ (TauCeti.ArtinAlgebra.MatlisARTranslate R E f.hom)))),
      LinearMap.homCocycleQuotientEquivExt (k := R) f.hom
        (ModuleCat.of Λ (TauCeti.ArtinAlgebra.MatlisARTranslate R E f.hom))
        (Submodule.Quotient.mk ⟨g₀.hom, hg₀⟩) = α := by
  classical
  let X := gradedMatlisARTranslate R E f
  let T : ModuleCat.{u} Λ := ModuleCat.of Λ (TauCeti.ArtinAlgebra.MatlisARTranslate R E f.hom)
  let F := (ExactStructure.abelian (ModuleCat.{u} Λ)).injectiveStableFunctor
  have : Module.Finite Λ X := finite_gradedMatlisARTranslate hι f; have : Module.Finite Λ T := ‹_›
  obtain ⟨q_α, hq_α⟩ := (LinearMap.homCocycleQuotientEquivExt (k := R) f.hom T).surjective α
  obtain ⟨g_coc, rfl⟩ := Submodule.Quotient.mk_surjective _ q_α
  let g₀_gr : P₁ ⟶ X := homPart0 (g_coc.val : P₁ →ₗ[Λ] X)
  obtain ⟨hg₀, hpair0, hpair_ne⟩ := cocyclePairing_eq_homPart0 f T rfl g_coc g₀_gr rfl
  let g₀_coc : LinearMap.ker ((LinearMap.ker f.hom).subtype.lcomp R T) :=
    ⟨(g₀_gr.hom : P₁ →ₗ[Λ] T), hg₀⟩; refine ⟨g₀_gr, hg₀, ?_⟩
  let β := LinearMap.homCocycleQuotientEquivExt (k := R) f.hom T (Submodule.Quotient.mk g₀_coc)
  have := hι.moduleInjective; change β = α
  apply (MatlisDual.bijective_evalₗ hι.length_quotient_linearMap_eq_one
    (isFiniteLength_ext_of_finite f T)).1; ext ψ
  obtain ⟨hbar, rfl⟩ := (TauCeti.ArtinAlgebra.matlisARExtEquiv hι f.hom T).surjective ψ
  obtain ⟨u, rfl⟩ := F.map_surjective hbar; simp only [MatlisDual.evalₗ_apply]
  let E_gr := endGrading X
  have : DirectSum.Decomposition E_gr := (isInternal_endGrading X).chooseDecomposition
  let u_end : Module.End Λ X := u.hom
  let ud_fn (d : ℤ) : Module.End Λ X := (DirectSum.decompose E_gr u_end d : Module.End Λ X)
  let ud_hom (d : ℤ) : T ⟶ T := ModuleCat.ofHom (ud_fn d)
  have hu_eq : u = ∑ d ∈ (DirectSum.decompose E_gr u_end).support, ud_hom d :=
    endGrading_decompose_sum_hom X u
  have hsum_eval (γ : Ext (ModuleCat.of Λ (P₀ ⧸ LinearMap.range f.hom)) T 1) :
      equivLinearMap R E _ (TauCeti.ArtinAlgebra.matlisARExtEquiv hι f.hom T (F.map u)) γ =
      ∑ d ∈ (DirectSum.decompose E_gr u_end).support, equivLinearMap R E _
        (TauCeti.ArtinAlgebra.matlisARExtEquiv hι f.hom T (F.map (ud_hom d))) γ := by
    rw [hu_eq, Functor.map_sum, map_sum, map_sum, LinearMap.sum_apply]
  rw [hsum_eval β, hsum_eval α]; refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hud_mem : ud_fn d ∈ E_gr d := (DirectSum.decompose E_gr u_end d).property
  have hpair_β := matlisARExtEquiv_map_mk_eq_cocyclePairing hι f T (ud_hom d)
    (Submodule.Quotient.mk g₀_coc); by_cases hd0 : d = 0
  · subst hd0; refine hpair_β.trans ((hpair0 (ud_hom 0) hud_mem).trans ?_); rw [← hq_α]
    exact (matlisARExtEquiv_map_mk_eq_cocyclePairing hι f T (ud_hom 0)
      (Submodule.Quotient.mk g_coc)).symm
  · exact (hpair_β.trans (hpair_ne d hd0 (ud_hom d) hud_mem)).trans
      ((hφ_rad (ud_hom d) (mem_jacobsonRadical_of_endGrading_ne_zero X hiX hd0 hud_mem)).symm.trans
        (hα_pair (F.map (ud_hom d))).symm)

/-- Given `hι : IsInjectiveEnvelope ι` and a minimal graded projective presentation `(f, π)` of an
indecomposable non-projective `C`, there exists `0 → gradedMatlisARTranslate R E f → Y → C → 0`
almost split both in `GradedModuleCat 𝒜` and after `toModuleCat` in `ModuleCat Λ`. -/
theorem exists_graded_isAlmostSplit_of_minimalProjectivePresentation {E : Type u} [AddCommGroup E]
    [Module R E] {ι : R ⧸ Ring.jacobson R →ₗ[R] E} (hι : IsInjectiveEnvelope ι)
    {C P₁ P₀ : GradedModuleCat.{u} 𝒜} [Module.Finite Λ C] [Module.Finite Λ P₁] [Module.Finite Λ P₀]
    [Projective P₁] [Projective P₀] (hiC : Indecomposable C) (hpC : ¬ Projective C)
    (f : P₁ ⟶ P₀) (π : P₀ ⟶ C) (hpres : IsMinimalProjectivePresentation f.hom π.hom) :
    ∃ (Y : GradedModuleCat.{u} 𝒜) (_ : Module.Finite Λ Y)
      (i : gradedMatlisARTranslate R E f ⟶ Y) (p : Y ⟶ C) (h : i ≫ p = 0),
      (ShortComplex.mk i p h).IsAlmostSplit ∧
        ((ShortComplex.mk i p h).map toModuleCat).IsAlmostSplit := by
  have : IsArtinianRing Λ := IsArtinianRing.of_finite R Λ
  have : Module.Projective Λ P₁ := (projective_iff_module_projective P₁).1 ‹_›
  have : Module.Projective Λ P₀ := (projective_iff_module_projective P₀).1 ‹_›
  let T : ModuleCat.{u} Λ := ModuleCat.of Λ (TauCeti.ArtinAlgebra.MatlisARTranslate R E f.hom)
  have hfinX := finite_gradedMatlisARTranslate hι f; have hfinT : Module.Finite Λ T := hfinX
  have hiX := indecomposable_gradedMatlisARTranslate hι hiC hpC f π hpres
  have : IsLocalRing (End T) := isLocalRing_end_of_indecomposable (R := R)
    ((indecomposable_iff_toModuleCat (gradedMatlisARTranslate R E f)).1 hiX)
  obtain ⟨φ, hφ_id, hφ_rad⟩ := TauCeti.ArtinAlgebra.exists_matlisARFunctional hι f.hom
    (not_injective_toModuleCat_gradedMatlisARTranslate hι hpC f π hpres)
  obtain ⟨α, ⟨hα_pair, hα_ne, hα_kill⟩, -⟩ :=
    TauCeti.ArtinAlgebra.exists_matlisARExt_of_functional hι f.hom φ hφ_id hφ_rad
  obtain ⟨g₀_gr, hg₀_mem, hβ_eq_α⟩ := ext_eq_of_homogeneousPart_zero hι f hiX φ hφ_rad α hα_pair
  let K : Submodule Λ P₀ := LinearMap.range f.hom; let K_gr : GradedModuleCat.{u} 𝒜 :=
    { carrier := K, grading := P₀.grading.submodule K f.isHomogeneous.isHomogeneous_range
      gradedSMul := ⟨fun {_ _} _ _ ha hx ↦ by
        have := P₀.gradedSMul; rw [InternalGrading.mem_submodule_piece] at hx ⊢
        exact SetLike.GradedSMul.smul_mem ha hx⟩ }
  let ι_K : K_gr ⟶ P₀ := ofHom (M := K_gr) K.subtype
    (P₀.grading.isHomogeneous_subtype K f.isHomogeneous.isHomogeneous_range)
  let S₀_gr : ShortComplex (GradedModuleCat.{u} 𝒜) := ShortComplex.mk ι_K (cokernelπ f)
    (hom_ext (LinearMap.ext fun z ↦ (Submodule.Quotient.mk_eq_zero K).2 z.property))
  have hS₀_gr : S₀_gr.ShortExact :=
    { exact := exact_iff.2 (LinearMap.exact_subtype_mkQ K),
      mono_f := (mono_iff_injective ι_K).2 K.injective_subtype,
      epi_g := (epi_iff_surjective (cokernelπ f)).2 K.mkQ_surjective }
  let g₀_coc : LinearMap.ker ((LinearMap.ker f.hom).subtype.lcomp R T) :=
    ⟨(g₀_gr.hom : P₁ →ₗ[Λ] T), hg₀_mem⟩; let h_im : K →ₗ[Λ] T := rangeHomOfCocycle f T g₀_coc
  let h_gr : K_gr ⟶ gradedMatlisARTranslate R E f := ofHom (M := K_gr) h_im <|
    LinearMap.isHomogeneous_def.2 fun p w hw ↦ by
      rw [add_zero]; obtain ⟨z, hz⟩ := w.property
      have hwP₀ := (P₀.grading.mem_submodule_piece K f.isHomogeneous.isHomogeneous_range).1 hw
      have hw_eq : f.hom.rangeRestrict (DirectSum.decompose P₁.grading.piece z p : P₁) = w :=
        Subtype.ext <| by have hm := f.isHomogeneous.map_decompose p z; rwa [add_zero, hz,
          DirectSum.decompose_of_mem_same P₀.grading.piece hwP₀] at hm
      have happ : (h_im (f.hom.rangeRestrict (DirectSum.decompose P₁.grading.piece z p : P₁)) :
          gradedMatlisARTranslate R E f) =
          g₀_gr.hom (DirectSum.decompose P₁.grading.piece z p : P₁) :=
        rangeHomOfCocycle_apply_rangeRestrict f T g₀_coc _
      rw [← hw_eq]
      exact happ.symm ▸ map_mem g₀_gr (DirectSum.decompose P₁.grading.piece z p).property
  let sq_gr := IsPushout.of_hasPushout S₀_gr.f h_gr
  let S₁_gr := ShortComplex.mk (pushout.inr S₀_gr.f h_gr) (cobaseChangeπ S₀_gr sq_gr)
    (inr_cobaseChangeπ S₀_gr sq_gr)
  have hS₁_mod : (S₁_gr.map toModuleCat).ShortExact :=
    (shortExact_cobaseChange hS₀_gr sq_gr).map_of_exact toModuleCat
  let φ_gr : S₀_gr ⟶ S₁_gr := ⟨h_gr, pushout.inl S₀_gr.f h_gr, 𝟙 S₀_gr.X₃, pushout.condition.symm,
    (inl_cobaseChangeπ S₀_gr sq_gr).trans (Category.comp_id _).symm⟩
  have hext_eq : hS₁_mod.extClass = α :=
    ((Ext.mk₀_id_comp (X := (S₁_gr.map toModuleCat).X₃) hS₁_mod.extClass).symm.trans
      ((K.shortExact_quotientShortComplex).extClass_naturality hS₁_mod
        (toModuleCat.mapShortComplex.map φ_gr)).symm).trans
      ((homCocycleQuotientEquivExt_mk_rangeHomOfCocycle f T g₀_coc).trans hβ_eq_α)
  have hleft₁ : IsLeftAlmostSplit (S₁_gr.map toModuleCat).f :=
    hS₁_mod.isLeftAlmostSplit_f_iff_extClass.2
      ⟨hext_eq ▸ hα_ne, fun N g hg ↦ hext_eq ▸ hα_kill N g hg⟩
  let c_lin : (P₀ ⧸ K) ≃ₗ[Λ] C := hpres.exact.linearEquivOfSurjective hpres.surjective
  have hc_hom : LinearMap.IsHomogeneous c_lin.toLinearMap (cokernelObj f).grading.piece
      C.grading.piece 0 := LinearMap.isHomogeneous_def.2 fun _ _ hy ↦ by
    rw [add_zero]; obtain ⟨x, hx, rfl⟩ := (mem_cokernelGrading_piece_iff f).1 hy; exact map_mem π hx
  have : IsIso (ofHom (M := cokernelObj f) c_lin.toLinearMap hc_hom : cokernelObj f ⟶ C) :=
    (isIso_iff_bijective _).2 c_lin.bijective
  let c_gr : cokernelObj f ≅ C := asIso (ofHom (M := cokernelObj f) c_lin.toLinearMap hc_hom)
  let p_gr : pushout S₀_gr.f h_gr ⟶ C := cobaseChangeπ S₀_gr sq_gr ≫ c_gr.hom
  have hp_zero : pushout.inr S₀_gr.f h_gr ≫ p_gr = 0 := by
    dsimp only [p_gr]; rw [← Category.assoc, S₁_gr.zero]; exact zero_comp
  let S_gr := ShortComplex.mk (pushout.inr S₀_gr.f h_gr) p_gr hp_zero
  have hS_mod : (S_gr.map toModuleCat).ShortExact := ShortComplex.shortExact_of_iso
    (toModuleCat.mapShortComplex.mapIso (ShortComplex.isoMk (S₁ := S₁_gr) (S₂ := S_gr)
      (Iso.refl _) (Iso.refl _) c_gr (by simp [S₁_gr, S_gr]) (by simp [S₁_gr, S_gr, p_gr]))) hS₁_mod
  have : IsLocalRing (End (toModuleCat.obj C)) :=
    isLocalRing_end_of_indecomposable (R := R) ((indecomposable_iff_toModuleCat C).1 hiC)
  have : IsLocalRing (End (S_gr.map toModuleCat).X₃) := ‹IsLocalRing (End (toModuleCat.obj C))›
  have hAS_mod : (S_gr.map toModuleCat).IsAlmostSplit :=
    hS_mod.isAlmostSplit_iff_isLeftAlmostSplit.2 hleft₁
  have : Module.Finite Λ (S_gr.map toModuleCat).X₁ := hfinX
  have : Module.Finite Λ (S_gr.map toModuleCat).X₃ := ‹Module.Finite Λ C›
  have hfinY : Module.Finite Λ (pushout S₀_gr.f h_gr : GradedModuleCat.{u} 𝒜) :=
    Module.Finite.of_exact (f := (S_gr.map toModuleCat).f.hom) (g := (S_gr.map toModuleCat).g.hom)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hS_mod.exact)
      hS_mod.moduleCat_surjective_g
  exact ⟨pushout S₀_gr.f h_gr, hfinY, pushout.inr S₀_gr.f h_gr, p_gr, hp_zero,
    isAlmostSplit_of_map_toModuleCat hAS_mod, hAS_mod⟩

include R in
/-- **Existence of graded almost-split sequences ending at indecomposable non-projectives.** -/
theorem exists_graded_isAlmostSplit_of_not_projective (C : GradedModuleCat.{u} 𝒜)
    [Module.Finite Λ C] (hiC : Indecomposable C) (hpC : ¬ Projective (toModuleCat.obj C)) :
    ∃ (X Y : GradedModuleCat.{u} 𝒜) (_ : Module.Finite Λ X) (_ : Module.Finite Λ Y)
      (i : X ⟶ Y) (p : Y ⟶ C) (h : i ≫ p = 0), Indecomposable X ∧
      (ShortComplex.mk i p h).IsAlmostSplit ∧
        ((ShortComplex.mk i p h).map toModuleCat).IsAlmostSplit := by
  obtain ⟨E, _, _, ι, hι, -⟩ := exists_isInjectiveEnvelope_quotient_jacobson R
  obtain ⟨P₁, P₀, f, π, _, _, _, _, hpres⟩ := exists_graded_minimalProjectivePresentation C
  have hpC' : ¬ Projective C := mt (projective_toModuleCat_obj_iff C).2 hpC
  obtain ⟨Y, hfinY, i, p, h, hAS_gr, hAS_mod⟩ :=
    exists_graded_isAlmostSplit_of_minimalProjectivePresentation hι hiC hpC' f π hpres
  exact ⟨gradedMatlisARTranslate R E f, Y, finite_gradedMatlisARTranslate hι f, hfinY,
    i, p, h, indecomposable_gradedMatlisARTranslate hι hiC hpC' f π hpres, hAS_gr, hAS_mod⟩

include R in
/-- Over a `ℤ`-graded Artin `R`-algebra `Λ`, `(S.map toModuleCat).IsAlmostSplit ↔ S.IsAlmostSplit`
whenever `S.X₃` is `Λ`-finite. -/
theorem isAlmostSplit_map_toModuleCat_iff (S : ShortComplex (GradedModuleCat.{u} 𝒜))
    [Module.Finite Λ S.X₃] : (S.map toModuleCat).IsAlmostSplit ↔ S.IsAlmostSplit := by
  refine ⟨isAlmostSplit_of_map_toModuleCat, fun hS ↦ ?_⟩
  obtain ⟨_, _, _, _, i, p, h, -, hAS_gr, hAS_mod⟩ :=
    exists_graded_isAlmostSplit_of_not_projective (R := R) S.X₃
      hS.isRightAlmostSplit_g.indecomposable
      ((projective_toModuleCat_obj_iff S.X₃).not.2 hS.not_projective_X₃)
  obtain ⟨e⟩ := hAS_gr.nonempty_iso hS (Iso.refl S.X₃)
  exact ShortComplex.isAlmostSplit_of_iso (toModuleCat.mapShortComplex.mapIso e) hAS_mod

omit [IsArtinianRing R] [Module.Finite R Λ] [GradedAlgebra 𝒜] in
private noncomputable def matlisDualOpTowerEquiv {A : Type u} [Ring A] [Algebra R A]
    (E : Type u) [AddCommGroup E] [Module R E] (N : Type u) [AddCommGroup N] [Module Aᵐᵒᵖ N]
    [Module R N] [IsScalarTower R Aᵐᵒᵖ N] :
    ModuleCat.matlisDualOpObj R E (ModuleCat.of Aᵐᵒᵖ N) ≃ₗ[A] MatlisDual R E N :=
  (ModuleCat.matlisDualOpObjEquiv R E (ModuleCat.of Aᵐᵒᵖ N)).trans
    (@MatlisDual.congrOp R _ E _ _ A _ _ N _ _ _ _ (ModuleCat.of Aᵐᵒᵖ N) _
      (ModuleCat.moduleOfAlgebra R (ModuleCat.of Aᵐᵒᵖ N)) _
      (ModuleCat.isScalarTower_moduleOfAlgebra R (ModuleCat.of Aᵐᵒᵖ N)) (LinearEquiv.refl Aᵐᵒᵖ N))

omit [IsArtinianRing R] [Module.Finite R Λ] [GradedAlgebra 𝒜] in
private theorem matlisDualOpTowerEquiv_map {A : Type u} [Ring A] [Algebra R A]
    (E : Type u) [AddCommGroup E] [Module R E] {N₁ N₂ : Type u} [AddCommGroup N₁] [Module Aᵐᵒᵖ N₁]
    [Module R N₁] [IsScalarTower R Aᵐᵒᵖ N₁] [AddCommGroup N₂] [Module Aᵐᵒᵖ N₂]
    [Module R N₂] [IsScalarTower R Aᵐᵒᵖ N₂] (g : N₁ →ₗ[Aᵐᵒᵖ] N₂)
    (φ : ModuleCat.matlisDualOpObj R E (ModuleCat.of Aᵐᵒᵖ N₂)) :
    matlisDualOpTowerEquiv E N₁ (ModuleCat.matlisDualOpMap R E (ModuleCat.ofHom g :
        ModuleCat.of Aᵐᵒᵖ N₁ ⟶ ModuleCat.of Aᵐᵒᵖ N₂) φ) =
      MatlisDual.mapOp g (matlisDualOpTowerEquiv E N₂ φ) := by
  ext w; dsimp only [matlisDualOpTowerEquiv, LinearEquiv.trans_apply]
  rw [@MatlisDual.congrOp_apply R _ E _ _ A _ _ N₁ _ _ _ _ (ModuleCat.of Aᵐᵒᵖ N₁) _
      (ModuleCat.moduleOfAlgebra R (ModuleCat.of Aᵐᵒᵖ N₁)) _
      (ModuleCat.isScalarTower_moduleOfAlgebra R (ModuleCat.of Aᵐᵒᵖ N₁)), MatlisDual.mapOp_apply,
    @MatlisDual.congrOp_apply R _ E _ _ A _ _ N₂ _ _ _ _ (ModuleCat.of Aᵐᵒᵖ N₂) _
      (ModuleCat.moduleOfAlgebra R (ModuleCat.of Aᵐᵒᵖ N₂)) _
      (ModuleCat.isScalarTower_moduleOfAlgebra R (ModuleCat.of Aᵐᵒᵖ N₂))]
  exact ModuleCat.matlisDualOpObjEquiv_map_apply R E
    (ModuleCat.ofHom g : ModuleCat.of Aᵐᵒᵖ N₁ ⟶ ModuleCat.of Aᵐᵒᵖ N₂) φ w

include R in
/-- **Existence of graded almost-split sequences starting at indecomposable non-injectives.** -/
theorem exists_graded_isAlmostSplit_starting_at_of_not_injective (X : GradedModuleCat.{u} 𝒜)
    [Module.Finite Λ X] (hiX : Indecomposable X) (hinjX : ¬ Injective X) :
    ∃ (Y Z : GradedModuleCat.{u} 𝒜) (_ : Module.Finite Λ Y) (_ : Module.Finite Λ Z)
      (i : X ⟶ Y) (p : Y ⟶ Z) (h : i ≫ p = 0), Indecomposable Z ∧
      (ShortComplex.mk i p h).IsAlmostSplit ∧
        ((ShortComplex.mk i p h).map toModuleCat).IsAlmostSplit := by
  classical have : IsArtinianRing Λ := IsArtinianRing.of_finite R Λ
  have : Module.Finite R Λᵐᵒᵖ := Module.Finite.equiv (opLinearEquiv R : Λ ≃ₗ[R] Λᵐᵒᵖ)
  have : IsArtinianRing Λᵐᵒᵖ := IsArtinianRing.of_finite R Λᵐᵒᵖ
  obtain ⟨E, _, _, ι, hι, -⟩ := exists_isInjectiveEnvelope_quotient_jacobson R
  let 𝒜op : ℤ → Submodule R Λᵐᵒᵖ := (InternalGrading.ofDecomposition 𝒜).opposite.piece
  have : SetLike.GradedMonoid (InternalGrading.ofDecomposition 𝒜).piece :=
    { one_mem := by rw [InternalGrading.ofDecomposition_piece]; exact SetLike.GradedOne.one_mem
      mul_mem := fun {_ _ _ _} hx hy ↦ by
        rw [InternalGrading.ofDecomposition_piece] at hx hy ⊢
        exact SetLike.GradedMul.mul_mem hx hy }
  have : GradedAlgebra 𝒜op :=
    InternalGrading.oppositeGradedAlgebra (InternalGrading.ofDecomposition 𝒜)
  let dualLeft (M : GradedModuleCat.{u} 𝒜) [Module.Finite Λ M] : GradedModuleCat.{u} 𝒜op :=
    { carrier := MatlisDual R E M
      grading := matlisDualGrading E M.grading (finite_piece_ne_bot_of_finite M)
      gradedSMul := inferInstanceAs (SetLike.GradedSMul 𝒜op (matlisDualPiece E M.grading)) }
  let dualRight (N : GradedModuleCat.{u} 𝒜op) [Module.Finite Λᵐᵒᵖ N] : GradedModuleCat.{u} 𝒜 :=
    { carrier := MatlisDual R E N
      grading := matlisDualGrading E N.grading (finite_piece_ne_bot_of_finite N)
      gradedSMul := inferInstanceAs (SetLike.GradedSMul 𝒜 (matlisDualPiece E N.grading)) }
  let DX : GradedModuleCat.{u} 𝒜op := dualLeft X
  have hfinDX : Module.Finite Λᵐᵒᵖ DX := hι.finite_op_matlisDual (A := Λ) (N := X)
  have : IsLocalRing (Module.End Λ X) := isLocalRing_moduleEnd_of_indecomposable X hiX
  have hFG_DX : Indecomposable ((hι.fgModuleCatMatlisDuality (A := Λ)).functor.obj
      (Opposite.op (FGModuleCat.of Λ X))) := Functor.indecomposable_obj_of_map_bijective _
    (indecomposable_of_injective_of_isLocalRing (R := Module.End Λ X) (fun e ↦ e.unop.hom.hom)
      (fun _ _ h ↦ Quiver.Hom.unop_inj (FGModuleCat.hom_ext h)) rfl rfl (fun _ ↦ rfl))
    ((hι.fgModuleCatMatlisDuality (A := Λ)).fullyFaithfulFunctor.map_bijective _ _)
  have hiDX : Indecomposable DX := (indecomposable_iff_toModuleCat DX).2 <|
    ((ObjectProperty.ι (ModuleCat.isFG Λᵐᵒᵖ)).indecomposable_obj_of_map_bijective hFG_DX
      ((ObjectProperty.fullyFaithfulι _).map_bijective _ _)).of_iso
      (((ModuleCat.matlisDualObjEquiv R E (ModuleCat.of Λ X)).trans
        (@MatlisDual.congr R _ E _ _ Λ _ _ X _ _ _ _ (ModuleCat.of Λ X) _
          (ModuleCat.moduleOfAlgebra R (ModuleCat.of Λ X)) _
          (ModuleCat.isScalarTower_moduleOfAlgebra R (ModuleCat.of Λ X))
          (LinearEquiv.refl Λ X))).toModuleIso)
  have hpDX : ¬ Projective (toModuleCat.obj DX) := fun hp ↦ hinjX <|
    (injective_iff_module_injective X).2 <|
      (hι.moduleProjective_op_matlisDual_iff_injective (A := Λ) (N := X)).1
        ((IsProjective.iff_projective (R := Λᵐᵒᵖ) (toModuleCat.obj DX)).2 hp)
  obtain ⟨U, V, hfinU, hfinV, i_op, p_op, h_op, -, _, hAS_op_mod⟩ :=
    exists_graded_isAlmostSplit_of_not_projective (R := R) (𝒜 := 𝒜op) DX hiDX hpDX
  let Y : GradedModuleCat.{u} 𝒜 := dualRight V; let Z : GradedModuleCat.{u} 𝒜 := dualRight U
  have hfinY : Module.Finite Λ Y := hι.finite_matlisDual_of_finite_op (A := Λ) (N := V)
  have hfinZ : Module.Finite Λ Z := hι.finite_matlisDual_of_finite_op (A := Λ) (N := U)
  let mapDual {N₁ N₂ : GradedModuleCat.{u} 𝒜op} [Module.Finite Λᵐᵒᵖ N₁] [Module.Finite Λᵐᵒᵖ N₂]
      (g : N₁ ⟶ N₂) : dualRight N₂ ⟶ dualRight N₁ :=
    ofHom (M := dualRight N₂) (N := dualRight N₁) (MatlisDual.mapOp (A := Λ) g.hom) <|
      LinearMap.isHomogeneous_def.2 fun p φ hφ ↦ by
        rw [add_zero]; change MatlisDual.mapOp g.hom φ ∈ _
        rw [matlisDualGrading_piece, mem_matlisDualPiece_iff] at hφ ⊢
        intro q x hx hq; rw [MatlisDual.mapOp_apply]; exact hφ q (g.hom x) (map_mem g hx) hq
  have := hι.moduleInjective
  let ev_gr_lin : X ≃ₗ[Λ] dualRight DX := MatlisDual.evalEquiv hι.length_quotient_linearMap_eq_one
    (isFiniteLength_of_finite_trans R Λ X)
  have hev_hom : LinearMap.IsHomogeneous ev_gr_lin.toLinearMap X.grading.piece
      (dualRight DX).grading.piece 0 := LinearMap.isHomogeneous_def.2 fun p x hx ↦ by
    rw [add_zero, matlisDualGrading_piece, mem_matlisDualPiece_iff]; intro q ψ hψ hq
    exact (MatlisDual.evalEquiv_apply (A := Λ) hι.length_quotient_linearMap_eq_one
      (isFiniteLength_of_finite_trans R Λ X) x ψ).trans
      (matlisDualPiece_apply_eq_zero_of_add_ne_zero E hψ hx (by omega))
  let ev_iso : X ≅ dualRight DX := isoMk ev_gr_lin fun p x ↦
    ⟨fun hx ↦ by simpa only [add_zero, LinearEquiv.coe_toLinearMap] using hev_hom.map_mem hx,
      fun hx ↦ by
        simpa only [add_zero, LinearEquiv.coe_toLinearMap, ev_gr_lin.symm_apply_apply] using
          hev_hom.linearEquiv_symm.map_mem hx⟩
  let i_gr : X ⟶ Y := ev_iso.hom ≫ mapDual p_op; let p_gr : Y ⟶ Z := mapDual i_op
  have hp_zero : i_gr ≫ p_gr = 0 := hom_ext <| LinearMap.ext fun x ↦ by
    change MatlisDual.mapOp i_op.hom (MatlisDual.mapOp p_op.hom (ev_gr_lin x)) = 0; ext w
    rw [MatlisDual.mapOp_apply, MatlisDual.mapOp_apply, MatlisDual.evalEquiv_apply (A := Λ),
      ← LinearMap.comp_apply, ← hom_comp, h_op, hom_zero, LinearMap.zero_apply, map_zero,
      map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  let S_gr := ShortComplex.mk i_gr p_gr hp_zero
  let S_fg_op : ShortComplex (FGModuleCat.{u} Λᵐᵒᵖ) := ShortComplex.mk
    (ObjectProperty.homMk (toModuleCat.map i_op) : FGModuleCat.of Λᵐᵒᵖ U ⟶ FGModuleCat.of Λᵐᵒᵖ V)
    (ObjectProperty.homMk (toModuleCat.map p_op) : FGModuleCat.of Λᵐᵒᵖ V ⟶ FGModuleCat.of Λᵐᵒᵖ DX)
    (ObjectProperty.hom_ext _ (congrArg toModuleCat.map h_op))
  let F_dual := (hι.fgModuleCatMatlisDuality (A := Λ)).inverse.leftOp
  let S_fg : ShortComplex (FGModuleCat.{u} Λ) := ShortComplex.mk
    (ObjectProperty.homMk (toModuleCat.map i_gr) : FGModuleCat.of Λ X ⟶ FGModuleCat.of Λ Y)
    (ObjectProperty.homMk (toModuleCat.map p_gr) : FGModuleCat.of Λ Y ⟶ FGModuleCat.of Λ Z)
    (ObjectProperty.hom_ext _ (congrArg toModuleCat.map hp_zero))
  let e_fg : S_fg_op.op.map F_dual ≅ S_fg := ShortComplex.isoMk
    (ObjectProperty.isoMk _
      ((matlisDualOpTowerEquiv E DX).toModuleIso ≪≫ (toModuleCat.mapIso ev_iso).symm))
    (ObjectProperty.isoMk _ (matlisDualOpTowerEquiv E V).toModuleIso)
    (ObjectProperty.isoMk _ (matlisDualOpTowerEquiv E U).toModuleIso)
    (FGModuleCat.hom_ext (LinearMap.ext fun φ ↦ by
      change MatlisDual.mapOp p_op.hom
          (ev_gr_lin (ev_gr_lin.symm (matlisDualOpTowerEquiv E DX φ))) =
        matlisDualOpTowerEquiv E V (ModuleCat.matlisDualOpMap R E (toModuleCat.map p_op) φ)
      rw [ev_gr_lin.apply_symm_apply]; exact (matlisDualOpTowerEquiv_map E p_op.hom φ).symm))
    (FGModuleCat.hom_ext (LinearMap.ext fun φ ↦ (matlisDualOpTowerEquiv_map E i_op.hom φ).symm))
  have hS_fg_AS : S_fg.IsAlmostSplit := ShortComplex.isAlmostSplit_of_iso e_fg
    ((ShortComplex.isAlmostSplit_map_iff S_fg_op.op F_dual).2
      (isAlmostSplit_fgModuleCat hAS_op_mod).op)
  have hiZ : Indecomposable Z := (indecomposable_iff_toModuleCat Z).2 <|
    (ObjectProperty.ι (ModuleCat.isFG Λ)).indecomposable_obj_of_map_bijective
      hS_fg_AS.isRightAlmostSplit_g.indecomposable
      ((ObjectProperty.fullyFaithfulι _).map_bijective _ _)
  have hpZ : ¬ Projective (toModuleCat.obj Z) := fun hp ↦ by
    have : Module.Projective Λ Z := (IsProjective.iff_projective (R := Λ) (toModuleCat.obj Z)).2 hp
    refine hS_fg_AS.not_projective_X₃ ⟨fun u g hg ↦ ?_⟩
    have : Epi ((forget₂ (FGModuleCat.{u} Λ) (ModuleCat.{u} Λ)).map g) :=
      (forget₂ (FGModuleCat.{u} Λ) (ModuleCat.{u} Λ)).map_epi g
    obtain ⟨s, hs⟩ := Module.projective_lifting_property g.hom.hom u.hom.hom
      ((ModuleCat.epi_iff_surjective g.hom).1 this)
    exact ⟨ObjectProperty.homMk (ModuleCat.ofHom s), FGModuleCat.hom_ext hs⟩
  obtain ⟨X', Y', _, hfinY', i', p', h', -, _, hAS'_mod⟩ :=
    exists_graded_isAlmostSplit_of_not_projective (R := R) Z hiZ hpZ
  let S'_fg : ShortComplex (FGModuleCat.{u} Λ) := ShortComplex.mk
    (ObjectProperty.homMk (toModuleCat.map i') : FGModuleCat.of Λ X' ⟶ FGModuleCat.of Λ Y')
    (ObjectProperty.homMk (toModuleCat.map p') : FGModuleCat.of Λ Y' ⟶ FGModuleCat.of Λ Z)
    (ObjectProperty.hom_ext _ (congrArg toModuleCat.map h'))
  obtain ⟨e_uniq⟩ := (isAlmostSplit_fgModuleCat hAS'_mod : S'_fg.IsAlmostSplit).nonempty_iso
    hS_fg_AS (Iso.refl (FGModuleCat.of Λ Z))
  have hS_mod_AS : (S_gr.map toModuleCat).IsAlmostSplit := ShortComplex.isAlmostSplit_of_iso
    ((ObjectProperty.ι (ModuleCat.isFG Λ)).mapShortComplex.mapIso e_uniq) hAS'_mod
  exact ⟨Y, Z, hfinY, hfinZ, i_gr, p_gr, hp_zero, hiZ,
    isAlmostSplit_of_map_toModuleCat hS_mod_AS, hS_mod_AS⟩

end GradedAlmostSplit

section GradedRightAlmostSplit
variable {R : Type u} [CommRing R] [IsArtinianRing R]
  {Λ : Type u} [Ring Λ] [Algebra R Λ] [Module.Finite R Λ] {𝒜 : ℤ → Submodule R Λ} [GradedAlgebra 𝒜]

include R in
/-- For a `Λ`-finite indecomposable projective `P`, `toModuleCat.map (radGradedIncl P)` is right
almost split in `ModuleCat Λ`. -/
theorem isRightAlmostSplit_toModuleCat_radGradedIncl (P : GradedModuleCat.{u} 𝒜)
    [Module.Finite Λ P] [Projective P] (hiP : Indecomposable P) :
    IsRightAlmostSplit (toModuleCat.map (radGradedIncl P)) := by
  have : Module.Projective Λ P := (projective_iff_module_projective P).1 ‹_›
  have : IsLocalRing (Module.End Λ P) := isLocalRing_moduleEnd_of_indecomposable P hiP
  have : Nontrivial P := nontrivial_of_nontrivial_end (R := Λ) (M := P)
  refine isRightAlmostSplit_iff.2 ⟨fun _ ↦ (Module.jacobson_lt_top Λ P).ne
      (Submodule.eq_top_iff'.2 fun x ↦ ?_), fun W g hg ↦ ?_⟩
  · let sx : Module.jacobson Λ P := (section_ (toModuleCat.map (radGradedIncl P))).hom x
    have h1 : (sx : P) = x := by
      have h0 := congrArg (fun φ : toModuleCat.obj P ⟶ toModuleCat.obj P ↦ φ.hom x)
        (IsSplitEpi.id (toModuleCat.map (radGradedIncl P)))
      rw [ModuleCat.hom_comp, ModuleCat.hom_id, toModuleCat_map_radGradedIncl_hom] at h0; exact h0
    exact h1 ▸ sx.property
  · have hrange : LinearMap.range g.hom ≠ ⊤ := fun htop ↦ hg <| by
      have : Projective (toModuleCat.obj P) := (projective_toModuleCat_obj_iff P).2 ‹_›
      have : Epi g := (ModuleCat.epi_iff_surjective g).2 (LinearMap.range_eq_top.1 htop)
      exact .mk' ⟨Projective.factorThru (𝟙 (toModuleCat.obj P)) g,
        Projective.factorThru_comp (𝟙 (toModuleCat.obj P)) g⟩
    have hle := Module.Projective.le_jacobson_of_isLocalRing_end (R := Λ) (P := P) hrange
    refine ⟨ModuleCat.ofHom (g.hom.codRestrict (Module.jacobson Λ P) fun x ↦ hle ⟨x, rfl⟩),
      ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)⟩
    change ((toModuleCat.map (radGradedIncl P)).hom ((g.hom.codRestrict _ _) x) : P) = g.hom x
    rw [toModuleCat_map_radGradedIncl_hom]; rfl

include R in
/-- For a `Λ`-finite indecomposable projective `P`, `radGradedIncl P` is right almost split. -/
theorem isRightAlmostSplit_radGradedIncl (P : GradedModuleCat.{u} 𝒜) [Module.Finite Λ P]
    [Projective P] (hiP : Indecomposable P) : IsRightAlmostSplit (radGradedIncl P) :=
  isRightAlmostSplit_of_toModuleCat (isRightAlmostSplit_toModuleCat_radGradedIncl (R := R) P hiP)

include R in
/-- **Existence of graded right almost split maps lifting ungraded right almost split maps.** -/
theorem exists_graded_isRightAlmostSplit_toModuleCat (C : GradedModuleCat.{u} 𝒜)
    [Module.Finite Λ C] (hiC : Indecomposable C) :
    ∃ (Y' : GradedModuleCat.{u} 𝒜) (hY' : Module.Finite Λ Y') (ϑ' : Y' ⟶ C),
      IsRightAlmostSplit ϑ' ∧ IsRightAlmostSplit (ObjectProperty.homMk ϑ' :
        (⟨Y', gradedFiniteModules_iff.2 hY'⟩ : (gradedFiniteModules 𝒜).FullSubcategory) ⟶
          ⟨C, gradedFiniteModules_iff.2 ‹Module.Finite Λ C›⟩) ∧
        IsRightAlmostSplit (toModuleCat.map ϑ') ∧
        IsRightAlmostSplit (ObjectProperty.homMk (toModuleCat.map ϑ') :
          FGModuleCat.of Λ Y' ⟶ FGModuleCat.of Λ C) := by
  suffices ∃ (Y' : GradedModuleCat.{u} 𝒜) (_ : Module.Finite Λ Y') (ϑ' : Y' ⟶ C),
      IsRightAlmostSplit (toModuleCat.map ϑ') by
    obtain ⟨Y', hfinY', ϑ', hmod⟩ := this; have hgr := isRightAlmostSplit_of_toModuleCat hmod
    exact ⟨Y', hfinY', ϑ', hgr, isRightAlmostSplit_fullSubcategory (gradedFiniteModules 𝒜) hgr,
      hmod, isRightAlmostSplit_fullSubcategory (ModuleCat.isFG Λ) hmod⟩
  by_cases hpC : Projective (toModuleCat.obj C)
  · have : Projective C := (projective_toModuleCat_obj_iff C).1 hpC
    exact ⟨radGradedObj C, inferInstance, radGradedIncl C,
      isRightAlmostSplit_toModuleCat_radGradedIncl (R := R) C hiC⟩
  · obtain ⟨_, Y, _, hfinY, _, p, _, -, -, hAS_mod⟩ :=
      exists_graded_isAlmostSplit_of_not_projective (R := R) C hiC hpC
    exact ⟨Y, hfinY, p, hAS_mod.isRightAlmostSplit_g⟩

end GradedRightAlmostSplit

section Witnesses

/-- Concrete `[Nontrivial]` witness over `ZMod 4` with trivial `ℤ`-grading: `regular` is
indecomposable projective (admitting `radGradedIncl` as right almost split map while ending no
almost-split sequence), and `cokernelObj (2 • 𝟙 regular)` is `[Nontrivial]`, indecomposable, and
non-projective, ending a graded almost-split sequence. -/
private theorem zmodFour_trivialGrading_almostSplit_witness :
    let 𝒜 := TauCeti.trivialGrading (ZMod 4) (ZMod 4)
    let P : GradedModuleCat.{0} 𝒜 := regular (𝒜 := 𝒜)
    let C : GradedModuleCat.{0} 𝒜 := cokernelObj ((2 : ℕ) • 𝟙 P)
    Nontrivial P ∧ Indecomposable P ∧ Projective P ∧ IsRightAlmostSplit (radGradedIncl P) ∧
      (∀ S : ShortComplex (GradedModuleCat.{0} 𝒜), S.X₃ = P → ¬ S.IsAlmostSplit) ∧
      Nontrivial C ∧ Indecomposable C ∧ ¬ Projective C ∧
      ∃ (X Y : GradedModuleCat.{0} 𝒜) (_ : Module.Finite (ZMod 4) (toModuleCat.obj X))
        (_ : Module.Finite (ZMod 4) (toModuleCat.obj Y)) (i : X ⟶ Y) (p : Y ⟶ C) (h : i ≫ p = 0),
        (ShortComplex.mk i p h).IsAlmostSplit ∧
          ((ShortComplex.mk i p h).map toModuleCat).IsAlmostSplit := by
  intro 𝒜 P C; have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsLocalRing (ZMod 4) := inferInstanceAs (IsLocalRing (ZMod (2 ^ 2)))
  have : IsLocalRing (ZMod 4)ᵐᵒᵖ := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦
    (IsLocalRing.isUnit_or_isUnit_one_sub_self a.unop).imp (fun h ↦ by simpa using h.op) fun h ↦ by
      rw [← MulOpposite.op_unop a, ← MulOpposite.op_one, ← MulOpposite.op_sub]; exact h.op
  have : IsLocalRing (Module.End (ZMod 4) (toModuleCat.obj P)) :=
    (RingEquiv.moduleEndSelf (R := ZMod 4)).isLocalRing
  have : IsLocalRing (End (toModuleCat.obj P)) :=
    (ModuleCat.endRingEquiv (toModuleCat.obj P)).symm.isLocalRing
  have hiP := (indecomposable_iff_toModuleCat P).2 indecomposable_of_isLocalRing_end
  have hpP : Projective P := projective_of_module_projective P
  have : Module.Finite (ZMod 4) C :=
    Module.Finite.of_surjective (cokernelπ ((2 : ℕ) • 𝟙 P)).hom (Submodule.mkQ_surjective _)
  have hC_nontriv : Nontrivial C := ⟨⟨Submodule.Quotient.mk 1, 0, fun h ↦ by
    obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
    change (2 : ℕ) • z = 1 at hz; revert z; decide⟩⟩
  have : Nontrivial (toModuleCat.obj C) := hC_nontriv
  have : Nontrivial (Module.End (ZMod 4) (toModuleCat.obj C)) := inferInstance
  have hsurjEnd : Function.Surjective (algebraMap (ZMod 4) (Module.End (ZMod 4) C)) := fun f ↦
    ⟨Quotient.out (f (Submodule.Quotient.mk 1)), DFunLike.ext _ _ fun c ↦ by
      induction c using Submodule.Quotient.induction_on with | _ r =>
      rw [Module.algebraMap_end_apply]
      have hmk : (Submodule.Quotient.mk (Quotient.out (f (Submodule.Quotient.mk 1))) : C) =
          f (Submodule.Quotient.mk 1) := Quotient.out_eq _
      have hsmul : (Quotient.out (f (Submodule.Quotient.mk 1)) : ZMod 4) •
          (Submodule.Quotient.mk r : C) =
          r • (Submodule.Quotient.mk (Quotient.out (f (Submodule.Quotient.mk 1))) : C) := by
        change Submodule.Quotient.mk (_ • r) = Submodule.Quotient.mk (r • _)
        rw [smul_eq_mul, smul_eq_mul, mul_comm]
      rw [hsmul, hmk, ← f.map_smul]; congr 1
      change Submodule.Quotient.mk (r • 1) = Submodule.Quotient.mk r; rw [smul_eq_mul, mul_one]⟩
  have : IsLocalRing (Module.End (ZMod 4) (toModuleCat.obj C)) :=
    IsLocalRing.of_surjective' _ hsurjEnd
  have : IsLocalRing (End (toModuleCat.obj C)) :=
    (ModuleCat.endRingEquiv (toModuleCat.obj C)).symm.isLocalRing
  have hiC := (indecomposable_iff_toModuleCat C).2 indecomposable_of_isLocalRing_end
  have hpC : ¬ Projective C := fun hp ↦ by
    let π_q : P ⟶ C := cokernelπ ((2 : ℕ) • 𝟙 P)
    have : Epi π_q := (epi_iff_surjective π_q).2 (Submodule.mkQ_surjective _)
    let y : ZMod 4 := (Projective.factorThru (𝟙 C) π_q).hom (Submodule.Quotient.mk 1)
    have h2mk : (2 : ZMod 4) • (Submodule.Quotient.mk (1 : ZMod 4) : C) = 0 := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
      exact ⟨1, by change (2 : ℕ) • (1 : ZMod 4) = 2; decide⟩
    have h2y : (2 : ZMod 4) • y = 0 := by dsimp only [y]; rw [← map_smul, h2mk, map_zero]
    obtain ⟨w, hw⟩ := (Submodule.Quotient.eq _).1 (congrArg
      (fun g : C ⟶ C ↦ g.hom (Submodule.Quotient.mk 1)) (Projective.factorThru_comp (𝟙 C) π_q) :
      Submodule.Quotient.mk y = (Submodule.Quotient.mk (1 : ZMod 4) : C))
    change (2 : ℕ) • w = y - 1 at hw
    exact (by decide : ∀ y' w' : ZMod 4, (2 : ZMod 4) • y' = 0 → (2 : ℕ) • w' = y' - 1 → False)
      y w h2y hw
  obtain ⟨X, Y, hfinX, hfinY, i, p, h, -, hAS_gr, hAS_mod⟩ :=
    exists_graded_isAlmostSplit_of_not_projective (R := ZMod 4) C hiC
      (mt (projective_toModuleCat_obj_iff C).1 hpC)
  exact ⟨inferInstanceAs (Nontrivial (ZMod 4)), hiP, hpP,
    isRightAlmostSplit_radGradedIncl (R := ZMod 4) P hiP,
    fun S hSP hAS ↦ hAS.not_projective_X₃ (hSP ▸ hpP),
    hC_nontriv, hiC, hpC, X, Y, hfinX, hfinY, i, p, h, hAS_gr, hAS_mod⟩

end Witnesses
end PaperLib.GradedModuleCat
