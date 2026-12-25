module

public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.Analysis.OperatorSpace.KadisonSchwarz

import PaperLib.Analysis.OperatorSpace.CompletelyPositive
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order

/-!
# Contractive Completely Positive Maps and Nuclear $C^*$-Algebras via CPAP

This module formalizes contractive completely positive (*c.c.p.*) maps between non-unital
$C^*$-algebras, nuclearity via the completely positive approximation property (`CPAP`), permanence
of nuclearity under $\mathrm{M}_n(\mathbb{C})$, $\mathbb{C}$, $*$-isomorphisms, binary products,
approximate and exact c.c.p. retracts, conditional expectations, projection corners $p A p$, and
norm-dense directed unions, together with a concrete non-contractive completely positive witness
on $\mathbb{C}$.

## Main declarations
- `PaperLib.Analysis.OperatorAlgebraClassification.id`,
  `PaperLib.Analysis.OperatorAlgebraClassification.comp`,
  `CompletelyPositiveMap.ofNonUnitalStarAlgHom`,
  `PaperLib.Analysis.OperatorAlgebraClassification.conj`,
  `CompletelyPositiveMap.prod`, `CompletelyPositiveMap.prodMap`,
  `CompletelyPositiveMap.IsContractive`, `CompletelyPositiveMap.isContractive_iff_norm_map_one_le`,
  `CompletelyPositiveMap.isContractive_iff_map_one_le_one`,
  `CompletelyPositiveMap.isContractive_toCompletelyPositiveMap`
- `CStarMatrix.blockDiagStarAlgHom`, `CStarMatrix.compressLeftCP`, `CStarMatrix.compressRightCP`
- `CStarAlgebra.IsNuclearCStarAlgebra`, `CStarAlgebra.instIsNuclearCStarAlgebraCStarMatrix`,
  `CStarAlgebra.instIsNuclearCStarAlgebraComplex`, `StarAlgEquiv.isNuclearCStarAlgebra_iff`,
  `CStarAlgebra.instIsNuclearCStarAlgebraProd`,
  `CStarAlgebra.IsNuclearCStarAlgebra.of_approx_ccp_retract`,
  `CStarAlgebra.IsNuclearCStarAlgebra.of_ccp_retract`,
  `CStarAlgebra.IsNuclearCStarAlgebra.of_conditionalExpectation`, `CStarAlgebra.cornerSubalgebra`,
  `CStarAlgebra.cornerCompressionCP`, `CStarAlgebra.instIsNuclearCStarAlgebraCornerSubalgebra`,
  `CStarAlgebra.IsNuclearCStarAlgebra.of_dense_iUnion_ccp_retract`
- `CStarAlgebra.doubleComplexCP`, `CStarAlgebra.not_isContractive_doubleComplexCP`
-/

@[expose] public section
noncomputable section
open scoped CStarAlgebra ComplexOrder

namespace CompletelyPositiveMap
/-- Identity completely positive map on a non-unital $C^*$-algebra `A`. -/
def _root_.PaperLib.Analysis.OperatorAlgebraClassification.id (A : Type*) [NonUnitalCStarAlgebra A]
  [PartialOrder A] [StarOrderedRing A] : A →CP A :=
  { toLinearMap := LinearMap.id, map_cstarMatrix_nonneg' _ _ hM := by simpa using hM }

/-- Definitional unfolding of `PaperLib.Analysis.OperatorAlgebraClassification.id`. -/
theorem id_def (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    (PaperLib.Analysis.OperatorAlgebraClassification.id A).toLinearMap = LinearMap.id := rfl

section Basic
variable {A B C : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

/-- Extensionality for completely positive maps: two CP maps agreeing pointwise are equal. -/
@[ext]
theorem _root_.PaperLib.Analysis.OperatorAlgebraClassification.ext {φ ψ : A →CP B}
  (h : ∀ a : A, φ a = ψ a) : φ = ψ := DFunLike.ext φ ψ h

/-- Pointwise evaluation of `PaperLib.Analysis.OperatorAlgebraClassification.id`. -/
@[simp,
  grind =] theorem _root_.PaperLib.Analysis.OperatorAlgebraClassification.id_apply
  (a : A) : PaperLib.Analysis.OperatorAlgebraClassification.id A a = a := rfl

/-- Zero completely positive map between non-unital $C^*$-algebras. -/
instance _root_.PaperLib.Analysis.OperatorAlgebraClassification.instZero : Zero (A →CP B) where
  zero := { toLinearMap := 0
            map_cstarMatrix_nonneg' _ M _ := by
              convert le_rfl; ext; simp }

/-- Pointwise evaluation of the zero completely positive map. -/
@[simp, grind =] theorem zero_apply (a : A) : (0 : A →CP B) a = 0 := rfl

/-- Composition of completely positive maps. -/
def _root_.PaperLib.Analysis.OperatorAlgebraClassification.comp (ψ : B →CP C) (φ : A →CP B) : A
  →CP C where
  toLinearMap := ψ.toLinearMap.comp φ.toLinearMap
  map_cstarMatrix_nonneg' k M hM :=
    (show M.map (ψ.toLinearMap.comp φ.toLinearMap) = (M.map φ).map ψ by
      ext; rfl) ▸
      ψ.map_cstarMatrix_nonneg' k (M.map φ) (φ.map_cstarMatrix_nonneg' k M hM)

/-- Definitional unfolding of `PaperLib.Analysis.OperatorAlgebraClassification.comp`. -/
theorem comp_def (ψ : B →CP C) (φ : A →CP B) :
    (PaperLib.Analysis.OperatorAlgebraClassification.comp ψ φ).toLinearMap
      = ψ.toLinearMap.comp φ.toLinearMap := rfl

/-- Pointwise evaluation of `PaperLib.Analysis.OperatorAlgebraClassification.comp`. -/
@[simp,
  grind =] theorem _root_.PaperLib.Analysis.OperatorAlgebraClassification.comp_apply (ψ : B →CP C)
  (φ : A →CP B) (a : A) :
    (PaperLib.Analysis.OperatorAlgebraClassification.comp ψ φ) a = ψ (φ a) := rfl

/-- Any non-unital $*$-homomorphism bundled as a completely positive map. -/
def ofNonUnitalStarAlgHom (π : A →⋆ₙₐ[ℂ] B) : A →CP B :=
  CompletelyPositiveMap.ofClass π

/-- Definitional unfolding of `CompletelyPositiveMap.ofNonUnitalStarAlgHom`. -/
theorem ofNonUnitalStarAlgHom_def (π : A →⋆ₙₐ[ℂ] B) :
    ofNonUnitalStarAlgHom π = CompletelyPositiveMap.ofClass π := rfl

/-- Pointwise evaluation of `CompletelyPositiveMap.ofNonUnitalStarAlgHom`. -/
@[simp, grind =] theorem ofNonUnitalStarAlgHom_apply (π : A →⋆ₙₐ[ℂ] B) (a : A) :
    ofNonUnitalStarAlgHom π a = π a := rfl

/-- Congruence map `a ↦ star x * a * x` on a non-unital $C^*$-algebra `A` is completely positive. -/
def _root_.PaperLib.Analysis.OperatorAlgebraClassification.conj (x : A) : A →CP A where
  toLinearMap := { toFun a := star x * a * x, map_add' _ _ := by noncomm_ring
                   map_smul' _ _ := by simp [mul_smul_comm, smul_mul_assoc] }
  map_cstarMatrix_nonneg' k M hM := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg] at hM ⊢; intro v
    have hsum : (∑ i : Fin k, ∑ j : Fin k, star (v i) * (star x * M i j * x) * v j) =
        ∑ i : Fin k, ∑ j : Fin k, star (x * v i) * M i j * (x * v j) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [star_mul, mul_assoc]
    change 0 ≤ ∑ i : Fin k, ∑ j : Fin k, star (v i) * (star x * M i j * x) * v j
    exact hsum ▸ hM fun i ↦ x * v i

/-- Definitional unfolding of `PaperLib.Analysis.OperatorAlgebraClassification.conj`. -/
theorem conj_def (x : A) : ⇑(PaperLib.Analysis.OperatorAlgebraClassification.conj x) = fun a ↦
  star x * a * x := rfl

/-- Pointwise evaluation of `PaperLib.Analysis.OperatorAlgebraClassification.conj`. -/
@[simp,
  grind =] theorem _root_.PaperLib.Analysis.OperatorAlgebraClassification.conj_apply
  (x a : A) : PaperLib.Analysis.OperatorAlgebraClassification.conj x a = star x * a * x := rfl

/-- A completely positive map `φ : A →CP B` is *contractive* (*c.c.p.*) if `∀ a, ‖φ a‖ ≤ ‖a‖`. -/
def IsContractive (φ : A →CP B) : Prop := ∀ a : A, ‖φ a‖ ≤ ‖a‖

/-- Definitional unfolding of `CompletelyPositiveMap.IsContractive`. -/
theorem isContractive_def (φ : A →CP B) : φ.IsContractive = ∀ a : A, ‖φ a‖ ≤ ‖a‖ := rfl

/-- Characterization of `CompletelyPositiveMap.IsContractive` by pointwise norm contraction. -/
@[grind =] theorem isContractive_iff {φ : A →CP B} : φ.IsContractive ↔ ∀ a : A, ‖φ a‖ ≤ ‖a‖ :=
  Iff.rfl

/-- Pointwise norm bound `‖φ a‖ ≤ ‖a‖` of a contractive completely positive map. -/
theorem IsContractive.norm_le {φ : A →CP B} (hφ : φ.IsContractive) (a : A) : ‖φ a‖ ≤ ‖a‖ := hφ a

/-- Every contractive completely positive map is `1`-Lipschitz. -/
theorem IsContractive.lipschitz {φ : A →CP B} (hφ : φ.IsContractive) : LipschitzWith 1 φ := by
  simpa using AddMonoidHomClass.lipschitz_of_bound φ 1 fun a ↦ by simpa using hφ a

/-- Every contractive completely positive map is norm-continuous. -/
theorem IsContractive.continuous {φ : A →CP B} (hφ : φ.IsContractive) : Continuous φ :=
  hφ.lipschitz.continuous

/-- The identity completely positive map is contractive. -/
theorem isContractive_id : (PaperLib.Analysis.OperatorAlgebraClassification.id A).IsContractive :=
  fun _ ↦ le_rfl

/-- The zero completely positive map is contractive. -/
theorem isContractive_zero : (0 : A →CP B).IsContractive := fun _ ↦ by simp

/-- Composition of contractive completely positive maps is contractive. -/
theorem IsContractive.comp {ψ : B →CP C} {φ : A →CP B}
    (hψ
      : ψ.IsContractive)
      (hφ : φ.IsContractive) : (PaperLib.Analysis.OperatorAlgebraClassification.comp ψ
      φ).IsContractive :=
  fun a ↦ (hψ (φ a)).trans (hφ a)

/-- Every non-unital $*$-homomorphism between $C^*$-algebras is contractive as a CP map. -/
theorem isContractive_ofNonUnitalStarAlgHom (π : A →⋆ₙₐ[ℂ] B) :
    (ofNonUnitalStarAlgHom π).IsContractive := fun a ↦ NonUnitalStarAlgHom.norm_apply_le π a

/-- Congruence `a ↦ star x * a * x` is contractive whenever `‖x‖ ≤ 1`. -/
theorem
  isContractive_conj
  {x : A} (hx : ‖x‖ ≤ 1) : (PaperLib.Analysis.OperatorAlgebraClassification.conj x).IsContractive :=
  fun a ↦
  ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg x))).trans <|
    (by rw [norm_star]; ring : (‖star x‖ * ‖a‖) * ‖x‖ = (‖x‖ * ‖x‖) * ‖a‖) ▸
      (mul_le_mul_of_nonneg_right (mul_le_mul hx hx (norm_nonneg x) zero_le_one)
        (norm_nonneg a)).trans_eq (by ring)

/-- Projection compression `a ↦ star p * a * p` (`hp : IsStarProjection p`) is contractive. -/
theorem isContractive_conj_of_isStarProjection {p : A} (hp : IsStarProjection p) :
    (PaperLib.Analysis.OperatorAlgebraClassification.conj p).IsContractive :=
      isContractive_conj hp.norm_le
end Basic

section UnitalContractive
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- By Paulsen's norm theorem, `φ : A →CP B` between unital $C^*$-algebras is contractive iff
`‖φ 1‖ ≤ 1`. -/
theorem isContractive_iff_norm_map_one_le (φ : A →CP B) : φ.IsContractive ↔ ‖φ 1‖ ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun h a ↦ (φ.norm_apply_le a).trans
    ((mul_le_mul_of_nonneg_right h (norm_nonneg a)).trans_eq (one_mul ‖a‖))⟩
  by_cases hA : Nontrivial A
  · exact (h 1).trans norm_one.le
  · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hA
    rw [Subsingleton.elim (1 : A) 0, map_zero, norm_zero]; exact zero_le_one

/-- Order characterization of contractivity for unital $C^*$-algebras:
`φ.IsContractive ↔ φ 1 ≤ 1`. -/
theorem isContractive_iff_map_one_le_one (φ : A →CP B) : φ.IsContractive ↔ φ 1 ≤ 1 := by
  rw [isContractive_iff_norm_map_one_le]; have hnn : 0 ≤ φ 1 := map_nonneg φ zero_le_one
  refine ⟨fun hnorm ↦ (IsSelfAdjoint.of_nonneg hnn).le_algebraMap_norm_self.trans <|
    (Algebra.algebraMap_eq_smul_one ‖φ 1‖).le.trans <|
      (smul_le_smul_of_nonneg_right hnorm zero_le_one).trans_eq (one_smul ℝ 1), fun hle ↦ ?_⟩
  by_cases hB : Nontrivial B
  · exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg hle hnn).trans norm_one.le
  · have : Subsingleton B := not_nontrivial_iff_subsingleton.mp hB
    rw [Subsingleton.elim (φ 1) 0, norm_zero]; exact zero_le_one

/-- Every `TauCeti.CStarConditionalExpectation` is a contractive completely positive map. -/
theorem isContractive_toCompletelyPositiveMap {ι : B →⋆ₐ[ℂ] A}
    (E : TauCeti.CStarConditionalExpectation ι) :
    E.toCompletelyPositiveMap.IsContractive := fun a ↦ E.norm_map_le a
end UnitalContractive

section Product
variable {A B C D : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

/-- Pairing `x ↦ (φ₁ x, φ₂ x)` of two completely positive maps into `B × C`. -/
def prod (φ₁ : A →CP B) (φ₂ : A →CP C) : A →CP (B × C) where
  toLinearMap := φ₁.toLinearMap.prod φ₂.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro v
    refine ⟨?_, ?_⟩
    · simpa [Prod.fst_sum] using CStarMatrix.nonneg_iff_forall_sum_nonneg.mp
        (φ₁.map_cstarMatrix_nonneg' k M hM) (fun i ↦ (v i).1)
    · simpa [Prod.snd_sum] using CStarMatrix.nonneg_iff_forall_sum_nonneg.mp
        (φ₂.map_cstarMatrix_nonneg' k M hM) (fun i ↦ (v i).2)

/-- Definitional unfolding of `CompletelyPositiveMap.prod`. -/
theorem prod_def (φ₁ : A →CP B) (φ₂ : A →CP C) :
    (φ₁.prod φ₂).toLinearMap = φ₁.toLinearMap.prod φ₂.toLinearMap := rfl

/-- Pointwise evaluation of `CompletelyPositiveMap.prod`. -/
@[simp, grind =] theorem prod_apply (φ₁ : A →CP B) (φ₂ : A →CP C) (a : A) :
    (φ₁.prod φ₂) a = (φ₁ a, φ₂ a) := rfl

/-- Pairing of two contractive completely positive maps is contractive ($L^\infty$ product norm). -/
theorem IsContractive.prod {φ₁ : A →CP B} {φ₂ : A →CP C}
    (h₁ : φ₁.IsContractive) (h₂ : φ₂.IsContractive) : (φ₁.prod φ₂).IsContractive := fun a ↦ by
  rw [prod_apply, Prod.norm_def]; exact max_le (h₁ a) (h₂ a)

/-- Coordinatewise product `(a, b) ↦ (φ₁ a, φ₂ b)` of completely positive maps. -/
def prodMap (φ₁ : A →CP C) (φ₂ : B →CP D) : (A × B) →CP (C × D) :=
  (PaperLib.Analysis.OperatorAlgebraClassification.comp φ₁ (ofNonUnitalStarAlgHom
    (NonUnitalStarAlgHom.fst ℂ A B))).prod
    (PaperLib.Analysis.OperatorAlgebraClassification.comp φ₂ (ofNonUnitalStarAlgHom
      (NonUnitalStarAlgHom.snd ℂ A B)))

/-- Definitional unfolding of `CompletelyPositiveMap.prodMap`. -/
theorem prodMap_def (φ₁ : A →CP C) (φ₂ : B →CP D) : prodMap φ₁ φ₂ =
    (PaperLib.Analysis.OperatorAlgebraClassification.comp φ₁ (ofNonUnitalStarAlgHom
      (NonUnitalStarAlgHom.fst ℂ A B))).prod
      (PaperLib.Analysis.OperatorAlgebraClassification.comp φ₂ (ofNonUnitalStarAlgHom
        (NonUnitalStarAlgHom.snd ℂ A B))) := rfl

/-- Pointwise evaluation of `CompletelyPositiveMap.prodMap`. -/
@[simp, grind =] theorem prodMap_apply (φ₁ : A →CP C) (φ₂ : B →CP D) (x : A × B) :
    prodMap φ₁ φ₂ x = (φ₁ x.1, φ₂ x.2) := rfl

/-- Coordinatewise product of contractive completely positive maps is contractive. -/
theorem IsContractive.prodMap {φ₁ : A →CP C} {φ₂ : B →CP D}
    (h₁ : φ₁.IsContractive) (h₂ : φ₂.IsContractive) : (prodMap φ₁ φ₂).IsContractive :=
  (h₁.comp (isContractive_ofNonUnitalStarAlgHom _)).prod
    (h₂.comp (isContractive_ofNonUnitalStarAlgHom _))
end Product
end CompletelyPositiveMap

namespace CStarMatrix
section BlockDiag
variable {A : Type*} [NonUnitalCStarAlgebra A]
/-- Block-diagonal non-unital $*$-homomorphism `(X, Y) ↦ X ⊕ Y` on `CStarMatrix`. -/
def blockDiagStarAlgHom (k₁ k₂ : ℕ) :
    CStarMatrix (Fin k₁) (Fin k₁) A × CStarMatrix (Fin k₂) (Fin k₂) A →⋆ₙₐ[ℂ]
      CStarMatrix (Fin (k₁ + k₂)) (Fin (k₁ + k₂)) A where
  toFun P := ofMatrix (Matrix.finBlockDiag (ofMatrix.symm P.1) (ofMatrix.symm P.2))
  map_smul' c P := congrArg ofMatrix
    (Matrix.finBlockDiag_smul c (ofMatrix.symm P.1) (ofMatrix.symm P.2))
  map_zero' := congrArg ofMatrix Matrix.finBlockDiag_zero_zero
  map_add' P Q := congrArg ofMatrix (Matrix.finBlockDiag_add (ofMatrix.symm P.1)
    (ofMatrix.symm Q.1) (ofMatrix.symm P.2) (ofMatrix.symm Q.2))
  map_mul' P Q := congrArg ofMatrix (Matrix.finBlockDiag_mul (ofMatrix.symm P.1)
    (ofMatrix.symm P.2) (ofMatrix.symm Q.1) (ofMatrix.symm Q.2)).symm
  map_star' P := congrArg ofMatrix
    (Matrix.conjTranspose_finBlockDiag (ofMatrix.symm P.1) (ofMatrix.symm P.2)).symm

/-- Definitional unfolding of `CStarMatrix.blockDiagStarAlgHom`. -/
theorem blockDiagStarAlgHom_def (k₁ k₂ : ℕ) :
    ⇑(blockDiagStarAlgHom k₁ k₂ (A := A)) =
      fun P ↦ ofMatrix (Matrix.finBlockDiag (ofMatrix.symm P.1) (ofMatrix.symm P.2)) := rfl

/-- Pointwise evaluation of `CStarMatrix.blockDiagStarAlgHom`. -/
@[simp, grind =] theorem blockDiagStarAlgHom_apply (k₁ k₂ : ℕ)
    (P : CStarMatrix (Fin k₁) (Fin k₁) A × CStarMatrix (Fin k₂) (Fin k₂) A) :
    blockDiagStarAlgHom k₁ k₂ P =
      ofMatrix (Matrix.finBlockDiag (ofMatrix.symm P.1) (ofMatrix.symm P.2)) := rfl
end BlockDiag

section BlockCompression
/-- Upper-left `k₁ × k₁` diagonal block compression `Z ↦ Z₁₁` as a completely positive map. -/
def compressLeftCP (k₁ k₂ : ℕ) :
    CStarMatrix (Fin (k₁ + k₂)) (Fin (k₁ + k₂)) ℂ →CP CStarMatrix (Fin k₁) (Fin k₁) ℂ where
  toLinearMap := { toFun Z := ofMatrix fun i j ↦ Z (Fin.castAdd k₂ i) (Fin.castAdd k₂ j)
                   map_add' _ _ := by ext; rfl, map_smul' _ _ := by ext; rfl }
  map_cstarMatrix_nonneg' m M hM := by
    let ι : CStarMatrix (Fin k₁) (Fin k₁) ℂ →⋆ₙₐ[ℂ] CStarMatrix (Fin (k₁ + k₂)) (Fin (k₁ + k₂)) ℂ :=
      (blockDiagStarAlgHom k₁ k₂).comp (NonUnitalStarAlgHom.inl ℂ _ _)
    let p : CStarMatrix (Fin (k₁ + k₂)) (Fin (k₁ + k₂)) ℂ := blockDiagStarAlgHom k₁ k₂ (1, 0)
    have hinj : Function.Injective (mapₙₐ (n := Fin m) ι) := fun _ _ h ↦ ext fun r s ↦ ext fun i j ↦
      by simpa [ι] using congrArg (fun W ↦ W r s (Fin.castAdd k₂ i) (Fin.castAdd k₂ j)) h
    rw [← NonUnitalStarAlgHom.map_le_map_iff (mapₙₐ ι) hinj, map_zero]
    refine le_of_le_of_eq ((PaperLib.Analysis.OperatorAlgebraClassification.conj
      p).map_cstarMatrix_nonneg' m M hM) ?_
    ext r s a b; change (star p * M r s * p) a b = _
    simp only [p, blockDiagStarAlgHom_apply, star_apply, mul_apply, ofMatrix_apply, mapₙₐ_apply, ι,
      Fin.sum_univ_add]
    refine Fin.addCases (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b)
      (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b) a
    · simp [Matrix.one_apply]; rfl
    · simp
    · simp
    · simp

/-- Definitional unfolding of `CStarMatrix.compressLeftCP`. -/
theorem compressLeftCP_def (k₁ k₂ : ℕ) :
    ⇑(compressLeftCP k₁ k₂) =
      fun Z ↦ ofMatrix fun i j ↦ Z (Fin.castAdd k₂ i) (Fin.castAdd k₂ j) := rfl

/-- Entrywise evaluation of `CStarMatrix.compressLeftCP`. -/
@[simp, grind =] theorem compressLeftCP_apply (k₁ k₂ : ℕ)
    (Z : CStarMatrix (Fin (k₁ + k₂)) (Fin (k₁ + k₂)) ℂ) (i j : Fin k₁) :
    compressLeftCP k₁ k₂ Z i j = Z (Fin.castAdd k₂ i) (Fin.castAdd k₂ j) := rfl

/-- Compressing a block-diagonal matrix `finBlockDiag X Y` onto the upper-left block yields `X`. -/
@[simp, grind =] theorem compressLeftCP_ofMatrix_finBlockDiag (k₁ k₂ : ℕ)
    (X : Matrix (Fin k₁) (Fin k₁) ℂ) (Y : Matrix (Fin k₂) (Fin k₂) ℂ) :
    compressLeftCP k₁ k₂ (ofMatrix (Matrix.finBlockDiag X Y)) = ofMatrix X := by ext; simp

/-- Compressing `blockDiagStarAlgHom k₁ k₂ (X, Y)` onto the upper-left block recovers `X`. -/
@[grind =] theorem compressLeftCP_blockDiag (k₁ k₂ : ℕ)
    (X : CStarMatrix (Fin k₁) (Fin k₁) ℂ) (Y : CStarMatrix (Fin k₂) (Fin k₂) ℂ) :
    compressLeftCP k₁ k₂ (blockDiagStarAlgHom k₁ k₂ (X, Y)) = X := by simp

/-- Upper-left diagonal block compression `compressLeftCP k₁ k₂` is contractive. -/
theorem isContractive_compressLeftCP (k₁ k₂ : ℕ) : (compressLeftCP k₁ k₂).IsContractive := by
  rw [CompletelyPositiveMap.isContractive_iff_map_one_le_one,
    show compressLeftCP k₁ k₂ 1 = 1 by ext; simp [one_apply, Fin.castAdd_inj]]

/-- Lower-right `k₂ × k₂` diagonal block compression `Z ↦ Z₂₂` as a completely positive map. -/
def compressRightCP (k₁ k₂ : ℕ) :
    CStarMatrix (Fin (k₁ + k₂)) (Fin (k₁ + k₂)) ℂ →CP CStarMatrix (Fin k₂) (Fin k₂) ℂ :=
  PaperLib.Analysis.OperatorAlgebraClassification.comp (compressLeftCP k₂ k₁)
    <| CompletelyPositiveMap.ofNonUnitalStarAlgHom
    (reindexₐ ℂ ℂ finAddFlip.symm).toNonUnitalStarAlgHom

/-- Definitional unfolding of `CStarMatrix.compressRightCP`. -/
theorem compressRightCP_def (k₁ k₂ : ℕ) : compressRightCP k₁ k₂ =
    (PaperLib.Analysis.OperatorAlgebraClassification.comp (compressLeftCP k₂ k₁)
      <| CompletelyPositiveMap.ofNonUnitalStarAlgHom
      (reindexₐ ℂ ℂ finAddFlip.symm).toNonUnitalStarAlgHom) := rfl

/-- Entrywise evaluation of `CStarMatrix.compressRightCP`. -/
@[simp, grind =] theorem compressRightCP_apply (k₁ k₂ : ℕ)
    (Z : CStarMatrix (Fin (k₁ + k₂)) (Fin (k₁ + k₂)) ℂ) (i j : Fin k₂) :
    compressRightCP k₁ k₂ Z i j = Z (Fin.natAdd k₁ i) (Fin.natAdd k₁ j) := by
  change Z (finAddFlip (Fin.castAdd k₁ i)) (finAddFlip (Fin.castAdd k₁ j)) = _; simp

/-- Compressing a block-diagonal matrix `finBlockDiag X Y` onto the lower-right block yields `Y`. -/
@[simp, grind =] theorem compressRightCP_ofMatrix_finBlockDiag (k₁ k₂ : ℕ)
    (X : Matrix (Fin k₁) (Fin k₁) ℂ) (Y : Matrix (Fin k₂) (Fin k₂) ℂ) :
    compressRightCP k₁ k₂ (ofMatrix (Matrix.finBlockDiag X Y)) = ofMatrix Y := by ext; simp

/-- Compressing `blockDiagStarAlgHom k₁ k₂ (X, Y)` onto the lower-right block recovers `Y`. -/
@[grind =] theorem compressRightCP_blockDiag (k₁ k₂ : ℕ)
    (X : CStarMatrix (Fin k₁) (Fin k₁) ℂ) (Y : CStarMatrix (Fin k₂) (Fin k₂) ℂ) :
    compressRightCP k₁ k₂ (blockDiagStarAlgHom k₁ k₂ (X, Y)) = Y := by simp

/-- Lower-right diagonal block compression `compressRightCP k₁ k₂` is contractive. -/
theorem isContractive_compressRightCP (k₁ k₂ : ℕ) : (compressRightCP k₁ k₂).IsContractive :=
  (isContractive_compressLeftCP k₂ k₁).comp
    (CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _)
end BlockCompression
end CStarMatrix

namespace CStarAlgebra
/-- A non-unital $C^*$-algebra `A` is *nuclear* (satisfies the *completely positive approximation
property*, CPAP) if every finite subset `F ⊆ A` can be approximated in norm within any `ε > 0` by
contractive completely positive maps factoring through $\mathrm{M}_k(\mathbb{C})$. -/
class IsNuclearCStarAlgebra (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : Prop where
  /-- Existence of c.c.p. matrix factorizations within `ε` on any finite subset `F`. -/
  approx_cpap : ∀ (F : Finset A) {ε : ℝ}, 0 < ε →
    ∃ (k : ℕ) (ψ : A →CP CStarMatrix (Fin k) (Fin k) ℂ)
      (η : CStarMatrix (Fin k) (Fin k) ℂ →CP A),
      ψ.IsContractive ∧ η.IsContractive ∧ ∀ a ∈ F, ‖η (ψ a) - a‖ < ε

/-- Characterization of `IsNuclearCStarAlgebra A` by finite-subset c.c.p. matrix approximations. -/
@[grind =] theorem isNuclearCStarAlgebra_iff (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : IsNuclearCStarAlgebra A ↔ ∀ (F : Finset A) {ε : ℝ}, 0 < ε →
      ∃ (k : ℕ) (ψ : A →CP CStarMatrix (Fin k) (Fin k) ℂ)
        (η : CStarMatrix (Fin k) (Fin k) ℂ →CP A),
        ψ.IsContractive ∧ η.IsContractive ∧ ∀ a ∈ F, ‖η (ψ a) - a‖ < ε :=
  ⟨fun h ↦ h.approx_cpap, fun h ↦ ⟨h⟩⟩

/-- Every matrix $C^*$-algebra $\mathrm{M}_n(\mathbb{C})$ is nuclear. -/
instance instIsNuclearCStarAlgebraCStarMatrix (n : ℕ) :
    IsNuclearCStarAlgebra (CStarMatrix (Fin n) (Fin n) ℂ) where
  approx_cpap _ _ hε := ⟨n, PaperLib.Analysis.OperatorAlgebraClassification.id _,
    PaperLib.Analysis.OperatorAlgebraClassification.id _,
    CompletelyPositiveMap.isContractive_id, CompletelyPositiveMap.isContractive_id,
    fun _ _ ↦ by simpa using hε⟩

section Permanence
variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Approximate c.c.p. retract permanence: if `B` is nuclear and every finite subset of `A` admits
approximate c.c.p. factorizations through `B`, then `A` is nuclear. -/
theorem IsNuclearCStarAlgebra.of_approx_ccp_retract [IsNuclearCStarAlgebra B]
    (hret : ∀ (F : Finset A) {δ : ℝ}, 0 < δ → ∃ (ι : A →CP B) (ρ : B →CP A),
      ι.IsContractive ∧ ρ.IsContractive ∧ ∀ a ∈ F, ‖ρ (ι a) - a‖ < δ) :
    IsNuclearCStarAlgebra A where
  approx_cpap F {ε} hε := by
    classical
    obtain ⟨ι, ρ, hι, hρ, hF⟩ := hret F (half_pos hε)
    obtain ⟨k, ψ, η, hψ, hη, hB⟩ := IsNuclearCStarAlgebra.approx_cpap (F.image ι) (half_pos hε)
    refine ⟨k, PaperLib.Analysis.OperatorAlgebraClassification.comp ψ ι,
      PaperLib.Analysis.OperatorAlgebraClassification.comp ρ η, hψ.comp hι, hρ.comp hη, fun a ha ↦
      ?_⟩
    have h1 : ‖ρ (η (ψ (ι a))) - ρ (ι a)‖ < ε / 2 := by
      rw [← map_sub]; exact (hρ _).trans_lt (hB (ι a) (Finset.mem_image_of_mem ι ha))
    exact (show ‖(PaperLib.Analysis.OperatorAlgebraClassification.comp ρ η)
      ((PaperLib.Analysis.OperatorAlgebraClassification.comp ψ ι) a) - a‖ ≤ ‖ρ (η (ψ (ι a))) - ρ
      (ι a)‖ + ‖ρ (ι a) - a‖ by
      simpa using norm_add_le (ρ (η (ψ (ι a))) - ρ (ι a)) (ρ (ι a) - a)).trans_lt
      ((add_lt_add h1 (hF a ha)).trans_eq (add_halves ε))

/-- Exact c.c.p. retract permanence: if `B` is nuclear and `ρ ∘ ι = id_A` for c.c.p. maps
`ι : A →CP B` and `ρ : B →CP A`, then `A` is nuclear. -/
theorem IsNuclearCStarAlgebra.of_ccp_retract [IsNuclearCStarAlgebra B]
    (ι : A →CP B) (ρ : B →CP A) (hι : ι.IsContractive) (hρ : ρ.IsContractive)
    (hleft : ∀ a : A, ρ (ι a) = a) : IsNuclearCStarAlgebra A :=
  .of_approx_ccp_retract (B := B) fun _ _ hδ ↦
    ⟨ι, ρ, hι, hρ, fun a _ ↦ by rw [hleft a, sub_self, norm_zero]; exact hδ⟩

/-- Nuclearity is invariant under $*$-isomorphisms of non-unital $C^*$-algebras. -/
theorem _root_.StarAlgEquiv.isNuclearCStarAlgebra_iff (e : A ≃⋆ₐ[ℂ] B) :
    IsNuclearCStarAlgebra A ↔ IsNuclearCStarAlgebra B :=
  ⟨fun _ ↦ .of_ccp_retract
      (CompletelyPositiveMap.ofNonUnitalStarAlgHom e.symm.toNonUnitalStarAlgHom)
      (CompletelyPositiveMap.ofNonUnitalStarAlgHom e.toNonUnitalStarAlgHom)
      (CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _)
      (CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _) e.apply_symm_apply,
    fun _ ↦ .of_ccp_retract
      (CompletelyPositiveMap.ofNonUnitalStarAlgHom e.toNonUnitalStarAlgHom)
      (CompletelyPositiveMap.ofNonUnitalStarAlgHom e.symm.toNonUnitalStarAlgHom)
      (CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _)
      (CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _) e.symm_apply_apply⟩

/-- Binary products of nuclear non-unital $C^*$-algebras are nuclear. -/
instance instIsNuclearCStarAlgebraProd [IsNuclearCStarAlgebra A] [IsNuclearCStarAlgebra B] :
    IsNuclearCStarAlgebra (A × B) where
  approx_cpap F {ε} hε := by
    classical
    obtain ⟨k₁, ψ₁, η₁, hψ₁, hη₁, hF₁⟩ := IsNuclearCStarAlgebra.approx_cpap (F.image Prod.fst) hε
    obtain ⟨k₂, ψ₂, η₂, hψ₂, hη₂, hF₂⟩ := IsNuclearCStarAlgebra.approx_cpap (F.image Prod.snd) hε
    let ψ := (CompletelyPositiveMap.ofNonUnitalStarAlgHom
      (CStarMatrix.blockDiagStarAlgHom k₁ k₂)) |> fun f ↦
      PaperLib.Analysis.OperatorAlgebraClassification.comp f (CompletelyPositiveMap.prodMap ψ₁ ψ₂)
    let η := (PaperLib.Analysis.OperatorAlgebraClassification.comp η₁
      (CStarMatrix.compressLeftCP k₁ k₂)).prod
      (PaperLib.Analysis.OperatorAlgebraClassification.comp η₂ (CStarMatrix.compressRightCP k₁ k₂))
    refine ⟨k₁ + k₂, ψ, η,
      (CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _).comp (hψ₁.prodMap hψ₂),
      (hη₁.comp (CStarMatrix.isContractive_compressLeftCP k₁ k₂)).prod
        (hη₂.comp (CStarMatrix.isContractive_compressRightCP k₁ k₂)), fun p hp ↦ ?_⟩
    have heval : η (ψ p) = (η₁ (ψ₁ p.1), η₂ (ψ₂ p.2)) := by
      change (η₁ (CStarMatrix.compressLeftCP k₁ k₂
          (CStarMatrix.blockDiagStarAlgHom k₁ k₂ (ψ₁ p.1, ψ₂ p.2))),
        η₂ (CStarMatrix.compressRightCP k₁ k₂
          (CStarMatrix.blockDiagStarAlgHom k₁ k₂ (ψ₁ p.1, ψ₂ p.2)))) = _
      rw [CStarMatrix.compressLeftCP_blockDiag, CStarMatrix.compressRightCP_blockDiag]
    rw [heval, Prod.norm_def]
    exact max_lt (hF₁ p.1 (Finset.mem_image_of_mem Prod.fst hp))
      (hF₂ p.2 (Finset.mem_image_of_mem Prod.snd hp))
end Permanence

/-- $\mathbb{C}$ is a nuclear $C^*$-algebra. -/
instance instIsNuclearCStarAlgebraComplex : IsNuclearCStarAlgebra ℂ :=
  (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).symm.isNuclearCStarAlgebra_iff.mp inferInstance

/-- Conditional expectation descent: if `B` is a nuclear unital $C^*$-algebra and
`ι : B₀ →⋆ₐ[ℂ] B` admits a $C^*$-conditional expectation `E : B → B₀`, then `B₀` is nuclear. -/
theorem IsNuclearCStarAlgebra.of_conditionalExpectation
    {B B₀ : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra B₀] [PartialOrder B₀] [StarOrderedRing B₀] [IsNuclearCStarAlgebra B]
    {ι : B₀ →⋆ₐ[ℂ] B} (E : TauCeti.CStarConditionalExpectation ι) : IsNuclearCStarAlgebra B₀ :=
  .of_ccp_retract (CompletelyPositiveMap.ofNonUnitalStarAlgHom ι.toNonUnitalStarAlgHom)
    E.toCompletelyPositiveMap (CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _)
    (CompletelyPositiveMap.isContractive_toCompletelyPositiveMap E) E.map_inclusion

section Corner
variable {A : Type*} [NonUnitalCStarAlgebra A]
/-- Closed corner non-unital $*$-subalgebra `p A p = {x ∈ A | p * x * p = x}` associated with a
$*$-projection `p ∈ A`. -/
def cornerSubalgebra (p : A) (hp : IsStarProjection p) : NonUnitalStarSubalgebra ℂ A where
  carrier := {x : A | p * x * p = x}
  mul_mem' {x y} hx hy := by
    change p * (x * y) * p = x * y
    calc p * (x * y) * p = (p * (p * x * p)) * ((p * y * p) * p) := by rw [hx, hy]; simp [mul_assoc]
      _ = ((p * p) * x * p) * (p * y * (p * p)) := by simp [mul_assoc]
      _ = x * y := by rw [hp.isIdempotentElem.eq, hx, hy]
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change p * (x + y) * p = x + y
    rw [show p * (x + y) * p = p * x * p + p * y * p by noncomm_ring, hx, hy]
  smul_mem' c {x} hx := by change p * (c • x) * p = c • x; rw [mul_smul_comm, smul_mul_assoc, hx]
  star_mem' {x} hx := by
    change p * star x * p = star x
    rw [← hp.isSelfAdjoint.star_eq, show star p * star x * star p = star (p * x * p) by
      simp [star_mul, mul_assoc], hx]

/-- Definitional unfolding of the carrier of `CStarAlgebra.cornerSubalgebra`. -/
theorem cornerSubalgebra_def (p : A) (hp : IsStarProjection p) :
    (cornerSubalgebra p hp : Set A) = {x : A | p * x * p = x} := rfl

/-- Membership characterization of `CStarAlgebra.cornerSubalgebra`. -/
@[simp, grind =] theorem mem_cornerSubalgebra_iff {p : A} {hp : IsStarProjection p} {x : A} :
    x ∈ cornerSubalgebra p hp ↔ p * x * p = x := Iff.rfl

/-- `cornerSubalgebra p hp` is norm-closed in `A`. -/
instance isClosed_cornerSubalgebra (p : A) (hp : IsStarProjection p) :
    IsClosed (cornerSubalgebra p hp : Set A) :=
  isClosed_eq ((continuous_const.mul continuous_id).mul continuous_const) continuous_id

section OrderedCorner
variable [PartialOrder A] [StarOrderedRing A]
/-- Star-ordered ring structure on `cornerSubalgebra p hp` inherited from `[StarOrderedRing A]`. -/
instance instStarOrderedRingCornerSubalgebra (p : A) (hp : IsStarProjection p) :
    StarOrderedRing (cornerSubalgebra p hp) :=
  Subtype.starOrderedRing (𝕜 := ℂ) (cornerSubalgebra p hp)

/-- Compression map `a ↦ p * a * p` onto `cornerSubalgebra p hp` as a c.c.p. retraction. -/
def cornerCompressionCP (p : A) (hp : IsStarProjection p) : A →CP cornerSubalgebra p hp where
  toLinearMap :=
    { toFun a := ⟨p * a * p, by
        change p * (p * a * p) * p = p * a * p
        rw [show p * (p * a * p) * p = (p * p) * a * (p * p) by simp [mul_assoc],
          hp.isIdempotentElem.eq]⟩
      map_add' a b := Subtype.ext (by change p * (a + b) * p = p * a * p + p * b * p; noncomm_ring)
      map_smul' c a := Subtype.ext (by
        change p * (c • a) * p = c • (p * a * p); rw [mul_smul_comm, smul_mul_assoc]) }
  map_cstarMatrix_nonneg' k M hM := by
    let ι : cornerSubalgebra p hp →⋆ₙₐ[ℂ] A := NonUnitalStarSubalgebraClass.subtype _
    have hmap_inj : Function.Injective (CStarMatrix.mapₙₐ (n := Fin k) ι) :=
      fun _ _ h ↦ CStarMatrix.ext fun i j ↦ Subtype.val_injective (CStarMatrix.ext_iff.mpr h i j)
    rw [← NonUnitalStarAlgHom.map_le_map_iff (CStarMatrix.mapₙₐ ι) hmap_inj, map_zero]
    refine le_of_le_of_eq ((PaperLib.Analysis.OperatorAlgebraClassification.conj
      p).map_cstarMatrix_nonneg' k M hM) ?_
    ext i j; change star p * M i j * p = p * M i j * p; rw [hp.isSelfAdjoint.star_eq]

/-- Underlying value of `CStarAlgebra.cornerCompressionCP p hp a` in `A`. -/
@[simp, grind =] theorem coe_cornerCompressionCP_apply (p : A) (hp : IsStarProjection p) (a : A) :
    (cornerCompressionCP p hp a : A) = p * a * p := rfl

/-- Corner compression `cornerCompressionCP p hp` is contractive. -/
theorem isContractive_cornerCompressionCP (p : A) (hp : IsStarProjection p) :
    (cornerCompressionCP p hp).IsContractive := fun a ↦ by
  have h : ‖cornerCompressionCP p hp a‖ = ‖PaperLib.Analysis.OperatorAlgebraClassification.conj p a‖
    := by
    change ‖p * a * p‖ = ‖star p * a * p‖; rw [hp.isSelfAdjoint.star_eq]
  exact h ▸ CompletelyPositiveMap.isContractive_conj_of_isStarProjection hp a

/-- `cornerCompressionCP p hp` acts as the identity on elements of `cornerSubalgebra p hp`. -/
@[simp, grind =] theorem cornerCompressionCP_subtype (p : A) (hp : IsStarProjection p)
    (x : cornerSubalgebra p hp) : cornerCompressionCP p hp (x : A) = x := Subtype.ext x.property

/-- Every projection corner `p A p` of a nuclear non-unital $C^*$-algebra `A` is nuclear. -/
instance instIsNuclearCStarAlgebraCornerSubalgebra [IsNuclearCStarAlgebra A] (p : A)
    (hp : IsStarProjection p) : IsNuclearCStarAlgebra (cornerSubalgebra p hp) :=
  .of_ccp_retract
    (CompletelyPositiveMap.ofNonUnitalStarAlgHom (NonUnitalStarSubalgebraClass.subtype _))
    (cornerCompressionCP p hp) (CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _)
    (isContractive_cornerCompressionCP p hp) (cornerCompressionCP_subtype p hp)
end OrderedCorner
end Corner

/-- Inductive union permanence (AF and UHF nuclearity criterion): if `A` contains a directed family
`(S i)_{i : ι}` of nuclear $C^*$-algebras mapped via `j i : S i →⋆ₙₐ[ℂ] A` with c.c.p. retractions
`ρ i : A →CP S i` (`ρ i (j i x) = x`) whose ranges have norm-dense union in `A`, then `A` is
nuclear. -/
theorem IsNuclearCStarAlgebra.of_dense_iUnion_ccp_retract
    {A ι : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {S : ι → Type*} [∀ i, NonUnitalCStarAlgebra (S i)] [∀ i, PartialOrder (S i)]
    [∀ i, StarOrderedRing (S i)] [∀ i, IsNuclearCStarAlgebra (S i)]
    (j : ∀ i, S i →⋆ₙₐ[ℂ] A) (ρ : ∀ i, A →CP S i)
    (hρ_contr : ∀ i, (ρ i).IsContractive) (hρ_ret : ∀ i (x : S i), ρ i (j i x) = x)
    (hdir : ∀ i₁ i₂ : ι, ∃ k : ι,
      Set.range (j i₁) ⊆ Set.range (j k) ∧ Set.range (j i₂) ⊆ Set.range (j k))
    (hdense : Dense (⋃ i : ι, Set.range (j i))) : IsNuclearCStarAlgebra A where
  approx_cpap F {ε} hε := by
    classical
    have hex (a : A) : ∃ (i : ι) (x : S i), ‖a - j i x‖ < ε / 4 := by
      obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp (hdense a) (ε / 4) (by linarith)
      obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.mp hy_mem
      exact ⟨i, x, dist_eq_norm a (j i x) ▸ hy_dist⟩
    obtain ⟨i₀, _, _⟩ := hex 0
    have hfin (G : Finset A) : ∃ i : ι, ∀ a ∈ G, ∃ x : S i, ‖a - j i x‖ < ε / 4 :=
      Finset.induction_on G ⟨i₀, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
        fun a _ _ ⟨i₂, hi₂⟩ ↦ by
          obtain ⟨i₁, x₁, hx₁⟩ := hex a; obtain ⟨k, hk₁, hk₂⟩ := hdir i₁ i₂
          refine ⟨k, fun b hb ↦ ?_⟩
          rcases Finset.mem_insert.mp hb with rfl | hbG
          · obtain ⟨y, hy⟩ := hk₁ ⟨x₁, rfl⟩; exact ⟨y, hy ▸ hx₁⟩
          · obtain ⟨x₂, hx₂⟩ := hi₂ b hbG; obtain ⟨y, hy⟩ := hk₂ ⟨x₂, rfl⟩; exact ⟨y, hy ▸ hx₂⟩
    obtain ⟨i, hi⟩ := hfin F
    obtain ⟨k, ψ, η, hψ, hη, hS⟩ :=
      IsNuclearCStarAlgebra.approx_cpap (F.image (ρ i)) (half_pos hε)
    let jCP : S i →CP A := CompletelyPositiveMap.ofNonUnitalStarAlgHom (j i)
    refine ⟨k, PaperLib.Analysis.OperatorAlgebraClassification.comp ψ (ρ i),
      (PaperLib.Analysis.OperatorAlgebraClassification.comp jCP η), hψ.comp (hρ_contr i),
      (CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom (j i)).comp hη, fun a ha ↦ ?_⟩
    obtain ⟨x, hx⟩ := hi a ha
    have h1 : ‖j i (η (ψ (ρ i a))) - j i (ρ i a)‖ < ε / 2 := by
      rw [← map_sub]; exact (NonUnitalStarAlgHom.norm_apply_le (j i) _).trans_lt
        (hS (ρ i a) (Finset.mem_image_of_mem (ρ i) ha))
    have h2 : ‖j i (ρ i a) - a‖ < ε / 2 :=
      (by congr 1; rw [map_sub, hρ_ret i x, map_sub]; abel :
        ‖j i (ρ i a) - a‖ = ‖j i (ρ i (a - j i x)) - (a - j i x)‖).trans_lt <|
        ((norm_sub_le _ _).trans <| (add_le_add_left (NonUnitalStarAlgHom.norm_apply_le (j i) _)
          _).trans (add_le_add_left (hρ_contr i _) _)).trans_lt
          ((add_lt_add hx hx).trans_eq (by ring))
    exact (show ‖((PaperLib.Analysis.OperatorAlgebraClassification.comp jCP η))
      ((PaperLib.Analysis.OperatorAlgebraClassification.comp ψ (ρ i)) a) - a‖ ≤
        ‖j i (η (ψ (ρ i a))) - j i (ρ i a)‖ + ‖j i (ρ i a) - a‖ by
      simpa [jCP] using norm_add_le (j i (η (ψ (ρ i a))) - j i (ρ i a)) (j i (ρ i a) - a)).trans_lt
      ((add_lt_add h1 h2).trans_eq (add_halves ε))

section Witnesses
/-- Concrete non-contractive completely positive map on $\mathbb{C}$: scalar doubling `z ↦ 2 * z`
is completely positive yet fails `CompletelyPositiveMap.IsContractive`. -/
def doubleComplexCP : ℂ →CP ℂ where
  toLinearMap := (2 : ℂ) • LinearMap.id
  map_cstarMatrix_nonneg' k M hM := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg] at hM ⊢; intro v
    have hsum : (∑ i : Fin k, ∑ j : Fin k, star (v i) * (2 * M i j) * v j) =
        (2 : ℂ) * ∑ i : Fin k, ∑ j : Fin k, star (v i) * M i j * v j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    change 0 ≤ ∑ i : Fin k, ∑ j : Fin k, star (v i) * (2 * M i j) * v j
    exact hsum ▸ mul_nonneg (by norm_num) (hM v)

/-- Definitional unfolding of `CStarAlgebra.doubleComplexCP`. -/
theorem doubleComplexCP_def : doubleComplexCP.toLinearMap = (2 : ℂ) • LinearMap.id := rfl

/-- Pointwise evaluation of `CStarAlgebra.doubleComplexCP`. -/
@[simp, grind =] theorem doubleComplexCP_apply (z : ℂ) : doubleComplexCP z = 2 * z := rfl

/-- `doubleComplexCP` is not contractive (`‖doubleComplexCP 1‖ = 2 > 1`). -/
theorem not_isContractive_doubleComplexCP : ¬ doubleComplexCP.IsContractive := by
  rw [CompletelyPositiveMap.isContractive_iff_norm_map_one_le]
  have h : ‖doubleComplexCP 1‖ = 2 := by simp
  linarith
end Witnesses
end CStarAlgebra
