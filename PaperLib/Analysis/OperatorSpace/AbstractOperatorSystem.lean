module

public import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Geometry.Convex.Cone.Dual
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.MeasureTheory.Measure.HermitianMatrix.Basic

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.Nondegenerate

/-!
# Abstract Matrix-Ordered Operator Systems, Choi–Jamiołkowski Duality, and Arveson's Extension
Intrinsic theory of real abstract matrix-ordered operator systems on an arbitrary real vector space
`X`, equipped with `TauCeti.finestLocallyConvexTopology`.

## Main declarations

- `OperatorSpace.HermitianMat`, `OperatorSpace.HermitianMat.one`, `Matrix.psdCone`,
  `Matrix.hermitianCongr`, `OperatorSpace.HermitianMat.transpose`,
  `OperatorSpace.hermitianTransposePairing`, `OperatorSpace.hermitianTransposePairingEquiv`,
  `Matrix.posSemidef_iff_eq_sum_congr_one`,
  `OperatorSpace.hermitianMat_posSemidef_iff_forall_pairing`.
- `OperatorSpace.isT2Space_finestLocallyConvexTopology`,
  `OperatorSpace.mem_interior_finestLocallyConvexTopology_iff_algebraicCore`,
  `OperatorSpace.finestLocallyConvexTopology_eq_of_finiteDimensional`, `PointedCone.IsProperCone`,
  `PointedCone.mem_iff_forall_dual_eval_nonneg`, `OperatorSpace.isProperCone_psdCone`.
- `OperatorSpace.MatrixOrder`, `OperatorSpace.matrixAmplify`,
  `OperatorSpace.MatrixOrder.IsCompletelyPositive`, `OperatorSpace.MatrixOrder.cpCone`,
  `OperatorSpace.levelOneEquiv`, `OperatorSpace.MatrixOrder.baseCone`,
  `OperatorSpace.hermitianTensorEquiv`, `OperatorSpace.matrixOpSys`,
  `OperatorSpace.boundedBlockEval`, `OperatorSpace.boundedOpSys`.
- `OperatorSpace.dualTensorEquiv`, `OperatorSpace.MatrixOrder.dualTensorEquiv_symm_mem_dual_iff`,
  `OperatorSpace.MatrixOrder.orderUnit_tmul_one_mem_interior`, `OperatorSpace.MatrixOrder.comap`,
  `OperatorSpace.MatrixOrder.exists_isCompletelyPositive_extension`, `OperatorSpace.minimalOpSys`,
  `OperatorSpace.isCompletelyPositive_minimalOpSys_iff`,
  `OperatorSpace.exists_kraus_of_isCompletelyPositive_matrixOpSys`.

## References

* Markus Dannemüller, Tim Netzer, *Lifts of Operator Systems*, arXiv:2508.15348 (2025) (source
  licensed under CC BY 4.0).
-/
@[expose] public section
noncomputable section
open Set Function Matrix
open scoped TensorProduct Kronecker ComplexOrder InnerProductSpace Pointwise Topology
/-! ### Section 1: Hermitian Matrices, Congruence, Real Dimension, and PSD Self-Duality -/
section HermitianMatrices
namespace OperatorSpace
/-- The real vector space of complex `s × s` Hermitian matrices. -/
abbrev HermitianMat (s : ℕ) := selfAdjoint.submodule ℝ (Matrix (Fin s) (Fin s) ℂ)
private lemma val_finset_sum_hermitian {ι : Type*} {s : ℕ} (S : Finset ι)
    (f : ι → HermitianMat s) : (∑ k ∈ S, f k).val = ∑ k ∈ S, (f k).val :=
  map_sum (selfAdjoint.submodule ℝ (Matrix (Fin s) (Fin s) ℂ)).subtype f S
/-- Real identity matrix in `HermitianMat s`. -/
def HermitianMat.one (s : ℕ) : HermitianMat s := ⟨1, Matrix.isHermitian_one⟩
lemma HermitianMat.one_def (s : ℕ) : HermitianMat.one s = ⟨1, Matrix.isHermitian_one⟩ := rfl
@[simp, grind =] lemma HermitianMat.val_one (s : ℕ) : (HermitianMat.one s).val = 1 := rfl
end OperatorSpace
namespace Matrix
open OperatorSpace
/-- The pointed cone of complex `s × s` positive semidefinite matrices inside `HermitianMat s`. -/
def psdCone (s : ℕ) : PointedCone ℝ (HermitianMat s) where
  carrier := {A | A.val.PosSemidef}
  zero_mem' := Matrix.PosSemidef.zero
  add_mem' hA hB := hA.add hB
  smul_mem' c A hA := by
    change Matrix.PosSemidef ((c : ℝ) • A.val); rw [← Complex.coe_smul]
    exact hA.smul (by exact_mod_cast c.val_nonneg)
lemma psdCone_def (s : ℕ) :
    (psdCone s : Set (HermitianMat s)) = {A | A.val.PosSemidef} := rfl
@[simp, grind =] lemma mem_psdCone {s : ℕ} {A : HermitianMat s} :
    A ∈ psdCone s ↔ A.val.PosSemidef := Iff.rfl
/-- Congruence map `A ↦ Vᴴ * A * V` on Hermitian matrices, as an `ℝ`-linear map. -/
def hermitianCongr {s t : ℕ} (V : Matrix (Fin s) (Fin t) ℂ) :
    HermitianMat s →ₗ[ℝ] HermitianMat t where
  toFun A := ⟨Vᴴ * A.val * V, by
    change (Vᴴ * A.val * V)ᴴ = Vᴴ * A.val * V; have hA : A.valᴴ = A.val := A.property
    simp [Matrix.mul_assoc, hA]⟩
  map_add' _ _ := by ext i j; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' r A := by
    ext i j; change (Vᴴ * ((r : ℝ) • A.val) * V) i j = ((r : ℝ) • (Vᴴ * A.val * V)) i j; simp
lemma hermitianCongr_def {s t : ℕ} (V : Matrix (Fin s) (Fin t) ℂ) (A : HermitianMat s) :
    (hermitianCongr V A).val = Vᴴ * A.val * V := rfl
@[simp, grind =] lemma hermitianCongr_apply {s t : ℕ} (V : Matrix (Fin s) (Fin t) ℂ)
    (A : HermitianMat s) : (hermitianCongr V A).val = Vᴴ * A.val * V := rfl
@[simp, grind =] lemma hermitianCongr_one (s : ℕ) :
    hermitianCongr (1 : Matrix (Fin s) (Fin s) ℂ) = LinearMap.id := by ext A i j; simp
@[simp, grind =] lemma hermitianCongr_mul {s t u : ℕ} (V : Matrix (Fin s) (Fin t) ℂ)
    (W : Matrix (Fin t) (Fin u) ℂ) :
    hermitianCongr (V * W) = (hermitianCongr W).comp (hermitianCongr V) := by
  ext A i j; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
/-- Congruence maps preserve positive semidefiniteness. -/
theorem hermitianCongr_mem_psdCone {s t : ℕ} (V : Matrix (Fin s) (Fin t) ℂ)
    {A : HermitianMat s} (hA : A ∈ psdCone s) :
    hermitianCongr V A ∈ psdCone t := hA.conjTranspose_mul_mul_same V
/-- Spectral rank-1 congruence decomposition of positive semidefinite matrices. -/
theorem posSemidef_iff_eq_sum_congr_one {s : ℕ} (A : Matrix (Fin s) (Fin s) ℂ) :
    A.PosSemidef ↔ ∃ (m : ℕ) (V : Fin m → Matrix (Fin 1) (Fin s) ℂ),
      A = ∑ k : Fin m, (V k)ᴴ * (1 : Matrix (Fin 1) (Fin 1) ℂ) * V k := by
  rw [Matrix.posSemidef_iff_eq_sum_vecMulVec]
  exact ⟨fun ⟨m, v, h⟩ ↦ ⟨m, fun k ↦ Matrix.of fun _ j ↦ star (v k j), by
      rw [h]; ext i j; simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]⟩,
    fun ⟨m, V, h⟩ ↦ ⟨m, fun k j ↦ star (V k 0 j), by
      rw [h]; ext i j; simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]⟩⟩
/-- Spectral rank-1 decomposition of a PSD matrix in `HermitianMat s` with `s` terms. -/
theorem PosSemidef.exists_vecMulVec_fin {s : ℕ} {A : HermitianMat s}
    (hA : A.val.PosSemidef) :
    ∃ v : Fin s → Fin s → ℂ, A.val = ∑ k : Fin s, Matrix.vecMulVec (v k) (star (v k)) := by
  classical
  let hH := hA.isHermitian; let U : Matrix (Fin s) (Fin s) ℂ := hH.eigenvectorUnitary
  refine ⟨fun k i ↦ (Real.sqrt (hH.eigenvalues k) : ℂ) * U i k, ?_⟩
  conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
  ext i j; simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Function.comp_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, U]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlam : ((hH.eigenvalues k : ℝ) : ℂ) =
      (Real.sqrt (hH.eigenvalues k) : ℂ) * (Real.sqrt (hH.eigenvalues k) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg k)]
  change U i k * ((hH.eigenvalues k : ℝ) : ℂ) * star (U j k) = _
  rw [hlam, star_mul', RCLike.star_def, Complex.conj_ofReal]; ring
end Matrix
namespace OperatorSpace
/-- Matrix transpose on `HermitianMat s` as a real linear equivalence. -/
def HermitianMat.transpose (s : ℕ) : HermitianMat s ≃ₗ[ℝ] HermitianMat s where
  toFun A := ⟨A.valᵀ, by
    change A.valᵀᴴ = A.valᵀ; ext i j; simpa using congr_fun (congr_fun A.property.star_eq j) i⟩
  invFun A := ⟨A.valᵀ, by
    change A.valᵀᴴ = A.valᵀ; ext i j; simpa using congr_fun (congr_fun A.property.star_eq j) i⟩
  map_add' _ _ := by ext i j; simp
  map_smul' r A := by ext i j; change (((r : ℝ) • A.val)ᵀ) i j = ((r : ℝ) • A.valᵀ) i j; simp
  left_inv _ := by ext i j; simp
  right_inv _ := by ext i j; simp
@[simp, grind =] lemma HermitianMat.val_transpose {s : ℕ} (A : HermitianMat s) :
    (HermitianMat.transpose s A).val = A.valᵀ := rfl
/-- Transposed trace pairing `(A * Bᵀ).trace.re` on `HermitianMat s`. -/
def hermitianTransposePairing (s : ℕ) : HermitianMat s →ₗ[ℝ] HermitianMat s →ₗ[ℝ] ℝ :=
  (innerₗ (HermitianMat s)).compl₂ (HermitianMat.transpose s).toLinearMap
lemma hermitianTransposePairing_def {s : ℕ} (A B : HermitianMat s) :
    hermitianTransposePairing s A B = (A.val * B.valᵀ).trace.re := by
  simp only [hermitianTransposePairing, LinearMap.compl₂_apply, LinearEquiv.coe_toLinearMap,
    innerₗ_apply_apply, selfAdjoint.inner_eq_re_trace_mul, HermitianMat.val_transpose]
  rw [Matrix.trace_mul_comm]
@[simp, grind =] lemma hermitianTransposePairing_apply {s : ℕ} (A B : HermitianMat s) :
    hermitianTransposePairing s A B = (A.val * B.valᵀ).trace.re :=
  hermitianTransposePairing_def A B
lemma hermitianTransposePairing_symm {s : ℕ} (A B : HermitianMat s) :
    hermitianTransposePairing s A B = hermitianTransposePairing s B A := by
  simp only [hermitianTransposePairing_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- Real linear equivalence `HermitianMat s ≃ₗ[ℝ] Module.Dual ℝ (HermitianMat s)`. -/
def hermitianTransposePairingEquiv (s : ℕ) :
    HermitianMat s ≃ₗ[ℝ] Module.Dual ℝ (HermitianMat s) :=
  LinearEquiv.ofBijective (hermitianTransposePairing s) <| by
    have hinj : Function.Injective (hermitianTransposePairing s) := fun A₁ A₂ h ↦
      TauCeti.bijective_innerₗ.1 <| LinearMap.ext fun B ↦ by
        have h0 := LinearMap.congr_fun h (HermitianMat.transpose s B)
        simpa [hermitianTransposePairing, HermitianMat.transpose] using h0
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hinj⟩
@[simp, grind =] lemma hermitianTransposePairingEquiv_apply {s : ℕ} (A B : HermitianMat s) :
    hermitianTransposePairingEquiv s A B = (A.val * B.valᵀ).trace.re :=
  hermitianTransposePairing_apply A B
private lemma trace_mul_transpose_vecMulVec {s : ℕ} (A : Matrix (Fin s) (Fin s) ℂ) (v : Fin s → ℂ) :
    (A * (Matrix.vecMulVec (star v) v)ᵀ).trace = star v ⬝ᵥ (A *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma hermitian_dotProduct_mulVec_im_zero {s : ℕ} {A : Matrix (Fin s) (Fin s) ℂ}
    (hA : A.IsHermitian) (v : Fin s → ℂ) : (star v ⬝ᵥ (A *ᵥ v)).im = 0 := by
  have hreal : star (star v ⬝ᵥ (A *ᵥ v)) = star v ⬝ᵥ (A *ᵥ v) := calc
    star (star v ⬝ᵥ (A *ᵥ v)) = star (star (star (A *ᵥ v) ⬝ᵥ v)) :=
      congrArg star (Matrix.star_dotProduct v (A *ᵥ v))
    _ = star (A *ᵥ v) ⬝ᵥ v := star_star _
    _ = (star v ᵥ* Aᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
    _ = star v ⬝ᵥ (A *ᵥ v) := by rw [hA.eq, Matrix.dotProduct_mulVec]
  have := congr_arg Complex.im hreal; simp at this; linarith
/-- Self-duality of `Matrix.psdCone s` under the transposed trace pairing. -/
theorem hermitianMat_posSemidef_iff_forall_pairing {s : ℕ} (A : HermitianMat s) :
    A.val.PosSemidef ↔ ∀ B : HermitianMat s, B.val.PosSemidef →
      0 ≤ hermitianTransposePairing s A B := by
  refine ⟨fun hA B hB ↦ ?_, fun h ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg A.property fun v
      ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hB.exists_vecMulVec_fin
    have htr : (A.val * B.valᵀ).trace = ∑ k, star (star (v k)) ⬝ᵥ (A.val *ᵥ star (v k)) := by
      rw [hv, Matrix.transpose_sum, Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show Matrix.vecMulVec (v k) (star (v k)) =
        Matrix.vecMulVec (star (star (v k))) (star (v k)) by simp, trace_mul_transpose_vecMulVec]
    rw [hermitianTransposePairing_apply, htr, Complex.re_sum]
    exact Finset.sum_nonneg fun k _ ↦ hA.re_dotProduct_nonneg (star (v k))
  · let B : HermitianMat s := ⟨Matrix.vecMulVec (star v) v,
      (Matrix.posSemidef_vecMulVec_star_self v).isHermitian⟩
    exact Complex.nonneg_iff.mpr
      ⟨by
        rw [← trace_mul_transpose_vecMulVec]
        simpa only [hermitianTransposePairing_apply] using
          h B (Matrix.posSemidef_vecMulVec_star_self v),
       (hermitian_dotProduct_mulVec_im_zero A.property v).symm⟩
private lemma one_mem_algebraicCore_psdCone (s : ℕ) (X : HermitianMat s) :
    ∃ r : ℝ, 0 < r ∧ HermitianMat.one s + r • X ∈ Matrix.psdCone s := by
  classical
  have hX : X.val.IsHermitian := X.property; let M : ℝ := 1 + ∑ i : Fin s, |hX.eigenvalues i|
  have hM : 0 < M := lt_of_lt_of_le one_pos
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  refine ⟨M⁻¹, inv_pos.mpr hM, ?_⟩
  change Matrix.PosSemidef ((1 : Matrix (Fin s) (Fin s) ℂ) + M⁻¹ • X.val)
  let U : Matrix (Fin s) (Fin s) ℂ := hX.eigenvectorUnitary
  have hspec : (1 : Matrix (Fin s) (Fin s) ℂ) + M⁻¹ • X.val =
      U * Matrix.diagonal (fun i ↦ ((1 + M⁻¹ * hX.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have h1 : (1 : Matrix (Fin s) (Fin s) ℂ) = U * 1 * Uᴴ := by
      change (1 : Matrix (Fin s) (Fin s) ℂ) = (hX.eigenvectorUnitary : Matrix (Fin s) (Fin s) ℂ) *
        1 * star (hX.eigenvectorUnitary : Matrix (Fin s) (Fin s) ℂ); simp
    calc (1 : Matrix (Fin s) (Fin s) ℂ) + M⁻¹ • X.val
        = U * 1 * Uᴴ + M⁻¹ • (U * Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues) * Uᴴ) := by
          conv_lhs => rw [h1, show X.val = U * Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues) *
            Uᴴ from hX.spectral_theorem]
      _ = U * (1 + M⁻¹ • Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues)) * Uᴴ := by
          rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
      _ = U * Matrix.diagonal (fun i ↦ ((1 + M⁻¹ * hX.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
          congr 2; ext i j; by_cases h : i = j <;> simp [h, Complex.real_smul]
  rw [hspec]; refine (Matrix.PosSemidef.diagonal fun i ↦ ?_).mul_mul_conjTranspose_same U
  change (0 : ℂ) ≤ ((1 + M⁻¹ * hX.eigenvalues i : ℝ) : ℂ)
  have hle : |hX.eigenvalues i| ≤ M := by
    have := Finset.single_le_sum (f := fun j ↦ |hX.eigenvalues j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i); linarith
  have h2 : M⁻¹ * |hX.eigenvalues i| ≤ 1 := by rw [inv_mul_le_iff₀ hM, mul_one]; exact hle
  exact_mod_cast (show 0 ≤ 1 + M⁻¹ * hX.eigenvalues i by
    have := neg_abs_le (hX.eigenvalues i); nlinarith [inv_pos.mpr hM])
end OperatorSpace
end HermitianMatrices
/-! ### Section 2: Finest Locally Convex Topology, Algebraic Core, Proper Cones, and Biduality -/
section FinestLocallyConvex
namespace OperatorSpace
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
/-- Every real linear map into a locally convex space is continuous for
`TauCeti.finestLocallyConvexTopology`. -/
lemma continuous_linearMap_finestLocallyConvexTopology {G : Type*} [AddCommGroup G] [Module ℝ G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G]
    (f : V →ₗ[ℝ] G) : @Continuous V G (TauCeti.finestLocallyConvexTopology V) inferInstance f :=
  TauCeti.FinestLocallyConvexTopology.continuous f
/-- Every real seminorm on `V` is continuous for `TauCeti.finestLocallyConvexTopology V`. -/
lemma continuous_seminorm_finestLocallyConvexTopology (p : Seminorm ℝ V) :
    @Continuous V ℝ (TauCeti.finestLocallyConvexTopology V) inferInstance p := by
  let fam : SeminormFamily ℝ V Unit := fun _ ↦ p; let t_p := fam.moduleFilterBasis.topology
  have hwp : WithSeminorms (topology := t_p) fam := ⟨rfl⟩
  have := hwp.isTopologicalAddGroup; have := hwp.continuousSMul; have := hwp.toLocallyConvexSpace
  exact @Continuous.comp V V ℝ (TauCeti.finestLocallyConvexTopology V) t_p inferInstance id p
    (hwp.continuous_seminorm ())
    ((@continuous_id_iff_le V _ t_p).mpr (TauCeti.FinestLocallyConvexTopology.le t_p))
/-- `TauCeti.finestLocallyConvexTopology V` is Hausdorff (`T2Space`) on any real vector space. -/
theorem isT2Space_finestLocallyConvexTopology :
    @T2Space V (TauCeti.finestLocallyConvexTopology V) := by
  let _ : TopologicalSpace V := TauCeti.finestLocallyConvexTopology V
  refine @IsTopologicalAddGroup.t2Space_of_zero_sep V _ _ inferInstance fun x hx ↦ ?_
  obtain ⟨f, hfx⟩ := Module.Projective.exists_dual_ne_zero ℝ hx
  exact ⟨f ⁻¹' {f x}ᶜ, (isOpen_compl_singleton.preimage
    (continuous_linearMap_finestLocallyConvexTopology f)).mem_nhds (by simp [Ne.symm hfx]), by simp⟩
private lemma continuous_of_finDim_to_flc {W U : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W]
    [FiniteDimensional ℝ W] [AddCommGroup U] [Module ℝ U] (f : W →ₗ[ℝ] U) :
    @Continuous W U inferInstance (TauCeti.finestLocallyConvexTopology U) f := by
  let _ : TopologicalSpace U := TauCeti.finestLocallyConvexTopology U
  exact f.continuous_of_finiteDimensional
/-- On a finite-dimensional Hausdorff locally convex space, `finestLocallyConvexTopology` agrees
with the ambient topology. -/
theorem finestLocallyConvexTopology_eq_of_finiteDimensional [t : TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V]
    [FiniteDimensional ℝ V] : TauCeti.finestLocallyConvexTopology V = t :=
  le_antisymm (TauCeti.FinestLocallyConvexTopology.le t)
    ((@continuous_id_iff_le V t (TauCeti.finestLocallyConvexTopology V)).mp
      (continuous_of_finDim_to_flc (LinearMap.id : V →ₗ[ℝ] V)))
private lemma convex_shrink {W : Type*} [AddCommGroup W] [Module ℝ W] {K : Set W}
    (hK : Convex ℝ K) {u v : W} {r₁ r₂ : ℝ} (hu : u ∈ K) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h1 : u + r₁ • v ∈ K) (h2 : u + r₂ • (-v) ∈ K) :
    u + min r₁ r₂ • v ∈ K ∧ u - min r₁ r₂ • v ∈ K := by
  let r₀ := min r₁ r₂; have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
  refine ⟨?_, ?_⟩
  · exact (show (r₀ / r₁) • (u + r₁ • v) + (1 - r₀ / r₁) • u = u + r₀ • v by
      rw [smul_add, smul_smul, div_mul_cancel₀ _ hr₁.ne', add_right_comm, ← add_smul]; simp) ▸
      hK h1 hu (div_nonneg hr₀.le hr₁.le)
        (sub_nonneg.mpr ((div_le_one hr₁).mpr (min_le_left r₁ r₂))) (by ring)
  · exact (show (r₀ / r₂) • (u + r₂ • (-v)) + (1 - r₀ / r₂) • u = u - r₀ • v by
      rw [smul_add, smul_smul, div_mul_cancel₀ _ hr₂.ne', add_right_comm, ← add_smul]
      simp [sub_eq_add_neg]) ▸ hK h2 hu (div_nonneg hr₀.le hr₂.le)
        (sub_nonneg.mpr ((div_le_one hr₂).mpr (min_le_right r₁ r₂))) (by ring)
/-- **Algebraic core equals topological interior in `TauCeti.finestLocallyConvexTopology`**. -/
theorem mem_interior_finestLocallyConvexTopology_iff_algebraicCore {K : Set V}
    (hK : Convex ℝ K) {e : V} :
    e ∈ @interior V (TauCeti.finestLocallyConvexTopology V) K ↔
      ∀ x : V, ∃ t : ℝ, 0 < t ∧ e + t • x ∈ K := by
  let _ : TopologicalSpace V := TauCeti.finestLocallyConvexTopology V
  refine ⟨fun he x ↦ ?_, fun hcore ↦ ?_⟩
  · have h0 : (fun t : ℝ ↦ e + t • x) ⁻¹' K ∈ 𝓝 (0 : ℝ) :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
        (by simpa using mem_interior_iff_mem_nhds.mp he)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp h0
    refine ⟨δ / 2, half_pos hδ, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith
  · have heK : e ∈ K := by obtain ⟨t, -, ht⟩ := hcore 0; simpa using ht
    let S : Set V := {y | e + y ∈ K ∧ e - y ∈ K}
    have hS0 : (0 : V) ∈ S := ⟨by simpa using heK, by simpa using heK⟩
    have hS_conv : Convex ℝ S := fun x hx y hy a b ha hb hab ↦ ⟨
      (show a • (e + x) + b • (e + y) = e + (a • x + b • y) by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]) ▸
        hK hx.1 hy.1 ha hb hab,
      (show a • (e - x) + b • (e - y) = e - (a • x + b • y) by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]) ▸
        hK hx.2 hy.2 ha hb hab⟩
    have hS_bal : Balanced ℝ S := (balanced_iff_neg_mem hS_conv).mpr fun y hy ↦
      ⟨by simpa [sub_eq_add_neg] using hy.2, by simpa [sub_neg_eq_add] using hy.1⟩
    have hS_abs : Absorbent ℝ S := absorbent_iff_eventually_nhdsNE_zero.mpr fun x ↦ by
      obtain ⟨t₁, ht₁, h1⟩ := hcore x; obtain ⟨t₂, ht₂, h2⟩ := hcore (-x)
      refine Filter.mem_of_superset (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (lt_min ht₁ ht₂)))
        fun c hc ↦ hS_bal.smul_mem_mono (convex_shrink hK heK ht₁ ht₂ h1 h2) ?_
      rw [Metric.mem_ball, dist_zero_right] at hc
      exact hc.le.trans_eq (Real.norm_of_nonneg (lt_min ht₁ ht₂).le).symm
    let p : Seminorm ℝ V := gaugeSeminorm hS_bal hS_conv hS_abs
    refine mem_interior.mpr ⟨{z | p (z - e) < 1}, fun z hz ↦ by
        simpa [add_sub_cancel] using (setOfPred_gauge_lt_one_subset_self hS_conv hS0 hS_abs hz).1,
      isOpen_Iio.preimage ((continuous_seminorm_finestLocallyConvexTopology p).comp
        (continuous_id.sub continuous_const)),
      by change p (e - e) < 1; rw [sub_self, map_zero]; exact zero_lt_one⟩
end OperatorSpace
end FinestLocallyConvex
namespace PointedCone
open OperatorSpace
section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
/-- A pointed cone `C` is *proper* if it is salient, closed, and has nonempty interior in
`finestLocallyConvexTopology`. -/
def IsProperCone (C : PointedCone ℝ V) : Prop :=
  (∀ x, x ∈ C → -x ∈ C → x = 0) ∧
  @IsClosed V (TauCeti.finestLocallyConvexTopology V) (C : Set V) ∧
  (@interior V (TauCeti.finestLocallyConvexTopology V) (C : Set V)).Nonempty
lemma isProperCone_def (C : PointedCone ℝ V) :
    C.IsProperCone ↔ (∀ x, x ∈ C → -x ∈ C → x = 0) ∧
      @IsClosed V (TauCeti.finestLocallyConvexTopology V) (C : Set V) ∧
      (@interior V (TauCeti.finestLocallyConvexTopology V) (C : Set V)).Nonempty := Iff.rfl
@[simp, grind =] lemma isProperCone_iff (C : PointedCone ℝ V) :
    C.IsProperCone ↔ (∀ x, x ∈ C → -x ∈ C → x = 0) ∧
      @IsClosed V (TauCeti.finestLocallyConvexTopology V) (C : Set V) ∧
      (@interior V (TauCeti.finestLocallyConvexTopology V) (C : Set V)).Nonempty := Iff.rfl
/-- **Bipolar / Biduality Theorem** in `finestLocallyConvexTopology`. -/
theorem mem_iff_forall_dual_eval_nonneg {C : PointedCone ℝ V}
    (hC : @IsClosed V (TauCeti.finestLocallyConvexTopology V) (C : Set V)) (x : V) :
    x ∈ C ↔ ∀ f ∈ PointedCone.dual (Module.Dual.eval ℝ V) (C : Set V), 0 ≤ f x := by
  let _ : TopologicalSpace V := TauCeti.finestLocallyConvexTopology V
  refine ⟨fun hx f hf ↦ hf hx, fun h ↦ ?_⟩; by_contra hx
  obtain ⟨f, u, hfu, hux⟩ :=
    geometric_hahn_banach_closed_point C.convex hC (show x ∉ (C : Set V) from hx)
  have hu : 0 < u := by simpa using hfu 0 C.zero_mem
  have hfx : f x ≤ 0 := by
    simpa using h (-f.toLinearMap) fun c hc ↦ by
      simp only [Module.Dual.eval_apply, LinearMap.neg_apply, neg_nonneg]
      by_contra hpos; push Not at hpos
      have hpos' : 0 < f c := hpos
      have hlt := hfu ((u / f c) • c) (C.smul_mem (le_of_lt (div_pos hu hpos')) hc)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos'.ne'] at hlt; exact lt_irrefl u hlt
  linarith
/-- Any linear equivalence preserves `IsProperCone`. -/
theorem IsProperCone.map_linearEquiv {W : Type*} [AddCommGroup W] [Module ℝ W]
    {C : PointedCone ℝ V} (hC : C.IsProperCone) (e : V ≃ₗ[ℝ] W) :
    (C.map e.toLinearMap).IsProperCone := by
  let _ : TopologicalSpace V := TauCeti.finestLocallyConvexTopology V
  let _ : TopologicalSpace W := TauCeti.finestLocallyConvexTopology W
  let h : V ≃ₜ W := ⟨e.toEquiv, continuous_linearMap_finestLocallyConvexTopology e.toLinearMap,
    continuous_linearMap_finestLocallyConvexTopology e.symm.toLinearMap⟩
  refine ⟨fun w ⟨v₁, hv₁, hv₁w⟩ ⟨v₂, hv₂, hv₂w⟩ ↦ ?_, ?_, ?_⟩
  · have hneg : e v₂ = e (-v₁) := by rw [map_neg]; exact hv₂w.trans (congrArg Neg.neg hv₁w.symm)
    rw [← hv₁w, show v₁ = 0 from hC.1 v₁ hv₁ (e.injective hneg ▸ hv₂), map_zero]
  · rw [show (C.map e.toLinearMap : Set W) = h.symm ⁻¹' (C : Set V) by
      ext w; simp only [PointedCone.coe_map, Set.mem_image, Set.mem_preimage, SetLike.mem_coe, h]
      exact ⟨fun ⟨v, hv, hvw⟩ ↦ by simpa [← hvw] using hv,
        fun hw ↦ ⟨e.symm w, hw, e.apply_symm_apply w⟩⟩]
    exact hC.2.1.preimage h.symm.continuous
  · obtain ⟨v, hv⟩ := hC.2.2
    exact ⟨e v, interior_maximal (image_mono interior_subset) (h.isOpenMap _ isOpen_interior)
      ⟨v, hv, rfl⟩⟩
end
end PointedCone
namespace OperatorSpace
section FinestLocallyConvexPsd
private lemma orderUnit_tmul_one_mem_interior_of_pos_tmul {X : Type*} [AddCommGroup X] [Module ℝ X]
    {C : PointedCone ℝ X} {e : X}
    (he : e ∈ @interior X (TauCeti.finestLocallyConvexTopology X) (C : Set X))
    {s : ℕ} {K : PointedCone ℝ (X ⊗[ℝ] HermitianMat s)}
    (hpos : ∀ (x : X) (B : HermitianMat s), x ∈ C → B.val.PosSemidef → x ⊗ₜ[ℝ] B ∈ K) :
    e ⊗ₜ[ℝ] HermitianMat.one s ∈
      @interior (X ⊗[ℝ] HermitianMat s)
        (TauCeti.finestLocallyConvexTopology (X ⊗[ℝ] HermitianMat s)) (K : Set _) := by
  let _ : TopologicalSpace X := TauCeti.finestLocallyConvexTopology X
  have heC : e ∈ C := interior_subset he
  have he_core := (mem_interior_finestLocallyConvexTopology_iff_algebraicCore C.convex).mp he
  rw [mem_interior_finestLocallyConvexTopology_iff_algebraicCore K.convex]
  intro z; induction z using TensorProduct.inductionOn with
  | tmul x A =>
    obtain ⟨r₁, hr₁, hA1⟩ := one_mem_algebraicCore_psdCone s A
    obtain ⟨r₂, hr₂, hA2⟩ := one_mem_algebraicCore_psdCone s (-A)
    obtain ⟨hP1, hP2⟩ := convex_shrink (Matrix.psdCone s).convex
      (show HermitianMat.one s ∈ (Matrix.psdCone s : Set _) from Matrix.PosSemidef.one)
      hr₁ hr₂ hA1 hA2
    obtain ⟨s₁, hs₁, hx1⟩ := he_core x; obtain ⟨s₂, hs₂, hx2⟩ := he_core (-x)
    obtain ⟨hX1, hX2⟩ := convex_shrink C.convex heC hs₁ hs₂ hx1 hx2
    set r₀ := min r₁ r₂; set s₀ := min s₁ s₂
    refine ⟨s₀ * r₀, mul_pos (lt_min hs₁ hs₂) (lt_min hr₁ hr₂), ?_⟩
    exact (show (1 / 2 : ℝ) • ((e + s₀ • x) ⊗ₜ[ℝ] (HermitianMat.one s + r₀ • A) +
        (e - s₀ • x) ⊗ₜ[ℝ] (HermitianMat.one s - r₀ • A)) =
        e ⊗ₜ[ℝ] HermitianMat.one s + (s₀ * r₀) • (x ⊗ₜ[ℝ] A) by
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
        TensorProduct.tmul_sub, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        smul_add, smul_sub, smul_smul]; module) ▸
      K.smul_mem (by norm_num) (K.add_mem (hpos _ _ hX1 hP1) (hpos _ _ hX2 hP2))
  | add z₁ z₂ hz₁ hz₂ =>
    obtain ⟨r₁, hr₁, h1⟩ := hz₁; obtain ⟨r₂, hr₂, h2⟩ := hz₂
    let r : ℝ := (r₁⁻¹ + r₂⁻¹)⁻¹
    have hr : 0 < r := inv_pos.mpr (add_pos (inv_pos.mpr hr₁) (inv_pos.mpr hr₂))
    have hsum1 : r / r₁ + r / r₂ = 1 := by
      have := inv_mul_cancel₀ (add_pos (inv_pos.mpr hr₁) (inv_pos.mpr hr₂)).ne'
      simp only [div_eq_mul_inv]; linarith
    refine ⟨r, hr, (show (r / r₁) • (e ⊗ₜ[ℝ] HermitianMat.one s + r₁ • z₁) +
        (r / r₂) • (e ⊗ₜ[ℝ] HermitianMat.one s + r₂ • z₂) =
        e ⊗ₜ[ℝ] HermitianMat.one s + r • (z₁ + z₂) by
      rw [smul_add, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hr₁.ne',
        div_mul_cancel₀ _ hr₂.ne', add_add_add_comm, ← add_smul, hsum1, one_smul, smul_add]) ▸
      K.convex h1 h2 (div_nonneg hr.le hr₁.le) (div_nonneg hr.le hr₂.le) hsum1⟩
/-- Every PSD cone `Matrix.psdCone s` is proper in `HermitianMat s`. -/
theorem isProperCone_psdCone (s : ℕ) : (Matrix.psdCone s).IsProperCone := by
  refine ⟨fun A hA hneg ↦ ?_, ?_, ⟨HermitianMat.one s, ?_⟩⟩
  · have h2 : 0 ≤ (-A).val.trace := hneg.trace_nonneg
    rw [show (-A).val.trace = -A.val.trace by simp] at h2
    exact Subtype.ext ((Matrix.PosSemidef.trace_eq_zero_iff hA).mp
      (le_antisymm (neg_nonneg.mp h2) hA.trace_nonneg))
  · let _ : TopologicalSpace (HermitianMat s) := TauCeti.finestLocallyConvexTopology _
    rw [show (Matrix.psdCone s : Set (HermitianMat s)) =
        ⋂ B : {B : HermitianMat s // B.val.PosSemidef},
          ((hermitianTransposePairing s).flip B.val) ⁻¹' Set.Ici 0 by
      ext A; simp only [SetLike.mem_coe, Matrix.mem_psdCone, Set.mem_iInter, Set.mem_preimage,
        Set.mem_Ici, LinearMap.flip_apply]; rw [hermitianMat_posSemidef_iff_forall_pairing]; simp]
    exact isClosed_iInter fun B ↦ isClosed_Ici.preimage
      (continuous_linearMap_finestLocallyConvexTopology ((hermitianTransposePairing s).flip B.val))
  · rw [mem_interior_finestLocallyConvexTopology_iff_algebraicCore (Matrix.psdCone s).convex]
    exact one_mem_algebraicCore_psdCone s
end FinestLocallyConvexPsd
/-! ### Section 3: Abstract Matrix-Ordered Operator Systems and Completely Positive Maps -/
section AbstractMatrixOrder
/-- An abstract matrix-ordered operator system on a real vector space `X`: a family of proper
pointed cones `cone s ⊆ X ⊗[ℝ] HermitianMat s` closed under all scalar matrix congruences. -/
@[ext]
structure MatrixOrder (X : Type*) [AddCommGroup X] [Module ℝ X] where
  /-- The positive cone at matrix level `s : ℕ`. -/
  cone : (s : ℕ) → PointedCone ℝ (X ⊗[ℝ] HermitianMat s)
  /-- Each level cone is proper in the finest locally convex topology. -/
  isProper : ∀ s, (cone s).IsProperCone
  /-- Closure under scalar matrix congruence `id_X ⊗ (Vᴴ · V)`. -/
  congr_mem : ∀ {s t : ℕ} (V : Matrix (Fin s) (Fin t) ℂ) {a},
    a ∈ cone s → LinearMap.lTensor X (Matrix.hermitianCongr V) a ∈ cone t
/-- Canonical level-1 identification `(X ⊗[ℝ] HermitianMat 1) ≃ₗ[ℝ] X`. -/
def levelOneEquiv (X : Type*) [AddCommGroup X] [Module ℝ X] : (X ⊗[ℝ] HermitianMat 1) ≃ₗ[ℝ] X :=
  (LinearEquiv.lTensor X TauCeti.hermitianFinOneEquiv.toLinearEquiv).trans (TensorProduct.rid ℝ X)
variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
@[simp, grind =] lemma levelOneEquiv_tmul (x : X) (A : HermitianMat 1) :
    levelOneEquiv X (x ⊗ₜ[ℝ] A) = (A.val 0 0).re • x := by
  simp [levelOneEquiv]
@[simp, grind =] lemma levelOneEquiv_symm_apply (x : X) :
    (levelOneEquiv X).symm x = x ⊗ₜ[ℝ] HermitianMat.one 1 := by
  apply (levelOneEquiv X).injective; simp
/-- Matrix amplification `φ ⊗ id_{H_s} : X ⊗[ℝ] HermitianMat s →ₗ[ℝ] Y ⊗[ℝ] HermitianMat s`. -/
def matrixAmplify (φ : X →ₗ[ℝ] Y) (s : ℕ) : X ⊗[ℝ] HermitianMat s →ₗ[ℝ] Y ⊗[ℝ] HermitianMat s :=
  LinearMap.rTensor (HermitianMat s) φ
lemma matrixAmplify_def (φ : X →ₗ[ℝ] Y) (s : ℕ) :
    matrixAmplify φ s = LinearMap.rTensor (HermitianMat s) φ := rfl
@[simp, grind =] lemma matrixAmplify_tmul (φ : X →ₗ[ℝ] Y) (s : ℕ) (x : X) (A : HermitianMat s) :
    matrixAmplify φ s (x ⊗ₜ[ℝ] A) = φ x ⊗ₜ[ℝ] A := rfl
@[simp, grind =] lemma matrixAmplify_id (s : ℕ) :
    matrixAmplify (LinearMap.id : X →ₗ[ℝ] X) s = LinearMap.id := by ext x A; rfl
lemma matrixAmplify_comp {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (ψ : Y →ₗ[ℝ] Z) (φ : X →ₗ[ℝ] Y) (s : ℕ) :
    matrixAmplify (ψ.comp φ) s = (matrixAmplify ψ s).comp (matrixAmplify φ s) := by ext x A; rfl
lemma matrixAmplify_comp_lTensor_congr (φ : X →ₗ[ℝ] Y) {s t : ℕ} (V : Matrix (Fin s) (Fin t) ℂ) :
    (matrixAmplify φ t).comp (LinearMap.lTensor X (Matrix.hermitianCongr V)) =
      (LinearMap.lTensor Y (Matrix.hermitianCongr V)).comp (matrixAmplify φ s) := by ext x A; rfl
private lemma matrixAmplify_injective {γ : X →ₗ[ℝ] Y} (hγ : Function.Injective γ) (s : ℕ) :
    Function.Injective (matrixAmplify γ s) := by
  let b := TauCeti.hermitianBasis s; intro a₁ a₂ h
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective; ext p; apply hγ
  have hcomm : ∀ a : X ⊗[ℝ] HermitianMat s,
      (TensorProduct.equivFinsuppOfBasisRight b (matrixAmplify γ s a)) p =
        γ ((TensorProduct.equivFinsuppOfBasisRight b a) p) := fun a ↦ by
    induction a using TensorProduct.inductionOn with
    | tmul _ _ => simp
    | add _ _ hx hy => simp [hx, hy]
  rw [← hcomm a₁, ← hcomm a₂, h]
/-- Complete positivity of `φ : X →ₗ[ℝ] Y` from `S` to `T`. -/
def MatrixOrder.IsCompletelyPositive (S : MatrixOrder X) (T : MatrixOrder Y) (φ : X →ₗ[ℝ] Y) :
    Prop := ∀ s a, a ∈ S.cone s → matrixAmplify φ s a ∈ T.cone s
lemma MatrixOrder.isCompletelyPositive_def (S : MatrixOrder X) (T : MatrixOrder Y) (φ : X →ₗ[ℝ] Y) :
    S.IsCompletelyPositive T φ ↔ ∀ s a, a ∈ S.cone s → matrixAmplify φ s a ∈ T.cone s := Iff.rfl
@[simp, grind =] lemma MatrixOrder.isCompletelyPositive_iff (S : MatrixOrder X) (T : MatrixOrder Y)
    (φ : X →ₗ[ℝ] Y) :
    S.IsCompletelyPositive T φ ↔ ∀ s a, a ∈ S.cone s → matrixAmplify φ s a ∈ T.cone s := Iff.rfl
/-- The pointed cone `CP(S, T)` of completely positive linear maps from `S` to `T`. -/
def MatrixOrder.cpCone (S : MatrixOrder X) (T : MatrixOrder Y) : PointedCone ℝ (X →ₗ[ℝ] Y) where
  carrier := {φ | S.IsCompletelyPositive T φ}
  zero_mem' s a _ := by
    rw [show matrixAmplify (0 : X →ₗ[ℝ] Y) s = 0 by ext x A; simp, LinearMap.zero_apply]
    exact (T.cone s).zero_mem
  add_mem' {φ ψ} hφ hψ s a ha := by
    rw [show matrixAmplify (φ + ψ) s = matrixAmplify φ s + matrixAmplify ψ s by
      ext x A; simp [TensorProduct.add_tmul], LinearMap.add_apply]
    exact (T.cone s).add_mem (hφ s a ha) (hψ s a ha)
  smul_mem' c φ hφ s a ha := by
    change matrixAmplify ((c : ℝ) • φ) s a ∈ T.cone s
    rw [show matrixAmplify ((c : ℝ) • φ) s = (c : ℝ) • matrixAmplify φ s by
      ext x A; exact (TensorProduct.smul_tmul' (c : ℝ) (φ x) A).symm, LinearMap.smul_apply]
    exact (T.cone s).smul_mem c.val_nonneg (hφ s a ha)
lemma MatrixOrder.cpCone_def (S : MatrixOrder X) (T : MatrixOrder Y) :
    (S.cpCone T : Set (X →ₗ[ℝ] Y)) = {φ | S.IsCompletelyPositive T φ} := rfl
@[simp, grind =] lemma MatrixOrder.mem_cpCone {S : MatrixOrder X} {T : MatrixOrder Y}
    {φ : X →ₗ[ℝ] Y} : φ ∈ S.cpCone T ↔ S.IsCompletelyPositive T φ := Iff.rfl
/-- The level-1 base cone of an abstract matrix-ordered operator system `S` inside `X`. -/
def MatrixOrder.baseCone (S : MatrixOrder X) : PointedCone ℝ X :=
  (S.cone 1).map (levelOneEquiv X).toLinearMap
lemma MatrixOrder.baseCone_def (S : MatrixOrder X) :
    S.baseCone = (S.cone 1).map (levelOneEquiv X).toLinearMap := rfl
@[simp, grind =] lemma MatrixOrder.mem_baseCone {S : MatrixOrder X} {x : X} :
    x ∈ S.baseCone ↔ x ⊗ₜ[ℝ] HermitianMat.one 1 ∈ S.cone 1 := by
  refine ⟨fun ⟨a, ha, hax⟩ ↦ ?_, fun hx ↦ ⟨x ⊗ₜ[ℝ] HermitianMat.one 1, hx, by simp⟩⟩
  rw [show x = levelOneEquiv X a from hax.symm, ← levelOneEquiv_symm_apply,
    LinearEquiv.symm_apply_apply]; exact ha
/-- The level-1 base cone `S.baseCone` is proper in `X`. -/
theorem MatrixOrder.isProperCone_baseCone (S : MatrixOrder X) : S.baseCone.IsProperCone :=
  (S.isProper 1).map_linearEquiv (levelOneEquiv X)
/-- Every completely positive map is positive at level 1. -/
theorem MatrixOrder.IsCompletelyPositive.map_baseCone {S : MatrixOrder X} {T : MatrixOrder Y}
    {φ : X →ₗ[ℝ] Y} (hφ : S.IsCompletelyPositive T φ) {x : X} (hx : x ∈ S.baseCone) :
    φ x ∈ T.baseCone := by
  rw [MatrixOrder.mem_baseCone] at hx ⊢; exact hφ 1 (x ⊗ₜ[ℝ] HermitianMat.one 1) hx
end AbstractMatrixOrder
/-! ### Section 4: Canonical Matrix and Bounded Hilbert-Space Operator Systems -/
section CanonicalOperatorSystems
private lemma reindex_kronecker_apply {d s : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (B : Matrix (Fin s) (Fin s) ℂ) (a₁ a₂ : Fin d) (b₁ b₂ : Fin s) :
    (A ⊗ₖ B).reindex finProdFinEquiv finProdFinEquiv
      (finProdFinEquiv (a₁, b₁)) (finProdFinEquiv (a₂, b₂)) = A a₁ a₂ * B b₁ b₂ := by
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]
/-- Real bilinear Kronecker product on Hermitian matrices. -/
def hermitianKroneckerBilin (d s : ℕ) :
    HermitianMat d →ₗ[ℝ] HermitianMat s →ₗ[ℝ] HermitianMat (d * s) :=
  LinearMap.mk₂ ℝ
    (fun A B ↦ ⟨(A.val ⊗ₖ B.val).reindex finProdFinEquiv finProdFinEquiv, by
      change ((A.val ⊗ₖ B.val).reindex finProdFinEquiv finProdFinEquiv)ᴴ = _
      have hA : A.valᴴ = A.val := A.property; have hB : B.valᴴ = B.val := B.property
      rw [Matrix.conjTranspose_reindex, Matrix.conjTranspose_kronecker, hA, hB]⟩)
    (fun _ _ _ ↦ by ext i j; simp; ring) (fun _ _ _ ↦ by ext i j; simp; ring)
    (fun _ _ _ ↦ by ext i j; simp; ring) (fun _ _ _ ↦ by ext i j; simp; ring)
private lemma eq_zero_of_sum_hermitianBasis_smul {M : Type*} [AddCommGroup M] [Module ℂ M]
    [Module ℝ M] [IsScalarTower ℝ ℂ M] {s : ℕ} {S : Finset (Fin s × Fin s)}
    {f : (Fin s × Fin s) → M}
    (h : ∀ i j : Fin s, ∑ q ∈ S, (TauCeti.hermitianBasis s q).val i j • f q = 0)
    {p : Fin s × Fin s} (hp : p ∈ S) : f p = 0 := by
  have hself : ∀ i j : Fin s, (∑ q ∈ S, ((TauCeti.hermitianBasis s q).val i j).re • f q) = 0 ∧
      (∑ q ∈ S, ((TauCeti.hermitianBasis s q).val i j).im • f q) = 0 := fun i j ↦ by
    have h1 := h i j; have h2 := h j i
    have hconj : ∀ q,
        (TauCeti.hermitianBasis s q).val j i = star ((TauCeti.hermitianBasis s q).val i j) :=
      fun q ↦ by
        simpa using (congr_fun (congr_fun (TauCeti.hermitianBasis s q).property.star_eq j) i).symm
    simp_rw [hconj] at h2
    have hre0 : (2 : ℂ) • ∑ q ∈ S, ((TauCeti.hermitianBasis s q).val i j).re • f q = 0 := by
      rw [Finset.smul_sum]; refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans
        (show ∑ q ∈ S, ((TauCeti.hermitianBasis s q).val i j +
            star ((TauCeti.hermitianBasis s q).val i j)) • f q = 0 by
          simp_rw [add_smul, Finset.sum_add_distrib, h1, h2, add_zero])
      rw [← algebraMap_smul ℂ (((TauCeti.hermitianBasis s q).val i j).re), smul_smul]
      congr 1; apply Complex.ext <;> simp; ring
    have him0 : (2 * Complex.I : ℂ) •
        ∑ q ∈ S, ((TauCeti.hermitianBasis s q).val i j).im • f q = 0 := by
      rw [Finset.smul_sum]; refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans
        (show ∑ q ∈ S, ((TauCeti.hermitianBasis s q).val i j -
            star ((TauCeti.hermitianBasis s q).val i j)) • f q = 0 by
          simp_rw [sub_smul, Finset.sum_sub_distrib, h1, h2, sub_zero])
      rw [← algebraMap_smul ℂ (((TauCeti.hermitianBasis s q).val i j).im), smul_smul]
      congr 1; apply Complex.ext <;> simp; ring
    exact ⟨(smul_eq_zero.mp hre0).resolve_left two_ne_zero,
      (smul_eq_zero.mp him0).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)⟩
  have hcoord : ∀ q,
      TauCeti.hermitianCoordinates s (TauCeti.hermitianBasis s q) = Pi.single q (1 : ℝ) :=
    fun q ↦ by rw [TauCeti.hermitianBasis_apply, ContinuousLinearEquiv.apply_symm_apply]
  rcases p with ⟨p₁, p₂⟩
  have hextract : ∀ (g : Fin s × Fin s → ℝ), (∑ q ∈ S, g q • f q = 0) →
      (∀ q, g q = if q = (p₁, p₂) then 1 else 0) → f (p₁, p₂) = 0 := fun g hg hgt ↦ by
    simp_rw [hgt] at hg
    rw [Finset.sum_eq_single (p₁, p₂) (fun _ _ hqp ↦ by simp [hqp]) (fun h' ↦ absurd hp h')] at hg
    simpa using hg
  rcases le_or_gt p₁ p₂ with hle | hgt
  · refine hextract _ (hself p₁ p₂).1 fun q ↦ ?_
    have := congr_fun (hcoord q) (p₁, p₂)
    rw [TauCeti.hermitianCoordinates_apply_of_le s _ hle, Pi.single_apply] at this
    simpa [eq_comm] using this
  · refine hextract _ (hself p₂ p₁).2 fun q ↦ ?_
    have := congr_fun (hcoord q) (p₁, p₂)
    rw [TauCeti.hermitianCoordinates_apply_of_gt s _ hgt, Pi.single_apply] at this
    simpa [eq_comm] using this
/-- Canonical real linear equivalence
`HermitianMat d ⊗[ℝ] HermitianMat s ≃ₗ[ℝ] HermitianMat (d * s)`. -/
def hermitianTensorEquiv (d s : ℕ) :
    (HermitianMat d ⊗[ℝ] HermitianMat s) ≃ₗ[ℝ] HermitianMat (d * s) :=
  have hinj : Function.Injective (TensorProduct.lift (hermitianKroneckerBilin d s)) := by
    rw [injective_iff_map_eq_zero]; intro z hz
    let e := TensorProduct.equivFinsuppOfBasisRight (M := HermitianMat d)
      (TauCeti.hermitianBasis s)
    let c := e z
    have hz_eq : z = c.sum fun p A ↦ A ⊗ₜ[ℝ] TauCeti.hermitianBasis s p := by
      have h := e.symm_apply_apply z
      rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply] at h; exact h.symm
    suffices hc : c = 0 by rw [hz_eq, hc, Finsupp.sum_zero_index]
    ext p : 1; simp only [FunLike.coe_zero, Pi.zero_apply]
    by_cases hp : p ∈ c.support
    · ext i₁ j₁
      exact eq_zero_of_sum_hermitianBasis_smul (M := ℂ) (f := fun q ↦ (c q).val i₁ j₁)
        (fun i₂ j₂ ↦ by
          have hval := congr_fun (congr_fun (congr_arg Subtype.val hz)
            (finProdFinEquiv (i₁, i₂))) (finProdFinEquiv (j₁, j₂))
          rw [hz_eq, Finsupp.sum, map_sum, val_finset_sum_hermitian, Matrix.sum_apply] at hval
          simp only [TensorProduct.lift.tmul, hermitianKroneckerBilin, LinearMap.mk₂_apply,
            reindex_kronecker_apply] at hval
          simpa only [smul_eq_mul, ZeroMemClass.coe_zero, Matrix.zero_apply] using
            (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans hval) hp
    · exact Finsupp.notMem_support_iff.mp hp
  have hdim : Module.finrank ℝ (HermitianMat d ⊗[ℝ] HermitianMat s) =
      Module.finrank ℝ (HermitianMat (d * s)) := by
    rw [Module.finrank_tensorProduct, TauCeti.finrank_hermitianMatrix,
      TauCeti.finrank_hermitianMatrix, TauCeti.finrank_hermitianMatrix, mul_pow]
  LinearEquiv.ofBijective (TensorProduct.lift (hermitianKroneckerBilin d s)) <| by
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
@[simp, grind =] lemma hermitianTensorEquiv_tmul {d s : ℕ} (A : HermitianMat d)
    (B : HermitianMat s) :
    (hermitianTensorEquiv d s (A ⊗ₜ[ℝ] B)).val =
      (A.val ⊗ₖ B.val).reindex finProdFinEquiv finProdFinEquiv := rfl
private lemma reindex_mul_reindex_eq {m n p m' n' p' R : Type*} [Fintype n] [Fintype n']
    [AddCommMonoid R] [Mul R] (e₁ : m ≃ m') (e₂ : n ≃ n') (e₃ : p ≃ p')
    (A : Matrix m n R) (B : Matrix n p R) :
    A.reindex e₁ e₂ * B.reindex e₂ e₃ = (A * B).reindex e₁ e₃ := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
/-- `hermitianTensorEquiv` intertwines `lTensor _ (hermitianCongr V)` with `1 ⊗ₖ V`. -/
lemma hermitianTensorEquiv_lTensor_congr {d s t : ℕ} (V : Matrix (Fin s) (Fin t) ℂ)
    (a : HermitianMat d ⊗[ℝ] HermitianMat s) :
    hermitianTensorEquiv d t (LinearMap.lTensor (HermitianMat d) (Matrix.hermitianCongr V) a) =
      Matrix.hermitianCongr
        (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V).reindex finProdFinEquiv finProdFinEquiv)
        (hermitianTensorEquiv d s a) := by
  induction a using TensorProduct.inductionOn with
  | tmul A B =>
    ext p q
    simp only [LinearMap.lTensor_tmul, hermitianTensorEquiv_tmul, Matrix.hermitianCongr_apply,
      Matrix.conjTranspose_reindex, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    have hmul : (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Vᴴ).reindex finProdFinEquiv finProdFinEquiv) *
          ((A.val ⊗ₖ B.val).reindex finProdFinEquiv finProdFinEquiv) *
          (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V).reindex finProdFinEquiv finProdFinEquiv) =
        (A.val ⊗ₖ (Vᴴ * B.val * V)).reindex finProdFinEquiv finProdFinEquiv := by
      rw [reindex_mul_reindex_eq, reindex_mul_reindex_eq,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    exact congr_fun (congr_fun hmul.symm p) q
  | add x y hx hy => simp [hx, hy]
/-- The canonical matrix operator system `P^d` on `HermitianMat d`. -/
def matrixOpSys (d : ℕ) : MatrixOrder (HermitianMat d) where
  cone s := (Matrix.psdCone (d * s)).comap (hermitianTensorEquiv d s).toLinearMap
  isProper s := by
    rw [show (Matrix.psdCone (d * s)).comap (hermitianTensorEquiv d s).toLinearMap =
        (Matrix.psdCone (d * s)).map (hermitianTensorEquiv d s).symm.toLinearMap by
      ext a; simp only [PointedCone.mem_comap, PointedCone.mem_map, LinearEquiv.coe_toLinearMap]
      exact ⟨fun ha ↦ ⟨hermitianTensorEquiv d s a, ha, by simp⟩,
        fun ⟨b, hb, hba⟩ ↦ by simpa [← hba] using hb⟩]
    exact (isProperCone_psdCone (d * s)).map_linearEquiv (hermitianTensorEquiv d s).symm
  congr_mem V a ha := by
    change (hermitianTensorEquiv d _ (LinearMap.lTensor _
      (Matrix.hermitianCongr V) a)).val.PosSemidef
    rw [hermitianTensorEquiv_lTensor_congr]; exact Matrix.hermitianCongr_mem_psdCone _ ha
@[simp, grind =] lemma mem_matrixOpSys_cone {d s : ℕ} {a : HermitianMat d ⊗[ℝ] HermitianMat s} :
    a ∈ (matrixOpSys d).cone s ↔ (hermitianTensorEquiv d s a).val.PosSemidef := Iff.rfl
@[simp] lemma baseCone_matrixOpSys (d : ℕ) : (matrixOpSys d).baseCone = Matrix.psdCone d := by
  ext A; simp only [MatrixOrder.mem_baseCone, mem_matrixOpSys_cone, hermitianTensorEquiv_tmul,
    HermitianMat.val_one, Matrix.mem_psdCone]
  let e : Fin (d * 1) ≃ Fin d := finProdFinEquiv.symm.trans (Equiv.prodUnique (Fin d) (Fin 1))
  rw [show ((A.val ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)).reindex
      finProdFinEquiv finProdFinEquiv) = A.val.submatrix e e by
    ext p q; have hp : (finProdFinEquiv.symm p).2 = 0 := Subsingleton.elim _ 0
    have hq : (finProdFinEquiv.symm q).2 = 0 := Subsingleton.elim _ 0
    simp only [e, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Equiv.trans_apply, Equiv.prodUnique_apply]; rw [hp, hq]; simp]
  exact Matrix.posSemidef_submatrix_equiv e
section BoundedOpSys
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- Block operator on `PiLp 2 (fun _ : Fin s ↦ H)` formed by Kronecker product with a matrix. -/
def blockCLMOfMat {s : ℕ} (T : H →L[ℂ] H) (A : Matrix (Fin s) (Fin s) ℂ) :
    PiLp 2 (fun _ : Fin s ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin s ↦ H) :=
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin s ↦ H)
  e.symm.toContinuousLinearMap.comp <| ContinuousLinearMap.pi fun i ↦ ∑ j : Fin s,
    (A i j • T).comp ((ContinuousLinearMap.proj (R := ℂ) j).comp e.toContinuousLinearMap)
@[simp] lemma blockCLMOfMat_apply {s : ℕ} (T : H →L[ℂ] H) (A : Matrix (Fin s) (Fin s) ℂ)
    (ξ : PiLp 2 (fun _ : Fin s ↦ H)) (i : Fin s) :
    blockCLMOfMat H T A ξ i = ∑ j : Fin s, A i j • T (ξ j) := by simp [blockCLMOfMat]
variable [CompleteSpace H]
/-- Bilinear operator-matrix evaluation `(T, A) ↦ T ⊗ A` on `PiLp 2 (fun _ : Fin s ↦ H)`. -/
def boundedBlockEval (s : ℕ) :
    (selfAdjoint (H →L[ℂ] H) ⊗[ℝ] HermitianMat s) →ₗ[ℝ]
      (PiLp 2 (fun _ : Fin s ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin s ↦ H)) :=
  TensorProduct.lift <| LinearMap.mk₂ ℝ (fun T A ↦ blockCLMOfMat H T.val A.val)
    (fun _ _ _ ↦ by ext ξ i; simp [Finset.sum_add_distrib])
    (fun r T A ↦ by
      ext ξ i; simp only [blockCLMOfMat_apply, smul_apply, WithLp.ofLp_smul, Pi.smul_apply]
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _)
    (fun _ _ _ ↦ by ext ξ i; simp [add_smul, Finset.sum_add_distrib])
    (fun r T A ↦ by
      ext ξ i; simp only [blockCLMOfMat_apply, smul_apply, WithLp.ofLp_smul, Pi.smul_apply]
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
        change ((r : ℝ) • A.val i _) • T.val _ = r • A.val i _ • T.val _
        rw [Complex.real_smul, mul_smul, Complex.coe_smul])
@[simp, grind =] lemma boundedBlockEval_tmul_apply {s : ℕ} (T : selfAdjoint (H →L[ℂ] H))
    (A : HermitianMat s) (ξ : PiLp 2 (fun _ : Fin s ↦ H)) (i : Fin s) :
    boundedBlockEval H s (T ⊗ₜ[ℝ] A) ξ i = ∑ j : Fin s, A.val i j • T.val (ξ j) :=
  blockCLMOfMat_apply H T.val A.val ξ i
private lemma boundedBlockEval_isSelfAdjoint {s : ℕ}
    (a : selfAdjoint (H →L[ℂ] H) ⊗[ℝ] HermitianMat s) : IsSelfAdjoint (boundedBlockEval H s a) := by
  induction a using TensorProduct.inductionOn with
  | tmul T A =>
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, eq_comm,
      ContinuousLinearMap.eq_adjoint_iff]
    intro η ξ; simp only [PiLp.inner_apply, boundedBlockEval_tmul_apply, inner_sum, sum_inner]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hT : ContinuousLinearMap.adjoint T.val = T.val := by
      rw [← ContinuousLinearMap.star_eq_adjoint]; exact T.property.star_eq
    have hA : starRingEnd ℂ (A.val j i) = A.val i j := by
      simpa using congr_fun (congr_fun A.property.star_eq i) j
    rw [inner_smul_left, inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left T.val, hT, hA]
  | add x y hx hy => rw [LinearMap.map_add]; exact hx.add hy
private lemma inner_self_im_eq_zero_of_isSelfAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {L : E →L[ℂ] E} (hL : IsSelfAdjoint L) (ξ : E) :
    (⟪L ξ, ξ⟫_ℂ).im = 0 := by
  have hsymm : ContinuousLinearMap.adjoint L = L := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact hL.star_eq
  have := congr_arg Complex.im (show starRingEnd ℂ ⟪L ξ, ξ⟫_ℂ = ⟪L ξ, ξ⟫_ℂ by
    rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, hsymm])
  simp only [Complex.conj_im] at this; linarith
private lemma boundedBlockEval_injective (s : ℕ) : Function.Injective (boundedBlockEval H s) := by
  intro a₁ a₂ ha
  let e := TensorProduct.equivFinsuppOfBasisRight (M := selfAdjoint (H →L[ℂ] H))
    (TauCeti.hermitianBasis s)
  let c₁ := e a₁; let c₂ := e a₂
  apply e.injective; ext p : 1
  by_cases hp : p ∈ c₁.support ∪ c₂.support
  · refine sub_eq_zero.mp <| Subtype.ext <| eq_zero_of_sum_hermitianBasis_smul (M := H →L[ℂ] H)
      (S := c₁.support ∪ c₂.support) (f := fun q ↦ (c₁ q).val - (c₂ q).val) (fun i j ↦ ?_) hp
    ext v
    let ξ : PiLp 2 (fun _ : Fin s ↦ H) := WithLp.toLp 2 (Pi.single (M := fun _ : Fin s ↦ H) j v)
    have hact : ∀ (a : selfAdjoint (H →L[ℂ] H) ⊗[ℝ] HermitianMat s)
        (S : Finset (Fin s × Fin s)), (e a).support ⊆ S →
        boundedBlockEval H s a ξ i =
          ∑ q ∈ S, (TauCeti.hermitianBasis s q).val i j • (e a q).val v := by
      intro a S hS
      have hsum_a : a = ∑ q ∈ S, e a q ⊗ₜ[ℝ] TauCeti.hermitianBasis s q := by
        conv_lhs => rw [← e.symm_apply_apply a, TensorProduct.equivFinsuppOfBasisRight_symm_apply]
        exact Finset.sum_subset hS fun q _ hq ↦ by
          rw [Finsupp.notMem_support_iff.mp hq]; exact TensorProduct.zero_tmul _ _
      have hmap_sum : ∀ (T : Finset (Fin s × Fin s)) (g : (Fin s × Fin s) → _),
          boundedBlockEval H s (∑ q ∈ T, g q) = ∑ q ∈ T, boundedBlockEval H s (g q) := fun T g ↦
        T.induction_on (by rw [Finset.sum_empty, Finset.sum_empty, LinearMap.map_zero])
          fun x t hx ih ↦ by rw [Finset.sum_insert hx, Finset.sum_insert hx, LinearMap.map_add, ih]
      conv_lhs => rw [hsum_a]
      rw [hmap_sum]; simp only [FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum,
        boundedBlockEval_tmul_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_eq_single j
        (fun k _ hk ↦ by simp only [ξ, Pi.single_eq_of_ne hk, map_zero, smul_zero])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp only [ξ, Pi.single_eq_same]
    have h1 := hact a₁ (c₁.support ∪ c₂.support) Finset.subset_union_left
    have h2 := hact a₂ (c₁.support ∪ c₂.support) Finset.subset_union_right
    have hlhs : (∑ q ∈ c₁.support ∪ c₂.support,
        (TauCeti.hermitianBasis s q).val i j • ((c₁ q).val - (c₂ q).val)) v =
        ∑ q ∈ c₁.support ∪ c₂.support,
          (TauCeti.hermitianBasis s q).val i j • ((c₁ q).val v - (c₂ q).val v) := by
      rw [FunLike.coe_sum, Finset.sum_apply]; rfl
    rw [hlhs, show ∑ q ∈ c₁.support ∪ c₂.support,
        (TauCeti.hermitianBasis s q).val i j • ((c₁ q).val v - (c₂ q).val v) = 0 by
      simp_rw [smul_sub, Finset.sum_sub_distrib, sub_eq_zero]; rw [← h1, ← h2, ha]]; rfl
  · rw [Finsupp.notMem_support_iff.mp fun h ↦ hp (Finset.mem_union_left _ h),
      Finsupp.notMem_support_iff.mp fun h ↦ hp (Finset.mem_union_right _ h)]
/-- The canonical Hilbert-space operator system `P_H` on `selfAdjoint (H →L[ℂ] H)`. -/
def boundedOpSys : MatrixOrder (selfAdjoint (H →L[ℂ] H)) where
  cone s :=
    { carrier := {a | (boundedBlockEval H s a).IsPositive}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, LinearMap.map_zero]; exact ContinuousLinearMap.isPositive_zero
      add_mem' ha hb := by
        rw [Set.mem_ofPred_eq, LinearMap.map_add]; exact ContinuousLinearMap.IsPositive.add ha hb
      smul_mem' c a ha := by
        change (boundedBlockEval H s ((c : ℝ) • a)).IsPositive
        rw [LinearMap.map_smul, ContinuousLinearMap.isPositive_iff_complex]; intro ξ
        have hξ := (ContinuousLinearMap.isPositive_iff_complex _).mp ha ξ
        rw [show ⟪((c : ℝ) • boundedBlockEval H s a) ξ, ξ⟫_ℂ =
            (((c : ℝ) * (⟪boundedBlockEval H s a ξ, ξ⟫_ℂ).re : ℝ) : ℂ) by
          rw [smul_apply, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, ← hξ.1]
          push_cast; rfl]
        simp only [RCLike.re_to_complex, Complex.ofReal_re]
        exact ⟨trivial, mul_nonneg c.val_nonneg hξ.2⟩ }
  isProper s := by
    refine ⟨fun a ha hna ↦ ?_, ?_, ?_⟩
    · have hle1 : (0 : PiLp 2 (fun _ : Fin s ↦ H) →L[ℂ] _) ≤ boundedBlockEval H s a :=
        ContinuousLinearMap.nonneg_iff_isPositive.mpr ha
      have hle2 : boundedBlockEval H s a ≤ 0 := by
        rw [ContinuousLinearMap.le_def, zero_sub]
        have hna' : (boundedBlockEval H s (-a)).IsPositive := hna; rwa [LinearMap.map_neg] at hna'
      exact boundedBlockEval_injective H s
        (by rw [LinearMap.map_zero]; exact le_antisymm hle2 hle1)
    · let _ : TopologicalSpace (selfAdjoint (H →L[ℂ] H) ⊗[ℝ] HermitianMat s) :=
        TauCeti.finestLocallyConvexTopology _
      let evalForm (ξ : PiLp 2 (fun _ : Fin s ↦ H)) :
          (selfAdjoint (H →L[ℂ] H) ⊗[ℝ] HermitianMat s) →ₗ[ℝ] ℝ :=
        { toFun a := (⟪boundedBlockEval H s a ξ, ξ⟫_ℂ).re
          map_add' a b := by rw [LinearMap.map_add, add_apply, inner_add_left, Complex.add_re]
          map_smul' r a := by
            rw [LinearMap.map_smul, smul_apply, ← Complex.coe_smul, inner_smul_left,
              Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; simp }
      change IsClosed {a | (boundedBlockEval H s a).IsPositive}
      rw [show {a : selfAdjoint (H →L[ℂ] H) ⊗[ℝ] HermitianMat s |
            (boundedBlockEval H s a).IsPositive} =
          ⋂ ξ : PiLp 2 (fun _ : Fin s ↦ H), (evalForm ξ) ⁻¹' Set.Ici 0 by
        ext a; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Ici,
          ContinuousLinearMap.isPositive_iff_complex, evalForm, LinearMap.coe_mk, AddHom.coe_mk]
        exact ⟨fun h ξ ↦ (h ξ).2, fun h ξ ↦ ⟨Complex.ext rfl (by simp
          [inner_self_im_eq_zero_of_isSelfAdjoint (boundedBlockEval_isSelfAdjoint H a) ξ]), h ξ⟩⟩]
      exact isClosed_iInter fun ξ ↦
        isClosed_Ici.preimage (continuous_linearMap_finestLocallyConvexTopology (evalForm ξ))
    · let oneH : selfAdjoint (H →L[ℂ] H) := ⟨ContinuousLinearMap.id ℂ H, by
        change ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ H) = _
        exact ContinuousLinearMap.adjoint_id⟩
      refine ⟨oneH ⊗ₜ[ℝ] HermitianMat.one s, ?_⟩
      rw [mem_interior_finestLocallyConvexTopology_iff_algebraicCore (PointedCone.convex _)]
      intro x; let L := boundedBlockEval H s x
      refine ⟨(‖L‖ + 1)⁻¹, inv_pos.mpr (by positivity), ?_⟩
      change (boundedBlockEval H s (oneH ⊗ₜ[ℝ] HermitianMat.one s + (‖L‖ + 1)⁻¹ • x)).IsPositive
      rw [LinearMap.map_add, LinearMap.map_smul, ContinuousLinearMap.isPositive_iff_complex]
      intro ξ
      have h1 : boundedBlockEval H s (oneH ⊗ₜ[ℝ] HermitianMat.one s) ξ = ξ := by
        ext i; simp [boundedBlockEval_tmul_apply, oneH, Matrix.one_apply]
      have himL : (⟪L ξ, ξ⟫_ℂ).im = 0 :=
        inner_self_im_eq_zero_of_isSelfAdjoint (boundedBlockEval_isSelfAdjoint H x) ξ
      have hbound : |(⟪L ξ, ξ⟫_ℂ).re| ≤ ‖L‖ * ‖ξ‖ ^ 2 := calc
        |(⟪L ξ, ξ⟫_ℂ).re| ≤ ‖⟪L ξ, ξ⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖L ξ‖ * ‖ξ‖ := norm_inner_le_norm _ _
        _ ≤ (‖L‖ * ‖ξ‖) * ‖ξ‖ := mul_le_mul_of_nonneg_right (L.le_opNorm ξ) (norm_nonneg _)
        _ = ‖L‖ * ‖ξ‖ ^ 2 := by ring
      rw [show ⟪(boundedBlockEval H s (oneH ⊗ₜ[ℝ] HermitianMat.one s) +
            (‖L‖ + 1)⁻¹ • L) ξ, ξ⟫_ℂ =
          ((‖ξ‖ ^ 2 + (‖L‖ + 1)⁻¹ * (⟪L ξ, ξ⟫_ℂ).re : ℝ) : ℂ) by
        rw [add_apply, smul_apply, h1, inner_add_left, ← Complex.coe_smul, inner_smul_left,
          Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
        apply Complex.ext <;> simp [himL]]
      simp only [RCLike.re_to_complex, Complex.ofReal_re]; refine ⟨trivial, ?_⟩
      have hpos : 0 < ‖L‖ + 1 := by positivity
      have hstep : -((‖L‖ + 1)⁻¹ * (‖L‖ * ‖ξ‖ ^ 2)) ≤ (‖L‖ + 1)⁻¹ * (⟪L ξ, ξ⟫_ℂ).re := by
        have := neg_abs_le (⟪L ξ, ξ⟫_ℂ).re; nlinarith [inv_pos.mpr hpos]
      have hle1 : (‖L‖ + 1)⁻¹ * ‖L‖ ≤ 1 := by rw [inv_mul_le_iff₀ hpos, mul_one]; linarith
      nlinarith [sq_nonneg ‖ξ‖]
  congr_mem {s t} V a ha := by
    change (boundedBlockEval H t (LinearMap.lTensor _ (Matrix.hermitianCongr V) a)).IsPositive
    have ha' : (boundedBlockEval H s a).IsPositive := ha
    rw [ContinuousLinearMap.isPositive_iff_complex] at ha' ⊢; intro ξ
    let η : PiLp 2 (fun _ : Fin s ↦ H) := WithLp.toLp 2 fun k ↦ ∑ j : Fin t, V k j • ξ j
    have hid : ∀ b : selfAdjoint (H →L[ℂ] H) ⊗[ℝ] HermitianMat s,
        ⟪boundedBlockEval H t (LinearMap.lTensor _ (Matrix.hermitianCongr V) b) ξ, ξ⟫_ℂ =
          ⟪boundedBlockEval H s b η, η⟫_ℂ := fun b ↦ by
      induction b using TensorProduct.inductionOn with
      | tmul T A =>
        simp only [LinearMap.lTensor_tmul, PiLp.inner_apply, boundedBlockEval_tmul_apply,
          Matrix.hermitianCongr_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          sum_inner, inner_sum, inner_smul_left, inner_smul_right, η, map_sum, map_smul, map_mul]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext i; arg 2; ext l; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Complex.star_def, starRingEnd_self_apply]; ring
      | add x y hx hy => rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add,
          add_apply, add_apply, inner_add_left, inner_add_left, hx, hy]
    rw [hid a]; exact ha' η
@[simp, grind =] lemma mem_boundedOpSys_cone {s : ℕ}
    {a : selfAdjoint (H →L[ℂ] H) ⊗[ℝ] HermitianMat s} :
    a ∈ (boundedOpSys H).cone s ↔ (boundedBlockEval H s a).IsPositive := Iff.rfl
end BoundedOpSys
end CanonicalOperatorSystems
/-! ### Section 5: Dual Operator System and Choi–Jamiołkowski Identification -/
section ChoiJamiolkowski
/-- Canonical real linear equivalence
`Module.Dual ℝ (X ⊗[ℝ] HermitianMat s) ≃ₗ[ℝ] (X →ₗ[ℝ] HermitianMat s)`. -/
def dualTensorEquiv (X : Type*) [AddCommGroup X] [Module ℝ X] (s : ℕ) :
    Module.Dual ℝ (X ⊗[ℝ] HermitianMat s) ≃ₗ[ℝ] (X →ₗ[ℝ] HermitianMat s) :=
  (TensorProduct.lift.equiv (RingHom.id ℝ) X (HermitianMat s) ℝ).symm.trans
    (LinearEquiv.congrRight (hermitianTransposePairingEquiv s).symm)
@[simp, grind =] lemma dualTensorEquiv_symm_tmul {X : Type*} [AddCommGroup X] [Module ℝ X]
    {s : ℕ} (φ : X →ₗ[ℝ] HermitianMat s) (x : X) (M : HermitianMat s) :
    (dualTensorEquiv X s).symm φ (x ⊗ₜ[ℝ] M) = ((φ x).val * M.valᵀ).trace.re :=
  hermitianTransposePairing_apply (φ x) M
/-- Pairing `dualTensorEquiv X s f x` with `M` via the transposed trace pairing recovers
`f (x ⊗ₜ M)`. -/
lemma hermitianTransposePairing_dualTensorEquiv {X : Type*} [AddCommGroup X]
    [Module ℝ X] {s : ℕ} (f : Module.Dual ℝ (X ⊗[ℝ] HermitianMat s)) (x : X)
    (M : HermitianMat s) :
    hermitianTransposePairing s (dualTensorEquiv X s f x) M = f (x ⊗ₜ[ℝ] M) := by
  have h := LinearMap.congr_fun ((dualTensorEquiv X s).symm_apply_apply f) (x ⊗ₜ[ℝ] M)
  rw [dualTensorEquiv_symm_tmul, ← hermitianTransposePairing_apply] at h; exact h
/-- Evaluating `hermitianTensorEquiv s s (matrixAmplify φ s a)` on the maximally entangled vector
`e = ∑ k, e_k ⊗ e_k` reproduces `(dualTensorEquiv X s).symm φ a`. -/
theorem re_dotProduct_maxEntangled_eq_dualTensorEquiv_symm (X : Type*) [AddCommGroup X]
    [Module ℝ X] {s : ℕ} (φ : X →ₗ[ℝ] HermitianMat s) (a : X ⊗[ℝ] HermitianMat s) :
    let e : Fin (s * s) → ℂ := fun p ↦
      if (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm p).2 then 1 else 0
    (star e ⬝ᵥ ((hermitianTensorEquiv s s (matrixAmplify φ s a)).val *ᵥ e)).re =
      (dualTensorEquiv X s).symm φ a := by
  intro e; induction a using TensorProduct.inductionOn with
  | tmul x M =>
    simp only [matrixAmplify_tmul, hermitianTensorEquiv_tmul, dualTensorEquiv_symm_tmul,
      Matrix.mulVec, dotProduct, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.transpose_apply]
    rw [← (finProdFinEquiv (m := s) (n := s)).sum_comp]
    simp_rw [← (finProdFinEquiv (m := s) (n := s)).sum_comp]
    simp only [Pi.star_apply, e, Equiv.symm_apply_apply, apply_ite star, star_one, star_zero,
      reindex_kronecker_apply, Fintype.sum_prod_type]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun _ _ hk ↦ by simp [hk.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte, one_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j (fun _ _ hk ↦ by simp [hk.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  | add x y hx hy =>
    simp only [map_add, Submodule.coe_add, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    rw [hx, hy]
/-- Positivity of `matrixAmplify φ s a` implies `0 ≤ (dualTensorEquiv X s).symm φ a`. -/
theorem dualTensorEquiv_symm_nonneg_of_posSemidef (X : Type*) [AddCommGroup X] [Module ℝ X]
    {s : ℕ} (φ : X →ₗ[ℝ] HermitianMat s) {a : X ⊗[ℝ] HermitianMat s}
    (h : (hermitianTensorEquiv s s (matrixAmplify φ s a)).val.PosSemidef) :
    0 ≤ (dualTensorEquiv X s).symm φ a := by
  rw [← re_dotProduct_maxEntangled_eq_dualTensorEquiv_symm X φ a]; exact h.re_dotProduct_nonneg _
/-- **Abstract Choi–Jamiołkowski Identification** (`(S^\vee)_s = CP(S, P^s)`). -/
theorem MatrixOrder.dualTensorEquiv_symm_mem_dual_iff {X : Type*} [AddCommGroup X] [Module ℝ X]
    (S : MatrixOrder X) (s : ℕ) (φ : X →ₗ[ℝ] HermitianMat s) :
    (dualTensorEquiv X s).symm φ ∈
        PointedCone.dual (Module.Dual.eval ℝ (X ⊗[ℝ] HermitianMat s)) (S.cone s : Set _) ↔
      S.IsCompletelyPositive (matrixOpSys s) φ := by
  refine ⟨fun hφ t a ha ↦ ?_, fun hcp a ha ↦
    dualTensorEquiv_symm_nonneg_of_posSemidef X φ (hcp s a ha)⟩
  rw [mem_matrixOpSys_cone]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hermitianTensorEquiv s t (matrixAmplify φ t a)).property fun v ↦ ?_
  let V : Matrix (Fin t) (Fin s) ℂ := Matrix.of fun j i ↦ v (finProdFinEquiv (i, j))
  have hV_eq : ∀ b : X ⊗[ℝ] HermitianMat t,
      (star v ⬝ᵥ ((hermitianTensorEquiv s t (matrixAmplify φ t b)).val *ᵥ v)).re =
        (dualTensorEquiv X s).symm φ (LinearMap.lTensor X (Matrix.hermitianCongr V) b) := fun b ↦ by
    induction b using TensorProduct.inductionOn with
    | tmul x B =>
      simp only [LinearMap.lTensor_tmul, dualTensorEquiv_symm_tmul, Matrix.hermitianCongr_apply,
        matrixAmplify_tmul, hermitianTensorEquiv_tmul, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        dotProduct, Matrix.mulVec, V]
      rw [← (finProdFinEquiv (m := s) (n := t)).sum_comp]
      simp_rw [← (finProdFinEquiv (m := s) (n := t)).sum_comp]
      simp only [Pi.star_apply, reindex_kronecker_apply, Fintype.sum_prod_type]
      congr 1; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    | add x y hx hy =>
      simp only [map_add, Submodule.coe_add, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
      rw [hx, hy]
  exact Complex.nonneg_iff.mpr ⟨by rw [hV_eq a]; exact hφ (S.congr_mem V ha),
    (hermitian_dotProduct_mulVec_im_zero
      (hermitianTensorEquiv s t (matrixAmplify φ t a)).property v).symm⟩
end ChoiJamiolkowski
/-! ### Section 6: Order Units, Pullback Operator Systems, and Arveson's Extension Theorem -/
section PullbackAndArveson
variable {Z Y : Type*} [AddCommGroup Z] [Module ℝ Z] [AddCommGroup Y] [Module ℝ Y]
/-- Order-unit lifting: `e ∈ interior (T.baseCone)` implies `e ⊗ₜ 1_t ∈ interior (T.cone t)`. -/
theorem MatrixOrder.orderUnit_tmul_one_mem_interior (T : MatrixOrder Y) {e : Y}
    (he : e ∈ @interior Y (TauCeti.finestLocallyConvexTopology Y) (T.baseCone : Set Y)) (t : ℕ) :
    e ⊗ₜ[ℝ] HermitianMat.one t ∈
      @interior (Y ⊗[ℝ] HermitianMat t)
        (TauCeti.finestLocallyConvexTopology (Y ⊗[ℝ] HermitianMat t)) (T.cone t : Set _) :=
  orderUnit_tmul_one_mem_interior_of_pos_tmul he fun y B hy hB ↦ by
    obtain ⟨m, V, hV⟩ := (Matrix.posSemidef_iff_eq_sum_congr_one B.val).mp hB
    rw [show B = ∑ k : Fin m, Matrix.hermitianCongr (V k) (HermitianMat.one 1) by
      ext i j; rw [val_finset_sum_hermitian]; simp [hV, Matrix.sum_apply], TensorProduct.tmul_sum]
    exact (T.cone t).sum_mem fun k _ ↦ T.congr_mem (V k) (MatrixOrder.mem_baseCone.mp hy)
/-- Pullback operator system `γ⁻¹[T]` along injective `γ : Z →ₗ[ℝ] Y` meeting `T.baseCone`. -/
def MatrixOrder.comap (T : MatrixOrder Y) (γ : Z →ₗ[ℝ] Y) (hγ_inj : Function.Injective γ)
    (hγ_int : ∃ z : Z, γ z ∈ @interior Y (TauCeti.finestLocallyConvexTopology Y)
      (T.baseCone : Set Y)) : MatrixOrder Z where
  cone s := (T.cone s).comap (matrixAmplify γ s)
  isProper s := by
    let _ : TopologicalSpace (Z ⊗[ℝ] HermitianMat s) := TauCeti.finestLocallyConvexTopology _
    let _ : TopologicalSpace (Y ⊗[ℝ] HermitianMat s) := TauCeti.finestLocallyConvexTopology _
    refine ⟨fun a ha hna ↦ matrixAmplify_injective hγ_inj s
        (by simpa using (T.isProper s).1 (matrixAmplify γ s a) ha (by simpa using hna)),
      (T.isProper s).2.1.preimage
        (continuous_linearMap_finestLocallyConvexTopology (matrixAmplify γ s)), ?_⟩
    obtain ⟨z₀, hz₀⟩ := hγ_int
    exact ⟨z₀ ⊗ₜ[ℝ] HermitianMat.one s,
      interior_maximal (preimage_mono interior_subset) (isOpen_interior.preimage
        (continuous_linearMap_finestLocallyConvexTopology (matrixAmplify γ s)))
        (T.orderUnit_tmul_one_mem_interior hz₀ s)⟩
  congr_mem V a ha := by
    change matrixAmplify γ _ (LinearMap.lTensor Z (Matrix.hermitianCongr V) a) ∈ T.cone _
    simpa only [LinearMap.comp_apply] using
      (LinearMap.congr_fun (matrixAmplify_comp_lTensor_congr γ V) a) ▸ T.congr_mem V ha
@[simp, grind =] lemma MatrixOrder.mem_comap_cone (T : MatrixOrder Y) (γ : Z →ₗ[ℝ] Y)
    (hγ_inj : Function.Injective γ)
    (hγ_int : ∃ z : Z, γ z ∈ @interior Y (TauCeti.finestLocallyConvexTopology Y)
      (T.baseCone : Set Y)) (s : ℕ) (a : Z ⊗[ℝ] HermitianMat s) :
    a ∈ (T.comap γ hγ_inj hγ_int).cone s ↔ matrixAmplify γ s a ∈ T.cone s := Iff.rfl
/-- **Arveson's Extension Theorem for Abstract Operator Systems**. -/
theorem MatrixOrder.exists_isCompletelyPositive_extension (T : MatrixOrder Y) (γ : Z →ₗ[ℝ] Y)
    (hγ_inj : Function.Injective γ)
    (hγ_int : ∃ z : Z, γ z ∈ @interior Y (TauCeti.finestLocallyConvexTopology Y)
      (T.baseCone : Set Y))
    {t : ℕ} (φ : Z →ₗ[ℝ] HermitianMat t)
    (hφ : (T.comap γ hγ_inj hγ_int).IsCompletelyPositive (matrixOpSys t) φ) :
    ∃ ψ : Y →ₗ[ℝ] HermitianMat t, T.IsCompletelyPositive (matrixOpSys t) ψ ∧ ψ.comp γ = φ := by
  let g := matrixAmplify γ t
  let f₀ : Module.Dual ℝ (Z ⊗[ℝ] HermitianMat t) := (dualTensorEquiv Z t).symm φ
  have hf₀_nonneg : ∀ a ∈ (T.comap γ hγ_inj hγ_int).cone t, 0 ≤ f₀ a := fun a ha ↦
    (MatrixOrder.dualTensorEquiv_symm_mem_dual_iff (T.comap γ hγ_inj hγ_int) t φ).mpr hφ ha
  let e_range : (Z ⊗[ℝ] HermitianMat t) ≃ₗ[ℝ] LinearMap.range g :=
    LinearEquiv.ofInjective g (matrixAmplify_injective hγ_inj t)
  let f_pmap : (Y ⊗[ℝ] HermitianMat t) →ₗ.[ℝ] ℝ :=
    ⟨LinearMap.range g, f₀.comp e_range.symm.toLinearMap⟩
  have hnonneg : ∀ x : f_pmap.domain, (x : Y ⊗[ℝ] HermitianMat t) ∈ T.cone t → 0 ≤ f_pmap x := by
    rintro ⟨y, ⟨z, rfl⟩⟩ hyT
    have heq : e_range.symm ⟨g z, LinearMap.mem_range_self g z⟩ = z := e_range.symm_apply_apply z
    change 0 ≤ f₀ (e_range.symm ⟨g z, _⟩); rw [heq]; exact hf₀_nonneg z hyT
  have hdense : ∀ w : Y ⊗[ℝ] HermitianMat t,
      ∃ x : f_pmap.domain, (x : Y ⊗[ℝ] HermitianMat t) + w ∈ T.cone t := by
    obtain ⟨z₀, hz₀⟩ := hγ_int
    have hcore := (mem_interior_finestLocallyConvexTopology_iff_algebraicCore (T.cone t).convex).mp
      (T.orderUnit_tmul_one_mem_interior hz₀ t)
    intro w; obtain ⟨r, hr, hrw⟩ := hcore w
    have hscaled : r⁻¹ • (γ z₀ ⊗ₜ[ℝ] HermitianMat.one t) + w ∈ T.cone t := by
      have := (T.cone t).smul_mem (inv_pos.mpr hr).le hrw
      rwa [smul_add, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at this
    exact ⟨⟨r⁻¹ • (γ z₀ ⊗ₜ[ℝ] HermitianMat.one t),
      ⟨r⁻¹ • (z₀ ⊗ₜ[ℝ] HermitianMat.one t), by simp [g]⟩⟩, hscaled⟩
  obtain ⟨F, hF_eq, hF_pos⟩ := riesz_extension (T.cone t) f_pmap hnonneg hdense
  let ψ : Y →ₗ[ℝ] HermitianMat t := dualTensorEquiv Y t F
  refine ⟨ψ, (MatrixOrder.dualTensorEquiv_symm_mem_dual_iff T t ψ).mp
      (fun a ha ↦ by simpa [ψ] using hF_pos a ha),
    LinearMap.ext fun z ↦ (hermitianTransposePairingEquiv t).injective <| LinearMap.ext fun M ↦ ?_⟩
  simp only [LinearMap.comp_apply, hermitianTransposePairingEquiv_apply]
  have h1 : ((ψ (γ z)).val * M.valᵀ).trace.re = F (γ z ⊗ₜ[ℝ] M) := by
    simpa [ψ, hermitianTransposePairing_apply] using
      hermitianTransposePairing_dualTensorEquiv F (γ z) M
  have h2 : F (g (z ⊗ₜ[ℝ] M)) = f₀ (z ⊗ₜ[ℝ] M) := by
    have heq : e_range.symm ⟨g (z ⊗ₜ[ℝ] M), LinearMap.mem_range_self g (z ⊗ₜ[ℝ] M)⟩ =
        z ⊗ₜ[ℝ] M := e_range.symm_apply_apply _
    simpa [f_pmap, heq] using hF_eq ⟨g (z ⊗ₜ[ℝ] M), LinearMap.mem_range_self g _⟩
  simpa [g, f₀, dualTensorEquiv_symm_tmul] using h1.trans h2
end PullbackAndArveson
/-! ### Section 7: Minimal Operator Systems `C^min` and Generating Set Criterion -/
section MinimalOperatorSystem
variable {X : Type*} [AddCommGroup X] [Module ℝ X]
/-- The minimal operator system `C^min` over a proper cone `C : PointedCone ℝ X`. -/
def minimalOpSys (C : PointedCone ℝ X) (hC : C.IsProperCone) : MatrixOrder X where
  cone s :=
    { carrier := {a | ∀ φ : X →ₗ[ℝ] HermitianMat s,
        (∀ c ∈ C, (φ c).val.PosSemidef) → 0 ≤ (dualTensorEquiv X s).symm φ a}
      zero_mem' _ _ := by simp
      add_mem' ha hb φ hφ := by rw [map_add]; exact add_nonneg (ha φ hφ) (hb φ hφ)
      smul_mem' r _ ha φ hφ := by
        change 0 ≤ (dualTensorEquiv X s).symm φ ((r : ℝ) • _)
        rw [map_smul, smul_eq_mul]; exact mul_nonneg r.val_nonneg (ha φ hφ) }
  isProper s := by
    refine ⟨fun a ha hna ↦ ?_, ?_, ?_⟩
    · let b := TauCeti.hermitianBasis s
      let e := TensorProduct.equivFinsuppOfBasisRight (M := X) b
      let c := e a
      have ha_eq : a = c.sum fun p x ↦ x ⊗ₜ[ℝ] b p := by
        have h := e.symm_apply_apply a
        rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply] at h; exact h.symm
      have hzero_pair : ∀ (f : Module.Dual ℝ X) (B : HermitianMat s),
          f ∈ PointedCone.dual (Module.Dual.eval ℝ X) (C : Set X) → B.val.PosSemidef →
            (dualTensorEquiv X s).symm (f.smulRight B) a = 0 := fun f B hf hB ↦ by
        have hpos : ∀ x ∈ C, ((f.smulRight B) x).val.PosSemidef := fun x hx ↦
          (Matrix.psdCone s).smul_mem (hf hx) hB
        exact le_antisymm (by simpa using hna (f.smulRight B) hpos) (ha (f.smulRight B) hpos)
      suffices hc : c = 0 by rw [ha_eq, hc, Finsupp.sum_zero_index]
      ext p; simp only [FunLike.coe_zero, Pi.zero_apply]
      refine hC.1 (c p)
        ((PointedCone.mem_iff_forall_dual_eval_nonneg hC.2.1 (c p)).mpr fun f hf ↦ ?_)
        ((PointedCone.mem_iff_forall_dual_eval_nonneg hC.2.1 (-(c p))).mpr fun f hf ↦ ?_)
      all_goals
        have hM : ∑ q ∈ c.support, f (c q) • b q = 0 := by
          have hpair0 : ∀ B : HermitianMat s, B.val.PosSemidef →
              hermitianTransposePairing s B (∑ q ∈ c.support, f (c q) • b q) = 0 := fun B hB ↦ by
            have h0 := hzero_pair f B hf hB; rw [ha_eq, Finsupp.sum, map_sum] at h0
            simp only [dualTensorEquiv_symm_tmul, LinearMap.smulRight_apply] at h0
            rw [map_sum]; refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans h0
            rw [map_smul, smul_eq_mul, hermitianTransposePairing_apply]
            change f (c q) * (B.val * (b q).valᵀ).trace.re =
              ((f (c q) • B.val) * (b q).valᵀ).trace.re; simp
          exact (isProperCone_psdCone s).1 _
            ((hermitianMat_posSemidef_iff_forall_pairing _).mpr fun B hB ↦ by
              rw [hermitianTransposePairing_symm, hpair0 B hB])
            ((hermitianMat_posSemidef_iff_forall_pairing _).mpr fun B hB ↦ by
              rw [hermitianTransposePairing_symm, map_neg, hpair0 B hB, neg_zero])
        have hfp : f (c p) = 0 := by
          by_cases hp : p ∈ c.support
          · simpa [hp] using Fintype.linearIndependent_iff.mp b.linearIndependent
              (fun q ↦ if q ∈ c.support then f (c q) else 0)
              (by simpa [Finset.sum_ite_mem] using hM) p
          · simp [Finsupp.notMem_support_iff.mp hp]
        simp [hfp]
    · let _ : TopologicalSpace (X ⊗[ℝ] HermitianMat s) := TauCeti.finestLocallyConvexTopology _
      change IsClosed {a : X ⊗[ℝ] HermitianMat s | ∀ φ : X →ₗ[ℝ] HermitianMat s,
        (∀ c ∈ C, (φ c).val.PosSemidef) → 0 ≤ (dualTensorEquiv X s).symm φ a}
      rw [show {a : X ⊗[ℝ] HermitianMat s | ∀ φ : X →ₗ[ℝ] HermitianMat s,
            (∀ c ∈ C, (φ c).val.PosSemidef) → 0 ≤ (dualTensorEquiv X s).symm φ a} =
          ⋂ φ : {φ : X →ₗ[ℝ] HermitianMat s // ∀ c ∈ C, (φ c).val.PosSemidef},
            ((dualTensorEquiv X s).symm φ.val) ⁻¹' Set.Ici 0 by ext a; simp]
      exact isClosed_iInter fun φ ↦ isClosed_Ici.preimage
        (continuous_linearMap_finestLocallyConvexTopology ((dualTensorEquiv X s).symm φ.val))
    · obtain ⟨e, he⟩ := hC.2.2
      exact ⟨e ⊗ₜ[ℝ] HermitianMat.one s, orderUnit_tmul_one_mem_interior_of_pos_tmul he
        fun x B hx hB φ hφ ↦ by
          rw [dualTensorEquiv_symm_tmul, ← hermitianTransposePairing_apply]
          exact (hermitianMat_posSemidef_iff_forall_pairing _).mp (hφ x hx) B hB⟩
  congr_mem {s t} V a ha φ hφ := by
    let ψ : X →ₗ[ℝ] HermitianMat s := (Matrix.hermitianCongr Vᵀ).comp φ
    have hid : ∀ b : X ⊗[ℝ] HermitianMat s,
        (dualTensorEquiv X t).symm φ (LinearMap.lTensor X (Matrix.hermitianCongr V) b) =
          (dualTensorEquiv X s).symm ψ b := fun b ↦ by
      induction b using TensorProduct.inductionOn with
      | tmul x B =>
        simp only [LinearMap.lTensor_tmul, dualTensorEquiv_symm_tmul, Matrix.hermitianCongr_apply,
          ψ, LinearMap.comp_apply]; congr 1
        rw [show (φ x).val * (Vᴴ * B.val * V)ᵀ = (φ x).val * Vᵀ * B.valᵀ * Vᴴᵀ by
            simp [Matrix.transpose_mul, Matrix.mul_assoc],
          show Vᴴᵀ = Vᵀᴴ by ext i j; simp [Matrix.transpose_apply, Matrix.conjTranspose_apply],
          Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]
      | add x y hx hy => simp [map_add, hx, hy]
    rw [hid a]; exact ha ψ fun c hc ↦ Matrix.hermitianCongr_mem_psdCone Vᵀ (hφ c hc)
@[simp, grind =] lemma mem_minimalOpSys_cone {C : PointedCone ℝ X} (hC : C.IsProperCone)
    {s : ℕ} {a : X ⊗[ℝ] HermitianMat s} :
    a ∈ (minimalOpSys C hC).cone s ↔
      ∀ φ : X →ₗ[ℝ] HermitianMat s, (∀ c ∈ C, (φ c).val.PosSemidef) →
        0 ≤ (dualTensorEquiv X s).symm φ a := Iff.rfl
/-- The level-1 base cone of `minimalOpSys C hC` is `C`. -/
@[simp] theorem baseCone_minimalOpSys (C : PointedCone ℝ X) (hC : C.IsProperCone) :
    (minimalOpSys C hC).baseCone = C := by
  ext x; rw [MatrixOrder.mem_baseCone, mem_minimalOpSys_cone,
    PointedCone.mem_iff_forall_dual_eval_nonneg hC.2.1]
  refine ⟨fun h f hf ↦ ?_, fun h φ hφ ↦ ?_⟩
  · let φ : X →ₗ[ℝ] HermitianMat 1 := TauCeti.hermitianFinOneEquiv.symm.toLinearMap.comp f
    simpa [φ, dualTensorEquiv_symm_tmul, Matrix.trace, Matrix.diag] using h φ fun c hc ↦
      Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (φ c).property fun v ↦ by
        rw [show star v ⬝ᵥ ((φ c).val *ᵥ v) = ((f c : ℝ) : ℂ) * (star (v 0) * v 0) by
          simp [dotProduct, Matrix.mulVec, φ]; ring]
        exact mul_nonneg (by exact_mod_cast hf hc) (star_mul_self_nonneg (v 0))
  · simpa [dualTensorEquiv_symm_tmul, Matrix.trace, Matrix.diag] using
      h (TauCeti.hermitianFinOneEquiv.toLinearMap.comp φ) fun c hc ↦ by
        simpa using (Complex.nonneg_iff.mp ((hφ c hc).diag_nonneg (i := 0))).1
/-- Universal property of `minimalOpSys C hC`. -/
theorem isCompletelyPositive_minimalOpSys_iff (C : PointedCone ℝ X) (hC : C.IsProperCone)
    {t : ℕ} (φ : X →ₗ[ℝ] HermitianMat t) :
    (minimalOpSys C hC).IsCompletelyPositive (matrixOpSys t) φ ↔
      ∀ c ∈ C, (φ c).val.PosSemidef := by
  refine ⟨fun hcp c hc ↦ ?_, fun hpos ↦
    (MatrixOrder.dualTensorEquiv_symm_mem_dual_iff _ t φ).mp fun _ ha ↦ ha φ hpos⟩
  have h1 := hcp.map_baseCone (by rwa [baseCone_minimalOpSys])
  rwa [baseCone_matrixOpSys, Matrix.mem_psdCone] at h1
/-- Minimality of `minimalOpSys C hC` among all operator systems with base cone `C`. -/
theorem minimalOpSys_cone_le (C : PointedCone ℝ X) (hC : C.IsProperCone)
    (S : MatrixOrder X) (hS : S.baseCone = C) (s : ℕ) :
    (minimalOpSys C hC).cone s ≤ S.cone s := fun a ha ↦
  (PointedCone.mem_iff_forall_dual_eval_nonneg (S.isProper s).2.1 a).mpr fun f hf ↦ by
    let φ : X →ₗ[ℝ] HermitianMat s := dualTensorEquiv X s f
    have hcp : S.IsCompletelyPositive (matrixOpSys s) φ :=
      (MatrixOrder.dualTensorEquiv_symm_mem_dual_iff S s φ).mp (by simpa [φ] using hf)
    simpa [φ] using ha φ fun c hc ↦ by
      have h1 := hcp.map_baseCone (hS.symm ▸ hc)
      rwa [baseCone_matrixOpSys, Matrix.mem_psdCone] at h1
/-- Generating-set positivity criterion for `C = closure_{flc}(hull χ)`. -/
theorem forall_posSemidef_of_closure_hull {C : PointedCone ℝ X} {χ : Set X}
    (hχ : @closure X (TauCeti.finestLocallyConvexTopology X)
      (PointedCone.hull ℝ χ : Set X) = (C : Set X))
    {t : ℕ} (φ : X →ₗ[ℝ] HermitianMat t) :
    (∀ c ∈ C, (φ c).val.PosSemidef) ↔ ∀ c ∈ χ, (φ c).val.PosSemidef := by
  let _ : TopologicalSpace X := TauCeti.finestLocallyConvexTopology X
  let _ : TopologicalSpace (HermitianMat t) := TauCeti.finestLocallyConvexTopology _
  refine ⟨fun h c hc ↦ h c (show c ∈ (C : Set X) from
      hχ ▸ subset_closure (PointedCone.subset_hull hc)), fun h c hc ↦ ?_⟩
  have hclosed : IsClosed (φ ⁻¹' (Matrix.psdCone t : Set (HermitianMat t))) :=
    (isProperCone_psdCone t).2.1.preimage (continuous_linearMap_finestLocallyConvexTopology φ)
  exact closure_minimal (Submodule.span_le.mpr fun y hy ↦ (Matrix.mem_psdCone).mpr (h y hy) :
    PointedCone.hull ℝ χ ≤ (Matrix.psdCone t).comap φ) hclosed
    (hχ.symm ▸ (show c ∈ (C : Set X) from hc))
end MinimalOperatorSystem
/-! ### Section 8: Choi–Kraus Theorem for `CP(P^d, P^t)` -/
section ChoiKraus
private lemma hermitianCongr_isCompletelyPositive {d t : ℕ} (V : Matrix (Fin d) (Fin t) ℂ) :
    (matrixOpSys d).IsCompletelyPositive (matrixOpSys t) (Matrix.hermitianCongr V) := by
  intro s a ha; rw [mem_matrixOpSys_cone] at ha ⊢
  have hamp : ∀ b : HermitianMat d ⊗[ℝ] HermitianMat s,
      (hermitianTensorEquiv t s (matrixAmplify (Matrix.hermitianCongr V) s b)).val =
        ((V ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ)).reindex finProdFinEquiv finProdFinEquiv)ᴴ *
          (hermitianTensorEquiv d s b).val *
          ((V ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ)).reindex finProdFinEquiv finProdFinEquiv) := by
    intro b; induction b using TensorProduct.inductionOn with
    | tmul A B =>
      simp only [matrixAmplify_tmul, hermitianTensorEquiv_tmul, Matrix.hermitianCongr_apply,
        Matrix.conjTranspose_reindex, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      rw [reindex_mul_reindex_eq, reindex_mul_reindex_eq,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    | add x y hx hy =>
      simp only [map_add, Submodule.coe_add, hx, hy, Matrix.mul_add, Matrix.add_mul]
  rw [hamp a]; exact ha.conjTranspose_mul_mul_same _
/-- Any Kraus operator-sum map `A ↦ ∑ i, (V i)ᴴ * A * V i` is completely positive. -/
theorem kraus_isCompletelyPositive {d t k : ℕ} (V : Fin k → Matrix (Fin d) (Fin t) ℂ) :
    (matrixOpSys d).IsCompletelyPositive (matrixOpSys t)
      (∑ i : Fin k, Matrix.hermitianCongr (V i)) :=
  ((matrixOpSys d).cpCone (matrixOpSys t)).sum_mem fun i _ ↦
    hermitianCongr_isCompletelyPositive (V i)
/-- **Choi–Kraus Theorem** for `CP(P^d, P^t)`. -/
theorem exists_kraus_of_isCompletelyPositive_matrixOpSys {d t : ℕ}
    (φ : HermitianMat d →ₗ[ℝ] HermitianMat t) :
    (matrixOpSys d).IsCompletelyPositive (matrixOpSys t) φ ↔
      ∃ (k : ℕ) (V : Fin k → Matrix (Fin d) (Fin t) ℂ),
        ∀ A : HermitianMat d, (φ A).val = ∑ i : Fin k, (V i)ᴴ * A.val * V i := by
  constructor
  · intro hcp
    have hdual := (MatrixOrder.dualTensorEquiv_symm_mem_dual_iff (matrixOpSys d) t φ).mpr hcp
    let f_flat : Module.Dual ℝ (HermitianMat (d * t)) :=
      ((dualTensorEquiv (HermitianMat d) t).symm φ).comp (hermitianTensorEquiv d t).symm.toLinearMap
    let C : HermitianMat (d * t) := (hermitianTransposePairingEquiv (d * t)).symm f_flat
    have hC_pair : ∀ B, hermitianTransposePairing (d * t) C B = f_flat B := fun B ↦
      LinearMap.congr_fun ((hermitianTransposePairingEquiv (d * t)).apply_symm_apply f_flat) B
    obtain ⟨v, hv⟩ := ((hermitianMat_posSemidef_iff_forall_pairing C).mpr fun B hB ↦ by
      rw [hC_pair B]; exact hdual (by simpa [mem_matrixOpSys_cone] using hB)).exists_vecMulVec_fin
    let V : Fin (d * t) → Matrix (Fin d) (Fin t) ℂ :=
      fun k ↦ Matrix.of fun a b ↦ star (v k (finProdFinEquiv (a, b)))
    refine ⟨d * t, V, fun A ↦ ?_⟩
    suffices hEq : φ A = ∑ i : Fin (d * t), Matrix.hermitianCongr (V i) A by
      rw [hEq, val_finset_sum_hermitian]; rfl
    apply (hermitianTransposePairingEquiv t).injective; ext B
    simp only [hermitianTransposePairingEquiv_apply]
    rw [show ((φ A).val * B.valᵀ).trace.re =
        hermitianTransposePairing (d * t) C (hermitianTensorEquiv d t (A ⊗ₜ[ℝ] B)) by
          rw [hC_pair]; simp [f_flat, dualTensorEquiv_symm_tmul],
      hermitianTransposePairing_apply, hv, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum,
      val_finset_sum_hermitian, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
    simp only [hermitianTensorEquiv_tmul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.hermitianCongr_apply, star_star, V]
    rw [← (finProdFinEquiv (m := d) (n := t)).sum_comp]
    simp_rw [← (finProdFinEquiv (m := d) (n := t)).sum_comp]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, reindex_kronecker_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    conv_lhs => arg 2; ext a₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · rintro ⟨k, V, hV⟩
    rw [show φ = ∑ i : Fin k, Matrix.hermitianCongr (V i) by
      ext A i j; rw [LinearMap.coe_sum, Finset.sum_apply, val_finset_sum_hermitian]
      simpa [Matrix.hermitianCongr_apply] using congr_fun (congr_fun (hV A) i) j]
    exact kraus_isCompletelyPositive V
end ChoiKraus
/-! ### Section 9: Concrete Nontrivial Witnesses -/
section ConcreteWitnesses
/-- Witness 1: `matrixOpSys 2` has real dimension `4` and base cone `Matrix.psdCone 2`. -/
theorem matrixOpSys_finTwo_witness :
    Module.finrank ℝ (HermitianMat 2) = 4 ∧ (matrixOpSys 2).baseCone = Matrix.psdCone 2 :=
  ⟨by simpa using TauCeti.finrank_hermitianMatrix 2, baseCone_matrixOpSys 2⟩
/-- Witness 2: `boundedOpSys (EuclideanSpace ℂ (Fin 2))` contains `1 ⊗ₜ 1` at level 1. -/
theorem boundedOpSys_euclidean_finTwo_witness :
    let H := EuclideanSpace ℂ (Fin 2)
    (⟨ContinuousLinearMap.id ℂ H, by
        change ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ H) = _
        exact ContinuousLinearMap.adjoint_id⟩ :
      selfAdjoint (H →L[ℂ] H)) ⊗ₜ[ℝ] HermitianMat.one 1 ∈ (boundedOpSys H).cone 1 := by
  intro H; rw [mem_boundedOpSys_cone, ContinuousLinearMap.isPositive_iff_complex]; intro ξ
  rw [show boundedBlockEval H 1 ((⟨ContinuousLinearMap.id ℂ H, by
        change ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ H) = _
        exact ContinuousLinearMap.adjoint_id⟩ : selfAdjoint (H →L[ℂ] H)) ⊗ₜ[ℝ]
        HermitianMat.one 1) ξ = ξ by ext i; fin_cases i; simp [boundedBlockEval_tmul_apply],
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]; exact ⟨rfl, sq_nonneg _⟩
/-- Witness 3: `minimalOpSys` on the nonnegative orthant `ℝ≥0² ⊆ Fin 2 → ℝ` recovers the orthant. -/
theorem minimalOpSys_nonneg_finTwo_witness :
    let C : PointedCone ℝ (Fin 2 → ℝ) := PointedCone.positive ℝ (Fin 2 → ℝ)
    ∃ hC : C.IsProperCone, (minimalOpSys C hC).baseCone = C := by
  intro C
  refine ⟨⟨fun x hx hnx ↦ funext fun i ↦ le_antisymm (neg_nonneg.mp (hnx i)) (hx i), ?_,
    ⟨fun _ ↦ 1, ?_⟩⟩, baseCone_minimalOpSys C _⟩
  · let _ : TopologicalSpace (Fin 2 → ℝ) := TauCeti.finestLocallyConvexTopology (Fin 2 → ℝ)
    let proj (i : Fin 2) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
    rw [show (C : Set (Fin 2 → ℝ)) = ⋂ i : Fin 2, (proj i) ⁻¹' Set.Ici 0 by
      ext x; simp [C, proj, Pi.le_def]]
    exact isClosed_iInter fun i ↦
      isClosed_Ici.preimage (continuous_linearMap_finestLocallyConvexTopology (proj i))
  · rw [mem_interior_finestLocallyConvexTopology_iff_algebraicCore C.convex]
    intro x; let M : ℝ := 1 + |x 0| + |x 1|; have hM : 0 < M := by positivity
    refine ⟨M⁻¹, inv_pos.mpr hM, fun i ↦ ?_⟩
    have hle : |x i| ≤ M := by
      fin_cases i
      · change |x 0| ≤ 1 + |x 0| + |x 1|; linarith [abs_nonneg (x 1)]
      · change |x 1| ≤ 1 + |x 0| + |x 1|; linarith [abs_nonneg (x 0)]
    have h2 : M⁻¹ * |x i| ≤ 1 := by rw [inv_mul_le_iff₀ hM, mul_one]; exact hle
    change 0 ≤ 1 + M⁻¹ * x i; have := neg_abs_le (x i); nlinarith [inv_pos.mpr hM]
/-- Witness 4: matrix transposition on `HermitianMat 2` is positive at level 1 yet fails to be
completely positive at level 2. -/
theorem transpose_positive_not_completelyPositive_finTwo :
    (∀ A ∈ (matrixOpSys 2).baseCone, HermitianMat.transpose 2 A ∈ (matrixOpSys 2).baseCone) ∧
      ¬ (matrixOpSys 2).IsCompletelyPositive (matrixOpSys 2)
        (HermitianMat.transpose 2).toLinearMap := by
  refine ⟨fun A hA ↦ ?_, fun hcp ↦ ?_⟩
  · rw [baseCone_matrixOpSys, Matrix.mem_psdCone] at hA ⊢
    simpa [HermitianMat.val_transpose] using hA.transpose
  · let e : Fin (2 * 2) → ℂ := fun p ↦
      if (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm p).2 then 1 else 0
    let Ωmat : HermitianMat (2 * 2) :=
      ⟨Matrix.vecMulVec e (star e), (Matrix.posSemidef_vecMulVec_self_star e).isHermitian⟩
    let Ω : HermitianMat 2 ⊗[ℝ] HermitianMat 2 := (hermitianTensorEquiv 2 2).symm Ωmat
    have hTΩ := hcp 2 Ω (by
      rw [mem_matrixOpSys_cone]; simpa [Ω] using Matrix.posSemidef_vecMulVec_self_star e)
    have hgen : ∀ a : HermitianMat 2 ⊗[ℝ] HermitianMat 2, ∀ p q : Fin (2 * 2),
        (hermitianTensorEquiv 2 2
          (matrixAmplify (HermitianMat.transpose 2).toLinearMap 2 a)).val p q =
        (hermitianTensorEquiv 2 2 a).val
          (finProdFinEquiv ((finProdFinEquiv.symm q).1, (finProdFinEquiv.symm p).2))
          (finProdFinEquiv ((finProdFinEquiv.symm p).1, (finProdFinEquiv.symm q).2)) := by
      intro a; induction a using TensorProduct.inductionOn with
      | tmul A B =>
        intro p q
        change (hermitianTensorEquiv 2 2 ((HermitianMat.transpose 2 A) ⊗ₜ[ℝ] B)).val p q = _
        rw [hermitianTensorEquiv_tmul, hermitianTensorEquiv_tmul]
        simp [Matrix.reindex_apply, Matrix.submatrix_apply]
      | add x y hx hy => intro p q; simp [map_add, hx, hy]
    let w : Fin (2 * 2) → ℂ := fun p ↦
      if p = finProdFinEquiv (0, 1) then 1 else if p = finProdFinEquiv (1, 0) then -1 else 0
    have hnonneg := (mem_matrixOpSys_cone.mp hTΩ).re_dotProduct_nonneg w
    rw [RCLike.re_to_complex] at hnonneg
    have hswap : ∀ p q : Fin (2 * 2), (hermitianTensorEquiv 2 2
        (matrixAmplify (HermitianMat.transpose 2).toLinearMap 2 Ω)).val p q =
        if (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).2 ∧
           (finProdFinEquiv.symm p).2 = (finProdFinEquiv.symm q).1 then (1 : ℂ) else 0 := by
      intro p q; rw [hgen Ω p q]
      simp only [Ω, LinearEquiv.apply_symm_apply, Ωmat, Matrix.vecMulVec_apply, Pi.star_apply,
        e, Equiv.symm_apply_apply, eq_comm (a := (finProdFinEquiv.symm p).2)]
      by_cases h1 : (finProdFinEquiv.symm q).1 = (finProdFinEquiv.symm p).2 <;>
        by_cases h2 : (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).2 <;>
        simp [h1, h2]
    have hcalc : (star w ⬝ᵥ ((hermitianTensorEquiv 2 2
        (matrixAmplify (HermitianMat.transpose 2).toLinearMap 2 Ω)).val *ᵥ w)).re = -2 := by
      simp only [dotProduct, Matrix.mulVec, hswap, Pi.star_apply, w]
      rw [← (finProdFinEquiv (m := 2) (n := 2)).sum_comp]
      simp_rw [← (finProdFinEquiv (m := 2) (n := 2)).sum_comp]
      simp only [Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq, Fintype.sum_prod_type,
        Fin.sum_univ_two]; norm_num
    linarith
end ConcreteWitnesses
end OperatorSpace
