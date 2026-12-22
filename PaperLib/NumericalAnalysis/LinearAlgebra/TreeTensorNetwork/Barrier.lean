module

public import PaperLib.NumericalAnalysis.LinearAlgebra.TreeTensorNetwork.Messages
public import PaperLib.Optimization.FirstOrder.ConvexGradient

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Node Log-Barrier Hessians, Sharp Convexity Dichotomy, Slice Decoupling, and Matricization

Local node optimization infrastructure for tree tensor networks (`TreeTensorNetwork`):

1. **Node mode spaces and quadratic-plus-log-barrier calculus**: `NodeMode`, `nodeLiftMat`,
   `nodeQuadratic`, `logBarrier`, `nodeBarrierLoss`, `nodeBarrierGrad`, `nodeHessOp`,
   `nodeHessMatrix`, single-core squared residual reduction
   (`TreeTensor.frobeniusNorm_sq_sub_eq_nodeQuadratic`), exact Fréchet gradients/Hessians
   (`hasGradientAt_nodeBarrierLoss`, `hasFDerivAt_nodeBarrierGrad`), and positive definiteness of
   the barrier Hessian (`nodeHessMatrix_posDef`).
2. **Sharp convexity vs. strong convexity dichotomy**: strict convexity of `nodeBarrierLoss` on the
   positive orthant (`strictConvexOn_nodeBarrierLoss`), critical-point uniqueness
   (`subsingleton_critical_nodeBarrierLoss`), bounded-box strong convexity with quantitative modulus
   `μ / C ^ 2` (`strongConvexOn_nodeBarrierLoss_box`), global orthant strong convexity under
   `PosDef` mode matrices (`strongConvexOn_nodeBarrierLoss_of_posDef`), and failure of global strong
   convexity on `{x | ∀ idx, 0 < x idx}` whenever `multilinearContract M` has a nonzero kernel
   (`not_strongConvexOn_nodeBarrierLoss_of_ker`).
3. **Physical-slice decoupling and selected-bond matricization**: `sliceBarrierLoss`,
   `nodeBarrierLoss_eq_sum_slices`, `nodeBarrierGrad_slice`, `kronRestMatrix`, and
   `modeMatricize_multilinearContract`, plus concrete `Fin 2` positive and singular witnesses.

## Main declarations

- `TreeTensorNetwork.NodeMode`, `TreeTensorNetwork.nodeModeEquivProd`,
  `TreeTensorNetwork.nodeTensorOfSlices`, `TreeTensorNetwork.nodeSlice`,
  `TreeTensorNetwork.nodeLiftMat`, `TreeTensorNetwork.logBarrier`,
  `TreeTensorNetwork.nodeHessMatrix`, `TreeTensorNetwork.nodeQuadratic`,
  `TreeTensorNetwork.nodeBarrierLoss`, `TreeTensorNetwork.nodeBarrierGrad`,
  `TreeTensorNetwork.nodeHessOp`,
  `TreeTensorNetwork.TreeTensor.frobeniusNorm_sq_sub_eq_nodeQuadratic`.
- `TreeTensorNetwork.nodeHessMatrix_isSymm`, `TreeTensorNetwork.nodeHessMatrix_toEuclideanLin`,
  `TreeTensorNetwork.nodeHessMatrix_posDef`, `TreeTensorNetwork.hasGradientAt_nodeQuadratic`,
  `TreeTensorNetwork.hasGradientAt_logBarrier`, `TreeTensorNetwork.hasGradientAt_nodeBarrierLoss`,
  `TreeTensorNetwork.hasFDerivAt_nodeBarrierGrad`.
- `TreeTensorNetwork.convexOn_nodeQuadratic`, `TreeTensorNetwork.strictConvexOn_logBarrier`,
  `TreeTensorNetwork.strictConvexOn_nodeBarrierLoss`,
  `TreeTensorNetwork.subsingleton_critical_nodeBarrierLoss`,
  `TreeTensorNetwork.strongConvexOn_nodeBarrierLoss_box`,
  `TreeTensorNetwork.not_strongConvexOn_nodeBarrierLoss_of_ker`,
  `TreeTensorNetwork.strongConvexOn_nodeBarrierLoss_of_posDef`.
- `TreeTensorNetwork.sliceBarrierLoss`,
  `TreeTensorNetwork.nodeBarrierLoss_eq_sum_slices`, `TreeTensorNetwork.nodeBarrierGrad_slice`,
  `TreeTensorNetwork.kronRestMatrix`, `TreeTensorNetwork.modeMatricize_multilinearContract`.
- `TreeTensorNetwork.posDef_barrier_witness_fin_two`,
  `TreeTensorNetwork.singular_barrier_witness_fin_two`.

## References

* Xun Tang, Haoxuan Chen, Lexing Ying, *Variational inference and density estimation with
  non-negative tensor of hierarchical tucker format*, arXiv:2606.23949 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open PaperLib.Optimization.FirstOrder
open scoped Matrix MatrixOrder InnerProductSpace

namespace TreeTensorNetwork

/-! ### 1. Node Mode Spaces, Quadratic + Log-Barrier Calculus, and Hessians -/

universe u

/-- Universe-polymorphic mode-axis family for a local node tensor with physical type `P : Type u`
(`none ↦ P`) and bonds `some k ↦ ULift.{u} (Fin (d k))`, keeping `Option ι → Type u` homogeneous
for `Matrix.multilinearContract`. -/
def NodeMode (P : Type u) {ι : Type*} (d : ι → ℕ) : Option ι → Type u
  | none => P
  | some k => ULift.{u} (Fin (d k))

instance instFintypeNodeMode (P : Type*) [Fintype P] {ι : Type*} (d : ι → ℕ) (k : Option ι) :
    Fintype (NodeMode P d k) := by cases k <;> dsimp only [NodeMode] <;> infer_instance

instance instDecidableEqNodeMode (P : Type*) [DecidableEq P] {ι : Type*} (d : ι → ℕ)
    (k : Option ι) : DecidableEq (NodeMode P d k) := by
  cases k <;> dsimp only [NodeMode] <;> infer_instance

/-- Canonical equivalence between `((k : Option ι) → NodeMode P d k)` and
`P × ((k : ι) → Fin (d k))`. -/
def nodeModeEquivProd (P : Type*) {ι : Type*} (d : ι → ℕ) :
    ((k : Option ι) → NodeMode P d k) ≃ P × ((k : ι) → Fin (d k)) where
  toFun idx := (idx none, fun k ↦ (idx (some k)).down)
  invFun p k := match k with | none => p.1 | some k => ULift.up (p.2 k)
  left_inv idx := funext fun k ↦ by cases k <;> rfl
  right_inv _ := rfl

@[simp, grind =] theorem nodeModeEquivProd_symm_none (P : Type*) {ι : Type*} (d : ι → ℕ)
    (p : P × ((k : ι) → Fin (d k))) : (nodeModeEquivProd P d).symm p none = p.1 := rfl

@[simp, grind =] theorem nodeModeEquivProd_symm_some (P : Type*) {ι : Type*} (d : ι → ℕ)
    (p : P × ((k : ι) → Fin (d k))) (k : ι) :
    (nodeModeEquivProd P d).symm p (some k) = ULift.up (p.2 k) := rfl

/-- Embed a physical-slice family `G : P → ((k : ι) → Fin (d k)) → ℝ` into a `NodeMode P d`
tensor. -/
def nodeTensorOfSlices {P : Type*} {ι : Type*} {d : ι → ℕ}
    (G : P → ((k : ι) → Fin (d k)) → ℝ) :
    ((k : Option ι) → NodeMode P d k) → ℝ :=
  fun idx ↦ G (idx none) (fun k ↦ (idx (some k)).down)

@[simp, grind =] theorem nodeTensorOfSlices_apply {P : Type*} {ι : Type*} {d : ι → ℕ}
    (G : P → ((k : ι) → Fin (d k)) → ℝ) (idx : (k : Option ι) → NodeMode P d k) :
    nodeTensorOfSlices G idx = G (idx none) (fun k ↦ (idx (some k)).down) := rfl

/-- Extract the bond-indexed slice of a `NodeMode P d` tensor at physical index `p : P`. -/
def nodeSlice {P : Type*} {ι : Type*} {d : ι → ℕ} (X : ((k : Option ι) → NodeMode P d k) → ℝ)
    (p : P) : ((k : ι) → Fin (d k)) → ℝ := fun β ↦ X ((nodeModeEquivProd P d).symm (p, β))

@[simp, grind =] theorem nodeSlice_apply {P : Type*} {ι : Type*} {d : ι → ℕ}
    (X : ((k : Option ι) → NodeMode P d k) → ℝ) (p : P) (β : (k : ι) → Fin (d k)) :
    nodeSlice X p β = X ((nodeModeEquivProd P d).symm (p, β)) := rfl

@[simp, grind =] theorem nodeSlice_nodeTensorOfSlices {P : Type*} {ι : Type*} {d : ι → ℕ}
    (G : P → ((k : ι) → Fin (d k)) → ℝ) (p : P) : nodeSlice (nodeTensorOfSlices G) p = G p := rfl

@[simp, grind =] theorem nodeTensorOfSlices_nodeSlice {P : Type*} {ι : Type*} {d : ι → ℕ}
    (X : ((k : Option ι) → NodeMode P d k) → ℝ) : nodeTensorOfSlices (nodeSlice X) = X := by
  ext idx; simp [nodeSlice, nodeTensorOfSlices,
    show (nodeModeEquivProd P d).symm (idx none, fun k ↦ (idx (some k)).down) = idx from
      (nodeModeEquivProd P d).symm_apply_apply idx]

/-- Lift a bond-matrix family `M` to `Option ι` by acting as `1` on `none` and `M k` (via
`Equiv.ulift`) on `some k`. -/
def nodeLiftMat (P : Type*) [DecidableEq P] {ι : Type*} {d : ι → ℕ}
    (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ) :
    (k : Option ι) → Matrix (NodeMode P d k) (NodeMode P d k) ℝ
  | none => (1 : Matrix P P ℝ)
  | some k => (M k).reindex Equiv.ulift.symm Equiv.ulift.symm

@[simp, grind =] theorem nodeLiftMat_none (P : Type*) [DecidableEq P] {ι : Type*} {d : ι → ℕ}
    (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ) :
    nodeLiftMat P M none = (1 : Matrix P P ℝ) := rfl

@[simp, grind =] theorem nodeLiftMat_some (P : Type*) [DecidableEq P] {ι : Type*} {d : ι → ℕ}
    (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ) (k : ι) :
    nodeLiftMat P M (some k) = (M k).reindex Equiv.ulift.symm Equiv.ulift.symm := rfl

theorem nodeLiftMat_isSymm (P : Type*) [DecidableEq P] {ι : Type*} {d : ι → ℕ}
    {M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ} (hM : ∀ k, (M k).IsSymm)
    (k : Option ι) : (nodeLiftMat P M k).IsSymm := by
  cases k <;> [exact Matrix.isSymm_one; exact (hM _).submatrix Equiv.ulift]

theorem nodeLiftMat_posSemidef (P : Type*) [Finite P] [DecidableEq P] {ι : Type*} {d : ι → ℕ}
    {M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ} (hM : ∀ k, (M k).PosSemidef)
    (k : Option ι) : (nodeLiftMat P M k).PosSemidef := by
  have _ := Fintype.ofFinite P
  cases k <;> [exact Matrix.PosSemidef.one; exact (hM _).submatrix Equiv.ulift]

theorem nodeLiftMat_posDef (P : Type*) [Finite P] [DecidableEq P] {ι : Type*} {d : ι → ℕ}
    {M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ} (hM : ∀ k, (M k).PosDef)
    (k : Option ι) : (nodeLiftMat P M k).PosDef := by
  have _ := Fintype.ofFinite P
  cases k <;> [exact Matrix.PosDef.one; exact (hM _).submatrix Equiv.ulift.injective]

/-- Slicing `multilinearContract (nodeLiftMat P M) X` at `p : P` yields
`multilinearContract M (nodeSlice X p)`. -/
theorem nodeSlice_multilinearContract_nodeLiftMat {P : Type*} {ι : Type*} [Fintype P]
    [DecidableEq P] [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (X : ((k : Option ι) → NodeMode P d k) → ℝ) (p : P) :
    nodeSlice (Matrix.multilinearContract (nodeLiftMat P M) X) p =
      Matrix.multilinearContract M (nodeSlice X p) := by
  ext β; rw [nodeSlice_apply, Matrix.multilinearContract_apply, Matrix.multilinearContract_apply,
    ← (nodeModeEquivProd P d).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single p]
  · exact Finset.sum_congr rfl fun β' _ ↦ by
      rw [Fintype.prod_option]
      simp [nodeLiftMat_none, nodeLiftMat_some, nodeSlice_apply, Matrix.reindex_apply]
  · intro p' _ hp'; refine Finset.sum_eq_zero fun β' _ ↦ ?_
    rw [Fintype.prod_option, nodeLiftMat_none, nodeModeEquivProd_symm_none,
      nodeModeEquivProd_symm_none, Matrix.one_apply_ne (Ne.symm hp'), zero_mul, zero_mul]
  · exact fun hm ↦ False.elim (hm (Finset.mem_univ p))

/-- Frobenius inner product of `X` and `Y` decouples as the sum over physical slices `p : P`. -/
theorem frobeniusInner_eq_sum_nodeSlice {P : Type*} {ι : Type*} [Fintype P] [Fintype ι]
    [DecidableEq ι] {d : ι → ℕ} (X Y : ((k : Option ι) → NodeMode P d k) → ℝ) :
    Matrix.frobeniusInner X Y =
      ∑ p : P, Matrix.frobeniusInner (nodeSlice X p) (nodeSlice Y p) := by
  rw [Matrix.frobeniusInner_def, ← (nodeModeEquivProd P d).symm.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Matrix.frobeniusInner_def]; rfl

/-- Frobenius inner product against `multilinearContract (nodeLiftMat P M)` decouples over `p : P`.
-/
theorem frobeniusInner_multilinearContract_nodeLiftMat_eq_sum_slices {P : Type*} {ι : Type*}
    [Fintype P] [DecidableEq P] [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (X Y : ((k : Option ι) → NodeMode P d k) → ℝ) :
    Matrix.frobeniusInner X (Matrix.multilinearContract (nodeLiftMat P M) Y) =
      ∑ p : P,
        Matrix.frobeniusInner (nodeSlice X p) (Matrix.multilinearContract M (nodeSlice Y p)) := by
  rw [frobeniusInner_eq_sum_nodeSlice]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [nodeSlice_multilinearContract_nodeLiftMat]

section LossAndBarrierDefs

/-- Logarithmic barrier `-μ * ∑ idx, Real.log (X idx)` (analytical theorems guard `0 < X idx`). -/
noncomputable def logBarrier {κ : Type*} [Fintype κ] (μ : ℝ) (X : κ → ℝ) : ℝ :=
  -μ * ∑ idx : κ, Real.log (X idx)

theorem logBarrier_def {κ : Type*} [Fintype κ] (μ : ℝ) (X : κ → ℝ) :
    logBarrier μ X = -μ * ∑ idx : κ, Real.log (X idx) := rfl

variable {P : Type*} {ι : Type*} {d : ι → ℕ} [DecidableEq P]

/-- Explicit Hessian matrix representing `nodeHessOp M μ X` on
`((k : Option ι) → NodeMode P d k)`. -/
noncomputable def nodeHessMatrix [Fintype ι] (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (μ : ℝ) (X : ((k : Option ι) → NodeMode P d k) → ℝ) :
    Matrix ((k : Option ι) → NodeMode P d k) ((k : Option ι) → NodeMode P d k) ℝ :=
  Matrix.of fun idx idx' ↦ 2 * (∏ k : Option ι, nodeLiftMat P M k (idx k) (idx' k)) +
    if idx = idx' then μ / (X idx) ^ 2 else 0

theorem nodeHessMatrix_def [Fintype ι] (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ) (μ : ℝ)
    (X : ((k : Option ι) → NodeMode P d k) → ℝ) : nodeHessMatrix M μ X = Matrix.of fun idx idx' ↦
      2 * (∏ k : Option ι, nodeLiftMat P M k (idx k) (idx' k)) +
        if idx = idx' then μ / (X idx) ^ 2 else 0 := rfl

@[simp, grind =] theorem nodeHessMatrix_apply [Fintype ι]
    (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ) (μ : ℝ)
    (X : ((k : Option ι) → NodeMode P d k) → ℝ) (idx idx' : (k : Option ι) → NodeMode P d k) :
    nodeHessMatrix M μ X idx idx' = 2 * (∏ k : Option ι, nodeLiftMat P M k (idx k) (idx' k)) +
      if idx = idx' then μ / (X idx) ^ 2 else 0 := rfl

variable [Fintype P] [Fintype ι] [DecidableEq ι]

/-- Local node quadratic objective `⟨X, (I ⊗ ⨂ M) X⟩_F - 2 ⟨rhs, X⟩_F + const`. -/
def nodeQuadratic (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (rhs : ((k : Option ι) → NodeMode P d k) → ℝ) (const : ℝ)
    (X : ((k : Option ι) → NodeMode P d k) → ℝ) : ℝ :=
  Matrix.frobeniusInner X (Matrix.multilinearContract (nodeLiftMat P M) X) -
    2 * Matrix.frobeniusInner rhs X + const

theorem nodeQuadratic_def (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (rhs : ((k : Option ι) → NodeMode P d k) → ℝ) (const : ℝ)
    (X : ((k : Option ι) → NodeMode P d k) → ℝ) : nodeQuadratic M rhs const X =
      Matrix.frobeniusInner X (Matrix.multilinearContract (nodeLiftMat P M) X) -
        2 * Matrix.frobeniusInner rhs X + const := rfl

/-- Node quadratic-plus-log-barrier objective `nodeQuadratic M rhs const X + logBarrier μ X`. -/
noncomputable def nodeBarrierLoss (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (rhs : ((k : Option ι) → NodeMode P d k) → ℝ) (const μ : ℝ)
    (X : ((k : Option ι) → NodeMode P d k) → ℝ) : ℝ := nodeQuadratic M rhs const X + logBarrier μ X

theorem nodeBarrierLoss_def (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (rhs : ((k : Option ι) → NodeMode P d k) → ℝ) (const μ : ℝ)
    (X : ((k : Option ι) → NodeMode P d k) → ℝ) :
    nodeBarrierLoss M rhs const μ X = nodeQuadratic M rhs const X + logBarrier μ X := rfl

/-- Full gradient `2 * (I ⊗ ⨂ M) X - 2 * rhs - μ * (1 ⊘ X)` of `nodeBarrierLoss`. -/
noncomputable def nodeBarrierGrad (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (rhs : ((k : Option ι) → NodeMode P d k) → ℝ) (μ : ℝ)
    (X : ((k : Option ι) → NodeMode P d k) → ℝ) : ((k : Option ι) → NodeMode P d k) → ℝ :=
  fun idx ↦ 2 * Matrix.multilinearContract (nodeLiftMat P M) X idx - 2 * rhs idx - μ * (X idx)⁻¹

theorem nodeBarrierGrad_def (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (rhs : ((k : Option ι) → NodeMode P d k) → ℝ) (μ : ℝ)
    (X : ((k : Option ι) → NodeMode P d k) → ℝ) : nodeBarrierGrad M rhs μ X = fun idx ↦
      2 * Matrix.multilinearContract (nodeLiftMat P M) X idx - 2 * rhs idx - μ * (X idx)⁻¹ := rfl

@[simp, grind =] theorem nodeBarrierGrad_apply (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (rhs X : ((k : Option ι) → NodeMode P d k) → ℝ) (μ : ℝ)
    (idx : (k : Option ι) → NodeMode P d k) :
    nodeBarrierGrad M rhs μ X idx =
      2 * Matrix.multilinearContract (nodeLiftMat P M) X idx - 2 * rhs idx - μ * (X idx)⁻¹ := rfl

/-- Hessian linear operator `H ↦ 2 * (I ⊗ ⨂ M) H + μ * (H / X ^ 2)` at `X`. -/
noncomputable def nodeHessOp (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ) (μ : ℝ)
    (X H : ((k : Option ι) → NodeMode P d k) → ℝ) : ((k : Option ι) → NodeMode P d k) → ℝ :=
  fun idx ↦ 2 * Matrix.multilinearContract (nodeLiftMat P M) H idx + μ * (H idx / (X idx) ^ 2)

theorem nodeHessOp_def (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ) (μ : ℝ)
    (X H : ((k : Option ι) → NodeMode P d k) → ℝ) : nodeHessOp M μ X H = fun idx ↦
      2 * Matrix.multilinearContract (nodeLiftMat P M) H idx + μ * (H idx / (X idx) ^ 2) := rfl

@[simp, grind =] theorem nodeHessOp_apply (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ) (μ : ℝ)
    (X H : ((k : Option ι) → NodeMode P d k) → ℝ) (idx : (k : Option ι) → NodeMode P d k) :
    nodeHessOp M μ X H idx =
      2 * Matrix.multilinearContract (nodeLiftMat P M) H idx + μ * (H idx / (X idx) ^ 2) := rfl

end LossAndBarrierDefs

section SingleCoreReduction

variable {V : Type*} {T : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
  {ext : Finset V} {n : ext → ℕ} {rank rankF : T.edgeSet → ℕ}

/-- **Single-Core Squared Residual Reduction** to `nodeQuadratic` at `nodeTensorOfSlices Gq`. -/
theorem TreeTensor.frobeniusNorm_sq_sub_eq_nodeQuadratic (N : TreeTensor T ext n rank ℝ)
    (F : TreeTensor T ext n rankF ℝ) (hT : T.IsTree) (q : V)
    (Gq : NodePhys ext n q → ((e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) → ℝ) :
    Matrix.frobeniusNorm ((N.replaceCore q Gq).eval - F.eval) ^ 2 =
      nodeQuadratic (N.incidentSelfMsgs q)
        (nodeTensorOfSlices fun p ↦
          Matrix.multilinearContract (N.incidentCrossMsgs F q) (F.core q p))
        (Matrix.frobeniusNorm F.eval ^ 2) (nodeTensorOfSlices Gq) := by
  let N' := N.replaceCore q Gq
  have hsq : Matrix.frobeniusNorm (N'.eval - F.eval) ^ 2 =
      Matrix.frobeniusInner N'.eval N'.eval - 2 * Matrix.frobeniusInner N'.eval F.eval +
        Matrix.frobeniusNorm F.eval ^ 2 := by
    simp_rw [Matrix.sq_frobeniusNorm]
    rw [Matrix.frobeniusInner_sub_left, Matrix.frobeniusInner_sub_right,
      Matrix.frobeniusInner_sub_right, Matrix.frobeniusInner_comm F.eval N'.eval]; ring
  have hself : Matrix.frobeniusInner N'.eval N'.eval =
      Matrix.frobeniusInner (nodeTensorOfSlices Gq)
        (Matrix.multilinearContract (nodeLiftMat _ (N.incidentSelfMsgs q))
          (nodeTensorOfSlices Gq)) := by
    rw [N'.frobeniusInner_eval_self_eq hT q, N.incidentSelfMsgs_replaceCore_eq hT q Gq,
      frobeniusInner_multilinearContract_nodeLiftMat_eq_sum_slices]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [N', TreeTensor.replaceCore_core_same]
  have hcross : Matrix.frobeniusInner N'.eval F.eval =
      Matrix.frobeniusInner (nodeTensorOfSlices fun p ↦
          Matrix.multilinearContract (N.incidentCrossMsgs F q) (F.core q p))
        (nodeTensorOfSlices Gq) := by
    rw [N'.frobeniusInner_eval_eq F hT q, N.incidentCrossMsgs_replaceCore_eq F hT q Gq,
      frobeniusInner_eq_sum_nodeSlice]
    exact Finset.sum_congr rfl fun p _ ↦ by
      simp [N', TreeTensor.replaceCore_core_same, Matrix.frobeniusInner_comm]
  rw [hsq, hself, hcross, nodeQuadratic_def]

end SingleCoreReduction

section CalculusAndHessian

variable {P : Type*} {ι : Type*} [DecidableEq P] {d : ι → ℕ}

/-- `nodeHessMatrix M μ X` is symmetric whenever every bond matrix `M k` is symmetric. -/
theorem nodeHessMatrix_isSymm [Fintype ι] {M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ}
    (hM : ∀ k, (M k).IsSymm) (μ : ℝ) (X : ((k : Option ι) → NodeMode P d k) → ℝ) :
    (nodeHessMatrix M μ X).IsSymm := by
  ext idx idx'; simp only [Matrix.transpose_apply, nodeHessMatrix_apply]; congr 1
  · congr 1; exact Finset.prod_congr rfl fun k _ ↦ by rw [(nodeLiftMat_isSymm P hM k).apply]
  · by_cases h : idx' = idx <;> simp [h, Ne.symm]

private lemma inner_tensorEquiv_sub {ι' : Type*} {Θ : ι' → Type*} [Fintype ι'] [DecidableEq ι']
    [∀ k, Fintype (Θ k)] (A : ((k : ι') → Θ k) → ℝ) (v : EuclideanSpace ℝ ((k : ι') → Θ k)) :
    ⟪Matrix.tensorEuclideanEquiv A, v⟫_ℝ =
      Matrix.frobeniusInner A (Matrix.tensorEuclideanEquiv.symm v) := by
  rw [← Matrix.inner_tensorEuclideanEquiv A (Matrix.tensorEuclideanEquiv.symm v),
    Matrix.tensorEuclideanEquiv.apply_symm_apply]

private lemma piLp_sum_apply {κ : Type*} (s : Finset κ) (f : κ → EuclideanSpace ℝ κ) (idx : κ) :
    (∑ x ∈ s, f x) idx = ∑ x ∈ s, (f x) idx := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simp [Finset.sum_insert hx, ih]

/-- `nodeHessMatrix M μ X` is positive definite whenever `∀ k, (M k).PosSemidef`, `0 < μ`, and
`0 < X idx`. -/
theorem nodeHessMatrix_posDef [Finite P] [Fintype ι]
    {M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ}
    (hM : ∀ k, (M k).PosSemidef) {μ : ℝ} (hμ : 0 < μ)
    {X : ((k : Option ι) → NodeMode P d k) → ℝ} (hX : ∀ idx, 0 < X idx) :
    (nodeHessMatrix M μ X).PosDef := by
  classical
  have _ := Fintype.ofFinite P
  let K : Matrix ((k : Option ι) → NodeMode P d k) ((k : Option ι) → NodeMode P d k) ℝ :=
    Matrix.of fun idx idx' ↦ ∏ k : Option ι, nodeLiftMat P M k (idx k) (idx' k)
  let D : Matrix ((k : Option ι) → NodeMode P d k) ((k : Option ι) → NodeMode P d k) ℝ :=
    Matrix.diagonal fun idx ↦ μ / (X idx) ^ 2
  have hsplit : nodeHessMatrix M μ X = (2 : ℝ) • K + D := by
    ext idx idx'; by_cases h : idx = idx' <;> simp [nodeHessMatrix_apply, K, D, h]
  have hsymm : ∀ k, (M k).IsSymm := fun k ↦ (hM k).isHermitian
  have hK_symm : K.IsSymm := by
    ext idx idx'; simp only [Matrix.transpose_apply, K, Matrix.of_apply]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [(nodeLiftMat_isSymm P hsymm k).apply]
  have hK_psd : K.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hK_symm fun v ↦ ?_
    have hmul : v ⬝ᵥ (K *ᵥ v) =
        Matrix.frobeniusInner v (Matrix.multilinearContract (nodeLiftMat P M) v) := by
      simp only [dotProduct, Matrix.mulVec, K, Matrix.of_apply, Matrix.frobeniusInner_def,
        Matrix.multilinearContract_apply]
    rw [star_trivial, hmul]
    exact Matrix.frobeniusInner_multilinearContract_nonneg (nodeLiftMat_posSemidef P hM) v
  rw [hsplit]
  exact Matrix.PosDef.posSemidef_add (hK_psd.smul (by norm_num : (0 : ℝ) ≤ 2))
    (Matrix.PosDef.diagonal fun idx ↦ div_pos hμ (sq_pos_of_pos (hX idx)))

variable [Fintype P] [Fintype ι] [DecidableEq ι]

/-- Action of `nodeHessMatrix M μ X` on `EuclideanSpace` agrees with `nodeHessOp M μ X`. -/
theorem nodeHessMatrix_toEuclideanLin (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ) (μ : ℝ)
    (X : ((k : Option ι) → NodeMode P d k) → ℝ)
    (h : EuclideanSpace ℝ ((k : Option ι) → NodeMode P d k)) :
    (nodeHessMatrix M μ X).toEuclideanLin h =
      Matrix.tensorEuclideanEquiv (nodeHessOp M μ X (Matrix.tensorEuclideanEquiv.symm h)) := by
  apply WithLp.ofLp_injective 2; ext idx
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, nodeHessMatrix_apply,
    Matrix.ofLp_tensorEuclideanEquiv, nodeHessOp_apply, Matrix.multilinearContract_apply,
    Matrix.tensorEuclideanEquiv_symm_apply]
  simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; congr 1
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, div_eq_mul_inv]
  ring

/-- Exact gradient `(2 : ℝ) • (I ⊗ ⨂ M) X - (2 : ℝ) • rhs` of `nodeQuadratic` on
`EuclideanSpace`. -/
theorem hasGradientAt_nodeQuadratic {M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ}
    (hM : ∀ k, (M k).IsSymm) (rhs : ((k : Option ι) → NodeMode P d k) → ℝ) (const : ℝ)
    (x : EuclideanSpace ℝ ((k : Option ι) → NodeMode P d k)) :
    HasGradientAt (fun y : EuclideanSpace ℝ ((k : Option ι) → NodeMode P d k) ↦
        nodeQuadratic M rhs const (Matrix.tensorEuclideanEquiv.symm y))
      (Matrix.tensorEuclideanEquiv ((2 : ℝ) • Matrix.multilinearContract (nodeLiftMat P M)
        (Matrix.tensorEuclideanEquiv.symm x) - (2 : ℝ) • rhs)) x := by
  let L : EuclideanSpace ℝ ((k : Option ι) → NodeMode P d k) →L[ℝ]
      EuclideanSpace ℝ ((k : Option ι) → NodeMode P d k) :=
    ((Matrix.tensorEuclideanEquiv.toLinearMap ∘ₗ
      Matrix.multilinearContractLinearMap (nodeLiftMat P M) ∘ₗ
      Matrix.tensorEuclideanEquiv.symm.toLinearMap)).toContinuousLinearMap
  have hrem : ∀ h : EuclideanSpace ℝ ((k : Option ι) → NodeMode P d k),
      nodeQuadratic M rhs const (Matrix.tensorEuclideanEquiv.symm (x + h)) -
        nodeQuadratic M rhs const (Matrix.tensorEuclideanEquiv.symm x) -
        ⟪Matrix.tensorEuclideanEquiv ((2 : ℝ) • Matrix.multilinearContract (nodeLiftMat P M)
          (Matrix.tensorEuclideanEquiv.symm x) - (2 : ℝ) • rhs), h⟫_ℝ = ⟪h, L h⟫_ℝ := fun h ↦ by
    let X := Matrix.tensorEuclideanEquiv.symm x; let H := Matrix.tensorEuclideanEquiv.symm h
    have hXh : Matrix.tensorEuclideanEquiv.symm (x + h) = X + H := map_add _ x h
    have hgrad : ⟪Matrix.tensorEuclideanEquiv
          ((2 : ℝ) • Matrix.multilinearContract (nodeLiftMat P M) X - (2 : ℝ) • rhs), h⟫_ℝ =
        2 * Matrix.frobeniusInner (Matrix.multilinearContract (nodeLiftMat P M) X) H -
          2 * Matrix.frobeniusInner rhs H := by
      rw [inner_tensorEquiv_sub, Matrix.frobeniusInner_sub_left, Matrix.frobeniusInner_smul_left,
        Matrix.frobeniusInner_smul_left]
    have hLh :
        ⟪h, L h⟫_ℝ = Matrix.frobeniusInner H (Matrix.multilinearContract (nodeLiftMat P M) H) := by
      have hL_eq :
          L h = Matrix.tensorEuclideanEquiv (Matrix.multilinearContract (nodeLiftMat P M) H) := by
        apply WithLp.ofLp_injective 2; ext idx
        simp [L, H, Matrix.ofLp_tensorEuclideanEquiv, Matrix.multilinearContractLinearMap_apply]
      rw [hL_eq, real_inner_comm, inner_tensorEquiv_sub, Matrix.frobeniusInner_comm]
    have hsym := Matrix.frobeniusInner_multilinearContract_self_symm (nodeLiftMat_isSymm P hM) X H
    have hcomm := Matrix.frobeniusInner_comm H (Matrix.multilinearContract (nodeLiftMat P M) X)
    simp only [nodeQuadratic_def, hXh, Matrix.multilinearContract_add,
      Matrix.frobeniusInner_add_left, Matrix.frobeniusInner_add_right, hLh, hsym, hcomm]
    rw [hgrad]; ring
  rw [hasGradientAt_iff_isLittleO_nhds_zero]; simp_rw [hrem]; rw [Asymptotics.isLittleO_iff]
  intro c hc; refine Metric.eventually_nhds_iff.mpr ⟨c / (‖L‖ + 1), by positivity, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh; rw [Real.norm_eq_abs]
  have h1 : |⟪h, L h⟫_ℝ| ≤ ‖L‖ * ‖h‖ * ‖h‖ := (abs_real_inner_le_norm h (L h)).trans
    ((mul_le_mul_of_nonneg_left (L.le_opNorm h) (norm_nonneg h)).trans_eq (by ring))
  have h2 : ‖L‖ * ‖h‖ ≤ c := by
    have hlt : ‖h‖ * (‖L‖ + 1) < c := (lt_div_iff₀ (by positivity : 0 < ‖L‖ + 1)).mp hh
    nlinarith [norm_nonneg h, norm_nonneg L]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg h))

/-- Exact gradient `fun idx ↦ -μ * (x idx)⁻¹` of `logBarrier` on `{x | ∀ idx, 0 < x idx}`. -/
theorem hasGradientAt_logBarrier {κ : Type*} [Fintype κ] (μ : ℝ)
    {x : EuclideanSpace ℝ κ} (hx : ∀ idx, 0 < x idx) :
    HasGradientAt (fun y : EuclideanSpace ℝ κ ↦ logBarrier μ y.ofLp)
      (WithLp.toLp 2 fun idx ↦ -μ * (x idx)⁻¹) x := by
  have hsum_raw := HasFDerivAt.sum (u := (Finset.univ : Finset κ)) fun idx _ ↦
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : κ ↦ ℝ) idx).hasFDerivAt.log (hx idx).ne'
  have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ κ ↦ ∑ idx : κ, Real.log (y idx))
      (∑ idx : κ, (x idx)⁻¹ • PiLp.proj (𝕜 := ℝ) 2 (fun _ : κ ↦ ℝ) idx) x :=
    hsum_raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp)
  have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ κ ↦ logBarrier μ y.ofLp)
      ((-μ) • ∑ idx : κ, (x idx)⁻¹ • PiLp.proj (𝕜 := ℝ) 2 (fun _ : κ ↦ ℝ) idx) x := by
    simpa only [logBarrier_def] using hsum.const_mul (-μ)
  have hclm : (-μ) • ∑ idx : κ, (x idx)⁻¹ • PiLp.proj (𝕜 := ℝ) 2 (fun _ : κ ↦ ℝ) idx =
      innerSL ℝ (WithLp.toLp 2 fun idx ↦ -μ * (x idx)⁻¹) := by
    ext h; simp only [smul_apply, sum_apply, PiLp.proj_apply, smul_eq_mul, innerSL_apply_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun idx _ ↦ by
      change -μ * ((x idx)⁻¹ * h idx) = h idx * (-μ * (x idx)⁻¹); ring
  rw [hclm] at hmul; exact hasGradientAt_iff_hasFDerivAt_innerSL.mpr hmul

/-- Exact full gradient of `nodeBarrierLoss` on `{x | ∀ idx, 0 < x idx}`. -/
theorem hasGradientAt_nodeBarrierLoss {M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ}
    (hM : ∀ k, (M k).IsSymm) (rhs : ((k : Option ι) → NodeMode P d k) → ℝ) (const μ : ℝ)
    {x : EuclideanSpace ℝ ((k : Option ι) → NodeMode P d k)} (hx : ∀ idx, 0 < x idx) :
    HasGradientAt (fun y : EuclideanSpace ℝ ((k : Option ι) → NodeMode P d k) ↦
        nodeBarrierLoss M rhs const μ (Matrix.tensorEuclideanEquiv.symm y))
      (Matrix.tensorEuclideanEquiv
        (nodeBarrierGrad M rhs μ (Matrix.tensorEuclideanEquiv.symm x))) x := by
  have hadd := (hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_nodeQuadratic hM rhs const x)).add
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_logBarrier μ hx))
  rw [← map_add (innerSL ℝ)] at hadd
  have hfn : (fun y : EuclideanSpace ℝ ((k : Option ι) → NodeMode P d k) ↦
        nodeBarrierLoss M rhs const μ (Matrix.tensorEuclideanEquiv.symm y)) =
      (fun y ↦ nodeQuadratic M rhs const (Matrix.tensorEuclideanEquiv.symm y)) +
        (fun y ↦ logBarrier μ y.ofLp) := funext fun y ↦ by
    simp [nodeBarrierLoss_def, logBarrier_def, Matrix.tensorEuclideanEquiv_symm_apply]
  have hgr : Matrix.tensorEuclideanEquiv
        (nodeBarrierGrad M rhs μ (Matrix.tensorEuclideanEquiv.symm x)) =
      Matrix.tensorEuclideanEquiv ((2 : ℝ) • Matrix.multilinearContract (nodeLiftMat P M)
          (Matrix.tensorEuclideanEquiv.symm x) - (2 : ℝ) • rhs) +
        WithLp.toLp 2 fun idx ↦ -μ * (x idx)⁻¹ := by
    apply WithLp.ofLp_injective 2; ext idx
    simp [Matrix.ofLp_tensorEuclideanEquiv, nodeBarrierGrad_apply,
      Matrix.tensorEuclideanEquiv_symm_apply]; ring
  rw [hfn, hgr]; exact hasGradientAt_iff_hasFDerivAt_innerSL.mpr hadd

/-- Exact Fréchet derivative of `nodeBarrierGrad` equals
`Matrix.toEuclideanCLM (nodeHessMatrix ...)`. -/
theorem hasFDerivAt_nodeBarrierGrad (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (rhs : ((k : Option ι) → NodeMode P d k) → ℝ) (μ : ℝ)
    {x : EuclideanSpace ℝ ((k : Option ι) → NodeMode P d k)} (hx : ∀ idx, 0 < x idx) :
    HasFDerivAt (fun y : EuclideanSpace ℝ ((k : Option ι) → NodeMode P d k) ↦
        Matrix.tensorEuclideanEquiv (nodeBarrierGrad M rhs μ (Matrix.tensorEuclideanEquiv.symm y)))
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (nodeHessMatrix M μ (Matrix.tensorEuclideanEquiv.symm x))) x := by
  let κ := (k : Option ι) → NodeMode P d k; let E := EuclideanSpace ℝ κ
  let L : E →L[ℝ] E := ((2 : ℝ) • (Matrix.tensorEuclideanEquiv.toLinearMap ∘ₗ
    Matrix.multilinearContractLinearMap (nodeLiftMat P M) ∘ₗ
    Matrix.tensorEuclideanEquiv.symm.toLinearMap)).toContinuousLinearMap
  have hL_act : ∀ z : E, ∀ idx : κ, (L z) idx =
      2 * Matrix.multilinearContract (nodeLiftMat P M)
        (Matrix.tensorEuclideanEquiv.symm z) idx := fun z idx ↦ by
    rw [LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
      Matrix.multilinearContractLinearMap_apply, PiLp.smul_apply,
      Matrix.ofLp_tensorEuclideanEquiv, smul_eq_mul]
  have hL_eq : ∀ y : E, Matrix.tensorEuclideanEquiv ((2 : ℝ) • Matrix.multilinearContract
        (nodeLiftMat P M) (Matrix.tensorEuclideanEquiv.symm y) - (2 : ℝ) • rhs) =
      L y - Matrix.tensorEuclideanEquiv ((2 : ℝ) • rhs) := fun y ↦ by
    apply WithLp.ofLp_injective 2; ext idx
    change (Matrix.tensorEuclideanEquiv ((2 : ℝ) • Matrix.multilinearContract (nodeLiftMat P M)
      (Matrix.tensorEuclideanEquiv.symm y) - (2 : ℝ) • rhs)) idx =
      (L y - Matrix.tensorEuclideanEquiv ((2 : ℝ) • rhs)) idx
    rw [PiLp.sub_apply, hL_act, Matrix.ofLp_tensorEuclideanEquiv, Matrix.ofLp_tensorEuclideanEquiv,
      Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hlin := ((L.hasFDerivAt (x := x)).sub_const _).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hL_eq)
  have hbar := HasFDerivAt.fun_sum (u := (Finset.univ : Finset κ)) fun idx _ ↦
    (((hasDerivAt_inv (hx idx).ne').comp_hasFDerivAt x
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : κ ↦ ℝ) idx).hasFDerivAt).const_mul (-μ)).smul_const
        (EuclideanSpace.single idx (1 : ℝ))
  have hfn : (fun y : E ↦ Matrix.tensorEuclideanEquiv
        (nodeBarrierGrad M rhs μ (Matrix.tensorEuclideanEquiv.symm y))) =
      fun y ↦ Matrix.tensorEuclideanEquiv ((2 : ℝ) • Matrix.multilinearContract
          (nodeLiftMat P M) (Matrix.tensorEuclideanEquiv.symm y) - (2 : ℝ) • rhs) +
        ∑ idx : κ, (-μ * (y idx)⁻¹) • EuclideanSpace.single idx (1 : ℝ) := by
    apply funext; intro y; apply WithLp.ofLp_injective 2; ext idx
    change (Matrix.tensorEuclideanEquiv
        (nodeBarrierGrad M rhs μ (Matrix.tensorEuclideanEquiv.symm y))) idx =
      (Matrix.tensorEuclideanEquiv ((2 : ℝ) • Matrix.multilinearContract (nodeLiftMat P M)
          (Matrix.tensorEuclideanEquiv.symm y) - (2 : ℝ) • rhs) +
        ∑ idx : κ, (-μ * (y idx)⁻¹) • EuclideanSpace.single idx (1 : ℝ)) idx
    rw [PiLp.add_apply, piLp_sum_apply, Matrix.ofLp_tensorEuclideanEquiv, nodeBarrierGrad_apply,
      Matrix.ofLp_tensorEuclideanEquiv, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, Matrix.tensorEuclideanEquiv_symm_apply]
    simp_rw [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ idx (fun i ↦ -μ * (y.ofLp i)⁻¹)]
    simp only [Finset.mem_univ, ↓reduceIte]; ring
  have hder : Matrix.toEuclideanCLM (𝕜 := ℝ)
        (nodeHessMatrix M μ (Matrix.tensorEuclideanEquiv.symm x)) =
      L + ∑ idx : κ, (-μ • -((x idx) ^ 2)⁻¹ •
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : κ ↦ ℝ) idx).smulRight
          (EuclideanSpace.single idx (1 : ℝ)) := by
    ext h idx
    have hact := congr_arg (fun z : E ↦ z idx)
      (nodeHessMatrix_toEuclideanLin M μ (Matrix.tensorEuclideanEquiv.symm x) h)
    change (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (nodeHessMatrix M μ (Matrix.tensorEuclideanEquiv.symm x)) h) idx =
      ((L + ∑ idx : κ, (-μ • -((x idx) ^ 2)⁻¹ •
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : κ ↦ ℝ) idx).smulRight
          (EuclideanSpace.single idx (1 : ℝ))) h) idx
    rw [Matrix.toEuclideanCLM_apply, hact, Matrix.ofLp_tensorEuclideanEquiv, nodeHessOp_apply,
      add_apply, sum_apply, PiLp.add_apply, piLp_sum_apply, hL_act]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, PiLp.smul_apply,
      EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Matrix.tensorEuclideanEquiv_symm_apply]
    rw [PiLp.proj_apply]; have hx0 : x idx ≠ 0 := (hx idx).ne'; field_simp [hx0]
  rw [hfn, hder]; exact hlin.add hbar

end CalculusAndHessian

/-! ### 2. Sharp Convexity Characterization on Positive Orthant and Boxes -/

section ConvexityCharacterization

variable {P : Type*} {ι : Type*} [Fintype P] [DecidableEq P] [Fintype ι] [DecidableEq ι] {d : ι → ℕ}

private lemma convex_posOrthant (κ : Type*) :
    Convex ℝ {x : EuclideanSpace ℝ κ | ∀ idx, 0 < x idx} := by
  intro x hx y hy a b ha hb hab idx
  simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa [show b = 1 by linarith] using hy idx
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx idx)) (mul_nonneg hb (hy idx).le)

private lemma convex_posBox (κ : Type*) (C : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ κ | ∀ idx, 0 < x idx ∧ x idx ≤ C} := by
  intro x hx y hy a b ha hb hab idx
  simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simpa [show b = 1 by linarith] using (hy idx).1
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx idx).1) (mul_nonneg hb (hy idx).1.le)
  · calc a * x.ofLp idx + b * y.ofLp idx ≤ a * C + b * C :=
        add_le_add (mul_le_mul_of_nonneg_left (hx idx).2 ha)
          (mul_le_mul_of_nonneg_left (hy idx).2 hb)
      _ = C := by rw [← add_mul, hab, one_mul]

private lemma inner_sub_nodeBarrierGrad_eq (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (rhs : ((k : Option ι) → NodeMode P d k) → ℝ) (μ : ℝ)
    {x y : EuclideanSpace ℝ ((k : Option ι) → NodeMode P d k)}
    (hx : ∀ idx, 0 < x idx) (hy : ∀ idx, 0 < y idx) :
    ⟪Matrix.tensorEuclideanEquiv (nodeBarrierGrad M rhs μ (Matrix.tensorEuclideanEquiv.symm y)) -
        Matrix.tensorEuclideanEquiv (nodeBarrierGrad M rhs μ (Matrix.tensorEuclideanEquiv.symm x)),
      y - x⟫_ℝ = 2 * Matrix.frobeniusInner (Matrix.tensorEuclideanEquiv.symm (y - x))
        (Matrix.multilinearContract (nodeLiftMat P M) (Matrix.tensorEuclideanEquiv.symm (y - x))) +
        μ * ∑ idx, (y idx - x idx) ^ 2 / (x idx * y idx) := by
  rw [← map_sub, inner_tensorEquiv_sub, Matrix.frobeniusInner_def, Finset.mul_sum]
  have hsum : (∑ idx : (k : Option ι) → NodeMode P d k,
        (nodeBarrierGrad M rhs μ (Matrix.tensorEuclideanEquiv.symm y) -
          nodeBarrierGrad M rhs μ (Matrix.tensorEuclideanEquiv.symm x)) idx *
          Matrix.tensorEuclideanEquiv.symm (y - x) idx) =
      ∑ idx, (2 * Matrix.tensorEuclideanEquiv.symm (y - x) idx * Matrix.multilinearContract
            (nodeLiftMat P M) (Matrix.tensorEuclideanEquiv.symm (y - x)) idx +
          μ * ((y idx - x idx) ^ 2 / (x idx * y idx))) := by
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hx0 : x idx ≠ 0 := (hx idx).ne'; have hy0 : y idx ≠ 0 := (hy idx).ne'
    simp only [Pi.sub_apply, nodeBarrierGrad_apply, Matrix.tensorEuclideanEquiv_symm_apply,
      PiLp.sub_apply, map_sub, Matrix.multilinearContract_sub]
    field_simp [hx0, hy0]; ring
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
  rw [Matrix.frobeniusInner_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun idx _ ↦ by simp; ring

/-- Convexity of `nodeQuadratic` on `EuclideanSpace` when every `M k` is positive semidefinite. -/
theorem convexOn_nodeQuadratic {M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ}
    (hM : ∀ k, (M k).PosSemidef) (rhs : ((k : Option ι) → NodeMode P d k) → ℝ) (const : ℝ) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ ((k : Option ι) → NodeMode P d k) ↦
      nodeQuadratic M rhs const (Matrix.tensorEuclideanEquiv.symm x)) := by
  have hsymm : ∀ k, (M k).IsSymm := fun k ↦ (hM k).isHermitian
  rw [convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    (g := fun x ↦ Matrix.tensorEuclideanEquiv ((2 : ℝ) • Matrix.multilinearContract
      (nodeLiftMat P M) (Matrix.tensorEuclideanEquiv.symm x) - (2 : ℝ) • rhs))
    (fun x _ ↦ hasGradientAt_nodeQuadratic hsymm rhs const x)]
  intro x _ y _
  have hdiff : Matrix.tensorEuclideanEquiv ((2 : ℝ) • Matrix.multilinearContract (nodeLiftMat P M)
        (Matrix.tensorEuclideanEquiv.symm y) - (2 : ℝ) • rhs) -
      Matrix.tensorEuclideanEquiv ((2 : ℝ) • Matrix.multilinearContract (nodeLiftMat P M)
        (Matrix.tensorEuclideanEquiv.symm x) - (2 : ℝ) • rhs) =
      Matrix.tensorEuclideanEquiv ((2 : ℝ) • Matrix.multilinearContract (nodeLiftMat P M)
        (Matrix.tensorEuclideanEquiv.symm (y - x))) := by
    rw [← map_sub]; congr 1; ext idx
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, Matrix.multilinearContract_sub]
    ring
  rw [hdiff, inner_tensorEquiv_sub, Matrix.frobeniusInner_smul_left, Matrix.frobeniusInner_comm]
  exact mul_nonneg (by norm_num)
    (Matrix.frobeniusInner_multilinearContract_nonneg (nodeLiftMat_posSemidef P hM) _)

/-- Strict convexity of `logBarrier μ` on `{x | ∀ idx, 0 < x idx}` for `0 < μ`. -/
theorem strictConvexOn_logBarrier {κ : Type*} [Fintype κ] {μ : ℝ} (hμ : 0 < μ) :
    StrictConvexOn ℝ {x : EuclideanSpace ℝ κ | ∀ idx, 0 < x idx}
      (fun x : EuclideanSpace ℝ κ ↦ logBarrier μ x.ofLp) := by
  rw [strictConvexOn_iff_inner_sub_pos_of_hasGradientAt (convex_posOrthant κ)
    (g := fun x ↦ WithLp.toLp 2 fun idx ↦ -μ * (x idx)⁻¹)
    (fun x hx ↦ hasGradientAt_logBarrier μ hx)]
  intro x hx y hy hne
  obtain ⟨idx₀, hne₀⟩ : ∃ idx₀ : κ, x idx₀ ≠ y idx₀ := by
    by_contra hall; push Not at hall; exact hne (WithLp.ofLp_injective 2 (funext hall))
  have hinner :
      ⟪(WithLp.toLp 2 fun idx ↦ -μ * (y idx)⁻¹) - (WithLp.toLp 2 fun idx ↦ -μ * (x idx)⁻¹),
        y - x⟫_ℝ = μ * ∑ idx : κ, (y idx - x idx) ^ 2 / (x idx * y idx) := by
    rw [PiLp.inner_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hx0 : x idx ≠ 0 := (hx idx).ne'; have hy0 : y idx ≠ 0 := (hy idx).ne'
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]; field_simp [hx0, hy0]; ring
  rw [hinner]
  exact mul_pos hμ (Finset.sum_pos' (fun idx _ ↦ div_nonneg (sq_nonneg _)
    (mul_pos (hx idx) (hy idx)).le) ⟨idx₀, Finset.mem_univ idx₀,
      div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne₀.symm)) (mul_pos (hx idx₀) (hy idx₀))⟩)

/-- Strict convexity of `nodeBarrierLoss` on `{x | ∀ idx, 0 < x idx}` whenever
`∀ k, (M k).PosSemidef` and `0 < μ`. -/
theorem strictConvexOn_nodeBarrierLoss {M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ}
    (hM : ∀ k, (M k).PosSemidef) (rhs : ((k : Option ι) → NodeMode P d k) → ℝ) (const : ℝ)
    {μ : ℝ} (hμ : 0 < μ) :
    StrictConvexOn ℝ {x : EuclideanSpace ℝ ((k : Option ι) → NodeMode P d k) | ∀ idx, 0 < x idx}
      (fun x : EuclideanSpace ℝ ((k : Option ι) → NodeMode P d k) ↦
        nodeBarrierLoss M rhs const μ (Matrix.tensorEuclideanEquiv.symm x)) := by
  have hfn : (fun x : EuclideanSpace ℝ ((k : Option ι) → NodeMode P d k) ↦
        nodeBarrierLoss M rhs const μ (Matrix.tensorEuclideanEquiv.symm x)) =
      (fun x ↦ nodeQuadratic M rhs const (Matrix.tensorEuclideanEquiv.symm x)) +
        (fun x ↦ logBarrier μ x.ofLp) := funext fun x ↦ by
    simp [nodeBarrierLoss_def, logBarrier_def, Matrix.tensorEuclideanEquiv_symm_apply]
  rw [hfn]
  exact ((convexOn_nodeQuadratic hM rhs const).subset (Set.subset_univ _)
    (convex_posOrthant _)).add_strictConvexOn (strictConvexOn_logBarrier hμ)

/-- Uniqueness of positive critical points of `nodeBarrierLoss` when `∀ k, (M k).PosSemidef` and
`0 < μ`. -/
theorem subsingleton_critical_nodeBarrierLoss {M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ}
    (hM : ∀ k, (M k).PosSemidef) (rhs : ((k : Option ι) → NodeMode P d k) → ℝ)
    {μ : ℝ} (hμ : 0 < μ) {X₁ X₂ : ((k : Option ι) → NodeMode P d k) → ℝ}
    (hX₁ : ∀ idx, 0 < X₁ idx) (hX₂ : ∀ idx, 0 < X₂ idx)
    (hg₁ : nodeBarrierGrad M rhs μ X₁ = 0) (hg₂ : nodeBarrierGrad M rhs μ X₂ = 0) : X₁ = X₂ := by
  by_contra hne
  have hsymm : ∀ k, (M k).IsSymm := fun k ↦ (hM k).isHermitian
  have hx₁ : Matrix.tensorEuclideanEquiv X₁ ∈
      {x : EuclideanSpace ℝ ((k : Option ι) → NodeMode P d k) | ∀ idx, 0 < x idx} :=
    fun idx ↦ by simpa [Matrix.ofLp_tensorEuclideanEquiv] using hX₁ idx
  have hx₂ : Matrix.tensorEuclideanEquiv X₂ ∈
      {x : EuclideanSpace ℝ ((k : Option ι) → NodeMode P d k) | ∀ idx, 0 < x idx} :=
    fun idx ↦ by simpa [Matrix.ofLp_tensorEuclideanEquiv] using hX₂ idx
  have hmono := (strictConvexOn_iff_inner_sub_pos_of_hasGradientAt
    (convex_posOrthant ((k : Option ι) → NodeMode P d k))
    (g := fun x ↦ Matrix.tensorEuclideanEquiv
      (nodeBarrierGrad M rhs μ (Matrix.tensorEuclideanEquiv.symm x)))
    (fun x hx ↦ hasGradientAt_nodeBarrierLoss hsymm rhs 0 μ hx)).mp
      (strictConvexOn_nodeBarrierLoss hM rhs 0 hμ) (Matrix.tensorEuclideanEquiv X₁) hx₁
      (Matrix.tensorEuclideanEquiv X₂) hx₂ (fun h ↦ hne (Matrix.tensorEuclideanEquiv.injective h))
  simp only [LinearEquiv.symm_apply_apply, hg₁, hg₂, map_zero, sub_self,
    inner_zero_left, lt_self_iff_false] at hmono

/-- Quantitative `(μ / C ^ 2)`-strong convexity of `nodeBarrierLoss` on
`{x | ∀ idx, 0 < x idx ∧ x idx ≤ C}`. -/
theorem strongConvexOn_nodeBarrierLoss_box {M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ}
    (hM : ∀ k, (M k).PosSemidef) (rhs : ((k : Option ι) → NodeMode P d k) → ℝ) (const : ℝ)
    {μ C : ℝ} (hμ : 0 < μ) (hC : 0 < C) :
    StrongConvexOn
      {x : EuclideanSpace ℝ ((k : Option ι) → NodeMode P d k) | ∀ idx, 0 < x idx ∧ x idx ≤ C}
      (μ / C ^ 2) (fun x : EuclideanSpace ℝ ((k : Option ι) → NodeMode P d k) ↦
        nodeBarrierLoss M rhs const μ (Matrix.tensorEuclideanEquiv.symm x)) := by
  have hsymm : ∀ k, (M k).IsSymm := fun k ↦ (hM k).isHermitian
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt
    (convex_posBox ((k : Option ι) → NodeMode P d k) C)
    (g := fun x ↦ Matrix.tensorEuclideanEquiv
      (nodeBarrierGrad M rhs μ (Matrix.tensorEuclideanEquiv.symm x)))
    (fun x hx ↦ hasGradientAt_nodeBarrierLoss hsymm rhs const μ (fun idx ↦ (hx idx).1))]
  intro x hx y hy
  have hquad : 0 ≤ 2 * Matrix.frobeniusInner (Matrix.tensorEuclideanEquiv.symm (y - x))
      (Matrix.multilinearContract (nodeLiftMat P M) (Matrix.tensorEuclideanEquiv.symm (y - x))) :=
    mul_nonneg (by norm_num)
      (Matrix.frobeniusInner_multilinearContract_nonneg (nodeLiftMat_posSemidef P hM) _)
  rw [inner_sub_nodeBarrierGrad_eq M rhs μ (fun idx ↦ (hx idx).1) (fun idx ↦ (hy idx).1)]
  have hbar : (μ / C ^ 2) * ‖y - x‖ ^ 2 ≤ μ * ∑ idx, (y idx - x idx) ^ 2 / (x idx * y idx) := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun idx _ ↦ ?_
    have hxy_le : x idx * y idx ≤ C ^ 2 := by
      rw [sq]; exact mul_le_mul (hx idx).2 (hy idx).2 (hy idx).1.le hC.le
    rw [Real.norm_eq_abs, sq_abs]
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg (y idx - x idx))
      (mul_pos (hx idx).1 (hy idx).1) hxy_le
    rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdiv hμ.le
  linarith

private lemma scalar_log_midpoint_gap_le {R w : ℝ} (hR : 0 < R) (hw : R / 2 ≤ R + w) :
    0 ≤ Real.log (R + w / 2) - (Real.log R + Real.log (R + w)) / 2 ∧
      Real.log (R + w / 2) - (Real.log R + Real.log (R + w)) / 2 ≤ w ^ 2 / (4 * R ^ 2) := by
  have hy0 : 0 < R + w := by linarith
  have hu0 : 0 < R + w / 2 := by linarith
  have hlog_eq : Real.log (R + w / 2) - (Real.log R + Real.log (R + w)) / 2 =
      (1 / 2 : ℝ) * Real.log ((R + w / 2) ^ 2 / (R * (R + w))) := by
    rw [Real.log_div (sq_pos_of_pos hu0).ne' (mul_pos hR hy0).ne',
      Real.log_pow, Nat.cast_ofNat, Real.log_mul hR.ne' hy0.ne']; ring
  have hge1 : 1 ≤ (R + w / 2) ^ 2 / (R * (R + w)) := by
    rw [one_le_div (mul_pos hR hy0)]; nlinarith [sq_nonneg w]
  have hle_sub := Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hu0) (mul_pos hR hy0))
  have hsub_eq : (R + w / 2) ^ 2 / (R * (R + w)) - 1 = w ^ 2 / (4 * (R * (R + w))) := by
    field_simp [hR.ne', hy0.ne']; ring
  have hdiv := div_le_div_of_nonneg_left (sq_nonneg w) (by positivity)
    (by nlinarith : 2 * R ^ 2 ≤ 4 * (R * (R + w)))
  have hhalf := mul_le_mul_of_nonneg_left (hle_sub.trans (hsub_eq ▸ hdiv))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [hlog_eq]; exact ⟨mul_nonneg (by norm_num) (Real.log_nonneg hge1), hhalf.trans_eq (by ring)⟩

private lemma logBarrier_midpoint_gap_le {κ : Type*} [Fintype κ] (μ : ℝ) {R : ℝ}
    (W : κ → ℝ) (hR : 0 < R) (hRW : ∀ idx, R / 2 ≤ R + W idx) :
    (1 / 2 : ℝ) * logBarrier μ (fun _ : κ ↦ R) + (1 / 2 : ℝ) * logBarrier μ (fun idx ↦ R + W idx) -
        logBarrier μ (fun idx ↦ R + W idx / 2) ≤ (|μ| / (4 * R ^ 2)) * ∑ idx : κ, (W idx) ^ 2 := by
  have h1 : ∀ f : κ → ℝ, (1 / 2 : ℝ) * (-μ * ∑ idx : κ, f idx) = ∑ idx : κ, (-(μ / 2) * f idx) :=
    fun f ↦ by rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∀ f : κ → ℝ, -(-μ * ∑ idx : κ, f idx) = ∑ idx : κ, μ * f idx :=
    fun f ↦ by rw [← neg_mul, neg_neg, Finset.mul_sum]
  have hrew : (1 / 2 : ℝ) * logBarrier μ (fun _ : κ ↦ R) +
        (1 / 2 : ℝ) * logBarrier μ (fun idx ↦ R + W idx) - logBarrier μ (fun idx ↦ R + W idx / 2) =
      μ * ∑ idx : κ, (Real.log (R + W idx / 2) - (Real.log R + Real.log (R + W idx)) / 2) := by
    rw [logBarrier_def, logBarrier_def, logBarrier_def, h1, h1, sub_eq_add_neg, h2,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun idx _ ↦ by ring
  have hnn : 0 ≤ ∑ idx : κ, (Real.log (R + W idx / 2) - (Real.log R + Real.log (R + W idx)) / 2) :=
    Finset.sum_nonneg fun idx _ ↦ (scalar_log_midpoint_gap_le hR (hRW idx)).1
  have hub : (∑ idx : κ, (Real.log (R + W idx / 2) - (Real.log R + Real.log (R + W idx)) / 2)) ≤
      (1 / (4 * R ^ 2)) * ∑ idx : κ, (W idx) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun idx _ ↦ ?_
    rw [one_div_mul_eq_div]; exact (scalar_log_midpoint_gap_le hR (hRW idx)).2
  rw [hrew]
  calc μ * ∑ idx, _ ≤ |μ| * ∑ idx, _ := mul_le_mul_of_nonneg_right (le_abs_self μ) hnn
    _ ≤ |μ| * ((1 / (4 * R ^ 2)) * ∑ idx, (W idx) ^ 2) :=
        mul_le_mul_of_nonneg_left hub (abs_nonneg μ)
    _ = (|μ| / (4 * R ^ 2)) * ∑ idx, (W idx) ^ 2 := by ring

/-- Failure of global strong convexity on `{x | ∀ idx, 0 < x idx}` whenever
`multilinearContract M` has kernel `V ≠ 0`. -/
theorem not_strongConvexOn_nodeBarrierLoss_of_ker [Nonempty P]
    (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (rhs : ((k : Option ι) → NodeMode P d k) → ℝ) (const μ : ℝ)
    {V : ((k : ι) → Fin (d k)) → ℝ} (hV_ne : V ≠ 0) (hV_ker : Matrix.multilinearContract M V = 0) :
    ∀ m : ℝ, 0 < m → ¬ StrongConvexOn
      {x : EuclideanSpace ℝ ((k : Option ι) → NodeMode P d k) | ∀ idx, 0 < x idx} m
      (fun x : EuclideanSpace ℝ ((k : Option ι) → NodeMode P d k) ↦
        nodeBarrierLoss M rhs const μ (Matrix.tensorEuclideanEquiv.symm x)) := by
  intro m hm hsc
  let W : ((k : Option ι) → NodeMode P d k) → ℝ := nodeTensorOfSlices fun _ ↦ V
  have hW_ne : W ≠ 0 := by
    obtain ⟨p₀⟩ := ‹Nonempty P›; obtain ⟨β₀, hβ₀⟩ := Function.ne_iff.mp hV_ne
    intro h0; exact hβ₀ (by simpa [W] using congr_fun h0 ((nodeModeEquivProd P d).symm (p₀, β₀)))
  have hW_ker : Matrix.multilinearContract (nodeLiftMat P M) W = 0 := by
    rw [← nodeTensorOfSlices_nodeSlice (Matrix.multilinearContract (nodeLiftMat P M) W)]
    ext idx; let p : P := idx none
    have hp : nodeSlice (Matrix.multilinearContract (nodeLiftMat P M) W) p = 0 := by
      rw [nodeSlice_multilinearContract_nodeLiftMat]; simp [W, hV_ker]
    exact congr_fun hp (fun k ↦ (idx (some k)).down)
  let wVec := Matrix.tensorEuclideanEquiv W
  have hw_pos : 0 < ‖wVec‖ :=
    norm_pos_iff.mpr (Matrix.tensorEuclideanEquiv.map_ne_zero_iff.mpr hW_ne)
  let B : ℝ := ∑ idx : (k : Option ι) → NodeMode P d k, |W idx|
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let R : ℝ := max (2 * B + 1) (2 * |μ| / m + 2)
  have hR_pos : 0 < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR2 : 2 ≤ R :=
    le_trans (by linarith [show 0 ≤ 2 * |μ| / m by positivity]) (le_max_right _ _)
  have hR_W : ∀ idx, R / 2 ≤ R + W idx := fun idx ↦ by
    have h1 := (abs_le.mp (Finset.single_le_sum (fun j _ ↦ abs_nonneg (W j))
      (Finset.mem_univ idx))).1
    linarith [le_max_left (2 * B + 1) (2 * |μ| / m + 2)]
  let xVec : EuclideanSpace ℝ ((k : Option ι) → NodeMode P d k) := WithLp.toLp 2 (fun _ ↦ R)
  let yVec : EuclideanSpace ℝ ((k : Option ι) → NodeMode P d k) := xVec + wVec
  have hconv := hsc.2 (x := xVec) (y := yVec) (fun _ ↦ hR_pos)
    (fun idx ↦ by
      have hy_val : yVec idx = R + W idx := by
        simp [yVec, xVec, wVec, Matrix.ofLp_tensorEuclideanEquiv]
      rw [hy_val]; linarith [hR_W idx])
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid :
      (1 / 2 : ℝ) • xVec + (1 / 2 : ℝ) • yVec = WithLp.toLp 2 (fun idx ↦ R + W idx / 2) := by
    apply WithLp.ofLp_injective 2; ext idx
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, xVec, yVec, wVec,
      Matrix.ofLp_tensorEuclideanEquiv]; ring
  have hquad_aff : nodeQuadratic M rhs const
        (Matrix.tensorEuclideanEquiv.symm ((1 / 2 : ℝ) • xVec + (1 / 2 : ℝ) • yVec)) =
      (1 / 2 : ℝ) * nodeQuadratic M rhs const (Matrix.tensorEuclideanEquiv.symm xVec) +
        (1 / 2 : ℝ) * nodeQuadratic M rhs const (Matrix.tensorEuclideanEquiv.symm yVec) := by
    have hX : Matrix.tensorEuclideanEquiv.symm ((1 / 2 : ℝ) • xVec + (1 / 2 : ℝ) • yVec) =
        Matrix.tensorEuclideanEquiv.symm xVec + (1 / 2 : ℝ) • W := by
      ext idx
      simp only [Matrix.tensorEuclideanEquiv_symm_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, xVec, yVec, wVec, Matrix.ofLp_tensorEuclideanEquiv, Pi.add_apply,
        Pi.smul_apply]; ring
    have hY :
        Matrix.tensorEuclideanEquiv.symm yVec = Matrix.tensorEuclideanEquiv.symm xVec + W := by
      ext idx; simp [yVec, wVec, Matrix.ofLp_tensorEuclideanEquiv]
    simp only [nodeQuadratic_def, hX, hY, Matrix.multilinearContract_add,
      Matrix.multilinearContract_smul, hW_ker, smul_zero, add_zero, Matrix.frobeniusInner_add_left,
      Matrix.frobeniusInner_add_right, Matrix.frobeniusInner_smul_left,
      Matrix.frobeniusInner_smul_right]; ring
  have hdiff_norm : ‖xVec - yVec‖ = ‖wVec‖ := by
    rw [show xVec - yVec = -wVec by simp [yVec], norm_neg]
  simp only [nodeBarrierLoss_def, smul_eq_mul, hdiff_norm] at hconv
  have hlog_ub := logBarrier_midpoint_gap_le μ W hR_pos hR_W
  have hw_sq : ∑ idx, (W idx) ^ 2 = ‖wVec‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp [wVec, Matrix.ofLp_tensorEuclideanEquiv, Real.norm_eq_abs, sq_abs]
  rw [hw_sq] at hlog_ub
  have hbar1 : logBarrier μ (Matrix.tensorEuclideanEquiv.symm xVec) =
      logBarrier μ (fun _ : (k : Option ι) → NodeMode P d k ↦ R) := by
    congr 1
  have hbar2 : logBarrier μ (Matrix.tensorEuclideanEquiv.symm yVec) =
      logBarrier μ (fun idx ↦ R + W idx) := by
    congr 1
  have hbar3 :
      logBarrier μ (Matrix.tensorEuclideanEquiv.symm ((1 / 2 : ℝ) • xVec + (1 / 2 : ℝ) • yVec)) =
      logBarrier μ (fun idx ↦ R + W idx / 2) := by
    rw [hmid]; congr 1
  rw [hbar1, hbar2, hbar3] at hconv
  have hR_lt : |μ| / (4 * R ^ 2) < m / 8 := by
    have hR_ge2 : 2 * |μ| / m + 2 ≤ R := le_max_right _ _
    have hR2_ge : 2 * R ≤ R ^ 2 := by nlinarith
    have hm1 := (div_lt_iff₀ hm).mp (by linarith : 2 * |μ| / m < R)
    have h3 : 8 * |μ| < 4 * m * R ^ 2 := by nlinarith [hm.le]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hstrict := mul_lt_mul_of_pos_right hR_lt (sq_pos_of_pos hw_pos)
  linarith

/-- Global strong convexity of `nodeBarrierLoss` on `{x | ∀ idx, 0 < x idx}` whenever
`∀ k, (M k).PosDef` and `0 ≤ μ`. -/
theorem strongConvexOn_nodeBarrierLoss_of_posDef {M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ}
    (hM : ∀ k, (M k).PosDef) (rhs : ((k : Option ι) → NodeMode P d k) → ℝ) (const : ℝ)
    {μ : ℝ} (hμ : 0 ≤ μ) : ∃ m : ℝ, 0 < m ∧ StrongConvexOn
      {x : EuclideanSpace ℝ ((k : Option ι) → NodeMode P d k) | ∀ idx, 0 < x idx} m
      (fun x : EuclideanSpace ℝ ((k : Option ι) → NodeMode P d k) ↦
        nodeBarrierLoss M rhs const μ (Matrix.tensorEuclideanEquiv.symm x)) := by
  obtain ⟨c, hc_pos, hc_le⟩ :=
    Matrix.exists_pos_mul_frobeniusInner_le_multilinearContract (nodeLiftMat_posDef P hM)
  refine ⟨2 * c, by positivity, ?_⟩
  have hsymm : ∀ k, (M k).IsSymm := fun k ↦ (hM k).posSemidef.isHermitian
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt
    (convex_posOrthant ((k : Option ι) → NodeMode P d k))
    (g := fun x ↦ Matrix.tensorEuclideanEquiv
      (nodeBarrierGrad M rhs μ (Matrix.tensorEuclideanEquiv.symm x)))
    (fun x hx ↦ hasGradientAt_nodeBarrierLoss hsymm rhs const μ hx)]
  intro x hx y hy
  have hquad := hc_le (Matrix.tensorEuclideanEquiv.symm (y - x))
  rw [Matrix.frobeniusInner_eq_inner, LinearEquiv.apply_symm_apply,
    real_inner_self_eq_norm_sq] at hquad
  rw [inner_sub_nodeBarrierGrad_eq M rhs μ hx hy]
  have hbar : 0 ≤ μ * ∑ idx, (y idx - x idx) ^ 2 / (x idx * y idx) :=
    mul_nonneg hμ
      (Finset.sum_nonneg fun idx _ ↦ div_nonneg (sq_nonneg _) (mul_pos (hx idx) (hy idx)).le)
  linarith

end ConvexityCharacterization

/-! ### 3. External-Node Slice Decoupling and Selected-Bond Matricization -/

section DecouplingAndMatricization

variable {P : Type*} {ι : Type*} [DecidableEq ι] {d : ι → ℕ} [Fintype ι]

/-- Single physical-slice barrier objective on `X_p : ((k : ι) → Fin (d k)) → ℝ`. -/
noncomputable def sliceBarrierLoss (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (rhs_p : ((k : ι) → Fin (d k)) → ℝ) (μ : ℝ) (X_p : ((k : ι) → Fin (d k)) → ℝ) : ℝ :=
  Matrix.frobeniusInner X_p (Matrix.multilinearContract M X_p) -
    2 * Matrix.frobeniusInner rhs_p X_p + logBarrier μ X_p

theorem sliceBarrierLoss_def (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (rhs_p : ((k : ι) → Fin (d k)) → ℝ) (μ : ℝ) (X_p : ((k : ι) → Fin (d k)) → ℝ) :
    sliceBarrierLoss M rhs_p μ X_p = Matrix.frobeniusInner X_p (Matrix.multilinearContract M X_p) -
      2 * Matrix.frobeniusInner rhs_p X_p + logBarrier μ X_p := rfl

/-- Decoupling of `nodeBarrierLoss` over physical slices `p : P`. -/
theorem nodeBarrierLoss_eq_sum_slices [Fintype P] [DecidableEq P]
    (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (rhs : ((k : Option ι) → NodeMode P d k) → ℝ)
    (const μ : ℝ) (X : ((k : Option ι) → NodeMode P d k) → ℝ) :
    nodeBarrierLoss M rhs const μ X =
      const + ∑ p : P, sliceBarrierLoss M (nodeSlice rhs p) μ (nodeSlice X p) := by
  rw [nodeBarrierLoss_def, nodeQuadratic_def,
    frobeniusInner_multilinearContract_nodeLiftMat_eq_sum_slices,
    frobeniusInner_eq_sum_nodeSlice rhs X]
  have hlog : logBarrier μ X = ∑ p : P, logBarrier μ (nodeSlice X p) := by
    simp only [logBarrier_def, ← (nodeModeEquivProd P d).symm.sum_comp,
      Fintype.sum_prod_type, Finset.mul_sum]; rfl
  rw [hlog, Finset.mul_sum]
  simp only [sliceBarrierLoss_def, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring

/-- Slice-wise decoupling of the barrier gradient `nodeBarrierGrad` at physical index `p : P`. -/
theorem nodeBarrierGrad_slice [Fintype P] [DecidableEq P]
    (M : (k : ι) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (rhs : ((k : Option ι) → NodeMode P d k) → ℝ)
    (μ : ℝ) (X : ((k : Option ι) → NodeMode P d k) → ℝ) (p : P) (β : (k : ι) → Fin (d k)) :
    nodeSlice (nodeBarrierGrad M rhs μ X) p β =
      2 * Matrix.multilinearContract M (nodeSlice X p) β - 2 * nodeSlice rhs p β -
        μ * (nodeSlice X p β)⁻¹ := by
  rw [nodeSlice_apply, nodeBarrierGrad_apply]
  have hslice := congr_fun (nodeSlice_multilinearContract_nodeLiftMat M X p) β
  rw [nodeSlice_apply] at hslice; rw [hslice]; rfl

/-- Kronecker product matrix of all modes `e ≠ e₀` for a mode matrix family `M`. -/
def kronRestMatrix {R : Type*} [CommSemiring R] (M : (e : ι) → Matrix (Fin (d e)) (Fin (d e)) R)
    (e₀ : ι) :
    Matrix ((e : {e : ι // e ≠ e₀}) → Fin (d e.val)) ((e : {e : ι // e ≠ e₀}) → Fin (d e.val)) R :=
  Matrix.of fun b b' ↦ ∏ e : {e : ι // e ≠ e₀}, M e.val (b e) (b' e)

theorem kronRestMatrix_def {R : Type*} [CommSemiring R]
    (M : (e : ι) → Matrix (Fin (d e)) (Fin (d e)) R) (e₀ : ι) : kronRestMatrix M e₀ =
      Matrix.of fun b b' ↦ ∏ e : {e : ι // e ≠ e₀}, M e.val (b e) (b' e) := rfl

@[simp, grind =] theorem kronRestMatrix_apply {R : Type*} [CommSemiring R]
    (M : (e : ι) → Matrix (Fin (d e)) (Fin (d e)) R) (e₀ : ι)
    (b b' : (e : {e : ι // e ≠ e₀}) → Fin (d e.val)) :
    kronRestMatrix M e₀ b b' = ∏ e : {e : ι // e ≠ e₀}, M e.val (b e) (b' e) := rfl

/-- Selected-bond matricization identity:
`Matrix.modeMatricize e₀ (multilinearContract M H) =`
`M e₀ * Matrix.modeMatricize e₀ H * (kronRestMatrix M e₀)ᵀ`. -/
theorem modeMatricize_multilinearContract {R : Type*} [CommSemiring R]
    (M : (e : ι) → Matrix (Fin (d e)) (Fin (d e)) R) (e₀ : ι) (H : ((e : ι) → Fin (d e)) → R) :
    Matrix.modeMatricize e₀ (Matrix.multilinearContract M H) =
      M e₀ * Matrix.modeMatricize e₀ H * (kronRestMatrix M e₀)ᵀ := by
  ext a b; rw [Matrix.modeMatricize_apply, Matrix.multilinearContract_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Matrix.modeMatricize_apply,
    kronRestMatrix_apply, Finset.sum_mul]
  rw [← (Equiv.piSplitAt e₀ (fun e ↦ Fin (d e))).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
  have he₀ : (Equiv.piSplitAt e₀ (fun e ↦ Fin (d e))).symm (a, b) e₀ = a := by simp
  have he₀' : (Equiv.piSplitAt e₀ (fun e ↦ Fin (d e))).symm (a', b') e₀ = a' := by simp
  rw [he₀, he₀']
  have hrest : (∏ e ∈ Finset.univ.erase e₀,
        M e ((Equiv.piSplitAt e₀ (fun e ↦ Fin (d e))).symm (a, b) e)
          ((Equiv.piSplitAt e₀ (fun e ↦ Fin (d e))).symm (a', b') e)) =
      ∏ e : {e : ι // e ≠ e₀}, M e.val (b e) (b' e) :=
    (Finset.prod_subtype (Finset.univ.erase e₀)
      (fun e ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ e))) _).trans
      (Finset.prod_congr rfl fun ⟨e, he⟩ _ ↦ by simp [Equiv.piSplitAt, he])
  rw [hrest]; ring

end DecouplingAndMatricization

/-! ### 4. Concrete `Fin 2` Barrier Convexity Witnesses -/

section Witnesses

private lemma finTwo_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

/-- Positive `Fin 2` witness: strict convexity, box `(1 / 4)`-strong convexity, global strong
convexity, and `PosDef` Hessian. -/
theorem posDef_barrier_witness_fin_two :
    let M : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let rhs : ((k : Option (Fin 1)) → NodeMode PUnit (fun _ ↦ 2) k) → ℝ := 0
    let f : EuclideanSpace ℝ ((k : Option (Fin 1)) → NodeMode PUnit (fun _ ↦ 2) k) → ℝ :=
      fun x ↦ nodeBarrierLoss M rhs 0 1 (Matrix.tensorEuclideanEquiv.symm x)
    StrictConvexOn ℝ {x | ∀ idx, 0 < x idx} f ∧
    StrongConvexOn {x | ∀ idx, 0 < x idx ∧ x idx ≤ 2} (1 / 4) f ∧
    (∃ m > 0, StrongConvexOn {x | ∀ idx, 0 < x idx} m f) ∧
    (nodeHessMatrix (P := PUnit) M 1 (fun _ ↦ 1)).PosDef := by
  intro M rhs f
  have hM_pd : ∀ k : Fin 1, (M k).PosDef := fun _ ↦ Matrix.PosDef.one
  have hM_psd : ∀ k : Fin 1, (M k).PosSemidef := fun k ↦ (hM_pd k).posSemidef
  refine ⟨strictConvexOn_nodeBarrierLoss hM_psd rhs 0 (by norm_num), ?_,
    strongConvexOn_nodeBarrierLoss_of_posDef hM_pd rhs 0 (by norm_num),
    nodeHessMatrix_posDef hM_psd (by norm_num) (fun _ ↦ by norm_num)⟩
  simpa [show (1 : ℝ) / 4 = 1 / 2 ^ 2 by norm_num] using
    strongConvexOn_nodeBarrierLoss_box hM_psd rhs 0
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)

/-- Singular `Fin 2` separation witness: strictly convex and box strongly convex, yet NOT globally
strongly convex on `(0, ∞)²`. -/
theorem singular_barrier_witness_fin_two :
    let M₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else -1
    let M : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ M₀
    let rhs : ((k : Option (Fin 1)) → NodeMode PUnit (fun _ ↦ 2) k) → ℝ := 0
    let f : EuclideanSpace ℝ ((k : Option (Fin 1)) → NodeMode PUnit (fun _ ↦ 2) k) → ℝ :=
      fun x ↦ nodeBarrierLoss M rhs 0 1 (Matrix.tensorEuclideanEquiv.symm x)
    StrictConvexOn ℝ {x | ∀ idx, 0 < x idx} f ∧
    StrongConvexOn {x | ∀ idx, 0 < x idx ∧ x idx ≤ 2} (1 / 4) f ∧
    (∀ m > 0, ¬ StrongConvexOn {x | ∀ idx, 0 < x idx} m f) := by
  intro M₀ M rhs f
  have hM₀_symm : M₀.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [M₀]
  have hM₀_psd : M₀.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM₀_symm fun x ↦ ?_
    rw [star_trivial]
    have hval : x ⬝ᵥ (M₀ *ᵥ x) = (x 0 - x 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, M₀, Matrix.of_apply, Fin.sum_univ_two]; norm_num; ring
    rw [hval]; exact sq_nonneg _
  have hM_psd : ∀ k : Fin 1, (M k).PosSemidef := fun _ ↦ hM₀_psd
  let V : (Fin 1 → Fin 2) → ℝ := fun _ ↦ 1
  have hV_ne : V ≠ 0 := fun h ↦ by simpa [V] using congr_fun h (fun _ ↦ 0)
  have hV_ker : Matrix.multilinearContract M V = 0 := by
    ext β; rw [Matrix.multilinearContract_apply, Pi.zero_apply]
    let eqv : (Fin 1 → Fin 2) ≃ Fin 2 :=
      ⟨fun θ ↦ θ 0, fun a _ ↦ a, fun θ ↦ funext fun k ↦ by fin_cases k; rfl, fun _ ↦ rfl⟩
    rw [← eqv.symm.sum_comp, Fin.sum_univ_two]
    simp only [Fin.prod_univ_one, M, M₀, Matrix.of_apply, eqv, V, mul_one]
    rcases finTwo_cases (β 0) with h0 | h0 <;> simp [h0]
  refine ⟨strictConvexOn_nodeBarrierLoss hM_psd rhs 0 (by norm_num), ?_,
    not_strongConvexOn_nodeBarrierLoss_of_ker M rhs 0 1 hV_ne hV_ker⟩
  simpa [show (1 : ℝ) / 4 = 1 / 2 ^ 2 by norm_num] using
    strongConvexOn_nodeBarrierLoss_box hM_psd rhs 0
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)

end Witnesses

end TreeTensorNetwork
