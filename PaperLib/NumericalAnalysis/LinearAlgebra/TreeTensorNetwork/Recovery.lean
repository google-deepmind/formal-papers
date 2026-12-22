/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.TreeTensorNetwork.Basic

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Sketched Core Recovery, Point-Query Interpolation, and Gauge Invariance for Tree Tensor Networks

Sketching, interpolation, gauge invariance, and exact recovery theory for tree tensor networks
(TTNs) and functional tree tensor networks (FTNs), building on
`PaperLib.NumericalAnalysis.LinearAlgebra.TreeTensorNetwork.Basic`:

1. **Sketched subtree factors, linear systems, and point-query interpolation**: `pointSketchTensor`,
   `nodeSketchMatrix`, `TreeTensor.sketchedFactor`, `TreeTensor.sketchedExtRHS`,
   `TreeTensor.sketchedIntRHS`, `TreeTensor.sketchedEdgeMatrix`, core-equation reductions
   (`sketchedExtRHS_eq_multilinearContract`, `sketchedIntRHS_eq_multilinearContract`),
   edge-matrix low-rank factorization and rank bound (`sketchedEdgeMatrix_eq_mul_transpose`,
   `rank_sketchedEdgeMatrix_le`), and point-query interpolation identities
   (`nodeSketchMatrix_mulVec_sketchedExtRHS`, `sketchedIntRHS_pointSketch`,
   `sketchedEdgeMatrix_pointSketch`).
2. **Moore–Penrose least-squares recovery**: left-inverse identity
   (`pinv_mul_self_of_mulVec_injective`), pseudoinverse recovery (`sketchedExtRHS_eq_pinv_mulVec`),
   and unique Euclidean least-squares characterization (`isLeastSquaresSol_sketchedExtRHS`,
   `isLeastSquaresSol_sketchedExtRHS_iff`).
3. **Gauge invariance, Kronecker injectivity, and exact recovery**: `TreeTensor.gaugeTransform`,
   `TreeTensor.eval_gaugeTransform`, `TreeTensor.evalFun_gaugeTransform`,
   `multilinearContract_injective`, `exists_left_inv_of_mulVec_injective`,
   `existsUnique_gauge_of_factor_mul_transpose_eq`,
   `TreeTensor.existsUnique_core_of_gauge_sketched`, and the end-to-end exact recovery theorem
   `TreeTensor.existsUnique_exactRecovery_of_sketchedEdgeMatrix`.
4. **Nontrivial concrete witnesses on `pathGraph 3` (`0 — 1 — 2`)**: `pathThreeVext`,
   `witnessTreeTensor`, `witnessTreeTensor_eval_apply`, positive exact-recovery / shear-gauge
   witness (`exists_pathTreeThree_exactRecovery`), and negative rank-deficient sharpness witnesses
   (`exists_nonUnique_of_rankDeficient_nodeSketch`,
   `exists_nonUnique_core_of_rankDeficient_edgeSketch`).

## Main declarations

* `TreeTensorNetwork.pointSketchTensor`, `TreeTensorNetwork.nodeSketchMatrix`,
  `TreeTensorNetwork.TreeTensor.sketchedFactor`, `TreeTensorNetwork.TreeTensor.sketchedExtRHS`,
  `TreeTensorNetwork.TreeTensor.sketchedIntRHS`, `TreeTensorNetwork.TreeTensor.sketchedEdgeMatrix`,
  `TreeTensorNetwork.TreeTensor.sketchedExtRHS_eq_multilinearContract`,
  `TreeTensorNetwork.TreeTensor.sketchedIntRHS_eq_multilinearContract`,
  `TreeTensorNetwork.TreeTensor.sketchedEdgeMatrix_eq_mul_transpose`,
  `TreeTensorNetwork.TreeTensor.rank_sketchedEdgeMatrix_le`,
  `TreeTensorNetwork.TreeTensor.nodeSketchMatrix_mulVec_sketchedExtRHS`,
  `TreeTensorNetwork.TreeTensor.sketchedIntRHS_pointSketch`,
  `TreeTensorNetwork.TreeTensor.sketchedEdgeMatrix_pointSketch`.
* `TreeTensorNetwork.pinv_mul_self_of_mulVec_injective`,
  `TreeTensorNetwork.TreeTensor.sketchedExtRHS_eq_pinv_mulVec`,
  `TreeTensorNetwork.TreeTensor.isLeastSquaresSol_sketchedExtRHS`,
  `TreeTensorNetwork.TreeTensor.isLeastSquaresSol_sketchedExtRHS_iff`.
* `TreeTensorNetwork.TreeTensor.gaugeTransform`,
  `TreeTensorNetwork.TreeTensor.eval_gaugeTransform`,
  `TreeTensorNetwork.TreeTensor.evalFun_gaugeTransform`,
  `TreeTensorNetwork.multilinearContract_injective`,
  `TreeTensorNetwork.exists_left_inv_of_mulVec_injective`,
  `TreeTensorNetwork.existsUnique_gauge_of_factor_mul_transpose_eq`,
  `TreeTensorNetwork.TreeTensor.existsUnique_core_of_gauge_sketched`,
  `TreeTensorNetwork.TreeTensor.existsUnique_exactRecovery_of_sketchedEdgeMatrix`.
* `TreeTensorNetwork.pathThreeVext`, `TreeTensorNetwork.witnessTreeTensor`,
  `TreeTensorNetwork.witnessTreeTensor_eval_apply`,
  `TreeTensorNetwork.exists_pathTreeThree_exactRecovery`,
  `TreeTensorNetwork.exists_nonUnique_of_rankDeficient_nodeSketch`,
  `TreeTensorNetwork.exists_nonUnique_core_of_rankDeficient_edgeSketch`.

## References

* Xun Tang, Lexing Ying, *Solving the Fokker-Planck equation of discretized Dean-Kawasaki models
  with functional hierarchical tensor*, arXiv:2503.22816 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace TreeTensorNetwork

open SimpleGraph
open scoped Matrix ComplexOrder

/-! ### 1. Sketching, edge matrices, and point-query interpolation -/

section SketchingAndInterpolation

/-- Rank-1 point-evaluation sketch tensor `S_{v → k}(β, ·)`. -/
noncomputable def pointSketchTensor {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    {Vext : Finset V} {n : Vext → ℕ} {R : Type*} [CommSemiring R] {X : Vext → Type*}
    (ψ : (u : Vext) → Fin (n u) → X u → R) (v k : V) {ι : Type*}
    (w : ι → ((u : sideExt T Vext v k) → X u.val))
    (β : ι) (i_sub : (u : sideExt T Vext v k) → Fin (n u.val)) : R :=
  ∏ u : sideExt T Vext v k, ψ u.val (i_sub u) (w β u)

theorem pointSketchTensor_def {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    {Vext : Finset V} {n : Vext → ℕ} {R : Type*} [CommSemiring R] {X : Vext → Type*}
    (ψ : (u : Vext) → Fin (n u) → X u → R) (v k : V) {ι : Type*}
    (w : ι → ((u : sideExt T Vext v k) → X u.val))
    (β : ι) (i_sub : (u : sideExt T Vext v k) → Fin (n u.val)) :
    pointSketchTensor (T := T) (n := n) ψ v k w β i_sub =
      ∏ u : sideExt T Vext v k, ψ u.val (i_sub u) (w β u) := rfl

/-- Univariate node sketch matrix `S_k(μ, i_k) = ψ_k(i_k)(w_k^μ)` at external node `k : Vext`. -/
def nodeSketchMatrix {V : Type*} {Vext : Finset V} {n : Vext → ℕ} {R : Type*} {X : Vext → Type*}
    (ψ : (u : Vext) → Fin (n u) → X u → R) (k : Vext) {μType : Type*} (w_k : μType → X k) :
    Matrix μType (Fin (n k)) R := Matrix.of fun μ i_k ↦ ψ k i_k (w_k μ)

theorem nodeSketchMatrix_def {V : Type*} {Vext : Finset V} {n : Vext → ℕ} {R : Type*}
    {X : Vext → Type*} (ψ : (u : Vext) → Fin (n u) → X u → R) (k : Vext) {μType : Type*}
    (w_k : μType → X k) :
    nodeSketchMatrix ψ k w_k = Matrix.of fun μ i_k ↦ ψ k i_k (w_k μ) := rfl

@[simp, grind =] theorem nodeSketchMatrix_apply {V : Type*} {Vext : Finset V} {n : Vext → ℕ}
    {R : Type*} {X : Vext → Type*} (ψ : (u : Vext) → Fin (n u) → X u → R) (k : Vext)
    {μType : Type*} (w_k : μType → X k) (μ : μType) (i_k : Fin (n k)) :
    nodeSketchMatrix ψ k w_k μ i_k = ψ k i_k (w_k μ) := rfl

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
variable {Vext : Finset V} {n : Vext → ℕ} {r : T.edgeSet → ℕ} {R : Type*} [CommSemiring R]

/-- Sketched subtree factor `A_{v → k} = S_{v → k} * D_{v → k}` along `hvk : T.Adj v k`. -/
noncomputable def TreeTensor.sketchedFactor (G : TreeTensor T Vext n r R) {v k : V}
    (hvk : T.Adj v k) {ι : Type*} (S : ι → ((u : sideExt T Vext v k) → Fin (n u.val)) → R) :
    Matrix ι (Fin (r ⟨s(v, k), hvk⟩)) R :=
  Matrix.of fun β α ↦
    ∑ i_sub : (u : sideExt T Vext v k) → Fin (n u.val), S β i_sub * G.subtreeEval v k hvk α i_sub

theorem TreeTensor.sketchedFactor_def (G : TreeTensor T Vext n r R) {v k : V}
    (hvk : T.Adj v k) {ι : Type*} (S : ι → ((u : sideExt T Vext v k) → Fin (n u.val)) → R) :
    G.sketchedFactor hvk S = Matrix.of fun β α ↦
      ∑ i_sub : (u : sideExt T Vext v k) → Fin (n u.val),
        S β i_sub * G.subtreeEval v k hvk α i_sub := rfl

@[simp, grind =] theorem TreeTensor.sketchedFactor_apply (G : TreeTensor T Vext n r R)
    {v k : V} (hvk : T.Adj v k) {ι : Type*}
    (S : ι → ((u : sideExt T Vext v k) → Fin (n u.val)) → R) (β : ι) (α : Fin (r ⟨s(v, k), hvk⟩)) :
    G.sketchedFactor hvk S β α =
      ∑ i_sub : (u : sideExt T Vext v k) → Fin (n u.val),
        S β i_sub * G.subtreeEval v k hvk α i_sub := rfl

variable [DecidableRel T.Adj]

/-- Sketched right-hand side `B_k` at an external vertex `k : Vext`. -/
noncomputable def TreeTensor.sketchedExtRHS (G : TreeTensor T Vext n r R) (hT : T.IsTree) (k : Vext)
    {ι : T.neighborSet k.val → Type*}
    (S : (v : T.neighborSet k.val) → ι v → ((u : sideExt T Vext v.val k.val) → Fin (n u.val)) → R)
    (i_k : Fin (n k)) (β : (v : T.neighborSet k.val) → ι v) : R :=
  ∑ i_sub : (v : T.neighborSet k.val) → ((u : sideExt T Vext v.val k.val) → Fin (n u.val)),
    (∏ v : T.neighborSet k.val, S v (β v) (i_sub v)) * G.eval (spliceStarExt hT k i_k i_sub)

theorem TreeTensor.sketchedExtRHS_def (G : TreeTensor T Vext n r R) (hT : T.IsTree) (k : Vext)
    {ι : T.neighborSet k.val → Type*}
    (S : (v : T.neighborSet k.val) → ι v → ((u : sideExt T Vext v.val k.val) → Fin (n u.val)) → R)
    (i_k : Fin (n k)) (β : (v : T.neighborSet k.val) → ι v) :
    G.sketchedExtRHS hT k S i_k β =
      ∑ i_sub : (v : T.neighborSet k.val) → ((u : sideExt T Vext v.val k.val) → Fin (n u.val)),
        (∏ v : T.neighborSet k.val, S v (β v) (i_sub v)) *
          G.eval (spliceStarExt hT k i_k i_sub) := rfl

/-- Sketched right-hand side `B_k` at an internal vertex `k ∉ Vext`. -/
noncomputable def TreeTensor.sketchedIntRHS (G : TreeTensor T Vext n r R) (hT : T.IsTree)
    (k : {w : V // w ∉ Vext}) {ι : T.neighborSet k.val → Type*}
    (S : (v : T.neighborSet k.val) → ι v → ((u : sideExt T Vext v.val k.val) → Fin (n u.val)) → R)
    (β : (v : T.neighborSet k.val) → ι v) : R :=
  ∑ i_sub : (v : T.neighborSet k.val) → ((u : sideExt T Vext v.val k.val) → Fin (n u.val)),
    (∏ v : T.neighborSet k.val, S v (β v) (i_sub v)) * G.eval (spliceStarInt hT k i_sub)

theorem TreeTensor.sketchedIntRHS_def (G : TreeTensor T Vext n r R) (hT : T.IsTree)
    (k : {w : V // w ∉ Vext}) {ι : T.neighborSet k.val → Type*}
    (S : (v : T.neighborSet k.val) → ι v → ((u : sideExt T Vext v.val k.val) → Fin (n u.val)) → R)
    (β : (v : T.neighborSet k.val) → ι v) :
    G.sketchedIntRHS hT k S β =
      ∑ i_sub : (v : T.neighborSet k.val) → ((u : sideExt T Vext v.val k.val) → Fin (n u.val)),
        (∏ v : T.neighborSet k.val, S v (β v) (i_sub v)) * G.eval (spliceStarInt hT k i_sub) := rfl

/-- Sketched edge matrix `Z_{(k, v)}` across `hkv : T.Adj k v`. -/
noncomputable def TreeTensor.sketchedEdgeMatrix (G : TreeTensor T Vext n r R) (hT : T.IsTree)
    {k v : V} (hkv : T.Adj k v) {ι₁ ι₂ : Type*}
    (S_kv : ι₁ → ((u : sideExt T Vext k v) → Fin (n u.val)) → R)
    (S_vk : ι₂ → ((u : sideExt T Vext v k) → Fin (n u.val)) → R) : Matrix ι₁ ι₂ R :=
  Matrix.of fun β γ ↦
    ∑ i_kv : (u : sideExt T Vext k v) → Fin (n u.val),
    ∑ i_vk : (u : sideExt T Vext v k) → Fin (n u.val),
      S_kv β i_kv * S_vk γ i_vk * G.eval (spliceSide hT hkv i_kv i_vk)

theorem TreeTensor.sketchedEdgeMatrix_def (G : TreeTensor T Vext n r R) (hT : T.IsTree) {k v : V}
    (hkv : T.Adj k v) {ι₁ ι₂ : Type*}
    (S_kv : ι₁ → ((u : sideExt T Vext k v) → Fin (n u.val)) → R)
    (S_vk : ι₂ → ((u : sideExt T Vext v k) → Fin (n u.val)) → R) :
    G.sketchedEdgeMatrix hT hkv S_kv S_vk = Matrix.of fun β γ ↦
      ∑ i_kv : (u : sideExt T Vext k v) → Fin (n u.val),
      ∑ i_vk : (u : sideExt T Vext v k) → Fin (n u.val),
        S_kv β i_kv * S_vk γ i_vk * G.eval (spliceSide hT hkv i_kv i_vk) := rfl

@[simp, grind =] theorem TreeTensor.sketchedEdgeMatrix_apply (G : TreeTensor T Vext n r R)
    (hT : T.IsTree) {k v : V} (hkv : T.Adj k v) {ι₁ ι₂ : Type*}
    (S_kv : ι₁ → ((u : sideExt T Vext k v) → Fin (n u.val)) → R)
    (S_vk : ι₂ → ((u : sideExt T Vext v k) → Fin (n u.val)) → R) (β : ι₁) (γ : ι₂) :
    G.sketchedEdgeMatrix hT hkv S_kv S_vk β γ =
      ∑ i_kv : (u : sideExt T Vext k v) → Fin (n u.val),
      ∑ i_vk : (u : sideExt T Vext v k) → Fin (n u.val),
        S_kv β i_kv * S_vk γ i_vk * G.eval (spliceSide hT hkv i_kv i_vk) := rfl

private lemma sketchedRHS_core_factor (G : TreeTensor T Vext n r R) (k : V)
    {ι : T.neighborSet k → Type*}
    (S : (v : T.neighborSet k) → ι v → ((u : sideExt T Vext v.val k) → Fin (n u.val)) → R)
    (core : ((v : T.neighborSet k) → Fin (r ⟨s(k, v.val), v.property⟩)) → R)
    (f : ((v : T.neighborSet k) → ((u : sideExt T Vext v.val k) → Fin (n u.val))) → R)
    (hf : ∀ i_sub, f i_sub = ∑ α_k, core α_k * ∏ v : T.neighborSet k,
      G.subtreeEval v.val k ((T.mem_neighborSet k v.val).mp v.property).symm
        (adjEdgeCast r v.property (α_k v)) (i_sub v)) (β : (v : T.neighborSet k) → ι v) :
    (∑ i_sub, (∏ v : T.neighborSet k, S v (β v) (i_sub v)) * f i_sub) =
      Matrix.multilinearContract (fun v : T.neighborSet k ↦
        castEdgeCols v.property (G.sketchedFactor
            ((T.mem_neighborSet k v.val).mp v.property).symm (S v)))
        core β := by
  rw [Matrix.multilinearContract_apply]; simp_rw [hf, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α_k _ ↦ ?_
  calc (∑ i_sub : (v : T.neighborSet k) → ((u : sideExt T Vext v.val k) → Fin (n u.val)),
        (∏ v, S v (β v) (i_sub v)) * (core α_k * ∏ v, G.subtreeEval v.val k
          ((T.mem_neighborSet k v.val).mp v.property).symm (adjEdgeCast r v.property (α_k v))
              (i_sub v)))
      = (∑ i_sub : (v : T.neighborSet k) → ((u : sideExt T Vext v.val k) → Fin (n u.val)),
          ∏ v, S v (β v) (i_sub v) * G.subtreeEval v.val k
            ((T.mem_neighborSet k v.val).mp v.property).symm (adjEdgeCast r v.property (α_k v))
                (i_sub v)) *
          core α_k := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i_sub _ ↦ ?_
        rw [mul_left_comm, ← Finset.prod_mul_distrib, mul_comm]
    _ = _ := by
        congr 1
        refine (Fintype.prod_sum (fun v i_v ↦ S v (β v) i_v * G.subtreeEval v.val k
          ((T.mem_neighborSet k v.val).mp v.property).symm (adjEdgeCast r v.property
              (α_k v)) i_v)).symm.trans ?_
        exact Finset.prod_congr rfl fun _ _ ↦ rfl

/-- **Sketched linear equation (external node `k : Vext`)**. -/
theorem TreeTensor.sketchedExtRHS_eq_multilinearContract (G : TreeTensor T Vext n r R)
    (hT : T.IsTree) (k : Vext) {ι : T.neighborSet k.val → Type*}
    (S : (v : T.neighborSet k.val) → ι v → ((u : sideExt T Vext v.val k.val) → Fin (n u.val)) → R)
    (i_k : Fin (n k)) :
    G.sketchedExtRHS hT k S i_k =
      Matrix.multilinearContract (fun v : T.neighborSet k.val ↦
        castEdgeCols v.property (G.sketchedFactor
            ((T.mem_neighborSet k.val v.val).mp v.property).symm (S v)))
        (G.extCore k i_k) := funext fun β ↦
  sketchedRHS_core_factor G k.val S (G.extCore k i_k)
    (fun i_sub ↦ G.eval (spliceStarExt hT k i_k i_sub))
    (fun i_sub ↦ by
      rw [TreeTensor.eval_eq_sum_extCore_prod_subtreeEval G hT k, spliceStarExt_self]
      refine Finset.sum_congr rfl fun α_k _ ↦ congr_arg _ (Finset.prod_congr rfl fun v _ ↦ ?_)
      rw [restrictSide_spliceStarExt]) β

/-- **Sketched linear equation (internal node `k ∉ Vext`)**. -/
theorem TreeTensor.sketchedIntRHS_eq_multilinearContract (G : TreeTensor T Vext n r R)
    (hT : T.IsTree) (k : {w : V // w ∉ Vext}) {ι : T.neighborSet k.val → Type*}
    (S : (v : T.neighborSet k.val) → ι v → ((u : sideExt T Vext v.val k.val) → Fin (n u.val)) → R) :
    G.sketchedIntRHS hT k S =
      Matrix.multilinearContract (fun v : T.neighborSet k.val ↦
        castEdgeCols v.property (G.sketchedFactor
            ((T.mem_neighborSet k.val v.val).mp v.property).symm (S v)))
        (G.intCore k) := funext fun β ↦
  sketchedRHS_core_factor G k.val S (G.intCore k)
    (fun i_sub ↦ G.eval (spliceStarInt hT k i_sub))
    (fun i_sub ↦ by
      rw [TreeTensor.eval_eq_sum_intCore_prod_subtreeEval G hT k]
      refine Finset.sum_congr rfl fun α_k _ ↦ congr_arg _ (Finset.prod_congr rfl fun v _ ↦ ?_)
      rw [restrictSide_spliceStarInt]) β

/-- **Edge matrix low-rank factorization**: `Z_{(k, v)} = A_{k → v} * (A_{v → k})ᵀ`. -/
theorem TreeTensor.sketchedEdgeMatrix_eq_mul_transpose (G : TreeTensor T Vext n r R)
    (hT : T.IsTree) {k v : V} (hkv : T.Adj k v) {ι₁ ι₂ : Type*}
    (S_kv : ι₁ → ((u : sideExt T Vext k v) → Fin (n u.val)) → R)
    (S_vk : ι₂ → ((u : sideExt T Vext v k) → Fin (n u.val)) → R) :
    G.sketchedEdgeMatrix hT hkv S_kv S_vk =
      G.sketchedFactor hkv S_kv * (castEdgeCols hkv (G.sketchedFactor hkv.symm S_vk))ᵀ := by
  ext β γ
  simp only [TreeTensor.sketchedEdgeMatrix_apply, TreeTensor.eval_eq_sum_subtreeEval G hT hkv,
    restrictSide_spliceSide_left, restrictSide_spliceSide_right, Matrix.mul_apply,
    Matrix.transpose_apply, castEdgeCols_apply, TreeTensor.sketchedFactor_apply,
    Finset.sum_mul_sum]
  simp_rw [Finset.mul_sum]; conv_lhs => enter [2, i_kv]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α_e _ ↦ Finset.sum_congr rfl fun i_kv _ ↦
    Finset.sum_congr rfl fun i_vk _ ↦ by ring

/-- Rank bound `(Z_{(k, v)}).rank ≤ r ⟨s(k, v), hkv⟩`. -/
theorem TreeTensor.rank_sketchedEdgeMatrix_le [StrongRankCondition R]
    (G : TreeTensor T Vext n r R) (hT : T.IsTree) {k v : V} (hkv : T.Adj k v) {ι₁ ι₂ : Type*}
    [Finite ι₂] (S_kv : ι₁ → ((u : sideExt T Vext k v) → Fin (n u.val)) → R)
    (S_vk : ι₂ → ((u : sideExt T Vext v k) → Fin (n u.val)) → R) :
    (G.sketchedEdgeMatrix hT hkv S_kv S_vk).rank ≤ r ⟨s(k, v), hkv⟩ := by
  rw [G.sketchedEdgeMatrix_eq_mul_transpose hT hkv S_kv S_vk]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin _))

/-- **External `B_k` point-query interpolation equation**. -/
theorem TreeTensor.nodeSketchMatrix_mulVec_sketchedExtRHS {X : Vext → Type*}
    (G : TreeTensor T Vext n r R) (hT : T.IsTree) (ψ : (u : Vext) → Fin (n u) → X u → R)
    (k : Vext) {μType : Type*} (w_k : μType → X k) {ι : T.neighborSet k.val → Type*}
    (w_nbr : (v : T.neighborSet k.val) → ι v → ((u : sideExt T Vext v.val k.val) → X u.val))
    (β : (v : T.neighborSet k.val) → ι v) (μ : μType) :
    (nodeSketchMatrix ψ k w_k *ᵥ
      fun i_k ↦ G.sketchedExtRHS hT k
        (fun v ↦ pointSketchTensor (T := T) (n := n) ψ v.val k.val (w_nbr v)) i_k β) μ =
      G.evalFun ψ (spliceStarExt hT k (w_k μ) (fun v ↦ w_nbr v (β v))) := by
  let eExt : ((u : Vext) → Fin (n u)) ≃
      Fin (n k) × ((v : T.neighborSet k.val) → ((u : sideExt T Vext v.val k.val) →
          Fin (n u.val))) :=
    { toFun := fun i ↦ (i k, fun v ↦ restrictSide (T := T) (Vext := Vext) v.val k.val i)
      invFun := fun p ↦ spliceStarExt (Y := fun u ↦ Fin (n u)) hT k p.1 p.2
      left_inv := fun i ↦ funext fun u ↦ by
        by_cases huk : u = k
        · subst huk; exact spliceStarExt_self (Y := fun u ↦ Fin (n u)) hT u (i u) _
        · obtain ⟨v, hv, -⟩ := existsUnique_neighbor_mem_edgeSide hT fun h ↦ huk (Subtype.ext h)
          exact spliceStarExt_mem (Y := fun u ↦ Fin (n u)) hT k (i k) _ v ⟨u, hv⟩
      right_inv := fun p ↦ Prod.ext (spliceStarExt_self (Y := fun u ↦ Fin (n u)) hT k p.1 p.2)
        (funext fun v ↦ restrictSide_spliceStarExt (Y := fun u ↦ Fin (n u)) hT k p.1 p.2 v) }
  symm; rw [TreeTensor.evalFun_eq_sum_eval_mul_prod, ← eExt.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.mulVec, dotProduct, nodeSketchMatrix_apply, TreeTensor.sketchedExtRHS_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i_k _ ↦ Finset.sum_congr rfl fun i_sub _ ↦ ?_
  have he : eExt.symm (i_k, i_sub) = spliceStarExt (Y := fun u ↦ Fin (n u)) hT k i_k i_sub := rfl
  rw [he]
  have hprod : (∏ u : Vext, ψ u (spliceStarExt (Y := fun u ↦ Fin (n u)) hT k i_k i_sub u)
      (spliceStarExt hT k (w_k μ) (fun v ↦ w_nbr v (β v)) u)) =
      ψ k i_k (w_k μ) * ∏ v : T.neighborSet k.val,
        pointSketchTensor (T := T) (n := n) ψ v.val k.val (w_nbr v) (β v) (i_sub v) := by
    have h1 := prod_star_of_mem hT (· ∈ Vext) k
      (fun v u ↦ ψ u.val (i_sub v ⟨u.val, u.property⟩) (w_nbr v (β v) ⟨u.val, u.property⟩))
      (fun u ↦ ψ u (spliceStarExt (Y := fun u ↦ Fin (n u)) hT k i_k i_sub u)
        (spliceStarExt hT k (w_k μ) (fun v ↦ w_nbr v (β v)) u))
      fun v u ↦ by
        rw [spliceStarExt_mem (Y := fun u ↦ Fin (n u)) hT k i_k i_sub v ⟨u.val, u.property⟩,
          spliceStarExt_mem hT k (w_k μ) _ v ⟨u.val, u.property⟩]
    rw [h1, spliceStarExt_self (Y := fun u ↦ Fin (n u)), spliceStarExt_self]; rfl
  rw [hprod]; ring

/-- **Internal `B_k` point-query interpolation equation**. -/
theorem TreeTensor.sketchedIntRHS_pointSketch {X : Vext → Type*} (G : TreeTensor T Vext n r R)
    (hT : T.IsTree) (ψ : (u : Vext) → Fin (n u) → X u → R) (k : {w : V // w ∉ Vext})
    {ι : T.neighborSet k.val → Type*}
    (w_nbr : (v : T.neighborSet k.val) → ι v → ((u : sideExt T Vext v.val k.val) → X u.val))
    (β : (v : T.neighborSet k.val) → ι v) :
    G.sketchedIntRHS hT k
        (fun v ↦ pointSketchTensor (T := T) (n := n) ψ v.val k.val (w_nbr v)) β =
      G.evalFun ψ (spliceStarInt hT k (fun v ↦ w_nbr v (β v))) := by
  let eInt : ((u : Vext) → Fin (n u)) ≃
      ((v : T.neighborSet k.val) → ((u : sideExt T Vext v.val k.val) → Fin (n u.val))) :=
    { toFun := fun i v ↦ restrictSide (T := T) (Vext := Vext) v.val k.val i
      invFun := spliceStarInt (Y := fun u ↦ Fin (n u)) hT k
      left_inv := fun i ↦ funext fun u ↦ by
        obtain ⟨v, hv, -⟩ :=
            existsUnique_neighbor_mem_edgeSide hT fun h : u.val =
                k.val ↦ k.property (h ▸ u.property)
        exact spliceStarInt_mem (Y := fun u ↦ Fin (n u)) hT k _ v ⟨u, hv⟩
      right_inv := fun i_sub ↦ funext fun v ↦
        restrictSide_spliceStarInt (Y := fun u ↦ Fin (n u)) hT k i_sub v }
  symm; rw [TreeTensor.evalFun_eq_sum_eval_mul_prod, ← eInt.symm.sum_comp,
    TreeTensor.sketchedIntRHS_def]
  refine Finset.sum_congr rfl fun i_sub _ ↦ ?_
  have he : eInt.symm i_sub = spliceStarInt (Y := fun u ↦ Fin (n u)) hT k i_sub := rfl
  rw [he]
  have hprod : (∏ u : Vext, ψ u (spliceStarInt (Y := fun u ↦ Fin (n u)) hT k i_sub u)
      (spliceStarInt hT k (fun v ↦ w_nbr v (β v)) u)) =
      ∏ v : T.neighborSet k.val,
        pointSketchTensor (T := T) (n := n) ψ v.val k.val (w_nbr v) (β v) (i_sub v) :=
    prod_branch_of_notMem hT (· ∈ Vext) k.property
      (fun v u ↦ ψ u.val (i_sub v ⟨u.val, u.property⟩) (w_nbr v (β v) ⟨u.val, u.property⟩))
      (fun u ↦ ψ u (spliceStarInt (Y := fun u ↦ Fin (n u)) hT k i_sub u)
        (spliceStarInt hT k (fun v ↦ w_nbr v (β v)) u))
      fun v u ↦ by
        rw [spliceStarInt_mem (Y := fun u ↦ Fin (n u)) hT k i_sub v ⟨u.val, u.property⟩,
          spliceStarInt_mem hT k _ v ⟨u.val, u.property⟩]
  rw [hprod]; ring

/-- **`Z_{(k, v)}` point-query interpolation equation**. -/
theorem TreeTensor.sketchedEdgeMatrix_pointSketch {X : Vext → Type*} (G : TreeTensor T Vext n r R)
    (hT : T.IsTree) (ψ : (u : Vext) → Fin (n u) → X u → R) {k v : V} (hkv : T.Adj k v)
    {ι₁ ι₂ : Type*} (w_kv : ι₁ → ((u : sideExt T Vext k v) → X u.val))
    (w_vk : ι₂ → ((u : sideExt T Vext v k) → X u.val)) (β : ι₁) (γ : ι₂) :
    G.sketchedEdgeMatrix hT hkv (pointSketchTensor (T := T) (n := n) ψ k v w_kv)
        (pointSketchTensor (T := T) (n := n) ψ v k w_vk) β γ =
      G.evalFun ψ (spliceSide hT hkv (w_kv β) (w_vk γ)) := by
  symm; rw [TreeTensor.evalFun_eq_sum_eval_mul_prod,
    ← (cutPiEquiv hT Vext (fun u ↦ Fin (n u)) hkv).symm.sum_comp, Fintype.sum_prod_type,
    TreeTensor.sketchedEdgeMatrix_apply]
  refine Finset.sum_congr rfl fun i_kv _ ↦ Finset.sum_congr rfl fun i_vk _ ↦ ?_
  change G.eval (spliceSide (Y := fun u ↦ Fin (n u)) hT hkv i_kv i_vk) *
    ∏ u : Vext, ψ u (spliceSide (Y := fun u ↦ Fin (n u)) hT hkv i_kv i_vk u)
      (spliceSide hT hkv (w_kv β) (w_vk γ) u) = _
  have hprod : (∏ u : Vext, ψ u (spliceSide (Y := fun u ↦ Fin (n u)) hT hkv i_kv i_vk u)
      (spliceSide hT hkv (w_kv β) (w_vk γ) u)) =
      pointSketchTensor (T := T) (n := n) ψ k v w_kv β i_kv *
        pointSketchTensor (T := T) (n := n) ψ v k w_vk γ i_vk := by
    rw [Fintype.prod_equiv (extCutEquiv hT Vext k v hkv) _ (Sum.elim
      (fun u : sideExt T Vext k v ↦ ψ u.val (i_kv u) (w_kv β u))
      (fun u : sideExt T Vext v k ↦ ψ u.val (i_vk u) (w_vk γ u))) fun u ↦ by
      rcases h : extCutEquiv hT Vext k v hkv u with ⟨u', hu'⟩ | ⟨u', hu'⟩
      · have hu_eq : u = u' := by rw [← (extCutEquiv hT Vext k v hkv).symm_apply_apply u, h]; rfl
        subst hu_eq
        rw [spliceSide_of_mem (Y := fun u ↦ Fin (n u)) hT hkv _ _ hu',
          spliceSide_of_mem hT hkv _ _ hu']; rfl
      · have hu_eq : u = u' := by rw [← (extCutEquiv hT Vext k v hkv).symm_apply_apply u, h]; rfl
        subst hu_eq
        have hnot : u.val ∉ T.edgeSide k v := (mem_edgeSide_swap_iff_notMem hT hkv).mp hu'
        rw [spliceSide_of_notMem (Y := fun u ↦ Fin (n u)) hT hkv _ _ hnot,
          spliceSide_of_notMem hT hkv _ _ hnot]; rfl,
      Fintype.prod_sum_type]; rfl
  rw [hprod]; ring
end SketchingAndInterpolation

/-! ### 2. Pseudoinverse and Euclidean least-squares recovery -/

section PinvAndLeastSquares
variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
variable {Vext : Finset V} {n : Vext → ℕ} {r : T.edgeSet → ℕ}

/-- Over a star-ordered field, if `A.mulVec` is injective, then `A.pinv * A = 1`. -/
theorem pinv_mul_self_of_mulVec_injective {R m n' : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype m] [Fintype n'] [DecidableEq n'] {A : Matrix m n' R}
    (hA : Function.Injective A.mulVec) : A.pinv * A = 1 := by
  have hunit : IsUnit (Aᴴ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp
    ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hA)
  rw [Matrix.pinv_eq_of_mulVec_injective hA, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit]

/-- **Pseudoinverse `B_k` recovery** over any star-ordered field `R`. -/
theorem TreeTensor.sketchedExtRHS_eq_pinv_mulVec {R : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] {X : Vext → Type*} (G : TreeTensor T Vext n r R)
    (hT : T.IsTree) (ψ : (u : Vext) → Fin (n u) → X u → R) (k : Vext)
    {μType : Type*} [Fintype μType] (w_k : μType → X k)
    (hinj : Function.Injective (nodeSketchMatrix ψ k w_k).mulVec)
    {ι : T.neighborSet k.val → Type*}
    (w_nbr : (v : T.neighborSet k.val) → ι v → ((u : sideExt T Vext v.val k.val) → X u.val))
    (β : (v : T.neighborSet k.val) → ι v) :
    (fun i_k ↦ G.sketchedExtRHS hT k
      (fun v ↦ pointSketchTensor (T := T) (n := n) ψ v.val k.val (w_nbr v)) i_k β) =
      (nodeSketchMatrix ψ k w_k).pinv *ᵥ
        (fun μ ↦ G.evalFun ψ (spliceStarExt hT k (w_k μ) (fun v ↦ w_nbr v (β v)))) := by
  have hmul : (fun μ ↦ G.evalFun ψ (spliceStarExt hT k (w_k μ) (fun v ↦ w_nbr v (β v)))) =
      nodeSketchMatrix ψ k w_k *ᵥ fun i_k ↦ G.sketchedExtRHS hT k
        (fun v ↦ pointSketchTensor (T := T) (n := n) ψ v.val k.val (w_nbr v)) i_k β :=
    funext fun μ ↦ (G.nodeSketchMatrix_mulVec_sketchedExtRHS hT ψ k w_k w_nbr β μ).symm
  rw [hmul, Matrix.mulVec_mulVec, pinv_mul_self_of_mulVec_injective hinj, Matrix.one_mulVec]

/-- Over `[RCLike 𝕜]`, `B_k(·, β)` is a Euclidean least-squares solution to the `B_k` system. -/
theorem TreeTensor.isLeastSquaresSol_sketchedExtRHS {𝕜 : Type*} [RCLike 𝕜] {X : Vext → Type*}
    (G : TreeTensor T Vext n r 𝕜) (hT : T.IsTree) (ψ : (u : Vext) → Fin (n u) → X u → 𝕜)
    (k : Vext) {μType : Type*} [Fintype μType] (w_k : μType → X k)
    {ι : T.neighborSet k.val → Type*}
    (w_nbr : (v : T.neighborSet k.val) → ι v → ((u : sideExt T Vext v.val k.val) → X u.val))
    (β : (v : T.neighborSet k.val) → ι v) :
    (nodeSketchMatrix ψ k w_k).IsLeastSquaresSol
      (WithLp.toLp 2 fun μ ↦ G.evalFun ψ (spliceStarExt hT k (w_k μ) (fun v ↦ w_nbr v (β v))))
      (WithLp.toLp 2 fun i_k ↦ G.sketchedExtRHS hT k
        (fun v ↦ pointSketchTensor (T := T) (n := n) ψ v.val k.val (w_nbr v)) i_k β) := by
  refine Matrix.isLeastSquaresSol_of_toEuclideanLin_eq ?_
  apply (WithLp.ofLp_injective 2).eq_iff.mp; ext μ
  exact G.nodeSketchMatrix_mulVec_sketchedExtRHS hT ψ k w_k w_nbr β μ

/-- **Unique Euclidean least-squares characterization of `B_k` recovery** over `[RCLike 𝕜]`. -/
theorem TreeTensor.isLeastSquaresSol_sketchedExtRHS_iff {𝕜 : Type*} [RCLike 𝕜] {X : Vext → Type*}
    (G : TreeTensor T Vext n r 𝕜) (hT : T.IsTree) (ψ : (u : Vext) → Fin (n u) → X u → 𝕜)
    (k : Vext) {μType : Type*} [Fintype μType] (w_k : μType → X k)
    (hinj : Function.Injective (nodeSketchMatrix ψ k w_k).mulVec)
    {ι : T.neighborSet k.val → Type*}
    (w_nbr : (v : T.neighborSet k.val) → ι v → ((u : sideExt T Vext v.val k.val) → X u.val))
    (β : (v : T.neighborSet k.val) → ι v) (y : EuclideanSpace 𝕜 (Fin (n k))) :
    (nodeSketchMatrix ψ k w_k).IsLeastSquaresSol
        (WithLp.toLp 2 fun μ ↦ G.evalFun ψ (spliceStarExt hT k (w_k μ) (fun v ↦ w_nbr v (β v))))
        y ↔
      y = WithLp.toLp 2 ((nodeSketchMatrix ψ k w_k).pinv *ᵥ
        fun μ ↦ G.evalFun ψ (spliceStarExt hT k (w_k μ) (fun v ↦ w_nbr v (β v)))) := by
  classical
  let q : EuclideanSpace 𝕜 μType :=
    WithLp.toLp 2 fun μ ↦ G.evalFun ψ (spliceStarExt hT k (w_k μ) (fun v ↦ w_nbr v (β v)))
  have hlin_inj : Function.Injective (nodeSketchMatrix ψ k w_k).toEuclideanLin := fun u v huv ↦
    (WithLp.ofLp_injective 2).eq_iff.mp (hinj ((WithLp.ofLp_injective 2).eq_iff.mpr huv))
  rw [Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq]
  have hrhs : (nodeSketchMatrix ψ k w_k * (nodeSketchMatrix ψ k w_k).pinv).toEuclideanLin q =
      (nodeSketchMatrix ψ k w_k).toEuclideanLin
        (WithLp.toLp 2 ((nodeSketchMatrix ψ k w_k).pinv *ᵥ q.ofLp)) := by
    apply (WithLp.ofLp_injective 2).eq_iff.mp
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hrhs, hlin_inj.eq_iff]
end PinvAndLeastSquares

/-! ### 3. Gauge invariance, Kronecker injectivity, and exact recovery -/

section GaugeAndExactRecovery
variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
variable {Vext : Finset V} {n : Vext → ℕ} {r r' : T.edgeSet → ℕ} {R : Type*}

/-- Applies a gauge transformation `M` across every half-edge of `G`. -/
def TreeTensor.gaugeTransform [CommSemiring R] (G : TreeTensor T Vext n r R)
    (M : ∀ ⦃u v : V⦄ (h : T.Adj u v), Matrix (Fin (r' ⟨s(u, v), h⟩)) (Fin (r ⟨s(u, v), h⟩)) R) :
    TreeTensor T Vext n r' R where
  extCore k i_k :=
      Matrix.multilinearContract (fun v : T.neighborSet k.val ↦ M v.property) (G.extCore k i_k)
  intCore k := Matrix.multilinearContract (fun v : T.neighborSet k.val ↦ M v.property) (G.intCore k)

@[simp, grind =] theorem TreeTensor.gaugeTransform_extCore [CommSemiring R]
    (G : TreeTensor T Vext n r R)
    (M : ∀ ⦃u v : V⦄ (h : T.Adj u v), Matrix (Fin (r' ⟨s(u, v), h⟩)) (Fin (r ⟨s(u, v), h⟩)) R)
    (k : Vext) (i_k : Fin (n k)) :
    (G.gaugeTransform M).extCore k i_k =
      Matrix.multilinearContract (fun v : T.neighborSet k.val ↦ M v.property)
          (G.extCore k i_k) := rfl

@[simp, grind =] theorem TreeTensor.gaugeTransform_intCore [CommSemiring R]
    (G : TreeTensor T Vext n r R)
    (M : ∀ ⦃u v : V⦄ (h : T.Adj u v), Matrix (Fin (r' ⟨s(u, v), h⟩)) (Fin (r ⟨s(u, v), h⟩)) R)
    (k : {w : V // w ∉ Vext}) :
    (G.gaugeTransform M).intCore k =
      Matrix.multilinearContract (fun v : T.neighborSet k.val ↦ M v.property) (G.intCore k) := rfl

private def vertexCore (G : TreeTensor T Vext n r R) (i : (k : Vext) → Fin (n k)) (k : V) :
    ((v : T.neighborSet k) → Fin (r ⟨s(k, v.val), v.property⟩)) → R :=
  if hk : k ∈ Vext then G.extCore ⟨k, hk⟩ (i ⟨k, hk⟩) else G.intCore ⟨k, hk⟩

private lemma eval_eq_sum_prod_univ [CommSemiring R] (G : TreeTensor T Vext n r R)
    (i : (k : Vext) → Fin (n k)) :
    G.eval i = ∑ α : (e : T.edgeSet) → Fin (r e),
      ∏ k : V, vertexCore G i k (restrictBond α k) := by
  rw [TreeTensor.eval_def]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  let eV : V ≃ Vext ⊕ {w : V // w ∉ Vext} :=
    { toFun := fun k ↦ if hk : k ∈ Vext then Sum.inl ⟨k, hk⟩ else Sum.inr ⟨k, hk⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun k ↦ by by_cases hk : k ∈ Vext <;> simp [hk]
      right_inv := by rintro (⟨k, hk⟩ | ⟨k, hk⟩) <;> simp [hk] }
  symm; rw [← eV.symm.prod_comp, Fintype.prod_sum_type]
  congr 1 <;> refine Finset.prod_congr rfl fun k _ ↦ by simp [eV, vertexCore, k.property]

private lemma edgeOutAdj {V' : Type*} {T' : SimpleGraph V'} {e : T'.edgeSet} :
    T'.Adj e.val.out.1 e.val.out.2 := by
  have he : s(e.val.out.1, e.val.out.2) = e.val :=
      e.val.out_eq; rw [← mem_edgeSet, he]; exact e.property

private lemma dart_ext {V' : Type*} {T' : SimpleGraph V'} {k₁ k₂ : V'} {v₁ : T'.neighborSet k₁}
    {v₂ : T'.neighborSet k₂} (hk : k₁ = k₂) (hv : v₁.val = v₂.val) :
    (⟨k₁, v₁⟩ : Σ k, T'.neighborSet k) = ⟨k₂, v₂⟩ := by
  cases hk; exact congrArg (Sigma.mk k₁) (Subtype.ext hv)

private noncomputable def edgeDartEquiv {V' : Type*} (T' : SimpleGraph V') :
    T'.edgeSet × Bool ≃ Σ k : V', T'.neighborSet k := by
  classical
  exact
    { toFun := fun eb ↦ if eb.2 then ⟨eb.1.val.out.2, ⟨eb.1.val.out.1, (edgeOutAdj (e :=
        eb.1)).symm⟩⟩
        else ⟨eb.1.val.out.1, ⟨eb.1.val.out.2, edgeOutAdj (e := eb.1)⟩⟩
      invFun := fun kv ↦ (⟨s(kv.1, kv.2.val), kv.2.property⟩, decide
          ((⟨s(kv.1, kv.2.val), kv.2.property⟩ :
        T'.edgeSet).val.out.1 ≠ kv.1))
      left_inv := fun ⟨e, b⟩ ↦ by
        have hne : e.val.out.1 ≠ e.val.out.2 := T'.ne_of_adj (edgeOutAdj (e := e))
        cases b
        · let e' : T'.edgeSet := ⟨s(e.val.out.1, e.val.out.2), edgeOutAdj (e := e)⟩
          have he : e' = e := Subtype.ext e.val.out_eq
          refine Prod.ext he ?_; change decide (e'.val.out.1 ≠ e.val.out.1) = false; rw [he]; simp
        · let e' : T'.edgeSet := ⟨s(e.val.out.2, e.val.out.1), (edgeOutAdj (e := e)).symm⟩
          have he : e' = e := Subtype.ext (Sym2.eq_swap.trans e.val.out_eq)
          refine Prod.ext he ?_; change decide (e'.val.out.1 ≠ e.val.out.2) = true
          rw [he]; simp [hne]
      right_inv := fun ⟨k, ⟨v, hkv⟩⟩ ↦ by
        let e : T'.edgeSet := ⟨s(k, v), hkv⟩
        have hpair : (e.val.out.1 = k ∧ e.val.out.2 = v) ∨ (e.val.out.1 = v ∧ e.val.out.2 = k) :=
          Sym2.eq_iff.mp e.val.out_eq
        by_cases h1 : e.val.out.1 = k
        · have h2 : e.val.out.2 = v :=
            (hpair.resolve_right fun h ↦ T'.ne_of_adj hkv (h1.symm.trans h.1)).2
          dsimp only; rw [decide_eq_false (not_not.mpr h1)]; exact dart_ext h1 h2
        · have h2 : e.val.out.1 = v ∧ e.val.out.2 = k := hpair.resolve_left fun h ↦ h1 h.1
          dsimp only; rw [decide_eq_true h1]; exact dart_ext h2.2 h2.1 }

private noncomputable def dartSplitEquiv {V' : Type*} (T' : SimpleGraph V') (r : T'.edgeSet → ℕ) :
    ((k : V') → (v : T'.neighborSet k) → Fin (r ⟨s(k, v.val), v.property⟩)) ≃
      ((e : T'.edgeSet) → Fin (r e)) × ((e : T'.edgeSet) → Fin (r e)) := by
  classical
  exact
    { toFun := fun α_v ↦
        (fun e ↦ Fin.cast (congrArg r (Subtype.ext e.val.out_eq))
            (α_v e.val.out.1 ⟨e.val.out.2, edgeOutAdj (e := e)⟩),
         fun e ↦ Fin.cast (congrArg r (Subtype.ext (Sym2.eq_swap.trans e.val.out_eq)))
            (α_v e.val.out.2 ⟨e.val.out.1, (edgeOutAdj (e := e)).symm⟩))
      invFun := fun p k v ↦
        let e : T'.edgeSet := ⟨s(k, v.val), v.property⟩
        if e.val.out.1 = k then p.1 e else p.2 e
      left_inv := fun α_v ↦ funext fun k ↦ funext fun ⟨v, hkv⟩ ↦ by
        let e : T'.edgeSet := ⟨s(k, v), hkv⟩
        have hpair : (e.val.out.1 = k ∧ e.val.out.2 = v) ∨ (e.val.out.1 = v ∧ e.val.out.2 = k) :=
          Sym2.eq_iff.mp e.val.out_eq
        dsimp only; split_ifs with h1
        · have h2 : e.val.out.2 = v :=
            (hpair.resolve_right fun h' ↦ T'.ne_of_adj hkv (h1.symm.trans h'.1)).2
          exact Fin.ext (by simpa using congrArg (fun kv : Σ k, T'.neighborSet k ↦
            (α_v kv.1 kv.2).val) (dart_ext (T' := T') h1 h2))
        · have h2 : e.val.out.1 = v ∧ e.val.out.2 = k := hpair.resolve_left fun h' ↦ h1 h'.1
          exact Fin.ext (by simpa using congrArg (fun kv : Σ k, T'.neighborSet k ↦
            (α_v kv.1 kv.2).val) (dart_ext (T' := T') h2.2 h2.1))
      right_inv := fun ⟨p₁, p₂⟩ ↦ Prod.ext (funext fun e ↦ by
        let e' : T'.edgeSet := ⟨s(e.val.out.1, e.val.out.2), edgeOutAdj (e := e)⟩
        have he : e' = e := Subtype.ext e.val.out_eq
        have h1 : e'.val.out.1 = e.val.out.1 := by rw [he]
        refine Fin.ext ?_; dsimp only; split_ifs with h'
        · exact congrArg (fun x : T'.edgeSet ↦ (p₁ x).val) he
        · exact absurd h1 h')
        (funext fun e ↦ by
          let e' : T'.edgeSet := ⟨s(e.val.out.2, e.val.out.1), (edgeOutAdj (e := e)).symm⟩
          have he : e' = e := Subtype.ext (Sym2.eq_swap.trans e.val.out_eq)
          have h1 : e'.val.out.1 ≠ e.val.out.2 := by
              rw [he]; exact T'.ne_of_adj (edgeOutAdj (e := e))
          refine Fin.ext ?_; dsimp only; split_ifs with h'
          · exact absurd h' h1
          · exact congrArg (fun x : T'.edgeSet ↦ (p₂ x).val) he) }

/-- **Gauge invariance of discrete TTN contraction**. -/
theorem TreeTensor.eval_gaugeTransform [CommSemiring R] (G : TreeTensor T Vext n r R)
    (M : ∀ ⦃u v : V⦄ (h : T.Adj u v), Matrix (Fin (r' ⟨s(u, v), h⟩)) (Fin (r ⟨s(u, v), h⟩)) R)
    (hM : ∀ ⦃u v : V⦄ (h : T.Adj u v), (M h)ᵀ * castEdgeMat h (M h.symm) = 1) :
    (G.gaugeTransform M).eval = G.eval := by
  ext i; rw [eval_eq_sum_prod_univ, eval_eq_sum_prod_univ]
  have hcore : ∀ (β : (e : T.edgeSet) → Fin (r' e)) (k : V),
      vertexCore (G.gaugeTransform M) i k (restrictBond β k) =
        ∑ α_k : (v : T.neighborSet k) → Fin (r ⟨s(k, v.val), v.property⟩),
          (∏ v : T.neighborSet k, M v.property (β ⟨s(k, v.val), v.property⟩)
              (α_k v)) * vertexCore G i k α_k :=
    fun β k ↦ by by_cases hk : k ∈ Vext <;> simp [vertexCore, hk, Matrix.multilinearContract_apply]
  simp_rw [hcore, Fintype.prod_sum]; rw [Finset.sum_comm]
  have hswap : ∀ α_v : (k : V) → (v : T.neighborSet k) → Fin (r ⟨s(k, v.val), v.property⟩),
      (∑ β : (e : T.edgeSet) → Fin (r' e),
        ∏ k : V, (∏ v : T.neighborSet k, M v.property (β ⟨s(k, v.val), v.property⟩) (α_v k v)) *
          vertexCore G i k (α_v k)) =
      (∏ e : T.edgeSet, if (dartSplitEquiv T r α_v).1 e = (dartSplitEquiv T r α_v).2 e then 1
        else 0) * ∏ k : V, vertexCore G i k (α_v k) := by
    intro α_v; simp_rw [Finset.prod_mul_distrib, ← Finset.sum_mul]; congr 1
    have hre : ∀ β : (e : T.edgeSet) → Fin (r' e),
        (∏ k : V, ∏ v : T.neighborSet k, M v.property (β ⟨s(k, v.val), v.property⟩) (α_v k v)) =
        ∏ e : T.edgeSet,
          (M (edgeOutAdj (e := e))
              (Fin.cast (congrArg r' (Subtype.ext e.val.out_eq.symm)) (β e))
              (α_v e.val.out.1 ⟨e.val.out.2, edgeOutAdj (e := e)⟩) *
            M (edgeOutAdj (e := e)).symm
              (Fin.cast (congrArg r' (Subtype.ext (Sym2.eq_swap.trans e.val.out_eq).symm)) (β e))
              (α_v e.val.out.2 ⟨e.val.out.1, (edgeOutAdj (e := e)).symm⟩)) := fun β ↦ by
      rw [← Fintype.prod_sigma', ← (edgeDartEquiv T).prod_comp, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun e _ ↦ ?_; rw [Fintype.prod_bool, mul_comm]
      have h1 : (⟨s(e.val.out.1, e.val.out.2), edgeOutAdj (e := e)⟩ : T.edgeSet) = e :=
        Subtype.ext e.val.out_eq
      have h2 : (⟨s(e.val.out.2, e.val.out.1), (edgeOutAdj (e := e)).symm⟩ : T.edgeSet) = e :=
        Subtype.ext (Sym2.eq_swap.trans e.val.out_eq)
      congr 1
      · change M (edgeOutAdj (e := e)) (β _) _ = M (edgeOutAdj (e := e)) (Fin.cast _ (β e)) _
        exact congrArg (fun x ↦ M (edgeOutAdj (e := e)) x _)
          (Fin.ext (congrArg (fun y : T.edgeSet ↦ (β y).val) h1))
      · change M (edgeOutAdj (e := e)).symm (β _) _ =
          M (edgeOutAdj (e := e)).symm (Fin.cast _ (β e)) _
        exact congrArg (fun x ↦ M (edgeOutAdj (e := e)).symm x _)
          (Fin.ext (congrArg (fun y : T.edgeSet ↦ (β y).val) h2))
    simp_rw [hre]
    rw [← Fintype.prod_sum (fun e (β_e : Fin (r' e)) ↦
      M (edgeOutAdj (e := e)) (Fin.cast (congrArg r' (Subtype.ext e.val.out_eq.symm)) β_e)
        (α_v e.val.out.1 ⟨e.val.out.2, edgeOutAdj (e := e)⟩) *
      M (edgeOutAdj (e := e)).symm
        (Fin.cast (congrArg r' (Subtype.ext (Sym2.eq_swap.trans e.val.out_eq).symm)) β_e)
        (α_v e.val.out.2 ⟨e.val.out.1, (edgeOutAdj (e := e)).symm⟩))]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    have hMe := congr_fun (congr_fun (hM (edgeOutAdj (e := e)))
      (α_v e.val.out.1 ⟨e.val.out.2, edgeOutAdj (e := e)⟩))
      (adjEdgeCast r (edgeOutAdj (e := e)).symm
        (α_v e.val.out.2 ⟨e.val.out.1, (edgeOutAdj (e := e)).symm⟩))
    simp only [Matrix.mul_apply, Matrix.transpose_apply, castEdgeMat_apply, Matrix.one_apply,
      Fin.ext_iff, adjEdgeCast_val] at hMe
    have hfin_eq : ((dartSplitEquiv T r α_v).1 e = (dartSplitEquiv T r α_v).2 e) ↔
        ((α_v e.val.out.1 ⟨e.val.out.2, edgeOutAdj (e := e)⟩).val =
          (α_v e.val.out.2 ⟨e.val.out.1, (edgeOutAdj (e := e)).symm⟩).val) := by
      simp only [dartSplitEquiv, Equiv.coe_fn_mk, Fin.ext_iff]; rfl
    simp_rw [hfin_eq]; rw [← hMe]
    exact Fintype.sum_equiv (finCongr (congrArg r' (Subtype.ext e.val.out_eq.symm))) _ _ fun _ ↦ rfl
  simp_rw [hswap]; rw [← (dartSplitEquiv T r).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α₀ _ ↦ ?_; rw [Finset.sum_eq_single α₀]
  · have hprod1 : (∏ e : T.edgeSet, if (dartSplitEquiv T r
        ((dartSplitEquiv T r).symm (α₀, α₀))).1 e =
        (dartSplitEquiv T r ((dartSplitEquiv T r).symm (α₀, α₀))).2 e then (1 : R) else 0) = 1 :=
      Finset.prod_eq_one fun e _ ↦ by rw [(dartSplitEquiv T r).apply_symm_apply]; simp
    have he1 : ∀ e : T.edgeSet, (⟨s(e.val.out.1, e.val.out.2), edgeOutAdj (e :=
        e)⟩ : T.edgeSet) = e :=
      fun e ↦ Subtype.ext e.val.out_eq
    have he2 : ∀ e : T.edgeSet,
        (⟨s(e.val.out.2, e.val.out.1), (edgeOutAdj (e := e)).symm⟩ : T.edgeSet) = e :=
      fun e ↦ Subtype.ext (Sym2.eq_swap.trans e.val.out_eq)
    have hres : (fun k ↦ restrictBond α₀ k) = (dartSplitEquiv T r).symm (α₀, α₀) := by
      apply (dartSplitEquiv T r).injective; rw [(dartSplitEquiv T r).apply_symm_apply]
      exact Prod.ext
        (funext fun e ↦ Fin.ext (congrArg (fun y : T.edgeSet ↦ (α₀ y).val) (he1 e)))
        (funext fun e ↦ Fin.ext (congrArg (fun y : T.edgeSet ↦ (α₀ y).val) (he2 e)))
    rw [hprod1, one_mul, ← hres]
  · intro α₁ _ hne; obtain ⟨e, he⟩ := Function.ne_iff.mp (Ne.symm hne)
    rw [Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he]), zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- **Gauge invariance of functional TTN evaluation**. -/
theorem TreeTensor.evalFun_gaugeTransform [CommSemiring R] {X : Vext → Type*}
    (G : TreeTensor T Vext n r R)
    (M : ∀ ⦃u v : V⦄ (h : T.Adj u v), Matrix (Fin (r' ⟨s(u, v), h⟩)) (Fin (r ⟨s(u, v), h⟩)) R)
    (hM : ∀ ⦃u v : V⦄ (h : T.Adj u v), (M h)ᵀ * castEdgeMat h (M h.symm) = 1)
    (ψ : (k : Vext) → Fin (n k) → X k → R) :
    (G.gaugeTransform M).evalFun ψ = G.evalFun ψ := by
  ext x; rw [TreeTensor.evalFun_eq_sum_eval_mul_prod, TreeTensor.evalFun_eq_sum_eval_mul_prod,
    G.eval_gaugeTransform M hM]

private lemma multilinearContract_injective_fin {R : Type*} [CommSemiring R] :
    ∀ (m : ℕ) {Θ Ω : Fin m → Type*} [∀ k, Fintype (Θ k)]
      {U : (k : Fin m) → Matrix (Ω k) (Θ k) R},
      (∀ k, Function.Injective (U k).mulVec) → Function.Injective (Matrix.multilinearContract U)
  | 0, _, _, _, U, _, G₁, G₂, hG => by
    ext θ
    have h0 : ∀ G : ((k : Fin 0) → _) → R, G θ = Matrix.multilinearContract U G finZeroElim :=
      fun G ↦ by
        rw [Matrix.multilinearContract_apply, Fintype.sum_unique]
        simp [Subsingleton.elim θ default]
    rw [h0 G₁, h0 G₂, hG]
  | m + 1, Θ, Ω, _, U, hU, G₁, G₂, hG => by
    let eΘ : Θ 0 × ((j : Fin m) → Θ j.succ) ≃ ((k : Fin (m + 1)) → Θ k) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun θ ↦ (θ 0, Fin.tail θ)
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun θ ↦ Fin.cons_self_tail θ }
    have hstep : ∀ (G : ((k : Fin (m + 1)) → Θ k) → R) (ω₀ : Ω 0) (ω' : (j : Fin m) → Ω j.succ),
        Matrix.multilinearContract U G (Fin.cons ω₀ ω') =
          Matrix.multilinearContract (fun (j : Fin m) ↦ U j.succ)
            (fun θ' ↦ ((U 0) *ᵥ (fun θ₀ ↦ G (Fin.cons θ₀ θ'))) ω₀) ω' := fun G ω₀ ω' ↦ by
      rw [Matrix.multilinearContract_apply, Matrix.multilinearContract_apply, ← eΘ.sum_comp,
        Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun θ' _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, eΘ, Equiv.coe_fn_mk,
        Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      exact Finset.sum_congr rfl fun θ₀ _ ↦ by ring
    have hslice : ∀ ω₀ : Ω 0,
        (fun θ' ↦ ((U 0) *ᵥ (fun θ₀ ↦ G₁ (Fin.cons θ₀ θ'))) ω₀) =
          (fun θ' ↦ ((U 0) *ᵥ (fun θ₀ ↦ G₂ (Fin.cons θ₀ θ'))) ω₀) := fun ω₀ ↦
      multilinearContract_injective_fin m (fun (j : Fin m) ↦ hU j.succ)
        (funext fun ω' ↦ by rw [← hstep, ← hstep, hG])
    ext θ
    have hpt := congr_fun (hU 0 (funext fun ω₀ ↦ congr_fun (hslice ω₀) (Fin.tail θ))) (θ 0)
    simpa only [Fin.cons_self_tail] using hpt

/-- **Multilinear / Kronecker product injectivity**. -/
theorem multilinearContract_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ Ω : ι → Type*} [∀ k, Fintype (Θ k)] {R : Type*} [CommSemiring R]
    {U : (k : ι) → Matrix (Ω k) (Θ k) R} (hU : ∀ k : ι, Function.Injective (U k).mulVec) :
    Function.Injective (Matrix.multilinearContract U) := by
  let σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  intro G₁ G₂ hG
  have hG' : Matrix.multilinearContract (fun k ↦ U (σ k)) (Matrix.permuteModes R σ G₁) =
      Matrix.multilinearContract (fun k ↦ U (σ k)) (Matrix.permuteModes R σ G₂) := by
    ext ω'; simp only [Matrix.multilinearContract_apply, Matrix.permuteModes_apply]
    have h1 := congr_fun hG (Equiv.piCongrLeft Ω σ ω')
    simp only [Matrix.multilinearContract_apply] at h1
    rw [← (Equiv.piCongrLeft Θ σ).sum_comp, ← (Equiv.piCongrLeft Θ σ).sum_comp] at h1
    have hterm : ∀ (G : ((k : ι) → Θ k) → R),
        (∑ θ' : (k : Fin (Fintype.card ι)) → Θ (σ k),
          (∏ k, U (σ k) (ω' k) (θ' k)) * G (Equiv.piCongrLeft Θ σ θ')) =
        ∑ θ' : (k : Fin (Fintype.card ι)) → Θ (σ k),
          (∏ k : ι, U k (Equiv.piCongrLeft Ω σ ω' k) (Equiv.piCongrLeft Θ σ θ' k)) *
            G (Equiv.piCongrLeft Θ σ θ') := fun G ↦ by
      refine Finset.sum_congr rfl fun θ' _ ↦ congr_arg (· * G _) ?_
      rw [← σ.prod_comp]; exact Finset.prod_congr rfl fun k _ ↦ by
        simp [Equiv.piCongrLeft_apply_apply]
    rw [hterm G₁, hterm G₂]; exact h1
  exact (Matrix.permuteModes R σ).injective
    (multilinearContract_injective_fin _ (fun k ↦ hU (σ k)) hG')

/-- Over any field `K`, if `A.mulVec` is injective then `A` admits a left inverse `L * A = 1`. -/
theorem exists_left_inv_of_mulVec_injective {K m r₀ : Type*} [Field K] [Fintype m] [Fintype r₀]
    [DecidableEq r₀] {A : Matrix m r₀ K} (hA : Function.Injective A.mulVec) :
    ∃ L : Matrix r₀ m K, L * A = 1 := by
  classical
  obtain ⟨g, hg⟩ := A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hA)
  refine ⟨LinearMap.toMatrix' g, Matrix.mulVecLin_injective ?_⟩
  rw [Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix', Matrix.mulVecLin_one]; exact hg

/-- **Exact gauge uniqueness of full-rank matrix factorizations**. -/
theorem existsUnique_gauge_of_factor_mul_transpose_eq {K m n₀ r₀ : Type*} [Field K]
    [Finite m] [Finite n₀] [Fintype r₀] [DecidableEq r₀]
    {A : Matrix m r₀ K} {B : Matrix n₀ r₀ K} {U : Matrix m r₀ K} {W : Matrix n₀ r₀ K}
    (hA : Function.Injective A.mulVec) (hB : Function.Injective B.mulVec)
    (hZ : A * Bᵀ = U * Wᵀ) :
    ∃! Q : Matrix r₀ r₀ K, IsUnit Q ∧ U = A * Q ∧ W = B * (Q⁻¹)ᵀ := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n₀
  obtain ⟨LA, hLA⟩ := exists_left_inv_of_mulVec_injective hA
  obtain ⟨LB, hLB⟩ := exists_left_inv_of_mulVec_injective hB
  have hBL : Bᵀ * LBᵀ = 1 := by rw [← Matrix.transpose_mul, hLB, Matrix.transpose_one]
  let Q : Matrix r₀ r₀ K := LA * U; let Q' : Matrix r₀ r₀ K := Wᵀ * LBᵀ
  have hQQ' : Q * Q' = 1 := by
    calc Q * Q' = LA * (U * Wᵀ) * LBᵀ := by simp only [Q, Q', Matrix.mul_assoc]
      _ = (LA * A) * (Bᵀ * LBᵀ) := by rw [← hZ]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hLA, hBL, Matrix.mul_one]
  have hQ'Q : Q' * Q = 1 := mul_eq_one_comm.mp hQQ'
  have hQinv : Q⁻¹ = Q' := Matrix.inv_eq_right_inv hQQ'
  have hUQ' : U * Q' = A := by
    calc U * Q' = (U * Wᵀ) * LBᵀ := by simp only [Q', Matrix.mul_assoc]
      _ = A * (Bᵀ * LBᵀ) := by rw [← hZ, Matrix.mul_assoc]
      _ = A := by rw [hBL, Matrix.mul_one]
  have hU : U = A * Q := by
    calc U = U * (Q' * Q) := by rw [hQ'Q, Matrix.mul_one]
      _ = (U * Q') * Q := (Matrix.mul_assoc U Q' Q).symm
      _ = A * Q := by rw [hUQ']
  have hQW : Q * Wᵀ = Bᵀ := by
    calc Q * Wᵀ = LA * (U * Wᵀ) := by simp only [Q, Matrix.mul_assoc]
      _ = (LA * A) * Bᵀ := by rw [← hZ, Matrix.mul_assoc]
      _ = Bᵀ := by rw [hLA, Matrix.one_mul]
  have hW : W = B * (Q⁻¹)ᵀ := by
    have hWT : Wᵀ = Q' * Bᵀ := by
      calc Wᵀ = (Q' * Q) * Wᵀ := by rw [hQ'Q, Matrix.one_mul]
        _ = Q' * (Q * Wᵀ) := by rw [Matrix.mul_assoc]
        _ = Q' * Bᵀ := by rw [hQW]
    rw [hQinv, ← Matrix.transpose_transpose W, hWT, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  refine ⟨Q, ⟨⟨⟨Q, Q', hQQ', hQ'Q⟩, rfl⟩, hU, hW⟩, fun Q₁ ⟨_, hU₁, _⟩ ↦ ?_⟩
  calc Q₁ = (LA * A) * Q₁ := by rw [hLA, Matrix.one_mul]
    _ = LA * (A * Q₁) := Matrix.mul_assoc _ _ _
    _ = Q := by rw [← hU₁]

/-- **Gauge-transported core uniqueness and exact recovery (commutative ring version)**. -/
theorem TreeTensor.existsUnique_core_of_gauge_sketched [CommRing R] (G : TreeTensor T Vext n r R)
    (hT : T.IsTree) {ι : ∀ ⦃u v : V⦄, T.Adj u v → Type*}
    (S : ∀ ⦃u v : V⦄ (h : T.Adj u v), ι h → ((w : sideExt T Vext u v) → Fin (n w.val)) → R)
    (hA_inj : ∀ ⦃u v : V⦄ (h : T.Adj u v), Function.Injective (G.sketchedFactor h (S h)).mulVec)
    (Q : ∀ ⦃u v : V⦄ (h : T.Adj u v), Matrix (Fin (r ⟨s(u, v), h⟩)) (Fin (r ⟨s(u, v), h⟩)) R)
    (hQ : ∀ ⦃u v : V⦄ (h : T.Adj u v), Q h * (castEdgeMat h (Q h.symm))ᵀ = 1)
    (U : ∀ ⦃u v : V⦄ (h : T.Adj u v), Matrix (ι h) (Fin (r ⟨s(u, v), h⟩)) R)
    (hU : ∀ ⦃u v : V⦄ (h : T.Adj u v), U h = G.sketchedFactor h (S h) * Q h) :
    let Gtilde : TreeTensor T Vext n r R := G.gaugeTransform (fun _ _ h ↦ (Q h)ᵀ)
    (∀ (k : Vext) (i_k : Fin (n k)),
      Matrix.multilinearContract (fun v : T.neighborSet k.val ↦
          castEdgeCols v.property (U ((T.mem_neighborSet k.val v.val).mp v.property).symm))
              (Gtilde.extCore k i_k) =
        G.sketchedExtRHS hT k (fun v ↦ S ((T.mem_neighborSet k.val v.val).mp v.property).symm) i_k ∧
      ∀ core_k, Matrix.multilinearContract (fun v : T.neighborSet k.val ↦
          castEdgeCols v.property (U ((T.mem_neighborSet k.val v.val).mp v.property).symm)) core_k =
          G.sketchedExtRHS hT k (fun v ↦ S
              ((T.mem_neighborSet k.val v.val).mp v.property).symm) i_k →
          core_k = Gtilde.extCore k i_k) ∧
    (∀ (k : {w : V // w ∉ Vext}),
      Matrix.multilinearContract (fun v : T.neighborSet k.val ↦
          castEdgeCols v.property (U ((T.mem_neighborSet k.val v.val).mp v.property).symm))
              (Gtilde.intCore k) =
        G.sketchedIntRHS hT k (fun v ↦ S ((T.mem_neighborSet k.val v.val).mp v.property).symm) ∧
      ∀ core_k, Matrix.multilinearContract (fun v : T.neighborSet k.val ↦
          castEdgeCols v.property (U ((T.mem_neighborSet k.val v.val).mp v.property).symm)) core_k =
          G.sketchedIntRHS hT k (fun v ↦ S ((T.mem_neighborSet k.val v.val).mp v.property).symm) →
          core_k = Gtilde.intCore k) ∧
    Gtilde.eval = G.eval ∧
    (∀ {X : Vext → Type*} (ψ : (k : Vext) → Fin (n k) → X k → R),
      Gtilde.evalFun ψ = G.evalFun ψ) := by
  intro Gtilde
  have hQ_left : ∀ ⦃u v : V⦄ (h : T.Adj u v), castEdgeMat h (Q h.symm) * (Q h)ᵀ = 1 :=
    fun _ _ h ↦ by
      simpa [castEdgeMat_mul, transpose_castEdgeMat] using congrArg (castEdgeMat h) (hQ h.symm)
  have hQ_comm : ∀ ⦃u v : V⦄ (h : T.Adj u v), (Q h)ᵀ * castEdgeMat h (Q h.symm) = 1 :=
    fun _ _ h ↦ mul_eq_one_comm.mp (hQ_left h)
  have hM : ∀ ⦃u v : V⦄ (h : T.Adj u v), (Q h)ᵀᵀ * castEdgeMat h (Q h.symm)ᵀ = 1 :=
    fun _ _ h ↦ by simpa [transpose_castEdgeMat] using hQ h
  have hU_factor : ∀ (k : V) (v : T.neighborSet k),
      castEdgeCols v.property (U ((T.mem_neighborSet k v.val).mp v.property).symm) =
        castEdgeCols v.property (G.sketchedFactor ((T.mem_neighborSet k v.val).mp v.property).symm
          (S ((T.mem_neighborSet k v.val).mp v.property).symm)) *
          castEdgeMat v.property (Q ((T.mem_neighborSet k v.val).mp v.property).symm) :=
              fun k v ↦ by
    have hkv := (T.mem_neighborSet k v.val).mp v.property
    rw [hU hkv.symm, castEdgeCols_mul_castEdgeMat (h := hkv)]
  have hU_inj : ∀ (k : V), Function.Injective (Matrix.multilinearContract (fun v : T.neighborSet k ↦
      castEdgeCols v.property (U ((T.mem_neighborSet k v.val).mp v.property).symm))) := fun k ↦ by
    refine multilinearContract_injective fun v ↦ ?_; rw [hU_factor k v]
    have hkv := (T.mem_neighborSet k v.val).mp v.property
    have hA_col := (mulVec_injective_castEdgeCols_iff hkv _).mpr (hA_inj hkv.symm)
    have hQ_inj : Function.Injective (castEdgeMat hkv (Q hkv.symm)).mulVec := fun x y hxy ↦ by
      have hm := congr_arg ((Q hkv)ᵀ *ᵥ ·) hxy
      simpa [Matrix.mulVec_mulVec, hQ_comm hkv] using hm
    intro x y hxy; simp only [← Matrix.mulVec_mulVec] at hxy; exact hQ_inj (hA_col hxy)
  have hsol_core : ∀ (k : V) (core : ((v : T.neighborSet k) →
      Fin (r ⟨s(k, v.val), v.property⟩)) → R),
      Matrix.multilinearContract (fun v : T.neighborSet k ↦
          castEdgeCols v.property (U ((T.mem_neighborSet k v.val).mp v.property).symm))
          (Matrix.multilinearContract (fun v : T.neighborSet k ↦ (Q v.property)ᵀ) core) =
        Matrix.multilinearContract (fun v : T.neighborSet k ↦ castEdgeCols v.property
          (G.sketchedFactor ((T.mem_neighborSet k v.val).mp v.property).symm
            (S ((T.mem_neighborSet k v.val).mp v.property).symm))) core := fun k core ↦ by
    rw [Matrix.multilinearContract_multilinearContract]; congr 1; funext v
    have hkv := (T.mem_neighborSet k v.val).mp v.property
    rw [hU_factor k v, Matrix.mul_assoc, hQ_left hkv, Matrix.mul_one]
  refine ⟨fun k i_k ↦ ⟨?_, fun c hc ↦ hU_inj k.val ?_⟩,
      fun k ↦ ⟨?_, fun c hc ↦ hU_inj k.val ?_⟩, G.eval_gaugeTransform _ hM,
      fun ψ ↦ G.evalFun_gaugeTransform _ hM ψ⟩
  · rw [TreeTensor.gaugeTransform_extCore, hsol_core k.val,
      ← G.sketchedExtRHS_eq_multilinearContract hT k _ i_k]
  · rw [hc, TreeTensor.gaugeTransform_extCore, hsol_core k.val,
      ← G.sketchedExtRHS_eq_multilinearContract hT k _ i_k]
  · rw [TreeTensor.gaugeTransform_intCore, hsol_core k.val,
      ← G.sketchedIntRHS_eq_multilinearContract hT k _]
  · rw [hc, TreeTensor.gaugeTransform_intCore, hsol_core k.val,
      ← G.sketchedIntRHS_eq_multilinearContract hT k _]
end GaugeAndExactRecovery

section ExactRecoveryHelpers
private def castEdgeRows {V : Type*} {T : SimpleGraph V} {r : T.edgeSet → ℕ} {R : Type*}
    {u v : V} (h : T.Adj u v) {ι : Type*} (L : Matrix (Fin (r ⟨s(v, u), h.symm⟩)) ι R) :
    Matrix (Fin (r ⟨s(u, v), h⟩)) ι R := L.submatrix (adjEdgeCast r h) id

private lemma castEdgeRows_mul_castEdgeCols {V : Type*} {T : SimpleGraph V} {r : T.edgeSet → ℕ}
    {R : Type*} [Semiring R] {u v : V} (h : T.Adj u v) {ι : Type*} [Fintype ι]
    (L : Matrix (Fin (r ⟨s(v, u), h.symm⟩)) ι R) (M : Matrix ι (Fin (r ⟨s(v, u), h.symm⟩)) R)
    (hl : L * M = 1) : castEdgeRows h L * castEdgeCols h M = 1 := by
  ext α β
  have hαβ := congr_fun (congr_fun hl (adjEdgeCast r h α)) (adjEdgeCast r h β)
  simpa only [castEdgeRows, castEdgeCols_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, Fin.ext_iff, adjEdgeCast_val] using hαβ

private lemma castEdgeMat_comp_mul {V : Type*} {T : SimpleGraph V} {r : T.edgeSet → ℕ}
    {R : Type*} [Semiring R] {u v : V} (h : T.Adj u v) {ι : Type*} [Fintype ι]
    (L : Matrix (Fin (r ⟨s(v, u), h.symm⟩)) ι R) (U : Matrix ι (Fin (r ⟨s(v, u), h.symm⟩)) R) :
    castEdgeMat h (L * U) = castEdgeRows h L * castEdgeCols h U := by
  ext α β
  simp only [castEdgeMat_apply, castEdgeRows, castEdgeCols_apply, Matrix.mul_apply,
    Matrix.submatrix_apply, id_eq]

/-- **End-to-end Exact Core and Tensor Recovery Theorem** over any field `K`: given
full-column-rank sketched subtree factors and rank-`r` edge-matrix factorizations `U`, the local
multilinear systems uniquely determine every core up to a consistent edge gauge and recover
`G.eval` and `G.evalFun` identically. -/
theorem TreeTensor.existsUnique_exactRecovery_of_sketchedEdgeMatrix {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj] {Vext : Finset V} {n : Vext → ℕ}
    {r : T.edgeSet → ℕ} {K : Type*} [Field K] (G : TreeTensor T Vext n r K) (hT : T.IsTree)
    {ι : ∀ ⦃u v : V⦄, T.Adj u v → Type*} [∀ ⦃u v : V⦄ (h : T.Adj u v), Finite (ι h)]
    (S : ∀ ⦃u v : V⦄ (h : T.Adj u v), ι h → ((w : sideExt T Vext u v) → Fin (n w.val)) → K)
    (hA_inj : ∀ ⦃u v : V⦄ (h : T.Adj u v), Function.Injective (G.sketchedFactor h (S h)).mulVec)
    (U : ∀ ⦃u v : V⦄ (h : T.Adj u v), Matrix (ι h) (Fin (r ⟨s(u, v), h⟩)) K)
    (hZ : ∀ ⦃u v : V⦄ (h : T.Adj u v),
      G.sketchedEdgeMatrix hT h (S h) (S h.symm) = U h * (castEdgeCols h (U h.symm))ᵀ) :
    ∃ Gtilde : TreeTensor T Vext n r K,
      (∀ (k : Vext) (i_k : Fin (n k)),
        Matrix.multilinearContract (fun v : T.neighborSet k.val ↦
            castEdgeCols v.property (U ((T.mem_neighborSet k.val v.val).mp v.property).symm))
            (Gtilde.extCore k i_k) =
          G.sketchedExtRHS hT k (fun v ↦ S
              ((T.mem_neighborSet k.val v.val).mp v.property).symm) i_k ∧
        ∀ core_k, Matrix.multilinearContract (fun v : T.neighborSet k.val ↦
            castEdgeCols v.property (U
                ((T.mem_neighborSet k.val v.val).mp v.property).symm)) core_k =
            G.sketchedExtRHS hT k (fun v ↦ S
                ((T.mem_neighborSet k.val v.val).mp v.property).symm) i_k →
            core_k = Gtilde.extCore k i_k) ∧
      (∀ (k : {w : V // w ∉ Vext}),
        Matrix.multilinearContract (fun v : T.neighborSet k.val ↦
            castEdgeCols v.property (U ((T.mem_neighborSet k.val v.val).mp v.property).symm))
                (Gtilde.intCore k) =
          G.sketchedIntRHS hT k (fun v ↦ S ((T.mem_neighborSet k.val v.val).mp v.property).symm) ∧
        ∀ core_k, Matrix.multilinearContract (fun v : T.neighborSet k.val ↦
            castEdgeCols v.property (U
                ((T.mem_neighborSet k.val v.val).mp v.property).symm)) core_k =
            G.sketchedIntRHS hT k (fun v ↦ S ((T.mem_neighborSet k.val v.val).mp v.property).symm) →
            core_k = Gtilde.intCore k) ∧
      Gtilde.eval = G.eval ∧
      (∀ {X : Vext → Type*} (ψ : (k : Vext) → Fin (n k) → X k → K),
        Gtilde.evalFun ψ = G.evalFun ψ) := by
  classical
  have := fun ⦃u v : V⦄ (h : T.Adj u v) ↦ Fintype.ofFinite (ι h)
  let LA : ∀ ⦃u v : V⦄ (h : T.Adj u v), Matrix (Fin (r ⟨s(u, v), h⟩)) (ι h) K :=
    fun _ _ h ↦ (exists_left_inv_of_mulVec_injective (hA_inj h)).choose
  have hLA : ∀ ⦃u v : V⦄ (h : T.Adj u v), LA h * G.sketchedFactor h (S h) = 1 :=
    fun _ _ h ↦ (exists_left_inv_of_mulVec_injective (hA_inj h)).choose_spec
  let Q : ∀ ⦃u v : V⦄ (h : T.Adj u v), Matrix (Fin (r ⟨s(u, v), h⟩)) (Fin (r ⟨s(u, v), h⟩)) K :=
    fun _ _ h ↦ LA h * U h
  have hZ_eq : ∀ ⦃u v : V⦄ (h : T.Adj u v),
      G.sketchedFactor h (S h) * (castEdgeCols h (G.sketchedFactor h.symm (S h.symm)))ᵀ =
        U h * (castEdgeCols h (U h.symm))ᵀ := fun _ _ h ↦
    (G.sketchedEdgeMatrix_eq_mul_transpose hT h (S h) (S h.symm)).symm.trans (hZ h)
  have hLcastT : ∀ ⦃u v : V⦄ (h : T.Adj u v),
      (castEdgeCols h (G.sketchedFactor h.symm (S h.symm)))ᵀ * (castEdgeRows h (LA h.symm))ᵀ =
        1 := fun _ _ h ↦ by
    rw [← Matrix.transpose_mul, castEdgeRows_mul_castEdgeCols h _ _ (hLA h.symm),
      Matrix.transpose_one]
  have hQ : ∀ ⦃u v : V⦄ (h : T.Adj u v), Q h * (castEdgeMat h (Q h.symm))ᵀ = 1 := fun _ _ h ↦ by
    calc Q h * (castEdgeMat h (Q h.symm))ᵀ
        = (LA h * U h) * ((castEdgeCols h (U h.symm))ᵀ * (castEdgeRows h (LA h.symm))ᵀ) := by
            rw [castEdgeMat_comp_mul h, Matrix.transpose_mul]
      _ = LA h * (U h * (castEdgeCols h (U h.symm))ᵀ) * (castEdgeRows h (LA h.symm))ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = (LA h * G.sketchedFactor h (S h)) *
            ((castEdgeCols h (G.sketchedFactor h.symm (S h.symm)))ᵀ *
              (castEdgeRows h (LA h.symm))ᵀ) := by rw [← hZ_eq h]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hLA h, hLcastT h, Matrix.mul_one]
  have hU : ∀ ⦃u v : V⦄ (h : T.Adj u v), U h = G.sketchedFactor h (S h) * Q h :=
    fun _ _ h ↦ by
      have hUQ : U h * (castEdgeMat h (Q h.symm))ᵀ = G.sketchedFactor h (S h) := by
        calc U h * (castEdgeMat h (Q h.symm))ᵀ
            = (U h * (castEdgeCols h (U h.symm))ᵀ) * (castEdgeRows h (LA h.symm))ᵀ := by
                rw [castEdgeMat_comp_mul h, Matrix.transpose_mul, Matrix.mul_assoc]
          _ = G.sketchedFactor h (S h) *
                ((castEdgeCols h (G.sketchedFactor h.symm (S h.symm)))ᵀ *
                  (castEdgeRows h (LA h.symm))ᵀ) := by rw [← hZ_eq h, Matrix.mul_assoc]
          _ = G.sketchedFactor h (S h) := by rw [hLcastT h, Matrix.mul_one]
      calc U h = U h * ((castEdgeMat h (Q h.symm))ᵀ * Q h) := by
            rw [mul_eq_one_comm.mp (hQ h), Matrix.mul_one]
        _ = (U h * (castEdgeMat h (Q h.symm))ᵀ) * Q h := by rw [Matrix.mul_assoc]
        _ = G.sketchedFactor h (S h) * Q h := by rw [hUQ]
  exact ⟨G.gaugeTransform (fun _ _ h ↦ (Q h)ᵀ),
    G.existsUnique_core_of_gauge_sketched hT S hA_inj Q hQ U hU⟩
end ExactRecoveryHelpers

/-! ### 4. Nontrivial concrete witnesses on `pathGraph 3` (`0 — 1 — 2`) -/

section Witnesses

/-- External physical vertex set `{0, 2}` of the three-vertex path tree `0 — 1 — 2`. -/
def pathThreeVext : Finset (Fin 3) := {0, 2}

lemma adj_one_of_mem_pathThreeVext {k : pathThreeVext} : (pathGraph 3).Adj k.val 1 := by
  have hk : k.val = 0 ∨ k.val = 2 := by simpa [pathThreeVext] using k.property
  rcases hk with h | h <;> simp [h, pathGraph_adj]

private lemma adj_one_zero_pathThree : (pathGraph 3).Adj 1 0 := by simp [pathGraph_adj]

private lemma adj_one_two_pathThree : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]

lemma eq_one_of_notMem_pathThreeVext {k : {w : Fin 3 // w ∉ pathThreeVext}} : k.val = 1 := by
  rcases k with ⟨w, hw⟩; fin_cases w
  · exact absurd (by decide : (0 : Fin 3) ∈ pathThreeVext) hw
  · rfl
  · exact absurd (by decide : (2 : Fin 3) ∈ pathThreeVext) hw

/-- Concrete bond-rank-2 tree tensor network on `pathGraph 3` (`0 — 1 — 2`) with external leaves
`{0, 2}` and internal vertex `1`, realizing the `2 × 2` identity tensor. -/
def witnessTreeTensor :
    TreeTensor (pathGraph 3) pathThreeVext (fun _ ↦ 2) (fun _ ↦ 2) ℝ where
  extCore k i_k α := if i_k = α ⟨1, @adj_one_of_mem_pathThreeVext k⟩ then 1 else 0
  intCore k α :=
    if α ⟨0, eq_one_of_notMem_pathThreeVext (k := k) ▸ (by simp [pathGraph_adj])⟩ =
      α ⟨2, eq_one_of_notMem_pathThreeVext (k := k) ▸ (by simp [pathGraph_adj])⟩ then 1 else 0

/-- Exact evaluation of `witnessTreeTensor`:
`witnessTreeTensor.eval i = if i 0 = i 2 then 1 else 0`. -/
theorem witnessTreeTensor_eval_apply (i : (k : pathThreeVext) → Fin 2) :
    witnessTreeTensor.eval i =
      if i ⟨0, by simp [pathThreeVext]⟩ = i ⟨2, by simp [pathThreeVext]⟩ then 1 else 0 := by
  let eBond : ((e : (pathGraph 3).edgeSet) → Fin 2) ≃ Fin 2 × Fin 2 :=
    { toFun := fun α ↦ (α ⟨s(0, 1), adj_one_zero_pathThree.symm⟩,
        α ⟨s(1, 2), adj_one_two_pathThree⟩)
      invFun := fun p e ↦ if e.val = s(0, 1) then p.1 else p.2
      left_inv := fun α ↦ funext fun e ↦ by
        rcases e with ⟨⟨a, b⟩, hab⟩; change (pathGraph 3).Adj a b at hab
        fin_cases a <;> fin_cases b
        · exact absurd hab (by decide)
        · rfl
        · exact absurd hab (by decide)
        · exact congrArg α (Subtype.ext Sym2.eq_swap)
        · exact absurd hab (by decide)
        · rfl
        · exact absurd hab (by decide)
        · exact congrArg α (Subtype.ext Sym2.eq_swap)
        · exact absurd hab (by decide)
      right_inv := fun ⟨a, b⟩ ↦ by simp }
  rw [TreeTensor.eval_def, ← eBond.symm.sum_comp, Fintype.sum_prod_type]
  have h02 : (Finset.univ : Finset pathThreeVext) =
      {⟨0, by simp [pathThreeVext]⟩, ⟨2, by simp [pathThreeVext]⟩} := by
    ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    fin_cases x <;> simp [pathThreeVext] at hx ⊢
  have h1 : (Finset.univ : Finset {w : Fin 3 // w ∉ pathThreeVext}) =
      {⟨1, by simp [pathThreeVext]⟩} := by
    ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    fin_cases x <;> simp [pathThreeVext] at hx ⊢
  have hprod_ext : ∀ (p : Fin 2 × Fin 2),
      (∏ k : pathThreeVext, witnessTreeTensor.extCore k (i k) (restrictBond (eBond.symm p) k.val)) =
      (if i ⟨0, by simp [pathThreeVext]⟩ = p.1 then (1 : ℝ) else 0) *
      (if i ⟨2, by simp [pathThreeVext]⟩ = p.2 then 1 else 0) := fun p ↦ by
    rw [h02, Finset.prod_pair (by decide)]; simp [witnessTreeTensor, eBond]
  have hprod_int : ∀ (p : Fin 2 × Fin 2),
      (∏ k : {w : Fin 3 // w ∉ pathThreeVext},
        witnessTreeTensor.intCore k (restrictBond (eBond.symm p) k.val)) =
      if p.1 = p.2 then 1 else 0 := fun p ↦ by
    rw [h1, Finset.prod_singleton]; simp [witnessTreeTensor, eBond]
  simp_rw [hprod_ext, hprod_int, Fin.sum_univ_two]
  have ha : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
  rcases ha (i ⟨0, by simp [pathThreeVext]⟩) with h0 | h0 <;>
    rcases ha (i ⟨2, by simp [pathThreeVext]⟩) with h2 | h2 <;> simp [h0, h2]

private def shearGaugeMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then 1 else if j = 1 then 1 else 0

private def shearInvTMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 1 then -1 else 0

/-- Positive witness on `pathGraph 3` (`0 — 1 — 2`): non-trivial evaluation, functional form
`1 + x_0 x_2`, and non-identity integer shear gauge invariance. -/
theorem exists_pathTreeThree_exactRecovery :
    let ψ : (k : pathThreeVext) → Fin 2 → ℝ → ℝ := fun _ s t ↦ if s = 0 then 1 else t
    let r₂ : (pathGraph 3).edgeSet → ℕ := fun _ ↦ 2
    (witnessTreeTensor.eval ≠ 0) ∧
    (∀ x : (k : pathThreeVext) → ℝ,
      witnessTreeTensor.evalFun ψ x =
        1 + x ⟨0, by simp [pathThreeVext]⟩ * x ⟨2, by simp [pathThreeVext]⟩) ∧
    (∃ (Q : ∀ ⦃u v : Fin 3⦄ (h : (pathGraph 3).Adj u v),
        Matrix (Fin (r₂ ⟨s(u, v), h⟩)) (Fin (r₂ ⟨s(u, v), h⟩)) ℝ),
      Q (by simp [pathGraph_adj] : (pathGraph 3).Adj 0 1) ≠ 1 ∧
      (∀ ⦃u v : Fin 3⦄ (h : (pathGraph 3).Adj u v), Q h * (castEdgeMat h (Q h.symm))ᵀ = 1) ∧
      (witnessTreeTensor.gaugeTransform (fun _ _ h ↦ (Q h)ᵀ)).eval = witnessTreeTensor.eval) := by
  intro ψ r₂
  have hne : witnessTreeTensor.eval ≠ 0 := fun h ↦ by
    have h0 := congr_fun h (fun _ ↦ 0); rw [witnessTreeTensor_eval_apply] at h0; simp at h0
  have hevalFun : ∀ x : (k : pathThreeVext) → ℝ,
      witnessTreeTensor.evalFun ψ x =
        1 + x ⟨0, by simp [pathThreeVext]⟩ * x ⟨2, by simp [pathThreeVext]⟩ := fun x ↦ by
    rw [TreeTensor.evalFun_eq_sum_eval_mul_prod]
    let eI : Fin 2 × Fin 2 ≃ ((k : pathThreeVext) → Fin 2) :=
      { toFun := fun ab k ↦ if k.val = 0 then ab.1 else ab.2
        invFun := fun i ↦ (i ⟨0, by simp [pathThreeVext]⟩, i ⟨2, by simp [pathThreeVext]⟩)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun i ↦ funext fun ⟨k, hk⟩ ↦ by
          have h02 : k = 0 ∨ k = 2 := by simpa [pathThreeVext] using hk
          rcases h02 with rfl | rfl <;> simp }
    have h02 : (Finset.univ : Finset pathThreeVext) =
        {⟨0, by simp [pathThreeVext]⟩, ⟨2, by simp [pathThreeVext]⟩} := by
      ext ⟨k, hk⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      fin_cases k <;> simp [pathThreeVext] at hk ⊢
    rw [← eI.sum_comp, Fintype.sum_prod_type]
    have hp : ∀ (a b : Fin 2), (∏ k : pathThreeVext, ψ k (eI (a, b) k) (x k)) =
        (if a = 0 then (1 : ℝ) else x ⟨0, by simp [pathThreeVext]⟩) *
          (if b = 0 then 1 else x ⟨2, by simp [pathThreeVext]⟩) := fun a b ↦ by
      rw [h02, Finset.prod_pair (by decide)]; simp [eI, ψ]
    simp_rw [hp, witnessTreeTensor_eval_apply]; rw [Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]; simp [eI]
  let Q : ∀ ⦃u v : Fin 3⦄ (h : (pathGraph 3).Adj u v),
      Matrix (Fin (r₂ ⟨s(u, v), h⟩)) (Fin (r₂ ⟨s(u, v), h⟩)) ℝ :=
    fun u v _ ↦ if u = 0 ∧ v = 1 then shearGaugeMat else if u = 1 ∧ v = 0 then shearInvTMat else 1
  have hQne : Q adj_one_zero_pathThree.symm ≠ 1 := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1; simp [Q, shearGaugeMat] at h01
  have hcast : ∀ {x y : Fin 3} (h' : (pathGraph 3).Adj x y) (a : Fin 2), adjEdgeCast r₂ h' a = a :=
    fun _ a ↦ Fin.ext rfl
  have hQcond : ∀ ⦃u v : Fin 3⦄ (h : (pathGraph 3).Adj u v),
      Q h * (castEdgeMat h (Q h.symm))ᵀ = 1 := fun {u v} h ↦ by
    have h' := h; rw [pathGraph_adj] at h'
    fin_cases u <;> fin_cases v
    all_goals first
      | exact absurd h' (by decide)
      | (ext a b; simp_rw [Matrix.mul_apply, Matrix.transpose_apply, castEdgeMat_apply, hcast]
         fin_cases a <;> fin_cases b <;>
           simp [r₂, Q, shearGaugeMat, shearInvTMat, Fin.sum_univ_two, Matrix.one_apply])
  have hQ_comm : ∀ ⦃u v : Fin 3⦄ (h : (pathGraph 3).Adj u v),
      (Q h)ᵀᵀ * castEdgeMat h (Q h.symm)ᵀ = 1 := fun {u v} h ↦ by
    simpa [transpose_castEdgeMat] using hQcond h
  exact ⟨hne, hevalFun, Q, hQne, hQcond, witnessTreeTensor.eval_gaugeTransform _ hQ_comm⟩

/-- Negative sharpness witness: when `S_k` is rank-deficient, `S_k *ᵥ b = queryVec` admits
multiple distinct solutions. -/
theorem exists_nonUnique_of_rankDeficient_nodeSketch :
    let hT : (pathGraph 3).IsTree := isTree_pathGraph_add_one 2
    let k0 : pathThreeVext := ⟨0, by simp [pathThreeVext]⟩
    let ψ : (k : pathThreeVext) → Fin 2 → ℝ → ℝ := fun _ s t ↦ if s = 0 then 1 else t
    let w0 : Fin 2 → ℝ := fun _ ↦ 0
    let w_nbr : (v : (pathGraph 3).neighborSet k0.val) →
        Fin 2 → ((u : sideExt (pathGraph 3) pathThreeVext v.val k0.val) → ℝ) :=
      fun _ β _ ↦ (β : ℝ)
    ∃ b₁ b₂ : Fin 2 → ℝ, b₁ ≠ b₂ ∧ ¬ Function.Injective (nodeSketchMatrix ψ k0 w0).mulVec ∧
      (∀ μ : Fin 2, (nodeSketchMatrix ψ k0 w0 *ᵥ b₁) μ =
        witnessTreeTensor.evalFun ψ (spliceStarExt hT k0 (w0 μ) (fun v ↦ w_nbr v 0))) ∧
      (∀ μ : Fin 2, (nodeSketchMatrix ψ k0 w0 *ᵥ b₂) μ =
        witnessTreeTensor.evalFun ψ (spliceStarExt hT k0 (w0 μ) (fun v ↦ w_nbr v 0))) := by
  intro hT k0 ψ w0 w_nbr
  let b₁ : Fin 2 → ℝ := fun i_k ↦ witnessTreeTensor.sketchedExtRHS hT k0
    (fun v ↦ pointSketchTensor (T := pathGraph 3) (n := fun _ ↦ 2) ψ v.val k0.val (w_nbr v)) i_k 0
  let b₂ : Fin 2 → ℝ := b₁ + Pi.single 1 1
  have hne : b₁ ≠ b₂ := fun h ↦ by have h1 := congr_fun h 1; simp [b₂] at h1
  have hker : nodeSketchMatrix ψ k0 w0 *ᵥ (Pi.single 1 (1 : ℝ)) = 0 := by
    ext μ; simp [Matrix.mulVec, dotProduct, nodeSketchMatrix, ψ, w0]
  have hnot : ¬ Function.Injective (nodeSketchMatrix ψ k0 w0).mulVec := fun hinj ↦ by
    have h0 := hinj (hker.trans (Matrix.mulVec_zero _).symm)
    have h1 := congr_fun h0 1; simp at h1
  refine ⟨b₁, b₂, hne, hnot, fun μ ↦ ?_, fun μ ↦ ?_⟩
  · exact witnessTreeTensor.nodeSketchMatrix_mulVec_sketchedExtRHS hT ψ k0 w0 w_nbr 0 μ
  · rw [Matrix.mulVec_add, hker, Pi.add_apply, Pi.zero_apply, add_zero]
    exact witnessTreeTensor.nodeSketchMatrix_mulVec_sketchedExtRHS hT ψ k0 w0 w_nbr 0 μ

/-- Negative sharpness witness: when an edge sketch factor `A_{v → k}` fails to be injective, the
local core system `(⨂_{v ∈ N(k)} A_{v → k}) G̃_k = B_k` admits multiple distinct core solutions. -/
theorem exists_nonUnique_core_of_rankDeficient_edgeSketch :
    let hT : (pathGraph 3).IsTree := isTree_pathGraph_add_one 2
    let k0 : pathThreeVext := ⟨0, by simp [pathThreeVext]⟩
    let ψ : (k : pathThreeVext) → Fin 2 → ℝ → ℝ := fun _ s t ↦ if s = 0 then 1 else t
    let w_nbr : (v : (pathGraph 3).neighborSet k0.val) →
        Fin 2 → ((u : sideExt (pathGraph 3) pathThreeVext v.val k0.val) → ℝ) :=
      fun _ _ _ ↦ 0
    let S := fun v : (pathGraph 3).neighborSet k0.val ↦
      pointSketchTensor (T := pathGraph 3) (n := fun _ ↦ 2) ψ v.val k0.val (w_nbr v)
    ∃ c₁ c₂ : ((v : (pathGraph 3).neighborSet k0.val) → Fin 2) → ℝ, c₁ ≠ c₂ ∧
      Matrix.multilinearContract (fun v : (pathGraph 3).neighborSet k0.val ↦
          castEdgeCols (T := pathGraph 3) (r := fun _ ↦ 2)
            (((pathGraph 3).mem_neighborSet k0.val v.val).mp v.property)
            (witnessTreeTensor.sketchedFactor
              (((pathGraph 3).mem_neighborSet k0.val v.val).mp v.property).symm (S v))) c₁ =
        witnessTreeTensor.sketchedExtRHS hT k0 S 0 ∧
      Matrix.multilinearContract (fun v : (pathGraph 3).neighborSet k0.val ↦
          castEdgeCols (T := pathGraph 3) (r := fun _ ↦ 2)
            (((pathGraph 3).mem_neighborSet k0.val v.val).mp v.property)
            (witnessTreeTensor.sketchedFactor
              (((pathGraph 3).mem_neighborSet k0.val v.val).mp v.property).symm (S v))) c₂ =
        witnessTreeTensor.sketchedExtRHS hT k0 S 0 := by
  intro hT k0 ψ w_nbr S
  let c₁ : ((v : (pathGraph 3).neighborSet k0.val) → Fin 2) → ℝ := witnessTreeTensor.extCore k0 0
  let c₂ : ((v : (pathGraph 3).neighborSet k0.val) → Fin 2) → ℝ :=
    fun α ↦ c₁ α + if α ⟨1, adj_one_of_mem_pathThreeVext⟩ = 1 then 1 else 0
  have hne : c₁ ≠ c₂ := fun h ↦ by have h1 := congr_fun h (fun _ ↦ 1); simp [c₂] at h1
  have hcol1 : ∀ (v : (pathGraph 3).neighborSet k0.val) (β : Fin 2),
      castEdgeCols (T := pathGraph 3) (r := fun _ ↦ 2)
        (((pathGraph 3).mem_neighborSet k0.val v.val).mp v.property)
        (witnessTreeTensor.sketchedFactor
          (((pathGraph 3).mem_neighborSet k0.val v.val).mp v.property).symm (S v)) β 1 = 0 := by
    intro ⟨v, hv⟩ β
    have hv_adj : (pathGraph 3).Adj 0 v := hv
    have hv1 : v = 1 := by rw [pathGraph_adj] at hv_adj; fin_cases v <;> simp_all [k0]
    subst hv1
    simp only [castEdgeCols_apply, TreeTensor.sketchedFactor_apply, S, pointSketchTensor_def]
    refine Finset.sum_eq_zero fun i_sub _ ↦ ?_
    have h2 : (⟨2, by simp [pathThreeVext]⟩ : pathThreeVext) ∈
        sideExt (pathGraph 3) pathThreeVext 1 k0.val := by
      rw [mem_sideExt, mem_edgeSide, reachable_iff_reflTransGen]
      exact Relation.ReflTransGen.single
        (deleteEdges_adj.mpr ⟨adj_one_two_pathThree, by simp [k0]⟩)
    let u2 : sideExt (pathGraph 3) pathThreeVext 1 k0.val := ⟨⟨2, by simp [pathThreeVext]⟩, h2⟩
    by_cases hi2 : i_sub u2 = 0
    · have hsub_zero : witnessTreeTensor.subtreeEval 1 k0.val hv_adj.symm
          (adjEdgeCast (fun _ ↦ 2) hv_adj 1) i_sub = 0 := by
        rw [TreeTensor.subtreeEval_def]; refine Finset.sum_eq_zero fun α_sub _ ↦ ?_
        have h1_mem : (1 : Fin 3) ∈ (pathGraph 3).edgeSide 1 k0.val :=
          (pathGraph 3).self_mem_edgeSide 1 k0.val
        let w1 : sideInt (pathGraph 3) pathThreeVext 1 k0.val :=
          ⟨⟨1, by simp [pathThreeVext]⟩, h1_mem⟩
        have hadj_12 : s((1 : Fin 3), 2) ≠ s(1, k0.val) := by simp [k0]
        have hne_01 : s((2 : Fin 3), 1) ≠ s(1, k0.val) := by simp [k0]
        have hbond2 : (restrictSubtreeBond (r := fun _ ↦ 2)
            (hvk := ((pathGraph 3).mem_neighborSet k0.val 1).mp hv |>.symm)
            (adjEdgeCast (fun _ ↦ 2) (((pathGraph 3).mem_neighborSet k0.val 1).mp hv) 1) α_sub
            u2.property ⟨1, adj_one_two_pathThree.symm⟩).val =
            (restrictSubtreeBond (r := fun _ ↦ 2)
              (hvk := ((pathGraph 3).mem_neighborSet k0.val 1).mp hv |>.symm)
              (adjEdgeCast (fun _ ↦ 2) (((pathGraph 3).mem_neighborSet k0.val 1).mp hv) 1) α_sub
              h1_mem ⟨2, adj_one_two_pathThree⟩).val := by
          rw [restrictSubtreeBond_of_ne (hw := h2) _ _ _ _ hne_01,
            restrictSubtreeBond_of_ne (hw := h1_mem) _ _ _ _ hadj_12]
          exact congrArg (fun x : sideEdges (pathGraph 3) 1 k0.val ↦ (α_sub x).val)
            (Subtype.ext (Subtype.ext Sym2.eq_swap))
        by_cases hα : α_sub ⟨⟨s(1, 2), adj_one_two_pathThree⟩,
            mem_sideEdges_of_adj_ne h1_mem adj_one_two_pathThree hadj_12⟩ = 0
        · have hint0 : witnessTreeTensor.intCore w1.val (restrictSubtreeBond (r := fun _ ↦ 2)
              (hvk := ((pathGraph 3).mem_neighborSet k0.val 1).mp hv |>.symm)
              (adjEdgeCast (fun _ ↦ 2) (((pathGraph 3).mem_neighborSet k0.val 1).mp hv) 1) α_sub
              w1.property) = 0 := by
            have hk0_eq : s((1 : Fin 3), 0) = s(1, k0.val) := rfl
            simp only [witnessTreeTensor, w1, ite_eq_right_iff]
            have h0 := restrictSubtreeBond_of_eq (r := fun _ ↦ 2)
              (hvk := ((pathGraph 3).mem_neighborSet k0.val 1).mp hv |>.symm)
              (adjEdgeCast (fun _ ↦ 2) (((pathGraph 3).mem_neighborSet k0.val 1).mp hv) 1) α_sub
              h1_mem ⟨0, adj_one_zero_pathThree⟩ hk0_eq
            have h2' := restrictSubtreeBond_of_ne (r := fun _ ↦ 2)
              (hvk := ((pathGraph 3).mem_neighborSet k0.val 1).mp hv |>.symm)
              (adjEdgeCast (fun _ ↦ 2) (((pathGraph 3).mem_neighborSet k0.val 1).mp hv) 1) α_sub
              h1_mem ⟨2, adj_one_two_pathThree⟩ hadj_12
            intro heq
            have hv1 : (restrictSubtreeBond (r := fun _ ↦ 2)
                (hvk := ((pathGraph 3).mem_neighborSet k0.val 1).mp hv |>.symm)
                (adjEdgeCast (fun _ ↦ 2) (((pathGraph 3).mem_neighborSet k0.val 1).mp hv) 1) α_sub
                h1_mem ⟨0, adj_one_zero_pathThree⟩).val =
                (restrictSubtreeBond (r := fun _ ↦ 2)
                  (hvk := ((pathGraph 3).mem_neighborSet k0.val 1).mp hv |>.symm)
                  (adjEdgeCast (fun _ ↦ 2) (((pathGraph 3).mem_neighborSet k0.val 1).mp hv) 1) α_sub
                  h1_mem ⟨2, adj_one_two_pathThree⟩).val := congrArg Fin.val heq
            rw [h0, h2', hα] at hv1; simp at hv1
          rw [Finset.prod_eq_zero (Finset.mem_univ w1) hint0, mul_zero]
        · have hext0 : witnessTreeTensor.extCore u2.val (i_sub u2) (restrictSubtreeBond
              (r := fun _ ↦ 2) (hvk := ((pathGraph 3).mem_neighborSet k0.val 1).mp hv |>.symm)
              (adjEdgeCast (fun _ ↦ 2) (((pathGraph 3).mem_neighborSet k0.val 1).mp hv) 1) α_sub
              u2.property) = 0 := by
            have hne0 : (restrictSubtreeBond (r := fun _ ↦ 2)
                (hvk := ((pathGraph 3).mem_neighborSet k0.val 1).mp hv |>.symm)
                (adjEdgeCast (fun _ ↦ 2) (((pathGraph 3).mem_neighborSet k0.val 1).mp hv) 1) α_sub
                u2.property ⟨1, adj_one_two_pathThree.symm⟩).val ≠ 0 := by
              rw [hbond2, restrictSubtreeBond_of_ne _ _ _ _ _ hadj_12]
              exact fun hv0 ↦ hα (Fin.ext hv0)
            simp only [witnessTreeTensor, hi2, ite_eq_right_iff]
            intro heq; exact False.elim (hne0 (congrArg Fin.val heq).symm)
          rw [Finset.prod_eq_zero (Finset.mem_univ u2) hext0, zero_mul]
      rw [hsub_zero, mul_zero]
    · have hψ : (∏ u : sideExt (pathGraph 3) pathThreeVext 1 k0.val,
          ψ u.val (i_sub u) (w_nbr ⟨1, hv⟩ β u)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ u2) (by simp [ψ, w_nbr, hi2])
      rw [hψ, zero_mul]
  refine ⟨c₁, c₂, hne, ?_, ?_⟩
  · exact (witnessTreeTensor.sketchedExtRHS_eq_multilinearContract hT k0 S 0).symm
  · rw [witnessTreeTensor.sketchedExtRHS_eq_multilinearContract hT k0 S 0]
    ext β; simp only [Matrix.multilinearContract_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hα1 : α ⟨1, adj_one_of_mem_pathThreeVext⟩ = 1
    · rw [Finset.prod_eq_zero (Finset.mem_univ ⟨1, adj_one_of_mem_pathThreeVext⟩)
        (by rw [hα1]; exact hcol1 _ _), zero_mul, zero_mul]
    · simp only [c₂, hα1, ↓reduceIte, add_zero]; rfl
end Witnesses

end TreeTensorNetwork
