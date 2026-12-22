module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Dynamics.Homeostasis.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Core Reduction, Formal Nonvanishing, and Input = Output SCC Decomposition

This module develops block-triangular core reduction, formal coupling polynomial nonvanishing,
and input-equals-output strongly connected component factorization for SISO homeostasis networks:

1. **Block-triangular determinant factorization, core reduction, and formal nonvanishing**:
   general rectangular block-triangular determinant factorization under acyclic block-dependency
   digraphs (`Dynamics.det_submatrix_eq_prod_blocks_of_isAcyclic`), the three-block SISO core
   determinant reduction (`Dynamics.core_reduction_det_siso`), and multivariate polynomial
   nonvanishing/vanishing of the formal homeostasis determinant
   (`Dynamics.det_formalHomeostasisMatrix_ne_zero_iff_isDownstream`,
   `Dynamics.isCoreSISO_det_formalHomeostasisMatrix_ne_zero`,
   `Dynamics.det_formalHomeostasisMatrix_eq_zero_of_not_isDownstream`).
2. **Input = output core and strongly connected regulatory decomposition**:
   closed-walk characterization of the core when `ι = o`
   (`Dynamics.isCoreSISO_self_iff_forall_mem_cycle`), identification of the self-SISO
   homeostasis matrix with the regulatory Jacobian
   (`Dynamics.sisoHomeostasisMatrix_self_eq_regulatoryJacobian`), and factorization over strongly
   connected components of `Dynamics.regulatorySubnetwork`
   (`Dynamics.det_sisoHomeostasisMatrix_self_eq_prod_scc`).
3. **Canonical SISO benchmark and sharpness witnesses**:
   jointly admissible, linearly stable, homeostatic 3-node feedforward SISO witness
   (`Dynamics.sisoBenchmark_admissible_stable_and_homeostatic`) and non-downstream vanishing
   witness (`Dynamics.not_isDownstream_formalDet_eq_zero_witness`).

## Main declarations

- `Dynamics.blockEquiv`, `Dynamics.blockDependencyDigraph`,
  `Dynamics.det_submatrix_eq_prod_blocks_of_isAcyclic`, `Dynamics.det_eq_prod_blocks_of_isAcyclic`,
  `Dynamics.core_reduction_det_siso`, `Dynamics.FormalEntryVar`, `Dynamics.formalJacobian`,
  `Dynamics.isMatrixCompatible_formalJacobian`,
  `Dynamics.det_formalHomeostasisMatrix_ne_zero_iff_isDownstream`,
  `Dynamics.isCoreSISO_det_formalHomeostasisMatrix_ne_zero`,
  `Dynamics.det_formalHomeostasisMatrix_eq_zero_of_not_isDownstream`
- `Dynamics.mem_coreVertexSet_self_iff`, `Dynamics.isCoreSISO_self_iff_forall_mem_cycle`,
  `Dynamics.sisoHomeostasisMatrix_self_eq_regulatoryJacobian`,
  `Dynamics.det_sisoHomeostasisMatrix_self_eq_prod_scc`
- `Dynamics.sisoBenchmark_admissible_stable_and_homeostatic`,
  `Dynamics.not_isDownstream_formalDet_eq_zero_witness`

## References

* Xinni Lin, Fernando Antoneli, Yangyang Wang, *Automated Classification of Homeostasis
  Structure in Input-Output Networks*, arXiv:2603.08882 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Finset Function Matrix Relation
open scoped Topology

namespace Dynamics

/-! ### Section 1: Block-Triangular Factorization, Core Reduction, and Formal Nonvanishing -/

section BlockAndCoreReduction

/-- Assemble a global bijection `RIdx ≃ CIdx` from block projections `rowBlk`, `colBlk` and
fiberwise bijections `eBlk : ∀ b, {r // rowBlk r = b} ≃ {c // colBlk c = b}`. -/
def blockEquiv {RIdx CIdx BIdx : Type*} (rowBlk : RIdx → BIdx) (colBlk : CIdx → BIdx)
    (eBlk : ∀ b, {r // rowBlk r = b} ≃ {c // colBlk c = b}) : RIdx ≃ CIdx :=
  ((Equiv.sigmaFiberEquiv rowBlk).symm.trans (Equiv.sigmaCongrRight eBlk)).trans
    (Equiv.sigmaFiberEquiv colBlk)

/-- Definitional unfolding of `Dynamics.blockEquiv`. -/
lemma blockEquiv_def {RIdx CIdx BIdx : Type*} (rowBlk : RIdx → BIdx) (colBlk : CIdx → BIdx)
    (eBlk : ∀ b, {r // rowBlk r = b} ≃ {c // colBlk c = b}) :
    blockEquiv rowBlk colBlk eBlk =
      ((Equiv.sigmaFiberEquiv rowBlk).symm.trans (Equiv.sigmaCongrRight eBlk)).trans
        (Equiv.sigmaFiberEquiv colBlk) := rfl

/-- `blockEquiv` preserves the block index:
`colBlk (blockEquiv rowBlk colBlk eBlk r) = rowBlk r`. -/
theorem colBlk_blockEquiv {RIdx CIdx BIdx : Type*}
    (rowBlk : RIdx → BIdx) (colBlk : CIdx → BIdx)
    (eBlk : ∀ b, {r // rowBlk r = b} ≃ {c // colBlk c = b}) (r : RIdx) :
    colBlk (blockEquiv rowBlk colBlk eBlk r) = rowBlk r :=
  (eBlk (rowBlk r) ⟨r, rfl⟩).property

/-- Evaluation of `blockEquiv` on a fiber element `⟨r, hr⟩`. -/
theorem blockEquiv_apply_coe {RIdx CIdx BIdx : Type*}
    (rowBlk : RIdx → BIdx) (colBlk : CIdx → BIdx)
    (eBlk : ∀ b, {r // rowBlk r = b} ≃ {c // colBlk c = b})
    {b : BIdx} (r : {r // rowBlk r = b}) :
    blockEquiv rowBlk colBlk eBlk r.val = (eBlk b r).val := by
  obtain ⟨r, rfl⟩ := r
  rfl

/-- The block-dependency digraph on `BIdx` induced by `M : Matrix RIdx CIdx R` and block maps
`rowBlk`, `colBlk`: there is an arc `b₁ → b₂` iff `b₁ ≠ b₂` and some entry `M r c ≠ 0` lies in
row block `b₁` and column block `b₂`. -/
def blockDependencyDigraph {RIdx CIdx BIdx R : Type*} [Zero R]
    (M : Matrix RIdx CIdx R) (rowBlk : RIdx → BIdx) (colBlk : CIdx → BIdx) : Digraph BIdx where
  Adj b₁ b₂ := b₁ ≠ b₂ ∧ ∃ r c, rowBlk r = b₁ ∧ colBlk c = b₂ ∧ M r c ≠ 0

/-- Definitional unfolding of `Dynamics.blockDependencyDigraph`. -/
lemma blockDependencyDigraph_def {RIdx CIdx BIdx R : Type*} [Zero R]
    (M : Matrix RIdx CIdx R) (rowBlk : RIdx → BIdx) (colBlk : CIdx → BIdx) :
    blockDependencyDigraph M rowBlk colBlk =
      ⟨fun b₁ b₂ ↦ b₁ ≠ b₂ ∧ ∃ r c, rowBlk r = b₁ ∧ colBlk c = b₂ ∧ M r c ≠ 0⟩ := rfl

/-- Adjacency characterization for `Dynamics.blockDependencyDigraph`. -/
@[simp, grind =] theorem blockDependencyDigraph_adj {RIdx CIdx BIdx R : Type*} [Zero R]
    (M : Matrix RIdx CIdx R) (rowBlk : RIdx → BIdx) (colBlk : CIdx → BIdx) (b₁ b₂ : BIdx) :
    (blockDependencyDigraph M rowBlk colBlk).Adj b₁ b₂ ↔
      b₁ ≠ b₂ ∧ ∃ r c, rowBlk r = b₁ ∧ colBlk c = b₂ ∧ M r c ≠ 0 := .rfl

/-- **General block-triangular determinant factorization**: if the block-dependency digraph of
`M : Matrix RIdx CIdx R` with respect to `rowBlk : RIdx → BIdx` and `colBlk : CIdx → BIdx` is
acyclic, then for any family of fiber bijections
`eBlk : ∀ b, {r // rowBlk r = b} ≃ {c // colBlk c = b}`,
the determinant of `M.submatrix id (blockEquiv rowBlk colBlk eBlk)` factors as the product of the
determinants of the diagonal blocks. -/
theorem det_submatrix_eq_prod_blocks_of_isAcyclic {RIdx CIdx BIdx R : Type*}
    [CommRing R] [Fintype RIdx] [DecidableEq RIdx]
    [Fintype BIdx] [DecidableEq BIdx]
    (M : Matrix RIdx CIdx R) (rowBlk : RIdx → BIdx) (colBlk : CIdx → BIdx)
    (eBlk : ∀ b, {r // rowBlk r = b} ≃ {c // colBlk c = b})
    (hAcyc : (blockDependencyDigraph M rowBlk colBlk).IsAcyclic) :
    (M.submatrix id (blockEquiv rowBlk colBlk eBlk)).det =
      ∏ b : BIdx,
        (M.submatrix (Subtype.val : {r // rowBlk r = b} → RIdx)
          (Subtype.val ∘ eBlk b)).det := by
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hAcyc
  let e := blockEquiv rowBlk colBlk eBlk
  let A : Matrix RIdx RIdx R := M.submatrix id e
  let blk : RIdx → Fin (Fintype.card BIdx) := σ ∘ rowBlk
  have hBT : A.BlockTriangular blk := by
    intro i j hij
    by_contra hne0
    have hne_blk : rowBlk i ≠ rowBlk j := fun h ↦
      ne_of_lt hij (congrArg σ h.symm)
    have hadj : (blockDependencyDigraph M rowBlk colBlk).Adj (rowBlk i) (rowBlk j) :=
      ⟨hne_blk, i, e j, rfl, colBlk_blockEquiv rowBlk colBlk eBlk j, hne0⟩
    exact lt_asymm hij (hσ hadj)
  rw [Matrix.BlockTriangular.det_fintype hBT]
  refine (Fintype.prod_equiv σ _ _ fun b ↦ ?_).symm
  let eqv : {r : RIdx // σ (rowBlk r) = σ b} ≃ {r : RIdx // rowBlk r = b} :=
    Equiv.subtypeEquivRight fun r ↦ σ.injective.eq_iff
  rw [← Matrix.det_submatrix_equiv_self eqv]
  congr 1
  ext r₁ r₂
  have hval : (eBlk b (eqv r₂)).val = e r₂ :=
    (blockEquiv_apply_coe rowBlk colBlk eBlk (eqv r₂)).symm
  change M r₁.val (eBlk b (eqv r₂)).val = M r₁.val (e r₂)
  rw [hval]

/-- Square-matrix specialization of `Dynamics.det_submatrix_eq_prod_blocks_of_isAcyclic`. -/
theorem det_eq_prod_blocks_of_isAcyclic {Idx BIdx R : Type*}
    [CommRing R] [Fintype Idx] [DecidableEq Idx] [Fintype BIdx] [DecidableEq BIdx]
    (M : Matrix Idx Idx R) (blk : Idx → BIdx)
    (hAcyc : (blockDependencyDigraph M blk blk).IsAcyclic) :
    M.det =
      ∏ b : BIdx,
        (M.submatrix (Subtype.val : {r // blk r = b} → Idx) Subtype.val).det := by
  have he : blockEquiv blk blk (fun _ ↦ Equiv.refl _) = Equiv.refl Idx := by
    ext r
    exact blockEquiv_apply_coe blk blk (fun _ ↦ Equiv.refl _) ⟨r, rfl⟩
  have h := det_submatrix_eq_prod_blocks_of_isAcyclic M blk blk (fun _ ↦ Equiv.refl _) hAcyc
  simp only [he, Equiv.coe_refl, Matrix.submatrix_id_id] at h
  refine h.trans (Finset.prod_congr rfl fun b _ ↦ ?_)
  congr 1

private noncomputable def sisoPartitionIdx {V : Type*} (G : Digraph V) (ι o : V) (v : V) :
    Fin 3 := by
  classical
  exact if ¬ IsDownstream G ι v then 0 else if IsUpstream G o v then 1 else 2

private lemma sisoPartitionIdx_eq_zero_iff {V : Type*} {G : Digraph V} {ι o v : V} :
    sisoPartitionIdx G ι o v = 0 ↔ ¬ IsDownstream G ι v := by
  classical
  simp only [sisoPartitionIdx]
  split_ifs <;> simp_all

private lemma sisoPartitionIdx_eq_one_iff {V : Type*} {G : Digraph V} {ι o v : V} :
    sisoPartitionIdx G ι o v = 1 ↔ IsDownstream G ι v ∧ IsUpstream G o v := by
  classical
  simp only [sisoPartitionIdx]
  split_ifs <;> simp_all

private lemma sisoPartitionIdx_eq_two_iff {V : Type*} {G : Digraph V} {ι o v : V} :
    sisoPartitionIdx G ι o v = 2 ↔ IsDownstream G ι v ∧ ¬ IsUpstream G o v := by
  classical
  simp only [sisoPartitionIdx]
  split_ifs <;> simp_all

private lemma sisoPartitionIdx_lt_of_compatible_ne {V R : Type*} [Zero R]
    {G : Digraph V} {J : Matrix V V R} (hComp : IsMatrixCompatible G J)
    {ι o i j : V} (hne : sisoPartitionIdx G ι o i ≠ sisoPartitionIdx G ι o j)
    (hJ : J i j ≠ 0) :
    sisoPartitionIdx G ι o j < sisoPartitionIdx G ι o i := by
  have hij : j ≠ i := fun h ↦ hne (congrArg (sisoPartitionIdx G ι o) h.symm)
  have hadj : G.Adj j i := by
    by_contra hnadj
    exact hJ (hComp i j hij hnadj)
  have hi0 : sisoPartitionIdx G ι o i = 0 → False := fun h0 ↦ by
    have hnot : ¬ IsDownstream G ι i := sisoPartitionIdx_eq_zero_iff.mp h0
    have hj_down : IsDownstream G ι j := by
      by_contra hj0
      exact hne (h0.trans (sisoPartitionIdx_eq_zero_iff.mpr hj0).symm)
    exact hnot (hj_down.trans (isDownstream_of_adj hadj))
  have hj2 : sisoPartitionIdx G ι o j = 2 → False := fun h2 ↦ by
    have hnot_up : ¬ IsUpstream G o j := (sisoPartitionIdx_eq_two_iff.mp h2).2
    have hi_up : IsUpstream G o i := by
      by_contra hi2
      have hi_down : IsDownstream G ι i := (sisoPartitionIdx_eq_two_iff.mp h2).1.trans
        (isDownstream_of_adj hadj)
      exact hne ((sisoPartitionIdx_eq_two_iff.mpr ⟨hi_down, hi2⟩).trans h2.symm)
    exact hnot_up (ReflTransGen.trans (isUpstream_of_adj hadj) hi_up)
  generalize hbi : sisoPartitionIdx G ι o i = bi at hne hi0 ⊢
  generalize hbj : sisoPartitionIdx G ι o j = bj at hne hj2 ⊢
  fin_cases bi <;> fin_cases bj <;> simp_all

/-- **Three-block SISO core reduction**: partitioning `V` into
`V₁ = {v | ¬ IsDownstream G ι v}`, `V_c = coreVertexSet G ι o`, and
`V₃ = {v | IsDownstream G ι v ∧ ¬ IsUpstream G o v}`:
1. `J.det` factors as `(det J_{V₁}) * (det J_{V_c}) * (det J_{V₃})`, and
2. whenever `IsDownstream G ι o`, `(sisoHomeostasisMatrix J ι o).det` factors up to `±1` as
   `(det J_{V₁}) * (det H_{V_c}) * (det J_{V₃})`. -/
theorem core_reduction_det_siso {V R : Type*} [CommRing R] [Fintype V] [DecidableEq V]
    (G : Digraph V) (J : Matrix V V R) (ι o : V) (hComp : IsMatrixCompatible G J)
    [Fintype {v : V | ¬ IsDownstream G ι v}]
    [Fintype (coreVertexSet G ι o)]
    [Fintype {v : V | IsDownstream G ι v ∧ ¬ IsUpstream G o v}] :
    J.det =
      (J.submatrix (Subtype.val : {v : V | ¬ IsDownstream G ι v} → V) Subtype.val).det *
        (J.submatrix (Subtype.val : coreVertexSet G ι o → V) Subtype.val).det *
        (J.submatrix (Subtype.val : {v : V | IsDownstream G ι v ∧ ¬ IsUpstream G o v} → V)
          Subtype.val).det ∧
    (∀ h : IsDownstream G ι o,
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        (sisoHomeostasisMatrix J ι o).det =
          ε *
            (J.submatrix (Subtype.val : {v : V | ¬ IsDownstream G ι v} → V) Subtype.val).det *
            (sisoHomeostasisMatrix
              (J.submatrix (Subtype.val : coreVertexSet G ι o → V) Subtype.val)
              ⟨ι, ReflTransGen.refl, h⟩ ⟨o, h, ReflTransGen.refl⟩).det *
            (J.submatrix (Subtype.val : {v : V | IsDownstream G ι v ∧ ¬ IsUpstream G o v} → V)
              Subtype.val).det) := by
  classical
  let V₁ := {v : V | ¬ IsDownstream G ι v}
  let Vc := coreVertexSet G ι o
  let V₃ := {v : V | IsDownstream G ι v ∧ ¬ IsUpstream G o v}
  let blk : V → Fin 3 := sisoPartitionIdx G ι o
  have hAcycJ : (blockDependencyDigraph J blk blk).IsAcyclic := by
    rw [Digraph.isAcyclic_iff_exists_linearOrder]
    refine ⟨OrderDual.instLinearOrder (Fin 3), fun b₁ b₂ hadj ↦ ?_⟩
    obtain ⟨hne, i, j, rfl, rfl, hJ⟩ := hadj
    exact sisoPartitionIdx_lt_of_compatible_ne hComp hne hJ
  have hJ_prod := det_eq_prod_blocks_of_isAcyclic J blk hAcycJ
  let hb0 : ({v : V // blk v = 0} ≃ V₁) :=
    Equiv.subtypeEquivRight fun v ↦ sisoPartitionIdx_eq_zero_iff
  let hb1 : ({v : V // blk v = 1} ≃ Vc) :=
    Equiv.subtypeEquivRight fun v ↦ sisoPartitionIdx_eq_one_iff
  let hb2 : ({v : V // blk v = 2} ≃ V₃) :=
    Equiv.subtypeEquivRight fun v ↦ sisoPartitionIdx_eq_two_iff
  have hdet0 : (J.submatrix (Subtype.val : {v // blk v = 0} → V) Subtype.val).det =
      (J.submatrix (Subtype.val : V₁ → V) Subtype.val).det := by
    rw [← Matrix.det_submatrix_equiv_self hb0.symm]
    congr 1
  have hdet1 : (J.submatrix (Subtype.val : {v // blk v = 1} → V) Subtype.val).det =
      (J.submatrix (Subtype.val : Vc → V) Subtype.val).det := by
    rw [← Matrix.det_submatrix_equiv_self hb1.symm]
    congr 1
  have hdet2 : (J.submatrix (Subtype.val : {v // blk v = 2} → V) Subtype.val).det =
      (J.submatrix (Subtype.val : V₃ → V) Subtype.val).det := by
    rw [← Matrix.det_submatrix_equiv_self hb2.symm]
    congr 1
  have hJ_main : J.det =
      (J.submatrix (Subtype.val : V₁ → V) Subtype.val).det *
        (J.submatrix (Subtype.val : Vc → V) Subtype.val).det *
        (J.submatrix (Subtype.val : V₃ → V) Subtype.val).det := by
    rw [hJ_prod, Fin.prod_univ_three, hdet0, hdet1, hdet2]
  refine ⟨hJ_main, fun hio ↦ ?_⟩
  let ιc : Vc := ⟨ι, ReflTransGen.refl, hio⟩
  let oc : Vc := ⟨o, hio, ReflTransGen.refl⟩
  let M := sisoHomeostasisRect J ι o
  let rowBlk : {v : V // v ≠ ι} → Fin 3 := fun r ↦ blk r.val
  let colBlk : {v : V // v ≠ o} → Fin 3 := fun c ↦ blk c.val
  have hι_not_0 : ¬ (¬ IsDownstream G ι ι) := not_not.mpr ReflTransGen.refl
  have ho_not_0 : ¬ (¬ IsDownstream G ι o) := not_not.mpr hio
  have hι_not_2 : ¬ (IsDownstream G ι ι ∧ ¬ IsUpstream G o ι) := fun h ↦ h.2 hio
  have ho_not_2 : ¬ (IsDownstream G ι o ∧ ¬ IsUpstream G o o) := fun h ↦ h.2 ReflTransGen.refl
  let e0 : {r : {v : V // v ≠ ι} // rowBlk r = 0} ≃ {c : {v : V // v ≠ o} // colBlk c = 0} :=
    { toFun := fun r ↦
        ⟨⟨r.val.val, fun ho ↦ ho_not_0 (ho ▸
          (sisoPartitionIdx_eq_zero_iff (G := G) (ι := ι) (o := o)).mp r.property)⟩, r.property⟩
      invFun := fun c ↦
        ⟨⟨c.val.val, fun hι ↦ hι_not_0 (hι ▸
          (sisoPartitionIdx_eq_zero_iff (G := G) (ι := ι) (o := o)).mp c.property)⟩, c.property⟩
      left_inv := fun r ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun c ↦ Subtype.ext (Subtype.ext rfl) }
  let e2 : {r : {v : V // v ≠ ι} // rowBlk r = 2} ≃ {c : {v : V // v ≠ o} // colBlk c = 2} :=
    { toFun := fun r ↦
        ⟨⟨r.val.val, fun ho ↦ ho_not_2 (ho ▸
          (sisoPartitionIdx_eq_two_iff (G := G) (ι := ι) (o := o)).mp r.property)⟩, r.property⟩
      invFun := fun c ↦
        ⟨⟨c.val.val, fun hι ↦ hι_not_2 (hι ▸
          (sisoPartitionIdx_eq_two_iff (G := G) (ι := ι) (o := o)).mp c.property)⟩, c.property⟩
      left_inv := fun r ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun c ↦ Subtype.ext (Subtype.ext rfl) }
  let r1Equiv : {r : {v : V // v ≠ ι} // rowBlk r = 1} ≃ {v : Vc // v ≠ ιc} :=
    { toFun := fun r ↦
        ⟨⟨r.val.val, (sisoPartitionIdx_eq_one_iff (G := G) (ι := ι) (o := o)).mp r.property⟩,
          fun h ↦ r.val.property (congrArg Subtype.val h)⟩
      invFun := fun v ↦
        ⟨⟨v.val.val, fun h ↦ v.property
            (Subtype.ext h)⟩, sisoPartitionIdx_eq_one_iff.mpr v.val.property⟩
      left_inv := fun r ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun v ↦ Subtype.ext (Subtype.ext rfl) }
  let c1Equiv : {c : {v : V // v ≠ o} // colBlk c = 1} ≃ {v : Vc // v ≠ oc} :=
    { toFun := fun c ↦
        ⟨⟨c.val.val, (sisoPartitionIdx_eq_one_iff (G := G) (ι := ι) (o := o)).mp c.property⟩,
          fun h ↦ c.val.property (congrArg Subtype.val h)⟩
      invFun := fun v ↦
        ⟨⟨v.val.val, fun h ↦ v.property
            (Subtype.ext h)⟩, sisoPartitionIdx_eq_one_iff.mpr v.val.property⟩
      left_inv := fun c ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun v ↦ Subtype.ext (Subtype.ext rfl) }
  let e1 : {r : {v : V // v ≠ ι} // rowBlk r = 1} ≃ {c : {v : V // v ≠ o} // colBlk c = 1} :=
    (r1Equiv.trans (sisoColEquiv ιc oc).symm).trans c1Equiv.symm
  let eBlk : ∀ b : Fin 3,
      {r : {v : V // v ≠ ι} // rowBlk r = b} ≃ {c : {v : V // v ≠ o} // colBlk c = b} :=
    Fin.cases e0 (Fin.cases e1 (Fin.cases e2 (fun i ↦ Fin.elim0 i)))
  have hAcycM : (blockDependencyDigraph M rowBlk colBlk).IsAcyclic := by
    rw [Digraph.isAcyclic_iff_exists_linearOrder]
    refine ⟨OrderDual.instLinearOrder (Fin 3), fun b₁ b₂ hadj ↦ ?_⟩
    obtain ⟨hne, r, c, rfl, rfl, hM⟩ := hadj
    exact sisoPartitionIdx_lt_of_compatible_ne hComp hne hM
  have hM_prod := det_submatrix_eq_prod_blocks_of_isAcyclic M rowBlk colBlk eBlk hAcycM
  let r0Equiv : {r : {v : V // v ≠ ι} // rowBlk r = 0} ≃ V₁ :=
    { toFun := fun r ↦ ⟨r.val.val, sisoPartitionIdx_eq_zero_iff.mp r.property⟩
      invFun := fun v ↦
        ⟨⟨v.val, fun hι ↦ by
          have hv : ¬ IsDownstream G ι v.val := v.property
          exact hι_not_0 (hι ▸ hv)⟩,
          (sisoPartitionIdx_eq_zero_iff (G := G) (ι := ι) (o := o) (v := v.val)).mpr v.property⟩
      left_inv := fun r ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun v ↦ Subtype.ext rfl }
  let r2Equiv : {r : {v : V // v ≠ ι} // rowBlk r = 2} ≃ V₃ :=
    { toFun := fun r ↦ ⟨r.val.val, sisoPartitionIdx_eq_two_iff.mp r.property⟩
      invFun := fun v ↦
        ⟨⟨v.val, fun hι ↦ by
          have hv : IsDownstream G ι v.val ∧ ¬ IsUpstream G o v.val := v.property
          exact hι_not_2 (hι ▸ hv)⟩,
          (sisoPartitionIdx_eq_two_iff (G := G) (ι := ι) (o := o) (v := v.val)).mpr v.property⟩
      left_inv := fun r ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun v ↦ Subtype.ext rfl }
  have hm0 :
      (M.submatrix (Subtype.val : {r // rowBlk r = 0} → {v // v ≠ ι})
        (Subtype.val ∘ eBlk 0)).det =
        (J.submatrix (Subtype.val : V₁ → V) Subtype.val).det := by
    rw [← Matrix.det_submatrix_equiv_self r0Equiv.symm]
    congr 1
  have hm2 :
      (M.submatrix (Subtype.val : {r // rowBlk r = 2} → {v // v ≠ ι})
        (Subtype.val ∘ eBlk 2)).det =
        (J.submatrix (Subtype.val : V₃ → V) Subtype.val).det := by
    rw [← Matrix.det_submatrix_equiv_self r2Equiv.symm]
    congr 1
  have hm1 :
      (M.submatrix (Subtype.val : {r // rowBlk r = 1} → {v // v ≠ ι})
        (Subtype.val ∘ eBlk 1)).det =
        (sisoHomeostasisMatrix (J.submatrix (Subtype.val : Vc → V) Subtype.val) ιc oc).det := by
    rw [← Matrix.det_submatrix_equiv_self r1Equiv.symm]
    congr 1
  let eAll := blockEquiv rowBlk colBlk eBlk
  let u := Equiv.Perm.sign (eAll.trans (sisoColEquiv ι o))
  have hrect : ((sisoHomeostasisRect J ι o).submatrix id eAll).det =
      (u : R) * (sisoHomeostasisMatrix J ι o).det :=
    det_sisoHomeostasisRect_eq_sign_mul J ι o eAll
  have hu2 : (u : R) * (u : R) = 1 := by
    rcases Int.units_eq_one_or u with hu | hu <;> simp [hu]
  refine ⟨(u : ℤ), (Int.units_eq_one_or u).imp (congrArg Units.val) (congrArg Units.val), ?_⟩
  have h1 : (sisoHomeostasisMatrix J ι o).det =
      (u : R) * ((sisoHomeostasisRect J ι o).submatrix id eAll).det := by
    rw [hrect, ← mul_assoc, hu2, one_mul]
  rw [h1, hM_prod, Fin.prod_univ_three, hm0, hm1, hm2]
  ring

section FormalAndNonvanishing
variable {V : Type*}

/-- Index type for the nonzero entries of the formal Jacobian matrix of a digraph `G`: pairs
`(i, j)` such that either `i = j` or `(j, i)` is an arc of `G`. -/
abbrev FormalEntryVar (G : Digraph V) : Type _ :=
  {e : V × V // e.1 = e.2 ∨ G.Adj e.2 e.1}

/-- Definitional unfolding of `Dynamics.FormalEntryVar`. -/
lemma formalEntryVar_def (G : Digraph V) :
    FormalEntryVar G = {e : V × V // e.1 = e.2 ∨ G.Adj e.2 e.1} := rfl

/-- The formal symbolic Jacobian matrix of `G` over `MvPolynomial (FormalEntryVar G) ℤ`, placing
an independent indeterminate `MvPolynomial.X ⟨(i, j), h⟩` at each diagonal or arc entry and `0`
elsewhere. -/
noncomputable def formalJacobian [DecidableEq V] (G : Digraph V) :
    Matrix V V (MvPolynomial (FormalEntryVar G) ℤ) := by
  classical
  exact Matrix.of fun i j ↦
    if h : i = j ∨ G.Adj j i then MvPolynomial.X ⟨(i, j), h⟩ else 0

/-- Entry formula for `Dynamics.formalJacobian` when `i = j ∨ G.Adj j i`. -/
@[simp, grind =] theorem formalJacobian_apply_pos [DecidableEq V] (G : Digraph V) {i j : V}
    (h : i = j ∨ G.Adj j i) :
    formalJacobian G i j = MvPolynomial.X ⟨(i, j), h⟩ := by
  classical
  simp [formalJacobian, h]

/-- Entry formula for `Dynamics.formalJacobian` when `¬ (i = j ∨ G.Adj j i)`. -/
@[simp, grind =] theorem formalJacobian_apply_neg [DecidableEq V] (G : Digraph V) {i j : V}
    (h : ¬ (i = j ∨ G.Adj j i)) :
    formalJacobian G i j = 0 := by
  classical
  simp [formalJacobian, h]

/-- The formal Jacobian matrix `formalJacobian G` is compatible with `G`. -/
theorem isMatrixCompatible_formalJacobian [DecidableEq V] (G : Digraph V) :
    IsMatrixCompatible G (formalJacobian G) := by
  intro i j hij hnadj
  exact formalJacobian_apply_neg G (not_or.mpr ⟨hij.symm, hnadj⟩)

private lemma exists_bij_of_isIOPath {G : Digraph V} {ι o : V} {P : List V}
    (hP : IsIOPath G ι o P) :
    ∃ σ : {v : V // v ≠ ι} ≃ {v : V // v ≠ o},
      ∀ v : {v : V // v ≠ ι}, v.val = (σ v).val ∨ G.Adj (σ v).val v.val := by
  classical
  have hnd : P.Nodup := hP.1.1.nodup
  have hchain : P.IsChain G.Adj := hP.1.1.isChain
  have hhead : P.head? = some ι := hP.1.2.1
  have hlast : P.getLast? = some o := hP.1.2.2
  have hlen2 : 2 ≤ P.length := hP.2
  obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp hhead
  have hP0 : P[0]'(by omega) = ι := by subst ht; rfl
  obtain ⟨w, hw⟩ := List.getLast?_eq_some_iff.mp hlast
  have hPlast : P[P.length - 1]'(by omega) = o := by subst hw; simp
  have hι_mem : ι ∈ P := List.mem_of_head? hhead
  have ho_mem : o ∈ P := List.mem_of_getLast? hlast
  let toFun : {v : V // v ≠ ι} → {v : V // v ≠ o} := fun v ↦
    if hv : v.val ∈ P then
      let idx := P.idxOf v.val
      have hidx_lt : idx < P.length := List.idxOf_lt_length_iff.mpr hv
      have hidx_pos : 0 < idx := by
        by_contra h0
        have hidx0 : idx = 0 := by omega
        have h0' : P[idx]'hidx_lt = P[0]'(by omega) := by congr 1
        exact v.property (((List.getElem_idxOf hidx_lt).symm.trans h0').trans hP0)
      have hpred_lt : idx - 1 < P.length := by omega
      ⟨P[idx - 1]'hpred_lt, fun hpo ↦ by
        have hinj := List.nodup_iff_injective_getElem.mp hnd
        have heq : (⟨idx - 1, hpred_lt⟩ : Fin P.length) = ⟨P.length - 1, by omega⟩ :=
          hinj (hpo.trans hPlast.symm)
        have : idx - 1 = P.length - 1 := congrArg Fin.val heq
        omega⟩
    else
      ⟨v.val, fun hvo ↦ hv (hvo ▸ ho_mem)⟩
  let invFun : {v : V // v ≠ o} → {v : V // v ≠ ι} := fun u ↦
    if hu : u.val ∈ P then
      let idx := P.idxOf u.val
      have hidx_lt : idx < P.length := List.idxOf_lt_length_iff.mpr hu
      have hidx_ne_last : idx ≠ P.length - 1 := fun hlast_eq ↦ by
        have hl' : P[idx]'hidx_lt = P[P.length - 1]'(by omega) := by congr 1
        exact u.property (((List.getElem_idxOf hidx_lt).symm.trans hl').trans hPlast)
      have hsucc_lt : idx + 1 < P.length := by omega
      ⟨P[idx + 1]'hsucc_lt, fun hpι ↦ by
        have hinj := List.nodup_iff_injective_getElem.mp hnd
        have heq : (⟨idx + 1, hsucc_lt⟩ : Fin P.length) = ⟨0, by omega⟩ :=
          hinj (hpι.trans hP0.symm)
        have : idx + 1 = 0 := congrArg Fin.val heq
        omega⟩
    else
      ⟨u.val, fun huι ↦ hu (huι ▸ hι_mem)⟩
  have hleft : LeftInverse invFun toFun := fun v ↦ by
    by_cases hv : v.val ∈ P
    · dsimp only [toFun]
      rw [dite_eq_left_of_eq_true (eq_true hv)]
      set idx := P.idxOf v.val
      have hidx_lt : idx < P.length := List.idxOf_lt_length_iff.mpr hv
      have hidx_pos : 0 < idx := by
        by_contra h0
        have hidx0 : idx = 0 := by omega
        have h0' : P[idx]'hidx_lt = P[0]'(by omega) := by congr 1
        exact v.property (((List.getElem_idxOf hidx_lt).symm.trans h0').trans hP0)
      have hpred_lt : idx - 1 < P.length := by omega
      have hmem_pred : P[idx - 1]'hpred_lt ∈ P := List.getElem_mem hpred_lt
      dsimp only [invFun]
      rw [dite_eq_left_of_eq_true (eq_true hmem_pred)]
      have hidx_pred : P.idxOf (P[idx - 1]'hpred_lt) = idx - 1 := by
        have hinj := List.nodup_iff_injective_getElem.mp hnd
        have hlt2 : P.idxOf (P[idx - 1]'hpred_lt) < P.length :=
          List.idxOf_lt_length_iff.mpr hmem_pred
        exact congrArg Fin.val
          (hinj (a₁ := ⟨P.idxOf (P[idx - 1]'hpred_lt), hlt2⟩) (a₂ := ⟨idx - 1, hpred_lt⟩)
            (List.getElem_idxOf hlt2))
      apply Subtype.ext
      have hsucc_eq : P.idxOf (P[idx - 1]'hpred_lt) + 1 = idx := by omega
      have h1 : P[P.idxOf (P[idx - 1]'hpred_lt) + 1]'(by omega) = P[idx]'hidx_lt := by congr 1
      exact h1.trans (List.getElem_idxOf hidx_lt)
    · dsimp only [toFun]
      rw [dite_eq_right_of_eq_false (eq_false hv)]
      dsimp only [invFun]
      rw [dite_eq_right_of_eq_false (eq_false hv)]
  have hright : RightInverse invFun toFun := fun u ↦ by
    by_cases hu : u.val ∈ P
    · dsimp only [invFun]
      rw [dite_eq_left_of_eq_true (eq_true hu)]
      set idx := P.idxOf u.val
      have hidx_lt : idx < P.length := List.idxOf_lt_length_iff.mpr hu
      have hidx_ne_last : idx ≠ P.length - 1 := fun hlast_eq ↦ by
        have hl' : P[idx]'hidx_lt = P[P.length - 1]'(by omega) := by congr 1
        exact u.property (((List.getElem_idxOf hidx_lt).symm.trans hl').trans hPlast)
      have hsucc_lt : idx + 1 < P.length := by omega
      have hmem_succ : P[idx + 1]'hsucc_lt ∈ P := List.getElem_mem hsucc_lt
      dsimp only [toFun]
      rw [dite_eq_left_of_eq_true (eq_true hmem_succ)]
      have hidx_succ : P.idxOf (P[idx + 1]'hsucc_lt) = idx + 1 := by
        have hinj := List.nodup_iff_injective_getElem.mp hnd
        have hlt2 : P.idxOf (P[idx + 1]'hsucc_lt) < P.length :=
          List.idxOf_lt_length_iff.mpr hmem_succ
        exact congrArg Fin.val
          (hinj (a₁ := ⟨P.idxOf (P[idx + 1]'hsucc_lt), hlt2⟩) (a₂ := ⟨idx + 1, hsucc_lt⟩)
            (List.getElem_idxOf hlt2))
      apply Subtype.ext
      have hpred_eq : P.idxOf (P[idx + 1]'hsucc_lt) - 1 = idx := by omega
      have h1 : P[P.idxOf (P[idx + 1]'hsucc_lt) - 1]'(by omega) = P[idx]'hidx_lt := by congr 1
      exact h1.trans (List.getElem_idxOf hidx_lt)
    · dsimp only [invFun]
      rw [dite_eq_right_of_eq_false (eq_false hu)]
      dsimp only [toFun]
      rw [dite_eq_right_of_eq_false (eq_false hu)]
  refine ⟨⟨toFun, invFun, hleft, hright⟩, fun v ↦ ?_⟩
  by_cases hv : v.val ∈ P
  · right
    change G.Adj (toFun v).val v.val
    dsimp only [toFun]
    rw [dite_eq_left_of_eq_true (eq_true hv)]
    set idx := P.idxOf v.val
    have hidx_lt : idx < P.length := List.idxOf_lt_length_iff.mpr hv
    have hidx_pos : 0 < idx := by
      by_contra h0
      have hidx0 : idx = 0 := by omega
      have h0' : P[idx]'hidx_lt = P[0]'(by omega) := by congr 1
      exact v.property (((List.getElem_idxOf hidx_lt).symm.trans h0').trans hP0)
    have hadj := List.isChain_iff_getElem.mp hchain (idx - 1) (by omega)
    have h2 : P[idx - 1 + 1]'(by omega) = P[idx]'hidx_lt := by congr 1; omega
    rw [h2, List.getElem_idxOf hidx_lt] at hadj
    exact hadj
  · left
    change v.val = (toFun v).val
    dsimp only [toFun]
    rw [dite_eq_right_of_eq_false (eq_false hv)]

/-- **Formal homeostasis determinant characterization**:
`(sisoHomeostasisMatrix (formalJacobian G) ι o).det ≠ 0`
if and only if `IsDownstream G ι o`. -/
theorem det_formalHomeostasisMatrix_ne_zero_iff_isDownstream [Fintype V] [DecidableEq V]
    (G : Digraph V) (ι o : V) :
    (sisoHomeostasisMatrix (formalJacobian G) ι o).det ≠ 0 ↔ IsDownstream G ι o := by
  let FJ := formalJacobian G
  change (sisoHomeostasisMatrix FJ ι o).det ≠ 0 ↔ IsDownstream G ι o
  classical
  constructor
  · intro hne
    by_contra hnot
    have hιo : ι ≠ o := fun h ↦ hnot (h ▸ isDownstream_refl G ι)
    let RIdx := {v : V // v ≠ ι}
    let CIdx := {v : V // v ≠ o}
    let R₀ : Finset RIdx := Finset.univ.filter fun r ↦ ¬ IsDownstream G ι r.val
    let C₀ : Finset CIdx := Finset.univ.filter fun c ↦ ¬ IsDownstream G ι c.val
    let f : C₀ → R₀ := fun c ↦
      ⟨⟨c.val.val, fun hι ↦ (Finset.mem_filter.mp c.property).2 (hι ▸ isDownstream_refl G ι)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp c.property).2⟩⟩
    have hf_inj : Function.Injective f := fun c₁ c₂ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun x : R₀ ↦ x.val.val) h))
    have hcard_le : C₀.card ≤ R₀.card := by
      simpa using Fintype.card_le_of_injective f hf_inj
    have ho_mem : (⟨o, hιo.symm⟩ : RIdx) ∈ R₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
    have ho_not_img : (⟨⟨o, hιo.symm⟩, ho_mem⟩ : R₀) ∉ Set.range f := by
      rintro ⟨c, hc⟩
      exact c.val.property (congrArg (fun x : R₀ ↦ x.val.val) hc)
    have hcard_lt : C₀.card < R₀.card := by
      have hsub : Finset.univ.image f ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
        refine ⟨⟨⟨o, hιo.symm⟩, ho_mem⟩, Finset.mem_univ _, ?_⟩
        simpa using ho_not_img
      have := Finset.card_lt_card hsub
      rw [Finset.card_image_of_injective _ hf_inj] at this
      simpa using this
    let M := sisoHomeostasisRect FJ ι o
    have hM0 : ∀ r : RIdx, ∀ c : CIdx,
        ¬ IsDownstream G ι r.val → IsDownstream G ι c.val → M r c = 0 := by
      intro r c hr hc
      apply formalJacobian_apply_neg
      rintro (heq | hadj)
      · exact hr (heq ▸ hc)
      · exact hr (hc.trans (isDownstream_of_adj hadj))
    have hdet_eq0 : (sisoHomeostasisMatrix FJ ι o).det = 0 := by
      rw [Matrix.det_apply']
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      have hex : ∃ r : RIdx, ¬ IsDownstream G ι r.val ∧
          IsDownstream G ι ((sisoColEquiv ι o).symm (σ⁻¹ r)).val := by
        by_contra hall
        push Not at hall
        let g : R₀ → C₀ := fun r ↦
          ⟨(sisoColEquiv ι o).symm (σ⁻¹ r.val),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall r.val
                (Finset.mem_filter.mp r.property).2⟩⟩
        have hg_inj : Function.Injective g := fun r₁ r₂ h ↦
          Subtype.ext (σ⁻¹.injective ((sisoColEquiv ι o).symm.injective
            (congrArg Subtype.val h)))
        have hle : R₀.card ≤ C₀.card := by
          simpa using Fintype.card_le_of_injective g hg_inj
        omega
      obtain ⟨r, hr, hc⟩ := hex
      have hprod0 :
          (∏ x : RIdx, sisoHomeostasisMatrix FJ ι o (σ x) x) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (σ⁻¹ r)) ?_
        simp only [sisoHomeostasisMatrix_def, Matrix.submatrix_apply, id_eq]
        change sisoHomeostasisRect FJ ι o (σ (σ.symm r))
          ((sisoColEquiv ι o).symm (σ⁻¹ r)) = 0
        rw [σ.apply_symm_apply r]
        exact hM0 r ((sisoColEquiv ι o).symm (σ⁻¹ r)) hr hc
      rw [hprod0, mul_zero]
    exact hne hdet_eq0
  · intro hdown
    obtain ⟨σ, hσ⟩ : ∃ σ : {v : V // v ≠ ι} ≃ {v : V // v ≠ o},
        ∀ v : {v : V // v ≠ ι}, v.val = (σ v).val ∨ G.Adj (σ v).val v.val := by
      by_cases hιo : ι = o
      · subst hιo
        exact ⟨Equiv.refl _, fun v ↦ Or.inl rfl⟩
      · obtain ⟨P, hP⟩ := exists_isIOPath_of_isDownstream hιo hdown
        exact exists_bij_of_isIOPath hP
    let val : FormalEntryVar G → ℤ := fun e ↦
      if ∃ v : {v : V // v ≠ ι}, e.val = (v.val, (σ v).val) then 1 else 0
    have hrect_det : ((sisoHomeostasisRect FJ ι o).submatrix id σ).det ≠ 0 := by
      intro h0
      have heval : ((MvPolynomial.eval val).mapMatrix
          ((sisoHomeostasisRect FJ ι o).submatrix id σ)).det = 0 := by
        rw [← RingHom.map_det, h0, map_zero]
      have hmat_id :
          ((MvPolynomial.eval val).mapMatrix
            ((sisoHomeostasisRect FJ ι o).submatrix id σ)) =
            (1 : Matrix {v : V // v ≠ ι} {v : V // v ≠ ι} ℤ) := by
        ext u v
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
          sisoHomeostasisRect_apply]
        by_cases huv : u = v
        · subst huv
          rw [Matrix.one_apply_eq]
          dsimp only [FJ]
          rw [formalJacobian_apply_pos G (hσ u)]
          simp only [MvPolynomial.eval_X]
          dsimp only [val]
          split_ifs with h
          · rfl
          · exact False.elim (h ⟨u, rfl⟩)
        · rw [Matrix.one_apply_ne huv]
          have hnot : ¬ ∃ w : {x : V // x ≠ ι}, (u.val, (σ v).val) = (w.val, (σ w).val) := by
            rintro ⟨w, hw⟩
            have huw : u = w := Subtype.ext (Prod.mk.inj hw).1
            subst huw
            have hsv : σ v = σ u := Subtype.ext (Prod.mk.inj hw).2
            exact huv (σ.injective hsv).symm
          dsimp only [FJ]
          by_cases hadj : u.val = (σ v).val ∨ G.Adj (σ v).val u.val
          · rw [formalJacobian_apply_pos G hadj]
            simp only [MvPolynomial.eval_X]
            dsimp only [val]
            split_ifs
            rfl
          · rw [formalJacobian_apply_neg G hadj, map_zero]
      rw [hmat_id, Matrix.det_one] at heval
      exact one_ne_zero heval
    obtain ⟨ε, hε, hdet⟩ := det_sisoHomeostasisRect_eq_pm_mul FJ ι o σ
    intro h0
    rw [h0, mul_zero] at hdet
    exact hrect_det hdet

/-- For any SISO core network `(G, ι, o)`, the determinant of
`sisoHomeostasisMatrix (formalJacobian G) ι o`
is a nonzero multivariate polynomial. -/
theorem isCoreSISO_det_formalHomeostasisMatrix_ne_zero [Fintype V] [DecidableEq V]
    {G : Digraph V} {ι o : V} (hCore : IsCoreSISO G ι o) :
    (sisoHomeostasisMatrix (formalJacobian G) ι o).det ≠ 0 :=
  (det_formalHomeostasisMatrix_ne_zero_iff_isDownstream G ι o).mpr (hCore o).1

/-- If `o` is not downstream from `ι` in `G`, then
`(sisoHomeostasisMatrix (formalJacobian G) ι o).det = 0`. -/
theorem det_formalHomeostasisMatrix_eq_zero_of_not_isDownstream [Fintype V] [DecidableEq V]
    {G : Digraph V} {ι o : V} (hNot : ¬ IsDownstream G ι o) :
    (sisoHomeostasisMatrix (formalJacobian G) ι o).det = 0 :=
  not_ne_iff.mp ((det_formalHomeostasisMatrix_ne_zero_iff_isDownstream G ι o).not.mpr hNot)

end FormalAndNonvanishing
end BlockAndCoreReduction

/-! ### Section 2: Input = Output Core and Strongly Connected Regulatory Decomposition -/

section InputEqOutput

/-- When `ι = o`, a node `ρ` belongs to `coreVertexSet G ι ι` if and only if there is a closed
directed walk `C : TauCeti.ArrowWalk G.AdjHom ι ι` visiting `ρ`. -/
theorem mem_coreVertexSet_self_iff {V : Type*} {G : Digraph V} {ι ρ : V} :
    ρ ∈ coreVertexSet G ι ι ↔ ∃ C : TauCeti.ArrowWalk G.AdjHom ι ι, ρ ∈ C.vertices := by
  constructor
  · rintro ⟨hdown, hup⟩
    obtain ⟨p₁⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hdown
    obtain ⟨p₂⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hup
    refine ⟨p₁.comp p₂, ?_⟩
    rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append]
    exact Or.inr (@Quiver.Path.start_mem_vertices V ⟨G.AdjHom⟩ ρ ι p₂)
  · rintro ⟨C, hρ⟩
    obtain ⟨p₁, p₂, rfl⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨G.AdjHom⟩ ι ι C ρ hρ
    exact ⟨Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₁⟩,
      Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₂⟩⟩

/-- When `ι = o`, `(G, ι, ι)` is a SISO core network if and only if every regulatory node `ρ ≠ ι`
lies on a closed directed walk `C : TauCeti.ArrowWalk G.AdjHom ι ι`. -/
theorem isCoreSISO_self_iff_forall_mem_cycle {V : Type*} {G : Digraph V} {ι : V} :
    IsCoreSISO G ι ι ↔
      ∀ ρ ≠ ι, ∃ C : TauCeti.ArrowWalk G.AdjHom ι ι, ρ ∈ C.vertices := by
  constructor
  · intro hCore ρ _
    exact mem_coreVertexSet_self_iff.mp (hCore ρ)
  · intro h ρ
    by_cases hρ : ρ = ι
    · subst hρ
      exact ⟨ReflTransGen.refl, ReflTransGen.refl⟩
    · exact mem_coreVertexSet_self_iff.mpr (h ρ hρ)

/-- When `ι = o`, `sisoHomeostasisMatrix J ι ι` equals the regulatory submatrix
`J.submatrix (Subtype.val : {v : V // v ≠ ι} → V) Subtype.val`. -/
theorem sisoHomeostasisMatrix_self_eq_regulatoryJacobian {V R : Type*} [DecidableEq V]
    (J : Matrix V V R) (ι : V) :
    sisoHomeostasisMatrix J ι ι =
      J.submatrix (Subtype.val : {v : V // v ≠ ι} → V) Subtype.val := by
  ext r c
  simp

/-- **Input = output regulatory SCC decomposition**: when `ι = o` and `J` is compatible with `G`,
`(sisoHomeostasisMatrix J ι ι).det` factors as the product of determinants over all strongly
connected components `C : Digraph.SCC (regulatorySubnetwork G ι)`. -/
theorem det_sisoHomeostasisMatrix_self_eq_prod_scc {V R : Type*}
    [CommRing R] [Fintype V] [DecidableEq V]
    (G : Digraph V) (J : Matrix V V R) (ι : V) (hComp : IsMatrixCompatible G J)
    [Fintype (Digraph.SCC (regulatorySubnetwork G ι))]
    [∀ C : Digraph.SCC (regulatorySubnetwork G ι), Fintype C.carrier] :
    (sisoHomeostasisMatrix J ι ι).det =
      ∏ C : Digraph.SCC (regulatorySubnetwork G ι),
        (J.submatrix (fun x : C.carrier ↦ (x : {v // v ≠ ι}).val)
          (fun x : C.carrier ↦ (x : {v // v ≠ ι}).val)).det := by
  rw [sisoHomeostasisMatrix_self_eq_regulatoryJacobian]
  let Greg := regulatorySubnetwork G ι
  let Jreg : Matrix {v // v ≠ ι} {v // v ≠ ι} R :=
    J.submatrix (Subtype.val : {v // v ≠ ι} → V) Subtype.val
  have hAcyc : (blockDependencyDigraph Jreg Greg.toSCC Greg.toSCC).IsAcyclic := by
    have hle : blockDependencyDigraph Jreg Greg.toSCC Greg.toSCC ≤ Greg.condensation.reverse := by
      rintro C₁ C₂ ⟨hne, u, v, rfl, rfl, hJ⟩
      have huv : v ≠ u := fun h ↦ hne (congrArg Greg.toSCC h.symm)
      have hadj : Greg.Adj v u := by
        by_contra hnadj
        exact hJ (hComp u.val v.val (Subtype.val_injective.ne huv)
          (fun hG ↦ hnadj (Digraph.induce_adj.mpr hG)))
      exact ⟨hne.symm, v, u, rfl, rfl, hadj⟩
    exact (Digraph.isAcyclic_condensation Greg).reverse.anti hle
  classical
  have hprod := det_eq_prod_blocks_of_isAcyclic Jreg Greg.toSCC hAcyc
  refine hprod.trans (Finset.prod_congr rfl fun C _ ↦ ?_)
  let eC : C.carrier ≃ {r : {v : V // v ≠ ι} // Greg.toSCC r = C} :=
    Equiv.subtypeEquivRight fun _ ↦ Digraph.SCC.mem_carrier
  rw [← Matrix.det_submatrix_equiv_self eC]
  congr 1

end InputEqOutput

/-! ### Section 3: Canonical SISO Benchmark and Sharpness Witnesses -/

section Witnesses

/-- Canonical 3-node feedforward SISO benchmark digraph `0 → 1 → 2`, `0 → 2` with input `0` and
output `2`. -/
def sisoBenchmarkDigraph : Digraph (Fin 3) :=
  Digraph.ofArcSet {(0, 1), (1, 2), (0, 2)}

private lemma sisoBenchmarkDigraph_isCoreSISO :
    IsCoreSISO sisoBenchmarkDigraph 0 2 := by
  have h01 : IsDownstream sisoBenchmarkDigraph 0 1 :=
    isDownstream_of_adj (by simp [sisoBenchmarkDigraph])
  have h12 : IsDownstream sisoBenchmarkDigraph 1 2 :=
    isDownstream_of_adj (by simp [sisoBenchmarkDigraph])
  intro v
  fin_cases v
  · exact ⟨isDownstream_refl _ _, h01.trans h12⟩
  · exact ⟨h01, h12⟩
  · exact ⟨h01.trans h12, isUpstream_refl _ _⟩

/-- Canonical 3-node feedforward SISO benchmark vector field exhibiting infinitesimal
homeostasis at output node `2`. -/
noncomputable def sisoBenchmarkField :
    EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun p ↦ WithLp.toLp 2 ![p.2 - p.1 0, p.1 0 - p.1 1, p.1 0 - p.1 1 - p.1 2]

private noncomputable def sisoBenchmarkLinearMap₀ :
    (EuclideanSpace ℝ (Fin 3) × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := sisoBenchmarkField
  map_add' p q := by
    ext i
    fin_cases i <;> simp [sisoBenchmarkField] <;> ring
  map_smul' c p := by
    ext i
    fin_cases i <;> simp [sisoBenchmarkField] <;> ring

private noncomputable def sisoBenchmarkLinearMap :
    EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  sisoBenchmarkLinearMap₀.toContinuousLinearMap

private lemma spatialJacobian_sisoBenchmarkField (i j : Fin 3) :
    spatialJacobian sisoBenchmarkField 0 0 i j =
      (sisoBenchmarkLinearMap (EuclideanSpace.basisFun (Fin 3) ℝ j, 0)).ofLp i := by
  have hStrict : HasStrictFDerivAt sisoBenchmarkField sisoBenchmarkLinearMap
      ((0 : EuclideanSpace ℝ (Fin 3)), (0 : ℝ)) :=
    sisoBenchmarkLinearMap.hasStrictFDerivAt
  have hinl : HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ (x, (0 : ℝ)))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prod
        (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) 0 :=
    (hasStrictFDerivAt_id (0 : EuclideanSpace ℝ (Fin 3))).prodMk
      (hasStrictFDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin 3)))
  have h1 : HasStrictFDerivAt (fun x ↦ (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i)
        (sisoBenchmarkField (x, 0)))
      ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i) ∘L
        (sisoBenchmarkLinearMap ∘L
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prod
            (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)))) 0 :=
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i).hasStrictFDerivAt.comp
      (f := fun x ↦ sisoBenchmarkField (x, (0 : ℝ))) 0
      (hStrict.comp (f := fun x : EuclideanSpace ℝ (Fin 3) ↦ (x, (0 : ℝ))) 0 hinl)
  have hfderiv : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (sisoBenchmarkField (x, (0 : ℝ))).ofLp i) 0 =
      ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i) ∘L
        (sisoBenchmarkLinearMap ∘L
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prod
            (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)))) :=
    h1.hasFDerivAt.fderiv
  rw [spatialJacobian_apply, hfderiv]
  rfl

/-- Joint non-vacuity and infinitesimal homeostasis benchmark on a 3-node feedforward SISO network
`0 → 1 → 2, 0 → 2` where input perturbations cancel identically at the output (`x₂'(I) = 0`). -/
theorem sisoBenchmark_admissible_stable_and_homeostatic :
    IsCoreSISO sisoBenchmarkDigraph 0 2 ∧
      IsAdmissibleSISO sisoBenchmarkDigraph 0 sisoBenchmarkField 0 0 ∧
      IsLinearlyStableMatrix (spatialJacobian sisoBenchmarkField 0 0) ∧
      (sisoHomeostasisMatrix (spatialJacobian sisoBenchmarkField 0 0) 0 2).det = 0 := by
  have hJ : ∀ i j : Fin 3, spatialJacobian sisoBenchmarkField 0 0 i j =
      if i = j then -1 else
        if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0) then 1 else
          if (i = 2 ∧ j = 1) then -1 else 0 := by
    intro i j
    rw [spatialJacobian_sisoBenchmarkField]
    fin_cases i <;> fin_cases j <;>
      simp [sisoBenchmarkLinearMap, sisoBenchmarkLinearMap₀, sisoBenchmarkField]
  refine ⟨sisoBenchmarkDigraph_isCoreSISO, ?_, ?_, ?_⟩
  · have hEq : sisoBenchmarkField (0, 0) = 0 := by
      ext i
      fin_cases i <;> simp [sisoBenchmarkField]
    have hStrict : HasStrictFDerivAt sisoBenchmarkField sisoBenchmarkLinearMap
        ((0 : EuclideanSpace ℝ (Fin 3)), (0 : ℝ)) :=
      sisoBenchmarkLinearMap.hasStrictFDerivAt
    have hComp : IsMatrixCompatible sisoBenchmarkDigraph
        (spatialJacobian sisoBenchmarkField 0 0) := by
      intro i j hij hnadj
      rw [hJ i j]
      fin_cases i <;> fin_cases j <;> simp_all [sisoBenchmarkDigraph]
    have hSens : ∀ j : Fin 3, j ≠ 0 → inputSensitivity sisoBenchmarkField 0 0 j = 0 := by
      intro j hj
      have hinr : HasStrictFDerivAt (fun I : ℝ ↦ ((0 : EuclideanSpace ℝ (Fin 3)), I))
          ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).prod (ContinuousLinearMap.id ℝ ℝ)) (0 : ℝ) :=
        (hasStrictFDerivAt_const (0 : EuclideanSpace ℝ (Fin 3)) (0 : ℝ)).prodMk
          (hasStrictFDerivAt_id (0 : ℝ))
      have h1 : HasStrictFDerivAt (fun I : ℝ ↦ (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) j)
            (sisoBenchmarkField ((0 : EuclideanSpace ℝ (Fin 3)), I)))
          ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) j) ∘L
            (sisoBenchmarkLinearMap ∘L
              ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).prod
                (ContinuousLinearMap.id ℝ ℝ)))) (0 : ℝ) :=
        (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) j).hasStrictFDerivAt.comp
          (f := fun I : ℝ ↦ sisoBenchmarkField ((0 : EuclideanSpace ℝ (Fin 3)), I)) (0 : ℝ)
          (hStrict.comp (f := fun I : ℝ ↦ ((0 : EuclideanSpace ℝ (Fin 3)), I)) (0 : ℝ) hinr)
      have hd : deriv (fun I : ℝ ↦
            (sisoBenchmarkField ((0 : EuclideanSpace ℝ (Fin 3)), I)).ofLp j) (0 : ℝ) =
          (((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) j) ∘L
            (sisoBenchmarkLinearMap ∘L
              ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).prod
                (ContinuousLinearMap.id ℝ ℝ)))) (1 : ℝ)) :=
        h1.hasFDerivAt.hasDerivAt.deriv
      rw [inputSensitivity_apply, hd]
      fin_cases j <;>
        simp_all [sisoBenchmarkLinearMap, sisoBenchmarkLinearMap₀, sisoBenchmarkField]
    exact ⟨hEq, ⟨sisoBenchmarkLinearMap, hStrict⟩, hComp, hSens⟩
  · intro μ hμ
    rw [Module.End.hasEigenvalue_iff] at hμ
    obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    have hrow : ∀ i : Fin 3,
        ∑ j : Fin 3, ((spatialJacobian sisoBenchmarkField 0 0 i j : ℝ) : ℂ) * v j =
          μ * v i := fun i ↦ by
      have hi := congrFun hv_mem i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hi
    have h0eq : (μ + 1) * v 0 = 0 := by
      have hr := hrow 0
      rw [Fin.sum_univ_three, hJ 0 0, hJ 0 1, hJ 0 2] at hr
      norm_num at hr
      linear_combination -hr
    have h1eq : (μ + 1) * v 1 = v 0 := by
      have hr := hrow 1
      rw [Fin.sum_univ_three, hJ 1 0, hJ 1 1, hJ 1 2] at hr
      norm_num at hr
      linear_combination -hr
    have h2eq : (μ + 1) * v 2 = v 0 - v 1 := by
      have hr := hrow 2
      rw [Fin.sum_univ_three, hJ 2 0, hJ 2 1, hJ 2 2] at hr
      norm_num at hr
      linear_combination -hr
    by_cases hμ1 : μ + 1 = 0
    · have hμeq : μ = -1 := eq_neg_of_add_eq_zero_left hμ1
      rw [hμeq]
      norm_num
    · have hv0' : v 0 = 0 := (mul_eq_zero.mp h0eq).resolve_left hμ1
      have hv1' : v 1 = 0 := (mul_eq_zero.mp (by simpa [hv0'] using h1eq)).resolve_left hμ1
      have hv2' : v 2 = 0 :=
        (mul_eq_zero.mp (by simpa [hv0', hv1'] using h2eq)).resolve_left hμ1
      exact (hv0 (funext fun i ↦ by fin_cases i <;> assumption)).elim
  · let r₁ : {v : Fin 3 // v ≠ 0} := ⟨1, by decide⟩
    let r₂ : {v : Fin 3 // v ≠ 0} := ⟨2, by decide⟩
    have hrne : r₁ ≠ r₂ := by decide
    refine Matrix.det_zero_of_row_eq hrne (funext fun c ↦ ?_)
    simp only [sisoHomeostasisMatrix_apply, hJ]
    rcases c with ⟨c, hc⟩
    fin_cases c
    · exact False.elim (hc rfl)
    · have hsw : Equiv.swap (0 : Fin 3) 2 1 = 1 :=
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      simp [r₁, r₂, hsw]
    · simp [r₁, r₂]

/-- Sharpness witness: on the disconnected 2-node SISO network `(⊥ : Digraph (Fin 2))` with
input `0` and output `1`, `1` is not downstream from `0` and the formal homeostasis determinant
vanishes identically. -/
theorem not_isDownstream_formalDet_eq_zero_witness :
    ¬ IsDownstream (⊥ : Digraph (Fin 2)) 0 1 ∧
      (sisoHomeostasisMatrix (formalJacobian (⊥ : Digraph (Fin 2))) 0 1).det = 0 := by
  have hnot : ¬ IsDownstream (⊥ : Digraph (Fin 2)) 0 1 := by
    intro h
    cases h with
    | tail _ hadj => exact hadj
  exact ⟨hnot, det_formalHomeostasisMatrix_eq_zero_of_not_isDownstream hnot⟩

end Witnesses

end Dynamics
