/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide

/-!
# Tree Tensor Network Partitions, Contractions, and Orthonormal Functional Evaluations

Core tree-graph and tensor-network infrastructure over an arbitrary finite tree
`T : SimpleGraph V` with external physical vertices `Vext : Finset V` and internal vertices
`V \ Vext`:

1. **Symmetric edge-rank transport and canonical tree partitions**: `edgeOfAdj`, `edgeRank`,
   `adjEdgeCast`, `castEdgeMat`, `castEdgeCols`, `sideEdges`, `sideExt`, `sideInt`, edge-cut
   equivalences (`edgeCutEquiv`, `vertCutEquiv`, `extCutEquiv`), star partitions
   (`starVertEquiv`, `starEdgeEquiv`, `starBondEquiv`, `starPiEquiv`), and restriction/splicing
   maps (`restrictSide`, `spliceSide`, `spliceStarExt`, `spliceStarInt`).
2. **Tree tensor networks and functional tree tensor networks**: `TreeTensor`, `restrictBond`,
   `TreeTensor.eval`, `TreeTensor.evalFun`, Cartesian basis expansion
   (`evalFun_eq_sum_eval_mul_prod`), discrete weighted orthonormal contraction
   (`sum_prod_mul_evalFun_mul_evalFun`), and product-measure $L^2$ expectation contraction
   (`integral_evalFun_mul_evalFun`, `integral_evalFun_mul_evalFun_of_memLp`).
3. **Subtree contractions, edge-cut factorization, and core-determining equations**:
   `restrictSubtreeBond`, `TreeTensor.subtreeEval`, edge-cut factorization
   (`eval_eq_sum_subtreeEval`), and external/internal core-determining equations
   (`eval_eq_sum_extCore_prod_subtreeEval`, `eval_eq_sum_intCore_prod_subtreeEval`).

Sketching, point-query interpolation, gauge invariance, exact recovery, and concrete witnesses live
in `PaperLib.NumericalAnalysis.LinearAlgebra.TreeTensorNetwork.Recovery`.

## Main declarations

* `TreeTensorNetwork.edgeOfAdj`, `TreeTensorNetwork.edgeRank`, `TreeTensorNetwork.adjEdgeCast`,
  `TreeTensorNetwork.castEdgeMat`, `TreeTensorNetwork.castEdgeCols`,
  `TreeTensorNetwork.sideEdges`, `TreeTensorNetwork.sideExt`, `TreeTensorNetwork.sideInt`,
  `TreeTensorNetwork.edgeCutEquiv`, `TreeTensorNetwork.vertCutEquiv`,
  `TreeTensorNetwork.extCutEquiv`, `TreeTensorNetwork.starVertEquiv`,
  `TreeTensorNetwork.starEdgeEquiv`, `TreeTensorNetwork.starBondEquiv`,
  `TreeTensorNetwork.starPiEquiv`, `TreeTensorNetwork.restrictSide`, `TreeTensorNetwork.spliceSide`,
  `TreeTensorNetwork.spliceStarExt`, `TreeTensorNetwork.spliceStarInt`.
* `TreeTensorNetwork.TreeTensor`, `TreeTensorNetwork.restrictBond`,
  `TreeTensorNetwork.TreeTensor.eval`, `TreeTensorNetwork.TreeTensor.evalFun`,
  `TreeTensorNetwork.TreeTensor.evalFun_eq_sum_eval_mul_prod`,
  `TreeTensorNetwork.TreeTensor.sum_prod_mul_evalFun_mul_evalFun`,
  `TreeTensorNetwork.TreeTensor.integral_evalFun_mul_evalFun`,
  `TreeTensorNetwork.TreeTensor.integral_evalFun_mul_evalFun_of_memLp`.
* `TreeTensorNetwork.restrictSubtreeBond`, `TreeTensorNetwork.TreeTensor.subtreeEval`,
  `TreeTensorNetwork.TreeTensor.eval_eq_sum_subtreeEval`,
  `TreeTensorNetwork.TreeTensor.eval_eq_sum_extCore_prod_subtreeEval`,
  `TreeTensorNetwork.TreeTensor.eval_eq_sum_intCore_prod_subtreeEval`.

## References

* Xun Tang, Lexing Ying, *Solving the Fokker-Planck equation of discretized Dean-Kawasaki models
  with functional hierarchical tensor*, arXiv:2503.22816 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace TreeTensorNetwork

open SimpleGraph
open scoped Matrix

/-! ### 1. Tree edge incidence, edge-cut partitions, and star partitions -/

section EdgeIncidence
variable {V : Type*} (T : SimpleGraph V)

/-- Undirected edge in `T.edgeSet` determined by `h : T.Adj u v`. -/
def edgeOfAdj {u v : V} (h : T.Adj u v) : T.edgeSet := ⟨s(u, v), h⟩

theorem edgeOfAdj_def {u v : V} (h : T.Adj u v) : edgeOfAdj T h = ⟨s(u, v), h⟩ := rfl

@[simp, grind =] theorem edgeOfAdj_coe {u v : V} (h : T.Adj u v) :
    ((edgeOfAdj T h : T.edgeSet) : Sym2 V) = s(u, v) := rfl

/-- Symmetry of `TreeTensorNetwork.edgeOfAdj` under edge reversal. -/
theorem edgeOfAdj_symm {u v : V} (h : T.Adj u v) :
    edgeOfAdj T h.symm = edgeOfAdj T h := Subtype.ext Sym2.eq_swap

/-- Bond dimension attached to an oriented edge `h : T.Adj u v`. -/
def edgeRank (r : T.edgeSet → ℕ) {u v : V} (h : T.Adj u v) : ℕ := r (edgeOfAdj T h)

theorem edgeRank_def (r : T.edgeSet → ℕ) {u v : V} (h : T.Adj u v) :
    edgeRank T r h = r (edgeOfAdj T h) := rfl

/-- Symmetry of `TreeTensorNetwork.edgeRank` under edge reversal. -/
theorem edgeRank_symm (r : T.edgeSet → ℕ) {u v : V} (h : T.Adj u v) :
    edgeRank T r h.symm = edgeRank T r h := congrArg r (edgeOfAdj_symm T h)

variable {T}

/-- Canonical equivalence `Fin (r ⟨s(u, v), h⟩) ≃ Fin (r ⟨s(v, u), h.symm⟩)`. -/
def adjEdgeCast (r : T.edgeSet → ℕ) {u v : V} (h : T.Adj u v) :
    Fin (r ⟨s(u, v), h⟩) ≃ Fin (r ⟨s(v, u), h.symm⟩) := finCongr (edgeRank_symm T r h).symm

@[simp, grind =] theorem adjEdgeCast_val (r : T.edgeSet → ℕ) {u v : V} (h : T.Adj u v)
    (α : Fin (r ⟨s(u, v), h⟩)) : (adjEdgeCast r h α).val = α.val := rfl

@[simp, grind =] theorem adjEdgeCast_symm_apply (r : T.edgeSet → ℕ) {u v : V} (h : T.Adj u v)
    (α : Fin (r ⟨s(u, v), h⟩)) : adjEdgeCast r h.symm (adjEdgeCast r h α) = α := by ext; rfl

@[simp, grind =] theorem adjEdgeCast_symm (r : T.edgeSet → ℕ) {u v : V} (h : T.Adj u v) :
    (adjEdgeCast r h).symm = adjEdgeCast r h.symm := rfl

/-- Transports a matrix indexed by `(v, u)`-bond sizes along `Sym2.eq_swap` to `(u, v)`. -/
def castEdgeMat {r₁ r₂ : T.edgeSet → ℕ} {R : Type*} {u v : V} (h : T.Adj u v)
    (A : Matrix (Fin (r₁ ⟨s(v, u), h.symm⟩)) (Fin (r₂ ⟨s(v, u), h.symm⟩)) R) :
    Matrix (Fin (r₁ ⟨s(u, v), h⟩)) (Fin (r₂ ⟨s(u, v), h⟩)) R :=
  A.submatrix (adjEdgeCast r₁ h) (adjEdgeCast r₂ h)

theorem castEdgeMat_def {r₁ r₂ : T.edgeSet → ℕ} {R : Type*} {u v : V} (h : T.Adj u v)
    (A : Matrix (Fin (r₁ ⟨s(v, u), h.symm⟩)) (Fin (r₂ ⟨s(v, u), h.symm⟩)) R) :
    castEdgeMat h A = A.submatrix (adjEdgeCast r₁ h) (adjEdgeCast r₂ h) := rfl

@[simp, grind =] theorem castEdgeMat_apply {r₁ r₂ : T.edgeSet → ℕ} {R : Type*} {u v : V}
    (h : T.Adj u v) (A : Matrix (Fin (r₁ ⟨s(v, u), h.symm⟩)) (Fin (r₂ ⟨s(v, u), h.symm⟩)) R)
    (α : Fin (r₁ ⟨s(u, v), h⟩)) (β : Fin (r₂ ⟨s(u, v), h⟩)) :
    castEdgeMat h A α β = A (adjEdgeCast r₁ h α) (adjEdgeCast r₂ h β) := rfl

@[simp, grind =] theorem transpose_castEdgeMat {r₁ r₂ : T.edgeSet → ℕ} {R : Type*} {u v : V}
    (h : T.Adj u v) (A : Matrix (Fin (r₁ ⟨s(v, u), h.symm⟩)) (Fin (r₂ ⟨s(v, u), h.symm⟩)) R) :
    (castEdgeMat h A)ᵀ = castEdgeMat h Aᵀ := rfl

@[simp, grind =] theorem castEdgeMat_castEdgeMat {r₁ r₂ : T.edgeSet → ℕ} {R : Type*} {u v : V}
    (h : T.Adj u v) (A : Matrix (Fin (r₁ ⟨s(u, v), h⟩)) (Fin (r₂ ⟨s(u, v), h⟩)) R) :
    castEdgeMat h (castEdgeMat h.symm A) = A := rfl

@[simp] theorem castEdgeMat_mul {r₁ r₂ r₃ : T.edgeSet → ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] {u v : V} (h : T.Adj u v)
    (A : Matrix (Fin (r₁ ⟨s(v, u), h.symm⟩)) (Fin (r₂ ⟨s(v, u), h.symm⟩)) R)
    (B : Matrix (Fin (r₂ ⟨s(v, u), h.symm⟩)) (Fin (r₃ ⟨s(v, u), h.symm⟩)) R) :
    castEdgeMat h (A * B) = castEdgeMat h A * castEdgeMat h B := by
  ext α β; simp only [castEdgeMat_apply, Matrix.mul_apply]
  exact ((adjEdgeCast r₂ h).sum_comp fun γ ↦ A _ γ * B γ _).symm

@[simp] theorem castEdgeMat_one {r₁ : T.edgeSet → ℕ} {R : Type*} [Zero R] [One R]
    {u v : V} (h : T.Adj u v) :
    castEdgeMat h (1 : Matrix (Fin (r₁ ⟨s(v, u), h.symm⟩)) (Fin (r₁ ⟨s(v, u), h.symm⟩)) R) = 1 := by
  ext α β; simp [Matrix.one_apply, Fin.ext_iff]

/-- Reindexes the columns of `Matrix ι (Fin (r ⟨s(v, u), h.symm⟩)) R` along `Sym2.eq_swap`. -/
def castEdgeCols {r : T.edgeSet → ℕ} {ι R : Type*} {u v : V} (h : T.Adj u v)
    (A : Matrix ι (Fin (r ⟨s(v, u), h.symm⟩)) R) : Matrix ι (Fin (r ⟨s(u, v), h⟩)) R :=
  A.submatrix id (adjEdgeCast r h)

theorem castEdgeCols_def {r : T.edgeSet → ℕ} {ι R : Type*} {u v : V} (h : T.Adj u v)
    (A : Matrix ι (Fin (r ⟨s(v, u), h.symm⟩)) R) :
    castEdgeCols h A = A.submatrix id (adjEdgeCast r h) := rfl

@[simp, grind =] theorem castEdgeCols_apply {r : T.edgeSet → ℕ} {ι R : Type*} {u v : V}
    (h : T.Adj u v) (A : Matrix ι (Fin (r ⟨s(v, u), h.symm⟩)) R) (i : ι)
    (α : Fin (r ⟨s(u, v), h⟩)) : castEdgeCols h A i α = A i (adjEdgeCast r h α) := rfl

@[simp, grind =] theorem castEdgeCols_castEdgeCols {r : T.edgeSet → ℕ} {ι R : Type*} {u v : V}
    (h : T.Adj u v) (A : Matrix ι (Fin (r ⟨s(u, v), h⟩)) R) :
    castEdgeCols h (castEdgeCols h.symm A) = A := rfl

/-- Compatibility of `TreeTensorNetwork.castEdgeCols` with right matrix multiplication by
`TreeTensorNetwork.castEdgeMat`. -/
theorem castEdgeCols_mul_castEdgeMat {r₁ r₂ : T.edgeSet → ℕ} {ι R : Type*}
    [NonUnitalNonAssocSemiring R] {u v : V} (h : T.Adj u v)
    (A : Matrix ι (Fin (r₁ ⟨s(v, u), h.symm⟩)) R)
    (Q : Matrix (Fin (r₁ ⟨s(v, u), h.symm⟩)) (Fin (r₂ ⟨s(v, u), h.symm⟩)) R) :
    castEdgeCols h (A * Q) = castEdgeCols h A * castEdgeMat h Q := by
  ext i β; simp only [castEdgeCols_apply, castEdgeMat_apply, Matrix.mul_apply]
  exact ((adjEdgeCast r₁ h).sum_comp fun α ↦ A i α * Q α _).symm

theorem mulVec_injective_castEdgeCols_iff {r : T.edgeSet → ℕ} {ι R : Type*} [Semiring R]
    {u v : V} (h : T.Adj u v) (A : Matrix ι (Fin (r ⟨s(v, u), h.symm⟩)) R) :
    Function.Injective (castEdgeCols h A).mulVec ↔ Function.Injective A.mulVec := by
  let e : (Fin (r ⟨s(u, v), h⟩) → R) ≃ (Fin (r ⟨s(v, u), h.symm⟩) → R) :=
    { toFun := fun x β ↦ x ((adjEdgeCast r h).symm β), invFun := fun y α ↦ y (adjEdgeCast r h α),
      left_inv := fun _ ↦ funext fun _ ↦ by simp, right_inv := fun _ ↦ funext fun _ ↦ by simp }
  have hcomp : (castEdgeCols h A).mulVec = A.mulVec ∘ ⇑e := by
    ext x i; simp only [Function.comp_apply, Matrix.mulVec, dotProduct, castEdgeCols_apply]
    exact ((adjEdgeCast r h).sum_comp fun α ↦ A i α * e x α).trans
      (Finset.sum_congr rfl fun α _ ↦ by simp [e])
  refine ⟨fun hinj x y hxy ↦ ?_, fun hinj ↦ by rw [hcomp]; exact hinj.comp e.injective⟩
  have hxy' : (castEdgeCols h A).mulVec (e.symm x) = (castEdgeCols h A).mulVec (e.symm y) := by
    simp only [hcomp, Function.comp_apply, e.apply_symm_apply, hxy]
  rw [← e.apply_symm_apply x, ← e.apply_symm_apply y]; exact congrArg e (hinj hxy')
end EdgeIncidence

section TreePartitions

private lemma isBridge_of_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (huv : T.Adj u v) : T.IsBridge s(u, v) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv

variable {V : Type*} [Fintype V] (T : SimpleGraph V)

/-- Edges of `T` whose endpoints both lie on `T.edgeSide v k`. -/
def sideEdges (v k : V) : Set T.edgeSet := {e | ∀ x ∈ e.val, x ∈ T.edgeSide v k}

theorem sideEdges_def (v k : V) :
    sideEdges T v k = {e : T.edgeSet | ∀ x ∈ e.val, x ∈ T.edgeSide v k} := rfl

@[simp, grind =] theorem mem_sideEdges {v k : V} {e : T.edgeSet} :
    e ∈ sideEdges T v k ↔ ∀ x ∈ e.val, x ∈ T.edgeSide v k := Iff.rfl

/-- External vertices in `Vext` lying on `T.edgeSide v k`. -/
def sideExt (Vext : Finset V) (v k : V) : Set Vext := {u | u.val ∈ T.edgeSide v k}

@[simp, grind =] theorem mem_sideExt {Vext : Finset V} {v k : V} {u : Vext} :
    u ∈ sideExt T Vext v k ↔ u.val ∈ T.edgeSide v k := Iff.rfl

/-- Internal vertices (`∉ Vext`) lying on `T.edgeSide v k`. -/
def sideInt (Vext : Finset V) (v k : V) : Set {w : V // w ∉ Vext} := {u | u.val ∈ T.edgeSide v k}

@[simp, grind =] theorem mem_sideInt {Vext : Finset V} {v k : V} {u : {w : V // w ∉ Vext}} :
    u ∈ sideInt T Vext v k ↔ u.val ∈ T.edgeSide v k := Iff.rfl

/-- Finite-type instance for the branch edge subtype `TreeTensorNetwork.sideEdges T v k`. -/
noncomputable instance instFintypeSideEdges (v k : V) :
    Fintype (sideEdges T v k) := Fintype.ofFinite _

/-- Decidability of membership in `TreeTensorNetwork.sideExt T Vext v k`. -/
noncomputable instance instDecidablePredSideExt [DecidableEq V] (Vext : Finset V) (v k : V) :
    DecidablePred (· ∈ sideExt T Vext v k) :=
  fun u ↦ inferInstanceAs (Decidable (u.val ∈ T.edgeSide v k))

/-- Decidability of membership in `TreeTensorNetwork.sideInt T Vext v k`. -/
noncomputable instance instDecidablePredSideInt [DecidableEq V] (Vext : Finset V) (v k : V) :
    DecidablePred (· ∈ sideInt T Vext v k) :=
  fun u ↦ inferInstanceAs (Decidable (u.val ∈ T.edgeSide v k))

variable {T}

private lemma disjoint_edgeSide (hT : T.IsTree) {v k : V} (hvk : T.Adj v k) :
    Disjoint (T.edgeSide v k) (T.edgeSide k v) := (isBridge_of_adj hT hvk).disjoint_edgeSide

private lemma compl_edgeSide [DecidableEq V] (hT : T.IsTree) {v k : V} (hvk : T.Adj v k) :
    (T.edgeSide v k)ᶜ = T.edgeSide k v :=
  (isBridge_of_adj hT hvk).compl_edgeSide hT.connected.preconnected

private lemma edgeSide_union_edgeSide [DecidableEq V] (hT : T.IsTree) {v k : V} (hvk : T.Adj v k) :
    T.edgeSide v k ∪ T.edgeSide k v = Finset.univ := by
  rw [← compl_edgeSide hT hvk, Finset.union_compl]

private lemma mem_edgeSide_or_mem_edgeSide_swap (hT : T.IsTree) (v k x : V) :
    x ∈ T.edgeSide v k ∨ x ∈ T.edgeSide k v :=
  (hT.connected.preconnected v x).mem_edgeSide_or_mem_edgeSide

/-- Complementarity characterization of `T.edgeSide k v` across a tree bridge `hvk : T.Adj v k`.
-/
theorem mem_edgeSide_swap_iff_notMem (hT : T.IsTree) {v k : V} (hvk : T.Adj v k) {x : V} :
    x ∈ T.edgeSide k v ↔ x ∉ T.edgeSide v k := by
  classical
  rw [← compl_edgeSide hT hvk, Finset.mem_compl]

theorem edge_mem_sideEdges_iff (hT : T.IsTree) {v k : V} (hvk : T.Adj v k) (e : T.edgeSet) :
    e ∈ sideEdges T v k ↔ e.val ≠ s(v, k) ∧ ∃ x ∈ e.val, x ∈ T.edgeSide v k := by
  rcases e with ⟨⟨a, b⟩, hab⟩
  refine ⟨fun h ↦ ⟨fun heq ↦ ?_, a, Sym2.mem_mk_left a b, h a (Sym2.mem_mk_left a b)⟩, ?_⟩
  · have hk : k ∈ s(v, k) := Sym2.mem_mk_right v k
    rw [← heq] at hk; exact (isBridge_of_adj hT hvk).notMem_edgeSide (h k hk)
  · rintro ⟨hne, x, hx, hxs⟩ y hy
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
    exacts [hxs, (hab.mem_edgeSide_iff hne).mp hxs, (hab.mem_edgeSide_iff hne).mpr hxs, hxs]

/-- Disjointness of the two branch edge sets `sideEdges T v k` and `sideEdges T k v` across a
tree edge `hvk : T.Adj v k`. -/
theorem disjoint_sideEdges (hT : T.IsTree) {v k : V} (hvk : T.Adj v k) :
    Disjoint (sideEdges T v k) (sideEdges T k v) := by
  rw [Set.disjoint_left]; intro e hv hk
  exact Finset.disjoint_left.mp (disjoint_edgeSide hT hvk)
    (hv _ (Sym2.out_fst_mem e.val)) (hk _ (Sym2.out_fst_mem e.val))

/-- Every edge of a tree `T` is either the cut edge `s(v, k)` or belongs to one of the two
branch edge sets `sideEdges T v k` or `sideEdges T k v`. -/
theorem edgeSet_eq_or_mem_sideEdges (hT : T.IsTree) {v k : V} (hvk : T.Adj v k) (e : T.edgeSet) :
    e.val = s(v, k) ∨ e ∈ sideEdges T v k ∨ e ∈ sideEdges T k v := by
  by_cases he : e.val = s(v, k)
  · exact Or.inl he
  · right; let x := e.val.out.1; have hx : x ∈ e.val := Sym2.out_fst_mem e.val
    rcases mem_edgeSide_or_mem_edgeSide_swap hT v k x with hxv | hxk
    · exact Or.inl ((edge_mem_sideEdges_iff hT hvk e).mpr ⟨he, x, hx, hxv⟩)
    · exact Or.inr ((edge_mem_sideEdges_iff hT hvk.symm e).mpr ⟨by rwa [Sym2.eq_swap], x, hx, hxk⟩)

/-- Canonical tree edge-cut partition `T.edgeSet ≃ Option (sideEdges T v k ⊕ sideEdges T k v)`. -/
noncomputable def edgeCutEquiv (hT : T.IsTree) {v k : V} (hvk : T.Adj v k) :
    T.edgeSet ≃ Option (sideEdges T v k ⊕ sideEdges T k v) := by
  classical
  exact
    { toFun := fun e ↦ if he : e.val = s(v, k) then none
        else if hv : e ∈ sideEdges T v k then some (Sum.inl ⟨e, hv⟩)
        else some (Sum.inr ⟨e,
          ((edgeSet_eq_or_mem_sideEdges hT hvk e).resolve_left he).resolve_left hv⟩)
      invFun := fun | none => ⟨s(v, k), hvk⟩ | some (Sum.inl e) => e.val | some (Sum.inr e) => e.val
      left_inv := fun e ↦ by
        by_cases he : e.val = s(v, k)
        · simp only [he, ↓reduceDIte]; exact Subtype.ext he.symm
        · by_cases hv : e ∈ sideEdges T v k <;> simp [he, hv]
      right_inv := fun
        | none => by simp
        | some (Sum.inl ⟨e, he⟩) => by simp [((edge_mem_sideEdges_iff hT hvk e).mp he).1, he]
        | some (Sum.inr ⟨e, he⟩) => by
          have hne : e.val ≠ s(v, k) := by
            rw [Sym2.eq_swap]; exact ((edge_mem_sideEdges_iff hT hvk.symm e).mp he).1
          simp [hne, Set.disjoint_right.mp (disjoint_sideEdges hT hvk) he] }

@[simp, grind =] theorem edgeCutEquiv_symm_none (hT : T.IsTree) {v k : V} (hvk : T.Adj v k) :
    (edgeCutEquiv hT hvk).symm none = ⟨s(v, k), hvk⟩ := rfl

@[simp, grind =] theorem edgeCutEquiv_symm_inl (hT : T.IsTree) {v k : V} (hvk : T.Adj v k)
    (e : sideEdges T v k) : (edgeCutEquiv hT hvk).symm (some (Sum.inl e)) = e.val := rfl

@[simp, grind =] theorem edgeCutEquiv_symm_inr (hT : T.IsTree) {v k : V} (hvk : T.Adj v k)
    (e : sideEdges T k v) : (edgeCutEquiv hT hvk).symm (some (Sum.inr e)) = e.val := rfl

private noncomputable def cutEquivOf (hT : T.IsTree) (P : V → Prop) (v k : V) (hvk : T.Adj v k) :
    {w : V // P w} ≃
      {u : {w : V // P w} // u.val ∈ T.edgeSide v k} ⊕
      {u : {w : V // P w} // u.val ∈ T.edgeSide k v} := by
  classical
  exact
    { toFun := fun u ↦ if hu : u.val ∈ T.edgeSide v k then Sum.inl ⟨u, hu⟩
        else Sum.inr ⟨u, (mem_edgeSide_swap_iff_notMem hT hvk).mpr hu⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun u ↦ by by_cases hu : u.val ∈ T.edgeSide v k <;> simp [hu]
      right_inv := fun
        | Sum.inl ⟨u, hu⟩ => by simp [hu]
        | Sum.inr ⟨u, hu⟩ => by simp [(mem_edgeSide_swap_iff_notMem hT hvk).mp hu] }

/-- Canonical edge-cut partition of `V` across `hvk : T.Adj v k`. -/
noncomputable def vertCutEquiv (hT : T.IsTree) (v k : V) (hvk : T.Adj v k) :
    V ≃ T.edgeSide v k ⊕ T.edgeSide k v := by
  classical
  exact
    { toFun := fun x ↦ if hx : x ∈ T.edgeSide v k then Sum.inl ⟨x, hx⟩
        else Sum.inr ⟨x, (mem_edgeSide_swap_iff_notMem hT hvk).mpr hx⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun x ↦ by by_cases hx : x ∈ T.edgeSide v k <;> simp [hx]
      right_inv := fun
        | Sum.inl ⟨x, hx⟩ => by simp [hx]
        | Sum.inr ⟨x, hx⟩ => by simp [(mem_edgeSide_swap_iff_notMem hT hvk).mp hx] }

/-- Canonical edge-cut partition of `Vext` across `hvk : T.Adj v k`. -/
noncomputable def extCutEquiv (hT : T.IsTree) (Vext : Finset V) (v k : V) (hvk : T.Adj v k) :
    Vext ≃ sideExt T Vext v k ⊕ sideExt T Vext k v := by
  classical
  exact
    { toFun := fun u ↦ if hu : u.val ∈ T.edgeSide v k then Sum.inl ⟨u, hu⟩
        else Sum.inr ⟨u, (mem_edgeSide_swap_iff_notMem hT hvk).mpr hu⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun u ↦ by by_cases hu : u.val ∈ T.edgeSide v k <;> simp [hu]
      right_inv := fun
        | Sum.inl ⟨u, hu⟩ => by have hu' : u.val ∈ T.edgeSide v k := hu; simp [hu']
        | Sum.inr ⟨u, hu⟩ => by
          have hu' : u.val ∈ T.edgeSide k v := hu
          simp [(mem_edgeSide_swap_iff_notMem hT hvk).mp hu'] }

private lemma notMem_edgeSide_neighbor (hT : T.IsTree) (k : V) (v : T.neighborSet k) :
    k ∉ T.edgeSide v.val k := (isBridge_of_adj hT v.property.symm).notMem_edgeSide

/-- Pairwise disjointness of distinct neighbor branches `T.edgeSide v₁.1 k` and
`T.edgeSide v₂.1 k` around a tree vertex `k`. -/
theorem disjoint_edgeSide_neighbor_of_ne (hT : T.IsTree) {k : V} {v₁ v₂ : T.neighborSet k}
    (hne : v₁ ≠ v₂) : Disjoint (T.edgeSide v₁.val k) (T.edgeSide v₂.val k) := by
  rw [Finset.disjoint_left]; intro u hu₁ hu₂
  have hv₂_not : v₂.val ∉ T.edgeSide v₁.val k :=
    (isBridge_of_adj hT v₁.property.symm).notMem_edgeSide_of_adj v₂.property fun h ↦
      hne (Subtype.ext h.symm)
  obtain ⟨p⟩ := mem_edgeSide.mp hu₂
  suffices hwalk : ∀ {a b : V} (q : (T.deleteEdges {s(v₂.val, k)}).Walk a b),
      a ∈ T.edgeSide v₂.val k → a ∉ T.edgeSide v₁.val k → b ∉ T.edgeSide v₁.val k from
    hwalk p (T.self_mem_edgeSide v₂.val k) hv₂_not hu₁
  intro a b q; induction q with
  | nil => exact fun _ ha ↦ ha
  | @cons a c b hac _ ih =>
    intro ha ha₁; obtain ⟨hac_adj, hac_ne⟩ := deleteEdges_adj.mp hac
    have hc₂ : c ∈ T.edgeSide v₂.val k := (hac_adj.mem_edgeSide_iff hac_ne).mp ha
    have hne_vk : s(a, c) ≠ s(v₁.val, k) := fun heq ↦ by
      rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_right v₁.val k) with rfl | rfl
      exacts [notMem_edgeSide_neighbor hT k v₂ ha, notMem_edgeSide_neighbor hT k v₂ hc₂]
    exact ih hc₂ fun hc₁ ↦ ha₁ ((hac_adj.mem_edgeSide_iff hne_vk).mpr hc₁)

/-- **Star vertex partition**: every `u ≠ k` lies in `T.edgeSide v.1 k` for a unique neighbor. -/
theorem existsUnique_neighbor_mem_edgeSide (hT : T.IsTree) {k u : V} (huk : u ≠ k) :
    ∃! v : T.neighborSet k, u ∈ T.edgeSide v.val k := by
  obtain ⟨v, hkv, huv⟩ := (hT.connected k u).exists_adj_mem_edgeSide huk
  refine ⟨⟨v, hkv⟩, huv, fun w hw ↦ ?_⟩
  by_contra hne; exact Finset.disjoint_left.mp (disjoint_edgeSide_neighbor_of_ne hT hne) hw huv

/-- **Star edge partition**: `k ∉ e.1` iff `e ∈ sideEdges T v.1 k` for a unique neighbor `v`. -/
theorem mem_sideEdges_iff_existsUnique (hT : T.IsTree) (k : V) (e : T.edgeSet) :
    k ∉ e.val ↔ ∃! v : T.neighborSet k, e ∈ sideEdges T v.val k := by
  constructor
  · intro hk; let x := e.val.out.1; have hx : x ∈ e.val := Sym2.out_fst_mem e.val
    obtain ⟨v, hv, huniq⟩ := existsUnique_neighbor_mem_edgeSide hT fun h : x = k ↦ hk (h ▸ hx)
    refine ⟨v, (edge_mem_sideEdges_iff hT v.property.symm e).mpr
      ⟨fun heq ↦ hk (by rw [heq]; exact Sym2.mem_mk_right v.val k), x, hx, hv⟩,
      fun w hw ↦ huniq w (hw x hx)⟩
  · rintro ⟨v, hv, -⟩ hk; exact notMem_edgeSide_neighbor hT k v (hv k hk)

private lemma sigma_branch_ext {α : Type*} {P : α → Type*} {a₁ a₂ : α} {b₁ : P a₁} {b₂ : P a₂}
    (h : a₁ = a₂) (hb : HEq b₁ b₂) : (⟨a₁, b₁⟩ : Σ a, P a) = ⟨a₂, b₂⟩ := by cases h; cases hb; rfl

/-- Canonical star partition of `V` around `k : V`. -/
noncomputable def starVertEquiv (hT : T.IsTree) (k : V) :
    V ≃ Option (Σ v : T.neighborSet k, T.edgeSide v.val k) := by
  classical
  exact
    { toFun := fun u ↦ if huk : u = k then none else
        some ⟨(existsUnique_neighbor_mem_edgeSide hT huk).choose,
          ⟨u, (existsUnique_neighbor_mem_edgeSide hT huk).choose_spec.1⟩⟩
      invFun := fun | none => k | some ⟨_, u⟩ => u.val
      left_inv := fun u ↦ by by_cases huk : u = k <;> simp [huk]
      right_inv := fun
        | none => by simp
        | some ⟨v, ⟨u, hu⟩⟩ => by
          have huk : u ≠ k := fun heq ↦ notMem_edgeSide_neighbor hT k v (heq ▸ hu)
          have hv_eq := ((existsUnique_neighbor_mem_edgeSide hT huk).choose_spec.2 v hu).symm
          simp only [huk, ↓reduceDIte, Option.some.injEq]
          exact sigma_branch_ext hv_eq (Subtype.heq_iff_coe_eq (fun _ ↦ by rw [hv_eq]) |>.mpr rfl) }

/-- Canonical star partition of `T.edgeSet` around `k : V`. -/
noncomputable def starEdgeEquiv (hT : T.IsTree) (k : V) :
    T.edgeSet ≃ T.neighborSet k ⊕ (Σ v : T.neighborSet k, sideEdges T v.val k) := by
  classical
  exact
    { toFun := fun e ↦ if hk : k ∈ e.val then Sum.inl ⟨Sym2.Mem.other hk, by
          change T.Adj k (Sym2.Mem.other hk); rw [← mem_edgeSet,
            Sym2.other_spec hk]; exact e.property⟩
        else let v := ((mem_sideEdges_iff_existsUnique hT k e).mp hk).choose
          Sum.inr ⟨v, ⟨e, ((mem_sideEdges_iff_existsUnique hT k e).mp hk).choose_spec.1⟩⟩
      invFun := fun | Sum.inl v => ⟨s(k, v.val), v.property⟩ | Sum.inr ⟨_, e⟩ => e.val
      left_inv := fun e ↦ by
        by_cases hk : k ∈ e.val
        · simp only [hk, ↓reduceDIte]; exact Subtype.ext (Sym2.other_spec hk)
        · simp [hk]
      right_inv := fun
        | Sum.inl v => by
          have hk : k ∈ s(k, v.val) := Sym2.mem_mk_left k v.val
          simp only [hk, ↓reduceDIte, Sum.inl.injEq]; ext
          exact Sym2.congr_right.mp (Sym2.other_spec hk)
        | Sum.inr ⟨v, ⟨e, he⟩⟩ => by
          have hk : k ∉ e.val := fun hmem ↦ notMem_edgeSide_neighbor hT k v (he k hmem)
          have hv_eq := (((mem_sideEdges_iff_existsUnique hT k e).mp hk).choose_spec.2 v he).symm
          simp only [hk, ↓reduceDIte, Sum.inr.injEq]
          exact sigma_branch_ext hv_eq (Subtype.heq_iff_coe_eq (fun _ ↦ by rw [hv_eq]) |>.mpr rfl) }

@[simp, grind =] theorem starEdgeEquiv_symm_inl (hT : T.IsTree) (k : V) (v : T.neighborSet k) :
    (starEdgeEquiv hT k).symm (Sum.inl v) = ⟨s(k, v.val), v.property⟩ := rfl

@[simp, grind =] theorem starEdgeEquiv_symm_inr (hT : T.IsTree) (k : V)
    (ve : Σ v : T.neighborSet k, sideEdges T v.val k) :
    (starEdgeEquiv hT k).symm (Sum.inr ve) = ve.2.val := rfl

/-- Decomposition of `(e : T.edgeSet) → Fin (r e)` around `k : V`. -/
noncomputable def starBondEquiv (hT : T.IsTree) (r : T.edgeSet → ℕ) (k : V) :
    ((e : T.edgeSet) → Fin (r e)) ≃
      ((v : T.neighborSet k) → Fin (r ⟨s(k, v.val), v.property⟩)) ×
        ((v : T.neighborSet k) → ((e : sideEdges T v.val k) → Fin (r e.val))) where
  toFun α := (fun v ↦ α ⟨s(k, v.val), v.property⟩, fun v e ↦ α e.val)
  invFun p e := match h : starEdgeEquiv hT k e with
    | Sum.inl v =>
      Fin.cast (congrArg r (by rw [← (starEdgeEquiv hT k).symm_apply_apply e, h]; simp)) (p.1 v)
    | Sum.inr ⟨v, e'⟩ =>
      Fin.cast (congrArg r (by rw [← (starEdgeEquiv hT k).symm_apply_apply e, h]; simp)) (p.2 v e')
  left_inv α := funext fun e ↦ by
    dsimp only; split <;> rename_i h
    · rename_i v; have he : (⟨s(k, v.val), v.property⟩ : T.edgeSet) = e := by
        rw [← starEdgeEquiv_symm_inl hT k v, ← h, (starEdgeEquiv hT k).symm_apply_apply]
      exact Fin.ext (by simp [congrArg (fun x : T.edgeSet ↦ (α x).val) he])
    · rename_i v ve; have he : ve.val = e := by
        rw [← starEdgeEquiv_symm_inr hT k ⟨v, ve⟩, ← h, (starEdgeEquiv hT k).symm_apply_apply]
      exact Fin.ext (by simp [congrArg (fun x : T.edgeSet ↦ (α x).val) he])
  right_inv p := Prod.ext (funext fun v ↦ by
    have h := (starEdgeEquiv hT k).apply_symm_apply (Sum.inl v); rw [starEdgeEquiv_symm_inl] at h
    refine Fin.ext ?_; dsimp only; split <;> rename_i h' <;> rw [h] at h' <;> cases h'; rfl)
    (funext fun v ↦ funext fun e ↦ by
      have h := (starEdgeEquiv hT k).apply_symm_apply (Sum.inr ⟨v, e⟩)
      rw [starEdgeEquiv_symm_inr] at h
      refine Fin.ext ?_; dsimp only; split <;> rename_i h' <;> rw [h] at h' <;> cases h'; rfl)

@[simp, grind =] theorem starBondEquiv_apply_fst (hT : T.IsTree) (r : T.edgeSet → ℕ) (k : V)
    (α : (e : T.edgeSet) → Fin (r e)) (v : T.neighborSet k) :
    (starBondEquiv hT r k α).1 v = α ⟨s(k, v.val), v.property⟩ := rfl

@[simp, grind =] theorem starBondEquiv_apply_snd (hT : T.IsTree) (r : T.edgeSet → ℕ) (k : V)
    (α : (e : T.edgeSet) → Fin (r e)) (v : T.neighborSet k) (e : sideEdges T v.val k) :
    (starBondEquiv hT r k α).2 v e = α e.val := rfl

/-- Restricts `x : (u : Vext) → Y u` to `sideExt T Vext v k`. -/
def restrictSide {Vext : Finset V} {Y : Vext → Type*} (v k : V) (x : (u : Vext) → Y u) :
    (u : sideExt T Vext v k) → Y u.val := fun u ↦ x u.val

theorem restrictSide_def {Vext : Finset V} {Y : Vext → Type*} (v k : V) (x : (u : Vext) → Y u) :
    restrictSide (T := T) (Vext := Vext) v k x = fun (u : sideExt T Vext v k) ↦ x u.val := rfl

@[simp, grind =] theorem restrictSide_apply {Vext : Finset V} {Y : Vext → Type*} (v k : V)
    (x : (u : Vext) → Y u) (u : sideExt T Vext v k) :
    restrictSide (T := T) (Vext := Vext) v k x u = x u.val := rfl

/-- Splices left-side and right-side tuples across `hvk : T.Adj v k` into a `Vext`-tuple. -/
noncomputable def spliceSide (hT : T.IsTree) {Vext : Finset V} {Y : Vext → Type*} {v k : V}
    (hvk : T.Adj v k) (xL : (u : sideExt T Vext v k) → Y u.val)
    (xR : (u : sideExt T Vext k v) → Y u.val) : (u : Vext) → Y u := by
  classical
  exact fun u ↦ if hu : u.val ∈ T.edgeSide v k then xL ⟨u, hu⟩
    else xR ⟨u, (mem_edgeSide_swap_iff_notMem hT hvk).mpr hu⟩

@[simp, grind =] theorem spliceSide_of_mem (hT : T.IsTree) {Vext : Finset V} {Y : Vext → Type*}
    {v k : V} (hvk : T.Adj v k) (xL : (u : sideExt T Vext v k) → Y u.val)
    (xR : (u : sideExt T Vext k v) → Y u.val) {u : Vext} (hu : u.val ∈ T.edgeSide v k) :
    spliceSide hT hvk xL xR u = xL ⟨u, hu⟩ := by
  classical
  exact dite_eq_left hu

@[simp, grind =] theorem spliceSide_of_notMem (hT : T.IsTree) {Vext : Finset V} {Y : Vext → Type*}
    {v k : V} (hvk : T.Adj v k) (xL : (u : sideExt T Vext v k) → Y u.val)
    (xR : (u : sideExt T Vext k v) → Y u.val) {u : Vext} (hu : u.val ∉ T.edgeSide v k) :
    spliceSide hT hvk xL xR u = xR ⟨u, (mem_edgeSide_swap_iff_notMem hT hvk).mpr hu⟩ := by
  classical
  exact dite_eq_right hu

@[simp, grind =] theorem restrictSide_spliceSide_left (hT : T.IsTree) {Vext : Finset V}
    {Y : Vext → Type*} {v k : V} (hvk : T.Adj v k)
    (xL : (u : sideExt T Vext v k) → Y u.val) (xR : (u : sideExt T Vext k v) → Y u.val) :
    restrictSide (T := T) (Vext := Vext) v k (spliceSide hT hvk xL xR) = xL :=
  funext fun ⟨_, hu⟩ ↦ spliceSide_of_mem hT hvk xL xR hu

@[simp, grind =] theorem restrictSide_spliceSide_right (hT : T.IsTree) {Vext : Finset V}
    {Y : Vext → Type*} {v k : V} (hvk : T.Adj v k)
    (xL : (u : sideExt T Vext v k) → Y u.val) (xR : (u : sideExt T Vext k v) → Y u.val) :
    restrictSide (T := T) (Vext := Vext) k v (spliceSide hT hvk xL xR) = xR :=
  funext fun ⟨_, hu⟩ ↦ by simp [(mem_edgeSide_swap_iff_notMem hT hvk).mp hu]

/-- Equivalence splitting `(u : Vext) → Y u` across `hvk : T.Adj v k`. -/
noncomputable def cutPiEquiv (hT : T.IsTree) (Vext : Finset V) (Y : Vext → Type*) {v k : V}
    (hvk : T.Adj v k) :
    ((u : Vext) → Y u) ≃
      ((u : sideExt T Vext v k) → Y u.val) × ((u : sideExt T Vext k v) → Y u.val) where
  toFun x := (restrictSide (T := T) (Vext := Vext) v k x,
    restrictSide (T := T) (Vext := Vext) k v x)
  invFun p := spliceSide hT hvk p.1 p.2
  left_inv x := funext fun u ↦ by
    classical
    by_cases hu : u.val ∈ T.edgeSide v k <;> simp [hu]
  right_inv p := Prod.ext (restrictSide_spliceSide_left hT hvk p.1 p.2)
    (restrictSide_spliceSide_right hT hvk p.1 p.2)

private lemma xsub_choose_eq {Vext : Finset V} {Y : Vext → Type*} {k : V}
    (xsub : (v : T.neighborSet k) → ((u : sideExt T Vext v.val k) → Y u.val))
    {v w : T.neighborSet k} (h : w = v) (u : sideExt T Vext v.val k)
    (hu : u.val ∈ sideExt T Vext w.val k) : xsub w ⟨u.val, hu⟩ = xsub v u := by cases h; rfl

/-- Splices an external center value `xk : Y k` and neighbor branch values into a `Vext`-tuple. -/
noncomputable def spliceStarExt (hT : T.IsTree) {Vext : Finset V} {Y : Vext → Type*} (k : Vext)
    (xk : Y k) (xsub : (v : T.neighborSet k.val) → ((u : sideExt T Vext v.val k.val) → Y u.val)) :
    (u : Vext) → Y u := by
  classical
  exact fun u ↦ if huk : u = k then huk ▸ xk else
    let hne : u.val ≠ k.val := fun heq ↦ huk (Subtype.ext heq)
    xsub (existsUnique_neighbor_mem_edgeSide hT hne).choose
      ⟨u, (existsUnique_neighbor_mem_edgeSide hT hne).choose_spec.1⟩

@[simp, grind =] theorem spliceStarExt_self (hT : T.IsTree) {Vext : Finset V} {Y : Vext → Type*}
    (k : Vext) (xk : Y k)
    (xsub : (v : T.neighborSet k.val) → ((u : sideExt T Vext v.val k.val) → Y u.val)) :
    spliceStarExt hT k xk xsub k = xk := by
  classical
  dsimp only [spliceStarExt]; exact dite_eq_left rfl

@[simp, grind =] theorem spliceStarExt_mem (hT : T.IsTree) {Vext : Finset V} {Y : Vext → Type*}
    (k : Vext) (xk : Y k)
    (xsub : (v : T.neighborSet k.val) → ((u : sideExt T Vext v.val k.val) → Y u.val))
    (v : T.neighborSet k.val) (u : sideExt T Vext v.val k.val) :
    spliceStarExt hT k xk xsub u.val = xsub v u := by
  classical
  have hne : u.val.val ≠ k.val := fun heq ↦ by
    have hu' : u.val.val ∈ T.edgeSide v.val k.val := u.property; rw [heq] at hu'
    exact notMem_edgeSide_neighbor hT k.val v hu'
  dsimp only [spliceStarExt]; rw [dite_eq_right fun heq ↦ hne (congrArg Subtype.val heq)]
  exact xsub_choose_eq xsub
    ((existsUnique_neighbor_mem_edgeSide hT hne).choose_spec.2 v u.property).symm
    u _

@[simp, grind =] theorem restrictSide_spliceStarExt (hT : T.IsTree) {Vext : Finset V}
    {Y : Vext → Type*} (k : Vext) (xk : Y k)
    (xsub : (v : T.neighborSet k.val) → ((u : sideExt T Vext v.val k.val) → Y u.val))
    (v : T.neighborSet k.val) :
    restrictSide (T := T) (Vext := Vext) v.val k.val (spliceStarExt hT k xk xsub) = xsub v :=
  funext fun u ↦ spliceStarExt_mem hT k xk xsub v u

/-- Splices neighbor branch values around an internal vertex `k ∉ Vext` into a `Vext`-tuple. -/
noncomputable def spliceStarInt (hT : T.IsTree) {Vext : Finset V} {Y : Vext → Type*}
    (k : {w : V // w ∉ Vext})
    (xsub : (v : T.neighborSet k.val) → ((u : sideExt T Vext v.val k.val) → Y u.val)) :
    (u : Vext) → Y u := fun u ↦
  have hne : u.val ≠ k.val := fun heq ↦ k.property (heq ▸ u.property)
  xsub (existsUnique_neighbor_mem_edgeSide hT hne).choose
    ⟨u, (existsUnique_neighbor_mem_edgeSide hT hne).choose_spec.1⟩

@[simp, grind =] theorem spliceStarInt_mem (hT : T.IsTree) {Vext : Finset V} {Y : Vext → Type*}
    (k : {w : V // w ∉ Vext})
    (xsub : (v : T.neighborSet k.val) → ((u : sideExt T Vext v.val k.val) → Y u.val))
    (v : T.neighborSet k.val) (u : sideExt T Vext v.val k.val) :
    spliceStarInt hT k xsub u.val = xsub v u := by
  have hne : u.val.val ≠ k.val := fun heq ↦ by
    have hu' : u.val.val ∈ T.edgeSide v.val k.val := u.property; rw [heq] at hu'
    exact notMem_edgeSide_neighbor hT k.val v hu'
  exact xsub_choose_eq xsub
    ((existsUnique_neighbor_mem_edgeSide hT hne).choose_spec.2 v u.property).symm
    u _

@[simp, grind =] theorem restrictSide_spliceStarInt (hT : T.IsTree) {Vext : Finset V}
    {Y : Vext → Type*} (k : {w : V // w ∉ Vext})
    (xsub : (v : T.neighborSet k.val) → ((u : sideExt T Vext v.val k.val) → Y u.val))
    (v : T.neighborSet k.val) :
    restrictSide (T := T) (Vext := Vext) v.val k.val (spliceStarInt hT k xsub) = xsub v :=
  funext fun u ↦ spliceStarInt_mem hT k xsub v u

/-- Star decomposition equivalence for `(u : Vext) → Y u` around any vertex `k : V`. -/
noncomputable def starPiEquiv [DecidableEq V] (hT : T.IsTree) (Vext : Finset V) (Y : Vext → Type*)
    (k : V) :
    ((u : Vext) → Y u) ≃
      (if hk : k ∈ Vext then Y ⟨k, hk⟩ else PUnit) ×
        ((v : T.neighborSet k) → ((u : sideExt T Vext v.val k) → Y u.val)) where
  toFun x := (if hk : k ∈ Vext then cast (dite_eq_left hk).symm (x ⟨k, hk⟩)
      else cast (dite_eq_right hk).symm PUnit.unit,
    fun v ↦ restrictSide (T := T) (Vext := Vext) v.val k x)
  invFun p := if hk : k ∈ Vext then
    spliceStarExt hT ⟨k, hk⟩ (cast (dite_eq_left hk) p.1) p.2 else spliceStarInt hT ⟨k, hk⟩ p.2
  left_inv x := funext fun u ↦ by
    by_cases hk : k ∈ Vext
    · simp only [hk, ↓reduceDIte]
      by_cases huk : u = ⟨k, hk⟩
      · subst huk; rw [spliceStarExt_self]; simp
      · obtain ⟨v, hv, -⟩ := existsUnique_neighbor_mem_edgeSide hT fun h ↦ huk (Subtype.ext h)
        exact spliceStarExt_mem hT ⟨k, hk⟩ _ _ v ⟨u, hv⟩
    · simp only [hk, ↓reduceDIte]
      obtain ⟨v, hv, -⟩ :=
        existsUnique_neighbor_mem_edgeSide hT fun h : u.val = k ↦ hk (h ▸ u.property)
      exact spliceStarInt_mem hT ⟨k, hk⟩ _ v ⟨u, hv⟩
  right_inv p := by
    rcases p with ⟨a, b⟩; by_cases hk : k ∈ Vext
    · simp only [hk, ↓reduceDIte]; refine Prod.ext ?_ (funext fun v ↦ ?_)
      · rw [spliceStarExt_self]; exact eq_of_heq (by simp)
      · exact restrictSide_spliceStarExt hT ⟨k, hk⟩ _ _ v
    · simp only [hk, ↓reduceDIte]; refine Prod.ext ?_ (funext fun v ↦ ?_)
      · have ha : a = cast (dite_eq_right hk).symm (cast (dite_eq_right hk) a) := by simp
        change cast (dite_eq_right hk).symm PUnit.unit = a; rw [ha]
      · exact restrictSide_spliceStarInt hT ⟨k, hk⟩ _ v
end TreePartitions

/-! ### 2. Tree Tensor Networks (`TreeTensor`) and Functional Tree Tensor Networks (`evalFun`) -/

/-- A tree tensor network (TTN) over `T : SimpleGraph V` with external physical vertices `Vext`,
mode dimensions `n : Vext → ℕ`, bond dimensions `r : T.edgeSet → ℕ`, and scalar entries in `R`. -/
@[ext]
structure TreeTensor {V : Type*} (T : SimpleGraph V) (Vext : Finset V) (n : Vext → ℕ)
    (r : T.edgeSet → ℕ) (R : Type*) where
  /-- Tensor core at an external node `k ∈ Vext`, carrying one physical mode `Fin (n k)` and
  one virtual bond mode per incident edge. -/
  extCore : (k : Vext) → Fin (n k) → ((v : T.neighborSet k.val) →
    Fin (r ⟨s(k.val, v.val), v.property⟩)) → R
  /-- Tensor core at an internal node `k ∉ Vext`, carrying only virtual bond modes along incident
  edges. -/
  intCore : (k : {v : V // v ∉ Vext}) → ((v : T.neighborSet k.val) →
    Fin (r ⟨s(k.val, v.val), v.property⟩)) → R

section TreeTensorEval

/-- Restricts a global bond assignment `α : (e : T.edgeSet) → Fin (r e)` to vertex `k : V`. -/
def restrictBond {V : Type*} {T : SimpleGraph V} {r : T.edgeSet → ℕ}
    (α : (e : T.edgeSet) → Fin (r e)) (k : V) :
    (v : T.neighborSet k) → Fin (r ⟨s(k, v.val), v.property⟩) := fun v ↦ α ⟨s(k, v.val), v.property⟩

@[simp, grind =] theorem restrictBond_apply {V : Type*} {T : SimpleGraph V} {r : T.edgeSet → ℕ}
    (α : (e : T.edgeSet) → Fin (r e)) (k : V) (v : T.neighborSet k) :
    restrictBond α k v = α ⟨s(k, v.val), v.property⟩ := rfl

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
variable {Vext : Finset V} {n : Vext → ℕ} {r : T.edgeSet → ℕ} {R : Type*}

section CommSemiring
variable [CommSemiring R]

/-- Full discrete contraction `G.eval i` of `G` at `i : (k : Vext) → Fin (n k)`. -/
def TreeTensor.eval (G : TreeTensor T Vext n r R) (i : (k : Vext) → Fin (n k)) : R :=
  ∑ α : (e : T.edgeSet) → Fin (r e),
    (∏ k : Vext, G.extCore k (i k) (restrictBond α k.val)) *
    (∏ k : {w : V // w ∉ Vext}, G.intCore k (restrictBond α k.val))

theorem TreeTensor.eval_def (G : TreeTensor T Vext n r R) (i : (k : Vext) → Fin (n k)) :
    G.eval i = ∑ α : (e : T.edgeSet) → Fin (r e),
      (∏ k : Vext, G.extCore k (i k) (restrictBond α k.val)) *
      (∏ k : {w : V // w ∉ Vext}, G.intCore k (restrictBond α k.val)) := rfl

/-- Functional tree tensor network (FTN) evaluation `G.evalFun ψ x`. -/
def TreeTensor.evalFun {X : Vext → Type*} (G : TreeTensor T Vext n r R)
    (ψ : (k : Vext) → Fin (n k) → X k → R) (x : (k : Vext) → X k) : R :=
  ∑ α : (e : T.edgeSet) → Fin (r e),
    (∏ k : Vext, ∑ i_k : Fin (n k), G.extCore k i_k (restrictBond α k.val) * ψ k i_k (x k)) *
    (∏ k : {w : V // w ∉ Vext}, G.intCore k (restrictBond α k.val))

theorem TreeTensor.evalFun_def {X : Vext → Type*} (G : TreeTensor T Vext n r R)
    (ψ : (k : Vext) → Fin (n k) → X k → R) (x : (k : Vext) → X k) :
    G.evalFun ψ x = ∑ α : (e : T.edgeSet) → Fin (r e),
      (∏ k : Vext, ∑ i_k : Fin (n k), G.extCore k i_k (restrictBond α k.val) * ψ k i_k (x k)) *
      (∏ k : {w : V // w ∉ Vext}, G.intCore k (restrictBond α k.val)) := rfl

/-- **Cartesian expansion bridge**: `G.evalFun ψ x` equals the multivariate basis expansion. -/
theorem TreeTensor.evalFun_eq_sum_eval_mul_prod {X : Vext → Type*} (G : TreeTensor T Vext n r R)
    (ψ : (k : Vext) → Fin (n k) → X k → R) (x : (k : Vext) → X k) :
    G.evalFun ψ x = ∑ i : (k : Vext) → Fin (n k), G.eval i * ∏ k : Vext, ψ k (i k) (x k) := by
  rw [TreeTensor.evalFun_def]
  simp_rw [Fintype.prod_sum, Finset.prod_mul_distrib, Finset.sum_mul, TreeTensor.eval_def,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring

/-- Discrete weighted inner-product contraction for orthonormal univariate basis families `ψ k`. -/
theorem TreeTensor.sum_prod_mul_evalFun_mul_evalFun {X : Vext → Type*} {q : Vext → ℕ}
    {r' : T.edgeSet → ℕ} (G : TreeTensor T Vext n r R) (H : TreeTensor T Vext n r' R)
    (ψ : (k : Vext) → Fin (n k) → X k → R) (pts : (k : Vext) → Fin (q k) → X k)
    (w : (k : Vext) → Fin (q k) → R)
    (horth : ∀ (k : Vext) (a b : Fin (n k)),
      ∑ m : Fin (q k), w k m * ψ k a (pts k m) * ψ k b (pts k m) = if a = b then 1 else 0) :
    ∑ idx : (k : Vext) → Fin (q k),
        (∏ k : Vext, w k (idx k)) *
          (G.evalFun ψ (fun k ↦ pts k (idx k)) * H.evalFun ψ (fun k ↦ pts k (idx k))) =
      ∑ i : (k : Vext) → Fin (n k), G.eval i * H.eval i := by
  simp_rw [TreeTensor.evalFun_eq_sum_eval_mul_prod]
  have hswap : ∀ idx : (k : Vext) → Fin (q k),
      (∏ k : Vext, w k (idx k)) *
        ((∑ i, G.eval i * ∏ k, ψ k (i k) (pts k (idx k))) *
          (∑ j, H.eval j * ∏ k, ψ k (j k) (pts k (idx k)))) =
      ∑ i, ∑ j, (G.eval i * H.eval j) *
        ∏ k : Vext, w k (idx k) * ψ k (i k) (pts k (idx k)) * ψ k (j k) (pts k (idx k)) := by
    intro idx; rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc (∏ k, w k (idx k)) * ((G.eval i * ∏ k, ψ k (i k) (pts k (idx k))) *
          (H.eval j * ∏ k, ψ k (j k) (pts k (idx k))))
        = (G.eval i * H.eval j) * ((∏ k, w k (idx k)) * (∏ k, ψ k (i k) (pts k (idx k))) *
            (∏ k, ψ k (j k) (pts k (idx k)))) := by ring
      _ = (G.eval i * H.eval j) *
            ∏ k, w k (idx k) * ψ k (i k) (pts k (idx k)) * ψ k (j k) (pts k (idx k)) := by
          simp_rw [← Finset.prod_mul_distrib]
  simp_rw [hswap]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  have hprod : ∀ j : (k : Vext) → Fin (n k),
      (∑ idx : (k : Vext) → Fin (q k),
        ∏ k : Vext, w k (idx k) * ψ k (i k) (pts k (idx k)) * ψ k (j k) (pts k (idx k))) =
      ∏ k : Vext, if i k = j k then (1 : R) else 0 := fun j ↦ by
    rw [← Fintype.prod_sum (fun k m ↦ w k m * ψ k (i k) (pts k m) * ψ k (j k) (pts k m))]
    exact Finset.prod_congr rfl fun k _ ↦ horth k (i k) (j k)
  simp_rw [hprod]; rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne; obtain ⟨k, hk⟩ := Function.ne_iff.mp (Ne.symm hne)
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk]), mul_zero]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))
end CommSemiring

/-- **Orthonormal $L^2$ expectation contraction** over product measure `Measure.pi μ`. -/
theorem TreeTensor.integral_evalFun_mul_evalFun {X : Vext → Type*} [∀ k, MeasurableSpace (X k)]
    (μ : (k : Vext) → MeasureTheory.Measure (X k)) [∀ k, MeasureTheory.SigmaFinite (μ k)]
    {r' : T.edgeSet → ℕ} (G : TreeTensor T Vext n r ℝ) (H : TreeTensor T Vext n r' ℝ)
    (ψ : (k : Vext) → Fin (n k) → X k → ℝ)
    (hint : ∀ (k : Vext) (a b : Fin (n k)),
      MeasureTheory.Integrable (fun y ↦ ψ k a y * ψ k b y) (μ k))
    (horth : ∀ (k : Vext) (a b : Fin (n k)),
      ∫ y, ψ k a y * ψ k b y ∂(μ k) = if a = b then 1 else 0) :
    ∫ x, G.evalFun ψ x * H.evalFun ψ x ∂(MeasureTheory.Measure.pi μ) =
      ∑ i : (k : Vext) → Fin (n k), G.eval i * H.eval i := by
  have hint_prod : ∀ (i j : (k : Vext) → Fin (n k)), MeasureTheory.Integrable
      (fun x ↦ (G.eval i * H.eval j) * ∏ k : Vext, (ψ k (i k) (x k) * ψ k (j k) (x k)))
      (MeasureTheory.Measure.pi μ) := fun i j ↦
    (MeasureTheory.Integrable.fintype_prod_dep fun k ↦ hint k (i k) (j k)).const_mul _
  have hexp : (fun x ↦ G.evalFun ψ x * H.evalFun ψ x) = fun x ↦
      ∑ i : (k : Vext) → Fin (n k), ∑ j : (k : Vext) → Fin (n k),
        (G.eval i * H.eval j) * ∏ k : Vext, (ψ k (i k) (x k) * ψ k (j k) (x k)) := by
    ext x; rw [TreeTensor.evalFun_eq_sum_eval_mul_prod, TreeTensor.evalFun_eq_sum_eval_mul_prod,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  rw [hexp, MeasureTheory.integral_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦ hint_prod i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hint_prod i j]
  have hpi : ∀ j : (k : Vext) → Fin (n k),
      (∫ x, (G.eval i * H.eval j) * ∏ k : Vext, (ψ k (i k) (x k) * ψ k (j k) (x k))
        ∂(MeasureTheory.Measure.pi μ)) =
      (G.eval i * H.eval j) * ∏ k : Vext, if i k = j k then 1 else 0 := fun j ↦ by
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_fintype_prod_eq_prod (μ := μ)
        (fun k y ↦ ψ k (i k) y * ψ k (j k) y)]
    congr 1; exact Finset.prod_congr rfl fun k _ ↦ horth k (i k) (j k)
  simp_rw [hpi]; rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne; obtain ⟨k, hk⟩ := Function.ne_iff.mp (Ne.symm hne)
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk]), mul_zero]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- `MemLp 2` corollary of `TreeTensor.integral_evalFun_mul_evalFun`. -/
theorem TreeTensor.integral_evalFun_mul_evalFun_of_memLp {X : Vext → Type*}
    [∀ k, MeasurableSpace (X k)] (μ : (k : Vext) → MeasureTheory.Measure (X k))
    [∀ k, MeasureTheory.SigmaFinite (μ k)] {r' : T.edgeSet → ℕ}
    (G : TreeTensor T Vext n r ℝ) (H : TreeTensor T Vext n r' ℝ)
    (ψ : (k : Vext) → Fin (n k) → X k → ℝ)
    (hmem : ∀ (k : Vext) (a : Fin (n k)), MeasureTheory.MemLp (ψ k a) 2 (μ k))
    (horth : ∀ (k : Vext) (a b : Fin (n k)),
      ∫ y, ψ k a y * ψ k b y ∂(μ k) = if a = b then 1 else 0) :
    ∫ x, G.evalFun ψ x * H.evalFun ψ x ∂(MeasureTheory.Measure.pi μ) =
      ∑ i : (k : Vext) → Fin (n k), G.eval i * H.eval i :=
  G.integral_evalFun_mul_evalFun μ H ψ
    (fun k a b ↦ MeasureTheory.MemLp.integrable_mul (p := 2) (q := 2) (hmem k a) (hmem k b)) horth
end TreeTensorEval

/-!
### 3. Subtree contractions `D_{v → k}`, edge-cut factorization, and core-determining equations
-/

section SubtreeContractions
variable {V : Type*} [Fintype V] {T : SimpleGraph V}
variable {Vext : Finset V} {n : Vext → ℕ} {r : T.edgeSet → ℕ} {R : Type*}

/-- Every edge incident to `w ∈ T.edgeSide v k` other than `s(v, k)` lies in `sideEdges T v k`. -/
lemma mem_sideEdges_of_adj_ne {v k w u : V} (hw : w ∈ T.edgeSide v k)
    (hwu : T.Adj w u) (hne : s(w, u) ≠ s(v, k)) :
    (⟨s(w, u), hwu⟩ : T.edgeSet) ∈ sideEdges T v k := fun x hx ↦ by
  have hu : u ∈ T.edgeSide v k := (hwu.mem_edgeSide_iff hne).mp hw
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  exacts [hw, hu]

/-- Local bond index at `w ∈ T.edgeSide v k` from cut bond `α_e` and subtree bonds `α_sub`. -/
noncomputable def restrictSubtreeBond {v k : V} (hvk : T.Adj v k) (α_e : Fin (r ⟨s(v, k), hvk⟩))
    (α_sub : (e : sideEdges T v k) → Fin (r e.val)) {w : V} (hw : w ∈ T.edgeSide v k)
    (u : T.neighborSet w) : Fin (r ⟨s(w, u.val), u.property⟩) := by
  classical
  exact if h : s(w, u.val) = s(v, k) then Fin.cast (congrArg r (Subtype.ext h.symm)) α_e
  else α_sub ⟨⟨s(w, u.val), u.property⟩, mem_sideEdges_of_adj_ne hw u.property h⟩

/-- Evaluation of `TreeTensorNetwork.restrictSubtreeBond` on the cut edge `s(v, k)` itself. -/
theorem restrictSubtreeBond_of_eq {v k : V} (hvk : T.Adj v k) (α_e : Fin (r ⟨s(v, k), hvk⟩))
    (α_sub : (e : sideEdges T v k) → Fin (r e.val)) {w : V} (hw : w ∈ T.edgeSide v k)
    (u : T.neighborSet w) (h : s(w, u.val) = s(v, k)) :
    restrictSubtreeBond hvk α_e α_sub hw u = Fin.cast (congrArg r (Subtype.ext h.symm)) α_e := by
  classical
  dsimp only [restrictSubtreeBond]; exact dite_eq_left h

/-- Evaluation of `TreeTensorNetwork.restrictSubtreeBond` on any branch edge `s(w, u.1) ≠ s(v, k)`.
-/
theorem restrictSubtreeBond_of_ne {v k : V} (hvk : T.Adj v k) (α_e : Fin (r ⟨s(v, k), hvk⟩))
    (α_sub : (e : sideEdges T v k) → Fin (r e.val)) {w : V} (hw : w ∈ T.edgeSide v k)
    (u : T.neighborSet w) (h : s(w, u.val) ≠ s(v, k)) :
    restrictSubtreeBond hvk α_e α_sub hw u =
      α_sub ⟨⟨s(w, u.val), u.property⟩, mem_sideEdges_of_adj_ne hw u.property h⟩ := by
  classical
  dsimp only [restrictSubtreeBond]; exact dite_eq_right h

private lemma restrictSubtreeBond_eq_restrictBond {v k : V} (hvk : T.Adj v k)
    (α : (e : T.edgeSet) → Fin (r e)) {w : V} (hw : w ∈ T.edgeSide v k) :
    restrictSubtreeBond hvk (α ⟨s(v, k), hvk⟩) (fun e ↦ α e.val) hw = restrictBond α w := by
  classical
  funext u; dsimp only [restrictSubtreeBond, restrictBond_apply]; split_ifs with h
  · have he : (⟨s(v, k), hvk⟩ : T.edgeSet) = ⟨s(w, u.val), u.property⟩ := Subtype.ext h.symm
    exact Fin.ext (by simp [congrArg (fun x : T.edgeSet ↦ (α x).val) he])
  · rfl

private lemma starBond_eval_eq (hT : T.IsTree) (k : V)
    (α_k : (v : T.neighborSet k) → Fin (r ⟨s(k, v.val), v.property⟩))
    (α_sub : (v : T.neighborSet k) → ((e : sideEdges T v.val k) → Fin (r e.val))) :
    let α := (starBondEquiv hT r k).symm (α_k, α_sub)
    restrictBond α k = α_k ∧ ∀ v : T.neighborSet k,
      α ⟨s(v.val, k), ((T.mem_neighborSet k v.val).mp v.property).symm⟩ =
        adjEdgeCast r v.property (α_k v) ∧
      (fun e : sideEdges T v.val k ↦ α e.val) = α_sub v := by
  intro α; have h := (starBondEquiv hT r k).apply_symm_apply (α_k, α_sub)
  have h1 : restrictBond α k = α_k := congrArg Prod.fst h
  refine ⟨h1, fun v ↦ ⟨?_, congr_fun (congrArg Prod.snd h) v⟩⟩
  have he : (⟨s(k, v.val), v.property⟩ : T.edgeSet) =
      ⟨s(v.val, k), ((T.mem_neighborSet k v.val).mp v.property).symm⟩ := Subtype.ext Sym2.eq_swap
  exact Fin.ext (by rw [← congr_fun h1 v]; exact congrArg (fun x : T.edgeSet ↦ (α x).val) he.symm)

/-- Product factorization over `{w : V // P w}` across neighbor branches when `¬ P k`. -/
lemma prod_branch_of_notMem [DecidableEq V] [DecidableRel T.Adj] (hT : T.IsTree) (P : V → Prop)
    [Fintype {w : V // P w}] {k : V} (hk : ¬ P k) {M : Type*} [CommMonoid M]
    (f : ∀ v : T.neighborSet k, {u : {w : V // P w} // u.val ∈ T.edgeSide v.val k} → M)
    (g : {w : V // P w} → M)
    (hfg : ∀ (v : T.neighborSet k) (u : {u : {w : V // P w} // u.val ∈ T.edgeSide v.val k}),
      g u.val = f v u) :
    (∏ u : {w : V // P w}, g u) =
      ∏ v : T.neighborSet k, ∏ u : {u : {w : V // P w} // u.val ∈ T.edgeSide v.val k}, f v u := by
  classical
  let e : {w : V // P w} ≃ Σ v : T.neighborSet k,
    {u : {w : V // P w} // u.val ∈ T.edgeSide v.val k} :=
    { toFun := fun u ↦
        have hne : u.val ≠ k := fun heq ↦ hk (heq ▸ u.property)
        ⟨(existsUnique_neighbor_mem_edgeSide hT hne).choose,
          ⟨u, (existsUnique_neighbor_mem_edgeSide hT hne).choose_spec.1⟩⟩
      invFun := fun p ↦ p.2.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨v, ⟨u, hu⟩⟩ ↦ by
        have hne : u.val ≠ k := fun heq ↦ notMem_edgeSide_neighbor hT k v (heq ▸ hu)
        have hv_eq := ((existsUnique_neighbor_mem_edgeSide hT hne).choose_spec.2 v hu).symm
        exact sigma_branch_ext hv_eq (Subtype.heq_iff_coe_eq (fun _ ↦ by rw [hv_eq]) |>.mpr rfl) }
  rw [Fintype.prod_equiv e g (fun p ↦ f p.1 p.2) fun u ↦ hfg (e u).1 (e u).2, Fintype.prod_sigma]

/-- Product factorization over `{w : V // P w}` separating `k` from its neighbor branches. -/
lemma prod_star_of_mem [DecidableEq V] [DecidableRel T.Adj] (hT : T.IsTree) (P : V → Prop)
    [Fintype {w : V // P w}] (k : {w : V // P w}) {M : Type*} [CommMonoid M]
    (f : ∀ v : T.neighborSet k.val, {u : {w : V // P w} // u.val ∈ T.edgeSide v.val k.val} → M)
    (g : {w : V // P w} → M)
    (hfg : ∀ (v : T.neighborSet k.val) (u : {u : {w : V // P w} // u.val ∈ T.edgeSide v.val k.val}),
      g u.val = f v u) :
    (∏ u : {w : V // P w}, g u) =
      g k * ∏ v : T.neighborSet k.val,
        ∏ u : {u : {w : V // P w} // u.val ∈ T.edgeSide v.val k.val}, f v u := by
  classical
  let e : {w : V // P w} ≃
      Unit ⊕ (Σ v : T.neighborSet k.val, {u : {w : V // P w} // u.val ∈ T.edgeSide v.val k.val}) :=
    { toFun := fun u ↦ if huk : u = k then Sum.inl () else
        have hne : u.val ≠ k.val := fun heq ↦ huk (Subtype.ext heq)
        Sum.inr ⟨(existsUnique_neighbor_mem_edgeSide hT hne).choose,
          ⟨u, (existsUnique_neighbor_mem_edgeSide hT hne).choose_spec.1⟩⟩
      invFun := fun | Sum.inl () => k | Sum.inr p => p.2.val
      left_inv := fun u ↦ by by_cases huk : u = k <;> simp [huk]
      right_inv := fun
        | Sum.inl () => by simp
        | Sum.inr ⟨v, ⟨u, hu⟩⟩ => by
          have huk : u ≠ k := fun heq ↦ notMem_edgeSide_neighbor hT k.val v (heq ▸ hu)
          have hne : u.val ≠ k.val := fun heq ↦ huk (Subtype.ext heq)
          have hv_eq := ((existsUnique_neighbor_mem_edgeSide hT hne).choose_spec.2 v hu).symm
          simp only [huk, ↓reduceDIte, Sum.inr.injEq]
          exact sigma_branch_ext hv_eq (Subtype.heq_iff_coe_eq (fun _ ↦ by rw [hv_eq]) |>.mpr rfl) }
  rw [Fintype.prod_equiv e g (Sum.elim (fun _ ↦ g k) (fun p ↦ f p.1 p.2)) fun u ↦ by
    rcases h : e u with ⟨⟩ | ⟨v, u'⟩
    · have huk : u = k := by rw [← e.symm_apply_apply u, h]; rfl
      subst huk; rfl
    · have hu' : u'.val = u := by rw [← e.symm_apply_apply u, h]; rfl
      rw [← hu']; exact hfg v u',
    Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_sigma]
  exact congr_arg (g k * ·) (Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ rfl)

section CommSemiring
variable [DecidableEq V] [CommSemiring R]

/-- Branch contraction `D_{v → k}` contracting all cores on `T.edgeSide v k` over
`sideEdges T v k`. -/
noncomputable def TreeTensor.subtreeEval (G : TreeTensor T Vext n r R) (v k : V)
    (hvk : T.Adj v k) (α_e : Fin (r ⟨s(v, k), hvk⟩))
    (i_sub : (u : sideExt T Vext v k) → Fin (n u.val)) : R :=
  ∑ α_sub : (e : sideEdges T v k) → Fin (r e.val),
    (∏ u : sideExt T Vext v k,
      G.extCore u.val (i_sub u) (restrictSubtreeBond hvk α_e α_sub u.property)) *
    (∏ u : sideInt T Vext v k, G.intCore u.val (restrictSubtreeBond hvk α_e α_sub u.property))

theorem TreeTensor.subtreeEval_def (G : TreeTensor T Vext n r R) (v k : V)
    (hvk : T.Adj v k) (α_e : Fin (r ⟨s(v, k), hvk⟩))
    (i_sub : (u : sideExt T Vext v k) → Fin (n u.val)) :
    G.subtreeEval v k hvk α_e i_sub =
      ∑ α_sub : (e : sideEdges T v k) → Fin (r e.val),
        (∏ u : sideExt T Vext v k,
          G.extCore u.val (i_sub u) (restrictSubtreeBond hvk α_e α_sub u.property)) *
        (∏ u : sideInt T Vext v k,
          G.intCore u.val (restrictSubtreeBond hvk α_e α_sub u.property)) :=
          rfl

variable [DecidableRel T.Adj]

private noncomputable def edgeCutBondEquiv (hT : T.IsTree) {v k : V} (hvk : T.Adj v k) :
    ((e : T.edgeSet) → Fin (r e)) ≃
      Fin (r ⟨s(v, k), hvk⟩) ×
        (((e : sideEdges T v k) → Fin (r e.val)) × ((e : sideEdges T k v) → Fin (r e.val))) where
  toFun α := (α ⟨s(v, k), hvk⟩, fun e ↦ α e.val, fun e ↦ α e.val)
  invFun p e := match h : edgeCutEquiv hT hvk e with
    | none =>
      Fin.cast (congrArg r (by rw [← (edgeCutEquiv hT hvk).symm_apply_apply e, h]; simp)) p.1
    | some (Sum.inl e') =>
      Fin.cast (congrArg r (by rw [← (edgeCutEquiv hT hvk).symm_apply_apply e, h]; simp))
        (p.2.1 e')
    | some (Sum.inr e') =>
      Fin.cast (congrArg r (by rw [← (edgeCutEquiv hT hvk).symm_apply_apply e, h]; simp))
        (p.2.2 e')
  left_inv α := funext fun e ↦ by
    dsimp only; split <;> rename_i h
    · have he : (⟨s(v, k), hvk⟩ : T.edgeSet) = e := by
        rw [← (edgeCutEquiv hT hvk).symm_apply_apply e, h]; simp
      exact Fin.ext (by simp [congrArg (fun x : T.edgeSet ↦ (α x).val) he])
    · rename_i e'; have he : e'.val = e := by
        rw [← (edgeCutEquiv hT hvk).symm_apply_apply e, h]; simp
      exact Fin.ext (by simp [congrArg (fun x : T.edgeSet ↦ (α x).val) he])
    · rename_i e'; have he : e'.val = e := by
        rw [← (edgeCutEquiv hT hvk).symm_apply_apply e, h]; simp
      exact Fin.ext (by simp [congrArg (fun x : T.edgeSet ↦ (α x).val) he])
  right_inv p := by
    rcases p with ⟨α_e, α_L, α_R⟩
    refine Prod.ext ?_ (Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ ?_))
    · have h := (edgeCutEquiv hT hvk).apply_symm_apply none; rw [edgeCutEquiv_symm_none] at h
      refine Fin.ext ?_; dsimp only; split <;> rename_i h' <;> rw [h] at h' <;> cases h'; rfl
    · have h := (edgeCutEquiv hT hvk).apply_symm_apply (some (Sum.inl e))
      rw [edgeCutEquiv_symm_inl] at h
      refine Fin.ext ?_; dsimp only; split <;> rename_i h' <;> rw [h] at h' <;> cases h'; rfl
    · have h := (edgeCutEquiv hT hvk).apply_symm_apply (some (Sum.inr e))
      rw [edgeCutEquiv_symm_inr] at h
      refine Fin.ext ?_; dsimp only; split <;> rename_i h' <;> rw [h] at h' <;> cases h'; rfl

/-- **Edge-cut factorization** across any tree edge `hvk : T.Adj v k`. -/
theorem TreeTensor.eval_eq_sum_subtreeEval (G : TreeTensor T Vext n r R) (hT : T.IsTree)
    {v k : V} (hvk : T.Adj v k) (i : (u : Vext) → Fin (n u)) :
    G.eval i = ∑ α_e : Fin (r ⟨s(v, k), hvk⟩),
      G.subtreeEval v k hvk α_e (restrictSide (T := T) (Vext := Vext) v k i) *
      G.subtreeEval k v hvk.symm (adjEdgeCast r hvk α_e)
        (restrictSide (T := T) (Vext := Vext) k v i) := by
  rw [TreeTensor.eval_def, ← (edgeCutBondEquiv hT hvk).symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α_e _ ↦ ?_
  rw [TreeTensor.subtreeEval_def, TreeTensor.subtreeEval_def, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun α_L _ ↦ Finset.sum_congr rfl fun α_R _ ↦ ?_
  set α := (edgeCutBondEquiv hT hvk).symm (α_e, α_L, α_R)
  have hspec := (edgeCutBondEquiv hT hvk).apply_symm_apply (α_e, α_L, α_R)
  have hcut : α ⟨s(v, k), hvk⟩ = α_e := congrArg Prod.fst hspec
  have hL : (fun (e : sideEdges T v k) ↦ α e.val) = α_L := congrArg (Prod.fst ∘ Prod.snd) hspec
  have hR : (fun (e : sideEdges T k v) ↦ α e.val) = α_R := congrArg (Prod.snd ∘ Prod.snd) hspec
  have hcut' : α ⟨s(k, v), hvk.symm⟩ = adjEdgeCast r hvk α_e := by
    have he : (⟨s(v, k), hvk⟩ : T.edgeSet) = ⟨s(k, v), hvk.symm⟩ := Subtype.ext Sym2.eq_swap
    rw [← hcut]; exact Fin.ext (congrArg (fun x : T.edgeSet ↦ (α x).val) he.symm)
  have hext : (∏ u : Vext, G.extCore u (i u) (restrictBond α u.val)) =
      (∏ u : sideExt T Vext v k, G.extCore u.val (restrictSide (T := T) (Vext := Vext) v k i u)
        (restrictSubtreeBond hvk α_e α_L u.property)) *
      (∏ u : sideExt T Vext k v, G.extCore u.val (restrictSide (T := T) (Vext := Vext) k v i u)
        (restrictSubtreeBond hvk.symm (adjEdgeCast r hvk α_e) α_R u.property)) := by
    rw [← (extCutEquiv hT Vext v k hvk).symm.prod_comp, Fintype.prod_sum_type]; congr 1
    · refine Finset.prod_congr rfl fun u _ ↦ ?_
      change G.extCore u.val (i u.val) (restrictBond α u.val.val) = _
      rw [← restrictSubtreeBond_eq_restrictBond hvk α u.property, hcut, hL]; rfl
    · refine Finset.prod_congr rfl fun u _ ↦ ?_
      change G.extCore u.val (i u.val) (restrictBond α u.val.val) = _
      rw [← restrictSubtreeBond_eq_restrictBond hvk.symm α u.property, hcut', hR]; rfl
  have hint : (∏ u : {w : V // w ∉ Vext}, G.intCore u (restrictBond α u.val)) =
      (∏ u : sideInt T Vext v k, G.intCore u.val (restrictSubtreeBond hvk α_e α_L u.property)) *
      (∏ u : sideInt T Vext k v,
        G.intCore u.val (restrictSubtreeBond hvk.symm (adjEdgeCast r hvk α_e) α_R u.property)) := by
    rw [← (cutEquivOf hT (· ∉ Vext) v k hvk).symm.prod_comp, Fintype.prod_sum_type]; congr 1
    · refine Fintype.prod_equiv (Equiv.refl _) _ _ fun u ↦ ?_
      change G.intCore u.val (restrictBond α u.val.val) = _
      rw [← restrictSubtreeBond_eq_restrictBond hvk α u.property, hcut, hL]; rfl
    · refine Fintype.prod_equiv (Equiv.refl _) _ _ fun u ↦ ?_
      change G.intCore u.val (restrictBond α u.val.val) = _
      rw [← restrictSubtreeBond_eq_restrictBond hvk.symm α u.property, hcut', hR]; rfl
  rw [hext, hint]; ring

/-- **Core-determining equation (external node `k : Vext`)**. -/
theorem TreeTensor.eval_eq_sum_extCore_prod_subtreeEval (G : TreeTensor T Vext n r R)
    (hT : T.IsTree) (k : Vext) (i : (u : Vext) → Fin (n u)) :
    G.eval i = ∑ α_k : (v : T.neighborSet k.val) → Fin (r ⟨s(k.val, v.val), v.property⟩),
      G.extCore k (i k) α_k *
        ∏ v : T.neighborSet k.val,
          G.subtreeEval v.val k.val ((T.mem_neighborSet k.val v.val).mp v.property).symm
            (adjEdgeCast r v.property (α_k v)) (restrictSide (T := T) (Vext :=
              Vext) v.val k.val i) := by
  rw [TreeTensor.eval_def, ← (starBondEquiv hT r k.val).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α_k _ ↦ ?_
  simp_rw [TreeTensor.subtreeEval_def, Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α_sub _ ↦ ?_
  let α := (starBondEquiv hT r k.val).symm (α_k, α_sub)
  obtain ⟨hk_eq, hsub_eq⟩ := starBond_eval_eq hT k.val α_k α_sub
  have h1 : ∀ v : T.neighborSet k.val,
      α ⟨s(v.val, k.val), ((T.mem_neighborSet k.val v.val).mp v.property).symm⟩ =
        adjEdgeCast r v.property (α_k v) :=
    fun v ↦ (hsub_eq v).1
  have h2 : ∀ v : T.neighborSet k.val, (fun e : sideEdges T v.val k.val ↦ α e.val) = α_sub v :=
    fun v ↦ (hsub_eq v).2
  have hext := prod_star_of_mem hT (· ∈ Vext) k
    (fun v u ↦ G.extCore u.val (i u.val)
      (restrictSubtreeBond ((T.mem_neighborSet k.val v.val).mp v.property).symm
        (adjEdgeCast r v.property (α_k v)) (α_sub v) u.property))
    (fun u ↦ G.extCore u (i u) (restrictBond α u.val))
    fun v u ↦ by
      rw [← restrictSubtreeBond_eq_restrictBond
        ((T.mem_neighborSet k.val v.val).mp v.property).symm α u.property,
        h1 v, h2 v]
  have hint := prod_branch_of_notMem hT (· ∉ Vext) (not_not.mpr k.property)
    (fun v u ↦
      G.intCore u.val (restrictSubtreeBond ((T.mem_neighborSet k.val v.val).mp v.property).symm
      (adjEdgeCast r v.property (α_k v)) (α_sub v) u.property))
    (fun u ↦ G.intCore u (restrictBond α u.val))
    fun v u ↦ by
      rw [← restrictSubtreeBond_eq_restrictBond
        ((T.mem_neighborSet k.val v.val).mp v.property).symm α u.property,
        h1 v, h2 v]
  change (∏ k, G.extCore k (i k) (restrictBond α k.val)) *
    (∏ k, G.intCore k (restrictBond α k.val)) = _
  simp only [restrictSide_apply]; rw [hext, hint, hk_eq, Finset.prod_mul_distrib, mul_assoc]
  exact congr_arg (G.extCore k (i k) α_k * ·) (congr_arg₂ (· * ·)
    (Finset.prod_congr rfl fun _ _ ↦ Fintype.prod_equiv (Equiv.refl _) _ _ fun _ ↦ rfl)
    (Finset.prod_congr rfl fun _ _ ↦ Fintype.prod_equiv (Equiv.refl _) _ _ fun _ ↦ rfl))

/-- **Core-determining equation (internal node `k ∉ Vext`)**. -/
theorem TreeTensor.eval_eq_sum_intCore_prod_subtreeEval (G : TreeTensor T Vext n r R)
    (hT : T.IsTree) (k : {w : V // w ∉ Vext}) (i : (u : Vext) → Fin (n u)) :
    G.eval i = ∑ α_k : (v : T.neighborSet k.val) → Fin (r ⟨s(k.val, v.val), v.property⟩),
      G.intCore k α_k *
        ∏ v : T.neighborSet k.val,
          G.subtreeEval v.val k.val ((T.mem_neighborSet k.val v.val).mp v.property).symm
            (adjEdgeCast r v.property (α_k v)) (restrictSide (T := T) (Vext :=
              Vext) v.val k.val i) := by
  rw [TreeTensor.eval_def, ← (starBondEquiv hT r k.val).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α_k _ ↦ ?_
  simp_rw [TreeTensor.subtreeEval_def, Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α_sub _ ↦ ?_
  let α := (starBondEquiv hT r k.val).symm (α_k, α_sub)
  obtain ⟨hk_eq, hsub_eq⟩ := starBond_eval_eq hT k.val α_k α_sub
  have h1 : ∀ v : T.neighborSet k.val,
      α ⟨s(v.val, k.val), ((T.mem_neighborSet k.val v.val).mp v.property).symm⟩ =
        adjEdgeCast r v.property (α_k v) :=
    fun v ↦ (hsub_eq v).1
  have h2 : ∀ v : T.neighborSet k.val, (fun e : sideEdges T v.val k.val ↦ α e.val) = α_sub v :=
    fun v ↦ (hsub_eq v).2
  have hext := prod_branch_of_notMem hT (· ∈ Vext) k.property
    (fun v u ↦ G.extCore u.val (i u.val)
      (restrictSubtreeBond ((T.mem_neighborSet k.val v.val).mp v.property).symm
        (adjEdgeCast r v.property (α_k v)) (α_sub v) u.property))
    (fun u ↦ G.extCore u (i u) (restrictBond α u.val))
    fun v u ↦ by
      rw [← restrictSubtreeBond_eq_restrictBond
        ((T.mem_neighborSet k.val v.val).mp v.property).symm α u.property,
        h1 v, h2 v]
  have hint := prod_star_of_mem hT (· ∉ Vext) k
    (fun v u ↦
      G.intCore u.val (restrictSubtreeBond ((T.mem_neighborSet k.val v.val).mp v.property).symm
      (adjEdgeCast r v.property (α_k v)) (α_sub v) u.property))
    (fun u ↦ G.intCore u (restrictBond α u.val))
    fun v u ↦ by
      rw [← restrictSubtreeBond_eq_restrictBond
        ((T.mem_neighborSet k.val v.val).mp v.property).symm α u.property,
        h1 v, h2 v]
  change (∏ k, G.extCore k (i k) (restrictBond α k.val)) *
    (∏ k, G.intCore k (restrictBond α k.val)) = _
  simp only [restrictSide_apply]; rw [hext, hint, hk_eq, Finset.prod_mul_distrib, mul_left_comm]
  exact congr_arg (G.intCore k α_k * ·) (congr_arg₂ (· * ·)
    (Finset.prod_congr rfl fun _ _ ↦ Fintype.prod_equiv (Equiv.refl _) _ _ fun _ ↦ rfl)
    (Finset.prod_congr rfl fun _ _ ↦ Fintype.prod_equiv (Equiv.refl _) _ _ fun _ ↦ rfl))
end CommSemiring
end SubtreeContractions

end TreeTensorNetwork
