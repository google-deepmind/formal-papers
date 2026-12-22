module

public import PaperLib.Combinatorics.EdgeColoring.ListTotalColoring
public import PaperLib.Combinatorics.SimpleGraph.Energy
public import PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.LinearAlgebra.Matrix.Rank.Block

/-!
# Edge-Indexed Incidence Matrices and Spectra of Subdivision Graphs

This module develops the spectral theory of the edge-set incidence matrix
`SimpleGraph.vertexEdgeIncMatrix` and the subdivision graph `SimpleGraph.subdivisionGraph` (imported
from `PaperLib.Combinatorics.EdgeColoring.ListTotalColoring`) of a simple graph `G`
(Cvetković–Doob–Sachs 1980; Bapat 2010):

1. **Edge-set incidence matrix**: `SimpleGraph.vertexEdgeIncMatrix G R : Matrix V G.edgeSet R`, its
   comparison with `SimpleGraph.incMatrix`, column sums (`2`), row sums (`G.degree v`), the
   signless-Laplacian Gram identity `B * Bᵀ = A(G) + D(G)`, and the real incidence rank formula for
   connected graphs (`|V| - 1` when bipartite, `|V|` when non-bipartite).
2. **Subdivision graph properties**: decidable adjacency, functoriality under graph isomorphisms,
   preservation of connectedness, vertex degrees, edge count `2 * |E(G)|`, the block adjacency
   matrix `fromBlocks 0 B Bᵀ 0`, and the rank doubling identity `rank A(S(G)) = 2 * rank B`.
3. **Regular subdivision spectrum and energy**: for an `r`-regular graph `G`, the characteristic
   polynomial relation
   `X ^ |V| * χ(S(G); X) = χ(A(G) + r I; X ^ 2) * X ^ |E(G)|`, the explicit factored characteristic
   polynomial when `2 ≤ r`, nonnegativity `0 ≤ λ_i(G) + r` for all `r : ℕ`, and the exact energy
   formula `E(S(G)) = 2 * ∑ i, √(λ_i(G) + r)`.
4. **Concrete witnesses**: `S(K₂)` has irrational energy `2 * √2` and is not integral, whereas the
   irregular claw `K₁,₃` has an integral subdivision graph with characteristic polynomial
   `X * (X ^ 2 - 1) ^ 2 * (X ^ 2 - 4)`.

## Main declarations

- **Incidence matrix**: `SimpleGraph.vertexEdgeIncMatrix`, `SimpleGraph.vertexEdgeIncMatrix_def`,
  `SimpleGraph.vertexEdgeIncMatrix_apply`, `SimpleGraph.vertexEdgeIncMatrix_eq_submatrix_incMatrix`,
  `SimpleGraph.sum_vertexEdgeIncMatrix_col`, `SimpleGraph.sum_vertexEdgeIncMatrix_row`,
  `SimpleGraph.vertexEdgeIncMatrix_mul_transpose`,
  `SimpleGraph.IsRegularOfDegree.vertexEdgeIncMatrix_mul_transpose`,
  `SimpleGraph.Connected.rank_vertexEdgeIncMatrix_real`,
  `SimpleGraph.Connected.rank_vertexEdgeIncMatrix_real_of_isBipartite`,
  `SimpleGraph.Connected.rank_vertexEdgeIncMatrix_real_of_not_isBipartite`.
- **Subdivision graph properties**: `SimpleGraph.instDecidableRelSubdivisionGraphAdj`,
  `SimpleGraph.Iso.subdivisionGraph`, `SimpleGraph.Connected.subdivisionGraph`,
  `SimpleGraph.card_subdivisionGraph_verts`, `SimpleGraph.subdivisionGraph_degree_inl`,
  `SimpleGraph.subdivisionGraph_degree_inr`, `SimpleGraph.card_edgeFinset_subdivisionGraph`,
  `SimpleGraph.adjMatrix_subdivisionGraph`, `SimpleGraph.rank_adjMatrix_subdivisionGraph_real`.
- **Regular subdivision spectrum & energy**:
  `SimpleGraph.IsRegularOfDegree.X_pow_mul_charpoly_subdivisionGraph`,
  `SimpleGraph.IsRegularOfDegree.charpoly_subdivisionGraph`,
  `SimpleGraph.IsRegularOfDegree.adjEigenvalues_add_degree_nonneg`,
  `SimpleGraph.IsRegularOfDegree.energy_subdivisionGraph`.
- **Concrete witnesses**: `SimpleGraph.energy_subdivisionGraph_completeGraph_fin_two`,
  `SimpleGraph.not_isIntegral_subdivisionGraph_completeGraph_fin_two`,
  `SimpleGraph.charpoly_subdivisionGraph_completeBipartiteGraph_one_three`,
  `SimpleGraph.isIntegral_subdivisionGraph_completeBipartiteGraph_one_three`.

## References

* T K Jahfar, A V Chithra, *Construction of equienergetic and Randic' equienergetic graphs*,
  arXiv:2105.06819 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Edge-Set Vertex-Edge Incidence Matrix -/

section VertexEdgeIncMatrixDefs

variable {V : Type*}

/-- The edge-set vertex-edge incidence matrix of a simple graph `G` over `R`, with rows indexed
by `V` and columns indexed by `G.edgeSet`, having entry `1` when `v ∈ e` and `0` otherwise. -/
def vertexEdgeIncMatrix (G : SimpleGraph V) (R : Type*) [Zero R] [One R] [DecidableEq V] :
    Matrix V G.edgeSet R :=
  Matrix.of fun v e ↦ if v ∈ (e : Sym2 V) then 1 else 0

/-- Definitional expansion of `SimpleGraph.vertexEdgeIncMatrix`. -/
theorem vertexEdgeIncMatrix_def (G : SimpleGraph V) (R : Type*) [Zero R] [One R] [DecidableEq V] :
    G.vertexEdgeIncMatrix R =
      Matrix.of fun v (e : G.edgeSet) ↦ if v ∈ (e : Sym2 V) then 1 else 0 := by
  rfl

@[simp, grind =]
theorem vertexEdgeIncMatrix_apply (G : SimpleGraph V) (R : Type*) [Zero R] [One R] [DecidableEq V]
    (v : V) (e : G.edgeSet) :
    G.vertexEdgeIncMatrix R v e = if v ∈ (e : Sym2 V) then 1 else 0 := by
  rw [vertexEdgeIncMatrix_def]; rfl

/-- `SimpleGraph.vertexEdgeIncMatrix` is the restriction of `SimpleGraph.incMatrix` to columns in
`G.edgeSet`. -/
theorem vertexEdgeIncMatrix_eq_submatrix_incMatrix (G : SimpleGraph V) (R : Type*) [Zero R] [One R]
    [DecidableEq V] [DecidableRel G.Adj] :
    G.vertexEdgeIncMatrix R = (G.incMatrix R).submatrix id Subtype.val := by
  ext v e
  simp [vertexEdgeIncMatrix_apply, incMatrix_apply', edge_mem_incidenceSet_iff]

/-- Entrywise comparison between `SimpleGraph.vertexEdgeIncMatrix` and `SimpleGraph.incMatrix`. -/
theorem vertexEdgeIncMatrix_apply_eq_incMatrix (G : SimpleGraph V) (R : Type*) [Zero R] [One R]
    [DecidableEq V] [DecidableRel G.Adj] (v : V) (e : G.edgeSet) :
    G.vertexEdgeIncMatrix R v e = G.incMatrix R v e.val := by
  rw [vertexEdgeIncMatrix_eq_submatrix_incMatrix]; rfl

end VertexEdgeIncMatrixDefs

section VertexEdgeIncMatrixSumsAndGram

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every column of `G.vertexEdgeIncMatrix R` sums to `2` because each edge of a simple graph is
incident to exactly two distinct vertices. -/
theorem sum_vertexEdgeIncMatrix_col (G : SimpleGraph V) (R : Type*) [AddCommMonoidWithOne R]
    (e : G.edgeSet) :
    ∑ v : V, G.vertexEdgeIncMatrix R v e = 2 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u w =>
    have hne : u ≠ w := (G.mem_edgeSet.mp he).ne
    have hfilter : (Finset.univ.filter fun v : V ↦ v ∈ s(u, w)) = {u, w} := by
      ext v; simp
    simp only [vertexEdgeIncMatrix_apply, Finset.sum_boole, hfilter, Finset.card_pair hne,
      Nat.cast_two]

/-- Row `v` of `G.vertexEdgeIncMatrix R` sums to the degree `(G.degree v : R)`. -/
theorem sum_vertexEdgeIncMatrix_row (G : SimpleGraph V) (R : Type*) [NonAssocSemiring R]
    [DecidableRel G.Adj] (v : V) :
    ∑ e : G.edgeSet, G.vertexEdgeIncMatrix R v e = G.degree v := by
  rw [← G.sum_incMatrix_apply (R := R) (a := v)]
  have hsub : ∑ e : G.edgeSet, G.vertexEdgeIncMatrix R v e =
      ∑ e ∈ G.edgeFinset, G.incMatrix R v e := by
    rw [← Finset.sum_coe_sort G.edgeFinset]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun e ↦ G.mem_edgeFinset.symm) _ _ fun e ↦ ?_
    exact G.vertexEdgeIncMatrix_apply_eq_incMatrix R v _
  rw [hsub]
  refine Finset.sum_subset (Finset.subset_univ G.edgeFinset) fun e _ he ↦ ?_
  exact G.incMatrix_of_notMem_incidenceSet fun hinc ↦ he (G.mem_edgeFinset.mpr hinc.1)

/-- Signless-Laplacian Gram identity: multiplying `G.vertexEdgeIncMatrix R` by its transpose yields
`G.adjMatrix R + G.degMatrix R`. -/
theorem vertexEdgeIncMatrix_mul_transpose (G : SimpleGraph V) (R : Type*) [Semiring R]
    [DecidableRel G.Adj] :
    G.vertexEdgeIncMatrix R * (G.vertexEdgeIncMatrix R)ᵀ = G.adjMatrix R + G.degMatrix R := by
  ext a b
  have hsum : (G.vertexEdgeIncMatrix R * (G.vertexEdgeIncMatrix R)ᵀ) a b =
      (G.incMatrix R * (G.incMatrix R)ᵀ) a b := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hsub : ∑ e : G.edgeSet, G.vertexEdgeIncMatrix R a e * G.vertexEdgeIncMatrix R b e =
        ∑ e ∈ G.edgeFinset, G.incMatrix R a e * G.incMatrix R b e := by
      rw [← Finset.sum_coe_sort G.edgeFinset]
      refine Fintype.sum_equiv
        (Equiv.subtypeEquivRight fun e ↦ G.mem_edgeFinset.symm) _ _ fun e ↦ ?_
      rw [G.vertexEdgeIncMatrix_apply_eq_incMatrix, G.vertexEdgeIncMatrix_apply_eq_incMatrix]
      rfl
    rw [hsub]
    refine Finset.sum_subset (Finset.subset_univ G.edgeFinset) fun e _ he ↦ ?_
    have h0 : G.incMatrix R a e = 0 :=
      G.incMatrix_of_notMem_incidenceSet fun hinc ↦ he (G.mem_edgeFinset.mpr hinc.1)
    rw [h0, zero_mul]
  rw [hsum, G.incMatrix_mul_transpose, Matrix.add_apply, adjMatrix_apply, degMatrix,
    Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

/-- For an `r`-regular graph `G`, `G.vertexEdgeIncMatrix R * (G.vertexEdgeIncMatrix R)ᵀ` equals
`G.adjMatrix R + (r : R) • 1`. -/
theorem IsRegularOfDegree.vertexEdgeIncMatrix_mul_transpose {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hG : G.IsRegularOfDegree r) (R : Type*) [Semiring R] :
    G.vertexEdgeIncMatrix R * (G.vertexEdgeIncMatrix R)ᵀ = G.adjMatrix R + (r : R) • 1 := by
  rw [G.vertexEdgeIncMatrix_mul_transpose R]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [degMatrix, hG.degree_eq]
  · simp [degMatrix, hij]

end VertexEdgeIncMatrixSumsAndGram

/-! ### 2. Real Rank of the Vertex-Edge Incidence Matrix -/

section VertexEdgeIncMatrixRank

variable {V : Type*}

private lemma walk_sign_eq_of_adj_sum_zero {G : SimpleGraph V} {x : V → ℝ}
    (hx : ∀ ⦃a b : V⦄, G.Adj a b → x a + x b = 0) (c : G.Coloring (Fin 2)) :
    ∀ {u w : V} (_ : G.Walk u w), x u = (if c u = c w then 1 else -1) * x w
  | _, _, .nil => by simp
  | u, w, .cons (v := v) huv p => by
    have ih := walk_sign_eq_of_adj_sum_zero hx c p
    have hxu : x u = -x v := eq_neg_of_add_eq_zero_left (hx huv)
    have hfin : ∀ a b d : Fin 2, a ≠ b →
        -(if b = d then (1 : ℝ) else -1) = if a = d then 1 else -1 := by
      intro a b d hab
      fin_cases a <;> fin_cases b <;> fin_cases d <;> simp_all
    have hsign := hfin (c u) (c v) (c w) (c.valid huv)
    rw [hxu, ih, ← neg_mul, hsign]

private lemma walk_abs_eq_of_adj_sum_zero {G : SimpleGraph V} {x : V → ℝ}
    (hx : ∀ ⦃a b : V⦄, G.Adj a b → x a + x b = 0) :
    ∀ {u w : V} (_ : G.Walk u w), |x u| = |x w|
  | _, _, .nil => rfl
  | u, _, .cons huv p => by
    have hxu : x u = -x _ := eq_neg_of_add_eq_zero_left (hx huv)
    rw [hxu, abs_neg, walk_abs_eq_of_adj_sum_zero hx p]

variable [Fintype V] [DecidableEq V]

private lemma transpose_vertexEdgeIncMatrix_mulVec_mk {G : SimpleGraph V} (x : V → ℝ) {u v : V}
    (huv : G.Adj u v) :
    ((G.vertexEdgeIncMatrix ℝ)ᵀ *ᵥ x) ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ = x u + x v := by
  have hfilter : (Finset.univ.filter fun w : V ↦ w ∈ s(u, v)) = {u, v} := by
    ext w; simp
  calc ((G.vertexEdgeIncMatrix ℝ)ᵀ *ᵥ x) ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
      = ∑ w : V, if w ∈ s(u, v) then x w else 0 := by
          simp [Matrix.mulVec, dotProduct, vertexEdgeIncMatrix_apply]
    _ = ∑ w ∈ Finset.univ.filter (fun w : V ↦ w ∈ s(u, v)), x w := by
          rw [← Finset.sum_filter]
    _ = x u + x v := by
          rw [hfilter, Finset.sum_pair huv.ne]

private lemma mem_ker_transpose_vertexEdgeIncMatrix_iff (G : SimpleGraph V) (x : V → ℝ) :
    x ∈ LinearMap.ker (G.vertexEdgeIncMatrix ℝ)ᵀ.mulVecLin ↔
      ∀ ⦃u v : V⦄, G.Adj u v → x u + x v = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hx u v huv
    rw [← transpose_vertexEdgeIncMatrix_mulVec_mk x huv]
    exact congrFun hx ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
  · intro hx
    ext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp he
      exact (transpose_vertexEdgeIncMatrix_mulVec_mk x huv).trans (hx huv)

/-- For a connected bipartite graph `G`, the real incidence matrix `G.vertexEdgeIncMatrix ℝ` has
rank `Fintype.card V - 1` (Bapat 2010). -/
theorem Connected.rank_vertexEdgeIncMatrix_real_of_isBipartite {G : SimpleGraph V}
    (hG : G.Connected) (hbip : G.IsBipartite) :
    (G.vertexEdgeIncMatrix ℝ).rank = Fintype.card V - 1 := by
  obtain ⟨c⟩ := hbip
  obtain ⟨v₀⟩ := hG.nonempty
  let s : V → ℝ := fun v ↦ if c v = c v₀ then 1 else -1
  have hs_ne : s ≠ 0 := by
    intro h0
    have hv₀ : s v₀ = 0 := congrFun h0 v₀
    simp [s] at hv₀
  have hs_ker : s ∈ LinearMap.ker (G.vertexEdgeIncMatrix ℝ)ᵀ.mulVecLin := by
    rw [mem_ker_transpose_vertexEdgeIncMatrix_iff]
    intro u v huv
    have hfin : ∀ a b d : Fin 2, a ≠ b →
        (if a = d then (1 : ℝ) else -1) + (if b = d then 1 else -1) = 0 := by
      intro a b d hab
      fin_cases a <;> fin_cases b <;> fin_cases d <;> simp_all
    exact hfin (c u) (c v) (c v₀) (c.valid huv)
  have hker_eq : LinearMap.ker (G.vertexEdgeIncMatrix ℝ)ᵀ.mulVecLin = Submodule.span ℝ {s} := by
    apply le_antisymm
    · intro x hx
      rw [mem_ker_transpose_vertexEdgeIncMatrix_iff] at hx
      rw [Submodule.mem_span_singleton]
      refine ⟨x v₀, ?_⟩
      ext v
      obtain ⟨p⟩ := hG.preconnected v v₀
      have hp := walk_sign_eq_of_adj_sum_zero hx c p
      simp only [Pi.smul_apply, smul_eq_mul, s]
      linarith
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hs_ker
  have hfinrank_ker :
      Module.finrank ℝ (LinearMap.ker (G.vertexEdgeIncMatrix ℝ)ᵀ.mulVecLin) = 1 := by
    rw [hker_eq, finrank_span_singleton hs_ne]
  have hrn := LinearMap.finrank_range_add_finrank_ker (G.vertexEdgeIncMatrix ℝ)ᵀ.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, hfinrank_ker, Matrix.finrank_range_mulVecLin] at hrn
  have hrt : (G.vertexEdgeIncMatrix ℝ)ᵀ.rank = (G.vertexEdgeIncMatrix ℝ).rank :=
    Matrix.rank_transpose (G.vertexEdgeIncMatrix ℝ)
  omega

/-- For a connected non-bipartite graph `G`, the real incidence matrix `G.vertexEdgeIncMatrix ℝ` has
full row rank `Fintype.card V` (Bapat 2010). -/
theorem Connected.rank_vertexEdgeIncMatrix_real_of_not_isBipartite {G : SimpleGraph V}
    (hG : G.Connected) (hnbip : ¬ G.IsBipartite) :
    (G.vertexEdgeIncMatrix ℝ).rank = Fintype.card V := by
  have hker_bot : LinearMap.ker (G.vertexEdgeIncMatrix ℝ)ᵀ.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [mem_ker_transpose_vertexEdgeIncMatrix_iff] at hx
    by_contra hx_ne
    have hex : ∃ v₀ : V, x v₀ ≠ 0 := Function.ne_iff.mp hx_ne
    obtain ⟨v₀, hv₀⟩ := hex
    have hne_zero : ∀ v : V, x v ≠ 0 := by
      intro v
      obtain ⟨p⟩ := hG.preconnected v v₀
      have habs := walk_abs_eq_of_adj_sum_zero hx p
      exact abs_ne_zero.mp (habs.trans_ne (abs_ne_zero.mpr hv₀))
    refine hnbip ⟨Coloring.mk (fun v ↦ if 0 < x v then (0 : Fin 2) else 1) ?_⟩
    intro u v huv
    have hsum := hx huv
    have hu0 := hne_zero u
    split_ifs with hu hv
    · linarith
    · decide
    · decide
    · have hu_neg : x u < 0 := lt_of_le_of_ne (not_lt.mp hu) hu0
      linarith
  have hfinrank_ker :
      Module.finrank ℝ (LinearMap.ker (G.vertexEdgeIncMatrix ℝ)ᵀ.mulVecLin) = 0 := by
    rw [hker_bot, finrank_bot]
  have hrn := LinearMap.finrank_range_add_finrank_ker (G.vertexEdgeIncMatrix ℝ)ᵀ.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, hfinrank_ker, add_zero,
    Matrix.finrank_range_mulVecLin] at hrn
  have hrt : (G.vertexEdgeIncMatrix ℝ)ᵀ.rank = (G.vertexEdgeIncMatrix ℝ).rank :=
    Matrix.rank_transpose (G.vertexEdgeIncMatrix ℝ)
  omega

/-- **Incidence matrix rank formula** (Bapat 2010): for any connected finite simple graph `G`,
the rank of `G.vertexEdgeIncMatrix ℝ` equals `Fintype.card V - 1` when `G` is bipartite and
`Fintype.card V` otherwise. -/
theorem Connected.rank_vertexEdgeIncMatrix_real {G : SimpleGraph V}
    (hG : G.Connected) [Decidable G.IsBipartite] :
    (G.vertexEdgeIncMatrix ℝ).rank =
      if G.IsBipartite then Fintype.card V - 1 else Fintype.card V := by
  split_ifs with hbip
  · exact hG.rank_vertexEdgeIncMatrix_real_of_isBipartite hbip
  · exact hG.rank_vertexEdgeIncMatrix_real_of_not_isBipartite hbip

end VertexEdgeIncMatrixRank

/-! ### 3. Subdivision Graph Combinatorics and Block Adjacency Structure -/

section SubdivisionGraph

variable {V W : Type*}

/-- Decidability of adjacency in `G.subdivisionGraph` from decidable vertex equality. -/
instance instDecidableRelSubdivisionGraphAdj (G : SimpleGraph V) [DecidableEq V] :
    DecidableRel G.subdivisionGraph.Adj
  | .inl v, .inl w => decidable_of_iff False (by simp)
  | .inr e, .inr f => decidable_of_iff False (by simp)
  | .inl v, .inr e => decidable_of_iff (v ∈ (e : Sym2 V)) (by simp)
  | .inr e, .inl v => decidable_of_iff (v ∈ (e : Sym2 V)) (by simp)

/-- A graph isomorphism `G ≃g H` induces an isomorphism between subdivision graphs
`G.subdivisionGraph ≃g H.subdivisionGraph`. -/
def Iso.subdivisionGraph {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    G.subdivisionGraph ≃g H.subdivisionGraph where
  toEquiv := Equiv.sumCongr φ.toEquiv
    { toFun := fun e ↦ ⟨e.val.map φ, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b => exact H.mem_edgeSet.mpr (φ.map_adj_iff.mpr (G.mem_edgeSet.mp he))⟩
      invFun := fun e ↦ ⟨e.val.map φ.symm, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b => exact G.mem_edgeSet.mpr (φ.symm.map_adj_iff.mpr (H.mem_edgeSet.mp he))⟩
      left_inv := fun ⟨e, _⟩ ↦ Subtype.ext (by simp [Sym2.map_map])
      right_inv := fun ⟨e, _⟩ ↦ Subtype.ext (by simp [Sym2.map_map]) }
  map_rel_iff' := by
    rintro (v | ⟨e, he⟩) (w | ⟨f, hf⟩) <;> simp [Sym2.mem_map, φ.injective.eq_iff]

private def liftWalkSubdivision {G : SimpleGraph V} :
    ∀ {u v : V}, G.Walk u v → G.subdivisionGraph.Walk (.inl u) (.inl v)
  | _, _, .nil => .nil
  | u, _, .cons (v := w) huw p =>
    let e : G.edgeSet := ⟨s(u, w), G.mem_edgeSet.mpr huw⟩
    .cons ((subdivisionGraph_adj_inl_inr (e := e)).mpr (Sym2.mem_mk_left u w))
      (.cons ((subdivisionGraph_adj_inr_inl (e := e)).mpr (Sym2.mem_mk_right u w))
        (liftWalkSubdivision p))

/-- The subdivision graph of a connected graph is connected. -/
theorem Connected.subdivisionGraph {G : SimpleGraph V} (hG : G.Connected) :
    G.subdivisionGraph.Connected where
  nonempty := ⟨.inl hG.nonempty.some⟩
  preconnected := by
    have hinl : ∀ u v : V, G.subdivisionGraph.Reachable (.inl u) (.inl v) := by
      intro u v
      obtain ⟨p⟩ := hG.preconnected u v
      exact (liftWalkSubdivision p).reachable
    rintro (u | ⟨e, he⟩) (v | ⟨f, hf⟩)
    · exact hinl u v
    · induction f using Sym2.ind with
      | _ a b =>
        exact (hinl u a).trans (Adj.reachable (by simp))
    · induction e using Sym2.ind with
      | _ a b =>
        exact (Adj.reachable (by simp)).trans (hinl a v)
    · induction e using Sym2.ind with
      | _ a₁ b₁ =>
        induction f using Sym2.ind with
        | _ a₂ b₂ =>
          exact ((Adj.reachable (by simp)).trans (hinl a₁ a₂)).trans (Adj.reachable (by simp))

/-- Block form of the adjacency matrix of `G.subdivisionGraph` in terms of
`G.vertexEdgeIncMatrix R`. -/
theorem adjMatrix_subdivisionGraph [DecidableEq V] (G : SimpleGraph V) (R : Type*)
    [Zero R] [One R] :
    G.subdivisionGraph.adjMatrix R =
      Matrix.fromBlocks 0 (G.vertexEdgeIncMatrix R) (G.vertexEdgeIncMatrix R)ᵀ 0 := by
  ext (v | e) (w | f) <;> simp [adjMatrix_apply, vertexEdgeIncMatrix_apply]

end SubdivisionGraph

section SubdivisionGraphCard

variable {V : Type*} [Fintype V]

/-- Vertex count of `G.subdivisionGraph`: `|V| + |E(G)|`. -/
theorem card_subdivisionGraph_verts (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card (V ⊕ G.edgeSet) = Fintype.card V + G.edgeFinset.card := by
  rw [Fintype.card_sum, edgeFinset, Set.toFinset_card]

end SubdivisionGraphCard

section SubdivisionGraphFinite

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Degree of an original vertex `.inl v` in `G.subdivisionGraph` equals `G.degree v`. -/
@[simp, grind =]
theorem subdivisionGraph_degree_inl (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.subdivisionGraph.degree (.inl v) = G.degree v := by
  have h := G.subdivisionGraph.degree_eq_sum_if_adj (R := ℕ) (.inl v)
  rw [Nat.cast_id, Fintype.sum_sum_type] at h
  simp only [subdivisionGraph_adj_inl_inl, ite_false, Finset.sum_const_zero, zero_add,
    subdivisionGraph_adj_inl_inr] at h
  exact h.trans
    (by simpa only [vertexEdgeIncMatrix_apply, Nat.cast_id] using G.sum_vertexEdgeIncMatrix_row ℕ v)

/-- Every subdivision vertex `.inr e` in `G.subdivisionGraph` has degree `2`. -/
@[simp, grind =]
theorem subdivisionGraph_degree_inr (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet) :
    G.subdivisionGraph.degree (.inr e) = 2 := by
  have h := G.subdivisionGraph.degree_eq_sum_if_adj (R := ℕ) (.inr e)
  rw [Nat.cast_id, Fintype.sum_sum_type] at h
  simp only [subdivisionGraph_adj_inr_inr, ite_false, Finset.sum_const_zero, add_zero,
    subdivisionGraph_adj_inr_inl] at h
  exact h.trans (by simpa only [vertexEdgeIncMatrix_apply] using G.sum_vertexEdgeIncMatrix_col ℕ e)

/-- Edge count of `G.subdivisionGraph`: subdividing every edge doubles the number of edges. -/
@[simp, grind =]
theorem card_edgeFinset_subdivisionGraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.subdivisionGraph.edgeFinset.card = 2 * G.edgeFinset.card := by
  have h1 := G.subdivisionGraph.sum_degrees_eq_twice_card_edges
  have h2 := G.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at h1
  simp only [subdivisionGraph_degree_inl, subdivisionGraph_degree_inr, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at h1
  have hcard : Fintype.card G.edgeSet = G.edgeFinset.card := by
    rw [edgeFinset, Set.toFinset_card]
  omega

end SubdivisionGraphFinite

/-- The real adjacency rank of `G.subdivisionGraph` is twice the rank of
`G.vertexEdgeIncMatrix ℝ`. -/
theorem rank_adjMatrix_subdivisionGraph_real {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) :
    (G.subdivisionGraph.adjMatrix ℝ).rank = 2 * (G.vertexEdgeIncMatrix ℝ).rank := by
  rw [G.adjMatrix_subdivisionGraph ℝ, Matrix.rank_fromBlocks_zero₁₁_zero₂₂,
    Matrix.rank_transpose, two_mul]

/-! ### 4. Characteristic Polynomial and Energy of Regular Subdivision Graphs -/

section RegularSubdivisionSpectrum

private lemma charpoly_comp_of_charmatrix_map {m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] (A : Matrix m m R) (p : R[X]) :
    A.charpoly.comp p = (p • (1 : Matrix m m R[X]) - A.map Polynomial.C).det := by
  let φ : R[X] →+* R[X] := Polynomial.eval₂RingHom Polynomial.C p
  have hcomp : A.charpoly.comp p = φ A.charpoly := rfl
  rw [hcomp, Matrix.charpoly, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [φ, Matrix.charmatrix_apply_eq]
  · simp [φ, Matrix.charmatrix_apply_ne, hij]

private lemma charpoly_add_smul_one {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (A : Matrix m m R) (c : R) :
    (A + c • (1 : Matrix m m R)).charpoly = A.charpoly.comp (Polynomial.X - Polynomial.C c) := by
  rw [charpoly_comp_of_charmatrix_map, Matrix.charpoly]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.charmatrix_apply_eq]; ring
  · simp [Matrix.charmatrix_apply_ne, hij]

private lemma X_pow_mul_charpoly_fromBlocks_zero_transpose {m n R : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R] (B : Matrix m n R) :
    Polynomial.X ^ Fintype.card m *
        (Matrix.fromBlocks (0 : Matrix m m R) B Bᵀ (0 : Matrix n n R)).charpoly =
      ((B * Bᵀ).charpoly.comp (Polynomial.X ^ 2)) * Polynomial.X ^ Fintype.card n := by
  set M : Matrix (m ⊕ n) (m ⊕ n) R := Matrix.fromBlocks 0 B Bᵀ 0
  set L : Matrix (m ⊕ n) (m ⊕ n) R[X] :=
    Matrix.fromBlocks ((Polynomial.X : R[X]) • (1 : Matrix m m R[X])) (B.map Polynomial.C)
      (0 : Matrix n m R[X]) (1 : Matrix n n R[X])
  have hcharmat : M.charmatrix =
      Matrix.fromBlocks ((Polynomial.X : R[X]) • (1 : Matrix m m R[X])) (-(B.map Polynomial.C))
        (-(Bᵀ.map Polynomial.C)) ((Polynomial.X : R[X]) • (1 : Matrix n n R[X])) := by
    ext (i | j) (i' | j')
    · by_cases h : i = i'
      · subst h; simp [M, Matrix.charmatrix_apply_eq]
      · simp [M, Matrix.charmatrix_apply_ne, h]
    · simp [M, Matrix.charmatrix_apply_ne]
    · simp [M, Matrix.charmatrix_apply_ne]
    · by_cases h : j = j'
      · subst h; simp [M, Matrix.charmatrix_apply_eq]
      · simp [M, Matrix.charmatrix_apply_ne, h]
  have hLdet : L.det = (Polynomial.X : R[X]) ^ Fintype.card m := by
    simp [L]
  have hBBT : B.map (Polynomial.C (R := R)) * Bᵀ.map Polynomial.C =
      (B * Bᵀ).map Polynomial.C := by
    ext i i'; simp [Matrix.mul_apply]
  have hprod : L * M.charmatrix =
      Matrix.fromBlocks
        (((Polynomial.X : R[X]) ^ 2) • (1 : Matrix m m R[X]) - (B * Bᵀ).map Polynomial.C)
        (0 : Matrix m n R[X])
        (-(Bᵀ.map Polynomial.C)) ((Polynomial.X : R[X]) • (1 : Matrix n n R[X])) := by
    rw [hcharmat, Matrix.fromBlocks_multiply]
    congr 1
    · ext i i'
      by_cases h : i = i'
      · subst h; simp [← hBBT, sq, sub_eq_add_neg]
      · simp [← hBBT, h, sub_eq_add_neg]
    · ext i j
      simp [Matrix.mul_smul, Matrix.smul_mul]
    · simp
    · simp
  calc Polynomial.X ^ Fintype.card m * M.charpoly
      = L.det * M.charmatrix.det := by rw [hLdet, Matrix.charpoly]
    _ = (L * M.charmatrix).det := (Matrix.det_mul L M.charmatrix).symm
    _ = (((Polynomial.X : R[X]) ^ 2) • (1 : Matrix m m R[X]) - (B * Bᵀ).map Polynomial.C).det *
          ((Polynomial.X : R[X]) • (1 : Matrix n n R[X])).det := by
        rw [hprod, Matrix.det_fromBlocks_zero₁₂]
    _ = ((B * Bᵀ).charpoly.comp (Polynomial.X ^ 2)) * Polynomial.X ^ Fintype.card n := by
        rw [charpoly_comp_of_charmatrix_map, Matrix.det_smul, Matrix.det_one, mul_one]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Regular subdivision characteristic polynomial identity** (Cvetković–Doob–Sachs 1980): for any
`r`-regular finite simple graph `G` and commutative ring `R`,
`X ^ |V| * χ(S(G); X) = χ(A(G) + r • 1; X ^ 2) * X ^ |E(G)|`. -/
theorem IsRegularOfDegree.X_pow_mul_charpoly_subdivisionGraph {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) (R : Type*) [CommRing R] :
    Polynomial.X ^ Fintype.card V * (G.subdivisionGraph.adjMatrix R).charpoly =
      ((G.adjMatrix R + (r : R) • 1).charpoly.comp (Polynomial.X ^ 2)) *
        Polynomial.X ^ G.edgeFinset.card := by
  have hcard : Fintype.card G.edgeSet = G.edgeFinset.card := by
    rw [edgeFinset, Set.toFinset_card]
  rw [G.adjMatrix_subdivisionGraph R, X_pow_mul_charpoly_fromBlocks_zero_transpose,
    hG.vertexEdgeIncMatrix_mul_transpose R, hcard]

private lemma charpoly_adjMatrix_add_smul_real_comp_sq (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : ℝ) :
    ((G.adjMatrix ℝ + c • 1).charpoly).comp (Polynomial.X ^ 2) =
      ∏ i : Fin (Fintype.card V),
        (Polynomial.X ^ 2 - Polynomial.C (G.adjEigenvalues i + c)) := by
  rw [charpoly_add_smul_one, G.charpoly_adjMatrix_real_eq_prod, Polynomial.prod_comp,
    Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_add]
  ring

/-- Explicit factored characteristic polynomial of `G.subdivisionGraph` over `ℝ` for an `r`-regular
graph `G` with `2 ≤ r` (Cvetković–Doob–Sachs 1980). -/
theorem IsRegularOfDegree.charpoly_subdivisionGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hG : G.IsRegularOfDegree r) (hr : 2 ≤ r) :
    (G.subdivisionGraph.adjMatrix ℝ).charpoly =
      Polynomial.X ^ (G.edgeFinset.card - Fintype.card V) *
        ∏ i : Fin (Fintype.card V),
          (Polynomial.X ^ 2 - Polynomial.C (G.adjEigenvalues i + (r : ℝ))) := by
  have hdeg := G.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : V, G.degree v = Fintype.card V * r := by
    simp [hG.degree_eq]
  have hle : Fintype.card V ≤ G.edgeFinset.card := by
    have : 2 * Fintype.card V ≤ Fintype.card V * r := Nat.mul_comm _ _ ▸ Nat.mul_le_mul_left _ hr
    omega
  have hid := hG.X_pow_mul_charpoly_subdivisionGraph ℝ
  rw [charpoly_adjMatrix_add_smul_real_comp_sq] at hid
  have hpow : (Polynomial.X : ℝ[X]) ^ G.edgeFinset.card =
      Polynomial.X ^ Fintype.card V * Polynomial.X ^ (G.edgeFinset.card - Fintype.card V) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hpow] at hid
  refine mul_left_cancel₀ (pow_ne_zero (Fintype.card V) Polynomial.X_ne_zero) ?_
  rw [hid]
  ring

private lemma nonneg_of_mem_roots_charpoly_self_mul_transpose {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] (C : Matrix m n ℝ) {μ : ℝ} (hμ : μ ∈ (C * Cᵀ).charpoly.roots) :
    0 ≤ μ := by
  have heval : (C * Cᵀ).charpoly.eval μ = 0 :=
    Polynomial.IsRoot.eq_zero (Polynomial.mem_roots'.mp hμ).2
  rw [Matrix.eval_charpoly] at heval
  obtain ⟨x, hx_ne, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr heval
  have hscalar : Matrix.scalar m μ *ᵥ x = μ • x := by
    ext i; simp [Matrix.scalar_apply]
  rw [Matrix.sub_mulVec, hscalar, sub_eq_zero] at hx0
  have hdot : (Cᵀ *ᵥ x) ⬝ᵥ (Cᵀ *ᵥ x) = μ * (x ⬝ᵥ x) := by
    calc (Cᵀ *ᵥ x) ⬝ᵥ (Cᵀ *ᵥ x)
        = (x ᵥ* C) ⬝ᵥ (Cᵀ *ᵥ x) :=
            congrFun (congrArg dotProduct (Matrix.mulVec_transpose C x)) (Cᵀ *ᵥ x)
      _ = x ⬝ᵥ (C *ᵥ (Cᵀ *ᵥ x)) := (Matrix.dotProduct_mulVec x C (Cᵀ *ᵥ x)).symm
      _ = x ⬝ᵥ ((C * Cᵀ) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ (μ • x) := by rw [← hx0]
      _ = μ * (x ⬝ᵥ x) := by simp [dotProduct_smul]
  have hnn : 0 ≤ (Cᵀ *ᵥ x) ⬝ᵥ (Cᵀ *ᵥ x) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hxpos : 0 < x ⬝ᵥ x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx_ne
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  exact nonneg_of_mul_nonneg_left (hdot ▸ hnn) hxpos

/-- For any `r`-regular graph `G` (including `r = 0` and `r = 1`), every real adjacency eigenvalue
satisfies `0 ≤ G.adjEigenvalues i + r`. -/
theorem IsRegularOfDegree.adjEigenvalues_add_degree_nonneg {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hG : G.IsRegularOfDegree r) (i : Fin (Fintype.card V)) :
    0 ≤ G.adjEigenvalues i + (r : ℝ) := by
  have hp : (G.adjMatrix ℝ + (r : ℝ) • 1).charpoly =
      ∏ j : Fin (Fintype.card V),
        (Polynomial.X - Polynomial.C (G.adjEigenvalues j + (r : ℝ))) := by
    rw [charpoly_add_smul_one, G.charpoly_adjMatrix_real_eq_prod, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_add, map_natCast]
    ring
  have hne : (G.adjMatrix ℝ + (r : ℝ) • 1).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  have heval : (G.adjMatrix ℝ + (r : ℝ) • 1).charpoly.eval (G.adjEigenvalues i + (r : ℝ)) = 0 := by
    rw [hp, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hmem : G.adjEigenvalues i + (r : ℝ) ∈
      ((G.vertexEdgeIncMatrix ℝ * (G.vertexEdgeIncMatrix ℝ)ᵀ).charpoly).roots := by
    rw [hG.vertexEdgeIncMatrix_mul_transpose ℝ]
    exact Polynomial.mem_roots hne |>.mpr heval
  exact nonneg_of_mem_roots_charpoly_self_mul_transpose (G.vertexEdgeIncMatrix ℝ) hmem

private lemma sum_abs_roots_X_pow (k : ℕ) :
    (((Polynomial.X : ℝ[X]) ^ k).roots.map abs).sum = 0 := by
  have h := Matrix.sum_map_abs_roots_X_sub_C_pow (0 : ℝ) k
  simpa using h

private lemma sum_abs_roots_prod_X_sq_sub_C {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ((∏ i ∈ s, (Polynomial.X ^ 2 - Polynomial.C (a i))).roots.map abs).sum =
      2 * ∑ i ∈ s, Real.sqrt (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hjt ih =>
    have hj : 0 ≤ a j := ha j (Finset.mem_insert_self j t)
    have ht : ∀ i ∈ t, 0 ≤ a i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hfac : (Polynomial.X : ℝ[X]) ^ 2 - Polynomial.C (a j) =
        (Polynomial.X - Polynomial.C (Real.sqrt (a j))) *
          (Polynomial.X + Polynomial.C (Real.sqrt (a j))) := by
      have hsq : Polynomial.C (a j) = (Polynomial.C (Real.sqrt (a j))) ^ 2 := by
        rw [← map_pow, Real.sq_sqrt hj]
      rw [hsq]
      ring
    have hmon_prod : (∏ i ∈ t, (Polynomial.X ^ 2 - Polynomial.C (a i))).Monic :=
      Polynomial.monic_prod_of_monic t _ fun i _ ↦ by
        simpa [sub_eq_add_neg] using Polynomial.monic_X_pow_add_C (-a i) two_ne_zero
    have hmon_quad : ((Polynomial.X : ℝ[X]) ^ 2 - Polynomial.C (a j)).Monic := by
      simpa [sub_eq_add_neg] using Polynomial.monic_X_pow_add_C (-a j) two_ne_zero
    rw [Finset.prod_insert hjt, Matrix.sum_abs_roots_mul hmon_quad.ne_zero hmon_prod.ne_zero,
      ih ht, Finset.sum_insert hjt]
    have hq_sum : (((Polynomial.X : ℝ[X]) ^ 2 - Polynomial.C (a j)).roots.map abs).sum =
        2 * Real.sqrt (a j) := by
      rw [hfac, Matrix.sum_abs_roots_mul (Polynomial.monic_X_sub_C _).ne_zero
        (Polynomial.monic_X_add_C _).ne_zero]
      have h1 := Matrix.sum_map_abs_roots_X_sub_C_pow (Real.sqrt (a j)) 1
      have h2 := Matrix.sum_map_abs_roots_X_add_C_pow (Real.sqrt (a j)) 1
      simp only [pow_one, Nat.cast_one, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h1 h2
      linarith
    rw [hq_sum]
    ring

/-- **Energy of the subdivision graph of a regular graph** (Cvetković–Doob–Sachs 1980): for any
`r`-regular finite simple graph `G` (for every `r : ℕ`, including `r = 0` and `r = 1`),
`G.subdivisionGraph.energy = 2 * ∑ i, √(G.adjEigenvalues i + r)`. -/
theorem IsRegularOfDegree.energy_subdivisionGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hG : G.IsRegularOfDegree r) :
    G.subdivisionGraph.energy =
      2 * ∑ i : Fin (Fintype.card V), Real.sqrt (G.adjEigenvalues i + (r : ℝ)) := by
  have hid := hG.X_pow_mul_charpoly_subdivisionGraph ℝ
  rw [charpoly_adjMatrix_add_smul_real_comp_sq] at hid
  have hsum_eq := congrArg (fun p : ℝ[X] ↦ (p.roots.map abs).sum) hid
  have hmon_prod :
      (∏ i : Fin (Fintype.card V),
        (Polynomial.X ^ 2 - Polynomial.C (G.adjEigenvalues i + (r : ℝ)))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ by
      simpa [sub_eq_add_neg] using
        Polynomial.monic_X_pow_add_C (-(G.adjEigenvalues i + (r : ℝ))) two_ne_zero
  rw [Matrix.sum_abs_roots_mul (pow_ne_zero _ Polynomial.X_ne_zero)
      (Matrix.charpoly_monic _).ne_zero,
    Matrix.sum_abs_roots_mul hmon_prod.ne_zero (pow_ne_zero _ Polynomial.X_ne_zero),
    sum_abs_roots_X_pow, sum_abs_roots_X_pow, zero_add, add_zero,
    ← Matrix.charpolyEnergy_def, ← G.subdivisionGraph.energy_eq_charpolyEnergy,
    sum_abs_roots_prod_X_sq_sub_C Finset.univ _
      (fun i _ ↦ hG.adjEigenvalues_add_degree_nonneg i)] at hsum_eq
  exact hsum_eq

end RegularSubdivisionSpectrum

/-! ### 5. Concrete Non-Vacuity Witnesses (`S(K₂)` and `S(K₁,₃)`) -/

section ConcreteWitnesses

/-- The subdivision graph of `completeGraph (Fin 2)` (`P₃`) has energy `2 * Real.sqrt 2`. -/
theorem energy_subdivisionGraph_completeGraph_fin_two :
    (completeGraph (Fin 2)).subdivisionGraph.energy = 2 * Real.sqrt 2 := by
  have hreg : (completeGraph (Fin 2)).IsRegularOfDegree 1 := by
    simpa using IsRegularOfDegree.top (V := Fin 2)
  have hchar : ((completeGraph (Fin 2)).adjMatrix ℝ).charpoly = Polynomial.X ^ 2 - 1 := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne]
    ring
  let e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := finCongr (Fintype.card_fin 2).symm
  have hprod := (completeGraph (Fin 2)).charpoly_adjMatrix_real_eq_prod
  have hprod2 : ((completeGraph (Fin 2)).adjMatrix ℝ).charpoly =
      ∏ j : Fin 2,
        (Polynomial.X - Polynomial.C ((completeGraph (Fin 2)).adjEigenvalues (e j))) := by
    rw [hprod]
    exact Fintype.prod_equiv e.symm _ _ fun i ↦ by simp
  rw [Fin.prod_univ_two] at hprod2
  have hle01 : e 0 ≤ e 1 := by
    change (0 : ℕ) ≤ 1; omega
  have hanti := (completeGraph (Fin 2)).adjEigenvalues_antitone hle01
  set a := (completeGraph (Fin 2)).adjEigenvalues (e 0)
  set b := (completeGraph (Fin 2)).adjEigenvalues (e 1)
  have hroots : a = 1 ∧ b = -1 := by
    have heq : (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) =
        Polynomial.X ^ 2 - (1 : ℝ[X]) :=
      hprod2.symm.trans hchar
    have ha_eval : 0 = a ^ 2 - 1 := by
      simpa using congrArg (Polynomial.eval a) heq
    have hb_eval : 0 = b ^ 2 - 1 := by
      simpa using congrArg (Polynomial.eval b) heq
    have h0_eval : a * b = -1 := by
      have h0 := congrArg (Polynomial.eval 0) heq
      simp at h0
      linarith
    rcases sq_eq_one_iff.mp (by linarith : a ^ 2 = 1) with ha | ha <;>
      rcases sq_eq_one_iff.mp (by linarith : b ^ 2 = 1) with hb | hb
    · exfalso; nlinarith
    · exact ⟨ha, hb⟩
    · exfalso; linarith
    · exfalso; nlinarith
  have hsum_eq : ∑ i : Fin (Fintype.card (Fin 2)),
      Real.sqrt ((completeGraph (Fin 2)).adjEigenvalues i + (1 : ℕ)) =
      ∑ j : Fin 2, Real.sqrt ((completeGraph (Fin 2)).adjEigenvalues (e j) + (1 : ℕ)) :=
    Fintype.sum_equiv e.symm _ _ fun i ↦ by simp
  rw [hreg.energy_subdivisionGraph, hsum_eq, Fin.sum_univ_two]
  change 2 * (Real.sqrt (a + (1 : ℕ)) + Real.sqrt (b + (1 : ℕ))) = 2 * Real.sqrt 2
  rw [hroots.1, hroots.2]
  norm_num

/-- `S(K₂)` is not an integral graph because its energy `2 * Real.sqrt 2` is irrational. -/
theorem not_isIntegral_subdivisionGraph_completeGraph_fin_two :
    ¬ (completeGraph (Fin 2)).subdivisionGraph.IsIntegral := by
  intro hint
  rw [isIntegral_iff_forall_adjEigenvalues] at hint
  choose k hk using hint
  have henergy : (completeGraph (Fin 2)).subdivisionGraph.energy =
      ((∑ i, |k i| : ℤ) : ℝ) := by
    rw [energy_def, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hk i, ← Int.cast_abs]
  rw [energy_subdivisionGraph_completeGraph_fin_two] at henergy
  have hsqrt : Real.sqrt 2 = ((∑ i, |k i| : ℤ) : ℝ) / 2 := by linarith
  refine irrational_sqrt_two ⟨((∑ i, |k i| : ℤ) : ℚ) / 2, ?_⟩
  push_cast at hsqrt ⊢
  exact hsqrt.symm

private def clawEdgeEquiv :
    (completeBipartiteGraph (Fin 1) (Fin 3)).edgeSet ≃ Fin 3 where
  toFun e := by
    refine ⟨?_, ?_⟩
    · exact if s(Sum.inl 0, Sum.inr 0) = e.val then 0
        else if s(Sum.inl 0, Sum.inr 1) = e.val then 1 else 2
    · split_ifs <;> omega
  invFun i := ⟨s(Sum.inl 0, Sum.inr i), by simp [completeBipartiteGraph]⟩
  left_inv := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      rcases x with a | i <;> rcases y with b | j
      · simp [completeBipartiteGraph] at he
      · fin_cases a; fin_cases j <;> simp
      · fin_cases i <;> fin_cases b <;> simp [Sym2.eq_swap]
      · simp [completeBipartiteGraph] at he
  right_inv i := by fin_cases i <;> simp

/-- Characteristic polynomial of the subdivision graph of the claw `K₁,₃` (`7` vertices):
`X * (X ^ 2 - 1) ^ 2 * (X ^ 2 - 4)`. -/
theorem charpoly_subdivisionGraph_completeBipartiteGraph_one_three
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin 3)).Adj] :
    ((completeBipartiteGraph (Fin 1) (Fin 3)).subdivisionGraph.adjMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X ^ 2 - 1) ^ 2 * (Polynomial.X ^ 2 - 4) := by
  let G := completeBipartiteGraph (Fin 1) (Fin 3)
  set B := G.vertexEdgeIncMatrix ℝ
  have hreindex : Matrix.reindex (Equiv.sumComm (Fin 1 ⊕ Fin 3) G.edgeSet)
      (Equiv.sumComm (Fin 1 ⊕ Fin 3) G.edgeSet) (G.subdivisionGraph.adjMatrix ℝ) =
      Matrix.fromBlocks 0 Bᵀ B 0 := by
    ext (e | v) (f | w) <;> simp [G.adjMatrix_subdivisionGraph ℝ, B]
  have hchar_eq : (G.subdivisionGraph.adjMatrix ℝ).charpoly =
      (Matrix.fromBlocks 0 Bᵀ B 0).charpoly := by
    rw [← hreindex, Matrix.charpoly_reindex]
  have hschur := X_pow_mul_charpoly_fromBlocks_zero_transpose Bᵀ
  rw [Matrix.transpose_transpose, Fintype.card_congr clawEdgeEquiv, Fintype.card_fin,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hschur
  have hBTB_reindex : Matrix.reindex clawEdgeEquiv clawEdgeEquiv (Bᵀ * B) =
      Matrix.of fun i j : Fin 3 ↦ if i = j then (2 : ℝ) else 1 := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply]
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [B, clawEdgeEquiv, vertexEdgeIncMatrix_apply] <;> norm_num
  have hBTB_char : (Bᵀ * B).charpoly =
      (Polynomial.X - 4) * (Polynomial.X - 1) ^ 2 := by
    rw [← Matrix.charpoly_reindex clawEdgeEquiv, hBTB_reindex, Matrix.charpoly,
      Matrix.det_fin_three]
    simp [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, map_ofNat]
    ring
  have hcomp : ((Bᵀ * B).charpoly).comp (Polynomial.X ^ 2) =
      (Polynomial.X ^ 2 - 4) * (Polynomial.X ^ 2 - 1) ^ 2 := by
    rw [hBTB_char]
    simp [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp]
  refine mul_left_cancel₀ (pow_ne_zero 3 (Polynomial.X_ne_zero (R := ℝ))) ?_
  rw [hchar_eq, hschur, hcomp]
  ring

/-- The subdivision graph of the claw `K₁,₃` is an integral graph (all `7` eigenvalues lie in
`{-2, -1, 0, 1, 2}`). -/
theorem isIntegral_subdivisionGraph_completeBipartiteGraph_one_three
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin 3)).Adj] :
    (completeBipartiteGraph (Fin 1) (Fin 3)).subdivisionGraph.IsIntegral := by
  rw [isIntegral_iff]
  intro r hr
  rw [charpoly_subdivisionGraph_completeBipartiteGraph_one_three] at hr
  have heval : r * (r ^ 2 - 1) ^ 2 * (r ^ 2 - 4) = 0 := by
    simpa using (Polynomial.mem_roots'.mp hr).2.eq_zero
  have hfac : r = 0 ∨ r = 1 ∨ r = -1 ∨ r = 2 ∨ r = -2 := by
    rcases mul_eq_zero.mp heval with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl h1
      · have hsq : r ^ 2 = 1 := by linarith [sq_eq_zero_iff.mp h2]
        rcases sq_eq_one_iff.mp hsq with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
    · have hsq : (r - 2) * (r + 2) = 0 := by linarith
      rcases mul_eq_zero.mp hsq with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))
  rcases hfac with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨-1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨-2, by norm_num⟩

end ConcreteWitnesses

end SimpleGraph
