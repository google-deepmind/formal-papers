/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import PaperLib.Combinatorics.SpectralGraph.CaoHong
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-!
# Adjacency Least Eigenvalue Spectral Extensions, Cauchy Interlacing, and Line Graph Bound

Building on `SimpleGraph.adjMinEigenvalue` and its foundational Rayleigh/bipartite theory from
`PaperLib.Combinatorics.SpectralGraph.CaoHong`, this module establishes additional symmetric
matrix and graph least-eigenvalue characterizations (empty/zero matrix identities, ascending
eigenvalue index, spectrum membership, Rayleigh upper-bound and equality criteria, `-1` edge bound,
edgeless characterization, and complete-graph formula `λ_min(K_n) = -1`), proves Cauchy eigenvalue
interlacing and `λ_min`-monotonicity for graph embeddings `H ↪g G`, and proves the Hoffman–Sachs
lower bound `-2 ≤ G.lineGraph.adjMinEigenvalue` via the vertex-edge incidence matrix Gram identity
together with concrete `[Nontrivial]` sharpness and non-line-graph separation witnesses.

## Main declarations

- **Symmetric matrix minimum eigenvalue extensions (`Matrix.IsSymm`)**:
  `Matrix.IsSymm.minEigenvalue_isEmpty`, `Matrix.IsSymm.minEigenvalue_zero`,
  `Matrix.IsSymm.minEigenvalue_eq_eigenvaluesInc_zero`.
- **Adjacency least eigenvalue, spectral membership, and Rayleigh extensions (`SimpleGraph`)**:
  `SimpleGraph.adjMinEigenvalue_eq_eigenvaluesInc_zero`,
  `SimpleGraph.adjMinEigenvalue_mem_spectrumMultiset`,
  `SimpleGraph.adjMinEigenvalue_le_of_mulVec_eq_smul`,
  `SimpleGraph.adjMinEigenvalue_le_of_mem_spectrumMultiset`,
  `SimpleGraph.adjMinEigenvalue_le_of_dotProduct_mulVec`,
  `SimpleGraph.mulVec_eq_adjMinEigenvalue_smul_of_dotProduct`,
  `SimpleGraph.mem_eigenspace_adjMinEigenvalue_iff_dotProduct`,
  `SimpleGraph.adjMinEigenvalue_le_neg_one_of_adj`,
  `SimpleGraph.adjMinEigenvalue_eq_zero_iff`,
  `SimpleGraph.adjMinEigenvalue_top`,
  `SimpleGraph.Colorable.adjMinEigenvalue_eq_neg_adjSpectralRadius`.
- **Embedding Cauchy interlacing and line-graph `-2` bound (`SimpleGraph`)**:
  `SimpleGraph.Embedding.adjMatrix_eq_submatrix`,
  `SimpleGraph.Embedding.interlaces_adjMatrix`,
  `SimpleGraph.Embedding.adjMinEigenvalue_le`,
  `SimpleGraph.incMatrix_edgeSet_transpose_mul_self`,
  `SimpleGraph.sum_sq_sum_incident_eq_lineGraph_quadForm`,
  `SimpleGraph.neg_two_le_adjMinEigenvalue_lineGraph`,
  `SimpleGraph.isEmpty_embedding_lineGraph_of_adjMinEigenvalue_lt_neg_two`,
  `SimpleGraph.isEmpty_iso_lineGraph_of_adjMinEigenvalue_lt_neg_two`.
- **Concrete `[Nontrivial]` witnesses (`SimpleGraph`)**:
  `SimpleGraph.adjMinEigenvalue_top_fin_three`,
  `SimpleGraph.lineGraphCycleGraphFourIso`,
  `SimpleGraph.adjMinEigenvalue_lineGraph_cycleGraph_four`,
  `SimpleGraph.adjMinEigenvalue_completeBipartiteGraph_fin_one_three`,
  `SimpleGraph.neg_two_lt_adjMinEigenvalue_completeBipartiteGraph_fin_one_three`,
  `SimpleGraph.adjMinEigenvalue_completeBipartiteGraph_fin_one_five`,
  `SimpleGraph.adjMinEigenvalue_completeBipartiteGraph_fin_one_five_lt_neg_two`,
  `SimpleGraph.isEmpty_embedding_completeBipartiteGraph_fin_one_five_lineGraph`,
  `SimpleGraph.isEmpty_iso_completeBipartiteGraph_fin_one_five_lineGraph`.

## References

* Domingos M. Cardoso, Inês Serôdio Costa, Rui Duarte, *Sharp bounds on the least eigenvalue of
  a graph determined from edge clique partitions*, arXiv:2201.01224 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open scoped Matrix

/-! ### 1. Symmetric Matrix Minimum Eigenvalue Extensions -/

namespace Matrix

section IsSymmMinEigenvalue

variable {V : Type*} [Fintype V] {A : Matrix V V ℝ}

private lemma IsSymm.minEigenvalue_congr {A B : Matrix V V ℝ} (h : A = B)
    (hA : A.IsSymm) (hB : B.IsSymm) :
    hA.minEigenvalue = hB.minEigenvalue := by
  subst h; rfl

/-- On an empty index type, the smallest eigenvalue of any real symmetric matrix is `0`. -/
@[simp]
theorem IsSymm.minEigenvalue_isEmpty [IsEmpty V] (hA : A.IsSymm) :
    hA.minEigenvalue = 0 := by
  rw [IsSymm.minEigenvalue_def, Set.range_eq_empty, Real.sInf_empty]

/-- The smallest eigenvalue of the zero matrix on any finite index type is `0`. -/
@[simp]
theorem IsSymm.minEigenvalue_zero (hA : (0 : Matrix V V ℝ).IsSymm) :
    hA.minEigenvalue = 0 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact hA.minEigenvalue_isEmpty
  · refine le_antisymm ?_ (hA.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by simp)
    obtain ⟨v, hv1, _⟩ := hA.exists_unit_eigenvector_minEigenvalue
    have h := hA.minEigenvalue_mul_dotProduct_le v
    simpa [hv1] using h

/-- On a nonempty finite index type, `hA.minEigenvalue` equals the leading entry
`eigenvaluesInc 0` of the ascending real eigenvalue tuple. -/
theorem IsSymm.minEigenvalue_eq_eigenvaluesInc_zero [DecidableEq V] [Nonempty V] (hA : A.IsSymm) :
    hA.minEigenvalue = (isHermitian_iff_isSymm.mpr hA).eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by
  rw [hA.minEigenvalue_eq_eigenvalues₀_last, IsHermitian.eigenvaluesInc_def]
  congr 1

end IsSymmMinEigenvalue

end Matrix

/-! ### 2. Adjacency Least Eigenvalue Spectral Membership and Rayleigh Extensions -/

namespace SimpleGraph

private lemma adjMatrix_eq_of_eq {V : Type*} {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H = G) :
    H.adjMatrix ℝ = G.adjMatrix ℝ := by
  ext i j
  simp only [adjMatrix_apply, hHG]

section BasicAndRayleigh

variable {V : Type*} [Fintype V]

/-- On a nonempty finite vertex type, `G.adjMinEigenvalue` equals the leading ascending eigenvalue
`G.isHermitian_adjMatrix_real.eigenvaluesInc ⟨0, Fintype.card_pos⟩`. -/
theorem adjMinEigenvalue_eq_eigenvaluesInc_zero [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.adjMinEigenvalue = G.isHermitian_adjMatrix_real.eigenvaluesInc ⟨0, Fintype.card_pos⟩ :=
  (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue_eq_eigenvaluesInc_zero

/-- On a nonempty finite vertex type, `G.adjMinEigenvalue` belongs to `G.spectrumMultiset`. -/
theorem adjMinEigenvalue_mem_spectrumMultiset [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.adjMinEigenvalue ∈ G.spectrumMultiset := by
  rw [adjMinEigenvalue_eq_adjEigenvalues_last, spectrumMultiset_eq_map_adjEigenvalues]
  exact Multiset.mem_map_of_mem _ (Finset.mem_def.mp (Finset.mem_univ _))

/-- Any real eigenvalue `μ` of `G.adjMatrix ℝ` with a nonzero real eigenvector satisfies
`G.adjMinEigenvalue ≤ μ`. -/
theorem adjMinEigenvalue_le_of_mulVec_eq_smul {G : SimpleGraph V} [DecidableRel G.Adj] {μ : ℝ}
    {v : V → ℝ} (hv : v ≠ 0) (heig : G.adjMatrix ℝ *ᵥ v = μ • v) :
    G.adjMinEigenvalue ≤ μ :=
  ((G.isSymm_adjMatrix (α := ℝ)).eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).1

/-- Every element `μ ∈ G.spectrumMultiset` satisfies `G.adjMinEigenvalue ≤ μ`. -/
theorem adjMinEigenvalue_le_of_mem_spectrumMultiset [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {μ : ℝ} (hμ : μ ∈ G.spectrumMultiset) :
    G.adjMinEigenvalue ≤ μ := by
  obtain ⟨v, hv, heig⟩ := (G.mem_spectrumMultiset_iff_exists_eigenvector μ).mp hμ
  exact G.adjMinEigenvalue_le_of_mulVec_eq_smul hv ((G.mem_eigenspace_iff μ v).mp heig)

/-- Rayleigh upper bound on `SimpleGraph.adjMinEigenvalue`: if `c ≠ 0` satisfies
`c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c) ≤ r * (c ⬝ᵥ c)`, then `G.adjMinEigenvalue ≤ r`. -/
theorem adjMinEigenvalue_le_of_dotProduct_mulVec {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → ℝ} (hc : c ≠ 0) {r : ℝ} (hcr : c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c) ≤ r * (c ⬝ᵥ c)) :
    G.adjMinEigenvalue ≤ r := by
  have hc_pos : 0 < c ⬝ᵥ c := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := c)).mpr hc
  exact le_of_mul_le_mul_right ((G.adjMinEigenvalue_mul_dotProduct_le c).trans hcr) hc_pos

/-- Equality in the Rayleigh lower bound for `G.adjMatrix ℝ` implies that `v` is an eigenvector for
`G.adjMinEigenvalue`. -/
theorem mulVec_eq_adjMinEigenvalue_smul_of_dotProduct {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V → ℝ} (hv : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = G.adjMinEigenvalue * (v ⬝ᵥ v)) :
    G.adjMatrix ℝ *ᵥ v = G.adjMinEigenvalue • v :=
  (G.isSymm_adjMatrix (α := ℝ)).mulVec_eq_minEigenvalue_smul_of_dotProduct hv

/-- Variational characterization of the least eigenspace `G.eigenspace G.adjMinEigenvalue`:
`v ∈ G.eigenspace G.adjMinEigenvalue ↔ v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = G.adjMinEigenvalue * (v ⬝ᵥ v)`.
-/
theorem mem_eigenspace_adjMinEigenvalue_iff_dotProduct [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V → ℝ) :
    v ∈ G.eigenspace G.adjMinEigenvalue ↔
      v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = G.adjMinEigenvalue * (v ⬝ᵥ v) := by
  rw [mem_eigenspace_iff]
  refine ⟨fun h ↦ by rw [h, dotProduct_smul, smul_eq_mul],
    fun h ↦ G.mulVec_eq_adjMinEigenvalue_smul_of_dotProduct h⟩

end BasicAndRayleigh

/-! ### 3. Edge Bound, Edgeless Characterization, Complete Graphs, and `2`-Colorable Graphs -/

section SignCompleteBipartite

variable {V : Type*} [Fintype V]

/-- Any finite simple graph containing at least one edge `G.Adj u v` satisfies
`G.adjMinEigenvalue ≤ -1`. -/
theorem adjMinEigenvalue_le_neg_one_of_adj {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (h : G.Adj u v) :
    G.adjMinEigenvalue ≤ -1 := by
  classical
  let c : V → ℝ := Pi.single u 1 - Pi.single v 1
  have huv : u ≠ v := h.ne
  have hsingle (a : V) (w : V → ℝ) : Pi.single a (1 : ℝ) ⬝ᵥ w = w a := by
    rw [dotProduct_comm, dotProduct_single, mul_one]
  have hdot : c ⬝ᵥ c = 2 := by
    simp only [c, sub_dotProduct, hsingle, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne huv, Pi.single_eq_of_ne huv.symm]
    norm_num
  have hquad : c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c) = -2 := by
    simp only [c, Matrix.mulVec_sub, Matrix.mulVec_single_one, sub_dotProduct, hsingle,
      Pi.sub_apply, Matrix.col_apply, adjMatrix_apply, G.loopless.irrefl, h, h.symm, ↓reduceIte]
    norm_num
  have hray := G.adjMinEigenvalue_mul_dotProduct_le c
  rw [hdot, hquad] at hray
  linarith

/-- A finite simple graph has adjacency least eigenvalue `0` if and only if it is edgeless
(`G = ⊥`). -/
theorem adjMinEigenvalue_eq_zero_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjMinEigenvalue = 0 ↔ G = ⊥ := by
  refine ⟨fun h0 ↦ ?_, fun hbot ↦ ?_⟩
  · ext u v
    simp only [bot_adj, iff_false]
    intro hadj
    linarith [G.adjMinEigenvalue_le_neg_one_of_adj hadj]
  · rw [adjMinEigenvalue_def,
      Matrix.IsSymm.minEigenvalue_congr (adjMatrix_eq_of_eq hbot) _
        (⊥ : SimpleGraph V).isSymm_adjMatrix,
      ← adjMinEigenvalue_def, adjMinEigenvalue_bot]

/-- The complete graph `⊤ : SimpleGraph V` on any nontrivial finite vertex type (`|V| ≥ 2`) has
adjacency least eigenvalue `-1`. -/
theorem adjMinEigenvalue_top [Nontrivial V] [DecidableRel (⊤ : SimpleGraph V).Adj] :
    (⊤ : SimpleGraph V).adjMinEigenvalue = -1 := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hadj : (⊤ : SimpleGraph V).Adj u v := by simp [huv]
  refine le_antisymm ((⊤ : SimpleGraph V).adjMinEigenvalue_le_neg_one_of_adj hadj) ?_
  refine (⊤ : SimpleGraph V).le_adjMinEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
  have hrow (x : V) : ((⊤ : SimpleGraph V).adjMatrix ℝ *ᵥ c) x + c x = ∑ y : V, c y := by
    classical
    have hcx : c x = ∑ y : V, if x = y then c y else 0 := by simp
    change (∑ y : V, (⊤ : SimpleGraph V).adjMatrix ℝ x y * c y) + c x = ∑ y : V, c y
    rw [hcx, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp [adjMatrix_apply]
    · simp [adjMatrix_apply, hxy]
  have hid : c ⬝ᵥ ((⊤ : SimpleGraph V).adjMatrix ℝ *ᵥ c) + c ⬝ᵥ c = (∑ x : V, c x) ^ 2 := by
    rw [dotProduct, dotProduct, ← Finset.sum_add_distrib, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_add, hrow x]
  nlinarith [sq_nonneg (∑ x : V, c x)]

/-- For any `2`-colorable (bipartite) finite simple graph `G`, its adjacency least eigenvalue
equals `-G.adjSpectralRadius`. -/
theorem Colorable.adjMinEigenvalue_eq_neg_adjSpectralRadius {G : SimpleGraph V}
    [DecidableRel G.Adj] (hc : G.Colorable 2) :
    G.adjMinEigenvalue = -G.adjSpectralRadius :=
  IsBipartite.adjMinEigenvalue_eq_neg_adjSpectralRadius hc

end SignCompleteBipartite

/-! ### 4. Embedding Cauchy Interlacing and Monotonicity -/

section InducedInterlacing

private lemma interlaces_congr_left {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {B₁ B₂ : Matrix m m ℝ} {A : Matrix n n ℝ}
    (h : B₁ = B₂) (hB₁ : B₁.IsHermitian) (hB₂ : B₂.IsHermitian) (hA : A.IsHermitian) :
    Matrix.Interlaces hB₁ hA ↔ Matrix.Interlaces hB₂ hA := by
  subst h; rfl

/-- Over any semiring `R`, the adjacency matrix of an embedded (induced) subgraph `f : H ↪g G`
equals the principal submatrix `(G.adjMatrix R).submatrix f.toEmbedding f.toEmbedding`. -/
theorem Embedding.adjMatrix_eq_submatrix {V W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (f : H ↪g G) (R : Type*) [Semiring R] :
    H.adjMatrix R = (G.adjMatrix R).submatrix f.toEmbedding f.toEmbedding := by
  ext u v
  simp [adjMatrix_apply, f.map_adj_iff]

/-- **Cauchy eigenvalue interlacing for graph embeddings**: for any graph embedding `f : H ↪g G`
between finite simple graphs, the real adjacency eigenvalues of `H` interlace those of `G`. -/
private theorem Embedding.interlaces_adjMatrix {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {H : SimpleGraph W} {G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (f : H ↪g G) :
    Matrix.Interlaces H.isHermitian_adjMatrix_real G.isHermitian_adjMatrix_real :=
  (interlaces_congr_left (f.adjMatrix_eq_submatrix ℝ) H.isHermitian_adjMatrix_real
    (G.isHermitian_adjMatrix_real.submatrix f.toEmbedding) G.isHermitian_adjMatrix_real).mpr
    (Matrix.Interlaces.submatrix G.isHermitian_adjMatrix_real f.toEmbedding)

/-- Monotonicity of `SimpleGraph.adjMinEigenvalue` under graph embeddings on nonempty vertex sets:
if `f : H ↪g G` and `W` is nonempty, then `G.adjMinEigenvalue ≤ H.adjMinEigenvalue`. -/
theorem Embedding.adjMinEigenvalue_le {V W : Type*} [Fintype V] [Fintype W] [Nonempty W]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (f : H ↪g G) :
    G.adjMinEigenvalue ≤ H.adjMinEigenvalue := by
  classical
  have : Nonempty V := ‹Nonempty W›.map f
  rw [G.adjMinEigenvalue_eq_eigenvaluesInc_zero, H.adjMinEigenvalue_eq_eigenvaluesInc_zero]
  exact f.interlaces_adjMatrix.le_eigenvaluesInc ⟨0, Fintype.card_pos⟩

end InducedInterlacing

/-! ### 5. Line Graph `-2` Lower Bound via Vertex-Edge Incidence Gram Identity -/

section LineGraphLowerBound

private lemma card_common_vertices_edgeSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.lineGraph.Adj] (e₁ e₂ : G.edgeSet) :
    (Finset.univ.filter fun v : V ↦ v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)).card =
      if e₁ = e₂ then 2 else if G.lineGraph.Adj e₁ e₂ then 1 else 0 := by
  split_ifs with heq hadj
  · subst heq
    obtain ⟨⟨x, y⟩, hxy⟩ := e₁
    have hne : x ≠ y := (G.mem_edgeSet.mp hxy).ne
    have hfilt :
        (Finset.univ.filter fun v : V ↦ v ∈ s(x, y) ∧ v ∈ s(x, y)) = ({x, y} : Finset V) := by
      ext v; simp [Sym2.mem_iff]
    rw [hfilt, Finset.card_pair hne]
  · obtain ⟨-, v₀, hv₁, hv₂⟩ := G.lineGraph_adj_iff_exists.mp hadj
    refine le_antisymm ?_
      (Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₁, hv₂⟩⟩)
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    by_contra hab
    obtain ⟨-, ha₁, ha₂⟩ := Finset.mem_filter.mp ha
    obtain ⟨-, hb₁, hb₂⟩ := Finset.mem_filter.mp hb
    have hsym₁ : (e₁ : Sym2 V) = s(a, b) := by
      obtain ⟨⟨x, y⟩, _⟩ := e₁
      simp only [Sym2.mem_iff] at ha₁ hb₁
      rw [Sym2.eq_iff]
      rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl
      exacts [absurd rfl hab, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, absurd rfl hab]
    have hsym₂ : (e₂ : Sym2 V) = s(a, b) := by
      obtain ⟨⟨x, y⟩, _⟩ := e₂
      simp only [Sym2.mem_iff] at ha₂ hb₂
      rw [Sym2.eq_iff]
      rcases ha₂ with rfl | rfl <;> rcases hb₂ with rfl | rfl
      exacts [absurd rfl hab, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, absurd rfl hab]
    exact heq (Subtype.ext (hsym₁.trans hsym₂.symm))
  · refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_)
    obtain ⟨-, hv₁, hv₂⟩ := Finset.mem_filter.mp hv
    exact hadj (G.lineGraph_adj_iff_exists.mpr ⟨heq, v, hv₁, hv₂⟩)

/-- **Vertex-edge incidence Gram identity**: over any semiring `R`, restricting the columns of
`G.incMatrix R` to `G.edgeSet` gives `Bᵀ * B = G.lineGraph.adjMatrix R + 2 • 1`. -/
theorem incMatrix_edgeSet_transpose_mul_self {V R : Type*} [Fintype V] [DecidableEq V]
    [Semiring R] (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj] :
    ((G.incMatrix R).submatrix id (Subtype.val : G.edgeSet → Sym2 V))ᵀ *
        (G.incMatrix R).submatrix id (Subtype.val : G.edgeSet → Sym2 V) =
      G.lineGraph.adjMatrix R + (2 : ℕ) • (1 : Matrix G.edgeSet G.edgeSet R) := by
  ext e₁ e₂
  have hmem (v : V) (e : G.edgeSet) : (e : Sym2 V) ∈ G.incidenceSet v ↔ v ∈ (e : Sym2 V) := by
    simp [incidenceSet, e.property]
  have lhs_eq :
      (((G.incMatrix R).submatrix id (Subtype.val : G.edgeSet → Sym2 V))ᵀ *
          (G.incMatrix R).submatrix id (Subtype.val : G.edgeSet → Sym2 V)) e₁ e₂ =
        ((Finset.univ.filter fun v : V ↦ v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)).card : R) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      incMatrix_apply', hmem, ite_mul, one_mul, zero_mul, ← ite_and]
    simp [Finset.sum_boole]
  rw [lhs_eq, card_common_vertices_edgeSet e₁ e₂, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply]
  by_cases heq : e₁ = e₂
  · subst heq
    simp [adjMatrix_apply]
  · by_cases hadj : G.lineGraph.Adj e₁ e₂ <;> simp [heq, hadj, adjMatrix_apply]

/-- Real quadratic-form incidence identity for `G.lineGraph`:
`∑ v : V, (∑ e : G.edgeSet, if v ∈ (e : Sym2 V) then c e else 0) ^ 2 =
  c ⬝ᵥ (G.lineGraph.adjMatrix ℝ *ᵥ c) + 2 * (c ⬝ᵥ c)`. -/
theorem sum_sq_sum_incident_eq_lineGraph_quadForm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.lineGraph.Adj]
    (c : G.edgeSet → ℝ) :
    ∑ v : V, (∑ e : G.edgeSet, if v ∈ (e : Sym2 V) then c e else 0) ^ 2 =
      c ⬝ᵥ (G.lineGraph.adjMatrix ℝ *ᵥ c) + 2 * (c ⬝ᵥ c) := by
  classical
  let B : Matrix V G.edgeSet ℝ := (G.incMatrix ℝ).submatrix id Subtype.val
  have hBc (v : V) : (B *ᵥ c) v = ∑ e : G.edgeSet, if v ∈ (e : Sym2 V) then c e else 0 := by
    simp only [B, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, incMatrix_apply']
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hmem : (e : Sym2 V) ∈ G.incidenceSet v ↔ v ∈ (e : Sym2 V) := by
        simp [incidenceSet, e.property]
    simp [hmem]
  have hgram : (B *ᵥ c) ⬝ᵥ (B *ᵥ c) = c ⬝ᵥ ((Bᵀ * B) *ᵥ c) := by
    symm
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  calc
    ∑ v : V, (∑ e : G.edgeSet, if v ∈ (e : Sym2 V) then c e else 0) ^ 2
        = (B *ᵥ c) ⬝ᵥ (B *ᵥ c) := by simp [dotProduct, sq, hBc]
    _ = c ⬝ᵥ ((Bᵀ * B) *ᵥ c) := hgram
    _ = c ⬝ᵥ (G.lineGraph.adjMatrix ℝ *ᵥ c) + 2 * (c ⬝ᵥ c) := by
          rw [G.incMatrix_edgeSet_transpose_mul_self (R := ℝ), Matrix.add_mulVec, dotProduct_add,
            Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, nsmul_eq_mul, Nat.cast_ofNat]

/-- **Hoffman–Sachs line graph lower bound**: the adjacency least eigenvalue of the line graph of
any finite simple graph is at least `-2`. -/
theorem neg_two_le_adjMinEigenvalue_lineGraph {V : Type*} [Finite V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.lineGraph.Adj] :
    -2 ≤ G.lineGraph.adjMinEigenvalue := by
  cases nonempty_fintype V
  classical
  rcases isEmpty_or_nonempty G.edgeSet with hE | hE
  · rw [adjMinEigenvalue_isEmpty]
    norm_num
  · refine G.lineGraph.le_adjMinEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    have hnn : 0 ≤ ∑ v : V, (∑ e : G.edgeSet, if v ∈ (e : Sym2 V) then c e else 0) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [G.sum_sq_sum_incident_eq_lineGraph_quadForm c]

/-- **Spectral obstruction to embedding into a line graph**: if a nonempty finite simple graph `H`
satisfies `H.adjMinEigenvalue < -2`, then `H` admits no graph embedding into `G.lineGraph` for any
finite simple graph `G`. -/
theorem isEmpty_embedding_lineGraph_of_adjMinEigenvalue_lt_neg_two
    {V W : Type*} [Fintype V] [Nonempty V] [Finite W]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hH : H.adjMinEigenvalue < -2)
    (G : SimpleGraph W) :
    IsEmpty (H ↪g G.lineGraph) := by
  cases nonempty_fintype W
  classical
  exact ⟨fun f ↦ not_le_of_gt hH
    ((neg_two_le_adjMinEigenvalue_lineGraph G).trans f.adjMinEigenvalue_le)⟩

/-- **Spectral obstruction to being a line graph**: if a finite simple graph `H` satisfies
`H.adjMinEigenvalue < -2`, then `H` is not isomorphic to `G.lineGraph` for any finite simple graph
`G`. -/
theorem isEmpty_iso_lineGraph_of_adjMinEigenvalue_lt_neg_two
    {V W : Type*} [Fintype V] [Finite W]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hH : H.adjMinEigenvalue < -2)
    (G : SimpleGraph W) :
    IsEmpty (H ≃g G.lineGraph) := by
  cases nonempty_fintype W
  classical
  exact ⟨fun e ↦ not_le_of_gt hH
    (by rw [e.adjMinEigenvalue_eq]; exact neg_two_le_adjMinEigenvalue_lineGraph G)⟩

end LineGraphLowerBound

/-! ### 6. Concrete `[Nontrivial]` Sharpness and Separation Witnesses -/

section Witnesses

/-- On `Fin 3`, the complete graph `⊤` (`K₃`) has adjacency least eigenvalue `-1`. -/
theorem adjMinEigenvalue_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).adjMinEigenvalue = -1 :=
  adjMinEigenvalue_top

private def cycleGraphFourIsoCompleteBipartite :
    cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2) where
  toFun
    | 0 => .inl 0
    | 1 => .inr 0
    | 2 => .inl 1
    | 3 => .inr 1
  invFun
    | .inl 0 => 0
    | .inr 0 => 1
    | .inl 1 => 2
    | .inr 1 => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv y := by rcases y with a | a <;> fin_cases a <;> rfl
  map_rel_iff' {x y} := by
    fin_cases x <;> fin_cases y <;>
      (dsimp only; rw [completeBipartiteGraph_adj]; decide)

/-- Explicit graph isomorphism `(cycleGraph 4).lineGraph ≃g cycleGraph 4` identifying the `i`-th
edge `{i, i + 1}` of `C₄` with vertex `i`. -/
def lineGraphCycleGraphFourIso :
    (cycleGraph 4).lineGraph ≃g cycleGraph 4 :=
  SimpleGraph.Iso.symm
    { toFun i := ⟨s(i, i + 1), by fin_cases i <;> decide⟩
      invFun e :=
        if (0 : Fin 4) ∈ (e : Sym2 (Fin 4)) ∧ (1 : Fin 4) ∈ (e : Sym2 (Fin 4)) then 0
        else if (1 : Fin 4) ∈ (e : Sym2 (Fin 4)) ∧ (2 : Fin 4) ∈ (e : Sym2 (Fin 4)) then 1
        else if (2 : Fin 4) ∈ (e : Sym2 (Fin 4)) ∧ (3 : Fin 4) ∈ (e : Sym2 (Fin 4)) then 2
        else 3
      left_inv i := by
        fin_cases i <;> dsimp only <;> simp [Sym2.mem_iff]
      right_inv := by
        rintro ⟨⟨a, b⟩, hab⟩
        rw [mem_edgeSet] at hab
        refine Subtype.ext ?_
        fin_cases a <;> fin_cases b
        · exact absurd hab (by decide)
        · dsimp only; simp [Sym2.mem_iff]
        · exact absurd hab (by decide)
        · dsimp only; simp only [Sym2.mem_iff]; exact Sym2.eq_swap
        · dsimp only; simp only [Sym2.mem_iff]; exact Sym2.eq_swap
        · exact absurd hab (by decide)
        · dsimp only; simp [Sym2.mem_iff]
        · exact absurd hab (by decide)
        · exact absurd hab (by decide)
        · dsimp only; simp only [Sym2.mem_iff]; exact Sym2.eq_swap
        · exact absurd hab (by decide)
        · dsimp only; simp [Sym2.mem_iff]
        · dsimp only; simp [Sym2.mem_iff]
        · exact absurd hab (by decide)
        · dsimp only; simp only [Sym2.mem_iff]; exact Sym2.eq_swap
        · exact absurd hab (by decide)
      map_rel_iff' {i j} := by
        rw [lineGraph_adj_iff_exists]
        fin_cases i <;> fin_cases j <;> decide }

/-- Sharpness witness for `neg_two_le_adjMinEigenvalue_lineGraph`: the line graph
`(cycleGraph 4).lineGraph` attains adjacency least eigenvalue `-2`. -/
theorem adjMinEigenvalue_lineGraph_cycleGraph_four
    (d : DecidableRel (cycleGraph 4).lineGraph.Adj) :
    @adjMinEigenvalue _ _ (cycleGraph 4).lineGraph d = -2 := by
  classical
  exact (adjMinEigenvalue_congr d (Classical.decRel _)).trans
    ((@Iso.adjMinEigenvalue_eq _ _ _ _ _ _ (Classical.decRel _) (Classical.decRel _)
        lineGraphCycleGraphFourIso).trans
      ((@Iso.adjMinEigenvalue_eq _ _ _ _ _ _ (Classical.decRel _) (Classical.decRel _)
          cycleGraphFourIsoCompleteBipartite).trans
        (by convert adjMinEigenvalue_completeBipartiteGraph_fin_two_two)))

/-- The claw `completeBipartiteGraph (Fin 1) (Fin 3)` (`K_{1, 3}`) has adjacency least eigenvalue
`-√3`. -/
theorem adjMinEigenvalue_completeBipartiteGraph_fin_one_three
    (d : DecidableRel (completeBipartiteGraph (Fin 1) (Fin 3)).Adj) :
    @adjMinEigenvalue _ _ (completeBipartiteGraph (Fin 1) (Fin 3)) d = -Real.sqrt 3 := by
  rw [@adjMinEigenvalue_completeBipartiteGraph_fin 1 3 d]
  norm_num

/-- Although `K_{1, 3}` is a forbidden induced subgraph for line graphs, its adjacency least
eigenvalue `-√3` strictly exceeds `-2`. -/
theorem neg_two_lt_adjMinEigenvalue_completeBipartiteGraph_fin_one_three
    (d : DecidableRel (completeBipartiteGraph (Fin 1) (Fin 3)).Adj) :
    -2 < @adjMinEigenvalue _ _ (completeBipartiteGraph (Fin 1) (Fin 3)) d := by
  rw [adjMinEigenvalue_completeBipartiteGraph_fin_one_three d, neg_lt_neg_iff,
    ← Real.sqrt_mul_self (zero_le_two : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- The star `completeBipartiteGraph (Fin 1) (Fin 5)` (`K_{1, 5}`) has adjacency least eigenvalue
`-√5`. -/
theorem adjMinEigenvalue_completeBipartiteGraph_fin_one_five
    (d : DecidableRel (completeBipartiteGraph (Fin 1) (Fin 5)).Adj) :
    @adjMinEigenvalue _ _ (completeBipartiteGraph (Fin 1) (Fin 5)) d = -Real.sqrt 5 := by
  rw [@adjMinEigenvalue_completeBipartiteGraph_fin 1 5 d]
  norm_num

/-- Separation witness: `completeBipartiteGraph (Fin 1) (Fin 5)` (`K_{1, 5}`) satisfies
`adjMinEigenvalue < -2`. -/
theorem adjMinEigenvalue_completeBipartiteGraph_fin_one_five_lt_neg_two
    (d : DecidableRel (completeBipartiteGraph (Fin 1) (Fin 5)).Adj) :
    @adjMinEigenvalue _ _ (completeBipartiteGraph (Fin 1) (Fin 5)) d < -2 := by
  rw [adjMinEigenvalue_completeBipartiteGraph_fin_one_five d, neg_lt_neg_iff,
    ← Real.sqrt_mul_self (zero_le_two : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- No line graph of a finite simple graph contains `K_{1, 5}` as an induced subgraph. -/
theorem isEmpty_embedding_completeBipartiteGraph_fin_one_five_lineGraph
    {W : Type*} [Finite W] (G : SimpleGraph W) :
    IsEmpty (completeBipartiteGraph (Fin 1) (Fin 5) ↪g G.lineGraph) := by
  classical
  exact isEmpty_embedding_lineGraph_of_adjMinEigenvalue_lt_neg_two
    (adjMinEigenvalue_completeBipartiteGraph_fin_one_five_lt_neg_two _) G

/-- `K_{1, 5}` is not isomorphic to the line graph of any finite simple graph. -/
theorem isEmpty_iso_completeBipartiteGraph_fin_one_five_lineGraph
    {W : Type*} [Finite W] (G : SimpleGraph W) :
    IsEmpty (completeBipartiteGraph (Fin 1) (Fin 5) ≃g G.lineGraph) := by
  classical
  exact isEmpty_iso_lineGraph_of_adjMinEigenvalue_lt_neg_two
    (adjMinEigenvalue_completeBipartiteGraph_fin_one_five_lt_neg_two _) G

end Witnesses

end SimpleGraph
