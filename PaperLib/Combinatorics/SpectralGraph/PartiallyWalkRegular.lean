/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.Basic
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SpectralGraph.WalkEntropy

import PaperLib.Analysis.Matrix.HermitianSpectralCount

/-!
# Partially Walk-Regular Graphs, Polynomial Trace Equivalence, and Graph Families

This module develops $k$-partially walk-regular finite simple graphs
(`SimpleGraph.IsWalkRegularUpTo`), polynomial diagonal constancy and spectral trace
equivalences, canonical graph families (Kneser graphs, cycles, generalized Petersen graphs
$\mathrm{GP}(n, k)$ and full walk-regularity of $\mathrm{GP}(5, 2)$, $\mathrm{GP}(8, 3)$, and
$\mathrm{GP}(10, 2)$), and strict hierarchy separation witnesses between levels $k = 1, 2, 3$:

1. **Definition and Core API**: `G.IsWalkRegularUpTo k` requires closed walks of every
   length `ℓ ≤ k` to have vertex-independent counts. It holds unconditionally for `k ≤ 1`,
   specializes at `k = 2` to regularity (`G.IsRegularOfDegree d`), extends to `k = 3` for
   triangle-free regular graphs (`G.CliqueFree 3`), is monotonic in `k`, invariant under graph
   isomorphisms, and converges to full walk-regularity (`G.IsWalkRegular`) across all `k : ℕ`.
2. **Polynomial Diagonal Constancy and Trace Equivalence**: for any `G.IsWalkRegularUpTo k`
   and polynomial `p : ℝ[X]` of degree `p.natDegree ≤ k`, `Polynomial.aeval (G.adjMatrix ℝ) p`
   has constant diagonal entries equal to `trace / |V| = (∑ i, p.eval (λᵢ)) / |V|`, so vanishing
   of `∑ i, p.eval (λᵢ)` is equivalent to diagonal vanishing of `p(A(G))`.
3. **Graph Families**: vertex-transitivity establishes full walk-regularity (and hence
   `k`-partial walk-regularity for all `k`) for Kneser graphs `kneserGraph V r`, cycle graphs
   `cycleGraph n`, and the three generalized Petersen graphs `GP(5, 2)`, `GP(8, 3)`, and
   `GP(10, 2)`, while cubic regularity yields `2`-partial walk-regularity for `GP(n, k)`
   whenever `3 ≤ n`, `1 ≤ k`, and `2 * k < n`.
4. **Sharpness and Hierarchy Witnesses**: `pathGraph 3` is `1`-partially walk-regular but not
   `2`-partially walk-regular, and the $8$-vertex cubic graph `fin8TwoPwrNotThreePwr` (two copies
   of `K₄ - e` joined by two matching edges) is `2`-partially walk-regular (`3`-regular) yet fails
   `3`-partial walk-regularity because `(A³)_{0,0} = 2 ≠ 4 = (A³)_{2,2}`.

## Main declarations

- **Core API**: `SimpleGraph.IsWalkRegularUpTo`, `SimpleGraph.isWalkRegularUpTo_def`,
  `SimpleGraph.isWalkRegularUpTo_iff_forall_one_le`,
  `SimpleGraph.isWalkRegularUpTo_iff_adjMatrix_pow_diag_eq`,
  `SimpleGraph.isWalkRegularUpTo_iff_adjMatrix_real_pow_diag_eq`,
  `SimpleGraph.isWalkRegularUpTo_zero`, `SimpleGraph.isWalkRegularUpTo_one`,
  `SimpleGraph.IsWalkRegularUpTo.mono`,
  `SimpleGraph.isWalkRegular_iff_forall_isWalkRegularUpTo`,
  `SimpleGraph.IsWalkRegular.isWalkRegularUpTo`,
  `SimpleGraph.Iso.isWalkRegularUpTo_iff`,
  `SimpleGraph.isWalkRegularUpTo_of_forall_exists_aut`,
  `SimpleGraph.isWalkRegularUpTo_of_subsingleton`,
  `SimpleGraph.IsWalkRegularUpTo.nontrivial_of_not`,
  `SimpleGraph.isWalkRegularUpTo_bot`, `SimpleGraph.isWalkRegularUpTo_top`,
  `SimpleGraph.isWalkRegularUpTo_two_iff_forall_degree_eq`,
  `SimpleGraph.IsWalkRegularUpTo.degree_eq`,
  `SimpleGraph.IsWalkRegularUpTo.exists_isRegularOfDegree`,
  `SimpleGraph.IsRegularOfDegree.isWalkRegularUpTo_two`,
  `SimpleGraph.CliqueFree.adjMatrix_cube_diag_eq_zero`,
  `SimpleGraph.IsRegularOfDegree.isWalkRegularUpTo_three_of_cliqueFree`.
- **Polynomial diagonal constancy & trace equivalence**:
  `SimpleGraph.aeval_adjMatrix_trace_eq_sum_eval_eigenvalues`,
  `SimpleGraph.aeval_adjMatrix_trace_eq_sum_eval_adjEigenvalues`,
  `SimpleGraph.IsWalkRegularUpTo.aeval_adjMatrix_diag_eq`,
  `SimpleGraph.IsWalkRegularUpTo.aeval_adjMatrix_diag_eq_trace_div`,
  `SimpleGraph.IsWalkRegularUpTo.aeval_adjMatrix_diag_eq_sum_eigenvalues_div`,
  `SimpleGraph.IsWalkRegularUpTo.aeval_adjMatrix_diag_eq_sum_adjEigenvalues_div`,
  `SimpleGraph.IsWalkRegularUpTo.sum_eval_eigenvalues_eq_zero_iff_diag_eq_zero`,
  `SimpleGraph.IsWalkRegularUpTo.sum_eval_adjEigenvalues_eq_zero_iff_diag_eq_zero`.
- **Graph families**: `SimpleGraph.isWalkRegular_kneserGraph`,
  `SimpleGraph.isWalkRegularUpTo_kneserGraph`,
  `SimpleGraph.isWalkRegularUpTo_two_generalizedPetersenGraph`,
  `SimpleGraph.isWalkRegularUpTo_cycleGraph`,
  `SimpleGraph.isWalkRegular_generalizedPetersenGraph_five_two`,
  `SimpleGraph.isWalkRegularUpTo_generalizedPetersenGraph_five_two`,
  `SimpleGraph.isWalkRegular_generalizedPetersenGraph_eight_three`,
  `SimpleGraph.isWalkRegularUpTo_generalizedPetersenGraph_eight_three`,
  `SimpleGraph.isWalkRegular_generalizedPetersenGraph_ten_two`,
  `SimpleGraph.isWalkRegularUpTo_generalizedPetersenGraph_ten_two`.
- **Sharpness & hierarchy witnesses**: `SimpleGraph.isWalkRegularUpTo_one_pathGraph_three`,
  `SimpleGraph.not_isWalkRegularUpTo_two_pathGraph_three`,
  `SimpleGraph.fin8TwoPwrNotThreePwr`, `SimpleGraph.fin8TwoPwrNotThreePwr_def`,
  `SimpleGraph.fin8TwoPwrNotThreePwr_adj`,
  `SimpleGraph.instDecidableRelFin8TwoPwrNotThreePwrAdj`,
  `SimpleGraph.isRegularOfDegree_fin8TwoPwrNotThreePwr`,
  `SimpleGraph.isWalkRegularUpTo_two_fin8TwoPwrNotThreePwr`,
  `SimpleGraph.not_isWalkRegularUpTo_three_fin8TwoPwrNotThreePwr`.

## References

* Aida Abiad, Benjamin Jany, *Eigenvalue bounds for the quantum chromatic number of graph
  powers*, arXiv:2503.02367 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Definition and Core API for Partially Walk-Regular Graphs -/

section CoreAPI

/-- A finite simple graph `G` is **`k`-partially walk-regular** if for every walk length
`ℓ ≤ k` and all vertices `u, v : V`, the finite closed-walk sets `{p : G.Walk u u | p.length = ℓ}`
and `{p : G.Walk v v | p.length = ℓ}` have equal cardinality. -/
@[expose] def IsWalkRegularUpTo {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop := by
  classical
  exact ∀ ℓ : ℕ, ℓ ≤ k → ∀ u v : V,
    Fintype.card {p : G.Walk u u | p.length = ℓ} = Fintype.card {p : G.Walk v v | p.length = ℓ}

variable {V : Type*} [Fintype V]

/-- Characterization of `SimpleGraph.IsWalkRegularUpTo` via `Set.ncard` of closed walks of
length `ℓ ≤ k`. -/
theorem isWalkRegularUpTo_def (G : SimpleGraph V) (k : ℕ) :
    G.IsWalkRegularUpTo k ↔ ∀ ℓ : ℕ, ℓ ≤ k → ∀ u v : V,
      {p : G.Walk u u | p.length = ℓ}.ncard = {p : G.Walk v v | p.length = ℓ}.ncard := by
  classical
  unfold IsWalkRegularUpTo
  simp_rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- Partial walk-regularity need only be checked for positive walk lengths `1 ≤ ℓ ≤ k`. -/
theorem isWalkRegularUpTo_iff_forall_one_le (G : SimpleGraph V) (k : ℕ) :
    G.IsWalkRegularUpTo k ↔ ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ k → ∀ u v : V,
      {p : G.Walk u u | p.length = ℓ}.ncard = {p : G.Walk v v | p.length = ℓ}.ncard := by
  rw [isWalkRegularUpTo_def]
  refine ⟨fun h ℓ _ hℓ u v ↦ h ℓ hℓ u v, fun h ℓ hℓ u v ↦ ?_⟩
  rcases eq_or_ne ℓ 0 with rfl | hne
  · rw [Walk.setOfPred_length_eq_zero, Walk.setOfPred_length_eq_zero, Set.ncard_singleton,
      Set.ncard_singleton]
  · exact h ℓ (Nat.pos_of_ne_zero hne) hℓ u v

private lemma ncard_walk_eq_adjMatrix_nat_pow (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (ℓ : ℕ) (u v : V) :
    {p : G.Walk u v | p.length = ℓ}.ncard = (G.adjMatrix ℕ ^ ℓ) u v := by
  rw [G.adjMatrix_pow_apply_eq_card_walk, Nat.cast_id, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]

/-- Characterization of `SimpleGraph.IsWalkRegularUpTo` via diagonal constancy of
`G.adjMatrix ℕ ^ ℓ` for all `ℓ ≤ k`. -/
theorem isWalkRegularUpTo_iff_adjMatrix_pow_diag_eq (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) :
    G.IsWalkRegularUpTo k ↔
      ∀ ℓ : ℕ, ℓ ≤ k → ∀ u v : V, (G.adjMatrix ℕ ^ ℓ) u u = (G.adjMatrix ℕ ^ ℓ) v v := by
  simp_rw [isWalkRegularUpTo_def, G.ncard_walk_eq_adjMatrix_nat_pow]

/-- Characterization of `SimpleGraph.IsWalkRegularUpTo` via diagonal constancy of
`G.adjMatrix ℝ ^ ℓ` for all `ℓ ≤ k`. -/
theorem isWalkRegularUpTo_iff_adjMatrix_real_pow_diag_eq (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) :
    G.IsWalkRegularUpTo k ↔
      ∀ ℓ : ℕ, ℓ ≤ k → ∀ u v : V, (G.adjMatrix ℝ ^ ℓ) u u = (G.adjMatrix ℝ ^ ℓ) v v := by
  rw [isWalkRegularUpTo_iff_adjMatrix_pow_diag_eq]
  simp_rw [G.adjMatrix_pow_apply_eq_card_walk, Nat.cast_id, Nat.cast_inj]

/-- Every finite simple graph is `0`-partially walk-regular. -/
@[simp]
theorem isWalkRegularUpTo_zero (G : SimpleGraph V) : G.IsWalkRegularUpTo 0 :=
  (G.isWalkRegularUpTo_iff_forall_one_le 0).mpr fun _ h1 h0 _ _ ↦ by omega

/-- Every finite simple graph is `1`-partially walk-regular (since simple graphs are loopless). -/
@[simp]
theorem isWalkRegularUpTo_one (G : SimpleGraph V) : G.IsWalkRegularUpTo 1 := by
  classical
  rw [G.isWalkRegularUpTo_iff_adjMatrix_pow_diag_eq 1]
  intro ℓ hℓ u v
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hℓ with rfl | rfl
  · simp [pow_zero]
  · simp [pow_one, adjMatrix_apply]

/-- Antitonicity of partial walk-regularity in the cutoff `k`: if `G` is `k₂`-partially
walk-regular and `k₁ ≤ k₂`, then `G` is `k₁`-partially walk-regular. -/
theorem IsWalkRegularUpTo.mono {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (h : G.IsWalkRegularUpTo k₂) (hk : k₁ ≤ k₂) : G.IsWalkRegularUpTo k₁ :=
  (G.isWalkRegularUpTo_def k₁).mpr fun ℓ hℓ ↦
    (G.isWalkRegularUpTo_def k₂).mp h ℓ (hℓ.trans hk)

/-- A finite simple graph is walk-regular if and only if it is `k`-partially walk-regular for
every `k : ℕ`. -/
theorem isWalkRegular_iff_forall_isWalkRegularUpTo (G : SimpleGraph V) :
    (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G) ↔ ∀ k : ℕ, G.IsWalkRegularUpTo k := by
  rw [isWalkRegular_def]
  simp_rw [isWalkRegularUpTo_def]
  exact ⟨fun h k ℓ _ ↦ h ℓ, fun h ℓ ↦ h ℓ ℓ le_rfl⟩

/-- Every walk-regular finite simple graph is `k`-partially walk-regular for all `k : ℕ`. -/
theorem
  IsWalkRegular.isWalkRegularUpTo
  {G : SimpleGraph V} (h : (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular G)) (k : ℕ) :
    G.IsWalkRegularUpTo k :=
  (isWalkRegular_iff_forall_isWalkRegularUpTo G).mp h k

/-- Graph isomorphisms preserve `k`-partial walk-regularity. -/
theorem Iso.isWalkRegularUpTo_iff {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.IsWalkRegularUpTo k ↔ H.IsWalkRegularUpTo k := by
  classical
  rw [G.isWalkRegularUpTo_iff_adjMatrix_pow_diag_eq k,
    H.isWalkRegularUpTo_iff_adjMatrix_pow_diag_eq k]
  have h1 : (G.adjMatrix ℕ).reindex e.toEquiv e.toEquiv = H.adjMatrix ℕ := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, adjMatrix_apply]
    have hadj : G.Adj (e.toEquiv.symm i) (e.toEquiv.symm j) ↔ H.Adj i j :=
      e.symm.map_rel_iff
    simp [hadj]
  have hpow : ∀ ℓ : ℕ,
      (G.adjMatrix ℕ ^ ℓ).reindex e.toEquiv e.toEquiv = H.adjMatrix ℕ ^ ℓ := fun ℓ ↦ by
    change (Matrix.reindexRingEquiv ℕ e.toEquiv) (G.adjMatrix ℕ ^ ℓ) = H.adjMatrix ℕ ^ ℓ
    rw [map_pow, Matrix.coe_reindexRingEquiv, h1]
  have hdiag_eq : ∀ (ℓ : ℕ) (u : V), (H.adjMatrix ℕ ^ ℓ) (e u) (e u) = (G.adjMatrix ℕ ^ ℓ) u u :=
    fun ℓ u ↦ by
      rw [← hpow ℓ, Matrix.reindex_apply, Matrix.submatrix_apply]
      change (G.adjMatrix ℕ ^ ℓ) (e.toEquiv.symm (e.toEquiv u))
        (e.toEquiv.symm (e.toEquiv u)) = _
      rw [Equiv.symm_apply_apply]
  refine ⟨fun h ℓ hℓ w₁ w₂ ↦ ?_, fun h ℓ hℓ u v ↦ ?_⟩
  · rw [← e.apply_symm_apply w₁, ← e.apply_symm_apply w₂, hdiag_eq, hdiag_eq]
    exact h ℓ hℓ _ _
  · rw [← hdiag_eq ℓ u, ← hdiag_eq ℓ v]
    exact h ℓ hℓ _ _

/-- Every vertex-transitive finite simple graph is `k`-partially walk-regular for all `k : ℕ`. -/
theorem isWalkRegularUpTo_of_forall_exists_aut {G : SimpleGraph V}
    (h : ∀ u v : V, ∃ e : G ≃g G, e u = v) (k : ℕ) : G.IsWalkRegularUpTo k :=
  (_root_.SimpleGraph.IsWalkRegular.isWalkRegularUpTo (isWalkRegular_of_forall_exists_aut h)) k

/-- Every simple graph on a subsingleton vertex type is `k`-partially walk-regular. -/
theorem isWalkRegularUpTo_of_subsingleton [Subsingleton V] (G : SimpleGraph V) (k : ℕ) :
    G.IsWalkRegularUpTo k :=
  (_root_.SimpleGraph.IsWalkRegular.isWalkRegularUpTo (isWalkRegular_of_subsingleton G)) k

/-- If `G` is not `k`-partially walk-regular, its vertex type `V` is nontrivial. -/
theorem IsWalkRegularUpTo.nontrivial_of_not {G : SimpleGraph V} {k : ℕ}
    (h : ¬ G.IsWalkRegularUpTo k) : Nontrivial V := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  exact h (isWalkRegularUpTo_of_subsingleton G k)

/-- The edgeless graph `⊥` on any finite vertex type is `k`-partially walk-regular. -/
@[simp]
theorem isWalkRegularUpTo_bot (k : ℕ) : (⊥ : SimpleGraph V).IsWalkRegularUpTo k :=
  (_root_.SimpleGraph.IsWalkRegular.isWalkRegularUpTo isWalkRegular_bot) k

/-- The complete graph `⊤` on any finite vertex type is `k`-partially walk-regular. -/
@[simp]
theorem isWalkRegularUpTo_top (k : ℕ) : (⊤ : SimpleGraph V).IsWalkRegularUpTo k :=
  (_root_.SimpleGraph.IsWalkRegular.isWalkRegularUpTo isWalkRegular_top) k

/-- A finite simple graph is `2`-partially walk-regular if and only if all vertices have equal
degrees. -/
theorem isWalkRegularUpTo_two_iff_forall_degree_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsWalkRegularUpTo 2 ↔ ∀ u v : V, G.degree u = G.degree v := by
  classical
  rw [G.isWalkRegularUpTo_iff_adjMatrix_pow_diag_eq 2]
  refine ⟨fun h u v ↦ ?_, fun h ℓ hℓ u v ↦ ?_⟩
  · simpa only [sq, G.adjMatrix_mul_self_apply_self (α := ℕ), Nat.cast_id] using h 2 le_rfl u v
  · interval_cases ℓ
    · simp [pow_zero]
    · simp [pow_one, adjMatrix_apply]
    · simpa only [sq, G.adjMatrix_mul_self_apply_self (α := ℕ), Nat.cast_id] using h u v

/-- Any two vertices in a `k`-partially walk-regular graph with `2 ≤ k` have equal degrees. -/
theorem IsWalkRegularUpTo.degree_eq {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (h : G.IsWalkRegularUpTo k) (hk : 2 ≤ k) (u v : V) : G.degree u = G.degree v :=
  (isWalkRegularUpTo_two_iff_forall_degree_eq G).mp (h.mono hk) u v

/-- Every nonempty `k`-partially walk-regular graph with `2 ≤ k` is regular of some degree `d`. -/
theorem IsWalkRegularUpTo.exists_isRegularOfDegree [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (h : G.IsWalkRegularUpTo k) (hk : 2 ≤ k) :
    ∃ d : ℕ, G.IsRegularOfDegree d :=
  let ⟨u₀⟩ := ‹Nonempty V›
  ⟨G.degree u₀, fun v ↦ h.degree_eq hk v u₀⟩

/-- Every regular finite simple graph is `2`-partially walk-regular. -/
theorem IsRegularOfDegree.isWalkRegularUpTo_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (h : G.IsRegularOfDegree d) : G.IsWalkRegularUpTo 2 :=
  (isWalkRegularUpTo_two_iff_forall_degree_eq G).mpr fun u v ↦ (h u).trans (h v).symm

/-- In a triangle-free (`G.CliqueFree 3`) finite simple graph, every diagonal entry of
`G.adjMatrix ℕ ^ 3` vanishes. -/
theorem CliqueFree.adjMatrix_cube_diag_eq_zero [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (u : V) : (G.adjMatrix ℕ ^ 3) u u = 0 := by
  rw [G.adjMatrix_pow_apply_eq_card_walk, Nat.cast_id, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨p, hp⟩ ↦ ?_⟩
  rcases p with _ | ⟨hab, p₁⟩
  · simp at hp
  rcases p₁ with _ | ⟨hbc, p₂⟩
  · simp at hp
  rcases p₂ with _ | ⟨hca, p₃⟩
  · simp at hp
  rcases p₃ with _ | ⟨_, _⟩
  · exact hcf {u, _, _} (is3Clique_triple_iff.mpr ⟨hab, hca.symm, hbc⟩)
  · simp at hp

/-- Every triangle-free (`G.CliqueFree 3`) regular finite simple graph is `3`-partially
walk-regular. -/
theorem IsRegularOfDegree.isWalkRegularUpTo_three_of_cliqueFree {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hcf : G.CliqueFree 3) :
    G.IsWalkRegularUpTo 3 := by
  classical
  rw [G.isWalkRegularUpTo_iff_adjMatrix_pow_diag_eq 3]
  intro ℓ hℓ u v
  rcases Nat.lt_or_eq_of_le hℓ with hlt | rfl
  · exact (G.isWalkRegularUpTo_iff_adjMatrix_pow_diag_eq 2).mp
      hreg.isWalkRegularUpTo_two ℓ (Nat.lt_succ_iff.mp hlt) u v
  · rw [hcf.adjMatrix_cube_diag_eq_zero u, hcf.adjMatrix_cube_diag_eq_zero v]

end CoreAPI

/-! ### 2. Polynomial Diagonal Constancy and Spectral Trace Equivalence -/

section PolynomialTrace

variable {V : Type*} [Fintype V]

/-- For any real polynomial `p : ℝ[X]`, the trace of `Polynomial.aeval (G.adjMatrix ℝ) p` equals
the sum of `p.eval` over the real adjacency eigenvalues `G.isHermitian_adjMatrix_real.eigenvalues`.
-/
theorem aeval_adjMatrix_trace_eq_sum_eval_eigenvalues [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ[X]) :
    (Polynomial.aeval (G.adjMatrix ℝ) p).trace =
      ∑ i : V, p.eval (G.isHermitian_adjMatrix_real.eigenvalues i) := by
  rw [G.isHermitian_adjMatrix_real.aeval_eq_conj_diagonal p, Matrix.trace_mul_cycle]
  have hunit : (G.isHermitian_adjMatrix_real.eigenvectorUnitary : Matrix V V ℝ)ᴴ *
      (G.isHermitian_adjMatrix_real.eigenvectorUnitary : Matrix V V ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self G.isHermitian_adjMatrix_real.eigenvectorUnitary
  rw [hunit, Matrix.one_mul, Matrix.trace_diagonal]
  simp

/-- For any real polynomial `p : ℝ[X]`, the trace of `Polynomial.aeval (G.adjMatrix ℝ) p` equals
the sum of `p.eval` over the ordered real adjacency eigenvalues `G.adjEigenvalues`. -/
theorem aeval_adjMatrix_trace_eq_sum_eval_adjEigenvalues [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ[X]) :
    (Polynomial.aeval (G.adjMatrix ℝ) p).trace =
      ∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) := by
  have hmult : Multiset.map G.adjEigenvalues Finset.univ.val =
      Multiset.map G.isHermitian_adjMatrix_real.eigenvalues Finset.univ.val := by
    simpa [RCLike.ofReal_real_eq_id] using
      G.roots_charpoly_adjMatrix_real.symm.trans
        G.isHermitian_adjMatrix_real.roots_charpoly_eq_eigenvalues
  have hsum := congrArg (fun m : Multiset ℝ ↦ (m.map (fun x ↦ p.eval x)).sum) hmult
  simp only [Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum] at hsum
  rw [G.aeval_adjMatrix_trace_eq_sum_eval_eigenvalues p, ← hsum]

/-- If `G` is `k`-partially walk-regular and `p.natDegree ≤ k`, then
`Polynomial.aeval (G.adjMatrix ℝ) p` has constant diagonal entries. -/
theorem IsWalkRegularUpTo.aeval_adjMatrix_diag_eq [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hG : G.IsWalkRegularUpTo k) {p : ℝ[X]}
    (hp : p.natDegree ≤ k) (u v : V) :
    (Polynomial.aeval (G.adjMatrix ℝ) p) u u = (Polynomial.aeval (G.adjMatrix ℝ) p) v v := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hp
  rw [(G.isWalkRegularUpTo_iff_adjMatrix_real_pow_diag_eq k).mp hG i hik u v]

/-- In a nonempty `k`-partially walk-regular graph, every diagonal entry of
`Polynomial.aeval (G.adjMatrix ℝ) p` (for `p.natDegree ≤ k`) equals its normalized trace. -/
theorem IsWalkRegularUpTo.aeval_adjMatrix_diag_eq_trace_div [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : G.IsWalkRegularUpTo k)
    {p : ℝ[X]} (hp : p.natDegree ≤ k) (u : V) :
    (Polynomial.aeval (G.adjMatrix ℝ) p) u u =
      (Polynomial.aeval (G.adjMatrix ℝ) p).trace / Fintype.card V := by
  have htr : (Polynomial.aeval (G.adjMatrix ℝ) p).trace =
      (Fintype.card V : ℝ) * (Polynomial.aeval (G.adjMatrix ℝ) p) u u := by
    calc (Polynomial.aeval (G.adjMatrix ℝ) p).trace
        = ∑ v : V, (Polynomial.aeval (G.adjMatrix ℝ) p) v v := rfl
      _ = ∑ _v : V, (Polynomial.aeval (G.adjMatrix ℝ) p) u u :=
          Finset.sum_congr rfl fun v _ ↦ hG.aeval_adjMatrix_diag_eq hp v u
      _ = (Fintype.card V : ℝ) * (Polynomial.aeval (G.adjMatrix ℝ) p) u u := by
          simp [nsmul_eq_mul]
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [htr]
  field_simp [hcard]

/-- In a nonempty `k`-partially walk-regular graph, every diagonal entry of
`Polynomial.aeval (G.adjMatrix ℝ) p` (for `p.natDegree ≤ k`) equals the eigenvalue average
`(∑ i : V, p.eval (G.isHermitian_adjMatrix_real.eigenvalues i)) / Fintype.card V`. -/
theorem IsWalkRegularUpTo.aeval_adjMatrix_diag_eq_sum_eigenvalues_div [Nonempty V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hG : G.IsWalkRegularUpTo k) {p : ℝ[X]} (hp : p.natDegree ≤ k) (u : V) :
    (Polynomial.aeval (G.adjMatrix ℝ) p) u u =
      (∑ i : V, p.eval (G.isHermitian_adjMatrix_real.eigenvalues i)) / Fintype.card V := by
  rw [hG.aeval_adjMatrix_diag_eq_trace_div hp u, G.aeval_adjMatrix_trace_eq_sum_eval_eigenvalues p]

/-- Ordered-eigenvalue variant of
`SimpleGraph.IsWalkRegularUpTo.aeval_adjMatrix_diag_eq_sum_eigenvalues_div`. -/
theorem IsWalkRegularUpTo.aeval_adjMatrix_diag_eq_sum_adjEigenvalues_div [Nonempty V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hG : G.IsWalkRegularUpTo k) {p : ℝ[X]} (hp : p.natDegree ≤ k) (u : V) :
    (Polynomial.aeval (G.adjMatrix ℝ) p) u u =
      (∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i)) / Fintype.card V := by
  rw [hG.aeval_adjMatrix_diag_eq_trace_div hp u,
    G.aeval_adjMatrix_trace_eq_sum_eval_adjEigenvalues p]

/-- In a nonempty `k`-partially walk-regular graph, for any `p : ℝ[X]` with `p.natDegree ≤ k`,
`∑ i : V, p.eval (G.isHermitian_adjMatrix_real.eigenvalues i) = 0` holds if and only if all
diagonal entries of `Polynomial.aeval (G.adjMatrix ℝ) p` vanish. -/
theorem IsWalkRegularUpTo.sum_eval_eigenvalues_eq_zero_iff_diag_eq_zero [Nonempty V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hG : G.IsWalkRegularUpTo k) {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    (∑ i : V, p.eval (G.isHermitian_adjMatrix_real.eigenvalues i) = 0) ↔
      ∀ u : V, (Polynomial.aeval (G.adjMatrix ℝ) p) u u = 0 := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨fun hsum u ↦ ?_, fun hdiag ↦ ?_⟩
  · rw [hG.aeval_adjMatrix_diag_eq_sum_eigenvalues_div hp u, hsum, zero_div]
  · obtain ⟨u₀⟩ := ‹Nonempty V›
    have h0 := hdiag u₀
    rw [hG.aeval_adjMatrix_diag_eq_sum_eigenvalues_div hp u₀, div_eq_zero_iff] at h0
    exact h0.resolve_right hcard

/-- Ordered-eigenvalue variant of
`SimpleGraph.IsWalkRegularUpTo.sum_eval_eigenvalues_eq_zero_iff_diag_eq_zero`. -/
theorem IsWalkRegularUpTo.sum_eval_adjEigenvalues_eq_zero_iff_diag_eq_zero [Nonempty V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hG : G.IsWalkRegularUpTo k) {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    (∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) = 0) ↔
      ∀ u : V, (Polynomial.aeval (G.adjMatrix ℝ) p) u u = 0 := by
  rw [← G.aeval_adjMatrix_trace_eq_sum_eval_adjEigenvalues p,
    G.aeval_adjMatrix_trace_eq_sum_eval_eigenvalues p]
  exact hG.sum_eval_eigenvalues_eq_zero_iff_diag_eq_zero hp

end PolynomialTrace

/-! ### 3. Walk-Regular and Partially Walk-Regular Graph Families -/

section GraphFamilies

/-- Every Kneser graph `kneserGraph V r` on a finite ground type `V` is vertex-transitive, hence
walk-regular. -/
theorem isWalkRegular_kneserGraph (V : Type*) [Fintype V] (r : ℕ) :
    (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular (SimpleGraph.kneserGraph V r)) :=
      by
  classical
  refine isWalkRegular_of_forall_exists_aut fun s t ↦ ?_
  have hcs : Fintype.card {x : V // x ∈ s.val} + Fintype.card {x : V // x ∉ s.val} =
      Fintype.card V := by
    rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl (· ∈ s.val))]
  have hct : Fintype.card {x : V // x ∈ t.val} + Fintype.card {x : V // x ∉ t.val} =
      Fintype.card V := by
    rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl (· ∈ t.val))]
  have hcard_st : Fintype.card {x : V // x ∈ s.val} = Fintype.card {x : V // x ∈ t.val} := by
    simp only [Fintype.card_coe, s.property, t.property]
  have hcard_compl :
      Fintype.card {x : V // x ∉ s.val} = Fintype.card {x : V // x ∉ t.val} := by
    omega
  let e₁ : {x : V // x ∈ s.val} ≃ {x : V // x ∈ t.val} := Fintype.equivOfCardEq hcard_st
  let e₂ : {x : V // x ∉ s.val} ≃ {x : V // x ∉ t.val} := Fintype.equivOfCardEq hcard_compl
  let σ : V ≃ V :=
    (Equiv.sumCompl (· ∈ s.val)).symm.trans
      ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ t.val)))
  have hσ_mem : ∀ {x : V} (hx : x ∈ s.val), σ x = (e₁ ⟨x, hx⟩ : V) := fun hx ↦ by
    change Equiv.sumCompl (· ∈ t.val)
      (Equiv.sumCongr e₁ e₂ ((Equiv.sumCompl (· ∈ s.val)).symm _)) = _
    rw [Equiv.sumCompl_symm_apply_of_pos hx, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.sumCompl_apply_inl]
  refine ⟨kneserGraphIso σ r, Subtype.ext ?_⟩
  ext y
  rw [kneserGraphIso_apply_val, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hσ_mem hx]
    exact (e₁ ⟨x, hx⟩).property
  · intro hy
    obtain ⟨⟨x, hx⟩, hxy⟩ := e₁.surjective ⟨y, hy⟩
    exact ⟨x, hx, by rw [hσ_mem hx]; exact congrArg Subtype.val hxy⟩

/-- Every Kneser graph `kneserGraph V r` on a finite ground type `V` is `k`-partially walk-regular
for all `k : ℕ`. -/
theorem isWalkRegularUpTo_kneserGraph (V : Type*) [Fintype V] (r k : ℕ) :
    (SimpleGraph.kneserGraph V r).IsWalkRegularUpTo k :=
  (_root_.SimpleGraph.IsWalkRegular.isWalkRegularUpTo (isWalkRegular_kneserGraph V r)) k

/-- Every generalized Petersen graph `GP(n, k)` with `3 ≤ n`, `1 ≤ k`, and `2 * k < n` is
`3`-regular and hence `2`-partially walk-regular. -/
theorem isWalkRegularUpTo_two_generalizedPetersenGraph {n k : ℕ} [NeZero n]
    (hn : 3 ≤ n) (hk : 1 ≤ k) (hnk : 2 * k < n) :
    (generalizedPetersenGraph n k).IsWalkRegularUpTo 2 :=
  (isRegularOfDegree_generalizedPetersenGraph hn hk hnk).isWalkRegularUpTo_two

/-- Every cycle graph `cycleGraph n` (`n : ℕ`) is `k`-partially walk-regular for all `k : ℕ`. -/
theorem isWalkRegularUpTo_cycleGraph (n k : ℕ) : (cycleGraph n).IsWalkRegularUpTo k :=
  (_root_.SimpleGraph.IsWalkRegular.isWalkRegularUpTo (isWalkRegular_cycleGraph n)) k

private def isoOfPermMapRel {V : Type*} [Fintype V] {G : SimpleGraph V}
    (σ : Equiv.Perm V) (h : ∀ x y, G.Adj x y → G.Adj (σ x) (σ y)) : G ≃g G where
  toEquiv := σ
  map_rel_iff' {x y} := by
    refine ⟨fun hadj ↦ ?_, h x y⟩
    have hpow : ∀ n a b, G.Adj a b → G.Adj ((σ ^ n) a) ((σ ^ n) b) := fun n ↦ by
      induction n with
      | zero => exact fun _ _ hab ↦ hab
      | succ n ih =>
        intro a b hab
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact h _ _ (ih a b hab)
    have hord : 0 < orderOf σ := orderOf_pos σ
    have hinv : σ ^ (orderOf σ - 1) * σ = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hord, pow_orderOf_eq_one]
    have hres := hpow (orderOf σ - 1) (σ x) (σ y) hadj
    simpa only [← Equiv.Perm.mul_apply, hinv, Equiv.Perm.one_apply] using hres

private lemma isWalkRegular_generalizedPetersenGraph_of_exists_iso {n k : ℕ} [NeZero n]
    (hτ : ∃ τ : generalizedPetersenGraph n k ≃g generalizedPetersenGraph n k,
      τ (.inl 0) = .inr 0) :
    (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular (generalizedPetersenGraph n k)) := by
  obtain ⟨τ, hτ0⟩ := hτ
  have hreach : ∀ u : ZMod n ⊕ ZMod n,
      ∃ φ : generalizedPetersenGraph n k ≃g generalizedPetersenGraph n k,
        φ (.inl 0) = u := by
    rintro (i | i)
    · exact ⟨gpShift n k i, by simp⟩
    · refine ⟨τ.trans (gpShift n k i), ?_⟩
      simp [hτ0]
  refine isWalkRegular_of_forall_exists_aut fun u v ↦ ?_
  obtain ⟨φu, hφu⟩ := hreach u
  obtain ⟨φv, hφv⟩ := hreach v
  refine ⟨φu.symm.trans φv, ?_⟩
  rw [RelIso.trans_apply, ← hφu, RelIso.symm_apply_apply, hφv]

private def gpFiveTwoSwap :
    generalizedPetersenGraph 5 2 ≃g generalizedPetersenGraph 5 2 where
  toFun
    | .inl i => .inr (2 * i)
    | .inr i => .inl (2 * i)
  invFun
    | .inl i => .inr (3 * i)
    | .inr i => .inl (3 * i)
  left_inv x := by
    have h32 : (3 : ZMod 5) * 2 = 1 := by decide
    rcases x with i | i <;> simp <;> linear_combination i * h32
  right_inv x := by
    have h23 : (2 : ZMod 5) * 3 = 1 := by decide
    rcases x with i | i <;> simp <;> linear_combination i * h23
  map_rel_iff' := by
    have h23 : (2 : ZMod 5) * 3 = 1 := by decide
    have hmul_eq : ∀ a b : ZMod 5, (2 : ZMod 5) * a = 2 * b ↔ a = b := fun a b ↦
      ⟨fun h ↦ by linear_combination 3 * h + (b - a) * h23, fun h ↦ by rw [h]⟩
    rintro (i | i) (j | j)
    · simp only [Equiv.coe_fn_mk, generalizedPetersenGraph_adj_inr_inr,
        generalizedPetersenGraph_adj_inl_inl, Nat.cast_ofNat]
      refine and_congr (not_congr (hmul_eq i j)) ?_
      constructor
      · rintro (h | h)
        · exact Or.inl (by linear_combination 3 * h + (i + 1 - j) * h23)
        · exact Or.inr (by linear_combination 3 * h + (j + 1 - i) * h23)
      · rintro (h | h)
        · exact Or.inl (by linear_combination 2 * h)
        · exact Or.inr (by linear_combination 2 * h)
    · simpa [generalizedPetersenGraph_adj_inr_inl, generalizedPetersenGraph_adj_inl_inr]
        using hmul_eq i j
    · simpa [generalizedPetersenGraph_adj_inl_inr, generalizedPetersenGraph_adj_inr_inl]
        using hmul_eq i j
    · simp only [Equiv.coe_fn_mk, generalizedPetersenGraph_adj_inl_inl,
        generalizedPetersenGraph_adj_inr_inr, Nat.cast_ofNat]
      refine and_congr (not_congr (hmul_eq i j)) ?_
      have h5 : (5 : ZMod 5) = 0 := by decide
      constructor
      · rintro (h | h)
        · exact Or.inr (by linear_combination -3 * h + (j - i) * h23 - h5)
        · exact Or.inl (by linear_combination -3 * h + (i - j) * h23 - h5)
      · rintro (h | h)
        · exact Or.inr (by linear_combination -2 * h - h5)
        · exact Or.inl (by linear_combination -2 * h - h5)

/-- The Petersen graph `GP(5, 2)` is vertex-transitive and therefore walk-regular. -/
theorem isWalkRegular_generalizedPetersenGraph_five_two :
    (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular (generalizedPetersenGraph 5 2)) :=
  isWalkRegular_generalizedPetersenGraph_of_exists_iso ⟨gpFiveTwoSwap, rfl⟩

/-- The Petersen graph `GP(5, 2)` is `k`-partially walk-regular for every `k : ℕ`. -/
theorem isWalkRegularUpTo_generalizedPetersenGraph_five_two (k : ℕ) :
    (generalizedPetersenGraph 5 2).IsWalkRegularUpTo k :=
  (_root_.SimpleGraph.IsWalkRegular.isWalkRegularUpTo
    isWalkRegular_generalizedPetersenGraph_five_two) k

private def gpEightThreeSwap :
    generalizedPetersenGraph 8 3 ≃g generalizedPetersenGraph 8 3 where
  toFun
    | .inl i => .inr (3 * i)
    | .inr i => .inl (3 * i)
  invFun
    | .inl i => .inr (3 * i)
    | .inr i => .inl (3 * i)
  left_inv x := by
    have h33 : (3 : ZMod 8) * 3 = 1 := by decide
    rcases x with i | i <;> simp <;> linear_combination i * h33
  right_inv x := by
    have h33 : (3 : ZMod 8) * 3 = 1 := by decide
    rcases x with i | i <;> simp <;> linear_combination i * h33
  map_rel_iff' := by
    have h33 : (3 : ZMod 8) * 3 = 1 := by decide
    have hmul_eq : ∀ a b : ZMod 8, (3 : ZMod 8) * a = 3 * b ↔ a = b := fun a b ↦
      ⟨fun h ↦ by linear_combination 3 * h + (b - a) * h33, fun h ↦ by rw [h]⟩
    rintro (i | i) (j | j)
    · simp only [Equiv.coe_fn_mk, generalizedPetersenGraph_adj_inr_inr,
        generalizedPetersenGraph_adj_inl_inl, Nat.cast_ofNat]
      refine and_congr (not_congr (hmul_eq i j)) ?_
      constructor
      · rintro (h | h)
        · exact Or.inl (by linear_combination 3 * h + (i + 1 - j) * h33)
        · exact Or.inr (by linear_combination 3 * h + (j + 1 - i) * h33)
      · rintro (h | h)
        · exact Or.inl (by linear_combination 3 * h)
        · exact Or.inr (by linear_combination 3 * h)
    · simpa [generalizedPetersenGraph_adj_inr_inl, generalizedPetersenGraph_adj_inl_inr]
        using hmul_eq i j
    · simpa [generalizedPetersenGraph_adj_inl_inr, generalizedPetersenGraph_adj_inr_inl]
        using hmul_eq i j
    · simp only [Equiv.coe_fn_mk, generalizedPetersenGraph_adj_inl_inl,
        generalizedPetersenGraph_adj_inr_inr, Nat.cast_ofNat]
      refine and_congr (not_congr (hmul_eq i j)) ?_
      constructor
      · rintro (h | h)
        · exact Or.inl (by linear_combination 3 * h + (i - j) * h33)
        · exact Or.inr (by linear_combination 3 * h + (j - i) * h33)
      · rintro (h | h)
        · exact Or.inl (by linear_combination 3 * h + h33)
        · exact Or.inr (by linear_combination 3 * h + h33)

/-- The Möbius–Kantor graph `GP(8, 3)` is vertex-transitive and therefore walk-regular. -/
theorem isWalkRegular_generalizedPetersenGraph_eight_three :
    (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular (generalizedPetersenGraph 8 3)) :=
  isWalkRegular_generalizedPetersenGraph_of_exists_iso ⟨gpEightThreeSwap, rfl⟩

/-- The Möbius–Kantor graph `GP(8, 3)` is `k`-partially walk-regular for every `k : ℕ`. -/
theorem isWalkRegularUpTo_generalizedPetersenGraph_eight_three (k : ℕ) :
    (generalizedPetersenGraph 8 3).IsWalkRegularUpTo k :=
  (_root_.SimpleGraph.IsWalkRegular.isWalkRegularUpTo
    isWalkRegular_generalizedPetersenGraph_eight_three) k

private def gpTenTwoOuter : Fin 10 → ZMod 10 ⊕ ZMod 10 :=
  ![.inr 0, .inl 0, .inl 1, .inr 1, .inr 3, .inr 5, .inl 5, .inl 6, .inr 6, .inr 8]

private def gpTenTwoInner : Fin 10 → ZMod 10 ⊕ ZMod 10 :=
  ![.inr 2, .inl 9, .inl 2, .inr 9, .inl 3, .inr 7, .inl 4, .inl 7, .inr 4, .inl 8]

private def gpTenTwoInvOuter : Fin 10 → ZMod 10 ⊕ ZMod 10 :=
  ![.inl 1, .inl 2, .inr 2, .inr 4, .inr 6, .inl 6, .inl 7, .inr 7, .inr 9, .inr 1]

private def gpTenTwoInvInner : Fin 10 → ZMod 10 ⊕ ZMod 10 :=
  ![.inl 0, .inl 3, .inr 0, .inl 4, .inr 8, .inl 5, .inl 8, .inr 5, .inl 9, .inr 3]

private def gpTenTwoPerm : Equiv.Perm (ZMod 10 ⊕ ZMod 10) where
  toFun
    | .inl i => gpTenTwoOuter ⟨i.val, i.val_lt⟩
    | .inr i => gpTenTwoInner ⟨i.val, i.val_lt⟩
  invFun
    | .inl i => gpTenTwoInvOuter ⟨i.val, i.val_lt⟩
    | .inr i => gpTenTwoInvInner ⟨i.val, i.val_lt⟩
  left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
  right_inv := by rintro (i | i) <;> fin_cases i <;> rfl

private def gpTenTwoSwap :
    generalizedPetersenGraph 10 2 ≃g generalizedPetersenGraph 10 2 :=
  isoOfPermMapRel gpTenTwoPerm <| by
    rintro (i | i) y hy
    · have hy' : y ∈ (generalizedPetersenGraph 10 2).neighborSet (.inl i) := hy
      rw [neighborSet_generalizedPetersenGraph_inl (by decide) i] at hy'
      rcases hy' with rfl | rfl | rfl <;> fin_cases i <;> decide
    · have hy' : y ∈ (generalizedPetersenGraph 10 2).neighborSet (.inr i) := hy
      rw [neighborSet_generalizedPetersenGraph_inr (by decide) (by decide) i] at hy'
      rcases hy' with rfl | rfl | rfl <;> fin_cases i <;> decide

/-- The dodecahedron graph `GP(10, 2)` is vertex-transitive and therefore walk-regular. -/
theorem isWalkRegular_generalizedPetersenGraph_ten_two :
    (PaperLib.Combinatorics.SpectralGraph.IsWalkRegular (generalizedPetersenGraph 10 2)) :=
  isWalkRegular_generalizedPetersenGraph_of_exists_iso ⟨gpTenTwoSwap, rfl⟩

/-- The dodecahedron graph `GP(10, 2)` is `k`-partially walk-regular for every `k : ℕ`. -/
theorem isWalkRegularUpTo_generalizedPetersenGraph_ten_two (k : ℕ) :
    (generalizedPetersenGraph 10 2).IsWalkRegularUpTo k :=
  (_root_.SimpleGraph.IsWalkRegular.isWalkRegularUpTo
    isWalkRegular_generalizedPetersenGraph_ten_two) k

end GraphFamilies

/-! ### 4. Sharpness and Hierarchy Separation Witnesses -/

section Witnesses

/-- The three-vertex path graph `pathGraph 3` is `1`-partially walk-regular. -/
theorem isWalkRegularUpTo_one_pathGraph_three : (pathGraph 3).IsWalkRegularUpTo 1 :=
  isWalkRegularUpTo_one (pathGraph 3)

/-- The three-vertex path graph `pathGraph 3` is not `2`-partially walk-regular (degree `1 ≠ 2`).
-/
theorem not_isWalkRegularUpTo_two_pathGraph_three :
    ¬ (pathGraph 3).IsWalkRegularUpTo 2 := by
  intro h
  have hdeg := h.degree_eq le_rfl 0 1
  have hd0 : (pathGraph 3).degree 0 = 1 := by decide
  have hd1 : (pathGraph 3).degree 1 = 2 := by decide
  omega

/-- The `8`-vertex cubic graph consisting of two copies of `K₄ - e` (on `{0, 1, 2, 3}` without
`0 ~ 1` and on `{4, 5, 6, 7}` without `4 ~ 5`) joined by the two edges `0 ~ 4` and `1 ~ 5`. -/
@[expose] def fin8TwoPwrNotThreePwr : SimpleGraph (Fin 8) where
  Adj i j :=
    i ≠ j ∧
      ((i.val < 4 ∧ j.val < 4 ∧ ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0))) ∨
        (4 ≤ i.val ∧ 4 ≤ j.val ∧ ¬ ((i.val = 4 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 4))) ∨
        ((i.val = 0 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 0)) ∨
        ((i.val = 1 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 1)))
  symm := ⟨by
    intro i j h
    rcases h with ⟨hne, h1 | h2 | h3 | h4⟩
    · exact ⟨hne.symm, Or.inl ⟨h1.2.1, h1.1, by tauto⟩⟩
    · exact ⟨hne.symm, Or.inr (Or.inl ⟨h2.2.1, h2.1, by tauto⟩)⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inl (h3.elim (fun h ↦ Or.inr h.symm)
        (fun h ↦ Or.inl h.symm))))⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr (h4.elim (fun h ↦ Or.inr h.symm)
        (fun h ↦ Or.inl h.symm))))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `SimpleGraph.fin8TwoPwrNotThreePwr` adjacency. -/
theorem fin8TwoPwrNotThreePwr_def :
    fin8TwoPwrNotThreePwr.Adj = fun i j ↦
      i ≠ j ∧
        ((i.val < 4 ∧ j.val < 4 ∧ ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0))) ∨
          (4 ≤ i.val ∧ 4 ≤ j.val ∧ ¬ ((i.val = 4 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 4))) ∨
          ((i.val = 0 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 0)) ∨
          ((i.val = 1 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 1))) :=
  rfl

/-- Explicit adjacency characterization for `SimpleGraph.fin8TwoPwrNotThreePwr`. -/
@[simp, grind =]
theorem fin8TwoPwrNotThreePwr_adj (i j : Fin 8) :
    fin8TwoPwrNotThreePwr.Adj i j ↔
      i ≠ j ∧
        ((i.val < 4 ∧ j.val < 4 ∧ ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0))) ∨
          (4 ≤ i.val ∧ 4 ≤ j.val ∧ ¬ ((i.val = 4 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 4))) ∨
          ((i.val = 0 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 0)) ∨
          ((i.val = 1 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 1))) :=
  Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.fin8TwoPwrNotThreePwr`. -/
instance instDecidableRelFin8TwoPwrNotThreePwrAdj :
    DecidableRel fin8TwoPwrNotThreePwr.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- `SimpleGraph.fin8TwoPwrNotThreePwr` is `3`-regular. -/
theorem isRegularOfDegree_fin8TwoPwrNotThreePwr :
    fin8TwoPwrNotThreePwr.IsRegularOfDegree 3 := by
  intro v
  fin_cases v <;> decide

/-- `SimpleGraph.fin8TwoPwrNotThreePwr` is `2`-partially walk-regular. -/
theorem isWalkRegularUpTo_two_fin8TwoPwrNotThreePwr :
    fin8TwoPwrNotThreePwr.IsWalkRegularUpTo 2 :=
  isRegularOfDegree_fin8TwoPwrNotThreePwr.isWalkRegularUpTo_two

/-- `SimpleGraph.fin8TwoPwrNotThreePwr` is not `3`-partially walk-regular, since
`(A³)_{0,0} = 2 ≠ 4 = (A³)_{2,2}`. -/
theorem not_isWalkRegularUpTo_three_fin8TwoPwrNotThreePwr :
    ¬ fin8TwoPwrNotThreePwr.IsWalkRegularUpTo 3 := by
  intro h
  have hdiag := (fin8TwoPwrNotThreePwr.isWalkRegularUpTo_iff_adjMatrix_pow_diag_eq 3).mp
    h 3 le_rfl 0 2
  have h00 : (fin8TwoPwrNotThreePwr.adjMatrix ℕ ^ 3) 0 0 = 2 := by
    rw [pow_succ, pow_two, mul_adjMatrix_apply]
    simp_rw [adjMatrix_mul_apply]
    decide
  have h22 : (fin8TwoPwrNotThreePwr.adjMatrix ℕ ^ 3) 2 2 = 4 := by
    rw [pow_succ, pow_two, mul_adjMatrix_apply]
    simp_rw [adjMatrix_mul_apply]
    decide
  omega

end Witnesses

end SimpleGraph
