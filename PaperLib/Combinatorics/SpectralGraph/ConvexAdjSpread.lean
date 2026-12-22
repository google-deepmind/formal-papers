/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.ConvexLaplacian
public import PaperLib.Combinatorics.SpectralGraph.SplitSpread
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs

/-!
# Convex Adjacency Spectral Spread, Kite Graphs, and the Lin–Miao–Guo Conjecture

This module develops the spectral spread of Nikiforov's convex adjacency matrix
`SimpleGraph.convexAdjMatrix` ($A_\alpha(G) = \alpha D(G) + (1 - \alpha) A(G)$), the combinatorial
and spectral infrastructure of the canonical kite graph `SimpleGraph.kiteGraph` ($Ki_{n, n - 1}$),
and the Lin–Miao–Guo conjecture on the extremal $A_\alpha$-spread of connected graphs, proved in
standard Lean axioms:

1. **Convex adjacency spectral spread (`SimpleGraph.convexAdjSpread`)**: definition via
   `Matrix.realSpectralSpread`, nonnegativity, vanishing on edgeless and subsingleton graphs,
   extremal-eigenvalue formula $\lambda_{\max}(A_\alpha(G)) - \lambda_{\min}(A_\alpha(G))$,
   specializations at $\alpha = 0$ (`SimpleGraph.graphSpread`) and $\alpha = 1/2$ (half the signless
   Laplacian spread), and graph-isomorphism invariance.
2. **Canonical kite graph (`SimpleGraph.kiteGraph`)**: $Ki_{n, n - 1}$ on `Fin n` obtained by
   attaching a pendant edge at vertex $0$ to a clique on $\{0, \dots, n - 2\}$, connectedness,
   degree formulas (`degree_kiteGraph_zero`, `degree_kiteGraph_mid`, `degree_kiteGraph_last`),
   minimum degree `1`, edge count $\binom{n - 1}{2} + 1$, induced $(n - 1)$-clique isomorphism
   `SimpleGraph.kiteGraphCliqueIso`, strict spectral-radius lower bound
   $\lambda_{\max}(A_\alpha(Ki_{n, n - 1})) > n - 2$ for $2 \le n$ and $0 \le \alpha < 1$, and
   structural isomorphism characterization `SimpleGraph.nonempty_iso_kiteGraph_iff` for $3 \le |V|$.
3. **Lin–Miao–Guo conjecture (`SimpleGraph.LinMiaoGuoSpreadConjecture`)**: canonical open-conjecture
   predicate `SimpleGraph.LinMiaoGuoSpreadAt`, isomorphism invariance, and universe-polymorphic
   elimination `SimpleGraph.LinMiaoGuoSpreadConjecture.at`.
4. **Exact spread evaluations and $n = 4$ sharpness witness**: exact formula
   $s_\alpha(Ki_{2, 1}) = 2(1 - \alpha)$ for $\alpha \le 1$, exact evaluations
   $s_{1/2}(Ki_{4, 3}) = \sqrt{17} / 2$ and $s_{1/2}(K_4 - e) = \sqrt{5}$, and the sharpness
   theorem `SimpleGraph.not_linMiaoGuoSpreadAt_completeGraphMinusEdge_four_half` showing that the
   order threshold $5 \le n$ in `SimpleGraph.LinMiaoGuoSpreadConjecture` cannot be lowered to $4$.

## Main declarations

- **Convex adjacency spectral spread (`SimpleGraph`)**:
  `SimpleGraph.convexAdjSpread`, `SimpleGraph.convexAdjSpread_def`,
  `SimpleGraph.convexAdjSpread_nonneg`, `SimpleGraph.convexAdjSpread_bot`,
  `SimpleGraph.convexAdjSpread_of_subsingleton`, `SimpleGraph.convexAdjSpread_zero`,
  `SimpleGraph.convexAdjSpread_eq_maxEigenvalue_sub_minEigenvalue`,
  `SimpleGraph.convexAdjSpread_half`,
  `SimpleGraph.convexAdjSpread_half_eq_maxEigenvalue_sub_minEigenvalue`,
  `SimpleGraph.Iso.convexAdjSpread_eq`.
- **Canonical kite graph (`SimpleGraph`)**:
  `SimpleGraph.kiteGraph`, `SimpleGraph.instDecidableRelKiteGraphAdj`,
  `SimpleGraph.kiteGraph_adj`, `SimpleGraph.connected_kiteGraph`,
  `SimpleGraph.kiteGraph_two_eq_top`, `SimpleGraph.degree_kiteGraph_zero`,
  `SimpleGraph.degree_kiteGraph_mid`, `SimpleGraph.degree_kiteGraph_last`,
  `SimpleGraph.minDegree_kiteGraph`, `SimpleGraph.card_edgeFinset_kiteGraph`,
  `SimpleGraph.kiteGraphCliqueIso`,
  `SimpleGraph.sub_two_lt_maxEigenvalue_convexAdjMatrix_kiteGraph`,
  `SimpleGraph.nonempty_iso_kiteGraph_iff`.
- **Lin–Miao–Guo conjecture (`SimpleGraph`)**:
  `SimpleGraph.LinMiaoGuoSpreadAt`, `SimpleGraph.linMiaoGuoSpreadAt_def`,
  `SimpleGraph.linMiaoGuoSpreadAt_iff`, `SimpleGraph.Iso.linMiaoGuoSpreadAt_iff`,
  `SimpleGraph.LinMiaoGuoSpreadConjecture`, `SimpleGraph.linMiaoGuoSpreadConjecture_def`,
  `SimpleGraph.LinMiaoGuoSpreadConjecture.at`.
- **Concrete `[Nontrivial]` and sharpness witnesses (`SimpleGraph`)**:
  `SimpleGraph.convexAdjSpread_kiteGraph_two`,
  `SimpleGraph.convexAdjSpread_kiteGraph_four_half`,
  `SimpleGraph.connected_completeGraphMinusEdge_four`,
  `SimpleGraph.convexAdjSpread_completeGraphMinusEdge_four_half`,
  `SimpleGraph.convexAdjSpread_kiteGraph_four_half_lt_completeGraphMinusEdge_four_half`,
  `SimpleGraph.not_linMiaoGuoSpreadAt_completeGraphMinusEdge_four_half`.

## References

* Lele Liu, Yi-Zheng Fan, Yi Wang, Wenyan Wang, *On the Spread of Graph-Related Matrices*,
  arXiv:2412.14789 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Convex Adjacency Spectral Spread -/

section ConvexAdjSpread

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **convex adjacency spectral spread** ($A_\alpha$-spread) $s_\alpha(G)$ of a finite simple
graph `G` at real parameter `α`, defined as the Euclidean diameter of the spectrum of
`G.convexAdjMatrix α`. -/
noncomputable def convexAdjSpread (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : ℝ :=
  (G.convexAdjMatrix α).realSpectralSpread

/-- Definitional unfolding of `SimpleGraph.convexAdjSpread`. -/
theorem convexAdjSpread_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    G.convexAdjSpread α = (G.convexAdjMatrix α).realSpectralSpread :=
  rfl

/-- The convex adjacency spectral spread of any finite simple graph is nonnegative. -/
theorem convexAdjSpread_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    0 ≤ G.convexAdjSpread α :=
  (G.convexAdjMatrix α).realSpectralSpread_nonneg

/-- On the edgeless graph `⊥`, the convex adjacency spectral spread vanishes for every `α`. -/
@[simp]
theorem convexAdjSpread_bot [DecidableRel (⊥ : SimpleGraph V).Adj] (α : ℝ) :
    (⊥ : SimpleGraph V).convexAdjSpread α = 0 := by
  rw [convexAdjSpread_def, convexAdjMatrix_bot, Matrix.realSpectralSpread_zero]

/-- On an at-most-one-vertex type, every simple graph has convex adjacency spectral spread `0`. -/
@[simp]
theorem convexAdjSpread_of_subsingleton [Subsingleton V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) :
    G.convexAdjSpread α = 0 :=
  (G.convexAdjMatrix α).realSpectralSpread_of_subsingleton

/-- At `α = 0`, `G.convexAdjSpread 0` coincides with the adjacency spectral spread
`G.graphSpread`. -/
@[simp]
theorem convexAdjSpread_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.convexAdjSpread 0 = G.graphSpread := by
  rw [convexAdjSpread_def, convexAdjMatrix_zero, graphSpread_def]

/-- Extremal-eigenvalue formula for `SimpleGraph.convexAdjSpread`:
`G.convexAdjSpread α = λ_max(A_α(G)) - λ_min(A_α(G))`. -/
theorem convexAdjSpread_eq_maxEigenvalue_sub_minEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) :
    G.convexAdjSpread α =
      (G.isSymm_convexAdjMatrix α).maxEigenvalue -
        (G.isSymm_convexAdjMatrix α).minEigenvalue :=
  (G.isSymm_convexAdjMatrix α).realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue

/-- At `α = 1 / 2`, twice `G.convexAdjSpread (1 / 2)` equals the spectral spread of the signless
Laplacian `G.signlessLapMatrix ℝ`. -/
theorem convexAdjSpread_half (G : SimpleGraph V) [DecidableRel G.Adj] :
    (2 : ℝ) * G.convexAdjSpread (1 / 2) = (G.signlessLapMatrix ℝ).realSpectralSpread := by
  rw [← G.two_smul_convexAdjMatrix_half, Matrix.realSpectralSpread_smul, abs_of_pos zero_lt_two,
    convexAdjSpread_def]

/-- At `α = 1 / 2`, twice `G.convexAdjSpread (1 / 2)` equals the difference between the largest and
smallest eigenvalues of `G.signlessLapMatrix ℝ`. -/
theorem convexAdjSpread_half_eq_maxEigenvalue_sub_minEigenvalue (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (2 : ℝ) * G.convexAdjSpread (1 / 2) =
      (G.isSymm_signlessLapMatrix ℝ).maxEigenvalue -
        (G.isSymm_signlessLapMatrix ℝ).minEigenvalue := by
  rw [G.convexAdjSpread_half,
    (G.isSymm_signlessLapMatrix ℝ).realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue]

/-- Isomorphic finite simple graphs have equal convex adjacency spectral spreads for every `α`. -/
theorem Iso.convexAdjSpread_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (α : ℝ) :
    G.convexAdjSpread α = H.convexAdjSpread α := by
  rw [convexAdjSpread_def, convexAdjSpread_def, ← e.reindex_convexAdjMatrix α,
    Matrix.realSpectralSpread_reindex]

end ConvexAdjSpread

/-! ### 2. Canonical Kite Graph `Ki_{n, n - 1}` and Clique Spectral Lower Bound -/

section KiteGraph

/-- The canonical **kite graph** $Ki_{n, n - 1}$ on `Fin n`, obtained by forming a clique on the
first `n - 1` vertices `{0, …, n - 2}` and attaching the pendant vertex `n - 1` to the apex vertex
`0`. -/
def kiteGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧ ((u.val < n - 1 ∧ v.val < n - 1) ∨
      (u.val = 0 ∧ v.val = n - 1) ∨ (v.val = 0 ∧ u.val = n - 1))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Computable decidability of adjacency in `SimpleGraph.kiteGraph n`. -/
instance instDecidableRelKiteGraphAdj (n : ℕ) : DecidableRel (kiteGraph n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    (u ≠ v ∧ ((u.val < n - 1 ∧ v.val < n - 1) ∨
      (u.val = 0 ∧ v.val = n - 1) ∨ (v.val = 0 ∧ u.val = n - 1))))

/-- Adjacency characterization in `SimpleGraph.kiteGraph n`. -/
@[simp, grind =]
theorem kiteGraph_adj {n : ℕ} {u v : Fin n} :
    (kiteGraph n).Adj u v ↔
      u ≠ v ∧ ((u.val < n - 1 ∧ v.val < n - 1) ∨
        (u.val = 0 ∧ v.val = n - 1) ∨ (v.val = 0 ∧ u.val = n - 1)) :=
  Iff.rfl

private lemma isUniversal_kiteGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    (kiteGraph n).IsUniversal ⟨0, by omega⟩ := by
  intro v hv
  rw [kiteGraph_adj]
  refine ⟨hv, ?_⟩
  have hv_lt : v.val < n := v.isLt
  by_cases hlt : v.val < n - 1
  · exact Or.inl ⟨by dsimp; omega, hlt⟩
  · exact Or.inr (Or.inl ⟨rfl, by omega⟩)

/-- For `1 ≤ n`, `SimpleGraph.kiteGraph n` is connected. -/
theorem connected_kiteGraph {n : ℕ} (hn : 1 ≤ n) : (kiteGraph n).Connected := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact ⟨fun u v ↦ by fin_cases u; fin_cases v; exact .refl _⟩
  · exact .of_isUniversal (isUniversal_kiteGraph_zero hn2)

/-- On `2` vertices, `kiteGraph 2` coincides with the complete graph `⊤` on `Fin 2`. -/
theorem kiteGraph_two_eq_top : kiteGraph 2 = (⊤ : SimpleGraph (Fin 2)) := by
  ext u v
  simp only [kiteGraph_adj, top_adj, ne_eq, Fin.ext_iff]
  omega

private lemma neighborFinset_kiteGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    (kiteGraph n).neighborFinset ⟨0, by omega⟩ = ({⟨0, by omega⟩} : Finset (Fin n))ᶜ := by
  ext v
  simp only [mem_neighborFinset, Finset.mem_compl, Finset.mem_singleton]
  exact ⟨fun h hv ↦ (kiteGraph n).ne_of_adj h hv.symm,
    fun hv ↦ isUniversal_kiteGraph_zero hn (Ne.symm hv)⟩

private lemma neighborFinset_kiteGraph_mid {n : ℕ} {i : Fin n} (hi0 : 0 < i.val)
    (hin : i.val < n - 1) :
    (kiteGraph n).neighborFinset i =
      ({i, ⟨n - 1, by omega⟩} : Finset (Fin n))ᶜ := by
  ext v
  have hv_lt : v.val < n := v.isLt
  simp only [mem_neighborFinset, kiteGraph_adj, Finset.mem_compl, Finset.mem_insert,
    Finset.mem_singleton, ne_eq, Fin.ext_iff]
  omega

private lemma neighborFinset_kiteGraph_last {n : ℕ} (hn : 2 ≤ n) :
    (kiteGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨0, by omega⟩} := by
  ext v
  rw [mem_neighborFinset, Finset.mem_singleton, kiteGraph_adj]
  constructor
  · rintro ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨hv0, _⟩⟩
    · change n - 1 < n - 1 at h1; omega
    · change n - 1 = 0 at h1; omega
    · exact Fin.ext hv0
  · rintro rfl
    refine ⟨?_, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    intro h
    have hv := congrArg Fin.val h
    change n - 1 = 0 at hv
    omega

private lemma card_filter_mid_fin {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ 0 < i.val ∧ i.val < n - 1).card = n - 2 := by
  let emb : Fin (n - 2) ↪ Fin n :=
    ⟨fun k ↦ ⟨k.val + 1, by omega⟩, fun a b h ↦ Fin.ext (by
      have hv := congrArg Fin.val h
      dsimp at hv
      omega)⟩
  have himg : Finset.univ.map emb =
      Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i.val < n - 1) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨k, rfl⟩
      change 0 < k.val + 1 ∧ k.val + 1 < n - 1
      have hk := k.isLt
      omega
    · rintro ⟨hi0, hin⟩
      refine ⟨⟨i.val - 1, by omega⟩, Fin.ext ?_⟩
      change i.val - 1 + 1 = i.val
      omega
  rw [← himg, Finset.card_map, Finset.card_fin]

/-- For `2 ≤ n`, the apex vertex `0` in `kiteGraph n` has degree `n - 1`. -/
theorem degree_kiteGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    (kiteGraph n).degree ⟨0, by omega⟩ = n - 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_kiteGraph_zero hn, Finset.card_compl,
    Finset.card_singleton, Fintype.card_fin]

/-- Every non-apex clique vertex `i` (`0 < i.val < n - 1`) in `kiteGraph n` has degree `n - 2`. -/
theorem degree_kiteGraph_mid {n : ℕ} {i : Fin n} (hi0 : 0 < i.val) (hin : i.val < n - 1) :
    (kiteGraph n).degree i = n - 2 := by
  have hne : i ≠ ⟨n - 1, by omega⟩ := by
    intro h
    have hv : i.val = n - 1 := congrArg Fin.val h
    omega
  rw [← card_neighborFinset_eq_degree, neighborFinset_kiteGraph_mid hi0 hin, Finset.card_compl,
    Finset.card_pair hne, Fintype.card_fin]

/-- For `2 ≤ n`, the pendant vertex `n - 1` in `kiteGraph n` has degree `1`. -/
theorem degree_kiteGraph_last {n : ℕ} (hn : 2 ≤ n) :
    (kiteGraph n).degree ⟨n - 1, by omega⟩ = 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_kiteGraph_last hn, Finset.card_singleton]

/-- For `2 ≤ n`, `kiteGraph n` has minimum degree `1`. -/
theorem minDegree_kiteGraph {n : ℕ} (hn : 2 ≤ n) : (kiteGraph n).minDegree = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine le_antisymm ?_ ((kiteGraph n).le_minDegree_of_forall_le_degree 1 fun v ↦ ?_)
  · exact ((kiteGraph n).minDegree_le_degree ⟨n - 1, by omega⟩).trans_eq (degree_kiteGraph_last hn)
  · by_cases hv0 : v.val = 0
    · have hv : v = ⟨0, by omega⟩ := Fin.ext hv0
      rw [hv, degree_kiteGraph_zero hn]
      omega
    · by_cases hvn : v.val < n - 1
      · rw [degree_kiteGraph_mid (Nat.pos_of_ne_zero hv0) hvn]
        omega
      · have hv_lt : v.val < n := v.isLt
        have hv : v = ⟨n - 1, by omega⟩ := Fin.ext (by change v.val = n - 1; omega)
        rw [hv, degree_kiteGraph_last hn]

/-- For `2 ≤ n`, `kiteGraph n` has `(n - 1).choose 2 + 1` edges. -/
theorem card_edgeFinset_kiteGraph {n : ℕ} (hn : 2 ≤ n) :
    (kiteGraph n).edgeFinset.card = (n - 1).choose 2 + 1 := by
  have hhs := (kiteGraph n).sum_degrees_eq_twice_card_edges
  have hmid_card := card_filter_mid_fin hn
  have hpart : (∑ v : Fin n, (kiteGraph n).degree v) =
      (kiteGraph n).degree ⟨0, by omega⟩ +
        (∑ v ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i.val < n - 1),
          (kiteGraph n).degree v) +
        (kiteGraph n).degree ⟨n - 1, by omega⟩ := by
    have h0n : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
      simp [Fin.ext_iff]
      omega
    have huniv : (Finset.univ : Finset (Fin n)) =
        insert ⟨0, by omega⟩
          (insert ⟨n - 1, by omega⟩
            (Finset.univ.filter fun i : Fin n ↦ 0 < i.val ∧ i.val < n - 1)) := by
      ext v
      have hv_lt : v.val < n := v.isLt
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
        Fin.ext_iff]
      omega
    conv_lhs => rw [huniv]
    rw [Finset.sum_insert (by simp [h0n]), Finset.sum_insert (by simp)]
    omega
  have hmid_sum :
      (∑ v ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i.val < n - 1),
        (kiteGraph n).degree v) = (n - 2) * (n - 2) := by
    rw [Finset.sum_congr rfl fun v hv ↦
      degree_kiteGraph_mid (Finset.mem_filter.mp hv).2.1 (Finset.mem_filter.mp hv).2.2,
      Finset.sum_const, hmid_card, smul_eq_mul]
  rw [hpart, degree_kiteGraph_zero hn, hmid_sum, degree_kiteGraph_last hn] at hhs
  have hchoose := Nat.choose_two_right (n - 1)
  have hmul2 : 2 * (n - 1).choose 2 = (n - 1) * (n - 2) := by
    rw [show n - 1 - 1 = n - 2 by omega] at hchoose
    have hdvd : 2 ∣ (n - 1) * (n - 2) := by
      rcases Nat.even_or_odd (n - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (n - 2), by rw [hk]; ring⟩
      · have h2 : n - 2 = 2 * k := by omega
        exact ⟨(n - 1) * k, by rw [h2]; ring⟩
    rw [hchoose]
    exact Nat.mul_div_cancel' hdvd
  have hident : (n - 1) + (n - 2) * (n - 2) + 1 = (n - 1) * (n - 2) + 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h1 : m + 2 - 1 = m + 1 := by omega
    have h2 : m + 2 - 2 = m := by omega
    rw [h1, h2]
    ring
  omega

/-- Canonical graph isomorphism between the induced subgraph of `kiteGraph n` on
`{u : Fin n | u.val < n - 1}` and the complete graph `⊤ : SimpleGraph (Fin (n - 1))`. -/
def kiteGraphCliqueIso {n : ℕ} (hn : 2 ≤ n) :
    (kiteGraph n).induce {u : Fin n | u.val < n - 1} ≃g (⊤ : SimpleGraph (Fin (n - 1))) where
  toFun u := ⟨u.val.val, u.property⟩
  invFun i := ⟨⟨i.val, by omega⟩, i.isLt⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, top_adj, induce_adj, kiteGraph_adj, ne_eq, Fin.ext_iff]
    exact ⟨fun h ↦ ⟨h, Or.inl ⟨u.property, v.property⟩⟩, fun h ↦ h.1⟩

/-- For every `2 ≤ n` and `0 ≤ α < 1`, the largest eigenvalue of `(kiteGraph n).convexAdjMatrix α`
is strictly greater than `n - 2`. -/
theorem sub_two_lt_maxEigenvalue_convexAdjMatrix_kiteGraph {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (n : ℝ) - 2 < ((kiteGraph n).isSymm_convexAdjMatrix α).maxEigenvalue := by
  have hm_pos : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hm_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
  have hd_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by simpa using Nat.cast_sub (R := ℝ) hn
  let c : ℝ := (Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hm_pos)
  have hc_sq : c * c = (((n - 1 : ℕ) : ℝ))⁻¹ := by
    simp only [c, ← mul_inv, Real.mul_self_sqrt hm_pos.le]
  let y : Fin n → ℝ := fun i ↦ if i.val < n - 1 then c else 0
  have hy_lt : ∀ {i : Fin n}, i.val < n - 1 → y i = c := fun hi ↦
    ite_eq_left_iff.mpr fun h ↦ absurd hi h
  have hy0 : y ⟨0, by omega⟩ = c := hy_lt (by change 0 < n - 1; omega)
  have hyn : y ⟨n - 1, by omega⟩ = 0 := by simp [y]
  have hcard_lt : (Finset.univ.filter fun i : Fin n ↦ i.val < n - 1).card = n - 1 := by
    let emb : Fin (n - 1) ↪ Fin n :=
      ⟨fun k ↦ ⟨k.val, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have himg : Finset.univ.map emb = Finset.univ.filter (fun i : Fin n ↦ i.val < n - 1) := by
      ext i; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.isLt, fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩⟩
    rw [← himg, Finset.card_map, Finset.card_fin]
  have hy_unit : y ⬝ᵥ y = 1 := by
    simp only [dotProduct, y]
    have hterm : ∀ i : Fin n,
        (if i.val < n - 1 then c else 0) * (if i.val < n - 1 then c else 0) =
          if i.val < n - 1 then c * c else 0 := fun i ↦ by split_ifs <;> ring
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, hcard_lt, nsmul_eq_mul, hc_sq,
      mul_inv_cancel₀ hm_pos.ne']
  have hsum_y : ∑ u : Fin n, y u = ((n - 1 : ℕ) : ℝ) * c := by
    simp only [y, ← Finset.sum_filter, Finset.sum_const, hcard_lt, nsmul_eq_mul]
  have hAy_zero : ((kiteGraph n).convexAdjMatrix α *ᵥ y) ⟨0, by omega⟩ =
      ((n : ℝ) - 2 + α) * c := by
    rw [convexAdjMatrix_mulVec_apply, degree_kiteGraph_zero hn, neighborFinset_kiteGraph_zero hn]
    have hcompl := Finset.sum_compl_add_sum ({⟨0, by omega⟩} : Finset (Fin n)) y
    rw [Finset.sum_singleton, hy0, hsum_y] at hcompl
    have hsum0 : ∑ u ∈ ({⟨0, by omega⟩} : Finset (Fin n))ᶜ, y u = ((n - 1 : ℕ) : ℝ) * c - c := by
      linarith
    rw [hy0, hsum0, hm_cast]; ring
  have hAy_mid : ∀ i : Fin n, 0 < i.val → i.val < n - 1 →
      ((kiteGraph n).convexAdjMatrix α *ᵥ y) i = ((n : ℝ) - 2) * c := fun i hi0 hin ↦ by
    rw [convexAdjMatrix_mulVec_apply, degree_kiteGraph_mid hi0 hin,
      neighborFinset_kiteGraph_mid hi0 hin]
    have hne : i ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
      have hv : i.val = n - 1 := congrArg Fin.val h; omega
    have hcompl := Finset.sum_compl_add_sum ({i, ⟨n - 1, by omega⟩} : Finset (Fin n)) y
    rw [Finset.sum_pair hne, hy_lt hin, hyn, add_zero, hsum_y] at hcompl
    have hsum_i : ∑ u ∈ ({i, ⟨n - 1, by omega⟩} : Finset (Fin n))ᶜ, y u =
        ((n - 1 : ℕ) : ℝ) * c - c := by linarith
    rw [hy_lt hin, hsum_i, hd_cast, hm_cast]; ring
  have hAy_last : ((kiteGraph n).convexAdjMatrix α *ᵥ y) ⟨n - 1, by omega⟩ = (1 - α) * c := by
    rw [convexAdjMatrix_mulVec_apply, degree_kiteGraph_last hn, neighborFinset_kiteGraph_last hn,
      Finset.sum_singleton, hyn, hy0]; ring
  have hquad : y ⬝ᵥ ((kiteGraph n).convexAdjMatrix α *ᵥ y) =
      ((n : ℝ) - 2) + α / ((n - 1 : ℕ) : ℝ) := by
    have hterm : ∀ i : Fin n,
        y i * ((kiteGraph n).convexAdjMatrix α *ᵥ y) i =
          (if i = ⟨0, by omega⟩ then ((n : ℝ) - 2 + α) * (c * c) else 0) +
          (if ¬ i.val = 0 ∧ i.val < n - 1 then ((n : ℝ) - 2) * (c * c) else 0) := fun i ↦ by
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi]
        simp only [↓reduceIte, not_true_eq_false, false_and, add_zero, hAy_zero, hy0]
        ring
      · have hne : i ≠ ⟨0, by omega⟩ := fun h ↦ hi0 (congrArg Fin.val h)
        by_cases hin : i.val < n - 1
        · simp only [hne, hi0, hin, not_false_eq_true, and_self, ↓reduceIte, zero_add,
            hAy_mid i (Nat.pos_of_ne_zero hi0) hin, hy_lt hin]; ring
        · simp [hne, hi0, hin, y]
    have hmid_card :
        (Finset.univ.filter fun i : Fin n ↦ ¬ i.val = 0 ∧ i.val < n - 1).card = n - 2 := by
      rw [show (Finset.univ.filter fun i : Fin n ↦ ¬ i.val = 0 ∧ i.val < n - 1) =
          Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i.val < n - 1) by
        ext i; simp [Nat.pos_iff_ne_zero]]
      exact card_filter_mid_fin hn
    simp only [dotProduct]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.sum_filter, Finset.sum_const, hmid_card, nsmul_eq_mul, hc_sq, hd_cast]
    have hm_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := hm_pos.ne'
    field_simp [hm_ne]; rw [hm_cast]; ring
  let hS := (kiteGraph n).isSymm_convexAdjMatrix α
  have hray := hS.dotProduct_mulVec_le_maxEigenvalue_mul y
  rw [hy_unit, mul_one, hquad] at hray
  have hα_div_nonneg : 0 ≤ α / ((n - 1 : ℕ) : ℝ) := div_nonneg hα0 hm_pos.le
  refine lt_of_le_of_ne (by linarith) fun heq ↦ ?_
  have hα_div_zero : α / ((n - 1 : ℕ) : ℝ) = 0 := by linarith
  have hdot_eq : y ⬝ᵥ ((kiteGraph n).convexAdjMatrix α *ᵥ y) = hS.maxEigenvalue * (y ⬝ᵥ y) := by
    rw [hquad, hy_unit, mul_one, hα_div_zero, add_zero, heq]
  have hcoord := congrFun (hS.mulVec_eq_maxEigenvalue_smul_of_dotProduct hdot_eq) ⟨n - 1, by omega⟩
  rw [hAy_last, Pi.smul_apply, smul_eq_mul, hyn, mul_zero] at hcoord
  exact (mul_pos (sub_pos.mpr hα1) hc_pos).ne' hcoord

/-- Structural characterization of isomorphism to `SimpleGraph.kiteGraph (Fintype.card V)` for
`3 ≤ Fintype.card V`: a finite simple graph `G` is isomorphic to $Ki_{|V|, |V| - 1}$ if and only if
`G` is connected and admits a degree-`1` vertex `w` whose deletion leaves a complete graph. -/
theorem nonempty_iso_kiteGraph_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V) :
    Nonempty (G ≃g kiteGraph (Fintype.card V)) ↔
      G.Connected ∧ ∃ w : V, G.degree w = 1 ∧
        ∀ u : V, u ≠ w → ∀ v : V, v ≠ w → u ≠ v → G.Adj u v := by
  classical
  set n := Fintype.card V with hn_def
  constructor
  · rintro ⟨e⟩
    refine ⟨e.symm.connected_iff.mp (connected_kiteGraph (by omega)),
      e.symm ⟨n - 1, by omega⟩, ?_, ?_⟩
    · rw [← e.degree_eq (e.symm ⟨n - 1, by omega⟩), e.apply_symm_apply,
        degree_kiteGraph_last (by omega)]
    · intro u hu v hv huv
      rw [← e.map_adj_iff, kiteGraph_adj]
      have heu : (e u).val ≠ n - 1 := fun h ↦
        hu (by simpa using congrArg e.symm (show e u = ⟨n - 1, by omega⟩ from Fin.ext h))
      have hev : (e v).val ≠ n - 1 := fun h ↦
        hv (by simpa using congrArg e.symm (show e v = ⟨n - 1, by omega⟩ from Fin.ext h))
      have := (e u).isLt; have := (e v).isLt
      exact ⟨e.injective.ne huv, Or.inl ⟨by omega, by omega⟩⟩
  · rintro ⟨_, w, hw_deg, hclique⟩
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_one] at hw_deg
    obtain ⟨u₀, hu₀_eq⟩ := hw_deg
    have hwu₀ : G.Adj w u₀ := (G.mem_neighborFinset w u₀).mp
      (hu₀_eq ▸ Finset.mem_singleton_self u₀)
    have hu₀_ne_w : u₀ ≠ w := (G.ne_of_adj hwu₀).symm
    have hw_adj_iff : ∀ x : V, G.Adj w x ↔ x = u₀ := fun x ↦ by
      rw [← G.mem_neighborFinset w x, hu₀_eq, Finset.mem_singleton]
    let R := {x : V // x ≠ u₀ ∧ x ≠ w}
    let M := {i : Fin n // 0 < i.val ∧ i.val < n - 1}
    have hcard_R : Fintype.card R = n - 2 := by
      rw [Fintype.card_subtype, show (Finset.univ.filter fun x : V ↦ x ≠ u₀ ∧ x ≠ w) =
        ({u₀, w} : Finset V)ᶜ by ext x; simp, Finset.card_compl, Finset.card_pair hu₀_ne_w,
        ← hn_def]
    have hcard_M : Fintype.card M = n - 2 :=
      (Fintype.card_subtype _).trans (card_filter_mid_fin (by omega))
    let φ : R ≃ M := Fintype.equivOfCardEq (hcard_R.trans hcard_M.symm)
    let toKite : V → Fin n := fun x ↦
      if hx0 : x = u₀ then ⟨0, by omega⟩
      else if hxw : x = w then ⟨n - 1, by omega⟩
      else (φ ⟨x, ⟨hx0, hxw⟩⟩).val
    let fromKite : Fin n → V := fun i ↦
      if hi0 : i.val = 0 then u₀
      else if _ : i.val = n - 1 then w
      else (φ.symm ⟨i, ⟨Nat.pos_of_ne_zero hi0, by have := i.isLt; omega⟩⟩).val
    have hleft : Function.LeftInverse fromKite toKite := fun x ↦ by
      by_cases hx0 : x = u₀
      · subst hx0; simp [toKite, fromKite]
      · by_cases hxw : x = w
        · subst hxw; simp [toKite, hx0, fromKite, show n - 1 ≠ 0 by omega]
        · have hφ := (φ ⟨x, ⟨hx0, hxw⟩⟩).property
          have h1 : (φ ⟨x, ⟨hx0, hxw⟩⟩).val.val ≠ 0 := by omega
          have h2 : (φ ⟨x, ⟨hx0, hxw⟩⟩).val.val ≠ n - 1 := by omega
          dsimp only [toKite, fromKite]; split_ifs
          exact congrArg Subtype.val (φ.symm_apply_apply ⟨x, ⟨hx0, hxw⟩⟩)
    have hright : Function.RightInverse fromKite toKite := fun i ↦ by
      by_cases hi0 : i.val = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; simp [fromKite, toKite]
      · by_cases hin : i.val = n - 1
        · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext hin]
          simp [fromKite, show n - 1 ≠ 0 by omega, toKite, hu₀_ne_w.symm]
        · have hi_mem : 0 < i.val ∧ i.val < n - 1 :=
            ⟨Nat.pos_of_ne_zero hi0, by have := i.isLt; omega⟩
          have hψ := (φ.symm ⟨i, hi_mem⟩).property
          have h1 : (φ.symm ⟨i, hi_mem⟩).val ≠ u₀ := hψ.1
          have h2 : (φ.symm ⟨i, hi_mem⟩).val ≠ w := hψ.2
          dsimp only [fromKite, toKite]; split_ifs
          exact congrArg Subtype.val (φ.apply_symm_apply ⟨i, hi_mem⟩)
    let eEquiv : V ≃ Fin n := ⟨toKite, fromKite, hleft, hright⟩
    have hval_lt_iff : ∀ x : V, (toKite x).val < n - 1 ↔ x ≠ w := fun x ↦ by
      dsimp only [toKite]; split_ifs with hx0 hxw
      · exact ⟨fun _ ↦ hx0 ▸ hu₀_ne_w, fun _ ↦ by change 0 < n - 1; omega⟩
      · exact ⟨fun hlt ↦ absurd hlt (Nat.lt_irrefl _), fun h ↦ absurd hxw h⟩
      · exact ⟨fun _ ↦ hxw, fun _ ↦ (φ ⟨x, ⟨hx0, hxw⟩⟩).property.2⟩
    have hval_zero_iff : ∀ x : V, (eEquiv x).val = 0 ↔ x = u₀ := fun x ↦
      ⟨fun h0 ↦ eEquiv.injective (Fin.ext (by rw [h0]; simp [eEquiv, toKite])),
        fun hx ↦ by subst hx; simp [eEquiv, toKite]⟩
    have hval_last_iff : ∀ x : V, (eEquiv x).val = n - 1 ↔ x = w := fun x ↦
      ⟨fun hl ↦ eEquiv.injective (Fin.ext (by rw [hl]; simp [eEquiv, toKite, hu₀_ne_w.symm])),
        fun hx ↦ by subst hx; simp [eEquiv, toKite, hu₀_ne_w.symm]⟩
    refine ⟨{
      toEquiv := eEquiv
      map_rel_iff' := fun {x y} ↦ by
        change (kiteGraph n).Adj (eEquiv x) (eEquiv y) ↔ G.Adj x y
        rw [kiteGraph_adj, eEquiv.injective.ne_iff, hval_zero_iff, hval_last_iff,
          hval_zero_iff, hval_last_iff, show (eEquiv x).val < n - 1 ↔ x ≠ w from hval_lt_iff x,
          show (eEquiv y).val < n - 1 ↔ y ≠ w from hval_lt_iff y]
        refine ⟨?_, fun hadj ↦ ⟨G.ne_of_adj hadj, ?_⟩⟩
        · rintro ⟨hxy, ⟨hxw, hyw⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact hclique x hxw y hyw hxy
          · exact hwu₀.symm
          · exact hwu₀
        · by_cases hxw : x = w
          · subst hxw; exact Or.inr (Or.inr ⟨(hw_adj_iff y).mp hadj, rfl⟩)
          · by_cases hyw : y = w
            · subst hyw; exact Or.inr (Or.inl ⟨(hw_adj_iff x).mp hadj.symm, rfl⟩)
            · exact Or.inl ⟨hxw, hyw⟩
    }⟩

end KiteGraph

/-! ### 3. The Lin–Miao–Guo Conjecture on Maximum $A_\alpha$-Spread -/

section OpenConjecture

private def isoMapEquiv {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    G ≃g G.map e.toEmbedding where
  toEquiv := e
  map_rel_iff' {u v} := by
    simp only [map_adj]
    exact ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ by rwa [e.injective ha, e.injective hb] at hab,
      fun h ↦ ⟨u, v, h, rfl, rfl⟩⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Object-wise **Lin–Miao–Guo spread predicate**: a finite simple graph `G` at parameter `α`
satisfies the Lin–Miao–Guo extremal property if connectedness of `G` implies
`G.convexAdjSpread α ≤ (kiteGraph (Fintype.card V)).convexAdjSpread α`, with equality if and only if
`G` is isomorphic to `kiteGraph (Fintype.card V)`. -/
def LinMiaoGuoSpreadAt (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : Prop :=
  G.Connected →
    G.convexAdjSpread α ≤ (kiteGraph (Fintype.card V)).convexAdjSpread α ∧
      (G.convexAdjSpread α = (kiteGraph (Fintype.card V)).convexAdjSpread α ↔
        Nonempty (G ≃g kiteGraph (Fintype.card V)))

/-- Definitional unfolding of `SimpleGraph.LinMiaoGuoSpreadAt`. -/
theorem linMiaoGuoSpreadAt_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    G.LinMiaoGuoSpreadAt α =
      (G.Connected →
        G.convexAdjSpread α ≤ (kiteGraph (Fintype.card V)).convexAdjSpread α ∧
          (G.convexAdjSpread α = (kiteGraph (Fintype.card V)).convexAdjSpread α ↔
            Nonempty (G ≃g kiteGraph (Fintype.card V)))) :=
  rfl

/-- Logical characterization of `SimpleGraph.LinMiaoGuoSpreadAt`. -/
@[simp, grind =]
theorem linMiaoGuoSpreadAt_iff (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    G.LinMiaoGuoSpreadAt α ↔
      (G.Connected →
        G.convexAdjSpread α ≤ (kiteGraph (Fintype.card V)).convexAdjSpread α ∧
          (G.convexAdjSpread α = (kiteGraph (Fintype.card V)).convexAdjSpread α ↔
            Nonempty (G ≃g kiteGraph (Fintype.card V)))) :=
  Iff.rfl

/-- Graph isomorphisms preserve `SimpleGraph.LinMiaoGuoSpreadAt`. -/
theorem Iso.linMiaoGuoSpreadAt_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (α : ℝ) :
    G.LinMiaoGuoSpreadAt α ↔ H.LinMiaoGuoSpreadAt α := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have hiso_iff : Nonempty (G ≃g kiteGraph (Fintype.card V)) ↔
      Nonempty (H ≃g kiteGraph (Fintype.card W)) := by
    rw [hcard]
    exact ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩
  rw [SimpleGraph.linMiaoGuoSpreadAt_iff G, SimpleGraph.linMiaoGuoSpreadAt_iff H,
    e.connected_iff, e.convexAdjSpread_eq α, hiso_iff, hcard]

/-- **Lin–Miao–Guo Conjecture (2020)** (open; Z. Lin, L. Miao, and S. Guo, *The $A_\alpha$-spread
of a graph*, Linear Algebra Appl. 606 (2020), 1–22): for every order `5 ≤ n`, every connected
simple graph `G` on `n` vertices, and every `1 / 2 ≤ α < 1`, the convex adjacency spectral spread
`G.convexAdjSpread α` is bounded above by `(kiteGraph n).convexAdjSpread α`, with equality if and
only if `G` is isomorphic to `kiteGraph n`. -/
def LinMiaoGuoSpreadConjecture : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (α : ℝ),
    1 / 2 ≤ α → α < 1 → G.LinMiaoGuoSpreadAt α

/-- Definitional unfolding of `SimpleGraph.LinMiaoGuoSpreadConjecture`. -/
theorem linMiaoGuoSpreadConjecture_def :
    LinMiaoGuoSpreadConjecture =
      ∀ (n : ℕ), 5 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (α : ℝ),
        1 / 2 ≤ α → α < 1 → G.LinMiaoGuoSpreadAt α :=
  rfl

/-- Instantiates `SimpleGraph.LinMiaoGuoSpreadConjecture` at any finite simple graph `G` on an
arbitrary `[Fintype V] [DecidableEq V]` vertex type with `5 ≤ Fintype.card V`. -/
theorem LinMiaoGuoSpreadConjecture.at (h : LinMiaoGuoSpreadConjecture)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 5 ≤ Fintype.card V)
    {α : ℝ} (hα_lo : 1 / 2 ≤ α) (hα_hi : α < 1) :
    G.LinMiaoGuoSpreadAt α := by
  classical
  let e := Fintype.equivFin V
  let instDec : DecidableRel (G.map e.toEmbedding).Adj := Classical.decRel _
  let iso : G ≃g G.map e.toEmbedding := isoMapEquiv G e
  exact (@Iso.linMiaoGuoSpreadAt_iff _ _ _ _ _ _ G (G.map e.toEmbedding) _ instDec iso α).mpr
    (@h (Fintype.card V) hcard (G.map e.toEmbedding) instDec α hα_lo hα_hi)

end OpenConjecture

/-! ### 4. Concrete `[Nontrivial]` and `n = 4` Sharpness Witnesses -/

section Witnesses

/-- For every `α ≤ 1`, the `2`-vertex kite graph `kiteGraph 2` ($K_2$) has convex adjacency
spectral spread `2 * (1 - α)`. -/
theorem convexAdjSpread_kiteGraph_two {α : ℝ} (hα : α ≤ 1) :
    (kiteGraph 2).convexAdjSpread α = 2 * (1 - α) := by
  let hS := (kiteGraph 2).isSymm_convexAdjMatrix α
  have hquad : ∀ x : Fin 2 → ℝ,
      x ⬝ᵥ ((kiteGraph 2).convexAdjMatrix α *ᵥ x) =
        α * (x 0 ^ 2 + x 1 ^ 2) + 2 * (1 - α) * (x 0 * x 1) := fun x ↦ by
    have hd0 : (kiteGraph 2).degree 0 = 1 := degree_kiteGraph_zero le_rfl
    have hd1 : (kiteGraph 2).degree 1 = 1 := degree_kiteGraph_last le_rfl
    have hadj01 : (kiteGraph 2).Adj 0 1 := by simp
    have hadj10 : (kiteGraph 2).Adj 1 0 := by simp
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, convexAdjMatrix_apply_self, hd0, hd1,
      Nat.cast_one, mul_one, convexAdjMatrix_apply_of_adj α hadj01,
      convexAdjMatrix_apply_of_adj α hadj10]
    ring
  have hmax : hS.maxEigenvalue = 1 := by
    refine le_antisymm ?_ ?_
    · refine hS.maxEigenvalue_le_of_forall_le_dotProduct fun x ↦ ?_
      rw [hquad x]
      simp only [dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0 - x 1)]
    · have hv : (![(1 : ℝ), 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
        have h0 := congrFun h 0; norm_num at h0
      have heig : (kiteGraph 2).convexAdjMatrix α *ᵥ ![(1 : ℝ), 1] = (1 : ℝ) • ![(1 : ℝ), 1] := by
        have hd0 : (kiteGraph 2).degree 0 = 1 := degree_kiteGraph_zero le_rfl
        have hd1 : (kiteGraph 2).degree 1 = 1 := degree_kiteGraph_last le_rfl
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hd0, hd1]
      exact (hS.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).2
  have hmin : hS.minEigenvalue = 2 * α - 1 := by
    refine le_antisymm ?_ ?_
    · have hv : (![(1 : ℝ), -1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
        have h0 := congrFun h 0; norm_num at h0
      have heig : (kiteGraph 2).convexAdjMatrix α *ᵥ ![(1 : ℝ), -1] =
          (2 * α - 1 : ℝ) • ![(1 : ℝ), -1] := by
        have hd0 : (kiteGraph 2).degree 0 = 1 := degree_kiteGraph_zero le_rfl
        have hd1 : (kiteGraph 2).degree 1 = 1 := degree_kiteGraph_last le_rfl
        ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hd0, hd1] <;> ring
      exact (hS.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).1
    · refine hS.le_minEigenvalue_of_forall_dotProduct_le fun x ↦ ?_
      rw [hquad x]
      simp only [dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0 + x 1)]
  rw [convexAdjSpread_eq_maxEigenvalue_sub_minEigenvalue, hmax, hmin]
  ring

private lemma quad_signlessLapMatrix_kiteGraph_four (x : Fin 4 → ℝ) :
    x ⬝ᵥ ((kiteGraph 4).signlessLapMatrix ℝ *ᵥ x) =
      3 * x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 + x 3 ^ 2 +
        2 * x 0 * x 1 + 2 * x 0 * x 2 + 2 * x 0 * x 3 + 2 * x 1 * x 2 := by
  have hd0 : (kiteGraph 4).degree 0 = 3 := degree_kiteGraph_zero (by decide)
  have hd1 : (kiteGraph 4).degree 1 = 2 :=
    degree_kiteGraph_mid (i := (1 : Fin 4)) (by decide) (by decide)
  have hd2 : (kiteGraph 4).degree 2 = 2 :=
    degree_kiteGraph_mid (i := (2 : Fin 4)) (by decide) (by decide)
  have hd3 : (kiteGraph 4).degree 3 = 1 := degree_kiteGraph_last (by decide)
  have hM : (kiteGraph 4).signlessLapMatrix ℝ =
      !![3, 1, 1, 1; 1, 2, 1, 0; 1, 1, 2, 0; 1, 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hd0, hd1, hd2, hd3]
  rw [hM]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Exact convex adjacency spectral spread of the `4`-vertex kite graph `kiteGraph 4` at
`α = 1 / 2`: `(kiteGraph 4).convexAdjSpread (1 / 2) = Real.sqrt 17 / 2`. -/
theorem convexAdjSpread_kiteGraph_four_half :
    (kiteGraph 4).convexAdjSpread (1 / 2) = Real.sqrt 17 / 2 := by
  let hS := (kiteGraph 4).isSymm_signlessLapMatrix ℝ
  let s := Real.sqrt 17
  have hs_sq : s ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs_gt4 : 4 < s := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs_lt5 : s < 5 := by
    rw [show (5 : ℝ) = Real.sqrt 25 by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let rPlus : ℝ := (5 + s) / 2
  let rMinus : ℝ := (5 - s) / 2
  have hd0 : (kiteGraph 4).degree 0 = 3 := degree_kiteGraph_zero (by decide)
  have hd1 : (kiteGraph 4).degree 1 = 2 :=
    degree_kiteGraph_mid (i := (1 : Fin 4)) (by decide) (by decide)
  have hd2 : (kiteGraph 4).degree 2 = 2 :=
    degree_kiteGraph_mid (i := (2 : Fin 4)) (by decide) (by decide)
  have hd3 : (kiteGraph 4).degree 3 = 1 := degree_kiteGraph_last (by decide)
  have heig_r : ∀ r ∈ ({rPlus, rMinus} : Set ℝ), r ∈ Set.Icc hS.minEigenvalue hS.maxEigenvalue := by
    intro r hr
    have hr_poly : r ^ 2 = 5 * r - 2 := by
      rcases hr with rfl | rfl <;> [dsimp [rPlus]; dsimp [rMinus]] <;> linear_combination hs_sq / 4
    let u : Fin 4 → ℝ := ![r + 1, r - 1, r - 1, r - 3]
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      have h3 := congrFun h0 0; simp only [u, Matrix.cons_val_zero, Pi.zero_apply] at h3
      rcases hr with rfl | rfl <;> [dsimp [rPlus] at h3; dsimp [rMinus] at h3] <;> linarith
    have hQu : (kiteGraph 4).signlessLapMatrix ℝ *ᵥ u = r • u := by
      ext i; fin_cases i <;>
        simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd0, hd1, hd2, hd3] <;>
        linear_combination -hr_poly
    exact hS.eigenvalue_mem_Icc_of_mulVec_eq_smul hu_ne hQu
  have hmax : hS.maxEigenvalue = rPlus := by
    refine le_antisymm ?_ (heig_r rPlus (Or.inl rfl)).2
    refine hS.maxEigenvalue_le_of_forall_le_dotProduct fun x ↦ ?_
    rw [quad_signlessLapMatrix_kiteGraph_four x]; simp only [dotProduct, Fin.sum_univ_four]
    let m : ℝ := (x 1 + x 2) / 2; let d : ℝ := (x 1 - x 2) / 2
    have h1 : x 1 = m + d := by dsimp [m, d]; ring
    have h2 : x 2 = m - d := by dsimp [m, d]; ring
    rw [h1, h2]
    set Qp : ℝ := (rPlus - 3) * x 0 ^ 2 - 4 * x 0 * m + 2 * (rPlus - 3) * m ^ 2 -
      2 * x 0 * x 3 + (rPlus - 1) * x 3 ^ 2
    have hquad_id :
        rPlus * (x 0 * x 0 + (m + d) * (m + d) + (m - d) * (m - d) + x 3 * x 3) -
          (3 * x 0 ^ 2 + 2 * (m + d) ^ 2 + 2 * (m - d) ^ 2 + x 3 ^ 2 +
            2 * x 0 * (m + d) + 2 * x 0 * (m - d) + 2 * x 0 * x 3 + 2 * (m + d) * (m - d)) =
        (rPlus - 1) * 2 * d ^ 2 + Qp := by dsimp [Qp]; ring
    have hsub_id : 2 * (s + 5) * (rPlus - 1) * Qp =
        2 * (s + 5) * ((rPlus - 1) * x 3 - x 0) ^ 2 + ((s + 5) * x 0 - 2 * (s + 3) * m) ^ 2 := by
      dsimp [Qp, rPlus]; linear_combination ((s + 5) / 2 * x 0 ^ 2 + (s + 3) * m ^ 2) * hs_sq
    have hc_pos : 0 < 2 * (s + 5) * (rPlus - 1) := by
      have : 0 < s + 5 := by linarith
      have : 0 < rPlus - 1 := by dsimp [rPlus]; linarith
      positivity
    have hQp_nn : 0 ≤ Qp := by
      refine nonneg_of_mul_nonneg_left ?_ hc_pos
      rw [mul_comm, hsub_id]; have : 0 ≤ s + 5 := by linarith
      positivity
    have hr_d : 0 ≤ (rPlus - 1) * 2 * d ^ 2 := by
      have : 0 ≤ rPlus - 1 := by dsimp [rPlus]; linarith
      positivity
    linarith
  have hmin : hS.minEigenvalue = rMinus := by
    refine le_antisymm (heig_r rMinus (Or.inr rfl)).1 ?_
    refine hS.le_minEigenvalue_of_forall_dotProduct_le fun x ↦ ?_
    rw [quad_signlessLapMatrix_kiteGraph_four x]; simp only [dotProduct, Fin.sum_univ_four]
    let m : ℝ := (x 1 + x 2) / 2; let d : ℝ := (x 1 - x 2) / 2
    have h1 : x 1 = m + d := by dsimp [m, d]; ring
    have h2 : x 2 = m - d := by dsimp [m, d]; ring
    rw [h1, h2]
    set Qm : ℝ := (3 - rMinus) * x 0 ^ 2 + 4 * x 0 * m + 2 * (3 - rMinus) * m ^ 2 +
      2 * x 0 * x 3 + (1 - rMinus) * x 3 ^ 2
    have hquad_id :
        (3 * x 0 ^ 2 + 2 * (m + d) ^ 2 + 2 * (m - d) ^ 2 + x 3 ^ 2 +
          2 * x 0 * (m + d) + 2 * x 0 * (m - d) + 2 * x 0 * x 3 + 2 * (m + d) * (m - d)) -
          rMinus * (x 0 * x 0 + (m + d) * (m + d) + (m - d) * (m - d) + x 3 * x 3) =
        (1 - rMinus) * 2 * d ^ 2 + Qm := by dsimp [Qm]; ring
    have hsub_id : 2 * (5 - s) * (1 - rMinus) * Qm =
        2 * (5 - s) * ((1 - rMinus) * x 3 + x 0) ^ 2 + ((5 - s) * x 0 - 2 * (3 - s) * m) ^ 2 := by
      dsimp [Qm, rMinus]; linear_combination ((5 - s) / 2 * x 0 ^ 2 + (3 - s) * m ^ 2) * hs_sq
    have hc_pos : 0 < 2 * (5 - s) * (1 - rMinus) := by
      have : 0 < 5 - s := by linarith
      have : 0 < 1 - rMinus := by dsimp [rMinus]; linarith
      positivity
    have hQm_nn : 0 ≤ Qm := by
      refine nonneg_of_mul_nonneg_left ?_ hc_pos
      rw [mul_comm, hsub_id]; have : 0 ≤ 5 - s := by linarith
      positivity
    have hr_d : 0 ≤ (1 - rMinus) * 2 * d ^ 2 := by
      have : 0 ≤ 1 - rMinus := by dsimp [rMinus]; linarith
      positivity
    linarith
  have h2 := (kiteGraph 4).convexAdjSpread_half_eq_maxEigenvalue_sub_minEigenvalue
  rw [hmax, hmin] at h2; dsimp [rPlus, rMinus, s] at h2; linarith

/-- The `4`-vertex diamond graph `completeGraphMinusEdge 4` ($K_4 - e$) is connected. -/
theorem connected_completeGraphMinusEdge_four : (completeGraphMinusEdge 4).Connected := by
  refine .of_isUniversal (v := (2 : Fin 4)) fun u hu ↦ ?_
  rw [completeGraphMinusEdge_adj]; refine ⟨hu, ?_⟩; fin_cases u <;> simp at hu ⊢

private lemma quad_signlessLapMatrix_completeGraphMinusEdge_four (x : Fin 4 → ℝ) :
    x ⬝ᵥ ((completeGraphMinusEdge 4).signlessLapMatrix ℝ *ᵥ x) =
      2 * x 0 ^ 2 + 2 * x 1 ^ 2 + 3 * x 2 ^ 2 + 3 * x 3 ^ 2 +
        2 * x 0 * x 2 + 2 * x 0 * x 3 + 2 * x 1 * x 2 + 2 * x 1 * x 3 + 2 * x 2 * x 3 := by
  have hd0 : (completeGraphMinusEdge 4).degree 0 = 2 :=
    degree_completeGraphMinusEdge_zero (by decide)
  have hd1 : (completeGraphMinusEdge 4).degree 1 = 2 :=
    degree_completeGraphMinusEdge_one (by decide)
  have hd2 : (completeGraphMinusEdge 4).degree 2 = 3 :=
    degree_completeGraphMinusEdge_of_two_le (v := (2 : Fin 4)) (by decide)
  have hd3 : (completeGraphMinusEdge 4).degree 3 = 3 :=
    degree_completeGraphMinusEdge_of_two_le (v := (3 : Fin 4)) (by decide)
  have hM : (completeGraphMinusEdge 4).signlessLapMatrix ℝ =
      !![2, 0, 1, 1; 0, 2, 1, 1; 1, 1, 3, 1; 1, 1, 1, 3] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hd0, hd1, hd2, hd3]
  rw [hM]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Exact convex adjacency spectral spread of the `4`-vertex diamond graph
`completeGraphMinusEdge 4` ($K_4 - e$) at `α = 1 / 2`:
`(completeGraphMinusEdge 4).convexAdjSpread (1 / 2) = Real.sqrt 5`. -/
theorem convexAdjSpread_completeGraphMinusEdge_four_half :
    (completeGraphMinusEdge 4).convexAdjSpread (1 / 2) = Real.sqrt 5 := by
  let hS := (completeGraphMinusEdge 4).isSymm_signlessLapMatrix ℝ
  let s := Real.sqrt 5
  have hs_sq : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs_gt2 : 2 < s := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hd0 : (completeGraphMinusEdge 4).degree 0 = 2 :=
    degree_completeGraphMinusEdge_zero (by decide)
  have hd1 : (completeGraphMinusEdge 4).degree 1 = 2 :=
    degree_completeGraphMinusEdge_one (by decide)
  have hd2 : (completeGraphMinusEdge 4).degree 2 = 3 :=
    degree_completeGraphMinusEdge_of_two_le (v := (2 : Fin 4)) (by decide)
  have hd3 : (completeGraphMinusEdge 4).degree 3 = 3 :=
    degree_completeGraphMinusEdge_of_two_le (v := (3 : Fin 4)) (by decide)
  have hmax : hS.maxEigenvalue = 3 + s := by
    refine le_antisymm ?_ ?_
    · refine hS.maxEigenvalue_le_of_forall_le_dotProduct fun x ↦ ?_
      rw [quad_signlessLapMatrix_completeGraphMinusEdge_four x]
      simp only [dotProduct, Fin.sum_univ_four]
      set Rd : ℝ := (3 + s) * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3) -
        (2 * x 0 ^ 2 + 2 * x 1 ^ 2 + 3 * x 2 ^ 2 + 3 * x 3 ^ 2 +
          2 * x 0 * x 2 + 2 * x 0 * x 3 + 2 * x 1 * x 2 + 2 * x 1 * x 3 + 2 * x 2 * x 3)
      have hid : 2 * (1 + s) * Rd =
          (1 + s) ^ 2 * (x 0 - x 1) ^ 2 + (1 + s) ^ 2 * (x 2 - x 3) ^ 2 +
            ((1 + s) * (x 0 + x 1) - 2 * (x 2 + x 3)) ^ 2 := by
        dsimp [Rd]; linear_combination (x 2 + x 3) ^ 2 * hs_sq
      have hc_pos : 0 < 2 * (1 + s) := by linarith
      have hRd_nn : 0 ≤ Rd := by
        refine nonneg_of_mul_nonneg_left ?_ hc_pos; rw [mul_comm, hid]; positivity
      linarith
    · let w : Fin 4 → ℝ := ![2, 2, 1 + s, 1 + s]
      have hw_ne : w ≠ 0 := fun h0 ↦ by have h := congrFun h0 0; norm_num [w] at h
      have hQw : (completeGraphMinusEdge 4).signlessLapMatrix ℝ *ᵥ w = (3 + s) • w := by
        ext i; fin_cases i
        · simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd0]
          ring
        · simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd1]
          ring
        · simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd2]
          linear_combination -hs_sq
        · simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd3]
          linear_combination -hs_sq
      exact (hS.eigenvalue_mem_Icc_of_mulVec_eq_smul hw_ne hQw).2
  have hmin : hS.minEigenvalue = 3 - s := by
    refine le_antisymm ?_ ?_
    · let w : Fin 4 → ℝ := ![2, 2, 1 - s, 1 - s]
      have hw_ne : w ≠ 0 := fun h0 ↦ by have h := congrFun h0 0; norm_num [w] at h
      have hQw : (completeGraphMinusEdge 4).signlessLapMatrix ℝ *ᵥ w = (3 - s) • w := by
        ext i; fin_cases i
        · simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd0]
          ring
        · simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd1]
          ring
        · simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd2]
          linear_combination -hs_sq
        · simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd3]
          linear_combination -hs_sq
      exact (hS.eigenvalue_mem_Icc_of_mulVec_eq_smul hw_ne hQw).1
    · refine hS.le_minEigenvalue_of_forall_dotProduct_le fun x ↦ ?_
      rw [quad_signlessLapMatrix_completeGraphMinusEdge_four x]
      simp only [dotProduct, Fin.sum_univ_four]
      set Rm : ℝ := (2 * x 0 ^ 2 + 2 * x 1 ^ 2 + 3 * x 2 ^ 2 + 3 * x 3 ^ 2 +
          2 * x 0 * x 2 + 2 * x 0 * x 3 + 2 * x 1 * x 2 + 2 * x 1 * x 3 + 2 * x 2 * x 3) -
        (3 - s) * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3)
      have hid : 2 * (s - 1) * Rm =
          (s - 1) ^ 2 * (x 0 - x 1) ^ 2 + (s - 1) ^ 2 * (x 2 - x 3) ^ 2 +
            ((s - 1) * (x 0 + x 1) + 2 * (x 2 + x 3)) ^ 2 := by
        dsimp [Rm]; linear_combination (x 2 + x 3) ^ 2 * hs_sq
      have hc_pos : 0 < 2 * (s - 1) := by linarith
      have hRm_nn : 0 ≤ Rm := by
        refine nonneg_of_mul_nonneg_left ?_ hc_pos; rw [mul_comm, hid]; positivity
      linarith
  have h2 := (completeGraphMinusEdge 4).convexAdjSpread_half_eq_maxEigenvalue_sub_minEigenvalue
  rw [hmax, hmin] at h2; dsimp [s] at h2; linarith

/-- On `4` vertices at `α = 1 / 2`, the kite graph `kiteGraph 4` has strictly smaller convex
adjacency spread than the connected diamond graph `completeGraphMinusEdge 4`. -/
theorem convexAdjSpread_kiteGraph_four_half_lt_completeGraphMinusEdge_four_half :
    (kiteGraph 4).convexAdjSpread (1 / 2) <
      (completeGraphMinusEdge 4).convexAdjSpread (1 / 2) := by
  rw [convexAdjSpread_kiteGraph_four_half, convexAdjSpread_completeGraphMinusEdge_four_half]
  have hlt : Real.sqrt 17 < Real.sqrt 20 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h20 : Real.sqrt 20 = 2 * Real.sqrt 5 := by
    rw [show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  linarith

/-- **Order-threshold sharpness for the Lin–Miao–Guo Conjecture**: at `n = 4` and `α = 1 / 2`, the
connected diamond graph `completeGraphMinusEdge 4` ($K_4 - e$) violates
`SimpleGraph.LinMiaoGuoSpreadAt`, proving that `5 ≤ n` in `SimpleGraph.LinMiaoGuoSpreadConjecture`
cannot be relaxed to `4 ≤ n`. -/
theorem not_linMiaoGuoSpreadAt_completeGraphMinusEdge_four_half :
    ¬ (completeGraphMinusEdge 4).LinMiaoGuoSpreadAt (1 / 2) := by
  rw [linMiaoGuoSpreadAt_iff, Fintype.card_fin]
  intro h
  have hle := (h connected_completeGraphMinusEdge_four).1
  exact not_lt_of_ge hle convexAdjSpread_kiteGraph_four_half_lt_completeGraphMinusEdge_four_half

end Witnesses

end SimpleGraph
