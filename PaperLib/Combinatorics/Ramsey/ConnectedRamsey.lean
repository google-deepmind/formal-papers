module

public import PaperLib.Combinatorics.HereditaryGraph.BipartitePart
public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import PaperLib.Combinatorics.SimpleGraph.InducedMatching
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.Ramsey.CanonicalRamsey.Multipartite
import PaperLib.Combinatorics.SimpleGraph.MetricBall
import Mathlib.Tactic.FinCases

/-!
# Induced Shortest Paths, Connected Ramsey Numbers, Bipartite Induced Matchings, and $MR(k, q)$

This module establishes three connected and multipartite Ramsey-type graph results on canonical
`Mathlib` and `PaperLib` carriers:

1. **Induced shortest paths and Diestel's Connected Ramsey Theorem**:
   - Every shortest walk between two vertices in a simple graph induces a path graph
     (`SimpleGraph.Walk.isPath_and_induced_of_length_eq_dist`,
     `SimpleGraph.exists_pathGraph_embedding_of_edist_eq`).
   - Using `SimpleGraph.cliqueRamsey` and BFS metric-ball bounds, we define
     `SimpleGraph.connectedRamseyBound` and the extremal threshold
     `SimpleGraph.connectedRamseyNumber`, and prove Diestel's Connected Ramsey Theorem
     (`SimpleGraph.exists_connectedRamsey_bound`): every sufficiently large finite connected graph
     contains `pathGraph n`, `⊤ : SimpleGraph (Fin n)`, or `starGraph (0 : Fin (n + 1))` as an
     induced subgraph.
   - Exact evaluations at `n = 0, 1, 2, 3` and independence witnesses on `pathGraph`, `starGraph`,
     and `⊤`.
2. **Bipartite induced matching lower bound and tightness**:
   - On any finite `BipartiteGraph X Y` where every `x : X` has a neighbor in `Y`, every `y : Y`
     has `(B.botNeighborSet y).ncard ≤ n`, and `n * (p - 1) + 1 ≤ Nat.card X`, there exists an
     induced matching of size `p`
     (`BipartiteGraph.exists_inducedMatching_fun_of_botNeighborSet_ncard_le`,
     `BipartiteGraph.matching_isInducedSubgraph_of_botNeighborSet_ncard_le`,
     `BipartiteGraph.exists_isInducedMatching_toSimpleGraph_of_botNeighborSet_ncard_le`).
   - `SimpleGraph` wrappers for disjoint finsets `A B : Finset V`
     (`SimpleGraph.exists_inducedMatching_between_disjoint_finsets`,
     `SimpleGraph.exists_isInducedMatching_between_disjoint_indep_finsets`).
   - Tightness via `BipartiteGraph.tightMatchingBipartite` attaining `Nat.card X = n * (p - 1)`
     with no induced matching of size `p` (`1 ≤ p`).
3. **Atminas–Lozin–Razgon Multipartite Ramsey Lemma ($MR(k, q)$)**:
   - Using `PaperLib.Finset.exists_product_isUniformMono`, every `k` sufficiently large parts
     `P : Fin k → Finset V` in any graph `G` admit `q`-element subsets `U i ⊆ P i` such that every
     pair `(U i, U j)` (`i ≠ j`) is either complete or anticomplete in `G`
     (`SimpleGraph.exists_multipartite_biclique_or_empty`), with extremal threshold
     `SimpleGraph.multipartiteBicliqueRamsey`, exact boundary evaluations, and the nontrivial lower
     bound `4 ≤ multipartiteBicliqueRamsey 2 2`.

## Main declarations

- `SimpleGraph.Walk.isPath_and_induced_of_length_eq_dist`,
  `SimpleGraph.Walk.pathGraphEmbeddingOfLengthEqDist`,
  `SimpleGraph.exists_pathGraph_embedding_of_edist_eq`,
  `SimpleGraph.exists_pathGraph_embedding_of_le_dist`.
- `SimpleGraph.connectedRamseyBound`, `SimpleGraph.IsConnectedRamsey`,
  `SimpleGraph.connectedRamseyNumber`, `SimpleGraph.exists_connectedRamsey_bound`,
  `SimpleGraph.connectedRamsey_of_connectedRamseyBound_le`,
  `SimpleGraph.connectedRamsey_of_connectedRamseyNumber_le`,
  `SimpleGraph.exists_pathGraph_or_top_or_starGraph_of_fin`.
- `BipartiteGraph.exists_inducedMatching_fun_of_botNeighborSet_ncard_le`,
  `BipartiteGraph.matching_isInducedSubgraph_of_botNeighborSet_ncard_le`,
  `BipartiteGraph.exists_isInducedMatching_toSimpleGraph_of_botNeighborSet_ncard_le`,
  `BipartiteGraph.exists_inducedMatching_of_botNeighborSet_ncard_le`,
  `SimpleGraph.exists_inducedMatching_between_finsets`,
  `SimpleGraph.exists_inducedMatching_between_disjoint_finsets`,
  `SimpleGraph.exists_isInducedMatching_between_disjoint_indep_finsets`,
  `BipartiteGraph.tightMatchingBipartite`, `BipartiteGraph.tightMatchingBipartite_natCard_top`.
- `SimpleGraph.IsMultipartiteBicliqueRamsey`, `SimpleGraph.exists_isMultipartiteBicliqueRamsey`,
  `SimpleGraph.exists_multipartite_biclique_or_empty`, `SimpleGraph.multipartiteBicliqueRamsey`,
  `SimpleGraph.multipartiteBicliqueRamsey_le_iff`,
  `SimpleGraph.four_le_multipartiteBicliqueRamsey_two_two`.

## References

* Jin Sun, *Some Ramsey-type results*, arXiv:2305.01909 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

universe u

namespace SimpleGraph

/-! ### 1. Induced Shortest Paths and Diestel's Connected Ramsey Theorem -/

section ShortestPaths

variable {V : Type*} {G : SimpleGraph V}

/-- A shortest walk `p : G.Walk u v` (`p.length = G.dist u v`) is a path and induces
`pathGraph (p.length + 1)` on its vertex sequence `p.getVert`. -/
theorem Walk.isPath_and_induced_of_length_eq_dist {u v : V} (p : G.Walk u v)
    (hp : p.length = G.dist u v) :
    p.IsPath ∧
      ∀ i j : Fin (p.length + 1),
        G.Adj (p.getVert i) (p.getVert j) ↔ (pathGraph (p.length + 1)).Adj i j := by
  refine ⟨p.isPath_of_length_eq_dist hp, fun i j ↦ ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩⟩
  · rw [pathGraph_adj]
    by_contra! hnot
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · have hij2 : i.val + 1 < j.val := by omega
      let q : G.Walk u v := (p.take i.val).append (Walk.cons hadj (p.drop j.val))
      have hq_len : q.length = i.val + (p.length - j.val + 1) := by
        simp [q, Nat.min_eq_left (Nat.le_of_lt_succ i.isLt)]
      have hdist := dist_le q
      omega
    · exact G.ne_of_adj hadj (congrArg (p.getVert ·) hij)
    · have hji2 : j.val + 1 < i.val := by omega
      let q : G.Walk u v := (p.take j.val).append (Walk.cons hadj.symm (p.drop i.val))
      have hq_len : q.length = j.val + (p.length - i.val + 1) := by
        simp [q, Nat.min_eq_left (Nat.le_of_lt_succ j.isLt)]
      have hdist := dist_le q
      omega
  · rw [pathGraph_adj] at hadj
    rcases hadj with hij | hji
    · have hi : i.val < p.length := by omega
      have hadj' := p.adj_getVert_succ hi
      rwa [hij] at hadj'
    · have hj : j.val < p.length := by omega
      have hadj' := (p.adj_getVert_succ hj).symm
      rwa [hji] at hadj'

/-- Extended-distance variant of `SimpleGraph.Walk.isPath_and_induced_of_length_eq_dist`. -/
theorem Walk.isPath_and_induced_of_length_eq_edist {u v : V} (p : G.Walk u v)
    (hp : (p.length : ℕ∞) = G.edist u v) :
    p.IsPath ∧
      ∀ i j : Fin (p.length + 1),
        G.Adj (p.getVert i) (p.getVert j) ↔ (pathGraph (p.length + 1)).Adj i j :=
  p.isPath_and_induced_of_length_eq_dist
    (Nat.cast_injective (hp.trans p.reachable.coe_dist_eq_edist.symm))

/-- Induced graph embedding `pathGraph (p.length + 1) ↪g G` afforded by a shortest walk
`p : G.Walk u v`. -/
def Walk.pathGraphEmbeddingOfLengthEqDist {u v : V} (p : G.Walk u v)
    (hp : p.length = G.dist u v) : pathGraph (p.length + 1) ↪g G where
  toFun i := p.getVert i.val
  inj' i j hij := by
    have hp_path := (p.isPath_and_induced_of_length_eq_dist hp).1
    dsimp only at hij
    rw [p.getVert_eq_support_getElem (Nat.le_of_lt_succ i.isLt),
      p.getVert_eq_support_getElem (Nat.le_of_lt_succ j.isLt)] at hij
    exact Fin.ext (hp_path.support_nodup.getElem_inj_iff.mp hij)
  map_rel_iff' {i j} := (p.isPath_and_induced_of_length_eq_dist hp).2 i j

/-- Evaluation of `SimpleGraph.Walk.pathGraphEmbeddingOfLengthEqDist` at index `i`. -/
@[simp, grind =]
theorem Walk.pathGraphEmbeddingOfLengthEqDist_apply {u v : V} (p : G.Walk u v)
    (hp : p.length = G.dist u v) (i : Fin (p.length + 1)) :
    p.pathGraphEmbeddingOfLengthEqDist hp i = p.getVert i.val := rfl

/-- A shortest walk `p : G.Walk u v` witnesses `pathGraph (p.length + 1) ⊴ G`. -/
theorem Walk.pathGraph_isIndContained_of_length_eq_dist {u v : V} (p : G.Walk u v)
    (hp : p.length = G.dist u v) : pathGraph (p.length + 1) ⊴ G :=
  ⟨p.pathGraphEmbeddingOfLengthEqDist hp⟩

/-- Monotonicity of path graphs under induced subgraph containment: if `m ≤ n`, then
`pathGraph m ⊴ pathGraph n`. -/
theorem pathGraph_isIndContained_of_le {m n : ℕ} (h : m ≤ n) : pathGraph m ⊴ pathGraph n :=
  ⟨{ toEmbedding := Fin.castLEEmb h
     map_rel_iff' := fun {a b} ↦ by
       simp only [pathGraph_adj, Fin.castLEEmb_apply, Fin.val_castLE] }⟩

/-- If two vertices `u, v` satisfy `G.edist u v = (d : ℕ∞)`, then `pathGraph (d + 1) ⊴ G`. -/
theorem exists_pathGraph_embedding_of_edist_eq {u v : V} {d : ℕ} (h : G.edist u v = d) :
    pathGraph (d + 1) ⊴ G := by
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe h
  have hp_dist : p.length = G.dist u v :=
    Nat.cast_injective (by rw [p.reachable.coe_dist_eq_edist, h, hp])
  rw [← hp]
  exact p.pathGraph_isIndContained_of_length_eq_dist hp_dist

/-- If `u` and `v` are reachable with `d ≤ G.dist u v`, then `pathGraph (d + 1) ⊴ G`. -/
theorem exists_pathGraph_embedding_of_le_dist {u v : V} {d : ℕ}
    (hr : G.Reachable u v) (hd : d ≤ G.dist u v) : pathGraph (d + 1) ⊴ G :=
  (pathGraph_isIndContained_of_le (Nat.add_le_add_right hd 1)).trans
    (exists_pathGraph_embedding_of_edist_eq hr.coe_dist_eq_edist.symm)

end ShortestPaths

section ConnectedRamsey

/-- Explicit upper bound `N₀(n) = (∑ k ∈ Finset.range (n - 1), cliqueRamsey n n ^ k) + 1` for
Diestel's Connected Ramsey Theorem. -/
noncomputable def connectedRamseyBound (n : ℕ) : ℕ :=
  (∑ k ∈ Finset.range (n - 1), cliqueRamsey n n ^ k) + 1

/-- Definitional expansion of `SimpleGraph.connectedRamseyBound`. -/
lemma connectedRamseyBound_def (n : ℕ) :
    connectedRamseyBound n = (∑ k ∈ Finset.range (n - 1), cliqueRamsey n n ^ k) + 1 := rfl

@[simp, grind =]
lemma connectedRamseyBound_zero : connectedRamseyBound 0 = 1 := by
  simp [connectedRamseyBound]

@[simp, grind =]
lemma connectedRamseyBound_one : connectedRamseyBound 1 = 1 := by
  simp [connectedRamseyBound]

lemma connectedRamseyBound_two : connectedRamseyBound 2 = 2 := by
  rw [connectedRamseyBound_def]
  simp

lemma one_le_connectedRamseyBound (n : ℕ) : 1 ≤ connectedRamseyBound n := by
  rw [connectedRamseyBound_def]
  omega

/-- Threshold predicate for Diestel's Connected Ramsey Theorem: `IsConnectedRamsey N n` holds if
every connected graph `G` on `Fin m` (`N ≤ m`) inducingly contains `pathGraph n`, `K_n`, or
`K_{1, n}`. -/
def IsConnectedRamsey (N n : ℕ) : Prop :=
  ∀ (m : ℕ), N ≤ m → ∀ G : SimpleGraph (Fin m), G.Connected →
    pathGraph n ⊴ G ∨ (⊤ : SimpleGraph (Fin n)) ⊴ G ∨ starGraph (0 : Fin (n + 1)) ⊴ G

/-- Definitional expansion of `SimpleGraph.IsConnectedRamsey`. -/
lemma isConnectedRamsey_def (N n : ℕ) :
    IsConnectedRamsey N n =
      (∀ (m : ℕ), N ≤ m → ∀ G : SimpleGraph (Fin m), G.Connected →
        pathGraph n ⊴ G ∨ (⊤ : SimpleGraph (Fin n)) ⊴ G ∨ starGraph (0 : Fin (n + 1)) ⊴ G) :=
  rfl

/-- Unfolding characterization of `SimpleGraph.IsConnectedRamsey`. -/
@[grind =]
lemma isConnectedRamsey_iff {N n : ℕ} :
    IsConnectedRamsey N n ↔
      ∀ (m : ℕ), N ≤ m → ∀ G : SimpleGraph (Fin m), G.Connected →
        pathGraph n ⊴ G ∨ (⊤ : SimpleGraph (Fin n)) ⊴ G ∨ starGraph (0 : Fin (n + 1)) ⊴ G :=
  Iff.rfl

/-- Upward monotonicity of `SimpleGraph.IsConnectedRamsey` in the vertex-order threshold `N`. -/
theorem IsConnectedRamsey.mono {N N' n : ℕ} (h : IsConnectedRamsey N n) (hle : N ≤ N') :
    IsConnectedRamsey N' n :=
  fun m hm G hconn ↦ h m (hle.trans hm) G hconn

/-- Transfer of `SimpleGraph.IsConnectedRamsey` to any finite connected graph `G` on a vertex type
`V` in an arbitrary universe. -/
theorem IsConnectedRamsey.of_finite {N n : ℕ} (h : IsConnectedRamsey N n)
    {V : Type*} [Finite V] (G : SimpleGraph V) (hconn : G.Connected) (hcard : N ≤ Nat.card V) :
    pathGraph n ⊴ G ∨ (⊤ : SimpleGraph (Fin n)) ⊴ G ∨ starGraph (0 : Fin (n + 1)) ⊴ G := by
  classical
  have := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let φ : G' ≃g G := ⟨e.symm, fun {a b} ↦ Iff.rfl⟩
  have : Nonempty (Fin (Fintype.card V)) := hconn.nonempty.map e
  have hconn' : G'.Connected :=
    ⟨fun a b ↦ ⟨((hconn (e.symm a) (e.symm b)).some.map φ.symm.toHom).copy
      (e.apply_symm_apply a) (e.apply_symm_apply b)⟩⟩
  rw [Nat.card_eq_fintype_card] at hcard
  rcases h (Fintype.card V) hcard G' hconn' with hP | hK | hS
  · exact Or.inl (hP.trans φ.isIndContained)
  · exact Or.inr (Or.inl (hK.trans φ.isIndContained))
  · exact Or.inr (Or.inr (hS.trans φ.isIndContained))

private lemma one_le_cliqueRamsey_diag {n : ℕ} (hn : 1 ≤ n) : 1 ≤ cliqueRamsey n n := by
  calc 1 = cliqueRamsey 1 1 := (cliqueRamsey_one_left le_rfl).symm
    _ ≤ cliqueRamsey n n := cliqueRamsey_mono hn hn

private lemma exists_top_or_starGraph_of_le_ncard_neighborSet {V : Type*} [Finite V]
    {G : SimpleGraph V} {v : V} {n : ℕ} (hdeg : cliqueRamsey n n ≤ (G.neighborSet v).ncard) :
    (⊤ : SimpleGraph (Fin n)) ⊴ G ∨ starGraph (0 : Fin (n + 1)) ⊴ G := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite (G.neighborSet v)
  have hcard_N : Fintype.card (Fin (cliqueRamsey n n)) ≤ Fintype.card (G.neighborSet v) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hdeg
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard_N
  let u : Fin (cliqueRamsey n n) → V := fun i ↦ (emb i).val
  have hu_inj : Function.Injective u := Subtype.val_injective.comp emb.injective
  have hu_adj : ∀ i, G.Adj v (u i) := fun i ↦ (emb i).property
  let C : TopEdgeLabeling (Fin (cliqueRamsey n n)) (Fin 2) :=
    EdgeLabeling.mk (fun i j _ ↦ if G.Adj (u i) (u j) then 0 else 1) fun i j _ ↦ by
      simp [G.adj_comm]
  rcases isEdgeRamsey₂_iff.mp (cliqueRamsey_le_iff.mp le_rfl) C with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · have h_adj : ∀ i j : Fin n, i ≠ j → G.Adj (u (f i)) (u (f j)) := fun i j hij ↦ by
      have hf := (EdgeLabeling.labelGraph_adj (f i) (f j)).mp (f.toHom.map_adj hij)
      obtain ⟨hne, hC⟩ := hf
      change C.get (f i) (f j) hne = 0 at hC
      rw [EdgeLabeling.get_mk] at hC
      by_contra hnadj
      simp [hnadj] at hC
    refine Or.inl ⟨⟨⟨fun i ↦ u (f i), hu_inj.comp f.injective⟩, ?_⟩⟩
    intro i j
    refine ⟨fun hadj ↦ ?_, fun hij ↦ h_adj i j hij⟩
    exact fun heq ↦ G.ne_of_adj hadj (congrArg (fun t ↦ u (f t)) heq)
  · have hn_adj : ∀ i j : Fin n, i ≠ j → ¬ G.Adj (u (f i)) (u (f j)) := fun i j hij hadj ↦ by
      have hf := (EdgeLabeling.labelGraph_adj (f i) (f j)).mp (f.toHom.map_adj hij)
      obtain ⟨hne, hC⟩ := hf
      change C.get (f i) (f j) hne = 1 at hC
      rw [EdgeLabeling.get_mk] at hC
      simp [hadj] at hC
    let φ : Fin (n + 1) → V := Fin.cases v (fun i ↦ u (f i))
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      refine Fin.cases (motive := fun a ↦ φ a = φ b → a = b) (fun h0 ↦ ?_) (fun i hi ↦ ?_) a hab
      · refine Fin.cases (motive := fun b ↦ φ 0 = φ b → 0 = b) (fun _ ↦ rfl)
          (fun j hj ↦ absurd hj (G.ne_of_adj (hu_adj (f j)))) b h0
      · refine Fin.cases (motive := fun b ↦ φ i.succ = φ b → i.succ = b)
          (fun h0 ↦ absurd h0 (G.ne_of_adj (hu_adj (f i))).symm)
          (fun j hj ↦ congrArg Fin.succ (f.injective (hu_inj hj))) b hi
    refine Or.inr ⟨{ toFun := φ, inj' := hφ_inj, map_rel_iff' := ?_ }⟩
    intro a b
    refine Fin.cases (motive := fun a ↦ G.Adj (φ a) (φ b) ↔ (starGraph (0 : Fin (n + 1))).Adj a b)
      ?_ (fun i ↦ ?_) a <;>
      refine Fin.cases (motive := fun b ↦ G.Adj (φ _) (φ b) ↔ (starGraph (0 : Fin (n + 1))).Adj _ b)
        ?_ (fun j ↦ ?_) b
    · simp [φ]
    · simp [φ, hu_adj (f j), (Fin.succ_ne_zero j).symm]
    · simp [φ, (hu_adj (f i)).symm, Fin.succ_ne_zero i]
    · simp only [φ, Fin.cases_succ, starGraph_adj, ne_eq, Fin.succ_ne_zero, or_self, and_false,
        iff_false]
      by_cases hij : i = j
      · subst hij; exact G.loopless.irrefl _
      · exact hn_adj i j hij

/-- **Diestel's Connected Ramsey Theorem** (explicit bound): every finite connected graph `G` with
at least `connectedRamseyBound n` vertices inducingly contains `pathGraph n`,
`⊤ : SimpleGraph (Fin n)`, or `starGraph (0 : Fin (n + 1))`. -/
theorem connectedRamsey_of_connectedRamseyBound_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {n : ℕ} (hcard : connectedRamseyBound n ≤ Nat.card V) :
    pathGraph n ⊴ G ∨ (⊤ : SimpleGraph (Fin n)) ⊴ G ∨ starGraph (0 : Fin (n + 1)) ⊴ G := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn : n = 0 := by omega
    subst hn
    exact Or.inl IsIndContained.of_isEmpty
  · obtain ⟨r⟩ := hconn.nonempty
    exact Or.inl ⟨{ toFun := fun _ ↦ r
                    inj' := Function.injective_of_subsingleton _
                    map_rel_iff' := fun {a b} ↦ by
                      simp [Fin.eq_zero a, Fin.eq_zero b] }⟩
  · have hd_pos : 1 ≤ cliqueRamsey n n := one_le_cliqueRamsey_diag (by omega)
    by_cases hv : ∃ v : V, cliqueRamsey n n ≤ (G.neighborSet v).ncard
    · obtain ⟨v, hv⟩ := hv
      rcases exists_top_or_starGraph_of_le_ncard_neighborSet hv with hK | hS
      · exact Or.inr (Or.inl hK)
      · exact Or.inr (Or.inr hS)
    · push Not at hv
      classical
      have := Fintype.ofFinite V
      have hdeg : ∀ v : V, G.degree v ≤ cliqueRamsey n n - 1 := fun v ↦ by
        have hlt := hv v
        rw [ncard_neighborSet] at hlt
        omega
      obtain ⟨r⟩ := hconn.nonempty
      have hball := G.ncard_metricBall_le hdeg r (n - 2)
      have hsub1 : cliqueRamsey n n - 1 + 1 = cliqueRamsey n n := Nat.sub_add_cancel hd_pos
      rw [hsub1] at hball
      have hpow_le : cliqueRamsey n n ^ (n - 2) ≤
          ∑ k ∈ Finset.range (n - 1), cliqueRamsey n n ^ k :=
        Finset.single_le_sum (f := fun k ↦ cliqueRamsey n n ^ k)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      have hfin := G.finite_metricBall r (n - 2)
      have hball_lt : hfin.toFinset.card < (Finset.univ : Finset V).card := by
        have h1 : hfin.toFinset.card = (G.metricBall r (n - 2)).ncard := by
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
        have h2 : (Finset.univ : Finset V).card = Nat.card V := by
          rw [Finset.card_univ, Nat.card_eq_fintype_card]
        rw [h1, h2]
        rw [connectedRamseyBound_def] at hcard
        omega
      obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hball_lt
      have hw' : w ∉ G.metricBall r (n - 2) := fun hmem ↦ hw (hfin.mem_toFinset.mpr hmem)
      rw [mem_metricBall_iff, not_le, ← (hconn r w).coe_dist_eq_edist, Nat.cast_lt] at hw'
      have hpath :=
        exists_pathGraph_embedding_of_le_dist (hconn r w) (by omega : n - 1 ≤ G.dist r w)
      have hsub : n - 1 + 1 = n := by omega
      rw [hsub] at hpath
      exact Or.inl hpath

/-- Existence of a finite connected Ramsey threshold `N ≥ 1` satisfying `IsConnectedRamsey N n`. -/
theorem exists_isConnectedRamsey (n : ℕ) : ∃ N : ℕ, 1 ≤ N ∧ IsConnectedRamsey N n :=
  ⟨connectedRamseyBound n, one_le_connectedRamseyBound n, fun _ hm G hconn ↦
    connectedRamsey_of_connectedRamseyBound_le hconn
      (by simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hm)⟩

/-- **Diestel's Connected Ramsey Theorem**: for every `n ≥ 1`, there exists `N₀ ≥ 1` such that
every finite connected graph `G` with `N₀ ≤ Nat.card V` inducingly contains `pathGraph n`,
`⊤ : SimpleGraph (Fin n)`, or `starGraph (0 : Fin (n + 1))`. -/
theorem exists_connectedRamsey_bound (n : ℕ) (hn : 1 ≤ n) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      G.Connected → N₀ ≤ Nat.card V →
        pathGraph n ⊴ G ∨ (⊤ : SimpleGraph (Fin n)) ⊴ G ∨ starGraph (0 : Fin (n + 1)) ⊴ G :=
  let _ := hn
  ⟨connectedRamseyBound n, one_le_connectedRamseyBound n,
    fun _ hconn hcard ↦ connectedRamsey_of_connectedRamseyBound_le hconn hcard⟩

/-- Extremal connected Ramsey number `connectedRamseyNumber n`: the least `N ≥ 1` such that every
connected graph on `m ≥ N` vertices inducingly contains `P_n`, `K_n`, or `K_{1, n}`. -/
noncomputable def connectedRamseyNumber (n : ℕ) : ℕ :=
  sInf {N : ℕ | 1 ≤ N ∧ IsConnectedRamsey N n}

/-- Definitional expansion of `SimpleGraph.connectedRamseyNumber`. -/
lemma connectedRamseyNumber_def (n : ℕ) :
    connectedRamseyNumber n = sInf {N : ℕ | 1 ≤ N ∧ IsConnectedRamsey N n} := rfl

/-- `SimpleGraph.connectedRamseyNumber n` is the least element of
`{N : ℕ | 1 ≤ N ∧ IsConnectedRamsey N n}`. -/
theorem isLeast_connectedRamseyNumber (n : ℕ) :
    IsLeast {N : ℕ | 1 ≤ N ∧ IsConnectedRamsey N n} (connectedRamseyNumber n) :=
  ⟨Nat.sInf_mem (exists_isConnectedRamsey n), fun _ hN ↦ Nat.sInf_le hN⟩

theorem one_le_connectedRamseyNumber (n : ℕ) : 1 ≤ connectedRamseyNumber n :=
  (isLeast_connectedRamseyNumber n).1.1

theorem connectedRamseyNumber_le_bound (n : ℕ) :
    connectedRamseyNumber n ≤ connectedRamseyBound n :=
  Nat.sInf_le ⟨one_le_connectedRamseyBound n, fun _ hm G hconn ↦
    connectedRamsey_of_connectedRamseyBound_le hconn
      (by simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hm)⟩

/-- Threshold equivalence for `SimpleGraph.connectedRamseyNumber` (`1 ≤ N`). -/
theorem connectedRamseyNumber_le_iff {n N : ℕ} (hN : 1 ≤ N) :
    connectedRamseyNumber n ≤ N ↔ IsConnectedRamsey N n := by
  obtain ⟨⟨_, hmem⟩, hleast⟩ := isLeast_connectedRamseyNumber n
  exact ⟨fun hle ↦ hmem.mono hle, fun h ↦ hleast ⟨hN, h⟩⟩

/-- Strict lower-bound characterization of `SimpleGraph.connectedRamseyNumber`. -/
theorem lt_connectedRamseyNumber_iff {n N : ℕ} (hN : 1 ≤ N) :
    N < connectedRamseyNumber n ↔ ¬ IsConnectedRamsey N n := by
  rw [← not_le, connectedRamseyNumber_le_iff hN]

/-- Diestel's Connected Ramsey Theorem in terms of the exact threshold `connectedRamseyNumber n`. -/
theorem connectedRamsey_of_connectedRamseyNumber_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {n : ℕ} (hcard : connectedRamseyNumber n ≤ Nat.card V) :
    pathGraph n ⊴ G ∨ (⊤ : SimpleGraph (Fin n)) ⊴ G ∨ starGraph (0 : Fin (n + 1)) ⊴ G := by
  have h1 : 1 ≤ Nat.card V := (one_le_connectedRamseyNumber n).trans hcard
  exact ((connectedRamseyNumber_le_iff h1).mp hcard).of_finite G hconn le_rfl

/-- Concrete `Fin m` specialization of Diestel's Connected Ramsey Theorem. -/
theorem exists_pathGraph_or_top_or_starGraph_of_fin {m n : ℕ} (hm : connectedRamseyBound n ≤ m)
    (G : SimpleGraph (Fin m)) (hconn : G.Connected) :
    pathGraph n ⊴ G ∨ (⊤ : SimpleGraph (Fin n)) ⊴ G ∨ starGraph (0 : Fin (n + 1)) ⊴ G :=
  connectedRamsey_of_connectedRamseyBound_le hconn
    (by simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hm)

@[simp]
theorem connectedRamseyNumber_zero : connectedRamseyNumber 0 = 1 :=
  le_antisymm ((connectedRamseyNumber_le_bound 0).trans_eq connectedRamseyBound_zero)
    (one_le_connectedRamseyNumber 0)

@[simp]
theorem connectedRamseyNumber_one : connectedRamseyNumber 1 = 1 :=
  le_antisymm ((connectedRamseyNumber_le_bound 1).trans_eq connectedRamseyBound_one)
    (one_le_connectedRamseyNumber 1)

@[simp]
theorem connectedRamseyNumber_two : connectedRamseyNumber 2 = 2 := by
  apply le_antisymm
  · exact (connectedRamseyNumber_le_bound 2).trans_eq connectedRamseyBound_two
  · by_contra! hlt
    have h1 : connectedRamseyNumber 2 ≤ 1 := by omega
    have hcr := (connectedRamseyNumber_le_iff le_rfl).mp h1 1 le_rfl (⊥ : SimpleGraph (Fin 1))
      ⟨fun a b ↦ Subsingleton.elim a b ▸ Reachable.refl a⟩
    rcases hcr with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · have hcard := Fintype.card_le_of_injective f f.injective
      simp only [Fintype.card_fin] at hcard; omega
    · have hcard := Fintype.card_le_of_injective f f.injective
      simp only [Fintype.card_fin] at hcard; omega
    · have hcard := Fintype.card_le_of_injective f f.injective
      simp only [Fintype.card_fin] at hcard; omega

private lemma adj_of_not_pathGraph_three_ind {V : Type*} {G : SimpleGraph V}
    (hP : ¬ pathGraph 3 ⊴ G) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : a ≠ c) :
    G.Adj a c := by
  by_contra hn
  have hns : ¬ G.Adj c a := fun h ↦ hn h.symm
  let f : Fin 3 → V
    | 0 => a
    | 1 => b
    | 2 => c
  have hfinj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only [f] at hij
    · rfl
    · exact absurd hij hab.ne
    · exact absurd hij hac
    · exact absurd hij hab.ne.symm
    · rfl
    · exact absurd hij hbc.ne
    · exact absurd hij hac.symm
    · exact absurd hij hbc.ne.symm
    · rfl
  refine hP ⟨⟨⟨f, hfinj⟩, fun {i j} ↦ ?_⟩⟩
  fin_cases i <;> fin_cases j <;> simp only [Function.Embedding.coeFn_mk, pathGraph_adj]
  · simp [f]
  · simp [f, hab]
  · simp [f, hn]
  · simp [f, hab.symm]
  · simp [f]
  · simp [f, hbc]
  · simp [f, hns]
  · simp [f, hbc.symm]
  · simp [f]

private lemma adj_of_walk_of_not_pathGraph_three_ind {V : Type*} {G : SimpleGraph V}
    (hP : ¬ pathGraph 3 ⊴ G) {u v : V} (p : G.Walk u v) (hne : u ≠ v) : G.Adj u v := by
  induction p with
  | nil => exact absurd rfl hne
  | @cons a b c hab q ih =>
    by_cases hbc : b = c
    · subst hbc; exact hab
    · exact adj_of_not_pathGraph_three_ind hP hab (ih hbc) hne

@[simp]
theorem connectedRamseyNumber_three : connectedRamseyNumber 3 = 3 := by
  apply le_antisymm
  · rw [connectedRamseyNumber_le_iff (by decide)]
    intro m hm G hconn
    by_cases hP : pathGraph 3 ⊴ G
    · exact Or.inl hP
    · refine Or.inr (Or.inl ⟨{ toEmbedding := Fin.castLEEmb hm, map_rel_iff' := ?_ }⟩)
      intro i j
      simp only [top_adj, Fin.castLEEmb_apply]
      refine ⟨fun hadj hij ↦ G.ne_of_adj hadj (congrArg (Fin.castLE hm) hij), fun hij ↦ ?_⟩
      obtain ⟨p⟩ := hconn (Fin.castLE hm i) (Fin.castLE hm j)
      exact adj_of_walk_of_not_pathGraph_three_ind hP p (fun h ↦ hij (Fin.castLE_injective hm h))
  · by_contra! hlt
    have h2 : connectedRamseyNumber 3 ≤ 2 := by omega
    have hcr := (connectedRamseyNumber_le_iff (by decide)).mp h2 2 le_rfl
      (⊤ : SimpleGraph (Fin 2)) (connected_top)
    rcases hcr with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · have hcard := Fintype.card_le_of_injective f f.injective
      simp only [Fintype.card_fin] at hcard; omega
    · have hcard := Fintype.card_le_of_injective f f.injective
      simp only [Fintype.card_fin] at hcard; omega
    · have hcard := Fintype.card_le_of_injective f f.injective
      simp only [Fintype.card_fin] at hcard; omega

/-- Nontrivial separation witnesses for Diestel's Connected Ramsey Theorem showing that all three
disjuncts (`pathGraph`, `⊤`, and `starGraph`) are indispensable:
- `pathGraph 4` satisfies `pathGraph 4 ⊴ G`, while avoiding `⊤ : SimpleGraph (Fin 4)` and
  `starGraph (0 : Fin 5)`;
- `starGraph (0 : Fin 5)` satisfies `starGraph (0 : Fin 5) ⊴ G`, while avoiding `pathGraph 4` and
  `⊤ : SimpleGraph (Fin 4)`;
- `⊤ : SimpleGraph (Fin 4)` satisfies `(⊤ : SimpleGraph (Fin 4)) ⊴ G`, while avoiding
  `pathGraph 4` and `starGraph (0 : Fin 5)`;
- `pathGraph 3` satisfies `pathGraph 3 ⊴ pathGraph 3`, while avoiding `⊤ : SimpleGraph (Fin 3)` and
  `starGraph (0 : Fin 4)`. -/
theorem exists_nontrivial_connectedRamsey_witness :
    Nontrivial (Fin 4) ∧ Nontrivial (Fin 5) ∧
      (pathGraph 3).Connected ∧ pathGraph 3 ⊴ pathGraph 3 ∧
        ¬ (⊤ : SimpleGraph (Fin 3)) ⊴ pathGraph 3 ∧
        ¬ starGraph (0 : Fin 4) ⊴ pathGraph 3 ∧
      (pathGraph 4).Connected ∧ pathGraph 4 ⊴ pathGraph 4 ∧
        ¬ (⊤ : SimpleGraph (Fin 4)) ⊴ pathGraph 4 ∧
        ¬ starGraph (0 : Fin 5) ⊴ pathGraph 4 ∧
      (starGraph (0 : Fin 5)).Connected ∧ starGraph (0 : Fin 5) ⊴ starGraph (0 : Fin 5) ∧
        ¬ pathGraph 4 ⊴ starGraph (0 : Fin 5) ∧
        ¬ (⊤ : SimpleGraph (Fin 4)) ⊴ starGraph (0 : Fin 5) ∧
      (⊤ : SimpleGraph (Fin 4)).Connected ∧
        (⊤ : SimpleGraph (Fin 4)) ⊴ (⊤ : SimpleGraph (Fin 4)) ∧
        ¬ pathGraph 4 ⊴ (⊤ : SimpleGraph (Fin 4)) ∧
        ¬ starGraph (0 : Fin 5) ⊴ (⊤ : SimpleGraph (Fin 4)) := by
  refine ⟨inferInstance, inferInstance, connected_pathGraph_add_one 2, IsIndContained.refl _,
    ?_, ?_, connected_pathGraph_add_one 3, IsIndContained.refl _, ?_, ?_,
    connected_starGraph 0, IsIndContained.refl _, ?_, ?_,
    connected_top, IsIndContained.refl _, ?_, ?_⟩
  · rintro ⟨f⟩
    have h01 := f.map_rel_iff.mpr (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
    have h12 := f.map_rel_iff.mpr (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
    have h02 := f.map_rel_iff.mpr (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)
    simp only [pathGraph_adj] at h01 h12 h02
    omega
  · rintro ⟨f⟩
    have hcard := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at hcard; omega
  · rintro ⟨f⟩
    have h01 := f.map_rel_iff.mpr (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1)
    have h12 := f.map_rel_iff.mpr (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 1 2)
    have h02 := f.map_rel_iff.mpr (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 2)
    simp only [pathGraph_adj] at h01 h12 h02
    omega
  · rintro ⟨f⟩
    have hcard := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at hcard; omega
  · rintro ⟨f⟩
    have h01 : (starGraph (0 : Fin 5)).Adj (f 0) (f 1) :=
      f.map_rel_iff.mpr (by simp [pathGraph_adj])
    have h23 : (starGraph (0 : Fin 5)).Adj (f 2) (f 3) :=
      f.map_rel_iff.mpr (by simp [pathGraph_adj])
    rw [starGraph_adj] at h01 h23
    rcases h01.2 with h0 | h1 <;> rcases h23.2 with h2 | h3
    · exact absurd (f.injective (h0.trans h2.symm)) (by decide)
    · exact absurd (f.injective (h0.trans h3.symm)) (by decide)
    · exact absurd (f.injective (h1.trans h2.symm)) (by decide)
    · exact absurd (f.injective (h1.trans h3.symm)) (by decide)
  · rintro ⟨f⟩
    have h01 := f.map_rel_iff.mpr (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1)
    have h12 := f.map_rel_iff.mpr (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 1 2)
    have h02 := f.map_rel_iff.mpr (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 2)
    rw [starGraph_adj] at h01 h12 h02
    rcases h01.2 with h0 | h1
    · rcases h12.2 with h | h
      · exact h01.1 (h0.trans h.symm)
      · exact h02.1 (h0.trans h.symm)
    · rcases h02.2 with h | h
      · exact h01.1 (h.trans h1.symm)
      · exact h12.1 (h1.trans h.symm)
  · rintro ⟨f⟩
    have h02 : ¬ (⊤ : SimpleGraph (Fin 4)).Adj (f 0) (f 2) := fun h ↦ by
      have h' : (pathGraph 4).Adj 0 2 := f.map_rel_iff.mp h
      simp [pathGraph_adj] at h'
    exact h02 (f.injective.ne (by decide))
  · rintro ⟨f⟩
    have hcard := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at hcard; omega

end ConnectedRamsey

end SimpleGraph

/-! ### 2. Bipartite Induced Matching Lower Bound and Tightness -/

namespace BipartiteGraph

section InducedMatchingBound

variable {X Y : Type*}

/-- **Bipartite Induced Matching Lower Bound**: in a finite bipartite graph
`B : BipartiteGraph X Y`, if every `x : X` has at least one neighbor in `Y`, every `y : Y` has at
most `n` neighbors in `X`, and `n * (p - 1) + 1 ≤ Nat.card X`, then `B` contains an induced
matching of size `p` given by injective maps `x : Fin p → X`, `y : Fin p → Y` with
`B.Adj (x i) (y j) ↔ i = j`. -/
theorem exists_inducedMatching_fun_of_botNeighborSet_ncard_le [Finite X] [Finite Y]
    {B : BipartiteGraph X Y} {n p : ℕ}
    (hX : ∀ x : X, ∃ y : Y, B.Adj x y)
    (hY : ∀ y : Y, (B.botNeighborSet y).ncard ≤ n)
    (hcard : n * (p - 1) + 1 ≤ Nat.card X) :
    ∃ (x : Fin p → X) (y : Fin p → Y),
      Function.Injective x ∧ Function.Injective y ∧
        ∀ i j : Fin p, B.Adj (x i) (y j) ↔ i = j := by
  cases p with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, Function.injective_of_subsingleton _,
      Function.injective_of_subsingleton _, fun i ↦ Fin.elim0 i⟩
  | succ p' =>
    classical
    have := Fintype.ofFinite X
    have := Fintype.ofFinite Y
    let 𝒟 : Finset (Finset Y) :=
      Finset.univ.filter (fun S : Finset Y ↦ ∀ x : X, ∃ y ∈ S, B.Adj x y)
    have h𝒟_ne : 𝒟.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x ↦ by
      obtain ⟨y, hy⟩ := hX x
      exact ⟨y, Finset.mem_univ y, hy⟩⟩⟩
    obtain ⟨Y', hY'_mem, hY'_min⟩ := Finset.exists_min_image 𝒟 Finset.card h𝒟_ne
    have hdom : ∀ x : X, ∃ y ∈ Y', B.Adj x y := (Finset.mem_filter.mp hY'_mem).2
    have hpriv : ∀ y ∈ Y', ∃ x : X, B.Adj x y ∧ ∀ y' ∈ Y', B.Adj x y' → y' = y := by
      intro y hy
      by_contra hno
      push Not at hno
      have herase_mem : Y'.erase y ∈ 𝒟 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x ↦ ?_⟩
        obtain ⟨y₀, hy₀, hxy₀⟩ := hdom x
        by_cases hy0 : y₀ = y
        · subst hy0
          obtain ⟨y', hy', hxy', hy'_ne⟩ := hno x hxy₀
          exact ⟨y', Finset.mem_erase.mpr ⟨hy'_ne, hy'⟩, hxy'⟩
        · exact ⟨y₀, Finset.mem_erase.mpr ⟨hy0, hy₀⟩, hxy₀⟩
      have hle := hY'_min (Y'.erase y) herase_mem
      have hlt := Finset.card_erase_lt_of_mem hy
      omega
    have hcov : (Finset.univ : Finset X) ⊆
        Y'.biUnion (fun y ↦ Finset.univ.filter fun x ↦ B.Adj x y) := by
      intro x _
      obtain ⟨y, hy, hxy⟩ := hdom x
      exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩
    have hcard_X : Nat.card X ≤ Y'.card * n := by
      calc Nat.card X = (Finset.univ : Finset X).card := by
            rw [Finset.card_univ, Nat.card_eq_fintype_card]
        _ ≤ (Y'.biUnion (fun y ↦ Finset.univ.filter fun x ↦ B.Adj x y)).card :=
            Finset.card_le_card hcov
        _ ≤ ∑ y ∈ Y', (Finset.univ.filter fun x ↦ B.Adj x y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ Y', n := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            have hset : ((Finset.univ.filter fun x ↦ B.Adj x y : Finset X) : Set X) =
                B.botNeighborSet y := by
              ext x; simp [BipartiteGraph.mem_botNeighborSet]
            rw [← Set.ncard_coe_finset, hset]
            exact hY y
        _ = Y'.card * n := by simp
    have hp_le : p' + 1 ≤ Y'.card := by
      rw [Nat.add_sub_cancel] at hcard
      have hmul_lt : n * p' < n * Y'.card := by
        rw [mul_comm n Y'.card]
        exact lt_of_lt_of_le (Nat.lt_succ_of_le (le_refl _)) (hcard.trans hcard_X)
      exact Nat.lt_of_mul_lt_mul_left hmul_lt
    have hcard_emb : Fintype.card (Fin (p' + 1)) ≤ Fintype.card Y' := by
      simpa only [Fintype.card_fin, Fintype.card_coe] using hp_le
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard_emb
    let y : Fin (p' + 1) → Y := fun i ↦ (emb i).val
    have hy_inj : Function.Injective y := Subtype.val_injective.comp emb.injective
    choose x hx_adj hx_uniq using fun i ↦ hpriv (y i) (emb i).property
    have hadj_iff : ∀ i j : Fin (p' + 1), B.Adj (x i) (y j) ↔ i = j := fun i j ↦
      ⟨fun h ↦ hy_inj (hx_uniq i (y j) (emb j).property h).symm, fun h ↦ h ▸ hx_adj i⟩
    have hx_inj : Function.Injective x := fun i j h ↦ by
      have hadj : B.Adj (x i) (y j) := h ▸ hx_adj j
      exact (hadj_iff i j).mp hadj
    exact ⟨x, y, hx_inj, hy_inj, hadj_iff⟩

private lemma isInducedMatching_edgeImage_toSimpleGraph [DecidableEq X] [DecidableEq Y]
    {B : BipartiteGraph X Y} {p : ℕ} {x : Fin p → X} {y : Fin p → Y}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hadj : ∀ i j : Fin p, B.Adj (x i) (y j) ↔ i = j) :
    let M : Finset (Sym2 (X ⊕ Y)) := Finset.univ.image fun i ↦ s(Sum.inl (x i), Sum.inr (y i))
    M.card = p ∧ B.toSimpleGraph.IsInducedMatching (M : Set (Sym2 (X ⊕ Y))) := by
  let edgeOf : Fin p → Sym2 (X ⊕ Y) := fun i ↦ s(Sum.inl (x i), Sum.inr (y i))
  have hedge_inj : Function.Injective edgeOf := fun i j hij ↦ by
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hx (Sum.inl.inj h1)
    · exact absurd h1 (by simp)
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hedge_inj, Finset.card_univ, Fintype.card_fin]
  · intro e he
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he) with ⟨i, -, rfl⟩
    exact (hadj i i).mpr rfl
  · intro e₁ he₁ e₂ he₂ hne u hu v hv
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he₁) with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he₂) with ⟨j, -, rfl⟩
    have hij : i ≠ j := fun heq ↦ hne (heq ▸ rfl)
    rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact ⟨fun h ↦ hij (hx (Sum.inl.inj h)), B.toSimpleGraph_adj_inl_inl _ _⟩
    · exact ⟨by simp, fun h ↦ hij ((hadj i j).mp h)⟩
    · exact ⟨by simp, fun h ↦ hij.symm ((hadj j i).mp h)⟩
    · exact ⟨fun h ↦ hij (hy (Sum.inr.inj h)), B.toSimpleGraph_adj_inr_inr _ _⟩

/-- Part-preserving induced bipartite subgraph form of
`BipartiteGraph.exists_inducedMatching_fun_of_botNeighborSet_ncard_le`: `matching p` is an induced
bipartite subgraph of `B`. -/
theorem matching_isInducedSubgraph_of_botNeighborSet_ncard_le [Finite X] [Finite Y]
    {B : BipartiteGraph X Y} {n p : ℕ}
    (hX : ∀ x : X, ∃ y : Y, B.Adj x y)
    (hY : ∀ y : Y, (B.botNeighborSet y).ncard ≤ n)
    (hcard : n * (p - 1) + 1 ≤ Nat.card X) :
    (matching p).IsInducedSubgraph B := by
  obtain ⟨x, y, hx, hy, hadj⟩ := exists_inducedMatching_fun_of_botNeighborSet_ncard_le hX hY hcard
  exact ⟨{ topEmbedding := ⟨x, hx⟩, botEmbedding := ⟨y, hy⟩, map_rel_iff' := hadj _ _ }⟩

/-- Simple-graph induced matching form on `B.toSimpleGraph` of
`BipartiteGraph.exists_inducedMatching_fun_of_botNeighborSet_ncard_le`. -/
theorem exists_isInducedMatching_toSimpleGraph_of_botNeighborSet_ncard_le [Finite X] [Finite Y]
    {B : BipartiteGraph X Y} {n p : ℕ}
    (hX : ∀ x : X, ∃ y : Y, B.Adj x y)
    (hY : ∀ y : Y, (B.botNeighborSet y).ncard ≤ n)
    (hcard : n * (p - 1) + 1 ≤ Nat.card X) :
    ∃ M : Finset (Sym2 (X ⊕ Y)),
      M.card = p ∧ B.toSimpleGraph.IsInducedMatching (M : Set (Sym2 (X ⊕ Y))) := by
  classical
  obtain ⟨x, y, hx, hy, hadj⟩ := exists_inducedMatching_fun_of_botNeighborSet_ncard_le hX hY hcard
  exact ⟨_, isInducedMatching_edgeImage_toSimpleGraph hx hy hadj⟩

/-- Combined bipartite induced-matching extraction theorem returning endpoint finsets `S : Finset X`
and `T : Finset Y`, an injective edge pairing `f : Fin p → X × Y`, and an induced matching
`M : Finset (Sym2 (X ⊕ Y))` of cardinality `p` in `B.toSimpleGraph`. -/
theorem exists_inducedMatching_of_botNeighborSet_ncard_le [Finite X] [Finite Y]
    {B : BipartiteGraph X Y} {n p : ℕ}
    (hX : ∀ x : X, ∃ y : Y, B.Adj x y)
    (hY : ∀ y : Y, (B.botNeighborSet y).ncard ≤ n)
    (hcard : n * (p - 1) + 1 ≤ Nat.card X) :
    ∃ (S : Finset X) (T : Finset Y) (f : Fin p → X × Y) (M : Finset (Sym2 (X ⊕ Y))),
      S.card = p ∧ T.card = p ∧ Function.Injective f ∧
        (∀ i, (f i).1 ∈ S ∧ (f i).2 ∈ T) ∧
        (∀ i j : Fin p, B.Adj (f i).1 (f j).2 ↔ i = j) ∧
        M.card = p ∧ B.toSimpleGraph.IsInducedMatching (M : Set (Sym2 (X ⊕ Y))) := by
  classical
  obtain ⟨x, y, hx, hy, hadj⟩ := exists_inducedMatching_fun_of_botNeighborSet_ncard_le hX hY hcard
  let S : Finset X := Finset.univ.image x
  let T : Finset Y := Finset.univ.image y
  let f : Fin p → X × Y := fun i ↦ (x i, y i)
  obtain ⟨hM_card, hM⟩ := isInducedMatching_edgeImage_toSimpleGraph hx hy hadj
  refine ⟨S, T, f, _, ?_, ?_, fun i j hij ↦ hx (congrArg Prod.fst hij),
    fun i ↦ ⟨Finset.mem_image_of_mem x (Finset.mem_univ i),
      Finset.mem_image_of_mem y (Finset.mem_univ i)⟩, hadj, hM_card, hM⟩
  · rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_image_of_injective _ hy, Finset.card_univ, Fintype.card_fin]

end InducedMatchingBound

section Tightness

/-- Tightness construction for the bipartite induced matching lower bound: `p - 1` disjoint stars
`K_{1, n}` on top part `Fin (p - 1) × Fin n` and bottom part `Fin (p - 1)`. -/
def tightMatchingBipartite (p n : ℕ) : BipartiteGraph (Fin (p - 1) × Fin n) (Fin (p - 1)) :=
  ofAdj (fun a b ↦ a.1 = b)

/-- Definitional expansion of `BipartiteGraph.tightMatchingBipartite`. -/
lemma tightMatchingBipartite_def (p n : ℕ) :
    tightMatchingBipartite p n =
      ofAdj (fun (a : Fin (p - 1) × Fin n) (b : Fin (p - 1)) ↦ a.1 = b) :=
  rfl

/-- Adjacency characterization for `BipartiteGraph.tightMatchingBipartite`. -/
@[simp, grind =]
lemma tightMatchingBipartite_adj (p n : ℕ) (a : Fin (p - 1) × Fin n) (b : Fin (p - 1)) :
    (tightMatchingBipartite p n).Adj a b ↔ a.1 = b := Iff.rfl

/-- Every top-part vertex of `tightMatchingBipartite p n` has a neighbor in the bottom part. -/
theorem tightMatchingBipartite_exists_adj (p n : ℕ) (x : Fin (p - 1) × Fin n) :
    ∃ y : Fin (p - 1), (tightMatchingBipartite p n).Adj x y :=
  ⟨x.1, rfl⟩

/-- Every bottom-part vertex of `tightMatchingBipartite p n` has exactly `n` neighbors in the top
part. -/
@[simp]
theorem tightMatchingBipartite_ncard_botNeighborSet (p n : ℕ) (y : Fin (p - 1)) :
    ((tightMatchingBipartite p n).botNeighborSet y).ncard = n := by
  have heq : (tightMatchingBipartite p n).botNeighborSet y =
      Set.range (fun j : Fin n ↦ (y, j)) := by
    ext ⟨i, j⟩
    simp only [mem_botNeighborSet, tightMatchingBipartite_adj, Set.mem_range, Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨j, h.symm, rfl⟩, fun ⟨_, h1, _⟩ ↦ h1.symm⟩
  rw [heq, Set.ncard_range_of_injective (fun _ _ h ↦ (Prod.mk.injEq ..).mp h |>.2)]
  simp

/-- Top-part cardinality of `tightMatchingBipartite p n` equals `n * (p - 1)`. -/
theorem tightMatchingBipartite_natCard_top (p n : ℕ) :
    Nat.card (Fin (p - 1) × Fin n) = n * (p - 1) := by
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, mul_comm]

/-- For `1 ≤ p`, `tightMatchingBipartite p n` admits no induced matching (in fact no semi-induced
matching) of size `p`. -/
theorem not_exists_inducedMatching_tightMatchingBipartite {p n : ℕ} (hp : 1 ≤ p) :
    ¬ ∃ (x : Fin p → Fin (p - 1) × Fin n) (y : Fin p → Fin (p - 1)),
      Function.Injective x ∧ Function.Injective y ∧
        ∀ i j : Fin p, (tightMatchingBipartite p n).Adj (x i) (y j) ↔ i = j := by
  rintro ⟨_, y, _, hy, _⟩
  have hcard := Fintype.card_le_of_injective y hy
  simp only [Fintype.card_fin] at hcard
  omega

/-- For `1 ≤ p`, `BipartiteGraph.matching p` is not an induced bipartite subgraph of
`tightMatchingBipartite p n`. -/
theorem not_matching_isInducedSubgraph_tightMatchingBipartite {p n : ℕ} (hp : 1 ≤ p) :
    ¬ (matching p).IsInducedSubgraph (tightMatchingBipartite p n) := by
  rintro ⟨f⟩
  exact not_exists_inducedMatching_tightMatchingBipartite hp
    ⟨f.topEmbedding, f.botEmbedding, f.topEmbedding.injective, f.botEmbedding.injective,
      fun i j ↦ f.map_rel_iff⟩

/-- For `1 ≤ p`, `(tightMatchingBipartite p n).toSimpleGraph` contains no induced matching of size
`p`. -/
theorem not_exists_isInducedMatching_toSimpleGraph_tightMatchingBipartite {p n : ℕ} (hp : 1 ≤ p) :
    ¬ ∃ M : Finset (Sym2 ((Fin (p - 1) × Fin n) ⊕ Fin (p - 1))),
      M.card = p ∧ (tightMatchingBipartite p n).toSimpleGraph.IsInducedMatching (M : Set _) := by
  classical
  rintro ⟨M, hcard, hM⟩
  have hproj : ∀ e ∈ M, ∃ b : Fin (p - 1), Sum.inr b ∈ e := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have hadj : (tightMatchingBipartite p n).toSimpleGraph.Adj u v := hM.1 s(u, v) he
      cases u <;> cases v
      · exact False.elim hadj
      · exact ⟨_, Sym2.mem_mk_right _ _⟩
      · exact ⟨_, Sym2.mem_mk_left _ _⟩
      · exact False.elim hadj
  choose f hf using fun e : M ↦ hproj e.val e.property
  have hfinj : Function.Injective f := by
    intro e₁ e₂ heq
    by_contra hne
    have hne' : e₁.val ≠ e₂.val := fun h ↦ hne (Subtype.ext h)
    exact (hM.not_mem_of_ne e₁.property e₂.property hne' (hf e₁)) (heq ▸ hf e₂)
  have hle := Fintype.card_le_of_injective f hfinj
  simp only [Fintype.card_coe, Fintype.card_fin] at hle
  omega

/-- Concrete nontrivial tightness witness at `p = 3, n = 2`: `tightMatchingBipartite 3 2` has `4 =
2 * (3 - 1)` top-part vertices, nontrivial parts, every top vertex matched, every bottom degree
equal to `2`, and no `3`-edge induced matching. -/
theorem exists_nontrivial_tightMatchingBipartite_witness :
    Nontrivial (Fin (3 - 1) × Fin 2) ∧ Nontrivial (Fin (3 - 1)) ∧
      (∀ x : Fin (3 - 1) × Fin 2, ∃ y : Fin (3 - 1), (tightMatchingBipartite 3 2).Adj x y) ∧
      (∀ y : Fin (3 - 1), ((tightMatchingBipartite 3 2).botNeighborSet y).ncard = 2) ∧
      Nat.card (Fin (3 - 1) × Fin 2) = 2 * (3 - 1) ∧
      ¬ (matching 3).IsInducedSubgraph (tightMatchingBipartite 3 2) :=
  ⟨inferInstance, inferInstance, tightMatchingBipartite_exists_adj 3 2,
    tightMatchingBipartite_ncard_botNeighborSet 3 2, tightMatchingBipartite_natCard_top 3 2,
    not_matching_isInducedSubgraph_tightMatchingBipartite (by decide)⟩

end Tightness

end BipartiteGraph

namespace SimpleGraph

section BipartiteMatchingWrappers

/-- `SimpleGraph` finset wrapper for
`BipartiteGraph.exists_inducedMatching_fun_of_botNeighborSet_ncard_le`:
if every `a ∈ A` has a neighbor in `B`, every `b ∈ B` has `(A.filter fun a ↦ G.Adj a b).card ≤ n`,
and `n * (p - 1) + 1 ≤ A.card`, then there exist injective sequences `x : Fin p → V` in `A` and
`y : Fin p → V` in `B` forming an induced matching across `(A, B)`. -/
theorem exists_inducedMatching_between_finsets {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} {n p : ℕ}
    (hA : ∀ a ∈ A, ∃ b ∈ B, G.Adj a b)
    (hB : ∀ b ∈ B, (A.filter fun a ↦ G.Adj a b).card ≤ n)
    (hcard : n * (p - 1) + 1 ≤ A.card) :
    ∃ (x : Fin p → V) (y : Fin p → V),
      (∀ i, x i ∈ A) ∧ (∀ i, y i ∈ B) ∧
      Function.Injective x ∧ Function.Injective y ∧
      ∀ i j : Fin p, G.Adj (x i) (y j) ↔ i = j := by
  classical
  let BG := BipartiteGraph.betweenParts G (A : Set V) (B : Set V)
  have hX : ∀ a : (A : Set V), ∃ b : (B : Set V), BG.Adj a b := fun ⟨a, ha⟩ ↦ by
    obtain ⟨b, hb, hab⟩ := hA a ha
    exact ⟨⟨b, hb⟩, hab⟩
  have hY : ∀ b : (B : Set V), (BG.botNeighborSet b).ncard ≤ n := fun ⟨b, hb⟩ ↦ by
    have heq : (BG.botNeighborSet ⟨b, hb⟩).ncard = (A.filter fun a ↦ G.Adj a b).card := by
      rw [← Nat.card_coe_set_eq]
      have hcard_eq : Nat.card (BG.botNeighborSet ⟨b, hb⟩) =
          Nat.card (A.filter fun a ↦ G.Adj a b) :=
        Nat.card_congr
          { toFun := fun ⟨a, ha⟩ ↦ ⟨a.val, Finset.mem_filter.mpr ⟨a.property, ha⟩⟩
            invFun := fun ⟨a, ha⟩ ↦ ⟨⟨a, (Finset.mem_filter.mp ha).1⟩, (Finset.mem_filter.mp ha).2⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
      simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hcard_eq
    rw [heq]
    exact hB b hb
  have hcard' : n * (p - 1) + 1 ≤ Nat.card (A : Set V) := by
    simpa only [Nat.card_coe_set_eq, Set.ncard_coe_finset] using hcard
  obtain ⟨x, y, hx, hy, hadj⟩ :=
    BipartiteGraph.exists_inducedMatching_fun_of_botNeighborSet_ncard_le hX hY hcard'
  refine ⟨fun i ↦ (x i).val, fun i ↦ (y i).val, fun i ↦ (x i).property, fun i ↦ (y i).property,
    Subtype.val_injective.comp hx, Subtype.val_injective.comp hy, fun i j ↦ hadj i j⟩

/-- `SimpleGraph` wrapper for two **disjoint** finsets `A B : Finset V`, additionally guaranteeing
that every `x i` is distinct from every `y j`. -/
theorem exists_inducedMatching_between_disjoint_finsets {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B : Finset V} (hAB : Disjoint A B) {n p : ℕ}
    (hA : ∀ a ∈ A, ∃ b ∈ B, G.Adj a b)
    (hB : ∀ b ∈ B, (A.filter fun a ↦ G.Adj a b).card ≤ n)
    (hcard : n * (p - 1) + 1 ≤ A.card) :
    ∃ (x : Fin p → V) (y : Fin p → V),
      (∀ i, x i ∈ A) ∧ (∀ i, y i ∈ B) ∧
      Function.Injective x ∧ Function.Injective y ∧
      (∀ i j : Fin p, x i ≠ y j) ∧
      ∀ i j : Fin p, G.Adj (x i) (y j) ↔ i = j := by
  obtain ⟨x, y, hxA, hyB, hx, hy, hadj⟩ :=
    exists_inducedMatching_between_finsets hA hB hcard
  exact ⟨x, y, hxA, hyB, hx, hy,
    fun i j heq ↦ Finset.disjoint_left.mp hAB (hxA i) (heq ▸ hyB j), hadj⟩

/-- Induced-matching set wrapper for two disjoint independent finsets `A B : Finset V` in `G`. -/
theorem exists_isInducedMatching_between_disjoint_indep_finsets {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B : Finset V} (hAB : Disjoint A B)
    (hA_ind : G.IsIndepSet (A : Set V)) (hB_ind : G.IsIndepSet (B : Set V))
    {n p : ℕ}
    (hA : ∀ a ∈ A, ∃ b ∈ B, G.Adj a b)
    (hB : ∀ b ∈ B, (A.filter fun a ↦ G.Adj a b).card ≤ n)
    (hcard : n * (p - 1) + 1 ≤ A.card) :
    ∃ M : Finset (Sym2 V), M.card = p ∧ G.IsInducedMatching (M : Set (Sym2 V)) ∧
      ∀ e ∈ M, ∃ a ∈ A, ∃ b ∈ B, e = s(a, b) := by
  classical
  obtain ⟨x, y, hxA, hyB, hx, hy, hdisj, hadj⟩ :=
    exists_inducedMatching_between_disjoint_finsets hAB hA hB hcard
  let edgeOf : Fin p → Sym2 V := fun i ↦ s(x i, y i)
  have hedge_inj : Function.Injective edgeOf := fun i j hij ↦ by
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hx h1
    · exact absurd h1 (hdisj i j)
  let M : Finset (Sym2 V) := Finset.univ.image edgeOf
  refine ⟨M, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injective _ hedge_inj, Finset.card_univ, Fintype.card_fin]
  · intro e he
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he) with ⟨i, -, rfl⟩
    exact (hadj i i).mpr rfl
  · intro e₁ he₁ e₂ he₂ hne u hu v hv
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he₁) with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he₂) with ⟨j, -, rfl⟩
    have hij : i ≠ j := fun heq ↦ hne (heq ▸ rfl)
    rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact ⟨fun h ↦ hij (hx h), hA_ind (hxA i) (hxA j) (fun h ↦ hij (hx h))⟩
    · exact ⟨hdisj i j, fun h ↦ hij ((hadj i j).mp h)⟩
    · exact ⟨(hdisj j i).symm, fun h ↦ hij.symm ((hadj j i).mp h.symm)⟩
    · exact ⟨fun h ↦ hij (hy h), hB_ind (hyB i) (hyB j) (fun h ↦ hij (hy h))⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨i, -, rfl⟩
    exact ⟨x i, hxA i, y i, hyB i, rfl⟩

end BipartiteMatchingWrappers

/-! ### 3. Atminas–Lozin–Razgon Multipartite Ramsey Lemma ($MR(k, q)$) -/

section MultipartiteBicliqueRamsey

/-- Predicate for the Atminas–Lozin–Razgon multipartite biclique Ramsey property:
`IsMultipartiteBicliqueRamsey N k q` holds if for every graph `G` on `Fin m` and every `k`-tuple of
subsets `P : Fin k → Finset (Fin m)` each of cardinality at least `N`, there exist `q`-element
subsets `U i ⊆ P i` such that for all `i ≠ j`, `(U i, U j)` is either complete or anticomplete in
`G`. -/
def IsMultipartiteBicliqueRamsey (N k q : ℕ) : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)) (P : Fin k → Finset (Fin m)),
    (∀ i, N ≤ (P i).card) →
      ∃ U : Fin k → Finset (Fin m),
        (∀ i, U i ⊆ P i ∧ (U i).card = q) ∧
          ∀ ⦃i j : Fin k⦄, i ≠ j →
            (∀ u ∈ U i, ∀ v ∈ U j, G.Adj u v) ∨ (∀ u ∈ U i, ∀ v ∈ U j, ¬ G.Adj u v)

/-- Definitional expansion of `SimpleGraph.IsMultipartiteBicliqueRamsey`. -/
lemma isMultipartiteBicliqueRamsey_def (N k q : ℕ) :
    IsMultipartiteBicliqueRamsey N k q =
      (∀ (m : ℕ) (G : SimpleGraph (Fin m)) (P : Fin k → Finset (Fin m)),
        (∀ i, N ≤ (P i).card) →
          ∃ U : Fin k → Finset (Fin m),
            (∀ i, U i ⊆ P i ∧ (U i).card = q) ∧
              ∀ ⦃i j : Fin k⦄, i ≠ j →
                (∀ u ∈ U i, ∀ v ∈ U j, G.Adj u v) ∨ (∀ u ∈ U i, ∀ v ∈ U j, ¬ G.Adj u v)) :=
  rfl

/-- Unfolding characterization of `SimpleGraph.IsMultipartiteBicliqueRamsey`. -/
@[grind =]
lemma isMultipartiteBicliqueRamsey_iff {N k q : ℕ} :
    IsMultipartiteBicliqueRamsey N k q ↔
      ∀ (m : ℕ) (G : SimpleGraph (Fin m)) (P : Fin k → Finset (Fin m)),
        (∀ i, N ≤ (P i).card) →
          ∃ U : Fin k → Finset (Fin m),
            (∀ i, U i ⊆ P i ∧ (U i).card = q) ∧
              ∀ ⦃i j : Fin k⦄, i ≠ j →
                (∀ u ∈ U i, ∀ v ∈ U j, G.Adj u v) ∨ (∀ u ∈ U i, ∀ v ∈ U j, ¬ G.Adj u v) :=
  Iff.rfl

/-- Upward monotonicity of `SimpleGraph.IsMultipartiteBicliqueRamsey` in the part size `N`. -/
theorem IsMultipartiteBicliqueRamsey.mono {N N' k q : ℕ}
    (h : IsMultipartiteBicliqueRamsey N k q) (hle : N ≤ N') :
    IsMultipartiteBicliqueRamsey N' k q :=
  fun m G P hP ↦ h m G P fun i ↦ hle.trans (hP i)

/-- Universe-polymorphic transfer of `SimpleGraph.IsMultipartiteBicliqueRamsey`: applies to any
vertex type `V : Type u` and any simple graph `G : SimpleGraph V`. -/
theorem IsMultipartiteBicliqueRamsey.exists_subset {N k q : ℕ}
    (h : IsMultipartiteBicliqueRamsey N k q) {V : Type u} (G : SimpleGraph V)
    (P : Fin k → Finset V) (hP : ∀ i, N ≤ (P i).card) :
    ∃ U : Fin k → Finset V,
      (∀ i, U i ⊆ P i ∧ (U i).card = q) ∧
        ∀ ⦃i j : Fin k⦄, i ≠ j →
          (∀ u ∈ U i, ∀ v ∈ U j, G.Adj u v) ∨ (∀ u ∈ U i, ∀ v ∈ U j, ¬ G.Adj u v) := by
  classical
  let S : Finset V := Finset.univ.biUnion P
  let e : S ≃ Fin S.card := (Fintype.equivFinOfCardEq (Fintype.card_coe S))
  let g : Fin S.card ↪ V := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let G₀ : SimpleGraph (Fin S.card) := G.comap g
  let P₀ : Fin k → Finset (Fin S.card) := fun i ↦ Finset.univ.filter (fun x ↦ g x ∈ P i)
  have hP₀_map : ∀ i, (P₀ i).map g = P i := fun i ↦ by
    ext v
    simp only [P₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, hx, hxv⟩ ↦ hxv ▸ hx, fun hv ↦ ?_⟩
    have hvS : v ∈ S := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩
    refine ⟨e ⟨v, hvS⟩, ?_, ?_⟩
    · simpa [g] using hv
    · change g (e ⟨v, hvS⟩) = v
      simp [g]
  have hP₀_card : ∀ i, N ≤ (P₀ i).card := fun i ↦ by
    rw [← Finset.card_map g, hP₀_map i]
    exact hP i
  obtain ⟨U₀, hU₀_sub, hU₀_adj⟩ := h S.card G₀ P₀ hP₀_card
  refine ⟨fun i ↦ (U₀ i).map g, fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
    exact (Finset.mem_filter.mp ((hU₀_sub i).1 hx)).2
  · rw [Finset.card_map, (hU₀_sub i).2]
  · rcases hU₀_adj hij with hadj | hnadj
    · refine Or.inl fun u hu v hv ↦ ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
      exact hadj x hx y hy
    · refine Or.inr fun u hu v hv ↦ ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
      exact hnadj x hx y hy

/-- Disjointness-preserving form of `IsMultipartiteBicliqueRamsey.exists_subset`. -/
theorem IsMultipartiteBicliqueRamsey.exists_subset_disjoint {N k q : ℕ}
    (h : IsMultipartiteBicliqueRamsey N k q) {V : Type u} (G : SimpleGraph V)
    {P : Fin k → Finset V} (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hP : ∀ i, N ≤ (P i).card) :
    ∃ U : Fin k → Finset V,
      (∀ i, U i ⊆ P i ∧ (U i).card = q) ∧ (Pairwise fun i j ↦ Disjoint (U i) (U j)) ∧
        ∀ ⦃i j : Fin k⦄, i ≠ j →
          (∀ u ∈ U i, ∀ v ∈ U j, G.Adj u v) ∨ (∀ u ∈ U i, ∀ v ∈ U j, ¬ G.Adj u v) := by
  obtain ⟨U, hU_sub, hU_adj⟩ := h.exists_subset G P hP
  exact ⟨U, hU_sub, fun i j hij ↦ (hdisj hij).mono (hU_sub i).1 (hU_sub j).1, hU_adj⟩

/-- Equivalence of `SimpleGraph.IsMultipartiteBicliqueRamsey` with its pairwise-disjoint variant. -/
theorem isMultipartiteBicliqueRamsey_iff_pairwise_disjoint {N k q : ℕ} :
    IsMultipartiteBicliqueRamsey N k q ↔
      ∀ {V : Type u} (G : SimpleGraph V) {P : Fin k → Finset V},
        (Pairwise fun i j ↦ Disjoint (P i) (P j)) → (∀ i, N ≤ (P i).card) →
          ∃ U : Fin k → Finset V,
            (∀ i, U i ⊆ P i ∧ (U i).card = q) ∧
              ∀ ⦃i j : Fin k⦄, i ≠ j →
                (∀ u ∈ U i, ∀ v ∈ U j, G.Adj u v) ∨ (∀ u ∈ U i, ∀ v ∈ U j, ¬ G.Adj u v) := by
  refine ⟨fun h V G P _ hP ↦ h.exists_subset G P hP, fun h m G P hP ↦ ?_⟩
  let g : Fin k → (Fin m ↪ ULift.{u} (Fin k × Fin m)) := fun i ↦
    ⟨fun v ↦ ULift.up (i, v), fun _ _ hxy ↦ (Prod.mk.injEq ..).mp (ULift.up.inj hxy) |>.2⟩
  let G' : SimpleGraph (ULift.{u} (Fin k × Fin m)) :=
    { Adj := fun a b ↦ a.down.1 ≠ b.down.1 ∧ G.Adj a.down.2 b.down.2
      symm := ⟨fun _ _ ⟨hne, hadj⟩ ↦ ⟨hne.symm, hadj.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  let P' : Fin k → Finset (ULift.{u} (Fin k × Fin m)) := fun i ↦ (P i).map (g i)
  have hdisj' : Pairwise fun i j ↦ Disjoint (P' i) (P' j) := fun i j hij ↦ by
    dsimp only
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hx₂
    exact hij ((Prod.mk.injEq ..).mp (ULift.up.inj hv)).1.symm
  have hP' : ∀ i, N ≤ (P' i).card := fun i ↦ by
    simpa only [P', Finset.card_map] using hP i
  obtain ⟨U', hU'_sub, hU'_adj⟩ := h G' hdisj' hP'
  let U : Fin k → Finset (Fin m) := fun i ↦ (U' i).image (fun p ↦ p.down.2)
  have hU_sub : ∀ i, U i ⊆ P i := fun i u hu ↦ by
    obtain ⟨p, hpU, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v, hvP, hv_eq⟩ := Finset.mem_map.mp ((hU'_sub i).1 hpU)
    have hvs : v = p.down.2 := congrArg (fun x ↦ x.down.2) hv_eq
    exact hvs ▸ hvP
  have hU_card : ∀ i, (U i).card = q := fun i ↦ by
    have hinj : Set.InjOn (fun p : ULift.{u} (Fin k × Fin m) ↦ p.down.2)
        (U' i : Set (ULift.{u} (Fin k × Fin m))) := by
      intro p hp q' hq heq
      obtain ⟨u, _, hu_eq⟩ := Finset.mem_map.mp ((hU'_sub i).1 hp)
      obtain ⟨v, _, hv_eq⟩ := Finset.mem_map.mp ((hU'_sub i).1 hq)
      have hp1 : p.down.1 = i := (congrArg (fun x ↦ x.down.1) hu_eq).symm
      have hq1 : q'.down.1 = i := (congrArg (fun x ↦ x.down.1) hv_eq).symm
      exact ULift.ext (Prod.ext (hp1.trans hq1.symm) heq)
    rw [Finset.card_image_of_injOn hinj, (hU'_sub i).2]
  refine ⟨U, fun i ↦ ⟨hU_sub i, hU_card i⟩, fun i j hij ↦ ?_⟩
  rcases hU'_adj hij with hadj | hnadj
  · refine Or.inl fun u hu v hv ↦ ?_
    obtain ⟨p, hpU, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨q', hqU, rfl⟩ := Finset.mem_image.mp hv
    exact (hadj p hpU q' hqU).2
  · refine Or.inr fun u hu v hv ↦ ?_
    obtain ⟨p, hpU, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨q', hqU, rfl⟩ := Finset.mem_image.mp hv
    intro hG
    exact hnadj p hpU q' hqU ⟨by
      obtain ⟨_, _, hp_eq⟩ := Finset.mem_map.mp ((hU'_sub i).1 hpU)
      obtain ⟨_, _, hq_eq⟩ := Finset.mem_map.mp ((hU'_sub j).1 hqU)
      rw [← congrArg (fun x ↦ x.down.1) hp_eq, ← congrArg (fun x ↦ x.down.1) hq_eq]
      exact hij, hG⟩

/-- Existence of a threshold `N ≥ 1` satisfying `SimpleGraph.IsMultipartiteBicliqueRamsey N k q`,
proved via `PaperLib.Finset.exists_product_isUniformMono`. -/
theorem exists_isMultipartiteBicliqueRamsey (k q : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ IsMultipartiteBicliqueRamsey N k q := by
  classical
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine ⟨1, le_rfl, fun m G P _ ↦ ⟨fun _ ↦ ∅, fun _ ↦ ⟨Finset.empty_subset _, rfl⟩, ?_⟩⟩
    exact fun i j _ ↦ Or.inl fun u hu ↦ False.elim (Finset.notMem_empty u hu)
  · obtain ⟨N, hN_pos, hRamsey⟩ :=
      PaperLib.Finset.exists_product_isUniformMono k 1 q (Fin k → Fin k → Bool)
    refine ⟨N, hN_pos, fun m G P hP ↦ ?_⟩
    choose T hTP hTcard using fun i ↦ Finset.exists_subset_card_eq (hP i)
    have hTcard' : ∀ i, Fintype.card (T i) = N := fun i ↦
      (Fintype.card_coe (T i)).trans (hTcard i)
    let eT : ∀ i, Fin N ≃ T i := fun i ↦ (Fintype.equivFinOfCardEq (hTcard' i)).symm
    let f : Fin k → Fin N ↪ Fin m := fun i ↦
      (eT i).toEmbedding.trans (Function.Embedding.subtype _)
    let pick : {e : Finset (Fin N) // e.card = 1} → Fin N := fun e ↦
      e.val.min' (Finset.card_pos.mp (by rw [e.property]; exact Nat.zero_lt_one))
    let sing : Fin N → {e : Finset (Fin N) // e.card = 1} := fun x ↦
      ⟨{x}, Finset.card_singleton x⟩
    have hpick_sing : ∀ x : Fin N, pick (sing x) = x := fun x ↦ Finset.min'_singleton x
    let c : (Fin k → {e : Finset (Fin N) // e.card = 1}) → (Fin k → Fin k → Bool) :=
      fun E i j ↦ decide (G.Adj (f i (pick (E i))) (f j (pick (E j))))
    obtain ⟨M, γ, hM_card, hM_mono⟩ := hRamsey c
    let z : Fin k → Fin N := fun t ↦
      (M t).min' (Finset.card_pos.mp (by rw [hM_card t]; exact hq))
    have hz_mem : ∀ t, z t ∈ M t := fun t ↦ Finset.min'_mem _ _
    let U : Fin k → Finset (Fin m) := fun i ↦ (M i).map (f i)
    refine ⟨U, fun i ↦ ⟨fun u hu ↦ ?_, (Finset.card_map (f i)).trans (hM_card i)⟩, ?_⟩
    · obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hu
      exact hTP i (eT i x).property
    · intro i j hij
      have h_adj_eq : ∀ x ∈ M i, ∀ y ∈ M j,
          decide (G.Adj (f i x) (f j y)) = γ i j := fun x hx y hy ↦ by
        let E : Fin k → {e : Finset (Fin N) // e.card = 1} := fun t ↦
          if t = i then sing x else if t = j then sing y else sing (z t)
        have hEM : ∀ t, (E t).val ⊆ M t := fun t ↦ by
          dsimp only [E]
          split_ifs with hti htj
          · subst hti; exact Finset.singleton_subset_iff.mpr hx
          · subst htj; exact Finset.singleton_subset_iff.mpr hy
          · exact Finset.singleton_subset_iff.mpr (hz_mem t)
        have hEi : E i = sing x := by simp [E]
        have hEj : E j = sing y := by simp [E, hij.symm]
        have hcE := congrFun (congrFun (hM_mono E hEM) i) j
        simpa only [c, hEi, hEj, hpick_sing] using hcE
      cases hγ : γ i j with
      | true =>
        refine Or.inl fun u hu v hv ↦ ?_
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
        exact of_decide_eq_true ((h_adj_eq x hx y hy).trans hγ)
      | false =>
        refine Or.inr fun u hu v hv ↦ ?_
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
        exact of_decide_eq_false ((h_adj_eq x hx y hy).trans hγ)

/-- **Atminas–Lozin–Razgon Multipartite Ramsey Lemma** (`MR(k, q)`): for all `k, q : ℕ`, there
exists `N ≥ 1` such that any `k` pairwise disjoint finsets `P : Fin k → Finset V` of size `≥ N` in
any graph `G : SimpleGraph V` contain `q`-element subsets `U i ⊆ P i` that are pairwise complete or
anticomplete in `G`. -/
theorem exists_multipartite_biclique_or_empty (k q : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ {V : Type u} (G : SimpleGraph V) {P : Fin k → Finset V},
        (Pairwise fun i j ↦ Disjoint (P i) (P j)) → (∀ i, N ≤ (P i).card) →
          ∃ U : Fin k → Finset V,
            (∀ i, U i ⊆ P i ∧ (U i).card = q) ∧ (Pairwise fun i j ↦ Disjoint (U i) (U j)) ∧
              ∀ ⦃i j : Fin k⦄, i ≠ j →
                (∀ u ∈ U i, ∀ v ∈ U j, G.Adj u v) ∨ (∀ u ∈ U i, ∀ v ∈ U j, ¬ G.Adj u v) := by
  obtain ⟨N, hN, hMR⟩ := exists_isMultipartiteBicliqueRamsey k q
  exact ⟨N, hN, fun G _ hdisj hP ↦ hMR.exists_subset_disjoint G hdisj hP⟩

/-- Extremal multipartite biclique Ramsey number `MR(k, q)`, defined as the least `N : ℕ`
satisfying `SimpleGraph.IsMultipartiteBicliqueRamsey N k q`. -/
noncomputable def multipartiteBicliqueRamsey (k q : ℕ) : ℕ :=
  sInf {N : ℕ | IsMultipartiteBicliqueRamsey N k q}

/-- Definitional expansion of `SimpleGraph.multipartiteBicliqueRamsey`. -/
lemma multipartiteBicliqueRamsey_def (k q : ℕ) :
    multipartiteBicliqueRamsey k q = sInf {N : ℕ | IsMultipartiteBicliqueRamsey N k q} := rfl

/-- `SimpleGraph.multipartiteBicliqueRamsey k q` is the least element of
`{N : ℕ | IsMultipartiteBicliqueRamsey N k q}`. -/
theorem isLeast_multipartiteBicliqueRamsey (k q : ℕ) :
    IsLeast {N : ℕ | IsMultipartiteBicliqueRamsey N k q} (multipartiteBicliqueRamsey k q) := by
  obtain ⟨N, _, hN⟩ := exists_isMultipartiteBicliqueRamsey k q
  exact ⟨Nat.sInf_mem ⟨N, hN⟩, fun _ h ↦ Nat.sInf_le h⟩

/-- Threshold characterization of `SimpleGraph.multipartiteBicliqueRamsey`. -/
theorem multipartiteBicliqueRamsey_le_iff {k q N : ℕ} :
    multipartiteBicliqueRamsey k q ≤ N ↔ IsMultipartiteBicliqueRamsey N k q := by
  obtain ⟨hmem, hleast⟩ := isLeast_multipartiteBicliqueRamsey k q
  exact ⟨fun hle ↦ hmem.mono hle, fun h ↦ hleast h⟩

/-- Strict lower-bound characterization of `SimpleGraph.multipartiteBicliqueRamsey`. -/
theorem lt_multipartiteBicliqueRamsey_iff {k q N : ℕ} :
    N < multipartiteBicliqueRamsey k q ↔ ¬ IsMultipartiteBicliqueRamsey N k q := by
  rw [← not_le, multipartiteBicliqueRamsey_le_iff]

@[simp]
theorem multipartiteBicliqueRamsey_zero_right (k : ℕ) : multipartiteBicliqueRamsey k 0 = 0 := by
  rw [← Nat.le_zero, multipartiteBicliqueRamsey_le_iff]
  intro m G P _
  exact ⟨fun _ ↦ ∅, fun _ ↦ ⟨Finset.empty_subset _, rfl⟩,
    fun i j _ ↦ Or.inl fun u hu ↦ False.elim (Finset.notMem_empty u hu)⟩

@[simp]
theorem multipartiteBicliqueRamsey_zero_left (q : ℕ) : multipartiteBicliqueRamsey 0 q = 0 := by
  rw [← Nat.le_zero, multipartiteBicliqueRamsey_le_iff]
  intro m G P _
  exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

@[simp]
theorem multipartiteBicliqueRamsey_one_left (q : ℕ) : multipartiteBicliqueRamsey 1 q = q := by
  apply le_antisymm
  · rw [multipartiteBicliqueRamsey_le_iff]
    intro m G P hP
    obtain ⟨T, hTP, hTcard⟩ := Finset.exists_subset_card_eq (hP 0)
    refine ⟨fun _ ↦ T, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [Fin.eq_zero i]; exact ⟨hTP, hTcard⟩
    · exact absurd (Subsingleton.elim i j) hij
  · by_contra! hlt
    have hMR := multipartiteBicliqueRamsey_le_iff.mp (le_rfl : multipartiteBicliqueRamsey 1 q ≤ _)
    obtain ⟨U, hU, _⟩ := hMR (multipartiteBicliqueRamsey 1 q) ⊥ (fun _ ↦ Finset.univ)
      fun _ ↦ by rw [Finset.card_univ, Fintype.card_fin]
    have hcard := Finset.card_le_univ (U 0)
    rw [(hU 0).2, Fintype.card_fin] at hcard
    omega

theorem multipartiteBicliqueRamsey_two_one : multipartiteBicliqueRamsey 2 1 = 1 := by
  apply le_antisymm
  · rw [multipartiteBicliqueRamsey_le_iff]
    intro m G P hP
    have hne : ∀ i, (P i).Nonempty := fun i ↦ Finset.card_pos.mp (by have := hP i; omega)
    choose x hx using hne
    refine ⟨fun i ↦ {x i}, fun i ↦ ⟨Finset.singleton_subset_iff.mpr (hx i),
      Finset.card_singleton _⟩, fun i j _ ↦ ?_⟩
    by_cases hadj : G.Adj (x i) (x j)
    · exact Or.inl fun u hu v hv ↦ by
        rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]; exact hadj
    · exact Or.inr fun u hu v hv ↦ by
        rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]; exact hadj
  · by_contra! hlt
    have h0 : multipartiteBicliqueRamsey 2 1 ≤ 0 := by omega
    have hMR := multipartiteBicliqueRamsey_le_iff.mp h0
    obtain ⟨U, hU, _⟩ := hMR 0 ⊥ (fun _ ↦ ∅) (fun _ ↦ le_rfl)
    have hle := Finset.card_le_card (hU 0).1
    rw [(hU 0).2, Finset.card_empty] at hle
    omega

/-- Monotonicity lower bound: `q ≤ multipartiteBicliqueRamsey k q` whenever `1 ≤ k`. -/
theorem le_multipartiteBicliqueRamsey_of_one_le {k q : ℕ} (hk : 1 ≤ k) :
    q ≤ multipartiteBicliqueRamsey k q := by
  by_contra! hlt
  have hMR := multipartiteBicliqueRamsey_le_iff.mp (le_rfl : multipartiteBicliqueRamsey k q ≤ _)
  obtain ⟨U, hU, _⟩ := hMR (multipartiteBicliqueRamsey k q) ⊥ (fun _ ↦ Finset.univ)
    fun _ ↦ by rw [Finset.card_univ, Fintype.card_fin]
  have hcard := Finset.card_le_univ (U ⟨0, hk⟩)
  rw [(hU ⟨0, hk⟩).2, Fintype.card_fin] at hcard
  omega

/-- Strict lower bound `4 ≤ multipartiteBicliqueRamsey 2 2` witnessed by the `3`-edge matching
`(BipartiteGraph.matching 3).toSimpleGraph` on parts of size `3`. -/
theorem four_le_multipartiteBicliqueRamsey_two_two : 4 ≤ multipartiteBicliqueRamsey 2 2 := by
  suffices h : ¬ IsMultipartiteBicliqueRamsey 3 2 2 by
    have hlt := lt_multipartiteBicliqueRamsey_iff.mpr h
    omega
  intro hMR
  let G := (BipartiteGraph.matching 3).toSimpleGraph
  let P : Fin 2 → Finset (Fin 3 ⊕ Fin 3)
    | 0 => Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    | 1 => Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hP : ∀ i, 3 ≤ (P i).card := fun i ↦ by
    fin_cases i <;> simp [P]
  obtain ⟨U, hU, hU_adj⟩ := hMR.exists_subset G P hP
  let A : Finset (Fin 3) := Finset.univ.filter fun a ↦ Sum.inl a ∈ U 0
  let B : Finset (Fin 3) := Finset.univ.filter fun b ↦ Sum.inr b ∈ U 1
  have hA_map : A.map ⟨Sum.inl, Sum.inl_injective⟩ = U 0 := by
    ext x
    simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨_, ha, hx⟩ ↦ hx ▸ ha, fun hx ↦ ?_⟩
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp ((hU 0).1 hx)
    dsimp only [Function.Embedding.coeFn_mk] at ha
    exact ⟨a, ha ▸ hx, ha⟩
  have hB_map : B.map ⟨Sum.inr, Sum.inr_injective⟩ = U 1 := by
    ext x
    simp only [B, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨_, hb, hx⟩ ↦ hx ▸ hb, fun hx ↦ ?_⟩
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp ((hU 1).1 hx)
    dsimp only [Function.Embedding.coeFn_mk] at hb
    exact ⟨b, hb ▸ hx, hb⟩
  have hA_card : A.card = 2 := by
    rw [← Finset.card_map ⟨Sum.inl, Sum.inl_injective⟩, hA_map, (hU 0).2]
  have hB_card : B.card = 2 := by
    rw [← Finset.card_map ⟨Sum.inr, Sum.inr_injective⟩, hB_map, (hU 1).2]
  have hAB_inter : (A ∩ B).Nonempty := by
    rw [← Finset.card_pos]
    have hsum := Finset.card_inter_add_card_union A B
    have hunion : (A ∪ B).card ≤ 3 := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ (A ∪ B)
    rw [hA_card, hB_card] at hsum
    omega
  obtain ⟨x, hxAB⟩ := hAB_inter
  obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hxAB
  obtain ⟨y, hyB, hyx⟩ := Finset.exists_mem_ne (by rw [hB_card]; exact Nat.one_lt_two) x
  have hx0 : Sum.inl x ∈ U 0 := (Finset.mem_filter.mp hxA).2
  have hx1 : Sum.inr x ∈ U 1 := (Finset.mem_filter.mp hxB).2
  have hy1 : Sum.inr y ∈ U 1 := (Finset.mem_filter.mp hyB).2
  rcases hU_adj (by decide : (0 : Fin 2) ≠ 1) with hadj | hnadj
  · exact hyx.symm (hadj _ hx0 _ hy1)
  · exact hnadj _ hx0 _ hx1 rfl

/-- Nontrivial witness for `IsMultipartiteBicliqueRamsey` showing `MR(2, 1) = 1` and `MR(2, 2) ≥ 4`
while `IsMultipartiteBicliqueRamsey 3 2 2` fails on `(BipartiteGraph.matching 3).toSimpleGraph`. -/
theorem exists_nontrivial_multipartiteBicliqueRamsey_witness :
    Nontrivial (Fin 2) ∧ Nontrivial (Fin 3) ∧
      multipartiteBicliqueRamsey 2 1 = 1 ∧
      4 ≤ multipartiteBicliqueRamsey 2 2 ∧
      ¬ IsMultipartiteBicliqueRamsey 3 2 2 :=
  ⟨inferInstance, inferInstance, multipartiteBicliqueRamsey_two_one,
    four_le_multipartiteBicliqueRamsey_two_two,
    lt_multipartiteBicliqueRamsey_iff.mp
      (by have := four_le_multipartiteBicliqueRamsey_two_two; omega)⟩

end MultipartiteBicliqueRamsey

end SimpleGraph
