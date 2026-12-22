module

public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Star–Clique Ramsey Numbers, Excess-Edge Matching Dichotomy, and Cut-Peeling Bounds

Extremal and size-Ramsey foundations for star–clique pairs `(K_{1,k}, K_n)` directly on canonical
`Mathlib` (`SimpleGraph.starGraph`, `SimpleGraph.Subgraph.IsMatching`, `SimpleGraph.deleteEdges`)
and `PaperLib` (`SimpleGraph.IsEdgeRamsey₂`, `SimpleGraph.edgeRamseyNumber₂`) carriers:

- Exact star containment via vertex degrees and maximum degree, the `(K_{1,k}, K_n)` edge-Ramsey
  characterization, the exact star–clique Ramsey number `r(K_{1,k}, K_n) = k(n - 1) + 1`, and the
  host vertex-count lower bound.
- The Faudree–Sheehan excess-edge matching dichotomy (`#G.edgeFinset ≥ k.choose 2 + 1`, `2 ≤ k`)
  and its odd-`k` and small-order corollaries.
- `SimpleGraph.incidentEdgeFinset`, Pikhurko's cut-peeling lemma, induced Ramsey step-down from a
  low-degree complement, and Pikhurko's quadratic edge bound `k ^ 2 * (n - 1).choose 2 ≤ #E(G)`.
- The join graph `K_a + \overline{K}_b` (`SimpleGraph.completeJoinIndep`), its exact edge count,
  and the Erdős / Faudree–Sheehan upper Ramsey construction.

## Main declarations

- `SimpleGraph.support_starGraph_eq_univ`, `SimpleGraph.starGraph_isContained_iff_exists_le_degree`,
  `SimpleGraph.starGraph_isContained_iff_le_maxDegree`,
  `SimpleGraph.isEdgeRamsey₂_starGraph_top_iff`, `SimpleGraph.edgeRamseyNumber₂_starGraph_top`,
  `SimpleGraph.le_card_of_isEdgeRamsey₂_starGraph_top`
- `SimpleGraph.exists_isMatching_ncard_eq_card_edgeFinset_iff_forall_degree_le_one`,
  `SimpleGraph.two_mul_ncard_edgeSet_le_card_of_isMatching`,
  `SimpleGraph.exists_induce_minDegree_ge_one_or_exists_isMatching`,
  `SimpleGraph.exists_induce_minDegree_ge_one_of_odd`,
  `SimpleGraph.exists_induce_minDegree_ge_one_of_card_lt_two_mul_edgeFinset`
- `SimpleGraph.incidentEdgeFinset`, `SimpleGraph.exists_cutPeeling_subset`,
  `SimpleGraph.isEdgeRamsey₂_induce_of_compl_maxDegree_lt`,
  `SimpleGraph.mul_choose_two_le_card_edgeFinset_of_isEdgeRamsey₂_starGraph_top`
- `SimpleGraph.completeJoinIndep`, `SimpleGraph.card_edgeFinset_completeJoinIndep`,
  `SimpleGraph.isEdgeRamsey₂_completeJoinIndep_starGraph_top`,
  `SimpleGraph.isEdgeRamsey₂_completeJoinIndep_starGraph_three`
- `SimpleGraph.edgeRamseyNumber₂_starGraph_two_three`,
  `SimpleGraph.card_edgeFinset_completeJoinIndep_three_two`,
  `SimpleGraph.exists_nontrivial_completeJoinIndep_witness`
-/

@[expose] public section

namespace SimpleGraph

open Finset

/-! ### 1. Star Graph Containment and Exact Star–Clique Ramsey Number -/

section StarCliqueRamsey

/-- Every vertex of the `k`-leaf star `starGraph (0 : Fin (k + 1))` belongs to its support whenever
`1 ≤ k`. -/
theorem support_starGraph_eq_univ {k : ℕ} (hk : 1 ≤ k) :
    (starGraph (0 : Fin (k + 1))).support = Set.univ := by
  ext v
  simp only [Set.mem_univ, iff_true, mem_support]
  by_cases hv : v = 0
  · subst hv; exact ⟨⟨1, by omega⟩, starGraph_center_adj (by simp [Fin.ext_iff])⟩
  · exact ⟨0, starGraph_center_adj' (Ne.symm hv)⟩

/-- A finite simple graph `G` contains the `k`-leaf star `starGraph (0 : Fin (k + 1))` if and only
if some vertex of `G` has degree at least `k`. -/
theorem starGraph_isContained_iff_exists_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} :
    starGraph (0 : Fin (k + 1)) ⊑ G ↔ ∃ v : V, k ≤ G.degree v := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f 0, ?_⟩
    rw [← card_neighborFinset_eq_degree]
    let g : Fin k → G.neighborFinset (f 0) := fun i ↦
      ⟨f i.succ, (G.mem_neighborFinset _ _).mpr
        (f.toHom.map_adj (starGraph_center_adj (Fin.succ_ne_zero i).symm))⟩
    have hg : Function.Injective g := fun i j hij ↦
      Fin.succ_injective k (f.injective (congrArg Subtype.val hij))
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective g hg
  · rintro ⟨v, hv⟩
    rw [← card_neighborFinset_eq_degree] at hv
    obtain ⟨e⟩ : Nonempty (Fin k ↪ G.neighborFinset v) :=
      Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin, Fintype.card_coe])
    let f : Fin (k + 1) → V := Fin.cases v (fun i ↦ (e i).val)
    have hf_adj : ∀ {x y : Fin (k + 1)},
        (starGraph (0 : Fin (k + 1))).Adj x y → G.Adj (f x) (f y) := by
      intro x y hxy
      rw [starGraph_adj] at hxy
      rcases hxy.2 with rfl | rfl
      · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hxy.1.symm
        exact (G.mem_neighborFinset v _).mp (e i).property
      · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hxy.1
        exact ((G.mem_neighborFinset v _).mp (e i).property).symm
    have hf_inj : Function.Injective f := by
      intro x y hxy
      by_cases hx : x = 0
      · subst hx
        by_cases hy : y = 0
        · exact hy.symm
        · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hy
          have hve : v = (e j).val := hxy
          have hadj := (G.mem_neighborFinset v _).mp (e j).property
          rw [← hve] at hadj
          exact False.elim (G.loopless.irrefl v hadj)
      · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hx
        by_cases hy : y = 0
        · subst hy
          have hve : v = (e i).val := hxy.symm
          have hadj := (G.mem_neighborFinset v _).mp (e i).property
          rw [← hve] at hadj
          exact False.elim (G.loopless.irrefl v hadj)
        · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hy
          exact congrArg Fin.succ (e.injective (Subtype.ext hxy))
    exact ⟨⟨⟨f, hf_adj⟩, hf_inj⟩⟩

/-- On a nonempty finite vertex type, `G` contains `starGraph (0 : Fin (k + 1))` if and only if
`k ≤ G.maxDegree`. -/
theorem starGraph_isContained_iff_le_maxDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} :
    starGraph (0 : Fin (k + 1)) ⊑ G ↔ k ≤ G.maxDegree := by
  rw [starGraph_isContained_iff_exists_le_degree]
  refine ⟨fun ⟨v, hv⟩ ↦ hv.trans (G.degree_le_maxDegree v), fun hk ↦ ?_⟩
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  exact ⟨v, hv ▸ hk⟩

private lemma ncard_neighborSet_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : (G.neighborSet v).ncard = G.degree v := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_def, Set.ncard_eq_toFinset_card']

/-- Characterization of the two-color edge-Ramsey property for `(K_{1,k}, K_n)` in terms of
subgraphs `R ≤ G` of maximum degree strictly less than `k` forcing an `n`-clique in `G \ R`. -/
theorem isEdgeRamsey₂_starGraph_top_iff {V : Type*} [Finite V] {G : SimpleGraph V} {k n : ℕ} :
    G.IsEdgeRamsey₂ (starGraph (0 : Fin (k + 1))) (⊤ : SimpleGraph (Fin n)) ↔
      ∀ R : SimpleGraph V, R ≤ G → (∀ v : V, (R.neighborSet v).ncard < k) →
        ∃ C : Finset V, (G \ R).IsNClique n C := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [isEdgeRamsey₂_iff]
  constructor
  · intro h R hRG hdeg
    let C : G.EdgeLabeling (Fin 2) := fun e ↦ if e.val ∈ R.edgeSet then 0 else 1
    have hC0 : C.labelGraph 0 = R := by
      ext u v
      rw [EdgeLabeling.labelGraph_adj]
      simp only [C, mem_edgeSet, ite_eq_left_iff, one_ne_zero, imp_false, Decidable.not_not]
      exact ⟨fun ⟨_, hR⟩ ↦ hR, fun hR ↦ ⟨hRG hR, hR⟩⟩
    have hC1 : C.labelGraph 1 = G \ R := by
      ext u v
      rw [EdgeLabeling.labelGraph_adj, sdiff_adj]
      simp only [C, mem_edgeSet, ite_eq_right_iff, zero_ne_one, imp_false]
      exact exists_prop
    rcases h C with hstar | hclique
    · rw [hC0, starGraph_isContained_iff_exists_le_degree] at hstar
      obtain ⟨v, hv⟩ := hstar
      exact False.elim ((Nat.not_lt_of_ge hv) (ncard_neighborSet_eq_degree R v ▸ hdeg v))
    · rw [hC1, ← not_cliqueFree_iff_top_isContained] at hclique
      simpa only [CliqueFree, not_forall, not_not] using hclique
  · intro h C
    by_cases hstar : starGraph (0 : Fin (k + 1)) ⊑ C.labelGraph 0
    · exact Or.inl hstar
    · right
      have hdeg : ∀ v : V, ((C.labelGraph 0).neighborSet v).ncard < k := fun v ↦ by
        rw [starGraph_isContained_iff_exists_le_degree] at hstar
        push Not at hstar
        exact (ncard_neighborSet_eq_degree (C.labelGraph 0) v).symm ▸ hstar v
      obtain ⟨A, hA⟩ := h (C.labelGraph 0) C.labelGraph_le hdeg
      have hC1 : C.labelGraph 1 = G \ C.labelGraph 0 := by
        ext u v
        rw [EdgeLabeling.labelGraph_adj, sdiff_adj, EdgeLabeling.labelGraph_adj]
        refine ⟨fun ⟨hadj, h1⟩ ↦ ⟨hadj, fun ⟨_, h0⟩ ↦ one_ne_zero (h1.symm.trans h0)⟩,
          fun ⟨hadj, h0⟩ ↦ ⟨hadj, ?_⟩⟩
        have hne0 : C ⟨s(u, v), hadj⟩ ≠ 0 := fun heq ↦ h0 ⟨hadj, heq⟩
        omega
      rw [hC1, ← not_cliqueFree_iff_top_isContained]
      exact hA.not_cliqueFree

private lemma exists_isNClique_compl_of_forall_degree_lt {k : ℕ} :
    ∀ {m : ℕ} {V : Type*} [Fintype V] {R : SimpleGraph V} [DecidableRel R.Adj],
      (∀ v : V, R.degree v < k) → k * m + 1 ≤ Fintype.card V →
      ∃ C : Finset V, Rᶜ.IsNClique (m + 1) C
  | 0, V, _, _, _, _, hcard => by
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    exact ⟨{Classical.arbitrary V}, by simp⟩
  | m + 1, V, _, R, _, hdeg, hcard => by
    classical
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let v₀ : V := Classical.arbitrary V
    let S : Finset V := Finset.univ \ insert v₀ (R.neighborFinset v₀)
    have hcard_ins : #(insert v₀ (R.neighborFinset v₀)) ≤ k := by
      rw [card_insert_of_notMem (R.notMem_neighborFinset_self v₀), card_neighborFinset_eq_degree]
      exact hdeg v₀
    have hcard_S : k * m + 1 ≤ #S := by
      have hsub := card_sdiff_add_card_eq_card (subset_univ (insert v₀ (R.neighborFinset v₀)))
      rw [card_univ] at hsub
      have hmul : k * (m + 1) = k * m + k := Nat.mul_succ k m
      change k * m + 1 ≤ #(Finset.univ \ insert v₀ (R.neighborFinset v₀))
      omega
    have hdeg_ind : ∀ u : (S : Set V), (R.induce (S : Set V)).degree u < k := fun u ↦ by
      have hle : (R.induce (S : Set V)).degree u ≤ R.degree u.val := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        refine card_le_card_of_injOn Subtype.val (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        exact (R.mem_neighborFinset _ _).mpr (((R.induce _).mem_neighborFinset u w).mp hw)
      exact lt_of_le_of_lt hle (hdeg u.val)
    obtain ⟨C', hC'⟩ := exists_isNClique_compl_of_forall_degree_lt (k := k) (m := m)
      (R := R.induce (S : Set V)) hdeg_ind (by simpa using hcard_S)
    have hcompl : (R.induce (S : Set V))ᶜ = Rᶜ.induce (S : Set V) := by
      ext x y
      simp only [compl_adj, comap_adj, Function.Embedding.coe_subtype, ne_eq, Subtype.ext_iff]
    rw [hcompl, isNClique_induce_iff] at hC'
    refine ⟨insert v₀ (C'.map (.subtype _)), hC'.insert fun u hu ↦ ?_⟩
    obtain ⟨⟨u, huS⟩, -, rfl⟩ := Finset.mem_map.mp hu
    have hnot : u ∉ insert v₀ (R.neighborFinset v₀) := (Finset.mem_sdiff.mp huS).2
    rw [Finset.mem_insert, R.mem_neighborFinset, not_or] at hnot
    exact (R.compl_adj v₀ u).mpr ⟨Ne.symm hnot.1, hnot.2⟩

/-- Exact star–clique Ramsey number: for any `k : ℕ` and `1 ≤ n`,
`edgeRamseyNumber₂ (starGraph (0 : Fin (k + 1))) (⊤ : SimpleGraph (Fin n)) = k * (n - 1) + 1`. -/
theorem edgeRamseyNumber₂_starGraph_top (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    edgeRamseyNumber₂ (starGraph (0 : Fin (k + 1))) (⊤ : SimpleGraph (Fin n)) =
      k * (n - 1) + 1 := by
  classical
  apply le_antisymm
  · rw [edgeRamseyNumber₂_le_iff, isEdgeRamsey₂_starGraph_top_iff]
    intro R _ hdeg
    have hdeg' : ∀ v : Fin (k * (n - 1) + 1), R.degree v < k :=
      fun v ↦ ncard_neighborSet_eq_degree R v ▸ hdeg v
    obtain ⟨C, hC⟩ := exists_isNClique_compl_of_forall_degree_lt (k := k) (m := n - 1) hdeg'
      (by simp only [Fintype.card_fin, le_rfl])
    have htop : (⊤ : SimpleGraph (Fin (k * (n - 1) + 1))) \ R = Rᶜ := by
      ext u v; simp only [sdiff_adj, top_adj, compl_adj]
    rw [Nat.sub_add_cancel hn] at hC
    exact ⟨C, htop.symm ▸ hC⟩
  · by_contra! hlt
    have hle : edgeRamseyNumber₂ (starGraph (0 : Fin (k + 1))) (⊤ : SimpleGraph (Fin n)) ≤
        k * (n - 1) := Nat.lt_succ_iff.mp hlt
    rw [edgeRamseyNumber₂_le_iff, isEdgeRamsey₂_starGraph_top_iff] at hle
    let N := k * (n - 1)
    let R : SimpleGraph (Fin N) :=
      { Adj := fun u v ↦ u ≠ v ∧ u.val / k = v.val / k
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    have hdeg : ∀ v : Fin N, (R.neighborSet v).ncard < k := by
      intro v
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact Fin.elim0 (Fin.cast (by simp [N]) v)
      · rw [ncard_neighborSet_eq_degree, ← card_neighborFinset_eq_degree]
        let S : Finset (Fin N) := insert v (R.neighborFinset v)
        have hlt_ins : #S ≤ k := by
          let f : Fin N → Fin k := fun u ↦ ⟨u.val % k, Nat.mod_lt _ hk⟩
          have hinj : Set.InjOn f (S : Set (Fin N)) := by
            intro x hx y hy hxy
            have hdiv : ∀ u ∈ S, u.val / k = v.val / k := fun u hu ↦ by
              rcases Finset.mem_insert.mp hu with rfl | hu'
              · rfl
              · exact ((R.mem_neighborFinset v u).mp hu').2.symm
            have hmod : x.val % k = y.val % k := congrArg Fin.val hxy
            have hxe := Nat.div_add_mod x.val k
            have hye := Nat.div_add_mod y.val k
            rw [hdiv x (Finset.mem_coe.mp hx), ← hdiv y (Finset.mem_coe.mp hy), hmod] at hxe
            exact Fin.ext (hxe.symm.trans hye)
          simpa only [Finset.card_univ, Fintype.card_fin] using
            Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj
        rw [show #S = #(R.neighborFinset v) + 1 from
          Finset.card_insert_of_notMem (R.notMem_neighborFinset_self v)] at hlt_ins
        omega
    obtain ⟨C, hC⟩ := hle R le_top hdeg
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : IsEmpty (Fin (0 * (n - 1))) := ⟨fun x ↦ Fin.elim0 (Fin.cast (by simp) x)⟩
      have : #C = 0 := by rw [Finset.eq_empty_of_isEmpty C, Finset.card_empty]
      have := hC.card_eq; omega
    · let g : Fin N → Fin (n - 1) := fun u ↦
        ⟨u.val / k, Nat.div_lt_of_lt_mul (show u.val < k * (n - 1) from u.isLt)⟩
      have hinj : Set.InjOn g (C : Set (Fin N)) := fun x hx y hy hxy ↦ by
        by_contra hne
        exact ((sdiff_adj ..).mp (hC.isClique hx hy hne)).2 ⟨hne, congrArg Fin.val hxy⟩
      have hcard_le := Finset.card_le_card_of_injOn g (fun _ _ ↦ Finset.mem_univ _) hinj
      rw [Finset.card_univ, Fintype.card_fin, hC.card_eq] at hcard_le
      omega

/-- Every finite graph `G` satisfying `G.IsEdgeRamsey₂ (starGraph (0 : Fin (k + 1))) K_n`
(`1 ≤ n`) has at least `k * (n - 1) + 1` vertices. -/
theorem le_card_of_isEdgeRamsey₂_starGraph_top {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k n : ℕ} (hn : 1 ≤ n)
    (hR : G.IsEdgeRamsey₂ (starGraph (0 : Fin (k + 1))) (⊤ : SimpleGraph (Fin n))) :
    k * (n - 1) + 1 ≤ Fintype.card V := by
  have htop := (isContained_top_iff.mpr ⟨(Fintype.equivFin V).toEmbedding⟩).isEdgeRamsey₂ hR
  rwa [← edgeRamseyNumber₂_le_iff, edgeRamseyNumber₂_starGraph_top k hn] at htop

end StarCliqueRamsey

/-! ### 2. Faudree–Sheehan Excess-Edge Matching Dichotomy -/

section MatchingDichotomy

/-- A finite simple graph `G` has a matching covering all of its edges if and only if every vertex
of `G` has degree at most `1`. -/
theorem exists_isMatching_ncard_eq_card_edgeFinset_iff_forall_degree_le_one {V : Type*}
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = #G.edgeFinset) ↔
      ∀ v : V, G.degree v ≤ 1 := by
  classical
  constructor
  · rintro ⟨M, hM, hcard⟩ v
    have hGcard : G.edgeSet.ncard = #G.edgeFinset := by
      rw [edgeFinset, Set.ncard_eq_toFinset_card']
    have heq : M.edgeSet = G.edgeSet :=
      Set.eq_of_subset_of_ncard_le M.edgeSet_subset (by omega) (Set.toFinite G.edgeSet)
    by_cases hdeg : G.degree v = 0
    · omega
    · obtain ⟨w, hw⟩ := Finset.card_pos.mp
        (by rw [card_neighborFinset_eq_degree]; omega : 0 < #(G.neighborFinset v))
      have hMw : M.Adj v w :=
        M.mem_edgeSet.mp (heq ▸ G.mem_edgeSet.mpr ((G.mem_neighborFinset v w).mp hw))
      obtain ⟨u, hu, hu_uniq⟩ := hM (M.edge_vert hMw)
      have huniq : ∃! x, G.Adj v x :=
        ⟨u, M.adj_sub hu, fun x hx ↦ hu_uniq x (M.mem_edgeSet.mp (heq ▸ G.mem_edgeSet.mpr hx))⟩
      exact le_of_eq (G.degree_eq_one_iff_existsUnique_adj.mpr huniq)
  · intro hdeg
    let M : G.Subgraph :=
      { verts := G.support, Adj := G.Adj, adj_sub := fun h ↦ h, edge_vert := fun h ↦ ⟨_, h⟩,
        symm := G.symm }
    refine ⟨M, ?_, ?_⟩
    · intro v ⟨w, hw⟩
      have hpos : 0 < G.degree v := by
        rw [← card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hw⟩
      exact G.degree_eq_one_iff_existsUnique_adj.mp (le_antisymm (hdeg v) hpos)
    · have heq : M.edgeSet = G.edgeSet := by
        ext e; induction e using Sym2.ind with | _ _ _ => rfl
      rw [heq, edgeFinset, Set.ncard_eq_toFinset_card']

/-- Twice the number of edges in any matching `M : G.Subgraph` is at most the number of vertices of
the finite host graph `G`. -/
theorem two_mul_ncard_edgeSet_le_card_of_isMatching {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) : 2 * M.edgeSet.ncard ≤ Fintype.card V := by
  classical
  have hdeg : ∀ v : V, M.spanningCoe.degree v ≤ 1 := fun v ↦ by
    by_cases hv : v ∈ M.verts
    · obtain ⟨w, hw, huniq⟩ := hM hv
      exact le_of_eq (M.spanningCoe.degree_eq_one_iff_existsUnique_adj.mpr ⟨w, hw, huniq⟩)
    · have h0 : M.spanningCoe.degree v = 0 := by
        rw [degree_eq_zero]; intro w hvw; exact hv (M.edge_vert hvw)
      omega
  have hedge : M.edgeSet.ncard = #M.spanningCoe.edgeFinset := by
    rw [edgeFinset, Set.ncard_eq_toFinset_card']
    congr 1; ext e; induction e using Sym2.ind with | _ _ _ =>
    simp only [Set.mem_toFinset, Subgraph.mem_edgeSet, mem_edgeSet, Subgraph.spanningCoe_adj]
  rw [hedge, ← M.spanningCoe.sum_degrees_eq_twice_card_edges]
  calc
    ∑ v : V, M.spanningCoe.degree v ≤ ∑ _ : V, 1 := Finset.sum_le_sum fun v _ ↦ hdeg v
    _ = Fintype.card V := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

private lemma one_le_minDegree_induce_iff {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset V} (hA : A.Nonempty) :
    1 ≤ (G.induce (A : Set V)).minDegree ↔ ∀ u ∈ A, ∃ w ∈ A, G.Adj u w := by
  have : Nonempty (A : Set V) := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  constructor
  · intro hmin u hu
    have hdeg := hmin.trans ((G.induce (A : Set V)).minDegree_le_degree ⟨u, hu⟩)
    rw [← card_neighborFinset_eq_degree] at hdeg
    obtain ⟨⟨w, hw⟩, hwu⟩ := Finset.card_pos.mp hdeg
    exact ⟨w, hw, ((G.induce (A : Set V)).mem_neighborFinset ⟨u, hu⟩ ⟨w, hw⟩).mp hwu⟩
  · intro hall
    refine (G.induce (A : Set V)).le_minDegree_of_forall_le_degree 1 fun ⟨u, hu⟩ ↦ ?_
    obtain ⟨w, hw, huw⟩ := hall u hu
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨⟨w, hw⟩,
      ((G.induce (A : Set V)).mem_neighborFinset ⟨u, hu⟩ ⟨w, hw⟩).mpr huw⟩

private lemma no_isolated_union {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (hA : ∀ u ∈ A, ∃ w ∈ A, G.Adj u w) (hB : ∀ u ∈ B, ∃ w ∈ B, G.Adj u w) :
    ∀ u ∈ A ∪ B, ∃ w ∈ A ∪ B, G.Adj u w := fun u hu ↦ by
  rcases Finset.mem_union.mp hu with huA | huB
  · obtain ⟨w, hw, h⟩ := hA u huA; exact ⟨w, Finset.mem_union_left B hw, h⟩
  · obtain ⟨w, hw, h⟩ := hB u huB; exact ⟨w, Finset.mem_union_right A hw, h⟩

private lemma card_and_no_isolated_pair {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (hab : G.Adj a b) :
    #({a, b} : Finset V) = 2 ∧ ∀ u ∈ ({a, b} : Finset V), ∃ w ∈ ({a, b} : Finset V), G.Adj u w := by
  refine ⟨Finset.card_pair hab.ne, fun u hu ↦ ?_⟩
  rcases Finset.mem_insert.mp hu with rfl | hu'
  · exact ⟨b, by simp, hab⟩
  · rw [Finset.mem_singleton.mp hu']; exact ⟨a, by simp, hab.symm⟩

private lemma card_and_no_isolated_triple {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : a ≠ c) :
    #({a, b, c} : Finset V) = 3 ∧
      ∀ u ∈ ({a, b, c} : Finset V), ∃ w ∈ ({a, b, c} : Finset V), G.Adj u w := by
  refine ⟨by rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac]), Finset.card_pair hbc.ne],
    fun u hu ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  exacts [⟨b, by simp, hab⟩, ⟨a, by simp, hab.symm⟩, ⟨b, by simp, hbc.symm⟩]

private lemma no_isolated_map_subtype {V : Type*} {G : SimpleGraph V} {s : Set V}
    {A : Finset s} (hA : ∀ u ∈ A, ∃ w ∈ A, (G.induce s).Adj u w) :
    ∀ u ∈ A.map (.subtype _), ∃ w ∈ A.map (.subtype _), G.Adj u w := by
  intro u hu
  obtain ⟨x, hxA, rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨y, hyA, hxy⟩ := hA x hxA
  exact ⟨y.val, Finset.mem_map.mpr ⟨y, hyA, rfl⟩, hxy⟩

private lemma notMem_of_delete_unique_edge {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ 1) {u w : V} {A : Finset V}
    (hA : ∀ x ∈ A, ∃ y ∈ A, (G.deleteEdges {s(u, w)}).Adj x y)
    {a b : V} (hab : G.Adj a b) (hpair : s(a, b) = s(u, w)) : a ∉ A := by
  classical
  intro haA
  obtain ⟨x, _, hax⟩ := hA a haA
  rw [deleteEdges_adj, Set.mem_singleton_iff] at hax
  have h1 : G.degree a = 1 := le_antisymm (hdeg a)
    (Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset a b).mpr hab⟩)
  obtain ⟨_, _, huniq⟩ := G.degree_eq_one_iff_existsUnique_adj.mp h1
  exact hax.2 (((huniq x hax.1).trans (huniq b hab).symm) ▸ hpair)

private lemma two_mul_choose_two_ge {t : ℕ} (ht : 1 ≤ t) : t + 1 ≤ (2 * t).choose 2 + 1 := by
  rw [Nat.choose_two_right, mul_assoc, Nat.mul_div_right _ (by decide : 0 < 2)]
  have := Nat.le_mul_of_pos_right t (by omega : 0 < 2 * t - 1); omega

private lemma odd_choose_two_ge {t : ℕ} : t ≤ (2 * t + 1).choose 2 := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel,
    show (2 * t + 1) * (2 * t) = 2 * ((2 * t + 1) * t) by
      rw [← mul_assoc, mul_comm (2 * t + 1) 2, mul_assoc],
    Nat.mul_div_right _ (by decide : 0 < 2)]
  exact Nat.le_mul_of_pos_left t (by omega)

private lemma exists_subset_no_isolated_of_forall_degree_le_one :
    ∀ {r : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj],
      (∀ v : V, G.degree v ≤ 1) → r ≤ #G.edgeFinset →
      ∃ A : Finset V, #A = 2 * r ∧ ∀ u ∈ A, ∃ w ∈ A, G.Adj u w
  | 0, _, _, _, _, _, _ => ⟨∅, by simp, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | r + 1, V, _, G, _, hdeg, hr => by
    classical
    obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (Nat.succ_pos r) hr)
    induction e using Sym2.ind with | _ u w =>
    have huw : G.Adj u w := G.mem_edgeFinset.mp he
    let G₁ : SimpleGraph V := G.deleteEdges {s(u, w)}
    have hdeg₁ : ∀ v : V, G₁.degree v ≤ 1 := fun v ↦
      (degree_le_of_le (G := G₁) (H := G) (G.deleteEdges_le _)).trans (hdeg v)
    have hedge₁ : r ≤ #G₁.edgeFinset := by
      have hfin : G₁.edgeFinset = G.edgeFinset \ {s(u, w)} := by
        ext e'
        simp only [G₁, mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff,
          Finset.mem_sdiff, Finset.mem_singleton]
      rw [hfin, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr he),
        Finset.card_singleton]
      omega
    obtain ⟨A', hA'card, hA'iso⟩ :=
      exists_subset_no_isolated_of_forall_degree_le_one (r := r) (G := G₁) hdeg₁ hedge₁
    have hdisj : Disjoint ({u, w} : Finset V) A' := by
      simp [notMem_of_delete_unique_edge hdeg hA'iso huw rfl,
        notMem_of_delete_unique_edge hdeg hA'iso huw.symm Sym2.eq_swap]
    obtain ⟨hp_card, hp_iso⟩ := card_and_no_isolated_pair huw
    refine ⟨({u, w} : Finset V) ∪ A',
      by rw [Finset.card_union_of_disjoint hdisj, hp_card, hA'card]; omega,
      no_isolated_union hp_iso fun x hx ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := hA'iso x hx
    exact ⟨y, hy, G.deleteEdges_le _ hxy⟩

private lemma exists_erase_no_isolated_or_regular_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Y : Finset V}
    (hY : ∀ u ∈ Y, ∃ w ∈ Y, G.Adj u w) :
    (∃ y ∈ Y, ∀ z ∈ Y.erase y, ∃ w ∈ Y.erase y, G.Adj z w) ∨
      ∀ u ∈ Y, #(G.neighborFinset u ∩ Y) = 1 := by
  by_cases hreg : ∀ u ∈ Y, #(G.neighborFinset u ∩ Y) = 1
  · exact Or.inr hreg
  · left
    push Not at hreg
    obtain ⟨u₀, hu₀Y, hu₀ne⟩ := hreg
    have hpos : ∀ u ∈ Y, 1 ≤ #(G.neighborFinset u ∩ Y) := fun u hu ↦ by
      obtain ⟨w, hwY, huw⟩ := hY u hu
      exact Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr huw, hwY⟩⟩
    have hu₀ge : 2 ≤ #(G.neighborFinset u₀ ∩ Y) := by have := hpos u₀ hu₀Y; omega
    by_cases hleaf : ∃ y ∈ Y, #(G.neighborFinset y ∩ Y) = 1 ∧
        ∃ c ∈ Y, G.Adj y c ∧ 2 ≤ #(G.neighborFinset c ∩ Y)
    · obtain ⟨y, hyY, hy1, c, hcY, hyc, hc2⟩ := hleaf
      refine ⟨y, hyY, fun z hz ↦ ?_⟩
      obtain ⟨_, hzY⟩ := Finset.mem_erase.mp hz
      by_cases hzc : z = c
      · subst hzc
        obtain ⟨w, hw, hwy⟩ := Finset.exists_mem_ne (by omega : 1 < #(G.neighborFinset z ∩ Y)) y
        obtain ⟨hzw, hwY⟩ := Finset.mem_inter.mp hw
        exact ⟨w, Finset.mem_erase.mpr ⟨hwy, hwY⟩, (G.mem_neighborFinset z w).mp hzw⟩
      · obtain ⟨w, hwY, hzw⟩ := hY z hzY
        refine ⟨w, Finset.mem_erase.mpr ⟨fun hwy ↦ ?_, hwY⟩, hzw⟩
        subst hwy
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hy1
        have hc_mem := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w c).mpr hyc, hcY⟩
        have hz_mem := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w z).mpr hzw.symm, hzY⟩
        rw [ha, Finset.mem_singleton] at hc_mem hz_mem
        exact hzc (hz_mem.trans hc_mem.symm)
    · push Not at hleaf
      refine ⟨u₀, hu₀Y, fun z hz ↦ ?_⟩
      obtain ⟨_, hzY⟩ := Finset.mem_erase.mp hz
      by_cases hadj : G.Adj z u₀
      · have hz2 : 2 ≤ #(G.neighborFinset z ∩ Y) := by
          have hz1 := hpos z hzY
          by_contra hlt
          exact absurd hu₀ge (Nat.not_le_of_gt (hleaf z hzY (by omega) u₀ hu₀Y hadj))
        obtain ⟨w, hw, hwu₀⟩ := Finset.exists_mem_ne (by omega : 1 < #(G.neighborFinset z ∩ Y)) u₀
        obtain ⟨hzw, hwY⟩ := Finset.mem_inter.mp hw
        exact ⟨w, Finset.mem_erase.mpr ⟨hwu₀, hwY⟩, (G.mem_neighborFinset z w).mp hzw⟩
      · obtain ⟨w, hwY, hzw⟩ := hY z hzY
        exact ⟨w, Finset.mem_erase.mpr ⟨fun h ↦ hadj (h ▸ hzw), hwY⟩, hzw⟩

private lemma exists_step_from_induce_Y {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {v : V} {Y : Finset V}
    (hv2 : 2 ≤ G.degree v) (hvY : v ∉ Y) (hYcard : #Y = k + 3)
    (hYiso : ∀ u ∈ Y, ∃ w ∈ Y, G.Adj u w) :
    ∃ A : Finset V, #A = k + 4 ∧ ∀ u ∈ A, ∃ w ∈ A, G.Adj u w := by
  classical
  by_cases hvn : ∃ u ∈ Y, G.Adj v u
  · obtain ⟨u, huY, hvu⟩ := hvn
    refine ⟨insert v Y, by rw [Finset.card_insert_of_notMem hvY, hYcard], fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxY
    · exact ⟨u, Finset.mem_insert_of_mem huY, hvu⟩
    · obtain ⟨w, hwY, hxw⟩ := hYiso x hxY
      exact ⟨w, Finset.mem_insert_of_mem hwY, hxw⟩
  · push Not at hvn
    have hdisj : Disjoint (G.neighborFinset v) Y :=
      Finset.disjoint_left.mpr fun x hxv hxY ↦ hvn x hxY ((G.mem_neighborFinset v x).mp hxv)
    rcases exists_erase_no_isolated_or_regular_one hYiso with ⟨y, hyY, hy_iso⟩ | hreg
    · obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp
        (by rw [card_neighborFinset_eq_degree]; omega : 0 < #(G.neighborFinset v))
      have hvx₁ : G.Adj v x₁ := (G.mem_neighborFinset v x₁).mp hx₁
      have hpair_disj : Disjoint ({v, x₁} : Finset V) (Y.erase y) :=
        Finset.disjoint_left.mpr fun x hx hxY ↦ by
          have hxY' := Finset.mem_of_mem_erase hxY
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hvY hxY'
          · exact Finset.disjoint_left.mp hdisj hx₁ (Finset.mem_singleton.mp hx' ▸ hxY')
      obtain ⟨hp_card, hp_iso⟩ := card_and_no_isolated_pair hvx₁
      exact ⟨({v, x₁} : Finset V) ∪ Y.erase y,
        by rw [Finset.card_union_of_disjoint hpair_disj, hp_card,
          Finset.card_erase_of_mem hyY, hYcard]; omega,
        no_isolated_union hp_iso hy_iso⟩
    · obtain ⟨a, haY⟩ := Finset.card_pos.mp (by omega : 0 < #Y)
      obtain ⟨b, hbY, hab⟩ := hYiso a haY
      let Y' := (Y.erase a).erase b
      have hY'card : #Y' = k + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.ne.symm, hbY⟩),
          Finset.card_erase_of_mem haY, hYcard]; omega
      have hY'iso : ∀ z ∈ Y', ∃ w ∈ Y', G.Adj z w := fun z hz ↦ by
        have hzY := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
        have hzb : z ≠ b := (Finset.mem_erase.mp hz).1
        have hza : z ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
        obtain ⟨w, hwY, hzw⟩ := hYiso z hzY
        have huniq_eq : ∀ p ∈ Y, ∀ q ∈ Y, G.Adj p q → G.Adj p z → z = q :=
          fun p hp q hq hpq hpz ↦ by
            obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (hreg p hp)
            have h1 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p q).mpr hpq, hq⟩
            have h2 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p z).mpr hpz, hzY⟩
            rw [hc, Finset.mem_singleton] at h1 h2; exact h2.trans h1.symm
        exact ⟨w, Finset.mem_erase.mpr
          ⟨fun hwb ↦ hza (huniq_eq b hbY a haY hab.symm (hwb ▸ hzw.symm)),
            Finset.mem_erase.mpr
              ⟨fun hwa ↦ hzb (huniq_eq a haY b hbY hab (hwa ▸ hzw.symm)), hwY⟩⟩, hzw⟩
      rw [← card_neighborFinset_eq_degree] at hv2
      obtain ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < #(G.neighborFinset v))
      have hvx₁ : G.Adj v x₁ := (G.mem_neighborFinset v x₁).mp hx₁
      have hvx₂ : G.Adj v x₂ := (G.mem_neighborFinset v x₂).mp hx₂
      have htri_disj : Disjoint ({x₁, v, x₂} : Finset V) Y' :=
        Finset.disjoint_left.mpr fun x hx hxY' ↦ by
          have hxY := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxY')
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          exacts [Finset.disjoint_left.mp hdisj hx₁ hxY, hvY hxY,
            Finset.disjoint_left.mp hdisj hx₂ hxY]
      obtain ⟨ht_card, ht_iso⟩ := card_and_no_isolated_triple hvx₁.symm hvx₂ hx₁₂
      exact ⟨({x₁, v, x₂} : Finset V) ∪ Y',
        by rw [Finset.card_union_of_disjoint htri_disj, ht_card, hY'card]; omega,
        no_isolated_union ht_iso hY'iso⟩

private lemma exists_step_from_matching_G' {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {v : V}
    (hv2 : 2 ≤ G.degree v)
    (hedge' : (k + 2).choose 2 + 1 ≤ #(G.induce ({v}ᶜ : Set V)).edgeFinset)
    (hG'deg : ∀ u : ({v}ᶜ : Set V), (G.induce ({v}ᶜ : Set V)).degree u ≤ 1) :
    ∃ A : Finset V, #A = k + 4 ∧ ∀ u ∈ A, ∃ w ∈ A, G.Adj u w := by
  let G' := G.induce ({v}ᶜ : Set V)
  change (k + 2).choose 2 + 1 ≤ #G'.edgeFinset at hedge'
  rcases Nat.even_or_odd (k + 2) with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hr : t + 1 ≤ #G'.edgeFinset := by
      have h2t : k + 2 = 2 * t := by omega
      rw [h2t] at hedge'
      exact (two_mul_choose_two_ge (by omega)).trans hedge'
    obtain ⟨A', hA'card, hA'iso⟩ :=
      exists_subset_no_isolated_of_forall_degree_le_one (r := t + 1) (G := G') hG'deg hr
    exact ⟨A'.map (.subtype _), by rw [Finset.card_map, hA'card]; omega,
      no_isolated_map_subtype hA'iso⟩
  · by_cases hconn : ∃ (x : ({v}ᶜ : Set V)), G.Adj v x.val ∧ ∃ (y : ({v}ᶜ : Set V)), G'.Adj x y
    · obtain ⟨x', hvx, y', hxy⟩ := hconn
      let G'' : SimpleGraph ({v}ᶜ : Set V) := G'.deleteEdges {s(x', y')}
      have hdeg'' : ∀ u, G''.degree u ≤ 1 := fun u ↦
        (degree_le_of_le (G := G'') (H := G') (G'.deleteEdges_le _)).trans (hG'deg u)
      have hedge'' : t ≤ #G''.edgeFinset := by
        have hfin : G''.edgeFinset = G'.edgeFinset \ {s(x', y')} := by
          ext e'
          simp only [G'', mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff,
            Set.mem_singleton_iff, Finset.mem_sdiff, Finset.mem_singleton]
        rw [hfin, Finset.card_sdiff_of_subset
          (Finset.singleton_subset_iff.mpr (G'.mem_edgeFinset.mpr hxy)), Finset.card_singleton]
        rw [ht] at hedge'; have := odd_choose_two_ge (t := t); omega
      obtain ⟨A', hA'card, hA'iso⟩ :=
        exists_subset_no_isolated_of_forall_degree_le_one (r := t) (G := G'') hdeg'' hedge''
      let B : Finset V := A'.map (.subtype _)
      have hdisj : Disjoint ({v, x'.val, y'.val} : Finset V) B :=
        Finset.disjoint_left.mpr fun u hu huB ↦ by
          obtain ⟨w, hwA, rfl⟩ := Finset.mem_map.mp huB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with h | h | h
          exacts [w.property h,
            notMem_of_delete_unique_edge hG'deg hA'iso hxy rfl (Subtype.ext h ▸ hwA),
            notMem_of_delete_unique_edge hG'deg hA'iso hxy.symm Sym2.eq_swap (Subtype.ext h ▸ hwA)]
      obtain ⟨ht_card, ht_iso⟩ :=
        card_and_no_isolated_triple hvx (show G.Adj x'.val y'.val from hxy) (Ne.symm y'.property)
      exact ⟨({v, x'.val, y'.val} : Finset V) ∪ B,
        by rw [Finset.card_union_of_disjoint hdisj, ht_card, Finset.card_map, hA'card]; omega,
        no_isolated_union ht_iso (no_isolated_map_subtype fun w hw ↦ by
          obtain ⟨z, hz, hwz⟩ := hA'iso w hw; exact ⟨z, hz, G'.deleteEdges_le _ hwz⟩)⟩
    · push Not at hconn
      have ht_le : t ≤ #G'.edgeFinset := by
        rw [ht] at hedge'; have := odd_choose_two_ge (t := t); omega
      obtain ⟨A', hA'card, hA'iso⟩ :=
        exists_subset_no_isolated_of_forall_degree_le_one (r := t) (G := G') hG'deg ht_le
      let B : Finset V := A'.map (.subtype _)
      rw [← card_neighborFinset_eq_degree] at hv2
      obtain ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < #(G.neighborFinset v))
      have hvx₁ : G.Adj v x₁ := (G.mem_neighborFinset v x₁).mp hx₁
      have hvx₂ : G.Adj v x₂ := (G.mem_neighborFinset v x₂).mp hx₂
      have hdisj : Disjoint ({x₁, v, x₂} : Finset V) B :=
        Finset.disjoint_left.mpr fun u hu huB ↦ by
          obtain ⟨w, hwA, rfl⟩ := Finset.mem_map.mp huB
          obtain ⟨z, _, hwz⟩ := hA'iso w hwA
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with h | h | h
          · have hw : w.val = x₁ := h; exact hconn w (hw.symm ▸ hvx₁) z hwz
          · exact w.property h
          · have hw : w.val = x₂ := h; exact hconn w (hw.symm ▸ hvx₂) z hwz
      obtain ⟨ht_card, ht_iso⟩ := card_and_no_isolated_triple hvx₁.symm hvx₂ hx₁₂
      exact ⟨({x₁, v, x₂} : Finset V) ∪ B,
        by rw [Finset.card_union_of_disjoint hdisj, ht_card, Finset.card_map, hA'card]; omega,
        no_isolated_union ht_iso (no_isolated_map_subtype hA'iso)⟩

private lemma exists_induce_minDegree_ge_one_or_forall_degree_le_one :
    ∀ {k : ℕ}, 2 ≤ k → ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj],
      k.choose 2 + 1 ≤ #G.edgeFinset →
      (∃ A : Finset V, #A = k + 1 ∧ 1 ≤ (G.induce (A : Set V)).minDegree) ∨
        (∀ v : V, G.degree v ≤ 1)
  | 0, hk, _, _, _, _, _ => by omega
  | 1, hk, _, _, _, _, _ => by omega
  | 2, _, V, _, G, _, _ => by
    classical
    by_cases hall : ∀ v : V, G.degree v ≤ 1
    · exact Or.inr hall
    · left
      push Not at hall
      obtain ⟨v, hv⟩ := hall
      rw [← card_neighborFinset_eq_degree] at hv
      obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp hv
      obtain ⟨ht_card, ht_iso⟩ := card_and_no_isolated_triple
        ((G.mem_neighborFinset v u).mp hu).symm ((G.mem_neighborFinset v w).mp hw) huw
      exact ⟨{u, v, w}, ht_card,
        (one_le_minDegree_induce_iff (Finset.insert_nonempty u _)).mpr ht_iso⟩
  | k + 3, _, V, _, G, _, hedges => by
    classical
    by_cases hall : ∀ v : V, G.degree v ≤ 1
    · exact Or.inr hall
    · left
      by_cases hbig : ∃ v : V, k + 3 ≤ G.degree v
      · obtain ⟨v, hv⟩ := hbig
        rw [← card_neighborFinset_eq_degree] at hv
        obtain ⟨N, hNsub, hNcard⟩ := Finset.exists_subset_card_eq hv
        have hvN : v ∉ N := fun h ↦ G.notMem_neighborFinset_self v (hNsub h)
        refine ⟨insert v N, by rw [Finset.card_insert_of_notMem hvN, hNcard], ?_⟩
        rw [one_le_minDegree_induce_iff (Finset.insert_nonempty v N)]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxN
        · obtain ⟨u, huN⟩ := Finset.card_pos.mp (by omega : 0 < #N)
          exact ⟨u, Finset.mem_insert_of_mem huN, (G.mem_neighborFinset x u).mp (hNsub huN)⟩
        · exact ⟨v, Finset.mem_insert_self v N, ((G.mem_neighborFinset v x).mp (hNsub hxN)).symm⟩
      · push Not at hall hbig
        obtain ⟨v, hv2⟩ := hall
        have hvle : G.degree v ≤ k + 2 := Nat.lt_succ_iff.mp (hbig v)
        let G' := G.induce ({v}ᶜ : Set V)
        have hedge' : (k + 2).choose 2 + 1 ≤ #G'.edgeFinset := by
          rw [card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet]
          have hchoose : (k + 3).choose 2 = (k + 2) + (k + 2).choose 2 := by
            simpa only [Nat.choose_one_right] using Nat.choose_succ_succ (k + 2) 1
          omega
        rcases exists_induce_minDegree_ge_one_or_forall_degree_le_one (k := k + 2) (by omega)
            (G := G') hedge' with ⟨A', hA'card, hA'min⟩ | hG'deg
        · let Y : Finset V := A'.map (.subtype _)
          have hYcard : #Y = k + 3 := by simpa only [Y, Finset.card_map] using hA'card
          have hvY : v ∉ Y := fun hvY ↦ by
            obtain ⟨⟨x, hx⟩, -, hxv⟩ := Finset.mem_map.mp hvY; exact hx hxv
          have hYiso := no_isolated_map_subtype
            ((one_le_minDegree_induce_iff (Finset.card_pos.mp (by omega))).mp hA'min)
          obtain ⟨A, hAcard, hAiso⟩ := exists_step_from_induce_Y hv2 hvY hYcard hYiso
          exact ⟨A, hAcard, (one_le_minDegree_induce_iff (Finset.card_pos.mp (by omega))).mpr hAiso⟩
        · obtain ⟨A, hAcard, hAiso⟩ := exists_step_from_matching_G' hv2 hedge' hG'deg
          exact ⟨A, hAcard, (one_le_minDegree_induce_iff (Finset.card_pos.mp (by omega))).mpr hAiso⟩

/-- Faudree–Sheehan excess-edge matching dichotomy: every finite simple graph `G` with at least
`k.choose 2 + 1` edges (`2 ≤ k`) either admits a `(k + 1)`-vertex induced subgraph of minimum
degree at least `1` or has a matching covering all of its edges. -/
theorem exists_induce_minDegree_ge_one_or_exists_isMatching {k : ℕ} (hk : 2 ≤ k) {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hedges : k.choose 2 + 1 ≤ #G.edgeFinset) :
    (∃ A : Finset V, #A = k + 1 ∧ 1 ≤ (G.induce (A : Set V)).minDegree) ∨
      (∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = #G.edgeFinset) := by
  rw [exists_isMatching_ncard_eq_card_edgeFinset_iff_forall_degree_le_one]
  exact exists_induce_minDegree_ge_one_or_forall_degree_le_one hk hedges

/-- For odd `k ≥ 3`, every finite simple graph `G` with at least `k.choose 2 + 1` edges admits a
`(k + 1)`-vertex induced subgraph of minimum degree at least `1`. -/
theorem exists_induce_minDegree_ge_one_of_odd {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hedges : k.choose 2 + 1 ≤ #G.edgeFinset) :
    ∃ A : Finset V, #A = k + 1 ∧ 1 ≤ (G.induce (A : Set V)).minDegree := by
  rcases exists_induce_minDegree_ge_one_or_forall_degree_le_one (by omega) hedges with h | hdeg
  · exact h
  · obtain ⟨t, rfl⟩ := hodd
    have hr : t + 1 ≤ #G.edgeFinset := by have := odd_choose_two_ge (t := t); omega
    obtain ⟨A, hAcard, hAiso⟩ :=
      exists_subset_no_isolated_of_forall_degree_le_one (r := t + 1) hdeg hr
    exact ⟨A, by omega, (one_le_minDegree_induce_iff (Finset.card_pos.mp (by omega))).mpr hAiso⟩

/-- Every finite simple graph `G` with at least `k.choose 2 + 1` edges (`2 ≤ k`) and
`Fintype.card V < 2 * #G.edgeFinset` admits a `(k + 1)`-vertex induced subgraph of minimum degree at
least `1`. -/
theorem exists_induce_minDegree_ge_one_of_card_lt_two_mul_edgeFinset {k : ℕ} (hk : 2 ≤ k)
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hedges : k.choose 2 + 1 ≤ #G.edgeFinset) (hcard : Fintype.card V < 2 * #G.edgeFinset) :
    ∃ A : Finset V, #A = k + 1 ∧ 1 ≤ (G.induce (A : Set V)).minDegree := by
  rcases exists_induce_minDegree_ge_one_or_exists_isMatching hk hedges with h | ⟨M, hM, hMcard⟩
  · exact h
  · have := two_mul_ncard_edgeSet_le_card_of_isMatching hM
    omega

end MatchingDichotomy

/-! ### 3. Pikhurko's Cut-Peeling Lemma and Edge Lower Bound -/

section CutPeeling

/-- The finset of edges of `G` incident to at least one vertex in `S`. -/
def incidentEdgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e ↦ ∃ u ∈ S, u ∈ e)

/-- Definitional unfolding of `SimpleGraph.incidentEdgeFinset`. -/
lemma incidentEdgeFinset_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (S : Finset V) :
    G.incidentEdgeFinset S = G.edgeFinset.filter (fun e ↦ ∃ u ∈ S, u ∈ e) := rfl

@[simp, grind =]
lemma mem_incidentEdgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableEq V] {S : Finset V} {e : Sym2 V} :
    e ∈ G.incidentEdgeFinset S ↔ e ∈ G.edgeFinset ∧ ∃ u ∈ S, u ∈ e := by
  simp only [incidentEdgeFinset, Finset.mem_filter]

@[simp]
lemma incidentEdgeFinset_empty {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] :
    G.incidentEdgeFinset ∅ = ∅ := by
  ext e
  simp only [mem_incidentEdgeFinset, Finset.notMem_empty, false_and, exists_false, and_false]

/-- Inserting a fresh vertex `v ∉ S` increases `#(G.incidentEdgeFinset S)` by the number of
neighbors of `v` in `Sᶜ`. -/
theorem card_incidentEdgeFinset_insert {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq V] {S : Finset V} {v : V} (hv : v ∉ S) :
    #(G.incidentEdgeFinset (insert v S)) =
      #(G.incidentEdgeFinset S) + #(G.neighborFinset v ∩ Sᶜ) := by
  have hsub : G.incidentEdgeFinset S ⊆ G.incidentEdgeFinset (insert v S) := fun e he ↦ by
    obtain ⟨heG, u, huS, hue⟩ := mem_incidentEdgeFinset.mp he
    exact mem_incidentEdgeFinset.mpr ⟨heG, u, Finset.mem_insert_of_mem huS, hue⟩
  have hdiff :
      G.incidentEdgeFinset (insert v S) \ G.incidentEdgeFinset S =
        (G.neighborFinset v ∩ Sᶜ).image (fun w ↦ s(v, w)) := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [Finset.mem_sdiff, mem_incidentEdgeFinset, Finset.mem_insert, Finset.mem_image,
      Finset.mem_inter, G.mem_neighborFinset, Finset.mem_compl, mem_edgeFinset, Sym2.mem_iff]
    constructor
    · rintro ⟨⟨hab, u, hu | huS, ha | hb⟩, hnot⟩
      · subst hu ha
        exact ⟨b, ⟨hab, fun hbS ↦ hnot ⟨hab, b, hbS, Or.inr rfl⟩⟩, rfl⟩
      · subst hu hb
        exact ⟨a, ⟨hab.symm, fun haS ↦ hnot ⟨hab, a, haS, Or.inl rfl⟩⟩, Sym2.eq_swap⟩
      · exact False.elim (hnot ⟨hab, u, huS, Or.inl ha⟩)
      · exact False.elim (hnot ⟨hab, u, huS, Or.inr hb⟩)
    · rintro ⟨w, ⟨hvw, hwS⟩, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨⟨hvw, v, Or.inl rfl, Or.inl rfl⟩, ?_⟩
        rintro ⟨_, u, huS, rfl | rfl⟩; exacts [hv huS, hwS huS]
      · refine ⟨⟨hvw.symm, v, Or.inl rfl, Or.inr rfl⟩, ?_⟩
        rintro ⟨_, u, huS, rfl | rfl⟩; exacts [hwS huS, hv huS]
  have hinj : Set.InjOn (fun w : V ↦ s(v, w)) ((G.neighborFinset v ∩ Sᶜ : Finset V) : Set V) := by
    intro x _ y hy hxy
    rw [Sym2.eq_iff] at hxy
    rcases hxy with ⟨_, h⟩ | ⟨rfl, _⟩
    · exact h
    · exact False.elim (G.loopless.irrefl v
        ((G.mem_neighborFinset v v).mp (Finset.mem_inter.mp (Finset.mem_coe.mp hy)).1))
  rw [← Finset.card_sdiff_add_card_eq_card hsub, hdiff, Finset.card_image_of_injOn hinj, add_comm]

/-- Erasing `v ∈ S` decreases `#(G.incidentEdgeFinset S)` by `#(G.neighborFinset v ∩ Sᶜ)`. -/
theorem card_incidentEdgeFinset_erase {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq V] {S : Finset V} {v : V} (hv : v ∈ S) :
    #(G.incidentEdgeFinset (S.erase v)) + #(G.neighborFinset v ∩ Sᶜ) =
      #(G.incidentEdgeFinset S) := by
  have h := G.card_incidentEdgeFinset_insert (S := S.erase v) (Finset.notMem_erase v S)
  rw [Finset.insert_erase hv] at h
  have hinter : G.neighborFinset v ∩ (S.erase v)ᶜ = G.neighborFinset v ∩ Sᶜ := by
    ext w
    simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_compl, Finset.mem_erase, not_and]
    exact ⟨fun ⟨hvw, hw⟩ ↦ ⟨hvw, hw hvw.ne.symm⟩, fun ⟨hvw, hw⟩ ↦ ⟨hvw, fun _ ↦ hw⟩⟩
  rw [hinter] at h
  exact h.symm

/-- The number of edges incident to `S` is at most `#G.edgeFinset`. -/
theorem card_incidentEdgeFinset_le_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq V] (S : Finset V) :
    #(G.incidentEdgeFinset S) ≤ #G.edgeFinset :=
  Finset.card_filter_le _ _

/-- Pikhurko's cut-peeling lemma: for any finite graph `G`, `1 ≤ k`, and initial vertex subset `S`,
there exists `T : Finset V` such that `G[Tᶜ]` has maximum degree strictly less than `k`, every
vertex in `T` has at least `k` neighbors in `Tᶜ`, and
`k * (#T - #S) + #(G.incidentEdgeFinset S) ≤ #(G.incidentEdgeFinset T)`. -/
theorem exists_cutPeeling_subset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (S : Finset V) :
    ∃ T : Finset V,
      (G.induce ((Tᶜ : Finset V) : Set V)).maxDegree < k ∧
      (∀ u ∈ T, k ≤ #(G.neighborFinset u ∩ Tᶜ)) ∧
      (k : ℤ) * ((#T : ℤ) - (#S : ℤ)) + (#(G.incidentEdgeFinset S) : ℤ) ≤
        (#(G.incidentEdgeFinset T) : ℤ) := by
  let Φ : Finset V → ℤ := fun A ↦ (#(G.incidentEdgeFinset A) : ℤ) - (k : ℤ) * (#A : ℤ)
  obtain ⟨A₀, -, hA₀max⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset V)) Φ
    Finset.univ_nonempty
  let F : Finset (Finset V) := Finset.univ.filter (fun A ↦ Φ A = Φ A₀)
  obtain ⟨T, hTF, hTcard⟩ := Finset.exists_max_image F Finset.card
    ⟨A₀, Finset.mem_filter.mpr ⟨Finset.mem_univ A₀, rfl⟩⟩
  have hTΦ : Φ T = Φ A₀ := (Finset.mem_filter.mp hTF).2
  have hmax : ∀ A : Finset V, Φ A ≤ Φ T := fun A ↦ hTΦ ▸ hA₀max A (Finset.mem_univ A)
  have htie : ∀ A : Finset V, Φ A = Φ T → #A ≤ #T := fun A hA ↦
    hTcard A (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hA.trans hTΦ⟩)
  refine ⟨T, ?_, ?_, ?_⟩
  · have hdeg_lt : ∀ v : ((Tᶜ : Finset V) : Set V),
        (G.induce ((Tᶜ : Finset V) : Set V)).degree v ≤ k - 1 := by
      rintro ⟨v, hv⟩
      have hv_not : v ∉ T := Finset.mem_compl.mp hv
      have hdeg_eq : (G.induce ((Tᶜ : Finset V) : Set V)).degree ⟨v, hv⟩ =
          #(G.neighborFinset v ∩ Tᶜ) := by
        rw [← card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun (w : ((Tᶜ : Finset V) : Set V)) _ ↦ w.val) ?_
          (fun _ _ _ _ h ↦ Subtype.ext h) ?_
        · intro ⟨w, hw⟩ hvw
          exact Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset v w).mpr (((G.induce _).mem_neighborFinset _ _).mp hvw), hw⟩
        · intro w hw
          obtain ⟨hvw, hwT⟩ := Finset.mem_inter.mp hw
          exact ⟨⟨w, hwT⟩, ((G.induce _).mem_neighborFinset ⟨v, hv⟩ ⟨w, hwT⟩).mpr
            ((G.mem_neighborFinset v w).mp hvw), rfl⟩
      rw [hdeg_eq]
      have hins := G.card_incidentEdgeFinset_insert hv_not
      have hcard_ins : #(insert v T) = #T + 1 := Finset.card_insert_of_notMem hv_not
      have hmul : (k : ℤ) * (#(insert v T) : ℤ) = (k : ℤ) * (#T : ℤ) + (k : ℤ) := by
        rw [hcard_ins, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      have hle_Φ := hmax (insert v T); dsimp only [Φ] at hle_Φ
      have hne_k : #(G.neighborFinset v ∩ Tᶜ) ≠ k := fun heq ↦ by
        have := htie (insert v T) (by dsimp only [Φ]; omega); omega
      omega
    have := (G.induce ((Tᶜ : Finset V) : Set V)).maxDegree_le_of_forall_degree_le (k - 1) hdeg_lt
    omega
  · intro u huT
    have her := G.card_incidentEdgeFinset_erase huT
    have hcard_er : #(T.erase u) + 1 = #T := Finset.card_erase_add_one huT
    have hmul : (k : ℤ) * (#T : ℤ) = (k : ℤ) * (#(T.erase u) : ℤ) + (k : ℤ) := by
      rw [← hcard_er, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    have hle_Φ := hmax (T.erase u); dsimp only [Φ] at hle_Φ; omega
  · have hle_Φ := hmax S; dsimp only [Φ] at hle_Φ; rw [mul_sub]; omega

/-- Induced Ramsey step-down from a low-degree complement: if `G` is edge-Ramsey for
`(K_{1,k}, K_{n + 1})` and `G[Tᶜ]` has maximum degree strictly less than `k`, then `G[T]` is
edge-Ramsey for `(K_{1,k}, K_n)`. -/
theorem isEdgeRamsey₂_induce_of_compl_maxDegree_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k n : ℕ} {T : Finset V}
    (hR : G.IsEdgeRamsey₂ (starGraph (0 : Fin (k + 1))) (⊤ : SimpleGraph (Fin (n + 1))))
    (hdeg : (G.induce ((Tᶜ : Finset V) : Set V)).maxDegree < k) :
    (G.induce (T : Set V)).IsEdgeRamsey₂
      (starGraph (0 : Fin (k + 1))) (⊤ : SimpleGraph (Fin n)) := by
  classical
  rw [isEdgeRamsey₂_starGraph_top_iff] at hR ⊢
  intro RT hRTle hRTdeg
  let R : SimpleGraph V :=
    { Adj := fun u v ↦
        G.Adj u v ∧ ((∃ (hu : u ∈ T) (hv : v ∈ T), RT.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨ (u ∉ T ∧ v ∉ T))
      symm := ⟨fun _ _ ⟨huv, hcases⟩ ↦ ⟨huv.symm,
        hcases.elim (fun ⟨hu, hv, hRT⟩ ↦ Or.inl ⟨hv, hu, hRT.symm⟩)
          (fun ⟨hu, hv⟩ ↦ Or.inr ⟨hv, hu⟩)⟩⟩
      loopless := ⟨fun u ⟨hu, _⟩ ↦ G.loopless.irrefl u hu⟩ }
  have hRdeg : ∀ u : V, (R.neighborSet u).ncard < k := fun u ↦ by
    by_cases hu : u ∈ T
    · have hsub : R.neighborSet u = Subtype.val '' (RT.neighborSet ⟨u, hu⟩) := by
        ext v
        simp only [mem_neighborSet, Set.mem_image, Subtype.exists, exists_and_right,
          exists_eq_right]
        exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨_, hv, hRT⟩ ↦ ⟨hv, hRT⟩) (fun ⟨hnot, _⟩ ↦ (hnot hu).elim),
          fun ⟨hv, hRT⟩ ↦ ⟨hRTle hRT, Or.inl ⟨hu, hv, hRT⟩⟩⟩
      rw [hsub, Set.ncard_image_of_injective _ Subtype.val_injective]
      exact hRTdeg ⟨u, hu⟩
    · have hu' : u ∈ Tᶜ := Finset.mem_compl.mpr hu
      have hsub : R.neighborSet u =
          Subtype.val '' ((G.induce ((Tᶜ : Finset V) : Set V)).neighborSet ⟨u, hu'⟩) := by
        ext v
        simp only [mem_neighborSet, comap_adj, Function.Embedding.coe_subtype, Set.mem_image,
          Subtype.exists, exists_and_right, exists_eq_right, Finset.mem_coe, Finset.mem_compl]
        exact ⟨fun ⟨huv, h⟩ ↦ h.elim (fun ⟨huT, _, _⟩ ↦ (hu huT).elim) (fun ⟨_, hv⟩ ↦ ⟨hv, huv⟩),
          fun ⟨hv, huv⟩ ↦ ⟨huv, Or.inr ⟨hu, hv⟩⟩⟩
      rw [hsub, Set.ncard_image_of_injective _ Subtype.val_injective,
        ncard_neighborSet_eq_degree]
      exact lt_of_le_of_lt ((G.induce _).degree_le_maxDegree ⟨u, hu'⟩) hdeg
  obtain ⟨C, hCclique, hCcard⟩ := hR R (fun _ _ h ↦ h.1) hRdeg
  have hcompl_le : #(C ∩ Tᶜ) ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
    by_contra hxy
    obtain ⟨hxC, hxT⟩ := Finset.mem_inter.mp hx
    obtain ⟨hyC, hyT⟩ := Finset.mem_inter.mp hy
    have hadj := (sdiff_adj ..).mp (hCclique hxC hyC hxy)
    exact hadj.2 ⟨hadj.1, Or.inr ⟨Finset.mem_compl.mp hxT, Finset.mem_compl.mp hyT⟩⟩
  have hdisj : Disjoint (C ∩ T) (C ∩ Tᶜ) := Finset.disjoint_left.mpr fun _ hx hy ↦
    (Finset.mem_compl.mp (Finset.mem_inter.mp hy).2) (Finset.mem_inter.mp hx).2
  have hpart : #(C ∩ T) + #(C ∩ Tᶜ) = #C := by
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left,
      Finset.union_compl, Finset.inter_univ]
  obtain ⟨C₀, hC₀sub, hC₀card⟩ := Finset.exists_subset_card_eq (by omega : n ≤ #(C ∩ T))
  let C_T : Finset (T : Set V) := C₀.attach.map
    ⟨fun x ↦ ⟨x.val, (Finset.mem_inter.mp (hC₀sub x.property)).2⟩,
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (by cases h; rfl)⟩
  refine ⟨C_T, ?_, by simpa only [C_T, Finset.card_map, Finset.card_attach] using hC₀card⟩
  intro x hx y hy hxy
  obtain ⟨⟨x₀, hx₀⟩, -, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨⟨y₀, hy₀⟩, -, rfl⟩ := Finset.mem_map.mp hy
  have hadj := (sdiff_adj ..).mp (hCclique (Finset.mem_inter.mp (hC₀sub hx₀)).1
    (Finset.mem_inter.mp (hC₀sub hy₀)).1 (fun h ↦ hxy (Subtype.ext h)))
  exact (sdiff_adj ..).mpr ⟨hadj.1, fun hRT ↦ hadj.2 ⟨hadj.1, Or.inl ⟨_, _, hRT⟩⟩⟩

private lemma card_induce_add_cut_le_card_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    #(G.induce (T : Set V)).edgeFinset + ∑ u ∈ T, #(G.neighborFinset u ∩ Tᶜ) ≤ #G.edgeFinset := by
  let E_in : Finset (Sym2 V) := (G.induce (T : Set V)).edgeFinset.image (Sym2.map Subtype.val)
  let E_cut : Finset (Sym2 V) :=
    (T.sigma fun u ↦ G.neighborFinset u ∩ Tᶜ).image (fun p ↦ s(p.1, p.2))
  have hsub_in : E_in ⊆ G.edgeFinset := fun e he ↦ by
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    induction e' using Sym2.ind with | _ _ _ =>
    exact G.mem_edgeFinset.mpr ((G.induce (T : Set V)).mem_edgeFinset.mp he')
  have hsub_cut : E_cut ⊆ G.edgeFinset := fun e he ↦ by
    obtain ⟨⟨u, w⟩, huw, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.mem_sigma, Finset.mem_inter, G.mem_neighborFinset] at huw
    exact G.mem_edgeFinset.mpr huw.2.1
  have hdisj : Disjoint E_in E_cut := Finset.disjoint_left.mpr fun e hin hcut ↦ by
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp hin
    obtain ⟨⟨u, w⟩, huw, heq⟩ := Finset.mem_image.mp hcut
    rw [Finset.mem_sigma, Finset.mem_inter, Finset.mem_compl] at huw
    induction e' using Sym2.ind with | _ x y =>
    change s(u, w) = s(x.val, y.val) at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, hwy⟩ | ⟨_, hwx⟩
    exacts [huw.2.2 (hwy ▸ y.property), huw.2.2 (hwx ▸ x.property)]
  have hcard_in : #E_in = #(G.induce (T : Set V)).edgeFinset :=
    Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hcard_cut : #E_cut = ∑ u ∈ T, #(G.neighborFinset u ∩ Tᶜ) := by
    rw [← Finset.card_sigma]
    refine Finset.card_image_of_injOn fun p hp q hq hpq ↦ ?_
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_inter, Finset.mem_compl] at hp hq
    rw [Sym2.eq_iff] at hpq
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Sigma.ext h1 (heq_of_eq h2)
    · exact False.elim (hq.2.2 (h1 ▸ hp.1))
  calc
    #(G.induce (T : Set V)).edgeFinset + ∑ u ∈ T, #(G.neighborFinset u ∩ Tᶜ)
      = #(E_in ∪ E_cut) := by rw [← hcard_in, ← hcard_cut, Finset.card_union_of_disjoint hdisj]
    _ ≤ #G.edgeFinset := Finset.card_le_card (Finset.union_subset hsub_in hsub_cut)

/-- Pikhurko's edge lower bound: for `1 ≤ k` and `1 ≤ n`, every finite simple graph `G` satisfying
`G.IsEdgeRamsey₂ (starGraph (0 : Fin (k + 1))) (⊤ : SimpleGraph (Fin n))` has at least
`k ^ 2 * (n - 1).choose 2` edges. -/
theorem mul_choose_two_le_card_edgeFinset_of_isEdgeRamsey₂_starGraph_top {k n : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ n) {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hR : G.IsEdgeRamsey₂ (starGraph (0 : Fin (k + 1))) (⊤ : SimpleGraph (Fin n))) :
    k ^ 2 * (n - 1).choose 2 ≤ #G.edgeFinset := by
  induction n generalizing V with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp only [Nat.add_sub_cancel, Nat.choose_zero_succ, mul_zero, zero_le]
    · classical
      obtain ⟨T, hdeg, hcut, -⟩ := G.exists_cutPeeling_subset hk ∅
      have hRT := isEdgeRamsey₂_induce_of_compl_maxDegree_lt hR hdeg
      have hih := ih hn_pos hRT
      have hcardT : k * (n - 1) + 1 ≤ #T := by
        simpa using le_card_of_isEdgeRamsey₂_starGraph_top hn_pos hRT
      have hcut_sum : k * #T ≤ ∑ u ∈ T, #(G.neighborFinset u ∩ Tᶜ) := by
        calc
          k * #T = ∑ _ ∈ T, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ u ∈ T, #(G.neighborFinset u ∩ Tᶜ) := Finset.sum_le_sum hcut
      have hchoose : n.choose 2 = (n - 1).choose 2 + (n - 1) := by
        have h := Nat.choose_succ_succ (n - 1) 1
        rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hn_pos, Nat.choose_one_right, add_comm] at h
        exact h
      have hstep : k ^ 2 * (n - 1) ≤ k * #T := by
        rw [sq, mul_assoc]; exact Nat.mul_le_mul_left k (by omega)
      calc
        k ^ 2 * (n + 1 - 1).choose 2 = k ^ 2 * (n - 1).choose 2 + k ^ 2 * (n - 1) := by
          rw [Nat.add_sub_cancel, hchoose, Nat.mul_add]
        _ ≤ #(G.induce (T : Set V)).edgeFinset + ∑ u ∈ T, #(G.neighborFinset u ∩ Tᶜ) :=
          Nat.add_le_add hih (hstep.trans hcut_sum)
        _ ≤ #G.edgeFinset := G.card_induce_add_cut_le_card_edgeFinset T

end CutPeeling

/-! ### 4. Join Graph `K_a + \overline{K}_b` and Upper Ramsey Construction -/

section JoinConstruction

/-- The join graph `K_a + \overline{K}_b` on `Fin a ⊕ Fin b`: two distinct vertices are adjacent
unless both lie in the independent right summand `Fin b`. -/
def completeJoinIndep (a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b) where
  Adj x y := x ≠ y ∧ ¬ (x.isRight ∧ y.isRight)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun ⟨hy, hx⟩ ↦ h.2 ⟨hx, hy⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `SimpleGraph.completeJoinIndep`. -/
instance instDecidableRelCompleteJoinIndepAdj (a b : ℕ) :
    DecidableRel (completeJoinIndep a b).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ ¬ (x.isRight ∧ y.isRight)))

/-- Definitional unfolding of `SimpleGraph.completeJoinIndep` adjacency. -/
lemma completeJoinIndep_def (a b : ℕ) :
    (completeJoinIndep a b).Adj = fun x y ↦ x ≠ y ∧ ¬ (x.isRight ∧ y.isRight) := rfl

@[simp, grind =]
lemma completeJoinIndep_adj (a b : ℕ) (x y : Fin a ⊕ Fin b) :
    (completeJoinIndep a b).Adj x y ↔ x ≠ y ∧ ¬ (x.isRight ∧ y.isRight) := Iff.rfl

/-- Exact edge count of the join graph `K_a + \overline{K}_b`:
`#(completeJoinIndep a b).edgeFinset = (a + b).choose 2 - b.choose 2`. -/
theorem card_edgeFinset_completeJoinIndep (a b : ℕ) :
    #(completeJoinIndep a b).edgeFinset = (a + b).choose 2 - b.choose 2 := by
  classical
  have hpart : #(completeJoinIndep a b).edgeFinset + #(completeJoinIndep a b)ᶜ.edgeFinset =
      (a + b).choose 2 := by
    have hdisj : Disjoint (completeJoinIndep a b).edgeFinset (completeJoinIndep a b)ᶜ.edgeFinset :=
      Finset.disjoint_left.mpr fun e h1 h2 ↦ by
        induction e using Sym2.ind with | _ x y =>
        rw [mem_edgeFinset] at h1 h2; exact ((compl_adj ..).mp h2).2 h1
    have hunion :
        (completeJoinIndep a b).edgeFinset ∪ (completeJoinIndep a b)ᶜ.edgeFinset =
          (⊤ : SimpleGraph (Fin a ⊕ Fin b)).edgeFinset := by
      ext e
      induction e using Sym2.ind with | _ x y =>
      simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, compl_adj, top_adj]
      exact ⟨fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ h.1), fun h ↦ by
        by_cases ha : (completeJoinIndep a b).Adj x y
        · exact Or.inl ha
        · exact Or.inr ⟨h, ha⟩⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have hcompl : #(completeJoinIndep a b)ᶜ.edgeFinset = b.choose 2 := by
    have htop : #(⊤ : SimpleGraph (Fin b)).edgeFinset = b.choose 2 := by
      rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    rw [← htop]
    refine (Finset.card_bij (fun e _ ↦ Sym2.map Sum.inr e) ?_
      (fun _ _ _ _ h ↦ Sym2.map.injective Sum.inr_injective h) ?_).symm
    · intro e he
      induction e using Sym2.ind with | _ i j =>
      rw [mem_edgeFinset, mem_edgeSet, top_adj] at he
      change s(Sum.inr i, Sum.inr j) ∈ (completeJoinIndep a b)ᶜ.edgeFinset
      rw [mem_edgeFinset, mem_edgeSet, compl_adj, completeJoinIndep_adj]
      exact ⟨Sum.inr_injective.ne he, fun h ↦ h.2 ⟨rfl, rfl⟩⟩
    · intro e he
      induction e using Sym2.ind with | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet, compl_adj, completeJoinIndep_adj] at he
      cases x with
      | inl i => exact False.elim (he.2 ⟨he.1, by simp⟩)
      | inr i =>
        cases y with
        | inl j => exact False.elim (he.2 ⟨he.1, by simp⟩)
        | inr j =>
          refine ⟨s(i, j), mem_edgeFinset.mpr ?_, rfl⟩
          rw [mem_edgeSet, top_adj]
          exact fun h ↦ he.1 (congrArg Sum.inr h)
  omega

/-- Erdős / Faudree–Sheehan upper Ramsey construction: for every `k : ℕ` and `2 ≤ n`, the join
graph `K_{k(n - 2) + 1} + \overline{K}_k` is two-color edge-Ramsey for `(K_{1,k}, K_n)`. -/
theorem isEdgeRamsey₂_completeJoinIndep_starGraph_top (k : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    (completeJoinIndep (k * (n - 2) + 1) k).IsEdgeRamsey₂
      (starGraph (0 : Fin (k + 1))) (⊤ : SimpleGraph (Fin n)) := by
  classical
  set a := k * (n - 2) + 1
  let G := completeJoinIndep a k
  rw [isEdgeRamsey₂_starGraph_top_iff]
  intro R _ hdeg
  have hdeg' : ∀ v : Fin a ⊕ Fin k, R.degree v < k :=
    fun v ↦ ncard_neighborSet_eq_degree R v ▸ hdeg v
  have hstep : ∀ m ≤ n - 1, ∃ (C S : Finset (Fin a ⊕ Fin k)),
      #C = m ∧ (G \ R).IsClique (C : Set (Fin a ⊕ Fin k)) ∧ Disjoint C S ∧
        (∀ c ∈ C, ∀ s ∈ S, (G \ R).Adj c s) ∧ k * (n - 1 - m) + 1 ≤ #S := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨∅, Finset.univ, rfl, by simp, Finset.disjoint_empty_left _, by simp, ?_⟩
      rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      rw [show n - 1 - 0 = (n - 2) + 1 by omega, Nat.mul_succ]; omega
    | succ m ih =>
      obtain ⟨C, S, hCcard, hCclq, hCS, hCadj, hScard⟩ := ih (by omega)
      have hS_gt : k < #S := by
        have := Nat.le_mul_of_pos_right k (by omega : 0 < n - 1 - m); omega
      have hright_card : #(Finset.univ.filter (fun x : Fin a ⊕ Fin k ↦ x.isRight)) = k := by
        refine (Finset.card_bij (fun (i : Fin k) _ ↦ (Sum.inr i : Fin a ⊕ Fin k))
          (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
          (fun _ _ _ _ h ↦ Sum.inr_injective h) ?_).symm.trans
          (by rw [Finset.card_univ, Fintype.card_fin])
        intro x hx
        cases x with
        | inl i =>
          simp only [Finset.mem_filter, Sum.isRight_inl, Bool.false_eq_true, and_false] at hx
        | inr i => exact ⟨i, Finset.mem_univ i, rfl⟩
      have hex_left : ∃ v ∈ S, ¬ v.isRight := by
        by_contra! hall_right
        have hsub : S ⊆ Finset.univ.filter (fun x : Fin a ⊕ Fin k ↦ x.isRight) :=
          fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hall_right x hx⟩
        have := (Finset.card_le_card hsub).trans_eq hright_card; omega
      obtain ⟨v, hvS, hv_not_right⟩ := hex_left
      let S' : Finset (Fin a ⊕ Fin k) := S \ insert v (R.neighborFinset v)
      have hv_notC : v ∉ C := Finset.disjoint_right.mp hCS hvS
      refine ⟨insert v C, S', by rw [Finset.card_insert_of_notMem hv_notC, hCcard], ?_, ?_, ?_, ?_⟩
      · rw [Finset.coe_insert]; exact hCclq.insert fun c hc _ ↦ (hCadj c hc v hvS).symm
      · rw [Finset.disjoint_insert_left]
        exact ⟨by simp [S'], Finset.disjoint_of_subset_right Finset.sdiff_subset hCS⟩
      · intro c hc s hs
        obtain ⟨hsS, hsnot⟩ := Finset.mem_sdiff.mp hs
        rcases Finset.mem_insert.mp hc with rfl | hcC
        · rw [Finset.mem_insert, R.mem_neighborFinset, not_or] at hsnot
          exact (sdiff_adj ..).mpr
            ⟨(completeJoinIndep_adj ..).mpr ⟨Ne.symm hsnot.1, fun h ↦ hv_not_right h.1⟩, hsnot.2⟩
        · exact hCadj c hcC s hsS
      · have hcard_ins : #(insert v (R.neighborFinset v)) ≤ k := by
          rw [Finset.card_insert_of_notMem (R.notMem_neighborFinset_self v),
            card_neighborFinset_eq_degree]
          exact hdeg' v
        have hsub_le : #S - #(insert v (R.neighborFinset v)) ≤ #S' := Finset.le_card_sdiff _ _
        have hmul : k * (n - 1 - m) = k * (n - 1 - (m + 1)) + k := by
          rw [show n - 1 - m = (n - 1 - (m + 1)) + 1 by omega, Nat.mul_succ]
        omega
  obtain ⟨C, S, hCcard, hCclq, hCS, hCadj, hScard⟩ := hstep (n - 1) le_rfl
  obtain ⟨v, hvS⟩ := Finset.card_pos.mp (by omega : 0 < #S)
  have hv_notC : v ∉ C := Finset.disjoint_right.mp hCS hvS
  refine ⟨insert v C, ?_, by rw [Finset.card_insert_of_notMem hv_notC, hCcard]; omega⟩
  rw [Finset.coe_insert]
  exact hCclq.insert fun c hc _ ↦ (hCadj c hc v hvS).symm

/-- Erdős's triangle–star observation: for every `k : ℕ`, the join graph
`K_{k + 1} + \overline{K}_k` is two-color edge-Ramsey for `(K_{1,k}, K_3)`. -/
theorem isEdgeRamsey₂_completeJoinIndep_starGraph_three (k : ℕ) :
    (completeJoinIndep (k + 1) k).IsEdgeRamsey₂
      (starGraph (0 : Fin (k + 1))) (⊤ : SimpleGraph (Fin 3)) := by
  have h := isEdgeRamsey₂_completeJoinIndep_starGraph_top k (n := 3) (by decide)
  rwa [show k * (3 - 2) + 1 = k + 1 by omega] at h

end JoinConstruction

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete star–clique Ramsey evaluation: `r(K_{1,2}, K_3) = 5`. -/
theorem edgeRamseyNumber₂_starGraph_two_three :
    edgeRamseyNumber₂ (starGraph (0 : Fin 3)) (⊤ : SimpleGraph (Fin 3)) = 5 := by
  simpa only [Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd] using
    edgeRamseyNumber₂_starGraph_top 2 (n := 3) (by decide)

/-- Concrete edge count witness: `K_3 + \overline{K}_2` has exactly `9` edges. -/
theorem card_edgeFinset_completeJoinIndep_three_two :
    #(completeJoinIndep 3 2).edgeFinset = 9 := by
  rw [card_edgeFinset_completeJoinIndep]
  decide

/-- Active `[Nontrivial]` witness for `completeJoinIndep` and `incidentEdgeFinset` on
`Fin 3 ⊕ Fin 2`, exhibiting both adjacent and non-adjacent pairs, a nontrivial incident edge count,
and the two-color `(K_{1,2}, K_3)` Ramsey property. -/
theorem exists_nontrivial_completeJoinIndep_witness :
    Nontrivial (Fin 3 ⊕ Fin 2) ∧
      (completeJoinIndep 3 2).Adj (Sum.inl 0) (Sum.inr 0) ∧
      ¬ (completeJoinIndep 3 2).Adj (Sum.inr 0) (Sum.inr 1) ∧
      (completeJoinIndep 3 2).IsEdgeRamsey₂ (starGraph (0 : Fin 3)) (⊤ : SimpleGraph (Fin 3)) ∧
      #((completeJoinIndep 3 2).incidentEdgeFinset {Sum.inl 0}) = 4 := by
  refine ⟨inferInstance, by simp, by simp,
    isEdgeRamsey₂_completeJoinIndep_starGraph_three 2, ?_⟩
  have h := (completeJoinIndep 3 2).card_incidentEdgeFinset_insert (S := ∅) (v := Sum.inl 0)
    (Finset.notMem_empty _)
  rw [incidentEdgeFinset_empty, Finset.card_empty, zero_add, Finset.compl_empty,
    Finset.inter_univ, card_neighborFinset_eq_degree] at h
  change #((completeJoinIndep 3 2).incidentEdgeFinset (insert (Sum.inl 0) ∅)) = 4
  rw [h]
  decide

end Witnesses

end SimpleGraph
