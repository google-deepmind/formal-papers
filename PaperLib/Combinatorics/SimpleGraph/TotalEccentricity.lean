module

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.SimpleGraph.WienerIndex
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import PaperLib.Combinatorics.VertexSpan.BridgeMetric
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Total Eccentricity, Eccentric Connectivity, and Buckley's Line-Graph Wiener Formula

This module develops two classical distance-based graph invariants on finite simple graphs:

1. **Total eccentricity (`SimpleGraph.totalEccentricity`)**: the sum
   $\varepsilon(G) = \sum_{v \in V} \varepsilon_G(v)$ of finite vertex eccentricities, together
   with isomorphism invariance, exact evaluations on subsingleton, empty, complete, star, path,
   cycle, and complete bipartite graphs, and self-centered identities.
2. **Eccentric connectivity (`SimpleGraph.eccentricConnectivity`)**: the degree-weighted
   eccentricity sum $\xi^c(G) = \sum_{v \in V} \deg_G(v)\,\varepsilon_G(v)$, with isomorphism
   invariance and closed forms on empty, complete, and regular self-centered graphs.
3. **Line-graph distances and Buckley's theorem (`SimpleGraph.Connected.dist_lineGraph_eq`,
   `SimpleGraph.IsTree.wienerIndex_eq_wienerIndex_lineGraph_add_choose`)**: exact shortest-path
   distance between distinct edges in the line graph $L(G)$ of any connected simple graph $G$,
   and Buckley's identity $W(T) = W(L(T)) + \binom{|V(T)|}{2}$ for every finite tree $T$.
4. **Canonical open conjectures (`SimpleGraph.EdgeContractionDiffConjecture`,
   `SimpleGraph.PathMaxWienerSubTotalEccentricityConjecture`)**: formal `Prop` definitions for the
   edge-contraction monotonicity conjecture and the path-maximality conjecture for
   $W(G) - \varepsilon(G)$.

## Main declarations

* `SimpleGraph.totalEccentricity`, `SimpleGraph.totalEccentricity_def`,
  `SimpleGraph.totalEccentricity_eq_zero_of_subsingleton`, `SimpleGraph.totalEccentricity_bot`,
  `SimpleGraph.totalEccentricity_top`, `SimpleGraph.Iso.totalEccentricity_eq`,
  `SimpleGraph.Connected.totalEccentricity_pos`, `SimpleGraph.IsSelfCentered.totalEccentricity_eq`,
  `SimpleGraph.totalEccentricity_starGraph`, `SimpleGraph.totalEccentricity_pathGraph`,
  `SimpleGraph.totalEccentricity_cycleGraph`,
  `SimpleGraph.totalEccentricity_completeBipartiteGraph`.
* `SimpleGraph.eccentricConnectivity`, `SimpleGraph.eccentricConnectivity_def`,
  `SimpleGraph.eccentricConnectivity_eq_zero_of_subsingleton`,
  `SimpleGraph.eccentricConnectivity_bot`, `SimpleGraph.eccentricConnectivity_top`,
  `SimpleGraph.Iso.eccentricConnectivity_eq`,
  `SimpleGraph.IsSelfCentered.eccentricConnectivity_eq_two_mul_card_edgeFinset_mul`,
  `SimpleGraph.eccentricConnectivity_cycleGraph`.
* `SimpleGraph.Connected.dist_lineGraph_eq`,
  `SimpleGraph.IsTree.wienerIndex_eq_wienerIndex_lineGraph_add_choose`.
* `SimpleGraph.EdgeContractionDiffConjecture`,
  `SimpleGraph.edgeContractionDiffConjecture_def`,
  `SimpleGraph.edgeContractionDiffConjecture_iff`,
  `SimpleGraph.PathMaxWienerSubTotalEccentricityConjecture`,
  `SimpleGraph.pathMaxWienerSubTotalEccentricityConjecture_def`,
  `SimpleGraph.pathMaxWienerSubTotalEccentricityConjecture_iff`.

## References

* Hamid Darabi, Yaser Alizadeh, Sandi Klavžar, Kinkar Chandra Das, *On the Relation Between
  Wiener Index and Eccentricity of a Graph*, arXiv:2103.02307 (2021) (source licensed under CC
  BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Total Eccentricity and Eccentric Connectivity -/

section Invariants

variable {V W : Type*}

/-- The *total eccentricity* $\varepsilon(G) = \sum_{v \in V} \varepsilon_G(v)$ of a finite simple
graph `G`, summing the `ℕ`-valued vertex eccentricities `(G.eccent v).toNat` (taking value `0` on
disconnected vertices where `G.eccent v = ⊤`). -/
noncomputable def totalEccentricity (G : SimpleGraph V) [Fintype V] : ℕ :=
  ∑ v : V, (G.eccent v).toNat

/-- Definitional unfolding of `SimpleGraph.totalEccentricity`. -/
theorem totalEccentricity_def (G : SimpleGraph V) [Fintype V] :
    G.totalEccentricity = ∑ v : V, (G.eccent v).toNat := by rfl

/-- On a subsingleton vertex type, every finite simple graph has total eccentricity `0`. -/
theorem totalEccentricity_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V)
    [Fintype V] : G.totalEccentricity = 0 := by
  rw [totalEccentricity_def]
  simp [eccent_eq_zero_of_subsingleton]

/-- The empty simple graph on any finite vertex type has total eccentricity `0`. -/
@[simp, grind =]
theorem totalEccentricity_bot [Fintype V] : (⊥ : SimpleGraph V).totalEccentricity = 0 := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · exact totalEccentricity_eq_zero_of_subsingleton ⊥
  · rw [totalEccentricity_def]
    simp

/-- The complete graph `⊤` on `V` has total eccentricity `|V|` when `2 ≤ |V|` and `0` when
`|V| ≤ 1`. -/
theorem totalEccentricity_top [Fintype V] :
    (⊤ : SimpleGraph V).totalEccentricity = if 1 < Fintype.card V then Fintype.card V else 0 := by
  split_ifs with hcard
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
    rw [totalEccentricity_def]
    simp
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact totalEccentricity_eq_zero_of_subsingleton ⊤

/-- Graph isomorphisms preserve `SimpleGraph.totalEccentricity`. -/
theorem Iso.totalEccentricity_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.totalEccentricity = H.totalEccentricity := by
  rw [totalEccentricity_def, totalEccentricity_def]
  exact Fintype.sum_equiv e.toEquiv (fun v ↦ (G.eccent v).toNat) (fun w ↦ (H.eccent w).toNat)
    fun v ↦ congrArg ENat.toNat (e.eccent_eq v).symm

/-- Every connected finite simple graph on a nontrivial vertex type has strictly positive total
eccentricity. -/
theorem Connected.totalEccentricity_pos [Nontrivial V] [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : 0 < G.totalEccentricity := by
  obtain ⟨u⟩ := hG.nonempty
  have hecc : 0 < (G.eccent u).toNat := by
    have hne0 : G.eccent u ≠ 0 := G.eccent_ne_zero u
    have hnet : G.eccent u ≠ ⊤ := hG.eccent_ne_top u
    have hcoe : (((G.eccent u).toNat : ℕ) : ℕ∞) ≠ 0 := by rwa [hG.coe_toNat_eccent u]
    exact Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hcoe)
  rw [totalEccentricity_def]
  exact lt_of_lt_of_le hecc
    (Finset.single_le_sum (f := fun v ↦ (G.eccent v).toNat) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ u))

/-- Every `d`-self-centered finite graph has total eccentricity `|V| * d`. -/
theorem IsSelfCentered.totalEccentricity_eq [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSelfCentered d) : G.totalEccentricity = Fintype.card V * d := by
  rw [totalEccentricity_def]
  simp [h.eccent_eq]

/-- Exact total eccentricity of `starGraph r` on `Fin n`: `0` for `n ≤ 1`, `2` for `n = 2`, and
`2 * n - 1` for `3 ≤ n`. -/
theorem totalEccentricity_starGraph {n : ℕ} (r : Fin n) :
    (starGraph r).totalEccentricity =
      if n ≤ 1 then 0 else if n = 2 then 2 else 2 * n - 1 := by
  split_ifs with hn1 hn2
  · have : Subsingleton (Fin n) := Fintype.card_le_one_iff_subsingleton.mp (by simpa using hn1)
    exact totalEccentricity_eq_zero_of_subsingleton _
  · have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
    have htop : starGraph r = ⊤ := by
      ext u v
      simp only [starGraph_adj, top_adj]
      refine ⟨And.left, fun huv ↦ ⟨huv, ?_⟩⟩
      have hu := u.isLt; have hv := v.isLt; have hr := r.isLt
      have hne : u.val ≠ v.val := Fin.val_ne_of_ne huv
      by_cases h1 : u.val = r.val
      · exact Or.inl (Fin.ext h1)
      · exact Or.inr (Fin.ext (by omega))
    rw [htop, totalEccentricity_top, Fintype.card_fin]
    split_ifs <;> omega
  · have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
    have hex : ∃ u v : Fin n, u ≠ r ∧ v ≠ r ∧ u ≠ v := by
      obtain ⟨a, har⟩ := exists_ne r
      obtain ⟨b, hba, hbr⟩ : ∃ b : Fin n, b ≠ a ∧ b ≠ r := by
        have hlt : ({r, a} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
          rw [Finset.card_pair har.symm, Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨b, -, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
        exact ⟨b, hb.2, hb.1⟩
      exact ⟨a, b, har, hbr, hba.symm⟩
    have hecc : ∀ v : Fin n, ((starGraph r).eccent v).toNat = if v = r then 1 else 2 := by
      intro v
      split_ifs with hvr
      · subst hvr
        rw [isUniversal_starGraph_self.eccent_eq_one, ENat.toNat_one]
      · apply le_antisymm
        · have hle : (starGraph r).eccent v ≤ 2 := by
            rw [eccent_le_iff]
            intro w
            rcases eq_or_ne v w with rfl | hvw
            · simp
            · rcases eq_or_ne w r with rfl | hwr
              · exact (edist_eq_one_iff_adj.mpr (starGraph_center_adj' (Ne.symm hvr))).le.trans
                  one_le_two
              · have hvr1 : (starGraph r).edist v r = 1 :=
                  edist_eq_one_iff_adj.mpr (starGraph_center_adj' (Ne.symm hvr))
                have hrw1 : (starGraph r).edist r w = 1 :=
                  edist_eq_one_iff_adj.mpr (starGraph_center_adj (Ne.symm hwr))
                calc (starGraph r).edist v w
                    ≤ (starGraph r).edist v r + (starGraph r).edist r w :=
                      (starGraph r).edist_triangle
                  _ = 1 + 1 := by rw [hvr1, hrw1]
                  _ = 2 := rfl
          exact ENat.toNat_le_toNat hle (by decide)
        · obtain ⟨u, v', hur, hvr', huv'⟩ := hex
          obtain ⟨w, hwr, hvw⟩ : ∃ w : Fin n, w ≠ r ∧ w ≠ v := by
            by_cases hvu : v = u
            · exact ⟨v', hvr', hvu ▸ huv'.symm⟩
            · exact ⟨u, hur, Ne.symm hvu⟩
          have hd : (starGraph r).dist v w = 2 := by
            have hed : (starGraph r).edist v w = 2 := by
              rw [edist_eq_two_iff]
              refine ⟨hvw.symm, ?_, ⟨r, ?_⟩⟩
              · simp [starGraph_adj, hvr, hwr]
              · simp [mem_commonNeighbors, starGraph_adj, hvr, hwr]
            rw [dist, hed]; rfl
          rw [← hd]
          exact (connected_starGraph r).dist_le_toNat_eccent v w
    rw [totalEccentricity_def]
    simp only [hecc, Finset.sum_ite, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_singleton, smul_eq_mul, mul_one]
    have hfilt : (Finset.univ.filter fun x : Fin n ↦ ¬ x = r) = Finset.univ.erase r := by
      ext x; simp
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
    omega

/-- Exact total eccentricity of the path graph `pathGraph n`: equals
`∑ i : Fin n, max i (n - 1 - i)`. -/
theorem totalEccentricity_pathGraph (n : ℕ) :
    (pathGraph n).totalEccentricity = ∑ i : Fin n, max i.val (n - 1 - i.val) := by
  rw [totalEccentricity_def]
  simp [eccent_pathGraph]

/-- Exact total eccentricity of the cycle graph `cycleGraph n`: equals `n * (n / 2)`. -/
theorem totalEccentricity_cycleGraph (n : ℕ) :
    (cycleGraph n).totalEccentricity = n * (n / 2) := by
  simpa using (isSelfCentered_cycleGraph n).totalEccentricity_eq

/-- On nontrivial finite parts `α` and `β`, `completeBipartiteGraph α β` has total eccentricity
`2 * (|α| + |β|)`. -/
theorem totalEccentricity_completeBipartiteGraph (α β : Type*) [Fintype α] [Fintype β]
    [Nontrivial α] [Nontrivial β] :
    (completeBipartiteGraph α β).totalEccentricity = 2 * (Fintype.card α + Fintype.card β) := by
  rw [(isSelfCentered_completeBipartiteGraph (α := α) (β := β)).totalEccentricity_eq,
    Fintype.card_sum]
  ring

/-- The *eccentric connectivity index* $\xi^c(G) = \sum_{v \in V} \deg_G(v)\,\varepsilon_G(v)$ of a
finite simple graph `G`. -/
noncomputable def eccentricConnectivity (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℕ :=
  ∑ v : V, G.degree v * (G.eccent v).toNat

/-- Definitional unfolding of `SimpleGraph.eccentricConnectivity`. -/
theorem eccentricConnectivity_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.eccentricConnectivity = ∑ v : V, G.degree v * (G.eccent v).toNat := by rfl

/-- On a subsingleton vertex type, every finite simple graph has eccentric connectivity `0`. -/
theorem eccentricConnectivity_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] : G.eccentricConnectivity = 0 := by
  rw [eccentricConnectivity_def]
  simp [eccent_eq_zero_of_subsingleton]

/-- The empty simple graph on any finite vertex type has eccentric connectivity `0`. -/
@[simp, grind =]
theorem eccentricConnectivity_bot [Fintype V] [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).eccentricConnectivity = 0 := by
  rw [eccentricConnectivity_def]
  simp

/-- The complete graph `⊤` on `V` has eccentric connectivity `|V| * (|V| - 1)`. -/
theorem eccentricConnectivity_top [Fintype V] [DecidableRel (⊤ : SimpleGraph V).Adj] :
    (⊤ : SimpleGraph V).eccentricConnectivity = Fintype.card V * (Fintype.card V - 1) := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have hle : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    rw [eccentricConnectivity_eq_zero_of_subsingleton]
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
    · simp [h0]
    · have h1 : Fintype.card V = 1 := by omega
      simp [h1]
  · rw [eccentricConnectivity_def]
    have hdeg : ∀ v : V, (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := fun v ↦
      (degree_eq_card_sub_one ⊤ v).mpr fun _ hne ↦ hne
    have hecc : ∀ v : V, ((⊤ : SimpleGraph V).eccent v).toNat = 1 := fun v ↦ by
      rw [IsUniversal.eccent_eq_one (fun _ hne ↦ hne), ENat.toNat_one]
    simp only [hdeg, hecc, mul_one, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Graph isomorphisms preserve `SimpleGraph.eccentricConnectivity`. -/
theorem Iso.eccentricConnectivity_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.eccentricConnectivity = H.eccentricConnectivity := by
  rw [eccentricConnectivity_def, eccentricConnectivity_def]
  refine Fintype.sum_equiv e.toEquiv (fun v ↦ G.degree v * (G.eccent v).toNat)
    (fun w ↦ H.degree w * (H.eccent w).toNat) fun v ↦ ?_
  change G.degree v * (G.eccent v).toNat = H.degree (e v) * (H.eccent (e v)).toNat
  rw [e.degree_eq v, congrArg ENat.toNat (e.eccent_eq v)]

/-- In a `d`-self-centered finite simple graph, `ξ^c(G) = 2 * |E(G)| * d`. -/
theorem IsSelfCentered.eccentricConnectivity_eq_two_mul_card_edgeFinset_mul [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (h : G.IsSelfCentered d) :
    G.eccentricConnectivity = 2 * #G.edgeFinset * d := by
  rw [eccentricConnectivity_def]
  simp_rw [h.eccent_eq, ENat.toNat_natCast]
  rw [← Finset.sum_mul, G.sum_degrees_eq_twice_card_edges]

/-- For `3 ≤ n`, the cycle graph `cycleGraph n` has eccentric connectivity `2 * n * (n / 2)`. -/
theorem eccentricConnectivity_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).eccentricConnectivity = 2 * n * (n / 2) := by
  rw [eccentricConnectivity_def]
  have hecc : ∀ i : Fin n, ((cycleGraph n).eccent i).toNat = n / 2 := fun i ↦ by
    rw [eccent_cycleGraph, ENat.toNat_natCast]
  have hdeg : ∀ i : Fin n, (cycleGraph n).degree i = 2 := fun i ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact cycleGraph_degree_three_le (n := m) (v := i)
  simp only [hecc, hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

end Invariants

/-! ### 2. Line-Graph Distances and Buckley's Formula for Trees -/

section BuckleyLineGraph

variable {V : Type*} {G : SimpleGraph V}

private lemma exists_edge_endpoints (e : G.edgeSet) :
    ∃ p : V × V, s(p.1, p.2) = e.val ∧ G.Adj p.1 p.2 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ a b => exact ⟨(a, b), rfl, he⟩

private noncomputable def edgeEndpoints (e : G.edgeSet) : {p : V × V // G.Adj p.1 p.2} :=
  ⟨(exists_edge_endpoints e).choose, (exists_edge_endpoints e).choose_spec.2⟩

private lemma edgeEndpoints_eq (e : G.edgeSet) :
    s((edgeEndpoints e).val.1, (edgeEndpoints e).val.2) = e.val :=
  (exists_edge_endpoints e).choose_spec.1

private lemma edgeEndpoints_fst_mem (e : G.edgeSet) : (edgeEndpoints e).val.1 ∈
    (e.val : Sym2 V) := by
  rw [← edgeEndpoints_eq e]; exact Sym2.mem_mk_left _ _

private lemma exists_lineGraph_walk_of_walk :
    ∀ {a b : V} (p : G.Walk a b) (f₁ f₂ : G.edgeSet),
      a ∈ (f₁.val : Sym2 V) → b ∈ (f₂.val : Sym2 V) →
      ∃ q : G.lineGraph.Walk f₁ f₂, q.length ≤ p.length + 1
  | a, _, .nil, f₁, f₂, ha, hb => by
    by_cases hEq : f₁ = f₂
    · subst hEq; exact ⟨.nil, by simp⟩
    · exact ⟨(lineGraph_adj_iff_exists.mpr ⟨hEq, a, ha, hb⟩).toWalk, by simp⟩
  | a, _, .cons (v := y) hay r, f₁, f₂, ha, hb => by
    let exy : G.edgeSet := ⟨s(a, y), hay⟩
    obtain ⟨q, hq⟩ := exists_lineGraph_walk_of_walk r exy f₂ (Sym2.mem_mk_right a y) hb
    by_cases hEq : f₁ = exy
    · rw [hEq]
      exact ⟨q, by rw [Walk.length_cons]; omega⟩
    · have hadj : G.lineGraph.Adj f₁ exy :=
        lineGraph_adj_iff_exists.mpr ⟨hEq, a, ha, Sym2.mem_mk_left a y⟩
      exact ⟨.cons hadj q, by rw [Walk.length_cons, Walk.length_cons]; omega⟩

private lemma lineGraph_connected_of_connected (hG : G.Connected) [Nonempty G.edgeSet] :
    G.lineGraph.Connected := by
  refine (connected_iff _).mpr ⟨fun f₁ f₂ ↦ ?_, inferInstance⟩
  obtain ⟨p⟩ := hG (edgeEndpoints f₁).val.1 (edgeEndpoints f₂).val.1
  obtain ⟨q, _⟩ :=
    exists_lineGraph_walk_of_walk p f₁ f₂ (edgeEndpoints_fst_mem f₁) (edgeEndpoints_fst_mem f₂)
  exact ⟨q⟩

private lemma exists_walk_le_of_lineGraph_walk :
    ∀ {f₁ f₂ : G.edgeSet} (q : G.lineGraph.Walk f₁ f₂),
      f₁ ≠ f₂ →
      ∃ (a b : V) (p : G.Walk a b), a ∈ (f₁.val : Sym2 V) ∧ b ∈ (f₂.val : Sym2 V) ∧
        p.length + 1 ≤ q.length
  | _, _, .nil, hne => (hne rfl).elim
  | f₁, f₂, .cons (v := g) hadj q, _ => by
    obtain ⟨_, x, hxf₁, hxg⟩ := lineGraph_adj_iff_exists.mp hadj
    by_cases hgf₂ : g = f₂
    · subst hgf₂
      exact ⟨x, x, .nil, hxf₁, hxg, by simp⟩
    · obtain ⟨a, b, p, hag, hbf₂, hlen⟩ := exists_walk_le_of_lineGraph_walk q hgf₂
      rcases eq_or_ne x a with rfl | hne
      · refine ⟨x, b, p, hxf₁, hbf₂, ?_⟩
        rw [Walk.length_cons]
        omega
      · have hga : g.val = s(x, a) := (Sym2.mem_and_mem_iff hne).mp ⟨hxg, hag⟩
        have hadjG : G.Adj x a := by
          rw [← mem_edgeSet, ← hga]; exact g.property
        refine ⟨x, b, .cons hadjG p, hxf₁, hbf₂, ?_⟩
        rw [Walk.length_cons, Walk.length_cons]
        omega

/-- **Line-graph distance formula**: in any connected simple graph `G`, the shortest-path distance
between two distinct edges `e₁ ≠ e₂` in `G.lineGraph` equals `1` plus the minimum `G`-distance
between an endpoint of `e₁` and an endpoint of `e₂`. -/
theorem Connected.dist_lineGraph_eq (hG : G.Connected) {e₁ e₂ : G.edgeSet} (hne : e₁ ≠ e₂) :
    G.lineGraph.dist e₁ e₂ =
      1 + sInf {d : ℕ | ∃ a ∈ (e₁.val : Sym2 V), ∃ b ∈ (e₂.val : Sym2 V), G.dist a b = d} := by
  let S : Set ℕ := {d : ℕ | ∃ a ∈ (e₁.val : Sym2 V), ∃ b ∈ (e₂.val : Sym2 V), G.dist a b = d}
  have hSne : S.Nonempty := ⟨G.dist (edgeEndpoints e₁).val.1 (edgeEndpoints e₂).val.1,
    (edgeEndpoints e₁).val.1, edgeEndpoints_fst_mem e₁,
    (edgeEndpoints e₂).val.1, edgeEndpoints_fst_mem e₂, rfl⟩
  have hconnL : G.lineGraph.Connected := by
    have : Nonempty G.edgeSet := ⟨e₁⟩
    exact lineGraph_connected_of_connected hG
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha, b, hb, hd⟩ := Nat.sInf_mem hSne
    obtain ⟨p, hp⟩ := (hG a b).exists_walk_length_eq_dist
    obtain ⟨q, hq⟩ := exists_lineGraph_walk_of_walk p e₁ e₂ ha hb
    have hle : G.lineGraph.dist e₁ e₂ ≤ q.length := dist_le q
    change G.lineGraph.dist e₁ e₂ ≤ 1 + sInf S
    omega
  · obtain ⟨q, hq⟩ := (hconnL e₁ e₂).exists_walk_length_eq_dist
    obtain ⟨a, b, p, ha, hb, hlen⟩ := exists_walk_le_of_lineGraph_walk q hne
    have hdp : G.dist a b ≤ p.length := dist_le p
    have hmem : G.dist a b ∈ S := ⟨a, ha, b, hb, rfl⟩
    have hinf : sInf S ≤ G.dist a b := Nat.sInf_le hmem
    change 1 + sInf S ≤ G.lineGraph.dist e₁ e₂
    omega

private lemma IsTree.dist_lineGraph_leafEdge_eq {T : SimpleGraph V} (hT : T.IsTree)
    {ℓ u : V} (hℓu : T.Adj ℓ u) (huniq : ∀ w, T.Adj ℓ w → w = u) {x y : V} (hxy : T.Adj x y)
    (hx : x ≠ ℓ) (hy : y ≠ ℓ) :
    T.lineGraph.dist ⟨s(ℓ, u), hℓu⟩ ⟨s(x, y), hxy⟩ = 1 + min (T.dist u x) (T.dist u y) := by
  have hne : (⟨s(ℓ, u), hℓu⟩ : T.edgeSet) ≠ ⟨s(x, y), hxy⟩ := by
    intro h
    have heq := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hx rfl
    · exact hy rfl
  rw [hT.connected.dist_lineGraph_eq hne]
  congr 1
  have hbr : T.IsBridge s(ℓ, u) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hℓu
  have hnot_x : x ∉ T.bridgeReachSet ℓ u := by
    intro hmem
    obtain ⟨p⟩ := mem_bridgeReachSet.mp hmem
    cases p with
    | nil => exact hx rfl
    | @cons _ w _ hadj _ =>
      obtain ⟨hℓw, hne_e⟩ := deleteEdges_adj.mp hadj
      have hwu : w = u := huniq w hℓw
      subst hwu
      exact hne_e rfl
  have hnot_y : y ∉ T.bridgeReachSet ℓ u := by
    intro hmem
    obtain ⟨p⟩ := mem_bridgeReachSet.mp hmem
    cases p with
    | nil => exact hy rfl
    | @cons _ w _ hadj _ =>
      obtain ⟨hℓw, hne_e⟩ := deleteEdges_adj.mp hadj
      have hwu : w = u := huniq w hℓw
      subst hwu
      exact hne_e rfl
  have hux : x ∈ T.bridgeReachSet u ℓ :=
    (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr x).mpr hnot_x
  have huy : y ∈ T.bridgeReachSet u ℓ :=
    (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr y).mpr hnot_y
  have hℓx : T.dist ℓ x = 1 + T.dist u x := by
    have hd := hbr.dist_eq_add_one_add_of_adj hℓu (T.self_mem_bridgeReachSet ℓ u) hux
    rw [dist_self, zero_add] at hd
    exact hd
  have hℓy : T.dist ℓ y = 1 + T.dist u y := by
    have hd := hbr.dist_eq_add_one_add_of_adj hℓu (T.self_mem_bridgeReachSet ℓ u) huy
    rw [dist_self, zero_add] at hd
    exact hd
  let S : Set ℕ :=
    {d : ℕ | ∃ a ∈ (s(ℓ, u) : Sym2 V), ∃ b ∈ (s(x, y) : Sym2 V), T.dist a b = d}
  have hSne : S.Nonempty := ⟨T.dist u x, u, Sym2.mem_mk_right ℓ u, x, Sym2.mem_mk_left x y, rfl⟩
  refine le_antisymm ?_ ?_
  · apply Nat.sInf_le
    rcases le_total (T.dist u x) (T.dist u y) with hle | hle
    · rw [min_eq_left hle]
      exact ⟨u, Sym2.mem_mk_right ℓ u, x, Sym2.mem_mk_left x y, rfl⟩
    · rw [min_eq_right hle]
      exact ⟨u, Sym2.mem_mk_right ℓ u, y, Sym2.mem_mk_right x y, rfl⟩
  · refine le_csInf hSne ?_
    rintro d ⟨a, ha, b, hb, rfl⟩
    rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with rfl | rfl
    · rw [hℓx]; omega
    · rw [hℓy]; omega
    · exact min_le_left _ _
    · exact min_le_right _ _

private lemma IsTree.sum_min_dist_edgeSet_eq_transmission [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) [Fintype T.edgeSet] (o : V) :
    (∑ e : T.edgeSet, sInf {d : ℕ | ∃ a ∈ (e.val : Sym2 V), T.dist o a = d}) +
      Fintype.card T.edgeSet = T.transmission o := by
  classical
  have hmin_child : ∀ {p c : V} (hpc : hT.IsChild o p c),
      sInf {d : ℕ | ∃ a ∈ (s(p, c) : Sym2 V), T.dist o a = d} + 1 = T.dist o c := by
    intro p c hpc
    have hd : T.dist o c = T.dist o p + 1 := (hT.isChild_iff_adj_and_dist_eq.mp hpc).2
    let S : Set ℕ := {d : ℕ | ∃ a ∈ (s(p, c) : Sym2 V), T.dist o a = d}
    have hSne : S.Nonempty := ⟨T.dist o p, p, Sym2.mem_mk_left p c, rfl⟩
    have hinf : sInf S = T.dist o p := by
      refine le_antisymm (Nat.sInf_le ⟨p, Sym2.mem_mk_left p c, rfl⟩) (le_csInf hSne ?_)
      rintro d ⟨a, ha, rfl⟩
      rcases Sym2.mem_iff.mp ha with rfl | rfl
      · exact le_rfl
      · omega
    rw [hinf]; omega
  let childEquiv : {v : V // v ≠ o} ≃ T.edgeSet :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨s(hT.treeParent o v, v), hT.adj_treeParent hv⟩
      invFun := fun e ↦
        if h : hT.IsChild o (edgeEndpoints e).val.1 (edgeEndpoints e).val.2 then
          ⟨(edgeEndpoints e).val.2, fun heq ↦ by
            have hd := (hT.isChild_iff_adj_and_dist_eq.mp h).2
            rw [heq, dist_self] at hd; omega⟩
        else
          ⟨(edgeEndpoints e).val.1, fun heq ↦ by
            rcases (hT.adj_iff_isChild_or_isChild (o :=
                o)).mp (edgeEndpoints e).property with hc1 | hc2
            · exact h hc1
            · have hd := (hT.isChild_iff_adj_and_dist_eq.mp hc2).2
              rw [heq, dist_self] at hd; omega⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        have hc : hT.IsChild o (hT.treeParent o v) v := hT.isChild_treeParent hv
        set e : T.edgeSet := ⟨s(hT.treeParent o v, v), hc.1⟩
        have hout : s((edgeEndpoints e).val.1, (edgeEndpoints e).val.2) = s(hT.treeParent o v, v) :=
          edgeEndpoints_eq e
        rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hc' : hT.IsChild o (edgeEndpoints e).val.1 (edgeEndpoints e).val.2 := by rwa [h1, h2]
          dsimp only
          split_ifs with h_if
          · exact Subtype.ext h2
          · exact (h_if hc').elim
        · have hc' : ¬ hT.IsChild o (edgeEndpoints e).val.1 (edgeEndpoints e).val.2 := by
            rw [h1, h2]; intro hrev
            have hd1 := (hT.isChild_iff_adj_and_dist_eq.mp hc).2
            have hd2 := (hT.isChild_iff_adj_and_dist_eq.mp hrev).2
            omega
          dsimp only
          split_ifs with h_if
          · exact (hc' h_if).elim
          · exact Subtype.ext h1
      right_inv := fun e ↦ by
        rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp (edgeEndpoints e).property with hc1 | hc2
        · have hc1_ne : (edgeEndpoints e).val.2 ≠ o := fun heq ↦ by
            have hd := (hT.isChild_iff_adj_and_dist_eq.mp hc1).2
            rw [heq, dist_self] at hd; omega
          dsimp only
          split_ifs
          apply Subtype.ext
          dsimp only
          rw [(hT.treeParent_eq_iff (o := o) hc1_ne).mpr hc1, edgeEndpoints_eq e]
        · have hnc1 : ¬ hT.IsChild o (edgeEndpoints e).val.1 (edgeEndpoints e).val.2 := by
            intro hrev
            have hd1 := (hT.isChild_iff_adj_and_dist_eq.mp hc2).2
            have hd2 := (hT.isChild_iff_adj_and_dist_eq.mp hrev).2
            omega
          have hc2_ne : (edgeEndpoints e).val.1 ≠ o := fun heq ↦ by
            have hd := (hT.isChild_iff_adj_and_dist_eq.mp hc2).2
            rw [heq, dist_self] at hd; omega
          dsimp only
          split_ifs
          apply Subtype.ext
          dsimp only
          rw [(hT.treeParent_eq_iff (o := o) hc2_ne).mpr hc2, Sym2.eq_swap,
            edgeEndpoints_eq e] }
  have hsum_eq :
      (∑ e : T.edgeSet, sInf {d : ℕ | ∃ a ∈ (e.val : Sym2 V), T.dist o a = d}) +
        Fintype.card T.edgeSet =
      ∑ x : {v : V // v ≠ o}, T.dist o x.val := by
    have hcard_sum : Fintype.card {v : V // v ≠ o} = ∑ _x : {v : V // v ≠ o}, 1 := by simp
    rw [← Fintype.sum_equiv childEquiv
      (fun x ↦ sInf {d : ℕ | ∃ a ∈ ((childEquiv x).val : Sym2 V), T.dist o a = d})
      (fun e ↦ sInf {d : ℕ | ∃ a ∈ (e.val : Sym2 V), T.dist o a = d}) (fun _ ↦ rfl),
      ← Fintype.card_congr childEquiv, hcard_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨v, hv⟩ _ ↦ ?_
    exact hmin_child (hT.isChild_treeParent hv)
  rw [hsum_eq, transmission_def, ← Finset.add_sum_erase Finset.univ (fun v ↦ T.dist o v)
    (Finset.mem_univ o), dist_self, zero_add]
  refine Finset.sum_bij (fun (x : {v : V // v ≠ o}) _ ↦ x.val)
    (fun x _ ↦ Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ x.val⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma IsTree.wienerIndex_eq_wienerIndex_lineGraph_add_choose_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {T : SimpleGraph V} [Fintype T.edgeSet],
      Fintype.card V = n → T.IsTree →
      T.wienerIndex = T.lineGraph.wienerIndex + n.choose 2
  | 0, V, _, T, _, hcard, hT => by
    have hV : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    exact False.elim (hT.connected.nonempty.elim fun x ↦ hV.elim x)
  | 1, V, _, T, _, hcard, _ => by
    have hsubV : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hsubE : Subsingleton T.edgeSet := ⟨fun e₁ _ ↦ False.elim <| by
      rcases e₁ with ⟨e₁, he₁⟩
      obtain ⟨⟨a, b⟩, rfl⟩ := Sym2.mk_surjective e₁
      exact he₁.ne (hsubV.elim a b)⟩
    rw [T.wienerIndex_eq_zero_of_subsingleton, T.lineGraph.wienerIndex_eq_zero_of_subsingleton]
    simp
  | 2, V, _, T, _, hcard, hT => by
    classical
    obtain ⟨a, b, hab_ne⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
    have hab : T.Adj a b := by
      obtain ⟨p⟩ := hT.connected a b
      cases p with
      | nil => exact (hab_ne rfl).elim
      | @cons _ c _ hac q =>
        have hca : c ≠ a := hac.ne.symm
        have hcb : c = b := by
          by_contra hcb
          have h3 : ({a, b, c} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
          rw [Finset.card_insert_of_notMem (by simp [hab_ne, hca.symm]),
            Finset.card_pair (Ne.symm hcb)] at h3
          omega
        rwa [← hcb]
    have hsubE : Subsingleton T.edgeSet := ⟨fun e₁ e₂ ↦ by
      have hall : ∀ e : T.edgeSet, e = ⟨s(a, b), hab⟩ := by
        rintro ⟨e, hxy⟩
        induction e using Sym2.ind with | _ x y =>
          have hx : x = a ∨ x = b := by
            by_contra! h
            have h3 : ({a, b, x} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
            rw [Finset.card_insert_of_notMem (by simp [hab_ne, Ne.symm h.1]),
              Finset.card_pair (Ne.symm h.2)] at h3
            omega
          have hy : y = a ∨ y = b := by
            by_contra! h
            have h3 : ({a, b, y} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
            rw [Finset.card_insert_of_notMem (by simp [hab_ne, Ne.symm h.1]),
              Finset.card_pair (Ne.symm h.2)] at h3
            omega
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (hxy.ne rfl).elim
          · rfl
          · exact Subtype.ext Sym2.eq_swap
          · exact (hxy.ne rfl).elim
      exact (hall e₁).trans (hall e₂).symm⟩
    have h2w : 2 * T.wienerIndex = 2 := by
      rw [T.two_mul_wienerIndex]
      have huniv : (Finset.univ : Finset V) = {a, b} := by
        refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
        rw [Finset.card_pair hab_ne, Finset.card_univ]; omega
      rw [huniv, Finset.sum_pair hab_ne, transmission_def, transmission_def, huniv,
        Finset.sum_pair hab_ne, Finset.sum_pair hab_ne, dist_self, dist_self,
        dist_eq_one_iff_adj.mpr hab, dist_eq_one_iff_adj.mpr hab.symm]
      omega
    rw [T.lineGraph.wienerIndex_eq_zero_of_subsingleton]
    have hw : T.wienerIndex = 1 := by omega
    rw [hw]
    decide
  | m + 3, V, _, T, _, hcard, hT => by
    classical
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hpos_deg : ∀ v : V, 1 ≤ T.degree v := fun v ↦ by
      obtain ⟨w, hw⟩ := exists_ne v
      obtain ⟨p⟩ := hT.connected v w
      rw [← T.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr
        ⟨p.snd, (mem_neighborFinset ..).mpr (p.adj_snd (Walk.not_nil_of_ne hw.symm))⟩
    have hex_leaf : ∃ ℓ : V, T.degree ℓ = 1 := by
      by_contra! hall
      have hge2 : ∀ v : V, 2 ≤ T.degree v := fun v ↦ by
        have h1 := hpos_deg v; have h2 := hall v; omega
      have hsum : ∑ v : V, T.degree v = 2 * #T.edgeFinset := by
        convert T.sum_degrees_eq_twice_card_edges
      have hedge : #T.edgeFinset + 1 = m + 3 := by rw [← hcard]; exact hT.card_edgeFinset
      have hle : ∑ _v : V, 2 ≤ ∑ v : V, T.degree v := Finset.sum_le_sum fun v _ ↦ hge2 v
      rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul] at hle
      omega
    obtain ⟨ℓ, hdeg_ℓ⟩ := hex_leaf
    obtain ⟨u, hℓu, huniq_u⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_ℓ
    have hu_ne_ℓ : u ≠ ℓ := hℓu.ne.symm
    let V' := ↥({ℓ}ᶜ : Set V)
    let T' : SimpleGraph V' := T.induce ({ℓ}ᶜ : Set V)
    have hbr : T.IsBridge s(ℓ, u) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hℓu
    have hbr_side : T.bridgeReachSet ℓ u = {ℓ} := by
      ext x
      simp only [mem_bridgeReachSet, Set.mem_singleton_iff]
      refine ⟨fun hr ↦ ?_, fun h ↦ h ▸ .rfl⟩
      obtain ⟨p⟩ := hr
      cases p with
      | nil => rfl
      | @cons _ w _ hadj _ =>
        obtain ⟨hℓw, hne_e⟩ := deleteEdges_adj.mp hadj
        have hwu : w = u := huniq_u w hℓw
        subst hwu
        exact (hne_e rfl).elim
    have hbr_compl : T.bridgeReachSet u ℓ = ({ℓ}ᶜ : Set V) := by
      rw [← (hT.connected.preconnected.compl_bridgeReachSet hbr), hbr_side]
    have hT' : T'.IsTree := by
      have htree_br : (T.induce (T.bridgeReachSet u ℓ)).IsTree :=
        ⟨T.connected_induce_bridgeReachSet u ℓ, hT.isAcyclic.induce _⟩
      have hiso : T.induce (T.bridgeReachSet u ℓ) ≃g T' :=
        { toEquiv := Equiv.subtypeEquivRight fun x ↦ by rw [hbr_compl]
          map_rel_iff' := Iff.rfl }
      exact hiso.isTree_iff.mp htree_br
    have hcard' : Fintype.card V' = m + 2 := by
      have h1 : Fintype.card {x : V // ¬ x = ℓ} = Fintype.card V - Fintype.card {x : V // x = ℓ} :=
        Fintype.card_subtype_compl (fun x : V ↦ x = ℓ)
      have h2 : Fintype.card {x : V // x = ℓ} = 1 := Fintype.card_unique
      change Fintype.card {x : V // ¬ x = ℓ} = m + 2
      omega
    let u' : V' := ⟨u, Set.mem_compl_singleton_iff.mpr hu_ne_ℓ⟩
    have hdist_T' : ∀ x y : V', T'.dist x y = T.dist x.val y.val := by
      intro x y
      have hx : x.val ∈ T.bridgeReachSet u ℓ := by rw [hbr_compl]; exact x.property
      have hy : y.val ∈ T.bridgeReachSet u ℓ := by rw [hbr_compl]; exact y.property
      have hbr' : T.IsBridge s(u, ℓ) := by rwa [Sym2.eq_swap]
      let hiso : T.induce (T.bridgeReachSet u ℓ) ≃g T' :=
        { toEquiv := Equiv.subtypeEquivRight fun z ↦ by rw [hbr_compl]
          map_rel_iff' := Iff.rfl }
      have hx_eq : x = hiso ⟨x.val, hx⟩ := by ext; rfl
      have hy_eq : y = hiso ⟨y.val, hy⟩ := by ext; rfl
      calc T'.dist x y = T'.dist (hiso ⟨x.val, hx⟩) (hiso ⟨y.val, hy⟩) := by rw [← hx_eq, ← hy_eq]
        _ = (T.induce (T.bridgeReachSet u ℓ)).dist ⟨x.val, hx⟩ ⟨y.val, hy⟩ := hiso.dist_eq _ _
        _ = T.dist x.val y.val := hbr'.dist_induce_bridgeReachSet ⟨x.val, hx⟩ ⟨y.val, hy⟩
    have hdist_ℓ : ∀ x : V', T.dist ℓ x.val = 1 + T'.dist u' x := by
      intro x
      have hx : x.val ∈ T.bridgeReachSet u ℓ := by rw [hbr_compl]; exact x.property
      have hd := hbr.dist_eq_add_one_add_of_adj hℓu (T.self_mem_bridgeReachSet ℓ u) hx
      rw [dist_self, zero_add] at hd
      rw [hd, hdist_T']
    -- Step 1: Wiener index recursion `W(T) = W(T') + (m + 2) + Tr_{T'}(u')`
    have hW_step : T.wienerIndex = T'.wienerIndex + (m + 2) + T'.transmission u' := by
      have htr_ℓ : T.transmission ℓ = (m + 2) + T'.transmission u' := by
        rw [transmission_def, ← Finset.add_sum_erase Finset.univ (fun v ↦ T.dist ℓ v)
          (Finset.mem_univ ℓ), dist_self, zero_add]
        have hsum_c : ∑ v ∈ Finset.univ.erase ℓ, T.dist ℓ v =
            ∑ x : V', (1 + T'.dist u' x) := by
          refine Finset.sum_bij (fun (v : V) (hv : v ∈ Finset.univ.erase ℓ) ↦
              (⟨v, (Finset.mem_erase.mp hv).1⟩ : V'))
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun x _ ↦ ⟨x.val, Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ x.val⟩, rfl⟩)
            (fun v hv ↦ hdist_ℓ ⟨v, (Finset.mem_erase.mp hv).1⟩)
        rw [hsum_c, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard',
          smul_eq_mul, mul_one, ← transmission_def]
      have htr_other : ∀ x : V', T.transmission x.val = T'.transmission x + (1 + T'.dist u' x) := by
        intro x
        rw [transmission_def, ← Finset.add_sum_erase Finset.univ (fun v ↦ T.dist x.val v)
          (Finset.mem_univ ℓ), dist_comm, hdist_ℓ x, add_comm]
        congr 1
        rw [transmission_def]
        refine Finset.sum_bij (fun (v : V) (hv : v ∈ Finset.univ.erase ℓ) ↦
            (⟨v, (Finset.mem_erase.mp hv).1⟩ : V'))
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun y _ ↦ ⟨y.val, Finset.mem_erase.mpr ⟨y.property, Finset.mem_univ y.val⟩, rfl⟩)
          (fun v hv ↦ (hdist_T' x ⟨v, (Finset.mem_erase.mp hv).1⟩).symm)
      have h2T : 2 * T.wienerIndex = 2 * T'.wienerIndex + 2 * (m + 2) + 2 * T'.transmission u' := by
        rw [T.two_mul_wienerIndex, ← Finset.add_sum_erase Finset.univ T.transmission
          (Finset.mem_univ ℓ), htr_ℓ]
        have hsum_tr : ∑ v ∈ Finset.univ.erase ℓ, T.transmission v =
            ∑ x : V', (T'.transmission x + (1 + T'.dist u' x)) := by
          refine Finset.sum_bij (fun (v : V) (hv : v ∈ Finset.univ.erase ℓ) ↦
              (⟨v, (Finset.mem_erase.mp hv).1⟩ : V'))
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun x _ ↦ ⟨x.val, Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ x.val⟩, rfl⟩)
            (fun v hv ↦ htr_other ⟨v, (Finset.mem_erase.mp hv).1⟩)
        rw [hsum_tr, Finset.sum_add_distrib, Finset.sum_add_distrib, ← T'.two_mul_wienerIndex,
          Finset.sum_const, Finset.card_univ, hcard', smul_eq_mul, mul_one, ← transmission_def]
        ring
      omega
    -- Step 2: Edge equivalence `Option T'.edgeSet ≃ T.edgeSet` and line-graph distance preservation
    let eℓ : T.edgeSet := ⟨s(ℓ, u), hℓu⟩
    let embEdge : T'.edgeSet → T.edgeSet := fun f ↦
      ⟨Sym2.map Subtype.val f.val, by
        rcases f with ⟨e, hxy⟩
        induction e using Sym2.ind with | _ x y => exact hxy⟩
    have hemb_ne : ∀ f : T'.edgeSet, embEdge f ≠ eℓ := by
      rintro ⟨e, _⟩ heq
      induction e using Sym2.ind with | _ x y =>
        have hval := congrArg Subtype.val heq
        rcases Sym2.eq_iff.mp hval with ⟨hx, _⟩ | ⟨_, hy⟩
        · exact x.property hx
        · exact y.property hy
    let edgeEquiv : Option T'.edgeSet ≃ T.edgeSet :=
      { toFun := fun o ↦ Option.elim o eℓ embEdge
        invFun := fun e ↦
          if h : e = eℓ then none
          else some ⟨s(⟨(edgeEndpoints e).val.1, fun h1 ↦ by
              have h2 : (edgeEndpoints e).val.2 = u :=
                huniq_u (edgeEndpoints e).val.2 (h1 ▸ (edgeEndpoints e).property)
              apply h; ext; rw [← edgeEndpoints_eq e, h1, h2]⟩,
            ⟨(edgeEndpoints e).val.2, fun h2 ↦ by
              have h1 : (edgeEndpoints e).val.1 = u :=
                huniq_u (edgeEndpoints e).val.1 (h2 ▸ (edgeEndpoints e).property.symm)
              apply h; ext; rw [← edgeEndpoints_eq e, h1, h2, Sym2.eq_swap]⟩),
            (edgeEndpoints e).property⟩
        left_inv := fun x ↦ by
          cases x with
          | none => simp [eℓ]
          | some f =>
            dsimp only [Option.elim_some]
            split_ifs with h_if
            · exact (hemb_ne f h_if).elim
            · congr 1
              rcases f with ⟨e, hab⟩
              induction e using Sym2.ind with | _ a b =>
                let ep := edgeEndpoints (embEdge ⟨s(a, b), hab⟩)
                have hout : s(ep.val.1, ep.val.2) = s(a.val, b.val) :=
                  edgeEndpoints_eq (embEdge ⟨s(a, b), hab⟩)
                rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · apply Subtype.ext
                  dsimp only
                  rw [Sym2.eq_iff]
                  left
                  exact ⟨Subtype.ext h1, Subtype.ext h2⟩
                · apply Subtype.ext
                  dsimp only
                  rw [Sym2.eq_iff]
                  right
                  exact ⟨Subtype.ext h1, Subtype.ext h2⟩
        right_inv := fun e ↦ by
          by_cases h : e = eℓ
          · subst h; simp
          · dsimp only
            split_ifs
            apply Subtype.ext
            exact edgeEndpoints_eq e }
    have hline_dist_emb : ∀ f₁ f₂ : T'.edgeSet,
        T.lineGraph.dist (embEdge f₁) (embEdge f₂) = T'.lineGraph.dist f₁ f₂ := by
      intro f₁ f₂
      rcases eq_or_ne f₁ f₂ with rfl | hne
      · simp
      · have hne' : embEdge f₁ ≠ embEdge f₂ := fun h ↦ by
          have hopt : (some f₁ : Option T'.edgeSet) = some f₂ :=
            edgeEquiv.injective (by simpa [edgeEquiv] using h)
          exact hne (Option.some.inj hopt)
        rw [hT.connected.dist_lineGraph_eq hne', hT'.connected.dist_lineGraph_eq hne]
        congr 2
        ext d
        rcases f₁ with ⟨e₁, h₁⟩
        rcases f₂ with ⟨e₂, h₂⟩
        induction e₁ using Sym2.ind with | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with | _ a₂ b₂ =>
        simp only [Set.mem_ofPred_eq, embEdge, Sym2.map_mk, Sym2.mem_iff, exists_eq_or_imp,
          exists_eq_left, hdist_T']
    have hline_dist_leaf : ∀ f : T'.edgeSet,
        T.lineGraph.dist eℓ (embEdge f) =
          1 + sInf {d : ℕ | ∃ a ∈ (f.val : Sym2 V'), T'.dist u' a = d} := by
      intro f
      rcases f with ⟨e, hxy⟩
      induction e using Sym2.ind with | _ x y =>
        have hd : T.lineGraph.dist eℓ (embEdge ⟨s(x, y), hxy⟩) =
            1 + min (T.dist u x.val) (T.dist u y.val) :=
          hT.dist_lineGraph_leafEdge_eq hℓu huniq_u hxy x.property y.property
        rw [hd]
        congr 1
        rw [← hdist_T' u' x, ← hdist_T' u' y]
        let S : Set ℕ := {d : ℕ | ∃ a ∈ (s(x, y) : Sym2 V'), T'.dist u' a = d}
        have hSne : S.Nonempty := ⟨T'.dist u' x, x, Sym2.mem_mk_left x y, rfl⟩
        refine le_antisymm ?_ ?_
        · refine le_csInf hSne ?_
          rintro d ⟨a, ha, rfl⟩
          rcases Sym2.mem_iff.mp ha with rfl | rfl
          · exact min_le_left _ _
          · exact min_le_right _ _
        · apply Nat.sInf_le
          rcases le_total (T'.dist u' x) (T'.dist u' y) with hle | hle
          · rw [min_eq_left hle]; exact ⟨x, Sym2.mem_mk_left x y, rfl⟩
          · rw [min_eq_right hle]; exact ⟨y, Sym2.mem_mk_right x y, rfl⟩
    have hcardE' : Fintype.card T'.edgeSet = m + 1 := by
      have h1 := hT'.card_edgeFinset
      rw [edgeFinset_card, hcard'] at h1
      omega
    have hWL_step : T.lineGraph.wienerIndex = T'.lineGraph.wienerIndex + T'.transmission u' := by
      have htr_eℓ : T.lineGraph.transmission eℓ = T'.transmission u' := by
        rw [transmission_def, Fintype.sum_equiv edgeEquiv.symm
          (fun e ↦ T.lineGraph.dist eℓ e)
          (fun x ↦ T.lineGraph.dist eℓ (edgeEquiv x))
          (fun e ↦ by simp), Fintype.sum_option]
        simp only [edgeEquiv, Equiv.coe_fn_mk, Option.elim_none, dist_self, zero_add,
          Option.elim_some]
        calc ∑ f : T'.edgeSet, T.lineGraph.dist eℓ (embEdge f)
            = ∑ f : T'.edgeSet, (1 + sInf {d : ℕ | ∃ a ∈ (f.val : Sym2 V'), T'.dist u' a = d}) :=
              Finset.sum_congr rfl fun f _ ↦ hline_dist_leaf f
          _ = Fintype.card T'.edgeSet +
                ∑ f : T'.edgeSet, sInf {d : ℕ | ∃ a ∈ (f.val : Sym2 V'), T'.dist u' a = d} := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
          _ = T'.transmission u' := by
              rw [add_comm]
              exact hT'.sum_min_dist_edgeSet_eq_transmission u'
      have htr_f : ∀ f : T'.edgeSet,
          T.lineGraph.transmission (embEdge f) =
            T'.lineGraph.transmission f + T.lineGraph.dist eℓ (embEdge f) := by
        intro f
        rw [transmission_def, Fintype.sum_equiv edgeEquiv.symm
          (fun e ↦ T.lineGraph.dist (embEdge f) e)
          (fun x ↦ T.lineGraph.dist (embEdge f) (edgeEquiv x))
          (fun e ↦ by simp), Fintype.sum_option, add_comm]
        simp only [edgeEquiv, Equiv.coe_fn_mk, Option.elim_none, Option.elim_some]
        rw [dist_comm]
        congr 1
        rw [transmission_def]
        exact Finset.sum_congr rfl fun g _ ↦ hline_dist_emb f g
      have hsum_f : ∑ f : T'.edgeSet, T.lineGraph.transmission (embEdge f) =
          (∑ f : T'.edgeSet, T'.lineGraph.transmission f) +
            ∑ f : T'.edgeSet, T.lineGraph.dist eℓ (embEdge f) := by
        calc ∑ f : T'.edgeSet, T.lineGraph.transmission (embEdge f)
            = ∑ f : T'.edgeSet, (T'.lineGraph.transmission f + T.lineGraph.dist eℓ (embEdge f)) :=
              Finset.sum_congr rfl fun f _ ↦ htr_f f
          _ = (∑ f : T'.edgeSet, T'.lineGraph.transmission f) +
                ∑ f : T'.edgeSet, T.lineGraph.dist eℓ (embEdge f) :=
              Finset.sum_add_distrib
      have hsum_dist : ∑ f : T'.edgeSet, T.lineGraph.dist eℓ (embEdge f) = T'.transmission u' := by
        rw [← htr_eℓ, transmission_def, Fintype.sum_equiv edgeEquiv.symm
          (fun e ↦ T.lineGraph.dist eℓ e)
          (fun x ↦ T.lineGraph.dist eℓ (edgeEquiv x))
          (fun e ↦ by simp), Fintype.sum_option]
        simp [edgeEquiv]
      have h2L : 2 * T.lineGraph.wienerIndex =
          2 * T'.lineGraph.wienerIndex + 2 * T'.transmission u' := by
        rw [T.lineGraph.two_mul_wienerIndex, Fintype.sum_equiv edgeEquiv.symm
          T.lineGraph.transmission (fun x ↦ T.lineGraph.transmission (edgeEquiv x))
          (fun e ↦ by simp), Fintype.sum_option]
        simp only [edgeEquiv, Equiv.coe_fn_mk, Option.elim_none, Option.elim_some]
        rw [htr_eℓ, hsum_f, hsum_dist, ← T'.lineGraph.two_mul_wienerIndex]
        omega
      set wL : ℕ := T.lineGraph.wienerIndex
      set wL' : ℕ := T'.lineGraph.wienerIndex
      set tr : ℕ := T'.transmission u'
      change 2 * wL = 2 * wL' + 2 * tr at h2L
      change wL = wL' + tr
      omega
    have hIH := IsTree.wienerIndex_eq_wienerIndex_lineGraph_add_choose_aux (m + 2) hcard' hT'
    have hchoose : (m + 3).choose 2 = (m + 2).choose 2 + (m + 2) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
    set wT : ℕ := T.wienerIndex
    set wT' : ℕ := T'.wienerIndex
    set wL : ℕ := T.lineGraph.wienerIndex
    set wL' : ℕ := T'.lineGraph.wienerIndex
    set tr : ℕ := T'.transmission u'
    change wT = wT' + (m + 2) + tr at hW_step
    change wL = wL' + tr at hWL_step
    change wT' = wL' + (m + 2).choose 2 at hIH
    change wT = wL + (m + 3).choose 2
    omega

/-- **Buckley's theorem**: for every finite tree `T`, the Wiener index of `T` equals the Wiener
index of its line graph `T.lineGraph` plus `|V|.choose 2`. -/
theorem IsTree.wienerIndex_eq_wienerIndex_lineGraph_add_choose [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) [Fintype T.edgeSet] :
    T.wienerIndex = T.lineGraph.wienerIndex + (Fintype.card V).choose 2 :=
  IsTree.wienerIndex_eq_wienerIndex_lineGraph_add_choose_aux (Fintype.card V) rfl hT

end BuckleyLineGraph

/-! ### 3. Open Conjectures on `W(G) - ε(G)` -/

section Conjectures

universe u

/-- **Edge-contraction monotonicity conjecture**: for every finite connected simple graph `G` on
`3 ≤ |V|` vertices and every edge `e ∈ G.edgeSet`, contracting `e` does not increase the
difference `W(G) - ε(G)`. -/
def EdgeContractionDiffConjecture : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (e : G.edgeSet)
    [Fintype (Quotient (edgeSetoid e.val))],
    G.Connected → 3 ≤ Fintype.card V →
      ((G.contractEdge e.val).wienerIndex : ℤ) -
        ((G.contractEdge e.val).totalEccentricity : ℤ) ≤
      (G.wienerIndex : ℤ) - (G.totalEccentricity : ℤ)

/-- Definitional unfolding of `SimpleGraph.EdgeContractionDiffConjecture`. -/
theorem edgeContractionDiffConjecture_def :
    EdgeContractionDiffConjecture.{u} =
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (e : G.edgeSet)
        [Fintype (Quotient (edgeSetoid e.val))],
        G.Connected → 3 ≤ Fintype.card V →
          ((G.contractEdge e.val).wienerIndex : ℤ) -
            ((G.contractEdge e.val).totalEccentricity : ℤ) ≤
          (G.wienerIndex : ℤ) - (G.totalEccentricity : ℤ) := by rfl

@[simp, grind =]
theorem edgeContractionDiffConjecture_iff :
    EdgeContractionDiffConjecture.{u} ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (e : G.edgeSet)
        [Fintype (Quotient (edgeSetoid e.val))],
        G.Connected → 3 ≤ Fintype.card V →
          ((G.contractEdge e.val).wienerIndex : ℤ) -
            ((G.contractEdge e.val).totalEccentricity : ℤ) ≤
          (G.wienerIndex : ℤ) - (G.totalEccentricity : ℤ) := by rfl

/-- **Path-maximality conjecture for `W(G) - ε(G)`**: among all finite connected simple graphs `G`
of order `n` and radius at least `4`, the difference `W(G) - ε(G)` is bounded above by
`⌊n³ / 6 - 3n² / 4 + n / 3 + 1 / 4⌋`, with equality if and only if `G` is isomorphic to
`pathGraph n`. -/
def PathMaxWienerSubTotalEccentricityConjecture : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    G.Connected → (4 : ℕ∞) ≤ G.radius →
      ((G.wienerIndex : ℤ) - (G.totalEccentricity : ℤ) ≤
        ⌊(1 / 6 : ℚ) * (Fintype.card V : ℚ) ^ 3 - (3 / 4 : ℚ) * (Fintype.card V : ℚ) ^ 2 +
          (1 / 3 : ℚ) * (Fintype.card V : ℚ) + (1 / 4 : ℚ)⌋) ∧
      (((G.wienerIndex : ℤ) - (G.totalEccentricity : ℤ) =
          ⌊(1 / 6 : ℚ) * (Fintype.card V : ℚ) ^ 3 - (3 / 4 : ℚ) * (Fintype.card V : ℚ) ^ 2 +
            (1 / 3 : ℚ) * (Fintype.card V : ℚ) + (1 / 4 : ℚ)⌋) ↔
        Nonempty (G ≃g pathGraph (Fintype.card V)))

/-- Definitional unfolding of `SimpleGraph.PathMaxWienerSubTotalEccentricityConjecture`. -/
theorem pathMaxWienerSubTotalEccentricityConjecture_def :
    PathMaxWienerSubTotalEccentricityConjecture.{u} =
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        G.Connected → (4 : ℕ∞) ≤ G.radius →
          ((G.wienerIndex : ℤ) - (G.totalEccentricity : ℤ) ≤
            ⌊(1 / 6 : ℚ) * (Fintype.card V : ℚ) ^ 3 - (3 / 4 : ℚ) * (Fintype.card V : ℚ) ^ 2 +
              (1 / 3 : ℚ) * (Fintype.card V : ℚ) + (1 / 4 : ℚ)⌋) ∧
          (((G.wienerIndex : ℤ) - (G.totalEccentricity : ℤ) =
              ⌊(1 / 6 : ℚ) * (Fintype.card V : ℚ) ^ 3 - (3 / 4 : ℚ) * (Fintype.card V : ℚ) ^ 2 +
                (1 / 3 : ℚ) * (Fintype.card V : ℚ) + (1 / 4 : ℚ)⌋) ↔
            Nonempty (G ≃g pathGraph (Fintype.card V))) := by rfl

@[simp, grind =]
theorem pathMaxWienerSubTotalEccentricityConjecture_iff :
    PathMaxWienerSubTotalEccentricityConjecture.{u} ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        G.Connected → (4 : ℕ∞) ≤ G.radius →
          ((G.wienerIndex : ℤ) - (G.totalEccentricity : ℤ) ≤
            ⌊(1 / 6 : ℚ) * (Fintype.card V : ℚ) ^ 3 - (3 / 4 : ℚ) * (Fintype.card V : ℚ) ^ 2 +
              (1 / 3 : ℚ) * (Fintype.card V : ℚ) + (1 / 4 : ℚ)⌋) ∧
          (((G.wienerIndex : ℤ) - (G.totalEccentricity : ℤ) =
              ⌊(1 / 6 : ℚ) * (Fintype.card V : ℚ) ^ 3 - (3 / 4 : ℚ) * (Fintype.card V : ℚ) ^ 2 +
                (1 / 3 : ℚ) * (Fintype.card V : ℚ) + (1 / 4 : ℚ)⌋) ↔
            Nonempty (G ≃g pathGraph (Fintype.card V))) := by rfl

end Conjectures

end SimpleGraph
