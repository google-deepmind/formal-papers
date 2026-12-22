module

public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

/-!
# Strong Cliques, Strong Chromatic Index, Ore-Degree, and Edge Degree-Diameter Bounds

This module develops the theory of strong cliques, the strong clique index $\omega_s(G)$, the
strong chromatic index $\chi'_s(G)$, subgraph Ore-degree $\sigma_G(H)$, and the edge
degree-diameter extremal function $h_t(\Delta)$ on canonical `SimpleGraph` carriers under standard
Lean axioms:

1. **Strong clique index and strong chromatic index**: `SimpleGraph.strongCliqueIndex` as the
   clique number of $L(G)^{(2)}$ and `SimpleGraph.strongChromaticIndex` as the chromatic number of
   $L(G)^{(2)}$, together with isomorphism invariance, finiteness on finite graphs, and the bound
   $\omega_s(G) \le \chi'_s(G)$.
2. **Strong clique subgraphs and induced-subgraph restriction**:
   `SimpleGraph.Subgraph.IsStrongClique` characterizing subgraphs whose edge sets form cliques in
   $L(G)^{(2)}$, its graph-structural endpoint-sharing/connecting-edge equivalence, canonical
   restriction `SimpleGraph.Subgraph.toInducedSubgraph` to $G[V(H)]$, and attainment of
   $\omega_s(G)$.
3. **Subgraph Ore-degree $\sigma_G(H)$**: `SimpleGraph.Subgraph.oreDegree` measuring the maximum
   ambient degree sum $\deg_G(x) + \deg_G(y)$ over edges $xy \in E(H)$ without decidability
   assumptions, monotonicity under restriction to $G[V(H)]$, and the bound
   $\sigma_G(H) \le 2\Delta$.
4. **Line-graph diameter and the edge degree-diameter function $h_t(\Delta)$**: the equivalence
   between $L(G)^{(t)} = \top$ and $\mathrm{ediam}(L(G)) \le t$ for $t \ge 1$, the elementary
   closed-ball bound $|E(G)| \le 2(\Delta + 1)^t$, the extremal invariant
   `SimpleGraph.edgeDegDiamNum`, and its `IsLeast` characterization.
5. **Canonical open conjectures and the $t = 1$ line-graph clique bound**:
   `SimpleGraph.ErdosNesetrilStrongChromaticConjecture`, `SimpleGraph.StrongCliqueConjecture`,
   `SimpleGraph.FaronPostleBipartiteConjecture`, `SimpleGraph.EdgeDegDiamPowerThreeConjecture`,
   `SimpleGraph.EdgeDegDiamAsymptoticConjecture`, their universe-polymorphic and explicit
   threshold characterizations, the implication from Erdős–Nešetřil to the strong clique
   conjecture, and the exact $t = 1$ upper bound $\omega(L(G)) \le \frac{3}{2}\Delta(G)$.

## Main declarations

* **Strong clique and strong chromatic indices**: `SimpleGraph.strongCliqueIndex`,
  `SimpleGraph.strongCliqueIndex_congr`, `SimpleGraph.strongChromaticIndex`,
  `SimpleGraph.strongChromaticIndex_ne_top`,
  `SimpleGraph.strongCliqueIndex_le_strongChromaticIndex`,
  `SimpleGraph.strongCliqueIndex_le_toNat_strongChromaticIndex`.
* **Strong clique subgraphs and induced restriction**: `SimpleGraph.Subgraph.IsStrongClique`,
  `SimpleGraph.Subgraph.isStrongClique_iff_edist`,
  `SimpleGraph.Subgraph.IsStrongClique.eq_or_adj_of_adj`,
  `SimpleGraph.Subgraph.isStrongClique_of_adj`, `SimpleGraph.Subgraph.toInducedSubgraph`,
  `SimpleGraph.Subgraph.toInducedSubgraphIso`,
  `SimpleGraph.Subgraph.IsStrongClique.toInducedSubgraph`,
  `SimpleGraph.Subgraph.IsStrongClique.ncard_edgeSet_le_strongCliqueIndex`,
  `SimpleGraph.exists_isStrongClique_ncard_edgeSet_eq`.
* **Subgraph Ore-degree**: `SimpleGraph.Subgraph.oreDegree`,
  `SimpleGraph.Subgraph.le_oreDegree_of_adj`, `SimpleGraph.Subgraph.oreDegree_le_iff`,
  `SimpleGraph.Subgraph.two_le_oreDegree_of_nonempty`,
  `SimpleGraph.Subgraph.oreDegree_toInducedSubgraph_le`,
  `SimpleGraph.Subgraph.oreDegree_le_two_mul_maxDegree`.
* **Edge degree-diameter function**: `SimpleGraph.lineGraph_graphPower_eq_top_iff_ediam_le`,
  `SimpleGraph.edgeDegDiamSet`, `SimpleGraph.edgeDegDiamNum`,
  `SimpleGraph.ncard_edgeSet_le_two_mul_add_one_pow`, `SimpleGraph.bddAbove_edgeDegDiamSet`,
  `SimpleGraph.edgeDegDiamNum_le_two_mul_add_one_pow_succ`,
  `SimpleGraph.ncard_edgeSet_add_one_le_edgeDegDiamNum`,
  `SimpleGraph.ncard_edgeSet_add_one_le_edgeDegDiamNum_of_ediam_le`,
  `SimpleGraph.edgeDegDiamNum_mono_right`, `SimpleGraph.isLeast_edgeDegDiamNum`.
* **Open conjectures and $t = 1$ bound**: `SimpleGraph.ErdosNesetrilStrongChromaticConjecture`,
  `SimpleGraph.StrongCliqueConjecture`, `SimpleGraph.FaronPostleBipartiteConjecture`,
  `SimpleGraph.EdgeDegDiamPowerThreeConjecture`, `SimpleGraph.EdgeDegDiamAsymptoticConjecture`,
  `SimpleGraph.ErdosNesetrilStrongChromaticConjecture.strongCliqueConjecture`,
  `SimpleGraph.cliqueNum_lineGraph_le_three_halves_maxDegree`.

## References

* Hitesh Kumar, Bojan Mohar, Shivaramakrishna Pragada, *An improved bound for the strong clique
  index of graphs*, arXiv:2607.02698 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Strong Clique Index and Strong Chromatic Index -/

section Indices

private lemma cliqueNum_congr_iso {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ≃g H) : G.cliqueNum = H.cliqueNum := by
  classical
  rw [← G.indepNum_compl, ← H.indepNum_compl, ← Gᶜ.distIndepNum_one, ← Hᶜ.distIndepNum_one]
  refine distIndepNum_congr
    { toEquiv := e.toEquiv
      map_rel_iff' := ?_ } 1
  intro u v
  simp only [compl_adj, RelIso.coe_fn_toEquiv, ne_eq, EmbeddingLike.apply_eq_iff_eq, e.map_rel_iff]

private lemma chromaticNumber_congr_iso {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ≃g H) : G.chromaticNumber = H.chromaticNumber :=
  le_antisymm (chromaticNumber_mono_of_hom e.toHom) (chromaticNumber_mono_of_hom e.symm.toHom)

/-- The strong clique index $\omega_s(G)$ of a simple graph $G$, defined as the clique number of
the square $L(G)^{(2)}$ of the line graph of $G$. -/
noncomputable def strongCliqueIndex {V : Type*} (G : SimpleGraph V) : ℕ :=
  (G.lineGraph.graphPower 2).cliqueNum

/-- Definitional unfolding of `SimpleGraph.strongCliqueIndex`. -/
theorem strongCliqueIndex_def {V : Type*} (G : SimpleGraph V) :
    G.strongCliqueIndex = (G.lineGraph.graphPower 2).cliqueNum := by
  rfl

/-- The strong clique index of the edgeless graph $\bot$ is $0$. -/
@[simp]
theorem strongCliqueIndex_bot (V : Type*) : (⊥ : SimpleGraph V).strongCliqueIndex = 0 := by
  rw [strongCliqueIndex_def]
  have hEmpty : IsEmpty (⊥ : SimpleGraph V).edgeSet := ⟨fun ⟨_, he⟩ ↦ by simp at he⟩
  exact cliqueNum_of_isEmpty _

/-- Isomorphic graphs have equal strong clique indices. -/
theorem strongCliqueIndex_congr {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') : G.strongCliqueIndex = G'.strongCliqueIndex :=
  cliqueNum_congr_iso (e.lineGraph.graphPower 2)

/-- The strong chromatic index $\chi'_s(G)$ of a simple graph $G$, defined as the chromatic number
of the square $L(G)^{(2)}$ of the line graph of $G$. -/
noncomputable def strongChromaticIndex {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  (G.lineGraph.graphPower 2).chromaticNumber

/-- Definitional unfolding of `SimpleGraph.strongChromaticIndex`. -/
theorem strongChromaticIndex_def {V : Type*} (G : SimpleGraph V) :
    G.strongChromaticIndex = (G.lineGraph.graphPower 2).chromaticNumber := by
  rfl

private lemma strongChromaticIndex_congr {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') : G.strongChromaticIndex = G'.strongChromaticIndex :=
  chromaticNumber_congr_iso (e.lineGraph.graphPower 2)

/-- On a finite vertex type, the strong chromatic index $\chi'_s(G)$ is finite. -/
theorem strongChromaticIndex_ne_top {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.strongChromaticIndex ≠ ⊤ := by
  rw [strongChromaticIndex_def, chromaticNumber_ne_top_iff_exists]
  cases nonempty_fintype G.edgeSet
  exact ⟨Fintype.card G.edgeSet, (G.lineGraph.graphPower 2).colorable_of_fintype⟩

/-- On a finite vertex type, $\omega_s(G) \le \mathrm{toNat}(\chi'_s(G))$. -/
theorem strongCliqueIndex_le_toNat_strongChromaticIndex {V : Type*} [Finite V]
    (G : SimpleGraph V) : G.strongCliqueIndex ≤ G.strongChromaticIndex.toNat := by
  rw [strongCliqueIndex_def, strongChromaticIndex_def]
  have hcol : (G.lineGraph.graphPower 2).Colorable
      (G.lineGraph.graphPower 2).chromaticNumber.toNat :=
    colorable_chromaticNumber_of_fintype (G.lineGraph.graphPower 2)
  obtain ⟨s, hs⟩ := (G.lineGraph.graphPower 2).exists_isNClique_cliqueNum
  have hcard : Nat.card s ≤ (G.lineGraph.graphPower 2).chromaticNumber.toNat :=
    hcol.card_le_of_pairwise_adj Subtype.val fun x y hne ↦
      hs.isClique x.property y.property (Subtype.coe_ne_coe.mpr hne)
  simpa [hs.card_eq] using hcard

/-- On a finite vertex type, the strong clique index is bounded above by the strong chromatic
index in $\mathbb{N}_\infty$. -/
theorem strongCliqueIndex_le_strongChromaticIndex {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G.strongCliqueIndex : ℕ∞) ≤ G.strongChromaticIndex := by
  have hne : G.strongChromaticIndex ≠ ⊤ := G.strongChromaticIndex_ne_top
  rw [← ENat.natCast_toNat hne]
  exact Nat.cast_le.mpr G.strongCliqueIndex_le_toNat_strongChromaticIndex

end Indices

/-! ### 2. Strong Clique Subgraphs and Restriction to Induced Subgraphs -/

section StrongCliqueSubgraph

/-- A subgraph $H \le G$ is a *strong clique* in $G$ if its edge set forms a clique in the square
$L(G)^{(2)}$ of the line graph of $G$. -/
def Subgraph.IsStrongClique {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) : Prop :=
  (G.lineGraph.graphPower 2).IsClique {e : G.edgeSet | (e : Sym2 V) ∈ H.edgeSet}

/-- Definitional unfolding of `SimpleGraph.Subgraph.IsStrongClique`. -/
theorem Subgraph.isStrongClique_def {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) :
    H.IsStrongClique =
      (G.lineGraph.graphPower 2).IsClique {e : G.edgeSet | (e : Sym2 V) ∈ H.edgeSet} := by
  rfl

/-- The empty subgraph $\bot$ is a strong clique in any simple graph $G$. -/
@[simp]
theorem Subgraph.isStrongClique_bot {V : Type*} (G : SimpleGraph V) :
    (⊥ : G.Subgraph).IsStrongClique := by
  have hemp : {e : G.edgeSet | (e : Sym2 V) ∈ (⊥ : G.Subgraph).edgeSet} = ∅ := by
    ext e
    simp
  rw [Subgraph.isStrongClique_def, hemp]
  exact isClique_empty

/-- Extended-distance characterization of strong clique subgraphs: $H$ is a strong clique in $G$
if and only if every pair of edges of $H$ lies at distance at most $2$ in $L(G)$. -/
theorem Subgraph.isStrongClique_iff_edist {V : Type*} {G : SimpleGraph V} {H : G.Subgraph} :
    H.IsStrongClique ↔
      ∀ e₁ e₂ : G.edgeSet, (e₁ : Sym2 V) ∈ H.edgeSet → (e₂ : Sym2 V) ∈ H.edgeSet →
        G.lineGraph.edist e₁ e₂ ≤ 2 := by
  rw [Subgraph.isStrongClique_def, isClique_iff]
  refine ⟨fun h e₁ e₂ h₁ h₂ ↦ ?_, fun h e₁ h₁ e₂ h₂ hne ↦ ?_⟩
  · by_cases hne : e₁ = e₂
    · subst hne; simp
    · exact (graphPower_adj.mp (h h₁ h₂ hne)).2
  · exact graphPower_adj.mpr ⟨hne, h e₁ e₂ h₁ h₂⟩

/-- Subgraphs of strong cliques are strong cliques. -/
theorem Subgraph.IsStrongClique.mono {V : Type*} {G : SimpleGraph V} {H₁ H₂ : G.Subgraph}
    (hle : H₁ ≤ H₂) (h : H₂.IsStrongClique) : H₁.IsStrongClique := by
  refine Subgraph.isStrongClique_iff_edist.mpr fun e₁ e₂ h₁ h₂ ↦ ?_
  exact Subgraph.isStrongClique_iff_edist.mp h e₁ e₂
    (Subgraph.edgeSet_mono hle h₁) (Subgraph.edgeSet_mono hle h₂)

private lemma edist_lineGraph_le_one_of_mem {V : Type*} {G : SimpleGraph V}
    {e₁ e₂ : G.edgeSet} {w : V} (hw₁ : w ∈ (e₁ : Sym2 V)) (hw₂ : w ∈ (e₂ : Sym2 V)) :
    G.lineGraph.edist e₁ e₂ ≤ 1 := by
  rw [edist_le_one_iff_adj_or_eq]
  by_cases h : e₁ = e₂
  · exact Or.inr h
  · exact Or.inl (lineGraph_adj_iff_exists.mpr ⟨h, w, hw₁, hw₂⟩)

private lemma adj_or_eq_of_mem_edge {V : Type*} {G : SimpleGraph V} {e : G.edgeSet} {x y : V}
    (hx : x ∈ (e : Sym2 V)) (hy : y ∈ (e : Sym2 V)) : x = y ∨ G.Adj x y := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_edgeSet] at he
    simp only [Sym2.mem_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr he
    · exact Or.inr he.symm
    · exact Or.inl rfl

private lemma walk_len_le_two_edges {V : Type*} {G : SimpleGraph V}
    {e₁ e₂ : G.edgeSet} (p : G.lineGraph.Walk e₁ e₂) (hplen : p.length ≤ 2) :
    e₁ = e₂ ∨ G.lineGraph.Adj e₁ e₂ ∨
      ∃ e₃ : G.edgeSet, G.lineGraph.Adj e₁ e₃ ∧ G.lineGraph.Adj e₃ e₂ := by
  match p with
  | .nil => exact Or.inl rfl
  | .cons hadj₁ .nil => exact Or.inr (Or.inl hadj₁)
  | .cons hadj₁ (.cons hadj₂ .nil) => exact Or.inr (Or.inr ⟨_, hadj₁, hadj₂⟩)
  | .cons _ (.cons _ (.cons _ _)) =>
    simp only [Walk.length_cons] at hplen
    omega

/-- Graph-structural distance-$2$ condition on edges of a strong clique: any two edges $u_1 v_1$
and $u_2 v_2$ of a strong clique $H \le G$ either share an endpoint or have endpoints joined by an
edge of $G$. -/
theorem Subgraph.IsStrongClique.eq_or_adj_of_adj {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} (hH : H.IsStrongClique) {u₁ v₁ u₂ v₂ : V}
    (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂) :
    u₁ = u₂ ∨ u₁ = v₂ ∨ v₁ = u₂ ∨ v₁ = v₂ ∨
      G.Adj u₁ u₂ ∨ G.Adj u₁ v₂ ∨ G.Adj v₁ u₂ ∨ G.Adj v₁ v₂ := by
  let e₁ : G.edgeSet := ⟨s(u₁, v₁), H.adj_sub h₁⟩
  let e₂ : G.edgeSet := ⟨s(u₂, v₂), H.adj_sub h₂⟩
  have hle : G.lineGraph.edist e₁ e₂ ≤ 2 :=
    Subgraph.isStrongClique_iff_edist.mp hH e₁ e₂
      (Subgraph.mem_edgeSet.mpr h₁) (Subgraph.mem_edgeSet.mpr h₂)
  have hne_top : G.lineGraph.edist e₁ e₂ ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
  obtain ⟨p, hp⟩ := G.lineGraph.exists_walk_of_edist_ne_top hne_top
  have hplen : p.length ≤ 2 := by
    rw [← hp] at hle
    exact_mod_cast hle
  rcases walk_len_le_two_edges p hplen with heq | hadj₁ | ⟨e₃, hadj₁, hadj₂⟩
  · have heq' : (s(u₁, v₁) : Sym2 V) = s(u₂, v₂) := congrArg Subtype.val heq
    rw [Sym2.eq_iff] at heq'
    rcases heq' with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · obtain ⟨_, w, hw₁, hw₂⟩ := lineGraph_adj_iff_exists.mp hadj₁
    simp only [e₁, e₂, Sym2.mem_iff] at hw₁ hw₂
    rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · obtain ⟨_, w₁, hw₁, hm₁⟩ := lineGraph_adj_iff_exists.mp hadj₁
    obtain ⟨_, w₂, hm₂, hw₂⟩ := lineGraph_adj_iff_exists.mp hadj₂
    simp only [e₁, e₂, Sym2.mem_iff] at hw₁ hw₂
    rcases adj_or_eq_of_mem_edge hm₁ hm₂ with rfl | hadj
    · rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hadj))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hadj)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hadj))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hadj))))))

/-- Converse graph-structural criterion: if every two edges of $H \le G$ either share an endpoint
or have endpoints joined by an edge of $G$, then $H$ is a strong clique in $G$. -/
theorem Subgraph.isStrongClique_of_adj {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    (h : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
      u₁ = u₂ ∨ u₁ = v₂ ∨ v₁ = u₂ ∨ v₁ = v₂ ∨
        G.Adj u₁ u₂ ∨ G.Adj u₁ v₂ ∨ G.Adj v₁ u₂ ∨ G.Adj v₁ v₂) :
    H.IsStrongClique := by
  rw [Subgraph.isStrongClique_iff_edist]
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h₁ h₂
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      rw [Subgraph.mem_edgeSet] at h₁ h₂
      have hstep : ∀ {w₁ w₂ : V}, w₁ ∈ s(u₁, v₁) → w₂ ∈ s(u₂, v₂) → G.Adj w₁ w₂ →
          G.lineGraph.edist ⟨s(u₁, v₁), he₁⟩ ⟨s(u₂, v₂), he₂⟩ ≤ 2 := by
        intro w₁ w₂ hw₁ hw₂ hadj
        let e₃ : G.edgeSet := ⟨s(w₁, w₂), hadj⟩
        calc
          G.lineGraph.edist ⟨s(u₁, v₁), he₁⟩ ⟨s(u₂, v₂), he₂⟩ ≤
              G.lineGraph.edist ⟨s(u₁, v₁), he₁⟩ e₃ +
                G.lineGraph.edist e₃ ⟨s(u₂, v₂), he₂⟩ := G.lineGraph.edist_triangle
          _ ≤ 1 + 1 :=
            add_le_add (edist_lineGraph_le_one_of_mem hw₁ (Sym2.mem_mk_left w₁ w₂))
              (edist_lineGraph_le_one_of_mem (Sym2.mem_mk_right w₁ w₂) hw₂)
          _ = 2 := rfl
      have hshare : ∀ {w : V}, w ∈ s(u₁, v₁) → w ∈ s(u₂, v₂) →
          G.lineGraph.edist ⟨s(u₁, v₁), he₁⟩ ⟨s(u₂, v₂), he₂⟩ ≤ 2 := fun hw₁ hw₂ ↦
        (edist_lineGraph_le_one_of_mem hw₁ hw₂).trans (by decide)
      rcases h h₁ h₂ with rfl | rfl | rfl | rfl | hadj | hadj | hadj | hadj
      · exact hshare (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
      · exact hshare (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
      · exact hshare (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
      · exact hshare (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
      · exact hstep (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) hadj
      · exact hstep (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) hadj
      · exact hstep (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) hadj
      · exact hstep (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _) hadj

/-- Canonical spanning subgraph of $G[V(H)]$ (`G.induce H.verts`) carrying the edges of $H$. -/
def Subgraph.toInducedSubgraph {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) :
    (G.induce H.verts).Subgraph where
  verts := Set.univ
  Adj x y := H.Adj x.val y.val
  adj_sub h := H.adj_sub h
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h ↦ h.symm⟩

@[simp]
theorem Subgraph.toInducedSubgraph_verts {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) :
    H.toInducedSubgraph.verts = Set.univ := by
  rfl

@[simp]
theorem Subgraph.toInducedSubgraph_adj {V : Type*} {G : SimpleGraph V} (H : G.Subgraph)
    (x y : H.verts) : H.toInducedSubgraph.Adj x y ↔ H.Adj x.val y.val := Iff.rfl

/-- Canonical graph isomorphism between the coercion of `H.toInducedSubgraph` and `H.coe`. -/
def Subgraph.toInducedSubgraphIso {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) :
    H.toInducedSubgraph.coe ≃g H.coe where
  toEquiv := Equiv.Set.univ H.verts
  map_rel_iff' := by
    intro x y
    rfl

@[simp, grind =]
theorem Subgraph.toInducedSubgraphIso_apply {V : Type*} {G : SimpleGraph V} (H : G.Subgraph)
    (x : H.toInducedSubgraph.verts) : H.toInducedSubgraphIso x = x.val := by
  rfl

@[simp, grind =]
theorem Subgraph.toInducedSubgraphIso_symm_apply {V : Type*} {G : SimpleGraph V} (H : G.Subgraph)
    (y : H.verts) : (H.toInducedSubgraphIso.symm y : H.verts) = y := by
  rfl

/-- Restricting $H$ to $G[V(H)]$ preserves edge-set cardinality `Set.ncard`. -/
@[simp]
theorem Subgraph.ncard_edgeSet_toInducedSubgraph {V : Type*} {G : SimpleGraph V}
    (H : G.Subgraph) : H.toInducedSubgraph.edgeSet.ncard = H.edgeSet.ncard := by
  have himg : Sym2.map (Subtype.val : H.verts → V) '' H.toInducedSubgraph.edgeSet = H.edgeSet := by
    ext e
    constructor
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ x y =>
        exact Subgraph.mem_edgeSet.mpr (Subgraph.mem_edgeSet.mp he')
    · intro he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : H.Adj u v := Subgraph.mem_edgeSet.mp he
        refine ⟨s(⟨u, H.edge_vert huv⟩, ⟨v, H.edge_vert huv.symm⟩), ?_, rfl⟩
        exact Subgraph.mem_edgeSet.mpr huv
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

/-- Restricting $H$ to $G[V(H)]$ preserves bipartiteness of the underlying graph. -/
@[simp]
theorem Subgraph.isBipartite_coe_toInducedSubgraph {V : Type*} {G : SimpleGraph V}
    (H : G.Subgraph) : H.toInducedSubgraph.coe.IsBipartite ↔ H.coe.IsBipartite :=
  ⟨fun h ↦ h.of_hom H.toInducedSubgraphIso.symm.toHom,
    fun h ↦ h.of_hom H.toInducedSubgraphIso.toHom⟩

/-- Restricting a strong clique $H \le G$ to the induced subgraph $G[V(H)]$ yields a strong clique
in $G[V(H)]$. -/
theorem Subgraph.IsStrongClique.toInducedSubgraph {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} (hH : H.IsStrongClique) : H.toInducedSubgraph.IsStrongClique := by
  refine Subgraph.isStrongClique_of_adj fun x₁ y₁ x₂ y₂ h₁ h₂ ↦ ?_
  rcases hH.eq_or_adj_of_adj h₁ h₂ with h | h | h | h | h | h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

/-- Every strong clique subgraph of a finite graph $G$ has at most `G.strongCliqueIndex` edges. -/
theorem Subgraph.IsStrongClique.ncard_edgeSet_le_strongCliqueIndex {V : Type*} [Finite V]
    {G : SimpleGraph V} {H : G.Subgraph} (hH : H.IsStrongClique) :
    H.edgeSet.ncard ≤ G.strongCliqueIndex := by
  classical
  cases nonempty_fintype V
  let S : Set G.edgeSet := {e : G.edgeSet | (e : Sym2 V) ∈ H.edgeSet}
  have hfin : S.Finite := Set.toFinite S
  have hclq : (G.lineGraph.graphPower 2).IsClique (hfin.toFinset : Set G.edgeSet) := by
    simpa [S, Subgraph.isStrongClique_def] using hH
  have hle : hfin.toFinset.card ≤ G.strongCliqueIndex := by
    rw [strongCliqueIndex_def]
    exact hclq.card_le_cliqueNum
  have himg : Subtype.val '' S = H.edgeSet := by
    ext e
    refine ⟨fun ⟨e', he', hval⟩ ↦ hval ▸ he', fun he ↦ ⟨⟨e, H.edgeSet_subset he⟩, he, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_eq_toFinset_card S hfin]
  exact hle

/-- On a finite vertex type, there exists a strong clique subgraph $H \le G$ whose edge count
attains `G.strongCliqueIndex`. -/
theorem exists_isStrongClique_ncard_edgeSet_eq {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ H : G.Subgraph, H.IsStrongClique ∧ H.edgeSet.ncard = G.strongCliqueIndex := by
  obtain ⟨s, hs⟩ := (G.lineGraph.graphPower 2).exists_isNClique_cliqueNum
  let H : G.Subgraph :=
    { verts := Set.univ
      Adj := fun u v ↦ ∃ e ∈ s, (e : Sym2 V) = s(u, v)
      adj_sub := by
        rintro u v ⟨e, _, he⟩
        exact (G.mem_edgeSet).mp (he ▸ e.property)
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨by
        rintro u v ⟨e, hes, he⟩
        exact ⟨e, hes, he.trans Sym2.eq_swap⟩⟩ }
  have hedge : H.edgeSet = Subtype.val '' (s : Set G.edgeSet) := by
    ext e
    constructor
    · intro he
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨e', he's, he'⟩ := Subgraph.mem_edgeSet.mp he
        exact ⟨e', he's, he'⟩
    · rintro ⟨e', he's, rfl⟩
      rcases e' with ⟨e', he'G⟩
      induction e' using Sym2.ind with
      | _ u v =>
        exact Subgraph.mem_edgeSet.mpr ⟨⟨s(u, v), he'G⟩, he's, rfl⟩
  have hpre : {e : G.edgeSet | (e : Sym2 V) ∈ H.edgeSet} = (s : Set G.edgeSet) := by
    ext e
    simp [hedge]
  have hH : H.IsStrongClique := by
    rw [Subgraph.isStrongClique_def, hpre]
    exact hs.isClique
  refine ⟨H, hH, le_antisymm hH.ncard_edgeSet_le_strongCliqueIndex ?_⟩
  rw [hedge, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset,
    hs.card_eq, strongCliqueIndex_def]

end StrongCliqueSubgraph

/-! ### 3. Subgraph Ore-Degree $\sigma_G(H)$ -/

section OreDegree

/-- The Ore-degree $\sigma_G(H)$ of a subgraph $H \le G$, defined as the supremum of the ambient
degree sums $|N_G(x)| + |N_G(y)|$ over all edges $xy \in E(H)$ (and $0$ if $E(H) = \emptyset$). -/
noncomputable def Subgraph.oreDegree {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) : ℕ :=
  sSup ((Sym2.lift ⟨fun x y ↦ Nat.card (G.neighborSet x) + Nat.card (G.neighborSet y),
    fun _ _ ↦ add_comm _ _⟩) '' H.edgeSet)

/-- Definitional unfolding of `SimpleGraph.Subgraph.oreDegree`. -/
theorem Subgraph.oreDegree_def {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) :
    H.oreDegree =
      sSup ((Sym2.lift ⟨fun x y ↦ Nat.card (G.neighborSet x) + Nat.card (G.neighborSet y),
        fun _ _ ↦ add_comm _ _⟩) '' H.edgeSet) := by
  rfl

/-- When $E(H) = \emptyset$, the Ore-degree $\sigma_G(H)$ is $0$. -/
theorem Subgraph.oreDegree_of_edgeSet_eq_empty {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    (h : H.edgeSet = ∅) : H.oreDegree = 0 := by
  rw [Subgraph.oreDegree_def, h, Set.image_empty, sSup_empty]
  rfl

/-- The Ore-degree of the empty subgraph $\bot$ is $0$. -/
@[simp]
theorem Subgraph.oreDegree_bot {V : Type*} (G : SimpleGraph V) :
    (⊥ : G.Subgraph).oreDegree = 0 :=
  Subgraph.oreDegree_of_edgeSet_eq_empty Subgraph.edgeSet_bot

/-- On a finite vertex type, every edge $xy$ of $H$ has ambient degree sum at most
`H.oreDegree`. -/
theorem Subgraph.le_oreDegree_of_adj {V : Type*} [Finite V] {G : SimpleGraph V} {H : G.Subgraph}
    {x y : V} (hxy : H.Adj x y) :
    Nat.card (G.neighborSet x) + Nat.card (G.neighborSet y) ≤ H.oreDegree := by
  rw [Subgraph.oreDegree_def]
  let f : Sym2 V → ℕ := Sym2.lift
    ⟨fun a b ↦ Nat.card (G.neighborSet a) + Nat.card (G.neighborSet b), fun _ _ ↦ add_comm _ _⟩
  have hbdd : BddAbove (f '' H.edgeSet) := (Set.toFinite (f '' H.edgeSet)).bddAbove
  have hmem : Nat.card (G.neighborSet x) + Nat.card (G.neighborSet y) ∈ f '' H.edgeSet :=
    ⟨s(x, y), Subgraph.mem_edgeSet.mpr hxy, rfl⟩
  exact le_csSup hbdd hmem

/-- On a `Fintype` vertex type with decidable adjacency, $\deg_G(x) + \deg_G(y) \le \sigma_G(H)$
for every edge $xy$ of $H$. -/
theorem Subgraph.degree_add_degree_le_oreDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : G.Subgraph} {x y : V} (hxy : H.Adj x y) :
    G.degree x + G.degree y ≤ H.oreDegree := by
  have hx : Nat.card (G.neighborSet x) = G.degree x := by
    rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
  have hy : Nat.card (G.neighborSet y) = G.degree y := by
    rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
  rw [← hx, ← hy]
  exact H.le_oreDegree_of_adj hxy

/-- Upper-bound characterization of `H.oreDegree` on a finite vertex type. -/
theorem Subgraph.oreDegree_le_iff {V : Type*} [Finite V] {G : SimpleGraph V} {H : G.Subgraph}
    {m : ℕ} :
    H.oreDegree ≤ m ↔
      ∀ ⦃x y : V⦄, H.Adj x y → Nat.card (G.neighborSet x) + Nat.card (G.neighborSet y) ≤ m := by
  refine ⟨fun h x y hxy ↦ (H.le_oreDegree_of_adj hxy).trans h, fun h ↦ ?_⟩
  by_cases hempty : H.edgeSet = ∅
  · rw [Subgraph.oreDegree_of_edgeSet_eq_empty hempty]
    exact Nat.zero_le m
  · obtain ⟨e₀, he₀⟩ := Set.ne_empty_iff_nonempty.mp hempty
    rw [Subgraph.oreDegree_def]
    refine csSup_le ⟨_, ⟨e₀, he₀, rfl⟩⟩ ?_
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ x y =>
      exact h (Subgraph.mem_edgeSet.mp he)

/-- Any subgraph with at least one edge on a finite vertex type has Ore-degree at least $2$. -/
theorem Subgraph.two_le_oreDegree_of_nonempty {V : Type*} [Finite V] {G : SimpleGraph V}
    {H : G.Subgraph} (hne : H.edgeSet.Nonempty) : 2 ≤ H.oreDegree := by
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : H.Adj x y := Subgraph.mem_edgeSet.mp he
    have hadj : G.Adj x y := H.adj_sub hxy
    have hx : 1 ≤ Nat.card (G.neighborSet x) :=
      @Nat.card_pos (G.neighborSet x) ⟨⟨y, hadj⟩⟩ _
    have hy : 1 ≤ Nat.card (G.neighborSet y) :=
      @Nat.card_pos (G.neighborSet y) ⟨⟨x, hadj.symm⟩⟩ _
    exact (add_le_add hx hy).trans (H.le_oreDegree_of_adj hxy)

/-- Restricting $H$ to the induced subgraph $G[V(H)]$ cannot increase the Ore-degree:
$\sigma_{G[V(H)]}(H) \le \sigma_G(H)$. -/
theorem Subgraph.oreDegree_toInducedSubgraph_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (H : G.Subgraph) : H.toInducedSubgraph.oreDegree ≤ H.oreDegree := by
  rw [Subgraph.oreDegree_le_iff]
  intro x y hxy
  have hinj : ∀ z : H.verts,
      Nat.card ((G.induce H.verts).neighborSet z) ≤ Nat.card (G.neighborSet z.val) := fun z ↦
    Nat.card_le_card_of_injective (fun w ↦ ⟨w.val.val, w.property⟩) fun a b hab ↦
      Subtype.ext (Subtype.ext (Subtype.mk.inj hab))
  exact (add_le_add (hinj x) (hinj y)).trans (H.le_oreDegree_of_adj hxy)

/-- The Ore-degree of any subgraph $H \le G$ is at most $2 \Delta(G)$. -/
theorem Subgraph.oreDegree_le_two_mul_maxDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : G.Subgraph) : H.oreDegree ≤ 2 * G.maxDegree := by
  rw [Subgraph.oreDegree_le_iff]
  intro x y _
  have hx : Nat.card (G.neighborSet x) ≤ G.maxDegree := by
    rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
    exact G.degree_le_maxDegree x
  have hy : Nat.card (G.neighborSet y) ≤ G.maxDegree := by
    rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
    exact G.degree_le_maxDegree y
  omega

end OreDegree

/-! ### 4. Line-Graph Diameter and the Edge Degree-Diameter Function $h_t(\Delta)$ -/

section EdgeDegDiam

/-- For $t \ge 1$, the $t$-th distance power of $L(G)$ is complete if and only if the extended
diameter of $L(G)$ is at most $t$. -/
theorem lineGraph_graphPower_eq_top_iff_ediam_le {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (ht : 1 ≤ t) : G.lineGraph.graphPower t = ⊤ ↔ G.lineGraph.ediam ≤ (t : ℕ∞) := by
  rw [← graphPower_top (V := G.edgeSet) ht, ediam_le_iff]
  refine ⟨fun h e₁ e₂ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hne : e₁ = e₂
    · subst hne; simp
    · have hadj : ((⊤ : SimpleGraph G.edgeSet).graphPower t).Adj e₁ e₂ := by
        rw [graphPower_top ht]
        exact hne
      rw [← h] at hadj
      exact (graphPower_adj.mp hadj).2
  · ext e₁ e₂
    simp only [graphPower_adj]
    refine ⟨fun ⟨hne, _⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, _⟩ ↦ ⟨hne, h e₁ e₂⟩⟩
    rw [edist_top_of_ne hne]
    exact_mod_cast ht

private lemma exists_mem_edist_le_of_lineGraph_walk {V : Type*} {G : SimpleGraph V}
    {e₁ e₂ : G.edgeSet} (p : G.lineGraph.Walk e₁ e₂) :
    ∃ x ∈ (e₁ : Sym2 V), ∃ y ∈ (e₂ : Sym2 V), G.edist x y ≤ ((p.length - 1 : ℕ) : ℕ∞) := by
  induction p with
  | @nil e =>
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      exact ⟨a, Sym2.mem_mk_left a b, a, Sym2.mem_mk_left a b, by simp⟩
  | @cons e₁ e' e₂ hadj q ih =>
    cases q with
    | nil =>
      obtain ⟨_, w, hw₁, hw₂⟩ := lineGraph_adj_iff_exists.mp hadj
      exact ⟨w, hw₁, w, hw₂, by simp⟩
    | cons hadj' r =>
      obtain ⟨_, x, hx₁, hx'⟩ := lineGraph_adj_iff_exists.mp hadj
      obtain ⟨x', hx'', y, hy₂, hdist⟩ := ih
      refine ⟨x, hx₁, y, hy₂, ?_⟩
      have hxx' : G.edist x x' ≤ 1 := by
        rcases adj_or_eq_of_mem_edge hx' hx'' with rfl | hG
        · simp
        · exact (edist_eq_one_iff_adj.mpr hG).le
      calc
        G.edist x y ≤ G.edist x x' + G.edist x' y := G.edist_triangle
        _ ≤ 1 + (((Walk.cons hadj' r).length - 1 : ℕ) : ℕ∞) := add_le_add hxx' hdist
        _ = (((Walk.cons hadj (Walk.cons hadj' r)).length - 1 : ℕ) : ℕ∞) := by
          simp only [Walk.length_cons]
          norm_cast
          omega

private lemma card_edist_ball_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) :
    ∀ (k : ℕ) (x : V),
      (Finset.univ.filter (fun y : V ↦ G.edist x y ≤ k)).card ≤ (Δ + 1) ^ k
  | 0, x => by
    classical
    have hsub : Finset.univ.filter (fun y : V ↦ G.edist x y ≤ (0 : ℕ)) ⊆ {x} := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_zero, nonpos_iff_eq_zero,
        edist_eq_zero_iff] at hy
      exact Finset.mem_singleton.mpr hy.symm
    exact (Finset.card_le_card hsub).trans (by simp)
  | k + 1, x => by
    classical
    let ballk : Finset V := Finset.univ.filter (fun y : V ↦ G.edist x y ≤ k)
    have hsub : Finset.univ.filter (fun y : V ↦ G.edist x y ≤ ((k + 1 : ℕ) : ℕ∞)) ⊆
        ballk.biUnion (fun z ↦ insert z (G.neighborFinset z)) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hne_top : G.edist x y ≠ ⊤ := ne_top_of_le_ne_top (by simp) hy
      obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne_top
      have hplen : p.reverse.length ≤ k + 1 := by
        rw [Walk.length_reverse]
        rw [← hp] at hy
        exact_mod_cast hy
      cases hrev : p.reverse with
      | nil =>
        refine Finset.mem_biUnion.mpr ⟨x, ?_, Finset.mem_insert_self x _⟩
        simp [ballk]
      | @cons _ z _ hadj q =>
        rw [hrev, Walk.length_cons] at hplen
        have hxz : G.edist x z ≤ k := by
          calc
            G.edist x z ≤ (q.reverse.length : ℕ∞) := q.reverse.edist_le
            _ = (q.length : ℕ∞) := by rw [Walk.length_reverse]
            _ ≤ k := by exact_mod_cast Nat.le_of_succ_le_succ hplen
        refine Finset.mem_biUnion.mpr ⟨z, ?_,
          Finset.mem_insert_of_mem ((G.mem_neighborFinset z y).mpr hadj.symm)⟩
        simp [ballk, hxz]
    have hstep : ∀ z ∈ ballk, (insert z (G.neighborFinset z)).card ≤ Δ + 1 := fun z _ ↦
      (Finset.card_insert_le z (G.neighborFinset z)).trans
        (Nat.add_le_add_right ((G.card_neighborFinset_eq_degree z).trans_le (hΔ z)) 1)
    calc
      (Finset.univ.filter (fun y : V ↦ G.edist x y ≤ ((k + 1 : ℕ) : ℕ∞))).card ≤
          (ballk.biUnion (fun z ↦ insert z (G.neighborFinset z))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ z ∈ ballk, (insert z (G.neighborFinset z)).card := Finset.card_biUnion_le
      _ ≤ ballk.card * (Δ + 1) := by simpa using Finset.sum_le_card_nsmul ballk _ (Δ + 1) hstep
      _ ≤ (Δ + 1) ^ k * (Δ + 1) := Nat.mul_le_mul_right (Δ + 1) (card_edist_ball_le G hΔ k x)
      _ = (Δ + 1) ^ (k + 1) := (pow_succ (Δ + 1) k).symm

/-- Elementary closed-ball upper bound: for any finite graph $G$ with vertex degrees at most
$\Delta$ satisfying $L(G)^{(t)} = \top$, the number of edges of $G$ is at most
$2 (\Delta + 1)^t$. -/
theorem ncard_edgeSet_le_two_mul_add_one_pow {V : Type*} [Finite V] (G : SimpleGraph V)
    {t Δ : ℕ} (hΔ : ∀ v, Nat.card (G.neighborSet v) ≤ Δ)
    (hcomp : G.lineGraph.graphPower t = ⊤) :
    G.edgeSet.ncard ≤ 2 * (Δ + 1) ^ t := by
  classical
  cases nonempty_fintype V
  cases t with
  | zero =>
    rw [graphPower_zero] at hcomp
    have hsub : G.edgeSet.Subsingleton := by
      intro e₁ he₁ e₂ he₂
      by_contra hne
      have htop : (⊤ : SimpleGraph G.edgeSet).Adj ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ :=
        Subtype.coe_ne_coe.mp hne
      rw [← hcomp] at htop
      exact htop
    exact (Set.ncard_le_one_iff_subsingleton.mpr hsub).trans (by simp)
  | succ k =>
    by_cases hempty : G.edgeSet = ∅
    · simp [hempty]
    · obtain ⟨e₀, he₀⟩ := Set.ne_empty_iff_nonempty.mp hempty
      have hdeg : ∀ v, G.degree v ≤ Δ := fun v ↦ by
        rw [← G.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
        exact hΔ v
      have hdiam : G.lineGraph.ediam ≤ ((k + 1 : ℕ) : ℕ∞) :=
        (lineGraph_graphPower_eq_top_iff_ediam_le (Nat.succ_pos k)).mp hcomp
      induction e₀ using Sym2.ind with
      | _ u₀ v₀ =>
        let ball : V → Finset V := fun x ↦
          Finset.univ.filter (fun y : V ↦ G.edist x y ≤ k)
        let S : Finset V := ball u₀ ∪ ball v₀
        have hcov : G.edgeFinset ⊆ S.biUnion (fun y ↦ G.incidenceFinset y) := by
          intro e heF
          have he : e ∈ G.edgeSet := G.mem_edgeFinset.mp heF
          have hle : G.lineGraph.edist ⟨s(u₀, v₀), he₀⟩ ⟨e, he⟩ ≤ ((k + 1 : ℕ) : ℕ∞) :=
            G.lineGraph.edist_le_ediam.trans hdiam
          have hne_top : G.lineGraph.edist ⟨s(u₀, v₀), he₀⟩ ⟨e, he⟩ ≠ ⊤ :=
            ne_top_of_le_ne_top (by simp) hle
          obtain ⟨p, hp⟩ := G.lineGraph.exists_walk_of_edist_ne_top hne_top
          have hplen : p.length - 1 ≤ k := by
            rw [← hp] at hle
            have hnat : p.length ≤ k + 1 := by exact_mod_cast hle
            omega
          obtain ⟨x, hx, y, hy, hxy⟩ := exists_mem_edist_le_of_lineGraph_walk p
          have hxyk : G.edist x y ≤ k := hxy.trans (Nat.cast_le.mpr hplen)
          have hyS : y ∈ S := by
            simp only [Sym2.mem_iff] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_union_left _ (by simp [ball, hxyk])
            · exact Finset.mem_union_right _ (by simp [ball, hxyk])
          exact Finset.mem_biUnion.mpr ⟨y, hyS, G.mem_incidenceFinset.mpr ⟨he, hy⟩⟩
        have hinc : ∀ y ∈ S, (G.incidenceFinset y).card ≤ Δ := fun y _ ↦
          (G.card_incidenceFinset_eq_degree y).trans_le (hdeg y)
        have hScard : S.card ≤ 2 * (Δ + 1) ^ k := by
          calc
            S.card ≤ (ball u₀).card + (ball v₀).card := Finset.card_union_le _ _
            _ ≤ (Δ + 1) ^ k + (Δ + 1) ^ k :=
              add_le_add (card_edist_ball_le G hdeg k u₀) (card_edist_ball_le G hdeg k v₀)
            _ = 2 * (Δ + 1) ^ k := (two_mul _).symm
        have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
          rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
        calc
          G.edgeSet.ncard = G.edgeFinset.card := hncard
          _ ≤ (S.biUnion (fun y ↦ G.incidenceFinset y)).card := Finset.card_le_card hcov
          _ ≤ ∑ y ∈ S, (G.incidenceFinset y).card := Finset.card_biUnion_le
          _ ≤ S.card * Δ := by simpa using Finset.sum_le_card_nsmul S _ Δ hinc
          _ ≤ (2 * (Δ + 1) ^ k) * (Δ + 1) :=
            Nat.mul_le_mul hScard (Nat.le_succ Δ)
          _ = 2 * (Δ + 1) ^ (k + 1) := by rw [mul_assoc, ← pow_succ]

/-- Set of achievable edge counts among finite simple graphs of maximum degree at most $\Delta$
whose line graph has complete $t$-th distance power $L(G)^{(t)} = \top$. -/
def edgeDegDiamSet (t Δ : ℕ) : Set ℕ :=
  {m : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, Nat.card (G.neighborSet v) ≤ Δ) ∧ G.lineGraph.graphPower t = ⊤ ∧ G.edgeSet.ncard = m}

/-- Definitional unfolding of `SimpleGraph.edgeDegDiamSet`. -/
theorem edgeDegDiamSet_def (t Δ : ℕ) :
    edgeDegDiamSet t Δ =
      {m : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        (∀ v, Nat.card (G.neighborSet v) ≤ Δ) ∧
          G.lineGraph.graphPower t = ⊤ ∧ G.edgeSet.ncard = m} := by
  rfl

@[simp, grind =]
theorem mem_edgeDegDiamSet_iff {t Δ m : ℕ} :
    m ∈ edgeDegDiamSet t Δ ↔
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        (∀ v, Nat.card (G.neighborSet v) ≤ Δ) ∧
          G.lineGraph.graphPower t = ⊤ ∧ G.edgeSet.ncard = m := Iff.rfl

/-- The edge degree-diameter threshold $h_t(\Delta)$, defined as one more than the maximum number
of edges in a finite graph of maximum degree at most $\Delta$ with $L(G)^{(t)} = \top$. -/
noncomputable def edgeDegDiamNum (t Δ : ℕ) : ℕ :=
  sSup (edgeDegDiamSet t Δ) + 1

/-- Definitional unfolding of `SimpleGraph.edgeDegDiamNum`. -/
theorem edgeDegDiamNum_def (t Δ : ℕ) :
    edgeDegDiamNum t Δ = sSup (edgeDegDiamSet t Δ) + 1 := by
  rfl

/-- `SimpleGraph.edgeDegDiamSet t Δ` is bounded above for all $t, \Delta \in \mathbb{N}$. -/
theorem bddAbove_edgeDegDiamSet (t Δ : ℕ) : BddAbove (edgeDegDiamSet t Δ) := by
  refine ⟨2 * (Δ + 1) ^ t, ?_⟩
  rintro m ⟨n, G, hΔ, hcomp, rfl⟩
  exact ncard_edgeSet_le_two_mul_add_one_pow G hΔ hcomp

/-- Zero always belongs to `SimpleGraph.edgeDegDiamSet t Δ`, witnessed by the empty graph on
`Fin 0`. -/
theorem zero_mem_edgeDegDiamSet (t Δ : ℕ) : 0 ∈ edgeDegDiamSet t Δ := by
  refine ⟨0, ⊥, fun v ↦ Fin.elim0 v, ?_, by simp⟩
  ext e₁ e₂
  rcases e₁ with ⟨_, hs⟩
  simp at hs

/-- `SimpleGraph.edgeDegDiamNum t Δ` is strictly positive for all $t, \Delta \in \mathbb{N}$. -/
theorem edgeDegDiamNum_pos (t Δ : ℕ) : 0 < edgeDegDiamNum t Δ := by
  rw [edgeDegDiamNum_def]
  exact Nat.succ_pos _

/-- Explicit polynomial upper bound $h_t(\Delta) \le 2 (\Delta + 1)^t + 1$. -/
theorem edgeDegDiamNum_le_two_mul_add_one_pow_succ (t Δ : ℕ) :
    edgeDegDiamNum t Δ ≤ 2 * (Δ + 1) ^ t + 1 := by
  rw [edgeDegDiamNum_def]
  refine Nat.add_le_add_right (csSup_le ⟨0, zero_mem_edgeDegDiamSet t Δ⟩ ?_) 1
  rintro m ⟨n, G, hΔ, hcomp, rfl⟩
  exact ncard_edgeSet_le_two_mul_add_one_pow G hΔ hcomp

private def comapEquivGraph {α β : Type*} (e : α ≃ β) (G : SimpleGraph α) : SimpleGraph β where
  Adj x y := G.Adj (e.symm x) (e.symm y)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl (e.symm x) h⟩

private def comapEquivIso {α β : Type*} (e : α ≃ β) (G : SimpleGraph α) :
    G ≃g comapEquivGraph e G where
  toEquiv := e
  map_rel_iff' := by
    intro x y
    change G.Adj (e.symm (e x)) (e.symm (e y)) ↔ G.Adj x y
    simp

private lemma ncard_edgeSet_congr {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (f : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard := by
  have himg : Sym2.map f '' G.edgeSet = H.edgeSet := by
    ext e
    constructor
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ u v =>
        exact (H.mem_edgeSet).mpr (f.map_rel_iff.mpr ((G.mem_edgeSet).mp he'))
    · intro he
      induction e using Sym2.ind with
      | _ x y =>
        refine ⟨s(f.symm x, f.symm y),
          (G.mem_edgeSet).mpr (f.symm.map_rel_iff.mpr ((H.mem_edgeSet).mp he)), ?_⟩
        simp
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective f.injective)]

private lemma natCard_neighborSet_congr {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (f : G ≃g H) (v : α) : Nat.card (G.neighborSet v) = Nat.card (H.neighborSet (f v)) :=
  Nat.card_congr
    { toFun := fun w ↦ ⟨f w.val, f.map_rel_iff.mpr w.property⟩
      invFun := fun w ↦ ⟨f.symm w.val, by simpa using f.symm.map_rel_iff.mpr w.property⟩
      left_inv := fun w ↦ by ext; simp
      right_inv := fun w ↦ by ext; simp }

/-- For any finite graph $G$ of maximum degree at most $\Delta$ with $L(G)^{(t)} = \top$,
$|E(G)| + 1 \le h_t(\Delta)$. -/
theorem ncard_edgeSet_add_one_le_edgeDegDiamNum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t Δ : ℕ} (hΔ : G.maxDegree ≤ Δ)
    (hcomp : G.lineGraph.graphPower t = ⊤) :
    G.edgeSet.ncard + 1 ≤ edgeDegDiamNum t Δ := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := comapEquivGraph e G
  let iso : G ≃g G' := comapEquivIso e G
  have hmem : G.edgeSet.ncard ∈ edgeDegDiamSet t Δ := by
    refine ⟨Fintype.card V, G', ?_, ?_, (ncard_edgeSet_congr iso).symm⟩
    · intro v
      have hconv : Nat.card (G'.neighborSet v) = Nat.card (G.neighborSet (iso.symm v)) := by
        simpa using (natCard_neighborSet_congr iso (iso.symm v)).symm
      rw [hconv, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
      exact (G.degree_le_maxDegree _).trans hΔ
    · ext e₁ e₂
      refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
      let pIso := iso.lineGraph.graphPower t
      let u₁ : G.edgeSet := pIso.symm e₁
      let u₂ : G.edgeSet := pIso.symm e₂
      have hu_ne : u₁ ≠ u₂ := fun hEq ↦ hne (pIso.symm.injective hEq)
      have htop_iff : ∀ a b : G.edgeSet, (G.lineGraph.graphPower t).Adj a b ↔ a ≠ b := by
        intro a b
        rw [hcomp]
        rfl
      simpa [u₁, u₂] using pIso.map_rel_iff.mpr ((htop_iff u₁ u₂).mpr hu_ne)
  rw [edgeDegDiamNum_def]
  exact Nat.add_le_add_right (le_csSup (bddAbove_edgeDegDiamSet t Δ) hmem) 1

/-- Diameter form of `SimpleGraph.ncard_edgeSet_add_one_le_edgeDegDiamNum`: for $t \ge 1$, if
$\Delta(G) \le \Delta$ and $\mathrm{ediam}(L(G)) \le t$, then $|E(G)| + 1 \le h_t(\Delta)$. -/
theorem ncard_edgeSet_add_one_le_edgeDegDiamNum_of_ediam_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t Δ : ℕ} (ht : 1 ≤ t) (hΔ : G.maxDegree ≤ Δ)
    (hdiam : G.lineGraph.ediam ≤ t) :
    G.edgeSet.ncard + 1 ≤ edgeDegDiamNum t Δ :=
  ncard_edgeSet_add_one_le_edgeDegDiamNum G hΔ
    ((lineGraph_graphPower_eq_top_iff_ediam_le ht).mpr hdiam)

/-- Monotonicity of `SimpleGraph.edgeDegDiamNum` in the maximum-degree bound $\Delta$. -/
theorem edgeDegDiamNum_mono_right {t Δ₁ Δ₂ : ℕ} (h : Δ₁ ≤ Δ₂) :
    edgeDegDiamNum t Δ₁ ≤ edgeDegDiamNum t Δ₂ := by
  rw [edgeDegDiamNum_def, edgeDegDiamNum_def]
  refine Nat.add_le_add_right
    (csSup_le_csSup (bddAbove_edgeDegDiamSet t Δ₂) ⟨0, zero_mem_edgeDegDiamSet t Δ₁⟩ ?_) 1
  rintro m ⟨n, G, hΔ, hcomp, rfl⟩
  exact ⟨n, G, fun v ↦ (hΔ v).trans h, hcomp, rfl⟩

/-- Extremal characterization of $h_t(\Delta)$ ($t \ge 1$): `edgeDegDiamNum t Δ` is the least
integer $m$ such that every finite graph of maximum degree at most $\Delta$ with at least $m$
edges contains two edges at line-graph distance strictly greater than $t$. -/
theorem isLeast_edgeDegDiamNum {t Δ : ℕ} (ht : 1 ≤ t) :
    IsLeast {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.maxDegree ≤ Δ → m ≤ G.edgeSet.ncard →
        ∃ e₁ e₂ : G.edgeSet, (t : ℕ∞) < G.lineGraph.edist e₁ e₂}
      (edgeDegDiamNum t Δ) := by
  refine ⟨?_, ?_⟩
  · intro n G _ hΔ hm
    by_contra! hle
    have hdiam : G.lineGraph.ediam ≤ (t : ℕ∞) := ediam_le_iff.mpr hle
    have hlt := ncard_edgeSet_add_one_le_edgeDegDiamNum_of_ediam_le G ht hΔ hdiam
    omega
  · intro m hm
    classical
    have hmem : sSup (edgeDegDiamSet t Δ) ∈ edgeDegDiamSet t Δ :=
      Nat.sSup_mem ⟨0, zero_mem_edgeDegDiamSet t Δ⟩ (bddAbove_edgeDegDiamSet t Δ)
    obtain ⟨n, G, hdeg, hcomp, hcard⟩ := hmem
    have hmax : G.maxDegree ≤ Δ := by
      refine G.maxDegree_le_of_forall_degree_le Δ fun v ↦ ?_
      rw [← G.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
      exact hdeg v
    have hdiam : G.lineGraph.ediam ≤ (t : ℕ∞) :=
      (lineGraph_graphPower_eq_top_iff_ediam_le ht).mp hcomp
    by_contra! hlt
    rw [edgeDegDiamNum_def] at hlt
    have hmle : m ≤ G.edgeSet.ncard := by omega
    obtain ⟨e₁, e₂, hgt⟩ := hm n G hmax hmle
    exact hgt.not_ge (G.lineGraph.edist_le_ediam.trans hdiam)

end EdgeDegDiam

/-! ### 5. Canonical Open Conjectures and the $t = 1$ Line-Graph Clique Bound -/

section Conjectures

private lemma maxDegree_congr_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (G : SimpleGraph α) [DecidableRel G.Adj]
    [DecidableRel (comapEquivGraph e G).Adj] :
    (comapEquivGraph e G).maxDegree = G.maxDegree := by
  let G' := comapEquivGraph e G
  let iso := comapEquivIso e G
  have hdeg : ∀ x : α, G'.degree (e x) = G.degree x := fun x ↦ by
    rw [← G'.card_neighborSet_eq_degree, ← G.card_neighborSet_eq_degree,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact (natCard_neighborSet_congr iso x).symm
  have hdeg' : ∀ y : β, G'.degree y = G.degree (e.symm y) := fun y ↦ by
    rw [← G'.card_neighborSet_eq_degree, ← G.card_neighborSet_eq_degree,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact natCard_neighborSet_congr iso.symm y
  refine le_antisymm
    (G'.maxDegree_le_of_forall_degree_le G.maxDegree fun y ↦ by
      rw [hdeg' y]
      exact G.degree_le_maxDegree (e.symm y))
    (G.maxDegree_le_of_forall_degree_le G'.maxDegree fun x ↦ by
      rw [← hdeg x]
      exact G'.degree_le_maxDegree (e x))

/-- The **Erdős–Nešetřil Strong Chromatic Index Conjecture** (1985): every finite simple graph $G$
satisfies $\chi'_s(G) \le \frac{5}{4} \Delta(G)^2$. -/
def ErdosNesetrilStrongChromaticConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (G.strongChromaticIndex.toNat : ℝ) ≤ (5 / 4 : ℝ) * (G.maxDegree : ℝ) ^ 2

/-- Definitional unfolding of `SimpleGraph.ErdosNesetrilStrongChromaticConjecture`. -/
theorem erdosNesetrilStrongChromaticConjecture_def :
    ErdosNesetrilStrongChromaticConjecture =
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (G.strongChromaticIndex.toNat : ℝ) ≤ (5 / 4 : ℝ) * (G.maxDegree : ℝ) ^ 2) := by
  rfl

@[simp, grind =]
theorem erdosNesetrilStrongChromaticConjecture_iff :
    ErdosNesetrilStrongChromaticConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (G.strongChromaticIndex.toNat : ℝ) ≤ (5 / 4 : ℝ) * (G.maxDegree : ℝ) ^ 2 := Iff.rfl

/-- Universe-polymorphic equivalence for `SimpleGraph.ErdosNesetrilStrongChromaticConjecture`
over arbitrary `Fintype` vertex types. -/
theorem erdosNesetrilStrongChromaticConjecture_iff_forall.{u} :
    ErdosNesetrilStrongChromaticConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (G.strongChromaticIndex.toNat : ℝ) ≤ (5 / 4 : ℝ) * (G.maxDegree : ℝ) ^ 2 := by
  refine ⟨fun h V _ G hDec ↦ ?_, fun h n G hDec ↦ ?_⟩
  · let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let instDec : DecidableRel (comapEquivGraph e G).Adj := fun i j ↦
      hDec (e.symm i) (e.symm j)
    have hchi : G.strongChromaticIndex = (comapEquivGraph e G).strongChromaticIndex :=
      strongChromaticIndex_congr (comapEquivIso e G)
    have hmax : @maxDegree _ (comapEquivGraph e G) _ instDec = G.maxDegree :=
      @maxDegree_congr_equiv _ _ _ _ e G hDec instDec
    rw [hchi, ← hmax]
    exact @h (Fintype.card V) (comapEquivGraph e G) instDec
  · let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let instDec : DecidableRel (comapEquivGraph e G).Adj := fun i j ↦
      hDec (e.symm i) (e.symm j)
    have hchi : G.strongChromaticIndex = (comapEquivGraph e G).strongChromaticIndex :=
      strongChromaticIndex_congr (comapEquivIso e G)
    have hmax : @maxDegree _ (comapEquivGraph e G) _ instDec = G.maxDegree :=
      @maxDegree_congr_equiv _ _ _ _ e G hDec instDec
    rw [hchi, ← hmax]
    exact @h (ULift.{u} (Fin n)) inferInstance (comapEquivGraph e G) instDec

/-- The **Strong Clique Conjecture** (Faudree–Schelp–Gyárfás–Tuza, 1990): every finite simple
graph $G$ satisfies $\omega_s(G) \le \frac{5}{4} \Delta(G)^2$. -/
def StrongCliqueConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (G.strongCliqueIndex : ℝ) ≤ (5 / 4 : ℝ) * (G.maxDegree : ℝ) ^ 2

/-- Definitional unfolding of `SimpleGraph.StrongCliqueConjecture`. -/
theorem strongCliqueConjecture_def :
    StrongCliqueConjecture =
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (G.strongCliqueIndex : ℝ) ≤ (5 / 4 : ℝ) * (G.maxDegree : ℝ) ^ 2) := by
  rfl

@[simp, grind =]
theorem strongCliqueConjecture_iff :
    StrongCliqueConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (G.strongCliqueIndex : ℝ) ≤ (5 / 4 : ℝ) * (G.maxDegree : ℝ) ^ 2 := Iff.rfl

/-- Universe-polymorphic equivalence for `SimpleGraph.StrongCliqueConjecture` over arbitrary
`Fintype` vertex types. -/
theorem strongCliqueConjecture_iff_forall.{u} :
    StrongCliqueConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (G.strongCliqueIndex : ℝ) ≤ (5 / 4 : ℝ) * (G.maxDegree : ℝ) ^ 2 := by
  refine ⟨fun h V _ G hDec ↦ ?_, fun h n G hDec ↦ ?_⟩
  · let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let instDec : DecidableRel (comapEquivGraph e G).Adj := fun i j ↦
      hDec (e.symm i) (e.symm j)
    have hclq : G.strongCliqueIndex = (comapEquivGraph e G).strongCliqueIndex :=
      strongCliqueIndex_congr (comapEquivIso e G)
    have hmax : @maxDegree _ (comapEquivGraph e G) _ instDec = G.maxDegree :=
      @maxDegree_congr_equiv _ _ _ _ e G hDec instDec
    rw [hclq, ← hmax]
    exact @h (Fintype.card V) (comapEquivGraph e G) instDec
  · let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let instDec : DecidableRel (comapEquivGraph e G).Adj := fun i j ↦
      hDec (e.symm i) (e.symm j)
    have hclq : G.strongCliqueIndex = (comapEquivGraph e G).strongCliqueIndex :=
      strongCliqueIndex_congr (comapEquivIso e G)
    have hmax : @maxDegree _ (comapEquivGraph e G) _ instDec = G.maxDegree :=
      @maxDegree_congr_equiv _ _ _ _ e G hDec instDec
    rw [hclq, ← hmax]
    exact @h (ULift.{u} (Fin n)) inferInstance (comapEquivGraph e G) instDec

private def mapIsoSubgraph {α β : Type*} {G : SimpleGraph α} {G' : SimpleGraph β}
    (f : G ≃g G') (H : G.Subgraph) : G'.Subgraph where
  verts := f '' H.verts
  Adj x y := H.Adj (f.symm x) (f.symm y)
  adj_sub h := by simpa using f.map_rel_iff.mpr (H.adj_sub h)
  edge_vert h := ⟨f.symm _, H.edge_vert h, f.apply_symm_apply _⟩
  symm := ⟨fun _ _ h ↦ h.symm⟩

private def mapIsoSubgraphCoeIso {α β : Type*} {G : SimpleGraph α} {G' : SimpleGraph β}
    (f : G ≃g G') (H : G.Subgraph) : H.coe ≃g (mapIsoSubgraph f H).coe where
  toEquiv :=
    { toFun := fun x ↦ ⟨f x.val, ⟨x.val, x.property, rfl⟩⟩
      invFun := fun y ↦ ⟨f.symm y.val, by
        rcases y.property with ⟨x, hx, hfx⟩
        simpa [← hfx] using hx⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp }
  map_rel_iff' := by
    intro x y
    change H.Adj (f.symm (f x.val)) (f.symm (f y.val)) ↔ H.Adj x.val y.val
    simp

private lemma mapIsoSubgraph_ncard_edgeSet {α β : Type*} {G : SimpleGraph α} {G' : SimpleGraph β}
    (f : G ≃g G') (H : G.Subgraph) :
    (mapIsoSubgraph f H).edgeSet.ncard = H.edgeSet.ncard := by
  have himg : Sym2.map f '' H.edgeSet = (mapIsoSubgraph f H).edgeSet := by
    ext e
    constructor
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ u v =>
        change H.Adj (f.symm (f u)) (f.symm (f v))
        simpa using Subgraph.mem_edgeSet.mp he'
    · intro he
      induction e using Sym2.ind with
      | _ x y =>
        refine ⟨s(f.symm x, f.symm y), Subgraph.mem_edgeSet.mpr he, by simp⟩
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective f.injective)]

private lemma mapIsoSubgraph_isStrongClique {α β : Type*} {G : SimpleGraph α} {G' : SimpleGraph β}
    (f : G ≃g G') {H : G.Subgraph} (hH : H.IsStrongClique) :
    (mapIsoSubgraph f H).IsStrongClique := by
  refine Subgraph.isStrongClique_of_adj fun x₁ y₁ x₂ y₂ h₁ h₂ ↦ ?_
  rcases hH.eq_or_adj_of_adj h₁ h₂ with h | h | h | h | h | h | h | h
  · exact Or.inl (f.symm.injective h)
  · exact Or.inr (Or.inl (f.symm.injective h))
  · exact Or.inr (Or.inr (Or.inl (f.symm.injective h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (f.symm.injective h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa using f.map_rel_iff.mpr h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa using f.map_rel_iff.mpr h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (by simpa using f.map_rel_iff.mpr h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (by simpa using f.map_rel_iff.mpr h)))))))

private lemma mapIsoSubgraph_oreDegree {α β : Type*} [Finite α] [Finite β]
    {G : SimpleGraph α} {G' : SimpleGraph β} (f : G ≃g G') (H : G.Subgraph) :
    (mapIsoSubgraph f H).oreDegree = H.oreDegree := by
  refine le_antisymm ?_ ?_
  · rw [Subgraph.oreDegree_le_iff]
    intro x y hxy
    have hx : Nat.card (G'.neighborSet x) = Nat.card (G.neighborSet (f.symm x)) := by
      simpa using (natCard_neighborSet_congr f (f.symm x)).symm
    have hy : Nat.card (G'.neighborSet y) = Nat.card (G.neighborSet (f.symm y)) := by
      simpa using (natCard_neighborSet_congr f (f.symm y)).symm
    rw [hx, hy]
    exact H.le_oreDegree_of_adj hxy
  · rw [Subgraph.oreDegree_le_iff]
    intro u v huv
    have hxy : (mapIsoSubgraph f H).Adj (f u) (f v) := by
      change H.Adj (f.symm (f u)) (f.symm (f v))
      simpa using huv
    rw [natCard_neighborSet_congr f u, natCard_neighborSet_congr f v]
    exact (mapIsoSubgraph f H).le_oreDegree_of_adj hxy

/-- The **Faron–Postle Bipartite Strong Clique Conjecture** (2019): for every bipartite strong
clique subgraph $H \le G$ of a finite simple graph $G$, $|E(H)| \le \frac{1}{4} \sigma_G(H)^2$. -/
def FaronPostleBipartiteConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (H : G.Subgraph),
    H.coe.IsBipartite → H.IsStrongClique →
      (H.edgeSet.ncard : ℝ) ≤ (1 / 4 : ℝ) * (H.oreDegree : ℝ) ^ 2

/-- Definitional unfolding of `SimpleGraph.FaronPostleBipartiteConjecture`. -/
theorem faronPostleBipartiteConjecture_def :
    FaronPostleBipartiteConjecture =
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (H : G.Subgraph),
        H.coe.IsBipartite → H.IsStrongClique →
          (H.edgeSet.ncard : ℝ) ≤ (1 / 4 : ℝ) * (H.oreDegree : ℝ) ^ 2) := by
  rfl

@[simp, grind =]
theorem faronPostleBipartiteConjecture_iff :
    FaronPostleBipartiteConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (H : G.Subgraph),
        H.coe.IsBipartite → H.IsStrongClique →
          (H.edgeSet.ncard : ℝ) ≤ (1 / 4 : ℝ) * (H.oreDegree : ℝ) ^ 2 := Iff.rfl

/-- Universe-polymorphic equivalence for `SimpleGraph.FaronPostleBipartiteConjecture` over
arbitrary `Finite` vertex types. -/
theorem faronPostleBipartiteConjecture_iff_forall.{u} :
    FaronPostleBipartiteConjecture ↔
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (H : G.Subgraph),
        H.coe.IsBipartite → H.IsStrongClique →
          (H.edgeSet.ncard : ℝ) ≤ (1 / 4 : ℝ) * (H.oreDegree : ℝ) ^ 2 := by
  refine ⟨fun h V _ G H hbip hsc ↦ ?_, fun h n G H hbip hsc ↦ ?_⟩
  · cases nonempty_fintype V
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let iso := comapEquivIso e G
    have hbip' : (mapIsoSubgraph iso H).coe.IsBipartite :=
      hbip.of_hom (mapIsoSubgraphCoeIso iso H).symm.toHom
    have hsc' : (mapIsoSubgraph iso H).IsStrongClique := mapIsoSubgraph_isStrongClique iso hsc
    rw [← mapIsoSubgraph_ncard_edgeSet iso H, ← mapIsoSubgraph_oreDegree iso H]
    exact h (Fintype.card V) (comapEquivGraph e G) (mapIsoSubgraph iso H) hbip' hsc'
  · let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let iso := comapEquivIso e G
    have hbip' : (mapIsoSubgraph iso H).coe.IsBipartite :=
      hbip.of_hom (mapIsoSubgraphCoeIso iso H).symm.toHom
    have hsc' : (mapIsoSubgraph iso H).IsStrongClique := mapIsoSubgraph_isStrongClique iso hsc
    rw [← mapIsoSubgraph_ncard_edgeSet iso H, ← mapIsoSubgraph_oreDegree iso H]
    exact @h (ULift.{u} (Fin n)) inferInstance (comapEquivGraph e G) (mapIsoSubgraph iso H)
      hbip' hsc'

/-- The **Cubic Edge Degree-Diameter Conjecture** (Cambie–Cames van Batenburg–de Joannis de
Verclos–Kang, 2022): for every integer $\Delta \ge 1$, the $t = 3$ edge degree-diameter threshold
satisfies $h_3(\Delta) \le \Delta^3 - \Delta^2 + \Delta + 2$. -/
def EdgeDegDiamPowerThreeConjecture : Prop :=
  ∀ Δ : ℕ, 1 ≤ Δ → edgeDegDiamNum 3 Δ ≤ Δ ^ 3 - Δ ^ 2 + Δ + 2

/-- Definitional unfolding of `SimpleGraph.EdgeDegDiamPowerThreeConjecture`. -/
theorem edgeDegDiamPowerThreeConjecture_def :
    EdgeDegDiamPowerThreeConjecture =
      (∀ Δ : ℕ, 1 ≤ Δ → edgeDegDiamNum 3 Δ ≤ Δ ^ 3 - Δ ^ 2 + Δ + 2) := by
  rfl

@[simp, grind =]
theorem edgeDegDiamPowerThreeConjecture_iff :
    EdgeDegDiamPowerThreeConjecture ↔
      ∀ Δ : ℕ, 1 ≤ Δ → edgeDegDiamNum 3 Δ ≤ Δ ^ 3 - Δ ^ 2 + Δ + 2 :=
  Iff.rfl

/-- The **Asymptotic Edge Degree-Diameter Conjecture** (Cambie–Cames van Batenburg–de Joannis de
Verclos–Kang, 2022): for every integer $t \ge 3$ and every $\varepsilon > 0$,
$h_t(\Delta) \le (1 + \varepsilon) \Delta^t$ for all sufficiently large $\Delta$. -/
def EdgeDegDiamAsymptoticConjecture : Prop :=
  ∀ t : ℕ, 3 ≤ t → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ Δ : ℕ in Filter.atTop, (edgeDegDiamNum t Δ : ℝ) ≤ (1 + ε) * (Δ : ℝ) ^ t

/-- Definitional unfolding of `SimpleGraph.EdgeDegDiamAsymptoticConjecture`. -/
theorem edgeDegDiamAsymptoticConjecture_def :
    EdgeDegDiamAsymptoticConjecture =
      (∀ t : ℕ, 3 ≤ t → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ Δ : ℕ in Filter.atTop, (edgeDegDiamNum t Δ : ℝ) ≤ (1 + ε) * (Δ : ℝ) ^ t) := by
  rfl

@[simp, grind =]
theorem edgeDegDiamAsymptoticConjecture_iff :
    EdgeDegDiamAsymptoticConjecture ↔
      ∀ t : ℕ, 3 ≤ t → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ Δ : ℕ in Filter.atTop, (edgeDegDiamNum t Δ : ℝ) ≤ (1 + ε) * (Δ : ℝ) ^ t :=
  Iff.rfl

/-- Explicit threshold characterization of `SimpleGraph.EdgeDegDiamAsymptoticConjecture`. -/
theorem edgeDegDiamAsymptoticConjecture_iff_exists :
    EdgeDegDiamAsymptoticConjecture ↔
      ∀ t : ℕ, 3 ≤ t → ∀ ε : ℝ, 0 < ε →
        ∃ Δ₀ : ℕ, ∀ Δ : ℕ, Δ₀ ≤ Δ → (edgeDegDiamNum t Δ : ℝ) ≤ (1 + ε) * (Δ : ℝ) ^ t := by
  simp only [edgeDegDiamAsymptoticConjecture_iff, Filter.eventually_atTop]

/-- The Erdős–Nešetřil Strong Chromatic Index Conjecture implies the Strong Clique Conjecture. -/
theorem ErdosNesetrilStrongChromaticConjecture.strongCliqueConjecture
    (h : ErdosNesetrilStrongChromaticConjecture) : StrongCliqueConjecture := by
  intro n G _
  have hle : (G.strongCliqueIndex : ℝ) ≤ (G.strongChromaticIndex.toNat : ℝ) :=
    Nat.cast_le.mpr G.strongCliqueIndex_le_toNat_strongChromaticIndex
  exact hle.trans (h n G)

private lemma sym2_eq_of_mem_of_ne {V : Type*} {e : Sym2 V} {v w : V}
    (hv : v ∈ e) (hw : w ∈ e) (hvw : v ≠ w) : e = s(v, w) := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff] at hv hw
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    · exact False.elim (hvw rfl)
    · rfl
    · exact Sym2.eq_swap
    · exact False.elim (hvw rfl)

/-- Base-case ($t = 1$) clique bound on the line graph: in any finite simple graph $G$, every
clique in $L(G)$ is either a star of size at most $\Delta(G)$ or the three edges of a triangle
$K_3$ (forcing $\Delta(G) \ge 2$), whence $\omega(L(G)) \le \frac{3}{2} \Delta(G)$. -/
theorem cliqueNum_lineGraph_le_three_halves_maxDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.lineGraph.cliqueNum : ℝ) ≤ (3 / 2 : ℝ) * (G.maxDegree : ℝ) := by
  classical
  suffices hnat : 2 * G.lineGraph.cliqueNum ≤ 3 * G.maxDegree by
    have hcast : (2 : ℝ) * (G.lineGraph.cliqueNum : ℝ) ≤ 3 * (G.maxDegree : ℝ) := by
      exact_mod_cast hnat
    linarith
  obtain ⟨s, hs⟩ := G.lineGraph.exists_isNClique_cliqueNum
  rw [← hs.card_eq]
  rcases lt_or_ge s.card 2 with hlt | hge
  · interval_cases hcard : s.card
    · simp
    · obtain ⟨e, _⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hpos : 1 ≤ G.maxDegree :=
          (Nat.succ_le_of_lt (((G.mem_edgeSet).mp he).degree_pos_left)).trans
            (G.degree_le_maxDegree u)
        omega
  · obtain ⟨e₁, he₁, e₂, he₂, hne₁₂⟩ := Finset.one_lt_card.mp hge
    have hadj₁₂ : G.lineGraph.Adj e₁ e₂ := hs.isClique he₁ he₂ hne₁₂
    obtain ⟨_, u, hu₁, hu₂⟩ := lineGraph_adj_iff_exists.mp hadj₁₂
    by_cases hstar : ∀ e ∈ s, u ∈ (e : Sym2 V)
    · have hinj : s.card ≤ (G.incidenceFinset u).card := by
        refine Finset.card_le_card_of_injOn (fun e ↦ (e : Sym2 V))
          (fun e hes ↦ G.mem_incidenceFinset.mpr ⟨e.property, hstar e hes⟩) ?_
        intro a _ b _ hab
        exact Subtype.ext hab
      have hle : s.card ≤ G.maxDegree :=
        hinj.trans ((G.card_incidenceFinset_eq_degree u).trans_le (G.degree_le_maxDegree u))
      omega
    · push Not at hstar
      obtain ⟨e₃, he₃, hu₃⟩ := hstar
      obtain ⟨v, huv_ne, he₁_eq⟩ : ∃ v, u ≠ v ∧ (e₁ : Sym2 V) = s(u, v) := by
        obtain ⟨v, hv⟩ := Sym2.mem_iff_exists.mp hu₁
        refine ⟨v, ?_, hv⟩
        rintro rfl
        exact G.not_isDiag_of_mem_edgeSet e₁.property (hv ▸ Sym2.mk_isDiag_iff.mpr rfl)
      obtain ⟨w, huw_ne, he₂_eq⟩ : ∃ w, u ≠ w ∧ (e₂ : Sym2 V) = s(u, w) := by
        obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hu₂
        refine ⟨w, ?_, hw⟩
        rintro rfl
        exact G.not_isDiag_of_mem_edgeSet e₂.property (hw ▸ Sym2.mk_isDiag_iff.mpr rfl)
      have hvw_ne : v ≠ w := by
        rintro rfl
        exact hne₁₂ (Subtype.ext (he₁_eq.trans he₂_eq.symm))
      have he₃_ne₁ : e₃ ≠ e₁ := fun h ↦ hu₃ (h ▸ hu₁)
      have he₃_ne₂ : e₃ ≠ e₂ := fun h ↦ hu₃ (h ▸ hu₂)
      have hv₃ : v ∈ (e₃ : Sym2 V) := by
        obtain ⟨_, z, hz₃, hz₁⟩ := lineGraph_adj_iff_exists.mp (hs.isClique he₃ he₁ he₃_ne₁)
        rw [he₁_eq, Sym2.mem_iff] at hz₁
        rcases hz₁ with rfl | rfl
        · exact False.elim (hu₃ hz₃)
        · exact hz₃
      have hw₃ : w ∈ (e₃ : Sym2 V) := by
        obtain ⟨_, z, hz₃, hz₂⟩ := lineGraph_adj_iff_exists.mp (hs.isClique he₃ he₂ he₃_ne₂)
        rw [he₂_eq, Sym2.mem_iff] at hz₂
        rcases hz₂ with rfl | rfl
        · exact False.elim (hu₃ hz₃)
        · exact hz₃
      have he₃_eq : (e₃ : Sym2 V) = s(v, w) := sym2_eq_of_mem_of_ne hv₃ hw₃ hvw_ne
      have hsub : s ⊆ {e₁, e₂, e₃} := by
        intro e hes
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hue : u ∈ (e : Sym2 V)
        · have he_ne₃ : e ≠ e₃ := fun h ↦ hu₃ (h ▸ hue)
          obtain ⟨_, z, hze, hz₃⟩ := lineGraph_adj_iff_exists.mp (hs.isClique hes he₃ he_ne₃)
          rw [he₃_eq, Sym2.mem_iff] at hz₃
          rcases hz₃ with rfl | rfl
          · exact Or.inl (Subtype.ext
              ((sym2_eq_of_mem_of_ne hue hze huv_ne).trans he₁_eq.symm))
          · exact Or.inr (Or.inl (Subtype.ext
              ((sym2_eq_of_mem_of_ne hue hze huw_ne).trans he₂_eq.symm)))
        · have he_ne₁ : e ≠ e₁ := fun h ↦ hue (h ▸ hu₁)
          have he_ne₂ : e ≠ e₂ := fun h ↦ hue (h ▸ hu₂)
          have hve : v ∈ (e : Sym2 V) := by
            obtain ⟨_, z, hze, hz₁⟩ := lineGraph_adj_iff_exists.mp (hs.isClique hes he₁ he_ne₁)
            rw [he₁_eq, Sym2.mem_iff] at hz₁
            rcases hz₁ with rfl | rfl
            · exact False.elim (hue hze)
            · exact hze
          have hwe : w ∈ (e : Sym2 V) := by
            obtain ⟨_, z, hze, hz₂⟩ := lineGraph_adj_iff_exists.mp (hs.isClique hes he₂ he_ne₂)
            rw [he₂_eq, Sym2.mem_iff] at hz₂
            rcases hz₂ with rfl | rfl
            · exact False.elim (hue hze)
            · exact hze
          exact Or.inr (Or.inr (Subtype.ext
            ((sym2_eq_of_mem_of_ne hve hwe hvw_ne).trans he₃_eq.symm)))
      have hcard3 : s.card ≤ 3 :=
        (Finset.card_le_card hsub).trans Finset.card_le_three
      have hdeg2 : 2 ≤ G.maxDegree := by
        have hvw_sub : ({v, w} : Finset V) ⊆ G.neighborFinset u := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hxv | hxw
          · subst x
            exact (G.mem_neighborFinset u v).mpr ((G.mem_edgeSet).mp (he₁_eq ▸ e₁.property))
          · subst x
            exact (G.mem_neighborFinset u w).mpr ((G.mem_edgeSet).mp (he₂_eq ▸ e₂.property))
        have hc2 : ({v, w} : Finset V).card = 2 := Finset.card_pair hvw_ne
        calc
          2 = ({v, w} : Finset V).card := hc2.symm
          _ ≤ (G.neighborFinset u).card := Finset.card_le_card hvw_sub
          _ = G.degree u := G.card_neighborFinset_eq_degree u
          _ ≤ G.maxDegree := G.degree_le_maxDegree u
      omega

end Conjectures

end SimpleGraph
