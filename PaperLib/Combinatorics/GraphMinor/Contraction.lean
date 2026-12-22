module

public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

/-!
# Branch-Set Minor Models, Partition Quotients, and Single-Edge Contractions

This module develops connected-partition quotient graphs, single-edge contractions, stepwise
contraction decompositions, exact edge-contraction counting, edge-plus-branch-excess bounds, and
finite minor antisymmetry on `SimpleGraph`:

1. **Supports, connected equivalence relations, quotient graphs, and single-edge contractions
   (`SimpleGraph.minorModelSupp`, `SimpleGraph.IsConnectedSetoid`, `SimpleGraph.quotientGraph`,
   `SimpleGraph.edgeSetoid`, `SimpleGraph.contractProj`, `SimpleGraph.contractEdge`)**: support
   unions of branch-set families, $G$-connected equivalence relations, quotient simple graphs,
   single-edge equivalence relations, and single-edge contractions.
2. **Subgraph monotonicity, connected quotients, and quotient characterization**: minor containment
   from subgraph copies, graph embeddings, induced subgraphs, spanning subgraphs, and disjoint
   sums; minor models induced by $G$-connected equivalence relations; characterization of
   `SimpleGraph.IsMinor` via connected quotients of induced subgraphs; single-edge contraction
   minors; and isomorphism under degenerate diagonal contractions.
3. **Exact contraction counting, `SimpleGraph.IsStepMinor` equivalence, excess bounds, and finite
   antisymmetry**: exact vertex and common-neighbor edge-count formulas under single-edge
   contraction, connectedness invariance, equivalence between `SimpleGraph.IsMinor` and
   `SimpleGraph.IsStepMinor` on finite graphs, the edge-plus-branch-excess inequality, and
   isomorphism of mutually minor-equivalent finite simple graphs.
4. **Nontrivial separation witnesses**: positive and negative witnesses on `Fin 3` and `Fin 4`
   separating `SimpleGraph.IsConnectedSetoid` and `SimpleGraph.IsStepMinor`.

## Main declarations

* `SimpleGraph.minorModelSupp`, `SimpleGraph.IsConnectedSetoid`, `SimpleGraph.quotientGraph`,
  `SimpleGraph.edgeSetoid`, `SimpleGraph.contractProj`, `SimpleGraph.contractEdge`, together with
  `SimpleGraph.minorModelSupp_def`, `SimpleGraph.mem_minorModelSupp_iff`,
  `SimpleGraph.isConnectedSetoid_def`, `SimpleGraph.isConnectedSetoid_iff`,
  `SimpleGraph.quotientGraph_def`, `SimpleGraph.quotientGraph_adj_iff`,
  `SimpleGraph.edgeSetoid_rel_iff`, `SimpleGraph.contractProj_def`,
  `SimpleGraph.contractProj_eq_iff`, `SimpleGraph.contractEdge_def`, and
  `SimpleGraph.contractEdge_adj_iff`.
* `SimpleGraph.Copy.isMinor`, `SimpleGraph.IsContained.isMinor`, `SimpleGraph.IsMinor.of_le`,
  `SimpleGraph.Embedding.isMinor`, `SimpleGraph.isMinor_induce`, `SimpleGraph.IsMinor.sum`,
  `SimpleGraph.IsMinor.nonempty`, `SimpleGraph.IsMinor.eq_bot_of_eq_bot`,
  `SimpleGraph.minorModelSupp_preimage_quotientMk`,
  `SimpleGraph.IsConnectedSetoid.isMinorModel_preimage`,
  `SimpleGraph.IsConnectedSetoid.isMinor_quotientGraph`,
  `SimpleGraph.isMinor_iff_exists_induce_quotientGraph`,
  `SimpleGraph.Adj.isConnectedSetoid_edgeSetoid`,
  `SimpleGraph.isConnectedSetoid_edgeSetoid_of_mem_edgeSet`,
  `SimpleGraph.Adj.isMinor_contractEdge`, `SimpleGraph.isMinor_contractEdge_of_mem_edgeSet`, and
  `SimpleGraph.contractEdgeDiagIso`.
* `SimpleGraph.Adj.natCard_quotient_edgeSetoid_add_one`,
  `SimpleGraph.Adj.card_quotient_edgeSetoid_add_one`,
  `SimpleGraph.Adj.ncard_edgeSet_eq_ncard_contractEdge_add`,
  `SimpleGraph.Adj.ncard_edgeSet_contractEdge_add_one_le`,
  `SimpleGraph.Adj.connected_contractEdge_iff`, `SimpleGraph.IsStepMinor`,
  `SimpleGraph.IsStepMinor.isMinor`, `SimpleGraph.isMinor_iff_isStepMinor`,
  `SimpleGraph.IsMinorModel.ncard_edgeSet_add_sum_branch_excess_le`,
  `SimpleGraph.IsMinor.ncard_edgeSet_le`, and `SimpleGraph.IsMinor.nonempty_iso_of_isMinor`.
* `SimpleGraph.isConnectedSetoid_pathGraph_three_zero_one`,
  `SimpleGraph.not_isConnectedSetoid_pathGraph_three_zero_two`,
  `SimpleGraph.exists_isConnectedSetoid_and_not_fin3`,
  `SimpleGraph.isStepMinor_completeGraph_fin3_cycleGraph_four`,
  `SimpleGraph.not_isStepMinor_completeGraph_fin3_pathGraph_three`, and
  `SimpleGraph.exists_isStepMinor_and_not_fin4`.

## References

* Sariel Har-Peled, Kent Quanrud, *Notes on Approximation Algorithms for Polynomial-Expansion
  and Low-Density Graphs*, arXiv:1603.03098 (2016) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

universe u

section Definitions

variable {W V : Type*}

/-- The support $\mathrm{supp}(B) := \bigcup_{u \in W} B(u) \subseteq V$ of a branch-set family
$B \colon W \to \mathcal{P}(V)$. -/
def minorModelSupp (B : W → Set V) : Set V := ⋃ u, B u

/-- Definitional expansion of `SimpleGraph.minorModelSupp`. -/
lemma minorModelSupp_def (B : W → Set V) : minorModelSupp B = ⋃ u, B u := rfl

/-- Membership characterization for `SimpleGraph.minorModelSupp`: a vertex lies in the support
of `B` if and only if it belongs to some branch set `B u`. -/
@[simp, grind =]
lemma mem_minorModelSupp_iff {B : W → Set V} {x : V} : x ∈ minorModelSupp B ↔ ∃ u, x ∈ B u :=
  Set.mem_iUnion

/-- An equivalence relation `s` on `V` is *$G$-connected* (`SimpleGraph.IsConnectedSetoid G s`) if
every equivalence class `{x : V | s.r x v}` induces a connected subgraph of `G`. -/
def IsConnectedSetoid (G : SimpleGraph V) (s : Setoid V) : Prop :=
  ∀ v : V, (G.induce {x | s.r x v}).Connected

/-- Definitional expansion of `SimpleGraph.IsConnectedSetoid`. -/
lemma isConnectedSetoid_def (G : SimpleGraph V) (s : Setoid V) :
    G.IsConnectedSetoid s = ∀ v : V, (G.induce {x | s.r x v}).Connected := rfl

/-- Characterization of `SimpleGraph.IsConnectedSetoid`: `s` is $G$-connected if and only if every
equivalence class `{x | s.r x v}` induces a connected subgraph of `G`. -/
@[simp, grind =]
lemma isConnectedSetoid_iff (G : SimpleGraph V) (s : Setoid V) :
    G.IsConnectedSetoid s ↔ ∀ v : V, (G.induce {x | s.r x v}).Connected := Iff.rfl

/-- The quotient simple graph $G / s$ on `Quotient s` obtained by pushing `G` forward along the
quotient projection `Quotient.mk s`. -/
def quotientGraph (G : SimpleGraph V) (s : Setoid V) : SimpleGraph (Quotient s) :=
  G.map (Quotient.mk s)

/-- Definitional expansion of `SimpleGraph.quotientGraph`. -/
lemma quotientGraph_def (G : SimpleGraph V) (s : Setoid V) :
    G.quotientGraph s = G.map (Quotient.mk s) := rfl

/-- Adjacency characterization for `SimpleGraph.quotientGraph`: distinct equivalence classes
`c₁, c₂ : Quotient s` are adjacent in `G.quotientGraph s` if and only if some edge of `G` connects
a representative of `c₁` to a representative of `c₂`. -/
@[simp, grind =]
lemma quotientGraph_adj_iff {G : SimpleGraph V} {s : Setoid V} {c₁ c₂ : Quotient s} :
    (G.quotientGraph s).Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧ ∃ x y : V, G.Adj x y ∧ Quotient.mk s x = c₁ ∧ Quotient.mk s y = c₂ := Iff.rfl

/-- The equivalence relation $\sim_e$ on `V` identifying the two members of an unordered pair
`e : Sym2 V`, characterized by `x = y ∨ s(x, y) = e`. -/
@[instance_reducible]
def edgeSetoid (e : Sym2 V) : Setoid V where
  r x y := x = y ∨ s(x, y) = e
  iseqv := by
    refine ⟨fun _ ↦ Or.inl rfl, fun h ↦ ?_, fun hxy hyz ↦ ?_⟩
    · exact h.elim (fun h ↦ Or.inl h.symm) fun h ↦ Or.inr (Sym2.eq_swap.trans h)
    · rcases hxy with rfl | hxy
      · exact hyz
      · rcases hyz with rfl | hyz
        · exact Or.inr hxy
        · exact (Sym2.eq_iff.mp (hxy.trans hyz.symm)).elim
            (fun ⟨h, _⟩ ↦ h ▸ Or.inr hyz) fun ⟨h, _⟩ ↦ Or.inl h

/-- Unfolding characterization of the relation `SimpleGraph.edgeSetoid`. -/
@[simp]
lemma edgeSetoid_rel_iff {e : Sym2 V} {x y : V} :
    (edgeSetoid e).r x y ↔ x = y ∨ s(x, y) = e := Iff.rfl

/-- Canonical quotient projection `V → Quotient (edgeSetoid e)` for single-edge contraction along
`e : Sym2 V`. -/
def contractProj (e : Sym2 V) : V → Quotient (edgeSetoid e) := Quotient.mk (edgeSetoid e)

/-- Definitional expansion of `SimpleGraph.contractProj`. -/
lemma contractProj_def (e : Sym2 V) : contractProj e = Quotient.mk (edgeSetoid e) := rfl

/-- Equality characterization for `SimpleGraph.contractProj`: two vertices have the same image under
`contractProj e` if and only if they are equal or form the unordered pair `e`. -/
@[simp, grind =]
lemma contractProj_eq_iff {e : Sym2 V} {x y : V} :
    contractProj e x = contractProj e y ↔ x = y ∨ s(x, y) = e := Quotient.eq

/-- The single-edge contraction $G / e$ of a simple graph `G` along an unordered pair
`e : Sym2 V`, defined as the quotient simple graph `G.quotientGraph (edgeSetoid e)`. -/
def contractEdge (G : SimpleGraph V) (e : Sym2 V) : SimpleGraph (Quotient (edgeSetoid e)) :=
  G.quotientGraph (edgeSetoid e)

/-- Definitional expansion of `SimpleGraph.contractEdge`. -/
lemma contractEdge_def (G : SimpleGraph V) (e : Sym2 V) :
    G.contractEdge e = G.quotientGraph (edgeSetoid e) := rfl

/-- Adjacency characterization for `SimpleGraph.contractEdge`: distinct classes `c₁, c₂` are
adjacent in `G.contractEdge e` if and only if some edge of `G` connects a representative of `c₁` to
a representative of `c₂`. -/
@[simp, grind =]
lemma contractEdge_adj_iff {G : SimpleGraph V} {e : Sym2 V} {c₁ c₂ : Quotient (edgeSetoid e)} :
    (G.contractEdge e).Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧ ∃ x y : V, G.Adj x y ∧ contractProj e x = c₁ ∧ contractProj e y = c₂ := Iff.rfl

end Definitions

section SubgraphAndQuotientMinors

variable {W W₁ W₂ V V₁ V₂ : Type*}

/-- Every subgraph copy `f : Copy H G` exhibits `H` as a minor of `G`. -/
theorem Copy.isMinor {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G) : IsMinor H G :=
  IsMinor.of_injective_of_adj f.injective fun _ _ hadj ↦ f.toHom.map_adj hadj

/-- If `G` contains a subgraph isomorphic to `H` (`H ⊑ G`), then `H` is a minor of `G`. -/
theorem IsContained.isMinor {H : SimpleGraph W} {G : SimpleGraph V} (h : H ⊑ G) : IsMinor H G :=
  let ⟨f⟩ := h; f.isMinor

/-- Every spanning subgraph `G₁ ≤ G₂` on the same vertex type is a minor of `G₂`. -/
theorem IsMinor.of_le {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) : IsMinor G₁ G₂ :=
  (Copy.ofLE G₁ G₂ h).isMinor

/-- Every induced subgraph embedding `f : H ↪g G` exhibits `H` as a minor of `G`. -/
theorem Embedding.isMinor {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G) : IsMinor H G :=
  f.toCopy.isMinor

/-- Every induced subgraph `G.induce S` on `S : Set V` is a minor of `G`. -/
theorem isMinor_induce (G : SimpleGraph V) (S : Set V) : IsMinor (G.induce S) G :=
  (Embedding.induce S).isMinor

/-- Disjoint graph sums preserve the minor relation: if `IsMinor H₁ G₁` and `IsMinor H₂ G₂`, then
`IsMinor (H₁ ⊕g H₂) (G₁ ⊕g G₂)`. -/
theorem IsMinor.sum {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : IsMinor H₁ G₁) (h₂ : IsMinor H₂ G₂) : IsMinor (H₁ ⊕g H₂) (G₁ ⊕g G₂) := by
  rw [isMinor_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨B₁, hB₁⟩; rcases h₂ with ⟨B₂, hB₂⟩
  refine ⟨Sum.elim (fun w ↦ Sum.inl '' B₁ w) (fun w ↦ Sum.inr '' B₂ w),
    isMinorModel_iff _ _ _ |>.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro (w | w) <;> [exact (hB₁.nonempty w).image Sum.inl; exact (hB₂.nonempty w).image Sum.inr]
  · rintro (w | w)
    · let φ : G₁.induce (B₁ w) ≃g (G₁ ⊕g G₂).induce (Sum.inl '' B₁ w) :=
        { toEquiv := Equiv.Set.image Sum.inl (B₁ w) Sum.inl_injective, map_rel_iff' := by simp }
      exact φ.connected_iff.mp (hB₁.connected w)
    · let φ : G₂.induce (B₂ w) ≃g (G₁ ⊕g G₂).induce (Sum.inr '' B₂ w) :=
        { toEquiv := Equiv.Set.image Sum.inr (B₂ w) Sum.inr_injective, map_rel_iff' := by simp }
      exact φ.connected_iff.mp (hB₂.connected w)
  · rintro (u | u) (v | v) hne
    · exact Set.disjoint_image_of_injective Sum.inl_injective
        (hB₁.disjoint fun h ↦ hne (congrArg Sum.inl h))
    · rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
    · rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
    · exact Set.disjoint_image_of_injective Sum.inr_injective
        (hB₂.disjoint fun h ↦ hne (congrArg Sum.inr h))
  · rintro (u | u) (v | v) hadj
    · obtain ⟨x, hx, y, hy, hxy⟩ := hB₁.exists_adj (sum_adj_inl.mp hadj)
      exact ⟨.inl x, ⟨x, hx, rfl⟩, .inl y, ⟨y, hy, rfl⟩, sum_adj_inl.mpr hxy⟩
    · exact False.elim (not_adj_sum_inl_inr u v hadj)
    · exact False.elim (not_adj_sum_inl_inr v u hadj.symm)
    · obtain ⟨x, hx, y, hy, hxy⟩ := hB₂.exists_adj (sum_adj_inr.mp hadj)
      exact ⟨.inr x, ⟨x, hx, rfl⟩, .inr y, ⟨y, hy, rfl⟩, sum_adj_inr.mpr hxy⟩

/-- If `H` is a minor of `G` and `W` is nonempty, then `V` is nonempty. -/
theorem IsMinor.nonempty {H : SimpleGraph W} {G : SimpleGraph V} (h : IsMinor H G)
    [Nonempty W] : Nonempty V := by
  obtain ⟨B, hB⟩ := isMinor_iff H G |>.mp h
  obtain ⟨w⟩ := ‹Nonempty W›
  exact ⟨(hB.nonempty w).some⟩

/-- Every minor of an edgeless graph `G = ⊥` is edgeless (`H = ⊥`). -/
theorem IsMinor.eq_bot_of_eq_bot {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsMinor H G) (hG : G = ⊥) : H = ⊥ := by
  subst hG
  obtain ⟨B, hB⟩ := isMinor_iff H ⊥ |>.mp h
  ext u v
  simp only [bot_adj, iff_false]
  intro hadj
  obtain ⟨_, _, _, _, hxy⟩ := hB.exists_adj hadj
  exact hxy

/-- The preimage branch-set family `c ↦ Quotient.mk s ⁻¹' {c}` has full support `Set.univ`. -/
@[simp]
theorem minorModelSupp_preimage_quotientMk (s : Setoid V) :
    minorModelSupp (fun c : Quotient s ↦ Quotient.mk s ⁻¹' {c}) = Set.univ := by ext; simp

/-- For any $G$-connected equivalence relation `s` on `V`, the fiber preimages
`c ↦ Quotient.mk s ⁻¹' {c}` form a minor model of `G.quotientGraph s` in `G`. -/
theorem IsConnectedSetoid.isMinorModel_preimage {G : SimpleGraph V} {s : Setoid V}
    (hs : G.IsConnectedSetoid s) :
    IsMinorModel (G.quotientGraph s) G (fun c ↦ Quotient.mk s ⁻¹' {c}) := by
  rw [isMinorModel_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c; obtain ⟨v, rfl⟩ := Quotient.exists_rep c; exact ⟨v, rfl⟩
  · intro c
    obtain ⟨v, rfl⟩ := Quotient.exists_rep c
    have hset : Quotient.mk s ⁻¹' {Quotient.mk s v} = {x : V | s.r x v} := by
      ext x; simp [Quotient.eq]
    exact hset ▸ hs v
  · intro c₁ c₂ hne; rw [Set.disjoint_left]; exact fun _ hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)
  · intro c₁ c₂ hadj
    obtain ⟨_, x, y, hxy, hx, hy⟩ := quotientGraph_adj_iff.mp hadj
    exact ⟨x, hx, y, hy, hxy⟩

/-- Every quotient of `G` by a $G$-connected equivalence relation is a minor of `G`. -/
theorem IsConnectedSetoid.isMinor_quotientGraph {G : SimpleGraph V} {s : Setoid V}
    (hs : G.IsConnectedSetoid s) : IsMinor (G.quotientGraph s) G :=
  isMinor_iff _ _ |>.mpr ⟨_, hs.isMinorModel_preimage⟩

/-- Characterization of `SimpleGraph.IsMinor` via induced subgraphs and connected quotients:
`IsMinor H G` holds if and only if there exist a vertex subset `S : Set V`, a
`(G.induce S)`-connected equivalence relation `s` on `S`, and a spanning subgraph
`H' ≤ (G.induce S).quotientGraph s` isomorphic to `H`. -/
theorem isMinor_iff_exists_induce_quotientGraph {H : SimpleGraph W} {G : SimpleGraph V} :
    IsMinor H G ↔
      ∃ (S : Set V) (s : Setoid S),
        (G.induce S).IsConnectedSetoid s ∧
        ∃ H' ≤ (G.induce S).quotientGraph s, Nonempty (H ≃g H') := by
  constructor
  · intro hHG
    obtain ⟨B, hB⟩ := isMinor_iff H G |>.mp hHG
    let S : Set V := minorModelSupp B
    have huniq : ∀ {u₁ u₂ : W} {x : V}, x ∈ B u₁ → x ∈ B u₂ → u₁ = u₂ := fun hx₁ hx₂ ↦ by
      by_contra hne; exact Set.disjoint_left.mp (hB.disjoint hne) hx₁ hx₂
    let ρ : S → W := fun x ↦ (mem_minorModelSupp_iff.mp x.property).choose
    have hρ_mem : ∀ x : S, x.val ∈ B (ρ x) :=
        fun x ↦ (mem_minorModelSupp_iff.mp x.property).choose_spec
    have hρ_eq : ∀ {x : S} {u : W}, x.val ∈ B u → ρ x = u := fun hx ↦ huniq (hρ_mem _) hx
    let s : Setoid S := Setoid.ker ρ
    refine ⟨S, s, isConnectedSetoid_iff _ _ |>.mpr fun v ↦ ?_, ?_⟩
    · let u := ρ v
      let e : {x : S | s.r x v} ≃ B u :=
        { toFun := fun z ↦ ⟨z.val.val, by
            have hz : ρ z.val = u := z.property
            exact hz ▸ hρ_mem z.val⟩
          invFun := fun y ↦ ⟨⟨y.val, mem_minorModelSupp_iff.mpr ⟨u, y.property⟩⟩,
            hρ_eq (x := ⟨y.val, mem_minorModelSupp_iff.mpr ⟨u, y.property⟩⟩) y.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let φ : ((G.induce S).induce {x : S | s.r x v}) ≃g G.induce (B u) :=
        { toEquiv := e, map_rel_iff' := Iff.rfl }
      exact φ.symm.connected_iff.mp (hB.connected u)
    · let rep : W → S := fun u ↦
        ⟨(hB.nonempty u).some, mem_minorModelSupp_iff.mpr ⟨u, (hB.nonempty u).some_mem⟩⟩
      have hρ_rep : ∀ u : W, ρ (rep u) = u := fun u ↦ hρ_eq (hB.nonempty u).some_mem
      let β : W ≃ Quotient s :=
        { toFun := fun u ↦ Quotient.mk s (rep u)
          invFun := Quotient.lift ρ fun _ _ h ↦ h
          left_inv := hρ_rep
          right_inv := fun c ↦ by
            obtain ⟨x, rfl⟩ := Quotient.exists_rep c; exact Quotient.sound (hρ_rep (ρ x)) }
      refine ⟨H.map β, fun c₁ c₂ hadj ↦ ?_, ⟨Iso.map β H⟩⟩
      obtain ⟨hne, u₁, u₂, huv, rfl, rfl⟩ := hadj
      obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj huv
      refine quotientGraph_adj_iff.mpr
        ⟨hne, ⟨x, mem_minorModelSupp_iff.mpr ⟨u₁, hx⟩⟩,
          ⟨y, mem_minorModelSupp_iff.mpr ⟨u₂, hy⟩⟩, hxy,
          Quotient.sound ((hρ_eq hx).trans (hρ_rep u₁).symm),
          Quotient.sound ((hρ_eq hy).trans (hρ_rep u₂).symm)⟩
  · rintro ⟨S, s, hs, H', hle, ⟨iso⟩⟩
    exact (iso.isMinor_congr_left.mpr (IsMinor.of_le hle)).trans
      (hs.isMinor_quotientGraph.trans (isMinor_induce G S))

/-- For any adjacent pair `G.Adj u v`, the equivalence relation `edgeSetoid s(u, v)` is
$G$-connected. -/
theorem Adj.isConnectedSetoid_edgeSetoid {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    G.IsConnectedSetoid (edgeSetoid s(u, v)) := by
  rw [isConnectedSetoid_iff]
  intro w
  rw [connected_iff]
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨w, Or.inl rfl⟩⟩⟩
  rcases (edgeSetoid s(u, v)).trans hx ((edgeSetoid s(u, v)).symm hy) with h | h
  · subst h; exact .refl _
  · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Adj.reachable hadj
    · exact Adj.reachable hadj.symm

/-- For every edge `e ∈ G.edgeSet`, the single-edge equivalence relation `edgeSetoid e` is
$G$-connected. -/
theorem isConnectedSetoid_edgeSetoid_of_mem_edgeSet {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) : G.IsConnectedSetoid (edgeSetoid e) := by
  induction e with | mk u v => exact (G.mem_edgeSet.mp he).isConnectedSetoid_edgeSetoid

/-- Contracting an edge between adjacent vertices `u` and `v` yields a minor of `G`. -/
theorem Adj.isMinor_contractEdge {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    IsMinor (G.contractEdge s(u, v)) G :=
  hadj.isConnectedSetoid_edgeSetoid.isMinor_quotientGraph

/-- Every proper single-edge contraction `G.contractEdge e` (`e ∈ G.edgeSet`) is a minor of `G`. -/
theorem isMinor_contractEdge_of_mem_edgeSet {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) : IsMinor (G.contractEdge e) G :=
  (isConnectedSetoid_edgeSetoid_of_mem_edgeSet he).isMinor_quotientGraph

/-- Contracting a degenerate singleton pair `s(u, u)` yields a graph canonically isomorphic to
`G`. -/
def contractEdgeDiagIso (G : SimpleGraph V) (u : V) : G.contractEdge s(u, u) ≃g G where
  toEquiv :=
    { toFun := Quotient.lift id fun _ _ h ↦ by
        rcases h with rfl | h
        · rfl
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      invFun := contractProj s(u, u)
      left_inv := fun c ↦ by obtain ⟨x, rfl⟩ := Quotient.exists_rep c; rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    intro c₁ c₂
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c₁
    obtain ⟨y, rfl⟩ := Quotient.exists_rep c₂
    change G.Adj x y ↔
      (G.contractEdge s(u, u)).Adj (contractProj s(u, u) x) (contractProj s(u, u) y)
    rw [contractEdge_adj_iff]
    have hinj : ∀ a b : V, contractProj s(u, u) a = contractProj s(u, u) b ↔ a = b := fun a b ↦ by
      rw [contractProj_eq_iff, Sym2.eq_iff]
      exact ⟨by rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl, Or.inl⟩
    refine ⟨fun hxy ↦ ⟨(hinj x y).not.mpr hxy.ne, x, y, hxy, rfl, rfl⟩, ?_⟩
    rintro ⟨_, x', y', hx'y', hx', hy'⟩
    rwa [(hinj x' x).mp hx', (hinj y' y).mp hy'] at hx'y'

/-- Forward evaluation of `SimpleGraph.contractEdgeDiagIso` on a contraction class
`contractProj s(u, u) x`. -/
@[simp, grind =]
theorem contractEdgeDiagIso_apply (G : SimpleGraph V) (u x : V) :
    G.contractEdgeDiagIso u (contractProj s(u, u) x) = x := rfl

/-- Inverse evaluation of `SimpleGraph.contractEdgeDiagIso` on a vertex `x`. -/
@[simp, grind =]
theorem contractEdgeDiagIso_symm_apply (G : SimpleGraph V) (u x : V) :
    (G.contractEdgeDiagIso u).symm x = contractProj s(u, u) x := rfl

end SubgraphAndQuotientMinors

section ContractionCountingAndConnectivity

variable {V : Type*}

private noncomputable def complSingletonEquivQuotientEdgeSetoid {u v : V} (hne : u ≠ v) :
    ({v}ᶜ : Set V) ≃ Quotient (edgeSetoid s(u, v)) := by
  refine Equiv.ofBijective (fun x ↦ contractProj s(u, v) x.val) ⟨?_, fun c ↦ ?_⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    apply Subtype.ext
    rcases contractProj_eq_iff.mp hxy with h | h
    · exact h
    · rcases Sym2.eq_iff.mp h with ⟨_, hyv⟩ | ⟨hxv, _⟩
      · exact False.elim (hy hyv)
      · exact False.elim (hx hxv)
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    classical
    by_cases hxv : x = v
    · subst hxv; exact ⟨⟨u, hne⟩, contractProj_eq_iff.mpr (Or.inr rfl)⟩
    · exact ⟨⟨x, hxv⟩, rfl⟩

/-- Contracting an edge `G.Adj u v` on a finite vertex type decreases `Nat.card` by exactly `1`:
`Nat.card (Quotient (edgeSetoid s(u, v))) + 1 = Nat.card V`. -/
theorem Adj.natCard_quotient_edgeSetoid_add_one [Finite V] {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) :
    Nat.card (Quotient (edgeSetoid s(u, v))) + 1 = Nat.card V := by
  rw [Nat.card_congr (complSingletonEquivQuotientEdgeSetoid hadj.ne).symm,
    Nat.card_coe_set_eq, Set.ncard_compl]
  have hv : ({v} : Set V).ncard = 1 := Set.ncard_singleton v
  have hle : ({v} : Set V).ncard ≤ Nat.card V := by
    rw [hv, Nat.one_le_iff_ne_zero, Nat.card_ne_zero]; exact ⟨⟨v⟩, inferInstance⟩
  omega

/-- `Fintype.card` version of `SimpleGraph.Adj.natCard_quotient_edgeSetoid_add_one`. -/
theorem Adj.card_quotient_edgeSetoid_add_one [Fintype V] {G : SimpleGraph V} {u v : V}
    [Fintype (Quotient (edgeSetoid s(u, v)))] (hadj : G.Adj u v) :
    Fintype.card (Quotient (edgeSetoid s(u, v))) + 1 = Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using hadj.natCard_quotient_edgeSetoid_add_one

/-- Exact common-neighbor edge-count formula under single-edge contraction on a finite vertex type:
for `G.Adj u v`, contracting `s(u, v)` removes `s(u, v)` and merges one edge pair for each common
neighbor `w ∈ G.neighborSet u ∩ G.neighborSet v`. -/
theorem Adj.ncard_edgeSet_eq_ncard_contractEdge_add [Finite V] {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) :
    G.edgeSet.ncard =
      (G.contractEdge s(u, v)).edgeSet.ncard + 1 +
        (G.neighborSet u ∩ G.neighborSet v).ncard := by
  let π := contractProj s(u, v)
  let C : Set V := G.neighborSet u ∩ G.neighborSet v
  let A : Set (Sym2 V) := (fun w ↦ s(v, w)) '' C
  let B : Set (Sym2 V) := (G.edgeSet \ {s(u, v)}) \ A
  have heG : s(u, v) ∈ G.edgeSet := G.mem_edgeSet.mpr hadj
  have hA_sub : A ⊆ G.edgeSet \ {s(u, v)} := by
    rintro _ ⟨w, ⟨huw, hvw⟩, rfl⟩
    refine ⟨G.mem_edgeSet.mpr hvw, fun h ↦ ?_⟩
    rcases Sym2.eq_iff.mp h with ⟨hvu, _⟩ | ⟨_, hwu⟩
    · exact hadj.ne hvu.symm
    · exact huw.ne hwu.symm
  have hA_card : A.ncard = C.ncard := by
    refine Set.ncard_image_of_injective C fun w₁ w₂ h ↦ ?_
    rcases Sym2.eq_iff.mp h with ⟨_, hw⟩ | ⟨hvw₂, hvw₁⟩ <;> [exact hw; exact hvw₁.trans hvw₂]
  have hπ_uv : π u = π v := contractProj_eq_iff.mpr (Or.inr rfl)
  have hbij : Set.BijOn (Sym2.map π) B (G.contractEdge s(u, v)).edgeSet := by
    refine ⟨fun f hf ↦ ?_, ?_, fun g hg ↦ ?_⟩
    · rcases hf with ⟨⟨hfG, hfe⟩, _⟩
      induction f with | mk x y =>
        have hxy : G.Adj x y := G.mem_edgeSet.mp hfG
        rw [Sym2.map_mk, SimpleGraph.mem_edgeSet, contractEdge_adj_iff]
        exact ⟨fun hp ↦ hfe ((contractProj_eq_iff.mp hp).resolve_left hxy.ne), x, y, hxy, rfl, rfl⟩
    · intro f₁ ⟨⟨hf₁G, hf₁e⟩, hf₁A⟩ f₂ ⟨⟨hf₂G, hf₂e⟩, hf₂A⟩ heq
      induction f₁ with | mk x₁ y₁ => induction f₂ with | mk x₂ y₂ =>
        have hxy₁ : G.Adj x₁ y₁ := G.mem_edgeSet.mp hf₁G
        have hxy₂ : G.Adj x₂ y₂ := G.mem_edgeSet.mp hf₂G
        rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at heq
        have hpair : ∀ {a b c d : V}, G.Adj a b → s(a, b) ≠ s(u, v) → s(a, b) ∉ A →
            G.Adj c d → s(c, d) ≠ s(u, v) → s(c, d) ∉ A →
            π a = π c → π b = π d → s(a, b) = s(c, d) := by
          intro a b c d hab habe habA hcd _ hcdA hac hbd
          rcases contractProj_eq_iff.mp hac with rfl | hac_e
          · rcases contractProj_eq_iff.mp hbd with rfl | hbd_e
            · rfl
            · rcases Sym2.eq_iff.mp hbd_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact False.elim (hcdA ⟨a, ⟨hab.symm, hcd.symm⟩, Sym2.eq_swap⟩)
              · exact False.elim (habA ⟨a, ⟨hcd.symm, hab.symm⟩, Sym2.eq_swap⟩)
          · rcases contractProj_eq_iff.mp hbd with rfl | hbd_e
            · rcases Sym2.eq_iff.mp hac_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact False.elim (hcdA ⟨b, ⟨hab, hcd⟩, rfl⟩)
              · exact False.elim (habA ⟨b, ⟨hcd, hab⟩, rfl⟩)
            · have ha_uv : a = u ∨ a = v := by
                rcases Sym2.eq_iff.mp hac_e with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                  [exact Or.inl rfl; exact Or.inr rfl]
              have hb_uv : b = u ∨ b = v := by
                rcases Sym2.eq_iff.mp hbd_e with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                  [exact Or.inl rfl; exact Or.inr rfl]
              rcases ha_uv with rfl | rfl <;> rcases hb_uv with rfl | rfl
              · exact False.elim (hab.ne rfl)
              · exact False.elim (habe rfl)
              · exact False.elim (habe Sym2.eq_swap)
              · exact False.elim (hab.ne rfl)
        rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact hpair hxy₁ hf₁e hf₁A hxy₂ hf₂e hf₂A hx hy
        · exact (hpair hxy₁ hf₁e hf₁A hxy₂.symm (Sym2.eq_swap.trans_ne hf₂e)
            (fun h ↦ hf₂A (Sym2.eq_swap ▸ h)) hx hy).trans Sym2.eq_swap
    · induction g with | mk c₁ c₂ =>
        obtain ⟨hcne, x, y, hxy, rfl, rfl⟩ :=
          contractEdge_adj_iff.mp ((G.contractEdge s(u, v)).mem_edgeSet.mp hg)
        have hxye : s(x, y) ≠ s(u, v) := fun h ↦ hcne (contractProj_eq_iff.mpr (Or.inr h))
        classical
        by_cases hA : s(x, y) ∈ A
        · rcases hA with ⟨w, ⟨huw, hvw⟩, heq⟩
          have huw_ne_e : s(u, w) ≠ s(u, v) := fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨huv, _⟩ <;>
              [exact hvw.ne rfl; exact hadj.ne huv]
          have huw_not_A : s(u, w) ∉ A := by
            rintro ⟨w', ⟨huw', _⟩, h⟩
            rcases Sym2.eq_iff.mp h with ⟨hvu, _⟩ | ⟨_, hw'u⟩ <;>
              [exact hadj.ne hvu.symm; exact huw'.ne hw'u.symm]
          refine ⟨s(u, w), ⟨⟨G.mem_edgeSet.mpr huw, huw_ne_e⟩, huw_not_A⟩, ?_⟩
          have hmap_vw : Sym2.map π s(u, w) = Sym2.map π s(v, w) := by
            rw [Sym2.map_mk, Sym2.map_mk, hπ_uv]
          exact hmap_vw.trans ((congrArg (Sym2.map π) heq).trans (Sym2.map_mk π x y))
        · exact ⟨s(x, y), ⟨⟨G.mem_edgeSet.mpr hxy, hxye⟩, hA⟩, Sym2.map_mk π x y⟩
  have hB_card : B.ncard = (G.contractEdge s(u, v)).edgeSet.ncard := hbij.ncard_eq
  have hdiff1 : B.ncard + A.ncard = (G.edgeSet \ {s(u, v)}).ncard :=
    Set.ncard_sdiff_add_ncard_of_subset hA_sub (Set.toFinite _)
  have hdiff0 : (G.edgeSet \ {s(u, v)}).ncard + 1 = G.edgeSet.ncard := by
    have h :=
      Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr heG) (Set.toFinite _)
    rwa [Set.ncard_singleton] at h
  have hCA : A.ncard = (G.neighborSet u ∩ G.neighborSet v).ncard := hA_card
  omega

/-- Contracting an edge `G.Adj u v` on a finite vertex type strictly decreases the edge count:
`(G.contractEdge s(u, v)).edgeSet.ncard + 1 ≤ G.edgeSet.ncard`. -/
theorem Adj.ncard_edgeSet_contractEdge_add_one_le [Finite V] {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) :
    (G.contractEdge s(u, v)).edgeSet.ncard + 1 ≤ G.edgeSet.ncard := by
  have h := hadj.ncard_edgeSet_eq_ncard_contractEdge_add; omega

private lemma reachable_contractEdge_of_reachable (G : SimpleGraph V) (e : Sym2 V)
    {x y : V} (h : G.Reachable x y) :
    (G.contractEdge e).Reachable (contractProj e x) (contractProj e y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .refl _
  | @cons a b _ hab _ ih =>
    classical
    by_cases heq : contractProj e a = contractProj e b
    · rwa [heq]
    · exact (Adj.reachable (contractEdge_adj_iff.mpr ⟨heq, a, b, hab, rfl, rfl⟩)).trans ih

private lemma Adj.reachable_of_reachable_contractEdge {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) {c₁ c₂ : Quotient (edgeSetoid s(u, v))}
    (h : (G.contractEdge s(u, v)).Reachable c₁ c₂)
    {x y : V} (hx : contractProj s(u, v) x = c₁) (hy : contractProj s(u, v) y = c₂) :
    G.Reachable x y := by
  have hrel : ∀ {a b : V}, contractProj s(u, v) a = contractProj s(u, v) b → G.Reachable a b := by
    intro a b hab
    rcases contractProj_eq_iff.mp hab with rfl | hpair
    · exact .refl _
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        [exact hadj.reachable; exact hadj.symm.reachable]
  obtain ⟨p⟩ := h
  induction p generalizing x with
  | nil => exact hrel (hx.trans hy.symm)
  | @cons _ _ _ hd _ ih =>
    obtain ⟨_, a, b, hab, ha, hb⟩ := contractEdge_adj_iff.mp hd
    exact (hrel (hx.trans ha.symm)).trans (hab.reachable.trans (ih hb hy))

/-- Contracting an edge `G.Adj u v` preserves and reflects graph connectedness. -/
theorem Adj.connected_contractEdge_iff {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    (G.contractEdge s(u, v)).Connected ↔ G.Connected := by
  rw [connected_iff, connected_iff]
  refine ⟨fun ⟨hpre, _⟩ ↦
    ⟨fun x y ↦ hadj.reachable_of_reachable_contractEdge (hpre _ _) rfl rfl, ⟨u⟩⟩,
    fun ⟨hpre, _⟩ ↦ ⟨fun c₁ c₂ ↦ ?_, ⟨contractProj s(u, v) u⟩⟩⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c₁
  obtain ⟨y, rfl⟩ := Quotient.exists_rep c₂
  exact reachable_contractEdge_of_reachable G s(u, v) (hpre x y)

end ContractionCountingAndConnectivity

section StepMinorAndAntisymmetry

private lemma isMinorModel_not_contractProj_eq_of_mem_disjoint {W V : Type*}
    {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V} (hB : IsMinorModel H G B)
    {w₀ w₁ w₂ : W} (hne : w₁ ≠ w₂) {u v x₁ x₂ : V}
    (hu : u ∈ B w₀) (hv : v ∈ B w₀) (hx₁ : x₁ ∈ B w₁) (hx₂ : x₂ ∈ B w₂)
    (heq : contractProj s(u, v) x₁ = contractProj s(u, v) x₂) : False := by
  classical
  rcases contractProj_eq_iff.mp heq with rfl | hpair
  · exact Set.disjoint_left.mp (hB.disjoint hne) hx₁ hx₂
  · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · by_cases hw : w₁ = w₀
      · subst hw; exact Set.disjoint_left.mp (hB.disjoint hne) hv hx₂
      · exact Set.disjoint_left.mp (hB.disjoint hw) hx₁ hu
    · by_cases hw : w₁ = w₀
      · subst hw; exact Set.disjoint_left.mp (hB.disjoint hne) hu hx₂
      · exact Set.disjoint_left.mp (hB.disjoint hw) hx₁ hv

private lemma isMinorModel_image_contractProj {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (hB : IsMinorModel H G B) {w₀ : W} {u v : V}
    (hu : u ∈ B w₀) (hv : v ∈ B w₀) :
    IsMinorModel H (G.contractEdge s(u, v))
      (fun w ↦ contractProj s(u, v) '' B w) := by
  rw [isMinorModel_iff]
  refine ⟨fun w ↦ (hB.nonempty w).image _, ?_, ?_, ?_⟩
  · intro w
    rw [connected_iff]
    obtain ⟨z₀, hz₀⟩ := hB.nonempty w
    refine ⟨fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ?_, ⟨⟨contractProj s(u, v) z₀, ⟨z₀, hz₀, rfl⟩⟩⟩⟩
    rcases hc₁ with ⟨x, hx, rfl⟩
    rcases hc₂ with ⟨y, hy, rfl⟩
    obtain ⟨p⟩ := (hB.connected w).preconnected ⟨x, hx⟩ ⟨y, hy⟩
    have hreach : ∀ {a b : B w} (_ : (G.induce (B w)).Walk a b),
        ((G.contractEdge s(u, v)).induce (contractProj s(u, v) '' B w)).Reachable
          ⟨contractProj s(u, v) a.val, ⟨a.val, a.property, rfl⟩⟩
          ⟨contractProj s(u, v) b.val, ⟨b.val, b.property, rfl⟩⟩ := by
      intro a b q
      induction q with
      | nil => exact .refl _
      | @cons a₁ a₂ _ ha _ ih =>
        classical
        by_cases heq : contractProj s(u, v) a₁.val = contractProj s(u, v) a₂.val
        · exact (Subtype.ext heq :
            (⟨contractProj s(u, v) a₁.val, ⟨a₁.val, a₁.property, rfl⟩⟩ : ↥(contractProj s(u, v) ''
                B w)) =
              ⟨contractProj s(u, v) a₂.val, ⟨a₂.val, a₂.property, rfl⟩⟩) ▸ ih
        · have hadj_ind :
              ((G.contractEdge s(u, v)).induce (contractProj s(u, v) '' B w)).Adj
                ⟨contractProj s(u, v) a₁.val, ⟨a₁.val, a₁.property, rfl⟩⟩
                ⟨contractProj s(u, v) a₂.val, ⟨a₂.val, a₂.property, rfl⟩⟩ :=
            contractEdge_adj_iff.mpr ⟨heq, a₁.val, a₂.val, ha, rfl, rfl⟩
          exact hadj_ind.reachable.trans ih
    exact hreach p
  · intro w₁ w₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    exact isMinorModel_not_contractProj_eq_of_mem_disjoint hB hne hu hv hx₁ hx₂ heq.symm
  · intro w₁ w₂ hw_adj
    obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hw_adj
    refine ⟨contractProj s(u, v) x, ⟨x, hx, rfl⟩, contractProj s(u, v) y, ⟨y, hy, rfl⟩,
      contractEdge_adj_iff.mpr ⟨fun heq ↦
        isMinorModel_not_contractProj_eq_of_mem_disjoint hB hw_adj.ne hu hv hx hy heq,
        x, y, hxy, rfl, rfl⟩⟩

private lemma sum_branch_excess_image_contractProj {W V : Type*} [Fintype W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V} (hB : IsMinorModel H G B)
    {w₀ : W} {u v : V} (hu : u ∈ B w₀) (hv : v ∈ B w₀) (hadj : G.Adj u v) :
    (∑ w : W, (((contractProj s(u, v) '' B w).ncard - 1))) + 1 =
      ∑ w : W, ((B w).ncard - 1) := by
  classical
  have hcard_other : ∀ w : W, w ≠ w₀ → (contractProj s(u, v) '' B w).ncard = (B w).ncard := by
    intro w hw
    refine Set.InjOn.ncard_image fun x hx y _ hxy ↦ ?_
    rcases contractProj_eq_iff.mp hxy with rfl | hpair
    · rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact False.elim (Set.disjoint_left.mp (hB.disjoint hw) hx hu)
      · exact False.elim (Set.disjoint_left.mp (hB.disjoint hw) hx hv)
  have hcard_w₀ : (contractProj s(u, v) '' B w₀).ncard + 1 = (B w₀).ncard := by
    have himg : contractProj s(u, v) '' B w₀ = contractProj s(u, v) '' (B w₀ \ {v}) := by
      ext c
      refine ⟨?_, fun ⟨x, ⟨hx, _⟩, hc⟩ ↦ ⟨x, hx, hc⟩⟩
      rintro ⟨x, hx, rfl⟩
      by_cases hxv : x = v
      · subst hxv; exact ⟨u, ⟨hu, hadj.ne⟩, contractProj_eq_iff.mpr (Or.inr rfl)⟩
      · exact ⟨x, ⟨hx, hxv⟩, rfl⟩
    have hinj : Set.InjOn (contractProj s(u, v)) (B w₀ \ {v}) := by
      rintro x ⟨_, hxv⟩ y ⟨_, hyv⟩ hxy
      rcases contractProj_eq_iff.mp hxy with rfl | hpair
      · rfl
      · rcases Sym2.eq_iff.mp hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;>
          [exact False.elim (hyv rfl); exact False.elim (hxv rfl)]
    rw [himg, hinj.ncard_image]
    have hdiff :=
      Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hv) (Set.toFinite _)
    rwa [Set.ncard_singleton] at hdiff
  have htwo : 2 ≤ (B w₀).ncard := by
    have hsub : ({u, v} : Set V) ⊆ B w₀ := by rintro z (rfl | rfl) <;> assumption
    exact Set.ncard_pair hadj.ne ▸ Set.ncard_le_ncard hsub
  rw [← Finset.add_sum_erase Finset.univ
      (fun w ↦ (contractProj s(u, v) '' B w).ncard - 1) (Finset.mem_univ w₀),
    ← Finset.add_sum_erase Finset.univ (fun w ↦ (B w).ncard - 1) (Finset.mem_univ w₀)]
  have hsum_eq : ∑ w ∈ Finset.univ.erase w₀, ((contractProj s(u, v) '' B w).ncard - 1) =
      ∑ w ∈ Finset.univ.erase w₀, ((B w).ncard - 1) :=
    Finset.sum_congr rfl fun w hw ↦ by rw [hcard_other w (Finset.ne_of_mem_erase hw)]
  rw [hsum_eq]; omega

private noncomputable def copyOfBranchExcessZero {W V : Type*} [Fintype W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V} (hB : IsMinorModel H G B)
    (h0 : ∑ w : W, ((B w).ncard - 1) = 0) : Copy H G := by
  have hcard : ∀ w : W, (B w).ncard = 1 := fun w ↦ by
    have hle : (B w).ncard - 1 = 0 := Finset.sum_eq_zero_iff.mp h0 w (Finset.mem_univ w)
    have hpos : 0 < (B w).ncard := (Set.ncard_pos (Set.toFinite (B w))).mpr (hB.nonempty w)
    omega
  let f : W → V := fun w ↦ (hB.nonempty w).some
  have hf_mem : ∀ w : W, f w ∈ B w := fun w ↦ (hB.nonempty w).some_mem
  have hf_eq : ∀ {w : W} {x : V}, x ∈ B w → x = f w := fun {w x} hx ↦ by
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp (hcard w)
    exact (Set.mem_singleton_iff.mp (ha ▸ hx)).trans (Set.mem_singleton_iff.mp (ha ▸ hf_mem w)).symm
  refine ⟨⟨f, fun hadj ↦ ?_⟩, fun u v huv ↦ ?_⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hadj
    rwa [hf_eq hx, hf_eq hy] at hxy
  · change f u = f v at huv
    by_contra hne
    exact Set.disjoint_left.mp (hB.disjoint hne) (hf_mem u) (huv ▸ hf_mem v)

private lemma exists_internal_adj_of_branch_excess_pos {W V : Type*} [Fintype W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V} (hB : IsMinorModel H G B)
    (hpos : 0 < ∑ w : W, ((B w).ncard - 1)) :
    ∃ (w₀ : W) (u v : V), u ∈ B w₀ ∧ v ∈ B w₀ ∧ G.Adj u v := by
  have hex : ∃ w₀ : W, 0 < (B w₀).ncard - 1 := by
    by_contra! hall
    have hzero : ∑ w : W, ((B w).ncard - 1) = 0 :=
      Finset.sum_eq_zero fun w _ ↦ Nat.eq_zero_of_le_zero (hall w)
    omega
  rcases hex with ⟨w₀, hw₀⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := (Set.one_lt_ncard (Set.toFinite (B w₀))).mp (by omega)
  obtain ⟨⟨z, hz⟩, hadj⟩ :=
    ((hB.connected w₀).preconnected ⟨x, hx⟩ ⟨y, hy⟩).nonempty_neighborSet_left
      fun h ↦ hxy (congrArg Subtype.val h)
  exact ⟨w₀, x, z, hx, hz, hadj⟩

/-- Stepwise graph minor relation (`SimpleGraph.IsStepMinor`): the smallest reflexive and
transitive relation across simple graphs in `Type u` containing all subgraph copies (`of_copy`)
and all proper single-edge contractions (`contract`). -/
inductive IsStepMinor : ∀ {W : Type u} {V : Type u}, SimpleGraph W → SimpleGraph V → Prop
  | of_copy {W V : Type u} {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G) :
      IsStepMinor H G
  | contract {V : Type u} {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
      IsStepMinor (G.contractEdge e) G
  | refl {V : Type u} (G : SimpleGraph V) : IsStepMinor G G
  | trans {U W V : Type u} {F : SimpleGraph U} {H : SimpleGraph W} {G : SimpleGraph V} :
      IsStepMinor F H → IsStepMinor H G → IsStepMinor F G

/-- Every stepwise minor `IsStepMinor H G` is a connected branch-set minor `IsMinor H G`. -/
theorem IsStepMinor.isMinor {W V : Type u} {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsStepMinor H G) : IsMinor H G := by
  induction h with
  | of_copy f => exact f.isMinor
  | contract he => exact isMinor_contractEdge_of_mem_edgeSet he
  | refl G => exact IsMinor.refl G
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma isStepMinor_of_branch_excess_eq {W : Type u} [Fintype W] {H : SimpleGraph W} :
    ∀ (k : ℕ) {V : Type u} [Finite V] {G : SimpleGraph V} {B : W → Set V},
      IsMinorModel H G B → ∑ w : W, ((B w).ncard - 1) = k → IsStepMinor H G
  | 0, _, _, _, _, hB, h0 => IsStepMinor.of_copy (copyOfBranchExcessZero hB h0)
  | k + 1, _, _, G, B, hB, hk => by
      obtain ⟨w₀, u, v, hu, hv, hadj⟩ :=
        exists_internal_adj_of_branch_excess_pos hB (hk ▸ Nat.succ_pos k)
      have hB' := isMinorModel_image_contractProj hB hu hv
      have hk' : ∑ w : W, (((contractProj s(u, v) '' B w).ncard - 1)) = k := by
        have hsum := sum_branch_excess_image_contractProj hB hu hv hadj; omega
      exact (isStepMinor_of_branch_excess_eq k hB' hk').trans
        (IsStepMinor.contract (G.mem_edgeSet.mpr hadj))

/-- On finite simple graphs in the same universe, connected branch-set minor containment
`IsMinor H G` is equivalent to stepwise containment `IsStepMinor H G` via subgraph copies and
proper single-edge contractions. -/
theorem isMinor_iff_isStepMinor {W V : Type u} [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} :
    IsMinor H G ↔ IsStepMinor H G := by
  refine ⟨fun h ↦ ?_, IsStepMinor.isMinor⟩
  cases nonempty_fintype W
  obtain ⟨B, hB⟩ := isMinor_iff H G |>.mp h
  exact isStepMinor_of_branch_excess_eq (∑ w : W, ((B w).ncard - 1)) hB rfl

private lemma ncard_edgeSet_add_branch_excess_le_aux {W : Type*} [Fintype W] {H : SimpleGraph W} :
    ∀ (k : ℕ) {V : Type*} [Finite V] {G : SimpleGraph V} {B : W → Set V},
      IsMinorModel H G B → ∑ w : W, ((B w).ncard - 1) = k →
      H.edgeSet.ncard + k ≤ G.edgeSet.ncard
  | 0, _, _, G, B, hB, h0 => by
      let f : Copy H G := copyOfBranchExcessZero hB h0
      have hcard : (Sym2.map f '' H.edgeSet).ncard = H.edgeSet.ncard :=
        Set.ncard_image_of_injective H.edgeSet (Sym2.map.injective f.injective)
      have hle : (Sym2.map f '' H.edgeSet).ncard ≤ G.edgeSet.ncard :=
        Set.ncard_le_ncard f.toHom.image_edgeSet_subset
      omega
  | k + 1, _, _, G, B, hB, hk => by
      obtain ⟨w₀, u, v, hu, hv, hadj⟩ :=
        exists_internal_adj_of_branch_excess_pos hB (hk ▸ Nat.succ_pos k)
      have hB' := isMinorModel_image_contractProj hB hu hv
      have hk' : ∑ w : W, (((contractProj s(u, v) '' B w).ncard - 1)) = k := by
        have hsum := sum_branch_excess_image_contractProj hB hu hv hadj; omega
      have ih := ncard_edgeSet_add_branch_excess_le_aux k hB' hk'
      have hedge := hadj.ncard_edgeSet_contractEdge_add_one_le
      omega

/-- Edge-plus-branch-excess bound: for every minor model `B` of `H` in `G` on finite vertex types,
`H.edgeSet.ncard + ∑ w : W, ((B w).ncard - 1) ≤ G.edgeSet.ncard`. -/
theorem IsMinorModel.ncard_edgeSet_add_sum_branch_excess_le {W V : Type*} [Fintype W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V} (hB : IsMinorModel H G B) :
    H.edgeSet.ncard + ∑ w : W, ((B w).ncard - 1) ≤ G.edgeSet.ncard :=
  ncard_edgeSet_add_branch_excess_le_aux (∑ w : W, ((B w).ncard - 1)) hB rfl

/-- Minor monotonicity of edge cardinality on finite simple graphs: if `IsMinor H G`, then
`H.edgeSet.ncard ≤ G.edgeSet.ncard`. -/
theorem IsMinor.ncard_edgeSet_le {W V : Type*} [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} (h : IsMinor H G) :
    H.edgeSet.ncard ≤ G.edgeSet.ncard := by
  cases nonempty_fintype W
  obtain ⟨B, hB⟩ := isMinor_iff H G |>.mp h
  have hle := hB.ncard_edgeSet_add_sum_branch_excess_le
  omega

/-- Finite antisymmetry of the graph minor relation up to isomorphism: if `H` and `G` are finite
simple graphs with `IsMinor H G` and `IsMinor G H`, then `Nonempty (H ≃g G)`. -/
theorem IsMinor.nonempty_iso_of_isMinor {W V : Type*} [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} (hHG : IsMinor H G) (hGH : IsMinor G H) :
    Nonempty (H ≃g G) := by
  classical
  cases nonempty_fintype W
  cases nonempty_fintype V
  have hcard_WV : Fintype.card W = Fintype.card V := Nat.le_antisymm hHG.card_le hGH.card_le
  obtain ⟨B, hB⟩ := isMinor_iff H G |>.mp hHG
  have hexcess_zero : ∑ w : W, ((B w).ncard - 1) = 0 := by
    by_contra hne
    obtain ⟨w₀, u, v, hu, hv, hadj⟩ :=
      exists_internal_adj_of_branch_excess_pos hB (Nat.pos_of_ne_zero hne)
    have hminor' : IsMinor H (G.contractEdge s(u, v)) :=
      isMinor_iff _ _ |>.mpr ⟨_, isMinorModel_image_contractProj hB hu hv⟩
    cases nonempty_fintype (Quotient (edgeSetoid s(u, v)))
    have hle' : Fintype.card W ≤ Fintype.card (Quotient (edgeSetoid s(u, v))) := hminor'.card_le
    have hcard_c := hadj.card_quotient_edgeSetoid_add_one
    omega
  let f : Copy H G := copyOfBranchExcessZero hB hexcess_zero
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard_WV⟩
  have hmap_card : (Sym2.map f '' H.edgeSet).ncard = H.edgeSet.ncard :=
    Set.ncard_image_of_injective H.edgeSet (Sym2.map.injective f.injective)
  have hmap_eq : Sym2.map f '' H.edgeSet = G.edgeSet :=
    Set.eq_of_subset_of_ncard_le f.toHom.image_edgeSet_subset
      (hmap_card.symm ▸ hGH.ncard_edgeSet_le)
  refine ⟨{ toEquiv := Equiv.ofBijective f hbij, map_rel_iff' := fun {u v} ↦ ?_ }⟩
  change G.Adj (f u) (f v) ↔ H.Adj u v
  refine ⟨fun hg ↦ ?_, fun hh ↦ f.toHom.map_adj hh⟩
  have hmem : Sym2.map f s(u, v) ∈ G.edgeSet := by rw [Sym2.map_mk]; exact G.mem_edgeSet.mpr hg
  rw [← hmap_eq] at hmem
  rcases hmem with ⟨e', he', heq⟩
  have he'eq : e' = s(u, v) := Sym2.map.injective f.injective heq
  subst he'eq
  exact H.mem_edgeSet.mp he'

end StepMinorAndAntisymmetry

section Witnesses

/-- Positive witness on `Fin 3`: in `pathGraph 3`, the single-edge relation `edgeSetoid s(0, 1)` is
`(pathGraph 3)`-connected. -/
theorem isConnectedSetoid_pathGraph_three_zero_one :
    (pathGraph 3).IsConnectedSetoid (edgeSetoid s((0 : Fin 3), 1)) :=
  (show (pathGraph 3).Adj 0 1 by simp [pathGraph_adj]).isConnectedSetoid_edgeSetoid

/-- Negative witness on `Fin 3`: in `pathGraph 3`, identifying the non-adjacent endpoints `0` and
`2` yields a disconnected class `{0, 2}`, so `edgeSetoid s(0, 2)` is not
`(pathGraph 3)`-connected. -/
theorem not_isConnectedSetoid_pathGraph_three_zero_two :
    ¬ (pathGraph 3).IsConnectedSetoid (edgeSetoid s((0 : Fin 3), 2)) := by
  intro h
  obtain ⟨⟨z, hz⟩, hadj⟩ :=
    ((h 0).preconnected ⟨0, Or.inl rfl⟩ ⟨2, Or.inr Sym2.eq_swap⟩).nonempty_neighborSet_left
      (by decide)
  have hadj' : (pathGraph 3).Adj 0 z := hadj
  have hp := pathGraph_adj.mp hadj'
  rcases (hz : z = 0 ∨ s(z, (0 : Fin 3)) = s(0, 2)) with rfl | hpair
  · exact hadj'.ne rfl
  · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hadj'.ne rfl; simp at hp]

/-- Combined `[Nontrivial]` separation witness on `Fin 3` for `SimpleGraph.IsConnectedSetoid`. -/
theorem exists_isConnectedSetoid_and_not_fin3 :
    ∃ (G : SimpleGraph (Fin 3)) (s₁ s₂ : Setoid (Fin 3)),
      G ≠ ⊥ ∧ G ≠ ⊤ ∧ G.IsConnectedSetoid s₁ ∧ ¬ G.IsConnectedSetoid s₂ :=
  ⟨pathGraph 3, edgeSetoid s(0, 1), edgeSetoid s(0, 2),
    fun h ↦ by
      have hadj : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
      rw [h] at hadj; exact hadj,
    fun h ↦ by
      have hn : ¬ (pathGraph 3).Adj 0 2 := by simp [pathGraph_adj]
      rw [h] at hn; exact hn (by decide),
    isConnectedSetoid_pathGraph_three_zero_one, not_isConnectedSetoid_pathGraph_three_zero_two⟩

/-- Positive witness on `Fin 4`: `completeGraph (Fin 3)` is a stepwise minor of `cycleGraph 4`
(obtained by contracting one edge of the $4$-cycle). -/
theorem isStepMinor_completeGraph_fin3_cycleGraph_four :
    IsStepMinor (completeGraph (Fin 3)) (cycleGraph 4) := by
  rw [← isMinor_iff_isStepMinor]
  let B : Fin 3 → Set (Fin 4) | 0 => {0} | 1 => {1} | 2 => {2, 3}
  refine isMinor_iff _ _ |>.mpr ⟨B, isMinorModel_iff _ _ _ |>.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i; fin_cases i <;> simp [B]
  · intro i; fin_cases i
    · rw [connected_iff]; exact ⟨Preconnected.of_subsingleton, ⟨⟨0, by simp [B]⟩⟩⟩
    · rw [connected_iff]; exact ⟨Preconnected.of_subsingleton, ⟨⟨1, by simp [B]⟩⟩⟩
    · rw [connected_iff]
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨2, by simp [B]⟩⟩⟩
      have hadj23 : ((cycleGraph 4).induce (B 2)).Adj ⟨2, by simp [B]⟩ ⟨3, by simp [B]⟩ := by
        change (cycleGraph 4).Adj 2 3; decide
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact .refl _
      · exact hadj23.reachable
      · exact hadj23.symm.reachable
      · exact .refl _
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [B, Set.disjoint_left]
  · intro i j hij; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨0, by simp [B], 1, by simp [B], by decide⟩
    · exact ⟨0, by simp [B], 3, by simp [B], by decide⟩
    · exact ⟨1, by simp [B], 0, by simp [B], by decide⟩
    · exact absurd rfl hij
    · exact ⟨1, by simp [B], 2, by simp [B], by decide⟩
    · exact ⟨3, by simp [B], 0, by simp [B], by decide⟩
    · exact ⟨2, by simp [B], 1, by simp [B], by decide⟩
    · exact absurd rfl hij

private lemma isMinor_pathGraph_hasse_int (n : ℕ) : IsMinor (pathGraph n) (hasse ℤ) :=
  IsMinor.of_injective_of_adj (f := fun i : Fin n ↦ (i.val : ℤ))
    (fun _ _ hij ↦ Fin.ext (Int.ofNat.inj hij)) fun _ _ hadj ↦ by
      rcases pathGraph_adj.mp hadj with h1 | h1 <;>
        [exact adj_hasse_int_iff.mpr (Or.inl (by omega));
         exact adj_hasse_int_iff.mpr (Or.inr (by omega))]

/-- Negative witness on `Fin 3`: `completeGraph (Fin 3)` is not a stepwise minor of
`pathGraph 3`. -/
theorem not_isStepMinor_completeGraph_fin3_pathGraph_three :
    ¬ IsStepMinor (completeGraph (Fin 3)) (pathGraph 3) :=
  fun h ↦ not_isMinor_completeGraph_fin3_hasse_int (h.isMinor.trans (isMinor_pathGraph_hasse_int 3))

/-- Combined `[Nontrivial]` separation witness on `Fin 4` for `SimpleGraph.IsStepMinor`. -/
theorem exists_isStepMinor_and_not_fin4 :
    ∃ (G₁ G₂ : SimpleGraph (Fin 4)),
      G₁ ≠ ⊥ ∧ G₁ ≠ ⊤ ∧ G₂ ≠ ⊥ ∧ G₂ ≠ ⊤ ∧
      IsStepMinor (completeGraph (Fin 3)) G₁ ∧ ¬ IsStepMinor (completeGraph (Fin 3)) G₂ :=
  ⟨cycleGraph 4, pathGraph 4,
    fun h ↦ by
      have hadj : (cycleGraph 4).Adj 0 1 := by decide
      rw [h] at hadj; exact hadj,
    fun h ↦ by
      have hn : ¬ (cycleGraph 4).Adj 0 2 := by decide
      rw [h] at hn; exact hn (by decide),
    fun h ↦ by
      have hadj : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
      rw [h] at hadj; exact hadj,
    fun h ↦ by
      have hn : ¬ (pathGraph 4).Adj 0 2 := by simp [pathGraph_adj]
      rw [h] at hn; exact hn (by decide),
    isStepMinor_completeGraph_fin3_cycleGraph_four,
    fun h ↦ not_isMinor_completeGraph_fin3_hasse_int
      (h.isMinor.trans (isMinor_pathGraph_hasse_int 4))⟩

end Witnesses

end SimpleGraph
