module

public import PaperLib.Combinatorics.EdgeColoring.MultigraphEquitable
public import PaperLib.Combinatorics.EdgeColoring.TotalColoring
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# List Total Coloring, Subdivision Squares, and Choosability Conjectures

Develops multigraph total graphs, subdivision graphs and their squares, claw-freeness of line
graphs, Tuza's list-total-coloring inequality $\mathrm{ch}''(G) \le \mathrm{ch}'(G) + 2$, the
implication hierarchy of list edge/total/claw-free/square coloring conjectures with the gap-three
obstruction, four-total-coloring rigidity of $K_{2,3}$, and the reduction of five-total-choosability
of connected cubic graphs with an induced cycle to three-total-choosability of that cycle.

## Main declarations

- **Choosability transport, embeddings & regularity**: `SimpleGraph.Iso.listChromaticNumber_eq`,
  `SimpleGraph.Embedding.isChoosable`, `SimpleGraph.Embedding.totalGraph`,
  `SimpleGraph.isChoosable_of_forall_degree_le`, `SimpleGraph.IsRegularOfDegree.totalGraph`.
- **Multigraph total graph**: `Graph.totalGraph`, `Graph.totalGraphInlEmb`,
  `Graph.totalGraphInrEmb`, `Graph.Iso.totalGraph`, `Graph.totalGraphOfSimpleGraphIso`,
  `Graph.chromaticNumber_totalGraph_ofSimpleGraph`,
  `Graph.listChromaticNumber_totalGraph_ofSimpleGraph`,
  `Graph.listChromaticNumber_lineGraph_ofSimpleGraph`.
- **Subdivision graph & square**: `SimpleGraph.subdivisionGraph`,
  `SimpleGraph.isBipartite_subdivisionGraph`, `SimpleGraph.square_subdivisionGraph`.
- **Line-graph claw-freeness & Tuza's inequality**: `Graph.isClawFree_lineGraph`,
  `Graph.incidenceCount_le_listChromaticNumber_lineGraph`,
  `SimpleGraph.degree_le_listChromaticNumber_lineGraph`,
  `Graph.isChoosable_totalGraph_add_two_of_lineGraph`,
  `Graph.listChromaticNumber_totalGraph_le_lineGraph_add_two`,
  `SimpleGraph.isChoosable_totalGraph_add_two_of_lineGraph`,
  `SimpleGraph.listChromaticNumber_totalGraph_le_lineGraph_add_two`.
- **Choosability conjectures & gap-three theorems**: `SimpleGraph.ListEdgeColoringConjecture`,
  `Graph.ListEdgeColoringConjecture`, `SimpleGraph.ClawFreeListColoringConjecture`,
  `SimpleGraph.ListTotalColoringConjecture`, `Graph.ListTotalColoringConjecture`,
  `SimpleGraph.ListSquareColoringConjecture`, their `*_iff_finite` characterizations and
  implications, `SimpleGraph.chromaticNumber_lineGraph_lt_listChromaticNumber_of_gap_three`,
  `SimpleGraph.not_listEdgeColoringConjecture_of_exists_gap_three`,
  `SimpleGraph.ListEdgeColoringConjecture.listChromaticNumber_totalGraph_le_add_two`.
- **$K_{2,3}$ rigidity & cubic induced-cycle reduction**:
  `SimpleGraph.completeBipartiteGraph_totalGraph_inl_eq_of_card_le_four`,
  `SimpleGraph.completeBipartiteGraph_totalGraph_inl_eq_of_isListColoring`,
  `SimpleGraph.chromaticNumber_totalGraph_completeBipartiteGraph_fin2_fin3`,
  `SimpleGraph.exists_coloring_five_completeBipartiteGraph_totalGraph_inl_ne`,
  `SimpleGraph.isChoosable_five_totalGraph_of_inducedCycle`.

## References

* Jonathan A. Noel, *The List Total Colouring Conjecture is False*, arXiv:2609.38417 (2026)
  (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Graph

namespace SimpleGraph

/-! ### 1. Choosability Transport, Induced Total Embeddings, and Regular Total Graphs -/

section ChoosabilityAndEmbeddings

variable {V W : Type*}

/-- Isomorphic finite simple graphs have equal list chromatic numbers. -/
theorem Iso.listChromaticNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} [Finite V] [Finite W]
    (e : G ≃g H) : G.listChromaticNumber = H.listChromaticNumber :=
  le_antisymm
    ((G.listChromaticNumber_le_iff _).mpr (e.isChoosable_iff.mpr H.isChoosable_listChromaticNumber))
    ((H.listChromaticNumber_le_iff _).mpr (e.isChoosable_iff.mp G.isChoosable_listChromaticNumber))

/-- Choosability pulls back along any induced graph embedding `H ↪g G`. -/
theorem Embedding.isChoosable {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G) {k : ℕ}
    (hG : G.IsChoosable k) : H.IsChoosable k := fun L hL ↦ by
  classical
  let L' : V → Finset ℕ := fun v ↦ if h : ∃ w, f w = v then L h.choose else Finset.range k
  obtain ⟨c, hcL, hcA⟩ := hG L' fun v ↦ by dsimp only [L']; split_ifs with h; exacts [hL _, by simp]
  refine ⟨fun w ↦ c (f w), fun w ↦ ?_, fun _ _ huv ↦ hcA (f.map_adj_iff.mpr huv)⟩
  have hex : ∃ w', f w' = f w := ⟨w, rfl⟩
  have hmem := hcL (f w); simp only [L', hex, ↓reduceDIte] at hmem
  rwa [f.injective hex.choose_spec] at hmem

/-- Lift an induced graph embedding `G ↪g H` to an induced embedding `G.totalGraph ↪g H.totalGraph`
between total graphs. -/
def Embedding.totalGraph {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    G.totalGraph ↪g H.totalGraph where
  toFun
    | Sum.inl v => Sum.inl (f v)
    | Sum.inr e => Sum.inr ⟨e.val.map f,
        Sym2.ind (fun _ _ huv ↦ f.map_adj_iff.mpr huv) e.val e.property⟩
  inj' := by
    rintro (u | e₁) (v | e₂) h
    · exact congrArg Sum.inl (f.injective (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (Subtype.ext
        (Sym2.map.injective f.injective (congrArg Subtype.val (Sum.inr.inj h))))
  map_rel_iff' := by
    rintro (u | e₁) (v | e₂)
    · exact f.map_rel_iff
    · change f u ∈ (e₂.val.map f : Sym2 W) ↔ u ∈ (e₂ : Sym2 V)
      simp [Sym2.mem_map, f.injective.eq_iff]
    · change f v ∈ (e₁.val.map f : Sym2 W) ↔ v ∈ (e₁ : Sym2 V)
      simp [Sym2.mem_map, f.injective.eq_iff]
    · change (⟨e₁.val.map f, _⟩ : H.edgeSet) ≠ ⟨e₂.val.map f, _⟩ ∧
          (∃ w, w ∈ (e₁.val.map f : Sym2 W) ∧ w ∈ (e₂.val.map f : Sym2 W)) ↔
          e₁ ≠ e₂ ∧ ∃ u, u ∈ (e₁ : Sym2 V) ∧ u ∈ (e₂ : Sym2 V)
      simp only [ne_eq, Subtype.ext_iff, (Sym2.map.injective f.injective).eq_iff, Sym2.mem_map]
      refine and_congr_right fun _ ↦ ⟨?_, fun ⟨u, h₁, h₂⟩ ↦ ⟨f u, ⟨u, h₁, rfl⟩, ⟨u, h₂, rfl⟩⟩⟩
      rintro ⟨_, ⟨a, ha, rfl⟩, ⟨_, hb, hw⟩⟩; exact ⟨a, ha, f.injective hw ▸ hb⟩

@[simp, grind =] theorem Embedding.totalGraph_apply_inl {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (v : V) : f.totalGraph (Sum.inl v) = Sum.inl (f v) := rfl

@[simp, grind =] theorem Embedding.totalGraph_apply_inr_coe {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (e : G.edgeSet) : ((f.totalGraph (Sum.inr e)) : W ⊕ H.edgeSet) =
      Sum.inr ⟨e.val.map f, Sym2.ind (fun _ _ huv ↦ f.map_adj_iff.mpr huv) e.val e.property⟩ := rfl

private def IsPartialListColoring (H : SimpleGraph V) (S : Finset V) (L : V → Finset ℕ)
    (c : V → ℕ) : Prop :=
  (∀ x ∈ S, c x ∈ L x) ∧ ∀ x ∈ S, ∀ y ∈ S, H.Adj x y → c x ≠ c y

private lemma IsPartialListColoring.insert_of_card_lt {H : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableEq V] {S : Finset V} {L : V → Finset ℕ} {c : V → ℕ}
    (hc : IsPartialListColoring H S L c) {z : V} (hzS : z ∉ S)
    (hlt : (S.filter (H.Adj z)).card < (L z).card) :
    ∃ c' : V → ℕ, IsPartialListColoring H (insert z S) L c' := by
  let used : Finset ℕ := (S.filter (H.Adj z)).image c
  obtain ⟨col, hcol⟩ : (L z \ used).Nonempty := Finset.ne_empty_iff_nonempty.mp fun hemp ↦
    not_le_of_gt hlt ((Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)).trans
      Finset.card_image_le)
  obtain ⟨hcolL, hcolU⟩ := Finset.mem_sdiff.mp hcol
  refine ⟨Function.update c z col, fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · rcases Finset.mem_insert.mp hx with rfl | hxS
    exacts [by simp [hcolL], by simp [ne_of_mem_of_not_mem hxS hzS, hc.1 x hxS]]
  · rcases Finset.mem_insert.mp hx with hxz | hxS <;> rcases Finset.mem_insert.mp hy with hyz | hyS
    · subst hxz; subst hyz; exact (H.loopless.irrefl _ hxy).elim
    · subst hxz
      simp only [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hyS hzS)]
      exact fun heq ↦ hcolU (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyS, hxy⟩, heq.symm⟩)
    · subst hyz
      simp only [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hxS hzS)]
      exact fun heq ↦ hcolU (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, hxy.symm⟩, heq⟩)
    · simp only [Function.update_of_ne (ne_of_mem_of_not_mem hxS hzS),
        Function.update_of_ne (ne_of_mem_of_not_mem hyS hzS)]; exact hc.2 x hxS y hyS hxy

/-- Every finite simple graph whose vertices all have degree at most `d` is `(d + 1)`-choosable. -/
theorem isChoosable_of_forall_degree_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hdeg : ∀ v : V, G.degree v ≤ d) : G.IsChoosable (d + 1) := fun L hL ↦ by
  classical
  have hall : ∀ S : Finset V, ∃ c : V → ℕ, IsPartialListColoring G S L c := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ 0, by simp [IsPartialListColoring]⟩
    | @insert a S ha ih =>
      obtain ⟨c, hc⟩ := ih
      have hle : (S.filter (G.Adj a)).card ≤ d := ((Finset.card_le_card fun w hw ↦
        (G.mem_neighborFinset a w).mpr (Finset.mem_filter.mp hw).2).trans_eq
        (G.card_neighborFinset_eq_degree a)).trans (hdeg a)
      exact hc.insert_of_card_lt ha (lt_of_le_of_lt hle (hL a))
  obtain ⟨c, hcL, hcA⟩ := hall Finset.univ
  exact ⟨c, fun v ↦ hcL v (Finset.mem_univ v),
    fun u v huv ↦ hcA u (Finset.mem_univ u) v (Finset.mem_univ v) huv⟩

private lemma sym2_eq_of_mem_of_mem_of_ne {x y : V} (hne : x ≠ y) {f : Sym2 V} (hx : x ∈ f)
    (hy : y ∈ f) : f = s(x, y) := by
  revert hx hy; refine Sym2.ind (fun a b hxa hya ↦ ?_) f; rw [Sym2.eq_iff]
  rcases Sym2.mem_iff.mp hxa with rfl | rfl <;> rcases Sym2.mem_iff.mp hya with rfl | rfl
  exacts [(hne rfl).elim, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, (hne rfl).elim]

private lemma card_filter_edgeSet_mem_eq_degree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq V] (v : V) :
    (Finset.univ.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)).card = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree v]
  refine Finset.card_bij (fun e he ↦ Sym2.Mem.other ((Finset.mem_filter.mp he).2))
    (fun e he ↦ (G.mem_neighborFinset v _).mpr
      (by rw [← G.mem_edgeSet, Sym2.other_spec (Finset.mem_filter.mp he).2]; exact e.property))
    (fun e₁ he₁ e₂ he₂ h ↦ Subtype.ext (by
      rw [← Sym2.other_spec (Finset.mem_filter.mp he₁).2,
        ← Sym2.other_spec (Finset.mem_filter.mp he₂).2, h])) fun w hw ↦ ?_
  have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
  refine ⟨⟨s(v, w), hadj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left v w⟩, ?_⟩
  rcases Sym2.eq_iff.mp (Sym2.other_spec (Sym2.mem_mk_left v w)) with ⟨-, h2⟩ | ⟨h1, -⟩
  exacts [h2, (hadj.ne h1).elim]

/-- If a finite simple graph `G` is `d`-regular with `1 ≤ d`, then its total graph `G.totalGraph`
is `(2 * d)`-regular. -/
theorem IsRegularOfDegree.totalGraph [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel G.totalGraph.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hreg : G.IsRegularOfDegree d) : G.totalGraph.IsRegularOfDegree (2 * d) := by
  classical
  have hdisj_sum : ∀ (A : Finset V) (B : Finset G.edgeSet),
      Disjoint (A.image Sum.inl) (B.image Sum.inr) := fun A B ↦
    Finset.disjoint_left.mpr fun _ ha hb ↦ by
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨_, -, h⟩ := Finset.mem_image.mp hb; cases h
  rintro (v | ⟨e₀, he₀⟩)
  · rw [← G.totalGraph.card_neighborFinset_eq_degree]
    have heq : G.totalGraph.neighborFinset (Sum.inl v) = (G.neighborFinset v).image Sum.inl ∪
        (Finset.univ.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)).image Sum.inr := by
      ext (w | f) <;> simp [mem_neighborFinset]
    rw [heq, Finset.card_union_of_disjoint (hdisj_sum _ _),
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective,
      G.card_neighborFinset_eq_degree, card_filter_edgeSet_mem_eq_degree, hreg v]; omega
  · revert he₀; refine Sym2.ind (fun x y hxy ↦ ?_) e₀
    let e : G.edgeSet := ⟨s(x, y), hxy⟩
    rw [← G.totalGraph.card_neighborFinset_eq_degree]
    let Ex : Finset G.edgeSet := (Finset.univ.filter fun f : G.edgeSet ↦ x ∈ (f : Sym2 V)).erase e
    let Ey : Finset G.edgeSet := (Finset.univ.filter fun f : G.edgeSet ↦ y ∈ (f : Sym2 V)).erase e
    have heq : G.totalGraph.neighborFinset (Sum.inr e) =
        ({x, y} : Finset V).image Sum.inl ∪ (Ex ∪ Ey).image Sum.inr := by
      ext (w | f); · simp [e, mem_neighborFinset]
      simp only [mem_neighborFinset, totalGraph_adj_inr_inr, Finset.mem_union, Finset.mem_image,
        reduceCtorEq, and_false, exists_false, false_or, Sum.inr.injEq, exists_eq_right, Ex, Ey,
        Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hne, z, hz₁, hz₂⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases Sym2.mem_iff.mp hz₁ with rfl | rfl
        exacts [Or.inl ⟨hne.symm, hz₂⟩, Or.inr ⟨hne.symm, hz₂⟩]
      · rcases h with ⟨hne, hxf⟩ | ⟨hne, hyf⟩
        exacts [⟨hne.symm, x, Sym2.mem_mk_left x y, hxf⟩, ⟨hne.symm, y, Sym2.mem_mk_right x y, hyf⟩]
    have hdisj₂ : Disjoint Ex Ey := Finset.disjoint_left.mpr fun f hfx hfy ↦
      (Finset.mem_erase.mp hfx).1 (Subtype.ext (sym2_eq_of_mem_of_mem_of_ne hxy.ne
        (Finset.mem_filter.mp (Finset.mem_erase.mp hfx).2).2
        (Finset.mem_filter.mp (Finset.mem_erase.mp hfy).2).2))
    have hex_mem : e ∈ Finset.univ.filter fun f : G.edgeSet ↦ x ∈ (f : Sym2 V) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left x y⟩
    have hey_mem : e ∈ Finset.univ.filter fun f : G.edgeSet ↦ y ∈ (f : Sym2 V) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_right x y⟩
    rw [heq, Finset.card_union_of_disjoint (hdisj_sum _ _),
      Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_pair hxy.ne,
      Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_union_of_disjoint hdisj₂,
      Finset.card_erase_of_mem hex_mem, Finset.card_erase_of_mem hey_mem,
      card_filter_edgeSet_mem_eq_degree, card_filter_edgeSet_mem_eq_degree, hreg x, hreg y]; omega

end ChoosabilityAndEmbeddings

end SimpleGraph

namespace Graph

/-! ### 2. The Total Graph of a Multigraph -/

section TotalGraph

variable {α β α' β' : Type*}

/-- The *total graph* `G.totalGraph` of a multigraph `G : Graph α β` on `V(G) ⊕ E(G)`:
two distinct actual vertices are adjacent iff adjacent in `G`; an actual vertex and actual edge are
adjacent iff incident in `G`; and two actual edges are adjacent iff adjacent in `G.lineGraph`. -/
def totalGraph (G : Graph α β) : SimpleGraph (V(G) ⊕ E(G)) where
  Adj
    | Sum.inl u, Sum.inl v => u ≠ v ∧ G.Adj u.val v.val
    | Sum.inl v, Sum.inr e => G.Inc e.val v.val
    | Sum.inr e, Sum.inl v => G.Inc e.val v.val
    | Sum.inr e₁, Sum.inr e₂ => G.lineGraph.Adj e₁ e₂
  symm := ⟨by rintro (u | e₁) (v | e₂) h; exacts [⟨h.1.symm, h.2.symm⟩, h, h, h.symm]⟩
  loopless := ⟨by rintro (v | e) h; exacts [h.1 rfl, G.lineGraph.loopless.irrefl e h]⟩

/-- Definitional expansion of adjacency in `Graph.totalGraph`. -/
theorem totalGraph_adj_def (G : Graph α β) (x y : V(G) ⊕ E(G)) :
    G.totalGraph.Adj x y ↔
      match x, y with
      | Sum.inl u, Sum.inl v => u ≠ v ∧ G.Adj u.val v.val
      | Sum.inl v, Sum.inr e => G.Inc e.val v.val
      | Sum.inr e, Sum.inl v => G.Inc e.val v.val
      | Sum.inr e₁, Sum.inr e₂ => G.lineGraph.Adj e₁ e₂ := Iff.rfl

@[simp, grind =] theorem totalGraph_adj_inl_inl {G : Graph α β} {u v : V(G)} :
    G.totalGraph.Adj (Sum.inl u) (Sum.inl v) ↔ u ≠ v ∧ G.Adj u.val v.val := Iff.rfl

/-- On a loopless multigraph, vertex elements of `G.totalGraph` are adjacent iff adjacent in `G`. -/
theorem totalGraph_adj_inl_inl_of_loopless {G : Graph α β} [G.Loopless] {u v : V(G)} :
    G.totalGraph.Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u.val v.val := G.toSimpleGraph_adj_iff u v

@[simp, grind =] theorem totalGraph_adj_inl_inr {G : Graph α β} {v : V(G)} {e : E(G)} :
    G.totalGraph.Adj (Sum.inl v) (Sum.inr e) ↔ G.Inc e.val v.val := Iff.rfl

@[simp, grind =] theorem totalGraph_adj_inr_inl {G : Graph α β} {e : E(G)} {v : V(G)} :
    G.totalGraph.Adj (Sum.inr e) (Sum.inl v) ↔ G.Inc e.val v.val := Iff.rfl

@[simp, grind =] theorem totalGraph_adj_inr_inr {G : Graph α β} {e₁ e₂ : E(G)} :
    G.totalGraph.Adj (Sum.inr e₁) (Sum.inr e₂) ↔ G.lineGraph.Adj e₁ e₂ := Iff.rfl

/-- Canonical induced embedding of `G.toSimpleGraph` into `G.totalGraph` via `Sum.inl`. -/
def totalGraphInlEmb (G : Graph α β) : G.toSimpleGraph ↪g G.totalGraph :=
  ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩

@[simp, grind =] theorem totalGraphInlEmb_apply (G : Graph α β) (v : V(G)) :
    G.totalGraphInlEmb v = Sum.inl v := rfl

/-- Canonical induced embedding of `G.lineGraph` into `G.totalGraph` via `Sum.inr`. -/
def totalGraphInrEmb (G : Graph α β) : G.lineGraph ↪g G.totalGraph :=
  ⟨⟨Sum.inr, Sum.inr_injective⟩, Iff.rfl⟩

@[simp, grind =] theorem totalGraphInrEmb_apply (G : Graph α β) (e : E(G)) :
    G.totalGraphInrEmb e = Sum.inr e := rfl

/-- Lift a multigraph isomorphism `G.Iso G'` to an isomorphism between total graphs. -/
def Iso.totalGraph {G : Graph α β} {G' : Graph α' β'} (f : G.Iso G') :
    G.totalGraph ≃g G'.totalGraph where
  toEquiv := Equiv.sumCongr f.vertexEquiv f.edgeEquiv
  map_rel_iff' := by
    rintro (u | e₁) (v | e₂)
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, totalGraph_adj_inl_inl, ne_eq,
        EmbeddingLike.apply_eq_iff_eq]
      refine and_congr_right fun _ ↦ ⟨fun ⟨e', he'⟩ ↦ ⟨(f.edgeEquiv.symm ⟨e', he'.edge_mem⟩).val,
        (f.map_isLink_iff (f.edgeEquiv.symm ⟨e', he'.edge_mem⟩) u v).mp (by simpa using he')⟩,
        fun ⟨e, he⟩ ↦ ⟨(f.edgeEquiv ⟨e, he.edge_mem⟩).val,
          (f.map_isLink_iff ⟨e, he.edge_mem⟩ u v).mpr he⟩⟩
    · exact f.map_inc_iff e₂ u
    · exact f.map_inc_iff e₁ v
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, totalGraph_adj_inr_inr, ← f.lineGraph_apply]
      exact f.lineGraph.map_rel_iff

@[simp, grind =] theorem Iso.totalGraph_apply_inl {G : Graph α β} {G' : Graph α' β'}
    (f : G.Iso G') (v : V(G)) : f.totalGraph (Sum.inl v) = Sum.inl (f.vertexEquiv v) := rfl

@[simp, grind =] theorem Iso.totalGraph_apply_inr {G : Graph α β} {G' : Graph α' β'}
    (f : G.Iso G') (e : E(G)) : f.totalGraph (Sum.inr e) = Sum.inr (f.edgeEquiv e) := rfl

@[simp, grind =] theorem Iso.totalGraph_symm_apply_inl {G : Graph α β} {G' : Graph α' β'}
    (f : G.Iso G') (v : V(G')) :
    f.totalGraph.symm (Sum.inl v) = Sum.inl (f.vertexEquiv.symm v) := rfl

@[simp, grind =] theorem Iso.totalGraph_symm_apply_inr {G : Graph α β} {G' : Graph α' β'}
    (f : G.Iso G') (e : E(G')) :
    f.totalGraph.symm (Sum.inr e) = Sum.inr (f.edgeEquiv.symm e) := rfl

private lemma ofSimpleGraph_inc_iff {H : SimpleGraph α} {e : E(ofSimpleGraph H)} {x : α} :
    (ofSimpleGraph H).Inc e.val x ↔ x ∈ e.val := by
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨u, v, huv⟩ := (ofSimpleGraph H).exists_isLink_of_mem_edgeSet e.property
    rw [(ofSimpleGraph_isLink _ _ _ _).mp huv |>.1]
    rcases h.eq_or_eq_of_isLink huv with rfl | rfl
    exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]
  · obtain ⟨y, heq⟩ := Sym2.mem_iff_exists.mp hx
    exact ((ofSimpleGraph_isLink H e.val x y).mpr
      ⟨heq, by simpa only [edgeSet_ofSimpleGraph] using e.property⟩).inc_left

/-- Canonical isomorphism `(Graph.ofSimpleGraph H).totalGraph ≃g H.totalGraph`. -/
def totalGraphOfSimpleGraphIso (H : SimpleGraph α) :
    (ofSimpleGraph H).totalGraph ≃g H.totalGraph where
  toEquiv := Equiv.sumCongr
    { toFun := Subtype.val, invFun := fun v ↦ ⟨v, by simp⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    (lineGraphOfSimpleGraphIso H).toEquiv
  map_rel_iff' := by
    rintro (u | e₁) (v | e₂)
    · change H.Adj u.val v.val ↔ u ≠ v ∧ (ofSimpleGraph H).Adj u.val v.val
      rw [ofSimpleGraph_adj_iff]
      exact ⟨fun h ↦ ⟨fun heq ↦ h.ne (congrArg Subtype.val heq), h⟩, fun h ↦ h.2⟩
    · change u.val ∈ ((lineGraphOfSimpleGraphIso H e₂) : Sym2 α) ↔
        (ofSimpleGraph H).Inc e₂.val u.val
      rw [coe_lineGraphOfSimpleGraphIso_apply, ofSimpleGraph_inc_iff]
    · change v.val ∈ ((lineGraphOfSimpleGraphIso H e₁) : Sym2 α) ↔
        (ofSimpleGraph H).Inc e₁.val v.val
      rw [coe_lineGraphOfSimpleGraphIso_apply, ofSimpleGraph_inc_iff]
    · change H.totalGraph.Adj (Sum.inr (lineGraphOfSimpleGraphIso H e₁))
          (Sum.inr (lineGraphOfSimpleGraphIso H e₂)) ↔ (ofSimpleGraph H).lineGraph.Adj e₁ e₂
      rw [SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph]
      exact (lineGraphOfSimpleGraphIso H).map_rel_iff

@[simp, grind =] theorem totalGraphOfSimpleGraphIso_apply_inl (H : SimpleGraph α)
    (v : V(ofSimpleGraph H)) : totalGraphOfSimpleGraphIso H (Sum.inl v) = Sum.inl v.val := rfl

@[simp, grind =] theorem totalGraphOfSimpleGraphIso_apply_inr (H : SimpleGraph α)
    (e : E(ofSimpleGraph H)) :
    totalGraphOfSimpleGraphIso H (Sum.inr e) = Sum.inr (lineGraphOfSimpleGraphIso H e) := rfl

@[simp, grind =] theorem totalGraphOfSimpleGraphIso_symm_apply_inl (H : SimpleGraph α) (v : α) :
    (totalGraphOfSimpleGraphIso H).symm (Sum.inl v) = Sum.inl ⟨v, by simp⟩ := rfl

@[simp, grind =] theorem totalGraphOfSimpleGraphIso_symm_apply_inr (H : SimpleGraph α)
    (e : H.edgeSet) : (totalGraphOfSimpleGraphIso H).symm (Sum.inr e) =
      Sum.inr ((lineGraphOfSimpleGraphIso H).symm e) := rfl

/-- The total chromatic number of `Graph.ofSimpleGraph H` agrees with that of `H`. -/
theorem chromaticNumber_totalGraph_ofSimpleGraph (H : SimpleGraph α) :
    (ofSimpleGraph H).totalGraph.chromaticNumber = H.totalGraph.chromaticNumber :=
  SimpleGraph.chromaticNumber_congr (totalGraphOfSimpleGraphIso H)

/-- On a finite vertex type, `(Graph.ofSimpleGraph H).totalGraph` and `H.totalGraph` have equal list
chromatic numbers. -/
theorem listChromaticNumber_totalGraph_ofSimpleGraph [Finite α] (H : SimpleGraph α) :
    (ofSimpleGraph H).totalGraph.listChromaticNumber = H.totalGraph.listChromaticNumber :=
  (totalGraphOfSimpleGraphIso H).listChromaticNumber_eq

/-- On a finite vertex type, `(Graph.ofSimpleGraph H).lineGraph` and `H.lineGraph` have equal list
chromatic numbers. -/
theorem listChromaticNumber_lineGraph_ofSimpleGraph [Finite α] (H : SimpleGraph α) :
    (ofSimpleGraph H).lineGraph.listChromaticNumber = H.lineGraph.listChromaticNumber :=
  (lineGraphOfSimpleGraphIso H).listChromaticNumber_eq

end TotalGraph

end Graph

namespace SimpleGraph

/-! ### 3. Subdivision Graph and `subdivisionGraph.square = totalGraph` -/

section SubdivisionGraph

variable {V : Type*}

/-- The *subdivision graph* $S(G)$ of a simple graph `G` on `V ⊕ G.edgeSet`, obtained by
subdividing each edge once: `Sum.inl v` and `Sum.inr e` are adjacent iff `v ∈ (e : Sym2 V)`, while
both `V` and `G.edgeSet` are independent sets. -/
def subdivisionGraph (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) where
  Adj
    | Sum.inl _, Sum.inl _ => False
    | Sum.inl v, Sum.inr e => v ∈ (e : Sym2 V)
    | Sum.inr e, Sum.inl v => v ∈ (e : Sym2 V)
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by rintro (u | e₁) (v | e₂) h <;> exact h⟩
  loopless := ⟨by rintro (v | e) h <;> exact h⟩

/-- Definitional expansion of adjacency in `SimpleGraph.subdivisionGraph`. -/
theorem subdivisionGraph_adj_def (G : SimpleGraph V) (x y : V ⊕ G.edgeSet) :
    G.subdivisionGraph.Adj x y ↔
      match x, y with
      | Sum.inl _, Sum.inl _ => False
      | Sum.inl v, Sum.inr e => v ∈ (e : Sym2 V)
      | Sum.inr e, Sum.inl v => v ∈ (e : Sym2 V)
      | Sum.inr _, Sum.inr _ => False := Iff.rfl

@[simp, grind =] theorem subdivisionGraph_adj_inl_inl {G : SimpleGraph V} {u v : V} :
    G.subdivisionGraph.Adj (Sum.inl u) (Sum.inl v) ↔ False := Iff.rfl

@[simp, grind =] theorem subdivisionGraph_adj_inl_inr {G : SimpleGraph V} {v : V} {e : G.edgeSet} :
    G.subdivisionGraph.Adj (Sum.inl v) (Sum.inr e) ↔ v ∈ (e : Sym2 V) := Iff.rfl

@[simp, grind =] theorem subdivisionGraph_adj_inr_inl {G : SimpleGraph V} {e : G.edgeSet} {v : V} :
    G.subdivisionGraph.Adj (Sum.inr e) (Sum.inl v) ↔ v ∈ (e : Sym2 V) := Iff.rfl

@[simp, grind =] theorem subdivisionGraph_adj_inr_inr {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} :
    G.subdivisionGraph.Adj (Sum.inr e₁) (Sum.inr e₂) ↔ False := Iff.rfl

/-- Every subdivision graph `G.subdivisionGraph` is bipartite (`2`-colorable). -/
theorem isBipartite_subdivisionGraph (G : SimpleGraph V) : G.subdivisionGraph.IsBipartite :=
  ⟨Coloring.mk (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1))
    (by rintro (u | e₁) (v | e₂) h <;> simp at h ⊢)⟩

/-- The square of `G.subdivisionGraph` equals the total graph `G.totalGraph`. -/
@[simp]
theorem square_subdivisionGraph (G : SimpleGraph V) : G.subdivisionGraph.square = G.totalGraph := by
  ext (u | e₁) (v | e₂)
  · simp only [square_adj_iff, subdivisionGraph_adj_inl_inl, false_or, totalGraph_adj_inl_inl]
    refine ⟨fun ⟨hne, w, hw₁, hw₂⟩ ↦ ?_, fun hadj ↦ ⟨fun h ↦ hadj.ne (Sum.inl.inj h),
      Sum.inr ⟨s(u, v), hadj⟩, Sym2.mem_mk_left u v, Sym2.mem_mk_right u v⟩⟩
    rcases w with _ | ⟨e, he⟩; · exact hw₁.elim
    rwa [← G.mem_edgeSet, ← sym2_eq_of_mem_of_mem_of_ne (fun h ↦ hne (congrArg Sum.inl h)) hw₁ hw₂]
  · simp only [square_adj_iff, subdivisionGraph_adj_inl_inr, totalGraph_adj_inl_inr]
    exact ⟨fun ⟨_, h⟩ ↦ h.elim id fun ⟨w, _, _⟩ ↦ by cases w <;> contradiction,
      fun h ↦ ⟨by simp, Or.inl h⟩⟩
  · simp only [square_adj_iff, subdivisionGraph_adj_inr_inl, totalGraph_adj_inr_inl]
    exact ⟨fun ⟨_, h⟩ ↦ h.elim id fun ⟨w, _, _⟩ ↦ by cases w <;> contradiction,
      fun h ↦ ⟨by simp, Or.inl h⟩⟩
  · simp only [square_adj_iff, subdivisionGraph_adj_inr_inr, false_or, totalGraph_adj_inr_inr]
    refine ⟨fun ⟨hne, w, h₁, h₂⟩ ↦ ⟨fun h ↦ hne (congrArg Sum.inr h), ?_⟩,
      fun ⟨hne, v, h₁, h₂⟩ ↦ ⟨fun h ↦ hne (Sum.inr.inj h), Sum.inl v, h₁, h₂⟩⟩
    rcases w with v | _; exacts [⟨v, h₁, h₂⟩, h₁.elim]

end SubdivisionGraph

end SimpleGraph

/-! ### 4. Line-Graph Claw-Freeness and Tuza's Inequality -/

namespace Graph

section ClawFreeAndTuza

variable {α β : Type*}

/-- The line graph of any multigraph `G` is claw-free: every edge's neighborhood in `G.lineGraph`
is covered by the two incidence cliques of its endpoints. -/
theorem isClawFree_lineGraph (G : Graph α β) : G.lineGraph.IsClawFree := fun e ↦ by
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.property
  let C : Bool → Set E(G) := fun b ↦
    if b then Subtype.val ⁻¹' G.incidenceSet x else Subtype.val ⁻¹' G.incidenceSet y
  have hC : ∀ b : Bool, G.lineGraph.IsClique (C b) := by
    rintro (_ | _) <;> exact G.isClique_lineGraph_incidenceSet _
  refine SimpleGraph.indepSetFreeOn_neighborSet_of_subset_iUnion_isClique hC fun f hf ↦ ?_
  obtain ⟨-, z, hez, hfz⟩ := lineGraph_adj.mp hf
  rcases hez.eq_or_eq_of_isLink hxy with rfl | rfl
  exacts [Set.mem_iUnion.mpr ⟨true, hfz⟩, Set.mem_iUnion.mpr ⟨false, hfz⟩]

/-- Every vertex incidence count of a finite-edge multigraph is at most the list chromatic number
of its line graph. -/
theorem incidenceCount_le_listChromaticNumber_lineGraph (G : Graph α β) [Finite E(G)] (x : α) :
    G.incidenceCount x ≤ G.lineGraph.listChromaticNumber :=
  Nat.cast_le.mp ((G.incidenceCount_le_chromaticNumber_lineGraph x).trans
    G.lineGraph.isChoosable_listChromaticNumber.colorable.chromaticNumber_le)

private lemma toSimpleGraph_degree_le_incidenceCount (G : Graph α β) [Fintype V(G)] [Finite E(G)]
    [DecidableRel G.toSimpleGraph.Adj] (v : V(G)) :
    G.toSimpleGraph.degree v ≤ G.incidenceCount v.val := by
  classical
  have : Fintype E(G) := Fintype.ofFinite E(G)
  rw [← G.toSimpleGraph.card_neighborFinset_eq_degree v, ← G.card_filter_inc_eq_incidenceCount
      v.val]
  have hex : ∀ u ∈ G.toSimpleGraph.neighborFinset v, ∃ e : E(G), G.IsLink e.val v.val u.val := by
    intro u hu; obtain ⟨-, e, he⟩ := (G.toSimpleGraph.mem_neighborFinset v u).mp hu
    exact ⟨⟨e, he.edge_mem⟩, he⟩
  let g : {u // u ∈ G.toSimpleGraph.neighborFinset v} → E(G) :=
      fun u ↦ (hex u.val u.property).choose
  have hg_inj : Function.Injective g := fun u₁ u₂ hge ↦ by
    have h1 := (hex u₁.val u₁.property).choose_spec
    have h2 : G.IsLink (g u₁).val v.val u₂.val.val := hge ▸ (hex u₂.val u₂.property).choose_spec
    exact Subtype.ext (Subtype.ext (h1.isLink_iff_eq.mp h2).symm)
  calc (G.toSimpleGraph.neighborFinset v).card
      = ((G.toSimpleGraph.neighborFinset v).attach.image g).card := by
          rw [Finset.card_image_of_injective _ hg_inj, Finset.card_attach]
    _ ≤ (Finset.univ.filter fun e : E(G) ↦ G.Inc e.val v.val).card :=
        Finset.card_le_card fun _ hx ↦ by
          obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hex u.val u.property).choose_spec.inc_left⟩

/-- **Tuza's inequality (multigraph choosability form)**: if `G` has finite vertex and edge sets
and `G.lineGraph` is `k`-choosable, then `G.totalGraph` is `(k + 2)`-choosable. -/
theorem isChoosable_totalGraph_add_two_of_lineGraph {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {k : ℕ} (hL : G.lineGraph.IsChoosable k) : G.totalGraph.IsChoosable (k + 2) := by
  cases nonempty_fintype V(G); cases nonempty_fintype E(G); classical
  have hV_choos : G.toSimpleGraph.IsChoosable (k + 2) :=
    SimpleGraph.isChoosable_of_forall_degree_le fun v ↦ by
      have h1 : G.incidenceCount v.val ≤ k := Nat.cast_le.mp
        ((G.incidenceCount_le_chromaticNumber_lineGraph v.val).trans
            hL.colorable.chromaticNumber_le)
      exact (toSimpleGraph_degree_le_incidenceCount G v).trans (by omega)
  intro L hLcard
  obtain ⟨cV, hcVL, hcVA⟩ := hV_choos (fun v ↦ L (Sum.inl v)) fun v ↦ hLcard (Sum.inl v)
  let ends : E(G) → Finset V(G) := fun e ↦ Finset.univ.filter fun v : V(G) ↦ G.Inc e.val v.val
  have hends_card : ∀ e : E(G), (ends e).card ≤ 2 := fun e ↦ by
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.property
    refine (Finset.card_le_card (t := {⟨x, hxy.left_mem⟩, ⟨y, hxy.right_mem⟩}) fun v hv ↦ ?_).trans
      (Finset.card_insert_le _ _)
    rcases ((Finset.mem_filter.mp hv).2).eq_or_eq_of_isLink hxy with hvx | hvy
    exacts [Finset.mem_insert.mpr (Or.inl (Subtype.ext hvx)),
      Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext hvy)))]
  let L' : E(G) → Finset ℕ := fun e ↦ L (Sum.inr e) \ (ends e).image cV
  obtain ⟨cE, hcEL, hcEA⟩ := hL L' fun e ↦ by
    have := Finset.card_sdiff_add_card_inter (L (Sum.inr e)) ((ends e).image cV)
    have : (L (Sum.inr e) ∩ (ends e).image cV).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans
        (Finset.card_image_le.trans (hends_card e))
    have := hLcard (Sum.inr e); dsimp only [L']; omega
  refine ⟨Sum.elim cV cE, by rintro (v | e); exacts [hcVL v, (Finset.mem_sdiff.mp (hcEL e)).1], ?_⟩
  rintro (u | e₁) (v | e₂) hadj
  · exact hcVA hadj
  · exact fun heq ↦ (Finset.mem_sdiff.mp (hcEL e₂)).2
      (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj⟩, heq⟩)
  · exact fun heq ↦ (Finset.mem_sdiff.mp (hcEL e₁)).2
      (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hadj⟩, heq.symm⟩)
  · exact hcEA hadj

/-- **Tuza's inequality for finite multigraphs**:
`G.totalGraph.listChromaticNumber ≤ G.lineGraph.listChromaticNumber + 2`. -/
theorem listChromaticNumber_totalGraph_le_lineGraph_add_two (G : Graph α β) [Finite V(G)]
    [Finite E(G)] : G.totalGraph.listChromaticNumber ≤ G.lineGraph.listChromaticNumber + 2 :=
  (G.totalGraph.listChromaticNumber_le_iff _).mpr
    (isChoosable_totalGraph_add_two_of_lineGraph G.lineGraph.isChoosable_listChromaticNumber)

end ClawFreeAndTuza

end Graph

namespace SimpleGraph

section ClawFreeAndTuza

variable {V : Type*}

/-- Every vertex degree of a finite simple graph is at most `G.lineGraph.listChromaticNumber`. -/
theorem degree_le_listChromaticNumber_lineGraph [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : G.degree v ≤ G.lineGraph.listChromaticNumber :=
  Nat.cast_le.mp ((G.degree_le_chromaticNumber_lineGraph v).trans
    G.lineGraph.isChoosable_listChromaticNumber.colorable.chromaticNumber_le)

/-- **Tuza's inequality (choosability form)**: if `[Finite V]` and `G.lineGraph` is `k`-choosable,
then `G.totalGraph` is `(k + 2)`-choosable. -/
theorem isChoosable_totalGraph_add_two_of_lineGraph [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hL : G.lineGraph.IsChoosable k) : G.totalGraph.IsChoosable (k + 2) :=
  (Graph.totalGraphOfSimpleGraphIso G).isChoosable_iff.mp
    (Graph.isChoosable_totalGraph_add_two_of_lineGraph (G := Graph.ofSimpleGraph G)
      ((Graph.lineGraphOfSimpleGraphIso G).isChoosable_iff.mpr hL))

/-- **Tuza's inequality for finite simple graphs**:
$\mathrm{ch}(T(G)) \le \mathrm{ch}(L(G)) + 2$. -/
theorem listChromaticNumber_totalGraph_le_lineGraph_add_two [Finite V] (G : SimpleGraph V) :
    G.totalGraph.listChromaticNumber ≤ G.lineGraph.listChromaticNumber + 2 :=
  (G.totalGraph.listChromaticNumber_le_iff _).mpr
    (isChoosable_totalGraph_add_two_of_lineGraph G.lineGraph.isChoosable_listChromaticNumber)

end ClawFreeAndTuza

/-! ### 5. List Coloring Conjecture Predicates, Hierarchy, and Gap-Three Obstruction -/

/-- **List Edge Coloring Conjecture (simple graphs)** (Vizing, Bollobás–Harris, Albertson–Collins,
Erdős, Gupta, Haggkvist–Chetwynd): every finite simple graph `G` satisfies
`G.lineGraph.listChromaticNumber = G.lineGraph.chromaticNumber.toNat`. -/
def ListEdgeColoringConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.lineGraph.listChromaticNumber = G.lineGraph.chromaticNumber.toNat

theorem listEdgeColoringConjecture_def : ListEdgeColoringConjecture =
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.lineGraph.listChromaticNumber = G.lineGraph.chromaticNumber.toNat := rfl

@[simp, grind =] theorem listEdgeColoringConjecture_iff : ListEdgeColoringConjecture ↔
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.lineGraph.listChromaticNumber = G.lineGraph.chromaticNumber.toNat := Iff.rfl

/-- **Claw-Free List Coloring Conjecture** (Gravier–Maffray, 1997): every finite claw-free simple
graph `G` satisfies `G.listChromaticNumber = G.chromaticNumber.toNat`. -/
def ClawFreeListColoringConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.IsClawFree → G.listChromaticNumber = G.chromaticNumber.toNat

theorem clawFreeListColoringConjecture_def : ClawFreeListColoringConjecture =
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.IsClawFree → G.listChromaticNumber = G.chromaticNumber.toNat := rfl

@[simp, grind =] theorem clawFreeListColoringConjecture_iff : ClawFreeListColoringConjecture ↔
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.IsClawFree → G.listChromaticNumber = G.chromaticNumber.toNat := Iff.rfl

/-- **List Total Coloring Conjecture (simple graphs)** (Borodin–Kostochka–Woodall, 1997;
Juvan–Mohar–Škrekovski, 1998): every finite simple graph `G` satisfies
`G.totalGraph.listChromaticNumber = G.totalGraph.chromaticNumber.toNat`. -/
def ListTotalColoringConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.totalGraph.listChromaticNumber = G.totalGraph.chromaticNumber.toNat

theorem listTotalColoringConjecture_def : ListTotalColoringConjecture =
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.totalGraph.listChromaticNumber = G.totalGraph.chromaticNumber.toNat := rfl

@[simp, grind =] theorem listTotalColoringConjecture_iff : ListTotalColoringConjecture ↔
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.totalGraph.listChromaticNumber = G.totalGraph.chromaticNumber.toNat := Iff.rfl

/-- **List Square Coloring Conjecture** (Kostochka–Woodall, 2001): every finite simple graph `G`
satisfies `G.square.listChromaticNumber = G.square.chromaticNumber.toNat`. -/
def ListSquareColoringConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.square.listChromaticNumber = G.square.chromaticNumber.toNat

theorem listSquareColoringConjecture_def : ListSquareColoringConjecture =
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.square.listChromaticNumber = G.square.chromaticNumber.toNat := rfl

@[simp, grind =] theorem listSquareColoringConjecture_iff : ListSquareColoringConjecture ↔
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.square.listChromaticNumber = G.square.chromaticNumber.toNat := Iff.rfl

private def isoComapEquiv {V W : Type*} (G : SimpleGraph V) (e : W ≃ V) : G.comap e ≃g G :=
  { e with map_rel_iff' := Iff.rfl }

/-- Universe-polymorphic characterization of `SimpleGraph.ListEdgeColoringConjecture`. -/
theorem listEdgeColoringConjecture_iff_finite.{u} :
    ListEdgeColoringConjecture ↔ ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      G.lineGraph.listChromaticNumber = G.lineGraph.chromaticNumber.toNat := by
  refine ⟨fun h V _ G ↦ ?_, fun h n G ↦ ?_⟩
  · let e := isoComapEquiv G (Finite.equivFin V).symm
    rw [← e.lineGraph.listChromaticNumber_eq, ← chromaticNumber_congr e.lineGraph]; exact h _ _
  · let e := isoComapEquiv G (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n)
    rw [← e.lineGraph.listChromaticNumber_eq, ← chromaticNumber_congr e.lineGraph]; exact h _ _

/-- Universe-polymorphic characterization of `SimpleGraph.ClawFreeListColoringConjecture`. -/
theorem clawFreeListColoringConjecture_iff_finite.{u} :
    ClawFreeListColoringConjecture ↔ ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      G.IsClawFree → G.listChromaticNumber = G.chromaticNumber.toNat := by
  refine ⟨fun h V _ G hcf ↦ ?_, fun h n G hcf ↦ ?_⟩
  · let e := isoComapEquiv G (Finite.equivFin V).symm
    rw [← e.listChromaticNumber_eq, ← chromaticNumber_congr e]
    exact h _ _ (e.isClawFree_iff.mpr hcf)
  · let e := isoComapEquiv G (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n)
    rw [← e.listChromaticNumber_eq, ← chromaticNumber_congr e]
    exact h _ _ (e.isClawFree_iff.mpr hcf)

/-- Universe-polymorphic characterization of `SimpleGraph.ListTotalColoringConjecture`. -/
theorem listTotalColoringConjecture_iff_finite.{u} :
    ListTotalColoringConjecture ↔ ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      G.totalGraph.listChromaticNumber = G.totalGraph.chromaticNumber.toNat := by
  refine ⟨fun h V _ G ↦ ?_, fun h n G ↦ ?_⟩
  · let e := isoComapEquiv G (Finite.equivFin V).symm
    rw [← e.totalGraph.listChromaticNumber_eq, ← chromaticNumber_congr e.totalGraph]; exact h _ _
  · let e := isoComapEquiv G (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n)
    rw [← e.totalGraph.listChromaticNumber_eq, ← chromaticNumber_congr e.totalGraph]; exact h _ _

/-- Universe-polymorphic characterization of `SimpleGraph.ListSquareColoringConjecture`. -/
theorem listSquareColoringConjecture_iff_finite.{u} :
    ListSquareColoringConjecture ↔ ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      G.square.listChromaticNumber = G.square.chromaticNumber.toNat := by
  refine ⟨fun h V _ G ↦ ?_, fun h n G ↦ ?_⟩
  · let e := isoComapEquiv G (Finite.equivFin V).symm
    rw [← e.square.listChromaticNumber_eq, ← chromaticNumber_congr e.square]; exact h _ _
  · let e := isoComapEquiv G (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n)
    rw [← e.square.listChromaticNumber_eq, ← chromaticNumber_congr e.square]; exact h _ _

/-- The List Square Coloring Conjecture implies the List Total Coloring Conjecture for simple
graphs via `G.subdivisionGraph.square = G.totalGraph`. -/
theorem ListSquareColoringConjecture.listTotalColoringConjecture
    (h : ListSquareColoringConjecture) : ListTotalColoringConjecture := fun _ G ↦ by
  simpa only [square_subdivisionGraph] using
    listSquareColoringConjecture_iff_finite.mp h _ G.subdivisionGraph

end SimpleGraph

namespace Graph

/-- **List Edge Coloring Conjecture (loopless multigraphs)**: every finite loopless multigraph `G`
satisfies `G.lineGraph.listChromaticNumber = G.lineGraph.chromaticNumber.toNat`. -/
def ListEdgeColoringConjecture : Prop :=
  ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)),
    G.Loopless → G.lineGraph.listChromaticNumber = G.lineGraph.chromaticNumber.toNat

theorem listEdgeColoringConjecture_def : ListEdgeColoringConjecture =
    ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)),
      G.Loopless → G.lineGraph.listChromaticNumber = G.lineGraph.chromaticNumber.toNat := rfl

@[simp, grind =] theorem listEdgeColoringConjecture_iff : ListEdgeColoringConjecture ↔
    ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)),
      G.Loopless → G.lineGraph.listChromaticNumber = G.lineGraph.chromaticNumber.toNat := Iff.rfl

/-- **List Total Coloring Conjecture (loopless multigraphs)** (Borodin–Kostochka–Woodall, 1997):
every finite loopless multigraph `G` satisfies
`G.totalGraph.listChromaticNumber = G.totalGraph.chromaticNumber.toNat`. -/
def ListTotalColoringConjecture : Prop :=
  ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)),
    G.Loopless → G.totalGraph.listChromaticNumber = G.totalGraph.chromaticNumber.toNat

theorem listTotalColoringConjecture_def : ListTotalColoringConjecture =
    ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)),
      G.Loopless → G.totalGraph.listChromaticNumber = G.totalGraph.chromaticNumber.toNat := rfl

@[simp, grind =] theorem listTotalColoringConjecture_iff : ListTotalColoringConjecture ↔
    ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)),
      G.Loopless → G.totalGraph.listChromaticNumber = G.totalGraph.chromaticNumber.toNat := Iff.rfl

private def reindexUnivGraph {α β α' β' : Type*} (G : Graph α β) (ev : V(G) ≃ α')
    (ee : E(G) ≃ β') : Graph α' β' where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := G.IsLink (ee.symm e).val (ev.symm x).val (ev.symm y).val
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 :=
    (G.eq_or_eq_of_isLink_of_isLink h1 h2).imp
      (fun h ↦ ev.symm.injective (Subtype.ext h)) (fun h ↦ ev.symm.injective (Subtype.ext h))
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ by
    obtain ⟨u, w, huw⟩ := G.exists_isLink_of_mem_edgeSet (ee.symm e).property
    exact ⟨ev ⟨u, huw.left_mem⟩, ev ⟨w, huw.right_mem⟩, by simpa using huw⟩,
    fun _ ↦ Set.mem_univ e⟩

private def reindexUnivGraphIso {α β α' β' : Type*} (G : Graph α β) (ev : V(G) ≃ α')
    (ee : E(G) ≃ β') : G.Iso (reindexUnivGraph G ev ee) where
  vertexEquiv := ev.trans (Equiv.Set.univ α').symm
  edgeEquiv := ee.trans (Equiv.Set.univ β').symm
  map_isLink_iff e x y := by
    change G.IsLink (ee.symm (ee e)) (ev.symm (ev x)) (ev.symm (ev y)) ↔
        G.IsLink e.val x.val y.val; simp

private lemma loopless_reindexUnivGraph {α β α' β' : Type*} {G : Graph α β} (hL : G.Loopless)
    (ev : V(G) ≃ α') (ee : E(G) ≃ β') : (reindexUnivGraph G ev ee).Loopless :=
  ⟨fun e x h ↦ hL.not_isLoopAt (ee.symm e).val (ev.symm x).val h⟩

/-- Universe-polymorphic characterization of `Graph.ListEdgeColoringConjecture`. -/
theorem listEdgeColoringConjecture_iff_finite.{u, v} :
    ListEdgeColoringConjecture ↔
      ∀ (α : Type u) (β : Type v) (G : Graph α β) [Finite V(G)] [Finite E(G)],
        G.Loopless → G.lineGraph.listChromaticNumber = G.lineGraph.chromaticNumber.toNat := by
  refine ⟨fun h α β G _ _ hL ↦ ?_, fun h n m G hL ↦ ?_⟩
  · let f := reindexUnivGraphIso G (Finite.equivFin V(G)) (Finite.equivFin E(G))
    have : Finite E(reindexUnivGraph G (Finite.equivFin V(G)) (Finite.equivFin E(G))) :=
      inferInstance
    rw [f.lineGraph.listChromaticNumber_eq, SimpleGraph.chromaticNumber_congr f.lineGraph]
    exact h _ _ _ (loopless_reindexUnivGraph hL _ _)
  · let f := reindexUnivGraphIso G Equiv.ulift.{u}.symm Equiv.ulift.{v}.symm
    have : Finite V(reindexUnivGraph G Equiv.ulift.{u}.symm Equiv.ulift.{v}.symm) := inferInstance
    have : Finite E(reindexUnivGraph G Equiv.ulift.{u}.symm Equiv.ulift.{v}.symm) := inferInstance
    rw [f.lineGraph.listChromaticNumber_eq, SimpleGraph.chromaticNumber_congr f.lineGraph]
    exact h _ _ _ (loopless_reindexUnivGraph hL _ _)

/-- Universe-polymorphic characterization of `Graph.ListTotalColoringConjecture`. -/
theorem listTotalColoringConjecture_iff_finite.{u, v} :
    ListTotalColoringConjecture ↔
      ∀ (α : Type u) (β : Type v) (G : Graph α β) [Finite V(G)] [Finite E(G)],
        G.Loopless → G.totalGraph.listChromaticNumber = G.totalGraph.chromaticNumber.toNat := by
  refine ⟨fun h α β G _ _ hL ↦ ?_, fun h n m G hL ↦ ?_⟩
  · let f := reindexUnivGraphIso G (Finite.equivFin V(G)) (Finite.equivFin E(G))
    have : Finite (V(reindexUnivGraph G (Finite.equivFin V(G)) (Finite.equivFin E(G))) ⊕
      E(reindexUnivGraph G (Finite.equivFin V(G)) (Finite.equivFin E(G)))) := inferInstance
    rw [f.totalGraph.listChromaticNumber_eq, SimpleGraph.chromaticNumber_congr f.totalGraph]
    exact h _ _ _ (loopless_reindexUnivGraph hL _ _)
  · let f := reindexUnivGraphIso G Equiv.ulift.{u}.symm Equiv.ulift.{v}.symm
    have : Finite V(reindexUnivGraph G Equiv.ulift.{u}.symm Equiv.ulift.{v}.symm) := inferInstance
    have : Finite E(reindexUnivGraph G Equiv.ulift.{u}.symm Equiv.ulift.{v}.symm) := inferInstance
    rw [f.totalGraph.listChromaticNumber_eq, SimpleGraph.chromaticNumber_congr f.totalGraph]
    exact h _ _ _ (loopless_reindexUnivGraph hL _ _)

/-- The multigraph List Edge Coloring Conjecture implies the simple-graph List Edge Coloring
Conjecture. -/
theorem ListEdgeColoringConjecture.simpleGraph (h : ListEdgeColoringConjecture) :
    SimpleGraph.ListEdgeColoringConjecture := fun _ G ↦ by
  simpa [listChromaticNumber_lineGraph_ofSimpleGraph,
    chromaticNumber_lineGraph_ofSimpleGraph] using
    listEdgeColoringConjecture_iff_finite.mp h _ _ (ofSimpleGraph G) inferInstance

/-- The multigraph List Total Coloring Conjecture implies the simple-graph List Total Coloring
Conjecture. -/
theorem ListTotalColoringConjecture.simpleGraph (h : ListTotalColoringConjecture) :
    SimpleGraph.ListTotalColoringConjecture := fun _ G ↦ by
  rw [← listChromaticNumber_totalGraph_ofSimpleGraph G,
    ← chromaticNumber_totalGraph_ofSimpleGraph G]
  exact listTotalColoringConjecture_iff_finite.mp h _ _ (ofSimpleGraph G) inferInstance

end Graph

namespace SimpleGraph

/-- The Claw-Free List Coloring Conjecture implies the multigraph List Edge Coloring Conjecture. -/
theorem ClawFreeListColoringConjecture.listEdgeColoringConjecture_graph
    (h : ClawFreeListColoringConjecture) : Graph.ListEdgeColoringConjecture := fun _ _ G _ ↦
  clawFreeListColoringConjecture_iff_finite.mp h _ G.lineGraph G.isClawFree_lineGraph

/-- The Claw-Free List Coloring Conjecture implies the simple-graph List Edge Coloring
Conjecture. -/
theorem ClawFreeListColoringConjecture.listEdgeColoringConjecture
    (h : ClawFreeListColoringConjecture) : ListEdgeColoringConjecture :=
  h.listEdgeColoringConjecture_graph.simpleGraph

/-- **Gap-three obstruction**: if `G.totalGraph.chromaticNumber.toNat + 3 ≤
G.totalGraph.listChromaticNumber` on a finite simple graph `G`, then
`G.lineGraph.chromaticNumber.toNat < G.lineGraph.listChromaticNumber`. -/
theorem chromaticNumber_lineGraph_lt_listChromaticNumber_of_gap_three {V : Type*} [Finite V]
    {G : SimpleGraph V}
    (hgap : G.totalGraph.chromaticNumber.toNat + 3 ≤ G.totalGraph.listChromaticNumber) :
    G.lineGraph.chromaticNumber.toNat < G.lineGraph.listChromaticNumber := by
  have htuza := G.listChromaticNumber_totalGraph_le_lineGraph_add_two
  have hfin : G.totalGraph.chromaticNumber ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _)
    G.totalGraph.isChoosable_listChromaticNumber.colorable.chromaticNumber_le
  have hle := ENat.toNat_le_toNat G.chromaticNumber_lineGraph_le_chromaticNumber_totalGraph hfin
  omega

/-- Any finite simple graph with `G.totalGraph.chromaticNumber.toNat + 3 ≤
G.totalGraph.listChromaticNumber` refutes both `SimpleGraph.ListEdgeColoringConjecture` and
`Graph.ListEdgeColoringConjecture`. -/
theorem not_listEdgeColoringConjecture_of_exists_gap_three {V : Type*} [Finite V]
    {G : SimpleGraph V}
    (hgap : G.totalGraph.chromaticNumber.toNat + 3 ≤ G.totalGraph.listChromaticNumber) :
    ¬ ListEdgeColoringConjecture ∧ ¬ Graph.ListEdgeColoringConjecture := by
  have hnot : ¬ ListEdgeColoringConjecture := fun h ↦
    (chromaticNumber_lineGraph_lt_listChromaticNumber_of_gap_three hgap).ne'
      (listEdgeColoringConjecture_iff_finite.mp h V G)
  exact ⟨hnot, fun hG ↦ hnot hG.simpleGraph⟩

/-- Conditional on `SimpleGraph.ListEdgeColoringConjecture`, every finite simple graph `G`
satisfies $\mathrm{ch}(T(G)) \le \chi''(G) + 2$. -/
theorem ListEdgeColoringConjecture.listChromaticNumber_totalGraph_le_add_two
    (h : ListEdgeColoringConjecture) {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.totalGraph.listChromaticNumber ≤ G.totalGraph.chromaticNumber.toNat + 2 := by
  by_contra hlt
  exact (not_listEdgeColoringConjecture_of_exists_gap_three (G := G) (by omega)).1 h

/-! ### 6. Complete Bipartite $K_{2,3}$ Four-Total-Coloring Rigidity and Sharpness -/

section K23Rigidity

private def completeBipartiteEdge {α β : Type*} (a : α) (b : β) :
    (completeBipartiteGraph α β).edgeSet := ⟨s(Sum.inl a, Sum.inr b), by simp⟩

private lemma completeBipartiteEdge_decompose {α β : Type*}
    (e : (completeBipartiteGraph α β).edgeSet) : ∃ a b, e = completeBipartiteEdge a b := by
  rcases e with ⟨e₀, he₀⟩; revert he₀; refine Sym2.ind (fun x y hxy ↦ ?_) e₀
  rcases x with a | b <;> rcases y with a' | b'
  exacts [by simp at hxy, ⟨a, b', rfl⟩, ⟨a', b, Subtype.ext Sym2.eq_swap⟩, by simp at hxy]

private lemma completeBipartiteGraph_totalGraph_edge_surj {α β C : Type*} [Fintype β] [Fintype C]
    (hβ : Fintype.card β = 3) (hC : Fintype.card C ≤ 4)
    (c : (completeBipartiteGraph α β).totalGraph.Coloring C) (a : α) {g : C}
    (hg : g ≠ c (Sum.inl (Sum.inl a))) :
    ∃ b : β, c (Sum.inr (completeBipartiteEdge a b)) = g := by
  classical
  let φ : β → C := fun b ↦ c (Sum.inr (completeBipartiteEdge a b))
  have hinj : Function.Injective φ := fun b₁ b₂ hφ ↦ by
    by_contra hne
    refine c.valid (v := Sum.inr (completeBipartiteEdge a b₁))
      (w := Sum.inr (completeBipartiteEdge a b₂)) ⟨fun he ↦ hne ?_, Sum.inl a,
      Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩ hφ
    rcases Sym2.eq_iff.mp (congrArg Subtype.val he) with ⟨-, hb⟩ | ⟨habs, -⟩
    exacts [Sum.inr.inj hb, by cases habs]
  have hsub : Finset.univ.image φ ⊆ Finset.univ.erase (c (Sum.inl (Sum.inl a))) := fun y hy ↦ by
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_erase.mpr ⟨fun hcol ↦ c.valid (v := Sum.inr (completeBipartiteEdge a b))
      (w := Sum.inl (Sum.inl a)) (Sym2.mem_mk_left _ _) hcol, Finset.mem_univ _⟩
  have hcard_im : (Finset.univ.image φ).card = 3 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hβ]
  have hcard_er : (Finset.univ.erase (c (Sum.inl (Sum.inl a)))).card ≤ 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  exact Finset.mem_image.mp (Finset.eq_of_subset_of_card_le hsub (by omega) ▸
    Finset.mem_erase.mpr ⟨hg, Finset.mem_univ g⟩) |>.imp fun _ hb ↦ hb.2

/-- **Four-total-coloring rigidity of $K_{2,3}$**: in every proper total coloring of
`completeBipartiteGraph α β` (`|α| = 2`, `|β| = 3`) using at most `4` colors, the two vertices in
the `2`-element part `α` receive the same color. -/
theorem completeBipartiteGraph_totalGraph_inl_eq_of_card_le_four {α β C : Type*}
    [Fintype α] [Fintype β] [Fintype C] (hα : Fintype.card α = 2) (hβ : Fintype.card β = 3)
    (hC : Fintype.card C ≤ 4) (c : (completeBipartiteGraph α β).totalGraph.Coloring C)
    (a₁ a₂ : α) : c (Sum.inl (Sum.inl a₁)) = c (Sum.inl (Sum.inl a₂)) := by
  classical
  by_contra hcol_ne
  have ha_ne : a₁ ≠ a₂ := fun h ↦ hcol_ne (by subst h; rfl)
  have huniv_α : ({a₁, a₂} : Finset α) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair ha_ne, hα])
  let LA : Finset C := Finset.univ.image fun a : α ↦ c (Sum.inl (Sum.inl a))
  have hLA : LA = {c (Sum.inl (Sum.inl a₁)), c (Sum.inl (Sum.inl a₂))} := by
    dsimp only [LA]; rw [← huniv_α, Finset.image_insert, Finset.image_singleton]
  let SR : Finset C := Finset.univ \ LA
  have hψ_mem : ∀ b : β, c (Sum.inl (Sum.inr b)) ∈ SR := fun b ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ by
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hmem
      exact c.valid (show (completeBipartiteGraph α β).totalGraph.Adj
        (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inr b)) by simp) ha⟩
  have hSR_card : SR.card < Fintype.card β := by
    have hadd := Finset.card_sdiff_add_card_inter Finset.univ LA
    rw [Finset.inter_eq_right.mpr (Finset.subset_univ _), Finset.card_univ, hLA,
      Finset.card_pair hcol_ne] at hadd
    dsimp only [SR]; rw [hLA, hβ]; omega
  obtain ⟨b₁, b₂, hb₁₂, hb_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun b : β ↦ (⟨c (Sum.inl (Sum.inr b)), hψ_mem b⟩ : SR)) (by simpa using hSR_card)
  have hgb : c (Sum.inl (Sum.inr b₁)) = c (Sum.inl (Sum.inr b₂)) := congrArg Subtype.val hb_eq
  let g : C := c (Sum.inl (Sum.inr b₁))
  have hg_not_LA := (Finset.mem_sdiff.mp (hψ_mem b₁)).2
  rw [hLA, Finset.mem_insert, Finset.mem_singleton, not_or] at hg_not_LA
  obtain ⟨u₁, hu₁⟩ := completeBipartiteGraph_totalGraph_edge_surj hβ hC c a₁ hg_not_LA.1
  obtain ⟨u₂, hu₂⟩ := completeBipartiteGraph_totalGraph_edge_surj hβ hC c a₂ hg_not_LA.2
  let rem : Finset β := (Finset.univ.erase b₁).erase b₂
  have hmem_rem : ∀ (a : α) (u : β), c (Sum.inr (completeBipartiteEdge a u)) = g → u ∈ rem := by
    intro a u hu
    refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ u⟩⟩
    · subst h; exact c.valid (v := Sum.inr (completeBipartiteEdge a u)) (w := Sum.inl (Sum.inr u))
        (Sym2.mem_mk_right (Sum.inl a) (Sum.inr u)) (hu.trans hgb)
    · subst h; exact c.valid (v := Sum.inr (completeBipartiteEdge a u)) (w := Sum.inl (Sum.inr u))
        (Sym2.mem_mk_right (Sum.inl a) (Sum.inr u)) hu
  have hrem_card : rem.card ≤ 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb₁₂.symm, Finset.mem_univ b₂⟩),
      Finset.card_erase_of_mem (Finset.mem_univ b₁), Finset.card_univ, hβ]
  obtain rfl : u₁ = u₂ :=
    Finset.card_le_one.mp hrem_card u₁ (hmem_rem a₁ u₁ hu₁) u₂ (hmem_rem a₂ u₂ hu₂)
  refine c.valid (v := Sum.inr (completeBipartiteEdge a₁ u₁))
    (w := Sum.inr (completeBipartiteEdge a₂ u₁)) ⟨fun he ↦ ha_ne ?_, Sum.inr u₁,
    Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩ (hu₁.trans hu₂.symm)
  rcases Sym2.eq_iff.mp (congrArg Subtype.val he) with ⟨ha, -⟩ | ⟨habs, -⟩
  exacts [Sum.inl.inj ha, by cases habs]

/-- **Uniform-`4`-list rigidity of $K_{2,3}$**: if every list `L x` on
`(completeBipartiteGraph α β).totalGraph` (`|α| = 2`, `|β| = 3`) lies in a palette `S` with
`S.card ≤ 4`, every proper `L`-list total coloring assigns equal colors to the two vertices in
`α`. -/
theorem completeBipartiteGraph_totalGraph_inl_eq_of_isListColoring {α β : Type*}
    [Fintype α] [Fintype β] (hα : Fintype.card α = 2) (hβ : Fintype.card β = 3) {S : Finset ℕ}
    (hS : S.card ≤ 4) {L : ((α ⊕ β) ⊕ (completeBipartiteGraph α β).edgeSet) → Finset ℕ}
    {c : ((α ⊕ β) ⊕ (completeBipartiteGraph α β).edgeSet) → ℕ} (hLS : ∀ x, L x ⊆ S)
    (hc : (completeBipartiteGraph α β).totalGraph.IsListColoring L c) (a₁ a₂ : α) :
    c (Sum.inl (Sum.inl a₁)) = c (Sum.inl (Sum.inl a₂)) := by
  let cS : (completeBipartiteGraph α β).totalGraph.Coloring S :=
    Coloring.mk (fun x ↦ ⟨c x, hLS x (hc.1 x)⟩) fun hadj h ↦ hc.2 hadj (congrArg Subtype.val h)
  exact congrArg Subtype.val
    (completeBipartiteGraph_totalGraph_inl_eq_of_card_le_four hα hβ (by simpa using hS) cS a₁ a₂)

private def k23EdgeCoord (e : (completeBipartiteGraph (Fin 2) (Fin 3)).edgeSet) : Fin 2 × Fin 3 :=
  (if (Sum.inl 0 : Fin 2 ⊕ Fin 3) ∈ (e : Sym2 (Fin 2 ⊕ Fin 3)) then 0 else 1,
   if (Sum.inr 0 : Fin 2 ⊕ Fin 3) ∈ (e : Sym2 (Fin 2 ⊕ Fin 3)) then 0
   else if (Sum.inr 1 : Fin 2 ⊕ Fin 3) ∈ (e : Sym2 (Fin 2 ⊕ Fin 3)) then 1 else 2)

private lemma k23EdgeCoord_completeBipartiteEdge (a : Fin 2) (b : Fin 3) :
    k23EdgeCoord (completeBipartiteEdge a b) = (a, b) := by fin_cases a <;> fin_cases b <;> decide

private def mkK23TotalColoring {C : Type*} (cL : Fin 2 → C) (cR : Fin 3 → C)
    (cE : Fin 2 × Fin 3 → C)
    (hLR : ∀ a b, cL a ≠ cR b) (hLE : ∀ a b, cL a ≠ cE (a, b)) (hRE : ∀ a b, cR b ≠ cE (a, b))
    (hEE₁ : ∀ a b₁ b₂, b₁ ≠ b₂ → cE (a, b₁) ≠ cE (a, b₂))
    (hEE₂ : ∀ a₁ a₂ b, a₁ ≠ a₂ → cE (a₁, b) ≠ cE (a₂, b)) :
    (completeBipartiteGraph (Fin 2) (Fin 3)).totalGraph.Coloring C := by
  have hve : ∀ (u : Fin 2 ⊕ Fin 3) (e : (completeBipartiteGraph (Fin 2) (Fin 3)).edgeSet),
      u ∈ (e : Sym2 (Fin 2 ⊕ Fin 3)) → Sum.elim cL cR u ≠ cE (k23EdgeCoord e) := fun u e hu ↦ by
    obtain ⟨a, b, rfl⟩ := completeBipartiteEdge_decompose e
    rw [k23EdgeCoord_completeBipartiteEdge]
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    exacts [hLE a b, hRE a b]
  refine Coloring.mk (Sum.elim (Sum.elim cL cR) (cE ∘ k23EdgeCoord)) ?_
  rintro ((a₁ | b₁) | e₁) ((a₂ | b₂) | e₂) hadj
  · simp at hadj
  · exact hLR a₁ b₂
  · exact hve (Sum.inl a₁) e₂ hadj
  · exact (hLR a₂ b₁).symm
  · simp at hadj
  · exact hve (Sum.inr b₁) e₂ hadj
  · exact (hve (Sum.inl a₂) e₁ hadj).symm
  · exact (hve (Sum.inr b₂) e₁ hadj).symm
  · obtain ⟨a₁, b₁, rfl⟩ := completeBipartiteEdge_decompose e₁
    obtain ⟨a₂, b₂, rfl⟩ := completeBipartiteEdge_decompose e₂
    dsimp only [Sum.elim_inr, Function.comp_apply]
    rw [k23EdgeCoord_completeBipartiteEdge, k23EdgeCoord_completeBipartiteEdge]
    obtain ⟨hne, (a | b), hz₁, hz₂⟩ := hadj
    · obtain rfl : a = a₁ := (Sym2.mem_iff.mp hz₁).elim Sum.inl.inj (by intro h; cases h)
      obtain rfl : a = a₂ := (Sym2.mem_iff.mp hz₂).elim Sum.inl.inj (by intro h; cases h)
      exact hEE₁ a b₁ b₂ fun hb ↦ hne (hb ▸ rfl)
    · obtain rfl : b = b₁ := (Sym2.mem_iff.mp hz₁).elim (by intro h; cases h) Sum.inr.inj
      obtain rfl : b = b₂ := (Sym2.mem_iff.mp hz₂).elim (by intro h; cases h) Sum.inr.inj
      exact hEE₂ a₁ a₂ b fun ha ↦ hne (ha ▸ rfl)

private def k23EdgeCol4 (p : Fin 2 × Fin 3) : Fin 4 := ⟨(p.1.val + p.2.val + 1) % 3 + 1, by omega⟩

/-- The total chromatic number of $K_{2,3}$ (`completeBipartiteGraph (Fin 2) (Fin 3)`) is `4`. -/
theorem chromaticNumber_totalGraph_completeBipartiteGraph_fin2_fin3 :
    (completeBipartiteGraph (Fin 2) (Fin 3)).totalGraph.chromaticNumber = 4 := by
  classical
  let G := completeBipartiteGraph (Fin 2) (Fin 3)
  have hcol : G.totalGraph.Colorable 4 := ⟨mkK23TotalColoring (fun _ ↦ 0)
    (fun b ↦ ⟨b.val + 1, by omega⟩) k23EdgeCol4
    (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  apply le_antisymm hcol.chromaticNumber_le
  have hdeg : G.degree (Sum.inl 0) = 3 := by
    rw [← card_neighborFinset_eq_degree]
    have : G.neighborFinset (Sum.inl 0) = Finset.univ.image Sum.inr := by
      ext (a | b) <;> simp [G, mem_neighborFinset]
    rw [this, Finset.card_image_of_injective _ Sum.inr_injective]; simp
  have hle := G.degree_add_one_le_chromaticNumber_totalGraph (Sum.inl 0)
  rw [hdeg] at hle; exact hle

private def k23EdgeCol5 (p : Fin 2 × Fin 3) : Fin 5 :=
  if p.1 = 0 then ⟨p.2.val + 2, by omega⟩ else if p.2 = 0 then 3 else if p.2 = 1 then 2 else 0

/-- Sharpness of `hC : Fintype.card C ≤ 4` on $K_{2,3}$: with `5` colors (`Fin 5`), the total graph
of `completeBipartiteGraph (Fin 2) (Fin 3)` admits a proper coloring in which the two left vertices
receive distinct colors. -/
theorem exists_coloring_five_completeBipartiteGraph_totalGraph_inl_ne :
    ∃ c : (completeBipartiteGraph (Fin 2) (Fin 3)).totalGraph.Coloring (Fin 5),
      c (Sum.inl (Sum.inl 0)) ≠ c (Sum.inl (Sum.inl 1)) :=
  ⟨mkK23TotalColoring (fun a ↦ if a = 0 then 0 else 4) (fun _ ↦ 1) k23EdgeCol5
    (by decide) (by decide) (by decide) (by decide) (by decide), by decide⟩

end K23Rigidity

/-! ### 7. Five-Total-Choosability of Connected Cubic Graphs from Induced Cycles -/

section CubicInducedCycle

private lemma exists_mem_sym2 {V : Type*} (s : Sym2 V) : ∃ x, x ∈ s :=
  Sym2.ind (fun x y ↦ ⟨x, Sym2.mem_mk_left x y⟩) s

private lemma extend_partial_listColoring {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] [DecidableEq W] {L : W → Finset ℕ} (hL : ∀ z, 5 ≤ (L z).card)
    {S : Finset W} {c : W → ℕ} (hc : IsPartialListColoring H S L c) (z y₁ y₂ : W)
    (hdeg : H.degree z ≤ 6) (hzS : z ∉ S) (hy_ne : y₁ ≠ y₂) (hadj₁ : H.Adj z y₁)
    (hadj₂ : H.Adj z y₂) (hy₁S : y₁ ∉ S) (hy₂S : y₂ ∉ S) :
    ∃ c' : W → ℕ, IsPartialListColoring H (insert z S) L c' := by
  have hsub : S.filter (H.Adj z) ⊆ ((H.neighborFinset z).erase y₁).erase y₂ := fun w hw ↦
    let ⟨hwS, hwA⟩ := Finset.mem_filter.mp hw
    Finset.mem_erase.mpr ⟨fun h ↦ hy₂S (h ▸ hwS),
      Finset.mem_erase.mpr ⟨fun h ↦ hy₁S (h ▸ hwS), (H.mem_neighborFinset z w).mpr hwA⟩⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy_ne.symm,
      (H.mem_neighborFinset z y₂).mpr hadj₂⟩),
    Finset.card_erase_of_mem ((H.mem_neighborFinset z y₁).mpr hadj₁),
    H.card_neighborFinset_eq_degree z] at hle
  have := hL z; exact hc.insert_of_card_lt hzS (by omega)

private lemma extend_partial_listColoring_finset {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] [DecidableEq W] {L : W → Finset ℕ} (hL : ∀ z, 5 ≤ (L z).card)
    (hdeg : ∀ z, H.degree z ≤ 6) {S E : Finset W} {c : W → ℕ} (hc : IsPartialListColoring H S L c)
    (hdisj : Disjoint S E)
    (huncol : ∀ z ∈ E, ∃ y₁ y₂, y₁ ≠ y₂ ∧ H.Adj z y₁ ∧ H.Adj z y₂ ∧
      y₁ ∉ S ∪ E ∧ y₂ ∉ S ∪ E) :
    ∃ c' : W → ℕ, IsPartialListColoring H (S ∪ E) L c' := by
  suffices ∀ B ⊆ E, ∃ c₁ : W → ℕ, IsPartialListColoring H (S ∪ B) L c₁ from
    this E (Finset.Subset.refl E)
  intro B hBE; induction B using Finset.induction_on with
  | empty => simpa using ⟨c, hc⟩
  | @insert z B hzB ih =>
    obtain ⟨c₀, hc₀⟩ := ih (Finset.Subset.trans (Finset.subset_insert z B) hBE)
    have hzE : z ∈ E := hBE (Finset.mem_insert_self z B)
    obtain ⟨y₁, y₂, hne, ha₁, ha₂, hy₁, hy₂⟩ := huncol z hzE
    have hsub : S ∪ B ⊆ S ∪ E :=
      Finset.union_subset_union_right (Finset.Subset.trans (Finset.subset_insert z B) hBE)
    obtain ⟨c₁, hc₁⟩ := extend_partial_listColoring hL hc₀ z y₁ y₂ (hdeg z)
      (by simp [Finset.disjoint_right.mp hdisj hzE, hzB]) hne ha₁ ha₂
      (fun h ↦ hy₁ (hsub h)) (fun h ↦ hy₂ (hsub h))
    exact ⟨c₁, by simpa [Finset.insert_union] using hc₁⟩

private lemma exists_adj_mem_notMem_of_walk {V : Type*} {G : SimpleGraph V}
    {R : Finset V} {u w : V} (p : G.Walk u w) (hu : u ∈ R) (hw : w ∉ R) :
    ∃ u₀ ∈ R, ∃ v ∉ R, G.Adj u₀ v := by
  classical
  induction p with
  | nil => exact (hw hu).elim
  | @cons a b _ hab _ ih => by_cases hb : b ∈ R; exacts [ih hb hw, ⟨a, hu, b, hb, hab⟩]

private noncomputable def totalSubFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    (A : Finset V) : Finset (V ⊕ G.edgeSet) := by
  classical
  exact A.image Sum.inl ∪
    (Finset.univ.filter fun e : G.edgeSet ↦ ∀ u ∈ (e : Sym2 V), u ∈ A).image Sum.inr

private lemma mem_totalSubFinset_inl {V : Type*} [Fintype V] {G : SimpleGraph V}
    {A : Finset V} {v : V} : Sum.inl v ∈ totalSubFinset G A ↔ v ∈ A := by
  classical simp [totalSubFinset]

private lemma mem_totalSubFinset_inr {V : Type*} [Fintype V] {G : SimpleGraph V}
    {A : Finset V} {e : G.edgeSet} :
    Sum.inr e ∈ totalSubFinset G A ↔ ∀ u ∈ (e : Sym2 V), u ∈ A := by
  classical simp [totalSubFinset]

private lemma extend_totalSubFinset_insert {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.totalGraph.Adj]
    (hdeg6 : G.totalGraph.IsRegularOfDegree 6) {L : V ⊕ G.edgeSet → Finset ℕ}
    (hL : ∀ z, 5 ≤ (L z).card) {A : Finset V} {v u₀ : V} (hvA : v ∉ A) (hu₀A : u₀ ∉ A)
    (hvu₀ : G.Adj v u₀) {c : V ⊕ G.edgeSet → ℕ}
    (hc : IsPartialListColoring G.totalGraph (totalSubFinset G A) L c) :
    ∃ c' : V ⊕ G.edgeSet → ℕ,
      IsPartialListColoring G.totalGraph (totalSubFinset G (insert v A)) L c' := by
  classical
  let e₀ : G.edgeSet := ⟨s(v, u₀), hvu₀⟩
  let Ev : Finset (V ⊕ G.edgeSet) := (Finset.univ.filter fun e : G.edgeSet ↦
    v ∈ (e : Sym2 V) ∧ ∀ u ∈ (e : Sym2 V), u ∈ insert v A).image Sum.inr
  have he₀_not : Sum.inr e₀ ∉ totalSubFinset G A ∪ Ev := by
    rw [Finset.mem_union, mem_totalSubFinset_inr, not_or]
    refine ⟨fun h ↦ hu₀A (h u₀ (Sym2.mem_mk_right v u₀)), fun h ↦ ?_⟩
    obtain ⟨f, hfF, hf_eq⟩ := Finset.mem_image.mp h; cases Sum.inr.inj hf_eq
    rcases Finset.mem_insert.mp ((Finset.mem_filter.mp hfF).2.2 u₀ (Sym2.mem_mk_right v u₀)) with
      rfl | hu₀_in
    exacts [hvu₀.ne rfl, hu₀A hu₀_in]
  have hinl_not : ∀ x ∉ A, Sum.inl x ∉ totalSubFinset G A ∪ Ev := fun x hx h ↦
    (Finset.mem_union.mp h).elim (fun h1 ↦ hx (mem_totalSubFinset_inl.mp h1))
      fun h2 ↦ by obtain ⟨_, -, h'⟩ := Finset.mem_image.mp h2; cases h'
  have hdisj : Disjoint (totalSubFinset G A) Ev := Finset.disjoint_right.mpr fun z hz hA ↦ by
    obtain ⟨e, heF, rfl⟩ := Finset.mem_image.mp hz
    exact hvA (mem_totalSubFinset_inr.mp hA v (Finset.mem_filter.mp heF).2.1)
  obtain ⟨c₁, hc₁⟩ := extend_partial_listColoring_finset hL (fun z ↦ (hdeg6 z).le) hc hdisj
    fun z hz ↦ by
      obtain ⟨e, heF, rfl⟩ := Finset.mem_image.mp hz
      have hve := (Finset.mem_filter.mp heF).2.1
      exact ⟨Sum.inl v, Sum.inr e₀, by simp, hve,
        ⟨fun h ↦ he₀_not (Finset.mem_union_right _ (h ▸ hz)), v, hve, Sym2.mem_mk_left v u₀⟩,
        hinl_not v hvA, he₀_not⟩
  obtain ⟨c₂, hc₂⟩ := extend_partial_listColoring hL hc₁ (Sum.inl v) (Sum.inl u₀) (Sum.inr e₀)
    (hdeg6 (Sum.inl v)).le (hinl_not v hvA) (by simp) hvu₀ (Sym2.mem_mk_left v u₀)
    (hinl_not u₀ hu₀A) he₀_not
  have hset_eq : insert (Sum.inl v) (totalSubFinset G A ∪ Ev) = totalSubFinset G (insert v A) := by
    ext (w | e); · simp [mem_totalSubFinset_inl, Ev]
    simp only [Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_union, mem_totalSubFinset_inr,
      Ev, Finset.mem_image, Sum.inr.injEq, exists_eq_right, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨fun h ↦ h.elim (fun hA u hu ↦ Or.inr (hA u hu)) And.right, fun h ↦ ?_⟩
    by_cases hve : v ∈ (e : Sym2 V)
    exacts [Or.inr ⟨hve, h⟩, Or.inl fun u hu ↦ (h u hu).resolve_left fun huv ↦ hve (huv ▸ hu)]
  exact ⟨c₂, hset_eq ▸ hc₂⟩

private lemma exists_complement_partialListColoring_inducedCycle {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj] {n : ℕ} (hconn : G.Connected)
    (hdeg6 : G.totalGraph.IsRegularOfDegree 6) (φ : cycleGraph (n + 3) ↪g G)
    {L : V ⊕ G.edgeSet → Finset ℕ} (hL : ∀ z, 5 ≤ (L z).card) :
    ∃ cExt : V ⊕ G.edgeSet → ℕ,
      IsPartialListColoring G.totalGraph (Finset.univ.image φ.totalGraph)ᶜ L cExt := by
  let C : Finset V := Finset.univ.image φ
  let TC : Finset (V ⊕ G.edgeSet) := Finset.univ.image φ.totalGraph
  have hTC_inl : ∀ v : V, Sum.inl v ∈ TC ↔ v ∈ C := fun v ↦ by
    simp only [TC, C, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, fun ⟨i, hi⟩ ↦ ⟨Sum.inl i, congrArg Sum.inl hi⟩⟩
    rintro ⟨(i | _), h⟩; exacts [⟨i, Sum.inl.inj h⟩, by cases h]
  have hTC_inr : ∀ e : G.edgeSet, Sum.inr e ∈ TC ↔ ∀ u ∈ (e : Sym2 V), u ∈ C := fun e ↦ by
    simp only [TC, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, fun hall ↦ ?_⟩
    · rintro ⟨(_ | e₀), h⟩; · cases h
      intro u hu
      obtain ⟨j, -, rfl⟩ := Sym2.mem_map.mp ((congrArg Subtype.val (Sum.inr.inj h)).symm ▸ hu)
      exact Finset.mem_image_of_mem φ (Finset.mem_univ j)
    · rcases e with ⟨e₀, he₀⟩; revert he₀ hall; refine Sym2.ind (fun x y hxy hall ↦ ?_) e₀
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hall x (Sym2.mem_mk_left x y))
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hall y (Sym2.mem_mk_right _ y))
      exact ⟨Sum.inr ⟨s(i, j), φ.map_rel_iff.mp hxy⟩, by simp [Embedding.totalGraph]⟩
  have hSub_compl : totalSubFinset G Cᶜ ⊆ TCᶜ := fun x hx ↦ by
    rcases x with w | g
    · exact Finset.mem_compl.mpr ((hTC_inl w).not.mpr
        (Finset.mem_compl.mp (mem_totalSubFinset_inl.mp hx)))
    · obtain ⟨a, ha⟩ := exists_mem_sym2 g.val
      exact Finset.mem_compl.mpr ((hTC_inr g).not.mpr fun hall ↦
        (Finset.mem_compl.mp (mem_totalSubFinset_inr.mp hx a ha)) (hall a ha))
  have hStageA : ∀ (k : ℕ) (R : Finset V), C ⊆ R → (Finset.univ \ R).card = k →
      ∃ c : V ⊕ G.edgeSet → ℕ, IsPartialListColoring G.totalGraph (totalSubFinset G Rᶜ) L c := by
    intro k; induction k with
    | zero =>
      intro R _ hk
      have hRc : Rᶜ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
        have hmem : v ∈ Finset.univ \ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v,
          Finset.mem_compl.mp hv⟩
        rw [Finset.card_eq_zero.mp hk] at hmem; exact Finset.notMem_empty v hmem
      have hemp : totalSubFinset G Rᶜ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
        rw [hRc] at hz; rcases z with v | g
        · exact Finset.notMem_empty v (mem_totalSubFinset_inl.mp hz)
        · obtain ⟨a, ha⟩ := exists_mem_sym2 g.val
          exact Finset.notMem_empty a (mem_totalSubFinset_inr.mp hz a ha)
      exact ⟨fun _ ↦ 0, by simp [IsPartialListColoring, hemp]⟩
    | succ k ih =>
      intro R hCR hk
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ R).card)
      obtain ⟨u₀, hu₀R, v, hvR, hu₀v⟩ := exists_adj_mem_notMem_of_walk
        (hconn.preconnected (φ 0) w).some (hCR (Finset.mem_image_of_mem φ (Finset.mem_univ 0)))
        (Finset.mem_sdiff.mp hw).2
      let R' : Finset V := insert v R
      have hsdiff : Finset.univ \ R' = (Finset.univ \ R).erase v := by ext x; simp [R']
      have hk' : (Finset.univ \ R').card = k := by
        rw [hsdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvR⟩), hk]
        omega
      obtain ⟨c₀, hc₀⟩ := ih R' (Finset.Subset.trans hCR (Finset.subset_insert v R)) hk'
      have hins_eq : insert v R'ᶜ = Rᶜ := by ext x; by_cases hxv : x = v <;> simp [R', hxv, hvR]
      obtain ⟨c₁, hc₁⟩ := extend_totalSubFinset_insert hdeg6 hL (by simp [R'])
        (by simp [R', hu₀R]) hu₀v.symm hc₀
      exact ⟨c₁, hins_eq ▸ hc₁⟩
  obtain ⟨cA, hcA⟩ := hStageA (Finset.univ \ C).card C (Finset.Subset.refl C) rfl
  let Ebd : Finset (V ⊕ G.edgeSet) := TCᶜ \ totalSubFinset G Cᶜ
  have hunion : totalSubFinset G Cᶜ ∪ Ebd = TCᶜ := Finset.union_sdiff_of_subset hSub_compl
  have huncol : ∀ z ∈ Ebd, ∃ y₁ y₂, y₁ ≠ y₂ ∧ G.totalGraph.Adj z y₁ ∧
      G.totalGraph.Adj z y₂ ∧ y₁ ∉ totalSubFinset G Cᶜ ∪ Ebd ∧
      y₂ ∉ totalSubFinset G Cᶜ ∪ Ebd := fun z hz ↦ by
    obtain ⟨hzTC, hzSub⟩ := Finset.mem_sdiff.mp hz
    rw [Finset.mem_compl] at hzTC
    rcases z with v | e
    · exact (hzSub (mem_totalSubFinset_inl.mpr
        (Finset.mem_compl.mpr ((hTC_inl v).not.mp hzTC)))).elim
    · have hexC : ∃ u ∈ (e : Sym2 V), u ∈ C := by
        by_contra hnone; push Not at hnone
        exact hzSub (mem_totalSubFinset_inr.mpr fun u hu ↦ Finset.mem_compl.mpr (hnone u hu))
      obtain ⟨u, hue, huC⟩ := hexC
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp huC
      let f : G.edgeSet := ⟨s(φ i, φ (i + 1)),
        φ.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one (by omega) i)⟩
      have hfTC : Sum.inr f ∈ TC := (hTC_inr f).mpr fun x hx ↦ by
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
          exact Finset.mem_image_of_mem φ (Finset.mem_univ _)
      exact ⟨Sum.inl (φ i), Sum.inr f, by simp, hue,
        ⟨fun hef ↦ hzTC (hef ▸ hfTC), φ i, hue, Sym2.mem_mk_left _ _⟩,
        fun h ↦ (Finset.mem_compl.mp (hunion ▸ h)) ((hTC_inl (φ i)).mpr huC),
        fun h ↦ (Finset.mem_compl.mp (hunion ▸ h)) hfTC⟩
  obtain ⟨cExt, hcExt⟩ := extend_partial_listColoring_finset hL (fun z ↦ (hdeg6 z).le) hcA
    Finset.disjoint_sdiff huncol
  exact ⟨cExt, hunion ▸ hcExt⟩

/-- **Induced-cycle reduction for connected cubic graphs**: if `G` is a finite connected `3`-regular
simple graph containing an induced cycle `φ : cycleGraph m ↪g G` (`3 ≤ m`) whose total graph
`(cycleGraph m).totalGraph` is `3`-choosable, then `G.totalGraph` is `5`-choosable. -/
theorem isChoosable_five_totalGraph_of_inducedCycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (hm : 3 ≤ m) (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (φ : cycleGraph m ↪g G) (hC : (cycleGraph m).totalGraph.IsChoosable 3) :
    G.totalGraph.IsChoosable 5 := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  have hdeg6 : G.totalGraph.IsRegularOfDegree 6 := by
    simpa using hreg.totalGraph (by decide : 1 ≤ 3)
  have hdegC4 : (cycleGraph (n + 3)).totalGraph.IsRegularOfDegree 4 := by
    simpa using (show (cycleGraph (n + 3)).IsRegularOfDegree 2 from fun _ ↦
      cycleGraph_degree_three_le).totalGraph (by decide : 1 ≤ 2)
  intro L hL
  let TC : Finset (V ⊕ G.edgeSet) := Finset.univ.image φ.totalGraph
  obtain ⟨cExt, hcExt⟩ := exists_complement_partialListColoring_inducedCycle hconn hdeg6 φ hL
  let LC : Fin (n + 3) ⊕ (cycleGraph (n + 3)).edgeSet → Finset ℕ := fun q ↦
    L (φ.totalGraph q) \ ((G.totalGraph.neighborFinset (φ.totalGraph q) ∩ TCᶜ).image cExt)
  have hLC_card : ∀ q, 3 ≤ (LC q).card := fun q ↦ by
    have h4 : 4 ≤ (G.totalGraph.neighborFinset (φ.totalGraph q) ∩ TC).card := by
      have hsub : ((cycleGraph (n + 3)).totalGraph.neighborFinset q).image φ.totalGraph ⊆
          G.totalGraph.neighborFinset (φ.totalGraph q) ∩ TC := fun w hw ↦ by
        obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_inter.mpr ⟨(G.totalGraph.mem_neighborFinset _ _).mpr
          (φ.totalGraph.map_adj_iff.mpr ((mem_neighborFinset _ _ _).mp hq')),
          Finset.mem_image_of_mem φ.totalGraph (Finset.mem_univ q')⟩
      calc 4 = (((cycleGraph (n + 3)).totalGraph.neighborFinset q).image φ.totalGraph).card := by
            rw [Finset.card_image_of_injective _ φ.totalGraph.injective,
              card_neighborFinset_eq_degree, hdegC4 q]
        _ ≤ (G.totalGraph.neighborFinset (φ.totalGraph q) ∩ TC).card := Finset.card_le_card hsub
    have hsd := Finset.card_sdiff_add_card_inter (G.totalGraph.neighborFinset (φ.totalGraph q)) TC
    rw [Finset.sdiff_eq_inter_compl, card_neighborFinset_eq_degree, hdeg6 (φ.totalGraph q)] at hsd
    have h2 : ((G.totalGraph.neighborFinset (φ.totalGraph q) ∩ TCᶜ).image cExt).card ≤ 2 :=
      Finset.card_image_le.trans (by omega)
    have hadd := Finset.card_sdiff_add_card_inter (L (φ.totalGraph q))
      ((G.totalGraph.neighborFinset (φ.totalGraph q) ∩ TCᶜ).image cExt)
    have hinter : (L (φ.totalGraph q) ∩
        (G.totalGraph.neighborFinset (φ.totalGraph q) ∩ TCᶜ).image cExt).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans h2
    have := hL (φ.totalGraph q); dsimp only [LC]; omega
  obtain ⟨cC, hcCL, hcCA⟩ := hC LC hLC_card
  let invTC : ∀ z ∈ TC, Fin (n + 3) ⊕ (cycleGraph (n + 3)).edgeSet :=
    fun z hz ↦ (Finset.mem_image.mp hz).choose
  have hinvTC_spec : ∀ z (hz : z ∈ TC), φ.totalGraph (invTC z hz) = z :=
    fun z hz ↦ (Finset.mem_image.mp hz).choose_spec.2
  refine ⟨fun z ↦ if hz : z ∈ TC then cC (invTC z hz) else cExt z, fun z ↦ ?_, fun x y hxy ↦ ?_⟩
  · by_cases hz : z ∈ TC
    · simp only [hz, ↓reduceDIte]
      have hmem := (Finset.mem_sdiff.mp (hcCL (invTC z hz))).1
      rwa [hinvTC_spec z hz] at hmem
    · simp only [hz, ↓reduceDIte]; exact hcExt.1 z (Finset.mem_compl.mpr hz)
  · by_cases hx : x ∈ TC <;> by_cases hy : y ∈ TC
    · simp only [hx, hy, ↓reduceDIte]
      refine hcCA (φ.totalGraph.map_rel_iff.mp ?_)
      rwa [hinvTC_spec x hx, hinvTC_spec y hy]
    · simp only [hx, hy, ↓reduceDIte]; intro heq
      have hnot := (Finset.mem_sdiff.mp (hcCL (invTC x hx))).2
      rw [hinvTC_spec x hx] at hnot
      exact hnot (Finset.mem_image.mpr ⟨y, Finset.mem_inter.mpr
        ⟨(G.totalGraph.mem_neighborFinset x y).mpr hxy, Finset.mem_compl.mpr hy⟩, heq.symm⟩)
    · simp only [hx, hy, ↓reduceDIte]; intro heq
      have hnot := (Finset.mem_sdiff.mp (hcCL (invTC y hy))).2
      rw [hinvTC_spec y hy] at hnot
      exact hnot (Finset.mem_image.mpr ⟨x, Finset.mem_inter.mpr
        ⟨(G.totalGraph.mem_neighborFinset y x).mpr hxy.symm, Finset.mem_compl.mpr hx⟩, heq⟩)
    · simp only [hx, hy, ↓reduceDIte]
      exact hcExt.2 x (Finset.mem_compl.mpr hx) y (Finset.mem_compl.mpr hy) hxy

end CubicInducedCycle

end SimpleGraph
