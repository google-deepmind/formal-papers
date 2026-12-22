module

public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import PaperLib.Combinatorics.SimpleGraph.SpanningExpansions.ForestPolynomial

/-!
# Broken Circuits, Broken-Circuit-Free Forests, and Whitney's Theorem

This module formalizes broken circuits, broken-circuit-free (BCF) forests, and `bcfPolynomial` on
`SimpleGraph V` with respect to an explicit edge linear order `ord : LinearOrder (Sym2 V)`,
proving the BCF characterizations, induced-subgraph and extremal-edge properties, Whitney's
broken-circuit theorem, the smallest-edge contraction sum identity on `G.contractEdge e₀`, and
concrete witnesses on `completeGraph (Fin 3)` and `cycleGraph 4`.

## Main declarations

* `SimpleGraph.comapEdgeLinearOrder`, `SimpleGraph.IsBrokenCircuit`,
  `SimpleGraph.IsBrokenCircuitFree`, `SimpleGraph.bcfPolynomial`.
* `SimpleGraph.isBrokenCircuitFree_iff_forall_not_isBrokenCircuit`,
  `SimpleGraph.isBrokenCircuitFree_iff_isAcyclic_and_path`,
  `SimpleGraph.IsBrokenCircuitFree.induce`,
  `SimpleGraph.isBrokenCircuitFree_iff_deleteEdges_of_max`,
  `SimpleGraph.isBrokenCircuitFree_insert_iff_of_max`,
  `SimpleGraph.isBrokenCircuitFree_iff_deleteEdges_of_min`.
* `SimpleGraph.chromaticPolynomial_eq_finsum_isBrokenCircuitFree`,
  `SimpleGraph.bcfPolynomial_eq_forestPolynomial`,
  `SimpleGraph.forestPolynomial_contractEdge_eq_finsum_isBrokenCircuitFree_mem`.

## References

* Ferenc Bencs, Guus Regts, *Improved bounds on the zeros of the chromatic polynomial of graphs
  and claw-free graphs*, arXiv:2505.04366 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section Definitions
private lemma ord_lt_irrefl {α : Type*} (ord : LinearOrder α) (a : α) : ¬ ord.lt a a :=
  @lt_irrefl α ord.toPreorder a

private lemma ord_le_antisymm {α : Type*} (ord : LinearOrder α) {a b : α}
    (h₁ : ord.le a b) (h₂ : ord.le b a) : a = b := @le_antisymm α ord.toPartialOrder a b h₁ h₂

private lemma ord_lt_of_le_of_ne {α : Type*} (ord : LinearOrder α) {a b : α}
    (h₁ : ord.le a b) (h₂ : a ≠ b) : ord.lt a b := @lt_of_le_of_ne α ord.toPartialOrder a b h₁ h₂

private lemma ord_lt_of_le_of_lt {α : Type*} (ord : LinearOrder α) {a b c : α}
    (h₁ : ord.le a b) (h₂ : ord.lt b c) : ord.lt a c := @lt_of_le_of_lt α ord.toPreorder a b c h₁ h₂

private lemma ord_not_lt_of_ge {α : Type*} (ord : LinearOrder α) {a b : α}
    (h : ord.le b a) : ¬ ord.lt a b := @not_lt_of_ge α ord.toPreorder b a h

/-- Pull back an explicit `LinearOrder` on `Sym2 V` along a vertex embedding `f : W ↪ V`. -/
@[instance_reducible] def comapEdgeLinearOrder {V W : Type*} (ord : LinearOrder (Sym2 V))
    (f : W ↪ V) : LinearOrder (Sym2 W) :=
  @LinearOrder.lift' (Sym2 W) (Sym2 V) ord (Sym2.map f) (Sym2.map.injective f.injective)

/-- Definitional expansion of `SimpleGraph.comapEdgeLinearOrder`. -/
theorem comapEdgeLinearOrder_def {V W : Type*} (ord : LinearOrder (Sym2 V)) (f : W ↪ V) :
    comapEdgeLinearOrder ord f =
      @LinearOrder.lift' (Sym2 W) (Sym2 V) ord (Sym2.map f) (Sym2.map.injective f.injective) := rfl

/-- Characterization of `(comapEdgeLinearOrder ord f).le`. -/
theorem comapEdgeLinearOrder_le_iff {V W : Type*} (ord : LinearOrder (Sym2 V)) (f : W ↪ V)
    (e₁ e₂ : Sym2 W) :
    (comapEdgeLinearOrder ord f).le e₁ e₂ ↔ ord.le (Sym2.map f e₁) (Sym2.map f e₂) := Iff.rfl

/-- Characterization of `(comapEdgeLinearOrder ord f).lt`. -/
theorem comapEdgeLinearOrder_lt_iff {V W : Type*} (ord : LinearOrder (Sym2 V)) (f : W ↪ V)
    (e₁ e₂ : Sym2 W) :
    (comapEdgeLinearOrder ord f).lt e₁ e₂ ↔ ord.lt (Sym2.map f e₁) (Sym2.map f e₂) := Iff.rfl

/-- `le` on `comapEdgeLinearOrder` for `Function.Embedding.subtype (· ∈ S)` on pairs. -/
theorem comapEdgeLinearOrder_subtype_mk_le_iff {V : Type*} (ord : LinearOrder (Sym2 V))
    {S : Set V} (a b c d : S) :
    (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ S))).le s(a, b) s(c, d) ↔
      ord.le s(a.val, b.val) s(c.val, d.val) := Iff.rfl

/-- `lt` on `comapEdgeLinearOrder` for `Function.Embedding.subtype (· ∈ S)` on pairs. -/
theorem comapEdgeLinearOrder_subtype_mk_lt_iff {V : Type*} (ord : LinearOrder (Sym2 V))
    {S : Set V} (a b c d : S) :
    (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ S))).lt s(a, b) s(c, d) ↔
      ord.lt s(a.val, b.val) s(c.val, d.val) := Iff.rfl

variable {V : Type*}

/-- A subset `B : Set (Sym2 V)` is a *broken circuit* of `(G, ord)` if `B = C \ {e}` for some
unoriented simple cycle `C` of `G` whose `ord`-greatest edge is `e`. -/
def IsBrokenCircuit (G : SimpleGraph V) (ord : LinearOrder (Sym2 V)) (B : Set (Sym2 V)) : Prop :=
  ∃ (γ : G.SimpleCycle) (e : Sym2 V),
    e ∈ γ.edges ∧ (∀ f ∈ γ.edges, ord.le f e) ∧ B = (γ.edges : Set (Sym2 V)) \ {e}

/-- Definitional expansion of `SimpleGraph.IsBrokenCircuit`. -/
theorem isBrokenCircuit_def (G : SimpleGraph V) (ord : LinearOrder (Sym2 V)) (B : Set (Sym2 V)) :
    G.IsBrokenCircuit ord B = ∃ (γ : G.SimpleCycle) (e : Sym2 V),
      e ∈ γ.edges ∧ (∀ f ∈ γ.edges, ord.le f e) ∧ B = (γ.edges : Set (Sym2 V)) \ {e} := rfl

/-- Characterization of `SimpleGraph.IsBrokenCircuit`. -/
@[grind =] theorem isBrokenCircuit_iff (G : SimpleGraph V) (ord : LinearOrder (Sym2 V))
    (B : Set (Sym2 V)) : G.IsBrokenCircuit ord B ↔ ∃ (γ : G.SimpleCycle) (e : Sym2 V),
      e ∈ γ.edges ∧ (∀ f ∈ γ.edges, ord.le f e) ∧ B = (γ.edges : Set (Sym2 V)) \ {e} := Iff.rfl

/-- A subset `F : Set (Sym2 V)` is a *broken-circuit-free (BCF) forest* of `(G, ord)` if
`F ⊆ G.edgeSet`, `(SimpleGraph.fromEdgeSet F)` is acyclic, and for every edge `e ∈ G.edgeSet` and
every simple cycle `γ` of `G` with `(γ.edges : Set (Sym2 V)) ⊆ F ∪ {e}`, `e` is not `ord`-greatest
in `γ`. -/
def IsBrokenCircuitFree (G : SimpleGraph V) (ord : LinearOrder (Sym2 V)) (F : Set (Sym2 V)) :
    Prop := F ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet F).IsAcyclic ∧
      ∀ ⦃e : Sym2 V⦄, e ∈ G.edgeSet → ∀ (γ : G.SimpleCycle),
        (γ.edges : Set (Sym2 V)) ⊆ F ∪ {e} → ¬ ∀ f ∈ γ.edges, ord.le f e

/-- Definitional expansion of `SimpleGraph.IsBrokenCircuitFree`. -/
theorem isBrokenCircuitFree_def (G : SimpleGraph V) (ord : LinearOrder (Sym2 V))
    (F : Set (Sym2 V)) : G.IsBrokenCircuitFree ord F =
      (F ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet F).IsAcyclic ∧
        ∀ ⦃e : Sym2 V⦄, e ∈ G.edgeSet → ∀ (γ : G.SimpleCycle),
          (γ.edges : Set (Sym2 V)) ⊆ F ∪ {e} → ¬ ∀ f ∈ γ.edges, ord.le f e) := rfl

/-- Characterization of `SimpleGraph.IsBrokenCircuitFree`. -/
@[grind =] theorem isBrokenCircuitFree_iff (G : SimpleGraph V) (ord : LinearOrder (Sym2 V))
    (F : Set (Sym2 V)) : G.IsBrokenCircuitFree ord F ↔
      F ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet F).IsAcyclic ∧
        ∀ ⦃e : Sym2 V⦄, e ∈ G.edgeSet → ∀ (γ : G.SimpleCycle),
          (γ.edges : Set (Sym2 V)) ⊆ F ∪ {e} → ¬ ∀ f ∈ γ.edges, ord.le f e := Iff.rfl

/-- Generating polynomial $\sum_{F \in \mathcal{F}_G(<)} X^{|F|}$ of BCF forests of `(G, ord)`. -/
noncomputable def bcfPolynomial (G : SimpleGraph V) (ord : LinearOrder (Sym2 V)) : Polynomial ℤ :=
  ∑ᶠ F : {F : Set (Sym2 V) // G.IsBrokenCircuitFree ord F}, Polynomial.X ^ (F : Set (Sym2 V)).ncard

/-- Definitional expansion of `SimpleGraph.bcfPolynomial`. -/
theorem bcfPolynomial_def (G : SimpleGraph V) (ord : LinearOrder (Sym2 V)) :
    G.bcfPolynomial ord = ∑ᶠ F : {F : Set (Sym2 V) // G.IsBrokenCircuitFree ord F},
      Polynomial.X ^ (F : Set (Sym2 V)).ncard := rfl

end Definitions

section StructuralAndExtremal

variable {V : Type*}

private lemma cycle_edges_nonempty {G : SimpleGraph V} (γ : G.SimpleCycle) : γ.edges.Nonempty :=
  Finset.card_pos.mp (by have := γ.three_le_length; rw [SimpleCycle.length_def] at this; omega)

private def cycleMaxEdge {G : SimpleGraph V} (γ : G.SimpleCycle) (ord : LinearOrder (Sym2 V)) :
    Sym2 V := @Finset.max' (Sym2 V) ord γ.edges (cycle_edges_nonempty γ)

private lemma cycleMaxEdge_mem {G : SimpleGraph V} (γ : G.SimpleCycle)
    (ord : LinearOrder (Sym2 V)) : cycleMaxEdge γ ord ∈ γ.edges :=
  @Finset.max'_mem (Sym2 V) ord γ.edges (cycle_edges_nonempty γ)

private lemma le_cycleMaxEdge {G : SimpleGraph V} (γ : G.SimpleCycle) (ord : LinearOrder (Sym2 V))
    {f : Sym2 V} (hf : f ∈ γ.edges) : ord.le f (cycleMaxEdge γ ord) :=
  @Finset.le_max' (Sym2 V) ord γ.edges f hf

private lemma lt_cycleMaxEdge_of_ne {G : SimpleGraph V} (γ : G.SimpleCycle)
    (ord : LinearOrder (Sym2 V)) {f : Sym2 V} (hf : f ∈ γ.edges) (hne : f ≠ cycleMaxEdge γ ord) :
    ord.lt f (cycleMaxEdge γ ord) := ord_lt_of_le_of_ne ord (le_cycleMaxEdge γ ord hf) hne

private lemma isBrokenCircuit_iff_exists_maxEdge {G : SimpleGraph V} (ord : LinearOrder (Sym2 V))
    (B : Set (Sym2 V)) : G.IsBrokenCircuit ord B ↔
      ∃ γ : G.SimpleCycle, B = (γ.edges : Set (Sym2 V)) \ {cycleMaxEdge γ ord} := by
  rw [isBrokenCircuit_iff]; refine ⟨fun ⟨γ, e, he, hmax, hB⟩ ↦ ⟨γ, ?_⟩, fun ⟨γ, hB⟩ ↦
    ⟨γ, cycleMaxEdge γ ord, cycleMaxEdge_mem γ ord, fun _ hf ↦ le_cycleMaxEdge γ ord hf, hB⟩⟩
  rwa [ord_le_antisymm ord (hmax _ (cycleMaxEdge_mem γ ord)) (le_cycleMaxEdge γ ord he)]

private lemma edgeSet_fromEdgeSet_of_subset {G : SimpleGraph V} {F : Set (Sym2 V)}
    (hF : F ⊆ G.edgeSet) : (SimpleGraph.fromEdgeSet F).edgeSet = F :=
  (edgeSet_fromEdgeSet (s := F)).trans <| sdiff_eq_left.mpr <|
    Set.disjoint_left.mpr fun _ he ↦ G.not_isDiag_of_mem_edgeSet (hF he)

private lemma mem_of_mem_edges_fromEdgeSet {F : Set (Sym2 V)} {a b : V}
    {p : (SimpleGraph.fromEdgeSet F).Walk a b} {e : Sym2 V} (he : e ∈ p.edges) : e ∈ F := by
  have h := p.edges_subset_edgeSet he; rw [edgeSet_fromEdgeSet] at h; exact h.1

private lemma fromEdgeSet_insert_eq_sup_edge (x y : V) (B : Set (Sym2 V)) :
    SimpleGraph.fromEdgeSet (insert s(x, y) B) =
      SimpleGraph.fromEdgeSet B ⊔ SimpleGraph.edge x y := by
  ext a b; simp only [fromEdgeSet_adj, sup_adj, edge_adj, Set.mem_insert_iff, Sym2.eq_iff]; tauto

private lemma exists_isPath_subset_sdiff_of_mem_edges {G : SimpleGraph V} (γ : G.SimpleCycle)
    {x y : V} (he : s(x, y) ∈ γ.edges) : ∃ p : G.Walk x y, p.IsPath ∧ s(x, y) ∉ p.edges ∧
      ∀ f ∈ p.edges, f ∈ (γ.edges : Set (Sym2 V)) \ {s(x, y)} := by
  classical
  let H := SimpleGraph.fromEdgeSet (γ.edges : Set (Sym2 V))
  obtain ⟨u, c, hc, hγ⟩ := γ.exists_ofWalk_eq
  have hcH : ∀ f, f ∈ c.edges → f ∈ H.edgeSet := fun f hf ↦ by
    rw [edgeSet_fromEdgeSet]; exact ⟨hγ ▸ hf, γ.not_isDiag_of_mem_edges (hγ ▸ hf)⟩
  have hec : s(x, y) ∈ (c.transfer H hcH).edges := by
    rw [Walk.edges_transfer, ← SimpleCycle.mem_edges_ofWalk_iff c hc, hγ]; exact he
  obtain ⟨p₀, hp₀⟩ := ((adj_and_reachable_delete_edges_iff_exists_cycle.mpr
    ⟨u, c.transfer H hcH, hc.transfer _, hec⟩).2).exists_isPath
  have hle : H.deleteEdges {s(x, y)} ≤ G := (H.deleteEdges_le _).trans
    (G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans fun _ hf ↦ γ.edges_subset_edgeSet hf))
  refine ⟨p₀.mapLe hle, hp₀.mapLe hle, ?_, fun f hf ↦ ?_⟩
  · rw [Walk.edges_mapLe_eq_edges]; intro hm
    have h := p₀.edges_subset_edgeSet hm; rw [edgeSet_deleteEdges] at h; exact h.2 rfl
  · rw [Walk.edges_mapLe_eq_edges] at hf
    have h := p₀.edges_subset_edgeSet hf; rw [edgeSet_deleteEdges, edgeSet_fromEdgeSet] at h
    exact ⟨h.1.1, h.2⟩

private def cycleOfIsPath {G : SimpleGraph V} {x y : V} (hadj : G.Adj x y) {p : G.Walk x y}
    (hp : p.IsPath) (hnot : s(x, y) ∉ p.edges) : G.SimpleCycle :=
  SimpleCycle.ofWalk (Walk.cons hadj.symm p)
    ((Walk.cons_isCycle_iff p hadj.symm).mpr ⟨hp, by rwa [Sym2.eq_swap]⟩)

@[simp] private lemma mem_edges_cycleOfIsPath_iff {G : SimpleGraph V} {x y : V} (hadj : G.Adj x y)
    {p : G.Walk x y} (hp : p.IsPath) (hnot : s(x, y) ∉ p.edges) (f : Sym2 V) :
    f ∈ (cycleOfIsPath hadj hp hnot).edges ↔ f = s(x, y) ∨ f ∈ p.edges := by
  simp [cycleOfIsPath, Sym2.eq_swap (a := y) (b := x)]

private lemma not_edges_subset_of_isAcyclic_fromEdgeSet {G : SimpleGraph V} {F : Set (Sym2 V)}
    (hAcyc : (SimpleGraph.fromEdgeSet F).IsAcyclic) (γ : G.SimpleCycle) :
    ¬ (γ.edges : Set (Sym2 V)) ⊆ F := fun hsub ↦ by
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  refine hAcyc (c.transfer (SimpleGraph.fromEdgeSet F) fun e he ↦ ?_) (hc.transfer _)
  rw [edgeSet_fromEdgeSet]; exact ⟨hsub he, (SimpleCycle.ofWalk c hc).not_isDiag_of_mem_edges he⟩

/-- Every broken circuit of `(G, ord)` is a subset of `G.edgeSet`. -/
theorem IsBrokenCircuit.subset_edgeSet {G : SimpleGraph V} {ord : LinearOrder (Sym2 V)}
    {B : Set (Sym2 V)} (hB : G.IsBrokenCircuit ord B) : B ⊆ G.edgeSet := by
  rcases hB with ⟨γ, _, _, _, rfl⟩; exact fun _ hf ↦ γ.edges_subset_edgeSet hf.1

/-- Every broken circuit of `(G, ord)` has cardinality at least `2`. -/
theorem IsBrokenCircuit.two_le_ncard {G : SimpleGraph V} {ord : LinearOrder (Sym2 V)}
    {B : Set (Sym2 V)} (hB : G.IsBrokenCircuit ord B) : 2 ≤ B.ncard := by
  classical
  rcases hB with ⟨γ, e, he, _, rfl⟩
  rw [← Finset.coe_erase, Set.ncard_coe_finset, Finset.card_erase_of_mem he]
  have h3 := γ.three_le_length; rw [SimpleCycle.length_def] at h3; omega

/-- Every broken circuit of `(G, ord)` is nonempty. -/
theorem IsBrokenCircuit.nonempty {G : SimpleGraph V} {ord : LinearOrder (Sym2 V)}
    {B : Set (Sym2 V)} (hB : G.IsBrokenCircuit ord B) : B.Nonempty :=
  Set.nonempty_of_ncard_ne_zero (by have := hB.two_le_ncard; omega)

/-- The empty set is never a broken circuit. -/
@[simp] theorem not_isBrokenCircuit_empty (G : SimpleGraph V) (ord : LinearOrder (Sym2 V)) :
    ¬ G.IsBrokenCircuit ord ∅ := fun h ↦ Set.not_nonempty_empty h.nonempty

/-- Every BCF forest of `(G, ord)` is a subset of `G.edgeSet`. -/
theorem IsBrokenCircuitFree.subset_edgeSet {G : SimpleGraph V} {ord : LinearOrder (Sym2 V)}
    {F : Set (Sym2 V)} (hF : G.IsBrokenCircuitFree ord F) : F ⊆ G.edgeSet := hF.1

/-- Every BCF forest of `(G, ord)` spans an acyclic subgraph `(SimpleGraph.fromEdgeSet F)`. -/
theorem IsBrokenCircuitFree.isAcyclic {G : SimpleGraph V} {ord : LinearOrder (Sym2 V)}
    {F : Set (Sym2 V)} (hF : G.IsBrokenCircuitFree ord F) :
    (SimpleGraph.fromEdgeSet F).IsAcyclic := hF.2.1

/-- Equivalence between `SimpleGraph.IsBrokenCircuitFree` and broken-circuit avoidance. -/
theorem isBrokenCircuitFree_iff_forall_not_isBrokenCircuit (G : SimpleGraph V)
    (ord : LinearOrder (Sym2 V)) (F : Set (Sym2 V)) : G.IsBrokenCircuitFree ord F ↔
      F ⊆ G.edgeSet ∧ ∀ ⦃B : Set (Sym2 V)⦄, G.IsBrokenCircuit ord B → ¬ B ⊆ F := by
  refine ⟨fun ⟨hF_sub, _, hno⟩ ↦ ⟨hF_sub, fun B hB hBF ↦ ?_⟩,
    fun ⟨hF_sub, hno_bc⟩ ↦ ⟨hF_sub, ?_, ?_⟩⟩
  · rcases hB with ⟨γ, e, he, hmax, rfl⟩
    refine hno (γ.edges_subset_edgeSet he) γ (fun f hf ↦ ?_) hmax
    by_cases hfe : f = e <;> [exact Or.inr hfe; exact Or.inl (hBF ⟨hf, hfe⟩)]
  · intro u c hc
    have hle : SimpleGraph.fromEdgeSet F ≤ G := G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans hF_sub)
    let γ : G.SimpleCycle := SimpleCycle.ofWalk (c.mapLe hle) (hc.mapLe hle)
    exact hno_bc ((isBrokenCircuit_iff_exists_maxEdge ord _).mpr ⟨γ, rfl⟩) fun f hf ↦
      mem_of_mem_edges_fromEdgeSet (by simpa [γ] using hf.1)
  · intro e _ γ hsub hmax
    by_cases heγ : e ∈ γ.edges
    · exact hno_bc ⟨γ, e, heγ, hmax, rfl⟩ fun f hf ↦ (hsub hf.1).resolve_right hf.2
    · exact hno_bc ((isBrokenCircuit_iff_exists_maxEdge ord _).mpr ⟨γ, rfl⟩)
        (Set.sdiff_subset.trans fun f hf ↦ (hsub hf).resolve_right fun hfe ↦ heγ (hfe ▸ hf))

/-- Equivalence between `SimpleGraph.IsBrokenCircuitFree` and the unique-forest-path criterion. -/
theorem isBrokenCircuitFree_iff_isAcyclic_and_path (G : SimpleGraph V)
    (ord : LinearOrder (Sym2 V)) (F : Set (Sym2 V)) :
    G.IsBrokenCircuitFree ord F ↔ F ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet F).IsAcyclic ∧
      ∀ ⦃x y : V⦄, G.Adj x y → s(x, y) ∉ F →
        ∀ (p : (SimpleGraph.fromEdgeSet F).Walk x y), p.IsPath →
          ∃ h ∈ p.edges, ord.lt s(x, y) h := by
  refine ⟨fun ⟨hF_sub, hAcyc, hno⟩ ↦ ⟨hF_sub, hAcyc, fun x y hadj hnotF p hp ↦ ?_⟩,
    fun ⟨hF_sub, hAcyc, hpath⟩ ↦ ⟨hF_sub, hAcyc, fun e heG γ hsub hmax ↦ ?_⟩⟩
  · have hle : SimpleGraph.fromEdgeSet F ≤ G := G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans hF_sub)
    let pG : G.Walk x y := p.mapLe hle; have hpG : pG.IsPath := hp.mapLe hle
    have hp_sub : ∀ f ∈ pG.edges, f ∈ F := fun f hf ↦ by
      rw [Walk.edges_mapLe_eq_edges] at hf; exact mem_of_mem_edges_fromEdgeSet hf
    have hnot_p : s(x, y) ∉ pG.edges := fun hm ↦ hnotF (hp_sub _ hm)
    let γ := cycleOfIsPath hadj hpG hnot_p
    have hnot_all := hno (G.mem_edgeSet.mpr hadj) γ fun f hf ↦
      ((mem_edges_cycleOfIsPath_iff hadj hpG hnot_p f).mp hf).elim Or.inr (Or.inl ∘ hp_sub f)
    push Not at hnot_all; obtain ⟨h, hhγ, hlt⟩ := hnot_all
    rcases (mem_edges_cycleOfIsPath_iff hadj hpG hnot_p h).mp hhγ with rfl | hhp
    · exact (ord_lt_irrefl ord _ hlt).elim
    · rw [Walk.edges_mapLe_eq_edges] at hhp; exact ⟨h, hhp, hlt⟩
  · have heγ : e ∈ γ.edges := by_contra fun hne ↦
      not_edges_subset_of_isAcyclic_fromEdgeSet hAcyc γ fun f hf ↦
        (hsub hf).resolve_right fun hfe ↦ hne (hfe ▸ hf)
    have he_notF : e ∉ F := fun heF ↦ not_edges_subset_of_isAcyclic_fromEdgeSet hAcyc γ fun f hf ↦
      (hsub hf).elim id fun hfe ↦ hfe ▸ heF
    induction e with
    | mk x y =>
      obtain ⟨pG, hpG, _, hsub_pG⟩ := exists_isPath_subset_sdiff_of_mem_edges γ heγ
      have hpG_mem : ∀ f, f ∈ pG.edges → f ∈ (SimpleGraph.fromEdgeSet F).edgeSet := fun f hf ↦ by
        obtain ⟨hfγ, hfne⟩ := hsub_pG f hf; rw [edgeSet_fromEdgeSet]
        exact ⟨(hsub hfγ).resolve_right hfne, γ.not_isDiag_of_mem_edges hfγ⟩
      obtain ⟨h, hhp, hlt⟩ := hpath (G.mem_edgeSet.mp heG) he_notF
        (pG.transfer (SimpleGraph.fromEdgeSet F) hpG_mem) (hpG.transfer _)
      rw [Walk.edges_transfer] at hhp; exact ord_not_lt_of_ge ord (hmax h (hsub_pG h hhp).1) hlt

/-- The empty edge set is always broken-circuit-free. -/
@[simp] theorem isBrokenCircuitFree_empty (G : SimpleGraph V) (ord : LinearOrder (Sym2 V)) :
    G.IsBrokenCircuitFree ord ∅ :=
  (isBrokenCircuitFree_iff_forall_not_isBrokenCircuit G ord ∅).mpr
    ⟨Set.empty_subset _, fun _ hB hsub ↦
      not_isBrokenCircuit_empty G ord (Set.subset_empty_iff.mp hsub ▸ hB)⟩

/-- Downward subset closure (simplicial complex property) of `SimpleGraph.IsBrokenCircuitFree`. -/
theorem IsBrokenCircuitFree.mono_subset {G : SimpleGraph V} {ord : LinearOrder (Sym2 V)}
    {F F' : Set (Sym2 V)} (hF : G.IsBrokenCircuitFree ord F) (hsub : F' ⊆ F) :
    G.IsBrokenCircuitFree ord F' := by
  rw [isBrokenCircuitFree_iff_forall_not_isBrokenCircuit] at hF ⊢
  exact ⟨hsub.trans hF.1, fun _ hB hBF' ↦ hF.2 hB (hBF'.trans hsub)⟩

/-- If `H ≤ G`, any BCF forest of `(G, ord)` contained in `H.edgeSet` is BCF in `(H, ord)`. -/
theorem IsBrokenCircuitFree.of_le {H G : SimpleGraph V} {ord : LinearOrder (Sym2 V)}
    {F : Set (Sym2 V)} (hle : H ≤ G) (hF : G.IsBrokenCircuitFree ord F) (hFH : F ⊆ H.edgeSet) :
    H.IsBrokenCircuitFree ord F := by
  rw [isBrokenCircuitFree_iff_forall_not_isBrokenCircuit] at hF ⊢; refine ⟨hFH, fun B hB ↦ ?_⟩
  rcases hB with ⟨γ, e, he, hmax, rfl⟩; obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  let γG : G.SimpleCycle := SimpleCycle.ofWalk (c.mapLe hle) (hc.mapLe hle)
  have hmem : γG.edges = (SimpleCycle.ofWalk c hc).edges := by ext f; simp [γG]
  exact hF.2 ⟨γG, e, hmem ▸ he, fun f hf ↦ hmax f (hmem ▸ hf), by rw [hmem]⟩

/-- On a finite vertex type `V`, every BCF forest `F` satisfies `|F| + c(V, F) = |V|`. -/
theorem IsBrokenCircuitFree.ncard_add_card_connectedComponent [Finite V] {G : SimpleGraph V}
    {ord : LinearOrder (Sym2 V)} {F : Set (Sym2 V)} (hF : G.IsBrokenCircuitFree ord F) :
    F.ncard + Nat.card (SimpleGraph.fromEdgeSet F).ConnectedComponent = Nat.card V := by
  have h := hF.isAcyclic.ncard_edgeSet_add_card_connectedComponent
  rwa [edgeSet_fromEdgeSet_of_subset hF.subset_edgeSet] at h

/-- On a finite vertex type `V`, every BCF forest `F` has at most `Nat.card V` edges. -/
theorem IsBrokenCircuitFree.ncard_le_card [Finite V] {G : SimpleGraph V}
    {ord : LinearOrder (Sym2 V)} {F : Set (Sym2 V)} (hF : G.IsBrokenCircuitFree ord F) :
    F.ncard ≤ Nat.card V := by have h := hF.ncard_add_card_connectedComponent; omega

/-- Restricting any BCF forest `F` of `(G, ord)` to `G.induce S` yields a BCF forest. -/
theorem IsBrokenCircuitFree.induce {G : SimpleGraph V} {ord : LinearOrder (Sym2 V)}
    {F : Set (Sym2 V)} (hF : G.IsBrokenCircuitFree ord F) (S : Set V) :
    (G.induce S).IsBrokenCircuitFree
      (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ S)))
      (Sym2.map (Function.Embedding.subtype (· ∈ S)) ⁻¹' F) := by
  let emb := Function.Embedding.subtype (· ∈ S)
  rw [isBrokenCircuitFree_iff_forall_not_isBrokenCircuit] at hF ⊢
  refine ⟨fun e he ↦ ?_, fun B hB hsub ↦ ?_⟩
  · induction e with | mk a b => exact (G.induce S).mem_edgeSet.mpr (G.mem_edgeSet.mp (hF.1 he))
  · rcases hB with ⟨γ, e, he, hmax, rfl⟩; obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
    let cG := c.map (Embedding.induce (G := G) S).toHom
    let γG : G.SimpleCycle := SimpleCycle.ofWalk cG (hc.map (Embedding.induce (G := G) S).injective)
    have hγG : ∀ g : Sym2 V, g ∈ γG.edges ↔ ∃ f ∈ c.edges, Sym2.map emb f = g := fun g ↦ by
      simp only [γG, cG, SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_map, List.mem_map]; rfl
    refine hF.2 ⟨γG, Sym2.map emb e, (hγG _).mpr ⟨e, he, rfl⟩,
      fun g hg ↦ by obtain ⟨f, hf, rfl⟩ := (hγG g).mp hg; exact hmax f hf, rfl⟩ fun g ⟨hg, hne⟩ ↦ ?_
    obtain ⟨f, hf, rfl⟩ := (hγG g).mp hg
    exact hsub ⟨hf, fun hfe ↦ hne (congrArg (Sym2.map emb) hfe)⟩

private lemma walk_support_mem_of_edges_subset {G : SimpleGraph V} {S : Set V} {F : Set (Sym2 V)}
    (hsplit : ∀ e ∈ F, (∀ x ∈ e, x ∈ S) ∨ (∀ x ∈ e, x ∉ S))
    {a b : V} (p : G.Walk a b) (hp : ∀ e ∈ p.edges, e ∈ F) (ha : a ∈ S) :
    ∀ z ∈ p.support, z ∈ S := by
  induction p with
  | nil => simp [ha]
  | @cons x y _ _ q ih =>
    have hy : y ∈ S := (hsplit s(x, y) (hp s(x, y) (by simp))).elim
      (fun hS ↦ hS y (Sym2.mem_mk_right x y)) fun hSc ↦ (hSc x (Sym2.mem_mk_left x y) ha).elim
    exact fun z hz ↦ (List.mem_cons.mp hz).elim (· ▸ ha) (ih (fun e he ↦ hp e (by simp [he])) hy z)

private lemma sym2_map_mem_edges_of_mem_induce {G : SimpleGraph V} {T : Set V} {a b : V}
    (w : G.Walk a b) (hw : ∀ z ∈ w.support, z ∈ T) (f : Sym2 T) (hf : f ∈ (w.induce T hw).edges) :
    Sym2.map (Function.Embedding.subtype (· ∈ T)) f ∈ w.edges := by
  induction w with
  | nil => simp at hf
  | @cons u v _ _ _ ih =>
    simp only [Walk.induce_cons, Walk.edges_cons, List.mem_cons] at hf ⊢
    exact hf.elim (fun h ↦ Or.inl (by subst h; rfl)) fun h ↦ Or.inr (ih _ h)

private lemma false_of_cycle_induce_bcf {G : SimpleGraph V} {ord : LinearOrder (Sym2 V)}
    {T : Set V} {F : Set (Sym2 V)} (hT : (G.induce T).IsBrokenCircuitFree
      (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ T)))
      (Sym2.map (Function.Embedding.subtype (· ∈ T)) ⁻¹' F))
    {x y : V} (hadj : G.Adj x y) {p : G.Walk x y} (hp : p.IsPath) (hnot_p : s(x, y) ∉ p.edges)
    (hpF : ∀ f ∈ p.edges, f ∈ F) (hmax : ∀ f, f = s(x, y) ∨ f ∈ p.edges → ord.le f s(x, y))
    (hpT : ∀ z ∈ p.support, z ∈ T) : False := by
  let embT := Function.Embedding.subtype (· ∈ T); let c : G.Walk y y := Walk.cons hadj.symm p
  have hc : c.IsCycle := (Walk.cons_isCycle_iff p hadj.symm).mpr ⟨hp, by rwa [Sym2.eq_swap]⟩
  have hcT_supp : ∀ z ∈ c.support, z ∈ T := fun z hz ↦
    (List.mem_cons.mp hz).elim (fun hzy ↦ hzy ▸ hpT y p.end_mem_support) (hpT z)
  let cT := c.induce T hcT_supp
  have hmap_cT : cT.map (Embedding.induce (G := G) T).toHom = c := Walk.map_induce c hcT_supp
  have hcT : cT.IsCycle :=
    (Walk.isCycle_map_iff_of_injective (Embedding.induce (G := G) T).injective).mp (hmap_cT ▸ hc)
  let γT : (G.induce T).SimpleCycle := SimpleCycle.ofWalk cT hcT
  have hmem_γT : ∀ f ∈ γT.edges, Sym2.map embT f = s(x, y) ∨ Sym2.map embT f ∈ p.edges :=
    fun f hf ↦ by simpa [c, embT, Sym2.eq_swap (a := y) (b := x)] using
      sym2_map_mem_edges_of_mem_induce c hcT_supp f hf
  let eT : Sym2 T := s(⟨x, hpT x p.start_mem_support⟩, ⟨y, hpT y p.end_mem_support⟩)
  have heT_mem : eT ∈ γT.edges := by
    simp [γT, cT, c, eT, Sym2.eq_swap (a := (⟨y, _⟩ : T)) (b := ⟨x, _⟩)]
  rw [isBrokenCircuitFree_iff_forall_not_isBrokenCircuit] at hT
  refine hT.2 ⟨γT, eT, heT_mem, fun f hf ↦ hmax _ (hmem_γT f hf), rfl⟩ fun f ⟨hfγ, hfne⟩ ↦ ?_
  exact hpF (Sym2.map embT f)
    ((hmem_γT f hfγ).resolve_left fun heq ↦ hfne (Sym2.map.injective embT.injective heq))

/-- Componentwise induced-subgraph splitting for `SimpleGraph.IsBrokenCircuitFree`: whenever `F`
contains no edges crossing between `S` and `Sᶜ`, `F` is BCF in `(G, ord)` iff its pullbacks to `S`
and `Sᶜ` are BCF in `G.induce S` and `G.induce Sᶜ`. -/
theorem isBrokenCircuitFree_iff_induce_and_induce_compl (G : SimpleGraph V)
    (ord : LinearOrder (Sym2 V)) {S : Set V} {F : Set (Sym2 V)}
    (hsplit : ∀ e ∈ F, (∀ x ∈ e, x ∈ S) ∨ (∀ x ∈ e, x ∉ S)) : G.IsBrokenCircuitFree ord F ↔
      (G.induce S).IsBrokenCircuitFree
        (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ S)))
        (Sym2.map (Function.Embedding.subtype (· ∈ S)) ⁻¹' F) ∧
      (G.induce Sᶜ).IsBrokenCircuitFree
        (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ Sᶜ)))
        (Sym2.map (Function.Embedding.subtype (· ∈ Sᶜ)) ⁻¹' F) := by
  refine ⟨fun hF ↦ ⟨hF.induce S, hF.induce Sᶜ⟩, fun ⟨hS, hSc⟩ ↦ ?_⟩
  let embS := Function.Embedding.subtype (· ∈ S); let embSc := Function.Embedding.subtype (· ∈ Sᶜ)
  rw [isBrokenCircuitFree_iff_forall_not_isBrokenCircuit]
  refine ⟨fun e he ↦ ?_, fun B hB hBF ↦ ?_⟩
  · induction e with
    | mk u v =>
      rcases hsplit s(u, v) he with h1 | h2
      · exact G.mem_edgeSet.mpr ((G.induce S).mem_edgeSet.mp
          (hS.subset_edgeSet (show s(⟨u, h1 u (Sym2.mem_mk_left u v)⟩,
            ⟨v, h1 v (Sym2.mem_mk_right u v)⟩) ∈ Sym2.map embS ⁻¹' F from he)))
      · exact G.mem_edgeSet.mpr ((G.induce Sᶜ).mem_edgeSet.mp
          (hSc.subset_edgeSet (show s(⟨u, h2 u (Sym2.mem_mk_left u v)⟩,
            ⟨v, h2 v (Sym2.mem_mk_right u v)⟩) ∈ Sym2.map embSc ⁻¹' F from he)))
  · rcases hB with ⟨γ, e_max, he_max, hmax, rfl⟩; induction e_max with
    | mk x y =>
      have hadj : G.Adj x y := G.mem_edgeSet.mp (γ.edges_subset_edgeSet he_max)
      obtain ⟨p, hp, hnot_p, hsub_p⟩ := exists_isPath_subset_sdiff_of_mem_edges γ he_max
      have hpF : ∀ f ∈ p.edges, f ∈ F := fun f hf ↦ hBF (hsub_p f hf)
      have hmax' : ∀ f, f = s(x, y) ∨ f ∈ p.edges → ord.le f s(x, y) := fun f hf ↦
        hf.elim (fun h ↦ h ▸ hmax _ he_max) fun hfp ↦ hmax f (hsub_p f hfp).1
      by_cases hxS : x ∈ S
      · exact false_of_cycle_induce_bcf hS hadj hp hnot_p hpF hmax'
          (walk_support_mem_of_edges_subset hsplit p hpF hxS)
      · have hsplit_c : ∀ e ∈ F, (∀ z ∈ e, z ∈ Sᶜ) ∨ (∀ z ∈ e, z ∉ Sᶜ) := fun e he ↦
          (hsplit e he).symm.imp id fun h z hze hzc ↦ hzc (h z hze)
        exact false_of_cycle_induce_bcf hSc hadj hp hnot_p hpF hmax'
          (walk_support_mem_of_edges_subset hsplit_c p hpF hxS)

/-- If every edge of `F` has both endpoints in `S`, `F` is BCF in `(G, ord)` iff its pullback to
`Sym2 S` is BCF in `G.induce S`. -/
theorem isBrokenCircuitFree_iff_induce_of_forall_mem (G : SimpleGraph V)
    (ord : LinearOrder (Sym2 V)) {S : Set V} {F : Set (Sym2 V)} (hS : ∀ e ∈ F, ∀ x ∈ e, x ∈ S) :
    G.IsBrokenCircuitFree ord F ↔ (G.induce S).IsBrokenCircuitFree
      (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ S)))
      (Sym2.map (Function.Embedding.subtype (· ∈ S)) ⁻¹' F) := by
  rw [isBrokenCircuitFree_iff_induce_and_induce_compl G ord (fun e he ↦ Or.inl (hS e he))]
  have hempty : Sym2.map (Function.Embedding.subtype (· ∈ Sᶜ)) ⁻¹' F = ∅ := by
    ext e; induction e with
    | mk a b =>
      exact ⟨fun hm ↦ (a.property (hS _ hm a.val (Sym2.mem_mk_left a.val b.val))).elim,
        False.elim⟩
  rw [hempty, and_iff_left (isBrokenCircuitFree_empty _ _)]

/-- Pushing `F₀ : Set (Sym2 S)` forward to `Sym2 V` preserves `IsBrokenCircuitFree`. -/
theorem isBrokenCircuitFree_image_subtype_iff (G : SimpleGraph V) (ord : LinearOrder (Sym2 V))
    (S : Set V) (F₀ : Set (Sym2 S)) :
    G.IsBrokenCircuitFree ord (Sym2.map (Function.Embedding.subtype (· ∈ S)) '' F₀) ↔
      (G.induce S).IsBrokenCircuitFree
        (comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ S))) F₀ := by
  let emb := Function.Embedding.subtype (· ∈ S)
  have hS : ∀ e ∈ Sym2.map emb '' F₀, ∀ x ∈ e, x ∈ S := by
    rintro _ ⟨e₀, _, rfl⟩ x hx
    induction e₀ with
    | mk a b => exact (Sym2.mem_iff.mp hx).elim (· ▸ a.property) (· ▸ b.property)
  rw [isBrokenCircuitFree_iff_induce_of_forall_mem G ord hS,
    Set.preimage_image_eq F₀ (Sym2.map.injective emb.injective)]

private lemma false_of_cycle_avoiding_edge {G : SimpleGraph V} {ord : LinearOrder (Sym2 V)}
    {e : Sym2 V} {F : Set (Sym2 V)} (hdel : (G.deleteEdges {e}).IsBrokenCircuitFree ord F)
    (γ : G.SimpleCycle) (he_not : e ∉ γ.edges)
    (hsub : ((γ.edges : Set (Sym2 V)) \ {cycleMaxEdge γ ord}) ⊆ F) : False := by
  obtain ⟨w, c, hc, hγ_eq⟩ := γ.exists_ofWalk_eq
  let c' := c.toDeleteEdge e (fun hm ↦ he_not (hγ_eq ▸ hm))
  let γ' : (G.deleteEdges {e}).SimpleCycle := SimpleCycle.ofWalk c' (hc.transfer _)
  have hγ'_edges : γ'.edges = γ.edges := by ext x; simp [γ', c', ← hγ_eq]
  exact ((isBrokenCircuitFree_iff_forall_not_isBrokenCircuit _ ord F).mp hdel).2
    ⟨γ', cycleMaxEdge γ ord, hγ'_edges ▸ cycleMaxEdge_mem γ ord,
      fun x hx ↦ le_cycleMaxEdge γ ord (hγ'_edges ▸ hx), rfl⟩ (by rwa [hγ'_edges])

private lemma isBrokenCircuitFree_insert_of_deleteEdges_max {G : SimpleGraph V}
    {ord : LinearOrder (Sym2 V)} {u v : V} (hadj : G.Adj u v)
    (hmax : ∀ f ∈ G.edgeSet, ord.le f s(u, v)) {F : Set (Sym2 V)}
    (hdel : (G.deleteEdges {s(u, v)}).IsBrokenCircuitFree ord F)
    (hnreach : ¬ (SimpleGraph.fromEdgeSet F).Reachable u v) :
    G.IsBrokenCircuitFree ord (insert s(u, v) F) := by
  have hsubG : insert s(u, v) F ⊆ G.edgeSet := Set.insert_subset (G.mem_edgeSet.mpr hadj)
    (hdel.subset_edgeSet.trans (edgeSet_mono (G.deleteEdges_le _)))
  have hAcyc : (SimpleGraph.fromEdgeSet (insert s(u, v) F)).IsAcyclic := by
    rw [fromEdgeSet_insert_eq_sup_edge]; exact hdel.isAcyclic.sup_edge_of_not_reachable hnreach
  rw [isBrokenCircuitFree_iff_forall_not_isBrokenCircuit]; refine ⟨hsubG, fun B hB hB_sub ↦ ?_⟩
  obtain ⟨γ, rfl⟩ := (isBrokenCircuit_iff_exists_maxEdge ord B).mp hB; let g := cycleMaxEdge γ ord
  have hg_notMem : g ∉ insert s(u, v) F := fun hg_mem ↦
    not_edges_subset_of_isAcyclic_fromEdgeSet hAcyc γ fun f hf ↦ by
      by_cases hfg : f = g <;> [exact hfg ▸ hg_mem; exact hB_sub ⟨hf, hfg⟩]
  have hg_lt : ord.lt g s(u, v) :=
    ord_lt_of_le_of_ne ord (hmax g (γ.edges_subset_edgeSet (cycleMaxEdge_mem γ ord)))
      fun hge ↦ hg_notMem (hge ▸ Set.mem_insert _ _)
  have huv_not_γ : s(u, v) ∉ γ.edges := fun hm ↦
    ord_not_lt_of_ge ord (le_cycleMaxEdge γ ord hm) hg_lt
  exact false_of_cycle_avoiding_edge hdel γ huv_not_γ fun f hf ↦
    (hB_sub hf).resolve_left fun hfe ↦ huv_not_γ (hfe ▸ hf.1)

/-- Greatest-edge deletion characterization of broken-circuit-free edge sets: if `s(u, v)` is
`ord`-greatest in `G.edgeSet` and `s(u, v) ∉ F`, then `F` is BCF in `G` iff `F` is BCF in
`G.deleteEdges {s(u, v)}` and `u`, `v` are not mutually reachable in `fromEdgeSet F`. -/
theorem isBrokenCircuitFree_iff_deleteEdges_of_max {G : SimpleGraph V}
    {ord : LinearOrder (Sym2 V)} {u v : V} (hadj : G.Adj u v)
    (hmax : ∀ f ∈ G.edgeSet, ord.le f s(u, v)) {F : Set (Sym2 V)} (hnotF : s(u, v) ∉ F) :
    G.IsBrokenCircuitFree ord F ↔ (G.deleteEdges {s(u, v)}).IsBrokenCircuitFree ord F ∧
      ¬ (SimpleGraph.fromEdgeSet F).Reachable u v := by
  refine ⟨fun hBCF ↦ ⟨hBCF.of_le (G.deleteEdges_le _) fun f hf ↦ ?_, fun hreach ↦ ?_⟩,
    fun ⟨hdel, hnreach⟩ ↦ (isBrokenCircuitFree_insert_of_deleteEdges_max hadj hmax hdel
      hnreach).mono_subset (Set.subset_insert _ _)⟩
  · rw [edgeSet_deleteEdges]
    exact ⟨hBCF.subset_edgeSet hf, fun heq ↦ hnotF (Set.mem_singleton_iff.mp heq ▸ hf)⟩
  · classical
    obtain ⟨p, hp⟩ := hreach.exists_isPath
    obtain ⟨h, hhp, hlt⟩ := ((isBrokenCircuitFree_iff_isAcyclic_and_path G ord F).mp hBCF).2.2
      hadj hnotF p hp
    exact ord_not_lt_of_ge ord (hmax h (hBCF.subset_edgeSet (mem_of_mem_edges_fromEdgeSet hhp))) hlt

/-- Greatest-edge insertion characterization of broken-circuit-free edge sets: if `e_max` is
`ord`-greatest in `G.edgeSet`, then `insert e_max F` is BCF in `G` iff `F` is BCF in `G`. -/
theorem isBrokenCircuitFree_insert_iff_of_max {G : SimpleGraph V} {ord : LinearOrder (Sym2 V)}
    {e_max : Sym2 V} (he_max : e_max ∈ G.edgeSet) (hmax : ∀ f ∈ G.edgeSet, ord.le f e_max)
    (F : Set (Sym2 V)) :
    G.IsBrokenCircuitFree ord (insert e_max F) ↔ G.IsBrokenCircuitFree ord F := by
  refine ⟨fun h ↦ h.mono_subset (Set.subset_insert _ _), fun hBCF ↦ ?_⟩; by_cases hm : e_max ∈ F
  · rwa [Set.insert_eq_of_mem hm]
  · induction e_max with | mk u v =>
      obtain ⟨hdel, hnreach⟩ :=
        (isBrokenCircuitFree_iff_deleteEdges_of_max (G.mem_edgeSet.mp he_max) hmax hm).mp hBCF
      exact isBrokenCircuitFree_insert_of_deleteEdges_max (G.mem_edgeSet.mp he_max) hmax hdel
        hnreach

/-- Smallest-edge deletion characterization of broken-circuit-free edge sets: if `e₀` is
`ord`-smallest in `G.edgeSet` and `e₀ ∉ F`, then `F` is BCF in `G` iff `F` is BCF in
`G.deleteEdges {e₀}`. -/
theorem isBrokenCircuitFree_iff_deleteEdges_of_min {G : SimpleGraph V}
    {ord : LinearOrder (Sym2 V)} {e₀ : Sym2 V} (hmin : ∀ f ∈ G.edgeSet, ord.le e₀ f)
    {F : Set (Sym2 V)} (hnotF : e₀ ∉ F) :
    G.IsBrokenCircuitFree ord F ↔ (G.deleteEdges {e₀}).IsBrokenCircuitFree ord F := by
  refine ⟨fun hBCF ↦ hBCF.of_le (G.deleteEdges_le _) fun f hf ↦ ?_, fun hdel ↦ ?_⟩
  · rw [edgeSet_deleteEdges]
    exact ⟨hBCF.subset_edgeSet hf, fun heq ↦ hnotF (Set.mem_singleton_iff.mp heq ▸ hf)⟩
  · rw [isBrokenCircuitFree_iff_forall_not_isBrokenCircuit]
    refine ⟨hdel.subset_edgeSet.trans (edgeSet_mono (G.deleteEdges_le _)), fun B hB hBF ↦ ?_⟩
    obtain ⟨f, hfB⟩ := hB.nonempty
    obtain ⟨γ, rfl⟩ := (isBrokenCircuit_iff_exists_maxEdge ord B).mp hB
    have he₀_lt_g : ord.lt e₀ (cycleMaxEdge γ ord) := ord_lt_of_le_of_lt ord
      (hmin f (γ.edges_subset_edgeSet hfB.1)) (lt_cycleMaxEdge_of_ne γ ord hfB.1 hfB.2)
    exact false_of_cycle_avoiding_edge hdel γ (fun hm ↦ by
      by_cases heg : e₀ = cycleMaxEdge γ ord <;>
        [exact ord_lt_irrefl ord _ (heg ▸ he₀_lt_g); exact hnotF (hBF ⟨hm, heg⟩)]) hBF
end StructuralAndExtremal

section WhitneyBrokenCircuit

variable {V : Type*}

private lemma finsum_subtype_edgeSet_eq_sum {M : Type*} [AddCommMonoid M] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {P : Set (Sym2 V) → Prop}
    (hP : ∀ {F}, P F → F ⊆ G.edgeSet)
    [DecidablePred fun s : Finset (Sym2 V) ↦ P (s : Set (Sym2 V))] (φ : Set (Sym2 V) → M) :
    (∑ᶠ F : {F : Set (Sym2 V) // P F}, φ F.val) =
      ∑ s ∈ G.edgeFinset.powerset.filter (fun s : Finset (Sym2 V) ↦ P (s : Set (Sym2 V))),
        φ (s : Set (Sym2 V)) := by
  classical
  let s₀ := G.edgeFinset.powerset.filter fun s : Finset (Sym2 V) ↦ P (s : Set (Sym2 V))
  let eqv : {s : Finset (Sym2 V) // s ∈ s₀} ≃ {F : Set (Sym2 V) // P F} :=
    { toFun := fun s ↦ ⟨(s.val : Set (Sym2 V)), (Finset.mem_filter.mp s.property).2⟩
      invFun := fun F ↦ ⟨F.val.toFinset, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr fun _ hx ↦
          G.mem_edgeFinset.mpr (hP F.property (Set.mem_toFinset.mp hx)),
          by simpa [Set.coe_toFinset] using F.property⟩⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun F ↦ Subtype.ext F.val.coe_toFinset }
  let _ : Fintype {F : Set (Sym2 V) // P F} := Fintype.ofEquiv _ eqv
  rw [finsum_eq_sum_of_fintype, ← eqv.sum_comp, Finset.univ_eq_attach]
  exact Finset.sum_attach s₀ fun s ↦ φ (s : Set (Sym2 V))

private lemma natCard_connectedComponent_insert_of_mem_cycle {G : SimpleGraph V}
    {B : Set (Sym2 V)} {γ : G.SimpleCycle} {e₀ : Sym2 V} (he₀ : e₀ ∈ γ.edges)
    (hsub : (γ.edges : Set (Sym2 V)) \ {e₀} ⊆ B) :
    Nat.card (SimpleGraph.fromEdgeSet (insert e₀ B)).ConnectedComponent =
      Nat.card (SimpleGraph.fromEdgeSet B).ConnectedComponent := by
  induction e₀ with
  | mk x y =>
    obtain ⟨pG, _, _, hsub_pG⟩ := exists_isPath_subset_sdiff_of_mem_edges γ he₀
    have hreach_xy : (SimpleGraph.fromEdgeSet B).Reachable x y :=
      ⟨pG.transfer _ fun f hf ↦ (edgeSet_fromEdgeSet (s := B)).symm ▸
        ⟨hsub (hsub_pG f hf), γ.not_isDiag_of_mem_edges (hsub_pG f hf).1⟩⟩
    have hwalk : ∀ {a b : V}, (SimpleGraph.fromEdgeSet (insert s(x, y) B)).Walk a b →
        (SimpleGraph.fromEdgeSet B).Reachable a b := by
      intro a b q; induction q with
      | nil => exact Reachable.rfl
      | @cons u w _ huw _ ih =>
        rw [fromEdgeSet_insert_eq_sup_edge, sup_adj, edge_adj] at huw; refine Reachable.trans ?_ ih
        exact huw.elim (·.reachable) fun ⟨hp, _⟩ ↦
          hp.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hreach_xy) fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hreach_xy.symm
    exact Nat.card_congr
      { toFun := ConnectedComponent.lift (SimpleGraph.fromEdgeSet B).connectedComponentMk
          fun _ _ q _ ↦ ConnectedComponent.eq.mpr (hwalk q)
        invFun := ConnectedComponent.lift
          (SimpleGraph.fromEdgeSet (insert s(x, y) B)).connectedComponentMk fun _ _ q _ ↦
          ConnectedComponent.eq.mpr (Reachable.mono (fromEdgeSet_mono (Set.subset_insert _ _)) ⟨q⟩)
        left_inv := fun c ↦ c.ind fun _ ↦ rfl, right_inv := fun c ↦ c.ind fun _ ↦ rfl }

/-- **Whitney's Broken-Circuit Expansion of `chromaticPolynomial`**: on any finite vertex type `V`
and for any explicit linear order `ord` on `Sym2 V`, `G.chromaticPolynomial` equals
$\sum_{F \in \mathcal{F}_G(<)} (-1)^{|F|} X^{|V| - |F|}$. -/
theorem chromaticPolynomial_eq_finsum_isBrokenCircuitFree [Finite V] (G : SimpleGraph V)
    (ord : LinearOrder (Sym2 V)) :
    (PaperLib.Combinatorics.chromaticPolynomial G) = ∑ᶠ F : {F : Set
      (Sym2 V) // G.IsBrokenCircuitFree ord F},
      (-1 : Polynomial ℤ) ^ (F : Set (Sym2 V)).ncard *
        Polynomial.X ^ (Nat.card V - (F : Set (Sym2 V)).ncard) := by
  classical
  cases nonempty_fintype V
  let term (A : Finset (Sym2 V)) : Polynomial ℤ := (-1 : Polynomial ℤ) ^ A.card *
    Polynomial.X ^ Nat.card (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent
  let isBCF (A : Finset (Sym2 V)) : Prop := G.IsBrokenCircuitFree ord (A : Set (Sym2 V))
  rw [chromaticPolynomial_eq_sum_powerset_edgeFinset]
  change ∑ A ∈ G.edgeFinset.powerset, term A = _
  rw [← Finset.sum_filter_add_sum_filter_not G.edgeFinset.powerset isBCF]
  let bad := G.edgeFinset.powerset.filter fun A ↦ ¬ isBCF A
  have hbad_zero : ∑ A ∈ bad, term A = 0 := by
    let act (A : Finset (Sym2 V)) : Finset G.SimpleCycle :=
      G.allSimpleCycles.filter fun γ ↦ γ.edges.erase (cycleMaxEdge γ ord) ⊆ A
    let maxSet (A : Finset (Sym2 V)) : Finset (Sym2 V) := (act A).image (cycleMaxEdge · ord)
    have hmax_ne : ∀ A ∈ bad, (maxSet A).Nonempty := fun A hA ↦ by
      rcases Finset.mem_filter.mp hA with ⟨hApow, hnotBCF⟩; dsimp only [isBCF] at hnotBCF
      rw [isBrokenCircuitFree_iff_forall_not_isBrokenCircuit] at hnotBCF; push Not at hnotBCF
      obtain ⟨B, hB, hBA⟩ :=
        hnotBCF fun _ hx ↦ G.mem_edgeFinset.mp (Finset.mem_powerset.mp hApow hx)
      obtain ⟨γ, rfl⟩ := (isBrokenCircuit_iff_exists_maxEdge ord B).mp hB
      exact Finset.Nonempty.image ⟨γ, Finset.mem_filter.mpr
        ⟨mem_allSimpleCycles G γ, Finset.coe_subset.mp (by rwa [Finset.coe_erase])⟩⟩ _
    let eMin (A : Finset (Sym2 V)) (hA : A ∈ bad) : Sym2 V :=
      @Finset.min' (Sym2 V) ord (maxSet A) (hmax_ne A hA)
    let toggle (e : Sym2 V) (A : Finset (Sym2 V)) : Finset (Sym2 V) :=
      if e ∈ A then A.erase e else insert e A
    have htoggle_ne : ∀ e A, toggle e A ≠ A := fun e A h ↦ by
      by_cases hm : e ∈ A <;> simp [toggle, hm] at h
    have htoggle_invol : ∀ e A, toggle e (toggle e A) = A := fun e A ↦ by
      by_cases hm : e ∈ A <;> simp [toggle, hm]
    let g (A : Finset (Sym2 V)) (hA : A ∈ bad) : Finset (Sym2 V) := toggle (eMin A hA) A
    have hact_iff : ∀ A (hA : A ∈ bad) (γ : G.SimpleCycle),
        ord.le (cycleMaxEdge γ ord) (eMin A hA) → (γ ∈ act (g A hA) ↔ γ ∈ act A) :=
      fun A hA γ hle ↦ by
        have hnot : eMin A hA ∉ γ.edges.erase (cycleMaxEdge γ ord) := fun hm ↦
          ord_not_lt_of_ge ord hle
            (lt_cycleMaxEdge_of_ne γ ord (Finset.mem_erase.mp hm).2 (Finset.mem_erase.mp hm).1)
        simp only [act, Finset.mem_filter, mem_allSimpleCycles, true_and, g, toggle]
        refine ⟨fun h f hf ↦ ?_, fun h f hf ↦ ?_⟩ <;>
          (have hfe : f ≠ eMin A hA := fun heq ↦ hnot (heq ▸ hf))
        · split_ifs at h <;> [exact Finset.mem_of_mem_erase (h hf);
            exact (Finset.mem_insert.mp (h hf)).resolve_left hfe]
        · split_ifs <;> [exact Finset.mem_erase.mpr ⟨hfe, h hf⟩;
            exact Finset.mem_insert_of_mem (h hf)]
    have hmaxSet_iff : ∀ A (hA : A ∈ bad) (e : Sym2 V), ord.le e (eMin A hA) →
        (e ∈ maxSet (g A hA) ↔ e ∈ maxSet A) := fun A hA e hle ↦ by
      simp only [maxSet, Finset.mem_image]
      exact ⟨fun ⟨γ, hγ, hge⟩ ↦ ⟨γ, (hact_iff A hA γ (hge ▸ hle)).mp hγ, hge⟩,
        fun ⟨γ, hγ, hge⟩ ↦ ⟨γ, (hact_iff A hA γ (hge ▸ hle)).mpr hγ, hge⟩⟩
    have hg_mem : ∀ A (hA : A ∈ bad), g A hA ∈ bad := fun A hA ↦ by
      have hApow : A ⊆ G.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      obtain ⟨γ, hγ, hge⟩ : ∃ γ ∈ act A, cycleMaxEdge γ ord = eMin A hA :=
        Finset.mem_image.mp (@Finset.min'_mem _ ord (maxSet A) (hmax_ne A hA))
      have he₀G : eMin A hA ∈ G.edgeFinset :=
        G.mem_edgeFinset.mpr (hge ▸ γ.edges_subset_edgeSet (cycleMaxEdge_mem γ ord))
      have hgpow : g A hA ∈ G.edgeFinset.powerset := by
        rw [Finset.mem_powerset]; dsimp only [g, toggle]; split_ifs
        · exact (Finset.erase_subset _ _).trans hApow
        · exact Finset.insert_subset he₀G hApow
      refine Finset.mem_filter.mpr ⟨hgpow, fun hBCF ↦ ?_⟩
      have hγ_g : γ ∈ act (g A hA) :=
        (hact_iff A hA γ (hge ▸ @le_refl _ ord.toPreorder _)).mpr hγ
      have hsub : ((γ.edges : Set (Sym2 V)) \ {cycleMaxEdge γ ord}) ⊆ (g A hA : Set (Sym2 V)) := by
        rw [← Finset.coe_erase]; exact Finset.coe_subset.mpr (Finset.mem_filter.mp hγ_g).2
      exact ((isBrokenCircuitFree_iff_forall_not_isBrokenCircuit G ord _).mp hBCF).2
        ((isBrokenCircuit_iff_exists_maxEdge ord _).mpr ⟨γ, rfl⟩) hsub
    have heMin_eq : ∀ A (hA : A ∈ bad), eMin (g A hA) (hg_mem A hA) = eMin A hA := fun A hA ↦ by
      have hm₁ : eMin A hA ∈ maxSet (g A hA) :=
        (hmaxSet_iff A hA _ (@le_refl _ ord.toPreorder _)).mpr
          (@Finset.min'_mem _ ord (maxSet A) (hmax_ne A hA))
      have hle₁ : ord.le (eMin (g A hA) (hg_mem A hA)) (eMin A hA) :=
        @Finset.min'_le _ ord (maxSet (g A hA)) _ hm₁
      have hm₂ : eMin (g A hA) (hg_mem A hA) ∈ maxSet A :=
        (hmaxSet_iff A hA _ hle₁).mp (@Finset.min'_mem _ ord (maxSet (g A hA)) _)
      exact ord_le_antisymm ord hle₁ (@Finset.min'_le _ ord (maxSet A) _ hm₂)
    refine Finset.sum_involution g (fun A hA ↦ ?_) (fun A hA _ ↦ htoggle_ne (eMin A hA) A)
      hg_mem fun A hA ↦ ?_
    · let e₀ := eMin A hA; let B := A.erase e₀
      obtain ⟨γ, hγ, hge⟩ : ∃ γ ∈ act A, cycleMaxEdge γ ord = e₀ :=
        Finset.mem_image.mp (@Finset.min'_mem _ ord (maxSet A) (hmax_ne A hA))
      have hsubB : ((γ.edges : Set (Sym2 V)) \ {e₀}) ⊆ (B : Set (Sym2 V)) := by
        rw [← hge, ← Finset.coe_erase]; exact Finset.coe_subset.mpr fun _ hf ↦ Finset.mem_erase.mpr
          ⟨hge ▸ (Finset.mem_erase.mp hf).1, (Finset.mem_filter.mp hγ).2 hf⟩
      have hcc : Nat.card (SimpleGraph.fromEdgeSet
            ((insert e₀ B : Finset (Sym2 V)) : Set (Sym2 V))).ConnectedComponent =
          Nat.card (SimpleGraph.fromEdgeSet (B : Set (Sym2 V))).ConnectedComponent := by
        rw [Finset.coe_insert]
        exact natCard_connectedComponent_insert_of_mem_cycle (hge ▸ cycleMaxEdge_mem γ ord) hsubB
      have hcancel : term (insert e₀ B) + term B = 0 := by
        dsimp only [term]
        rw [Finset.card_insert_of_notMem (Finset.notMem_erase e₀ A), hcc, pow_succ]; ring
      change term A + term (toggle e₀ A) = 0; by_cases hm : e₀ ∈ A
      · rw [show toggle e₀ A = B by dsimp only [toggle, B]; simp [hm], ← Finset.insert_erase hm]
        exact hcancel
      · have hBA : B = A := Finset.erase_eq_of_notMem hm
        rw [show toggle e₀ A = insert e₀ B by dsimp only [toggle]; simp [hm, hBA], ← hBA, add_comm]
        exact hcancel
    · change toggle (eMin (g A hA) (hg_mem A hA)) (toggle (eMin A hA) A) = A
      rw [heMin_eq A hA, htoggle_invol]
  change (∑ A ∈ G.edgeFinset.powerset.filter isBCF, term A) + (∑ A ∈ bad, term A) = _
  rw [hbad_zero, add_zero, finsum_subtype_edgeSet_eq_sum G (fun h ↦ h.subset_edgeSet)
    (fun F ↦ (-1 : Polynomial ℤ) ^ F.ncard * Polynomial.X ^ (Nat.card V - F.ncard))]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hcc := (Finset.mem_filter.mp hs).2.ncard_add_card_connectedComponent
  rw [Set.ncard_coe_finset] at hcc; dsimp only [term]; rw [Set.ncard_coe_finset, show Nat.card
    (SimpleGraph.fromEdgeSet (s : Set (Sym2 V))).ConnectedComponent = Nat.card V - s.card by omega]

/-- Coefficient `[X^k]` of `G.bcfPolynomial ord` counts `k`-edge BCF forests of `(G, ord)`. -/
theorem coeff_bcfPolynomial [Finite V] (G : SimpleGraph V) (ord : LinearOrder (Sym2 V)) (k : ℕ) :
    (G.bcfPolynomial ord).coeff k =
      ({F : Set (Sym2 V) | G.IsBrokenCircuitFree ord F ∧ F.ncard = k}.ncard : ℤ) := by
  classical
  cases nonempty_fintype V
  rw [bcfPolynomial_def, finsum_subtype_edgeSet_eq_sum G (fun h ↦ h.subset_edgeSet)
    (fun F ↦ Polynomial.X ^ F.ncard), Polynomial.finsetSum_coeff]
  let good := G.edgeFinset.powerset.filter fun s : Finset (Sym2 V) ↦ G.IsBrokenCircuitFree ord ↑s
  simp_rw [Set.ncard_coe_finset, Polynomial.coeff_X_pow, eq_comm (a := k)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_one]
  let target := {F : Set (Sym2 V) | G.IsBrokenCircuitFree ord F ∧ F.ncard = k}
  have heq_set : target = (fun s : Finset (Sym2 V) ↦ (s : Set (Sym2 V))) ''
      (good.filter fun F ↦ F.card = k : Set (Finset (Sym2 V))) := by
    ext F; simp only [target, good, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun ⟨hBCF, hc⟩ ↦ ⟨F.toFinset, ⟨⟨fun e he ↦ G.mem_edgeFinset.mpr
      (hBCF.subset_edgeSet (Set.mem_toFinset.mp he)), by simpa [Set.coe_toFinset] using hBCF⟩,
        by rw [← Set.ncard_coe_finset, Set.coe_toFinset, hc]⟩, Set.coe_toFinset F⟩, ?_⟩
    rintro ⟨s, ⟨⟨_, hBCF⟩, hc⟩, rfl⟩; exact ⟨hBCF, by rw [Set.ncard_coe_finset, hc]⟩
  change _ = (target.ncard : ℤ)
  rw [heq_set, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]

/-- Signed coefficient interpretation of `G.chromaticPolynomial` via `k`-edge BCF forests. -/
theorem coeff_chromaticPolynomial_eq_signed_ncard_bcf [Finite V] (G : SimpleGraph V)
    (ord : LinearOrder (Sym2 V)) {k : ℕ} (hk : k ≤ Nat.card V) :
    (PaperLib.Combinatorics.chromaticPolynomial G).coeff (Nat.card V - k) = (-1 : ℤ) ^ k *
      ({F : Set (Sym2 V) | G.IsBrokenCircuitFree ord F ∧ F.ncard = k}.ncard : ℤ) := by
  classical
  cases nonempty_fintype V
  rw [G.chromaticPolynomial_eq_finsum_isBrokenCircuitFree ord,
    finsum_subtype_edgeSet_eq_sum G (fun h ↦ h.subset_edgeSet)
      (fun F ↦ (-1 : Polynomial ℤ) ^ F.ncard * Polynomial.X ^ (Nat.card V - F.ncard)),
    Polynomial.finsetSum_coeff, ← G.coeff_bcfPolynomial ord k, bcfPolynomial_def,
    finsum_subtype_edgeSet_eq_sum G (fun h ↦ h.subset_edgeSet) (fun F ↦ Polynomial.X ^ F.ncard),
    Polynomial.finsetSum_coeff, Finset.mul_sum]; refine Finset.sum_congr rfl fun F hF ↦ ?_
  have hle : (F : Set (Sym2 V)).ncard ≤ Nat.card V := (Finset.mem_filter.mp hF).2.ncard_le_card
  rw [show (-1 : Polynomial ℤ) ^ (F : Set (Sym2 V)).ncard =
      Polynomial.C ((-1 : ℤ) ^ (F : Set (Sym2 V)).ncard) by simp,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
  split_ifs with h1 h2 h2 <;> [rw [show (F : Set (Sym2 V)).ncard = k by omega, mul_one]; omega;
    omega; ring]

/-- **Whitney's Broken-Circuit Theorem**: for every finite vertex type `V` and every edge linear
order `ord : LinearOrder (Sym2 V)`, `G.bcfPolynomial ord = G.forestPolynomial`. -/
theorem bcfPolynomial_eq_forestPolynomial [Finite V] (G : SimpleGraph V)
    (ord : LinearOrder (Sym2 V)) : G.bcfPolynomial ord = G.forestPolynomial := by
  ext k; by_cases hk : k ≤ Nat.card V
  · rw [G.coeff_forestPolynomial hk, G.coeff_chromaticPolynomial_eq_signed_ncard_bcf ord hk,
      ← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow ⟨k, by ring⟩, one_mul,
      G.coeff_bcfPolynomial ord k]
  · rw [G.coeff_forestPolynomial_of_gt (by omega), G.coeff_bcfPolynomial ord k]
    have hempty : {F : Set (Sym2 V) | G.IsBrokenCircuitFree ord F ∧ F.ncard = k} = ∅ := by
      ext F; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hBCF _; have := hBCF.ncard_le_card; omega
    rw [hempty, Set.ncard_empty, Nat.cast_zero]

/-- Coefficient `[X^k]` of `G.forestPolynomial` counts `k`-edge BCF forests of `(G, ord)`. -/
theorem coeff_forestPolynomial_eq_ncard_bcf [Finite V] (G : SimpleGraph V)
    (ord : LinearOrder (Sym2 V)) (k : ℕ) : G.forestPolynomial.coeff k =
      ({F : Set (Sym2 V) | G.IsBrokenCircuitFree ord F ∧ F.ncard = k}.ncard : ℤ) := by
  rw [← G.bcfPolynomial_eq_forestPolynomial ord, G.coeff_bcfPolynomial ord k]

/-- Every coefficient of `G.forestPolynomial` is nonnegative. -/
theorem coeff_forestPolynomial_nonneg [Finite V] (G : SimpleGraph V) (k : ℕ) :
    0 ≤ G.forestPolynomial.coeff k := by
  classical
  cases nonempty_fintype V
  let linV : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  rw [G.coeff_forestPolynomial_eq_ncard_bcf (@edgeLexLinearOrder V linV) k]; exact Nat.cast_nonneg _

/-- Order-independence of broken-circuit-free forest counts across linear orders `ord₁, ord₂`. -/
theorem ncard_isBrokenCircuitFree_eq [Finite V] (G : SimpleGraph V)
    (ord₁ ord₂ : LinearOrder (Sym2 V)) (k : ℕ) :
    {F : Set (Sym2 V) | G.IsBrokenCircuitFree ord₁ F ∧ F.ncard = k}.ncard =
      {F : Set (Sym2 V) | G.IsBrokenCircuitFree ord₂ F ∧ F.ncard = k}.ncard :=
  Nat.cast_injective (R := ℤ) <| (G.coeff_forestPolynomial_eq_ncard_bcf ord₁ k).symm.trans
    (G.coeff_forestPolynomial_eq_ncard_bcf ord₂ k)

/-- Reciprocal field evaluation of `G.chromaticPolynomial` in terms of `G.bcfPolynomial ord`. -/
theorem aeval_chromaticPolynomial_eq_pow_mul_bcfPolynomial {K : Type*} [Finite V] [Field K]
    (G : SimpleGraph V) (ord : LinearOrder (Sym2 V)) {x : K} (hx : x ≠ 0) :
    Polynomial.aeval x (PaperLib.Combinatorics.chromaticPolynomial G) =
      x ^ Nat.card V * Polynomial.aeval (-1 / x) (G.bcfPolynomial ord) := by
  rw [G.bcfPolynomial_eq_forestPolynomial ord,
    G.aeval_chromaticPolynomial_eq_pow_mul_forestPolynomial hx]

/-- **Smallest-Edge Contraction BCF Sum Identity** on `G.contractEdge e₀`. -/
theorem forestPolynomial_contractEdge_eq_finsum_isBrokenCircuitFree_mem [Finite V]
    (G : SimpleGraph V) (ord : LinearOrder (Sym2 V)) {e₀ : Sym2 V} (he₀ : e₀ ∈ G.edgeSet)
    (hmin : ∀ f ∈ G.edgeSet, ord.le e₀ f) : (G.contractEdge e₀).forestPolynomial =
      ∑ᶠ F : {F : Set (Sym2 V) // G.IsBrokenCircuitFree ord F ∧ e₀ ∈ (F : Set (Sym2 V))},
        Polynomial.X ^ ((F : Set (Sym2 V)).ncard - 1) := by
  classical
  cases nonempty_fintype V
  let isBCF (s : Finset (Sym2 V)) : Prop := G.IsBrokenCircuitFree ord (s : Set (Sym2 V))
  have hsplit_bcf : G.bcfPolynomial ord = (G.deleteEdges {e₀}).bcfPolynomial ord +
      Polynomial.X * ∑ᶠ F : {F : Set (Sym2 V) // G.IsBrokenCircuitFree ord F ∧
        e₀ ∈ (F : Set (Sym2 V))}, Polynomial.X ^ ((F : Set (Sym2 V)).ncard - 1) := by
    rw [bcfPolynomial_def, finsum_subtype_edgeSet_eq_sum G (fun h ↦ h.subset_edgeSet)
      (fun F ↦ Polynomial.X ^ F.ncard),
      ← Finset.sum_filter_add_sum_filter_not _ (fun F : Finset (Sym2 V) ↦ e₀ ∉ F)]; congr 1
    · rw [bcfPolynomial_def, finsum_subtype_edgeSet_eq_sum (G.deleteEdges {e₀})
        (fun h ↦ h.subset_edgeSet) (fun F ↦ Polynomial.X ^ F.ncard)]
      congr 1; ext F; simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun ⟨⟨hsub, hBCF⟩, hnot⟩ ↦ ⟨fun f hf ↦ ?_,
        (isBrokenCircuitFree_iff_deleteEdges_of_min hmin (by simpa using hnot)).mp hBCF⟩,
        fun ⟨hsub, hBCF⟩ ↦ ?_⟩
      · rw [mem_edgeFinset, edgeSet_deleteEdges]
        exact ⟨G.mem_edgeFinset.mp (hsub hf), fun hfe ↦ hnot (Set.mem_singleton_iff.mp hfe ▸ hf)⟩
      · have hnot : e₀ ∉ F := fun hm ↦
          (edgeSet_deleteEdges (s := {e₀}) ▸ (G.deleteEdges {e₀}).mem_edgeFinset.mp (hsub hm)).2 rfl
        exact ⟨⟨fun f hf ↦ G.mem_edgeFinset.mpr
          (edgeSet_deleteEdges (s := {e₀}) ▸ (G.deleteEdges {e₀}).mem_edgeFinset.mp (hsub hf)).1,
          (isBrokenCircuitFree_iff_deleteEdges_of_min hmin (by simpa using hnot)).mpr hBCF⟩, hnot⟩
    · rw [finsum_subtype_edgeSet_eq_sum G (P := fun F ↦ G.IsBrokenCircuitFree ord F ∧ e₀ ∈ F)
        (fun h ↦ h.1.subset_edgeSet) (fun F ↦ Polynomial.X ^ (F.ncard - 1)), Finset.mul_sum]
      have hfilt_eq : (G.edgeFinset.powerset.filter isBCF).filter (fun F ↦ ¬ e₀ ∉ F) =
          G.edgeFinset.powerset.filter (fun s : Finset (Sym2 V) ↦
            G.IsBrokenCircuitFree ord (s : Set (Sym2 V)) ∧ e₀ ∈ (s : Set (Sym2 V))) := by
        ext s; simp [isBCF, and_assoc]
      rw [hfilt_eq]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [← pow_succ', Nat.sub_add_cancel
        (Set.ncard_coe_finset s ▸ Finset.one_le_card.mpr ⟨e₀, (Finset.mem_filter.mp hs).2.2⟩)]
  rw [G.bcfPolynomial_eq_forestPolynomial ord,
    (G.deleteEdges {e₀}).bcfPolynomial_eq_forestPolynomial ord,
    G.forestPolynomial_eq_deleteEdges_add_X_mul_contractEdge he₀] at hsplit_bcf
  exact mul_left_cancel₀ Polynomial.X_ne_zero (add_left_cancel hsplit_bcf)
end WhitneyBrokenCircuit

section Witnesses
private lemma isBrokenCircuitFree_singleton {V : Type*} {G : SimpleGraph V}
    {ord : LinearOrder (Sym2 V)} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    G.IsBrokenCircuitFree ord {e} := by
  rw [isBrokenCircuitFree_iff_forall_not_isBrokenCircuit]
  refine ⟨Set.singleton_subset_iff.mpr he, fun B hB hBsub ↦ ?_⟩
  have h2 := hB.two_le_ncard; have hle := Set.ncard_le_ncard hBsub
  rw [Set.ncard_singleton] at hle; omega

private lemma lex_le_of_forall {n : ℕ} {G : SimpleGraph (Fin n)} {e : Sym2 (Fin n)}
    (h : ∀ a b : Fin n, G.Adj a b → (edgeLexLinearOrder (Fin n)).le s(a, b) e) :
    ∀ f ∈ G.edgeSet, (edgeLexLinearOrder (Fin n)).le f e := by
  intro f hf; induction f with | mk a b => exact h a b (G.mem_edgeSet.mp hf)

/-- `{s(0, 1), s(0, 2)}` is a broken circuit of `completeGraph (Fin 3)`. -/
theorem isBrokenCircuit_completeGraph_fin_three :
    (completeGraph (Fin 3)).IsBrokenCircuit (edgeLexLinearOrder (Fin 3))
      {s((0 : Fin 3), 1), s((0 : Fin 3), 2)} := by
  let p : (completeGraph (Fin 3)).Walk 1 2 :=
    Walk.cons' 1 0 2 (by decide) (Walk.cons' 0 2 2 (by decide) .nil)
  have hp : p.IsPath := by rw [Walk.isPath_def]; decide
  have hnot : s((1 : Fin 3), 2) ∉ p.edges := by decide
  let γ := cycleOfIsPath (by decide : (completeGraph (Fin 3)).Adj 1 2) hp hnot
  refine ⟨γ, s(1, 2), (mem_edges_cycleOfIsPath_iff _ hp hnot _).mpr (Or.inl rfl),
    fun f hf ↦ lex_le_of_forall (by decide) f (γ.edges_subset_edgeSet hf), ?_⟩
  ext e; induction e with | mk a b => fin_cases a <;> fin_cases b <;> simp [γ, p]

/-- `{s(0, 1), s(1, 2)}` is a BCF spanning tree of `completeGraph (Fin 3)`. -/
theorem isBrokenCircuitFree_completeGraph_fin_three :
    (completeGraph (Fin 3)).IsBrokenCircuitFree (edgeLexLinearOrder (Fin 3))
      {s((0 : Fin 3), 1), s((1 : Fin 3), 2)} := by
  rw [Set.pair_comm, isBrokenCircuitFree_insert_iff_of_max (by rw [mem_edgeSet]; decide)
    (lex_le_of_forall (by decide))]
  exact isBrokenCircuitFree_singleton (by rw [mem_edgeSet]; decide)

/-- `{s(0, 1), s(1, 2)}` is not a broken circuit of `completeGraph (Fin 3)`. -/
theorem not_isBrokenCircuit_completeGraph_fin_three :
    ¬ (completeGraph (Fin 3)).IsBrokenCircuit (edgeLexLinearOrder (Fin 3))
      {s((0 : Fin 3), 1), s((1 : Fin 3), 2)} :=
  fun hB ↦ ((isBrokenCircuitFree_iff_forall_not_isBrokenCircuit _ _ _).mp
    isBrokenCircuitFree_completeGraph_fin_three).2 hB Set.Subset.rfl

/-- `{s(0, 1), s(0, 2)}` is not broken-circuit-free in `completeGraph (Fin 3)`. -/
theorem not_isBrokenCircuitFree_completeGraph_fin_three :
    ¬ (completeGraph (Fin 3)).IsBrokenCircuitFree (edgeLexLinearOrder (Fin 3))
      {s((0 : Fin 3), 1), s((0 : Fin 3), 2)} :=
  fun hBCF ↦ ((isBrokenCircuitFree_iff_forall_not_isBrokenCircuit _ _ _).mp hBCF).2
    isBrokenCircuit_completeGraph_fin_three Set.Subset.rfl

/-- Broken-circuit polynomial of `completeGraph (Fin 3)` equals $1 + 3X + 2X^2$. -/
theorem bcfPolynomial_completeGraph_fin_three :
    (completeGraph (Fin 3)).bcfPolynomial (edgeLexLinearOrder (Fin 3)) =
      1 + 3 * Polynomial.X + 2 * Polynomial.X ^ 2 := by
  rw [bcfPolynomial_eq_forestPolynomial, forestPolynomial_completeGraph_fin_three]

/-- `{s(0, 1), s(0, 3), s(1, 2)}` is a broken circuit of `cycleGraph 4`. -/
theorem isBrokenCircuit_cycleGraph_four :
    (cycleGraph 4).IsBrokenCircuit (edgeLexLinearOrder (Fin 4))
      {s((0 : Fin 4), 1), s((0 : Fin 4), 3), s((1 : Fin 4), 2)} := by
  let p : (cycleGraph 4).Walk 2 3 :=
    Walk.cons' 2 1 3 (by decide) (Walk.cons' 1 0 3 (by decide) (Walk.cons' 0 3 3 (by decide) .nil))
  have hp : p.IsPath := by rw [Walk.isPath_def]; decide
  have hnot : s((2 : Fin 4), 3) ∉ p.edges := by decide
  let γ := cycleOfIsPath (by decide : (cycleGraph 4).Adj 2 3) hp hnot
  refine ⟨γ, s(2, 3), (mem_edges_cycleOfIsPath_iff _ hp hnot _).mpr (Or.inl rfl),
    fun f hf ↦ lex_le_of_forall (by decide) f (γ.edges_subset_edgeSet hf), ?_⟩
  ext e; induction e with | mk a b => fin_cases a <;> fin_cases b <;> simp [γ, p]

/-- `{s(0, 1), s(1, 2), s(2, 3)}` is a BCF spanning path of `cycleGraph 4`. -/
theorem isBrokenCircuitFree_cycleGraph_four :
    (cycleGraph 4).IsBrokenCircuitFree (edgeLexLinearOrder (Fin 4))
      {s((0 : Fin 4), 1), s((1 : Fin 4), 2), s((2 : Fin 4), 3)} := by
  have hset : ({s((0 : Fin 4), 1), s((1 : Fin 4), 2), s((2 : Fin 4), 3)} : Set (Sym2 (Fin 4))) =
      insert s((2 : Fin 4), 3) {s((0 : Fin 4), 1), s((1 : Fin 4), 2)} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [hset, isBrokenCircuitFree_insert_iff_of_max (by rw [mem_edgeSet]; decide)
    (lex_le_of_forall (by decide)), isBrokenCircuitFree_iff_deleteEdges_of_max (u := 2) (v := 3)
    (by decide) (lex_le_of_forall (by decide)) (by simp)]
  refine ⟨?_, fun ⟨q⟩ ↦ ?_⟩
  · rw [Set.pair_comm, isBrokenCircuitFree_insert_iff_of_max
      (by rw [edgeSet_deleteEdges]; exact ⟨(cycleGraph 4).mem_edgeSet.mpr (by decide), by simp⟩)
      (lex_le_of_forall (by decide))]
    exact isBrokenCircuitFree_singleton
      (by rw [edgeSet_deleteEdges]; exact ⟨(cycleGraph 4).mem_edgeSet.mpr (by decide), by simp⟩)
  · have hinv : ∀ a b : Fin 4,
        (SimpleGraph.fromEdgeSet ({s((0 : Fin 4), 1), s((1 : Fin 4), 2)} :
          Set (Sym2 (Fin 4)))).Walk a b → (a = 3 ↔ b = 3) := by
      intro a b r; induction r with
      | nil => exact Iff.rfl
      | @cons x y _ hxy _ ih =>
        rw [fromEdgeSet_adj] at hxy
        exact (by fin_cases x <;> fin_cases y <;> simp_all : x = 3 ↔ y = 3).trans ih
    exact absurd ((hinv 2 3 q).mpr rfl) (by decide)

/-- `{s(0, 1), s(1, 2), s(2, 3)}` is not a broken circuit of `cycleGraph 4`. -/
theorem not_isBrokenCircuit_cycleGraph_four :
    ¬ (cycleGraph 4).IsBrokenCircuit (edgeLexLinearOrder (Fin 4))
      {s((0 : Fin 4), 1), s((1 : Fin 4), 2), s((2 : Fin 4), 3)} :=
  fun hB ↦ ((isBrokenCircuitFree_iff_forall_not_isBrokenCircuit _ _ _).mp
    isBrokenCircuitFree_cycleGraph_four).2 hB Set.Subset.rfl

/-- `{s(0, 1), s(0, 3), s(1, 2)}` is not broken-circuit-free in `cycleGraph 4`. -/
theorem not_isBrokenCircuitFree_cycleGraph_four :
    ¬ (cycleGraph 4).IsBrokenCircuitFree (edgeLexLinearOrder (Fin 4))
      {s((0 : Fin 4), 1), s((0 : Fin 4), 3), s((1 : Fin 4), 2)} :=
  fun hBCF ↦ ((isBrokenCircuitFree_iff_forall_not_isBrokenCircuit _ _ _).mp hBCF).2
    isBrokenCircuit_cycleGraph_four Set.Subset.rfl

/-- Broken-circuit polynomial of `cycleGraph 4` equals $1 + 4X + 6X^2 + 3X^3$. -/
theorem bcfPolynomial_cycleGraph_four :
    (cycleGraph 4).bcfPolynomial (edgeLexLinearOrder (Fin 4)) =
      1 + 4 * Polynomial.X + 6 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 := by
  rw [bcfPolynomial_eq_forestPolynomial, forestPolynomial_cycleGraph_four]
end Witnesses
end SimpleGraph
