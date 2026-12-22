module

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import PaperLib.Combinatorics.InternalPartition.Basic
public import PaperLib.Combinatorics.SimpleGraph.QuasiBisection.Basic
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Bridgeless Graphs, Monochromatic Component Bounds, and the Ban–Linial Conjecture

This module develops bridgeless simple graphs, exact (balanced) vertex bisections, monochromatic
connected-component cardinality bounds, $k$-bisections, and bridges to
`PaperLib.SimpleGraph.HasTwoBisection` and `PaperLib.SimpleGraph.BanLinialConjecture` under
standard Lean axioms (Ban and Linial, *J. Graph Theory* 83(1) (2016), 5–18; Esperet, Mazzuoccolo,
and Tarsi, *J. Graph Theory* 86(2) (2017), 149–158).

## Main declarations

- `SimpleGraph.IsBridgeless`, `SimpleGraph.isBridgeless_iff_forall_adj`,
  `SimpleGraph.Preconnected.isBridgeless_iff_forall`, `SimpleGraph.Iso.isBridgeless_iff`,
  `SimpleGraph.IsBridgeless.bot_boxProd`: bridgeless graphs and invariance properties.
- `SimpleGraph.IsExactBisection`, `SimpleGraph.isBisection_iff_isExactBisection_of_even_card`,
  `SimpleGraph.IsRegularOfDegree.even_card_of_odd_degree`: exact bisections and odd-regular parity.
- `SimpleGraph.HasComponentCardLe`, `SimpleGraph.hasComponentCardLe_two_iff`,
  `SimpleGraph.IsKBisection`, `SimpleGraph.HasKBisection`, `SimpleGraph.IsBalancedColoring`,
  `SimpleGraph.IsMonochromaticBounded`, `SimpleGraph.hasKBisection_iff_exists_coloring`,
  `SimpleGraph.hasKBisection_two_iff_exists_coloring`,
  `SimpleGraph.hasKBisection_two_iff_hasTwoBisection`: monochromatic component bounds, the
  finiteness-free degree-$1$ characterization at $k = 2$, the $2$-coloring equivalence, and the
  bridge to `PaperLib.SimpleGraph.HasTwoBisection`.
- `SimpleGraph.petersenGraph_connected`, `SimpleGraph.isBridgeless_petersenGraph`,
  `SimpleGraph.card_filter_true_eq_four_or_six_of_petersenGraph`,
  `SimpleGraph.not_hasKBisection_two_petersenGraph`,
  `SimpleGraph.banLinialConjecture_iff_fintype`,
  `SimpleGraph.hasKBisection_two_completeBipartiteGraph_fin_three`,
  `SimpleGraph.not_hasKBisection_two_bot_boxProd_petersenGraph`: Petersen graph properties, the
  `IsBridgeless`/`HasKBisection 2` reformulation of `PaperLib.SimpleGraph.BanLinialConjecture`,
  $K_{3,3}$ witness, and $3$-copy Petersen connectedness sharpness.

## References

* Jean Paul Zerafa, *Ban–Linial's Conjecture and treelike snarks*, arXiv:2102.07667 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

section Bridgeless

variable {V V' : Type*}

/-- A simple graph `G` is *bridgeless* if none of its edges is a bridge of `G`. -/
def IsBridgeless (G : SimpleGraph V) : Prop := ∀ e ∈ G.edgeSet, ¬ G.IsBridge e

theorem isBridgeless_def (G : SimpleGraph V) :
    G.IsBridgeless = ∀ e ∈ G.edgeSet, ¬ G.IsBridge e := by rfl

@[simp, grind =] theorem isBridgeless_iff {G : SimpleGraph V} :
    G.IsBridgeless ↔ ∀ e ∈ G.edgeSet, ¬ G.IsBridge e := by rfl

/-- Vertex-pair adjacency characterization of `SimpleGraph.IsBridgeless`. -/
theorem isBridgeless_iff_forall_adj {G : SimpleGraph V} :
    G.IsBridgeless ↔ ∀ u v : V, G.Adj u v → ¬ G.IsBridge s(u, v) :=
  ⟨fun h u v hadj ↦ h s(u, v) (G.mem_edgeSet.mpr hadj),
    fun h e he ↦ Sym2.ind (fun u v huv ↦ h u v (G.mem_edgeSet.mp huv)) e he⟩

/-- On a preconnected graph, `SimpleGraph.IsBridgeless` is equivalent to `¬ G.IsBridge e` for
every unordered pair `e : Sym2 V`. -/
theorem Preconnected.isBridgeless_iff_forall {G : SimpleGraph V} (hG : G.Preconnected) :
    G.IsBridgeless ↔ ∀ e : Sym2 V, ¬ G.IsBridge e := by
  refine ⟨fun h e ↦ Sym2.ind (fun u v ↦ ?_) e, fun h e _ ↦ h e⟩
  by_cases hadj : G.Adj u v
  · exact h s(u, v) (G.mem_edgeSet.mpr hadj)
  · rw [isBridge_iff]; obtain ⟨p⟩ := hG u v
    refine not_not_intro ⟨p.transfer _ fun e' he' ↦ ?_⟩
    rw [edgeSet_deleteEdges]
    exact ⟨p.edges_subset_edgeSet he', fun hm ↦
      hadj (G.mem_edgeSet.mp (Set.mem_singleton_iff.mp hm ▸ p.edges_subset_edgeSet he'))⟩

/-- On a connected graph, `SimpleGraph.IsBridgeless` is equivalent to `¬ G.IsBridge e` for all
`e : Sym2 V`. -/
theorem Connected.isBridgeless_iff_forall {G : SimpleGraph V} (hG : G.Connected) :
    G.IsBridgeless ↔ ∀ e : Sym2 V, ¬ G.IsBridge e := hG.preconnected.isBridgeless_iff_forall

private lemma isBridgeless_of_iso {G : SimpleGraph V} {H : SimpleGraph V'} (e : G ≃g H)
    (hG : G.IsBridgeless) : H.IsBridgeless := by
  rw [isBridgeless_iff_forall_adj] at hG ⊢
  intro u' v' hadj'
  have hnb := hG (e.symm u') (e.symm v') (e.symm.map_adj_iff.mpr hadj')
  rw [isBridge_iff, reachable_deleteEdges_iff_exists_walk, not_not] at hnb ⊢
  obtain ⟨p, hp⟩ := hnb
  refine ⟨(p.map e.toHom).copy (e.apply_symm_apply u') (e.apply_symm_apply v'), fun hmem ↦ hp ?_⟩
  rw [Walk.edges_copy] at hmem; simp only [Walk.edges_map, List.mem_map] at hmem
  obtain ⟨e', he', heq⟩ := hmem
  have htarget : Sym2.map e s(e.symm u', e.symm v') = s(u', v') := by simp
  exact Sym2.map.injective e.injective (heq.trans htarget.symm) ▸ he'

/-- Graph isomorphisms preserve `SimpleGraph.IsBridgeless`. -/
theorem Iso.isBridgeless_iff {G : SimpleGraph V} {H : SimpleGraph V'} (e : G ≃g H) :
    G.IsBridgeless ↔ H.IsBridgeless := ⟨isBridgeless_of_iso e, isBridgeless_of_iso e.symm⟩

/-- Taking disjoint copies `(⊥ : SimpleGraph ι) □ G` preserves `SimpleGraph.IsBridgeless`. -/
theorem IsBridgeless.bot_boxProd {ι : Type*} {G : SimpleGraph V} (hG : G.IsBridgeless) :
    ((⊥ : SimpleGraph ι) □ G).IsBridgeless := by
  rw [isBridgeless_iff_forall_adj] at hG ⊢
  rintro ⟨i, u⟩ ⟨j, v⟩ hadj
  simp only [boxProd_adj, bot_adj, false_and, false_or] at hadj; rcases hadj with ⟨hadj, rfl⟩
  have hnb := hG u v hadj
  rw [isBridge_iff, reachable_deleteEdges_iff_exists_walk, not_not] at hnb ⊢
  obtain ⟨p, hp⟩ := hnb
  let φ : G →g ((⊥ : SimpleGraph ι) □ G) := (boxProdRight (⊥ : SimpleGraph ι) G i).toHom
  refine ⟨p.map φ, fun hmem ↦ hp ?_⟩
  obtain ⟨e', he', heq⟩ := List.mem_map.mp (p.edges_map φ ▸ hmem)
  have htarget : Sym2.map φ s(u, v) = s((i, u), (i, v)) := by simp [φ]
  exact Sym2.map.injective (fun _ _ h ↦ congrArg Prod.snd h : Function.Injective φ)
    (heq.trans htarget.symm) ▸ he'

private lemma not_isBridge_of_four_cycle {G : SimpleGraph V} {u a b v : V}
    (hua : G.Adj u a) (hab : G.Adj a b) (hbv : G.Adj b v) (hav : a ≠ v) (hbu : b ≠ u) :
    ¬ G.IsBridge s(u, v) := by
  rw [isBridge_iff, reachable_deleteEdges_iff_exists_walk, not_not]
  refine ⟨Walk.cons hua (Walk.cons hab (Walk.cons hbv Walk.nil)), ?_⟩
  simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
  rintro (h | h | h) <;> simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
  · rcases h with ⟨-, rfl⟩ | ⟨rfl, rfl⟩; exacts [hav rfl, hua.ne rfl]
  · rcases h with ⟨rfl, -⟩ | ⟨-, rfl⟩; exacts [hua.ne rfl, hav rfl]
  · rcases h with ⟨rfl, -⟩ | ⟨rfl, rfl⟩; exacts [hbu rfl, hbv.ne rfl]

private lemma not_isBridge_of_five_cycle {G : SimpleGraph V} {u a b c v : V}
    (hua : G.Adj u a) (hab : G.Adj a b) (hbc : G.Adj b c) (hcv : G.Adj c v)
    (hav : a ≠ v) (hbu : b ≠ u) (hcu : c ≠ u) : ¬ G.IsBridge s(u, v) := by
  rw [isBridge_iff, reachable_deleteEdges_iff_exists_walk, not_not]
  refine ⟨Walk.cons hua (Walk.cons hab (Walk.cons hbc (Walk.cons hcv Walk.nil))), ?_⟩
  simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
  rintro (h | h | h | h) <;>
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
  · rcases h with ⟨-, rfl⟩ | ⟨rfl, rfl⟩; exacts [hav rfl, hua.ne rfl]
  · rcases h with ⟨rfl, -⟩ | ⟨-, rfl⟩; exacts [hua.ne rfl, hav rfl]
  · rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [hbu rfl, hcu rfl]
  · rcases h with ⟨rfl, -⟩ | ⟨rfl, rfl⟩; exacts [hcu rfl, hcv.ne rfl]

end Bridgeless

section ExactBisection

variable {V : Type*}

/-- A pair `(B, W)` of finite vertex sets is an *exact (balanced) bisection* of `V` if `B` and `W`
are disjoint, cover `V`, and satisfy `#B = #W`. -/
def IsExactBisection (B W : Finset V) : Prop :=
  Disjoint B W ∧ (∀ v : V, v ∈ B ∨ v ∈ W) ∧ #B = #W

theorem isExactBisection_def (B W : Finset V) :
    IsExactBisection B W = (Disjoint B W ∧ (∀ v : V, v ∈ B ∨ v ∈ W) ∧ #B = #W) := by rfl

@[simp, grind =] theorem isExactBisection_iff {B W : Finset V} :
    IsExactBisection B W ↔ Disjoint B W ∧ (∀ v : V, v ∈ B ∨ v ∈ W) ∧ #B = #W := by rfl

/-- Swapping the two parts of an exact bisection yields an exact bisection. -/
theorem IsExactBisection.symm {B W : Finset V} (h : IsExactBisection B W) :
    IsExactBisection W B := ⟨h.1.symm, fun v ↦ (h.2.1 v).symm, h.2.2.symm⟩

/-- Every exact bisection is a bisection in the sense of `SimpleGraph.IsBisection`. -/
theorem IsExactBisection.isBisection {B W : Finset V} (h : IsExactBisection B W) :
    IsBisection B W := by
  rw [isBisection_iff]; have heq := h.2.2; refine ⟨h.1, h.2.1, ?_, ?_⟩ <;> omega

/-- The union of the two parts of an exact bisection is `Finset.univ`. -/
theorem IsExactBisection.union_eq_univ [Fintype V] [DecidableEq V] {B W : Finset V}
    (h : IsExactBisection B W) : B ∪ W = Finset.univ := h.isBisection.union_eq_univ

/-- The cardinalities of the two parts of an exact bisection sum to `Fintype.card V`. -/
theorem IsExactBisection.card_add_card [Fintype V] {B W : Finset V}
    (h : IsExactBisection B W) : #B + #W = Fintype.card V := h.isBisection.card_add_card

/-- Twice the cardinality of either part of an exact bisection equals `Fintype.card V`. -/
theorem IsExactBisection.two_mul_card [Fintype V] {B W : Finset V}
    (h : IsExactBisection B W) : 2 * #B = Fintype.card V := by
  have hsum := h.card_add_card; have heq := h.2.2; omega

/-- When `Fintype.card V` is even, `SimpleGraph.IsBisection` coincides with
`SimpleGraph.IsExactBisection`. -/
theorem isBisection_iff_isExactBisection_of_even_card [Fintype V]
    (heven : Even (Fintype.card V)) {B W : Finset V} :
    IsBisection B W ↔ IsExactBisection B W := by
  refine ⟨fun h ↦ ?_, IsExactBisection.isBisection⟩
  have hsum := h.card_add_card; obtain ⟨m, hm⟩ := heven
  obtain ⟨hdisj, hcov, hle1, hle2⟩ := isBisection_iff.mp h
  exact ⟨hdisj, hcov, by omega⟩

/-- Every finite regular graph of odd degree has an even number of vertices. -/
theorem IsRegularOfDegree.even_card_of_odd_degree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hodd : Odd r) :
    Even (Fintype.card V) := by
  classical
  have hsum : ∑ v : V, G.degree v = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
  have hconst : ∑ v : V, G.degree v = Fintype.card V * r := by simp [hreg.degree_eq]
  have heven_mul : Even (Fintype.card V * r) := ⟨#G.edgeFinset, by omega⟩
  exact (Nat.even_mul.mp heven_mul).resolve_right (Nat.not_even_iff_odd.mpr hodd)

end ExactBisection

section KBisection

variable {V V' : Type*}

/-- A vertex subset `S : Set V` has *induced connected-component cardinality at most `k`* in `G`
if every connected component `C` of `G.induce S` is finite and satisfies `Nat.card C ≤ k`. -/
def HasComponentCardLe (G : SimpleGraph V) (k : ℕ) (S : Set V) : Prop :=
  ∀ C : (G.induce S).ConnectedComponent, Finite C ∧ Nat.card C ≤ k

theorem hasComponentCardLe_def (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.HasComponentCardLe k S =
      ∀ C : (G.induce S).ConnectedComponent, Finite C ∧ Nat.card C ≤ k := by rfl

@[simp, grind =] theorem hasComponentCardLe_iff {G : SimpleGraph V} {k : ℕ} {S : Set V} :
    G.HasComponentCardLe k S ↔
      ∀ C : (G.induce S).ConnectedComponent, Finite C ∧ Nat.card C ≤ k := by rfl

/-- Monotonicity of `SimpleGraph.HasComponentCardLe` in `k`. -/
theorem HasComponentCardLe.mono {G : SimpleGraph V} {k k' : ℕ} {S : Set V}
    (h : G.HasComponentCardLe k S) (hle : k ≤ k') : G.HasComponentCardLe k' S :=
  fun C ↦ ⟨(h C).1, (h C).2.trans hle⟩

private lemma mem_pair_of_walk_closed {H : SimpleGraph V} {x y : V}
    (hclosed : ∀ a b : V, (a = x ∨ a = y) → H.Adj a b → b = x ∨ b = y)
    {a z : V} (p : H.Walk a z) (ha : a = x ∨ a = y) : z = x ∨ z = y := by
  induction p with | nil => exact ha | cons hadj _ ih => exact ih (hclosed _ _ ha hadj)

/-- Finiteness-free characterization at `k = 2`: every connected component of `G.induce S` is
finite of cardinality at most `2` if and only if no vertex in `S` has two distinct neighbors in
`S`. -/
theorem hasComponentCardLe_two_iff {G : SimpleGraph V} {S : Set V} :
    G.HasComponentCardLe 2 S ↔
      ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, G.Adj u v → G.Adj u w → v = w := by
  constructor
  · intro h u hu v hv w hw huv huw; by_contra hvw
    let C : (G.induce S).ConnectedComponent := (G.induce S).connectedComponentMk ⟨u, hu⟩
    have hau : (⟨u, hu⟩ : S) ∈ C := ConnectedComponent.connectedComponentMk_mem
    have hav : (⟨v, hv⟩ : S) ∈ C := ConnectedComponent.connectedComponentMk_eq_of_adj huv.symm
    have haw : (⟨w, hw⟩ : S) ∈ C := ConnectedComponent.connectedComponentMk_eq_of_adj huw.symm
    have ⟨hfin, hcard⟩ := h C
    let f : Fin 3 → C := fun | 0 => ⟨⟨u, hu⟩, hau⟩ | 1 => ⟨⟨v, hv⟩, hav⟩ | 2 => ⟨⟨w, hw⟩, haw⟩
    have hfinj : Function.Injective f := fun i j hij ↦ by
      have hval : (f i).val.val = (f j).val.val := congrArg (fun z : C ↦ z.val.val) hij
      fin_cases i <;> fin_cases j <;> dsimp only [f] at hval
      all_goals first | rfl | exact (huv.ne hval).elim | exact (huw.ne hval).elim |
        exact (huv.ne hval.symm).elim | exact (huw.ne hval.symm).elim |
        exact (hvw hval).elim | exact (hvw hval.symm).elim
    have h3 : 3 ≤ Nat.card C := by simpa using Nat.card_le_card_of_injective f hfinj
    omega
  · intro hdeg C; classical
    refine C.ind fun x ↦ ?_
    have hex : ∃ y : S, ∀ a b : S, (a = x ∨ a = y) → (G.induce S).Adj a b → b = x ∨ b = y := by
      by_cases hnb : ∃ y : S, (G.induce S).Adj x y
      · obtain ⟨y, hxy⟩ := hnb; refine ⟨y, fun a b ha hab ↦ ?_⟩
        rcases ha with rfl | rfl
        · exact Or.inr (Subtype.ext
            (hdeg a.val a.property b.val b.property y.val y.property hab hxy))
        · exact Or.inl (Subtype.ext
            (hdeg a.val a.property b.val b.property x.val x.property hab hxy.symm))
      · refine ⟨x, fun a b ha hab ↦ ?_⟩
        rcases ha with rfl | rfl <;> exact (hnb ⟨b, hab⟩).elim
    obtain ⟨y, hclosed⟩ := hex
    let C₀ := (G.induce S).connectedComponentMk x
    have hmem : ∀ z : C₀, z.val = x ∨ z.val = y := fun z ↦
      let ⟨p⟩ := ConnectedComponent.eq.mp z.property.symm; mem_pair_of_walk_closed hclosed p
          (Or.inl rfl)
    let g : C₀ → Bool := fun z ↦ decide (z.val = x)
    have hginj : Function.Injective g := fun z₁ z₂ hgz ↦ Subtype.ext <| by
      by_cases hz₁ : z₁.val = x
      · exact hz₁.trans (by simpa [g, hz₁] using hgz.symm : z₂.val = x).symm
      · have hz₂ : z₂.val ≠ x := by simpa [g, hz₁] using hgz.symm
        exact ((hmem z₁).resolve_left hz₁).trans ((hmem z₂).resolve_left hz₂).symm
    exact ⟨Finite.of_injective g hginj, by simpa using Nat.card_le_card_of_injective g hginj⟩

/-- A pair `(B, W)` of finite vertex sets is a *`k`-bisection* of `G` if `(B, W)` is an exact
bisection of `V` and both `G.induce B` and `G.induce W` have components of size at most `k`. -/
def IsKBisection (G : SimpleGraph V) (k : ℕ) (B W : Finset V) : Prop :=
  IsExactBisection B W ∧ G.HasComponentCardLe k (B : Set V) ∧ G.HasComponentCardLe k (W : Set V)

theorem isKBisection_def (G : SimpleGraph V) (k : ℕ) (B W : Finset V) :
    G.IsKBisection k B W = (IsExactBisection B W ∧
      G.HasComponentCardLe k (B : Set V) ∧ G.HasComponentCardLe k (W : Set V)) := by rfl

@[simp, grind =] theorem isKBisection_iff {G : SimpleGraph V} {k : ℕ} {B W : Finset V} :
    G.IsKBisection k B W ↔ IsExactBisection B W ∧
      G.HasComponentCardLe k (B : Set V) ∧ G.HasComponentCardLe k (W : Set V) := by rfl

/-- Swapping the two parts of a `k`-bisection yields a `k`-bisection. -/
theorem IsKBisection.symm {G : SimpleGraph V} {k : ℕ} {B W : Finset V}
    (h : G.IsKBisection k B W) : G.IsKBisection k W B := ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Monotonicity of `SimpleGraph.IsKBisection` in `k`. -/
theorem IsKBisection.mono {G : SimpleGraph V} {k k' : ℕ} {B W : Finset V}
    (h : G.IsKBisection k B W) (hle : k ≤ k') : G.IsKBisection k' B W :=
  ⟨h.1, h.2.1.mono hle, h.2.2.mono hle⟩

private def induceImageIso {G : SimpleGraph V} {H : SimpleGraph V'} (e : G ≃g H) (S : Set V) :
    G.induce S ≃g H.induce (e '' S) where
  toFun x := ⟨e x.val, ⟨x.val, x.property, rfl⟩⟩
  invFun y := ⟨e.symm y.val, by obtain ⟨x, hx, hyx⟩ := y.property; rw [← hyx]; simpa using hx⟩
  left_inv x := Subtype.ext (e.left_inv x.val)
  right_inv y := Subtype.ext (e.right_inv y.val)
  map_rel_iff' := e.map_rel_iff

private lemma hasComponentCardLe_image_iff {G : SimpleGraph V} {H : SimpleGraph V'} (e : G ≃g H)
    {k : ℕ} {S : Set V} : H.HasComponentCardLe k (e '' S) ↔ G.HasComponentCardLe k S := by
  let φ := induceImageIso e S
  refine ⟨fun h C ↦ ?_, fun h C' ↦ ?_⟩
  · obtain ⟨_, hle⟩ := h (φ.connectedComponentEquiv C)
    let eqv : ↥C ≃ ↥(φ.connectedComponentEquiv C) := ConnectedComponent.isoEquivSupp φ C
    exact ⟨Finite.of_equiv _ eqv.symm, (Nat.card_congr eqv).trans_le hle⟩
  · obtain ⟨_, hle⟩ := h (φ.connectedComponentEquiv.symm C')
    have hEq := φ.connectedComponentEquiv.apply_symm_apply C'
    let eqv := (ConnectedComponent.isoEquivSupp φ (φ.connectedComponentEquiv.symm C')).trans
      (Equiv.cast (congrArg (fun D : (H.induce (e '' S)).ConnectedComponent ↦ ↥D) hEq))
    exact ⟨Finite.of_equiv _ eqv, (Nat.card_congr eqv.symm).trans_le hle⟩

/-- Graph isomorphisms preserve `SimpleGraph.IsKBisection`. -/
theorem Iso.isKBisection_iff {G : SimpleGraph V} {H : SimpleGraph V'} (e : G ≃g H) {k : ℕ}
    {B W : Finset V} :
    H.IsKBisection k (B.map e.toEquiv.toEmbedding) (W.map e.toEquiv.toEmbedding) ↔
      G.IsKBisection k B W := by
  have hexact : IsExactBisection (B.map e.toEquiv.toEmbedding) (W.map e.toEquiv.toEmbedding) ↔
      IsExactBisection B W := by
    simp only [isExactBisection_iff, Finset.disjoint_map, Finset.card_map]
    refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun h v ↦ ?_,
      fun h w ↦ (h (e.symm w)).imp (fun hB ↦ Finset.mem_map.mpr ⟨e.symm w, hB, by simp⟩)
        (fun hW ↦ Finset.mem_map.mpr ⟨e.symm w, hW, by simp⟩)⟩
    rcases h (e v) with hB | hW
    · obtain ⟨x, hx, he⟩ := Finset.mem_map.mp hB; exact Or.inl (e.injective he ▸ hx)
    · obtain ⟨x, hx, he⟩ := Finset.mem_map.mp hW; exact Or.inr (e.injective he ▸ hx)
  have hcoe : ∀ S : Finset V, ((S.map e.toEquiv.toEmbedding : Finset V') : Set V') = e '' S := by
    intro S; ext w; simp
  rw [SimpleGraph.isKBisection_iff, SimpleGraph.isKBisection_iff, hexact, hcoe B, hcoe W,
    hasComponentCardLe_image_iff e, hasComponentCardLe_image_iff e]

/-- A simple graph `G` *admits a `k`-bisection* if there is a `k`-bisection `(B, W)` of `G`. -/
def HasKBisection (G : SimpleGraph V) (k : ℕ) : Prop := ∃ B W : Finset V, G.IsKBisection k B W

theorem hasKBisection_def (G : SimpleGraph V) (k : ℕ) :
    G.HasKBisection k = ∃ B W : Finset V, G.IsKBisection k B W := by rfl

@[simp, grind =] theorem hasKBisection_iff {G : SimpleGraph V} {k : ℕ} :
    G.HasKBisection k ↔ ∃ B W : Finset V, G.IsKBisection k B W := by rfl

/-- Monotonicity of `SimpleGraph.HasKBisection` in `k`. -/
theorem HasKBisection.mono {G : SimpleGraph V} {k k' : ℕ} (h : G.HasKBisection k)
    (hle : k ≤ k') : G.HasKBisection k' := let ⟨B, W, hBW⟩ := h; ⟨B, W, hBW.mono hle⟩

/-- Graph isomorphisms preserve `SimpleGraph.HasKBisection`. -/
theorem Iso.hasKBisection_iff {G : SimpleGraph V} {H : SimpleGraph V'} (e : G ≃g H) {k : ℕ} :
    G.HasKBisection k ↔ H.HasKBisection k :=
  ⟨fun ⟨B, W, h⟩ ↦ ⟨B.map e.toEquiv.toEmbedding, W.map e.toEquiv.toEmbedding,
      e.isKBisection_iff.mpr h⟩,
    fun ⟨B, W, h⟩ ↦ ⟨B.map e.symm.toEquiv.toEmbedding, W.map e.symm.toEquiv.toEmbedding,
      e.symm.isKBisection_iff.mpr h⟩⟩

/-- A $2$-coloring `c : V → Bool` of a finite vertex type is *balanced* if its `true` and `false`
color classes have equal cardinality. -/
def IsBalancedColoring [Fintype V] (c : V → Bool) : Prop :=
  #(Finset.univ.filter fun v ↦ c v = true) = #(Finset.univ.filter fun v ↦ c v = false)

theorem isBalancedColoring_def [Fintype V] (c : V → Bool) :
    IsBalancedColoring c = (#(Finset.univ.filter fun v ↦ c v = true) =
      #(Finset.univ.filter fun v ↦ c v = false)) := by rfl

@[simp, grind =] theorem isBalancedColoring_iff [Fintype V] {c : V → Bool} :
    IsBalancedColoring c ↔ #(Finset.univ.filter fun v ↦ c v = true) =
      #(Finset.univ.filter fun v ↦ c v = false) := by rfl

/-- A $2$-coloring `c : V → Bool` is *monochromatically `k`-bounded* on `G` if every monochromatic
connected component in either color class is finite of cardinality at most `k`. -/
def IsMonochromaticBounded (G : SimpleGraph V) (k : ℕ) (c : V → Bool) : Prop :=
  G.HasComponentCardLe k {v | c v = true} ∧ G.HasComponentCardLe k {v | c v = false}

theorem isMonochromaticBounded_def (G : SimpleGraph V) (k : ℕ) (c : V → Bool) :
    G.IsMonochromaticBounded k c = (G.HasComponentCardLe k {v | c v = true} ∧
      G.HasComponentCardLe k {v | c v = false}) := by rfl

@[simp, grind =] theorem isMonochromaticBounded_iff {G : SimpleGraph V} {k : ℕ} {c : V → Bool} :
    G.IsMonochromaticBounded k c ↔
      G.HasComponentCardLe k {v | c v = true} ∧ G.HasComponentCardLe k {v | c v = false} := by rfl

/-- Characterization of `IsMonochromaticBounded` at `k = 2`: no vertex has two distinct neighbors
of its own color. -/
theorem isMonochromaticBounded_two_iff {G : SimpleGraph V} {c : V → Bool} :
    G.IsMonochromaticBounded 2 c ↔
      ∀ u v w : V, c u = c v → c u = c w → G.Adj u v → G.Adj u w → v = w := by
  rw [isMonochromaticBounded_iff, hasComponentCardLe_two_iff, hasComponentCardLe_two_iff]
  refine ⟨fun ⟨ht, hf⟩ u v w huv huw hadjv hadjw ↦ ?_, fun h ↦
    ⟨fun u hu v hv w hw ↦ h u v w (hu.trans hv.symm) (hu.trans hw.symm),
      fun u hu v hv w hw ↦ h u v w (hu.trans hv.symm) (hu.trans hw.symm)⟩⟩
  cases hcu : c u
  · exact hf u hcu v (huv.symm.trans hcu) w (huw.symm.trans hcu) hadjv hadjw
  · exact ht u hcu v (huv.symm.trans hcu) w (huw.symm.trans hcu) hadjv hadjw

/-- On a finite vertex type, `G` admits a `k`-bisection if and only if `V` admits a balanced
$2$-coloring that is monochromatically `k`-bounded on `G`. -/
theorem hasKBisection_iff_exists_coloring [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    G.HasKBisection k ↔ ∃ c : V → Bool, IsBalancedColoring c ∧ G.IsMonochromaticBounded k c := by
  constructor
  · rintro ⟨B, W, ⟨hdisj, hcov, hcard⟩, hB, hW⟩; classical
    let c : V → Bool := fun v ↦ decide (v ∈ B)
    have hft : (Finset.univ.filter fun v ↦ c v = true) = B := by ext v; simp [c]
    have hff : (Finset.univ.filter fun v ↦ c v = false) = W := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, c, decide_eq_false_iff_not]
      exact ⟨fun hvB ↦ (hcov v).resolve_left hvB,
        fun hvW hvB ↦ Finset.disjoint_left.mp hdisj hvB hvW⟩
    have hst : {v : V | c v = true} = (B : Set V) := by
      simpa using congrArg (fun s : Finset V ↦ (s : Set V)) hft
    have hsf : {v : V | c v = false} = (W : Set V) := by
      simpa using congrArg (fun s : Finset V ↦ (s : Set V)) hff
    exact ⟨c, by rw [isBalancedColoring_iff, hft, hff]; exact hcard,
      by rw [isMonochromaticBounded_iff, hst, hsf]; exact ⟨hB, hW⟩⟩
  · rintro ⟨c, hbal, hmono⟩
    let B : Finset V := Finset.univ.filter fun v ↦ c v = true
    let W : Finset V := Finset.univ.filter fun v ↦ c v = false
    have hdisj : Disjoint B W := Finset.disjoint_filter.mpr fun v _ ht hf ↦ by simp [ht] at hf
    have hcov : ∀ v : V, v ∈ B ∨ v ∈ W := fun v ↦ by
      cases hcv : c v
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcv⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcv⟩)
    have hst : (B : Set V) = {v : V | c v = true} := by ext v; simp [B]
    have hsf : (W : Set V) = {v : V | c v = false} := by ext v; simp [W]
    exact ⟨B, W, ⟨hdisj, hcov, hbal⟩, hst ▸ hmono.1, hsf ▸ hmono.2⟩

/-- On a finite vertex type, `G` admits a `2`-bisection if and only if `V` admits a balanced
$2$-coloring under which every vertex has monochromatic degree at most `1`. -/
theorem hasKBisection_two_iff_exists_coloring [Fintype V] {G : SimpleGraph V} :
    G.HasKBisection 2 ↔ ∃ c : V → Bool, IsBalancedColoring c ∧
      ∀ u v w : V, c u = c v → c u = c w → G.Adj u v → G.Adj u w → v = w := by
  rw [hasKBisection_iff_exists_coloring]; simp_rw [isMonochromaticBounded_two_iff]

/-- Equivalence between `SimpleGraph.HasKBisection G 2` and the canonical two-bisection predicate
`PaperLib.SimpleGraph.HasTwoBisection G` on any finite vertex type. -/
theorem hasKBisection_two_iff_hasTwoBisection [Finite V] {G : SimpleGraph V} :
    G.HasKBisection 2 ↔ PaperLib.SimpleGraph.HasTwoBisection G := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [hasKBisection_two_iff_exists_coloring, PaperLib.SimpleGraph.hasTwoBisection_iff]
  refine exists_congr fun c ↦ ?_
  rw [PaperLib.SimpleGraph.isTwoBisection_iff_forall_ncard_neighborSet_le_one,
    isBalancedColoring_iff, PaperLib.SimpleGraph.colorDiff_eq_card_filter, sub_eq_zero,
    Int.ofNat_inj]
  refine and_congr_right fun _ ↦ ⟨fun h u ↦ ?_, fun h u v w huv huw hadjv hadjw ↦ ?_⟩
  · rw [Set.ncard_le_one_iff]
    intro v w hv hw
    rw [mem_neighborSet, PaperLib.SimpleGraph.monoGraph_adj] at hv hw
    exact h u v w hv.2 hw.2 hv.1 hw.1
  · have hu := h u
    rw [Set.ncard_le_one_iff] at hu
    exact hu (by rw [mem_neighborSet, PaperLib.SimpleGraph.monoGraph_adj]; exact ⟨hadjv, huv⟩)
      (by rw [mem_neighborSet, PaperLib.SimpleGraph.monoGraph_adj]; exact ⟨hadjw, huw⟩)

end KBisection

section PetersenGraph

private lemma reachable_zero_false_petersenGraph (x : Fin 5 × Bool) :
    petersenGraph.Reachable (0, false) x := by
  have h01 : petersenGraph.Adj (0, false) (1, false) := by simp
  have h12 : petersenGraph.Adj (1, false) (2, false) := by simp
  have h23 : petersenGraph.Adj (2, false) (3, false) := by simp
  have h34 : petersenGraph.Adj (3, false) (4, false) := by simp
  have houter : ∀ i : Fin 5, petersenGraph.Reachable (0, false) (i, false) := fun i ↦ by
    fin_cases i
    · exact .refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · exact ((h01.reachable.trans h12.reachable).trans h23.reachable).trans h34.reachable
  rcases x with ⟨i, b⟩; cases b
  · exact houter i
  · exact (houter i).trans (by simp : petersenGraph.Adj (i, false) (i, true)).reachable

/-- The Petersen graph is connected. -/
theorem petersenGraph_connected : petersenGraph.Connected :=
  Connected.mk fun x y ↦
    (reachable_zero_false_petersenGraph x).symm.trans (reachable_zero_false_petersenGraph y)

/-- The Petersen graph is bridgeless: every edge lies on a $5$-cycle. -/
theorem isBridgeless_petersenGraph : petersenGraph.IsBridgeless := by
  have hspoke : ∀ k : Fin 5, ¬ petersenGraph.IsBridge s((k, false), (k, true)) := fun k ↦ by
    apply not_isBridge_of_five_cycle (a := (k + 1, false)) (b := (k + 2, false))
      (c := (k + 2, true))
    all_goals fin_cases k <;> decide
  rw [isBridgeless_iff_forall_adj]; rintro ⟨i, b₁⟩ ⟨j, b₂⟩ hadj; cases b₁ <;> cases b₂
  · have hcyc : ∀ k : Fin 5, ¬ petersenGraph.IsBridge s((k, false), (k + 1, false)) := fun k ↦ by
      apply not_isBridge_of_five_cycle (a := (k + 4, false)) (b := (k + 3, false))
        (c := (k + 2, false))
      all_goals fin_cases k <;> decide
    rcases (by simpa using hadj : j = i + 1 ∨ i = j + 1) with rfl | rfl
    · exact hcyc i
    · rw [Sym2.eq_swap]; exact hcyc j
  · obtain rfl : i = j := by simpa using hadj
    exact hspoke i
  · obtain rfl : i = j := by simpa using hadj
    rw [Sym2.eq_swap]; exact hspoke i
  · have hcyc : ∀ k : Fin 5, ¬ petersenGraph.IsBridge s((k, true), (k + 2, true)) := fun k ↦ by
      apply not_isBridge_of_five_cycle (a := (k + 3, true)) (b := (k + 1, true))
        (c := (k + 4, true))
      all_goals fin_cases k <;> decide
    rcases (by simpa using hadj : j = i + 2 ∨ i = j + 2) with rfl | rfl
    · exact hcyc i
    · rw [Sym2.eq_swap]; exact hcyc j

private lemma exists_shift_outer_five_cycle (f : Fin 5 → Bool)
    (hf : ∀ i : Fin 5, ¬ (f i = f (i + 1) ∧ f (i + 1) = f (i + 2))) :
    ∃ (k : Fin 5) (b : Bool),
      f k = b ∧ f (k + 1) = b ∧ f (k + 2) = !b ∧ f (k + 3) = b ∧ f (k + 4) = !b := by
  have hex_eq : ∃ k : Fin 5, f k = f (k + 1) := by
    by_contra hall; push Not at hall
    have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3; have h4 := hall 4
    cases hb0 : f 0 <;> cases hb1 : f 1 <;> cases hb2 : f 2 <;> cases hb3 : f 3 <;>
      cases hb4 : f 4 <;> simp_all
  obtain ⟨k, hk⟩ := hex_eq
  have hk41 : (k + 4) + 1 = k := by fin_cases k <;> decide
  have hk42 : (k + 4) + 2 = k + 1 := by fin_cases k <;> decide
  have hk21 : (k + 2) + 1 = k + 3 := by fin_cases k <;> decide
  have hk22 : (k + 2) + 2 = k + 4 := by fin_cases k <;> decide
  have hne2 : f (k + 1) ≠ f (k + 2) := fun h12 ↦ hf k ⟨hk, h12⟩
  have hne4 : f (k + 4) ≠ f k := fun h40 ↦
    hf (k + 4) ⟨by simpa [hk41] using h40, by simpa [hk41, hk42] using hk⟩
  have h2 : f (k + 2) = !f k := by cases h0 : f k <;> cases h2' : f (k + 2) <;> simp_all
  have h4 : f (k + 4) = !f k := by cases h0 : f k <;> cases h4' : f (k + 4) <;> simp_all
  refine ⟨k, f k, rfl, hk.symm, h2, ?_, h4⟩
  by_contra h3
  have h3' : f (k + 3) = !f k := by cases h0 : f k <;> cases h3'' : f (k + 3) <;> simp_all
  exact hf (k + 2) ⟨by simpa [hk21, h2] using h3'.symm, by simpa [hk21, hk22, h3'] using h4.symm⟩

private lemma color_eq_not_of_adj {V : Type*} {G : SimpleGraph V} {c : V → Bool}
    (hc : ∀ u v w : V, c u = c v → c u = c w → G.Adj u v → G.Adj u w → v = w)
    {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) {d : Bool}
    (hu : c u = d) (hv : c v = d) : c w = !d := by
  by_contra hcw; have hcw' : c w = d := by cases d <;> cases hw : c w <;> simp_all
  exact hvw (hc u v w (hu.trans hv.symm) (hu.trans hcw'.symm) huv huw)

private lemma color_center_eq_not_of_adj {V : Type*} {G : SimpleGraph V} {c : V → Bool}
    (hc : ∀ u v w : V, c u = c v → c u = c w → G.Adj u v → G.Adj u w → v = w)
    {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) {d : Bool}
    (hv : c v = d) (hw : c w = d) : c u = !d := by
  by_contra hcu; have hcu' : c u = d := by cases d <;> cases hu : c u <;> simp_all
  exact hvw (hc u v w (hcu'.trans hv.symm) (hcu'.trans hw.symm) huv huw)

/-- Every monochromatically $2$-bounded coloring of `SimpleGraph.petersenGraph` has `true` color
class of cardinality `4` or `6`. -/
theorem card_filter_true_eq_four_or_six_of_petersenGraph {c : Fin 5 × Bool → Bool}
    (hc : petersenGraph.IsMonochromaticBounded 2 c) :
    #(Finset.univ.filter fun v ↦ c v = true) = 4 ∨
      #(Finset.univ.filter fun v ↦ c v = true) = 6 := by
  rw [isMonochromaticBounded_two_iff] at hc
  have houter_no3 : ∀ i : Fin 5,
      ¬ (c (i, false) = c (i + 1, false) ∧ c (i + 1, false) = c (i + 2, false)) := by
    rintro i ⟨h01, h12⟩
    have heq := hc (i + 1, false) (i, false) (i + 2, false) h01.symm h12
      (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    exact (by fin_cases i <;> decide : (i : Fin 5) ≠ i + 2) (congrArg Prod.fst heq)
  obtain ⟨k, b, hk0, hk1, hk2, hk3, hk4⟩ :=
    exists_shift_outer_five_cycle (fun i ↦ c (i, false)) houter_no3
  have hci0 : c (k, true) = !b :=
    color_eq_not_of_adj hc (by fin_cases k <;> decide) (by simp) (by simp) hk0 hk1
  have hci1 : c (k + 1, true) = !b :=
    color_eq_not_of_adj hc (by fin_cases k <;> decide) (by simp) (by simp) hk1 hk0
  have hci3 : c (k + 3, true) = b := by
    simpa using color_center_eq_not_of_adj hc (by fin_cases k <;> decide)
      (by fin_cases k <;> decide) (by fin_cases k <;> decide) hci0 hci1
  have hci2 : c (k + 2, true) = b := by
    simpa using color_center_eq_not_of_adj hc (by fin_cases k <;> decide) (by simp) (by simp)
      hci0 hk2
  have hci4 : c (k + 4, true) = b := by
    simpa using color_center_eq_not_of_adj hc (by fin_cases k <;> decide) (by simp) (by simp)
      hci1 hk4
  let shiftEquiv : Fin 5 × Bool ≃ Fin 5 × Bool := (Equiv.addLeft k).prodCongr (Equiv.refl Bool)
  have hcard : #(Finset.univ.filter fun v ↦ c v = true) =
      #(Finset.univ.filter fun v : Fin 5 × Bool ↦ c (shiftEquiv v) = true) :=
    Finset.card_bij (fun v _ ↦ shiftEquiv.symm v) (by simp)
      (fun _ _ _ _ h ↦ shiftEquiv.symm.injective h)
      (fun w hw ↦ ⟨shiftEquiv w, by simpa using hw, by simp⟩)
  rw [hcard]
  have hval : ∀ v : Fin 5 × Bool, c (shiftEquiv v) = match v.1, v.2 with
      | 0, false => b | 1, false => b | 2, false => !b | 3, false => b | 4, false => !b
      | 0, true => !b | 1, true => !b | 2, true => b | 3, true => b | 4, true => b := by
    rintro ⟨i, s⟩; fin_cases i <;> cases s
    all_goals first | simpa [shiftEquiv] using hk0 | simpa [shiftEquiv] using hci0 |
      simpa [shiftEquiv] using hk1 | simpa [shiftEquiv] using hci1 |
      simpa [shiftEquiv] using hk2 | simpa [shiftEquiv] using hci2 |
      simpa [shiftEquiv] using hk3 | simpa [shiftEquiv] using hci3 |
      simpa [shiftEquiv] using hk4 | simpa [shiftEquiv] using hci4
  simp_rw [hval]; cases b <;> [left; right] <;> decide

/-- The Petersen graph does not admit a $2$-bisection. -/
theorem not_hasKBisection_two_petersenGraph : ¬ petersenGraph.HasKBisection 2 := by
  rw [hasKBisection_iff_exists_coloring]; rintro ⟨c, hbal, hmono⟩
  have h46 := card_filter_true_eq_four_or_six_of_petersenGraph hmono
  rw [isBalancedColoring_iff] at hbal
  have hsum : #(Finset.univ.filter fun v : Fin 5 × Bool ↦ c v = true) +
      #(Finset.univ.filter fun v : Fin 5 × Bool ↦ c v = false) = 10 := by
    simpa using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 5 × Bool))) (p := fun v ↦ c v = true)
  omega

end PetersenGraph

section BanLinial

/-- Universe-polymorphic characterization of `PaperLib.SimpleGraph.BanLinialConjecture` in terms of
`SimpleGraph.IsBridgeless` and `SimpleGraph.HasKBisection G 2` over arbitrary finite vertex types
`V : Type u`. -/
theorem banLinialConjecture_iff_fintype.{u} :
    PaperLib.SimpleGraph.BanLinialConjecture ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [G.LocallyFinite],
        G.Connected → G.IsRegularOfDegree 3 → G.IsBridgeless →
          Nonempty (G ≃g petersenGraph) ∨ G.HasKBisection 2 := by
  rw [PaperLib.SimpleGraph.banLinialConjecture_iff.{u}]
  constructor
  · intro hBL V _ G _ hconn hreg hbr
    by_cases hne : Nonempty (G ≃g petersenGraph)
    · exact Or.inl hne
    · refine Or.inr (hasKBisection_two_iff_hasTwoBisection.mpr ?_)
      exact hBL V G hconn ((hconn.isBridgeless_iff_forall).mp hbr) hreg (not_nonempty_iff.mp hne)
  · intro hBL V _ G _ hconn hbr hreg hne
    let _ : Fintype V := Fintype.ofFinite V
    rcases hBL V G hconn hreg ((hconn.isBridgeless_iff_forall).mpr hbr) with hφ | hk
    · exact (hne.false hφ.some).elim
    · exact hasKBisection_two_iff_hasTwoBisection.mp hk

end BanLinial

section Witnesses

private theorem connected_completeBipartiteGraph_fin_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Connected := by
  have hreach : ∀ z : Fin 3 ⊕ Fin 3,
      (completeBipartiteGraph (Fin 3) (Fin 3)).Reachable (Sum.inl 0) z := by
    rintro (i | j)
    · exact (by simp : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl 0) (Sum.inr 0))
        |>.reachable.trans
        (by simp : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inr 0) (Sum.inl i)).reachable
    · exact (by simp : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl 0) (Sum.inr j))
        |>.reachable
  exact Connected.mk fun x y ↦ (hreach x).symm.trans (hreach y)

private theorem isRegularOfDegree_completeBipartiteGraph {V W : Type*} [Fintype V] [Fintype W]
    [(completeBipartiteGraph V W).LocallyFinite] {r : ℕ}
    (hV : Fintype.card V = r) (hW : Fintype.card W = r) :
    (completeBipartiteGraph V W).IsRegularOfDegree r := by
  classical
  intro v; rw [← card_neighborSet_eq_degree]; rcases v with i | j
  · refine (Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ match x with
          | Sum.inl _ => (by simp at hx : False).elim | Sum.inr b => b
        invFun := fun b ↦ ⟨Sum.inr b, by simp⟩
        left_inv := fun ⟨x, hx⟩ ↦ by rcases x with _ | _ <;> simp at hx ⊢
        right_inv := fun _ ↦ rfl }).trans hW
  · refine (Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ match x with
          | Sum.inl a => a | Sum.inr _ => (by simp at hx : False).elim
        invFun := fun a ↦ ⟨Sum.inl a, by simp⟩
        left_inv := fun ⟨x, hx⟩ ↦ by rcases x with _ | _ <;> simp at hx ⊢
        right_inv := fun _ ↦ rfl }).trans hV

/-- The complete bipartite graph $K_{3,3}$ is bridgeless: every edge lies on a $4$-cycle. -/
theorem isBridgeless_completeBipartiteGraph_fin_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).IsBridgeless := by
  rw [isBridgeless_iff_forall_adj]
  rintro (i | i) (j | j) hadj
  · simp at hadj
  · exact not_isBridge_of_four_cycle (a := Sum.inr (j + 1)) (b := Sum.inl (i + 1))
      (by simp) (by simp) (by simp) (by fin_cases j <;> decide) (by fin_cases i <;> decide)
  · exact not_isBridge_of_four_cycle (a := Sum.inl (j + 1)) (b := Sum.inr (i + 1))
      (by simp) (by simp) (by simp) (by fin_cases j <;> decide) (by fin_cases i <;> decide)
  · simp at hadj

/-- Positive cubic bridgeless witness for `SimpleGraph.BanLinialConjecture`: $K_{3,3}$ admits a
$2$-bisection via its canonical bipartition. -/
theorem hasKBisection_two_completeBipartiteGraph_fin_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).HasKBisection 2 := by
  rw [hasKBisection_two_iff_exists_coloring]
  refine ⟨Sum.elim (fun _ ↦ true) (fun _ ↦ false), by rw [isBalancedColoring_iff]; decide, ?_⟩
  rintro (u | u) (v | v) _ huv _ hadj <;> simp at huv hadj

/-- Three disjoint copies `(⊥ : SimpleGraph (Fin 3)) □ petersenGraph` of the Petersen graph form
a $3$-regular graph. -/
theorem isRegularOfDegree_bot_boxProd_petersenGraph :
    ((⊥ : SimpleGraph (Fin 3)) □ petersenGraph).IsRegularOfDegree 3 := fun x ↦ by
  rw [degree_boxProd]; simp [isRegularOfDegree_petersenGraph x.2]

/-- Three disjoint copies `(⊥ : SimpleGraph (Fin 3)) □ petersenGraph` of the Petersen graph form
a bridgeless graph. -/
theorem isBridgeless_bot_boxProd_petersenGraph :
    ((⊥ : SimpleGraph (Fin 3)) □ petersenGraph).IsBridgeless :=
  isBridgeless_petersenGraph.bot_boxProd

/-- Three disjoint copies `(⊥ : SimpleGraph (Fin 3)) □ petersenGraph` of the Petersen graph are
disconnected. -/
theorem not_connected_bot_boxProd_petersenGraph :
    ¬ ((⊥ : SimpleGraph (Fin 3)) □ petersenGraph).Connected := by
  rw [connected_boxProd]; rintro ⟨hbot, _⟩
  obtain ⟨p⟩ := hbot.preconnected (0 : Fin 3) 1
  cases p with | cons hadj _ => exact hadj

/-- Three disjoint copies `(⊥ : SimpleGraph (Fin 3)) □ petersenGraph` are not isomorphic to
`petersenGraph` (`30 ≠ 10` vertices). -/
theorem isEmpty_iso_bot_boxProd_petersenGraph :
    IsEmpty (((⊥ : SimpleGraph (Fin 3)) □ petersenGraph) ≃g petersenGraph) :=
  ⟨fun e ↦ by have h := Fintype.card_congr e.toEquiv; simp at h⟩

/-- Connectedness-sharpness witness for `SimpleGraph.BanLinialConjecture`: three disjoint copies
`(⊥ : SimpleGraph (Fin 3)) □ petersenGraph` of the Petersen graph admit no $2$-bisection. -/
theorem not_hasKBisection_two_bot_boxProd_petersenGraph :
    ¬ ((⊥ : SimpleGraph (Fin 3)) □ petersenGraph).HasKBisection 2 := by
  rw [hasKBisection_iff_exists_coloring]; rintro ⟨c, hbal, hmono⟩
  have hcopy : ∀ i : Fin 3,
      #(Finset.univ.filter fun x : Fin 5 × Bool ↦ c (i, x) = true) = 4 ∨
        #(Finset.univ.filter fun x : Fin 5 × Bool ↦ c (i, x) = true) = 6 := fun i ↦ by
    apply card_filter_true_eq_four_or_six_of_petersenGraph
    rw [isMonochromaticBounded_two_iff] at hmono ⊢
    intro u v w huv huw hadjv hadjw
    exact congrArg Prod.snd (hmono (i, u) (i, v) (i, w) huv huw
      (boxProd_adj_right.mpr hadjv) (boxProd_adj_right.mpr hadjw))
  have hdecomp : #(Finset.univ.filter fun v : Fin 3 × (Fin 5 × Bool) ↦ c v = true) =
      ∑ i : Fin 3, #(Finset.univ.filter fun x : Fin 5 × Bool ↦ c (i, x) = true) := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun v _ ↦ ⟨v.1, v.2⟩) (by simp)
      (fun a _ b _ h ↦ by cases a; cases b; cases h; rfl)
      (fun s hs ↦ ⟨(s.1, s.2), by simpa using hs, rfl⟩)
  have hsum : #(Finset.univ.filter fun v : Fin 3 × (Fin 5 × Bool) ↦ c v = true) +
      #(Finset.univ.filter fun v : Fin 3 × (Fin 5 × Bool) ↦ c v = false) = 30 := by
    simpa using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 3 × (Fin 5 × Bool)))) (p := fun v ↦ c v = true)
  rw [isBalancedColoring_iff] at hbal; rw [hdecomp, Fin.sum_univ_three] at hbal hsum
  have h0 := hcopy 0; have h1 := hcopy 1; have h2 := hcopy 2; omega

end Witnesses

end SimpleGraph
