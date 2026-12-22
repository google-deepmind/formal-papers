module

public import PaperLib.Combinatorics.SimpleGraph.EdgeCloseness
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.Combinatorics.SimpleGraph.WienerIndex
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import PaperLib.Combinatorics.SimpleGraph.EdgeDistanceBalanced
import PaperLib.Combinatorics.VertexSpan.BridgeMetric
import Mathlib.Tactic.Ring

/-!
# Szeged Index of Trees and Graph Substitutions

Theory of closer-vertex counts (`SimpleGraph.closerVertexCard`), edge Szeged weights
(`SimpleGraph.edgeSzegedWeight`), and the Szeged index (`SimpleGraph.szegedIndex` from
`PaperLib.Combinatorics.SimpleGraph.EdgeCloseness`) on canonical `SimpleGraph` carriers,
the classical Wiener–Gutman coincidence theorem on finite trees, path and cycle witnesses,
and exact metric, closer-count, and Szeged index formulas for Gallai graph substitutions
`Q.subst H`.

## Main declarations

* `SimpleGraph.closerVertexCard_eq_card_filter_edist`,
  `SimpleGraph.closerVertexCard_eq_card_filter_dist`,
  `SimpleGraph.closerVertexCard_top_of_ne`
* `SimpleGraph.edgeSzegedWeight`, `SimpleGraph.edgeSzegedWeight_def`,
  `SimpleGraph.edgeSzegedWeight_mk`, `SimpleGraph.Iso.edgeSzegedWeight_map`,
  `SimpleGraph.szegedIndex_eq_finsum_edgeSet`,
  `SimpleGraph.szegedIndex_eq_sum_edgeSzegedWeight`,
  `SimpleGraph.two_mul_szegedIndex_eq_sum_adj`, `SimpleGraph.szegedIndex_bot`,
  `SimpleGraph.szegedIndex_of_subsingleton`, `SimpleGraph.szegedIndex_top`
* `SimpleGraph.IsTree.closerVertexCard_eq_ncard_bridgeReachSet`,
  `SimpleGraph.IsTree.closerVertexCard_add_closerVertexCard`,
  `SimpleGraph.IsTree.wienerIndex_eq_szegedIndex`,
  `SimpleGraph.szegedIndex_pathGraph`, `SimpleGraph.szegedIndex_pathGraph_four`,
  `SimpleGraph.wienerIndex_cycleGraph_four_ne_szegedIndex`
* `SimpleGraph.edist_subst_mk_of_ne`, `SimpleGraph.edist_subst_mk_same_eq_two_of_adj`,
  `SimpleGraph.edist_subst_mk_same_of_adj`, `SimpleGraph.connected_subst`,
  `SimpleGraph.closerVertexCard_subst_same_of_adj`,
  `SimpleGraph.closerVertexCard_subst_same_of_eq_top`,
  `SimpleGraph.closerVertexCard_subst_of_adj`,
  `SimpleGraph.szegedIndex_subst_of_nontrivial`,
  `SimpleGraph.szegedIndex_subst_top_of_edist_le_two`,
  `SimpleGraph.szegedIndex_subst_top_linearOrder_of_edist_le_two`

## References

* Subarsha Banerjee, *The Szeged Index of Power Graph of Finite Groups*, arXiv:2510.25686 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Closer-Vertex Counts -/

section CloserVertexCard

variable {V : Type*}

/-- On a finite vertex type, `G.closerVertexCard a b` equals the cardinality of the filter
`{x | G.edist x a < G.edist x b}`. -/
theorem closerVertexCard_eq_card_filter_edist [Fintype V] (G : SimpleGraph V) (a b : V)
    [DecidablePred fun x : V ↦ G.edist x a < G.edist x b] :
    G.closerVertexCard a b = (Finset.univ.filter fun x ↦ G.edist x a < G.edist x b).card := by
  have hset : ((Finset.univ.filter fun x ↦ G.edist x a < G.edist x b : Finset V) : Set V) =
      {w : V | G.edist w a < G.edist w b} := by ext x; simp
  rw [closerVertexCard_def, ← hset, Set.ncard_coe_finset]

/-- In a finite connected graph, `G.closerVertexCard a b` equals the cardinality of
`{x | G.dist x a < G.dist x b}`. -/
theorem closerVertexCard_eq_card_filter_dist [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (a b : V) :
    G.closerVertexCard a b = (Finset.univ.filter fun x ↦ G.dist x a < G.dist x b).card := by
  have hset : ((Finset.univ.filter fun x ↦ G.dist x a < G.dist x b : Finset V) : Set V) =
      {w : V | G.dist w a < G.dist w b} := by ext x; simp
  rw [hG.closerVertexCard_eq_ncard_dist_lt a b, ← hset, Set.ncard_coe_finset]

/-- In the complete graph `⊤`, `closerVertexCard a b = 1` for distinct vertices `a ≠ b`. -/
theorem closerVertexCard_top_of_ne {a b : V} (hab : a ≠ b) :
    (⊤ : SimpleGraph V).closerVertexCard a b = 1 := by
  have hset : {w : V | (⊤ : SimpleGraph V).edist w a < (⊤ : SimpleGraph V).edist w b} = {a} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    rcases eq_or_ne w a with rfl | hwa
    · have hadj : (⊤ : SimpleGraph V).Adj w b := by simpa using hab
      rw [edist_self, edist_eq_one_iff_adj.mpr hadj]
      simp
    · have hadj_wa : (⊤ : SimpleGraph V).Adj w a := by simpa using hwa
      rw [edist_eq_one_iff_adj.mpr hadj_wa]
      rcases eq_or_ne w b with rfl | hwb
      · simp [hab.symm]
      · have hadj_wb : (⊤ : SimpleGraph V).Adj w b := by simpa using hwb
        rw [edist_eq_one_iff_adj.mpr hadj_wb]
        simp [hwa]
  rw [closerVertexCard_def, hset, Set.ncard_singleton]

end CloserVertexCard

/-! ### 2. Edge Szeged Weights and Basic Szeged Index API -/

section SzegedIndex

private lemma dart_edge_fiber_eq_pair {α : Type*} [DecidableEq α] {K : SimpleGraph α} {a b : α}
    (hab : K.Adj a b) [Fintype α] [DecidableRel K.Adj] :
    (Finset.univ.filter fun d : K.Dart ↦ d.edge = s(a, b)) =
      {⟨(a, b), hab⟩, ⟨(b, a), hab.symm⟩} := by
  ext ⟨⟨u, v⟩, huv⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
  · rintro (h | h) <;> cases h <;> [rfl; exact Sym2.eq_swap]

private lemma two_mul_sum_edgeFinset_lift {α : Type*} [Fintype α] (K : SimpleGraph α)
    [DecidableRel K.Adj] (f : α → α → ℕ) (hf : ∀ a b, f a b = f b a) :
    2 * ∑ e ∈ K.edgeFinset, Sym2.lift ⟨f, hf⟩ e = ∑ a : α, ∑ b ∈ K.neighborFinset a, f a b := by
  classical
  have h1 : ∑ d : K.Dart, f d.fst d.snd = 2 * ∑ e ∈ K.edgeFinset, Sym2.lift ⟨f, hf⟩ e := by
    rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := Dart.edge)
      (t := K.edgeFinset) (fun d _ ↦ K.mem_edgeFinset.mpr d.edge_mem)]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with | _ a b =>
      have hab : K.Adj a b := K.mem_edgeFinset.mp he
      have hne : (⟨(a, b), hab⟩ : K.Dart) ≠ ⟨(b, a), hab.symm⟩ := fun h ↦
        K.ne_of_adj hab (congrArg (fun d : K.Dart ↦ d.fst) h)
      rw [dart_edge_fiber_eq_pair hab, Finset.sum_pair hne]
      change f a b + f b a = 2 * f a b; rw [hf b a, two_mul]
  have h2 : ∑ d : K.Dart, f d.fst d.snd = ∑ a : α, ∑ b ∈ K.neighborFinset a, f a b := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : K.Dart ↦ d.fst)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_bij (fun d _ ↦ d.snd)
      (fun d hd ↦ (K.mem_neighborFinset a d.snd).mpr <| by
        have hf1 : d.fst = a := (Finset.mem_filter.mp hd).2; simpa [hf1] using d.adj)
      (fun d₁ hd₁ d₂ hd₂ hsnd ↦ by
        have hf₁ : d₁.fst = a := (Finset.mem_filter.mp hd₁).2
        have hf₂ : d₂.fst = a := (Finset.mem_filter.mp hd₂).2
        rcases d₁ with ⟨⟨u₁, v₁⟩, _⟩; rcases d₂ with ⟨⟨u₂, v₂⟩, _⟩
        change u₁ = a at hf₁; change u₂ = a at hf₂; change v₁ = v₂ at hsnd
        subst hf₁ hf₂ hsnd; rfl)
      (fun b hb ↦ ⟨⟨(a, b), (K.mem_neighborFinset a b).mp hb⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2])
  exact h1.symm.trans h2

variable {V W : Type*}

/-- The *edge Szeged weight* `G.edgeSzegedWeight e` (`closerVertexCard a b * closerVertexCard b a`
on `s(a, b)`). -/
noncomputable def edgeSzegedWeight (G : SimpleGraph V) (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun a b ↦ G.closerVertexCard a b * G.closerVertexCard b a,
    fun _ _ ↦ mul_comm _ _⟩ e

/-- Definitional unfolding of `SimpleGraph.edgeSzegedWeight`. -/
theorem edgeSzegedWeight_def (G : SimpleGraph V) (e : Sym2 V) :
    G.edgeSzegedWeight e =
      Sym2.lift ⟨fun a b ↦ G.closerVertexCard a b * G.closerVertexCard b a,
        fun _ _ ↦ mul_comm _ _⟩ e := rfl

/-- Evaluation of `SimpleGraph.edgeSzegedWeight` on `s(a, b)`. -/
@[simp, grind =] theorem edgeSzegedWeight_mk (G : SimpleGraph V) (a b : V) :
    G.edgeSzegedWeight s(a, b) = G.closerVertexCard a b * G.closerVertexCard b a := rfl

/-- Graph isomorphisms preserve `SimpleGraph.edgeSzegedWeight` under `Sym2.map`. -/
theorem Iso.edgeSzegedWeight_map {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (e : Sym2 V) : H.edgeSzegedWeight (e.map φ) = G.edgeSzegedWeight e := by
  induction e using Sym2.ind with | _ a b => simp [φ.closerVertexCard_eq]

/-- Expression of `G.szegedIndex` as a conditional `finsum` of `G.edgeSzegedWeight` over
`G.edgeSet`. -/
theorem szegedIndex_eq_finsum_edgeSet (G : SimpleGraph V) :
    G.szegedIndex = ∑ᶠ e ∈ G.edgeSet, G.edgeSzegedWeight e := by
  rw [szegedIndex_def, ← finsum_subtype_eq_finsum_cond (p := (· ∈ G.edgeSet))]
  rfl

/-- On a finite simple graph, `G.szegedIndex = ∑ e ∈ G.edgeFinset, G.edgeSzegedWeight e`. -/
theorem szegedIndex_eq_sum_edgeSzegedWeight (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.szegedIndex = ∑ e ∈ G.edgeFinset, G.edgeSzegedWeight e := by
  rw [G.szegedIndex_eq_finsum_edgeSet, ← G.coe_edgeFinset, finsum_mem_coe_finset]

/-- Twice `G.szegedIndex` equals
`∑ a : V, ∑ b ∈ G.neighborFinset a, closerVertexCard a b * closerVertexCard b a`. -/
theorem two_mul_szegedIndex_eq_sum_adj (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    2 * G.szegedIndex =
      ∑ a : V, ∑ b ∈ G.neighborFinset a, G.closerVertexCard a b * G.closerVertexCard b a := by
  rw [G.szegedIndex_eq_sum_edgeSzegedWeight]
  exact two_mul_sum_edgeFinset_lift G (fun a b ↦ G.closerVertexCard a b * G.closerVertexCard b a)
    (fun _ _ ↦ mul_comm _ _)

/-- The edgeless graph `⊥` has Szeged index `0`. -/
@[simp, grind =] theorem szegedIndex_bot : (⊥ : SimpleGraph V).szegedIndex = 0 := by
  simp [szegedIndex_eq_finsum_edgeSet]

/-- Every simple graph on a subsingleton vertex type has Szeged index `0`. -/
theorem szegedIndex_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.szegedIndex = 0 := by
  have hempty : G.edgeSet = ∅ := by
    ext e; induction e using Sym2.ind with | _ a b => simp [Subsingleton.elim a b]
  simp [szegedIndex_eq_finsum_edgeSet, hempty]

/-- On a finite vertex type, `(⊤ : SimpleGraph V).szegedIndex = (Nat.card V).choose 2`. -/
@[simp] theorem szegedIndex_top [Finite V] :
    (⊤ : SimpleGraph V).szegedIndex = (Nat.card V).choose 2 := by
  cases nonempty_fintype V; classical
  rw [(⊤ : SimpleGraph V).szegedIndex_eq_sum_edgeSzegedWeight]
  have h1 : ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset, (⊤ : SimpleGraph V).edgeSzegedWeight e = 1 := by
    intro e he; induction e using Sym2.ind with | _ a b =>
      have hab : a ≠ b := ((⊤ : SimpleGraph V).mem_edgeSet.mp (mem_edgeFinset.mp he)).ne
      simp [closerVertexCard_top_of_ne hab, closerVertexCard_top_of_ne hab.symm]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_eq_nat_card]

end SzegedIndex

/-! ### 3. Classical Wiener–Gutman Tree Theorem and Benchmark Witnesses -/

section TreeTheoremAndWitnesses

variable {V : Type*}

private lemma setOf_edist_lt_eq_bridgeReachSet_of_isBridge {G : SimpleGraph V} (hG : G.Connected)
    {a b : V} (hbr : G.IsBridge s(a, b)) :
    {z : V | G.edist z a < G.edist z b} = G.bridgeReachSet a b := by
  ext z
  simp only [Set.mem_ofPred_eq, ← (hG z a).coe_dist_eq_edist, ← (hG z b).coe_dist_eq_edist,
    Nat.cast_lt]
  refine ⟨fun hlt ↦ (hG.preconnected.mem_bridgeReachSet_or_swap a b z).resolve_right fun hzb ↦ ?_,
    fun hza ↦ ?_⟩
  · have hbr' : G.IsBridge s(b, a) := Sym2.eq_swap ▸ hbr
    have hdist := hG.dist_eq_add_one_add_of_isBridge hbr' hzb (G.self_mem_bridgeReachSet a b)
    rw [dist_self, add_zero] at hdist; omega
  · have hdist := hG.dist_eq_add_one_add_of_isBridge hbr hza (G.self_mem_bridgeReachSet b a)
    rw [dist_self, add_zero] at hdist; omega

/-- Across any edge `G.Adj a b` of a tree `G`, `G.closerVertexCard a b` equals the cardinality of
the bridge reachability component `G.bridgeReachSet a b`. -/
theorem IsTree.closerVertexCard_eq_ncard_bridgeReachSet {G : SimpleGraph V} (hT : G.IsTree)
    {a b : V} (hab : G.Adj a b) :
    G.closerVertexCard a b = (G.bridgeReachSet a b).ncard := by
  have hbr : G.IsBridge s(a, b) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hab
  rw [closerVertexCard_def, setOf_edist_lt_eq_bridgeReachSet_of_isBridge hT.connected hbr]

/-- Across any edge `G.Adj a b` of a finite tree `G`,
`G.closerVertexCard a b + G.closerVertexCard b a = Nat.card V`. -/
theorem IsTree.closerVertexCard_add_closerVertexCard [Finite V] {G : SimpleGraph V} (hT : G.IsTree)
    {a b : V} (hab : G.Adj a b) :
    G.closerVertexCard a b + G.closerVertexCard b a = Nat.card V := by
  have hbr : G.IsBridge s(a, b) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hab
  rw [hT.closerVertexCard_eq_ncard_bridgeReachSet hab,
    hT.closerVertexCard_eq_ncard_bridgeReachSet hab.symm,
    ← Set.ncard_union_eq hbr.disjoint_bridgeReachSet (Set.toFinite _) (Set.toFinite _),
    hT.connected.preconnected.bridgeReachSet_union_swap a b, Set.ncard_univ]

/-- **Wiener–Gutman Tree Theorem**: on every finite tree `G`, `G.wienerIndex = G.szegedIndex`. -/
theorem IsTree.wienerIndex_eq_szegedIndex [Fintype V] {G : SimpleGraph V} (hT : G.IsTree) :
    G.wienerIndex = G.szegedIndex := by
  classical
  rw [hT.wienerIndex_eq_sum_edge_cuts, G.szegedIndex_eq_sum_edgeSzegedWeight]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := G.mem_edgeFinset.mp he
    simp only [Sym2.lift_mk, edgeSzegedWeight_mk,
      hT.closerVertexCard_eq_ncard_bridgeReachSet hab,
      hT.closerVertexCard_eq_ncard_bridgeReachSet hab.symm]

/-- The Szeged index of the `(n + 1)`-vertex path graph `pathGraph (n + 1)` equals
`(n + 2).choose 3`. -/
theorem szegedIndex_pathGraph (n : ℕ) :
    (pathGraph (n + 1)).szegedIndex = (n + 2).choose 3 := by
  rw [← (isTree_pathGraph_add_one n).wienerIndex_eq_szegedIndex, wienerIndex_pathGraph n]

/-- Explicit Szeged index evaluation on `pathGraph 4`: `(pathGraph 4).szegedIndex = 10`. -/
theorem szegedIndex_pathGraph_four : (pathGraph 4).szegedIndex = 10 := by
  rw [szegedIndex_pathGraph 3]; decide

private lemma dist_eq_two_of_common {G : SimpleGraph V} {u v w : V} (hne : u ≠ v)
    (hnadj : ¬ G.Adj u v) (hu : G.Adj u w) (hv : G.Adj v w) : G.dist u v = 2 := by
  have he : G.edist u v = 2 := edist_eq_two_iff.mpr ⟨hne, hnadj, ⟨w, hu, hv⟩⟩
  simp [dist, he]

private def cycleGraphFourDist (i j : Fin 4) : ℕ :=
  if i = j then 0 else if (cycleGraph 4).Adj i j then 1 else 2

private lemma cycleGraph_four_dist_eq (i j : Fin 4) :
    (cycleGraph 4).dist i j = cycleGraphFourDist i j := by
  have hd02 := dist_eq_two_of_common (G := cycleGraph 4) (u := 0) (v := 2) (w := 1)
    (by decide) (by decide) (by decide) (by decide)
  have hd13 := dist_eq_two_of_common (G := cycleGraph 4) (u := 1) (v := 3) (w := 0)
    (by decide) (by decide) (by decide) (by decide)
  by_cases hab : i = j
  · subst hab; simp [cycleGraphFourDist]
  · by_cases hadj : (cycleGraph 4).Adj i j
    · simp [cycleGraphFourDist, hab, hadj, dist_eq_one_iff_adj.mpr hadj]
    · simp only [cycleGraphFourDist, hab, hadj, ↓reduceIte]
      fin_cases i <;> fin_cases j <;>
        first | exact (hab rfl).elim | exact (hadj (by decide)).elim | exact hd02 |
          exact dist_comm.trans hd02 | exact hd13 | exact dist_comm.trans hd13

private lemma wienerIndex_cycleGraph_four_eq : (cycleGraph 4).wienerIndex = 8 := by
  have h2 := (cycleGraph 4).two_mul_wienerIndex_eq_sum
  have hsum : (∑ i : Fin 4, ∑ j : Fin 4, (cycleGraph 4).dist i j) = 16 := by
    simp_rw [cycleGraph_four_dist_eq]; decide
  omega

/-- Non-acyclic separation witness: `(cycleGraph 4).wienerIndex ≠ (cycleGraph 4).szegedIndex`. -/
theorem wienerIndex_cycleGraph_four_ne_szegedIndex :
    (cycleGraph 4).wienerIndex ≠ (cycleGraph 4).szegedIndex := by
  rw [wienerIndex_cycleGraph_four_eq, szegedIndex_cycleGraph_four]; decide

end TreeTheoremAndWitnesses

/-! ### 4. Graph Substitution (`SimpleGraph.subst`) Metric and Szeged Index Theorems -/

section SubstitutionMetric

variable {I : Type*} {W : I → Type*} {Q : SimpleGraph I} {H : ∀ i : I, SimpleGraph (W i)}

private lemma substWalk_exists_baseWalk :
    ∀ {x y : Σ i : I, W i} (p : (Q.subst H).Walk x y), ∃ q : Q.Walk x.1 y.1, q.length ≤ p.length
  | _, _, .nil => ⟨.nil, le_rfl⟩
  | ⟨_, _⟩, _, .cons (v := ⟨_, _⟩) hadj r => by
    obtain ⟨q, hq⟩ := substWalk_exists_baseWalk r
    rcases subst_adj.mp hadj with ⟨hij, _⟩ | ⟨_, hQ⟩
    · cases hij; exact ⟨q, hq.trans (Nat.le_succ _)⟩
    · exact ⟨.cons hQ q, Nat.succ_le_succ hq⟩

private lemma q_edist_le_edist_subst (x y : Σ i : I, W i) :
    Q.edist x.1 y.1 ≤ (Q.subst H).edist x y :=
  le_iInf fun p ↦ let ⟨q, hq⟩ := substWalk_exists_baseWalk p; q.edist_le.trans (Nat.cast_le.mpr hq)

private lemma baseWalk_lift_of_pos [∀ k, Nonempty (W k)] :
    ∀ {i j : I} (q : Q.Walk i j), 0 < q.length →
      ∀ (u : W i) (v : W j), ∃ p : (Q.subst H).Walk ⟨i, u⟩ ⟨j, v⟩, p.length = q.length
  | _, _, .nil, hpos, _, _ => (lt_irrefl 0 hpos).elim
  | _, _, .cons hadj .nil, _, u, v =>
    ⟨.cons ((subst_adj_mk_of_ne hadj.ne).mpr hadj) .nil, rfl⟩
  | _, _, .cons (v := m) hadj (.cons hadj₂ r), _, u, v => by
    obtain ⟨p, hp⟩ := baseWalk_lift_of_pos (.cons hadj₂ r) (Nat.succ_pos _)
      (Classical.arbitrary (W m)) v
    exact ⟨.cons ((subst_adj_mk_of_ne hadj.ne).mpr hadj) p, by simp [hp]⟩

private lemma edist_subst_same_fiber_right {k i : I} (hki : k ≠ i) (w : W k) (u v : W i) :
    (Q.subst H).edist ⟨k, w⟩ ⟨i, u⟩ = (Q.subst H).edist ⟨k, w⟩ ⟨i, v⟩ := by
  suffices ∀ (u' v' : W i),
      (Q.subst H).edist ⟨k, w⟩ ⟨i, v'⟩ ≤ (Q.subst H).edist ⟨k, w⟩ ⟨i, u'⟩ from
    le_antisymm (this v u) (this u v)
  intro u' v'; refine le_iInf fun p ↦ ?_
  suffices ∀ {x y : Σ j : I, W j} (q : (Q.subst H).Walk x y), y.1 = i → x.1 ≠ i →
      ∃ r : (Q.subst H).Walk x ⟨i, v'⟩, r.length ≤ q.length by
    obtain ⟨r, hr⟩ := this p rfl hki; exact r.edist_le.trans (Nat.cast_le.mpr hr)
  intro x y q hyi hxi
  induction q with
  | nil => exact (hxi hyi).elim
  | @cons a b _ hadj _ ih =>
    rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
    by_cases hbi : b₁ = i
    · subst hbi; have hQ : Q.Adj a₁ b₁ := (subst_adj_mk_of_ne hxi).mp hadj
      exact ⟨.cons ((subst_adj_mk_of_ne hxi).mpr hQ) .nil, by simp⟩
    · obtain ⟨r, hr⟩ := ih hyi hbi; exact ⟨.cons hadj r, Nat.succ_le_succ hr⟩

/-- Between distinct fibers `i ≠ j` (with nonempty fibers),
`(Q.subst H).edist ⟨i, u⟩ ⟨j, v⟩ = Q.edist i j`. -/
theorem edist_subst_mk_of_ne [∀ k, Nonempty (W k)] {i j : I} (hij : i ≠ j)
    (u : W i) (v : W j) : (Q.subst H).edist ⟨i, u⟩ ⟨j, v⟩ = Q.edist i j := by
  refine le_antisymm ?_ (q_edist_le_edist_subst ⟨i, u⟩ ⟨j, v⟩)
  rcases eq_or_ne (Q.edist i j) ⊤ with htop | hntop
  · simp [htop]
  · obtain ⟨q, hq⟩ := exists_walk_of_edist_ne_top hntop
    have hpos : 0 < q.length := by cases q with | nil => exact (hij rfl).elim | cons => simp
    obtain ⟨p, hp⟩ := baseWalk_lift_of_pos q hpos u v
    exact p.edist_le.trans_eq (by rw [hp, hq])

/-- When `Q.Adj i j` and fibers are nonempty, distinct non-adjacent `u ≠ v` in `H i` lie at
extended distance `2` in `Q.subst H`. -/
theorem edist_subst_mk_same_eq_two_of_adj [∀ k, Nonempty (W k)] {i j : I} (hadj : Q.Adj i j)
    {u v : W i} (huv : u ≠ v) (hnadj : ¬ (H i).Adj u v) :
    (Q.subst H).edist ⟨i, u⟩ ⟨i, v⟩ = 2 :=
  let w : W j := Classical.arbitrary (W j)
  edist_eq_two_iff.mpr ⟨fun h ↦ huv (eq_of_heq (Sigma.mk.inj_iff.mp h).2), by simpa using hnadj,
    ⟨⟨j, w⟩, (subst_adj_mk_of_ne hadj.ne).mpr hadj, (subst_adj_mk_of_ne hadj.ne).mpr hadj⟩⟩

/-- Intra-fiber extended distance in `Q.subst H` when `Q.Adj i j`: `0` on the diagonal, `1` on
edges of `H i`, and `2` on distinct non-edges of `H i`. -/
theorem edist_subst_mk_same_of_adj [∀ k, Nonempty (W k)] {i j : I} (hadj : Q.Adj i j)
    [DecidableEq (W i)] [DecidableRel (H i).Adj] (u v : W i) :
    (Q.subst H).edist ⟨i, u⟩ ⟨i, v⟩ = if u = v then 0 else if (H i).Adj u v then 1 else 2 := by
  split_ifs with huv hadjH
  · subst huv; exact edist_self
  · exact edist_eq_one_iff_adj.mpr (subst_adj_mk_same.mpr hadjH)
  · exact edist_subst_mk_same_eq_two_of_adj hadj huv hadjH

/-- `Q.subst H` is connected when `Q` is connected on nonempty `I` with nonempty fibers and either
`Nontrivial I` or every `H i` is connected. -/
theorem connected_subst [Nonempty I] [∀ k, Nonempty (W k)] (hQ : Q.Connected)
    (hH : Nontrivial I ∨ ∀ i, (H i).Connected) : (Q.subst H).Connected where
  nonempty := let ⟨i₀⟩ := ‹Nonempty I›; let ⟨w₀⟩ := ‹∀ k, Nonempty (W k)› i₀; ⟨⟨i₀, w₀⟩⟩
  preconnected := by
    rintro ⟨i, u⟩ ⟨j, v⟩
    by_cases hij : i = j
    · subst hij; rcases hH with hnt | hall
      · obtain ⟨k, hik⟩ := exists_ne i; let w : W k := Classical.arbitrary (W k)
        have h1 : (Q.subst H).Reachable ⟨i, u⟩ ⟨k, w⟩ := edist_ne_top_iff_reachable.mp
          (by rw [edist_subst_mk_of_ne hik.symm]; exact edist_ne_top_iff_reachable.mpr (hQ i k))
        have h2 : (Q.subst H).Reachable ⟨k, w⟩ ⟨i, v⟩ := edist_ne_top_iff_reachable.mp
          (by rw [edist_subst_mk_of_ne hik]; exact edist_ne_top_iff_reachable.mpr (hQ k i))
        exact h1.trans h2
      · obtain ⟨p⟩ := hall i u v; exact ⟨p.map (Embedding.substFiber Q H i).toHom⟩
    · exact edist_ne_top_iff_reachable.mp
        (by rw [edist_subst_mk_of_ne hij]; exact edist_ne_top_iff_reachable.mpr (hQ i j))

end SubstitutionMetric

/-! ### 5. Closer-Vertex Counts and Szeged Index of Graph Substitutions -/

section SubstitutionSzeged

variable {I : Type*} {W : I → Type*} {Q : SimpleGraph I} {H : ∀ i : I, SimpleGraph (W i)}

private lemma setOf_edist_lt_subst_same_of_adj [∀ k, Nonempty (W k)] {i : I}
    (hadj : ∃ j, Q.Adj i j) {u v : W i} (huv : (H i).Adj u v) :
    {x : Σ k, W k | (Q.subst H).edist x ⟨i, u⟩ < (Q.subst H).edist x ⟨i, v⟩} =
      Sigma.mk i '' insert u ((H i).neighborSet u \ insert v ((H i).neighborSet v)) := by
  classical
  obtain ⟨j, hij⟩ := hadj; ext ⟨k, w⟩
  simp only [Set.mem_ofPred_eq, Set.mem_image, Sigma.mk.inj_iff]
  by_cases hki : k = i
  · subst hki; rw [edist_subst_mk_same_of_adj hij w u, edist_subst_mk_same_of_adj hij w v]
    constructor
    · intro hlt; refine ⟨w, ?_, rfl, HEq.rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_sdiff, mem_neighborSet]
      by_cases hwu : w = u
      · exact Or.inl hwu
      · by_cases hwv : w = v
        · subst hwv; simp [hwu] at hlt
        · right
          by_cases hadju : (H k).Adj w u <;> by_cases hadjv : (H k).Adj w v <;>
            simp only [hwu, hwv, hadju, hadjv, ↓reduceIte] at hlt
          · exact (lt_irrefl _ hlt).elim
          · exact ⟨hadju.symm, fun h ↦ h.elim hwv fun hv' ↦ hadjv hv'.symm⟩
          · exact (not_lt_of_ge (by decide : (1 : ℕ∞) ≤ 2) hlt).elim
          · exact (lt_irrefl _ hlt).elim
    · rintro ⟨w', hw', _, hw_eq⟩; cases eq_of_heq hw_eq
      simp only [Set.mem_insert_iff, Set.mem_sdiff, mem_neighborSet, not_or] at hw'
      rcases hw' with rfl | ⟨hadju, hwv, hnadjv⟩
      · simp [huv.ne, huv]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hadju.ne.symm h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hadju.symm).elim,
          ite_eq_right_iff.mpr fun h ↦ (hwv h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hnadjv h.symm).elim]
        decide
  · refine ⟨fun hlt ↦ ?_, fun ⟨_, _, hik, _⟩ ↦ (hki hik.symm).elim⟩
    rw [edist_subst_same_fiber_right hki w u v] at hlt; exact (lt_irrefl _ hlt).elim

/-- **Intra-fiber closer-vertex count in `Q.subst H`**: for `(H i).Adj u v` when `∃ j, Q.Adj i j`,
`closerVertexCard ⟨i, u⟩ ⟨i, v⟩ = (H i).degree u - ((H i).neighborFinset u ∩
(H i).neighborFinset v).card`. -/
theorem closerVertexCard_subst_same_of_adj {i : I} [Fintype (W i)] [∀ k, Nonempty (W k)]
    [DecidableEq (W i)] [DecidableRel (H i).Adj] (hadj : ∃ j, Q.Adj i j)
    {u v : W i} (huv : (H i).Adj u v) :
    (Q.subst H).closerVertexCard ⟨i, u⟩ ⟨i, v⟩ =
      (H i).degree u - ((H i).neighborFinset u ∩ (H i).neighborFinset v).card := by
  let A := (H i).neighborFinset u; let B := (H i).neighborFinset v
  let S : Finset (W i) := insert u ((A \ B).erase v)
  have hS_coe : (S : Set (W i)) =
      insert u ((H i).neighborSet u \ insert v ((H i).neighborSet v)) := by
    ext w; simp only [S, A, B, Finset.mem_coe, Finset.mem_insert, Finset.mem_erase,
      Finset.mem_sdiff, mem_neighborFinset, Set.mem_insert_iff, Set.mem_sdiff, mem_neighborSet]
    tauto
  rw [closerVertexCard_def, setOf_edist_lt_subst_same_of_adj hadj huv, ← hS_coe,
    Set.ncard_image_of_injective _ sigma_mk_injective, Set.ncard_coe_finset]
  have hu_not : u ∉ (A \ B).erase v := fun h ↦
    (H i).loopless.irrefl u (((H i).mem_neighborFinset u u).mp (Finset.mem_sdiff.mp
      (Finset.mem_erase.mp h).2).1)
  have hv_mem : v ∈ A \ B := Finset.mem_sdiff.mpr
    ⟨((H i).mem_neighborFinset u v).mpr huv,
     fun h ↦ (H i).loopless.irrefl v (((H i).mem_neighborFinset v v).mp h)⟩
  have hcard1 : S.card = (A \ B).card := by
    dsimp only [S]; rw [Finset.card_insert_of_notMem hu_not, Finset.card_erase_add_one hv_mem]
  have hcard2 : (A \ B).card + (A ∩ B).card = (H i).degree u := by
    rw [Finset.card_sdiff_add_card_inter, ← (H i).card_neighborFinset_eq_degree]
  rw [hcard1]; exact Nat.eq_sub_of_add_eq hcard2

/-- When `H i = ⊤`, `(Q.subst H).closerVertexCard ⟨i, u⟩ ⟨i, v⟩ = 1` for `u ≠ v`. -/
theorem closerVertexCard_subst_same_of_eq_top {i : I} (hHi : H i = ⊤) {u v : W i} (huv : u ≠ v) :
    (Q.subst H).closerVertexCard ⟨i, u⟩ ⟨i, v⟩ = 1 := by
  have hset : {x : Σ k, W k | (Q.subst H).edist x ⟨i, u⟩ < (Q.subst H).edist x ⟨i, v⟩} =
      {⟨i, u⟩} := by
    ext ⟨k, w⟩; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Sigma.mk.inj_iff]
    constructor
    · intro hlt; by_cases hki : k = i
      · subst hki; refine ⟨rfl, heq_of_eq ?_⟩; by_contra hwu
        have hadj_wu : (H k).Adj w u := by rw [hHi]; exact hwu
        rw [edist_eq_one_iff_adj.mpr (subst_adj_mk_same.mpr hadj_wu)] at hlt
        by_cases hwv : w = v
        · subst hwv; simp at hlt
        · have hadj_wv : (H k).Adj w v := by rw [hHi]; exact hwv
          rw [edist_eq_one_iff_adj.mpr (subst_adj_mk_same.mpr hadj_wv)] at hlt
          exact lt_irrefl _ hlt
      · rw [edist_subst_same_fiber_right hki w u v] at hlt; exact (lt_irrefl _ hlt).elim
    · rintro ⟨rfl, hw⟩; cases eq_of_heq hw
      have hadj_uv : (H k).Adj w v := by rw [hHi]; exact huv
      rw [edist_self, edist_eq_one_iff_adj.mpr (subst_adj_mk_same.mpr hadj_uv)]; decide
  rw [closerVertexCard_def, hset, Set.ncard_singleton]

/-- **Inter-fiber closer-vertex count in `Q.subst H`** across `hij : Q.Adj i j`. -/
theorem closerVertexCard_subst_of_adj [Fintype I] [DecidableEq I] [∀ k, Fintype (W k)]
    [∀ k, Nonempty (W k)] {i j : I} (hij : Q.Adj i j) [DecidableRel (H j).Adj]
    (u : W i) (v : W j) :
    (Q.subst H).closerVertexCard ⟨i, u⟩ ⟨j, v⟩ =
      (Fintype.card (W j) - (H j).degree v) +
        ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j ∧ Q.edist k i < Q.edist k j),
          Fintype.card (W k) := by
  classical
  let P (x : Σ k, W k) : Prop := (Q.subst H).edist x ⟨i, u⟩ < (Q.subst H).edist x ⟨j, v⟩
  rw [closerVertexCard_eq_card_filter_edist]
  have hsum_sigma : (Finset.univ.filter P).card =
      ∑ k : I, (Finset.univ.filter fun w : W k ↦ P ⟨k, w⟩).card := by
    simp only [Finset.card_eq_sum_ones, Fintype.sum_sigma, Finset.sum_filter]
  change (Finset.univ.filter P).card = _
  rw [hsum_sigma, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨hij.ne.symm, Finset.mem_univ j⟩)]
  have hcard_i : (Finset.univ.filter fun w : W i ↦ P ⟨i, w⟩).card = 1 := by
    have heq : (Finset.univ.filter fun w : W i ↦ P ⟨i, w⟩) = {u} := by
      ext w; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        edist_eq_one_iff_adj.mpr ((subst_adj_mk_of_ne hij.ne).mpr hij)]
      refine ⟨fun hlt ↦ by_contra fun hne ↦ not_le_of_gt hlt (Order.one_le_iff_pos.mpr
        (edist_pos_of_ne fun h ↦ hne (eq_of_heq (Sigma.mk.inj_iff.mp h).2))), ?_⟩
      rintro rfl; rw [edist_self]; decide
    rw [heq, Finset.card_singleton]
  have hcard_j : (Finset.univ.filter fun w : W j ↦ P ⟨j, w⟩).card =
        Fintype.card (W j) - (1 + (H j).degree v) := by
    have heq : (Finset.univ.filter fun w : W j ↦ P ⟨j, w⟩) =
          Finset.univ \ insert v ((H j).neighborFinset v) := by
      ext w; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, mem_neighborFinset, not_or,
        edist_eq_one_iff_adj.mpr ((subst_adj_mk_of_ne hij.ne.symm).mpr hij.symm),
        edist_subst_mk_same_of_adj hij.symm w v]
      by_cases hwv : w = v
      · subst hwv; simp
      · by_cases hadj : (H j).Adj w v
        · simp [hwv, hadj, hadj.symm]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hwv h).elim,
            ite_eq_right_iff.mpr fun h ↦ (hadj h).elim]
          exact ⟨fun _ ↦ ⟨hwv, fun h ↦ hadj h.symm⟩, fun _ ↦ (by decide : (1 : ℕ∞) < 2)⟩
    have hv_not : v ∉ (H j).neighborFinset v :=
      fun h ↦ (H j).loopless.irrefl v (((H j).mem_neighborFinset v v).mp h)
    rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_insert_of_notMem hv_not, (H j).card_neighborFinset_eq_degree, add_comm]
  have hdeg_lt : (H j).degree v < Fintype.card (W j) := (H j).degree_lt_card_verts v
  have hrest : (∑ k ∈ (Finset.univ.erase i).erase j,
      (Finset.univ.filter fun w : W k ↦ P ⟨k, w⟩).card) =
      ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j ∧ Q.edist k i < Q.edist k j),
        Fintype.card (W k) := by
    rw [Finset.sum_filter]
    have hsub : ∀ k ∈ (Finset.univ.erase i).erase j,
        (Finset.univ.filter fun w : W k ↦ P ⟨k, w⟩).card =
          if k ≠ i ∧ k ≠ j ∧ Q.edist k i < Q.edist k j then Fintype.card (W k) else 0 := by
      intro k hk
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hfilt : (Finset.univ.filter fun w : W k ↦ P ⟨k, w⟩) =
          Finset.univ.filter fun _ : W k ↦ Q.edist k i < Q.edist k j := by
        ext w; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and,
          edist_subst_mk_of_ne hki w u, edist_subst_mk_of_ne hkj w v]
      rw [hfilt]; by_cases hlt : Q.edist k i < Q.edist k j <;> simp [hki, hkj, hlt]
    rw [Finset.sum_congr rfl hsub]
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_and_or, not_not] at hk
    rcases hk with rfl | rfl <;> simp
  rw [hcard_i, hcard_j, hrest]; omega

private lemma sum_card_sub_degree_eq {α : Type*} [Fintype α] (K : SimpleGraph α)
    [DecidableRel K.Adj] :
    (∑ v : α, (Fintype.card α - K.degree v)) = Fintype.card α ^ 2 - 2 * #K.edgeFinset := by
  have hle : ∀ v : α, K.degree v ≤ Fintype.card α := fun v ↦ (K.degree_lt_card_verts v).le
  have hadd : (∑ v : α, (Fintype.card α - K.degree v)) + ∑ v : α, K.degree v =
      Fintype.card α ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hle v),
      Finset.sum_const, Finset.card_univ, smul_eq_mul, sq]
  rw [K.sum_degrees_eq_twice_card_edges] at hadd; omega

/-- **General Substitution Szeged Theorem**: exact Szeged index formula for `Q.subst H` over any
finite connected nontrivial quotient `Q` (of arbitrary diameter) and any finite nonempty fiber
graphs `H i`. -/
theorem szegedIndex_subst_of_nontrivial [Fintype I] [Nontrivial I] [DecidableEq I]
    [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] [DecidableRel Q.Adj]
    [∀ i, DecidableEq (W i)] [∀ i, DecidableRel (H i).Adj] (hQ : Q.Connected) :
    (Q.subst H).szegedIndex =
      (∑ i : I, ∑ e ∈ (H i).edgeFinset,
        Sym2.lift ⟨fun u v ↦
          ((H i).degree u - ((H i).neighborFinset u ∩ (H i).neighborFinset v).card) *
            ((H i).degree v - ((H i).neighborFinset v ∩ (H i).neighborFinset u).card),
          fun _ _ ↦ mul_comm _ _⟩ e) +
      ∑ e ∈ Q.edgeFinset,
        Sym2.lift ⟨fun i j ↦
          ((Fintype.card (W j) ^ 2 - 2 * #(H j).edgeFinset) +
            Fintype.card (W j) *
              ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j ∧ Q.edist k i < Q.edist k j),
                Fintype.card (W k)) *
          ((Fintype.card (W i) ^ 2 - 2 * #(H i).edgeFinset) +
            Fintype.card (W i) *
              ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j ∧ k ≠ i ∧ Q.edist k j < Q.edist k i),
                Fintype.card (W k)),
          fun _ _ ↦ mul_comm _ _⟩ e := by
  have hex_adj : ∀ i : I, ∃ j : I, Q.Adj i j := fun i ↦ by
    obtain ⟨k, hik⟩ := exists_ne i; obtain ⟨p⟩ := hQ i k
    cases p with | nil => exact (hik.symm rfl).elim | cons hadj _ => exact ⟨_, hadj⟩
  have h2G : 2 * (Q.subst H).szegedIndex =
      (∑ i : I, ∑ u : W i, ∑ v ∈ (H i).neighborFinset u,
        (Q.subst H).closerVertexCard ⟨i, u⟩ ⟨i, v⟩ *
          (Q.subst H).closerVertexCard ⟨i, v⟩ ⟨i, u⟩) +
      (∑ i : I, ∑ j ∈ Q.neighborFinset i, ∑ u : W i, ∑ v : W j,
        (Q.subst H).closerVertexCard ⟨i, u⟩ ⟨j, v⟩ *
          (Q.subst H).closerVertexCard ⟨j, v⟩ ⟨i, u⟩) := by
    rw [(Q.subst H).two_mul_szegedIndex_eq_sum_adj, Fintype.sum_sigma]
    have hsplit : ∀ (i : I) (u : W i),
        (∑ y ∈ (Q.subst H).neighborFinset ⟨i, u⟩,
          (Q.subst H).closerVertexCard ⟨i, u⟩ y * (Q.subst H).closerVertexCard y ⟨i, u⟩) =
          (∑ v ∈ (H i).neighborFinset u,
            (Q.subst H).closerVertexCard ⟨i, u⟩ ⟨i, v⟩ *
              (Q.subst H).closerVertexCard ⟨i, v⟩ ⟨i, u⟩) +
          (∑ j ∈ Q.neighborFinset i, ∑ v : W j,
            (Q.subst H).closerVertexCard ⟨i, u⟩ ⟨j, v⟩ *
              (Q.subst H).closerVertexCard ⟨j, v⟩ ⟨i, u⟩) :=
      fun i u ↦ by
      have hnf : (Q.subst H).neighborFinset ⟨i, u⟩ =
          Finset.univ.filter fun y ↦ (Q.subst H).Adj ⟨i, u⟩ y := by ext y; simp
      rw [hnf, Finset.sum_filter, Fintype.sum_sigma,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · have hni : (H i).neighborFinset u = Finset.univ.filter fun v ↦ (H i).Adj u v := by
          ext v; simp
        simp [hni, Finset.sum_filter]
      · have hQ_erase : Finset.univ.erase i = Finset.univ.filter (fun j : I ↦ j ≠ i) := by
          ext j; simp
        have hQ_neigh : Q.neighborFinset i =
            (Finset.univ.filter fun j : I ↦ j ≠ i).filter (fun j ↦ Q.Adj i j) := by
          ext j; simp only [mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ ⟨h.ne.symm, h⟩, fun h ↦ h.2⟩
        rw [hQ_erase, hQ_neigh, Finset.sum_filter (p := fun j ↦ Q.Adj i j)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : i ≠ j := (Finset.mem_filter.mp hj).2.symm
        by_cases hadj : Q.Adj i j <;> simp [subst_adj_mk_of_ne hji, hadj]
    rw [Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_congr rfl fun u _ ↦ hsplit i u, Finset.sum_add_distrib],
      Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  refine Nat.mul_left_cancel (by decide : 0 < 2) ?_
  rw [h2G, Nat.mul_add]
  congr 1
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [two_mul_sum_edgeFinset_lift (H i)]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    have huv : (H i).Adj u v := ((H i).mem_neighborFinset u v).mp hv
    rw [closerVertexCard_subst_same_of_adj (hex_adj i) huv,
      closerVertexCard_subst_same_of_adj (hex_adj i) huv.symm]
  · rw [two_mul_sum_edgeFinset_lift Q]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : Q.Adj i j := (Q.mem_neighborFinset i j).mp hj
    let ci := ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j ∧ Q.edist k i < Q.edist k j),
      Fintype.card (W k)
    let cj := ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j ∧ k ≠ i ∧ Q.edist k j < Q.edist k i),
      Fintype.card (W k)
    have heval : ∀ (u : W i) (v : W j),
        (Q.subst H).closerVertexCard ⟨i, u⟩ ⟨j, v⟩ *
          (Q.subst H).closerVertexCard ⟨j, v⟩ ⟨i, u⟩ =
          ((Fintype.card (W j) - (H j).degree v) + ci) *
            ((Fintype.card (W i) - (H i).degree u) + cj) := fun u v ↦ by
      rw [closerVertexCard_subst_of_adj hij u v, closerVertexCard_subst_of_adj hij.symm v u]
    simp_rw [heval, ← Finset.sum_mul, ← Finset.mul_sum]
    congr 1 <;>
      rw [Finset.sum_add_distrib, sum_card_sub_degree_eq, Finset.sum_const, Finset.card_univ,
        smul_eq_mul]

end SubstitutionSzeged

section CompleteFiberDiamTwo

variable {I : Type*} {W : I → Type*} {Q : SimpleGraph I}

private lemma closer_filter_eq_adj_compl_of_edist_le_two [Fintype I] [DecidableEq I]
    [DecidableRel Q.Adj] (hQ : ∀ a b : I, Q.edist a b ≤ 2) (i j : I) :
    Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j ∧ Q.edist k i < Q.edist k j) =
      Finset.univ.filter (fun k ↦ Q.Adj k i ∧ Qᶜ.Adj k j) := by
  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, compl_adj]
  constructor
  · rintro ⟨hki, hkj, hlt⟩
    have hlt2 : Q.edist k i < 2 := hlt.trans_le (hQ k j)
    have hle1 : Q.edist k i ≤ 1 := by
      rw [← one_add_one_eq_two] at hlt2; exact (ENat.lt_add_one_iff ENat.one_ne_top).mp hlt2
    have hed1 : Q.edist k i = 1 :=
      le_antisymm hle1 (Order.one_le_iff_pos.mpr (edist_pos_of_ne hki))
    refine ⟨edist_eq_one_iff_adj.mp hed1, hkj, fun hadj_kj ↦ ?_⟩
    rw [hed1, edist_eq_one_iff_adj.mpr hadj_kj] at hlt; exact lt_irrefl _ hlt
  · rintro ⟨hadj_ki, hkj, hnadj_kj⟩
    have hed1 : Q.edist k i = 1 := edist_eq_one_iff_adj.mpr hadj_ki
    have hnot_le1 : ¬ Q.edist k j ≤ 1 := by rw [edist_le_one_iff_adj_or_eq]; tauto
    exact ⟨hadj_ki.ne, hkj, hed1 ▸ lt_of_not_ge hnot_le1⟩

private lemma top_degree_sub_inter {α : Type*} [Fintype α] [DecidableEq α] {u v : α}
    (hne : u ≠ v) :
    (⊤ : SimpleGraph α).degree u -
      ((⊤ : SimpleGraph α).neighborFinset u ∩ (⊤ : SimpleGraph α).neighborFinset v).card = 1 := by
  have hinter : ((⊤ : SimpleGraph α).neighborFinset u ∩ (⊤ : SimpleGraph α).neighborFinset v) =
      (Finset.univ.erase u).erase v := by
    ext w; simp only [Finset.mem_inter, mem_neighborFinset, top_adj, Finset.mem_erase,
      Finset.mem_univ, and_true, ne_comm]; exact and_comm
  have h2le : 2 ≤ Fintype.card α :=
    Finset.one_lt_card_iff.mpr ⟨u, v, Finset.mem_univ u, Finset.mem_univ v, hne⟩
  rw [IsRegularOfDegree.top u, hinter,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩),
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  omega

/-- **Complete-Fiber Diameter-`≤ 2` Substitution Szeged Theorem (unordered-edge form)**: exact
closed-form Szeged index of `Q.subst (fun i ↦ ⊤)` when `∀ i j, Q.edist i j ≤ 2`. -/
theorem szegedIndex_subst_top_of_edist_le_two [Fintype I] [DecidableEq I]
    [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] [DecidableRel Q.Adj]
    (hQ : ∀ i j : I, Q.edist i j ≤ 2) :
    (Q.subst fun i ↦ (⊤ : SimpleGraph (W i))).szegedIndex =
      (∑ i : I, (⊤ : SimpleGraph (W i)).szegedIndex) +
        ∑ e ∈ Q.edgeFinset,
          Sym2.lift ⟨fun i j ↦
            ((∑ k ∈ Finset.univ.filter (fun k ↦ Q.Adj k i ∧ Qᶜ.Adj k j),
                Fintype.card (W k)) + 1) *
              ((∑ k ∈ Finset.univ.filter (fun k ↦ Qᶜ.Adj k i ∧ Q.Adj k j),
                  Fintype.card (W k)) + 1) *
              Fintype.card (W i) * Fintype.card (W j),
            fun i j ↦ by
              have hswap : ∀ a b : I,
                  (fun k ↦ Qᶜ.Adj k a ∧ Q.Adj k b) = (fun k ↦ Q.Adj k b ∧ Qᶜ.Adj k a) :=
                fun _ _ ↦ funext fun _ ↦ propext and_comm
              simp only [hswap]; ring⟩ e := by
  classical
  rcases subsingleton_or_nontrivial I with hsub | hnt
  · have hQ_emp : Q.edgeFinset = ∅ := by
      ext e; induction e using Sym2.ind with | _ a b => simp [Subsingleton.elim a b]
    rw [hQ_emp, Finset.sum_empty, add_zero]
    cases isEmpty_or_nonempty I with
    | inl hemp =>
      have : IsEmpty (Σ i : I, W i) := ⟨fun x ↦ hemp.false x.1⟩
      rw [szegedIndex_of_subsingleton, Finset.sum_eq_zero fun i _ ↦ (hemp.false i).elim]
    | inr hne =>
      obtain ⟨i₀⟩ := hne
      let _ : Unique I := ⟨⟨i₀⟩, fun j ↦ Subsingleton.elim j i₀⟩
      let iso : (Q.subst fun i ↦ (⊤ : SimpleGraph (W i))) ≃g (⊤ : SimpleGraph (W default)) :=
        { toEquiv := Equiv.uniqueSigma W
          map_rel_iff' := fun {x y} ↦ by
            rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
            cases Subsingleton.elim i default; cases Subsingleton.elim j default; simp }
      rw [iso.symm.szegedIndex_eq, Fintype.sum_unique]
  · have hconn : Q.Connected := ⟨fun i j ↦ edist_ne_top_iff_reachable.mp
      (ne_top_of_le_ne_top (by decide : (2 : ℕ∞) ≠ ⊤) (hQ i j))⟩
    rw [szegedIndex_subst_of_nontrivial hconn]; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(⊤ : SimpleGraph (W i)).szegedIndex_eq_sum_edgeSzegedWeight]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      induction e using Sym2.ind with | _ u v =>
        have hne : u ≠ v := ((⊤ : SimpleGraph (W i)).mem_edgeSet.mp (mem_edgeFinset.mp he)).ne
        simp only [Sym2.lift_mk, top_degree_sub_inter hne, top_degree_sub_inter hne.symm,
          edgeSzegedWeight_mk, closerVertexCard_top_of_ne hne, closerVertexCard_top_of_ne hne.symm]
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ i j =>
        have hm : ∀ k : I, Fintype.card (W k) ^ 2 - 2 * #(⊤ : SimpleGraph (W k)).edgeFinset =
            Fintype.card (W k) := fun k ↦ by
          rw [← sum_card_sub_degree_eq (⊤ : SimpleGraph (W k))]
          have h1 : ∀ w : W k,
              Fintype.card (W k) - (⊤ : SimpleGraph (W k)).degree w = 1 := fun w ↦ by
            have hpos : 1 ≤ Fintype.card (W k) := Fintype.card_pos
            rw [IsRegularOfDegree.top w]; omega
          rw [Finset.sum_congr rfl fun w _ ↦ h1 w, Finset.sum_const, Finset.card_univ,
            smul_eq_mul, mul_one]
        have hf1 := closer_filter_eq_adj_compl_of_edist_le_two hQ i j
        have hf2 : Finset.univ.filter (fun k ↦ k ≠ j ∧ k ≠ i ∧ Q.edist k j < Q.edist k i) =
            Finset.univ.filter (fun k ↦ Qᶜ.Adj k i ∧ Q.Adj k j) := by
          rw [closer_filter_eq_adj_compl_of_edist_le_two hQ j i]; ext k; simp [and_comm]
        simp only [Sym2.lift_mk]; rw [hm j, hm i, hf1, hf2]; ring

private lemma sum_edgeFinset_lift_eq_sum_lt {α : Type*} [Fintype α] [LinearOrder α]
    (K : SimpleGraph α) [DecidableRel K.Adj] (f : α → α → ℕ) (hf : ∀ a b, f a b = f b a) :
    (∑ e ∈ K.edgeFinset, Sym2.lift ⟨f, hf⟩ e) =
      ∑ i : α, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ K.Adj i j), f i j := by
  rw [← Finset.sum_sigma (s := Finset.univ)
    (t := fun i : α ↦ Finset.univ.filter (fun j ↦ i < j ∧ K.Adj i j)) (f := fun p ↦ f p.1 p.2)]
  symm
  refine Finset.sum_bij (fun p _ ↦ s(p.1, p.2))
    (fun p hp ↦ K.mem_edgeFinset.mpr (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2.2)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun e he ↦ ?_) (fun _ _ ↦ rfl)
  · have hlt₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2.1
    have hlt₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2.1
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Sigma.ext h1 (heq_of_eq h2)
    · exact (lt_asymm hlt₁ (h1 ▸ h2 ▸ hlt₂)).elim
  · induction e using Sym2.ind with | _ a b =>
      have hab : K.Adj a b := K.mem_edgeFinset.mp he
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ a,
          Finset.mem_filter.mpr ⟨Finset.mem_univ b, hlt, hab⟩⟩, rfl⟩
      · exact (K.loopless.irrefl a hab).elim
      · exact ⟨⟨b, a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ b,
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, hgt, hab.symm⟩⟩, Sym2.eq_swap⟩

/-- **Complete-Fiber Diameter-`≤ 2` Substitution Szeged Theorem (linearly ordered index form)**:
for a linearly ordered finite index type `I`, nonempty finite fibers `W i`, and `Q : SimpleGraph I`
with `∀ i j, Q.edist i j ≤ 2`, `(Q.subst fun i ↦ (⊤ : SimpleGraph (W i))).szegedIndex` evaluates to
the sum of `(⊤ : SimpleGraph (W i)).szegedIndex` plus the ordered-edge sum over `i < j`. -/
theorem szegedIndex_subst_top_linearOrder_of_edist_le_two [Fintype I] [LinearOrder I]
    [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] [DecidableRel Q.Adj]
    (hQ : ∀ i j : I, Q.edist i j ≤ 2) :
    (Q.subst fun i ↦ (⊤ : SimpleGraph (W i))).szegedIndex =
      (∑ i : I, (⊤ : SimpleGraph (W i)).szegedIndex) +
        ∑ i : I, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ Q.Adj i j),
          ((∑ k ∈ Finset.univ.filter (fun k ↦ Q.Adj k i ∧ Qᶜ.Adj k j),
              Fintype.card (W k)) + 1) *
            ((∑ k ∈ Finset.univ.filter (fun k ↦ Qᶜ.Adj k i ∧ Q.Adj k j),
                Fintype.card (W k)) + 1) *
            Fintype.card (W i) * Fintype.card (W j) := by
  rw [szegedIndex_subst_top_of_edist_le_two hQ, sum_edgeFinset_lift_eq_sum_lt Q]

end CompleteFiberDiamTwo

end SimpleGraph
