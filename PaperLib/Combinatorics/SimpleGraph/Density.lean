module

public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.SimpleGraph.GallaiTree
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Fractional Subgraph Density, Maximal $2$-Density, Mixed $2$-Density, and Strictly $2$-Balanced

Fractional subgraph density invariants on finite simple graphs `[Finite V]` (specializing
seamlessly to `[Fintype V]`), guarding empty and small vertex sets cleanly in `ℝ`:
`SimpleGraph.maximalDensity` ($m$), `SimpleGraph.maximalAlphaDensity` ($m_\alpha$, specializing to
`maximalOneDensity` $m_1$ and `maximalFourThirdsDensity` $m_{4/3}$),
`SimpleGraph.maximalTwoDensity` ($m_2$), acyclicity and unicyclic cycle-graph characterizations,
`SimpleGraph.mixedTwoDensity` ($m_2(H_1, H_2)$) with sandwich bounds,
`SimpleGraph.IsStrictlyTwoBalanced` structure theory, and concrete `[Nontrivial]` witnesses.

## Main declarations

- `SimpleGraph.maximalDensity`, `maximalDensity_def`, `maximalDensity_le_iff`,
  `maximalDensity_lt_iff`, `maximalDensity_le_iff_forall_subgraph`,
  `maximalDensity_le_of_isContained`, `Iso.maximalDensity_eq`
- `SimpleGraph.maximalAlphaDensity`, `maximalAlphaDensity_def`, `maximalOneDensity`,
  `maximalFourThirdsDensity`, `maximalAlphaDensity_le_iff`, `maximalAlphaDensity_lt_iff`,
  `maximalAlphaDensity_le_of_isContained`, `maximalOneDensity_le_maximalDensity_add_half`
- `SimpleGraph.maximalTwoDensity`, `maximalTwoDensity_def`, `maximalTwoDensity_le_iff`,
  `maximalTwoDensity_lt_iff`, `maximalTwoDensity_le_iff_forall_subgraph`,
  `maximalTwoDensity_le_of_isContained`, `Iso.maximalTwoDensity_eq`, `maximalTwoDensity_top`,
  `maximalTwoDensity_cycleGraph`, `one_lt_maximalTwoDensity_iff_not_isAcyclic`
- `SimpleGraph.nonempty_iso_cycleGraph_of_connected_of_two_le_degree_of_ncard_edgeSet_le`,
  `maximalTwoDensity_le_three_halves_of_isBipartite_of_iso_cycleGraph`,
  `exists_two_cycles_of_connected_of_card_lt_ncard_edgeSet`
- `SimpleGraph.mixedTwoDensity`, `mixedTwoDensity_def`,
  `maximalTwoDensity_le_mixedTwoDensity`, `mixedTwoDensity_le_maximalTwoDensity`,
  `maximalTwoDensity_lt_mixedTwoDensity`, `mixedTwoDensity_lt_maximalTwoDensity`
- `SimpleGraph.IsStrictlyTwoBalanced`, `isStrictlyTwoBalanced_def`, `isStrictlyTwoBalanced_iff`,
  `exists_isStrictlyTwoBalanced_subgraph`, `exists_isStrictlyTwoBalanced_subgraph_of_one_lt`,
  `IsStrictlyTwoBalanced.connected`, `IsStrictlyTwoBalanced.maximalTwoDensity_le_degree`,
  `IsStrictlyTwoBalanced.two_le_degree`, `isStrictlyTwoBalanced_cycleGraph`,
  `isStrictlyTwoBalanced_top`
- Concrete witnesses: `maximalTwoDensity_completeGraph_fin_three`,
  `maximalTwoDensity_cycleGraph_four`, `maximalTwoDensity_completeGraph_fin_four`,
  `maximalTwoDensity_pathGraph_three`, `isStrictlyTwoBalanced_completeGraph_fin_three`,
  `isStrictlyTwoBalanced_cycleGraph_four`, `isStrictlyTwoBalanced_completeGraph_fin_four`,
  `not_isStrictlyTwoBalanced_pathGraph_four`

## References

* Micha Christoph, Anders Martinsson, Raphael Steiner, Yuval Wigderson, *Resolution of the
  Kohayakawa-Kreuter conjecture*, arXiv:2402.03045 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset SimpleGraph

namespace SimpleGraph

variable {V W : Type*}

/-! ### Private Helpers -/

private lemma two_mul_choose_two_real (n : ℕ) :
    (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  cases n with
  | zero => simp
  | succ k =>
    have hnat : 2 * (k + 1).choose 2 = (k + 1) * k := by
      rw [Nat.choose_two_right]
      simpa using Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd
    have hcast : ((2 * (k + 1).choose 2 : ℕ) : ℝ) = ((k + 1) * k : ℕ) := by exact_mod_cast hnat
    push_cast at hcast ⊢; linarith

private lemma ncard_edgeSet_eq_card_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeSet.ncard = #G.edgeFinset := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

private lemma ncard_edgeSet_le_of_copy [Finite V] {H : SimpleGraph W}
    {G : SimpleGraph V} (f : Copy H G) : H.edgeSet.ncard ≤ G.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f.mapEdgeSet f.mapEdgeSet.injective

private lemma Iso.ncard_edgeSet_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard :=
  le_antisymm (ncard_edgeSet_le_of_copy e.toCopy) (ncard_edgeSet_le_of_copy e.symm.toCopy)

private lemma ncard_edgeSet_induce_le_map [Finite V] {H : SimpleGraph W}
    {G : SimpleGraph V} (f : Copy H G) (S : Finset W) :
    (H.induce (S : Set W)).edgeSet.ncard ≤
      (G.induce ((S.map f.toEmbedding : Finset V) : Set V)).edgeSet.ncard :=
  ncard_edgeSet_le_of_copy
    ⟨⟨fun x ↦ ⟨f x.val, Finset.mem_coe.mpr (Finset.mem_map_of_mem f.toEmbedding x.property)⟩,
      fun hadj ↦ f.toHom.map_rel hadj⟩,
      fun _ _ h ↦ Subtype.ext (f.injective (congrArg Subtype.val h))⟩

private lemma ncard_edgeSet_le_card_choose_two [Finite V] (G : SimpleGraph V) :
    G.edgeSet.ncard ≤ (Nat.card V).choose 2 := by
  let _ := Fintype.ofFinite V; classical
  rw [ncard_edgeSet_eq_card_edgeFinset, Nat.card_eq_fintype_card]
  exact G.card_edgeFinset_le_card_choose_two

private lemma ncard_edgeSet_top [Finite V] :
    (⊤ : SimpleGraph V).edgeSet.ncard = (Nat.card V).choose 2 := by
  let _ := Fintype.ofFinite V; classical
  rw [ncard_edgeSet_eq_card_edgeFinset, Nat.card_eq_fintype_card]
  have hsum : 2 * #(⊤ : SimpleGraph V).edgeFinset = Fintype.card V * (Fintype.card V - 1) := by
    rw [← (⊤ : SimpleGraph V).sum_degrees_eq_twice_card_edges]
    simp [(IsRegularOfDegree.top (V := V)).degree_eq]
  have hch : 2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (Fintype.card V)).two_dvd
  omega

private lemma ncard_edgeSet_induce_univ [Fintype V] (G : SimpleGraph V) :
    (G.induce ((Finset.univ : Finset V) : Set V)).edgeSet.ncard = G.edgeSet.ncard :=
  (show G.induce ((Finset.univ : Finset V) : Set V) ≃g G by
    rw [Finset.coe_univ]; exact G.induceUnivIso).ncard_edgeSet_eq

private lemma nonempty_iso_subgraph_induce (G : SimpleGraph V) (s : Set V) :
    Nonempty (((⊤ : G.Subgraph).induce s).coe ≃g G.induce s) :=
  ⟨⟨Equiv.refl _, fun {a b} ↦ ⟨fun h ↦ ⟨a.property, b.property, h⟩, fun h ↦ h.2.2⟩⟩⟩

private lemma nonempty_iso_map_of_injective {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (K : G.Subgraph) :
    Nonempty (K.coe ≃g (K.map f).coe) :=
  ⟨{ toEquiv :=
      { toFun := fun x ↦ ⟨f x.val, ⟨x.val, x.property, rfl⟩⟩
        invFun := fun y ↦ ⟨Classical.choose y.property, (Classical.choose_spec y.property).1⟩
        left_inv := fun x ↦ Subtype.ext (hf (Classical.choose_spec
          (show f x.val ∈ (K.map f).verts from ⟨x.val, x.property, rfl⟩)).2)
        right_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.property).2 }
     map_rel_iff' := fun {x y} ↦
      ⟨fun ⟨_, _, hab, ha, hb⟩ ↦ by change K.Adj x.val y.val; rw [← hf ha, ← hf hb]; exact hab,
       fun hxy ↦ ⟨x.val, y.val, hxy, rfl, rfl⟩⟩ }⟩

private lemma ncard_edgeSet_subgraph_induce [Finite V] (G : SimpleGraph V) (s : Set V) :
    ((⊤ : G.Subgraph).induce s).coe.edgeSet.ncard = (G.induce s).edgeSet.ncard :=
  let ⟨e⟩ := nonempty_iso_subgraph_induce G s; e.ncard_edgeSet_eq

private lemma ncard_edgeSet_subgraph_le_toFinset [Fintype V] (G : SimpleGraph V) (J : G.Subgraph)
    [DecidablePred (· ∈ J.verts)] :
    J.coe.edgeSet.ncard ≤ (G.induce (J.verts.toFinset : Set V)).edgeSet.ncard :=
  ncard_edgeSet_le_of_copy
    ⟨⟨fun x ↦ ⟨x.val, by simp⟩, fun hadj ↦ J.adj_sub hadj⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun z : (J.verts.toFinset : Set V) ↦ z.val) h)⟩

private lemma three_le_natCard_of_two_le_ncard_edgeSet [Finite V] {G : SimpleGraph V}
    (h : 2 ≤ G.edgeSet.ncard) : 3 ≤ Nat.card V := by
  have hle := G.ncard_edgeSet_le_card_choose_two; by_contra hlt; push Not at hlt
  have : (Nat.card V).choose 2 ≤ 1 := by interval_cases (Nat.card V) <;> decide
  omega

private lemma two_le_natCard_of_one_le_ncard_edgeSet [Finite V] {G : SimpleGraph V}
    (h : 1 ≤ G.edgeSet.ncard) : 2 ≤ Nat.card V := by
  have hle := G.ncard_edgeSet_le_card_choose_two; by_contra hlt; push Not at hlt
  have : (Nat.card V).choose 2 = 0 := by interval_cases (Nat.card V) <;> decide
  omega

private lemma subgraph_eq_top_of_verts_eq_univ_of_ncard_edgeSet_eq [Finite V] {G : SimpleGraph V}
    {J : G.Subgraph} (hv : J.verts = Set.univ) (he : J.coe.edgeSet.ncard = G.edgeSet.ncard) :
    J = ⊤ := by
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite J.verts; classical
  have hsub : J.coe.edgeFinset.image (Sym2.map Subtype.val) ⊆ G.edgeFinset := by
    intro e hm; obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hm
    induction e' using Sym2.ind with | _ a b => rw [mem_edgeFinset] at he' ⊢; exact J.adj_sub he'
  have hcard : #(J.coe.edgeFinset.image (Sym2.map Subtype.val)) = #G.edgeFinset := by
    rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      ← ncard_edgeSet_eq_card_edgeFinset, ← ncard_edgeSet_eq_card_edgeFinset, he]
  have hEq := Finset.eq_of_subset_of_card_le hsub hcard.ge
  ext x y
  · simp [hv]
  · refine ⟨fun hxy ↦ J.adj_sub hxy, fun hxy ↦ ?_⟩
    rw [Subgraph.top_adj] at hxy
    obtain ⟨e', he', heq⟩ := Finset.mem_image.mp (hEq ▸ (mem_edgeFinset.mpr hxy : s(x, y) ∈ _))
    induction e' using Sym2.ind with | _ a b =>
    have hab : J.Adj a.val b.val := mem_edgeFinset.mp he'
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact J.adj_symm hab

private lemma ncard_edgeSet_induce_le_choose_two_real [Finite V] (G : SimpleGraph V)
    (S : Finset V) :
    ((G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤ (#S : ℝ) * ((#S : ℝ) - 1) / 2 := by
  have h1 := (G.induce (S : Set V)).ncard_edgeSet_le_card_choose_two
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at h1
  have h1r : ((G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤ ((#S).choose 2 : ℝ) := Nat.cast_le.mpr h1
  linarith [two_mul_choose_two_real #S]

private lemma twice_card_edgeFinset_induce (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * #(G.induce (S : Set V)).edgeFinset = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  rw [← (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [← card_neighborFinset_eq_degree]
  exact Finset.card_bij (fun w _ ↦ w.val)
    (fun w hw ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_coe.mp w.property, (mem_neighborFinset (G.induce (S : Set V)) u w).mp hw⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ⟨⟨w, (Finset.mem_filter.mp hw).1⟩,
      (mem_neighborFinset (G.induce (S : Set V)) u ⟨w, (Finset.mem_filter.mp hw).1⟩).mpr
        (Finset.mem_filter.mp hw).2, rfl⟩)

private lemma card_edgeFinset_erase_add_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (v : V) :
    #(G.induce ((Finset.univ.erase v : Finset V) : Set V)).edgeFinset + G.degree v =
      #G.edgeFinset := by
  let S : Finset V := Finset.univ.erase v; have hsumS := twice_card_edgeFinset_induce G S
  have hpt : ∀ u ∈ S, #(S.filter (G.Adj u)) + (if G.Adj v u then 1 else 0) = G.degree u := by
    intro u _
    have hfilt : S.filter (G.Adj u) = (G.neighborFinset u).erase v := by
      ext w; simp [S, mem_neighborFinset, and_comm]
    rw [hfilt, ← card_neighborFinset_eq_degree]; split_ifs with hvu
    · exact Finset.card_erase_add_one ((mem_neighborFinset _ _ _).mpr hvu.symm)
    · rw [Finset.erase_eq_of_notMem fun hm ↦ hvu ((mem_neighborFinset _ _ _).mp hm).symm, add_zero]
  have hsum_adj : ∑ u ∈ S, (if G.Adj v u then 1 else 0) = G.degree v := by
    rw [← card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]; congr 1; ext w
    simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      mem_neighborFinset, and_iff_right_iff_imp]; exact fun h ↦ h.ne'
  have hsumG : (∑ u ∈ S, G.degree u) + G.degree v = 2 * #G.edgeFinset := by
    rw [← G.sum_degrees_eq_twice_card_edges, Finset.sum_erase_add _ _ (Finset.mem_univ v)]
  have hcomb := Finset.sum_congr rfl hpt
  rw [Finset.sum_add_distrib, ← hsumS, hsum_adj] at hcomb; dsimp only [S] at hcomb hsumG; omega

private lemma ncard_edgeSet_partition [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {A B : Finset V} (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ)
    (hcross : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) :
    (G.induce (A : Set V)).edgeSet.ncard + (G.induce (B : Set V)).edgeSet.ncard =
      G.edgeSet.ncard := by
  classical
  simp only [ncard_edgeSet_eq_card_edgeFinset]
  have hsum : ∀ {X Y : Finset V}, X ∪ Y = Finset.univ → (∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) →
      2 * #(G.induce (X : Set V)).edgeFinset = ∑ u ∈ X, G.degree u := by
    intro X Y hXY hno; rw [twice_card_edgeFinset_induce]
    refine Finset.sum_congr rfl fun u hu ↦ ?_; rw [← card_neighborFinset_eq_degree]; congr 1; ext w
    simp only [Finset.mem_filter, mem_neighborFinset, and_iff_right_iff_imp]; intro hadj
    exact (Finset.mem_union.mp (hXY.symm ▸ Finset.mem_univ w)).resolve_right fun hwY ↦
      hno u hu w hwY hadj
  have hA := hsum hunion hcross
  have hB := hsum (Finset.union_comm A B ▸ hunion) fun x hx y hy h ↦ hcross y hy x hx h.symm
  have htot : (∑ u ∈ A, G.degree u) + (∑ u ∈ B, G.degree u) = 2 * #G.edgeFinset := by
    rw [← Finset.sum_union hdisj, hunion, G.sum_degrees_eq_twice_card_edges]
  omega

/-! ### 1. Maximal Subgraph Density -/

/-- The *maximal subgraph density* $m(G) = \max \{ e(J) / v(J) : J \le G,\ v(J) \ge 1 \}$ of a
finite simple graph `G` on `V` (`0` on empty `V`), equal to `G.maxAverageDegree / 2`. -/
noncomputable def maximalDensity [Finite V] (G : SimpleGraph V) : ℝ :=
  let _ : Fintype V := Fintype.ofFinite V; G.maxAverageDegree / 2

theorem maximalDensity_def [Fintype V] (G : SimpleGraph V) :
    G.maximalDensity = G.maxAverageDegree / 2 := by
  dsimp only [maximalDensity]; rw [Subsingleton.elim (Fintype.ofFinite V) ‹Fintype V›]

/-- The maximal subgraph density of a graph on an empty vertex type is `0`. -/
@[simp]
theorem maximalDensity_eq_zero_of_isEmpty [Finite V] [IsEmpty V] (G : SimpleGraph V) :
    G.maximalDensity = 0 := by let _ := Fintype.ofFinite V; simp [maximalDensity_def]

/-- The maximal subgraph density of any finite simple graph is nonnegative. -/
theorem maximalDensity_nonneg [Finite V] (G : SimpleGraph V) : 0 ≤ G.maximalDensity := by
  let _ := Fintype.ofFinite V; rw [maximalDensity_def]
  exact div_nonneg G.maxAverageDegree_nonneg (by norm_num)

/-- The empty graph `⊥` has maximal subgraph density `0`. -/
@[simp]
theorem maximalDensity_bot [Finite V] : (⊥ : SimpleGraph V).maximalDensity = 0 := by
  let _ := Fintype.ofFinite V; simp [maximalDensity_def]

/-- On a nonempty finite vertex type `V`, `⊤` has maximal density `(|V| - 1) / 2`. -/
theorem maximalDensity_top [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).maximalDensity = ((Fintype.card V : ℝ) - 1) / 2 := by
  rw [maximalDensity_def, maxAverageDegree_top]

/-- Every nonempty induced subgraph satisfies `e(G[S]) / |S| ≤ G.maximalDensity`. -/
theorem ncard_edgeSet_induce_div_le_maximalDensity [Finite V] (G : SimpleGraph V) {S : Finset V}
    (hS : S.Nonempty) :
    ((G.induce (S : Set V)).edgeSet.ncard : ℝ) / (#S : ℝ) ≤ G.maximalDensity := by
  let _ := Fintype.ofFinite V; classical
  have h := G.inducedAverageDegree_le_maxAverageDegree hS
  rw [inducedAverageDegree_eq_two_mul_card_edgeFinset_div, ← ncard_edgeSet_eq_card_edgeFinset] at h
  rw [maximalDensity_def]
  linarith [mul_div_assoc (2 : ℝ) ((G.induce (S : Set V)).edgeSet.ncard : ℝ) (#S : ℝ)]

/-- On a nonempty finite vertex type, `G.maximalDensity` is attained by some nonempty `S`. -/
theorem exists_ncard_edgeSet_induce_div_eq_maximalDensity [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ S : Finset V, S.Nonempty ∧
      ((G.induce (S : Set V)).edgeSet.ncard : ℝ) / (#S : ℝ) = G.maximalDensity := by
  let _ := Fintype.ofFinite V; classical
  obtain ⟨S, hS, hSeq⟩ := G.exists_inducedAverageDegree_eq_maxAverageDegree
  refine ⟨S, hS, ?_⟩
  rw [maximalDensity_def, ← hSeq, inducedAverageDegree_eq_two_mul_card_edgeFinset_div,
    ← ncard_edgeSet_eq_card_edgeFinset]; ring

/-- Expression for `SimpleGraph.maximalDensity` as a `Finset.sup'` over nonempty finsets. -/
theorem maximalDensity_eq_sup' [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.maximalDensity =
      (Finset.univ.filter Finset.Nonempty).sup'
        ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty⟩⟩
        fun S : Finset V ↦ ((G.induce (S : Set V)).edgeSet.ncard : ℝ) / (#S : ℝ) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun S hS ↦
    G.ncard_edgeSet_induce_div_le_maximalDensity (Finset.mem_filter.mp hS).2)
  obtain ⟨S, hS, hSeq⟩ := G.exists_ncard_edgeSet_induce_div_eq_maximalDensity
  exact hSeq ▸ Finset.le_sup' (s := Finset.univ.filter Finset.Nonempty)
    (f := fun T : Finset V ↦ ((G.induce (T : Set V)).edgeSet.ncard : ℝ) / (#T : ℝ))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

/-- Upper-bound characterization of `SimpleGraph.maximalDensity` for `0 ≤ m`. -/
theorem maximalDensity_le_iff [Finite V] {G : SimpleGraph V} {m : ℝ} (hm : 0 ≤ m) :
    G.maximalDensity ≤ m ↔
      ∀ S : Finset V, S.Nonempty → ((G.induce (S : Set V)).edgeSet.ncard : ℝ) / (#S : ℝ) ≤ m := by
  let _ := Fintype.ofFinite V
  refine ⟨fun h _ hS ↦ (G.ncard_edgeSet_induce_div_le_maximalDensity hS).trans h, fun h ↦ ?_⟩
  cases isEmpty_or_nonempty V
  · simpa using hm
  · rw [maximalDensity_eq_sup']; exact Finset.sup'_le _ _ fun S hS ↦ h S (Finset.mem_filter.mp hS).2

/-- Strict upper-bound characterization of `SimpleGraph.maximalDensity` on nonempty graphs. -/
theorem maximalDensity_lt_iff [Finite V] [Nonempty V] {G : SimpleGraph V} {m : ℝ} :
    G.maximalDensity < m ↔
      ∀ S : Finset V, S.Nonempty → ((G.induce (S : Set V)).edgeSet.ncard : ℝ) / (#S : ℝ) < m :=
  ⟨fun h _ hS ↦ lt_of_le_of_lt (G.ncard_edgeSet_induce_div_le_maximalDensity hS) h,
    fun h ↦ let ⟨S, hS, hSeq⟩ := G.exists_ncard_edgeSet_induce_div_eq_maximalDensity; hSeq ▸ h S hS⟩

/-- Equivalence between induced-subgraph and arbitrary-subgraph definitions of `maximalDensity`. -/
theorem maximalDensity_le_iff_forall_subgraph [Finite V] {G : SimpleGraph V} {m : ℝ} (hm : 0 ≤ m) :
    G.maximalDensity ≤ m ↔
      ∀ J : G.Subgraph, J.verts.Nonempty →
        (J.coe.edgeSet.ncard : ℝ) / (J.verts.ncard : ℝ) ≤ m := by
  let _ := Fintype.ofFinite V; classical
  rw [maximalDensity_le_iff hm]; refine ⟨fun h J hJ ↦ ?_, fun h S hS ↦ ?_⟩
  · rw [show J.verts.ncard = #J.verts.toFinset by rw [← Set.ncard_coe_finset, Set.coe_toFinset]]
    exact (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (ncard_edgeSet_subgraph_le_toFinset G J)) (Nat.cast_nonneg _)).trans
      (h J.verts.toFinset (by simpa using hJ))
  · let J : G.Subgraph := (⊤ : G.Subgraph).induce (S : Set V); have := h J (by simpa [J] using hS)
    rwa [show J.verts.ncard = #S by simp [J], ncard_edgeSet_subgraph_induce] at this

/-- Spanning-subgraph monotonicity of `SimpleGraph.maximalDensity`. -/
theorem maximalDensity_mono [Finite V] {H G : SimpleGraph V} (hHG : H ≤ G) :
    H.maximalDensity ≤ G.maximalDensity := by
  let _ := Fintype.ofFinite V; rw [maximalDensity_def, maximalDensity_def]
  exact div_le_div_of_nonneg_right (maxAverageDegree_mono hHG) (by norm_num)

/-- Subgraph-containment monotonicity of `SimpleGraph.maximalDensity`: `H ⊑ G → m(H) ≤ m(G)`. -/
theorem maximalDensity_le_of_isContained [Finite W] [Finite V] {H : SimpleGraph W}
    {G : SimpleGraph V} (h : H ⊑ G) : H.maximalDensity ≤ G.maximalDensity := by
  obtain ⟨f⟩ := h; rw [maximalDensity_le_iff G.maximalDensity_nonneg]; intro S hS
  have hle : ((H.induce (S : Set W)).edgeSet.ncard : ℝ) / (#S : ℝ) ≤
      ((G.induce ((S.map f.toEmbedding : Finset V) : Set V)).edgeSet.ncard : ℝ) /
        (#(S.map f.toEmbedding) : ℝ) := by
    rw [Finset.card_map]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (ncard_edgeSet_induce_le_map f S)) (Nat.cast_nonneg _)
  exact hle.trans (G.ncard_edgeSet_induce_div_le_maximalDensity hS.map)

/-- Induced-subgraph monotonicity of `SimpleGraph.maximalDensity`. -/
theorem maximalDensity_induce_le [Finite V] (G : SimpleGraph V) (s : Set V) :
    (G.induce s).maximalDensity ≤ G.maximalDensity :=
  maximalDensity_le_of_isContained (Copy.induce G s).isContained

/-- Graph isomorphisms preserve `SimpleGraph.maximalDensity`. -/
theorem Iso.maximalDensity_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.maximalDensity = H.maximalDensity :=
  le_antisymm (maximalDensity_le_of_isContained e.isContained)
    (maximalDensity_le_of_isContained e.isContained')

/-! ### 2. Maximal $\alpha$-Density, $m_1$, and $m_{4/3}$ -/

/-- The *maximal $\alpha$-density* $m_\alpha(G) = \max \{ e(J) / (v(J) - \alpha) : J \le G,\
v(J) \ge 2 \}$ when `α < 2` and `2 ≤ |V|`, defaulting to `0` when `2 ≤ α` or `|V| < 2`. -/
noncomputable def maximalAlphaDensity [Finite V] (G : SimpleGraph V) (α : ℝ) : ℝ :=
  let _ : Fintype V := Fintype.ofFinite V
  if h : α < 2 ∧ (Finset.univ.filter fun S : Finset V ↦ 2 ≤ #S).Nonempty then
    (Finset.univ.filter fun S : Finset V ↦ 2 ≤ #S).sup' h.2 fun S ↦
      ((G.induce (S : Set V)).edgeSet.ncard : ℝ) / ((#S : ℝ) - α)
  else 0

theorem maximalAlphaDensity_def [Fintype V] (G : SimpleGraph V) (α : ℝ) :
    G.maximalAlphaDensity α =
      if h : α < 2 ∧ (Finset.univ.filter fun S : Finset V ↦ 2 ≤ #S).Nonempty then
        (Finset.univ.filter fun S : Finset V ↦ 2 ≤ #S).sup' h.2 fun S ↦
          ((G.induce (S : Set V)).edgeSet.ncard : ℝ) / ((#S : ℝ) - α)
      else 0 := by dsimp only [maximalAlphaDensity]; convert rfl

/-- The *maximal $1$-density* $m_1(G) = m_\alpha(G)|_{\alpha = 1}$. -/
noncomputable def maximalOneDensity [Finite V] (G : SimpleGraph V) : ℝ := G.maximalAlphaDensity 1

theorem maximalOneDensity_def [Finite V] (G : SimpleGraph V) :
    G.maximalOneDensity = G.maximalAlphaDensity 1 := rfl

/-- The *maximal $(4/3)$-density* $m_{4/3}(G) = m_\alpha(G)|_{\alpha = 4/3}$. -/
noncomputable def maximalFourThirdsDensity [Finite V] (G : SimpleGraph V) : ℝ :=
  G.maximalAlphaDensity (4 / 3)

theorem maximalFourThirdsDensity_def [Finite V] (G : SimpleGraph V) :
    G.maximalFourThirdsDensity = G.maximalAlphaDensity (4 / 3) := rfl

/-- By convention, `G.maximalAlphaDensity α = 0` whenever `2 ≤ α`. -/
theorem maximalAlphaDensity_eq_zero_of_two_le [Finite V] (G : SimpleGraph V) {α : ℝ}
    (hα : 2 ≤ α) : G.maximalAlphaDensity α = 0 := by
  let _ := Fintype.ofFinite V; rw [maximalAlphaDensity_def]
  exact dite_eq_right fun h ↦ absurd h.1 (not_lt.mpr hα)

/-- By convention, `G.maximalAlphaDensity α = 0` on graphs with fewer than `2` vertices. -/
theorem maximalAlphaDensity_eq_zero_of_card_lt_two [Fintype V] (G : SimpleGraph V) (α : ℝ)
    (hV : Fintype.card V < 2) : G.maximalAlphaDensity α = 0 := by
  rw [maximalAlphaDensity_def]; refine dite_eq_right fun ⟨_, S, hS⟩ ↦ ?_
  have := (Finset.mem_filter.mp hS).2; have := Finset.card_le_univ S; omega

/-- The maximal $\alpha$-density of any finite simple graph is nonnegative. -/
theorem maximalAlphaDensity_nonneg [Finite V] (G : SimpleGraph V) (α : ℝ) :
    0 ≤ G.maximalAlphaDensity α := by
  let _ := Fintype.ofFinite V; rw [maximalAlphaDensity_def]; split_ifs with h
  · obtain ⟨S, hS⟩ := h.2
    have h2 : (2 : ℝ) ≤ (#S : ℝ) := Nat.ofNat_le_cast.mpr (Finset.mem_filter.mp hS).2
    exact (div_nonneg (Nat.cast_nonneg _) (by linarith [h.1])).trans (Finset.le_sup' (f :=
      fun T : Finset V ↦ ((G.induce (T : Set V)).edgeSet.ncard : ℝ) / ((#T : ℝ) - α)) hS)
  · exact le_rfl

/-- Every induced subgraph on `≥ 2` vertices has `e(G[S]) / (|S| - α) ≤ m_α(G)` for `α < 2`. -/
theorem ncard_edgeSet_induce_div_sub_le_maximalAlphaDensity [Finite V] (G : SimpleGraph V)
    {α : ℝ} (hα : α < 2) {S : Finset V} (hS : 2 ≤ #S) :
    ((G.induce (S : Set V)).edgeSet.ncard : ℝ) / ((#S : ℝ) - α) ≤ G.maximalAlphaDensity α := by
  let _ := Fintype.ofFinite V
  have hmem : S ∈ Finset.univ.filter fun T : Finset V ↦ 2 ≤ #T :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩
  rw [maximalAlphaDensity_def, dite_eq_left ⟨hα, ⟨S, hmem⟩⟩]
  exact Finset.le_sup' (f := fun T : Finset V ↦
    ((G.induce (T : Set V)).edgeSet.ncard : ℝ) / ((#T : ℝ) - α)) hmem

/-- When `α < 2` and `2 ≤ Fintype.card V`, `G.maximalAlphaDensity α` is attained. -/
theorem exists_ncard_edgeSet_induce_div_sub_eq_maximalAlphaDensity [Fintype V] (G : SimpleGraph V)
    {α : ℝ} (hα : α < 2) (hV : 2 ≤ Fintype.card V) :
    ∃ S : Finset V, 2 ≤ #S ∧
      ((G.induce (S : Set V)).edgeSet.ncard : ℝ) / ((#S : ℝ) - α) = G.maximalAlphaDensity α := by
  have hne : (Finset.univ.filter fun T : Finset V ↦ 2 ≤ #T).Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hV⟩⟩
  rw [maximalAlphaDensity_def, dite_eq_left ⟨hα, hne⟩]
  obtain ⟨S, hSmem, hSeq⟩ := Finset.exists_mem_eq_sup' hne
    fun T : Finset V ↦ ((G.induce (T : Set V)).edgeSet.ncard : ℝ) / ((#T : ℝ) - α)
  exact ⟨S, (Finset.mem_filter.mp hSmem).2, hSeq.symm⟩

/-- Upper-bound characterization of `SimpleGraph.maximalAlphaDensity` for `α < 2` and `0 ≤ m`. -/
theorem maximalAlphaDensity_le_iff [Finite V] {G : SimpleGraph V} {α m : ℝ} (hα : α < 2)
    (hm : 0 ≤ m) :
    G.maximalAlphaDensity α ≤ m ↔
      ∀ S : Finset V, 2 ≤ #S →
        ((G.induce (S : Set V)).edgeSet.ncard : ℝ) / ((#S : ℝ) - α) ≤ m := by
  let _ := Fintype.ofFinite V
  refine ⟨fun h _ hS ↦ (G.ncard_edgeSet_induce_div_sub_le_maximalAlphaDensity hα hS).trans h,
    fun h ↦ ?_⟩
  rw [maximalAlphaDensity_def]; split_ifs with hcond
  · exact Finset.sup'_le _ _ fun S hS ↦ h S (Finset.mem_filter.mp hS).2
  · exact hm

/-- Strict upper-bound characterization of `maximalAlphaDensity` when `α < 2` and `2 ≤ |V|`. -/
theorem maximalAlphaDensity_lt_iff [Fintype V] {G : SimpleGraph V} {α m : ℝ} (hα : α < 2)
    (hV : 2 ≤ Fintype.card V) :
    G.maximalAlphaDensity α < m ↔
      ∀ S : Finset V, 2 ≤ #S →
        ((G.induce (S : Set V)).edgeSet.ncard : ℝ) / ((#S : ℝ) - α) < m :=
  ⟨fun h _ hS ↦ lt_of_le_of_lt (G.ncard_edgeSet_induce_div_sub_le_maximalAlphaDensity hα hS) h,
    fun h ↦ let ⟨S, hS, hSeq⟩ := G.exists_ncard_edgeSet_induce_div_sub_eq_maximalAlphaDensity hα hV
      hSeq ▸ h S hS⟩

/-- Equivalence between induced-subgraph and arbitrary-subgraph definitions of `m_α`. -/
theorem maximalAlphaDensity_le_iff_forall_subgraph [Finite V] {G : SimpleGraph V} {α m : ℝ}
    (hα : α < 2) (hm : 0 ≤ m) :
    G.maximalAlphaDensity α ≤ m ↔
      ∀ J : G.Subgraph, 2 ≤ J.verts.ncard →
        (J.coe.edgeSet.ncard : ℝ) / ((J.verts.ncard : ℝ) - α) ≤ m := by
  let _ := Fintype.ofFinite V; classical
  rw [maximalAlphaDensity_le_iff hα hm]; refine ⟨fun h J hJ ↦ ?_, fun h S hS ↦ ?_⟩
  · have hcard : J.verts.ncard = #J.verts.toFinset := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    rw [hcard] at hJ ⊢
    have h2r : (2 : ℝ) ≤ (#J.verts.toFinset : ℝ) := Nat.ofNat_le_cast.mpr hJ
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (ncard_edgeSet_subgraph_le_toFinset G J))
      (by linarith)).trans (h J.verts.toFinset hJ)
  · let J : G.Subgraph := (⊤ : G.Subgraph).induce (S : Set V)
    have hcard : J.verts.ncard = #S := by simp [J]
    have := h J (hcard ▸ hS); rwa [hcard, ncard_edgeSet_subgraph_induce] at this

/-- The empty graph `⊥` has maximal $\alpha$-density `0`. -/
@[simp]
theorem maximalAlphaDensity_bot [Finite V] (α : ℝ) :
    (⊥ : SimpleGraph V).maximalAlphaDensity α = 0 := by
  by_cases hα : α < 2
  · refine le_antisymm ?_ (maximalAlphaDensity_nonneg _ _)
    rw [maximalAlphaDensity_le_iff hα le_rfl]; intro _ _; simp
  · exact maximalAlphaDensity_eq_zero_of_two_le _ (not_lt.mp hα)

/-- Subgraph-containment monotonicity of `SimpleGraph.maximalAlphaDensity`. -/
theorem maximalAlphaDensity_le_of_isContained [Finite W] [Finite V] {H : SimpleGraph W}
    {G : SimpleGraph V} (h : H ⊑ G) (α : ℝ) :
    H.maximalAlphaDensity α ≤ G.maximalAlphaDensity α := by
  by_cases hα : α < 2
  · obtain ⟨f⟩ := h
    rw [maximalAlphaDensity_le_iff hα (G.maximalAlphaDensity_nonneg α)]; intro S hS
    have h2r : (2 : ℝ) ≤ (#S : ℝ) := Nat.ofNat_le_cast.mpr hS
    have hle : ((H.induce (S : Set W)).edgeSet.ncard : ℝ) / ((#S : ℝ) - α) ≤
        ((G.induce ((S.map f.toEmbedding : Finset V) : Set V)).edgeSet.ncard : ℝ) /
          ((#(S.map f.toEmbedding) : ℝ) - α) := by
      rw [Finset.card_map]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (ncard_edgeSet_induce_le_map f S))
        (by linarith)
    exact hle.trans (G.ncard_edgeSet_induce_div_sub_le_maximalAlphaDensity hα
      (by rwa [Finset.card_map]))
  · rw [maximalAlphaDensity_eq_zero_of_two_le _ (not_lt.mp hα),
      maximalAlphaDensity_eq_zero_of_two_le _ (not_lt.mp hα)]

/-- Spanning-subgraph monotonicity of `SimpleGraph.maximalAlphaDensity`. -/
theorem maximalAlphaDensity_mono [Finite V] {H G : SimpleGraph V} (hHG : H ≤ G) (α : ℝ) :
    H.maximalAlphaDensity α ≤ G.maximalAlphaDensity α :=
  maximalAlphaDensity_le_of_isContained (IsContained.of_le hHG) α

/-- Graph isomorphisms preserve `SimpleGraph.maximalAlphaDensity`. -/
theorem Iso.maximalAlphaDensity_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (α : ℝ) : G.maximalAlphaDensity α = H.maximalAlphaDensity α :=
  le_antisymm (maximalAlphaDensity_le_of_isContained e.isContained α)
    (maximalAlphaDensity_le_of_isContained e.isContained' α)

/-- Monotonicity of `SimpleGraph.maximalAlphaDensity` in the parameter `α < 2`. -/
theorem maximalAlphaDensity_mono_alpha [Finite V] (G : SimpleGraph V) {α β : ℝ} (hαβ : α ≤ β)
    (hβ : β < 2) : G.maximalAlphaDensity α ≤ G.maximalAlphaDensity β := by
  rw [maximalAlphaDensity_le_iff (lt_of_le_of_lt hαβ hβ) (G.maximalAlphaDensity_nonneg β)]
  intro S hS; have h2 : (2 : ℝ) ≤ (#S : ℝ) := Nat.ofNat_le_cast.mpr hS
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by linarith)).trans
    (G.ncard_edgeSet_induce_div_sub_le_maximalAlphaDensity hβ hS)

/-- Universal comparison: `G.maximalOneDensity ≤ G.maximalDensity + 1 / 2`. -/
theorem maximalOneDensity_le_maximalDensity_add_half [Finite V] (G : SimpleGraph V) :
    G.maximalOneDensity ≤ G.maximalDensity + 1 / 2 := by
  rw [maximalOneDensity_def, maximalAlphaDensity_le_iff (by norm_num)
    (by linarith [G.maximalDensity_nonneg])]; intro S hS
  have hm := G.ncard_edgeSet_induce_div_le_maximalDensity (Finset.card_pos.mp (by omega : 0 < #S))
  have hch := ncard_edgeSet_induce_le_choose_two_real G S
  have h2r : (2 : ℝ) ≤ (#S : ℝ) := Nat.ofNat_le_cast.mpr hS
  have hsplit : ((G.induce (S : Set V)).edgeSet.ncard : ℝ) / ((#S : ℝ) - 1) =
      ((G.induce (S : Set V)).edgeSet.ncard : ℝ) / (#S : ℝ) +
        ((G.induce (S : Set V)).edgeSet.ncard : ℝ) / ((#S : ℝ) * ((#S : ℝ) - 1)) := by
    field_simp [show (#S : ℝ) ≠ 0 by linarith, show (#S : ℝ) - 1 ≠ 0 by linarith]; ring
  have hrem : ((G.induce (S : Set V)).edgeSet.ncard : ℝ) / ((#S : ℝ) * ((#S : ℝ) - 1)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by norm_num)]; linarith
  linarith

/-! ### 3. Maximal $2$-Density -/

/-- The *maximal $2$-density* $m_2(G)$ of a finite simple graph `G`:
`0` if $e(G) = 0$, `1 / 2` if $e(G) = 1$, and
$\max \{ (e(J) - 1) / (v(J) - 2) : J \le G,\ v(J) \ge 3 \}$ if $e(G) \ge 2$. -/
noncomputable def maximalTwoDensity [Finite V] (G : SimpleGraph V) : ℝ :=
  let _ : Fintype V := Fintype.ofFinite V
  if G.edgeSet.ncard = 0 then 0
  else if G.edgeSet.ncard = 1 then 1 / 2
  else if h : (Finset.univ.filter fun S : Finset V ↦ 3 ≤ #S).Nonempty then
    (Finset.univ.filter fun S : Finset V ↦ 3 ≤ #S).sup' h fun S ↦
      (((G.induce (S : Set V)).edgeSet.ncard : ℝ) - 1) / ((#S : ℝ) - 2)
  else 0

theorem maximalTwoDensity_def [Fintype V] (G : SimpleGraph V) :
    G.maximalTwoDensity =
      if G.edgeSet.ncard = 0 then 0
      else if G.edgeSet.ncard = 1 then 1 / 2
      else if h : (Finset.univ.filter fun S : Finset V ↦ 3 ≤ #S).Nonempty then
        (Finset.univ.filter fun S : Finset V ↦ 3 ≤ #S).sup' h fun S ↦
          (((G.induce (S : Set V)).edgeSet.ncard : ℝ) - 1) / ((#S : ℝ) - 2)
      else 0 := by dsimp only [maximalTwoDensity]; convert rfl

/-- Any edgeless finite simple graph has maximal $2$-density `0`. -/
theorem maximalTwoDensity_eq_zero_of_ncard_edgeSet_eq_zero [Finite V] {G : SimpleGraph V}
    (h : G.edgeSet.ncard = 0) : G.maximalTwoDensity = 0 := by
  let _ := Fintype.ofFinite V; rw [maximalTwoDensity_def, ite_eq_left h]

/-- Any finite simple graph with exactly one edge has maximal $2$-density `1 / 2`. -/
theorem maximalTwoDensity_eq_half_of_ncard_edgeSet_eq_one [Finite V] {G : SimpleGraph V}
    (h : G.edgeSet.ncard = 1) : G.maximalTwoDensity = 1 / 2 := by
  let _ := Fintype.ofFinite V; rw [maximalTwoDensity_def, ite_eq_right (by omega), ite_eq_left h]

private lemma filter_three_le_nonempty [Fintype V] {G : SimpleGraph V}
    (h : 2 ≤ G.edgeSet.ncard) : (Finset.univ.filter fun S : Finset V ↦ 3 ≤ #S).Nonempty :=
  ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have := three_le_natCard_of_two_le_ncard_edgeSet h
    rwa [Finset.card_univ, ← Nat.card_eq_fintype_card]⟩⟩

/-- Expression for `G.maximalTwoDensity` as a `Finset.sup'` when `2 ≤ G.edgeSet.ncard`. -/
theorem maximalTwoDensity_eq_sup'_of_two_le_ncard_edgeSet [Fintype V] {G : SimpleGraph V}
    (h : 2 ≤ G.edgeSet.ncard) :
    G.maximalTwoDensity =
      (Finset.univ.filter fun S : Finset V ↦ 3 ≤ #S).sup'
        ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := three_le_natCard_of_two_le_ncard_edgeSet h
          rwa [Finset.card_univ, ← Nat.card_eq_fintype_card]⟩⟩ fun S ↦
          (((G.induce (S : Set V)).edgeSet.ncard : ℝ) - 1) / ((#S : ℝ) - 2) := by
  rw [maximalTwoDensity_def, ite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_left (filter_three_le_nonempty h)]

/-- The empty graph `⊥` has maximal $2$-density `0`. -/
@[simp]
theorem maximalTwoDensity_bot [Finite V] : (⊥ : SimpleGraph V).maximalTwoDensity = 0 :=
  maximalTwoDensity_eq_zero_of_ncard_edgeSet_eq_zero (by simp)

/-- Any graph on an empty vertex type has maximal $2$-density `0`. -/
@[simp]
theorem maximalTwoDensity_eq_zero_of_isEmpty [Finite V] [IsEmpty V] (G : SimpleGraph V) :
    G.maximalTwoDensity = 0 := by
  refine maximalTwoDensity_eq_zero_of_ncard_edgeSet_eq_zero ?_
  have : G.edgeSet = ∅ := by ext e; induction e using Sym2.ind with | _ u _ => exact isEmptyElim u
  simp [this]

/-- Every graph with at least `2` edges satisfies `1 / 2 ≤ G.maximalTwoDensity`. -/
theorem half_le_maximalTwoDensity_of_two_le_ncard_edgeSet [Finite V] {G : SimpleGraph V}
    (h : 2 ≤ G.edgeSet.ncard) : 1 / 2 ≤ G.maximalTwoDensity := by
  let _ := Fintype.ofFinite V; classical
  rw [ncard_edgeSet_eq_card_edgeFinset] at h
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < #G.edgeFinset)
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
  rw [mem_edgeFinset] at he₁ he₂; let S : Finset V := {u₁, v₁, u₂, v₂}
  have h2e : 2 ≤ (G.induce (S : Set V)).edgeSet.ncard := by
    rw [ncard_edgeSet_eq_card_edgeFinset]
    let x₁ : (S : Set V) := ⟨u₁, by simp [S]⟩; let y₁ : (S : Set V) := ⟨v₁, by simp [S]⟩
    let x₂ : (S : Set V) := ⟨u₂, by simp [S]⟩; let y₂ : (S : Set V) := ⟨v₂, by simp [S]⟩
    have hne' : s(x₁, y₁) ≠ s(x₂, y₂) := fun heq ↦ hne (congrArg (Sym2.map Subtype.val) heq)
    exact (Finset.card_pair hne').symm.le.trans (Finset.card_le_card fun e he ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> exact mem_edgeFinset.mpr (by assumption))
  have hS3 : 3 ≤ #S := by
    have := three_le_natCard_of_two_le_ncard_edgeSet h2e
    rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset] at this
  have hS4 : #S ≤ 4 := (Finset.card_insert_le _ _).trans <| Nat.add_le_add_right
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)) 1
  rw [maximalTwoDensity_eq_sup'_of_two_le_ncard_edgeSet (by rwa [ncard_edgeSet_eq_card_edgeFinset])]
  refine le_trans ?_ (Finset.le_sup' (f := fun T : Finset V ↦
      (((G.induce (T : Set V)).edgeSet.ncard : ℝ) - 1) / ((#T : ℝ) - 2))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS3⟩))
  have hS3r : (3 : ℝ) ≤ (#S : ℝ) := Nat.ofNat_le_cast.mpr hS3
  have hS4r : (#S : ℝ) ≤ 4 := by exact_mod_cast hS4
  have h2er : (2 : ℝ) ≤ ((G.induce (S : Set V)).edgeSet.ncard : ℝ) := Nat.ofNat_le_cast.mpr h2e
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith

/-- Every finite simple graph with at least one edge satisfies `1 / 2 ≤ G.maximalTwoDensity`. -/
theorem half_le_maximalTwoDensity_of_one_le_ncard_edgeSet [Finite V] {G : SimpleGraph V}
    (h : 1 ≤ G.edgeSet.ncard) : 1 / 2 ≤ G.maximalTwoDensity :=
  (eq_or_lt_of_le h).elim (fun h1 ↦ (maximalTwoDensity_eq_half_of_ncard_edgeSet_eq_one h1.symm).ge)
    half_le_maximalTwoDensity_of_two_le_ncard_edgeSet

/-- The maximal $2$-density of any finite simple graph is nonnegative. -/
theorem maximalTwoDensity_nonneg [Finite V] (G : SimpleGraph V) : 0 ≤ G.maximalTwoDensity := by
  rcases Nat.eq_zero_or_pos G.edgeSet.ncard with h0 | hpos
  · rw [maximalTwoDensity_eq_zero_of_ncard_edgeSet_eq_zero h0]
  · linarith [half_le_maximalTwoDensity_of_one_le_ncard_edgeSet hpos]

/-- `G.maximalTwoDensity` is strictly positive iff `G` has at least one edge. -/
theorem maximalTwoDensity_pos_iff [Finite V] {G : SimpleGraph V} :
    0 < G.maximalTwoDensity ↔ 1 ≤ G.edgeSet.ncard :=
  ⟨fun h ↦ by by_contra h0; rw [maximalTwoDensity_eq_zero_of_ncard_edgeSet_eq_zero (by omega)] at h
              exact lt_irrefl 0 h,
   fun h ↦ by linarith [half_le_maximalTwoDensity_of_one_le_ncard_edgeSet h]⟩

/-- `G.maximalTwoDensity` equals `0` iff `G` has no edges. -/
theorem maximalTwoDensity_eq_zero_iff [Finite V] {G : SimpleGraph V} :
    G.maximalTwoDensity = 0 ↔ G.edgeSet.ncard = 0 :=
  ⟨fun h ↦ by by_contra hne; linarith [maximalTwoDensity_pos_iff.mpr (Nat.pos_of_ne_zero hne)],
    maximalTwoDensity_eq_zero_of_ncard_edgeSet_eq_zero⟩

/-- If `1 / 2 < G.maximalTwoDensity`, then `G` has at least two edges. -/
theorem two_le_ncard_edgeSet_of_half_lt_maximalTwoDensity [Finite V] {G : SimpleGraph V}
    (h : 1 / 2 < G.maximalTwoDensity) : 2 ≤ G.edgeSet.ncard := by
  by_contra hlt; push Not at hlt; interval_cases he : G.edgeSet.ncard
  · rw [maximalTwoDensity_eq_zero_of_ncard_edgeSet_eq_zero he] at h; norm_num at h
  · rw [maximalTwoDensity_eq_half_of_ncard_edgeSet_eq_one he] at h; linarith

/-- Every induced subgraph on `≥ 3` vertices satisfies `(e(G[S]) - 1) / (|S| - 2) ≤ m₂(G)`. -/
theorem induced_twoDensity_le_maximalTwoDensity [Finite V] (G : SimpleGraph V) {S : Finset V}
    (hS : 3 ≤ #S) :
    (((G.induce (S : Set V)).edgeSet.ncard : ℝ) - 1) / ((#S : ℝ) - 2) ≤ G.maximalTwoDensity := by
  let _ := Fintype.ofFinite V; have hS3r : (3 : ℝ) ≤ (#S : ℝ) := Nat.ofNat_le_cast.mpr hS
  have hden : (0 : ℝ) < (#S : ℝ) - 2 := by linarith
  by_cases h0 : G.edgeSet.ncard = 0
  · have h0' : (G.induce (S : Set V)).edgeSet.ncard = 0 :=
      Nat.eq_zero_of_le_zero (h0 ▸ ncard_edgeSet_le_of_copy (Copy.induce G (S : Set V)))
    rw [maximalTwoDensity_eq_zero_of_ncard_edgeSet_eq_zero h0, h0']
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hden.le
  · by_cases h1 : G.edgeSet.ncard = 1
    · have hler : ((G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤ 1 := by
        exact_mod_cast (h1 ▸ ncard_edgeSet_le_of_copy (Copy.induce G (S : Set V)))
      rw [maximalTwoDensity_eq_half_of_ncard_edgeSet_eq_one h1]
      exact (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le).trans (by norm_num)
    · rw [maximalTwoDensity_eq_sup'_of_two_le_ncard_edgeSet (by omega)]
      exact Finset.le_sup' (f := fun T : Finset V ↦
          (((G.induce (T : Set V)).edgeSet.ncard : ℝ) - 1) / ((#T : ℝ) - 2))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

private lemma self_twoDensity_le_maximalTwoDensity [Finite V] (G : SimpleGraph V)
    (hV : 3 ≤ Nat.card V) :
    ((G.edgeSet.ncard : ℝ) - 1) / ((Nat.card V : ℝ) - 2) ≤ G.maximalTwoDensity := by
  let _ := Fintype.ofFinite V; rw [Nat.card_eq_fintype_card] at hV ⊢
  have h := G.induced_twoDensity_le_maximalTwoDensity (S := Finset.univ) (by simpa using hV)
  rwa [ncard_edgeSet_induce_univ, Finset.card_univ] at h

private lemma induced_edges_le_twoDensity_mul_sub_two_add_one [Finite V] (G : SimpleGraph V)
    {S : Finset V} (hS : 2 ≤ #S) :
    ((G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤ G.maximalTwoDensity * ((#S : ℝ) - 2) + 1 := by
  by_cases hS2 : #S = 2
  · have hch := ncard_edgeSet_induce_le_choose_two_real G S
    rw [hS2] at hch ⊢; simp only [Nat.cast_ofNat, sub_self, mul_zero, zero_add]; linarith
  · have hS3r : (3 : ℝ) ≤ (#S : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
    linarith [(div_le_iff₀ (by linarith : (0 : ℝ) < (#S : ℝ) - 2)).mp
      (G.induced_twoDensity_le_maximalTwoDensity (by omega))]

/-- When `2 ≤ G.edgeSet.ncard`, `G.maximalTwoDensity` is attained by some `S` with `3 ≤ #S`. -/
theorem exists_induced_twoDensity_eq_maximalTwoDensity [Finite V] {G : SimpleGraph V}
    (h : 2 ≤ G.edgeSet.ncard) :
    ∃ S : Finset V, 3 ≤ #S ∧
      (((G.induce (S : Set V)).edgeSet.ncard : ℝ) - 1) / ((#S : ℝ) - 2) = G.maximalTwoDensity := by
  let _ := Fintype.ofFinite V; rw [maximalTwoDensity_eq_sup'_of_two_le_ncard_edgeSet h]
  obtain ⟨S, hSmem, hSeq⟩ := Finset.exists_mem_eq_sup' (filter_three_le_nonempty h)
    fun T : Finset V ↦ (((G.induce (T : Set V)).edgeSet.ncard : ℝ) - 1) / ((#T : ℝ) - 2)
  exact ⟨S, (Finset.mem_filter.mp hSmem).2, hSeq.symm⟩

/-- Upper-bound characterization of `G.maximalTwoDensity` when `2 ≤ G.edgeSet.ncard`. -/
theorem maximalTwoDensity_le_iff_of_two_le_edges [Finite V] {G : SimpleGraph V}
    (h : 2 ≤ G.edgeSet.ncard) {m : ℝ} :
    G.maximalTwoDensity ≤ m ↔
      ∀ S : Finset V, 3 ≤ #S →
        (((G.induce (S : Set V)).edgeSet.ncard : ℝ) - 1) / ((#S : ℝ) - 2) ≤ m := by
  let _ := Fintype.ofFinite V
  refine ⟨fun hm _ hS ↦ (G.induced_twoDensity_le_maximalTwoDensity hS).trans hm, fun hm ↦ ?_⟩
  rw [maximalTwoDensity_eq_sup'_of_two_le_ncard_edgeSet h]
  exact Finset.sup'_le _ _ fun S hS ↦ hm S (Finset.mem_filter.mp hS).2

/-- Strict upper-bound characterization of `G.maximalTwoDensity` when `2 ≤ G.edgeSet.ncard`. -/
theorem maximalTwoDensity_lt_iff_of_two_le_edges [Finite V] {G : SimpleGraph V}
    (h : 2 ≤ G.edgeSet.ncard) {m : ℝ} :
    G.maximalTwoDensity < m ↔
      ∀ S : Finset V, 3 ≤ #S →
        (((G.induce (S : Set V)).edgeSet.ncard : ℝ) - 1) / ((#S : ℝ) - 2) < m :=
  ⟨fun hm _ hS ↦ lt_of_le_of_lt (G.induced_twoDensity_le_maximalTwoDensity hS) hm,
    fun hm ↦ let ⟨S, hS, hSeq⟩ := exists_induced_twoDensity_eq_maximalTwoDensity h; hSeq ▸ hm S hS⟩

/-- Upper-bound characterization of `SimpleGraph.maximalTwoDensity` for `1 / 2 ≤ m`. -/
theorem maximalTwoDensity_le_iff [Finite V] {G : SimpleGraph V} {m : ℝ} (hm : 1 / 2 ≤ m) :
    G.maximalTwoDensity ≤ m ↔
      ∀ S : Finset V, 3 ≤ #S →
        (((G.induce (S : Set V)).edgeSet.ncard : ℝ) - 1) / ((#S : ℝ) - 2) ≤ m := by
  refine ⟨fun h _ hS ↦ (G.induced_twoDensity_le_maximalTwoDensity hS).trans h, fun h ↦ ?_⟩
  by_cases h2 : 2 ≤ G.edgeSet.ncard
  · exact (maximalTwoDensity_le_iff_of_two_le_edges h2).mpr h
  · push Not at h2; interval_cases he : G.edgeSet.ncard
    · rw [maximalTwoDensity_eq_zero_of_ncard_edgeSet_eq_zero he]; linarith
    · rw [maximalTwoDensity_eq_half_of_ncard_edgeSet_eq_one he]; exact hm

/-- Strict upper-bound characterization of `SimpleGraph.maximalTwoDensity` for `1 / 2 < m`. -/
theorem maximalTwoDensity_lt_iff [Finite V] {G : SimpleGraph V} {m : ℝ} (hm : 1 / 2 < m) :
    G.maximalTwoDensity < m ↔
      ∀ S : Finset V, 3 ≤ #S →
        (((G.induce (S : Set V)).edgeSet.ncard : ℝ) - 1) / ((#S : ℝ) - 2) < m := by
  refine ⟨fun h _ hS ↦ lt_of_le_of_lt (G.induced_twoDensity_le_maximalTwoDensity hS) h, fun h ↦ ?_⟩
  by_cases h2 : 2 ≤ G.edgeSet.ncard
  · exact (maximalTwoDensity_lt_iff_of_two_le_edges h2).mpr h
  · push Not at h2; interval_cases he : G.edgeSet.ncard
    · rw [maximalTwoDensity_eq_zero_of_ncard_edgeSet_eq_zero he]; linarith
    · rw [maximalTwoDensity_eq_half_of_ncard_edgeSet_eq_one he]; exact hm

/-- Equivalence between induced-subgraph and arbitrary-subgraph definitions of `m₂`. -/
theorem maximalTwoDensity_le_iff_forall_subgraph [Finite V] {G : SimpleGraph V} {m : ℝ}
    (hm : 1 / 2 ≤ m) :
    G.maximalTwoDensity ≤ m ↔
      ∀ J : G.Subgraph, 3 ≤ J.verts.ncard →
        ((J.coe.edgeSet.ncard : ℝ) - 1) / ((J.verts.ncard : ℝ) - 2) ≤ m := by
  let _ := Fintype.ofFinite V; classical
  rw [maximalTwoDensity_le_iff hm]; refine ⟨fun h J hJ ↦ ?_, fun h S hS ↦ ?_⟩
  · have hcard : J.verts.ncard = #J.verts.toFinset := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    rw [hcard] at hJ ⊢
    have h3r : (3 : ℝ) ≤ (#J.verts.toFinset : ℝ) := Nat.ofNat_le_cast.mpr hJ
    have hnum : (J.coe.edgeSet.ncard : ℝ) - 1 ≤
        ((G.induce (J.verts.toFinset : Set V)).edgeSet.ncard : ℝ) - 1 := by
      linarith [Nat.cast_le (α := ℝ).mpr (ncard_edgeSet_subgraph_le_toFinset G J)]
    exact (div_le_div_of_nonneg_right hnum (by linarith)).trans (h J.verts.toFinset hJ)
  · let J : G.Subgraph := (⊤ : G.Subgraph).induce (S : Set V)
    have hcard : J.verts.ncard = #S := by simp [J]
    have := h J (hcard ▸ hS); rwa [hcard, ncard_edgeSet_subgraph_induce] at this

/-- Subgraph-containment monotonicity: `H ⊑ G → m₂(H) ≤ m₂(G)`. -/
theorem maximalTwoDensity_le_of_isContained [Finite W] [Finite V] {H : SimpleGraph W}
    {G : SimpleGraph V} (h : H ⊑ G) : H.maximalTwoDensity ≤ G.maximalTwoDensity := by
  obtain ⟨f⟩ := h; have hedge := ncard_edgeSet_le_of_copy f
  by_cases h0 : H.edgeSet.ncard = 0
  · rw [maximalTwoDensity_eq_zero_of_ncard_edgeSet_eq_zero h0]; exact G.maximalTwoDensity_nonneg
  · by_cases h1 : H.edgeSet.ncard = 1
    · rw [maximalTwoDensity_eq_half_of_ncard_edgeSet_eq_one h1]
      exact half_le_maximalTwoDensity_of_one_le_ncard_edgeSet (by omega)
    · rw [maximalTwoDensity_le_iff_of_two_le_edges (by omega)]; intro S hS
      have h3r : (3 : ℝ) ≤ (#S : ℝ) := Nat.ofNat_le_cast.mpr hS
      have hnum : ((H.induce (S : Set W)).edgeSet.ncard : ℝ) - 1 ≤
          ((G.induce ((S.map f.toEmbedding : Finset V) : Set V)).edgeSet.ncard : ℝ) - 1 := by
        linarith [Nat.cast_le (α := ℝ).mpr (ncard_edgeSet_induce_le_map f S)]
      have hle : (((H.induce (S : Set W)).edgeSet.ncard : ℝ) - 1) / ((#S : ℝ) - 2) ≤
          (((G.induce ((S.map f.toEmbedding : Finset V) : Set V)).edgeSet.ncard : ℝ) - 1) /
            ((#(S.map f.toEmbedding) : ℝ) - 2) := by
        rw [Finset.card_map]; exact div_le_div_of_nonneg_right hnum (by linarith)
      exact hle.trans (G.induced_twoDensity_le_maximalTwoDensity (by rwa [Finset.card_map]))

/-- Spanning-subgraph monotonicity of `SimpleGraph.maximalTwoDensity`. -/
theorem maximalTwoDensity_mono [Finite V] {H G : SimpleGraph V} (hHG : H ≤ G) :
    H.maximalTwoDensity ≤ G.maximalTwoDensity :=
  maximalTwoDensity_le_of_isContained (IsContained.of_le hHG)

/-- Induced-subgraph monotonicity of `SimpleGraph.maximalTwoDensity`. -/
theorem maximalTwoDensity_induce_le [Finite V] (G : SimpleGraph V) (s : Set V) :
    (G.induce s).maximalTwoDensity ≤ G.maximalTwoDensity :=
  maximalTwoDensity_le_of_isContained (Copy.induce G s).isContained

/-- Graph isomorphisms preserve `SimpleGraph.maximalTwoDensity`. -/
theorem Iso.maximalTwoDensity_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.maximalTwoDensity = H.maximalTwoDensity :=
  le_antisymm (maximalTwoDensity_le_of_isContained e.isContained)
    (maximalTwoDensity_le_of_isContained e.isContained')

/-- For `3 ≤ Fintype.card V`, `⊤` has maximal $2$-density `(|V| + 1) / 2`. -/
theorem maximalTwoDensity_top [Fintype V] (hV : 3 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).maximalTwoDensity = ((Fintype.card V : ℝ) + 1) / 2 := by
  have hVr : (3 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr hV
  refine le_antisymm ?_ ?_
  · rw [maximalTwoDensity_le_iff (by linarith)]; intro S hS
    have hSr : (3 : ℝ) ≤ (#S : ℝ) := Nat.ofNat_le_cast.mpr hS
    have hSle : (#S : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr (Finset.card_le_univ S)
    have hch := ncard_edgeSet_induce_le_choose_two_real (⊤ : SimpleGraph V) S
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  · have hle := (⊤ : SimpleGraph V).self_twoDensity_le_maximalTwoDensity
      (by rwa [Nat.card_eq_fintype_card])
    rw [ncard_edgeSet_top, Nat.card_eq_fintype_card] at hle
    have hch := two_mul_choose_two_real (Fintype.card V)
    have heq : ((((Fintype.card V).choose 2 : ℕ) : ℝ) - 1) / ((Fintype.card V : ℝ) - 2) =
        ((Fintype.card V : ℝ) + 1) / 2 := by
      rw [div_eq_div_iff (by linarith) (by norm_num)]; nlinarith
    linarith

/-! ### 4. Cycles, Acyclicity, and Unicyclic Graphs -/

private lemma ncard_edgeSet_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).edgeSet.ncard = n := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩; rw [ncard_edgeSet_eq_card_edgeFinset]
  have hsum := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin (m + 3), (cycleGraph (m + 3)).degree v = 2 :=
    fun v ↦ cycleGraph_degree_three_le (n := m) (v := v)
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum; omega

private lemma cycle_two_neighbors_in_support {G : SimpleGraph V} {v : V} {c : G.Walk v v}
    (hc : c.IsCycle) {x : V} (hx : x ∈ c.support) :
    ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ u₁ ∈ c.support ∧ u₂ ∈ c.support ∧ G.Adj x u₁ ∧ G.Adj x u₂ := by
  classical
  let d := c.rotate x hx; have hd : d.IsCycle := hc.rotate hx; have hlen := hd.three_le_length
  let u₁ : V := d.getVert 1; let u₂ : V := d.getVert (d.length - 1)
  have hadj₁ : G.Adj x u₁ := by rw [← Walk.getVert_zero d]; exact d.adj_getVert_succ (by omega)
  have hadj₂ : G.Adj u₂ x := by
    rw [← show d.getVert (d.length - 1 + 1) = x by
      rw [Nat.sub_add_cancel (by omega), Walk.getVert_length]]; exact d.adj_getVert_succ (by omega)
  have hlt1 : 0 < d.support.tail.length := by rw [List.length_tail, Walk.length_support]; omega
  have hlt2 : d.length - 2 < d.support.tail.length := by
    rw [List.length_tail, Walk.length_support]; omega
  have h1 : d.support.tail[0]'hlt1 = u₁ := by
    rw [List.getElem_tail, Walk.support_getElem_eq_getVert]
  have h2 : d.support.tail[d.length - 2]'hlt2 = u₂ := by
    rw [List.getElem_tail, Walk.support_getElem_eq_getVert]; congr 1; omega
  have hne12 : u₁ ≠ u₂ := fun heq ↦ by
    have := (List.Nodup.getElem_inj_iff hd.support_nodup).mp (h1.trans (heq.trans h2.symm)); omega
  exact ⟨u₁, u₂, hne12,
    List.mem_of_mem_tail ((c.support_rotate x hx).mem_iff.mp (h1 ▸ List.getElem_mem hlt1)),
    List.mem_of_mem_tail ((c.support_rotate x hx).mem_iff.mp (h2 ▸ List.getElem_mem hlt2)),
    hadj₁, hadj₂.symm⟩

private lemma isAcyclic_subgraph_of_ne_top_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    {J : (cycleGraph n).Subgraph} (hJ : J ≠ ⊤) : J.coe.IsAcyclic := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩; intro v c hc
  let T : Set (Fin (m + 3)) := Subtype.val '' {x : J.verts | x ∈ c.support}
  have hsub_T : ∀ x ∈ T, ∀ y, (cycleGraph (m + 3)).Adj x y → J.Adj x y ∧ y ∈ T := by
    rintro _ ⟨x, hx, rfl⟩ y hadj
    obtain ⟨u₁, u₂, hne12, hu₁, hu₂, h1, h2⟩ := cycle_two_neighbors_in_support hc hx
    have hcardC : ((cycleGraph (m + 3)).neighborSet x.val).ncard = 2 := by
      rw [← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree]
      exact cycleGraph_degree_three_le (n := m) (v := x.val)
    have hpair_eq := Set.eq_of_subset_of_ncard_le
      (show ({u₁.val, u₂.val} : Set (Fin (m + 3))) ⊆ (cycleGraph (m + 3)).neighborSet x.val by
        rintro z (rfl | rfl) <;> exact J.adj_sub (by assumption))
      (by rw [Set.ncard_pair (fun h ↦ hne12 (Subtype.ext h)), hcardC]) (Set.toFinite _)
    exact (hpair_eq.symm.subset hadj).elim (fun h ↦ h ▸ ⟨h1, ⟨u₁, hu₁, rfl⟩⟩)
      fun h ↦ h ▸ ⟨h2, ⟨u₂, hu₂, rfl⟩⟩
  have hTuniv : ∀ y : Fin (m + 3), y ∈ T := fun y ↦ by
    have hwalk : ∀ {a b : Fin (m + 3)}, (cycleGraph (m + 3)).Walk a b → a ∈ T → b ∈ T := by
      intro a b p; induction p with
      | nil => exact id
      | @cons u w _ huw _ ih => intro hu; exact ih (hsub_T u hu w huw).2
    obtain ⟨p⟩ := preconnected_cycleGraph (n := m + 3) v.val y
    exact hwalk p ⟨v, Walk.start_mem_support c, rfl⟩
  apply hJ; ext x y
  · exact ⟨fun _ ↦ trivial, fun _ ↦ let ⟨x', _, hx'⟩ := hTuniv x; hx' ▸ x'.property⟩
  · exact ⟨fun hxy ↦ J.adj_sub hxy, fun hxy ↦ (hsub_T x (hTuniv x) y hxy).1⟩

private lemma maximalTwoDensity_le_one_of_isAcyclic [Finite V] {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) : G.maximalTwoDensity ≤ 1 := by
  rw [maximalTwoDensity_le_iff (by norm_num)]; intro S hS
  have : Nonempty (S : Set V) := (Finset.card_pos.mp (by omega : 0 < #S)).coe_sort
  have hbound := (hacyc.induce (S : Set V)).ncard_edgeSet_add_one_le_card
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at hbound
  have hSr : (3 : ℝ) ≤ (#S : ℝ) := Nat.ofNat_le_cast.mpr hS
  have hbr : ((G.induce (S : Set V)).edgeSet.ncard : ℝ) + 1 ≤ (#S : ℝ) := by exact_mod_cast hbound
  rw [div_le_one (by linarith)]; linarith

/-- For every `n ≥ 3`, `(cycleGraph n).maximalTwoDensity = (n - 1) / (n - 2)`. -/
theorem maximalTwoDensity_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).maximalTwoDensity = ((n : ℝ) - 1) / ((n : ℝ) - 2) := by
  have hnr : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hgt1 : (1 : ℝ) < ((n : ℝ) - 1) / ((n : ℝ) - 2) := by rw [one_lt_div (by linarith)]; linarith
  refine le_antisymm ?_ ?_
  · rw [maximalTwoDensity_le_iff (by linarith)]; intro S hS
    by_cases hSu : S = Finset.univ
    · subst hSu
      rw [ncard_edgeSet_induce_univ, ncard_edgeSet_cycleGraph hn, Finset.card_univ,
        Fintype.card_fin]
    · let J : (cycleGraph n).Subgraph := (⊤ : (cycleGraph n).Subgraph).induce (S : Set (Fin n))
      have hJne : J ≠ ⊤ := fun heq ↦ hSu (Finset.coe_injective (by
        have := congrArg Subgraph.verts heq; simpa [J] using this))
      obtain ⟨e⟩ := nonempty_iso_subgraph_induce (cycleGraph n) (S : Set (Fin n))
      have hle1 := maximalTwoDensity_le_one_of_isAcyclic
        (e.isAcyclic_iff.mp (isAcyclic_subgraph_of_ne_top_cycleGraph hn hJne))
      have hself := ((cycleGraph n).induce (S : Set (Fin n))).self_twoDensity_le_maximalTwoDensity
        (by rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset])
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at hself; linarith
  · have hle := (cycleGraph n).self_twoDensity_le_maximalTwoDensity
      (by simpa [Nat.card_eq_fintype_card] using hn)
    rwa [ncard_edgeSet_cycleGraph hn, Nat.card_eq_fintype_card, Fintype.card_fin] at hle

/-- Threshold characterization of acyclicity: `1 < G.maximalTwoDensity ↔ ¬ G.IsAcyclic`. -/
theorem one_lt_maximalTwoDensity_iff_not_isAcyclic [Finite V] {G : SimpleGraph V} :
    1 < G.maximalTwoDensity ↔ ¬ G.IsAcyclic := by
  refine ⟨fun hlt hacyc ↦ by linarith [maximalTwoDensity_le_one_of_isAcyclic hacyc], fun hnot ↦ ?_⟩
  rw [isAcyclic_iff_free_cycleGraph] at hnot; push Not at hnot; obtain ⟨n, hn, hcont⟩ := hnot
  have hnr : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have h1 : (1 : ℝ) < (cycleGraph n).maximalTwoDensity := by
    rw [maximalTwoDensity_cycleGraph hn, one_lt_div (by linarith)]; linarith
  exact lt_of_lt_of_le h1 (maximalTwoDensity_le_of_isContained hcont)

/-- A finite simple graph `G` has `G.maximalTwoDensity ≤ 1` iff `G` is acyclic. -/
theorem maximalTwoDensity_le_one_iff_isAcyclic [Finite V] {G : SimpleGraph V} :
    G.maximalTwoDensity ≤ 1 ↔ G.IsAcyclic := by
  rw [← not_lt, one_lt_maximalTwoDensity_iff_not_isAcyclic, not_not]

/-- If `∀ v, 2 ≤ G.degree v` and `#G.edgeFinset ≤ Fintype.card V`, then `G` is `2`-regular. -/
theorem isRegularOfDegree_two_of_two_le_degree_of_card_edgeFinset_le [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (hedges : #G.edgeFinset ≤ Fintype.card V) : G.IsRegularOfDegree 2 := by
  have hsum_le : ∑ v : V, G.degree v ≤ ∑ _v : V, 2 := by
    rw [G.sum_degrees_eq_twice_card_edges, Finset.sum_const, Finset.card_univ, smul_eq_mul]; omega
  intro v; by_contra hne
  have := Finset.sum_lt_sum (fun u _ ↦ hdeg u)
    ⟨v, Finset.mem_univ v, lt_of_le_of_ne (hdeg v) (Ne.symm hne)⟩; omega

/-- Every finite connected graph with minimum degree `≥ 2` and `e(G) ≤ |V|` has `3 ≤ |V|` and is
isomorphic to `cycleGraph (Fintype.card V)`. -/
theorem nonempty_iso_cycleGraph_of_connected_of_two_le_degree_of_ncard_edgeSet_le [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hdeg : ∀ v : V, 2 ≤ G.degree v) (hedges : G.edgeSet.ncard ≤ Fintype.card V) :
    3 ≤ Fintype.card V ∧ Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  rw [ncard_edgeSet_eq_card_edgeFinset] at hedges
  exact nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hconn
    (isRegularOfDegree_two_of_two_le_degree_of_card_edgeFinset_le hdeg hedges)

/-- If a bipartite graph `G` is isomorphic to `cycleGraph n` (`3 ≤ n`), then `4 ≤ n`, `Even n`,
and `G.maximalTwoDensity ≤ 3 / 2`. -/
theorem maximalTwoDensity_le_three_halves_of_isBipartite_of_iso_cycleGraph [Finite V]
    {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n) (hbip : G.IsBipartite) (e : G ≃g cycleGraph n) :
    4 ≤ n ∧ Even n ∧ G.maximalTwoDensity ≤ 3 / 2 := by
  have hcbip : (cycleGraph n).IsBipartite := let ⟨c⟩ := hbip; ⟨c.comp e.symm.toHom⟩
  have heven : Even n := by
    by_contra hnot
    have h3 := chromaticNumber_cycleGraph_of_odd n (by omega) (Nat.not_even_iff_odd.mp hnot)
    have hle2 := chromaticNumber_le_two_iff_isBipartite.mpr hcbip
    rw [h3] at hle2; exact absurd hle2 (by decide)
  have hn4 : 4 ≤ n := by obtain ⟨k, hk⟩ := heven; omega
  refine ⟨hn4, heven, ?_⟩; rw [e.maximalTwoDensity_eq, maximalTwoDensity_cycleGraph hn]
  have hn4r : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn4
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

/-- If a finite connected graph `G` has `|V| < e(G)`, then `G` contains two cycles whose edge lists
differ. -/
theorem exists_two_cycles_of_connected_of_card_lt_ncard_edgeSet [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : Fintype.card V < G.edgeSet.ncard) :
    ∃ (v₁ v₂ : V) (c₁ : G.Walk v₁ v₁) (c₂ : G.Walk v₂ v₂),
      c₁.IsCycle ∧ c₂.IsCycle ∧ ∃ e ∈ c₁.edges, e ∉ c₂.edges := by
  classical
  obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le; have hTcard := hT.card_edgeFinset
  rw [ncard_edgeSet_eq_card_edgeFinset] at hcard
  have hsdiff : 2 ≤ #(G.edgeFinset \ T.edgeFinset) := by
    rw [Finset.card_sdiff_of_subset (edgeFinset_mono hTG)]; omega
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < #(G.edgeFinset \ T.edgeFinset))
  have mk_cycle : ∀ e ∈ G.edgeFinset \ T.edgeFinset,
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ e ∈ c.edges ∧
        ∀ e' ∈ c.edges, e' = e ∨ e' ∈ T.edgeFinset := by
    intro e he; induction e using Sym2.ind with | _ u v =>
    have heG : G.Adj u v := mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1
    have heT : ¬ T.Adj u v := fun h ↦ (Finset.mem_sdiff.mp he).2 (mem_edgeFinset.mpr h)
    obtain ⟨p, hp, _⟩ := hT.existsUnique_path v u; let pG : G.Walk v u := p.mapLe hTG
    have hmap_edges : pG.edges = p.edges := by simp [pG, Walk.mapLe, Walk.edges_map]
    refine ⟨u, Walk.cons heG pG, (Walk.cons_isCycle_iff pG heG).mpr
      ⟨hp.mapLe hTG, fun hmem ↦ heT (p.adj_of_mem_edges (hmap_edges ▸ hmem))⟩,
      by simp, fun e' he' ↦ (List.mem_cons.mp he').elim Or.inl fun htail ↦
        Or.inr (mem_edgeFinset.mpr (p.edges_subset_edgeSet (hmap_edges ▸ htail)))⟩
  obtain ⟨u₁, c₁, hc₁, h1in, _⟩ := mk_cycle e₁ he₁
  obtain ⟨u₂, c₂, hc₂, _, h2sub⟩ := mk_cycle e₂ he₂
  refine ⟨u₁, u₂, c₁, c₂, hc₁, hc₂, e₁, h1in, fun h1in2 ↦
    (h2sub e₁ h1in2).elim (fun h ↦ hne h) (Finset.mem_sdiff.mp he₁).2⟩

/-! ### 5. Mixed $2$-Density -/

section MixedTwoDensity

variable {W₁ W₂ W₁' W₂' : Type*}

/-- The *mixed $2$-density* $m_2(H_1, H_2) := m_{2 - 1 / m_2(H_2)}(H_1)$. -/
noncomputable def mixedTwoDensity [Finite W₁] [Finite W₂]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) : ℝ :=
  H₁.maximalAlphaDensity (2 - 1 / H₂.maximalTwoDensity)

theorem mixedTwoDensity_def [Finite W₁] [Finite W₂]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) :
    mixedTwoDensity H₁ H₂ = H₁.maximalAlphaDensity (2 - 1 / H₂.maximalTwoDensity) := rfl

/-- The mixed $2$-density of any two finite simple graphs is nonnegative. -/
theorem mixedTwoDensity_nonneg [Finite W₁] [Finite W₂]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) : 0 ≤ mixedTwoDensity H₁ H₂ :=
  H₁.maximalAlphaDensity_nonneg _

/-- Subgraph-containment monotonicity of `SimpleGraph.mixedTwoDensity` in its first argument. -/
theorem mixedTwoDensity_mono_left [Finite W₁] [Finite W₁'] [Finite W₂]
    {H₁ : SimpleGraph W₁} {H₁' : SimpleGraph W₁'} (h : H₁ ⊑ H₁') (H₂ : SimpleGraph W₂) :
    mixedTwoDensity H₁ H₂ ≤ mixedTwoDensity H₁' H₂ :=
  maximalAlphaDensity_le_of_isContained h _

/-- Subgraph-containment monotonicity of `SimpleGraph.mixedTwoDensity` in its second argument. -/
theorem mixedTwoDensity_mono_right [Finite W₁] [Finite W₂] [Finite W₂']
    (H₁ : SimpleGraph W₁) {H₂ : SimpleGraph W₂} {H₂' : SimpleGraph W₂'}
    (hpos : 0 < H₂.maximalTwoDensity) (h : H₂ ⊑ H₂') :
    mixedTwoDensity H₁ H₂ ≤ mixedTwoDensity H₁ H₂' := by
  have hle := maximalTwoDensity_le_of_isContained h; have hinv := one_div_le_one_div_of_le hpos hle
  have hβ : 2 - 1 / H₂'.maximalTwoDensity < 2 := by
    linarith [one_div_pos.mpr (lt_of_lt_of_le hpos hle)]
  exact H₁.maximalAlphaDensity_mono_alpha (by linarith) hβ

/-- Graph isomorphisms preserve `SimpleGraph.mixedTwoDensity`. -/
theorem Iso.mixedTwoDensity_eq [Finite W₁] [Finite W₁'] [Finite W₂] [Finite W₂']
    {H₁ : SimpleGraph W₁} {H₁' : SimpleGraph W₁'} {H₂ : SimpleGraph W₂} {H₂' : SimpleGraph W₂'}
    (e₁ : H₁ ≃g H₁') (e₂ : H₂ ≃g H₂') :
    mixedTwoDensity H₁ H₂ = mixedTwoDensity H₁' H₂' := by
  rw [mixedTwoDensity_def, mixedTwoDensity_def, e₂.maximalTwoDensity_eq, e₁.maximalAlphaDensity_eq]

private lemma mixedTwoDensity_lower_of_two_edges [Finite W₁] [Finite W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (hpos : 0 < H₂.maximalTwoDensity)
    (h2 : 2 ≤ H₁.edgeSet.ncard) :
    ∃ S : Finset W₁, 3 ≤ #S ∧
      ((H₁.induce (S : Set W₁)).edgeSet.ncard : ℝ) /
        ((#S : ℝ) - (2 - 1 / H₂.maximalTwoDensity)) ≤ mixedTwoDensity H₁ H₂ ∧
      ((H₁.induce (S : Set W₁)).edgeSet.ncard : ℝ) =
        H₁.maximalTwoDensity * ((#S : ℝ) - 2) + 1 := by
  have hα : 2 - 1 / H₂.maximalTwoDensity < 2 := by linarith [one_div_pos.mpr hpos]
  obtain ⟨S, hS, hSeq⟩ := exists_induced_twoDensity_eq_maximalTwoDensity h2
  have hS3r : (3 : ℝ) ≤ (#S : ℝ) := Nat.ofNat_le_cast.mpr hS
  refine ⟨S, hS, H₁.ncard_edgeSet_induce_div_sub_le_maximalAlphaDensity hα (by omega), ?_⟩
  linarith [(div_eq_iff (by linarith : (#S : ℝ) - 2 ≠ 0)).mp hSeq]

private lemma mul_sub_two_sub_inv {a b : ℝ} (ha : a ≠ 0) :
    a * (b - (2 - 1 / a)) = a * (b - 2) + 1 := by field_simp; ring

/-- Nonstrict lower sandwich bound: if `0 < m₂(H₂) ≤ m₂(H₁)`, then `m₂(H₂) ≤ m₂(H₁, H₂)`. -/
theorem maximalTwoDensity_le_mixedTwoDensity [Finite W₁] [Finite W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (hpos : 0 < H₂.maximalTwoDensity) (hle : H₂.maximalTwoDensity ≤ H₁.maximalTwoDensity) :
    H₂.maximalTwoDensity ≤ mixedTwoDensity H₁ H₂ := by
  have hα : 2 - 1 / H₂.maximalTwoDensity < 2 := by linarith [one_div_pos.mpr hpos]
  by_cases h2 : 2 ≤ H₁.edgeSet.ncard
  · obtain ⟨S, hS, hbound, he⟩ := mixedTwoDensity_lower_of_two_edges hpos h2
    have hS3r : (3 : ℝ) ≤ (#S : ℝ) := Nat.ofNat_le_cast.mpr hS
    have hmul := mul_sub_two_sub_inv (b := (#S : ℝ)) hpos.ne'
    exact ((le_div_iff₀ (by linarith)).mpr (by nlinarith)).trans hbound
  · let _ := Fintype.ofFinite W₁; classical
    have h1eq : H₁.edgeSet.ncard = 1 := by
      have := maximalTwoDensity_pos_iff.mp (lt_of_lt_of_le hpos hle); omega
    have hm2 : H₂.maximalTwoDensity = 1 / 2 := by
      linarith [maximalTwoDensity_eq_half_of_ncard_edgeSet_eq_one h1eq,
        half_le_maximalTwoDensity_of_one_le_ncard_edgeSet (maximalTwoDensity_pos_iff.mp hpos)]
    obtain ⟨e, he⟩ := Finset.card_pos.mp
      (by rw [← ncard_edgeSet_eq_card_edgeFinset, h1eq]; omega : 0 < #H₁.edgeFinset)
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset] at he; let S : Finset W₁ := {u, v}
    have hS2 : #S = 2 := Finset.card_pair he.ne
    have hSe : 1 ≤ (H₁.induce (S : Set W₁)).edgeSet.ncard := by
      rw [ncard_edgeSet_eq_card_edgeFinset]
      exact Finset.card_pos.mpr ⟨s(⟨u, by simp [S]⟩, ⟨v, by simp [S]⟩), mem_edgeFinset.mpr he⟩
    have hSer : (1 : ℝ) ≤ ((H₁.induce (S : Set W₁)).edgeSet.ncard : ℝ) := by exact_mod_cast hSe
    have hbound := H₁.ncard_edgeSet_induce_div_sub_le_maximalAlphaDensity hα (S := S) (by omega)
    have h0 : (2 : ℝ) - 1 / (1 / 2) = 0 := by norm_num
    rw [mixedTwoDensity_def, hm2, h0]; rw [hm2, hS2, h0, Nat.cast_ofNat, sub_zero] at hbound
    linarith

/-- Nonstrict upper sandwich bound: if `0 < m₂(H₂) ≤ m₂(H₁)`, then `m₂(H₁, H₂) ≤ m₂(H₁)`. -/
theorem mixedTwoDensity_le_maximalTwoDensity [Finite W₁] [Finite W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (hpos : 0 < H₂.maximalTwoDensity) (hle : H₂.maximalTwoDensity ≤ H₁.maximalTwoDensity) :
    mixedTwoDensity H₁ H₂ ≤ H₁.maximalTwoDensity := by
  have hα : 2 - 1 / H₂.maximalTwoDensity < 2 := by linarith [one_div_pos.mpr hpos]
  rw [mixedTwoDensity_def, maximalAlphaDensity_le_iff hα (by linarith)]; intro S hS
  have hSr : (2 : ℝ) ≤ (#S : ℝ) := Nat.ofNat_le_cast.mpr hS
  have he := induced_edges_le_twoDensity_mul_sub_two_add_one H₁ hS
  have hge1 : (1 : ℝ) ≤ H₁.maximalTwoDensity * (1 / H₂.maximalTwoDensity) := by
    rw [mul_one_div, one_le_div hpos]; exact hle
  rw [div_le_iff₀ (by linarith)]; nlinarith

/-- Strict lower sandwich bound: if `0 < m₂(H₂) < m₂(H₁)`, then `m₂(H₂) < m₂(H₁, H₂)`. -/
theorem maximalTwoDensity_lt_mixedTwoDensity [Finite W₁] [Finite W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (hpos : 0 < H₂.maximalTwoDensity) (hlt : H₂.maximalTwoDensity < H₁.maximalTwoDensity) :
    H₂.maximalTwoDensity < mixedTwoDensity H₁ H₂ := by
  have h2 := two_le_ncard_edgeSet_of_half_lt_maximalTwoDensity (lt_of_le_of_lt
    (half_le_maximalTwoDensity_of_one_le_ncard_edgeSet (maximalTwoDensity_pos_iff.mp hpos)) hlt)
  obtain ⟨S, hS, hbound, he⟩ := mixedTwoDensity_lower_of_two_edges hpos h2
  have hS3r : (3 : ℝ) ≤ (#S : ℝ) := Nat.ofNat_le_cast.mpr hS
  have hmul := mul_sub_two_sub_inv (b := (#S : ℝ)) hpos.ne'
  exact lt_of_lt_of_le
    ((lt_div_iff₀ (by linarith [one_div_pos.mpr hpos])).mpr (by nlinarith)) hbound

/-- Strict upper sandwich bound: if `0 < m₂(H₂) < m₂(H₁)`, then `m₂(H₁, H₂) < m₂(H₁)`. -/
theorem mixedTwoDensity_lt_maximalTwoDensity [Finite W₁] [Finite W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (hpos : 0 < H₂.maximalTwoDensity) (hlt : H₂.maximalTwoDensity < H₁.maximalTwoDensity) :
    mixedTwoDensity H₁ H₂ < H₁.maximalTwoDensity := by
  let _ := Fintype.ofFinite W₁
  have hα : 2 - 1 / H₂.maximalTwoDensity < 2 := by linarith [one_div_pos.mpr hpos]
  have h2 := two_le_ncard_edgeSet_of_half_lt_maximalTwoDensity (lt_of_le_of_lt
    (half_le_maximalTwoDensity_of_one_le_ncard_edgeSet (maximalTwoDensity_pos_iff.mp hpos)) hlt)
  have hW1 : 2 ≤ Fintype.card W₁ := by
    have h3 := three_le_natCard_of_two_le_ncard_edgeSet h2
    rw [Nat.card_eq_fintype_card] at h3; omega
  rw [mixedTwoDensity_def, maximalAlphaDensity_lt_iff hα hW1]; intro S hS
  have hSr : (2 : ℝ) ≤ (#S : ℝ) := Nat.ofNat_le_cast.mpr hS
  have he := induced_edges_le_twoDensity_mul_sub_two_add_one H₁ hS
  have hgt1 : (1 : ℝ) < H₁.maximalTwoDensity * (1 / H₂.maximalTwoDensity) := by
    rw [mul_one_div, one_lt_div hpos]; exact hlt
  rw [div_lt_iff₀ (by linarith)]; nlinarith

end MixedTwoDensity

/-! ### 6. Strictly $2$-Balanced Graphs -/

/-- A finite simple graph `G` is *strictly $2$-balanced* if every proper subgraph `J ≠ ⊤` has
strictly smaller maximal $2$-density than `G`. -/
def IsStrictlyTwoBalanced [Finite V] (G : SimpleGraph V) : Prop :=
  ∀ J : G.Subgraph, J ≠ ⊤ → J.coe.maximalTwoDensity < G.maximalTwoDensity

theorem isStrictlyTwoBalanced_def [Finite V] (G : SimpleGraph V) :
    G.IsStrictlyTwoBalanced ↔
      ∀ J : G.Subgraph, J ≠ ⊤ → J.coe.maximalTwoDensity < G.maximalTwoDensity := Iff.rfl

@[simp]
theorem isStrictlyTwoBalanced_iff [Finite V] (G : SimpleGraph V) :
    G.IsStrictlyTwoBalanced ↔
      ∀ J : G.Subgraph, J ≠ ⊤ → J.coe.maximalTwoDensity < G.maximalTwoDensity := Iff.rfl

private lemma Iso.isStrictlyTwoBalanced_of [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (hG : G.IsStrictlyTwoBalanced) : H.IsStrictlyTwoBalanced := by
  intro J hJ; let K : G.Subgraph := J.map e.symm.toHom
  have hKne : K ≠ ⊤ := fun htop ↦ hJ (by
    ext x y
    · exact ⟨fun _ ↦ trivial, fun _ ↦
        let ⟨_, hz, hzx⟩ := show e.symm x ∈ K.verts by rw [htop]; trivial
        (e.symm.injective hzx) ▸ hz⟩
    · exact ⟨fun hxy ↦ J.adj_sub hxy, fun hxy ↦
        let ⟨_, _, hab, ha, hb⟩ :=
          show K.Adj (e.symm x) (e.symm y) by rw [htop]; exact e.symm.map_rel_iff.mpr hxy
        (e.symm.injective ha) ▸ (e.symm.injective hb) ▸ hab⟩)
  obtain ⟨hiso⟩ := nonempty_iso_map_of_injective e.symm.toHom e.symm.injective J
  rw [← e.maximalTwoDensity_eq, hiso.maximalTwoDensity_eq]; exact hG K hKne

/-- Graph isomorphisms preserve `SimpleGraph.IsStrictlyTwoBalanced`. -/
theorem Iso.isStrictlyTwoBalanced_iff [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.IsStrictlyTwoBalanced ↔ H.IsStrictlyTwoBalanced :=
  ⟨e.isStrictlyTwoBalanced_of, e.symm.isStrictlyTwoBalanced_of⟩

private lemma IsStrictlyTwoBalanced.induce_lt [Fintype V] {G : SimpleGraph V}
    (hbal : G.IsStrictlyTwoBalanced) {S : Finset V} (hS : S ≠ Finset.univ) :
    (G.induce (S : Set V)).maximalTwoDensity < G.maximalTwoDensity := by
  let J : G.Subgraph := (⊤ : G.Subgraph).induce (S : Set V)
  have hJne : J ≠ ⊤ := fun heq ↦ hS (Finset.coe_injective (by
    have := congrArg Subgraph.verts heq; simpa [J] using this))
  obtain ⟨e⟩ := nonempty_iso_subgraph_induce G (S : Set V)
  rw [← e.maximalTwoDensity_eq]; exact hbal J hJne

/-- For a strictly $2$-balanced graph `G` with `2 ≤ e(G)`, `m₂(G) = (e(G) - 1) / (|V| - 2)`. -/
theorem IsStrictlyTwoBalanced.maximalTwoDensity_eq_global [Fintype V] {G : SimpleGraph V}
    (hbal : G.IsStrictlyTwoBalanced) (h2 : 2 ≤ G.edgeSet.ncard) :
    G.maximalTwoDensity = ((G.edgeSet.ncard : ℝ) - 1) / ((Fintype.card V : ℝ) - 2) := by
  obtain ⟨S, hS, hSeq⟩ := exists_induced_twoDensity_eq_maximalTwoDensity h2
  by_cases hSu : S = Finset.univ
  · subst hSu; rw [← hSeq, ncard_edgeSet_induce_univ, Finset.card_univ]
  · exfalso; have hlt := hbal.induce_lt hSu
    have hle := (G.induce (S : Set V)).self_twoDensity_le_maximalTwoDensity
      (by rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset])
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, hSeq] at hle; linarith

/-- Every finite simple graph `G` has a strictly $2$-balanced subgraph `H` with
`H.coe.maximalTwoDensity = G.maximalTwoDensity`. -/
theorem exists_isStrictlyTwoBalanced_subgraph [Finite V] (G : SimpleGraph V) :
    ∃ H : G.Subgraph, H.coe.IsStrictlyTwoBalanced ∧
      H.coe.maximalTwoDensity = G.maximalTwoDensity := by
  let s : Set G.Subgraph := {J : G.Subgraph | J.coe.maximalTwoDensity = G.maximalTwoDensity}
  have hs_ne : s.Nonempty := ⟨⊤, (Subgraph.topIso (G := G)).maximalTwoDensity_eq⟩
  obtain ⟨H, hHmem, hHmin⟩ := Set.Finite.exists_minimal (Set.toFinite s) hs_ne
  refine ⟨H, ?_, hHmem⟩; intro K hKne; let K' : G.Subgraph := K.map H.hom
  have hK'le : K' ≤ H := ⟨fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property, fun _ _ ⟨_, _, hxy, ha, hb⟩ ↦
    ha ▸ hb ▸ K.adj_sub hxy⟩
  have hK'ne : K' ≠ H := fun heq ↦ hKne (by
    ext x y
    · exact ⟨fun _ ↦ trivial, fun _ ↦
        let ⟨_, hz, hzx⟩ := show x.val ∈ K'.verts by rw [heq]; exact x.property
        (Subtype.ext hzx) ▸ hz⟩
    · exact ⟨fun hxy ↦ K.adj_sub hxy, fun hxy ↦
        let ⟨_, _, hab, ha, hb⟩ := show K'.Adj x.val y.val by rw [heq]; exact hxy
        (Subtype.ext ha) ▸ (Subtype.ext hb) ▸ hab⟩)
  obtain ⟨hiso⟩ := nonempty_iso_map_of_injective H.hom Subtype.val_injective K
  refine lt_of_le_of_ne (maximalTwoDensity_le_of_isContained K.coe_isContained) fun heq ↦ ?_
  have hK'mem : K' ∈ s := show K'.coe.maximalTwoDensity = G.maximalTwoDensity by
    rw [← hiso.maximalTwoDensity_eq, heq, hHmem]
  exact hK'ne (le_antisymm hK'le (hHmin hK'mem hK'le))

/-- Every strictly $2$-balanced graph `G` with `0 < G.maximalTwoDensity` is connected. -/
theorem IsStrictlyTwoBalanced.connected [Finite V] {G : SimpleGraph V}
    (hbal : G.IsStrictlyTwoBalanced) (hpos : 0 < G.maximalTwoDensity) : G.Connected := by
  let _ := Fintype.ofFinite V; classical
  have hV2 : 2 ≤ Fintype.card V := by
    have := two_le_natCard_of_one_le_ncard_edgeSet (maximalTwoDensity_pos_iff.mp hpos)
    rwa [Nat.card_eq_fintype_card] at this
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega); refine ⟨fun u v ↦ ?_⟩; by_contra hnreach
  let A : Finset V := Finset.univ.filter (G.Reachable u); let B : Finset V := Finset.univ \ A
  have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Reachable.refl u⟩
  have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simp [A, hnreach]⟩
  have hdisj : Disjoint A B := Finset.disjoint_sdiff
  have hunion : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
  have hcard_sum : #A + #B = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hedge_sum := ncard_edgeSet_partition G hdisj hunion fun x hx y hy hadj ↦
    (Finset.mem_sdiff.mp hy).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hx).2.trans hadj.reachable⟩)
  have hmA := hbal.induce_lt (S := A) fun h ↦
    (Finset.mem_sdiff.mp hvB).2 (h.symm ▸ Finset.mem_univ v)
  have hmB := hbal.induce_lt (S := B) fun h ↦
    (Finset.mem_sdiff.mp (h.symm ▸ Finset.mem_univ u)).2 huA
  by_cases h2e : 2 ≤ G.edgeSet.ncard
  · have hglob := hbal.maximalTwoDensity_eq_global h2e
    have hV3r : (3 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr (by
      have := three_le_natCard_of_two_le_ncard_edgeSet h2e; rwa [Nat.card_eq_fintype_card] at this)
    have hglob' : (G.edgeSet.ncard : ℝ) - 1 = G.maximalTwoDensity * ((Fintype.card V : ℝ) - 2) := by
      linarith [(div_eq_iff (by linarith : (Fintype.card V : ℝ) - 2 ≠ 0)).mp hglob.symm]
    have zero_contra : ∀ X : Finset V, (G.induce (X : Set V)).edgeSet.ncard = G.edgeSet.ncard →
        #X < Fintype.card V → False := fun X hXe hXlt ↦ by
      have hX3 : 3 ≤ #X := by
        have := three_le_natCard_of_two_le_ncard_edgeSet (G := G.induce (X : Set V)) (by omega)
        rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset] at this
      have hXle := G.induced_twoDensity_le_maximalTwoDensity hX3; rw [hXe] at hXle
      have hX3r : (3 : ℝ) ≤ (#X : ℝ) := Nat.ofNat_le_cast.mpr hX3
      have hXltr : (#X : ℝ) < (Fintype.card V : ℝ) := Nat.cast_lt.mpr hXlt
      have h2er : (2 : ℝ) ≤ (G.edgeSet.ncard : ℝ) := Nat.ofNat_le_cast.mpr h2e
      have hgt : G.maximalTwoDensity < ((G.edgeSet.ncard : ℝ) - 1) / ((#X : ℝ) - 2) := by
        rw [hglob]; exact div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)
      linarith
    by_cases heA0 : (G.induce (A : Set V)).edgeSet.ncard = 0
    · exact zero_contra B (by omega) (by have := Finset.card_pos.mpr ⟨u, huA⟩; omega)
    · by_cases heB0 : (G.induce (B : Set V)).edgeSet.ncard = 0
      · exact zero_contra A (by omega) (by have := Finset.card_pos.mpr ⟨v, hvB⟩; omega)
      · have heA1 := Nat.pos_of_ne_zero heA0; have heB1 := Nat.pos_of_ne_zero heB0
        have hAb := induced_edges_le_twoDensity_mul_sub_two_add_one G (S := A) (by
          have := two_le_natCard_of_one_le_ncard_edgeSet heA1
          rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset] at this)
        have hBb := induced_edges_le_twoDensity_mul_sub_two_add_one G (S := B) (by
          have := two_le_natCard_of_one_le_ncard_edgeSet heB1
          rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset] at this)
        have hm_half := lt_of_le_of_lt (half_le_maximalTwoDensity_of_one_le_ncard_edgeSet heA1) hmA
        have hcard_r : (#A : ℝ) + (#B : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hcard_sum
        have hedge_r : ((G.induce (A : Set V)).edgeSet.ncard : ℝ) +
            ((G.induce (B : Set V)).edgeSet.ncard : ℝ) = (G.edgeSet.ncard : ℝ) := by
          exact_mod_cast hedge_sum
        nlinarith
  · have h1e := maximalTwoDensity_pos_iff.mp hpos
    have hmG := maximalTwoDensity_eq_half_of_ncard_edgeSet_eq_one (by omega : G.edgeSet.ncard = 1)
    rcases (by omega : (G.induce (A : Set V)).edgeSet.ncard = 1 ∨
        (G.induce (B : Set V)).edgeSet.ncard = 1) with hA1 | hB1
    · rw [maximalTwoDensity_eq_half_of_ncard_edgeSet_eq_one hA1, hmG] at hmA; linarith
    · rw [maximalTwoDensity_eq_half_of_ncard_edgeSet_eq_one hB1, hmG] at hmB; linarith

/-- Every finite graph `G` with `1 < G.maximalTwoDensity` contains a connected strictly
$2$-balanced subgraph `H` with `H.coe.maximalTwoDensity = G.maximalTwoDensity`. -/
theorem exists_isStrictlyTwoBalanced_subgraph_of_one_lt [Finite V] {G : SimpleGraph V}
    (h1 : 1 < G.maximalTwoDensity) :
    ∃ H : G.Subgraph, H.coe.IsStrictlyTwoBalanced ∧ H.coe.Connected ∧
      H.coe.maximalTwoDensity = G.maximalTwoDensity := by
  obtain ⟨H, hbal, heq⟩ := G.exists_isStrictlyTwoBalanced_subgraph
  exact ⟨H, hbal, hbal.connected (by linarith), heq⟩

/-- In a strictly $2$-balanced graph `G` with `2 ≤ e(G)`, every vertex has degree `≥ m₂(G)`. -/
theorem IsStrictlyTwoBalanced.maximalTwoDensity_le_degree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hbal : G.IsStrictlyTwoBalanced) (h2 : 2 ≤ G.edgeSet.ncard) (v : V) :
    G.maximalTwoDensity ≤ (G.degree v : ℝ) := by
  classical
  have hV3 : 3 ≤ Fintype.card V := by
    have := three_le_natCard_of_two_le_ncard_edgeSet h2; rwa [Nat.card_eq_fintype_card] at this
  have hV3r : (3 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr hV3
  have hglob' : (G.edgeSet.ncard : ℝ) - 1 = G.maximalTwoDensity * ((Fintype.card V : ℝ) - 2) := by
    linarith [(div_eq_iff (by linarith : (Fintype.card V : ℝ) - 2 ≠ 0)).mp
      (hbal.maximalTwoDensity_eq_global h2).symm]
  let S : Finset V := Finset.univ.erase v; have hScard : #S = Fintype.card V - 1 := by simp [S]
  have hbd := induced_edges_le_twoDensity_mul_sub_two_add_one G (S := S) (by omega)
  have hdeg_r : ((G.induce (S : Set V)).edgeSet.ncard : ℝ) + (G.degree v : ℝ) =
      (G.edgeSet.ncard : ℝ) := by
    exact_mod_cast (by
      rw [ncard_edgeSet_eq_card_edgeFinset, ncard_edgeSet_eq_card_edgeFinset]
      exact card_edgeFinset_erase_add_degree G v)
  have hSr : (#S : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [hScard, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  nlinarith

/-- In a strictly $2$-balanced graph `G` with `1 < G.maximalTwoDensity`, every vertex has degree
at least `2`. -/
theorem IsStrictlyTwoBalanced.two_le_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hbal : G.IsStrictlyTwoBalanced) (h1 : 1 < G.maximalTwoDensity) (v : V) : 2 ≤ G.degree v := by
  have h2 := two_le_ncard_edgeSet_of_half_lt_maximalTwoDensity (G := G) (by linarith)
  have hnat : 1 < G.degree v := by
    exact_mod_cast lt_of_lt_of_le h1 (hbal.maximalTwoDensity_le_degree h2 v)
  omega

/-- Every cycle graph `cycleGraph n` with `3 ≤ n` is strictly $2$-balanced. -/
theorem isStrictlyTwoBalanced_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsStrictlyTwoBalanced := by
  intro J hJ; rw [maximalTwoDensity_cycleGraph hn]
  have hle1 :=
    maximalTwoDensity_le_one_iff_isAcyclic.mpr (isAcyclic_subgraph_of_ne_top_cycleGraph hn hJ)
  have hnr : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have h1 : (1 : ℝ) < ((n : ℝ) - 1) / ((n : ℝ) - 2) := by rw [one_lt_div (by linarith)]; linarith
  linarith

/-- Every complete graph `⊤` on at least `2` vertices is strictly $2$-balanced. -/
theorem isStrictlyTwoBalanced_top [Fintype V] (hV : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).IsStrictlyTwoBalanced := by
  classical
  intro J hJ
  have verts_univ_of_card : Nat.card J.verts = Fintype.card V → J.verts = Set.univ := fun hc ↦ by
    have hfin : J.verts.toFinset = Finset.univ := Finset.eq_univ_of_card _
      (by rwa [← Set.ncard_coe_finset, Set.coe_toFinset, ← Nat.card_coe_set_eq])
    rw [← Set.coe_toFinset J.verts, hfin, Finset.coe_univ]
  by_cases hV2 : Fintype.card V = 2
  · have htop1 : (⊤ : SimpleGraph V).edgeSet.ncard = 1 := by
      rw [ncard_edgeSet_top, Nat.card_eq_fintype_card, hV2]; decide
    rw [maximalTwoDensity_eq_half_of_ncard_edgeSet_eq_one htop1]
    have hJe0 : J.coe.edgeSet.ncard = 0 := by
      by_contra hne; have hJ1 := Nat.pos_of_ne_zero hne
      have hJv2 := two_le_natCard_of_one_le_ncard_edgeSet hJ1
      have hJleV : Nat.card J.verts ≤ Fintype.card V := by
        rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_of_injective _ Subtype.val_injective
      have hJe1 := le_antisymm (htop1 ▸ ncard_edgeSet_le_of_copy J.coeCopy) hJ1
      exact hJ (subgraph_eq_top_of_verts_eq_univ_of_ncard_edgeSet_eq
        (verts_univ_of_card (by omega)) (by omega))
    rw [maximalTwoDensity_eq_zero_of_ncard_edgeSet_eq_zero hJe0]; norm_num
  · have hV3 : 3 ≤ Fintype.card V := by omega
    have hV3r : (3 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr hV3
    rw [maximalTwoDensity_top hV3, maximalTwoDensity_lt_iff (by linarith)]; intro S hS
    have hS3r : (3 : ℝ) ≤ (#S : ℝ) := Nat.ofNat_le_cast.mpr hS
    by_cases hSlt : #S < Fintype.card V
    · have hch := ncard_edgeSet_induce_le_choose_two_real J.coe S
      have hSltr : (#S : ℝ) < (Fintype.card V : ℝ) := Nat.cast_lt.mpr hSlt
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    · have hJleV := Fintype.card_le_of_injective Subtype.val (α := J.verts) Subtype.val_injective
      have hSleJ : #S ≤ Fintype.card J.verts := Finset.card_le_univ S
      have hJeqV : Fintype.card J.verts = Fintype.card V := by omega
      have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by omega)
      have hJelt : J.coe.edgeSet.ncard < (⊤ : SimpleGraph V).edgeSet.ncard :=
        lt_of_le_of_ne (ncard_edgeSet_le_of_copy J.coeCopy) fun heq ↦
          hJ (subgraph_eq_top_of_verts_eq_univ_of_ncard_edgeSet_eq
            (verts_univ_of_card (by rw [Nat.card_eq_fintype_card, hJeqV])) heq)
      rw [hSu, ncard_edgeSet_induce_univ, Finset.card_univ, hJeqV]
      have htop_ch : 2 * ((⊤ : SimpleGraph V).edgeSet.ncard : ℝ) =
          (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
        rw [ncard_edgeSet_top, Nat.card_eq_fintype_card]; exact two_mul_choose_two_real _
      have hJelt_r : (J.coe.edgeSet.ncard : ℝ) < ((⊤ : SimpleGraph V).edgeSet.ncard : ℝ) :=
        Nat.cast_lt.mpr hJelt
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith

/-! ### 7. Concrete `[Nontrivial]` Witnesses -/

/-- Concrete witness $K_3$: `(completeGraph (Fin 3)).maximalTwoDensity = 2`. -/
theorem maximalTwoDensity_completeGraph_fin_three :
    (completeGraph (Fin 3)).maximalTwoDensity = 2 := by
  simpa [completeGraph] using (maximalTwoDensity_top (V := Fin 3) (by decide)).trans (by norm_num)

/-- Concrete witness $C_4$: `(cycleGraph 4).maximalTwoDensity = 3 / 2`. -/
theorem maximalTwoDensity_cycleGraph_four : (cycleGraph 4).maximalTwoDensity = 3 / 2 := by
  rw [maximalTwoDensity_cycleGraph (by decide)]; norm_num

/-- Concrete witness $K_4$: `(completeGraph (Fin 4)).maximalTwoDensity = 5 / 2`. -/
theorem maximalTwoDensity_completeGraph_fin_four :
    (completeGraph (Fin 4)).maximalTwoDensity = 5 / 2 := by
  simpa [completeGraph] using (maximalTwoDensity_top (V := Fin 4) (by decide)).trans (by norm_num)

/-- Concrete witness $P_3$: `(pathGraph 3).maximalTwoDensity = 1`. -/
theorem maximalTwoDensity_pathGraph_three : (pathGraph 3).maximalTwoDensity = 1 := by
  refine le_antisymm (maximalTwoDensity_le_one_iff_isAcyclic.mpr (isAcyclic_pathGraph 3)) ?_
  have hle := (pathGraph 3).self_twoDensity_le_maximalTwoDensity
    (by simp [Nat.card_eq_fintype_card])
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  have he : (pathGraph 3).edgeSet.ncard = 2 := by
    classical
    rw [ncard_edgeSet_eq_card_edgeFinset, show (pathGraph 3).edgeFinset = {s(0, 1), s(1, 2)} by
      ext e; induction e using Sym2.ind with | _ a b => fin_cases a <;> fin_cases b <;> decide]
    decide
  rw [he] at hle; norm_num at hle; exact hle

/-- Positive strict $2$-balanced witness on `Fin 3`: `completeGraph (Fin 3)` ($K_3$). -/
theorem isStrictlyTwoBalanced_completeGraph_fin_three :
    (completeGraph (Fin 3)).IsStrictlyTwoBalanced :=
  isStrictlyTwoBalanced_top (V := Fin 3) (by decide)

/-- Positive strict $2$-balanced witness on `Fin 4`: `cycleGraph 4` ($C_4$). -/
theorem isStrictlyTwoBalanced_cycleGraph_four : (cycleGraph 4).IsStrictlyTwoBalanced :=
  isStrictlyTwoBalanced_cycleGraph (by decide)

/-- Positive strict $2$-balanced witness on `Fin 4`: `completeGraph (Fin 4)` ($K_4$). -/
theorem isStrictlyTwoBalanced_completeGraph_fin_four :
    (completeGraph (Fin 4)).IsStrictlyTwoBalanced :=
  isStrictlyTwoBalanced_top (V := Fin 4) (by decide)

/-- Negative strict $2$-balanced witness on `Fin 4`: `pathGraph 4` ($P_4$) is not strictly
$2$-balanced since its induced $P_3$ subgraph already achieves $m_2(P_3) = 1 = m_2(P_4)$. -/
theorem not_isStrictlyTwoBalanced_pathGraph_four : ¬ (pathGraph 4).IsStrictlyTwoBalanced := by
  intro hbal
  let J : (pathGraph 4).Subgraph := (⊤ : (pathGraph 4).Subgraph).induce {x : Fin 4 | x.val < 3}
  have hJne : J ≠ ⊤ := fun heq ↦ by have : (3 : Fin 4) ∈ J.verts := by rw [heq]; trivial
                                    simp [J] at this
  have hlt := hbal J hJne
  have hle1 := maximalTwoDensity_le_one_iff_isAcyclic.mpr (isAcyclic_pathGraph 4)
  have hP3 : pathGraph 3 ⊑ J.coe :=
    ⟨⟨⟨fun i ↦ ⟨⟨i.val, by omega⟩, by change i.val < 3; omega⟩,
      fun {a b} hab ↦ by
        simp only [Subgraph.coe_adj, J, Subgraph.induce_adj, Subgraph.top_adj]
        refine ⟨by change a.val < 3; omega, by change b.val < 3; omega, ?_⟩
        fin_cases a <;> fin_cases b <;> simp_all [pathGraph_adj]⟩,
      fun _ _ h ↦ Fin.ext (congrArg (fun x : J.verts ↦ x.val.val) h)⟩⟩
  have hge1 : 1 ≤ J.coe.maximalTwoDensity := by
    rw [← maximalTwoDensity_pathGraph_three]; exact maximalTwoDensity_le_of_isContained hP3
  linarith

end SimpleGraph
