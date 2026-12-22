module

public import PaperLib.Combinatorics.IntervalEdgeColoring.Impropriety

import PaperLib.Combinatorics.SimpleGraph.IntervalEdgeColoring.BoundedDegreeFive
import Mathlib.Order.Interval.Set.OrdConnectedLinear

/-!
# Casselgren--Petrosyan's $\Delta \le 5$ Theorem for Interval Coloring Impropriety

Formalizes the Casselgren--Petrosyan (2021) theorem establishing $\mu_{\mathrm{int}}(G) \le 2$
for all finite simple graphs of maximum degree at most $5$, together with small-degree base cases,
sharpness counterexamples when $\Delta \le 5$ is dropped, and maximum-degree and existence
corollaries on canonical `SimpleGraph` carriers.

## Main results

- **Base-case and sharpness theorems**:
  - `SimpleGraph.intervalColoringImpropriety_completeGraph_fin_five`: exact value
    `(completeGraph (Fin 5)).intervalColoringImpropriety = 2` (regular of degree `4 ≤ 5`,
    Class `2`).
  - `SimpleGraph.not_intervalColoringImpropriety_le_two_of_drop_maxDegree_le_five`: explicit
    `58`-vertex bipartite graph with `5 < G.maxDegree` and `3 ≤ G.intervalColoringImpropriety`,
    proving that the bound `μ_int(G) ≤ 2` fails once `Δ(G) ≤ 5` is dropped.
- **Casselgren--Petrosyan theorem**:
  - `SimpleGraph.intervalColoringImpropriety_le_two_of_forall_ncard_neighborSet_le_five`:
    C. J. Casselgren and P. A. Petrosyan, *Improper interval edge colorings of graphs*,
    *Discrete Applied Mathematics* **305** (2021), 164--178, Theorem 1.
- **Degree and existence corollaries**:
  - `SimpleGraph.intervalColoringImpropriety_le_two_of_maxDegree_le_five`,
  - `SimpleGraph.intervalColoringImpropriety_le_two_of_forall_degree_le_five`,
  - `SimpleGraph.exists_isImproperIntervalColoring_two_of_maxDegree_le_five`.

## References

* C. J. Casselgren and P. A. Petrosyan, *Improper interval edge colorings of graphs*,
  Discrete Applied Mathematics 305 (2021), 164--178, Theorem 1.
* MacKenzie Carr, Eun-Kyung Cho, Nicholas Crawford, Vesna Iršič, Leilani Pai, et al., *On the
  interval coloring impropriety of graphs*, arXiv:2312.14881 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace SimpleGraph

/-! ### Base-Case and Sharpness Witnesses -/

section BaseCaseAndSharpness

private lemma card_filter_color_le_two_top_fin_five
    {C : (completeGraph (Fin 5)).EdgeLabeling (Fin 4)}
    (hC : (completeGraph (Fin 5)).IsProperEdgeColoring C) (c : Fin 4)
    [DecidablePred fun e : (completeGraph (Fin 5)).edgeSet ↦ C e = c] :
    (Finset.univ.filter fun e : (completeGraph (Fin 5)).edgeSet ↦ C e = c).card ≤ 2 := by
  let S : Finset (completeGraph (Fin 5)).edgeSet :=
    Finset.univ.filter fun e : (completeGraph (Fin 5)).edgeSet ↦ C e = c
  have hdisj : (S : Set (completeGraph (Fin 5)).edgeSet).PairwiseDisjoint
      (fun e ↦ e.val.toFinset) := by
    intro e₁ he₁ e₂ he₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have h₁ : C e₁ = c := (Finset.mem_filter.mp he₁).2
    have h₂ : C e₂ = c := (Finset.mem_filter.mp he₂).2
    have hadj : (completeGraph (Fin 5)).lineGraph.Adj e₁ e₂ :=
      lineGraph_adj_iff_exists.mpr ⟨hne, v, Sym2.mem_toFinset.mp hv₁, Sym2.mem_toFinset.mp hv₂⟩
    exact hC hadj (h₁.trans h₂.symm)
  have hcard2 : ∀ e ∈ S, e.val.toFinset.card = 2 := by
    intro e _
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with | _ a b =>
    have hne : a ≠ b := (completeGraph (Fin 5)).ne_of_adj hs
    rw [Sym2.toFinset_mk_eq, Finset.card_pair hne]
  have hbi : (S.biUnion fun e ↦ e.val.toFinset).card = 2 * S.card := by
    rw [Finset.card_biUnion (fun x hx y hy hxy ↦ hdisj hx hy hxy)]
    rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hle5 : (S.biUnion fun e ↦ e.val.toFinset).card ≤ 5 :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin 5)
  change S.card ≤ 2
  omega

/-- Exact base-case and sharpness witness at `Δ = 4 ≤ 5`: `completeGraph (Fin 5)` is `4`-regular
and Class `2`, so `(completeGraph (Fin 5)).intervalColoringImpropriety = 2`. -/
theorem intervalColoringImpropriety_completeGraph_fin_five :
    (completeGraph (Fin 5)).intervalColoringImpropriety = 2 := by
  have hreg : (completeGraph (Fin 5)).IsRegularOfDegree 4 := by
    simpa using (IsRegularOfDegree.top (V := Fin 5))
  refine hreg.intervalColoringImpropriety_eq_two (by decide) ?_
  have hmax4 : (completeGraph (Fin 5)).maxDegree = 4 := hreg.maxDegree_eq
  have hle5 : (completeGraph (Fin 5)).lineGraph.chromaticNumber ≤ 5 := by
    have h := chromaticNumber_lineGraph_le_maxDegree_add_one (completeGraph (Fin 5))
    rw [hmax4] at h
    exact h.trans (by norm_num)
  have hge4 : (4 : ℕ∞) ≤ (completeGraph (Fin 5)).lineGraph.chromaticNumber := by
    simpa [hmax4] using maxDegree_le_chromaticNumber_lineGraph (completeGraph (Fin 5))
  have hne4 : (completeGraph (Fin 5)).lineGraph.chromaticNumber ≠ 4 := by
    intro heq
    have hcol : (completeGraph (Fin 5)).lineGraph.Colorable 4 :=
      (chromaticNumber_le_iff_colorable (n := 4)).mp heq.le
    obtain ⟨C, hC⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.mp hcol
    classical
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := fun e : (completeGraph (Fin 5)).edgeSet ↦ C e)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    have h10 : Fintype.card (completeGraph (Fin 5)).edgeSet = 10 := by
      rw [← edgeFinset_card]
      decide
    have hsum10 :
        (∑ b : Fin 4,
          (Finset.univ.filter fun a : (completeGraph (Fin 5)).edgeSet ↦ C a = b).card) = 10 := by
      rw [← h10, ← Finset.card_univ, hpart]
      refine Finset.sum_congr rfl fun b _ ↦ congrArg Finset.card ?_
      ext e
      simp
    have hsum8 :
        (∑ b : Fin 4,
          (Finset.univ.filter fun a : (completeGraph (Fin 5)).edgeSet ↦ C a = b).card) ≤ 8 := by
      calc
        ∑ b : Fin 4,
            (Finset.univ.filter fun a : (completeGraph (Fin 5)).edgeSet ↦ C a = b).card
            ≤ ∑ _b : Fin 4, 2 :=
          Finset.sum_le_sum fun c _ ↦ card_filter_color_le_two_top_fin_five hC c
        _ = 8 := by decide
    omega
  have h5 : (completeGraph (Fin 5)).lineGraph.chromaticNumber = 5 := by
    refine le_antisymm hle5 ?_
    rw [show (5 : ℕ∞) = 4 + 1 by norm_num]
    exact (ENat.add_one_le_iff (by simp)).mpr (lt_of_le_of_ne hge4 hne4.symm)
  rw [h5, hmax4]
  rfl

private lemma edge_color_diff_le_degree_sub_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {C : G.EdgeLabeling ℕ}
    (hC : G.IsImproperIntervalColoring k C) {x y₁ y₂ : V}
    (h₁ : G.Adj x y₁) (h₂ : G.Adj x y₂) :
    (C.get x y₁ h₁ : ℤ) - (C.get x y₂ h₂ : ℤ) ≤ (G.degree x : ℤ) - 1 := by
  classical
  let m := C.minIncidentColor x
  let M := C.maxIncidentColor x
  have hne : (C.incidentColorSet x).Nonempty := ⟨C.get x y₁ h₁, C.mem_incidentColorSet_of_adj h₁⟩
  have hsub : C.incidentColorSet x ⊆
      ((G.neighborFinset x).attach.image
        fun u ↦ C.get x u.val ((G.mem_neighborFinset x u.val).mp u.property) : Finset ℕ) := by
    intro c hc
    obtain ⟨u, hu, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hc
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and,
      Subtype.exists, mem_neighborFinset]
    exact ⟨u, hu, rfl⟩
  have hfin : (C.incidentColorSet x).Finite := (Finset.finite_toSet _).subset hsub
  have hicc : C.incidentColorSet x = Set.Icc m M :=
    (hne.ordConnected_iff_of_bdd (OrderBot.bddBelow _) hfin.bddAbove).mp
      (hC.ordConnected_incidentColorSet x)
  have hncard_le : (C.incidentColorSet x).ncard ≤ G.degree x := by
    calc
      (C.incidentColorSet x).ncard
          ≤ (((G.neighborFinset x).attach.image fun u ↦
              C.get x u.val ((G.mem_neighborFinset x u.val).mp u.property) : Finset ℕ) :
              Set ℕ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ((G.neighborFinset x).attach.image
            fun u ↦ C.get x u.val ((G.mem_neighborFinset x u.val).mp u.property)).card :=
          Set.ncard_coe_finset _
      _ ≤ (G.neighborFinset x).attach.card := Finset.card_image_le
      _ = G.degree x := by rw [Finset.card_attach, G.card_neighborFinset_eq_degree]
  have hIcc_card : (C.incidentColorSet x).ncard = M + 1 - m := by
    rw [hicc, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  have hM1 : C.get x y₁ h₁ ≤ M := C.le_maxIncidentColor_of_adj h₁ hfin
  have hm2 : m ≤ C.get x y₂ h₂ := C.minIncidentColor_le_of_adj h₂
  omega

/-- Sharpness of the hypothesis `Δ(G) ≤ 5` in Casselgren--Petrosyan's theorem: an explicit
`58`-vertex bipartite graph `G` with `5 < G.maxDegree` satisfies
`3 ≤ G.intervalColoringImpropriety`. -/
theorem not_intervalColoringImpropriety_le_two_of_drop_maxDegree_le_five :
    let V := Bool ⊕ Fin 7 ⊕ (Fin 7 × Fin 7)
    let adj : V → V → Bool := fun a b ↦ match a, b with
      | .inl false, .inr (.inr _) => true
      | .inr (.inr _), .inl false => true
      | .inl true, .inr (.inl _) => true
      | .inr (.inl _), .inl true => true
      | .inr (.inl i), .inr (.inr p) => decide (i = p.1)
      | .inr (.inr p), .inr (.inl i) => decide (p.1 = i)
      | _, _ => false
    let G : SimpleGraph V :=
      { Adj := fun a b ↦ adj a b = true
        symm := ⟨fun a b h ↦ by
          rcases a with ⟨_ | _⟩ | i | p <;> rcases b with ⟨_ | _⟩ | j | q <;>
            simp_all [adj, eq_comm]⟩
        loopless := ⟨fun a h ↦ by rcases a with ⟨_ | _⟩ | i | p <;> simp [adj] at h⟩ }
    G.IsBipartite ∧ 5 < G.maxDegree ∧ 3 ≤ G.intervalColoringImpropriety := by
  classical
  intro V adj G
  have hbip : G.IsBipartite := by
    let f : V → Fin 2
      | .inl false => 0
      | .inr (.inl _) => 0
      | .inl true => 1
      | .inr (.inr _) => 1
    refine ⟨Coloring.mk f fun {a b} hadj ↦ ?_⟩
    rcases a with ⟨_ | _⟩ | i | p <;> rcases b with ⟨_ | _⟩ | j | q <;>
      simp_all [G, adj, f]
  have hdeg_u : G.degree (.inl false) = 49 := by
    have hnb : G.neighborFinset (.inl false) =
        Finset.univ.map ⟨fun p ↦ Sum.inr (Sum.inr p),
          Sum.inr_injective.comp Sum.inr_injective⟩ := by
      ext x
      rw [mem_neighborFinset, Finset.mem_map]
      rcases x with ⟨_ | _⟩ | i | p
      · simp [G, adj]
      · simp [G, adj]
      · refine ⟨fun h ↦ by simp [G, adj] at h, ?_⟩
        rintro ⟨q, _, hq⟩
        exact False.elim (Sum.inr_ne_inl (Sum.inr.inj hq))
      · exact ⟨fun _ ↦ ⟨p, Finset.mem_univ _, rfl⟩, fun _ ↦ rfl⟩
    rw [← G.card_neighborFinset_eq_degree, hnb, Finset.card_map, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
  have hmax_gt : 5 < G.maxDegree := by
    have hle := G.degree_le_maxDegree (.inl false)
    omega
  refine ⟨hbip, hmax_gt, ?_⟩
  rw [le_intervalColoringImpropriety_iff]
  rintro k hk ⟨C, hC⟩
  have hC2 : G.IsImproperIntervalColoring 2 C := hC.mono (by omega)
  have hdeg_v : ∀ p : Fin 7 × Fin 7, G.degree (.inr (.inr p)) = 2 := fun p ↦ by
    have hnb : G.neighborFinset (.inr (.inr p)) = {.inl false, .inr (.inl p.1)} := by
      ext x
      rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases x with ⟨_ | _⟩ | i | q
      · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ rfl⟩
      · refine ⟨fun h ↦ by simp [G, adj] at h, ?_⟩
        rintro (h | h) <;> cases h
      · refine ⟨fun h ↦ ?_, ?_⟩
        · have heq : p.1 = i := by simpa [G, adj] using h
          exact Or.inr (congrArg (fun j ↦ Sum.inr (Sum.inl j)) heq.symm)
        · rintro (h | h)
          · cases h
          · have heq := (Sum.inl.inj (Sum.inr.inj h)).symm
            simpa [G, adj] using heq
      · refine ⟨fun h ↦ by simp [G, adj] at h, ?_⟩
        rintro (h | h) <;> cases h
    rw [← G.card_neighborFinset_eq_degree, hnb, Finset.card_pair (by simp)]
  have hdeg_w : ∀ i : Fin 7, G.degree (.inr (.inl i)) = 8 := fun i ↦ by
    have hnb : G.neighborFinset (.inr (.inl i)) =
        insert (.inl true) (Finset.univ.map ⟨fun j : Fin 7 ↦ Sum.inr (.inr (i, j)),
          fun a b h ↦ (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2⟩) := by
      ext x
      rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_map]
      rcases x with ⟨_ | _⟩ | j | ⟨j, l⟩
      · refine ⟨fun h ↦ by simp [G, adj] at h, ?_⟩
        rintro (h | ⟨_, _, h⟩) <;> cases h
      · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ rfl⟩
      · refine ⟨fun h ↦ by simp [G, adj] at h, ?_⟩
        rintro (h | ⟨_, _, h⟩)
        · cases h
        · exact absurd (Sum.inr.inj h) Sum.inr_ne_inl
      · refine ⟨fun h ↦ ?_, ?_⟩
        · have heq : i = j := by simpa [G, adj] using h
          exact Or.inr ⟨l, Finset.mem_univ _, by subst heq; rfl⟩
        · rintro (h | ⟨l', _, h⟩)
          · cases h
          · have heq := (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).1
            simpa [G, adj] using heq
    rw [← G.card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem (by simp),
      Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hdeg_z : G.degree (.inl true) = 7 := by
    have hnb : G.neighborFinset (.inl true) =
        Finset.univ.map ⟨fun i ↦ Sum.inr (Sum.inl i),
          Sum.inr_injective.comp Sum.inl_injective⟩ := by
      ext x
      rw [mem_neighborFinset, Finset.mem_map]
      rcases x with ⟨_ | _⟩ | i | p
      · simp [G, adj]
      · simp [G, adj]
      · exact ⟨fun _ ↦ ⟨i, Finset.mem_univ _, rfl⟩, fun _ ↦ rfl⟩
      · refine ⟨fun h ↦ by simp [G, adj] at h, ?_⟩
        rintro ⟨i, _, h⟩
        exact absurd (Sum.inr.inj h) Sum.inl_ne_inr
    rw [← G.card_neighborFinset_eq_degree, hnb, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let u : V := .inl false
  have hu_not : ¬ G.IsIsolated u := fun h ↦ by
    have h0 := h (.inr (.inr (0, 0))) rfl
    exact h0
  have hS_sub : (C.incidentColorSet u).Finite := by
    have hsub : C.incidentColorSet u ⊆
        ((G.neighborFinset u).attach.image
          fun y ↦ C.get u y.val ((G.mem_neighborFinset u y.val).mp y.property) : Finset ℕ) := by
      intro c hc
      obtain ⟨y, hy, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hc
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and,
        Subtype.exists, mem_neighborFinset]
      exact ⟨y, hy, rfl⟩
    exact (Finset.finite_toSet _).subset hsub
  let colors : Finset ℕ := hS_sub.toFinset
  have hcard_colors_le : (C.incidentColorSet u).ncard ≥ 25 := by
    have hcover : (G.neighborFinset u : Set V) ⊆
        ⋃ c ∈ (colors : Set ℕ), C.incidentColorNeighbors u c := by
      intro y hy
      have hadj : G.Adj u y := (G.mem_neighborFinset u y).mp hy
      exact Set.mem_iUnion₂.mpr ⟨C.get u y hadj,
        hS_sub.mem_toFinset.mpr (C.mem_incidentColorSet_of_adj hadj),
        EdgeLabeling.mem_incidentColorNeighbors_iff.mpr ⟨hadj, rfl⟩⟩
    have hnc_u : (G.neighborFinset u : Set V).ncard = 49 := by
      rw [Set.ncard_coe_finset, G.card_neighborFinset_eq_degree, hdeg_u]
    have hbi_le : ∀ s : Finset ℕ,
        (⋃ c ∈ (s : Set ℕ), C.incidentColorNeighbors u c).ncard ≤
          ∑ c ∈ s, (C.incidentColorNeighbors u c).ncard := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert c s hcs ih =>
        rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert hcs]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
    have hsum_le : (G.neighborFinset u : Set V).ncard ≤
        ∑ c ∈ colors, (C.incidentColorNeighbors u c).ncard :=
      (Set.ncard_le_ncard hcover
        (colors.finite_toSet.biUnion fun c _ ↦ hC2.finite_incidentColorNeighbors u c)).trans
        (hbi_le colors)
    have hsum_2 : ∑ c ∈ colors, (C.incidentColorNeighbors u c).ncard ≤ 2 * colors.card := by
      calc
        ∑ c ∈ colors, (C.incidentColorNeighbors u c).ncard
            ≤ ∑ _c ∈ colors, 2 :=
          Finset.sum_le_sum fun c _ ↦ hC2.ncard_incidentColorNeighbors_le u c
        _ = 2 * colors.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hnc_u] at hsum_le
    rw [Set.ncard_eq_toFinset_card _ hS_sub]
    dsimp only [colors] at hsum_le hsum_2
    omega
  let cmin := C.minIncidentColor u
  let cmax := C.maxIncidentColor u
  have hcmin : cmin ∈ C.incidentColorSet u := C.minIncidentColor_mem_of_not_isIsolated hu_not
  have hcmax : cmax ∈ C.incidentColorSet u := C.maxIncidentColor_mem_of_not_isIsolated hu_not hS_sub
  obtain ⟨y₁, hy₁, hget₁⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hcmin
  obtain ⟨y₂, hy₂, hget₂⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hcmax
  have hicc : C.incidentColorSet u = Set.Icc cmin cmax :=
    (((C.incidentColorSet_nonempty_iff u).mpr hu_not).ordConnected_iff_of_bdd
      (OrderBot.bddBelow _) hS_sub.bddAbove).mp (hC2.ordConnected_incidentColorSet u)
  have hdiff24 : (cmax : ℤ) - (cmin : ℤ) ≥ 24 := by
    have hnc : (C.incidentColorSet u).ncard = cmax + 1 - cmin := by
      rw [hicc, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
    have hle : cmin ≤ cmax := C.minIncidentColor_le_maxIncidentColor hS_sub
    omega
  rcases y₁ with ⟨_ | _⟩ | i₁ | ⟨i₁, j₁⟩
  · simp [G, adj, u] at hy₁
  · simp [G, adj, u] at hy₁
  · simp [G, adj, u] at hy₁
  · rcases y₂ with ⟨_ | _⟩ | i₂ | ⟨i₂, j₂⟩
    · simp [G, adj, u] at hy₂
    · simp [G, adj, u] at hy₂
    · simp [G, adj, u] at hy₂
    · have hp1w : G.Adj (.inr (.inr (i₁, j₁))) (.inr (.inl i₁)) := by simp [G, adj]
      have hw1z : G.Adj (.inr (.inl i₁)) (.inl true) := rfl
      have hzw2 : G.Adj (.inl true) (.inr (.inl i₂)) := rfl
      have hw2p2 : G.Adj (.inr (.inl i₂)) (.inr (.inr (i₂, j₂))) := by simp [G, adj]
      have hd1 := edge_color_diff_le_degree_sub_one hC2 hp1w hy₁.symm
      have hd2 := edge_color_diff_le_degree_sub_one hC2 hw1z hp1w.symm
      have hd3 := edge_color_diff_le_degree_sub_one hC2 hzw2 hw1z.symm
      have hd4 := edge_color_diff_le_degree_sub_one hC2 hw2p2 hzw2.symm
      have hd5 := edge_color_diff_le_degree_sub_one hC2 hy₂.symm hw2p2.symm
      rw [hdeg_v] at hd1 hd5
      rw [hdeg_w] at hd2 hd4
      rw [hdeg_z] at hd3
      have hcomm1 :
          C.get (.inr (.inr (i₁, j₁))) u hy₁.symm = C.get u (.inr (.inr (i₁, j₁))) hy₁ := by
        rw [EdgeLabeling.get_comm]
      have hcomm2 : C.get (.inr (.inl i₁)) (.inr (.inr (i₁, j₁))) hp1w.symm =
          C.get (.inr (.inr (i₁, j₁))) (.inr (.inl i₁)) hp1w := by
        rw [EdgeLabeling.get_comm]
      have hcomm3 : C.get (.inl true) (.inr (.inl i₁)) hw1z.symm =
          C.get (.inr (.inl i₁)) (.inl true) hw1z := by
        rw [EdgeLabeling.get_comm]
      have hcomm4 : C.get (.inr (.inl i₂)) (.inl true) hzw2.symm =
          C.get (.inl true) (.inr (.inl i₂)) hzw2 := by
        rw [EdgeLabeling.get_comm]
      have hcomm5 : C.get (.inr (.inr (i₂, j₂))) (.inr (.inl i₂)) hw2p2.symm =
          C.get (.inr (.inl i₂)) (.inr (.inr (i₂, j₂))) hw2p2 := by
        rw [EdgeLabeling.get_comm]
      have hcomm6 :
          C.get u (.inr (.inr (i₂, j₂))) hy₂ = C.get (.inr (.inr (i₂, j₂))) u hy₂.symm := by
        rw [EdgeLabeling.get_comm]
      omega

end BaseCaseAndSharpness

/-! ### Casselgren--Petrosyan $\Delta \le 5$ Theorem and Corollaries -/

section BoundedDegreeFiveMain

universe u

/-- **Casselgren--Petrosyan Bounded-Degree Impropriety Theorem** (C. J. Casselgren and
P. A. Petrosyan, "Improper interval edge colorings of graphs", *Discrete Appl. Math.*
(*Discrete Applied Mathematics*, Elsevier), vol. 305 (2021), pp. 164-178): every finite simple
graph in which every vertex has at most `5` neighbors satisfies
`G.intervalColoringImpropriety ≤ 2`. -/
theorem intervalColoringImpropriety_le_two_of_forall_ncard_neighborSet_le_five
    {V : Type u} [Finite V] {G : SimpleGraph V}
    (hΔ : ∀ v : V, (G.neighborSet v).ncard ≤ 5) :
    G.intervalColoringImpropriety ≤ 2 := by
  obtain ⟨C, hC⟩ :=
    PaperLib.SimpleGraph.exists_isImproperIntervalColoring_two_of_forall_ncard_neighborSet_le_five
      hΔ
  exact intervalColoringImpropriety_le hC

/-- Every finite simple graph with `G.maxDegree ≤ 5` has interval coloring impropriety at most `2`
(Casselgren--Petrosyan 2021, *Discrete Appl. Math.* 305, pp. 164--178). -/
theorem intervalColoringImpropriety_le_two_of_maxDegree_le_five
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : G.maxDegree ≤ 5) :
    G.intervalColoringImpropriety ≤ 2 := by
  refine intervalColoringImpropriety_le_two_of_forall_ncard_neighborSet_le_five fun v ↦ ?_
  have hdeg : (G.neighborSet v).ncard = G.degree v := by
    calc
      (G.neighborSet v).ncard
          = ((G.neighborFinset v : Set V)).ncard := congrArg Set.ncard (G.coe_neighborFinset v).symm
      _ = (G.neighborFinset v).card := Set.ncard_coe_finset _
      _ = G.degree v := G.card_neighborFinset_eq_degree v
  exact hdeg ▸ (G.degree_le_maxDegree v).trans hΔ

/-- Every finite simple graph in which every vertex has degree at most `5` has interval coloring
impropriety at most `2` (Casselgren--Petrosyan 2021, *Discrete Appl. Math.* 305, pp. 164--178). -/
theorem intervalColoringImpropriety_le_two_of_forall_degree_le_five
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : ∀ v : V, G.degree v ≤ 5) :
    G.intervalColoringImpropriety ≤ 2 :=
  intervalColoringImpropriety_le_two_of_maxDegree_le_five
    (G.maxDegree_le_of_forall_degree_le 5 hΔ)

/-- Every finite simple graph with `G.maxDegree ≤ 5` admits a `2`-improper interval edge coloring.
-/
theorem exists_isImproperIntervalColoring_two_of_maxDegree_le_five
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : G.maxDegree ≤ 5) :
    ∃ C : G.EdgeLabeling ℕ, G.IsImproperIntervalColoring 2 C :=
  (G.intervalColoringImpropriety_le_iff 2).mp
    (intervalColoringImpropriety_le_two_of_maxDegree_le_five hΔ)

end BoundedDegreeFiveMain

end SimpleGraph
