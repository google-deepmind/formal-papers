module

public import PaperLib.Combinatorics.Caterpillar.Parameterized
public import PaperLib.Combinatorics.ExtremalGraphTheory.WeakSaturation.Defs

/-!
# Weak Saturation of Graphs with Leaves and End-Stars

This module develops the structural upper-bound and exact-value machinery for weak saturation of
graphs with leaves and end-stars:

1. **Clique-completion lemma and monotonicity in `n`**: whenever a finite pattern `F` has a leaf,
   any finite host graph containing a clique of size `Nat.card W - 1` is weakly `F`-saturated
   (`PaperLib.SimpleGraph.IsWeaklySaturated.of_exists_isClique_of_exists_isLeaf`). Consequently,
   adding isolated vertices preserves weak `F`-saturation
   (`PaperLib.SimpleGraph.IsWeaklySaturated.sum_bot_of_exists_isLeaf`), the finite-order sequence
   `n ↦ wsatAt n F` is non-increasing for `Nat.card W - 1 ≤ n`
   (`PaperLib.SimpleGraph.wsatAt_antitone_of_exists_isLeaf`), and it eventually stabilizes at
   `wsat F` (`PaperLib.SimpleGraph.eventually_wsatAt_eq_wsat_of_exists_isLeaf`), yielding clean
   tree specializations.
2. **End-stars and minimum end-degree**: an end-star (`PaperLib.SimpleGraph.IsEndStar`) centered at
   `c` consists of `c` together with a nonempty set of leaf neighbors leaving exactly one remaining
   neighbor of `c`; `PaperLib.SimpleGraph.minEndDegree` ($\delta_e(F)$) is the minimum degree of an
   end-star center (`PaperLib.SimpleGraph.IsEndStarCenter`).
3. **End-star upper bound**: every finite graph `F` admitting an end-star satisfies
   $\mathrm{wsat}(F) \le (|E(F)| - 1) + \binom{\delta_e(F) - 1}{2}$
   (`PaperLib.SimpleGraph.wsat_le_minEndDegree`), specializing for trees to
   $\mathrm{wsat}(T) \le (|V(T)| - 2) + \binom{\delta_e(T) - 1}{2}$
   (`PaperLib.SimpleGraph.IsTree.wsat_le_minEndDegree`) and proving goodness whenever
   $\delta_e(T) = 2$ (`PaperLib.SimpleGraph.IsTree.isGoodTree_of_minEndDegree_eq_two`).
4. **Exact weak saturation numbers of paths and stars**: $\mathrm{wsat}(n, P_m) = m - 2$ for
   $2 \le m \le n$ (`PaperLib.SimpleGraph.wsatAt_pathGraph`), so every path $P_m$ ($m \ge 2$) is a
   good tree (`PaperLib.SimpleGraph.isGoodTree_pathGraph`); and
   $\mathrm{wsat}(n, K_{1, k}) = \binom{k}{2}$ for $k \ge 1$ and $n \ge k$
   (`PaperLib.SimpleGraph.wsatAt_starGraph`), characterizing good stars as precisely $K_{1, 1}$ and
   $K_{1, 2}$ (`PaperLib.SimpleGraph.isGoodTree_starGraph_iff`).

## Main definitions

- `PaperLib.SimpleGraph.IsEndStar`: predicate for an end-star subset of `F` centered at `c`.
- `PaperLib.SimpleGraph.IsEndStarCenter`: predicate for a vertex `c` supporting an end-star in `F`.
- `PaperLib.SimpleGraph.minEndDegree`: minimum end-degree $\delta_e(F)$ over all end-star centers.

## Main results

- **Clique completion & monotonicity**:
  `PaperLib.SimpleGraph.IsWeaklySaturated.of_exists_isClique_of_exists_isLeaf`,
  `PaperLib.SimpleGraph.IsWeaklySaturated.sum_bot_of_exists_isLeaf`,
  `PaperLib.SimpleGraph.wsatAt_antitone_of_exists_isLeaf`,
  `PaperLib.SimpleGraph.eventually_wsatAt_eq_wsat_of_exists_isLeaf`,
  `PaperLib.SimpleGraph.IsTree.exists_isLeaf_of_nontrivial`,
  `PaperLib.SimpleGraph.IsTree.eventually_wsatAt_eq_wsat`,
  `PaperLib.SimpleGraph.IsTree.ncard_edgeSet_sub_one_le_wsat`,
  `PaperLib.SimpleGraph.IsTree.isGoodTree_iff_wsat_le`
- **End-stars & minimum end-degree**:
  `PaperLib.SimpleGraph.isEndStar_def`, `PaperLib.SimpleGraph.isEndStar_iff`,
  `PaperLib.SimpleGraph.Iso.isEndStar_iff`, `PaperLib.SimpleGraph.isEndStarCenter_def`,
  `PaperLib.SimpleGraph.isEndStarCenter_iff`, `PaperLib.SimpleGraph.Iso.isEndStarCenter_iff`,
  `PaperLib.SimpleGraph.isEndStarCenter_iff_finite`,
  `PaperLib.SimpleGraph.IsEndStarCenter.exists_isLeaf`,
  `PaperLib.SimpleGraph.IsTree.exists_isEndStarCenter`,
  `PaperLib.SimpleGraph.minEndDegree_def`, `PaperLib.SimpleGraph.Iso.minEndDegree_eq`,
  `PaperLib.SimpleGraph.minEndDegree_le_of_isEndStarCenter`,
  `PaperLib.SimpleGraph.exists_isEndStarCenter_degree_eq`,
  `PaperLib.SimpleGraph.two_le_minEndDegree_of_exists_isEndStarCenter`
- **End-star upper bound**:
  `PaperLib.SimpleGraph.wsatAt_le_minEndDegree`, `PaperLib.SimpleGraph.wsat_le_minEndDegree`,
  `PaperLib.SimpleGraph.IsTree.wsat_le_minEndDegree`,
  `PaperLib.SimpleGraph.IsTree.isGoodTree_of_minEndDegree_eq_two`
- **Paths, stars, and concrete witnesses**:
  `PaperLib.SimpleGraph.isWeaklySaturated_pathGraph_self`,
  `PaperLib.SimpleGraph.wsatAt_pathGraph`, `PaperLib.SimpleGraph.wsat_pathGraph`,
  `PaperLib.SimpleGraph.isGoodTree_pathGraph`, `PaperLib.SimpleGraph.wsatAt_starGraph`,
  `PaperLib.SimpleGraph.wsat_starGraph`, `PaperLib.SimpleGraph.not_isGoodTree_starGraph`,
  `PaperLib.SimpleGraph.isGoodTree_starGraph_three`,
  `PaperLib.SimpleGraph.isGoodTree_starGraph_iff`,
  `PaperLib.SimpleGraph.isEndStarCenter_pathGraph_four`,
  `PaperLib.SimpleGraph.minEndDegree_pathGraph_four`,
  `PaperLib.SimpleGraph.isEndStarCenter_caterpillarGraph_two_two`,
  `PaperLib.SimpleGraph.minEndDegree_caterpillarGraph_two_two`,
  `PaperLib.SimpleGraph.not_isEndStarCenter_pathGraph_two`,
  `PaperLib.SimpleGraph.not_isEndStarCenter_pathGraph_five_two`

## References

- Béla Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, Springer, New York, 1998,
  DOI: `10.1007/978-1-4612-0619-4`.
- Reinhard Diestel, *Graph Theory*, Graduate Texts in Mathematics, Springer, Berlin, 2017,
  DOI: `10.1007/978-3-662-53622-3`.
- Gil Kalai, *Hyperconnectivity of graphs*, Graphs and Combinatorics (1985),
  DOI: `10.1007/bf02582930`.
- József Balogh, Béla Bollobás, and Robert Morris, *Graph bootstrap percolation*, Random
  Structures & Algorithms (2012), DOI: `10.1002/rsa.20458`.
- Oleg Pikhurko, *Weakly Saturated Hypergraphs and Exterior Algebra*, Combinatorics, Probability
  and Computing (2001), DOI: `10.1017/s0963548301004746`.
* Wenchong Chen, Xiao-Chuan Liu, Xu Yang, *A Note on Weak Saturation Number of Trees*,
  arXiv:2502.15626 (2025) (source licensed under CC0 1.0).

## Tags

weak saturation, end-star, minimum end-degree, good tree, path graph, star graph
-/

public section

open Filter Finset Function _root_.SimpleGraph

namespace PaperLib.SimpleGraph

section Helpers

private theorem edge_swap_eq {V : Type*} (u v : V) :
    edge u v = edge v u := by
  ext a b; simp [edge_adj, or_comm, and_comm]

private theorem exists_copy_edge_symm {W V : Type*} {F : SimpleGraph W} {G : SimpleGraph V}
    {u v : V}
    (h : ∃ f : F.Copy (G ⊔ edge u v),
      ∃ x y : W, F.Adj x y ∧ f x = u ∧ f y = v) :
    ∃ f : F.Copy (G ⊔ edge v u),
      ∃ x y : W, F.Adj x y ∧ f x = v ∧ f y = u := by
  obtain ⟨f, x, y, hxy, hx, hy⟩ := h
  have hedge : G ⊔ edge u v = G ⊔ edge v u := by rw [edge_swap_eq]
  exact ⟨(Copy.ofLE _ _ hedge.le).comp f, y, x, hxy.symm, hy, hx⟩

private theorem nonempty_embedding_of_ncard_le {α β : Type*} [Finite α] [Finite β]
    {s : Set α} {t : Set β} (h : s.ncard ≤ t.ncard) : Nonempty (s ↪ t) := by
  have : Fintype s := Fintype.ofFinite s
  have : Fintype t := Fintype.ofFinite t
  refine Function.Embedding.nonempty_of_card_le ?_
  simpa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using h

private theorem ncard_edgeSet_sum {A B : Type*} [Finite A] [Finite B]
    (G₁ : SimpleGraph A) (G₂ : SimpleGraph B) :
    (G₁ ⊕g G₂).edgeSet.ncard = G₁.edgeSet.ncard + G₂.edgeSet.ncard := by
  simp only [← Nat.card_coe_set_eq]
  rw [Nat.card_congr (edgeSetSumEquiv (G := G₁) (H := G₂)), Nat.card_sum]

private theorem ncard_edgeSet_top_eq {A : Type*} [Finite A] :
    (⊤ : SimpleGraph A).edgeSet.ncard = (Nat.card A).choose 2 := by
  classical
  have : Fintype A := Fintype.ofFinite A
  rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two,
    Nat.card_eq_fintype_card]

private theorem two_le_card_of_adj {W : Type*} [Finite W] {F : SimpleGraph W} {x y : W}
    (hxy : F.Adj x y) : 2 ≤ Nat.card W := by
  have hsub : ({x, y} : Set W).ncard ≤ (Set.univ : Set W).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _)
  rw [Set.ncard_univ, Set.ncard_pair (F.ne_of_adj hxy)] at hsub
  exact hsub

private theorem ne_bot_of_exists_isLeaf {W : Type*} {F : SimpleGraph W}
    (hleaf : ∃ x : W, F.IsLeaf x) : F ≠ ⊥ := by
  obtain ⟨x, y, hxy, _⟩ := hleaf
  intro hbot; rw [hbot] at hxy; exact hxy

private theorem ncard_compl_pair {W : Type*} [Finite W] {x y : W} (hne : x ≠ y) :
    (({x, y} : Set W)ᶜ).ncard = Nat.card W - 2 := by
  rw [Set.ncard_compl, Set.ncard_pair hne]

private noncomputable def sumInlIsoInduce {V V' : Type*} (G : SimpleGraph V) :
    ((G ⊕g (⊥ : SimpleGraph V')).induce (Set.range (Sum.inl : V → V ⊕ V'))) ≃g G :=
  { toFun := fun ⟨_, hx⟩ ↦ hx.choose
    invFun := fun v ↦ ⟨.inl v, v, rfl⟩
    left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext hx.choose_spec
    right_inv := fun v ↦
      Sum.inl.inj (Exists.choose_spec (p := fun a ↦ (Sum.inl a : V ⊕ V') = .inl v) ⟨v, rfl⟩)
    map_rel_iff' := by
      rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
      have ha : Exists.choose (p := fun u ↦ (Sum.inl u : V ⊕ V') = .inl a) ⟨a, rfl⟩ = a :=
        Sum.inl.inj (Exists.choose_spec (p := fun u ↦ (Sum.inl u : V ⊕ V') = .inl a) ⟨a, rfl⟩)
      have hb : Exists.choose (p := fun u ↦ (Sum.inl u : V ⊕ V') = .inl b) ⟨b, rfl⟩ = b :=
        Sum.inl.inj (Exists.choose_spec (p := fun u ↦ (Sum.inl u : V ⊕ V') = .inl b) ⟨b, rfl⟩)
      simp only [Equiv.coe_fn_mk, ha, hb, induce_adj, sum_adj_inl] }

private theorem exists_copy_of_leaf_embed {W V : Type*} [Finite W] [Finite V] {F : SimpleGraph W}
    {H : SimpleGraph V} {x y : W} {u v : V} {T : Set V}
    (hxy : F.Adj x y) (huniq : ∀ w, F.Adj x w → w = y)
    (huv : u ≠ v) (huT : u ∉ T) (hvT : v ∉ T) (hT : H.IsClique T)
    (hv_adj : ∀ z ∈ T, H.Adj v z) (hcard : Nat.card W - 2 ≤ T.ncard) :
    ∃ f : F.Copy (H ⊔ edge u v), ∃ x' y' : W, F.Adj x' y' ∧ f x' = u ∧ f y' = v := by
  classical
  have hxy_ne : x ≠ y := F.ne_of_adj hxy
  obtain ⟨g⟩ := nonempty_embedding_of_ncard_le (s := ({x, y} : Set W)ᶜ) (t := T)
    (by rw [ncard_compl_pair hxy_ne]; exact hcard)
  let f : W → V := fun w ↦
    if hwx : w = x then u else if hwy : w = y then v else
      (g ⟨w, by rintro (rfl | rfl) <;> [exact hwx rfl; exact hwy rfl]⟩ : V)
  have hfx : f x = u := by simp [f]
  have hfy : f y = v := by simp [f, hxy_ne.symm]
  have hf_mem : ∀ w : W, w ≠ x → w ≠ y → f w ∈ T := fun w hwx hwy ↦ by
    simp only [f, hwx, hwy, ↓reduceDIte]; exact (g _).property
  have hf_inj : Injective f := fun a b hab ↦ by
    by_cases hax : a = x
    · by_cases hbx : b = x; · exact hax.trans hbx.symm
      rw [hax, hfx] at hab
      by_cases hby : b = y
      · rw [hby, hfy] at hab; exact absurd hab huv
      · exact absurd (hab ▸ hf_mem b hbx hby) huT
    · by_cases hay : a = y
      · by_cases hbx : b = x
        · rw [hay, hfy, hbx, hfx] at hab; exact absurd hab.symm huv
        by_cases hby : b = y; · exact hay.trans hby.symm
        rw [hay, hfy] at hab; exact absurd (hab ▸ hf_mem b hbx hby) hvT
      · by_cases hbx : b = x
        · rw [hbx, hfx] at hab; exact absurd (hab.symm ▸ hf_mem a hax hay) huT
        by_cases hby : b = y
        · rw [hby, hfy] at hab; exact absurd (hab.symm ▸ hf_mem a hax hay) hvT
        simp only [f, hax, hay, hbx, hby, ↓reduceDIte] at hab
        exact congrArg Subtype.val (g.injective (Subtype.ext hab))
  refine exists_copy_sup_edge_of_forall_adj_ne hf_inj hxy hfx hfy fun a b hab hne ↦ ?_
  have hax : a ≠ x := by rintro rfl; exact hne (by rw [huniq b hab])
  have hbx : b ≠ x := by rintro rfl; exact hne (by rw [huniq a hab.symm, Sym2.eq_swap])
  by_cases hay : a = y
  · have hby : b ≠ y := fun h ↦ F.ne_of_adj hab (hay.trans h.symm)
    rw [hay, hfy]; exact hv_adj (f b) (hf_mem b hbx hby)
  · by_cases hby : b = y
    · rw [hby, hfy]; exact (hv_adj (f a) (hf_mem a hax hay)).symm
    · exact hT (hf_mem a hax hay) (hf_mem b hbx hby) (hf_inj.ne (F.ne_of_adj hab))

end Helpers

/-! ### 1. Clique-Completion Lemma and Monotonicity in `n` -/

section CliqueCompletion

variable {W V V' : Type*}

/-- **Clique-completion lemma**: if a finite pattern graph `F` on `W` has a leaf, then every finite
host graph `G` containing a clique of size at least `Nat.card W - 1` is weakly `F`-saturated. -/
theorem IsWeaklySaturated.of_exists_isClique_of_exists_isLeaf [Finite W] [Finite V]
    {F : SimpleGraph W} {G : SimpleGraph V}
    (hleaf : ∃ x : W, F.IsLeaf x)
    (hclique : ∃ S : Set V, Nat.card W - 1 ≤ S.ncard ∧ G.IsClique S) :
    IsWeaklySaturated F G := by
  classical
  obtain ⟨x, y, hxy, huniq⟩ := hleaf
  have hW2 : 2 ≤ Nat.card W := two_le_card_of_adj hxy
  obtain ⟨S, hScard, hSclique⟩ := hclique
  let G₁ : SimpleGraph V := G ⊔ fromRel (fun u v ↦ u ∈ S ∧ v ∉ S)
  have hG₁_wsat : IsWeaklySaturated F G₁ := by
    refine IsWeaklySaturated.of_forall_not_adj fun u v huv hnG₁ ↦ ?_
    have huS : u ∉ S := fun hu ↦
      if hv : v ∈ S then hnG₁ (.inl (hSclique hu hv huv))
      else hnG₁ (.inr ⟨huv, .inl ⟨hu, hv⟩⟩)
    have hvS : v ∉ S := fun hv ↦ hnG₁ (.inr ⟨huv, .inr ⟨hv, huS⟩⟩)
    exact exists_copy_of_leaf_embed (T := S) hxy huniq huv huS hvS (hSclique.mono le_sup_left)
      (fun z hz ↦ .inr ⟨fun h ↦ hvS (h ▸ hz), .inr ⟨hz, hvS⟩⟩) (by omega)
  refine IsWeaklySaturated.of_le_of_forall_adj le_sup_left (fun u v hnG hG₁ ↦ ?_) hG₁_wsat
  have hdir : ∀ {a b : V}, a ∈ S → b ∉ S →
      ∃ f : F.Copy (G ⊔ edge a b), ∃ x' y' : W, F.Adj x' y' ∧ f x' = a ∧ f y' = b := by
    intro a b haS hbS
    refine exists_copy_edge_symm (exists_copy_of_leaf_embed (T := S \ {a}) hxy huniq
      (fun h ↦ hbS (h ▸ haS)) (fun h ↦ hbS h.1) (fun h ↦ h.2 rfl)
      (hSclique.subset Set.sdiff_subset) (fun z hz ↦ hSclique haS hz.1 (Ne.symm hz.2)) ?_)
    rw [Set.ncard_sdiff_singleton_of_mem haS]; omega
  rcases hG₁ with hG | ⟨_, ⟨huS, hvS⟩ | ⟨hvS, huS⟩⟩
  · exact absurd hG hnG
  · exact hdir huS hvS
  · exact exists_copy_edge_symm (hdir hvS huS)

/-- Adding isolated vertices preserves weak `F`-saturation whenever `F` has a leaf and the host
graph has at least `Nat.card W - 1` vertices. -/
theorem IsWeaklySaturated.sum_bot_of_exists_isLeaf [Finite W] [Finite V] [Finite V']
    {F : SimpleGraph W} {G : SimpleGraph V}
    (hleaf : ∃ x : W, F.IsLeaf x) (hcard : Nat.card W - 1 ≤ Nat.card V)
    (hG : IsWeaklySaturated F G) :
    IsWeaklySaturated F (G ⊕g (⊥ : SimpleGraph V')) := by
  refine IsWeaklySaturated.of_induce (S := Set.range (Sum.inl : V → V ⊕ V'))
    ((Iso.isWeaklySaturated_iff_right (sumInlIsoInduce (V' := V') G)).mpr hG) ?_
  refine IsWeaklySaturated.of_exists_isClique_of_exists_isLeaf hleaf
    ⟨Set.range (Sum.inl : V → V ⊕ V'), ?_, ?_⟩
  · rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ]
    exact hcard
  · intro a ha b hb hab
    refine .inr ((fromEdgeSet_adj ..).mpr ⟨fun z hz ↦ ?_, hab⟩)
    rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption

/-- Monotonicity of `wsatAt n F` in the host order `n`: if `F` is a finite pattern graph with a
leaf, then `wsatAt n F ≤ wsatAt m F` for all `Nat.card W - 1 ≤ m ≤ n`. -/
theorem wsatAt_antitone_of_exists_isLeaf [Finite W] {F : SimpleGraph W}
    (hleaf : ∃ x : W, F.IsLeaf x) {m n : ℕ} (hm : Nat.card W - 1 ≤ m) (hmn : m ≤ n) :
    wsatAt n F ≤ wsatAt m F := by
  obtain ⟨G, hG, hGcard⟩ := exists_isWeaklySaturated_ncard_eq m F
  have hsum : IsWeaklySaturated F (G ⊕g (⊥ : SimpleGraph (Fin (n - m)))) :=
    hG.sum_bot_of_exists_isLeaf hleaf (by simpa [Nat.card_fin] using hm)
  have hcard : Nat.card (Fin m ⊕ Fin (n - m)) = n := by
    rw [Nat.card_sum, Nat.card_fin, Nat.card_fin]; omega
  have hle := wsatAt_le_of_isWeaklySaturated_of_card_eq hcard hsum
  rw [ncard_edgeSet_sum, edgeSet_bot, Set.ncard_empty, add_zero, hGcard] at hle
  exact hle

/-- If a finite pattern graph `F` has a leaf, then `wsatAt n F` eventually stabilizes at `wsat F`.
-/
theorem eventually_wsatAt_eq_wsat_of_exists_isLeaf [Finite W] {F : SimpleGraph W}
    (hleaf : ∃ x : W, F.IsLeaf x) :
    ∀ᶠ n in Filter.atTop, wsatAt n F = wsat F :=
  eventually_wsatAt_eq_wsat_of_antitone
    ⟨Nat.card W - 1, fun _ _ hm hmn ↦ wsatAt_antitone_of_exists_isLeaf hleaf hm hmn⟩

/-- Every finite nontrivial tree has a leaf vertex. -/
theorem IsTree.exists_isLeaf_of_nontrivial [Finite W] [Nontrivial W] {T : SimpleGraph W}
    (hT : T.IsTree) : ∃ x : W, T.IsLeaf x := by
  classical
  have : Fintype W := Fintype.ofFinite W
  obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
  exact ⟨v, isLeaf_iff_degree_eq_one.mpr hv⟩

/-- For every finite nontrivial tree `T`, `wsatAt n T` eventually stabilizes at `wsat T`. -/
theorem IsTree.eventually_wsatAt_eq_wsat [Finite W] [Nontrivial W] {T : SimpleGraph W}
    (hT : T.IsTree) : ∀ᶠ n in Filter.atTop, wsatAt n T = wsat T :=
  eventually_wsatAt_eq_wsat_of_exists_isLeaf (IsTree.exists_isLeaf_of_nontrivial hT)

/-- Deletion lower bound for finite nontrivial trees: `T.edgeSet.ncard - 1 ≤ wsat T`. -/
theorem IsTree.ncard_edgeSet_sub_one_le_wsat [Finite W] [Nontrivial W] {T : SimpleGraph W}
    (hT : T.IsTree) : T.edgeSet.ncard - 1 ≤ wsat T :=
  sub_one_le_wsat (ne_bot_of_exists_isLeaf (IsTree.exists_isLeaf_of_nontrivial hT))
    ⟨wsat T, IsTree.eventually_wsatAt_eq_wsat hT⟩

/-- A finite nontrivial tree `T` is a good tree if and only if `wsat T ≤ T.edgeSet.ncard - 1`. -/
theorem IsTree.isGoodTree_iff_wsat_le [Finite W] [Nontrivial W] {T : SimpleGraph W}
    (hT : T.IsTree) : IsGoodTree T ↔ wsat T ≤ T.edgeSet.ncard - 1 :=
  PaperLib.SimpleGraph.isGoodTree_iff_wsat_le hT ⟨wsat T, IsTree.eventually_wsatAt_eq_wsat hT⟩

end CliqueCompletion

/-! ### 2. End-Stars and Minimum End-Degree -/

section EndStars

variable {W W' : Type*}

/-- A subset `S` is an **end-star** of `F` centered at `c` if `c ∈ S`, `S \ {c}` is a nonempty
subset of leaf neighbors of `c`, and `c` has exactly one neighbor outside `S \ {c}`. -/
def IsEndStar (F : SimpleGraph W) (c : W) (S : Set W) : Prop :=
  c ∈ S ∧ 1 ≤ (S \ {c}).ncard ∧ (S \ {c}) ⊆ F.leafNeighbors c ∧
    (F.neighborSet c).ncard = (S \ {c}).ncard + 1

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsEndStar`. -/
lemma isEndStar_def (F : SimpleGraph W) (c : W) (S : Set W) :
    IsEndStar F c S = (c ∈ S ∧ 1 ≤ (S \ {c}).ncard ∧ (S \ {c}) ⊆ F.leafNeighbors c ∧
      (F.neighborSet c).ncard = (S \ {c}).ncard + 1) := by rfl

@[grind =] lemma isEndStar_iff {F : SimpleGraph W} {c : W} {S : Set W} :
    IsEndStar F c S ↔ c ∈ S ∧ 1 ≤ (S \ {c}).ncard ∧ (S \ {c}) ⊆ F.leafNeighbors c ∧
      (F.neighborSet c).ncard = (S \ {c}).ncard + 1 := .rfl

private theorem iso_image_neighborSet {F : SimpleGraph W} {F' : SimpleGraph W'}
    (e : F ≃g F') (c : W) : e '' F.neighborSet c = F'.neighborSet (e c) := by
  ext w
  refine ⟨?_, fun hw ↦ ⟨e.symm w, by simpa using e.symm.map_adj_iff.mpr hw, e.apply_symm_apply w⟩⟩
  rintro ⟨u, hu, rfl⟩
  exact e.map_adj_iff.mpr hu

/-- Graph isomorphisms preserve end-stars. -/
theorem Iso.isEndStar_iff {F : SimpleGraph W} {F' : SimpleGraph W'} (e : F ≃g F')
    (c : W) (S : Set W) : IsEndStar F c S ↔ IsEndStar F' (e c) (e '' S) := by
  have hdiff : e '' S \ {e c} = e '' (S \ {c}) := by
    rw [Set.image_sdiff e.injective, Set.image_singleton]
  have hnc_diff : (e '' S \ {e c}).ncard = (S \ {c}).ncard := by
    rw [hdiff, Set.ncard_image_of_injective _ e.injective]
  have hnc_nbr : (F'.neighborSet (e c)).ncard = (F.neighborSet c).ncard := by
    rw [← iso_image_neighborSet e c, Set.ncard_image_of_injective _ e.injective]
  have hsub : e '' S \ {e c} ⊆ F'.leafNeighbors (e c) ↔ S \ {c} ⊆ F.leafNeighbors c := by
    rw [hdiff, ← e.image_leafNeighbors c, Set.image_subset_image_iff e.injective]
  have hmem : e c ∈ e '' S ↔ c ∈ S := e.injective.mem_set_image
  rw [isEndStar_def, isEndStar_def, hmem, hnc_diff, hnc_nbr, hsub]

/-- A vertex `c` is an **end-star center** of `F` if `F` contains an end-star centered at `c`. -/
def IsEndStarCenter (F : SimpleGraph W) (c : W) : Prop := ∃ S : Set W, IsEndStar F c S

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsEndStarCenter`. -/
lemma isEndStarCenter_def (F : SimpleGraph W) (c : W) :
    IsEndStarCenter F c = ∃ S : Set W, IsEndStar F c S := by rfl

@[grind =] lemma isEndStarCenter_iff {F : SimpleGraph W} {c : W} :
    IsEndStarCenter F c ↔ ∃ S : Set W, IsEndStar F c S := .rfl

/-- Graph isomorphisms preserve end-star centers. -/
theorem Iso.isEndStarCenter_iff {F : SimpleGraph W} {F' : SimpleGraph W'} (e : F ≃g F') (c : W) :
    IsEndStarCenter F c ↔ IsEndStarCenter F' (e c) := by
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨e '' S, (Iso.isEndStar_iff e c S).mp hS⟩, fun ⟨S', hS'⟩ ↦ ?_⟩
  refine ⟨e.symm '' S', ?_⟩
  simpa using (Iso.isEndStar_iff e.symm (e c) S').mp hS'

/-- Finite characterization of end-star centers: `c` is an end-star center in a finite graph `F`
if and only if `c` has degree at least `2` and at most one non-leaf neighbor. -/
theorem isEndStarCenter_iff_finite [Finite W] {F : SimpleGraph W} {c : W} :
    IsEndStarCenter F c ↔
      2 ≤ (F.neighborSet c).ncard ∧ (F.neighborSet c \ F.leafNeighbors c).ncard ≤ 1 := by
  have hleaf_sub : F.leafNeighbors c ⊆ F.neighborSet c := fun _ h ↦ h.1
  have hpart : (F.neighborSet c \ F.leafNeighbors c).ncard + (F.leafNeighbors c).ncard =
      (F.neighborSet c).ncard :=
    Set.ncard_sdiff_add_ncard_of_subset hleaf_sub (Set.toFinite _)
  constructor
  · rintro ⟨S, _, hge1, hsub, hdeg⟩
    have hle_leaf : (S \ {c}).ncard ≤ (F.leafNeighbors c).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  · rintro ⟨hdeg2, hnonleaf⟩
    have hle_leaf : (F.neighborSet c).ncard - 1 ≤
        (Set.toFinite (F.leafNeighbors c)).toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      omega
    obtain ⟨L, hLsub, hLcard⟩ :=
      Finset.exists_subset_card_eq (s := (Set.toFinite (F.leafNeighbors c)).toFinset) hle_leaf
    have hcL : c ∉ (L : Set W) := fun hc ↦
      F.loopless.irrefl c (hleaf_sub ((Set.Finite.mem_toFinset _).mp (hLsub hc)))
    have hsdiff : insert c (L : Set W) \ {c} = (L : Set W) := by
      ext w; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2, fun hw ↦ ⟨Or.inr hw, fun h ↦ hcL (h ▸ hw)⟩⟩
    refine ⟨insert c (L : Set W), Set.mem_insert c _, ?_, ?_, ?_⟩
    · rw [hsdiff, Set.ncard_coe_finset, hLcard]; omega
    · rw [hsdiff]; intro w hw; exact (Set.Finite.mem_toFinset _).mp (hLsub hw)
    · rw [hsdiff, Set.ncard_coe_finset, hLcard]; omega

/-- Every graph containing an end-star center has at least one leaf. -/
theorem IsEndStarCenter.exists_isLeaf {F : SimpleGraph W} {c : W} (hc : IsEndStarCenter F c) :
    ∃ x : W, F.IsLeaf x := by
  obtain ⟨S, _, hge1, hsub, _⟩ := hc
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (S \ {c}).ncard ≠ 0)
  exact ⟨x, (hsub hx).2⟩

/-- Every finite tree with at least `3` vertices contains an end-star center. -/
theorem IsTree.exists_isEndStarCenter [Finite W] {T : SimpleGraph W} (hT : T.IsTree)
    (hcard : 3 ≤ Nat.card W) : ∃ c : W, IsEndStarCenter T c := by
  classical
  have hnt : Nontrivial W := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have : Fintype W := Fintype.ofFinite W
  obtain ⟨v₀, hv₀⟩ := hT.connected.exists_isNonLeaf hcard
  have hpos : 0 < {u : W | T.IsNonLeaf u}.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨v₀, hv₀⟩
  by_cases h1 : {u : W | T.IsNonLeaf u}.ncard = 1
  · obtain ⟨c, hc, _, hleaves, _⟩ := hT.eq_starGraph_of_ncard_isNonLeaf_eq_one h1
    refine ⟨c, isEndStarCenter_iff_finite.mpr ⟨?_, ?_⟩⟩
    · rw [ncard_neighborSet]
      exact isNonLeaf_iff_two_le_degree.mp hc
    · have hempty : T.neighborSet c \ T.leafNeighbors c = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro w ⟨hcw, hnl⟩
        have hwl : w ∈ T.leafSet := by
          by_contra hnot
          obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp h1
          have hcu : c = u := Set.mem_singleton_iff.mp (hu ▸ hc)
          have hwu : w = u := Set.mem_singleton_iff.mp
            (hu ▸ ((isNonLeaf_iff_not_isLeaf hT.connected).mpr hnot))
          exact T.ne_of_adj hcw (hcu.trans hwu.symm)
        exact hnl (hleaves ▸ hwl)
      rw [hempty, Set.ncard_empty]; exact Nat.zero_le 1
  · obtain ⟨v, u, hpair⟩ := hT.exists_isEndStemPair (by omega)
    refine ⟨v, isEndStarCenter_iff_finite.mpr ⟨?_, ?_⟩⟩
    · rw [ncard_neighborSet]
      exact isNonLeaf_iff_two_le_degree.mp hpair.2.1
    · have hsub : T.neighborSet v \ T.leafNeighbors v ⊆ {u} := fun w ⟨hvw, hwnl⟩ ↦
        Set.mem_singleton_iff.mpr (hpair.2.2.2 w hvw
          ((isNonLeaf_iff_not_isLeaf hT.connected).mpr fun hl ↦ hwnl ⟨hvw, hl⟩))
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton u)).trans_eq (Set.ncard_singleton u)

/-- The **minimum end-degree** $\delta_e(F)$: the minimum degree `(F.neighborSet c).ncard` over all
end-star centers `c` of `F` (defaulting to `0` when `F` has no end-star). -/
noncomputable def minEndDegree (F : SimpleGraph W) : ℕ :=
  sInf {d : ℕ | ∃ c : W, IsEndStarCenter F c ∧ (F.neighborSet c).ncard = d}

/-- Definitional unfolding of `PaperLib.SimpleGraph.minEndDegree`. -/
lemma minEndDegree_def (F : SimpleGraph W) :
    minEndDegree F = sInf {d : ℕ | ∃ c : W, IsEndStarCenter F c ∧ (F.neighborSet c).ncard = d} :=
  by rfl

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.minEndDegree`. -/
theorem Iso.minEndDegree_eq {F : SimpleGraph W} {F' : SimpleGraph W'} (e : F ≃g F') :
    minEndDegree F = minEndDegree F' := by
  have hset : {d : ℕ | ∃ c : W, IsEndStarCenter F c ∧ (F.neighborSet c).ncard = d} =
      {d : ℕ | ∃ c' : W', IsEndStarCenter F' c' ∧ (F'.neighborSet c').ncard = d} := by
    ext d
    refine ⟨fun ⟨c, hc, h⟩ ↦ ⟨e c, (Iso.isEndStarCenter_iff e c).mp hc, ?_⟩,
      fun ⟨c', hc', h⟩ ↦ ⟨e.symm c', (Iso.isEndStarCenter_iff e.symm c').mp hc', ?_⟩⟩
    · rw [← iso_image_neighborSet e c, Set.ncard_image_of_injective _ e.injective, h]
    · rw [← iso_image_neighborSet e.symm c', Set.ncard_image_of_injective _ e.symm.injective, h]
  rw [minEndDegree_def, minEndDegree_def, hset]

/-- Every end-star center upper-bounds `minEndDegree F` by its degree. -/
theorem minEndDegree_le_of_isEndStarCenter {F : SimpleGraph W} {c : W} (hc : IsEndStarCenter F c) :
    minEndDegree F ≤ (F.neighborSet c).ncard :=
  Nat.sInf_le ⟨c, hc, rfl⟩

/-- Whenever `F` admits an end-star center, `minEndDegree F` is attained by some end-star center.
-/
theorem exists_isEndStarCenter_degree_eq {F : SimpleGraph W}
    (hcenter : ∃ c : W, IsEndStarCenter F c) :
    ∃ c : W, IsEndStarCenter F c ∧ (F.neighborSet c).ncard = minEndDegree F := by
  obtain ⟨c₀, hc₀⟩ := hcenter
  exact Nat.sInf_mem (s := {d : ℕ | ∃ c : W, IsEndStarCenter F c ∧ (F.neighborSet c).ncard = d})
    ⟨(F.neighborSet c₀).ncard, c₀, hc₀, rfl⟩

/-- Whenever `F` admits an end-star center, `2 ≤ minEndDegree F`. -/
theorem two_le_minEndDegree_of_exists_isEndStarCenter {F : SimpleGraph W}
    (hcenter : ∃ c : W, IsEndStarCenter F c) : 2 ≤ minEndDegree F := by
  obtain ⟨c, ⟨S, _, hge1, _, hdeg⟩, heq⟩ := exists_isEndStarCenter_degree_eq hcenter
  omega

end EndStars

/-! ### 3. End-Star Upper Bound -/

section EndStarUpperBound

variable {W : Type*}

private theorem copy_of_endStar_adj_v2 [Finite W] {V : Type*} [Finite V]
    {F : SimpleGraph W} {H : SimpleGraph (W ⊕ V)} {c v₂ : W} {L : Set W}
    (hF : ∀ ⦃a b : W⦄, F.Adj a b → H.Adj (.inl a) (.inl b))
    (hLsub : L ⊆ F.leafNeighbors c)
    (hv₂_adj : F.Adj c v₂) (hv₂_notL : v₂ ∉ L) (hnbr : F.neighborSet c = insert v₂ L)
    {z : W ⊕ V} {T : Set (W ⊕ V)}
    (hz_notR : z ∉ Sum.inl '' ((insert c L : Set W)ᶜ))
    (hT_notR : Disjoint T (Sum.inl '' ((insert c L : Set W)ᶜ)))
    (hz_notT : z ∉ T) (hT_adj : ∀ y ∈ T, H.Adj z y) (hcard : L.ncard ≤ T.ncard) :
    ∃ f : F.Copy (H ⊔ edge z (.inl v₂)), ∃ x y : W, F.Adj x y ∧ f x = z ∧ f y = .inl v₂ := by
  classical
  obtain ⟨g⟩ := nonempty_embedding_of_ncard_le hcard
  have hc_notL : c ∉ L := fun hcL ↦ F.loopless.irrefl c (hLsub hcL).1
  let f : W → W ⊕ V := fun w ↦
    if w = c then z else if hw : w ∈ L then (g ⟨w, hw⟩ : W ⊕ V) else .inl w
  have hf_R : ∀ w : W, w ≠ c → w ∉ L → f w ∈ Sum.inl '' ((insert c L : Set W)ᶜ) :=
    fun w hwc hwL ↦ by simp only [f, hwc, hwL, ↓reduceDIte, ↓reduceIte]; exact
      ⟨w, fun h ↦ h.elim hwc hwL, rfl⟩
  have hf_L : ∀ w ∈ L, f w ∈ T := fun w hw ↦ by
    have hwc : w ≠ c := fun h ↦ hc_notL (h ▸ hw)
    simp only [f, hwc, hw, ↓reduceDIte, ↓reduceIte]; exact (g ⟨w, hw⟩).property
  have hf_inj : Injective f := fun a b hab ↦ by
    by_cases hac : a = c
    · by_cases hbc : b = c; · exact hac.trans hbc.symm
      by_cases hbL : b ∈ L
      · simp only [f, hac, ↓reduceIte] at hab; exact absurd (hab ▸ hf_L b hbL) hz_notT
      · simp only [f, hac, ↓reduceIte] at hab; exact absurd (hab ▸ hf_R b hbc hbL) hz_notR
    · by_cases hbc : b = c
      · by_cases haL : a ∈ L
        · simp only [f, hbc, ↓reduceIte] at hab; exact absurd (hab.symm ▸ hf_L a haL) hz_notT
        · simp only [f, hbc, ↓reduceIte] at hab; exact absurd (hab.symm ▸ hf_R a hac haL) hz_notR
      by_cases haL : a ∈ L <;> by_cases hbL : b ∈ L
      · simp only [f, hac, haL, hbc, hbL, ↓reduceDIte, ↓reduceIte] at hab
        exact congrArg Subtype.val (g.injective (Subtype.ext hab))
      · exact absurd (hab ▸ hf_R b hbc hbL) (Set.disjoint_left.mp hT_notR (hf_L a haL))
      · exact absurd (hab.symm ▸ hf_R a hac haL) (Set.disjoint_left.mp hT_notR (hf_L b hbL))
      · simp only [f, hac, haL, hbc, hbL, ↓reduceDIte, ↓reduceIte] at hab; exact Sum.inl.inj hab
  refine exists_copy_sup_edge_of_forall_adj_ne hf_inj hv₂_adj (by simp [f])
    (by simp [f, (F.ne_of_adj hv₂_adj).symm, hv₂_notL]) fun a b hab hne ↦ ?_
  by_cases haL : a ∈ L
  · have hbc : b = c := (hLsub haL).2.eq_of_adj hab (hLsub haL).1.symm
    subst hbc; simpa [f] using (hT_adj (f a) (hf_L a haL)).symm
  · by_cases hbL : b ∈ L
    · have hac : a = c := (hLsub hbL).2.eq_of_adj hab.symm (hLsub hbL).1.symm
      subst hac; simpa [f] using hT_adj (f b) (hf_L b hbL)
    · by_cases hac : a = c
      · subst hac
        have hbv₂ : b = v₂ := (hnbr ▸ hab : b ∈ insert v₂ L).resolve_right hbL
        exact absurd (by rw [hbv₂]) hne
      · by_cases hbc : b = c
        · subst hbc
          have hav₂ : a = v₂ := (hnbr ▸ hab.symm : a ∈ insert v₂ L).resolve_right haL
          exact absurd (by rw [hav₂, Sym2.eq_swap]) hne
        · simpa [f, hac, haL, hbc, hbL] using hF hab

private theorem copy_of_endStar_adj_leaf [Finite W] {V : Type*} [Finite V]
    {F : SimpleGraph W} {H : SimpleGraph (W ⊕ V)} {c v₂ l₀ : W} {L : Set W}
    (hF : ∀ ⦃a b : W⦄, F.Adj a b → H.Adj (.inl a) (.inl b))
    (hLsub : L ⊆ F.leafNeighbors c) (hl₀ : l₀ ∈ L)
    (hv₂_adj : F.Adj c v₂) (hv₂_notL : v₂ ∉ L) (hnbr : F.neighborSet c = insert v₂ L)
    {z y₀ : W ⊕ V} {T : Set (W ⊕ V)}
    (hzy₀ : z ≠ y₀) (hz_v₂ : H.Adj z (.inl v₂))
    (hz_notR : z ∉ Sum.inl '' ((insert c L : Set W)ᶜ))
    (hy₀_notR : y₀ ∉ Sum.inl '' ((insert c L : Set W)ᶜ))
    (hT_notR : Disjoint T (Sum.inl '' ((insert c L : Set W)ᶜ)))
    (hz_notT : z ∉ T) (hy₀_notT : y₀ ∉ T)
    (hT_adj : ∀ y ∈ T, H.Adj z y) (hcard : L.ncard - 1 ≤ T.ncard) :
    ∃ f : F.Copy (H ⊔ edge z y₀), ∃ x y : W, F.Adj x y ∧ f x = z ∧ f y = y₀ := by
  classical
  obtain ⟨g⟩ := nonempty_embedding_of_ncard_le (s := L \ {l₀}) (t := T)
    (by rwa [Set.ncard_sdiff_singleton_of_mem hl₀])
  have hc_notL : c ∉ L := fun hcL ↦ F.loopless.irrefl c (hLsub hcL).1
  have hl₀_ne_c : l₀ ≠ c := fun h ↦ hc_notL (h ▸ hl₀)
  let f : W → W ⊕ V := fun w ↦
    if w = c then z else if w = l₀ then y₀ else
      if hw : w ∈ L \ {l₀} then (g ⟨w, hw⟩ : W ⊕ V) else .inl w
  have hf_R : ∀ w : W, w ≠ c → w ∉ L → f w ∈ Sum.inl '' ((insert c L : Set W)ᶜ) :=
    fun w hwc hwL ↦ by
      have hwl₀ : w ≠ l₀ := fun h ↦ hwL (h ▸ hl₀)
      have hw' : w ∉ L \ {l₀} := fun h ↦ hwL h.1
      simp only [f, hwc, hwl₀, hw', ↓reduceDIte, ↓reduceIte]
      exact ⟨w, fun h ↦ h.elim hwc hwL, rfl⟩
  have hf_Ls : ∀ w ∈ L \ {l₀}, f w ∈ T := fun w hw ↦ by
    have hwc : w ≠ c := fun h ↦ hc_notL (h ▸ hw.1)
    have hwl₀ : w ≠ l₀ := hw.2
    simp only [f, hwc, hwl₀, hw, ↓reduceDIte, ↓reduceIte]; exact (g ⟨w, hw⟩).property
  have hf_c : f c = z := by simp [f]
  have hf_l₀ : f l₀ = y₀ := by simp [f, hl₀_ne_c]
  have hdisj_case : ∀ {a b : W}, f a = f b → a ≠ c → a ≠ l₀ →
      (a ∈ L \ {l₀} → b ≠ c → b ≠ l₀ → b ∉ L \ {l₀} → False) ∧
      (a ∉ L \ {l₀} → b ≠ c → b ≠ l₀ → b ∈ L \ {l₀} → False) := fun {a b} hab hac hal₀ ↦
    ⟨fun haL hbc hbl₀ hbL ↦
      Set.disjoint_left.mp hT_notR (hf_Ls a haL) (hab ▸ hf_R b hbc fun h ↦ hbL ⟨h, hbl₀⟩),
     fun haL _ _ hbL ↦
      Set.disjoint_left.mp hT_notR (hf_Ls b hbL) (hab.symm ▸ hf_R a hac fun h ↦ haL ⟨h, hal₀⟩)⟩
  have hf_inj : Injective f := fun a b hab ↦ by
    by_cases hac : a = c
    · by_cases hbc : b = c; · exact hac.trans hbc.symm
      rw [hac, hf_c] at hab
      by_cases hbl₀ : b = l₀
      · rw [hbl₀, hf_l₀] at hab; exact absurd hab hzy₀
      by_cases hbL : b ∈ L \ {l₀}
      · exact absurd (hab ▸ hf_Ls b hbL) hz_notT
      · exact absurd (hab ▸ hf_R b hbc fun h ↦ hbL ⟨h, hbl₀⟩) hz_notR
    · by_cases hal₀ : a = l₀
      · by_cases hbc : b = c
        · rw [hal₀, hf_l₀, hbc, hf_c] at hab; exact absurd hab.symm hzy₀
        by_cases hbl₀ : b = l₀; · exact hal₀.trans hbl₀.symm
        rw [hal₀, hf_l₀] at hab
        by_cases hbL : b ∈ L \ {l₀}
        · exact absurd (hab ▸ hf_Ls b hbL) hy₀_notT
        · exact absurd (hab ▸ hf_R b hbc fun h ↦ hbL ⟨h, hbl₀⟩) hy₀_notR
      · by_cases hbc : b = c
        · rw [hbc, hf_c] at hab
          by_cases haL : a ∈ L \ {l₀}
          · exact absurd (hab.symm ▸ hf_Ls a haL) hz_notT
          · exact absurd (hab.symm ▸ hf_R a hac fun h ↦ haL ⟨h, hal₀⟩) hz_notR
        by_cases hbl₀ : b = l₀
        · rw [hbl₀, hf_l₀] at hab
          by_cases haL : a ∈ L \ {l₀}
          · exact absurd (hab.symm ▸ hf_Ls a haL) hy₀_notT
          · exact absurd (hab.symm ▸ hf_R a hac fun h ↦ haL ⟨h, hal₀⟩) hy₀_notR
        by_cases haL : a ∈ L \ {l₀} <;> by_cases hbL : b ∈ L \ {l₀}
        · simp only [f, hac, hal₀, haL, hbc, hbl₀, hbL, ↓reduceDIte, ↓reduceIte] at hab
          exact congrArg Subtype.val (g.injective (Subtype.ext hab))
        · exact ((hdisj_case hab hac hal₀).1 haL hbc hbl₀ hbL).elim
        · exact ((hdisj_case hab hac hal₀).2 haL hbc hbl₀ hbL).elim
        · simp only [f, hac, hal₀, haL, hbc, hbl₀, hbL, ↓reduceDIte, ↓reduceIte] at hab
          exact Sum.inl.inj hab
  refine exists_copy_sup_edge_of_forall_adj_ne hf_inj (hLsub hl₀).1 hf_c hf_l₀
    fun a b hab hne ↦ ?_
  have hv₂_f : f v₂ = .inl v₂ := by
    have h1 : v₂ ≠ c := (F.ne_of_adj hv₂_adj).symm
    have h2 : v₂ ≠ l₀ := fun h ↦ hv₂_notL (h ▸ hl₀)
    simp only [f, h1, h2, ↓reduceIte]
    rw [dite_eq_right (fun h ↦ (hv₂_notL h.1).elim)]
  by_cases haL : a ∈ L
  · have hbc : b = c := (hLsub haL).2.eq_of_adj hab (hLsub haL).1.symm
    subst hbc
    have hal₀ : a ≠ l₀ := fun h ↦ hne (by rw [h, Sym2.eq_swap])
    simpa [f] using (hT_adj (f a) (hf_Ls a ⟨haL, hal₀⟩)).symm
  · by_cases hbL : b ∈ L
    · have hac : a = c := (hLsub hbL).2.eq_of_adj hab.symm (hLsub hbL).1.symm
      subst hac
      have hbl₀ : b ≠ l₀ := fun h ↦ hne (by rw [h])
      simpa [f] using hT_adj (f b) (hf_Ls b ⟨hbL, hbl₀⟩)
    · by_cases hac : a = c
      · subst hac
        have hbv₂ : b = v₂ := (hnbr ▸ hab : b ∈ insert v₂ L).resolve_right hbL
        rw [hbv₂, hv₂_f, hf_c]; exact hz_v₂
      · by_cases hbc : b = c
        · subst hbc
          have hav₂ : a = v₂ := (hnbr ▸ hab.symm : a ∈ insert v₂ L).resolve_right haL
          rw [hav₂, hv₂_f, hf_c]; exact hz_v₂.symm
        · have hfa : f a = .inl a := by
            have h1 : a ≠ l₀ := fun h ↦ haL (h ▸ hl₀)
            simp only [f, hac, h1, ↓reduceIte]
            rw [dite_eq_right (fun h ↦ (haL h.1).elim)]
          have hfb : f b = .inl b := by
            have h1 : b ≠ l₀ := fun h ↦ hbL (h ▸ hl₀)
            simp only [f, hbc, h1, ↓reduceIte]
            rw [dite_eq_right (fun h ↦ (hbL h.1).elim)]
          rw [hfa, hfb]; exact hF hab

/-- Finite-order end-star upper bound: if `F` is a finite graph with an end-star, then for every
`n ≥ 2 * Nat.card W - 1`, `wsatAt n F ≤ (F.edgeSet.ncard - 1) + (minEndDegree F - 1).choose 2`. -/
theorem wsatAt_le_minEndDegree [Finite W] {F : SimpleGraph W}
    (hcenter : ∃ c : W, IsEndStarCenter F c) {n : ℕ} (hn : 2 * Nat.card W - 1 ≤ n) :
    wsatAt n F ≤ (F.edgeSet.ncard - 1) + (minEndDegree F - 1).choose 2 := by
  classical
  obtain ⟨c, ⟨S, _, hge1, hLsub, hdeg⟩, hmin⟩ := exists_isEndStarCenter_degree_eq hcenter
  let L : Set W := S \ {c}
  let s : ℕ := L.ncard
  have hs_eq : minEndDegree F - 1 = s := by
    have h1 : minEndDegree F = s + 1 := hmin.symm.trans hdeg
    omega
  have hL_nbr : L ⊆ F.neighborSet c := fun _ h ↦ (hLsub h).1
  have hrem_card : (F.neighborSet c \ L).ncard = 1 := by
    have hsum := Set.ncard_sdiff_add_ncard_of_subset hL_nbr (Set.toFinite _); omega
  obtain ⟨v₂, hv₂_eq⟩ := Set.ncard_eq_one.mp hrem_card
  have hv₂_mem : v₂ ∈ F.neighborSet c \ L := hv₂_eq ▸ rfl
  have hv₂_adj : F.Adj c v₂ := hv₂_mem.1
  have hv₂_notL : v₂ ∉ L := hv₂_mem.2
  have hnbr : F.neighborSet c = insert v₂ L := by
    ext w
    by_cases hwL : w ∈ L
    · simp [hwL, hL_nbr hwL]
    · exact ⟨fun hw ↦ Or.inl (Set.mem_singleton_iff.mp (hv₂_eq ▸ ⟨hw, hwL⟩)),
        fun hw ↦ (hw.resolve_right hwL) ▸ hv₂_adj⟩
  obtain ⟨l₀, hl₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : L.ncard ≠ 0)
  have hc_notL : c ∉ L := fun h ↦ F.loopless.irrefl c (hLsub h).1
  have hc_not_ins : c ∉ insert v₂ L := by
    rintro (rfl | hcL)
    · exact F.loopless.irrefl c hv₂_adj
    · exact hc_notL hcL
  have hs_le : s + 2 ≤ Nat.card W := by
    have hsub : (insert c (insert v₂ L) : Set W).ncard ≤ (Set.univ : Set W).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _)
    rw [Set.ncard_univ, Set.ncard_insert_of_notMem hc_not_ins,
      Set.ncard_insert_of_notMem hv₂_notL] at hsub
    exact hsub
  let p : ℕ := Nat.card W - 1 - s
  let V := W ⊕ (Fin s ⊕ Fin p)
  let a : Fin s → V := fun u ↦ .inr (.inl u)
  let b : Fin p → V := fun q ↦ .inr (.inr q)
  have ha_inj : Injective a := fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)
  have hnc_a_sdiff : ∀ u : Fin s, (a '' {u' : Fin s | u' ≠ u}).ncard = s - 1 := fun u ↦ by
    rw [Set.ncard_image_of_injective _ ha_inj]
    have hset : ({u' : Fin s | u' ≠ u} : Set (Fin s)) = Set.univ \ {u} := by ext u'; simp
    rw [hset, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ u), Set.ncard_univ, Nat.card_fin]
  have hnc_range_a : (Set.range a).ncard = s := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ ha_inj, Set.ncard_univ, Nat.card_fin]
  let G₀ : SimpleGraph V :=
    (F.deleteEdges {s(c, l₀)}) ⊕g ((⊤ : SimpleGraph (Fin s)) ⊕g (⊥ : SimpleGraph (Fin p)))
  let G₁ : SimpleGraph V := F ⊕g ((⊤ : SimpleGraph (Fin s)) ⊕g (⊥ : SimpleGraph (Fin p)))
  let G₂ : SimpleGraph V := G₁ ⊔ fromRel (fun x y ↦ x = .inl c ∧ ∃ u : Fin s, y = a u)
  let G₃ : SimpleGraph V := G₂ ⊔ fromRel (fun x y ↦ x = .inl v₂ ∧ ∃ u : Fin s, y = a u)
  let G₄ : SimpleGraph V := G₃ ⊔ fromRel (fun x y ↦ (∃ u : Fin s, x = a u) ∧ ∃ q : Fin p, y = b q)
  let G₅ : SimpleGraph V := G₄ ⊔ fromRel (fun x y ↦ x = .inl v₂ ∧ ∃ q : Fin p, y = b q)
  let G₆ : SimpleGraph V :=
    G₅ ⊔ fromRel (fun x y ↦ (∃ q₁ : Fin p, x = b q₁) ∧ ∃ q₂ : Fin p, y = b q₂)
  have hF_G₁ : ∀ ⦃x y : W⦄, F.Adj x y → G₁.Adj (.inl x) (.inl y) := fun _ _ h ↦ h
  have h12 : G₁ ≤ G₂ := le_sup_left
  have h23 : G₂ ≤ G₃ := le_sup_left
  have h34 : G₃ ≤ G₄ := le_sup_left
  have h45 : G₄ ≤ G₅ := le_sup_left
  have h56 : G₅ ≤ G₆ := le_sup_left
  have hG₆_wsat : IsWeaklySaturated F G₆ := by
    refine IsWeaklySaturated.of_exists_isClique_of_exists_isLeaf ⟨l₀, (hLsub hl₀).2⟩
      ⟨Set.range (Sum.inr : Fin s ⊕ Fin p → V), ?_, ?_⟩
    · rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ,
        Nat.card_sum, Nat.card_fin, Nat.card_fin]; omega
    · rintro _ ⟨u₁ | q₁, rfl⟩ _ ⟨u₂ | q₂, rfl⟩ hne
      · have hu : u₁ ≠ u₂ := fun h ↦ hne (by rw [h])
        exact h56 (h45 (h34 (h23 (h12 (by simp [G₁, hu])))))
      · exact h56 (h45 (.inr ⟨hne, .inl ⟨⟨u₁, rfl⟩, ⟨q₂, rfl⟩⟩⟩))
      · exact h56 (h45 (.inr ⟨hne, .inr ⟨⟨u₂, rfl⟩, ⟨q₁, rfl⟩⟩⟩))
      · exact .inr ⟨hne, .inl ⟨⟨q₁, rfl⟩, ⟨q₂, rfl⟩⟩⟩
  have hG₅_wsat : IsWeaklySaturated F G₅ := by
    refine IsWeaklySaturated.of_le_of_forall_adj h56 (fun x y hnG₅ hG₆ ↦ ?_) hG₆_wsat
    rcases hG₆ with h5 | ⟨hxy, hrel⟩
    · exact absurd h5 hnG₅
    · obtain ⟨⟨q₁, rfl⟩, ⟨q₂, rfl⟩⟩ : (∃ q₁, x = b q₁) ∧ (∃ q₂, y = b q₂) :=
        hrel.elim id fun ⟨h2, h1⟩ ↦ ⟨h1, h2⟩
      exact copy_of_endStar_adj_leaf (fun _ _ h ↦ h45 (h34 (h23 (h12 (hF_G₁ h)))))
        hLsub hl₀ hv₂_adj hv₂_notL hnbr (T := Set.range a) hxy
        (.inr ⟨by simp [b], .inr ⟨rfl, ⟨q₁, rfl⟩⟩⟩)
        (by rintro ⟨_, _, h⟩; exact Sum.inl_ne_inr h)
        (by rintro ⟨_, _, h⟩; exact Sum.inl_ne_inr h)
        (Set.disjoint_left.mpr fun _ ⟨_, hu⟩ ⟨_, _, hw⟩ ↦ Sum.inl_ne_inr (hw.trans hu.symm))
        (by rintro ⟨u, hu⟩; exact Sum.inl_ne_inr (Sum.inr.inj hu))
        (by rintro ⟨u, hu⟩; exact Sum.inl_ne_inr (Sum.inr.inj hu))
        (fun _ ⟨u, hu⟩ ↦ hu ▸ h45 (.inr ⟨by intro h; exact Sum.inr_ne_inl (Sum.inr.inj h),
          .inr ⟨⟨u, rfl⟩, ⟨q₁, rfl⟩⟩⟩))
        (by rw [hnc_range_a]; exact Nat.sub_le s 1)
  have hG₄_wsat : IsWeaklySaturated F G₄ := by
    refine IsWeaklySaturated.of_le_of_forall_adj h45 (fun x y hnG₄ hG₅ ↦ ?_) hG₅_wsat
    have hdir : ∀ q : Fin p, ∃ f : F.Copy (G₄ ⊔ edge (b q) (.inl v₂)),
        ∃ x' y' : W, F.Adj x' y' ∧ f x' = b q ∧ f y' = .inl v₂ := fun q ↦
      copy_of_endStar_adj_v2 (fun _ _ h ↦ h34 (h23 (h12 (hF_G₁ h))))
        hLsub hv₂_adj hv₂_notL hnbr (z := b q) (T := Set.range a)
        (by rintro ⟨_, _, h⟩; exact Sum.inl_ne_inr h)
        (Set.disjoint_left.mpr fun _ ⟨_, hu⟩ ⟨_, _, hw⟩ ↦ Sum.inl_ne_inr (hw.trans hu.symm))
        (by rintro ⟨u, hu⟩; exact Sum.inl_ne_inr (Sum.inr.inj hu))
        (fun _ ⟨u, hu⟩ ↦ hu ▸ .inr ⟨by intro h; exact Sum.inr_ne_inl (Sum.inr.inj h),
          .inr ⟨⟨u, rfl⟩, ⟨q, rfl⟩⟩⟩)
        (by rw [hnc_range_a])
    rcases hG₅ with h4 | ⟨_, ⟨rfl, ⟨q, rfl⟩⟩ | ⟨rfl, ⟨q, rfl⟩⟩⟩
    · exact absurd h4 hnG₄
    · exact exists_copy_edge_symm (hdir q)
    · exact hdir q
  have hG₃_wsat : IsWeaklySaturated F G₃ := by
    refine IsWeaklySaturated.of_le_of_forall_adj h34 (fun x y hnG₃ hG₄ ↦ ?_) hG₄_wsat
    have hdir : ∀ (u : Fin s) (q : Fin p), ∃ f : F.Copy (G₃ ⊔ edge (a u) (b q)),
        ∃ x' y' : W, F.Adj x' y' ∧ f x' = a u ∧ f y' = b q := fun u q ↦
      copy_of_endStar_adj_leaf (fun _ _ h ↦ h23 (h12 (hF_G₁ h)))
        hLsub hl₀ hv₂_adj hv₂_notL hnbr (T := a '' {u' : Fin s | u' ≠ u}) (by simp [a, b])
        (.inr ⟨by simp [a], .inr ⟨rfl, ⟨u, rfl⟩⟩⟩)
        (by rintro ⟨_, _, h⟩; exact Sum.inl_ne_inr h)
        (by rintro ⟨_, _, h⟩; exact Sum.inl_ne_inr h)
        (Set.disjoint_left.mpr fun _ ⟨_, _, hu⟩ ⟨_, _, hw⟩ ↦ Sum.inl_ne_inr (hw.trans hu.symm))
        (by rintro ⟨u', hu', h⟩; exact hu' (ha_inj h))
        (by rintro ⟨u', _, h⟩; exact Sum.inl_ne_inr (Sum.inr.inj h))
        (fun _ ⟨u', hu', h⟩ ↦ h ▸ h23 (h12 (by simp [G₁, a, hu'.symm])))
        (by rw [hnc_a_sdiff u])
    rcases hG₄ with h3 | ⟨_, ⟨⟨u, rfl⟩, ⟨q, rfl⟩⟩ | ⟨⟨u, rfl⟩, ⟨q, rfl⟩⟩⟩
    · exact absurd h3 hnG₃
    · exact hdir u q
    · exact exists_copy_edge_symm (hdir u q)
  have hG₂_wsat : IsWeaklySaturated F G₂ := by
    refine IsWeaklySaturated.of_le_of_forall_adj h23 (fun x y hnG₂ hG₃ ↦ ?_) hG₃_wsat
    have hdir : ∀ u : Fin s, ∃ f : F.Copy (G₂ ⊔ edge (a u) (.inl v₂)),
        ∃ x' y' : W, F.Adj x' y' ∧ f x' = a u ∧ f y' = .inl v₂ := fun u ↦ by
      refine copy_of_endStar_adj_v2 (fun _ _ h ↦ h12 (hF_G₁ h))
        hLsub hv₂_adj hv₂_notL hnbr (z := a u) (T := insert (.inl c) (a '' {u' : Fin s | u' ≠ u}))
        (by rintro ⟨_, _, h⟩; exact Sum.inl_ne_inr h)
        (Set.disjoint_left.mpr fun _ hw ⟨_, hr, hrw⟩ ↦ by
          rcases hw with rfl | ⟨_, _, rfl⟩
          · exact hr (Or.inl (Sum.inl.inj hrw))
          · exact Sum.inl_ne_inr hrw)
        (by rintro (h | ⟨u', hu', h⟩)
            · exact Sum.inl_ne_inr h.symm
            · exact hu' (ha_inj h))
        (fun _ hw ↦ by
          rcases hw with rfl | ⟨u', hu', rfl⟩
          · exact .inr ⟨by simp [a], .inr ⟨rfl, ⟨u, rfl⟩⟩⟩
          · exact h12 (by simp [G₁, a, hu'.symm])) ?_
      rw [Set.ncard_insert_of_notMem (by rintro ⟨_, _, h⟩; exact Sum.inl_ne_inr h.symm),
        hnc_a_sdiff u]
      omega
    rcases hG₃ with h2 | ⟨_, ⟨rfl, ⟨u, rfl⟩⟩ | ⟨rfl, ⟨u, rfl⟩⟩⟩
    · exact absurd h2 hnG₂
    · exact exists_copy_edge_symm (hdir u)
    · exact hdir u
  have hG₁_wsat : IsWeaklySaturated F G₁ := by
    refine IsWeaklySaturated.of_le_of_forall_adj h12 (fun x y hnG₁ hG₂ ↦ ?_) hG₂_wsat
    have hdir : ∀ u : Fin s, ∃ f : F.Copy (G₁ ⊔ edge (.inl c) (a u)),
        ∃ x' y' : W, F.Adj x' y' ∧ f x' = .inl c ∧ f y' = a u := fun u ↦ by
      refine copy_of_endStar_adj_leaf hF_G₁ hLsub hl₀ hv₂_adj hv₂_notL hnbr
        (T := Sum.inl '' (L \ {l₀})) (by simp [a]) (hF_G₁ hv₂_adj)
        (by rintro ⟨_, hr, h⟩; exact hr (Or.inl (Sum.inl.inj h)))
        (by rintro ⟨_, _, h⟩; exact Sum.inl_ne_inr h)
        (Set.disjoint_left.mpr fun _ ⟨_, hw, h⟩ ⟨_, hr, hrw⟩ ↦
          hr (Or.inr ((Sum.inl.inj (h.trans hrw.symm)) ▸ hw.1)))
        (by rintro ⟨_, hw, h⟩; exact hc_notL (Sum.inl.inj h ▸ hw.1))
        (by rintro ⟨_, _, h⟩; exact Sum.inl_ne_inr h)
        (fun _ ⟨_, hw, h⟩ ↦ h ▸ hF_G₁ (hLsub hw.1).1) ?_
      rw [Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_sdiff_singleton_of_mem hl₀]
    rcases hG₂ with h1 | ⟨_, ⟨rfl, ⟨u, rfl⟩⟩ | ⟨rfl, ⟨u, rfl⟩⟩⟩
    · exact absurd h1 hnG₁
    · exact hdir u
    · exact exists_copy_edge_symm (hdir u)
  have hG₀_wsat : IsWeaklySaturated F G₀ := by
    have hsup : G₀ ⊔ edge (.inl c) (.inl l₀) = G₁ := by
      ext (x | x) (y | y)
      · simp only [G₀, G₁, sup_adj, sum_adj_inl, deleteEdges_adj, Set.mem_singleton_iff,
          edge_adj]
        refine ⟨fun h ↦ h.elim (fun h' ↦ h'.1) fun ⟨h', _⟩ ↦
          h'.elim (fun ⟨h1, h2⟩ ↦ (Sum.inl.inj h1) ▸ (Sum.inl.inj h2) ▸ (hLsub hl₀).1)
            (fun ⟨h1, h2⟩ ↦ (Sum.inl.inj h1) ▸ (Sum.inl.inj h2) ▸ (hLsub hl₀).1.symm),
          fun hxy ↦ if he : s(x, y) = s(c, l₀) then
            .inr ⟨(Sym2.eq_iff.mp he).elim (fun ⟨h1, h2⟩ ↦ .inl ⟨by rw [h1], by rw [h2]⟩)
              (fun ⟨h1, h2⟩ ↦ .inr ⟨by rw [h1], by rw [h2]⟩),
              fun h ↦ F.ne_of_adj hxy (Sum.inl.inj h)⟩ else .inl ⟨hxy, he⟩⟩
      · simp [G₀, G₁, edge_adj]
      · simp [G₀, G₁, edge_adj]
      · simp [G₀, G₁, edge_adj]
    refine IsWeaklySaturated.step_of_copy_deleteEdges (x₀ := c) (y₀ := l₀) (u := .inl c)
      (v := .inl l₀) (hLsub hl₀).1
      (Embedding.sumInl (G := F.deleteEdges {s(c, l₀)})
        (H := (⊤ : SimpleGraph (Fin s)) ⊕g (⊥ : SimpleGraph (Fin p)))).toCopy rfl rfl ?_
    rwa [hsup]
  have hVcard : Nat.card V = 2 * Nat.card W - 1 := by
    rw [Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_fin]; omega
  have hwsat_base : wsatAt (2 * Nat.card W - 1) F ≤ (F.edgeSet.ncard - 1) + s.choose 2 := by
    have hle := wsatAt_le_of_isWeaklySaturated_of_card_eq hVcard hG₀_wsat
    rw [ncard_edgeSet_sum, ncard_edgeSet_sum, edgeSet_deleteEdges,
      Set.ncard_sdiff_singleton_of_mem (F.mem_edgeSet.mpr (hLsub hl₀).1),
      ncard_edgeSet_top_eq, Nat.card_fin, edgeSet_bot, Set.ncard_empty, add_zero] at hle
    exact hle
  rw [hs_eq]
  exact (wsatAt_antitone_of_exists_isLeaf ⟨l₀, (hLsub hl₀).2⟩ (by omega) hn).trans hwsat_base

/-- **End-star upper bound**: every finite graph `F` containing an end-star satisfies
`wsat F ≤ (F.edgeSet.ncard - 1) + (minEndDegree F - 1).choose 2`. -/
theorem wsat_le_minEndDegree [Finite W] {F : SimpleGraph W}
    (hcenter : ∃ c : W, IsEndStarCenter F c) :
    wsat F ≤ (F.edgeSet.ncard - 1) + (minEndDegree F - 1).choose 2 :=
  wsat_le_of_eventually (eventually_atTop.mpr ⟨2 * Nat.card W - 1, fun _ hn ↦
    wsatAt_le_minEndDegree hcenter hn⟩)

/-- Tree specialization of the end-star upper bound: every finite tree `T` admitting an end-star
satisfies `wsat T ≤ (Nat.card W - 2) + (minEndDegree T - 1).choose 2`. -/
theorem IsTree.wsat_le_minEndDegree [Finite W] {T : SimpleGraph W} (hT : T.IsTree)
    (hcenter : ∃ c : W, IsEndStarCenter T c) :
    wsat T ≤ (Nat.card W - 2) + (minEndDegree T - 1).choose 2 := by
  have h := PaperLib.SimpleGraph.wsat_le_minEndDegree hcenter
  have he := hT.ncard_edgeSet_add_one
  omega

/-- Every finite tree admitting an end-star of center degree `2` (i.e. `minEndDegree T = 2`) is a
good tree. -/
theorem IsTree.isGoodTree_of_minEndDegree_eq_two [Finite W] {T : SimpleGraph W} (hT : T.IsTree)
    (hcenter : ∃ c : W, IsEndStarCenter T c) (hdeg : minEndDegree T = 2) :
    IsGoodTree T := by
  obtain ⟨c, hc⟩ := hcenter
  obtain ⟨x, y, hxy, _⟩ := hc.exists_isLeaf
  have : Nontrivial W := ⟨⟨x, y, T.ne_of_adj hxy⟩⟩
  rw [IsTree.isGoodTree_iff_wsat_le hT]
  have hle := PaperLib.SimpleGraph.wsat_le_minEndDegree ⟨c, hc⟩
  rw [hdeg] at hle
  simpa using hle

end EndStarUpperBound

/-! ### 4. Exact Weak Saturation Numbers of Paths and Stars -/

section PathsAndStars

variable {W : Type*}

private theorem pathGraph_ncard_edgeSet {m : ℕ} (hm : 1 ≤ m) :
    (pathGraph m).edgeSet.ncard = m - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h := (isTree_pathGraph_add_one k).ncard_edgeSet_add_one
  rw [Nat.card_fin] at h; omega

private theorem pathGraph_isLeaf_zero {m : ℕ} (hm : 2 ≤ m) :
    (pathGraph m).IsLeaf (⟨0, by omega⟩ : Fin m) :=
  ⟨⟨1, by omega⟩, by simp [pathGraph_adj], fun w hw ↦ by
    dsimp only at hw; rw [pathGraph_adj] at hw; exact Fin.ext (by dsimp at hw ⊢; omega)⟩

/-- For every `m ≥ 2`, the path graph `pathGraph m` is weakly saturated with respect to itself. -/
theorem isWeaklySaturated_pathGraph_self {m : ℕ} (hm : 2 ≤ m) :
    IsWeaklySaturated (pathGraph m) (pathGraph m) := by
  let H : ℕ → SimpleGraph (Fin m) := fun k ↦
    pathGraph m ⊔ fromRel (fun a b ↦ a.val ≤ k ∧ b.val ≤ k)
  have hH1 : H 1 = pathGraph m := by
    ext a b
    simp only [H, sup_adj, fromRel_adj, or_iff_left_iff_imp]
    rintro ⟨hne, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ <;>
      · rw [pathGraph_adj]
        have hval : a.val ≠ b.val := fun h ↦ hne (Fin.ext h)
        omega
  have hHtop : H (m - 1) = ⊤ := by
    ext a b
    simp only [H, sup_adj, fromRel_adj, top_adj]
    refine ⟨fun h ↦ h.elim (pathGraph m).ne_of_adj fun h' ↦ h'.1,
      fun hne ↦ .inr ⟨hne, .inl ⟨Nat.le_sub_one_of_lt a.isLt, Nat.le_sub_one_of_lt b.isLt⟩⟩⟩
  have hstep : ∀ k : ℕ, 1 ≤ k → k + 1 < m →
      IsWeaklySaturated (pathGraph m) (H (k + 1)) → IsWeaklySaturated (pathGraph m) (H k) := by
    intro k _ hkm hrest
    have hle : H k ≤ H (k + 1) := fun _ _ h ↦ h.elim .inl fun ⟨hne, h'⟩ ↦ .inr ⟨hne, h'.elim
      (fun ⟨ha, hb⟩ ↦ .inl ⟨ha.trans (Nat.le_succ k), hb.trans (Nat.le_succ k)⟩)
      (fun ⟨hb, ha⟩ ↦ .inr ⟨hb.trans (Nat.le_succ k), ha.trans (Nat.le_succ k)⟩)⟩
    refine IsWeaklySaturated.of_le_of_forall_adj hle (fun u v hnHk hHsucc ↦ ?_) hrest
    have hdir : ∀ {a b : Fin m}, a.val < k → b.val = k + 1 →
        ∃ f : (pathGraph m).Copy (H k ⊔ edge a b),
          ∃ x y : Fin m, (pathGraph m).Adj x y ∧ f x = a ∧ f y = b := by
      intro a b ha hb
      let c : Fin m := ⟨k, by omega⟩
      let f : Equiv.Perm (Fin m) := Equiv.swap a c
      have hab : a ≠ b := fun h ↦ by subst h; omega
      have hcb : c ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [c] at this; omega
      have hcb_adj : (pathGraph m).Adj c b := by rw [pathGraph_adj]; dsimp [c]; omega
      refine exists_copy_sup_edge_of_forall_adj_ne f.injective hcb_adj
        (Equiv.swap_apply_right a c) (Equiv.swap_apply_of_ne_of_ne hab.symm hcb.symm)
        fun p q hpq hne ↦ ?_
      have hle_k : ∀ z : Fin m, z.val ≤ k → (f z).val ≤ k := fun z hz ↦ by
        by_cases hza : z = a
        · subst hza; simp [f, c]
        · by_cases hzc : z = c
          · subst hzc; rw [Equiv.swap_apply_right]; omega
          · rw [Equiv.swap_apply_of_ne_of_ne hza hzc]; exact hz
      have hgt_k : ∀ z : Fin m, k < z.val → f z = z := fun z hz ↦
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ by subst h; omega)
          (fun h ↦ by subst h; dsimp [c] at hz; omega)
      by_cases hpq_le : p.val ≤ k ∧ q.val ≤ k
      · exact .inr ⟨f.injective.ne ((pathGraph m).ne_of_adj hpq),
          .inl ⟨hle_k p hpq_le.1, hle_k q hpq_le.2⟩⟩
      · rw [pathGraph_adj] at hpq
        by_cases hp_gt : k < p.val
        · by_cases hq_gt : k < q.val
          · rw [hgt_k p hp_gt, hgt_k q hq_gt]; exact .inl (pathGraph_adj.mpr hpq)
          · have hpb : p = b := Fin.ext (by omega)
            have hqc : q = c := Fin.ext (by dsimp [c]; omega)
            exact absurd (by rw [hpb, hqc, Sym2.eq_swap]) hne
        · have hq_gt : k < q.val := by omega
          have hpc : p = c := Fin.ext (by dsimp [c]; omega)
          have hqb : q = b := Fin.ext (by omega)
          exact absurd (by rw [hpc, hqb]) hne
    rcases hHsucc with hp | ⟨hne, hrel⟩
    · exact absurd (.inl hp) hnHk
    · have ⟨hu, hv⟩ : u.val ≤ k + 1 ∧ v.val ≤ k + 1 := hrel.elim id fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
      by_cases hu_eq : u.val = k + 1
      · have hv_lt : v.val < k := by
          by_contra hge
          have hval_ne : u.val ≠ v.val := fun h ↦ hne (Fin.ext h)
          exact hnHk (.inl (pathGraph_adj.mpr (by omega)))
        exact exists_copy_edge_symm (hdir hv_lt hu_eq)
      · have hv_eq : v.val = k + 1 := by
          by_contra hv_ne
          exact hnHk (.inr ⟨hne, .inl ⟨by omega, by omega⟩⟩)
        have hu_lt : u.val < k := by
          by_contra hge; exact hnHk (.inl (pathGraph_adj.mpr (by omega)))
        exact hdir hu_lt hv_eq
  have hdown : ∀ d : ℕ, d ≤ m - 2 → IsWeaklySaturated (pathGraph m) (H (m - 1 - d)) := by
    intro d
    induction d with
    | zero => intro _; simp [hHtop]
    | succ d ih =>
      intro hd
      have heq : m - 1 - (d + 1) + 1 = m - 1 - d := by omega
      exact hstep (m - 1 - (d + 1)) (by omega) (by omega) (heq ▸ ih (by omega))
  have h1 := hdown (m - 2) le_rfl
  have hsub : m - 1 - (m - 2) = 1 := by omega
  rw [hsub, hH1] at h1
  exact h1

/-- Exact finite-order weak saturation number of paths:
`wsatAt n (pathGraph m) = m - 2` for all `2 ≤ m ≤ n`. -/
theorem wsatAt_pathGraph {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    wsatAt n (pathGraph m) = m - 2 := by
  have hleaf : ∃ x : Fin m, (pathGraph m).IsLeaf x := ⟨⟨0, by omega⟩, pathGraph_isLeaf_zero hm⟩
  refine le_antisymm ?_ ?_
  · let u : Fin m := ⟨m - 2, by omega⟩
    let v : Fin m := ⟨m - 1, by omega⟩
    have huv : (pathGraph m).Adj u v := by rw [pathGraph_adj]; dsimp [u, v]; omega
    let G := (pathGraph m).deleteEdges {s(u, v)}
    have hG_sup : G ⊔ edge u v = pathGraph m := by
      ext a b
      simp only [G, sup_adj, deleteEdges_adj, Set.mem_singleton_iff, edge_adj]
      exact ⟨fun h ↦ h.elim (fun h' ↦ h'.1) fun ⟨h', _⟩ ↦
        h'.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ huv) (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ huv.symm),
        fun hab ↦ if he : s(a, b) = s(u, v) then
          .inr ⟨Sym2.eq_iff.mp he, (pathGraph m).ne_of_adj hab⟩ else .inl ⟨hab, he⟩⟩
    have hG_wsat : IsWeaklySaturated (pathGraph m) G := by
      refine IsWeaklySaturated.step_of_copy_deleteEdges (u := u) (v := v) huv (Copy.id G) rfl rfl ?_
      rw [hG_sup]
      exact isWeaklySaturated_pathGraph_self hm
    have hle_m : wsatAt m (pathGraph m) ≤ m - 2 := by
      have h := wsatAt_le_of_isWeaklySaturated hG_wsat
      rw [edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem ((pathGraph m).mem_edgeSet.mpr huv),
        pathGraph_ncard_edgeSet (by omega)] at h
      exact h
    exact (wsatAt_antitone_of_exists_isLeaf hleaf (by rw [Nat.card_fin]; omega) hmn).trans hle_m
  · have hge := sub_one_le_wsatAt (F := pathGraph m) (ne_bot_of_exists_isLeaf hleaf)
      (by simpa [Nat.card_fin] using hmn)
    rw [pathGraph_ncard_edgeSet (by omega)] at hge; exact hge

/-- Exact asymptotic weak saturation number of paths: `wsat (pathGraph m) = m - 2` for `2 ≤ m`. -/
theorem wsat_pathGraph {m : ℕ} (hm : 2 ≤ m) : wsat (pathGraph m) = m - 2 :=
  wsat_eq_of_eventually (eventually_atTop.mpr ⟨m, fun _ hn ↦ wsatAt_pathGraph hm hn⟩)

/-- Every path graph `pathGraph m` with `2 ≤ m` is a good tree. -/
theorem isGoodTree_pathGraph {m : ℕ} (hm : 2 ≤ m) : IsGoodTree (pathGraph m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [isGoodTree_iff, pathGraph_ncard_edgeSet (by omega)]
  exact ⟨isTree_pathGraph_add_one k,
    eventually_atTop.mpr ⟨k + 1, fun _ hn ↦ wsatAt_pathGraph hm hn⟩⟩

private theorem starGraph_lower_invariant {V : Type*} [Finite W] [Fintype V]
    {r : W} {G : SimpleGraph V}
    (hG : IsWeaklySaturated (starGraph r) G) (hcard : Nat.card W - 1 ≤ Fintype.card V) :
    ∀ S : Finset V,
      (Nat.card W - 1 - S.card).choose 2 ≤
        ({e ∈ G.edgeSet | ∀ z ∈ e, z ∉ (S : Set V)} : Set (Sym2 V)).ncard := by
  classical
  let k : ℕ := Nat.card W - 1
  induction hG with
  | top =>
    intro S
    let eSub : ((⊤ : SimpleGraph ((S : Set V)ᶜ : Set V)).edgeSet) ≃
        ({e ∈ (⊤ : SimpleGraph V).edgeSet | ∀ z ∈ e, z ∉ (S : Set V)} : Set (Sym2 V)) :=
      { toFun := fun ⟨e, he⟩ ↦ ⟨Sym2.map Subtype.val e, by
          induction e using Sym2.ind with
          | _ a b =>
            refine ⟨(top_adj _ _).mpr (Subtype.coe_ne_coe.mpr ((top_adj a b).mp he)), fun z hz ↦ ?_⟩
            rcases Sym2.mem_iff.mp hz with rfl | rfl
            · exact a.property
            · exact b.property⟩
        invFun := fun ⟨e, he⟩ ↦ ⟨e.pmap (fun x hx ↦ ⟨x, hx⟩) (fun x hx ↦ he.2 x hx), by
          rcases he with ⟨he_top, _⟩
          induction e using Sym2.ind with
          | _ a b =>
            have hab : a ≠ b := (top_adj a b).mp he_top
            exact (top_adj _ _).mpr fun h ↦ hab (congrArg Subtype.val h)⟩
        left_inv := fun ⟨e, _⟩ ↦ by induction e using Sym2.ind with | _ a b => rfl
        right_inv := fun ⟨e, _⟩ ↦ by induction e using Sym2.ind with | _ a b => rfl }
    have hnc : ({e ∈ (⊤ : SimpleGraph V).edgeSet | ∀ z ∈ e, z ∉ (S : Set V)} :
        Set (Sym2 V)).ncard = (Fintype.card V - S.card).choose 2 := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_congr eSub, Nat.card_coe_set_eq,
        ncard_edgeSet_top_eq, Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_coe_finset,
        Nat.card_eq_fintype_card]
    rw [hnc]; exact Nat.choose_le_choose 2 (by omega)
  | @step H u v hne hnadj hcopy _ ih =>
    intro S
    by_cases hS_card : k ≤ S.card
    · have hz : k - S.card = 0 := by omega
      change (k - S.card).choose 2 ≤ _; rw [hz]; exact Nat.zero_le _
    · by_cases huS : u ∈ S ∨ v ∈ S
      · have heq : ({e ∈ (H ⊔ edge u v).edgeSet | ∀ z ∈ e, z ∉ (S : Set V)} : Set (Sym2 V)) =
            {e ∈ H.edgeSet | ∀ z ∈ e, z ∉ (S : Set V)} := by
          ext e
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Set.mem_ofPred_eq, mem_edgeSet, sup_adj, edge_adj]
            refine ⟨fun ⟨hsup, hout⟩ ↦ ⟨hsup.resolve_right fun ⟨heq, _⟩ ↦ ?_, hout⟩,
              fun ⟨hH, hout⟩ ↦ ⟨.inl hH, hout⟩⟩
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact huS.elim (hout a (Sym2.mem_mk_left a b)) (hout b (Sym2.mem_mk_right a b))
            · exact huS.elim (hout b (Sym2.mem_mk_right a b)) (hout a (Sym2.mem_mk_left a b))
        rw [← heq]; exact ih S
      · push Not at huS
        obtain ⟨hu_notS, hv_notS⟩ := huS
        obtain ⟨f, x, y, hxy, hx, hy⟩ := hcopy
        have hstep_center : ∀ {c d : V}, c ∉ S → f r = c → edge u v = edge c d →
            (k - S.card).choose 2 ≤
              ({e ∈ H.edgeSet | ∀ z ∈ e, z ∉ (S : Set V)} : Set (Sym2 V)).ncard := by
          intro c d hc_notS hfc hedge_eq
          have hsub_nbr : (f '' ({r}ᶜ : Set W)) \ {d} ⊆ H.neighborSet c := by
            rintro z ⟨⟨w, hwr, rfl⟩, hzd⟩
            have hadj : (H ⊔ edge u v).Adj c (f w) :=
              hfc ▸ f.toHom.map_adj (starGraph_center_adj (Ne.symm hwr))
            have hadj' : (H ⊔ edge c d).Adj c (f w) := by
              change (H ⊔ edge u v).Adj c (f w) at hadj
              rwa [← hedge_eq]
            rcases hadj' with hH | hedge
            · exact hH
            · rcases (edge_adj _ _ _ _).mp hedge with ⟨⟨_, hfd⟩ | ⟨_, hfc'⟩, hne'⟩
              · exact (hzd hfd).elim
              · exact (hne' hfc'.symm).elim
          have hdeg_c : k - 1 ≤ (H.neighborSet c).ncard := by
            have hle1 := Set.ncard_le_ncard hsub_nbr (Set.toFinite _)
            have hle2 : (f '' ({r}ᶜ : Set W)).ncard - 1 ≤ ((f '' ({r}ᶜ : Set W)) \ {d}).ncard := by
              by_cases hd_mem : d ∈ f '' ({r}ᶜ : Set W)
              · rw [Set.ncard_sdiff_singleton_of_mem hd_mem]
              · rw [Set.sdiff_singleton_eq_self hd_mem]; exact Nat.sub_le _ 1
            have hcard_img : (f '' ({r}ᶜ : Set W)).ncard = k := by
              rw [Set.ncard_image_of_injective _ (show Injective f from f.injective),
                Set.ncard_compl, Set.ncard_singleton]
            omega
          have hdout : k - 1 - S.card ≤ (H.neighborSet c \ (S : Set V)).ncard := by
            have hsum : (H.neighborSet c \ (S : Set V)).ncard +
                (H.neighborSet c ∩ (S : Set V)).ncard = (H.neighborSet c).ncard := by
              have hdisj_i : Disjoint (H.neighborSet c \ (S : Set V))
                  (H.neighborSet c ∩ (S : Set V)) :=
                Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
              rw [← Set.ncard_union_eq hdisj_i (Set.toFinite _) (Set.toFinite _),
                Set.sdiff_union_inter]
            have hinter : (H.neighborSet c ∩ (S : Set V)).ncard ≤ S.card := by
              rw [← Set.ncard_coe_finset S]
              exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
            omega
          let T : Finset V := insert c S
          have hET_eq : ({e ∈ (H ⊔ edge u v).edgeSet | ∀ z ∈ e, z ∉ (T : Set V)} : Set (Sym2 V)) =
              {e ∈ H.edgeSet | ∀ z ∈ e, z ∉ (T : Set V)} := by
            ext e
            induction e using Sym2.ind with
            | _ a b =>
              simp only [Set.mem_ofPred_eq, mem_edgeSet, sup_adj, hedge_eq, edge_adj]
              refine ⟨fun ⟨hsup, hout⟩ ↦ ⟨hsup.resolve_right fun ⟨heq, _⟩ ↦ ?_, hout⟩,
                fun ⟨hH, hout⟩ ↦ ⟨.inl hH, hout⟩⟩
              have hcT : c ∈ (T : Set V) := Finset.mem_coe.mpr (Finset.mem_insert_self c S)
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hout a (Sym2.mem_mk_left a b) hcT
              · exact hout b (Sym2.mem_mk_right a b) hcT
          let Ec : Set (Sym2 V) := (fun z ↦ s(c, z)) '' (H.neighborSet c \ (S : Set V))
          have hEc_sub : Ec ⊆ {e ∈ H.edgeSet | ∀ z ∈ e, z ∉ (S : Set V)} := by
            rintro _ ⟨z, ⟨hcz, hzS⟩, rfl⟩
            refine ⟨H.mem_edgeSet.mpr hcz, fun w hw ↦ ?_⟩
            rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
          have hET_sub : {e ∈ H.edgeSet | ∀ z ∈ e, z ∉ (T : Set V)} ⊆
              {e ∈ H.edgeSet | ∀ z ∈ e, z ∉ (S : Set V)} := fun _ ⟨hH, hout⟩ ↦
            ⟨hH, fun z hz hzS ↦ hout z hz (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hzS))⟩
          have hdisj : Disjoint {e ∈ H.edgeSet | ∀ z ∈ e, z ∉ (T : Set V)} Ec := by
            refine Set.disjoint_left.mpr fun e hET ⟨z, _, hz⟩ ↦ ?_
            subst hz
            exact hET.2 c (Sym2.mem_mk_left c z) (Finset.mem_coe.mpr (Finset.mem_insert_self c S))
          have hinj_c : Injective (fun z : V ↦ s(c, z)) := fun _ _ h ↦
            (Sym2.eq_iff.mp h).elim (fun ⟨_, h2⟩ ↦ h2) fun ⟨h1, h2⟩ ↦ h2.trans h1
          have hihT : (k - (S.card + 1)).choose 2 ≤
              ({e ∈ H.edgeSet | ∀ z ∈ e, z ∉ (T : Set V)} : Set (Sym2 V)).ncard := by
            have h := ih T
            rw [Finset.card_insert_of_notMem hc_notS, hET_eq] at h
            exact h
          have hunion_le := Set.ncard_le_ncard (Set.union_subset hET_sub hEc_sub) (Set.toFinite _)
          rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
            Set.ncard_image_of_injective _ hinj_c] at hunion_le
          have hpascal :
              (k - S.card).choose 2 = (k - (S.card + 1)).choose 2 + (k - 1 - S.card) := by
            have h1 : k - S.card = (k - (S.card + 1)) + 1 := by omega
            have h2 : k - 1 - S.card = k - (S.card + 1) := by omega
            rw [h1, h2, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
          omega
        rcases (starGraph_adj.mp hxy).2 with rfl | rfl
        · exact hstep_center hu_notS hx rfl
        · exact hstep_center hv_notS hy (edge_swap_eq u v)

/-- Exact finite-order weak saturation number of star graphs: if `2 ≤ Nat.card W` and
`Nat.card W - 1 ≤ n`, then `wsatAt n (starGraph r) = (Nat.card W - 1).choose 2`. -/
theorem wsatAt_starGraph [Finite W] (r : W) {n : ℕ}
    (hW : 2 ≤ Nat.card W) (hn : Nat.card W - 1 ≤ n) :
    wsatAt n (starGraph r) = (Nat.card W - 1).choose 2 := by
  let k : ℕ := Nat.card W - 1
  have hnt : Nontrivial W := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w₀, hw₀⟩ := exists_ne r
  have hleaf : ∃ x : W, (starGraph r).IsLeaf x :=
    ⟨w₀, r, starGraph_center_adj' hw₀.symm, fun u hu ↦ (starGraph_adj.mp hu).2.resolve_left hw₀⟩
  refine le_antisymm ?_ ?_
  · let G : SimpleGraph (Fin k ⊕ Fin (n - k)) := (⊤ : SimpleGraph (Fin k)) ⊕g ⊥
    have hG_wsat : IsWeaklySaturated (starGraph r) G := by
      refine IsWeaklySaturated.of_exists_isClique_of_exists_isLeaf hleaf
        ⟨Set.range (Sum.inl : Fin k → Fin k ⊕ Fin (n - k)), ?_, ?_⟩
      · rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inl_injective,
          Set.ncard_univ, Nat.card_fin]
      · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
        exact sum_adj_inl.mpr ((top_adj a b).mpr fun h ↦ hab (congrArg Sum.inl h))
    have hcard : Nat.card (Fin k ⊕ Fin (n - k)) = n := by
      rw [Nat.card_sum, Nat.card_fin, Nat.card_fin]; omega
    have hle := wsatAt_le_of_isWeaklySaturated_of_card_eq hcard hG_wsat
    rw [ncard_edgeSet_sum, ncard_edgeSet_top_eq, Nat.card_fin, edgeSet_bot, Set.ncard_empty,
      add_zero] at hle
    exact hle
  · refine le_wsatAt_iff.mpr fun G hG ↦ ?_
    simpa using starGraph_lower_invariant hG (by simpa [Fintype.card_fin] using hn) ∅

/-- Exact asymptotic weak saturation number of star graphs:
`wsat (starGraph r) = (Nat.card W - 1).choose 2` whenever `2 ≤ Nat.card W`. -/
theorem wsat_starGraph [Finite W] (r : W) (hW : 2 ≤ Nat.card W) :
    wsat (starGraph r) = (Nat.card W - 1).choose 2 :=
  wsat_eq_of_eventually (eventually_atTop.mpr ⟨Nat.card W - 1, fun _ hn ↦
    wsatAt_starGraph r hW hn⟩)

/-- No star graph on at least `4` vertices ($K_{1, k}$ with $k \ge 3$) is a good tree. -/
theorem not_isGoodTree_starGraph [Finite W] (r : W) (hW : 4 ≤ Nat.card W) :
    ¬ IsGoodTree (starGraph r) := by
  intro hgood
  have hwsat : wsat (starGraph r) = (Nat.card W - 1).choose 2 := wsat_starGraph r (by omega)
  have hgood_eq := hgood.wsat_eq
  have hedge := (isTree_starGraph r).ncard_edgeSet_add_one
  have hpascal : (Nat.card W - 1).choose 2 = (Nat.card W - 2).choose 2 + (Nat.card W - 2) := by
    have h1 : Nat.card W - 1 = (Nat.card W - 2) + 1 := by omega
    conv_lhs => rw [h1]
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have hpos : 0 < (Nat.card W - 2).choose 2 := Nat.choose_pos (by omega)
  omega

/-- The 3-vertex star `starGraph (0 : Fin 3)` ($K_{1, 2} \cong P_3$) is a good tree. -/
theorem isGoodTree_starGraph_three : IsGoodTree (starGraph (0 : Fin 3)) := by
  rw [IsTree.isGoodTree_iff_wsat_le (isTree_starGraph (0 : Fin 3)),
    wsat_starGraph (0 : Fin 3) (by simp)]
  have hedge := (isTree_starGraph (0 : Fin 3)).ncard_edgeSet_add_one
  rw [Nat.card_fin] at hedge ⊢
  norm_num at hedge ⊢
  omega

/-- Complete classification of good stars: `starGraph r` on a finite type `W` is a good tree if
and only if `Nat.card W = 2` or `Nat.card W = 3`. -/
theorem isGoodTree_starGraph_iff [Finite W] (r : W) :
    IsGoodTree (starGraph r) ↔ Nat.card W = 2 ∨ Nat.card W = 3 := by
  have hpos : 1 ≤ Nat.card W := Nat.card_pos_iff.mpr ⟨⟨r⟩, inferInstance⟩
  constructor
  · intro hgood
    by_cases h1 : Nat.card W = 1
    · exfalso
      have hss : Subsingleton W := Finite.card_le_one_iff_subsingleton.mp (by omega)
      have hbot : starGraph r = ⊥ := by ext u v; simp [Subsingleton.elim u v]
      rw [isGoodTree_iff] at hgood
      obtain ⟨N, hN⟩ := eventually_atTop.mp hgood.2
      have hEq := hN (max N 2) (le_max_left N 2)
      rw [hbot, wsatAt_bot, edgeSet_bot, Set.ncard_empty] at hEq
      have hchoose : 0 < (max N 2).choose 2 := Nat.choose_pos (le_max_right N 2)
      omega
    · by_cases h4 : 4 ≤ Nat.card W
      · exact absurd hgood (not_isGoodTree_starGraph r h4)
      · omega
  · rintro (h2 | h3)
    · have : Nontrivial W := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      rw [IsTree.isGoodTree_iff_wsat_le (isTree_starGraph r), wsat_starGraph r (by omega), h2]
      norm_num
    · have : Nontrivial W := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      rw [IsTree.isGoodTree_iff_wsat_le (isTree_starGraph r), wsat_starGraph r (by omega)]
      have hedge := (isTree_starGraph r).ncard_edgeSet_add_one
      rw [h3] at hedge ⊢; norm_num; omega

end PathsAndStars

/-! ### 5. Concrete Witnesses for End-Stars and Minimum End-Degree -/

section Witnesses

/-- Vertex `1` is an end-star center of `pathGraph 4` (with leaf neighbor `0` and non-leaf neighbor
`2`). -/
theorem isEndStarCenter_pathGraph_four : IsEndStarCenter (pathGraph 4) (1 : Fin 4) := by
  refine ⟨{0, 1}, by simp, ?_, ?_, ?_⟩
  · have hdiff : ({0, 1} : Set (Fin 4)) \ {1} = {0} := by ext x; fin_cases x <;> simp
    rw [hdiff, Set.ncard_singleton]
  · intro x hx
    have hx0 : x = 0 := by fin_cases x <;> simp_all
    subst hx0
    exact ⟨by decide, ⟨1, by decide, fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩⟩
  · have hdiff : ({0, 1} : Set (Fin 4)) \ {1} = {0} := by ext x; fin_cases x <;> simp
    have hnbr : (pathGraph 4).neighborSet (1 : Fin 4) = {0, 2} := by
      ext x; fin_cases x <;> simp [pathGraph_adj]
    rw [hdiff, hnbr, Set.ncard_singleton, Set.ncard_pair (by decide)]

/-- The minimum end-degree of `pathGraph 4` is `2`. -/
theorem minEndDegree_pathGraph_four : minEndDegree (pathGraph 4) = 2 := by
  have hle := minEndDegree_le_of_isEndStarCenter isEndStarCenter_pathGraph_four
  have hge := two_le_minEndDegree_of_exists_isEndStarCenter ⟨1, isEndStarCenter_pathGraph_four⟩
  have hnbr : (pathGraph 4).neighborSet (1 : Fin 4) = {0, 2} := by
    ext x; fin_cases x <;> simp [pathGraph_adj]
  rw [hnbr, Set.ncard_pair (by decide)] at hle; omega

/-- Spine vertex `Sum.inl 0` is an end-star center of `caterpillarGraph ![2, 2]`. -/
theorem isEndStarCenter_caterpillarGraph_two_two :
    IsEndStarCenter (caterpillarGraph (![2, 2] : Fin 2 → ℕ)) (.inl 0) := by
  have hdeg : ((caterpillarGraph (![2, 2] : Fin 2 → ℕ)).neighborSet (.inl 0)).ncard = 3 := by
    rw [ncard_neighborSet,
      degree_caterpillarGraph_inl_of_endpoint (![2, 2] : Fin 2 → ℕ) le_rfl (Or.inl rfl)]
    rfl
  have hleaf : ((caterpillarGraph (![2, 2] : Fin 2 → ℕ)).leafNeighbors (.inl 0)).ncard = 2 := by
    rw [ncard_leafNeighbors_caterpillarGraph_inl (![2, 2] : Fin 2 → ℕ) (by decide) (by omega)
      (fun _ ↦ ⟨by decide, by decide⟩) 0]
    rfl
  have hpart := Set.ncard_sdiff_add_ncard_of_subset
    (show (caterpillarGraph (![2, 2] : Fin 2 → ℕ)).leafNeighbors (.inl 0) ⊆
        (caterpillarGraph (![2, 2] : Fin 2 → ℕ)).neighborSet (.inl 0) from fun _ h ↦ h.1)
    (Set.toFinite _)
  exact isEndStarCenter_iff_finite.mpr ⟨by omega, by omega⟩

/-- The minimum end-degree of `caterpillarGraph ![2, 2]` (a double star with `2` leaves at each
center) is `3`. -/
theorem minEndDegree_caterpillarGraph_two_two :
    minEndDegree (caterpillarGraph (![2, 2] : Fin 2 → ℕ)) = 3 := by
  have hdeg0 : ((caterpillarGraph (![2, 2] : Fin 2 → ℕ)).neighborSet (.inl 0)).ncard = 3 := by
    rw [ncard_neighborSet,
      degree_caterpillarGraph_inl_of_endpoint (![2, 2] : Fin 2 → ℕ) le_rfl (Or.inl rfl)]
    rfl
  have hle : minEndDegree (caterpillarGraph (![2, 2] : Fin 2 → ℕ)) ≤ 3 :=
    hdeg0 ▸ minEndDegree_le_of_isEndStarCenter isEndStarCenter_caterpillarGraph_two_two
  obtain ⟨c, hc, heq⟩ := exists_isEndStarCenter_degree_eq
    ⟨Sum.inl 0, isEndStarCenter_caterpillarGraph_two_two⟩
  have hge : 3 ≤ ((caterpillarGraph (![2, 2] : Fin 2 → ℕ)).neighborSet c).ncard := by
    rcases c with i | ⟨i, k⟩
    · fin_cases i
      · exact hdeg0.ge
      · rw [ncard_neighborSet,
          degree_caterpillarGraph_inl_of_endpoint (![2, 2] : Fin 2 → ℕ) le_rfl (Or.inr rfl)]
        decide
    · have h2 := (isEndStarCenter_iff_finite.mp hc).1
      rw [ncard_neighborSet, degree_caterpillarGraph_inr] at h2; omega
  omega

/-- Negative witness: vertex `0` of `pathGraph 2` ($K_2$) has degree `1` and is therefore not an
end-star center. -/
theorem not_isEndStarCenter_pathGraph_two : ¬ IsEndStarCenter (pathGraph 2) (0 : Fin 2) := by
  intro hc
  have h2 := (isEndStarCenter_iff_finite.mp hc).1
  have hnbr : (pathGraph 2).neighborSet (0 : Fin 2) = {1} := by
    ext x; fin_cases x <;> simp [pathGraph_adj]
  rw [hnbr, Set.ncard_singleton] at h2; omega

/-- Negative witness: the middle vertex `2` of `pathGraph 5` has degree `2` with two non-leaf
neighbors and is therefore not an end-star center. -/
theorem not_isEndStarCenter_pathGraph_five_two : ¬ IsEndStarCenter (pathGraph 5) (2 : Fin 5) := by
  intro hc
  have h1 := (isEndStarCenter_iff_finite.mp hc).2
  have hsub : ({1, 3} : Set (Fin 5)) ⊆
      (pathGraph 5).neighborSet (2 : Fin 5) \ (pathGraph 5).leafNeighbors (2 : Fin 5) := by
    rintro x (rfl | rfl)
    · exact ⟨by decide, fun h ↦ absurd (h.2.eq_of_adj (by decide : (pathGraph 5).Adj 1 0)
        (by decide : (pathGraph 5).Adj 1 2)) (by decide)⟩
    · exact ⟨by decide, fun h ↦ absurd (h.2.eq_of_adj (by decide : (pathGraph 5).Adj 3 2)
        (by decide : (pathGraph 5).Adj 3 4)) (by decide)⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_pair (by decide)] at hle; omega

end Witnesses

end PaperLib.SimpleGraph
