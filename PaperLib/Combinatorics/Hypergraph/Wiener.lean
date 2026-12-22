module

public import PaperLib.Combinatorics.Hypergraph.Metric

/-!
# Wiener Index, Berge Acyclicity, and Hypertrees

This module develops the Wiener index `Hypergraph.wienerIndex`, unordered pair-sum combinatorics
(`Hypergraph.symmPairEval`, `Hypergraph.unorderedPairProdSum`), Berge acyclicity
`Hypergraph.IsAcyclic` and its equivalence with acyclicity of the bipartite Levi incidence graph
`H.leviGraph`, hypertrees `Hypergraph.IsHypertree`, unique Berge paths and convex edge-deletion
components in hypertrees, and Rodríguez-Velázquez's cut-method Wiener index formula for hypertrees.

## Main declarations

- `Hypergraph.symmPairEval`, `Hypergraph.unorderedPairProdSum`: canonical evaluation of symmetric
  binary functions on `2`-element finsets and sums of products over unordered `2`-element subsets,
  with `two_mul_sum_powersetCard_two`, `two_mul_unorderedPairProdSum`, and
  `unorderedPairProdSum_congr_equiv`.
- `Hypergraph.wienerIndex`: the Wiener index of a hypergraph `H` (half the finite sum of pairwise
  distances over `V(H)`), with `two_mul_wienerIndex_eq_sum`, `wienerIndex_eq_sum_powersetCard_two`,
  `Iso.wienerIndex_eq`, and `wienerIndex_eq_zero_of_subsingleton`.
- `Hypergraph.IsAcyclic`: Berge acyclicity, linearity (`IsAcyclic.isLinear`), and equivalence with
  Levi incidence graph acyclicity (`isAcyclic_iff_leviGraph_isAcyclic`).
- `Hypergraph.IsHypertree`: connected Berge-acyclic hypergraphs with nonempty hyperedges, unique
  Berge paths (`IsHypertree.unique_isPath`), shortest-path property (`IsHypertree.isPath_eq_dist`),
  convexity and partition structure of single-edge deletion components
  (`IsHypertree.isConvexSet_componentOf_deleteEdge`, `IsHypertree.deleteEdge_components_eq_image`,
  `IsHypertree.deleteEdge_componentCount_eq_ncard`,
  `IsHypertree.mem_edges_iff_not_vertReachable_deleteEdge`), and Rodríguez-Velázquez's hypertree
  Wiener index theorems (`IsHypertree.wienerIndex_eq_sum_deleteEdge`,
  `IsHypertree.wienerIndex_eq_sum_edge_pairs`).
- `Hypergraph.exists_isHypertree_wienerIndex_and_not_isAcyclic`: `[Nontrivial]` positive and
  negative witnesses on `Fin 4` and `Fin 3`, with explicit Wiener index evaluation.

## References

* Sandi Klavžar, Gašper Domen Romih, *The Cut Method on Hypergraphs for the Wiener Index*,
  arXiv:2303.11644 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace Hypergraph

section WienerIndex

variable {α V W : Type*}

/-- Evaluate a binary function `f : α → α → ℕ` on an unordered `2`-element finset `p` by choosing
the two distinct elements of `p` (`0` when `p.card ≠ 2`). Well-defined independently of the choice
whenever `f` is symmetric. -/
noncomputable def symmPairEval (f : α → α → ℕ) (p : Finset α) : ℕ :=
  if h : p.card = 2 then
    let h2 := Finset.one_lt_card.mp (by omega : 1 < p.card)
    f h2.choose h2.choose_spec.2.choose
  else 0

/-- Definitional unfolding of `Hypergraph.symmPairEval`. -/
lemma symmPairEval_def (f : α → α → ℕ) (p : Finset α) :
    symmPairEval f p =
      if h : p.card = 2 then
        let h2 := Finset.one_lt_card.mp (by omega : 1 < p.card)
        f h2.choose h2.choose_spec.2.choose
      else 0 := rfl

/-- When `p.card ≠ 2`, `symmPairEval f p = 0`. -/
theorem symmPairEval_of_card_ne_two (f : α → α → ℕ) {p : Finset α} (h : p.card ≠ 2) :
    symmPairEval f p = 0 := by
  simp [symmPairEval_def, h]

/-- For a symmetric function `f` and distinct elements `u ≠ v`, `symmPairEval f {u, v} = f u v`. -/
theorem symmPairEval_pair [DecidableEq α] {f : α → α → ℕ} (hsymm : ∀ x y, f x y = f y x)
    {u v : α} (huv : u ≠ v) : symmPairEval f {u, v} = f u v := by
  have hcard : ({u, v} : Finset α).card = 2 := Finset.card_pair huv
  simp only [symmPairEval_def, hcard, ↓reduceDIte]
  generalize_proofs h1
  have ha : h1.choose = u ∨ h1.choose = v := by simpa using h1.choose_spec.1
  have hb : h1.choose_spec.2.choose = u ∨ h1.choose_spec.2.choose = v := by
    simpa using h1.choose_spec.2.choose_spec.1
  have hab : h1.choose ≠ h1.choose_spec.2.choose := h1.choose_spec.2.choose_spec.2
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (hab (ha.trans hb.symm)).elim
  · exact congrArg₂ f ha hb
  · exact (congrArg₂ f ha hb).trans (hsymm v u)
  · exact (hab (ha.trans hb.symm)).elim

/-- Twice the sum of a symmetric function `f` over unordered `2`-element subsets of `s` equals the
ordered off-diagonal double sum over `s`. -/
theorem two_mul_sum_powersetCard_two [DecidableEq α] (s : Finset α) {f : α → α → ℕ}
    (hsymm : ∀ x y, f x y = f y x) :
    2 * ∑ p ∈ s.powersetCard 2, symmPairEval f p =
      ∑ u ∈ s, ∑ v ∈ s, if u ≠ v then f u v else 0 := by
  have hcard_eq : ∀ p ∈ s.powersetCard 2,
      2 * symmPairEval f p =
        ∑ u ∈ s, ∑ v ∈ s, if ({u, v} : Finset α) = p ∧ u ≠ v then f u v else 0 := by
    intro p hp
    obtain ⟨hps, hpc⟩ := Finset.mem_powersetCard.mp hp
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hpc
    have ha : a ∈ s := hps (by simp)
    have hb : b ∈ s := hps (by simp)
    rw [symmPairEval_pair hsymm hab]
    have hinner : ∀ u ∈ s,
        (∑ v ∈ s, if ({u, v} : Finset α) = {a, b} ∧ u ≠ v then f u v else 0) =
          (if u = a then f a b else 0) + (if u = b then f b a else 0) := fun u _ ↦ by
      by_cases hua : u = a
      · subst hua; simp only [ite_true, hab, ite_false, add_zero]
        rw [Finset.sum_eq_single b (fun v _ hvb ↦ ite_eq_right_iff.mpr fun ⟨heq, hav⟩ ↦ by
          have hv : v ∈ ({u, b} : Finset α) := heq ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          exact (hv.elim (fun h ↦ hav h.symm) hvb).elim) (fun h ↦ (h hb).elim)]
        simp [hab]
      · by_cases hub : u = b
        · subst hub; simp only [hua, ite_false, ite_true, zero_add]
          rw [Finset.sum_eq_single a (fun v _ hva ↦ ite_eq_right_iff.mpr fun ⟨heq, hbv⟩ ↦ by
            have hv : v ∈ ({a, u} : Finset α) := heq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            exact (hv.elim hva (fun h ↦ hbv h.symm)).elim) (fun h ↦ (h ha).elim)]
          simp [Finset.pair_comm u a, hua]
        · simp only [hua, hub, ite_false, add_zero]
          refine Finset.sum_eq_zero fun v _ ↦ ite_eq_right_iff.mpr fun ⟨heq, _⟩ ↦ ?_
          have hu : u ∈ ({a, b} : Finset α) := heq ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          exact (hu.elim hua hub).elim
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_ite_eq' s a,
      Finset.sum_ite_eq' s b, ite_eq_left_iff.mpr (fun h ↦ (h ha).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hb).elim), hsymm b a, two_mul]
  rw [Finset.mul_sum, Finset.sum_congr rfl hcard_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  by_cases huv : u = v
  · subst huv; simp
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h huv).elim), Finset.sum_eq_single ({u, v} : Finset α)]
    · simp [huv]
    · intro p _ hpne; exact ite_eq_right_iff.mpr fun h ↦ (hpne h.1.symm).elim
    · intro hnot
      exact (hnot (Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv), Finset.card_pair huv⟩)).elim

/-- Sum of pairwise products `w a * w b` over all unordered `2`-element subsets `{a, b}` of a
finset `s`. -/
noncomputable def unorderedPairProdSum (s : Finset α) (w : α → ℕ) : ℕ :=
  ∑ p ∈ s.powersetCard 2, symmPairEval (fun a b ↦ w a * w b) p

/-- Definitional unfolding of `Hypergraph.unorderedPairProdSum`. -/
lemma unorderedPairProdSum_def (s : Finset α) (w : α → ℕ) :
    unorderedPairProdSum s w = ∑ p ∈ s.powersetCard 2, symmPairEval (fun a b ↦ w a * w b) p := rfl

/-- Twice `unorderedPairProdSum s w` equals the ordered off-diagonal double sum of `w a * w b`. -/
theorem two_mul_unorderedPairProdSum [DecidableEq α] (s : Finset α) (w : α → ℕ) :
    2 * unorderedPairProdSum s w = ∑ a ∈ s, ∑ b ∈ s, if a ≠ b then w a * w b else 0 :=
  two_mul_sum_powersetCard_two s (fun _ _ ↦ mul_comm _ _)

/-- Congruence for `unorderedPairProdSum` along a bijection between finsets preserving weights. -/
theorem unorderedPairProdSum_congr_equiv {β : Type*}
    {s : Finset α} {t : Finset β} {w₁ : α → ℕ} {w₂ : β → ℕ}
    (e : {x // x ∈ s} ≃ {y // y ∈ t}) (hw : ∀ x : {x // x ∈ s}, w₁ x.val = w₂ (e x).val) :
    unorderedPairProdSum s w₁ = unorderedPairProdSum t w₂ := by
  classical
  have h2 : 2 * unorderedPairProdSum s w₁ = 2 * unorderedPairProdSum t w₂ := by
    rw [two_mul_unorderedPairProdSum, two_mul_unorderedPairProdSum,
      ← Finset.sum_attach s, ← Finset.sum_attach t]
    refine Finset.sum_equiv e (by simp) fun x _ ↦ ?_
    rw [← Finset.sum_attach s, ← Finset.sum_attach t]
    refine Finset.sum_equiv e (by simp) fun y _ ↦ ?_
    have hne : (x.val ≠ y.val) ↔ ((e x).val ≠ (e y).val) := by
      simp [Subtype.ext_iff.symm, e.injective.eq_iff]
    by_cases hxy : x.val = y.val
    · have hex : (e x).val = (e y).val := by rw [Subtype.ext hxy]
      simp [hxy, hex]
    · simp [hxy, hne.mp hxy, hw x, hw y]
  omega

/-- The *Wiener index* of a hypergraph `H`: half the finite sum of pairwise natural distances
`H.dist u v` over `V(H)` (equal to `0` when the support is infinite). -/
noncomputable def wienerIndex (H : Hypergraph V) : ℕ :=
  (∑ᶠ u ∈ V(H), ∑ᶠ v ∈ V(H), H.dist u v) / 2

/-- Definitional unfolding of `Hypergraph.wienerIndex`. -/
lemma wienerIndex_def (H : Hypergraph V) :
    H.wienerIndex = (∑ᶠ u ∈ V(H), ∑ᶠ v ∈ V(H), H.dist u v) / 2 := rfl

private lemma double_sum_dist_eq_two_mul_powersetCard_two {H : Hypergraph V} (hV : V(H).Finite) :
    ∑ u ∈ hV.toFinset, ∑ v ∈ hV.toFinset, H.dist u v =
      2 * ∑ p ∈ hV.toFinset.powersetCard 2, symmPairEval H.dist p := by
  classical
  have hdiag : ∀ u ∈ hV.toFinset,
      ∑ v ∈ hV.toFinset, H.dist u v =
        ∑ v ∈ hV.toFinset, if u ≠ v then H.dist u v else 0 := fun u _ ↦
    Finset.sum_congr rfl fun v _ ↦ by by_cases huv : u = v <;> simp [huv]
  rw [Finset.sum_congr rfl hdiag, two_mul_sum_powersetCard_two hV.toFinset H.dist_comm]

/-- When `V(H)` is finite, twice the Wiener index of `H` equals the ordered double sum of pairwise
distances over `V(H)`. -/
theorem two_mul_wienerIndex_eq_sum {H : Hypergraph V} (hV : V(H).Finite) :
    2 * H.wienerIndex = ∑ u ∈ hV.toFinset, ∑ v ∈ hV.toFinset, H.dist u v := by
  have hfin : (∑ᶠ u ∈ V(H), ∑ᶠ v ∈ V(H), H.dist u v) =
      ∑ u ∈ hV.toFinset, ∑ v ∈ hV.toFinset, H.dist u v := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hV]
    exact Finset.sum_congr rfl fun _ _ ↦ finsum_mem_eq_finite_toFinset_sum _ hV
  have hdvd : 2 ∣ ∑ u ∈ hV.toFinset, ∑ v ∈ hV.toFinset, H.dist u v := by
    rw [double_sum_dist_eq_two_mul_powersetCard_two hV]; exact dvd_mul_right 2 _
  rw [wienerIndex_def, hfin, Nat.mul_div_cancel' hdvd]

/-- When `V(H)` is finite, the Wiener index of `H` equals the sum of `H.dist u v` over all
unordered `2`-element subsets `{u, v}` of `V(H)`. -/
theorem wienerIndex_eq_sum_powersetCard_two {H : Hypergraph V} (hV : V(H).Finite) :
    H.wienerIndex = ∑ p ∈ hV.toFinset.powersetCard 2, symmPairEval H.dist p := by
  have h2 := H.two_mul_wienerIndex_eq_sum hV
  rw [double_sum_dist_eq_two_mul_powersetCard_two hV] at h2
  omega

/-- If `V(H)` has at most one vertex, then `H.wienerIndex = 0`. -/
theorem wienerIndex_eq_zero_of_subsingleton {H : Hypergraph V} (hs : V(H).Subsingleton) :
    H.wienerIndex = 0 := by
  have hV : V(H).Finite := hs.finite
  have h2 := H.two_mul_wienerIndex_eq_sum hV
  have hzero : ∑ u ∈ hV.toFinset, ∑ v ∈ hV.toFinset, H.dist u v = 0 :=
    Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ by
      rw [hs (hV.mem_toFinset.mp hu) (hV.mem_toFinset.mp hv), dist_self]
  omega

/-- The empty hypergraph `⊥` has Wiener index `0`. -/
@[simp]
theorem bot_wienerIndex : (⊥ : Hypergraph V).wienerIndex = 0 :=
  wienerIndex_eq_zero_of_subsingleton Set.subsingleton_empty

/-- Hypergraph isomorphisms preserve the Wiener index unconditionally. -/
theorem Iso.wienerIndex_eq {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    G.wienerIndex = H.wienerIndex := by
  rw [wienerIndex_def, wienerIndex_def]; congr 1
  have hinner : ∀ u : V(G), (∑ᶠ v : V(G), G.dist u.val v.val) =
      ∑ᶠ w : V(H), H.dist (φ.toEquiv u).val w.val := fun u ↦ by
    rw [← finsum_comp_equiv φ.toEquiv (f := fun w : V(H) ↦ H.dist (φ.toEquiv u).val w.val)]
    congr 1; ext v; exact (φ.dist_eq u v).symm
  rw [← finsum_subtype_eq_finsum_cond (· ∈ V(G)), ← finsum_subtype_eq_finsum_cond (· ∈ V(H))]
  have hG : (∑ᶠ u : V(G), ∑ᶠ v ∈ V(G), G.dist u.val v) =
      ∑ᶠ u : V(G), ∑ᶠ v : V(G), G.dist u.val v.val := by
    congr 1; ext u; exact (finsum_subtype_eq_finsum_cond (· ∈ V(G))).symm
  have hH : (∑ᶠ u : V(H), ∑ᶠ v ∈ V(H), H.dist u.val v) =
      ∑ᶠ u : V(H), ∑ᶠ v : V(H), H.dist u.val v.val := by
    congr 1; ext u; exact (finsum_subtype_eq_finsum_cond (· ∈ V(H))).symm
  rw [hG, hH, ← finsum_comp_equiv φ.toEquiv (f := fun u : V(H) ↦ ∑ᶠ v : V(H), H.dist u.val v.val)]
  congr 1; ext u; exact hinner u

end WienerIndex

section Hypertrees

variable {V : Type*}

/-- A hypergraph `H` is *Berge acyclic* if it contains no Berge cycle. -/
def IsAcyclic (H : Hypergraph V) : Prop :=
  ∀ ⦃u : V⦄ (w : H.Walk u u), ¬ w.IsCycle

/-- Definitional unfolding of `Hypergraph.IsAcyclic`. -/
lemma isAcyclic_def (H : Hypergraph V) :
    H.IsAcyclic ↔ ∀ ⦃u : V⦄ (w : H.Walk u u), ¬ w.IsCycle := Iff.rfl

/-- Every Berge-acyclic hypergraph is linear. -/
theorem IsAcyclic.isLinear {H : Hypergraph V} (h : H.IsAcyclic) : H.IsLinear := by
  rw [isLinear_def]
  intro e₁ he₁ e₂ he₂ hne u hu v hv
  by_contra huv
  let w : H.Walk u u :=
    .cons e₁ he₁ hu.1 hv.1 huv (.cons e₂ he₂ hv.2 hu.2 (Ne.symm huv)
      (.nil (H.mem_vertexSet_of_mem_edgeSet he₁ hu.1)))
  exact h w ⟨le_rfl, by simp [w, Ne.symm huv], by simp [w, hne]⟩

/-- Convert a Berge walk in `H` to a walk of twice the length in the Levi incidence graph
`H.leviGraph`. -/
def Walk.toLeviWalk {H : Hypergraph V} :
    ∀ {u v : V} (w : H.Walk u v),
      H.leviGraph.Walk (Sum.inl ⟨u, w.start_mem⟩) (Sum.inl ⟨v, w.end_mem⟩)
  | _, _, .nil _ => .nil
  | u, _, .cons e he hu hv _ p =>
    .cons (leviGraph_adj_inl_inr (v := ⟨u, H.mem_vertexSet_of_mem_edgeSet he hu⟩)
        (e := ⟨e, he⟩) |>.mpr hu)
      (.cons (leviGraph_adj_inr_inl (e := ⟨e, he⟩) (v := ⟨_, p.start_mem⟩) |>.mpr hv)
        p.toLeviWalk)

@[simp]
theorem Walk.length_toLeviWalk {H : Hypergraph V} {u v : V} (w : H.Walk u v) :
    w.toLeviWalk.length = 2 * w.length := by
  induction w with
  | nil _ => rfl
  | cons _ _ _ _ _ _ ih => simp [toLeviWalk, ih]; omega

private lemma Walk.support_toLeviWalk_inl {H : Hypergraph V} :
    ∀ {u v : V} (w : H.Walk u v) {x : V(H)},
      Sum.inl x ∈ w.toLeviWalk.support ↔ (x : V) ∈ w.vertices
  | _, _, .nil _, _ => by simp [toLeviWalk, Subtype.ext_iff]
  | _, _, .cons _ _ _ _ _ p, _ => by
    simp only [toLeviWalk, SimpleGraph.Walk.support_cons, List.mem_cons, Sum.inl.injEq,
      reduceCtorEq, false_or, Walk.vertices_cons, Subtype.ext_iff]
    exact or_congr_right (support_toLeviWalk_inl p)

private lemma Walk.support_toLeviWalk_inr {H : Hypergraph V} :
    ∀ {u v : V} (w : H.Walk u v) {e : E(H)},
      Sum.inr e ∈ w.toLeviWalk.support ↔ (e : Set V) ∈ w.edges
  | _, _, .nil _, _ => by simp [toLeviWalk]
  | _, _, .cons _ _ _ _ _ p, _ => by
    simp only [toLeviWalk, SimpleGraph.Walk.support_cons, List.mem_cons, reduceCtorEq,
      Sum.inr.injEq, false_or, Walk.edges_cons, Subtype.ext_iff]
    exact or_congr_right (support_toLeviWalk_inr p)

private lemma Walk.toLeviWalk_nodup_of_isPath {H : Hypergraph V} :
    ∀ {u v : V} (w : H.Walk u v), w.IsPath → w.toLeviWalk.support.Nodup
  | _, _, .nil _, _ => by simp [toLeviWalk]
  | _, _, .cons _ _ _ _ _ p, ⟨hsupp, hedges⟩ => by
    obtain ⟨hu_not, hps⟩ := List.nodup_cons.mp hsupp
    obtain ⟨he_not, hpe⟩ := List.nodup_cons.mp hedges
    simp only [toLeviWalk, SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons,
      reduceCtorEq, false_or]
    exact ⟨fun h ↦ hu_not ((support_toLeviWalk_inl p).mp h),
      fun h ↦ he_not ((support_toLeviWalk_inr p).mp h), toLeviWalk_nodup_of_isPath p ⟨hps, hpe⟩⟩

private lemma Walk.isPath_toLeviWalk_iff {H : Hypergraph V} {u v : V} (w : H.Walk u v) :
    w.toLeviWalk.IsPath ↔ w.IsPath := by
  rw [SimpleGraph.Walk.isPath_def]
  refine ⟨fun hnd ↦ ?_, Walk.toLeviWalk_nodup_of_isPath w⟩
  rw [Walk.isPath_def]
  induction w with
  | nil _ => simp
  | cons _ _ _ _ _ p ih =>
    simp only [toLeviWalk, SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons,
      reduceCtorEq, false_or] at hnd
    obtain ⟨hu_not, he_not, hp_nd⟩ := hnd
    obtain ⟨hps, hpe⟩ := ih hp_nd
    exact ⟨List.nodup_cons.mpr ⟨fun hmem ↦ hu_not ((support_toLeviWalk_inl p).mpr hmem), hps⟩,
      List.nodup_cons.mpr ⟨fun hmem ↦ he_not ((support_toLeviWalk_inr p).mpr hmem), hpe⟩⟩

private lemma Walk.toLeviWalk_tail_nodup {H : Hypergraph V} {u v : V} (w : H.Walk u v)
    (hsupp : w.vertices.tail.Nodup) (hedges : w.edges.Nodup) :
    w.toLeviWalk.support.tail.Nodup := by
  cases w with
  | nil _ => simp [toLeviWalk]
  | cons _ _ _ _ _ p =>
    obtain ⟨he_not, hpe⟩ := List.nodup_cons.mp hedges
    have hps : p.vertices.Nodup := by simpa using hsupp
    simp only [toLeviWalk, SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons]
    exact ⟨fun h ↦ he_not ((support_toLeviWalk_inr p).mp h),
      toLeviWalk_nodup_of_isPath p ⟨hps, hpe⟩⟩

private lemma Walk.toLeviWalk_injective {H : Hypergraph V} {u v : V}
    {w₁ w₂ : H.Walk u v} (h : w₁.toLeviWalk = w₂.toLeviWalk) : w₁ = w₂ := by
  induction w₁ with
  | nil _ =>
    cases w₂ with
    | nil _ => rfl
    | cons _ _ _ _ _ _ => simp [toLeviWalk] at h
  | cons e₁ _ _ _ _ p₁ ih =>
    cases w₂ with
    | nil _ => simp [toLeviWalk] at h
    | cons e₂ _ _ _ _ p₂ =>
      simp only [toLeviWalk, SimpleGraph.Walk.cons.injEq] at h
      obtain ⟨heq_e, htail⟩ := h
      have he12 : e₁ = e₂ := congrArg Subtype.val (Sum.inr.inj heq_e)
      subst he12
      simp only [heq_eq_eq, SimpleGraph.Walk.cons.injEq] at htail
      obtain ⟨heq_v, hp⟩ := htail
      have hv12 : _ = _ := congrArg Subtype.val (Sum.inl.inj heq_v)
      subst hv12
      simp only [heq_eq_eq] at hp
      rw [ih hp]

private lemma ofLeviWalk_aux {H : Hypergraph V} :
    ∀ n : ℕ, ∀ {u v : V(H)} (p : H.leviGraph.Walk (Sum.inl u) (Sum.inl v)),
      p.length = n → p.support.Nodup → ∃ w : H.Walk u.val v.val, w.toLeviWalk = p := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v p hlen hnd
    cases p with
    | nil => exact ⟨.nil u.property, rfl⟩
    | @cons _ y _ h₁ q₁ =>
      cases y with
      | inl _ => exact h₁.elim
      | inr e =>
        cases q₁ with
        | @cons _ z _ h₂ q =>
          cases z with
          | inr _ => exact h₂.elim
          | inl wv =>
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons,
              reduceCtorEq, false_or] at hnd
            have huv : u.val ≠ wv.val := fun heq ↦
              hnd.1 (by rw [Subtype.ext heq]; exact q.start_mem_support)
            obtain ⟨r, hr⟩ := ih q.length (by simp at hlen; omega) q rfl hnd.2.2
            exact ⟨.cons e.val e.property h₁ h₂ huv r, by simp only [Walk.toLeviWalk, hr]⟩

private lemma leviCycle_to_bergeCycle_inl {H : Hypergraph V} {v : V(H)}
    (c : H.leviGraph.Walk (Sum.inl v) (Sum.inl v)) (hc : c.IsCycle) :
    ∃ w : H.Walk v.val v.val, w.IsCycle := by
  have h4 : 4 ≤ c.length := Nat.cast_le.mp (H.four_le_egirth_leviGraph.trans hc.egirth_le_length)
  cases c with
  | nil => simp at h4
  | @cons _ y _ h₁ q₁ =>
    cases y with
    | inl _ => exact h₁.elim
    | inr e =>
      cases q₁ with
      | @cons _ z _ h₂ q =>
        cases z with
        | inr _ => exact h₂.elim
        | inl wv =>
          have hnd := hc.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons] at hnd
          obtain ⟨r, hr⟩ := ofLeviWalk_aux q.length q rfl hnd.2
          have hvne : v.val ≠ wv.val := fun heq ↦ by
            cases q with
            | nil => simp at h4
            | cons _ q' =>
              let L := q'.support
              have hmem : Sum.inl v ∈ L := SimpleGraph.Walk.end_mem_support q'
              have hvw : (Sum.inl v : V(H) ⊕ E(H)) = Sum.inl wv :=
                congrArg Sum.inl (Subtype.ext heq)
              rw [hvw] at hmem
              exact (List.nodup_cons.mp hnd.2).1 hmem
          have hrp : r.IsPath :=
            (Walk.isPath_toLeviWalk_iff r).mp (by rw [hr, SimpleGraph.Walk.isPath_def]; exact hnd.2)
          refine ⟨.cons e.val e.property h₁ h₂ hvne r, ?_, hrp.1,
            List.nodup_cons.mpr ⟨fun hm ↦ hnd.1 (hr ▸ (Walk.support_toLeviWalk_inr r).mpr hm),
              hrp.2⟩⟩
          have hqlen : q.length = 2 * r.length := by rw [← hr]; exact r.length_toLeviWalk
          simp only [SimpleGraph.Walk.length_cons] at h4
          change 2 ≤ r.length + 1
          omega

/-- **Levi-graph characterization of Berge acyclicity.** A hypergraph `H` is Berge acyclic if and
only if its bipartite Levi incidence graph `H.leviGraph` is acyclic. -/
theorem isAcyclic_iff_leviGraph_isAcyclic (H : Hypergraph V) :
    H.IsAcyclic ↔ H.leviGraph.IsAcyclic := by
  classical
  constructor
  · intro hA x c hc
    cases x with
    | inl v =>
      obtain ⟨w, hw⟩ := leviCycle_to_bergeCycle_inl c hc
      exact hA w hw
    | inr e =>
      cases c with
      | nil => exact hc.not_nil SimpleGraph.Walk.Nil.nil
      | @cons _ y _ h₁ q =>
        cases y with
        | inr _ => exact h₁.elim
        | inl v =>
          let c₀ : H.leviGraph.Walk (Sum.inr e) (Sum.inr e) := .cons h₁ q
          have hv_mem : Sum.inl v ∈ c₀.support := by simp [c₀, SimpleGraph.Walk.start_mem_support]
          obtain ⟨w, hw⟩ := leviCycle_to_bergeCycle_inl (c₀.rotate (Sum.inl v) hv_mem)
            (hc.rotate hv_mem)
          exact hA w hw
  · intro hL u w hw
    have hcyc : w.toLeviWalk.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
      refine ⟨?_, by rw [w.length_toLeviWalk]; have := hw.1; omega⟩
      have hnd := Walk.toLeviWalk_tail_nodup w hw.2.1 hw.2.2
      rw [SimpleGraph.Walk.isPath_def]
      cases w with
      | nil _ => simp at hw
      | cons _ _ _ _ _ _ => simpa [Walk.toLeviWalk] using hnd
    exact hL w.toLeviWalk hcyc

/-- A *hypertree* is a connected, Berge-acyclic hypergraph with nonempty hyperedges. -/
def IsHypertree (H : Hypergraph V) : Prop :=
  H.IsConnected ∧ H.HasNonemptyEdges ∧ H.IsAcyclic

/-- Definitional unfolding of `Hypergraph.IsHypertree`. -/
lemma isHypertree_def (H : Hypergraph V) :
    H.IsHypertree ↔ H.IsConnected ∧ H.HasNonemptyEdges ∧ H.IsAcyclic := Iff.rfl

/-- Every hypertree is connected. -/
theorem IsHypertree.isConnected {H : Hypergraph V} (h : H.IsHypertree) : H.IsConnected := h.1

/-- Every hypertree has nonempty hyperedges. -/
theorem IsHypertree.hasNonemptyEdges {H : Hypergraph V} (h : H.IsHypertree) :
    H.HasNonemptyEdges := h.2.1

/-- Every hypertree is Berge acyclic. -/
theorem IsHypertree.isAcyclic {H : Hypergraph V} (h : H.IsHypertree) : H.IsAcyclic := h.2.2

/-- Every hypertree is linear. -/
theorem IsHypertree.isLinear {H : Hypergraph V} (h : H.IsHypertree) : H.IsLinear :=
  h.isAcyclic.isLinear

/-- In a Berge-acyclic hypergraph, any two Berge paths with the same endpoints are equal. -/
theorem IsAcyclic.unique_isPath {H : Hypergraph V} (hA : H.IsAcyclic) {u v : V}
    {p₁ p₂ : H.Walk u v} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) : p₁ = p₂ := by
  have hL : H.leviGraph.IsAcyclic := (isAcyclic_iff_leviGraph_isAcyclic H).mp hA
  exact Walk.toLeviWalk_injective <| Subtype.mk.inj <| hL.subsingleton_path _ _ |>.elim
    ⟨_, (Walk.isPath_toLeviWalk_iff p₁).mpr hp₁⟩ ⟨_, (Walk.isPath_toLeviWalk_iff p₂).mpr hp₂⟩

/-- In a hypertree, any two Berge paths with the same endpoints are equal. -/
theorem IsHypertree.unique_isPath {H : Hypergraph V} (hT : H.IsHypertree) {u v : V}
    {p₁ p₂ : H.Walk u v} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) : p₁ = p₂ :=
  hT.isAcyclic.unique_isPath hp₁ hp₂

/-- In a hypertree, every Berge path `p : H.Walk u v` is a shortest walk:
`p.length = H.dist u v`. -/
theorem IsHypertree.isPath_eq_dist {H : Hypergraph V} (hT : H.IsHypertree) {u v : V}
    {p : H.Walk u v} (hp : p.IsPath) : p.length = H.dist u v := by
  obtain ⟨q, hq, hqlen⟩ := H.exists_isPath_length_eq_dist p.vertReachable
  rw [hT.unique_isPath hp hq, hqlen]

/-- In a Berge-acyclic hypergraph, deleting a hyperedge `e ∈ E(H)` disconnects any two distinct
vertices of `e`. -/
theorem IsAcyclic.not_vertReachable_deleteEdge_of_mem {H : Hypergraph V} (hA : H.IsAcyclic)
    {e : Set V} (he : e ∈ E(H)) {a b : V} (ha : a ∈ e) (hb : b ∈ e) (hab : a ≠ b) :
    ¬ (H.deleteEdge e).VertReachable a b := by
  intro hr
  obtain ⟨w⟩ := vertReachable_iff_exists_walk.mp hr
  obtain ⟨p, hp, -, -, -⟩ := w.exists_isPath_le
  let p' : H.Walk a b := p.ofSubhypergraph (H.isSubhypergraph_deleteEdge e)
  have hp'_path : p'.IsPath := by
    rw [Walk.isPath_def, Walk.vertices_ofSubhypergraph, Walk.edges_ofSubhypergraph]; exact hp
  let s : H.Walk a b := .cons e he ha hb hab (.nil (H.mem_vertexSet_of_mem_edgeSet he hb))
  have hs_path : s.IsPath := by simp [Walk.isPath_def, s, hab]
  have hm : e ∈ p'.edges := by rw [hA.unique_isPath hp'_path hs_path]; simp [s]
  exact (p.mem_edgeSet_of_mem_edges (by simpa [p'] using hm)).2 rfl

/-- For `e ∈ E(H)` and distinct `a, b ∈ e` in a Berge-acyclic hypergraph, the connected components
of `a` and `b` in `H.deleteEdge e` are disjoint. -/
theorem IsAcyclic.disjoint_componentOf_deleteEdge {H : Hypergraph V} (hA : H.IsAcyclic)
    {e : Set V} (he : e ∈ E(H)) {a b : V} (ha : a ∈ e) (hb : b ∈ e) (hab : a ≠ b) :
    Disjoint ((H.deleteEdge e).componentOf a) ((H.deleteEdge e).componentOf b) :=
  (Hypergraph.disjoint_or_eq_componentOf (H.deleteEdge e) a b).resolve_right fun heq ↦
    hA.not_vertReachable_deleteEdge_of_mem he ha hb hab
      (((H.deleteEdge e).componentOf_eq_componentOf_iff
        (H.mem_vertexSet_of_mem_edgeSet he ha)).mp heq)

/-- In a hypertree, a Berge path `p : H.Walk u v` traverses a hyperedge `e` if and only if
`u` and `v` are not reachable in `H.deleteEdge e`. -/
theorem IsHypertree.mem_edges_iff_not_vertReachable_deleteEdge {H : Hypergraph V}
    (hT : H.IsHypertree) {e : Set V} {u v : V} {p : H.Walk u v} (hp : p.IsPath) :
    e ∈ p.edges ↔ ¬ (H.deleteEdge e).VertReachable u v := by
  constructor
  · intro hmem hr
    obtain ⟨w⟩ := vertReachable_iff_exists_walk.mp hr
    obtain ⟨q, hq, -, -, -⟩ := w.exists_isPath_le
    let q' : H.Walk u v := q.ofSubhypergraph (H.isSubhypergraph_deleteEdge e)
    have hq'_path : q'.IsPath := by
      rw [Walk.isPath_def, Walk.vertices_ofSubhypergraph, Walk.edges_ofSubhypergraph]; exact hq
    have h1 : e ∈ q'.edges := (hT.unique_isPath hq'_path hp).symm ▸ hmem
    exact (q.mem_edgeSet_of_mem_edges (by simpa [q'] using h1)).2 rfl
  · intro hnot
    by_contra hnotmem
    have hlift : ∀ {x y : V} (w : H.Walk x y),
        e ∉ w.edges → (H.deleteEdge e).VertReachable x y := by
      intro x y w hw
      induction w with
      | nil hx => exact VertReachable.refl hx
      | cons f hf hx hy _ _ ih =>
        exact (VertReachable.of_mem_edgeSet (H := H.deleteEdge e)
          ⟨hf, fun h ↦ hw (h ▸ List.mem_cons_self)⟩ hx hy).trans
          (ih fun h ↦ hw (List.mem_cons_of_mem _ h))
    exact hnot (hlift p hnotmem)

private lemma exists_prefix_no_edge {H : Hypergraph V} {e : Set V} :
    ∀ {u v : V} (w : H.Walk u v), e ∈ w.edges →
      ∃ a ∈ e, (H.deleteEdge e).VertReachable u a
  | _, _, .nil _, h => by simp at h
  | u, _, .cons f hf hu hv _ r, h => by
    rcases List.mem_cons.mp h with rfl | hr
    · exact ⟨u, hu, VertReachable.refl (H.mem_vertexSet_of_mem_edgeSet hf hu)⟩
    · by_cases hfe : f = e
      · subst hfe; exact ⟨u, hu, VertReachable.refl (H.mem_vertexSet_of_mem_edgeSet hf hu)⟩
      · obtain ⟨a, ha, hra⟩ := exists_prefix_no_edge r hr
        exact ⟨a, ha,
          (VertReachable.of_mem_edgeSet (H := H.deleteEdge e) ⟨hf, hfe⟩ hu hv).trans hra⟩

/-- In a hypertree `H`, deleting `e ∈ E(H)` partitions `V(H)` into the components of vertices in
`e`, indexed injectively by `e`. -/
theorem IsHypertree.deleteEdge_components_eq_image {H : Hypergraph V} (hT : H.IsHypertree)
    {e : Set V} (he : e ∈ E(H)) :
    (H.deleteEdge e).components = (H.deleteEdge e).componentOf '' e ∧
      Set.InjOn (H.deleteEdge e).componentOf e := by
  refine ⟨?_, fun a ha b hb heq ↦ by_contra fun hab ↦ ?_⟩
  · ext C
    simp only [mem_components_iff, deleteEdge_vertexSet, Set.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨a₀, ha₀⟩ := hT.hasNonemptyEdges e he
      have ha₀V : a₀ ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he ha₀
      by_cases hr : (H.deleteEdge e).VertReachable u a₀
      · exact ⟨a₀, ha₀, ((H.deleteEdge e).componentOf_eq_componentOf_iff hu).mpr hr |>.symm⟩
      · obtain ⟨p, hp, -⟩ := hT.isConnected.exists_isPath_length_eq_dist hu ha₀V
        obtain ⟨a, ha, hua⟩ :=
          exists_prefix_no_edge p ((hT.mem_edges_iff_not_vertReachable_deleteEdge hp).mpr hr)
        exact ⟨a, ha, ((H.deleteEdge e).componentOf_eq_componentOf_iff hu).mpr hua |>.symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, H.mem_vertexSet_of_mem_edgeSet he ha, rfl⟩
  · have hmem : a ∈ (H.deleteEdge e).componentOf a :=
      (H.deleteEdge e).mem_componentOf_self (H.mem_vertexSet_of_mem_edgeSet he ha)
    exact Set.disjoint_left.mp (hT.isAcyclic.disjoint_componentOf_deleteEdge he ha hb hab)
      hmem (heq ▸ hmem)

/-- In a hypertree `H`, deleting a hyperedge `e ∈ E(H)` produces `e.ncard` connected components. -/
theorem IsHypertree.deleteEdge_componentCount_eq_ncard {H : Hypergraph V} (hT : H.IsHypertree)
    {e : Set V} (he : e ∈ E(H)) :
    (H.deleteEdge e).componentCount = e.ncard := by
  obtain ⟨himg, hinj⟩ := hT.deleteEdge_components_eq_image he
  rw [componentCount_def, himg, hinj.ncard_image]

private lemma dropTo_strict_lt {H : Hypergraph V} :
    ∀ {u v : V} (w : H.Walk u v) {x : V}, x ∈ w.vertices.tail →
      ∃ q : H.Walk x v, q.length < w.length
  | _, _, .nil _, _, hx => by simp at hx
  | _, _, .cons _ _ _ _ _ p, x, hx => by
    simp only [Walk.vertices_cons, List.tail_cons] at hx
    rcases p with ⟨hxv⟩ | ⟨e', he', hv', hw', hvw', r⟩
    · simp only [Walk.vertices_nil, List.mem_singleton] at hx; subst hx
      exact ⟨.nil hxv, by simp⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨.cons e' he' hv' hw' hvw' r, Nat.lt_succ_self _⟩
      · obtain ⟨q, hlt⟩ := dropTo_strict_lt (.cons e' he' hv' hw' hvw' r) (by simpa using hx')
        exact ⟨q, hlt.trans (Nat.lt_succ_self _)⟩

private lemma shortcut_edge_strict_lt {H : Hypergraph V} :
    ∀ {u v : V} (w : H.Walk u v) {e : Set V}, e ∈ w.edges →
      ∃ (z : V) (_ : z ∈ e) (q : H.Walk z v), q.length < w.length
  | _, _, .nil _, _, he => by simp at he
  | _, _, .cons _ _ _ hv' _ p, _, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨_, hv', p, Nat.lt_succ_self _⟩
    · obtain ⟨z, hz, q, hlt⟩ := shortcut_edge_strict_lt p he
      exact ⟨z, hz, q, hlt.trans (Nat.lt_succ_self _)⟩

private lemma isPath_of_length_eq_dist {H : Hypergraph V} :
    ∀ {u v : V} (w : H.Walk u v), w.length = H.dist u v → w.IsPath
  | _, _, .nil hu, _ => Walk.isPath_nil hu
  | a, b, .cons (v := c) e he ha hc hac p, hlen => by
    have hplen : p.length = H.dist c b := by
      refine le_antisymm ?_ (H.dist_le_walk_length p)
      have htri := H.dist_triangle_of_vertReachable
        (VertReachable.of_mem_edgeSet he ha hc) p.vertReachable
      rw [dist_eq_one_iff.mpr ⟨hac, hac, e, he, ha, hc⟩] at htri
      simp only [Walk.length_cons] at hlen; omega
    have hp := isPath_of_length_eq_dist p hplen
    refine ⟨List.nodup_cons.mpr ⟨fun hap ↦ ?_, hp.1⟩, List.nodup_cons.mpr ⟨fun hep ↦ ?_, hp.2⟩⟩
    · obtain ⟨q, hqlt⟩ := dropTo_strict_lt (.cons e he ha hc hac p) (by simpa using hap)
      have hle := H.dist_le_walk_length q; omega
    · obtain ⟨z, hz, q, hqlt⟩ := shortcut_edge_strict_lt p hep
      by_cases haz : a = z
      · subst haz; have hle := H.dist_le_walk_length q
        simp only [Walk.length_cons] at hlen; omega
      · have hle := H.dist_le_walk_length (.cons e he ha hz haz q)
        simp only [Walk.length_cons] at hle hlen; omega

/-- In a hypertree `H`, every connected component of `H.deleteEdge e` is metrically convex
in `H`. -/
theorem IsHypertree.isConvexSet_componentOf_deleteEdge {H : Hypergraph V} (hT : H.IsHypertree)
    (e : Set V) (a : V) :
    H.IsConvexSet ((H.deleteEdge e).componentOf a) := by
  rw [hT.isConnected.isConvexSet_iff_dist]
  refine ⟨(H.deleteEdge e).componentOf_subset_vertexSet a, fun u hu v hv z hz hdist ↦ ?_⟩
  have huV : u ∈ V(H) := (H.deleteEdge e).componentOf_subset_vertexSet a hu
  have hvV : v ∈ V(H) := (H.deleteEdge e).componentOf_subset_vertexSet a hv
  rw [mem_componentOf_iff] at hu hv ⊢
  obtain ⟨p₁, hp₁, hlen₁⟩ := hT.isConnected.exists_isPath_length_eq_dist huV hz
  obtain ⟨p₂, _, hlen₂⟩ := hT.isConnected.exists_isPath_length_eq_dist hz hvV
  have hwpath : (p₁.append p₂).IsPath :=
    isPath_of_length_eq_dist (p₁.append p₂) (by simp [hlen₁, hlen₂, hdist])
  have hnot_e : e ∉ (p₁.append p₂).edges :=
    (hT.mem_edges_iff_not_vertReachable_deleteEdge hwpath).not.mpr
      (not_not.mpr (hu.symm.trans hv))
  exact hu.trans <| not_not.mp <| (hT.mem_edges_iff_not_vertReachable_deleteEdge hp₁).not.mp
    fun h ↦ hnot_e (by simp [h])

private lemma sum_not_vertReachable_eq_two_mul_unorderedPairProdSum {G : Hypergraph V}
    [∀ u v, Decidable (G.VertReachable u v)] (hV : V(G).Finite) :
    (∑ u ∈ hV.toFinset, ∑ v ∈ hV.toFinset, if ¬ G.VertReachable u v then (1 : ℕ) else 0) =
      2 * unorderedPairProdSum (G.finite_components hV).toFinset Set.ncard := by
  classical
  set Cfin := G.finite_components hV
  rw [two_mul_unorderedPairProdSum]
  have hpart : ∀ (f : V → ℕ),
      ∑ u ∈ hV.toFinset, f u =
        ∑ C ∈ Cfin.toFinset, ∑ u ∈ hV.toFinset with G.componentOf u = C, f u := fun f ↦
    (Finset.sum_fiberwise_of_maps_to
      (fun u hu ↦ Cfin.mem_toFinset.mpr (G.componentOf_mem_components (hV.mem_toFinset.mp hu)))
      f).symm
  have hfilter : ∀ {C : Set V} (hC : C ∈ G.components),
      hV.toFinset.filter (fun u ↦ G.componentOf u = C) =
        (hV.subset (G.subset_vertexSet_of_mem_components hC)).toFinset := fun hC ↦ by
    ext u; simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨huV, heq⟩ ↦ heq ▸ G.mem_componentOf_self huV, fun huC ↦
      ⟨G.subset_vertexSet_of_mem_components hC huC, G.componentOf_eq_of_mem_components hC huC⟩⟩
  rw [hpart]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  have hCmem : C ∈ G.components := Cfin.mem_toFinset.mp hC
  have hCfin : C.Finite := hV.subset (G.subset_vertexSet_of_mem_components hCmem)
  rw [hfilter hCmem]
  have hinner : ∀ u ∈ hCfin.toFinset,
      (∑ v ∈ hV.toFinset, if ¬ G.VertReachable u v then (1 : ℕ) else 0) =
        ∑ D ∈ Cfin.toFinset, if C ≠ D then D.ncard else 0 := by
    intro u hu
    have huC : u ∈ C := hCfin.mem_toFinset.mp hu
    have huV : u ∈ V(G) := G.subset_vertexSet_of_mem_components hCmem huC
    have huComp : G.componentOf u = C := G.componentOf_eq_of_mem_components hCmem huC
    rw [hpart]
    refine Finset.sum_congr rfl fun D hD ↦ ?_
    have hDmem : D ∈ G.components := Cfin.mem_toFinset.mp hD
    have hDfin : D.Finite := hV.subset (G.subset_vertexSet_of_mem_components hDmem)
    rw [hfilter hDmem]
    by_cases hCD : C = D
    · subst hCD; simp only [ne_eq, not_true_eq_false, ite_false]
      refine Finset.sum_eq_zero fun v hv ↦ ite_eq_right_iff.mpr fun hnot ↦ (hnot ?_).elim
      exact (G.componentOf_eq_componentOf_iff huV).mp
        (huComp.trans (G.componentOf_eq_of_mem_components hCmem (hDfin.mem_toFinset.mp hv)).symm)
    · simp only [ne_eq, hCD, not_false_eq_true, ite_true]
      have hconst : ∀ v ∈ hDfin.toFinset, (if ¬ G.VertReachable u v then (1 : ℕ) else 0) = 1 :=
        fun v hv ↦ ite_eq_left_iff.mpr fun hnot ↦ (hCD (huComp.symm.trans
          (((G.componentOf_eq_componentOf_iff huV).mpr (not_not.mp hnot)).trans
            (G.componentOf_eq_of_mem_components hDmem (hDfin.mem_toFinset.mp hv))))).elim
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_one,
        Set.ncard_eq_toFinset_card D hDfin]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
    ← Set.ncard_eq_toFinset_card C hCfin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun D _ ↦ by split_ifs <;> simp

/-- **Rodríguez-Velázquez's Hypertree Wiener Theorem (component form).** In a finite hypertree `H`,
the Wiener index equals the sum over all hyperedges `e ∈ E(H)` of the pairwise products of
component sizes of `H.deleteEdge e`. -/
theorem IsHypertree.wienerIndex_eq_sum_deleteEdge {H : Hypergraph V} (hT : H.IsHypertree)
    (hV : V(H).Finite) :
    H.wienerIndex =
      ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet hV).toFinset,
        unorderedPairProdSum ((H.deleteEdge e).finite_components hV).toFinset Set.ncard := by
  classical
  have hEfin := H.finite_edgeSet_of_finite_vertexSet hV
  have h2W := H.two_mul_wienerIndex_eq_sum hV
  have hdist_eq : ∀ u ∈ hV.toFinset, ∀ v ∈ hV.toFinset,
      H.dist u v = ∑ e ∈ hEfin.toFinset,
        if ¬ (H.deleteEdge e).VertReachable u v then (1 : ℕ) else 0 := by
    intro u hu v hv
    obtain ⟨p, hp, hplen⟩ := hT.isConnected.exists_isPath_length_eq_dist
      (hV.mem_toFinset.mp hu) (hV.mem_toFinset.mp hv)
    rw [← hplen, ← p.length_edges, ← List.toFinset_card_of_nodup hp.2, ← Finset.card_filter]
    congr 1; ext e
    simp only [List.mem_toFinset, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun hmem ↦ ⟨p.mem_edgeSet_of_mem_edges hmem,
        (hT.mem_edges_iff_not_vertReachable_deleteEdge hp).mp hmem⟩,
      fun ⟨_, hnot⟩ ↦ (hT.mem_edges_iff_not_vertReachable_deleteEdge hp).mpr hnot⟩
  have h2eq : 2 * H.wienerIndex =
      2 * ∑ e ∈ hEfin.toFinset,
        unorderedPairProdSum ((H.deleteEdge e).finite_components hV).toFinset Set.ncard := by
    rw [h2W, Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ hdist_eq u hu v hv,
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦
      sum_not_vertReachable_eq_two_mul_unorderedPairProdSum (G := H.deleteEdge e) hV
  omega

/-- **Rodríguez-Velázquez's Hypertree Wiener Theorem (vertex-indexed edge-pair form).** In a finite
hypertree `H`, the Wiener index equals the sum over all hyperedges `e ∈ E(H)` and all unordered
pairs `{a, b} ⊆ e` of the product of component sizes `((H.deleteEdge e).componentOf a).ncard *
((H.deleteEdge e).componentOf b).ncard`. -/
theorem IsHypertree.wienerIndex_eq_sum_edge_pairs {H : Hypergraph V} (hT : H.IsHypertree)
    (hV : V(H).Finite) :
    H.wienerIndex =
      ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet hV).toFinset.attach,
        unorderedPairProdSum (H.finite_of_mem_edgeSet hV
            ((H.finite_edgeSet_of_finite_vertexSet hV).mem_toFinset.mp e.property)).toFinset
          (fun a ↦ ((H.deleteEdge e.val).componentOf a).ncard) := by
  classical
  have hEfin := H.finite_edgeSet_of_finite_vertexSet hV
  rw [hT.wienerIndex_eq_sum_deleteEdge hV, ← Finset.sum_attach hEfin.toFinset]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have heE : e.val ∈ E(H) := hEfin.mem_toFinset.mp e.property
  have hef : e.val.Finite := H.finite_of_mem_edgeSet hV heE
  have hCfin := (H.deleteEdge e.val).finite_components hV
  obtain ⟨himg, hinj⟩ := hT.deleteEdge_components_eq_image heE
  let eqv : {a // a ∈ hef.toFinset} ≃ {C // C ∈ hCfin.toFinset} :=
    Equiv.ofBijective
      (fun a ↦ ⟨(H.deleteEdge e.val).componentOf a.val,
        hCfin.mem_toFinset.mpr (himg ▸ Set.mem_image_of_mem _ (hef.mem_toFinset.mp a.property))⟩)
      ⟨fun a b hab ↦ Subtype.ext (hinj (hef.mem_toFinset.mp a.property)
          (hef.mem_toFinset.mp b.property)
          (congrArg Subtype.val hab)),
       fun C ↦ by
         obtain ⟨a, ha, haC⟩ := (himg ▸ hCfin.mem_toFinset.mp C.property :
           C.val ∈ (H.deleteEdge e.val).componentOf '' e.val)
         exact ⟨⟨a, hef.mem_toFinset.mpr ha⟩, Subtype.ext haC⟩⟩
  exact (unorderedPairProdSum_congr_equiv eqv fun _ ↦ rfl).symm

end Hypertrees

section NonVacuityWitnesses

private def witnessHypertree : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2}, {2, 3}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private def witnessCycle : Hypergraph (Fin 3) where
  vertexSet := Set.univ
  edgeSet := {{0, 1}, {1, 2}, {0, 2}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma witnessHypertree_isConnected : witnessHypertree.IsConnected := by
  refine ⟨⟨0, Set.mem_univ 0⟩, fun u _ v _ ↦ ?_⟩
  have h2x : ∀ x : Fin 4, witnessHypertree.VertReachable 2 x := fun x ↦ by
    fin_cases x
    · exact VertReachable.of_mem_edgeSet (H := witnessHypertree) (Or.inl rfl) (by simp) (by simp)
    · exact VertReachable.of_mem_edgeSet (H := witnessHypertree) (Or.inl rfl) (by simp) (by simp)
    · exact VertReachable.refl (Set.mem_univ 2)
    · exact VertReachable.of_mem_edgeSet (H := witnessHypertree) (Or.inr rfl) (by simp) (by simp)
  exact (h2x u).symm.trans (h2x v)

private lemma witnessHypertree_isAcyclic : witnessHypertree.IsAcyclic := by
  intro u w hcyc
  cases w with
  | nil _ => simp at hcyc
  | @cons _ v _ e₁ he₁ hu₁ hv₁ huv₁ r =>
    cases r with
    | nil _ => simp at hcyc
    | @cons _ w₂ _ e₂ he₂ hv₂ hw₂ _ q =>
      have hnd := hcyc.2.2
      cases q with
      | cons e₃ he₃ _ _ _ _ =>
        simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
        rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;> rcases he₃ with rfl | rfl
        · exact hnd.1.1 rfl
        · exact hnd.1.1 rfl
        · exact hnd.1.2.1 rfl
        · exact hnd.2.1.1 rfl
        · exact hnd.2.1.1 rfl
        · exact hnd.1.2.1 rfl
        · exact hnd.1.1 rfl
        · exact hnd.1.1 rfl
      | nil _ =>
        simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_singleton] at hnd
        rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
        · exact hnd.1 rfl
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu₁ hv₁ hv₂ hw₂; omega
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu₁ hv₁ hv₂ hw₂; omega
        · exact hnd.1 rfl

private lemma witnessHypertree_dist_table (u v : Fin 4) :
    witnessHypertree.dist u v =
      if u = v then 0
      else if (u = 3 ∧ (v = 0 ∨ v = 1)) ∨ (v = 3 ∧ (u = 0 ∨ u = 1)) then 2
      else 1 := by
  have hconn := witnessHypertree_isConnected
  have h012 : ∀ a b : Fin 4, a ∈ ({0, 1, 2} : Set (Fin 4)) → b ∈ ({0, 1, 2} : Set (Fin 4)) →
      a ≠ b → witnessHypertree.dist a b = 1 := fun a b ha hb hab ↦
    dist_eq_one_iff.mpr ⟨hab, hab, {0, 1, 2}, Or.inl rfl, ha, hb⟩
  have h23 : witnessHypertree.dist 2 3 = 1 :=
    dist_eq_one_iff.mpr ⟨by decide, by decide, {2, 3}, Or.inr rfl, by simp, by simp⟩
  have h32 : witnessHypertree.dist 3 2 = 1 := by rw [witnessHypertree.dist_comm]; exact h23
  have h3_far : ∀ x : Fin 4, x = 0 ∨ x = 1 → witnessHypertree.dist 3 x = 2 := by
    intro x hx
    have hx012 : x ∈ ({0, 1, 2} : Set (Fin 4)) := by rcases hx with rfl | rfl <;> simp
    have h2x : (2 : Fin 4) ≠ x := by rcases hx with rfl | rfl <;> decide
    have h3x : (3 : Fin 4) ≠ x := by rcases hx with rfl | rfl <;> decide
    have hle : witnessHypertree.dist 3 x ≤ 2 :=
      (hconn.dist_triangle (Set.mem_univ 3) (Set.mem_univ 2) (Set.mem_univ x)).trans_eq
        (by rw [h32, h012 2 x (by simp) hx012 h2x])
    have hne1 : witnessHypertree.dist 3 x ≠ 1 :=
      dist_eq_one_iff.not.mpr fun ⟨_, _, e, he, h3, hxe⟩ ↦ by
        rcases he with rfl | rfl <;> rcases hx with rfl | rfl <;> simp at h3 hxe
    have hne0 := (hconn.dist_eq_zero_iff (Set.mem_univ 3) (Set.mem_univ x)).not.mpr h3x
    omega
  fin_cases u <;> fin_cases v
  · simp
  · simpa using h012 0 1 (by simp) (by simp) (by decide)
  · simpa using h012 0 2 (by simp) (by simp) (by decide)
  · simpa [witnessHypertree.dist_comm 0 3] using h3_far 0 (Or.inl rfl)
  · simpa using h012 1 0 (by simp) (by simp) (by decide)
  · simp
  · simpa using h012 1 2 (by simp) (by simp) (by decide)
  · simpa [witnessHypertree.dist_comm 1 3] using h3_far 1 (Or.inr rfl)
  · simpa using h012 2 0 (by simp) (by simp) (by decide)
  · simpa using h012 2 1 (by simp) (by simp) (by decide)
  · simp
  · simpa using h23
  · simpa using h3_far 0 (Or.inl rfl)
  · simpa using h3_far 1 (Or.inr rfl)
  · simpa using h32
  · simp

/-- `[Nontrivial]` positive and negative witnesses for `Hypergraph.IsHypertree` and
`Hypergraph.IsAcyclic`, together with explicit Wiener index computation: the `4`-vertex hypertree
`{{0, 1, 2}, {2, 3}}` has Wiener index `8`, whereas the `3`-cycle `{{0, 1}, {1, 2}, {0, 2}}` is
connected with nonempty hyperedges yet not Berge acyclic. -/
theorem exists_isHypertree_wienerIndex_and_not_isAcyclic :
    (∃ H : Hypergraph (Fin 4), H.IsHypertree ∧ H.wienerIndex = 8) ∧
      ∃ G : Hypergraph (Fin 3), G.IsConnected ∧ G.HasNonemptyEdges ∧ ¬ G.IsAcyclic := by
  refine ⟨⟨witnessHypertree, ⟨witnessHypertree_isConnected,
    hasNonemptyEdges_iff_empty_notMem.mpr fun h ↦ by
      rcases h with h | h <;> exact (Set.insert_nonempty _ _).ne_empty h.symm,
    witnessHypertree_isAcyclic⟩, ?_⟩, ⟨witnessCycle, ?_, ?_, ?_⟩⟩
  · have hV : V(witnessHypertree).Finite := Set.finite_univ
    have h2 := witnessHypertree.two_mul_wienerIndex_eq_sum hV
    have hto : hV.toFinset = (Finset.univ : Finset (Fin 4)) := by ext x; simp [witnessHypertree]
    rw [hto] at h2
    simp_rw [witnessHypertree_dist_table] at h2
    have hsum : (∑ u : Fin 4, ∑ v : Fin 4,
        if u = v then (0 : ℕ)
        else if (u = 3 ∧ (v = 0 ∨ v = 1)) ∨ (v = 3 ∧ (u = 0 ∨ u = 1)) then 2
        else 1) = 16 := by decide
    omega
  · refine ⟨⟨0, Set.mem_univ 0⟩, fun u _ v _ ↦ ?_⟩
    have h0x : ∀ x : Fin 3, witnessCycle.VertReachable 0 x := fun x ↦ by
      fin_cases x
      · exact VertReachable.refl (Set.mem_univ 0)
      · exact VertReachable.of_mem_edgeSet (H := witnessCycle) (Or.inl rfl) (by simp) (by simp)
      · exact VertReachable.of_mem_edgeSet (H := witnessCycle)
          (Or.inr (Or.inr rfl)) (by simp) (by simp)
    exact (h0x u).symm.trans (h0x v)
  · rw [hasNonemptyEdges_iff_empty_notMem]
    rintro (h | h | h) <;> exact (Set.insert_nonempty _ _).ne_empty h.symm
  · intro hA
    let w : witnessCycle.Walk 0 0 :=
      .cons (v := 1) {0, 1} (Or.inl rfl) (by simp) (by simp) (by decide)
        (.cons (v := 2) {1, 2} (Or.inr (Or.inl rfl)) (by simp) (by simp) (by decide)
          (.cons (v := 0) {0, 2} (Or.inr (Or.inr rfl)) (by simp) (by simp) (by decide)
            (.nil (Set.mem_univ 0))))
    have he01_12 : ({0, 1} : Set (Fin 3)) ≠ {1, 2} := fun h ↦ by
      have : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := h ▸ by simp
      simp at this
    have he01_02 : ({0, 1} : Set (Fin 3)) ≠ {0, 2} := fun h ↦ by
      have : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := h ▸ by simp
      simp at this
    have he12_02 : ({1, 2} : Set (Fin 3)) ≠ {0, 2} := fun h ↦ by
      have : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := h ▸ by simp
      simp at this
    have hsupp : w.vertices.tail.Nodup := by
      change ([1, 2, 0] : List (Fin 3)).Nodup
      decide
    have hedges : w.edges.Nodup := by
      change ([({0, 1} : Set (Fin 3)), {1, 2}, {0, 2}]).Nodup
      simp [he01_12, he01_02, he12_02]
    exact hA w ⟨by decide, hsupp, hedges⟩

end NonVacuityWitnesses

end Hypergraph
