module

public import PaperLib.Combinatorics.SimpleGraph.VertexCritical

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import PaperLib.Combinatorics.SimpleGraph.DiracCritical.LeafBlock
import PaperLib.Combinatorics.SimpleGraph.GallaiTree
import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest

/-!
# Leaf-Clique Configurations and Pair-Covered Clique Coloring Extensions

This module establishes a coloring extension lemma across an `(r - 1)`-clique covered on its
low-degree vertices by a two-vertex pair, and the extraction of a leaf-clique reduction
configuration in sparse non-complete `r`-vertex-critical finite simple graphs (`4 ≤ r`).

## Main declarations

- `PaperLib.SimpleGraph.colorable_of_clique_covered_by_pair`: extends a proper `(r - 1)`-coloring
  of `G - w₀` (assigning distinct colors to `x` and `y`) to `G` across an `(r - 1)`-clique whose
  degree-`(r - 1)` subset is covered by `{x, y}`.
- `PaperLib.SimpleGraph.IsLeafCliqueReduction`: predicate bundling a leaf-clique vertex subset
  `B₀` (a clique of order at least `3`), a disjoint high-degree common neighborhood `uB`, and a
  non-adjacent common-neighbor pair `(x, y)`.
- `PaperLib.SimpleGraph.exists_leaf_clique_with_common_nbrs`: extracts a leaf-clique reduction
  configuration from any finite non-complete `r`-vertex-critical graph (`4 ≤ r`) satisfying
  `2 * |E(G)| ≤ (r - 1) * |V| + (r - 4)`.

## References

* Leyou Xu, Bo Zhou, *Proving a conjecture concerning chromatic number, size and least
  eigenvalue*, arXiv:2608.03271 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

variable {V : Type*}

private lemma exists_bij_avoiding_sets [DecidableEq V] {m : ℕ}
    {s₁ s₂ : Finset V} {t : Finset (Fin m)} (hdisj : Disjoint s₁ s₂)
    (hcard : (s₁ ∪ s₂).card = t.card) (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty)
    {ca cb : Fin m} (hcab : ca ≠ cb) :
    ∃ φ : (s₁ ∪ s₂ : Finset V) ≃ t,
      (∀ u : (s₁ ∪ s₂ : Finset V), u.val ∈ s₁ → (φ u).val ≠ ca) ∧
      (∀ u : (s₁ ∪ s₂ : Finset V), u.val ∈ s₂ → (φ u).val ≠ cb) := by
  let S := s₁ ∪ s₂
  have hcard' : Fintype.card S = Fintype.card t := by simp [S, hcard]
  let φ₀ : S ≃ t := Fintype.equivFinOfCardEq hcard' |>.trans (Fintype.equivFin t).symm
  obtain ⟨u₁, hu₁⟩ := hs₁
  obtain ⟨u₂, hu₂⟩ := hs₂
  let w₁ : S := ⟨u₁, Finset.mem_union_left s₂ hu₁⟩
  let w₂ : S := ⟨u₂, Finset.mem_union_right s₁ hu₂⟩
  have hw12 : w₁ ≠ w₂ := fun h ↦ by
    have hu_eq : u₁ = u₂ := Subtype.ext_iff.mp h
    rw [hu_eq] at hu₁
    exact Finset.disjoint_left.mp hdisj hu₁ hu₂
  let φ₁ : S ≃ t :=
    if hca : ca ∈ t then (Equiv.swap (φ₀.symm ⟨ca, hca⟩) w₂).trans φ₀ else φ₀
  have hφ₁_w2 : ∀ hca : ca ∈ t, (φ₁ w₂).val = ca := fun hca ↦ by
    simp only [φ₁, hca, ↓reduceDIte, Equiv.trans_apply, Equiv.swap_apply_right,
      Equiv.apply_symm_apply]
  let φ₂ : S ≃ t :=
    if hcb : cb ∈ t then (Equiv.swap (φ₁.symm ⟨cb, hcb⟩) w₁).trans φ₁ else φ₁
  have hφ₂_w1 : ∀ hcb : cb ∈ t, (φ₂ w₁).val = cb := fun hcb ↦ by
    simp only [φ₂, hcb, ↓reduceDIte, Equiv.trans_apply, Equiv.swap_apply_right,
      Equiv.apply_symm_apply]
  have hφ₂_w2 : ∀ hca : ca ∈ t, (φ₂ w₂).val = ca := fun hca ↦ by
    by_cases hcb : cb ∈ t
    · have hne1 : φ₁.symm ⟨cb, hcb⟩ ≠ w₂ := by
        intro heq
        have h1 : (⟨cb, hcb⟩ : t) = φ₁ w₂ := (Equiv.symm_apply_eq φ₁).mp heq
        exact hcab ((hφ₁_w2 hca).symm.trans (congrArg Subtype.val h1).symm)
      simp only [φ₂, hcb, ↓reduceDIte, Equiv.trans_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hne1.symm hw12.symm]
      exact hφ₁_w2 hca
    · simp only [φ₂, hcb, ↓reduceDIte]
      exact hφ₁_w2 hca
  refine ⟨φ₂, fun u hu heq ↦ ?_, fun u hu heq ↦ ?_⟩
  · have hca : ca ∈ t := heq ▸ (φ₂ u).property
    have huw2 : u = w₂ := φ₂.injective (Subtype.ext (heq.trans (hφ₂_w2 hca).symm))
    have hu_eq : u.val = u₂ := Subtype.ext_iff.mp huw2
    rw [hu_eq] at hu
    exact Finset.disjoint_left.mp hdisj hu hu₂
  · have hcb : cb ∈ t := heq ▸ (φ₂ u).property
    have huw1 : u = w₁ := φ₂.injective (Subtype.ext (heq.trans (hφ₂_w1 hcb).symm))
    have hu_eq : u.val = u₁ := Subtype.ext_iff.mp huw1
    rw [hu_eq] at hu
    exact Finset.disjoint_right.mp hdisj hu hu₁

/-- Extending a proper `(r - 1)`-coloring of `G - w₀` (assigning distinct colors to `x` and `y`)
to `G` across an `(r - 1)`-clique `K'` whose degree-`(r - 1)` subset `K'_S` is covered by
`x` and `y`. -/
lemma colorable_of_clique_covered_by_pair [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    {K' K'_S : Finset V} (hK'cl : G.IsClique (K' : Set V)) (hK'card : K'.card = r - 1)
    (hsub : K'_S ⊆ K') (hdegS : ∀ w ∈ K'_S, G.degree w = r - 1)
    {x y w₀ : V} (hxy : x ≠ y) (hxK' : x ∉ K') (hyK' : y ∉ K')
    (hw₀S : w₀ ∈ K'_S) (hxw₀ : G.Adj x w₀)
    (ψ : (G.induce ({w₀}ᶜ : Set V)).Coloring (Fin (r - 1)))
    (hcab : ψ ⟨x, fun h ↦ hxK' (h ▸ hsub hw₀S)⟩ ≠ ψ ⟨y, fun h ↦ hyK' (h ▸ hsub hw₀S)⟩)
    (hcov : ∀ w ∈ K'_S, G.Adj x w ∨ G.Adj y w)
    (hy_wit : ∃ w ∈ K'_S, G.Adj y w) :
    G.Colorable (r - 1) := by
  classical
  have h1r : 1 ≤ r := by
    have hlt := (ψ ⟨x, fun h ↦ hxK' (h ▸ hsub hw₀S)⟩).isLt
    omega
  have h2r : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 1 := by omega
    rw [hr1, Nat.sub_self, Finset.card_eq_zero] at hK'card
    have hw₀K' := hsub hw₀S
    rw [hK'card] at hw₀K'
    exact Finset.notMem_empty w₀ hw₀K'
  let f₀ : V → Fin (r - 1) := fun v ↦
    if hv : v ≠ w₀ then ψ ⟨v, hv⟩ else ⟨0, by omega⟩
  have hf₀_apply : ∀ (v : V) (hv : v ≠ w₀), f₀ v = ψ ⟨v, hv⟩ :=
    fun v hv ↦ by dsimp only [f₀]; rw [dite_eq_left_of_eq_true (eq_true hv)]
  have hf₀_valid : ∀ u v : V, u ≠ w₀ → v ≠ w₀ → G.Adj u v → f₀ u ≠ f₀ v := by
    intro u v hu hv huv
    rw [hf₀_apply u hu, hf₀_apply v hv]
    exact ψ.valid huv
  have hxne : x ≠ w₀ := fun h ↦ hxK' (h ▸ hsub hw₀S)
  have hyne : y ≠ w₀ := fun h ↦ hyK' (h ▸ hsub hw₀S)
  have hcab' : f₀ x ≠ f₀ y := by
    rw [hf₀_apply x hxne, hf₀_apply y hyne]
    exact hcab
  let S' : Finset V := K' \ K'_S
  have hS'_inj : Set.InjOn f₀ (S' : Set V) := by
    intro u hu v hv heq
    by_contra huv
    have huS := Finset.mem_sdiff.mp hu
    have hvS := Finset.mem_sdiff.mp hv
    exact hf₀_valid u v (fun h ↦ huS.2 (h ▸ hw₀S)) (fun h ↦ hvS.2 (h ▸ hw₀S))
      (hK'cl huS.1 hvS.1 huv) heq
  let used : Finset (Fin (r - 1)) := S'.image f₀
  let avail : Finset (Fin (r - 1)) := Finset.univ \ used
  let K₁ : Finset V := K'_S.filter fun w ↦ G.Adj x w
  let K₂ : Finset V := K'_S.filter fun w ↦ G.Adj y w
  have honly_one : ∀ w ∈ K'_S, ¬ (G.Adj x w ∧ G.Adj y w) := by
    intro w hw ⟨hxw, hyw⟩
    have hsub_nbr : insert x (insert y (K'.erase w)) ⊆ G.neighborFinset w := by
      intro z hz
      rw [mem_neighborFinset]
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact hxw.symm
      · rcases Finset.mem_insert.mp hz1 with rfl | hz2
        · exact hyw.symm
        · exact hK'cl (hsub hw) (Finset.mem_of_mem_erase hz2) (Finset.ne_of_mem_erase hz2).symm
    have hx_nmem : x ∉ insert y (K'.erase w) := by
      simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      exact ⟨hxy, fun _ hx ↦ hxK' hx⟩
    have hy_nmem : y ∉ K'.erase w := fun hy ↦ hyK' (Finset.mem_of_mem_erase hy)
    have hcard_le := Finset.card_le_card hsub_nbr
    rw [Finset.card_insert_of_notMem hx_nmem, Finset.card_insert_of_notMem hy_nmem,
      Finset.card_erase_of_mem (hsub hw), hK'card, card_neighborFinset_eq_degree,
      hdegS w hw] at hcard_le
    omega
  have hdisj : Disjoint K₁ K₂ := by
    rw [Finset.disjoint_filter]
    intro w hw h1 h2
    exact honly_one w hw ⟨h1, h2⟩
  have hunion : K₁ ∪ K₂ = K'_S := by
    ext w
    simp only [K₁, K₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hw ↦ ?_⟩
    rcases hcov w hw with hxw | hyw
    · exact Or.inl ⟨hw, hxw⟩
    · exact Or.inr ⟨hw, hyw⟩
  have hcard_avail : (K₁ ∪ K₂).card = avail.card := by
    have hused_card : used.card = S'.card := Finset.card_image_of_injOn hS'_inj
    have hS'_card : S'.card = (r - 1) - K'_S.card := by
      rw [Finset.card_sdiff_of_subset hsub, hK'card]
    have hused_le : used.card ≤ r - 1 := by omega
    rw [hunion, Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ,
      Fintype.card_fin, hused_card, hS'_card]
    have hle := (Finset.card_le_card hsub).trans_eq hK'card
    omega
  obtain ⟨φ, hφ₁, hφ₂⟩ := exists_bij_avoiding_sets hdisj hcard_avail
    ⟨w₀, Finset.mem_filter.mpr ⟨hw₀S, hxw₀⟩⟩
    (by obtain ⟨w, hw, hyw⟩ := hy_wit; exact ⟨w, Finset.mem_filter.mpr ⟨hw, hyw⟩⟩) hcab'
  have hnbr_out : ∀ w ∈ K'_S, ∀ z ∉ K', G.Adj z w →
      ∀ v ∉ K', G.Adj w v → v = z := by
    intro w hw z hzK' hzw v hvK' hwv
    have hsub_nbr : insert z (K'.erase w) ⊆ G.neighborFinset w := by
      intro u hu
      rw [mem_neighborFinset]
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hzw.symm
      · exact hK'cl (hsub hw) (Finset.mem_of_mem_erase hu') (Finset.ne_of_mem_erase hu').symm
    have hz_nmem : z ∉ K'.erase w := fun hz ↦ hzK' (Finset.mem_of_mem_erase hz)
    have hcard_eq : (insert z (K'.erase w)).card = (G.neighborFinset w).card := by
      rw [Finset.card_insert_of_notMem hz_nmem, Finset.card_erase_of_mem (hsub hw), hK'card,
        card_neighborFinset_eq_degree, hdegS w hw]
      omega
    have heq := Finset.eq_of_subset_of_card_le hsub_nbr hcard_eq.ge
    have hv_mem : v ∈ insert z (K'.erase w) :=
      heq ▸ (mem_neighborFinset G w v).mpr hwv
    rcases Finset.mem_insert.mp hv_mem with rfl | hv'
    · rfl
    · exact False.elim (hvK' (Finset.mem_of_mem_erase hv'))
  let f : V → Fin (r - 1) := fun v ↦
    if hv : v ∈ K'_S then (φ ⟨v, hunion ▸ hv⟩).val else f₀ v
  have hf_in : ∀ (v : V) (hv : v ∈ K'_S), f v = (φ ⟨v, hunion ▸ hv⟩).val :=
    fun v hv ↦ by dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hv)]
  have hf_out : ∀ (v : V) (hv : v ∉ K'_S), f v = f₀ v :=
    fun v hv ↦ by dsimp only [f]; rw [dite_eq_right_of_eq_false (eq_false hv)]
  have hcross : ∀ u v : V, u ∈ K'_S → v ∉ K'_S → G.Adj u v → f u ≠ f v := by
    intro u v hu hv huv
    rw [hf_in u hu, hf_out v hv]
    by_cases hvK' : v ∈ K'
    · intro heq
      have hmem_avail := (φ ⟨u, hunion ▸ hu⟩).property
      rw [heq] at hmem_avail
      exact (Finset.mem_sdiff.mp hmem_avail).2
        (Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hvK', hv⟩, rfl⟩)
    · have hu12 : u ∈ K₁ ∪ K₂ := hunion ▸ hu
      rcases Finset.mem_union.mp hu12 with hu1 | hu2
      · have hvx := hnbr_out u hu x hxK' (Finset.mem_filter.mp hu1).2 v hvK' huv
        rw [hvx]
        exact hφ₁ ⟨u, hu12⟩ hu1
      · have hvy := hnbr_out u hu y hyK' (Finset.mem_filter.mp hu2).2 v hvK' huv
        rw [hvy]
        exact hφ₂ ⟨u, hu12⟩ hu2
  refine ⟨Coloring.mk f ?_⟩
  intro u v huv
  by_cases hu : u ∈ K'_S <;> by_cases hv : v ∈ K'_S
  · rw [hf_in u hu, hf_in v hv]
    intro heq
    exact huv.ne (congrArg Subtype.val (φ.injective (Subtype.ext heq)))
  · exact hcross u v hu hv huv
  · exact (hcross v u hv hu huv.symm).symm
  · rw [hf_out u hu, hf_out v hv]
    exact hf₀_valid u v (fun h ↦ hu (h ▸ hw₀S)) (fun h ↦ hv (h ▸ hw₀S)) huv

private lemma degree_induce_eq_of_neighbors_mem' [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} [Fintype S] (v : S) (h : ∀ w, G.Adj v.val w → w ∈ S) :
    (G.induce S).degree v = G.degree v.val := by
  classical
  refine le_antisymm
    (Finset.card_le_card_of_injOn Subtype.val
      (fun w hw ↦ Finset.mem_coe.mpr
        ((mem_neighborFinset G v.val w.val).mpr ((mem_neighborFinset (G.induce S) v w).mp hw)))
      (fun _ _ _ _ h ↦ Subtype.ext h))
    (Finset.card_le_card_of_injOn (fun w ↦ if hw : w ∈ S then ⟨w, hw⟩ else v) ?_ ?_)
  · intro w hw
    have hadj : G.Adj v.val w := (mem_neighborFinset G v.val w).mp hw
    have hwS : w ∈ S := h w hadj
    simp only [hwS, ↓reduceDIte]
    exact Finset.mem_coe.mpr ((mem_neighborFinset (G.induce S) v ⟨w, hwS⟩).mpr hadj)
  · intro w₁ hw₁ w₂ hw₂ heq
    have hw₁S : w₁ ∈ S := h w₁ ((mem_neighborFinset G v.val w₁).mp hw₁)
    have hw₂S : w₂ ∈ S := h w₂ ((mem_neighborFinset G v.val w₂).mp hw₂)
    simp only [hw₁S, hw₂S, ↓reduceDIte] at heq
    exact congrArg Subtype.val heq

private lemma degree_induce_compl_singleton [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (u : V) (x : ({u}ᶜ : Set V)) :
    (G.induce ({u}ᶜ : Set V)).degree x =
      if G.Adj u x.val then G.degree x.val - 1 else G.degree x.val := by
  let emb : ({u}ᶜ : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : ((G.induce ({u}ᶜ : Set V)).neighborFinset x).map emb =
      (G.neighborFinset x.val).erase u := by
    ext y
    simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, mem_neighborFinset,
      Finset.mem_erase, Subtype.exists]
    exact ⟨fun ⟨_, ha, hxa, h⟩ ↦ h ▸ ⟨ha, hxa⟩, fun ⟨hyu, hxy⟩ ↦ ⟨y, hyu, hxy, rfl⟩⟩
  rw [← card_neighborFinset_eq_degree, ← Finset.card_map emb, hmap]
  by_cases hux : G.Adj u x.val
  · simp only [hux, ↓reduceIte]
    rw [Finset.card_erase_of_mem ((mem_neighborFinset G x.val u).mpr hux.symm),
      card_neighborFinset_eq_degree]
  · simp only [hux, ↓reduceIte]
    rw [Finset.erase_eq_of_notMem (fun h ↦ hux ((mem_neighborFinset G x.val u).mp h).symm),
      card_neighborFinset_eq_degree]

private lemma degree_induce_isBlock_eq_of_not_isCutVertex {H : SimpleGraph V}
    {B : Set V} (hB : H.IsBlock B) {v : V} (hvB : v ∈ B) (hnc : ¬ H.IsCutVertex v) :
    ∀ w : V, H.Adj v w → w ∈ B := by
  intro w hvw
  obtain ⟨C, ⟨hC, hvwC⟩, _⟩ := hvw.existsUnique_isBlock_superset_pair
  obtain ⟨B₀, _, huniq⟩ := (not_isCutVertex_iff_existsUnique_isBlock_mem).mp hnc
  have hBC : B = C := (huniq B ⟨hB, hvB⟩).trans (huniq C ⟨hC, hvwC (by simp)⟩).symm
  exact hBC ▸ hvwC (by simp)

private lemma not_isOddCycle_of_exists_degree_ge_three [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hdeg : ∃ v : V, 3 ≤ H.degree v) : ¬ H.IsOddCycle := by
  rintro ⟨n, hn, _, ⟨e⟩⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨v, hv⟩ := hdeg
  have hreg := cycleGraph_degree_three_le (n := m) (v := e v)
  have heq := e.symm.degree_eq (e v)
  rw [RelIso.symm_apply_apply] at heq
  omega

private lemma isClique_and_four_le_of_isBlock_of_not_isCutVertex [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hgal : H.IsGallaiForest) {B : Set V} [Fintype B] (hB : H.IsBlock B)
    {v : V} (hvB : v ∈ B) (hnc : ¬ H.IsCutVertex v) (hdeg3 : 3 ≤ H.degree v) :
    H.IsClique B ∧ 4 ≤ Fintype.card B := by
  have hdegB : (H.induce B).degree ⟨v, hvB⟩ = H.degree v :=
    degree_induce_eq_of_neighbors_mem' ⟨v, hvB⟩
      (degree_induce_isBlock_eq_of_not_isCutVertex hB hvB hnc)
  have hcl : H.IsClique B := by
    rcases hgal B hB with hcl | hodd
    · exact hcl
    · exact False.elim (not_isOddCycle_of_exists_degree_ge_three
        ⟨⟨v, hvB⟩, hdegB ▸ hdeg3⟩ hodd)
  have hlt_card : (H.induce B).degree ⟨v, hvB⟩ < Fintype.card B :=
    (H.induce B).degree_lt_card_verts ⟨v, hvB⟩
  exact ⟨hcl, by omega⟩

private lemma degree_partition_excess [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hG : G.IsVertexCritical r) (hr : 1 ≤ r) :
    let S : Finset V := Finset.univ.filter fun v ↦ G.degree v = r - 1
    let T : Finset V := Finset.univ.filter fun v ↦ r ≤ G.degree v
    Disjoint S T ∧ S ∪ T = (Finset.univ : Finset V) ∧
      T.card ≤ (∑ u ∈ T, (G.degree u - (r - 1))) ∧
      (r - 1) * Fintype.card V + (∑ u ∈ T, (G.degree u - (r - 1))) = 2 * G.edgeFinset.card := by
  intro S T
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_filter]
    intro v _ h1 h2
    omega
  have hunion : S ∪ T = Finset.univ := by
    ext v
    simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hdeg := hG.sub_one_le_degree v
    omega
  have hle_D : T.card ≤ ∑ u ∈ T, (G.degree u - (r - 1)) := by
    calc T.card = ∑ _ ∈ T, 1 := by simp
      _ ≤ ∑ u ∈ T, (G.degree u - (r - 1)) :=
        Finset.sum_le_sum fun u hu ↦ by
          have := (Finset.mem_filter.mp hu).2
          omega
  have hsum : (r - 1) * Fintype.card V + ∑ u ∈ T, (G.degree u - (r - 1)) =
      2 * G.edgeFinset.card := by
    have hcard_univ : Fintype.card V = S.card + T.card := by
      rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj]
    have h2m : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    rw [← hunion, Finset.sum_union hdisj] at h2m
    have hS : ∑ v ∈ S, G.degree v = (r - 1) * S.card := by
      rw [Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2, Finset.sum_const,
        smul_eq_mul, mul_comm]
    have hT : (r - 1) * T.card + ∑ u ∈ T, (G.degree u - (r - 1)) = ∑ u ∈ T, G.degree u := by
      rw [show (r - 1) * T.card = ∑ _ ∈ T, (r - 1) by simp [mul_comm], ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have := (Finset.mem_filter.mp hu).2
      omega
    rw [hcard_univ, mul_add, ← hS, add_assoc, hT, h2m]
  exact ⟨hdisj, hunion, hle_D, hsum⟩

/-- Predicate bundling a clique `B₀` of cardinality at least `3`, a disjoint high-degree
subset `uB` with `B₀.card + uB.card = r - 1`, and a non-adjacent pair `(x, y)` outside `B₀`
adjacent to every vertex of `B₀`, together with the degree and common-neighbor alternatives
satisfied by a leaf-clique configuration. -/
structure IsLeafCliqueReduction {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) (B₀ uB : Finset V) (x y : V) : Prop where
  /-- The subset `B₀` is a clique in `G`. -/
  isClique : G.IsClique (B₀ : Set V)
  /-- The subset `B₀` has at least three vertices. -/
  three_le_card_clique : 3 ≤ B₀.card
  /-- Together `B₀` and `uB` have cardinality `r - 1`. -/
  card_add_card_eq : B₀.card + uB.card = r - 1
  /-- `B₀` and `uB` are disjoint. -/
  disjoint : Disjoint B₀ uB
  /-- `x` does not belong to `B₀`. -/
  fst_notMem : x ∉ B₀
  /-- `y` does not belong to `B₀`. -/
  snd_notMem : y ∉ B₀
  /-- `x` and `y` are distinct vertices. -/
  ne : x ≠ y
  /-- `x` and `y` are non-adjacent in `G`. -/
  not_adj : ¬ G.Adj x y
  /-- Every vertex of `B₀` has degree `r - 1` in `G`. -/
  degree_clique_eq : ∀ v ∈ B₀, G.degree v = r - 1
  /-- Every vertex of `uB` has degree at least `r` in `G`. -/
  le_degree_high : ∀ u ∈ uB, r ≤ G.degree u
  /-- Every vertex of `B₀` is adjacent to every vertex of `uB`. -/
  adj_clique_high : ∀ v ∈ B₀, ∀ u ∈ uB, G.Adj v u
  /-- Every vertex of `B₀` is adjacent to `x`. -/
  adj_clique_fst : ∀ v ∈ B₀, G.Adj v x
  /-- Every vertex of `B₀` is adjacent to `y`. -/
  adj_clique_snd : ∀ v ∈ B₀, G.Adj v y
  /-- Either `x ∉ uB` and `y ∈ uB`, or both `x, y ∈ uB` with a vertex `c ∉ B₀ ∪ uB` of
  degree `r - 1` adjacent to `x`, `y`, and all of `B₀`. -/
  mem_or_exists_common_vertex : (x ∉ uB ∧ y ∈ uB) ∨
    (∃ c : V, c ∉ B₀ ∧ c ∉ uB ∧ x ∈ uB ∧ y ∈ uB ∧ G.Adj c x ∧ G.Adj c y ∧
      G.degree c = r - 1 ∧ ∀ v ∈ B₀, G.Adj v c)

private lemma exists_bad_component [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hnc : ¬ G.Colorable (r - 1))
    {S T : Finset V} (hunion : S ∪ T = Finset.univ)
    (φ₀ : T → Fin (r - 1)) (hφ₀ : Function.Injective φ₀) :
    let L : V → Finset (Fin (r - 1)) := fun v ↦
      Finset.univ \ ((G.neighborFinset v ∩ T).attach.image fun u ↦
        φ₀ ⟨u.val, (Finset.mem_inter.mp u.property).2⟩)
    ∃ C : (G.induce (S : Set V)).ConnectedComponent,
      ¬ ∃ c : ((G.induce (S : Set V)).induce C.supp).Coloring (Fin (r - 1)),
        ∀ v, c v ∈ L v.val.val := by
  classical
  intro L
  by_contra hnone
  push Not at hnone
  choose c_comp hc_comp using hnone
  have hmem : ∀ v : V, v ∈ S ∨ v ∈ T := fun v ↦
    Finset.mem_union.mp (hunion ▸ Finset.mem_univ v)
  let HS := G.induce (S : Set V)
  let valAt : HS.ConnectedComponent → S → Fin (r - 1) := fun C x ↦
    if hx : x ∈ C.supp then c_comp C ⟨x, hx⟩ else ⟨0, by
      have := (c_comp C ⟨C.nonempty_supp.some, C.nonempty_supp.some_mem⟩).isLt
      omega⟩
  have hvalAt_self : ∀ x : S, valAt (HS.connectedComponentMk x) x =
      c_comp (HS.connectedComponentMk x) ⟨x, rfl⟩ := fun x ↦ by
    dsimp only [valAt]
    split_ifs with hx
    · rfl
    · exact False.elim (hx rfl)
  let f : V → Fin (r - 1) := fun v ↦
    if hv : v ∈ S then
      valAt (HS.connectedComponentMk ⟨v, hv⟩) ⟨v, hv⟩
    else φ₀ ⟨v, (hmem v).resolve_left hv⟩
  have hfS : ∀ (v : V) (hv : v ∈ S),
      f v = c_comp (HS.connectedComponentMk ⟨v, hv⟩) ⟨⟨v, hv⟩, rfl⟩ := fun v hv ↦ by
    dsimp only [f]
    rw [dite_eq_left_of_eq_true (eq_true hv), hvalAt_self]
  have hfT : ∀ (v : V) (hv : v ∉ S), f v = φ₀ ⟨v, (hmem v).resolve_left hv⟩ :=
    fun v hv ↦ by dsimp only [f]; rw [dite_eq_right_of_eq_false (eq_false hv)]
  refine hnc ⟨Coloring.mk f fun {u v} huv ↦ ?_⟩
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · rw [hfS u hu, hfS v hv]
    have hadj_hs : HS.Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
    have hcomp_eq : HS.connectedComponentMk ⟨u, hu⟩ = HS.connectedComponentMk ⟨v, hv⟩ :=
      ConnectedComponent.eq.mpr ⟨Walk.cons hadj_hs Walk.nil⟩
    have hadj_c : (HS.induce (HS.connectedComponentMk ⟨v, hv⟩).supp).Adj
        ⟨⟨u, hu⟩, hcomp_eq⟩ ⟨⟨v, hv⟩, rfl⟩ := huv
    have hvalid := (c_comp (HS.connectedComponentMk ⟨v, hv⟩)).valid hadj_c
    rw [← hvalAt_self ⟨u, hu⟩, hcomp_eq]
    dsimp only [valAt]
    split_ifs with hx
    · exact hvalid
    · exact False.elim (hx hcomp_eq)
  · rw [hfS u hu, hfT v hv]
    have hmem_L := hc_comp (HS.connectedComponentMk ⟨u, hu⟩) ⟨⟨u, hu⟩, rfl⟩
    simp only [L, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, not_exists] at hmem_L
    have hv_mem : v ∈ G.neighborFinset u ∩ T :=
      Finset.mem_inter.mpr ⟨(mem_neighborFinset G u v).mpr huv, (hmem v).resolve_left hv⟩
    intro heq
    exact hmem_L v hv_mem heq.symm
  · rw [hfT u hu, hfS v hv]
    have hmem_L := hc_comp (HS.connectedComponentMk ⟨v, hv⟩) ⟨⟨v, hv⟩, rfl⟩
    simp only [L, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, not_exists] at hmem_L
    have hu_mem : u ∈ G.neighborFinset v ∩ T :=
      Finset.mem_inter.mpr ⟨(mem_neighborFinset G v u).mpr huv.symm, (hmem u).resolve_left hu⟩
    intro heq
    exact hmem_L u hu_mem heq
  · rw [hfT u hu, hfT v hv]
    intro heq
    exact huv.ne (congrArg Subtype.val (hφ₀ heq))

/-- Given a finite non-complete `r`-vertex-critical simple graph `G` with `4 ≤ r` satisfying
`2 * G.edgeFinset.card ≤ (r - 1) * Fintype.card V + (r - 4)`, extracts subsets `B₀, uB` and a
non-adjacent pair `(x, y)` satisfying `IsLeafCliqueReduction G r B₀ uB x y`. -/
lemma exists_leaf_clique_with_common_nbrs [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsVertexCritical r) (hr : 4 ≤ r) (hne : G ≠ ⊤)
    (hbound : 2 * G.edgeFinset.card ≤ (r - 1) * Fintype.card V + (r - 4)) :
    ∃ B₀ uB : Finset V, ∃ x y : V, IsLeafCliqueReduction G r B₀ uB x y := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  obtain ⟨hnc, _⟩ := isVertexCritical_succ_iff_colorable.mp hG
  obtain ⟨hdisj, hunion, hle_D, hsum⟩ := degree_partition_excess hG (by omega)
  simp only [Nat.add_sub_cancel] at hdisj hunion hle_D hsum hbound
  set S : Finset V := Finset.univ.filter fun v ↦ G.degree v = m
  set T : Finset V := Finset.univ.filter fun v ↦ m + 1 ≤ G.degree v
  have hT_card : T.card ≤ m - 3 := by omega
  let eT := Fintype.equivFin T
  let φ₀ : T → Fin m := fun u ↦ ⟨(eT u).val, by
    have hlt : (eT u).val < T.card := by simpa using (eT u).isLt
    omega⟩
  have hφ₀_inj : Function.Injective φ₀ := fun a b hab ↦ by
    have h1 : (eT a).val = (eT b).val := (congrArg Fin.val hab : (φ₀ a).val = (φ₀ b).val)
    exact eT.injective (Fin.ext h1)
  let L : V → Finset (Fin m) := fun v ↦
    Finset.univ \ ((G.neighborFinset v ∩ T).attach.image fun u ↦
      φ₀ ⟨u.val, (Finset.mem_inter.mp u.property).2⟩)
  obtain ⟨C₁, hC₁⟩ := exists_bad_component (r := m + 1) hnc hunion φ₀ hφ₀_inj
  let HS := G.induce (S : Set V)
  let H₁ := HS.induce C₁.supp
  have hH₁_conn : H₁.Connected := by
    have : Nonempty C₁.supp := ⟨⟨C₁.nonempty_supp.some, C₁.nonempty_supp.some_mem⟩⟩
    refine Connected.mk fun a b ↦ ?_
    obtain ⟨p⟩ := ConnectedComponent.eq.mp (a.property.trans b.property.symm)
    exact ⟨p.induce C₁.supp fun z hz ↦
      (ConnectedComponent.eq.mpr ⟨p.takeUntil z hz⟩).symm.trans a.property⟩
  have hH₁_deg : ∀ v : C₁.supp, H₁.degree v = (G.neighborFinset v.val.val ∩ S).card := by
    intro v
    let emb : C₁.supp ↪ V := ⟨fun x ↦ x.val.val, fun a b hab ↦ Subtype.ext (Subtype.ext hab)⟩
    have hmap : (H₁.neighborFinset v).map emb = G.neighborFinset v.val.val ∩ S := by
      ext w
      simp only [Finset.mem_map, emb, mem_neighborFinset, Finset.mem_inter]
      refine ⟨?_, fun ⟨hvw, hwS⟩ ↦ ?_⟩
      · rintro ⟨⟨⟨x, hxS⟩, hxC⟩, hvw, rfl⟩
        exact ⟨hvw, hxS⟩
      · have hadj : HS.Adj v.val ⟨w, hwS⟩ := hvw
        have hcomp : HS.connectedComponentMk ⟨w, hwS⟩ = C₁ :=
          (ConnectedComponent.eq.mpr ⟨Walk.cons hadj.symm Walk.nil⟩).trans v.property
        exact ⟨⟨⟨w, hwS⟩, hcomp⟩, hvw, rfl⟩
    rw [← card_neighborFinset_eq_degree, ← Finset.card_map emb, hmap]
  have hnbr_split : ∀ v ∈ S,
      (G.neighborFinset v ∩ S).card + (G.neighborFinset v ∩ T).card = m := by
    intro v hv
    have hdisj_v : Disjoint (G.neighborFinset v ∩ S) (G.neighborFinset v ∩ T) :=
      Finset.disjoint_left.mpr fun w hw1 hw2 ↦
        Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hw1).2 (Finset.mem_inter.mp hw2).2
    have hunion_v : (G.neighborFinset v ∩ S) ∪ (G.neighborFinset v ∩ T) = G.neighborFinset v := by
      rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_univ]
    rw [← Finset.card_union_of_disjoint hdisj_v, hunion_v, card_neighborFinset_eq_degree]
    exact (Finset.mem_filter.mp hv).2
  have hL_card : ∀ v : C₁.supp, (L v.val.val).card = H₁.degree v := by
    intro v
    have hinj_u : Function.Injective (fun u : (G.neighborFinset v.val.val ∩ T : Finset V) ↦
        φ₀ ⟨u.val, (Finset.mem_inter.mp u.property).2⟩) := fun a b hab ↦
      Subtype.ext (Subtype.mk.inj (hφ₀_inj hab))
    have himg_card : ((G.neighborFinset v.val.val ∩ T).attach.image fun u ↦
        φ₀ ⟨u.val, (Finset.mem_inter.mp u.property).2⟩).card =
            (G.neighborFinset v.val.val ∩ T).card := by
      rw [Finset.card_image_of_injective _ hinj_u, Finset.card_attach]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      himg_card, hH₁_deg v]
    have := hnbr_split v.val.val v.val.property
    omega
  have hH₁_deg_ge : ∀ v : C₁.supp, 3 ≤ H₁.degree v := by
    intro v
    have h1 := hnbr_split v.val.val v.val.property
    have h2 : (G.neighborFinset v.val.val ∩ T).card ≤ T.card :=
      Finset.card_le_card Finset.inter_subset_right
    rw [hH₁_deg v]
    omega
  have hH₁_not_iso : ∀ v : C₁.supp, ¬ H₁.IsIsolated v := by
    intro v hviso
    have hpos : 0 < (H₁.neighborFinset v).card := by
      rw [card_neighborFinset_eq_degree]
      have := hH₁_deg_ge v
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact hviso w ((mem_neighborFinset H₁ v w).mp hw)
  obtain ⟨B₁, hB₁, c', hc'_uniq⟩ := exists_isBlock_forall_isCutVertex_eq hH₁_conn
  obtain ⟨b₀, hb₀⟩ := hB₁.nonempty
  obtain ⟨u₁, hu₁B, u₂, hu₂B, hu12⟩ := hB₁.nontrivial_of_not_isIsolated hb₀ (hH₁_not_iso b₀)
  obtain ⟨v₀, hv₀B, hv₀c'⟩ : ∃ v₀ ∈ B₁, v₀ ≠ c' := by
    by_cases h1 : u₁ = c'
    · exact ⟨u₂, hu₂B, fun h2 ↦ hu12 (h1.trans h2.symm)⟩
    · exact ⟨u₁, hu₁B, h1⟩
  have hH₁_gal : H₁.IsGallaiForest := by
    have hgal_orig : (G.induce {v : V | G.degree v = m}).IsGallaiForest := by
      have h1 := hG.isGallaiForest_induce_degree_eq_sub_one
      rwa [Nat.add_sub_cancel] at h1
    let eS : G.induce {v : V | G.degree v = m} ≃g HS :=
      { toFun := fun x ↦ ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩
        invFun := fun y ↦ ⟨y.val, (Finset.mem_filter.mp y.property).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact isGallaiForest_induce_of_connectedComponent ((eS.isGallaiForest_iff).mp hgal_orig) C₁
  obtain ⟨hB₁_cl, hB₁_card⟩ := isClique_and_four_le_of_isBlock_of_not_isCutVertex
    hH₁_gal hB₁ hv₀B (fun hcut ↦ hv₀c' (hc'_uniq v₀ hv₀B hcut)) (hH₁_deg_ge v₀)
  let B : Finset V := B₁.toFinset.image fun x ↦ x.val.val
  have hB_card : B.card = Fintype.card B₁ := by
    rw [Finset.card_image_of_injective _ (fun a b hab ↦ Subtype.ext (Subtype.ext hab)),
      Set.toFinset_card]
  have hB_sub : B ⊆ S := fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
    exact x.val.property
  have hB_cl : G.IsClique (B : Set V) := fun u hu v hv huv ↦ by
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    exact hB₁_cl (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy)
      (fun h ↦ huv (congrArg (fun z : C₁.supp ↦ z.val.val) h))
  let c : V := if hc' : c' ∈ B₁ then c'.val.val else v₀.val.val
  have hcB : c ∈ B := by
    dsimp only [c]
    split_ifs with hc'
    · exact Finset.mem_image.mpr ⟨c', Set.mem_toFinset.mpr hc', rfl⟩
    · exact Finset.mem_image.mpr ⟨v₀, Set.mem_toFinset.mpr hv₀B, rfl⟩
  let B₀ : Finset V := B.erase c
  have hB₀_card : 3 ≤ B₀.card := by
    rw [Finset.card_erase_of_mem hcB, hB_card]
    omega
  have hB₀_pre : ∀ v ∈ B₀, ∃ v' : C₁.supp, v' ∈ B₁ ∧ v'.val.val = v ∧ ¬ H₁.IsCutVertex v' := by
    intro v hv
    rcases Finset.mem_image.mp (Finset.erase_subset _ _ hv) with ⟨v', hv', rfl⟩
    refine ⟨v', Set.mem_toFinset.mp hv', rfl, fun hcut ↦ ?_⟩
    have heq := hc'_uniq v' (Set.mem_toFinset.mp hv') hcut
    have hc'B : c' ∈ B₁ := heq ▸ Set.mem_toFinset.mp hv'
    apply Finset.ne_of_mem_erase hv
    dsimp only [c]
    rw [dite_eq_left_of_eq_true (eq_true hc'B)]
    exact congrArg (fun z : C₁.supp ↦ z.val.val) heq
  have hB₀_nbrS : ∀ v ∈ B₀, G.neighborFinset v ∩ S = B.erase v := by
    intro v hv
    ext w
    simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_erase]
    refine ⟨fun ⟨hvw, hwS⟩ ↦ ?_, fun ⟨hwv, hwB⟩ ↦
      ⟨hB_cl (Finset.erase_subset _ _ hv) hwB hwv.symm, hB_sub hwB⟩⟩
    obtain ⟨v', hv'B, rfl, hnc_v'⟩ := hB₀_pre v hv
    have hadj : HS.Adj v'.val ⟨w, hwS⟩ := hvw
    have hwC : ⟨w, hwS⟩ ∈ C₁.supp :=
      (ConnectedComponent.eq.mpr ⟨Walk.cons hadj.symm Walk.nil⟩).trans v'.property
    have hwB := degree_induce_isBlock_eq_of_not_isCutVertex hB₁ hv'B hnc_v' ⟨⟨w, hwS⟩, hwC⟩ hadj
    exact ⟨hvw.ne', Finset.mem_image.mpr ⟨_, Set.mem_toFinset.mpr hwB, rfl⟩⟩
  have hB₀_nbrT : ∀ v₁ ∈ B₀, ∀ v₂ ∈ B₀, G.neighborFinset v₁ ∩ T = G.neighborFinset v₂ ∩ T := by
    intro v₁ hv₁ v₂ hv₂
    by_contra hne_T
    have hLne : L v₁ ≠ L v₂ := fun heq ↦ by
      have himg := congrArg (fun s : Finset (Fin m) ↦ Finset.univ \ s) heq
      dsimp only [L] at himg
      rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _),
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] at himg
      apply hne_T
      ext w
      simp only [Finset.mem_inter]
      constructor <;> rintro ⟨hvw, hwT⟩
      · have hm : φ₀ ⟨w, hwT⟩ ∈ Finset.image (fun u : (G.neighborFinset v₁ ∩ T : Finset V) ↦
            φ₀ ⟨u.val, (Finset.mem_inter.mp u.property).2⟩) (G.neighborFinset v₁ ∩ T).attach :=
          Finset.mem_image.mpr ⟨⟨w, Finset.mem_inter.mpr ⟨hvw, hwT⟩⟩, Finset.mem_attach _ _, rfl⟩
        rw [himg] at hm
        rcases Finset.mem_image.mp hm with ⟨⟨u, hu⟩, _, hu_eq⟩
        have hwu : u = w := Subtype.mk.inj (hφ₀_inj hu_eq)
        exact hwu ▸ Finset.mem_inter.mp hu
      · have hm : φ₀ ⟨w, hwT⟩ ∈ Finset.image (fun u : (G.neighborFinset v₂ ∩ T : Finset V) ↦
            φ₀ ⟨u.val, (Finset.mem_inter.mp u.property).2⟩) (G.neighborFinset v₂ ∩ T).attach :=
          Finset.mem_image.mpr ⟨⟨w, Finset.mem_inter.mpr ⟨hvw, hwT⟩⟩, Finset.mem_attach _ _, rfl⟩
        rw [← himg] at hm
        rcases Finset.mem_image.mp hm with ⟨⟨u, hu⟩, _, hu_eq⟩
        have hwu : u = w := Subtype.mk.inj (hφ₀_inj hu_eq)
        exact hwu ▸ Finset.mem_inter.mp hu
    obtain ⟨v₁', hv₁'B, rfl, hnc₁⟩ := hB₀_pre v₁ hv₁
    obtain ⟨v₂', hv₂'B, rfl, _⟩ := hB₀_pre v₂ hv₂
    have hv12 : v₁' ≠ v₂' := fun h ↦ hne_T (by rw [h])
    have hcard_L : (L v₁'.val.val).card = (L v₂'.val.val).card := by
      rw [hL_card v₁', hL_card v₂', hH₁_deg v₁', hH₁_deg v₂', hB₀_nbrS _ hv₁, hB₀_nbrS _ hv₂,
        Finset.card_erase_of_mem (Finset.erase_subset _ _ hv₁),
        Finset.card_erase_of_mem (Finset.erase_subset _ _ hv₂)]
    obtain ⟨col, hcol₁, hcol₂⟩ := Finset.not_subset.mp fun hsub ↦
      hLne (Finset.eq_of_subset_of_card_le hsub hcard_L.ge)
    have hconn' : (H₁.induce ({v₁'}ᶜ : Set C₁.supp)).Connected := by
      have : Nonempty ({v₁'}ᶜ : Set C₁.supp) := ⟨⟨v₂', hv12.symm⟩⟩
      refine Connected.mk fun a b ↦ ?_
      obtain ⟨p, hp⟩ := (hH₁_conn a.val b.val).exists_walk_notMem_support_of_not_isCutVertex
        hnc₁ a.property b.property
      exact ⟨p.induce ({v₁'}ᶜ : Set C₁.supp) fun z hz hzv ↦ hp (hzv ▸ hz)⟩
    let L' : ({v₁'}ᶜ : Set C₁.supp) → Finset (Fin m) :=
      fun x ↦ if H₁.Adj v₁' x.val then (L x.val.val.val).erase col else L x.val.val.val
    have hdeg' : ∀ x : ({v₁'}ᶜ : Set C₁.supp),
        (H₁.induce ({v₁'}ᶜ : Set C₁.supp)).degree x ≤ (L' x).card := by
      intro x
      rw [degree_induce_compl_singleton v₁' x]
      by_cases hux : H₁.Adj v₁' x.val
      · simp only [L', hux, ↓reduceIte]
        have h1 := Finset.pred_card_le_card_erase (s := L x.val.val.val) (a := col)
        have h2 := hL_card x.val
        omega
      · simp only [L', hux, ↓reduceIte, hL_card x.val, le_rfl]
    have hadj12 : H₁.Adj v₁' v₂' := hB₁_cl hv₁'B hv₂'B hv12
    have hlt' : (H₁.induce ({v₁'}ᶜ : Set C₁.supp)).degree ⟨v₂', hv12.symm⟩ <
        (L' ⟨v₂', hv12.symm⟩).card := by
      rw [degree_induce_compl_singleton v₁' ⟨v₂', hv12.symm⟩]
      simp only [L', hadj12, ↓reduceIte, Finset.erase_eq_of_notMem hcol₂, hL_card v₂']
      have hpos : 1 ≤ H₁.degree v₂' :=
        Finset.card_pos.mpr ⟨v₁', (mem_neighborFinset H₁ v₂' v₁').mpr hadj12.symm⟩
      omega
    obtain ⟨c', hc'⟩ := hasListColoring_iff.mp
      (hasListColoring_of_connected_of_exists_degree_lt hconn' hdeg' ⟨⟨v₂', hv12.symm⟩, hlt'⟩)
    refine hC₁ ⟨Coloring.mk (fun x ↦ if hx : x = v₁' then col else c' ⟨x, hx⟩) ?_, fun x ↦ ?_⟩
    · intro a b hab
      by_cases ha : a = v₁' <;> by_cases hb : b = v₁'
      · exact absurd (ha.trans hb.symm) hab.ne
      · simp only [ha, hb, ↓reduceDIte]
        have hCb := hc' ⟨b, hb⟩
        simp only [L', show H₁.Adj v₁' b from ha ▸ hab, ↓reduceIte, Finset.mem_erase] at hCb
        exact hCb.1.symm
      · simp only [ha, hb, ↓reduceDIte]
        have hCa := hc' ⟨a, ha⟩
        simp only [L', show H₁.Adj v₁' a from hb ▸ hab.symm, ↓reduceIte, Finset.mem_erase] at hCa
        exact hCa.1
      · simp only [ha, hb, ↓reduceDIte]
        exact c'.valid hab
    · change (if hx : x = v₁' then col else c' ⟨x, hx⟩) ∈ L x.val.val
      by_cases hx : x = v₁'
      · simp only [hx, ↓reduceDIte]
        exact hcol₁
      · simp only [hx, ↓reduceDIte]
        have hCx := hc' ⟨x, hx⟩
        by_cases hax : H₁.Adj v₁' x
        · simp only [L', hax, ↓reduceIte] at hCx
          exact Finset.mem_of_mem_erase hCx
        · simp only [L', hax, ↓reduceIte] at hCx
          exact hCx
  obtain ⟨v_ref, hv_ref⟩ := Finset.card_pos.mp (by omega : 0 < B₀.card)
  let U_B : Finset V := G.neighborFinset v_ref ∩ T
  have hB₀_U_eq : ∀ v ∈ B₀, G.neighborFinset v ∩ T = U_B := fun v hv ↦ hB₀_nbrT v hv v_ref hv_ref
  have hdisj_BU : Disjoint B₀ U_B := Finset.disjoint_left.mpr fun w hwB hwU ↦
    Finset.disjoint_left.mp hdisj (hB_sub (Finset.erase_subset _ _ hwB)) (Finset.mem_inter.mp hwU).2
  have hBU_card : B₀.card + U_B.card = m := by
    have hv_ref_B := Finset.erase_subset _ _ hv_ref
    have hsp := hnbr_split v_ref (hB_sub hv_ref_B)
    rw [hB₀_nbrS v_ref hv_ref, Finset.card_erase_of_mem hv_ref_B,
      ← Finset.card_erase_of_mem hcB] at hsp
    exact hsp
  have hdegB₀ : ∀ v ∈ B₀, G.degree v = m := fun v hv ↦
    (Finset.mem_filter.mp (hB_sub (Finset.erase_subset _ _ hv))).2
  have hU_T : ∀ u ∈ U_B, m + 1 ≤ G.degree u := fun u hu ↦
    (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
  have hB₀_U : ∀ v ∈ B₀, ∀ u ∈ U_B, G.Adj v u := fun v hv u hu ↦
    (mem_neighborFinset G v u).mp (Finset.mem_inter.mp (hB₀_U_eq v hv ▸ hu)).1
  by_cases hex : ∃ u₀ ∈ U_B, ¬ G.Adj c u₀
  · obtain ⟨u₀, hu₀, hnadj⟩ := hex
    refine ⟨B₀, U_B, c, u₀, {
      isClique := fun u hu v hv huv ↦
        hB_cl (Finset.erase_subset _ _ hu) (Finset.erase_subset _ _ hv) huv
      three_le_card_clique := hB₀_card
      card_add_card_eq := by simpa using hBU_card
      disjoint := hdisj_BU
      fst_notMem := Finset.notMem_erase c B
      snd_notMem := fun hy ↦ Finset.disjoint_right.mp hdisj_BU hu₀ hy
      ne := fun h ↦ Finset.disjoint_left.mp hdisj (hB_sub hcB) (h ▸ (Finset.mem_inter.mp hu₀).2)
      not_adj := hnadj
      degree_clique_eq := by simpa using hdegB₀
      le_degree_high := hU_T
      adj_clique_high := hB₀_U
      adj_clique_fst := fun v hv ↦
        hB_cl (Finset.erase_subset _ _ hv) hcB (Finset.ne_of_mem_erase hv)
      adj_clique_snd := fun v hv ↦ hB₀_U v hv u₀ hu₀
      mem_or_exists_common_vertex := Or.inl ⟨fun hcU ↦
        Finset.disjoint_left.mp hdisj (hB_sub hcB) (Finset.mem_inter.mp hcU).2, hu₀⟩ }⟩
  · push Not at hex
    have hdisj_B_U : Disjoint B U_B := Finset.disjoint_left.mpr fun w hwB hwU ↦
      Finset.disjoint_left.mp hdisj (hB_sub hwB) (Finset.mem_inter.mp hwU).2
    have hBU_union_card : (B ∪ U_B).card = m + 1 := by
      have hBc : B₀.card = B.card - 1 := Finset.card_erase_of_mem hcB
      have hBpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨c, hcB⟩
      rw [Finset.card_union_of_disjoint hdisj_B_U]
      omega
    have hnot_cl : ¬ G.IsClique ((B ∪ U_B : Finset V) : Set V) := fun hcl ↦
      hG.cliqueFree_of_ne_top hne (B ∪ U_B) ⟨hcl, hBU_union_card⟩
    simp only [IsClique, Set.Pairwise, Finset.coe_union, Set.mem_union, Finset.mem_coe] at hnot_cl
    push Not at hnot_cl
    obtain ⟨p, hp, q, hq, hpq, hnadj⟩ := hnot_cl
    have hpU : p ∈ U_B := by
      rcases hp with hpB | hpU
      · exfalso
        rcases hq with hqB | hqU
        · exact hnadj (hB_cl hpB hqB hpq)
        · by_cases hpc : p = c
          · exact hnadj (hpc ▸ hex q hqU)
          · exact hnadj (hB₀_U p (Finset.mem_erase.mpr ⟨hpc, hpB⟩) q hqU)
      · exact hpU
    have hqU : q ∈ U_B := by
      rcases hq with hqB | hqU
      · exfalso
        by_cases hqc : q = c
        · exact hnadj (hqc ▸ (hex p hpU).symm)
        · exact hnadj (hB₀_U q (Finset.mem_erase.mpr ⟨hqc, hqB⟩) p hpU).symm
      · exact hqU
    refine ⟨B₀, U_B, p, q, {
      isClique := fun u hu v hv huv ↦
        hB_cl (Finset.erase_subset _ _ hu) (Finset.erase_subset _ _ hv) huv
      three_le_card_clique := hB₀_card
      card_add_card_eq := by simpa using hBU_card
      disjoint := hdisj_BU
      fst_notMem := fun hx ↦ Finset.disjoint_right.mp hdisj_BU hpU hx
      snd_notMem := fun hy ↦ Finset.disjoint_right.mp hdisj_BU hqU hy
      ne := hpq
      not_adj := hnadj
      degree_clique_eq := by simpa using hdegB₀
      le_degree_high := hU_T
      adj_clique_high := hB₀_U
      adj_clique_fst := fun v hv ↦ hB₀_U v hv p hpU
      adj_clique_snd := fun v hv ↦ hB₀_U v hv q hqU
      mem_or_exists_common_vertex := Or.inr ⟨c, Finset.notMem_erase c B,
        fun hcU ↦ Finset.disjoint_left.mp hdisj (hB_sub hcB) (Finset.mem_inter.mp hcU).2,
        hpU, hqU, hex p hpU, hex q hqU,
        by simpa using (Finset.mem_filter.mp (hB_sub hcB)).2,
        fun v hv ↦ hB_cl (Finset.erase_subset _ _ hv) hcB (Finset.ne_of_mem_erase hv)⟩ }⟩

end PaperLib.SimpleGraph
