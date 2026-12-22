module

public import PaperLib.Combinatorics.GraphCurvature.WeightedRicci
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Tree-Like Edges, Weighted Jost–Liu Bound, and Exact Cycle Curvatures

Tree-like edges (edges contained in no simple cycle of length `3`, `4`, or `5`), the weighted
Jost–Liu lower bound on general edges, the Münch–Wojciechowski exact weighted Lin–Lu–Yau curvature
formula on tree-like and pendant edges, and the exact unweighted Lin–Lu–Yau curvatures of all
cycle graphs `C_n` (`n ≥ 3`).

## Main declarations

* `SimpleGraph.IsTreeLikeEdge`, `SimpleGraph.isTreeLikeEdge_def`,
  `SimpleGraph.isTreeLikeEdge_iff`, `SimpleGraph.isTreeLikeEdge_iff_no_short_cycle`,
  `SimpleGraph.Iso.isTreeLikeEdge_iff`, `SimpleGraph.isTreeLikeEdge_of_isBridge`,
  `SimpleGraph.isTreeLikeEdge_of_isAcyclic`, `SimpleGraph.isTreeLikeEdge_of_degree_eq_one`.
* `SimpleGraph.two_mul_inv_add_inv_sub_two_le_weightedLinLuYau`,
  `SimpleGraph.weightedLinLuYau_of_isTreeLikeEdge`,
  `SimpleGraph.weightedLinLuYau_nonneg_iff_of_isTreeLikeEdge`,
  `SimpleGraph.weightedLinLuYau_eq_zero_iff_of_isTreeLikeEdge`,
  `SimpleGraph.weightedLinLuYau_of_degree_eq_one`,
  `SimpleGraph.weightedLinLuYau_pos_of_degree_eq_one`.
* `SimpleGraph.edgeWeightedLinLuYau_cycleGraph_three`,
  `SimpleGraph.edgeWeightedLinLuYau_cycleGraph_four`,
  `SimpleGraph.edgeWeightedLinLuYau_cycleGraph_five`,
  `SimpleGraph.edgeWeightedLinLuYau_cycleGraph_of_six_le`.

## References

* Qing Xia, *Curvature-Distortion Numbers of Graphs: Nonnegative Lin--Lu--Yau Curvature*,
  arXiv:2609.12125 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace SimpleGraph

section TreeLikeAndCycles

variable {V W : Type*}

/-- An edge `G.Adj x y` is **tree-like** if every simple cycle in `G` traversing `s(x, y)` has
length at least `6` (equivalently, `s(x, y)` lies on no `3`-, `4`-, or `5`-cycle). -/
def IsTreeLikeEdge (G : SimpleGraph V) (x y : V) : Prop :=
  G.Adj x y ∧ ∀ ⦃u : V⦄ (p : G.Walk u u), p.IsCycle → s(x, y) ∈ p.edges → 6 ≤ p.length

lemma isTreeLikeEdge_def (G : SimpleGraph V) (x y : V) :
    G.IsTreeLikeEdge x y =
      (G.Adj x y ∧ ∀ ⦃u : V⦄ (p : G.Walk u u), p.IsCycle → s(x, y) ∈ p.edges → 6 ≤ p.length) := by
  rfl

lemma isTreeLikeEdge_iff (G : SimpleGraph V) (x y : V) :
    G.IsTreeLikeEdge x y ↔
      G.Adj x y ∧ ∀ ⦃u : V⦄ (p : G.Walk u u), p.IsCycle → s(x, y) ∈ p.edges → 6 ≤ p.length :=
  Iff.rfl

lemma IsTreeLikeEdge.adj {G : SimpleGraph V} {x y : V} (h : G.IsTreeLikeEdge x y) :
    G.Adj x y := h.1

lemma IsTreeLikeEdge.symm {G : SimpleGraph V} {x y : V} (h : G.IsTreeLikeEdge x y) :
    G.IsTreeLikeEdge y x := ⟨h.1.symm, fun _ p hp hmem ↦ h.2 p hp (by rwa [Sym2.eq_swap])⟩

lemma isTreeLikeEdge_comm (G : SimpleGraph V) (x y : V) :
    G.IsTreeLikeEdge x y ↔ G.IsTreeLikeEdge y x := ⟨IsTreeLikeEdge.symm, IsTreeLikeEdge.symm⟩

/-- An edge is tree-like if and only if it belongs to no simple cycle of length `3`, `4`, or `5`. -/
theorem isTreeLikeEdge_iff_no_short_cycle (G : SimpleGraph V) (x y : V) :
    G.IsTreeLikeEdge x y ↔
      G.Adj x y ∧ ∀ ⦃u : V⦄ (p : G.Walk u u), p.IsCycle → s(x, y) ∈ p.edges →
        p.length ≠ 3 ∧ p.length ≠ 4 ∧ p.length ≠ 5 :=
  ⟨fun h ↦ ⟨h.1, fun _ p hp hmem ↦ by have := h.2 p hp hmem; omega⟩,
   fun h ↦ ⟨h.1, fun _ p hp hmem ↦ by have := hp.three_le_length; have := h.2 p hp hmem; omega⟩⟩

/-- Graph isomorphisms preserve tree-like edges. -/
theorem Iso.isTreeLikeEdge_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {x y : V} : H.IsTreeLikeEdge (φ x) (φ y) ↔ G.IsTreeLikeEdge x y := by
  refine ⟨fun h ↦ ⟨φ.map_adj_iff.1 h.1, fun _ p hp hmem ↦ ?_⟩,
    fun h ↦ ⟨φ.map_adj_iff.2 h.1, fun _ p hp hmem ↦ ?_⟩⟩
  · simpa [Walk.length_map] using h.2 (p.map φ.toHom) (hp.map φ.injective)
      (by rw [Walk.edges_map, List.mem_map]; exact ⟨s(x, y), hmem, rfl⟩)
  · simpa [Walk.length_map] using h.2 (p.map φ.symm.toHom) (hp.map φ.symm.injective)
      (by rw [Walk.edges_map, List.mem_map]; exact ⟨s(φ x, φ y), hmem, by simp⟩)

/-- Every bridge of `G` is a tree-like edge. -/
theorem isTreeLikeEdge_of_isBridge {G : SimpleGraph V} {x y : V}
    (hxy : G.Adj x y) (hb : G.IsBridge s(x, y)) : G.IsTreeLikeEdge x y :=
  ⟨hxy, fun _ p hp hmem ↦ False.elim ((G.isBridge_iff_forall_cycle_notMem hxy).1 hb p hp hmem)⟩

/-- Every edge of an acyclic graph is tree-like. -/
theorem isTreeLikeEdge_of_isAcyclic {G : SimpleGraph V} (hG : G.IsAcyclic)
    {x y : V} (hxy : G.Adj x y) : G.IsTreeLikeEdge x y :=
  ⟨hxy, fun _ p hp _ ↦ False.elim (hG p hp)⟩

private lemma cycle_two_distinct_neighbors {G : SimpleGraph V} {u x : V}
    {p : G.Walk u u} (hp : p.IsCycle) (hx : x ∈ p.support) :
    ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ G.Adj x v₁ ∧ G.Adj x v₂ ∧ v₁ ∈ p.support ∧ v₂ ∈ p.support := by
  classical
  set q := p.rotate x hx; have hq : q.IsCycle := hp.rotate hx; have hlen : 3 ≤ q.length :=
    hq.three_le_length
  have h1 : G.Adj x (q.getVert 1) := by simpa using q.adj_getVert_succ (by omega : 0 < q.length)
  have h2 : G.Adj x (q.getVert (q.length - 1)) := by
    have ha := q.adj_getVert_succ (by omega : q.length - 1 < q.length)
    rw [show q.length - 1 + 1 = q.length by omega, Walk.getVert_length] at ha; exact ha.symm
  have hne : q.getVert 1 ≠ q.getVert (q.length - 1) := fun heq ↦ by
    have htl : q.support.tail.length = q.length := by simp
    have hi1 : 0 < q.support.tail.length := by omega
    have hi2 : q.length - 2 < q.support.tail.length := by omega
    have hidx := List.nodup_iff_injective_getElem.1 hq.support_nodup
      (a₁ := ⟨0, hi1⟩) (a₂ := ⟨q.length - 2, hi2⟩) (by
        simp only [List.getElem_tail, Walk.support_getElem_eq_getVert,
          show q.length - 2 + 1 = q.length - 1 by omega]; exact heq)
    simp only [Fin.mk.injEq] at hidx; omega
  exact ⟨q.getVert 1, q.getVert (q.length - 1), hne, h1, h2,
    (p.mem_support_rotate_iff x hx).1 (Walk.getVert_mem_support q 1),
    (p.mem_support_rotate_iff x hx).1 (Walk.getVert_mem_support q (q.length - 1))⟩

/-- Any edge incident to a vertex of degree `1` is tree-like. -/
theorem isTreeLikeEdge_of_degree_eq_one {G : SimpleGraph V} [G.LocallyFinite]
    {x y : V} (hdeg : G.degree x = 1) (hxy : G.Adj x y) : G.IsTreeLikeEdge x y := by
  classical
  refine ⟨hxy, fun _ p hp hmem ↦ False.elim ?_⟩
  obtain ⟨v₁, v₂, hne, h1, h2, _, _⟩ :=
    cycle_two_distinct_neighbors hp (Walk.fst_mem_support_of_mem_edges p hmem)
  have h2le : 2 ≤ G.degree x := by
    rw [← G.card_neighborFinset_eq_degree, ← Finset.card_pair hne]
    refine Finset.card_le_card fun z hz ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (G.mem_neighborFinset x _).2 h1
    · exact (G.mem_neighborFinset x _).2 h2
  omega

private lemma normWeightedLaplacian_ge_of_lip {G : SimpleGraph V} [G.LocallyFinite]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) {x y : V} (hxy : G.Adj x y)
    {f : V → ℝ} (hlip : ∀ a b, G.Adj a b → |f a - f b| ≤ 1) (hdiff : f y - f x = 1) :
    2 * G.edgeWeightFun w x y * (G.edgeWeightedDegree w x)⁻¹ - 1 ≤
      G.normWeightedLaplacian w f x := by
  classical
  have hdx := edgeWeightedDegree_pos_of_adj hw hxy
  rw [normWeightedLaplacian_def]
  have hdeg_split : G.edgeWeightedDegree w x = G.edgeWeightFun w x y +
      ∑ z ∈ (G.neighborFinset x).erase y, G.edgeWeightFun w x z := by
    rw [edgeWeightedDegree_def, Finset.add_sum_erase _ _ ((G.mem_neighborFinset x y).2 hxy)]
  have hsum : 2 * G.edgeWeightFun w x y - G.edgeWeightedDegree w x ≤
      ∑ z ∈ G.neighborFinset x, G.edgeWeightFun w x z * (f z - f x) := by
    rw [← Finset.add_sum_erase _ _ ((G.mem_neighborFinset x y).2 hxy), hdiff, mul_one]
    have hge : -(∑ z ∈ (G.neighborFinset x).erase y, G.edgeWeightFun w x z) ≤
        ∑ z ∈ (G.neighborFinset x).erase y, G.edgeWeightFun w x z * (f z - f x) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun z hz ↦ by
        nlinarith [edgeWeightFun_nonneg hw x z, (abs_le.1 (hlip z x ((G.mem_neighborFinset x z).1
          (Finset.mem_of_mem_erase hz)).symm)).1]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hdx.le)
  rw [mul_sub, inv_mul_cancel₀ hdx.ne'] at hmul; linarith

/-- **Weighted Jost–Liu lower bound**: for every edge `G.Adj x y` and every positive edge-set
weight `w`, `2 w_{xy} (1/d_x^w + 1/d_y^w) - 2 ≤ κ_LLY^w(x, y)`. -/
theorem two_mul_inv_add_inv_sub_two_le_weightedLinLuYau {G : SimpleGraph V} [G.LocallyFinite]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) {x y : V} (hxy : G.Adj x y) :
    2 * G.edgeWeightFun w x y * ((G.edgeWeightedDegree w x)⁻¹ + (G.edgeWeightedDegree w y)⁻¹) - 2 ≤
      G.weightedLinLuYau w x y :=
  le_weightedLinLuYau_of_forall_potential hw hxy fun f hlip hdiff ↦ by
    have hLx := normWeightedLaplacian_ge_of_lip hw hxy hlip hdiff
    have hLy := normWeightedLaplacian_ge_of_lip hw hxy.symm (f := -f)
      (fun a b hab ↦ by
        have hneg : (-f) a - (-f) b = -(f a - f b) := by simp only [Pi.neg_apply]; ring
        rw [hneg, abs_neg]; exact hlip a b hab) (by simp; linarith)
    rw [normWeightedLaplacian_neg, G.edgeWeightFun_symm w y x] at hLy; linarith

private lemma no_common_neighbor_of_isTreeLikeEdge {G : SimpleGraph V} {x y z : V}
    (htl : G.IsTreeLikeEdge x y) (hxz : G.Adj x z) (hyz : G.Adj y z) : False := by
  let p : G.Walk x x := Walk.cons htl.1 (Walk.cons hyz (Walk.cons hxz.symm Walk.nil))
  have hp : p.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨by
      rw [Walk.isTrail_def]
      simp [p, htl.1.ne, hxz.ne, hyz.ne, htl.1.ne.symm, hxz.ne.symm],
      by simp [p], by simp [p, hyz.ne, htl.1.ne.symm, hxz.ne.symm]⟩
  have h6 := htl.2 p hp (by simp [p]); simp [p] at h6

private lemma no_adj_neighbors_of_isTreeLikeEdge {G : SimpleGraph V} {x y z₁ z₂ : V}
    (htl : G.IsTreeLikeEdge x y) (hxz₁ : G.Adj x z₁) (hyz₂ : G.Adj y z₂)
    (hz₁y : z₁ ≠ y) (hz₂x : z₂ ≠ x) (hz : G.Adj z₁ z₂) : False := by
  let p : G.Walk x x :=
    Walk.cons htl.1 (Walk.cons hyz₂ (Walk.cons hz.symm (Walk.cons hxz₁.symm Walk.nil)))
  have hp : p.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨by rw [Walk.isTrail_def]; simp [p, htl.1.ne, hxz₁.ne, hyz₂.ne, hz₂x, htl.1.ne.symm,
        hxz₁.ne.symm, hz₁y.symm, hz₂x.symm, hz.ne.symm],
      by simp [p], by simp [p, hyz₂.ne, hz₂x, htl.1.ne.symm, hxz₁.ne.symm, hz₁y.symm, hz.ne.symm]⟩
  have h6 := htl.2 p hp (by simp [p]); simp [p] at h6

private lemma no_length_two_between_neighbors_of_isTreeLikeEdge {G : SimpleGraph V}
    {x y z₁ z₂ u : V} (htl : G.IsTreeLikeEdge x y) (hxz₁ : G.Adj x z₁) (hyz₂ : G.Adj y z₂)
    (hz₁y : z₁ ≠ y) (hz₂x : z₂ ≠ x) (hux : u ≠ x) (huy : u ≠ y)
    (huz₁ : G.Adj u z₁) (huz₂ : G.Adj u z₂) : False := by
  have hz₁z₂ : z₁ ≠ z₂ := fun h ↦ no_common_neighbor_of_isTreeLikeEdge htl hxz₁ (h ▸ hyz₂)
  let p : G.Walk x x := Walk.cons htl.1 (Walk.cons hyz₂ (Walk.cons huz₂.symm
    (Walk.cons huz₁ (Walk.cons hxz₁.symm Walk.nil))))
  have hp : p.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨by rw [Walk.isTrail_def]; simp [p, htl.1.ne, hxz₁.ne, hyz₂.ne, hz₂x, hux, huz₁.ne,
        htl.1.ne.symm, hxz₁.ne.symm, hz₁y.symm, hz₂x.symm, hz₁z₂.symm, hux.symm, huy.symm,
        huz₂.ne.symm],
      by simp [p], by simp [p, hyz₂.ne, hz₂x, hux, huz₁.ne, htl.1.ne.symm, hxz₁.ne.symm,
        hz₁y.symm, hz₁z₂.symm, huy.symm, huz₂.ne.symm]⟩
  have h6 := htl.2 p hp (by simp [p]); simp [p] at h6

/-- **Münch–Wojciechowski tree-like edge formula**: if `s(x, y)` lies on no `3`-, `4`-, or
`5`-cycle of `G`, then for every positive edge-set weight `w`,
`κ_LLY^w(x, y) = 2 w_{xy} ((d_x^w)⁻¹ + (d_y^w)⁻¹) - 2`. -/
theorem weightedLinLuYau_of_isTreeLikeEdge {G : SimpleGraph V} [G.LocallyFinite]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) {x y : V} (htl : G.IsTreeLikeEdge x y) :
    G.weightedLinLuYau w x y =
      2 * G.edgeWeightFun w x y *
        ((G.edgeWeightedDegree w x)⁻¹ + (G.edgeWeightedDegree w y)⁻¹) - 2 := by
  classical
  refine le_antisymm ?_ (two_mul_inv_add_inv_sub_two_le_weightedLinLuYau hw htl.1)
  let f : V → ℝ := fun v ↦
    if v = x then 1 else if v = y then 2 else if G.Adj x v then 0 else if G.Adj y v then 3
    else if ∃ z, G.Adj x z ∧ z ≠ y ∧ G.Adj v z then 1 else 2
  have hfx : f x = 1 := by simp [f]
  have hfy : f y = 2 := by simp [f, htl.1.ne.symm]
  have hf_nx {z : V} (hxz : G.Adj x z) (hzy : z ≠ y) : f z = 0 := by
    simp [f, hxz.ne.symm, hzy, hxz]
  have hf_ny {z : V} (hyz : G.Adj y z) (hzx : z ≠ x) : f z = 3 := by
    have hn : ¬ G.Adj x z := fun hxz ↦ no_common_neighbor_of_isTreeLikeEdge htl hxz hyz
    simp [f, hzx, hyz.ne.symm, hn, hyz]
  have hf_le3 (v : V) : f v ≤ 3 := by dsimp only [f]; split_ifs <;> norm_num
  have hf_lip : ∀ a b, G.Adj a b → |f a - f b| ≤ 1 := by
    have hone (a b : V) (hab : G.Adj a b) : f b - f a ≤ 1 := by
      by_cases hax : a = x
      · subst hax; by_cases hby : b = y
        · subst hby; rw [hfx, hfy]; norm_num
        · rw [hfx, hf_nx hab hby]; norm_num
      · by_cases hay : a = y
        · subst hay; by_cases hbx : b = x
          · subst hbx; rw [hfx, hfy]; norm_num
          · rw [hfy, hf_ny hab hbx]; norm_num
        · by_cases hax_adj : G.Adj x a
          · rw [hf_nx hax_adj hay]
            by_cases hbx : b = x
            · subst hbx; rw [hfx]; norm_num
            · have hby : b ≠ y := fun h ↦
                no_common_neighbor_of_isTreeLikeEdge htl hax_adj (h ▸ hab.symm)
              by_cases hbx_adj : G.Adj x b
              · rw [hf_nx hbx_adj hby]; norm_num
              · have hby_adj : ¬ G.Adj y b := fun h ↦
                  no_adj_neighbors_of_isTreeLikeEdge htl hax_adj h hay hbx hab
                have hex : ∃ z, G.Adj x z ∧ z ≠ y ∧ G.Adj b z := ⟨a, hax_adj, hay, hab.symm⟩
                have : f b = 1 := by simp [f, hbx, hby, hbx_adj, hby_adj, hex]
                rw [this]; norm_num
          · by_cases hay_adj : G.Adj y a
            · rw [hf_ny hay_adj hax]; linarith [hf_le3 b]
            · by_cases ha_ex : ∃ z, G.Adj x z ∧ z ≠ y ∧ G.Adj a z
              · have hfa : f a = 1 := by simp [f, hax, hay, hax_adj, hay_adj, ha_ex]
                obtain ⟨z₁, hxz₁, hz₁y, haz₁⟩ := ha_ex
                have hfb : f b ≤ 2 := by
                  by_cases hbx : b = x
                  · subst hbx; rw [hfx]; norm_num
                  · by_cases hby : b = y
                    · subst hby; rw [hfy]
                    · by_cases hbx_adj : G.Adj x b
                      · rw [hf_nx hbx_adj hby]; norm_num
                      · have hby_adj : ¬ G.Adj y b := fun h ↦
                          no_length_two_between_neighbors_of_isTreeLikeEdge htl hxz₁ h hz₁y hbx
                            hax hay haz₁ hab
                        have hfb' : f b = if ∃ z, G.Adj x z ∧ z ≠ y ∧ G.Adj b z then 1 else 2 := by
                          simp [f, hbx, hby, hbx_adj, hby_adj]
                        rw [hfb']; split_ifs <;> norm_num
                linarith
              · have hfa : f a = 2 := by simp [f, hax, hay, hax_adj, hay_adj, ha_ex]
                linarith [hf_le3 b]
    exact fun a b hab ↦ abs_le.2 ⟨by linarith [hone a b hab], by linarith [hone b a hab.symm]⟩
  refine (weightedLinLuYau_le_of_potential hw htl.1 hf_lip (by rw [hfx, hfy]; norm_num)).trans_eq ?_
  have hdx := (edgeWeightedDegree_pos_of_adj hw htl.1).ne'
  have hdy := (edgeWeightedDegree_pos_of_adj hw htl.1.symm).ne'
  have hLx : G.normWeightedLaplacian w f x =
      2 * G.edgeWeightFun w x y * (G.edgeWeightedDegree w x)⁻¹ - 1 := by
    rw [normWeightedLaplacian_def,
      ← Finset.add_sum_erase _ _ ((G.mem_neighborFinset x y).2 htl.1), hfx, hfy,
      show ∑ z ∈ (G.neighborFinset x).erase y, G.edgeWeightFun w x z * (f z - 1) =
        -(G.edgeWeightedDegree w x - G.edgeWeightFun w x y) by
        rw [edgeWeightedDegree_def, ← Finset.add_sum_erase _ _ ((G.mem_neighborFinset x y).2 htl.1),
          add_sub_cancel_left, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun z hz ↦ by
          rw [hf_nx ((G.mem_neighborFinset x z).1 (Finset.mem_of_mem_erase hz))
            (Finset.ne_of_mem_erase hz)]; ring]
    field_simp [hdx]; ring
  have hLy : G.normWeightedLaplacian w f y =
      1 - 2 * G.edgeWeightFun w x y * (G.edgeWeightedDegree w y)⁻¹ := by
    rw [normWeightedLaplacian_def,
      ← Finset.add_sum_erase _ _ ((G.mem_neighborFinset y x).2 htl.1.symm), hfx, hfy,
      G.edgeWeightFun_symm w y x,
      show ∑ z ∈ (G.neighborFinset y).erase x, G.edgeWeightFun w y z * (f z - 2) =
        G.edgeWeightedDegree w y - G.edgeWeightFun w x y by
        rw [edgeWeightedDegree_def,
          ← Finset.add_sum_erase _ _ ((G.mem_neighborFinset y x).2 htl.1.symm),
          G.edgeWeightFun_symm w y x, add_sub_cancel_left]
        exact Finset.sum_congr rfl fun z hz ↦ by
          rw [hf_ny ((G.mem_neighborFinset y z).1 (Finset.mem_of_mem_erase hz))
            (Finset.ne_of_mem_erase hz)]; ring]
    field_simp [hdy]; ring
  rw [hLx, hLy]; ring

private lemma treeLike_mul_eq {G : SimpleGraph V} [G.LocallyFinite]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) {x y : V} (htl : G.IsTreeLikeEdge x y) :
    G.weightedLinLuYau w x y * (G.edgeWeightedDegree w x * G.edgeWeightedDegree w y) =
      2 * ((G.edgeWeightFun w x y) ^ 2 -
        (G.edgeWeightedDegree w x - G.edgeWeightFun w x y) *
          (G.edgeWeightedDegree w y - G.edgeWeightFun w x y)) := by
  have hdx := (edgeWeightedDegree_pos_of_adj hw htl.1).ne'
  have hdy := (edgeWeightedDegree_pos_of_adj hw htl.1.symm).ne'
  rw [weightedLinLuYau_of_isTreeLikeEdge hw htl]; field_simp [hdx, hdy]; ring

/-- Nonnegativity criterion on a tree-like edge:
`0 ≤ κ_LLY^w(x, y) ↔ (d_x^w - w_{xy})(d_y^w - w_{xy}) ≤ w_{xy}^2`. -/
theorem weightedLinLuYau_nonneg_iff_of_isTreeLikeEdge {G : SimpleGraph V} [G.LocallyFinite]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) {x y : V} (htl : G.IsTreeLikeEdge x y) :
    0 ≤ G.weightedLinLuYau w x y ↔
      (G.edgeWeightedDegree w x - G.edgeWeightFun w x y) *
        (G.edgeWeightedDegree w y - G.edgeWeightFun w x y) ≤ (G.edgeWeightFun w x y) ^ 2 := by
  have hmul := mul_pos (edgeWeightedDegree_pos_of_adj hw htl.1)
    (edgeWeightedDegree_pos_of_adj hw htl.1.symm)
  have heq := treeLike_mul_eq hw htl
  exact ⟨fun h ↦ by linarith [mul_nonneg h hmul.le], fun h ↦ by
    by_contra hlt; push Not at hlt; linarith [mul_neg_of_neg_of_pos hlt hmul]⟩

/-- Zero-curvature criterion on a tree-like edge:
`κ_LLY^w(x, y) = 0 ↔ (d_x^w - w_{xy})(d_y^w - w_{xy}) = w_{xy}^2`. -/
theorem weightedLinLuYau_eq_zero_iff_of_isTreeLikeEdge {G : SimpleGraph V} [G.LocallyFinite]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) {x y : V} (htl : G.IsTreeLikeEdge x y) :
    G.weightedLinLuYau w x y = 0 ↔
      (G.edgeWeightedDegree w x - G.edgeWeightFun w x y) *
        (G.edgeWeightedDegree w y - G.edgeWeightFun w x y) = (G.edgeWeightFun w x y) ^ 2 := by
  have hmul := (mul_pos (edgeWeightedDegree_pos_of_adj hw htl.1)
    (edgeWeightedDegree_pos_of_adj hw htl.1.symm)).ne'
  have heq := treeLike_mul_eq hw htl
  exact ⟨fun h ↦ by rw [h, zero_mul] at heq; linarith,
    fun h ↦ mul_right_cancel₀ hmul (by rw [heq, h, sub_self, mul_zero, zero_mul])⟩

/-- **Pendant-edge formula**: if `x` has degree `1` and `G.Adj x y`, then
`κ_LLY^w(x, y) = 2 w_{xy} / d_y^w`. -/
theorem weightedLinLuYau_of_degree_eq_one {G : SimpleGraph V} [G.LocallyFinite]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) {x y : V}
    (hdeg : G.degree x = 1) (hxy : G.Adj x y) :
    G.weightedLinLuYau w x y = 2 * G.edgeWeightFun w x y / G.edgeWeightedDegree w y := by
  rw [weightedLinLuYau_of_isTreeLikeEdge hw (isTreeLikeEdge_of_degree_eq_one hdeg hxy)]
  have hsing : G.neighborFinset x = {y} := by
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (by rw [G.card_neighborFinset_eq_degree, hdeg])
    have hy : y ∈ ({z} : Finset V) := hz ▸ (G.mem_neighborFinset x y).2 hxy
    rwa [Finset.mem_singleton.1 hy]
  have hdx : G.edgeWeightedDegree w x = G.edgeWeightFun w x y := by
    rw [edgeWeightedDegree_def, hsing, Finset.sum_singleton]
  have hwne := (edgeWeightFun_pos hw hxy).ne'
  have hdy := (edgeWeightedDegree_pos_of_adj hw hxy.symm).ne'
  rw [hdx]; field_simp [hwne, hdy]; ring

/-- Every pendant edge has strictly positive weighted Lin–Lu–Yau curvature. -/
theorem weightedLinLuYau_pos_of_degree_eq_one {G : SimpleGraph V} [G.LocallyFinite]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) {x y : V}
    (hdeg : G.degree x = 1) (hxy : G.Adj x y) : 0 < G.weightedLinLuYau w x y := by
  rw [weightedLinLuYau_of_degree_eq_one hw hdeg hxy]
  exact div_pos (mul_pos two_pos (edgeWeightFun_pos hw hxy))
    (edgeWeightedDegree_pos_of_adj hw hxy.symm)

/-! #### Exact Unweighted Cycle Curvatures -/

private lemma cycleGraph_laplacian_diff {m : ℕ} (x : Fin (m + 3)) (f : Fin (m + 3) → ℝ)
    (hdiff : f (x + 1) - f x = 1) :
    (cycleGraph (m + 3)).normWeightedLaplacian (fun _ ↦ 1) f x -
      (cycleGraph (m + 3)).normWeightedLaplacian (fun _ ↦ 1) f (x + 1) =
    (3 - (f (x + 2) - f (x - 1))) / 2 := by
  have hne (a : Fin (m + 3)) : a - 1 ≠ a + 1 := fun h ↦ by
    have h2 : (2 : Fin (m + 3)) = 0 := by
      have : (a + 1) - (a - 1) = (1 + 1 : Fin (m + 3)) := by abel
      rw [← h, sub_self] at this; exact this.symm
    have hval := congrArg Fin.val h2
    simp [Nat.mod_eq_of_lt (by omega : 2 < m + 3)] at hval
  rw [normWeightedLaplacian_const_one, normWeightedLaplacian_const_one, rwDriftLaplacian_def,
    rwDriftLaplacian_def, cycleGraph_degree_three_le (n := m), cycleGraph_degree_three_le (n := m),
    cycleGraph_neighborFinset (n := m + 1), cycleGraph_neighborFinset (n := m + 1),
    Finset.sum_pair (hne x), Finset.sum_pair (hne (x + 1)),
    show (x + 1) - 1 = x by abel, show (x + 1) + 1 = x + 2 by abel]
  norm_num; linarith

private lemma cycleGraph_edge_symm_reduce {m : ℕ} {c : ℝ}
    (hadd : ∀ x : Fin (m + 3), (cycleGraph (m + 3)).weightedLinLuYau (fun _ ↦ 1) x (x + 1) = c)
    (e : (cycleGraph (m + 3)).edgeSet) :
    (cycleGraph (m + 3)).edgeWeightedLinLuYau (fun _ ↦ 1) e = c := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : (cycleGraph (m + 3)).Adj x y := he
    rw [(cycleGraph (m + 3)).edgeWeightedLinLuYau_mk _ hxy]
    rw [cycleGraph_adj] at hxy
    rcases hxy with h | h
    · have hx : x = y + 1 := (eq_add_of_sub_eq h).trans (add_comm _ _)
      rw [hx, weightedLinLuYau_comm]; exact hadd y
    · have hy : y = x + 1 := (eq_add_of_sub_eq h).trans (add_comm _ _)
      rw [hy]; exact hadd x

/-- On the triangle `cycleGraph 3`, the unweighted Lin–Lu–Yau curvature of every edge is `3 / 2`. -/
theorem edgeWeightedLinLuYau_cycleGraph_three (e : (cycleGraph 3).edgeSet) :
    (cycleGraph 3).edgeWeightedLinLuYau (fun _ ↦ 1) e = 3 / 2 := by
  refine cycleGraph_edge_symm_reduce (m := 0) (fun x ↦ ?_) e
  have hxy : (cycleGraph 3).Adj x (x + 1) := by
    rw [cycleGraph_adj]; right; exact (by decide : ∀ a : Fin 3, (a + 1) - a = 1) x
  have h2eq : x + 2 = x - 1 := (by decide : ∀ a : Fin 3, a + 2 = a - 1) x
  have hw1 := (cycleGraph 3).isPosEdgeSetWeight_const zero_lt_one
  refine le_antisymm ?_ (le_weightedLinLuYau_of_forall_potential hw1 hxy fun f _ hdiff ↦ by
    rw [cycleGraph_laplacian_diff (m := 0) x f hdiff, h2eq]; norm_num)
  let f : Fin 3 → ℝ := fun z ↦ if z = x + 1 then 1 else 0
  have hfx : f x = 0 := by simp [f, (by decide : ∀ a : Fin 3, a ≠ a + 1) x]
  have hfy : f (x + 1) = 1 := by simp [f]
  have hle := weightedLinLuYau_le_of_potential (f := f) hw1 hxy
    (fun _ _ _ ↦ by dsimp only [f]; split_ifs <;> norm_num) (by rw [hfx, hfy]; norm_num)
  rw [cycleGraph_laplacian_diff (m := 0) x f (by rw [hfx, hfy]; norm_num), h2eq] at hle
  linarith

/-- On the `4`-cycle `cycleGraph 4`, the unweighted Lin–Lu–Yau curvature of every edge is `1`. -/
theorem edgeWeightedLinLuYau_cycleGraph_four (e : (cycleGraph 4).edgeSet) :
    (cycleGraph 4).edgeWeightedLinLuYau (fun _ ↦ 1) e = 1 := by
  refine cycleGraph_edge_symm_reduce (m := 1) (fun x ↦ ?_) e
  have hxy : (cycleGraph 4).Adj x (x + 1) := by
    rw [cycleGraph_adj]; right; exact (by decide : ∀ a : Fin 4, (a + 1) - a = 1) x
  have hzx_zy : (cycleGraph 4).Adj (x - 1) (x + 2) := by
    rw [cycleGraph_adj]; left; exact (by decide : ∀ a : Fin 4, (a - 1) - (a + 2) = 1) x
  have hw1 := (cycleGraph 4).isPosEdgeSetWeight_const zero_lt_one
  refine le_antisymm ?_ (le_weightedLinLuYau_of_forall_potential hw1 hxy fun f hlip hdiff ↦ by
    rw [cycleGraph_laplacian_diff (m := 1) x f hdiff]
    linarith [(abs_le.1 (hlip (x + 2) (x - 1) hzx_zy.symm)).2])
  let f : Fin 4 → ℝ := fun z ↦ if z = x + 1 ∨ z = x + 2 then 1 else 0
  have hfx : f x = 0 := by
    have h := (by decide : ∀ a : Fin 4, a ≠ a + 1 ∧ a ≠ a + 2) x; simp [f, h.1, h.2]
  have hfy : f (x + 1) = 1 := by simp [f]
  have hfzx : f (x - 1) = 0 := by
    have h := (by decide : ∀ a : Fin 4, a - 1 ≠ a + 1 ∧ a - 1 ≠ a + 2) x; simp [f, h.1, h.2]
  have hfzy : f (x + 2) = 1 := by simp [f]
  have hle := weightedLinLuYau_le_of_potential (f := f) hw1 hxy
    (fun _ _ _ ↦ by dsimp only [f]; split_ifs <;> norm_num) (by rw [hfx, hfy]; norm_num)
  rw [cycleGraph_laplacian_diff (m := 1) x f (by rw [hfx, hfy]; norm_num), hfzx, hfzy] at hle
  linarith

/-- On the `5`-cycle `cycleGraph 5`, the unweighted Lin–Lu–Yau curvature of every edge is
`1 / 2`. -/
theorem edgeWeightedLinLuYau_cycleGraph_five (e : (cycleGraph 5).edgeSet) :
    (cycleGraph 5).edgeWeightedLinLuYau (fun _ ↦ 1) e = 1 / 2 := by
  refine cycleGraph_edge_symm_reduce (m := 2) (fun x ↦ ?_) e
  have hxy : (cycleGraph 5).Adj x (x + 1) := by
    rw [cycleGraph_adj]; right; exact (by decide : ∀ a : Fin 5, (a + 1) - a = 1) x
  have ha1 : (cycleGraph 5).Adj (x + 2) (x + 3) := by
    rw [cycleGraph_adj]; right; exact (by decide : ∀ a : Fin 5, (a + 3) - (a + 2) = 1) x
  have ha2 : (cycleGraph 5).Adj (x + 3) (x - 1) := by
    rw [cycleGraph_adj]; right; exact (by decide : ∀ a : Fin 5, (a - 1) - (a + 3) = 1) x
  have hw1 := (cycleGraph 5).isPosEdgeSetWeight_const zero_lt_one
  refine le_antisymm ?_ (le_weightedLinLuYau_of_forall_potential hw1 hxy fun f hlip hdiff ↦ by
    rw [cycleGraph_laplacian_diff (m := 2) x f hdiff]
    linarith [(abs_le.1 (hlip (x + 2) (x + 3) ha1)).2, (abs_le.1 (hlip (x + 3) (x - 1) ha2)).2])
  let f : Fin 5 → ℝ := fun z ↦
    if z = x + 2 then 2 else if z = x + 1 ∨ z = x + 3 then 1 else 0
  have hnbr2 : ∀ a v : Fin 5, (cycleGraph 5).Adj (a + 2) v → v = a + 1 ∨ v = a + 3 := by decide
  have hlip : ∀ a b, (cycleGraph 5).Adj a b → |f a - f b| ≤ 1 := fun a b hab ↦ by
    by_cases ha2' : a = x + 2
    · subst ha2'; simp [f, hab.ne.symm, hnbr2 x b hab]; norm_num
    · by_cases hb2' : b = x + 2
      · subst hb2'; simp [f, ha2', hnbr2 x a hab.symm]; norm_num
      · simp only [f, ite_eq_right ha2', ite_eq_right hb2']; split_ifs <;> norm_num
  have hfx : f x = 0 := by
    have h := (by decide : ∀ a : Fin 5, a ≠ a + 2 ∧ a ≠ a + 1 ∧ a ≠ a + 3) x
    simp [f, h.1, h.2.1, h.2.2]
  have hfy : f (x + 1) = 1 := by simp [f, (by decide : ∀ a : Fin 5, a + 1 ≠ a + 2) x]
  have hfzx : f (x - 1) = 0 := by
    have h := (by decide : ∀ a : Fin 5, a - 1 ≠ a + 2 ∧ a - 1 ≠ a + 1 ∧ a - 1 ≠ a + 3) x
    simp [f, h.1, h.2.1, h.2.2]
  have hfzy : f (x + 2) = 2 := by simp [f]
  have hle := weightedLinLuYau_le_of_potential (f := f) hw1 hxy hlip (by rw [hfx, hfy]; norm_num)
  rw [cycleGraph_laplacian_diff (m := 2) x f (by rw [hfx, hfy]; norm_num), hfzx, hfzy] at hle
  linarith

private lemma cycleGraph_cycle_length_ge {m : ℕ} {u : Fin (m + 3)}
    (p : (cycleGraph (m + 3)).Walk u u) (hp : p.IsCycle) : m + 3 ≤ p.length := by
  have hclosed (a b : Fin (m + 3)) (ha : a ∈ p.support) (hab : (cycleGraph (m + 3)).Adj a b) :
      b ∈ p.support := by
    obtain ⟨v₁, v₂, hne, h1, h2, hv₁, hv₂⟩ := cycle_two_distinct_neighbors hp ha
    have hset : (cycleGraph (m + 3)).neighborFinset a = {v₁, v₂} :=
      (Finset.eq_of_subset_of_card_le (fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact ((cycleGraph (m + 3)).mem_neighborFinset a _).2 h1
        · exact ((cycleGraph (m + 3)).mem_neighborFinset a _).2 h2)
        (by rw [Finset.card_pair hne, (cycleGraph (m + 3)).card_neighborFinset_eq_degree,
          cycleGraph_degree_three_le])).symm
    have hb : b ∈ ({v₁, v₂} : Finset (Fin (m + 3))) :=
      hset ▸ ((cycleGraph (m + 3)).mem_neighborFinset a b).2 hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl; exacts [hv₁, hv₂]
  have hall (v : Fin (m + 3)) : v ∈ p.support.tail := by
    have hv_supp : v ∈ p.support := by
      obtain ⟨w⟩ := (preconnected_cycleGraph (n := m + 3)) u v
      have hwalk : ∀ {a b : Fin (m + 3)} (r : (cycleGraph (m + 3)).Walk a b),
          a ∈ p.support → b ∈ p.support := by
        intro a b r; induction r with
        | nil => exact id
        | cons hab _ ih => exact fun ha ↦ ih (hclosed _ _ ha hab)
      exact hwalk w (Walk.start_mem_support p)
    cases p with
    | nil => exact False.elim (hp.ne_nil rfl)
    | cons hadj q =>
      simp only [Walk.support_cons, List.mem_cons, List.tail_cons] at hv_supp ⊢
      rcases hv_supp with rfl | htail
      · exact Walk.end_mem_support q
      · exact htail
  calc
    m + 3 = (Finset.univ : Finset (Fin (m + 3))).card := by simp
    _ ≤ p.support.tail.toFinset.card := Finset.card_le_card fun v _ ↦ List.mem_toFinset.2 (hall v)
    _ ≤ p.support.tail.length := List.toFinset_card_le _
    _ = p.length := by simp

/-- On any cycle graph `cycleGraph n` with `n ≥ 6`, every edge is tree-like and has unweighted
Lin–Lu–Yau curvature `0`. -/
theorem edgeWeightedLinLuYau_cycleGraph_of_six_le {n : ℕ} (hn : 6 ≤ n)
    (e : (cycleGraph n).edgeSet) : (cycleGraph n).edgeWeightedLinLuYau (fun _ ↦ 1) e = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : (cycleGraph (m + 3)).Adj x y := he
    have htl : (cycleGraph (m + 3)).IsTreeLikeEdge x y :=
      ⟨hxy, fun _ p hp _ ↦ le_trans hn (cycleGraph_cycle_length_ge p hp)⟩
    rw [(cycleGraph (m + 3)).edgeWeightedLinLuYau_mk _ hxy, weightedLinLuYau_of_isTreeLikeEdge
      ((cycleGraph (m + 3)).isPosEdgeSetWeight_const zero_lt_one) htl,
      edgeWeightFun_const_one _ hxy, edgeWeightedDegree_const_one,
      edgeWeightedDegree_const_one, cycleGraph_degree_three_le, cycleGraph_degree_three_le]
    norm_num

end TreeLikeAndCycles

end SimpleGraph
