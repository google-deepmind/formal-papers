/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S5bPart1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Defs
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2c
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2d
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S3a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S3c
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S4a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S4b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S4c
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S5a
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Restriction
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S7
import Mathlib.Data.Set.Card

/-!
Part 2 of the 3 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S5b`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S5bPart1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM09
open Set Function Graph PaperLib.GraphMinor PaperLib.GraphMinor.Surface PaperLib.GraphMinor.GM06
universe u v
variable {α : Type u} {β : Type v}
namespace Society
variable (S : Society α β)

/-- A single edge step in `contractGraph G₁ Q a` lifts to a walk in `G₁`. -/
private theorem exists_step_lift_walk {G₁ Q : Graph α β} {a b : α}
    (hQ : IsGraphPathWithEnds G₁ Q a b) {e : β} {x y : α}
    (hlink : (contractGraph G₁ Q a).IsLink e x y) :
    ∃ W : GraphWalk G₁ x y,
      ∀ z ∈ W.support, z = x ∨ z = y ∨ ((x = a ∨ y = a) ∧ z ∈ V(Q)) := by
  rcases hlink with ⟨u, v, huv, hx_eq, hy_eq⟩
  have hW_xu : ∃ W₁ : GraphWalk G₁ x u,
      ∀ z ∈ W₁.support, z = x ∨ (x = a ∧ z ∈ V(Q)) := by
    by_cases huQ : u ∈ V(Q)
    · have hxa : x = a := hx_eq.trans (contractMap_of_mem huQ)
      obtain ⟨W₁, hW₁⟩ := exists_walk_in_Q hQ (hxa ▸ hQ.left_mem) huQ
      exact ⟨W₁, fun z hz => Or.inr ⟨hxa, hW₁ z hz⟩⟩
    · have hxu : x = u := hx_eq.trans (contractMap_of_notMem huQ)
      subst hxu
      exact ⟨.nil huv.left_mem, fun z hz => Or.inl (List.mem_singleton.mp hz)⟩
  have hW_vy : ∃ W₂ : GraphWalk G₁ v y,
      ∀ z ∈ W₂.support, z = y ∨ (y = a ∧ z ∈ V(Q)) := by
    by_cases hvQ : v ∈ V(Q)
    · have hya : y = a := hy_eq.trans (contractMap_of_mem hvQ)
      obtain ⟨W₂, hW₂⟩ := exists_walk_in_Q hQ hvQ (hya ▸ hQ.left_mem)
      exact ⟨W₂, fun z hz => Or.inr ⟨hya, hW₂ z hz⟩⟩
    · have hyv : y = v := hy_eq.trans (contractMap_of_notMem hvQ)
      subst hyv
      exact ⟨.nil huv.right_mem, fun z hz => Or.inl (List.mem_singleton.mp hz)⟩
  obtain ⟨W₁, hW₁⟩ := hW_xu
  obtain ⟨W₂, hW₂⟩ := hW_vy
  let W_uv : GraphWalk G₁ u v := .cons huv (.nil huv.right_mem)
  refine ⟨W₁.append (W_uv.append W₂), fun z hz => ?_⟩
  rw [GraphWalk.mem_support_append] at hz
  rcases hz with hz₁ | hz₂₃
  · rcases hW₁ z hz₁ with rfl | ⟨hxa, hzQ⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨Or.inl hxa, hzQ⟩)
  · rw [GraphWalk.mem_support_append] at hz₂₃
    rcases hz₂₃ with hz_uv | hz₂
    · simp only [W_uv, GraphWalk.support_cons, GraphWalk.support_nil, List.mem_cons] at hz_uv
      rcases hz_uv with hzu | hzv | h_nil
      · subst z
        rcases hW₁ u W₁.end_mem_support with rfl | ⟨hxa, huQ⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨Or.inl hxa, huQ⟩)
      · subst z
        rcases hW₂ v W₂.start_mem_support with rfl | ⟨hya, hvQ⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨Or.inr hya, hvQ⟩)
      · exact (List.not_mem_nil h_nil).elim
    · rcases hW₂ z hz₂ with rfl | ⟨hya, hzQ⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨Or.inr hya, hzQ⟩)

/-- Every walk in `contractGraph G₁ Q a` lifts to a walk in `G₁` with the same endpoints. -/
private theorem exists_lift_walk {G₁ Q : Graph α β} {a b s t : α}
    (hQ : IsGraphPathWithEnds G₁ Q a b)
    (W : GraphWalk (contractGraph G₁ Q a) s t) :
    ∃ W' : GraphWalk G₁ s t,
      ∀ z ∈ W'.support, z ∈ W.support ∨ (a ∈ W.support ∧ z ∈ V(Q)) := by
  induction W with
  | @nil u hu =>
    have hu_G₁ : u ∈ V(G₁) := by
      rcases hu with ⟨hu₁, _⟩ | rfl
      · exact hu₁
      · exact hQ.le.vertexSet_mono hQ.left_mem
    exact ⟨.nil hu_G₁, fun z hz => Or.inl hz⟩
  | @cons x y t e hxy W_rest ih =>
    obtain ⟨W_step, hstep⟩ := exists_step_lift_walk hQ hxy
    obtain ⟨W_tail, htail⟩ := ih
    refine ⟨W_step.append W_tail, fun z hz => ?_⟩
    rw [GraphWalk.mem_support_append] at hz
    rcases hz with hz₁ | hz₂
    · rcases hstep z hz₁ with rfl | rfl | ⟨hxy_a, hzQ⟩
      · exact Or.inl List.mem_cons_self
      · exact Or.inl (List.mem_cons_of_mem x W_rest.start_mem_support)
      · refine Or.inr ⟨?_, hzQ⟩
        rcases hxy_a with rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x W_rest.start_mem_support
    · rcases htail z hz₂ with hz_in | ⟨ha_in, hzQ⟩
      · exact Or.inl (List.mem_cons_of_mem x hz_in)
      · exact Or.inr ⟨List.mem_cons_of_mem x ha_in, hzQ⟩

/-- Every path `M` in `contractGraph G₁ Q a` with ends `s, t` lifts to a path `M'` in `G₁` with
the same ends `s, t` such that `V(M') ⊆ (V(M) \ {a}) ∪ (if a ∈ V(M) then V(Q) else ∅)`. -/
private theorem exists_lift_path_of_contractGraph {G₁ Q M : Graph α β} {a b s t : α}
    (hQ : IsGraphPathWithEnds G₁ Q a b)
    (hM : IsGraphPathWithEnds (contractGraph G₁ Q a) M s t) :
    ∃ M' : Graph α β, IsGraphPathWithEnds G₁ M' s t ∧
      ∀ z ∈ V(M'), (z ∈ V(M) ∧ z ≠ a) ∨ (a ∈ V(M) ∧ z ∈ V(Q)) := by
  obtain ⟨hM_le, W₀, _, hV₀, _⟩ := hM
  obtain ⟨W, hW_supp, _⟩ := W₀.exists_transfer
    (fun _ _ _ _ hl => hl.mono hM_le) (fun _ hx => hM_le.vertexSet_mono (by rw [hV₀]; exact hx))
  obtain ⟨W₁, hW₁⟩ := exists_lift_walk hQ W
  obtain ⟨M', hM'_path, hM'_V, _⟩ := exists_isGraphPathWithEnds_of_walk W₁
  refine ⟨M', hM'_path, fun z hz => ?_⟩
  have hz_W₁ : z ∈ W₁.support := hM'_V hz
  rcases hW₁ z hz_W₁ with hz_W | ⟨ha_W, hzQ⟩
  · have hz_M : z ∈ V(M) := by rw [hV₀, mem_ofPred_eq, ← hW_supp]; exact hz_W
    by_cases hza : z = a
    · subst hza
      exact Or.inr ⟨hz_M, hQ.left_mem⟩
    · exact Or.inl ⟨hz_M, hza⟩
  · have ha_M : a ∈ V(M) := by rw [hV₀, mem_ofPred_eq, ← hW_supp]; exact ha_W
    exact Or.inr ⟨ha_M, hzQ⟩

/-- A tripod `{P₁, P₂, P₃}` of `S'` (where `S'.G = deleteVertices S''.G {a}`) is also a tripod of
`S''` whenever `S''.Ω.bar = S'.Ω.bar ∪ {a}`. -/
private theorem isTripod_of_deleteVertices_singleton {S' S'' : Society α β}
    {P₁ P₂ P₃ : Graph α β} {a : α}
    (hG' : S'.G = deleteVertices S''.G {a})
    (hbar'' : S''.Ω.bar = S'.Ω.bar ∪ {a})
    (htrip : S'.IsTripod P₁ P₂ P₃) :
    S''.IsTripod P₁ P₂ P₃ := by
  have hle : S'.G ≤ S''.G := hG' ▸ deleteVertices_le S''.G {a}
  have ha_not_G' : ∀ z ∈ V(S'.G), z ≠ a := by
    intro z hz
    rw [hG', vertexSet_deleteVertices, mem_sdiff, mem_singleton_iff] at hz
    exact hz.2
  rcases htrip with ⟨u, v, huv, hP₁, hP₂, hP₃, h12, h13, h23,
    s₁, hs₁, s₂, hs₂, s₃, hs₃, t₁, ht₁, t₂, ht₂, t₃, ht₃,
    hX_sub, hY_sub, hcard, L, hdisj_L, hL⟩
  refine ⟨u, v, huv, hP₁.mono hle, hP₂.mono hle, hP₃.mono hle, h12, h13, h23,
    s₁, hs₁, s₂, hs₂, s₃, hs₃,
    t₁, hbar'' ▸ Or.inl ht₁, t₂, hbar'' ▸ Or.inl ht₂, t₃, hbar'' ▸ Or.inl ht₃,
    hX_sub, hY_sub.trans (hbar'' ▸ subset_union_left), hcard, L, hdisj_L, fun i => ?_⟩
  obtain ⟨x, hx, y, hy, hLi⟩ := hL i
  refine ⟨x, hx, y, hy, hLi.1.mono hle, hLi.2.1, ?_⟩
  rw [hbar'', inter_union_distrib_left, hLi.2.2]
  have hdisj_a : V(L i) ∩ {a} = ∅ := by
    ext z
    simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
    intro hzL rfl
    exact ha_not_G' z (hLi.1.le.vertexSet_mono hzL) rfl
  rw [hdisj_a, union_empty]

/-- Deleting a vertex set `X` from a graph separation `(A₁, A₂)` of `G` yields a graph separation
of `deleteVertices G X`. -/
theorem IsGraphSeparation.deleteVertices {G A₁ A₂ : Graph α β}
    (h : IsGraphSeparation G A₁ A₂) (X : Set α) :
    IsGraphSeparation (GM09.deleteVertices G X)
      (GM09.deleteVertices A₁ X) (GM09.deleteVertices A₂ X) := by
  have hle₁ : GM09.deleteVertices A₁ X ≤ GM09.deleteVertices G X := by
    refine ⟨sdiff_le_sdiff_right h.1.vertexSet_mono, fun e x y hxy => ?_⟩
    rw [deleteVertices_isLink] at hxy ⊢
    exact ⟨hxy.1.mono h.1, hxy.2⟩
  have hle₂ : GM09.deleteVertices A₂ X ≤ GM09.deleteVertices G X := by
    refine ⟨sdiff_le_sdiff_right h.2.1.vertexSet_mono, fun e x y hxy => ?_⟩
    rw [deleteVertices_isLink] at hxy ⊢
    exact ⟨hxy.1.mono h.2.1, hxy.2⟩
  have hV : V(GM09.deleteVertices A₁ X) ∪ V(GM09.deleteVertices A₂ X) =
      V(GM09.deleteVertices G X) := by
    simp only [vertexSet_deleteVertices, ← union_sdiff_distrib, h.2.2.1]
  have hE₁_sub : E(GM09.deleteVertices A₁ X) ⊆ E(A₁) :=
    (deleteVertices_le A₁ X).edgeSet_mono
  have hE₂_sub : E(GM09.deleteVertices A₂ X) ⊆ E(A₂) :=
    (deleteVertices_le A₂ X).edgeSet_mono
  have hE : E(GM09.deleteVertices A₁ X) ∪ E(GM09.deleteVertices A₂ X) =
      E(GM09.deleteVertices G X) := by
    apply Subset.antisymm
    · exact union_subset hle₁.edgeSet_mono hle₂.edgeSet_mono
    · intro e he
      obtain ⟨x, y, hxy⟩ := (GM09.deleteVertices G X).exists_isLink_of_mem_edgeSet he
      rw [deleteVertices_isLink] at hxy
      rcases h.2.2.2.1 ▸ hxy.1.edge_mem with he₁ | he₂
      · left
        exact ((deleteVertices_isLink A₁ X).mpr
          ⟨(h.1.isLink_iff he₁).mpr hxy.1, hxy.2⟩).edge_mem
      · right
        exact ((deleteVertices_isLink A₂ X).mpr
          ⟨(h.2.1.isLink_iff he₂).mpr hxy.1, hxy.2⟩).edge_mem
  exact ⟨hle₁, hle₂, hV, hE, h.2.2.2.2.mono hE₁_sub hE₂_sub⟩

private theorem deleteVertices_eq_self_of_notMem {G : Graph α β} {a : α} (ha : a ∉ V(G)) :
    deleteVertices G {a} = G := by
  refine (Compatible.of_le_le (deleteVertices_le G {a}) le_rfl).ext ?_ ?_
  · ext z
    simp only [vertexSet_deleteVertices, mem_sdiff, mem_singleton_iff, and_iff_left_iff_imp]
    rintro hz rfl
    exact ha hz
  · apply Subset.antisymm (deleteVertices_le G {a}).edgeSet_mono
    intro e he
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    exact ((deleteVertices_isLink G {a}).mpr ⟨hxy,
      fun h => ha (mem_singleton_iff.mp h ▸ hxy.left_mem),
      fun h => ha (mem_singleton_iff.mp h ▸ hxy.right_mem)⟩).edge_mem

/-- **Graph Minors IX, (5.4)** (page 54):
"Let $(G, \Omega)$ be internally 4-connected. Let $Q$ be a separating $\Omega$-path with ends
$a, b$ and with no internal vertex in $\bar{\Omega}$, and let $(G_1, G_2)$ be a separation
of $G$ such that $V(G_1 \cap G_2) = V(Q)$, $\Omega(a, b) \subseteq V(G_1)$ and $\Omega(b, a)
\subseteq V(G_2)$. Let $G' = G \setminus V(G_2)$, let $\Omega' = \Omega \mid V(G')$, and let
$\Omega_1 = \Omega \mid V(G_1)$. If $(G', \Omega')$ has a tripod then $(G_1, \Omega_1)$ has
a cross." -/
theorem theorem_5_4_proof (hconn : S.IsInternallyKConnected 4)
    {Q G₁ G₂ : Graph α β} {a b : α}
    (hQ : S.IsOmegaPathWithEnds Q a b)
    (_hsep_Q : S.IsSeparatingOmegaPath Q)
    (_hno_int : Disjoint (pathInternalVerts S.G Q) S.Ω.bar)
    (hsep_G : IsGraphSeparation S.G G₁ G₂)
    (hinter_G : V(G₁) ∩ V(G₂) = V(Q))
    (hQ_G₁ : Q ≤ G₁)
    (_hint_G₁ : S.Ω.interval a b ⊆ V(G₁))
    (_hint_G₂ : S.Ω.interval b a ⊆ V(G₂))
    {S' S₁ : Society α β}
    (hG' : S'.G = deleteVertices S.G V(G₂))
    (hΩ' : S.Ω.IsRestriction V(deleteVertices S.G V(G₂)) S'.Ω)
    (hG₁ : S₁.G = G₁)
    (hΩ₁ : S.Ω.IsRestriction V(G₁) S₁.Ω)
    (htripod : ∃ P₁ P₂ P₃ : Graph α β, S'.IsTripod P₁ P₂ P₃) :
    ∃ M₁ M₂ : Graph α β, S₁.IsCross M₁ M₂ := by
  have hQ_path_G₁ : IsGraphPathWithEnds G₁ Q a b := hQ.1.of_le hQ_G₁
  let G'' := contractGraph G₁ Q a
  have hVG''_sub : V(G'') ⊆ V(S.G) := by
    rintro z (⟨hz₁, _⟩ | rfl)
    · exact hsep_G.1.vertexSet_mono hz₁
    · exact hQ.1.le.vertexSet_mono hQ.1.left_mem
  have hVG''_fin : V(G'').Finite := S.finite_V.subset hVG''_sub
  have hEG''_fin : E(G'').Finite := S.finite_E.subset hsep_G.1.edgeSet_mono
  have hG'_eq : S'.G = deleteVertices G'' {a} := by
    rw [hG', deleteVertices_eq_of_isGraphSeparation hsep_G hinter_G,
      deleteVertices_contractGraph hQ.1.left_mem]
  have hS'_bar_sub_G₁ : S'.Ω.bar ⊆ S₁.Ω.bar := by
    rw [hΩ'.1, hΩ₁.1]
    rintro z ⟨hz_bar, hz_del⟩
    rw [vertexSet_deleteVertices, ← hsep_G.2.2.1] at hz_del
    exact ⟨hz_bar, hz_del.1.resolve_right hz_del.2⟩
  have ha_bar₁ : a ∈ S₁.Ω.bar := by
    rw [hΩ₁.1]
    exact ⟨hQ.2.2.1, hQ_G₁.vertexSet_mono hQ.1.left_mem⟩
  have hsub_bar₁ : S'.Ω.bar ∪ {a} ⊆ S₁.Ω.bar :=
    union_subset hS'_bar_sub_G₁ (singleton_subset_iff.mpr ha_bar₁)
  obtain ⟨Ω'', hrest''⟩ := S₁.Ω.exists_isRestriction (S'.Ω.bar ∪ {a})
  have hbar'' : Ω''.bar = S'.Ω.bar ∪ {a} := by
    rw [hrest''.1, inter_eq_right.mpr hsub_bar₁]
  have hbar''_sub : Ω''.bar ⊆ V(G'') := by
    rw [hbar'']
    refine union_subset ?_ subset_union_right
    have hsub : S'.Ω.bar ⊆ V(S'.G) := S'.bar_subset
    rw [hG'_eq, vertexSet_deleteVertices] at hsub
    exact hsub.trans sdiff_subset
  let S'' : Society α β := Society.mk G'' Ω'' hVG''_fin hEG''_fin hbar''_sub
  by_cases hcr'' : ∃ M₁ M₂ : Graph α β, S''.IsCross M₁ M₂
  · -- Case 1: `(G'', Ω'')` has a cross `{M₁, M₂}`; lift it to a cross in `(G₁, Ω₁)`.
    rcases hcr'' with ⟨M₁, M₂, hdisj_M, s₁, t₁, s₂, t₂, hM₁, hM₂, hcr_ends⟩
    obtain ⟨M₁', hM₁'_path, hM₁'_V⟩ := exists_lift_path_of_contractGraph hQ_path_G₁ hM₁.1
    obtain ⟨M₂', hM₂'_path, hM₂'_V⟩ := exists_lift_path_of_contractGraph hQ_path_G₁ hM₂.1
    have hdisj_M' : Disjoint V(M₁') V(M₂') := by
      rw [disjoint_left]
      intro z hz₁ hz₂
      rcases hM₁'_V z hz₁ with ⟨hzM₁, hza⟩ | ⟨haM₁, hzQ⟩ <;>
        rcases hM₂'_V z hz₂ with ⟨hzM₂, hza'⟩ | ⟨haM₂, hzQ'⟩
      · exact disjoint_left.mp hdisj_M hzM₁ hzM₂
      · have hz_G'' : z ∈ V(G'') := hM₁.1.le.vertexSet_mono hzM₁
        rcases hz_G'' with ⟨_, hz_notQ⟩ | rfl
        · exact hz_notQ hzQ'
        · exact hza rfl
      · have hz_G'' : z ∈ V(G'') := hM₂.1.le.vertexSet_mono hzM₂
        rcases hz_G'' with ⟨_, hz_notQ⟩ | rfl
        · exact hz_notQ hzQ
        · exact hza' rfl
      · exact disjoint_left.mp hdisj_M haM₁ haM₂
    have hs₁_bar₁ : s₁ ∈ S₁.Ω.bar := hsub_bar₁ (hbar'' ▸ hM₁.2.2.1)
    have ht₁_bar₁ : t₁ ∈ S₁.Ω.bar := hsub_bar₁ (hbar'' ▸ hM₁.2.2.2)
    have hs₂_bar₁ : s₂ ∈ S₁.Ω.bar := hsub_bar₁ (hbar'' ▸ hM₂.2.2.1)
    have ht₂_bar₁ : t₂ ∈ S₁.Ω.bar := hsub_bar₁ (hbar'' ▸ hM₂.2.2.2)
    have hcr₁_ends : S₁.Ω.Crosses s₁ t₁ s₂ t₂ :=
      (hrest''.crosses_iff.mp hcr_ends).2.2.2.2
    exact ⟨M₁', M₂', hdisj_M', s₁, t₁, s₂, t₂,
      ⟨hG₁ ▸ hM₁'_path, hM₁.2.1, hs₁_bar₁, ht₁_bar₁⟩,
      ⟨hG₁ ▸ hM₂'_path, hM₂.2.1, hs₂_bar₁, ht₂_bar₁⟩, hcr₁_ends⟩
  · -- Case 2: `(G'', Ω'')` has no cross; apply (2.3) to get an internal 3-separation of `S''`.
    exfalso
    rcases htripod with ⟨P₁, P₂, P₃, htrip'⟩
    have htrip'' : S''.IsTripod P₁ P₂ P₃ :=
      isTripod_of_deleteVertices_singleton hG'_eq hbar'' htrip'
    obtain ⟨G''₁, G''₂, hint_sep'', hP_le_G''₁⟩ := (theorem_2_3_proof S'' htrip'').resolve_left
        hcr''
    have hsep'' : IsGraphSeparation G'' G''₁ G''₂ := hint_sep''.1.1.1
    have hbar_G''₂ : Ω''.bar ⊆ V(G''₂) := hint_sep''.1.1.2
    have hcard_inter'' : (V(G''₁) ∩ V(G''₂)).ncard ≤ 3 := hint_sep''.1.2.1
    have hV''₂_add_2 : V(G''₂).ncard + 2 ≤ V(G'').ncard := hint_sep''.2
    -- Show `a ∉ V(G''₁)` using the tripod `{P₁, P₂, P₃}` in `S'`.
    let J₁ := deleteVertices G''₁ {a}
    let J₂ := deleteVertices G''₂ {a}
    have hsep_J : IsGraphSeparation S'.G J₁ J₂ :=
      hG'_eq ▸ IsGraphSeparation.deleteVertices hsep'' {a}
    rcases htrip' with ⟨u, v, _, hP₁, hP₂, hP₃, h12, h13, h23,
      s₁, hs₁, s₂, hs₂, s₃, hs₃, t₁, _, t₂, _, t₃, _, hred₃⟩
    have hs12 : s₁ ≠ s₂ := fun h => hs₁.2 (by
      have : s₁ ∈ V(P₁) ∩ V(P₂) := ⟨hs₁.1, h ▸ hs₂.1⟩; rwa [h12] at this)
    have hs13 : s₁ ≠ s₃ := fun h => hs₁.2 (by
      have : s₁ ∈ V(P₁) ∩ V(P₃) := ⟨hs₁.1, h ▸ hs₃.1⟩; rwa [h13] at this)
    have hs23 : s₂ ≠ s₃ := fun h => hs₂.2 (by
      have : s₂ ∈ V(P₂) ∩ V(P₃) := ⟨hs₂.1, h ▸ hs₃.1⟩; rwa [h23] at this)
    have hcard_s : ({s₁, s₂, s₃} : Set α).ncard = 3 := by
      rw [ncard_insert_of_notMem (by simp [hs12, hs13]), ncard_pair hs23]
    have ha_not_S' : ∀ z ∈ V(S'.G), z ≠ a := by
      intro z hz
      rw [hG'_eq, vertexSet_deleteVertices, mem_sdiff, mem_singleton_iff] at hz
      exact hz.2
    have hX_J₁ : V(P₁) ∪ V(P₂) ∪ V(P₃) ⊆ V(J₁) := by
      intro z hz
      have hz_G''₁ : z ∈ V(G''₁) := by
        apply hP_le_G''₁.vertexSet_mono
        simpa [vertexSet_subgraphUnion] using hz
      have hz_S' : z ∈ V(S'.G) := by
        rcases hz with (hz₁ | hz₂) | hz₃
        · exact hP₁.le.vertexSet_mono hz₁
        · exact hP₂.le.vertexSet_mono hz₂
        · exact hP₃.le.vertexSet_mono hz₃
      exact ⟨hz_G''₁, ha_not_S' z hz_S'⟩
    have hbar'_J₂ : S'.Ω.bar ⊆ V(J₂) := fun z hz =>
      ⟨hbar_G''₂ (hbar'' ▸ Or.inl hz), ha_not_S' z (S'.bar_subset hz)⟩
    rcases hred₃ with ⟨hX'_sub, hY'_sub, _, L, hdisj_L, hL⟩
    have hJ_inter_ge : 3 ≤ (V(J₁) ∩ V(J₂)).ncard := by
      have hmeet : ∀ i, ∃ z, z ∈ V(L i) ∧ z ∈ V(J₁) ∩ V(J₂) := by
        intro i
        obtain ⟨x, hx, y, hy, hLi⟩ := hL i
        exact exists_mem_inter_of_isGraphPathWithEnds hsep_J hLi.1
          (hX_J₁ (hX'_sub hx)) (hbar'_J₂ (hY'_sub hy))
      choose z hzL hz_inter using hmeet
      have hz_inj : Function.Injective z := fun i j hij => by
        by_contra hne
        exact disjoint_left.mp (hdisj_L hne) (hzL i) (hij ▸ hzL j)
      have hfin_J : (V(J₁) ∩ V(J₂)).Finite :=
        S'.finite_V.subset (inter_subset_left.trans hsep_J.1.vertexSet_mono)
      have hle := ncard_le_ncard (range_subset_iff.mpr hz_inter) hfin_J
      rw [ncard_range_of_injective hz_inj, Nat.card_eq_fintype_card, Fintype.card_fin,
        hcard_s] at hle
      exact hle
    have hJ_inter_eq : V(J₁) ∩ V(J₂) = (V(G''₁) ∩ V(G''₂)) \ {a} := by
      ext w
      simp only [J₁, J₂, vertexSet_deleteVertices, mem_inter_iff, mem_sdiff, mem_singleton_iff]
      tauto
    have ha_not_G''₁ : a ∉ V(G''₁) := by
      intro ha_G''₁
      have ha_inter : a ∈ V(G''₁) ∩ V(G''₂) := ⟨ha_G''₁, hbar_G''₂ (hbar'' ▸ Or.inr rfl)⟩
      have hfin_inter : (V(G''₁) ∩ V(G''₂)).Finite :=
        hVG''_fin.subset (inter_subset_left.trans hsep''.1.vertexSet_mono)
      have hdiff := ncard_sdiff_singleton_add_one ha_inter hfin_inter
      rw [← hJ_inter_eq] at hdiff
      omega
    have hG''₁_eq_J₁ : G''₁ = J₁ := (deleteVertices_eq_self_of_notMem ha_not_G''₁).symm
    have hG''₁_le_S' : G''₁ ≤ S'.G := hG''₁_eq_J₁ ▸ hsep_J.1
    have hG''₁_le_G : G''₁ ≤ S.G :=
      hG''₁_le_S'.trans (hG' ▸ deleteVertices_le S.G V(G₂))
    have hdisj_G''₁_G₂ : Disjoint V(G''₁) V(G₂) := by
      rw [disjoint_left]
      intro z hz₁ hz₂
      have hz_S' : z ∈ V(S'.G) := hG''₁_le_S'.vertexSet_mono hz₁
      rw [hG', vertexSet_deleteVertices] at hz_S'
      exact hz_S'.2 hz₂
    -- Construct `G2_star` on `(V(G''₂) \ {a}) ∪ V(G₂)` and `E(G''₂) ∪ E(G₂)`.
    let G2_star : Graph α β :=
      (S.G.induce ((V(G''₂) \ {a}) ∪ V(G₂))).restrict (E(G''₂) ∪ E(G₂))
    have hV_star_sub : (V(G''₂) \ {a}) ∪ V(G₂) ⊆ V(S.G) := by
      rintro z (⟨hz₂, _⟩ | hz₂)
      · exact hVG''_sub ( hsep''.2.1.vertexSet_mono hz₂ )
      · exact hsep_G.2.1.vertexSet_mono hz₂
    have hG2_star_le : G2_star ≤ S.G := restrict_le.trans (S.G.induce_le hV_star_sub)
    have hV_star : V(G2_star) = (V(G''₂) \ {a}) ∪ V(G₂) := rfl
    have hE_star : E(G2_star) = E(G''₂) ∪ E(G₂) := by
      unfold G2_star
      rw [edgeSet_restrict, inter_eq_right]
      rintro e (he₂'' | he₂)
      · obtain ⟨x', y', hx'y'⟩ := G''₂.exists_isLink_of_mem_edgeSet he₂''
        have hx'y'_G'' : G''.IsLink e x' y' := hx'y'.mono hsep''.2.1
        rcases hx'y'_G'' with ⟨u, v, huv, rfl, rfl⟩
        have hu_mem : u ∈ (V(G''₂) \ {a}) ∪ V(G₂) := by
          by_cases huQ : u ∈ V(Q)
          · exact Or.inr ((hinter_G ▸ huQ).2)
          · rw [contractMap_of_notMem huQ] at hx'y'
            exact Or.inl ⟨hx'y'.left_mem, fun h => huQ (h ▸ hQ.1.left_mem)⟩
        have hv_mem : v ∈ (V(G''₂) \ {a}) ∪ V(G₂) := by
          by_cases hvQ : v ∈ V(Q)
          · exact Or.inr ((hinter_G ▸ hvQ).2)
          · rw [contractMap_of_notMem hvQ] at hx'y'
            exact Or.inl ⟨hx'y'.right_mem, fun h => hvQ (h ▸ hQ.1.left_mem)⟩
        exact ⟨u, v, huv.mono hsep_G.1, hu_mem, hv_mem⟩
      · obtain ⟨u, v, huv⟩ := G₂.exists_isLink_of_mem_edgeSet he₂
        exact ⟨u, v, huv.mono hsep_G.2.1, Or.inr huv.left_mem, Or.inr huv.right_mem⟩
    have hsep_star : IsGraphSeparation S.G G''₁ G2_star := by
      refine ⟨hG''₁_le_G, hG2_star_le, ?_, ?_, ?_⟩
      · apply Subset.antisymm
        · exact union_subset hG''₁_le_G.vertexSet_mono hG2_star_le.vertexSet_mono
        · intro z hz
          by_cases hz₂ : z ∈ V(G₂)
          · exact Or.inr (Or.inr hz₂)
          · have hz_S' : z ∈ V(S'.G) := by
              rw [hG', vertexSet_deleteVertices]; exact ⟨hz, hz₂⟩
            have hz_G'' : z ∈ V(G'') ∧ z ≠ a := by
              rwa [hG'_eq, vertexSet_deleteVertices] at hz_S'
            rcases hsep''.2.2.1 ▸ hz_G''.1 with hz₁'' | hz₂''
            · exact Or.inl hz₁''
            · exact Or.inr (Or.inl ⟨hz₂'', hz_G''.2⟩)
      · rw [hE_star, ← union_assoc]
        have hE_G''₁ : E(G''₁) ∪ E(G''₂) = E(G₁) := hsep''.2.2.2.1
        rw [hE_G''₁, hsep_G.2.2.2.1]
      · rw [hE_star, disjoint_union_right]
        refine ⟨hsep''.2.2.2.2, ?_⟩
        have hE₁_sub : E(G''₁) ⊆ E(G₁) := hsep''.1.edgeSet_mono
        exact hsep_G.2.2.2.2.mono_left hE₁_sub
    have hbar_star : S.Ω.bar ⊆ V(G2_star) := by
      intro z hz
      by_cases hz₂ : z ∈ V(G₂)
      · exact Or.inr hz₂
      · have hz_S'_bar : z ∈ S'.Ω.bar := by
          rw [hΩ'.1, vertexSet_deleteVertices]; exact ⟨hz, S.bar_subset hz, hz₂⟩
        have hz_S' : z ∈ V(S'.G) := S'.bar_subset hz_S'_bar
        exact Or.inl ⟨hbar_G''₂ (hbar'' ▸ Or.inl hz_S'_bar), ha_not_S' z hz_S'⟩
    have hinter_star : V(G''₁) ∩ V(G2_star) = V(G''₁) ∩ V(G''₂) := by
      ext z
      simp only [hV_star, mem_inter_iff, mem_union, mem_sdiff, mem_singleton_iff]
      constructor
      · rintro ⟨hz₁, ⟨hz₂, _⟩ | hzG₂⟩
        · exact ⟨hz₁, hz₂⟩
        · exact (disjoint_left.mp hdisj_G''₁_G₂ hz₁ hzG₂).elim
      · rintro ⟨hz₁, hz₂⟩
        exact ⟨hz₁, Or.inl ⟨hz₂, fun h => ha_not_G''₁ (h ▸ hz₁)⟩⟩
    have hcard_star : (V(G''₁) ∩ V(G2_star)).ncard ≤ 3 := hinter_star ▸ hcard_inter''
    have hV_star_add_2 : V(G2_star).ncard + 2 ≤ V(S.G).ncard := by
      have hfin₁'' : V(G''₁).Finite := hVG''_fin.subset hsep''.1.vertexSet_mono
      have hfin₂'' : V(G''₂).Finite := hVG''_fin.subset hsep''.2.1.vertexSet_mono
      have hfin_star : V(G2_star).Finite := S.finite_V.subset hG2_star_le.vertexSet_mono
      have hun'' := ncard_union_add_ncard_inter V(G''₁) V(G''₂) hfin₁'' hfin₂''
      rw [hsep''.2.2.1] at hun''
      have hun_star := ncard_union_add_ncard_inter V(G''₁) V(G2_star) hfin₁'' hfin_star
      rw [hsep_star.2.2.1, hinter_star] at hun_star
      omega
    have hV_star_ne : V(G2_star) ≠ V(S.G) := by
      intro heq
      rw [heq] at hV_star_add_2
      omega
    have hint_sep_G : S.IsInternalKSeparation 3 G''₁ G2_star :=
      ⟨⟨⟨hsep_star, hbar_star⟩, hcard_star, hV_star_ne⟩, hV_star_add_2⟩
    exact hconn 3 (by omega) G''₁ G2_star hint_sep_G

/-! ## Proof of (5.5): Combining (5.2), (5.3), and (5.4) -/

/-- Dropping `a 0` and `b 0` from `(List.ofFn a).reverse ++ List.ofFn b` preserves
`IsClockwiseSeq`. -/
private theorem isClockwiseSeq_succ_ofFn {m : ℕ} {a b : Fin (m + 1) → α}
    (hcw : S.Ω.IsClockwiseSeq ((List.ofFn a).reverse ++ List.ofFn b)) :
    S.Ω.IsClockwiseSeq
      ((List.ofFn (fun i : Fin m => a i.succ)).reverse ++
        List.ofFn (fun i : Fin m => b i.succ)) := by
  let L := (List.ofFn a).reverse ++ List.ofFn b
  let a' : Fin m → α := fun i => a i.succ
  let b' : Fin m → α := fun i => b i.succ
  let M := (List.ofFn a').reverse ++ List.ofFn b'
  have hlen_L : L.length = (m + 1) + (m + 1) := by simp [L]; omega
  have hlen_M : M.length = m + m := by simp [M]
  let pos (i : ℕ) : ℕ := if i < m then i else i + 2
  have hsub : CyclicPerm.IsBoundedSubseq L M 0 L.length := by
    refine ⟨Nat.zero_le _, pos, fun i hi => ?_, fun i j hij hj => ?_⟩
    · have hi' : i < m + m := hlen_M ▸ hi
      by_cases him : i < m
      · have hpos_lt : pos i < L.length := by simp [pos, him, hlen_L]; omega
        refine ⟨hpos_lt, Nat.zero_le _, hpos_lt, ?_⟩
        have hM_i : M[i]'hi = a ⟨m - i, by omega⟩ := by
          dsimp [M]
          rw [List.getElem_append_left (by simp; omega), List.getElem_reverse]
          simp only [List.length_ofFn, List.getElem_ofFn, a', Fin.succ]
          congr 1; ext; dsimp; omega
        have hL_i : L[pos i]'hpos_lt = a ⟨m - i, by omega⟩ := by
          dsimp [L]
          rw [List.getElem_append_left (by simp [pos, him]; omega), List.getElem_reverse]
          simp only [List.length_ofFn, List.getElem_ofFn, pos, him, ↓reduceIte]
          rfl
        exact hM_i.trans hL_i.symm
      · have hpos_lt : pos i < L.length := by simp [pos, him, hlen_L]; omega
        refine ⟨hpos_lt, Nat.zero_le _, hpos_lt, ?_⟩
        have hM_i : M[i]'hi = b ⟨i - m + 1, by omega⟩ := by
          dsimp [M]
          rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_reverse, List.length_ofFn, List.getElem_ofFn, b', Fin.succ]
        have hL_i : L[pos i]'hpos_lt = b ⟨i - m + 1, by omega⟩ := by
          dsimp [L]
          rw [List.getElem_append_right (by simp [pos, him]; omega)]
          simp only [List.length_reverse, List.length_ofFn, List.getElem_ofFn, pos, him, ↓reduceIte]
          congr 1; ext; dsimp; omega
        exact hM_i.trans hL_i.symm
    · rw [hlen_M] at hj
      dsimp [pos]
      split_ifs <;> omega
  exact hcw.of_isBoundedSubseq hsub

/-- If `(List.ofFn a).reverse ++ List.ofFn b` is clockwise in `S.Ω` and `0 < j`, then in `S₀.Ω`
we have `r ∈ S₀.Ω.interval (a j) (b j)`,
`S₀.Ω.interval (a j) (b j) = S.Ω.interval (a j) (b j) ∪ {r}`, and
`S₀.Ω.interval (b j) (a j) = S.Ω.interval (b j) (a j)`. -/
private theorem mem_interval_r_of_clockwise {S₀ : Society α β} {m : ℕ}
    {a b : Fin (m + 1) → α} {r : α}
    (hbar₀ : S₀.Ω.bar = S.Ω.bar ∪ {r})
    (hrest₀ : S₀.Ω.IsRestriction S.Ω.bar S.Ω)
    (hab_empty : S.Ω.interval (a 0) (b 0) = ∅)
    (hcw_arb : S₀.Ω.IsClockwise3 (a 0) r (b 0))
    (hcw : S.Ω.IsClockwiseSeq ((List.ofFn a).reverse ++ List.ofFn b))
    {j : Fin (m + 1)} (hj : (0 : Fin (m + 1)) < j) :
    r ∈ S₀.Ω.interval (a j) (b j) ∧
      S₀.Ω.interval (a j) (b j) = S.Ω.interval (a j) (b j) ∪ {r} ∧
      S₀.Ω.interval (b j) (a j) = S.Ω.interval (b j) (a j) := by
  obtain ⟨h₀_ab, _, _, _, _⟩ :=
    S.Ω.extension_intervals hbar₀ hrest₀ hab_empty hcw_arb
  obtain ⟨ha0_j, hb0_j, _, haj_b0a0, hbj_b0a0⟩ :=
    S.Ω.mem_intervals_of_isClockwiseSeq_ofFn hcw hj
  have haj_bar : a j ∈ S.Ω.bar := haj_b0a0.1.1
  have hbj_bar : b j ∈ S.Ω.bar := hbj_b0a0.1.1
  have hr_a0b0 : r ∈ S₀.Ω.interval (a 0) (b 0) := by rw [h₀_ab]; rfl
  -- Also `a 0 ∈ S.Ω.interval (a j) (b 0)`.
  have ha0_ajb0 : a 0 ∈ S.Ω.interval (a j) (b 0) := by
    let L := (List.ofFn a).reverse ++ List.ofFn b
    have hj_lt : j.val < m + 1 := j.isLt
    have h1 : m - j.val < m := by omega
    have h2 : m < m + 1 := by omega
    have hlen_rev : (List.ofFn a).reverse.length = m + 1 := by simp
    have hlen_L : L.length = (m + 1) + (m + 1) := by simp [L]; omega
    have h3 : m + 1 < L.length := by omega
    have h := S.Ω.mem_interval_of_lt hcw h1 h2 h3
    have hL1 : L[m - j.val]'(by omega) = a j := by
      dsimp [L]
      rw [List.getElem_append_left (by omega), List.getElem_reverse]
      simp only [List.length_ofFn, List.getElem_ofFn]
      congr 1; ext; dsimp; omega
    have hL2 : L[m]'(by omega) = a 0 := by
      dsimp [L]
      rw [List.getElem_append_left (by omega), List.getElem_reverse]
      simp only [List.length_ofFn, List.getElem_ofFn]
      congr 1; ext; dsimp; omega
    have hL3 : L[m + 1]'h3 = b 0 := by
      dsimp [L]
      rw [List.getElem_append_right (by omega)]
      simp only [List.length_reverse, List.length_ofFn, List.getElem_ofFn]
      congr 1; ext; dsimp; omega
    rwa [hL1, hL2, hL3] at h
  have ha0_ajb0' : a 0 ∈ S₀.Ω.interval (a j) (b 0) :=
    ⟨⟨hbar₀ ▸ Or.inl ha0_ajb0.1.1, ha0_ajb0.1.2⟩, (hrest₀.isClockwise3_iff.mp ha0_ajb0.2).2.2.2⟩
  have hb0_ajbj' : b 0 ∈ S₀.Ω.interval (a j) (b j) :=
    ⟨⟨hbar₀ ▸ Or.inl hb0_j.1.1, hb0_j.1.2⟩, (hrest₀.isClockwise3_iff.mp hb0_j.2).2.2.2⟩
  have hr_ajb0 : r ∈ S₀.Ω.interval (a j) (b 0) :=
    S₀.Ω.interval_subset_interval_right ha0_ajb0' hr_a0b0
  have hr_ajbj : r ∈ S₀.Ω.interval (a j) (b j) :=
    S₀.Ω.interval_subset_interval_left hb0_ajbj' hr_ajb0
  have hr_not_bja : r ∉ S₀.Ω.interval (b j) (a j) :=
    disjoint_left.mp (S₀.Ω.disjoint_interval_swap (a j) (b j)) hr_ajbj
  have h_inter_ab := hrest₀.interval_eq haj_bar hbj_bar
  have h_inter_ba := hrest₀.interval_eq hbj_bar haj_bar
  refine ⟨hr_ajbj, ?_, ?_⟩
  · ext z
    simp only [mem_union, mem_singleton_iff]
    constructor
    · intro hz
      have hz_bar : z ∈ S.Ω.bar ∪ {r} := hbar₀ ▸ hz.1.1
      rcases hz_bar with hzS | rfl
      · left; rw [h_inter_ab]; exact ⟨hz, hzS⟩
      · exact Or.inr rfl
    · rintro (hz | rfl)
      · rw [h_inter_ab] at hz; exact hz.1
      · exact hr_ajbj
  · ext z
    constructor
    · intro hz
      have hz_bar : z ∈ S.Ω.bar ∪ {r} := hbar₀ ▸ hz.1.1
      rcases hz_bar with hzS | rfl
      · rw [h_inter_ba]; exact ⟨hz, hzS⟩
      · exact (hr_not_bja hz).elim
    · intro hz
      rw [h_inter_ba] at hz; exact hz.1

/-- **Graph Minors IX, (5.5), Claim (1)** (page 54):
"$Q_2, \dots, Q_{p+5}$ are separating $\Omega_0$-paths of $(G, \Omega_0)$." -/
theorem lemma_5_5_claim_1 {S₀ : Society α β} {m : ℕ}
    {Q : Fin (m + 1) → Graph α β} {a b : Fin (m + 1) → α} {r : α}
    (hG₀ : S₀.G = S.G)
    (hbar₀ : S₀.Ω.bar = S.Ω.bar ∪ {r})
    (hrest₀ : S₀.Ω.IsRestriction S.Ω.bar S.Ω)
    (hab_empty : S.Ω.interval (a 0) (b 0) = ∅)
    (hcw_arb : S₀.Ω.IsClockwise3 (a 0) r (b 0))
    (hr_Q0 : r ∈ V(Q 0) \ {a 0, b 0})
    (hno_int0 : Disjoint (pathInternalVerts S.G (Q 0)) S.Ω.bar)
    (hdisj_Q : Pairwise (fun i j => Disjoint V(Q i) V(Q j)))
    (hends_Q : ∀ i, S.IsOmegaPathWithEnds (Q i) (a i) (b i))
    (hsep_Q : ∀ i, S.IsSeparatingOmegaPath (Q i))
    (hcw : S.Ω.IsClockwiseSeq ((List.ofFn a).reverse ++ List.ofFn b))
    (j : Fin (m + 1)) (hj : (0 : Fin (m + 1)) < j) :
    S₀.IsSeparatingOmegaPath (Q j) := by
  have hQj_ends : S.IsOmegaPathWithEnds (Q j) (a j) (b j) := hends_Q j
  have hQj_ends₀ : S₀.IsOmegaPathWithEnds (Q j) (a j) (b j) :=
    ⟨hG₀ ▸ hQj_ends.1, hQj_ends.2.1, hbar₀ ▸ Or.inl hQj_ends.2.2.1,
      hbar₀ ▸ Or.inl hQj_ends.2.2.2⟩
  refine ⟨⟨a j, b j, hQj_ends₀⟩, ?_⟩
  rintro ⟨P, hdisj_PQj, s, t, a', b', hP₀, hQj₀', hcr₀⟩
  have hQj_S' : S.IsOmegaPathWithEnds (Q j) a' b' := by
    refine ⟨hG₀ ▸ hQj₀'.1, hQj₀'.2.1, ?_, ?_⟩
    · rcases (hG₀ ▸ hQj₀'.1).ends_eq hQj_ends.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hQj_ends.2.2.1
      · exact hQj_ends.2.2.2
    · rcases (hG₀ ▸ hQj₀'.1).ends_eq hQj_ends.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hQj_ends.2.2.2
      · exact hQj_ends.2.2.1
  have hcr₀_ajbj : S₀.Ω.Crosses s t (a j) (b j) := by
    rcases hQj_ends.ends_eq S hQj_S' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcr₀
    · exact hcr₀.swap_right
  obtain ⟨hr_ajbj, _, h₀_bja⟩ :=
    S.mem_interval_r_of_clockwise hbar₀ hrest₀ hab_empty hcw_arb hcw hj
  obtain ⟨ha0_ajbj, hb0_ajbj, _, _, _⟩ := S.Ω.mem_intervals_of_isClockwiseSeq_ofFn hcw hj
  -- Helper when one end of `P` is `r` and the other end `t'` is in `S₀.Ω.bar`.
  have h_from_r : ∀ {t' : α}, S₀.IsOmegaPathWithEnds P r t' →
      S₀.Ω.Crosses r t' (a j) (b j) → False := by
    intro t' hP_rt' hcr_rt'
    have ht'_bja : t' ∈ S.Ω.interval (b j) (a j) := by
      rcases S₀.Ω.crosses_iff_interval.mp hcr_rt'.symm with ⟨_, ht'⟩ | ⟨_, hr_ba⟩
      · rwa [← h₀_bja]
      · exact (disjoint_left.mp (S₀.Ω.disjoint_interval_swap (a j) (b j)) hr_ajbj hr_ba).elim
    have ht'_not_Q0 : t' ∉ V(Q 0) := by
      intro ht'_Q0
      have ht'_ab0 : t' = a 0 ∨ t' = b 0 := by
        by_contra hnot
        have hint : t' ∈ pathInternalVerts S.G (Q 0) := by
          rw [(hends_Q 0).1.pathInternalVerts_eq]
          exact ⟨ht'_Q0, hnot⟩
        exact disjoint_left.mp hno_int0 hint ht'_bja.1.1
      rcases ht'_ab0 with rfl | rfl
      · exact disjoint_left.mp (S.Ω.disjoint_interval_swap (a j) (b j)) ha0_ajbj ht'_bja
      · exact disjoint_left.mp (S.Ω.disjoint_interval_swap (a j) (b j)) hb0_ajbj ht'_bja
    have hP_G : IsGraphPathWithEnds S.G P t' r := (hG₀ ▸ hP_rt'.1).symm
    obtain ⟨t'', ht''_eq, x, hx_Q0, R₁, hR₁_P, hR₁_ft⟩ :=
      hP_G.exists_isFromToPathWithEnds (X := {t'}) (Y := V(Q 0)) rfl hr_Q0.1
    rw [mem_singleton_iff] at ht''_eq
    subst t''
    obtain ⟨R₂, hR₂_Q0, _, hR₂_G⟩ := (hends_Q 0).1.exists_subpath hx_Q0 (hends_Q 0).1.left_mem
    have hinter_R₁R₂ : V(R₁) ∩ V(R₂) = {x} := by
      ext z
      simp only [mem_inter_iff, mem_singleton_iff]
      refine ⟨fun ⟨hz₁, hz₂⟩ => ?_, fun h => h ▸ ⟨hR₁_ft.1.right_mem, hR₂_G.left_mem⟩⟩
      have : z ∈ V(R₁) ∩ V(Q 0) := ⟨hz₁, hR₂_Q0.vertexSet_mono hz₂⟩
      rwa [hR₁_ft.2.2, mem_singleton_iff] at this
    let P' := subgraphUnion S.G R₁ R₂
    have hP'_G : IsGraphPathWithEnds S.G P' t' (a 0) := hR₁_ft.1.subgraphUnion hR₂_G hinter_R₁R₂
    have ht'_ne_a0 : t' ≠ a 0 := fun h =>
      disjoint_left.mp (S.Ω.disjoint_interval_swap (a j) (b j)) ha0_ajbj (h ▸ ht'_bja)
    have hP'_omega : S.IsOmegaPathWithEnds P' t' (a 0) :=
      ⟨hP'_G, ht'_ne_a0, ht'_bja.1.1, (hends_Q 0).2.2.1⟩
    have hdisj_Q0Qj : Disjoint V(Q 0) V(Q j) := hdisj_Q (ne_of_lt hj)
    have hdisj_P'Qj : Disjoint V(P') V(Q j) := by
      rw [disjoint_left]
      rintro z (hz₁ | hz₂) hzQj
      · exact disjoint_left.mp hdisj_PQj (hR₁_P.vertexSet_mono hz₁) hzQj
      · exact disjoint_left.mp hdisj_Q0Qj (hR₂_Q0.vertexSet_mono hz₂) hzQj
    have hcr_P'Qj : S.Ω.Crosses t' (a 0) (a j) (b j) :=
      (S.Ω.crosses_iff_interval.mpr (Or.inr ⟨ht'_bja, ha0_ajbj⟩)).symm.swap_left.swap_right
    exact (hsep_Q j).2 ⟨P', hdisj_P'Qj, t', a 0, a j, b j, hP'_omega, hQj_ends, hcr_P'Qj⟩
  by_cases hsr : s = r
  · subst hsr; exact h_from_r hP₀ hcr₀_ajbj
  · by_cases htr : t = r
    · subst htr; exact h_from_r hP₀.symm hcr₀_ajbj.swap_left
    · have hs_S : s ∈ S.Ω.bar := by
        have hs₀ := hP₀.2.2.1; rw [hbar₀, mem_union, mem_singleton_iff] at hs₀
        exact hs₀.resolve_right hsr
      have ht_S : t ∈ S.Ω.bar := by
        have ht₀ := hP₀.2.2.2; rw [hbar₀, mem_union, mem_singleton_iff] at ht₀
        exact ht₀.resolve_right htr
      have hcr_S : S.Ω.Crosses s t (a j) (b j) :=
        hrest₀.crosses_iff.mpr ⟨hs_S, ht_S, hQj_ends.2.2.1, hQj_ends.2.2.2, hcr₀_ajbj⟩
      have hP_S : S.IsOmegaPathWithEnds P s t := ⟨hG₀ ▸ hP₀.1, hP₀.2.1, hs_S, ht_S⟩
      exact (hsep_Q j).2 ⟨P, hdisj_PQj, s, t, a j, b j, hP_S, hQj_ends, hcr_S⟩

/-- If `P_set` is a crooked transaction in `S₀` with `r ∉ S₀.transactionEnds P_set` (where
`S₀.Ω.bar = S.Ω.bar ∪ {r}` and `S₀.Ω.IsRestriction S.Ω.bar S.Ω`), then `P_set` is a crooked
transaction in `S`. -/
private theorem isCrookedTransaction_of_notMem_ends {S₀ : Society α β}
    {P_set : Set (Graph α β)} {r : α}
    (hG₀ : S₀.G = S.G)
    (hbar₀ : S₀.Ω.bar = S.Ω.bar ∪ {r})
    (hrest₀ : S₀.Ω.IsRestriction S.Ω.bar S.Ω)
    (hcr₀ : S₀.IsCrookedTransaction P_set)
    (hr_not : r ∉ S₀.transactionEnds P_set) :
    S.IsCrookedTransaction P_set := by
  rcases hcr₀ with ⟨⟨A₀, B₀, hfence₀⟩, hnot_per₀⟩
  have hends_sub_S : S₀.transactionEnds P_set ⊆ S.Ω.bar := by
    intro v hv
    rcases hv with ⟨P, hP, b, hP_ends⟩
    have hv_bar : v ∈ S.Ω.bar ∪ {r} := hbar₀ ▸ hP_ends.2.2.1
    rcases hv_bar with hvS | rfl
    · exact hvS
    · exact (hr_not ⟨P, hP, b, hP_ends⟩).elim
  have hP_ends_iff : ∀ {P : Graph α β} {x y : α},
      P ∈ P_set → (S.IsOmegaPathWithEnds P x y ↔ S₀.IsOmegaPathWithEnds P x y) := by
    intro P x y hP
    constructor
    · rintro ⟨hPG, hxy, hx, hy⟩
      exact ⟨hG₀.symm ▸ hPG, hxy, hbar₀ ▸ Or.inl hx, hbar₀ ▸ Or.inl hy⟩
    · rintro hP₀
      have hx_S : x ∈ S.Ω.bar := hends_sub_S (hP₀.mem_transactionEnds_left S₀ hP)
      have hy_S : y ∈ S.Ω.bar := hends_sub_S (hP₀.mem_transactionEnds_right S₀ hP)
      exact ⟨hG₀ ▸ hP₀.1, hP₀.2.1, hx_S, hy_S⟩
  have hW_eq : S.transactionEnds P_set = S₀.transactionEnds P_set := by
    ext v
    simp only [transactionEnds]
    exact ⟨fun ⟨P, hP, b, h⟩ => ⟨P, hP, b, (hP_ends_iff hP).mp h⟩,
      fun ⟨P, hP, b, h⟩ => ⟨P, hP, b, (hP_ends_iff hP).mpr h⟩⟩
  let A := A₀ ∩ S.Ω.bar
  let B := B₀ ∩ S.Ω.bar
  have hfence_AB : S.Ω.IsFence A B := by
    refine ⟨inter_subset_right, inter_subset_right,
      hfence₀.2.1.2.2.1.mono inter_subset_left inter_subset_left, ?_, ?_⟩
    · rw [← union_inter_distrib_right, hfence₀.2.1.2.2.2.1, hbar₀,
        inter_eq_right.mpr subset_union_left]
    · intro a₁ ha₁ a₂ ha₂ ha12 b₁ hb₁ b₂ hb₂ hb12 hcr
      exact hfence₀.2.1.2.2.2.2 a₁ ha₁.1 a₂ ha₂.1 ha12 b₁ hb₁.1 b₂ hb₂.1 hb12
        ((hrest₀.crosses_iff.mp hcr).2.2.2.2)
  have hfence_S : S.IsFenceFor P_set A B := by
    refine ⟨⟨?_, hfence₀.1.2⟩, hfence_AB, ?_⟩
    · intro P hP
      obtain ⟨x, y, hxy⟩ := hfence₀.1.1 P hP
      exact ⟨x, y, (hP_ends_iff hP).mpr hxy⟩
    · intro P hP
      obtain ⟨x, hxA, y, hyB, hxy⟩ := hfence₀.2.2 P hP
      have hxy_S := (hP_ends_iff hP).mpr hxy
      exact ⟨x, ⟨hxA, hxy_S.2.2.1⟩, y, ⟨hyB, hxy_S.2.2.2⟩, hxy_S⟩
  refine ⟨⟨A, B, hfence_S⟩, ?_⟩
  intro P hP ⟨_, x, y, hxy_S, hdisj_S⟩
  have hxy₀ : S₀.IsOmegaPathWithEnds P x y := (hP_ends_iff hP).mp hxy_S
  apply hnot_per₀ P hP ⟨hP, x, y, hxy₀, ?_⟩
  rw [← hW_eq]
  rcases hdisj_S with hd | hd
  · left
    rw [disjoint_left]
    intro z hz₀ hzW
    have hz_S : z ∈ S.Ω.interval x y := by
      rw [hrest₀.interval_eq hxy_S.2.2.1 hxy_S.2.2.2]
      exact ⟨hz₀, hends_sub_S (hW_eq ▸ hzW)⟩
    exact disjoint_left.mp hd hz_S hzW
  · right
    rw [disjoint_left]
    intro z hz₀ hzW
    have hz_S : z ∈ S.Ω.interval y x := by
      rw [hrest₀.interval_eq hxy_S.2.2.2 hxy_S.2.2.1]
      exact ⟨hz₀, hends_sub_S (hW_eq ▸ hzW)⟩
    exact disjoint_left.mp hd hz_S hzW

/-- Extending a fence `(A, B)` of `S.Ω` across a one-point extension `S₀.Ω` where
`S.Ω.interval a₀ b₀ = ∅` and `(a₀, r, b₀)` is `S₀.Ω`-clockwise. -/
private theorem exists_isFence_extension {S₀ : Society α β} {A B : Set α} {a₀ b₀ r : α}
    (hbar₀ : S₀.Ω.bar = S.Ω.bar ∪ {r})
    (hrest₀ : S₀.Ω.IsRestriction S.Ω.bar S.Ω)
    (hab_empty : S.Ω.interval a₀ b₀ = ∅)
    (hcw_arb : S₀.Ω.IsClockwise3 a₀ r b₀)
    (hfence : S.Ω.IsFence A B) :
    ∃ A₀ B₀ : Set α, A ⊆ A₀ ∧ B ⊆ B₀ ∧ S₀.Ω.IsFence A₀ B₀ := by
  obtain ⟨h₀_ab, h_a0r_empty, _, _, _⟩ :=
    S.Ω.extension_intervals hbar₀ hrest₀ hab_empty hcw_arb
  have hr_a0b0 : r ∈ S₀.Ω.interval a₀ b₀ := by rw [h₀_ab]; rfl
  have harb_iff := S₀.Ω.isClockwise3_iff.mp hcw_arb
  have ha0_bar : a₀ ∈ S.Ω.bar := by
    rcases hbar₀ ▸ harb_iff.2.2.2.1 with ha0S | rfl
    · exact ha0S
    · exact (harb_iff.1 rfl).elim
  have hb0_bar : b₀ ∈ S.Ω.bar := by
    rcases hbar₀ ▸ harb_iff.2.2.2.2.2.1 with hb0S | rfl
    · exact hb0S
    · exact (harb_iff.2.2.1 rfl).elim
  have hr_not_bar : r ∉ S.Ω.bar := by
    intro hrS
    have hr_in : r ∈ S.Ω.interval a₀ b₀ := by
      rw [hrest₀.interval_eq ha0_bar hb0_bar]
      exact ⟨hr_a0b0, hrS⟩
    rw [hab_empty] at hr_in
    exact hr_in
  have hnot_cr_a0r : ∀ x y : α, ¬ S₀.Ω.Crosses a₀ r x y := fun _ _ =>
    CyclicPerm.Crosses.not_interval_empty (Or.inl h_a0r_empty)
  -- Helper when `a₀ ∈ X` for a fence `(X, Y)` of `S.Ω`.
  have h_case : ∀ {X Y : Set α}, S.Ω.IsFence X Y → a₀ ∈ X →
      S₀.Ω.IsFence (X ∪ {r}) Y := by
    intro X Y hf ha0_X
    have hX_bar : X ⊆ S.Ω.bar := hf.1
    have hY_bar : Y ⊆ S.Ω.bar := hf.2.1
    have hdisj_XY : Disjoint X Y := hf.2.2.1
    have hunion_XY : X ∪ Y = S.Ω.bar := hf.2.2.2.1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hbar₀]; exact union_subset_union_left _ hX_bar
    · rw [hbar₀]; exact hY_bar.trans subset_union_left
    · rw [disjoint_union_left, disjoint_singleton_left]
      exact ⟨hdisj_XY, fun hrY => hr_not_bar (hY_bar hrY)⟩
    · rw [union_right_comm, hunion_XY, hbar₀]
    · intro x₁ hx₁ x₂ hx₂ hx12 y₁ hy₁ y₂ hy₂ hy12 hcr₀
      have hy₁_S : y₁ ∈ S.Ω.bar := hY_bar hy₁
      have hy₂_S : y₂ ∈ S.Ω.bar := hY_bar hy₂
      have ha0_not_Y : a₀ ∉ Y := disjoint_left.mp hdisj_XY ha0_X
      have ha0_not_y12 : a₀ ∉ ({y₁, y₂} : Set α) := by
        rintro (rfl | rfl)
        · exact ha0_not_Y hy₁
        · exact ha0_not_Y hy₂
      have ha0_0 : a₀ ∈ S₀.Ω.bar := hbar₀ ▸ Or.inl ha0_bar
      have h_from_r : ∀ {x : α}, x ∈ X → ¬ S₀.Ω.Crosses r x y₁ y₂ := by
        intro x hxX hcr_rx
        have hx_S : x ∈ S.Ω.bar := hX_bar hxX
        have hcr_a0x : S₀.Ω.Crosses a₀ x y₁ y₂ :=
          (hcr_rx.left_or_right_of_notMem ha0_0 ha0_not_y12).resolve_left (hnot_cr_a0r y₁ y₂)
        have ha0_ne_x : a₀ ≠ x := by
          rcases S₀.Ω.crosses_iff_interval.mp hcr_a0x with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
            exact (S₀.Ω.isClockwise3_iff.mp h1.2).2.1
        have hcr_S : S.Ω.Crosses a₀ x y₁ y₂ :=
          hrest₀.crosses_iff.mpr ⟨ha0_bar, hx_S, hy₁_S, hy₂_S, hcr_a0x⟩
        exact hf.2.2.2.2 a₀ ha0_X x hxX ha0_ne_x y₁ hy₁ y₂ hy₂ hy12 hcr_S
      rcases hx₁ with hx₁X | rfl
      · rcases hx₂ with hx₂X | rfl
        · have hcr_S : S.Ω.Crosses x₁ x₂ y₁ y₂ :=
            hrest₀.crosses_iff.mpr ⟨hX_bar hx₁X, hX_bar hx₂X, hy₁_S, hy₂_S, hcr₀⟩
          exact hf.2.2.2.2 x₁ hx₁X x₂ hx₂X hx12 y₁ hy₁ y₂ hy₂ hy12 hcr_S
        · exact h_from_r hx₁X hcr₀.swap_left
      · rcases hx₂ with hx₂X | rfl
        · exact h_from_r hx₂X hcr₀
        · exact hx12 rfl
  have ha0_AB : a₀ ∈ A ∪ B := hfence.2.2.2.1.symm ▸ ha0_bar
  rcases ha0_AB with ha0_A | ha0_B
  · exact ⟨A ∪ {r}, B, subset_union_left, Subset.rfl, h_case hfence ha0_A⟩
  · have hfence_BA : S.Ω.IsFence B A :=
      ⟨hfence.2.1, hfence.1, hfence.2.2.1.symm, union_comm B A ▸ hfence.2.2.2.1,
        fun b₁ hb₁ b₂ hb₂ hb12 a₁ ha₁ a₂ ha₂ ha12 hcr =>
          hfence.2.2.2.2 a₁ ha₁ a₂ ha₂ ha12 b₁ hb₁ b₂ hb₂ hb12 hcr.symm⟩
    have hf₀_BA := h_case hfence_BA ha0_B
    exact ⟨A, B ∪ {r}, Subset.rfl, subset_union_left,
      ⟨hf₀_BA.2.1, hf₀_BA.1, hf₀_BA.2.2.1.symm, union_comm A (B ∪ {r}) ▸ hf₀_BA.2.2.2.1,
        fun a₁ ha₁ a₂ ha₂ ha12 b₁ hb₁ b₂ hb₂ hb12 hcr =>
          hf₀_BA.2.2.2.2 b₁ hb₁ b₂ hb₂ hb12 a₁ ha₁ a₂ ha₂ ha12 hcr.symm⟩⟩

/-- A crooked transaction in `S` remains a crooked transaction in `S₀`. -/
private theorem isCrookedTransaction_extension {S₀ : Society α β}
    {P_set : Set (Graph α β)} {a₀ b₀ r : α}
    (hG₀ : S₀.G = S.G)
    (hbar₀ : S₀.Ω.bar = S.Ω.bar ∪ {r})
    (hrest₀ : S₀.Ω.IsRestriction S.Ω.bar S.Ω)
    (hab_empty : S.Ω.interval a₀ b₀ = ∅)
    (hcw_arb : S₀.Ω.IsClockwise3 a₀ r b₀)
    (hcr : S.IsCrookedTransaction P_set) :
    S₀.IsCrookedTransaction P_set := by
  rcases hcr with ⟨⟨A, B, hfence⟩, hnot_per⟩
  obtain ⟨A₀, B₀, hAA₀, hBB₀, hfence₀⟩ :=
    S.exists_isFence_extension hbar₀ hrest₀ hab_empty hcw_arb hfence.2.1
  have hP_ends_iff : ∀ {P : Graph α β} {x y : α},
      P ∈ P_set → (S.IsOmegaPathWithEnds P x y ↔ S₀.IsOmegaPathWithEnds P x y) := by
    intro P x y hP
    constructor
    · rintro ⟨hPG, hxy, hx, hy⟩
      exact ⟨hG₀.symm ▸ hPG, hxy, hbar₀ ▸ Or.inl hx, hbar₀ ▸ Or.inl hy⟩
    · rintro hP₀
      obtain ⟨x', y', hP_S⟩ := hfence.1.1 P hP
      rcases (hG₀ ▸ hP₀.1).ends_eq hP_S.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hP_S
      · exact hP_S.symm
  have hW_eq : S₀.transactionEnds P_set = S.transactionEnds P_set := by
    ext v
    simp only [transactionEnds]
    exact ⟨fun ⟨P, hP, b, h⟩ => ⟨P, hP, b, (hP_ends_iff hP).mpr h⟩,
      fun ⟨P, hP, b, h⟩ => ⟨P, hP, b, (hP_ends_iff hP).mp h⟩⟩
  have htr₀ : S₀.IsTransaction P_set := by
    refine ⟨A₀, B₀, ⟨?_, hfence.1.2⟩, hfence₀, ?_⟩
    · intro P hP
      obtain ⟨x, y, hxy⟩ := hfence.1.1 P hP
      exact ⟨x, y, (hP_ends_iff hP).mp hxy⟩
    · intro P hP
      obtain ⟨x, hxA, y, hyB, hxy⟩ := hfence.2.2 P hP
      exact ⟨x, hAA₀ hxA, y, hBB₀ hyB, (hP_ends_iff hP).mp hxy⟩
  refine ⟨htr₀, fun P hP ⟨_, x, y, hxy₀, hdisj₀⟩ => ?_⟩
  have hxy_S : S.IsOmegaPathWithEnds P x y := (hP_ends_iff hP).mpr hxy₀
  apply hnot_per P hP ⟨hP, x, y, hxy_S, ?_⟩
  rw [← hW_eq]
  rcases hdisj₀ with hd | hd
  · left
    apply hd.mono_left
    rw [hrest₀.interval_eq hxy_S.2.2.1 hxy_S.2.2.2]
    exact inter_subset_left
  · right
    apply hd.mono_left
    rw [hrest₀.interval_eq hxy_S.2.2.2 hxy_S.2.2.1]
    exact inter_subset_left

/-- Preliminary step for **Graph Minors IX, (5.5), Claim (2)** (pages 54–55): by (5.2), either
there is a cross `{P₁, P₂}` of `(G, Ω₀)` disjoint from `V(G₂)`, or `(G, Ω)` has a crooked
transaction of cardinality `p` avoiding `Ω(a₂, b₂)`. -/
@[nolint unusedArguments] theorem lemma_5_5_claim_2_disjoint [Finite V(S.G)] [Finite E(S.G)]
    {S₀ : Society α β} {p : ℕ}
    (hp2 : 2 ≤ p) (hp3 : p ≠ 3)
    (hex_cr₀ : ∃ P₀ : Set (Graph α β), S₀.IsCrookedTransaction P₀ ∧ p ≤ P₀.ncard)
    {Q : Fin (p + 5) → Graph α β} {a b : Fin (p + 5) → α} {r : α}
    (hG₀ : S₀.G = S.G)
    (hbar₀ : S₀.Ω.bar = S.Ω.bar ∪ {r})
    (hrest₀ : S₀.Ω.IsRestriction S.Ω.bar S.Ω)
    (hab_empty : S.Ω.interval (a 0) (b 0) = ∅)
    (hcw_arb : S₀.Ω.IsClockwise3 (a 0) r (b 0))
    (hr_Q0 : r ∈ V(Q 0) \ {a 0, b 0})
    (hinj_Q : Function.Injective Q)
    (htr_Q : S.IsTransaction (range Q))
    (hsep_Q : ∀ i : Fin (p + 5), S.IsSeparatingOmegaPath (Q i))
    (hno_int : ∀ i : Fin (p + 5), Disjoint (pathInternalVerts S.G (Q i)) S.Ω.bar)
    (hends_Q : ∀ i : Fin (p + 5), S.IsOmegaPathWithEnds (Q i) (a i) (b i))
    (hcw : S.Ω.IsClockwiseSeq ((List.ofFn a).reverse ++ List.ofFn b))
    {G₁ G₂ : Graph α β} (hsep_G : IsGraphSeparation S.G G₁ G₂)
    (hinter_G : V(G₁) ∩ V(G₂) = V(Q ⟨p + 4, by omega⟩))
    (hint_G₁ : S.Ω.interval (a ⟨p + 4, by omega⟩) (b ⟨p + 4, by omega⟩) ⊆ V(G₁))
    (hint_G₂ : S.Ω.interval (b ⟨p + 4, by omega⟩) (a ⟨p + 4, by omega⟩) ⊆ V(G₂)) :
    (∃ P₁ P₂ : Graph α β, S₀.OmegaPathsCross P₁ P₂ ∧
      Disjoint V(P₁) V(G₂) ∧ Disjoint V(P₂) V(G₂)) ∨
    (∃ P_set : Set (Graph α β), S.IsCrookedTransaction P_set ∧ P_set.ncard = p ∧
      Disjoint (S.Ω.interval (a ⟨1, by omega⟩) (b ⟨1, by omega⟩)) (S.transactionEnds P_set)) := by
  have : Finite V(S₀.G) := S₀.finite_V
  have : Finite E(S₀.G) := S₀.finite_E
  let Q' : Fin (p + 4) → Graph α β := fun i => Q i.succ
  let a' : Fin (p + 4) → α := fun i => a i.succ
  let b' : Fin (p + 4) → α := fun i => b i.succ
  have hinj_Q' : Function.Injective Q' := fun i j h => Fin.succ_injective _ (hinj_Q h)
  have hdisj_Q : Pairwise (fun i j : Fin (p + 5) => Disjoint V(Q i) V(Q j)) := by
    rcases htr_Q with ⟨_, _, hfence_Q⟩
    intro i j hij
    exact hfence_Q.1.2 (mem_range_self i) (mem_range_self j) (fun h => hij (hinj_Q h))
  have htr_Q' : S₀.IsTransaction (range Q') := by
    rcases htr_Q with ⟨A, B, hfence_Q⟩
    obtain ⟨A₀, B₀, hAA₀, hBB₀, hfence₀⟩ :=
      S.exists_isFence_extension hbar₀ hrest₀ hab_empty hcw_arb hfence_Q.2.1
    refine ⟨A₀, B₀, ⟨?_, ?_⟩, hfence₀, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨a' i, b' i, (hends_Q i.succ).1 |> fun h =>
        ⟨hG₀.symm ▸ h, (hends_Q i.succ).2.1, hbar₀ ▸ Or.inl (hends_Q i.succ).2.2.1,
          hbar₀ ▸ Or.inl (hends_Q i.succ).2.2.2⟩⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      exact hfence_Q.1.2 (mem_range_self i.succ) (mem_range_self j.succ) hne
    · rintro _ ⟨i, rfl⟩
      obtain ⟨x, hxA, y, hyB, hxy⟩ := hfence_Q.2.2 (Q i.succ) (mem_range_self i.succ)
      exact ⟨x, hAA₀ hxA, y, hBB₀ hyB,
        ⟨hG₀.symm ▸ hxy.1, hxy.2.1, hbar₀ ▸ Or.inl hxy.2.2.1, hbar₀ ▸ Or.inl hxy.2.2.2⟩⟩
  have hsep_Q' : ∀ i : Fin (p + 4), S₀.IsSeparatingOmegaPath (Q' i) := fun i =>
    S.lemma_5_5_claim_1 hG₀ hbar₀ hrest₀ hab_empty hcw_arb hr_Q0 (hno_int 0)
      hdisj_Q hends_Q hsep_Q hcw i.succ (Fin.succ_pos i)
  have hno_int' : ∀ i : Fin (p + 4), Disjoint (pathInternalVerts S₀.G (Q' i)) S₀.Ω.bar := by
    intro i
    rw [hG₀, hbar₀, disjoint_union_right, disjoint_singleton_right]
    refine ⟨hno_int i.succ, fun hr_int => ?_⟩
    exact disjoint_left.mp (hdisj_Q (Fin.succ_ne_zero i).symm) hr_Q0.1 hr_int.1
  have hends_Q' : ∀ i : Fin (p + 4), S₀.IsOmegaPathWithEnds (Q' i) (a' i) (b' i) := fun i =>
    ⟨hG₀.symm ▸ (hends_Q i.succ).1, (hends_Q i.succ).2.1,
      hbar₀ ▸ Or.inl (hends_Q i.succ).2.2.1, hbar₀ ▸ Or.inl (hends_Q i.succ).2.2.2⟩
  have hcw' : S₀.Ω.IsClockwiseSeq ((List.ofFn a').reverse ++ List.ofFn b') := by
    have hcw_S := S.isClockwiseSeq_succ_ofFn hcw
    exact (hrest₀.isClockwiseSeq_iff.mp hcw_S).2
  let i_last : Fin (p + 4) := ⟨p + 3, by omega⟩
  have hinter_G' : V(G₁) ∩ V(G₂) = V(Q' i_last) := hinter_G
  obtain ⟨hr_mlast, h₀_ab_mlast, h₀_ba_mlast⟩ :=
    S.mem_interval_r_of_clockwise hbar₀ hrest₀ hab_empty hcw_arb hcw (Fin.succ_pos i_last)
  -- Show `r ∈ V(G₁)` since `Q 0` is disjoint from `V(G₂)`.
  have hr_G₁ : r ∈ V(G₁) := by
    obtain ⟨ha0_mlast, hb0_mlast, _, _, _⟩ :=
      S.Ω.mem_intervals_of_isClockwiseSeq_ofFn hcw (Fin.succ_pos i_last)
    have hdisj_Q0_G₂ : Disjoint V(Q 0) V(G₂) :=
      S.disjoint_right_of_ends_in_interval_of_separating
        (hends_Q i_last.succ) (hsep_Q i_last.succ) (hends_Q i_last.succ) (hno_int i_last.succ)
        Subset.rfl (Or.inl rfl) hsep_G hinter_G hint_G₁ (hends_Q 0)
        (hdisj_Q (Fin.succ_ne_zero i_last).symm) ha0_mlast hb0_mlast
    have hr_G : r ∈ V(S.G) := (hends_Q 0).1.1.vertexSet_mono hr_Q0.1
    rw [← hsep_G.2.2.1] at hr_G
    exact hr_G.resolve_right (disjoint_left.mp hdisj_Q0_G₂ hr_Q0.1)
  have hint_G₁' : S₀.Ω.interval (a' i_last) (b' i_last) ⊆ V(G₁) := by
    dsimp [a', b']
    rw [h₀_ab_mlast, union_subset_iff, singleton_subset_iff]
    exact ⟨hint_G₁, hr_G₁⟩
  have hint_G₂' : S₀.Ω.interval (b' i_last) (a' i_last) ⊆ V(G₂) := by
    dsimp [a', b']
    rwa [h₀_ba_mlast]
  rcases S₀.theorem_5_2_proof hp2 hp3 hex_cr₀ hinj_Q' htr_Q' hsep_Q' hno_int' hends_Q' hcw'
      (hG₀.symm ▸ hsep_G) hinter_G' hint_G₁' hint_G₂' with
    ⟨P₁, P₂, hcr₁₂, hd₁, hd₂⟩ | ⟨P_set, hcr_P, hcard_P, hdisj_1⟩
  · exact Or.inl ⟨P₁, P₂, hcr₁₂, hd₁, hd₂⟩
  · right
    let j₁ : Fin (p + 5) := ⟨1, by omega⟩
    have hj₁_pos : (0 : Fin (p + 5)) < j₁ := by
      change (0 : ℕ) < 1
      omega
    obtain ⟨hr_j1, h₀_ab_j1, _⟩ :=
      S.mem_interval_r_of_clockwise hbar₀ hrest₀ hab_empty hcw_arb hcw hj₁_pos
    have hdisj_1' : Disjoint (S₀.Ω.interval (a j₁) (b j₁)) (S₀.transactionEnds P_set) := hdisj_1
    have hr_not_ends : r ∉ S₀.transactionEnds P_set :=
      disjoint_left.mp hdisj_1' hr_j1
    have hcr_P_S : S.IsCrookedTransaction P_set :=
      S.isCrookedTransaction_of_notMem_ends hG₀ hbar₀ hrest₀ hcr_P hr_not_ends
    have hends_sub : S.transactionEnds P_set ⊆ S₀.transactionEnds P_set := by
      intro v ⟨P, hP, y, hxy⟩
      exact ⟨P, hP, y, hG₀.symm ▸ hxy.1, hxy.2.1,
        hbar₀ ▸ Or.inl hxy.2.2.1, hbar₀ ▸ Or.inl hxy.2.2.2⟩
    have hdisj_S : Disjoint (S.Ω.interval (a j₁) (b j₁)) (S.transactionEnds P_set) := by
      apply hdisj_1'.mono _ hends_sub
      rw [h₀_ab_j1]
      exact subset_union_left
    exact ⟨P_set, hcr_P_S, hcard_P, hdisj_S⟩

/-- If `a₀, b₀ ∈ S.Ω.bar` are distinct with `S.Ω.interval a₀ b₀ = ∅`, and `r ∈ V(S.G) \ S.Ω.bar`,
then there is a society `S₀` with `S₀.G = S.G`, `S₀.Ω.bar = S.Ω.bar ∪ {r}`,
`S₀.Ω.IsRestriction S.Ω.bar S.Ω`, and `S₀.Ω.IsClockwise3 a₀ r b₀`. -/
theorem exists_society_extension {a₀ b₀ r : α}
    (ha₀ : a₀ ∈ S.Ω.bar) (hb₀ : b₀ ∈ S.Ω.bar) (hab_ne : a₀ ≠ b₀)
    (hab_empty : S.Ω.interval a₀ b₀ = ∅)
    (hr_G : r ∈ V(S.G)) (hr_not : r ∉ S.Ω.bar) :
    ∃ S₀ : Society α β,
      S₀.G = S.G ∧
      S₀.Ω.bar = S.Ω.bar ∪ {r} ∧
      S₀.Ω.IsRestriction S.Ω.bar S.Ω ∧
      S₀.Ω.IsClockwise3 a₀ r b₀ := by
  classical
  have hnext_a0 : S.Ω a₀ = b₀ := by
    by_contra hne_b
    have hne_a : S.Ω a₀ ≠ a₀ := by
      intro heq
      have hhit_self : S.Ω.FirstHitIn S.Ω.bar a₀ a₀ :=
        ⟨1, le_rfl, heq, ha₀, fun j hj1 hjlt _ => by omega⟩
      exact S.Ω.not_firstHitIn_self ha₀ hb₀ hb₀ hab_ne.symm hhit_self
    have hmem_ba : S.Ω a₀ ∈ S.Ω.interval b₀ a₀ := by
      rcases S.Ω.mem_interval_or_interval_swap ha₀ hb₀ (S.Ω.toFun_mem ha₀) hab_ne hne_a hne_b with
        hab | hba
      · rw [hab_empty] at hab; exact hab.elim
      · exact hba
    have hcw3 : S.Ω.IsClockwise3 a₀ b₀ (S.Ω a₀) :=
      S.Ω.isClockwise3_rotate (S.Ω.isClockwise3_rotate hmem_ba.2)
    have hhit_b : S.Ω.FirstHitIn {a₀, b₀, S.Ω a₀} a₀ b₀ :=
      (S.Ω.isClockwise3_iff.mp hcw3).2.2.2.2.2.2.1
    have hhit_1 : S.Ω.FirstHitIn {a₀, b₀, S.Ω a₀} a₀ (S.Ω a₀) :=
      ⟨1, le_rfl, rfl, by simp, fun j hj1 hjlt _ => by omega⟩
    exact hne_b (hhit_1.unique hhit_b)
  have ha0_ne_r : a₀ ≠ r := fun h => hr_not (h ▸ ha₀)
  have hb0_ne_r : b₀ ≠ r := fun h => hr_not (h ▸ hb₀)
  let bar₀ : Set α := S.Ω.bar ∪ {r}
  let f (x : α) : α := if x = a₀ then r else if x = r then b₀ else S.Ω x
  have hf_a0 : f a₀ = r := by simp [f]
  have hf_r : f r = b₀ := by simp [f, ha0_ne_r.symm]
  have hf_other : ∀ {x : α}, x ∈ S.Ω.bar → x ≠ a₀ → f x = S.Ω x := by
    intro x hx hne
    have hxr : x ≠ r := fun h => hr_not (h ▸ hx)
    simp [f, hne, hxr]
  have hmaps : MapsTo f bar₀ bar₀ := by
    rintro x (hxS | hxr)
    · by_cases hxa : x = a₀
      · subst x; rw [hf_a0]; exact Or.inr rfl
      · rw [hf_other hxS hxa]; exact Or.inl (S.Ω.toFun_mem hxS)
    · rw [mem_singleton_iff] at hxr; subst x
      rw [hf_r]; exact Or.inl hb₀
  have hinj : InjOn f bar₀ := by
    rintro x (hxS | hxr) y (hyS | hyr) hxy
    · by_cases hxa : x = a₀
      · subst x; rw [hf_a0] at hxy
        by_cases hya : y = a₀
        · exact hya.symm
        · rw [hf_other hyS hya] at hxy
          exact (hr_not (hxy ▸ S.Ω.toFun_mem hyS)).elim
      · rw [hf_other hxS hxa] at hxy
        by_cases hya : y = a₀
        · subst y; rw [hf_a0] at hxy
          exact (hr_not (hxy ▸ S.Ω.toFun_mem hxS)).elim
        · rw [hf_other hyS hya] at hxy
          exact S.Ω.bijOn.injOn hxS hyS hxy
    · rw [mem_singleton_iff] at hyr; subst y
      rw [hf_r] at hxy
      by_cases hxa : x = a₀
      · subst x; rw [hf_a0] at hxy
        exact (hb0_ne_r hxy.symm).elim
      · rw [hf_other hxS hxa, ← hnext_a0] at hxy
        exact (hxa (S.Ω.bijOn.injOn hxS ha₀ hxy)).elim
    · rw [mem_singleton_iff] at hxr; subst x
      rw [hf_r] at hxy
      by_cases hya : y = a₀
      · subst y; rw [hf_a0] at hxy; exact (hb0_ne_r hxy).elim
      · rw [hf_other hyS hya, ← hnext_a0] at hxy
        exact (hya (S.Ω.bijOn.injOn hyS ha₀ hxy.symm)).elim
    · rw [mem_singleton_iff] at hxr hyr; exact hxr.trans hyr.symm
  have hsurj : SurjOn f bar₀ bar₀ := by
    rintro y (hyS | hyr)
    · by_cases hyb : y = b₀
      · subst y; exact ⟨r, Or.inr rfl, hf_r⟩
      · obtain ⟨x, hxS, rfl⟩ := S.Ω.bijOn.surjOn hyS
        have hxa : x ≠ a₀ := fun h => hyb (h ▸ hnext_a0)
        exact ⟨x, Or.inl hxS, hf_other hxS hxa⟩
    · rw [mem_singleton_iff] at hyr; subst y
      exact ⟨a₀, Or.inl ha₀, hf_a0⟩
  have hstep_S : ∀ x ∈ S.Ω.bar, ∃ m : ℕ, (f^[m]) x = S.Ω x := by
    intro x hx
    by_cases hxa : x = a₀
    · subst x
      refine ⟨2, ?_⟩
      change f (f a₀) = S.Ω a₀
      rw [hf_a0, hf_r, hnext_a0]
    · exact ⟨1, hf_other hx hxa⟩
  have hiter_S : ∀ (k : ℕ) {x : α}, x ∈ S.Ω.bar → ∃ N : ℕ, (f^[N]) x = (S.Ω.toFun^[k]) x := by
    intro k
    induction k with
    | zero => intro x _; exact ⟨0, rfl⟩
    | succ k ih =>
      intro x hx
      obtain ⟨N, hN⟩ := ih hx
      obtain ⟨m, hm⟩ := hstep_S ((S.Ω.toFun^[k]) x) (S.Ω.iterate_mem k hx)
      refine ⟨m + N, ?_⟩
      rw [Function.iterate_add_apply, hN, hm, Function.iterate_succ_apply']
  have horb_S : ∀ x ∈ S.Ω.bar, ∀ y ∈ S.Ω.bar, ∃ N : ℕ, (f^[N]) x = y := by
    intro x hx y hy
    obtain ⟨k, rfl⟩ := S.Ω.single_orbit x hx y hy
    exact hiter_S k hx
  have horb₀ : ∀ x ∈ bar₀, ∀ y ∈ bar₀, ∃ N : ℕ, (f^[N]) x = y := by
    rintro x (hxS | hxr) y (hyS | hyr)
    · exact horb_S x hxS y hyS
    · rw [mem_singleton_iff] at hyr; subst y
      obtain ⟨N, hN⟩ := horb_S x hxS a₀ ha₀
      refine ⟨N + 1, ?_⟩
      rw [Function.iterate_succ_apply', hN, hf_a0]
    · rw [mem_singleton_iff] at hxr; subst x
      obtain ⟨N, hN⟩ := horb_S b₀ hb₀ y hyS
      refine ⟨N + 1, ?_⟩
      rw [Function.iterate_succ_apply, hf_r, hN]
    · rw [mem_singleton_iff] at hxr hyr; subst x y; exact ⟨0, rfl⟩
  let Ω₀ : CyclicPerm α :=
    { bar := bar₀
      toFun := f
      finite_bar := S.Ω.finite_bar.union (finite_singleton r)
      bijOn := ⟨hmaps, hinj, hsurj⟩
      single_orbit := horb₀ }
  let S₀ : Society α β :=
    { G := S.G
      Ω := Ω₀
      finite_V := S.finite_V
      finite_E := S.finite_E
      bar_subset := union_subset S.bar_subset (singleton_subset_iff.mpr hr_G) }
  have hrest₀ : Ω₀.IsRestriction S.Ω.bar S.Ω := by
    refine ⟨(inter_eq_right.mpr subset_union_left).symm, fun x hx => ?_⟩
    by_cases hxa : x = a₀
    · subst x
      refine ⟨2, by omega, ?_, S.Ω.toFun_mem ha₀, fun j hj1 hjlt => ?_⟩
      · change f (f a₀) = S.Ω a₀
        rw [hf_a0, hf_r, hnext_a0]
      · have hj_eq : j = 1 := by omega
        subst hj_eq
        change f a₀ ∉ S.Ω.bar
        rw [hf_a0]
        exact hr_not
    · refine ⟨1, le_rfl, hf_other hx hxa, S.Ω.toFun_mem hx, fun j hj1 hjlt => by omega⟩
  have hcw_arb : Ω₀.IsClockwise3 a₀ r b₀ := by
    have ha₀_0 : a₀ ∈ Ω₀.bar := Or.inl ha₀
    have hr_0 : r ∈ Ω₀.bar := Or.inr rfl
    have hb₀_0 : b₀ ∈ Ω₀.bar := Or.inl hb₀
    have hhit_ar : Ω₀.FirstHitIn {a₀, r, b₀} a₀ r :=
      ⟨1, le_rfl, hf_a0, by simp, fun j hj1 hjlt _ => by omega⟩
    have hhit_rb : Ω₀.FirstHitIn {a₀, r, b₀} r b₀ :=
      ⟨1, le_rfl, hf_r, by simp, fun j hj1 hjlt _ => by omega⟩
    obtain ⟨z, hhit_bz⟩ := Ω₀.exists_firstHitIn (X := {a₀, r, b₀}) hb₀_0 ⟨b₀, hb₀_0, by simp⟩
    have hz_ne_b : z ≠ b₀ := fun h =>
      Ω₀.not_firstHitIn_self hb₀_0 ha₀_0 (by simp) hab_ne (h ▸ hhit_bz)
    have hz_ne_r : z ≠ r := fun h =>
      hab_ne (hhit_ar.inj_left ha₀_0 hb₀_0 (by simp) (by simp) (h ▸ hhit_bz))
    have hz_eq : z = a₀ := by
      rcases hhit_bz.mem_set with rfl | rfl | rfl
      · rfl
      · exact (hz_ne_r rfl).elim
      · exact (hz_ne_b rfl).elim
    rw [hz_eq] at hhit_bz
    exact Ω₀.isClockwise3_iff.mpr
      ⟨ha0_ne_r, hab_ne, hb0_ne_r.symm, ha₀_0, hr_0, hb₀_0, hhit_ar, hhit_rb, hhit_bz⟩
  exact ⟨S₀, rfl, rfl, hrest₀, hcw_arb⟩

/-- The vertex set of `K`: vertices of `G' = S.G \ V(G₂)` that can reach `Ω̄ \ V(G₂)` in `G'`. -/
def reachFromBarMinusSet (G₂ : Graph α β) : Set α :=
  {v ∈ V(deleteVertices S.G V(G₂)) |
    ∃ z ∈ S.Ω.bar \ V(G₂), Nonempty (GraphWalk (deleteVertices S.G V(G₂)) v z)}

/-- The subgraph `K` of `G' = S.G \ V(G₂)` induced on `reachFromBarMinusSet G₂` (the union of all
components of `G'` meeting `Ω̄ \ V(G₂)`). -/
def reachFromBarMinusGraph (G₂ : Graph α β) : Graph α β :=
  (deleteVertices S.G V(G₂)).induce (S.reachFromBarMinusSet G₂)

@[simp]
private theorem vertexSet_reachFromBarMinusGraph (G₂ : Graph α β) :
    V(S.reachFromBarMinusGraph G₂) = S.reachFromBarMinusSet G₂ := rfl

theorem reachFromBarMinusGraph_le_deleteVertices (G₂ : Graph α β) :
    S.reachFromBarMinusGraph G₂ ≤ deleteVertices S.G V(G₂) :=
  (deleteVertices S.G V(G₂)).induce_le fun _ hv => hv.1

theorem reachFromBarMinusGraph_le (G₂ : Graph α β) :
    S.reachFromBarMinusGraph G₂ ≤ S.G :=
  (S.reachFromBarMinusGraph_le_deleteVertices G₂).trans (deleteVertices_le S.G V(G₂))

theorem bar_diff_subset_reachFromBarMinusSet (G₂ : Graph α β) :
    S.Ω.bar \ V(G₂) ⊆ S.reachFromBarMinusSet G₂ := by
  intro z hz
  have hz_G' : z ∈ V(deleteVertices S.G V(G₂)) := ⟨S.bar_subset hz.1, hz.2⟩
  exact ⟨hz_G', z, hz, ⟨.nil hz_G'⟩⟩

theorem bar_inter_reachFromBarMinusGraph (G₂ : Graph α β) :
    S.Ω.bar ∩ V(S.reachFromBarMinusGraph G₂) = S.Ω.bar ∩ V(deleteVertices S.G V(G₂)) := by
  ext z
  simp only [mem_inter_iff, vertexSet_reachFromBarMinusGraph]
  refine ⟨fun ⟨hz_bar, hz_K⟩ => ⟨hz_bar, hz_K.1⟩, fun ⟨hz_bar, hz_G'⟩ => ?_⟩
  exact ⟨hz_bar, S.bar_diff_subset_reachFromBarMinusSet G₂ ⟨hz_bar, hz_G'.2⟩⟩

/-- Any path `P` in `S.G` disjoint from `V(G₂)` whose left end is in `reachFromBarMinusSet G₂`
is a subgraph of `reachFromBarMinusGraph G₂`. -/
theorem le_reachFromBarMinusGraph_of_isGraphPathWithEnds {G₂ P : Graph α β} {s t : α}
    (hP : IsGraphPathWithEnds S.G P s t) (hdisj : Disjoint V(P) V(G₂))
    (hs : s ∈ S.reachFromBarMinusSet G₂) :
    P ≤ S.reachFromBarMinusGraph G₂ := by
  have hP_G' : P ≤ deleteVertices S.G V(G₂) := le_deleteVertices hP.1 hdisj
  have hVP_K : V(P) ⊆ S.reachFromBarMinusSet G₂ := by
    intro v hv
    obtain ⟨Q_vs, _, hQ_vs_P, _⟩ := hP.exists_subpath hv hP.left_mem
    rcases hQ_vs_P with ⟨hQ_P, W_vs, _, _, _⟩
    obtain ⟨W_vs', _, _⟩ := exists_walk_up_of_le (hQ_P.trans hP_G') W_vs
    rcases hs with ⟨_, z, hz, ⟨W_sz⟩⟩
    exact ⟨hP_G'.vertexSet_mono hv, z, hz, ⟨W_vs'.append W_sz⟩⟩
  rw [(Compatible.of_le_le hP_G' (S.reachFromBarMinusGraph_le_deleteVertices G₂)).le_iff]
  refine ⟨?_, fun e he => ?_⟩
  · rw [vertexSet_reachFromBarMinusGraph]; exact hVP_K
  · obtain ⟨x, y, hxy⟩ := P.exists_isLink_of_mem_edgeSet he
    exact ⟨x, y, hxy.mono hP_G', hVP_K hxy.left_mem, hVP_K hxy.right_mem⟩

end Society
end PaperLib.GraphMinor.GM09
end
