module

public import PaperLib.Combinatorics.GraphMinor.Linked.Mader
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Linear Edge-Density Criterion for $k$-Linkedness

This module proves the Thomas–Wollan (2005) linear edge-density criterion for $k$-linkedness
with constant $c = 33$: every finite $2k$-vertex-connected simple graph ($k \ge 1$) with
$|V| > 33k$ and $|E(G)| > 33k(|V| - 2k)$ is $k$-linked.

## Main declarations

* `SimpleGraph.isLinked_of_isVertexConnected_of_card_edgeFinset_gt`.

## References

* Wanting Sun, Guanghui Wang, Pingchuan Yang, *Subdivision-free graphs with the maximum spectral
  radius*, arXiv:2507.04257 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

section LinearLinked

open PaperLib.SimpleGraph

variable {V : Type*}

private lemma isVertexConnected_deleteEdges_singleton [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {κ : ℕ} (hconn : G.IsVertexConnected κ)
    {u v : V} (huv : G.Adj u v) (hcommon : κ ≤ #(G.neighborFinset u ∩ G.neighborFinset v)) :
    (G.deleteEdges {s(u, v)}).IsVertexConnected κ := by
  classical
  rw [isVertexConnected_iff] at hconn ⊢
  refine ⟨hconn.1, fun T hT_enc ↦ ?_⟩
  have hpre := hconn.2 hT_enc
  rw [Preconnected] at hpre ⊢
  have hadj_lift : ∀ {a b : ↑Tᶜ}, (G.induce Tᶜ).Adj a b →
      ((G.deleteEdges {s(u, v)}).induce Tᶜ).Reachable a b := by
    intro a b hab
    by_cases he : s(a.val, b.val) = s(u, v)
    · have hT_fin : T.Finite := Set.toFinite T
      let Tf : Finset V := hT_fin.toFinset
      have hTf_coe : (Tf : Set V) = T := hT_fin.coe_toFinset
      have hTf_card : #Tf < κ := by
        rw [← hTf_coe, Set.encard_coe_eq_coe_finsetCard] at hT_enc
        exact_mod_cast hT_enc
      obtain ⟨w, hwC, hwT⟩ : ∃ w ∈ G.neighborFinset u ∩ G.neighborFinset v, w ∉ Tf := by
        by_contra hall
        push Not at hall
        have := card_le_card hall
        omega
      have hwT' : w ∉ T := hTf_coe ▸ hwT
      rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hwC
      have hwu_ne : w ≠ u := hwC.1.ne'
      have hwv_ne : w ≠ v := hwC.2.ne'
      have hadj_uw : (G.deleteEdges {s(u, v)}).Adj u w := by
        refine ⟨hwC.1, ?_⟩
        intro heq
        rw [fromEdgeSet_adj] at heq
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq.1) with ⟨_, h⟩ | ⟨h1, _⟩
        · exact hwv_ne h
        · exact huv.ne h1
      have hadj_wv : (G.deleteEdges {s(u, v)}).Adj w v := by
        refine ⟨hwC.2.symm, ?_⟩
        intro heq
        rw [fromEdgeSet_adj] at heq
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq.1) with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hwu_ne h1
        · exact huv.ne h2.symm
      rcases Sym2.eq_iff.mp he with ⟨hau, hbv⟩ | ⟨hav, hbu⟩
      · have hadj_aw : ((G.deleteEdges {s(u, v)}).induce Tᶜ).Adj a ⟨w, hwT'⟩ := by
          change (G.deleteEdges {s(u, v)}).Adj a.val w
          exact hau ▸ hadj_uw
        have hadj_wb : ((G.deleteEdges {s(u, v)}).induce Tᶜ).Adj ⟨w, hwT'⟩ b := by
          change (G.deleteEdges {s(u, v)}).Adj w b.val
          exact hbv ▸ hadj_wv
        exact (Adj.reachable hadj_aw).trans (Adj.reachable hadj_wb)
      · have hadj_aw : ((G.deleteEdges {s(u, v)}).induce Tᶜ).Adj a ⟨w, hwT'⟩ := by
          change (G.deleteEdges {s(u, v)}).Adj a.val w
          exact hav ▸ hadj_wv.symm
        have hadj_wb : ((G.deleteEdges {s(u, v)}).induce Tᶜ).Adj ⟨w, hwT'⟩ b := by
          change (G.deleteEdges {s(u, v)}).Adj w b.val
          exact hbu ▸ hadj_uw.symm
        exact (Adj.reachable hadj_aw).trans (Adj.reachable hadj_wb)
    · refine Adj.reachable ⟨hab, fun h ↦ ?_⟩
      rw [fromEdgeSet_adj] at h
      exact he (Set.mem_singleton_iff.mp h.1)
  intro a b
  obtain ⟨p⟩ := hpre a b
  induction p with
  | nil => exact .refl _
  | @cons x y z hxy _ ih => exact (hadj_lift hxy).trans ih

private lemma card_edgeFinset_deleteEdges_singleton [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    #(G.deleteEdges {s(u, v)}).edgeFinset + 1 = #G.edgeFinset := by
  classical
  have hmem : s(u, v) ∈ G.edgeFinset := mem_edgeFinset.mpr huv
  have heq : (G.deleteEdges {s(u, v)}).edgeFinset = G.edgeFinset.erase s(u, v) := by
    ext e
    rw [mem_edgeFinset, mem_erase, mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff,
      Set.mem_singleton_iff]
    exact and_comm
  rw [heq, card_erase_of_mem hmem]
  have hpos : 0 < #G.edgeFinset := card_pos.mpr ⟨s(u, v), hmem⟩
  omega

private lemma isVertexConnected_contractEdge_of_succ [Finite V]
    {G : SimpleGraph V} {m : ℕ} (hconn : G.IsVertexConnected (m + 1))
    {x y : V} (hxy : G.Adj x y) :
    (G.contractEdge s(x, y)).IsVertexConnected m := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hV_G : m + 2 ≤ Fintype.card V := by
    have h1 := hconn.add_one_le_natCard
    rw [Nat.card_eq_fintype_card] at h1
    change m + 1 + 1 ≤ Fintype.card V at h1
    omega
  have hV_Q : m + 1 ≤ Fintype.card (Quotient (edgeSetoid s(x, y))) := by
    have := hxy.card_quotient_edgeSetoid_add_one
    omega
  by_contra hnot
  obtain ⟨C₀, D₀, hCD₀_union, hCD₀_inter, hC₀n, hD₀n, hnoedge₀⟩ :=
    exists_separation_of_not_isVertexConnected (G.contractEdge s(x, y)) hV_Q hnot
  let π := contractProj s(x, y)
  let C : Finset V := Finset.univ.filter fun v ↦ π v ∈ C₀
  let D : Finset V := Finset.univ.filter fun v ↦ π v ∈ D₀
  have hCD_union : C ∪ D = Finset.univ := by
    ext v; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, C, D]
    exact mem_union.mp (hCD₀_union ▸ mem_univ (π v))
  have hCD_inter_eq : C ∩ D = Finset.univ.filter fun v ↦ π v ∈ C₀ ∩ D₀ := by
    ext v; simp only [mem_inter, mem_filter, mem_univ, true_and, C, D]
  have hC_sdiff : C \ D = Finset.univ.filter fun v ↦ π v ∈ C₀ \ D₀ := by
    ext v; simp only [mem_sdiff, mem_filter, mem_univ, true_and, C, D]
  have hD_sdiff : D \ C = Finset.univ.filter fun v ↦ π v ∈ D₀ \ C₀ := by
    ext v; simp only [mem_sdiff, mem_filter, mem_univ, true_and, C, D]
  have hCn : (C \ D).Nonempty := by
    obtain ⟨c, hc⟩ := hC₀n; obtain ⟨v, rfl⟩ := Quotient.exists_rep c
    refine ⟨v, ?_⟩; rw [hC_sdiff, mem_filter]; exact ⟨mem_univ _, hc⟩
  have hDn : (D \ C).Nonempty := by
    obtain ⟨d, hd⟩ := hD₀n; obtain ⟨v, rfl⟩ := Quotient.exists_rep d
    refine ⟨v, ?_⟩; rw [hD_sdiff, mem_filter]; exact ⟨mem_univ _, hd⟩
  have hnoedge : ∀ c ∈ C \ D, ∀ d ∈ D \ C, ¬ G.Adj c d := by
    intro c hc d hd hcd
    rw [hC_sdiff, mem_filter] at hc; rw [hD_sdiff, mem_filter] at hd
    have hne : π c ≠ π d := fun heq ↦ (mem_sdiff.mp hd.2).2 (heq ▸ (mem_sdiff.mp hc.2).1)
    exact hnoedge₀ (π c) hc.2 (π d) hd.2 (contractEdge_adj_iff.mpr ⟨hne, c, d, hcd, rfl, rfl⟩)
  have hge := card_inter_ge_of_separation G hconn hCD_union hCn hDn hnoedge
  have hπ_xy : π x = π y := contractProj_eq_iff.mpr (Or.inr rfl)
  have h_pre_card : #(C ∩ D) ≤ #(C₀ ∩ D₀) + 1 := by
    rw [hCD_inter_eq]
    by_cases hxy_in : π x ∈ C₀ ∩ D₀
    · let T' := (C₀ ∩ D₀).erase (π x)
      have hsub : (Finset.univ.filter fun v : V ↦ π v ∈ C₀ ∩ D₀) ⊆
          (Finset.univ.filter fun v : V ↦ π v ∈ T') ∪ {x, y} := by
        intro v hv
        rw [mem_filter] at hv
        by_cases hvx : π v = π x
        · rcases contractProj_eq_iff.mp hvx with rfl | hpair
          · exact mem_union_right _ (mem_insert_self _ _)
          · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact mem_union_right _ (mem_insert_self _ _)
            · exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, mem_erase.mpr ⟨hvx, hv.2⟩⟩)
      have hinj : Set.InjOn π (Finset.univ.filter fun v : V ↦ π v ∈ T' : Set V) := by
        intro v₁ hv₁ v₂ hv₂ heq
        simp only [mem_coe, mem_filter, mem_univ, true_and, T'] at hv₁ hv₂
        rcases contractProj_eq_iff.mp heq with rfl | hpair
        · rfl
        · have hv₁_eq : π v₁ = π x := by
            rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [rfl; exact hπ_xy.symm]
          exact False.elim ((mem_erase.mp hv₁).1 hv₁_eq)
      have hcard_T' : #(Finset.univ.filter fun v : V ↦ π v ∈ T') ≤ #T' := by
        rw [← card_image_of_injOn hinj]
        refine card_le_card fun c hc ↦ ?_
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hc
        exact (mem_filter.mp hv).2
      have hT'_card : #T' + 1 = #(C₀ ∩ D₀) := by
        rw [card_erase_of_mem hxy_in]
        have : 0 < #(C₀ ∩ D₀) := card_pos.mpr ⟨π x, hxy_in⟩
        omega
      have hc1 := (card_le_card hsub).trans (card_union_le _ _)
      have hc2 : #({x, y} : Finset V) ≤ 2 := card_le_two
      omega
    · have hinj : Set.InjOn π (Finset.univ.filter fun v : V ↦ π v ∈ C₀ ∩ D₀ : Set V) := by
        intro v₁ hv₁ v₂ hv₂ heq
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hv₁ hv₂
        rcases contractProj_eq_iff.mp heq with rfl | hpair
        · rfl
        · have hv₁_eq : π v₁ = π x := by
            rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [rfl; exact hπ_xy.symm]
          exact False.elim (hxy_in (hv₁_eq ▸ hv₁))
      have hcard_eq : #(Finset.univ.filter fun v : V ↦ π v ∈ C₀ ∩ D₀) ≤ #(C₀ ∩ D₀) := by
        rw [← card_image_of_injOn hinj]
        refine card_le_card fun c hc ↦ ?_
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hc
        exact (mem_filter.mp hv).2
      omega
  change m + 1 ≤ #(C ∩ D) at hge
  omega

private lemma lift_walk_contractEdge {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y) :
    ∀ {n : ℕ} {c₁ c₂ : Quotient (edgeSetoid s(x, y))}
      (p : (G.contractEdge s(x, y)).Walk c₁ c₂),
      p.length = n → c₁ ≠ contractProj s(x, y) x → c₂ ≠ contractProj s(x, y) x →
      ∃ q : G.Walk c₁.out c₂.out, ∀ v ∈ q.support, contractProj s(x, y) v ∈ p.support := by
  classical
  let π := contractProj s(x, y)
  let c₀ := π x
  have hπ_xy : π x = π y := contractProj_eq_iff.mpr (Or.inr rfl)
  have hπ_out : ∀ c : Quotient (edgeSetoid s(x, y)), π c.out = c := Quotient.out_eq
  have h_eq_out : ∀ {c : Quotient (edgeSetoid s(x, y))} {v : V},
      c ≠ c₀ → π v = c → v = c.out := by
    intro c v hc hvc
    have h1 : π v = π c.out := hvc.trans (hπ_out c).symm
    rcases contractProj_eq_iff.mp h1 with rfl | hpair
    · rfl
    · exfalso
      apply hc
      rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hvc.symm
      · exact hvc.symm.trans hπ_xy.symm
  have h_adj_direct : ∀ {c₁ c₂ : Quotient (edgeSetoid s(x, y))},
      c₁ ≠ c₀ → c₂ ≠ c₀ → (G.contractEdge s(x, y)).Adj c₁ c₂ → G.Adj c₁.out c₂.out := by
    intro c₁ c₂ hc₁ hc₂ hadj
    obtain ⟨_, a, b, hab, ha, hb⟩ := contractEdge_adj_iff.mp hadj
    rwa [← h_eq_out hc₁ ha, ← h_eq_out hc₂ hb]
  have h_bridge_c₀ : ∀ {c₁ c₂ : Quotient (edgeSetoid s(x, y))},
      c₁ ≠ c₀ → c₂ ≠ c₀ →
      (G.contractEdge s(x, y)).Adj c₁ c₀ → (G.contractEdge s(x, y)).Adj c₀ c₂ →
      ∃ q : G.Walk c₁.out c₂.out, ∀ v ∈ q.support, π v = c₁ ∨ π v = c₀ ∨ π v = c₂ := by
    intro c₁ c₂ hc₁ hc₂ h1 h2
    obtain ⟨_, a₁, b₁, hab₁, ha₁, hb₁⟩ := contractEdge_adj_iff.mp h1
    obtain ⟨_, b₂, a₂, hab₂, hb₂, ha₂⟩ := contractEdge_adj_iff.mp h2
    have ha₁_eq : a₁ = c₁.out := h_eq_out hc₁ ha₁
    have ha₂_eq : a₂ = c₂.out := h_eq_out hc₂ ha₂
    subst ha₁_eq ha₂_eq
    have hb₁_or : b₁ = x ∨ b₁ = y := by
      rcases contractProj_eq_iff.mp hb₁ with rfl | hpair
      · exact Or.inl rfl
      · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          [exact Or.inl rfl; exact Or.inr rfl]
    have hb₂_or : b₂ = x ∨ b₂ = y := by
      rcases contractProj_eq_iff.mp hb₂ with rfl | hpair
      · exact Or.inl rfl
      · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          [exact Or.inl rfl; exact Or.inr rfl]
    by_cases hbb : b₁ = b₂
    · subst hbb
      refine ⟨Walk.cons hab₁ (Walk.cons hab₂ Walk.nil), fun v hv ↦ ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact Or.inl (hπ_out c₁)
      · exact Or.inr (Or.inl hb₁)
      · exact Or.inr (Or.inr (hπ_out c₂))
    · have hadj_b : G.Adj b₁ b₂ := by
        rcases hb₁_or with rfl | rfl <;> rcases hb₂_or with rfl | rfl
        · exact False.elim (hbb rfl)
        · exact hxy
        · exact hxy.symm
        · exact False.elim (hbb rfl)
      refine ⟨Walk.cons hab₁ (Walk.cons hadj_b (Walk.cons hab₂ Walk.nil)), fun v hv ↦ ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact Or.inl (hπ_out c₁)
      · exact Or.inr (Or.inl hb₁)
      · exact Or.inr (Or.inl hb₂)
      · exact Or.inr (Or.inr (hπ_out c₂))
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c₁ c₂ p hp_len hc₁ hc₂
    cases p with
    | nil =>
      exact ⟨Walk.nil, fun v hv ↦ by
        rw [Walk.support_nil, List.mem_singleton] at hv
        rw [hv]
        change π c₁.out ∈ (Walk.nil : (G.contractEdge s(x, y)).Walk c₁ c₁).support
        rw [hπ_out]
        exact Walk.start_mem_support _⟩
    | @cons _ b _ h1b p' =>
      by_cases hb : b = c₀
      · subst hb
        cases p' with
        | nil => exact False.elim (hc₂ rfl)
        | @cons _ c₃ _ hbc₃ p'' =>
          have hc₃ : c₃ ≠ c₀ := hbc₃.ne'
          obtain ⟨q₁, hq₁⟩ := h_bridge_c₀ hc₁ hc₃ h1b hbc₃
          have hp''_len : p''.length < n := by simp at hp_len; omega
          obtain ⟨q₂, hq₂⟩ := ih p''.length hp''_len p'' rfl hc₃ hc₂
          refine ⟨q₁.append q₂, fun v hv ↦ ?_⟩
          rw [Walk.mem_support_append_iff] at hv
          rw [Walk.support_cons, Walk.support_cons, List.mem_cons, List.mem_cons]
          rcases hv with hv1 | hv2
          · rcases hq₁ v hv1 with heq | heq | heq
            · exact Or.inl heq
            · exact Or.inr (Or.inl heq)
            · exact Or.inr (Or.inr (heq ▸ Walk.start_mem_support p''))
          · exact Or.inr (Or.inr (hq₂ v hv2))
      · have hp'_len : p'.length < n := by simp at hp_len; omega
        obtain ⟨q', hq'⟩ := ih p'.length hp'_len p' rfl hb hc₂
        refine ⟨Walk.cons (h_adj_direct hc₁ hb h1b) q', fun v hv ↦ ?_⟩
        rw [Walk.support_cons, List.mem_cons] at hv ⊢
        rcases hv with rfl | hv'
        · exact Or.inl (hπ_out c₁)
        · exact Or.inr (hq' v hv')

private lemma isLinked_of_contractEdge_isLinked
    {G : SimpleGraph V} {k : ℕ} {x y : V} (hxy : G.Adj x y)
    (f : Fin k ⊕ Fin k ↪ V) (hx : x ∉ Set.range f) (hy : y ∉ Set.range f)
    (hcontr : IsLinked k (G.contractEdge s(x, y))) :
    ∃ P : ∀ i : Fin k, G.Walk (f (.inl i)) (f (.inr i)),
      (∀ i, (P i).IsPath) ∧ Pairwise fun i j ↦ (P i).support.Disjoint (P j).support := by
  classical
  let π := contractProj s(x, y)
  let c₀ := π x
  have hf_ne_x : ∀ z, f z ≠ x := fun z h ↦ hx ⟨z, h⟩
  have hf_ne_y : ∀ z, f z ≠ y := fun z h ↦ hy ⟨z, h⟩
  have hf_ne_c₀ : ∀ z, π (f z) ≠ c₀ := fun z h ↦ by
    rcases contractProj_eq_iff.mp h with heq | hpair
    · exact hf_ne_x z heq
    · rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hf_ne_x z h1
      · exact hf_ne_y z h1
  let f' : Fin k ⊕ Fin k ↪ Quotient (edgeSetoid s(x, y)) :=
    ⟨fun z ↦ π (f z), fun z₁ z₂ heq ↦ by
      rcases contractProj_eq_iff.mp heq with h | hpair
      · exact f.injective h
      · exfalso
        rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hf_ne_x z₁ h1
        · exact hf_ne_y z₁ h1⟩
  obtain ⟨Q, _, hQdisj⟩ := hcontr.2 f'
  have h_out_eq : ∀ z, (f' z).out = f z := fun z ↦ by
    have h1 : π (f' z).out = π (f z) := Quotient.out_eq (f' z)
    rcases contractProj_eq_iff.mp h1 with h | hpair
    · exact h
    · exfalso
      rcases Sym2.eq_iff.mp hpair with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hf_ne_y z h2
      · exact hf_ne_x z h2
  have h_lift : ∀ i : Fin k, ∃ p : G.Walk (f (.inl i)) (f (.inr i)),
      p.IsPath ∧ ∀ v ∈ p.support, π v ∈ (Q i).support := by
    intro i
    obtain ⟨q, hq⟩ := lift_walk_contractEdge hxy (Q i) rfl (hf_ne_c₀ (.inl i)) (hf_ne_c₀ (.inr i))
    let q' : G.Walk (f (.inl i)) (f (.inr i)) :=
      q.bypass.copy (h_out_eq (.inl i)) (h_out_eq (.inr i))
    refine ⟨q', ?_, fun v hv ↦ ?_⟩
    · rw [Walk.isPath_copy]
      exact q.bypass_isPath
    · rw [Walk.support_copy] at hv
      exact hq v (q.support_bypass_subset_support hv)
  choose P hP_path hP_supp using h_lift
  refine ⟨P, hP_path, fun i j hij ↦ List.disjoint_left.mpr fun v hvi hvj ↦ ?_⟩
  exact List.disjoint_left.mp (hQdisj hij) (hP_supp i v hvi) (hP_supp j v hvj)

/-- **Linear edge bound for $k$-linkedness** (Thomas–Wollan 2005 with constant $c = 33$): if
$k \ge 1$ and $G$ is a finite $2k$-vertex-connected simple graph with $|V| > 33k$ and
$|E(G)| > 33k(|V| - 2k)$, then $G$ is $k$-linked. -/
theorem isLinked_of_isVertexConnected_of_card_edgeFinset_gt [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hconn : G.IsVertexConnected (2 * k)) (hV : 33 * k < Fintype.card V)
    (hedge : 33 * k * (Fintype.card V - 2 * k) < #G.edgeFinset) :
    IsLinked k G := by
  classical
  have hmain : ∀ n : ℕ, ∀ m : ℕ, ∀ {W : Type _} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → #H.edgeFinset = m →
      H.IsVertexConnected (2 * k) → 33 * k < Fintype.card W →
      33 * k * (Fintype.card W - 2 * k) < #H.edgeFinset → IsLinked k H := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih_n =>
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih_m =>
        intro W _ _ H _ hn hm hconnH hWH hedgeH
        have hV_enc : (2 * k : ℕ∞) ≤ ENat.card W := by
          rw [ENat.card_eq_coe_fintype_card]
          exact_mod_cast (by omega : 2 * k ≤ Fintype.card W)
        refine ⟨hV_enc, fun f ↦ ?_⟩
        by_contra h_not_linked
        have hW_ge : 33 * k + 2 ≤ Fintype.card W := by
          by_contra hle
          have hW_eq : Fintype.card W = 33 * k + 1 := by omega
          have hc := H.card_edgeFinset_le_card_choose_two
          rw [hW_eq] at hc hedgeH
          have hch : 2 * (33 * k + 1).choose 2 ≤ (33 * k + 1) * (33 * k) := by
            rw [Nat.choose_two_right, Nat.add_sub_cancel]
            omega
          have h1 : (33 * k + 1) * (33 * k) ≤ 2 * (33 * k * (33 * k + 1 - 2 * k)) := by
            have hmul : 33 * k + 1 ≤ 2 * (33 * k + 1 - 2 * k) := by omega
            calc (33 * k + 1) * (33 * k) ≤ 2 * (33 * k + 1 - 2 * k) * (33 * k) :=
                  Nat.mul_le_mul_right _ hmul
              _ = 2 * ((33 * k + 1 - 2 * k) * (33 * k)) := Nat.mul_assoc _ _ _
              _ = 2 * (33 * k * (33 * k + 1 - 2 * k)) := by rw [Nat.mul_comm (33 * k + 1 - 2 * k)]
          omega
        have hminDeg : 33 * k + 1 ≤ H.minDegree := by
          by_contra hle
          push Not at hle
          have hnonW : Nonempty W := Fintype.card_pos_iff.mp (by omega)
          obtain ⟨v₀, hv₀_deg⟩ := H.exists_minimal_degree_vertex
          let S_del : Finset W := Finset.univ.erase v₀
          have hS_del_card : #S_del = Fintype.card W - 1 := by
            rw [card_erase_of_mem (mem_univ _), card_univ]
          have hS_del_gt : 33 * k < #S_del := by omega
          have hS_del_edge : 33 * k * (#S_del - 2 * k) <
              #(H.induce (S_del : Set W)).edgeFinset := by
            have herase : #H.edgeFinset - H.degree v₀ ≤
                #(H.induce (S_del : Set W)).edgeFinset := card_edgeFinset_erase_ge H v₀
            have hmul : 33 * k * (Fintype.card W - 2 * k) =
                33 * k * (#S_del - 2 * k) + 33 * k := by
              have : Fintype.card W - 2 * k = (#S_del - 2 * k) + 1 := by omega
              rw [this, mul_add, mul_one]
            omega
          have hS_del_fintype : Fintype.card (S_del : Set W) = #S_del := Fintype.card_coe S_del
          obtain ⟨S, hS_card, hS_conn, _, hS_edge⟩ :=
            exists_induce_isVertexConnected_of_card_edgeFinset_gt (H.induce (S_del : Set W))
              (by omega : 1 ≤ 2 * k) (by omega : 2 * (2 * k) ≤ 33 * k)
              (by rw [hS_del_fintype]; exact hS_del_gt)
              (by rw [hS_del_fintype]; exact hS_del_edge)
          let S' : Finset W := S.image Subtype.val
          have isoS : (H.induce (S_del : Set W)).induce (S : Set (S_del : Set W)) ≃g
              H.induce (S' : Set W) :=
            { toFun := fun x ↦ ⟨x.val.val, mem_image_of_mem Subtype.val x.property⟩
              invFun := fun x ↦ ⟨⟨x.val, by
                obtain ⟨⟨z, hz⟩, _, hzx⟩ := mem_image.mp x.property; exact hzx ▸ hz⟩, by
                obtain ⟨⟨z, hz⟩, hzS, hzx⟩ := mem_image.mp x.property
                have hx_eq : (⟨x.val, hzx ▸ hz⟩ : (S_del : Set W)) = ⟨z, hz⟩ :=
                  Subtype.ext hzx.symm
                rw [hx_eq]; exact hzS⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
              right_inv := fun ⟨_, _⟩ ↦ rfl
              map_rel_iff' := by intro _ _; rfl }
          have hS'_card : #S' = #S := card_image_of_injective _ Subtype.val_injective
          have hS'_lt : #S' < Fintype.card W := by
            have hsub : S' ⊆ S_del := fun z hz ↦ by
              obtain ⟨⟨w, hw⟩, _, rfl⟩ := mem_image.mp hz; exact hw
            have := card_le_card hsub
            omega
          have hS'_edge : #(H.induce (S' : Set W)).edgeFinset =
              #((H.induce (S_del : Set W)).induce (S : Set (S_del : Set W))).edgeFinset :=
            isoS.card_edgeFinset_eq.symm
          have hS'_conn : (H.induce (S' : Set W)).IsVertexConnected (2 * k) := by
            have hS_conn' :
                ((H.induce (S_del : Set W)).induce (S : Set (S_del : Set W))).IsVertexConnected
                  (2 * k : ℕ∞) := by
              simpa [Nat.cast_mul] using hS_conn
            exact (Iso.isVertexConnected_iff isoS).mpr hS_conn'
          have hS'_fintype : Fintype.card (S' : Set W) = #S' := Fintype.card_coe S'
          have hS'_linked : IsLinked k (H.induce (S' : Set W)) :=
            ih_n (Fintype.card (S' : Set W)) (by rw [hS'_fintype, ← hn]; exact hS'_lt)
              #(H.induce (S' : Set W)).edgeFinset (H.induce (S' : Set W)) rfl rfl hS'_conn
              (by rw [hS'_fintype]; omega)
              (by rw [hS'_fintype, hS'_edge, hS'_card]; exact hS_edge)
          have hH_linked : IsLinked k H :=
            isLinked_of_isVertexConnected_of_induce hconnH
              (by rw [Set.ncard_coe_finset]; omega) hS'_linked
          exact h_not_linked (hH_linked.2 f)
        let X : Finset W := Finset.univ.image f
        have hX_card : #X = 2 * k := by
          rw [card_image_of_injective _ f.injective, card_univ, Fintype.card_sum, Fintype.card_fin,
            two_mul]
        have h_not_mem_X : ∀ {v : W}, v ∉ X → v ∉ Set.range f := fun hv ⟨z, hz⟩ ↦
          hv (hz ▸ mem_image_of_mem f (mem_univ z))
        have h_contr_common : ∀ {x y : W}, H.Adj x y → x ∉ X → y ∉ X →
            (H.contractEdge s(x, y)).IsVertexConnected (2 * k) →
            33 * k ≤ #(H.neighborFinset x ∩ H.neighborFinset y) := by
          intro x y hxy hxX hyX hconn_c
          by_contra hlt
          push Not at hlt
          have hQ_card : Fintype.card (Quotient (edgeSetoid s(x, y))) + 1 = Fintype.card W :=
            hxy.card_quotient_edgeSetoid_add_one
          have hQ_gt : 33 * k < Fintype.card (Quotient (edgeSetoid s(x, y))) := by omega
          have hQ_edge : 33 * k * (Fintype.card (Quotient (edgeSetoid s(x, y))) - 2 * k) <
              #(H.contractEdge s(x, y)).edgeFinset := by
            have hed := hxy.ncard_edgeSet_eq_ncard_contractEdge_add
            rw [← coe_edgeFinset, Set.ncard_coe_finset, ← coe_edgeFinset, Set.ncard_coe_finset]
              at hed
            have hnc : (H.neighborSet x ∩ H.neighborSet y).ncard =
                #(H.neighborFinset x ∩ H.neighborFinset y) := by
              rw [← Set.ncard_coe_finset]
              congr 1
              ext z
              simp
            rw [hnc] at hed
            have hmul : 33 * k * (Fintype.card W - 2 * k) =
                33 * k * (Fintype.card (Quotient (edgeSetoid s(x, y))) - 2 * k) + 33 * k := by
              have : Fintype.card W - 2 * k =
                  (Fintype.card (Quotient (edgeSetoid s(x, y))) - 2 * k) + 1 := by omega
              rw [this, mul_add, mul_one]
            omega
          have hQ_linked : IsLinked k (H.contractEdge s(x, y)) :=
            ih_n (Fintype.card (Quotient (edgeSetoid s(x, y)))) (by omega)
              #(H.contractEdge s(x, y)).edgeFinset (H.contractEdge s(x, y)) rfl rfl
              hconn_c hQ_gt hQ_edge
          exact h_not_linked (isLinked_of_contractEdge_isLinked hxy f
            (h_not_mem_X hxX) (h_not_mem_X hyX) hQ_linked)
        have hfrag := exists_adj_isVertexConnected_contractEdge H hconnH
          (by omega : 4 * k + 1 ≤ H.minDegree) X hX_card.le
        have h_edge_eq : #H.edgeFinset = 33 * k * (Fintype.card W - 2 * k) + 1 := by
          have hex_del : ∃ u v : W, H.Adj u v ∧ u ∉ X ∧ v ∉ X ∧
              (H.contractEdge s(u, v)).IsVertexConnected (2 * k) := by
            rcases hfrag with hconn2 |
                ⟨A, B, _, _, _, _, _, ⟨u, huBA, v, hvBA, huX, hvX, huv⟩, hcontr⟩
            · have hWX : #X < #(Finset.univ \ X) := by
                rw [card_sdiff_of_subset (subset_univ _), card_univ]; omega
              obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < #(Finset.univ \ X))
              have huX : u ∉ X := (mem_sdiff.mp hu).2
              have hNX : #X < #(H.neighborFinset u) := by
                have := H.minDegree_le_degree u
                rw [card_neighborFinset_eq_degree]
                omega
              obtain ⟨v, hv, hvX⟩ : ∃ v ∈ H.neighborFinset u, v ∉ X := by
                by_contra hall; push Not at hall; exact hNX.not_ge (card_le_card hall)
              have huv : H.Adj u v := (mem_neighborFinset H u v).mp hv
              exact ⟨u, v, huv, huX, hvX, isVertexConnected_contractEdge_of_succ hconn2 huv⟩
            · exact ⟨u, v, huv, huX, hvX, hcontr u huBA v hvBA huv⟩
          obtain ⟨u, v, huv, huX, hvX, hconn_c⟩ := hex_del
          have hcom := h_contr_common huv huX hvX hconn_c
          have hconn_del : (H.deleteEdges {s(u, v)}).IsVertexConnected (2 * k) :=
            isVertexConnected_deleteEdges_singleton hconnH huv
              ((Nat.mul_le_mul_right k (by decide : 2 ≤ 33)).trans hcom)
          have hdel_edge := card_edgeFinset_deleteEdges_singleton huv
          by_contra hne
          have hgt : 33 * k * (Fintype.card W - 2 * k) <
              #(H.deleteEdges {s(u, v)}).edgeFinset := by omega
          have hdel_linked : IsLinked k (H.deleteEdges {s(u, v)}) :=
            ih_m #(H.deleteEdges {s(u, v)}).edgeFinset (by omega) (H.deleteEdges {s(u, v)})
              hn rfl hconn_del hWH hgt
          have hle_graph : H.deleteEdges {s(u, v)} ≤ H := deleteEdges_le _
          exact h_not_linked ((hdel_linked.mono hle_graph).2 f)
        have h_small_deg_vertex : ∃ w : W, w ∉ X ∧ H.degree w ≤ 70 * k ∧
            ∃ S₀ : Finset W, S₀ ⊆ H.neighborFinset w \ X ∧ #S₀ ≤ 70 * k ∧ 29 * k ≤ #S₀ ∧
              29 * k ≤ (H.induce (S₀ : Set W)).minDegree := by
          rcases hfrag with hconn2 |
              ⟨A, B, hAB_union, hAB_inter, hAn, hBn, hnoAB, _, hcontr⟩
          · have hsum_le : (Finset.univ \ X).sum (fun v ↦ H.degree v) ≤
                (Finset.univ : Finset W).sum (fun v ↦ H.degree v) :=
              Finset.sum_le_sum_of_subset (Finset.sdiff_subset (s := Finset.univ) (t := X))
            have hsum_deg := H.sum_degrees_eq_twice_card_edges
            rw [h_edge_eq] at hsum_deg
            have hVX_card : #(Finset.univ \ X) = Fintype.card W - 2 * k := by
              rw [card_sdiff_of_subset (subset_univ _), card_univ, hX_card]
            have hex_w : ∃ w ∈ Finset.univ \ X, H.degree w < 70 * k := by
              by_contra hall
              push Not at hall
              have hge_sum : (Finset.univ \ X).sum (fun _ ↦ 70 * k) ≤
                  (Finset.univ \ X).sum (fun v ↦ H.degree v) := Finset.sum_le_sum hall
              rw [Finset.sum_const, smul_eq_mul, hVX_card] at hge_sum
              have h66 : 2 * (33 * k * (Fintype.card W - 2 * k) + 1) <
                  (Fintype.card W - 2 * k) * (70 * k) := by
                have hdiff_ge : 1 ≤ Fintype.card W - 2 * k := by omega
                have hkd : 1 ≤ k * (Fintype.card W - 2 * k) := Nat.mul_pos hk hdiff_ge
                have hleft : 2 * (33 * k * (Fintype.card W - 2 * k) + 1) =
                    66 * (k * (Fintype.card W - 2 * k)) + 2 := by
                  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← Nat.mul_assoc 2 33 k,
                    show 2 * 33 = 66 from rfl, Nat.mul_assoc]
                have hright : (Fintype.card W - 2 * k) * (70 * k) =
                    70 * (k * (Fintype.card W - 2 * k)) := by
                  rw [Nat.mul_comm (Fintype.card W - 2 * k) (70 * k), Nat.mul_assoc]
                rw [hleft, hright]
                omega
              omega
            obtain ⟨w, hw, hw_deg⟩ := hex_w
            have hwX : w ∉ X := (mem_sdiff.mp hw).2
            let S₀ : Finset W := H.neighborFinset w \ X
            have hS₀_card_le : #S₀ ≤ 70 * k := (card_le_card sdiff_subset).trans (by
              rw [card_neighborFinset_eq_degree]; omega)
            have hS₀_card_ge : 29 * k ≤ #S₀ := by
              have h1 : H.degree w - #X ≤ #S₀ := by
                have hs := card_sdiff_add_card_inter (H.neighborFinset w) X
                change #S₀ + #(H.neighborFinset w ∩ X) = #(H.neighborFinset w) at hs
                have := card_le_card (inter_subset_right (s₁ := H.neighborFinset w) (s₂ := X))
                rw [card_neighborFinset_eq_degree] at *
                omega
              have := H.minDegree_le_degree w
              omega
            have : Nonempty (S₀ : Set W) :=
              ⟨⟨(card_pos.mp (by omega)).choose, (card_pos.mp (by omega)).choose_spec⟩⟩
            have hS₀_min : 29 * k ≤ (H.induce (S₀ : Set W)).minDegree := by
              refine (H.induce (S₀ : Set W)).le_minDegree_of_forall_le_degree (29 * k) ?_
              intro ⟨v, hv⟩
              have hvN : v ∈ H.neighborFinset w := (mem_sdiff.mp hv).1
              have hvX : v ∉ X := (mem_sdiff.mp hv).2
              have hwv : H.Adj w v := (mem_neighborFinset H w v).mp hvN
              have hcom := h_contr_common hwv hwX hvX
                (isVertexConnected_contractEdge_of_succ hconn2 hwv)
              have hsub : (H.neighborFinset w ∩ H.neighborFinset v) \ X ⊆
                  ((H.induce (S₀ : Set W)).neighborFinset ⟨v, hv⟩).image Subtype.val := by
                intro z hz
                rw [mem_sdiff, mem_inter, mem_neighborFinset, mem_neighborFinset] at hz
                have hzS₀ : z ∈ S₀ := mem_sdiff.mpr ⟨(mem_neighborFinset H w z).mpr hz.1.1, hz.2⟩
                refine mem_image.mpr ⟨⟨z, hzS₀⟩, ?_, rfl⟩
                exact (mem_neighborFinset _ _ _).mpr
                  (show (H.induce (S₀ : Set W)).Adj ⟨v, hv⟩ ⟨z, hzS₀⟩ from hz.1.2)
              have hle := card_le_card hsub
              rw [card_image_of_injective _ Subtype.val_injective,
                card_neighborFinset_eq_degree] at hle
              have h1 := card_sdiff_add_card_inter (H.neighborFinset w ∩ H.neighborFinset v) X
              have h2 := card_le_card
                (inter_subset_right (s₁ := H.neighborFinset w ∩ H.neighborFinset v) (s₂ := X))
              omega
            exact ⟨w, hwX, hw_deg.le, S₀, Subset.rfl, hS₀_card_le, hS₀_card_ge, hS₀_min⟩
          · have hB_size : H.minDegree + 1 - 2 * k ≤ #(B \ A) := by
              obtain ⟨b, hb⟩ := hBn
              have hsub : H.neighborFinset b ⊆ (B \ A).erase b ∪ (A ∩ B) := by
                intro u hu
                rw [mem_neighborFinset] at hu
                have hu_mem : u ∈ A ∪ B := hAB_union ▸ mem_univ u
                rcases mem_union.mp hu_mem with huA | huB
                · by_cases huB' : u ∈ B
                  · exact mem_union_right _ (mem_inter.mpr ⟨huA, huB'⟩)
                  · exact False.elim (hnoAB u (mem_sdiff.mpr ⟨huA, huB'⟩) b hb hu.symm)
                · by_cases huA' : u ∈ A
                  · exact mem_union_right _ (mem_inter.mpr ⟨huA', huB⟩)
                  · exact mem_union_left _ (mem_erase.mpr ⟨hu.ne.symm, mem_sdiff.mpr ⟨huB, huA'⟩⟩)
              have hdeg := H.minDegree_le_degree b
              have hle := (card_le_card hsub).trans (card_union_le _ _)
              rw [card_neighborFinset_eq_degree, card_erase_of_mem hb] at hle
              omega
            have hex_w : ∃ w ∈ (B \ A) \ X, H.degree w ≤ 70 * k := by
              by_cases hB_small : #(B \ A) ≤ 68 * k
              · have h_non : ((B \ A) \ X).Nonempty := by
                  have h1 := card_sdiff_add_card_inter (B \ A) X
                  have h2 := card_le_card (inter_subset_right (s₁ := B \ A) (s₂ := X))
                  exact card_pos.mp (by omega)
                obtain ⟨w, hw⟩ := h_non
                have hwBA : w ∈ B \ A := (mem_sdiff.mp hw).1
                have hsub : H.neighborFinset w ⊆ B.erase w := by
                  intro u hu
                  rw [mem_neighborFinset] at hu
                  refine mem_erase.mpr ⟨hu.ne.symm, ?_⟩
                  have hu_mem : u ∈ A ∪ B := hAB_union ▸ mem_univ u
                  rcases mem_union.mp hu_mem with huA | huB
                  · by_cases huB' : u ∈ B
                    · exact huB'
                    · exact False.elim (hnoAB u (mem_sdiff.mpr ⟨huA, huB'⟩) w hwBA hu.symm)
                  · exact huB
                have hle := card_le_card hsub
                rw [card_neighborFinset_eq_degree, card_erase_of_mem (mem_sdiff.mp hwBA).1] at hle
                have hB_card : #B = #(B \ A) + #(A ∩ B) := by
                  have h1 := card_sdiff_add_card_inter B A
                  rw [inter_comm] at h1
                  exact h1.symm
                exact ⟨w, hw, by omega⟩
              · push Not at hB_small
                by_contra hnone
                push Not at hnone
                let B' : Finset W := (B \ A) \ X
                have hB'_card : #(B \ A) - 2 * k ≤ #B' := by
                  have h1 := card_sdiff_add_card_inter (B \ A) X
                  change #B' + #((B \ A) ∩ X) = #(B \ A) at h1
                  have h2 := card_le_card (inter_subset_right (s₁ := B \ A) (s₂ := X))
                  omega
                let HB := H.induce (B : Set W)
                have hdeg_eq : ∀ w ∈ B', ∃ hw : w ∈ B, H.degree w = HB.degree ⟨w, hw⟩ := by
                  intro w hw
                  have hwBA : w ∈ B \ A := (mem_sdiff.mp hw).1
                  have hwB : w ∈ B := (mem_sdiff.mp hwBA).1
                  refine ⟨hwB, ?_⟩
                  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
                  have himg : H.neighborFinset w =
                      (HB.neighborFinset ⟨w, hwB⟩).image Subtype.val := by
                    ext u
                    simp only [mem_neighborFinset, mem_image, Subtype.exists, exists_and_right,
                      exists_eq_right, HB]
                    constructor
                    · intro hwu
                      have hu_mem : u ∈ A ∪ B := hAB_union ▸ mem_univ u
                      rcases mem_union.mp hu_mem with huA | huB
                      · by_cases huB' : u ∈ B
                        · exact ⟨huB', hwu⟩
                        · exact False.elim (hnoAB u (mem_sdiff.mpr ⟨huA, huB'⟩) w hwBA hwu.symm)
                      · exact ⟨huB, hwu⟩
                    · rintro ⟨_, hwu⟩; exact hwu
                  rw [himg, card_image_of_injective _ Subtype.val_injective]
                let B'_sub : Finset (B : Set W) := Finset.univ.filter fun x ↦ x.val ∈ B'
                have hB'_sub_card : #B'_sub = #B' := by
                  have himg : B'_sub.image Subtype.val = B' := by
                    ext w
                    simp only [mem_image, mem_filter, mem_univ, true_and, Subtype.exists,
                      exists_and_right, exists_eq_right, B'_sub]
                    exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦
                      ⟨(mem_sdiff.mp (mem_sdiff.mp hw).1).1, hw⟩⟩
                  rw [← himg, card_image_of_injective _ Subtype.val_injective]
                have hsum_B' : #B' * (70 * k + 1) ≤
                    (Finset.univ : Finset (B : Set W)).sum (fun v ↦ HB.degree v) := by
                  have h1 : B'_sub.sum (fun _ ↦ 70 * k + 1) ≤
                      B'_sub.sum (fun v ↦ HB.degree v) := by
                    refine Finset.sum_le_sum fun x hx ↦ ?_
                    rw [mem_filter] at hx
                    obtain ⟨hwB, hdeq⟩ := hdeg_eq x.val hx.2
                    have hx_eq : x = ⟨x.val, hwB⟩ := Subtype.ext rfl
                    rw [hx_eq, ← hdeq]
                    exact hnone x.val hx.2
                  rw [Finset.sum_const, smul_eq_mul, hB'_sub_card] at h1
                  exact h1.trans (Finset.sum_le_sum_of_subset (subset_univ _))
                rw [HB.sum_degrees_eq_twice_card_edges] at hsum_B'
                have hB_eq : #B = #(B \ A) + 2 * k := by
                  have h1 := card_sdiff_add_card_inter B A
                  rw [inter_comm] at h1
                  omega
                have hB_fintype : Fintype.card (B : Set W) = #B := Fintype.card_coe B
                have hB_edge : 33 * k * (Fintype.card (B : Set W) - 2 * k) < #HB.edgeFinset := by
                  rw [hB_fintype]
                  have hlin : 2 * (33 * k * (#B - 2 * k)) < #B' * (70 * k + 1) := by
                    have hsub_eq : #B - 2 * k = #(B \ A) := by omega
                    rw [hsub_eq]
                    have h66_lt : 66 * #(B \ A) + 1 ≤ 70 * (#(B \ A) - 2 * k) := by omega
                    have h66_mul := Nat.mul_le_mul_right k h66_lt
                    calc 2 * (33 * k * #(B \ A))
                        = 66 * #(B \ A) * k := by
                          rw [← Nat.mul_assoc, ← Nat.mul_assoc 2 33 k, show 2 * 33 = 66 from rfl,
                            Nat.mul_assoc 66 k _, Nat.mul_comm k #(B \ A), ← Nat.mul_assoc]
                      _ < (66 * #(B \ A) + 1) * k := by
                          rw [Nat.add_mul, Nat.one_mul]; omega
                      _ ≤ 70 * (#(B \ A) - 2 * k) * k := h66_mul
                      _ = (#(B \ A) - 2 * k) * (70 * k) := by
                          rw [Nat.mul_assoc 70 (#(B \ A) - 2 * k) k, Nat.mul_comm 70 _,
                            Nat.mul_assoc, Nat.mul_comm k 70]
                      _ ≤ #B' * (70 * k + 1) := Nat.mul_le_mul hB'_card (Nat.le_succ _)
                  exact Nat.lt_of_mul_lt_mul_left (hlin.trans_le hsum_B')
                have hB_gt : 33 * k < Fintype.card (B : Set W) := by
                  rw [hB_fintype]; omega
                obtain ⟨S, hS_card, hS_conn, _, hS_edge⟩ :=
                  exists_induce_isVertexConnected_of_card_edgeFinset_gt HB (by omega : 1 ≤ 2 * k)
                    (by omega : 2 * (2 * k) ≤ 33 * k) hB_gt hB_edge
                let S' : Finset W := S.image Subtype.val
                have isoS : HB.induce (S : Set (B : Set W)) ≃g H.induce (S' : Set W) :=
                  { toFun := fun x ↦ ⟨x.val.val, mem_image_of_mem Subtype.val x.property⟩
                    invFun := fun x ↦ ⟨⟨x.val, by
                      obtain ⟨⟨z, hz⟩, _, hzx⟩ := mem_image.mp x.property; exact hzx ▸ hz⟩, by
                      obtain ⟨⟨z, hz⟩, hzS, hzx⟩ := mem_image.mp x.property
                      have hx_eq : (⟨x.val, hzx ▸ hz⟩ : (B : Set W)) = ⟨z, hz⟩ :=
                        Subtype.ext hzx.symm
                      rw [hx_eq]; exact hzS⟩
                    left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
                    right_inv := fun ⟨_, _⟩ ↦ rfl
                    map_rel_iff' := by intro _ _; rfl }
                have hS'_card : #S' = #S := card_image_of_injective _ Subtype.val_injective
                have hS'_lt : #S' < Fintype.card W := by
                  have hsub : S' ⊆ B := fun z hz ↦ by
                    obtain ⟨⟨u, hu⟩, _, rfl⟩ := mem_image.mp hz; exact hu
                  have hB_lt : #B < Fintype.card W := by
                    obtain ⟨a, ha⟩ := hAn
                    have ha_not : a ∉ B := (mem_sdiff.mp ha).2
                    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,
                      fun heq ↦ ha_not (heq.symm ▸ mem_univ a)⟩)
                  exact (card_le_card hsub).trans_lt hB_lt
                have hS'_edge : #(H.induce (S' : Set W)).edgeFinset =
                    #(HB.induce (S : Set (B : Set W))).edgeFinset :=
                  isoS.card_edgeFinset_eq.symm
                have hS'_conn : (H.induce (S' : Set W)).IsVertexConnected (2 * k) := by
                  have hS_conn' : (HB.induce (S : Set (B : Set W))).IsVertexConnected
                      (2 * k : ℕ∞) := by
                    simpa [Nat.cast_mul] using hS_conn
                  exact (Iso.isVertexConnected_iff isoS).mpr hS_conn'
                have hS'_fintype : Fintype.card (S' : Set W) = #S' := Fintype.card_coe S'
                have hS'_linked : IsLinked k (H.induce (S' : Set W)) :=
                  ih_n (Fintype.card (S' : Set W)) (by rw [hS'_fintype, ← hn]; exact hS'_lt)
                    #(H.induce (S' : Set W)).edgeFinset (H.induce (S' : Set W)) rfl rfl hS'_conn
                    (by rw [hS'_fintype]; omega)
                    (by rw [hS'_fintype, hS'_edge, hS'_card]; exact hS_edge)
                have hH_linked : IsLinked k H :=
                  isLinked_of_isVertexConnected_of_induce hconnH
                    (by rw [Set.ncard_coe_finset]; omega) hS'_linked
                exact h_not_linked (hH_linked.2 f)
            obtain ⟨w, hw, hw_deg⟩ := hex_w
            have hwBA : w ∈ B \ A := (mem_sdiff.mp hw).1
            have hwX : w ∉ X := (mem_sdiff.mp hw).2
            let S₀ : Finset W := (H.neighborFinset w ∩ (B \ A)) \ X
            have hS₀_sub : S₀ ⊆ H.neighborFinset w \ X := by
              intro z hz
              rw [mem_sdiff, mem_inter] at hz
              exact mem_sdiff.mpr ⟨hz.1.1, hz.2⟩
            have hS₀_card_le : #S₀ ≤ 70 * k := (card_le_card hS₀_sub).trans (by
              have := card_le_card (sdiff_subset (s := H.neighborFinset w) (t := X))
              rw [card_neighborFinset_eq_degree] at this
              omega)
            have hS₀_card_ge : 29 * k ≤ #S₀ := by
              have hcov : H.neighborFinset w ⊆ S₀ ∪ (A ∩ B) ∪ X := by
                intro z hz
                by_cases hzX : z ∈ X
                · exact mem_union_right _ hzX
                · refine mem_union_left _ ?_
                  rw [mem_neighborFinset] at hz
                  have hz_mem : z ∈ A ∪ B := hAB_union ▸ mem_univ z
                  rcases mem_union.mp hz_mem with hzA | hzB
                  · by_cases hzB' : z ∈ B
                    · exact mem_union_right _ (mem_inter.mpr ⟨hzA, hzB'⟩)
                    · exact False.elim (hnoAB z (mem_sdiff.mpr ⟨hzA, hzB'⟩) w hwBA hz.symm)
                  · by_cases hzA' : z ∈ A
                    · exact mem_union_right _ (mem_inter.mpr ⟨hzA', hzB⟩)
                    · exact mem_union_left _ (mem_sdiff.mpr
                        ⟨mem_inter.mpr ⟨(mem_neighborFinset H w z).mpr hz,
                          mem_sdiff.mpr ⟨hzB, hzA'⟩⟩, hzX⟩)
              have hc := (card_le_card hcov).trans
                ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
              rw [card_neighborFinset_eq_degree] at hc
              have := H.minDegree_le_degree w
              omega
            have : Nonempty (S₀ : Set W) :=
              ⟨⟨(card_pos.mp (by omega)).choose, (card_pos.mp (by omega)).choose_spec⟩⟩
            have hS₀_min : 29 * k ≤ (H.induce (S₀ : Set W)).minDegree := by
              refine (H.induce (S₀ : Set W)).le_minDegree_of_forall_le_degree (29 * k) ?_
              intro ⟨v, hv⟩
              have hvBA : v ∈ B \ A := (mem_inter.mp (mem_sdiff.mp hv).1).2
              have hvX : v ∉ X := (mem_sdiff.mp hv).2
              have hwv : H.Adj w v :=
                (mem_neighborFinset H w v).mp (mem_inter.mp (mem_sdiff.mp hv).1).1
              have hcom := h_contr_common hwv hwX hvX (hcontr w hwBA v hvBA hwv)
              have hcov : (H.neighborFinset w ∩ H.neighborFinset v) ⊆
                  ((H.induce (S₀ : Set W)).neighborFinset ⟨v, hv⟩).image Subtype.val ∪
                    (A ∩ B) ∪ X := by
                intro z hz
                rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hz
                by_cases hzX : z ∈ X
                · exact mem_union_right _ hzX
                · refine mem_union_left _ ?_
                  have hz_mem : z ∈ A ∪ B := hAB_union ▸ mem_univ z
                  rcases mem_union.mp hz_mem with hzA | hzB
                  · by_cases hzB' : z ∈ B
                    · exact mem_union_right _ (mem_inter.mpr ⟨hzA, hzB'⟩)
                    · exact False.elim (hnoAB z (mem_sdiff.mpr ⟨hzA, hzB'⟩) w hwBA hz.1.symm)
                  · by_cases hzA' : z ∈ A
                    · exact mem_union_right _ (mem_inter.mpr ⟨hzA', hzB⟩)
                    · have hzS₀ : z ∈ S₀ := mem_sdiff.mpr
                        ⟨mem_inter.mpr ⟨(mem_neighborFinset H w z).mpr hz.1,
                          mem_sdiff.mpr ⟨hzB, hzA'⟩⟩, hzX⟩
                      refine mem_union_left _ (mem_image.mpr ⟨⟨z, hzS₀⟩, ?_, rfl⟩)
                      exact (mem_neighborFinset _ _ _).mpr
                        (show (H.induce (S₀ : Set W)).Adj ⟨v, hv⟩ ⟨z, hzS₀⟩ from hz.2)
              have hc := (card_le_card hcov).trans
                ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
              rw [card_image_of_injective _ Subtype.val_injective,
                card_neighborFinset_eq_degree] at hc
              omega
            exact ⟨w, hwX, hw_deg, S₀, hS₀_sub, hS₀_card_le, hS₀_card_ge, hS₀_min⟩
        obtain ⟨_, _, _, S₀, _, hS₀_le, hS₀_ge, hS₀_min⟩ := h_small_deg_vertex
        let H₀ := H.induce (S₀ : Set W)
        have hS₀_card : Fintype.card (S₀ : Set W) = #S₀ := Fintype.card_coe S₀
        have hH₀_min : 29 * k ≤ H₀.minDegree := by convert hS₀_min
        by_cases hH₀_conn : H₀.IsVertexConnected (10 * k)
        · have hS₀_2k : 2 * k ≤ Fintype.card (S₀ : Set W) := by rw [hS₀_card]; omega
          have hS₀_deg :
              Fintype.card (S₀ : Set W) + 4 * (3 * (4 - 1) * (k - 1)) <
                4 * (H₀.minDegree + 1) := by
            rw [hS₀_card]; omega
          have hH₀_linked : IsLinked k H₀ :=
            isLinked_of_isVertexConnected_of_minDegree H₀ 4 hk (by omega : 2 ≤ 4) hS₀_2k
              (hH₀_conn.anti
                (by exact_mod_cast (by omega : 3 * (4 - 1) * (k - 1) + 1 ≤ 10 * k)))
              hS₀_deg
          have hH_linked : IsLinked k H :=
            isLinked_of_isVertexConnected_of_induce hconnH
              (by rw [Set.ncard_coe_finset]; omega) hH₀_linked
          exact h_not_linked (hH_linked.2 f)
        · have hS₀_V : 10 * k + 1 ≤ Fintype.card (S₀ : Set W) := by rw [hS₀_card]; omega
          obtain ⟨C, D, hCD_union, hCD_inter, hCn, hDn, hnoCD⟩ :=
            exists_separation_of_not_isVertexConnected H₀ hS₀_V hH₀_conn
          have hCD_sum : #(C \ D) + #(D \ C) ≤ #S₀ := by
            have hdisj : Disjoint (C \ D) (D \ C) := by
              rw [Finset.disjoint_left]
              intro z hz1 hz2
              exact (mem_sdiff.mp hz1).2 (mem_sdiff.mp hz2).1
            have hle := card_le_card (subset_univ ((C \ D) ∪ (D \ C)))
            rw [card_union_of_disjoint hdisj, card_univ, hS₀_card] at hle
            exact hle
          have hex_side : ∃ U : Finset (S₀ : Set W), U.Nonempty ∧ #U ≤ 35 * k ∧
              ∀ z ∈ U, H₀.neighborFinset z ⊆ U ∪ (C ∩ D) := by
            by_cases hC_le : #(C \ D) ≤ 35 * k
            · refine ⟨C \ D, hCn, hC_le, fun z hz y hy ↦ ?_⟩
              rw [mem_neighborFinset] at hy
              have hy_mem : y ∈ C ∪ D := hCD_union ▸ mem_univ y
              rcases mem_union.mp hy_mem with hyC | hyD
              · by_cases hyD' : y ∈ D
                · exact mem_union_right _ (mem_inter.mpr ⟨hyC, hyD'⟩)
                · exact mem_union_left _ (mem_sdiff.mpr ⟨hyC, hyD'⟩)
              · by_cases hyC' : y ∈ C
                · exact mem_union_right _ (mem_inter.mpr ⟨hyC', hyD⟩)
                · exact False.elim (hnoCD z hz y (mem_sdiff.mpr ⟨hyD, hyC'⟩) hy)
            · refine ⟨D \ C, hDn, by omega, fun z hz y hy ↦ ?_⟩
              rw [mem_neighborFinset] at hy
              have hy_mem : y ∈ C ∪ D := hCD_union ▸ mem_univ y
              rcases mem_union.mp hy_mem with hyC | hyD
              · by_cases hyD' : y ∈ D
                · exact mem_union_right _ (mem_inter.mpr ⟨hyC, hyD'⟩)
                · exact False.elim (hnoCD y (mem_sdiff.mpr ⟨hyC, hyD'⟩) z hz hy.symm)
              · by_cases hyC' : y ∈ C
                · exact mem_union_right _ (mem_inter.mpr ⟨hyC', hyD⟩)
                · exact mem_union_left _ (mem_sdiff.mpr ⟨hyD, hyC'⟩)
          obtain ⟨U, hUn, hU_le, hU_closed⟩ := hex_side
          let H₁ := H₀.induce (U : Set (S₀ : Set W))
          have hU_card : Fintype.card (U : Set (S₀ : Set W)) = #U := Fintype.card_coe U
          have hU_non : Nonempty (U : Set (S₀ : Set W)) := ⟨⟨hUn.choose, hUn.choose_spec⟩⟩
          have hH₁_min : 19 * k + 1 ≤ H₁.minDegree := by
            refine H₁.le_minDegree_of_forall_le_degree (19 * k + 1) ?_
            intro ⟨z, hz⟩
            have hcov : H₀.neighborFinset z ⊆
                (H₁.neighborFinset ⟨z, hz⟩).image Subtype.val ∪ (C ∩ D) := by
              intro y hy
              rcases mem_union.mp (hU_closed z hz hy) with hyU | hyCD
              · refine mem_union_left _ (mem_image.mpr ⟨⟨y, hyU⟩, ?_, rfl⟩)
                exact (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset H₀ z y).mp hy)
              · exact mem_union_right _ hyCD
            have hc := (card_le_card hcov).trans (card_union_le _ _)
            rw [card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree,
              card_neighborFinset_eq_degree] at hc
            have := H₀.minDegree_le_degree z
            omega
          have hU_ge : 2 * k ≤ Fintype.card (U : Set (S₀ : Set W)) := by
            obtain ⟨z₀⟩ := hU_non
            have h1 := H₁.minDegree_le_degree z₀
            have h2 := H₁.degree_lt_card_verts z₀
            omega
          have hH₁_linked : IsLinked k H₁ :=
            isLinked_of_two_mul_minDegree H₁ hU_ge (by rw [hU_card]; omega)
          let S₁ : Finset W := U.image Subtype.val
          have iso₁ : H₁ ≃g H.induce (S₁ : Set W) :=
            { toFun := fun x ↦ ⟨x.val.val, mem_image_of_mem Subtype.val x.property⟩
              invFun := fun x ↦ ⟨⟨x.val, by
                obtain ⟨⟨u, hu⟩, _, hux⟩ := mem_image.mp x.property; exact hux ▸ hu⟩, by
                obtain ⟨⟨u, hu⟩, huU, hux⟩ := mem_image.mp x.property
                have hx_eq : (⟨x.val, hux ▸ hu⟩ : (S₀ : Set W)) = ⟨u, hu⟩ :=
                  Subtype.ext hux.symm
                rw [hx_eq]; exact huU⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
              right_inv := fun ⟨_, _⟩ ↦ rfl
              map_rel_iff' := by intro _ _; rfl }
          have hS₁_linked : IsLinked k (H.induce (S₁ : Set W)) :=
            (Iso.isLinked_iff iso₁).mpr hH₁_linked
          have hS₁_card : 2 * k ≤ (S₁ : Set W).ncard := by
            rw [Set.ncard_coe_finset, card_image_of_injective _ Subtype.val_injective]
            simpa [hU_card] using hU_ge
          have hH_linked : IsLinked k H :=
            isLinked_of_isVertexConnected_of_induce hconnH hS₁_card hS₁_linked
          exact h_not_linked (hH_linked.2 f)
  exact hmain (Fintype.card V) #G.edgeFinset G rfl rfl hconn hV hedge

end LinearLinked

end SimpleGraph
