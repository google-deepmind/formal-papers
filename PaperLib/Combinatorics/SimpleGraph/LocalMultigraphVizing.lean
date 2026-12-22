module

public import Mathlib.Combinatorics.Graph.Delete
public import TauCeti.Combinatorics.Graph.LineGraph

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Local Hub Multigraph Vizing Extension Theorem

This module proves a local hub-vertex extension form of Vizing's multigraph edge-coloring theorem
on Mathlib's canonical multigraph carrier `Graph α β`, using the `Graph.EdgeColoring`,
`Graph.lineGraph`, and `Graph.incidenceCount` APIs.

Given a loopless multigraph `G` with finitely many edges, a hub vertex `x`, and a color budget `k`,
suppose that:
1. the vertex-deleted multigraph `G.deleteVerts {x}` admits a proper `k`-edge-coloring,
2. the incidence count at `x` satisfies `G.incidenceCount x ≤ k`, and
3. every vertex `y ∈ V(G)` with `y ≠ x` satisfies
   `G.incidenceCount y + μ(x, y) ≤ k`, where `μ(x, y) = {e | G.IsLink e x y}.ncard`.

Then `G` itself admits a proper `k`-edge-coloring, and hence
`G.lineGraph.chromaticNumber ≤ (k : ℕ∞)`. All proofs use only standard Lean axioms.

## Main declarations

- `Graph.nonempty_edgeColoring_of_hub_bound`: extends a `Fin k`-edge-coloring of
  `G.deleteVerts {x}` to `G` under the local degree-plus-multiplicity bound at hub `x`.
- `Graph.chromaticNumber_lineGraph_le_of_hub_bound`: corresponding chromatic-index bound
  `G.lineGraph.chromaticNumber ≤ (k : ℕ∞)`.
- `Graph.hubStarGraph`: a concrete `4`-vertex, `5`-edge loopless multigraph where global Vizing
  gives `Δ + μ = 4 + 2 = 6`, while the local hub bound at `0` yields the sharp chromatic index `4`,
  verified via `Graph.nonempty_edgeColoring_hubStarGraph_four`,
  `Graph.not_nonempty_edgeColoring_hubStarGraph_three`, and
  `Graph.chromaticNumber_lineGraph_hubStarGraph`.
-/

public section

open Set Finset

namespace Graph

/-! ### Partial edge colorings, linear fans, multifans, and Kempe swaps -/

section LocalHubVizingProof

variable {α β κ : Type*}

/-- A valid partial edge coloring `c : β → Option κ` of `G`: every colored edge belongs to `E(G)`,
and distinct edges sharing a common endpoint receive distinct colors. -/
private def IsValidPartial (G : Graph α β) (c : β → Option κ) : Prop :=
  (∀ e, (c e).isSome → e ∈ E(G)) ∧
  ∀ e₁ e₂ x a, G.Inc e₁ x → G.Inc e₂ x → c e₁ = some a → c e₂ = some a → e₁ = e₂

/-- A color `a` is *free* (missing) at vertex `v` under the partial edge coloring `c`. -/
private def IsFree (G : Graph α β) (c : β → Option κ) (v : α) (a : κ) : Prop :=
  ∀ e, G.Inc e v → c e ≠ some a

private lemma isValidPartial_update_none [DecidableEq β] {G : Graph α β} {c : β → Option κ}
    (hc : IsValidPartial G c) (e₀ : β) :
    IsValidPartial G (Function.update c e₀ none) := by
  refine ⟨fun e he ↦ ?_, fun e₁ e₂ x a h₁ h₂ hc₁ hc₂ ↦ ?_⟩
  · by_cases h : e = e₀
    · simp [h] at he
    · exact hc.1 e (by simpa [h] using he)
  · by_cases h₁' : e₁ = e₀
    · simp [h₁'] at hc₁
    · by_cases h₂' : e₂ = e₀
      · simp [h₂'] at hc₂
      · exact hc.2 e₁ e₂ x a h₁ h₂ (by simpa [h₁'] using hc₁) (by simpa [h₂'] using hc₂)

private lemma isValidPartial_update_some [DecidableEq β] {G : Graph α β} {c : β → Option κ}
    (hc : IsValidPartial G c) {e₀ : β} {x y : α} {a : κ}
    (hlink : G.IsLink e₀ x y) (hx : IsFree G c x a) (hy : IsFree G c y a) :
    IsValidPartial G (Function.update c e₀ (some a)) := by
  refine ⟨fun e he ↦ ?_, fun e₁ e₂ z b h₁ h₂ hc₁ hc₂ ↦ ?_⟩
  · by_cases h : e = e₀
    · exact h ▸ hlink.edge_mem
    · exact hc.1 e (by simpa [h] using he)
  · by_cases h₁' : e₁ = e₀ <;> by_cases h₂' : e₂ = e₀
    · exact h₁'.trans h₂'.symm
    · rw [h₁', Function.update_self] at hc₁
      rw [Function.update_of_ne h₂'] at hc₂
      have hb : a = b := Option.some.inj hc₁
      exact ((h₁' ▸ h₁).eq_or_eq_of_isLink hlink).elim
        (fun hzx ↦ (hx e₂ (hzx ▸ h₂) (hb ▸ hc₂)).elim)
        (fun hzy ↦ (hy e₂ (hzy ▸ h₂) (hb ▸ hc₂)).elim)
    · rw [Function.update_of_ne h₁'] at hc₁
      rw [h₂', Function.update_self] at hc₂
      have hb : a = b := Option.some.inj hc₂
      exact ((h₂' ▸ h₂).eq_or_eq_of_isLink hlink).elim
        (fun hzx ↦ (hx e₁ (hzx ▸ h₁) (hb ▸ hc₁)).elim)
        (fun hzy ↦ (hy e₁ (hzy ▸ h₁) (hb ▸ hc₁)).elim)
    · exact hc.2 e₁ e₂ z b h₁ h₂ (by simpa [h₁'] using hc₁) (by simpa [h₂'] using hc₂)

private lemma isFree_update_none [DecidableEq β] {G : Graph α β} {c : β → Option κ}
    {v : α} {a : κ} (hfree : IsFree G c v a) (e₀ : β) :
    IsFree G (Function.update c e₀ none) v a := by
  intro e he hcol
  by_cases h : e = e₀
  · simp [h] at hcol
  · exact hfree e he (by simpa [h] using hcol)

/-- A *linear fan* at vertex `x`: a nonempty list `L` of `(edge, neighbor)` pairs with pairwise
distinct neighbors of `x` such that `L[0].1` is uncolored and for each `i + 1 < L.length`, the
edge `L[i + 1].1` is colored with a color free at `L[i].2`. -/
private def IsLinearFan (G : Graph α β) (c : β → Option κ) (x : α) (L : List (β × α)) : Prop :=
  (L.map Prod.snd).Nodup ∧
  (∀ p ∈ L, G.IsLink p.1 x p.2) ∧
  L ≠ [] ∧
  (∀ h0 : L ≠ [], c (L[0]'(List.length_pos_of_ne_nil h0)).1 = none) ∧
  ∀ (i : ℕ) (hi : i + 1 < L.length),
    ∃ a : κ, c (L[i + 1]'hi).1 = some a ∧ IsFree G c (L[i]'(Nat.lt_of_succ_lt hi)).2 a

private lemma isLinearFan_take {G : Graph α β} {c : β → Option κ} {x : α} {L : List (β × α)}
    (hL : IsLinearFan G c x L) {q : ℕ} (hq : q < L.length) :
    IsLinearFan G c x (L.take (q + 1)) := by
  obtain ⟨hnodup, hlink, hne, h0, hstep⟩ := hL
  have hlen : (L.take (q + 1)).length = q + 1 := List.length_take_of_le hq
  have hne' : L.take (q + 1) ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  refine ⟨by rw [List.map_take]; exact hnodup.take,
    fun p hp ↦ hlink p (List.mem_of_mem_take hp), hne',
    fun _ ↦ by simpa [List.getElem_take] using h0 hne, fun i hi ↦ ?_⟩
  have hi' : i + 1 < L.length := lt_of_lt_of_le (by omega) hq
  simpa [List.getElem_take] using hstep i hi'

/-- Shifting a linear fan `L` when a color `γ` is free at both `x` and the last neighbor of `L`
extends the partial coloring to cover `L[0].1`. -/
private lemma shiftLinearFan_and_color {G : Graph α β} [G.Loopless] (x : α) (γ : κ) :
    ∀ (L : List (β × α)) (c : β → Option κ) (hLne : L ≠ []),
      IsValidPartial G c →
      IsLinearFan G c x L →
      IsFree G c x γ →
      IsFree G c (L.getLast hLne).2 γ →
      ∃ c' : β → Option κ, IsValidPartial G c' ∧
        ∀ e, (c' e).isSome ↔ e = (L[0]'(List.length_pos_of_ne_nil hLne)).1 ∨ (c e).isSome
  | [], _, hLne, _, _, _, _ => False.elim (hLne rfl)
  | [(e₀, y₀)], c, _, hc, hfan, hxγ, hyγ => by
    classical
    refine ⟨Function.update c e₀ (some γ),
      isValidPartial_update_some hc (hfan.2.1 (e₀, y₀) (by simp)) hxγ hyγ, fun e ↦ ?_⟩
    by_cases he : e = e₀ <;> simp [he]
  | (e₀, y₀) :: (e₁, y₁) :: rest, c, _, hc, hfan, hxγ, hyγ => by
    classical
    obtain ⟨hnodup, hlink, _, _, hstep⟩ := hfan
    obtain ⟨a₁, ha₁_col, ha₁_free⟩ := hstep 0 (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at ha₁_col ha₁_free
    have hlink0 : G.IsLink e₀ x y₀ := hlink (e₀, y₀) (by simp)
    have hlink1 : G.IsLink e₁ x y₁ := hlink (e₁, y₁) (by simp)
    have hy₀_notMem : y₀ ∉ ((e₁, y₁) :: rest).map Prod.snd := (List.nodup_cons.1 hnodup).1
    have hy₁_notMem : y₁ ∉ rest.map Prod.snd :=
      (List.nodup_cons.1 (List.nodup_cons.1 hnodup).2).1
    have he₁_ne_e₀ : e₁ ≠ e₀ := fun heq ↦
      hy₀_notMem (List.mem_cons.2 (Or.inl (hlink0.right_unique (heq ▸ hlink1))))
    let c₀ := Function.update c e₁ none
    have hc₀ : IsValidPartial G c₀ := isValidPartial_update_none hc e₁
    have hc₀_x : IsFree G c₀ x a₁ := fun e he hcol ↦ by
      by_cases h : e = e₁
      · simp [c₀, h] at hcol
      · exact h (hc.2 e e₁ x a₁ he hlink1.inc_left (by simpa [c₀, h] using hcol) ha₁_col)
    let c₁ := Function.update c₀ e₀ (some a₁)
    have hc₁ : IsValidPartial G c₁ :=
      isValidPartial_update_some hc₀ hlink0 hc₀_x (isFree_update_none ha₁_free e₁)
    have hc₁_free_of_ne : ∀ v, v ≠ x → v ≠ y₀ → ∀ δ, IsFree G c v δ → IsFree G c₁ v δ := by
      intro v hvx hvy₀ δ hfree e he hcol
      have hne0 : e ≠ e₀ := fun heq ↦ (he.eq_or_eq_of_isLink (heq ▸ hlink0)).elim hvx hvy₀
      exact isFree_update_none hfree e₁ e he (by simpa [c₁, hne0] using hcol)
    have hxγ₁ : IsFree G c₁ x γ := fun e he hcol ↦ by
      by_cases h : e = e₀
      · exact hxγ e₁ hlink1.inc_left
          (Option.some.inj (by simpa [c₁, h] using hcol) ▸ ha₁_col)
      · exact isFree_update_none hxγ e₁ e he (by simpa [c₁, h] using hcol)
    have hfan₁ : IsLinearFan G c₁ x ((e₁, y₁) :: rest) := by
      refine ⟨(List.nodup_cons.1 hnodup).2, fun p hp ↦ hlink p (by simp [hp]),
        List.cons_ne_nil _ _, fun _ ↦ by simp [c₁, c₀, he₁_ne_e₀], fun i hi ↦ ?_⟩
      obtain ⟨a, ha_col, ha_free⟩ := hstep (i + 1) (by simpa using hi)
      simp only [List.getElem_cons_succ] at ha_col ha_free
      have hp_mem : rest[i]'(by simpa using hi) ∈ rest := List.getElem_mem _
      have hp_link : G.IsLink (rest[i]'(by simpa using hi)).1 x (rest[i]'(by simpa using hi)).2 :=
        hlink _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp_mem))
      have he0 : (rest[i]'(by simpa using hi)).1 ≠ e₀ := fun heq ↦
        hy₀_notMem (List.mem_cons_of_mem _
          (hlink0.right_unique (heq ▸ hp_link) ▸ List.mem_map_of_mem hp_mem))
      have he1 : (rest[i]'(by simpa using hi)).1 ≠ e₁ := fun heq ↦
        hy₁_notMem (hlink1.right_unique (heq ▸ hp_link) ▸ List.mem_map_of_mem hp_mem)
      have hmem : ((e₁, y₁) :: rest)[i]'(Nat.lt_of_succ_lt hi) ∈ (e₁, y₁) :: rest :=
        List.getElem_mem _
      exact ⟨a, by simp only [List.getElem_cons_succ]; simpa [c₁, c₀, he0, he1] using ha_col,
        hc₁_free_of_ne _ (hlink _ (List.mem_cons_of_mem _ hmem)).ne.symm
          (fun h ↦ hy₀_notMem (h ▸ List.mem_map_of_mem hmem)) a ha_free⟩
    have hlast_mem := List.getLast_mem (List.cons_ne_nil (e₁, y₁) rest)
    have hyγ₁ : IsFree G c₁ (((e₁, y₁) :: rest).getLast (List.cons_ne_nil _ _)).2 γ :=
      hc₁_free_of_ne _ (hlink _ (List.mem_cons_of_mem _ hlast_mem)).ne.symm
        (fun h ↦ hy₀_notMem (h ▸ List.mem_map_of_mem hlast_mem)) γ
        (by simpa [List.getLast_cons (List.cons_ne_nil _ _)] using hyγ)
    obtain ⟨c', hc', hsupp⟩ :=
      shiftLinearFan_and_color x γ ((e₁, y₁) :: rest) c₁ (List.cons_ne_nil _ _) hc₁ hfan₁ hxγ₁ hyγ₁
    refine ⟨c', hc', fun e ↦ ?_⟩
    rw [hsupp e]
    simp only [List.getElem_cons_zero]
    by_cases he0 : e = e₀
    · simp [he0, c₁]
    · by_cases he1 : e = e₁
      · simp [he1, ha₁_col]
      · simp [c₁, c₀, he0, he1]

/-- A *multifan* at vertex `x`: a nonempty list `F` of `(edge, neighbor)` pairs with pairwise
distinct neighbors of `x` such that `F[0].1` is uncolored and every later edge `F[i].1` (`i > 0`)
is colored with a color free at some earlier neighbor `F[p].2` (`p < i`). -/
private def IsMultifan (G : Graph α β) (c : β → Option κ) (x : α) (F : List (β × α)) : Prop :=
  (F.map Prod.snd).Nodup ∧
  (∀ p ∈ F, G.IsLink p.1 x p.2) ∧
  F ≠ [] ∧
  (∀ h0 : F ≠ [], c (F[0]'(List.length_pos_of_ne_nil h0)).1 = none) ∧
  ∀ (i : ℕ) (hi : i < F.length), i ≠ 0 →
    ∃ p, ∃ hp : p < i, ∃ a : κ, c (F[i]'hi).1 = some a ∧ IsFree G c (F[p]'(lt_trans hp hi)).2 a

/-- Following parent pointers backwards from index `m` in a multifan `F` extracts a linear subfan
from `F[0]` to `F[m]`. -/
private lemma exists_isLinearFan_of_isMultifan {G : Graph α β} {c : β → Option κ} {x : α}
    {F : List (β × α)} (hF : IsMultifan G c x F) :
    ∀ (m : ℕ) (hm : m < F.length),
      ∃ (L : List (β × α)) (hL : IsLinearFan G c x L),
        L[0]'(List.length_pos_of_ne_nil hL.2.2.1) = F[0]'(List.length_pos_of_ne_nil hF.2.2.1) ∧
        L.getLast hL.2.2.1 = F[m]'hm ∧
        ∀ q ∈ L, ∃ k ≤ m, ∃ hk : k < F.length, q = F[k]'hk := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨[F[0]'hm], ⟨List.nodup_singleton _, fun q hq ↦ ?_, List.cons_ne_nil _ _,
        fun _ ↦ hF.2.2.2.1 hF.2.2.1, fun i hi ↦ by simp at hi⟩, rfl, rfl, fun q hq ↦ ?_⟩
      · rw [List.mem_singleton.1 hq]; exact hF.2.1 _ (List.getElem_mem _)
      · exact ⟨0, le_rfl, hm, List.mem_singleton.1 hq⟩
    · obtain ⟨p, hpm, a, ha_col, ha_free⟩ := hF.2.2.2.2 m hm hm0
      obtain ⟨L, hL, hL0, hLlast, hLsub⟩ := ih p hpm (lt_trans hpm hm)
      have hLne : L ≠ [] := hL.2.2.1
      have hLpos : 0 < L.length := List.length_pos_of_ne_nil hLne
      have hnotMem : (F[m]'hm).2 ∉ L.map Prod.snd := by
        intro hmem
        obtain ⟨q, hqL, hqeq⟩ := List.mem_map.1 hmem
        obtain ⟨k, hkp, hkF, rfl⟩ := hLsub q hqL
        have hkm : k = m := (List.Nodup.getElem_inj_iff hF.1
          (i := k) (hi := by simpa using hkF) (j := m) (hj := by simpa using hm)).1
          (by simpa using hqeq)
        omega
      let L' := L ++ [F[m]'hm]
      have hL'ne : L' ≠ [] := List.append_ne_nil_of_right_ne_nil L (List.cons_ne_nil _ _)
      have hL'fan : IsLinearFan G c x L' := by
        refine ⟨?_, fun q hq ↦ ?_, hL'ne,
          fun _ ↦ by simpa [L', List.getElem_append_left hLpos] using hL.2.2.2.1 hLne,
          fun i hi ↦ ?_⟩
        · rw [List.map_append, List.map_singleton]
          refine List.nodup_append.2 ⟨hL.1, List.nodup_singleton _, fun v hv w hw hvw ↦ ?_⟩
          subst hvw
          exact hnotMem (List.mem_singleton.1 hw ▸ hv)
        · rcases List.mem_append.1 hq with hq | hq
          · exact hL.2.1 q hq
          · rw [List.mem_singleton.1 hq]; exact hF.2.1 _ (List.getElem_mem _)
        · rw [List.length_append, List.length_singleton] at hi
          by_cases hil : i + 1 < L.length
          · simpa [L', List.getElem_append_left hil,
              List.getElem_append_left (Nat.lt_of_succ_lt hil)] using hL.2.2.2.2 i hil
          · have hi_eq : i + 1 = L.length := by omega
            have hi_lt : i < L.length := by omega
            have hlast : L[i]'hi_lt = L.getLast hLne := by
              rw [List.getLast_eq_getElem]; congr 1; omega
            exact ⟨a, by simp [L', hi_eq, ha_col],
              by simpa [L', List.getElem_append_left hi_lt, hlast, hLlast] using ha_free⟩
      refine ⟨L', hL'fan, by simpa [L', List.getElem_append_left hLpos] using hL0,
        by simp [L'], fun q hq ↦ ?_⟩
      rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨k, hkp, hkF, rfl⟩ := hLsub q hq
        exact ⟨k, le_trans hkp (Nat.le_of_lt hpm), hkF, rfl⟩
      · exact ⟨m, le_rfl, hm, List.mem_singleton.1 hq⟩

/-- Every uncolored edge `e₀` linking `x` and `y₀` extends to a maximum-length multifan at `x`. -/
private lemma exists_max_isMultifan {G : Graph α β} [Finite E(G)] {c : β → Option κ}
    {e₀ : β} {x y₀ : α} (hlink : G.IsLink e₀ x y₀) (hnone : c e₀ = none) :
    ∃ (F : List (β × α)) (hF : IsMultifan G c x F),
      F[0]'(List.length_pos_of_ne_nil hF.2.2.1) = (e₀, y₀) ∧
      ∀ (F' : List (β × α)) (hF' : IsMultifan G c x F'),
        F'[0]'(List.length_pos_of_ne_nil hF'.2.2.1) = (e₀, y₀) → F'.length ≤ F.length := by
  classical
  have _ : Fintype E(G) := Fintype.ofFinite E(G)
  let P : ℕ → Prop := fun n ↦
    ∃ (F : List (β × α)) (hF : IsMultifan G c x F),
      F.length = n ∧ F[0]'(List.length_pos_of_ne_nil hF.2.2.1) = (e₀, y₀)
  have hP1 : P 1 :=
    ⟨[(e₀, y₀)], ⟨List.nodup_singleton _, fun p hp ↦ by simpa [List.mem_singleton.1 hp] using hlink,
      List.cons_ne_nil _ _, fun _ ↦ hnone, fun i hi hi0 ↦ by simp at hi; omega⟩, rfl, rfl⟩
  let S : Finset ℕ := (Finset.range (Fintype.card E(G) + 1)).filter P
  have h1_lt : 1 < Fintype.card E(G) + 1 :=
    Nat.succ_lt_succ (Fintype.card_pos_iff.2 ⟨⟨e₀, hlink.edge_mem⟩⟩)
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_filter.2 ⟨Finset.mem_range.2 h1_lt, hP1⟩⟩
  obtain ⟨F, hF, hFlen, hF0⟩ := (Finset.mem_filter.1 (Finset.max'_mem S hS_ne)).2
  refine ⟨F, hF, hF0, fun F' hF' hF'0 ↦ ?_⟩
  have hlen_le : F'.length ≤ Fintype.card E(G) := by
    have hinj : Function.Injective (fun i : Fin F'.length ↦
        (⟨(F'[i]).1, (hF'.2.1 _ (List.getElem_mem _)).edge_mem⟩ : E(G))) := by
      intro i j hij
      have heq : (F'[i]).1 = (F'[j]).1 := congrArg Subtype.val hij
      have hy : (F'[i]).2 = (F'[j]).2 :=
        (hF'.2.1 _ (List.getElem_mem _)).right_unique
          (heq ▸ hF'.2.1 _ (List.getElem_mem _))
      exact Fin.ext ((List.Nodup.getElem_inj_iff hF'.1
        (i := i.val) (hi := by simp) (j := j.val) (hj := by simp)).1 (by simpa using hy))
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  rw [hFlen]
  exact Finset.le_max' S F'.length
    (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hlen_le), F', hF', rfl, hF'0⟩)

/-- The `{γ, δ}`-Kempe simple graph on vertices of `G` induced by a partial edge coloring `c`. -/
private def kempeGraph (G : Graph α β) (c : β → Option κ) (γ δ : κ) : SimpleGraph α where
  Adj u v := u ≠ v ∧ ∃ e, G.IsLink e u v ∧ (c e = some γ ∨ c e = some δ)
  symm := ⟨fun _ _ ⟨hne, e, he, hcol⟩ ↦ ⟨hne.symm, e, he.symm, hcol⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma kempeGraph_deg_le_two {G : Graph α β} {c : β → Option κ}
    (hc : IsValidPartial G c) (γ δ : κ) (z w₁ w₂ w₃ : α)
    (h₁ : (kempeGraph G c γ δ).Adj z w₁) (h₂ : (kempeGraph G c γ δ).Adj z w₂)
    (h₃ : (kempeGraph G c γ δ).Adj z w₃) : w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃ := by
  obtain ⟨_, e₁, hl₁, hc₁⟩ := h₁
  obtain ⟨_, e₂, hl₂, hc₂⟩ := h₂
  obtain ⟨_, e₃, hl₃, hc₃⟩ := h₃
  have same : ∀ {e e' w w' a}, G.IsLink e z w → G.IsLink e' z w' →
      c e = some a → c e' = some a → w = w' := fun hl hl' h h' ↦
    hl.right_unique (hc.2 _ _ z _ hl.inc_left hl'.inc_left h h' ▸ hl')
  rcases hc₁ with hc₁ | hc₁ <;> rcases hc₂ with hc₂ | hc₂ <;> rcases hc₃ with hc₃ | hc₃
  · exact Or.inl (same hl₁ hl₂ hc₁ hc₂)
  · exact Or.inl (same hl₁ hl₂ hc₁ hc₂)
  · exact Or.inr (Or.inl (same hl₁ hl₃ hc₁ hc₃))
  · exact Or.inr (Or.inr (same hl₂ hl₃ hc₂ hc₃))
  · exact Or.inr (Or.inr (same hl₂ hl₃ hc₂ hc₃))
  · exact Or.inr (Or.inl (same hl₁ hl₃ hc₁ hc₃))
  · exact Or.inl (same hl₁ hl₂ hc₁ hc₂)
  · exact Or.inl (same hl₁ hl₂ hc₁ hc₂)

private lemma kempeGraph_deg_le_one_of_free_left {G : Graph α β} {c : β → Option κ}
    (hc : IsValidPartial G c) {γ δ : κ} {v : α} (hv : IsFree G c v γ) {w₁ w₂ : α}
    (h₁ : (kempeGraph G c γ δ).Adj v w₁) (h₂ : (kempeGraph G c γ δ).Adj v w₂) : w₁ = w₂ := by
  obtain ⟨_, e₁, hl₁, hc₁⟩ := h₁
  obtain ⟨_, e₂, hl₂, hc₂⟩ := h₂
  exact hl₁.right_unique (hc.2 e₁ e₂ v δ hl₁.inc_left hl₂.inc_left
    (hc₁.resolve_left (hv e₁ hl₁.inc_left)) (hc₂.resolve_left (hv e₂ hl₂.inc_left)) ▸ hl₂)

private lemma kempeGraph_deg_le_one_of_free_right {G : Graph α β} {c : β → Option κ}
    (hc : IsValidPartial G c) {γ δ : κ} {v : α} (hv : IsFree G c v δ) {w₁ w₂ : α}
    (h₁ : (kempeGraph G c γ δ).Adj v w₁) (h₂ : (kempeGraph G c γ δ).Adj v w₂) : w₁ = w₂ := by
  obtain ⟨_, e₁, hl₁, hc₁⟩ := h₁
  obtain ⟨_, e₂, hl₂, hc₂⟩ := h₂
  exact hl₁.right_unique (hc.2 e₁ e₂ v γ hl₁.inc_left hl₂.inc_left
    (hc₁.resolve_right (hv e₁ hl₁.inc_left)) (hc₂.resolve_right (hv e₂ hl₂.inc_left)) ▸ hl₂)

private lemma eq_of_isPath_of_deg_le_two_aux {H : SimpleGraph α}
    (hdeg2 : ∀ z w₁ w₂ w₃, H.Adj z w₁ → H.Adj z w₂ → H.Adj z w₃ → w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃)
    {a b : α}
    (ha : ∀ w₁ w₂, H.Adj a w₁ → H.Adj a w₂ → w₁ = w₂)
    (hb : ∀ w₁ w₂, H.Adj b w₁ → H.Adj b w₂ → w₁ = w₂) :
    ∀ {u r : α} (p : H.Walk u a) (q : H.Walk u b),
      p.IsPath → q.IsPath → H.Adj u r → r ∉ p.support → r ∉ q.support → a = b
  | _, _, .nil, .nil, _, _, _, _, _ => rfl
  | u, r, .nil, .cons (v := v) h₂ q', _, _, hr, _, hrq => by
    have hvr : v = r := ha v r h₂ hr
    refine (hrq ?_).elim
    rw [SimpleGraph.Walk.support_cons]
    exact List.mem_cons_of_mem u (hvr ▸ q'.start_mem_support)
  | u, r, .cons (v := v) h₁ p', .nil, _, _, hr, hrp, _ => by
    have hvr : v = r := hb v r h₁ hr
    refine (hrp ?_).elim
    rw [SimpleGraph.Walk.support_cons]
    exact List.mem_cons_of_mem u (hvr ▸ p'.start_mem_support)
  | u, r, .cons (v := v₁) h₁ p', .cons (v := v₂) h₂ q', hp, hq, hr, hrp, hrq => by
    have hv₁r : r ≠ v₁ := fun h ↦ hrp <| by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem u (h ▸ p'.start_mem_support)
    have hv₂r : r ≠ v₂ := fun h ↦ hrq <| by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem u (h ▸ q'.start_mem_support)
    have hv : v₁ = v₂ := by
      rcases hdeg2 u r v₁ v₂ hr h₁ h₂ with h | h | h
      · exact (hv₁r h).elim
      · exact (hv₂r h).elim
      · exact h
    subst hv
    exact eq_of_isPath_of_deg_le_two_aux hdeg2 ha hb p' q' hp.of_cons hq.of_cons h₁.symm
      (List.nodup_cons.1 hp.support_nodup).1 (List.nodup_cons.1 hq.support_nodup).1

/-- In a simple graph of maximum degree at most `2`, a connected component cannot contain three
pairwise distinct vertices of degree at most `1`. -/
private lemma not_reachable_both_of_deg_le_two {H : SimpleGraph α}
    (hdeg2 : ∀ z w₁ w₂ w₃, H.Adj z w₁ → H.Adj z w₂ → H.Adj z w₃ → w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃)
    {x a b : α} (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b)
    (hx : ∀ w₁ w₂, H.Adj x w₁ → H.Adj x w₂ → w₁ = w₂)
    (ha : ∀ w₁ w₂, H.Adj a w₁ → H.Adj a w₂ → w₁ = w₂)
    (hb : ∀ w₁ w₂, H.Adj b w₁ → H.Adj b w₂ → w₁ = w₂) :
    ¬ H.Reachable x a ∨ ¬ H.Reachable x b := by
  by_contra h
  push Not at h
  obtain ⟨p, hp⟩ := h.1.exists_isPath
  obtain ⟨q, hq⟩ := h.2.exists_isPath
  cases p with
  | nil => exact hxa rfl
  | cons h₁ p' =>
    cases q with
    | nil => exact hxb rfl
    | cons h₂ q' =>
      have hv : _ = _ := hx _ _ h₁ h₂
      subst hv
      exact hab (eq_of_isPath_of_deg_le_two_aux hdeg2 ha hb p' q' hp.of_cons hq.of_cons h₁.symm
        (List.nodup_cons.1 hp.support_nodup).1 (List.nodup_cons.1 hq.support_nodup).1)

/-- Swap the colors `γ` and `δ` on all edges having an endpoint in the connected component of `s`
in `kempeGraph G c γ δ`. -/
private noncomputable def swapKempe [DecidableEq κ] (G : Graph α β) (c : β → Option κ)
    (γ δ : κ) (s : α) (e : β) : Option κ := by
  classical
  exact if ∃ u, G.Inc e u ∧ (kempeGraph G c γ δ).Reachable s u then
    (c e).map (Equiv.swap γ δ)
  else c e

private lemma swapKempe_apply_of_inc [DecidableEq κ] {G : Graph α β}
    {c : β → Option κ} (γ δ : κ) (s v : α) {e : β} (hev : G.Inc e v) :
    swapKempe G c γ δ s e =
      (c e).map (by classical exact if (kempeGraph G c γ δ).Reachable s v then
        (Equiv.swap γ δ : κ → κ) else id) := by
  classical
  unfold swapKempe
  by_cases hrv : (kempeGraph G c γ δ).Reachable s v
  · simp [hrv, show ∃ u, G.Inc e u ∧ (kempeGraph G c γ δ).Reachable s u from ⟨v, hev, hrv⟩]
  · simp only [hrv, ↓reduceIte, Option.map_id]
    split_ifs with hex
    · cases hce : c e with
      | none => rfl
      | some η =>
        by_cases hη : η = γ ∨ η = δ
        · exfalso
          obtain ⟨u, heu, hru⟩ := hex
          have huv : u ≠ v := fun h ↦ hrv (h ▸ hru)
          obtain ⟨w, hlw⟩ := hev
          have hlink : G.IsLink e u v := (heu.eq_of_isLink_of_ne_left hlw huv ▸ hlw).symm
          exact hrv (hru.trans (SimpleGraph.Adj.reachable
            ⟨huv, e, hlink, hη.elim (fun h ↦ Or.inl (h ▸ hce)) (fun h ↦ Or.inr (h ▸ hce))⟩))
        · push Not at hη
          simp [Equiv.swap_apply_of_ne_of_ne hη.1 hη.2]
    · rfl

private lemma swapKempe_isSome [DecidableEq κ] (G : Graph α β) (c : β → Option κ)
    (γ δ : κ) (s : α) (e : β) : (swapKempe G c γ δ s e).isSome ↔ (c e).isSome := by
  unfold swapKempe
  split_ifs <;> simp

private lemma isValidPartial_swapKempe [DecidableEq κ] {G : Graph α β}
    {c : β → Option κ} (hc : IsValidPartial G c) (γ δ : κ) (s : α) :
    IsValidPartial G (swapKempe G c γ δ s) := by
  refine ⟨fun e he ↦ hc.1 e ((swapKempe_isSome G c γ δ s e).1 he),
    fun e₁ e₂ v η h₁ h₂ hc₁ hc₂ ↦ ?_⟩
  rw [swapKempe_apply_of_inc γ δ s v h₁] at hc₁
  rw [swapKempe_apply_of_inc γ δ s v h₂] at hc₂
  cases hce₁ : c e₁ with
  | none => simp [hce₁] at hc₁
  | some η₁ =>
    cases hce₂ : c e₂ with
    | none => simp [hce₂] at hc₂
    | some η₂ =>
      simp only [hce₁, hce₂, Option.map_some, Option.some.injEq] at hc₁ hc₂
      have hinj : Function.Injective (by classical exact if (kempeGraph G c γ δ).Reachable s v then
          (Equiv.swap γ δ : κ → κ) else id) := by
        split_ifs
        · exact (Equiv.swap γ δ).injective
        · exact Function.injective_id
      exact hc.2 e₁ e₂ v η₁ h₁ h₂ hce₁ (hinj (hc₁.trans hc₂.symm) ▸ hce₂)

private lemma isFree_swapKempe_of_not_reachable [DecidableEq κ] {G : Graph α β}
    {c : β → Option κ} {γ δ : κ} {s v : α} (hnot : ¬ (kempeGraph G c γ δ).Reachable s v)
    {η : κ} (hfree : IsFree G c v η) :
    IsFree G (swapKempe G c γ δ s) v η := by
  intro e he hcol
  rw [swapKempe_apply_of_inc γ δ s v he] at hcol
  simp only [hnot, ↓reduceIte, Option.map_id] at hcol
  exact hfree e he hcol

private lemma isFree_swapKempe_swap_of_reachable [DecidableEq κ] {G : Graph α β}
    {c : β → Option κ} {γ δ : κ} {s v : α} (hreach : (kempeGraph G c γ δ).Reachable s v)
    {η : κ} (hfree : IsFree G c v η) :
    IsFree G (swapKempe G c γ δ s) v (Equiv.swap γ δ η) := by
  intro e he hcol
  rw [swapKempe_apply_of_inc γ δ s v he] at hcol
  simp only [hreach, ↓reduceIte] at hcol
  cases hce : c e with
  | none => simp [hce] at hcol
  | some θ =>
    simp only [hce, Option.map_some, Option.some.injEq] at hcol
    exact hfree e he ((Equiv.swap γ δ).injective hcol ▸ hce)

private lemma isFree_swapKempe_of_ne [DecidableEq κ] {G : Graph α β}
    {c : β → Option κ} {γ δ η : κ} (hηγ : η ≠ γ) (hηδ : η ≠ δ) (s v : α)
    (hfree : IsFree G c v η) : IsFree G (swapKempe G c γ δ s) v η := by
  by_cases hreach : (kempeGraph G c γ δ).Reachable s v
  · simpa [Equiv.swap_apply_of_ne_of_ne hηγ hηδ] using
      isFree_swapKempe_swap_of_reachable hreach hfree
  · exact isFree_swapKempe_of_not_reachable hreach hfree

/-- Swapping `γ ↔ δ` on the Kempe component of `y_last` (when disconnected from `x`) and shifting
the shortest prefix ending in that component extends the coloring to `L[0].1`. -/
private lemma recolor_linearFan_via_kempe {G : Graph α β} [G.Loopless] {c : β → Option κ}
    (hc : IsValidPartial G c) {x : α} {L : List (β × α)} (hL : IsLinearFan G c x L)
    {γ δ : κ} (hγ : IsFree G c x γ) (hδ : IsFree G c (L.getLast hL.2.2.1).2 δ)
    (hnot : ¬ (kempeGraph G c γ δ).Reachable x (L.getLast hL.2.2.1).2) :
    ∃ c' : β → Option κ, IsValidPartial G c' ∧
      ∀ e, (c' e).isSome ↔ e = (L[0]'(List.length_pos_of_ne_nil hL.2.2.1)).1 ∨ (c e).isSome := by
  classical
  have hLne : L ≠ [] := hL.2.2.1
  have hLpos : 0 < L.length := List.length_pos_of_ne_nil hLne
  let yLast := (L.getLast hLne).2
  have hnot_x : ¬ (kempeGraph G c γ δ).Reachable yLast x := fun h ↦ hnot h.symm
  have hex : ∃ q : ℕ, ∃ hq : q < L.length,
      (kempeGraph G c γ δ).Reachable yLast (L[q]'hq).2 ∧ IsFree G c (L[q]'hq).2 δ := by
    refine ⟨L.length - 1, Nat.sub_lt hLpos Nat.one_pos, ?_, ?_⟩
    · rw [show (L[L.length - 1]'(Nat.sub_lt hLpos Nat.one_pos)).2 = yLast by
        simp [yLast, List.getLast_eq_getElem hLne]]
    · simpa [List.getLast_eq_getElem hLne] using hδ
  let q := Nat.find hex
  obtain ⟨hq, hq_reach, hq_free⟩ := Nat.find_spec hex
  have hq_min : ∀ t < q, ∀ ht : t < L.length,
      (kempeGraph G c γ δ).Reachable yLast (L[t]'ht).2 → ¬ IsFree G c (L[t]'ht).2 δ :=
    fun t htq ht hreach hfree ↦ Nat.find_min hex htq ⟨ht, hreach, hfree⟩
  let c' := swapKempe G c γ δ yLast
  have hc' : IsValidPartial G c' := isValidPartial_swapKempe hc γ δ yLast
  have hc'_at_x : ∀ e, G.Inc e x → c' e = c e := fun e he ↦ by
    rw [show c' e = _ from swapKempe_apply_of_inc γ δ yLast x he]
    simp [hnot_x]
  let L' := L.take (q + 1)
  have hL'_len : L'.length = q + 1 := List.length_take_of_le hq
  have hL'_ne : L' ≠ [] := by intro h; rw [h] at hL'_len; simp at hL'_len
  have hL'_0 : L'[0]'(List.length_pos_of_ne_nil hL'_ne) = L[0]'hLpos := by
    simp [L', List.getElem_take]
  have hL'_last : L'.getLast hL'_ne = L[q]'hq := by
    rw [List.getLast_eq_getElem]
    simp only [L', List.getElem_take]
    congr 1
    have hsub : (L.take (q + 1)).length = q + 1 := hL'_len
    omega
  have hL'_orig := isLinearFan_take hL hq
  have hL'_fan : IsLinearFan G c' x L' := by
    refine ⟨hL'_orig.1, hL'_orig.2.1, hL'_ne, ?_, ?_⟩
    · intro _
      rw [hc'_at_x _ (hL'_orig.2.1 _ (List.getElem_mem _)).inc_left]
      exact hL'_orig.2.2.2.1 hL'_ne
    · intro i hi
      have hi_L : i + 1 < L.length := lt_of_lt_of_le (by omega) hq
      obtain ⟨a, ha_col, ha_free⟩ := hL.2.2.2.2 i hi_L
      have hinc : G.Inc (L[i + 1]'hi_L).1 x := (hL.2.1 _ (List.getElem_mem _)).inc_left
      refine ⟨a, by simpa [L', List.getElem_take, hc'_at_x _ hinc] using ha_col, ?_⟩
      simp only [L', List.getElem_take]
      by_cases hreach : (kempeGraph G c γ δ).Reachable yLast (L[i]'(Nat.lt_of_succ_lt hi_L)).2
      · have haγ : a ≠ γ := fun h ↦ hγ _ hinc (h ▸ ha_col)
        have haδ : a ≠ δ := fun h ↦
          hq_min i (by omega) (Nat.lt_of_succ_lt hi_L) hreach (h ▸ ha_free)
        exact isFree_swapKempe_of_ne haγ haδ yLast _ ha_free
      · exact isFree_swapKempe_of_not_reachable hreach ha_free
  obtain ⟨c'', hc'', hsupp''⟩ := shiftLinearFan_and_color x γ L' c' hL'_ne hc' hL'_fan
    (isFree_swapKempe_of_not_reachable hnot_x hγ)
    (by rw [hL'_last]; simpa [c'] using isFree_swapKempe_swap_of_reachable hq_reach hq_free)
  exact ⟨c'', hc'', fun e ↦ by simpa [hL'_0, c', swapKempe_isSome] using hsupp'' e⟩

/-! ### Local free-color counting and hub extension -/

/-- The finite set of colors in `Fin k` free at vertex `v` under `c`. -/
private noncomputable def freeFinset {k : ℕ} (G : Graph α β) (c : β → Option (Fin k)) (v : α) :
    Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun a ↦ IsFree G c v a

private lemma mem_freeFinset {k : ℕ} {G : Graph α β} {c : β → Option (Fin k)} {v : α}
    {a : Fin k} : a ∈ freeFinset G c v ↔ IsFree G c v a := by
  classical
  simp [freeFinset]

/-- If `G.incidenceCount v + m ≤ k`, then at least `m` colors of `Fin k` are free at `v`. -/
private lemma card_freeFinset_ge {G : Graph α β} [Finite E(G)] {k m : ℕ}
    {c : β → Option (Fin k)} {v : α} (hv : G.incidenceCount v + m ≤ k) :
    m ≤ (freeFinset G c v).card := by
  classical
  let used := Finset.univ.filter fun a : Fin k ↦ ¬ IsFree G c v a
  have hsum : (freeFinset G c v).card + used.card = k := by
    simpa [freeFinset, used, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
        (p := fun a ↦ IsFree G c v a)
  have _ : Finite (G.incidenceSet v) := (G.finite_incidenceSet v).to_subtype
  have hex : ∀ a : used, ∃ e : G.incidenceSet v, c e.val = some a.val := fun ⟨a, ha⟩ ↦ by
    have hnot : ¬ IsFree G c v a := (Finset.mem_filter.1 ha).2
    simp only [IsFree, not_forall, Classical.not_not] at hnot
    obtain ⟨e, he, hcol⟩ := hnot
    exact ⟨⟨e, he⟩, hcol⟩
  have hinj : Function.Injective (fun a : used ↦ (hex a).choose) := fun a₁ a₂ h ↦ by
    dsimp only at h
    have h1 := (hex a₁).choose_spec
    have h2 := (hex a₂).choose_spec
    rw [h] at h1
    exact Subtype.ext (Option.some.inj (h1.symm.trans h2))
  have hused : used.card ≤ G.incidenceCount v := by
    calc used.card = Nat.card used := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ ≤ Nat.card (G.incidenceSet v) := Nat.card_le_card_of_injective _ hinj
      _ = (G.incidenceSet v).ncard := Nat.card_coe_set_eq _
      _ = G.incidenceCount v := (G.incidenceCount_def v).symm
  omega

/-- If `G.incidenceCount v + m ≤ k` and an uncolored edge `e₀` is incident to `v`, then at least
`m + 1` colors of `Fin k` are free at `v`. -/
private lemma card_freeFinset_ge_succ {G : Graph α β} [Finite E(G)] {k m : ℕ}
    {c : β → Option (Fin k)} {v : α} (hv : G.incidenceCount v + m ≤ k)
    {e₀ : β} (he₀ : G.Inc e₀ v) (hnone : c e₀ = none) :
    m + 1 ≤ (freeFinset G c v).card := by
  classical
  let used := Finset.univ.filter fun a : Fin k ↦ ¬ IsFree G c v a
  have hsum : (freeFinset G c v).card + used.card = k := by
    simpa [freeFinset, used, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
        (p := fun a ↦ IsFree G c v a)
  have hfin : (G.incidenceSet v).Finite := G.finite_incidenceSet v
  have _ : Finite (G.incidenceSet v \ {e₀} : Set β) := hfin.sdiff.to_subtype
  have hex : ∀ a : used, ∃ e : (G.incidenceSet v \ {e₀} : Set β), c e.val = some a.val :=
    fun ⟨a, ha⟩ ↦ by
      have hnot : ¬ IsFree G c v a := (Finset.mem_filter.1 ha).2
      simp only [IsFree, not_forall, Classical.not_not] at hnot
      obtain ⟨e, he, hcol⟩ := hnot
      have hne : e ≠ e₀ := fun h ↦ by simp [h, hnone] at hcol
      exact ⟨⟨e, he, hne⟩, hcol⟩
  have hinj : Function.Injective (fun a : used ↦ (hex a).choose) := fun a₁ a₂ h ↦ by
    dsimp only at h
    have h1 := (hex a₁).choose_spec
    have h2 := (hex a₂).choose_spec
    rw [h] at h1
    exact Subtype.ext (Option.some.inj (h1.symm.trans h2))
  have hused : used.card + 1 ≤ G.incidenceCount v := by
    have hle : used.card ≤ (G.incidenceSet v \ {e₀}).ncard := by
      calc used.card = Nat.card used := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
        _ ≤ Nat.card (G.incidenceSet v \ {e₀} : Set β) := Nat.card_le_card_of_injective _ hinj
        _ = (G.incidenceSet v \ {e₀}).ncard := Nat.card_coe_set_eq _
    rw [incidenceCount_def, ← Set.ncard_sdiff_singleton_add_one he₀ hfin]
    exact Nat.add_le_add_right hle 1
  omega

/-- In a maximal multifan `F` at hub `x` satisfying `deg(y) + μ(x, y) ≤ k` at every vertex
`y ∈ V(G)` with `y ≠ x`, if no color is free at both `x` and a neighbor in `F`, then two distinct
neighbors in `F` share a common free color. -/
private lemma exists_shared_free_in_max_multifan {G : Graph α β} [G.Loopless] [Finite E(G)]
    {x : α} {k : ℕ}
    (hnb : ∀ y ∈ V(G), y ≠ x → G.incidenceCount y + {e : β | G.IsLink e x y}.ncard ≤ k)
    {c : β → Option (Fin k)} {e₀ : β} {y₀ : α}
    {F : List (β × α)} (hF : IsMultifan G c x F)
    (hF0 : F[0]'(List.length_pos_of_ne_nil hF.2.2.1) = (e₀, y₀))
    (hFmax : ∀ (F' : List (β × α)) (hF' : IsMultifan G c x F'),
      F'[0]'(List.length_pos_of_ne_nil hF'.2.2.1) = (e₀, y₀) → F'.length ≤ F.length)
    (hno_shared : ∀ i : Fin F.length, ∀ γ : Fin k,
      ¬ (IsFree G c x γ ∧ IsFree G c (F[i]).2 γ)) :
    ∃ i j : Fin F.length, i ≠ j ∧ ∃ γ : Fin k,
      IsFree G c (F[i]).2 γ ∧ IsFree G c (F[j]).2 γ := by
  classical
  by_contra hdisj
  push Not at hdisj
  have hpair : Pairwise fun i j : Fin F.length ↦
      Disjoint (freeFinset G c (F[i]).2) (freeFinset G c (F[j]).2) := fun i j hij ↦ by
    dsimp only
    rw [Finset.disjoint_left]
    intro γ hγi hγj
    exact hdisj i j hij γ (mem_freeFinset.1 hγi) (mem_freeFinset.1 hγj)
  let U : Finset (Fin k) :=
    Finset.univ.biUnion fun i : Fin F.length ↦ freeFinset G c (F[i]).2
  let μy : Fin F.length → ℕ := fun i ↦ {e : β | G.IsLink e x (F[i]).2}.ncard
  have hFpos : 0 < F.length := List.length_pos_of_ne_nil hF.2.2.1
  let i0 : Fin F.length := ⟨0, hFpos⟩
  have hbound : ∀ i : Fin F.length, G.incidenceCount (F[i]).2 + μy i ≤ k := fun i ↦ by
    have hl := hF.2.1 _ (List.getElem_mem i.isLt)
    exact hnb _ hl.right_mem hl.ne.symm
  have hU_lower : ∑ i : Fin F.length, μy i + 1 ≤ U.card := by
    have hcard_eq : U.card = ∑ i : Fin F.length, (freeFinset G c (F[i]).2).card :=
      Finset.card_biUnion fun i _ j _ hij ↦ hpair hij
    have hμ : ∑ i : Fin F.length, μy i = μy i0 + ∑ i ∈ Finset.univ.erase i0, μy i :=
      (Finset.add_sum_erase _ μy (Finset.mem_univ i0)).symm
    rw [hcard_eq, hμ, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have h0_ge : μy i0 + 1 ≤ (freeFinset G c (F[i0]).2).card := by
      have hlink0 : G.IsLink e₀ x y₀ := by
        simpa [hF0] using hF.2.1 _ (List.getElem_mem hFpos)
      have hnone0 : c e₀ = none := by
        simpa [hF0] using hF.2.2.2.1 hF.2.2.1
      have hFi0 : (F[i0]).2 = y₀ := by simpa [i0] using congrArg Prod.snd hF0
      have hb0 : G.incidenceCount y₀ + μy i0 ≤ k := hFi0 ▸ hbound i0
      rw [hFi0]
      exact card_freeFinset_ge_succ hb0 hlink0.inc_right hnone0
    have hrest_ge : ∑ i ∈ Finset.univ.erase i0, μy i ≤
        ∑ i ∈ Finset.univ.erase i0, (freeFinset G c (F[i]).2).card :=
      Finset.sum_le_sum fun i _ ↦ card_freeFinset_ge (hbound i)
    omega
  let S : Set β := ⋃ i : Fin F.length, {e : β | G.IsLink e x (F[i]).2}
  have hS_sub : S ⊆ E(G) := fun _ he ↦ by
    obtain ⟨_, hi⟩ := Set.mem_iUnion.1 he
    exact hi.edge_mem
  have _ : Finite S := ((Set.finite_coe_iff.mp inferInstance).subset hS_sub).to_subtype
  have hex_edge : ∀ γ : U, ∃ e : S, c e.val = some γ.val := fun ⟨γ, hγ⟩ ↦ by
    obtain ⟨i, _, hγi⟩ := Finset.mem_biUnion.1 hγ
    have hfree_i : IsFree G c (F[i]).2 γ := mem_freeFinset.1 hγi
    have hnot_x : ¬ IsFree G c x γ := fun hxγ ↦ hno_shared i γ ⟨hxγ, hfree_i⟩
    simp only [IsFree, not_forall, Classical.not_not] at hnot_x
    obtain ⟨e, ⟨z, hlz⟩, hce⟩ := hnot_x
    have hz_mem : z ∈ F.map Prod.snd := by
      by_contra hz_not
      let F' := F ++ [(e, z)]
      have hF'ne : F' ≠ [] := List.append_ne_nil_of_right_ne_nil F (List.cons_ne_nil _ _)
      have hF' : IsMultifan G c x F' := by
        refine ⟨?_, fun q hq ↦ ?_, hF'ne,
          fun _ ↦ by simpa [F', List.getElem_append_left hFpos] using hF.2.2.2.1 hF.2.2.1,
          fun t ht ht0 ↦ ?_⟩
        · rw [List.map_append, List.map_singleton]
          refine List.nodup_append.2 ⟨hF.1, List.nodup_singleton z, fun v hv w hw hvw ↦ ?_⟩
          subst hvw
          rw [List.mem_singleton.1 hw] at hv
          exact hz_not hv
        · rcases List.mem_append.1 hq with hq | hq
          · exact hF.2.1 q hq
          · rw [List.mem_singleton.1 hq]; exact hlz
        · rw [List.length_append, List.length_singleton] at ht
          by_cases htl : t < F.length
          · obtain ⟨p, hpt, a, hac, haf⟩ := hF.2.2.2.2 t htl ht0
            exact ⟨p, hpt, a, by simpa [F', List.getElem_append_left htl] using hac,
              by simpa [F', List.getElem_append_left (lt_trans hpt htl)] using haf⟩
          · exact ⟨i.val, by omega, γ, by simp [F', show t = F.length by omega, hce],
              by simpa [F', List.getElem_append_left i.isLt] using hfree_i⟩
      have hle := hFmax F' hF' (by simpa [F', List.getElem_append_left hFpos] using hF0)
      simp [F'] at hle
    obtain ⟨q, hqF, hqz⟩ := List.mem_map.1 hz_mem
    obtain ⟨j, hj, hFj⟩ := List.getElem_of_mem hqF
    exact ⟨⟨e, Set.mem_iUnion.2 ⟨⟨j, hj⟩, by simpa [hFj, hqz] using hlz⟩⟩, hce⟩
  have hU_le_S : U.card ≤ S.ncard := by
    have hinj : Function.Injective (fun γ : U ↦ (hex_edge γ).choose) := fun γ₁ γ₂ h ↦ by
      dsimp only at h
      have h1 := (hex_edge γ₁).choose_spec
      have h2 := (hex_edge γ₂).choose_spec
      rw [h] at h1
      exact Subtype.ext (Option.some.inj (h1.symm.trans h2))
    calc U.card = Nat.card U := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ ≤ Nat.card S := Nat.card_le_card_of_injective _ hinj
      _ = S.ncard := Nat.card_coe_set_eq _
  have hS_upper : S.ncard ≤ ∑ i : Fin F.length, μy i := by
    have _ : Fintype E(G) := Fintype.ofFinite E(G)
    let T : Fin F.length → Finset E(G) :=
      fun i ↦ Finset.univ.filter fun e : E(G) ↦ G.IsLink e.val x (F[i]).2
    have hT_card : ∀ i : Fin F.length, (T i).card = μy i := fun i ↦ by
      rw [← Set.ncard_coe_finset]
      have hsub : {e : β | G.IsLink e x (F[i]).2} ⊆ E(G) := fun _ he ↦ he.edge_mem
      calc (↑(T i) : Set E(G)).ncard
          = {e : E(G) | e.val ∈ {e : β | G.IsLink e x (F[i]).2}}.ncard := by
            congr 1; ext e; simp [T]
        _ = ({e : β | G.IsLink e x (F[i]).2} ∩ E(G)).ncard :=
            Set.ncard_subtype (fun e ↦ e ∈ E(G)) _
        _ = μy i := by rw [Set.inter_eq_left.2 hsub]
    have hS_eq : S.ncard = (Finset.univ.biUnion T).card := by
      rw [← Set.ncard_coe_finset]
      calc S.ncard = (S ∩ E(G)).ncard := by rw [Set.inter_eq_left.2 hS_sub]
        _ = {e : E(G) | e.val ∈ S}.ncard := (Set.ncard_subtype (fun e ↦ e ∈ E(G)) S).symm
        _ = (↑(Finset.univ.biUnion T) : Set E(G)).ncard := by
          congr 1; ext e; simp [S, T]
    rw [hS_eq]
    calc (Finset.univ.biUnion T).card
        ≤ ∑ i : Fin F.length, (T i).card := Finset.card_biUnion_le
      _ = ∑ i : Fin F.length, μy i := Finset.sum_congr rfl fun i _ ↦ hT_card i
  omega

/-- Local hub extension step: any valid partial `Fin k`-edge-coloring can be recolored to cover
one additional uncolored edge `e₀` incident to hub `x`. -/
private lemma extend_partial_coloring_at_hub {G : Graph α β} [G.Loopless] [Finite E(G)]
    {x : α} {k : ℕ} (hx : G.incidenceCount x ≤ k)
    (hnb : ∀ y ∈ V(G), y ≠ x → G.incidenceCount y + {e : β | G.IsLink e x y}.ncard ≤ k)
    {c : β → Option (Fin k)} (hc : IsValidPartial G c)
    {e₀ : β} {y₀ : α} (hlink : G.IsLink e₀ x y₀) (hnone : c e₀ = none) :
    ∃ c' : β → Option (Fin k), IsValidPartial G c' ∧
      ∀ e, (c' e).isSome ↔ e = e₀ ∨ (c e).isSome := by
  classical
  obtain ⟨F, hF, hF0, hFmax⟩ := exists_max_isMultifan hlink hnone
  have hF0_edge : (F[0]'(List.length_pos_of_ne_nil hF.2.2.1)).1 = e₀ :=
    congrArg Prod.fst hF0
  by_cases hshared : ∃ i : Fin F.length, ∃ γ : Fin k,
      IsFree G c x γ ∧ IsFree G c (F[i]).2 γ
  · obtain ⟨i, γ, hxγ, hiγ⟩ := hshared
    obtain ⟨L, hL, hL0, hLlast, _⟩ := exists_isLinearFan_of_isMultifan hF i.val i.isLt
    obtain ⟨c', hc', hsupp⟩ := shiftLinearFan_and_color x γ L c hL.2.2.1 hc hL hxγ
      (by simpa [hLlast] using hiγ)
    exact ⟨c', hc', fun e ↦ by simpa [hL0, hF0_edge] using hsupp e⟩
  · push Not at hshared
    obtain ⟨i, j, hij, δ, hiδ, hjδ⟩ :=
      exists_shared_free_in_max_multifan hnb hF hF0 hFmax fun i γ h ↦ hshared i γ h.1 h.2
    have hx_free_pos : 0 < (freeFinset G c x).card := by
      have hge := card_freeFinset_ge_succ (m := 0) (by simpa using hx) hlink.inc_left hnone
      omega
    obtain ⟨γ, hγ_mem⟩ := Finset.card_pos.1 hx_free_pos
    have hγ : IsFree G c x γ := mem_freeFinset.1 hγ_mem
    have hne_i : x ≠ (F[i]).2 := (hF.2.1 _ (List.getElem_mem _)).ne
    have hne_j : x ≠ (F[j]).2 := (hF.2.1 _ (List.getElem_mem _)).ne
    have hne_ij : (F[i]).2 ≠ (F[j]).2 := fun h ↦
      hij (Fin.ext ((List.Nodup.getElem_inj_iff hF.1
        (i := i.val) (hi := by simp) (j := j.val) (hj := by simp)).1 (by simpa using h)))
    have hnot_both : ¬ (kempeGraph G c γ δ).Reachable x (F[i]).2 ∨
        ¬ (kempeGraph G c γ δ).Reachable x (F[j]).2 :=
      not_reachable_both_of_deg_le_two (kempeGraph_deg_le_two hc γ δ) hne_i hne_j hne_ij
        (fun _ _ ↦ kempeGraph_deg_le_one_of_free_left hc hγ)
        (fun _ _ ↦ kempeGraph_deg_le_one_of_free_right hc hiδ)
        (fun _ _ ↦ kempeGraph_deg_le_one_of_free_right hc hjδ)
    obtain ⟨m, hmδ, hm_not⟩ : ∃ m : Fin F.length,
        IsFree G c (F[m]).2 δ ∧ ¬ (kempeGraph G c γ δ).Reachable x (F[m]).2 :=
      hnot_both.elim (fun h ↦ ⟨i, hiδ, h⟩) (fun h ↦ ⟨j, hjδ, h⟩)
    obtain ⟨L, hL, hL0, hLlast, _⟩ := exists_isLinearFan_of_isMultifan hF m.val m.isLt
    obtain ⟨c', hc', hsupp⟩ := recolor_linearFan_via_kempe hc hL hγ
      (by simpa [hLlast] using hmδ) (by simpa [hLlast] using hm_not)
    exact ⟨c', hc', fun e ↦ by simpa [hL0, hF0_edge] using hsupp e⟩

/-- Inductively extend a valid partial coloring whose uncolored edges are all incident to `x` to a
total proper edge coloring of `G`. -/
private lemma exists_total_partial_coloring_at_hub {G : Graph α β} [G.Loopless] [Fintype E(G)]
    {x : α} {k : ℕ} (hx : G.incidenceCount x ≤ k)
    (hnb : ∀ y ∈ V(G), y ≠ x → G.incidenceCount y + {e : β | G.IsLink e x y}.ncard ≤ k) :
    ∀ n : ℕ, ∀ c : β → Option (Fin k),
      IsValidPartial G c →
      (∀ e ∈ E(G), c e = none → G.Inc e x) →
      (Finset.univ.filter fun e : E(G) ↦ (c e.val).isNone).card = n →
      ∃ c' : β → Option (Fin k), IsValidPartial G c' ∧ ∀ e ∈ E(G), (c' e).isSome
  | 0, c, hc, _, hcard => by
    refine ⟨c, hc, fun e he ↦ ?_⟩
    by_contra hnot
    have hnone : (c e).isNone := by cases hce : c e <;> simp_all
    have hpos : 0 < (Finset.univ.filter fun e : E(G) ↦ (c e.val).isNone).card :=
      Finset.card_pos.2 ⟨⟨e, he⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hnone⟩⟩
    omega
  | n + 1, c, hc, hinv, hcard => by
    classical
    have hpos : 0 < (Finset.univ.filter fun e : E(G) ↦ (c e.val).isNone).card := by omega
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.1 hpos
    have he₀_none : c e₀.val = none := Option.isNone_iff_eq_none.1 (Finset.mem_filter.1 he₀).2
    obtain ⟨y₀, hlink⟩ := hinv e₀.val e₀.property he₀_none
    obtain ⟨c₁, hc₁, hsupp₁⟩ := extend_partial_coloring_at_hub hx hnb hc hlink he₀_none
    have hinv₁ : ∀ e ∈ E(G), c₁ e = none → G.Inc e x := fun e he hnone₁ ↦ by
      have hnot_some : ¬ (c e).isSome := by
        intro hsome
        have : (c₁ e).isSome := (hsupp₁ e).2 (Or.inr hsome)
        simp [hnone₁] at this
      exact hinv e he (by cases h : c e <;> simp_all)
    have hfilt : (Finset.univ.filter fun e : E(G) ↦ (c₁ e.val).isNone) =
        (Finset.univ.filter fun e : E(G) ↦ (c e.val).isNone).erase e₀ := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
      constructor
      · intro hnone₁
        have hnot_some : ¬ (c₁ e.val).isSome := by cases h : c₁ e.val <;> simp_all
        rw [hsupp₁ e.val, not_or] at hnot_some
        exact ⟨fun heq ↦ hnot_some.1 (congrArg Subtype.val heq),
          by cases h : c e.val <;> simp_all⟩
      · rintro ⟨hne, hnone⟩
        have hne' : e.val ≠ e₀.val := fun h ↦ hne (Subtype.ext h)
        have hnot_some : ¬ (c e.val).isSome := by cases h : c e.val <;> simp_all
        have hnot_some₁ : ¬ (c₁ e.val).isSome := by rw [hsupp₁ e.val]; tauto
        cases h : c₁ e.val <;> simp_all
    have hcard₁ : (Finset.univ.filter fun e : E(G) ↦ (c₁ e.val).isNone).card = n := by
      rw [hfilt, Finset.card_erase_of_mem he₀, hcard]; omega
    exact exists_total_partial_coloring_at_hub hx hnb n c₁ hc₁ hinv₁ hcard₁

end LocalHubVizingProof

/-! ### Main theorems -/

section MainTheorems

variable {α β : Type*}

/-- **Local Hub Multigraph Vizing Extension Theorem.** Let `G` be a loopless multigraph with
finitely many edges and `x` a vertex. If `G.deleteVerts {x}` admits a proper `k`-edge-coloring,
`G.incidenceCount x ≤ k`, and every other vertex `y ∈ V(G)` satisfies
`G.incidenceCount y + {e | G.IsLink e x y}.ncard ≤ k`, then `G` admits a proper
`k`-edge-coloring. -/
theorem nonempty_edgeColoring_of_hub_bound (G : Graph α β) [G.Loopless] [Finite E(G)]
    (x : α) {k : ℕ}
    (hsub : Nonempty ((G.deleteVerts {x}).EdgeColoring (Fin k)))
    (hx : G.incidenceCount x ≤ k)
    (hnb : ∀ y ∈ V(G), y ≠ x → G.incidenceCount y + {e : β | G.IsLink e x y}.ncard ≤ k) :
    Nonempty (G.EdgeColoring (Fin k)) := by
  classical
  have _ : Fintype E(G) := Fintype.ofFinite E(G)
  obtain ⟨c₀⟩ := hsub
  let cInit : β → Option (Fin k) :=
    fun e ↦ if h : e ∈ E(G.deleteVerts {x}) then some (c₀ ⟨e, h⟩) else none
  have hinc_del : ∀ {e v}, e ∈ E(G.deleteVerts {x}) → G.Inc e v →
      (G.deleteVerts {x}).Inc e v := by
    intro e v he hv
    rw [G.edgeSet_deleteVerts] at he
    obtain ⟨u, w, hlw, hux, hwx⟩ := he
    rcases hv.eq_or_eq_of_isLink hlw with rfl | rfl
    · exact ((G.deleteVerts_isLink {x}).2 ⟨hlw, hux, hwx⟩).inc_left
    · exact ((G.deleteVerts_isLink {x}).2 ⟨hlw, hux, hwx⟩).inc_right
  have hcInit : IsValidPartial G cInit := by
    refine ⟨fun e he ↦ ?_, fun e₁ e₂ v a h₁ h₂ hc₁ hc₂ ↦ ?_⟩
    · by_cases h : e ∈ E(G.deleteVerts {x})
      · exact G.deleteVerts_le.edgeSet_mono h
      · simp only [cInit, h, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true] at he
    · by_cases hm₁ : e₁ ∈ E(G.deleteVerts {x})
      · by_cases hm₂ : e₂ ∈ E(G.deleteVerts {x})
        · simp only [cInit, hm₁, hm₂, ↓reduceDIte, Option.some.injEq] at hc₁ hc₂
          by_contra hne
          exact c₀.ne_of_inc (e := ⟨e₁, hm₁⟩) (f := ⟨e₂, hm₂⟩)
            (fun h ↦ hne (congrArg Subtype.val h))
            (hinc_del hm₁ h₁) (hinc_del hm₂ h₂) (hc₁.trans hc₂.symm)
        · simp only [cInit, hm₂, ↓reduceDIte, reduceCtorEq] at hc₂
      · simp only [cInit, hm₁, ↓reduceDIte, reduceCtorEq] at hc₁
  have hinv : ∀ e ∈ E(G), cInit e = none → G.Inc e x := by
    intro e he hnone
    have hnot : e ∉ E(G.deleteVerts {x}) := by
      intro hm
      simp only [cInit, hm, ↓reduceDIte, reduceCtorEq] at hnone
    obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet he
    by_cases hux : u = x
    · exact hux ▸ hlink.inc_left
    · by_cases hvx : v = x
      · exact hvx ▸ hlink.inc_right
      · exact (hnot ((G.edgeSet_deleteVerts {x}).symm ▸ ⟨u, v, hlink, hux, hvx⟩)).elim
  obtain ⟨c, hc, htot⟩ := exists_total_partial_coloring_at_hub (G := G) hx hnb
    (Finset.univ.filter fun e : E(G) ↦ (cInit e.val).isNone).card cInit hcInit hinv rfl
  refine ⟨EdgeColoring.mk (fun e ↦ (c e.val).get (htot e.val e.property)) ?_⟩
  intro e f v hef hev hfv hcol
  have hce : c e.val = some ((c e.val).get (htot e.val e.property)) := (Option.some_get _).symm
  have hcf : c f.val = some ((c e.val).get (htot e.val e.property)) := by
    rw [hcol]
    exact (Option.some_get _).symm
  exact hef (Subtype.ext (hc.2 e.val f.val v _ hev hfv hce hcf))

/-- **Chromatic-index bound via local hub extension.** Under the hypotheses of
`Graph.nonempty_edgeColoring_of_hub_bound`, the chromatic number of `G.lineGraph` is at most `k`. -/
theorem chromaticNumber_lineGraph_le_of_hub_bound (G : Graph α β) [G.Loopless] [Finite E(G)]
    (x : α) {k : ℕ}
    (hsub : Nonempty ((G.deleteVerts {x}).EdgeColoring (Fin k)))
    (hx : G.incidenceCount x ≤ k)
    (hnb : ∀ y ∈ V(G), y ≠ x → G.incidenceCount y + {e : β | G.IsLink e x y}.ncard ≤ k) :
    G.lineGraph.chromaticNumber ≤ (k : ℕ∞) := by
  have hcol : G.lineGraph.Colorable k := G.nonempty_edgeColoring_of_hub_bound x hsub hx hnb
  exact hcol.chromaticNumber_le

end MainTheorems

/-! ### Sharpness example -/

section HubStarWitness

/-- A `4`-vertex, `5`-edge loopless multigraph on `Fin 4` with simple edges `0 -- 1`, `0 -- 2`,
`1 -- 2` and a double edge `0 == 3`. Global Vizing gives `Δ + μ = 4 + 2 = 6`, whereas the local
hub bound at `0` yields a proper `4`-edge-coloring, matching the lower bound `deg(0) = 4`. -/
def hubStarGraph : Graph (Fin 4) (Fin 5) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v :=
    (e = 0 ∧ s(u, v) = s(0, 1)) ∨
    (e = 1 ∧ s(u, v) = s(0, 2)) ∨
    ((e = 2 ∨ e = 3) ∧ s(u, v) = s(0, 3)) ∨
    (e = 4 ∧ s(u, v) = s(1, 2))
  isLink_symm _ _ := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩
  eq_or_eq_of_isLink_of_isLink e u v w z h₁ h₂ := by
    have hsym : s(u, v) = s(w, z) := by
      rcases h₁ with ⟨rfl, h₁⟩ | ⟨rfl, h₁⟩ | ⟨rfl | rfl, h₁⟩ | ⟨rfl, h₁⟩ <;>
        rcases h₂ with ⟨h, h₂⟩ | ⟨h, h₂⟩ | ⟨h | h, h₂⟩ | ⟨h, h₂⟩ <;>
        first | exact h₁.trans h₂.symm | exact absurd h (by decide)
    rcases Sym2.eq_iff.1 hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_univ, true_iff]
    fin_cases e
    · exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, 2, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨0, 3, Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩))⟩
    · exact ⟨0, 3, Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩))⟩
    · exact ⟨1, 2, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Definitional expansion of the vertex set of `hubStarGraph`. -/
@[simp, grind =]
theorem hubStarGraph_vertexSet : V(hubStarGraph) = Set.univ := by
  unfold hubStarGraph
  rfl

/-- Definitional expansion of the edge set of `hubStarGraph`. -/
@[simp, grind =]
theorem hubStarGraph_edgeSet : E(hubStarGraph) = Set.univ := by
  unfold hubStarGraph
  rfl

/-- Definitional characterization of `hubStarGraph.IsLink`. -/
@[simp, grind =]
theorem hubStarGraph_isLink (e : Fin 5) (u v : Fin 4) :
    hubStarGraph.IsLink e u v ↔
      (e = 0 ∧ s(u, v) = s(0, 1)) ∨
      (e = 1 ∧ s(u, v) = s(0, 2)) ∨
      ((e = 2 ∨ e = 3) ∧ s(u, v) = s(0, 3)) ∨
      (e = 4 ∧ s(u, v) = s(1, 2)) :=
  Iff.rfl

/-- `hubStarGraph` is loopless. -/
instance instLooplessHubStarGraph : hubStarGraph.Loopless where
  not_isLoopAt _ _ h := by
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
      rcases Sym2.eq_iff.1 h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;>
      exact absurd h' (by decide)

/-- Explicit incidence characterization for `hubStarGraph`. -/
@[simp, grind =]
theorem hubStarGraph_inc (e : Fin 5) (x : Fin 4) :
    hubStarGraph.Inc e x ↔
      (x = 0 ∧ e ≠ 4) ∨
      (x = 1 ∧ (e = 0 ∨ e = 4)) ∨
      (x = 2 ∧ (e = 1 ∨ e = 4)) ∨
      (x = 3 ∧ (e = 2 ∨ e = 3)) := by
  constructor
  · rintro ⟨y, h⟩
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl | rfl, h⟩ | ⟨rfl, h⟩ <;>
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp
  · rintro (⟨rfl, he⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · fin_cases e
      · exact ⟨1, by simp⟩
      · exact ⟨2, by simp⟩
      · exact ⟨3, by simp⟩
      · exact ⟨3, by simp⟩
      · exact (he rfl).elim
    · exact ⟨0, by simp⟩
    · exact ⟨2, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩

/-- Incidence count of every vertex in `hubStarGraph`: `4` at hub `0`, and `2` at `1, 2, 3`. -/
theorem hubStarGraph_incidenceCount (x : Fin 4) :
    hubStarGraph.incidenceCount x = if x = 0 then 4 else 2 := by
  rw [incidenceCount_def]
  have hEq : hubStarGraph.incidenceSet x =
      (↑(Finset.univ.filter fun e : Fin 5 ↦
        (x = 0 ∧ e ≠ 4) ∨ (x = 1 ∧ (e = 0 ∨ e = 4)) ∨
        (x = 2 ∧ (e = 1 ∨ e = 4)) ∨ (x = 3 ∧ (e = 2 ∨ e = 3))) : Set (Fin 5)) := by
    ext e
    simp [mem_incidenceSet]
  rw [hEq, Set.ncard_coe_finset]
  fin_cases x <;> decide

/-- Hub `0` of `hubStarGraph` has incidence count `4`. -/
theorem hubStarGraph_incidenceCount_zero : hubStarGraph.incidenceCount 0 = 4 := by
  simp [hubStarGraph_incidenceCount]

/-- Every non-hub vertex `y ≠ 0` of `hubStarGraph` satisfies `deg(y) + μ(0, y) ≤ 4`. -/
theorem hubStarGraph_local_hub_bound (y : Fin 4) (hy : y ≠ 0) :
    hubStarGraph.incidenceCount y + {e : Fin 5 | hubStarGraph.IsLink e 0 y}.ncard ≤ 4 := by
  have hdeg : hubStarGraph.incidenceCount y = 2 := by
    simp [hubStarGraph_incidenceCount, hy]
  have hEq : {e : Fin 5 | hubStarGraph.IsLink e 0 y} =
      (↑(Finset.univ.filter fun e : Fin 5 ↦
        (e = 0 ∧ s((0 : Fin 4), y) = s(0, 1)) ∨
        (e = 1 ∧ s((0 : Fin 4), y) = s(0, 2)) ∨
        ((e = 2 ∨ e = 3) ∧ s((0 : Fin 4), y) = s(0, 3)) ∨
        (e = 4 ∧ s((0 : Fin 4), y) = s(1, 2))) : Set (Fin 5)) := by
    ext e
    simp
  rw [hdeg, hEq, Set.ncard_coe_finset]
  fin_cases y
  · exact (hy rfl).elim
  · decide
  · decide
  · decide

/-- Deleting hub `0` from `hubStarGraph` leaves only the single edge `4` (`1 -- 2`), which is
trivially `4`-edge-colorable. -/
theorem nonempty_edgeColoring_hubStarGraph_deleteVerts_zero :
    Nonempty ((hubStarGraph.deleteVerts {0}).EdgeColoring (Fin 4)) := by
  refine ⟨EdgeColoring.mk (fun _ ↦ 0) ?_⟩
  intro ⟨e, he⟩ ⟨f, hf⟩ _ hef _ _ _
  have heq : ∀ {g : Fin 5}, g ∈ E(hubStarGraph.deleteVerts {0}) → g = 4 := by
    intro g hg
    rw [hubStarGraph.edgeSet_deleteVerts] at hg
    obtain ⟨u, v, hl, hu0, hv0⟩ := hg
    rw [hubStarGraph_isLink] at hl
    rcases hl with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩
    · rcases Sym2.eq_iff.1 h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp at hu0 hv0
    · rcases Sym2.eq_iff.1 h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp at hu0 hv0
    · rcases Sym2.eq_iff.1 h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp at hu0 hv0
    · rfl
  exact hef (Subtype.ext ((heq he).trans (heq hf).symm))

/-- Non-vacuity witness: `hubStarGraph` satisfies all hypotheses of
`Graph.nonempty_edgeColoring_of_hub_bound` at hub `0` with `k = 4`, yielding a proper
`4`-edge-coloring (strictly improving on global Vizing's `Δ + μ = 6`). -/
theorem nonempty_edgeColoring_hubStarGraph_four :
    Nonempty (hubStarGraph.EdgeColoring (Fin 4)) :=
  hubStarGraph.nonempty_edgeColoring_of_hub_bound 0
    nonempty_edgeColoring_hubStarGraph_deleteVerts_zero
    hubStarGraph_incidenceCount_zero.le
    fun y _ hy ↦ hubStarGraph_local_hub_bound y hy

/-- Sharpness witness: `hubStarGraph` admits no proper `3`-edge-coloring. -/
theorem not_nonempty_edgeColoring_hubStarGraph_three :
    ¬ Nonempty (hubStarGraph.EdgeColoring (Fin 3)) := by
  rintro ⟨c⟩
  have hle := c.incidenceCount_le_card 0
  rw [hubStarGraph_incidenceCount_zero, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  omega

/-- The chromatic index of `hubStarGraph` equals `4`. -/
theorem chromaticNumber_lineGraph_hubStarGraph :
    hubStarGraph.lineGraph.chromaticNumber = 4 := by
  apply le_antisymm
  · exact hubStarGraph.chromaticNumber_lineGraph_le_of_hub_bound 0
      nonempty_edgeColoring_hubStarGraph_deleteVerts_zero
      hubStarGraph_incidenceCount_zero.le
      fun y _ hy ↦ hubStarGraph_local_hub_bound y hy
  · simpa [hubStarGraph_incidenceCount_zero] using
      hubStarGraph.incidenceCount_le_chromaticNumber_lineGraph 0

end HubStarWitness

end Graph
