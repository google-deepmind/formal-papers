module

public import TauCeti.Combinatorics.Graph.LineGraph

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Vizing's Edge-Coloring Theorem for Multigraphs

This module proves Vizing's edge-coloring theorem for loopless multigraphs with finitely many
edges (Vizing 1965): every loopless multigraph `G` with `[Finite E(G)]`, vertex incidence counts
at most `Δ`, and edge multiplicities at most `μ` admits a proper edge coloring with `Δ + μ`
colors, i.e. `χ'(G) ≤ Δ + μ`.

The proof works directly on Mathlib's canonical multigraph type `Graph α β` and TauCeti's
`Graph.EdgeColoring`, `Graph.lineGraph`, and `Graph.incidenceCount` APIs, using maximal multifans,
parent-chain linear subfans, and Kempe alternating-path recolorings.

## Main declarations

- `Graph.nonempty_edgeColoring_vizing`: Vizing's edge-coloring theorem for loopless multigraphs
  with finitely many edges, yielding `Nonempty (G.EdgeColoring (Fin (Δ + μ)))`.
- `Graph.chromaticNumber_lineGraph_le_vizing`: chromatic-index bound
  `G.lineGraph.chromaticNumber ≤ (Δ + μ : ℕ∞)` for loopless multigraphs with finitely many edges.
- `Graph.nonempty_edgeColoring_vizing_simple`,
  `Graph.chromaticNumber_lineGraph_le_vizing_simple`: simple-graph specializations (`μ = 1`)
  yielding `Δ + 1` colors.
- `Graph.fatTriangle`: the fat triangle on `Fin 3` with edge multiplicity `2` (`Δ = 4`, `μ = 2`),
  together with its API lemmas (`fatTriangle_vertexSet`, `fatTriangle_edgeSet`,
  `fatTriangle_isLink`, `fatTriangle_inc`, `fatTriangle_incidenceCount`,
  `fatTriangle_multiplicity_le`, `fatTriangle_lineGraph_eq_top`), sharpness proofs
  `chromaticNumber_lineGraph_fatTriangle` (`χ' = 6 = Δ + μ`) and
  `not_nonempty_edgeColoring_fatTriangle_five`, and non-vacuity witness
  `nonempty_edgeColoring_fatTriangle_six`.

## Source correspondence

- V. G. Vizing, *Critical graphs with given chromatic class*, Diskret. Analiz 5 (1965), 9–17.
- R. Diestel, *Graph Theory*, 5th ed., Springer, 2017, Chapter 5 (multigraph edge-coloring bound
  via multifans and Kempe chains).
-/

@[expose] public section

open Set Finset

namespace Graph

/-! ### Partial edge colorings, linear fans, multifans, and Kempe swaps -/

section MultigraphVizingProof

section Helpers

variable {α β κ : Type*}

/-- A valid partial edge coloring `c : β → Option κ` of `G`: every colored edge belongs to `E(G)`,
and distinct edges sharing a common endpoint receive distinct colors. -/
private def IsValidPartial (G : Graph α β) (c : β → Option κ) : Prop :=
  (∀ e, (c e).isSome → e ∈ E(G)) ∧
  ∀ e₁ e₂ x a, G.Inc e₁ x → G.Inc e₂ x → c e₁ = some a → c e₂ = some a → e₁ = e₂

/-- A color `a` is *free* (missing) at vertex `v` under the partial edge coloring `c`. -/
private def IsFree (G : Graph α β) (c : β → Option κ) (v : α) (a : κ) : Prop :=
  ∀ e, G.Inc e v → c e ≠ some a

private lemma isValidPartial_none (G : Graph α β) :
    IsValidPartial G (fun _ : β ↦ (none : Option κ)) :=
  ⟨fun _ h ↦ by simp at h, fun _ _ _ _ _ _ h ↦ by simp at h⟩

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
      have hz : z = x ∨ z = y := (h₁' ▸ h₁).eq_or_eq_of_isLink hlink
      exact False.elim (hz.elim (fun hzx ↦ hx e₂ (hzx ▸ h₂) (hb ▸ hc₂))
        (fun hzy ↦ hy e₂ (hzy ▸ h₂) (hb ▸ hc₂)))
    · rw [Function.update_of_ne h₁'] at hc₁
      rw [h₂', Function.update_self] at hc₂
      have hb : a = b := Option.some.inj hc₂
      have hz : z = x ∨ z = y := (h₂' ▸ h₂).eq_or_eq_of_isLink hlink
      exact False.elim (hz.elim (fun hzx ↦ hx e₁ (hzx ▸ h₁) (hb ▸ hc₁))
        (fun hzy ↦ hy e₁ (hzy ▸ h₁) (hb ▸ hc₁)))
    · exact hc.2 e₁ e₂ z b h₁ h₂ (by simpa [h₁'] using hc₁) (by simpa [h₂'] using hc₂)

private lemma isFree_update_none [DecidableEq β] {G : Graph α β} {c : β → Option κ}
    {v : α} {a : κ} (hfree : IsFree G c v a) (e₀ : β) :
    IsFree G (Function.update c e₀ none) v a := by
  intro e he hcol
  by_cases h : e = e₀
  · simp [h] at hcol
  · exact hfree e he (by simpa [h] using hcol)

/-- A *linear fan* at vertex `x` is a nonempty list `L` of `(edge, neighbor)` pairs with pairwise
distinct neighbors of `x` such that `L[0].1` is uncolored and for each `i + 1 < L.length`, the edge
`L[i + 1].1` is colored with a color free at `L[i].2`. -/
private def IsLinearFan (G : Graph α β) (c : β → Option κ) (x : α) (L : List (β × α)) : Prop :=
  (L.map Prod.snd).Nodup ∧
  (∀ p ∈ L, G.IsLink p.1 x p.2) ∧
  L ≠ [] ∧
  (∀ h0 : L ≠ [], c (L[0]'(List.length_pos_of_ne_nil h0)).1 = none) ∧
  ∀ (i : ℕ) (hi : i + 1 < L.length),
    ∃ a : κ, c (L[i + 1]'hi).1 = some a ∧ IsFree G c (L[i]'(Nat.lt_of_succ_lt hi)).2 a

/-- Any nonempty prefix `L.take (q + 1)` of a linear fan `L` with `q < L.length` is a linear fan. -/
private lemma isLinearFan_take {G : Graph α β} {c : β → Option κ} {x : α} {L : List (β × α)}
    (hL : IsLinearFan G c x L) {q : ℕ} (hq : q < L.length) :
    IsLinearFan G c x (L.take (q + 1)) := by
  obtain ⟨hnodup, hlink, hne, h0, hstep⟩ := hL
  have hlen : (L.take (q + 1)).length = q + 1 := List.length_take_of_le hq
  have hne' : L.take (q + 1) ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  refine ⟨by rw [List.map_take]; exact hnodup.take,
    fun p hp ↦ hlink p (List.mem_of_mem_take hp), hne', ?_, ?_⟩
  · intro _
    simpa [List.getElem_take] using h0 hne
  · intro i hi
    have hi' : i + 1 < L.length := lt_of_lt_of_le (by omega) hq
    simpa [List.getElem_take] using hstep i hi'

/-- Shifting a linear fan `L` when a color `γ` is free at both `x` and the last neighbor of `L`
yields a valid partial coloring whose colored edge set gains precisely `L[0].1`. -/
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
    have hc₀_y₀ : IsFree G c₀ y₀ a₁ := isFree_update_none ha₁_free e₁
    let c₁ := Function.update c₀ e₀ (some a₁)
    have hc₁ : IsValidPartial G c₁ := isValidPartial_update_some hc₀ hlink0 hc₀_x hc₀_y₀
    have hc₁_free_of_ne : ∀ v, v ≠ x → v ≠ y₀ → ∀ δ, IsFree G c v δ → IsFree G c₁ v δ := by
      intro v hvx hvy₀ δ hfree e he hcol
      have hne0 : e ≠ e₀ := fun heq ↦ (he.eq_or_eq_of_isLink (heq ▸ hlink0)).elim hvx hvy₀
      have hcol0 : c₀ e = some δ := by simpa [c₁, hne0] using hcol
      exact isFree_update_none hfree e₁ e he hcol0
    have hxγ₁ : IsFree G c₁ x γ := fun e he hcol ↦ by
      by_cases h : e = e₀
      · have hγa₁ : a₁ = γ := Option.some.inj (by simpa [c₁, h] using hcol)
        exact hxγ e₁ hlink1.inc_left (hγa₁ ▸ ha₁_col)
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
      have hv_ne_x : (((e₁, y₁) :: rest)[i]'(Nat.lt_of_succ_lt hi)).2 ≠ x :=
        (hlink _ (List.mem_cons_of_mem _ hmem)).ne.symm
      have hv_ne_y₀ : (((e₁, y₁) :: rest)[i]'(Nat.lt_of_succ_lt hi)).2 ≠ y₀ := fun h ↦
        hy₀_notMem (h ▸ List.mem_map_of_mem hmem)
      exact ⟨a, by simp only [List.getElem_cons_succ]; simpa [c₁, c₀, he0, he1] using ha_col,
        hc₁_free_of_ne _ hv_ne_x hv_ne_y₀ a ha_free⟩
    have hlast_mem : ((e₁, y₁) :: rest).getLast (List.cons_ne_nil _ _) ∈ (e₁, y₁) :: rest :=
      List.getLast_mem _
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

/-- A *multifan* at vertex `x` is a nonempty list `F` of `(edge, neighbor)` pairs with pairwise
distinct neighbors of `x` such that `F[0].1` is uncolored and for each positive index `i`, there is
some earlier index `p < i` such that `F[i].1` is colored with a color free at `F[p].2`. -/
private def IsMultifan (G : Graph α β) (c : β → Option κ) (x : α) (F : List (β × α)) : Prop :=
  (F.map Prod.snd).Nodup ∧
  (∀ p ∈ F, G.IsLink p.1 x p.2) ∧
  F ≠ [] ∧
  (∀ h0 : F ≠ [], c (F[0]'(List.length_pos_of_ne_nil h0)).1 = none) ∧
  ∀ (i : ℕ) (hi : i < F.length), i ≠ 0 →
    ∃ p, ∃ hp : p < i, ∃ a : κ, c (F[i]'hi).1 = some a ∧ IsFree G c (F[p]'(lt_trans hp hi)).2 a

/-- Following parent pointers backwards from any index `m` of a multifan `F` extracts a linear
subfan starting at `F[0]` and ending at `F[m]`. -/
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
      · rw [List.mem_singleton.1 hq]
        exact hF.2.1 _ (List.getElem_mem _)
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
        refine ⟨?_, fun q hq ↦ ?_, hL'ne, fun _ ↦ ?_, fun i hi ↦ ?_⟩
        · rw [List.map_append, List.map_singleton]
          refine List.nodup_append.2 ⟨hL.1, List.nodup_singleton _, fun v hv w hw hvw ↦ ?_⟩
          subst hvw
          rw [List.mem_singleton.1 hw] at hv
          exact hnotMem hv
        · rcases List.mem_append.1 hq with hq | hq
          · exact hL.2.1 q hq
          · rw [List.mem_singleton.1 hq]
            exact hF.2.1 _ (List.getElem_mem _)
        · simpa [L', List.getElem_append_left hLpos] using hL.2.2.2.1 hLne
        · rw [List.length_append, List.length_singleton] at hi
          by_cases hil : i + 1 < L.length
          · simpa [L', List.getElem_append_left hil,
              List.getElem_append_left (Nat.lt_of_succ_lt hil)] using hL.2.2.2.2 i hil
          · have hi_eq : i + 1 = L.length := by omega
            have hi_lt : i < L.length := by omega
            have hlast : L[i]'hi_lt = L.getLast hLne := by
              rw [List.getLast_eq_getElem]; congr 1; omega
            refine ⟨a, ?_, ?_⟩
            · simp [L', hi_eq, ha_col]
            · simpa [L', List.getElem_append_left hi_lt, hlast, hLlast] using ha_free
      refine ⟨L', hL'fan, by simpa [L', List.getElem_append_left hLpos] using hL0,
        by simp [L'], fun q hq ↦ ?_⟩
      rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨k, hkp, hkF, rfl⟩ := hLsub q hq
        exact ⟨k, le_trans hkp (Nat.le_of_lt hpm), hkF, rfl⟩
      · exact ⟨m, le_rfl, hm, List.mem_singleton.1 hq⟩

/-- Every uncolored edge `e₀` linking `x` and `y₀` in a graph with finitely many edges extends to a
maximum-length multifan at `x` starting with `(e₀, y₀)`. -/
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
        (i := i.val) (hi := by simp) (j := j.val) (hj := by simp)).1
        (by simpa using hy))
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
  rcases hc₁ with hc₁ | hc₁ <;> rcases hc₂ with hc₂ | hc₂ <;> rcases hc₃ with hc₃ | hc₃
  · exact Or.inl (hl₁.right_unique (hc.2 e₁ e₂ z γ hl₁.inc_left hl₂.inc_left hc₁ hc₂ ▸ hl₂))
  · exact Or.inl (hl₁.right_unique (hc.2 e₁ e₂ z γ hl₁.inc_left hl₂.inc_left hc₁ hc₂ ▸ hl₂))
  · exact Or.inr (Or.inl
      (hl₁.right_unique (hc.2 e₁ e₃ z γ hl₁.inc_left hl₃.inc_left hc₁ hc₃ ▸ hl₃)))
  · exact Or.inr (Or.inr
      (hl₂.right_unique (hc.2 e₂ e₃ z δ hl₂.inc_left hl₃.inc_left hc₂ hc₃ ▸ hl₃)))
  · exact Or.inr (Or.inr
      (hl₂.right_unique (hc.2 e₂ e₃ z γ hl₂.inc_left hl₃.inc_left hc₂ hc₃ ▸ hl₃)))
  · exact Or.inr (Or.inl
      (hl₁.right_unique (hc.2 e₁ e₃ z δ hl₁.inc_left hl₃.inc_left hc₁ hc₃ ▸ hl₃)))
  · exact Or.inl (hl₁.right_unique (hc.2 e₁ e₂ z δ hl₁.inc_left hl₂.inc_left hc₁ hc₂ ▸ hl₂))
  · exact Or.inl (hl₁.right_unique (hc.2 e₁ e₂ z δ hl₁.inc_left hl₂.inc_left hc₁ hc₂ ▸ hl₂))

private lemma kempeGraph_deg_le_one_of_free_left {G : Graph α β} {c : β → Option κ}
    (hc : IsValidPartial G c) {γ δ : κ} {v : α} (hv : IsFree G c v γ) {w₁ w₂ : α}
    (h₁ : (kempeGraph G c γ δ).Adj v w₁) (h₂ : (kempeGraph G c γ δ).Adj v w₂) : w₁ = w₂ := by
  obtain ⟨_, e₁, hl₁, hc₁⟩ := h₁
  obtain ⟨_, e₂, hl₂, hc₂⟩ := h₂
  have h1 := hc₁.resolve_left (hv e₁ hl₁.inc_left)
  have h2 := hc₂.resolve_left (hv e₂ hl₂.inc_left)
  exact hl₁.right_unique (hc.2 e₁ e₂ v δ hl₁.inc_left hl₂.inc_left h1 h2 ▸ hl₂)

private lemma kempeGraph_deg_le_one_of_free_right {G : Graph α β} {c : β → Option κ}
    (hc : IsValidPartial G c) {γ δ : κ} {v : α} (hv : IsFree G c v δ) {w₁ w₂ : α}
    (h₁ : (kempeGraph G c γ δ).Adj v w₁) (h₂ : (kempeGraph G c γ δ).Adj v w₂) : w₁ = w₂ := by
  obtain ⟨_, e₁, hl₁, hc₁⟩ := h₁
  obtain ⟨_, e₂, hl₂, hc₂⟩ := h₂
  have h1 := hc₁.resolve_right (hv e₁ hl₁.inc_left)
  have h2 := hc₂.resolve_right (hv e₂ hl₂.inc_left)
  exact hl₁.right_unique (hc.2 e₁ e₂ v γ hl₁.inc_left hl₂.inc_left h1 h2 ▸ hl₂)

private lemma eq_of_isPath_of_deg_le_two_aux {H : SimpleGraph α}
    (hdeg2 : ∀ z w₁ w₂ w₃, H.Adj z w₁ → H.Adj z w₂ → H.Adj z w₃ → w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃)
    {a b : α}
    (ha : ∀ w₁ w₂, H.Adj a w₁ → H.Adj a w₂ → w₁ = w₂)
    (hb : ∀ w₁ w₂, H.Adj b w₁ → H.Adj b w₂ → w₁ = w₂) :
    ∀ {u r : α} (p : H.Walk u a) (q : H.Walk u b),
      p.IsPath → q.IsPath → H.Adj u r → r ∉ p.support → r ∉ q.support → a = b
  | u, r, .nil, .nil, _, _, _, _, _ => rfl
  | u, r, .nil, .cons (v := v) h₂ q', _, _, hr, _, hrq => by
    have hvr : v = r := ha v r h₂ hr
    refine False.elim (hrq ?_)
    rw [SimpleGraph.Walk.support_cons]
    exact List.mem_cons_of_mem u (hvr ▸ q'.start_mem_support)
  | u, r, .cons (v := v) h₁ p', .nil, _, _, hr, hrp, _ => by
    have hvr : v = r := hb v r h₁ hr
    refine False.elim (hrp ?_)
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
      · exact False.elim (hv₁r h)
      · exact False.elim (hv₂r h)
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
  · have hex : ∃ u, G.Inc e u ∧ (kempeGraph G c γ δ).Reachable s u := ⟨v, hev, hrv⟩
    simp [hrv, hex]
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
          have huw : u = w := heu.eq_of_isLink_of_ne_left hlw huv
          have hlink : G.IsLink e u v := (huw ▸ hlw).symm
          have hadj : (kempeGraph G c γ δ).Adj u v :=
            ⟨huv, e, hlink, hη.elim (fun h ↦ Or.inl (h ▸ hce)) (fun h ↦ Or.inr (h ▸ hce))⟩
          exact hrv (hru.trans hadj.reachable)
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

/-- Given a linear fan `L` at `x` with `γ` free at `x`, `δ` free at the last neighbor `y_last`,
and `y_last` not in the `(γ, δ)`-Kempe component of `x`, swapping `γ ↔ δ` on the component of
`y_last` and shifting the shortest prefix ending at a vertex in that component missing `δ`
extends the partial coloring to cover `L[0].1`. -/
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
  have hnot_x : ¬ (kempeGraph G c γ δ).Reachable yLast x :=
    fun h ↦ hnot h.symm
  have hex : ∃ q : ℕ, ∃ hq : q < L.length,
      (kempeGraph G c γ δ).Reachable yLast (L[q]'hq).2 ∧ IsFree G c (L[q]'hq).2 δ := by
    refine ⟨L.length - 1, Nat.sub_lt hLpos Nat.one_pos, ?_, ?_⟩
    · have hEq : (L[L.length - 1]'(Nat.sub_lt hLpos Nat.one_pos)).2 = yLast := by
        simp [yLast, List.getLast_eq_getElem hLne]
      rw [hEq]
    · simpa [List.getLast_eq_getElem hLne] using hδ
  let q := Nat.find hex
  obtain ⟨hq, hq_reach, hq_free⟩ := Nat.find_spec hex
  have hq_min : ∀ t < q, ∀ ht : t < L.length,
      (kempeGraph G c γ δ).Reachable yLast (L[t]'ht).2 → ¬ IsFree G c (L[t]'ht).2 δ :=
    fun t htq ht hreach hfree ↦ Nat.find_min hex htq ⟨ht, hreach, hfree⟩
  let c' := swapKempe G c γ δ yLast
  have hc' : IsValidPartial G c' := isValidPartial_swapKempe hc γ δ yLast
  have hc'_at_x : ∀ e, G.Inc e x → c' e = c e := by
    intro e he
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
      have hinc0 : G.Inc (L'[0]'(List.length_pos_of_ne_nil hL'_ne)).1 x :=
        (hL'_orig.2.1 _ (List.getElem_mem _)).inc_left
      rw [hc'_at_x _ hinc0]
      exact hL'_orig.2.2.2.1 hL'_ne
    · intro i hi
      have hi_lt : i + 1 < q + 1 := by omega
      have hi_L : i + 1 < L.length := lt_of_lt_of_le (by omega) hq
      have hi_q : i < q := by omega
      obtain ⟨a, ha_col, ha_free⟩ := hL.2.2.2.2 i hi_L
      have hinc : G.Inc (L[i + 1]'hi_L).1 x := (hL.2.1 _ (List.getElem_mem _)).inc_left
      have ha_col' : c' (L'[i + 1]'hi).1 = some a := by
        simpa [L', List.getElem_take, hc'_at_x _ hinc] using ha_col
      have ha_free' : IsFree G c' (L'[i]'(Nat.lt_of_succ_lt hi)).2 a := by
        simp only [L', List.getElem_take]
        by_cases hreach : (kempeGraph G c γ δ).Reachable yLast (L[i]'(Nat.lt_of_succ_lt hi_L)).2
        · have haγ : a ≠ γ := fun h ↦ hγ _ hinc (h ▸ ha_col)
          have haδ : a ≠ δ := fun h ↦ hq_min i hi_q (Nat.lt_of_succ_lt hi_L) hreach (h ▸ ha_free)
          exact isFree_swapKempe_of_ne haγ haδ yLast _ ha_free
        · exact isFree_swapKempe_of_not_reachable hreach ha_free
      exact ⟨a, ha_col', ha_free'⟩
  have hxγ' : IsFree G c' x γ := isFree_swapKempe_of_not_reachable hnot_x hγ
  have hyqγ' : IsFree G c' (L'.getLast hL'_ne).2 γ := by
    rw [hL'_last]
    simpa [c'] using isFree_swapKempe_swap_of_reachable hq_reach hq_free
  obtain ⟨c'', hc'', hsupp''⟩ := shiftLinearFan_and_color x γ L' c' hL'_ne hc' hL'_fan hxγ' hyqγ'
  refine ⟨c'', hc'', fun e ↦ ?_⟩
  simpa [hL'_0, c', swapKempe_isSome] using hsupp'' e

/-- The finite set of colors in `Fin k` free at vertex `v` under `c`. -/
private noncomputable def freeFinset {k : ℕ} (G : Graph α β) (c : β → Option (Fin k)) (v : α) :
    Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun a ↦ IsFree G c v a

private lemma mem_freeFinset {k : ℕ} {G : Graph α β} {c : β → Option (Fin k)} {v : α}
    {a : Fin k} : a ∈ freeFinset G c v ↔ IsFree G c v a := by
  classical
  simp [freeFinset]

/-- At any vertex `v` of incidence count at most `Δ`, at least `μ` colors of `Fin (Δ + μ)` are
free under any partial coloring. -/
private lemma card_freeFinset_ge {G : Graph α β} [Finite E(G)] {Δ μ : ℕ}
    {c : β → Option (Fin (Δ + μ))} {v : α} (hv : G.incidenceCount v ≤ Δ) :
    μ ≤ (freeFinset G c v).card := by
  classical
  let used := Finset.univ.filter fun a : Fin (Δ + μ) ↦ ¬ IsFree G c v a
  have hsum : (freeFinset G c v).card + used.card = Δ + μ := by
    simpa [freeFinset, used, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (Δ + μ))))
        (p := fun a ↦ IsFree G c v a)
  have hfin : (G.incidenceSet v).Finite := G.finite_incidenceSet v
  have _ : Finite (G.incidenceSet v) := hfin.to_subtype
  have hinj : ∃ f : used → G.incidenceSet v, Function.Injective f := by
    have hex : ∀ a : used, ∃ e : G.incidenceSet v, c e.val = some a.val := by
      intro ⟨a, ha⟩
      have hnot : ¬ IsFree G c v a := (Finset.mem_filter.1 ha).2
      simp only [IsFree, not_forall, Classical.not_not] at hnot
      obtain ⟨e, he, hcol⟩ := hnot
      exact ⟨⟨e, he⟩, hcol⟩
    refine ⟨fun a ↦ (hex a).choose, fun a₁ a₂ h ↦ Subtype.ext ?_⟩
    dsimp only at h
    have h1 := (hex a₁).choose_spec
    have h2 := (hex a₂).choose_spec
    rw [h] at h1
    exact Option.some.inj (h1.symm.trans h2)
  obtain ⟨f, hf⟩ := hinj
  have hused : used.card ≤ G.incidenceCount v := by
    calc used.card = Nat.card used := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ ≤ Nat.card (G.incidenceSet v) := Nat.card_le_card_of_injective f hf
      _ = (G.incidenceSet v).ncard := Nat.card_coe_set_eq _
      _ = G.incidenceCount v := (G.incidenceCount_def v).symm
  omega

/-- At any vertex `v` of incidence count at most `Δ` incident to an uncolored edge `e₀`, at least
`μ + 1` colors of `Fin (Δ + μ)` are free. -/
private lemma card_freeFinset_ge_succ {G : Graph α β} [Finite E(G)] {Δ μ : ℕ}
    {c : β → Option (Fin (Δ + μ))} {v : α} (hv : G.incidenceCount v ≤ Δ)
    {e₀ : β} (he₀ : G.Inc e₀ v) (hnone : c e₀ = none) :
    μ + 1 ≤ (freeFinset G c v).card := by
  classical
  let used := Finset.univ.filter fun a : Fin (Δ + μ) ↦ ¬ IsFree G c v a
  have hsum : (freeFinset G c v).card + used.card = Δ + μ := by
    simpa [freeFinset, used, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (Δ + μ))))
        (p := fun a ↦ IsFree G c v a)
  have hfin : (G.incidenceSet v).Finite := G.finite_incidenceSet v
  have hfin_diff : (G.incidenceSet v \ {e₀}).Finite := hfin.sdiff
  have _ : Finite (G.incidenceSet v \ {e₀} : Set β) := hfin_diff.to_subtype
  have hinj : ∃ f : used → (G.incidenceSet v \ {e₀} : Set β), Function.Injective f := by
    have hex : ∀ a : used, ∃ e : (G.incidenceSet v \ {e₀} : Set β), c e.val = some a.val := by
      intro ⟨a, ha⟩
      have hnot : ¬ IsFree G c v a := (Finset.mem_filter.1 ha).2
      simp only [IsFree, not_forall, Classical.not_not] at hnot
      obtain ⟨e, he, hcol⟩ := hnot
      have hne : e ≠ e₀ := fun h ↦ by simp [h, hnone] at hcol
      exact ⟨⟨e, he, hne⟩, hcol⟩
    refine ⟨fun a ↦ (hex a).choose, fun a₁ a₂ h ↦ Subtype.ext ?_⟩
    dsimp only at h
    have h1 := (hex a₁).choose_spec
    have h2 := (hex a₂).choose_spec
    rw [h] at h1
    exact Option.some.inj (h1.symm.trans h2)
  obtain ⟨f, hf⟩ := hinj
  have hused : used.card + 1 ≤ G.incidenceCount v := by
    have hle : used.card ≤ (G.incidenceSet v \ {e₀}).ncard := by
      calc used.card = Nat.card used := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
        _ ≤ Nat.card (G.incidenceSet v \ {e₀} : Set β) := Nat.card_le_card_of_injective f hf
        _ = (G.incidenceSet v \ {e₀}).ncard := Nat.card_coe_set_eq _
    have hdiff : (G.incidenceSet v \ {e₀}).ncard + 1 = (G.incidenceSet v).ncard :=
      Set.ncard_sdiff_singleton_add_one he₀ hfin
    rw [incidenceCount_def, ← hdiff]
    exact Nat.add_le_add_right hle 1
  omega

/-- In a maximal multifan `F` at `x` such that no color is free at both `x` and a neighbor in `F`,
two distinct neighbors in `F` must share a common free color. -/
private lemma exists_shared_free_in_max_multifan {G : Graph α β} [Finite E(G)]
    {Δ μ : ℕ}
    (hdeg : ∀ v ∈ V(G), G.incidenceCount v ≤ Δ)
    (hmult : ∀ u v : α, {e : β | G.IsLink e u v}.ncard ≤ μ)
    {c : β → Option (Fin (Δ + μ))} {e₀ : β} {x y₀ : α}
    {F : List (β × α)} (hF : IsMultifan G c x F)
    (hF0 : F[0]'(List.length_pos_of_ne_nil hF.2.2.1) = (e₀, y₀))
    (hFmax : ∀ (F' : List (β × α)) (hF' : IsMultifan G c x F'),
      F'[0]'(List.length_pos_of_ne_nil hF'.2.2.1) = (e₀, y₀) → F'.length ≤ F.length)
    (hno_shared : ∀ i : Fin F.length, ∀ γ : Fin (Δ + μ),
      ¬ (IsFree G c x γ ∧ IsFree G c (F[i]).2 γ)) :
    ∃ i j : Fin F.length, i ≠ j ∧ ∃ γ : Fin (Δ + μ),
      IsFree G c (F[i]).2 γ ∧ IsFree G c (F[j]).2 γ := by
  classical
  by_contra hdisj
  push Not at hdisj
  have hpair : Pairwise fun i j : Fin F.length ↦
      Disjoint (freeFinset G c (F[i]).2) (freeFinset G c (F[j]).2) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro γ hγi hγj
    exact hdisj i j hij γ (mem_freeFinset.1 hγi) (mem_freeFinset.1 hγj)
  let U : Finset (Fin (Δ + μ)) :=
    Finset.univ.biUnion fun i : Fin F.length ↦ freeFinset G c (F[i]).2
  have hFpos : 0 < F.length := List.length_pos_of_ne_nil hF.2.2.1
  let i0 : Fin F.length := ⟨0, hFpos⟩
  have hU_lower : F.length * μ + 1 ≤ U.card := by
    have hcard_eq : U.card = ∑ i : Fin F.length, (freeFinset G c (F[i]).2).card :=
      Finset.card_biUnion fun i _ j _ hij ↦ hpair hij
    rw [hcard_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have h0_ge : μ + 1 ≤ (freeFinset G c (F[i0]).2).card := by
      have hlink0 : G.IsLink e₀ x y₀ := by
        simpa [hF0] using hF.2.1 _ (List.getElem_mem hFpos)
      have hnone0 : c e₀ = none := by
        simpa [hF0] using hF.2.2.2.1 hF.2.2.1
      have hFi0 : (F[i0]).2 = y₀ := by simpa [i0] using congrArg Prod.snd hF0
      rw [hFi0]
      exact card_freeFinset_ge_succ (hdeg y₀ hlink0.right_mem) hlink0.inc_right hnone0
    have hrest_ge : (F.length - 1) * μ ≤
        ∑ i ∈ Finset.univ.erase i0, (freeFinset G c (F[i]).2).card := by
      calc (F.length - 1) * μ
          = ∑ _i ∈ Finset.univ.erase i0, μ := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ i0)]
        _ ≤ ∑ i ∈ Finset.univ.erase i0, (freeFinset G c (F[i]).2).card :=
            Finset.sum_le_sum fun i _ ↦
              card_freeFinset_ge (hdeg _ (hF.2.1 _ (List.getElem_mem _)).right_mem)
    have hmul : (μ + 1) + (F.length - 1) * μ = F.length * μ + 1 := by
      cases hlen : F.length with
      | zero => omega
      | succ k => simp [Nat.succ_mul]; omega
    omega
  -- Every color `γ ∈ U` is used on some edge `e_γ` at `x` whose other endpoint lies in `F`.
  let S : Set β := ⋃ k : Fin F.length, {e : β | G.IsLink e x (F[k]).2}
  have hS_sub : S ⊆ E(G) := by
    intro e he
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 he
    exact hk.edge_mem
  have hS_fin : S.Finite := (Set.finite_coe_iff.mp inferInstance).subset hS_sub
  have _ : Finite S := hS_fin.to_subtype
  have hex_edge : ∀ γ : U, ∃ e : S, c e.val = some γ.val := by
    intro ⟨γ, hγ⟩
    obtain ⟨i, _, hγi⟩ := Finset.mem_biUnion.1 hγ
    have hfree_i : IsFree G c (F[i]).2 γ := mem_freeFinset.1 hγi
    have hnot_x : ¬ IsFree G c x γ := fun hxγ ↦ hno_shared i γ ⟨hxγ, hfree_i⟩
    simp only [IsFree, not_forall, Classical.not_not] at hnot_x
    obtain ⟨e, hex, hce⟩ := hnot_x
    obtain ⟨z, hlz⟩ := hex
    have hz_mem : z ∈ F.map Prod.snd := by
      by_contra hz_not
      let F' := F ++ [(e, z)]
      have hF'ne : F' ≠ [] := List.append_ne_nil_of_right_ne_nil F (List.cons_ne_nil _ _)
      have hF' : IsMultifan G c x F' := by
        refine ⟨?_, fun q hq ↦ ?_, hF'ne, fun _ ↦ ?_, fun t ht ht0 ↦ ?_⟩
        · rw [List.map_append, List.map_singleton]
          refine List.nodup_append.2 ⟨hF.1, List.nodup_singleton z, fun v hv w hw hvw ↦ ?_⟩
          subst hvw
          rw [List.mem_singleton.1 hw] at hv
          exact hz_not hv
        · rcases List.mem_append.1 hq with hq | hq
          · exact hF.2.1 q hq
          · rw [List.mem_singleton.1 hq]; exact hlz
        · simpa [F', List.getElem_append_left hFpos] using hF.2.2.2.1 hF.2.2.1
        · rw [List.length_append, List.length_singleton] at ht
          by_cases htl : t < F.length
          · obtain ⟨p, hpt, a, hac, haf⟩ := hF.2.2.2.2 t htl ht0
            exact ⟨p, hpt, a, by simpa [F', List.getElem_append_left htl] using hac,
              by simpa [F', List.getElem_append_left (lt_trans hpt htl)] using haf⟩
          · have ht_eq : t = F.length := by omega
            refine ⟨i.val, by omega, γ, ?_, ?_⟩
            · simp [F', ht_eq, hce]
            · simpa [F', List.getElem_append_left i.isLt] using hfree_i
      have hle := hFmax F' hF' (by simpa [F', List.getElem_append_left hFpos] using hF0)
      simp [F'] at hle
    obtain ⟨q, hqF, hqz⟩ := List.mem_map.1 hz_mem
    obtain ⟨k, hk, hFk⟩ := List.getElem_of_mem hqF
    exact ⟨⟨e, Set.mem_iUnion.2 ⟨⟨k, hk⟩, by simpa [hFk, hqz] using hlz⟩⟩, hce⟩
  have hU_le_S : U.card ≤ S.ncard := by
    have hinj : Function.Injective (fun γ : U ↦ (hex_edge γ).choose) := by
      intro γ₁ γ₂ h
      dsimp only at h
      have h1 := (hex_edge γ₁).choose_spec
      have h2 := (hex_edge γ₂).choose_spec
      rw [h] at h1
      exact Subtype.ext (Option.some.inj (h1.symm.trans h2))
    calc U.card = Nat.card U := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ ≤ Nat.card S := Nat.card_le_card_of_injective _ hinj
      _ = S.ncard := Nat.card_coe_set_eq _
  have hS_upper : S.ncard ≤ F.length * μ := by
    have _ : Fintype E(G) := Fintype.ofFinite E(G)
    let T : Fin F.length → Finset E(G) :=
      fun k ↦ Finset.univ.filter fun e : E(G) ↦ G.IsLink e.val x (F[k]).2
    have hT_card : ∀ k : Fin F.length, (T k).card ≤ μ := by
      intro k
      have hEq : (T k).card = {e : β | G.IsLink e x (F[k]).2}.ncard := by
        rw [← Set.ncard_coe_finset]
        have hsub : {e : β | G.IsLink e x (F[k]).2} ⊆ E(G) := fun _ he ↦ he.edge_mem
        calc (↑(T k) : Set E(G)).ncard
            = {e : E(G) | e.val ∈ {e : β | G.IsLink e x (F[k]).2}}.ncard := by
              congr 1; ext e; simp [T]
          _ = ({e : β | G.IsLink e x (F[k]).2} ∩ E(G)).ncard :=
              Set.ncard_subtype (fun e ↦ e ∈ E(G)) _
          _ = {e : β | G.IsLink e x (F[k]).2}.ncard := by
              rw [Set.inter_eq_left.2 hsub]
      rw [hEq]
      exact hmult x (F[k]).2
    have hS_eq : S.ncard = (Finset.univ.biUnion T).card := by
      rw [← Set.ncard_coe_finset]
      calc S.ncard = (S ∩ E(G)).ncard := by rw [Set.inter_eq_left.2 hS_sub]
        _ = {e : E(G) | e.val ∈ S}.ncard := (Set.ncard_subtype (fun e ↦ e ∈ E(G)) S).symm
        _ = (↑(Finset.univ.biUnion T) : Set E(G)).ncard := by
          congr 1; ext e
          simp [S, T]
    rw [hS_eq]
    calc (Finset.univ.biUnion T).card
        ≤ ∑ k : Fin F.length, (T k).card := Finset.card_biUnion_le
      _ ≤ ∑ _k : Fin F.length, μ := Finset.sum_le_sum fun k _ ↦ hT_card k
      _ = F.length * μ := by simp
  omega

/-- Key Vizing extension lemma for multigraphs: any valid partial `Fin (Δ + μ)`-edge-coloring can
be recolored to cover one additional uncolored edge `e₀`. -/
private lemma extend_partial_coloring {G : Graph α β} [G.Loopless] [Finite E(G)] {Δ μ : ℕ}
    (hdeg : ∀ v ∈ V(G), G.incidenceCount v ≤ Δ)
    (hmult : ∀ u v : α, {e : β | G.IsLink e u v}.ncard ≤ μ)
    {c : β → Option (Fin (Δ + μ))} (hc : IsValidPartial G c)
    {e₀ : β} {x y₀ : α} (hlink : G.IsLink e₀ x y₀) (hnone : c e₀ = none) :
    ∃ c' : β → Option (Fin (Δ + μ)), IsValidPartial G c' ∧
      ∀ e, (c' e).isSome ↔ e = e₀ ∨ (c e).isSome := by
  classical
  obtain ⟨F, hF, hF0, hFmax⟩ := exists_max_isMultifan hlink hnone
  have hF0_edge : (F[0]'(List.length_pos_of_ne_nil hF.2.2.1)).1 = e₀ :=
    congrArg Prod.fst hF0
  by_cases hshared : ∃ i : Fin F.length, ∃ γ : Fin (Δ + μ),
      IsFree G c x γ ∧ IsFree G c (F[i]).2 γ
  · obtain ⟨i, γ, hxγ, hiγ⟩ := hshared
    obtain ⟨L, hL, hL0, hLlast, _⟩ := exists_isLinearFan_of_isMultifan hF i.val i.isLt
    obtain ⟨c', hc', hsupp⟩ := shiftLinearFan_and_color x γ L c hL.2.2.1 hc hL hxγ
      (by simpa [hLlast] using hiγ)
    exact ⟨c', hc', fun e ↦ by simpa [hL0, hF0_edge] using hsupp e⟩
  · push Not at hshared
    obtain ⟨i, j, hij, δ, hiδ, hjδ⟩ :=
      exists_shared_free_in_max_multifan hdeg hmult hF hF0 hFmax
        fun i γ h ↦ hshared i γ h.1 h.2
    have hx_free_pos : 0 < (freeFinset G c x).card := by
      have hge := card_freeFinset_ge_succ (hdeg x hlink.left_mem) hlink.inc_left hnone
      omega
    obtain ⟨γ, hγ_mem⟩ := Finset.card_pos.1 hx_free_pos
    have hγ : IsFree G c x γ := mem_freeFinset.1 hγ_mem
    have hne_i : x ≠ (F[i]).2 := (hF.2.1 _ (List.getElem_mem _)).ne
    have hne_j : x ≠ (F[j]).2 := (hF.2.1 _ (List.getElem_mem _)).ne
    have hne_ij : (F[i]).2 ≠ (F[j]).2 := fun h ↦
      hij (Fin.ext ((List.Nodup.getElem_inj_iff hF.1
        (i := i.val) (hi := by simp) (j := j.val) (hj := by simp)).1
        (by simpa using h)))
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

/-- Inductively extend a valid partial coloring to color all edges of `G`. -/
private lemma exists_total_partial_coloring {G : Graph α β} [G.Loopless] [Fintype E(G)] {Δ μ : ℕ}
    (hdeg : ∀ v ∈ V(G), G.incidenceCount v ≤ Δ)
    (hmult : ∀ u v : α, {e : β | G.IsLink e u v}.ncard ≤ μ) :
    ∀ n : ℕ, ∀ c : β → Option (Fin (Δ + μ)),
      IsValidPartial G c →
      (Finset.univ.filter fun e : E(G) ↦ (c e.val).isNone).card = n →
      ∃ c' : β → Option (Fin (Δ + μ)), IsValidPartial G c' ∧ ∀ e ∈ E(G), (c' e).isSome
  | 0, c, hc, hcard => by
    refine ⟨c, hc, fun e he ↦ ?_⟩
    by_contra hnot
    have hnone : (c e).isNone := by cases hce : c e <;> simp_all
    have hpos : 0 < (Finset.univ.filter fun e : E(G) ↦ (c e.val).isNone).card :=
      Finset.card_pos.2 ⟨⟨e, he⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hnone⟩⟩
    omega
  | n + 1, c, hc, hcard => by
    classical
    have hpos : 0 < (Finset.univ.filter fun e : E(G) ↦ (c e.val).isNone).card := by omega
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.1 hpos
    have he₀_none : c e₀.val = none := Option.isNone_iff_eq_none.1 (Finset.mem_filter.1 he₀).2
    obtain ⟨x, y₀, hlink⟩ := G.exists_isLink_of_mem_edgeSet e₀.property
    obtain ⟨c₁, hc₁, hsupp₁⟩ := extend_partial_coloring hdeg hmult hc hlink he₀_none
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
    exact exists_total_partial_coloring hdeg hmult n c₁ hc₁ hcard₁

end Helpers

end MultigraphVizingProof

/-! ### Main theorems -/

section MainTheorems

variable {α β : Type*}

/-- **Vizing's edge-coloring theorem for multigraphs.** Every loopless multigraph `G` with finitely
many edges whose vertices have incidence count at most `Δ` and whose parallel-edge multiplicities
are at most `μ` admits a proper edge coloring with `Δ + μ` colors. -/
theorem nonempty_edgeColoring_vizing (G : Graph α β) [G.Loopless] [Finite E(G)] {Δ μ : ℕ}
    (hdeg : ∀ x ∈ V(G), G.incidenceCount x ≤ Δ)
    (hmult : ∀ x y : α, {e : β | G.IsLink e x y}.ncard ≤ μ) :
    Nonempty (G.EdgeColoring (Fin (Δ + μ))) := by
  classical
  have _ : Fintype E(G) := Fintype.ofFinite E(G)
  obtain ⟨c, hc, htot⟩ := exists_total_partial_coloring (G := G) hdeg hmult
    (Finset.univ.filter fun _ : E(G) ↦ (none : Option (Fin (Δ + μ))).isNone).card
    (fun _ ↦ none) (isValidPartial_none G) rfl
  refine ⟨EdgeColoring.mk (fun e ↦ (c e.val).get (htot e.val e.property)) ?_⟩
  intro e f x hef hex hfx hcol
  have hce : c e.val = some ((c e.val).get (htot e.val e.property)) := (Option.some_get _).symm
  have hcf : c f.val = some ((c e.val).get (htot e.val e.property)) := by
    rw [hcol]
    exact (Option.some_get _).symm
  exact hef (Subtype.ext (hc.2 e.val f.val x _ hex hfx hce hcf))

/-- **Vizing's chromatic-index bound for multigraphs.** For every loopless multigraph `G` with
finitely many edges whose vertex incidence counts are at most `Δ` and whose edge multiplicities are
at most `μ`, the chromatic number of its line graph satisfies
`G.lineGraph.chromaticNumber ≤ Δ + μ`. -/
theorem chromaticNumber_lineGraph_le_vizing (G : Graph α β) [G.Loopless] [Finite E(G)] {Δ μ : ℕ}
    (hdeg : ∀ x ∈ V(G), G.incidenceCount x ≤ Δ)
    (hmult : ∀ x y : α, {e : β | G.IsLink e x y}.ncard ≤ μ) :
    G.lineGraph.chromaticNumber ≤ (Δ + μ : ℕ∞) := by
  have hcol : G.lineGraph.Colorable (Δ + μ) := G.nonempty_edgeColoring_vizing hdeg hmult
  simpa [Nat.cast_add] using hcol.chromaticNumber_le

/-- **Vizing's edge-coloring theorem for simple `Graph`s.** Every simple graph `G` with finitely
many edges whose vertices have incidence count at most `Δ` admits a proper edge coloring with
`Δ + 1` colors. -/
theorem nonempty_edgeColoring_vizing_simple (G : Graph α β) [G.Simple] [Finite E(G)] {Δ : ℕ}
    (hdeg : ∀ x ∈ V(G), G.incidenceCount x ≤ Δ) :
    Nonempty (G.EdgeColoring (Fin (Δ + 1))) :=
  G.nonempty_edgeColoring_vizing hdeg fun x y ↦
    (Set.ncard_le_one_iff (s := {e : β | G.IsLink e x y})
      (hs := (Set.finite_coe_iff.mp inferInstance).subset fun _ he ↦ he.edge_mem)).2
      fun he hf ↦ he.eq hf

/-- **Vizing's chromatic-index bound for simple `Graph`s.** For every simple graph `G` with
finitely many edges and vertex incidence counts at most `Δ`,
`G.lineGraph.chromaticNumber ≤ Δ + 1`. -/
theorem chromaticNumber_lineGraph_le_vizing_simple (G : Graph α β) [G.Simple] [Finite E(G)]
    {Δ : ℕ} (hdeg : ∀ x ∈ V(G), G.incidenceCount x ≤ Δ) :
    G.lineGraph.chromaticNumber ≤ (Δ + 1 : ℕ∞) := by
  have hcol : G.lineGraph.Colorable (Δ + 1) := G.nonempty_edgeColoring_vizing_simple hdeg
  simpa [Nat.cast_add] using hcol.chromaticNumber_le

end MainTheorems

/-! ### Sharpness witness: the fat triangle of multiplicity `2` -/

section SharpnessWitness

/-- The fat triangle on `Fin 3` with edge multiplicity `2`: each edge `(i, k) : Fin 3 × Fin 2`
joins the two vertices of `Fin 3` distinct from `i`. It satisfies `Δ = 4`, `μ = 2`, and
`χ' = 6 = Δ + μ`, witnessing sharpness of Vizing's multigraph bound. -/
def fatTriangle : Graph (Fin 3) (Fin 3 × Fin 2) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := x ≠ y ∧ x ≠ e.1 ∧ y ≠ e.1
  isLink_symm _ _ := ⟨fun _ _ ⟨hxy, hx, hy⟩ ↦ ⟨hxy.symm, hy, hx⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨hxy, hxi, hyi⟩
    rcases h₂ with ⟨hvw, hvi, hwi⟩
    omega
  edge_mem_iff_exists_isLink e := by
    rcases e with ⟨i, _⟩
    simp only [Set.mem_univ, true_iff]
    fin_cases i
    · exact ⟨1, 2, by decide⟩
    · exact ⟨0, 2, by decide⟩
    · exact ⟨0, 1, by decide⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Definitional expansion of the vertex set of `fatTriangle`. -/
@[simp, grind =]
theorem fatTriangle_vertexSet : V(fatTriangle) = Set.univ :=
  rfl

/-- Definitional expansion of the edge set of `fatTriangle`. -/
@[simp, grind =]
theorem fatTriangle_edgeSet : E(fatTriangle) = Set.univ :=
  rfl

/-- Definitional characterization of `fatTriangle.IsLink`. -/
@[simp, grind =]
theorem fatTriangle_isLink (e : Fin 3 × Fin 2) (x y : Fin 3) :
    fatTriangle.IsLink e x y ↔ x ≠ y ∧ x ≠ e.1 ∧ y ≠ e.1 :=
  Iff.rfl

/-- An edge `(i, k)` of `fatTriangle` is incident to `x` if and only if `x ≠ i`. -/
@[simp, grind =]
theorem fatTriangle_inc (e : Fin 3 × Fin 2) (x : Fin 3) :
    fatTriangle.Inc e x ↔ x ≠ e.1 := by
  rcases e with ⟨i, k⟩
  constructor
  · rintro ⟨y, _, hx, _⟩
    exact hx
  · intro hx
    fin_cases i <;> fin_cases x
    · exact (hx rfl).elim
    · exact ⟨2, by simp [fatTriangle]⟩
    · exact ⟨1, by simp [fatTriangle]⟩
    · exact ⟨2, by simp [fatTriangle]⟩
    · exact (hx rfl).elim
    · exact ⟨0, by simp [fatTriangle]⟩
    · exact ⟨1, by simp [fatTriangle]⟩
    · exact ⟨0, by simp [fatTriangle]⟩
    · exact (hx rfl).elim

/-- The fat triangle is loopless. -/
instance : fatTriangle.Loopless where
  not_isLoopAt _ _ h := h.1 rfl

/-- Every vertex of `fatTriangle` has incidence count `4`. -/
theorem fatTriangle_incidenceCount (x : Fin 3) : fatTriangle.incidenceCount x = 4 := by
  rw [incidenceCount_def]
  have hEq : fatTriangle.incidenceSet x =
      (↑(Finset.univ.filter fun e : Fin 3 × Fin 2 ↦ x ≠ e.1) : Set (Fin 3 × Fin 2)) := by
    ext e
    simp [mem_incidenceSet]
  rw [hEq, Set.ncard_coe_finset]
  fin_cases x <;> decide

/-- Every pair of vertices in `fatTriangle` is joined by at most `2` parallel edges. -/
theorem fatTriangle_multiplicity_le (x y : Fin 3) :
    {e : Fin 3 × Fin 2 | fatTriangle.IsLink e x y}.ncard ≤ 2 := by
  have hEq : {e : Fin 3 × Fin 2 | fatTriangle.IsLink e x y} =
      (↑(Finset.univ.filter fun e : Fin 3 × Fin 2 ↦ x ≠ y ∧ x ≠ e.1 ∧ y ≠ e.1) :
        Set (Fin 3 × Fin 2)) := by
    ext e
    simp
  rw [hEq, Set.ncard_coe_finset]
  fin_cases x <;> fin_cases y <;> decide

/-- Any two distinct edges of `fatTriangle` share a common endpoint, so its line graph is the
complete graph `⊤` on `6` vertices. -/
theorem fatTriangle_lineGraph_eq_top : fatTriangle.lineGraph = ⊤ := by
  ext ⟨e₁, _⟩ ⟨e₂, _⟩
  simp only [lineGraph_adj, SimpleGraph.top_adj, ne_eq, and_iff_left_iff_imp]
  intro _
  rcases e₁ with ⟨i₁, _⟩
  rcases e₂ with ⟨i₂, _⟩
  simp only [fatTriangle_inc]
  fin_cases i₁ <;> fin_cases i₂
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩

/-- The fat triangle has chromatic index `6 = Δ + μ`, witnessing sharpness of Vizing's multigraph
edge-coloring theorem. -/
theorem chromaticNumber_lineGraph_fatTriangle :
    fatTriangle.lineGraph.chromaticNumber = 6 := by
  rw [fatTriangle_lineGraph_eq_top, SimpleGraph.chromaticNumber_top_eq_enat_card,
    ENat.card_coe_set_eq, fatTriangle_edgeSet, Set.encard_univ]
  rw [ENat.card_eq_coe_fintype_card]
  decide

/-- The fat triangle admits no proper `5`-edge-coloring. -/
theorem not_nonempty_edgeColoring_fatTriangle_five :
    ¬ Nonempty (fatTriangle.EdgeColoring (Fin 5)) := by
  intro hc
  have hle : fatTriangle.lineGraph.chromaticNumber ≤ (5 : ℕ) :=
    SimpleGraph.Colorable.chromaticNumber_le hc
  rw [chromaticNumber_lineGraph_fatTriangle] at hle
  exact absurd hle (by decide)

/-- Non-vacuity witness: `fatTriangle` satisfies all hypotheses of
`Graph.nonempty_edgeColoring_vizing` with `Δ = 4` and `μ = 2`, yielding a proper `6`-edge-coloring.
-/
theorem nonempty_edgeColoring_fatTriangle_six :
    Nonempty (fatTriangle.EdgeColoring (Fin (4 + 2))) :=
  fatTriangle.nonempty_edgeColoring_vizing (fun x _ ↦ (fatTriangle_incidenceCount x).le)
    fatTriangle_multiplicity_le

end SharpnessWitness

end Graph
