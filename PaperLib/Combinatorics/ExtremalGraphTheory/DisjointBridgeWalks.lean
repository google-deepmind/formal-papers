module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Order.Interval.Finset.Nat

/-!
# Vertex-Disjoint Bridge Paths Across a Path Segment in 2-Connected Graphs

This module proves that in any `2`-vertex-connected simple graph `G`, given a simple path
`w 0, w 1, ..., w ℓ` and internal cut indices `0 < a ≤ b < ℓ`, one can construct two
vertex-disjoint paths `Q₁` and `Q₂` in `G` bridging from `w p` (with `p < a`) and `w a` across the
middle segment `[a, b]` to `{w b, w q}` (with `b < q ≤ ℓ`) so that no vertex of `w` outside
`{p, q} ∪ [a, b]` belongs to `Q₁` or `Q₂`.

The proof proceeds by induction on the segment width `b - a`. At each step, deleting `w a` leaves
`G` connected because `G` has no cut vertices, yielding a bridge ear `Q₁` from some `p < a` to a
rightmost landing index `q₁ > a`. If `b < q₁`, pairing `Q₁` with the path segment `w[a..b]`
completes the construction; if `q₁ ≤ b`, applying the induction hypothesis to `[q₁, b]` and
rerouting at `q₁` and `p'` produces the desired disjoint pair by maximality of `q₁`.

## Main declarations

* `SimpleGraph.IsVertexConnected.exists_disjoint_bridge_walks`: existence of two vertex-disjoint
  bridge paths across an indexed simple path segment `[a, b]` in a `2`-vertex-connected graph
  (B. Jackson, *J. Combin. Theory Ser. B* 38 (1985), 118–131).
* `SimpleGraph.IsVertexConnected.exists_disjoint_bridge_walks_of_isPath`: specialization of
  disjoint bridge-walk existence to a `SimpleGraph.Walk` satisfying `Walk.IsPath`.
* `SimpleGraph.exists_disjoint_bridge_walks_top_fin4`: concrete intended-domain witness on the
  complete graph on four vertices with strict segment `1 < 2 < 3`.

## References

* Rao Li, *The First Zagreb Index Conditions for Some Hamiltonian Properties of Graphs*,
  arXiv:2409.02593 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### Internal path-list and segment helpers -/

section PathListHelpers

variable {V : Type*} (G : SimpleGraph V)

private def IsPathList (L : List V) : Prop :=
  L ≠ [] ∧ L.IsChain (fun x y ↦ G.Adj x y) ∧ L.Nodup

private lemma isChain_adj_reverse {L : List V} (h : L.IsChain (fun x y ↦ G.Adj x y)) :
    L.reverse.IsChain (fun x y ↦ G.Adj x y) :=
  List.isChain_reverse.mpr (h.imp fun _ _ hadj ↦ hadj.symm)

private lemma isPathList_reverse {L : List V} (h : IsPathList G L) :
    IsPathList G L.reverse :=
  ⟨by simp [h.1], isChain_adj_reverse G h.2.1, List.nodup_reverse.mpr h.2.2⟩

private lemma isChain_adj_of_walk :
    ∀ {u v : V} (p : G.Walk u v), p.support.IsChain (fun x y ↦ G.Adj x y)
  | _, _, .nil => by simp
  | _, _, .cons (v := w₀) hadj q => by
    have ih := isChain_adj_of_walk q
    cases hq : q.support with
    | nil => exact absurd hq (Walk.support_ne_nil q)
    | cons w ws =>
      have hw : w = w₀ := by simpa [hq] using q.head_support
      rw [Walk.support_cons, hq]
      exact List.IsChain.cons_cons (hw ▸ hadj) (hq ▸ ih)

private lemma walk_of_isChain :
    ∀ (L : List V) (hne : L ≠ []), L.IsChain (fun x y ↦ G.Adj x y) →
      ∃ p : G.Walk (L.head hne) (L.getLast hne), p.support = L
  | [], hne, _ => absurd rfl hne
  | [u], _, _ => ⟨.nil, rfl⟩
  | u :: v :: rest, _, hchain => by
    have hadj : G.Adj u v := List.IsChain.rel hchain
    have hrest : (v :: rest).IsChain (fun x y ↦ G.Adj x y) := List.IsChain.tail hchain
    obtain ⟨q, hq⟩ := walk_of_isChain (v :: rest) (List.cons_ne_nil _ _) hrest
    let q' : G.Walk v ((u :: v :: rest).getLast (List.cons_ne_nil _ _)) := q
    refine ⟨.cons hadj q', ?_⟩
    change u :: q.support = u :: v :: rest
    rw [hq]

private lemma isPathList_append_edge {L₁ L₂ : List V} (h₁ : IsPathList G L₁)
    (h₂ : IsPathList G L₂) (hadj : G.Adj (L₁.getLast h₁.1) (L₂.head h₂.1))
    (hdisj : ∀ v, v ∈ L₁ → v ∈ L₂ → False) :
    IsPathList G (L₁ ++ L₂) := by
  refine ⟨List.append_ne_nil_of_left_ne_nil h₁.1 L₂, ?_, ?_⟩
  · rw [List.isChain_append]
    refine ⟨h₁.2.1, h₂.2.1, fun x hx y hy ↦ ?_⟩
    rw [List.getLast?_eq_some_getLast h₁.1, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_eq_some_head h₂.1, Option.mem_def, Option.some.injEq] at hy
    exact hx ▸ hy ▸ hadj
  · rw [List.nodup_append]
    refine ⟨h₁.2.2, h₂.2.2, ?_⟩
    intro x hx₁ y hx₂ hxy
    exact hdisj x hx₁ (hxy ▸ hx₂)

private lemma isPathList_glue {L₁ L₂ : List V} (h₁ : IsPathList G L₁)
    (h₂ : IsPathList G L₂) (hglue : L₁.getLast h₁.1 = L₂.head h₂.1)
    (hinter : ∀ v, v ∈ L₁ → v ∈ L₂ → v = L₂.head h₂.1) :
    IsPathList G (L₁ ++ L₂.tail) := by
  cases hL₂ : L₂ with
  | nil => exact absurd hL₂ h₂.1
  | cons z rest =>
    cases rest with
    | nil => simpa [hL₂] using h₁
    | cons z₂ rest₂ =>
      have hadj_z : G.Adj z z₂ := by
        have hc := h₂.2.1
        rw [hL₂] at hc
        exact List.IsChain.rel hc
      have hrest_chain : (z₂ :: rest₂).IsChain (fun x y ↦ G.Adj x y) := by
        have hc := h₂.2.1
        rw [hL₂] at hc
        exact List.IsChain.tail hc
      have hrest_nd : (z₂ :: rest₂).Nodup := by
        have hnd := h₂.2.2
        rw [hL₂] at hnd
        exact (List.nodup_cons.mp hnd).2
      have hz_not_mem : z ∉ (z₂ :: rest₂) := by
        have hnd := h₂.2.2
        rw [hL₂] at hnd
        exact (List.nodup_cons.mp hnd).1
      have h₂' : IsPathList G (z₂ :: rest₂) := ⟨List.cons_ne_nil _ _, hrest_chain, hrest_nd⟩
      have hhead : L₂.head h₂.1 = z := by simp [hL₂]
      simpa [hL₂] using isPathList_append_edge G h₁ h₂'
        (by rw [hglue, hhead]; exact hadj_z)
        (fun v hv₁ hv₂ ↦ hz_not_mem (by
          have hv : v = z := hhead ▸ hinter v hv₁ (by simp [hL₂, hv₂])
          exact hv ▸ hv₂))

private def segAux (w : ℕ → V) : ℕ → ℕ → List V
  | a, 0 => [w a]
  | a, d + 1 => w a :: segAux w (a + 1) d

private lemma segAux_ne_nil (w : ℕ → V) (a d : ℕ) : segAux w a d ≠ [] := by
  cases d <;> simp [segAux]

private lemma segAux_length (w : ℕ → V) : ∀ a d : ℕ, (segAux w a d).length = d + 1
  | _, 0 => rfl
  | a, d + 1 => by simp [segAux, segAux_length w (a + 1) d]

private lemma segAux_head (w : ℕ → V) (a d : ℕ) :
    (segAux w a d).head (segAux_ne_nil w a d) = w a := by
  cases d <;> rfl

private lemma segAux_getLast (w : ℕ → V) :
    ∀ a d : ℕ, (segAux w a d).getLast (segAux_ne_nil w a d) = w (a + d)
  | a, 0 => by simp [segAux]
  | a, d + 1 => by
    have ih := segAux_getLast w (a + 1) d
    simp only [segAux, List.getLast_cons (segAux_ne_nil w (a + 1) d), ih]
    congr 1
    omega

private lemma mem_segAux_iff (w : ℕ → V) :
    ∀ (a d : ℕ) (v : V), v ∈ segAux w a d ↔ ∃ i, a ≤ i ∧ i ≤ a + d ∧ w i = v
  | a, 0, v => by
    simp only [segAux, List.mem_singleton, Nat.add_zero]
    exact ⟨fun h ↦ ⟨a, le_rfl, le_rfl, h.symm⟩, fun ⟨i, h1, h2, hv⟩ ↦ by
      obtain rfl : i = a := by omega
      exact hv.symm⟩
  | a, d + 1, v => by
    simp only [segAux, List.mem_cons, mem_segAux_iff w (a + 1) d v]
    constructor
    · rintro (rfl | ⟨i, h1, h2, rfl⟩)
      · exact ⟨a, le_rfl, by omega, rfl⟩
      · exact ⟨i, by omega, by omega, rfl⟩
    · rintro ⟨i, h1, h2, rfl⟩
      by_cases hi : i = a
      · exact Or.inl (hi ▸ rfl)
      · exact Or.inr ⟨i, by omega, by omega, rfl⟩

private lemma segAux_isPathList (w : ℕ → V) :
    ∀ (a d : ℕ),
      (∀ i, a ≤ i → i < a + d → G.Adj (w i) (w (i + 1))) →
      (∀ i j, a ≤ i → i ≤ a + d → a ≤ j → j ≤ a + d → w i = w j → i = j) →
      IsPathList G (segAux w a d)
  | a, 0, _, _ => ⟨segAux_ne_nil w a 0, by simp [segAux], by simp [segAux]⟩
  | a, d + 1, hadj, hinj => by
    obtain ⟨hne', hchain', hnd'⟩ := segAux_isPathList w (a + 1) d
      (fun i h1 h2 ↦ hadj i (by omega) (by omega))
      (fun i j h1 h2 h3 h4 hij ↦ hinj i j (by omega) (by omega) (by omega) (by omega) hij)
    refine ⟨segAux_ne_nil w a (d + 1), ?_, ?_⟩
    · simp only [segAux]
      cases hsub : segAux w (a + 1) d with
      | nil => exact absurd hsub hne'
      | cons y ys =>
        have hy : y = w (a + 1) := by simpa [hsub] using segAux_head w (a + 1) d
        exact List.IsChain.cons_cons (hy ▸ hadj a le_rfl (by omega)) (hsub ▸ hchain')
    · simp only [segAux, List.nodup_cons, mem_segAux_iff]
      refine ⟨?_, hnd'⟩
      rintro ⟨i, h1, h2, hi⟩
      have := hinj i a (by omega) (by omega) le_rfl (by omega) hi
      omega

private def segFwd (w : ℕ → V) (a b : ℕ) : List V :=
  segAux w a (b - a)

private lemma segFwd_ne_nil (w : ℕ → V) (a b : ℕ) : segFwd w a b ≠ [] :=
  segAux_ne_nil w a (b - a)

private lemma segFwd_length (w : ℕ → V) {a b : ℕ} (hab : a ≤ b) :
    (segFwd w a b).length = b + 1 - a := by
  rw [segFwd, segAux_length]
  omega

private lemma segFwd_head (w : ℕ → V) (a b : ℕ) :
    (segFwd w a b).head (segFwd_ne_nil w a b) = w a :=
  segAux_head w a (b - a)

private lemma segFwd_getLast (w : ℕ → V) {a b : ℕ} (hab : a ≤ b) :
    (segFwd w a b).getLast (segFwd_ne_nil w a b) = w b := by
  simp only [segFwd, segAux_getLast]
  congr 1
  omega

private lemma mem_segFwd_iff (w : ℕ → V) {a b : ℕ} (hab : a ≤ b) (v : V) :
    v ∈ segFwd w a b ↔ ∃ i, a ≤ i ∧ i ≤ b ∧ w i = v := by
  rw [segFwd, mem_segAux_iff]
  have : a + (b - a) = b := by omega
  rw [this]

private lemma segFwd_isPathList (w : ℕ → V) {a b ℓ : ℕ} (hab : a ≤ b) (hbℓ : b ≤ ℓ)
    (hadj : ∀ i, i < ℓ → G.Adj (w i) (w (i + 1)))
    (hinj : ∀ i j, i ≤ ℓ → j ≤ ℓ → w i = w j → i = j) :
    IsPathList G (segFwd w a b) :=
  segAux_isPathList G w a (b - a)
    (fun i _ h2 ↦ hadj i (by omega))
    (fun i j _ h2 _ h4 hij ↦ hinj i j (by omega) (by omega) hij)

end PathListHelpers

/-! ### Internal ear-extraction and inductive rerouting -/

section BridgePaths

private def IsBridgeEar {V : Type*} (G : SimpleGraph V) (w : ℕ → V) (ℓ p q : ℕ)
    (Q : List V) : Prop :=
  ∃ hQ : IsPathList G Q, 2 ≤ Q.length ∧
    Q.head hQ.1 = w p ∧ Q.getLast hQ.1 = w q ∧
    ∀ v ∈ Q.tail.dropLast, ∀ k ≤ ℓ, v ≠ w k

private lemma mem_tail_dropLast_iff {α : Type*} {L : List α} {x : α} (h2 : 2 ≤ L.length) :
    x ∈ L.tail.dropLast ↔
      ∃ (k : ℕ) (hk : k + 1 < L.length), 0 < k ∧ L[k]'(Nat.lt_of_succ_lt hk) = x := by
  cases L with
  | nil => simp at h2
  | cons a rest =>
    have hlen_c : (a :: rest).length = rest.length + 1 := rfl
    simp only [List.tail_cons, List.dropLast_eq_take, List.mem_iff_getElem, List.length_take]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hj' : j < rest.length - 1 := by omega
      refine ⟨j + 1, by rw [hlen_c]; omega, by omega, ?_⟩
      simp
    · rintro ⟨k, hklen, hk0, rfl⟩
      rw [hlen_c] at hklen
      refine ⟨k - 1, by omega, ?_⟩
      cases k with
      | zero => omega
      | succ j => simp

private lemma segAux_getElem {V : Type*} (f : ℕ → V) :
    ∀ (s d m : ℕ) (hm : m < (segAux f s d).length), (segAux f s d)[m] = f (s + m)
  | _, 0, 0, _ => by simp [segAux]
  | _, 0, _ + 1, hm => by simp [segAux] at hm
  | _, _ + 1, 0, _ => by simp [segAux]
  | s, d + 1, m + 1, hm => by
    simp only [segAux, List.getElem_cons_succ]
    rw [segAux_getElem f (s + 1) d m (by simp [segAux_length] at hm ⊢; omega)]
    congr 1
    omega

private lemma trim_walk_to_ear {V : Type*} {G : SimpleGraph V}
    {w : ℕ → V} {ℓ a p₀ q_bound q_end : ℕ} (hp₀ : p₀ < a)
    (hqb_gt : a < q_bound) (hqb_le : q_bound ≤ q_end) (hqe_le : q_end ≤ ℓ)
    (hinj : ∀ i j, i ≤ ℓ → j ≤ ℓ → w i = w j → i = j)
    (W : G.Walk (w p₀) (w q_end))
    (havoid : ∀ m, a ≤ m → m < q_bound → w m ∉ W.support) :
    ∃ p < a, ∃ q, q_bound ≤ q ∧ q ≤ ℓ ∧ ∃ Q, IsBridgeEar G w ℓ p q Q := by
  classical
  let qp := W.toPath
  let L0 := qp.val.support
  have hL0_path : IsPathList G L0 :=
    ⟨Walk.support_ne_nil _, isChain_adj_of_walk G qp.val, qp.property.support_nodup⟩
  have havoid_L0 : ∀ m, a ≤ m → m < q_bound → w m ∉ L0 := fun m hm1 hm2 hmL ↦
    havoid m hm1 hm2 (Walk.support_toPath_subset_support W hmL)
  have hL0_head : L0.head hL0_path.1 = w p₀ := qp.val.head_support
  have hL0_last : L0.getLast hL0_path.1 = w q_end := qp.val.getLast_support
  let rightSet : Finset V := (Icc (a + 1) ℓ).image w
  let leftSet : Finset V := (range a).image w
  have hpos : 0 < L0.length := List.length_pos_iff.mpr hL0_path.1
  have hlast_in_R : L0[L0.length - 1]'(by omega) ∈ rightSet := by
    have hlast_eq : L0[L0.length - 1]'(by omega) = w q_end := by
      rw [← List.getLast_eq_getElem hL0_path.1, hL0_last]
    rw [hlast_eq]
    exact mem_image.mpr ⟨q_end, mem_Icc.mpr ⟨by omega, hqe_le⟩, rfl⟩
  let Ridx := (range L0.length).filter fun idx ↦
    if h : idx < L0.length then L0[idx] ∈ rightSet else False
  have hRne : Ridx.Nonempty := ⟨L0.length - 1, by
    simp [Ridx, Nat.sub_lt hpos Nat.one_pos, hlast_in_R]⟩
  let r₀ := Ridx.min' hRne
  have hr₀_mem : r₀ ∈ Ridx := min'_mem Ridx hRne
  simp only [Ridx, mem_filter, mem_range] at hr₀_mem
  obtain ⟨hr₀_lt, hr₀_in⟩ := hr₀_mem
  simp only [hr₀_lt, ↓reduceDIte] at hr₀_in
  obtain ⟨q, hq_icc, hwq_eq⟩ := mem_image.mp hr₀_in
  rw [mem_Icc] at hq_icc
  have hq_ge : q_bound ≤ q := by
    by_contra hlt
    exact havoid_L0 q (by omega) (by omega) (hwq_eq ▸ List.getElem_mem hr₀_lt)
  have h0eq : L0[0]'(hpos) = w p₀ := by
    rw [← List.head_eq_getElem_zero hL0_path.1, hL0_head]
  have hr₀_pos : 0 < r₀ := by
    by_contra h0
    have hr0 : r₀ = 0 := by omega
    have hqp : w q = w p₀ := by rw [hwq_eq, ← h0eq]; simp [hr0]
    have := hinj q p₀ hq_icc.2 (by omega) hqp
    omega
  let Lidx := (range r₀).filter fun idx ↦
    if h : idx < L0.length then L0[idx] ∈ leftSet else False
  have hw0_in : w p₀ ∈ leftSet := mem_image.mpr ⟨p₀, mem_range.mpr hp₀, rfl⟩
  have hLne : Lidx.Nonempty := ⟨0, by
    simp only [Lidx, mem_filter, mem_range, hr₀_pos, hpos, ↓reduceDIte, h0eq, hw0_in, and_self]⟩
  let l₀ := Lidx.max' hLne
  have hl₀_mem : l₀ ∈ Lidx := max'_mem Lidx hLne
  simp only [Lidx, mem_filter, mem_range] at hl₀_mem
  obtain ⟨hl₀_lt, hl₀_in⟩ := hl₀_mem
  have hl₀_lt_len : l₀ < L0.length := by omega
  simp only [hl₀_lt_len, ↓reduceDIte] at hl₀_in
  obtain ⟨p, hp_lt, hwp_eq⟩ := mem_image.mp hl₀_in
  rw [mem_range] at hp_lt
  let Q := segFwd (fun i ↦ if h : i < L0.length then L0[i] else w 0) l₀ r₀
  have hQ_path : IsPathList G Q := by
    apply segFwd_isPathList G _ (by omega : l₀ ≤ r₀) (by omega : r₀ ≤ L0.length - 1)
    · intro i hi
      have hi1 : i + 1 < L0.length := by omega
      have hi0 : i < L0.length := by omega
      simp only [hi0, hi1, ↓reduceDIte]
      exact List.IsChain.getElem hL0_path.2.1 i hi1
    · intro i j hi hj hij
      have hi0 : i < L0.length := by omega
      have hj0 : j < L0.length := by omega
      simp only [hi0, hj0, ↓reduceDIte] at hij
      have hget : L0.get ⟨i, hi0⟩ = L0.get ⟨j, hj0⟩ := hij
      exact Fin.mk.inj ((List.nodup_iff_injective_get.mp hL0_path.2.2) hget)
  have hQ_len : Q.length = r₀ + 1 - l₀ := segFwd_length _ (by omega)
  refine ⟨p, hp_lt, q, hq_ge, hq_icc.2, Q, ⟨hQ_path, by omega, ?_, ?_, ?_⟩⟩
  · have hh := segFwd_head (fun i ↦ if h : i < L0.length then L0[i] else w 0) l₀ r₀
    simp only [Q, hl₀_lt_len, ↓reduceDIte] at hh ⊢
    exact hh.trans hwp_eq.symm
  · have hl :=
      segFwd_getLast (fun i ↦ if h : i < L0.length then L0[i] else w 0) (by omega : l₀ ≤ r₀)
    simp only [Q, hr₀_lt, ↓reduceDIte] at hl ⊢
    exact hl.trans hwq_eq.symm
  · intro v hv k hk hv_eq
    rw [mem_tail_dropLast_iff (by omega)] at hv
    obtain ⟨idx, hidx1, hidx0, rfl⟩ := hv
    have hQ_elem : Q[idx]'(by omega) = L0[l₀ + idx]'(by omega) := by
      simp only [Q, segFwd, segAux_getElem]
      have hlt : l₀ + idx < L0.length := by omega
      simp [hlt]
    rw [hQ_elem] at hv_eq
    rcases lt_trichotomy k a with hka | heq | hka
    · have hmemL : l₀ + idx ∈ Lidx := by
        simp only [Lidx, mem_filter, mem_range]
        refine ⟨by omega, ?_⟩
        have hlt : l₀ + idx < L0.length := by omega
        simp only [hlt, ↓reduceDIte, leftSet, mem_image, mem_range]
        exact ⟨k, hka, hv_eq.symm⟩
      have := le_max' Lidx (l₀ + idx) hmemL
      omega
    · exact havoid_L0 a le_rfl hqb_gt ((heq ▸ hv_eq) ▸ List.getElem_mem _)
    · have hmemR : l₀ + idx ∈ Ridx := by
        simp only [Ridx, mem_filter, mem_range]
        refine ⟨by omega, ?_⟩
        have hlt : l₀ + idx < L0.length := by omega
        simp only [hlt, ↓reduceDIte, rightSet, mem_image, mem_Icc]
        exact ⟨k, ⟨by omega, hk⟩, hv_eq.symm⟩
      have := min'_le Ridx (l₀ + idx) hmemR
      omega

private lemma exists_bridge_ear {V : Type*} {G : SimpleGraph V} (hconn : G.IsVertexConnected 2)
    {w : ℕ → V} {ℓ a : ℕ} (ha0 : 0 < a) (haℓ : a < ℓ)
    (hinj : ∀ i j, i ≤ ℓ → j ≤ ℓ → w i = w j → i = j) :
    ∃ p < a, ∃ q, a < q ∧ q ≤ ℓ ∧ ∃ Q, IsBridgeEar G w ℓ p q Q := by
  obtain ⟨_, hGconn, hcut⟩ := isVertexConnected_two_iff.mp hconn
  have hw0a : w 0 ≠ w a := fun h ↦ by have := hinj 0 a (by omega) (by omega) h; omega
  have hwℓa : w ℓ ≠ w a := fun h ↦ by have := hinj ℓ a le_rfl (by omega) h; omega
  obtain ⟨W, hW⟩ :=
    (hGconn.preconnected (w 0) (w ℓ)).exists_walk_notMem_support_of_not_isCutVertex
      (hcut (w a)) hw0a hwℓa
  obtain ⟨p, hp, q, hq1, hq2, Q, hQ⟩ :=
    trim_walk_to_ear ha0 (Nat.lt_add_one a) haℓ le_rfl hinj W
      (fun m hm1 hm2 ↦ by
        have hma : m = a := by omega
        exact hma ▸ hW)
  exact ⟨p, hp, q, by omega, hq2, Q, hQ⟩

private lemma bridgeEar_mem_of_eq {V : Type*} {G : SimpleGraph V} {w : ℕ → V} {ℓ p q : ℕ}
    {Q : List V} (hQ : IsBridgeEar G w ℓ p q Q) {k : ℕ} (hk : k ≤ ℓ) (hmem : w k ∈ Q) :
    w k = w p ∨ w k = w q := by
  obtain ⟨hpQ, h2, hhead, hlast, hint⟩ := hQ
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
  by_cases h0 : idx = 0
  · left
    subst h0
    rw [← hget, ← List.head_eq_getElem_zero hpQ.1, hhead]
  · by_cases h1 : idx + 1 = Q.length
    · right
      have hidx_eq : idx = Q.length - 1 := by omega
      have hlast_eq : Q[Q.length - 1]'(by omega) = w q := by
        rw [← List.getLast_eq_getElem hpQ.1, hlast]
      rw [← hget]
      simpa [hidx_eq] using hlast_eq
    · exfalso
      have htd : w k ∈ Q.tail.dropLast := by
        rw [mem_tail_dropLast_iff h2]
        exact ⟨idx, by omega, by omega, hget⟩
      exact hint (w k) htd k hk rfl

private lemma walk_from_mem_to_getLast {V : Type*} {G : SimpleGraph V} {L : List V}
    (hL : IsPathList G L) {v : V} (hv : v ∈ L) :
    ∃ W : G.Walk v (L.getLast hL.1),
      ∀ x ∈ W.support, x ∈ L ∧ (v ≠ L.head hL.1 → x ≠ L.head hL.1) := by
  induction L with
  | nil => exact absurd rfl hL.1
  | cons u rest ih =>
    by_cases hvu : v = u
    · subst hvu
      obtain ⟨W, hW⟩ := walk_of_isChain G (v :: rest) (List.cons_ne_nil _ _) hL.2.1
      refine ⟨W, fun x hx ↦ ⟨hW ▸ hx, fun hne ↦ absurd rfl hne⟩⟩
    · have hv_rest : v ∈ rest := (List.mem_cons.mp hv).resolve_left hvu
      have hne_r : rest ≠ [] := List.ne_nil_of_mem hv_rest
      have hu_not : u ∉ rest := (List.nodup_cons.mp hL.2.2).1
      have hL_r : IsPathList G rest :=
        ⟨hne_r, List.IsChain.tail hL.2.1, (List.nodup_cons.mp hL.2.2).2⟩
      obtain ⟨W', hW'⟩ := ih hL_r hv_rest
      let W'' : G.Walk v ((u :: rest).getLast hL.1) :=
        W'.copy rfl (List.getLast_cons hne_r).symm
      refine ⟨W'', fun x hx ↦ ?_⟩
      rw [Walk.support_copy] at hx
      have hx_r : x ∈ rest := (hW' x hx).1
      refine ⟨List.mem_cons_of_mem u hx_r, fun _ hxu ↦ ?_⟩
      change x = u at hxu
      exact hu_not (hxu ▸ hx_r)

private lemma walk_from_head_to_mem {V : Type*} {G : SimpleGraph V} {L : List V}
    (hL : IsPathList G L) {v : V} (hv : v ∈ L) (hv_ne_last : v ≠ L.getLast hL.1) :
    ∃ W : G.Walk (L.head hL.1) v, ∀ x ∈ W.support, x ∈ L ∧ x ≠ L.getLast hL.1 := by
  have hrev := isPathList_reverse G hL
  have hv_rev : v ∈ L.reverse := List.mem_reverse.mpr hv
  obtain ⟨W, hW⟩ := walk_from_mem_to_getLast hrev hv_rev
  let W' : G.Walk (L.head hL.1) v :=
    W.reverse.copy (by simp [List.getLast_reverse]) rfl
  refine ⟨W', fun x hx ↦ ?_⟩
  rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hx
  obtain ⟨hx_in, hx_ne⟩ := hW x hx
  rw [List.mem_reverse] at hx_in
  rw [List.head_reverse] at hx_ne
  exact ⟨hx_in, hx_ne hv_ne_last⟩

private lemma bridge_ear_int_not_mem {V : Type*} {G : SimpleGraph V}
    {w : ℕ → V} {ℓ a p q₁ e_end : ℕ}
    (hp : p < a) (hq₁_gt : a < q₁) (hq₁_le : q₁ ≤ ℓ)
    (he_gt : q₁ < e_end) (he_le : e_end ≤ ℓ)
    (hinj : ∀ i j, i ≤ ℓ → j ≤ ℓ → w i = w j → i = j)
    {Q₁ L : List V} (hQ₁ : IsBridgeEar G w ℓ p q₁ Q₁)
    (hL : IsPathList G L) (hL_last : L.getLast hL.1 = w e_end)
    (hq₁_max : ∀ p' < a, ∀ q', a < q' → q' ≤ ℓ →
      (∃ Q', IsBridgeEar G w ℓ p' q' Q') → q' ≤ q₁)
    {v : V} (hv_int : v ∈ Q₁.tail.dropLast) (hvL : v ∈ L)
    (hL_range : ∀ m, a ≤ m → m ≤ q₁ → w m ∈ L → w m = L.head hL.1) :
    False := by
  have ⟨hQ₁p, hQ₁2, hQ₁h, hQ₁l, hQ₁_int⟩ := hQ₁
  have hv_ne_last : v ≠ Q₁.getLast hQ₁p.1 := by
    rw [hQ₁l]; exact hQ₁_int v hv_int q₁ hq₁_le
  have hv_in_Q₁ : v ∈ Q₁ := by
    rw [mem_tail_dropLast_iff hQ₁2] at hv_int
    obtain ⟨idx, _, _, rfl⟩ := hv_int
    exact List.getElem_mem _
  obtain ⟨WL, hWL⟩ := walk_from_head_to_mem hQ₁p hv_in_Q₁ hv_ne_last
  obtain ⟨WR, hWR⟩ := walk_from_mem_to_getLast hL hvL
  let Wfull : G.Walk (w p) (w e_end) := (WL.copy hQ₁h rfl).append (WR.copy rfl hL_last)
  have havoid : ∀ m, a ≤ m → m < q₁ + 1 → w m ∉ Wfull.support := by
    intro m hm1 hm2 hmW
    have hm_or := List.mem_append.mp (Walk.support_append _ _ ▸ hmW)
    rcases hm_or with hmL | hmR
    · rw [Walk.support_copy] at hmL
      obtain ⟨hmQ₁, hm_ne_q₁⟩ := hWL (w m) hmL
      rcases bridgeEar_mem_of_eq hQ₁ (by omega) hmQ₁ with h1 | h2
      · have := hinj m p (by omega) (by omega) h1; omega
      · exact hm_ne_q₁ (hQ₁l.symm ▸ h2)
    · have hmR' : w m ∈ (WR.copy rfl hL_last).support := List.mem_of_mem_tail hmR
      rw [Walk.support_copy] at hmR'
      obtain ⟨hmL', hm_ne_hd⟩ := hWR (w m) hmR'
      have hhd_eq : w m = L.head hL.1 := hL_range m hm1 (by omega) hmL'
      exact hm_ne_hd (fun hveq ↦
        hQ₁_int v hv_int m (by omega) (hveq.trans hhd_eq.symm)) hhd_eq
  obtain ⟨ps, hps, qs, hqs1, hqs2, Qs, hQs⟩ :=
    trim_walk_to_ear hp (by omega : a < q₁ + 1) (by omega : q₁ + 1 ≤ e_end) he_le hinj Wfull havoid
  have := hq₁_max ps hps qs (by omega) hqs2 ⟨Qs, hQs⟩
  omega

private lemma single_ear_bridge_pair {V : Type*} {G : SimpleGraph V}
    {w : ℕ → V} {ℓ a b p q : ℕ}
    (hadj : ∀ i, i < ℓ → G.Adj (w i) (w (i + 1)))
    (hinj : ∀ i j, i ≤ ℓ → j ≤ ℓ → w i = w j → i = j)
    (hab : a ≤ b) (hbℓ : b < ℓ) (hp : p < a) (hq_gt : b < q) (hq_le : q ≤ ℓ)
    {Q : List V} (hQ : IsBridgeEar G w ℓ p q Q) :
    ∃ p' < a, ∃ q', b < q' ∧ q' ≤ ℓ ∧ ∃ e₁ e₂ : ℕ,
      ((e₁ = b ∧ e₂ = q') ∨ (e₁ = q' ∧ e₂ = b)) ∧
      ∃ M₁ M₂ : List V,
        ∃ (hM₁ : IsPathList G M₁) (hM₂ : IsPathList G M₂),
          2 ≤ M₁.length ∧ (a < b → 2 ≤ M₂.length) ∧
          M₁.head hM₁.1 = w p' ∧ M₁.getLast hM₁.1 = w e₁ ∧
          M₂.head hM₂.1 = w a ∧ M₂.getLast hM₂.1 = w e₂ ∧
          (∀ v, v ∈ M₁ → v ∈ M₂ → False) ∧
          (∀ v k, k ≤ ℓ → (v ∈ M₁ ∨ v ∈ M₂) → w k = v →
            k = p' ∨ k = q' ∨ (a ≤ k ∧ k ≤ b)) := by
  have ⟨hQp, hQ2, hQh, hQl, _⟩ := hQ
  let M₂ := segFwd w a b
  have hM₂ : IsPathList G M₂ := segFwd_isPathList G w hab (by omega) hadj hinj
  refine ⟨p, hp, q, hq_gt, hq_le, q, b, Or.inr ⟨rfl, rfl⟩, Q, M₂, hQp, hM₂,
    hQ2, fun _ ↦ by rw [segFwd_length w hab]; omega, hQh, hQl,
    segFwd_head w a b, segFwd_getLast w hab, ?_, ?_⟩
  · intro v hvQ hvM₂
    rw [mem_segFwd_iff w hab] at hvM₂
    obtain ⟨i, hi1, hi2, rfl⟩ := hvM₂
    rcases bridgeEar_mem_of_eq hQ (by omega) hvQ with h1 | h2
    · have := hinj i p (by omega) (by omega) h1; omega
    · have := hinj i q (by omega) hq_le h2; omega
  · intro v k hk hv hwk
    subst hwk
    rcases hv with hvQ | hvM₂
    · rcases bridgeEar_mem_of_eq hQ hk hvQ with h1 | h2
      · exact Or.inl (hinj k p hk (by omega) h1)
      · exact Or.inr (Or.inl (hinj k q hk hq_le h2))
    · rw [mem_segFwd_iff w hab] at hvM₂
      obtain ⟨i, hi1, hi2, hiw⟩ := hvM₂
      have := hinj i k (by omega) hk hiw
      exact Or.inr (Or.inr ⟨by omega, by omega⟩)

private lemma exists_disjoint_bridge_paths {V : Type*} {G : SimpleGraph V}
    (hconn : G.IsVertexConnected 2) {w : ℕ → V} {ℓ : ℕ}
    (hadj : ∀ i, i < ℓ → G.Adj (w i) (w (i + 1)))
    (hinj : ∀ i j, i ≤ ℓ → j ≤ ℓ → w i = w j → i = j) :
    ∀ (d a b : ℕ), b - a ≤ d → 0 < a → a ≤ b → b < ℓ →
      ∃ p < a, ∃ q, b < q ∧ q ≤ ℓ ∧ ∃ e₁ e₂ : ℕ,
        ((e₁ = b ∧ e₂ = q) ∨ (e₁ = q ∧ e₂ = b)) ∧
        ∃ M₁ M₂ : List V,
          ∃ (hM₁ : IsPathList G M₁) (hM₂ : IsPathList G M₂),
            2 ≤ M₁.length ∧ (a < b → 2 ≤ M₂.length) ∧
            M₁.head hM₁.1 = w p ∧ M₁.getLast hM₁.1 = w e₁ ∧
            M₂.head hM₂.1 = w a ∧ M₂.getLast hM₂.1 = w e₂ ∧
            (∀ v, v ∈ M₁ → v ∈ M₂ → False) ∧
            (∀ v k, k ≤ ℓ → (v ∈ M₁ ∨ v ∈ M₂) → w k = v →
              k = p ∨ k = q ∨ (a ≤ k ∧ k ≤ b)) := by
  classical
  intro d
  induction d with
  | zero =>
    intro a b hba ha0 hab hbℓ
    have hab_eq : b = a := by omega
    obtain ⟨p, hp, q, hq1, hq2, Q, hQ⟩ := exists_bridge_ear hconn ha0 (hab_eq ▸ hbℓ) hinj
    exact single_ear_bridge_pair hadj hinj hab hbℓ hp (by omega) hq2 hQ
  | succ d ih =>
    intro a b hba ha0 hab hbℓ
    let Qset := (Icc (a + 1) ℓ).filter fun q' ↦ ∃ p' < a, ∃ Q', IsBridgeEar G w ℓ p' q' Q'
    have hQset_ne : Qset.Nonempty := by
      obtain ⟨p₀, hp₀, q₀, hq₀1, hq₀2, Q₀, hQ₀⟩ := exists_bridge_ear hconn ha0 (by omega) hinj
      exact ⟨q₀, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hq₀2⟩, p₀, hp₀, Q₀, hQ₀⟩⟩
    let q₁ := Qset.max' hQset_ne
    have hq₁_mem : q₁ ∈ Qset := max'_mem Qset hQset_ne
    simp only [Qset, mem_filter, mem_Icc] at hq₁_mem
    obtain ⟨⟨hq₁_gt, hq₁_le⟩, p, hp, Q₁, hQ₁⟩ := hq₁_mem
    have hq₁_max : ∀ p' < a, ∀ q', a < q' → q' ≤ ℓ →
        (∃ Q', IsBridgeEar G w ℓ p' q' Q') → q' ≤ q₁ := fun p' hp' q' h1 h2 hex ↦
      le_max' Qset q' (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, h2⟩, p', hp', hex⟩)
    by_cases hqb : b < q₁
    · exact single_ear_bridge_pair hadj hinj hab hbℓ hp hqb hq₁_le hQ₁
    · have hq₁_le_b : q₁ ≤ b := by omega
      obtain ⟨p', hp', q, hq_gt, hq_le, e₁, e₂, he_pair, M'₁, M'₂, hM'₁, hM'₂,
        hM'₁_len, _, hM'₁_h, hM'₁_l, hM'₂_h, hM'₂_l, hdisj', hhit'⟩ :=
        ih q₁ b (by omega) (by omega) hq₁_le_b hbℓ
      have hwq₁_in_M'₂ : w q₁ ∈ M'₂ := hM'₂_h ▸ List.head_mem hM'₂.1
      have hwq₁_not_M'₁ : w q₁ ∉ M'₁ := fun hm ↦ hdisj' (w q₁) hm hwq₁_in_M'₂
      have he₁_gt : q₁ < e₁ := by
        rcases he_pair with ⟨he1, _⟩ | ⟨he1, _⟩
        · by_contra hle
          have hqb_eq : e₁ = q₁ := by omega
          exact hwq₁_not_M'₁ (hqb_eq ▸ hM'₁_l ▸ List.getLast_mem hM'₁.1)
        · omega
      have he₁_le : e₁ ≤ ℓ := by rcases he_pair with ⟨he1, _⟩ | ⟨he1, _⟩ <;> omega
      have he₂_le : e₂ ≤ ℓ := by rcases he_pair with ⟨_, he2⟩ | ⟨_, he2⟩ <;> omega
      have hp'_ge_a : a ≤ p' := by
        by_contra hlt_a
        push Not at hlt_a
        obtain ⟨W₁, hW₁⟩ := walk_of_isChain G M'₁ hM'₁.1 hM'₁.2.1
        let W₁' : G.Walk (w p') (w e₁) := W₁.copy hM'₁_h hM'₁_l
        have havoid : ∀ m, a ≤ m → m < q₁ + 1 → w m ∉ W₁'.support := by
          intro m hm1 hm2 hmW
          rw [Walk.support_copy, hW₁] at hmW
          rcases hhit' (w m) m (by omega) (Or.inl hmW) rfl with h1 | h2 | ⟨h1, _⟩
          · omega
          · omega
          · have hmq₁ : m = q₁ := by omega
            exact hwq₁_not_M'₁ (hmq₁ ▸ hmW)
        obtain ⟨ps, hps, qs, hqs1, hqs2, Qs, hQs⟩ :=
          trim_walk_to_ear hlt_a (by omega : a < q₁ + 1) (by omega : q₁ + 1 ≤ e₁) he₁_le
            hinj W₁' havoid
        have := hq₁_max ps hps qs (by omega) hqs2 ⟨Qs, hQs⟩
        omega
      have ⟨hQ₁p, hQ₁2, hQ₁h, hQ₁l, hQ₁_int⟩ := hQ₁
      have hQ₁_int_disj : ∀ v ∈ Q₁.tail.dropLast, v ∉ M'₁ ∧ v ∉ M'₂ := by
        intro v hv_int
        refine ⟨fun hvM'₁ ↦ bridge_ear_int_not_mem hp (by omega) hq₁_le he₁_gt he₁_le hinj
          hQ₁ hM'₁ hM'₁_l hq₁_max hv_int hvM'₁ (fun m _ hmq hmL ↦ by
            rcases hhit' (w m) m (by omega) (Or.inl hmL) rfl with heq | h2 | ⟨h1, _⟩
            · exact heq ▸ hM'₁_h.symm
            · omega
            · exfalso
              have hmq₁ : m = q₁ := by omega
              exact hwq₁_not_M'₁ (hmq₁ ▸ hmL)),
          fun hvM'₂ ↦ ?_⟩
        have hv_ne_head2 : v ≠ M'₂.head hM'₂.1 := by
          rw [hM'₂_h]; exact hQ₁_int v hv_int q₁ hq₁_le
        have hq₁_lt_b : q₁ < b := by
          by_contra hnb
          have hqb_eq : q₁ = b := by omega
          have he₂_eq : e₂ = b := by rcases he_pair with ⟨_, he2⟩ | ⟨_, he2⟩ <;> omega
          cases hL2 : M'₂ with
          | nil => exact absurd hL2 hM'₂.1
          | cons x xs =>
            cases xs with
            | nil =>
              simp only [hL2, List.mem_singleton, List.head_cons] at hvM'₂ hv_ne_head2
              exact hv_ne_head2 hvM'₂
            | cons y ys =>
              have hx_eq : x = w b := by simpa [hL2, hqb_eq] using hM'₂_h
              have hlast_eq : (x :: y :: ys).getLast (List.cons_ne_nil _ _) = w b := by
                simpa [hL2, he₂_eq] using hM'₂_l
              have hnd2 := hM'₂.2.2
              rw [hL2, List.nodup_cons] at hnd2
              exact hnd2.1 (hx_eq.symm ▸ hlast_eq ▸ List.getLast_mem (List.cons_ne_nil y ys))
        have he₂_gt : q₁ < e₂ := by rcases he_pair with ⟨_, he2⟩ | ⟨_, he2⟩ <;> omega
        exact bridge_ear_int_not_mem hp (by omega) hq₁_le he₂_gt he₂_le hinj
          hQ₁ hM'₂ hM'₂_l hq₁_max hv_int hvM'₂ (fun m _ hmq hmL ↦ by
            have hwp'_not : w p' ∉ M'₂ := fun hm ↦
              hdisj' (w p') (hM'₁_h ▸ List.head_mem hM'₁.1) hm
            rcases hhit' (w m) m (by omega) (Or.inr hmL) rfl with heq | h2 | ⟨h1, _⟩
            · exact absurd (heq ▸ hmL) hwp'_not
            · omega
            · have hmq₁ : m = q₁ := by omega
              exact hmq₁ ▸ hM'₂_h.symm)
      have hQ₁_M'₂_inter : ∀ v, v ∈ Q₁ → v ∈ M'₂ → v = M'₂.head hM'₂.1 := by
        intro v hvQ hvM'₂
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hvQ
        by_cases h0 : idx = 0
        · exfalso; subst h0
          have hvp : v = w p := by rw [← hget, ← List.head_eq_getElem_zero hQ₁p.1, hQ₁h]
          rcases hhit' (w p) p (by omega) (Or.inr (hvp ▸ hvM'₂)) rfl with h1 | h2 | ⟨h3, _⟩ <;>
            omega
        · by_cases h1 : idx + 1 = Q₁.length
          · have hidx_eq : idx = Q₁.length - 1 := by omega
            have hvq₁ : v = w q₁ := by
              rw [← hget]; simpa [hidx_eq, ← List.getLast_eq_getElem hQ₁p.1] using hQ₁l
            exact hvq₁.trans hM'₂_h.symm
          · exfalso
            have htd := (mem_tail_dropLast_iff hQ₁2).mpr ⟨idx, by omega, by omega, hget⟩
            exact (hQ₁_int_disj v htd).2 hvM'₂
      let S_ap := segFwd w a p'
      have hS_ap : IsPathList G S_ap := segFwd_isPathList G w hp'_ge_a (by omega) hadj hinj
      have hS_M'₁_inter : ∀ v, v ∈ S_ap → v ∈ M'₁ → v = M'₁.head hM'₁.1 := by
        intro v hvS hvM'₁
        obtain ⟨k, hk1, hk2, rfl⟩ := (mem_segFwd_iff w hp'_ge_a v).mp hvS
        rcases hhit' (w k) k (by omega) (Or.inl hvM'₁) rfl with heq | heq | ⟨h3, _⟩
        · exact heq ▸ hM'₁_h.symm
        · omega
        · omega
      let M₁ := Q₁ ++ M'₂.tail
      let M₂ := S_ap ++ M'₁.tail
      have hM₁ : IsPathList G M₁ :=
        isPathList_glue G hQ₁p hM'₂ (hQ₁l.trans hM'₂_h.symm) hQ₁_M'₂_inter
      have hM₂ : IsPathList G M₂ :=
        isPathList_glue G hS_ap hM'₁ ((segFwd_getLast w hp'_ge_a).trans hM'₁_h.symm) hS_M'₁_inter
      have hM₁_len : 2 ≤ M₁.length := by simp only [M₁, List.length_append]; omega
      have hM₂_len : 2 ≤ M₂.length := by
        have hSl : S_ap.length = p' + 1 - a := segFwd_length w hp'_ge_a
        simp only [M₂, List.length_append, List.length_tail, hSl]; omega
      have hM₁_head : M₁.head hM₁.1 = w p := by
        cases hL : Q₁ with
        | nil => exact absurd hL hQ₁p.1
        | cons x xs => simpa [M₁, hL] using hQ₁h
      have hM₁_last : M₁.getLast hM₁.1 = w e₂ := by
        cases hL2 : M'₂ with
        | nil => exact absurd hL2 hM'₂.1
        | cons x xs =>
          cases xs with
          | nil =>
            have hx : x = w q₁ := by simpa [hL2] using hM'₂_h
            have hl : x = w e₂ := by simpa [hL2] using hM'₂_l
            simpa [M₁, hL2] using hQ₁l.trans (hx.symm.trans hl)
          | cons y ys =>
            simp only [M₁, hL2, List.tail_cons]
            rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil y ys)]
            simpa [hL2] using hM'₂_l
      have hM₂_head : M₂.head hM₂.1 = w a := by
        have hSh : S_ap.head hS_ap.1 = w a := segFwd_head w a p'
        cases hL : S_ap with
        | nil => exact absurd hL hS_ap.1
        | cons x xs => simpa [M₂, hL] using hSh
      have hM₂_last : M₂.getLast hM₂.1 = w e₁ := by
        cases hL1 : M'₁ with
        | nil => exact absurd hL1 hM'₁.1
        | cons x xs =>
          cases xs with
          | nil => simp [hL1] at hM'₁_len
          | cons y ys =>
            simp only [M₂, hL1, List.tail_cons]
            rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil y ys)]
            simpa [hL1] using hM'₁_l
      have he_swap : (e₂ = b ∧ e₁ = q) ∨ (e₂ = q ∧ e₁ = b) :=
        he_pair.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)
      refine ⟨p, hp, q, hq_gt, hq_le, e₂, e₁, he_swap, M₁, M₂, hM₁, hM₂,
        hM₁_len, fun _ ↦ hM₂_len, hM₁_head, hM₁_last, hM₂_head, hM₂_last, ?_, ?_⟩
      · intro v hv1 hv2
        have hv1' := (List.mem_append.mp hv1).imp id List.mem_of_mem_tail
        have hv2' := (List.mem_append.mp hv2).imp id List.mem_of_mem_tail
        rcases hv1' with hvQ | hvM'₂
        · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hvQ
          by_cases h0 : idx = 0
          · subst h0
            have hvp : v = w p := by rw [← hget, ← List.head_eq_getElem_zero hQ₁p.1, hQ₁h]
            rcases hv2' with hvS | hvM'₁
            · obtain ⟨k, _, _, hkw⟩ := (mem_segFwd_iff w hp'_ge_a (w p)).mp (hvp ▸ hvS)
              have := hinj k p (by omega) (by omega) hkw; omega
            · rcases hhit' (w p) p (by omega) (Or.inl (hvp ▸ hvM'₁)) rfl with
                h1 | h2 | ⟨h3, _⟩ <;> omega
          · by_cases h1 : idx + 1 = Q₁.length
            · have hidx_eq : idx = Q₁.length - 1 := by omega
              have hvq₁ : v = w q₁ := by
                rw [← hget]; simpa [hidx_eq, ← List.getLast_eq_getElem hQ₁p.1] using hQ₁l
              rcases hv2' with hvS | hvM'₁
              · obtain ⟨k, _, _, hkw⟩ := (mem_segFwd_iff w hp'_ge_a (w q₁)).mp (hvq₁ ▸ hvS)
                have := hinj k q₁ (by omega) hq₁_le hkw; omega
              · exact hwq₁_not_M'₁ (hvq₁ ▸ hvM'₁)
            · have htd := (mem_tail_dropLast_iff hQ₁2).mpr ⟨idx, by omega, by omega, hget⟩
              rcases hv2' with hvS | hvM'₁
              · obtain ⟨k, _, _, hkw⟩ := (mem_segFwd_iff w hp'_ge_a v).mp hvS
                exact hQ₁_int v htd k (by omega) hkw.symm
              · exact (hQ₁_int_disj v htd).1 hvM'₁
        · rcases hv2' with hvS | hvM'₁
          · obtain ⟨k, hk1, hk2, rfl⟩ := (mem_segFwd_iff w hp'_ge_a v).mp hvS
            rcases hhit' (w k) k (by omega) (Or.inr hvM'₂) rfl with heq | h2 | ⟨h3, _⟩
            · exact hdisj' (w k) (heq ▸ hM'₁_h ▸ List.head_mem hM'₁.1) hvM'₂
            · omega
            · omega
          · exact hdisj' v hvM'₁ hvM'₂
      · intro v k hk hv hwk
        subst hwk
        rcases hv with hv1 | hv2
        · rcases (List.mem_append.mp hv1).imp id List.mem_of_mem_tail with hvQ | hvM'₂
          · rcases bridgeEar_mem_of_eq hQ₁ hk hvQ with h1 | h2
            · exact Or.inl (hinj k p hk (by omega) h1)
            · have := hinj k q₁ hk hq₁_le h2; exact Or.inr (Or.inr ⟨by omega, by omega⟩)
          · rcases hhit' (w k) k hk (Or.inr hvM'₂) rfl with heq | heq | ⟨h1, h2⟩
            · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
            · exact Or.inr (Or.inl heq)
            · exact Or.inr (Or.inr ⟨by omega, h2⟩)
        · rcases (List.mem_append.mp hv2).imp id List.mem_of_mem_tail with hvS | hvM'₁
          · obtain ⟨i, _, _, hiw⟩ := (mem_segFwd_iff w hp'_ge_a (w k)).mp hvS
            have := hinj i k (by omega) hk hiw
            exact Or.inr (Or.inr ⟨by omega, by omega⟩)
          · rcases hhit' (w k) k hk (Or.inl hvM'₁) rfl with heq | heq | ⟨h1, h2⟩
            · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
            · exact Or.inr (Or.inl heq)
            · exact Or.inr (Or.inr ⟨by omega, h2⟩)

end BridgePaths

/-! ### Public walk-level disjoint bridge theorems -/

/-- In a `2`-vertex-connected simple graph `G`, for any indexed simple path `w 0, w 1, ..., w ℓ`
and cut indices `0 < a ≤ b < ℓ`, there exist indices `p < a` and `b < q ≤ ℓ`, an ordering
`(e₁, e₂)` of `{b, q}`, and two vertex-disjoint simple paths `Q₁ : G.Walk (w p) (w e₁)` and
`Q₂ : G.Walk (w a) (w e₂)` such that `Q₁` has positive length, `Q₂` has positive length whenever
`a < b`, and no vertex of `w[0..ℓ]` outside `{p, q} ∪ [a, b]` lies on `Q₁` or `Q₂`. -/
theorem IsVertexConnected.exists_disjoint_bridge_walks {V : Type*} {G : SimpleGraph V}
    (hconn : G.IsVertexConnected 2) {w : ℕ → V} {ℓ a b : ℕ}
    (hadj : ∀ i < ℓ, G.Adj (w i) (w (i + 1)))
    (hinj : ∀ i ≤ ℓ, ∀ j ≤ ℓ, w i = w j → i = j)
    (ha0 : 0 < a) (hab : a ≤ b) (hbℓ : b < ℓ) :
    ∃ p < a, ∃ q, b < q ∧ q ≤ ℓ ∧ ∃ e₁ e₂ : ℕ,
      ((e₁ = b ∧ e₂ = q) ∨ (e₁ = q ∧ e₂ = b)) ∧
      ∃ (Q₁ : G.Walk (w p) (w e₁)) (Q₂ : G.Walk (w a) (w e₂)),
        Q₁.IsPath ∧ Q₂.IsPath ∧
        1 ≤ Q₁.length ∧ (a < b → 1 ≤ Q₂.length) ∧
        (∀ v, v ∈ Q₁.support → v ∈ Q₂.support → False) ∧
        (∀ v k, k ≤ ℓ → (v ∈ Q₁.support ∨ v ∈ Q₂.support) → w k = v →
          k = p ∨ k = q ∨ (a ≤ k ∧ k ≤ b)) := by
  obtain ⟨p, hp, q, hq_gt, hq_le, e₁, e₂, he_pair, M₁, M₂, hM₁, hM₂,
    hM₁_len, hM₂_len, hM₁_h, hM₁_l, hM₂_h, hM₂_l, hdisj, hhit⟩ :=
    exists_disjoint_bridge_paths hconn (fun i hi ↦ hadj i hi)
      (fun i j hi hj hij ↦ hinj i hi j hj hij) (b - a) a b le_rfl ha0 hab hbℓ
  obtain ⟨W₁, hW₁⟩ := walk_of_isChain G M₁ hM₁.1 hM₁.2.1
  obtain ⟨W₂, hW₂⟩ := walk_of_isChain G M₂ hM₂.1 hM₂.2.1
  let Q₁ : G.Walk (w p) (w e₁) := W₁.copy hM₁_h hM₁_l
  let Q₂ : G.Walk (w a) (w e₂) := W₂.copy hM₂_h hM₂_l
  have hQ₁_sup : Q₁.support = M₁ := by simp [Q₁, hW₁]
  have hQ₂_sup : Q₂.support = M₂ := by simp [Q₂, hW₂]
  have hQ₁_path : Q₁.IsPath := Walk.IsPath.mk' (hQ₁_sup ▸ hM₁.2.2)
  have hQ₂_path : Q₂.IsPath := Walk.IsPath.mk' (hQ₂_sup ▸ hM₂.2.2)
  have hQ₁_len : 1 ≤ Q₁.length := by
    have hls := Q₁.length_support
    rw [hQ₁_sup] at hls
    omega
  have hQ₂_len : a < b → 1 ≤ Q₂.length := fun hab_lt ↦ by
    have hls := Q₂.length_support
    rw [hQ₂_sup] at hls
    have := hM₂_len hab_lt
    omega
  refine ⟨p, hp, q, hq_gt, hq_le, e₁, e₂, he_pair, Q₁, Q₂, hQ₁_path, hQ₂_path,
    hQ₁_len, hQ₂_len, ?_, ?_⟩
  · intro v hv1 hv2
    exact hdisj v (hQ₁_sup ▸ hv1) (hQ₂_sup ▸ hv2)
  · intro v k hk hv hwk
    rw [hQ₁_sup, hQ₂_sup] at hv
    exact hhit v k hk hv hwk

private lemma walk_adj_getVert_succ {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (P : G.Walk u v) {i : ℕ}, i < P.length → G.Adj (P.getVert i) (P.getVert (i + 1))
  | _, _, .nil, _, hi => absurd hi (Nat.not_lt_zero _)
  | _, _, .cons hadj _, 0, _ => by simpa using hadj
  | _, _, .cons _ q, i + 1, hi => walk_adj_getVert_succ q (Nat.lt_of_succ_lt_succ hi)

private lemma isPath_injOn_getVert {V : Type*} {G : SimpleGraph V} {u v : V}
    {P : G.Walk u v} (hP : P.IsPath) {i j : ℕ} (hi : i ≤ P.length) (hj : j ≤ P.length)
    (heq : P.getVert i = P.getVert j) : i = j := by
  have hi' : i < P.support.length := by rw [P.length_support]; omega
  have hj' : j < P.support.length := by rw [P.length_support]; omega
  have hgi : P.support.get ⟨i, hi'⟩ = P.getVert i :=
    (congr_fun P.getVert_comp_val_eq_get_support ⟨i, hi'⟩).symm
  have hgj : P.support.get ⟨j, hj'⟩ = P.getVert j :=
    (congr_fun P.getVert_comp_val_eq_get_support ⟨j, hj'⟩).symm
  exact Fin.mk.inj ((List.nodup_iff_injective_get.mp hP.support_nodup)
    (hgi.trans (heq.trans hgj.symm)))

/-- Specialization of `SimpleGraph.IsVertexConnected.exists_disjoint_bridge_walks` to a simple
path `P : G.Walk u v` (`hP : P.IsPath`) indexed via `P.getVert`: for any `0 < a ≤ b < P.length`,
there exist `p < a`, `b < q ≤ P.length`, an ordering `(e₁, e₂)` of `{b, q}`, and two
vertex-disjoint paths `Q₁ : G.Walk (P.getVert p) (P.getVert e₁)` and
`Q₂ : G.Walk (P.getVert a) (P.getVert e₂)` avoiding `P` outside `{p, q} ∪ [a, b]`. -/
theorem IsVertexConnected.exists_disjoint_bridge_walks_of_isPath {V : Type*}
    {G : SimpleGraph V} (hconn : G.IsVertexConnected 2) {u v : V} {P : G.Walk u v}
    (hP : P.IsPath) {a b : ℕ} (ha0 : 0 < a) (hab : a ≤ b) (hb : b < P.length) :
    ∃ p < a, ∃ q, b < q ∧ q ≤ P.length ∧ ∃ e₁ e₂ : ℕ,
      ((e₁ = b ∧ e₂ = q) ∨ (e₁ = q ∧ e₂ = b)) ∧
      ∃ (Q₁ : G.Walk (P.getVert p) (P.getVert e₁))
        (Q₂ : G.Walk (P.getVert a) (P.getVert e₂)),
        Q₁.IsPath ∧ Q₂.IsPath ∧
        1 ≤ Q₁.length ∧ (a < b → 1 ≤ Q₂.length) ∧
        (∀ v, v ∈ Q₁.support → v ∈ Q₂.support → False) ∧
        (∀ v k, k ≤ P.length → (v ∈ Q₁.support ∨ v ∈ Q₂.support) → P.getVert k = v →
          k = p ∨ k = q ∨ (a ≤ k ∧ k ≤ b)) :=
  hconn.exists_disjoint_bridge_walks (fun _ hi ↦ walk_adj_getVert_succ P hi)
    (fun _ hi _ hj heq ↦ isPath_injOn_getVert hP hi hj heq) ha0 hab hb

/-- Concrete intended-domain witness on `(⊤ : SimpleGraph (Fin 4))`: along the 4-vertex path
`0 — 1 — 2 — 3` (`ℓ = 3`) with strict middle segment `a = 1 < b = 2 < 3`, `K₄` is
`2`-vertex-connected and admits two vertex-disjoint positive-length paths from `0` and `1`
bridging across `{1, 2}` to `{2, 3}` in some order. -/
theorem exists_disjoint_bridge_walks_top_fin4 :
    (⊤ : SimpleGraph (Fin 4)).IsVertexConnected 2 ∧
      ∃ e₁ e₂ : Fin 4,
        ((e₁ = 2 ∧ e₂ = 3) ∨ (e₁ = 3 ∧ e₂ = 2)) ∧
        ∃ (Q₁ : (⊤ : SimpleGraph (Fin 4)).Walk 0 e₁)
          (Q₂ : (⊤ : SimpleGraph (Fin 4)).Walk 1 e₂),
          Q₁.IsPath ∧ Q₂.IsPath ∧ 1 ≤ Q₁.length ∧ 1 ≤ Q₂.length ∧
          (∀ v, v ∈ Q₁.support → v ∈ Q₂.support → False) := by
  have hconn : (⊤ : SimpleGraph (Fin 4)).IsVertexConnected 2 := by
    rw [isVertexConnected_top_iff]
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    decide
  refine ⟨hconn, ?_⟩
  let w : ℕ → Fin 4 := fun i ↦ ⟨min i 3, by omega⟩
  have hadj : ∀ i < 3, (⊤ : SimpleGraph (Fin 4)).Adj (w i) (w (i + 1)) := by
    intro i hi
    simp only [top_adj, ne_eq, w, Fin.ext_iff]
    omega
  have hinj : ∀ i ≤ 3, ∀ j ≤ 3, w i = w j → i = j := by
    intro i hi j hj heq
    have hv := congr_arg Fin.val heq
    simp only [w] at hv
    omega
  obtain ⟨p, hp, q, hq_gt, hq_le, e₁, e₂, he_pair, Q₁, Q₂, hQ₁, hQ₂, hlen₁, hlen₂, hdisj, _⟩ :=
    hconn.exists_disjoint_bridge_walks hadj hinj (a := 1) (b := 2) (by omega) (by omega) (by omega)
  obtain rfl : p = 0 := by omega
  obtain rfl : q = 3 := by omega
  have hw0 : w 0 = 0 := rfl
  have hw1 : w 1 = 1 := rfl
  have hw2 : w 2 = 2 := rfl
  have hw3 : w 3 = 3 := rfl
  refine ⟨w e₁, w e₂, ?_, Q₁.copy hw0 rfl, Q₂.copy hw1 rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rcases he_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hw2, hw3⟩
    · exact Or.inr ⟨hw3, hw2⟩
  · simpa using hQ₁
  · simpa using hQ₂
  · simpa using hlen₁
  · simpa using hlen₂ (by omega)
  · intro v hv1 hv2
    rw [Walk.support_copy] at hv1 hv2
    exact hdisj v hv1 hv2

end SimpleGraph
