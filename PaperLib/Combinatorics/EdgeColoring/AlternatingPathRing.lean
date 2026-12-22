module

public import PaperLib.Combinatorics.EdgeColoring.AlternatingFactor

import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort

/-!
# Alternating Path Constructions, Odd-Path Closure, and Cyclic Path-Ring Merging

This module develops finite-index alternating path construction, endpoint adjacency for odd-length
alternating paths in closed-alternating multigraphs, spanning alternating path extraction on
alternating cycles (both unchorded across complementary subscript halves and rerouted along an
internal chord), cyclic path-ring cycle merging, and alternating-cycle-factor size reduction.

## Main declarations

- `Graph.exists_isAlternatingPath_of_fin`: constructs an alternating path from `Fin`-indexed
  vertices, edges, link certificates, and alternating two-color assignments.
- `Graph.IsClosedAlternating.exists_isLink_of_three_edges`,
  `Graph.IsClosedAlternating.adj_of_odd_isAlternatingPath`: every alternating `3`-path (and by
  strong induction every odd-length alternating path) in a closed-alternating multigraph has
  adjacent endpoints.
- `Graph.Walk.cycleHalf`, `Graph.Walk.IsAlternatingCycle.exists_spanningPath_cycleHalf`,
  `Graph.Walk.IsAlternatingCycle.exists_spanningPath_of_cycleHalf_chord`: Boolean-indexed subscript
  halves of closed walks and spanning alternating path builders with prescribed endpoint halves and
  endpoint edge colors.
- `Graph.exists_isAlternatingCycle_of_pathRing`,
  `Graph.IsAlternatingCycleFactor.exists_lt_of_merge_fin`,
  `Graph.IsAlternatingCycleFactor.exists_lt_of_pathRing`: merges a cyclic ring of pairwise
  vertex-disjoint alternating paths into a single alternating cycle and reduces the cycle count of
  an alternating cycle factor.

## References

* Alejandro Contreras-Balbuena, Hortensia Galeana-Sánchez, Ilan A. Goldfeder, *Alternating
  Hamiltonian cycles in $2$-edge-colored multigraphs*, arXiv:1810.04372 (2018) (source licensed
  under CC BY 4.0).
-/

public section

open Set

universe u v

namespace Graph

/-! ### Finite-index alternating path construction -/

section FinPathConstructor

private def walkOfFinPath {α : Type u} {β : Type v} {G : Graph α β} {m : ℕ}
    (v : Fin (m + 1) → α) (e : Fin m → β)
    (hlink : ∀ i : Fin m, G.IsLink (e i) (v i.castSucc) (v i.succ)) :
    ∀ k : ℕ, (hk : k ≤ m) → G.Walk (v ⟨m - k, by omega⟩) (v (Fin.last m))
  | 0, _ =>
      have h0 : (⟨m - 0, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp [Fin.last])
      Walk.nil.copy (congrArg v h0.symm) rfl
  | k + 1, hk =>
      let i : Fin m := ⟨m - (k + 1), by omega⟩
      have hcast : i.castSucc = ⟨m - (k + 1), by omega⟩ := Fin.ext rfl
      have hsucc : i.succ = ⟨m - k, by omega⟩ := Fin.ext (by simp [i]; omega)
      Walk.cons (e i) (hsucc ▸ hcast ▸ hlink i) (walkOfFinPath v e hlink k (by omega))

private lemma length_walkOfFinPath {α : Type u} {β : Type v} {G : Graph α β} {m : ℕ}
    (v : Fin (m + 1) → α) (e : Fin m → β)
    (hlink : ∀ i : Fin m, G.IsLink (e i) (v i.castSucc) (v i.succ))
    (k : ℕ) (hk : k ≤ m) : (walkOfFinPath v e hlink k hk).length = k := by
  induction k with
  | zero => simp [walkOfFinPath]
  | succ k ih => simp [walkOfFinPath, ih]

private lemma support_walkOfFinPath {α : Type u} {β : Type v} {G : Graph α β} {m : ℕ}
    (v : Fin (m + 1) → α) (e : Fin m → β)
    (hlink : ∀ i : Fin m, G.IsLink (e i) (v i.castSucc) (v i.succ))
    (k : ℕ) (hk : k ≤ m) :
    (walkOfFinPath v e hlink k hk).support =
      (List.range (k + 1)).map (fun j ↦ v ⟨(m - k + j) % (m + 1), Nat.mod_lt _ (by omega)⟩) := by
  induction k with
  | zero =>
      simp [walkOfFinPath, Fin.last, Nat.mod_eq_of_lt (by omega : m < m + 1)]
  | succ k ih =>
      simp only [walkOfFinPath, Walk.support_cons, ih]
      conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · congr 1
        ext
        dsimp
        exact (Nat.mod_eq_of_lt (by omega : m - (k + 1) < m + 1)).symm
      · apply List.map_congr_left
        intro j _
        simp only [Function.comp_apply, Nat.succ_eq_add_one]
        congr 1
        ext
        dsimp
        congr 1
        omega

private lemma edges_walkOfFinPath {α : Type u} {β : Type v} {G : Graph α β} {m : ℕ} (hm : 1 ≤ m)
    (v : Fin (m + 1) → α) (e : Fin m → β)
    (hlink : ∀ i : Fin m, G.IsLink (e i) (v i.castSucc) (v i.succ))
    (k : ℕ) (hk : k ≤ m) :
    (walkOfFinPath v e hlink k hk).edges =
      (List.range k).map (fun j ↦ e ⟨(m - k + j) % m, Nat.mod_lt _ (by omega)⟩) := by
  induction k with
  | zero => simp [walkOfFinPath]
  | succ k ih =>
      simp only [walkOfFinPath, Walk.edges_cons, ih]
      conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · congr 1
        ext
        dsimp
        exact (Nat.mod_eq_of_lt (by omega : m - (k + 1) < m)).symm
      · apply List.map_congr_left
        intro j _
        simp only [Function.comp_apply, Nat.succ_eq_add_one]
        congr 1
        ext
        dsimp
        congr 1
        omega

/-- Constructs an alternating path of positive length `m` from a `Fin (m + 1)`-indexed injective
vertex sequence, `Fin m`-indexed edges, link certificates, and alternating colors. -/
theorem exists_isAlternatingPath_of_fin {α : Type u} {β : Type v} {G : Graph α β}
    {c : G.TwoEdgeColoring} {m : ℕ} (hm : 1 ≤ m) (γ : EdgeColor)
    (v : Fin (m + 1) → α) (hv : Function.Injective v) (e : Fin m → β)
    (hlink : ∀ i : Fin m, G.IsLink (e i) (v i.castSucc) (v i.succ))
    (hcol : ∀ i : Fin m, c ⟨e i, (hlink i).edge_mem⟩ = if Even i.val then γ else γ.flip) :
    ∃ (p : G.Walk (v 0) (v (Fin.last m))) (hp : ¬ p.Nil),
      p.IsAlternatingPath c ∧ p.length = m ∧ p.vertexSet = Set.range v ∧
        p.firstColor c hp = γ ∧
        p.lastColor c hp = if Even (m - 1) then γ else γ.flip := by
  let p₀ := walkOfFinPath v e hlink m le_rfl
  have hstart : (⟨m - m, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp)
  let p : G.Walk (v 0) (v (Fin.last m)) := p₀.copy (congrArg v hstart) rfl
  have hlen : p.length = m := by simpa [p, p₀] using length_walkOfFinPath v e hlink m le_rfl
  have hp : ¬ p.Nil := fun h ↦ by
    have := Walk.length_eq_zero_iff.mpr h
    omega
  have hsup : p.support =
      (List.range (m + 1)).map (fun j ↦ v ⟨j % (m + 1), Nat.mod_lt _ (by omega)⟩) := by
    simpa [p, p₀, Nat.sub_self] using support_walkOfFinPath v e hlink m le_rfl
  have hedges : p.edges =
      (List.range m).map (fun j ↦ e ⟨j % m, Nat.mod_lt _ (by omega)⟩) := by
    simpa [p, p₀, Nat.sub_self] using edges_walkOfFinPath hm v e hlink m le_rfl
  have hsup_nodup : p.support.Nodup := by
    rw [hsup]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro a ha b hb hab
    simp only [List.mem_range] at ha hb
    have hidx := congrArg Fin.val (hv hab)
    simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hidx
  have hpath : p.IsPath := (Walk.isPath_def p).mpr hsup_nodup
  have hcolors : p.colors c = (List.range m).map (fun j ↦ if Even j then γ else γ.flip) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro j hj₁ hj₂
      simp only [Walk.length_colors, hlen] at hj₁
      rw [Walk.colors_getElem p c j (by rw [hlen]; exact hj₁)]
      have hed : p.edges[j]'(by rw [Walk.length_edges, hlen]; exact hj₁) = e ⟨j, hj₁⟩ := by
        simp [hedges, Nat.mod_eq_of_lt hj₁]
      have hsub :
          (⟨p.edges[j]'(by rw [Walk.length_edges, hlen]; exact hj₁),
            p.edges_subset_edgeSet (List.getElem_mem _)⟩ : E(G)) =
            ⟨e ⟨j, hj₁⟩, (hlink ⟨j, hj₁⟩).edge_mem⟩ := Subtype.ext hed
      rw [hsub, hcol ⟨j, hj₁⟩]
      simp
  have halt : p.IsAlternating c := by
    rw [Walk.isAlternating_def, hcolors, List.isChain_iff_getElem]
    intro j hj
    simp only [List.length_map, List.length_range] at hj
    simp only [List.getElem_map, List.getElem_range, Nat.even_add_one]
    by_cases hev : Even j <;> simp [hev]
  have hne := p.colors_ne_nil_of_not_nil hp c
  have hfc : p.firstColor c hp = γ := by
    rw [Walk.firstColor_eq_head, List.head_eq_getElem hne]
    simp [hcolors]
  have hlc : p.lastColor c hp = if Even (m - 1) then γ else γ.flip := by
    rw [Walk.lastColor_eq_getLast, List.getLast_eq_getElem hne]
    simp [hcolors]
  have hvset : p.vertexSet = Set.range v := by
    ext z
    simp only [Walk.mem_vertexSet_iff, hsup, List.mem_map, List.mem_range, Set.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j % (m + 1), Nat.mod_lt _ (by omega)⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.isLt, by simp [Nat.mod_eq_of_lt i.isLt]⟩
  exact ⟨p, hp, (Walk.isAlternatingPath_def p c).mpr ⟨hpath, halt⟩, hlen, hvset, hfc, hlc⟩

end FinPathConstructor

/-! ### Odd alternating path endpoint adjacency in closed-alternating multigraphs -/

section OddPathClosure

private lemma walk_isLink_getElem {α : Type u} {β : Type v} {G : Graph α β}
    {u v : α} (p : G.Walk u v) (k : ℕ) (hk : k < p.length) :
    G.IsLink (p.edges[k]'(by rw [Walk.length_edges]; exact hk))
      (p.support[k]'(by rw [Walk.length_support]; omega))
      (p.support[k + 1]'(by rw [Walk.length_support]; omega)) := by
  induction p generalizing k with
  | nil => simp at hk
  | cons e h p ih =>
      cases k with
      | zero => cases p <;> simpa using h
      | succ k' => simpa using ih k' (by simp only [Walk.length_cons] at hk; omega)

private lemma alternating_edge_color_eq {α : Type u} {β : Type v} {G : Graph α β}
    {c : G.TwoEdgeColoring} {u v : α} {p : G.Walk u v} (hp : p.IsAlternating c)
    (hp_ne : ¬ p.Nil) (k : ℕ) (hk : k < p.length) :
    c ⟨p.edges[k]'(by rw [Walk.length_edges]; exact hk),
        p.edges_subset_edgeSet (List.getElem_mem _)⟩ =
      if Even k then p.firstColor c hp_ne else (p.firstColor c hp_ne).flip := by
  have hlen_col : (p.colors c).length = p.length := p.length_colors c
  induction k with
  | zero =>
      simp only [Even.zero, ↓reduceIte]
      rw [Walk.firstColor_eq_head, List.head_eq_getElem, Walk.colors_getElem p c 0 hk]
  | succ k' ih =>
      have hk' : k' < p.length := by omega
      have hrel : (p.colors c)[k']'(by rw [hlen_col]; exact hk') ≠
          (p.colors c)[k' + 1]'(by rw [hlen_col]; exact hk) :=
        List.isChain_iff_getElem.mp ((Walk.isAlternating_def p c).mp hp) k'
          (by rw [hlen_col]; exact hk)
      rw [Walk.colors_getElem p c k' hk', Walk.colors_getElem p c (k' + 1) hk, ih hk'] at hrel
      by_cases hev : Even k'
      · have hodd : ¬ Even (k' + 1) := by rwa [Nat.even_add_one, not_not]
        simp only [hev, ↓reduceIte, EdgeColor.ne_iff_eq_flip, EdgeColor.eq_flip_iff] at hrel
        simp only [hodd, ↓reduceIte]
        exact hrel
      · have hev' : Even (k' + 1) := by rwa [Nat.even_add_one]
        simp only [hev, ↓reduceIte, EdgeColor.ne_iff_eq_flip] at hrel
        simp only [hev', ↓reduceIte]
        exact (EdgeColor.flip_injective hrel).symm

/-- Every alternating `3`-path on four pairwise distinct vertices in a closed-alternating
multigraph has an edge linking its endpoints. -/
theorem IsClosedAlternating.exists_isLink_of_three_edges {α : Type u} {β : Type v}
    {G : Graph α β} {c : G.TwoEdgeColoring} (hca : G.IsClosedAlternating c)
    {z₀ z₁ z₂ z₃ : α} {e₁ e₂ e₃ : β}
    (h₁ : G.IsLink e₁ z₀ z₁) (h₂ : G.IsLink e₂ z₁ z₂) (h₃ : G.IsLink e₃ z₂ z₃)
    (hne₀₁ : z₀ ≠ z₁) (hne₀₂ : z₀ ≠ z₂) (hne₀₃ : z₀ ≠ z₃)
    (hne₁₂ : z₁ ≠ z₂) (hne₁₃ : z₁ ≠ z₃) (hne₂₃ : z₂ ≠ z₃)
    (hc₁₂ : c ⟨e₁, h₁.edge_mem⟩ ≠ c ⟨e₂, h₂.edge_mem⟩)
    (hc₂₃ : c ⟨e₂, h₂.edge_mem⟩ ≠ c ⟨e₃, h₃.edge_mem⟩) :
    ∃ f : β, G.IsLink f z₀ z₃ := by
  let q : G.Walk z₀ z₃ := Walk.cons e₁ h₁ (Walk.cons e₂ h₂ (Walk.cons e₃ h₃ .nil))
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def]
    simp [q, hne₀₁, hne₀₂, hne₀₃, hne₁₂, hne₁₃, hne₂₃]
  have hq_alt : q.IsAlternating c := by
    simp only [q, Walk.isAlternating_cons, Walk.firstColor_cons, Walk.isAlternating_nil,
      Walk.not_nil_cons, not_false_eq_true, Walk.nil_nil, not_true_eq_false,
      IsEmpty.forall_iff, forall_true_left, and_true]
    exact ⟨hc₁₂, hc₂₃⟩
  have hq_ap : q.IsAlternatingPath c := (Walk.isAlternatingPath_def q c).mpr ⟨hq_path, hq_alt⟩
  obtain ⟨_, _, _, _, C, hC, hC_len, _, _, hC3⟩ :=
    (Walk.isClosedAlternatingThreePath_def q c).mp
      ((isClosedAlternating_def G c).mp hca q hq_ap (by simp [q]))
  have hlink3 := C.isLink_cycEdge hC.isCycle.not_nil 3
  have hC4 : C.cycVert (3 + 1) = z₀ := by
    rw [show (3 + 1 : ℤ) = 0 + (C.length : ℤ) by omega, C.cycVert_periodic, C.cycVert_zero]
  rw [hC3, hC4] at hlink3
  exact ⟨C.cycEdge hC.isCycle.not_nil 3, hlink3.symm⟩

private lemma shortcut_adj_of_same_color {α : Type u} {β : Type v} {G : Graph α β}
    {c : G.TwoEdgeColoring} {r : ℕ}
    (ih : ∀ r' < r, ∀ {x y : α} (q : G.Walk x y),
      q.IsAlternatingPath c → q.length = 2 * r' + 1 → G.Adj x y)
    {γ : EdgeColor} (v : Fin (2 * r + 2) → α) (hv : Function.Injective v)
    (e : Fin (2 * r + 1) → β)
    (hlink : ∀ i : Fin (2 * r + 1), G.IsLink (e i) (v i.castSucc) (v i.succ))
    (hcol : ∀ i : Fin (2 * r + 1),
      c ⟨e i, (hlink i).edge_mem⟩ = if Even i.val then γ else γ.flip)
    {a b : ℕ} (hab : a < b) (hbr : b ≤ r) {f : β}
    (hf : G.IsLink f (v ⟨2 * a, by omega⟩) (v ⟨2 * b + 1, by omega⟩))
    (hfc : c ⟨f, hf.edge_mem⟩ = γ) :
    G.Adj (v 0) (v (Fin.last (2 * r + 1))) := by
  let r' : ℕ := r - (b - a)
  have hr' : r' = r - (b - a) := rfl
  let m' : ℕ := 2 * r' + 1
  have hm' : m' = 2 * r' + 1 := rfl
  let idx : Fin (m' + 1) → Fin (2 * r + 2) := fun j ↦
    if j.val ≤ 2 * a then ⟨j.val, by omega⟩ else ⟨j.val + 2 * (b - a), by omega⟩
  have hidx_inj : Function.Injective idx := by
    intro i j hij
    have hi_lt : i.val < m' + 1 := i.isLt
    have hj_lt : j.val < m' + 1 := j.isLt
    have hval := congrArg Fin.val hij
    dsimp only [idx] at hval
    split_ifs at hval <;> dsimp at hval <;> exact Fin.ext (by omega)
  let w : Fin (m' + 1) → α := v ∘ idx
  let e' : Fin m' → β := fun j ↦
    if hj : j.val < 2 * a then e ⟨j.val, by omega⟩
    else if j.val = 2 * a then f
    else e ⟨j.val + 2 * (b - a), by omega⟩
  have hlink' : ∀ j : Fin m', G.IsLink (e' j) (w j.castSucc) (w j.succ) := fun j ↦ by
    have hj_lt : j.val < m' := j.isLt
    dsimp only [e', w, Function.comp_apply, idx]
    by_cases hj1 : j.val < 2 * a
    · simp only [hj1, ↓reduceDIte, Fin.val_castSucc, Fin.val_succ,
        show j.val ≤ 2 * a by omega, show j.val + 1 ≤ 2 * a by omega, ↓reduceIte]
      exact hlink ⟨j.val, by omega⟩
    · by_cases hj2 : j.val = 2 * a
      · simp only [hj2, Fin.val_castSucc, Fin.val_succ, le_refl,
          show ¬ 2 * a < 2 * a by omega, show ¬ 2 * a + 1 ≤ 2 * a by omega, ↓reduceDIte, ↓reduceIte]
        convert hf using 2
        exact Fin.ext (by dsimp; omega)
      · simp only [hj1, hj2, ↓reduceDIte, Fin.val_castSucc, Fin.val_succ,
          show ¬ j.val ≤ 2 * a by omega, show ¬ j.val + 1 ≤ 2 * a by omega, ↓reduceIte]
        have hsucc_eq : (⟨j.val + 1 + 2 * (b - a), by omega⟩ : Fin (2 * r + 2)) =
            (⟨j.val + 2 * (b - a), by omega⟩ : Fin (2 * r + 1)).succ :=
          Fin.ext (by dsimp; omega)
        rw [hsucc_eq]
        exact hlink ⟨j.val + 2 * (b - a), by omega⟩
  have hcol' : ∀ j : Fin m',
      c ⟨e' j, (hlink' j).edge_mem⟩ = if Even j.val then γ else γ.flip := fun j ↦ by
    have hj_lt : j.val < m' := j.isLt
    by_cases hj1 : j.val < 2 * a
    · have heq : (⟨e' j, (hlink' j).edge_mem⟩ : E(G)) =
          ⟨e ⟨j.val, by omega⟩, (hlink ⟨j.val, by omega⟩).edge_mem⟩ :=
        Subtype.ext (by simp [e', hj1])
      rw [heq, hcol ⟨j.val, by omega⟩]
    · by_cases hj2 : j.val = 2 * a
      · have heq : (⟨e' j, (hlink' j).edge_mem⟩ : E(G)) = ⟨f, hf.edge_mem⟩ :=
          Subtype.ext (by simp [e', hj2])
        have hev : Even j.val := ⟨a, by omega⟩
        simp [heq, hfc, hev]
      · have heq : (⟨e' j, (hlink' j).edge_mem⟩ : E(G)) =
            ⟨e ⟨j.val + 2 * (b - a), by omega⟩,
              (hlink ⟨j.val + 2 * (b - a), by omega⟩).edge_mem⟩ :=
          Subtype.ext (by simp [e', hj1, hj2])
        have hev_iff : Even (j.val + 2 * (b - a)) ↔ Even j.val := by
          simp [Nat.even_add]
        rw [heq, hcol ⟨j.val + 2 * (b - a), by omega⟩]
        simp [hev_iff]
  obtain ⟨q, _, hq_ap, hq_len, _, _, _⟩ :=
    exists_isAlternatingPath_of_fin (by omega : 1 ≤ m') γ w (hv.comp hidx_inj) e' hlink' hcol'
  have hadj := ih r' (by omega) q hq_ap hq_len
  have hw0 : w 0 = v 0 := congrArg v (Fin.ext (by simp [idx]))
  have hwl : w (Fin.last m') = v (Fin.last (2 * r + 1)) := by
    have hgt : ¬ m' ≤ 2 * a := by omega
    exact congrArg v (Fin.ext (by simp [idx, Fin.last, hgt]; omega))
  rwa [hw0, hwl] at hadj

/-- In a closed-alternating 2-edge-colored multigraph, the endpoints of every odd-length
alternating path are adjacent. -/
theorem IsClosedAlternating.adj_of_odd_isAlternatingPath {α : Type u} {β : Type v}
    {G : Graph α β} {c : G.TwoEdgeColoring} (hca : G.IsClosedAlternating c)
    {u v : α} (p : G.Walk u v) (hp : p.IsAlternatingPath c) (hodd : Odd p.length) :
    G.Adj u v := by
  obtain ⟨r, hr⟩ := hodd
  have hmain : ∀ (n : ℕ) {x y : α} (q : G.Walk x y),
      q.IsAlternatingPath c → q.length = 2 * n + 1 → G.Adj x y := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x y q hq hlen
      have hq_ne : ¬ q.Nil := fun h ↦ by
        have := Walk.length_eq_zero_iff.mpr h
        omega
      let γ : EdgeColor := q.firstColor c hq_ne
      let w : Fin (2 * n + 2) → α := fun i ↦
        q.support[i.val]'(by rw [Walk.length_support, hlen]; exact i.isLt)
      let e : Fin (2 * n + 1) → β := fun i ↦
        q.edges[i.val]'(by rw [Walk.length_edges, hlen]; exact i.isLt)
      have hw0 : w 0 = x := by
        change q.support[0]'(by rw [Walk.length_support, hlen]; omega) = x
        rw [← List.head_eq_getElem q.support_ne_nil]
        exact q.head_support
      have hwl : w (Fin.last (2 * n + 1)) = y := by
        change q.support[2 * n + 1]'(by rw [Walk.length_support, hlen]; omega) = y
        have hlast := List.getLast_eq_getElem q.support_ne_nil
        simpa [Walk.length_support, hlen, q.getLast_support] using hlast.symm
      have hw_inj : Function.Injective w := fun i j hij ↦
        Fin.ext ((List.Nodup.getElem_inj_iff hq.isPath.support_nodup).mp hij)
      have hlink : ∀ i : Fin (2 * n + 1), G.IsLink (e i) (w i.castSucc) (w i.succ) := fun i ↦
        walk_isLink_getElem q i.val (by rw [hlen]; exact i.isLt)
      have hcol : ∀ i : Fin (2 * n + 1),
          c ⟨e i, (hlink i).edge_mem⟩ = if Even i.val then γ else γ.flip := fun i ↦
        alternating_edge_color_eq hq.isAlternating hq_ne i.val (by rw [hlen]; exact i.isLt)
      suffices hadj_w : G.Adj (w 0) (w (Fin.last (2 * n + 1))) by rwa [hw0, hwl] at hadj_w
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · exact (hlink 0).adj
      · have hne_v : ∀ i j : Fin (2 * n + 2), i.val ≠ j.val → w i ≠ w j :=
          fun i j hne heq ↦ hne (congrArg Fin.val (hw_inj heq))
        have hstep : ∀ (s : ℕ), 1 ≤ s → (hsn : s ≤ n) →
            G.Adj (w 0) (w (Fin.last (2 * n + 1))) ∨
              ∃ (g : β) (hg : G.IsLink g (w 0) (w ⟨2 * s + 1, by omega⟩)),
                c ⟨g, hg.edge_mem⟩ = γ.flip := by
          intro s hs1 hsn
          induction s with
          | zero => omega
          | succ s' ihs =>
            rcases Nat.eq_zero_or_pos s' with rfl | hs'_pos
            · obtain ⟨f, hf⟩ := hca.exists_isLink_of_three_edges
                (hlink ⟨0, by omega⟩) (hlink ⟨1, by omega⟩) (hlink ⟨2, by omega⟩)
                (hne_v _ _ (by simp)) (hne_v _ _ (by simp)) (hne_v _ _ (by simp))
                (hne_v _ _ (by simp)) (hne_v _ _ (by simp)) (hne_v _ _ (by simp))
                (by rw [hcol ⟨0, by omega⟩, hcol ⟨1, by omega⟩]; simp)
                (by rw [hcol ⟨1, by omega⟩, hcol ⟨2, by omega⟩]; simp)
              rcases EdgeColor.eq_or_eq_flip (c ⟨f, hf.edge_mem⟩) γ with hfc | hfc
              · exact Or.inl (shortcut_adj_of_same_color ih w hw_inj e hlink hcol
                  (a := 0) (b := 1) (by omega) hsn hf hfc)
              · exact Or.inr ⟨f, hf, hfc⟩
            · rcases ihs hs'_pos (by omega) with hadj | ⟨g₀, hg₀, hgc₀⟩
              · exact Or.inl hadj
              · obtain ⟨f, hf⟩ := hca.exists_isLink_of_three_edges
                  (hlink ⟨2 * s', by omega⟩) (hlink ⟨2 * s' + 1, by omega⟩)
                  (hlink ⟨2 * s' + 2, by omega⟩)
                  (hne_v _ _ (by dsimp; omega)) (hne_v _ _ (by dsimp; omega))
                  (hne_v _ _ (by dsimp; omega)) (hne_v _ _ (by dsimp; omega))
                  (hne_v _ _ (by dsimp; omega)) (hne_v _ _ (by dsimp; omega))
                  (by rw [hcol ⟨2 * s', by omega⟩, hcol ⟨2 * s' + 1, by omega⟩]
                      have hev0 : Even (2 * s') := ⟨s', by omega⟩
                      have hnev1 : ¬ Even (2 * s' + 1) := fun ⟨q, hq⟩ ↦ by omega
                      simp [hev0, hnev1])
                  (by rw [hcol ⟨2 * s' + 1, by omega⟩, hcol ⟨2 * s' + 2, by omega⟩]
                      have hev2 : Even (2 * s' + 2) := ⟨s' + 1, by omega⟩
                      have hnev1 : ¬ Even (2 * s' + 1) := fun ⟨q, hq⟩ ↦ by omega
                      simp [hev2, hnev1])
                rcases EdgeColor.eq_or_eq_flip (c ⟨f, hf.edge_mem⟩) γ with hfc | hfc
                · exact Or.inl (shortcut_adj_of_same_color ih w hw_inj e hlink hcol
                    (a := s') (b := s' + 1) (by omega) hsn hf hfc)
                · obtain ⟨g₁, hg₁⟩ := hca.exists_isLink_of_three_edges
                    hg₀ (hlink ⟨2 * s', by omega⟩).symm hf
                    (hne_v _ _ (by dsimp; omega)) (hne_v _ _ (by dsimp; omega))
                    (hne_v _ _ (by dsimp; omega)) (hne_v _ _ (by dsimp; omega))
                    (hne_v _ _ (by dsimp; omega)) (hne_v _ _ (by dsimp; omega))
                    (by rw [hgc₀, hcol ⟨2 * s', by omega⟩]
                        have hev0 : Even (2 * s') := ⟨s', by omega⟩
                        simp [hev0])
                    (by rw [hcol ⟨2 * s', by omega⟩, hfc]
                        have hev0 : Even (2 * s') := ⟨s', by omega⟩
                        simp [hev0])
                  rcases EdgeColor.eq_or_eq_flip (c ⟨g₁, hg₁.edge_mem⟩) γ with hgc₁ | hgc₁
                  · exact Or.inl (shortcut_adj_of_same_color ih w hw_inj e hlink hcol
                      (a := 0) (b := s' + 1) (by omega) hsn hg₁ hgc₁)
                  · exact Or.inr ⟨g₁, hg₁, hgc₁⟩
        rcases hstep n hn_pos le_rfl with hadj | ⟨g, hg, _⟩
        · exact hadj
        · exact hg.adj
  exact hmain r p hp hr

end OddPathClosure

/-! ### Cycle subscript halves and spanning alternating path builders -/

namespace Walk

section CycleHalves

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Boolean-indexed subscript half of a closed walk: `false` selects `oddSubscriptSet` (`0`-based
even indices) and `true` selects `evenSubscriptSet` (`0`-based odd indices). -/
@[expose] def cycleHalf {x : α} (p : G.Walk x x) : Bool → Set α
  | false => p.oddSubscriptSet
  | true => p.evenSubscriptSet

theorem cycleHalf_def {x : α} (p : G.Walk x x) (b : Bool) :
    p.cycleHalf b = cond b p.evenSubscriptSet p.oddSubscriptSet := by
  cases b <;> rfl

@[simp]
theorem cycleHalf_false {x : α} (p : G.Walk x x) : p.cycleHalf false = p.oddSubscriptSet := rfl

@[simp]
theorem cycleHalf_true {x : α} (p : G.Walk x x) : p.cycleHalf true = p.evenSubscriptSet := rfl

/-- Complementary `cycleHalf` sets of an alternating cycle cover `p.vertexSet`. -/
theorem cycleHalf_union_not {x : α} {p : G.Walk x x} {c : G.TwoEdgeColoring}
    (hp : p.IsAlternatingCycle c) (b : Bool) :
    p.cycleHalf b ∪ p.cycleHalf (!b) = p.vertexSet := by
  cases b
  · exact p.oddSubscriptSet_union_evenSubscriptSet hp
  · simpa [Set.union_comm] using p.oddSubscriptSet_union_evenSubscriptSet hp

/-- Complementary `cycleHalf` sets of an alternating cycle are disjoint. -/
theorem disjoint_cycleHalf_not {x : α} {p : G.Walk x x} {c : G.TwoEdgeColoring}
    (hp : p.IsAlternatingCycle c) (b : Bool) :
    Disjoint (p.cycleHalf b) (p.cycleHalf (!b)) := by
  cases b
  · exact p.disjoint_oddSubscriptSet_evenSubscriptSet hp
  · exact (p.disjoint_oddSubscriptSet_evenSubscriptSet hp).symm

/-- Every vertex of an alternating cycle belongs to one of its two subscript halves. -/
theorem mem_vertexSet_iff_exists_cycleHalf {x : α} {p : G.Walk x x} {c : G.TwoEdgeColoring}
    (hp : p.IsAlternatingCycle c) (z : α) :
    z ∈ p.vertexSet ↔ ∃ b : Bool, z ∈ p.cycleHalf b := by
  rw [← p.oddSubscriptSet_union_evenSubscriptSet hp, Set.mem_union]
  exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨false, h0⟩) (fun h1 ↦ ⟨true, h1⟩),
    fun ⟨b, hb⟩ ↦ by cases b; exacts [Or.inl hb, Or.inr hb]⟩

private lemma cycleHalf_eq_of_shift_even {x y : α} {C : G.Walk x x} {D : G.Walk y y}
    {c : G.TwoEdgeColoring} (hC : C.IsAlternatingCycle c) (hD : D.IsAlternatingCycle c)
    {s : ℤ} (hs : Even s) (hshift : ∀ t : ℤ, D.cycVert t = C.cycVert (s + t)) (b : Bool) :
    D.cycleHalf b = C.cycleHalf b := by
  cases b
  · ext z
    simp only [cycleHalf_false, mem_oddSubscriptSet_iff_cycVert hD,
      mem_oddSubscriptSet_iff_cycVert hC, hshift]
    exact ⟨fun ⟨t, ht, hz⟩ ↦ ⟨s + t, hs.add ht, hz⟩,
      fun ⟨t, ht, hz⟩ ↦ ⟨t - s, ht.sub hs, by rwa [show s + (t - s) = t by omega]⟩⟩
  · ext z
    simp only [cycleHalf_true, mem_evenSubscriptSet_iff_cycVert hD,
      mem_evenSubscriptSet_iff_cycVert hC, hshift]
    exact ⟨fun ⟨t, ht, hz⟩ ↦ ⟨s + t, hs.add_odd ht, hz⟩,
      fun ⟨t, ht, hz⟩ ↦ ⟨t - s, Odd.sub_even ht hs, by rwa [show s + (t - s) = t by omega]⟩⟩

private lemma cycleHalf_eq_of_shift_odd {x y : α} {C : G.Walk x x} {D : G.Walk y y}
    {c : G.TwoEdgeColoring} (hC : C.IsAlternatingCycle c) (hD : D.IsAlternatingCycle c)
    {s : ℤ} (hs : Odd s) (hshift : ∀ t : ℤ, D.cycVert t = C.cycVert (s + t)) (b : Bool) :
    D.cycleHalf b = C.cycleHalf (!b) := by
  cases b
  · ext z
    simp only [cycleHalf_false, Bool.not_false, cycleHalf_true,
      mem_oddSubscriptSet_iff_cycVert hD, mem_evenSubscriptSet_iff_cycVert hC, hshift]
    exact ⟨fun ⟨t, ht, hz⟩ ↦ ⟨s + t, hs.add_even ht, hz⟩,
      fun ⟨t, ht, hz⟩ ↦ ⟨t - s, ht.sub_odd hs, by rwa [show s + (t - s) = t by omega]⟩⟩
  · ext z
    simp only [cycleHalf_true, Bool.not_true, cycleHalf_false,
      mem_evenSubscriptSet_iff_cycVert hD, mem_oddSubscriptSet_iff_cycVert hC, hshift]
    exact ⟨fun ⟨t, ht, hz⟩ ↦ ⟨s + t, hs.add_odd ht, hz⟩,
      fun ⟨t, ht, hz⟩ ↦ ⟨t - s, Even.sub_odd ht hs, by rwa [show s + (t - s) = t by omega]⟩⟩

private lemma exists_spanningPath_zero {x : α} {C : G.Walk x x} {c : G.TwoEdgeColoring}
    (hC : C.IsAlternatingCycle c) :
    ∃ (u v : α) (S : G.Walk u v) (hp : ¬ S.Nil),
      u ∈ C.oddSubscriptSet ∧ v ∈ C.evenSubscriptSet ∧
        S.IsAlternatingPath c ∧ S.vertexSet = C.vertexSet ∧
        S.firstColor c hp = C.firstColor c hC.isCycle.not_nil ∧
        S.lastColor c hp = C.firstColor c hC.isCycle.not_nil := by
  have h2 : 2 ≤ C.length := hC.two_le_length
  obtain ⟨r, hr⟩ := hC.even_length
  let m : ℕ := C.length - 1
  let γ₀ : EdgeColor := C.firstColor c hC.isCycle.not_nil
  let w : Fin (m + 1) → α := fun i ↦ C.cycVert (i.val : ℤ)
  let f : Fin m → β := fun i ↦ C.cycEdge hC.isCycle.not_nil (i.val : ℤ)
  have hw_inj : Function.Injective w := fun i j hij ↦
    Fin.ext (C.cycVert_add_nat_inj hC.isCycle 0 (by omega) (by omega) (by simpa [w] using hij))
  have hlink : ∀ i : Fin m, G.IsLink (f i) (w i.castSucc) (w i.succ) := fun i ↦ by
    simpa [w, f, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using
      C.isLink_cycEdge hC.isCycle.not_nil (i.val : ℤ)
  have hcol : ∀ i : Fin m,
      c ⟨f i, (hlink i).edge_mem⟩ = if Even i.val then γ₀ else γ₀.flip := fun i ↦ by
    have heq : (⟨f i, (hlink i).edge_mem⟩ : E(G)) =
        ⟨C.cycEdge hC.isCycle.not_nil (i.val : ℤ),
          (C.isLink_cycEdge hC.isCycle.not_nil (i.val : ℤ)).edge_mem⟩ := Subtype.ext rfl
    rw [heq, C.color_cycEdge hC (i.val : ℤ)]
    simp [Int.even_natCast, γ₀]
  obtain ⟨S, hp, hS_ap, _, hS_vset, hS_fc, hS_lc⟩ :=
    exists_isAlternatingPath_of_fin (by omega : 1 ≤ m) γ₀ w hw_inj f hlink hcol
  have hu : w 0 ∈ C.oddSubscriptSet :=
    (C.mem_oddSubscriptSet_iff_cycVert hC _).mpr ⟨0, Even.zero, rfl⟩
  have hv : w (Fin.last m) ∈ C.evenSubscriptSet :=
    (C.mem_evenSubscriptSet_iff_cycVert hC _).mpr ⟨(m : ℤ), ⟨r - 1, by omega⟩, rfl⟩
  have hvset : S.vertexSet = C.vertexSet := by
    rw [hS_vset, ← C.range_cycVert_eq_vertexSet]
    ext z
    simp only [Set.mem_range]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨(i.val : ℤ), hi⟩, fun ⟨t, ht⟩ ↦ ?_⟩
    let k : ℕ := (t % (C.length : ℤ)).toNat
    have hk_lt : k < m + 1 := by
      have := Int.emod_lt_of_pos t (show (0 : ℤ) < C.length by omega)
      have := Int.emod_nonneg t (show (C.length : ℤ) ≠ 0 by omega)
      omega
    have hk_mod : (k : ℤ) = t % (C.length : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    exact ⟨⟨k, hk_lt⟩, by dsimp [w]; rw [hk_mod, C.cycVert_emod, ht]⟩
  have hm_ev : Even (m - 1) := ⟨r - 1, by omega⟩
  simp only [hm_ev, ↓reduceIte] at hS_lc
  exact ⟨w 0, w (Fin.last m), S, hp, hu, hv, hS_ap, hvset, hS_fc, hS_lc⟩

/-- Every alternating cycle `C` admits a spanning alternating path from `C.cycleHalf b` to
`C.cycleHalf (!b)` whose first and last edges both have any prescribed color `δ`. -/
theorem IsAlternatingCycle.exists_spanningPath_cycleHalf {x : α} {C : G.Walk x x}
    {c : G.TwoEdgeColoring} (hC : C.IsAlternatingCycle c) (b : Bool) (δ : EdgeColor) :
    ∃ (u v : α) (S : G.Walk u v) (hp : ¬ S.Nil),
      u ∈ C.cycleHalf b ∧ v ∈ C.cycleHalf (!b) ∧
        S.IsAlternatingPath c ∧ S.vertexSet = C.vertexSet ∧
        S.firstColor c hp = δ ∧ S.lastColor c hp = δ := by
  let γ₀ : EdgeColor := C.firstColor c hC.isCycle.not_nil
  have hbase : ∃ (u v : α) (S : G.Walk u v) (hp : ¬ S.Nil),
      u ∈ C.oddSubscriptSet ∧ v ∈ C.evenSubscriptSet ∧
        S.IsAlternatingPath c ∧ S.vertexSet = C.vertexSet ∧
        S.firstColor c hp = δ ∧ S.lastColor c hp = δ := by
    rcases EdgeColor.eq_or_eq_flip δ γ₀ with rfl | hflip
    · exact exists_spanningPath_zero hC
    · obtain ⟨R, hR, _, hR_vset, hR_cycV, hR_cycE⟩ := hC.exists_rotate 1
      have hR_fc : R.firstColor c hR.isCycle.not_nil = δ := by
        have hc0 := R.color_cycEdge hR 0
        simp only [Even.zero, ↓reduceIte] at hc0
        have heq : (⟨R.cycEdge hR.isCycle.not_nil 0,
            (R.isLink_cycEdge hR.isCycle.not_nil 0).edge_mem⟩ : E(G)) =
            ⟨C.cycEdge hC.isCycle.not_nil 1,
              (C.isLink_cycEdge hC.isCycle.not_nil 1).edge_mem⟩ :=
          Subtype.ext (by simpa using hR_cycE 0)
        have hc1 := C.color_cycEdge hC 1
        simp only [show ¬ Even (1 : ℤ) by decide, ↓reduceIte] at hc1
        rw [← hc0, heq, hc1, hflip]
      obtain ⟨u, v, S, hp, hu, hv, hS_ap, hS_vset, hS_fc, hS_lc⟩ := exists_spanningPath_zero hR
      have huC : u ∈ C.evenSubscriptSet := by
        have h := cycleHalf_eq_of_shift_odd hC hR odd_one hR_cycV false
        simp only [cycleHalf_false, Bool.not_false, cycleHalf_true] at h
        exact h ▸ hu
      have hvC : v ∈ C.oddSubscriptSet := by
        have h := cycleHalf_eq_of_shift_odd hC hR odd_one hR_cycV true
        simp only [cycleHalf_true, Bool.not_true, cycleHalf_false] at h
        exact h ▸ hv
      have hpr : ¬ S.reverse.Nil := by simpa [← Walk.length_eq_zero_iff] using hp
      exact ⟨v, u, S.reverse, hpr, hvC, huC, (Walk.isAlternatingPath_reverse S c).mpr hS_ap,
        (Walk.vertexSet_reverse S).trans (hS_vset.trans hR_vset),
        (Walk.firstColor_reverse hp hpr c).trans (hS_lc.trans hR_fc),
        (Walk.lastColor_reverse hp hpr c).trans (hS_fc.trans hR_fc)⟩
  obtain ⟨u, v, S, hp, hu, hv, hS_ap, hS_vset, hS_fc, hS_lc⟩ := hbase
  cases b
  · exact ⟨u, v, S, hp, hu, hv, hS_ap, hS_vset, hS_fc, hS_lc⟩
  · have hpr : ¬ S.reverse.Nil := by simpa [← Walk.length_eq_zero_iff] using hp
    exact ⟨v, u, S.reverse, hpr, hv, hu, (Walk.isAlternatingPath_reverse S c).mpr hS_ap,
      (Walk.vertexSet_reverse S).trans hS_vset,
      (Walk.firstColor_reverse hp hpr c).trans hS_lc,
      (Walk.lastColor_reverse hp hpr c).trans hS_fc⟩

private lemma exists_spanningPath_of_oddSubscript_flip_chord {x : α} {C : G.Walk x x}
    {c : G.TwoEdgeColoring} (hC : C.IsAlternatingCycle c) {u v : α}
    (hu : u ∈ C.oddSubscriptSet) (hv : v ∈ C.oddSubscriptSet) (huv : u ≠ v)
    {e_ch : β} (he_ch : G.IsLink e_ch u v)
    (hc_ch : c ⟨e_ch, he_ch.edge_mem⟩ = (C.firstColor c hC.isCycle.not_nil).flip) :
    ∃ (w₁ w₂ : α) (S : G.Walk w₁ w₂) (hp : ¬ S.Nil),
      w₁ ∈ C.evenSubscriptSet ∧ w₂ ∈ C.evenSubscriptSet ∧
        S.IsAlternatingPath c ∧ S.vertexSet = C.vertexSet ∧
        S.firstColor c hp = C.firstColor c hC.isCycle.not_nil ∧
        S.lastColor c hp = C.firstColor c hC.isCycle.not_nil := by
  let γ₀ : EdgeColor := C.firstColor c hC.isCycle.not_nil
  obtain ⟨i, hi_ev, rfl⟩ := (C.mem_oddSubscriptSet_iff_cycVert hC u).mp hu
  obtain ⟨D, hD, hD_len, hD_vset, hD_cycV, hD_cycE⟩ := hC.exists_rotate i
  have hD_odd : D.oddSubscriptSet = C.oddSubscriptSet :=
    cycleHalf_eq_of_shift_even hC hD hi_ev hD_cycV false
  have hD_even : D.evenSubscriptSet = C.evenSubscriptSet :=
    cycleHalf_eq_of_shift_even hC hD hi_ev hD_cycV true
  have hD_fc : D.firstColor c hD.isCycle.not_nil = γ₀ := by
    have hc0 := D.color_cycEdge hD 0
    simp only [Even.zero, ↓reduceIte] at hc0
    have heq : (⟨D.cycEdge hD.isCycle.not_nil 0,
        (D.isLink_cycEdge hD.isCycle.not_nil 0).edge_mem⟩ : E(G)) =
        ⟨C.cycEdge hC.isCycle.not_nil i,
          (C.isLink_cycEdge hC.isCycle.not_nil i).edge_mem⟩ :=
      Subtype.ext (by simpa using hD_cycE 0)
    rw [← hc0, heq, C.color_cycEdge hC i]
    simp [hi_ev, γ₀]
  have hvD : v ∈ D.oddSubscriptSet := hD_odd.symm ▸ hv
  obtain ⟨⟨k, hk_dl⟩, hk_ev, hk_eq⟩ := (D.mem_oddSubscriptSet_iff v).mp hvD
  change Even k at hk_ev
  have hdl_len : D.support.dropLast.length = D.length := by
    have := hD.two_le_length
    rw [List.length_dropLast, Walk.length_support]
    omega
  have hk_lt : k < D.length := hdl_len ▸ hk_dl
  have hDk : D.cycVert (k : ℤ) = v := by
    rw [D.cycVert_natCast hk_lt, ← hk_eq]
    exact (List.getElem_dropLast (xs := D.support) (i := k) hk_dl).symm
  have hD0 : D.cycVert 0 = C.cycVert i := by simp
  have hk_pos : 2 ≤ k := by
    obtain ⟨s, hs⟩ := hk_ev
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · exfalso
      have hk0 : (k : ℤ) = 0 := by omega
      rw [hk0, hD0] at hDk
      exact huv hDk
    · omega
  obtain ⟨r_half, hr_half⟩ := hD.even_length
  obtain ⟨s_half, hs_half⟩ := hk_ev
  let m : ℕ := D.length - 1
  have hm : m = D.length - 1 := rfl
  let idx : ℕ → ℕ := fun t ↦ if t < k then k - 1 - t else t
  let w : Fin (m + 1) → α := fun t ↦ D.cycVert (idx t.val : ℤ)
  have hw_inj : Function.Injective w := by
    intro a b hab
    have ha_lt : a.val < m + 1 := a.isLt
    have hb_lt : b.val < m + 1 := b.isLt
    have hidx := D.cycVert_add_nat_inj hD.isCycle 0 (a := idx a.val) (b := idx b.val)
      (by change (if a.val < k then k - 1 - a.val else a.val) < D.length; split_ifs <;> omega)
      (by change (if b.val < k then k - 1 - b.val else b.val) < D.length; split_ifs <;> omega)
      (by simpa [w] using hab)
    change (if a.val < k then k - 1 - a.val else a.val) =
        (if b.val < k then k - 1 - b.val else b.val) at hidx
    split_ifs at hidx <;> exact Fin.ext (by omega)
  let f : Fin m → β := fun t ↦
    if t.val + 1 < k then D.cycEdge hD.isCycle.not_nil (k - 2 - t.val : ℕ)
    else if t.val + 1 = k then e_ch
    else D.cycEdge hD.isCycle.not_nil (t.val : ℤ)
  have hlink : ∀ t : Fin m, G.IsLink (f t) (w t.castSucc) (w t.succ) := fun t ↦ by
    dsimp only [f, w, idx, Fin.val_castSucc, Fin.val_succ]
    by_cases ht1 : t.val + 1 < k
    · simp only [ht1, show t.val < k by omega, ↓reduceIte]
      have hl := (D.isLink_cycEdge hD.isCycle.not_nil (k - 2 - t.val : ℕ)).symm
      have h1 : ((k - 2 - t.val : ℕ) : ℤ) + 1 = ((k - 1 - t.val : ℕ) : ℤ) := by omega
      have h2 : k - 1 - (t.val + 1) = k - 2 - t.val := by omega
      rw [h1] at hl
      rw [h2]
      exact hl
    · by_cases ht2 : t.val + 1 = k
      · simp only [ht2, show t.val < k by omega, lt_self_iff_false, ↓reduceIte]
        have h0 : k - 1 - t.val = 0 := by omega
        rw [h0]
        simpa [hD0, hDk] using he_ch
      · simp only [ht1, ht2, show ¬ t.val < k by omega, ↓reduceIte]
        simpa [Nat.cast_add, Nat.cast_one] using D.isLink_cycEdge hD.isCycle.not_nil (t.val : ℤ)
  have hcol : ∀ t : Fin m,
      c ⟨f t, (hlink t).edge_mem⟩ = if Even t.val then γ₀ else γ₀.flip := fun t ↦ by
    by_cases ht1 : t.val + 1 < k
    · have heq : (⟨f t, (hlink t).edge_mem⟩ : E(G)) =
          ⟨D.cycEdge hD.isCycle.not_nil (k - 2 - t.val : ℕ),
            (D.isLink_cycEdge hD.isCycle.not_nil (k - 2 - t.val : ℕ)).edge_mem⟩ :=
        Subtype.ext (by simp [f, ht1])
      have hev_iff : Even ((k - 2 - t.val : ℕ) : ℤ) ↔ Even t.val := by
        rw [Int.even_natCast]
        exact ⟨fun ⟨q, hq⟩ ↦ ⟨s_half - 1 - q, by omega⟩,
          fun ⟨q, hq⟩ ↦ ⟨s_half - 1 - q, by omega⟩⟩
      rw [heq, D.color_cycEdge hD _, hD_fc]
      simp [hev_iff]
    · by_cases ht2 : t.val + 1 = k
      · have heq : (⟨f t, (hlink t).edge_mem⟩ : E(G)) = ⟨e_ch, he_ch.edge_mem⟩ :=
          Subtype.ext (by simp [f, ht2])
        have hnev : ¬ Even t.val := fun ⟨q, hq⟩ ↦ by omega
        simp [heq, hc_ch, hnev, γ₀]
      · have heq : (⟨f t, (hlink t).edge_mem⟩ : E(G)) =
            ⟨D.cycEdge hD.isCycle.not_nil (t.val : ℤ),
              (D.isLink_cycEdge hD.isCycle.not_nil (t.val : ℤ)).edge_mem⟩ :=
          Subtype.ext (by simp [f, ht1, ht2])
        rw [heq, D.color_cycEdge hD _, hD_fc]
        simp [Int.even_natCast]
  obtain ⟨S, hp, hS_ap, _, hS_vset, hS_fc, hS_lc⟩ :=
    exists_isAlternatingPath_of_fin (by omega : 1 ≤ m) γ₀ w hw_inj f hlink hcol
  have hw0_mem : w 0 ∈ C.evenSubscriptSet := by
    rw [← hD_even, D.mem_evenSubscriptSet_iff_cycVert hD]
    exact ⟨((k - 1 : ℕ) : ℤ), ⟨s_half - 1, by omega⟩, by simp [w, idx, show 0 < k by omega]⟩
  have hwl_mem : w (Fin.last m) ∈ C.evenSubscriptSet := by
    rw [← hD_even, D.mem_evenSubscriptSet_iff_cycVert hD]
    exact ⟨(m : ℤ), ⟨r_half - 1, by omega⟩,
      by simp [w, idx, Fin.last, show ¬ m < k by omega]⟩
  have hvset : S.vertexSet = C.vertexSet := by
    rw [hS_vset, ← hD_vset, ← D.range_cycVert_eq_vertexSet]
    ext z
    simp only [Set.mem_range]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨(idx j.val : ℤ), hj⟩, fun ⟨t, ht⟩ ↦ ?_⟩
    let q : ℕ := (t % (D.length : ℤ)).toNat
    have hq_lt : q < m + 1 := by
      have := Int.emod_lt_of_pos t (show (0 : ℤ) < D.length by omega)
      have := Int.emod_nonneg t (show (D.length : ℤ) ≠ 0 by omega)
      omega
    have hq_mod : (q : ℤ) = t % (D.length : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    by_cases hqk : q < k
    · refine ⟨⟨k - 1 - q, by omega⟩, ?_⟩
      simp only [w, idx, show k - 1 - q < k by omega, ↓reduceIte,
        show k - 1 - (k - 1 - q) = q by omega]
      rw [hq_mod, D.cycVert_emod, ht]
    · refine ⟨⟨q, hq_lt⟩, ?_⟩
      simp only [w, idx, hqk, ↓reduceIte]
      rw [hq_mod, D.cycVert_emod, ht]
  have hm_ev : Even (m - 1) := ⟨r_half - 1, by omega⟩
  simp only [hm_ev, ↓reduceIte] at hS_lc
  exact ⟨w 0, w (Fin.last m), S, hp, hw0_mem, hwl_mem, hS_ap, hvset, hS_fc, hS_lc⟩

/-- Given an alternating cycle `C` and an edge `e_ch` of color `δ` joining two distinct vertices
`u ≠ v` in `C.cycleHalf b`, rerouting `C` through `e_ch` yields a spanning alternating path of `C`
whose endpoints both lie in `C.cycleHalf (!b)` and whose first and last edges both have color
`δ.flip`. -/
theorem IsAlternatingCycle.exists_spanningPath_of_cycleHalf_chord {x : α} {C : G.Walk x x}
    {c : G.TwoEdgeColoring} (hC : C.IsAlternatingCycle c) (b : Bool) {u v : α}
    (hu : u ∈ C.cycleHalf b) (hv : v ∈ C.cycleHalf b) (huv : u ≠ v)
    {e_ch : β} (he_ch : G.IsLink e_ch u v) :
    ∃ (w₁ w₂ : α) (S : G.Walk w₁ w₂) (hp : ¬ S.Nil),
      w₁ ∈ C.cycleHalf (!b) ∧ w₂ ∈ C.cycleHalf (!b) ∧
        S.IsAlternatingPath c ∧ S.vertexSet = C.vertexSet ∧
        S.firstColor c hp = (c ⟨e_ch, he_ch.edge_mem⟩).flip ∧
        S.lastColor c hp = (c ⟨e_ch, he_ch.edge_mem⟩).flip := by
  let δ : EdgeColor := c ⟨e_ch, he_ch.edge_mem⟩
  have hodd_case : ∀ {y : α} {D : G.Walk y y} (hD : D.IsAlternatingCycle c),
      u ∈ D.oddSubscriptSet → v ∈ D.oddSubscriptSet →
      ∃ (w₁ w₂ : α) (S : G.Walk w₁ w₂) (hp : ¬ S.Nil),
        w₁ ∈ D.evenSubscriptSet ∧ w₂ ∈ D.evenSubscriptSet ∧
          S.IsAlternatingPath c ∧ S.vertexSet = D.vertexSet ∧
          S.firstColor c hp = δ.flip ∧ S.lastColor c hp = δ.flip := by
    intro y D hD huD hvD
    let γD : EdgeColor := D.firstColor c hD.isCycle.not_nil
    rcases EdgeColor.eq_or_eq_flip δ γD.flip with hfl | heq
    · obtain ⟨w₁, w₂, S, hp, hw₁, hw₂, hS_ap, hS_vset, hS_fc, hS_lc⟩ :=
        exists_spanningPath_of_oddSubscript_flip_chord hD huD hvD huv he_ch hfl
      have hγ : γD = δ.flip := by rw [hfl, EdgeColor.flip_flip]
      exact ⟨w₁, w₂, S, hp, hw₁, hw₂, hS_ap, hS_vset, hS_fc.trans hγ, hS_lc.trans hγ⟩
    · have hDr : D.reverse.IsAlternatingCycle c := (Walk.isAlternatingCycle_reverse D c).mpr hD
      have hDr_fc : D.reverse.firstColor c hDr.isCycle.not_nil = γD.flip := by
        have hc0 := D.reverse.color_cycEdge hDr 0
        simp only [Even.zero, ↓reduceIte] at hc0
        have heq_e : (⟨D.reverse.cycEdge hDr.isCycle.not_nil 0,
            (D.reverse.isLink_cycEdge hDr.isCycle.not_nil 0).edge_mem⟩ : E(G)) =
            ⟨D.cycEdge hD.isCycle.not_nil (-1),
              (D.isLink_cycEdge hD.isCycle.not_nil (-1)).edge_mem⟩ :=
          Subtype.ext (by simpa using D.cycEdge_reverse hD.isCycle.not_nil hDr.isCycle.not_nil 0)
        have hc1 := D.color_cycEdge hD (-1)
        simp only [show ¬ Even (-1 : ℤ) by decide, ↓reduceIte] at hc1
        rw [← hc0, heq_e, hc1]
      have huDr : u ∈ D.reverse.oddSubscriptSet := (D.oddSubscriptSet_reverse hD).symm ▸ huD
      have hvDr : v ∈ D.reverse.oddSubscriptSet := (D.oddSubscriptSet_reverse hD).symm ▸ hvD
      have hc_rev : c ⟨e_ch, he_ch.edge_mem⟩ = (D.reverse.firstColor c hDr.isCycle.not_nil).flip :=
        heq.trans (congrArg EdgeColor.flip hDr_fc.symm)
      obtain ⟨w₁, w₂, S, hp, hw₁, hw₂, hS_ap, hS_vset, hS_fc, hS_lc⟩ :=
        exists_spanningPath_of_oddSubscript_flip_chord hDr huDr hvDr huv he_ch hc_rev
      have hγ : D.reverse.firstColor c hDr.isCycle.not_nil = δ.flip := by
        rw [hDr_fc, show δ = γD by simpa using heq]
      exact ⟨w₁, w₂, S, hp, D.evenSubscriptSet_reverse hD ▸ hw₁,
        D.evenSubscriptSet_reverse hD ▸ hw₂, hS_ap, hS_vset.trans (Walk.vertexSet_reverse D),
        hS_fc.trans hγ, hS_lc.trans hγ⟩
  cases b
  · exact hodd_case hC hu hv
  · obtain ⟨R, hR, _, hR_vset, hR_cycV, _⟩ := hC.exists_rotate 1
    have hR_odd : R.oddSubscriptSet = C.evenSubscriptSet :=
      cycleHalf_eq_of_shift_odd hC hR odd_one hR_cycV false
    have hR_even : R.evenSubscriptSet = C.oddSubscriptSet :=
      cycleHalf_eq_of_shift_odd hC hR odd_one hR_cycV true
    obtain ⟨w₁, w₂, S, hp, hw₁, hw₂, hS_ap, hS_vset, hS_fc, hS_lc⟩ :=
      hodd_case hR (hR_odd.symm ▸ hu) (hR_odd.symm ▸ hv)
    simp only [Bool.not_true, cycleHalf_false]
    exact ⟨w₁, w₂, S, hp, hR_even ▸ hw₁, hR_even ▸ hw₂, hS_ap, hS_vset.trans hR_vset,
      hS_fc, hS_lc⟩

end CycleHalves

end Walk

/-! ### Cyclic path-ring cycle merger and factor-size reduction -/

section PathRingMerge

private lemma pathRingChain_succ_next {r m : ℕ} (hr : 0 < r) (hm : m + 1 ≤ r) :
    (⟨((⟨(r - (m + 1)) % r, Nat.mod_lt _ hr⟩ : Fin r).val + 1) % r, Nat.mod_lt _ hr⟩ : Fin r) =
      ⟨(r - m) % r, Nat.mod_lt _ hr⟩ := by
  ext
  simp [Nat.mod_eq_of_lt (by omega : r - (m + 1) < r)]
  congr 1
  omega

private lemma flatMap_range_succ_shift {α : Type*} {r m : ℕ} (hr : 0 < r) (hm : m + 1 ≤ r)
    (F : Fin r → List α) :
    F ⟨(r - (m + 1)) % r, Nat.mod_lt _ hr⟩ ++
      (List.range m).flatMap (fun j ↦ F ⟨(r - m + j) % r, Nat.mod_lt _ hr⟩) =
      (List.range (m + 1)).flatMap (fun j ↦ F ⟨(r - (m + 1) + j) % r, Nat.mod_lt _ hr⟩) := by
  conv_rhs =>
    rw [List.flatMap_def, List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.map_map]
  rw [List.flatMap_def, add_zero]
  congr 1
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply, Nat.succ_eq_add_one]
  have hidx : (⟨(r - (m + 1) + (j + 1)) % r, Nat.mod_lt _ hr⟩ : Fin r) =
      ⟨(r - m + j) % r, Nat.mod_lt _ hr⟩ := by
    ext
    dsimp
    congr 1
    omega
  rw [hidx]

private def pathRingChain {α : Type u} {β : Type v} {G : Graph α β} {r : ℕ} (hr : 0 < r)
    (a b : Fin r → α) (S : ∀ t : Fin r, G.Walk (a t) (b t)) (g : Fin r → β)
    (hg : ∀ t : Fin r, G.IsLink (g t) (b t) (a ⟨(t.val + 1) % r, Nat.mod_lt _ hr⟩)) :
    ∀ m : ℕ, m ≤ r → G.Walk (a ⟨(r - m) % r, Nat.mod_lt _ hr⟩) (a ⟨0, hr⟩)
  | 0, _ =>
      have h0 : (⟨(r - 0) % r, Nat.mod_lt _ hr⟩ : Fin r) = ⟨0, hr⟩ := Fin.ext (by simp)
      Walk.nil.copy (congrArg a h0.symm) rfl
  | m + 1, hm =>
      let t : Fin r := ⟨(r - (m + 1)) % r, Nat.mod_lt _ hr⟩
      let seg : G.Walk (a t) (a ⟨(r - m) % r, Nat.mod_lt _ hr⟩) :=
        (S t).append ((congrArg a (pathRingChain_succ_next hr hm)) ▸ hg t).toWalk
      seg.append (pathRingChain hr a b S g hg m (by omega))

private lemma support_append_toWalk {α : Type u} {β : Type v} {G : Graph α β}
    {x y z : α} (p : G.Walk x y) {e : β} (h : G.IsLink e y z) :
    (p.append h.toWalk).support = p.support ++ [z] := by
  rw [Walk.support_append, h.toWalk_eq_cons]
  simp

private lemma support_pathRingChain {α : Type u} {β : Type v} {G : Graph α β} {r : ℕ} (hr : 0 < r)
    (a b : Fin r → α) (S : ∀ t : Fin r, G.Walk (a t) (b t)) (g : Fin r → β)
    (hg : ∀ t : Fin r, G.IsLink (g t) (b t) (a ⟨(t.val + 1) % r, Nat.mod_lt _ hr⟩))
    (m : ℕ) (hm : m ≤ r) :
    (pathRingChain hr a b S g hg m hm).support =
      ((List.range m).flatMap fun j ↦ (S ⟨(r - m + j) % r, Nat.mod_lt _ hr⟩).support) ++
        [a ⟨0, hr⟩] := by
  induction m with
  | zero => simp [pathRingChain]
  | succ m ih =>
      let t : Fin r := ⟨(r - (m + 1)) % r, Nat.mod_lt _ hr⟩
      let hgt := (congrArg a (pathRingChain_succ_next hr hm)) ▸ hg t
      let rest := pathRingChain hr a b S g hg m (by omega)
      change (((S t).append hgt.toWalk).append rest).support = _
      rw [Walk.support_append, support_append_toWalk (S t) hgt,
        List.append_assoc, List.singleton_append, rest.cons_tail_support, ih,
        ← List.append_assoc]
      exact congrArg (· ++ [a ⟨0, hr⟩])
        (flatMap_range_succ_shift hr hm fun u ↦ (S u).support)

private lemma edges_pathRingChain {α : Type u} {β : Type v} {G : Graph α β} {r : ℕ} (hr : 0 < r)
    (a b : Fin r → α) (S : ∀ t : Fin r, G.Walk (a t) (b t)) (g : Fin r → β)
    (hg : ∀ t : Fin r, G.IsLink (g t) (b t) (a ⟨(t.val + 1) % r, Nat.mod_lt _ hr⟩))
    (m : ℕ) (hm : m ≤ r) :
    (pathRingChain hr a b S g hg m hm).edges =
      (List.range m).flatMap fun j ↦
        (S ⟨(r - m + j) % r, Nat.mod_lt _ hr⟩).edges ++ [g ⟨(r - m + j) % r, Nat.mod_lt _ hr⟩] := by
  induction m with
  | zero => simp [pathRingChain]
  | succ m ih =>
      let t : Fin r := ⟨(r - (m + 1)) % r, Nat.mod_lt _ hr⟩
      let hgt := (congrArg a (pathRingChain_succ_next hr hm)) ▸ hg t
      let rest := pathRingChain hr a b S g hg m (by omega)
      change (((S t).append hgt.toWalk).append rest).edges = _
      have hto : hgt.toWalk.edges = [g t] := by
        rw [IsLink.toWalk_eq_cons]
        simp
      rw [Walk.edges_append, Walk.edges_append, hto, ih]
      exact flatMap_range_succ_shift hr hm fun u ↦ (S u).edges ++ [g u]

private lemma alt_pathRingChain {α : Type u} {β : Type v} {G : Graph α β}
    {c : G.TwoEdgeColoring} {r : ℕ} (hr : 0 < r) {γ : EdgeColor}
    (a b : Fin r → α) (S : ∀ t : Fin r, G.Walk (a t) (b t))
    (hp : ∀ t : Fin r, ¬ (S t).Nil)
    (halt : ∀ t : Fin r, (S t).IsAlternating c)
    (hfc : ∀ t : Fin r, (S t).firstColor c (hp t) = γ)
    (hlc : ∀ t : Fin r, (S t).lastColor c (hp t) = γ)
    (g : Fin r → β)
    (hg : ∀ t : Fin r, G.IsLink (g t) (b t) (a ⟨(t.val + 1) % r, Nat.mod_lt _ hr⟩))
    (hgc : ∀ t : Fin r, c ⟨g t, (hg t).edge_mem⟩ = γ.flip)
    (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ r) :
    ∃ hne : ¬ (pathRingChain hr a b S g hg m hm).Nil,
      (pathRingChain hr a b S g hg m hm).IsAlternating c ∧
        (pathRingChain hr a b S g hg m hm).firstColor c hne = γ ∧
        (pathRingChain hr a b S g hg m hm).lastColor c hne = γ.flip := by
  induction m with
  | zero => omega
  | succ m ih =>
      simp only [pathRingChain]
      let t : Fin r := ⟨(r - (m + 1)) % r, Nat.mod_lt _ hr⟩
      let hgt := (congrArg a (pathRingChain_succ_next hr hm)) ▸ hg t
      have hc_gt : c ⟨g t, hgt.edge_mem⟩ = γ.flip := by
        have heq : (⟨g t, hgt.edge_mem⟩ : E(G)) = ⟨g t, (hg t).edge_mem⟩ := Subtype.ext rfl
        rw [heq, hgc t]
      have hto_ne : ¬ hgt.toWalk.Nil := by rw [hgt.toWalk_eq_cons]; exact Walk.not_nil_cons
      let seg := (S t).append hgt.toWalk
      have hseg_ne : ¬ seg.Nil := fun h ↦ by
        have := Walk.length_eq_zero_iff.mpr h
        rw [Walk.length_append] at this
        exact hp t (Walk.length_eq_zero_iff.mp (by omega))
      have hseg_alt : seg.IsAlternating c := by
        refine (halt t).append (Walk.isAlternating_toWalk hgt c) fun hp0 hq0 ↦ ?_
        rw [hlc t, Walk.firstColor_toWalk hgt c, hc_gt]
        exact EdgeColor.self_ne_flip γ
      have hseg_fc : seg.firstColor c hseg_ne = γ :=
        (Walk.firstColor_append_left hgt.toWalk (hp t) hseg_ne c).trans (hfc t)
      have hseg_lc : seg.lastColor c hseg_ne = γ.flip :=
        (Walk.lastColor_append_right (S t) hto_ne hseg_ne c).trans
          ((Walk.lastColor_toWalk hgt c).trans hc_gt)
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · let rest := pathRingChain hr a b S g hg 0 (by omega)
        have hrest_nil : rest.Nil := by
          rw [← Walk.length_eq_zero_iff]
          simp [rest, pathRingChain]
        have hrest_alt : rest.IsAlternating c := by simp [rest, pathRingChain]
        have happ_ne : ¬ (seg.append rest).Nil := fun h ↦ by
          have := Walk.length_eq_zero_iff.mpr h
          rw [Walk.length_append] at this
          exact hseg_ne (Walk.length_eq_zero_iff.mp (by omega))
        refine ⟨happ_ne, ?_, ?_, ?_⟩
        · exact hseg_alt.append hrest_alt fun _ hq0 ↦ (hq0 hrest_nil).elim
        · exact (Walk.firstColor_append_left rest hseg_ne happ_ne c).trans hseg_fc
        · exact (Walk.lastColor_append_left hrest_nil hseg_ne happ_ne c).trans hseg_lc
      · obtain ⟨hrest_ne, hrest_alt, hrest_fc, hrest_lc⟩ := ih hm_pos (by omega)
        let rest := pathRingChain hr a b S g hg m (by omega)
        have happ_ne : ¬ (seg.append rest).Nil := fun h ↦ by
          have := Walk.length_eq_zero_iff.mpr h
          rw [Walk.length_append] at this
          exact hseg_ne (Walk.length_eq_zero_iff.mp (by omega))
        refine ⟨happ_ne, ?_, ?_, ?_⟩
        · refine hseg_alt.append hrest_alt fun hp0 hq0 ↦ ?_
          rw [hseg_lc, hrest_fc]
          exact EdgeColor.flip_ne_self γ
        · exact (Walk.firstColor_append_left rest hseg_ne happ_ne c).trans hseg_fc
        · exact (Walk.lastColor_append_right seg hrest_ne happ_ne c).trans hrest_lc

private lemma nodup_flatMap_range {α : Type u} (n : ℕ) (f : ℕ → List α)
    (hnd : ∀ i < n, (f i).Nodup)
    (hdj : ∀ i < n, ∀ j < n, i ≠ j → ∀ x ∈ f i, x ∉ f j) :
    ((List.range n).flatMap f).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.nodup_append]
      refine ⟨ih (fun i hi ↦ hnd i (by omega)) (fun i hi j hj hij ↦ hdj i (by omega) j (by omega)
        hij), hnd n (by omega), fun x hx y hy hxy ↦ ?_⟩
      subst hxy
      rw [List.mem_flatMap] at hx
      obtain ⟨i, hi, hxi⟩ := hx
      rw [List.mem_range] at hi
      exact hdj i (by omega) n (by omega) (by omega) x hxi hy

private lemma exists_isLink_mem_vertexSet_of_mem_edges {α : Type u} {β : Type v} {G : Graph α β}
    {u v : α} {p : G.Walk u v} {e : β} (he : e ∈ p.edges) :
    ∃ x ∈ p.vertexSet, ∃ y ∈ p.vertexSet, G.IsLink e x y := by
  induction p with
  | nil => simp at he
  | @cons a b c f hf q ih =>
      simp only [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨a, Walk.start_mem_vertexSet _, b,
          Walk.vertexSet_cons e hf q ▸ Set.mem_insert_of_mem _ q.start_mem_vertexSet, hf⟩
      · obtain ⟨x, hx, y, hy, hxy⟩ := ih he
        exact ⟨x, Walk.vertexSet_cons f hf q ▸ Set.mem_insert_of_mem _ hx,
          y, Walk.vertexSet_cons f hf q ▸ Set.mem_insert_of_mem _ hy, hxy⟩

private lemma ne_endpoints_of_isPath_of_not_nil {α : Type u} {β : Type v} {G : Graph α β}
    {u v : α} {p : G.Walk u v} (hp : p.IsPath) (hne : ¬ p.Nil) : u ≠ v := by
  rintro rfl
  cases p with
  | nil => exact hne Walk.Nil.nil
  | cons e h q =>
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 q.end_mem_support

/-- Concatenating `r ≥ 2` pairwise vertex-disjoint nonempty alternating paths `S t` whose first
and last edges all have color `γ` along `γ.flip`-colored cross-edges `g t` linking `b t` to
`a ((t + 1) mod r)` yields an alternating cycle spanning `⋃ t, (S t).vertexSet`. -/
theorem exists_isAlternatingCycle_of_pathRing {α : Type u} {β : Type v} {G : Graph α β}
    {c : G.TwoEdgeColoring} {r : ℕ} (hr : 2 ≤ r) (γ : EdgeColor)
    (a b : Fin r → α) (S : ∀ t : Fin r, G.Walk (a t) (b t))
    (hp : ∀ t : Fin r, ¬ (S t).Nil)
    (halt : ∀ t : Fin r, (S t).IsAlternatingPath c)
    (hdisj : ∀ s t : Fin r, s ≠ t → Disjoint (S s).vertexSet (S t).vertexSet)
    (hfc : ∀ t : Fin r, (S t).firstColor c (hp t) = γ)
    (hlc : ∀ t : Fin r, (S t).lastColor c (hp t) = γ)
    (g : Fin r → β)
    (hg : ∀ t : Fin r, G.IsLink (g t) (b t) (a ⟨(t.val + 1) % r, Nat.mod_lt _ (by omega)⟩))
    (hgc : ∀ t : Fin r, c ⟨g t, (hg t).edge_mem⟩ = γ.flip) :
    ∃ M : G.Walk (a ⟨0, by omega⟩) (a ⟨0, by omega⟩),
      M.IsAlternatingCycle c ∧ M.vertexSet = ⋃ t : Fin r, (S t).vertexSet := by
  have hr0 : 0 < r := by omega
  let C₀ := pathRingChain hr0 a b S g hg r le_rfl
  have hstart : (⟨(r - r) % r, Nat.mod_lt _ hr0⟩ : Fin r) = ⟨0, hr0⟩ := Fin.ext (by simp)
  let M : G.Walk (a ⟨0, hr0⟩) (a ⟨0, hr0⟩) := C₀.copy (congrArg a hstart) rfl
  obtain ⟨hC₀_ne, hC₀_alt, hC₀_fc, hC₀_lc⟩ :=
    alt_pathRingChain hr0 a b S hp (fun t ↦ (halt t).isAlternating) hfc hlc g hg hgc r
      (by omega) le_rfl
  have hM_ne : ¬ M.Nil := by simpa [M, C₀, ← Walk.length_eq_zero_iff] using hC₀_ne
  have hM_ne_nil : M ≠ .nil := fun h ↦ hM_ne (h ▸ Walk.Nil.nil)
  have hsup : M.support =
      ((List.range r).flatMap fun j ↦ (S ⟨j % r, Nat.mod_lt _ hr0⟩).support) ++ [a ⟨0, hr0⟩] := by
    have h0 := support_pathRingChain hr0 a b S g hg r le_rfl
    rw [show M.support = C₀.support from Walk.support_copy _ _ _, h0]
    congr 1
    rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro j _
    have hfin : (⟨(r - r + j) % r, Nat.mod_lt _ hr0⟩ : Fin r) = ⟨j % r, Nat.mod_lt _ hr0⟩ :=
      Fin.ext (by simp)
    rw [hfin]
  have hedges : M.edges =
      (List.range r).flatMap fun j ↦
        (S ⟨j % r, Nat.mod_lt _ hr0⟩).edges ++ [g ⟨j % r, Nat.mod_lt _ hr0⟩] := by
    have h0 := edges_pathRingChain hr0 a b S g hg r le_rfl
    rw [show M.edges = C₀.edges from Walk.edges_copy _ _ _, h0]
    rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro j _
    have hfin : (⟨(r - r + j) % r, Nat.mod_lt _ hr0⟩ : Fin r) = ⟨j % r, Nat.mod_lt _ hr0⟩ :=
      Fin.ext (by simp)
    rw [hfin]
  have hnxt_ne : ∀ t : Fin r, (⟨(t.val + 1) % r, Nat.mod_lt _ hr0⟩ : Fin r) ≠ t := by
    intro t heq
    have hval := congrArg Fin.val heq
    dsimp at hval
    rcases Nat.lt_or_ge (t.val + 1) r with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · rw [show t.val + 1 = r by omega, Nat.mod_self] at hval; omega
  have hg_not_in_S : ∀ s t : Fin r, g s ∉ (S t).edges := by
    intro s t hmem
    obtain ⟨u, hu, v, hv, huv⟩ := exists_isLink_mem_vertexSet_of_mem_edges hmem
    let snxt : Fin r := ⟨(s.val + 1) % r, Nat.mod_lt _ hr0⟩
    rcases (hg s).eq_and_eq_or_eq_and_eq huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · by_cases hst : s = t
      · subst hst
        exact Set.disjoint_left.mp (hdisj s snxt (hnxt_ne s).symm) hv (S snxt).start_mem_vertexSet
      · exact Set.disjoint_left.mp (hdisj s t hst) (S s).end_mem_vertexSet_self hu
    · by_cases hst : s = t
      · subst hst
        exact Set.disjoint_left.mp (hdisj s snxt (hnxt_ne s).symm) hu (S snxt).start_mem_vertexSet
      · exact Set.disjoint_left.mp (hdisj s t hst) (S s).end_mem_vertexSet_self hv
  have hedges_nodup : M.edges.Nodup := by
    rw [hedges]
    refine nodup_flatMap_range r _ (fun j hj ↦ ?_) (fun i hi j hj hij e hei hej ↦ ?_)
    · let t : Fin r := ⟨j % r, Nat.mod_lt _ hr0⟩
      rw [List.nodup_append]
      exact ⟨(Walk.isTrail_def (S t)).mp (halt t).isPath.isTrail, List.nodup_singleton _,
        fun e he d hd hed ↦ hg_not_in_S t t ((List.mem_singleton.mp hd).symm ▸ hed ▸ he)⟩
    · let s : Fin r := ⟨i % r, Nat.mod_lt _ hr0⟩
      let t : Fin r := ⟨j % r, Nat.mod_lt _ hr0⟩
      have hst : s ≠ t := fun h ↦ hij (by
        have hval := congrArg Fin.val h
        simpa [s, t, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hval)
      simp only [List.mem_append, List.mem_singleton] at hei hej
      rcases hei with hei | rfl <;> rcases hej with hej | hge_eq
      · obtain ⟨u, hu, _, _, huv⟩ := exists_isLink_mem_vertexSet_of_mem_edges hei
        obtain ⟨u', hu', v', hv', hu'v'⟩ := exists_isLink_mem_vertexSet_of_mem_edges hej
        rcases huv.eq_and_eq_or_eq_and_eq hu'v' with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Set.disjoint_left.mp (hdisj s t hst) hu hu'
        · exact Set.disjoint_left.mp (hdisj s t hst) hu hv'
      · exact hg_not_in_S t s (hge_eq ▸ hei)
      · exact hg_not_in_S s t hej
      · rcases (hg s).eq_and_eq_or_eq_and_eq (hge_eq ▸ hg t) with ⟨hb_eq, _⟩ | ⟨hba, hab⟩
        · exact Set.disjoint_left.mp (hdisj s t hst) (S s).end_mem_vertexSet_self
            (Set.mem_of_eq_of_mem hb_eq (S t).end_mem_vertexSet_self)
        · let tnxt : Fin r := ⟨(t.val + 1) % r, Nat.mod_lt _ hr0⟩
          have hs_eq : s = tnxt := by
            by_contra hne
            exact Set.disjoint_left.mp (hdisj s tnxt hne) (S s).end_mem_vertexSet_self
              (Set.mem_of_eq_of_mem hba (S tnxt).start_mem_vertexSet)
          have hba_s : b s = a s := hba.trans (congrArg a hs_eq.symm)
          exact ne_endpoints_of_isPath_of_not_nil (halt s).isPath (hp s) hba_s.symm
  have hdl_nodup : M.support.dropLast.Nodup := by
    have hdl_eq : M.support.dropLast =
        (List.range r).flatMap fun j ↦ (S ⟨j % r, Nat.mod_lt _ hr0⟩).support := by
      rw [hsup, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
      simp
    rw [hdl_eq]
    refine nodup_flatMap_range r _ (fun j _ ↦ (halt _).isPath.support_nodup)
      (fun i hi j hj hij x hxi hxj ↦ ?_)
    let s : Fin r := ⟨i % r, Nat.mod_lt _ hr0⟩
    let t : Fin r := ⟨j % r, Nat.mod_lt _ hr0⟩
    have hst : s ≠ t := fun h ↦ hij (by
      have hval := congrArg Fin.val h
      simpa [s, t, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hval)
    exact Set.disjoint_left.mp (hdisj s t hst) (((S s).mem_vertexSet_iff x).mpr hxi)
      (((S t).mem_vertexSet_iff x).mpr hxj)
  have htail_nodup : M.support.tail.Nodup :=
    (M.tail_support_perm_dropLast_support.nodup_iff).mpr hdl_nodup
  have hM_cyc : M.IsCycle := (Walk.isCycle_def M).mpr ⟨hM_ne_nil, hedges_nodup, htail_nodup⟩
  have hM_alt : M.IsAlternating c := (Walk.isAlternating_copy C₀ _ rfl c).mpr hC₀_alt
  have hM_wrap : ∀ h : ¬ M.Nil, M.firstColor c h ≠ M.lastColor c h := by
    intro h
    rw [Walk.firstColor_copy C₀ _ rfl hC₀_ne h c, Walk.lastColor_copy C₀ _ rfl hC₀_ne h c,
      hC₀_fc, hC₀_lc]
    exact EdgeColor.self_ne_flip γ
  have hM_vset : M.vertexSet = ⋃ t : Fin r, (S t).vertexSet := by
    ext z
    simp only [Walk.mem_vertexSet_iff, hsup, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_singleton, Set.mem_iUnion]
    constructor
    · rintro (⟨j, _, hz⟩ | rfl)
      · exact ⟨⟨j % r, Nat.mod_lt _ hr0⟩, hz⟩
      · exact ⟨⟨0, hr0⟩, (S ⟨0, hr0⟩).start_mem_support⟩
    · rintro ⟨t, hzt⟩
      have ht_fin : (⟨t.val % r, Nat.mod_lt _ hr0⟩ : Fin r) = t :=
        Fin.ext (Nat.mod_eq_of_lt t.isLt)
      exact Or.inl ⟨t.val, t.isLt, ht_fin.symm ▸ hzt⟩
  exact ⟨M, (Walk.isAlternatingCycle_def M c).mpr ⟨hM_cyc, hM_alt, hM_wrap⟩, hM_vset⟩

/-- Replacing `r ≥ 2` distinct cycles of an alternating cycle factor of size `k` by a single
alternating cycle `M` spanning their vertex sets yields an alternating cycle factor of strictly
smaller size. -/
theorem IsAlternatingCycleFactor.exists_lt_of_merge_fin {α : Type u} {β : Type v}
    {G : Graph α β} {c : G.TwoEdgeColoring} {k r : ℕ}
    {x : Fin k → α} {C : ∀ i : Fin k, G.Walk (x i) (x i)}
    (hF : G.IsAlternatingCycleFactor c x C) (hr : 2 ≤ r)
    (idx : Fin r → Fin k) (hidx : Function.Injective idx)
    {z : α} {M : G.Walk z z} (hM : M.IsAlternatingCycle c)
    (hMV : M.vertexSet = ⋃ t : Fin r, (C (idx t)).vertexSet) :
    ∃ (k' : ℕ) (x' : Fin k' → α) (C' : ∀ i : Fin k', G.Walk (x' i) (x' i)),
      k' < k ∧ G.IsAlternatingCycleFactor c x' C' := by
  classical
  obtain ⟨hF_cyc, hF_disj, hF_cov⟩ := (G.isAlternatingCycleFactor_def c x C).mp hF
  let i₀ : Fin k := idx ⟨0, by omega⟩
  let T : Finset (Fin k) := Finset.univ.image idx
  have hT_card : T.card = r := by
    rw [Finset.card_image_of_injective _ hidx, Finset.card_univ, Fintype.card_fin]
  have hr_le : r ≤ k := by
    rw [← hT_card]
    exact T.card_le_univ.trans (by simp)
  have hi₀_T : i₀ ∈ T := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  let R : Finset (Fin k) := Finset.univ \ T
  have hi₀_not_R : i₀ ∉ R := fun h ↦ (Finset.mem_sdiff.mp h).2 hi₀_T
  let S : Finset (Fin k) := insert i₀ R
  have hS_card : S.card < k := by
    rw [Finset.card_insert_of_notMem hi₀_not_R,
      Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin,
      hT_card]
    omega
  have hi₀_S : i₀ ∈ S := Finset.mem_insert_self i₀ R
  let e : Fin S.card ≃ S := (S.orderIsoOfFin rfl).toEquiv
  let entry : Fin S.card → Σ w : α, G.Walk w w := fun t ↦
    if (e t).val = i₀ then ⟨z, M⟩ else ⟨x (e t).val, C (e t).val⟩
  let P : (Σ w : α, G.Walk w w) → Prop := fun p ↦ p.2.IsAlternatingCycle c
  let V : (Σ w : α, G.Walk w w) → Set α := fun p ↦ p.2.vertexSet
  have hP : ∀ t : Fin S.card, P (entry t) := fun t ↦ by
    by_cases ht : (e t).val = i₀ <;> simp [P, entry, ht, hM, hF_cyc]
  have hV_eq : ∀ t : Fin S.card,
      V (entry t) = if (e t).val = i₀ then M.vertexSet else (C (e t).val).vertexSet := fun t ↦ by
    by_cases ht : (e t).val = i₀ <;> simp [V, entry, ht]
  have hM_disj : ∀ s ∈ S, s ≠ i₀ → Disjoint M.vertexSet (C s).vertexSet := by
    intro s hs hne
    have hsR : s ∈ R := (Finset.mem_insert.mp hs).resolve_left hne
    have hs_not_T : s ∉ T := (Finset.mem_sdiff.mp hsR).2
    rw [hMV, Set.disjoint_iUnion_left]
    intro t
    refine hF_disj (idx t) s fun heq ↦ hs_not_T ?_
    exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, heq⟩
  refine ⟨S.card, fun t ↦ (entry t).1, fun t ↦ (entry t).2, hS_card,
    (G.isAlternatingCycleFactor_def c _ _).mpr ⟨hP, ?_, ?_⟩⟩
  · intro t₁ t₂ hne
    change Disjoint (V (entry t₁)) (V (entry t₂))
    have hval_ne : (e t₁).val ≠ (e t₂).val := fun h ↦ hne (e.injective (Subtype.ext h))
    rw [hV_eq t₁, hV_eq t₂]
    by_cases h₁ : (e t₁).val = i₀ <;> by_cases h₂ : (e t₂).val = i₀
    · exact (hval_ne (h₁.trans h₂.symm)).elim
    · simp only [h₁, h₂, ↓reduceIte]; exact hM_disj (e t₂).val (e t₂).property h₂
    · simp only [h₁, h₂, ↓reduceIte]; exact (hM_disj (e t₁).val (e t₁).property h₁).symm
    · simp only [h₁, h₂, ↓reduceIte]; exact hF_disj (e t₁).val (e t₂).val hval_ne
  · ext w
    simp only [Set.mem_iUnion]
    change (∃ t : Fin S.card, w ∈ V (entry t)) ↔ w ∈ V(G)
    constructor
    · rintro ⟨t, hw⟩
      rw [hV_eq t] at hw
      by_cases ht : (e t).val = i₀
      · simp only [ht, ↓reduceIte] at hw
        exact M.vertexSet_subset_vertexSet_of_pos
          (Nat.pos_of_ne_zero (by have := hM.two_le_length; omega)) hw
      · simp only [ht, ↓reduceIte] at hw
        exact hF_cov ▸ Set.mem_iUnion.mpr ⟨(e t).val, hw⟩
    · intro hw
      rw [← hF_cov, Set.mem_iUnion] at hw
      obtain ⟨s, hs⟩ := hw
      by_cases hsT : s ∈ T
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hsT
        refine ⟨e.symm ⟨i₀, hi₀_S⟩, ?_⟩
        rw [hV_eq]
        simp only [Equiv.apply_symm_apply, ↓reduceIte, hMV, Set.mem_iUnion]
        exact ⟨t, hs⟩
      · have hsS : s ∈ S :=
          Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hsT⟩)
        have hne_i₀ : s ≠ i₀ := fun heq ↦ hsT (heq ▸ hi₀_T)
        refine ⟨e.symm ⟨s, hsS⟩, ?_⟩
        have he_val : (e (e.symm ⟨s, hsS⟩)).val = s :=
          congrArg Subtype.val (e.apply_symm_apply ⟨s, hsS⟩)
        have hCe : (C (e (e.symm ⟨s, hsS⟩)).val).vertexSet = (C s).vertexSet := by rw [he_val]
        rw [hV_eq]
        simp only [he_val.trans_ne hne_i₀, ↓reduceIte, hCe]
        exact hs

/-- Merging `r ≥ 2` distinct cycles of an alternating cycle factor via a cyclic path ring of
spanning alternating paths yields a strictly smaller alternating cycle factor. -/
theorem IsAlternatingCycleFactor.exists_lt_of_pathRing {α : Type u} {β : Type v}
    {G : Graph α β} {c : G.TwoEdgeColoring} {k r : ℕ}
    {x : Fin k → α} {C : ∀ i : Fin k, G.Walk (x i) (x i)}
    (hF : G.IsAlternatingCycleFactor c x C) (hr : 2 ≤ r)
    (idx : Fin r → Fin k) (hidx : Function.Injective idx)
    (γ : EdgeColor) (a b : Fin r → α) (S : ∀ t : Fin r, G.Walk (a t) (b t))
    (hp : ∀ t : Fin r, ¬ (S t).Nil)
    (halt : ∀ t : Fin r, (S t).IsAlternatingPath c)
    (hvset : ∀ t : Fin r, (S t).vertexSet = (C (idx t)).vertexSet)
    (hfc : ∀ t : Fin r, (S t).firstColor c (hp t) = γ)
    (hlc : ∀ t : Fin r, (S t).lastColor c (hp t) = γ)
    (hcross : ∀ t : Fin r,
      ∃ (g : β) (hg : G.IsLink g (b t) (a ⟨(t.val + 1) % r, Nat.mod_lt _ (by omega)⟩)),
        c ⟨g, hg.edge_mem⟩ = γ.flip) :
    ∃ (k' : ℕ) (x' : Fin k' → α) (C' : ∀ i : Fin k', G.Walk (x' i) (x' i)),
      k' < k ∧ G.IsAlternatingCycleFactor c x' C' := by
  obtain ⟨_, hF_disj, _⟩ := (G.isAlternatingCycleFactor_def c x C).mp hF
  have hS_disj : ∀ s t : Fin r, s ≠ t → Disjoint (S s).vertexSet (S t).vertexSet := by
    intro s t hne
    rw [hvset s, hvset t]
    exact hF_disj (idx s) (idx t) fun h ↦ hne (hidx h)
  let g : Fin r → β := fun t ↦ (hcross t).choose
  have hg : ∀ t : Fin r, G.IsLink (g t) (b t) (a ⟨(t.val + 1) % r, Nat.mod_lt _ (by omega)⟩) :=
    fun t ↦ (hcross t).choose_spec.choose
  have hgc : ∀ t : Fin r, c ⟨g t, (hg t).edge_mem⟩ = γ.flip :=
    fun t ↦ (hcross t).choose_spec.choose_spec
  obtain ⟨M, hM, hMV⟩ :=
    exists_isAlternatingCycle_of_pathRing hr γ a b S hp halt hS_disj hfc hlc g hg hgc
  have hMV' : M.vertexSet = ⋃ t : Fin r, (C (idx t)).vertexSet := by
    rw [hMV]
    exact Set.iUnion_congr hvset
  exact hF.exists_lt_of_merge_fin hr idx hidx hM hMV'

end PathRingMerge

end Graph

