/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphFactor.ParityFactor

/-!
# The `[1, 2]`-Factor Characterization (Akiyama–Avis–Era)

This module proves the classical Akiyama–Avis–Era (1980) characterization of finite simple graphs
admitting a `[1, 2]`-factor (i.e., a `(1, 2)`-factor in the sense of `SimpleGraph.HasGFFactor`):
a finite simple graph `G` has a spanning subgraph in which every vertex has degree `1` or `2` if
and only if every independent set `I` of `G` satisfies `|I| ≤ 2 |N_G(I)|`.

The sufficiency proof is elementary and self-contained, proceeding via a maximum `{K_2, P_3}`-star
packing and a maximal alternating discovery list of `P_3` components, under standard Lean axioms.

## Main results

- `PaperLib.SimpleGraph.hasGFFactor_one_two_of_forall_indep_le_two_mul`: sufficiency of the
  independent-set neighborhood condition `|I| ≤ 2 |N_G(I)|` for the existence of a `[1, 2]`-factor.
- `PaperLib.SimpleGraph.hasGFFactor_one_two_iff_forall_indep_le_two_mul`: the full equivalence
  characterizing `[1, 2]`-factors of finite simple graphs.
- `PaperLib.SimpleGraph.hasGFFactor_one_two_top_fin_three` and
  `PaperLib.SimpleGraph.not_hasGFFactor_one_two_star_fin_four`: positive and negative sharpness
  theorems on `K_3` and `K_{1,3}`.

## References

* J. Akiyama, D. Avis, and H. Era, *On a {1, 2}-factor of a graph* (1980).
* MacKenzie Carr, Eun-Kyung Cho, Nicholas Crawford, Vesna Iršič, Leilani Pai, et al., *On the
  interval coloring impropriety of graphs*, arXiv:2312.14881 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib

open _root_.SimpleGraph (HasGFFactor isGFFactor_iff_degree)

namespace SimpleGraph

universe u

section EdgeAndDegree

variable {V : Type u}

private def addEdge (H : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj x y := H.Adj x y ∨ (u ≠ v ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)))
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [Or.inl h.symm, Or.inr ⟨hne, Or.inr ⟨rfl, rfl⟩⟩, Or.inr ⟨hne, Or.inl ⟨rfl, rfl⟩⟩]⟩
  loopless := ⟨fun x h ↦ by
    rcases h with h | ⟨hne, ⟨rfl, hxy⟩ | ⟨rfl, hxy⟩⟩
    exacts [H.loopless.irrefl x h, hne hxy, hne hxy.symm]⟩

private def delEdge (H : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h' ↦ h.2 (by tauto)⟩⟩
  loopless := ⟨fun x h ↦ H.loopless.irrefl x h.1⟩

private theorem addEdge_comm (H : SimpleGraph V) (u v : V) : addEdge H u v = addEdge H v u := by
  ext x y; simp only [addEdge]; grind

private theorem delEdge_comm (H : SimpleGraph V) (u v : V) : delEdge H u v = delEdge H v u := by
  ext x y; simp only [delEdge]; tauto

private theorem delEdge_le (H : SimpleGraph V) (u v : V) : delEdge H u v ≤ H := fun _ _ h ↦ h.1

private theorem addEdge_le {G H : SimpleGraph V} {u v : V} (hH : H ≤ G) (huv : G.Adj u v) :
    addEdge H u v ≤ G := fun _ _ hxy ↦ by
  rcases hxy with hxy | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩; exacts [hH hxy, huv, huv.symm]

private noncomputable def ndeg (H : SimpleGraph V) (v : V) : ℕ := (H.neighborSet v).ncard

private def IsStarPacking (G H : SimpleGraph V) : Prop :=
  H ≤ G ∧ (∀ v, ndeg H v ≤ 2) ∧ (∀ v w, H.Adj v w → ndeg H v = 2 → ndeg H w = 1)

private def covered (H : SimpleGraph V) : Set V := {v | 0 < ndeg H v}

private def uncovered (H : SimpleGraph V) : Set V := {v | ndeg H v = 0}

private theorem ndeg_eq_of_adj_iff {H₁ H₂ : SimpleGraph V} {u : V}
    (h : ∀ v, H₁.Adj u v ↔ H₂.Adj u v) : ndeg H₁ u = ndeg H₂ u := by
  have hns : H₁.neighborSet u = H₂.neighborSet u := Set.ext h
  simp only [ndeg, hns]

private theorem isStarPacking_bot (G : SimpleGraph V) : IsStarPacking G ⊥ :=
  ⟨bot_le, fun _ ↦ by simp [ndeg], fun _ _ h ↦ absurd h (by simp)⟩

private theorem unique_neighbor_of_ndeg_one {H : SimpleGraph V} {v w₁ w₂ : V}
    (hv : ndeg H v = 1) (h1 : H.Adj v w₁) (h2 : H.Adj v w₂) : w₁ = w₂ := by
  obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp hv
  exact (hu ▸ h1 : w₁ ∈ ({u} : Set V)).trans (hu ▸ h2 : w₂ ∈ ({u} : Set V)).symm

private theorem exists_two_neighbors_of_ndeg_two {H : SimpleGraph V} {v : V} (hv : ndeg H v = 2) :
    ∃ a b, a ≠ b ∧ H.Adj v a ∧ H.Adj v b := by
  obtain ⟨a, b, hab, hset⟩ := Set.ncard_eq_two.mp hv
  exact ⟨a, b, hab, (hset ▸ Set.mem_insert a {b} : a ∈ H.neighborSet v),
    (hset ▸ Set.mem_insert_of_mem a rfl : b ∈ H.neighborSet v)⟩

private theorem ndeg_addEdge_other {H : SimpleGraph V} {u v z : V}
    (hzu : z ≠ u) (hzv : z ≠ v) : ndeg (addEdge H u v) z = ndeg H z :=
  ndeg_eq_of_adj_iff fun _ ↦ by
    simp only [addEdge, hzu, hzv, false_and, or_self, and_false, or_false]

private theorem ndeg_delEdge_left {H : SimpleGraph V} {u v : V} (huv : H.Adj u v) :
    ndeg (delEdge H u v) u = ndeg H u - 1 := by
  have hns : (delEdge H u v).neighborSet u = H.neighborSet u \ {v} := by
    ext w
    simp only [_root_.SimpleGraph.mem_neighborSet, Set.mem_sdiff, Set.mem_singleton_iff, delEdge]
    exact ⟨fun ⟨h, hn⟩ ↦ ⟨h, fun hw ↦ hn (Or.inl ⟨trivial, hw⟩)⟩, fun ⟨h, hw⟩ ↦
      ⟨h, fun h' ↦ by rcases h' with ⟨_, rfl⟩ | ⟨h', _⟩; exacts [hw rfl, huv.ne h']⟩⟩
  rw [ndeg, hns, Set.ncard_sdiff_singleton_of_mem huv, ndeg]

private theorem ndeg_delEdge_right {H : SimpleGraph V} {u v : V} (huv : H.Adj u v) :
    ndeg (delEdge H u v) v = ndeg H v - 1 := by
  rw [delEdge_comm]; exact ndeg_delEdge_left huv.symm

private theorem ndeg_delEdge_other {H : SimpleGraph V} {u v z : V}
    (hzu : z ≠ u) (hzv : z ≠ v) : ndeg (delEdge H u v) z = ndeg H z :=
  ndeg_eq_of_adj_iff fun _ ↦ by
    simp only [delEdge, hzu, hzv, false_and, or_self, not_false_eq_true, and_true]

/-- An alternating discovery list of distinct `P_3` components of a star packing `H`. -/
private structure AltList (G H : SimpleGraph V) where
  cs : List V
  nodup : cs.Nodup
  a : Fin cs.length → V
  b : Fin cs.length → V
  p : Fin cs.length → V
  deg_c : ∀ i : Fin cs.length, ndeg H (cs[i]) = 2
  adj_a : ∀ i : Fin cs.length, H.Adj (cs[i]) (a i)
  adj_b : ∀ i : Fin cs.length, H.Adj (cs[i]) (b i)
  a_ne_b : ∀ i : Fin cs.length, a i ≠ b i
  adj_p : ∀ i : Fin cs.length, G.Adj (p i) (cs[i])
  p_mem : ∀ i : Fin cs.length,
    p i ∈ uncovered H ∨ ∃ j : Fin cs.length, j.val < i.val ∧ (p i = a j ∨ p i = b j)

private def AltList.empty (G H : SimpleGraph V) : AltList G H :=
  ⟨[], List.nodup_nil, Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
    fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

private def AltList.S {G H : SimpleGraph V} (L : AltList G H) : Set V := {v | v ∈ L.cs}

private def AltList.I_lt {G H : SimpleGraph V} (L : AltList G H) (k : ℕ) : Set V :=
  uncovered H ∪ ⋃ (i : Fin L.cs.length) (_ : i.val < k), ({L.a i, L.b i} : Set V)

private def AltList.I {G H : SimpleGraph V} (L : AltList G H) : Set V := L.I_lt L.cs.length

private def AltList.B_lt {G H : SimpleGraph V} (L : AltList G H) (k : ℕ) : Set V :=
  uncovered H ∪ ⋃ (i : Fin L.cs.length) (_ : i.val < k), ({L.cs[i], L.a i, L.b i} : Set V)

private theorem AltList.mem_I_lt_iff {G H : SimpleGraph V} (L : AltList G H) {k : ℕ} {x : V} :
    x ∈ L.I_lt k ↔
      x ∈ uncovered H ∨ ∃ i : Fin L.cs.length, i.val < k ∧ (x = L.a i ∨ x = L.b i) := by
  simp [AltList.I_lt]

private theorem AltList.mem_I_iff {G H : SimpleGraph V} (L : AltList G H) {x : V} :
    x ∈ L.I ↔ x ∈ uncovered H ∨ ∃ i : Fin L.cs.length, x = L.a i ∨ x = L.b i := by
  simp [AltList.I, AltList.I_lt]

private theorem AltList.mem_B_lt_iff {G H : SimpleGraph V} (L : AltList G H) {k : ℕ} {x : V} :
    x ∈ L.B_lt k ↔ x ∈ uncovered H ∨
      ∃ i : Fin L.cs.length, i.val < k ∧ (x = L.cs[i] ∨ x = L.a i ∨ x = L.b i) := by
  simp [AltList.B_lt]

private theorem AltList.B_lt_length {G H : SimpleGraph V} (L : AltList G H) :
    L.B_lt L.cs.length = L.I ∪ L.S := by
  ext x; simp only [L.mem_B_lt_iff, L.mem_I_iff, AltList.S, Set.mem_union, Fin.is_lt, true_and,
    Set.mem_ofPred_eq]
  constructor
  · rintro (hx | ⟨i, rfl | rfl | rfl⟩)
    exacts [Or.inl (Or.inl hx), Or.inr (List.getElem_mem i.isLt),
      Or.inl (Or.inr ⟨i, Or.inl rfl⟩), Or.inl (Or.inr ⟨i, Or.inr rfl⟩)]
  · rintro ((hx | ⟨i, h | h⟩) | hx)
    · exact Or.inl hx
    · exact Or.inr ⟨i, Or.inr (Or.inl h)⟩
    · exact Or.inr ⟨i, Or.inr (Or.inr h)⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact Or.inr ⟨⟨i, hi⟩, Or.inl rfl⟩

private theorem AltList.I_lt_subset_B_lt {G H : SimpleGraph V} (L : AltList G H) (k : ℕ) :
    L.I_lt k ⊆ L.B_lt k := fun _ hx ↦ by
  rw [L.mem_I_lt_iff] at hx; rw [L.mem_B_lt_iff]
  rcases hx with hx | ⟨i, hik, h⟩; exacts [Or.inl hx, Or.inr ⟨i, hik, Or.inr h⟩]

private theorem AltList.B_lt_mono {G H : SimpleGraph V} (L : AltList G H) {k₁ k₂ : ℕ}
    (h : k₁ ≤ k₂) : L.B_lt k₁ ⊆ L.B_lt k₂ := fun _ hx ↦ by
  rw [L.mem_B_lt_iff] at hx ⊢
  rcases hx with hx | ⟨i, hik, hmem⟩; exacts [Or.inl hx, Or.inr ⟨i, lt_of_lt_of_le hik h, hmem⟩]

private theorem AltList.center_not_mem_B_lt {G H : SimpleGraph V} (hH : IsStarPacking G H)
    (L : AltList G H) (i : Fin L.cs.length) : L.cs[i] ∉ L.B_lt i.val := fun hmem ↦ by
  rw [L.mem_B_lt_iff] at hmem
  rcases hmem with h0 | ⟨j, hji, hc | ha | hb⟩
  · have : ndeg H (L.cs[i]) = 0 := h0; have := L.deg_c i; omega
  · have : i = j := Fin.ext ((L.nodup.getElem_inj_iff).mp hc); omega
  · have h1 := L.deg_c i; have h2 := hH.2.2 _ _ (L.adj_a j) (L.deg_c j); rw [ha] at h1; omega
  · have h1 := L.deg_c i; have h2 := hH.2.2 _ _ (L.adj_b j) (L.deg_c j); rw [hb] at h1; omega

private theorem AltList.leaf_disjoint {G H : SimpleGraph V} (hH : IsStarPacking G H)
    (L : AltList G H) {i j : Fin L.cs.length} (hij : i ≠ j) :
    Disjoint ({L.a i, L.b i} : Set V) {L.a j, L.b j} := by
  rw [Set.disjoint_left]; intro x hxi hxj
  have hdeg : ndeg H x = 1 := by
    rcases hxi with rfl | rfl
    exacts [hH.2.2 _ _ (L.adj_a i) (L.deg_c i), hH.2.2 _ _ (L.adj_b i) (L.deg_c i)]
  have hadji : H.Adj x (L.cs[i]) := by
    rcases hxi with rfl | rfl; exacts [(L.adj_a i).symm, (L.adj_b i).symm]
  have hadjj : H.Adj x (L.cs[j]) := by
    rcases hxj with rfl | rfl; exacts [(L.adj_a j).symm, (L.adj_b j).symm]
  exact hij (Fin.ext ((L.nodup.getElem_inj_iff).mp (unique_neighbor_of_ndeg_one hdeg hadji hadjj)))

private def AltList.snoc {G H : SimpleGraph V} (L : AltList G H) (y a' b' x : V)
    (hy_not : y ∉ L.cs) (hy_deg : ndeg H y = 2) (ha' : H.Adj y a') (hb' : H.Adj y b')
    (hab' : a' ≠ b') (hxy : G.Adj x y) (hx : x ∈ L.I) : AltList G H :=
  have hL : ∀ (i : Fin (L.cs ++ [y]).length) (hi : i.val < L.cs.length),
      (L.cs ++ [y])[i] = L.cs[(⟨i.val, hi⟩ : Fin L.cs.length)] := fun i hi ↦ by
    rw [Fin.getElem_fin, List.getElem_append_left hi]; rfl
  have hR : ∀ (i : Fin (L.cs ++ [y]).length), ¬ i.val < L.cs.length →
      (L.cs ++ [y])[i] = y := fun i hi ↦ by
    have heq : i.val = L.cs.length := by
      have := i.isLt; simp only [List.length_append, List.length_singleton] at this; omega
    rw [Fin.getElem_fin, List.getElem_append_right (Nat.le_of_eq heq.symm)]; simp [heq]
  { cs := L.cs ++ [y]
    nodup := List.nodup_append.mpr ⟨L.nodup, List.nodup_singleton y, fun _ hu _ hv ↦ by
      simp only [List.mem_singleton] at hv; subst hv; rintro rfl; exact hy_not hu⟩
    a := fun i ↦ if hi : i.val < L.cs.length then L.a ⟨i.val, hi⟩ else a'
    b := fun i ↦ if hi : i.val < L.cs.length then L.b ⟨i.val, hi⟩ else b'
    p := fun i ↦ if hi : i.val < L.cs.length then L.p ⟨i.val, hi⟩ else x
    deg_c := fun i ↦ if hi : i.val < L.cs.length then by rw [hL i hi]; exact L.deg_c ⟨i.val, hi⟩
      else by rw [hR i hi]; exact hy_deg
    adj_a := fun i ↦ if hi : i.val < L.cs.length then
      by simp only [hi, ↓reduceDIte]; rw [hL i hi]; exact L.adj_a ⟨i.val, hi⟩
      else by simp only [hi, ↓reduceDIte]; rw [hR i hi]; exact ha'
    adj_b := fun i ↦ if hi : i.val < L.cs.length then
      by simp only [hi, ↓reduceDIte]; rw [hL i hi]; exact L.adj_b ⟨i.val, hi⟩
      else by simp only [hi, ↓reduceDIte]; rw [hR i hi]; exact hb'
    a_ne_b := fun i ↦ if hi : i.val < L.cs.length then by simpa [hi] using L.a_ne_b ⟨i.val, hi⟩
      else by simpa [hi] using hab'
    adj_p := fun i ↦ if hi : i.val < L.cs.length then
      by simp only [hi, ↓reduceDIte]; rw [hL i hi]; exact L.adj_p ⟨i.val, hi⟩
      else by simp only [hi, ↓reduceDIte]; rw [hR i hi]; exact hxy
    p_mem := fun i ↦ by
      by_cases hi : i.val < L.cs.length <;> simp only [hi, ↓reduceDIte]
      · rcases L.p_mem ⟨i.val, hi⟩ with hu | ⟨j, hji, hj⟩
        exacts [Or.inl hu, Or.inr ⟨⟨j.val, by simp [Nat.lt_succ_of_lt j.isLt]⟩, hji,
          by simpa [j.isLt] using hj⟩]
      · have heq : i.val = L.cs.length := by
          have := i.isLt; simp only [List.length_append, List.length_singleton] at this; omega
        rcases L.mem_I_iff.mp hx with hu | ⟨j, hj⟩
        · exact Or.inl hu
        · refine Or.inr ⟨⟨j.val, by simp [Nat.lt_succ_of_lt j.isLt]⟩, ?_,
            by simpa [j.isLt] using hj⟩
          dsimp only; rw [heq]; exact j.isLt }

end EdgeAndDegree

section StarPacking

variable {V : Type u} [Finite V]

private theorem ndeg_le_of_le {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂) (v : V) :
    ndeg H₁ v ≤ ndeg H₂ v := Set.ncard_le_ncard (fun _ h ↦ hle h) (Set.toFinite _)

private theorem ndeg_pos_of_adj {H : SimpleGraph V} {u v : V} (h : H.Adj u v) : 0 < ndeg H u :=
  (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, h⟩

private theorem not_adj_of_ndeg_zero {H : SimpleGraph V} {u v : V} (hu : ndeg H u = 0) :
    ¬ H.Adj u v := fun h ↦ by have := ndeg_pos_of_adj h; omega

private theorem IsStarPacking.mono_left {G H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂)
    (h₂ : IsStarPacking G H₂) : IsStarPacking G H₁ := by
  refine ⟨hle.trans h₂.1, fun v ↦ (ndeg_le_of_le hle v).trans (h₂.2.1 v), fun v w hadj hv ↦ ?_⟩
  have hv₂ : ndeg H₂ v = 2 := by have := ndeg_le_of_le hle v; have := h₂.2.1 v; omega
  have hw₂ := h₂.2.2 v w (hle hadj) hv₂
  have := ndeg_pos_of_adj hadj.symm; have := ndeg_le_of_le hle w; omega

private theorem neighborSet_eq_pair_of_ndeg_two {H : SimpleGraph V} {c a b : V}
    (hc : ndeg H c = 2) (ha : H.Adj c a) (hb : H.Adj c b) (hab : a ≠ b) :
    H.neighborSet c = {a, b} := by
  symm; refine Set.eq_of_subset_of_ncard_le (fun _ hx ↦ ?_) ?_ (Set.toFinite _)
  · rcases hx with rfl | rfl; exacts [ha, hb]
  · rw [Set.ncard_pair hab]; exact hc.le

private theorem ndeg_addEdge_left {H : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnadj : ¬ H.Adj u v) : ndeg (addEdge H u v) u = ndeg H u + 1 := by
  have hns : (addEdge H u v).neighborSet u = insert v (H.neighborSet u) := by
    ext w; simp only [_root_.SimpleGraph.mem_neighborSet, Set.mem_insert_iff, addEdge]
    constructor
    · rintro (h | ⟨_, ⟨_, rfl⟩ | ⟨h', _⟩⟩); exacts [Or.inr h, Or.inl rfl, absurd h' hne]
    · rintro (rfl | h); exacts [Or.inr ⟨hne, Or.inl ⟨trivial, rfl⟩⟩, Or.inl h]
  rw [ndeg, hns, Set.ncard_insert_of_notMem hnadj (Set.toFinite _), ndeg]

private theorem ndeg_addEdge_right {H : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnadj : ¬ H.Adj u v) : ndeg (addEdge H u v) v = ndeg H v + 1 := by
  rw [addEdge_comm]; exact ndeg_addEdge_left hne.symm (fun h ↦ hnadj h.symm)

private theorem ncard_covered_add_one {H H' : SimpleGraph V} {x : V}
    (hx0 : ndeg H x = 0) (hx1 : 0 < ndeg H' x)
    (hrest : ∀ z, z ≠ x → (0 < ndeg H' z ↔ 0 < ndeg H z)) :
    (covered H').ncard = (covered H).ncard + 1 := by
  classical
  have hcov : covered H' = insert x (covered H) := by
    ext z; simp only [covered, Set.mem_ofPred_eq, Set.mem_insert_iff]
    exact if h : z = x then by subst h; simp [hx1] else by simp [h, hrest z h]
  rw [hcov, Set.ncard_insert_of_notMem (by simp [covered, hx0]) (Set.toFinite _)]

private theorem ncard_covered_add_two {H H' : SimpleGraph V} {x y : V} (hne : x ≠ y)
    (hx0 : ndeg H x = 0) (hy0 : ndeg H y = 0) (hx1 : 0 < ndeg H' x) (hy1 : 0 < ndeg H' y)
    (hrest : ∀ z, z ≠ x → z ≠ y → (0 < ndeg H' z ↔ 0 < ndeg H z)) :
    (covered H').ncard = (covered H).ncard + 2 := by
  classical
  have hcov : covered H' = insert x (insert y (covered H)) := by
    ext z; simp only [covered, Set.mem_ofPred_eq, Set.mem_insert_iff]
    exact if hx : z = x then by subst hx; simp [hx1]
      else if hy : z = y then by subst hy; simp [hy1] else by simp [hx, hy, hrest z hx hy]
  rw [hcov, Set.ncard_insert_of_notMem (by simp [hne, covered, hx0]) (Set.toFinite _),
    Set.ncard_insert_of_notMem (by simp [covered, hy0]) (Set.toFinite _)]

private theorem isStarPacking_addEdge_of_zero {G H : SimpleGraph V} {x y : V}
    (hH : IsStarPacking G H) (hxy : G.Adj x y) (hx : ndeg H x = 0) (hy : ndeg H y ≤ 1)
    (hy_k2 : ndeg H y = 1 → ∀ w, H.Adj y w → ndeg H w = 1) :
    IsStarPacking G (addEdge H x y) := by
  classical
  have hnadj := not_adj_of_ndeg_zero (v := y) hx
  have hdx : ndeg (addEdge H x y) x = 1 := by rw [ndeg_addEdge_left hxy.ne hnadj, hx]
  have hdy : ndeg (addEdge H x y) y = ndeg H y + 1 := ndeg_addEdge_right hxy.ne hnadj
  refine ⟨addEdge_le hH.1 hxy, fun z ↦
    if hzx : z = x then by subst hzx; omega
    else if hzy : z = y then by subst hzy; omega
    else by rw [ndeg_addEdge_other hzx hzy]; exact hH.2.1 z, fun u w hadj hu ↦ ?_⟩
  have hux : u ≠ x := by rintro rfl; omega
  by_cases huy : u = y
  · subst huy; have hu1 : ndeg H u = 1 := by omega
    rcases hadj with h | ⟨_, ⟨h1, _⟩ | ⟨_, rfl⟩⟩
    · rw [ndeg_addEdge_other (fun h' ↦ not_adj_of_ndeg_zero hx (h' ▸ h.symm)) h.ne.symm]
      exact hy_k2 hu1 w h
    · exact absurd h1.symm hxy.ne
    · exact hdx
  · have hadj' : H.Adj u w := by
      rcases hadj with h | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩; exacts [h, absurd h1 hux, absurd h1 huy]
    rw [ndeg_addEdge_other hux huy] at hu
    have hwy : w ≠ y := by
      rintro rfl; have := ndeg_pos_of_adj hadj'.symm; have := hy_k2 (by omega) u hadj'.symm; omega
    rw [ndeg_addEdge_other (fun h ↦ not_adj_of_ndeg_zero hx (h ▸ hadj'.symm)) hwy]
    exact hH.2.2 u w hadj' hu

private theorem isStarPacking_addEdge_zero_zero {G H : SimpleGraph V} {x y : V}
    (hH : IsStarPacking G H) (hxy : G.Adj x y) (hx : ndeg H x = 0) (hy : ndeg H y = 0) :
    IsStarPacking G (addEdge H x y) ∧ (covered (addEdge H x y)).ncard = (covered H).ncard + 2 := by
  have hn := not_adj_of_ndeg_zero (v := y) hx
  have hdx : ndeg (addEdge H x y) x = 1 := by rw [ndeg_addEdge_left hxy.ne hn, hx]
  have hdy : ndeg (addEdge H x y) y = 1 := by rw [ndeg_addEdge_right hxy.ne hn, hy]
  exact ⟨isStarPacking_addEdge_of_zero hH hxy hx (by omega) (fun _ ↦ by omega),
    ncard_covered_add_two hxy.ne hx hy (by omega) (by omega)
      fun _ hzx hzy ↦ by rw [ndeg_addEdge_other hzx hzy]⟩

private theorem isStarPacking_addEdge_zero_k2 {G H : SimpleGraph V} {x y : V}
    (hH : IsStarPacking G H) (hxy : G.Adj x y) (hx : ndeg H x = 0) (hy : ndeg H y = 1)
    (hy_k2 : ∀ w, H.Adj y w → ndeg H w = 1) :
    IsStarPacking G (addEdge H x y) ∧ (covered (addEdge H x y)).ncard = (covered H).ncard + 1 := by
  classical
  have hn := not_adj_of_ndeg_zero (v := y) hx
  have hdx : ndeg (addEdge H x y) x = 1 := by rw [ndeg_addEdge_left hxy.ne hn, hx]
  have hdy : ndeg (addEdge H x y) y = 2 := by rw [ndeg_addEdge_right hxy.ne hn, hy]
  exact ⟨isStarPacking_addEdge_of_zero hH hxy hx (by omega) (fun _ ↦ hy_k2),
    ncard_covered_add_one hx (by omega) fun z hzx ↦
      if hzy : z = y then by subst hzy; simp [hdy, hy] else by rw [ndeg_addEdge_other hzx hzy]⟩

private theorem ncard_covered_delEdge_p3_leaf {G H : SimpleGraph V} {a c : V}
    (hH : IsStarPacking G H) (hac : H.Adj a c) (hc : ndeg H c = 2) :
    (covered (delEdge H a c)).ncard + 1 = (covered H).ncard := by
  classical
  have ha := hH.2.2 c a hac.symm hc
  have hda : ndeg (delEdge H a c) a = 0 := by rw [ndeg_delEdge_left hac, ha]
  have hdc : ndeg (delEdge H a c) c = 1 := by rw [ndeg_delEdge_right hac, hc]
  exact (ncard_covered_add_one hda (by omega) fun z hza ↦
    if hzc : z = c then by subst hzc; simp [hc, hdc] else by rw [ndeg_delEdge_other hza hzc]).symm

private theorem augment_zero_p3_leaf {G H : SimpleGraph V} {x a c : V}
    (hH : IsStarPacking G H) (hx : ndeg H x = 0) (hac : H.Adj a c) (hc : ndeg H c = 2)
    (hxa : G.Adj x a) : ∃ H', IsStarPacking G H' ∧ (covered H').ncard = (covered H).ncard + 1 := by
  have hxc : x ≠ c := by rintro rfl; omega
  have hcov₁ := ncard_covered_delEdge_p3_leaf hH hac hc
  obtain ⟨hH', hcov'⟩ := isStarPacking_addEdge_zero_zero (hH.mono_left (delEdge_le H a c)) hxa
    (by rw [ndeg_delEdge_other hxa.ne hxc, hx])
    (by rw [ndeg_delEdge_left hac, hH.2.2 c a hac.symm hc])
  exact ⟨addEdge (delEdge H a c) x a, hH', by omega⟩

private theorem augment_zero_p3_chord {G H : SimpleGraph V} {p c a b : V}
    (hH : IsStarPacking G H) (hp : ndeg H p = 0) (hc : ndeg H c = 2)
    (hca : H.Adj c a) (hcb : H.Adj c b) (hab : a ≠ b) (hpc : G.Adj p c) (hgab : G.Adj a b) :
    ∃ H', IsStarPacking G H' ∧ (covered H').ncard = (covered H).ncard + 1 := by
  have ha := hH.2.2 c a hca hc; have hb := hH.2.2 c b hcb hc
  have hpa : p ≠ a := by rintro rfl; omega
  have hpb : p ≠ b := by rintro rfl; omega
  set H₁ := delEdge H a c; have hH₁ : IsStarPacking G H₁ := hH.mono_left (delEdge_le H a c)
  have hcov₁ : (covered H₁).ncard + 1 = (covered H).ncard :=
    ncard_covered_delEdge_p3_leaf hH hca.symm hc
  have hbc₁ : H₁.Adj b c :=
    ⟨hcb.symm, fun h ↦ by rcases h with ⟨rfl, _⟩ | ⟨h1, _⟩; exacts [hab rfl, hcb.ne.symm h1]⟩
  have hda₁ : ndeg H₁ a = 0 := by rw [ndeg_delEdge_left hca.symm, ha]
  have hdc₁ : ndeg H₁ c = 1 := by rw [ndeg_delEdge_right hca.symm, hc]
  have hdb₁ : ndeg H₁ b = 1 := by rw [ndeg_delEdge_other hab.symm hcb.ne.symm, hb]
  set H₂ := delEdge H₁ b c; have hH₂ : IsStarPacking G H₂ := hH₁.mono_left (delEdge_le H₁ b c)
  have hdb₂ : ndeg H₂ b = 0 := by rw [ndeg_delEdge_left hbc₁, hdb₁]
  have hdc₂ : ndeg H₂ c = 0 := by rw [ndeg_delEdge_right hbc₁, hdc₁]
  have hcov₂ : (covered H₂).ncard + 2 = (covered H₁).ncard :=
    (ncard_covered_add_two hcb.ne.symm hdb₂ hdc₂ (by omega) (by omega)
      fun _ hzb hzc ↦ by rw [ndeg_delEdge_other hzb hzc]).symm
  obtain ⟨hH₃, hcov₃⟩ := isStarPacking_addEdge_zero_zero hH₂ hpc
    (by rw [ndeg_delEdge_other hpb hpc.ne, ndeg_delEdge_other hpa hpc.ne, hp]) hdc₂
  obtain ⟨hH₄, hcov₄⟩ := isStarPacking_addEdge_zero_zero hH₃ hgab
    (by rw [ndeg_addEdge_other hpa.symm hca.ne.symm, ndeg_delEdge_other hab hca.ne.symm, hda₁])
    (by rw [ndeg_addEdge_other hpb.symm hcb.ne.symm, hdb₂])
  exact ⟨addEdge (addEdge H₂ p c) a b, hH₄, by omega⟩

private theorem swap_p3_leaf {G H : SimpleGraph V} {p a c : V}
    (hH : IsStarPacking G H) (hp : ndeg H p = 0) (hac : H.Adj a c) (hc : ndeg H c = 2)
    (hpc : G.Adj p c) :
    ∃ H', IsStarPacking G H' ∧ (covered H').ncard = (covered H).ncard ∧ ndeg H' a = 0 ∧
      ∀ u v, u ≠ a → u ≠ c → u ≠ p → (H'.Adj u v ↔ H.Adj u v) := by
  have ha := hH.2.2 c a hac.symm hc; have hpa : p ≠ a := by rintro rfl; omega
  set H₁ := delEdge H a c; have hH₁ : IsStarPacking G H₁ := hH.mono_left (delEdge_le H a c)
  have hcov₁ : (covered H₁).ncard + 1 = (covered H).ncard := ncard_covered_delEdge_p3_leaf hH hac hc
  obtain ⟨hH', hcov'⟩ := isStarPacking_addEdge_zero_k2 hH₁ hpc
    (by rw [ndeg_delEdge_other hpa hpc.ne, hp]) (by rw [ndeg_delEdge_right hac, hc])
    fun w hw ↦ by
      rw [ndeg_delEdge_other (fun h ↦ hw.2 (Or.inr ⟨rfl, h⟩)) hw.1.ne.symm]
      exact hH.2.2 c w hw.1 hc
  refine ⟨addEdge H₁ p c, hH', by omega,
    by rw [ndeg_addEdge_other hpa.symm hac.ne, ndeg_delEdge_left hac, ha],
    fun _ _ hua huc hup ↦ by simp only [addEdge, H₁, delEdge, hua, huc, hup, false_and, or_self,
      not_false_eq_true, and_true, and_false, or_false]⟩

private theorem AltList.ncard_I {G H : SimpleGraph V} (hH : IsStarPacking G H)
    (L : AltList G H) : L.I.ncard = (uncovered H).ncard + 2 * L.S.ncard := by
  classical
  let leaves : Finset V := Finset.univ.biUnion fun i : Fin L.cs.length ↦ ({L.a i, L.b i} : Finset V)
  have hI_eq : L.I = uncovered H ∪ (leaves : Set V) := by ext x; simp [AltList.mem_I_iff, leaves]
  have hdisj : Disjoint (uncovered H) (leaves : Set V) := by
    rw [Set.disjoint_left]; intro x hxu hxl
    simp only [uncovered, Set.mem_ofPred_eq] at hxu
    simp only [leaves, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hxl
    rcases hxl with ⟨i, rfl | rfl⟩
    · have := hH.2.2 _ _ (L.adj_a i) (L.deg_c i); omega
    · have := hH.2.2 _ _ (L.adj_b i) (L.deg_c i); omega
  have hleaves : (leaves : Set V).ncard = 2 * L.cs.length := by
    rw [Set.ncard_coe_finset, Finset.card_biUnion]
    · simp only [Finset.card_pair (L.a_ne_b _), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_comm]
    · intro i _ j _ hij
      change Disjoint ({L.a i, L.b i} : Finset V) {L.a j, L.b j}
      simpa only [← Finset.disjoint_coe, Finset.coe_insert, Finset.coe_singleton] using
        L.leaf_disjoint hH hij
  have hS : L.S.ncard = L.cs.length := by
    have hSeq : L.S = (L.cs.toFinset : Set V) := by ext x; simp [AltList.S]
    rw [hSeq, Set.ncard_coe_finset, List.toFinset_card_of_nodup L.nodup]
  rw [hI_eq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hleaves, hS]

/-- Re-routing Lemma A: any vertex `x ∈ L.I_lt k` can be uncovered by a sequence of `P_3` leaf
swaps without changing the covered count or any adjacency outside `L.B_lt k`. -/
private theorem AltList.reroute {G H : SimpleGraph V} (hH : IsStarPacking G H)
    (L : AltList G H) :
    ∀ k x, x ∈ L.I_lt k →
      ∃ H', IsStarPacking G H' ∧ (covered H').ncard = (covered H).ncard ∧ ndeg H' x = 0 ∧
        ∀ u v, u ∉ L.B_lt k → (H'.Adj u v ↔ H.Adj u v) := by
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x hx
    rw [L.mem_I_lt_iff] at hx
    rcases hx with hxu | ⟨i, hik, hxi⟩
    · exact ⟨H, hH, rfl, hxu, fun _ _ _ ↦ Iff.rfl⟩
    · obtain ⟨H₁, hH₁, hcov₁, hdp₁, huntouch₁⟩ :=
      ih i.val hik (L.p i) (L.mem_I_lt_iff.mpr (L.p_mem i))
      have hc_not := L.center_not_mem_B_lt hH i
      have hadj_x₁ : H₁.Adj x (L.cs[i]) := ((huntouch₁ _ x hc_not).mpr
        (by rcases hxi with rfl | rfl; exacts [L.adj_a i, L.adj_b i])).symm
      obtain ⟨H', hH', hcov', hdx', huntouch'⟩ := swap_p3_leaf hH₁ hdp₁ hadj_x₁
        ((ndeg_eq_of_adj_iff (huntouch₁ _ · hc_not)).trans (L.deg_c i)) (L.adj_p i)
      refine ⟨H', hH', hcov'.trans hcov₁, hdx', fun u v hu ↦ ?_⟩
      have hu_i : u ∉ L.B_lt i.val := fun h ↦ hu (L.B_lt_mono (le_of_lt hik) h)
      have huc : u ≠ L.cs[i] := fun h ↦ hu (h ▸ L.mem_B_lt_iff.mpr (Or.inr ⟨i, hik, Or.inl rfl⟩))
      have hux : u ≠ x := fun h ↦ hu (h ▸ L.mem_B_lt_iff.mpr (Or.inr ⟨i, hik, Or.inr hxi⟩))
      have hup : u ≠ L.p i := fun h ↦
        hu_i (h ▸ L.I_lt_subset_B_lt i.val (L.mem_I_lt_iff.mpr (L.p_mem i)))
      exact (huntouch' u v hux huc hup).trans (huntouch₁ u v hu_i)

private theorem AltList.not_adj_I_lt_leaf {G H : SimpleGraph V} (hH : IsStarPacking G H)
    (hmax : ∀ H', IsStarPacking G H' → (covered H').ncard ≤ (covered H).ncard)
    (L : AltList G H) {j : Fin L.cs.length} {x y : V}
    (hx : x ∈ L.I_lt j.val) (hy : y = L.a j ∨ y = L.b j) (hadj : G.Adj x y) : False := by
  obtain ⟨H₁, hH₁, hcov₁, hdx₁, huntouch₁⟩ := L.reroute hH j.val x hx
  have hc_not := L.center_not_mem_B_lt hH j
  have hyc₁ : H₁.Adj y (L.cs[j]) := ((huntouch₁ _ y hc_not).mpr
    (by rcases hy with rfl | rfl; exacts [L.adj_a j, L.adj_b j])).symm
  obtain ⟨H₂, hH₂, hcov₂⟩ := augment_zero_p3_leaf hH₁ hdx₁ hyc₁
    ((ndeg_eq_of_adj_iff (huntouch₁ _ · hc_not)).trans (L.deg_c j)) hadj
  have := hmax _ hH₂; omega

/-- Claim 1: if `H` is a maximum star packing, then `L.I` is an independent set of `G`. -/
private theorem AltList.indep_I {G H : SimpleGraph V} (hH : IsStarPacking G H)
    (hmax : ∀ H', IsStarPacking G H' → (covered H').ncard ≤ (covered H).ncard)
    (L : AltList G H) : L.I.Pairwise fun u v ↦ ¬ G.Adj u v := by
  intro x hx y hy _ hadj
  rcases L.mem_I_iff.mp hx with hxu | ⟨i, hxi⟩ <;> rcases L.mem_I_iff.mp hy with hyu | ⟨j, hyj⟩
  · obtain ⟨hH', hcov'⟩ := isStarPacking_addEdge_zero_zero hH hadj hxu hyu
    have := hmax _ hH'; omega
  · exact L.not_adj_I_lt_leaf hH hmax (Set.mem_union_left _ hxu) hyj hadj
  · exact L.not_adj_I_lt_leaf hH hmax (Set.mem_union_left _ hyu) hxi hadj.symm
  · rcases lt_trichotomy i.val j.val with hij | hij | hji
    · exact L.not_adj_I_lt_leaf hH hmax (L.mem_I_lt_iff.mpr (Or.inr ⟨i, hij, hxi⟩)) hyj hadj
    · have hij' : i = j := Fin.ext hij; subst hij'
      have hgab : G.Adj (L.a i) (L.b i) := by
        rcases hxi with rfl | rfl <;> rcases hyj with rfl | rfl
        exacts [absurd hadj (G.loopless.irrefl _), hadj, hadj.symm,
          absurd hadj (G.loopless.irrefl _)]
      obtain ⟨H₁, hH₁, hcov₁, hdp₁, huntouch₁⟩ :=
        L.reroute hH i.val (L.p i) (L.mem_I_lt_iff.mpr (L.p_mem i))
      have hc_not := L.center_not_mem_B_lt hH i
      obtain ⟨H₂, hH₂, hcov₂⟩ := augment_zero_p3_chord hH₁ hdp₁
        ((ndeg_eq_of_adj_iff (huntouch₁ _ · hc_not)).trans (L.deg_c i))
        ((huntouch₁ _ _ hc_not).mpr (L.adj_a i)) ((huntouch₁ _ _ hc_not).mpr (L.adj_b i))
        (L.a_ne_b i) (L.adj_p i) hgab
      have := hmax _ hH₂; omega
    · exact L.not_adj_I_lt_leaf hH hmax (L.mem_I_lt_iff.mpr (Or.inr ⟨j, hji, hyj⟩)) hxi hadj.symm

/-- Claim 2: for a maximum star packing `H` and a longest alternating discovery list `L`, every
`G`-neighbor of `L.I` lies in `L.S`. -/
private theorem AltList.adj_mem_S {G H : SimpleGraph V} (hH : IsStarPacking G H)
    (hmax : ∀ H', IsStarPacking G H' → (covered H').ncard ≤ (covered H).ncard)
    (L : AltList G H) (hLmax : ∀ L' : AltList G H, L'.cs.length ≤ L.cs.length)
    {x y : V} (hx : x ∈ L.I) (hxy : G.Adj x y) : y ∈ L.S := by
  by_contra hyS
  have hyI : y ∉ L.I := fun hyI ↦ L.indep_I hH hmax hx hyI hxy.ne hxy
  have hyB : y ∉ L.B_lt L.cs.length := by rw [L.B_lt_length, Set.mem_union]; tauto
  have hy_pos : 0 < ndeg H y := by
    by_contra h0; exact hyI (Set.mem_union_left _ (show ndeg H y = 0 by omega))
  have hy_le := hH.2.1 y
  rcases (show ndeg H y = 1 ∨ ndeg H y = 2 by omega) with hy1 | hy2
  · obtain ⟨w, hyw⟩ := (Set.ncard_pos (Set.toFinite _)).mp hy_pos
    have hwB : w ∉ L.B_lt L.cs.length := by
      rw [L.B_lt_length, Set.mem_union]; rintro (hwI | hwS)
      · rcases L.mem_I_iff.mp hwI with hw0 | ⟨j, rfl | rfl⟩
        · exact not_adj_of_ndeg_zero hw0 hyw.symm
        · exact hyS ((unique_neighbor_of_ndeg_one (hH.2.2 _ _ (L.adj_a j) (L.deg_c j))
            hyw.symm (L.adj_a j).symm) ▸ List.getElem_mem j.isLt)
        · exact hyS ((unique_neighbor_of_ndeg_one (hH.2.2 _ _ (L.adj_b j) (L.deg_c j))
            hyw.symm (L.adj_b j).symm) ▸ List.getElem_mem j.isLt)
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwS
        have hns := neighborSet_eq_pair_of_ndeg_two (L.deg_c ⟨j, hj⟩) (L.adj_a ⟨j, hj⟩)
          (L.adj_b ⟨j, hj⟩) (L.a_ne_b ⟨j, hj⟩)
        have hy_pair : y ∈ ({L.a ⟨j, hj⟩, L.b ⟨j, hj⟩} : Set V) := hns ▸ hyw.symm
        exact hyI (L.mem_I_iff.mpr (Or.inr ⟨⟨j, hj⟩, hy_pair⟩))
    obtain ⟨H₁, hH₁, hcov₁, hdx₁, huntouch₁⟩ := L.reroute hH L.cs.length x hx
    have hdeg_y₁ : ndeg H₁ y = 1 := (ndeg_eq_of_adj_iff (huntouch₁ y · hyB)).trans hy1
    have hdeg_w₁ : ndeg H₁ w = ndeg H w := ndeg_eq_of_adj_iff (huntouch₁ w · hwB)
    have hyw₁ : H₁.Adj y w := (huntouch₁ y w hyB).mpr hyw
    have hw_pos := ndeg_pos_of_adj hyw.symm; have hw_le := hH.2.1 w
    rcases (show ndeg H w = 1 ∨ ndeg H w = 2 by omega) with hw1 | hw2
    · obtain ⟨hH₂, hcov₂⟩ := isStarPacking_addEdge_zero_k2 hH₁ hxy hdx₁ hdeg_y₁ fun z hz ↦ by
        have hzw := unique_neighbor_of_ndeg_one hdeg_y₁ hz hyw₁; subst hzw; omega
      have := hmax _ hH₂; omega
    · obtain ⟨H₂, hH₂, hcov₂⟩ := augment_zero_p3_leaf hH₁ hdx₁ hyw₁ (by omega) hxy
      have := hmax _ hH₂; omega
  · obtain ⟨a', b', hab', ha', hb'⟩ := exists_two_neighbors_of_ndeg_two hy2
    have hle := hLmax (L.snoc y a' b' x hyS hy2 ha' hb' hab' hxy hx)
    simp only [AltList.snoc, List.length_append, List.length_singleton] at hle; omega

end StarPacking

/-- **Akiyama–Avis–Era (1980) sufficiency theorem**: if every independent set `I` of a finite
simple graph `G` satisfies `|I| ≤ 2 |N_G(I)|`, then `G` admits a `[1, 2]`-factor. -/
theorem hasGFFactor_one_two_of_forall_indep_le_two_mul {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : ∀ I : Finset V, (I : Set V).Pairwise (fun u v ↦ ¬ G.Adj u v) →
      I.card ≤ 2 * (Finset.univ.filter fun w ↦ ∃ v ∈ I, G.Adj v w).card) :
    G.HasGFFactor (fun _ ↦ 1) (fun _ ↦ 2) := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ H : SimpleGraph V, IsStarPacking G H ∧ (covered H).ncard = k
  obtain ⟨H, hH, hHcard⟩ : P (Nat.findGreatest P (Fintype.card V)) :=
    Nat.findGreatest_spec (Nat.zero_le _) ⟨⊥, isStarPacking_bot G, by simp [covered, ndeg]⟩
  have hmax : ∀ H', IsStarPacking G H' → (covered H').ncard ≤ (covered H).ncard := fun H' hH' ↦ by
    rw [hHcard]
    exact Nat.le_findGreatest
      (by simpa using Set.ncard_le_ncard (Set.subset_univ (covered H')) (Set.toFinite _))
      ⟨H', hH', rfl⟩
  by_cases hU : uncovered H = ∅
  · refine ⟨H, hH.1, fun v ↦ ⟨?_, hH.2.1 v⟩⟩
    by_contra h0
    have hvU : v ∈ uncovered H := show ndeg H v = 0 by change ¬ 1 ≤ ndeg H v at h0; omega
    rw [hU] at hvU; exact hvU
  · have hU_pos : 0 < (uncovered H).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr (Set.ne_empty_iff_nonempty.mp hU)
    let Q : ℕ → Prop := fun n ↦ ∃ L : AltList G H, L.cs.length = n
    obtain ⟨L, hLlen⟩ : Q (Nat.findGreatest Q (Fintype.card V)) :=
      Nat.findGreatest_spec (Nat.zero_le _) ⟨AltList.empty G H, rfl⟩
    have hLmax : ∀ L' : AltList G H, L'.cs.length ≤ L.cs.length := fun L' ↦ by
      rw [hLlen]
      exact Nat.le_findGreatest
        (by rw [← List.toFinset_card_of_nodup L'.nodup]; exact Finset.card_le_univ _) ⟨L', rfl⟩
    let Ifin : Finset V := L.I.toFinset
    have hIfin_coe : (Ifin : Set V) = L.I := Set.coe_toFinset L.I
    have hsub : (Finset.univ.filter fun w ↦ ∃ v ∈ Ifin, G.Adj v w) ⊆ L.S.toFinset := by
      intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
        Ifin] at hw ⊢
      obtain ⟨v, hv, hvw⟩ := hw; exact L.adj_mem_S hH hmax hLmax hv hvw
    have hcard_N : (Finset.univ.filter fun w ↦ ∃ v ∈ Ifin, G.Adj v w).card ≤ L.S.ncard :=
      (Finset.card_le_card hsub).trans_eq (by rw [← Set.ncard_coe_finset, Set.coe_toFinset])
    have hI_le := h Ifin (hIfin_coe ▸ L.indep_I hH hmax)
    have hIfin_card : Ifin.card = L.I.ncard := by rw [← Set.ncard_coe_finset, hIfin_coe]
    have hI_eq := L.ncard_I hH
    omega

/-- **Akiyama–Avis–Era (1980) `[1, 2]`-factor characterization**: a finite simple graph `G` has a
`[1, 2]`-factor if and only if every independent set `I` of `G` satisfies `|I| ≤ 2 |N_G(I)|`. -/
theorem hasGFFactor_one_two_iff_forall_indep_le_two_mul {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.HasGFFactor (fun _ ↦ 1) (fun _ ↦ 2) ↔
      ∀ I : Finset V, (I : Set V).Pairwise (fun u v ↦ ¬ G.Adj u v) →
        I.card ≤ 2 * (Finset.univ.filter fun w ↦ ∃ v ∈ I, G.Adj v w).card := by
  refine ⟨fun ⟨F, hF⟩ I _ ↦ ?_, hasGFFactor_one_two_of_forall_indep_le_two_mul⟩
  classical
  rw [isGFFactor_iff_degree] at hF
  set N : Finset V := Finset.univ.filter fun w ↦ ∃ v ∈ I, G.Adj v w
  have h1 : I.card ≤ ∑ v ∈ I, F.degree v :=
    (by simp : I.card = ∑ _v ∈ I, 1).trans_le (Finset.sum_le_sum fun v _ ↦ (hF.2 v).1)
  have h2 : ∑ v ∈ I, F.degree v = ∑ v ∈ I, ∑ w ∈ N, if F.Adj v w then 1 else 0 := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [_root_.SimpleGraph.degree, ← Finset.card_filter (p := fun w ↦ F.Adj v w) (s := N)]
    congr 1; ext w; simp only [_root_.SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, v, hv, hF.1 h⟩, h⟩, And.right⟩
  have h3 : ∑ w ∈ N, ∑ v ∈ I, (if F.Adj v w then 1 else 0) ≤ 2 * N.card := by
    calc ∑ w ∈ N, ∑ v ∈ I, (if F.Adj v w then 1 else 0)
        ≤ ∑ _w ∈ N, 2 := Finset.sum_le_sum fun w _ ↦ by
          have hle : (I.filter fun v ↦ F.Adj v w).card ≤ (F.neighborFinset w).card :=
            Finset.card_le_card fun v hv ↦
              (_root_.SimpleGraph.mem_neighborFinset F w v).mpr (Finset.mem_filter.mp hv).2.symm
          rw [Finset.sum_boole, Nat.cast_id]; exact hle.trans (hF.2 w).2
      _ = 2 * N.card := by simp [mul_comm]
  rw [h2, Finset.sum_comm] at h1
  exact h1.trans h3

section Witnesses

/-- Positive sharpness witness: the complete graph `K_3` on `Fin 3` admits a `[1, 2]`-factor. -/
theorem hasGFFactor_one_two_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).HasGFFactor (fun _ ↦ 1) (fun _ ↦ 2) :=
  ⟨⊤, (isGFFactor_iff_degree (F := ⊤) (G := ⊤)).mpr ⟨le_rfl, fun v ↦ by fin_cases v <;> decide⟩⟩

/-- Negative sharpness witness: the `4`-vertex star `K_{1,3}` on `Fin 4` admits no `[1, 2]`-factor,
as witnessed by its `3`-element leaf independent set `{1, 2, 3}` with `1`-element neighborhood
`{0}`. -/
theorem not_hasGFFactor_one_two_star_fin_four :
    ¬ (_root_.SimpleGraph.fromRel fun u v : Fin 4 ↦ u = 0 ∧ v ≠ 0).HasGFFactor
      (fun _ ↦ 1) (fun _ ↦ 2) := by
  intro h
  have hI := ((hasGFFactor_one_two_iff_forall_indep_le_two_mul
    (_root_.SimpleGraph.fromRel fun u v : Fin 4 ↦ u = 0 ∧ v ≠ 0)).mp h) ({1, 2, 3} : Finset (Fin 4))
    (by decide)
  exact (by decide : ¬ ({1, 2, 3} : Finset (Fin 4)).card ≤
    2 * (Finset.univ.filter fun w : Fin 4 ↦
      ∃ v ∈ ({1, 2, 3} : Finset (Fin 4)),
        (_root_.SimpleGraph.fromRel fun u v : Fin 4 ↦ u = 0 ∧ v ≠ 0).Adj v w).card) hI

end Witnesses

end SimpleGraph

end PaperLib
