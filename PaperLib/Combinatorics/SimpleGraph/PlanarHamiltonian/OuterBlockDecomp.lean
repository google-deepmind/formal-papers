/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.TuttePathDef
public import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.TwoCutSubdivide

import PaperLib.Combinatorics.SimpleGraph.CycleBlockSplit

/-!
# Outer-Arc Block Decomposition in Circuit Graphs

This module establishes the canonical outer-cycle orientation and the outer-arc single-block
decomposition used when a circuit graph `(G, ν, γ, C)` admits no `(v, e)`-separating `2`-cut:

* `exists_canonical_outer_split`: rotates and possibly reverses the outer cycle `C` into
  `C' = L₁ ++ L₂` with `L₁` running from `v` to `v₀`, `L₂` running from `v₁` to `v₂`,
  `e = s(v₀, v₁)`, `u ∈ L₂ \ {v₁}`, and `2 ≤ L₂.length`.
* `IsBlock.exists_walk_inside_of_walk`: any walk in `H` between two vertices of a block `B` of `H`
  can be replaced by a walk inside `B` using only a subset of its vertices.
* `ncard_attach_block_le_one_of_notMem`: a complement component avoiding a block `B` of `G - L₁`
  has at most one attachment inside `B`.
* `exists_outerBlock_of_no_crossing_veSep`: it suffices to exclude separators between
  `L₁` and the interior of `L₂`.
* `exists_outerBlock_of_no_veSep`: absence of a `(v, e)`-separating set forces the entire arc `L₂`
  to lie in a single block `B` of `G - V(L₁)`, with every vertex outside `B` reaching `v` in
  `G - B`.

## References

* W. T. Tutte, *A theorem on planar graphs*, Trans. Amer. Math. Soc. 82 (1956), 99--116.
* C. Thomassen, *A theorem on paths in planar graphs*, J. Graph Theory 7 (1983), 169--176.
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics 244, Springer,
  2007.
-/

public section

open ChenYuPlanar Complex Function Set _root_.SimpleGraph TauCeti

namespace PaperLib.PlanarHamiltonian

/-! ### 1. Canonical Outer Cycle Split `C' = L₁ ++ L₂` -/

section CanonicalSplit

variable {V : Type*}

private theorem canonical_outer_split_of_lt {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C C' : List V}
    (hCG' : IsCircuitGraph G ν γ C') (hmem' : ∀ x, x ∈ C' ↔ x ∈ C)
    (hedges' : cycleEdgeSet C' = cycleEdgeSet C)
    {v u : V} {e : Sym2 V} {m r : ℕ} (hm1 : m + 1 < C'.length) (hr : r < C'.length)
    (h0 : C'[0]'(by omega) = v) (he' : e = s(C'[m]'(by omega), C'[m + 1]'hm1))
    (hr_eq : C'[r]'hr = u) (hmr : m + 1 < r) :
    ∃ (C'' L₁ L₂ : List V) (hL1 : L₁ ≠ []) (hL2 : L₂ ≠ []),
      IsCircuitGraph G ν γ C'' ∧ (∀ x, x ∈ C'' ↔ x ∈ C) ∧
      cycleEdgeSet C'' = cycleEdgeSet C ∧ C'' = L₁ ++ L₂ ∧
      L₁.head hL1 = v ∧ e = s(L₁.getLast hL1, L₂.head hL2) ∧
      u ∈ L₂ ∧ u ≠ L₂.head hL2 ∧ 2 ≤ L₂.length ∧ G.Adj (L₂.getLast hL2) v := by
  obtain ⟨hnd', -, hadj'⟩ := hCG'.outer.cycle
  let L₁ : List V := C'.take (m + 1)
  let L₂ : List V := C'.drop (m + 1)
  have hL1_len : L₁.length = m + 1 := List.length_take_of_le (by omega)
  have hL2_len : L₂.length = C'.length - (m + 1) := List.length_drop
  have hL1 : L₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hL2 : L₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hL1_head : L₁.head hL1 = v := by
    rw [List.head_eq_getElem_zero]; simp only [L₁, List.getElem_take, h0]
  have hL1_last : L₁.getLast hL1 = C'[m]'(by omega) := by
    rw [List.getLast_eq_getElem]
    simp only [L₁, List.getElem_take, hL1_len, Nat.add_sub_cancel]
  have hL2_head : L₂.head hL2 = C'[m + 1]'hm1 := by
    rw [List.head_eq_getElem_zero]; simp only [L₂, List.getElem_drop, add_zero]
  have hL2_last : L₂.getLast hL2 = C'[C'.length - 1]'(by omega) := by
    rw [List.getLast_eq_getElem]; simp only [L₂, List.getElem_drop, hL2_len]; congr 1; omega
  have hu_L2 : u ∈ L₂ := by
    refine List.mem_iff_getElem.mpr ⟨r - (m + 1), by omega, ?_⟩
    simp only [L₂, List.getElem_drop]
    have hidx : m + 1 + (r - (m + 1)) = r := by omega
    simpa only [hidx] using hr_eq
  have hu_ne_head : u ≠ L₂.head hL2 := fun hEq ↦ by
    have hidx := (List.Nodup.getElem_inj_iff hnd').mp (hr_eq.trans (hEq.trans hL2_head))
    omega
  have hadj_last : G.Adj (L₂.getLast hL2) v := by
    rw [hL2_last, ← h0]
    have hmod : (C'.length - 1 + 1) % C'.length = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    simpa only [hmod] using hadj' (C'.length - 1) (by omega)
  exact ⟨C', L₁, L₂, hL1, hL2, hCG', hmem', hedges', (List.take_append_drop _ _).symm,
    hL1_head, by rw [hL1_last, hL2_head]; exact he', hu_L2, hu_ne_head, by omega, hadj_last⟩

private lemma reverse_rotate_getElem {C0 : List V} (hpos : 0 < C0.length) (t : ℕ)
    (ht : t < C0.length) :
    (C0.reverse.rotate (C0.length - 1))[t]'(by
      simp only [List.length_rotate, List.length_reverse]; exact ht) =
      if ht0 : t = 0 then C0[0]'hpos else C0[C0.length - t]'(by omega) := by
  simp only [List.getElem_rotate, List.length_reverse, List.getElem_reverse]
  split_ifs with ht0
  · subst ht0
    have hmod : (0 + (C0.length - 1)) % C0.length = C0.length - 1 := by
      rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
    simp only [hmod]; congr 1; omega
  · have hmod : (t + (C0.length - 1)) % C0.length = t - 1 := by
      have h1 : t + (C0.length - 1) = C0.length + (t - 1) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simp only [hmod]; congr 1; omega

private theorem canonical_outer_split_rev {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C C0 : List V}
    (hCG0 : IsCircuitGraph G ν γ C0) (hC0_mem : ∀ x, x ∈ C0 ↔ x ∈ C)
    (hC0_edges : cycleEdgeSet C0 = cycleEdgeSet C)
    {v u : V} {e : Sym2 V} (hu_not_e : u ∉ e) {i j : ℕ} (hi : i < C0.length)
    (hj : j < C0.length) (hj_pos : 0 < j) (hC0_0 : C0[0]'(by omega) = v)
    (hu_eq : C0[j]'hj = u) (he_eq : e = s(C0[i]'hi, C0[(i + 1) % C0.length]'(Nat.mod_lt _
      (by omega)))) (hcase : i = C0.length - 1 ∨ (i + 1 < C0.length ∧ j < i)) :
    ∃ (C'' L₁ L₂ : List V) (hL1 : L₁ ≠ []) (hL2 : L₂ ≠ []),
      IsCircuitGraph G ν γ C'' ∧ (∀ x, x ∈ C'' ↔ x ∈ C) ∧
      cycleEdgeSet C'' = cycleEdgeSet C ∧ C'' = L₁ ++ L₂ ∧
      L₁.head hL1 = v ∧ e = s(L₁.getLast hL1, L₂.head hL2) ∧
      u ∈ L₂ ∧ u ≠ L₂.head hL2 ∧ 2 ≤ L₂.length ∧ G.Adj (L₂.getLast hL2) v := by
  obtain ⟨-, hlen3, -⟩ := hCG0.outer.cycle
  let C1 : List V := C0.reverse.rotate (C0.length - 1)
  have hCG1 : IsCircuitGraph G ν γ C1 := hCG0.reverse.rotate (C0.length - 1)
  have hC1_mem : ∀ x, x ∈ C1 ↔ x ∈ C := fun x ↦ by
    simp only [C1, List.mem_rotate, List.mem_reverse, hC0_mem]
  have hC1_edges : cycleEdgeSet C1 = cycleEdgeSet C := by
    simp only [C1, cycleEdgeSet_rotate, cycleEdgeSet_reverse, hC0_edges]
  have hC1_len : C1.length = C0.length := by simp only [C1, List.length_rotate, List.length_reverse]
  have hC1_0 : C1[0]'(by omega) = v := by
    rw [reverse_rotate_getElem (by omega) 0 (by omega)]; simp only [↓reduceDIte, hC0_0]
  have hr_eq : C1[C0.length - j]'(by omega) = u := by
    rw [reverse_rotate_getElem (by omega) (C0.length - j) (by omega)]
    have hne0 : C0.length - j ≠ 0 := by omega
    simp only [hne0, ↓reduceDIte]
    have hidx : C0.length - (C0.length - j) = j := by omega
    simpa only [hidx] using hu_eq
  rcases hcase with hi_last | ⟨hi1, hji⟩
  · have hmod : (i + 1) % C0.length = 0 := by
      rw [hi_last, Nat.sub_add_cancel (by omega), Nat.mod_self]
    simp only [hmod] at he_eq
    have he1 : e = s(C1[0]'(by omega), C1[1]'(by omega)) := by
      rw [he_eq, reverse_rotate_getElem (by omega) 0 (by omega),
        reverse_rotate_getElem (by omega) 1 (by omega)]
      simp only [↓reduceDIte, one_ne_zero]
      have hci : C0[i]'hi = C0[C0.length - 1]'(by omega) := by congr 1
      rw [hci, Sym2.eq_swap]
    have hj_ne : j ≠ C0.length - 1 := fun hEq ↦ hu_not_e (by
      have hcji : C0[j]'hj = C0[i]'hi := by congr 1; omega
      rw [he_eq, ← hu_eq, hcji]; exact Sym2.mem_mk_left _ _)
    exact canonical_outer_split_of_lt hCG1 hC1_mem hC1_edges (m := 0) (r := C0.length - j)
      (by omega) (by omega) hC1_0 he1 hr_eq (by omega)
  · have hmod : (i + 1) % C0.length = i + 1 := Nat.mod_eq_of_lt hi1
    simp only [hmod] at he_eq
    have he1 : e = s(C1[C0.length - (i + 1)]'(by omega),
        C1[C0.length - (i + 1) + 1]'(by omega)) := by
      rw [he_eq, reverse_rotate_getElem (by omega) (C0.length - (i + 1)) (by omega),
        reverse_rotate_getElem (by omega) (C0.length - (i + 1) + 1) (by omega)]
      have h1 : C0.length - (i + 1) ≠ 0 := by omega
      have h2 : C0.length - (i + 1) + 1 ≠ 0 := by omega
      simp only [h1, h2, ↓reduceDIte]
      have ha : C0[C0.length - (C0.length - (i + 1))]'(by omega) = C0[i + 1]'hi1 := by
        congr 1; omega
      have hb : C0[C0.length - (C0.length - (i + 1) + 1)]'(by omega) = C0[i]'hi := by
        congr 1; omega
      rw [ha, hb, Sym2.eq_swap]
    exact canonical_outer_split_of_lt hCG1 hC1_mem hC1_edges
      (m := C0.length - (i + 1)) (r := C0.length - j) (by omega) (by omega) hC1_0 he1 hr_eq
      (by omega)

/-- Canonical orientation of the outer cycle `C` relative to `v, u ∈ C` (`v ≠ u`) and
`e ∈ cycleEdgeSet C` (`u ∉ e`): rotating and possibly reversing `C` yields `C' = L₁ ++ L₂` with
`L₁` starting at `v` and ending at `v₀`, `L₂` starting at `v₁` and ending at `v₂`, `e = s(v₀, v₁)`,
`u ∈ L₂ \ {v₁}`, `u ∉ L₁`, `2 ≤ L₂.length`, and `G.Adj v₂ v`. -/
theorem exists_canonical_outer_split {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C : List V}
    (hCG : IsCircuitGraph G ν γ C)
    {v u : V} (hvC : v ∈ C) (huC : u ∈ C) (hvu : v ≠ u)
    {e : Sym2 V} (heC : e ∈ cycleEdgeSet C) (hu_not_e : u ∉ e) :
    ∃ (C' L₁ L₂ : List V) (hL1 : L₁ ≠ []) (hL2 : L₂ ≠ []),
      IsCircuitGraph G ν γ C' ∧
      (∀ x, x ∈ C' ↔ x ∈ C) ∧
      cycleEdgeSet C' = cycleEdgeSet C ∧
      C' = L₁ ++ L₂ ∧
      L₁.head hL1 = v ∧
      e = s(L₁.getLast hL1, L₂.head hL2) ∧
      u ∈ L₂ ∧ u ≠ L₂.head hL2 ∧
      2 ≤ L₂.length ∧
      G.Adj (L₂.getLast hL2) v := by
  obtain ⟨P, k, hrot, -⟩ := exists_rotate_head hCG.outer.cycle hvC
  let C0 : List V := C.rotate k
  have hCG0 : IsCircuitGraph G ν γ C0 := hCG.rotate k
  have hC0_mem : ∀ x, x ∈ C0 ↔ x ∈ C := fun _ ↦ List.mem_rotate
  have hC0_edges : cycleEdgeSet C0 = cycleEdgeSet C := cycleEdgeSet_rotate C k
  obtain ⟨-, hlen3, -⟩ := hCG0.outer.cycle
  obtain ⟨i, hi, he_eq⟩ := hC0_edges.symm ▸ heC
  obtain ⟨j, hj, hu_eq⟩ := List.mem_iff_getElem.mp ((hC0_mem u).mpr huC)
  have hC0_0 : C0[0]'(by omega) = v := by simp only [C0, hrot, List.getElem_cons_zero]
  have hj_pos : 0 < j := by
    by_contra h0; have hj0 : j = 0 := by omega
    subst hj0; exact hvu (hC0_0.symm.trans hu_eq)
  by_cases hi_last : i = C0.length - 1
  · exact canonical_outer_split_rev hCG0 hC0_mem hC0_edges hu_not_e hi hj hj_pos hC0_0 hu_eq
      he_eq (Or.inl hi_last)
  · have hi1 : i + 1 < C0.length := by omega
    have hmod : (i + 1) % C0.length = i + 1 := Nat.mod_eq_of_lt hi1
    have he_eq' : e = s(C0[i]'hi, C0[i + 1]'hi1) := by simpa only [hmod] using he_eq
    have hj_ne_i : j ≠ i := fun hEq ↦ hu_not_e (by
      have hcji : C0[j]'hj = C0[i]'hi := by congr 1
      rw [he_eq', ← hu_eq, hcji]; exact Sym2.mem_mk_left _ _)
    have hj_ne_i1 : j ≠ i + 1 := fun hEq ↦ hu_not_e (by
      have hcji1 : C0[j]'hj = C0[i + 1]'hi1 := by congr 1
      rw [he_eq', ← hu_eq, hcji1]; exact Sym2.mem_mk_right _ _)
    by_cases hlt : i + 1 < j
    · exact canonical_outer_split_of_lt hCG0 hC0_mem hC0_edges hi1 hj hC0_0 he_eq' hu_eq hlt
    · exact canonical_outer_split_rev hCG0 hC0_mem hC0_edges hu_not_e hi hj hj_pos hC0_0 hu_eq
        he_eq (Or.inr ⟨hi1, by omega⟩)

end CanonicalSplit

/-! ### 2. Block Excursion Excision and Outer-Arc Single-Block Decomposition -/

section OuterBlockLemma

variable {V : Type*}

/-- Any walk starting inside `S` and ending outside `S` has a suffix starting at its last vertex
in `S` whose remaining vertices all lie outside `S`. -/
lemma exists_last_mem_suffix {G : SimpleGraph V} (S : Set V) {a b : V}
    (q : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ (d : V) (q' : G.Walk d b),
      d ∈ S ∧ (∀ z ∈ q'.support, z ∈ q.support) ∧
      (∀ z ∈ q'.support, z ≠ d → z ∉ S) ∧
      ∃ (w : V) (hdw : G.Adj d w) (q'' : G.Walk w b), q' = Walk.cons hdw q'' ∧ w ∉ S := by
  classical
  suffices haux : ∀ (n : ℕ) {a0 : V} (g : G.Walk a0 b), g.length ≤ n → a0 ∈ S →
      ∃ (d : V) (r : G.Walk d b),
        d ∈ S ∧ (∀ z ∈ r.support, z ∈ g.support) ∧
        (∀ z ∈ r.support, z ≠ d → z ∉ S) ∧
        ∃ (w : V) (hdw : G.Adj d w) (r'' : G.Walk w b), r = Walk.cons hdw r'' ∧ w ∉ S from
    haux q.length q le_rfl ha
  intro n
  induction n with
  | zero =>
    intro a0 g hlen ha0
    cases g with
    | nil => exact (hb ha0).elim
    | cons _ _ => simp only [Walk.length_cons] at hlen; omega
  | succ m ihm =>
    intro a0 g hlen ha0
    cases g with
    | nil => exact (hb ha0).elim
    | cons hxy0 g' =>
      rename_i y0
      by_cases hhit' : ∃ z ∈ g'.support, z ∈ S
      · obtain ⟨z0, hz0, hz0S⟩ := hhit'
        have hdrop_len : (g'.dropUntil z0 hz0).length ≤ m := by
          have h1 := g'.length_dropUntil_le_length hz0
          simp only [Walk.length_cons] at hlen; omega
        obtain ⟨d, r, hdS, hr_sub, hr_out, w, hdw, r'', hr_eq, hwS⟩ :=
          ihm (g'.dropUntil z0 hz0) hdrop_len hz0S
        exact ⟨d, r, hdS, fun z hz ↦ List.mem_cons_of_mem a0
          (g'.support_dropUntil_subset_support hz0 (hr_sub z hz)),
          hr_out, w, hdw, r'', hr_eq, hwS⟩
      · push Not at hhit'
        exact ⟨a0, Walk.cons hxy0 g', ha0, fun _ hz ↦ hz, fun z hz hzx ↦
          hhit' z ((List.mem_cons.mp hz).resolve_left hzx),
          y0, hxy0, g', rfl, hhit' y0 g'.start_mem_support⟩

private lemma exists_first_mem_split {H : SimpleGraph V} {B : Set V} {u y0 : V}
    (w : H.Walk u y0) (hu : u ∉ B) (hy0 : y0 ∈ B) :
    ∃ (b : V) (w1 : H.Walk u b) (w2 : H.Walk b y0),
      b ∈ B ∧ w = w1.append w2 ∧ ∀ z ∈ w1.support, z ≠ b → z ∉ B := by
  classical
  induction w with
  | nil => exact (hu hy0).elim
  | @cons u1 u2 y1 hu12 w' ihw =>
    by_cases hu2 : u2 ∈ B
    · refine ⟨u2, Walk.cons hu12 Walk.nil, w', hu2, rfl, fun z hz hzu2 ↦ ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      exact (hz.resolve_right hzu2) ▸ hu
    · obtain ⟨b, w1, w2, hbB, hw_eq, hw1_out⟩ := ihw hu2 hy0
      refine ⟨b, Walk.cons hu12 w1, w2, hbB, by rw [hw_eq]; rfl, fun z hz hzb ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hu
      · exact hw1_out z hz' hzb

private lemma eq_start_of_excursion_bypass {H : SimpleGraph V} {B : Set V} (hB : H.IsBlock B)
    {a a2 b : V} (ha : a ∈ B) (hb : b ∈ B) (ha2 : a2 ∉ B) (h12 : H.Adj a a2)
    (w1 : H.Walk a2 b) (hw1_out : ∀ z ∈ w1.support, z ≠ b → z ∉ B) : b = a := by
  classical
  by_contra hba
  let exc : H.Walk a b := Walk.cons h12 w1
  let excP : H.Walk a b := exc.bypass
  have hexcP_int : ∀ z ∈ excP.support, z ≠ a → z ≠ b → z ∉ B := fun z hz hza hzb ↦ by
    rcases List.mem_cons.mp (exc.support_bypass_subset_support hz) with h1 | h2
    · exact (hza h1).elim
    · exact hw1_out z h2 hzb
  have hexcP_len2 : 2 ≤ excP.length := by
    cases hP0 : excP with
    | nil => exact (hba rfl).elim
    | @cons _ w0 _ _ q0 =>
      cases q0 with
      | nil =>
        have hmem_p : s(a, b) ∈ excP.edges := by
          rw [hP0, Walk.edges_cons, Walk.edges_nil]; exact List.mem_cons_self
        have he_mem : s(a, b) ∈ exc.edges := exc.edges_bypass_subset_edges hmem_p
        rw [Walk.edges_cons, List.mem_cons] at he_mem
        rcases he_mem with hEq | he_w1
        · rcases Sym2.eq_iff.mp hEq with ⟨-, h2⟩ | ⟨h1, -⟩
          · exact (ha2 (h2 ▸ hb)).elim
          · exact (ha2 (h1 ▸ ha)).elim
        · exact (hw1_out a (w1.fst_mem_support_of_mem_edges he_w1) (Ne.symm hba) ha).elim
      | cons _ _ => simp only [Walk.length_cons]; omega
  exact PaperLib.SimpleGraph.no_external_path_of_isBlock hB ha hb excP exc.bypass_isPath
    hexcP_len2 hexcP_int

/-- **Block excursion excision**: if `B` is a block of `H` and `q : H.Walk x y` starts and ends in
`B`, then there exists a walk `r : H.Walk x y` staying entirely inside `B` whose vertex support
is a subset of `q.support`. -/
theorem IsBlock.exists_walk_inside_of_walk {H : SimpleGraph V} {B : Set V} (hB : H.IsBlock B)
    {x y : V} (hx : x ∈ B) (hy : y ∈ B) (q : H.Walk x y) :
    ∃ r : H.Walk x y, ∀ z ∈ r.support, z ∈ B ∧ z ∈ q.support := by
  classical
  suffices h : ∀ (n : ℕ) {a : V} (g : H.Walk a y), g.length ≤ n → a ∈ B →
      ∃ r : H.Walk a y, ∀ z ∈ r.support, z ∈ B ∧ z ∈ g.support from h q.length q le_rfl hx
  intro n
  induction n with
  | zero =>
    intro a g hlen ha
    cases g with
    | nil =>
      refine ⟨Walk.nil, fun z hz ↦ ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at hz
      exact ⟨hz ▸ ha, hz ▸ Walk.start_mem_support _⟩
    | cons _ _ => simp only [Walk.length_cons] at hlen; omega
  | succ m ih =>
    intro a g hlen ha
    cases g with
    | nil =>
      refine ⟨Walk.nil, fun z hz ↦ ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at hz
      exact ⟨hz ▸ ha, hz ▸ Walk.start_mem_support _⟩
    | cons h12 g' =>
      rename_i a2
      simp only [Walk.length_cons] at hlen
      by_cases ha2 : a2 ∈ B
      · obtain ⟨r', hr'⟩ := ih g' (by omega) ha2
        refine ⟨Walk.cons h12 r', fun z hz ↦ ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact ⟨ha, List.mem_cons_self⟩
        · obtain ⟨hzB, hzg'⟩ := hr' z hz'
          exact ⟨hzB, List.mem_cons_of_mem a hzg'⟩
      · obtain ⟨b, w1, w2, hbB, hg'_eq, hw1_out⟩ := exists_first_mem_split g' ha2 hy
        obtain rfl : b = a := eq_start_of_excursion_bypass hB ha hbB ha2 h12 w1 hw1_out
        have hw1_pos : 1 ≤ w1.length := by
          cases w1 with
          | nil => exact (ha2 ha).elim
          | cons _ _ => simp only [Walk.length_cons]; omega
        have hg'_len : g'.length = w1.length + w2.length := by rw [hg'_eq, Walk.length_append]
        obtain ⟨r, hr⟩ := ih w2 (by omega) ha
        refine ⟨r, fun z hz ↦ ?_⟩
        obtain ⟨hzB, hzw2⟩ := hr z hz
        exact ⟨hzB, List.mem_cons_of_mem _ (hg'_eq ▸ (Walk.mem_support_append_iff w1 w2).mpr
          (Or.inr hzw2))⟩

private lemma comp_external_path_length_ge_two [DecidableEq V] {G : SimpleGraph V} {L₁ : List V}
    {B : Set ({w : V | w ∉ L₁} : Set V)} {S : Set V} {w : V}
    (hdisjB : ∀ y ∈ compOf G S w, ∀ h : y ∉ L₁, (⟨y, h⟩ : ({t : V | t ∉ L₁} : Set V)) ∉ B)
    {a' b' : ({t : V | t ∉ L₁} : Set V)} (ha'B : a' ∈ B) (hb'B : b' ∈ B) (ha'S : a'.val ∈ S)
    (hab : a'.val ≠ b'.val) {y₁ y₂ : V} (hy₁ : y₁ ∈ compOf G S w) (hy₂ : y₂ ∈ compOf G S w)
    (hay₁ : G.Adj a'.val y₁) (hby₂ : G.Adj b'.val y₂) (q : G.Walk y₁ y₂)
    (hq : ∀ z ∈ q.support, z ∉ S) (hq_VH : ∀ z ∈ q.support, z ∈ ({t : V | t ∉ L₁} : Set V)) :
    let H := G.induce {t : V | t ∉ L₁}
    let qH : H.Walk ⟨y₁, hq_VH y₁ q.start_mem_support⟩ ⟨y₂, hq_VH y₂ q.end_mem_support⟩ :=
      q.induce _ hq_VH
    let hadj1 : H.Adj a' ⟨y₁, hq_VH y₁ q.start_mem_support⟩ := hay₁
    let hadj2 : H.Adj ⟨y₂, hq_VH y₂ q.end_mem_support⟩ b' := hby₂.symm
    let fullH : H.Walk a' b' := Walk.cons hadj1 (qH.concat hadj2)
    2 ≤ fullH.bypass.length ∧ ∀ z ∈ fullH.bypass.support, z ≠ a' → z ≠ b' → z ∉ B := by
  let V_H : Set V := {t : V | t ∉ L₁}
  let H : SimpleGraph V_H := G.induce V_H
  let qH : H.Walk ⟨y₁, hq_VH y₁ q.start_mem_support⟩ ⟨y₂, hq_VH y₂ q.end_mem_support⟩ :=
    q.induce V_H hq_VH
  let hadj1 : H.Adj a' ⟨y₁, hq_VH y₁ q.start_mem_support⟩ := hay₁
  let hadj2 : H.Adj ⟨y₂, hq_VH y₂ q.end_mem_support⟩ b' := hby₂.symm
  let fullH : H.Walk a' b' := Walk.cons hadj1 (qH.concat hadj2)
  have hqH_sup : qH.support.map Subtype.val = q.support :=
    (Walk.support_map (Embedding.induce V_H).toHom qH).symm.trans
      (congrArg Walk.support (Walk.map_induce q hq_VH))
  refine ⟨?_, fun z hz hza hzb ↦ ?_⟩
  · cases hP0 : fullH.bypass with
    | nil => exact (hab rfl).elim
    | @cons _ c _ _ r =>
      cases r with
      | nil =>
        have hmem_p : s(a', b') ∈ fullH.bypass.edges := by
          rw [hP0, Walk.edges_cons, Walk.edges_nil]; exact List.mem_cons_self
        have he_mem : s(a', b') ∈ fullH.edges := fullH.edges_bypass_subset_edges hmem_p
        simp only [fullH, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append,
          List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he_mem
        rcases he_mem with hEq | hmem_q | hEq
        · rcases Sym2.eq_iff.mp hEq with ⟨-, h2⟩ | ⟨h1, -⟩
          · exact (hdisjB y₁ hy₁ (hq_VH y₁ q.start_mem_support) (h2 ▸ hb'B)).elim
          · exact (hdisjB y₁ hy₁ (hq_VH y₁ q.start_mem_support) (h1 ▸ ha'B)).elim
        · have ha_q : a'.val ∈ q.support :=
            hqH_sup ▸ List.mem_map_of_mem (qH.fst_mem_support_of_mem_edges hmem_q)
          exact (hq a'.val ha_q ha'S).elim
        · rcases Sym2.eq_iff.mp hEq with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact (hdisjB y₂ hy₂ (hq_VH y₂ q.end_mem_support) (h1 ▸ ha'B)).elim
          · exact (hdisjB y₂ hy₂ (hq_VH y₂ q.end_mem_support) (h2 ▸ hb'B)).elim
      | cons _ _ => simp only [Walk.length_cons]; omega
  · have hz_full := fullH.support_bypass_subset_support hz
    simp only [fullH, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hz_full
    rcases hz_full with rfl | hz_q | rfl
    · exact (hza rfl).elim
    · have hz_q' : z.val ∈ q.support := hqH_sup ▸ List.mem_map_of_mem hz_q
      have hz_comp : z.val ∈ compOf G S w :=
        mem_compOf_trans hy₁ ((mem_compOf_iff).mpr ⟨q.takeUntil z.val hz_q', fun t ht ↦
          hq t (q.support_takeUntil_subset_support hz_q' ht)⟩)
      exact hdisjB z.val hz_comp z.property
    · exact (hzb rfl).elim

/-- A component `compOf G S w` disjoint from `L₁` outside a block `B` of `H = G - L₁` has at most
one attachment in `B` (by `no_external_path_of_isBlock`). -/
lemma ncard_attach_block_le_one_of_notMem {G : SimpleGraph V} {L₁ : List V}
    {B : Set ({w : V | w ∉ L₁} : Set V)} (hB : (G.induce {w : V | w ∉ L₁}).IsBlock B)
    {S : Set V} (hL1_sub : ∀ z ∈ L₁, z ∈ S) {w : V}
    (hdisjB : ∀ y ∈ compOf G S w, ∀ h : y ∉ L₁, (⟨y, h⟩ : ({t : V | t ∉ L₁} : Set V)) ∉ B) :
    (attachOf G S w ∩ (Subtype.val '' B)).ncard ≤ 1 := by
  classical
  have hss : (attachOf G S w ∩ (Subtype.val '' B)).Subsingleton := by
    intro a ha b hb
    by_contra hab
    obtain ⟨ha_att, ⟨a', ha'B, rfl⟩⟩ := ha
    obtain ⟨hb_att, ⟨b', hb'B, rfl⟩⟩ := hb
    obtain ⟨haS, y₁, hy₁, hay₁⟩ := (mem_attachOf_iff).mp ha_att
    obtain ⟨-, y₂, hy₂, hby₂⟩ := (mem_attachOf_iff).mp hb_att
    obtain ⟨q, hq⟩ := (mem_compOf_iff).mp (mem_compOf_trans (mem_compOf_symm hy₁) hy₂)
    have hq_VH : ∀ z ∈ q.support, z ∈ ({t : V | t ∉ L₁} : Set V) :=
      fun z hz hzL ↦ hq z hz (hL1_sub z hzL)
    obtain ⟨hlen2, hint⟩ := comp_external_path_length_ge_two hdisjB ha'B hb'B haS hab hy₁ hy₂
      hay₁ hby₂ q hq hq_VH
    exact PaperLib.SimpleGraph.no_external_path_of_isBlock hB ha'B hb'B _ (Walk.bypass_isPath _)
      hlen2 hint
  exact (Set.ncard_le_one_iff hss.finite).mpr fun ha hb ↦ hss ha hb

private lemma outerCut_prefix_walk {G : SimpleGraph V} {L₁ L₂ : List V}
    (hL2_nd : L₂.Nodup) (hL2_VH : ∀ z ∈ L₂, z ∉ L₁) (hL2_chain : IsAdjChain G L₂)
    {k m : ℕ} (hk0 : 0 < k) (hk : k < L₂.length) (hm_lt : m < L₁.length)
    (hm_att : L₁[m]'hm_lt ∈ attachOf G ({t : V | t ∈ L₁} ∪ {L₂[k]'hk}) (L₂[0]'(by omega))) :
    let S_cut : Set V := {t : V | t ∈ L₁} ∪ {L₂[k]'hk}
    let H₁ : Set V := compOf G S_cut (L₂[0]'(by omega))
    (∀ (t : ℕ) (ht : t < k), L₂[t]'(by omega) ∈ H₁) ∧
    ∃ W_wz : G.Walk (L₁[m]'hm_lt) (L₂[k]'hk),
      ∀ t ∈ W_wz.support, t = L₁[m]'hm_lt ∨ t = L₂[k]'hk ∨ t ∈ H₁ := by
  classical
  let S_cut : Set V := {t : V | t ∈ L₁} ∪ {L₂[k]'hk}
  let H₁ : Set V := compOf G S_cut (L₂[0]'(by omega))
  have hnotS : ∀ (t : ℕ) (ht : t < k), L₂[t]'(by omega) ∉ S_cut := fun t ht hm ↦ by
    rcases hm with h1 | h2
    · exact hL2_VH _ (List.getElem_mem _) h1
    · have hidx := (List.Nodup.getElem_inj_iff hL2_nd).mp h2; omega
  have hpre : ∀ (t : ℕ) (ht : t < k), L₂[t]'(by omega) ∈ H₁ := by
    intro t ht
    induction t with
    | zero => exact self_mem_compOf (hnotS 0 hk0)
    | succ s ihs =>
      exact mem_compOf_of_adj (ihs (by omega)) (hL2_chain s (by omega)) (hnotS (s + 1) ht)
  obtain ⟨-, h_w, hh_w_H1, h_adj_w⟩ := (mem_attachOf_iff).mp hm_att
  have h_k1_z : G.Adj (L₂[k - 1]'(by omega)) (L₂[k]'hk) := by
    have hidx : k - 1 + 1 = k := by omega
    simpa only [hidx] using hL2_chain (k - 1) (by omega)
  obtain ⟨q_H1, hq_H1⟩ := (mem_compOf_iff).mp
    (mem_compOf_trans (mem_compOf_symm hh_w_H1) (hpre (k - 1) (by omega)))
  refine ⟨hpre, Walk.cons h_adj_w (q_H1.concat h_k1_z), fun t ht ↦ ?_⟩
  simp only [Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false] at ht
  rcases ht with rfl | ht1 | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (mem_compOf_trans hh_w_H1 ((mem_compOf_iff).mpr
      ⟨q_H1.takeUntil t ht1, fun s hs ↦ hq_H1 s (q_H1.support_takeUntil_subset_support ht1 hs)⟩)))
  · exact Or.inr (Or.inl rfl)

private lemma outerCut_suffix_not_in_comp {G : SimpleGraph V} {L₁ L₂ : List V}
    (hL2_nd : L₂.Nodup) (hL2_VH : ∀ z ∈ L₂, z ∉ L₁) (hL2_chain : IsAdjChain G L₂)
    {k : ℕ} (hk0 : 0 < k) (hk1 : k + 1 < L₂.length)
    (hsep_H : ∀ q : (G.induce {w : V | w ∉ L₁}).Walk
      ⟨L₂[0]'(by omega), hL2_VH _ (List.getElem_mem _)⟩
      ⟨L₂[k + 1]'hk1, hL2_VH _ (List.getElem_mem _)⟩,
      (⟨L₂[k]'(by omega), hL2_VH _ (List.getElem_mem _)⟩ : ({w : V | w ∉ L₁} : Set V)) ∈
        q.support)
    {t : ℕ} (htk : k < t) (ht : t < L₂.length) :
    L₂[t]'ht ∉ compOf G ({x : V | x ∈ L₁} ∪ {L₂[k]'(by omega)}) (L₂[0]'(by omega)) := by
  let S_cut : Set V := {x : V | x ∈ L₁} ∪ {L₂[k]'(by omega)}
  have hnotS : ∀ (s : ℕ) (hsk : k < s) (hsl : s < L₂.length), L₂[s]'hsl ∉ S_cut :=
    fun s hsk hsl hm ↦ by
      rcases hm with h1 | h2
      · exact hL2_VH _ (List.getElem_mem _) h1
      · have hidx := (List.Nodup.getElem_inj_iff hL2_nd).mp h2; omega
  have hback : ∀ (s : ℕ) (hs : k + 1 ≤ s) (hsl : s < L₂.length),
      ∃ g : G.Walk (L₂[s]'hsl) (L₂[k + 1]'hk1), ∀ x ∈ g.support, x ∉ S_cut := by
    intro s
    induction s with
    | zero => intro hs; omega
    | succ r ihr =>
      intro hs hsl
      by_cases hr : r = k
      · subst hr
        refine ⟨Walk.nil, fun x hx ↦ ?_⟩
        simp only [Walk.support_nil, List.mem_singleton] at hx
        exact hx ▸ hnotS (r + 1) (by omega) hsl
      · obtain ⟨g', hg'⟩ := ihr (by omega) (by omega)
        refine ⟨Walk.cons (hL2_chain r (by omega)).symm g', fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hnotS (r + 1) (by omega) hsl
        · exact hg' x hx'
  intro hmem
  obtain ⟨q, hq⟩ := (mem_compOf_iff).mp hmem
  obtain ⟨g, hg⟩ := hback t (by omega) ht
  let qtot : G.Walk (L₂[0]'(by omega)) (L₂[k + 1]'hk1) := q.append g
  have hqtot_notS : ∀ x ∈ qtot.support, x ∉ S_cut := fun x hx ↦
    ((Walk.mem_support_append_iff q g).mp hx).elim (hq x) (hg x)
  let qH := qtot.induce {w : V | w ∉ L₁} fun x hx hx1 ↦ hqtot_notS x hx (Or.inl hx1)
  have hqH_sup : qH.support.map Subtype.val = qtot.support :=
    (Walk.support_map (Embedding.induce {w : V | w ∉ L₁}).toHom qH).symm.trans
      (congrArg Walk.support (Walk.map_induce qtot _))
  exact hqtot_notS (L₂[k]'(by omega)) (hqH_sup ▸ List.mem_map_of_mem (hsep_H qH)) (Or.inr rfl)

private lemma outerCut_hpL_idx {G : SimpleGraph V} {C : List V} {w z : V} {m n : ℕ}
    (hm : m < n) (hn : n < C.length) {pL : G.Walk w z}
    (hpL_supp : pL.support = (C.rotate m).take (n - m + 1)) (t : V) :
    t ∈ pL.support ↔ ∃ r : ℕ, m ≤ r ∧ r ≤ n ∧ ∃ hr : r < C.length, C[r]'hr = t := by
  simp only [hpL_supp, List.mem_iff_getElem, List.length_take, List.getElem_take,
    List.getElem_rotate, List.length_rotate]
  constructor
  · rintro ⟨s, hs, hst⟩
    have hs' : s ≤ n - m := by omega
    refine ⟨s + m, by omega, by omega, by omega, ?_⟩
    simpa only [Nat.mod_eq_of_lt (by omega : s + m < C.length)] using hst
  · rintro ⟨r, hmr, hrn, hr, hrt⟩
    refine ⟨r - m, by omega, ?_⟩
    have hidx : (r - m + m) % C.length = r := by
      rw [Nat.sub_add_cancel hmr, Nat.mod_eq_of_lt hr]
    simpa only [hidx] using hrt

private lemma outerCut_hpR_idx {G : SimpleGraph V} {C : List V} (hC_nd : C.Nodup)
    {w z : V} {m n : ℕ} (hm : m < n) (hn : n < C.length)
    (hCm : C[m]'(by omega) = w) (hCn : C[n]'hn = z)
    {pL pR : G.Walk w z}
    (hcov : ∀ x, x ∈ C ↔ x ∈ pL.support ∨ x ∈ pR.support)
    (hinter : ∀ x, x ∈ pL.support → x ∈ pR.support → x = w ∨ x = z)
    (hpL_idx : ∀ t, t ∈ pL.support ↔ ∃ r : ℕ, m ≤ r ∧ r ≤ n ∧ ∃ hr : r < C.length, C[r]'hr = t)
    (t : V) :
    t ∈ pR.support ↔
      (∃ r : ℕ, r ≤ m ∧ ∃ hr : r < C.length, C[r]'hr = t) ∨
      (∃ r : ℕ, n ≤ r ∧ ∃ hr : r < C.length, C[r]'hr = t) := by
  constructor
  · intro htR
    obtain ⟨r, hr, hrt⟩ := List.mem_iff_getElem.mp ((hcov t).mpr (Or.inr htR))
    by_cases h1 : r ≤ m
    · exact Or.inl ⟨r, h1, hr, hrt⟩
    · by_cases h2 : n ≤ r
      · exact Or.inr ⟨r, h2, hr, hrt⟩
      · exfalso
        have htL : t ∈ pL.support := (hpL_idx t).mpr ⟨r, by omega, by omega, hr, hrt⟩
        rcases hinter t htL htR with rfl | rfl
        · have hidx := (List.Nodup.getElem_inj_iff hC_nd).mp (hrt.trans hCm.symm); omega
        · have hidx := (List.Nodup.getElem_inj_iff hC_nd).mp (hrt.trans hCn.symm); omega
  · rintro (⟨r, hrm, hr, rfl⟩ | ⟨r, hnr, hr, rfl⟩)
    · by_cases hrm' : r = m
      · subst hrm'; rw [hCm]; exact pR.start_mem_support
      · refine ((hcov _).mp (List.getElem_mem hr)).resolve_left fun hL ↦ ?_
        obtain ⟨r', hr'm, -, _, hEq⟩ := (hpL_idx _).mp hL
        have hidx := (List.Nodup.getElem_inj_iff hC_nd).mp hEq; omega
    · by_cases hnr' : r = n
      · subst hnr'; rw [hCn]; exact pR.end_mem_support
      · refine ((hcov _).mp (List.getElem_mem hr)).resolve_left fun hL ↦ ?_
        obtain ⟨r', -, hr'n, _, hEq⟩ := (hpL_idx _).mp hL
        have hidx := (List.Nodup.getElem_inj_iff hC_nd).mp hEq; omega

private lemma outerCut_mem_and_notMem_M {G : SimpleGraph V} {C L₁ L₂ : List V}
    (hC_nd : C.Nodup) (hC_eq : C = L₁ ++ L₂) {k m : ℕ} (hk0 : 0 < k) (hk : k < L₂.length)
    (hm_lt : m < L₁.length)
    (hL2_pre_in_H1 : ∀ (t : ℕ) (ht : t < k),
      L₂[t]'(by omega) ∈ compOf G ({x : V | x ∈ L₁} ∪ {L₂[k]'hk}) (L₂[0]'(by omega)))
    (hL2_post_not_H1 : ∀ (t : ℕ), k < t → ∀ (ht : t < L₂.length),
      L₂[t]'ht ∉ compOf G ({x : V | x ∈ L₁} ∪ {L₂[k]'hk}) (L₂[0]'(by omega))) :
    let H₁ := compOf G ({x : V | x ∈ L₁} ∪ {L₂[k]'hk}) (L₂[0]'(by omega))
    let M_side : Set V := H₁ ∪ {t : V | ∃ j : ℕ, m < j ∧ ∃ hj : j < L₁.length, L₁[j]'hj = t}
    (∀ a, a ≠ L₁[m]'hm_lt → a ≠ L₂[k]'hk →
      (∃ r : ℕ, m ≤ r ∧ r ≤ L₁.length + k ∧ ∃ hr : r < C.length, C[r]'hr = a) → a ∈ M_side) ∧
    (∀ c, c ≠ L₁[m]'hm_lt → c ≠ L₂[k]'hk →
      ((∃ r : ℕ, r ≤ m ∧ ∃ hr : r < C.length, C[r]'hr = c) ∨
       (∃ r : ℕ, L₁.length + k ≤ r ∧ ∃ hr : r < C.length, C[r]'hr = c)) → c ∉ M_side) := by
  have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
  have hC_L1 : ∀ (i : ℕ) (hi : i < L₁.length), C[i]'(by omega) = L₁[i]'hi := fun i hi ↦ by
    simp only [hC_eq, List.getElem_append_left hi]
  have hC_L2 : ∀ (s : ℕ) (hs : s < L₂.length), C[L₁.length + s]'(by omega) = L₂[s]'hs :=
    fun s hs ↦ by
      simp only [hC_eq, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  refine ⟨fun a haw haz ⟨r, hmr, hrk, hr, hrt⟩ ↦ ?_, fun c hcw hcz hcR ↦ ?_⟩
  · have hrm : m < r := by
      by_contra h; have hEq : r = m := by omega
      subst r; exact haw (hrt.symm.trans (hC_L1 m hm_lt))
    have hrk' : r < L₁.length + k := by
      by_contra h; have hEq : r = L₁.length + k := by omega
      subst r; exact haz (hrt.symm.trans (hC_L2 k hk))
    by_cases hr1 : r < L₁.length
    · exact Or.inr ⟨r, hrm, hr1, (hC_L1 r hr1).symm.trans hrt⟩
    · left
      have ht_eq : L₂[r - L₁.length]'(by omega) = a := by
        rw [← hC_L2 (r - L₁.length) (by omega)]
        have hidx : L₁.length + (r - L₁.length) = r := by omega
        simpa only [hidx] using hrt
      exact ht_eq ▸ hL2_pre_in_H1 (r - L₁.length) (by omega)
  · rcases hcR with ⟨r, hrm, hr, hrt⟩ | ⟨r, hkr, hr, hrt⟩
    · have hrm' : r < m := by
        by_contra h; have hEq : r = m := by omega
        subst r; exact hcw (hrt.symm.trans (hC_L1 m hm_lt))
      rintro (hcH | ⟨j, hmj, hj, hjc⟩)
      · have hc_L1 : c ∈ L₁ := by
          rw [← hrt, hC_L1 r (by omega)]; exact List.getElem_mem _
        exact (notMem_of_mem_compOf hcH).right (Or.inl hc_L1)
      · have hidx := (List.Nodup.getElem_inj_iff hC_nd).mp
          (hrt.trans (hjc.symm.trans (hC_L1 j hj).symm)); omega
    · have hkr' : L₁.length + k < r := by
        by_contra h; have hEq : r = L₁.length + k := by omega
        subst r; exact hcz (hrt.symm.trans (hC_L2 k hk))
      rintro (hcH | ⟨j, -, hj, hjc⟩)
      · have hc_L2 : L₂[r - L₁.length]'(by omega) = c := by
          rw [← hC_L2 (r - L₁.length) (by omega)]
          have hidx : L₁.length + (r - L₁.length) = r := by omega
          simpa only [hidx] using hrt
        exact hL2_post_not_H1 (r - L₁.length) (by omega) (by omega) (hc_L2 ▸ hcH)
      · have hidx := (List.Nodup.getElem_inj_iff hC_nd).mp
          (hrt.trans (hjc.symm.trans (hC_L1 j hj).symm)); omega

private lemma outerCut_left_subset_V2 {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hC_eq : C = L₁ ++ L₂) {k m : ℕ} (hk0 : 0 < k)
    (hk : k < L₂.length) (hm_lt : m < L₁.length)
    (hm_min : ∀ j (hj : j < L₁.length),
      L₁[j]'hj ∈ attachOf G ({x : V | x ∈ L₁} ∪ {L₂[k]'hk}) (L₂[0]'(by omega)) → m ≤ j)
    {W_wz : G.Walk (L₁[m]'hm_lt) (L₂[k]'hk)}
    (hW_sub : ∀ t ∈ W_wz.support, t = L₁[m]'hm_lt ∨ t = L₂[k]'hk ∨
      t ∈ compOf G ({x : V | x ∈ L₁} ∪ {L₂[k]'hk}) (L₂[0]'(by omega)))
    (hL2_pre_in_H1 : ∀ (t : ℕ) (ht : t < k),
      L₂[t]'(by omega) ∈ compOf G ({x : V | x ∈ L₁} ∪ {L₂[k]'hk}) (L₂[0]'(by omega)))
    (hL2_post_not_H1 : ∀ (t : ℕ), k < t → ∀ (ht : t < L₂.length),
      L₂[t]'ht ∉ compOf G ({x : V | x ∈ L₁} ∪ {L₂[k]'hk}) (L₂[0]'(by omega)))
    {pL pR : G.Walk (L₁[m]'hm_lt) (L₂[k]'hk)}
    (hpL_idx : ∀ t, t ∈ pL.support ↔
      ∃ r : ℕ, m ≤ r ∧ r ≤ L₁.length + k ∧ ∃ hr : r < C.length, C[r]'hr = t)
    (hpR_idx : ∀ t, t ∈ pR.support ↔
      (∃ r : ℕ, r ≤ m ∧ ∃ hr : r < C.length, C[r]'hr = t) ∨
      (∃ r : ℕ, L₁.length + k ≤ r ∧ ∃ hr : r < C.length, C[r]'hr = t)) :
    ∀ a ∈ pL.support, a ∉ {t : V | ∃ c ∈ pR.support, c ≠ L₁[m]'hm_lt ∧ c ≠ L₂[k]'hk ∧
      t ∈ compOf G ({L₁[m]'hm_lt, L₂[k]'hk} : Set V) c} := by
  let w := L₁[m]'hm_lt; let z := L₂[k]'hk
  let S_cut : Set V := {x : V | x ∈ L₁} ∪ {z}
  let H₁ : Set V := compOf G S_cut (L₂[0]'(by omega))
  let M_side : Set V := H₁ ∪ {t : V | ∃ j : ℕ, m < j ∧ ∃ hj : j < L₁.length, L₁[j]'hj = t}
  have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
  have hC_L1 : ∀ (i : ℕ) (hi : i < L₁.length), C[i]'(by omega) = L₁[i]'hi := fun i hi ↦ by
    simp only [hC_eq, List.getElem_append_left hi]
  have hC_L2 : ∀ (s : ℕ) (hs : s < L₂.length), C[L₁.length + s]'(by omega) = L₂[s]'hs :=
    fun s hs ↦ by
      simp only [hC_eq, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  obtain ⟨hC_nd, -, -⟩ := hCG.outer.cycle
  obtain ⟨hmem_M, hnotMem_M⟩ := outerCut_mem_and_notMem_M hC_nd hC_eq hk0 hk hm_lt
    hL2_pre_in_H1 hL2_post_not_H1
  rintro a haL ⟨c, hcR, hcw, hcz, ha_comp⟩
  by_cases haw : a = w
  · exact (notMem_of_mem_compOf ha_comp).right (haw ▸ Or.inl rfl)
  by_cases haz : a = z
  · exact (notMem_of_mem_compOf ha_comp).right (haz ▸ Or.inr rfl)
  obtain ⟨q, hq⟩ := (mem_compOf_iff).mp (mem_compOf_symm ha_comp)
  obtain ⟨d, q', hdM, hq'_sub, hq'_out, b0, hdb0, _, hq'_eq, hb0_notM⟩ :=
    exists_last_mem_suffix M_side q (hmem_M a haw haz ((hpL_idx a).mp haL))
      (hnotMem_M c hcw hcz ((hpR_idx c).mp hcR))
  have hq'_not_wz : ∀ t ∈ q'.support, t ≠ w ∧ t ≠ z := fun t ht ↦
    ⟨fun h ↦ hq t (hq'_sub t ht) (Or.inl h), fun h ↦ hq t (hq'_sub t ht) (Or.inr h)⟩
  have hd_notH1 : d ∉ H₁ := fun hdH1 ↦ by
    have hb0_mem : b0 ∈ q'.support := by
      rw [hq'_eq, Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
    obtain ⟨hb0w, hb0z⟩ := hq'_not_wz b0 hb0_mem
    have hb0_S : b0 ∈ S_cut := by
      by_contra h; exact hb0_notM (Or.inl (mem_compOf_of_adj hdH1 hdb0 h))
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hb0_S.resolve_right hb0z)
    have hmj : m ≤ j := hm_min j hj ((mem_attachOf_iff).mpr
      ⟨Or.inl (List.getElem_mem hj), d, hdH1, hdb0.symm⟩)
    have hjm : j ≠ m := fun hEq ↦ hb0w (by subst hEq; rfl)
    exact hb0_notM (Or.inr ⟨j, by omega, hj, rfl⟩)
  obtain ⟨j, hmj, hj, hjd⟩ := hdM.resolve_left hd_notH1
  have hdisj : ∀ t ∈ q'.support, t ∉ W_wz.support := fun t ht htW ↦ by
    rcases hW_sub t htW with rfl | rfl | htH1
    · exact (hq'_not_wz w ht).left rfl
    · exact (hq'_not_wz z ht).right rfl
    · by_cases htd : t = d
      · exact hd_notH1 (htd ▸ htH1)
      · exact hq'_out t ht htd (Or.inl htH1)
  rcases (hpR_idx c).mp hcR with ⟨r, hrm, hr, hrt⟩ | ⟨r, hkr, hr, hrt⟩
  · have hrm' : r < m := by
      by_contra h; have hEq : r = m := by omega
      subst r; exact hcw (hrt.symm.trans (hC_L1 m hm_lt))
    obtain ⟨t, ht1, ht2⟩ := hCG.outer.exists_mem_support_of_alternating
      (i := r) (j := m) (k := j) (l := L₁.length + k) hrm' hmj (by omega) (by omega)
      (q'.reverse.copy hrt.symm (hjd.symm.trans (hC_L1 j hj).symm))
      (W_wz.copy (hC_L1 m hm_lt).symm (hC_L2 k hk).symm)
    simp only [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at ht1 ht2
    exact hdisj t ht1 ht2
  · have hkr' : L₁.length + k < r := by
      by_contra h; have hEq : r = L₁.length + k := by omega
      subst r; exact hcz (hrt.symm.trans (hC_L2 k hk))
    obtain ⟨t, ht1, ht2⟩ := hCG.outer.exists_mem_support_of_alternating
      (i := m) (j := j) (k := L₁.length + k) (l := r) hmj (by omega) hkr' hr
      (W_wz.copy (hC_L1 m hm_lt).symm (hC_L2 k hk).symm)
      (q'.copy (hjd.symm.trans (hC_L1 j hj).symm) hrt.symm)
    simp only [Walk.support_copy] at ht1 ht2
    exact hdisj t ht2 ht1

private lemma three_le_support_length_of_mem {G : SimpleGraph V} {x y z : V}
    {p : G.Walk x y} (hnd : p.support.Nodup) (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    (hz : z ∈ p.support) : 3 ≤ p.support.length := by
  classical
  have hsub : ({x, z, y} : Finset V) ⊆ p.support.toFinset := fun t ht ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rw [List.mem_toFinset]
    rcases ht with rfl | rfl | rfl
    · exact p.start_mem_support
    · exact hz
    · exact p.end_mem_support
  have hcard3 : ({x, z, y} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hzx.symm, hxy⟩),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hzy),
      Finset.card_singleton]
  have hle := Finset.card_le_card hsub
  rwa [hcard3, List.toFinset_card_of_nodup hnd] at hle

private lemma outerCut_edge_mem_pL {G : SimpleGraph V} {C L₁ L₂ : List V} (hL1 : L₁ ≠ [])
    (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂) (hL2_nd : L₂.Nodup) (hL2_VH : ∀ z ∈ L₂, z ∉ L₁)
    {e : Sym2 V} (he : e = s(L₁.getLast hL1, L₂.head hL2)) {k m : ℕ} (hk0 : 0 < k)
    (hk : k < L₂.length) (hm_lt : m < L₁.length) {pL pR : G.Walk (L₁[m]'hm_lt) (L₂[k]'hk)}
    (hcovE : ∀ e', e' ∈ cycleEdgeSet C ↔ e' ∈ pL.edges ∨ e' ∈ pR.edges)
    (hinter : ∀ t, t ∈ pL.support → t ∈ pR.support → t = L₁[m]'hm_lt ∨ t = L₂[k]'hk)
    (hpL_idx : ∀ t, t ∈ pL.support ↔
      ∃ r : ℕ, m ≤ r ∧ r ≤ L₁.length + k ∧ ∃ hr : r < C.length, C[r]'hr = t) :
    e ∈ pL.edges := by
  have hL1_pos : 0 < L₁.length := List.length_pos_iff.mpr hL1
  have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
  have hC_L1 : ∀ (i : ℕ) (hi : i < L₁.length), C[i]'(by omega) = L₁[i]'hi := fun i hi ↦ by
    simp only [hC_eq, List.getElem_append_left hi]
  have hC_L2 : ∀ (s : ℕ) (hs : s < L₂.length), C[L₁.length + s]'(by omega) = L₂[s]'hs :=
    fun s hs ↦ by
      simp only [hC_eq, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have he_in_C : e ∈ cycleEdgeSet C := by
    refine ⟨L₁.length - 1, by omega, ?_⟩
    have hmod : (L₁.length - 1 + 1) % C.length = L₁.length := by
      rw [Nat.sub_add_cancel hL1_pos, Nat.mod_eq_of_lt (by omega)]
    have h1 : C[L₁.length - 1]'(by omega) = L₁.getLast hL1 := by
      rw [hC_L1 (L₁.length - 1) (by omega), ← List.getLast_eq_getElem hL1]
    have h2 : C[L₁.length]'(by omega) = L₂.head hL2 := by
      rw [List.head_eq_getElem_zero hL2]; simpa only [add_zero] using hC_L2 0 (by omega)
    simp only [hmod, h1, h2, he]
  refine ((hcovE e).mp he_in_C).resolve_right fun heR ↦ ?_
  have hv1_R : L₂[0]'(by omega) ∈ pR.support := by
    have he' : s(L₁.getLast hL1, L₂[0]'(by omega)) ∈ pR.edges := by
      rwa [he, List.head_eq_getElem_zero hL2] at heR
    exact pR.snd_mem_support_of_mem_edges he'
  have hv1_L : L₂[0]'(by omega) ∈ pL.support := (hpL_idx _).mpr ⟨L₁.length, by omega, by omega,
    by omega, by simpa only [add_zero] using hC_L2 0 (by omega)⟩
  rcases hinter _ hv1_L hv1_R with h1 | h2
  · exact hL2_VH _ (List.getElem_mem _) (h1 ▸ List.getElem_mem hm_lt)
  · have hidx := (List.Nodup.getElem_inj_iff hL2_nd).mp h2; omega

private lemma outerCut_assemble_veSep {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL1 : L₁ ≠ []) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {v : V} (hv : L₁.head hL1 = v) {e : Sym2 V} (he : e = s(L₁.getLast hL1, L₂.head hL2))
    (hL2_nd : L₂.Nodup) (hL2_VH : ∀ z ∈ L₂, z ∉ L₁) {k m : ℕ} (hk0 : 0 < k)
    (hk1 : k + 1 < L₂.length) (hm_lt : m < L₁.length)
    (hm_min : ∀ j (hj : j < L₁.length),
      L₁[j]'hj ∈ attachOf G ({t : V | t ∈ L₁} ∪ {L₂[k]'(by omega)}) (L₂[0]'(by omega)) → m ≤ j)
    {W_wz : G.Walk (L₁[m]'hm_lt) (L₂[k]'(by omega))}
    (hW_sub : ∀ t ∈ W_wz.support, t = L₁[m]'hm_lt ∨ t = L₂[k]'(by omega) ∨
      t ∈ compOf G ({x : V | x ∈ L₁} ∪ {L₂[k]'(by omega)}) (L₂[0]'(by omega)))
    (hL2_pre : ∀ (t : ℕ) (ht : t < k),
      L₂[t]'(by omega) ∈ compOf G ({x : V | x ∈ L₁} ∪ {L₂[k]'(by omega)}) (L₂[0]'(by omega)))
    (hL2_post : ∀ (t : ℕ), k < t → ∀ (ht : t < L₂.length),
      L₂[t]'ht ∉ compOf G ({x : V | x ∈ L₁} ∪ {L₂[k]'(by omega)}) (L₂[0]'(by omega))) :
    ∃ (pL pR : G.Walk (L₁[m]'hm_lt) (L₂[k]'(by omega))) (V₂ : Set V),
      IsVESeparatingSet G C v e (L₁[m]'hm_lt) (L₂[k]'(by omega)) pL pR V₂ := by
  obtain ⟨hC_nd, -, -⟩ := hCG.outer.cycle
  have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
  have hL1_pos : 0 < L₁.length := List.length_pos_iff.mpr hL1
  have hC_L1 : ∀ (i : ℕ) (hi : i < L₁.length), C[i]'(by omega) = L₁[i]'hi := fun i hi ↦ by
    simp only [hC_eq, List.getElem_append_left hi]
  have hC_L2 : ∀ (s : ℕ) (hs : s < L₂.length), C[L₁.length + s]'(by omega) = L₂[s]'hs :=
    fun s hs ↦ by
      simp only [hC_eq, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hCm_len : (C.rotate m).length = C.length := List.length_rotate C m
  obtain ⟨pL0, pR0, hpL0, hpR0, hpL0_supp, -, hinter0, hcovV0, hcovE0, hdisjE0⟩ :=
    (hCG.outer.cycle.rotate m).split_at_zero_k (k := L₁.length + k - m) (by omega) (by omega)
  have hCm0 : (C.rotate m)[0]'(by omega) = L₁[m]'hm_lt := by
    simp only [List.getElem_rotate, zero_add, Nat.mod_eq_of_lt (by omega : m < C.length),
      hC_L1 m hm_lt]
  have hCmk : (C.rotate m)[L₁.length + k - m]'(by omega) = L₂[k]'(by omega) := by
    simp only [List.getElem_rotate]
    have hmod : (L₁.length + k - m + m) % C.length = L₁.length + k := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [hmod, hC_L2 k (by omega)]
  let pL : G.Walk (L₁[m]'hm_lt) (L₂[k]'(by omega)) := pL0.copy hCm0 hCmk
  let pR : G.Walk (L₁[m]'hm_lt) (L₂[k]'(by omega)) := pR0.copy hCm0 hCmk
  have hcovV : ∀ x, x ∈ C ↔ x ∈ pL.support ∨ x ∈ pR.support := fun x ↦ by
    simp only [pL, pR, Walk.support_copy, ← hcovV0 x, List.mem_rotate]
  have hinter : ∀ t, t ∈ pL.support → t ∈ pR.support →
      t = L₁[m]'hm_lt ∨ t = L₂[k]'(by omega) := fun t h1 h2 ↦ by
    rw [Walk.support_copy] at h1 h2; simpa only [hCm0, hCmk] using hinter0 t h1 h2
  have hpL_idx := outerCut_hpL_idx (C := C) (pL := pL) (m := m) (n := L₁.length + k) (by omega)
    (by omega) (by rw [Walk.support_copy]; exact hpL0_supp)
  have hpR_idx := outerCut_hpR_idx hC_nd (by omega) (by omega) (hC_L1 m hm_lt) (hC_L2 k (by omega))
    hcovV hinter hpL_idx
  let U₁ : Set V := {t : V | ∃ c ∈ pR.support, c ≠ L₁[m]'hm_lt ∧ c ≠ L₂[k]'(by omega) ∧
    t ∈ compOf G ({L₁[m]'hm_lt, L₂[k]'(by omega)} : Set V) c}
  have hwz : L₁[m]'hm_lt ≠ L₂[k]'(by omega) := fun h ↦
    hL2_VH _ (List.getElem_mem _) (h ▸ List.getElem_mem hm_lt)
  have hv2_R : L₂[k + 1]'hk1 ∈ pR.support :=
    (hpR_idx _).mpr (Or.inr ⟨L₁.length + (k + 1), by omega, by omega, hC_L2 (k + 1) hk1⟩)
  have hv2w : L₂[k + 1]'hk1 ≠ L₁[m]'hm_lt := fun h ↦
    hL2_VH _ (List.getElem_mem _) (h ▸ List.getElem_mem hm_lt)
  have hv2z : L₂[k + 1]'hk1 ≠ L₂[k]'(by omega) := fun h ↦ by
    have hidx := (List.Nodup.getElem_inj_iff hL2_nd).mp h; omega
  have hcovE : ∀ e', e' ∈ cycleEdgeSet C ↔ e' ∈ pL.edges ∨ e' ∈ pR.edges := fun e' ↦ by
    simp only [pL, pR, Walk.edges_copy, ← hcovE0 e', cycleEdgeSet_rotate]
  refine ⟨pL, pR, U₁ᶜ,
    { ne := hwz
      left_mem_cycle := by rw [← hC_L1 m hm_lt]; exact List.getElem_mem _
      right_mem_cycle := by rw [← hC_L2 k (by omega)]; exact List.getElem_mem _
      isPath_left := by rw [Walk.isPath_def, Walk.support_copy]; exact hpL0.support_nodup
      isPath_right := by rw [Walk.isPath_def, Walk.support_copy]; exact hpR0.support_nodup
      inter_support_eq := hinter
      mem_cycleEdgeSet_iff := hcovE
      disjoint_edges := fun e' h1 h2 ↦ by rw [Walk.edges_copy] at h1 h2; exact hdisjE0 e' h1 h2
      edge_mem_left := outerCut_edge_mem_pL hL1 hL2 hC_eq hL2_nd hL2_VH he hk0 (by omega) hm_lt
        hcovE hinter hpL_idx
      vertex_mem_right := (hpR_idx v).mpr (Or.inl ⟨0, Nat.zero_le m, by omega, by
        rw [hC_L1 0 hL1_pos, ← List.head_eq_getElem_zero hL1, hv]⟩)
      three_le_left_support_length := three_le_support_length_of_mem (z := L₂[0]'(by omega))
        (by rw [Walk.support_copy]; exact hpL0.support_nodup) hwz
        (fun h ↦ hL2_VH _ (List.getElem_mem _) (h ▸ List.getElem_mem hm_lt))
        (fun h ↦ by have hidx := (List.Nodup.getElem_inj_iff hL2_nd).mp h; omega)
        ((hpL_idx _).mpr ⟨L₁.length, by omega, by omega, by omega,
          by simpa only [add_zero] using hC_L2 0 (by omega)⟩)
      three_le_right_support_length := three_le_support_length_of_mem
        (by rw [Walk.support_copy]; exact hpR0.support_nodup) hwz hv2w hv2z hv2_R
      left_support_subset := outerCut_left_subset_V2 hCG hC_eq hk0 (by omega) hm_lt hm_min hW_sub
        hL2_pre hL2_post hpL_idx hpR_idx
      right_support_inter := fun t htR ht2 ↦ by
        by_contra hnot; push Not at hnot
        exact ht2 ⟨t, htR, hnot.left, hnot.right, self_mem_compOf (by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact hnot)⟩
      closed_of_ne := fun a ha2 haw haz b hab ⟨c, hcR, hcw, hcz, hb_comp⟩ ↦
        ha2 ⟨c, hcR, hcw, hcz, mem_compOf_of_adj hb_comp hab.symm (by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨haw, haz⟩)⟩
      exists_notMem_ne := ⟨L₂[k + 1]'hk1, fun h2 ↦ h2 ⟨L₂[k + 1]'hk1, hv2_R, hv2w, hv2z,
        self_mem_compOf (by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨hv2w, hv2z⟩)⟩,
        fun hEq ↦ hL2_VH _ (List.getElem_mem _) (hEq ▸ hv ▸ List.head_mem hL1)⟩ }⟩

private lemma outerCut_no_cut_vertex {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL1 : L₁ ≠ []) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {v : V} (hv : L₁.head hL1 = v) {e : Sym2 V} (he : e = s(L₁.getLast hL1, L₂.head hL2))
    (hL2_VH : ∀ z ∈ L₂, z ∉ L₁) (hL2_chain : IsAdjChain G L₂)
    (hno_sep : ∀ x ∈ L₁, ∀ (k : ℕ), 0 < k → ∀ (hk : k + 1 < L₂.length),
      ∀ (pL pR : G.Walk x (L₂[k]'(by omega))) (V₂ : Set V),
        ¬ IsVESeparatingSet G C v e x (L₂[k]'(by omega)) pL pR V₂)
    {k : ℕ} (hk0 : 0 < k) (hk1 : k + 1 < L₂.length) :
    ∃ q : (G.induce {w : V | w ∉ L₁}).Walk
      ⟨L₂[0]'(by omega), hL2_VH _ (List.getElem_mem _)⟩
      ⟨L₂[k + 1]'hk1, hL2_VH _ (List.getElem_mem _)⟩,
      (⟨L₂[k]'(by omega), hL2_VH _ (List.getElem_mem _)⟩ : ({w : V | w ∉ L₁} : Set V)) ∉
        q.support := by
  classical
  by_contra hsep_H; push Not at hsep_H
  obtain ⟨hC_nd, -, hadjC⟩ := hCG.outer.cycle
  obtain ⟨-, hL2_nd, -⟩ := List.nodup_append.mp (hC_eq ▸ hC_nd)
  have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
  have hL1_pos : 0 < L₁.length := List.length_pos_iff.mpr hL1
  have hC_L1 : ∀ (i : ℕ) (hi : i < L₁.length), C[i]'(by omega) = L₁[i]'hi := fun i hi ↦ by
    simp only [hC_eq, List.getElem_append_left hi]
  have hC_L2 : ∀ (s : ℕ) (hs : s < L₂.length), C[L₁.length + s]'(by omega) = L₂[s]'hs :=
    fun s hs ↦ by
      simp only [hC_eq, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  let S_cut : Set V := {t : V | t ∈ L₁} ∪ {L₂[k]'(by omega)}
  have hv₁_notS : L₂[0]'(by omega) ∉ S_cut := by
    rintro (h1 | h2)
    · exact hL2_VH _ (List.getElem_mem _) h1
    · have hidx := (List.Nodup.getElem_inj_iff hL2_nd).mp h2; omega
  have hex_m : ∃ m : ℕ, ∃ hm : m < L₁.length,
      L₁[m]'hm ∈ attachOf G S_cut (L₂[0]'(by omega)) := by
    refine ⟨L₁.length - 1, by omega, (mem_attachOf_iff).mpr
      ⟨Or.inl (List.getElem_mem _), L₂[0]'(by omega), self_mem_compOf hv₁_notS, ?_⟩⟩
    have hmod : (L₁.length - 1 + 1) % C.length = L₁.length := by
      rw [Nat.sub_add_cancel hL1_pos, Nat.mod_eq_of_lt (by omega)]
    have hC0 : C[L₁.length]'(by omega) = L₂[0]'(by omega) := by
      simpa only [add_zero] using hC_L2 0 (by omega)
    simpa only [hmod, hC_L1 (L₁.length - 1) (by omega), hC0] using hadjC (L₁.length - 1) (by omega)
  let m : ℕ := Nat.find hex_m
  obtain ⟨hm_lt, hm_att⟩ := Nat.find_spec hex_m
  have hm_min : ∀ j (hj : j < L₁.length), L₁[j]'hj ∈ attachOf G S_cut (L₂[0]'(by omega)) → m ≤ j :=
    fun j hj hja ↦ Nat.find_min' hex_m ⟨hj, hja⟩
  obtain ⟨hL2_pre, W_wz, hW_sub⟩ := outerCut_prefix_walk hL2_nd hL2_VH hL2_chain hk0 (by omega)
    hm_lt hm_att
  have hL2_post : ∀ (t : ℕ) (htk : k < t) (ht : t < L₂.length),
      L₂[t]'ht ∉ compOf G ({x : V | x ∈ L₁} ∪ {L₂[k]'(by omega)}) (L₂[0]'(by omega)) :=
    fun t htk ht ↦
      outerCut_suffix_not_in_comp hL2_nd hL2_VH hL2_chain hk0 hk1 hsep_H (t := t) htk ht
  obtain ⟨pL, pR, V₂, hsep⟩ := outerCut_assemble_veSep hCG hL1 hL2 hC_eq hv he hL2_nd hL2_VH hk0
    hk1 hm_lt hm_min hW_sub hL2_pre hL2_post
  exact hno_sep _ (List.getElem_mem hm_lt) k hk0 hk1 pL pR V₂ hsep

private lemma outerBlock_exterior_reach [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL1 : L₁ ≠ []) (hL2_len : 2 ≤ L₂.length)
    {v : V} (hv : L₁.head hL1 = v) (hL1_chain : IsAdjChain G L₁)
    (hL2_VH : ∀ z ∈ L₂, z ∉ L₁) {B : Set ({w : V | w ∉ L₁} : Set V)}
    (hB : (G.induce {w : V | w ∉ L₁}).IsBlock B) (hL2_sub : ∀ z ∈ L₂, z ∈ Subtype.val '' B)
    {x : V} (hxB : x ∉ Subtype.val '' B) :
    ∃ q : G.Walk v x, ∀ z ∈ q.support, z ∉ Subtype.val '' B := by
  classical
  let B_V : Set V := Subtype.val '' B
  have hL1_disj : ∀ z ∈ L₁, z ∉ B_V := fun z hz1 ⟨t, _, htz⟩ ↦ t.property (htz ▸ hz1)
  have hL1_reach : ∀ z ∈ L₁, ∃ q : G.Walk v z, ∀ t ∈ q.support, t ∉ B_V := fun z hz1 ↦ by
    let pL1 := (walkOfAdjChain L₁ hL1 hL1_chain).copy hv rfl
    have hz_supp : z ∈ pL1.support := by
      simp only [pL1, Walk.support_copy, walkOfAdjChain_support]; exact hz1
    refine ⟨pL1.takeUntil z hz_supp, fun t ht ↦ hL1_disj t ?_⟩
    simpa only [pL1, Walk.support_copy, walkOfAdjChain_support] using
      pL1.support_takeUntil_subset_support hz_supp ht
  by_cases hx1 : x ∈ L₁
  · exact hL1_reach x hx1
  · let S_u : Set V := {t : V | t ∈ L₁} ∪ B_V
    have hx_notS : x ∉ S_u := fun hm ↦ hm.elim hx1 hxB
    have hdisjB : ∀ y ∈ compOf G S_u x, ∀ h : y ∉ L₁, (⟨y, h⟩ : ({t : V | t ∉ L₁} : Set V)) ∉ B :=
      fun y hy h hyB ↦ (notMem_of_mem_compOf hy).right (Or.inr ⟨⟨y, h⟩, hyB, rfl⟩)
    have hex_L1 : ∃ a ∈ attachOf G S_u x, a ∈ L₁ := by
      by_contra hnoL1; push Not at hnoL1
      have hsub : attachOf G S_u x ⊆ attachOf G S_u x ∩ B_V := fun a ha ↦
        ⟨ha, ((mem_attachOf_iff).mp ha).left.resolve_left (hnoL1 a ha)⟩
      have hle1 : (attachOf G S_u x).ncard ≤ 1 :=
        (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          (ncard_attach_block_le_one_of_notMem hB (fun _ hz ↦ Or.inl hz) hdisjB)
      have hex_b0 : ∃ b0 : V, b0 ≠ v ∧ b0 ≠ x ∧ ∀ a ∈ attachOf G S_u x, a = b0 := by
        by_cases hne : (attachOf G S_u x).Nonempty
        · obtain ⟨b0, hb0⟩ := hne
          exact ⟨b0, fun h ↦ hnoL1 b0 hb0 (h ▸ hv ▸ List.head_mem hL1),
            fun h ↦ hx_notS (h ▸ ((mem_attachOf_iff).mp hb0).left),
            fun a ha ↦ (Set.ncard_le_one_iff (Set.toFinite _)).mp hle1 ha hb0⟩
        · exact ⟨L₂[0]'(by omega),
            fun h ↦ hL2_VH _ (List.getElem_mem _) (h ▸ hv ▸ List.head_mem hL1),
            fun h ↦ hxB (h ▸ hL2_sub _ (List.getElem_mem _)),
            fun a ha ↦ (hne ⟨a, ha⟩).elim⟩
      obtain ⟨b0, hb0v, hb0x, hb0_all⟩ := hex_b0
      obtain ⟨q, hqb0⟩ := hCG.exists_walk_notMem hb0x.symm hb0v.symm
      obtain ⟨a, haA, haq⟩ := exists_mem_attachOf_of_walk hx_notS
        (Or.inl (hv ▸ List.head_mem hL1)) q
      exact hqb0 (hb0_all a haA ▸ haq)
    obtain ⟨a, ha_att, haL1⟩ := hex_L1
    obtain ⟨-, y, hy_comp, hay⟩ := (mem_attachOf_iff).mp ha_att
    obtain ⟨q_xy, hq_xy⟩ := (mem_compOf_iff).mp hy_comp
    obtain ⟨q_va, hq_va⟩ := hL1_reach a haL1
    refine ⟨q_va.append (Walk.cons hay q_xy.reverse), fun z hz ↦ ?_⟩
    rcases (Walk.mem_support_append_iff q_va _).mp hz with h1 | h2
    · exact hq_va z h1
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact hL1_disj z haL1
      · rw [Walk.support_reverse, List.mem_reverse] at h3
        exact fun hzB ↦ hq_xy z h3 (Or.inr hzB)

/-- The single-block conclusion only needs to exclude separators whose first vertex is on
`L₁` and whose second vertex is strictly internal to `L₂`. -/
theorem exists_outerBlock_of_no_crossing_veSep [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C)
    (hL1 : L₁ ≠ []) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {v : V} (hv : L₁.head hL1 = v)
    {e : Sym2 V} (he : e = s(L₁.getLast hL1, L₂.head hL2))
    (hL2_len : 2 ≤ L₂.length)
    (hno_sep : ∀ x ∈ L₁, ∀ (k : ℕ), 0 < k → ∀ (hk : k + 1 < L₂.length),
      ∀ (pL pR : G.Walk x (L₂[k]'(by omega))) (V₂ : Set V),
        ¬ IsVESeparatingSet G C v e x (L₂[k]'(by omega)) pL pR V₂) :
    let V_H : Set V := {w : V | w ∉ L₁}
    ∃ B : Set V_H,
      (G.induce V_H).IsBlock B ∧
      (∀ z ∈ L₂, z ∈ Subtype.val '' B) ∧
      (∀ x : V, x ∉ Subtype.val '' B →
        ∃ q : G.Walk v x, ∀ z ∈ q.support, z ∉ Subtype.val '' B) := by
  classical
  let V_H : Set V := {w : V | w ∉ L₁}
  let H : SimpleGraph V_H := G.induce V_H
  obtain ⟨hC_nd, -, hadjC⟩ := hCG.outer.cycle
  obtain ⟨-, -, hdisj⟩ := List.nodup_append.mp (hC_eq ▸ hC_nd)
  have hL2_VH : ∀ z ∈ L₂, z ∈ V_H := fun z hz hz1 ↦ hdisj z hz1 z hz rfl
  have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
  have hC_L1 : ∀ (i : ℕ) (hi : i < L₁.length), C[i]'(by omega) = L₁[i]'hi := fun i hi ↦ by
    simp only [hC_eq, List.getElem_append_left hi]
  have hC_L2 : ∀ (k : ℕ) (hk : k < L₂.length), C[L₁.length + k]'(by omega) = L₂[k]'hk :=
    fun k hk ↦ by
      simp only [hC_eq, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hL2_chain : IsAdjChain G L₂ := fun k hk ↦ by
    have hmod : (L₁.length + k + 1) % C.length = L₁.length + (k + 1) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h := hadjC (L₁.length + k) (by omega)
    simpa only [hmod, hC_L2 k (by omega), hC_L2 (k + 1) hk] using h
  have hL1_chain : IsAdjChain G L₁ := fun i hi ↦ by
    have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega)
    simpa only [hmod, hC_L1 i (by omega), hC_L1 (i + 1) hi] using hadjC i (by omega)
  have h01 : H.Adj ⟨L₂[0]'(by omega), hL2_VH _ (List.getElem_mem _)⟩
      ⟨L₂[1]'(by omega), hL2_VH _ (List.getElem_mem _)⟩ := hL2_chain 0 (by omega)
  obtain ⟨B, ⟨hB, h01B⟩, -⟩ := h01.existsUnique_isBlock_superset_pair
  have hL2_in_B : ∀ (t : ℕ) (ht : t < L₂.length),
      (⟨L₂[t]'ht, hL2_VH _ (List.getElem_mem ht)⟩ : V_H) ∈ B := by
    intro t ht
    induction t with
    | zero => exact h01B (Or.inl rfl)
    | succ s ihs =>
      by_cases hs0 : s = 0
      · subst hs0; exact h01B (Or.inr rfl)
      · have hsB := ihs (by omega)
        have hstep : H.Adj ⟨L₂[s]'(by omega), hL2_VH _ (List.getElem_mem _)⟩
            ⟨L₂[s + 1]'ht, hL2_VH _ (List.getElem_mem ht)⟩ := hL2_chain s ht
        obtain ⟨B', ⟨hB', hstepB'⟩, -⟩ := hstep.existsUnique_isBlock_superset_pair
        by_cases hBB' : B = B'
        · exact hBB' ▸ hstepB' (Or.inr rfl)
        · exfalso
          obtain ⟨q, hq⟩ := outerCut_no_cut_vertex hCG hL1 hL2 hC_eq hv he hL2_VH hL2_chain
            hno_sep (by omega) ht
          exact hq (hB.mem_support_of_ne hB' hBB' hsB (hstepB' (Or.inl rfl))
            (h01B (Or.inl rfl)) (hstepB' (Or.inr rfl)) q)
  have hL2_sub : ∀ z ∈ L₂, z ∈ Subtype.val '' B := fun z hz ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hz
    exact ⟨⟨L₂[t]'ht, hL2_VH _ (List.getElem_mem ht)⟩, hL2_in_B t ht, rfl⟩
  exact ⟨B, hB, hL2_sub, fun x hxB ↦
    outerBlock_exterior_reach hCG hL1 hL2_len hv hL1_chain hL2_VH hB hL2_sub hxB⟩

/-- **Outer-arc single-block theorem**: in a circuit graph `(G, ν, γ, C)` with canonical outer
split `C = L₁ ++ L₂` (`e = s(L₁.getLast, L₂.head)`, `2 ≤ L₂.length`), if `G` admits no
`(v, e)`-separating set, then the entire arc `L₂` lies inside a single block `B` of
`H = G.induce {w | w ∉ L₁}`, and every vertex outside `Subtype.val '' B` reaches `v` in `G`
avoiding `Subtype.val '' B`. -/
theorem exists_outerBlock_of_no_veSep [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C)
    (hL1 : L₁ ≠ []) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {v : V} (hv : L₁.head hL1 = v)
    {e : Sym2 V} (he : e = s(L₁.getLast hL1, L₂.head hL2))
    (hL2_len : 2 ≤ L₂.length)
    (hno_sep : ∀ (x y : V) (pL pR : G.Walk x y) (V₂ : Set V),
      ¬ IsVESeparatingSet G C v e x y pL pR V₂) :
    let V_H : Set V := {w : V | w ∉ L₁}
    ∃ B : Set V_H,
      (G.induce V_H).IsBlock B ∧
      (∀ z ∈ L₂, z ∈ Subtype.val '' B) ∧
      (∀ x : V, x ∉ Subtype.val '' B →
        ∃ q : G.Walk v x, ∀ z ∈ q.support, z ∉ Subtype.val '' B) := by
  exact exists_outerBlock_of_no_crossing_veSep hCG hL1 hL2 hC_eq hv he hL2_len
    (fun x _ _ _ _ ↦ hno_sep x _)

end OuterBlockLemma

end PaperLib.PlanarHamiltonian
