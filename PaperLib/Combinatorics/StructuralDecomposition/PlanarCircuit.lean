module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarArcContract
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

import Mathlib.Data.List.TakeDrop

/-!
# Circuit Graphs and Outer-Vertex Block-Chain Decomposition

This module introduces `IsCircuitGraph` (2-vertex-connected outer-cycle planar drawings in which
every 2-vertex cut separates the outer cycle) and establishes the core structural lemmas used in
the Chen--Yu planar circumference proof:

* 3-vertex-connected planar graphs admit a circuit-graph drawing
  (`IsCircuitGraph.of_isVertexConnected_three`).
* Planar no-reentry (`IsOuterCycleDrawing.planar_no_reentry`) via alternating-path crossing.
* Universal circuit-graph preservation on outer blocks (`IsCircuitGraph.of_outerBlock`).
* Deletion of an outer vertex `a ∈ C`: every cut vertex of `G - a` splits `C - a` into two
  disjoint sides, and every non-cut vertex `v ∈ C - a` lies in a unique block `D` with left/right
  cut attachments and the single-attachment property.
-/

@[expose] public section

namespace ChenYuPlanar

open Complex Function Set SimpleGraph TauCeti

/-! ### 1. Circuit graphs and basic properties -/

section Basic

variable {V : Type*}

private lemma mem_support_map_induce {G : SimpleGraph V} {s : Set V} {u v : s}
    (w : (G.induce s).Walk u v) {z : V}
    (hz : z ∈ (w.map (Embedding.induce s).toHom).support) :
    ∃ x ∈ w.support, x.val = z := by
  rw [Walk.support_map, List.mem_map] at hz
  exact hz

private lemma mem_support_of_mem_induce {G : SimpleGraph V} {s : Set V} {u v : V}
    {w : G.Walk u v} {hw : ∀ x ∈ w.support, x ∈ s} {c : s}
    (hc : c ∈ (w.induce s hw).support) : c.val ∈ w.support := by
  induction w with
  | nil =>
    simp only [Walk.induce_nil, Walk.support_nil, List.mem_singleton] at hc ⊢
    exact congrArg Subtype.val hc
  | @cons a b d hab w' ih =>
    simp only [Walk.induce_cons, Walk.support_cons, List.mem_cons] at hc ⊢
    rcases hc with rfl | hc'
    · exact Or.inl rfl
    · exact Or.inr (ih hc')

/-- A circuit graph is a 2-vertex-connected outer-cycle planar drawing `(G, ν, γ, C)` in which
every vertex outside any pair `{x, y}` reaches `C \ {x, y}` in `G - {x, y}`. -/
structure IsCircuitGraph (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (C : List V) : Prop where
  outer : IsOuterCycleDrawing G ν γ C
  conn2 : G.IsVertexConnected 2
  noInnerTwoCut : ∀ (x y z : V), z ≠ x → z ≠ y →
    ∃ w ∈ C, w ≠ x ∧ w ≠ y ∧ ∃ p : G.Walk z w, x ∉ p.support ∧ y ∉ p.support

lemma IsCircuitGraph.rotate {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : IsCircuitGraph G ν γ C) (k : ℕ) : IsCircuitGraph G ν γ (C.rotate k) where
  outer := h.outer.rotate k
  conn2 := h.conn2
  noInnerTwoCut x y z hzx hzy := by
    obtain ⟨w, hwC, hwx, hwy, p, hpx, hpy⟩ := h.noInnerTwoCut x y z hzx hzy
    exact ⟨w, List.mem_rotate.mpr hwC, hwx, hwy, p, hpx, hpy⟩

lemma IsCircuitGraph.reverse {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : IsCircuitGraph G ν γ C) : IsCircuitGraph G ν γ C.reverse where
  outer := h.outer.reverse
  conn2 := h.conn2
  noInnerTwoCut x y z hzx hzy := by
    obtain ⟨w, hwC, hwx, hwy, p, hpx, hpy⟩ := h.noInnerTwoCut x y z hzx hzy
    exact ⟨w, List.mem_reverse.mpr hwC, hwx, hwy, p, hpx, hpy⟩

lemma IsCircuitGraph.three_le_natCard [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : IsCircuitGraph G ν γ C) : 3 ≤ Nat.card V :=
  h.conn2.add_one_le_natCard

lemma IsCircuitGraph.exists_walk_notMem {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : IsCircuitGraph G ν γ C) {u x y : V} (hx : x ≠ u) (hy : y ≠ u) :
    ∃ p : G.Walk x y, u ∉ p.support := by
  have h2 := isVertexConnected_two_iff.mp h.conn2
  exact (h2.2.1 x y).exists_walk_notMem_support_of_not_isCutVertex (h2.2.2 u) hx hy

/-- Rotate `C` so that a given vertex `a ∈ C` is the head of the cycle list. -/
lemma exists_rotate_head {G : SimpleGraph V} {C : List V} (hC : IsSimpleCycle G C)
    {a : V} (ha : a ∈ C) :
    ∃ P : List V, ∃ k : ℕ, C.rotate k = a :: P ∧ 2 ≤ P.length := by
  obtain ⟨k, hk, hka⟩ := List.mem_iff_getElem.mp ha
  have hlen : (C.rotate k).length = C.length := List.length_rotate C k
  have h3 : 3 ≤ C.length := hC.2.1
  cases hrot : C.rotate k with
  | nil => rw [hrot] at hlen; simp at hlen; omega
  | cons x P =>
    have hx : x = a := by
      have h0 : (C.rotate k)[0]'(by omega) = x := by simp [hrot]
      rw [List.getElem_rotate] at h0
      have hmod : (0 + k) % C.length = k := by rw [zero_add, Nat.mod_eq_of_lt hk]
      simpa only [hmod, hka] using h0.symm
    subst x
    have hPlen : (a :: P).length = C.length := hrot ▸ hlen
    exact ⟨P, k, hrot, by simp at hPlen; omega⟩

/-- Rotate (and possibly reverse) `C` so that an outer edge `s(u, v) ∈ cycleEdgeSet C` sits at
`(head, getLast)`. -/
lemma exists_rotate_edge {G : SimpleGraph V} {C : List V} (hC : IsSimpleCycle G C)
    {u v : V} (he : s(u, v) ∈ cycleEdgeSet C) :
    ∃ C' : List V, (∃ k, C' = C.rotate k ∨ C' = C.reverse.rotate k) ∧
      ∃ (hne : C' ≠ []), C'.head hne = u ∧ C'.getLast hne = v := by
  obtain ⟨i, hi, heq⟩ := he
  have h3 : 3 ≤ C.length := hC.2.1
  rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · -- `u = C[i]`, `v = C[(i+1)%len]`; reverse puts `u` after `v`, then rotate so `u` is first.
    let C1 := C.reverse
    have hlen1 : C1.length = C.length := List.length_reverse
    let j : ℕ := C.length - 1 - i
    have hj : j < C1.length := by omega
    have hC1_j : C1[j]'hj = u := by
      simp only [C1, List.getElem_reverse]
      have hidx : C.length - 1 - j = i := by omega
      simpa only [hidx] using hu.symm
    have hC1_prev : C1[(j + C1.length - 1) % C1.length]'(Nat.mod_lt _ (by omega)) = v := by
      by_cases hi1 : i + 1 < C.length
      · have hmod1 : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hi1
        have hmod2 : (j + C1.length - 1) % C1.length = C.length - 1 - (i + 1) := by
          have : j + C1.length - 1 = C.length + (C.length - 1 - (i + 1)) := by omega
          rw [this, hlen1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        simp only [C1, hmod2, List.getElem_reverse]
        have hidx : C.length - 1 - (C.length - 1 - (i + 1)) = i + 1 := by omega
        simpa only [hidx, hmod1] using hv.symm
      · have hi_last : i = C.length - 1 := by omega
        have hmod1 : (i + 1) % C.length = 0 := by
          rw [hi_last, Nat.sub_add_cancel (by omega), Nat.mod_self]
        have hj0 : j = 0 := by omega
        have hmod2 : (j + C1.length - 1) % C1.length = C.length - 1 := by
          rw [hj0, zero_add, hlen1, Nat.mod_eq_of_lt (by omega)]
        simp only [C1, hmod2, List.getElem_reverse, Nat.sub_self]
        simpa only [hmod1] using hv.symm
    let C' := C1.rotate j
    have hlen' : C'.length = C1.length := List.length_rotate C1 j
    have hne : C' ≠ [] := by intro h0; rw [h0] at hlen'; simp at hlen'; omega
    refine ⟨C', ⟨j, Or.inr rfl⟩, hne, ?_, ?_⟩
    · rw [List.head_eq_getElem_zero]
      simp only [C', List.getElem_rotate, zero_add, Nat.mod_eq_of_lt hj, hC1_j]
    · rw [List.getLast_eq_getElem]
      simp only [C', List.getElem_rotate, hlen']
      have hidx : (C1.length - 1 + j) % C1.length = (j + C1.length - 1) % C1.length := by
        congr 1; omega
      simpa only [hidx] using hC1_prev
  · -- `u = C[(i+1)%len]`, `v = C[i]`; rotate by `(i + 1) % C.length`.
    let k : ℕ := (i + 1) % C.length
    have hk : k < C.length := Nat.mod_lt _ (by omega)
    let C' := C.rotate k
    have hlen' : C'.length = C.length := List.length_rotate C k
    have hne : C' ≠ [] := by intro h0; rw [h0] at hlen'; simp at hlen'; omega
    refine ⟨C', ⟨k, Or.inl rfl⟩, hne, ?_, ?_⟩
    · rw [List.head_eq_getElem_zero]
      simp only [C', List.getElem_rotate, zero_add, Nat.mod_eq_of_lt hk]
      exact hv.symm
    · rw [List.getLast_eq_getElem]
      simp only [C', List.getElem_rotate, hlen']
      have hidx : (C.length - 1 + k) % C.length = i := by
        by_cases hi1 : i + 1 < C.length
        · have hk' : k = i + 1 := Nat.mod_eq_of_lt hi1
          have : C.length - 1 + k = C.length + i := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
        · have hi_last : i = C.length - 1 := by omega
          have hk' : k = 0 := by
            dsimp only [k]; rw [hi_last, Nat.sub_add_cancel (by omega), Nat.mod_self]
          rw [hk', add_zero, Nat.mod_eq_of_lt (by omega), hi_last]
      simpa only [hidx] using hu.symm

/-- From an outer cycle `C` containing `s(u, v)`, extract a simple `u`--`v` path avoiding
`s(u, v)` whose support is a rotation/reversal of `C`. -/
lemma IsSimpleCycle.exists_path_avoiding_edge {G : SimpleGraph V} {C : List V}
    (hC : IsSimpleCycle G C) {u v : V} (he : s(u, v) ∈ cycleEdgeSet C) :
    ∃ p : G.Walk u v, p.IsPath ∧ s(u, v) ∉ p.edges ∧
      (∀ x, x ∈ p.support ↔ x ∈ C) := by
  obtain ⟨C', ⟨k, hrot | hrev⟩, hne, hhead, hlast⟩ := exists_rotate_edge hC he
  · have hC' : IsSimpleCycle G C' := hrot ▸ hC.rotate k
    have hch : IsAdjChain G C' := fun i hi ↦ by
      have hadj := hC'.2.2 i (by omega)
      have hmod : (i + 1) % C'.length = i + 1 := Nat.mod_eq_of_lt hi
      simpa only [hmod] using hadj
    let p0 := walkOfAdjChain C' hne hch
    let p : G.Walk u v := p0.copy hhead hlast
    have hp_supp : p.support = C' := by
      simp only [p, Walk.support_copy, p0, walkOfAdjChain_support]
    have hp_path : p.IsPath := (Walk.isPath_def p).mpr (hp_supp ▸ hC'.1)
    have hlen3 : 3 ≤ C'.length := hC'.2.1
    refine ⟨p, hp_path, ?_, fun x ↦ by rw [hp_supp, hrot, List.mem_rotate]⟩
    intro huv_e
    have hmem0 : s(u, v) ∈ p0.edges := by simpa [p, Walk.edges_copy] using huv_e
    rw [mem_edges_walkOfAdjChain_iff] at hmem0
    obtain ⟨j, hj, hjeq⟩ := hmem0
    have h0 : C'[0]'(by omega) = u := by rw [← List.head_eq_getElem_zero hne, hhead]
    have hl : C'[C'.length - 1]'(by omega) = v := by rw [← List.getLast_eq_getElem hne, hlast]
    have hinj := List.nodup_iff_injective_getElem.mp hC'.1
    rcases Sym2.eq_iff.mp hjeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hj0 : j = 0 := congrArg Fin.val (hinj (h1.symm.trans h0.symm) :
        (⟨j, by omega⟩ : Fin C'.length) = ⟨0, by omega⟩)
      have hj1 : j + 1 = C'.length - 1 := congrArg Fin.val (hinj (h2.symm.trans hl.symm) :
        (⟨j + 1, hj⟩ : Fin C'.length) = ⟨C'.length - 1, by omega⟩)
      omega
    · have hj0 : j = C'.length - 1 := congrArg Fin.val (hinj (h2.symm.trans hl.symm) :
        (⟨j, by omega⟩ : Fin C'.length) = ⟨C'.length - 1, by omega⟩)
      omega
  · have hC' : IsSimpleCycle G C' := hrev ▸ hC.reverse.rotate k
    have hch : IsAdjChain G C' := fun i hi ↦ by
      have hadj := hC'.2.2 i (by omega)
      have hmod : (i + 1) % C'.length = i + 1 := Nat.mod_eq_of_lt hi
      simpa only [hmod] using hadj
    let p0 := walkOfAdjChain C' hne hch
    let p : G.Walk u v := p0.copy hhead hlast
    have hp_supp : p.support = C' := by
      simp only [p, Walk.support_copy, p0, walkOfAdjChain_support]
    have hp_path : p.IsPath := (Walk.isPath_def p).mpr (hp_supp ▸ hC'.1)
    have hlen3 : 3 ≤ C'.length := hC'.2.1
    refine ⟨p, hp_path, ?_, fun x ↦ by rw [hp_supp, hrev, List.mem_rotate, List.mem_reverse]⟩
    intro huv_e
    have hmem0 : s(u, v) ∈ p0.edges := by simpa [p, Walk.edges_copy] using huv_e
    rw [mem_edges_walkOfAdjChain_iff] at hmem0
    obtain ⟨j, hj, hjeq⟩ := hmem0
    have h0 : C'[0]'(by omega) = u := by rw [← List.head_eq_getElem_zero hne, hhead]
    have hl : C'[C'.length - 1]'(by omega) = v := by rw [← List.getLast_eq_getElem hne, hlast]
    have hinj := List.nodup_iff_injective_getElem.mp hC'.1
    rcases Sym2.eq_iff.mp hjeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hj0 : j = 0 := congrArg Fin.val (hinj (h1.symm.trans h0.symm) :
        (⟨j, by omega⟩ : Fin C'.length) = ⟨0, by omega⟩)
      have hj1 : j + 1 = C'.length - 1 := congrArg Fin.val (hinj (h2.symm.trans hl.symm) :
        (⟨j + 1, hj⟩ : Fin C'.length) = ⟨C'.length - 1, by omega⟩)
      omega
    · have hj0 : j = C'.length - 1 := congrArg Fin.val (hinj (h2.symm.trans hl.symm) :
        (⟨j, by omega⟩ : Fin C'.length) = ⟨C'.length - 1, by omega⟩)
      omega

/-- Every finite 3-vertex-connected topologically planar graph admits a circuit-graph drawing. -/
theorem IsCircuitGraph.of_isVertexConnected_three [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (hpl : G.IsTopologicallyPlanar) :
    ∃ (ν : V → ℂ)
      (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (C : List V),
      IsCircuitGraph G ν γ C := by
  obtain ⟨ν, γ, hD⟩ := isTopologicallyPlanar_iff.mp hpl
  have h2 : G.IsVertexConnected 2 := h3.anti (by norm_num)
  obtain ⟨C, hOCD⟩ := exists_isOuterCycleDrawing h2 hD
  refine ⟨ν, γ, C, hOCD, h2, fun x y z hzx hzy ↦ ?_⟩
  have hC3 : 3 ≤ C.length := hOCD.cycle.2.1
  have hCnodup : C.Nodup := hOCD.cycle.1
  have hex : ∃ w ∈ C, w ≠ x ∧ w ≠ y := by
    by_contra hnone
    push Not at hnone
    have hsub : ∀ w ∈ C, w ∈ [x, y] := fun w hw ↦ by
      by_cases hwx : w = x
      · simp [hwx]
      · simp [hnone w hw hwx]
    have hle : C.length ≤ ([x, y] : List V).length := by
      classical
      have hcard := List.toFinset_card_le (l := [x, y])
      have hsubF : C.toFinset ⊆ ([x, y] : List V).toFinset := fun w hw ↦
        List.mem_toFinset.mpr (hsub w (List.mem_toFinset.mp hw))
      have h1 : C.toFinset.card ≤ ([x, y] : List V).toFinset.card := Finset.card_le_card hsubF
      rw [List.toFinset_card_of_nodup hCnodup] at h1
      exact h1.trans hcard
    simp at hle; omega
  obtain ⟨w, hwC, hwx, hwy⟩ := hex
  have hpair_le : ({x, y} : Set V).encard ≤ 2 :=
    (Set.encard_insert_le ({y} : Set V) x).trans (by rw [Set.encard_singleton]; norm_num)
  have hreach := (isVertexConnected_iff.mp h3).2 (s := {x, y})
    (lt_of_le_of_lt hpair_le (by norm_num : (2 : ENat) < 3))
    ⟨z, by simp [hzx, hzy]⟩ ⟨w, by simp [hwx, hwy]⟩
  obtain ⟨q⟩ := hreach
  let p : G.Walk z w := q.map (Embedding.induce ({x, y}ᶜ : Set V)).toHom
  refine ⟨w, hwC, hwx, hwy, p, ?_, ?_⟩
  · intro hxmem
    obtain ⟨u, -, hu⟩ := mem_support_map_induce q hxmem
    exact u.property (by simp [hu])
  · intro hymem
    obtain ⟨u, -, hu⟩ := mem_support_map_induce q hymem
    exact u.property (by simp [hu])

/-- **Planar no-reentry lemma**: if `B` is bounded by `C_B = pTop ∪ pBot` with
`pTop.support = C_in` a suffix of the outer cycle `C = C_out ++ C_in`, and `G[V \ B]` is
connected, then no vertex outside `B` is adjacent to an interior vertex of `C_in` (so every
neighbor in `B` of `x ∉ B` lies on `pBot`). -/
theorem IsOuterCycleDrawing.planar_no_reentry {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : IsOuterCycleDrawing G ν γ C) {B : Set V} {C_B : List B}
    (hB_ocd : IsOuterCycleDrawing (G.induce B) (ν ∘ Subtype.val) (fun _ _ huv ↦ γ huv) C_B)
    (h_out : ∀ x : V, x ∉ B → ν x ∈ jordanOutside (cycleCurve ν γ (C_B.map Subtype.val)))
    {C_out C_in : List V} (hC_eq : C = C_out ++ C_in)
    (hCout_ne : C_out ≠ []) (hCin_ne : C_in ≠ [])
    (hCout_out : ∀ x ∈ C_out, x ∉ B)
    {a_t v : V} (ha_t : C_in.head hCin_ne = a_t) (hv : C_in.getLast hCin_ne = v)
    {pTop pBot : G.Walk a_t v} (hpTop_supp : pTop.support = C_in)
    (hpBot_sub : ∀ z ∈ pBot.support, z ∈ B)
    (hCB_inter : ∀ x, x ∈ pTop.support → x ∈ pBot.support → x = a_t ∨ x = v)
    (hCB_edges : ∀ e : Sym2 V,
      e ∈ cycleEdgeSet (C_B.map Subtype.val) ↔ e ∈ pTop.edges ∨ e ∈ pBot.edges)
    (hconn_out : (G.induce (Bᶜ : Set V)).Connected) :
    ∀ x ∉ B, ∀ r ∈ B, G.Adj x r → r ∈ pBot.support := by
  intro x hxB r hrB hxr
  have hCB_G : IsSimpleCycle G (C_B.map Subtype.val) :=
    isSimpleCycle_map_val_of_induce hB_ocd.cycle
  have hcurve : cycleCurve (ν ∘ Subtype.val) (fun _ _ huv ↦ γ huv) C_B =
      cycleCurve ν γ (C_B.map Subtype.val) := cycleCurve_induce_eq C_B
  have hr_fh : ν r ∈ filledHull (cycleCurve ν γ (C_B.map Subtype.val)) :=
    hcurve ▸ hB_ocd.vertex_mem_filledHull ⟨r, hrB⟩
  have hr_CB : r ∈ C_B.map Subtype.val :=
    IsPlanarDrawing.mem_cycle_of_adj_jordanOutside h.drawing hCB_G hxr.symm hr_fh (h_out x hxB)
  have hr_mem_p : r ∈ pTop.support ∨ r ∈ pBot.support := by
    obtain ⟨i, hi, hri⟩ := List.mem_iff_getElem.mp hr_CB
    have heCB : s((C_B.map Subtype.val)[i]'hi,
        (C_B.map Subtype.val)[(i + 1) % (C_B.map Subtype.val).length]'(Nat.mod_lt _ (by omega))) ∈
        cycleEdgeSet (C_B.map Subtype.val) := ⟨i, hi, rfl⟩
    rw [hri] at heCB
    rcases (hCB_edges _).mp heCB with htop | hbot
    · exact Or.inl (pTop.fst_mem_support_of_mem_edges htop)
    · exact Or.inr (pBot.fst_mem_support_of_mem_edges hbot)
  rcases hr_mem_p with hrTop | hrBot
  · by_cases hr_end : r = a_t ∨ r = v
    · rcases hr_end with rfl | rfl
      · exact pBot.start_mem_support
      · exact pBot.end_mem_support
    · exfalso
      push Not at hr_end
      rw [hpTop_supp] at hrTop
      obtain ⟨j, hj, hrj⟩ := List.mem_iff_getElem.mp hrTop
      have hj0 : 0 < j := by
        by_contra h0
        have hjz : j = 0 := by omega
        subst hjz
        rw [← List.head_eq_getElem_zero hCin_ne, ha_t] at hrj
        exact hr_end.1 hrj.symm
      have hjlast : j < C_in.length - 1 := by
        by_contra hl
        have hjl : j = C_in.length - 1 := by omega
        subst hjl
        rw [← List.getLast_eq_getElem hCin_ne, hv] at hrj
        exact hr_end.2 hrj.symm
      have hCout_pos : 0 < C_out.length := List.length_pos_iff.mpr hCout_ne
      have hClen : C.length = C_out.length + C_in.length := by rw [hC_eq, List.length_append]
      let u := C_out.head hCout_ne
      have hu_out : u ∉ B := hCout_out u (List.head_mem hCout_ne)
      obtain ⟨q0⟩ := hconn_out ⟨u, hu_out⟩ ⟨x, hxB⟩
      let q_ux : G.Walk u x := q0.map (Embedding.induce (Bᶜ : Set V)).toHom
      have hq_ux_out : ∀ z ∈ q_ux.support, z ∉ B := fun z hz ↦ by
        obtain ⟨w, -, rfl⟩ := mem_support_map_induce q0 hz
        exact w.property
      let q_ur : G.Walk u r := q_ux.concat hxr
      have hC0 : C[0]'(by omega) = u := by
        rw [← List.head_eq_getElem_zero (by intro h0; rw [h0] at hClen; simp at hClen; omega)]
        simp [hC_eq, List.head_append_of_ne_nil hCout_ne, u]
      have hCat : C[C_out.length]'(by omega) = a_t := by
        simp [hC_eq, List.getElem_append_right le_rfl, ← List.head_eq_getElem_zero hCin_ne, ha_t]
      have hCr : C[C_out.length + j]'(by omega) = r := by
        simp [hC_eq, List.getElem_append_right (Nat.le_add_right _ _), hrj]
      have hCv : C[C.length - 1]'(by omega) = v := by
        have hCne : C ≠ [] := by intro h0; rw [h0] at hClen; simp at hClen; omega
        rw [← List.getLast_eq_getElem hCne]
        simp only [hC_eq, List.getLast_append_of_ne_nil _ hCin_ne, hv]
      have hcross := h.exists_mem_support_of_alternating
        (i := 0) (j := C_out.length) (k := C_out.length + j) (l := C.length - 1)
        hCout_pos (by omega) (by omega) (by omega)
        (q_ur.copy hC0.symm hCr.symm) (pBot.copy hCat.symm hCv.symm)
      obtain ⟨w, hw1, hw2⟩ := hcross
      simp only [Walk.support_copy] at hw1 hw2
      have hwB : w ∈ B := hpBot_sub w hw2
      simp only [q_ur, Walk.support_concat, List.mem_append, List.mem_singleton] at hw1
      rcases hw1 with hw_ux | hwr
      · exact hq_ux_out w hw_ux hwB
      · rw [hwr] at hw2
        rcases hCB_inter r (hpTop_supp ▸ hrj ▸ List.getElem_mem hj) hw2 with h1 | h2
        · exact hr_end.1 h1
        · exact hr_end.2 h2
  · exact hrBot

/-- **Universal outer-block circuit preservation**: any 2-vertex-connected induced subgraph `D` of a
circuit graph whose complement lies in `jordanOutside C_D` is itself a circuit graph. -/
theorem IsCircuitGraph.of_outerBlock {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : IsCircuitGraph G ν γ C) {D : Set V} (hD2 : (G.induce D).IsVertexConnected 2)
    {C_D : List D}
    (hOCD : IsOuterCycleDrawing (G.induce D) (ν ∘ Subtype.val) (fun _ _ huv ↦ γ huv) C_D)
    (h_out : ∀ x : V, x ∉ D →
      ν x ∈ jordanOutside (cycleCurve ν γ (C_D.map Subtype.val))) :
    IsCircuitGraph (G.induce D) (ν ∘ Subtype.val) (fun _ _ huv ↦ γ huv) C_D where
  outer := hOCD
  conn2 := hD2
  noInnerTwoCut x y z hzx hzy := by
    have hCD_G : IsSimpleCycle G (C_D.map Subtype.val) :=
      isSimpleCycle_map_val_of_induce hOCD.cycle
    have hcurve : cycleCurve (ν ∘ Subtype.val) (fun _ _ huv ↦ γ huv) C_D =
        cycleCurve ν γ (C_D.map Subtype.val) := cycleCurve_induce_eq C_D
    have hzx' : z.val ≠ x.val := fun hEq ↦ hzx (Subtype.ext hEq)
    have hzy' : z.val ≠ y.val := fun hEq ↦ hzy (Subtype.ext hEq)
    obtain ⟨w0, hw0C, hw0x, hw0y, p, hpx, hpy⟩ := h.noInnerTwoCut x.val y.val z.val hzx' hzy'
    classical
    have haux : ∀ {a b : V} (q : G.Walk a b) (ha : a ∈ D), b ∈ C →
        x.val ∉ q.support → y.val ∉ q.support →
        ∃ w : D, w ∈ C_D ∧ w ≠ x ∧ w ≠ y ∧
          ∃ r : (G.induce D).Walk ⟨a, ha⟩ w, x ∉ r.support ∧ y ∉ r.support := by
      intro a b q ha hb hqx hqy
      induction q with
      | @nil u0 =>
        have hfh : ν u0 ∈ filledHull (cycleCurve ν γ (C_D.map Subtype.val)) :=
          hcurve ▸ hOCD.vertex_mem_filledHull ⟨u0, ha⟩
        have hmem := h.outer.mem_cycle_of_mem_parentCycle_of_mem_filledHull hCD_G hb hfh
        rw [List.mem_map] at hmem
        obtain ⟨w, hw, hwu⟩ := hmem
        have hwu' : w = ⟨u0, ha⟩ := Subtype.ext hwu
        rw [hwu'] at hw
        have hux : u0 ≠ x.val := fun hEq ↦ hqx (by simp [hEq])
        have huy : u0 ≠ y.val := fun hEq ↦ hqy (by simp [hEq])
        refine ⟨⟨u0, ha⟩, hw, fun hEq ↦ hux (congrArg Subtype.val hEq),
          fun hEq ↦ huy (congrArg Subtype.val hEq), Walk.nil, ?_, ?_⟩ <;>
          simp only [Walk.support_nil, List.mem_singleton]
        · exact fun hEq ↦ hux (congrArg Subtype.val hEq).symm
        · exact fun hEq ↦ huy (congrArg Subtype.val hEq).symm
      | @cons u v c huv q' ih =>
        have hux : u ≠ x.val := fun hEq ↦ hqx (by simp [hEq])
        have huy : u ≠ y.val := fun hEq ↦ hqy (by simp [hEq])
        by_cases hvD : v ∈ D
        · have hqx' : x.val ∉ q'.support := fun hm ↦ hqx (List.mem_cons_of_mem u hm)
          have hqy' : y.val ∉ q'.support := fun hm ↦ hqy (List.mem_cons_of_mem u hm)
          obtain ⟨w, hw, hwx, hwy, r, hrx, hry⟩ := ih hvD hb hqx' hqy'
          have huvD : (G.induce D).Adj ⟨u, ha⟩ ⟨v, hvD⟩ := huv
          refine ⟨w, hw, hwx, hwy, Walk.cons huvD r, ?_, ?_⟩
          · simp only [Walk.support_cons, List.mem_cons, not_or]
            exact ⟨fun hEq ↦ hux (congrArg Subtype.val hEq).symm, hrx⟩
          · simp only [Walk.support_cons, List.mem_cons, not_or]
            exact ⟨fun hEq ↦ huy (congrArg Subtype.val hEq).symm, hry⟩
        · have hfh : ν u ∈ filledHull (cycleCurve ν γ (C_D.map Subtype.val)) :=
            hcurve ▸ hOCD.vertex_mem_filledHull ⟨u, ha⟩
          have hmem := IsPlanarDrawing.mem_cycle_of_adj_jordanOutside h.outer.drawing hCD_G huv
            hfh (h_out v hvD)
          rw [List.mem_map] at hmem
          obtain ⟨w, hw, hwu⟩ := hmem
          have hwu' : w = ⟨u, ha⟩ := Subtype.ext hwu
          rw [hwu'] at hw
          refine ⟨⟨u, ha⟩, hw, fun hEq ↦ hux (congrArg Subtype.val hEq),
            fun hEq ↦ huy (congrArg Subtype.val hEq), Walk.nil, ?_, ?_⟩ <;>
            simp only [Walk.support_nil, List.mem_singleton]
          · exact fun hEq ↦ hux (congrArg Subtype.val hEq).symm
          · exact fun hEq ↦ huy (congrArg Subtype.val hEq).symm
    exact haux p z.property hw0C hpx hpy

end Basic

/-! ### 2. Deletion of an outer vertex and block-chain decomposition -/

section DeleteOuter

variable {V : Type*}

/-- Helper: given a path `P` (nodup `AdjChain`) in `G`, any two indices on the same side of `k`
are joined by a walk inside that side of `P`. -/
private lemma exists_walk_subslice {G : SimpleGraph V} {P : List V} (hch : IsAdjChain G P)
    {i j : ℕ} (hi : i < P.length) (hj : j < P.length) :
    ∃ p : G.Walk (P[i]'hi) (P[j]'hj),
      ∀ z ∈ p.support,
        ∃ m, min i j ≤ m ∧ m ≤ max i j ∧ ∃ hm : m < P.length, P[m]'hm = z := by
  suffices hle : ∀ {a b : ℕ} (hab : a ≤ b) (hb : b < P.length),
      ∃ p : G.Walk (P[a]'(by omega)) (P[b]'hb),
        ∀ z ∈ p.support, ∃ m, a ≤ m ∧ m ≤ b ∧ ∃ hm : m < P.length, P[m]'hm = z by
    rcases le_total i j with hij | hji
    · obtain ⟨p, hp⟩ := hle hij hj
      refine ⟨p, fun z hz ↦ ?_⟩
      obtain ⟨m, hm1, hm2, hm, rfl⟩ := hp z hz
      exact ⟨m, by omega, by omega, hm, rfl⟩
    · obtain ⟨p, hp⟩ := hle hji hi
      refine ⟨p.reverse, fun z hz ↦ ?_⟩
      rw [Walk.support_reverse, List.mem_reverse] at hz
      obtain ⟨m, hm1, hm2, hm, rfl⟩ := hp z hz
      exact ⟨m, by omega, by omega, hm, rfl⟩
  intro a b hab hb
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    exact ⟨Walk.nil, fun z hz ↦ by
      simp only [Walk.support_nil, List.mem_singleton] at hz
      exact ⟨0, le_rfl, le_rfl, hb, hz.symm⟩⟩
  | succ b ih =>
    by_cases hab' : a ≤ b
    · obtain ⟨p, hp⟩ := ih hab' (by omega)
      have hadj : G.Adj (P[b]'(by omega)) (P[b + 1]'hb) := hch b hb
      refine ⟨p.concat hadj, fun z hz ↦ ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hzp | rfl
      · obtain ⟨m, hm1, hm2, hm, rfl⟩ := hp z hzp
        exact ⟨m, hm1, by omega, hm, rfl⟩
      · exact ⟨b + 1, by omega, le_rfl, hb, rfl⟩
    · have haeq : a = b + 1 := by omega
      subst haeq
      exact ⟨Walk.nil, fun z hz ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at hz
        exact ⟨b + 1, le_rfl, le_rfl, hb, hz.symm⟩⟩

private lemma isAdjChain_tail_of_isSimpleCycle {G : SimpleGraph V} {C : List V}
    (hCyc : IsSimpleCycle G C) {a : V} {P : List V} (hC : C = a :: P) :
    IsAdjChain G P := fun i hi ↦ by
  have hadj := hCyc.2.2 (i + 1) (by rw [hC, List.length_cons]; omega)
  have hmod : (i + 1 + 1) % C.length = i + 2 :=
    Nat.mod_eq_of_lt (by rw [hC, List.length_cons]; omega)
  simp only [hmod] at hadj
  simpa only [hC, List.getElem_cons_succ] using hadj

/-- In a circuit graph with `C = a :: P`, removing `{a, c}` leaves `G - {a, c}` connected unless
`c` is an interior vertex of `P`; and if `c = P[k]` (`0 < k < P.length - 1`) is a cut vertex of
`G - a`, then `G - {a, c}` splits into two nonempty disconnected sides hitting `P[0]` and
`P[last]` respectively. -/
lemma deleteOuter_cutVertex_dichotomy {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : IsCircuitGraph G ν γ C) {a : V} {P : List V} (hC : C = a :: P)
    {c : ({w : V | w ≠ a} : Set V)} (hc : (G.induce ({w : V | w ≠ a} : Set V)).IsCutVertex c) :
    ∃ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < P.length),
      P[k]'(by omega) = c.val ∧
      (∀ z : V, z ≠ a → z ≠ c.val →
        (∃ p : G.Walk z (P[0]'(by omega)), a ∉ p.support ∧ c.val ∉ p.support) ∨
        (∃ p : G.Walk z (P[P.length - 1]'(by omega)), a ∉ p.support ∧ c.val ∉ p.support)) ∧
      (∀ p : G.Walk (P[0]'(by omega)) (P[P.length - 1]'(by omega)),
        a ∈ p.support ∨ c.val ∈ p.support) := by
  have hnodup : (a :: P).Nodup := hC ▸ h.outer.cycle.1
  rw [List.nodup_cons] at hnodup
  obtain ⟨ha_notP, hP_nodup⟩ := hnodup
  have hP_len : 2 ≤ P.length := by
    have h3 : 3 ≤ C.length := h.outer.cycle.2.1
    rw [hC, List.length_cons] at h3; omega
  have hP_ch : IsAdjChain G P := isAdjChain_tail_of_isSimpleCycle h.outer.cycle hC
  have hP_ne_a : ∀ i (hi : i < P.length), P[i]'hi ≠ a := fun i hi heq ↦
    ha_notP (heq ▸ List.getElem_mem hi)
  have hinjP := List.nodup_iff_injective_getElem.mp hP_nodup
  have hc_int : ∃ (k : ℕ) (_ : 0 < k) (_ : k + 1 < P.length), P[k]'(by omega) = c.val := by
    by_contra hnot
    push Not at hnot
    have hreach_P : ∀ i j (hi : i < P.length) (hj : j < P.length),
        P[i]'hi ≠ c.val → P[j]'hj ≠ c.val →
        ∃ p : G.Walk (P[i]'hi) (P[j]'hj), a ∉ p.support ∧ c.val ∉ p.support := by
      intro i j hi hj hi_ne hj_ne
      obtain ⟨p, hp⟩ := exists_walk_subslice hP_ch hi hj
      refine ⟨p, ?_, ?_⟩
      · intro ha_m
        obtain ⟨m, -, -, hm, hma⟩ := hp a ha_m
        exact hP_ne_a m hm hma
      · intro hc_m
        obtain ⟨m, hm1, hm2, hm, hmc⟩ := hp c.val hc_m
        by_cases hm0 : m = 0
        · subst hm0
          have : i = 0 ∨ j = 0 := by omega
          rcases this with rfl | rfl
          · exact hi_ne hmc
          · exact hj_ne hmc
        · by_cases hml : m + 1 < P.length
          · exact hnot m (by omega) hml hmc
          · have hml' : m = P.length - 1 := by omega
            have : i = P.length - 1 ∨ j = P.length - 1 := by omega
            rcases this with rfl | rfl
            · exact hi_ne (by simpa [hml'] using hmc)
            · exact hj_ne (by simpa [hml'] using hmc)
    rw [isCutVertex_iff_exists_forall_walk_mem_support] at hc
    obtain ⟨u, w, huc, hwc, -, hall⟩ := hc
    have huc' : u.val ≠ c.val := fun hEq ↦ huc (Subtype.ext hEq)
    have hwc' : w.val ≠ c.val := fun hEq ↦ hwc (Subtype.ext hEq)
    obtain ⟨w1, hw1C, hw1a, hw1c, p1, hp1a, hp1c⟩ := h.noInnerTwoCut a c.val u.val u.property huc'
    obtain ⟨w2, hw2C, hw2a, hw2c, p2, hp2a, hp2c⟩ := h.noInnerTwoCut a c.val w.val w.property hwc'
    rw [hC, List.mem_cons] at hw1C hw2C
    obtain ⟨i1, hi1, rfl⟩ := List.mem_iff_getElem.mp (hw1C.resolve_left hw1a)
    obtain ⟨i2, hi2, rfl⟩ := List.mem_iff_getElem.mp (hw2C.resolve_left hw2a)
    obtain ⟨pm, hpma, hpmc⟩ := hreach_P i1 i2 hi1 hi2 hw1c hw2c
    let q : G.Walk u.val w.val := (p1.append pm).append p2.reverse
    have hqa : a ∉ q.support := by
      intro hm
      rcases (Walk.mem_support_append_iff _ _).mp hm with hm1 | hm2
      · rcases (Walk.mem_support_append_iff _ _).mp hm1 with h1 | h2
        · exact hp1a h1
        · exact hpma h2
      · rw [Walk.support_reverse, List.mem_reverse] at hm2; exact hp2a hm2
    have hqc : c.val ∉ q.support := by
      intro hm
      rcases (Walk.mem_support_append_iff _ _).mp hm with hm1 | hm2
      · rcases (Walk.mem_support_append_iff _ _).mp hm1 with h1 | h2
        · exact hp1c h1
        · exact hpmc h2
      · rw [Walk.support_reverse, List.mem_reverse] at hm2; exact hp2c hm2
    let q' : (G.induce ({w : V | w ≠ a} : Set V)).Walk u w :=
      q.induce ({w : V | w ≠ a} : Set V) fun x hx hEq ↦ hqa (hEq ▸ hx)
    exact hqc (mem_support_of_mem_induce (hall q'))
  obtain ⟨k, hk0, hk1, hPk⟩ := hc_int
  have hreach_sides : ∀ z : V, z ≠ a → z ≠ c.val →
      (∃ p : G.Walk z (P[0]'(by omega)), a ∉ p.support ∧ c.val ∉ p.support) ∨
      (∃ p : G.Walk z (P[P.length - 1]'(by omega)), a ∉ p.support ∧ c.val ∉ p.support) := by
    intro z hza hzc
    obtain ⟨w, hwC, hwa, hwc, p, hpa, hpc⟩ := h.noInnerTwoCut a c.val z hza hzc
    rw [hC, List.mem_cons] at hwC
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp (hwC.resolve_left hwa)
    have hmk : m ≠ k := fun hEq ↦ hwc (hEq ▸ hPk)
    rcases lt_or_gt_of_ne hmk with hlt | hgt
    · left
      obtain ⟨q, hq⟩ := exists_walk_subslice hP_ch hm (by omega : 0 < P.length)
      refine ⟨p.append q, ?_, ?_⟩
      · intro hm'
        rcases (Walk.mem_support_append_iff p q).mp hm' with h1 | h2
        · exact hpa h1
        · obtain ⟨r, -, -, hr, hra⟩ := hq a h2
          exact hP_ne_a r hr hra
      · intro hm'
        rcases (Walk.mem_support_append_iff p q).mp hm' with h1 | h2
        · exact hpc h1
        · obtain ⟨r, -, hr2, hr, hrc⟩ := hq c.val h2
          have hrk : r = k := congrArg Fin.val (hinjP (hrc.trans hPk.symm) :
            (⟨r, hr⟩ : Fin P.length) = ⟨k, by omega⟩)
          omega
    · right
      obtain ⟨q, hq⟩ := exists_walk_subslice hP_ch hm (by omega : P.length - 1 < P.length)
      refine ⟨p.append q, ?_, ?_⟩
      · intro hm'
        rcases (Walk.mem_support_append_iff p q).mp hm' with h1 | h2
        · exact hpa h1
        · obtain ⟨r, -, -, hr, hra⟩ := hq a h2
          exact hP_ne_a r hr hra
      · intro hm'
        rcases (Walk.mem_support_append_iff p q).mp hm' with h1 | h2
        · exact hpc h1
        · obtain ⟨r, hr1, -, hr, hrc⟩ := hq c.val h2
          have hrk : r = k := congrArg Fin.val (hinjP (hrc.trans hPk.symm) :
            (⟨r, hr⟩ : Fin P.length) = ⟨k, by omega⟩)
          omega
  refine ⟨k, hk0, hk1, hPk, hreach_sides, ?_⟩
  intro p0
  by_contra hnot
  push Not at hnot
  obtain ⟨hp0a, hp0c⟩ := hnot
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hc
  obtain ⟨u, w, huc, hwc, -, hall⟩ := hc
  have huc' : u.val ≠ c.val := fun hEq ↦ huc (Subtype.ext hEq)
  have hwc' : w.val ≠ c.val := fun hEq ↦ hwc (Subtype.ext hEq)
  have hu0 : ∃ q : G.Walk u.val (P[0]'(by omega)), a ∉ q.support ∧ c.val ∉ q.support := by
    rcases hreach_sides u.val u.property huc' with hL | ⟨q, hqa, hqc⟩
    · exact hL
    · refine ⟨q.append p0.reverse, ?_, ?_⟩
      · intro hm; rcases (Walk.mem_support_append_iff _ _).mp hm with h1 | h2
        · exact hqa h1
        · rw [Walk.support_reverse, List.mem_reverse] at h2; exact hp0a h2
      · intro hm; rcases (Walk.mem_support_append_iff _ _).mp hm with h1 | h2
        · exact hqc h1
        · rw [Walk.support_reverse, List.mem_reverse] at h2; exact hp0c h2
  have hw0 : ∃ q : G.Walk w.val (P[0]'(by omega)), a ∉ q.support ∧ c.val ∉ q.support := by
    rcases hreach_sides w.val w.property hwc' with hL | ⟨q, hqa, hqc⟩
    · exact hL
    · refine ⟨q.append p0.reverse, ?_, ?_⟩
      · intro hm; rcases (Walk.mem_support_append_iff _ _).mp hm with h1 | h2
        · exact hqa h1
        · rw [Walk.support_reverse, List.mem_reverse] at h2; exact hp0a h2
      · intro hm; rcases (Walk.mem_support_append_iff _ _).mp hm with h1 | h2
        · exact hqc h1
        · rw [Walk.support_reverse, List.mem_reverse] at h2; exact hp0c h2
  obtain ⟨q1, hq1a, hq1c⟩ := hu0
  obtain ⟨q2, hq2a, hq2c⟩ := hw0
  let q : G.Walk u.val w.val := q1.append q2.reverse
  have hqa : a ∉ q.support := fun hm ↦ by
    rcases (Walk.mem_support_append_iff _ _).mp hm with h1 | h2
    · exact hq1a h1
    · rw [Walk.support_reverse, List.mem_reverse] at h2; exact hq2a h2
  have hqc : c.val ∉ q.support := fun hm ↦ by
    rcases (Walk.mem_support_append_iff _ _).mp hm with h1 | h2
    · exact hq1c h1
    · rw [Walk.support_reverse, List.mem_reverse] at h2; exact hq2c h2
  let q' : (G.induce ({w : V | w ≠ a} : Set V)).Walk u w :=
    q.induce ({w : V | w ≠ a} : Set V) fun x hx hEq ↦ hqa (hEq ▸ hx)
  exact hqc (mem_support_of_mem_induce (hall q'))

/-- **Cut-vertex split of `G - a`**: if `v = P[k]` is a cut vertex of `G - a`, then `V \ {a, v}`
partitions into two nonempty sets `L, R` with no edges between them, `L ∩ P = P.take k`,
`R ∩ P = P.drop (k + 1)`, and every vertex of `L` (resp. `R`) reaches `P[0]` inside `L`
(resp. `P[last]` inside `R`). -/
theorem deleteOuter_cutSplit {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : IsCircuitGraph G ν γ C) {a : V} {P : List V} (hC : C = a :: P)
    {v : ({w : V | w ≠ a} : Set V)} (hv : (G.induce ({w : V | w ≠ a} : Set V)).IsCutVertex v) :
    ∃ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < P.length) (L R : Set V),
      P[k]'(by omega) = v.val ∧
      Disjoint L R ∧
      (∀ z : V, z ≠ a → z ≠ v.val → z ∈ L ∨ z ∈ R) ∧
      (∀ z ∈ L, z ≠ a ∧ z ≠ v.val) ∧
      (∀ z ∈ R, z ≠ a ∧ z ≠ v.val) ∧
      (∀ x ∈ L, ∀ y ∈ R, ¬ G.Adj x y) ∧
      (∀ i (hi : i < P.length), i < k → P[i]'hi ∈ L) ∧
      (∀ i (hi : i < P.length), k < i → P[i]'hi ∈ R) ∧
      (∀ z ∈ L, ∃ q : G.Walk z (P[0]'(by omega)), ∀ x ∈ q.support, x ∈ L) ∧
      (∀ z ∈ R, ∃ q : G.Walk z (P[P.length - 1]'(by omega)),
        ∀ x ∈ q.support, x ∈ R) := by
  obtain ⟨k, hk0, hk1, hPk, hreach, hsep⟩ := deleteOuter_cutVertex_dichotomy h hC hv
  have hnodup : (a :: P).Nodup := hC ▸ h.outer.cycle.1
  rw [List.nodup_cons] at hnodup
  obtain ⟨ha_notP, hP_nodup⟩ := hnodup
  have hP_ch : IsAdjChain G P := isAdjChain_tail_of_isSimpleCycle h.outer.cycle hC
  have hP_ne_a : ∀ i (hi : i < P.length), P[i]'hi ≠ a := fun i hi heq ↦
    ha_notP (heq ▸ List.getElem_mem hi)
  have hinjP := List.nodup_iff_injective_getElem.mp hP_nodup
  let L : Set V := {z : V | z ≠ a ∧ z ≠ v.val ∧
    ∃ p : G.Walk z (P[0]'(by omega)), a ∉ p.support ∧ v.val ∉ p.support}
  let R : Set V := {z : V | z ≠ a ∧ z ≠ v.val ∧
    ∃ p : G.Walk z (P[P.length - 1]'(by omega)), a ∉ p.support ∧ v.val ∉ p.support}
  have hdisj : Disjoint L R := Set.disjoint_left.mpr fun z hzL hzR ↦ by
    obtain ⟨-, -, pL, hpLa, hpLv⟩ := hzL
    obtain ⟨-, -, pR, hpRa, hpRv⟩ := hzR
    rcases hsep (pL.reverse.append pR) with ha | hv'
    · rcases (Walk.mem_support_append_iff _ _).mp ha with h1 | h2
      · rw [Walk.support_reverse, List.mem_reverse] at h1; exact hpLa h1
      · exact hpRa h2
    · rcases (Walk.mem_support_append_iff _ _).mp hv' with h1 | h2
      · rw [Walk.support_reverse, List.mem_reverse] at h1; exact hpLv h1
      · exact hpRv h2
  refine ⟨k, hk0, hk1, L, R, hPk, hdisj,
    fun z hza hzv ↦ by
      rcases hreach z hza hzv with hL | hR
      · exact Or.inl ⟨hza, hzv, hL⟩
      · exact Or.inr ⟨hza, hzv, hR⟩,
    fun z hz ↦ ⟨hz.1, hz.2.1⟩, fun z hz ↦ ⟨hz.1, hz.2.1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hxL y hyR hxy
    have hyR' := hyR
    obtain ⟨-, -, pL, hpLa, hpLv⟩ := hxL
    obtain ⟨hyR1, hyR2, -, -, -⟩ := hyR
    have hyL : y ∈ L := ⟨hyR1, hyR2, Walk.cons hxy.symm pL,
      by simp [hyR1.symm, hpLa], by simp [hyR2.symm, hpLv]⟩
    exact Set.disjoint_left.mp hdisj hyL hyR'
  · intro i hi hik
    have hne_v : P[i]'hi ≠ v.val := fun hEq ↦ by
      have : i = k := congrArg Fin.val (hinjP (hEq.trans hPk.symm) :
        (⟨i, hi⟩ : Fin P.length) = ⟨k, by omega⟩)
      omega
    obtain ⟨p, hp⟩ := exists_walk_subslice hP_ch hi (by omega : 0 < P.length)
    refine ⟨hP_ne_a i hi, hne_v, p, ?_, ?_⟩
    · intro hm; obtain ⟨m, -, -, hm', hma⟩ := hp a hm; exact hP_ne_a m hm' hma
    · intro hm; obtain ⟨m, -, hm2, hm', hmv⟩ := hp v.val hm
      have hmk : m = k := congrArg Fin.val (hinjP (hmv.trans hPk.symm) :
        (⟨m, hm'⟩ : Fin P.length) = ⟨k, by omega⟩)
      omega
  · intro i hi hki
    have hne_v : P[i]'hi ≠ v.val := fun hEq ↦ by
      have : i = k := congrArg Fin.val (hinjP (hEq.trans hPk.symm) :
        (⟨i, hi⟩ : Fin P.length) = ⟨k, by omega⟩)
      omega
    obtain ⟨p, hp⟩ := exists_walk_subslice hP_ch hi (by omega : P.length - 1 < P.length)
    refine ⟨hP_ne_a i hi, hne_v, p, ?_, ?_⟩
    · intro hm; obtain ⟨m, -, -, hm', hma⟩ := hp a hm; exact hP_ne_a m hm' hma
    · intro hm; obtain ⟨m, hm1, -, hm', hmv⟩ := hp v.val hm
      have hmk : m = k := congrArg Fin.val (hinjP (hmv.trans hPk.symm) :
        (⟨m, hm'⟩ : Fin P.length) = ⟨k, by omega⟩)
      omega
  · intro z hzL
    obtain ⟨-, -, p, hpa, hpv⟩ := hzL
    refine ⟨p, fun x hx ↦ ?_⟩
    classical
    refine ⟨fun hEq ↦ hpa (hEq ▸ hx), fun hEq ↦ hpv (hEq ▸ hx), p.dropUntil x hx,
      fun hm ↦ hpa (p.support_dropUntil_subset_support hx hm),
      fun hm ↦ hpv (p.support_dropUntil_subset_support hx hm)⟩
  · intro z hzR
    obtain ⟨-, -, p, hpa, hpv⟩ := hzR
    refine ⟨p, fun x hx ↦ ?_⟩
    classical
    refine ⟨fun hEq ↦ hpa (hEq ▸ hx), fun hEq ↦ hpv (hEq ▸ hx), p.dropUntil x hx,
      fun hm ↦ hpa (p.support_dropUntil_subset_support hx hm),
      fun hm ↦ hpv (p.support_dropUntil_subset_support hx hm)⟩

/-- **Unique-block decomposition of `G - a` around a non-cut outer vertex `v`**:
for `C = a :: P` and `v = P[iv]` NOT a cut vertex of `G - a`, the unique block `D` of `G - a`
containing `v` satisfies `V \ {a} = L ⊔ D ⊔ R` where:
* `D ∩ P` is the contiguous slice `P[i1 .. i2]` (`i1 ≤ iv ≤ i2`),
* `L` is empty iff `i1 = 0`, and every edge from `L` to `V \ (L ∪ {a})` hits `c1 = P[i1]`,
* `R` is empty iff `i2 = P.length - 1`, and every edge from `R` to `V \ (R ∪ {a})` hits
  `c2 = P[i2]`,
* every walk in `G - a` between `x, y ∈ D` with internal vertices outside `D` has
  `x = y ∨ G.Adj x y`. -/
theorem deleteOuter_uniqueBlock [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : IsCircuitGraph G ν γ C) {a : V} {P : List V} (hC : C = a :: P)
    {iv : ℕ} (hiv : iv < P.length)
    (hncut : ¬ (G.induce ({w : V | w ≠ a} : Set V)).IsCutVertex
      ⟨P[iv]'hiv, fun hEq ↦ ((List.nodup_cons.mp (hC ▸ h.outer.cycle.1)).1)
        (hEq ▸ List.getElem_mem hiv)⟩) :
    ∃ (D L R : Set V) (i1 i2 : ℕ) (hi1 : i1 ≤ iv) (hi2 : iv ≤ i2) (hi2_lt : i2 < P.length),
      (∀ z ∈ D, z ≠ a) ∧ (∀ z ∈ L, z ≠ a) ∧ (∀ z ∈ R, z ≠ a) ∧
      Disjoint L D ∧ Disjoint D R ∧ Disjoint L R ∧
      (∀ z : V, z ≠ a → z ∈ L ∨ z ∈ D ∨ z ∈ R) ∧
      P[iv]'hiv ∈ D ∧ P[i1]'(by omega) ∈ D ∧ P[i2]'hi2_lt ∈ D ∧
      (G.induce ({w : V | w ≠ a} : Set V)).IsBlock
        {x : ({w : V | w ≠ a} : Set V) | x.val ∈ D} ∧
      (∀ i (hi : i < P.length), i < i1 → P[i]'hi ∈ L) ∧
      (∀ i (hi : i < P.length), i1 ≤ i → i ≤ i2 → P[i]'hi ∈ D) ∧
      (∀ i (hi : i < P.length), i2 < i → P[i]'hi ∈ R) ∧
      (i1 = 0 → L = ∅) ∧ (i2 = P.length - 1 → R = ∅) ∧
      (∀ x ∈ L, ∀ y, y ≠ a → y ∉ L → G.Adj x y → y = P[i1]'(by omega)) ∧
      (∀ x ∈ R, ∀ y, y ≠ a → y ∉ R → G.Adj x y → y = P[i2]'hi2_lt) ∧
      (∀ x ∈ L, ∃ q : G.Walk x (P[0]'(by omega)), ∀ z ∈ q.support, z ∈ L) ∧
      (∀ x ∈ R, ∃ q : G.Walk x (P[P.length - 1]'(by omega)), ∀ z ∈ q.support, z ∈ R) ∧
      (∀ x ∈ D, ∀ y ∈ D, ∀ p : G.Walk x y, a ∉ p.support →
        (∀ z ∈ p.support, z ≠ x → z ≠ y → z ∉ D) → x = y ∨ G.Adj x y) := by
  classical
  let Va := ({w : V | w ≠ a} : Set V)
  let H : SimpleGraph Va := G.induce Va
  have hnodup : (a :: P).Nodup := hC ▸ h.outer.cycle.1
  rw [List.nodup_cons] at hnodup
  obtain ⟨ha_notP, hP_nodup⟩ := hnodup
  have hP_len : 2 ≤ P.length := by
    have h3 : 3 ≤ C.length := h.outer.cycle.2.1
    rw [hC, List.length_cons] at h3; omega
  have hP_ch : IsAdjChain G P := isAdjChain_tail_of_isSimpleCycle h.outer.cycle hC
  have hP_ne_a : ∀ i (hi : i < P.length), P[i]'hi ≠ a := fun i hi heq ↦
    ha_notP (heq ▸ List.getElem_mem hi)
  have hinjP := List.nodup_iff_injective_getElem.mp hP_nodup
  have hidx_eq : ∀ {j1 j2 : ℕ} (hj1 : j1 < P.length) (hj2 : j2 < P.length),
      P[j1]'hj1 = P[j2]'hj2 → j1 = j2 := fun {j1 j2} hj1 hj2 hEq ↦
    congrArg Fin.val (hinjP hEq : (⟨j1, hj1⟩ : Fin P.length) = ⟨j2, hj2⟩)
  let v' : Va := ⟨P[iv]'hiv, hP_ne_a iv hiv⟩
  have hv'_ncut : ¬ H.IsCutVertex v' := hncut
  have hH_conn : H.Connected :=
    @SimpleGraph.Connected.mk Va H (fun x y ↦ by
      obtain ⟨p, hpa⟩ := h.exists_walk_notMem x.property y.property
      exact ⟨p.induce Va fun z hz hEq ↦ hpa (hEq ▸ hz)⟩) ⟨v'⟩
  obtain ⟨B, ⟨hB, hvB⟩, hB_uniq⟩ := (not_isCutVertex_iff_existsUnique_isBlock_mem.mp hncut)
  let D : Set V := {z : V | ∃ hz : z ≠ a, (⟨z, hz⟩ : Va) ∈ B}
  have hD_ne_a : ∀ z ∈ D, z ≠ a := fun z hz ↦ hz.1
  have hB_eq : {x : Va | x.val ∈ D} = B :=
    Set.ext fun x ↦ ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨x.property, hx⟩⟩
  have hcut_side : ∀ (c : Va), c ∈ B → H.IsCutVertex c →
      ∃ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < P.length),
        P[k]'(by omega) = c.val ∧
        ((k < iv ∧ ∀ x ∈ B, x ≠ c →
            ∃ p : G.Walk x.val (P[P.length - 1]'(by omega)),
              a ∉ p.support ∧ c.val ∉ p.support) ∨
         (iv < k ∧ ∀ x ∈ B, x ≠ c →
            ∃ p : G.Walk x.val (P[0]'(by omega)),
              a ∉ p.support ∧ c.val ∉ p.support)) := by
    intro c hcB hcut
    obtain ⟨k, hk0, hk1, hPk, hreach, hsep⟩ := deleteOuter_cutVertex_dichotomy h hC hcut
    have hc_ne_v : c ≠ v' := fun hEq ↦ hv'_ncut (hEq ▸ hcut)
    have hkv : k ≠ iv := fun hEq ↦ hc_ne_v (Subtype.ext (by simpa [hEq] using hPk.symm))
    have hconn_v : ∀ x ∈ B, x ≠ c →
        ∃ q : G.Walk x.val v'.val, a ∉ q.support ∧ c.val ∉ q.support := by
      intro x hxB hxc
      obtain ⟨r, hr⟩ := exists_walk_forall_mem_support_mem_and_ne
        hB.connected hB.not_isCutVertex hxB hvB hxc hc_ne_v.symm
      refine ⟨r.map (Embedding.induce Va).toHom, ?_, ?_⟩
      · intro hm; obtain ⟨z, -, hza⟩ := mem_support_map_induce r hm; exact z.property hza
      · intro hm; obtain ⟨z, hz, hzc⟩ := mem_support_map_induce r hm
        exact (hr z hz).2 (Subtype.ext hzc)
    rcases lt_or_gt_of_ne hkv with hlt | hgt
    · refine ⟨k, hk0, hk1, hPk, Or.inl ⟨hlt, fun x hxB hxc ↦ ?_⟩⟩
      obtain ⟨q1, hq1a, hq1c⟩ := hconn_v x hxB hxc
      obtain ⟨q2, hq2⟩ := exists_walk_subslice hP_ch hiv (by omega : P.length - 1 < P.length)
      refine ⟨q1.append q2, ?_, ?_⟩
      · intro hm; rcases (Walk.mem_support_append_iff _ _).mp hm with h1 | h2
        · exact hq1a h1
        · obtain ⟨m, -, -, hm', hma⟩ := hq2 a h2; exact hP_ne_a m hm' hma
      · intro hm; rcases (Walk.mem_support_append_iff _ _).mp hm with h1 | h2
        · exact hq1c h1
        · obtain ⟨m, hm1, -, hm', hmc⟩ := hq2 c.val h2
          have hmk : m = k := hidx_eq hm' (by omega) (hmc.trans hPk.symm)
          omega
    · refine ⟨k, hk0, hk1, hPk, Or.inr ⟨hgt, fun x hxB hxc ↦ ?_⟩⟩
      obtain ⟨q1, hq1a, hq1c⟩ := hconn_v x hxB hxc
      obtain ⟨q2, hq2⟩ := exists_walk_subslice hP_ch hiv (by omega : 0 < P.length)
      refine ⟨q1.append q2, ?_, ?_⟩
      · intro hm; rcases (Walk.mem_support_append_iff _ _).mp hm with h1 | h2
        · exact hq1a h1
        · obtain ⟨m, -, -, hm', hma⟩ := hq2 a h2; exact hP_ne_a m hm' hma
      · intro hm; rcases (Walk.mem_support_append_iff _ _).mp hm with h1 | h2
        · exact hq1c h1
        · obtain ⟨m, -, hm2, hm', hmc⟩ := hq2 c.val h2
          have hmk : m = k := hidx_eq hm' (by omega) (hmc.trans hPk.symm)
          omega
  have huniq_left : ∀ c1 c2 : Va, c1 ∈ B → c2 ∈ B →
      H.IsCutVertex c1 → H.IsCutVertex c2 →
      ∀ k1 k2 (hk1 : k1 < P.length) (hk2 : k2 < P.length),
        P[k1]'hk1 = c1.val → P[k2]'hk2 = c2.val → k1 < iv → k2 < iv → c1 = c2 := by
    intro c1 c2 hc1B hc2B hcut1 hcut2 k1 k2 hk1 hk2 hP1 hP2 hk1v hk2v
    by_contra hne
    have hk_ne : k1 ≠ k2 := fun hEq ↦
      hne (Subtype.ext (hP1.symm.trans (by simpa [hEq] using hP2)))
    suffices haux : ∀ (ca cb : Va), ca ∈ B → cb ∈ B → H.IsCutVertex cb →
        ∀ ka kb (hka : ka < P.length) (hkb : kb < P.length),
          P[ka]'hka = ca.val → P[kb]'hkb = cb.val → ka < kb → kb < iv → False by
      rcases lt_or_gt_of_ne hk_ne with hlt | hgt
      · exact haux c1 c2 hc1B hc2B hcut2 k1 k2 hk1 hk2 hP1 hP2 hlt hk2v
      · exact haux c2 c1 hc2B hc1B hcut1 k2 k1 hk2 hk1 hP2 hP1 hgt hk1v
    intro ca cb hcaB hcbB hcutb ka kb hka hkb hPa hPb hlt hkbv
    obtain ⟨kb', hk0', hk1', hPb', hside⟩ := hcut_side cb hcbB hcutb
    have hkb_eq : kb' = kb := hidx_eq (by omega) hkb (hPb'.trans hPb.symm)
    subst kb'
    have hsideL := hside.resolve_right (fun hr ↦ by omega)
    have hca_ne_cb : ca ≠ cb := fun hEq ↦ by
      have := hidx_eq hka hkb (hPa.trans ((congrArg Subtype.val hEq).trans hPb.symm))
      omega
    obtain ⟨pR, hpRa, hpRb⟩ := hsideL.2 ca hcaB hca_ne_cb
    obtain ⟨pL, hpL⟩ := exists_walk_subslice hP_ch (by omega : 0 < P.length) hka
    obtain ⟨kb'', hk0'', hk1'', hPb'', -, hsep⟩ := deleteOuter_cutVertex_dichotomy h hC hcutb
    have hkb'' : kb'' = kb := hidx_eq (by omega) hkb (hPb''.trans hPb.symm)
    subst kb''
    rcases hsep (pL.append (pR.copy hPa.symm rfl)) with ha_m | hb_m
    · rcases (Walk.mem_support_append_iff _ _).mp ha_m with h1 | h2
      · obtain ⟨m, -, -, hm, hma⟩ := hpL a h1; exact hP_ne_a m hm hma
      · rw [Walk.support_copy] at h2; exact hpRa h2
    · rcases (Walk.mem_support_append_iff _ _).mp hb_m with h1 | h2
      · obtain ⟨m, -, hm2, hm, hmb⟩ := hpL cb.val h1
        have hmk : m = kb := hidx_eq hm hkb (hmb.trans hPb.symm)
        omega
      · rw [Walk.support_copy] at h2; exact hpRb h2
  have huniq_right : ∀ c1 c2 : Va, c1 ∈ B → c2 ∈ B →
      H.IsCutVertex c1 → H.IsCutVertex c2 →
      ∀ k1 k2 (hk1 : k1 < P.length) (hk2 : k2 < P.length),
        P[k1]'hk1 = c1.val → P[k2]'hk2 = c2.val → iv < k1 → iv < k2 → c1 = c2 := by
    intro c1 c2 hc1B hc2B hcut1 hcut2 k1 k2 hk1 hk2 hP1 hP2 hk1v hk2v
    by_contra hne
    have hk_ne : k1 ≠ k2 := fun hEq ↦
      hne (Subtype.ext (hP1.symm.trans (by simpa [hEq] using hP2)))
    suffices haux : ∀ (ca cb : Va), ca ∈ B → cb ∈ B → H.IsCutVertex cb →
        ∀ ka kb (hka : ka < P.length) (hkb : kb < P.length),
          P[ka]'hka = ca.val → P[kb]'hkb = cb.val → iv < kb → kb < ka → False by
      rcases lt_or_gt_of_ne hk_ne with hlt | hgt
      · exact haux c2 c1 hc2B hc1B hcut1 k2 k1 hk2 hk1 hP2 hP1 hk1v hlt
      · exact haux c1 c2 hc1B hc2B hcut2 k1 k2 hk1 hk2 hP1 hP2 hk2v hgt
    intro ca cb hcaB hcbB hcutb ka kb hka hkb hPa hPb hkbv hlt
    obtain ⟨kb', hk0', hk1', hPb', hside⟩ := hcut_side cb hcbB hcutb
    have hkb_eq : kb' = kb := hidx_eq (by omega) hkb (hPb'.trans hPb.symm)
    subst kb'
    have hsideR := hside.resolve_left (fun hl ↦ by omega)
    have hca_ne_cb : ca ≠ cb := fun hEq ↦ by
      have := hidx_eq hka hkb (hPa.trans ((congrArg Subtype.val hEq).trans hPb.symm))
      omega
    obtain ⟨pL, hpLa, hpLb⟩ := hsideR.2 ca hcaB hca_ne_cb
    obtain ⟨pR, hpR⟩ := exists_walk_subslice hP_ch hka (by omega : P.length - 1 < P.length)
    obtain ⟨kb'', hk0'', hk1'', hPb'', -, hsep⟩ := deleteOuter_cutVertex_dichotomy h hC hcutb
    have hkb'' : kb'' = kb := hidx_eq (by omega) hkb (hPb''.trans hPb.symm)
    subst kb''
    rcases hsep ((pL.copy hPa.symm rfl).reverse.append pR) with ha_m | hb_m
    · rcases (Walk.mem_support_append_iff _ _).mp ha_m with h1 | h2
      · rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at h1; exact hpLa h1
      · obtain ⟨m, -, -, hm, hma⟩ := hpR a h2; exact hP_ne_a m hm hma
    · rcases (Walk.mem_support_append_iff _ _).mp hb_m with h1 | h2
      · rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at h1; exact hpLb h1
      · obtain ⟨m, hm1, -, hm, hmb⟩ := hpR cb.val h2
        have hmk : m = kb := hidx_eq hm hkb (hmb.trans hPb.symm)
        omega
  have hattach : ∀ x : Va, x ∉ B →
      ∃ c ∈ B, H.IsCutVertex c ∧
        ∃ p : G.Walk x.val c.val, a ∉ p.support ∧ (∀ z ∈ p.support, z ≠ c.val → z ∉ D) ∧
          (∀ q : G.Walk x.val v'.val, a ∈ q.support ∨ c.val ∈ q.support) := by
    intro x hxB
    obtain ⟨w⟩ := hH_conn x v'
    have hfirst : ∀ {u w0 : Va} (p : H.Walk u w0), u ∉ B → w0 ∈ B →
        ∃ (y c : Va), y ∉ B ∧ c ∈ B ∧ H.Adj y c ∧
          ∃ p1 : H.Walk u y, ∀ z ∈ p1.support, z ∉ B := by
      intro u w0 p huB hw0B
      induction p with
      | nil => exact (huB hw0B).elim
      | @cons u1 u2 _ hu12 p' ih =>
        by_cases hu2B : u2 ∈ B
        · exact ⟨u1, u2, huB, hu2B, hu12, Walk.nil, fun z hz ↦ by
            simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ huB⟩
        · obtain ⟨y, c, hyB, hcB, hyc, p1, hp1⟩ := ih hu2B hw0B
          exact ⟨y, c, hyB, hcB, hyc, Walk.cons hu12 p1, fun z hz ↦ by
            simp only [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact huB
            · exact hp1 z hz'⟩
    obtain ⟨y, c, hyB, hcB, hyc, p1, hp1⟩ := hfirst w hxB hvB
    obtain ⟨B', ⟨hB', hycB'⟩, -⟩ := hyc.existsUnique_isBlock_superset_pair
    have hB'ne : B' ≠ B := fun hEq ↦ hyB (hEq ▸ hycB' (by simp))
    have hcut : H.IsCutVertex c := hB'.isCutVertex_of_ne hB hB'ne (hycB' (by simp)) hcB
    refine ⟨c, hcB, hcut, (p1.concat hyc).map (Embedding.induce Va).toHom, ?_, ?_, ?_⟩
    · intro hm; obtain ⟨z, -, hza⟩ :=
        mem_support_map_induce (p1.concat hyc) hm; exact z.property hza
    · intro z hz hzc hzD
      obtain ⟨u, hu, rfl⟩ := mem_support_map_induce (p1.concat hyc) hz
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hu
      rcases hu with hu1 | rfl
      · exact hp1 u hu1 (hB_eq ▸ hzD)
      · exact hzc rfl
    · intro q
      by_contra hnot
      push Not at hnot
      obtain ⟨hqa, hqc⟩ := hnot
      let q' : H.Walk x v' := q.induce Va fun z hz hEq ↦ hqa (hEq ▸ hz)
      have hc_mem : c ∈ (p1.reverse.append q').support :=
        hB'.mem_support_of_ne hB hB'ne (hycB' (by simp)) hcB (hycB' (by simp)) hvB
          (p1.reverse.append q')
      rcases (Walk.mem_support_append_iff _ _).mp hc_mem with h1 | h2
      · rw [Walk.support_reverse, List.mem_reverse] at h1
        exact hp1 c h1 hcB
      · exact hqc (mem_support_of_mem_induce h2)
  let PL : Prop := ∃ c ∈ B, H.IsCutVertex c ∧
    ∃ (k : ℕ) (hk : k < P.length), 0 < k ∧ k < iv ∧ P[k]'hk = c.val
  let PR : Prop := ∃ c ∈ B, H.IsCutVertex c ∧
    ∃ (k : ℕ) (hk : k < P.length), iv < k ∧ k + 1 < P.length ∧ P[k]'hk = c.val
  let i1 : ℕ := if hL : PL then Classical.choose (Classical.choose_spec hL).2.2 else 0
  let i2 : ℕ := if hR : PR then Classical.choose (Classical.choose_spec hR).2.2 else P.length - 1
  have hi1_le : i1 ≤ iv := by
    dsimp only [i1]; split_ifs with hL
    · obtain ⟨-, -, hkiv, -⟩ := Classical.choose_spec (Classical.choose_spec hL).2.2
      exact hkiv.le
    · exact Nat.zero_le _
  have hi2_ge : iv ≤ i2 := by
    dsimp only [i2]; split_ifs with hR
    · obtain ⟨-, hkiv, -, -⟩ := Classical.choose_spec (Classical.choose_spec hR).2.2
      exact hkiv.le
    · omega
  have hi2_lt : i2 < P.length := by
    dsimp only [i2]; split_ifs with hR
    · obtain ⟨hk, -, -, -⟩ := Classical.choose_spec (Classical.choose_spec hR).2.2
      exact hk
    · omega
  have hPi1_cut : i1 ≠ 0 →
      (⟨P[i1]'(by omega), hP_ne_a i1 (by omega)⟩ : Va) ∈ B ∧
      H.IsCutVertex ⟨P[i1]'(by omega), hP_ne_a i1 (by omega)⟩ ∧ i1 < iv := by
    intro hne0
    have hL : PL := by by_contra hnot; simp [i1, hnot] at hne0
    have hi1_eq : i1 = Classical.choose (Classical.choose_spec hL).2.2 := by simp [i1, hL]
    have hc_spec := Classical.choose_spec hL
    obtain ⟨hk, -, hkiv, hPk⟩ := Classical.choose_spec hc_spec.2.2
    have hsub : (⟨P[i1]'(by omega), hP_ne_a i1 (by omega)⟩ : Va) = Classical.choose hL :=
      Subtype.ext (by simp only [hi1_eq]; exact hPk)
    rw [hsub]
    exact ⟨hc_spec.1, hc_spec.2.1, hi1_eq ▸ hkiv⟩
  have hPi2_cut : i2 ≠ P.length - 1 →
      (⟨P[i2]'hi2_lt, hP_ne_a i2 hi2_lt⟩ : Va) ∈ B ∧
      H.IsCutVertex ⟨P[i2]'hi2_lt, hP_ne_a i2 hi2_lt⟩ ∧ iv < i2 := by
    intro hnel
    have hR : PR := by by_contra hnot; simp [i2, hnot] at hnel
    have hi2_eq : i2 = Classical.choose (Classical.choose_spec hR).2.2 := by simp [i2, hR]
    have hc_spec := Classical.choose_spec hR
    obtain ⟨hk, hkiv, -, hPk⟩ := Classical.choose_spec hc_spec.2.2
    have hsub : (⟨P[i2]'hi2_lt, hP_ne_a i2 hi2_lt⟩ : Va) = Classical.choose hR :=
      Subtype.ext (by simp only [hi2_eq]; exact hPk)
    rw [hsub]
    exact ⟨hc_spec.1, hc_spec.2.1, hi2_eq ▸ hkiv⟩
  let L : Set V := {z : V | z ≠ a ∧ z ∉ D ∧ i1 ≠ 0 ∧
    ∃ p : G.Walk z (P[0]'(by omega)), a ∉ p.support ∧ P[i1]'(by omega) ∉ p.support}
  let R : Set V := {z : V | z ≠ a ∧ z ∉ D ∧ i2 ≠ P.length - 1 ∧
    ∃ p : G.Walk z (P[P.length - 1]'(by omega)), a ∉ p.support ∧ P[i2]'hi2_lt ∉ p.support}
  have hcov : ∀ z : V, z ≠ a → z ∈ L ∨ z ∈ D ∨ z ∈ R := by
    intro z hza
    by_cases hzD : z ∈ D
    · exact Or.inr (Or.inl hzD)
    · have hzB : (⟨z, hza⟩ : Va) ∉ B := fun hm ↦ hzD ⟨hza, hm⟩
      obtain ⟨c, hcB, hcut, p_zc, hp_a, hp_out, hsep_v⟩ := hattach ⟨z, hza⟩ hzB
      obtain ⟨k, hk0, hk1, hPk, hside⟩ := hcut_side c hcB hcut
      obtain ⟨k', hk0', hk1', hPk', hreach_c, hsep_c⟩ :=
        deleteOuter_cutVertex_dichotomy h hC hcut
      have hkk' : k' = k := hidx_eq (by omega) (by omega) (hPk'.trans hPk.symm)
      subst k'
      rcases hside with ⟨hk_lt, hB_R⟩ | ⟨hk_gt, hB_L⟩
      · left
        have hL_ex : PL := ⟨c, hcB, hcut, k, by omega, hk0, hk_lt, hPk⟩
        have hi1_ne0 : i1 ≠ 0 := by
          have hi1_eq : i1 = Classical.choose (Classical.choose_spec hL_ex).2.2 := by
            simp [i1, hL_ex]
          obtain ⟨-, hk0', -, -⟩ := Classical.choose_spec (Classical.choose_spec hL_ex).2.2
          omega
        obtain ⟨hc1B, hcut1, hi1v⟩ := hPi1_cut hi1_ne0
        have hc_eq : c = ⟨P[i1]'(by omega), hP_ne_a i1 (by omega)⟩ :=
          huniq_left c _ hcB hc1B hcut hcut1 k i1 (by omega) (by omega) hPk rfl hk_lt hi1v
        have hzc : z ≠ c.val := fun hEq ↦
          hzB ((Subtype.ext hEq : (⟨z, hza⟩ : Va) = c) ▸ hcB)
        refine ⟨hza, hzD, hi1_ne0, ?_⟩
        rw [show P[i1]'(by omega) = c.val from (congrArg Subtype.val hc_eq).symm]
        rcases hreach_c z hza hzc with hreachL | ⟨pR, hpRa, hpRc⟩
        · exact hreachL
        · exfalso
          have hv_ne_c : v' ≠ c := fun hEq ↦ hv'_ncut (hEq.symm ▸ hcut)
          obtain ⟨pvR, hpvRa, hpvRc⟩ := hB_R v' hvB hv_ne_c
          rcases hsep_v (pR.append pvR.reverse) with ha | hc
          · rcases (Walk.mem_support_append_iff _ _).mp ha with h1 | h2
            · exact hpRa h1
            · rw [Walk.support_reverse, List.mem_reverse] at h2; exact hpvRa h2
          · rcases (Walk.mem_support_append_iff _ _).mp hc with h1 | h2
            · exact hpRc h1
            · rw [Walk.support_reverse, List.mem_reverse] at h2; exact hpvRc h2
      · right; right
        have hR_ex : PR := ⟨c, hcB, hcut, k, by omega, hk_gt, hk1, hPk⟩
        have hi2_nel : i2 ≠ P.length - 1 := by
          have hi2_eq : i2 = Classical.choose (Classical.choose_spec hR_ex).2.2 := by
            simp [i2, hR_ex]
          obtain ⟨-, -, hk1', -⟩ := Classical.choose_spec (Classical.choose_spec hR_ex).2.2
          omega
        obtain ⟨hc2B, hcut2, hi2v⟩ := hPi2_cut hi2_nel
        have hc_eq : c = ⟨P[i2]'hi2_lt, hP_ne_a i2 hi2_lt⟩ :=
          huniq_right c _ hcB hc2B hcut hcut2 k i2 (by omega) hi2_lt hPk rfl hk_gt hi2v
        have hzc : z ≠ c.val := fun hEq ↦
          hzB ((Subtype.ext hEq : (⟨z, hza⟩ : Va) = c) ▸ hcB)
        refine ⟨hza, hzD, hi2_nel, ?_⟩
        rw [show P[i2]'hi2_lt = c.val from (congrArg Subtype.val hc_eq).symm]
        rcases hreach_c z hza hzc with ⟨pL, hpLa, hpLc⟩ | hreachR
        · exfalso
          have hv_ne_c : v' ≠ c := fun hEq ↦ hv'_ncut (hEq.symm ▸ hcut)
          obtain ⟨pvL, hpvLa, hpvLc⟩ := hB_L v' hvB hv_ne_c
          rcases hsep_v (pL.append pvL.reverse) with ha | hc
          · rcases (Walk.mem_support_append_iff _ _).mp ha with h1 | h2
            · exact hpLa h1
            · rw [Walk.support_reverse, List.mem_reverse] at h2; exact hpvLa h2
          · rcases (Walk.mem_support_append_iff _ _).mp hc with h1 | h2
            · exact hpLc h1
            · rw [Walk.support_reverse, List.mem_reverse] at h2; exact hpvLc h2
        · exact hreachR
  have hL_not_c1 : ∀ z ∈ L, z ≠ P[i1]'(by omega) := fun z hz hEq ↦
    hz.2.2.2.choose_spec.2 (hEq ▸ hz.2.2.2.choose.start_mem_support)
  have hR_not_c2 : ∀ z ∈ R, z ≠ P[i2]'hi2_lt := fun z hz hEq ↦
    hz.2.2.2.choose_spec.2 (hEq ▸ hz.2.2.2.choose.start_mem_support)
  have hL_sub_D : ∀ z ∈ L, ∀ y, y ≠ a → G.Adj z y →
      y ∈ L ∨ y = P[i1]'(by omega) := by
    intro z hzL y hya hzy
    by_cases hyc : y = P[i1]'(by omega)
    · exact Or.inr hyc
    · left
      have hzL' := hzL
      obtain ⟨hza, -, hi1_ne0, p, hpa, hpc⟩ := hzL
      obtain ⟨hc1B, hcut1, hi1v⟩ := hPi1_cut hi1_ne0
      have hy_notD : y ∉ D := by
        intro hyD
        obtain ⟨k, hk0, hk1, hPk, hside⟩ := hcut_side _ hc1B hcut1
        have hki1 : k = i1 := hidx_eq (by omega) (by omega) hPk
        subst k
        have hsideL := hside.resolve_right (fun hr ↦ by omega)
        obtain ⟨pR, hpRa, hpRc⟩ := hsideL.2 ⟨y, hya⟩ (hB_eq ▸ hyD)
          (fun hEq ↦ hyc (congrArg Subtype.val hEq))
        obtain ⟨k', hk0', hk1', hPk', -, hsep⟩ := deleteOuter_cutVertex_dichotomy h hC hcut1
        have hk' : k' = i1 := hidx_eq (by omega) (by omega) hPk'
        subst k'
        rcases hsep (p.reverse.append (Walk.cons hzy pR)) with ha | hc
        · rcases (Walk.mem_support_append_iff _ _).mp ha with h1 | h2
          · rw [Walk.support_reverse, List.mem_reverse] at h1; exact hpa h1
          · simp only [Walk.support_cons, List.mem_cons] at h2
            rcases h2 with hza' | h3
            · exact hza hza'.symm
            · exact hpRa h3
        · rcases (Walk.mem_support_append_iff _ _).mp hc with h1 | h2
          · rw [Walk.support_reverse, List.mem_reverse] at h1; exact hpc h1
          · simp only [Walk.support_cons, List.mem_cons] at h2
            rcases h2 with hzc | h3
            · exact hL_not_c1 z hzL' hzc.symm
            · exact hpRc h3
      exact ⟨hya, hy_notD, hi1_ne0, Walk.cons hzy.symm p,
        by simp [hya.symm, hpa], by simp [Ne.symm hyc, hpc]⟩
  have hR_sub_D : ∀ z ∈ R, ∀ y, y ≠ a → G.Adj z y → y ∈ R ∨ y = P[i2]'hi2_lt := by
    intro z hzR y hya hzy
    by_cases hyc : y = P[i2]'hi2_lt
    · exact Or.inr hyc
    · left
      obtain ⟨-, -, hi2_nel, p, hpa, hpc⟩ := hzR
      obtain ⟨hc2B, hcut2, hi2v⟩ := hPi2_cut hi2_nel
      have hy_notD : y ∉ D := by
        intro hyD
        obtain ⟨k, hk0, hk1, hPk, hside⟩ := hcut_side _ hc2B hcut2
        have hki2 : k = i2 := hidx_eq (by omega) hi2_lt hPk
        subst k
        have hsideR := hside.resolve_left (fun hl ↦ by omega)
        obtain ⟨pL, hpLa, hpLc⟩ := hsideR.2 ⟨y, hya⟩ (hB_eq ▸ hyD)
          (fun hEq ↦ hyc (congrArg Subtype.val hEq))
        obtain ⟨k', hk0', hk1', hPk', -, hsep⟩ := deleteOuter_cutVertex_dichotomy h hC hcut2
        have hk' : k' = i2 := hidx_eq (by omega) hi2_lt hPk'
        subst k'
        rcases hsep (pL.reverse.append (Walk.cons hzy.symm p)) with ha | hc
        · rcases (Walk.mem_support_append_iff _ _).mp ha with h1 | h2
          · rw [Walk.support_reverse, List.mem_reverse] at h1; exact hpLa h1
          · simp only [Walk.support_cons, List.mem_cons] at h2
            rcases h2 with hya' | h3
            · exact hya hya'.symm
            · exact hpa h3
        · rcases (Walk.mem_support_append_iff _ _).mp hc with h1 | h2
          · rw [Walk.support_reverse, List.mem_reverse] at h1; exact hpLc h1
          · simp only [Walk.support_cons, List.mem_cons] at h2
            rcases h2 with hyc' | h3
            · exact hyc hyc'.symm
            · exact hpc h3
      exact ⟨hya, hy_notD, hi2_nel, Walk.cons hzy.symm p,
        by simp [hya.symm, hpa], by simp [Ne.symm hyc, hpc]⟩
  have hwalk_L : ∀ {u w : V} (p : G.Walk u w), u ∈ L →
      a ∉ p.support → P[i1]'(by omega) ∉ p.support → ∀ z ∈ p.support, z ∈ L := by
    intro u w p huL hpa hpc
    induction p with
    | nil => intro z hz; simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ huL
    | @cons x y c hxy p' ih =>
      have hy_a : y ≠ a := fun hEq ↦ hpa (List.mem_cons_of_mem x (hEq ▸ p'.start_mem_support))
      have hy_c : y ≠ P[i1]'(by omega) := fun hEq ↦
        hpc (List.mem_cons_of_mem x (hEq ▸ p'.start_mem_support))
      have hyL : y ∈ L := (hL_sub_D x huL y hy_a hxy).resolve_right hy_c
      intro z hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact huL
      · exact ih hyL (fun hm ↦ hpa (List.mem_cons_of_mem x hm))
          (fun hm ↦ hpc (List.mem_cons_of_mem x hm)) z hz'
  have hwalk_R : ∀ {u w : V} (p : G.Walk u w), u ∈ R →
      a ∉ p.support → P[i2]'hi2_lt ∉ p.support → ∀ z ∈ p.support, z ∈ R := by
    intro u w p huR hpa hpc
    induction p with
    | nil => intro z hz; simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ huR
    | @cons x y c hxy p' ih =>
      have hy_a : y ≠ a := fun hEq ↦ hpa (List.mem_cons_of_mem x (hEq ▸ p'.start_mem_support))
      have hy_c : y ≠ P[i2]'hi2_lt := fun hEq ↦
        hpc (List.mem_cons_of_mem x (hEq ▸ p'.start_mem_support))
      have hyR : y ∈ R := (hR_sub_D x huR y hy_a hxy).resolve_right hy_c
      intro z hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact huR
      · exact ih hyR (fun hm ↦ hpa (List.mem_cons_of_mem x hm))
          (fun hm ↦ hpc (List.mem_cons_of_mem x hm)) z hz'
  have hLR_disj : Disjoint L R := Set.disjoint_left.mpr fun z hzL hzR ↦ by
    have hzR' := hzR
    obtain ⟨-, -, hi1_ne0, pL, hpLa, hpLc1⟩ := hzL
    obtain ⟨-, -, hi2_nel, pR, hpRa, hpRc2⟩ := hzR
    obtain ⟨hc1B, hcut1, hi1v⟩ := hPi1_cut hi1_ne0
    obtain ⟨k', hk0', hk1', hPk', -, hsep⟩ := deleteOuter_cutVertex_dichotomy h hC hcut1
    have hk' : k' = i1 := hidx_eq (by omega) (by omega) hPk'
    subst k'
    have hc1_not_pR : P[i1]'(by omega) ∉ pR.support := fun hm ↦
      (hwalk_R pR hzR' hpRa hpRc2 _ hm).2.1 ⟨hP_ne_a i1 (by omega), hc1B⟩
    rcases hsep (pL.reverse.append pR) with ha | hc
    · rcases (Walk.mem_support_append_iff _ _).mp ha with h1 | h2
      · rw [Walk.support_reverse, List.mem_reverse] at h1; exact hpLa h1
      · exact hpRa h2
    · rcases (Walk.mem_support_append_iff _ _).mp hc with h1 | h2
      · rw [Walk.support_reverse, List.mem_reverse] at h1; exact hpLc1 h1
      · exact hc1_not_pR h2
  have hP_in_L : ∀ i (hi : i < P.length), i < i1 → P[i]'hi ∈ L := by
    intro i hi hlt
    have hi1_ne0 : i1 ≠ 0 := by omega
    obtain ⟨hc1B, hcut1, hi1v⟩ := hPi1_cut hi1_ne0
    obtain ⟨p, hp⟩ := exists_walk_subslice hP_ch hi (by omega : 0 < P.length)
    have hpa : a ∉ p.support := fun hm ↦ by
      obtain ⟨m, -, -, hm', hma⟩ := hp a hm; exact hP_ne_a m hm' hma
    have hpc1 : P[i1]'(by omega) ∉ p.support := fun hm ↦ by
      obtain ⟨m, -, hm2, hm', hmc⟩ := hp _ hm
      have hmi : m = i1 := hidx_eq hm' (by omega) hmc
      omega
    have hnotD : P[i]'hi ∉ D := by
      intro hD
      obtain ⟨k, hk0, hk1, hPk, hside⟩ := hcut_side _ hc1B hcut1
      have hki1 : k = i1 := hidx_eq (by omega) (by omega) hPk
      subst k
      have hsideL := hside.resolve_right (fun hr ↦ by omega)
      have hne : (⟨P[i]'hi, hP_ne_a i hi⟩ : Va) ≠
          ⟨P[i1]'(by omega), hP_ne_a i1 (by omega)⟩ :=
        fun hEq ↦ by have := hidx_eq hi (by omega) (congrArg Subtype.val hEq); omega
      obtain ⟨pR, hpRa, hpRc⟩ := hsideL.2 _ (hB_eq ▸ hD) hne
      obtain ⟨k', hk0', hk1', hPk', -, hsep⟩ := deleteOuter_cutVertex_dichotomy h hC hcut1
      have hk' : k' = i1 := hidx_eq (by omega) (by omega) hPk'
      subst k'
      rcases hsep (p.reverse.append pR) with ha | hc
      · rcases (Walk.mem_support_append_iff _ _).mp ha with h1 | h2
        · rw [Walk.support_reverse, List.mem_reverse] at h1; exact hpa h1
        · exact hpRa h2
      · rcases (Walk.mem_support_append_iff _ _).mp hc with h1 | h2
        · rw [Walk.support_reverse, List.mem_reverse] at h1; exact hpc1 h1
        · exact hpRc h2
    exact ⟨hP_ne_a i hi, hnotD, hi1_ne0, p, hpa, hpc1⟩
  have hP_in_R : ∀ i (hi : i < P.length), i2 < i → P[i]'hi ∈ R := by
    intro i hi hgt
    have hi2_nel : i2 ≠ P.length - 1 := by omega
    obtain ⟨hc2B, hcut2, hi2v⟩ := hPi2_cut hi2_nel
    obtain ⟨p, hp⟩ := exists_walk_subslice hP_ch hi (by omega : P.length - 1 < P.length)
    have hpa : a ∉ p.support := fun hm ↦ by
      obtain ⟨m, -, -, hm', hma⟩ := hp a hm; exact hP_ne_a m hm' hma
    have hpc2 : P[i2]'hi2_lt ∉ p.support := fun hm ↦ by
      obtain ⟨m, hm1, -, hm', hmc⟩ := hp _ hm
      have hmi : m = i2 := hidx_eq hm' hi2_lt hmc
      omega
    have hnotD : P[i]'hi ∉ D := by
      intro hD
      obtain ⟨k, hk0, hk1, hPk, hside⟩ := hcut_side _ hc2B hcut2
      have hki2 : k = i2 := hidx_eq (by omega) hi2_lt hPk
      subst k
      have hsideR := hside.resolve_left (fun hl ↦ by omega)
      have hne : (⟨P[i]'hi, hP_ne_a i hi⟩ : Va) ≠ ⟨P[i2]'hi2_lt, hP_ne_a i2 hi2_lt⟩ :=
        fun hEq ↦ by have := hidx_eq hi hi2_lt (congrArg Subtype.val hEq); omega
      obtain ⟨pL, hpLa, hpLc⟩ := hsideR.2 _ (hB_eq ▸ hD) hne
      obtain ⟨k', hk0', hk1', hPk', -, hsep⟩ := deleteOuter_cutVertex_dichotomy h hC hcut2
      have hk' : k' = i2 := hidx_eq (by omega) hi2_lt hPk'
      subst k'
      rcases hsep (pL.reverse.append p) with ha | hc
      · rcases (Walk.mem_support_append_iff _ _).mp ha with h1 | h2
        · rw [Walk.support_reverse, List.mem_reverse] at h1; exact hpLa h1
        · exact hpa h2
      · rcases (Walk.mem_support_append_iff _ _).mp hc with h1 | h2
        · rw [Walk.support_reverse, List.mem_reverse] at h1; exact hpLc h1
        · exact hpc2 h2
    exact ⟨hP_ne_a i hi, hnotD, hi2_nel, p, hpa, hpc2⟩
  have hP_in_D : ∀ i (hi : i < P.length), i1 ≤ i → i ≤ i2 → P[i]'hi ∈ D := by
    intro i hi h1 h2
    rcases hcov (P[i]'hi) (hP_ne_a i hi) with hL | hD | hR
    · exfalso
      have hL' := hL
      obtain ⟨-, -, hi1_ne0, p, hpa, hpc1⟩ := hL
      obtain ⟨hc1B, hcut1, hi1v⟩ := hPi1_cut hi1_ne0
      have hi_gt : i1 < i := by
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · exact (hL_not_c1 _ hL' rfl).elim
        · exact hlt
      obtain ⟨pR, hpR⟩ := exists_walk_subslice hP_ch hi (by omega : P.length - 1 < P.length)
      obtain ⟨k', hk0', hk1', hPk', -, hsep⟩ := deleteOuter_cutVertex_dichotomy h hC hcut1
      have hk' : k' = i1 := hidx_eq (by omega) (by omega) hPk'
      subst k'
      rcases hsep (p.reverse.append pR) with ha | hc
      · rcases (Walk.mem_support_append_iff _ _).mp ha with h1' | h2'
        · rw [Walk.support_reverse, List.mem_reverse] at h1'; exact hpa h1'
        · obtain ⟨m, -, -, hm', hma⟩ := hpR a h2'; exact hP_ne_a m hm' hma
      · rcases (Walk.mem_support_append_iff _ _).mp hc with h1' | h2'
        · rw [Walk.support_reverse, List.mem_reverse] at h1'; exact hpc1 h1'
        · obtain ⟨m, hm1, -, hm', hmc⟩ := hpR _ h2'
          have hmi : m = i1 := hidx_eq hm' (by omega) hmc
          omega
    · exact hD
    · exfalso
      have hR' := hR
      obtain ⟨-, -, hi2_nel, p, hpa, hpc2⟩ := hR
      obtain ⟨hc2B, hcut2, hi2v⟩ := hPi2_cut hi2_nel
      have hi_lt : i < i2 := by
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact (hR_not_c2 _ hR' rfl).elim
        · exact hlt
      obtain ⟨pL, hpL⟩ := exists_walk_subslice hP_ch (by omega : 0 < P.length) hi
      obtain ⟨k', hk0', hk1', hPk', -, hsep⟩ := deleteOuter_cutVertex_dichotomy h hC hcut2
      have hk' : k' = i2 := hidx_eq (by omega) hi2_lt hPk'
      subst k'
      rcases hsep (pL.append p) with ha | hc
      · rcases (Walk.mem_support_append_iff _ _).mp ha with h1' | h2'
        · obtain ⟨m, -, -, hm', hma⟩ := hpL a h1'; exact hP_ne_a m hm' hma
        · exact hpa h2'
      · rcases (Walk.mem_support_append_iff _ _).mp hc with h1' | h2'
        · obtain ⟨m, -, hm2, hm', hmc⟩ := hpL _ h1'
          have hmi : m = i2 := hidx_eq hm' hi2_lt hmc
          omega
        · exact hpc2 h2'
  refine ⟨D, L, R, i1, i2, hi1_le, hi2_ge, hi2_lt,
    hD_ne_a, fun z hz ↦ hz.1, fun z hz ↦ hz.1,
    Set.disjoint_left.mpr fun z hzL hzD ↦ hzL.2.1 hzD,
    Set.disjoint_right.mpr fun z hzR hzD ↦ hzR.2.1 hzD,
    hLR_disj, hcov,
    ⟨hP_ne_a iv hiv, hvB⟩,
    hP_in_D i1 (by omega) le_rfl (by omega),
    hP_in_D i2 hi2_lt (by omega) le_rfl,
    hB_eq.symm ▸ hB,
    hP_in_L, hP_in_D, hP_in_R,
    fun h0 ↦ Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ hz.2.2.1 h0,
    fun hl ↦ Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ hz.2.2.1 hl,
    fun x hxL y hya hyL hxy ↦ (hL_sub_D x hxL y hya hxy).resolve_left hyL,
    fun x hxR y hya hyR hxy ↦ (hR_sub_D x hxR y hya hxy).resolve_left hyR,
    fun x hxL ↦ ⟨hxL.2.2.2.choose, hwalk_L hxL.2.2.2.choose hxL hxL.2.2.2.choose_spec.1
      hxL.2.2.2.choose_spec.2⟩,
    fun x hxR ↦ ⟨hxR.2.2.2.choose, hwalk_R hxR.2.2.2.choose hxR hxR.2.2.2.choose_spec.1
      hxR.2.2.2.choose_spec.2⟩,
    ?_⟩
  intro x hxD y hyD p hpa hint
  by_cases hxy : x = y
  · exact Or.inl hxy
  · let pb := p.bypass
    have hpb_path : pb.IsPath := p.bypass_isPath
    have hpb_sub : ∀ z ∈ pb.support, z ∈ p.support := fun z hz ↦
      p.support_bypass_subset_support hz
    have hpba : a ∉ pb.support := fun hm ↦ hpa (hpb_sub a hm)
    cases hpb_eq : pb with
    | nil => exact Or.inl rfl
    | @cons _ w _ hxw q =>
      cases hq_eq : q with
      | nil => exact Or.inr hxw
      | @cons _ w2 _ hww2 q' =>
        exfalso
        have hnodup := hpb_path.support_nodup
        rw [hpb_eq, hq_eq] at hnodup
        simp only [Walk.support_cons, List.nodup_cons] at hnodup
        have hwx : w ≠ x := hxw.ne'
        have hwy : w ≠ y := fun hEq ↦ hnodup.2.1 (hEq ▸ Walk.end_mem_support q')
        have hw_mem : w ∈ pb.support := by rw [hpb_eq]; simp
        have hw_notD : w ∉ D := hint w (hpb_sub w hw_mem) hwx hwy
        have hwa : w ≠ a := fun hEq ↦ hpba (hEq ▸ hw_mem)
        have hxa : x ≠ a := hD_ne_a x hxD
        have hya : y ≠ a := hD_ne_a y hyD
        have hq_not_x : x ∉ (Walk.cons hww2 q').support := by
          simpa only [Walk.support_cons] using hnodup.1
        have hq_a : a ∉ (Walk.cons hww2 q').support := fun hm ↦
          hpba (by rw [hpb_eq, hq_eq]; exact List.mem_cons_of_mem x hm)
        have hq_int : ∀ z ∈ (Walk.cons hww2 q').support, z ≠ y → z ∉ D := fun z hz hzy ↦
          hint z (hpb_sub z (by rw [hpb_eq, hq_eq]; exact List.mem_cons_of_mem x hz))
            (fun hzx ↦ hq_not_x (hzx ▸ hz)) hzy
        rcases hcov w hwa with hwL | hwD | hwR
        · have hx_eq : x = P[i1]'(by omega) :=
            (hL_sub_D w hwL x hxa hxw.symm).resolve_left (fun hxL ↦ hxL.2.1 hxD)
          have hstay : ∀ {u w0 : V} (r : G.Walk u w0), u ∈ L → w0 ∈ D → w0 ≠ a →
              a ∉ r.support → (∀ z ∈ r.support, z ≠ w0 → z ∉ D) →
              w0 = P[i1]'(by omega) := by
            intro u w0 r huL hw0D hw0a hra hrint
            induction r with
            | nil => exact (huL.2.1 hw0D).elim
            | @cons u1 u2 w1 hu12 r' ih' =>
              have hu2a : u2 ≠ a := fun hEq ↦
                hra (List.mem_cons_of_mem u1 (hEq ▸ r'.start_mem_support))
              by_cases hu2w1 : u2 = w1
              · subst hu2w1
                exact (hL_sub_D u1 huL u2 hw0a hu12).resolve_left (fun hm ↦ hm.2.1 hw0D)
              · have hu2_notD : u2 ∉ D :=
                  hrint u2 (List.mem_cons_of_mem u1 r'.start_mem_support) hu2w1
                have hu2L : u2 ∈ L := (hL_sub_D u1 huL u2 hu2a hu12).resolve_right (fun hEq ↦
                  hu2_notD (hEq ▸ hP_in_D i1 (by omega) le_rfl (by omega)))
                exact ih' hu2L hw0D hw0a (fun hm ↦ hra (List.mem_cons_of_mem u1 hm))
                  (fun z hz hzw1 ↦ hrint z (List.mem_cons_of_mem u1 hz) hzw1)
          exact hxy (hx_eq.trans (hstay (Walk.cons hww2 q') hwL hyD hya hq_a hq_int).symm)
        · exact hw_notD hwD
        · have hx_eq : x = P[i2]'hi2_lt :=
            (hR_sub_D w hwR x hxa hxw.symm).resolve_left (fun hxR ↦ hxR.2.1 hxD)
          have hstay : ∀ {u w0 : V} (r : G.Walk u w0), u ∈ R → w0 ∈ D → w0 ≠ a →
              a ∉ r.support → (∀ z ∈ r.support, z ≠ w0 → z ∉ D) →
              w0 = P[i2]'hi2_lt := by
            intro u w0 r huR hw0D hw0a hra hrint
            induction r with
            | nil => exact (huR.2.1 hw0D).elim
            | @cons u1 u2 w1 hu12 r' ih' =>
              have hu2a : u2 ≠ a := fun hEq ↦
                hra (List.mem_cons_of_mem u1 (hEq ▸ r'.start_mem_support))
              by_cases hu2w1 : u2 = w1
              · subst hu2w1
                exact (hR_sub_D u1 huR u2 hw0a hu12).resolve_left (fun hm ↦ hm.2.1 hw0D)
              · have hu2_notD : u2 ∉ D :=
                  hrint u2 (List.mem_cons_of_mem u1 r'.start_mem_support) hu2w1
                have hu2R : u2 ∈ R := (hR_sub_D u1 huR u2 hu2a hu12).resolve_right (fun hEq ↦
                  hu2_notD (hEq ▸ hP_in_D i2 hi2_lt (by omega) le_rfl))
                exact ih' hu2R hw0D hw0a (fun hm ↦ hra (List.mem_cons_of_mem u1 hm))
                  (fun z hz hzw1 ↦ hrint z (List.mem_cons_of_mem u1 hz) hzw1)
          exact hxy (hx_eq.trans (hstay (Walk.cons hww2 q') hwR hyD hya hq_a hq_int).symm)

end DeleteOuter

end ChenYuPlanar
