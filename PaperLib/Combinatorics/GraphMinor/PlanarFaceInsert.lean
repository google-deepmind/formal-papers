module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarSplice
public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap

import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSurgery
import PaperLib.Combinatorics.StructuralDecomposition.WagnerPlanarMap

/-!
# Facial Cycle Lists, Link-Face Extraction, and Apex Insertion on Combinatorial Planar Maps

This module provides cyclic-interval combinatorics (`InCyclicArc`, `cyclic_split_or_obstruction`),
ordered facial vertex lists (`faceWalkList`) for `SimpleGraph.PlanarMap`, link-face extraction upon
vertex deletion in `3`-vertex-connected planar maps (`exists_link_faceWalk`), and apex-star
insertion along an arc of a simple face cycle (`exists_planarMap_insertVertex_in_simpleFace`).

## Main declarations

* `PaperLib.Combinatorics.GraphMinor.InCyclicArc`,
  `PaperLib.Combinatorics.GraphMinor.inCyclicArc_iff`,
  `PaperLib.Combinatorics.GraphMinor.cyclic_split_or_obstruction`.
* `PaperLib.Combinatorics.GraphMinor.faceWalkList`,
  `PaperLib.Combinatorics.GraphMinor.length_faceWalkList`,
  `PaperLib.Combinatorics.GraphMinor.getElem_faceWalkList`,
  `PaperLib.Combinatorics.GraphMinor.faceWalkList_ofIso`,
  `PaperLib.Combinatorics.GraphMinor.length_faceWalkList_pow`,
  `PaperLib.Combinatorics.GraphMinor.getElem_faceWalkList_pow`,
  `PaperLib.Combinatorics.GraphMinor.faceWalk_adj_mod`.
* `PaperLib.Combinatorics.GraphMinor.planarMap_isWagnerPlanar`,
  `PaperLib.Combinatorics.GraphMinor.planarMap_isTopologicallyPlanar`,
  `PaperLib.Combinatorics.GraphMinor.exists_planarMap_of_threeConnected_planar`,
  `PaperLib.Combinatorics.GraphMinor.exists_link_faceWalk`,
  `PaperLib.Combinatorics.GraphMinor.exists_planarMap_insertVertex_in_simpleFace`.

## References

* Linsong Wei, Yuqi Xu, Weihua Yang, Yunxia Zhang, *A characterization of 4-connected graphs
  with no $K_{3,3}+v$-minor*, arXiv:2310.12283 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics.GraphMinor

open Equiv Equiv.Perm _root_.SimpleGraph

/-! ### 1. Closed Cyclic Arcs and Cyclic-Order Trichotomy -/

section CyclicArcTrichotomy

/-- Closed cyclic interval from `p` to `q` in `Fin n` (inclusive of both endpoints `p` and `q`). -/
@[expose] def InCyclicArc (n : ℕ) (p q i : Fin n) : Prop :=
  (i.val + n - p.val) % n ≤ (q.val + n - p.val) % n

theorem inCyclicArc_iff (n : ℕ) (p q i : Fin n) :
    InCyclicArc n p q i ↔ (i.val + n - p.val) % n ≤ (q.val + n - p.val) % n := Iff.rfl

private lemma exists_three_sorted_fin {n : ℕ} {S : Finset (Fin n)} (hcard : 3 ≤ S.card) :
    ∃ i₁ i₂ i₃ : Fin n, i₁ < i₂ ∧ i₂ < i₃ ∧ i₁ ∈ S ∧ i₂ ∈ S ∧ i₃ ∈ S := by
  have hne0 : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' hne0
  have ha : a ∈ S := Finset.min'_mem S hne0
  let S₁ := S.erase a
  have hne1 : S₁.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega)
  let b := S₁.min' hne1
  have hb1 : b ∈ S₁ := Finset.min'_mem S₁ hne1
  have hb : b ∈ S := Finset.mem_of_mem_erase hb1
  have hab : a < b := lt_of_le_of_ne (Finset.min'_le S b hb) (Finset.ne_of_mem_erase hb1).symm
  let S₂ := S₁.erase b
  have hne2 : S₂.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hb1, Finset.card_erase_of_mem ha]; omega)
  let c := S₂.min' hne2
  have hc2 : c ∈ S₂ := Finset.min'_mem S₂ hne2
  have hc1 : c ∈ S₁ := Finset.mem_of_mem_erase hc2
  have hc : c ∈ S := Finset.mem_of_mem_erase hc1
  have hbc : b < c := lt_of_le_of_ne (Finset.min'_le S₁ c hc1) (Finset.ne_of_mem_erase hc2).symm
  exact ⟨a, b, c, hab, hbc, ha, hb, hc⟩

/-- **Cyclic-Order Trichotomy**: given `A, B : Finset (Fin n)` with `2 ≤ A.card` and `2 ≤ B.card`,
either `A ∩ B` contains `3` elements, or `A` and `B` alternate along `Fin n`, or `A` and `B` lie in
complementary closed cyclic arcs `[p, q]` and `[q, p]` with `p ≠ q`. -/
theorem cyclic_split_or_obstruction {n : ℕ} (A B : Finset (Fin n))
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) :
    (∃ i₁ i₂ i₃ : Fin n, i₁ < i₂ ∧ i₂ < i₃ ∧
      i₁ ∈ A ∩ B ∧ i₂ ∈ A ∩ B ∧ i₃ ∈ A ∩ B) ∨
    (∃ i₁ i₂ i₃ i₄ : Fin n, i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ < i₄ ∧
      ((i₁ ∈ A ∧ i₂ ∈ B ∧ i₃ ∈ A ∧ i₄ ∈ B) ∨ (i₁ ∈ B ∧ i₂ ∈ A ∧ i₃ ∈ B ∧ i₄ ∈ A))) ∨
    (∃ p q : Fin n, p ≠ q ∧
      (∀ i ∈ A, InCyclicArc n p q i) ∧ (∀ j ∈ B, InCyclicArc n q p j)) := by
  have hn2 : 2 ≤ n := by
    have hle := A.card_le_univ
    rw [Fintype.card_fin] at hle
    omega
  by_cases hn3 : 3 ≤ n
  · rcases SimpleGraph.cyclic_separate_or_obstruction hn3 hA hB with
      hcommon | ⟨i₁, j₁, i₂, j₂, h1, h2, h3, hor⟩ | ⟨p, s, hs0, hsn, _, _, hA_le, hB_out⟩
    · obtain ⟨i₁, i₂, i₃, h12, h23, hi₁, hi₂, hi₃⟩ := exists_three_sorted_fin hcommon
      exact Or.inl ⟨i₁, i₂, i₃, h12, h23, hi₁, hi₂, hi₃⟩
    · refine Or.inr (Or.inl ⟨i₁, j₁, i₂, j₂, h1, h2, h3, ?_⟩)
      rcases hor with ⟨ha1, ha2, hb1, hb2⟩ | ⟨hb1, hb2, ha1, ha2⟩
      · exact Or.inl ⟨ha1, hb1, ha2, hb2⟩
      · exact Or.inr ⟨hb1, ha1, hb2, ha2⟩
    · right; right
      let q : Fin n := ⟨(p.val + s) % n, Nat.mod_lt _ (by omega)⟩
      have hpq_dist : SimpleGraph.cycDist p q = s := SimpleGraph.cycDist_shift p hsn
      have hpq : p ≠ q := fun heq ↦ by
        rw [← heq, SimpleGraph.cycDist_self] at hpq_dist; omega
      have hqp_dist : SimpleGraph.cycDist q p = n - s := by
        have hmod : (q.val + (n - s)) % n = p.val := by
          dsimp only [q]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show p.val + s + (n - s) =
                p.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
        have hs' := SimpleGraph.cycDist_shift q (k := n - s) (by omega)
        convert hs' using 2
        exact Fin.ext hmod.symm
      refine ⟨p, q, hpq, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · change SimpleGraph.cycDist p i ≤ SimpleGraph.cycDist p q
        rw [hpq_dist]
        exact hA_le i hi
      · change SimpleGraph.cycDist q j ≤ SimpleGraph.cycDist q p
        rw [hqp_dist]
        rcases hB_out j hj with h0 | hge
        · rw [(SimpleGraph.cycDist_eq_zero_iff p j).mp h0, hqp_dist]
        · have hlt := SimpleGraph.cycDist_lt p j
          have hmod : (q.val + (SimpleGraph.cycDist p j - s)) % n = j.val := by
            dsimp only [q]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show p.val + s + (SimpleGraph.cycDist p j - s) =
                  p.val + SimpleGraph.cycDist p j by omega,
              SimpleGraph.shift_cycDist_val]
          have hs' := SimpleGraph.cycDist_shift q (k := SimpleGraph.cycDist p j - s) (by omega)
          have hqj : SimpleGraph.cycDist q j = SimpleGraph.cycDist p j - s := by
            convert hs' using 2
            exact Fin.ext hmod.symm
          omega
  · have hn_eq : n = 2 := by omega
    subst hn_eq
    exact Or.inr (Or.inr ⟨0, 1, by decide,
      fun i _ ↦ by rw [inCyclicArc_iff]; fin_cases i <;> decide,
      fun j _ ↦ by rw [inCyclicArc_iff]; fin_cases j <;> decide⟩)

end CyclicArcTrichotomy

/-! ### 2. Facial Cycle Vertex Lists and Planarity Bridges -/

section FaceWalkList

variable {V W : Type*}

/-- Ordered vertex list around the forward face cycle of `M` starting at `d₀.fst`. -/
noncomputable def faceWalkList {G : SimpleGraph V}
    (M : PlanarMap G) (d₀ : G.Dart) : List V :=
  List.ofFn (fun i : Fin (Function.minimalPeriod M.facePerm d₀) ↦ ((M.facePerm ^ i.val) d₀).fst)

@[simp]
theorem length_faceWalkList {G : SimpleGraph V}
    (M : PlanarMap G) (d₀ : G.Dart) :
    (faceWalkList M d₀).length = Function.minimalPeriod M.facePerm d₀ :=
  List.length_ofFn

@[simp]
theorem getElem_faceWalkList {G : SimpleGraph V}
    (M : PlanarMap G) (d₀ : G.Dart) (k : ℕ) (hk : k < (faceWalkList M d₀).length) :
    (faceWalkList M d₀)[k]'hk = ((M.facePerm ^ k) d₀).fst :=
  List.getElem_ofFn _

/-- Transporting a `PlanarMap` along `e : G ≃g H` maps `faceWalkList` via `List.map e`. -/
theorem faceWalkList_ofIso [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (M : PlanarMap G) (d₀ : G.Dart) :
    faceWalkList (M.ofIso e) (PlanarMap.dartEquivOfIso e d₀) = (faceWalkList M d₀).map e := by
  let _ : Finite G.Dart := M.finite_dart
  let _ : Finite H.Dart := (M.ofIso e).finite_dart
  let d' := PlanarMap.dartEquivOfIso e d₀
  have hpow : ∀ n : ℕ, ((M.ofIso e).facePerm ^ n) d' =
      PlanarMap.dartEquivOfIso e ((M.facePerm ^ n) d₀) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, ih, M.ofIso_facePerm, pow_succ', Perm.mul_apply]
  have hper_eq : Function.minimalPeriod (M.ofIso e).facePerm d' =
      Function.minimalPeriod M.facePerm d₀ := by
    apply le_antisymm
    · refine Nat.le_of_dvd (Function.minimalPeriod_pos_of_mem_periodicPts
        (M.facePerm.injective.mem_periodicPts d₀)) (Function.IsPeriodicPt.minimalPeriod_dvd ?_)
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow, hpow]
      exact congrArg (PlanarMap.dartEquivOfIso e)
        (by simpa only [Perm.coe_pow] using
          Function.iterate_minimalPeriod (f := M.facePerm) (x := d₀))
    · refine Nat.le_of_dvd (Function.minimalPeriod_pos_of_mem_periodicPts
        ((M.ofIso e).facePerm.injective.mem_periodicPts d'))
        (Function.IsPeriodicPt.minimalPeriod_dvd ?_)
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]
      apply (PlanarMap.dartEquivOfIso e).injective
      rw [← hpow]
      simpa only [Perm.coe_pow] using
        Function.iterate_minimalPeriod (f := (M.ofIso e).facePerm) (x := d')
  refine List.ext_getElem (by simp [d', hper_eq]) fun i hi1 hi2 ↦ ?_
  rw [getElem_faceWalkList, List.getElem_map, getElem_faceWalkList, hpow i]
  rfl

/-- Shifting the starting dart along `M.facePerm` preserves the length of `faceWalkList`. -/
theorem length_faceWalkList_pow [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) (d₀ : G.Dart) (p : ℕ) :
    (faceWalkList M ((M.facePerm ^ p) d₀)).length = (faceWalkList M d₀).length := by
  let _ : Finite G.Dart := M.finite_dart
  simp only [length_faceWalkList]
  have hcomm : ∀ n : ℕ, (M.facePerm ^ n) ((M.facePerm ^ p) d₀) =
      (M.facePerm ^ p) ((M.facePerm ^ n) d₀) := fun n ↦ by
    rw [← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply]
  apply le_antisymm
  · refine Nat.le_of_dvd (Function.minimalPeriod_pos_of_mem_periodicPts
      (M.facePerm.injective.mem_periodicPts d₀)) (Function.IsPeriodicPt.minimalPeriod_dvd ?_)
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow, hcomm]
    exact congrArg (M.facePerm ^ p)
      (by simpa only [Perm.coe_pow] using
        Function.iterate_minimalPeriod (f := M.facePerm) (x := d₀))
  · refine Nat.le_of_dvd (Function.minimalPeriod_pos_of_mem_periodicPts
      (M.facePerm.injective.mem_periodicPts _)) (Function.IsPeriodicPt.minimalPeriod_dvd ?_)
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]
    apply (M.facePerm ^ p).injective
    rw [← hcomm]
    simpa only [Perm.coe_pow] using
      Function.iterate_minimalPeriod (f := M.facePerm) (x := (M.facePerm ^ p) d₀)

/-- Indexing into `faceWalkList` from `(M.facePerm ^ p) d₀` shifts indices cyclically by `p`. -/
theorem getElem_faceWalkList_pow [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) (d₀ : G.Dart) (p k : ℕ)
    (hk : k < (faceWalkList M ((M.facePerm ^ p) d₀)).length) :
    have hm0 : 0 < (faceWalkList M d₀).length := by
      rw [← length_faceWalkList_pow M d₀ p]; omega
    (faceWalkList M ((M.facePerm ^ p) d₀))[k]'hk =
      (faceWalkList M d₀)[(p + k) % (faceWalkList M d₀).length]'(Nat.mod_lt _ hm0) := by
  dsimp only
  rw [getElem_faceWalkList, getElem_faceWalkList, length_faceWalkList]
  rw [← Perm.mul_apply, ← pow_add, add_comm k p]
  have hmod := Function.iterate_mod_minimalPeriod_eq (f := M.facePerm) (x := d₀) (n := p + k)
  simpa only [Perm.coe_pow] using congrArg (fun d : G.Dart ↦ d.fst) hmod.symm

/-- Consecutive vertices modulo `(faceWalkList M d₀).length` along a face cycle are adjacent. -/
theorem faceWalk_adj_mod {G : SimpleGraph V}
    (M : PlanarMap G) (d₀ : G.Dart) (_hnd : (faceWalkList M d₀).Nodup)
    (hlen : 3 ≤ (faceWalkList M d₀).length) (k : Fin (faceWalkList M d₀).length) :
    G.Adj ((faceWalkList M d₀)[k.val]'k.isLt)
      ((faceWalkList M d₀)[(k.val +
          1) % (faceWalkList M d₀).length]'(Nat.mod_lt _ (by omega))) := by
  let kv : ℕ := k.val
  rw [getElem_faceWalkList, getElem_faceWalkList]
  change G.Adj ((M.facePerm ^ kv) d₀).fst
    ((M.facePerm ^ ((kv + 1) % (faceWalkList M d₀).length)) d₀).fst
  rw [length_faceWalkList]
  have hmod := Function.iterate_mod_minimalPeriod_eq (f := M.facePerm) (x := d₀) (n := kv + 1)
  have hpow : (M.facePerm ^ ((kv + 1) % Function.minimalPeriod M.facePerm d₀)) d₀ =
      M.facePerm ((M.facePerm ^ kv) d₀) := by
    rw [← Perm.mul_apply, ← pow_succ']
    simpa only [Perm.coe_pow] using hmod
  rw [hpow, M.facePerm_fst]
  exact ((M.facePerm ^ kv) d₀).adj

/-- Every finite connected graph admitting a `PlanarMap` and at least one dart is Wagner-planar. -/
theorem planarMap_isWagnerPlanar [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) (hconn : G.Connected) (hne : Nonempty G.Dart) : G.IsWagnerPlanar :=
  (PlanarRotation.mk M.rot M.rot_fst M.sameCycle_of_fst_eq M.euler_eq_two).isWagnerPlanar
    hconn hne

/-- Every finite connected graph admitting a `PlanarMap` and at least one dart is topologically
planar. -/
theorem planarMap_isTopologicallyPlanar [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) (hconn : G.Connected) (hne : Nonempty G.Dart) :
    G.IsTopologicallyPlanar :=
  (isTopologicallyPlanar_iff_isWagnerPlanar G).mpr (planarMap_isWagnerPlanar M hconn hne)

/-- Every finite `3`-vertex-connected topologically planar graph admits a combinatorial
`PlanarMap`. -/
theorem exists_planarMap_of_threeConnected_planar {U : Type*} [Finite U] {H : SimpleGraph U}
    (h3 : H.IsVertexConnected 3) (hplan : H.IsTopologicallyPlanar) :
    Nonempty (PlanarMap H) :=
  have hw : H.IsWagnerPlanar := (isTopologicallyPlanar_iff_isWagnerPlanar H).mp hplan
  hw.exists_planarMap_of_isVertexConnected_three h3

/-- Deleting a vertex `v₀` from a `3`-vertex-connected `PlanarMap` on `H` yields an induced
`PlanarMap` on `H - v₀` with a simple facial link cycle containing all neighbors of `v₀`. -/
theorem exists_link_faceWalk {U : Type*} [Finite U] {H : SimpleGraph U}
    (h3 : H.IsVertexConnected 3) (M : PlanarMap H) (v₀ : U) :
    ∃ (MH : PlanarMap (H.induce ({v₀}ᶜ : Set U))) (d₀ : (H.induce ({v₀}ᶜ : Set U)).Dart),
      (faceWalkList MH d₀).Nodup ∧ 3 ≤ (faceWalkList MH d₀).length ∧
      ∀ w : ({v₀}ᶜ : Set U), H.Adj v₀ w.val → w ∈ faceWalkList MH d₀ := by
  classical
  let _ := Fintype.ofFinite U
  have h2 : H.IsVertexConnected 2 := h3.anti (by norm_num)
  let MH : PlanarMap (H.induce ({v₀}ᶜ : Set U)) := M.deleteVertex h2 v₀
  have h2_del : (H.induce ({v₀}ᶜ : Set U)).IsVertexConnected 2 :=
    h3.induce_compl_singleton_of_three v₀
  have hdeg_v₀ := h2.two_le_degree_of_two v₀
  have hne_nbr : (H.neighborFinset v₀).Nonempty :=
    Finset.card_pos.mp (by rw [H.card_neighborFinset_eq_degree]; omega)
  obtain ⟨w₀, hw₀⟩ := hne_nbr
  let e₀ : H.Dart := ⟨(v₀, w₀), (H.mem_neighborFinset v₀ w₀).mp hw₀⟩
  have hdisj₀ := M.facePerm_disjoint_of_fst_eq h2 (e := e₀) rfl
  let d₀ : (H.induce ({v₀}ᶜ : Set U)).Dart :=
    dartLiftCompl v₀ (M.facePerm e₀) hdisj₀.1 hdisj₀.2
  obtain ⟨m, hm3, hper, hinj_dart, hc_inj, _, hsame⟩ := MH.exists_faceCycle_enum h2_del d₀
  have hm_eq : Function.minimalPeriod MH.facePerm d₀ = m := by
    let _ : Finite (H.induce ({v₀}ᶜ : Set U)).Dart := MH.finite_dart
    have hper_pt : Function.IsPeriodicPt MH.facePerm m d₀ := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact hper
    have hle : Function.minimalPeriod MH.facePerm d₀ ≤ m := hper_pt.minimalPeriod_le (by omega)
    have hpos : 0 < Function.minimalPeriod MH.facePerm d₀ :=
      Function.minimalPeriod_pos_of_mem_periodicPts (MH.facePerm.injective.mem_periodicPts d₀)
    by_contra hne
    have hlt : Function.minimalPeriod MH.facePerm d₀ < m := by omega
    have hfix : (MH.facePerm ^ Function.minimalPeriod MH.facePerm d₀) d₀ = d₀ := by
      rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
    have := hinj_dart (Function.minimalPeriod MH.facePerm d₀) 0 hlt (by omega) (by simpa using hfix)
    omega
  have hnd : (faceWalkList MH d₀).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    dsimp only at heq
    have hi_m : i < m := by rw [length_faceWalkList, hm_eq] at hi; exact hi
    have hj_m : j < m := by rw [length_faceWalkList, hm_eq] at hj; exact hj
    rw [getElem_faceWalkList, getElem_faceWalkList] at heq
    exact Fin.ext (congrArg (Fin.val (n := m)) (hc_inj (a₁ := ⟨i, hi_m⟩) (a₂ := ⟨j, hj_m⟩) heq))
  refine ⟨MH, d₀, hnd, by rw [length_faceWalkList, hm_eq]; exact hm3, fun w hw ↦ ?_⟩
  let e_w : H.Dart := ⟨(v₀, w.val), hw⟩
  have hdisj_w := M.facePerm_disjoint_of_fst_eq h2 (e := e_w) rfl
  let d_w : (H.induce ({v₀}ᶜ : Set U)).Dart :=
    dartLiftCompl v₀ (M.facePerm e_w) hdisj_w.1 hdisj_w.2
  have hsc : MH.SameFace d₀ d_w := by
    refine (M.deleteVertex_mem_merged_iff h2 (e := e₀) rfl d_w).mpr ⟨e_w, rfl, ?_⟩
    exact M.sameFace_symm ⟨1, by dsimp only [d_w, e₀]; rw [zpow_one, dartInclCompl_dartLiftCompl]⟩
  obtain ⟨i, hi⟩ := (hsame d_w).mp hsc
  have hi_lt : i.val < (faceWalkList MH d₀).length := by
      rw [length_faceWalkList, hm_eq]; exact i.isLt
  have hget : (faceWalkList MH d₀)[i.val]'hi_lt = w := by
    rw [getElem_faceWalkList, hi]
    apply Subtype.ext
    change (M.facePerm e_w).fst = w.val
    exact M.facePerm_fst e_w
  exact hget ▸ List.getElem_mem hi_lt

end FaceWalkList

/-! ### 3. Iterated Chord Surgery and Star Insertion into a Simple Face -/

section StarInsertion

variable {V : Type*}

private lemma addChordsAlongArc [Finite V] :
    ∀ (k : ℕ) {G : SimpleGraph V} (M : PlanarMap G) (d_root : G.Dart) (L : ℕ),
      1 ≤ L →
      (M.facePerm ^ (L + 2)) d_root = d_root →
      (∀ i j : ℕ, i < L + 2 → j < L + 2 →
        (M.facePerm ^ i) d_root = (M.facePerm ^ j) d_root → i = j) →
      (∀ i : ℕ, i ≤ L → ((M.facePerm ^ (i + 1)) d_root).fst ≠ d_root.fst) →
      ∀ (S : Finset ℕ), S.card = k →
      (∀ j ∈ S, 0 < j ∧ j < L) →
      (∀ j ∈ S, ¬ G.Adj d_root.fst ((M.facePerm ^ (j + 1)) d_root).fst) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
        ((M.facePerm ^ (i + 1)) d_root).fst ≠ ((M.facePerm ^ (j + 1)) d_root).fst) →
      let s_max := if hS : S.Nonempty then S.max' hS else 0
      ∃ (G' : SimpleGraph V) (M' : PlanarMap G') (d' : G'.Dart),
        (∀ a b : V, G'.Adj a b ↔ G.Adj a b ∨
          (a = d_root.fst ∧ ∃ j ∈ S, b = ((M.facePerm ^ (j + 1)) d_root).fst) ∨
          (b = d_root.fst ∧ ∃ j ∈ S, a = ((M.facePerm ^ (j + 1)) d_root).fst)) ∧
        d'.fst = d_root.fst ∧
        (M'.facePerm ^ (L - s_max + 2)) d' = d' ∧
        (∀ i j : ℕ, i < L - s_max + 2 → j < L - s_max + 2 →
          (M'.facePerm ^ i) d' = (M'.facePerm ^ j) d' → i = j) ∧
        (∀ t : ℕ, t ≤ L - s_max →
          ((M'.facePerm ^ (t + 1)) d').fst = ((M.facePerm ^ (s_max + t + 1)) d_root).fst) := by
  intro k
  induction k with
  | zero =>
    intro G M d_root L _ hper hinj _ S hScard _ _ _
    have hSempty : S = ∅ := Finset.card_eq_zero.mp hScard
    have hnotne : ¬ S.Nonempty := by simp [hSempty]
    simp only [hnotne, ↓reduceDIte, Nat.sub_zero, zero_add]
    refine ⟨G, M, d_root, fun a b ↦ by simp [hSempty], rfl, hper, hinj, fun _ _ ↦ rfl⟩
  | succ k ih =>
    intro G M d_root L _ hper hinj hroot_ne S hScard hS_range hS_nadj hS_inj
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m₀ := S.min' hSne
    have hm₀_mem : m₀ ∈ S := Finset.min'_mem S hSne
    have hm₀_range := hS_range m₀ hm₀_mem
    let d₂ := (M.facePerm ^ (m₀ + 1)) d_root
    have hface : M.SameFace d_root d₂ := ⟨((m₀ + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
    have hne : d_root.fst ≠ d₂.fst := (hroot_ne m₀ (by omega)).symm
    have hnadj : ¬ G.Adj d_root.fst d₂.fst := hS_nadj m₀ hm₀_mem
    let G₁ := addEdgeGraph G d_root.fst d₂.fst
    let M₁ := M.addChord hface hne hnadj
    let e := dartEquivAddEdge G hne hnadj
    let d₁ : G₁.Dart := e (Sum.inr false)
    have hd₁_fst : d₁.fst = d_root.fst := by dsimp only [d₁, e]; rw [dartEquivAddEdge_false]
    have hpow_add : ∀ a b : ℕ, (M.facePerm ^ a) ((M.facePerm ^ b) d_root) =
        (M.facePerm ^ (a + b)) d_root := fun a b ↦ by rw [← Perm.mul_apply, ← pow_add]
    have havoid : ∀ i : ℕ, 0 < i → i ≤ L - m₀ →
        (M.facePerm ^ i) d₂ ≠ d_root ∧ (M.facePerm ^ i) d₂ ≠ d₂ := by
      intro i hi0 hile; dsimp only [d₂]; rw [hpow_add]
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
      · have := hinj (i + (m₀ + 1)) 0 (by omega) (by omega) (by simpa using heq); omega
      · have := hinj (i + (m₀ + 1)) (m₀ + 1) (by omega) (by omega) heq; omega
    have harc : ∀ t : ℕ, t ≤ L - m₀ →
        (M₁.facePerm ^ (t + 1)) d₁ = e (Sum.inl ((M.facePerm ^ (t + (m₀ + 1))) d_root)) := by
      intro t ht
      simpa [d₁, M₁, e, d₂, hpow_add] using M.addChord_pow_facePerm_false_arc hface hne hnadj
        havoid t ht
    have harc_fst : ∀ t : ℕ, t ≤ L - m₀ →
        ((M₁.facePerm ^ (t + 1)) d₁).fst = ((M.facePerm ^ (m₀ + t + 1)) d_root).fst := by
      intro t ht; rw [harc t ht]; dsimp only [e]; rw [dartEquivAddEdge_inl]
      rw [show t + (m₀ + 1) = m₀ + t + 1 by omega]
    have hper₁ : (M₁.facePerm ^ (L - m₀ + 2)) d₁ = d₁ := by
      rw [show L - m₀ + 2 = (L - m₀ + 1) + 1 from rfl, pow_succ', Perm.mul_apply,
        harc (L - m₀) le_rfl]
      have hprev : M.facePerm ((M.facePerm ^ (L - m₀ + (m₀ + 1))) d_root) = d_root := by
        rw [← Perm.mul_apply, ← pow_succ', show L - m₀ + (m₀ + 1) + 1 = L + 2 by omega]
        exact hper
      exact M.addChord_facePerm_prev_eq_false hface hne hnadj hprev
    have hinj₁ : ∀ i j : ℕ, i < L - m₀ + 2 → j < L - m₀ + 2 →
        (M₁.facePerm ^ i) d₁ = (M₁.facePerm ^ j) d₁ → i = j := by
      intro i j hi hj heq
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j' =>
          simp only [pow_zero, Perm.one_apply] at heq; rw [harc j' (by omega)] at heq
          exact (Sum.inr_ne_inl (e.injective heq)).elim
      | succ i' =>
        cases j with
        | zero =>
          simp only [pow_zero, Perm.one_apply] at heq; rw [harc i' (by omega)] at heq
          exact (Sum.inl_ne_inr (e.injective heq)).elim
        | succ j' =>
          rw [harc i' (by omega), harc j' (by omega)] at heq
          have := hinj (i' + (m₀ + 1)) (j' + (m₀ + 1)) (by omega) (by omega)
            (Sum.inl.inj (e.injective heq))
          omega
    have hroot_ne₁ : ∀ i : ℕ, i ≤ L - m₀ → ((M₁.facePerm ^ (i + 1)) d₁).fst ≠ d₁.fst := by
      intro i hi; rw [harc_fst i hi, hd₁_fst]; exact hroot_ne (m₀ + i) (by omega)
    let S₁ : Finset ℕ := (S.erase m₀).image (fun j ↦ j - m₀)
    have hS₁_card : S₁.card = k := by
      have hinjS : Set.InjOn (fun j ↦ j - m₀) (S.erase m₀ : Set ℕ) := fun a ha b hb hab ↦ by
        dsimp only at hab
        have hma := Finset.min'_le S a (Finset.mem_of_mem_erase ha)
        have hmb := Finset.min'_le S b (Finset.mem_of_mem_erase hb)
        omega
      rw [Finset.card_image_of_injOn hinjS, Finset.card_erase_of_mem hm₀_mem, hScard]; omega
    have hS₁_mem : ∀ r : ℕ, r ∈ S₁ ↔ ∃ j ∈ S, j ≠ m₀ ∧ j - m₀ = r := fun r ↦ by
      simp only [S₁, Finset.mem_image, Finset.mem_erase]
      exact ⟨fun ⟨j, ⟨hne', hjS⟩, hsub⟩ ↦ ⟨j, hjS, hne', hsub⟩,
        fun ⟨j, hjS, hne', hsub⟩ ↦ ⟨j, ⟨hne', hjS⟩, hsub⟩⟩
    have hS₁_range : ∀ r ∈ S₁, 0 < r ∧ r < L - m₀ := by
      intro r hr; obtain ⟨j, hjS, _, rfl⟩ := (hS₁_mem r).mp hr
      have := Finset.min'_le S j hjS; have := hS_range j hjS; omega
    have hS₁_nadj : ∀ r ∈ S₁, ¬ G₁.Adj d₁.fst ((M₁.facePerm ^ (r + 1)) d₁).fst := by
      intro r hr; obtain ⟨j, hjS, hjne, rfl⟩ := (hS₁_mem r).mp hr
      have hmj := Finset.min'_le S j hjS; have hjr := hS_range j hjS
      rw [hd₁_fst, harc_fst (j - m₀) (by omega), show m₀ + (j - m₀) + 1 = j + 1 by omega,
        addEdgeGraph_adj]
      rintro (hG | ⟨_, ⟨_, heq2⟩ | ⟨heq1, _⟩⟩)
      · exact hS_nadj j hjS hG
      · exact hS_inj j hjS m₀ hm₀_mem hjne heq2
      · exact hne heq1
    have hS₁_inj : ∀ r₁ ∈ S₁, ∀ r₂ ∈ S₁, r₁ ≠ r₂ →
        ((M₁.facePerm ^ (r₁ + 1)) d₁).fst ≠ ((M₁.facePerm ^ (r₂ + 1)) d₁).fst := by
      intro r₁ hr₁ r₂ hr₂ hne_r
      obtain ⟨j₁, hj₁S, _, rfl⟩ := (hS₁_mem r₁).mp hr₁
      obtain ⟨j₂, hj₂S, _, rfl⟩ := (hS₁_mem r₂).mp hr₂
      have hm1 := Finset.min'_le S j₁ hj₁S; have hm2 := Finset.min'_le S j₂ hj₂S
      have hr1 := hS_range j₁ hj₁S; have hr2 := hS_range j₂ hj₂S
      rw [harc_fst (j₁ - m₀) (by omega), harc_fst (j₂ - m₀) (by omega),
        show m₀ + (j₁ - m₀) + 1 = j₁ + 1 by omega, show m₀ + (j₂ - m₀) + 1 = j₂ + 1 by omega]
      exact hS_inj j₁ hj₁S j₂ hj₂S (fun h ↦ hne_r (by omega))
    obtain ⟨G', M', d', hadj', hd'_fst, hper', hinj', harc'⟩ :=
      ih M₁ d₁ (L - m₀) (by omega) hper₁ hinj₁ hroot_ne₁ S₁ hS₁_card hS₁_range hS₁_nadj hS₁_inj
    have hmax_eq : m₀ + (if hS₁ : S₁.Nonempty then S₁.max' hS₁ else 0) = S.max' hSne := by
      by_cases hS₁ne : S₁.Nonempty
      · simp only [hS₁ne, ↓reduceDIte]
        obtain ⟨j₁, hj₁S, _, hj₁eq⟩ := (hS₁_mem _).mp (Finset.max'_mem S₁ hS₁ne)
        have hmj₁ := Finset.min'_le S j₁ hj₁S
        have hle1 : m₀ + S₁.max' hS₁ne ≤ S.max' hSne := by
          have := Finset.le_max' S j₁ hj₁S; omega
        have hle2 : S.max' hSne ≤ m₀ + S₁.max' hS₁ne := by
          by_cases hmx : S.max' hSne = m₀
          · omega
          · have hmem_r := (hS₁_mem _).mpr ⟨S.max' hSne, Finset.max'_mem S hSne, hmx, rfl⟩
            have := Finset.le_max' S₁ _ hmem_r
            have := Finset.min'_le S (S.max' hSne) (Finset.max'_mem S hSne)
            omega
        omega
      · simp only [hS₁ne, ↓reduceDIte, add_zero]
        have hS₁emp : S₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS₁ne
        have hle : S.max' hSne ≤ m₀ := by
          by_contra hgt
          have hmem := (hS₁_mem _).mpr ⟨S.max' hSne, Finset.max'_mem S hSne, by omega, rfl⟩
          simp [hS₁emp] at hmem
        have hge := Finset.min'_le S _ (Finset.max'_mem S hSne)
        omega
    simp only [hSne, ↓reduceDIte]
    have hsub_eq : L - S.max' hSne =
        L - m₀ - (if hS₁ : S₁.Nonempty then S₁.max' hS₁ else 0) := by omega
    refine ⟨G', M', d', ?_, hd'_fst.trans hd₁_fst, hsub_eq ▸ hper', hsub_eq ▸ hinj', ?_⟩
    · intro a b
      rw [hadj' a b, addEdgeGraph_adj, hd₁_fst]
      constructor
      · rintro ((hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) | ⟨rfl, r, hr, rfl⟩ | ⟨rfl, r, hr, rfl⟩)
        · exact Or.inl hG
        · exact Or.inr (Or.inl ⟨rfl, m₀, hm₀_mem, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, m₀, hm₀_mem, rfl⟩)
        · obtain ⟨j, hjS, _, rfl⟩ := (hS₁_mem r).mp hr
          have := Finset.min'_le S j hjS; have := hS_range j hjS
          rw [harc_fst (j - m₀) (by omega), show m₀ + (j - m₀) + 1 = j + 1 by omega]
          exact Or.inr (Or.inl ⟨rfl, j, hjS, rfl⟩)
        · obtain ⟨j, hjS, _, rfl⟩ := (hS₁_mem r).mp hr
          have := Finset.min'_le S j hjS; have := hS_range j hjS
          rw [harc_fst (j - m₀) (by omega), show m₀ + (j - m₀) + 1 = j + 1 by omega]
          exact Or.inr (Or.inr ⟨rfl, j, hjS, rfl⟩)
      · rintro (hG | ⟨rfl, j, hjS, rfl⟩ | ⟨rfl, j, hjS, rfl⟩)
        · exact Or.inl (Or.inl hG)
        · by_cases hjm : j = m₀
          · subst hjm; exact Or.inl (Or.inr ⟨hne, Or.inl ⟨rfl, rfl⟩⟩)
          · right; left
            refine ⟨rfl, j - m₀, (hS₁_mem _).mpr ⟨j, hjS, hjm, rfl⟩, ?_⟩
            have := Finset.min'_le S j hjS; have := hS_range j hjS
            rw [harc_fst (j - m₀) (by omega), show m₀ + (j - m₀) + 1 = j + 1 by omega]
        · by_cases hjm : j = m₀
          · subst hjm; exact Or.inl (Or.inr ⟨hne.symm, Or.inr ⟨rfl, rfl⟩⟩)
          · right; right
            refine ⟨rfl, j - m₀, (hS₁_mem _).mpr ⟨j, hjS, hjm, rfl⟩, ?_⟩
            have := Finset.min'_le S j hjS; have := hS_range j hjS
            rw [harc_fst (j - m₀) (by omega), show m₀ + (j - m₀) + 1 = j + 1 by omega]
    · intro t ht
      rw [harc' t (by omega)]
      set s₁ := if hS₁ : S₁.Nonempty then S₁.max' hS₁ else 0
      change m₀ + s₁ = S.max' hSne at hmax_eq
      have := (hS_range _ (Finset.max'_mem S hSne)).2
      rw [show s₁ + t + 1 = (s₁ + t) + 1 from rfl, harc_fst (s₁ + t) (by omega),
        show m₀ + (s₁ + t) + 1 = S.max' hSne + t + 1 by omega]

/-- **Star Insertion into a Simple Face Cycle**: given a `PlanarMap M₀` on `G - v₀` with a simple
face cycle `faceWalkList M₀ d₀` containing all neighbors of `v₀` (at least `2` neighbors, all at
indices `≤ q`), inserting `v₀` inside that face yields a `PlanarMap MG` on `G` and a simple face
cycle `faceWalkList MG d₁` containing `v₀` and all vertices at indices `k ≥ q` or `k = 0`. -/
theorem exists_planarMap_insertVertex_in_simpleFace [Finite V] {G : SimpleGraph V}
    (v₀ : V) (M₀ : PlanarMap (G.induce ({v₀}ᶜ : Set V)))
    (d₀ : (G.induce ({v₀}ᶜ : Set V)).Dart)
    (hnd : (faceWalkList M₀ d₀).Nodup)
    (hlen : 3 ≤ (faceWalkList M₀ d₀).length)
    (hdeg : ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ G.Adj v₀ u₁ ∧ G.Adj v₀ u₂)
    (hcov : ∀ w : ({v₀}ᶜ : Set V), G.Adj v₀ w.val → w ∈ faceWalkList M₀ d₀)
    (q : ℕ)
    (hq : ∀ k : Fin (faceWalkList M₀ d₀).length,
      G.Adj v₀ ((faceWalkList M₀ d₀)[k.val]'k.isLt).val → k.val ≤ q) :
    ∃ (MG : PlanarMap G) (d₁ : G.Dart),
      (faceWalkList MG d₁).Nodup ∧
      3 ≤ (faceWalkList MG d₁).length ∧
      v₀ ∈ faceWalkList MG d₁ ∧
      ∀ k : Fin (faceWalkList M₀ d₀).length,
        (q ≤ k.val ∨ k.val = 0) →
            ((faceWalkList M₀ d₀)[k.val]'k.isLt).val ∈ faceWalkList MG d₁ := by
  classical
  let G₀ := G.induce ({v₀}ᶜ : Set V)
  let _ : Finite G₀.Dart := M₀.finite_dart
  let m := Function.minimalPeriod M₀.facePerm d₀
  have hm_len : (faceWalkList M₀ d₀).length = m := length_faceWalkList M₀ d₀
  have : 3 ≤ m := hm_len ▸ hlen
  have hinj₀ : ∀ i j : ℕ, i < m → j < m →
      (M₀.facePerm ^ i) d₀ = (M₀.facePerm ^ j) d₀ → i = j := by
    intro i j hi hj heq
    have hmem : ∀ a b : ℕ, a < b → b < m → (M₀.facePerm ^ a) d₀ = (M₀.facePerm ^ b) d₀ → False := by
      intro a b hab hbm hEq
      have hba : (M₀.facePerm ^ (b - a)) d₀ = d₀ := by
        apply (M₀.facePerm ^ a).injective
        rw [← Perm.mul_apply, ← pow_add, show a + (b - a) = b by omega]; exact hEq.symm
      have hper_ba : Function.IsPeriodicPt M₀.facePerm (b - a) d₀ := by
        rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact hba
      have := hper_ba.minimalPeriod_le (by omega); omega
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (hmem i j hlt hj heq).elim
    · rfl
    · exact (hmem j i hgt hi heq.symm).elim
  let c : Fin m → ({v₀}ᶜ : Set V) := fun i ↦ ((M₀.facePerm ^ i.val) d₀).fst
  have hc_inj : Function.Injective c := by
    intro i j hij
    have hi_lt : i.val < (faceWalkList M₀ d₀).length := by omega
    have hj_lt : j.val < (faceWalkList M₀ d₀).length := by omega
    have h1 : (faceWalkList M₀ d₀)[i.val]'hi_lt = c i := getElem_faceWalkList M₀ d₀ i.val hi_lt
    have h2 : (faceWalkList M₀ d₀)[j.val]'hj_lt = c j := getElem_faceWalkList M₀ d₀ j.val hj_lt
    exact Fin.ext (hnd.getElem_inj_iff.mp (h1.trans (hij.trans h2.symm)))
  have hnbr_on_c : ∀ w : ({v₀}ᶜ : Set V), G.Adj v₀ w.val → ∃ i : Fin m, c i = w := by
    intro w hw
    obtain ⟨k, hk, hkw⟩ := List.getElem_of_mem (hcov w hw)
    refine ⟨⟨k, hm_len ▸ hk⟩, ?_⟩
    simpa only [c, getElem_faceWalkList] using hkw
  let N_idx : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ G.Adj v₀ (c i).val)
  obtain ⟨u₁, u₂, hu12_ne, hv₁, hv₂⟩ := hdeg
  obtain ⟨i₁, hi₁⟩ := hnbr_on_c ⟨u₁, hv₁.ne'⟩ hv₁
  obtain ⟨i₂, hi₂⟩ := hnbr_on_c ⟨u₂, hv₂.ne'⟩ hv₂
  have hi₁_mem : i₁ ∈ N_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi₁]; exact hv₁⟩
  have hi₂_mem : i₂ ∈ N_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi₂]; exact hv₂⟩
  have hi12_ne : i₁ ≠ i₂ := fun h ↦ hu12_ne (congrArg Subtype.val (hi₁.symm.trans (h ▸ hi₂)))
  have hN_ne : N_idx.Nonempty := ⟨i₁, hi₁_mem⟩
  let p₀ := N_idx.min' hN_ne
  let p₁ := N_idx.max' hN_ne
  have hp₀_mem : p₀ ∈ N_idx := Finset.min'_mem N_idx hN_ne
  have hp₁_mem : p₁ ∈ N_idx := Finset.max'_mem N_idx hN_ne
  have hp₀_adj : G.Adj v₀ (c p₀).val := (Finset.mem_filter.mp hp₀_mem).2
  have hp₁_adj : G.Adj v₀ (c p₁).val := (Finset.mem_filter.mp hp₁_mem).2
  have hp01_lt : p₀ < p₁ := by
    have hle : p₀ ≤ p₁ := Finset.min'_le N_idx p₁ hp₁_mem
    refine lt_of_le_of_ne hle fun heq ↦ hi12_ne ?_
    have h1l : p₀.val ≤ i₁.val := Finset.min'_le N_idx i₁ hi₁_mem
    have h1u : i₁.val ≤ p₁.val := Finset.le_max' N_idx i₁ hi₁_mem
    have h2l : p₀.val ≤ i₂.val := Finset.min'_le N_idx i₂ hi₂_mem
    have h2u : i₂.val ≤ p₁.val := Finset.le_max' N_idx i₂ hi₂_mem
    have : p₀.val = p₁.val := congrArg Fin.val heq
    exact Fin.ext (by omega)
  have hp₁_le_q : p₁.val ≤ q :=
    hq ⟨p₁.val, hm_len.symm ▸ p₁.isLt⟩ (by simpa only [getElem_faceWalkList] using hp₁_adj)
  let s : ℕ := p₁.val - p₀.val
  have hs0 : 0 < s := by change 0 < p₁.val - p₀.val; omega
  have hsm : s < m := by have := p₁.isLt; omega
  let d_st : G₀.Dart := (M₀.facePerm ^ p₀.val) d₀
  have hpow_st : ∀ k : ℕ, (M₀.facePerm ^ k) d_st = (M₀.facePerm ^ ((p₀.val + k) % m)) d₀ := by
    intro k; dsimp only [d_st]; rw [← Perm.mul_apply, ← pow_add, add_comm k p₀.val]
    have hmod := Function.iterate_mod_minimalPeriod_eq (f := M₀.facePerm) (x := d₀) (n :=
        p₀.val + k)
    simpa only [m, Perm.coe_pow] using hmod.symm
  have hper_st : (M₀.facePerm ^ m) d_st = d_st := by
    rw [hpow_st m, Nat.add_mod_right, Nat.mod_eq_of_lt p₀.isLt]
  have hinj_st : ∀ i j : ℕ, i < m → j < m →
      (M₀.facePerm ^ i) d_st = (M₀.facePerm ^ j) d_st → i = j := by
    intro i j hi hj heq
    rw [hpow_st i, hpow_st j] at heq
    have hmod := hinj₀ ((p₀.val + i) % m) ((p₀.val + j) % m)
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) heq
    have hd1 := SimpleGraph.cycDist_shift p₀ hi
    have hd2 := SimpleGraph.cycDist_shift p₀ hj
    rw [← hd1, ← hd2]; congr 1; exact Fin.ext hmod
  let M₁ := M₀.addLeaf d_st
  let G₁ := addLeafGraph G₀ d_st.fst
  let e₁ := dartEquivAddLeaf G₀ d_st.fst
  let d_x0 : G₁.Dart := e₁ (Sum.inr true)
  have hd_x0_fst : d_x0.fst = none := by dsimp only [d_x0, e₁]; rw [dartEquivAddLeaf_true]
  have havoid₁ : ∀ i : ℕ, 0 < i → i ≤ m - 1 → (M₀.facePerm ^ i) d_st ≠ d_st := by
    intro i hi0 hile heq
    have := hinj_st i 0 (by omega) (by omega) (by simpa using heq); omega
  have harc₁ : ∀ j : ℕ, j ≤ m - 1 →
      (M₁.facePerm ^ (j + 1)) d_x0 = e₁ (Sum.inl ((M₀.facePerm ^ j) d_st)) :=
    fun j hj ↦ M₀.addLeaf_pow_facePerm_arc havoid₁ j hj
  have hstep_m1 : (M₁.facePerm ^ (m + 1)) d_x0 = e₁ (Sum.inr false) := by
    rw [show m + 1 = ((m - 1) + 1) + 1 by omega, pow_succ', Perm.mul_apply, harc₁ (m - 1) le_rfl]
    have hprev : M₀.facePerm ((M₀.facePerm ^ (m - 1)) d_st) = d_st := by
      rw [← Perm.mul_apply, ← pow_succ', show m - 1 + 1 = m by omega]; exact hper_st
    exact M₀.addLeaf_facePerm_prev_eq_false hprev
  have hper₁ : (M₁.facePerm ^ (m + 2)) d_x0 = d_x0 := by
    rw [show m + 2 = (m + 1) + 1 from rfl, pow_succ', Perm.mul_apply, hstep_m1]
    exact M₀.addLeaf_facePerm_false d_st
  have hinj₁ : ∀ i j : ℕ, i < m + 2 → j < m + 2 →
      (M₁.facePerm ^ i) d_x0 = (M₁.facePerm ^ j) d_x0 → i = j := by
    intro i j hi hj heq
    have hclass : ∀ k : ℕ, k < m + 2 →
        (k = 0 ∧ (M₁.facePerm ^ k) d_x0 = e₁ (Sum.inr true)) ∨
        (1 ≤ k ∧ k ≤ m ∧
          (M₁.facePerm ^ k) d_x0 = e₁ (Sum.inl ((M₀.facePerm ^ (k - 1)) d_st))) ∨
        (k = m + 1 ∧ (M₁.facePerm ^ k) d_x0 = e₁ (Sum.inr false)) := by
      intro k hk
      by_cases hk0 : k = 0
      · left; subst hk0; exact ⟨rfl, rfl⟩
      · by_cases hkm : k ≤ m
        · right; left; refine ⟨by omega, hkm, ?_⟩
          simpa [show k - 1 + 1 = k by omega] using harc₁ (k - 1) (by omega)
        · right; right; have hkeq : k = m + 1 := by omega
          subst hkeq; exact ⟨rfl, hstep_m1⟩
    rcases hclass i hi with ⟨rfl, hi_eq⟩ | ⟨hi1, hi2, hi_eq⟩ | ⟨rfl, hi_eq⟩ <;>
      rcases hclass j hj with ⟨rfl, hj_eq⟩ | ⟨hj1, hj2, hj_eq⟩ | ⟨rfl, hj_eq⟩
    · rfl
    · rw [hi_eq, hj_eq] at heq; exact (Sum.inr_ne_inl (e₁.injective heq)).elim
    · rw [hi_eq, hj_eq] at heq; have := Sum.inr.inj (e₁.injective heq); simp at this
    · rw [hi_eq, hj_eq] at heq; exact (Sum.inl_ne_inr (e₁.injective heq)).elim
    · rw [hi_eq, hj_eq] at heq
      have := hinj_st (i - 1) (j - 1) (by omega) (by omega) (Sum.inl.inj (e₁.injective heq))
      omega
    · rw [hi_eq, hj_eq] at heq; exact (Sum.inl_ne_inr (e₁.injective heq)).elim
    · rw [hi_eq, hj_eq] at heq; have := Sum.inr.inj (e₁.injective heq); simp at this
    · rw [hi_eq, hj_eq] at heq; exact (Sum.inr_ne_inl (e₁.injective heq)).elim
    · rfl
  have hfst₁_lt : ∀ j : ℕ, j < m →
      ((M₁.facePerm ^ (j + 1)) d_x0).fst =
        some (c ⟨(p₀.val + j) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro j hj; rw [harc₁ j (by omega)]; dsimp only [e₁]; rw [dartEquivAddLeaf_inl]
    change some (((M₀.facePerm ^ j) d_st).fst) = _; rw [hpow_st j]
  have hfst₁_m : ((M₁.facePerm ^ (m + 1)) d_x0).fst = some (c p₀) := by
    rw [hstep_m1]; dsimp only [e₁]; rw [dartEquivAddLeaf_false]
  have hroot_ne₁ : ∀ i : ℕ, i ≤ m → ((M₁.facePerm ^ (i + 1)) d_x0).fst ≠ d_x0.fst := by
    intro i hi; rw [hd_x0_fst]
    by_cases hilt : i < m
    · rw [hfst₁_lt i hilt]; simp
    · have him : i = m := by omega
      subst him; rw [hfst₁_m]; simp
  let S_x : Finset ℕ := (Finset.Ioo 0 m).filter fun j ↦
    G.Adj v₀ (c ⟨(p₀.val + j) % m, Nat.mod_lt _ (by omega)⟩).val
  have hS_x_range : ∀ j ∈ S_x, 0 < j ∧ j < m := fun j hj ↦
    (Finset.mem_Ioo.mp (Finset.mem_filter.mp hj).1)
  have hS_x_nadj : ∀ j ∈ S_x, ¬ G₁.Adj d_x0.fst ((M₁.facePerm ^ (j + 1)) d_x0).fst := by
    intro j hj; have hjr := hS_x_range j hj
    rw [hd_x0_fst, hfst₁_lt j hjr.2]; intro hadj
    change c ⟨(p₀.val + j) % m, Nat.mod_lt _ (by omega)⟩ = d_st.fst at hadj
    have hEq : (⟨(p₀.val + j) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = p₀ := hc_inj hadj
    have h0 := SimpleGraph.cycDist_shift p₀ hjr.2
    rw [hEq, SimpleGraph.cycDist_self] at h0; omega
  have hS_x_inj : ∀ i ∈ S_x, ∀ j ∈ S_x, i ≠ j →
      ((M₁.facePerm ^ (i + 1)) d_x0).fst ≠ ((M₁.facePerm ^ (j + 1)) d_x0).fst := by
    intro i hi j hj hij
    have hir := hS_x_range i hi; have hjr := hS_x_range j hj
    rw [hfst₁_lt i hir.2, hfst₁_lt j hjr.2]; intro heq
    have hEq := hc_inj (Option.some.inj heq)
    have hi_d := SimpleGraph.cycDist_shift p₀ hir.2
    have hj_d := SimpleGraph.cycDist_shift p₀ hjr.2
    rw [hEq] at hi_d; omega
  have hs_mem_Sx : s ∈ S_x := by
    simp only [S_x, Finset.mem_filter, Finset.mem_Ioo]
    refine ⟨⟨hs0, hsm⟩, ?_⟩
    have hidx : (⟨(p₀.val + s) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = p₁ := by
      apply Fin.ext; dsimp only [s]
      rw [show p₀.val + (p₁.val - p₀.val) = p₁.val by omega, Nat.mod_eq_of_lt p₁.isLt]
    rw [hidx]; exact hp₁_adj
  have hSx_ne : S_x.Nonempty := ⟨s, hs_mem_Sx⟩
  have hSx_max : S_x.max' hSx_ne = s := by
    apply le_antisymm
    · apply Finset.max'_le; intro j hj
      simp only [S_x, Finset.mem_filter, Finset.mem_Ioo] at hj
      let idx : Fin m := ⟨(p₀.val + j) % m, Nat.mod_lt _ (by omega)⟩
      have hidxN : idx ∈ N_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩
      have hmin_idx : p₀.val ≤ idx.val := Finset.min'_le N_idx idx hidxN
      have hmax_idx : idx.val ≤ p₁.val := Finset.le_max' N_idx idx hidxN
      have hlt_sum : p₀.val + j < m := by
        by_contra hge
        have hval : idx.val = p₀.val + j - m := by
          change (p₀.val + j) % m =
              _; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have hval : idx.val = p₀.val + j := Nat.mod_eq_of_lt hlt_sum
      dsimp only [s]; omega
    · exact Finset.le_max' S_x s hs_mem_Sx
  obtain ⟨G_x, M_x, d_x, hGx_adj, hdx_fst, hper_x, hinj_x, harc_x⟩ :=
    addChordsAlongArc S_x.card M₁ d_x0 m (by omega) hper₁ hinj₁ hroot_ne₁
      S_x rfl hS_x_range hS_x_nadj hS_x_inj
  simp only [hSx_ne, ↓reduceDIte, hSx_max] at hper_x hinj_x harc_x
  rw [hd_x0_fst] at hdx_fst
  -- Period and uniform vertex formula along the outer face from `d_x`
  have hmin_x : Function.minimalPeriod M_x.facePerm d_x = m - s + 2 := by
    let _ : Finite G_x.Dart := M_x.finite_dart
    have hper_pt : Function.IsPeriodicPt M_x.facePerm (m - s + 2) d_x := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact hper_x
    have hle := hper_pt.minimalPeriod_le (by omega)
    have hpos := Function.minimalPeriod_pos_of_mem_periodicPts
      (M_x.facePerm.injective.mem_periodicPts d_x)
    by_contra hne
    have hfix : (M_x.facePerm ^ Function.minimalPeriod M_x.facePerm d_x) d_x = d_x := by
      rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
    have := hinj_x (Function.minimalPeriod M_x.facePerm d_x) 0 (by omega) (by omega)
      (by simpa using hfix)
    omega
  have hfst_x_succ : ∀ u : ℕ, u ≤ m - s →
      ((M_x.facePerm ^ (u + 1)) d_x).fst =
        some (c ⟨(p₁.val + u) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro u hu
    rw [harc_x u hu]
    by_cases hlt : u < m - s
    · rw [hfst₁_lt (s + u) (by omega)]
      congr 2
      exact Fin.ext (by dsimp only [s]; congr 1; omega)
    · have hueq : u = m - s := by omega
      subst hueq
      rw [show s + (m - s) + 1 = m + 1 by omega, hfst₁_m]
      congr 2
      apply Fin.ext
      dsimp only [s]
      have : p₁.val + (m - (p₁.val - p₀.val)) = p₀.val + m := by have := p₁.isLt; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt p₀.isLt]
  have hnd_x : (faceWalkList M_x d_x).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha0⟩ ⟨b, hb0⟩ heq
    dsimp only at heq
    have ha : a < m - s + 2 := by rw [length_faceWalkList, hmin_x] at ha0; exact ha0
    have hb : b < m - s + 2 := by rw [length_faceWalkList, hmin_x] at hb0; exact hb0
    rw [getElem_faceWalkList, getElem_faceWalkList] at heq
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ b' =>
        simp only [pow_zero, Perm.one_apply, hdx_fst, hfst_x_succ b' (by omega)] at heq
        cases heq
    | succ a' =>
      cases b with
      | zero =>
        simp only [pow_zero, Perm.one_apply, hdx_fst, hfst_x_succ a' (by omega)] at heq
        cases heq
      | succ b' =>
        rw [hfst_x_succ a' (by omega), hfst_x_succ b' (by omega)] at heq
        have hEq := hc_inj (Option.some.inj heq)
        have ha_d := SimpleGraph.cycDist_shift p₁ (k := a') (by omega)
        have hb_d := SimpleGraph.cycDist_shift p₁ (k := b') (by omega)
        rw [hEq] at ha_d
        exact Fin.ext (congrArg (· + 1) (ha_d.symm.trans hb_d))
  -- Graph isomorphism `isoG : G_x ≃g G`
  let g : Option ({v₀}ᶜ : Set V) → V
    | none => v₀
    | some w => w.val
  have hg_bij : Function.Bijective g :=
    ⟨fun a b hab ↦ by
      rcases a with _ | ⟨a, ha⟩ <;> rcases b with _ | ⟨b, hb⟩
      · rfl
      · exact (hb hab.symm).elim
      · exact (ha hab).elim
      · exact congrArg some (Subtype.ext hab),
     fun v ↦ by
      by_cases hv : v = v₀
      · exact ⟨none, hv.symm⟩
      · exact ⟨some ⟨v, hv⟩, rfl⟩⟩
  have hGx_char : ∀ u v : Option ({v₀}ᶜ : Set V),
      G_x.Adj u v ↔ G.Adj (g u) (g v) := by
    intro u v
    rw [hGx_adj u v, hd_x0_fst]
    rcases u with _ | w₁ <;> rcases v with _ | w₂
    · dsimp only [g]
      refine ⟨?_, fun h ↦ (G.loopless.irrefl _ h).elim⟩
      rintro (h | ⟨_, j, hj, heq⟩ | ⟨_, j, hj, heq⟩)
      · exact h.elim
      · rw [hfst₁_lt j (hS_x_range j hj).2] at heq; cases heq
      · rw [hfst₁_lt j (hS_x_range j hj).2] at heq; cases heq
    · dsimp only [g]
      constructor
      · rintro (h | ⟨_, j, hj, heq⟩ | ⟨hcon, _⟩)
        · change w₂ = c p₀ at h; rw [h]; exact hp₀_adj
        · rw [hfst₁_lt j (hS_x_range j hj).2] at heq
          rw [Option.some.inj heq]; exact (Finset.mem_filter.mp hj).2
        · cases hcon
      · intro hadj
        obtain ⟨i, hi⟩ := hnbr_on_c w₂ hadj
        have hiN : i ∈ N_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi]; exact hadj⟩
        have hmin_i : p₀.val ≤ i.val := Finset.min'_le N_idx i hiN
        by_cases hip : i = p₀
        · left; subst hip; exact hi.symm
        · right; left
          have hij_pos : 0 < i.val - p₀.val := by
            have hne_val : i.val ≠ p₀.val := fun h ↦ hip (Fin.ext h)
            omega
          have hij_lt : i.val - p₀.val < m := by have := i.isLt; omega
          have hsh : (⟨(p₀.val + (i.val - p₀.val)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i :=
            Fin.ext (by dsimp only; rw [Nat.add_sub_cancel' hmin_i, Nat.mod_eq_of_lt i.isLt])
          refine ⟨rfl, i.val - p₀.val, ?_, ?_⟩
          · simp only [S_x, Finset.mem_filter, Finset.mem_Ioo]
            exact ⟨⟨hij_pos, hij_lt⟩, by rw [hsh, hi]; exact hadj⟩
          · rw [hfst₁_lt (i.val - p₀.val) hij_lt, hsh, hi]
    · dsimp only [g]
      constructor
      · rintro (h | ⟨hcon, _⟩ | ⟨_, j, hj, heq⟩)
        · change w₁ = c p₀ at h; rw [h]; exact hp₀_adj.symm
        · cases hcon
        · rw [hfst₁_lt j (hS_x_range j hj).2] at heq
          rw [Option.some.inj heq]; exact (Finset.mem_filter.mp hj).2.symm
      · intro hadj
        obtain ⟨i, hi⟩ := hnbr_on_c w₁ hadj.symm
        have hiN : i ∈ N_idx :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi]; exact hadj.symm⟩
        have hmin_i : p₀.val ≤ i.val := Finset.min'_le N_idx i hiN
        by_cases hip : i = p₀
        · left; subst hip; exact hi.symm
        · right; right
          have hij_pos : 0 < i.val - p₀.val := by
            have hne_val : i.val ≠ p₀.val := fun h ↦ hip (Fin.ext h)
            omega
          have hij_lt : i.val - p₀.val < m := by have := i.isLt; omega
          have hsh : (⟨(p₀.val + (i.val - p₀.val)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i :=
            Fin.ext (by dsimp only; rw [Nat.add_sub_cancel' hmin_i, Nat.mod_eq_of_lt i.isLt])
          refine ⟨rfl, i.val - p₀.val, ?_, ?_⟩
          · simp only [S_x, Finset.mem_filter, Finset.mem_Ioo]
            exact ⟨⟨hij_pos, hij_lt⟩, by rw [hsh, hi]; exact hadj.symm⟩
          · rw [hfst₁_lt (i.val - p₀.val) hij_lt, hsh, hi]
    · dsimp only [g]
      exact ⟨fun h ↦ h.elim id fun h' ↦ h'.elim (fun hc ↦ nomatch hc.1)
        (fun hc ↦ nomatch hc.1), fun hadj ↦ Or.inl hadj⟩
  let isoG : G_x ≃g G :=
    { toEquiv := Equiv.ofBijective g hg_bij
      map_rel_iff' := fun {a b} ↦ (hGx_char a b).symm }
  let MG : PlanarMap G := M_x.ofIso isoG
  let d₁ : G.Dart := PlanarMap.dartEquivOfIso isoG d_x
  have hwalk_MG : faceWalkList MG d₁ = (faceWalkList M_x d_x).map isoG :=
    faceWalkList_ofIso isoG M_x d_x
  refine ⟨MG, d₁, ?_, ?_, ?_, ?_⟩
  · rw [hwalk_MG]; exact hnd_x.map isoG.injective
  · rw [hwalk_MG, List.length_map, length_faceWalkList, hmin_x]; omega
  · rw [hwalk_MG, List.mem_map]
    have h0_lt : 0 < (faceWalkList M_x d_x).length := by rw [length_faceWalkList, hmin_x]; omega
    refine ⟨none, ?_, rfl⟩
    have hget0 : (faceWalkList M_x d_x)[0]'h0_lt = none := by
      rw [getElem_faceWalkList, pow_zero, Perm.one_apply, hdx_fst]
    exact hget0 ▸ List.getElem_mem h0_lt
  · intro k hk_ord
    rw [hwalk_MG, List.mem_map]
    have hk_lt : k.val < m := hm_len ▸ k.isLt
    have hck_eq : ((faceWalkList M₀ d₀)[k.val]'k.isLt).val = (c ⟨k.val, hk_lt⟩).val := by
      simp only [c, getElem_faceWalkList]
    rw [hck_eq]
    refine ⟨some (c ⟨k.val, hk_lt⟩), ?_, rfl⟩
    rcases hk_ord with hq_le | hk0
    · let u := k.val - p₁.val
      have hu_le : u ≤ m - s := by dsimp only [u, s]; omega
      have hu1_lt : u + 1 < (faceWalkList M_x d_x).length := by
        rw [length_faceWalkList, hmin_x]; omega
      have hget_u : (faceWalkList M_x d_x)[u + 1]'hu1_lt = some (c ⟨k.val, hk_lt⟩) := by
        rw [getElem_faceWalkList, hfst_x_succ u hu_le]
        congr 2; apply Fin.ext; dsimp only [u]
        rw [Nat.add_sub_cancel' (hp₁_le_q.trans hq_le), Nat.mod_eq_of_lt hk_lt]
      exact hget_u ▸ List.getElem_mem hu1_lt
    · let u := m - p₁.val
      have : 1 ≤ p₁.val := by have : p₀.val < p₁.val := hp01_lt; omega
      have hu_le : u ≤ m - s := by dsimp only [u, s]; omega
      have hu1_lt : u + 1 < (faceWalkList M_x d_x).length := by
        rw [length_faceWalkList, hmin_x]; omega
      have hget_u : (faceWalkList M_x d_x)[u + 1]'hu1_lt = some (c ⟨k.val, hk_lt⟩) := by
        rw [getElem_faceWalkList, hfst_x_succ u hu_le]
        congr 2; apply Fin.ext; dsimp only [u]
        rw [Nat.add_sub_cancel' p₁.isLt.le, Nat.mod_self, hk0]
      exact hget_u ▸ List.getElem_mem hu1_lt

end StarInsertion

end PaperLib.Combinatorics.GraphMinor
