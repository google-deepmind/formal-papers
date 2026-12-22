/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompletePair.AuxiliaryGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.HoleIndices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.HoleMinusVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SubpathSlice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Tactic.TypeStar

/-!
# An odd hole in the auxiliary graph

An odd hole of length at least seven in the auxiliary graph uses the new vertex. Removing it gives
an odd path of `G` between `Y`-complete vertices with no `Y`-complete internal vertex. The
Roussel–Rubio lemma gives a leap in `Y`, and the second outcome follows.

## Main results

* `exists_path_of_odd_hole_auxGraph`: the second outcome

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-! ## Every old vertex of a hole of `G₀` lies in the kept set -/

/-- A vertex of `V` outside `W = V(P) ∪ X` is isolated in `G₀` (it has no `G₀`-neighbour at
all: `completePairAuxGraph_adj_inl` fails outside `W`, and `completePairAuxGraph_adj_inl_inr` needs
membership in
`X ∪ {pₙ} ⊆ W`), while a hole vertex is adjacent to its cyclic successor. -/
private theorem mem_cW_of_mem_hole {V : Type*} {G : SimpleGraph V} {p : List V} {X : Set V}
    {pn : V} {C : List (V ⊕ Unit)} (hC : IsHoleList (completePairAuxGraph G p X pn) C)
    (hpn : pn ∈ p) {z : V} (hz : (Sum.inl z : V ⊕ Unit) ∈ C) : z ∈ completePairKeptSet p X := by
  obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hz
  have h4 := hC.four_le_length
  have hpos : 0 < C.length := by omega
  have hj : (i + 1) % C.length < C.length := Nat.mod_lt _ hpos
  have hadj := (hC.adj_iff hi hj).mpr (Or.inl rfl)
  rw [hieq] at hadj
  obtain ⟨w, hw⟩ : ∃ w, ((C)[(i + 1) % C.length]'hj) = w := ⟨_, rfl⟩
  rw [hw] at hadj
  cases w with
  | inl b => exact mem_completePairKeptSet.mpr ((completePairAuxGraph_adj_inl z b).mp hadj).2.1
  | inr t =>
      rcases (completePairAuxGraph_adj_inl_inr z t).mp hadj with h | h
      · exact mem_completePairKeptSet.mpr (Or.inr h)
      · exact mem_completePairKeptSet.mpr (Or.inl (by rw [h]; exact hpn))

/-! ## The odd path `Q` -/

/-- An odd hole in the auxiliary graph must contain the adjoined vertex `Sum.inr ()`. -/
private theorem inr_mem_odd_hole_auxGraph {V : Type*} {G : SimpleGraph V} (hG : IsBerge G)
    {X : Set V} {p : List V} {pn : V}
    {C : List (V ⊕ Unit)} (hC : IsHoleList (completePairAuxGraph G p X pn) C)
    (hCodd : Odd C.length) : (Sum.inr () : V ⊕ Unit) ∈ C := by
  by_contra hy
  obtain ⟨C₀, hC₀, hC₀len⟩ := exists_eq_map_inl fun x hx hxe => hy (hxe ▸ hx)
  have hhole0 : IsHoleList (completePairRestrict G p X) C₀ :=
    (isHoleList_map_inl (completePairRestrict G p X) (completePairNewNeighbours X pn) C₀).mpr
      (hC₀ ▸ hC)
  have hev : Even C₀.length := hG.even_of_isHoleList (isHoleList_of_restrict hhole0)
  have hCodd' : Odd C.length := hCodd
  rw [Nat.even_iff] at hev; rw [Nat.odd_iff] at hCodd'; omega

/-- An odd hole `C` of the auxiliary graph passes through `y`, the neighbours of `y` on `C` are
`Y`-complete, and no other vertex of `C \ y` is. So there is an odd path `Q` in `G \ Y` of length
at least five, with both ends `Y`-complete and no internal vertex `Y`-complete. The ends of `Q`
lie in `X ∪ {pₙ}` and its interior in `V(P) \ {pₙ}`. -/
private theorem exists_odd_path {V : Type*} {G : SimpleGraph V} (hG : IsBerge G) {X : Set V}
    {p : List V} {pn : V} (hpn : pn ∈ p)
    {C : List (V ⊕ Unit)} (hC : IsHoleList (completePairAuxGraph G p X pn) C)
    (hCodd : Odd C.length) (hC7 : 7 ≤ C.length) :
    ∃ (Q : List V) (q₁ qm : V), IsPathFrom G Q q₁ qm ∧
      pathLength Q = C.length - 2 ∧
      (q₁ ∈ X ∨ q₁ = pn) ∧ (qm ∈ X ∨ qm = pn) ∧
      (∀ z ∈ Q, z ∈ completePairKeptSet p X) ∧
      (∀ z ∈ interior Q, z ∈ p ∧ z ≠ pn) := by
  classical
  have hC7' : 7 ≤ C.length := hC7
  obtain ⟨rr, hrr⟩ := exists_rotate_head (inr_mem_odd_hole_auxGraph hG hC hCodd)
  set D := C.rotate rr
  have hDhole : IsHoleList (completePairAuxGraph G p X pn) D := isHoleList_rotate hC rr
  have hDlen : D.length = C.length := List.length_rotate ..
  have hDpos : 0 < D.length := by omega
  have hD5 : 5 ≤ D.length := by omega
  have hy0 : D[0]'hDpos = Sum.inr () := hrr hDpos
  have htail : IsPathFrom (completePairAuxGraph G p X pn) D.tail (D[1]'(by omega))
      (D[D.length - 1]'(by omega)) := isPathFrom_tail_of_isHoleList hDhole hD5
  obtain ⟨Q, hQeq, hQlen0⟩ := exists_eq_map_inl fun x hx hxe =>
    ((hole_mem_tail_iff hDhole hD5 x).mp hx).2 (hxe.trans hy0.symm)
  have hQlen : Q.length = D.length - 1 := by rw [hQlen0, List.length_tail]
  have hheadmem : D[1]'(by omega) ∈ Q.map Sum.inl := hQeq ▸ List.mem_of_mem_head? htail.head?_eq
  have hlastmem : D[D.length - 1]'(by omega) ∈ Q.map Sum.inl :=
    hQeq ▸ List.mem_of_mem_getLast? htail.getLast?_eq
  obtain ⟨q₁, _, hq₁⟩ := List.mem_map.mp hheadmem
  obtain ⟨qm, _, hqm⟩ := List.mem_map.mp hlastmem
  have hQD : ∀ z ∈ Q, (Sum.inl z : V ⊕ Unit) ∈ D := fun z hz =>
    List.mem_of_mem_tail (hQeq ▸ List.mem_map.mpr ⟨z, hz, rfl⟩)
  have hQW : ∀ z ∈ Q, z ∈ completePairKeptSet p X := fun z hz =>
    mem_cW_of_mem_hole hC hpn (List.mem_rotate.mp (hQD z hz))
  have hQG : IsPathFrom G Q q₁ qm :=
    (isPathFrom_iff_of_subset (G := G) (W := completePairKeptSet p X) hQW).mp
      ((isPathFrom_map_inl (completePairRestrict G p X) (completePairNewNeighbours X pn)
        Q q₁ qm).mpr (by rw [hq₁, hqm, ← hQeq]; exact htail))
  have hq₁mem : q₁ ∈ X ∨ q₁ = pn := by
    have h := (hole_adj_head_iff hDhole hD5 (by omega : 1 < D.length)).mpr (Or.inl rfl)
    rw [hy0, ← hq₁] at h; exact (completePairAuxGraph_adj_inr_inl q₁ ()).mp h
  have hqmmem : qm ∈ X ∨ qm = pn := by
    have h := (hole_adj_head_iff hDhole hD5 (by omega : D.length - 1 < D.length)).mpr (Or.inr rfl)
    rw [hy0, ← hqm] at h; exact (completePairAuxGraph_adj_inr_inl qm ()).mp h
  have hint : ∀ z ∈ interior Q, z ∈ p ∧ z ≠ pn := by
    intro z hz
    have hzQ : z ∈ Q := interior_subset hz
    have hne := (mem_interior_iff_of_pathFrom hQG).mp hz
    have hnotXpn : ¬ (z ∈ X ∨ z = pn) := by
      intro hcon
      have hadjz : (completePairAuxGraph G p X pn).Adj (Sum.inr () : V ⊕ Unit) (Sum.inl z) :=
        (completePairAuxGraph_adj_inr_inl z ()).mpr hcon
      obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem (hQD z hzQ)
      rw [← hy0, ← hieq] at hadjz
      rcases (hole_adj_head_iff hDhole hD5 hi).mp hadjz with h1 | h1
      · exact hne.2.1 (Sum.inl_injective (by
          rw [hq₁, ← hieq]; exact getElem_eq_of_index_eq D h1 hi (by omega)))
      · exact hne.2.2 (Sum.inl_injective (by
          rw [hqm, ← hieq]; exact getElem_eq_of_index_eq D h1 hi (by omega)))
    exact ⟨(mem_completePairKeptSet.mp (hQW z hzQ)).resolve_right (fun h => hnotXpn (Or.inl h)),
      fun hcon => hnotXpn (Or.inr hcon)⟩
  exact ⟨Q, q₁, qm, hQG, by simp only [pathLength]; omega, hq₁mem, hqmmem, hQW, hint⟩

/-! ## The odd hole case -/

/-- A leap `(y₁, y₂)` in `Y` for a path `Q` off `Y` yields an induced path
`y₁ :: (interior Q ++ [y₂])`. -/
private theorem isPathFrom_of_leap {V : Type*} {G : SimpleGraph V} {Y : Set V}
    {Q : List V} {y₁ y₂ : V} (hQl : IsPathList G Q) (hQ3 : 3 ≤ Q.length)
    (hQY : ∀ z ∈ Q, z ∉ Y) (hy₁Y : y₁ ∈ Y) (hy₂Y : y₂ ∈ Y)
    (hleap : IsLeapForPath G Q y₁ y₂) :
    IsPathFrom G (y₁ :: (interior Q ++ [y₂])) y₁ y₂ := by
  obtain ⟨-, -, hy12ne, hy12nadj, hAd, hBd⟩ := hleap
  refine isPathFrom_cons_concat (isPathFrom_interior hQl hQ3)
    ((hAd 1 (by omega)).mpr (Or.inr (Or.inl rfl)))
    ((hBd (Q.length - 2) (by omega)).mpr (Or.inr (Or.inl rfl)))
    hy12nadj hy12ne (fun h => hQY y₁ (interior_subset h) hy₁Y)
    (fun h => hQY y₂ (interior_subset h) hy₂Y) ?_ ?_
  · intro x hx hxne hadj
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := exists_getElem_of_mem_interior hQl hx
    have hcase := (hAd k hk).mp hadj
    exact hxne (getElem_eq_of_index_eq Q (by omega) hk (by omega))
  · intro x hx hxne hadj
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := exists_getElem_of_mem_interior hQl hx
    have hcase := (hBd k hk).mp hadj
    exact hxne (getElem_eq_of_index_eq Q (by omega) hk (by omega))

/-- In a Berge graph, a `Y`-complete vertex `pn ∉ Y` outside `interior Q` has a neighbour in
`interior Q` whenever `y₁ :: (interior Q ++ [y₂])` is an odd path of length at least five with
`y₁, y₂ ∈ Y`. -/
private theorem exists_adj_interior_of_odd_leap_path {V : Type*} {G : SimpleGraph V}
    (hG : IsBerge G) {Y : Set V} {Q : List V} {y₁ y₂ pn : V}
    (hQY : ∀ z ∈ Q, z ∉ Y) (hy₁Y : y₁ ∈ Y) (hy₂Y : y₂ ∈ Y)
    (hpnY : VertexComplete G pn Y) (hpnnY : pn ∉ Y)
    (hQint_ne : ∀ z ∈ interior Q, z ≠ pn)
    (hR : IsPathFrom G (y₁ :: (interior Q ++ [y₂])) y₁ y₂)
    (hMlen4 : 4 ≤ (interior Q).length) (hLeven : (interior Q).length % 2 = 0) :
    ∃ w ∈ interior Q, G.Adj pn w := by
  by_contra hcon; push Not at hcon
  have hdisj : ∀ x ∈ y₁ :: (interior Q ++ [y₂]), x ∉ ([pn] : List V) := by
    intro x hx hxpn
    have hxe : x = pn := List.mem_singleton.mp hxpn
    rcases mem_cons_append_singleton.mp hx with rfl | h | rfl
    · exact hpnnY (hxe ▸ hy₁Y)
    · exact hQint_ne x h hxe
    · exact hpnnY (hxe ▸ hy₂Y)
  have hcross : ∀ x ∈ y₁ :: (interior Q ++ [y₂]), ∀ z ∈ ([pn] : List V),
      G.Adj x z ↔ (x = y₂ ∧ z = pn) ∨ (x = y₁ ∧ z = pn) := by
    intro x hx z hz
    rw [List.mem_singleton.mp hz]
    rcases mem_cons_append_singleton.mp hx with h | h | h
    · rw [h]; exact iff_of_true (hpnY y₁ hy₁Y).symm (Or.inr ⟨rfl, rfl⟩)
    · refine iff_of_false (fun hadj => hcon x h hadj.symm) ?_
      rintro (⟨he, -⟩ | ⟨he, -⟩)
      · exact hQY x (interior_subset h) (he ▸ hy₂Y)
      · exact hQY x (interior_subset h) (he ▸ hy₁Y)
    · rw [h]; exact iff_of_true (hpnY y₂ hy₂Y).symm (Or.inl ⟨rfl, rfl⟩)
  have hhole := glue_hole hR ⟨isPathList_singleton G pn, rfl, rfl⟩ hdisj hcross
    (by simp only [List.length_cons, List.length_append, List.length_nil]; omega)
  have hev : Even ((y₁ :: (interior Q ++ [y₂])) ++ [pn]).length := hG.even_of_isHoleList hhole
  rw [Nat.even_iff] at hev
  simp only [List.length_append, List.length_cons, List.length_nil] at hev
  omega

/-- If `interior Q` is a slice of `p` starting at index `r ≥ 2`, then `p₁` has no neighbour in
`interior Q` and `R = y₁ :: (interior Q ++ [y₂])` has no `X`-complete edge, contradicting the
existence of an interior neighbour of `p₁`. -/
private theorem false_of_leap_slice_ge_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsBerge G) {X Y : Set V} (hXY : Disjoint X Y) (hXa : AnticonnectedSet G X)
    (hcompl : G.IsCompleteBetween X Y) {p Q : List V} {p₁ y₁ y₂ : V}
    (hp : IsPathList G p) (hpX : ∀ w ∈ p, w ∉ X) (hplen5 : 5 ≤ p.length)
    (hhead : p.head? = some p₁) (hXuniq : ∀ w ∈ p, VertexComplete G w X ↔ w = p₁)
    (hQint : ∀ z ∈ interior Q, z ∈ p)
    (hy₁Y : y₁ ∈ Y) (hy₂Y : y₂ ∈ Y) (hy12nadj : ¬ G.Adj y₁ y₂)
    (hR : IsPathFrom G (y₁ :: (interior Q ++ [y₂])) y₁ y₂) (hLeven : (interior Q).length % 2 = 0)
    {r : ℕ} (hr2 : 2 ≤ r)
    (hrmem : ∀ z : V, z ∈ interior Q ↔
      ∃ (k : ℕ) (hk : k < p.length), r ≤ k ∧ k < r + (interior Q).length ∧ p[k]'hk = z) :
    False := by
  have hp0 : p[0]'(by omega) = p₁ := getElem_zero_of_head? hhead (by omega)
  have hYnX : ∀ y ∈ Y, y ∉ X := fun y hy hc => (Set.disjoint_left.mp hXY) hc hy
  have hp₁notM : p₁ ∉ interior Q := fun hcon => by
    obtain ⟨k, hk, hk1, _, hkeq⟩ := (hrmem p₁).mp hcon
    have := hp.nodup.getElem_inj_iff.mp (hkeq.trans hp0.symm); omega
  have hp1notM : p[1]'(by omega) ∉ interior Q := fun hcon => by
    obtain ⟨k, hk, hk1, _, hkeq⟩ := (hrmem _).mp hcon
    have := hp.nodup.getElem_inj_iff.mp hkeq; omega
  have hp₁nonbr : ∀ z ∈ interior Q, ¬ G.Adj p₁ z := by
    intro z hz hadj
    obtain ⟨kz, hkz, hkzeq⟩ := List.getElem_of_mem (hQint z hz)
    have hcase := (hp.adj_iff (i := 0) (j := kz) (by omega) hkz).mp (by rw [hp0, hkzeq]; exact hadj)
    exact hp1notM (by
        rw [(getElem_eq_of_index_eq p (by omega) (by omega) hkz).trans hkzeq]; exact hz)
  have hRnotX : ∀ z ∈ y₁ :: (interior Q ++ [y₂]), z ∉ X := fun z hz => by
    rcases mem_cons_append_singleton.mp hz with h | h | h
    · exact h ▸ hYnX y₁ hy₁Y
    · exact hpX z (hQint z h)
    · exact h ▸ hYnX y₂ hy₂Y
  have hRoddp : Odd (pathLength (y₁ :: (interior Q ++ [y₂]))) := by
    rw [pathLength_cons_append_singleton, Nat.odd_iff]; omega
  have hnoedgeR : ¬ ∃ u ∈ y₁ :: (interior Q ++ [y₂]),
      ∃ v ∈ y₁ :: (interior Q ++ [y₂]), EdgeComplete G X u v := by
    rintro ⟨u, hu, v, hv, hadjuv, huc, hvc⟩
    have hclass : ∀ z ∈ y₁ :: (interior Q ++ [y₂]), VertexComplete G z X → z = y₁ ∨ z = y₂ := by
      intro z hz hzc
      rcases mem_cons_append_singleton.mp hz with rfl | h | rfl
      · exact Or.inl rfl
      · exact absurd ((hXuniq z (hQint z h)).mp hzc ▸ h) hp₁notM
      · exact Or.inr rfl
    rcases hclass u hu huc with rfl | rfl <;> rcases hclass v hv hvc with rfl | rfl
    · exact G.irrefl hadjuv
    · exact hy12nadj hadjuv
    · exact hy12nadj hadjuv.symm
    · exact G.irrefl hadjuv
  obtain ⟨z, hz, hadjz⟩ := exists_interior_adj_of_vertexComplete G hG X hXa
    (y₁ :: (interior Q ++ [y₂])) y₁ y₂ hR hRnotX hRoddp
    (fun x hx => (hcompl hx hy₁Y).symm) (fun x hx => (hcompl hx hy₂Y).symm) hnoedgeR
    p₁ ((hXuniq p₁ (List.mem_of_mem_head? hhead)).mpr rfl)
  rw [show interior (y₁ :: (interior Q ++ [y₂])) = interior Q by simp [interior]] at hz
  exact hp₁nonbr z hz hadjz

/-- Let `G` be Berge, let `X` and `Y` be disjoint nonempty anticonnected sets complete to each
other, and let `P = p₁-⋯-pₙ` be a path off `X ∪ Y` of even length, such that `p₁` is the only
`X`-complete vertex of `P` and `pₙ` is the only `Y`-complete vertex of `P`. If `P` has length at
least four and the auxiliary graph has an odd hole of length at least seven, then there are
nonadjacent `y₁, y₂ ∈ Y` such that `y₁-p₁-⋯-pₙ₋₁-y₂` is a path. -/
theorem exists_path_of_odd_hole_auxGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G) {X Y : Set V}
    (hXY : Disjoint X Y) (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    {p : List V} {p₁ pn : V} (hp : IsPathList G p) (hpXY : ∀ w ∈ p, w ∉ X ∪ Y)
    (heven : Even (pathLength p)) (h4 : 4 ≤ pathLength p)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pn)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ w = p₁))
    (hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ w = pn))
    {C : List (V ⊕ Unit)} (hC : IsHoleList (completePairAuxGraph G p X pn) C)
    (hCodd : Odd C.length) (hC7 : 7 ≤ C.length) :
    ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, ¬ G.Adj y₁ y₂ ∧ IsPathList G (y₁ :: (p.dropLast ++ [y₂])) := by
  classical
  have hC7' : 7 ≤ C.length := hC7
  have hCoddm : C.length % 2 = 1 := Nat.odd_iff.mp hCodd
  have hplen : p.length = pathLength p + 1 := length_eq_pathLength_add_one hp
  have hplen5 : 5 ≤ p.length := by omega
  have hpevenm : pathLength p % 2 = 0 := Nat.even_iff.mp heven
  have hpnmem : pn ∈ p := List.mem_of_mem_getLast? hlast
  have hplast : p[p.length - 1]'(by omega) = pn := getElem_last_of_getLast? hlast (by omega)
  have hpX : ∀ w ∈ p, w ∉ X := fun w hw hc => hpXY w hw (Or.inl hc)
  have hpY : ∀ w ∈ p, w ∉ Y := fun w hw hc => hpXY w hw (Or.inr hc)
  have hpnY : VertexComplete G pn Y := (hYuniq pn hpnmem).mpr rfl
  obtain ⟨Q, q₁, qm, hQG, hQpl, hq₁mem, hqmmem, hQW, hQint⟩ :=
    exists_odd_path hG hpnmem hC hCodd hC7
  have hQl : IsPathList G Q := hQG.isPathList
  have hQlen : Q.length = pathLength Q + 1 := length_eq_pathLength_add_one hQl
  have hQY : ∀ z ∈ Q, z ∉ Y := fun z hz =>
    (mem_completePairKeptSet.mp (hQW z hz)).elim (hpY z)
      (fun h hc => (Set.disjoint_left.mp hXY) h hc)
  have hq₁c : VertexComplete G q₁ Y := hq₁mem.elim (fun h => hcompl h) (fun h => h ▸ hpnY)
  have hqmc : VertexComplete G qm Y := hqmmem.elim (fun h => hcompl h) (fun h => h ▸ hpnY)
  rcases completeEdge_or_leap_or_short_antipath G hG Y hYa Q q₁ qm hQG hQY
      (Nat.odd_iff.mpr (by omega)) hq₁c hqmc with
    hc1 | ⟨-, y₁, hy₁Y, y₂, hy₂Y, hleap⟩ | ⟨hc3, -⟩
  · exfalso
    obtain ⟨u, hu, v, hv, hadjuv, huc, hvc⟩ := hc1
    have hclass : ∀ w ∈ Q, VertexComplete G w Y → w = q₁ ∨ w = qm := fun w hw hwc => by
      by_contra hcon; push Not at hcon
      obtain ⟨hwp, hwn⟩ := hQint w ((mem_interior_iff_of_pathFrom hQG).mpr ⟨hw, hcon.1, hcon.2⟩)
      exact hwn ((hYuniq w hwp).mp hwc)
    have hends : ¬ G.Adj q₁ qm := by
      rw [← getElem_zero_of_head? hQG.head?_eq (by omega),
        ← getElem_last_of_getLast? hQG.getLast?_eq (by omega)]
      exact path_ends_not_adj hQl (by omega)
    rcases hclass u hu huc with rfl | rfl <;> rcases hclass v hv hvc with rfl | rfl
    · exact G.irrefl hadjuv
    · exact hends hadjuv
    · exact hends hadjuv.symm
    · exact G.irrefl hadjuv
  · have hR := isPathFrom_of_leap hQl (by omega) hQY hy₁Y hy₂Y hleap
    obtain ⟨-, -, -, hy12nadj, -, -⟩ := hleap
    have hMlen : (interior Q).length = Q.length - 2 := length_interior Q
    obtain ⟨w, hwM, hadjpnw⟩ := exists_adj_interior_of_odd_leap_path hG hQY hy₁Y hy₂Y hpnY
      (hpY pn hpnmem) (fun z hz => (hQint z hz).2) hR (by omega) (by omega)
    obtain ⟨kw, hkw, hkweq⟩ := List.getElem_of_mem (hQint w hwM).1
    have hkwval : kw = p.length - 2 := by
      have := (hp.adj_iff (i := p.length - 1) (j := kw) (by omega) hkw).mp
        (by rw [hplast, hkweq]; exact hadjpnw)
      omega
    have hpn2M : p[p.length - 2]'(by omega) ∈ interior Q := by
      rw [(getElem_eq_of_index_eq p hkwval.symm (by omega) hkw).trans hkweq]; exact hwM
    obtain ⟨r, hrle, hrmem, hror⟩ :=
      exists_index_of_subpath hp (isPathFrom_interior hQl (by omega)).isPathList
        (fun z hz => (hQint z hz).1)
    have hslice1 : r ≤ p.length - 2 ∧ p.length - 2 < r + (interior Q).length := by
      obtain ⟨k, hk, hk1, hk2, hkeq⟩ := (hrmem _).mp hpn2M
      have := hp.nodup.getElem_inj_iff.mp hkeq; omega
    have hslice2 : ¬ (r ≤ p.length - 1 ∧ p.length - 1 < r + (interior Q).length) := by
      rintro ⟨ha, hb⟩
      exact (hQint pn ((hrmem pn).mpr ⟨p.length - 1, by omega, ha, hb, hplast⟩)).2 rfl
    by_cases hr0 : r = 0
    · subst hr0
      have hLeq : (interior Q).length = p.length - 1 := by omega
      have hslice : (p.drop 0).take (interior Q).length = p.dropLast := by
        rw [List.drop_zero, hLeq, ← List.dropLast_eq_take]
      rcases hror with he | he
      · rw [hslice] at he; exact ⟨y₁, hy₁Y, y₂, hy₂Y, hy12nadj, he ▸ hR.isPathList⟩
      · rw [hslice] at he
        have hrev := isPathList_reverse hR.isPathList
        have heq2 : (y₁ :: (interior Q ++ [y₂])).reverse =
            y₂ :: ((interior Q).reverse ++ [y₁]) := by simp
        rw [heq2] at hrev
        exact ⟨y₂, hy₂Y, y₁, hy₁Y, fun h => hy12nadj h.symm, he ▸ hrev⟩
    · exact (false_of_leap_slice_ge_two hG hXY hXa hcompl hp hpX hplen5 hhead hXuniq
        (fun z hz => (hQint z hz).1) hy₁Y hy₂Y hy12nadj hR (by omega) (by omega) hrmem).elim
  · exact absurd hc3 (by omega)

end PaperLib.PerfectGraph
