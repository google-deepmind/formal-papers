/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.SingleVertex.CompleteWindow
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.BalancedOfVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompletePair.PathsOrAntipaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.SingleVertex.WindowPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.SingleVertex.Windows
import Mathlib.Tactic.TypeStar

/-!
# A vertex complete to `X`

Let `G` be in `F₇`, and let `(X, Y, P)` be an optimal pseudowheel, where `P` runs from `p₁` to `pₙ`.
Let `v` be a vertex outside `X ∪ Y` and `P` that is not `Y`-complete. This file proves that if `v`
is also `X`-complete, then it has a covering subpath.

## Main results

* `vertexHasCoveringSubpath_of_xComplete`: the `X`-complete case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section
namespace PaperLib.PerfectGraph
open PaperLib.SimpleGraph (IsBerge)
variable {V : Type*}

/-- The first neighbour `P[h]` of an `X`-complete vertex `v` (not adjacent to `p₁`) must have odd
index `h`, because otherwise `P.take (h + 1) ++ [v]` is an odd path with `X`-complete ends and no
other `X`-complete vertex, contradicting `complete_edge_or_short_of_odd_path`. -/
private theorem odd_first_nbr_of_xComplete [Finite V] {G : SimpleGraph V} (hF5 : InF5 G)
    {X : Set V} {P : List V} {p₁ pₙ v : V}
    (hXanti : AnticonnectedSet G X) (hP : IsPathList G P) (hlast : P.getLast? = some pₙ)
    (hXuniq : ∀ w ∈ P, VertexComplete G w X ↔ w = p₁ ∨ w = pₙ)
    (hvX : VertexComplete G v X) (hv0 : ¬ G.Adj v p₁) {h : ℕ} (hh : h < P.length)
    (hhlast : h + 1 < P.length - 1)
    (hLVfrom : IsPathFrom G (P.take (h + 1) ++ [v]) p₁ v)
    (hLVlen : pathLength (P.take (h + 1) ++ [v]) = h + 1)
    (hLmem : ∀ x : V, x ∈ P.take (h + 1) ↔ ∃ (t : ℕ) (ht : t < P.length), t ≤ h ∧ P[t]'ht = x)
    (hLVoutX : ∀ x ∈ P.take (h + 1) ++ [v], x ∉ X)
    (hLVX : ∀ x ∈ P.take (h + 1) ++ [v], VertexComplete G x X ↔ (x = p₁ ∨ x = v)) : Odd h := by
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hF5
  have hnlt : P.length - 1 < P.length := by omega
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast (by omega)
  let LV : List V := P.take (h + 1) ++ [v]
  refine Nat.not_even_iff_odd.mp fun hheven => ?_
  obtain ⟨m, hm⟩ := hheven
  have hLVodd : Odd (pathLength LV) := ⟨m, by rw [hLVlen]; omega⟩
  have hnoedge : ¬ ∃ u ∈ LV, ∃ w ∈ LV, EdgeComplete G X u w := by
    rintro ⟨u, hu, w, hw, huw, huX, hwX⟩
    rcases (hLVX u hu).mp huX with rfl | rfl <;> rcases (hLVX w hw).mp hwX with rfl | rfl
    · exact G.irrefl huw
    · exact hv0 huw.symm
    · exact hv0 huw
    · exact G.irrefl huw
  rcases complete_edge_or_short_of_odd_path G hF5 LV p₁ v hLVfrom hLVodd X
      (fun x hx hmem => hLVoutX x hmem hx) hXanti
      ((hLVX p₁ (List.mem_of_mem_head? hLVfrom.2.1)).mpr (Or.inl rfl)) hvX with
      hedge | ⟨hlen3, -⟩
  · exact hnoedge hedge
  · have hpₙX : VertexComplete G pₙ X :=
      (hXuniq pₙ (List.mem_of_mem_getLast? hlast)).mpr (Or.inr rfl)
    obtain ⟨w, hwint, hpnw⟩ := exists_interior_adj_of_vertexComplete G hBerge X hXanti LV p₁ v
      hLVfrom hLVoutX hLVodd
      ((hLVX p₁ (List.mem_of_mem_head? hLVfrom.2.1)).mpr (Or.inl rfl)) hvX hnoedge pₙ hpₙX
    have hwLV := (mem_interior_iff_of_pathFrom hLVfrom).mp hwint
    rcases List.mem_append.mp hwLV.1 with hwL | hwv
    · obtain ⟨t, ht, hth, rfl⟩ := (hLmem w).mp hwL
      rw [← hpn] at hpnw; exact path_not_adj_of_gap hP hnlt ht (by omega) (by omega) hpnw
    · exact hwLV.2.2 (List.mem_singleton.mp hwv)

/-- For the first neighbour `P[h]` of `v` on `P` (with `h > 0`, `h < j`), the index `h` is odd,
no vertex `P[t]` with `1 ≤ t ≤ h` is `Y`-complete, and `h < i`. -/
private theorem xComplete_first_nbr_odd_and_before_Y [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {X Y : Set V} {P : List V} {p₁ pₙ v : V} (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P) (hvY : ¬ VertexComplete G v Y)
    (hvX : VertexComplete G v X) (hv0 : ¬ G.Adj v p₁)
    (hP : IsPathList G P) (hlen7 : 7 ≤ P.length)
    (houtU : ∀ w ∈ P, w ∉ X ∪ Y) (hXuniq : ∀ w ∈ P, VertexComplete G w X ↔ w = p₁ ∨ w = pₙ)
    (hp₁Y : VertexComplete G p₁ Y) (hP1Y : ∀ h1 : 1 < P.length, ¬ VertexComplete G (P[1]'h1) Y)
    {i j h : ℕ} (hi : i < P.length) (hj : j < P.length) (h1i : 1 ≤ i) (hh : h < P.length)
    (hhpos : 0 < h) (hhj : h < j) (hYi : VertexComplete G (P[i]'hi) Y)
    (hYj : VertexComplete G (P[j]'hj) Y) (hvh : G.Adj v (P[h]'hh))
    (hminh : ∀ (t : ℕ) (ht : t < P.length), G.Adj v (P[t]'ht) → h ≤ t) :
    Odd h ∧ (∀ (t : ℕ) (ht : t < P.length), 1 ≤ t → t ≤ h → ¬ VertexComplete G (P[t]'ht) Y) ∧
      h < i := by
  classical
  have ⟨⟨hF5, _⟩, _⟩ := hG
  obtain ⟨hXY, hXne, hYne, hXanti, hYanti, hcompl⟩ := hopt.1.1
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have hnd : P.Nodup := hP.nodup
  let L : List V := P.take (h + 1)
  have hLfrom : IsPathFrom G L p₁ (P[h]'hh) := by
    have hs := isPathFrom_slice hP hhpos hh; rw [hp0] at hs; simpa [L] using hs
  have hLmem : ∀ x : V, x ∈ L ↔ ∃ (t : ℕ) (ht : t < P.length), t ≤ h ∧ P[t]'ht = x := fun x => by
    constructor
    · intro hx
      obtain ⟨t, ht, heq⟩ := List.getElem_of_mem hx
      have ht' := ht; simp only [L, List.length_take, lt_min_iff] at ht'
      exact ⟨t, ht'.2, by omega, by simpa [L] using heq⟩
    · rintro ⟨t, ht, hth, rfl⟩
      have htL : t < L.length := by rw [List.length_take]; omega
      exact (by simp [L] : L[t]'htL = P[t]'ht) ▸ List.getElem_mem htL
  have hvL : v ∉ L := fun hv => by
    obtain ⟨t, ht, -, heq⟩ := (hLmem v).mp hv; exact hvP (heq ▸ List.getElem_mem ht)
  have hLother : ∀ x ∈ L, x ≠ P[h]'hh → ¬ G.Adj v x := fun x hx hxne hadj => by
    obtain ⟨t, ht, hth, rfl⟩ := (hLmem x).mp hx
    have := hminh t ht hadj
    exact hxne (by congr 1; omega)
  let LV : List V := L ++ [v]
  have hLVfrom : IsPathFrom G LV p₁ v := isPathFrom_concat hLfrom hvh hvL hLother
  have hLVlen : pathLength LV = h + 1 := by
    rw [pathLength.eq_1]
    simp only [LV, L, List.length_append, List.length_take, List.length_singleton]
    omega
  have hLVout : ∀ x ∈ LV, x ∉ X ∧ x ∉ Y := fun x hx => by
    rcases List.mem_append.mp hx with hxL | hxv
    · obtain ⟨t, ht, -, rfl⟩ := (hLmem x).mp hxL
      exact ⟨fun hx' => houtU _ (List.getElem_mem ht) (Or.inl hx'),
        fun hy' => houtU _ (List.getElem_mem ht) (Or.inr hy')⟩
    · rw [List.mem_singleton.mp hxv]
      exact ⟨fun hx' => hvXY (Or.inl hx'), fun hy' => hvXY (Or.inr hy')⟩
  have hLVX : ∀ x ∈ LV, VertexComplete G x X ↔ (x = p₁ ∨ x = v) := fun x hx => by
    rcases List.mem_append.mp hx with hxL | hxv
    · obtain ⟨t, ht, hth, rfl⟩ := (hLmem x).mp hxL
      refine ⟨fun htX => ?_, fun hor => hor.elim (fun hp => (hXuniq _ (List.getElem_mem ht)).mpr
        (Or.inl hp)) (fun hv' => (hvP (hv' ▸ List.getElem_mem ht)).elim)⟩
      rcases (hXuniq _ (List.getElem_mem ht)).mp htX with hp | hn
      · exact Or.inl hp
      · rw [← hpn] at hn; have := hnd.getElem_inj_iff.mp hn; omega
    · rw [List.mem_singleton.mp hxv]; exact ⟨fun _ => Or.inr rfl, fun _ => hvX⟩
  have hjlast : j < P.length - 1 := by
    obtain ⟨-, -, -, -, -, -, hpₙY, -, -⟩ :=
      pseudowheel_basic_facts G hG X Y P p₁ pₙ hopt.1 hhead hlast
    by_contra hc; exact hpₙY (hpn ▸ (by simpa [show j = P.length - 1 by omega] using hYj))
  have hhodd : Odd h := odd_first_nbr_of_xComplete hF5 hXanti hP hlast hXuniq hvX hv0 hh
    (by omega) hLVfrom hLVlen hLmem (fun x hx => (hLVout x hx).1) hLVX
  have hnoLeftY : ∀ (t : ℕ) (ht : t < P.length), 1 ≤ t → t ≤ h →
      ¬ VertexComplete G (P[t]'ht) Y := fun t ht ht1 hth htY => by
    have htne1 : t ≠ 1 := fun he => hP1Y (he ▸ ht) (he ▸ htY)
    have hh3 : 3 ≤ h := by obtain ⟨m, hm⟩ := hhodd; omega
    have hLV1lt : 1 < LV.length := by rw [length_eq_pathLength_add_one hLVfrom.1, hLVlen]; omega
    have hLV1 : LV[1]'hLV1lt = P[1]'(by omega) := by
      have h1L : 1 < L.length := by rw [List.length_take]; omega
      rw [List.getElem_append_left h1L]; simp [L]
    have hLVtail : LV.tail.head? = some (P[1]'(by omega)) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [List.length_tail]; omega)]
      simp [hLV1]
    have htLV : P[t]'ht ∈ LV := List.mem_append_left _ ((hLmem _).mpr ⟨t, ht, hth, rfl⟩)
    have htnep₁ : P[t]'ht ≠ p₁ := by rw [← hp0]; exact path_ne_of_ne_index hP ht h0lt (by omega)
    have hpwLV : IsPseudowheel G X Y LV :=
      isPseudowheel_mk hXY hXne hYne hXanti hYanti hcompl hLVfrom hLVtail hLVout
        (by rw [length_eq_pathLength_add_one hLVfrom.1, hLVlen]; omega)
        hLVX hp₁Y ⟨P[t]'ht, htLV, htnep₁, htY⟩ (hP1Y (by omega)) hvY
    have hsubset : {x : V | x ∈ LV ∧ VertexComplete G x Y} ⊆
        {x : V | x ∈ P ∧ VertexComplete G x Y} := by
      rintro x ⟨hx, hxY⟩
      rcases List.mem_append.mp hx with hxL | hxv
      · obtain ⟨s, hs, -, rfl⟩ := (hLmem x).mp hxL; exact ⟨List.getElem_mem hs, hxY⟩
      · exact absurd (List.mem_singleton.mp hxv ▸ hxY) hvY
    have hjNot : P[j]'hj ∉ {x : V | x ∈ LV ∧ VertexComplete G x Y} := by
      rintro ⟨hjLV, -⟩
      rcases List.mem_append.mp hjLV with hjL | hjv
      · obtain ⟨s, hs, hsh, heq⟩ := (hLmem _).mp hjL; have := hnd.getElem_inj_iff.mp heq; omega
      · exact hvP (List.mem_singleton.mp hjv ▸ List.getElem_mem hj)
    exact hopt.2.1 ⟨X, Y, LV, hpwLV, Set.ncard_lt_ncard
      ((Set.ssubset_iff_of_subset hsubset).mpr ⟨P[j]'hj, ⟨List.getElem_mem hj, hYj⟩, hjNot⟩)
      (Set.toFinite _)⟩
  exact ⟨hhodd, hnoLeftY, by by_contra hc; exact hnoLeftY i hi h1i (by omega) hYi⟩

/-- The path `Q` from `v` into `P[i+1 .. j-1]` ending at a unique `Y`-complete vertex `q` has
odd length. -/
private theorem xComplete_path_Q_odd [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {X Y : Set V} {P Q : List V} {p₁ pₙ v q : V}
    (hXY : Disjoint X Y) (hXanti : AnticonnectedSet G X) (hYanti : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y) (hP : IsPathList G P) (hlen7 : 7 ≤ P.length)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (houtU : ∀ w ∈ P, w ∉ X ∪ Y) (hXuniq : ∀ w ∈ P, VertexComplete G w X ↔ w = p₁ ∨ w = pₙ)
    (hp₁Y : VertexComplete G p₁ Y) (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P)
    (hvX : VertexComplete G v X) (hv0 : ¬ G.Adj v p₁)
    {i j : ℕ} (h1i : 1 ≤ i) (hjlast : j < P.length - 1)
    (hQ : IsPathFrom G Q v q) (hQlen1 : 1 ≤ pathLength Q)
    (hQY : ∀ w ∈ Q, VertexComplete G w Y ↔ w = q)
    (hQsub : ∀ w ∈ Q, w ≠ v → ∃ (t : ℕ) (ht : t < P.length), i < t ∧ t < j ∧ P[t]'ht = w) :
    Odd (pathLength Q) := by
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have hnd : P.Nodup := hP.nodup
  have hQout : ∀ x ∈ Q, x ∉ X ∧ x ∉ Y := fun x hx => by
    rcases eq_or_ne x v with rfl | hxv
    · exact ⟨fun h => hvXY (Or.inl h), fun h => hvXY (Or.inr h)⟩
    · obtain ⟨t, ht, -, -, rfl⟩ := hQsub x hx hxv
      exact ⟨fun h => houtU _ (List.getElem_mem ht) (Or.inl h),
        fun h => houtU _ (List.getElem_mem ht) (Or.inr h)⟩
  have hQX : ∀ x ∈ Q, VertexComplete G x X ↔ x = v := fun x hx => by
    refine ⟨fun hxX => ?_, by rintro rfl; exact hvX⟩
    by_contra hxv
    obtain ⟨t, ht, hit, htj, rfl⟩ := hQsub x hx hxv
    rcases (hXuniq _ (List.getElem_mem ht)).mp hxX with hp | hn
    · rw [← hp0] at hp; have := hnd.getElem_inj_iff.mp hp; omega
    · rw [← hpn] at hn; have := hnd.getElem_inj_iff.mp hn; omega
  have hp1NotQ : p₁ ∉ Q := fun hpQ => by
    rcases eq_or_ne p₁ v with he | hne
    · exact hvP (he ▸ List.mem_of_mem_head? hhead)
    · obtain ⟨t, ht, hit, -, heqt⟩ := hQsub p₁ hpQ hne
      rw [← hp0] at heqt; have := hnd.getElem_inj_iff.mp heqt; omega
  have hp1AntiQ : ∀ x ∈ Q, ¬ G.Adj p₁ x := fun x hx => by
    rcases eq_or_ne x v with rfl | hxv
    · exact fun h => hv0 h.symm
    · obtain ⟨t, ht, hit, -, rfl⟩ := hQsub x hx hxv
      rw [← hp0]; exact path_not_adj_of_gap hP h0lt ht (by omega) (by omega)
  have hp1X : VertexComplete G p₁ X := (hXuniq p₁ (List.mem_of_mem_head? hhead)).mpr (Or.inl rfl)
  have hbalX : Balanced G ({x : V | x ∈ Q} \ {v}) X :=
    balanced_of_complete_anticomplete_vertex G hBerge _ X p₁
      (fun h => h.elim (fun hpA => hp1NotQ hpA.1)
        (fun hpX => houtU p₁ (List.mem_of_mem_head? hhead) (Or.inl hpX)))
      hp1X (fun x hxA => hp1AntiQ x hxA.1)
  have hbalY : Balanced G ({x : V | x ∈ Q} \ {q}) Y :=
    balanced_of_complete_anticomplete_vertex G hBerge _ Y p₁
      (fun h => h.elim (fun hpA => hp1NotQ hpA.1)
        (fun hpY => houtU p₁ (List.mem_of_mem_head? hhead) (Or.inr hpY)))
      hp₁Y (fun x hxA => hp1AntiQ x hxA.1)
  by_contra hnot
  have hbal := paths_or_antipaths_of_complete_pair G hBerge X Y hXY hXanti hYanti hcompl
    Q v q hQ.1 (fun x hx hxy => hxy.elim (hQout x hx).1 (hQout x hx).2)
    (Nat.not_odd_iff_even.mp hnot) hQlen1 hQ.2.1 hQ.2.2 hQX hQY
  exact hbal.2.elim (fun hn => hn hbalX) (fun hn => hn hbalY)

/-- Splicing `P.take (h + 1)` with `Q` yields an induced path from `p₁` to `q` avoiding `Y` whose
only `Y`-complete vertices are `p₁` and `q`. -/
private theorem prefix_glue_Q_properties {G : SimpleGraph V} {X Y : Set V} {P Q : List V}
    {p₁ v q : V} (hP : IsPathList G P) (hhead : P.head? = some p₁)
    (houtU : ∀ w ∈ P, w ∉ X ∪ Y) (hp₁Y : VertexComplete G p₁ Y)
    (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P)
    {i j h : ℕ} (hh : h < P.length) (hhpos : 0 < h) (hhi : h < i) (hvh : G.Adj v (P[h]'hh))
    (hminh : ∀ (t : ℕ) (ht : t < P.length), G.Adj v (P[t]'ht) → h ≤ t)
    (hnoLeftY : ∀ (t : ℕ) (ht : t < P.length), 1 ≤ t → t ≤ h → ¬ VertexComplete G (P[t]'ht) Y)
    (hQ : IsPathFrom G Q v q) (hQY : ∀ w ∈ Q, VertexComplete G w Y ↔ w = q)
    (hQsub : ∀ w ∈ Q, w ≠ v → ∃ (t : ℕ) (ht : t < P.length), i < t ∧ t < j ∧ P[t]'ht = w) :
    let A : List V := P.take (h + 1) ++ Q
    IsPathFrom G A p₁ q ∧ pathLength A = h + 1 + pathLength Q ∧
      (∀ x ∈ A, x ∉ Y) ∧ (∀ x ∈ A, VertexComplete G x Y ↔ (x = p₁ ∨ x = q)) := by
  intro A
  have h0lt : 0 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hnd : P.Nodup := hP.nodup
  have hqQ : q ∈ Q := List.mem_of_mem_getLast? hQ.2.2
  let L : List V := P.take (h + 1)
  have hLfrom : IsPathFrom G L p₁ (P[h]'hh) := by
    have hs := isPathFrom_slice hP hhpos hh; rw [hp0] at hs; simpa [L] using hs
  have hLmem : ∀ x : V, x ∈ L ↔ ∃ (t : ℕ) (ht : t < P.length), t ≤ h ∧ P[t]'ht = x := fun x => by
    constructor
    · intro hx
      obtain ⟨t, ht, heq⟩ := List.getElem_of_mem hx
      have ht' := ht; simp only [L, List.length_take, lt_min_iff] at ht'
      exact ⟨t, ht'.2, by omega, by simpa [L] using heq⟩
    · rintro ⟨t, ht, hth, rfl⟩
      have htL : t < L.length := by rw [List.length_take]; omega
      exact (by simp [L] : L[t]'htL = P[t]'ht) ▸ List.getElem_mem htL
  have hQnotY : ∀ x ∈ Q, x ∉ Y := fun x hx => by
    rcases eq_or_ne x v with rfl | hxv
    · exact fun h => hvXY (Or.inr h)
    · obtain ⟨t, ht, -, -, rfl⟩ := hQsub x hx hxv
      exact fun h => houtU _ (List.getElem_mem ht) (Or.inr h)
  have hp1NotQ : p₁ ∉ Q := fun hpQ => by
    rcases eq_or_ne p₁ v with he | hne
    · exact hvP (he ▸ List.mem_of_mem_head? hhead)
    · obtain ⟨t, ht, hit, -, heqt⟩ := hQsub p₁ hpQ hne
      rw [← hp0] at heqt; have := hnd.getElem_inj_iff.mp heqt; omega
  have hLQdisj : ∀ x ∈ L, x ∉ Q := fun x hxL hxQ => by
    obtain ⟨s, hs, hsh, heqs⟩ := (hLmem x).mp hxL
    rcases eq_or_ne x v with heq | hxv
    · exact hvP (heq ▸ heqs ▸ List.getElem_mem hs)
    · obtain ⟨t, ht, hit, -, heqt⟩ := hQsub x hxQ hxv
      have := hnd.getElem_inj_iff.mp (heqs.trans heqt.symm); omega
  have hLQCross : ∀ x ∈ L, ∀ y ∈ Q, (G.Adj x y ↔ (x = P[h]'hh ∧ y = v)) := fun x hxL y hyQ => by
    obtain ⟨s, hs, hsh, rfl⟩ := (hLmem x).mp hxL
    refine ⟨fun hadj => ?_, fun ⟨heq, hy⟩ => by
      subst hy; have hsEq : s = h := hnd.getElem_inj_iff.mp heq; subst hsEq; exact hvh.symm⟩
    rcases eq_or_ne y v with rfl | hyv
    · have := hminh s hs hadj.symm
      exact ⟨getElem_eq_of_index_eq P (by omega) hs hh, rfl⟩
    · obtain ⟨t, ht, hit, -, rfl⟩ := hQsub y hyQ hyv
      have := (hP.adj_iff hs ht).mp hadj; omega
  refine ⟨glue_path hLfrom hQ hLQdisj hLQCross, ?_, ?_, ?_⟩
  · rw [pathLength.eq_1, pathLength.eq_1]
    simp only [A, List.length_append, List.length_take]
    have := path_length_pos hQ.1; omega
  · intro x hx
    rcases List.mem_append.mp hx with hxL | hxQ
    · obtain ⟨t, ht, -, rfl⟩ := (hLmem x).mp hxL
      exact fun hy => houtU _ (List.getElem_mem ht) (Or.inr hy)
    · exact hQnotY x hxQ
  · intro x hx
    rcases List.mem_append.mp hx with hxL | hxQ
    · obtain ⟨t, ht, hth, rfl⟩ := (hLmem x).mp hxL
      refine ⟨fun htY => ?_, fun hor => hor.elim
        (fun hp => by
          rw [← hp0] at hp; have ht0 : t = 0 := hnd.getElem_inj_iff.mp hp
          subst ht0; simpa [hp0] using hp₁Y)
        (fun hq => (hLQdisj _ hxL (hq ▸ hqQ)).elim)⟩
      by_cases ht0 : t = 0
      · exact Or.inl ((getElem_eq_of_index_eq P ht0 ht h0lt).trans hp0)
      · exact absurd htY (hnoLeftY t ht (by omega) hth)
    · exact ⟨fun hxY => Or.inr ((hQY x hxQ).mp hxY),
        fun hor => hor.elim (fun hp => (hp1NotQ (hp ▸ hxQ)).elim) (hQY x hxQ).mpr⟩

/-- Splicing `P.take (h + 1)` with `Q` forces `h = 1` and shows that every `Y`-complete vertex
`P[t]` (`t ≠ 0, 2`) is adjacent to `v`. -/
private theorem xComplete_adj_second_and_Y_cover [Finite V] {G : SimpleGraph V} (hF5 : InF5 G)
    {X Y : Set V} {P Q : List V} {p₁ v q : V}
    (hYanti : AnticonnectedSet G Y) (hP : IsPathList G P) (hlen7 : 7 ≤ P.length)
    (hhead : P.head? = some p₁) (houtU : ∀ w ∈ P, w ∉ X ∪ Y)
    (hp₁Y : VertexComplete G p₁ Y) (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P)
    {i j h : ℕ} (hh : h < P.length) (hhpos : 0 < h) (hhi : h < i) (hhodd : Odd h)
    (hvh : G.Adj v (P[h]'hh))
    (hminh : ∀ (t : ℕ) (ht : t < P.length), G.Adj v (P[t]'ht) → h ≤ t)
    (hnoLeftY : ∀ (t : ℕ) (ht : t < P.length), 1 ≤ t → t ≤ h → ¬ VertexComplete G (P[t]'ht) Y)
    (hQ : IsPathFrom G Q v q) (hQodd : Odd (pathLength Q))
    (hQY : ∀ w ∈ Q, VertexComplete G w Y ↔ w = q)
    (hQsub : ∀ w ∈ Q, w ≠ v → ∃ (t : ℕ) (ht : t < P.length), i < t ∧ t < j ∧ P[t]'ht = w) :
    h = 1 ∧ ∀ (t : ℕ) (ht : t < P.length), VertexComplete G (P[t]'ht) Y →
      t ≠ 0 → t ≠ 2 → G.Adj v (P[t]'ht) := by
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hF5
  have h0lt : 0 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hqY : VertexComplete G q Y := (hQY q (List.mem_of_mem_getLast? hQ.2.2)).mpr rfl
  let L : List V := P.take (h + 1)
  have hLfrom : IsPathFrom G L p₁ (P[h]'hh) := by
    have hs := isPathFrom_slice hP hhpos hh; rw [hp0] at hs; simpa [L] using hs
  let A : List V := L ++ Q
  obtain ⟨hAfrom, hAlen, hAnotY, hAY⟩ := prefix_glue_Q_properties hP hhead houtU hp₁Y hvXY hvP
    hh hhpos hhi hvh hminh hnoLeftY hQ hQY hQsub
  have hAodd : Odd (pathLength A) := by
    obtain ⟨mh, hmh⟩ := hhodd; obtain ⟨mq, hmq⟩ := hQodd
    exact ⟨mh + mq + 1, by rw [hAlen]; omega⟩
  have hnoAYedge : ¬ ∃ u ∈ A, ∃ w ∈ A, EdgeComplete G Y u w := by
    rintro ⟨u, hu, w, hw, huw, huY, hwY⟩
    rcases (hAY u hu).mp huY with rfl | rfl <;> rcases (hAY w hw).mp hwY with rfl | rfl
    · exact G.irrefl huw
    · exact not_adj_of_two_le_pathLength hAfrom (by rw [hAlen]; omega) huw
    · exact not_adj_of_two_le_pathLength hAfrom (by rw [hAlen]; omega) huw.symm
    · exact G.irrefl huw
  have hAthree : pathLength A = 3 :=
    (complete_edge_or_short_of_odd_path G hF5 A p₁ q hAfrom hAodd Y
      (fun y hy hmem => hAnotY y hmem hy) hYanti hp₁Y hqY).elim
      (fun h => absurd h hnoAYedge) And.left
  have hh1 : h = 1 := by
    obtain ⟨mh, hmh⟩ := hhodd; obtain ⟨mq, hmq⟩ := hQodd; rw [hAlen] at hAthree; omega
  have hQone : pathLength Q = 1 := by rw [hAlen, hh1] at hAthree; omega
  have hLeq : L = [p₁, P[1]'(by omega)] := by
    have hLone : pathLength L = 1 := by
      rw [pathLength.eq_1]; simp only [L, List.length_take]; omega
    have he := eq_pair_of_length_one hLfrom hLone
    simpa [getElem_eq_of_index_eq P hh1 hh (by omega)] using he
  have hAeq : A = [p₁, P[1]'(by omega), v, q] := by
    simp [A, hLeq, eq_pair_of_length_one hQ hQone]
  refine ⟨hh1, fun t ht htY ht0 ht2 => ?_⟩
  obtain ⟨w, hw, hzw⟩ := exists_interior_adj_of_vertexComplete G hBerge Y hYanti A p₁ q hAfrom
    hAnotY hAodd hp₁Y hqY hnoAYedge (P[t]'ht) htY
  rw [hAeq] at hw
  have hw' : w = P[1]'(by omega) ∨ w = v := by simpa [interior] using hw
  rcases hw' with rfl | rfl
  · have := (hP.adj_iff ht (by omega : 1 < P.length)).mp hzw; omega
  · exact hzw.symm

/-- Let `G` be in `F₇`, and let `(X, Y, P)` be an optimal pseudowheel, where `P` runs from `p₁` to
`pₙ`. Let `v` be a vertex outside `X ∪ Y` and `P` that is not `Y`-complete. If `v` is `X`-complete,
then it has a covering subpath. -/
theorem vertexHasCoveringSubpath_of_xComplete [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y :
    Set V)
    (P : List V) (p₁ pₙ v : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P) (hvY : ¬ VertexComplete G v Y)
    (hvX : VertexComplete G v X) : VertexHasCoveringSubpath G X Y P p₁ pₙ v := by
  classical
  by_cases hv0 : G.Adj v p₁
  · exact vertexHasCoveringSubpath_of_adj_first G hG X Y P p₁ pₙ hopt hhead hlast v hvXY hvP hvY
      hv0 hvX
  obtain ⟨hP, hlen7, -, houtU, hXuniq, hp₁Y, hpₙY, hP1Y, hYex⟩ :=
    pseudowheel_basic_facts G hG X Y P p₁ pₙ hopt.1 hhead hlast
  obtain ⟨hXY, -, -, hXanti, hYanti, hcompl⟩ := hopt.1.1
  have ⟨⟨hF5, _⟩, _⟩ := hG
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hF5
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  obtain ⟨i, j, hi, hj, h1i, hij, hYiEx, hYjEx, hminmax0⟩ :=
    exists_minmax_index P.length 1
      (fun t => ∃ ht : t < P.length, VertexComplete G (P[t]'ht) Y)
      (by obtain ⟨t, ht, ht1, htY⟩ := hYex; exact ⟨t, ht, ht1, ht, htY⟩)
  have hYi : VertexComplete G (P[i]'hi) Y := by simpa only using hYiEx.choose_spec
  have hYj : VertexComplete G (P[j]'hj) Y := by simpa only using hYjEx.choose_spec
  have hminmax : ∀ (t : ℕ) (ht : t < P.length), 1 ≤ t →
      VertexComplete G (P[t]'ht) Y → i ≤ t ∧ t ≤ j :=
    fun t ht ht1 htY => hminmax0 t ht ht1 ⟨ht, htY⟩
  by_contra hbad
  rcases vertexHasCoveringSubpath_or_exists_path G hG X Y P p₁ pₙ v hopt hhead hlast hvXY hvP hvY
      i j hi hj h1i hYi hYj hminmax with hdone | ⟨Q, q, hQ, hQY, hQsub⟩
  · exact hbad hdone
  have hqY : VertexComplete G q Y := (hQY q (List.mem_of_mem_getLast? hQ.2.2)).mpr rfl
  have hQlen1 : 1 ≤ pathLength Q := by
    rw [pathLength.eq_1]
    have hQpos := path_length_pos hQ.1
    by_contra hc
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (by omega : Q.length = 1)
    rw [hx] at hQ
    exact hvY ((by simpa using hQ.2.1.symm.trans hQ.2.2 : v = q) ▸ hqY)
  have hQ1lt : 1 < Q.length := by rw [pathLength.eq_1] at hQlen1; omega
  have hQ0 : Q[0]'(by omega) = v := getElem_zero_of_head? hQ.2.1 (by omega)
  have hQ1ne : Q[1]'hQ1lt ≠ v := fun he => by
    have := (hQ.1.nodup).getElem_inj_iff.mp (he.trans hQ0.symm); omega
  obtain ⟨tQ, htQ, hitQ, htQj, hQ1eq⟩ := hQsub _ (List.getElem_mem hQ1lt) hQ1ne
  have hvtQ : G.Adj v (P[tQ]'htQ) := by rw [hQ1eq, ← hQ0]; exact path_adj_succ hQ.1 hQ1lt
  obtain ⟨h, _, hh, -, -, -, hvhEx, -, hext⟩ :=
    exists_minmax_index P.length 0
      (fun t => ∃ ht : t < P.length, G.Adj v (P[t]'ht)) ⟨tQ, htQ, Nat.zero_le _, htQ, hvtQ⟩
  have hvh : G.Adj v (P[h]'hh) := by simpa only using hvhEx.choose_spec
  have hminh : ∀ (t : ℕ) (ht : t < P.length), G.Adj v (P[t]'ht) → h ≤ t :=
    fun t ht hadj => (hext t ht (Nat.zero_le _) ⟨ht, hadj⟩).1
  have hhpos : 0 < h := by
    by_contra hc; exact hv0 (by rw [← hp0]; simpa [show h = 0 by omega] using hvh)
  have hhj : h < j := by have := hminh tQ htQ hvtQ; omega
  have hjlast : j < P.length - 1 := by
    by_contra hc; exact hpₙY (by rw [← hpn]; simpa [show j = P.length - 1 by omega] using hYj)
  obtain ⟨hhodd, hnoLeftY, hhi⟩ := xComplete_first_nbr_odd_and_before_Y hG hopt hhead hlast
    hvXY hvP hvY hvX hv0 hP hlen7 houtU hXuniq hp₁Y hP1Y hi hj h1i hh hhpos hhj hYi hYj hvh hminh
  have hQodd : Odd (pathLength Q) := xComplete_path_Q_odd hBerge hXY hXanti hYanti hcompl
    hP hlen7 hhead hlast houtU hXuniq hp₁Y hvXY hvP hvX hv0 h1i hjlast hQ hQlen1 hQY hQsub
  obtain ⟨hh1, hYadj⟩ := xComplete_adj_second_and_Y_cover hF5 hYanti hP hlen7 hhead houtU hp₁Y
    hvXY hvP hh hhpos hhi hhodd hvh hminh hnoLeftY hQ hQodd hQY hQsub
  have hvi : ¬ G.Adj v (P[i]'hi) :=
    not_adj_first_complete_of_xComplete G hG X Y P p₁ pₙ v hopt hhead hlast hvXY hvP hvY hvX hv0
      i j hi hj h1i hYi hYj hminmax hYadj
  have hv1 : G.Adj v (P[1]'(by omega)) := by simpa [hh1] using hvh
  exact false_of_xComplete_adj_second G hG X Y P p₁ pₙ v hopt hhead hlast hvXY hvP hvY hvX hv0
    i j hi hj h1i hYi tQ htQ hitQ htQj hvtQ (by omega) hv1 hvi hYadj

end PaperLib.PerfectGraph
end
