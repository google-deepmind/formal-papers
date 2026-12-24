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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.InducedPathEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.EvenPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.CompleteEdgeCount
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.ConnectedSet.MinimalCounterexample
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.EdgeParity.EdgeIndices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.EdgeParity.OddLine
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.SingleVertex.AddedVertexParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.SingleVertex.CompleteVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.SingleVertex.PenultimateVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.SingleVertex.WindowPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.SingleVertex.Windows
import Mathlib.Tactic.TypeStar

/-!
# Every single vertex has a covering subpath

Let `G` be in `F₇`, and let `(X, Y, P)` be an optimal pseudowheel, where `P` runs from `p₁` to `pₙ`.
Let `v` be a vertex outside `X ∪ Y` and `P` that is not `Y`-complete. This file combines the cases
where `v` is `X`-complete or not and proves that `v` has a covering subpath. It also shows that a
connected set without a covering subpath has at least two vertices.

## Main results

* `vertexHasCoveringSubpath_of_optimalPseudowheel`: every vertex has a covering subpath
* `two_le_ncard_of_not_hasCoveringSubpath`: a set without a covering subpath has two vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 18.5)
-/

public section
namespace PaperLib.PerfectGraph
open PaperLib.SimpleGraph (IsBerge)
variable {V : Type*}

/-- Properties of a suffix slice of `P` starting at index `k ≥ 2` and ending at `pₙ`. -/
private theorem suffix_slice_properties {G : SimpleGraph V} {X Y : Set V} {P : List V}
    {p₁ pₙ v : V} (hP : IsPathList G P) (hhead : P.head? = some p₁)
    (hlast : P.getLast? = some pₙ) (houtU : ∀ w ∈ P, w ∉ X ∪ Y)
    (hXuniq : ∀ w ∈ P, VertexComplete G w X ↔ w = p₁ ∨ w = pₙ) (hvP : v ∉ P)
    {k : ℕ} (hk : k < P.length) (hk2 : 2 ≤ k) (hklast : k < P.length - 1) :
    let T : List V := (P.drop k).take ((P.length - 1) - k + 1)
    IsPathFrom G T (P[k]'hk) pₙ ∧ pathLength T = (P.length - 1) - k ∧
      (∀ z ∈ T, z ∉ X) ∧ (∀ z ∈ T, z ∉ Y) ∧ (v ∉ T) ∧
      (∀ z ∈ T, VertexComplete G z X ↔ z = pₙ) ∧
      p₁ ∉ T ∧ VertexAnticomplete G p₁ {z : V | z ∈ T} ∧
      (k + 1 < P.length - 1 →
        T.dropLast.getLast? = some (P[P.length - 2]'(by omega))) := by
  intro T
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have hnd : P.Nodup := hP.nodup
  have hpₙX : VertexComplete G pₙ X := (hXuniq pₙ (List.mem_of_mem_getLast? hlast)).mpr (Or.inr rfl)
  have hTsub : ∀ z ∈ T, z ∈ P := fun z hz => List.drop_subset _ _ (List.take_subset _ _ hz)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hs := isPathFrom_slice hP hklast hnlt
    rw [hpn] at hs; simpa [T] using hs
  · rw [pathLength.eq_1]; dsimp only [T]; rw [length_slice P (by omega) hnlt]; omega
  · exact fun z hz hzX => houtU z (hTsub z hz) (Or.inl hzX)
  · exact fun z hz hzY => houtU z (hTsub z hz) (Or.inr hzY)
  · exact fun hvT => hvP (hTsub v hvT)
  · intro z hz
    refine ⟨fun hzX => ?_, fun h => h ▸ hpₙX⟩
    rcases (hXuniq z (hTsub z hz)).mp hzX with hz1 | hzn
    · obtain ⟨t, ht, hkt, -, heq⟩ := (mem_slice_iff P (show k ≤ P.length - 1 by omega) hnlt).mp hz
      rw [← hp0] at hz1; have := hnd.getElem_inj_iff.mp (heq.trans hz1); omega
    · exact hzn
  · intro hz
    obtain ⟨t, ht, hkt, -, heq⟩ := (mem_slice_iff P (show k ≤ P.length - 1 by omega) hnlt).mp hz
    rw [← hp0] at heq; have := hnd.getElem_inj_iff.mp heq; omega
  · intro z hz
    obtain ⟨t, ht, hkt, -, rfl⟩ := (mem_slice_iff P (show k ≤ P.length - 1 by omega) hnlt).mp hz
    rw [← hp0]; exact path_not_adj_of_gap hP h0lt ht (by omega) (by omega)
  · intro hklong
    dsimp only [T]
    rw [dropLast_getLast?_eq _ (by simp only [List.length_take, List.length_drop]; omega)]
    congr 1
    simp only [List.getElem_take, List.getElem_drop, List.length_take, List.length_drop]
    congr 1; omega

/-- Under the hypotheses of `nonx_adj_good`, the penultimate vertex `P[P.length - 2]` cannot be
complete to `Y ∪ {v}`. -/
private theorem penultimate_not_complete_yv [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {X Y : Set V} {P : List V} {p₁ pₙ v x0 : V}
    (hXY : Disjoint X Y) (hXanti : AnticonnectedSet G X)
    (hP : IsPathList G P) (hlen7 : 7 ≤ P.length) (hevenP : Even (pathLength P))
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ) (houtU : ∀ w ∈ P, w ∉ X ∪ Y)
    (hXuniq : ∀ w ∈ P, VertexComplete G w X ↔ w = p₁ ∨ w = pₙ)
    (hp₁Y : VertexComplete G p₁ Y) (hpₙY : ¬ VertexComplete G pₙ Y)
    (hP1Y : ∀ h1 : 1 < P.length, ¬ VertexComplete G (P[1]'h1) Y)
    (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P) (hv0 : G.Adj v p₁)
    (hx0X : x0 ∈ X) (hvx0 : ¬ G.Adj v x0)
    (hYvanti : AnticonnectedSet G (Y ∪ {v})) :
    ¬ VertexComplete G (P[P.length - 2]'(by omega)) (Y ∪ {v}) := by
  have ⟨⟨hF5, _⟩, _⟩ := hG
  have h0lt : 0 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hp₁X : VertexComplete G p₁ X := (hXuniq p₁ (List.mem_of_mem_head? hhead)).mpr (Or.inl rfl)
  have hpₙX : VertexComplete G pₙ X := (hXuniq pₙ (List.mem_of_mem_getLast? hlast)).mpr (Or.inr rfl)
  have hp₁Yv : VertexComplete G p₁ (Y ∪ {v}) := fun z hz =>
    hz.elim (fun hzY => hp₁Y z hzY) (fun hzv => (Set.mem_singleton_iff.mp hzv ▸ hv0).symm)
  have hPoutYv : ∀ z ∈ P, z ∉ Y ∪ {v} := fun z hz hzyv =>
    hzyv.elim (fun hzY => houtU z hz (Or.inr hzY))
      (fun hzv => hvP (Set.mem_singleton_iff.mp hzv ▸ hz))
  intro hn1Yv
  let D : List V := P.take (P.length - 1)
  have hDfrom : IsPathFrom G D p₁ (P[P.length - 2]'(by omega)) := by
    have hs := isPathFrom_slice hP (show 0 < P.length - 2 by omega)
      (show P.length - 2 < P.length by omega)
    rw [hp0] at hs
    have htake : P.length - 2 + 1 = P.length - 1 := by omega
    simpa [D, htake] using hs
  have hDlen : pathLength D = P.length - 2 := by
    rw [pathLength.eq_1, List.length_take]; omega
  have hDodd : Odd (pathLength D) := by
    rw [hDlen, Nat.odd_iff]; rw [pathLength.eq_1, Nat.even_iff] at hevenP; omega
  have hDout : ∀ z ∈ D, z ∉ Y ∪ {v} := fun z hz => hPoutYv z (List.mem_of_mem_take hz)
  have hedge : ∃ u ∈ D, ∃ w ∈ D, EdgeComplete G (Y ∪ {v}) u w := by
    rcases complete_edge_or_short_of_odd_path G hF5 D p₁ (P[P.length - 2]'(by omega)) hDfrom hDodd
        (Y ∪ {v}) (fun y hy hyD => hDout y hyD hy) hYvanti hp₁Yv hn1Yv with h | ⟨hlen3, -⟩
    · exact h
    · rw [hDlen] at hlen3; omega
  obtain ⟨u, huD, w, hwD, huw, huYv, hwYv⟩ := hedge
  have hDslice : D = (P.drop 0).take ((P.length - 2) - 0 + 1) := by
    dsimp only [D]; rw [List.drop_zero, show P.length - 2 - 0 + 1 = P.length - 1 by omega]
  obtain ⟨a, ha, -, haBound, rfl⟩ :=
    (mem_slice_iff P (show 0 ≤ P.length - 2 by omega) (show P.length - 2 < P.length by omega)).mp
      (hDslice ▸ huD)
  obtain ⟨b, hb, -, hbBound, rfl⟩ :=
    (mem_slice_iff P (show 0 ≤ P.length - 2 by omega) (show P.length - 2 < P.length by omega)).mp
      (hDslice ▸ hwD)
  have habAdj := (hP.adj_iff ha hb).mp huw
  have ha0 : a ≠ 0 := fun hae => by
    subst a; have hb1 : b = 1 := by omega
    subst b; exact hP1Y hb (fun y hy => hwYv y (Or.inl hy))
  have hb0 : b ≠ 0 := fun hbe => by
    subst b; have ha1 : a = 1 := by omega
    subst a; exact hP1Y ha (fun y hy => huYv y (Or.inl hy))
  have hexBefore : ∃ t, t < P.length - 2 ∧ 1 ≤ t ∧
      (∃ ht : t < P.length, VertexComplete G (P[t]'ht) (Y ∪ {v})) := by
    by_cases haLast : a = P.length - 2
    · exact ⟨b, by omega, by omega, hb, hwYv⟩
    · exact ⟨a, by omega, by omega, ha, huYv⟩
  obtain ⟨_, jp, _, hjpSmall, _, _, _, hjpYvEx, _⟩ :=
    exists_minmax_index (P.length - 2) 1
      (fun t => ∃ ht : t < P.length, VertexComplete G (P[t]'ht) (Y ∪ {v})) hexBefore
  have hjp : jp < P.length := by omega
  have hjpYv : VertexComplete G (P[jp]'hjp) (Y ∪ {v}) := by simpa only using hjpYvEx.choose_spec
  have hjp2 : 2 ≤ jp := by
    by_contra hc; have hjp1 : jp = 1 := by omega
    subst jp; exact hP1Y hjp (fun y hy => hjpYv y (Or.inl hy))
  let T : List V := (P.drop jp).take ((P.length - 1) - jp + 1)
  obtain ⟨hTfrom, hTlen, hToutX, hToutY, hvT, hTXuniq, hp1notT, hp1antiT, hTlast1⟩ :=
    suffix_slice_properties hP hhead hlast houtU hXuniq hvP hjp hjp2 (by omega)
  have hToutYv : ∀ z ∈ T, z ∉ Y ∪ {v} := fun z hz h =>
    h.elim (hToutY z hz) (fun hzv => hvT (Set.mem_singleton_iff.mp hzv ▸ hz))
  have hp1outXYv : p₁ ∉ (Y ∪ {v}) ∪ X := fun h =>
    h.elim (hPoutYv p₁ (List.mem_of_mem_head? hhead))
      (fun hx => houtU p₁ (List.mem_of_mem_head? hhead) (Or.inl hx))
  have hp1comp : VertexComplete G p₁ ((Y ∪ {v}) ∪ X) := fun z hz =>
    hz.elim (hp₁Yv z) (hp₁X z)
  have hpₙNotYv : ¬ VertexComplete G pₙ (Y ∪ {v}) := fun h => hpₙY (fun y hy => h y (Or.inl hy))
  have hx0OutYv : x0 ∉ Y ∪ {v} := fun h =>
    h.elim (Set.disjoint_left.mp hXY hx0X)
      (fun hx0v => hvXY (Or.inl (Set.mem_singleton_iff.mp hx0v ▸ hx0X)))
  obtain ⟨yn, hynY, hpₙyn⟩ : ∃ y ∈ Y, ¬ G.Adj pₙ y := by by_contra hc; push Not at hc; exact hpₙY hc
  exact penultimate_not_complete G hG T (P[jp]'hjp) (P[P.length - 2]'(by omega)) pₙ hTfrom.1
    (by rw [hTlen]; omega) hTfrom.2.1 hTfrom.2.2 (hTlast1 (by omega)) (Y ∪ {v}) X hToutYv hToutX
    hYvanti hXanti hjpYv hTXuniq p₁ hp1outXYv hp1notT hp1comp hp1antiT x0 hx0X hx0OutYv
    ⟨yn, Or.inl hynY, hpₙyn⟩ ⟨v, Or.inr rfl, fun h => hvx0 h.symm⟩ (hpₙX x0 hx0X) hn1Yv

/-- An optimal pseudowheel path has an odd index `a ≥ 2`, distinct from `P.length - 2`, whose
vertex is `Y`-complete. -/
private theorem exists_odd_yComplete_ne_penultimate [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {X Y : Set V} {P : List V} (hopt : OptimalPseudowheel G X Y P) (hP : IsPathList G P)
    (hP1Y : ∀ h1 : 1 < P.length, ¬ VertexComplete G (P[1]'h1) Y) :
    ∃ (a : ℕ) (ha : a < P.length),
      2 ≤ a ∧ Odd a ∧ a ≠ P.length - 2 ∧ VertexComplete G (P[a]'ha) Y := by
  classical
  have hIdx3 : 3 ≤ (completeEdgeIndices G Y P).ncard := by
    rw [← ncard_yEdges_eq_ncard_completeEdgeIndices hP]
    exact (odd_completeEdges_of_pseudowheel G hG X Y P hopt.1).1.2
  by_contra hnone; push Not at hnone
  have hsub : completeEdgeIndices G Y P ⊆ ({P.length - 3, P.length - 2} : Set ℕ) := by
    intro t ⟨ht1, htY, ht1Y⟩
    rcases Nat.even_or_odd t with htEven | htOdd
    · have htpos : 0 < t := by
        by_contra hc
        have ht0 : t = 0 := by omega
        subst t; exact hP1Y ht1 ht1Y
      have ht1Odd : Odd (t + 1) := by rw [Nat.even_iff] at htEven; rw [Nat.odd_iff]; omega
      have heq : t + 1 = P.length - 2 := by
        by_contra hne; exact hnone (t + 1) ht1 (by omega) ht1Odd hne ht1Y
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; exact Or.inl (by omega)
    · have ht2 : 2 ≤ t := by
        by_contra hc; have ht1eq : t = 1 := by rw [Nat.odd_iff] at htOdd; omega
        subst t; exact hP1Y (by omega) htY
      have heq : t = P.length - 2 := by by_contra hne; exact hnone t (by omega) ht2 htOdd hne htY
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; exact Or.inr heq
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hpair : ({P.length - 3, P.length - 2} : Set ℕ).ncard ≤ 2 :=
    (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
  omega

/-- Under the hypotheses of `nonx_adj_good`, `v` is not adjacent to `pₙ`. -/
private theorem not_adj_last_of_adj_first [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {X Y : Set V} {P : List V} {p₁ pₙ v x0 : V}
    (hXY : Disjoint X Y) (hYne : Y.Nonempty)
    (hXanti : AnticonnectedSet G X) (hYanti : AnticonnectedSet G Y)
    (hP : IsPathList G P) (hlen7 : 7 ≤ P.length) (hevenP : Even (pathLength P))
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ) (houtU : ∀ w ∈ P, w ∉ X ∪ Y)
    (hXuniq : ∀ w ∈ P, VertexComplete G w X ↔ w = p₁ ∨ w = pₙ)
    (hp₁Y : VertexComplete G p₁ Y)
    (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P) (hvY : ¬ VertexComplete G v Y)
    (hv0 : G.Adj v p₁) (hx0X : x0 ∈ X) (hvx0 : ¬ G.Adj v x0)
    (hXYvanti : AnticonnectedSet G (X ∪ (Y ∪ {v})))
    {i j a : ℕ} (hj : j < P.length) (hjOdd : Odd j) (hjlast : j < P.length - 1)
    (hYj : VertexComplete G (P[j]'hj) Y)
    (hminmax : ∀ (t : ℕ) (ht : t < P.length), 1 ≤ t →
      VertexComplete G (P[t]'ht) Y → i ≤ t ∧ t ≤ j)
    (ha : a < P.length) (ha2 : 2 ≤ a) (haOdd : Odd a) (haNe : a ≠ P.length - 2)
    (haY : VertexComplete G (P[a]'ha) Y) : ¬ G.Adj v pₙ := by
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have hnd : P.Nodup := hP.nodup
  have hp₁X : VertexComplete G p₁ X := (hXuniq p₁ (List.mem_of_mem_head? hhead)).mpr (Or.inl rfl)
  have hpₙX : VertexComplete G pₙ X := (hXuniq pₙ (List.mem_of_mem_getLast? hlast)).mpr (Or.inr rfl)
  intro hvpn
  have haj : a ≤ j := (hminmax a ha (by omega) haY).2
  have hjaEven : Even (j - a) := by
    rw [Nat.even_iff]; rw [Nat.odd_iff] at haOdd hjOdd; omega
  let R : List V := (P.drop a).take (j - a + 1)
  have hRfrom : IsPathFrom G R (P[a]'ha) (P[j]'hj) := by
    simpa [R] using isPathFrom_slice' hP haj hj
  have hRlen : pathLength R = j - a := by
    rw [pathLength.eq_1]; dsimp only [R]; rw [length_slice P haj hj]; omega
  have hRedgeEven : Even {e : Sym2 V | ∃ u ∈ R, ∃ w ∈ R,
      e = s(u, w) ∧ EdgeComplete G Y u w}.ncard := by
    rcases (completeEdge_parity G hBerge Y hYanti P (fun z hz hzy => houtU z hz (Or.inr hzy))).1 R
        (P[a]'ha) (P[j]'hj) (Or.inl ⟨hP, slice_infix P a (j - a + 1)⟩) hRfrom haY hYj with
        hpar | hOnly
    · rw [Nat.even_iff]; rw [Nat.even_iff] at hjaEven; rw [hpar, hRlen]; exact hjaEven
    · exfalso
      rcases hOnly p₁ (List.mem_of_mem_head? hhead) hp₁Y with he | he <;>
        (rw [← hp0] at he; have := hnd.getElem_inj_iff.mp he; omega)
  let T : List V := (P.drop a).take ((P.length - 1) - a + 1)
  obtain ⟨hTfrom, hTlen, hToutX, hToutY, hvT, hTXuniq, hp1notT, hp1antiT, -⟩ :=
    suffix_slice_properties hP hhead hlast houtU hXuniq hvP ha ha2 (lt_of_le_of_lt haj hjlast)
  have hTodd : Odd (pathLength T) := by
    rw [hTlen, Nat.odd_iff]
    rw [pathLength.eq_1, Nat.even_iff] at hevenP; rw [Nat.odd_iff] at haOdd; omega
  have hTedgeEq : {e : Sym2 V | ∃ u ∈ T, ∃ w ∈ T, e = s(u, w) ∧ EdgeComplete G Y u w} =
      {e : Sym2 V | ∃ u ∈ R, ∃ w ∈ R, e = s(u, w) ∧ EdgeComplete G Y u w} := by
    ext e; constructor
    · rintro ⟨u, hu, w, hw, rfl, huw, huY, hwY⟩
      obtain ⟨tu, htu, hatu, -, rfl⟩ :=
        (mem_slice_iff P (show a ≤ P.length - 1 by omega) hnlt).mp hu
      obtain ⟨tw, htw, hatw, -, rfl⟩ :=
        (mem_slice_iff P (show a ≤ P.length - 1 by omega) hnlt).mp hw
      exact ⟨_, (mem_slice_iff P haj hj).mpr
          ⟨tu, htu, hatu, (hminmax tu htu (by omega) huY).2, rfl⟩,
        _, (mem_slice_iff P haj hj).mpr ⟨tw, htw, hatw, (hminmax tw htw (by omega) hwY).2, rfl⟩,
        rfl, huw, huY, hwY⟩
    · rintro ⟨u, hu, w, hw, rfl, huw, huY, hwY⟩
      obtain ⟨tu, htu, hatu, htuj, rfl⟩ := (mem_slice_iff P haj hj).mp hu
      obtain ⟨tw, htw, hatw, htwj, rfl⟩ := (mem_slice_iff P haj hj).mp hw
      exact ⟨_, (mem_slice_iff P (show a ≤ P.length - 1 by omega) hnlt).mpr
          ⟨tu, htu, hatu, by omega, rfl⟩,
        _, (mem_slice_iff P (show a ≤ P.length - 1 by omega) hnlt).mpr
          ⟨tw, htw, hatw, by omega, rfl⟩, rfl, huw, huY, hwY⟩
  have hXvanti : AnticonnectedSet G (X ∪ {v}) :=
    connectedSet_union_singleton (G := Gᶜ) hXanti
      ⟨x0, hx0X, ⟨fun he => hvXY (Or.inl (he ▸ hx0X)), hvx0⟩⟩
  have hTXvuniq : ∀ z ∈ T, VertexComplete G z (X ∪ {v}) ↔ z = pₙ := fun z hz =>
    ⟨fun hzXv => (hTXuniq z hz).mp (fun x hx => hzXv x (Or.inl hx)),
     fun h => h ▸ fun w hw =>
       hw.elim (hpₙX w) (fun hwv => (Set.mem_singleton_iff.mp hwv ▸ hvpn).symm)⟩
  have hp1outYXv : p₁ ∉ Y ∪ (X ∪ {v}) := by
    rintro (hy | hx | hv)
    · exact houtU p₁ (List.mem_of_mem_head? hhead) (Or.inr hy)
    · exact houtU p₁ (List.mem_of_mem_head? hhead) (Or.inl hx)
    · exact hvP (Set.mem_singleton_iff.mp hv ▸ List.mem_of_mem_head? hhead)
  have hp1compYXv : VertexComplete G p₁ (Y ∪ (X ∪ {v})) := fun z hz =>
    hz.elim (hp₁Y z)
      (fun h => h.elim (hp₁X z) (fun hzv => (Set.mem_singleton_iff.mp hzv ▸ hv0).symm))
  exact false_of_even_edges_with_added_vertex G hG Y X hXY.symm hYne hYanti
    v
    (fun h => h.elim (fun hy => hvXY (Or.inr hy)) (fun hx => hvXY (Or.inl hx)))
    hvY hXvanti
    (by simpa [Set.union_assoc, Set.union_left_comm, Set.union_comm] using hXYvanti)
    T (P[a]'ha) pₙ hTfrom.1 hTodd (by rw [hTlen]; omega) hTfrom.2.1 hTfrom.2.2 hToutY
    hToutX hvT haY hTXvuniq p₁ hp1outYXv hp1notT hp1compYXv hp1antiT (hTedgeEq ▸ hRedgeEven)

/-- An odd `Y`-interior antipath from `v` to a neighbour `P[m]` of `v` cannot end at `P[0]`. -/
private theorem pos_index_of_odd_yAntipath {G : SimpleGraph V} {Y : Set V} {P : List V}
    {p₁ v : V} (hhead : P.head? = some p₁) (hp₁Y : VertexComplete G p₁ Y) (hv0 : G.Adj v p₁)
    {m : ℕ} (hm : m < P.length) (SY : List V) (hSY : IsAntipathFrom G SY v (P[m]'hm))
    (hSYint : ∀ z ∈ interior SY, z ∈ Y) (hSYodd : Odd (pathLength SY)) : 0 < m := by
  have h0lt : 0 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  by_contra hc; have hm0 : m = 0 := by omega
  have hpm0 : P[m]'hm = p₁ := (getElem_eq_of_index_eq P hm0 hm h0lt).trans hp0
  have hSYne1 : pathLength SY ≠ 1 := fun hlen1 => by
    have hadjc := isPathFrom_ends_adj_of_length_one hSY hlen1
    rw [SimpleGraph.compl_adj] at hadjc
    exact hadjc.2 (hpm0 ▸ hv0)
  have hlen4 : 4 ≤ SY.length := by
    obtain ⟨r, hr⟩ := hSYodd; rw [pathLength.eq_1] at hr hSYne1; omega
  have hpenY := hSYint (SY[SY.length - 2]'(by omega))
    (getElem_mem_interior hSY.1 (by omega) (by omega) (by omega))
  have hadjc : Gᶜ.Adj (SY[SY.length - 2]'(by omega)) (SY[SY.length - 1]'(by omega)) := by
    have hadj := path_adj_succ hSY.1 (i := SY.length - 2) (by omega)
    have heq : SY[SY.length - 2 + 1]'(by omega) = SY[SY.length - 1]'(by omega) :=
      getElem_eq_of_index_eq SY (by omega) (by omega) (by omega)
    rwa [heq] at hadj
  have hlastSY : SY[SY.length - 1]'(by omega) = p₁ := by
    simpa [hpm0] using getElem_last_of_getLast? hSY.2.2 (by omega)
  rw [hlastSY, SimpleGraph.compl_adj] at hadjc
  exact hadjc.2 (hp₁Y _ hpenY).symm

/-- Under the hypotheses of `nonx_adj_good`, there is no odd antipath with interior in `Y` between
`v` and any neighbour `P[m]` of `v` on `P`. -/
private theorem no_odd_yAntipath_of_adj_first [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {X Y : Set V} {P : List V} {p₁ pₙ v x0 : V}
    (hXY : Disjoint X Y) (hXanti : AnticonnectedSet G X) (hcompl : G.IsCompleteBetween X Y)
    (hP : IsPathList G P) (hlen7 : 7 ≤ P.length) (hevenP : Even (pathLength P))
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ) (houtU : ∀ w ∈ P, w ∉ X ∪ Y)
    (hXuniq : ∀ w ∈ P, VertexComplete G w X ↔ w = p₁ ∨ w = pₙ)
    (hp₁Y : VertexComplete G p₁ Y) (hpₙY : ¬ VertexComplete G pₙ Y)
    (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P) (hvX : ¬ VertexComplete G v X) (hv0 : G.Adj v p₁)
    (hx0X : x0 ∈ X) (hvx0 : ¬ G.Adj v x0)
    (hpenNC : ¬ VertexComplete G (P[P.length - 2]'(by omega)) (Y ∪ {v}))
    (hnvpₙ : ¬ G.Adj v pₙ)
    {j : ℕ} (hj : j < P.length) (hj2 : 2 ≤ j) (hjOdd : Odd j) (hjlast : j < P.length - 1)
    (hYj : VertexComplete G (P[j]'hj) Y)
    {m : ℕ} (hm : m < P.length) (hvm : G.Adj v (P[m]'hm))
    (SY : List V) (hSY : IsAntipathFrom G SY v (P[m]'hm))
    (hSYint : ∀ z ∈ interior SY, z ∈ Y) (hSYodd : Odd (pathLength SY)) : False := by
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have hnd : P.Nodup := hP.nodup
  have hp₁X : VertexComplete G p₁ X := (hXuniq p₁ (List.mem_of_mem_head? hhead)).mpr (Or.inl rfl)
  have hpₙX : VertexComplete G pₙ X := (hXuniq pₙ (List.mem_of_mem_getLast? hlast)).mpr (Or.inr rfl)
  have hvNotX : v ∉ X := fun hx => hvXY (Or.inl hx)
  have hmpos : 0 < m := pos_index_of_odd_yAntipath hhead hp₁Y hv0 hm SY hSY hSYint hSYodd
  have hmlast : m < P.length - 1 := by
    by_contra hc; exact hnvpₙ (hpn ▸ by simpa [show m = P.length - 1 by omega] using hvm)
  have hpmNotX : P[m]'hm ∉ X := fun hx => houtU _ (List.getElem_mem hm) (Or.inl hx)
  have hpmX : ¬ VertexComplete G (P[m]'hm) X := fun hc => by
    rcases (hXuniq _ (List.getElem_mem hm)).mp hc with he | he
    · rw [← hp0] at he; have := hnd.getElem_inj_iff.mp he; omega
    · rw [← hpn] at he; have := hnd.getElem_inj_iff.mp he; omega
  have miss_of_not_complete : ∀ {z : V} {A : Set V},
      ¬ VertexComplete G z A → ∃ x ∈ A, ¬ G.Adj z x :=
    fun hn => by by_contra hc; push Not at hc; exact hn hc
  obtain ⟨SX, hSX, hSXint⟩ := exists_antipath_interior_in hXanti hvNotX hpmNotX
    (miss_of_not_complete hvX) (miss_of_not_complete hpmX)
  have hpar := even_add_pathLength_of_two_antipaths hBerge hXY hcompl hvm hvNotX hpmNotX
    hSY hSYint hSX hSXint
  have hSXodd : Odd (pathLength SX) := by
    rw [Nat.even_iff] at hpar; rw [Nat.odd_iff] at hSYodd ⊢; omega
  have hmNear : m = P.length - 2 := by
    by_contra hne
    have hpnm : ¬ G.Adj pₙ (P[m]'hm) := by
      rw [← hpn]; exact path_not_adj_of_gap hP hnlt hm (by omega) (by omega)
    have hSXeven := even_pathLength_of_witness hBerge hvm hpₙX (fun hadj => hnvpₙ hadj.symm) hpnm
      (fun he => hvP (he ▸ List.mem_of_mem_getLast? hlast))
      (by rw [← hpn]; exact path_ne_of_ne_index hP hnlt hm (by omega)) hSX hSXint
    exact (Nat.not_even_iff_odd.mpr hSXodd) hSXeven
  have hmOdd : Odd m := by
    rw [hmNear, Nat.odd_iff]; rw [pathLength.eq_1, Nat.even_iff] at hevenP; omega
  have hcoverY : ∀ z : V, VertexComplete G z Y → G.Adj z v ∨ G.Adj z (P[m]'hm) := fun z hzY => by
    by_cases hzv : z = v
    · exact Or.inr (hzv ▸ hvm)
    by_cases hzm : z = P[m]'hm
    · exact Or.inl (hzm ▸ hvm.symm)
    by_contra hnone; push Not at hnone
    exact (Nat.not_even_iff_odd.mpr hSYodd)
      (even_pathLength_of_witness hBerge hvm hzY hnone.1 hnone.2 hzv hzm hSY hSYint)
  have hvj : G.Adj v (P[j]'hj) := by
    rcases hcoverY _ hYj with hjv | hjm
    · exact hjv.symm
    · by_cases hjmEq : j = m
      · simpa [hjmEq] using hvm
      · have hidx := (hP.adj_iff hj hm).mp hjm; rw [Nat.odd_iff] at hjOdd hmOdd; omega
  have hjNotN1 : j ≠ P.length - 2 := fun he => hpenNC fun z hz => by
    rcases hz with hzY | hzv
    · simpa [he] using hYj z hzY
    · rw [Set.mem_singleton_iff.mp hzv]; simpa [he] using hvj.symm
  have hjGap : j + 3 ≤ P.length - 1 := by
    rw [Nat.odd_iff] at hjOdd; rw [pathLength.eq_1, Nat.even_iff] at hevenP; omega
  let U : List V := (P.drop j).take ((P.length - 1) - j + 1)
  obtain ⟨hUfrom, hUlen, hUoutX, hUoutY, hvU, hUXlast, hp1notU, hp1antiU, hUlast1⟩ :=
    suffix_slice_properties hP hhead hlast houtU hXuniq hvP hj hj2 hjlast
  have hUoutYv : ∀ z ∈ U, z ∉ Y ∪ {v} := fun z hz h =>
    h.elim (hUoutY z hz) (fun hzv => hvU (Set.mem_singleton_iff.mp hzv ▸ hz))
  have hjYv : VertexComplete G (P[j]'hj) (Y ∪ {v}) := fun z hz =>
    hz.elim (hYj z) (fun hzv => (Set.mem_singleton_iff.mp hzv ▸ hvj).symm)
  have hp1outXYv : p₁ ∉ X ∪ (Y ∪ {v}) := by
    rintro (hx | hy | hzv)
    · exact houtU p₁ (List.mem_of_mem_head? hhead) (Or.inl hx)
    · exact houtU p₁ (List.mem_of_mem_head? hhead) (Or.inr hy)
    · exact hvP (Set.mem_singleton_iff.mp hzv ▸ List.mem_of_mem_head? hhead)
  have hp1compXYv : VertexComplete G p₁ (X ∪ (Y ∪ {v})) := fun z hz =>
    hz.elim (hp₁X z)
      (fun h => h.elim (hp₁Y z) (fun hzv => (Set.mem_singleton_iff.mp hzv ▸ hv0).symm))
  exact penultimate_not_adj_of_two_edge_antipath G hG U (P[j]'hj) (P[P.length - 2]'(by omega)) pₙ
    hUfrom.1 (by rw [hUlen]; omega) hUfrom.2.1 hUfrom.2.2 (hUlast1 (by omega)) (Y ∪ {v}) X hUoutYv
    hUoutX hXanti hjYv hUXlast p₁ (by simpa [Set.union_comm] using hp1outXYv) hp1notU
    (by simpa [Set.union_comm] using hp1compXYv) hp1antiU
    (fun h => hpₙY (fun y hy => h y (Or.inl hy))) x0 v hx0X (Or.inr rfl)
    (fun h => hnvpₙ h.symm) hvx0 (hpₙX x0 hx0X) (by simpa [hmNear] using hvm.symm)

/-- Replacing the prefix of `P` before the last neighbour `P[k]` of `v` with `[p₁, v]` produces an
induced path from `p₁` to `pₙ` whose only `X`-complete vertices are `p₁` and `pₙ`. -/
private theorem prefix_shortcut_isPathFrom {G : SimpleGraph V} {X : Set V} {P : List V}
    {p₁ pₙ v : V}
    (hP : IsPathList G P) (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hXuniq : ∀ w ∈ P, VertexComplete G w X ↔ w = p₁ ∨ w = pₙ)
    (hvP : v ∉ P) (hvX : ¬ VertexComplete G v X) (hv0 : G.Adj v p₁)
    {k : ℕ} (hk : k < P.length) (hk2 : 2 ≤ k) (hkLast : k < P.length - 1) (hvk : G.Adj v (P[k]'hk))
    (hext : ∀ (t : ℕ) (ht : t < P.length), G.Adj v (P[t]'ht) → t ≤ k) :
    IsPathFrom G (p₁ :: v :: (P.drop k).take ((P.length - 1) - k + 1)) p₁ pₙ ∧
      ∀ z ∈ p₁ :: v :: (P.drop k).take ((P.length - 1) - k + 1),
        VertexComplete G z X ↔ z = p₁ ∨ z = pₙ := by
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have hnd : P.Nodup := hP.nodup
  have hp₁X : VertexComplete G p₁ X := (hXuniq p₁ (List.mem_of_mem_head? hhead)).mpr (Or.inl rfl)
  let Suf : List V := (P.drop k).take ((P.length - 1) - k + 1)
  have hSufFrom : IsPathFrom G Suf (P[k]'hk) pₙ := by
    have hs := isPathFrom_slice hP hkLast hnlt; rw [hpn] at hs; simpa [Suf] using hs
  have hvSuf : v ∉ Suf := fun hz => hvP (List.drop_subset _ _ (List.take_subset _ _ hz))
  have hvSufOther : ∀ z ∈ Suf, z ≠ P[k]'hk → ¬ G.Adj v z := fun z hz hzne hadj => by
    obtain ⟨t, ht, hkt, -, rfl⟩ := (mem_slice_iff P (show k ≤ P.length - 1 by omega) hnlt).mp hz
    have htk := hext t ht hadj
    exact hzne (getElem_eq_of_index_eq P (by omega) ht hk)
  have hvSufFrom : IsPathFrom G (v :: Suf) v pₙ := isPathFrom_cons hSufFrom hvk hvSuf hvSufOther
  have hp1neV : p₁ ≠ v := fun he => hvP (he ▸ List.mem_of_mem_head? hhead)
  have hp1notSuf : p₁ ∉ Suf := fun hz => by
    obtain ⟨t, ht, hkt, -, heq⟩ := (mem_slice_iff P (show k ≤ P.length - 1 by omega) hnlt).mp hz
    rw [← hp0] at heq; have := hnd.getElem_inj_iff.mp heq; omega
  have hp1Other : ∀ z ∈ v :: Suf, z ≠ v → ¬ G.Adj p₁ z := fun z hz hzv => by
    rcases List.mem_cons.mp hz with rfl | hz
    · exact absurd rfl hzv
    · obtain ⟨t, ht, hkt, -, rfl⟩ := (mem_slice_iff P (show k ≤ P.length - 1 by omega) hnlt).mp hz
      rw [← hp0]; exact path_not_adj_of_gap hP h0lt ht (by omega) (by omega)
  have hBfrom : IsPathFrom G (p₁ :: v :: Suf) p₁ pₙ :=
    isPathFrom_cons hvSufFrom hv0.symm
      (by simp only [List.mem_cons, not_or]; exact ⟨hp1neV, hp1notSuf⟩) hp1Other
  refine ⟨hBfrom, fun z hz => ?_⟩
  rcases List.mem_cons.mp hz with rfl | hz
  · exact ⟨fun _ => Or.inl rfl, fun _ => hp₁X⟩
  rcases List.mem_cons.mp hz with rfl | hzS
  · exact ⟨fun hc => absurd hc hvX,
      fun h => h.elim (fun he => absurd he.symm hp1neV)
        (fun he => absurd (he ▸ List.mem_of_mem_getLast? hlast) hvP)⟩
  have hzP := List.drop_subset k P (List.take_subset _ (P.drop k) hzS)
  refine ⟨fun hzX => ?_, fun h => h.elim (fun hz1 => (hp1notSuf (hz1 ▸ hzS)).elim)
    (fun hzn => (hXuniq z hzP).mpr (Or.inr hzn))⟩
  rcases (hXuniq z hzP).mp hzX with hz1 | hzn
  · exact (hp1notSuf (hz1 ▸ hzS)).elim
  · exact Or.inr hzn

/-- Under the hypotheses of `nonx_adj_good`, the last neighbour `P[k]` of `v` on `P` lies strictly
after the last `Y`-complete vertex `P[j]`. -/
private theorem last_yComplete_lt_last_nbr [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {X Y : Set V} {P : List V} {p₁ pₙ v : V} (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P) (hvY : ¬ VertexComplete G v Y) (hvX : ¬ VertexComplete G v X)
    (hv0 : G.Adj v p₁) (hlen7 : 7 ≤ P.length)
    (hpenNC : ¬ VertexComplete G (P[P.length - 2]'(by omega)) (Y ∪ {v}))
    (hnvpₙ : ¬ G.Adj v pₙ)
    {i j k : ℕ} (hi : i < P.length) (hj : j < P.length) (hk : k < P.length)
    (h1i : 1 ≤ i) (hik : i < k) (hYi : VertexComplete G (P[i]'hi) Y)
    (hYj : VertexComplete G (P[j]'hj) Y) (hvk : G.Adj v (P[k]'hk))
    (hext : ∀ (t : ℕ) (ht : t < P.length), G.Adj v (P[t]'ht) → t ≤ k) : j < k := by
  classical
  obtain ⟨hP, -, -, houtU, hXuniq, hp₁Y, hpₙY, -, -⟩ :=
    pseudowheel_basic_facts G hG X Y P p₁ pₙ hopt.1 hhead hlast
  obtain ⟨hXY, hXne, hYne, hXanti, hYanti, hcompl⟩ := hopt.1.1
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have hnd : P.Nodup := hP.nodup
  by_contra hc; have hkj : k ≤ j := by omega
  have hkLast : k < P.length - 1 := by
    by_contra h; exact hnvpₙ (hpn ▸ by simpa [show k = P.length - 1 by omega] using hvk)
  have hkN2 : k ≤ P.length - 3 := by
    by_contra hc2; have hkeq : k = P.length - 2 := by omega
    have hjLast : j < P.length - 1 := by
      by_contra hc3; exact hpₙY (hpn ▸ by simpa [show j = P.length - 1 by omega] using hYj)
    have hjeq : j = P.length - 2 := by omega
    exact hpenNC fun z hz => by
      rcases hz with hzY | hzv
      · simpa [hjeq] using hYj z hzY
      · rw [Set.mem_singleton_iff.mp hzv]; simpa [hkeq] using hvk.symm
  let Suf : List V := (P.drop k).take ((P.length - 1) - k + 1)
  let B : List V := p₁ :: v :: Suf
  obtain ⟨hBfrom, hBX⟩ := prefix_shortcut_isPathFrom hP hhead hlast hXuniq hvP hvX hv0
    hk (by omega) hkLast hvk hext
  have hBlen : B.length = P.length - k + 2 := by
    simp only [B, Suf, List.length_cons, List.length_take, List.length_drop]; omega
  have hBout : ∀ z ∈ B, z ∉ X ∧ z ∉ Y := fun z hz => by
    rcases List.mem_cons.mp hz with hz1 | hz
    · subst z; have hp := List.mem_of_mem_head? hhead
      exact ⟨fun hx => houtU p₁ hp (Or.inl hx), fun hy => houtU p₁ hp (Or.inr hy)⟩
    rcases List.mem_cons.mp hz with hzv | hzS
    · subst z; exact ⟨fun hx => hvXY (Or.inl hx), fun hy => hvXY (Or.inr hy)⟩
    have hzP := List.drop_subset k P (List.take_subset _ (P.drop k) hzS)
    exact ⟨fun hx => houtU z hzP (Or.inl hx), fun hy => houtU z hzP (Or.inr hy)⟩
  have hBj : P[j]'hj ∈ B := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    ((mem_slice_iff P (show k ≤ P.length - 1 by omega) hnlt).mpr ⟨j, hj, hkj, by omega, rfl⟩))
  have hBpw : IsPseudowheel G X Y B :=
    isPseudowheel_mk hXY hXne hYne hXanti hYanti hcompl hBfrom rfl hBout (by rw [hBlen]; omega)
      hBX hp₁Y ⟨P[j]'hj, hBj,
        (fun he => by rw [← hp0] at he; have := hnd.getElem_inj_iff.mp he; omega), hYj⟩
      hvY hpₙY
  have hsubY : {z : V | z ∈ B ∧ VertexComplete G z Y} ⊆
      {z : V | z ∈ P ∧ VertexComplete G z Y} := by
    rintro z ⟨hzB, hzY⟩; refine ⟨?_, hzY⟩
    rcases List.mem_cons.mp hzB with rfl | hz
    · exact List.mem_of_mem_head? hhead
    rcases List.mem_cons.mp hz with rfl | hzS
    · exact (hvY hzY).elim
    exact List.drop_subset k P (List.take_subset _ (P.drop k) hzS)
  have hiNotB : P[i]'hi ∉ B := fun hzB => by
    rcases List.mem_cons.mp hzB with he | hz
    · rw [← hp0] at he; have := hnd.getElem_inj_iff.mp he; omega
    rcases List.mem_cons.mp hz with he | hzS
    · exact hvP (he ▸ List.getElem_mem hi)
    obtain ⟨t, ht, hkt, -, he⟩ := (mem_slice_iff P (show k ≤ P.length - 1 by omega) hnlt).mp hzS
    have := hnd.getElem_inj_iff.mp he; omega
  exact hopt.2.1 ⟨X, Y, B, hBpw, Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset hsubY).mpr
    ⟨P[i]'hi, ⟨List.getElem_mem hi, hYi⟩, fun hz => hiNotB hz.1⟩) (Set.toFinite _)⟩

/-- Under the hypotheses of `nonx_adj_good`, the window path `Q` has odd length. -/
private theorem odd_pathLength_of_window_path [Finite V] {G : SimpleGraph V} (hF5 : InF5 G)
    {X Y : Set V} {P Q : List V} {p₁ v q : V}
    (hYanti : AnticonnectedSet G Y) (hP : IsPathList G P) (hlen7 : 7 ≤ P.length)
    (hhead : P.head? = some p₁) (houtU : ∀ w ∈ P, w ∉ X ∪ Y) (hp₁Y : VertexComplete G p₁ Y)
    (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P) (hv0 : G.Adj v p₁)
    {i j tQ : ℕ} (h1i : 1 ≤ i) (htQ : tQ < P.length) (hvtQ : G.Adj v (P[tQ]'htQ))
    (hQ : IsPathFrom G Q v q) (hQ1lt : 1 < Q.length) (hvq : v ≠ q)
    (hqY : VertexComplete G q Y) (hQ1eq : P[tQ]'htQ = Q[1]'hQ1lt)
    (hQY : ∀ w ∈ Q, VertexComplete G w Y ↔ w = q)
    (hQsub : ∀ w ∈ Q, w ≠ v → ∃ (t : ℕ) (ht : t < P.length), i < t ∧ t < j ∧ (P[t]'ht) = w)
    (hnoOddAnti : ∀ (m : ℕ) (hm : m < P.length), G.Adj v (P[m]'hm) →
      ∀ S : List V, IsAntipathFrom G S v (P[m]'hm) →
        (∀ z ∈ interior S, z ∈ Y) → Odd (pathLength S) → False) : Odd (pathLength Q) := by
  have h0lt : 0 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hnd : P.Nodup := hP.nodup
  have hqQ : q ∈ Q := List.mem_of_mem_getLast? hQ.2.2
  by_contra hnotOdd
  have hQeven : Even (pathLength Q) := Nat.not_odd_iff_even.mp hnotOdd
  have hp1notQ : p₁ ∉ Q := fun hz => by
    by_cases he : p₁ = v
    · exact hvP (he ▸ List.mem_of_mem_head? hhead)
    obtain ⟨t, ht, hit, -, heq⟩ := hQsub p₁ hz he
    rw [← hp0] at heq; have := hnd.getElem_inj_iff.mp heq; omega
  have hp1Qother : ∀ z ∈ Q, z ≠ v → ¬ G.Adj p₁ z := fun z hz hzv => by
    obtain ⟨t, ht, hit, -, rfl⟩ := hQsub z hz hzv
    rw [← hp0]; exact path_not_adj_of_gap hP h0lt ht (by omega) (by omega)
  let A : List V := p₁ :: Q
  have hAfrom : IsPathFrom G A p₁ q := by
    simpa [A] using isPathFrom_cons hQ hv0.symm hp1notQ hp1Qother
  have hAlen : pathLength A = pathLength Q + 1 := by
    rw [pathLength.eq_1, pathLength.eq_1, List.length_cons]; omega
  have hAodd : Odd (pathLength A) := by
    rw [hAlen, Nat.odd_iff]; rw [Nat.even_iff] at hQeven; omega
  have hAY : ∀ z ∈ A, VertexComplete G z Y ↔ z = p₁ ∨ z = q := fun z hz => by
    rcases List.mem_cons.mp hz with rfl | hzQ
    · exact ⟨fun _ => Or.inl rfl, fun _ => hp₁Y⟩
    · exact ⟨fun hzY => Or.inr ((hQY z hzQ).mp hzY),
        fun h => h.elim (fun he => (hp1notQ (he ▸ hzQ)).elim) (hQY z hzQ).mpr⟩
  have hAoutY : ∀ z ∈ A, z ∉ Y := fun z hz hzY => by
    rcases List.mem_cons.mp hz with hz1 | hzQ
    · subst z; exact houtU p₁ (List.mem_of_mem_head? hhead) (Or.inr hzY)
    by_cases hzv : z = v
    · exact hvXY (Or.inr (hzv ▸ hzY))
    obtain ⟨t, ht, -, -, rfl⟩ := hQsub z hzQ hzv
    exact houtU _ (List.getElem_mem ht) (Or.inr hzY)
  have hp1q : ¬ G.Adj p₁ q := by
    obtain ⟨t, ht, hit, -, heq⟩ := hQsub q hqQ hvq.symm
    rw [← heq, ← hp0]; exact path_not_adj_of_gap hP h0lt ht (by omega) (by omega)
  rcases complete_edge_or_short_of_odd_path G hF5 A p₁ q hAfrom hAodd Y
      (fun y hy hyA => hAoutY y hyA hy) hYanti hp₁Y hqY with
      ⟨u, hu, w, hw, huw, huY, hwY⟩ | ⟨hAthree, c, d, hInt, SY, hSY, hSYodd, hSYint⟩
  · rcases (hAY u hu).mp huY with rfl | rfl <;> rcases (hAY w hw).mp hwY with rfl | rfl
    · exact G.irrefl huw
    · exact hp1q huw
    · exact hp1q huw.symm
    · exact G.irrefl huw
  · have hQlen3 : Q.length = 3 := by rw [hAlen, pathLength.eq_1] at hAthree; omega
    obtain ⟨q0, q1, q2, hQeq⟩ := length_eq_three hQlen3
    have hq0 : q0 = v := by rw [hQeq] at hQ; exact Option.some_injective _ hQ.2.1
    have hq2 : q2 = q := by rw [hQeq] at hQ; simpa using Option.some_injective _ hQ.2.2
    have hq1 : q1 = Q[1]'hQ1lt := by simp [hQeq]
    have hAshape : A = [p₁, v, q1, q] := by dsimp only [A]; rw [hQeq, hq0, hq2]
    rw [hAshape] at hInt
    dsimp only [interior, List.tail_cons, List.dropLast_cons_of_ne_nil] at hInt
    have hpair := List.cons.inj hInt
    have htail := List.cons.inj hpair.2
    exact hnoOddAnti tQ htQ hvtQ SY
      (by simpa [hpair.1.symm, htail.1.symm.trans hq1, hQ1eq] using hSY) hSYint hSYodd

/-- Under the hypotheses of `nonx_adj_good`, the index `k` of the last neighbour of `v` on `P` is
even. -/
private theorem even_last_nbr_index [Finite V] {G : SimpleGraph V} (hF5 : InF5 G)
    {X Y : Set V} {P : List V} {p₁ pₙ v : V}
    (hXY : Disjoint X Y) (hXanti : AnticonnectedSet G X) (hYanti : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    (hP : IsPathList G P) (hlen7 : 7 ≤ P.length) (hevenP : Even (pathLength P))
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ) (houtU : ∀ w ∈ P, w ∉ X ∪ Y)
    (hXuniq : ∀ w ∈ P, VertexComplete G w X ↔ w = p₁ ∨ w = pₙ)
    (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P) (hvY : ¬ VertexComplete G v Y) (hvX : ¬ VertexComplete G v X)
    (hv0 : G.Adj v p₁)
    (hpenNC : ¬ VertexComplete G (P[P.length - 2]'(by omega)) (Y ∪ {v}))
    (hnvpₙ : ¬ G.Adj v pₙ)
    (hnoOddAnti : ∀ (m : ℕ) (hm : m < P.length), G.Adj v (P[m]'hm) →
      ∀ S : List V, IsAntipathFrom G S v (P[m]'hm) →
        (∀ z ∈ interior S, z ∈ Y) → Odd (pathLength S) → False)
    {k : ℕ} (hk : k < P.length) (hk2 : 2 ≤ k) (hvk : G.Adj v (P[k]'hk))
    (hext : ∀ (t : ℕ) (ht : t < P.length), G.Adj v (P[t]'ht) → t ≤ k) : Even k := by
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hF5
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have hp₁X : VertexComplete G p₁ X := (hXuniq p₁ (List.mem_of_mem_head? hhead)).mpr (Or.inl rfl)
  have hpₙX : VertexComplete G pₙ X := (hXuniq pₙ (List.mem_of_mem_getLast? hlast)).mpr (Or.inr rfl)
  apply Nat.not_odd_iff_even.mp; intro hkOdd
  have hkLast : k < P.length - 1 := by
    by_contra hc; exact hnvpₙ (hpn ▸ by simpa [show k = P.length - 1 by omega] using hvk)
  let Suf : List V := (P.drop k).take ((P.length - 1) - k + 1)
  let B : List V := p₁ :: v :: Suf
  obtain ⟨hBfrom, hBX⟩ := prefix_shortcut_isPathFrom hP hhead hlast hXuniq hvP hvX hv0
    hk hk2 hkLast hvk hext
  have hBlen : pathLength B = (P.length - 1) - k + 2 := by
    rw [pathLength.eq_1]
    simp only [B, Suf, List.length_cons, List.length_take, List.length_drop]; omega
  have hBodd : Odd (pathLength B) := by
    rw [hBlen, Nat.odd_iff]
    rw [pathLength.eq_1, Nat.even_iff] at hevenP; rw [Nat.odd_iff] at hkOdd; omega
  have hBoutX : ∀ z ∈ B, z ∉ X := fun z hz => by
    rcases List.mem_cons.mp hz with hz1 | hz
    · subst z; exact fun hx => houtU p₁ (List.mem_of_mem_head? hhead) (Or.inl hx)
    rcases List.mem_cons.mp hz with hzv | hzS
    · subst z; exact fun hx => hvXY (Or.inl hx)
    exact fun hx => houtU z (List.drop_subset _ _ (List.take_subset _ _ hzS)) (Or.inl hx)
  rcases complete_edge_or_short_of_odd_path G hF5 B p₁ pₙ hBfrom hBodd X
      (fun x hx hxB => hBoutX x hxB hx) hXanti hp₁X hpₙX with
      ⟨u, hu, w, hw, huw, huX, hwX⟩ | ⟨hBthree, c, d, hInt, SX, hSX, hSXodd, hSXint⟩
  · rcases (hBX u hu).mp huX with rfl | rfl <;> rcases (hBX w hw).mp hwX with rfl | rfl
    · exact G.irrefl huw
    · exact not_adj_of_two_le_pathLength hBfrom (by rw [hBlen]; omega) huw
    · exact not_adj_of_two_le_pathLength hBfrom (by rw [hBlen]; omega) huw.symm
    · exact G.irrefl huw
  · have hkNear : k = P.length - 2 := by rw [hBlen] at hBthree; omega
    have hSufFrom : IsPathFrom G Suf (P[k]'hk) pₙ := by
      have hs := isPathFrom_slice hP hkLast hnlt; rw [hpn] at hs; simpa [Suf] using hs
    have hSlen : Suf.length = 2 := by
      dsimp only [Suf]; rw [length_slice P (show k ≤ P.length - 1 by omega) hnlt]; omega
    obtain ⟨s0, s1, hSeq⟩ := List.length_eq_two.mp hSlen
    have hs0 : s0 = P[k]'hk := Option.some_injective _ (by simpa [hSeq] using hSufFrom.2.1)
    have hs1 : s1 = pₙ := Option.some_injective _ (by simpa [hSeq] using hSufFrom.2.2)
    have hBshape : B = [p₁, v, P[k]'hk, pₙ] := by dsimp only [B]; rw [hSeq, hs0, hs1]
    rw [hBshape] at hInt
    dsimp only [interior, List.tail_cons, List.dropLast_cons_of_ne_nil] at hInt
    have hpair := List.cons.inj hInt
    have htail := List.cons.inj hpair.2
    have hPkNotY : ¬ VertexComplete G (P[k]'hk) Y := fun hkY => hpenNC fun z hz => by
      rcases hz with hzY | hzv
      · simpa [hkNear] using hkY z hzY
      · rw [Set.mem_singleton_iff.mp hzv]; simpa [hkNear] using hvk.symm
    obtain ⟨SY, hSY, hSYint⟩ := exists_antipath_interior_in hYanti (fun hy => hvXY (Or.inr hy))
      (fun hy => houtU _ (List.getElem_mem hk) (Or.inr hy))
      (by by_contra hc; push Not at hc; exact hvY hc)
      (by by_contra hc; push Not at hc; exact hPkNotY hc)
    have hpar := even_add_pathLength_of_two_antipaths hBerge hXY hcompl hvk
      (fun hx => hvXY (Or.inl hx)) (fun hx => houtU _ (List.getElem_mem hk) (Or.inl hx)) hSY hSYint
      (by simpa [hpair.1.symm, htail.1.symm] using hSX) hSXint
    have hSYodd : Odd (pathLength SY) := by
      rw [Nat.even_iff] at hpar; rw [Nat.odd_iff] at hSXodd ⊢; omega
    exact hnoOddAnti k hk hvk SY hSY hSYint hSYodd

/-- Gluing `Q.reverse` to `P.drop k` gives an even path of length `> 2` between `q` and `pₙ`,
contradicting `length_two_and_antipaths_of_even_path`. -/
private theorem false_of_odd_window_path_and_even_last_nbr [Finite V] {G : SimpleGraph V}
    (hF5 : InF5 G) {X Y : Set V} {P Q : List V} {p₁ pₙ v q : V}
    (hXY : Disjoint X Y) (hXanti : AnticonnectedSet G X) (hYanti : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    (hP : IsPathList G P) (hlen7 : 7 ≤ P.length) (hevenP : Even (pathLength P))
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hXuniq : ∀ w ∈ P, VertexComplete G w X ↔ w = p₁ ∨ w = pₙ)
    (hvP : v ∉ P) (hvX : ¬ VertexComplete G v X) (hnvpₙ : ¬ G.Adj v pₙ)
    {i j k : ℕ} (h1i : 1 ≤ i) (hk : k < P.length) (hjk : j < k) (hkEven : Even k)
    (hvk : G.Adj v (P[k]'hk))
    (hext : ∀ (t : ℕ) (ht : t < P.length), G.Adj v (P[t]'ht) → t ≤ k)
    (hminmax : ∀ (t : ℕ) (ht : t < P.length), 1 ≤ t →
      VertexComplete G (P[t]'ht) Y → i ≤ t ∧ t ≤ j)
    (hQ : IsPathFrom G Q v q) (hQlen1 : 1 ≤ pathLength Q) (hQodd : Odd (pathLength Q))
    (hQY : ∀ w ∈ Q, VertexComplete G w Y ↔ w = q)
    (hQsub : ∀ w ∈ Q, w ≠ v → ∃ (t : ℕ) (ht : t < P.length), i < t ∧ t < j ∧ (P[t]'ht) = w) :
    False := by
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have hnd : P.Nodup := hP.nodup
  have hpₙX : VertexComplete G pₙ X := (hXuniq pₙ (List.mem_of_mem_getLast? hlast)).mpr (Or.inr rfl)
  have hqQ : q ∈ Q := List.mem_of_mem_getLast? hQ.2.2
  have hkLast : k < P.length - 1 := by
    by_contra hc; exact hnvpₙ (hpn ▸ by simpa [show k = P.length - 1 by omega] using hvk)
  let Suf : List V := (P.drop k).take ((P.length - 1) - k + 1)
  have hSufFrom : IsPathFrom G Suf (P[k]'hk) pₙ := by
    have hs := isPathFrom_slice hP hkLast hnlt; rw [hpn] at hs; simpa [Suf] using hs
  have hQrev : IsPathFrom G Q.reverse q v := isPathFrom_reverse hQ
  have hQSdisj : ∀ z ∈ Q.reverse, z ∉ Suf := fun z hzQ hzS => by
    have hzQ' := List.mem_reverse.mp hzQ
    by_cases hzv : z = v
    · exact hvP (hzv ▸ List.drop_subset _ _ (List.take_subset _ _ hzS))
    obtain ⟨t, ht, -, htj, heq⟩ := hQsub z hzQ' hzv
    obtain ⟨s, hs, hks, -, heq'⟩ := (mem_slice_iff P (show k ≤ P.length - 1 by omega) hnlt).mp hzS
    have := hnd.getElem_inj_iff.mp (heq.trans heq'.symm); omega
  have hQScross : ∀ x ∈ Q.reverse, ∀ z ∈ Suf, G.Adj x z ↔ x = v ∧ z = P[k]'hk :=
      fun x hxQ z hzS => by
    have hxQ' := List.mem_reverse.mp hxQ
    obtain ⟨s, hs, hks, -, heqS⟩ := (mem_slice_iff P (show k ≤ P.length - 1 by omega) hnlt).mp hzS
    by_cases hxv : x = v
    · subst x
      refine ⟨fun hadj => ?_, fun ⟨_, h⟩ => h ▸ hvk⟩
      have hsk := hext s hs (heqS ▸ hadj)
      exact ⟨rfl, heqS ▸ getElem_eq_of_index_eq P (by omega) hs hk⟩
    · obtain ⟨t, ht, -, htj, heqQ⟩ := hQsub x hxQ' hxv
      refine ⟨fun hadj => ?_, fun ⟨he, _⟩ => absurd he hxv⟩
      rw [← heqQ, ← heqS] at hadj
      exact (path_not_adj_of_gap hP ht hs (by omega) (by omega) hadj).elim
  let R : List V := Q.reverse ++ Suf
  have hRfrom : IsPathFrom G R q pₙ := by simpa [R] using glue_path hQrev hSufFrom hQSdisj hQScross
  have hSufLen : Suf.length = (P.length - 1) - k + 1 := by
    dsimp only [Suf]; rw [length_slice P (show k ≤ P.length - 1 by omega) hnlt]
  have hRlen : pathLength R = pathLength Q + 1 + ((P.length - 1) - k) := by
    have hQlenpos : 1 ≤ Q.length := by rw [pathLength.eq_1] at hQlen1; omega
    rw [pathLength.eq_1, pathLength.eq_1, List.length_append, List.length_reverse, hSufLen]; omega
  have hReven : Even (pathLength R) := by
    rw [hRlen, Nat.even_iff]; rw [Nat.odd_iff] at hQodd
    rw [Nat.even_iff] at hkEven hevenP; rw [pathLength.eq_1] at hevenP; omega
  have hRX : ∀ z ∈ R, VertexComplete G z X ↔ z = pₙ := fun z hz => by
    rcases List.mem_append.mp hz with hzQ | hzS
    · have hzQ' := List.mem_reverse.mp hzQ
      refine ⟨fun hzX => ?_, fun hzp =>
        (hQSdisj pₙ (hzp ▸ hzQ) (List.mem_of_mem_getLast? hSufFrom.2.2)).elim⟩
      by_cases hzv : z = v
      · exact (hvX (hzv ▸ hzX)).elim
      obtain ⟨t, ht, hit, htj, rfl⟩ := hQsub z hzQ' hzv
      rcases (hXuniq _ (List.getElem_mem ht)).mp hzX with hp | hn
      · rw [← hp0] at hp; have := hnd.getElem_inj_iff.mp hp; omega
      · rw [← hpn] at hn; have := hnd.getElem_inj_iff.mp hn; omega
    · have hzP := List.drop_subset k P (List.take_subset _ (P.drop k) hzS)
      refine ⟨fun hzX => ?_, fun h => h ▸ hpₙX⟩
      rcases (hXuniq z hzP).mp hzX with hz1 | hzn
      · obtain ⟨t, ht, hkt, -, heq⟩ :=
          (mem_slice_iff P (show k ≤ P.length - 1 by omega) hnlt).mp hzS
        rw [← hp0] at hz1; have := hnd.getElem_inj_iff.mp (heq.trans hz1); omega
      · exact hzn
  have hRY : ∀ z ∈ R, VertexComplete G z Y ↔ z = q := fun z hz => by
    rcases List.mem_append.mp hz with hzQ | hzS
    · exact hQY z (List.mem_reverse.mp hzQ)
    · refine ⟨fun hzY => ?_, fun hzq => (hQSdisj q (List.mem_reverse.mpr hqQ) (hzq ▸ hzS)).elim⟩
      obtain ⟨t, ht, hkt, -, rfl⟩ := (mem_slice_iff P (show k ≤ P.length - 1 by omega) hnlt).mp hzS
      have htj := (hminmax t ht (by omega) hzY).2; omega
  obtain ⟨hRtwo, -⟩ := length_two_and_antipaths_of_even_path G hF5 Y X hXY.symm hYanti hXanti
    (fun y hy x hx => (hcompl hx hy).symm) R q pₙ hRfrom.1 hReven (by rw [hRlen]; omega)
    hRfrom.2.1 hRfrom.2.2 hRY hRX
  rw [hRlen] at hRtwo; omega

/-- A non-`X`-complete vertex adjacent to `p₁` has a covering subpath on `P`. -/
private theorem nonx_adj_good [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ v : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P) (hvY : ¬ VertexComplete G v Y)
    (hvX : ¬ VertexComplete G v X) (hv0 : G.Adj v p₁) :
    VertexHasCoveringSubpath G X Y P p₁ pₙ v := by
  classical
  by_contra hbad
  obtain ⟨hP, hlen7, hevenP, houtU, hXuniq, hp₁Y, hpₙY, hP1Y, hYex⟩ :=
    pseudowheel_basic_facts G hG X Y P p₁ pₙ hopt.1 hhead hlast
  obtain ⟨hXY, hXne, hYne, hXanti, hYanti, hcompl⟩ := hopt.1.1
  have ⟨⟨hF5, _⟩, _⟩ := hG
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
  rcases vertexHasCoveringSubpath_or_exists_path G hG X Y P p₁ pₙ v hopt hhead hlast hvXY hvP hvY
      i j hi hj h1i hYi hYj hminmax with hdone | ⟨Q, q, hQ, hQY, hQsub⟩
  · exact hbad hdone
  have hqY : VertexComplete G q Y := (hQY q (List.mem_of_mem_getLast? hQ.2.2)).mpr rfl
  have hvq : v ≠ q := fun he => hvY (he ▸ hqY)
  have hQlen1 : 1 ≤ pathLength Q := by
    rw [pathLength.eq_1]; have hQpos := path_length_pos hQ.1; by_contra hc
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (show Q.length = 1 by omega)
    rw [hx] at hQ; exact hvq (by simpa using hQ.2.1.symm.trans hQ.2.2)
  have hQ1lt : 1 < Q.length := by rw [pathLength.eq_1] at hQlen1; omega
  have hQ0 : Q[0]'(by omega) = v := getElem_zero_of_head? hQ.2.1 (by omega)
  have hQ1ne : Q[1]'hQ1lt ≠ v := fun he => by
    have := (hQ.1.nodup).getElem_inj_iff.mp (he.trans hQ0.symm); omega
  obtain ⟨tQ, htQ, hitQ, htQj, hQ1eq⟩ := hQsub _ (List.getElem_mem hQ1lt) hQ1ne
  have hvtQ : G.Adj v (P[tQ]'htQ) := by rw [hQ1eq, ← hQ0]; exact path_adj_succ hQ.1 hQ1lt
  obtain ⟨_, k, _, hk, -, _, _, hvkEx, hext0⟩ := exists_minmax_index P.length 0
    (fun t => ∃ ht : t < P.length, G.Adj v (P[t]'ht))
    ⟨0, h0lt, Nat.zero_le _, h0lt, by simpa [hp0] using hv0⟩
  have hvk : G.Adj v (P[k]'hk) := by simpa only using hvkEx.choose_spec
  have hext : ∀ (t : ℕ) (ht : t < P.length), G.Adj v (P[t]'ht) → t ≤ k := fun t ht hadj =>
    (hext0 t ht (Nat.zero_le _) ⟨ht, hadj⟩).2
  have htk : tQ ≤ k := hext tQ htQ hvtQ
  obtain ⟨x0, hx0X, hvx0⟩ : ∃ x ∈ X, ¬ G.Adj v x := by by_contra hc; push Not at hc; exact hvX hc
  obtain ⟨y0, hy0Y, hvy0⟩ : ∃ y ∈ Y, ¬ G.Adj v y := by by_contra hc; push Not at hc; exact hvY hc
  have hYvanti : AnticonnectedSet G (Y ∪ {v}) := connectedSet_union_singleton (G := Gᶜ) hYanti
    ⟨y0, hy0Y, ⟨fun he => hvXY (Or.inr (he ▸ hy0Y)), hvy0⟩⟩
  have hXYvanti : AnticonnectedSet G (X ∪ (Y ∪ {v})) :=
    connectedSet_union (G := Gᶜ) hXanti hYvanti (Or.inr ⟨x0, hx0X, v, Or.inr rfl, by
      rw [SimpleGraph.compl_adj]
      exact ⟨fun he => hvXY (Or.inl (he ▸ hx0X)), fun hadj => hvx0 hadj.symm⟩⟩)
  have hpenNC := penultimate_not_complete_yv hG hXY hXanti hP hlen7 hevenP hhead hlast houtU hXuniq
    hp₁Y hpₙY hP1Y hvXY hvP hv0 hx0X hvx0 hYvanti
  have hjlast : j < P.length - 1 := by
    by_contra hc; exact hpₙY (hpn ▸ by simpa [show j = P.length - 1 by omega] using hYj)
  have hjOdd : Odd j := by
    have hlineOdd : Odd (P.length - 1 - j) := by
      by_cases hfar : j + 2 ≤ P.length - 1
      · exact line_odd_of_last_end_not_YComplete G hF5 X Y hXY hXanti hYanti hcompl P p₁ pₙ hP
          (by omega : 5 ≤ P.length) hhead hlast hXuniq j (by omega) hfar
          (fun t ht hjt _ htY => by have := (hminmax t ht (by omega) htY).2; omega)
          hYj hpₙY ⟨0, h0lt, by omega, by simpa [hp0] using hp₁Y⟩
      · exact ⟨0, by omega⟩
    rw [Nat.odd_iff] at hlineOdd ⊢; rw [pathLength.eq_1, Nat.even_iff] at hevenP; omega
  obtain ⟨a, ha, ha2, haOdd, haNe, haY⟩ := exists_odd_yComplete_ne_penultimate hG hopt hP hP1Y
  have hnvpₙ := not_adj_last_of_adj_first hG hXY hYne hXanti hYanti hP hlen7 hevenP
    hhead hlast houtU hXuniq hp₁Y hvXY hvP hvY hv0 hx0X hvx0 hXYvanti hj hjOdd hjlast hYj
    hminmax ha ha2 haOdd haNe haY
  have hj2 : 2 ≤ j := by
    by_contra hc; exact hP1Y (by omega) (by simpa [show j = 1 by omega] using hYj)
  have hnoOddAnti : ∀ (m : ℕ) (hm : m < P.length), G.Adj v (P[m]'hm) →
      ∀ S : List V, IsAntipathFrom G S v (P[m]'hm) →
        (∀ z ∈ interior S, z ∈ Y) → Odd (pathLength S) → False :=
    fun _ hm hvm SY hSY hSYint hSYodd =>
      no_odd_yAntipath_of_adj_first hG hXY hXanti hcompl hP hlen7 hevenP hhead hlast houtU hXuniq
        hp₁Y hpₙY hvXY hvP hvX hv0 hx0X hvx0 hpenNC hnvpₙ hj hj2 hjOdd hjlast hYj hm hvm SY hSY
        hSYint hSYodd
  have hjk : j < k := last_yComplete_lt_last_nbr hG hopt hhead hlast hvXY hvP hvY hvX hv0 hlen7
    hpenNC hnvpₙ hi hj hk h1i (by omega) hYi hYj hvk hext
  have hQodd : Odd (pathLength Q) := odd_pathLength_of_window_path hF5 hYanti hP hlen7 hhead houtU
    hp₁Y hvXY hvP hv0 h1i htQ hvtQ hQ hQ1lt hvq hqY hQ1eq hQY hQsub hnoOddAnti
  have hkEven : Even k := even_last_nbr_index hF5 hXY hXanti hYanti hcompl hP hlen7 hevenP hhead
    hlast houtU hXuniq hvXY hvP hvY hvX hv0 hpenNC hnvpₙ hnoOddAnti hk (by omega) hvk hext
  exact false_of_odd_window_path_and_even_last_nbr hF5 hXY hXanti hYanti hcompl hP hlen7 hevenP
    hhead hlast hXuniq hvP hvX hnvpₙ h1i hk hjk hkEven hvk hext hminmax hQ hQlen1 hQodd
    hQY hQsub

/-- Let `G` be in `F₇`, and let `(X, Y, P)` be an optimal pseudowheel, where `P` runs from `p₁` to
`pₙ`. Let `v` be a vertex outside `X ∪ Y` and `P` that is not `Y`-complete. Then `v` has a covering
subpath: a subpath of `P` that contains all neighbours of `v` in `P`, has no `Y`-complete internal
vertex, and, if `v` is `X`-complete, either consists of `p₁` alone or contains `pₙ`. This is
statement 18.5 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem vertexHasCoveringSubpath_of_optimalPseudowheel [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (X Y : Set V)
    (P : List V) (p₁ pₙ v : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P) (hvY : ¬ VertexComplete G v Y) :
    VertexHasCoveringSubpath G X Y P p₁ pₙ v := by
  classical
  by_cases hvX : VertexComplete G v X
  · exact vertexHasCoveringSubpath_of_xComplete G hG X Y P p₁ pₙ v hopt hhead hlast hvXY hvP hvY hvX
  by_cases hv0 : G.Adj v p₁
  · exact nonx_adj_good G hG X Y P p₁ pₙ v hopt hhead hlast hvXY hvP hvY hvX hv0
  by_contra hbad
  obtain ⟨-, -, -, -, -, -, -, -, hYex⟩ :=
    pseudowheel_basic_facts G hG X Y P p₁ pₙ hopt.1 hhead hlast
  obtain ⟨i, j, hi, hj, h1i, hij, hYiEx, hYjEx, hminmax0⟩ :=
    exists_minmax_index P.length 1
      (fun t => ∃ ht : t < P.length, VertexComplete G (P[t]'ht) Y)
      (by obtain ⟨t, ht, ht1, htY⟩ := hYex; exact ⟨t, ht, ht1, ht, htY⟩)
  have hYi : VertexComplete G (P[i]'hi) Y := by simpa only using hYiEx.choose_spec
  have hYj : VertexComplete G (P[j]'hj) Y := by simpa only using hYjEx.choose_spec
  have hminmax : ∀ (t : ℕ) (ht : t < P.length), 1 ≤ t →
      VertexComplete G (P[t]'ht) Y → i ≤ t ∧ t ≤ j :=
    fun t ht ht1 htY => hminmax0 t ht ht1 ⟨ht, htY⟩
  rcases vertexHasCoveringSubpath_or_exists_path G hG X Y P p₁ pₙ v hopt hhead hlast hvXY hvP hvY
      i j hi hj h1i hYi hYj hminmax with hdone | ⟨Q, q, hQ, hQY, hQsub⟩
  · exact hbad hdone
  · exact false_of_path_into_window G hG X Y P p₁ pₙ v hopt hhead hlast
      hvXY hvP hvY hvX hv0 hbad i j hi hj h1i hij hYi hYj hminmax Q q hQ hQY hQsub

/-- Let `G` be in `F₇`, and let `(X, Y, P)` be an optimal pseudowheel, where `P` runs from `p₁` to
`pₙ`. If a connected set `F` off `X ∪ Y` and `P`, with no `Y`-complete vertex, has no covering
subpath, then `F` has at least two vertices. -/
theorem two_le_ncard_of_not_hasCoveringSubpath [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (X Y : Set V)
    (P : List V) (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (F : Set V) (hF : IsAttachingSet G X Y P F)
    (hne : ¬ HasCoveringSubpath G X Y P p₁ pₙ F) :
    2 ≤ F.ncard := by
  classical
  by_contra hlt
  have hp₁P : p₁ ∈ P := List.mem_of_mem_head? hhead
  obtain ⟨s, t, hst⟩ := List.append_of_mem hp₁P
  have hinfix : [p₁] <:+: P := ⟨s, t, by rw [hst, List.append_assoc, List.singleton_append]⟩
  have hint : ∀ w ∈ interior [p₁], ¬ VertexComplete G w Y := fun w hw => by
    simp only [interior, List.tail_cons, List.dropLast_nil, List.not_mem_nil] at hw
  refine hne ?_
  rcases (by omega : F.ncard = 0 ∨ F.ncard = 1) with h0 | h1
  · have hFe : F = ∅ := (Set.ncard_eq_zero (Set.toFinite F)).mp h0
    subst hFe
    refine ⟨[p₁], isPathList_singleton G p₁, hinfix, ?_, hint, ?_⟩
    · rintro w ⟨-, f, hf, -⟩; exact absurd hf (Set.notMem_empty f)
    · rintro ⟨f, hf, -⟩; exact absurd hf (Set.notMem_empty f)
  · obtain ⟨v, rfl⟩ := Set.ncard_eq_one.mp h1
    have hv : v ∈ ({v} : Set V) := rfl
    obtain ⟨hvXY, hvP⟩ := hF.1 v hv
    have hvY := hF.2.2 v hv
    obtain ⟨q, hq1, hq2, hq3, hq4, hq5⟩ :=
      vertexHasCoveringSubpath_of_optimalPseudowheel G hG X Y P p₁ pₙ v hopt hhead hlast hvXY
        hvP hvY
    refine ⟨q, hq1, hq2, ?_, hq4, ?_⟩
    · rintro w ⟨hwP, f, hf, hadj⟩
      rw [Set.mem_singleton_iff] at hf; subst f; exact hq3 w hwP hadj.symm
    · rintro ⟨f, hf, hfX⟩
      rw [Set.mem_singleton_iff] at hf; subst f; exact hq5 hfX

end PaperLib.PerfectGraph
