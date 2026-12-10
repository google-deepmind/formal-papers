/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.MinimalSegment
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathSplice
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.OppositeNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.RimPath.CompleteEdge
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.BasicFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.ParityFunction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.IndexedSets
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# An odd path would give a kite

Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel, and let `T` be a tail for it that starts
`z-y`. Let `x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no
neighbour in `A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`. Let
`P` be a path of positive length from `uₙ` through `A_t` to a `Y`-complete vertex `p`, with no other
`Y`-complete vertex. If there is no kite, then the path `z-y-u₁-⋯-uₙ-P` is not odd.

## Main results

* `not_odd_of_path_from_segment_end`: the long path is even

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- A vertex anticomplete to a connected set containing two distinct vertices lies outside it. -/
private theorem notMem_of_connected_anticomplete_pair {V : Type*} {G : SimpleGraph V}
    {A : Set V} {a b v : V} (hAconn : ConnectedSet G A)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (hvanti : VertexAnticomplete G v A) : v ∉ A := by
  classical
  intro hvA
  obtain ⟨c, hc, hcv⟩ : ∃ c ∈ A, c ≠ v :=
    if hva : v = a then ⟨b, hb, by simpa [hva] using hab.symm⟩
    else ⟨a, ha, fun h => hva h.symm⟩
  obtain ⟨L, hL, hLmem⟩ := exists_isPathFrom_of_connected hAconn hvA hc
  have hLpos : 0 < L.length := path_length_pos hL.1
  have hL2 : 2 ≤ L.length := by
    by_contra hlt
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp (by omega : L.length = 1)
    exact hcv ((Option.some_injective _ hL.2.2).symm.trans (Option.some_injective _ hL.2.1))
  have hadj := path_adj_succ hL.1 (i := 0) (by omega)
  rw [getElem_zero_of_head? hL.2.1 hLpos] at hadj
  exact hvanti _ (hLmem _ (List.getElem_mem (by omega))) hadj

/-- Splicing `z :: y :: u` with `P` at their shared endpoint `un` produces an induced path
`[z, y] ++ u ++ P.tail` from `z` to `p`. -/
private theorem spliced_tail_isPathFrom {V : Type*} {G : SimpleGraph V} {u P : List V} {A : Set V}
    {z y un p a b : V} (hAconn : ConnectedSet G A) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hzA : VertexAnticomplete G z A) (hcon : VertexAnticomplete G y A)
    (hpath : IsPathList G (z :: y :: u)) (huNonnil : u ≠ []) (hun : u.getLast? = some un)
    (huAanti : ∀ v ∈ u.dropLast, VertexAnticomplete G v A)
    (hP : IsPathFrom G P un p) (hPsub : ∀ v ∈ P, v ≠ un → v ∈ A) :
    IsPathFrom G ([z, y] ++ u ++ P.tail) z p := by
  have hzNotA : z ∉ A := notMem_of_connected_anticomplete_pair hAconn ha hb hab hzA
  have hyNotA : y ∉ A := notMem_of_connected_anticomplete_pair hAconn ha hb hab hcon
  have hlast : u.getLast huNonnil = un :=
    Option.some.inj (by rw [← List.getLast?_eq_some_getLast huNonnil, hun])
  have hund : u.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp (path_nodup hpath)).2).2
  have hdrop_of_mem_ne {v : V} (hvu : v ∈ u) (hvun : v ≠ un) : v ∈ u.dropLast :=
    (mem_dropLast_iff hund huNonnil).mpr ⟨hvu, by simpa [hlast] using hvun⟩
  have hdropNotA : ∀ v ∈ u.dropLast, v ∉ A := fun v hv =>
    notMem_of_connected_anticomplete_pair hAconn ha hb hab (huAanti v hv)
  have hzuFrom : IsPathFrom G (z :: y :: u) z un :=
    ⟨hpath, rfl, by
      rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_cons_of_ne_nil huNonnil, hun]⟩
  have hglue : IsPathFrom G ((z :: y :: u) ++ P.tail) z p := by
    refine isPathList_append_at_end hzuFrom hP ?_ ?_
    · intro v hvzu hvP
      by_cases hvun : v = un
      · exact hvun
      have hvA : v ∈ A := hPsub v hvP hvun
      rcases (by simpa using hvzu : v = z ∨ v = y ∨ v ∈ u) with rfl | rfl | hvu
      · exact (hzNotA hvA).elim
      · exact (hyNotA hvA).elim
      · exact (hdropNotA v (hdrop_of_mem_ne hvu hvun) hvA).elim
    · intro v hvzu hvneun w hwP hwneun hadj
      have hvAanti : VertexAnticomplete G v A := by
        rcases (by simpa using hvzu : v = z ∨ v = y ∨ v ∈ u) with rfl | rfl | hvu
        · exact hzA
        · exact hcon
        · exact huAanti v (hdrop_of_mem_ne hvu hvneun)
      exact hvAanti w (hPsub w hwP hwneun) hadj
  simpa only [List.cons_append, List.nil_append] using hglue

/-- Splicing `z :: y :: u` with `P` yields a path `Q = [z, y] ++ u ++ P.tail` from `z` to `p`
off `Y` with no `Y`-complete edge and length `1 + u.length + pathLength P`. -/
private theorem spliced_tail_path_facts {V : Type*} [Finite V] {G : SimpleGraph V}
    {C T R u P : List V} {Y A : Set V} {z y un p a b : V} {x : ℕ → V}
    (hT : IsTail G C Y z (x 0) (x 1) T) (hTshape : T = z :: y :: R)
    (hAconn : ConnectedSet G A) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hzA : VertexAnticomplete G z A) (hcon : VertexAnticomplete G y A)
    (hzY : VertexComplete G z Y) (hAY : Disjoint A Y)
    (hpath : IsPathList G (z :: y :: u))
    (huPre : z :: y :: u <+: T) (huNonnil : u ≠ []) (hun : u.getLast? = some un)
    (huAanti : ∀ v ∈ u.dropLast, VertexAnticomplete G v A)
    (huNotY : ∀ v ∈ u, ¬ VertexComplete G v Y)
    (hP : IsPathFrom G P un p) (hPsub : ∀ v ∈ P, v ≠ un → v ∈ A)
    (hp : VertexComplete G p Y) (hPunique : ∀ v ∈ P, v ≠ p → ¬ VertexComplete G v Y)
    (hPpos : 0 < pathLength P) :
    let Q := [z, y] ++ u ++ P.tail
    IsPathFrom G Q z p ∧ (∀ v ∈ u, v ∉ Y) ∧ ¬ VertexComplete G y Y ∧
      Y ⊆ {v : V | v ∈ Q}ᶜ ∧
      (¬ ∃ r ∈ Q, ∃ s ∈ Q, EdgeComplete G Y r s) ∧
      pathLength Q = 1 + u.length + pathLength P := by
  have := Fintype.ofFinite V
  classical
  have hQpath : IsPathFrom G ([z, y] ++ u ++ P.tail) z p :=
    spliced_tail_isPathFrom hAconn ha hb hab hzA hcon hpath huNonnil hun huAanti hP hPsub
  obtain ⟨S, hpre⟩ := huPre
  obtain ⟨w, hTfrom, hwC, -⟩ := tail_exists_end hT
  have hznotu : z ∉ u := fun h =>
    (List.nodup_cons.mp (path_nodup hpath)).1 (List.mem_cons_of_mem _ h)
  have huNotYMem : ∀ v ∈ u, v ∉ Y := by
    intro v hv hvY
    have hvT : v ∈ T := by rw [← hpre]; simp [hv]
    have hvz : v ≠ z := fun hvz => hznotu (hvz ▸ hv)
    by_cases hvw : v = w
    · exact wheel_rim_notMem_hub (tail_isWheel hT) w hwC (hvw ▸ hvY)
    · exact (tail_interior hT v
        ((mem_interior_iff_of_pathFrom hTfrom).mpr ⟨hvT, hvz, hvw⟩)).1 hvY
  obtain ⟨y', R', hTspec, -, -, -, -, -, -, -, -, -, hyNotY', hyNC'⟩ := tail_snd_spec hT
  have hyy : y = y' :=
    (by simpa only [List.cons.injEq, true_and] using hTshape.symm.trans hTspec : y = y' ∧ R = R').1
  have hyNotY : y ∉ Y := hyy ▸ hyNotY'
  have hyNC : ¬ VertexComplete G y Y := hyy ▸ hyNC'
  have hPnotY : ∀ v ∈ P, v ∉ Y := fun v hv hvY =>
    if hvp : v = p then G.irrefl (hp p (hvp ▸ hvY))
    else if hvun : v = un then huNotYMem un (mem_of_getLast?_eq_some hun) (hvun ▸ hvY)
    else Set.disjoint_left.mp hAY (hPsub v hv hvun) hvY
  have hYoutside : Y ⊆ {v : V | v ∈ ([z, y] ++ u ++ P.tail)}ᶜ := fun v hvY hvQ => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hvQ
    rcases hvQ with ((rfl | rfl) | hvu) | hvP
    · exact G.irrefl (hzY v hvY)
    · exact hyNotY hvY
    · exact huNotYMem v hvu hvY
    · exact hPnotY v (List.mem_of_mem_tail hvP) hvY
  have hQComplete : ∀ v ∈ ([z, y] ++ u ++ P.tail), VertexComplete G v Y → v = z ∨ v = p := by
    intro v hvQ hvY
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hvQ
    rcases hvQ with ((rfl | rfl) | hvu) | hvP
    · exact Or.inl rfl
    · exact (hyNC hvY).elim
    · exact (huNotY v hvu hvY).elim
    · by_cases hvp : v = p
      · exact Or.inr hvp
      · exact (hPunique v (List.mem_of_mem_tail hvP) hvp hvY).elim
  have hP2 : 2 ≤ P.length := by have := length_eq_pathLength_add_one hP.1; omega
  have hQlen3 : 3 ≤ ([z, y] ++ u ++ P.tail).length := by
    have := List.length_pos_of_ne_nil huNonnil
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_tail]; omega
  have hQpos : 0 < ([z, y] ++ u ++ P.tail).length := path_length_pos hQpath.1
  have hzP : ¬ G.Adj z p := by
    have hEnds := path_ends_not_adj hQpath.1 hQlen3
    rwa [getElem_zero_of_head? hQpath.2.1 hQpos,
      getElem_last_of_getLast? hQpath.2.2 hQpos] at hEnds
  have hnoedge : ¬ ∃ r ∈ ([z, y] ++ u ++ P.tail), ∃ s ∈ ([z, y] ++ u ++ P.tail),
      EdgeComplete G Y r s := by
    rintro ⟨r, hr, s, hs, hrs⟩
    rcases hQComplete r hr hrs.2.1 with rfl | rfl <;>
      rcases hQComplete s hs hrs.2.2 with rfl | rfl
    · exact G.irrefl hrs.1
    · exact hzP hrs.1
    · exact hzP hrs.1.symm
    · exact G.irrefl hrs.1
  refine ⟨hQpath, huNotYMem, hyNC, hYoutside, hnoedge, ?_⟩
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_tail, pathLength]
  omega

/-- Any finite set of cardinality `4` contains an element distinct from three given vertices. -/
private theorem exists_mem_ne_triple {V : Type*} {S : Set V} (hcard : S.ncard = 4)
    (p₁ p₂ p₃ : V) : ∃ e ∈ S, e ≠ p₁ ∧ e ≠ p₂ ∧ e ≠ p₃ := by
  by_contra hbad; push Not at hbad
  have hsub : S ⊆ ({p₁, p₂, p₃} : Set V) := fun e he => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases he1 : e = p₁
    · exact Or.inl he1
    by_cases he2 : e = p₂
    · exact Or.inr (Or.inl he2)
    · exact Or.inr (Or.inr (hbad e he he1 he2))
  have hthreeCard : ({p₁, p₂, p₃} : Set V).ncard ≤ 3 := by
    have h1 := Set.ncard_insert_le p₁ ({p₂, p₃} : Set V)
    have h2 := Set.ncard_insert_le p₂ ({p₃} : Set V)
    rw [Set.ncard_singleton] at h2; omega
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

/-- When `u = [un]` and there is an odd antipath `L` from `y` to `un` with interior in `Y`, the
vertex `un` has four rim neighbours `{x 0, x 1, a, b}`, which forces a kite. -/
private theorem kite_of_length_three_tail_path {V : Type*} [Finite V] {G : SimpleGraph V}
    (hF6 : InF6 G) (hBerge : IsBerge G)
    {C T L : List V} {Y A₀ : Set V} {z y un a b : V} {x : ℕ → V} {t : ℕ}
    (hopt : OptimalWheel G C Y) (hnokite : ¬ ∃ v : V, IsKite G C Y v)
    (hT : IsTail G C Y z (x 0) (x 1) T)
    (hA₀ : A₀ = {v : V | v ∈ C} \ {z, x 0, x 1})
    (hcon : VertexAnticomplete G y (wheelSystemA G z A₀ x t))
    (ht : 1 ≤ t) (hA₀sub : A₀ ⊆ wheelSystemA G z A₀ x t)
    (hAnoX : ∀ v ∈ wheelSystemA G z A₀ x t, ¬ VertexComplete G v (wheelSystemX x t))
    (hpath : IsPathList G (z :: y :: [un])) (huPre : z :: y :: [un] <+: T)
    (hunX : VertexComplete G un (wheelSystemX x t)) (hunNC : ¬ VertexComplete G un Y)
    (hunNotY : un ∉ Y) (hyNC : ¬ VertexComplete G y Y)
    (ha : a ∈ A₀) (hb : b ∈ A₀) (hab : a ≠ b) (haC : a ∈ C) (hbC : b ∈ C)
    (habAdj : G.Adj a b) (haY : VertexComplete G a Y) (hbY : VertexComplete G b Y)
    (hL : IsAntipathFrom G L y un) (hLodd : Odd (pathLength L))
    (hLint : ∀ w ∈ interior L, w ∈ Y) : False := by
  have := Fintype.ofFinite V
  classical
  have hw : IsWheel G C Y := tail_isWheel hT
  have hyun : G.Adj y un := by have h := path_adj_succ hpath (i := 1) (by simp); simpa using h
  have hcover : ∀ w : V, VertexComplete G w Y → G.Adj w y ∨ G.Adj w un := by
    intro w hwY
    by_contra hnone; push Not at hnone
    have hEven := even_pathLength_of_witness hBerge hyun hwY hnone.1 hnone.2
      (by rintro rfl; exact hyNC hwY) (by rintro rfl; exact hunNC hwY) hL hLint
    exact (Nat.not_even_iff_odd.mpr hLodd) hEven
  have huna : G.Adj un a :=
    (hcover a haY).elim (fun h => (hcon a (hA₀sub ha) h.symm).elim) SimpleGraph.Adj.symm
  have hunb : G.Adj un b :=
    (hcover b hbY).elim (fun h => (hcon b (hA₀sub hb) h.symm).elim) SimpleGraph.Adj.symm
  have hun0 : G.Adj un (x 0) := hunX (x 0) (self_mem_wheelSystemX x (by omega))
  have hun1 : G.Adj un (x 1) := hunX (x 1) (self_mem_wheelSystemX x (by omega))
  obtain ⟨S, hpre⟩ := huPre
  have hunT : un ∈ T := by rw [← hpre]; simp
  have hunz : un ≠ z := fun huz => (List.nodup_cons.mp (path_nodup hpath)).1 (by simp [huz])
  obtain ⟨hun0avoid, hun1avoid⟩ := tail_avoids hT un hunT
  have hunNotC : un ∉ C := fun hunC => by
    have hunA₀ : un ∈ A₀ := by
      rw [hA₀]
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      exact ⟨hunC, hunz, hun0avoid, hun1avoid⟩
    exact hAnoX un (hA₀sub hunA₀) hunX
  have houtside : ∀ v ∈ A₀, v ∉ ({x 0, z, x 1} : Set V) := fun v hv hmem => by
    rw [hA₀] at hv
    exact hv.2 (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc,
      or_left_comm, or_comm] using hmem)
  have hnb := tail_rimNeighbours hT
  have ha0 : a ≠ x 0 := fun h => houtside a ha (by simp [h])
  have ha1 : a ≠ x 1 := fun h => houtside a ha (by simp [h])
  have hb0 : b ≠ x 0 := fun h => houtside b hb (by simp [h])
  have hb1 : b ≠ x 1 := fun h => houtside b hb (by simp [h])
  have hfixed4 : ({x 0, x 1, a, b} : Set V).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp [hnb.1, ha0.symm, hb0.symm]) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp [ha1.symm, hb1.symm]) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp [hab]) (Set.toFinite _), Set.ncard_singleton]
  have hfixedNbr : ∀ e ∈ ({x 0, x 1, a, b} : Set V), e ∈ C ∧ G.Adj un e := fun e he => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨hnb.2.1, hun0⟩
    · exact ⟨hnb.2.2.1, hun1⟩
    · exact ⟨haC, huna⟩
    · exact ⟨hbC, hunb⟩
  have hopp : OppositeWheelParity G C Y a b :=
    ⟨hab, haC, hbC, not_sameWheelParity_of_edgeComplete (wheel_isHoleList hw)
      (even_cycCount_of_wheel hBerge hw) haC hbC ⟨habAdj, haY, hbY⟩⟩
  rcases (rim_neighbours_of_opposite_parity G hF6 C Y hw un
      hunNotC hunNotY hunNC a b huna hunb hopp).2 with htwo | hthree | hwplus
  · obtain ⟨r, s, hrs, hset, -, -, -⟩ := htwo
    have hsub : ({x 0, x 1, a, b} : Set V) ⊆ ({r, s} : Set V) := fun e he => by
      rw [← hset]; exact hfixedNbr e he
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [hfixed4, Set.ncard_pair hrs] at hle
    omega
  · obtain ⟨p₁, p₂, p₃, _, harc, hp₁, hp₂, hp₃, _⟩ := hthree
    have hp₁parts := vertexComplete_union.mp hp₁
    have hp₂parts := vertexComplete_union.mp hp₂
    have hp₃parts := vertexComplete_union.mp hp₃
    obtain ⟨e, he, he1, he2, he3⟩ := exists_mem_ne_triple hfixed4 p₁ p₂ p₃
    obtain ⟨heC, headj⟩ := hfixedNbr e he
    rcases harc with ⟨k, hk | hk⟩
    · exact hnokite ⟨un, isKite_of_triple_and_fourth hw hunNotY hunNotC hunNC
        ⟨k, hk⟩ hp₁parts.2.symm hp₂parts.2.symm hp₃parts.2.symm
        hp₁parts.1 hp₂parts.1 hp₃parts.1 heC headj he1 he2 he3⟩
    · exact hnokite ⟨un, isKite_of_triple_and_fourth hw hunNotY hunNotC hunNC
        ⟨k, hk⟩ hp₃parts.2.symm hp₂parts.2.symm hp₁parts.2.symm
        hp₃parts.1 hp₂parts.1 hp₁parts.1 heC headj he3 he2 he1⟩
  · exact (no_wheel_hub_union_singleton hopt hunNotY) ⟨C, hwplus⟩

/-- Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel, and let `T` be a tail for it that starts
`z-y`. Let `x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no
neighbour in `A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`.
Suppose there is no kite. Let `P` be a path of positive length from `uₙ` to a `Y`-complete vertex
`p`, with all other vertices in `A_t` and no `Y`-complete vertex other than `p`. Then the path
`z-y-u₁-⋯-uₙ-P` does not have odd length. Length three would make `u₁` a kite, and the result on odd
paths with complete ends excludes the longer odd lengths. -/
theorem not_odd_of_path_from_segment_end
    {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : InF8 G)
    {C T R u : List V} {Y A₀ : Set V} {z y : V} {x : ℕ → V} {t : ℕ}
    (hopt : OptimalWheel G C Y)
    (hnokite : ¬ ∃ v : V, IsKite G C Y v)
    (hT : IsTail G C Y z (x 0) (x 1) T)
    (hTshape : T = z :: y :: R)
    (hA₀ : A₀ = {v : V | v ∈ C} \ {z, x 0, x 1})
    (hhub : IsHubForWheelSystem G z A₀ x (t + 1) (Y ∪ {y}))
    (hcon : VertexAnticomplete G y (wheelSystemA G z A₀ x t ∪ {x (t + 1)}))
    (hu : IsMinimalTailSegment G z A₀ x t Y T y u)
    {un p : V} (hun : u.getLast? = some un)
    {P : List V} (hP : IsPathFrom G P un p)
    (hPsub : ∀ v ∈ P, v ≠ un → v ∈ wheelSystemA G z A₀ x t)
    (hp : VertexComplete G p Y)
    (hPunique : ∀ v ∈ P, v ≠ p → ¬ VertexComplete G v Y)
    (hPpos : 0 < pathLength P) :
    let Q := [z, y] ++ u ++ P.tail
    ¬ Odd (pathLength Q) := by
  dsimp only
  intro hodd
  have ⟨⟨⟨hF5, _⟩, _⟩, _⟩ := hG
  have ⟨⟨hF6, _⟩, _⟩ := hG
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hF5
  have hcons := wheel_system_tail_facts hT hTshape hA₀ hhub hu
  obtain ⟨ht, -, hA₀sub, -, hAconn, hzA, hAnoX, -, -, -, -, -, -, -, -, -, hzYy, -, -, hAY,
      hpath, -, -, a, ha, b, hb, hab, haC, hbC, habAdj, haY, hbY⟩ := hcons
  have ⟨huPre, huNonnil, huLast, huAanti, huNotY⟩ := hu
  have hzY : VertexComplete G z Y := fun v hv => hzYy v (Or.inl hv)
  obtain ⟨hQpath, huNotYMem, hyNC, hYoutside, hnoedge, hQlength⟩ :=
    spliced_tail_path_facts hT hTshape hAconn (hA₀sub ha) (hA₀sub hb) hab hzA
      (fun v hv => hcon v (Or.inl hv)) hzY hAY hpath huPre huNonnil hun huAanti huNotY
      hP hPsub hp hPunique hPpos
  rcases complete_edge_or_short_of_odd_path G hF5 ([z, y] ++ u ++ P.tail) z p hQpath hodd Y
      hYoutside (wheel_hub_anticonnected (tail_isWheel hT)) hzY hp with
      hedge | ⟨hQ3, c, d, hint, L, hL, hLodd, hLint⟩
  · exact hnoedge hedge
  · have huLen : u.length = 1 := by
      have := List.length_pos_of_ne_nil huNonnil; omega
    have hPlen : P.length = 2 := by
      have := length_eq_pathLength_add_one hP.1; omega
    obtain ⟨un', rfl⟩ := List.length_eq_one_iff.mp huLen
    have hun' : un' = un := by simpa using hun
    subst un'
    obtain ⟨p₀, p₁, rfl⟩ := length_eq_two hPlen
    have hp₀ : p₀ = un := by simpa using hP.2.1
    have hp₁ : p₁ = p := by simpa using hP.2.2
    subst p₀; subst p₁
    have hcd : c = y ∧ d = un := by
      have hcdlist : [c, d] = [y, un] := by simpa [interior] using hint.symm
      simpa only [List.cons.injEq, true_and, and_true] using hcdlist
    rcases hcd with ⟨hc, hd⟩
    subst c; subst d
    exact kite_of_length_three_tail_path hF6 hBerge hopt hnokite hT hA₀
      (fun v hv => hcon v (Or.inl hv)) ht hA₀sub hAnoX hpath huPre (huLast un (by simp)).2
      (huNotY un (by simp)) (huNotYMem un (by simp)) hyNC ha hb hab haC hbC habAdj haY hbY
      hL hLodd hLint

end PaperLib.PerfectGraph
