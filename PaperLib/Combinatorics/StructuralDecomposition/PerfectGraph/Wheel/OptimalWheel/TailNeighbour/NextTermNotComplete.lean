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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathSplice
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathToFirstTarget
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompletePairEvenPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.BasicFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.OddPathFromEnd
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Pseudowheel.Construction
import Mathlib.Tactic.TypeStar

/-!
# The next term is not complete to the hub

Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel, and let `T` be a tail for it that starts
`z-y`. Let `x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no
neighbour in `A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`. If `n`
is even and `x_{t+1}` is adjacent to one of `u₁, …, uₙ₋₁`, then `x_{t+1}` is not `Y`-complete.

## Main results

* `not_vertexComplete_next_term`: `x_{t+1}` is not `Y`-complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- A vertex anticomplete to a connected set of size at least two does not belong to it. -/
private theorem notMem_of_connected_anticomplete_pair {G : SimpleGraph V}
    {A : Set V} {a b v : V} (hAconn : ConnectedSet G A) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hvanti : VertexAnticomplete G v A) : v ∉ A := by
  intro hvA
  obtain ⟨c, hc, hcv⟩ : ∃ c ∈ A, c ≠ v := by
    by_cases hva : v = a
    · exact ⟨b, hb, by simpa [hva] using hab.symm⟩
    · exact ⟨a, ha, fun hav => hva hav.symm⟩
  obtain ⟨L, hL, hLmem⟩ := exists_isPathFrom_of_connected hAconn hvA hc
  have hLpos : 0 < L.length := path_length_pos hL.1
  have hLtwo : 2 ≤ L.length := by
    by_contra hlt
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp (by omega : L.length = 1)
    exact hcv ((Option.some_injective _ hL.2.2).symm.trans (Option.some_injective _ hL.2.1))
  have hadj := path_adj_succ hL.1 (i := 0) (by omega)
  rw [getElem_zero_of_head? hL.2.1 hLpos] at hadj
  exact hvanti _ (hLmem _ (List.getElem_mem (show 1 < L.length by omega))) hadj

/-- Splicing `z :: y :: u` with `P` at `un` yields an induced path `[z, y] ++ u ++ P.tail` from
`z` to `p`. -/
private theorem extended_tail_isPathFrom {V : Type*} {G : SimpleGraph V} {u P : List V}
    {A : Set V} {z y un p a b : V} (hAconn : ConnectedSet G A) (ha : a ∈ A) (hb : b ∈ A)
    (hab : a ≠ b) (hzA : VertexAnticomplete G z A) (hyAanti : VertexAnticomplete G y A)
    (hpath : IsPathList G (z :: y :: u)) (huNonnil : u ≠ []) (hun : u.getLast? = some un)
    (huAanti : ∀ v ∈ u.dropLast, VertexAnticomplete G v A)
    (hP : IsPathFrom G P un p) (hPsub : ∀ w ∈ P, w ≠ un → w ∈ A) :
    IsPathFrom G ([z, y] ++ u ++ P.tail) z p := by
  have hzNotA : z ∉ A := notMem_of_connected_anticomplete_pair hAconn ha hb hab hzA
  have hyNotA : y ∉ A := notMem_of_connected_anticomplete_pair hAconn ha hb hab hyAanti
  have hund : u.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp (path_nodup hpath)).2).2
  have hlast : u.getLast huNonnil = un :=
    Option.some.inj (by rw [← List.getLast?_eq_some_getLast huNonnil, hun])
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
        · exact hyAanti
        · exact huAanti v (hdrop_of_mem_ne hvu hvneun)
      exact hvAanti w (hPsub w hwP hwneun) hadj
  simpa only [List.cons_append, List.nil_append] using hglue

/-- Splicing `z :: y :: u` with the path `P` from `un` to `p` gives a path `Q = [z, y] ++ u ++
P.tail` outside `Y` and `X ∪ {q}` whose only `Y`-complete vertices are `z` and `p`. -/
private theorem extended_tail_path_properties [Finite V] {G : SimpleGraph V}
    {C T R u P : List V} {Y A X : Set V} {z y q un p a b : V} {x : ℕ → V}
    (hT : IsTail G C Y z (x 0) (x 1) T) (hTshape : T = z :: y :: R)
    (hAconn : ConnectedSet G A) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hzA : VertexAnticomplete G z A) (hcon : VertexAnticomplete G y (A ∪ {q}))
    (hqYy : q ∉ Y ∪ {y}) (hzXq : VertexComplete G z (X ∪ {q}))
    (hzYy : VertexComplete G z (Y ∪ {y})) (hyX : VertexComplete G y X) (hAY : Disjoint A Y)
    (hpath : IsPathList G (z :: y :: u)) (hzu : VertexAnticomplete G z {v : V | v ∈ u})
    (huPre : z :: y :: u <+: T) (huNonnil : u ≠ []) (hun : u.getLast? = some un)
    (huAanti : ∀ v ∈ u.dropLast, VertexAnticomplete G v A)
    (huNotY : ∀ v ∈ u, ¬ VertexComplete G v Y)
    (hP : IsPathFrom G P un p) (hPsub : ∀ w ∈ P, w ≠ un → w ∈ A)
    (hpY : VertexComplete G p Y) (hPnc : ∀ w ∈ P, w ≠ p → ¬ VertexComplete G w Y) :
    let Q : List V := [z, y] ++ u ++ P.tail
    IsPathFrom G Q z p ∧ (∀ v ∈ Q, v ∉ Y) ∧ (∀ v ∈ Q, v ∉ X ∪ {q}) ∧
      (∀ v ∈ Q, VertexComplete G v Y ↔ v = z ∨ v = p) := by
  have := Fintype.ofFinite V
  classical
  have hunmem : un ∈ u := mem_of_getLast?_eq_some hun
  have hyAanti : VertexAnticomplete G y A := fun v hv => hcon v (Or.inl hv)
  have hzPanti : VertexAnticomplete G z {v : V | v ∈ P} := fun v hv =>
    if hvun : v = un then hvun ▸ hzu un hunmem else hzA v (hPsub v hv hvun)
  let Q : List V := [z, y] ++ u ++ P.tail
  have hQpath : IsPathFrom G Q z p :=
    extended_tail_isPathFrom hAconn ha hb hab hzA hyAanti hpath huNonnil hun huAanti hP hPsub
  obtain ⟨S, hpre⟩ := huPre
  obtain ⟨wlast, hTfrom, hwlastC, -⟩ := tail_exists_end hT
  have hznotu : z ∉ u := fun h =>
    (List.nodup_cons.mp (path_nodup hpath)).1 (List.mem_cons_of_mem _ h)
  have huNotYMem : ∀ v ∈ u, v ∉ Y := by
    intro v hv hvY
    have hvT : v ∈ T := by rw [← hpre]; simp [hv]
    have hvz : v ≠ z := fun hvz => hznotu (hvz ▸ hv)
    by_cases hvw : v = wlast
    · exact wheel_rim_notMem_hub (tail_isWheel hT) wlast hwlastC (hvw ▸ hvY)
    · exact (tail_interior hT v ((mem_interior_iff_of_pathFrom hTfrom).mpr ⟨hvT, hvz, hvw⟩)).1 hvY
  obtain ⟨y', R', hTspec, -, -, -, -, -, -, -, -, -, hyNotY', hyNC'⟩ := tail_snd_spec hT
  have hyy : y = y' :=
    (by simpa only [List.cons.injEq, true_and] using hTshape.symm.trans hTspec : y = y' ∧ R = R').1
  have hzY : VertexComplete G z Y := fun v hv => hzYy v (Or.inl hv)
  have hPnotY : ∀ v ∈ P, v ∉ Y := fun v hv hvY =>
    if hvp : v = p then G.irrefl (hpY p (hvp ▸ hvY))
    else if hvun : v = un then huNotYMem un hunmem (hvun ▸ hvY)
    else Set.disjoint_left.mp hAY (hPsub v hv hvun) hvY
  have hQNotY : ∀ v ∈ Q, v ∉ Y := by
    intro v hvQ hvY
    simp only [Q, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hvQ
    rcases hvQ with ((rfl | rfl) | hvu) | hvP
    · exact G.irrefl (hzY v hvY)
    · exact (hyy ▸ hyNotY') hvY
    · exact huNotYMem v hvu hvY
    · exact hPnotY v (List.mem_of_mem_tail hvP) hvY
  have hQNotXq : ∀ v ∈ Q, v ∉ X ∪ {q} := by
    intro v hvQ hvXq
    simp only [Q, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hvQ
    rcases hvQ with ((rfl | rfl) | hvu) | hvP
    · exact G.irrefl (hzXq v hvXq)
    · exact hvXq.elim (fun h => G.irrefl (hyX v h))
        (fun h => hqYy (Or.inr (Set.mem_singleton_iff.mp h).symm))
    · exact hzu v hvu (hzXq v hvXq)
    · exact hzPanti v (List.mem_of_mem_tail hvP) (hzXq v hvXq)
  have hYunique : ∀ v ∈ Q, (VertexComplete G v Y ↔ v = z ∨ v = p) := by
    intro v hvQ
    refine ⟨fun hvY => ?_, by rintro (rfl | rfl); exacts [hzY, hpY]⟩
    simp only [Q, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hvQ
    rcases hvQ with ((rfl | rfl) | hvu) | hvP
    · exact Or.inl rfl
    · exact ((hyy ▸ hyNC') hvY).elim
    · exact (huNotY v hvu hvY).elim
    · by_cases hvp : v = p
      · exact Or.inr hvp
      · exact (hPnc v (List.mem_of_mem_tail hvP) hvp hvY).elim
  exact ⟨hQpath, hQNotY, hQNotXq, hYunique⟩

/-- An induced path `x₁ :: (Q.tail ++ [x₂])` with `x₂ ∈ X ∪ {q}` contradicts the assumption
that `q` has a neighbour in `u.dropLast`. -/
private theorem false_of_extended_tail_path {G : SimpleGraph V}
    {u P : List V} {X : Set V} {z y q x₁ x₂ : V}
    (hyX : VertexComplete G y X)
    (hPtwo : 2 ≤ P.length) (hQlen5 : 5 ≤ ([z, y] ++ u ++ P.tail).length)
    (hadj : ∃ v ∈ u.dropLast, G.Adj q v)
    (hx₂ : x₂ ∈ X ∪ {q})
    (hL : IsPathList G (x₁ :: (([z, y] ++ u ++ P.tail).tail ++ [x₂]))) : False := by
  set Q : List V := [z, y] ++ u ++ P.tail with hQdef
  set L : List V := x₁ :: (Q.tail ++ [x₂]) with hLdef
  have hLlen : L.length = Q.length + 1 := by
    simp only [hLdef, List.length_cons, List.length_append, List.length_tail, List.length_nil]
    omega
  have hx₂notX : x₂ ∉ X := by
    intro hx₂X
    have hLone : L[1]'(by omega) = y := by simp [hLdef, hQdef]
    have hLlast : L[L.length - 1]'(by omega) = x₂ := by
      apply getElem_last_of_getLast? _ (path_length_pos hL)
      rw [hLdef, List.getLast?_cons_of_ne_nil (by simp),
        List.getLast?_append_of_ne_nil _ (by simp : [x₂] ≠ [])]; rfl
    have hadjL : G.Adj (L[1]'(by omega)) (L[L.length - 1]'(by omega)) := by
      rw [hLone, hLlast]; exact hyX x₂ hx₂X
    have hidx := (path_adj_iff hL (i := 1) (j := L.length - 1) (by omega) (by omega)).mp hadjL
    rcases hidx with hidx | hidx <;> omega
  have hx₂q : x₂ = q := hx₂.elim (fun h => (hx₂notX h).elim) Set.mem_singleton_iff.mp
  subst x₂
  obtain ⟨v, hvdrop, hqv⟩ := hadj
  obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp hvdrop
  simp only [List.length_dropLast] at hj
  have hjvU : u[j]'(by omega) = v := by simpa only [List.getElem_dropLast] using hjv
  have hQlenExact : Q.length = 2 + u.length + P.tail.length := by
    simp only [hQdef, List.length_append, List.length_cons, List.length_nil, List.length_tail]
  have hQu : Q[j + 2]'(by omega) = v := by
    simp only [hQdef]
    rw [List.getElem_append_left
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
      List.getElem_append_right (by simp)]
    simpa using hjvU
  have hjQtail : j + 1 < Q.tail.length := by
    simp only [hQdef, List.length_tail, List.length_append, List.length_cons, List.length_nil]
    omega
  have hLv : L[j + 2]'(by omega) = v := by
    simp only [hLdef]
    rw [List.getElem_cons_succ, List.getElem_append_left hjQtail, List.getElem_tail]
    exact hQu
  have hLq : L[L.length - 1]'(by omega) = q := by
    apply getElem_last_of_getLast? _ (path_length_pos hL)
    rw [hLdef, List.getLast?_cons_of_ne_nil (by simp),
      List.getLast?_append_of_ne_nil _ (by simp : [q] ≠ [])]; rfl
  have hadjL : G.Adj (L[j + 2]'(by omega)) (L[L.length - 1]'(by omega)) := by
    rw [hLv, hLq]; exact hqv.symm
  have hidx := (path_adj_iff hL (i := j + 2) (j := L.length - 1) (by omega) (by omega)).mp hadjL
  have hPtailpos : 0 < P.tail.length := by simp only [List.length_tail]; omega
  rcases hidx with hidx | hidx <;> omega

/-- Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel, and let `T` be a tail for it that starts
`z-y`. Let `x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no
neighbour in `A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`. If `n`
is even and `x_{t+1}` is adjacent to one of `u₁, …, uₙ₋₁`, then `x_{t+1}` is not `Y`-complete. -/
theorem not_vertexComplete_next_term [Finite V] {G : SimpleGraph V} (hG : InF8 G) {C : List V} {Y :
    Set V}
    (hopt : OptimalWheel G C Y) {z : V} {x : ℕ → V} {T : List V}
    (hT : IsTail G C Y z (x 0) (x 1) T) {y : V} {R : List V} (hTshape : T = z :: y :: R)
    {A₀ : Set V} (hA₀ : A₀ = {v : V | v ∈ C} \ {z, x 0, x 1}) {t : ℕ}
    (hhub : IsHubForWheelSystem G z A₀ x (t + 1) (Y ∪ {y}))
    (hcon : VertexAnticomplete G y (wheelSystemA G z A₀ x t ∪ {x (t + 1)}))
    {u : List V} (hu : IsMinimalTailSegment G z A₀ x t Y T y u) (hlen : Even u.length)
    (hadj : ∃ v ∈ u.dropLast, G.Adj (x (t + 1)) v) :
    ¬ VertexComplete G (x (t + 1)) Y := by
  have := Fintype.ofFinite V
  classical
  intro hqY
  let A := wheelSystemA G z A₀ x t
  let X := wheelSystemX x t
  let q := x (t + 1)
  have hcons := wheel_system_tail_facts hT hTshape hA₀ hhub hu
  obtain ⟨-, -, hA₀sub, -, hAconn, hzA, hAnoX, -, -, -, hXqne, hXqanti, -, hqYy, -, hzXq,
      hzYy, hXY, hyX, hAY, hpath, hzu, -, a, ha, b, hb, hab, -, -, -, haY, -⟩ := hcons
  have ⟨huPre, huNonnil, huLast, huAanti, huNotY⟩ := hu
  let un := u.getLast huNonnil
  have hun : u.getLast? = some un := List.getLast?_eq_some_getLast huNonnil
  have hunmem : un ∈ u := mem_of_getLast?_eq_some hun
  have hundata := huLast un (by simp [hun])
  let B : Set V := {w | VertexComplete G w Y}
  obtain ⟨p, ⟨hpA, hpY⟩, P, hP, hPpos, hPsub, hPunique⟩ :=
    exists_path_to_first_target G A B un hAconn hundata.1 ⟨a, hA₀sub ha, haY⟩ (huNotY un hunmem)
  have hPunion : ∀ w ∈ P, w ∈ (A ∪ {un} : Set V) := fun w hw =>
    if hwu : w = un then Or.inr hwu else Or.inl (hPsub w hw hwu)
  have hPnc : ∀ w ∈ P, w ≠ p → ¬ VertexComplete G w Y :=
    fun w hw hwp hwY => hwp ((hPunique w hw).mp hwY)
  have hPodd : Odd (pathLength P) :=
    odd_pathLength_from_segment_end hG hopt hT hTshape hA₀ hhub hu hun hP hPunion hpY hPnc
  have hw : IsWheel G C Y := tail_isWheel hT
  have ⟨⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have hYne : Y.Nonempty := wheel_hub_nonempty hw
  have hYanti : AnticonnectedSet G Y := wheel_hub_anticonnected hw
  obtain ⟨hQpath, hQNotY, hQNotXq, hYunique⟩ :=
    extended_tail_path_properties hT hTshape hAconn (hA₀sub ha) (hA₀sub hb) hab hzA hcon
      hqYy hzXq hzYy hyX hAY hpath hzu huPre huNonnil hun huAanti huNotY hP hPsub hpY hPnc
  let Q : List V := [z, y] ++ u ++ P.tail
  have hXqYdisj : Disjoint (X ∪ {q}) Y := Set.disjoint_left.mpr fun v hvXq hvY =>
    hvXq.elim (fun hvX => G.irrefl (hXY hvX hvY))
      (fun hvq => hqYy (Or.inl ((Set.mem_singleton_iff.mp hvq : v = x (t + 1)) ▸ hvY)))
  have hXqY : G.IsCompleteBetween (X ∪ {q}) Y := fun v hvXq w hwY =>
    hvXq.elim (fun hvX => hXY hvX hwY) (fun hvq => Set.mem_singleton_iff.mp hvq ▸ hqY w hwY)
  have hPtwo : 2 ≤ P.length := by rw [pathLength.eq_1] at hPpos; omega
  have hQlen5 : 5 ≤ Q.length := by
    have huPos : 0 < u.length := List.length_pos_of_ne_nil huNonnil
    obtain ⟨i, hi⟩ := hlen
    simp only [Q, List.length_append, List.length_cons, List.length_nil, List.length_tail]; omega
  have hXqunique : ∀ v ∈ Q, (VertexComplete G v (X ∪ {q}) ↔ v = z) :=
    unique_vertexComplete_of_no_pseudowheel hG.2.1 (Disjoint.symm hXqYdisj) hYne hXqne hYanti
      hXqanti (fun _ hvY _ hwXq => (hXqY hwXq hvY).symm) hQpath (by simp [Q])
      (fun v hv => ⟨hQNotY v hv, hQNotXq v hv⟩) hQlen5 hYunique (by simp [Q]) hzXq
      (fun hyXq => hcon q (Or.inr rfl) (hyXq q (Or.inr rfl)))
      (fun hpXq => hAnoX p hpA (fun v hv => hpXq v (Or.inl hv)))
  have hQeven : Even (pathLength Q) := by
    obtain ⟨i, hi⟩ := hlen
    obtain ⟨j, hj⟩ := hPodd
    simp only [pathLength] at hj
    refine ⟨i + j + 1, ?_⟩
    simp only [Q, List.length_append, List.length_cons, List.length_nil,
      List.length_tail, pathLength]; omega
  have hQlength4 : 4 ≤ pathLength Q := by
    have hQlenEq : Q.length = pathLength Q + 1 := length_eq_pathLength_add_one hQpath.1
    omega
  rcases anticomplete_or_path_of_complete_pair G hBerge (X ∪ {q}) Y hXqYdisj hXqanti hYanti hXqY
      Q z p hQpath.1 (fun v hv hmem => hmem.elim (hQNotXq v hv) (hQNotY v hv)) hQeven hQlength4
      hQpath.2.1 hQpath.2.2 hXqunique hYunique with ⟨r, hrXq, hno⟩ | ⟨_, _, _, hx₂, _, hL⟩
  · rcases hrXq with hrX | hrq
    · exact hno y (by simp [Q]) (hyX r hrX).symm
    · rw [Set.mem_singleton_iff.mp hrq] at hno
      obtain ⟨v, hvdrop, hqv⟩ := hadj
      exact hno v (by simp [Q, List.dropLast_subset _ hvdrop]) hqv
  · exact false_of_extended_tail_path hyX hPtwo hQlen5 hadj hx₂ hL

end PaperLib.PerfectGraph
