module

public import PaperLib.Combinatorics.Graphing.Circulation
public import PaperLib.MeasureTheory.Measure.Atomless

import PaperLib.SetTheory.Descriptive.BoundedDegreeColoring
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Cycle Obstruction to Finite-Dimensional $L^2$ Circulations on Graphings

Borel measurability of the cycle vertex set `SimpleGraph.Graphing.cycleVertexSet`, infinite
linearly independent families of cycle circulations on non-treeings with atomless vertex measure,
and domain-authentic treeing/non-treeing witnesses on finite graphs.

## Main declarations

* `SimpleGraph.Graphing.measurableSet_cycleVertexSet`: Borel measurability of `cycleVertexSet`
  on a standard Borel space.
* `SimpleGraph.Graphing.not_finiteDimensional_circulationSubspace_of_not_isTreeing`,
  `SimpleGraph.Graphing.isTreeing_of_finiteDimensional_circulationSubspace`: a graphing with
  atomless vertex measure and finite-dimensional $L^2$ circulation space is a treeing.
* `SimpleGraph.Graphing.isTreeing_completeTwoGraphing`,
  `SimpleGraph.Graphing.circulationSubspace_completeTwoGraphing`,
  `SimpleGraph.Graphing.finrank_circulationSubspace_completeTwoGraphing`,
  `SimpleGraph.Graphing.cycleThreeGraphing`,
  `SimpleGraph.Graphing.isRegular_cycleThreeGraphing`,
  `SimpleGraph.Graphing.not_isTreeing_cycleThreeGraphing`,
  `SimpleGraph.Graphing.cycleThreeCirc`,
  `SimpleGraph.Graphing.isCirculation_cycleThreeCirc`: treeing and non-treeing witnesses.

## References

* Gábor Kun, László Márton Tóth, *Graphings with few circulations*, arXiv:2512.17071 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace SimpleGraph

namespace Graphing

section CycleObstruction

variable {J : Type*} [MeasurableSpace J] [StandardBorelSpace J]

private noncomputable def cycleStepPair (G : Graphing J) (D : ℕ)
    (a : Fin (D * D) × Bool) : PartialEquiv J J :=
  if a.2 then G.graph.borelEdgeBijection D a.1 else (G.graph.borelEdgeBijection D a.1).symm

private lemma cycleStepPair_isBorelPartialBijection (G : Graphing J) {D : ℕ}
    (hD : G.graph.HasBoundedDegree D) (a : Fin (D * D) × Bool) :
    G.graph.IsBorelPartialBijection (cycleStepPair G D a) := by
  rcases a with ⟨k, _ | _⟩
  · exact (G.isBorelGraph.isBorelPartialBijection_borelEdgeBijection hD k).symm
  · exact G.isBorelGraph.isBorelPartialBijection_borelEdgeBijection hD k

private noncomputable def cycleWordPrefix (G : Graphing J) (D L : ℕ)
    (w : Fin L → Fin (D * D) × Bool) : ℕ → PartialEquiv J J
  | 0 => PartialEquiv.refl J
  | r + 1 =>
      if hr : r < L then (cycleWordPrefix G D L w r).trans (cycleStepPair G D (w ⟨r, hr⟩))
      else cycleWordPrefix G D L w r

private lemma cycleWordPrefix_borel (G : Graphing J) {D : ℕ}
    (hD : G.graph.HasBoundedDegree D) (L : ℕ) (w : Fin L → Fin (D * D) × Bool) (r : ℕ) :
    MeasurableSet (cycleWordPrefix G D L w r).source ∧
    MeasurableSet (cycleWordPrefix G D L w r).target ∧
    Measurable (cycleWordPrefix G D L w r) ∧
    Measurable (cycleWordPrefix G D L w r).symm := by
  induction r with
  | zero => exact ⟨MeasurableSet.univ, MeasurableSet.univ, measurable_id, measurable_id⟩
  | succ r ih =>
    dsimp only [cycleWordPrefix]
    split_ifs with hr
    · have hB := cycleStepPair_isBorelPartialBijection G hD (w ⟨r, hr⟩)
      exact ⟨ih.1.inter (ih.2.2.1 hB.measurableSet_source),
        hB.measurableSet_target.inter (hB.measurable_symm ih.2.1),
        hB.measurable.comp ih.2.2.1, ih.2.2.2.comp hB.measurable_symm⟩
    · exact ih

private lemma cycleWordPrefix_succ_of_lt (G : Graphing J) (D L : ℕ)
    (w : Fin L → Fin (D * D) × Bool) {r : ℕ} (hr : r < L) :
    cycleWordPrefix G D L w (r + 1) =
      (cycleWordPrefix G D L w r).trans (cycleStepPair G D (w ⟨r, hr⟩)) := by
  simp [cycleWordPrefix, hr]

private lemma cycleWordPrefix_le_source (G : Graphing J) (D L : ℕ)
    (w : Fin L → Fin (D * D) × Bool) {r s : ℕ} (hrs : r ≤ s) :
    (cycleWordPrefix G D L w s).source ⊆ (cycleWordPrefix G D L w r).source := by
  induction hrs with
  | refl => exact Subset.rfl
  | @step k _ ih =>
    intro x hx
    dsimp only [cycleWordPrefix] at hx
    split_ifs at hx
    · exact ih hx.1
    · exact ih hx

private def goodCycleSet (G : Graphing J) (D L : ℕ)
    (w : Fin L → Fin (D * D) × Bool) : Set J :=
  {x : J | (∀ r : Fin L, x ∈ (cycleWordPrefix G D L w (r.val + 1)).source) ∧
    cycleWordPrefix G D L w L x = x ∧
    ∀ r₁ r₂ : Fin L, r₁ ≠ r₂ →
      cycleWordPrefix G D L w r₁.val x ≠ cycleWordPrefix G D L w r₂.val x}

private lemma measurableSet_goodCycleSet (G : Graphing J) {D : ℕ}
    (hD : G.graph.HasBoundedDegree D) (L : ℕ) (w : Fin L → Fin (D * D) × Bool) :
    MeasurableSet (goodCycleSet G D L w) := by
  have hb : ∀ r, MeasurableSet (cycleWordPrefix G D L w r).source ∧
      Measurable (cycleWordPrefix G D L w r) := fun r ↦
    let h := cycleWordPrefix_borel G hD L w r
    ⟨h.1, h.2.2.1⟩
  have h1 : MeasurableSet
      {x : J | ∀ r : Fin L, x ∈ (cycleWordPrefix G D L w (r.val + 1)).source} := by
    rw [show {x : J | ∀ r : Fin L, x ∈ (cycleWordPrefix G D L w (r.val + 1)).source} =
        ⋂ r : Fin L, (cycleWordPrefix G D L w (r.val + 1)).source by ext; simp]
    exact MeasurableSet.iInter fun r ↦ (hb (r.val + 1)).1
  have h2 : MeasurableSet {x : J | cycleWordPrefix G D L w L x = x} :=
    (hb L).2.measurableSet_eq_of_standardBorel measurable_id
  have h3 : MeasurableSet {x : J | ∀ r₁ r₂ : Fin L, r₁ ≠ r₂ →
      cycleWordPrefix G D L w r₁.val x ≠ cycleWordPrefix G D L w r₂.val x} := by
    rw [show {x : J | ∀ r₁ r₂ : Fin L, r₁ ≠ r₂ →
        cycleWordPrefix G D L w r₁.val x ≠ cycleWordPrefix G D L w r₂.val x} =
        ⋂ r₁ : Fin L, ⋂ r₂ : Fin L, ⋂ (_ : r₁ ≠ r₂),
          {x : J | cycleWordPrefix G D L w r₁.val x ≠ cycleWordPrefix G D L w r₂.val x} by
        ext; simp]
    exact MeasurableSet.iInter fun r₁ ↦ MeasurableSet.iInter fun r₂ ↦
      MeasurableSet.iInter fun _ ↦
        ((hb r₁.val).2.measurableSet_eq_of_standardBorel (hb r₂.val).2).compl
  exact h1.inter (h2.inter h3)

private lemma goodCycleSet_step_adj (G : Graphing J) {D : ℕ}
    (hD : G.graph.HasBoundedDegree D) {L : ℕ}
    (w : Fin L → Fin (D * D) × Bool) {x : J} (hx : x ∈ goodCycleSet G D L w)
    (r : Fin L) :
    (cycleWordPrefix G D L w r.val x) ∈ (cycleStepPair G D (w r)).source ∧
    cycleWordPrefix G D L w ((r.val + 1) % L) x =
      cycleStepPair G D (w r) (cycleWordPrefix G D L w r.val x) ∧
    G.graph.Adj (cycleWordPrefix G D L w r.val x)
      (cycleWordPrefix G D L w ((r.val + 1) % L) x) := by
  have hxstep : x ∈ (cycleWordPrefix G D L w (r.val + 1)).source := hx.1 r
  rw [cycleWordPrefix_succ_of_lt G D L w r.isLt] at hxstep
  have hsrc : cycleWordPrefix G D L w r.val x ∈ (cycleStepPair G D (w r)).source := hxstep.2
  have hadj := (cycleStepPair_isBorelPartialBijection G hD (w r)).adj hsrc
  have heq : cycleWordPrefix G D L w (r.val + 1) x =
      cycleStepPair G D (w r) (cycleWordPrefix G D L w r.val x) := by
    rw [cycleWordPrefix_succ_of_lt G D L w r.isLt]; rfl
  rcases Nat.lt_or_eq_of_le r.isLt with hlt | heqL
  · have hmod : (r.val + 1) % L = r.val + 1 := Nat.mod_eq_of_lt hlt
    rw [hmod]
    refine ⟨hsrc, heq, ?_⟩
    rw [heq]
    exact hadj
  · have hmod : (r.val + 1) % L = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_of_eq heqL.symm)
    have heq' : cycleWordPrefix G D L w L x =
        cycleStepPair G D (w r) (cycleWordPrefix G D L w r.val x) :=
      (congrFun (congrArg (fun k ↦ (cycleWordPrefix G D L w k : J → J)) heqL.symm) x).trans heq
    have hxnext : cycleStepPair G D (w r) (cycleWordPrefix G D L w r.val x) = x :=
      heq'.symm.trans hx.2.1
    have h0 : cycleWordPrefix G D L w 0 x = x := rfl
    rw [hmod, h0]
    exact ⟨hsrc, hxnext.symm,
      Eq.mp (congrArg (G.graph.Adj (cycleWordPrefix G D L w r.val x)) hxnext) hadj⟩

private def cycleWalkFrom {V : Type*} {G : SimpleGraph V} (stepV : ℕ → V) (L : ℕ)
    (hadj : ∀ k < L, G.Adj (stepV k) (stepV (k + 1))) :
    ∀ k : ℕ, k ≤ L → G.Walk (stepV k) (stepV L)
  | k, hk =>
      if hlt : k < L then
        Walk.cons (hadj k hlt) (cycleWalkFrom stepV L hadj (k + 1) hlt)
      else
        have he : k = L := by omega
        Walk.nil.copy (congrArg stepV he.symm) rfl
termination_by k => L - k

private lemma cycleVertexSet_eq_iUnion_goodCycleSet (G : Graphing J) {D : ℕ}
    (hD : G.graph.HasBoundedDegree D) :
    G.cycleVertexSet =
      ⋃ (m : ℕ) (w : Fin (m + 3) → Fin (D * D) × Bool), goodCycleSet G D (m + 3) w := by
  have _ : Nonempty J := by
    by_contra h
    have _ := not_nonempty_iff.mp h
    have h1 : G.measure Set.univ = 0 := by
      rw [Set.eq_empty_of_isEmpty (Set.univ : Set J), measure_empty]
    exact one_ne_zero (G.isProbabilityMeasure.measure_univ.symm.trans h1)
  ext x
  simp only [mem_cycleVertexSet_iff, Set.mem_iUnion]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h3 : 3 ≤ c.length := hc.three_le_length
    let m := c.length - 3
    have hm : m + 3 = c.length := Nat.sub_add_cancel h3
    have hex_w : ∀ r : Fin (m + 3), ∃ a : Fin (D * D) × Bool,
        c.getVert r.val ∈ (cycleStepPair G D a).source ∧
        cycleStepPair G D a (c.getVert r.val) = c.getVert (r.val + 1) := by
      intro r
      have hadj : G.graph.Adj (c.getVert r.val) (c.getVert (r.val + 1)) :=
        c.adj_getVert_succ (by omega)
      have hmem : (c.getVert r.val, c.getVert (r.val + 1)) ∈ G.graph.adjSet := hadj
      rw [← iUnion_graphOn_union_symm_borelEdgeBijection hD, Set.mem_iUnion] at hmem
      rcases hmem with ⟨k, hfwd | hrev⟩
      · obtain ⟨hs, he⟩ := Set.mem_graphOn.mp hfwd
        exact ⟨(k, true), hs, he⟩
      · obtain ⟨hs, he⟩ := Set.mem_graphOn.mp hrev
        exact ⟨(k, false), hs, he⟩
    let w : Fin (m + 3) → Fin (D * D) × Bool := fun r ↦ (hex_w r).choose
    have hw : ∀ r : Fin (m + 3),
        c.getVert r.val ∈ (cycleStepPair G D (w r)).source ∧
        cycleStepPair G D (w r) (c.getVert r.val) = c.getVert (r.val + 1) :=
      fun r ↦ (hex_w r).choose_spec
    have hpref : ∀ k : ℕ, k ≤ m + 3 →
        x ∈ (cycleWordPrefix G D (m + 3) w k).source ∧
        cycleWordPrefix G D (m + 3) w k x = c.getVert k := by
      intro k hk
      induction k with
      | zero => exact ⟨Set.mem_univ _, c.getVert_zero.symm⟩
      | succ k ih =>
        obtain ⟨ih1, ih2⟩ := ih (by omega)
        have hlt : k < m + 3 := hk
        rw [cycleWordPrefix_succ_of_lt G D (m + 3) w hlt]
        have hstep := hw ⟨k, hlt⟩
        refine ⟨⟨ih1, by simpa [ih2] using hstep.1⟩, ?_⟩
        change cycleStepPair G D (w ⟨k, hlt⟩) (cycleWordPrefix G D (m + 3) w k x) =
          c.getVert (k + 1)
        rw [ih2]
        exact hstep.2
    refine ⟨m, w, fun r ↦ (hpref (r.val + 1) r.isLt).1, ?_, ?_⟩
    · have hL := (hpref (m + 3) le_rfl).2
      have hm' : c.getVert (m + 3) = c.getVert c.length := congrArg c.getVert hm
      rw [hm', c.getVert_length] at hL
      exact hL
    · intro r₁ r₂ hne heq
      rw [(hpref r₁.val r₁.isLt.le).2, (hpref r₂.val r₂.isLt.le).2] at heq
      have h1lt : r₁.val < c.length := hm ▸ r₁.isLt
      have h2lt : r₂.val < c.length := hm ▸ r₂.isLt
      have hinj := hc.getVert_injOn' h1lt h2lt heq
      exact hne (Fin.ext hinj)
  · rintro ⟨m, w, hx⟩
    let L := m + 3
    let stepV : ℕ → J := fun k ↦ cycleWordPrefix G D L w k x
    have hadj : ∀ k (hk : k < L), G.graph.Adj (stepV k) (stepV (k + 1)) := by
      intro k hk
      have hsrc : x ∈ (cycleWordPrefix G D L w (k + 1)).source := hx.1 ⟨k, hk⟩
      rw [cycleWordPrefix_succ_of_lt G D L w hk] at hsrc
      have hB := cycleStepPair_isBorelPartialBijection G hD (w ⟨k, hk⟩)
      have hadj' := hB.adj hsrc.2
      change G.graph.Adj (stepV k) (cycleStepPair G D (w ⟨k, hk⟩) (stepV k)) at hadj'
      have hnext : stepV (k + 1) = cycleStepPair G D (w ⟨k, hk⟩) (stepV k) := by
        dsimp [stepV]
        rw [cycleWordPrefix_succ_of_lt G D L w hk]; rfl
      rwa [← hnext] at hadj'
    have hwalk_len : ∀ k (hk : k ≤ L), (cycleWalkFrom stepV L hadj k hk).length = L - k := by
      intro k hk
      induction hn : L - k generalizing k with
      | zero =>
        have he : k = L := by omega
        subst he
        unfold cycleWalkFrom
        simp
      | succ d ih =>
        have hlt : k < L := by omega
        unfold cycleWalkFrom
        rw [dite_eq_left hlt, Walk.length_cons, ih (k + 1) hlt (by omega)]
    have hwalk_supp : ∀ k (hk : k ≤ L),
        (cycleWalkFrom stepV L hadj k hk).support = (List.range' k (L - k + 1)).map stepV := by
      intro k hk
      induction hn : L - k generalizing k with
      | zero =>
        have he : k = L := by omega
        subst he
        unfold cycleWalkFrom
        simp [List.range'_succ]
      | succ d ih =>
        have hlt : k < L := by omega
        unfold cycleWalkFrom
        rw [dite_eq_left hlt, Walk.support_cons, ih (k + 1) hlt (by omega),
          ← List.map_cons, ← List.range'_succ]
    let p : G.graph.Walk x x :=
      (cycleWalkFrom stepV L hadj 0 (Nat.zero_le L)).copy (show stepV 0 = x from rfl) hx.2.1
    have hplen : p.length = L := by
      dsimp [p]
      rw [Walk.length_copy, hwalk_len 0 (Nat.zero_le L), Nat.sub_zero]
    refine ⟨p, ?_⟩
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by rw [hplen]; dsimp [L]; omega⟩
    rw [Walk.isPath_def]
    have hsupp_tail : p.tail.support = p.support.tail := by
      apply Walk.support_tail_of_not_nil
      rw [Walk.not_nil_iff_lt_length, hplen]
      dsimp [L]; omega
    rw [hsupp_tail, show p.support = (cycleWalkFrom stepV L hadj 0 (Nat.zero_le L)).support by
        simp [p],
      hwalk_supp 0 (Nat.zero_le L), Nat.sub_zero, List.range'_succ, List.map_cons, List.tail_cons]
    refine List.Nodup.map_on ?_ List.nodup_range'
    have hL0 : 0 < L := by dsimp [L]; omega
    intro a ha b hb heq
    rw [List.mem_range'] at ha hb
    rcases ha with ⟨ha1, ha2⟩
    rcases hb with ⟨hb1, hb2⟩
    rcases lt_or_eq_of_le (show a ≤ L by dsimp [L] at ha2 ⊢; omega) with ha' | rfl <;>
      rcases lt_or_eq_of_le (show b ≤ L by dsimp [L] at hb2 ⊢; omega) with hb' | rfl
    · by_contra hne
      exact hx.2.2 ⟨a, ha'⟩ ⟨b, hb'⟩ (fun h ↦ hne (congrArg Fin.val h)) heq
    · exfalso
      have hbL : stepV L = stepV 0 := hx.2.1
      rw [hbL] at heq
      have hne : (⟨a, ha'⟩ : Fin L) ≠ ⟨0, hL0⟩ := by
        intro h
        have ha0 : a = 0 := congrArg Fin.val h
        omega
      exact hx.2.2 ⟨a, ha'⟩ ⟨0, hL0⟩ hne heq
    · exfalso
      have haL : stepV L = stepV 0 := hx.2.1
      rw [haL] at heq
      have hne : (⟨0, hL0⟩ : Fin L) ≠ ⟨b, hb'⟩ := by
        intro h
        have hb0 : 0 = b := congrArg Fin.val h
        omega
      exact hx.2.2 ⟨0, hL0⟩ ⟨b, hb'⟩ hne heq
    · rfl

/-- On a standard Borel space, the set `G.cycleVertexSet` of vertices lying on a simple cycle
is Borel measurable. -/
theorem measurableSet_cycleVertexSet (G : Graphing J) : MeasurableSet G.cycleVertexSet := by
  obtain ⟨D, hD⟩ := G.exists_hasBoundedDegree
  rw [cycleVertexSet_eq_iUnion_goodCycleSet G hD]
  exact MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun w ↦
    measurableSet_goodCycleSet G hD (m + 3) w

/-- **Cycle obstruction to finite-dimensional $L^2$ circulations**: if a graphing `G` on a
standard Borel space has atomless vertex measure and `G.circulationSubspace` is finite-dimensional,
then `G` is a treeing (`G.IsTreeing`). -/
theorem not_finiteDimensional_circulationSubspace_of_not_isTreeing (G : Graphing J)
    [MeasureTheory.IsAtomless G.measure] (hnt : ¬ G.IsTreeing) :
    ¬ FiniteDimensional ℝ G.circulationSubspace := by
  classical
  intro hfd
  have _ : Nonempty J := by
    by_contra h
    have _ := not_nonempty_iff.mp h
    have h1 : G.measure Set.univ = 0 := by
      rw [Set.eq_empty_of_isEmpty (Set.univ : Set J), measure_empty]
    exact one_ne_zero (G.isProbabilityMeasure.measure_univ.symm.trans h1)
  obtain ⟨D, hD⟩ := G.exists_hasBoundedDegree
  have hpos_cyc : 0 < G.measure G.cycleVertexSet := pos_iff_ne_zero.mpr hnt
  rw [cycleVertexSet_eq_iUnion_goodCycleSet G hD] at hpos_cyc
  have hex : ∃ m : ℕ, ∃ w : Fin (m + 3) → Fin (D * D) × Bool,
      0 < G.measure (goodCycleSet G D (m + 3) w) := by
    by_contra hno
    push Not at hno
    have h0 : G.measure (⋃ (m : ℕ) (w : Fin (m + 3) → Fin (D * D) × Bool),
        goodCycleSet G D (m + 3) w) = 0 :=
      measure_iUnion_null fun m ↦ measure_iUnion_null fun w ↦ nonpos_iff_eq_zero.mp (hno m w)
    exact hpos_cyc.ne' h0
  rcases hex with ⟨m, w, hS_pos⟩
  let L := m + 3
  have h3L : 3 ≤ L := by omega
  let S := goodCycleSet G D L w
  have hS_meas : MeasurableSet S := measurableSet_goodCycleSet G hD L w
  have hdeg_pos : 0 < G.averageDegree := by
    have hle : (G.measure S).toReal ≤ G.averageDegree := by
      have h1 : ∫ x in S, (1 : ℝ) ∂G.measure ≤ ∫ x, (G.deg x : ℝ) ∂G.measure := by
        rw [← integral_indicator hS_meas]
        refine integral_mono ((integrable_const 1).indicator hS_meas) G.integrable_deg fun x ↦ ?_
        by_cases hx : x ∈ S
        · rw [Set.indicator_of_mem hx]
          have hstep := goodCycleSet_step_adj G hD w hx ⟨0, by omega⟩
          have hne : (G.graph.neighborSet x).Nonempty := ⟨_, hstep.2.2⟩
          have hpos_deg : 0 < G.deg x :=
            (Set.ncard_pos (G.finite_neighborSet x)).mpr hne
          exact Nat.one_le_cast.mpr hpos_deg
        · rw [Set.indicator_of_notMem hx]
          exact Nat.cast_nonneg _
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, ← G.averageDegree_def] at h1
      exact h1
    have hSr : 0 < (G.measure S).toReal :=
      ENNReal.toReal_pos hS_pos.ne' (measure_ne_top G.measure S)
    exact lt_of_lt_of_le hSr hle
  let v : J → Fin L → J := fun x r ↦ cycleWordPrefix G D L w r.val x
  let H : SimpleGraph J :=
    { Adj x y := x ≠ y ∧ x ∈ S ∧ y ∈ S ∧ ∃ r s : Fin L, v x r = v y s
      symm := ⟨fun _ _ ⟨hne, hx, hy, r, s, hrs⟩ ↦ ⟨hne.symm, hy, hx, s, r, hrs.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hH_borel : H.IsBorelGraph := by
    rw [isBorelGraph_iff]
    let pairEq : (Fin L × Fin L) → Set (J × J) := fun q ↦
      {p : J × J | v p.1 q.1 = v p.2 q.2}
    have hpe_meas : ∀ q : Fin L × Fin L, MeasurableSet (pairEq q) := fun q ↦
      ((cycleWordPrefix_borel G hD L w q.1.val).2.2.1.comp
        measurable_fst).measurableSet_eq_of_standardBorel
        ((cycleWordPrefix_borel G hD L w q.2.val).2.2.1.comp measurable_snd)
    have heq : {p : J × J | H.Adj p.1 p.2} =
        {p : J × J | p.1 = p.2}ᶜ ∩ (S ×ˢ S) ∩ ⋃ q : Fin L × Fin L, pairEq q := by
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_prod,
        Set.mem_iUnion, Prod.exists, H, pairEq]
      tauto
    rw [heq]
    exact ((Measurable.measurableSet_eq_of_standardBorel measurable_fst measurable_snd).compl.inter
      (hS_meas.prod hS_meas)).inter (MeasurableSet.iUnion hpe_meas)
  have hv_inj : ∀ r : Fin L, Set.InjOn (fun x ↦ v x r) S := by
    intro r x hx y hy hxy
    have hxs : x ∈ (cycleWordPrefix G D L w r.val).source :=
      (cycleWordPrefix_le_source G D L w (by omega : r.val ≤ r.val + 1)) (hx.1 r)
    have hys : y ∈ (cycleWordPrefix G D L w r.val).source :=
      (cycleWordPrefix_le_source G D L w (by omega : r.val ≤ r.val + 1)) (hy.1 r)
    exact ((cycleWordPrefix G D L w r.val).left_inv hxs).symm.trans
      ((congrArg (cycleWordPrefix G D L w r.val).symm hxy).trans
        ((cycleWordPrefix G D L w r.val).left_inv hys))
  have hH_bdd : H.HasBoundedDegree (L * L) := by
    rw [hasBoundedDegree_iff_finite_ncard_le]
    intro x
    have hpair : ∀ q : Fin L × Fin L,
        ({y : J | y ∈ S ∧ v y q.2 = v x q.1}).Subsingleton := fun q y hy z hz ↦
      hv_inj q.2 hy.1 hz.1 (hy.2.trans hz.2.symm)
    have hfin_q : ∀ q : Fin L × Fin L, ({y : J | y ∈ S ∧ v y q.2 = v x q.1}).Finite :=
      fun q ↦ (hpair q).finite
    have hsub : H.neighborSet x ⊆ ⋃ q : Fin L × Fin L, {y : J | y ∈ S ∧ v y q.2 = v x q.1} := by
      intro y hy
      rcases hy with ⟨_, _, hyS, r, s, hrs⟩
      exact Set.mem_iUnion.mpr ⟨(r, s), hyS, hrs.symm⟩
    have hfin_nb : (H.neighborSet x).Finite := (Set.finite_iUnion hfin_q).subset hsub
    refine ⟨hfin_nb, ?_⟩
    let g : J → Fin L × Fin L := fun y ↦
      if hy : ∃ r s : Fin L, v x r = v y s then (hy.choose, hy.choose_spec.choose)
      else (⟨0, by omega⟩, ⟨0, by omega⟩)
    have hginj : Set.InjOn g (H.neighborSet x) := by
      intro y₁ hy₁ y₂ hy₂ heq
      have hex₁ : ∃ r s : Fin L, v x r = v y₁ s := hy₁.2.2.2
      have hex₂ : ∃ r s : Fin L, v x r = v y₂ s := hy₂.2.2.2
      have hv₁ : v x (g y₁).1 = v y₁ (g y₁).2 := by
        dsimp [g]; rw [dite_eq_left hex₁]; exact hex₁.choose_spec.choose_spec
      have hv₂ : v x (g y₂).1 = v y₂ (g y₂).2 := by
        dsimp [g]; rw [dite_eq_left hex₂]; exact hex₂.choose_spec.choose_spec
      rw [← heq] at hv₂
      exact hv_inj (g y₁).2 hy₁.2.2.1 hy₂.2.2.1 (hv₁.symm.trans hv₂)
    calc (H.neighborSet x).ncard
        ≤ (Set.univ : Set (Fin L × Fin L)).ncard :=
          Set.ncard_le_ncard_of_injOn g (fun _ _ ↦ Set.mem_univ _) hginj
      _ = L * L := by simp
  obtain ⟨col, hcol⟩ := hH_borel.exists_isBorelProperColoring_fin hH_bdd
  have hex_c : ∃ c₀ : Fin (L * L + 1), 0 < G.measure (S ∩ col ⁻¹' {c₀}) := by
    by_contra hno
    push Not at hno
    have hunion : S = ⋃ c₀ : Fin (L * L + 1), S ∩ col ⁻¹' {c₀} := by
      ext x; simp
    have hS0 : G.measure S = 0 := by
      rw [hunion]
      exact measure_iUnion_null fun c₀ ↦ nonpos_iff_eq_zero.mp (hno c₀)
    exact hS_pos.ne' hS0
  obtain ⟨c₀, hT_pos⟩ := hex_c
  let T := S ∩ col ⁻¹' {c₀}
  have hT_meas : MeasurableSet T := hS_meas.inter (hcol.measurable (measurableSet_singleton c₀))
  have hT_fin : G.measure T < ∞ := measure_lt_top G.measure T
  have hT_disj : ∀ x ∈ T, ∀ y ∈ T, ∀ r s : Fin L, v x r = v y s → x = y := by
    intro x hx y hy r s hrs
    by_contra hne
    have hadj : H.Adj x y := ⟨hne, hx.1, hy.1, r, s, hrs⟩
    exact hcol.ne_of_adj hadj (hx.2.trans hy.2.symm)
  let N := Module.finrank ℝ G.circulationSubspace + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  let t : Fin N → ℝ≥0∞ := fun _ ↦ G.measure T / N
  have hsum_t : ∑ i : Fin N, t i = G.measure T := by
    simp only [t, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_comm,
      ENNReal.div_mul_cancel (Nat.cast_ne_zero.mpr hN_pos.ne') (ENNReal.natCast_ne_top N)]
  obtain ⟨Tm, hTm_meas, hTm_disj, hTm_union, hTm_eq⟩ :=
    IsAtomless.exists_disjoint_biUnion_eq_of_sum_eq hT_meas hT_fin
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin N)).Nonempty) hsum_t
  have hTm_sub : ∀ i : Fin N, Tm i ⊆ T := fun i x hx ↦ by
    rw [← hTm_union]; exact Set.mem_biUnion (Finset.mem_univ i) hx
  have hTm_pos : ∀ i : Fin N, 0 < G.measure (Tm i) := fun i ↦ by
    rw [hTm_eq i (Finset.mem_univ i)]
    exact ENNReal.div_pos hT_pos.ne' (ENNReal.natCast_ne_top N)
  let succF : Fin L → Fin L := fun r ↦ ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  let predF : Fin L → Fin L := fun r ↦ ⟨(r.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩
  have hsucc_inj : Injective succF := by
    intro r₁ r₂ h
    have hval := congrArg Fin.val h
    dsimp [succF] at hval
    ext
    by_cases h1 : r₁.val + 1 = L <;> by_cases h2 : r₂.val + 1 = L
    · omega
    · have h2lt : r₂.val + 1 < L := by have := r₂.isLt; omega
      rw [h1, Nat.mod_self, Nat.mod_eq_of_lt h2lt] at hval; omega
    · have h1lt : r₁.val + 1 < L := by have := r₁.isLt; omega
      rw [Nat.mod_eq_of_lt h1lt, h2, Nat.mod_self] at hval; omega
    · have h1lt : r₁.val + 1 < L := by have := r₁.isLt; omega
      have h2lt : r₂.val + 1 < L := by have := r₂.isLt; omega
      rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hval; omega
  have hpred_succ : ∀ r : Fin L, succF (predF r) = r := fun r ↦ by
    ext
    dsimp [succF, predF]
    rw [Nat.mod_add_mod]
    have heq : r.val + L - 1 + 1 = r.val + L := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
  have hsucc_ne_pred : ∀ r : Fin L, succF r ≠ predF r := fun r heq ↦ by
    have h1 := congrArg succF heq
    rw [hpred_succ] at h1
    have hval := congrArg Fin.val h1
    dsimp [succF] at hval
    rw [Nat.mod_add_mod] at hval
    by_cases hlt : r.val + 1 + 1 < L
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · by_cases heqL : r.val + 1 + 1 = L
      · rw [heqL, Nat.mod_self] at hval; omega
      · have heq1 : r.val + 1 + 1 = 1 + L := by have := r.isLt; omega
        rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < L)] at hval
        omega
  have hsucc2_ne : ∀ r : Fin L, succF (succF r) ≠ r := fun r heq ↦
    hsucc_ne_pred r (hsucc_inj (heq.trans (hpred_succ r).symm))
  let Eplus : Fin N → Set (J × J) := fun i ↦
    ⋃ r : Fin L,
      {p : J × J | p.1 ∈ (cycleWordPrefix G D L w r.val).target ∧
        (cycleWordPrefix G D L w r.val).symm p.1 ∈ Tm i ∧
        p.1 ∈ (cycleStepPair G D (w r)).source ∧
        p.2 = cycleStepPair G D (w r) p.1}
  let Eminus : Fin N → Set (J × J) := fun i ↦ Prod.swap ⁻¹' Eplus i
  have hEplus_meas : ∀ i : Fin N, MeasurableSet (Eplus i) := fun i ↦ by
    refine MeasurableSet.iUnion fun r ↦ ?_
    have hb := cycleWordPrefix_borel G hD L w r.val
    have hs := cycleStepPair_isBorelPartialBijection G hD (w r)
    have h1 : MeasurableSet {p : J × J | p.1 ∈ (cycleWordPrefix G D L w r.val).target} :=
      measurable_fst hb.2.1
    have h2 : MeasurableSet {p : J × J | (cycleWordPrefix G D L w r.val).symm p.1 ∈ Tm i} :=
      (hb.2.2.2.comp measurable_fst) (hTm_meas i (Finset.mem_univ i))
    have h3 : MeasurableSet {p : J × J | p.1 ∈ (cycleStepPair G D (w r)).source} :=
      measurable_fst hs.measurableSet_source
    have h4 : MeasurableSet {p : J × J | p.2 = cycleStepPair G D (w r) p.1} :=
      measurable_snd.measurableSet_eq_of_standardBorel (hs.measurable.comp measurable_fst)
    have heq : {p : J × J | p.1 ∈ (cycleWordPrefix G D L w r.val).target ∧
        (cycleWordPrefix G D L w r.val).symm p.1 ∈ Tm i ∧
        p.1 ∈ (cycleStepPair G D (w r)).source ∧
        p.2 = cycleStepPair G D (w r) p.1} =
        {p : J × J | p.1 ∈ (cycleWordPrefix G D L w r.val).target} ∩
        ({p : J × J | (cycleWordPrefix G D L w r.val).symm p.1 ∈ Tm i} ∩
        ({p : J × J | p.1 ∈ (cycleStepPair G D (w r)).source} ∩
        {p : J × J | p.2 = cycleStepPair G D (w r) p.1})) := by
      ext p; simp
    rw [heq]
    exact h1.inter (h2.inter (h3.inter h4))
  have hEminus_meas : ∀ i : Fin N, MeasurableSet (Eminus i) :=
    fun i ↦ measurable_swap (hEplus_meas i)
  have hEplus_mem : ∀ (i : Fin N) (u z : J),
      (u, z) ∈ Eplus i ↔ ∃ x ∈ Tm i, ∃ r : Fin L, u = v x r ∧ z = v x (succF r) := by
    intro i u z
    simp only [Eplus, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨r, hut, hxm, hus, rfl⟩
      let x := (cycleWordPrefix G D L w r.val).symm u
      have hxS : x ∈ S := (hTm_sub i hxm).1
      have hxs : x ∈ (cycleWordPrefix G D L w r.val).source :=
        (cycleWordPrefix_le_source G D L w (by omega : r.val ≤ r.val + 1)) (hxS.1 r)
      have huv : v x r = u := (cycleWordPrefix G D L w r.val).right_inv hut
      have hstep := goodCycleSet_step_adj G hD w hxS r
      refine ⟨x, hxm, r, huv.symm, ?_⟩
      rw [← huv]
      exact hstep.2.1.symm
    · rintro ⟨x, hxm, r, rfl, rfl⟩
      have hxS : x ∈ S := (hTm_sub i hxm).1
      have hxs : x ∈ (cycleWordPrefix G D L w r.val).source :=
        (cycleWordPrefix_le_source G D L w (by omega : r.val ≤ r.val + 1)) (hxS.1 r)
      have hstep := goodCycleSet_step_adj G hD w hxS r
      refine ⟨r, (cycleWordPrefix G D L w r.val).map_source hxs, ?_, hstep.1, hstep.2.1⟩
      simpa [v, (cycleWordPrefix G D L w r.val).left_inv hxs] using hxm
  have hEplus_disj_minus : ∀ i j : Fin N, Disjoint (Eplus i) (Eminus j) := by
    intro i j
    rw [Set.disjoint_iff]
    rintro ⟨u, z⟩ ⟨h1, h2⟩
    rw [hEplus_mem] at h1
    change (z, u) ∈ Eplus j at h2
    rw [hEplus_mem] at h2
    rcases h1 with ⟨x, hxm, r, rfl, hzx⟩
    rcases h2 with ⟨y, hym, s, hzy, hus⟩
    have hxT := hTm_sub i hxm
    have hyT := hTm_sub j hym
    have hxy : x = y := hT_disj x hxT y hyT r (succF s) hus
    subst hxy
    have h1' : r = succF s := by
      by_contra hne
      exact hxT.1.2.2 r (succF s) hne hus
    have h2' : succF r = s := by
      by_contra hne
      exact hxT.1.2.2 (succF r) s hne (hzx.symm.trans hzy)
    rw [h1'] at h2'
    exact hsucc2_ne s h2'
  have hE_disj : ∀ {i j : Fin N}, i ≠ j →
      Disjoint (Eplus i ∪ Eminus i) (Eplus j ∪ Eminus j) := by
    intro i j hij
    rw [Set.disjoint_iff]
    rintro ⟨u, z⟩ ⟨hi, hj⟩
    have hmem : ∀ a b : Fin N, a ≠ b → (u, z) ∈ Eplus a → (u, z) ∈ Eplus b → False := by
      intro a b hab ha hb
      rw [hEplus_mem] at ha hb
      rcases ha with ⟨x, hxm, r, rfl, _⟩
      rcases hb with ⟨y, hym, s, hxy, _⟩
      have heq := hT_disj x (hTm_sub a hxm) y (hTm_sub b hym) r s hxy
      subst heq
      exact Set.disjoint_iff.mp (hTm_disj (Finset.mem_univ a) (Finset.mem_univ b) hab) ⟨hxm, hym⟩
    rcases hi with hip | him <;> rcases hj with hjp | hjm
    · exact hmem i j hij hip hjp
    · exact Set.disjoint_iff.mp (hEplus_disj_minus i j) ⟨hip, hjm⟩
    · exact Set.disjoint_iff.mp (hEplus_disj_minus j i) ⟨hjp, him⟩
    · change (z, u) ∈ Eplus i at him
      change (z, u) ∈ Eplus j at hjm
      rw [hEplus_mem] at him hjm
      rcases him with ⟨x, hxm, r, rfl, _⟩
      rcases hjm with ⟨y, hym, s, hxy, _⟩
      have heq := hT_disj x (hTm_sub i hxm) y (hTm_sub j hym) r s hxy
      subst heq
      exact Set.disjoint_iff.mp (hTm_disj (Finset.mem_univ i) (Finset.mem_univ j) hij) ⟨hxm, hym⟩
  let circFun : Fin N → J × J → ℝ := fun i ↦
    Set.indicator (Eplus i) (fun _ ↦ (1 : ℝ)) - Set.indicator (Eminus i) (fun _ ↦ (1 : ℝ))
  have hcirc_meas : ∀ i : Fin N, Measurable (circFun i) := fun i ↦
    (measurable_const.indicator (hEplus_meas i)).sub (measurable_const.indicator (hEminus_meas i))
  have hcirc_memLp : ∀ i : Fin N, MemLp (circFun i) 2 G.edgeMeasure := fun i ↦
    MemLp.of_bound (hcirc_meas i).aestronglyMeasurable 2 (ae_of_all _ fun p ↦ by
      dsimp [circFun]
      have h1 : |Set.indicator (Eplus i) (fun _ ↦ (1 : ℝ)) p| ≤ 1 := by
        by_cases hp : p ∈ Eplus i <;> simp [hp]
      have h2 : |Set.indicator (Eminus i) (fun _ ↦ (1 : ℝ)) p| ≤ 1 := by
        by_cases hp : p ∈ Eminus i <;> simp [hp]
      calc ‖Set.indicator (Eplus i) (fun _ ↦ (1 : ℝ)) p -
              Set.indicator (Eminus i) (fun _ ↦ (1 : ℝ)) p‖
          = |Set.indicator (Eplus i) (fun _ ↦ (1 : ℝ)) p -
              Set.indicator (Eminus i) (fun _ ↦ (1 : ℝ)) p| := Real.norm_eq_abs _
        _ ≤ |Set.indicator (Eplus i) (fun _ ↦ (1 : ℝ)) p| +
              |Set.indicator (Eminus i) (fun _ ↦ (1 : ℝ)) p| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add h1 h2
        _ = 2 := by ring)
  let vec : Fin N → Lp ℝ 2 G.edgeMeasure := fun i ↦ (hcirc_memLp i).toLp (circFun i)
  have hvec_mem : ∀ i : Fin N, vec i ∈ G.circulationSubspace := fun i ↦ by
    rw [mem_circulationSubspace_iff]
    refine ⟨Lp.aestronglyMeasurable _, (Lp.memLp _).integrable one_le_two, ?_, ?_⟩
    · have hmp : MeasurePreserving Prod.swap G.edgeMeasure G.edgeMeasure :=
        ⟨measurable_swap, G.edgeMeasure_map_swap⟩
      filter_upwards [(hcirc_memLp i).coeFn_toLp,
        hmp.quasiMeasurePreserving.ae_eq_comp (hcirc_memLp i).coeFn_toLp] with p hp1 hp2
      simp only [Function.comp_apply] at hp2
      rw [hp1, hp2]
      dsimp [circFun]
      have hswap_m : p.swap ∈ Eminus i ↔ p ∈ Eplus i := by
        change p.swap.swap ∈ Eplus i ↔ p ∈ Eplus i
        simp
      have hswap_p : p.swap ∈ Eplus i ↔ p ∈ Eminus i := Iff.rfl
      by_cases hp1' : p ∈ Eplus i
      · have hp2' : p ∉ Eminus i := Set.disjoint_left.mp (hEplus_disj_minus i i) hp1'
        simp [hp1', hp2', hswap_p, hswap_m]
      · by_cases hp2' : p ∈ Eminus i
        · simp [hp1', hp2', hswap_p, hswap_m]
        · simp [hp1', hp2', hswap_p, hswap_m]
    · filter_upwards [vertexSum_congr_ae_edgeMeasure G (hcirc_memLp i).coeFn_toLp] with u hu
      rw [hu]
      by_cases hexu : ∃ x ∈ Tm i, ∃ r : Fin L, u = v x r
      · rcases hexu with ⟨x, hxm, r, rfl⟩
        have hxS := (hTm_sub i hxm).1
        let y_out := v x (succF r)
        let y_in := v x (predF r)
        have hout_adj : G.graph.Adj (v x r) y_out := (goodCycleSet_step_adj G hD w hxS r).2.2
        have hin_adj : G.graph.Adj (v x r) y_in := by
          have hs := (goodCycleSet_step_adj G hD w hxS (predF r)).2.2
          change G.graph.Adj (v x (predF r)) (v x (succF (predF r))) at hs
          rw [hpred_succ r] at hs
          exact hs.symm
        have hout_in_ne : y_out ≠ y_in := fun h ↦
          absurd h (hxS.2.2 (succF r) (predF r) (hsucc_ne_pred r))
        have heq_plus : ∀ y : J, (v x r, y) ∈ Eplus i ↔ y = y_out := fun y ↦ by
          rw [hEplus_mem]
          refine ⟨?_, fun hy ↦ ⟨x, hxm, r, rfl, hy⟩⟩
          rintro ⟨x', hx'm, r', hr', rfl⟩
          have hxy := hT_disj x (hTm_sub i hxm) x' (hTm_sub i hx'm) r r' hr'
          subst hxy
          have hrr' : r = r' := by
            by_contra hne
            exact hxS.2.2 r r' hne hr'
          subst hrr'
          rfl
        have heq_minus : ∀ y : J, (v x r, y) ∈ Eminus i ↔ y = y_in := fun y ↦ by
          change (y, v x r) ∈ Eplus i ↔ y = y_in
          rw [hEplus_mem]
          refine ⟨?_, fun hy ↦ ⟨x, hxm, predF r, hy, by rw [hpred_succ]⟩⟩
          rintro ⟨x', hx'm, r', rfl, hr'⟩
          have hxy := hT_disj x (hTm_sub i hxm) x' (hTm_sub i hx'm) r (succF r') hr'
          subst hxy
          have hrr' : r = succF r' := by
            by_contra hne
            exact hxS.2.2 r (succF r') hne hr'
          have hpr : predF r = r' := hsucc_inj (by rw [hpred_succ, hrr'])
          exact congrArg (v x) hpr.symm
        rw [vertexSum_def]
        have hcongr : ∀ y : J, circFun i (v x r, y) =
            (if y = y_out then 1 else 0) + (if y = y_in then -1 else 0) := fun y ↦ by
          dsimp [circFun]
          by_cases h1 : y = y_out <;> by_cases h2 : y = y_in
          · exact absurd (h1.symm.trans h2) hout_in_ne
          · subst h1
            have hp : (v x r, y_out) ∈ Eplus i := (heq_plus y_out).mpr rfl
            have hm : (v x r, y_out) ∉ Eminus i := fun h ↦ h2 ((heq_minus y_out).mp h)
            simp [hp, hm, hout_in_ne]
          · subst h2
            have hp : (v x r, y_in) ∉ Eplus i := fun h ↦ h1 ((heq_plus y_in).mp h)
            have hm : (v x r, y_in) ∈ Eminus i := (heq_minus y_in).mpr rfl
            simp [hp, hm, hout_in_ne.symm]
          · have hp : (v x r, y) ∉ Eplus i := fun h ↦ h1 ((heq_plus y).mp h)
            have hm : (v x r, y) ∉ Eminus i := fun h ↦ h2 ((heq_minus y).mp h)
            simp [hp, hm, h1, h2]
        simp_rw [hcongr]
        rw [Finset.sum_add_distrib]
        have hout_mem : y_out ∈ (G.finite_neighborSet (v x r)).toFinset := by
          rw [Set.Finite.mem_toFinset]; exact hout_adj
        have hin_mem : y_in ∈ (G.finite_neighborSet (v x r)).toFinset := by
          rw [Set.Finite.mem_toFinset]; exact hin_adj
        rw [Finset.sum_ite_eq', ite_eq_left hout_mem, Finset.sum_ite_eq', ite_eq_left hin_mem]
        ring
      · rw [vertexSum_def]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hp : (u, y) ∉ Eplus i := by
          rw [hEplus_mem]
          rintro ⟨x, hxm, r, rfl, _⟩
          exact hexu ⟨x, hxm, r, rfl⟩
        have hm : (u, y) ∉ Eminus i := by
          change ¬ (y, u) ∈ Eplus i
          rw [hEplus_mem]
          rintro ⟨x, hxm, r, _, rfl⟩
          exact hexu ⟨x, hxm, succF r, rfl⟩
        simp [circFun, hp, hm]
  have hvec_ne : ∀ i : Fin N, vec i ≠ 0 := by
    intro i hi0
    have hcirc0 : circFun i =ᵐ[G.edgeMeasure] 0 := by
      have h1 := (hcirc_memLp i).coeFn_toLp
      have h2 := Lp.coeFn_zero ℝ 2 G.edgeMeasure
      change (vec i : J × J → ℝ) =ᵐ[G.edgeMeasure] circFun i at h1
      rw [hi0] at h1
      exact h1.symm.trans h2
    let r0 : Fin L := ⟨0, by omega⟩
    let φ0 := cycleStepPair G D (w r0)
    let F0 : Set (J × J) := (Tm i).graphOn φ0
    have hB0 := cycleStepPair_isBorelPartialBijection G hD (w r0)
    have hF0_meas : MeasurableSet F0 := by
      have heq : F0 = (Prod.fst ⁻¹' Tm i) ∩ {p : J × J | φ0 p.1 = p.2} := by
        ext ⟨x, y⟩; simp [F0, Set.mem_graphOn]
      rw [heq]
      exact (measurable_fst (hTm_meas i (Finset.mem_univ i))).inter
        ((hB0.measurable.comp measurable_fst).measurableSet_eq_of_standardBorel measurable_snd)
    have hF0_sub_E : F0 ⊆ Eplus i := by
      rintro ⟨x, y⟩ hxy
      obtain ⟨hxm, hy⟩ := Set.mem_graphOn.mp hxy
      dsimp only at hxm hy
      subst hy
      have hxS := (hTm_sub i hxm).1
      have hstep := goodCycleSet_step_adj G hD w hxS r0
      rw [hEplus_mem]
      refine ⟨x, hxm, r0, rfl, ?_⟩
      have h0eq : v x r0 = x := rfl
      have hs := hstep.2.1
      change v x (succF r0) = φ0 (v x r0) at hs
      rw [h0eq] at hs
      exact hs.symm
    have hF0_sub_adj : F0 ⊆ G.graph.adjSet := by
      rintro ⟨x, y⟩ hxy
      obtain ⟨hxm, hy⟩ := Set.mem_graphOn.mp hxy
      dsimp only at hxm hy
      subst hy
      have hxS := (hTm_sub i hxm).1
      exact (goodCycleSet_step_adj G hD w hxS r0).2.2
    have hF0_null : G.edgeMeasure F0 = 0 := by
      have hsub : F0 ⊆ {p : J × J | circFun i p ≠ 0} := by
        intro p hp
        have hpE := hF0_sub_E hp
        have hpm : p ∉ Eminus i := Set.disjoint_left.mp (hEplus_disj_minus i i) hpE
        simp [circFun, hpE, hpm]
      exact measure_mono_null hsub hcirc0
    have hF0_unnorm0 : G.unnormEdgeMeasure F0 = 0 := by
      have hdef : G.edgeMeasure = (ENNReal.ofReal G.averageDegree)⁻¹ • G.unnormEdgeMeasure := by
        rw [G.edgeMeasure_def, ite_eq_right hdeg_pos.ne']
      rw [hdef, smul_apply, smul_eq_mul, mul_eq_zero] at hF0_null
      refine hF0_null.resolve_left ?_
      simp [ENNReal.inv_eq_zero, ENNReal.ofReal_ne_top]
    have hF0_unnorm_eq : G.unnormEdgeMeasure F0 = G.measure (Tm i) := by
      rw [G.unnormEdgeMeasure_apply hF0_meas, Set.inter_eq_left.mpr hF0_sub_adj,
        ← lintegral_indicator_one (hTm_meas i (Finset.mem_univ i))]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ Tm i
      · have hsec : Descriptive.verticalSection F0 x = {φ0 x} := by
          ext y; simp [F0, Descriptive.mem_verticalSection, Set.mem_graphOn, hx, eq_comm]
        rw [hsec, Set.encard_singleton, ENat.toENNReal_one, Set.indicator_of_mem hx, Pi.one_apply]
      · have hsec : Descriptive.verticalSection F0 x = ∅ := by
          ext y; simp [F0, Descriptive.mem_verticalSection, Set.mem_graphOn, hx]
        rw [hsec, Set.encard_empty, ENat.toENNReal_zero, Set.indicator_of_notMem hx]
    rw [hF0_unnorm_eq] at hF0_unnorm0
    exact (hTm_pos i).ne' hF0_unnorm0
  have hvec_orth :
      Pairwise fun i j : Fin N ↦ @inner ℝ (Lp ℝ 2 G.edgeMeasure) _ (vec i) (vec j) = 0 := by
    intro i j hij
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun p ↦ @inner ℝ ℝ _ (vec i p) (vec j p)) =ᵐ[G.edgeMeasure] 0 := by
      filter_upwards [(hcirc_memLp i).coeFn_toLp, (hcirc_memLp j).coeFn_toLp] with p hpi hpj
      rw [RCLike.inner_apply, conj_trivial, hpi, hpj, Pi.zero_apply]
      by_cases hip : p ∈ Eplus i ∪ Eminus i
      · have hjp : p ∉ Eplus j ∪ Eminus j := Set.disjoint_left.mp (hE_disj hij) hip
        have hjp1 : p ∉ Eplus j := fun h ↦ hjp (Or.inl h)
        have hjp2 : p ∉ Eminus j := fun h ↦ hjp (Or.inr h)
        simp [circFun, hjp1, hjp2]
      · have hip1 : p ∉ Eplus i := fun h ↦ hip (Or.inl h)
        have hip2 : p ∉ Eminus i := fun h ↦ hip (Or.inr h)
        simp [circFun, hip1, hip2]
    rw [integral_congr_ae hae]
    exact integral_zero _ _
  let subVec : Fin N → G.circulationSubspace := fun i ↦ ⟨vec i, hvec_mem i⟩
  have hli : LinearIndependent ℝ subVec := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero
      (fun i h ↦ hvec_ne i (congrArg Subtype.val h)) fun i j hij ↦ hvec_orth hij
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

/-- Any graphing on a standard Borel space with atomless vertex measure and finite-dimensional $L^2$
circulation space is a treeing. -/
theorem isTreeing_of_finiteDimensional_circulationSubspace (G : Graphing J)
    [MeasureTheory.IsAtomless G.measure]
    (hfd : FiniteDimensional ℝ G.circulationSubspace) : G.IsTreeing := by
  by_contra hnt
  exact not_finiteDimensional_circulationSubspace_of_not_isTreeing G hnt hfd

end CycleObstruction

section Witnesses

/-- `completeTwoGraphing` (`K₂`) is a treeing. -/
theorem isTreeing_completeTwoGraphing : completeTwoGraphing.IsTreeing := by
  rw [Graphing.isTreeing_iff]
  have hemp : completeTwoGraphing.cycleVertexSet = ∅ := by
    ext x
    simp only [Graphing.mem_cycleVertexSet_iff, Set.mem_empty_iff_false, iff_false, not_exists]
    intro c hc
    have h3 : 3 ≤ c.length := hc.three_le_length
    have hcard : (Set.Iio c.length).ncard ≤ (Set.univ : Set (Fin 2)).ncard :=
      Set.ncard_le_ncard_of_injOn c.getVert (fun _ _ ↦ Set.mem_univ _) hc.getVert_injOn'
    have hcard_iio : (Set.Iio c.length).ncard = c.length := by
      rw [show Set.Iio c.length = (Finset.range c.length : Set ℕ) by ext; simp,
        Set.ncard_coe_finset, Finset.card_range]
    rw [hcard_iio, Set.ncard_univ, Nat.card_fin] at hcard
    omega
  rw [hemp, measure_empty]

/-- Every circulation on `completeTwoGraphing` vanishes almost everywhere: its $L^2$ circulation
subspace is trivial (`⊥`). -/
theorem circulationSubspace_completeTwoGraphing :
    completeTwoGraphing.circulationSubspace = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [Graphing.mem_circulationSubspace_iff] at hf
  have hm0 : completeTwoGraphing.measure {0} ≠ 0 := by
    simp [completeTwoGraphing_def]
  have hm1 : completeTwoGraphing.measure {1} ≠ 0 := by
    simp [completeTwoGraphing_def]
  have hsum0 : completeTwoGraphing.vertexSum (f : Fin 2 × Fin 2 → ℝ) 0 = 0 := by
    have hae := hf.2.2.2
    rw [ae_iff] at hae
    by_contra hne
    have hsub : {(0 : Fin 2)} ⊆ {x : Fin 2 | ¬ completeTwoGraphing.vertexSum f x = 0} :=
      fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact hne
    exact hm0 (measure_mono_null hsub hae)
  have hsum1 : completeTwoGraphing.vertexSum (f : Fin 2 × Fin 2 → ℝ) 1 = 0 := by
    have hae := hf.2.2.2
    rw [ae_iff] at hae
    by_contra hne
    have hsub : {(1 : Fin 2)} ⊆ {x : Fin 2 | ¬ completeTwoGraphing.vertexSum f x = 0} :=
      fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact hne
    exact hm1 (measure_mono_null hsub hae)
  have h01 : f (0, 1) = 0 := by
    have hset : (completeTwoGraphing.finite_neighborSet 0).toFinset = {1} := by
      ext y; fin_cases y <;> simp [completeTwoGraphing_def]
    simpa [Graphing.vertexSum_def, hset] using hsum0
  have h10 : f (1, 0) = 0 := by
    have hset : (completeTwoGraphing.finite_neighborSet 1).toFinset = {0} := by
      ext y; fin_cases y <;> simp [completeTwoGraphing_def]
    simpa [Graphing.vertexSum_def, hset] using hsum1
  refine Lp.ext ?_
  have hae0 : (f : Fin 2 × Fin 2 → ℝ) =ᵐ[completeTwoGraphing.edgeMeasure] 0 := by
    filter_upwards [ae_iff.mpr completeTwoGraphing.edgeMeasure_compl_adjSet] with p hp
    have hadj : completeTwoGraphing.graph.Adj p.1 p.2 := hp
    rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b
    · exact absurd hadj (by simp [completeTwoGraphing_def])
    · exact h01
    · exact h10
    · exact absurd hadj (by simp [completeTwoGraphing_def])
  exact hae0.trans (Lp.coeFn_zero ℝ 2 completeTwoGraphing.edgeMeasure).symm

/-- `completeTwoGraphing` has $0$-dimensional $L^2$ circulation subspace. -/
theorem finrank_circulationSubspace_completeTwoGraphing :
    Module.finrank ℝ completeTwoGraphing.circulationSubspace = 0 := by
  rw [circulationSubspace_completeTwoGraphing, finrank_bot]

/-- Positive non-treeing witness: the triangle graphing `K₃` on `Fin 3`. -/
@[expose] noncomputable def cycleThreeGraphing : Graphing (Fin 3) :=
  Graphing.ofFiniteGraph (⊤ : SimpleGraph (Fin 3))

theorem cycleThreeGraphing_def :
    cycleThreeGraphing = Graphing.ofFiniteGraph (⊤ : SimpleGraph (Fin 3)) := rfl

/-- `cycleThreeGraphing` (`K₃`) is a.e. `2`-regular. -/
theorem isRegular_cycleThreeGraphing : cycleThreeGraphing.IsRegular 2 := by
  rw [Graphing.isRegular_iff]
  refine ae_of_all _ fun x ↦ ?_
  have heq : cycleThreeGraphing.graph.neighborSet x = {x}ᶜ := by
    ext y; simp [cycleThreeGraphing_def, ne_comm]
  rw [Graphing.deg_def, heq, Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]

/-- `cycleThreeGraphing` (`K₃`) is not a treeing (`cycleVertexSet = Set.univ`). -/
theorem not_isTreeing_cycleThreeGraphing : ¬ cycleThreeGraphing.IsTreeing := by
  rw [Graphing.isTreeing_iff]
  have huniv : cycleThreeGraphing.cycleVertexSet = Set.univ := by
    ext x
    simp only [Graphing.mem_cycleVertexSet_iff, Set.mem_univ, iff_true]
    have hadj : ∀ a b : Fin 3, a ≠ b → cycleThreeGraphing.graph.Adj a b := fun a b h ↦ by
      rw [cycleThreeGraphing_def, Graphing.ofFiniteGraph_graph]
      exact h
    have hcyc : ∀ (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a),
        (Walk.cons (hadj a b hab)
          (Walk.cons (hadj b c hbc) (Walk.cons (hadj c a hca) Walk.nil))).IsCycle :=
      fun a b c hab hbc hca ↦ by
        rw [Walk.isCycle_def]
        refine ⟨?_, (by simp), ?_⟩
        · simp [Walk.isTrail_def, hab, hbc, hca, hab.symm, hca.symm]
        · simp [hbc, hca, hab.symm]
    fin_cases x
    · exact ⟨_, hcyc 0 1 2 (by decide) (by decide) (by decide)⟩
    · exact ⟨_, hcyc 1 2 0 (by decide) (by decide) (by decide)⟩
    · exact ⟨_, hcyc 2 0 1 (by decide) (by decide) (by decide)⟩
  rw [huniv, measure_univ]
  exact one_ne_zero

/-- Explicit cyclic flow around `0 → 1 → 2 → 0` on `cycleThreeGraphing`. -/
@[expose] def cycleThreeCirc (p : Fin 3 × Fin 3) : ℝ :=
  if p = (0, 1) ∨ p = (1, 2) ∨ p = (2, 0) then 1
  else if p = (1, 0) ∨ p = (2, 1) ∨ p = (0, 2) then -1
  else 0

theorem cycleThreeCirc_def (p : Fin 3 × Fin 3) :
    cycleThreeCirc p =
      if p = (0, 1) ∨ p = (1, 2) ∨ p = (2, 0) then 1
      else if p = (1, 0) ∨ p = (2, 1) ∨ p = (0, 2) then -1
      else 0 := rfl

/-- `cycleThreeCirc` is a circulation on `cycleThreeGraphing`. -/
theorem isCirculation_cycleThreeCirc : cycleThreeGraphing.IsCirculation cycleThreeCirc := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_, ae_of_all _ ?_, ae_of_all _ ?_⟩
  · exact Integrable.of_finite
  · rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> norm_num [cycleThreeCirc_def]
  · intro x
    have hset : (cycleThreeGraphing.finite_neighborSet x).toFinset = Finset.univ.erase x := by
      ext y; simp [cycleThreeGraphing_def, ne_comm]
    rw [Graphing.vertexSum_def, hset]
    fin_cases x <;> norm_num [Finset.sum_erase_eq_sub, Fin.sum_univ_three, cycleThreeCirc_def]

end Witnesses

end Graphing

end SimpleGraph


