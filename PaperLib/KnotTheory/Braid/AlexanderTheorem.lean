/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Braid.AlexanderMarkov
public import TauCeti.KnotTheory.BraidWord.PDCode
public import TauCeti.KnotTheory.Markov.Closure
public import TauCeti.KnotTheory.PDCode.Planar

import Mathlib.Tactic.FinCases
import TauCeti.Data.Fin.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.KnotTheory.BraidWord.Components
import TauCeti.KnotTheory.BraidWord.CrossingInsertion
import TauCeti.KnotTheory.BraidWord.DoubleCrossing.ExternalArcs
import TauCeti.KnotTheory.BraidWord.FreeCancellation.Closure
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Circle.Orientation
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Equivalence
import TauCeti.KnotTheory.PDCode.Reidemeister.One.Planar
import TauCeti.KnotTheory.PDCode.Reidemeister.Three.Planar
import TauCeti.KnotTheory.PDCode.VertexResolution

/-!
# Alexander's Braiding Theorem for Planar Oriented PD-Codes

This module derives Alexander's braiding theorem
`TauCeti.OrientedPDCode.exists_reidemeisterEquiv_braidWord_closure` (Alexander 1923; Vogel 1990;
Lickorish 1997, Theorem 2.1) asserting that every planar oriented PD-code is Reidemeister
equivalent to the closure of some finite braid word from
`PaperLib.OrientedPDCode.exists_braidWord_reidemeisterEquiv_closure`
(`PaperLib.KnotTheory.Braid.AlexanderMarkov`), derives its positive-component and
`TauCeti.MarkovBraid` corollaries (`exists_reidemeisterEquiv_braidWord_closure_pos`,
`exists_reidemeisterEquiv_markovBraid_closure`), and proves unmarked results strictly under standard
Lean axioms:

1. `TauCeti.OrientedPDCode.exists_reidemeisterEquiv_braidWord_closure_of_zero`: every
   crossing-free oriented PD-code (`m = 0`), with arbitrary circle orientations, is Reidemeister
   equivalent via `PaperLib.OrientedPDCode.reidemeisterEquiv_closure_nil` to the trivial braid
   closure on `D.crossinglessComponentCount` strands.
2. `TauCeti.OrientedPDCode.reidemeisterEquiv_positiveKink_braidWord_closure`: explicit `1`-crossing
   witness showing `TauCeti.OrientedPDCode.positiveKink` is Reidemeister equivalent to the
   one-strand trivial braid closure.
3. `KnotTheory.isPlanar_braidWord_closure`,
   `KnotTheory.not_reidemeisterEquiv_braidWord_closure_of_not_isPlanar`, and
   `KnotTheory.exists_nonplanar_oneCrossing_not_reidemeisterEquiv_braidWord_closure`: universal
   planarity of closed braids and sharpness of the planarity hypothesis `IsPlanar`, witnessed by a
   `1`-crossing nonplanar oriented diagram code.

## Main declarations

* `TauCeti.OrientedPDCode.exists_reidemeisterEquiv_braidWord_closure`.
* `TauCeti.OrientedPDCode.exists_reidemeisterEquiv_braidWord_closure_pos`,
  `TauCeti.OrientedPDCode.exists_reidemeisterEquiv_markovBraid_closure`.
* `TauCeti.OrientedPDCode.exists_reidemeisterEquiv_braidWord_closure_of_zero`,
  `TauCeti.OrientedPDCode.reidemeisterEquiv_positiveKink_braidWord_closure`,
  `KnotTheory.isPlanar_braidWord_closure`,
  `KnotTheory.not_reidemeisterEquiv_braidWord_closure_of_not_isPlanar`,
  `KnotTheory.exists_nonplanar_oneCrossing_not_reidemeisterEquiv_braidWord_closure`
  (proved under standard Lean axioms).

## References

* Matthew Stevens, *Knots, Braids, and Knot Invariants*, arXiv:2202.06118 (2022) (source
  licensed under CC0 1.0).
-/

public section

open TauCeti

namespace TauCeti.OrientedPDCode

/-- **Alexander's theorem for planar oriented PD-codes** (J. W. Alexander, *Proc. Natl. Acad. Sci.
USA* 9 (1923), no. 3, 93–95; P. Vogel, *Comment. Math. Helv.* 65 (1990), no. 1, 104–113; W. B. R.
Lickorish, *An Introduction to Knot Theory*, Springer GTM 175 (1997), Theorem 2.1): every planar
oriented PD-code `D` is Reidemeister equivalent to the closure `w.closure` of some braid word
`w : BraidWord n`. Derived from
`PaperLib.OrientedPDCode.exists_braidWord_reidemeisterEquiv_closure` when
`0 < D.toPDCode.componentCount`, and from `PaperLib.OrientedPDCode.reidemeisterEquiv_closure_nil`
when `D.toPDCode.componentCount = 0` (which forces `m = 0`). -/
theorem exists_reidemeisterEquiv_braidWord_closure {m : ℕ} (D : OrientedPDCode m)
    (hPlan : D.toPDCode.IsPlanar) :
    ∃ (n : ℕ) (w : BraidWord n), D.ReidemeisterEquiv w.closure := by
  by_cases hPos : 0 < D.toPDCode.componentCount
  · obtain ⟨k, w, hw⟩ :=
      PaperLib.OrientedPDCode.exists_braidWord_reidemeisterEquiv_closure D hPlan hPos
    exact ⟨k + 1, w, hw⟩
  · have hm : m = 0 := by
      by_contra hm0
      exact hPos (D.toPDCode.componentCount_pos hm0)
    subst hm
    exact ⟨D.crossinglessComponentCount, [],
      PaperLib.OrientedPDCode.reidemeisterEquiv_closure_nil D⟩

/-- Positive-component refinement of Alexander's theorem: every nonempty planar oriented PD-code is
Reidemeister equivalent to the closure of a braid word on at least one strand (`n + 1`). -/
theorem exists_reidemeisterEquiv_braidWord_closure_pos {m : ℕ} (D : OrientedPDCode m)
    (hPlan : D.toPDCode.IsPlanar) (hPos : 0 < D.toPDCode.componentCount) :
    ∃ (n : ℕ) (w : BraidWord (n + 1)), D.ReidemeisterEquiv w.closure :=
  PaperLib.OrientedPDCode.exists_braidWord_reidemeisterEquiv_closure D hPlan hPos

/-- Every nonempty planar oriented PD-code is Reidemeister equivalent to the closure of some
`MarkovBraid`. -/
theorem exists_reidemeisterEquiv_markovBraid_closure {m : ℕ} (D : OrientedPDCode m)
    (hPlan : D.toPDCode.IsPlanar) (hPos : 0 < D.toPDCode.componentCount) :
    ∃ (β : MarkovBraid) (w : BraidWord (β.predStrands + 1)),
      w.toBraid = β.braid ∧ D.ReidemeisterEquiv w.closure := by
  obtain ⟨n, w, hw⟩ := D.exists_reidemeisterEquiv_braidWord_closure_pos hPlan hPos
  exact ⟨⟨n, w.toBraid⟩, w, rfl, hw⟩

/-- **Unconditional crossing-free base case (`m = 0`)**: every zero-crossing oriented PD-code,
including crossingless unlinks with arbitrary component orientations, is Reidemeister equivalent
under standard Lean axioms to the trivial braid closure on `D.crossinglessComponentCount`
strands. -/
theorem exists_reidemeisterEquiv_braidWord_closure_of_zero (D : OrientedPDCode 0) :
    ∃ (n : ℕ) (w : BraidWord n), D.ReidemeisterEquiv w.closure :=
  ⟨D.crossinglessComponentCount, [], PaperLib.OrientedPDCode.reidemeisterEquiv_closure_nil D⟩

private theorem empty_adjoinCircle_eq_unknot (o : Bool) : empty.adjoinCircle o = unknot o := by
  rw [eq_unlink (empty.adjoinCircle o), eq_unlink (unknot o)]
  congr 1
  simp

private theorem empty_adjoinKink_true_true : empty.adjoinKink true true = positiveKink := by
  have hs (s : Fin 4) :
      PDCode.halfEdgeSuccEquiv 0 (.inr s) = PDCode.crossingSlotEquiv 1 (0, s) :=
    (PDCode.crossingSlotEquiv_succ_last s).symm
  have hsurj (P : Fin (4 * 1) → Prop) (h : ∀ s, P (PDCode.halfEdgeSuccEquiv 0 (.inr s)))
      (x : Fin (4 * 1)) : P x := by
    obtain ⟨y | s, rfl⟩ := (PDCode.halfEdgeSuccEquiv 0).surjective x
    exacts [y.elim0, h s]
  apply OrientedPDCode.ext
  · apply PDCode.ext
    · exact Equiv.ext (hsurj _ fun s ↦ by simp)
    · exact Subtype.ext (Equiv.ext (hsurj _ fun s ↦ by
        rw [toPDCode_adjoinKink, PDCode.adjoinKink_edgePair_inr, toPDCode_positiveKink, hs, hs,
          PDCode.kink_edgePair_apply]))
    · simp [← empty.card_crossinglessComponents]
    · funext i
      obtain rfl : i = Fin.last 0 := Fin.ext (by omega)
      rw [toPDCode_adjoinKink, PDCode.adjoinKink_overPair, Fin.snoc_last,
        toPDCode_positiveKink, PDCode.kink_overPair]
  · refine funext (hsurj _ fun s ↦ ?_)
    rw [orientation_adjoinKink_inr, orientation_positiveKink]
    have hv (t : Fin 4) : (PDCode.halfEdgeSuccEquiv 0 (.inr t)).val = t.val := by
      simpa using PDCode.halfEdgeSuccEquiv_apply_inr_val (n := 0) t
    fin_cases s <;> simp [Fin.ext_iff, hv]
  · simp

private theorem reidemeisterEquiv_positiveKink_unknot :
    ReidemeisterEquiv positiveKink (unknot true) := by
  rw [← empty_adjoinKink_true_true, ← empty_adjoinCircle_eq_unknot]
  exact (reidemeisterEquiv_adjoinKink empty true true).symm

/-- **Unconditional `1`-crossing witness**: `positiveKink` is Reidemeister equivalent under
standard Lean axioms to the closure of the trivial `1`-strand braid word `[]`. -/
theorem reidemeisterEquiv_positiveKink_braidWord_closure :
    positiveKink.ReidemeisterEquiv (BraidWord.closure ([] : BraidWord 1)) := by
  rw [BraidWord.closure_nil, Multiset.replicate_one, ← crossinglessComponents_unknot true,
    ← (unknot true).eq_unlink]
  exact reidemeisterEquiv_positiveKink_unknot

end TauCeti.OrientedPDCode

namespace KnotTheory

open Equiv Equiv.Perm

private theorem isPlanar_adjoinCircle {n : ℕ} (D : PDCode n) :
    D.adjoinCircle.IsPlanar ↔ D.IsPlanar := by
  have ht : D.adjoinCircle.toPermutationTriple = D.toPermutationTriple :=
    PermutationTriple.ext_of_two (by simp [PDCode.crossingRotation_def]) (by simp)
  rw [PDCode.isPlanar_def, PDCode.isPlanar_def, ht]

private theorem isReidemeisterMove_isPlanar_iff {x y : Σ n, OrientedPDCode n}
    (h : OrientedPDCode.IsReidemeisterMove x y) :
    x.2.toPDCode.IsPlanar ↔ y.2.toPDCode.IsPlanar := by
  cases h with
  | relabel | rotateCrossing | reidemeisterOne => simp
  | adjoinKink | insertCircleClasp | adjoinTwoCircleClasp => simp
  | insertClasp _ _ _ _ _ _ hpq => simp [hpq]
  | reidemeisterThree D c h =>
    simpa using (PDCode.isPlanar_reidemeisterThree_iff D.toPDCode c h.arcs).symm

private theorem reidemeisterEquiv_isPlanar_iff {n m : ℕ} {D : OrientedPDCode n}
    {D' : OrientedPDCode m} (h : OrientedPDCode.ReidemeisterEquiv D D') :
    D.toPDCode.IsPlanar ↔ D'.toPDCode.IsPlanar :=
  h.induction (fun hm ↦ isReidemeisterMove_isPlanar_iff hm) (fun _ ↦ Iff.rfl)
    (fun _ ih ↦ ih.symm) (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

section BraidPlanarity

open BraidGroup BraidWord PDCode OrientedPDCode

private theorem slotSmoothing_overPair_incomingSlot {n : ℕ} (w : BraidWord n) (j : Fin w.length)
    {p : Fin n} (hp : p = strand w[j.val].1 ∨ p = strandSucc w[j.val].1) :
    PDCode.slotSmoothing
        (bif w.closure.overPair j then w.closure.overPair j else !w.closure.overPair j)
        (w.incomingSlot j p) = w.outgoingSlot j p := by
  have hb : (bif w.closure.overPair j then w.closure.overPair j else !w.closure.overPair j) =
      true := by cases w.closure.overPair j <;> rfl
  rw [hb]
  rcases hp with rfl | rfl <;>
    simp only [incomingSlot_strand, outgoingSlot_strand, incomingSlot_strandSucc,
      outgoingSlot_strandSucc, PDCode.slotSmoothing_true] <;> decide

private theorem nextCrossing_cons_zero_of_nil {n : ℕ} (v : BraidWord n) (i : Fin (n - 1))
    (ε : ℤˣ) {p : Fin n} (hp : p = strand i ∨ p = strandSucc i) (hv : v.crossingsAt p = []) :
    nextCrossing ((i, ε) :: v) p 0 = 0 := by
  rw [nextCrossing_def, crossingsAt_cons, ite_eq_left_iff.mpr fun h ↦ absurd hp h, hv]
  simp

private theorem toPermutationTriple_resolveCrossing_cons_cons {n : ℕ} (v : BraidWord n)
    (i : Fin (n - 1)) (ε : ℤˣ) :
    ((closure ((i, -ε) :: (i, ε) :: v)).toPDCode.resolveCrossing 0
        ((closure ((i, -ε) :: (i, ε) :: v)).overPair 0)).toPermutationTriple =
      (closure ((i, ε) :: v)).toPDCode.toPermutationTriple := by
  let u : BraidWord n := (i, ε) :: v
  let w : BraidWord n := (i, -ε) :: (i, ε) :: v
  set R : PDCode u.length := w.closure.toPDCode.resolveCrossing 0 (w.closure.overPair 0)
  refine PermutationTriple.ext_of_two (by simp [PDCode.crossingRotation_def, R]) ?_
  suffices huR : u.closure.edgePair = R.edgePair by
    rw [PDCode.toPermutationTriple_σ1, PDCode.toPermutationTriple_σ1, ← huR]
  refine u.edgePair_closure_eq_of_outgoingSlot fun j p hj ↦ ?_
  have h0_to_1 {p' : Fin n} (hp' : p' = strand i ∨ p' = strandSucc i) :
      w.closure.edgePair.val (w.closure.crossing 0 (PDCode.slotSmoothing
        (bif w.closure.overPair 0 then w.closure.overPair 0 else !w.closure.overPair 0)
        (w.incomingSlot 0 p'))) =
        w.closure.crossing ((0 : Fin w.length).succAbove (0 : Fin u.length))
          (u.incomingSlot 0 p') := by
    have hin1 : w.incomingSlot 1 p' = u.incomingSlot 0 p' :=
      incomingSlot_congr (w := u) (w' := w) (i := 0) (j := 1) rfl p'
    rw [slotSmoothing_overPair_incomingSlot w 0 (by simpa [w] using hp'),
      w.edgePair_closure_outgoingSlot ((w.mem_crossingsAt (j := 0)).mpr (by simpa [w] using hp')),
      nextCrossing_cons_cons_zero v i (-ε) ε hp', hin1, Fin.succAbove_zero, Fin.succ_zero_eq_one]
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · have hp : p = strand i ∨ p = strandSucc i := by
      simpa [u] using (u.mem_crossingsAt (j := 0)).mp hj
    have hout1 : w.outgoingSlot 1 p = u.outgoingSlot 0 p :=
      outgoingSlot_congr (w := u) (w' := w) (i := 0) (j := 1) rfl p
    by_cases hv : v.crossingsAt p = []
    · have hu_arc : u.closure.edgePair.val (crossingSlotEquiv u.length (0, u.outgoingSlot 0 p)) =
          crossingSlotEquiv u.length (0, u.incomingSlot 0 p) := by
        have h := u.edgePair_closure_outgoingSlot hj
        rwa [crossing_closure, crossing_closure, nextCrossing_cons_zero_of_nil v i ε hp hv] at h
      have hw_arc : w.closure.edgePair.val (w.closure.crossing
          ((0 : Fin w.length).succAbove (0 : Fin u.length)) (u.outgoingSlot 0 p)) =
          w.closure.crossing 0 (w.incomingSlot 0 p) := by
        change w.closure.edgePair.val
          (w.closure.crossing (Fin.succ (0 : Fin u.length)) (u.outgoingSlot 0 p)) = _
        rw [Fin.succ_zero_eq_one, ← hout1]
        exact edgePair_closure_cons_cons_outgoingSlot_one_of_nil v i (-ε) ε hp hv
      rw [hu_arc]
      exact (w.closure.toPDCode.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
        (0 : Fin w.length) (w.closure.overPair 0) hw_arc (h0_to_1 hp)).symm
    · set hd : Fin u.length := ((v.crossingsAt p).head hv).succ
      have hin_hd : u.incomingSlot hd p = v.incomingSlot ((v.crossingsAt p).head hv) p :=
        incomingSlot_congr (w := v) (w' := u) (i := (v.crossingsAt p).head hv) (j := hd) rfl p
      have hu_arc : u.closure.edgePair.val (crossingSlotEquiv u.length (0, u.outgoingSlot 0 p)) =
          crossingSlotEquiv u.length (hd, u.incomingSlot hd p) := by
        simpa only [crossing_closure, hin_hd] using
          edgePair_closure_cons_outgoingSlot_zero v i ε hp hv
      have hw_arc : w.closure.edgePair.val (w.closure.crossing
          ((0 : Fin w.length).succAbove (0 : Fin u.length)) (u.outgoingSlot 0 p)) =
          w.closure.crossing ((0 : Fin w.length).succAbove hd) (u.incomingSlot hd p) := by
        change w.closure.edgePair.val
          (w.closure.crossing (Fin.succ (0 : Fin u.length)) (u.outgoingSlot 0 p)) =
            w.closure.crossing hd.succ (u.incomingSlot hd p)
        rw [Fin.succ_zero_eq_one, ← hout1, hin_hd]
        exact edgePair_closure_cons_cons_outgoingSlot_one_of_ne_nil v i (-ε) ε hp hv
      rw [hu_arc]
      exact (w.closure.toPDCode.resolveCrossing_edgePair_val_of_edgePair_val_eq
        (0 : Fin w.length) (w.closure.overPair 0) hw_arc).symm
  · have hk : k ∈ v.crossingsAt p := by simpa [u] using (u.mem_crossingsAt (j := k.succ)).mp hj
    set ks : Fin u.length := k.succ
    have hout_k : u.outgoingSlot ks p = v.outgoingSlot k p :=
      outgoingSlot_congr (w := v) (w' := u) (i := k) (j := ks) rfl p
    have hu_mem := edgePair_closure_cons_of_mem v i ε hk
    have hw_mem := edgePair_closure_cons_cons_of_mem v i (-ε) ε hk
    dsimp only at hw_mem
    by_cases hcond : (p = strand i ∨ p = strandSucc i) ∧
        v.nextCrossing p k = (v.crossingsAt p).head (List.ne_nil_of_mem hk)
    · have hu_arc : u.closure.edgePair.val (crossingSlotEquiv u.length (ks, u.outgoingSlot ks p)) =
          crossingSlotEquiv u.length (0, u.incomingSlot 0 p) := by
        rw [hout_k]
        simpa [u, ks, crossing_closure, hcond] using hu_mem
      have hw_arc : w.closure.edgePair.val
          (w.closure.crossing ((0 : Fin w.length).succAbove ks) (u.outgoingSlot ks p)) =
            w.closure.crossing 0 (w.incomingSlot 0 p) := by
        change w.closure.edgePair.val (w.closure.crossing ks.succ (u.outgoingSlot ks p)) = _
        rw [hout_k]
        simpa [w, ks, hcond] using hw_mem
      rw [hu_arc]
      exact (w.closure.toPDCode.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
        (0 : Fin w.length) (w.closure.overPair 0) hw_arc (h0_to_1 hcond.1)).symm
    · set nks : Fin u.length := (v.nextCrossing p k).succ
      have hin_nk : u.incomingSlot nks p = v.incomingSlot (v.nextCrossing p k) p :=
        incomingSlot_congr (w := v) (w' := u) (i := v.nextCrossing p k) (j := nks) rfl p
      have hu_arc : u.closure.edgePair.val (crossingSlotEquiv u.length (ks, u.outgoingSlot ks p)) =
          crossingSlotEquiv u.length (nks, u.incomingSlot nks p) := by
        rw [hout_k, hin_nk]
        simpa [u, ks, nks, crossing_closure, hcond] using hu_mem
      have hw_arc : w.closure.edgePair.val
          (w.closure.crossing ((0 : Fin w.length).succAbove ks) (u.outgoingSlot ks p)) =
            w.closure.crossing ((0 : Fin w.length).succAbove nks) (u.incomingSlot nks p) := by
        change w.closure.edgePair.val (w.closure.crossing ks.succ (u.outgoingSlot ks p)) =
          w.closure.crossing nks.succ (u.incomingSlot nks p)
        rw [hout_k, hin_nk]
        simpa [w, ks, nks, hcond] using hw_mem
      rw [hu_arc]
      exact (w.closure.toPDCode.resolveCrossing_edgePair_val_of_edgePair_val_eq
        (0 : Fin w.length) (w.closure.overPair 0) hw_arc).symm

end BraidPlanarity

/-- For every strand count `n` and every braid word `w` on `n` strands, the oriented closure
diagram `w.closure` is planar. -/
theorem isPlanar_braidWord_closure {n : ℕ} (w : BraidWord n) : w.closure.toPDCode.IsPlanar := by
  induction w with
  | nil => exact PDCode.isPlanar_of_zero _
  | cons x v ih =>
    rcases x with ⟨i, ε⟩
    have hstep : BraidWord.FreeCancelStep v ((i, -ε) :: (i, ε) :: v) := by
      simpa only [List.nil_append, List.cons_append, neg_neg] using
        BraidWord.FreeCancelStep.insert ([] : BraidWord n) v i (-ε)
    have hw := (reidemeisterEquiv_isPlanar_iff
      (BraidWord.reidemeisterEquiv_closure_of_freeCancelStep hstep)).mp ih
    have hres := PDCode.IsPlanar.resolveCrossing
      (D := (BraidWord.closure ((i, -ε) :: (i, ε) :: v)).toPDCode)
      (0 : Fin (((i, ε) :: v).length + 1))
      ((BraidWord.closure ((i, -ε) :: (i, ε) :: v)).overPair 0) hw
    rw [PDCode.isPlanar_def, toPermutationTriple_resolveCrossing_cons_cons] at hres
    exact (PDCode.isPlanar_def _).mpr hres

/-- No nonplanar oriented planar-diagram code is Reidemeister equivalent to the closure of any
braid word. -/
theorem not_reidemeisterEquiv_braidWord_closure_of_not_isPlanar {m n : ℕ} {D : OrientedPDCode m}
    (hD : ¬ D.toPDCode.IsPlanar) (w : BraidWord n) :
    ¬ D.ReidemeisterEquiv w.closure :=
  fun h ↦ hD ((reidemeisterEquiv_isPlanar_iff h).mpr (isPlanar_braidWord_closure w))

private def nonplanarOneCrossing : OrientedPDCode 1 where
  halfEdge := 1
  edgePair := PerfectMatching.congr (PDCode.crossingSlotEquiv 1)
    (PerfectMatching.mk (prodCongrRight fun _ ↦ swap 0 2 * swap 1 3) (by decide) (by decide))
  crossinglessComponentCount := 0
  overPair _ := true
  orientation h := decide (((PDCode.crossingSlotEquiv 1).symm h).2 = 1 ∨
    ((PDCode.crossingSlotEquiv 1).symm h).2 = 2)
  orientation_edgePair h := by
    obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 1).surjective h
    rw [PerfectMatching.congr_val_apply]
    simp only [Equiv.symm_apply_apply, PerfectMatching.val_mk, prodCongrRight_apply]
    fin_cases i
    fin_cases s <;> decide
  orientation_oppositeCrossingSlot _ s := by
    simp only [Perm.coe_one, id_eq, Equiv.symm_apply_apply, PDCode.oppositeCrossingSlot_apply]
    fin_cases s <;> decide
  crossinglessComponents := 0
  card_crossinglessComponents := rfl

private theorem not_isPlanar_nonplanarOneCrossing : ¬ nonplanarOneCrossing.toPDCode.IsPlanar := by
  intro hD
  have hface : nonplanarOneCrossing.toPDCode.facePerm = (PDCode.crossingSlotEquiv 1).permCongr
      (prodCongrRight fun _ ↦ (finRotate 4)⁻¹) := by
    refine Equiv.ext fun h ↦ ?_
    obtain ⟨⟨i, slot⟩, rfl⟩ := (PDCode.crossingSlotEquiv 1).surjective h
    have hrot : nonplanarOneCrossing.toPDCode.crossingRotation
        (PDCode.crossingSlotEquiv 1 (i, slot)) = PDCode.crossingSlotEquiv 1 (i, slot + 1) := by
      have hhalf : nonplanarOneCrossing.halfEdge = 1 := rfl
      simpa [hhalf] using nonplanarOneCrossing.toPDCode.crossingRotation_crossing i slot
    rw [PDCode.facePerm_apply, hrot]
    clear hrot
    simp only [nonplanarOneCrossing, PerfectMatching.congr_val, PerfectMatching.val_mk,
      permCongr_apply, symm_apply_apply, prodCongrRight_apply, EmbeddingLike.apply_eq_iff_eq,
      Prod.mk.injEq, true_and]
    rw [eq_comm, Perm.inv_eq_iff_eq, finRotate_apply]
    revert slot
    decide
  have hcount : nonplanarOneCrossing.toPDCode.faceCount = 1 := by
    rw [PDCode.faceCount_def, hface, orbitCount_permCongr, orbitCount_prodCongrRight_const,
      orbitCount_inv, orbitCount_finRotate]
    simp
  rw [PDCode.isPlanar_iff_faceCount_eq_of_isConnected
    (PDCode.isConnected_toPermutationTriple_of_one_crossing _), hcount] at hD
  omega

/-- **Sharpness of planarity in Alexander's theorem**: there exists a `1`-crossing nonplanar
oriented PD-code not Reidemeister equivalent to the closure of any braid word. -/
theorem exists_nonplanar_oneCrossing_not_reidemeisterEquiv_braidWord_closure :
    ∃ D : OrientedPDCode 1, ¬ D.toPDCode.IsPlanar ∧
      ∀ (n : ℕ) (w : BraidWord n), ¬ D.ReidemeisterEquiv w.closure :=
  ⟨nonplanarOneCrossing, not_isPlanar_nonplanarOneCrossing,
    fun _ ↦ not_reidemeisterEquiv_braidWord_closure_of_not_isPlanar
      not_isPlanar_nonplanarOneCrossing⟩

end KnotTheory
