module

public import PaperLib.KnotTheory.JonesPolynomial.Basic
public import TauCeti.KnotTheory.Khovanov.EulerCharacteristic

import PaperLib.KnotTheory.JonesPolynomial.DegreeBounds
import TauCeti.Data.Fin.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.KnotTheory.BraidWord.Components
import TauCeti.KnotTheory.BraidWord.DoubleCrossing.ExternalArcs
import TauCeti.KnotTheory.BraidWord.FreeCancellation.Closure
import TauCeti.KnotTheory.PDCode.Reidemeister.One.Planar
import TauCeti.KnotTheory.PDCode.Reidemeister.Three.Planar
import TauCeti.KnotTheory.PDCode.VertexResolution

/-!
# Planarity, Level Contiguity, Face Enumeration, and Khovanov Homology of Closed Braids

This module proves universal spherical planarity for closures of braid words, classifies the
crossing-graph monodromy orbits, connectedness, ribbon Euler characteristic, and planar region
count of closed braids in terms of used generator levels and active strands, and constructs
canonical closed-braid specializations of normalized Khovanov cohomology and its Markov-invariant
graded Euler characteristic.

## Main declarations

- `TauCeti.OrientedPDCode.IsReidemeisterMove.isPlanar_iff`,
  `TauCeti.OrientedPDCode.ReidemeisterEquiv.isPlanar_iff`, `TauCeti.BraidWord.isPlanar_closure`,
  `TauCeti.OrientedPDCode.nonplanarOneCrossing`: Reidemeister invariance of planarity, universal
  planarity of braid closures, and a `1`-crossing nonplanar diagram.
- `TauCeti.BraidWord.usedLevels`, `TauCeti.BraidWord.activeStrands`,
  `TauCeti.BraidWord.UsesAllLevels`, `TauCeti.BraidWord.IsLevelContiguous`: used generator levels,
  active strand positions, all-level usage, and order-convex level contiguity of braid words.
- `TauCeti.BraidWord.mem_orbit_monodromyGroup_closure_iff`,
  `TauCeti.BraidWord.monodromyOrbitMaxLevel`, `TauCeti.BraidWord.closureMonodromyOrbitEquiv`,
  `TauCeti.BraidWord.card_monodromyOrbit_closure_add_card_usedLevels`,
  `TauCeti.BraidWord.eulerChar_closure`, `TauCeti.BraidWord.faceCount_closure`,
  `TauCeti.BraidWord.isConnected_closure_iff`: monodromy orbits, connectedness, Euler
  characteristic, and face count of closed braids.
- `TauCeti.BraidWord.khovanovComplex`, `TauCeti.BraidWord.khovanovHomology`,
  `TauCeti.BraidWord.khovanovEulerChar`,
  `TauCeti.BraidWord.khovanovEulerChar_eq_mul_eval₂_jonesPolynomial`,
  `TauCeti.BraidWord.khovanovEulerChar_eq_of_markovEquiv`: canonical closed-braid Khovanov complex,
  bigraded cohomology, cochain support bounds, Jones specialization, and Markov invariance.
-/

public section

open scoped Finset LaurentPolynomial

namespace TauCeti

open Equiv Equiv.Perm

/-! ### Reidemeister invariance of planarity -/

private theorem isPlanar_adjoinCircle {n : ℕ} (D : PDCode n) :
    D.adjoinCircle.IsPlanar ↔ D.IsPlanar := by
  have ht : D.adjoinCircle.toPermutationTriple = D.toPermutationTriple :=
    PermutationTriple.ext_of_two (by simp [PDCode.crossingRotation_def]) (by simp)
  rw [PDCode.isPlanar_def, PDCode.isPlanar_def, ht]

namespace OrientedPDCode

/-- Every elementary oriented Reidemeister move preserves spherical planarity of the underlying
`4`-valent crossing ribbon graph. -/
theorem IsReidemeisterMove.isPlanar_iff {x y : Σ n, OrientedPDCode n}
    (h : IsReidemeisterMove x y) : x.2.toPDCode.IsPlanar ↔ y.2.toPDCode.IsPlanar := by
  cases h with
  | relabel | rotateCrossing | reidemeisterOne => simp
  | adjoinKink | insertCircleClasp | adjoinTwoCircleClasp => simp
  | insertClasp _ _ _ _ _ _ hpq => simp [hpq]
  | reidemeisterThree D c h =>
    simpa using (PDCode.isPlanar_reidemeisterThree_iff D.toPDCode c h.arcs).symm

/-- Reidemeister-equivalent oriented planar-diagram codes are planar simultaneously. -/
theorem ReidemeisterEquiv.isPlanar_iff {n m : ℕ} {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (h : ReidemeisterEquiv D D') : D.toPDCode.IsPlanar ↔ D'.toPDCode.IsPlanar :=
  h.induction (fun hm ↦ hm.isPlanar_iff) (fun _ ↦ Iff.rfl) (fun _ ih ↦ ih.symm)
    (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

/-- The canonical nonplanar `1`-crossing oriented planar-diagram code obtained by pairing opposite
slots `0 ↔ 2` and `1 ↔ 3` at a single positive crossing. -/
def nonplanarOneCrossing : OrientedPDCode 1 where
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
    fin_cases i; fin_cases s <;> decide
  orientation_oppositeCrossingSlot _ s := by
    simp only [Perm.coe_one, id_eq, Equiv.symm_apply_apply, PDCode.oppositeCrossingSlot_apply]
    fin_cases s <;> decide
  crossinglessComponents := 0
  card_crossinglessComponents := rfl

/-- The `1`-crossing nonplanar witness has `1` crossing (`halfEdge = 1`). -/
@[simp] theorem halfEdge_nonplanarOneCrossing : nonplanarOneCrossing.halfEdge = 1 := (rfl)

/-- The `1`-crossing nonplanar witness has no crossingless components. -/
@[simp] theorem crossinglessComponentCount_nonplanarOneCrossing :
    nonplanarOneCrossing.crossinglessComponentCount = 0 := (rfl)

/-- The unique crossing of `nonplanarOneCrossing` has `overPair = true`. -/
@[simp] theorem overPair_nonplanarOneCrossing (i : Fin 1) :
    nonplanarOneCrossing.overPair i = true := (rfl)

/-- The `1`-crossing nonplanar witness has `0` crossingless components. -/
@[simp] theorem crossinglessComponents_nonplanarOneCrossing :
    nonplanarOneCrossing.crossinglessComponents = 0 := (rfl)

/-- Half-edge orientation of `nonplanarOneCrossing` at slot `s : Fin 4` of crossing `0`. -/
@[simp] theorem orientation_nonplanarOneCrossing (s : Fin 4) :
    nonplanarOneCrossing.orientation (PDCode.crossingSlotEquiv 1 (0, s)) =
      decide (s = 1 ∨ s = 2) := by
  change decide (((PDCode.crossingSlotEquiv 1).symm _).2 = 1 ∨
    ((PDCode.crossingSlotEquiv 1).symm _).2 = 2) = _
  rw [Equiv.symm_apply_apply]

/-- Edge pairing of `nonplanarOneCrossing` matches opposite slots `0 ↔ 2` and `1 ↔ 3`. -/
@[simp] theorem edgePair_nonplanarOneCrossing (s : Fin 4) :
    nonplanarOneCrossing.edgePair.val (PDCode.crossingSlotEquiv 1 (0, s)) =
      PDCode.crossingSlotEquiv 1 (0, (swap 0 2 * swap 1 3 : Perm (Fin 4)) s) := by
  change (PerfectMatching.congr (PDCode.crossingSlotEquiv 1) _).val _ = _
  rw [PerfectMatching.congr_val_apply, Equiv.symm_apply_apply, PerfectMatching.val_mk,
    Equiv.prodCongrRight_apply]

/-- The `1`-crossing opposite-slot oriented diagram `nonplanarOneCrossing` has `1` face and `1`
crossing-graph component, hence is not planar. -/
theorem not_isPlanar_nonplanarOneCrossing : ¬ nonplanarOneCrossing.toPDCode.IsPlanar := by
  intro hD
  have hface : nonplanarOneCrossing.toPDCode.facePerm = (PDCode.crossingSlotEquiv 1).permCongr
      (prodCongrRight fun _ ↦ (finRotate 4)⁻¹) := by
    refine Equiv.ext fun h ↦ ?_
    obtain ⟨⟨i, slot⟩, rfl⟩ := (PDCode.crossingSlotEquiv 1).surjective h
    have hrot : nonplanarOneCrossing.toPDCode.crossingRotation
        (PDCode.crossingSlotEquiv 1 (i, slot)) = PDCode.crossingSlotEquiv 1 (i, slot + 1) := by
      simpa using nonplanarOneCrossing.toPDCode.crossingRotation_crossing i slot
    rw [PDCode.facePerm_apply, hrot]; clear hrot
    simp only [nonplanarOneCrossing, PerfectMatching.congr_val, PerfectMatching.val_mk,
      permCongr_apply, symm_apply_apply, prodCongrRight_apply, EmbeddingLike.apply_eq_iff_eq,
      Prod.mk.injEq, true_and]
    rw [eq_comm, Perm.inv_eq_iff_eq, finRotate_apply]; revert slot; decide
  have hcount : nonplanarOneCrossing.toPDCode.faceCount = 1 := by
    rw [PDCode.faceCount_def, hface, orbitCount_permCongr, orbitCount_prodCongrRight_const,
      orbitCount_inv, orbitCount_finRotate]; simp
  rw [PDCode.isPlanar_iff_faceCount_eq_of_isConnected
    (PDCode.isConnected_toPermutationTriple_of_one_crossing _), hcount] at hD
  omega

end OrientedPDCode

/-! ### Universal planarity of braid closures -/

namespace BraidWord

open BraidGroup PDCode OrientedPDCode

private theorem slotSmoothing_overPair_incomingSlot {n : ℕ} (w : BraidWord n) (j : Fin w.length)
    {p : Fin n} (hp : p = strand w[j.val].1 ∨ p = strandSucc w[j.val].1) :
    PDCode.slotSmoothing
        (bif w.closure.overPair j then w.closure.overPair j else !w.closure.overPair j)
        (w.incomingSlot j p) = w.outgoingSlot j p := by
  have hb : (bif w.closure.overPair j then w.closure.overPair j else !w.closure.overPair j) =
      true := by cases w.closure.overPair j <;> rfl
  rw [hb]; rcases hp with rfl | rfl <;>
    simp only [incomingSlot_strand, outgoingSlot_strand, incomingSlot_strandSucc,
      outgoingSlot_strandSucc, PDCode.slotSmoothing_true] <;> decide

private theorem nextCrossing_cons_zero_of_nil {n : ℕ} (v : BraidWord n) (i : Fin (n - 1)) (ε : ℤˣ)
    {p : Fin n} (hp : p = strand i ∨ p = strandSucc i) (hv : v.crossingsAt p = []) :
    nextCrossing ((i, ε) :: v) p 0 = 0 := by
  rw [nextCrossing_def, crossingsAt_cons, ite_eq_left hp, hv]; simp

private theorem toPermutationTriple_resolveCrossing_cons_cons {n : ℕ} (v : BraidWord n)
    (i : Fin (n - 1)) (ε : ℤˣ) :
    ((closure ((i, -ε) :: (i, ε) :: v)).toPDCode.resolveCrossing 0
        ((closure ((i, -ε) :: (i, ε) :: v)).overPair 0)).toPermutationTriple =
      (closure ((i, ε) :: v)).toPDCode.toPermutationTriple := by
  let u : BraidWord n := (i, ε) :: v; let w : BraidWord n := (i, -ε) :: (i, ε) :: v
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
    have hw_mem := edgePair_closure_cons_cons_of_mem v i (-ε) ε hk; dsimp only at hw_mem
    by_cases hcond : (p = strand i ∨ p = strandSucc i) ∧
        v.nextCrossing p k = (v.crossingsAt p).head (List.ne_nil_of_mem hk)
    · have hu_arc : u.closure.edgePair.val (crossingSlotEquiv u.length (ks, u.outgoingSlot ks p)) =
          crossingSlotEquiv u.length (0, u.incomingSlot 0 p) := by
        rw [hout_k]; simpa [u, ks, crossing_closure, hcond] using hu_mem
      have hw_arc : w.closure.edgePair.val
          (w.closure.crossing ((0 : Fin w.length).succAbove ks) (u.outgoingSlot ks p)) =
            w.closure.crossing 0 (w.incomingSlot 0 p) := by
        change w.closure.edgePair.val (w.closure.crossing ks.succ (u.outgoingSlot ks p)) = _
        rw [hout_k]; simpa [w, ks, hcond] using hw_mem
      rw [hu_arc]
      exact (w.closure.toPDCode.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
        (0 : Fin w.length) (w.closure.overPair 0) hw_arc (h0_to_1 hcond.1)).symm
    · set nks : Fin u.length := (v.nextCrossing p k).succ
      have hin_nk : u.incomingSlot nks p = v.incomingSlot (v.nextCrossing p k) p :=
        incomingSlot_congr (w := v) (w' := u) (i := v.nextCrossing p k) (j := nks) rfl p
      have hu_arc : u.closure.edgePair.val (crossingSlotEquiv u.length (ks, u.outgoingSlot ks p)) =
          crossingSlotEquiv u.length (nks, u.incomingSlot nks p) := by
        rw [hout_k, hin_nk]; simpa [u, ks, nks, crossing_closure, hcond] using hu_mem
      have hw_arc : w.closure.edgePair.val
          (w.closure.crossing ((0 : Fin w.length).succAbove ks) (u.outgoingSlot ks p)) =
            w.closure.crossing ((0 : Fin w.length).succAbove nks) (u.incomingSlot nks p) := by
        change w.closure.edgePair.val (w.closure.crossing ks.succ (u.outgoingSlot ks p)) =
          w.closure.crossing nks.succ (u.incomingSlot nks p)
        rw [hout_k, hin_nk]; simpa [w, ks, nks, hcond] using hw_mem
      rw [hu_arc]
      exact (w.closure.toPDCode.resolveCrossing_edgePair_val_of_edgePair_val_eq
        (0 : Fin w.length) (w.closure.overPair 0) hw_arc).symm

/-- For every strand count `n` and every braid word `w` on `n` strands, the oriented closure
diagram `w.closure` is planar. -/
@[simp] theorem isPlanar_closure {n : ℕ} (w : BraidWord n) : w.closure.toPDCode.IsPlanar := by
  induction w with
  | nil => exact PDCode.isPlanar_of_zero _
  | cons x v ih =>
    rcases x with ⟨i, ε⟩
    have hstep : FreeCancelStep v ((i, -ε) :: (i, ε) :: v) := by
      simpa only [List.nil_append, List.cons_append, neg_neg] using
        FreeCancelStep.insert ([] : BraidWord n) v i (-ε)
    have hw := (reidemeisterEquiv_closure_of_freeCancelStep hstep).isPlanar_iff.mp ih
    have hres := PDCode.IsPlanar.resolveCrossing
      (D := (closure ((i, -ε) :: (i, ε) :: v)).toPDCode) (0 : Fin (((i, ε) :: v).length + 1))
      ((closure ((i, -ε) :: (i, ε) :: v)).overPair 0) hw
    rw [PDCode.isPlanar_def, toPermutationTriple_resolveCrossing_cons_cons] at hres
    exact (PDCode.isPlanar_def _).mpr hres

/-- No nonplanar oriented planar-diagram code is Reidemeister equivalent to the closure of any
braid word. -/
theorem not_reidemeisterEquiv_closure_of_not_isPlanar {m n : ℕ} {D : OrientedPDCode m}
    (hD : ¬ D.toPDCode.IsPlanar) (w : BraidWord n) :
    ¬ OrientedPDCode.ReidemeisterEquiv D w.closure :=
  fun h ↦ hD (h.isPlanar_iff.mpr w.isPlanar_closure)

/-- There exists a `1`-crossing oriented planar-diagram code that is nonplanar and therefore
Reidemeister inequivalent to the closure of every braid word on any number of strands. -/
theorem exists_not_isPlanar_and_forall_not_reidemeisterEquiv_closure :
    ∃ D : OrientedPDCode 1, ¬ D.toPDCode.IsPlanar ∧
      ∀ (n : ℕ) (w : BraidWord n), ¬ OrientedPDCode.ReidemeisterEquiv D w.closure :=
  ⟨OrientedPDCode.nonplanarOneCrossing, OrientedPDCode.not_isPlanar_nonplanarOneCrossing,
    fun _ ↦ not_reidemeisterEquiv_closure_of_not_isPlanar
      OrientedPDCode.not_isPlanar_nonplanarOneCrossing⟩

/-! ### Used generator levels, active strands, all-level usage, and level contiguity -/

section LevelsAndStrands

/-- The finite set of generator levels `i : Fin (n - 1)` occurring in a braid word `w`. -/
def usedLevels {n : ℕ} (w : BraidWord n) : Finset (Fin (n - 1)) := (w.map Prod.fst).toFinset

/-- Defining equation for `TauCeti.BraidWord.usedLevels`. -/
theorem usedLevels_def {n : ℕ} (w : BraidWord n) :
    w.usedLevels = (w.map Prod.fst).toFinset := (rfl)

/-- A generator level belongs to `w.usedLevels` iff some letter of `w` has level `i`. -/
@[simp, grind =] theorem mem_usedLevels {n : ℕ} {w : BraidWord n} {i : Fin (n - 1)} :
    i ∈ w.usedLevels ↔ ∃ x ∈ w, x.1 = i := by simp [usedLevels_def]

/-- A level belongs to `w.usedLevels` if and only if `(i, ε) ∈ w` for some sign `ε : ℤˣ`. -/
theorem mem_usedLevels_iff_exists_sign {n : ℕ} {w : BraidWord n} {i : Fin (n - 1)} :
    i ∈ w.usedLevels ↔ ∃ ε : ℤˣ, (i, ε) ∈ w :=
  mem_usedLevels.trans ⟨fun ⟨⟨_, ε⟩, hx, rfl⟩ ↦ ⟨ε, hx⟩, fun ⟨ε, hε⟩ ↦ ⟨(i, ε), hε, rfl⟩⟩

/-- The empty braid word uses no generator levels. -/
@[simp, grind =] theorem usedLevels_nil {n : ℕ} : usedLevels ([] : BraidWord n) = ∅ := by
  simp [usedLevels_def]

/-- Prepending a letter `x` inserts its generator level `x.1` into `w.usedLevels`. -/
@[simp, grind =] theorem usedLevels_cons {n : ℕ} (x : Fin (n - 1) × ℤˣ) (w : BraidWord n) :
    usedLevels (x :: w) = insert x.1 w.usedLevels := by simp [usedLevels_def]

/-- Concatenation takes the union of used generator levels. -/
@[simp, grind =] theorem usedLevels_append {n : ℕ} (u v : BraidWord n) :
    usedLevels (u ++ v) = u.usedLevels ∪ v.usedLevels := by simp [usedLevels_def]

/-- A braid word uses no generator levels if and only if it is empty. -/
@[simp, grind =] theorem usedLevels_eq_empty_iff {n : ℕ} {w : BraidWord n} :
    w.usedLevels = ∅ ↔ w = [] := by simp [usedLevels_def]

/-- Mirror reflection preserves the set of used generator levels. -/
@[simp, grind =] theorem usedLevels_mirror {n : ℕ} (w : BraidWord n) :
    w.mirror.usedLevels = w.usedLevels := by ext; simp [mirror_def]

/-- Letter-order reversal preserves the set of used generator levels. -/
@[simp, grind =] theorem usedLevels_reverse {n : ℕ} (w : BraidWord n) :
    usedLevels w.reverse = w.usedLevels := by ext; simp

/-- Cyclic rotation preserves the set of used generator levels. -/
@[simp, grind =] theorem usedLevels_rotate {n : ℕ} (w : BraidWord n) (k : ℕ) :
    usedLevels (w.rotate k) = w.usedLevels := by ext; simp

/-- Strand inclusion maps `w.usedLevels` by `Fin.castSucc`. -/
@[simp, grind =] theorem usedLevels_strandIncl {n : ℕ} (w : BraidWord (n + 1)) :
    w.strandIncl.usedLevels = w.usedLevels.image Fin.castSucc := by
  ext i; simp only [mem_usedLevels_iff_exists_sign, strandIncl_def, List.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, b⟩, hab, hEq⟩; cases hEq; exact ⟨a, ⟨b, hab⟩, rfl⟩
  · rintro ⟨a, ⟨b, hab⟩, rfl⟩; exact ⟨b, (a, b), hab, rfl⟩

/-- Markov stabilization adjoins the top generator level `Fin.last n` to the cast levels of `w`. -/
@[simp, grind =] theorem usedLevels_stabilize {n : ℕ} (w : BraidWord (n + 1)) (ε : ℤˣ) :
    (w.stabilize ε).usedLevels = insert (Fin.last n) (w.usedLevels.image Fin.castSucc) := by
  rw [stabilize_def, usedLevels_append, usedLevels_strandIncl, usedLevels_cons, usedLevels_nil]
  ext; simp

/-- The finite set of active strand positions `p : Fin n` meeting at least one crossing of `w`. -/
def activeStrands {n : ℕ} (w : BraidWord n) : Finset (Fin n) :=
  Finset.univ.filter fun p ↦ w.crossingsAt p ≠ []

/-- Defining equation for `TauCeti.BraidWord.activeStrands`. -/
theorem activeStrands_def {n : ℕ} (w : BraidWord n) :
    w.activeStrands = Finset.univ.filter fun p ↦ w.crossingsAt p ≠ [] := (rfl)

/-- A strand position belongs to `w.activeStrands` iff `w.crossingsAt p` is nonempty. -/
@[simp, grind =] theorem mem_activeStrands {n : ℕ} {w : BraidWord n} {p : Fin n} :
    p ∈ w.activeStrands ↔ w.crossingsAt p ≠ [] := by simp [activeStrands_def]

/-- A strand position is active iff it is the lower or upper strand of some letter of `w`. -/
theorem mem_activeStrands_iff_exists {n : ℕ} {w : BraidWord n} {p : Fin n} :
    p ∈ w.activeStrands ↔ ∃ x ∈ w, p = strand x.1 ∨ p = strandSucc x.1 := by
  rw [mem_activeStrands, ne_eq, crossingsAt_eq_nil_iff, not_forall]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨w[j.val], List.getElem_mem j.isLt,
      (not_and_or.mp hj).imp not_not.mp not_not.mp⟩, fun ⟨x, hx, hpx⟩ ↦ ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  exact ⟨⟨k, hk⟩, fun ⟨h1, h2⟩ ↦ hpx.elim h1 h2⟩

/-- The empty braid word has no active strands. -/
@[simp, grind =] theorem activeStrands_nil {n : ℕ} : activeStrands ([] : BraidWord n) = ∅ := by
  ext; simp

/-- Prepending a letter `x` activates its two incident strands `strand x.1` and `strandSucc x.1`. -/
@[simp, grind =] theorem activeStrands_cons {n : ℕ} (x : Fin (n - 1) × ℤˣ) (w : BraidWord n) :
    activeStrands (x :: w) = insert (strand x.1) (insert (strandSucc x.1) w.activeStrands) := by
  ext; simp only [mem_activeStrands, ne_eq, crossingsAt_cons_eq_nil_iff, Finset.mem_insert]; tauto

/-- Concatenation takes the union of active strand sets. -/
@[simp, grind =] theorem activeStrands_append {n : ℕ} (u v : BraidWord n) :
    activeStrands (u ++ v) = u.activeStrands ∪ v.activeStrands := by
  ext; simp only [mem_activeStrands, ne_eq, crossingsAt_append_eq_nil_iff, Finset.mem_union]; tauto

/-- A braid word has no active strands if and only if it is empty. -/
@[simp, grind =] theorem activeStrands_eq_empty_iff {n : ℕ} {w : BraidWord n} :
    w.activeStrands = ∅ ↔ w = [] := by
  rw [Finset.eq_empty_iff_forall_notMem]; simp only [mem_activeStrands_iff_exists]
  refine ⟨fun h ↦ ?_, by rintro rfl p ⟨_, hx, _⟩; cases hx⟩
  by_contra hw; obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil w hw
  exact h (strand x.1) ⟨x, hx, Or.inl rfl⟩

/-- Mirror reflection preserves the set of active strands. -/
@[simp, grind =] theorem activeStrands_mirror {n : ℕ} (w : BraidWord n) :
    w.mirror.activeStrands = w.activeStrands := by
  ext p; simp only [mem_activeStrands_iff_exists, mirror_def, List.mem_map]
  exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hp⟩ ↦ ⟨y, hy, hp⟩,
    fun ⟨y, hy, hp⟩ ↦ ⟨(y.1, -y.2), ⟨y, hy, rfl⟩, hp⟩⟩

/-- Letter-order reversal preserves the set of active strands. -/
@[simp, grind =] theorem activeStrands_reverse {n : ℕ} (w : BraidWord n) :
    activeStrands w.reverse = w.activeStrands := by
  ext; simp only [mem_activeStrands_iff_exists, List.mem_reverse]

/-- Cyclic rotation preserves the set of active strands. -/
@[simp, grind =] theorem activeStrands_rotate {n : ℕ} (w : BraidWord n) (k : ℕ) :
    activeStrands (w.rotate k) = w.activeStrands := by
  ext; simp only [mem_activeStrands_iff_exists, List.mem_rotate]

/-- A braid word uses all levels when every generator index in `Fin (n - 1)` occurs in `w`. -/
def UsesAllLevels {n : ℕ} (w : BraidWord n) : Prop := w.usedLevels = Finset.univ

/-- Defining equation for `TauCeti.BraidWord.UsesAllLevels`. -/
theorem usesAllLevels_def {n : ℕ} (w : BraidWord n) :
    w.UsesAllLevels = (w.usedLevels = Finset.univ) := (rfl)

/-- A braid word uses all levels iff every `i : Fin (n - 1)` occurs as the level of some letter
in `w`. -/
@[grind =] theorem usesAllLevels_iff {n : ℕ} {w : BraidWord n} :
    w.UsesAllLevels ↔ ∀ i : Fin (n - 1), ∃ x ∈ w, x.1 = i := by
  rw [usesAllLevels_def, Finset.eq_univ_iff_forall]; simp only [mem_usedLevels]

/-- A braid word uses all levels iff every `i : Fin (n - 1)` belongs to `w.usedLevels`. -/
theorem usesAllLevels_iff_forall_mem_usedLevels {n : ℕ} {w : BraidWord n} :
    w.UsesAllLevels ↔ ∀ i : Fin (n - 1), i ∈ w.usedLevels := by
  rw [usesAllLevels_def, Finset.eq_univ_iff_forall]

/-- Mirror reflection preserves and reflects all-level usage. -/
@[simp, grind =] theorem usesAllLevels_mirror {n : ℕ} (w : BraidWord n) :
    w.mirror.UsesAllLevels ↔ w.UsesAllLevels := by simp only [usesAllLevels_def, usedLevels_mirror]

/-- Letter-order reversal preserves and reflects all-level usage. -/
@[simp, grind =] theorem usesAllLevels_reverse {n : ℕ} (w : BraidWord n) :
    UsesAllLevels w.reverse ↔ w.UsesAllLevels := by
  simp only [usesAllLevels_def, usedLevels_reverse]

/-- Cyclic rotation preserves and reflects all-level usage. -/
@[simp, grind =] theorem usesAllLevels_rotate {n : ℕ} (w : BraidWord n) (k : ℕ) :
    UsesAllLevels (w.rotate k) ↔ w.UsesAllLevels := by
  simp only [usesAllLevels_def, usedLevels_rotate]

/-- Markov stabilization preserves and reflects all-level usage. -/
@[simp, grind =] theorem usesAllLevels_stabilize {n : ℕ} (w : BraidWord (n + 1)) (ε : ℤˣ) :
    (w.stabilize ε).UsesAllLevels ↔ w.UsesAllLevels := by
  simp only [usesAllLevels_iff_forall_mem_usedLevels, usedLevels_stabilize, Finset.mem_insert,
    Finset.mem_image]
  refine ⟨fun h i ↦ ?_, fun h ↦ Fin.lastCases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, h j, rfl⟩)⟩
  rcases h i.castSucc with hlast | ⟨j, hj, hij⟩
  · exact absurd hlast (Fin.castSucc_ne_last i)
  · rwa [Fin.castSucc_inj.mp hij] at hj

/-- A word obtained by adjoining an uncrossed top strand never uses the top generator level. -/
@[simp] theorem not_usesAllLevels_strandIncl {n : ℕ} (w : BraidWord (n + 1)) :
    ¬ w.strandIncl.UsesAllLevels := by
  rw [usesAllLevels_iff_forall_mem_usedLevels]; intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (usedLevels_strandIncl w ▸ h (Fin.last n))
  exact Fin.castSucc_ne_last i hi

/-- Positive witness: `[(0, 1), (1, 1)]` on `3` strands uses both generator levels `0` and `1`. -/
theorem usesAllLevels_pair_three : UsesAllLevels ([(0, 1), (1, 1)] : BraidWord 3) := by
  rw [usesAllLevels_iff]; intro i; fin_cases i <;> simp

/-- Negative witness: `[(0, 1)]` on `3` strands omits generator level `1`. -/
theorem not_usesAllLevels_single_three : ¬ UsesAllLevels ([(0, 1)] : BraidWord 3) := by
  rw [usesAllLevels_iff]; push Not; exact ⟨1, by simp⟩

/-- A braid word is level-contiguous when `w.usedLevels` is order-convex in `Fin (n - 1)`. -/
def IsLevelContiguous {n : ℕ} (w : BraidWord n) : Prop :=
  ∀ ⦃i j k : Fin (n - 1)⦄, i ≤ j → j ≤ k → i ∈ w.usedLevels → k ∈ w.usedLevels → j ∈ w.usedLevels

/-- Defining equation for `TauCeti.BraidWord.IsLevelContiguous`. -/
theorem isLevelContiguous_def {n : ℕ} (w : BraidWord n) :
    w.IsLevelContiguous = ∀ ⦃i j k : Fin (n - 1)⦄,
      i ≤ j → j ≤ k → i ∈ w.usedLevels → k ∈ w.usedLevels → j ∈ w.usedLevels := (rfl)

/-- Order-convexity characterization of `TauCeti.BraidWord.IsLevelContiguous`. -/
@[grind =] theorem isLevelContiguous_iff {n : ℕ} {w : BraidWord n} :
    w.IsLevelContiguous ↔ ∀ ⦃i j k : Fin (n - 1)⦄,
      i ≤ j → j ≤ k → i ∈ w.usedLevels → k ∈ w.usedLevels → j ∈ w.usedLevels := Iff.rfl

/-- Level-contiguity is equivalent to `Set.OrdConnected (w.usedLevels : Set (Fin (n - 1)))`. -/
theorem isLevelContiguous_iff_ordConnected {n : ℕ} {w : BraidWord n} :
    w.IsLevelContiguous ↔ Set.OrdConnected (w.usedLevels : Set (Fin (n - 1))) := by
  rw [isLevelContiguous_iff, Set.ordConnected_iff]
  exact ⟨fun h _ hi _ hk _ _ hj ↦ h hj.1 hj.2 hi hk,
    fun h i j k hij hjk hi hk ↦ h i hi k hk (le_trans hij hjk) ⟨hij, hjk⟩⟩

/-- Any braid word that uses all generator levels is level-contiguous. -/
theorem UsesAllLevels.isLevelContiguous {n : ℕ} {w : BraidWord n} (hw : w.UsesAllLevels) :
    w.IsLevelContiguous := fun _ j _ _ _ _ _ ↦ usesAllLevels_iff_forall_mem_usedLevels.mp hw j

/-- The empty braid word is vacuously level-contiguous. -/
@[simp] theorem isLevelContiguous_nil {n : ℕ} : IsLevelContiguous ([] : BraidWord n) :=
  fun _ _ _ _ _ hi ↦ by simp at hi

/-- Mirror reflection preserves and reflects level-contiguity. -/
@[simp, grind =] theorem isLevelContiguous_mirror {n : ℕ} (w : BraidWord n) :
    w.mirror.IsLevelContiguous ↔ w.IsLevelContiguous := by
  simp only [isLevelContiguous_iff, usedLevels_mirror]

/-- Letter-order reversal preserves and reflects level-contiguity. -/
@[simp, grind =] theorem isLevelContiguous_reverse {n : ℕ} (w : BraidWord n) :
    IsLevelContiguous w.reverse ↔ w.IsLevelContiguous := by
  simp only [isLevelContiguous_iff, usedLevels_reverse]

/-- Cyclic rotation preserves and reflects level-contiguity. -/
@[simp, grind =] theorem isLevelContiguous_rotate {n : ℕ} (w : BraidWord n) (k : ℕ) :
    IsLevelContiguous (w.rotate k) ↔ w.IsLevelContiguous := by
  simp only [isLevelContiguous_iff, usedLevels_rotate]

/-- Positive witness on `4` strands: `[(0, 1), (1, 1)]` uses the contiguous interval `{0, 1}`. -/
theorem isLevelContiguous_adjacent_four : IsLevelContiguous ([(0, 1), (1, 1)] : BraidWord 4) := by
  rw [isLevelContiguous_iff]; intro i j k hij hjk hi hk
  simp only [usedLevels_cons, usedLevels_nil, Finset.mem_insert, Finset.notMem_empty] at hi hk ⊢
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- Negative witness on `4` strands: `[(0, 1), (2, 1)]` skips the intermediate level `1`. -/
theorem not_isLevelContiguous_gap_four :
    ¬ IsLevelContiguous ([(0, 1), (2, 1)] : BraidWord 4) := by
  rw [isLevelContiguous_iff]; intro h
  have h1 := h (i := (0 : Fin 3)) (j := 1) (k := 2) (by decide) (by decide)
    (mem_usedLevels.mpr ⟨(0, 1), by simp, rfl⟩) (mem_usedLevels.mpr ⟨(2, 1), by simp, rfl⟩)
  obtain ⟨x, hx, hx1⟩ := mem_usedLevels.mp h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> revert hx1 <;> decide

end LevelsAndStrands

/-! ### Monodromy orbits, connectedness, Euler characteristic, and planar face count -/

section MonodromyAndFaces

private theorem strand_injective {n : ℕ} : Function.Injective (strand (n := n)) :=
  fun _ _ hij ↦ Fin.ext (by simpa only [val_strand] using congrArg Fin.val hij)

/-- Active strands equal the union of the lower and upper strand images of `w.usedLevels`. -/
theorem activeStrands_eq_image_strand_union_image_strandSucc {n : ℕ} (w : BraidWord n) :
    w.activeStrands = w.usedLevels.image strand ∪ w.usedLevels.image strandSucc := by
  ext p
  simp only [mem_activeStrands_iff_exists, Finset.mem_union, Finset.mem_image, mem_usedLevels]
  exact ⟨by rintro ⟨x, hx, rfl | rfl⟩; exacts [Or.inl ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩,
      Or.inr ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩],
    by rintro (⟨_, ⟨x, hx, rfl⟩, rfl⟩ | ⟨_, ⟨x, hx, rfl⟩, rfl⟩);
       exacts [⟨x, hx, Or.inl rfl⟩, ⟨x, hx, Or.inr rfl⟩]⟩

/-- Every braid word has at least as many active strands as used generator levels. -/
theorem card_usedLevels_le_card_activeStrands {n : ℕ} (w : BraidWord n) :
    #w.usedLevels ≤ #w.activeStrands := by
  rw [activeStrands_eq_image_strand_union_image_strandSucc,
    ← Finset.card_image_of_injective _ strand_injective]
  exact Finset.card_le_card Finset.subset_union_left

private theorem quotient_mk_crossingSlotEquiv_eq_zero {n : ℕ} (w : BraidWord n)
    (j : Fin w.length) (s : Fin 4) :
    (Quotient.mk _ (crossingSlotEquiv w.length (j, s)) :
        w.closure.toPDCode.toPermutationTriple.MonodromyOrbit) =
      Quotient.mk _ (crossingSlotEquiv w.length (j, 0)) := by
  refine apply_eq_apply_zero_of_add_one (f := fun t : Fin 4 ↦
    (Quotient.mk _ (crossingSlotEquiv w.length (j, t)) :
      w.closure.toPDCode.toPermutationTriple.MonodromyOrbit)) (fun t ↦ ?_) s
  have hrot := w.closure.toPDCode.toPermutationTriple.mk_σ0_apply (w.closure.crossing j t)
  rwa [PDCode.toPermutationTriple_σ0, PDCode.crossing_apply, PDCode.crossingRotation_crossing,
    crossing_closure, halfEdge_closure, Perm.one_apply] at hrot

private theorem quotient_mk_eq_of_mem_crossingsAt {n : ℕ} (w : BraidWord n) {p : Fin n}
    {a b : Fin w.length} (ha : a ∈ w.crossingsAt p) (hb : b ∈ w.crossingsAt p) :
    (Quotient.mk _ (crossingSlotEquiv w.length (a, 0)) :
        w.closure.toPDCode.toPermutationTriple.MonodromyOrbit) =
      Quotient.mk _ (crossingSlotEquiv w.length (b, 0)) := by
  have hstep {c : Fin w.length} (hc : c ∈ w.crossingsAt p) :
      (Quotient.mk _ (crossingSlotEquiv w.length (w.nextCrossing p c, 0)) :
          w.closure.toPDCode.toPermutationTriple.MonodromyOrbit) =
        Quotient.mk _ (crossingSlotEquiv w.length (c, 0)) := by
    have he := w.closure.toPDCode.toPermutationTriple.mk_σ1_apply
      (w.closure.crossing c (w.outgoingSlot c p))
    rwa [PDCode.toPermutationTriple_σ1, w.edgePair_closure_outgoingSlot hc, crossing_closure,
      crossing_closure, quotient_mk_crossingSlotEquiv_eq_zero w (w.nextCrossing p c),
      quotient_mk_crossingSlotEquiv_eq_zero w c] at he
  have hpow {c : Fin w.length} (hc : c ∈ w.crossingsAt p) (m : ℕ) :
      (Quotient.mk _ (crossingSlotEquiv w.length ((w.nextCrossing p ^ m) c, 0)) :
          w.closure.toPDCode.toPermutationTriple.MonodromyOrbit) =
        Quotient.mk _ (crossingSlotEquiv w.length (c, 0)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Perm.mul_apply, hstep (w.pow_nextCrossing_mem_crossingsAt hc m), ih]
  have hhead {c : Fin w.length} (hc : c ∈ w.crossingsAt p) :
      (Quotient.mk _ (crossingSlotEquiv w.length (c, 0)) :
          w.closure.toPDCode.toPermutationTriple.MonodromyOrbit) =
        Quotient.mk _ (crossingSlotEquiv w.length
          ((w.crossingsAt p).head (List.ne_nil_of_mem hc), 0)) := by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    have hpos : 0 < (w.crossingsAt p).length := by omega
    have hnd := (w.sortedLT_crossingsAt p).nodup
    have hp := hpow (List.getElem_mem hpos) k
    simp only [nextCrossing_def, List.formPerm_pow_apply_getElem _ hnd, zero_add,
      Nat.mod_eq_of_lt hk, List.head_eq_getElem] at hp ⊢
    exact hp
  exact (hhead ha).trans (hhead hb).symm

private theorem quotient_mk_eq_of_interval_subset_usedLevels {n : ℕ} (w : BraidWord n) :
    ∀ (d : ℕ) {a b : Fin w.length},
      (w[a.val].1 : ℕ) ≤ (w[b.val].1 : ℕ) → (w[b.val].1 : ℕ) - (w[a.val].1 : ℕ) = d →
      (∀ r : Fin (n - 1), w[a.val].1 ≤ r → r ≤ w[b.val].1 → r ∈ w.usedLevels) →
      (Quotient.mk _ (crossingSlotEquiv w.length (a, 0)) :
          w.closure.toPDCode.toPermutationTriple.MonodromyOrbit) =
        Quotient.mk _ (crossingSlotEquiv w.length (b, 0))
  | 0, a, b, hle, hsub, _ =>
    have heq : w[a.val].1 = w[b.val].1 := Fin.ext (by omega)
    quotient_mk_eq_of_mem_crossingsAt w (w.mem_crossingsAt_strand a) (by simp [← heq])
  | d + 1, a, b, hle, hsub, hint => by
    let r : Fin (n - 1) := ⟨(w[a.val].1 : ℕ) + 1, by have := w[b.val].1.isLt; omega⟩
    obtain ⟨x, hx, hxr⟩ := mem_usedLevels.mp
      (hint r (Fin.le_def.mpr (by simp [r])) (Fin.le_def.mpr (by simp [r]; omega)))
    obtain ⟨cIdx, hcIdx, rfl⟩ := List.getElem_of_mem hx
    let c : Fin w.length := ⟨cIdx, hcIdx⟩
    have hstr : strand w[c.val].1 = strandSucc w[a.val].1 :=
      strand_eq_strandSucc_of_succ (by simp [c, hxr, r])
    exact (quotient_mk_eq_of_mem_crossingsAt w (w.mem_crossingsAt_strandSucc a)
      (hstr ▸ w.mem_crossingsAt_strand c)).trans
      (quotient_mk_eq_of_interval_subset_usedLevels w d (a := c) (b := b)
        (by simp [c, hxr, r]; omega) (by simp [c, hxr, r]; omega)
        (fun m hcm hmb ↦ hint m (le_trans (Fin.le_def.mpr (by simp [c, hxr, r])) hcm) hmb))

/-- Half-edges `(j, s)` and `(j', s')` of `w.closure` lie in the same monodromy orbit iff every
level between `min w[j.1].1 w[j'.1].1` and `max w[j.1].1 w[j'.1].1` belongs to `w.usedLevels`. -/
theorem mem_orbit_monodromyGroup_closure_iff {n : ℕ} (w : BraidWord n)
    (j j' : Fin w.length) (s s' : Fin 4) :
    crossingSlotEquiv w.length (j', s') ∈
        MulAction.orbit w.closure.toPDCode.toPermutationTriple.monodromyGroup
          (crossingSlotEquiv w.length (j, s)) ↔
      ∀ r : Fin (n - 1),
        min w[j.val].1 w[j'.val].1 ≤ r → r ≤ max w[j.val].1 w[j'.val].1 → r ∈ w.usedLevels := by
  constructor
  · rintro ⟨g, hg⟩ r hmin hmax
    by_contra hr
    have hne (k : Fin w.length) : (w[k.val].1 : ℕ) ≠ r :=
      fun hk ↦ hr (mem_usedLevels.mpr ⟨w[k.val], List.getElem_mem k.isLt, Fin.ext hk⟩)
    let side : Fin (4 * w.length) → Bool := fun h ↦
      decide ((w[((crossingSlotEquiv w.length).symm h).1.val].1 : ℕ) < r)
    have hsame {p : Fin n} {a b : Fin w.length} (ha : a ∈ w.crossingsAt p)
        (hb : b ∈ w.crossingsAt p) :
        decide ((w[a.val].1 : ℕ) < r) = decide ((w[b.val].1 : ℕ) < r) := by
      have := hne a; have := hne b
      simp only [mem_crossingsAt, Fin.ext_iff, val_strand, val_strandSucc] at ha hb
      simp only [decide_eq_decide]; omega
    have hrot (x : Fin (4 * w.length)) : side (w.closure.crossingRotation x) = side x := by
      obtain ⟨⟨k, t⟩, rfl⟩ := (crossingSlotEquiv w.length).surjective x
      rw [← crossing_closure, PDCode.crossing_apply, PDCode.crossingRotation_crossing]
      simp [side]
    have hedge (x : Fin (4 * w.length)) : side (w.closure.edgePair.val x) = side x := by
      obtain ⟨⟨k, t⟩, rfl⟩ := (crossingSlotEquiv w.length).surjective x
      rw [← crossing_closure]
      have hin {p : Fin n} (hk : k ∈ w.crossingsAt p) :
          side (w.closure.edgePair.val (w.closure.crossing k (w.incomingSlot k p))) =
            side (w.closure.crossing k (w.incomingSlot k p)) := by
        rw [w.edgePair_closure_incomingSlot hk]; simpa [side] using
          hsame (w.nextCrossing_symm_mem_crossingsAt_iff.mpr hk) hk
      have hout {p : Fin n} (hk : k ∈ w.crossingsAt p) :
          side (w.closure.edgePair.val (w.closure.crossing k (w.outgoingSlot k p))) =
            side (w.closure.crossing k (w.outgoingSlot k p)) := by
        rw [w.edgePair_closure_outgoingSlot hk]; simpa [side] using
          hsame (w.nextCrossing_mem_crossingsAt_iff.mpr hk) hk
      obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by fin_cases t <;> simp
      · simpa only [incomingSlot_strandSucc] using hin (w.mem_crossingsAt_strandSucc k)
      · simpa only [outgoingSlot_strandSucc] using hout (w.mem_crossingsAt_strandSucc k)
      · simpa only [outgoingSlot_strand] using hout (w.mem_crossingsAt_strand k)
      · simpa only [incomingSlot_strand] using hin (w.mem_crossingsAt_strand k)
    have hinv := w.closure.toPDCode.toPermutationTriple.apply_eq_of_mem_monodromyGroup (f := side)
      (fun x ↦ by simpa only [PDCode.toPermutationTriple_σ0] using hrot x)
      (fun x ↦ by simpa only [PDCode.toPermutationTriple_σ1] using hedge x)
      g.property (crossingSlotEquiv w.length (j, s))
    have hg' : g.val (crossingSlotEquiv w.length (j, s)) = crossingSlotEquiv w.length (j', s') := hg
    rw [hg'] at hinv; simp only [side, Equiv.symm_apply_apply, decide_eq_decide] at hinv
    have := hne j; have := hne j'
    rcases le_total w[j.val].1 w[j'.val].1 with hle | hle
    · rw [min_eq_left hle] at hmin; rw [max_eq_right hle] at hmax
      rw [Fin.le_def] at hmin hmax; omega
    · rw [min_eq_right hle] at hmin; rw [max_eq_left hle] at hmax
      rw [Fin.le_def] at hmin hmax; omega
  · intro hint
    suffices hq :
        (Quotient.mk _ (crossingSlotEquiv w.length (j', s')) :
          w.closure.toPDCode.toPermutationTriple.MonodromyOrbit) =
        Quotient.mk _ (crossingSlotEquiv w.length (j, s)) from Quotient.exact hq
    rw [quotient_mk_crossingSlotEquiv_eq_zero w j' s',
      quotient_mk_crossingSlotEquiv_eq_zero w j s]
    rcases le_total w[j.val].1 w[j'.val].1 with hle | hle
    · exact (quotient_mk_eq_of_interval_subset_usedLevels w _ (Fin.le_def.mp hle) rfl
        (fun r h₁ h₂ ↦ hint r (by rwa [min_eq_left hle]) (by rwa [max_eq_right hle]))).symm
    · exact quotient_mk_eq_of_interval_subset_usedLevels w _ (Fin.le_def.mp hle) rfl
        (fun r h₁ h₂ ↦ hint r (by rwa [min_eq_right hle]) (by rwa [max_eq_left hle]))

private noncomputable def orbitLevelFinset {n : ℕ} (w : BraidWord n)
    (O : w.closure.toPDCode.toPermutationTriple.MonodromyOrbit) : Finset (Fin (n - 1)) := by
  classical
  exact (Finset.univ.filter fun j : Fin w.length ↦
    (Quotient.mk _ (crossingSlotEquiv w.length (j, 0)) :
      w.closure.toPDCode.toPermutationTriple.MonodromyOrbit) = O).image fun j ↦ w[j.val].1

private theorem mem_orbitLevelFinset_iff {n : ℕ} (w : BraidWord n)
    (O : w.closure.toPDCode.toPermutationTriple.MonodromyOrbit) {k : Fin (n - 1)} :
    k ∈ orbitLevelFinset w O ↔ ∃ j : Fin w.length,
      (Quotient.mk _ (crossingSlotEquiv w.length (j, 0)) :
        w.closure.toPDCode.toPermutationTriple.MonodromyOrbit) = O ∧ w[j.val].1 = k := by
  classical simp [orbitLevelFinset]

private theorem orbitLevelFinset_nonempty {n : ℕ} (w : BraidWord n)
    (O : w.closure.toPDCode.toPermutationTriple.MonodromyOrbit) :
    (orbitLevelFinset w O).Nonempty := by
  obtain ⟨h, rfl⟩ := Quotient.exists_rep O
  obtain ⟨⟨j, s⟩, rfl⟩ := (crossingSlotEquiv w.length).surjective h
  exact ⟨w[j.val].1, (mem_orbitLevelFinset_iff w _).mpr
    ⟨j, (quotient_mk_crossingSlotEquiv_eq_zero w j s).symm, rfl⟩⟩

/-- The maximum generator level `max {w[j].1 | (j, s) ∈ O}` attained by crossings in a monodromy
orbit `O` of the crossing graph of `w.closure`. -/
noncomputable def monodromyOrbitMaxLevel {n : ℕ} (w : BraidWord n)
    (O : w.closure.toPDCode.toPermutationTriple.MonodromyOrbit) : Fin (n - 1) :=
  (orbitLevelFinset w O).max' (orbitLevelFinset_nonempty w O)

/-- Every monodromy orbit realizes its maximum level at some crossing in that orbit. -/
theorem exists_crossing_monodromyOrbitMaxLevel {n : ℕ} (w : BraidWord n)
    (O : w.closure.toPDCode.toPermutationTriple.MonodromyOrbit) :
    ∃ j : Fin w.length,
      (Quotient.mk _ (crossingSlotEquiv w.length (j, 0)) :
        w.closure.toPDCode.toPermutationTriple.MonodromyOrbit) = O ∧
        w[j.val].1 = w.monodromyOrbitMaxLevel O :=
  (mem_orbitLevelFinset_iff w O).mp (Finset.max'_mem _ _)

/-- The maximum level of any monodromy orbit of `w.closure` belongs to `w.usedLevels`. -/
theorem monodromyOrbitMaxLevel_mem_usedLevels {n : ℕ} (w : BraidWord n)
    (O : w.closure.toPDCode.toPermutationTriple.MonodromyOrbit) :
    w.monodromyOrbitMaxLevel O ∈ w.usedLevels := by
  obtain ⟨j, _, hj⟩ := w.exists_crossing_monodromyOrbitMaxLevel O
  exact mem_usedLevels.mpr ⟨w[j.val], List.getElem_mem j.isLt, hj⟩

/-- Every crossing in a monodromy orbit `O` has level at most `w.monodromyOrbitMaxLevel O`. -/
theorem le_monodromyOrbitMaxLevel {n : ℕ} (w : BraidWord n)
    (O : w.closure.toPDCode.toPermutationTriple.MonodromyOrbit) {j : Fin w.length} {s : Fin 4}
    (hj : (Quotient.mk _ (crossingSlotEquiv w.length (j, s)) :
      w.closure.toPDCode.toPermutationTriple.MonodromyOrbit) = O) :
    w[j.val].1 ≤ w.monodromyOrbitMaxLevel O := by
  rw [quotient_mk_crossingSlotEquiv_eq_zero] at hj
  exact Finset.le_max' _ _ ((mem_orbitLevelFinset_iff w O).mpr ⟨j, hj, rfl⟩)

private theorem strandSucc_monodromyOrbitMaxLevel_mem {n : ℕ} (w : BraidWord n)
    (O : w.closure.toPDCode.toPermutationTriple.MonodromyOrbit) :
    strandSucc (w.monodromyOrbitMaxLevel O) ∈ w.activeStrands \ w.usedLevels.image strand := by
  rw [Finset.mem_sdiff, activeStrands_eq_image_strand_union_image_strandSucc, Finset.mem_union,
    Finset.mem_image]
  refine ⟨Or.inr (Finset.mem_image_of_mem _ (w.monodromyOrbitMaxLevel_mem_usedLevels O)), ?_⟩
  rintro ⟨r, hr, hstr⟩
  obtain ⟨j, hjO, hjk⟩ := w.exists_crossing_monodromyOrbitMaxLevel O
  obtain ⟨x, hx, hxr⟩ := mem_usedLevels.mp hr
  obtain ⟨j'Idx, hj'Idx, rfl⟩ := List.getElem_of_mem hx
  let j' : Fin w.length := ⟨j'Idx, hj'Idx⟩
  have hval : (r : ℕ) = (w.monodromyOrbitMaxLevel O : ℕ) + 1 := by
    simpa only [val_strand, val_strandSucc] using congrArg Fin.val hstr
  have horb : crossingSlotEquiv w.length (j', 0) ∈
      MulAction.orbit w.closure.toPDCode.toPermutationTriple.monodromyGroup
        (crossingSlotEquiv w.length (j, 0)) := by
    rw [w.mem_orbit_monodromyGroup_closure_iff]; intro m hmin hmax
    have hle : w[j.val].1 ≤ w[j'.val].1 := Fin.le_def.mpr (by simp [j', hxr]; omega)
    rw [min_eq_left hle] at hmin; rw [max_eq_right hle] at hmax
    rcases eq_or_lt_of_le hmin with hmj | hlt
    · exact (hmj.symm.trans hjk) ▸ w.monodromyOrbitMaxLevel_mem_usedLevels O
    · have hmr : m = r := Fin.ext (by
        rw [Fin.lt_def] at hlt; rw [Fin.le_def] at hmax; simp [j', hxr] at hmax; omega)
      exact hmr ▸ hr
  have hle := Fin.le_def.mp (w.le_monodromyOrbitMaxLevel O ((Quotient.sound horb).trans hjO))
  simp [j', hxr] at hle; omega

/-- Bijection from monodromy orbits of `w.closure` to `w.activeStrands \ w.usedLevels.image strand`
sending `O` to `strandSucc (w.monodromyOrbitMaxLevel O)`. -/
noncomputable def closureMonodromyOrbitEquiv {n : ℕ} (w : BraidWord n) :
    w.closure.toPDCode.toPermutationTriple.MonodromyOrbit ≃
      ↑(w.activeStrands \ w.usedLevels.image strand) where
  toFun O := ⟨strandSucc (w.monodromyOrbitMaxLevel O), strandSucc_monodromyOrbitMaxLevel_mem w O⟩
  invFun p := Quotient.mk _ (crossingSlotEquiv w.length
    ((w.crossingsAt p.val).head (mem_activeStrands.mp (Finset.mem_sdiff.mp p.property).1), 0))
  left_inv O := by
    obtain ⟨j, hjO, hjk⟩ := w.exists_crossing_monodromyOrbitMaxLevel O
    have hhd_mem := List.head_mem
      (mem_activeStrands.mp (Finset.mem_sdiff.mp (strandSucc_monodromyOrbitMaxLevel_mem w O)).1)
    exact (quotient_mk_eq_of_mem_crossingsAt w hhd_mem
      (hjk ▸ w.mem_crossingsAt_strandSucc j)).trans hjO
  right_inv := fun ⟨p, hp⟩ ↦ by
    obtain ⟨hp_act, hp_not_low⟩ := Finset.mem_sdiff.mp hp
    set hne := mem_activeStrands.mp hp_act; set j := (w.crossingsAt p).head hne
    have hp_succ : p = strandSucc w[j.val].1 := by
      rcases w.mem_crossingsAt.mp (List.head_mem hne) with hstr | hsucc
      · exact False.elim (hp_not_low (Finset.mem_image.mpr
          ⟨w[j.val].1, mem_usedLevels.mpr ⟨w[j.val], List.getElem_mem j.isLt, rfl⟩, hstr.symm⟩))
      · exact hsucc
    set O : w.closure.toPDCode.toPermutationTriple.MonodromyOrbit :=
      Quotient.mk _ (crossingSlotEquiv w.length (j, 0))
    suffices hmax : w.monodromyOrbitMaxLevel O = w[j.val].1 from
      Subtype.ext ((congrArg strandSucc hmax).trans hp_succ.symm)
    refine le_antisymm ?_ (w.le_monodromyOrbitMaxLevel O rfl)
    by_contra hlt; replace hlt := lt_of_not_ge hlt
    obtain ⟨j', hj'O, hj'k⟩ := w.exists_crossing_monodromyOrbitMaxLevel O
    let r : Fin (n - 1) := ⟨(w[j.val].1 : ℕ) + 1, by
      have := (w.monodromyOrbitMaxLevel O).isLt; rw [Fin.lt_def] at hlt; omega⟩
    have hle : w[j.val].1 ≤ w[j'.val].1 := le_of_lt (hj'k ▸ hlt)
    have hr_used := (w.mem_orbit_monodromyGroup_closure_iff j j' 0 0).mp (Quotient.exact hj'O) r
      (by rw [min_eq_left hle, Fin.le_def]; simp [r])
      (by rw [max_eq_right hle, Fin.le_def]; rw [Fin.lt_def] at hlt; simp [r, hj'k]; omega)
    exact hp_not_low (Finset.mem_image.mpr ⟨r, hr_used, Fin.ext (by simp [r, hp_succ])⟩)

/-- Forward evaluation of `w.closureMonodromyOrbitEquiv` returns the upper strand of the orbit's
maximum level. -/
@[simp] theorem coe_closureMonodromyOrbitEquiv_apply {n : ℕ} (w : BraidWord n)
    (O : w.closure.toPDCode.toPermutationTriple.MonodromyOrbit) :
    (w.closureMonodromyOrbitEquiv O : Fin n) = strandSucc (w.monodromyOrbitMaxLevel O) := (rfl)

/-- Inverse evaluation of `w.closureMonodromyOrbitEquiv` sends a top-of-component active strand `p`
to the monodromy orbit of its first crossing. -/
@[simp] theorem closureMonodromyOrbitEquiv_symm_apply {n : ℕ} (w : BraidWord n)
    (p : ↑(w.activeStrands \ w.usedLevels.image strand)) :
    w.closureMonodromyOrbitEquiv.symm p =
      Quotient.mk _ (crossingSlotEquiv w.length
        ((w.crossingsAt p.val).head (mem_activeStrands.mp
            (Finset.mem_sdiff.mp p.property).1), 0)) := (rfl)

/-- Monodromy-orbit count plus used-level count equals active-strand count. -/
theorem card_monodromyOrbit_closure_add_card_usedLevels {n : ℕ} (w : BraidWord n) :
    Nat.card w.closure.toPDCode.toPermutationTriple.MonodromyOrbit + #w.usedLevels =
      #w.activeStrands := by
  have hsub : w.usedLevels.image strand ⊆ w.activeStrands := by
    rw [activeStrands_eq_image_strand_union_image_strandSucc]; exact Finset.subset_union_left
  rw [Nat.card_congr w.closureMonodromyOrbitEquiv, Nat.card_eq_fintype_card, Fintype.card_coe,
    ← Finset.card_image_of_injective w.usedLevels strand_injective,
    Finset.card_sdiff_add_card_eq_card hsub]

/-- The ribbon Euler characteristic of `w.closure` equals `2 * (|S(w)| - |U(w)|)`. -/
theorem eulerChar_closure {n : ℕ} (w : BraidWord n) :
    w.closure.toPDCode.toPermutationTriple.eulerChar =
      2 * ((#w.activeStrands : ℤ) - #w.usedLevels) := by
  have hplan := (PDCode.isPlanar_def _).mp w.isPlanar_closure
  have hcard := w.card_monodromyOrbit_closure_add_card_usedLevels; omega

/-- The planar face count of `w.closure` equals `w.length + 2 * (|S(w)| - |U(w)|)`. -/
theorem faceCount_closure {n : ℕ} (w : BraidWord n) :
    w.closure.toPDCode.faceCount = w.length + 2 * (#w.activeStrands - #w.usedLevels) := by
  have hface := (PDCode.isPlanar_iff_faceCount_eq _).mp w.isPlanar_closure
  have hcard := w.card_monodromyOrbit_closure_add_card_usedLevels; omega

/-- The crossing graph of `w.closure` is connected iff `w` is nonempty and level-contiguous. -/
theorem isConnected_closure_iff {n : ℕ} {w : BraidWord n} :
    w.closure.toPDCode.toPermutationTriple.IsConnected ↔ w ≠ [] ∧ w.IsLevelContiguous := by
  rw [PermutationTriple.isConnected_iff,
    show (4 * w.length ≠ 0 ↔ w ≠ []) by simp [List.length_eq_zero_iff]]
  refine and_congr_right fun _ ↦ ⟨fun htrans i j k hij hjk hi hk ↦ ?_, fun hcont ↦ ⟨fun x y ↦ ?_⟩⟩
  · obtain ⟨xi, hxi, rfl⟩ := mem_usedLevels.mp hi; obtain ⟨xk, hxk, rfl⟩ := mem_usedLevels.mp hk
    obtain ⟨ai, hai, rfl⟩ := List.getElem_of_mem hxi
    obtain ⟨ak, hak, rfl⟩ := List.getElem_of_mem hxk
    have hle : w[ai].1 ≤ w[ak].1 := le_trans hij hjk
    exact (w.mem_orbit_monodromyGroup_closure_iff ⟨ai, hai⟩ ⟨ak, hak⟩ 0 0).mp
      (htrans.exists_smul_eq _ _) j (by rwa [min_eq_left hle]) (by rwa [max_eq_right hle])
  · obtain ⟨⟨j, s⟩, rfl⟩ := (crossingSlotEquiv w.length).surjective x
    obtain ⟨⟨j', s'⟩, rfl⟩ := (crossingSlotEquiv w.length).surjective y
    have hj_mem : w[j.val].1 ∈ w.usedLevels :=
      mem_usedLevels.mpr ⟨w[j.val], List.getElem_mem j.isLt, rfl⟩
    have hj'_mem : w[j'.val].1 ∈ w.usedLevels :=
      mem_usedLevels.mpr ⟨w[j'.val], List.getElem_mem j'.isLt, rfl⟩
    refine (w.mem_orbit_monodromyGroup_closure_iff j j' s s').mpr fun r hmin hmax ↦
      hcont hmin hmax ?_ ?_
    · rcases min_choice w[j.val].1 w[j'.val].1 with h | h <;> rwa [h]
    · rcases max_choice w[j.val].1 w[j'.val].1 with h | h <;> rwa [h]

/-- Any nonempty level-contiguous braid word `w` has `w.length + 2` faces in `w.closure`. -/
theorem IsLevelContiguous.faceCount_closure_of_ne_nil {n : ℕ} {w : BraidWord n}
    (hw : w.IsLevelContiguous) (hne : w ≠ []) :
    w.closure.toPDCode.faceCount = w.length + 2 :=
  (PDCode.isPlanar_iff_faceCount_eq_of_isConnected
    (isConnected_closure_iff.mpr ⟨hne, hw⟩)).mp w.isPlanar_closure

/-- A braid word on `n + 2` strands that uses all generator levels is nonempty. -/
theorem UsesAllLevels.ne_nil {n : ℕ} {w : BraidWord (n + 2)} (hw : w.UsesAllLevels) : w ≠ [] := by
  rintro rfl
  have h0 := usesAllLevels_iff_forall_mem_usedLevels.mp hw ⟨0, by omega⟩
  rw [usedLevels_nil] at h0; exact Finset.notMem_empty _ h0

/-- If `w : BraidWord (n + 2)` uses all levels, the crossing graph of `w.closure` is connected. -/
theorem UsesAllLevels.isConnected_closure {n : ℕ} {w : BraidWord (n + 2)}
    (hw : w.UsesAllLevels) : w.closure.toPDCode.toPermutationTriple.IsConnected :=
  isConnected_closure_iff.mpr ⟨hw.ne_nil, hw.isLevelContiguous⟩

/-- If `w : BraidWord (n + 2)` uses all levels, `w.closure` has `w.length + 2` faces. -/
theorem UsesAllLevels.faceCount_closure {n : ℕ} {w : BraidWord (n + 2)}
    (hw : w.UsesAllLevels) : w.closure.toPDCode.faceCount = w.length + 2 :=
  hw.isLevelContiguous.faceCount_closure_of_ne_nil hw.ne_nil

end MonodromyAndFaces

/-! ### Canonical Khovanov complex, cohomology, and Markov-invariant graded Euler characteristic -/

section Khovanov

universe u

open CategoryTheory CategoryTheory.Limits LaurentPolynomial

/-- The canonical quantum-degree-`j` normalized Khovanov cochain complex of a braid word `w` over
a commutative ring `R`, defined on `w.closure` via universal planarity `w.isPlanar_closure`. -/
noncomputable def khovanovComplex {n : ℕ} (w : BraidWord n) (R : Type u) [CommRing R] (j : ℤ) :
    CochainComplex (ModuleCat.{u} R) ℤ :=
  w.closure.khovanovComplex w.isPlanar_closure R j

/-- Defining equation for `TauCeti.BraidWord.khovanovComplex`. -/
theorem khovanovComplex_def {n : ℕ} (w : BraidWord n) (R : Type u) [CommRing R] (j : ℤ) :
    w.khovanovComplex R j = w.closure.khovanovComplex w.isPlanar_closure R j := (rfl)

/-- Every cochain group of `w.khovanovComplex R j` is a free `R`-module. -/
instance instFreeKhovanovComplexX {n : ℕ} (w : BraidWord n) (R : Type u) [CommRing R] (j i : ℤ) :
    Module.Free R ((w.khovanovComplex R j).X i) :=
  w.khovanovComplex_def R j ▸ inferInstance

/-- Every cochain group of `w.khovanovComplex R j` is a finitely generated `R`-module. -/
instance instFiniteKhovanovComplexX {n : ℕ} (w : BraidWord n) (R : Type u) [CommRing R]
    (j i : ℤ) : Module.Finite R ((w.khovanovComplex R j).X i) :=
  w.khovanovComplex_def R j ▸ inferInstance

/-- The canonical bigraded Khovanov cohomology module `Kh^{i, j}(w; R)` of a braid word `w` over a
commutative ring `R`, defined via universal planarity `w.isPlanar_closure`. -/
noncomputable def khovanovHomology {n : ℕ} (w : BraidWord n) (R : Type u) [CommRing R]
    (i j : ℤ) : ModuleCat.{u} R :=
  w.closure.khovanovHomology w.isPlanar_closure R i j

/-- Defining equation for `TauCeti.BraidWord.khovanovHomology`. -/
theorem khovanovHomology_def {n : ℕ} (w : BraidWord n) (R : Type u) [CommRing R] (i j : ℤ) :
    w.khovanovHomology R i j = w.closure.khovanovHomology w.isPlanar_closure R i j := (rfl)

/-- `w.khovanovHomology R i j` is the degree-`i` homology of `w.khovanovComplex R j`. -/
theorem khovanovHomology_eq_homology {n : ℕ} (w : BraidWord n) (R : Type u) [CommRing R]
    (i j : ℤ) : w.khovanovHomology R i j = (w.khovanovComplex R j).homology i := (rfl)

/-- Over a Noetherian commutative ring `R`, `w.khovanovHomology R i j` is finitely generated. -/
instance instFiniteKhovanovHomology {n : ℕ} (w : BraidWord n) (R : Type u) [CommRing R]
    [IsNoetherianRing R] (i j : ℤ) : Module.Finite R (w.khovanovHomology R i j) := by
  rw [khovanovHomology_def]; infer_instance

/-- Khovanov cohomology vanishes outside cochain degrees `[-n₋(w.closure), n₊(w.closure)]`. -/
theorem isZero_khovanovHomology_of_cochain_notMem_Icc {n : ℕ} (w : BraidWord n)
    (R : Type u) [CommRing R] {i : ℤ}
    (hi : i ∉ Set.Icc (-(w.closure.negativeCrossingCount : ℤ)) w.closure.positiveCrossingCount)
    (j : ℤ) : IsZero (w.khovanovHomology R i j) :=
  w.closure.isZero_khovanovHomology_of_cochain_notMem_Icc w.isPlanar_closure R hi j

/-- Outside `[-n₋(w.closure), n₊(w.closure)]`, `w.khovanovHomology R i j` is a subsingleton. -/
theorem subsingleton_khovanovHomology_of_cochain_notMem_Icc {n : ℕ} (w : BraidWord n)
    (R : Type u) [CommRing R] {i : ℤ}
    (hi : i ∉ Set.Icc (-(w.closure.negativeCrossingCount : ℤ)) w.closure.positiveCrossingCount)
    (j : ℤ) : Subsingleton (w.khovanovHomology R i j) :=
  ModuleCat.subsingleton_of_isZero (w.isZero_khovanovHomology_of_cochain_notMem_Icc R hi j)

/-- Khovanov cohomology of `w` vanishes outside `[-ℓ₋(w), ℓ₊(w)]` in terms of positive and
negative letter counts. -/
theorem isZero_khovanovHomology_of_notMem_Icc_filter {n : ℕ} (w : BraidWord n)
    (R : Type u) [CommRing R] {i : ℤ}
    (hi : i ∉ Set.Icc (-((w.filter fun x ↦ x.2 = -1).length : ℤ))
      (w.filter fun x ↦ x.2 = 1).length)
    (j : ℤ) : IsZero (w.khovanovHomology R i j) := by
  refine w.isZero_khovanovHomology_of_cochain_notMem_Icc R ?_ j
  rwa [positiveCrossingCount_closure, negativeCrossingCount_closure]

/-- Outside `[-ℓ₋(w), ℓ₊(w)]`, the carrier of `w.khovanovHomology R i j` is a subsingleton. -/
theorem subsingleton_khovanovHomology_of_notMem_Icc_filter {n : ℕ} (w : BraidWord n)
    (R : Type u) [CommRing R] {i : ℤ}
    (hi : i ∉ Set.Icc (-((w.filter fun x ↦ x.2 = -1).length : ℤ))
      (w.filter fun x ↦ x.2 = 1).length)
    (j : ℤ) : Subsingleton (w.khovanovHomology R i j) :=
  ModuleCat.subsingleton_of_isZero (w.isZero_khovanovHomology_of_notMem_Icc_filter R hi j)

/-- The canonical graded Euler characteristic `χ_q Kh(w; R) ∈ ℤ[T;T⁻¹]` of the Khovanov cohomology
of a braid word `w` over a nontrivial commutative ring `R`. -/
noncomputable def khovanovEulerChar {n : ℕ} (w : BraidWord n) (R : Type u) [CommRing R]
    [Nontrivial R] : ℤ[T;T⁻¹] :=
  w.closure.khovanovEulerChar w.isPlanar_closure R

/-- Defining equation for `TauCeti.BraidWord.khovanovEulerChar`. -/
theorem khovanovEulerChar_def {n : ℕ} (w : BraidWord n) (R : Type u) [CommRing R] [Nontrivial R] :
    w.khovanovEulerChar R = w.closure.khovanovEulerChar w.isPlanar_closure R := (rfl)

/-- The degree-`j` coefficient of `w.khovanovEulerChar R` is the homology Euler characteristic of
`w.khovanovComplex R j`. -/
@[simp] theorem coeff_khovanovEulerChar {n : ℕ} (w : BraidWord n) (R : Type u) [CommRing R]
    [Nontrivial R] (j : ℤ) :
    (w.khovanovEulerChar R).coeff j = (w.khovanovComplex R j).homologyEulerChar := by
  rw [khovanovEulerChar_def, OrientedPDCode.coeff_khovanovEulerChar, khovanovComplex_def]

/-- Over a Noetherian commutative ring `R` with rank-nullity, `w.khovanovEulerChar R` equals
`(T 1 + T (-1))` times `w.closure.jonesPolynomial` evaluated at `t^{1/2} = -T 1`. -/
theorem khovanovEulerChar_eq_mul_eval₂_jonesPolynomial {n : ℕ} (w : BraidWord (n + 1))
    (R : Type u) [CommRing R] [IsNoetherianRing R] [HasRankNullity.{u} R] :
    w.khovanovEulerChar R =
      (T 1 + T (-1)) *
        eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-genericUnit ℤ) w.closure.jonesPolynomial := by
  rw [khovanovEulerChar_def,
    w.closure.khovanovEulerChar_eq_mul_eval₂_jonesPolynomial w.isPlanar_closure R
      (componentCount_closure_pos w)]

/-- Over a Noetherian commutative ring `R` with rank-nullity, Markov-equivalent braids have equal
Khovanov graded Euler characteristics. -/
theorem khovanovEulerChar_eq_of_markovEquiv {n m : ℕ} {w : BraidWord (n + 1)}
    {w' : BraidWord (m + 1)} (R : Type u) [CommRing R] [IsNoetherianRing R]
    [HasRankNullity.{u} R] (h : MarkovEquiv ⟨n, w.toBraid⟩ ⟨m, w'.toBraid⟩) :
    w.khovanovEulerChar R = w'.khovanovEulerChar R := by
  have hjones := (h.reidemeisterEquiv_closure (w := w) (w' := w') rfl rfl).jonesPolynomial_eq
  rw [w.khovanovEulerChar_eq_mul_eval₂_jonesPolynomial R,
    w'.khovanovEulerChar_eq_mul_eval₂_jonesPolynomial R, hjones]

end Khovanov

end BraidWord

end TauCeti
