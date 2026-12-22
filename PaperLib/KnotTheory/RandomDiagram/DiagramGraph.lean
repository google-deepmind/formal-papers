module

public import PaperLib.KnotTheory.PDCode.Alternating
public import PaperLib.KnotTheory.RandomDiagram.AlexanderDeterminant
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Combinatorics.PermutationTriple.ComputedInvariants
import TauCeti.Combinatorics.PermutationTriple.Decidable
import TauCeti.KnotTheory.PDCode.CrossingInsertion.Basic
import TauCeti.KnotTheory.PDCode.CrossingInsertion.ResolveCrossing

/-!
# Diagram Coordinates, Bridgelessness, and Crossing-Graph Reducedness

This module develops the combinatorial graph and isomorphism infrastructure for random knot diagram
ensembles on `TauCeti.PDCode n`:
* crossing/slot half-edge coordinates (`crossingIndex`, `slotIndex`, `slotZeroOverSign`) and
  opposite-cycle strand disjointness of `PDCode.componentPerm`;
* vertex cuts (`halfEdgesOf`, `cutBoundary`, `internalCutBoundary`), even vertex-cut parity,
  bridgelessness of four-regular diagram shadows (`isPretransitive_deleteEdge`), face separation
  across every arc of a planar connected diagram (`face_ne_face_edgePair_of_isPlanar`), and the
  opened-tangle cut equivalence (`three_le_card_internalCutBoundary_iff`);
* the underlying simple crossing graph `PDCode.crossingGraph`, looplessness `PDCode.IsLoopless`, and
  the graph-theoretic characterization of `PDCode.IsReduced` (absence of nugatory crossings) as
  loopless `2`-vertex-connectivity on `1`-component planar diagrams (`n ≥ 3`).

Rooted diagram isomorphisms, `n! * 4 ^ n` rigidity, and Chapman's ensembles live in
`PaperLib.KnotTheory.RandomDiagram.DiagramRigidity`; explicit twist-diagram non-emptiness
witnesses and Reidemeister knot-type carriers live in
`PaperLib.KnotTheory.RandomDiagram.Ensembles`.

## Main declarations

* `TauCeti.PDCode.crossingIndex`, `TauCeti.PDCode.slotIndex`, `TauCeti.PDCode.slotZeroOverSign`.
* `TauCeti.PDCode.not_sameCycle_componentPerm_edgePair`,
  `TauCeti.PDCode.not_sameCycle_componentPerm_crossingTurn`,
  `TauCeti.PDCode.two_mul_crossingComponentCount`,
  `TauCeti.PDCode.crossingComponentCount_eq_one_iff`,
  `TauCeti.PDCode.sameCycle_componentPerm_or_edgePair`.
* `TauCeti.PDCode.halfEdgesOf`, `TauCeti.PDCode.cutBoundary`,
  `TauCeti.PDCode.internalCutBoundary`, `TauCeti.PDCode.even_card_cutBoundary`,
  `TauCeti.PDCode.two_le_card_cutBoundary`, `TauCeti.PDCode.isPretransitive_deleteEdge`,
  `TauCeti.PDCode.face_ne_face_edgePair_of_isPlanar`,
  `TauCeti.PDCode.three_le_card_internalCutBoundary_iff`.
* `TauCeti.PDCode.crossingGraph`, `TauCeti.PDCode.IsLoopless`,
  `TauCeti.PDCode.not_isReduced_of_one`, `TauCeti.PDCode.not_isReduced_of_two`,
  `TauCeti.PDCode.three_le_of_isReduced`,
  `TauCeti.PDCode.isReduced_iff_isLoopless_and_twoConnected`.
-/

public section

open scoped Finset

namespace TauCeti

open Equiv Equiv.Perm

namespace PDCode

section CoordinatesAndStrands

variable {n m : ℕ}

/-- Counterclockwise crossing rotation on `D.crossing i s` advances slot `s` by `1`. -/
@[grind =]
theorem crossingRotation_apply_crossing (D : PDCode n) (i : Fin n) (s : Fin 4) :
    D.crossingRotation (D.crossing i s) = D.crossing i (s + 1) := by
  rw [crossing_apply, crossingRotation_crossing]

/-- Opposite-slot crossing turn on `D.crossing i s` advances slot `s` by `2`. -/
@[grind =]
theorem crossingTurn_apply_crossing (D : PDCode n) (i : Fin n) (s : Fin 4) :
    D.crossingTurn (D.crossing i s) = D.crossing i (s + 2) := by
  rw [crossing_apply, crossingTurn_crossing, oppositeCrossingSlot_apply]

/-- Crossing index `π_v(h) ∈ Fin n` of a half-edge `h : Fin (4 * n)` in `D : PDCode n`. -/
def crossingIndex (D : PDCode n) (h : Fin (4 * n)) : Fin n :=
  ((crossingSlotEquiv n).symm (D.halfEdge.symm h)).1

/-- Definitional unfolding of `TauCeti.PDCode.crossingIndex`. -/
theorem crossingIndex_def (D : PDCode n) (h : Fin (4 * n)) :
    D.crossingIndex h = ((crossingSlotEquiv n).symm (D.halfEdge.symm h)).1 := (rfl)

/-- Slot coordinate `s ∈ Fin 4` of a half-edge `h : Fin (4 * n)` at its incident crossing. -/
def slotIndex (D : PDCode n) (h : Fin (4 * n)) : Fin 4 :=
  ((crossingSlotEquiv n).symm (D.halfEdge.symm h)).2

/-- Definitional unfolding of `TauCeti.PDCode.slotIndex`. -/
theorem slotIndex_def (D : PDCode n) (h : Fin (4 * n)) :
    D.slotIndex h = ((crossingSlotEquiv n).symm (D.halfEdge.symm h)).2 := (rfl)

/-- Normal-form reconstruction of `h` from `(D.crossingIndex h, D.slotIndex h)` via `D.halfEdge`. -/
@[simp, grind =]
theorem halfEdge_crossingSlotEquiv_crossingIndex_slotIndex (D : PDCode n) (h : Fin (4 * n)) :
    D.halfEdge (crossingSlotEquiv n (D.crossingIndex h, D.slotIndex h)) = h := by
  simp [crossingIndex_def, slotIndex_def]

/-- Every half-edge is reconstructed from its `crossingIndex` and `slotIndex` via `D.crossing`. -/
@[grind =]
theorem crossing_crossingIndex_slotIndex (D : PDCode n) (h : Fin (4 * n)) :
    D.crossing (D.crossingIndex h) (D.slotIndex h) = h := by
  simp [crossing_apply]

/-- `crossingIndex` extracts the crossing label of `D.crossing i s`. -/
@[grind =]
theorem crossingIndex_crossing (D : PDCode n) (i : Fin n) (s : Fin 4) :
    D.crossingIndex (D.crossing i s) = i := by
  simp [crossingIndex_def, crossing_apply]

/-- `crossingIndex` extracts the crossing label of `D.halfEdge (crossingSlotEquiv n (i, s))`. -/
@[simp]
theorem crossingIndex_halfEdge_crossingSlotEquiv (D : PDCode n) (i : Fin n) (s : Fin 4) :
    D.crossingIndex (D.halfEdge (crossingSlotEquiv n (i, s))) = i := by
  simp [crossingIndex_def]

/-- `slotIndex` extracts the slot coordinate of `D.crossing i s`. -/
@[grind =]
theorem slotIndex_crossing (D : PDCode n) (i : Fin n) (s : Fin 4) :
    D.slotIndex (D.crossing i s) = s := by
  simp [slotIndex_def, crossing_apply]

/-- `slotIndex` extracts the slot coordinate of `D.halfEdge (crossingSlotEquiv n (i, s))`. -/
@[simp]
theorem slotIndex_halfEdge_crossingSlotEquiv (D : PDCode n) (i : Fin n) (s : Fin 4) :
    D.slotIndex (D.halfEdge (crossingSlotEquiv n (i, s))) = s := by
  simp [slotIndex_def]

/-- Counterclockwise crossing rotation preserves `crossingIndex`. -/
@[simp, grind =]
theorem crossingIndex_crossingRotation (D : PDCode n) (h : Fin (4 * n)) :
    D.crossingIndex (D.crossingRotation h) = D.crossingIndex h := by
  conv_lhs => rw [← D.crossing_crossingIndex_slotIndex h]
  rw [crossingRotation_apply_crossing, crossingIndex_crossing]

/-- Counterclockwise crossing rotation advances `slotIndex` by `1`. -/
@[simp, grind =]
theorem slotIndex_crossingRotation (D : PDCode n) (h : Fin (4 * n)) :
    D.slotIndex (D.crossingRotation h) = D.slotIndex h + 1 := by
  conv_lhs => rw [← D.crossing_crossingIndex_slotIndex h]
  rw [crossingRotation_apply_crossing, slotIndex_crossing]

/-- Opposite-slot crossing turn preserves `crossingIndex`. -/
@[simp, grind =]
theorem crossingIndex_crossingTurn (D : PDCode n) (h : Fin (4 * n)) :
    D.crossingIndex (D.crossingTurn h) = D.crossingIndex h := by
  conv_lhs => rw [← D.crossing_crossingIndex_slotIndex h]
  rw [crossingTurn_apply_crossing, crossingIndex_crossing]

/-- Opposite-slot crossing turn advances `slotIndex` by `2`. -/
@[simp, grind =]
theorem slotIndex_crossingTurn (D : PDCode n) (h : Fin (4 * n)) :
    D.slotIndex (D.crossingTurn h) = D.slotIndex h + 2 := by
  conv_lhs => rw [← D.crossing_crossingIndex_slotIndex h]
  rw [crossingTurn_apply_crossing, slotIndex_crossing]

/-- Iterating `D.crossingRotation` `k` times on `D.crossing i s` adds `Fin.ofNat 4 k` to `s`. -/
theorem crossingRotation_pow_crossing (D : PDCode n) (i : Fin n) (s : Fin 4) (k : ℕ) :
    (D.crossingRotation ^ k) (D.crossing i s) = D.crossing i (s + Fin.ofNat 4 k) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, crossingRotation_apply_crossing]
    congr 1
    have h1 : Fin.ofNat 4 (k + 1) = Fin.ofNat 4 k + 1 :=
      Fin.ext (by simp [Fin.ofNat, Fin.val_add, Nat.add_mod])
    rw [h1, add_assoc]

/-- Two half-edges lie at the same crossing iff one is an iterate of `crossingRotation` of the
other. -/
theorem crossingIndex_eq_iff_sameCycle_crossingRotation (D : PDCode n) (x y : Fin (4 * n)) :
    D.crossingIndex x = D.crossingIndex y ↔ D.crossingRotation.SameCycle x y := by
  constructor
  · intro h
    conv_lhs => rw [← D.crossing_crossingIndex_slotIndex x]
    conv_rhs => rw [← D.crossing_crossingIndex_slotIndex y, ← h]
    refine ⟨((D.slotIndex y - D.slotIndex x : Fin 4).val : ℤ), ?_⟩
    rw [zpow_natCast, D.crossingRotation_pow_crossing]
    congr 1
    have hsub : ∀ a b : Fin 4, a + Fin.ofNat 4 (b - a).val = b := by decide
    exact hsub _ _
  · intro hxy
    exact (SameCycle.map_of_forall_sameCycle_apply
      (π := (1 : Perm (Fin n))) (g := D.crossingIndex) (fun z ↦ by simp) hxy).eq_of_left rfl

/-- Over-strand sign bit at slot `0` of crossing `i` (`s_D(i) = ω_D(c_D(i, 0)) = !D.overPair i`). -/
def slotZeroOverSign (D : PDCode n) (i : Fin n) : Bool :=
  D.isOver i 0

/-- Definitional unfolding of `TauCeti.PDCode.slotZeroOverSign`. -/
theorem slotZeroOverSign_def (D : PDCode n) (i : Fin n) :
    D.slotZeroOverSign i = D.isOver i 0 := (rfl)

/-- `slotZeroOverSign` is the negation of `D.overPair`. -/
@[simp, grind =]
theorem slotZeroOverSign_eq_not_overPair (D : PDCode n) (i : Fin n) :
    D.slotZeroOverSign i = !D.overPair i := by
  simp [slotZeroOverSign_def]

/-- Reconstructing `D.isOver i s` from `D.slotZeroOverSign i`. -/
theorem isOver_eq_slotZeroOverSign (D : PDCode n) (i : Fin n) (s : Fin 4) :
    D.isOver i s = if s = 0 ∨ s = 2 then D.slotZeroOverSign i else !D.slotZeroOverSign i := by
  rw [slotZeroOverSign_eq_not_overPair, isOver_def]
  fin_cases s <;> cases D.overPair i <;> decide

/-- **Opposite-cycle strand disjointness (arc partner)**: no half-edge `h` shares a
`D.componentPerm`-cycle with its arc partner `D.edgePair.val h`. -/
theorem not_sameCycle_componentPerm_edgePair (D : PDCode n) (h : Fin (4 * n)) :
    ¬ D.componentPerm.SameCycle h (D.edgePair.val h) := by
  rw [componentPerm_def]
  exact D.isPerfectMatching_crossingTurn.not_sameCycle_self_apply D.edgePair.prop h

/-- **Opposite-cycle strand disjointness (opposite crossing slot)**: no half-edge `h` shares a
`D.componentPerm`-cycle with `D.crossingTurn h`. -/
theorem not_sameCycle_componentPerm_crossingTurn (D : PDCode n) (h : Fin (4 * n)) :
    ¬ D.componentPerm.SameCycle h (D.crossingTurn h) := by
  have hstep : D.crossingTurn h = D.componentPerm (D.edgePair.val h) := by
    simp [componentPerm_def]
  rw [hstep, sameCycle_apply_right]
  exact D.not_sameCycle_componentPerm_edgePair h

/-- Twice `D.crossingComponentCount` equals the total number of `D.componentPerm` cycles. -/
theorem two_mul_crossingComponentCount (D : PDCode n) :
    2 * D.crossingComponentCount = orbitCount D.componentPerm := by
  obtain ⟨k, hk⟩ := D.even_orbitCount_componentPerm
  rw [crossingComponentCount_def, hk]
  omega

/-- A diagram has `1` crossing-bearing component iff `D.componentPerm` has `2` cycles. -/
@[simp, grind =]
theorem crossingComponentCount_eq_one_iff (D : PDCode n) :
    D.crossingComponentCount = 1 ↔ orbitCount D.componentPerm = 2 := by
  have h := D.two_mul_crossingComponentCount
  omega

/-- For `n ≥ 1`, `D.componentCount = 1` iff `D` has `1` crossing component and `0` crossingless
components. -/
theorem componentCount_eq_one_iff_of_pos (hn : 0 < n) (D : PDCode n) :
    D.componentCount = 1 ↔ D.crossingComponentCount = 1 ∧ D.crossinglessComponentCount = 0 := by
  have hpos : 0 < D.crossingComponentCount := D.crossingComponentCount_pos hn.ne'
  rw [componentCount_eq]
  omega

/-- On a `1`-crossing-component diagram, every half-edge `x` lies in the `D.componentPerm`-cycle of
either `h` or `D.edgePair.val h`. -/
theorem sameCycle_componentPerm_or_edgePair {D : PDCode n} (hc : D.crossingComponentCount = 1)
    (x h : Fin (4 * n)) :
    D.componentPerm.SameCycle x h ∨ D.componentPerm.SameCycle x (D.edgePair.val h) := by
  classical
  have horb : orbitCount D.componentPerm = 2 := D.crossingComponentCount_eq_one_iff.mp hc
  let Q := Quotient (SameCycle.setoid D.componentPerm)
  let _ : Fintype Q := @Quotient.fintype _ _ (SameCycle.setoid D.componentPerm)
    (inferInstanceAs (DecidableRel D.componentPerm.SameCycle))
  have hcard : Fintype.card Q = 2 := by
    rwa [← Nat.card_eq_fintype_card, ← orbitCount_def]
  let qh : Q := Quotient.mk _ h
  let qe : Q := Quotient.mk _ (D.edgePair.val h)
  have hne : qh ≠ qe := fun heq ↦
    D.not_sameCycle_componentPerm_edgePair h (Quotient.exact heq)
  have hpair : ({qh, qe} : Finset Q) = Finset.univ :=
    Finset.eq_univ_of_card _ ((Finset.card_pair hne).trans hcard.symm)
  have hx : (Quotient.mk (SameCycle.setoid D.componentPerm) x : Q) ∈ ({qh, qe} : Finset Q) := by
    rw [hpair]; exact Finset.mem_univ _
  rcases Finset.mem_insert.mp hx with h1 | h2
  · exact Or.inl (Quotient.exact h1)
  · exact Or.inr (Quotient.exact (Finset.mem_singleton.mp h2))

/-- A diagram with `D.crossingComponentCount = 1` automatically has `0 < n`. -/
theorem pos_of_crossingComponentCount_eq_one {D : PDCode n} (hc : D.crossingComponentCount = 1) :
    0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hle := D.componentPerm.orbitCount_le_card
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hle
    have := D.crossingComponentCount_eq_one_iff.mp hc
    omega
  · exact hn

/-- A diagram with `D.crossingComponentCount = 1` has connected underlying permutation triple. -/
theorem isConnected_toPermutationTriple_of_crossingComponentCount_eq_one {D : PDCode n}
    (hc : D.crossingComponentCount = 1) :
    D.toPermutationTriple.IsConnected := by
  have hn := D.pos_of_crossingComponentCount_eq_one hc
  rw [PermutationTriple.isConnected_iff]
  refine ⟨by omega, ?_⟩
  rw [← PermutationTriple.closure_pair_eq_monodromyGroup, toPermutationTriple_σ0,
    toPermutationTriple_σ1]
  exact D.isPretransitive_closure_of_crossingComponentCount_eq_one hc

/-- The square of `D.crossingRotation` is the opposite-slot involution `D.crossingTurn`. -/
theorem crossingRotation_sq (D : PDCode n) : D.crossingRotation ^ 2 = D.crossingTurn := by
  ext h
  conv_lhs => rw [← D.crossing_crossingIndex_slotIndex h]
  conv_rhs => rw [← D.crossing_crossingIndex_slotIndex h]
  rw [sq, Perm.mul_apply, crossingRotation_apply_crossing, crossingRotation_apply_crossing,
    crossingTurn_apply_crossing, add_assoc]
  rfl

end CoordinatesAndStrands

section CutsAndBridgeless

variable {n : ℕ}

/-- The `4 * U.card` half-edges of `D : PDCode n` incident to crossings in `U : Finset (Fin n)`. -/
def halfEdgesOf (D : PDCode n) (U : Finset (Fin n)) : Finset (Fin (4 * n)) :=
  Finset.univ.filter fun h ↦ D.crossingIndex h ∈ U

/-- Definitional unfolding of `TauCeti.PDCode.halfEdgesOf`. -/
theorem halfEdgesOf_def (D : PDCode n) (U : Finset (Fin n)) :
    D.halfEdgesOf U = Finset.univ.filter (fun h ↦ D.crossingIndex h ∈ U) := (rfl)

/-- Membership in `D.halfEdgesOf U`. -/
@[simp, grind =]
theorem mem_halfEdgesOf {D : PDCode n} {U : Finset (Fin n)} {h : Fin (4 * n)} :
    h ∈ D.halfEdgesOf U ↔ D.crossingIndex h ∈ U := by
  simp [halfEdgesOf_def]

/-- `D.halfEdgesOf U` contains exactly `4 * U.card` half-edges. -/
@[simp]
theorem card_halfEdgesOf (D : PDCode n) (U : Finset (Fin n)) :
    (D.halfEdgesOf U).card = 4 * U.card := by
  have heq : D.halfEdgesOf U =
      (U ×ˢ (Finset.univ : Finset (Fin 4))).map
        ((crossingSlotEquiv n).trans D.halfEdge).toEmbedding := by
    ext h
    simp only [mem_halfEdgesOf, Finset.mem_map, Finset.mem_product, Finset.mem_univ, and_true,
      Equiv.toEmbedding_apply, Equiv.trans_apply]
    refine ⟨fun hu ↦ ⟨(D.crossingIndex h, D.slotIndex h), hu, ?_⟩, ?_⟩
    · rw [← crossing_apply, D.crossing_crossingIndex_slotIndex h]
    · rintro ⟨⟨i, s⟩, hi, rfl⟩
      simpa using hi
  rw [heq, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- Cut-boundary half-edges of `U : Finset (Fin n)`: half-edges incident to `U` whose arc partner
lies outside `D.halfEdgesOf U`. -/
def cutBoundary (D : PDCode n) (U : Finset (Fin n)) : Finset (Fin (4 * n)) :=
  (D.halfEdgesOf U).filter fun h ↦ D.edgePair.val h ∉ D.halfEdgesOf U

/-- Definitional unfolding of `TauCeti.PDCode.cutBoundary`. -/
theorem cutBoundary_def (D : PDCode n) (U : Finset (Fin n)) :
    D.cutBoundary U = (D.halfEdgesOf U).filter (fun h ↦ D.edgePair.val h ∉ D.halfEdgesOf U) := (rfl)

/-- Membership in `D.cutBoundary U`. -/
@[simp, grind =]
theorem mem_cutBoundary {D : PDCode n} {U : Finset (Fin n)} {h : Fin (4 * n)} :
    h ∈ D.cutBoundary U ↔ D.crossingIndex h ∈ U ∧ D.crossingIndex (D.edgePair.val h) ∉ U := by
  simp [cutBoundary_def]

/-- Internal cut-boundary half-edges of `U` in the opened two-leg tangle obtained by deleting the
root edge `{r, D.edgePair.val r}`. -/
def internalCutBoundary (D : PDCode n) (r : Fin (4 * n)) (U : Finset (Fin n)) :
    Finset (Fin (4 * n)) :=
  (D.cutBoundary U).filter fun h ↦ h ≠ r ∧ h ≠ D.edgePair.val r

/-- Definitional unfolding of `TauCeti.PDCode.internalCutBoundary`. -/
theorem internalCutBoundary_def (D : PDCode n) (r : Fin (4 * n)) (U : Finset (Fin n)) :
    D.internalCutBoundary r U =
      (D.cutBoundary U).filter (fun h ↦ h ≠ r ∧ h ≠ D.edgePair.val r) := (rfl)

/-- Membership in `D.internalCutBoundary r U`. -/
@[simp, grind =]
theorem mem_internalCutBoundary {D : PDCode n} {r : Fin (4 * n)} {U : Finset (Fin n)}
    {h : Fin (4 * n)} :
    h ∈ D.internalCutBoundary r U ↔
      h ∈ D.cutBoundary U ∧ h ≠ r ∧ h ≠ D.edgePair.val r := by
  simp [internalCutBoundary_def]

/-- **Even vertex-cut parity**: for every crossing subset `U`, `(D.cutBoundary U).card` is even. -/
theorem even_card_cutBoundary (D : PDCode n) (U : Finset (Fin n)) :
    Even (D.cutBoundary U).card := by
  let internal : Finset (Fin (4 * n)) :=
    (D.halfEdgesOf U).filter fun h ↦ D.edgePair.val h ∈ D.halfEdgesOf U
  have hint_even : Even internal.card := by
    refine D.edgePair.prop.even_card_of_mapsTo fun h hh ↦ ?_
    simp only [internal, Finset.mem_filter, mem_halfEdgesOf, D.edgePair.apply_apply] at hh ⊢
    exact ⟨hh.2, hh.1⟩
  have hsum : internal.card + (D.cutBoundary U).card = (D.halfEdgesOf U).card :=
    Finset.card_filter_add_card_filter_not _
  rw [D.card_halfEdgesOf U] at hsum
  obtain ⟨k, hk⟩ := hint_even
  exact ⟨2 * U.card - k, by omega⟩

/-- On a connected diagram code, every nonempty proper crossing subset `U` has at least `2`
cut-boundary half-edges. -/
theorem two_le_card_cutBoundary {D : PDCode n} (hconn : D.toPermutationTriple.IsConnected)
    {U : Finset (Fin n)} (hU : U.Nonempty) (hU' : U ≠ Finset.univ) :
    2 ≤ (D.cutBoundary U).card := by
  obtain ⟨k, hk⟩ := D.even_card_cutBoundary U
  suffices (D.cutBoundary U).card ≠ 0 by omega
  intro hzero
  rw [Finset.card_eq_zero] at hzero
  have hclosed (h : Fin (4 * n)) :
      (D.crossingIndex h ∈ U) ↔ (D.crossingIndex (D.edgePair.val h) ∈ U) := by
    refine ⟨fun hu ↦ by_contra fun hnu ↦ ?_, fun hu ↦ by_contra fun hnu ↦ ?_⟩
    · exact Finset.notMem_empty h (hzero ▸ D.mem_cutBoundary.mpr ⟨hu, hnu⟩)
    · have hu' : D.edgePair.val h ∈ D.cutBoundary U :=
        D.mem_cutBoundary.mpr ⟨hu, by simpa using hnu⟩
      exact Finset.notMem_empty _ (hzero ▸ hu')
  let f : Fin (4 * n) → Bool := fun h ↦ decide (D.crossingIndex h ∈ U)
  have hinv (g : Perm (Fin (4 * n))) (hg : g ∈ D.toPermutationTriple.monodromyGroup)
      (x : Fin (4 * n)) : f (g x) = f x := by
    refine D.toPermutationTriple.apply_eq_of_mem_monodromyGroup (f := f) ?_ ?_ hg x
    · intro y; simp [f]
    · intro y; simp [f, ← hclosed y]
  obtain ⟨u, hu⟩ := hU
  obtain ⟨v, hv⟩ : ∃ v : Fin n, v ∉ U := by
    by_contra! hall
    exact hU' (Finset.eq_univ_of_forall hall)
  obtain ⟨g, hg⟩ := hconn.isPretransitive.exists_smul_eq (D.crossing u 0) (D.crossing v 0)
  have heq := hinv g.val g.property (D.crossing u 0)
  have hg' : g.val (D.crossing u 0) = D.crossing v 0 := hg
  rw [hg'] at heq
  simp [f, hu, hv] at heq

/-- **Bridgelessness of four-regular diagram shadows**: deleting any single edge
`{r, D.edgePair.val r}` from a connected diagram code `D` leaves a pretransitive half-edge action
under `D.crossingRotation` and `D.edgePair.val * Equiv.swap r (D.edgePair.val r)`. -/
theorem isPretransitive_deleteEdge {D : PDCode n} (hconn : D.toPermutationTriple.IsConnected)
    (r : Fin (4 * n)) :
    MulAction.IsPretransitive
      (Subgroup.closure {D.crossingRotation, D.edgePair.val * Equiv.swap r (D.edgePair.val r)})
      (Fin (4 * n)) := by
  classical
  set α' : Perm (Fin (4 * n)) := D.edgePair.val * Equiv.swap r (D.edgePair.val r)
  set H := Subgroup.closure ({D.crossingRotation, α'} : Set (Perm (Fin (4 * n))))
  refine ⟨fun x y ↦ ?_⟩
  let O : Finset (Fin (4 * n)) := ({D.crossingRotation, α'} : Finset _).orbitFinset x
  have hO_mem (z : Fin (4 * n)) : z ∈ O ↔ z ∈ MulAction.orbit H x := by
    rw [← Finset.mem_coe, Finset.coe_orbitFinset, Finset.coe_pair]
  let U : Finset (Fin n) := O.image D.crossingIndex
  have hrot_mem : D.crossingRotation ∈ H := Subgroup.subset_closure (by simp)
  have hα'_mem : α' ∈ H := Subgroup.subset_closure (by simp)
  have hO_iff (z : Fin (4 * n)) : z ∈ O ↔ D.crossingIndex z ∈ U := by
    refine ⟨fun hz ↦ Finset.mem_image_of_mem _ hz, ?_⟩
    simp only [U, Finset.mem_image]
    rintro ⟨w, hw, hwz⟩
    obtain ⟨k, hk⟩ := (D.crossingIndex_eq_iff_sameCycle_crossingRotation w z).mp hwz
    rw [hO_mem] at hw ⊢
    obtain ⟨g, rfl⟩ := hw
    exact ⟨⟨D.crossingRotation ^ k, zpow_mem hrot_mem k⟩ * g, hk⟩
  have hsub : D.cutBoundary U ⊆ {r, D.edgePair.val r} := by
    intro h hh
    rw [mem_cutBoundary, ← hO_iff, ← hO_iff] at hh
    by_contra hnr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnr
    have hα'h : α' h = D.edgePair.val h := by
      simp [α', Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnr.1 hnr.2]
    apply hh.2
    rw [← hα'h, hO_mem]
    obtain ⟨g, rfl⟩ := (hO_mem h).mp hh.1
    exact ⟨⟨α', hα'_mem⟩ * g, rfl⟩
  have hle_one : (D.cutBoundary U).card ≤ 1 := by
    by_cases hr : r ∈ D.cutBoundary U
    · have hnr' : D.edgePair.val r ∉ D.cutBoundary U := by
        rw [mem_cutBoundary] at hr ⊢
        exact fun hcon ↦ hr.2 hcon.1
      have hsub' : D.cutBoundary U ⊆ {r} := fun z hz ↦ by
        rcases Finset.mem_insert.mp (hsub hz) with rfl | hzr
        · exact Finset.mem_singleton_self _
        · exact absurd (Finset.mem_singleton.mp hzr ▸ hz) hnr'
      exact (Finset.card_le_card hsub').trans (by simp)
    · have hsub' : D.cutBoundary U ⊆ {D.edgePair.val r} := fun z hz ↦ by
        rcases Finset.mem_insert.mp (hsub hz) with rfl | hzr
        · exact absurd hz hr
        · exact hzr
      exact (Finset.card_le_card hsub').trans (by simp)
  obtain ⟨k, hk⟩ := D.even_card_cutBoundary U
  have hcard0 : (D.cutBoundary U).card = 0 := by omega
  have hU_ne : U.Nonempty := ⟨D.crossingIndex x, Finset.mem_image_of_mem _
    ((hO_mem x).mpr (MulAction.mem_orbit_self x))⟩
  have hU_univ : U = Finset.univ := by
    by_contra hne
    have := D.two_le_card_cutBoundary hconn hU_ne hne
    omega
  have hy : y ∈ O := (hO_iff y).mpr (hU_univ ▸ Finset.mem_univ _)
  exact (hO_mem y).mp hy

/-- In a planar connected diagram code, the two half-edges `r` and `D.edgePair.val r` of any arc
lie in distinct cycles of `D.facePerm` (distinct faces on opposite sides of the arc). -/
theorem not_sameCycle_facePerm_edgePair_of_isPlanar {D : PDCode n}
    (hconn : D.toPermutationTriple.IsConnected) (hplan : D.IsPlanar) (r : Fin (4 * n)) :
    ¬ D.facePerm.SameCycle r (D.edgePair.val r) := by
  classical
  intro hsame
  let _ : Nonempty (Fin (4 * n)) := ⟨r⟩
  set s := Equiv.swap r (D.edgePair.val r)
  set α' : Perm (Fin (4 * n)) := D.edgePair.val * s
  have hsα : s * D.edgePair.val = α' := by
    ext x
    by_cases hxr : x = r
    · subst hxr; simp [s, α', Perm.mul_apply]
    by_cases hxe : x = D.edgePair.val r
    · subst hxe; simp [s, α', Perm.mul_apply]
    have h1 : D.edgePair.val x ≠ r := fun h ↦ hxe (by rw [← h, D.edgePair.apply_apply])
    have h2 : D.edgePair.val x ≠ D.edgePair.val r := fun h ↦ hxr (D.edgePair.val.injective h)
    simp [s, α', Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hxr, hxe, h1, h2]
  have hr_ne : r ≠ D.edgePair.val r := (D.edgePair.apply_ne r).symm
  have horb_α' : orbitCount α' = 2 * n + 1 := by
    rw [← hsα, orbitCount_swap_mul_of_sameCycle hr_ne ⟨1, rfl⟩, D.orbitCount_edgePair]
  have horb_f' : orbitCount (α' * D.crossingRotation) = n + 3 := by
    have hmul : α' * D.crossingRotation = s * D.facePerm := by
      rw [← hsα, mul_assoc, ← facePerm_def]
    rw [hmul, orbitCount_swap_mul_of_sameCycle hr_ne hsame, ← faceCount_def,
      isPlanar_iff_faceCount_eq_of_isConnected hconn |>.mp hplan]
  have hpre : MulAction.IsPretransitive
      (Subgroup.closure {D.crossingRotation, α'}) (Fin (4 * n)) :=
    D.isPretransitive_deleteEdge hconn r
  have hq : Nat.card (MulAction.orbitRel.Quotient
      (Subgroup.closure {D.crossingRotation, α'}) (Fin (4 * n))) = 1 :=
    TauCeti.MulAction.card_orbitRelQuotient_eq_one
  have hbound := D.crossingRotation.orbitCount_add_orbitCount_add_orbitCount_mul_le α'
  rw [D.orbitCount_crossingRotation, horb_α', horb_f', hq, Nat.card_eq_fintype_card,
    Fintype.card_fin] at hbound
  omega

/-- In a planar connected diagram code, the two ends `r` and `D.edgePair.val r` of any arc bound
distinct faces. -/
theorem face_ne_face_edgePair_of_isPlanar {D : PDCode n}
    (hconn : D.toPermutationTriple.IsConnected) (hplan : D.IsPlanar) (r : Fin (4 * n)) :
    D.face r ≠ D.face (D.edgePair.val r) := by
  rw [ne_eq, D.face_eq_face_iff]
  exact D.not_sameCycle_facePerm_edgePair_of_isPlanar hconn hplan r

/-- **Opened-tangle cut equivalence**: for any crossing subset `U` and root `r`, `U` has at least
`3` internal cut-boundary half-edges outside `{r, D.edgePair.val r}` iff `U` has at least `4`
total cut-boundary half-edges in `D`. -/
theorem three_le_card_internalCutBoundary_iff (D : PDCode n) (r : Fin (4 * n))
    (U : Finset (Fin n)) :
    3 ≤ (D.internalCutBoundary r U).card ↔ 4 ≤ (D.cutBoundary U).card := by
  obtain ⟨k, hk⟩ := D.even_card_cutBoundary U
  have hsub : D.internalCutBoundary r U = ((D.cutBoundary U).erase r).erase (D.edgePair.val r) := by
    ext h
    simp only [mem_internalCutBoundary, Finset.mem_erase]
    tauto
  have hle : (D.internalCutBoundary r U).card ≤ (D.cutBoundary U).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hge : (D.cutBoundary U).card ≤ (D.internalCutBoundary r U).card + 1 := by
    rw [hsub]
    by_cases hr : r ∈ D.cutBoundary U
    · have hnr' : D.edgePair.val r ∉ (D.cutBoundary U).erase r := by
        rw [Finset.mem_erase, mem_cutBoundary]
        rw [mem_cutBoundary] at hr
        exact fun hcon ↦ hr.2 hcon.2.1
      rw [Finset.erase_eq_of_notMem hnr', Finset.card_erase_of_mem hr]
      omega
    · rw [Finset.erase_eq_of_notMem hr]
      have hadd := Finset.card_erase_add_one (s := D.cutBoundary U) (a := D.edgePair.val r)
      by_cases hmem : D.edgePair.val r ∈ D.cutBoundary U
      · have := hadd hmem; omega
      · rw [Finset.erase_eq_of_notMem hmem]; omega
  omega

end CutsAndBridgeless

section CrossingGraphAndReduced

variable {n : ℕ}

/-- The underlying simple crossing graph of `D : PDCode n` on vertex set `Fin n`: two distinct
crossings `u ≠ w` are adjacent when an arc of `D` joins a half-edge at `u` to a half-edge at `w`. -/
def crossingGraph (D : PDCode n) : SimpleGraph (Fin n) where
  Adj u w := u ≠ w ∧ ∃ h : Fin (4 * n), D.crossingIndex h = u ∧
    D.crossingIndex (D.edgePair.val h) = w
  symm := ⟨fun _ _ ⟨hne, h, hu, hw⟩ ↦ ⟨hne.symm, D.edgePair.val h, hw, by simp [hu]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization in `D.crossingGraph`. -/
@[simp, grind =]
theorem crossingGraph_adj {D : PDCode n} {u w : Fin n} :
    D.crossingGraph.Adj u w ↔
      u ≠ w ∧ ∃ h : Fin (4 * n), D.crossingIndex h = u ∧
        D.crossingIndex (D.edgePair.val h) = w := Iff.rfl

instance instDecidableRelCrossingGraphAdj (D : PDCode n) : DecidableRel D.crossingGraph.Adj :=
  fun u w ↦ inferInstanceAs (Decidable (u ≠ w ∧ ∃ h : Fin (4 * n),
    D.crossingIndex h = u ∧ D.crossingIndex (D.edgePair.val h) = w))

/-- A diagram code is **loopless** when no arc joins two slots of the same crossing. -/
def IsLoopless (D : PDCode n) : Prop :=
  ∀ h : Fin (4 * n), D.crossingIndex h ≠ D.crossingIndex (D.edgePair.val h)

/-- Definitional unfolding of `TauCeti.PDCode.IsLoopless`. -/
theorem isLoopless_def (D : PDCode n) :
    D.IsLoopless = ∀ h : Fin (4 * n), D.crossingIndex h ≠ D.crossingIndex (D.edgePair.val h) :=
  (rfl)

/-- Pointwise characterization of `D.IsLoopless`. -/
@[grind =]
theorem isLoopless_iff {D : PDCode n} :
    D.IsLoopless ↔ ∀ h : Fin (4 * n), D.crossingIndex h ≠ D.crossingIndex (D.edgePair.val h) :=
  Iff.rfl

instance instDecidableIsLoopless (D : PDCode n) : Decidable D.IsLoopless :=
  inferInstanceAs (Decidable (∀ h : Fin (4 * n),
    D.crossingIndex h ≠ D.crossingIndex (D.edgePair.val h)))

/-- `D.IsReduced` is equivalent to `D.face (D.crossing i s) ≠ D.face (D.crossing i (s + 2))` for
every crossing `i` and slot `s : Fin 4`. -/
theorem isReduced_iff_forall_slot (D : PDCode n) :
    D.IsReduced ↔ ∀ (i : Fin n) (s : Fin 4),
      D.face (D.crossing i s) ≠ D.face (D.crossing i (s + 2)) := by
  rw [isReduced_iff]
  refine ⟨fun h i s ↦ ?_, fun h i hc ↦ ?_⟩
  · have hi := h i
    rw [isNugatoryCrossing_iff, not_or] at hi
    fin_cases s
    · exact hi.1
    · exact hi.2
    · exact Ne.symm hi.1
    · exact Ne.symm hi.2
  · rcases isNugatoryCrossing_iff.mp hc with h0 | h1
    · exact h i 0 h0
    · exact h i 1 h1

/-- Every reduced `1`-crossing-component diagram code is loopless. -/
theorem IsReduced.isLoopless {D : PDCode n} (hc : D.crossingComponentCount = 1)
    (hred : D.IsReduced) : D.IsLoopless := by
  intro h heq
  set i := D.crossingIndex h
  set t₁ := D.slotIndex h
  set t₂ := D.slotIndex (D.edgePair.val h)
  have ht₁ : D.crossing i t₁ = h := D.crossing_crossingIndex_slotIndex h
  have ht₂ : D.crossing i t₂ = D.edgePair.val h := by
    rw [show i = D.crossingIndex (D.edgePair.val h) from heq]
    exact D.crossing_crossingIndex_slotIndex _
  have hne : t₁ ≠ t₂ := fun ht ↦ D.edgePair.apply_ne h (by rw [← ht₂, ← ht, ht₁])
  have hno_opp : t₂ ≠ t₁ + 2 := by
    intro hopp
    have hep : D.edgePair.val h = D.crossingTurn h := by
      rw [← ht₂, hopp, ← ht₁, crossingTurn_apply_crossing]
    have hfix1 : D.componentPerm h = h := by
      rw [componentPerm_def, Perm.mul_apply, hep, ← ht₁, crossingTurn_apply_crossing,
        crossingTurn_apply_crossing]
      congr 1
      exact (show ∀ s : Fin 4, s + 2 + 2 = s by decide) t₁
    have hfix2 : D.componentPerm (D.edgePair.val h) = D.edgePair.val h := by
      rw [componentPerm_def, Perm.mul_apply, D.edgePair.apply_apply, hep]
    let y := D.crossing i (t₁ + 1)
    rcases D.sameCycle_componentPerm_or_edgePair hc y h with hy1 | hy2
    · have hyx : y = h := (hy1.symm.eq_of_left hfix1).symm
      have hcon : t₁ + 1 = t₁ := (D.crossing_eq_crossing_iff.mp (hyx.trans ht₁.symm)).2
      exact (show ∀ s : Fin 4, s + 1 ≠ s by decide) t₁ hcon
    · have hyx : y = D.edgePair.val h := (hy2.symm.eq_of_left hfix2).symm
      have hcon : t₁ + 1 = t₁ + 2 :=
        (D.crossing_eq_crossing_iff.mp (hyx.trans (ht₂.symm.trans (by rw [hopp])))).2
      exact (show ∀ s : Fin 4, s + 1 ≠ s + 2 by decide) t₁ hcon
  have hadj : ∀ a b : Fin 4, a ≠ b → b ≠ a + 2 → b = a + 1 ∨ b = a + 3 := by decide
  rcases hadj t₁ t₂ hne hno_opp with h1 | h3
  · apply D.isReduced_iff_forall_slot.mp hred i (t₁ + 3)
    rw [D.face_eq_face_iff]
    refine ⟨1, ?_⟩
    have hs1 : t₁ + 3 + 1 = t₁ := (show ∀ s : Fin 4, s + 3 + 1 = s by decide) t₁
    have hs2 : t₁ + 3 + 2 = t₁ + 1 := (show ∀ s : Fin 4, s + 3 + 2 = s + 1 by decide) t₁
    rw [zpow_one, facePerm_def, Perm.mul_apply, crossingRotation_apply_crossing, hs1, ht₁,
      ← ht₂, h1, hs2]
  · apply D.isReduced_iff_forall_slot.mp hred i (t₁ + 2)
    rw [D.face_eq_face_iff]
    refine ⟨1, ?_⟩
    have hs1 : t₁ + 2 + 1 = t₁ + 3 := (show ∀ s : Fin 4, s + 2 + 1 = s + 3 by decide) t₁
    have hs2 : t₁ + 2 + 2 = t₁ := (show ∀ s : Fin 4, s + 2 + 2 = s by decide) t₁
    rw [zpow_one, facePerm_def, Perm.mul_apply, crossingRotation_apply_crossing, hs1, ← h3, ht₂,
      D.edgePair.apply_apply, ← ht₁, hs2]

/-- No `1`-crossing diagram code with `1` crossing component is reduced. -/
theorem not_isReduced_of_one (D : PDCode 1) (hc : D.crossingComponentCount = 1) :
    ¬ D.IsReduced := fun hred ↦
  hred.isLoopless hc (0 : Fin (4 * 1)) (Subsingleton.elim _ _)

/-- No planar `2`-crossing diagram code with `1` crossing component is loopless. -/
theorem not_isLoopless_of_two {D : PDCode 2} (hplan : D.IsPlanar)
    (hc : D.crossingComponentCount = 1) : ¬ D.IsLoopless := by
  intro hloop
  have hconn := D.isConnected_toPermutationTriple_of_crossingComponentCount_eq_one hc
  have hfc : D.faceCount = 4 := by
    simpa using (isPlanar_iff_faceCount_eq_of_isConnected hconn).mp hplan
  have hfp_ne (x : Fin (4 * 2)) : D.facePerm x ≠ x := fun hx ↦ by
    have := hloop (D.crossingRotation x)
    rw [D.crossingIndex_crossingRotation, ← facePerm_apply, hx] at this
    exact this rfl
  have hsq (x₀ : Fin (4 * 2)) : D.facePerm (D.facePerm x₀) = x₀ := by
    classical
    by_contra hne2
    let Q := Quotient (SameCycle.setoid D.facePerm)
    let _ : Fintype Q := @Quotient.fintype _ _ (SameCycle.setoid D.facePerm)
      (inferInstanceAs (DecidableRel D.facePerm.SameCycle))
    have hcard_Q : Fintype.card Q = 4 := by
      rwa [← Nat.card_eq_fintype_card, ← orbitCount_def, ← faceCount_def]
    let q : Fin (4 * 2) → Q := Quotient.mk _
    let fib : Q → Finset (Fin (4 * 2)) := fun f ↦ Finset.univ.filter (fun x ↦ q x = f)
    have hsum : ∑ f : Q, (fib f).card = 8 := by
      have := Finset.card_eq_sum_card_fiberwise
        (f := q) (s := (Finset.univ : Finset (Fin (4 * 2)))) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)
      simpa [fib] using this.symm
    have hge2 (f : Q) : 2 ≤ (fib f).card := by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep f
      have hfx : q (D.facePerm x) = q x := Quotient.sound ⟨-1, by simp⟩
      have hsub : ({x, D.facePerm x} : Finset (Fin (4 * 2))) ⊆ fib (q x) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [fib, hfx]
      exact (Finset.card_pair (hfp_ne x).symm).symm.le.trans (Finset.card_le_card hsub)
    let f₀ : Q := q x₀
    have hge3 : 3 ≤ (fib f₀).card := by
      have h1 : q (D.facePerm x₀) = f₀ := Quotient.sound ⟨-1, by simp⟩
      have h2 : q (D.facePerm (D.facePerm x₀)) = f₀ := Quotient.sound ⟨-2, by simp [zpow_neg, sq]⟩
      have hsub : ({x₀, D.facePerm x₀, D.facePerm (D.facePerm x₀)} : Finset _) ⊆ fib f₀ := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> simp [fib, f₀, h1, h2]
      have hcard3 : ({x₀, D.facePerm x₀, D.facePerm (D.facePerm x₀)} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · exact fun h ↦ hfp_ne (D.facePerm x₀) h.symm
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨(hfp_ne x₀).symm, Ne.symm hne2⟩
      exact hcard3.symm.le.trans (Finset.card_le_card hsub)
    have hsplit : (fib f₀).card + ∑ f ∈ Finset.univ.erase f₀, (fib f).card = 8 := by
      rw [Finset.add_sum_erase Finset.univ (fun f ↦ (fib f).card) (Finset.mem_univ f₀)]
      exact hsum
    have herase : 6 ≤ ∑ f ∈ Finset.univ.erase f₀, (fib f).card := by
      have hns := Finset.card_nsmul_le_sum (Finset.univ.erase f₀) (fun f ↦ (fib f).card) 2
        (fun f _ ↦ hge2 f)
      have hce : (Finset.univ.erase f₀).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_Q]
      rw [hce] at hns
      exact hns
    exact absurd (Nat.add_le_add hge3 herase) (by rw [hsplit]; decide)
  have hcomm_rot (x : Fin (4 * 2)) :
      D.edgePair.val (D.crossingRotation x) = D.crossingRotation⁻¹ (D.edgePair.val x) := by
    have := congrArg D.edgePair.val (hsq x)
    simp only [facePerm_def, Perm.mul_apply, D.edgePair.apply_apply] at this
    exact D.crossingRotation.injective (by simpa using this)
  have hrot4 (z : Fin (4 * 2)) :
      D.crossingRotation (D.crossingRotation (D.crossingRotation (D.crossingRotation z))) = z := by
    conv_lhs => rw [← D.crossing_crossingIndex_slotIndex z]
    conv_rhs => rw [← D.crossing_crossingIndex_slotIndex z]
    simp only [crossingRotation_apply_crossing]
    congr 1
    exact (show ∀ s : Fin 4, s + 1 + 1 + 1 + 1 = s by decide) _
  have hturn2 (z : Fin (4 * 2)) : D.crossingTurn (D.crossingTurn z) = z := by
    rw [← D.crossingRotation_sq, sq, Perm.mul_apply, Perm.mul_apply, hrot4]
  have hrot_inv_sq (x : Fin (4 * 2)) :
      D.crossingRotation⁻¹ (D.crossingRotation⁻¹ x) = D.crossingTurn x := by
    set z := D.crossingRotation⁻¹ (D.crossingRotation⁻¹ x)
    have hz : D.crossingRotation (D.crossingRotation z) = x := by simp [z]
    rw [← D.crossingRotation_sq, sq, Perm.mul_apply, ← hz, hrot4]
  have hcomm_turn (x : Fin (4 * 2)) :
      D.edgePair.val (D.crossingTurn x) = D.crossingTurn (D.edgePair.val x) := by
    have h1 : D.crossingTurn x = D.crossingRotation (D.crossingRotation x) := by
      rw [← D.crossingRotation_sq, sq, Perm.mul_apply]
    rw [h1, hcomm_rot, hcomm_rot, hrot_inv_sq]
  have hcomp_sq : D.componentPerm ^ 2 = 1 := by
    ext x
    rw [sq, componentPerm_def, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, hcomm_turn,
      D.edgePair.apply_apply, hturn2, Perm.one_apply]
  have hord : orderOf D.componentPerm ≤ 2 :=
    Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one hcomp_sq)
  have hle := D.componentPerm.card_le_orderOf_mul_orbitCount
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, D.crossingComponentCount_eq_one_iff.mp hc] at hle
  have h4 : orderOf D.componentPerm * 2 ≤ 2 * 2 := Nat.mul_le_mul_right 2 hord
  exact absurd (hle.trans h4) (by decide)

/-- No planar `2`-crossing diagram code with `1` crossing component is reduced. -/
theorem not_isReduced_of_two {D : PDCode 2} (hplan : D.IsPlanar)
    (hc : D.crossingComponentCount = 1) : ¬ D.IsReduced := fun hred ↦
  not_isLoopless_of_two hplan hc (hred.isLoopless hc)

/-- Every reduced planar diagram code with `1` crossing component has at least `3` crossings. -/
theorem three_le_of_isReduced {D : PDCode n} (hplan : D.IsPlanar)
    (hc : D.crossingComponentCount = 1) (hred : D.IsReduced) : 3 ≤ n := by
  have hpos := D.pos_of_crossingComponentCount_eq_one hc
  by_contra! hlt
  interval_cases n
  · exact not_isReduced_of_one D hc hred
  · exact not_isReduced_of_two hplan hc hred

/-- **Graph-theoretic characterization of reducedness**: on a
planar diagram code `D` with `1` crossing component, `D.IsReduced` holds iff `D` has no self-loops,
`3 ≤ n`, and deleting any single crossing `v` leaves `D.crossingGraph` connected. -/
theorem isReduced_iff_isLoopless_and_twoConnected {D : PDCode n} (hplan : D.IsPlanar)
    (hc : D.crossingComponentCount = 1) :
    D.IsReduced ↔
      D.IsLoopless ∧ 3 ≤ n ∧
        ∀ v : Fin n, (D.crossingGraph.induce {w : Fin n | w ≠ v}).Connected := by
  classical
  have hconn := D.isConnected_toPermutationTriple_of_crossingComponentCount_eq_one hc
  constructor
  · intro hred
    have hloop := hred.isLoopless hc
    have hn3 := D.three_le_of_isReduced hplan hc hred
    refine ⟨hloop, hn3, fun v ↦ ?_⟩
    let W : Set (Fin n) := {w : Fin n | w ≠ v}
    let Gv := D.crossingGraph.induce W
    obtain ⟨w₁, hw₁⟩ : ∃ w : Fin n, w ≠ v := by
      by_cases h0 : (⟨0, by omega⟩ : Fin n) = v
      · exact ⟨⟨1, by omega⟩, fun h1 ↦ by have := h0.trans h1.symm; simp [Fin.ext_iff] at this⟩
      · exact ⟨⟨0, by omega⟩, h0⟩
    let u₀ : W := ⟨w₁, hw₁⟩
    let _ : Nonempty W := ⟨u₀⟩
    by_contra hnot_conn
    have hnot_pre : ¬ Gv.Preconnected := fun hpre ↦ hnot_conn ⟨hpre⟩
    obtain ⟨x₀, y₀, hnot_reach⟩ : ∃ x₀ y₀ : W, ¬ Gv.Reachable x₀ y₀ := by
      by_contra! hall; exact hnot_pre hall
    let A : Finset (Fin n) :=
      Finset.univ.filter fun w ↦ ∃ hw : w ≠ v, Gv.Reachable x₀ ⟨w, hw⟩
    let B : Finset (Fin n) := (Finset.univ.erase v) \ A
    have hxA : x₀.val ∈ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x₀.property, .refl _⟩
    have hyB : y₀.val ∈ B := by
      simp only [B, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, A,
        Finset.mem_filter]
      exact ⟨y₀.property, fun ⟨_, _, hr⟩ ↦ hnot_reach hr⟩
    have hvA : v ∉ A := by simp [A]
    have hvB : v ∉ B := by simp [B]
    have hAB_no_edge {h : Fin (4 * n)} (hhA : D.crossingIndex h ∈ A) :
        D.crossingIndex (D.edgePair.val h) ∉ B := by
      intro hhB
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hhA
      obtain ⟨hw1, hr1⟩ := hhA
      have hw2 : D.crossingIndex (D.edgePair.val h) ≠ v :=
        (Finset.mem_erase.mp (Finset.sdiff_subset hhB)).1
      have hne_uw : D.crossingIndex h ≠ D.crossingIndex (D.edgePair.val h) := hloop h
      have hadj : Gv.Adj ⟨D.crossingIndex h, hw1⟩ ⟨D.crossingIndex (D.edgePair.val h), hw2⟩ :=
        ⟨hne_uw, h, rfl, rfl⟩
      have hr2 : Gv.Reachable x₀ ⟨D.crossingIndex (D.edgePair.val h), hw2⟩ :=
        hr1.trans hadj.reachable
      have : D.crossingIndex (D.edgePair.val h) ∈ A := by
        simp [A, hw2, hr2]
      exact (Finset.mem_sdiff.mp hhB).2 this
    have hcbA_to_v {h : Fin (4 * n)} (hh : h ∈ D.cutBoundary A) :
        D.edgePair.val h ∈ D.halfEdgesOf {v} := by
      rw [mem_cutBoundary] at hh
      rw [mem_halfEdgesOf, Finset.mem_singleton]
      by_contra hnv
      have hmemB : D.crossingIndex (D.edgePair.val h) ∈ B := by
        simp [B, hnv, hh.2]
      exact hAB_no_edge hh.1 hmemB
    have hcbB_to_v {h : Fin (4 * n)} (hh : h ∈ D.cutBoundary B) :
        D.edgePair.val h ∈ D.halfEdgesOf {v} := by
      rw [mem_cutBoundary] at hh
      rw [mem_halfEdgesOf, Finset.mem_singleton]
      by_contra hnv
      have hmemA : D.crossingIndex (D.edgePair.val h) ∈ A := by
        by_contra hnA
        exact hh.2 (by simp [B, hnv, hnA])
      exact hAB_no_edge (h := D.edgePair.val h) hmemA (by simpa using hh.1)
    let QA : Finset (Fin (4 * n)) := (D.cutBoundary A).image D.edgePair.val
    let QB : Finset (Fin (4 * n)) := (D.cutBoundary B).image D.edgePair.val
    have hQA_sub : QA ⊆ D.halfEdgesOf {v} := by
      intro z hz; obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hz; exact hcbA_to_v hh
    have hQB_sub : QB ⊆ D.halfEdgesOf {v} := by
      intro z hz; obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hz; exact hcbB_to_v hh
    have hdisj : Disjoint QA QB := by
      rw [Finset.disjoint_left]
      intro z hzA hzB
      obtain ⟨h1, hh1, rfl⟩ := Finset.mem_image.mp hzA
      obtain ⟨h2, hh2, heq⟩ := Finset.mem_image.mp hzB
      obtain rfl := D.edgePair.val.injective heq
      exact (Finset.mem_sdiff.mp (D.mem_cutBoundary.mp hh2).1).2 (D.mem_cutBoundary.mp hh1).1
    have hAu : A ≠ Finset.univ := fun hu ↦ hvA (hu ▸ Finset.mem_univ v)
    have hBu : B ≠ Finset.univ := fun hu ↦ hvB (hu ▸ Finset.mem_univ v)
    have h2A : 2 ≤ QA.card := by
      rw [Finset.card_image_of_injective _ D.edgePair.val.injective]
      exact D.two_le_card_cutBoundary hconn ⟨x₀.val, hxA⟩ hAu
    have h2B : 2 ≤ QB.card := by
      rw [Finset.card_image_of_injective _ D.edgePair.val.injective]
      exact D.two_le_card_cutBoundary hconn ⟨y₀.val, hyB⟩ hBu
    have hcard_v : (D.halfEdgesOf {v}).card = 4 := by simp
    have hQA_QB_le : (QA ∪ QB).card ≤ 4 :=
      (Finset.card_le_card (Finset.union_subset hQA_sub hQB_sub)).trans_eq hcard_v
    have hcard_QA : QA.card = 2 := by
      have := Finset.card_union_of_disjoint hdisj
      omega
    have hQA_iff (z : Fin (4 * n)) :
        z ∈ QA ↔ D.crossingIndex z = v ∧ D.crossingIndex (D.edgePair.val z) ∈ A := by
      refine ⟨fun hz ↦ ?_, fun ⟨hzv, hzA⟩ ↦ ?_⟩
      · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hz
        refine ⟨Finset.mem_singleton.mp (D.mem_halfEdgesOf.mp (hcbA_to_v hh)), ?_⟩
        simpa using (D.mem_cutBoundary.mp hh).1
      · refine Finset.mem_image.mpr ⟨D.edgePair.val z, ?_, D.edgePair.apply_apply z⟩
        rw [mem_cutBoundary, D.edgePair.apply_apply]
        exact ⟨hzA, hzv.symm ▸ hvA⟩
    let HA : Finset (Fin (4 * n)) := D.halfEdgesOf A ∪ QA
    have hHA_edge (z : Fin (4 * n)) : D.edgePair.val z ∈ HA ↔ z ∈ HA := by
      have hfwd (w : Fin (4 * n)) (hw : w ∈ HA) : D.edgePair.val w ∈ HA := by
        simp only [HA, Finset.mem_union, mem_halfEdgesOf] at hw ⊢
        rcases hw with hwA | hwQ
        · by_cases hw' : D.crossingIndex (D.edgePair.val w) ∈ A
          · exact Or.inl hw'
          · right
            have hwcb : w ∈ D.cutBoundary A := D.mem_cutBoundary.mpr ⟨hwA, hw'⟩
            exact Finset.mem_image_of_mem _ hwcb
        · exact Or.inl ((hQA_iff w).mp hwQ).2
      exact ⟨fun h ↦ by simpa using hfwd _ h, hfwd z⟩
    let S : Finset (Fin 4) := Finset.univ.filter fun s ↦ D.crossing v s ∈ QA
    have hS_card : S.card = 2 := by
      have heq_QA : QA = S.image (D.crossing v) := by
        ext z
        simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hz ↦ ⟨D.slotIndex z, ?_, ?_⟩, ?_⟩
        · rwa [← ((hQA_iff z).mp hz).1, D.crossing_crossingIndex_slotIndex]
        · rw [← ((hQA_iff z).mp hz).1, D.crossing_crossingIndex_slotIndex]
        · rintro ⟨s, hs, rfl⟩; exact hs
      rw [heq_QA, Finset.card_image_of_injective _
        (fun s₁ s₂ hs ↦ (D.crossing_eq_crossing_iff.mp hs).2)] at hcard_QA
      exact hcard_QA
    by_cases hopp : ∀ s ∈ S, s + 2 ∈ S
    · have hHA_turn_fwd (z : Fin (4 * n)) (hz : z ∈ HA) : D.crossingTurn z ∈ HA := by
        simp only [HA, Finset.mem_union, mem_halfEdgesOf] at hz ⊢
        rcases hz with hzA | hzQ
        · exact Or.inl (by simpa using hzA)
        · right
          have hzv : D.crossingIndex z = v := ((hQA_iff z).mp hzQ).1
          have hzs : D.slotIndex z ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            rwa [← hzv, D.crossing_crossingIndex_slotIndex]
          have hzs2 : D.slotIndex z + 2 ∈ S := hopp _ hzs
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hzs2
          have heq_t : D.crossingTurn z = D.crossing v (D.slotIndex z + 2) := by
            conv_lhs => rw [← D.crossing_crossingIndex_slotIndex z, hzv]
            rw [crossingTurn_apply_crossing]
          rwa [heq_t]
      have hHA_comp (z : Fin (4 * n)) : D.componentPerm z ∈ HA ↔ z ∈ HA := by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rw [componentPerm_def, Perm.mul_apply] at h
          exact (hHA_edge z).mp (by simpa using hHA_turn_fwd _ h)
        · rw [componentPerm_def, Perm.mul_apply]
          exact hHA_turn_fwd _ ((hHA_edge z).mpr h)
      have hHA_same {u w : Fin (4 * n)} (huw : D.componentPerm.SameCycle u w) :
          (u ∈ HA) ↔ (w ∈ HA) := by
        have hbool := SameCycle.map_of_forall_sameCycle_apply (π := (1 : Perm Bool))
          (g := fun z ↦ decide (z ∈ HA)) (fun z ↦ by simp [← hHA_comp z]) huw
        simpa using hbool.eq_of_left rfl
      let zA := D.crossing x₀.val 0
      let zB := D.crossing y₀.val 0
      have hzA : zA ∈ HA := Finset.mem_union_left _ (by simpa [zA] using hxA)
      have hzB : zB ∉ HA := by
        simp only [HA, Finset.mem_union, mem_halfEdgesOf, zB, crossingIndex_crossing, not_or]
        refine ⟨(Finset.mem_sdiff.mp hyB).2, fun hQ ↦ y₀.property ?_⟩
        simpa [zB] using ((hQA_iff zB).mp hQ).1
      rcases D.sameCycle_componentPerm_or_edgePair hc zB zA with h1 | h2
      · exact hzB ((hHA_same h1).mpr hzA)
      · exact hzB ((hHA_same h2).mpr ((hHA_edge zA).mpr hzA))
    · have hfin4 : ∀ T : Finset (Fin 4), T.card = 2 → ¬ (∀ s ∈ T, s + 2 ∈ T) →
          ∃ s₀ : Fin 4, (¬ (s₀ ∈ T ↔ s₀ + 2 ∈ T)) ∧
            ∀ t : Fin 4,
              ((if t = s₀ then s₀ + 2 else if t = s₀ + 2 then s₀ else t) + 1 ∈ T) ↔ t ∈ T := by
        decide
      obtain ⟨s₀, hs₀_diff, hs₀_inv⟩ := hfin4 S hS_card hopp
      set a := D.crossing v s₀
      set b := D.crossing v (s₀ + 2)
      set ρ' : Perm (Fin (4 * n)) := D.crossingRotation * Equiv.swap a b
      have hρ'_v (t : Fin 4) :
          ρ' (D.crossing v t) =
            D.crossing v ((if t = s₀ then s₀ + 2 else if t = s₀ + 2 then s₀ else t) + 1) := by
        have hsw : Equiv.swap a b (D.crossing v t) =
            D.crossing v (if t = s₀ then s₀ + 2 else if t = s₀ + 2 then s₀ else t) := by
          by_cases h1 : t = s₀
          · subst h1; simp [a, b]
          by_cases h2 : t = s₀ + 2
          · subst h2; simp [a, b, h1]
          have hna : D.crossing v t ≠ a := fun h ↦ h1 (D.crossing_eq_crossing_iff.mp h).2
          have hnb : D.crossing v t ≠ b := fun h ↦ h2 (D.crossing_eq_crossing_iff.mp h).2
          rw [ite_eq_right h1, ite_eq_right h2, Equiv.swap_apply_of_ne_of_ne hna hnb]
        rw [Perm.mul_apply, hsw, crossingRotation_apply_crossing]
      have hHA_ρ' (z : Fin (4 * n)) : ρ' z ∈ HA ↔ z ∈ HA := by
        by_cases hzv : D.crossingIndex z = v
        · conv_lhs => rw [← D.crossing_crossingIndex_slotIndex z, hzv]
          conv_rhs => rw [← D.crossing_crossingIndex_slotIndex z, hzv]
          rw [hρ'_v]
          have hmem (t : Fin 4) : D.crossing v t ∈ HA ↔ t ∈ S := by
            simp [HA, hvA, S]
          rw [hmem, hmem]
          exact hs₀_inv (D.slotIndex z)
        · have hna : z ≠ a := fun h ↦ hzv (by rw [h]; simp [a])
          have hnb : z ≠ b := fun h ↦ hzv (by rw [h]; simp [b])
          have hρz : ρ' z = D.crossingRotation z := by
            simp [ρ', Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hna hnb]
          rw [hρz]
          have hnQ1 : D.crossingRotation z ∉ QA := fun hQ ↦
            hzv (by simpa using ((hQA_iff _).mp hQ).1)
          have hnQ2 : z ∉ QA := fun hQ ↦ hzv ((hQA_iff z).mp hQ).1
          simp [HA, hnQ1, hnQ2]
      have hHA_f' (z : Fin (4 * n)) : (D.facePerm * Equiv.swap a b) z ∈ HA ↔ z ∈ HA := by
        have hmul : D.facePerm * Equiv.swap a b = D.edgePair.val * ρ' := by
          rw [facePerm_def, mul_assoc]
        rw [hmul, Perm.mul_apply, hHA_edge, hHA_ρ']
      have hHA_same {u w : Fin (4 * n)} (huw : (D.facePerm * Equiv.swap a b).SameCycle u w) :
          (u ∈ HA) ↔ (w ∈ HA) := by
        have hbool := SameCycle.map_of_forall_sameCycle_apply (π := (1 : Perm Bool))
          (g := fun z ↦ decide (z ∈ HA))
          (fun z ↦ sameCycle_one.mpr (decide_eq_decide.mpr (hHA_f' z).symm)) huw
        simpa using hbool.eq_of_left rfl
      have hface_same : D.facePerm.SameCycle a b := by
        by_contra hnot_same
        have hsc1 : (Equiv.swap a b * D.facePerm).SameCycle a b :=
          sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
            (D.facePerm.injective.mem_periodicPts b) hnot_same
        have hsc2 : (D.facePerm * Equiv.swap a b).SameCycle b a := by
          obtain ⟨k, hk⟩ := hsc1
          refine ⟨k, ?_⟩
          have hsemi : SemiconjBy (Equiv.swap a b)
              (D.facePerm * Equiv.swap a b) (Equiv.swap a b * D.facePerm) := by
            simp [SemiconjBy, mul_assoc]
          have hpow := congrArg (fun g : Perm (Fin (4 * n)) ↦ g b) (hsemi.zpow_right k)
          simp only [Perm.mul_apply, Equiv.swap_apply_right, hk] at hpow
          exact (Equiv.swap a b).injective (hpow.trans (Equiv.swap_apply_left a b).symm)
        have hab_HA : a ∈ HA ↔ b ∈ HA := (hHA_same hsc2).symm
        have haS : a ∈ HA ↔ s₀ ∈ S := by simp [a, HA, hvA, S]
        have hbS : b ∈ HA ↔ s₀ + 2 ∈ S := by simp [b, HA, hvA, S]
        exact hs₀_diff (haS.symm.trans (hab_HA.trans hbS))
      exact D.isReduced_iff_forall_slot.mp hred v s₀ (D.face_eq_face_iff.mpr hface_same)
  · rintro ⟨hloop, hn3, h2conn⟩
    rw [isReduced_iff]
    intro v hnug
    have hex : ∃ s : Fin 4, D.facePerm.SameCycle (D.crossing v s) (D.crossing v (s + 2)) := by
      rcases isNugatoryCrossing_iff.mp hnug with h0 | h1
      · exact ⟨0, D.face_eq_face_iff.mp h0⟩
      · exact ⟨1, D.face_eq_face_iff.mp h1⟩
    obtain ⟨s, hsame⟩ := hex
    set a := D.crossing v s
    set b := D.crossing v (s + 2)
    have hab : a ≠ b := fun h ↦ by
      have := (D.crossing_eq_crossing_iff.mp h).2
      revert this; fin_cases s <;> decide
    set ρ' : Perm (Fin (4 * n)) := D.crossingRotation * Equiv.swap a b
    set H' := Subgroup.closure ({ρ', D.edgePair.val} : Set (Perm (Fin (4 * n))))
    have hρ_same : D.crossingRotation.SameCycle a b :=
      ⟨2, by rw [zpow_ofNat, D.crossingRotation_sq]; exact D.crossingTurn_apply_crossing v s⟩
    have horb_ρ' : orbitCount ρ' = n + 1 := by
      rw [orbitCount_mul_swap_of_sameCycle hab hρ_same, D.orbitCount_crossingRotation]
    have horb_f' : orbitCount (D.edgePair.val * ρ') = n + 3 := by
      have hmul : D.edgePair.val * ρ' = D.facePerm * Equiv.swap a b := by
        rw [← mul_assoc, ← facePerm_def]
      rw [hmul, orbitCount_mul_swap_of_sameCycle hab hsame, ← faceCount_def,
        (isPlanar_iff_faceCount_eq_of_isConnected hconn).mp hplan]
    have hbound := ρ'.orbitCount_add_orbitCount_add_orbitCount_mul_le D.edgePair.val
    rw [horb_ρ', D.orbitCount_edgePair, horb_f', Nat.card_eq_fintype_card,
      Fintype.card_fin] at hbound
    let _ : Nonempty (Fin (4 * n)) := ⟨a⟩
    have hρ'_mem : ρ' ∈ H' := Subgroup.subset_closure (by simp)
    have hα_mem : D.edgePair.val ∈ H' := Subgroup.subset_closure (by simp)
    have hsame_cross {w : Fin n} (hw : w ≠ v) (t₁ t₂ : Fin 4) :
        D.crossing w t₂ ∈ MulAction.orbit H' (D.crossing w t₁) := by
      have hstep (k : ℕ) (t : Fin 4) :
          (ρ' ^ k) (D.crossing w t) = D.crossing w (t + Fin.ofNat 4 k) := by
        induction k generalizing t with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', Perm.mul_apply, ih]
          have hna : D.crossing w (t + Fin.ofNat 4 k) ≠ a := fun h ↦
            hw (D.crossing_eq_crossing_iff.mp h).1
          have hnb : D.crossing w (t + Fin.ofNat 4 k) ≠ b := fun h ↦
            hw (D.crossing_eq_crossing_iff.mp h).1
          rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hna hnb, crossingRotation_apply_crossing]
          congr 1
          have h1 : Fin.ofNat 4 (k + 1) = Fin.ofNat 4 k + 1 :=
            Fin.ext (by simp [Fin.ofNat, Fin.val_add, Nat.add_mod])
          rw [h1, add_assoc]
      refine ⟨⟨ρ' ^ (t₂ - t₁ : Fin 4).val, pow_mem hρ'_mem _⟩, ?_⟩
      have hsub : ∀ x y : Fin 4, x + Fin.ofNat 4 (y - x).val = y := by decide
      simpa [hsub] using hstep (t₂ - t₁ : Fin 4).val t₁
    have hreach_orb {w₁ w₂ : {w : Fin n | w ≠ v}}
        (hr : (D.crossingGraph.induce {w : Fin n | w ≠ v}).Reachable w₁ w₂) :
        D.crossing w₂.val 0 ∈ MulAction.orbit H' (D.crossing w₁.val 0) := by
      obtain ⟨p⟩ := hr
      induction p with
      | nil => exact MulAction.mem_orbit_self _
      | @cons u₁ u₂ u₃ hadj _ ih =>
        obtain ⟨_, h, hh1, hh2⟩ := hadj
        have h1 : h ∈ MulAction.orbit H' (D.crossing u₁.val 0) := by
          rw [← D.crossing_crossingIndex_slotIndex h, hh1]
          exact hsame_cross u₁.property 0 (D.slotIndex h)
        have h2 : D.edgePair.val h ∈ MulAction.orbit H' h :=
          ⟨⟨D.edgePair.val, hα_mem⟩, rfl⟩
        have h3 : D.crossing u₂.val 0 ∈ MulAction.orbit H' (D.edgePair.val h) := by
          rw [← D.crossing_crossingIndex_slotIndex (D.edgePair.val h), hh2]
          exact hsame_cross u₂.property (D.slotIndex (D.edgePair.val h)) 0
        exact MulAction.mem_orbit_trans ih
          (MulAction.mem_orbit_trans h3 (MulAction.mem_orbit_trans h2 h1))
    obtain ⟨w₀⟩ := (h2conn v).nonempty
    have hall_orb (x : Fin (4 * n)) : x ∈ MulAction.orbit H' (D.crossing w₀.val 0) := by
      by_cases hxv : D.crossingIndex x = v
      · set y := D.edgePair.val x
        have hyv : D.crossingIndex y ≠ v := by
          rw [← hxv]; exact (hloop x).symm
        have hy0 :
            D.crossing (D.crossingIndex y) 0 ∈ MulAction.orbit H' (D.crossing w₀.val 0) :=
          hreach_orb ((h2conn v).preconnected w₀ ⟨D.crossingIndex y, hyv⟩)
        have hy : y ∈ MulAction.orbit H' (D.crossing (D.crossingIndex y) 0) := by
          have := hsame_cross hyv 0 (D.slotIndex y)
          rwa [D.crossing_crossingIndex_slotIndex y] at this
        have hx : x ∈ MulAction.orbit H' y :=
          ⟨⟨D.edgePair.val, hα_mem⟩, D.edgePair.apply_apply x⟩
        exact MulAction.mem_orbit_trans hx (MulAction.mem_orbit_trans hy hy0)
      · have hx0 :
            D.crossing (D.crossingIndex x) 0 ∈ MulAction.orbit H' (D.crossing w₀.val 0) :=
          hreach_orb ((h2conn v).preconnected w₀ ⟨D.crossingIndex x, hxv⟩)
        have hx : x ∈ MulAction.orbit H' (D.crossing (D.crossingIndex x) 0) := by
          have := hsame_cross hxv 0 (D.slotIndex x)
          rwa [D.crossing_crossingIndex_slotIndex x] at this
        exact MulAction.mem_orbit_trans hx hx0
    have hpre : MulAction.IsPretransitive H' (Fin (4 * n)) := ⟨fun x y ↦
      MulAction.mem_orbit_trans (hall_orb y) (MulAction.mem_orbit_symm.mp (hall_orb x))⟩
    have hq : Nat.card (MulAction.orbitRel.Quotient H' (Fin (4 * n))) = 1 :=
      TauCeti.MulAction.card_orbitRelQuotient_eq_one
    rw [hq] at hbound
    omega

end CrossingGraphAndReduced

end PDCode

end TauCeti
