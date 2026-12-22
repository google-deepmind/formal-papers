module

public import TauCeti.KnotTheory.PDCode.Oriented.Component
public import TauCeti.KnotTheory.PDCode.Oriented.DisjointUnion
public import TauCeti.KnotTheory.PDCode.Visit

/-!
# Component Self-Writhe, Linking Numbers, Symmetries, and Blackboard Framing

Half-edge and crossing component projections, component self-writhe, over-crossing and doubled
symmetric linking numbers, off-diagonal linking multisets, and total off-diagonal linking numbers
on `TauCeti.OrientedPDCode`, together with the unconditional writhe partition, disjoint-union
additivity, mirror/reversal symmetries, and blackboard framing on `FramedOrientedPDCode`.

## Main declarations

- `OrientedPDCode.instDecidableEqCrossingComponent`, `OrientedPDCode.instFintypeCrossingComponent`:
  canonical decidable equality and finiteness on `CrossingComponent` (inducing `Component`).
- `OrientedPDCode.componentOfHalfEdge`, `overComponent`, `underComponent`,
  `reverseComponentEquiv`:
  component projections and canonical orientation-reversal bijection.
- `OrientedPDCode.componentWrithe`, `totalSelfWrithe`, `overLinkingNumber`, `doubledLinkingNumber`,
  `doubledTotalLinkingNumber`, `overLinkingMultiset`, `doubledLinkingMultiset`.
- `OrientedPDCode.writhe_eq_totalSelfWrithe_add_doubledTotalLinkingNumber`, `finsum_*`,
  `totalSelfWrithe_disjointUnion`, `doubledTotalLinkingNumber_disjointUnion`,
  `overLinkingMultiset_eq_of_componentEquiv`, `doubledLinkingMultiset_eq_of_componentEquiv`.
- `OrientedPDCode.toBlackboardFramed`, `FramedOrientedPDCode.framing_eq_of_sameCycle`,
  `FramedOrientedPDCode.crossingComponentFraming`, `FramedOrientedPDCode.blackboardFramingShift`.
-/

public section
open scoped Finset
namespace TauCeti
open Equiv Equiv.Perm PDCode
namespace OrientedPDCode

/-! ### Half-edge component projection, self-writhe, and algebraic linking numbers -/
section SingleDiagram
variable {n : ℕ}
/-- Decidable equality on crossing-bearing link components via cycle membership of
`D.componentPermOutgoing`. -/
noncomputable instance instDecidableEqCrossingComponent (D : OrientedPDCode n) :
    DecidableEq D.CrossingComponent :=
  @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel D.componentPermOutgoing.SameCycle))

/-- Finite enumeration of crossing-bearing link components via `Quotient.fintype`. -/
noncomputable instance instFintypeCrossingComponent (D : OrientedPDCode n) :
    Fintype D.CrossingComponent :=
  @Quotient.fintype _ _ _ (inferInstanceAs (DecidableRel D.componentPermOutgoing.SameCycle))
variable (D : OrientedPDCode n)
/-- Link component of `D` containing half-edge `h` (directly if outgoing, else via `edgePair`). -/
noncomputable def componentOfHalfEdge (h : Fin (4 * n)) : D.Component :=
  if ho : D.orientation h = true then D.componentOfOutgoing ⟨h, ho⟩
  else D.componentOfOutgoing ⟨D.edgePair.val h, by simp [ho]⟩

/-- Defining equation for `TauCeti.OrientedPDCode.componentOfHalfEdge`. -/
theorem componentOfHalfEdge_def (h : Fin (4 * n)) : D.componentOfHalfEdge h =
    if ho : D.orientation h = true then D.componentOfOutgoing ⟨h, ho⟩
    else D.componentOfOutgoing ⟨D.edgePair.val h, by simp [ho]⟩ := (rfl)

/-- An outgoing half-edge maps to the component of its outgoing-half-edge quotient class. -/
@[simp, grind =] theorem componentOfHalfEdge_of_orientation_true {h : Fin (4 * n)} (ho :
    D.orientation h = true) : D.componentOfHalfEdge h = D.componentOfOutgoing ⟨h, ho⟩ := by
  simp [componentOfHalfEdge_def, ho]

/-- An incoming half-edge maps to the component of its `edgePair`-partner outgoing half-edge. -/
@[simp, grind =] theorem componentOfHalfEdge_of_orientation_false {h : Fin (4 * n)} (ho :
    D.orientation h = false) : D.componentOfHalfEdge h = D.componentOfOutgoing ⟨D.edgePair.val h,
      by simp [ho]⟩ := by simp [componentOfHalfEdge_def, ho]

/-- `componentOfHalfEdge` is invariant under the arc-pairing involution `edgePair`. -/
@[simp, grind =] theorem componentOfHalfEdge_edgePair (h : Fin (4 * n)) :
    D.componentOfHalfEdge (D.edgePair.val h) = D.componentOfHalfEdge h := by
  cases ho : D.orientation h; · simp [ho]
  rw [componentOfHalfEdge_of_orientation_false D (by simp [ho]),
    componentOfHalfEdge_of_orientation_true D ho]
  exact congrArg D.componentOfOutgoing (Subtype.ext (D.edgePair.apply_apply h))

/-- `componentOfHalfEdge` is invariant under the crossing-turn involution `crossingTurn`. -/
@[simp, grind =] theorem componentOfHalfEdge_crossingTurn (h : Fin (4 * n)) :
    D.componentOfHalfEdge (D.crossingTurn h) = D.componentOfHalfEdge h := by
  cases ho : D.orientation h
  · have ht : D.orientation (D.crossingTurn h) = true := by simp [ho]
    rw [componentOfHalfEdge_of_orientation_true D ht, componentOfHalfEdge_of_orientation_false D ho,
      ← show D.componentPermOutgoing ⟨D.edgePair.val h, by simp [ho]⟩ = ⟨D.crossingTurn h, ht⟩ from
        Subtype.ext (by simp [D.edgePair.apply_apply]), D.componentOfOutgoing_componentPermOutgoing]
  · have ht : D.orientation (D.crossingTurn h) = false := by simp [ho]
    rw [componentOfHalfEdge_of_orientation_false D ht, componentOfHalfEdge_of_orientation_true D ho,
      ← show D.componentPermOutgoing ⟨D.edgePair.val (D.crossingTurn h), by simp [ht]⟩ = ⟨h, ho⟩
        from Subtype.ext (by simp [D.edgePair.apply_apply]),
      D.componentOfOutgoing_componentPermOutgoing]

/-- Opposite slots at crossing `i` belong to the same link component. -/
@[simp, grind =] theorem componentOfHalfEdge_crossing_oppositeCrossingSlot (i : Fin n) (s : Fin 4) :
    D.componentOfHalfEdge (D.halfEdge (crossingSlotEquiv n (i, oppositeCrossingSlot s))) =
      D.componentOfHalfEdge (D.halfEdge (crossingSlotEquiv n (i, s))) := by
  rw [← crossing_apply, ← D.toPDCode.crossingTurn_crossing, componentOfHalfEdge_crossingTurn]

/-- The link component passing over crossing `i` via its unique outgoing over-strand half-edge. -/
noncomputable def overComponent (i : Fin n) : D.Component :=
  D.componentOfOutgoing (D.outgoingHalfEdgeDataEquiv.symm (i, true))

/-- Defining equation for `TauCeti.OrientedPDCode.overComponent`. -/
theorem overComponent_def (i : Fin n) : D.overComponent i =
    D.componentOfOutgoing (D.outgoingHalfEdgeDataEquiv.symm (i, true)) := (rfl)

/-- The link component passing under crossing `i` via its unique outgoing under-strand half-edge. -/
noncomputable def underComponent (i : Fin n) : D.Component :=
  D.componentOfOutgoing (D.outgoingHalfEdgeDataEquiv.symm (i, false))

/-- Defining equation for `TauCeti.OrientedPDCode.underComponent`. -/
theorem underComponent_def (i : Fin n) : D.underComponent i =
    D.componentOfOutgoing (D.outgoingHalfEdgeDataEquiv.symm (i, false)) := (rfl)

private theorem componentOfHalfEdge_crossing_of_isOver_eq (i : Fin n) (s : Fin 4) (b : Bool)
    (hs : D.isOver i s = b) : D.componentOfHalfEdge (D.crossing i s) =
      D.componentOfOutgoing (D.outgoingHalfEdgeDataEquiv.symm (i, b)) := by
  have hout (t : Fin 4) (ht : D.isOver i t = b) (ho : D.orientation (D.crossing i t) = true) :
      D.componentOfHalfEdge (D.crossing i t) =
        D.componentOfOutgoing (D.outgoingHalfEdgeDataEquiv.symm (i, b)) :=
    (D.componentOfHalfEdge_of_orientation_true ho).trans (congrArg D.componentOfOutgoing
      (D.outgoingHalfEdgeDataEquiv.injective (by rw [Equiv.apply_symm_apply]; simp [ht])))
  cases ho : D.orientation (D.crossing i s); swap; · exact hout s hs ho
  rw [crossing_apply, ← componentOfHalfEdge_crossing_oppositeCrossingSlot, ← crossing_apply]
  exact hout _ (by simp [hs]) (by
    rw [crossing_apply, D.orientation_oppositeCrossingSlot, ← crossing_apply, ho]; rfl)

/-- Every over-strand slot at crossing `i` belongs to `D.overComponent i`. -/
theorem componentOfHalfEdge_crossing_of_isOver {D : OrientedPDCode n} {i : Fin n} {s : Fin 4}
    (hs : D.isOver i s = true) : D.componentOfHalfEdge (D.crossing i s) = D.overComponent i :=
  componentOfHalfEdge_crossing_of_isOver_eq D i s true hs

/-- Every under-strand slot at crossing `i` belongs to `D.underComponent i`. -/
theorem componentOfHalfEdge_crossing_of_isOver_eq_false {D : OrientedPDCode n} {i : Fin n}
    {s : Fin 4} (hs : D.isOver i s = false) :
    D.componentOfHalfEdge (D.crossing i s) = D.underComponent i :=
  componentOfHalfEdge_crossing_of_isOver_eq D i s false hs

/-- Expresses `D.overComponent i` via slot `1` (when `D.overPair i`) or slot `0` (otherwise). -/
theorem overComponent_eq_crossing (i : Fin n) : D.overComponent i =
    D.componentOfHalfEdge (D.crossing i (if D.overPair i then 1 else 0)) := by
  cases hp : D.overPair i <;> symm <;> apply D.componentOfHalfEdge_crossing_of_isOver <;> simp [hp]

/-- Expresses `D.underComponent i` via slot `0` (when `D.overPair i`) or slot `1` (otherwise). -/
theorem underComponent_eq_crossing (i : Fin n) : D.underComponent i =
    D.componentOfHalfEdge (D.crossing i (if D.overPair i then 0 else 1)) := by
  cases hp : D.overPair i <;> symm <;>
    apply D.componentOfHalfEdge_crossing_of_isOver_eq_false <;> simp [hp]

/-- The self-writhe of `K : D.Component`, summing crossing signs over self-crossings of `K`. -/
noncomputable def componentWrithe (K : D.Component) : ℤ :=
  ∑ i : Fin n, if D.overComponent i = K ∧ D.underComponent i = K then D.crossingSign i else 0

/-- Defining equation for `TauCeti.OrientedPDCode.componentWrithe`. -/
theorem componentWrithe_def (K : D.Component) : D.componentWrithe K =
    ∑ i : Fin n, if D.overComponent i = K ∧ D.underComponent i = K then
      D.crossingSign i else 0 := (rfl)

/-- The total self-writhe of `D`, summing the crossing signs over all self-crossings of `D`. -/
noncomputable def totalSelfWrithe : ℤ :=
  ∑ i : Fin n, if D.overComponent i = D.underComponent i then D.crossingSign i else 0

/-- Defining equation for `TauCeti.OrientedPDCode.totalSelfWrithe`. -/
theorem totalSelfWrithe_def : D.totalSelfWrithe =
    ∑ i : Fin n, if D.overComponent i = D.underComponent i then D.crossingSign i else 0 := (rfl)

/-- Over-crossing linking number of `K, L` (`0` on the diagonal, signed over-sum off it). -/
noncomputable def overLinkingNumber (K L : D.Component) : ℤ :=
  if K = L then 0 else
    ∑ i : Fin n, if D.overComponent i = K ∧ D.underComponent i = L then D.crossingSign i else 0

/-- Defining equation for `TauCeti.OrientedPDCode.overLinkingNumber`. -/
theorem overLinkingNumber_def (K L : D.Component) : D.overLinkingNumber K L =
    if K = L then 0 else ∑ i : Fin n,
      if D.overComponent i = K ∧ D.underComponent i = L then D.crossingSign i else 0 := (rfl)

/-- Off-diagonal evaluation of `TauCeti.OrientedPDCode.overLinkingNumber`. -/
theorem overLinkingNumber_of_ne {D : OrientedPDCode n} {K L : D.Component} (hKL : K ≠ L) :
    D.overLinkingNumber K L = ∑ i : Fin n,
      if D.overComponent i = K ∧ D.underComponent i = L then D.crossingSign i else 0 := by
  dsimp only [overLinkingNumber]; rw [ite_eq_right hKL]

/-- The over-crossing linking number of a component with itself vanishes. -/
@[simp, grind =] theorem overLinkingNumber_self (K : D.Component) :
    D.overLinkingNumber K K = 0 := by rw [overLinkingNumber_def, ite_eq_left rfl]

/-- The doubled symmetric linking number of components `K, L : D.Component`. -/
noncomputable def doubledLinkingNumber (K L : D.Component) : ℤ :=
  D.overLinkingNumber K L + D.overLinkingNumber L K

/-- Defining equation for `TauCeti.OrientedPDCode.doubledLinkingNumber`. -/
theorem doubledLinkingNumber_def (K L : D.Component) : D.doubledLinkingNumber K L =
    D.overLinkingNumber K L + D.overLinkingNumber L K := (rfl)

/-- The doubled linking number is symmetric in its two component arguments. -/
theorem doubledLinkingNumber_comm (K L : D.Component) : D.doubledLinkingNumber K L =
    D.doubledLinkingNumber L K := add_comm _ _

/-- The doubled symmetric linking number of a component with itself vanishes. -/
@[simp, grind =] theorem doubledLinkingNumber_self (K : D.Component) :
    D.doubledLinkingNumber K K = 0 := by simp [doubledLinkingNumber_def]

/-- The doubled total linking number of `D`, summing `D.crossingSign i` over all mixed crossings. -/
noncomputable def doubledTotalLinkingNumber : ℤ :=
  ∑ i : Fin n, if D.overComponent i ≠ D.underComponent i then D.crossingSign i else 0

/-- Defining equation for `TauCeti.OrientedPDCode.doubledTotalLinkingNumber`. -/
theorem doubledTotalLinkingNumber_def : D.doubledTotalLinkingNumber =
    ∑ i : Fin n, if D.overComponent i ≠ D.underComponent i then D.crossingSign i else 0 := (rfl)

/-- The multiset of off-diagonal over-crossing linking values over ordered pairs `K ≠ L`. -/
noncomputable def overLinkingMultiset : Multiset ℤ :=
  (Finset.univ : Finset D.Component).offDiag.val.map fun p ↦ D.overLinkingNumber p.1 p.2

/-- Defining equation for `TauCeti.OrientedPDCode.overLinkingMultiset`. -/
theorem overLinkingMultiset_def : D.overLinkingMultiset =
    (Finset.univ : Finset D.Component).offDiag.val.map fun p ↦ D.overLinkingNumber p.1 p.2 := (rfl)

/-- The multiset of off-diagonal doubled symmetric linking values over ordered pairs `K ≠ L`. -/
noncomputable def doubledLinkingMultiset : Multiset ℤ :=
  (Finset.univ : Finset D.Component).offDiag.val.map fun p ↦ D.doubledLinkingNumber p.1 p.2

/-- Defining equation for `TauCeti.OrientedPDCode.doubledLinkingMultiset`. -/
theorem doubledLinkingMultiset_def : D.doubledLinkingMultiset =
    (Finset.univ : Finset D.Component).offDiag.val.map fun p ↦
      D.doubledLinkingNumber p.1 p.2 := (rfl)

/-- Diagram writhe splits unconditionally into total self-writhe plus doubled total linking. -/
theorem writhe_eq_totalSelfWrithe_add_doubledTotalLinkingNumber :
    D.writhe = D.totalSelfWrithe + D.doubledTotalLinkingNumber := by
  rw [writhe_def, totalSelfWrithe_def, doubledTotalLinkingNumber_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    by_cases h : D.overComponent i = D.underComponent i <;> simp [h]

/-- Summing `D.componentWrithe K` over all `K : D.Component` yields `D.totalSelfWrithe`. -/
theorem finsum_componentWrithe : (∑ᶠ K : D.Component, D.componentWrithe K) = D.totalSelfWrithe := by
  rw [finsum_eq_sum_of_fintype, totalSelfWrithe_def]; simp_rw [componentWrithe_def]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : D.overComponent i = D.underComponent i
  · rw [Finset.sum_eq_single (D.overComponent i)]
    · rw [ite_eq_left ⟨rfl, h.symm⟩, ite_eq_left h]
    · exact fun _ _ hK ↦ ite_eq_right fun hc ↦ hK hc.1.symm
    · exact fun hi ↦ (hi (Finset.mem_univ _)).elim
  · exact (Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun hc ↦ h (hc.1.trans hc.2.symm)).trans
      (ite_eq_right h).symm

private theorem ite_congr_left {P Q : Prop} [Decidable P] [Decidable Q] (hPQ : P ↔ Q) {a b : ℤ}
    (hab : a = b) : (if P then a else 0) = if Q then b else 0 := by
  by_cases hQ : Q <;> [rw [ite_eq_left (hPQ.mpr hQ), ite_eq_left hQ, hab];
    rw [ite_eq_right (mt hPQ.mp hQ), ite_eq_right hQ]]

private theorem ite_neg_congr {P Q : Prop} [Decidable P] [Decidable Q] (hPQ : P ↔ Q) (a : ℤ) :
    (if P then -a else 0) = -if Q then a else 0 := by
  by_cases hQ : Q <;> [rw [ite_eq_left (hPQ.mpr hQ), ite_eq_left hQ];
    rw [ite_eq_right (mt hPQ.mp hQ), ite_eq_right hQ, neg_zero]]

/-- Summing `D.overLinkingNumber K L` over all `(K, L)` yields `D.doubledTotalLinkingNumber`. -/
theorem finsum_overLinkingNumber : (∑ᶠ K : D.Component, ∑ᶠ L : D.Component,
    D.overLinkingNumber K L) = D.doubledTotalLinkingNumber := by
  simp_rw [finsum_eq_sum_of_fintype]
  have hterm (K L : D.Component) : D.overLinkingNumber K L =
      ∑ i : Fin n, if K ≠ L ∧ D.overComponent i = K ∧ D.underComponent i = L then
        D.crossingSign i else 0 := by
    by_cases hKL : K = L; · subst hKL; simp
    exact (overLinkingNumber_of_ne hKL).trans
      (Finset.sum_congr rfl fun _ _ ↦ ite_congr_left (and_iff_right hKL).symm rfl)
  simp_rw [hterm]; rw [(Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm,
    doubledTotalLinkingNumber_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : D.overComponent i = D.underComponent i
  · exact (Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      ite_eq_right fun ⟨hKL, rfl, hL⟩ ↦ hKL (h.trans hL)).trans (ite_eq_right (not_not.mpr h)).symm
  · rw [Finset.sum_eq_single (D.overComponent i), Finset.sum_eq_single (D.underComponent i)]
    · rw [ite_eq_left ⟨h, rfl, rfl⟩, ite_eq_left h]
    · exact fun _ _ hL ↦ ite_eq_right fun hc ↦ hL hc.2.2.symm
    · exact fun hi ↦ (hi (Finset.mem_univ _)).elim
    · exact fun _ _ hK ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun hc ↦ hK hc.2.1.symm
    · exact fun hi ↦ (hi (Finset.mem_univ _)).elim

/-- Summing `D.doubledLinkingNumber K L` over `(K, L)` equals `2 * D.doubledTotalLinkingNumber`. -/
theorem finsum_doubledLinkingNumber : (∑ᶠ K : D.Component, ∑ᶠ L : D.Component,
    D.doubledLinkingNumber K L) = 2 * D.doubledTotalLinkingNumber := by
  simp_rw [finsum_eq_sum_of_fintype, doubledLinkingNumber_def, Finset.sum_add_distrib]
  have h1 := D.finsum_overLinkingNumber; simp_rw [finsum_eq_sum_of_fintype] at h1
  rw [Finset.sum_comm (f := fun K L ↦ D.overLinkingNumber L K), h1]; omega

/-- When `D.toPDCode.componentCount ≤ 1`, `D.doubledTotalLinkingNumber = 0`. -/
theorem doubledTotalLinkingNumber_eq_zero_of_componentCount_le_one {D : OrientedPDCode n}
    (hD : D.toPDCode.componentCount ≤ 1) : D.doubledTotalLinkingNumber = 0 := by
  have hsub : Subsingleton D.Component :=
    Finite.card_le_one_iff_subsingleton.mp (by rwa [D.card_component])
  exact D.doubledTotalLinkingNumber_def.trans
    (Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (not_not.mpr (Subsingleton.elim _ _)))

/-- When `D.toPDCode.componentCount ≤ 1`, total self-writhe equals diagram writhe. -/
theorem totalSelfWrithe_eq_writhe_of_componentCount_le_one {D : OrientedPDCode n}
    (hD : D.toPDCode.componentCount ≤ 1) : D.totalSelfWrithe = D.writhe := by
  rw [D.writhe_eq_totalSelfWrithe_add_doubledTotalLinkingNumber,
    doubledTotalLinkingNumber_eq_zero_of_componentCount_le_one hD, add_zero]
end SingleDiagram
/-- Any crossing-free oriented PD-code has zero doubled total linking number. -/
@[simp] theorem doubledTotalLinkingNumber_of_zero (D : OrientedPDCode 0) :
    D.doubledTotalLinkingNumber = 0 := by simp [doubledTotalLinkingNumber_def]

/-- Any crossing-free oriented PD-code has zero total self-writhe. -/
@[simp] theorem totalSelfWrithe_of_zero (D : OrientedPDCode 0) :
    D.totalSelfWrithe = 0 := by simp [totalSelfWrithe_def]

/-! ### Off-diagonal multiset transport, disjoint unions, and mirror/reversal symmetries -/
section SymmetriesAndTransport
variable {n m : ℕ}
private theorem offDiagMultiset_eq_of_componentEquiv {D : OrientedPDCode n} {E : OrientedPDCode m}
    (β : D.Component ≃ E.Component) (f : D.Component → D.Component → ℤ)
    (g : E.Component → E.Component → ℤ) (hfg : ∀ K L, g (β K) (β L) = f K L) :
    ((Finset.univ : Finset E.Component).offDiag.val.map fun p ↦ g p.1 p.2) =
      (Finset.univ : Finset D.Component).offDiag.val.map fun p ↦ f p.1 p.2 := by
  have hfin : (Finset.univ : Finset E.Component).offDiag =
      (Finset.univ : Finset D.Component).offDiag.map (β.prodCongr β).toEmbedding := by
    ext ⟨K, L⟩
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun h ↦ ⟨(β.symm K, β.symm L), β.symm.injective.ne h, by simp⟩,
      by rintro ⟨⟨K', L'⟩, hKL, hEq⟩; cases hEq; exact β.injective.ne hKL⟩
  rw [hfin, Finset.map_val, Multiset.map_map]
  exact congrArg (Multiset.map · _) (funext fun ⟨K, L⟩ ↦ hfg K L)

/-- Any component bijection preserving `overLinkingNumber` preserves `overLinkingMultiset`. -/
theorem overLinkingMultiset_eq_of_componentEquiv {D : OrientedPDCode n} {E : OrientedPDCode m}
    (β : D.Component ≃ E.Component) (hlk : ∀ K L, E.overLinkingNumber (β K) (β L) =
      D.overLinkingNumber K L) : E.overLinkingMultiset = D.overLinkingMultiset :=
  offDiagMultiset_eq_of_componentEquiv β _ _ hlk

/-- Any component bijection preserving `doubledLinkingNumber` preserves `doubledLinkingMultiset`. -/
theorem doubledLinkingMultiset_eq_of_componentEquiv {D : OrientedPDCode n} {E : OrientedPDCode m}
    (β : D.Component ≃ E.Component) (hlk : ∀ K L, E.doubledLinkingNumber (β K) (β L) =
      D.doubledLinkingNumber K L) : E.doubledLinkingMultiset = D.doubledLinkingMultiset :=
  offDiagMultiset_eq_of_componentEquiv β _ _ hlk

private theorem hEdge_eq_map {D : OrientedPDCode n} {E : OrientedPDCode m}
    (β : D.Component → E.Component) (g : Fin (4 * n) → Fin (4 * m))
    (hori : ∀ x, E.orientation (g x) = D.orientation x)
    (hedge : ∀ x, E.edgePair.val (g x) = g (D.edgePair.val x))
    (hout : ∀ x : {x // D.orientation x = true},
      β (D.componentOfOutgoing x) = E.componentOfOutgoing ⟨g x.val, (hori x.val).trans x.property⟩)
    (h : Fin (4 * n)) : E.componentOfHalfEdge (g h) = β (D.componentOfHalfEdge h) := by
  cases ho : D.orientation h
  · rw [componentOfHalfEdge_of_orientation_false E ((hori h).trans ho),
      componentOfHalfEdge_of_orientation_false D ho, hout]; exact congrArg _ (Subtype.ext (hedge h))
  · rw [componentOfHalfEdge_of_orientation_true E ((hori h).trans ho),
      componentOfHalfEdge_of_orientation_true D ho, hout ⟨h, ho⟩]

private theorem ou_eq_of_crossing {D : OrientedPDCode n} {E : OrientedPDCode m}
    (β : D.Component → E.Component) (i : Fin n) (j : Fin m) (hp : E.overPair j = D.overPair i)
    (h01 : ∀ s, s = 0 ∨ s = 1 →
      E.componentOfHalfEdge (E.crossing j s) = β (D.componentOfHalfEdge (D.crossing i s))) :
    E.overComponent j = β (D.overComponent i) ∧ E.underComponent j = β (D.underComponent i) :=
  ⟨by rw [overComponent_eq_crossing, overComponent_eq_crossing, hp]
      exact h01 _ (by cases D.overPair i <;> simp),
   by rw [underComponent_eq_crossing, underComponent_eq_crossing, hp]
      exact h01 _ (by cases D.overPair i <;> simp)⟩

/-- Left-summand half-edges in `D.disjointUnion E` map to `.inl (D.componentOfHalfEdge x)` under
`D.disjointUnionComponentEquiv E`. -/
@[simp] theorem componentOfHalfEdge_disjointUnion_inl (D : OrientedPDCode n) (E : OrientedPDCode m)
    (x : Fin (4 * n)) : (D.disjointUnion E).componentOfHalfEdge (disjointUnionHalfEdgeEquiv n m
      (.inl x)) = (D.disjointUnionComponentEquiv E).symm (.inl (D.componentOfHalfEdge x)) :=
  hEdge_eq_map ((D.disjointUnionComponentEquiv E).symm ∘ Sum.inl)
    (fun z ↦ disjointUnionHalfEdgeEquiv n m (.inl z)) (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun h ↦ D.disjointUnionComponentEquiv_symm_inl_componentOfOutgoing E h) x

/-- Right-summand half-edges in `D.disjointUnion E` map to `.inr (E.componentOfHalfEdge y)` under
`D.disjointUnionComponentEquiv E`. -/
@[simp] theorem componentOfHalfEdge_disjointUnion_inr (D : OrientedPDCode n) (E : OrientedPDCode m)
    (y : Fin (4 * m)) : (D.disjointUnion E).componentOfHalfEdge (disjointUnionHalfEdgeEquiv n m
      (.inr y)) = (D.disjointUnionComponentEquiv E).symm (.inr (E.componentOfHalfEdge y)) :=
  hEdge_eq_map ((D.disjointUnionComponentEquiv E).symm ∘ Sum.inr)
    (fun z ↦ disjointUnionHalfEdgeEquiv n m (.inr z)) (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun h ↦ D.disjointUnionComponentEquiv_symm_inr_componentOfOutgoing E h) y

/-- Over-component at left crossing `Fin.castAdd m i` in `D.disjointUnion E`. -/
@[simp] theorem overComponent_disjointUnion_castAdd (D : OrientedPDCode n) (E : OrientedPDCode m)
    (i : Fin n) : (D.disjointUnion E).overComponent (Fin.castAdd m i) =
      (D.disjointUnionComponentEquiv E).symm (.inl (D.overComponent i)) :=
  (ou_eq_of_crossing (_ ∘ Sum.inl) i _ (by simp) fun _ _ ↦ by simp).1

/-- Under-component at left crossing `Fin.castAdd m i` in `D.disjointUnion E`. -/
@[simp] theorem underComponent_disjointUnion_castAdd (D : OrientedPDCode n) (E : OrientedPDCode m)
    (i : Fin n) : (D.disjointUnion E).underComponent (Fin.castAdd m i) =
      (D.disjointUnionComponentEquiv E).symm (.inl (D.underComponent i)) :=
  (ou_eq_of_crossing (_ ∘ Sum.inl) i _ (by simp) fun _ _ ↦ by simp).2

/-- Over-component at right crossing `Fin.natAdd n j` in `D.disjointUnion E`. -/
@[simp] theorem overComponent_disjointUnion_natAdd (D : OrientedPDCode n) (E : OrientedPDCode m)
    (j : Fin m) : (D.disjointUnion E).overComponent (Fin.natAdd n j) =
      (D.disjointUnionComponentEquiv E).symm (.inr (E.overComponent j)) :=
  (ou_eq_of_crossing (_ ∘ Sum.inr) j _ (by simp) fun _ _ ↦ by simp).1

/-- Under-component at right crossing `Fin.natAdd n j` in `D.disjointUnion E`. -/
@[simp] theorem underComponent_disjointUnion_natAdd (D : OrientedPDCode n) (E : OrientedPDCode m)
    (j : Fin m) : (D.disjointUnion E).underComponent (Fin.natAdd n j) =
      (D.disjointUnionComponentEquiv E).symm (.inr (E.underComponent j)) :=
  (ou_eq_of_crossing (_ ∘ Sum.inr) j _ (by simp) fun _ _ ↦ by simp).2

/-- Total self-writhe is additive under oriented disjoint union. -/
@[simp] theorem totalSelfWrithe_disjointUnion (D : OrientedPDCode n) (E : OrientedPDCode m) :
    (D.disjointUnion E).totalSelfWrithe = D.totalSelfWrithe + E.totalSelfWrithe := by
  rw [totalSelfWrithe_def, totalSelfWrithe_def, totalSelfWrithe_def, Fin.sum_univ_add]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ ite_congr_left (by simp) (by simp))
    (Finset.sum_congr rfl fun _ _ ↦ ite_congr_left (by simp) (by simp))

/-- Doubled total linking number is additive under oriented disjoint union. -/
@[simp] theorem doubledTotalLinkingNumber_disjointUnion (D : OrientedPDCode n)
    (E : OrientedPDCode m) : (D.disjointUnion E).doubledTotalLinkingNumber =
      D.doubledTotalLinkingNumber + E.doubledTotalLinkingNumber := by
  rw [doubledTotalLinkingNumber_def, doubledTotalLinkingNumber_def, doubledTotalLinkingNumber_def,
    Fin.sum_univ_add]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ ite_congr_left (by simp) (by simp))
    (Finset.sum_congr rfl fun _ _ ↦ ite_congr_left (by simp) (by simp))
section MirrorAndReverse
variable (D : OrientedPDCode n)
/-- Mirror reflection transports `componentOfHalfEdge` along `D.mirrorComponentEquiv`. -/
@[simp] theorem componentOfHalfEdge_mirror (h : Fin (4 * n)) :
    D.mirror.componentOfHalfEdge h = D.mirrorComponentEquiv (D.componentOfHalfEdge h) :=
  hEdge_eq_map D.mirrorComponentEquiv id (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun z ↦ (D.mirrorComponentEquiv_componentOfOutgoing z).trans
      (congrArg _ (Subtype.ext (by simp)))) h

/-- Mirror reflection exchanges over- and under-components at each crossing (`over` becomes
`under`). -/
@[simp] theorem overComponent_mirror (i : Fin n) :
    D.mirror.overComponent i = D.mirrorComponentEquiv (D.underComponent i) := by
  rw [overComponent_eq_crossing, underComponent_eq_crossing, mirror_toPDCode, mirror_overPair,
    crossing_mirror, componentOfHalfEdge_mirror]; cases D.overPair i <;> rfl

/-- Mirror reflection exchanges over- and under-components at each crossing (`under` becomes
`over`). -/
@[simp] theorem underComponent_mirror (i : Fin n) :
    D.mirror.underComponent i = D.mirrorComponentEquiv (D.overComponent i) := by
  rw [overComponent_eq_crossing, underComponent_eq_crossing, mirror_toPDCode, mirror_overPair,
    crossing_mirror, componentOfHalfEdge_mirror]; cases D.overPair i <;> rfl

/-- Mirroring negates the self-writhe of each component along `D.mirrorComponentEquiv`. -/
@[simp] theorem componentWrithe_mirror (K : D.Component) :
    D.mirror.componentWrithe (D.mirrorComponentEquiv K) = -D.componentWrithe K := by
  rw [componentWrithe_def, componentWrithe_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    (crossingSign_mirror D i) ▸ ite_neg_congr (by simp [and_comm]) _

/-- Mirroring negates and transposes `overLinkingNumber` along `D.mirrorComponentEquiv`. -/
@[simp] theorem overLinkingNumber_mirror (K L : D.Component) :
    D.mirror.overLinkingNumber (D.mirrorComponentEquiv K) (D.mirrorComponentEquiv L) =
      -D.overLinkingNumber L K := by
  by_cases hKL : K = L; · subst hKL; simp
  rw [overLinkingNumber_of_ne (D.mirrorComponentEquiv.injective.ne hKL),
    overLinkingNumber_of_ne (Ne.symm hKL), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    (crossingSign_mirror D i).symm ▸ ite_neg_congr (by simp [and_comm]) _

/-- Mirroring negates doubled symmetric linking numbers along `D.mirrorComponentEquiv`. -/
@[simp] theorem doubledLinkingNumber_mirror (K L : D.Component) :
    D.mirror.doubledLinkingNumber (D.mirrorComponentEquiv K) (D.mirrorComponentEquiv L) =
      -D.doubledLinkingNumber K L := by simp [doubledLinkingNumber_def, add_comm]

/-- Mirroring negates total self-writhe. -/
@[simp] theorem totalSelfWrithe_mirror : D.mirror.totalSelfWrithe = -D.totalSelfWrithe := by
  rw [totalSelfWrithe_def, totalSelfWrithe_def, ← Finset.sum_neg_distrib]; exact Finset.sum_congr
    rfl fun i _ ↦ (crossingSign_mirror D i) ▸ ite_neg_congr (by simp [eq_comm]) _

/-- Mirroring negates doubled total linking number. -/
@[simp] theorem doubledTotalLinkingNumber_mirror :
    D.mirror.doubledTotalLinkingNumber = -D.doubledTotalLinkingNumber := by
  rw [doubledTotalLinkingNumber_def, doubledTotalLinkingNumber_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (crossingSign_mirror D i) ▸
    ite_neg_congr (by simp [ne_comm]) _

/-- `D.reverseOutgoingEquiv` transports outgoing traversal cycles to reversed cycles. -/
theorem sameCycle_reverseOutgoingEquiv (x y : {h : Fin (4 * n) // D.orientation h = true}) :
    (SameCycle.setoid D.componentPermOutgoing).r x y ↔
      (SameCycle.setoid D.reverse.componentPermOutgoing).r
        (D.reverseOutgoingEquiv x) (D.reverseOutgoingEquiv y) := by
  change D.componentPermOutgoing.SameCycle x y ↔
    D.reverse.componentPermOutgoing.SameCycle (D.reverseOutgoingEquiv x) (D.reverseOutgoingEquiv y)
  rw [D.componentPermOutgoing_reverse, sameCycle_permCongr, sameCycle_inv]

/-- Canonical component bijection between `D` and its global orientation reversal `D.reverse`. -/
noncomputable def reverseComponentEquiv : D.Component ≃ D.reverse.Component :=
  Equiv.sumCongr (Quotient.congr (ra := SameCycle.setoid D.componentPermOutgoing)
    (rb := SameCycle.setoid D.reverse.componentPermOutgoing) D.reverseOutgoingEquiv
    (sameCycle_reverseOutgoingEquiv D)) (finCongr (by simp))

/-- Defining equation for `TauCeti.OrientedPDCode.reverseComponentEquiv`. -/
theorem reverseComponentEquiv_def : D.reverseComponentEquiv =
    Equiv.sumCongr (Quotient.congr (ra := SameCycle.setoid D.componentPermOutgoing)
      (rb := SameCycle.setoid D.reverse.componentPermOutgoing) D.reverseOutgoingEquiv
      (sameCycle_reverseOutgoingEquiv D)) (finCongr (by simp)) := (rfl)

/-- `reverseComponentEquiv` transports `componentOfOutgoing` classes along
`reverseOutgoingEquiv`. -/
@[simp] theorem reverseComponentEquiv_componentOfOutgoing
    (h : {h : Fin (4 * n) // D.orientation h = true}) : D.reverseComponentEquiv
      (D.componentOfOutgoing h) = D.reverse.componentOfOutgoing (D.reverseOutgoingEquiv h) := by
  rw [reverseComponentEquiv_def, componentOfOutgoing_def, componentOfOutgoing_def,
    Equiv.sumCongr_apply, Sum.map_inl, Quotient.congr_mk]

/-- `reverseComponentEquiv` preserves crossing-free circle indices via `Fin.cast`. -/
@[simp] theorem reverseComponentEquiv_inr (i : Fin D.crossinglessComponentCount) :
    D.reverseComponentEquiv (.inr i) = .inr (Fin.cast (by simp) i) := (rfl)

/-- Inverse of `reverseComponentEquiv` on `componentOfOutgoing` classes of `D.reverse`. -/
@[simp] theorem reverseComponentEquiv_symm_componentOfOutgoing
    (h : {h : Fin (4 * n) // D.reverse.orientation h = true}) : D.reverseComponentEquiv.symm
      (D.reverse.componentOfOutgoing h) = D.componentOfOutgoing (D.reverseOutgoingEquiv.symm h) :=
  D.reverseComponentEquiv.symm_apply_eq.mpr ((D.reverseComponentEquiv_componentOfOutgoing _).trans
    (congrArg D.reverse.componentOfOutgoing (D.reverseOutgoingEquiv.apply_symm_apply h))).symm

/-- Inverse of `reverseComponentEquiv` on crossing-free circle indices of `D.reverse`. -/
@[simp] theorem reverseComponentEquiv_symm_inr (i : Fin D.reverse.crossinglessComponentCount) :
    D.reverseComponentEquiv.symm (.inr i) = .inr (Fin.cast (by simp) i) := (rfl)

/-- Global orientation reversal transports `componentOfHalfEdge` along `reverseComponentEquiv`. -/
@[simp] theorem componentOfHalfEdge_reverse (h : Fin (4 * n)) :
    D.reverse.componentOfHalfEdge h = D.reverseComponentEquiv (D.componentOfHalfEdge h) := by
  cases ho : D.orientation h
  · rw [componentOfHalfEdge_of_orientation_true _ (by simp [ho]),
      componentOfHalfEdge_of_orientation_false D ho, reverseComponentEquiv_componentOfOutgoing]
    exact congrArg _ (Subtype.ext (by simp [D.edgePair.apply_apply]))
  · rw [componentOfHalfEdge_of_orientation_false _ (by simp [ho]),
      componentOfHalfEdge_of_orientation_true D ho, reverseComponentEquiv_componentOfOutgoing]
    exact congrArg _ (Subtype.ext (by simp))

/-- Global orientation reversal transports `overComponent` along `reverseComponentEquiv`. -/
@[simp] theorem overComponent_reverse (i : Fin n) :
    D.reverse.overComponent i = D.reverseComponentEquiv (D.overComponent i) :=
  (ou_eq_of_crossing D.reverseComponentEquiv i i (by simp) fun _ _ ↦ by simp).1

/-- Global orientation reversal transports `underComponent` along `reverseComponentEquiv`. -/
@[simp] theorem underComponent_reverse (i : Fin n) :
    D.reverse.underComponent i = D.reverseComponentEquiv (D.underComponent i) :=
  (ou_eq_of_crossing D.reverseComponentEquiv i i (by simp) fun _ _ ↦ by simp).2

/-- Global orientation reversal preserves component self-writhe along `D.reverseComponentEquiv`. -/
@[simp] theorem componentWrithe_reverse (K : D.Component) : D.reverse.componentWrithe
    (D.reverseComponentEquiv K) = D.componentWrithe K := (D.reverse.componentWrithe_def _).trans
  ((Finset.sum_congr rfl fun i _ ↦ ite_congr_left (by simp) (D.crossingSign_reverse i)).trans
    (D.componentWrithe_def K).symm)

/-- Global orientation reversal preserves `overLinkingNumber` along `D.reverseComponentEquiv`. -/
@[simp] theorem overLinkingNumber_reverse (K L : D.Component) :
    D.reverse.overLinkingNumber (D.reverseComponentEquiv K) (D.reverseComponentEquiv L) =
      D.overLinkingNumber K L := by
  by_cases hKL : K = L; · subst hKL; simp
  rw [overLinkingNumber_of_ne (D.reverseComponentEquiv.injective.ne hKL),
    overLinkingNumber_of_ne hKL]
  exact Finset.sum_congr rfl fun i _ ↦ ite_congr_left (by simp) (D.crossingSign_reverse i)

/-- Global orientation reversal preserves `doubledLinkingNumber` along `D.reverseComponentEquiv`. -/
@[simp] theorem doubledLinkingNumber_reverse (K L : D.Component) :
    D.reverse.doubledLinkingNumber (D.reverseComponentEquiv K) (D.reverseComponentEquiv L) =
      D.doubledLinkingNumber K L := by simp [doubledLinkingNumber_def]

/-- Global orientation reversal preserves total self-writhe. -/
@[simp] theorem totalSelfWrithe_reverse : D.reverse.totalSelfWrithe = D.totalSelfWrithe :=
  D.reverse.totalSelfWrithe_def.trans ((Finset.sum_congr rfl fun i _ ↦
    ite_congr_left (by simp) (D.crossingSign_reverse i)).trans D.totalSelfWrithe_def.symm)

/-- Global orientation reversal preserves doubled total linking number. -/
@[simp] theorem doubledTotalLinkingNumber_reverse :
    D.reverse.doubledTotalLinkingNumber = D.doubledTotalLinkingNumber :=
  D.reverse.doubledTotalLinkingNumber_def.trans ((Finset.sum_congr rfl fun i _ ↦
    ite_congr_left (by simp) (D.crossingSign_reverse i)).trans D.doubledTotalLinkingNumber_def.symm)
end MirrorAndReverse
end SymmetriesAndTransport

/-! ### Blackboard framing and Seifert-relative framing shift -/
section Blackboard
variable {n : ℕ} (D : OrientedPDCode n)
/-- Equip `D` with its blackboard framing (`componentWrithe` on half-edges, `0` on circles). -/
@[expose] noncomputable def toBlackboardFramed : FramedOrientedPDCode n :=
  ⟨D, fun h ↦ D.componentWrithe (D.componentOfHalfEdge h), fun _ ↦ by simp,
    fun _ _ ↦ by simp, D.crossinglessComponents.map (·, (0 : ℤ)), by simp⟩

/-- Defining equation for `TauCeti.OrientedPDCode.toBlackboardFramed`. -/
theorem toBlackboardFramed_def : D.toBlackboardFramed =
    ⟨D, fun h ↦ D.componentWrithe (D.componentOfHalfEdge h), fun _ ↦ by simp,
      fun _ _ ↦ by simp, D.crossinglessComponents.map (·, (0 : ℤ)), by simp⟩ := (rfl)

/-- Forgetting the blackboard framing of `D.toBlackboardFramed` recovers `D`. -/
@[simp, grind =] theorem toOrientedPDCode_toBlackboardFramed :
    D.toBlackboardFramed.toOrientedPDCode = D := (rfl)

/-- Half-edge framing of `D.toBlackboardFramed` at `h` equals the self-writhe of its component. -/
@[simp, grind =] theorem framing_toBlackboardFramed (h : Fin (4 * n)) :
    D.toBlackboardFramed.framing h = D.componentWrithe (D.componentOfHalfEdge h) := (rfl)

/-- Crossing-free circle framings of `D.toBlackboardFramed` all equal `0`. -/
@[simp, grind =] theorem crossinglessFramings_toBlackboardFramed :
    D.toBlackboardFramed.crossinglessFramings =
      D.crossinglessComponents.map (·, (0 : ℤ)) := (rfl)

/-- Mirroring commutes with blackboard framing. -/
@[simp] theorem mirror_toBlackboardFramed :
    D.toBlackboardFramed.mirror = D.mirror.toBlackboardFramed := by
  apply FramedOrientedPDCode.ext <;> [simp; (funext h; simp); simp]

/-- Global orientation reversal commutes with blackboard framing. -/
@[simp] theorem reverse_toBlackboardFramed :
    D.toBlackboardFramed.reverse = D.reverse.toBlackboardFramed := by
  apply FramedOrientedPDCode.ext <;> [simp; (funext h; simp); simp]
end Blackboard
end OrientedPDCode
namespace FramedOrientedPDCode
variable {n : ℕ} (D : FramedOrientedPDCode n)
/-- Every outgoing traversal cycle of a framed oriented PD-code has constant framing. -/
theorem framing_eq_of_sameCycle {x y : {h : Fin (4 * n) // D.orientation h = true}}
    (hxy : D.toOrientedPDCode.componentPermOutgoing.SameCycle x y) :
    D.framing x.val = D.framing y.val := SameCycle.apply_eq_of_apply_eq
  (f := fun z : {z : Fin (4 * n) // D.orientation z = true} ↦ D.framing z.val) hxy fun z ↦ by
    have hval : (D.toOrientedPDCode.componentPermOutgoing z).val =
        D.crossingTurn (D.edgePair.val z.val) := by simp
    obtain ⟨⟨i, slot⟩, hs⟩ := ((crossingSlotEquiv n).trans D.halfEdge).surjective
      (D.edgePair.val z.val)
    have hs' : D.halfEdge (crossingSlotEquiv n (i, slot)) = D.edgePair.val z.val := hs
    rw [hval, ← hs', crossingTurn_crossing, crossing_apply, D.framing_oppositeCrossingSlot, hs',
      D.framing_edgePair]

/-- The Seifert-relative framing coefficient of a crossing-bearing component `K` in `D`. -/
noncomputable def crossingComponentFraming (K : D.toOrientedPDCode.CrossingComponent) : ℤ :=
  Quotient.lift (s := SameCycle.setoid D.toOrientedPDCode.componentPermOutgoing)
    (fun h : {h : Fin (4 * n) // D.orientation h = true} ↦ D.framing h.val)
    (fun _ _ hxy ↦ framing_eq_of_sameCycle D hxy) K

/-- Defining equation for `TauCeti.FramedOrientedPDCode.crossingComponentFraming`. -/
theorem crossingComponentFraming_def (K : D.toOrientedPDCode.CrossingComponent) :
    D.crossingComponentFraming K = Quotient.lift
      (s := SameCycle.setoid D.toOrientedPDCode.componentPermOutgoing) (fun h ↦ D.framing h.val)
      (fun _ _ hxy ↦ framing_eq_of_sameCycle D hxy) K := (rfl)

/-- Evaluating `crossingComponentFraming` on a quotient representative returns `D.framing h.val`. -/
@[simp, grind =] theorem crossingComponentFraming_mk
    (h : {h : Fin (4 * n) // D.orientation h = true}) :
    D.crossingComponentFraming (Quotient.mk _ h) = D.framing h.val := (rfl)

/-- The blackboard framing shift `D.crossingComponentFraming K - D.componentWrithe (Sum.inl K)`. -/
noncomputable def blackboardFramingShift (K : D.toOrientedPDCode.CrossingComponent) : ℤ :=
  D.crossingComponentFraming K - D.toOrientedPDCode.componentWrithe (Sum.inl K)

/-- Defining equation for `TauCeti.FramedOrientedPDCode.blackboardFramingShift`. -/
theorem blackboardFramingShift_def (K : D.toOrientedPDCode.CrossingComponent) :
    D.blackboardFramingShift K =
      D.crossingComponentFraming K - D.toOrientedPDCode.componentWrithe (Sum.inl K) := (rfl)

/-- On `E.toBlackboardFramed`, crossing-bearing component `K` has framing `E.componentWrithe`. -/
@[simp, grind =] theorem crossingComponentFraming_toBlackboardFramed (E : OrientedPDCode n)
    (K : E.CrossingComponent) : E.toBlackboardFramed.crossingComponentFraming K =
      E.componentWrithe (Sum.inl K) := by
  obtain ⟨h, rfl⟩ := Quotient.mk_surjective K
  exact (crossingComponentFraming_mk E.toBlackboardFramed h).trans (congrArg E.componentWrithe
    ((E.componentOfHalfEdge_of_orientation_true h.property).trans (E.componentOfOutgoing_def h)))

/-- On `E.toBlackboardFramed`, every crossing-bearing component has zero blackboard shift. -/
@[simp, grind =] theorem blackboardFramingShift_toBlackboardFramed (E : OrientedPDCode n)
    (K : E.CrossingComponent) : E.toBlackboardFramed.blackboardFramingShift K = 0 :=
  sub_eq_zero.mpr (crossingComponentFraming_toBlackboardFramed E K)
end FramedOrientedPDCode
end TauCeti
