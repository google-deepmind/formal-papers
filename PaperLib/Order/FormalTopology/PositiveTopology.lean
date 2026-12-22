module

public import PaperLib.Order.FormalTopology.ConvergentCover

/-!
# Positivity, Overtness, Formal Points, and Positive Topologies

Positivity predicates, overt covers, the terminal convergent cover `(PUnit, ∈)`, the overt Galois
adjunction and Frobenius reciprocity, formal points (with canonical bijections to morphisms from
the terminal cover and `FrameHom`s into `Prop`), splitting subsets, positivity relations, basic
and positive topologies, maximal compatible positivity, and concrete neighborhood positive
topologies.

## Main declarations
- **Part 1**: `SetOverlaps`, `IsPositiveFrameElem`, `isPositiveFrameElem_iff_ne_bot`,
  `IsCoverPositiveElem`, `isCoverPositiveElem_iff_not_cov_empty`, `coverPosSet`,
  `IsCoverPositiveSet`, `IsOvertCover`, `IsBasicCover.isOvertCover`,
  `CoverQuotient.mk_eq_sSup_mkSingleton_image`, `CoverQuotient.isPositiveFrameElem_mkSingleton_iff`,
  `CoverQuotient.isOvertCover_iff_mk_eq_mk_inter_coverPosSet`,
  `CoverQuotient.isPositiveFrameElem_mk_iff_of_overt`, `CoverQuotient.isPositiveFrameElem_mk_iff`.
- **Part 2**: `CCov.terminal`, `CCov.terminalPt`, `CCov.terminalRel`, `CCov.toTerminal`,
  `CCov.eq_toTerminal`, `CCov.terminalIsTerminal`, `CCov.propEquivCoverQuotientTerminal`,
  `CCov.propToTerminalFrameHom`, `CCov.terminalToPropFrameHom`, `CCov.propToQuotientFrameHom`,
  `CoverQuotient.quotientPosPred`, `gc_quotientPosPred_propToQuotientFrameHom`,
  `leftAdjoint_propToQuotientFrameHom_iff`,
  `isOvertCover_iff_exists_leftAdjoint_propToQuotientFrameHom`,
  `quotientPosPred_inf_propToQuotientFrameHom`, `IsFormalPoint`, `FormalPoint`,
  `FormalPoint.equivHomFromTerminal`, `FormalPoint.equivFrameHomProp`.
- **Part 3**: `IsSplittingSubset`, `isSplittingSubset_sUnion`, `isSplittingSubset_iUnion`,
  `IsPositivityRel`, `posRest`, `isPositivityRel_iff_interior_op`, `IsCompatiblePositivity`,
  `isCompatiblePositivity_iff_isSplittingSubset_posRest`, `BasicTopology`, `PositiveTopology`,
  `PositiveTopology.toBasicTopology`, `maxPositivityRel`, `le_maxPositivityRel`,
  `maxPositivityRel_univ_iff_of_overt`, `maxPositivityRel_univ_iff`,
  `BasicCover.toMaxBasicTopology`, `ConvergentCover.toMaxPositiveTopology`, `nbhdFilterSet`,
  `nbhdPosRel`, `IsNeighborhoodPresentation.formalPointOfPoint`,
  `IsNeighborhoodPresentation.toPositiveTopology`.
- **Part 4**: Nontrivial positive and negative witnesses on `ℤ`, `Bool`, and `Fin 2`.
-/

@[expose] public section

universe u
open CategoryTheory Order

namespace FormalTopology

/-! ### Part 1: Inhabited intersection, positivity, and overtness -/

section Overlaps
variable {S : Type*}
/-- Inhabited intersection `U ≬ V`: there exists `a : S` belonging to both `U` and `V`. -/
def SetOverlaps (U V : Set S) : Prop := ∃ a, a ∈ U ∧ a ∈ V

theorem setOverlaps_def (U V : Set S) : SetOverlaps U V ↔ ∃ a, a ∈ U ∧ a ∈ V := Iff.rfl

@[simp, grind =] theorem setOverlaps_iff {U V : Set S} :
    SetOverlaps U V ↔ ∃ a, a ∈ U ∧ a ∈ V := Iff.rfl

theorem setOverlaps_iff_nonempty_inter (U V : Set S) : SetOverlaps U V ↔ (U ∩ V).Nonempty := Iff.rfl

theorem setOverlaps_comm (U V : Set S) : SetOverlaps U V ↔ SetOverlaps V U :=
  ⟨fun ⟨a, haU, haV⟩ ↦ ⟨a, haV, haU⟩, fun ⟨a, haV, haU⟩ ↦ ⟨a, haU, haV⟩⟩

theorem setOverlaps_univ_iff (U : Set S) : SetOverlaps U Set.univ ↔ U.Nonempty :=
  ⟨fun ⟨a, haU, _⟩ ↦ ⟨a, haU⟩, fun ⟨a, haU⟩ ↦ ⟨a, haU, trivial⟩⟩

theorem setOverlaps_mono {U₁ U₂ V₁ V₂ : Set S} (hU : U₁ ⊆ U₂) (hV : V₁ ⊆ V₂)
    (h : SetOverlaps U₁ V₁) : SetOverlaps U₂ V₂ := let ⟨a, ha₁, ha₂⟩ := h; ⟨a, hU ha₁, hV ha₂⟩
end Overlaps

section PositiveFrameElem
variable {L : Type*} [CompleteLattice L]
/-- An element `x` of a complete lattice `L` is positive if `x ≤ sSup Y` implies `Y` is inhabited.
-/
def IsPositiveFrameElem (x : L) : Prop := ∀ Y : Set L, x ≤ sSup Y → SetOverlaps Y Set.univ

theorem isPositiveFrameElem_def (x : L) :
    IsPositiveFrameElem x ↔ ∀ Y : Set L, x ≤ sSup Y → SetOverlaps Y Set.univ := Iff.rfl

theorem isPositiveFrameElem_iff_nonempty (x : L) :
    IsPositiveFrameElem x ↔ ∀ Y : Set L, x ≤ sSup Y → Y.Nonempty :=
  ⟨fun h Y hY ↦ (setOverlaps_univ_iff Y).mp (h Y hY),
    fun h Y hY ↦ (setOverlaps_univ_iff Y).mpr (h Y hY)⟩

theorem IsPositiveFrameElem.mono {x y : L} (hx : IsPositiveFrameElem x) (hxy : x ≤ y) :
    IsPositiveFrameElem y := fun Y hY ↦ hx Y (hxy.trans hY)

theorem not_isPositiveFrameElem_bot : ¬ IsPositiveFrameElem (⊥ : L) :=
  fun h ↦ let ⟨_, hm, _⟩ := h ∅ (le_of_eq sSup_empty.symm); hm

/-- Under classical logic, an element `x` of a complete lattice is positive iff `x ≠ ⊥`. -/
theorem isPositiveFrameElem_iff_ne_bot (x : L) : IsPositiveFrameElem x ↔ x ≠ ⊥ := by
  refine ⟨fun hx heq ↦ not_isPositiveFrameElem_bot (heq ▸ hx), fun hne Y hY ↦ ?_⟩
  rcases Set.eq_empty_or_nonempty Y with rfl | hnon
  · rw [sSup_empty] at hY; exact absurd (le_bot_iff.mp hY) hne
  · exact (setOverlaps_univ_iff Y).mpr hnon
end PositiveFrameElem

section CoverPositivity
variable {S : Type*}
/-- An element `a : S` is positive for `cov` if every subset `U` covering `a` is inhabited. -/
def IsCoverPositiveElem (cov : S → Set S → Prop) (a : S) : Prop :=
  ∀ U : Set S, cov a U → SetOverlaps U Set.univ

theorem isCoverPositiveElem_def (cov : S → Set S → Prop) (a : S) :
    IsCoverPositiveElem cov a ↔ ∀ U : Set S, cov a U → SetOverlaps U Set.univ := Iff.rfl

/-- Under classical logic, `a : S` is positive for `cov` iff `¬ cov a ∅`. -/
theorem isCoverPositiveElem_iff_not_cov_empty (cov : S → Set S → Prop) (a : S) :
    IsCoverPositiveElem cov a ↔ ¬ cov a ∅ := by
  refine ⟨fun h h0 ↦ let ⟨_, hm, _⟩ := h ∅ h0; hm, fun hne U hU ↦ ?_⟩
  rcases Set.eq_empty_or_nonempty U with rfl | hnon
  · exact absurd hU hne
  · exact (setOverlaps_univ_iff U).mpr hnon

/-- The subset `Pos := {a | IsCoverPositiveElem cov a}` of positive elements of `cov`. -/
def coverPosSet (cov : S → Set S → Prop) : Set S := {a | IsCoverPositiveElem cov a}

theorem coverPosSet_def (cov : S → Set S → Prop) :
    coverPosSet cov = {a | IsCoverPositiveElem cov a} := rfl

@[simp, grind =] theorem mem_coverPosSet_iff {cov : S → Set S → Prop} {a : S} :
    a ∈ coverPosSet cov ↔ IsCoverPositiveElem cov a := Iff.rfl

/-- A subset `U : Set S` is positive for `cov` if `U` overlaps `coverPosSet cov`. -/
def IsCoverPositiveSet (cov : S → Set S → Prop) (U : Set S) : Prop :=
  SetOverlaps U (coverPosSet cov)

theorem isCoverPositiveSet_def (cov : S → Set S → Prop) (U : Set S) :
    IsCoverPositiveSet cov U ↔ SetOverlaps U (coverPosSet cov) := Iff.rfl

theorem isCoverPositiveSet_iff {cov : S → Set S → Prop} {U : Set S} :
    IsCoverPositiveSet cov U ↔ ∃ a ∈ U, IsCoverPositiveElem cov a := Iff.rfl

/-- A cover relation `cov` is overt if every `a : S` is covered by `{a} ∩ coverPosSet cov`. -/
def IsOvertCover (cov : S → Set S → Prop) : Prop := ∀ a : S, cov a ({a} ∩ coverPosSet cov)

theorem isOvertCover_def (cov : S → Set S → Prop) :
    IsOvertCover cov ↔ ∀ a : S, cov a ({a} ∩ coverPosSet cov) := Iff.rfl

/-- Under classical logic, every basic cover is overt. -/
theorem IsBasicCover.isOvertCover {cov : S → Set S → Prop} (h : IsBasicCover cov) :
    IsOvertCover cov := fun a ↦ by
  classical
  by_cases ha : IsCoverPositiveElem cov a
  · exact h.mem ⟨Set.mem_singleton a, ha⟩
  · exact h.mono (Set.empty_subset _) <|
      not_not.mp ((isCoverPositiveElem_iff_not_cov_empty cov a).not.mp ha)
end CoverPositivity

namespace CoverQuotient
/-- Every class `[U]` equals the supremum of the singleton classes `mkSingleton '' U`. -/
theorem mk_eq_sSup_mkSingleton_image {𝒮 : BasicCover.{u}} (U : Set 𝒮) :
    mk U = sSup (mkSingleton '' U) :=
  le_antisymm (mk_le_iff.mpr fun u hu ↦ le_sSup ⟨u, hu, rfl⟩)
    (sSup_le fun _ ⟨_, hu, e⟩ ↦ e ▸ mk_mono (Set.singleton_subset_iff.mpr hu))

/-- In `CoverQuotient 𝒮`, a singleton class `[{a}]` is positive iff `a` is positive in `𝒮`. -/
theorem isPositiveFrameElem_mkSingleton_iff (𝒮 : BasicCover.{u}) (a : 𝒮) :
    IsPositiveFrameElem (mkSingleton a) ↔ IsCoverPositiveElem 𝒮.cov a := by
  refine ⟨fun ha U hU ↦ ?_, fun ha Y hY ↦ ?_⟩
  · obtain ⟨_, ⟨u, hu, rfl⟩, _⟩ := ha (mkSingleton '' U)
      ((mkSingleton_le_mk_iff.mpr hU).trans (mk_eq_sSup_mkSingleton_image U).le)
    exact ⟨u, hu, trivial⟩
  · have hleY : sSup Y ≤ mk ({u : 𝒮 | ∃ y ∈ Y, mkSingleton u ≤ y}) := sSup_le fun y hy ↦ by
      obtain ⟨W, rfl⟩ := exists_rep y
      exact mk_mono fun w hw ↦ ⟨mk W, hy, mkSingleton_le_mk_iff.mpr (𝒮.mem hw)⟩
    obtain ⟨_, ⟨y, hy, _⟩, _⟩ := ha _ (mkSingleton_le_mk_iff.mp (hY.trans hleY))
    exact ⟨y, hy, trivial⟩

/-- Classically, `mkSingleton a ≠ ⊥` iff `a` is positive in `𝒮`. -/
theorem mkSingleton_ne_bot_iff (𝒮 : BasicCover.{u}) (a : 𝒮) :
    mkSingleton a ≠ ⊥ ↔ IsCoverPositiveElem 𝒮.cov a := by
  rw [← isPositiveFrameElem_iff_ne_bot, isPositiveFrameElem_mkSingleton_iff]

/-- A basic cover `𝒮` is overt iff `[U] = [U ∩ Pos]` for every `U : Set 𝒮`. -/
theorem isOvertCover_iff_mk_eq_mk_inter_coverPosSet (𝒮 : BasicCover.{u}) :
    IsOvertCover 𝒮.cov ↔ ∀ U : Set 𝒮, mk U = mk (U ∩ coverPosSet 𝒮.cov) :=
  ⟨fun hovert U ↦ le_antisymm (fun a (ha : a ∈ U) ↦ 𝒮.mono
      (Set.inter_subset_inter_left _ (Set.singleton_subset_iff.mpr ha)) (hovert a))
    (mk_mono Set.inter_subset_left),
   fun heq a ↦ (mk_le_mk_iff.mp (heq {a}).le) a (Set.mem_singleton a)⟩

/-- Constructively, in an overt basic cover, `[U]` is positive iff `U` overlaps `coverPosSet`. -/
theorem isPositiveFrameElem_mk_iff_of_overt (𝒮 : BasicCover.{u}) (hovert : IsOvertCover 𝒮.cov)
    (U : Set 𝒮) : IsPositiveFrameElem (mk U) ↔ IsCoverPositiveSet 𝒮.cov U := by
  refine ⟨fun hU ↦ ?_, fun ⟨a, haU, haPos⟩ ↦
    ((isPositiveFrameElem_mkSingleton_iff 𝒮 a).mpr haPos).mono
      (mkSingleton_le_mk_iff.mpr (𝒮.mem haU))⟩
  have heq : mk U = sSup (mkSingleton '' (U ∩ coverPosSet 𝒮.cov)) := by
    rw [(isOvertCover_iff_mk_eq_mk_inter_coverPosSet 𝒮).mp hovert U, mk_eq_sSup_mkSingleton_image]
  obtain ⟨_, ⟨a, ha, rfl⟩, _⟩ := hU _ heq.le; exact ⟨a, ha.1, ha.2⟩

/-- In `CoverQuotient 𝒮`, `[U]` is positive iff `U` overlaps `coverPosSet 𝒮.cov`. -/
theorem isPositiveFrameElem_mk_iff (𝒮 : BasicCover.{u}) (U : Set 𝒮) :
    IsPositiveFrameElem (mk U) ↔ IsCoverPositiveSet 𝒮.cov U :=
  isPositiveFrameElem_mk_iff_of_overt 𝒮 𝒮.isBasicCover.isOvertCover U
end CoverQuotient

/-! ### Part 2: Terminal object, overt adjunction, and formal points -/

namespace CCov
/-- The terminal convergent cover `(PUnit, ∈)` in `CCov`. -/
def terminal : ConvergentCover.{u} := ConvergentCover.discrete PUnit.{u + 1}

@[simp, grind =] theorem cov_terminal (a : terminal.{u}) (U : Set terminal.{u}) :
    terminal.{u}.cov a U ↔ a ∈ U := Iff.rfl

/-- The unique observable `PUnit.unit` viewed as an element of `CCov.terminal`. -/
def terminalPt : terminal.{u} := PUnit.unit

theorem eq_terminalPt (x : terminal.{u}) : x = terminalPt.{u} := by cases x; rfl

/-- Total binary relation `𝒮 → terminal → Prop` representing the unique morphism to `terminal`. -/
def terminalRel (𝒮 : ConvergentCover.{u}) : 𝒮 → terminal.{u} → Prop := fun _ _ ↦ True

theorem terminalRel_def (𝒮 : ConvergentCover.{u}) : terminalRel 𝒮 = fun _ _ ↦ True := rfl

@[simp, grind =] theorem terminalRel_apply (𝒮 : ConvergentCover.{u}) (a : 𝒮)
    (b : terminal.{u}) : terminalRel 𝒮 a b ↔ True := Iff.rfl

theorem relPreimage_terminalRel (𝒮 : ConvergentCover.{u}) (W : Set terminal.{u}) :
    relPreimage (terminalRel 𝒮) W = Set.ofPred (fun _ : 𝒮 ↦ terminalPt.{u} ∈ W) := by
  ext _; simp only [mem_relPreimage, terminalRel_apply, and_true, Set.mem_ofPred_eq]
  exact ⟨fun ⟨w, hw⟩ ↦ eq_terminalPt w ▸ hw, fun h ↦ ⟨terminalPt.{u}, h⟩⟩

/-- The total relation `terminalRel 𝒮` is a convergent relation `𝒮 → terminal`. -/
theorem isConvergentRel_terminalRel (𝒮 : ConvergentCover.{u}) :
    IsConvergentRel 𝒮 terminal.{u} (terminalRel 𝒮) := by
  refine ⟨fun _ _ hUV ↦ SubsetCovers.of_subset 𝒮.isBasicCover (relPreimage_mono _ hUV),
    fun _ _ ↦ 𝒮.mem ⟨terminalPt.{u}, Set.mem_univ _, trivial⟩, fun _ _ _ ha ↦ ?_⟩
  rcases ha with ⟨_, ⟨w₁, hw₁, _⟩, _, ⟨w₂, hw₂, _⟩, _, _⟩
  exact 𝒮.mem ⟨terminalPt.{u}, ⟨terminalPt.{u}, eq_terminalPt w₁ ▸ hw₁, terminalPt.{u},
    eq_terminalPt w₂ ▸ hw₂, rfl, rfl⟩, trivial⟩

/-- The unique morphism `𝒮 ⟶ terminal` in `CCov`. -/
def toTerminal (𝒮 : ConvergentCover.{u}) : 𝒮 ⟶ terminal.{u} :=
  mkHom (terminalRel 𝒮) (isConvergentRel_terminalRel 𝒮)

/-- Uniqueness of morphisms into `terminal`: every `f : 𝒮 ⟶ terminal` equals `toTerminal 𝒮`. -/
theorem eq_toTerminal (𝒮 : ConvergentCover.{u}) (f : 𝒮 ⟶ terminal.{u}) : f = toTerminal 𝒮 := by
  induction f using homInductionOn with | _ s hs =>
  refine (hom_eq_iff hs (isConvergentRel_terminalRel 𝒮)).mpr fun W ↦
    ⟨SubsetCovers.of_subset 𝒮.isBasicCover fun _ ⟨w, hw, _⟩ ↦ ⟨w, hw, trivial⟩, fun a ha ↦ ?_⟩
  rcases ha with ⟨w, hw, _⟩
  have hW : W = Set.univ := Set.ext fun x ↦
    ⟨fun _ ↦ trivial, fun _ ↦ (eq_terminalPt x).trans (eq_terminalPt w).symm ▸ hw⟩
  rw [hW]; exact hs.top_covered a (Set.mem_univ a)

/-- `terminal` is a terminal object in `CCov`. -/
def terminalIsTerminal : CategoryTheory.Limits.IsTerminal terminal.{u} :=
  CategoryTheory.Limits.IsTerminal.ofUniqueHom toTerminal eq_toTerminal

/-- Order isomorphism `Prop ≃o CoverQuotient terminal.toBasicCover` identifying truth values with
elements of the quotient frame of `(PUnit, ∈)`. -/
def propEquivCoverQuotientTerminal : Prop ≃o CoverQuotient terminal.{u}.toBasicCover where
  toFun p := CoverQuotient.mk (𝒮 := terminal.{u}.toBasicCover) (Set.ofPred fun _ ↦ p)
  invFun := Quotient.lift (s := terminal.{u}.toBasicCover.subsetSetoid)
    (fun U : Set terminal.{u} ↦ terminalPt.{u} ∈ U)
    (fun _ _ hUV ↦ propext ⟨fun h ↦ hUV.1 terminalPt.{u} h, fun h ↦ hUV.2 terminalPt.{u} h⟩)
  left_inv _ := rfl
  right_inv q := by
    obtain ⟨U, rfl⟩ := CoverQuotient.exists_rep q
    have hset : Set.ofPred (fun _ : terminal.{u} ↦ terminalPt.{u} ∈ U) = U :=
      Set.ext fun x ↦ by rw [Set.mem_ofPred_eq, eq_terminalPt x]
    change CoverQuotient.mk (𝒮 := terminal.{u}.toBasicCover)
      (Set.ofPred fun _ : terminal.{u} ↦ terminalPt.{u} ∈ U) = CoverQuotient.mk U
    rw [hset]
  map_rel_iff' {p q} := by
    change CoverQuotient.mk (𝒮 := terminal.{u}.toBasicCover) (Set.ofPred fun _ ↦ p) ≤
        CoverQuotient.mk (Set.ofPred fun _ ↦ q) ↔ (p → q)
    rw [CoverQuotient.mk_le_mk_iff, subsetCovers_iff]
    exact ⟨fun h hp ↦ h terminalPt.{u} hp, fun h _ hp ↦ h hp⟩

@[simp] theorem propEquivCoverQuotientTerminal_apply (p : Prop) :
    propEquivCoverQuotientTerminal.{u} p =
      CoverQuotient.mk (𝒮 := terminal.{u}.toBasicCover) (Set.ofPred fun _ ↦ p) := rfl

@[simp] theorem propEquivCoverQuotientTerminal_symm_apply_mk (U : Set terminal.{u}) :
    propEquivCoverQuotientTerminal.{u}.symm
      (CoverQuotient.mk (𝒮 := terminal.{u}.toBasicCover) U) ↔ terminalPt.{u} ∈ U := Iff.rfl

/-- Frame isomorphism `Prop → CoverQuotient terminal.toBasicCover`. -/
def propToTerminalFrameHom : FrameHom Prop (CoverQuotient terminal.{u}.toBasicCover) :=
  ⟨⟨⟨propEquivCoverQuotientTerminal, map_inf _⟩, map_top _⟩, map_sSup _⟩

/-- Frame isomorphism `CoverQuotient terminal.toBasicCover → Prop`. -/
def terminalToPropFrameHom : FrameHom (CoverQuotient terminal.{u}.toBasicCover) Prop :=
  ⟨⟨⟨propEquivCoverQuotientTerminal.symm, map_inf _⟩, map_top _⟩, map_sSup _⟩

/-- Canonical frame homomorphism `!^* : Prop → CoverQuotient 𝒮.toBasicCover` sending a proposition
`p` to `[{a : 𝒮 | p}]`. -/
def propToQuotientFrameHom (𝒮 : ConvergentCover.{u}) :
    FrameHom Prop (CoverQuotient 𝒮.toBasicCover) :=
  (toFrameHom (toTerminal 𝒮)).comp propToTerminalFrameHom

@[simp] theorem propToQuotientFrameHom_apply (𝒮 : ConvergentCover.{u}) (p : Prop) :
    propToQuotientFrameHom 𝒮 p =
      CoverQuotient.mk (𝒮 := 𝒮.toBasicCover) (Set.ofPred fun _ ↦ p) := by
  change CoverQuotient.mk (relPreimage (terminalRel 𝒮) (Set.ofPred fun _ ↦ p)) = _
  rw [relPreimage_terminalRel]; rfl

/-- `propToQuotientFrameHom 𝒮` agrees with `toFrameHom (toTerminal 𝒮)` via
`propEquivCoverQuotientTerminal`. -/
theorem propToQuotientFrameHom_eq_toFrameHom_toTerminal (𝒮 : ConvergentCover.{u}) (p : Prop) :
    propToQuotientFrameHom 𝒮 p =
      toFrameHom (toTerminal 𝒮) (propEquivCoverQuotientTerminal.{u} p) := rfl

/-- Uniqueness of frame homomorphisms from `Prop`. -/
theorem eq_propToQuotientFrameHom (𝒮 : ConvergentCover.{u})
    (φ : FrameHom Prop (CoverQuotient 𝒮.toBasicCover)) : φ = propToQuotientFrameHom 𝒮 := by
  classical
  ext p; by_cases hp : p
  · rw [show p = ⊤ from eq_true hp, map_top, map_top]
  · rw [show p = ⊥ from eq_false hp, map_bot, map_bot]
end CCov

namespace CoverQuotient
/-- Positivity predicate `CoverQuotient 𝒮 → Prop`, sending `x` to `IsPositiveFrameElem x`. -/
def quotientPosPred (𝒮 : BasicCover.{u}) (x : CoverQuotient 𝒮) : Prop := IsPositiveFrameElem x

theorem quotientPosPred_def (𝒮 : BasicCover.{u}) (x : CoverQuotient 𝒮) :
    quotientPosPred 𝒮 x ↔ IsPositiveFrameElem x := Iff.rfl

@[simp] theorem quotientPosPred_mk_iff (𝒮 : BasicCover.{u}) (U : Set 𝒮) :
    quotientPosPred 𝒮 (mk U) ↔ IsCoverPositiveSet 𝒮.cov U := isPositiveFrameElem_mk_iff 𝒮 U

theorem quotientPosPred_iff_ne_bot (𝒮 : BasicCover.{u}) (x : CoverQuotient 𝒮) :
    quotientPosPred 𝒮 x ↔ x ≠ ⊥ := isPositiveFrameElem_iff_ne_bot x
end CoverQuotient

section OvertAdjunction
/-- Constructive overt adjunction: if `𝒮` is overt, then `CoverQuotient.quotientPosPred` is left
adjoint to `CCov.propToQuotientFrameHom 𝒮`. -/
theorem gc_quotientPosPred_propToQuotientFrameHom_of_overt (𝒮 : ConvergentCover.{u})
    (hovert : IsOvertCover 𝒮.cov) :
    GaloisConnection (CoverQuotient.quotientPosPred 𝒮.toBasicCover)
      (CCov.propToQuotientFrameHom 𝒮) := by
  intro x p; obtain ⟨U, rfl⟩ := CoverQuotient.exists_rep x
  rw [CCov.propToQuotientFrameHom_apply]
  change (CoverQuotient.quotientPosPred 𝒮.toBasicCover (CoverQuotient.mk U) → p) ↔
    CoverQuotient.mk (𝒮 := 𝒮.toBasicCover) U ≤ CoverQuotient.mk (Set.ofPred fun _ ↦ p)
  rw [CoverQuotient.quotientPosPred_def,
    CoverQuotient.isPositiveFrameElem_mk_iff_of_overt 𝒮.toBasicCover hovert U]
  refine ⟨fun h ↦ ?_, fun hle ⟨a, haU, haPos⟩ ↦ ?_⟩
  · rw [(CoverQuotient.isOvertCover_iff_mk_eq_mk_inter_coverPosSet 𝒮.toBasicCover).mp hovert U]
    exact CoverQuotient.mk_mono fun a ha ↦ h ⟨a, ha.1, ha.2⟩
  · obtain ⟨_, hp, _⟩ := haPos _ (CoverQuotient.mk_le_mk_iff.mp hle a haU); exact hp

/-- Overt Galois adjunction: `CoverQuotient.quotientPosPred` is left adjoint to
`CCov.propToQuotientFrameHom 𝒮`. -/
theorem gc_quotientPosPred_propToQuotientFrameHom (𝒮 : ConvergentCover.{u}) :
    GaloisConnection (CoverQuotient.quotientPosPred 𝒮.toBasicCover)
      (CCov.propToQuotientFrameHom 𝒮) :=
  gc_quotientPosPred_propToQuotientFrameHom_of_overt 𝒮 𝒮.isBasicCover.isOvertCover

/-- Any left adjoint `pos` to `CCov.propToQuotientFrameHom 𝒮` coincides pointwise with
`IsPositiveFrameElem` (`CoverQuotient.quotientPosPred`). -/
theorem leftAdjoint_propToQuotientFrameHom_iff (𝒮 : ConvergentCover.{u})
    {pos : CoverQuotient 𝒮.toBasicCover → Prop}
    (hgc : GaloisConnection pos (CCov.propToQuotientFrameHom 𝒮))
    (x : CoverQuotient 𝒮.toBasicCover) :
    pos x ↔ CoverQuotient.quotientPosPred 𝒮.toBasicCover x := by
  refine ⟨fun hpx Y hY ↦ ?_, fun hx ↦ ?_⟩
  · let p : Prop := SetOverlaps Y Set.univ
    have htop : sSup Y ≤ CCov.propToQuotientFrameHom 𝒮 p := sSup_le fun y hy ↦ by
      have heq : CCov.propToQuotientFrameHom 𝒮 p = ⊤ := by
        rw [CCov.propToQuotientFrameHom_apply, CoverQuotient.top_eq_mk_univ]
        congr 1; ext _; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact ⟨y, hy, trivial⟩
      rw [heq]; exact le_top
    exact (hgc x p).mpr (hY.trans htop) hpx
  · have hunit : x ≤ sSup (CoverQuotient.mkSingleton '' Set.ofPred (fun _ : 𝒮 ↦ pos x)) := by
      rw [← CoverQuotient.mk_eq_sSup_mkSingleton_image, ← CCov.propToQuotientFrameHom_apply]
      exact hgc.le_u_l x
    obtain ⟨_, ⟨_, hpx, rfl⟩, _⟩ := hx _ hunit; exact hpx

/-- Constructive equivalence: a convergent cover `𝒮` is overt iff `CCov.propToQuotientFrameHom 𝒮`
admits a left adjoint `CoverQuotient 𝒮.toBasicCover → Prop`. -/
theorem isOvertCover_iff_exists_leftAdjoint_propToQuotientFrameHom (𝒮 : ConvergentCover.{u}) :
    IsOvertCover 𝒮.cov ↔
      ∃ pos : CoverQuotient 𝒮.toBasicCover → Prop,
        GaloisConnection pos (CCov.propToQuotientFrameHom 𝒮) := by
  refine ⟨fun hovert ↦ ⟨CoverQuotient.quotientPosPred 𝒮.toBasicCover,
    gc_quotientPosPred_propToQuotientFrameHom_of_overt 𝒮 hovert⟩, fun ⟨pos, hgc⟩ a ↦ ?_⟩
  let W : Set 𝒮 := Set.ofPred fun _ ↦ pos (CoverQuotient.mkSingleton a)
  have hunit : 𝒮.cov a W := CoverQuotient.mkSingleton_le_mk_iff.mp <| by
    rw [← CCov.propToQuotientFrameHom_apply]; exact hgc.le_u_l (CoverQuotient.mkSingleton a)
  refine 𝒮.isBasicCover.trans (𝒮.convergent a {a} W (𝒮.isBasicCover.refl a) hunit)
    fun c ⟨u, hu, _, hbW, hcu, _⟩ ↦ ?_
  have haPos : IsCoverPositiveElem 𝒮.cov a :=
    (CoverQuotient.isPositiveFrameElem_mkSingleton_iff 𝒮.toBasicCover a).mp <|
      (leftAdjoint_propToQuotientFrameHom_iff 𝒮 hgc (CoverQuotient.mkSingleton a)).mp hbW
  exact 𝒮.isBasicCover.mono (Set.singleton_subset_iff.mpr ⟨Set.mem_singleton a, haPos⟩)
    (Set.mem_singleton_iff.mp hu ▸ hcu)

/-- Frobenius reciprocity: `quotientPosPred (x ⊓ !^* p) ↔ quotientPosPred x ∧ p`. -/
theorem quotientPosPred_inf_propToQuotientFrameHom (𝒮 : ConvergentCover.{u})
    (x : CoverQuotient 𝒮.toBasicCover) (p : Prop) :
    CoverQuotient.quotientPosPred 𝒮.toBasicCover (x ⊓ CCov.propToQuotientFrameHom 𝒮 p) ↔
      CoverQuotient.quotientPosPred 𝒮.toBasicCover x ∧ p := by
  have hgc := gc_quotientPosPred_propToQuotientFrameHom 𝒮
  refine ⟨fun h ↦ ⟨hgc.monotone_l inf_le_left h, hgc.l_u_le p (hgc.monotone_l inf_le_right h)⟩,
    fun ⟨hx, hp⟩ ↦ ?_⟩
  have htop : CCov.propToQuotientFrameHom 𝒮 p = ⊤ := by
    rw [CCov.propToQuotientFrameHom_apply, CoverQuotient.top_eq_mk_univ]
    congr 1; ext _; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact hp
  rwa [htop, inf_top_eq]
end OvertAdjunction

/-! ### Formal points of a convergent cover -/

section FormalPoints
/-- A subset `α : Set 𝒮` is a formal point of a convergent cover `𝒮` if it is inhabited,
`↓`-filtered, and splitting (completely prime). -/
def IsFormalPoint (𝒮 : ConvergentCover.{u}) (α : Set 𝒮) : Prop :=
  α.Nonempty ∧
    (∀ a ∈ α, ∀ b ∈ α, ∃ c ∈ α, 𝒮.cov c {a} ∧ 𝒮.cov c {b}) ∧
    ∀ a ∈ α, ∀ U : Set 𝒮, 𝒮.cov a U → ∃ u ∈ U, u ∈ α

theorem isFormalPoint_def (𝒮 : ConvergentCover.{u}) (α : Set 𝒮) : IsFormalPoint 𝒮 α ↔
    α.Nonempty ∧ (∀ a ∈ α, ∀ b ∈ α, ∃ c ∈ α, 𝒮.cov c {a} ∧ 𝒮.cov c {b}) ∧
      ∀ a ∈ α, ∀ U : Set 𝒮, 𝒮.cov a U → ∃ u ∈ U, u ∈ α := Iff.rfl

theorem IsFormalPoint.nonempty {𝒮 : ConvergentCover.{u}} {α : Set 𝒮} (h : IsFormalPoint 𝒮 α) :
    α.Nonempty := h.1

theorem IsFormalPoint.down_filtered {𝒮 : ConvergentCover.{u}} {α : Set 𝒮}
    (h : IsFormalPoint 𝒮 α) {a b : 𝒮} (ha : a ∈ α) (hb : b ∈ α) :
    ∃ c ∈ α, 𝒮.cov c {a} ∧ 𝒮.cov c {b} := h.2.1 a ha b hb

theorem IsFormalPoint.splitting {𝒮 : ConvergentCover.{u}} {α : Set 𝒮}
    (h : IsFormalPoint 𝒮 α) {a : 𝒮} (ha : a ∈ α) {U : Set 𝒮} (hU : 𝒮.cov a U) :
    ∃ u ∈ U, u ∈ α := h.2.2 a ha U hU

/-- A bundled formal point of a convergent cover `𝒮`. -/
@[ext] structure FormalPoint (𝒮 : ConvergentCover.{u}) : Type u where
  /-- The underlying subset of basic observables belonging to the formal point. -/
  carrier : Set 𝒮
  /-- Proof that `carrier` is inhabited, `↓`-filtered, and splitting. -/
  isFormalPoint : IsFormalPoint 𝒮 carrier

namespace FormalPoint
variable {𝒮 : ConvergentCover.{u}}
/-- The relation `CCov.terminal → 𝒮 → Prop` associated to a formal point `α`. -/
def toRel (α : FormalPoint 𝒮) : CCov.terminal.{u} → 𝒮 → Prop := fun _ a ↦ a ∈ α.carrier

@[simp, grind =] theorem toRel_apply (α : FormalPoint 𝒮) (x : CCov.terminal.{u}) (a : 𝒮) :
    α.toRel x a ↔ a ∈ α.carrier := Iff.rfl

/-- Convergent relations `terminal → 𝒮` correspond exactly to formal points of `𝒮`. -/
theorem isConvergentRel_terminal_iff (s : CCov.terminal.{u} → 𝒮 → Prop) :
    IsConvergentRel CCov.terminal.{u} 𝒮 s ↔ IsFormalPoint 𝒮 {a : 𝒮 | s CCov.terminalPt.{u} a} := by
  refine ⟨fun ⟨hresp, htop, hdown⟩ ↦ ⟨?_, fun a ha b hb ↦ ?_, fun a ha U hU ↦ ?_⟩,
    fun ⟨⟨a₀, ha₀⟩, hfilt, hsplit⟩ ↦ ⟨fun _ V hUV x ⟨a, haU, hsa⟩ ↦ ?_,
      fun x _ ↦ ?_, fun _ _ x hx ↦ ?_⟩⟩
  · obtain ⟨a, _, ha⟩ := htop CCov.terminalPt.{u} (Set.mem_univ _); exact ⟨a, ha⟩
  · have hmem : CCov.terminalPt.{u} ∈
        coverDown CCov.terminal.{u}.cov (relPreimage s {a}) (relPreimage s {b}) :=
      ⟨CCov.terminalPt.{u}, ⟨a, rfl, ha⟩, CCov.terminalPt.{u}, ⟨b, rfl, hb⟩, rfl, rfl⟩
    obtain ⟨c, ⟨_, hu, _, hv, hcu, hcv⟩, hsc⟩ := hdown {a} {b} CCov.terminalPt.{u} hmem
    exact ⟨c, hsc, Set.mem_singleton_iff.mp hu ▸ hcu, Set.mem_singleton_iff.mp hv ▸ hcv⟩
  · obtain ⟨u, huU, hsu⟩ := hresp {a} U ((SubsetCovers.singleton_left_iff 𝒮.cov a U).mpr hU)
      CCov.terminalPt.{u} ⟨a, rfl, ha⟩; exact ⟨u, huU, hsu⟩
  · rw [CCov.eq_terminalPt x] at hsa ⊢
    obtain ⟨v, hvV, hsv⟩ := hsplit a hsa V (hUV a haU); exact ⟨v, hvV, hsv⟩
  · rw [CCov.eq_terminalPt x]; exact ⟨a₀, Set.mem_univ _, ha₀⟩
  · rw [CCov.eq_terminalPt x]
    rcases hx with ⟨x₁, ⟨a, haU, hsa⟩, x₂, ⟨b, hbV, hsb⟩, _, _⟩
    rw [CCov.eq_terminalPt x₁] at hsa; rw [CCov.eq_terminalPt x₂] at hsb
    obtain ⟨c, hsc, hca, hcb⟩ := hfilt a hsa b hsb
    exact ⟨c, ⟨a, haU, b, hbV, hca, hcb⟩, hsc⟩

/-- Morphisms `CCov.terminal ⟶ 𝒮` have unique relation representatives. -/
theorem coverRelEquiv_terminal_iff {s s' : CCov.terminal.{u} → 𝒮 → Prop} :
    CoverRelEquiv CCov.terminal.{u}.toBasicCover 𝒮.toBasicCover s s' ↔ s = s' := by
  refine ⟨fun heq ↦ funext fun x ↦ funext fun a ↦ ?_, fun h ↦ h ▸ coverRelEquiv_refl _ _ s⟩
  rw [CCov.eq_terminalPt x]
  exact propext
    ⟨fun h ↦ let ⟨_, hb, hsb⟩ := (heq {a}).1 CCov.terminalPt.{u} ⟨a, rfl, h⟩
        Set.mem_singleton_iff.mp hb ▸ hsb,
     fun h ↦ let ⟨_, hb, hsb⟩ := (heq {a}).2 CCov.terminalPt.{u} ⟨a, rfl, h⟩
        Set.mem_singleton_iff.mp hb ▸ hsb⟩

/-- Send a formal point `α` to its representing morphism `CCov.terminal ⟶ 𝒮` in `CCov`. -/
def toHomFromTerminal (α : FormalPoint 𝒮) : CCov.terminal.{u} ⟶ 𝒮 :=
  CCov.mkHom α.toRel ((isConvergentRel_terminal_iff α.toRel).mpr α.isFormalPoint)

/-- Extract the unique formal point represented by a morphism `CCov.terminal ⟶ 𝒮`. -/
def ofHomFromTerminal (f : CCov.terminal.{u} ⟶ 𝒮) : FormalPoint 𝒮 :=
  Quotient.lift (s := CCov.relSetoid CCov.terminal.{u} 𝒮)
    (fun x ↦ ⟨{a : 𝒮 | x.val CCov.terminalPt.{u} a},
      (isConvergentRel_terminal_iff x.val).mp x.property⟩)
    (fun x y (hxy : CoverRelEquiv _ _ _ _) ↦ FormalPoint.ext <| by
      dsimp only; rw [coverRelEquiv_terminal_iff.mp hxy]) f

/-- Canonical bijection between formal points of `𝒮` and morphisms `CCov.terminal ⟶ 𝒮` in `CCov`.
-/
def equivHomFromTerminal (𝒮 : ConvergentCover.{u}) :
    FormalPoint 𝒮 ≃ (CCov.terminal.{u} ⟶ 𝒮) where
  toFun := toHomFromTerminal; invFun := ofHomFromTerminal
  left_inv _ := FormalPoint.ext rfl
  right_inv f := by
    induction f using CCov.homInductionOn with | _ s hs =>
    refine (CCov.hom_eq_iff _ hs).mpr (coverRelEquiv_terminal_iff.mpr ?_)
    funext x a; change s CCov.terminalPt.{u} a = s x a; rw [CCov.eq_terminalPt x]

@[simp] theorem equivHomFromTerminal_apply (𝒮 : ConvergentCover.{u}) (α : FormalPoint 𝒮) :
    equivHomFromTerminal 𝒮 α =
      CCov.mkHom α.toRel ((isConvergentRel_terminal_iff α.toRel).mpr α.isFormalPoint) := rfl

@[simp] theorem mem_equivHomFromTerminal_symm_mkHom (𝒮 : ConvergentCover.{u})
    (s : CCov.terminal.{u} → 𝒮 → Prop) (hs : IsConvergentRel CCov.terminal.{u} 𝒮 s) (a : 𝒮) :
    a ∈ ((equivHomFromTerminal 𝒮).symm (CCov.mkHom s hs)).carrier ↔ s CCov.terminalPt.{u} a :=
  Iff.rfl

/-- Canonical bijection between formal points of `𝒮` and frame homomorphisms
`CoverQuotient 𝒮.toBasicCover → Prop`. -/
def equivFrameHomProp (𝒮 : ConvergentCover.{u}) :
    FormalPoint 𝒮 ≃ FrameHom (CoverQuotient 𝒮.toBasicCover) Prop where
  toFun α := CCov.terminalToPropFrameHom.{u}.comp (CCov.toFrameHom (equivHomFromTerminal 𝒮 α))
  invFun ξ :=
    (equivHomFromTerminal 𝒮).symm (CCov.ofFrameHom (CCov.propToTerminalFrameHom.{u}.comp ξ))
  left_inv α := by
    dsimp only
    have hcomp : CCov.propToTerminalFrameHom.{u}.comp (CCov.terminalToPropFrameHom.{u}.comp
        (CCov.toFrameHom (equivHomFromTerminal 𝒮 α))) =
        CCov.toFrameHom (equivHomFromTerminal 𝒮 α) := FrameHom.ext fun _ ↦
      CCov.propEquivCoverQuotientTerminal.{u}.apply_symm_apply _
    rw [hcomp, CCov.ofFrameHom_toFrameHom, (equivHomFromTerminal 𝒮).symm_apply_apply]
  right_inv ξ := FrameHom.ext fun x ↦ by
    change CCov.propEquivCoverQuotientTerminal.{u}.symm
      (CCov.toFrameHom (equivHomFromTerminal 𝒮 ((equivHomFromTerminal 𝒮).symm
        (CCov.ofFrameHom (CCov.propToTerminalFrameHom.{u}.comp ξ)))) x) = ξ x
    rw [(equivHomFromTerminal 𝒮).apply_symm_apply, CCov.toFrameHom_ofFrameHom]
    exact CCov.propEquivCoverQuotientTerminal.{u}.symm_apply_apply (ξ x)

@[simp] theorem equivFrameHomProp_apply_mk (𝒮 : ConvergentCover.{u}) (α : FormalPoint 𝒮)
    (U : Set 𝒮) :
    equivFrameHomProp 𝒮 α (CoverQuotient.mk U) ↔ SetOverlaps α.carrier U := by
  change CCov.terminalPt.{u} ∈ relPreimage α.toRel U ↔ SetOverlaps α.carrier U
  exact ⟨fun ⟨a, haU, haα⟩ ↦ ⟨a, haα, haU⟩, fun ⟨a, haα, haU⟩ ↦ ⟨a, haU, haα⟩⟩

@[simp] theorem mem_equivFrameHomProp_symm_iff (𝒮 : ConvergentCover.{u})
    (ξ : FrameHom (CoverQuotient 𝒮.toBasicCover) Prop) (a : 𝒮) :
    a ∈ ((equivFrameHomProp 𝒮).symm ξ).carrier ↔ ξ (CoverQuotient.mkSingleton a) := by
  change CoverQuotient.mkSingleton CCov.terminalPt.{u} ≤
    CCov.propEquivCoverQuotientTerminal.{u} (ξ (CoverQuotient.mkSingleton a)) ↔ _
  rw [CCov.propEquivCoverQuotientTerminal_apply, CoverQuotient.mkSingleton_le_mk_iff]; rfl

/-- Compatibility between `equivHomFromTerminal` and `equivFrameHomProp` via `CCov.toFrameHom`. -/
theorem toFrameHom_equivHomFromTerminal_eq (α : FormalPoint 𝒮)
    (x : CoverQuotient 𝒮.toBasicCover) :
    CCov.propEquivCoverQuotientTerminal.{u}.symm
      (CCov.toFrameHom (equivHomFromTerminal 𝒮 α) x) ↔ equivFrameHomProp 𝒮 α x := Iff.rfl
end FormalPoint
end FormalPoints

/-! ### Part 3: Basic topologies and positive topologies -/

section SplittingSubsets
variable {S : Type*}
/-- A subset `W : Set S` is splitting if whenever `a ∈ W` and `cov a U`, `W` overlaps `U`. -/
def IsSplittingSubset (cov : S → Set S → Prop) (W : Set S) : Prop :=
  ∀ a ∈ W, ∀ U : Set S, cov a U → SetOverlaps W U

theorem isSplittingSubset_def (cov : S → Set S → Prop) (W : Set S) :
    IsSplittingSubset cov W ↔ ∀ a ∈ W, ∀ U : Set S, cov a U → SetOverlaps W U := Iff.rfl

theorem isSplittingSubset_iff {cov : S → Set S → Prop} {W : Set S} :
    IsSplittingSubset cov W ↔ ∀ a ∈ W, ∀ U : Set S, cov a U → ∃ u ∈ W, u ∈ U := Iff.rfl

theorem isSplittingSubset_empty (cov : S → Set S → Prop) : IsSplittingSubset cov ∅ :=
  fun _ h ↦ False.elim h

/-- Arbitrary set unions of splitting subsets are splitting. -/
theorem isSplittingSubset_sUnion {cov : S → Set S → Prop} {ℱ : Set (Set S)}
    (hℱ : ∀ W ∈ ℱ, IsSplittingSubset cov W) : IsSplittingSubset cov (⋃₀ ℱ) :=
  fun a ⟨W, hW, haW⟩ U hU ↦ let ⟨u, huW, huU⟩ := hℱ W hW a haW U hU; ⟨u, ⟨W, hW, huW⟩, huU⟩

/-- Arbitrary indexed unions of splitting subsets are splitting. -/
theorem isSplittingSubset_iUnion {cov : S → Set S → Prop} {ι : Sort*} {W : ι → Set S}
    (hW : ∀ i, IsSplittingSubset cov (W i)) : IsSplittingSubset cov (⋃ i, W i) := fun a ha U hU ↦ by
  obtain ⟨i, hai⟩ := Set.mem_iUnion.mp ha; obtain ⟨u, hui, huU⟩ := hW i a hai U hU
  exact ⟨u, Set.mem_iUnion.mpr ⟨i, hui⟩, huU⟩

/-- Every formal point of a convergent cover is a splitting subset. -/
theorem IsFormalPoint.isSplittingSubset {𝒮 : ConvergentCover.{u}} {α : Set 𝒮}
    (h : IsFormalPoint 𝒮 α) : IsSplittingSubset 𝒮.cov α :=
  fun _ ha _ hU ↦ let ⟨u, huU, huα⟩ := h.splitting ha hU; ⟨u, huα, huU⟩

/-- For an overt basic cover, `coverPosSet cov` is a splitting subset. -/
theorem IsOvertCover.isSplittingSubset_coverPosSet {cov : S → Set S → Prop}
    (hcov : IsBasicCover cov) (hovert : IsOvertCover cov) :
    IsSplittingSubset cov (coverPosSet cov) := fun a ha U hU ↦ by
  have hcov' : cov a (U ∩ coverPosSet cov) := hcov.trans hU fun u hu ↦
    hcov.mono (Set.inter_subset_inter_left _ (Set.singleton_subset_iff.mpr hu)) (hovert u)
  obtain ⟨u, ⟨huU, huPos⟩, _⟩ := ha (U ∩ coverPosSet cov) hcov'; exact ⟨u, huPos, huU⟩
end SplittingSubsets

section PositivityRelation
variable {S : Type*}
/-- A positivity relation `pos : S → Set S → Prop` satisfies coreflexivity (`pos a V → a ∈ V`) and
cotransitivity (`pos a V → (∀ b, pos b V → b ∈ W) → pos a W`). -/
def IsPositivityRel (pos : S → Set S → Prop) : Prop :=
  (∀ a V, pos a V → a ∈ V) ∧ ∀ a V W, pos a V → (∀ b, pos b V → b ∈ W) → pos a W

theorem isPositivityRel_def (pos : S → Set S → Prop) : IsPositivityRel pos ↔
    (∀ a V, pos a V → a ∈ V) ∧ ∀ a V W, pos a V → (∀ b, pos b V → b ∈ W) → pos a W := Iff.rfl

theorem IsPositivityRel.corefl {pos : S → Set S → Prop} (h : IsPositivityRel pos)
    {a : S} {V : Set S} (ha : pos a V) : a ∈ V := h.1 a V ha

theorem IsPositivityRel.cotrans {pos : S → Set S → Prop} (h : IsPositivityRel pos)
    {a : S} {V W : Set S} (ha : pos a V) (hVW : ∀ b, pos b V → b ∈ W) : pos a W :=
  h.2 a V W ha hVW

theorem IsPositivityRel.mono {pos : S → Set S → Prop} (h : IsPositivityRel pos)
    {a : S} {V W : Set S} (hVW : V ⊆ W) (ha : pos a V) : pos a W :=
  h.cotrans ha fun _ hb ↦ hVW (h.corefl hb)

/-- The reduction (interior) operator `rest(V) = {b | pos b V}` induced by `pos`. -/
def posRest (pos : S → Set S → Prop) (V : Set S) : Set S := {b | pos b V}

theorem posRest_def (pos : S → Set S → Prop) (V : Set S) : posRest pos V = {b | pos b V} := rfl

@[simp, grind =] theorem mem_posRest_iff {pos : S → Set S → Prop} {V : Set S} {b : S} :
    b ∈ posRest pos V ↔ pos b V := Iff.rfl

/-- `pos` is a positivity relation iff `posRest pos` is an interior operator on `Set S`. -/
theorem isPositivityRel_iff_interior_op (pos : S → Set S → Prop) : IsPositivityRel pos ↔
    (∀ V, posRest pos V ⊆ V) ∧ Monotone (posRest pos) ∧
      ∀ V, posRest pos (posRest pos V) = posRest pos V := by
  refine ⟨fun h ↦ ⟨fun _ _ hb ↦ h.corefl hb, fun _ _ hVW _ hb ↦ h.mono hVW hb, fun _ ↦
    Set.Subset.antisymm (fun _ hb ↦ h.corefl hb) (fun _ hb ↦ h.cotrans hb fun _ hc ↦ hc)⟩,
    fun ⟨hdef, hmono, hidem⟩ ↦ ⟨fun _ V ha ↦ hdef V ha, fun _ V _ ha hVW ↦
      hmono (fun b hb ↦ hVW b hb) (by rw [hidem]; exact ha)⟩⟩

/-- A positivity relation `pos` is compatible with `cov` if `pos a V` and `cov a U` imply
`∃ u ∈ U, pos u V`. -/
def IsCompatiblePositivity (cov pos : S → Set S → Prop) : Prop :=
  ∀ a U V, pos a V → cov a U → ∃ u ∈ U, pos u V

theorem isCompatiblePositivity_def (cov pos : S → Set S → Prop) :
    IsCompatiblePositivity cov pos ↔ ∀ a U V, pos a V → cov a U → ∃ u ∈ U, pos u V := Iff.rfl

/-- `pos` is compatible with `cov` iff `posRest pos V` is a splitting subset for every `V`. -/
theorem isCompatiblePositivity_iff_isSplittingSubset_posRest (cov pos : S → Set S → Prop) :
    IsCompatiblePositivity cov pos ↔ ∀ V : Set S, IsSplittingSubset cov (posRest pos V) :=
  ⟨fun h V a ha U hU ↦ let ⟨u, huU, hup⟩ := h a U V ha hU; ⟨u, hup, huU⟩,
    fun h a U V ha hU ↦ let ⟨u, hup, huU⟩ := h V a ha U hU; ⟨u, huU, hup⟩⟩
end PositivityRelation

/-- A bundled basic topology `(S, ◁, ⋉)`: a `BasicCover` with a compatible positivity relation. -/
structure BasicTopology : Type (u + 1) extends BasicCover.{u} where
  /-- The positivity relation between elements and subsets of `carrier`. -/
  pos : carrier → Set carrier → Prop
  /-- Proof that `pos` is a positivity relation. -/
  isPositivity : IsPositivityRel pos
  /-- Proof that `pos` is compatible with `cov`. -/
  compatible : IsCompatiblePositivity cov pos

/-- Coerce a `BasicTopology` to its underlying carrier type. -/
instance : CoeSort BasicTopology.{u} (Type u) := ⟨fun 𝒯 ↦ 𝒯.carrier⟩

/-- A bundled positive topology `(S, ◁, ⋉)`: a `ConvergentCover` with a compatible positivity
relation. -/
structure PositiveTopology : Type (u + 1) extends ConvergentCover.{u} where
  /-- The positivity relation between elements and subsets of `carrier`. -/
  pos : carrier → Set carrier → Prop
  /-- Proof that `pos` is a positivity relation. -/
  isPositivity : IsPositivityRel pos
  /-- Proof that `pos` is compatible with `cov`. -/
  compatible : IsCompatiblePositivity cov pos

/-- Coerce a `PositiveTopology` to its underlying carrier type. -/
instance : CoeSort PositiveTopology.{u} (Type u) := ⟨fun 𝒯 ↦ 𝒯.carrier⟩

namespace PositiveTopology
/-- Forget convergence to obtain the underlying `BasicTopology`. -/
def toBasicTopology (𝒯 : PositiveTopology.{u}) : BasicTopology.{u} :=
  ⟨𝒯.toBasicCover, 𝒯.pos, 𝒯.isPositivity, 𝒯.compatible⟩

@[simp] theorem toBasicTopology_cov (𝒯 : PositiveTopology.{u}) (a : 𝒯) (U : Set 𝒯) :
    𝒯.toBasicTopology.cov a U ↔ 𝒯.cov a U := Iff.rfl

@[simp] theorem toBasicTopology_pos (𝒯 : PositiveTopology.{u}) (a : 𝒯) (V : Set 𝒯) :
    𝒯.toBasicTopology.pos a V ↔ 𝒯.pos a V := Iff.rfl
end PositiveTopology

section MaximalPositivity
variable {S : Type*}
/-- The maximal positivity relation `⋉_max`: `a ⋉_max V` iff `∃ W ⊆ V` splitting with `a ∈ W`. -/
def maxPositivityRel (cov : S → Set S → Prop) (a : S) (V : Set S) : Prop :=
  ∃ W ⊆ V, IsSplittingSubset cov W ∧ a ∈ W

theorem maxPositivityRel_def (cov : S → Set S → Prop) (a : S) (V : Set S) :
    maxPositivityRel cov a V ↔ ∃ W ⊆ V, IsSplittingSubset cov W ∧ a ∈ W := Iff.rfl

@[simp, grind =] theorem maxPositivityRel_iff {cov : S → Set S → Prop} {a : S} {V : Set S} :
    maxPositivityRel cov a V ↔ ∃ W ⊆ V, IsSplittingSubset cov W ∧ a ∈ W := Iff.rfl

theorem posRest_maxPositivityRel_eq_sUnion (cov : S → Set S → Prop) (V : Set S) :
    posRest (maxPositivityRel cov) V = ⋃₀ {W : Set S | W ⊆ V ∧ IsSplittingSubset cov W} := by
  ext _; simp only [mem_posRest_iff, maxPositivityRel_iff, Set.mem_sUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨W, hWV, hW, ha⟩ ↦ ⟨W, ⟨hWV, hW⟩, ha⟩, fun ⟨W, ⟨hWV, hW⟩, ha⟩ ↦ ⟨W, hWV, hW, ha⟩⟩

/-- `maxPositivityRel cov` is always a positivity relation. -/
theorem isPositivityRel_maxPositivityRel (cov : S → Set S → Prop) :
    IsPositivityRel (maxPositivityRel cov) :=
  ⟨fun _ _ ⟨_, hWV, _, haW⟩ ↦ hWV haW,
   fun _ _ _ ⟨W, hWV, hW, haW⟩ hVT ↦ ⟨W, fun b hbW ↦ hVT b ⟨W, hWV, hW, hbW⟩, hW, haW⟩⟩

/-- `maxPositivityRel cov` is always compatible with `cov`. -/
theorem isCompatiblePositivity_maxPositivityRel (cov : S → Set S → Prop) :
    IsCompatiblePositivity cov (maxPositivityRel cov) :=
  fun a U _ ⟨W, hWV, hW, haW⟩ hU ↦ let ⟨u, huW, huU⟩ := hW a haW U hU; ⟨u, huU, W, hWV, hW, huW⟩

/-- Maximality: every compatible positivity relation `pos` implies `maxPositivityRel cov`. -/
theorem le_maxPositivityRel {cov pos : S → Set S → Prop} (hpos : IsPositivityRel pos)
    (hcomp : IsCompatiblePositivity cov pos) {a : S} {V : Set S} (h : pos a V) :
    maxPositivityRel cov a V :=
  ⟨posRest pos V, fun _ hb ↦ hpos.corefl hb,
    (isCompatiblePositivity_iff_isSplittingSubset_posRest cov pos).mp hcomp V, h⟩

/-- Any element satisfying `maxPositivityRel cov a Set.univ` is cover-positive. -/
theorem maxPositivityRel_univ_imp_isCoverPositiveElem {cov : S → Set S → Prop} {a : S}
    (h : maxPositivityRel cov a Set.univ) : IsCoverPositiveElem cov a :=
  fun U hU ↦ let ⟨_, _, hW, haW⟩ := h; let ⟨u, _, huU⟩ := hW a haW U hU; ⟨u, huU, trivial⟩

/-- Constructively, for an overt basic cover, `a ⋉_max Set.univ ↔ a ∈ coverPosSet cov`. -/
theorem maxPositivityRel_univ_iff_of_overt {cov : S → Set S → Prop} (hcov : IsBasicCover cov)
    (hovert : IsOvertCover cov) (a : S) :
    maxPositivityRel cov a Set.univ ↔ IsCoverPositiveElem cov a :=
  ⟨maxPositivityRel_univ_imp_isCoverPositiveElem, fun ha ↦
    ⟨coverPosSet cov, Set.subset_univ _, hovert.isSplittingSubset_coverPosSet hcov, ha⟩⟩

/-- For any basic cover (classically overt), `a ⋉_max Set.univ ↔ IsCoverPositiveElem cov a`. -/
theorem maxPositivityRel_univ_iff {cov : S → Set S → Prop} (hcov : IsBasicCover cov) (a : S) :
    maxPositivityRel cov a Set.univ ↔ IsCoverPositiveElem cov a :=
  maxPositivityRel_univ_iff_of_overt hcov hcov.isOvertCover a
end MaximalPositivity

/-- Equip a `BasicCover` with its maximal compatible positivity relation `maxPositivityRel`. -/
def BasicCover.toMaxBasicTopology (𝒮 : BasicCover.{u}) : BasicTopology.{u} :=
  ⟨𝒮, maxPositivityRel 𝒮.cov, isPositivityRel_maxPositivityRel 𝒮.cov,
    isCompatiblePositivity_maxPositivityRel 𝒮.cov⟩

@[simp] theorem BasicCover.pos_toMaxBasicTopology (𝒮 : BasicCover.{u}) (a : 𝒮) (V : Set 𝒮) :
    𝒮.toMaxBasicTopology.pos a V ↔ maxPositivityRel 𝒮.cov a V := Iff.rfl

/-- Equip a `ConvergentCover` with its maximal compatible positivity relation. -/
def ConvergentCover.toMaxPositiveTopology (𝒮 : ConvergentCover.{u}) : PositiveTopology.{u} :=
  ⟨𝒮, maxPositivityRel 𝒮.cov, isPositivityRel_maxPositivityRel 𝒮.cov,
    isCompatiblePositivity_maxPositivityRel 𝒮.cov⟩

@[simp] theorem ConvergentCover.pos_toMaxPositiveTopology (𝒮 : ConvergentCover.{u}) (a : 𝒮)
    (V : Set 𝒮) : 𝒮.toMaxPositiveTopology.pos a V ↔ maxPositivityRel 𝒮.cov a V := Iff.rfl

section ConcretePositiveTopology
variable {X S : Type*}
/-- Neighborhood filter `{c : S | x ∈ N c}` of a concrete point `x : X` under `N : S → Set X`. -/
def nbhdFilterSet (N : S → Set X) (x : X) : Set S := {c | x ∈ N c}

theorem nbhdFilterSet_def (N : S → Set X) (x : X) : nbhdFilterSet N x = {c | x ∈ N c} := rfl

@[simp, grind =] theorem mem_nbhdFilterSet_iff {N : S → Set X} {x : X} {c : S} :
    c ∈ nbhdFilterSet N x ↔ x ∈ N c := Iff.rfl

/-- Positivity relation `⋉_N` induced by a neighborhood map `N : S → Set X`. -/
def nbhdPosRel (N : S → Set X) (a : S) (V : Set S) : Prop :=
  ∃ x : X, x ∈ N a ∧ ∀ c : S, x ∈ N c → c ∈ V

theorem nbhdPosRel_def (N : S → Set X) (a : S) (V : Set S) :
    nbhdPosRel N a V ↔ ∃ x : X, x ∈ N a ∧ ∀ c : S, x ∈ N c → c ∈ V := Iff.rfl

@[simp, grind =] theorem nbhdPosRel_iff {N : S → Set X} {a : S} {V : Set S} :
    nbhdPosRel N a V ↔ ∃ x : X, x ∈ N a ∧ ∀ c : S, x ∈ N c → c ∈ V := Iff.rfl

theorem nbhdPosRel_iff_exists_nbhdFilterSet (N : S → Set X) (a : S) (V : Set S) :
    nbhdPosRel N a V ↔ ∃ x : X, a ∈ nbhdFilterSet N x ∧ nbhdFilterSet N x ⊆ V := Iff.rfl

theorem nbhdPosRel_univ_iff (N : S → Set X) (a : S) : nbhdPosRel N a Set.univ ↔ (N a).Nonempty :=
  ⟨fun ⟨x, hxa, _⟩ ↦ ⟨x, hxa⟩, fun ⟨x, hxa⟩ ↦ ⟨x, hxa, fun _ _ ↦ trivial⟩⟩

/-- Every neighborhood map `N : S → Set X` induces a positivity relation `nbhdPosRel N`. -/
theorem isPositivityRel_nbhdPosRel (N : S → Set X) : IsPositivityRel (nbhdPosRel N) :=
  ⟨fun _ _ ⟨_, hxa, hV⟩ ↦ hV _ hxa,
   fun _ _ _ ⟨x, hxa, hV⟩ hVW ↦ ⟨x, hxa, fun c hxc ↦ hVW c ⟨x, hxc, hV⟩⟩⟩

/-- `nbhdPosRel N` is compatible with `nbhdCover N` for every neighborhood map `N : S → Set X`. -/
theorem isCompatiblePositivity_nbhdPosRel (N : S → Set X) :
    IsCompatiblePositivity (nbhdCover N) (nbhdPosRel N) := fun _ _ _ ⟨x, hxa, hV⟩ hU ↦
  let ⟨u, huU, hxu⟩ := Set.mem_iUnion₂.mp (hU hxa); ⟨u, huU, x, hxu, hV⟩

/-- For a neighborhood presentation `(X, S, N)`, the neighborhood filter `nbhdFilterSet N x` of
every concrete point `x : X` is a formal point of `hN.toConvergentCover`. -/
theorem IsNeighborhoodPresentation.isFormalPoint_nbhdFilterSet {S : Type u} {N : S → Set X}
    (hN : IsNeighborhoodPresentation N) (x : X) :
    IsFormalPoint hN.toConvergentCover (nbhdFilterSet N x) := by
  refine ⟨hN.exists_mem x, fun _ ha _ hb ↦ ?_, fun _ ha _ hU ↦ ?_⟩
  · obtain ⟨c, hxc, hc⟩ := hN.exists_subset_inter ⟨ha, hb⟩
    exact ⟨c, hxc, nbhdCover_singleton_iff.mpr (hc.trans Set.inter_subset_left),
      nbhdCover_singleton_iff.mpr (hc.trans Set.inter_subset_right)⟩
  · obtain ⟨u, huU, hxu⟩ := Set.mem_iUnion₂.mp (hU ha); exact ⟨u, huU, hxu⟩

/-- The formal point of `hN.toConvergentCover` induced by a concrete point `x : X`. -/
def IsNeighborhoodPresentation.formalPointOfPoint {S : Type u} {N : S → Set X}
    (hN : IsNeighborhoodPresentation N) (x : X) : FormalPoint hN.toConvergentCover :=
  ⟨nbhdFilterSet N x, hN.isFormalPoint_nbhdFilterSet x⟩

@[simp] theorem IsNeighborhoodPresentation.mem_formalPointOfPoint_iff {S : Type u}
    {N : S → Set X} (hN : IsNeighborhoodPresentation N) (x : X) (c : S) :
    c ∈ (hN.formalPointOfPoint x).carrier ↔ x ∈ N c := Iff.rfl

/-- The positive topology `(S, ◁_N, ⋉_N)` induced by a concrete neighborhood presentation. -/
def IsNeighborhoodPresentation.toPositiveTopology {S : Type u} {N : S → Set X}
    (hN : IsNeighborhoodPresentation N) : PositiveTopology.{u} :=
  ⟨hN.toConvergentCover, nbhdPosRel N, isPositivityRel_nbhdPosRel N,
    isCompatiblePositivity_nbhdPosRel N⟩

@[simp] theorem IsNeighborhoodPresentation.cov_toPositiveTopology {S : Type u} {N : S → Set X}
    (hN : IsNeighborhoodPresentation N) (a : S) (U : Set S) :
    hN.toPositiveTopology.cov a U ↔ N a ⊆ ⋃ u ∈ U, N u := Iff.rfl

@[simp] theorem IsNeighborhoodPresentation.pos_toPositiveTopology {S : Type u} {N : S → Set X}
    (hN : IsNeighborhoodPresentation N) (a : S) (V : Set S) :
    hN.toPositiveTopology.pos a V ↔ nbhdPosRel N a V := Iff.rfl
end ConcretePositiveTopology

/-! ### Part 4: Nontrivial positive and negative witnesses -/

section Witnesses
/-- Positive witness on `ℤ`: `iciIntCCov` is overt. -/
theorem isOvertCover_iciIntCCov : IsOvertCover iciIntCCov.cov :=
  iciIntCCov.isBasicCover.isOvertCover

/-- Every observable of `iciIntCCov` is positive: `coverPosSet iciIntCCov.cov = Set.univ`. -/
theorem coverPosSet_iciIntCCov : coverPosSet iciIntCCov.cov = Set.univ := by
  ext a; simp only [mem_coverPosSet_iff, Set.mem_univ, iff_true]
  intro U hU; obtain ⟨u, huU, _⟩ := (iciIntCCov_cov_iff a U).mp hU; exact ⟨u, huU, trivial⟩

/-- Positive witness: nontrivial concrete formal point on `iciIntCCov` induced by `0 : ℤ`,
together with positive and negative `nbhdPosRel` witnesses and maximal positivity. -/
theorem iciInt_positiveTopology_witness :
    let α : FormalPoint iciIntCCov := isNeighborhoodPresentation_ici_int.formalPointOfPoint (0 : ℤ)
    (0 : ℤ) ∈ α.carrier ∧ (1 : ℤ) ∉ α.carrier ∧
      isNeighborhoodPresentation_ici_int.toPositiveTopology.pos (0 : ℤ) (Set.Iic (0 : ℤ) : Set ℤ) ∧
      ¬ isNeighborhoodPresentation_ici_int.toPositiveTopology.pos (1 : ℤ)
        (Set.Iic (0 : ℤ) : Set ℤ) ∧
      iciIntCCov.toMaxPositiveTopology.pos (0 : ℤ) (Set.univ : Set ℤ) := by
  refine ⟨(le_rfl : (0 : ℤ) ≤ 0), fun h ↦ ?_, ⟨0, (le_rfl : (0 : ℤ) ≤ 0), fun _ hc ↦ hc⟩,
    fun ⟨_, hx1, hsub⟩ ↦ ?_, ?_⟩
  · have h1 : (1 : ℤ) ≤ 0 := h; omega
  · have h1 : (1 : ℤ) ≤ 0 := hsub (1 : ℤ) hx1; omega
  · exact (maxPositivityRel_univ_iff iciIntCCov.isBasicCover (0 : ℤ)).mpr
      (mem_coverPosSet_iff.mp (coverPosSet_iciIntCCov ▸ Set.mem_univ (0 : ℤ)))

private def boolNbhd : Bool → Set (Fin 2)
  | false => ∅
  | true => Set.univ

private theorem isNeighborhoodPresentation_boolNbhd : IsNeighborhoodPresentation boolNbhd := by
  refine ⟨fun x ↦ ⟨true, Set.mem_univ x⟩, fun a b x ⟨hxa, hxb⟩ ↦ ?_⟩
  cases a <;> cases b
  · exact False.elim hxa
  · exact False.elim hxa
  · exact False.elim hxb
  · exact ⟨true, Set.mem_univ x, fun _ _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩⟩

/-- Negative `IsCoverPositiveElem` witness on the nontrivial convergent cover on `Bool` with
`N false = ∅` and `N true = Set.univ` (`Fin 2`): `true` is positive while `false` is not. -/
theorem exists_convergentCover_pos_and_nonpos_bool :
    ∃ 𝒮 : ConvergentCover.{0}, ∃ a b : 𝒮,
      IsCoverPositiveElem 𝒮.cov a ∧ ¬ IsCoverPositiveElem 𝒮.cov b := by
  let 𝒮 := isNeighborhoodPresentation_boolNbhd.toConvergentCover
  refine ⟨𝒮, true, false, fun _ hU ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨u, huU, _⟩ := Set.mem_iUnion₂.mp (hU (Set.mem_univ (0 : Fin 2)))
    exact ⟨u, huU, trivial⟩
  · obtain ⟨_, hm, _⟩ := h ∅ (fun _ hx ↦ False.elim hx); exact hm

/-- Negative `IsFormalPoint` witness failing inhabitedness: `∅` is not a formal point of
`iciIntCCov`. -/
theorem not_isFormalPoint_empty_iciInt : ¬ IsFormalPoint iciIntCCov (∅ : Set ℤ) :=
  fun h ↦ let ⟨_, hm⟩ := h.nonempty; hm

/-- Negative `IsFormalPoint` witness failing downward-filteredness: `Set.univ` on
`ConvergentCover.discrete (Fin 2)` is inhabited and splitting, yet not `↓`-filtered. -/
theorem not_isFormalPoint_univ_discrete_finTwo :
    (Set.univ : Set (Fin 2)).Nonempty ∧
      IsSplittingSubset (ConvergentCover.discrete (Fin 2)).cov Set.univ ∧
      ¬ IsFormalPoint (ConvergentCover.discrete (Fin 2)) Set.univ := by
  refine ⟨⟨(0 : Fin 2), trivial⟩, fun a _ _ hU ↦ ⟨a, trivial, hU⟩, fun h ↦ ?_⟩
  obtain ⟨c, _, hc0, hc1⟩ := h.down_filtered (Set.mem_univ (0 : Fin 2)) (Set.mem_univ (1 : Fin 2))
  have h0 : (c : Fin 2) = (0 : Fin 2) := Set.mem_singleton_iff.mp hc0
  have h1 : (c : Fin 2) = (1 : Fin 2) := Set.mem_singleton_iff.mp hc1
  exact Fin.zero_ne_one (h0.symm.trans h1)

/-- Negative `IsFormalPoint` witness failing splitting (primality): `{1}` on `iciIntCCov` is
inhabited and `↓`-filtered, yet fails splitting on `1 ◁ {0}`. -/
theorem not_isFormalPoint_singleton_iciInt :
    ({(1 : ℤ)} : Set ℤ).Nonempty ∧
      (∀ a ∈ ({(1 : ℤ)} : Set ℤ), ∀ b ∈ ({(1 : ℤ)} : Set ℤ),
        ∃ c ∈ ({(1 : ℤ)} : Set ℤ), iciIntCCov.cov c {a} ∧ iciIntCCov.cov c {b}) ∧
      ¬ IsFormalPoint iciIntCCov ({(1 : ℤ)} : Set ℤ) := by
  refine ⟨⟨(1 : ℤ), rfl⟩, fun a ha b hb ↦ ⟨(1 : ℤ), rfl, ?_, ?_⟩, fun h ↦ ?_⟩
  · rw [Set.mem_singleton_iff.mp ha]; exact iciIntCCov.isBasicCover.refl (1 : ℤ)
  · rw [Set.mem_singleton_iff.mp hb]; exact iciIntCCov.isBasicCover.refl (1 : ℤ)
  · have hcov : iciIntCCov.cov (1 : ℤ) {(0 : ℤ)} :=
      (iciIntCCov_cov_iff 1 {0}).mpr ⟨0, rfl, by omega⟩
    obtain ⟨_, hu0, hu1⟩ := h.splitting (a := (1 : ℤ)) rfl hcov
    have h01 : (0 : ℤ) = (1 : ℤ) :=
      (Set.mem_singleton_iff.mp hu0).symm.trans (Set.mem_singleton_iff.mp hu1)
    omega

/-- Negative `IsPositivityRel` witness failing coreflexivity on `Fin 2`. -/
theorem not_isPositivityRel_true_finTwo :
    ¬ IsPositivityRel (fun (_ : Fin 2) (_ : Set (Fin 2)) ↦ True) :=
  fun h ↦ h.corefl (a := (0 : Fin 2)) (V := ∅) trivial

/-- Negative `IsPositivityRel` witness satisfying coreflexivity yet failing cotransitivity on
`Fin 2`. -/
theorem exists_corefl_not_isPositivityRel_finTwo :
    ∃ pos : Fin 2 → Set (Fin 2) → Prop, (∀ a V, pos a V → a ∈ V) ∧ ¬ IsPositivityRel pos := by
  let pos : Fin 2 → Set (Fin 2) → Prop := fun a V ↦ a = 0 ∧ V = Set.univ
  refine ⟨pos, fun a _ ⟨_, hV⟩ ↦ hV ▸ Set.mem_univ a, fun h ↦ ?_⟩
  have hcot := h.cotrans (a := (0 : Fin 2)) (V := Set.univ) (W := {0}) ⟨rfl, rfl⟩
    (fun _ ⟨hb, _⟩ ↦ Set.mem_singleton_iff.mpr hb)
  exact absurd (Set.mem_singleton_iff.mp (hcot.2 ▸ Set.mem_univ (1 : Fin 2))) (by decide)

/-- Negative `IsCompatiblePositivity` witness on `ℤ`: the discrete positivity relation `a ∈ V` is
a valid positivity relation on `ℤ`, yet is incompatible with `iciIntCCov.cov`. -/
theorem exists_positivityRel_not_compatible_iciInt :
    ∃ pos : ℤ → Set ℤ → Prop,
      IsPositivityRel pos ∧ ¬ IsCompatiblePositivity iciIntCCov.cov pos := by
  refine ⟨fun a V ↦ a ∈ V, ⟨fun _ _ h ↦ h, fun _ _ _ ha hVW ↦ hVW _ ha⟩, fun hcomp ↦ ?_⟩
  have hcov : iciIntCCov.cov (1 : ℤ) {(0 : ℤ)} := (iciIntCCov_cov_iff 1 {0}).mpr ⟨0, rfl, by omega⟩
  obtain ⟨_, hu0, hu1⟩ := hcomp (1 : ℤ) {(0 : ℤ)} {(1 : ℤ)} (Set.mem_singleton (1 : ℤ)) hcov
  have h01 : (0 : ℤ) = (1 : ℤ) :=
    (Set.mem_singleton_iff.mp hu0).symm.trans (Set.mem_singleton_iff.mp hu1)
  omega
end Witnesses

end FormalTopology
