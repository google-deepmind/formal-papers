module

public import PaperLib.Order.BooleanAlgebra.GeneralizedBoolean.Basic
public import PaperLib.Order.Lattice.FilterIdeal
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.PFilter
public import Mathlib.Order.Zorn

/-!
# Proper Filters and Ultrafilters on Preorders

This module develops the theory of proper order filters and Kunen–Jech preorder ultrafilters on
arbitrary preorders `(P, ≤)` (without assuming lattice operations, a bottom element, or a top
element):

- **Proper filters and preorder ultrafilters**: extends `Order.PFilter.IsProper` with unfolding
  and non-membership characterizations, defines `Order.PFilter.IsPreorderUltrafilter F` as
  `F.IsProper ∧ IsMax F` (maximality in the poset `Order.PFilter P` of all filters on `P`),
  packages bundled preorder ultrafilters as `Order.PFilter.PreorderUltrafilter P`, defines the
  set-level Kunen–Jech predicate `Set.IsPreorderUltrafilter U` (proper filter admitting no
  strictly larger filter subset `V ⊃ U`), proves their equivalence, and establishes directed- and
  chain-union closure of `Order.IsPFilter`.
- **Non-existence obstructions and principal ultrafilters**: proves that `Order.IsPFilter Set.univ`
  holds if and only if `P` is nonempty and codirected (`Order.isPFilter_univ_iff`), shows that no
  preorder ultrafilters exist when `Set.univ` is a filter or `P` is codirected (in particular, on
  any preorder with `OrderBot`), and characterizes principal preorder ultrafilters via minimal
  elements (`Order.PFilter.isPreorderUltrafilter_principal_iff_of_not_isPFilter_univ`).
- **Zorn extension and nonemptiness dichotomy**: proves Zorn's extension theorem for preorder
  ultrafilters (`Order.PFilter.exists_le_isPreorderUltrafilter_of_forall_not_le`), separation of
  incompatible elements (`Order.PFilter.exists_mem_isPreorderUltrafilter_of_no_lower_bound`), and
  the exact existence characterization `Nonempty (Order.PFilter.PreorderUltrafilter P) ↔
  ¬ IsCodirectedOrder P` (and `↔ ¬ Order.IsPFilter Set.univ` when `Nonempty P`).
- **Powerset specializations**: establishes canonical bijections from `Ultrafilter α` onto
  `Order.PFilter.PreorderUltrafilter {s : Set α // s.Nonempty}` for `[Nontrivial α]`
  (`Ultrafilter.nonemptySetPreorderUltrafilterEquiv`) and onto maximal proper filters
  `{F : Order.PFilter (Set α) // F.IsMaximalProper}` for all `α`
  (`Ultrafilter.maximalProperPFilterEquiv`).
- **Separation witnesses**: provides positive witnesses on the V-shaped three-element poset
  `{x : Bool × Bool // x ≠ (false, false)}` and sharp negative witnesses on `ℕᵒᵈ`, `Empty`, and
  `Set ℕ`.

## Main declarations

- `Order.PFilter.isProper_def`, `Order.PFilter.isProper_iff_exists_notMem`,
  `Order.PFilter.IsProper.ne_univ`: properness API on `Order.PFilter`.
- `Order.PFilter.IsPreorderUltrafilter`, `Order.PFilter.isPreorderUltrafilter_def`,
  `Order.PFilter.isPreorderUltrafilter_iff`, `Order.PFilter.isPreorderUltrafilter_iff_forall`,
  `Order.PFilter.IsPreorderUltrafilter.isProper`, `Order.PFilter.IsPreorderUltrafilter.isMax`,
  `Order.PFilter.IsPreorderUltrafilter.eq_of_le`, `Order.PFilter.IsPreorderUltrafilter.not_lt`,
  `Order.PFilter.IsPreorderUltrafilter.isMaximalProper`, `Order.PFilter.PreorderUltrafilter`,
  `Order.PFilter.PreorderUltrafilter.ext`, `Order.PFilter.PreorderUltrafilter.coe_mk`:
  bundled and unbundled preorder ultrafilters.
- `Set.IsPreorderUltrafilter`, `Set.isPreorderUltrafilter_def`, `Set.isPreorderUltrafilter_iff`,
  `Set.IsPreorderUltrafilter.isPFilter`, `Set.IsPreorderUltrafilter.ne_univ`,
  `Set.IsPreorderUltrafilter.not_isPFilter_of_ssubset`,
  `Order.IsPFilter.isPreorderUltrafilter_toPFilter_iff`,
  `Order.PFilter.isPreorderUltrafilter_iff_isPreorderUltrafilter_coe`,
  `Set.IsPreorderUltrafilter.toPFilter`, `Set.coe_toPFilter`, `Set.mem_toPFilter`,
  `Order.isPFilter_sUnion_of_directedOn`, `Order.isPFilter_sUnion_of_isChain`: set-level preorder
  ultrafilters, filter-type equivalence, and directed/chain union closure.
- `Order.isPFilter_univ_iff`, `Order.PFilter.not_isPreorderUltrafilter_of_isPFilter_univ`,
  `Order.PFilter.isEmpty_preorderUltrafilter_of_isPFilter_univ`,
  `Order.PFilter.not_isPreorderUltrafilter_of_principal_eq_univ`,
  `Order.PFilter.isEmpty_preorderUltrafilter_of_principal_eq_univ`,
  `Order.PFilter.isEmpty_preorderUltrafilter_of_isCodirectedOrder`,
  `Order.PFilter.isEmpty_preorderUltrafilter_of_orderBot`: non-existence obstructions.
- `Order.PFilter.IsPreorderUltrafilter.minimal_of_principal`,
  `Order.PFilter.isPreorderUltrafilter_principal_of_isProper_of_minimal`,
  `Order.PFilter.isPreorderUltrafilter_principal_of_nonempty_preorderUltrafilter_of_minimal`,
  `Order.PFilter.isPreorderUltrafilter_principal_iff_of_not_isPFilter_univ`: principal preorder
  ultrafilter characterizations.
- `Order.PFilter.exists_le_isPreorderUltrafilter_of_exists_mem_not_le`,
  `Order.PFilter.exists_le_isPreorderUltrafilter_of_forall_not_le`,
  `Order.PFilter.exists_mem_isPreorderUltrafilter_of_no_lower_bound`,
  `Order.PFilter.nonempty_preorderUltrafilter_of_no_lower_bound`,
  `Order.PFilter.nonempty_preorderUltrafilter_iff_not_isCodirectedOrder`,
  `Order.PFilter.nonempty_preorderUltrafilter_iff_not_isPFilter_univ`: Zorn extension and
  existence dichotomy.
- `Ultrafilter.nonemptySetPreorderUltrafilterEquiv`,
  `Ultrafilter.mem_nonemptySetPreorderUltrafilterEquiv_apply`,
  `Ultrafilter.mem_nonemptySetPreorderUltrafilterEquiv_symm_apply`,
  `Ultrafilter.nonempty_mem_nonemptySetPreorderUltrafilterEquiv_symm_iff`,
  `Ultrafilter.maximalProperPFilterEquiv`, `Ultrafilter.mem_maximalProperPFilterEquiv_apply`,
  `Ultrafilter.mem_maximalProperPFilterEquiv_symm_apply`: powerset specializations.
- `Order.PFilter.isPreorderUltrafilter_principal_vShaped_left`,
  `Order.PFilter.isPreorderUltrafilter_principal_vShaped_right`,
  `Order.PFilter.nonempty_preorderUltrafilter_vShaped`,
  `Order.PFilter.nontrivial_preorderUltrafilter_vShaped`,
  `Order.PFilter.isProper_principal_orderDual_nat`, `Order.isPFilter_univ_orderDual_nat`,
  `Order.PFilter.isEmpty_preorderUltrafilter_orderDual_nat`, `Order.not_isPFilter_univ_empty`,
  `Order.PFilter.isEmpty_preorderUltrafilter_empty`, `Order.isPFilter_univ_set_nat`,
  `Order.PFilter.isEmpty_preorderUltrafilter_set_nat`: positive and negative separation witnesses.

## References

* Xinyu Wang, Momoka Fujieda, *Static Knowledge vs. Dynamic Argumentation: A Dual Theory Based
  on Kripke Semantics*, arXiv:2209.13082 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Proper filters and preorder ultrafilters -/

namespace Order.PFilter

section PreorderUltrafilterDefs

variable {P : Type*} [Preorder P]

/-- Definitional unfolding of `Order.PFilter.IsProper`. -/
lemma isProper_def (F : Order.PFilter P) :
    F.IsProper = ((F : Set P) ≠ Set.univ) :=
  rfl

/-- An order filter `F` is proper if and only if there exists an element outside `F`. -/
theorem isProper_iff_exists_notMem {F : Order.PFilter P} :
    F.IsProper ↔ ∃ x : P, x ∉ F := by
  rw [isProper_iff, ne_eq, Set.eq_univ_iff_forall]
  push Not
  rfl

/-- The underlying set of a proper order filter is not `Set.univ`. -/
theorem IsProper.ne_univ {F : Order.PFilter P} (hF : F.IsProper) :
    (F : Set P) ≠ Set.univ :=
  isProper_iff.mp hF

/-- A filter `F : Order.PFilter P` on a preorder `P` is a *preorder ultrafilter* (in the sense
of Kunen and Jech) if it is proper and maximal in the poset `Order.PFilter P` of all filters on
`P`. -/
def IsPreorderUltrafilter (F : Order.PFilter P) : Prop :=
  F.IsProper ∧ IsMax F

/-- Definitional unfolding of `Order.PFilter.IsPreorderUltrafilter`. -/
lemma isPreorderUltrafilter_def (F : Order.PFilter P) :
    F.IsPreorderUltrafilter = (F.IsProper ∧ IsMax F) :=
  rfl

/-- Logical equivalence unfolding `Order.PFilter.IsPreorderUltrafilter`. -/
@[simp, grind =]
lemma isPreorderUltrafilter_iff {F : Order.PFilter P} :
    F.IsPreorderUltrafilter ↔ F.IsProper ∧ IsMax F :=
  Iff.rfl

/-- Explicit universal characterization of `Order.PFilter.IsPreorderUltrafilter`. -/
theorem isPreorderUltrafilter_iff_forall {F : Order.PFilter P} :
    F.IsPreorderUltrafilter ↔ F.IsProper ∧ ∀ G : Order.PFilter P, F ≤ G → G ≤ F :=
  ⟨fun ⟨hp, hm⟩ ↦ ⟨hp, fun _ hle ↦ hm hle⟩, fun ⟨hp, hm⟩ ↦ ⟨hp, fun G hle ↦ hm G hle⟩⟩

/-- Every preorder ultrafilter is a proper filter. -/
theorem IsPreorderUltrafilter.isProper {F : Order.PFilter P} (hF : F.IsPreorderUltrafilter) :
    F.IsProper :=
  hF.1

/-- Every preorder ultrafilter is maximal in `Order.PFilter P`. -/
theorem IsPreorderUltrafilter.isMax {F : Order.PFilter P} (hF : F.IsPreorderUltrafilter) :
    IsMax F :=
  hF.2

/-- Any filter containing a preorder ultrafilter coincides with it. -/
theorem IsPreorderUltrafilter.eq_of_le {F G : Order.PFilter P} (hF : F.IsPreorderUltrafilter)
    (hle : F ≤ G) : F = G :=
  le_antisymm hle (hF.isMax hle)

/-- No filter strictly contains a preorder ultrafilter. -/
theorem IsPreorderUltrafilter.not_lt {F G : Order.PFilter P} (hF : F.IsPreorderUltrafilter) :
    ¬ F < G :=
  hF.isMax.not_lt

/-- Every preorder ultrafilter is maximal among proper filters (`Order.PFilter.IsMaximalProper`).
-/
theorem IsPreorderUltrafilter.isMaximalProper {F : Order.PFilter P}
    (hF : F.IsPreorderUltrafilter) : PaperLib.Order.PFilter.IsMaximalProper F :=
  ⟨hF.isProper, fun _ _ hle ↦ hF.isMax hle⟩

end PreorderUltrafilterDefs

/-- The subtype of preorder ultrafilters on a preorder `P`. -/
abbrev PreorderUltrafilter (P : Type*) [Preorder P] :=
  {F : Order.PFilter P // F.IsPreorderUltrafilter}

section PreorderUltrafilterSubtype

variable {P : Type*} [Preorder P]

/-- Two preorder ultrafilters are equal if their underlying order filters are equal. -/
@[ext]
theorem PreorderUltrafilter.ext {U V : PreorderUltrafilter P} (h : U.val = V.val) : U = V :=
  Subtype.ext h

/-- Coercion of `Subtype.mk` for `Order.PFilter.PreorderUltrafilter`. -/
@[simp]
lemma PreorderUltrafilter.coe_mk (F : Order.PFilter P) (hF : F.IsPreorderUltrafilter) :
    ((⟨F, hF⟩ : PreorderUltrafilter P) : Order.PFilter P) = F :=
  rfl

end PreorderUltrafilterSubtype

end Order.PFilter

/-! ### Set-level preorder ultrafilters and directed unions -/

namespace Set

section SetPreorderUltrafilter

variable {P : Type*} [Preorder P]

/-- A subset `U : Set P` of a preorder `P` is a *preorder ultrafilter* (in the sense of Kunen
and Jech) if it is a proper order filter on `P` that admits no strictly larger order filter
subset `V ⊃ U`. -/
def IsPreorderUltrafilter (U : Set P) : Prop :=
  Order.IsPFilter U ∧ U ≠ Set.univ ∧ ∀ V : Set P, U ⊂ V → ¬ Order.IsPFilter V

/-- Definitional unfolding of `Set.IsPreorderUltrafilter`. -/
lemma isPreorderUltrafilter_def (U : Set P) :
    Set.IsPreorderUltrafilter U =
      (Order.IsPFilter U ∧ U ≠ Set.univ ∧ ∀ V : Set P, U ⊂ V → ¬ Order.IsPFilter V) :=
  rfl

/-- Logical equivalence unfolding `Set.IsPreorderUltrafilter`. -/
@[simp, grind =]
lemma isPreorderUltrafilter_iff {U : Set P} :
    Set.IsPreorderUltrafilter U ↔
      Order.IsPFilter U ∧ U ≠ Set.univ ∧ ∀ V : Set P, U ⊂ V → ¬ Order.IsPFilter V :=
  Iff.rfl

/-- Every set-level preorder ultrafilter is an order filter (`Order.IsPFilter`). -/
theorem IsPreorderUltrafilter.isPFilter {U : Set P} (hU : Set.IsPreorderUltrafilter U) :
    Order.IsPFilter U :=
  hU.1

/-- Every set-level preorder ultrafilter is a proper subset of `P`. -/
theorem IsPreorderUltrafilter.ne_univ {U : Set P} (hU : Set.IsPreorderUltrafilter U) :
    U ≠ Set.univ :=
  hU.2.1

/-- No strict superset of a set-level preorder ultrafilter is an order filter. -/
theorem IsPreorderUltrafilter.not_isPFilter_of_ssubset {U V : Set P}
    (hU : Set.IsPreorderUltrafilter U) (hUV : U ⊂ V) : ¬ Order.IsPFilter V :=
  hU.2.2 V hUV

/-- `hU.toPFilter` is a preorder ultrafilter if and only if `U` satisfies
`Set.IsPreorderUltrafilter`. -/
theorem _root_.Order.IsPFilter.isPreorderUltrafilter_toPFilter_iff {U : Set P}
    (hU : Order.IsPFilter U) :
    hU.toPFilter.IsPreorderUltrafilter ↔ Set.IsPreorderUltrafilter U := by
  rw [Order.PFilter.isPreorderUltrafilter_iff, Order.PFilter.isProper_iff,
    Set.isPreorderUltrafilter_iff]
  refine ⟨fun ⟨hne, hmax⟩ ↦ ⟨hU, hne, fun V hUV hV ↦ ?_⟩,
    fun ⟨_, hne, hmax⟩ ↦ ⟨hne, fun G hle ↦ ?_⟩⟩
  · exact hUV.not_ge (hmax (b := hV.toPFilter) hUV.le)
  · by_contra hnot
    exact hmax (G : Set P) (lt_of_le_not_ge hle hnot) G.isPFilter

/-- An order filter `F : Order.PFilter P` is a preorder ultrafilter if and only if its carrier set
satisfies `Set.IsPreorderUltrafilter`. -/
theorem _root_.Order.PFilter.isPreorderUltrafilter_iff_isPreorderUltrafilter_coe
    (F : Order.PFilter P) :
    F.IsPreorderUltrafilter ↔ Set.IsPreorderUltrafilter (F : Set P) := by
  rw [← F.isPFilter.isPreorderUltrafilter_toPFilter_iff]
  rfl

/-- Package a set-level preorder ultrafilter `U : Set P` as an
`Order.PFilter.PreorderUltrafilter P`. -/
def IsPreorderUltrafilter.toPFilter {U : Set P} (hU : Set.IsPreorderUltrafilter U) :
    Order.PFilter.PreorderUltrafilter P :=
  ⟨hU.1.toPFilter, hU.1.isPreorderUltrafilter_toPFilter_iff.mpr hU⟩

/-- Coercion of `Set.IsPreorderUltrafilter.toPFilter` to `Set P` recovers `U`. -/
@[simp]
lemma coe_toPFilter {U : Set P} (hU : Set.IsPreorderUltrafilter U) :
    ((hU.toPFilter : Order.PFilter P) : Set P) = U :=
  rfl

/-- Membership in `Set.IsPreorderUltrafilter.toPFilter` coincides with membership in `U`. -/
@[simp]
lemma mem_toPFilter {U : Set P} (hU : Set.IsPreorderUltrafilter U) {x : P} :
    x ∈ (hU.toPFilter : Order.PFilter P) ↔ x ∈ U :=
  Iff.rfl

end SetPreorderUltrafilter

end Set

namespace Order

section UnionClosure

variable {P : Type*} [Preorder P]

/-- A nonempty directed union of order filters on a preorder `P` is an order filter. -/
theorem isPFilter_sUnion_of_directedOn {C : Set (Set P)} (hfilt : ∀ F ∈ C, IsPFilter F)
    (hD : DirectedOn (· ⊆ ·) C) (hNe : C.Nonempty) : IsPFilter (⋃₀ C) := by
  rw [PaperLib.Order.isPFilter_iff_nonempty_directedOn_isUpperSet]
  refine ⟨?_, fun x ⟨F₁, hF₁C, hxF₁⟩ y ⟨F₂, hF₂C, hyF₂⟩ ↦ ?_,
    isUpperSet_sUnion fun F hF _ _ hab hx ↦ (hfilt F hF).IsLowerSet hab hx⟩
  · obtain ⟨F, hF⟩ := hNe
    exact (hfilt F hF).Nonempty.mono (Set.subset_sUnion_of_mem hF)
  · obtain ⟨F₃, hF₃C, hF₁₃, hF₂₃⟩ := hD F₁ hF₁C F₂ hF₂C
    obtain ⟨z, hzF₃, hzx, hzy⟩ := (hfilt F₃ hF₃C).Directed x (hF₁₃ hxF₁) y (hF₂₃ hyF₂)
    exact ⟨z, ⟨F₃, hF₃C, hzF₃⟩, hzx, hzy⟩

/-- A nonempty chain union of order filters on a preorder `P` is an order filter. -/
theorem isPFilter_sUnion_of_isChain {C : Set (Set P)} (hfilt : ∀ F ∈ C, IsPFilter F)
    (hC : IsChain (· ⊆ ·) C) (hNe : C.Nonempty) : IsPFilter (⋃₀ C) :=
  isPFilter_sUnion_of_directedOn hfilt hC.directedOn hNe

end UnionClosure

/-! ### Non-existence obstructions and principal preorder ultrafilters -/

section ObstructionsAndPrincipal

variable {P : Type*} [Preorder P]

/-- The universal subset `Set.univ : Set P` is an order filter on `P` if and only if `P` is
nonempty and downward directed (`IsCodirectedOrder P`). -/
theorem isPFilter_univ_iff :
    IsPFilter (Set.univ : Set P) ↔ Nonempty P ∧ IsCodirectedOrder P := by
  rw [PaperLib.Order.isPFilter_iff_nonempty_directedOn_isUpperSet]
  refine ⟨fun ⟨hne, hdir, _⟩ ↦ ⟨Set.nonempty_iff_univ_nonempty.mpr hne, ⟨fun a b ↦ ?_⟩⟩,
    fun ⟨hne, hcod⟩ ↦ ⟨Set.univ_nonempty, fun a _ b _ ↦ ?_, isUpperSet_univ⟩⟩
  · obtain ⟨z, _, hza, hzb⟩ := hdir a trivial b trivial
    exact ⟨z, hza, hzb⟩
  · obtain ⟨z, hza, hzb⟩ := exists_le_le a b
    exact ⟨z, trivial, hza, hzb⟩

namespace PFilter

/-- If `Set.univ : Set P` is an order filter on `P`, then no `F : Order.PFilter P` is a preorder
ultrafilter. -/
theorem not_isPreorderUltrafilter_of_isPFilter_univ (huniv : IsPFilter (Set.univ : Set P))
    (F : Order.PFilter P) : ¬ F.IsPreorderUltrafilter := by
  intro hF
  apply hF.isProper
  have hle : F ≤ huniv.toPFilter := fun _ _ ↦ trivial
  exact congr_arg SetLike.coe (hF.eq_of_le hle)

/-- If `Set.univ : Set P` is an order filter on `P`, then `Order.PFilter.PreorderUltrafilter P` is
empty. -/
theorem isEmpty_preorderUltrafilter_of_isPFilter_univ (huniv : IsPFilter (Set.univ : Set P)) :
    IsEmpty (PreorderUltrafilter P) :=
  ⟨fun U ↦ not_isPreorderUltrafilter_of_isPFilter_univ huniv U.val U.property⟩

/-- If some principal filter `Order.PFilter.principal a` has carrier `Set.univ`, then no filter on
`P` is a preorder ultrafilter. -/
theorem not_isPreorderUltrafilter_of_principal_eq_univ {a : P}
    (hpa : (principal a : Set P) = Set.univ) (F : Order.PFilter P) :
    ¬ F.IsPreorderUltrafilter := by
  apply not_isPreorderUltrafilter_of_isPFilter_univ
  rw [← hpa]
  exact (principal a).isPFilter

/-- If some principal filter `Order.PFilter.principal a` has carrier `Set.univ`, then
`Order.PFilter.PreorderUltrafilter P` is empty. -/
theorem isEmpty_preorderUltrafilter_of_principal_eq_univ {a : P}
    (hpa : (principal a : Set P) = Set.univ) : IsEmpty (PreorderUltrafilter P) :=
  ⟨fun U ↦ not_isPreorderUltrafilter_of_principal_eq_univ hpa U.val U.property⟩

/-- On any downward-directed preorder (`IsCodirectedOrder P`), there are no preorder ultrafilters.
-/
theorem isEmpty_preorderUltrafilter_of_isCodirectedOrder [IsCodirectedOrder P] :
    IsEmpty (PreorderUltrafilter P) := by
  refine ⟨fun U ↦ ?_⟩
  obtain ⟨x₀, _⟩ := U.val.nonempty
  have huniv : IsPFilter (Set.univ : Set P) :=
    isPFilter_univ_iff.mpr ⟨⟨x₀⟩, inferInstance⟩
  exact not_isPreorderUltrafilter_of_isPFilter_univ huniv U.val U.property

/-- On any preorder with a bottom element (`OrderBot P`), there are no preorder ultrafilters. -/
theorem isEmpty_preorderUltrafilter_of_orderBot [OrderBot P] :
    IsEmpty (PreorderUltrafilter P) :=
  isEmpty_preorderUltrafilter_of_isCodirectedOrder

/-- If a principal filter `Order.PFilter.principal a` is a preorder ultrafilter, then `a` is
preorder-minimal in `P` (`∀ x, x ≤ a → a ≤ x`). -/
theorem IsPreorderUltrafilter.minimal_of_principal {a : P}
    (hpa : (principal a).IsPreorderUltrafilter) {x : P} (hxa : x ≤ a) : a ≤ x :=
  principal_le_principal_iff.mp (hpa.isMax (principal_le_principal_iff.mpr hxa))

/-- If `Order.PFilter.principal a` is proper and `a` is preorder-minimal in `P`, then
`Order.PFilter.principal a` is a preorder ultrafilter. -/
theorem isPreorderUltrafilter_principal_of_isProper_of_minimal {a : P}
    (hprop : (principal a).IsProper) (hmin : ∀ x : P, x ≤ a → a ≤ x) :
    (principal a).IsPreorderUltrafilter := by
  refine ⟨hprop, fun G hle x hxG ↦ ?_⟩
  obtain ⟨z, _, hza, hzx⟩ := G.directed a (hle (mem_principal.mpr le_rfl)) x hxG
  exact mem_principal.mpr ((hmin z hza).trans hzx)

/-- If `P` admits at least one preorder ultrafilter and `a` is preorder-minimal in `P`, then
`Order.PFilter.principal a` is a preorder ultrafilter. -/
theorem isPreorderUltrafilter_principal_of_nonempty_preorderUltrafilter_of_minimal {a : P}
    (hne : Nonempty (PreorderUltrafilter P)) (hmin : ∀ x : P, x ≤ a → a ≤ x) :
    (principal a).IsPreorderUltrafilter := by
  refine isPreorderUltrafilter_principal_of_isProper_of_minimal ?_ hmin
  intro huniv
  obtain ⟨U⟩ := hne
  exact not_isPreorderUltrafilter_of_principal_eq_univ huniv U.val U.property

/-- When `Set.univ : Set P` is not an order filter, `Order.PFilter.principal a` is a preorder
ultrafilter if and only if `a` is preorder-minimal in `P`. -/
theorem isPreorderUltrafilter_principal_iff_of_not_isPFilter_univ
    (huniv : ¬ IsPFilter (Set.univ : Set P)) (a : P) :
    (principal a).IsPreorderUltrafilter ↔ ∀ x : P, x ≤ a → a ≤ x := by
  refine ⟨fun hpa _ hxa ↦ hpa.minimal_of_principal hxa, fun hmin ↦ ?_⟩
  refine isPreorderUltrafilter_principal_of_isProper_of_minimal (fun hpa ↦ huniv ?_) hmin
  rw [← hpa]
  exact (principal a).isPFilter

end PFilter

end ObstructionsAndPrincipal

/-! ### Zorn's extension theorem and existence dichotomy -/

section ZornAndDichotomy

variable {P : Type*} [Preorder P]

namespace PFilter

/-- **Zorn extension for preorder ultrafilters (single-witness form)**: if some element `x₀ ∈ F`
has no common lower bound with `b : P`, then `F` extends to a preorder ultrafilter `U` with
`b ∉ U`. -/
theorem exists_le_isPreorderUltrafilter_of_exists_mem_not_le {F : Order.PFilter P} {b : P}
    (hincompat : ∃ x₀ ∈ F, ∀ z : P, ¬ (z ≤ x₀ ∧ z ≤ b)) :
    ∃ U : Order.PFilter P, U.IsPreorderUltrafilter ∧ F ≤ U ∧ b ∉ U := by
  obtain ⟨x₀, hx₀F, hx₀b⟩ := hincompat
  have hbF : b ∉ F := by
    intro hb
    obtain ⟨z, _, hzx₀, hzb⟩ := F.directed x₀ hx₀F b hb
    exact hx₀b z ⟨hzx₀, hzb⟩
  let S : Set (Set P) := {s : Set P | IsPFilter s ∧ (F : Set P) ⊆ s ∧ b ∉ s}
  obtain ⟨M, hFM, hM⟩ := zorn_subset_nonempty S
    (fun c hcS hc_chain hc_ne ↦ by
      refine ⟨⋃₀ c, ⟨isPFilter_sUnion_of_isChain (fun s hs ↦ (hcS hs).1) hc_chain hc_ne, ?_, ?_⟩,
        fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
      · obtain ⟨s, hs⟩ := hc_ne
        exact (hcS hs).2.1.trans (Set.subset_sUnion_of_mem hs)
      · intro hbM
        obtain ⟨s, hs, hbs⟩ := Set.mem_sUnion.mp hbM
        exact (hcS hs).2.2 hbs)
    (F : Set P) ⟨F.isPFilter, Set.Subset.rfl, hbF⟩
  let U : Order.PFilter P := hM.prop.1.toPFilter
  have hFU : F ≤ U := hFM
  have hbU : b ∉ U := hM.prop.2.2
  refine ⟨U, ⟨isProper_of_notMem hbU, fun G hUG ↦ ?_⟩, hFU, hbU⟩
  have hbG : b ∉ G := by
    intro hbG
    obtain ⟨z, _, hzx₀, hzb⟩ := G.directed x₀ (hUG (hFU hx₀F)) b hbG
    exact hx₀b z ⟨hzx₀, hzb⟩
  exact hM.le_of_ge ⟨G.isPFilter, hFM.trans hUG, hbG⟩ hUG

/-- **Zorn extension for preorder ultrafilters**: if an element `b : P` has no common lower bound
with any member of a filter `F : Order.PFilter P`, then `F` extends to a preorder ultrafilter `U`
with `b ∉ U`. -/
theorem exists_le_isPreorderUltrafilter_of_forall_not_le {F : Order.PFilter P} {b : P}
    (hincompat : ∀ x ∈ F, ∀ z : P, ¬ (z ≤ x ∧ z ≤ b)) :
    ∃ U : Order.PFilter P, U.IsPreorderUltrafilter ∧ F ≤ U ∧ b ∉ U :=
  let ⟨x₀, hx₀⟩ := F.nonempty
  exists_le_isPreorderUltrafilter_of_exists_mem_not_le ⟨x₀, hx₀, hincompat x₀ hx₀⟩

/-- **Incompatible-element separation**: if `a, b : P` admit no common lower bound in `P`, then
there exists a preorder ultrafilter `U` with `a ∈ U` and `b ∉ U`. -/
theorem exists_mem_isPreorderUltrafilter_of_no_lower_bound {a b : P}
    (h : ∀ z : P, ¬ (z ≤ a ∧ z ≤ b)) :
    ∃ U : Order.PFilter P, U.IsPreorderUltrafilter ∧ a ∈ U ∧ b ∉ U := by
  obtain ⟨U, hU, hle, hbU⟩ :=
    exists_le_isPreorderUltrafilter_of_exists_mem_not_le (F := principal a)
      ⟨a, mem_principal.mpr le_rfl, h⟩
  exact ⟨U, hU, hle (mem_principal.mpr le_rfl), hbU⟩

/-- If `P` contains two elements with no common lower bound, then `P` admits a preorder
ultrafilter. -/
theorem nonempty_preorderUltrafilter_of_no_lower_bound
    (h : ∃ a b : P, ∀ z : P, ¬ (z ≤ a ∧ z ≤ b)) :
    Nonempty (PreorderUltrafilter P) := by
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨U, hU, _, _⟩ := exists_mem_isPreorderUltrafilter_of_no_lower_bound hab
  exact ⟨⟨U, hU⟩⟩

/-- **Existence dichotomy for preorder ultrafilters**: a preorder `P` admits a preorder ultrafilter
if and only if `P` is not downward directed (`¬ IsCodirectedOrder P`). -/
theorem nonempty_preorderUltrafilter_iff_not_isCodirectedOrder :
    Nonempty (PreorderUltrafilter P) ↔ ¬ IsCodirectedOrder P := by
  refine ⟨fun hne hcod ↦ (isEmpty_preorderUltrafilter_of_isCodirectedOrder (P := P)).false hne.some,
    fun hnot ↦ ?_⟩
  apply nonempty_preorderUltrafilter_of_no_lower_bound
  by_contra! hcod
  exact hnot ⟨fun a b ↦ hcod a b⟩

/-- On any nonempty preorder `P`, preorder ultrafilters exist if and only if `Set.univ : Set P` is
not an order filter. -/
theorem nonempty_preorderUltrafilter_iff_not_isPFilter_univ [Nonempty P] :
    Nonempty (PreorderUltrafilter P) ↔ ¬ IsPFilter (Set.univ : Set P) := by
  rw [nonempty_preorderUltrafilter_iff_not_isCodirectedOrder, isPFilter_univ_iff, not_and]
  exact ⟨fun h _ ↦ h, fun h ↦ h inferInstance⟩

end PFilter

end ZornAndDichotomy

end Order

/-! ### Powerset specializations -/

namespace Ultrafilter

section PowersetSpecializations

/-- For any nontrivial type `α`, Mathlib's `Ultrafilter α` is canonically equivalent to the subtype
`Order.PFilter.PreorderUltrafilter {s : Set α // s.Nonempty}` of preorder ultrafilters on the
poset of nonempty subsets of `α`. -/
noncomputable def nonemptySetPreorderUltrafilterEquiv (α : Type*) [Nontrivial α] :
    Ultrafilter α ≃ Order.PFilter.PreorderUltrafilter {s : Set α // s.Nonempty} where
  toFun U :=
    ⟨Order.IsPFilter.toPFilter <|
        Order.IsPFilter.of_def (F := {s : {s : Set α // s.Nonempty} | s.val ∈ U})
          ⟨⟨Set.univ, Set.univ_nonempty⟩, U.univ_mem⟩
          (fun s hs t ht ↦
            ⟨⟨s.val ∩ t.val, U.nonempty_of_mem (U.inter_mem hs ht)⟩, U.inter_mem hs ht,
              Set.inter_subset_left, Set.inter_subset_right⟩)
          (fun hst hs ↦ U.mem_of_superset hs hst),
      by
        refine ⟨?_, fun G hle t htG ↦ ?_⟩
        · obtain ⟨x, y, hxy⟩ := exists_pair_ne α
          by_cases hx : ({x} : Set α) ∈ U
          · refine Order.PFilter.isProper_of_notMem
              (x := ⟨{y}, Set.singleton_nonempty y⟩) fun hy ↦ ?_
            have hemp : ({x} ∩ {y} : Set α) = ∅ := by
              ext z
              simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
                iff_false, not_and]
              rintro rfl
              exact hxy
            exact U.empty_notMem (hemp ▸ U.inter_mem hx hy)
          · exact Order.PFilter.isProper_of_notMem (x := ⟨{x}, Set.singleton_nonempty x⟩) hx
        · change t.val ∈ U
          rw [← Ultrafilter.compl_notMem_iff]
          intro htc
          have htcG : ⟨(t.val)ᶜ, U.nonempty_of_mem htc⟩ ∈ G := hle htc
          obtain ⟨w, _, hwt, hwtc⟩ := G.directed t htG ⟨(t.val)ᶜ, U.nonempty_of_mem htc⟩ htcG
          obtain ⟨z, hzw⟩ := w.property
          exact hwtc hzw (hwt hzw)⟩
  invFun F :=
    Ultrafilter.ofComplNotMemIff
      { sets := {A : Set α | ∃ hA : A.Nonempty, ⟨A, hA⟩ ∈ F.val}
        univ_sets := by
          obtain ⟨s₀, hs₀⟩ := F.val.nonempty
          exact ⟨Set.univ_nonempty, F.val.mem_of_le (Set.subset_univ s₀.val) hs₀⟩
        sets_of_superset := fun ⟨hA, hAF⟩ hAB ↦ ⟨hA.mono hAB, F.val.mem_of_le hAB hAF⟩
        inter_sets := fun {A B} ⟨hA, hAF⟩ ⟨hB, hBF⟩ ↦ by
          obtain ⟨w, hwF, hwA, hwB⟩ := F.val.directed _ hAF _ hBF
          exact ⟨w.property.mono (Set.subset_inter hwA hwB),
            F.val.mem_of_le (Set.subset_inter hwA hwB) hwF⟩ }
      (fun A ↦ by
        refine ⟨fun hnot ↦ ?_, fun ⟨hA, hAF⟩ ⟨hAc, hAcF⟩ ↦ ?_⟩
        · have hA : A.Nonempty := by
            rw [← Set.ne_empty_iff_nonempty]
            intro hemp
            have hAcuniv : Aᶜ = Set.univ := by rw [hemp, Set.compl_empty]
            obtain ⟨s₀, hs₀⟩ := F.val.nonempty
            have hAc : Aᶜ.Nonempty := by rw [hAcuniv]; exact Set.univ_nonempty
            exact hnot ⟨hAc, F.val.mem_of_le (fun x _ ↦ show x ∈ Aᶜ from hAcuniv ▸ trivial) hs₀⟩
          refine ⟨hA, ?_⟩
          by_contra hANot
          have hmeet : ∀ t ∈ F.val, (t.val ∩ Aᶜ).Nonempty := by
            intro t ht
            rw [← Set.ne_empty_iff_nonempty]
            intro hemp
            have hsub : t.val ⊆ A := by
              rw [← compl_compl A, Set.subset_compl_iff_disjoint_right,
                Set.disjoint_iff_inter_eq_empty]
              exact hemp
            exact hANot (F.val.mem_of_le hsub ht)
          let G : Order.PFilter {s : Set α // s.Nonempty} :=
            Order.IsPFilter.toPFilter <|
              Order.IsPFilter.of_def (F := {s | ∃ t ∈ F.val, t.val ∩ Aᶜ ⊆ s.val})
                (let ⟨t₀, ht₀⟩ := F.val.nonempty
                 ⟨⟨t₀.val ∩ Aᶜ, hmeet t₀ ht₀⟩, t₀, ht₀, Set.Subset.rfl⟩)
                (fun s₁ ⟨t₁, ht₁, hsub₁⟩ s₂ ⟨t₂, ht₂, hsub₂⟩ ↦ by
                  obtain ⟨t₃, ht₃, ht₃₁, ht₃₂⟩ := F.val.directed t₁ ht₁ t₂ ht₂
                  refine ⟨⟨t₃.val ∩ Aᶜ, hmeet t₃ ht₃⟩, ⟨t₃, ht₃, Set.Subset.rfl⟩, ?_, ?_⟩
                  · exact (Set.inter_subset_inter_left Aᶜ ht₃₁).trans hsub₁
                  · exact (Set.inter_subset_inter_left Aᶜ ht₃₂).trans hsub₂)
                (fun hsub ⟨t, ht, htA⟩ ↦ ⟨t, ht, htA.trans hsub⟩)
          have hFG : F.val ≤ G := fun t ht ↦ ⟨t, ht, Set.inter_subset_left⟩
          have hAc : Aᶜ.Nonempty := by
            rw [← Set.ne_empty_iff_nonempty]
            intro hemp
            have hAuniv : A = Set.univ := Set.compl_empty_iff.mp hemp
            obtain ⟨s₀, hs₀⟩ := F.val.nonempty
            exact hANot (F.val.mem_of_le (fun x _ ↦ show x ∈ A from hAuniv ▸ trivial) hs₀)
          obtain ⟨t₀, ht₀⟩ := F.val.nonempty
          exact hnot ⟨hAc, F.property.isMax hFG ⟨t₀, ht₀, Set.inter_subset_right⟩⟩
        · obtain ⟨w, _, hwA, hwAc⟩ := F.val.directed _ hAF _ hAcF
          obtain ⟨z, hzw⟩ := w.property
          exact hwAc hzw (hwA hzw))
  left_inv U := Ultrafilter.ext fun A ↦
    ⟨by rintro ⟨_, hAU⟩; exact hAU, fun hAU ↦ ⟨U.nonempty_of_mem hAU, hAU⟩⟩
  right_inv F := Order.PFilter.PreorderUltrafilter.ext <|
    SetLike.ext' <| Set.ext fun s ↦ by
      change (∃ hA : s.val.Nonempty, ⟨s.val, hA⟩ ∈ F.val) ↔ s ∈ F.val
      exact ⟨fun ⟨_, hs⟩ ↦ hs, fun hs ↦ ⟨s.property, hs⟩⟩

/-- Forward membership characterization for `Ultrafilter.nonemptySetPreorderUltrafilterEquiv`. -/
@[simp]
lemma mem_nonemptySetPreorderUltrafilterEquiv_apply {α : Type*} [Nontrivial α]
    (U : Ultrafilter α) (s : {s : Set α // s.Nonempty}) :
    s ∈ (nonemptySetPreorderUltrafilterEquiv α U).val ↔ s.val ∈ U :=
  Iff.rfl

/-- Inverse membership characterization for `Ultrafilter.nonemptySetPreorderUltrafilterEquiv`. -/
@[simp]
lemma mem_nonemptySetPreorderUltrafilterEquiv_symm_apply {α : Type*} [Nontrivial α]
    (F : Order.PFilter.PreorderUltrafilter {s : Set α // s.Nonempty}) (A : Set α) :
    A ∈ (nonemptySetPreorderUltrafilterEquiv α).symm F ↔ ∃ hA : A.Nonempty, ⟨A, hA⟩ ∈ F.val :=
  Iff.rfl

/-- Membership of a nonempty subset `s` in `(nonemptySetPreorderUltrafilterEquiv α).symm F`. -/
lemma nonempty_mem_nonemptySetPreorderUltrafilterEquiv_symm_iff {α : Type*} [Nontrivial α]
    (F : Order.PFilter.PreorderUltrafilter {s : Set α // s.Nonempty})
    (s : {s : Set α // s.Nonempty}) :
    s.val ∈ (nonemptySetPreorderUltrafilterEquiv α).symm F ↔ s ∈ F.val := by
  rw [mem_nonemptySetPreorderUltrafilterEquiv_symm_apply]
  exact ⟨fun ⟨_, hs⟩ ↦ hs, fun hs ↦ ⟨s.property, hs⟩⟩

/-- For any type `α`, Mathlib's `Ultrafilter α` is canonically equivalent to the subtype
`{F : Order.PFilter (Set α) // F.IsMaximalProper}` of maximal proper filters on `Set α`. -/
noncomputable def maximalProperPFilterEquiv (α : Type*) :
    Ultrafilter α ≃ {F : Order.PFilter (Set α) // PaperLib.Order.PFilter.IsMaximalProper F} where
  toFun U :=
    ⟨Order.IsPFilter.toPFilter <|
        Order.IsPFilter.of_def (F := {s : Set α | s ∈ U})
          ⟨Set.univ, U.univ_mem⟩
          (fun s hs t ht ↦
            ⟨s ∩ t, U.inter_mem hs ht, Set.inter_subset_left, Set.inter_subset_right⟩)
          (fun hst hs ↦ U.mem_of_superset hs hst),
      by
        rw [PaperLib.Order.PFilter.isMaximalProper_iff]
        refine ⟨Order.PFilter.isProper_of_notMem (x := ∅) U.empty_notMem,
          fun G hG hle s hsG ↦ ?_⟩
        change s ∈ U
        rw [← Ultrafilter.compl_notMem_iff]
        intro hsc
        obtain ⟨z, hzG, hzs, hzsc⟩ := G.directed s hsG sᶜ (hle hsc)
        have hzbot : z ≤ (⊥ : Set α) := fun x hxz ↦ hzsc hxz (hzs hxz)
        exact Order.PFilter.isProper_iff_bot_notMem.mp hG (G.mem_of_le hzbot hzG)⟩
  invFun F :=
    Ultrafilter.ofComplNotMemIff
      { sets := (F.val : Set (Set α))
        univ_sets := by
          obtain ⟨s₀, hs₀⟩ := F.val.nonempty
          exact F.val.mem_of_le (Set.subset_univ s₀) hs₀
        sets_of_superset := fun hs hst ↦ F.val.mem_of_le hst hs
        inter_sets := fun {s t} hs ht ↦ by
          obtain ⟨z, hz, hzs, hzt⟩ := F.val.directed s hs t ht
          exact F.val.mem_of_le (Set.subset_inter hzs hzt) hz }
      (fun s ↦ by
        refine ⟨fun hsc ↦ ?_, fun hs hsc ↦ ?_⟩
        · have hprime := PaperLib.Order.PFilter.isMaximalProper_iff_isPrime.mp F.property
          have huniv : s ∪ sᶜ ∈ F.val := by
            rw [Set.union_compl_self]
            obtain ⟨s₀, hs₀⟩ := F.val.nonempty
            exact F.val.mem_of_le (Set.subset_univ s₀) hs₀
          rcases (PaperLib.Order.PFilter.isPrime_iff_isProper_and_sup.mp hprime).2 s sᶜ huniv with
            hs | hsc'
          · exact hs
          · exact (hsc hsc').elim
        · obtain ⟨z, hz, hzs, hzsc⟩ := F.val.directed s hs sᶜ hsc
          have hzbot : z ≤ (⊥ : Set α) := fun x hxz ↦ hzsc hxz (hzs hxz)
          exact Order.PFilter.isProper_iff_bot_notMem.mp F.property.isProper
              (F.val.mem_of_le hzbot hz))
  left_inv U := Ultrafilter.ext fun _ ↦ Iff.rfl
  right_inv F := Subtype.ext (SetLike.ext' rfl)

/-- Forward membership characterization for `Ultrafilter.maximalProperPFilterEquiv`. -/
@[simp]
lemma mem_maximalProperPFilterEquiv_apply {α : Type*} (U : Ultrafilter α) (s : Set α) :
    s ∈ (maximalProperPFilterEquiv α U).val ↔ s ∈ U :=
  Iff.rfl

/-- Inverse membership characterization for `Ultrafilter.maximalProperPFilterEquiv`. -/
@[simp]
lemma mem_maximalProperPFilterEquiv_symm_apply {α : Type*}
    (F : {F : Order.PFilter (Set α) // PaperLib.Order.PFilter.IsMaximalProper F}) (s : Set α) :
    s ∈ (maximalProperPFilterEquiv α).symm F ↔ s ∈ F.val :=
  Iff.rfl

end PowersetSpecializations

end Ultrafilter

/-! ### Positive and negative separation witnesses -/

namespace Order.PFilter

section SeparationWitnesses

/-- The principal filter generated by `(true, false)` in the V-shaped three-element poset
`{x : Bool × Bool // x ≠ (false, false)}` is a preorder ultrafilter. -/
theorem isPreorderUltrafilter_principal_vShaped_left :
    (principal (⟨(true, false), by decide⟩ :
      {x : Bool × Bool // x ≠ (false, false)})).IsPreorderUltrafilter := by
  refine isPreorderUltrafilter_principal_of_isProper_of_minimal ?_ ?_
  · refine isProper_of_notMem (x := ⟨(false, true), by decide⟩) ?_
    rw [mem_principal]
    decide
  · rintro ⟨⟨a, b⟩, hab⟩ hle
    cases a <;> cases b <;> first | exact absurd rfl hab | simp_all

/-- The principal filter generated by `(false, true)` in the V-shaped three-element poset
`{x : Bool × Bool // x ≠ (false, false)}` is a preorder ultrafilter. -/
theorem isPreorderUltrafilter_principal_vShaped_right :
    (principal (⟨(false, true), by decide⟩ :
      {x : Bool × Bool // x ≠ (false, false)})).IsPreorderUltrafilter := by
  refine isPreorderUltrafilter_principal_of_isProper_of_minimal ?_ ?_
  · refine isProper_of_notMem (x := ⟨(true, false), by decide⟩) ?_
    rw [mem_principal]
    decide
  · rintro ⟨⟨a, b⟩, hab⟩ hle
    cases a <;> cases b <;> first | exact absurd rfl hab | simp_all

/-- Positive witness: the V-shaped three-element poset `{x : Bool × Bool // x ≠ (false, false)}`
admits a preorder ultrafilter. -/
theorem nonempty_preorderUltrafilter_vShaped :
    Nonempty (PreorderUltrafilter {x : Bool × Bool // x ≠ (false, false)}) :=
  ⟨⟨_, isPreorderUltrafilter_principal_vShaped_left⟩⟩

/-- Positive separation witness: the V-shaped three-element poset
`{x : Bool × Bool // x ≠ (false, false)}` has at least two distinct preorder ultrafilters. -/
theorem nontrivial_preorderUltrafilter_vShaped :
    Nontrivial (PreorderUltrafilter {x : Bool × Bool // x ≠ (false, false)}) := by
  refine ⟨⟨⟨_, isPreorderUltrafilter_principal_vShaped_left⟩,
    ⟨_, isPreorderUltrafilter_principal_vShaped_right⟩, ?_⟩⟩
  intro h
  have hmem : (⟨(true, false), by decide⟩ : {x : Bool × Bool // x ≠ (false, false)}) ∈
      (⟨principal (⟨(false, true), by decide⟩ : {x : Bool × Bool // x ≠ (false, false)}),
        isPreorderUltrafilter_principal_vShaped_right⟩ :
        PreorderUltrafilter {x : Bool × Bool // x ≠ (false, false)}).val :=
    h ▸ mem_principal.mpr le_rfl
  rw [PreorderUltrafilter.coe_mk, mem_principal] at hmem
  exact absurd hmem (by decide)

/-- Every principal order filter on `ℕᵒᵈ` is proper (and `ℕᵒᵈ` has no bottom element). -/
theorem isProper_principal_orderDual_nat (a : ℕᵒᵈ) :
    (principal a : Order.PFilter ℕᵒᵈ).IsProper := by
  refine isProper_of_notMem (x := OrderDual.toDual (OrderDual.ofDual a + 1)) ?_
  rw [mem_principal, OrderDual.le_toDual]
  omega

/-- On `ℕᵒᵈ`, `Set.univ` is an order filter even though every principal filter is proper. -/
theorem _root_.Order.isPFilter_univ_orderDual_nat :
    Order.IsPFilter (Set.univ : Set ℕᵒᵈ) :=
  Order.isPFilter_univ_iff.mpr ⟨inferInstance, inferInstance⟩

/-- Negative witness on `ℕᵒᵈ`: `Order.PFilter.PreorderUltrafilter ℕᵒᵈ` is empty despite every
principal filter on `ℕᵒᵈ` being proper. -/
theorem isEmpty_preorderUltrafilter_orderDual_nat :
    IsEmpty (PreorderUltrafilter ℕᵒᵈ) :=
  isEmpty_preorderUltrafilter_of_isCodirectedOrder

/-- Sharpness witness on `Empty`: `¬ Order.IsPFilter (Set.univ : Set Empty)` holds. -/
theorem _root_.Order.not_isPFilter_univ_empty :
    ¬ Order.IsPFilter (Set.univ : Set Empty) := by
  rw [Order.isPFilter_univ_iff]
  rintro ⟨⟨x⟩, _⟩
  exact x.elim

/-- Sharpness witness on `Empty`: `Order.PFilter.PreorderUltrafilter Empty` is empty even though
`¬ Order.IsPFilter (Set.univ : Set Empty)`, showing that nonemptiness of the ambient preorder is
indispensable in `Order.PFilter.nonempty_preorderUltrafilter_iff_not_isPFilter_univ`. -/
theorem isEmpty_preorderUltrafilter_empty :
    IsEmpty (PreorderUltrafilter Empty) :=
  isEmpty_preorderUltrafilter_of_isCodirectedOrder

/-- On the powerset `Set ℕ`, `Set.univ : Set (Set ℕ)` is an order filter (witnessed by `∅`). -/
theorem _root_.Order.isPFilter_univ_set_nat :
    Order.IsPFilter (Set.univ : Set (Set ℕ)) :=
  Order.isPFilter_univ_iff.mpr ⟨inferInstance, inferInstance⟩

/-- Sharpness witness separating Kunen's preorder ultrafilters from lattice maximal proper
filters: `Order.PFilter.PreorderUltrafilter (Set ℕ)` is empty, whereas
`{F : Order.PFilter (Set ℕ) // F.IsMaximalProper}` is nonempty. -/
theorem isEmpty_preorderUltrafilter_set_nat :
    IsEmpty (PreorderUltrafilter (Set ℕ)) :=
  isEmpty_preorderUltrafilter_of_isCodirectedOrder

end SeparationWitnesses

end Order.PFilter
