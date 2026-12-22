module

public import PaperLib.Order.PartialOrder.Mereology.Supplementation
public import Mathlib.Order.TypeTags

import Mathlib.Order.WithBot

/-!
# Existentially Involved Mereologies

This module defines the existentially involved mereological systems over an arbitrary carrier `U`
with primitive strict parthood `P : U → U → Prop` (using Mathlib's `IsStrictOrder U P`), building
on `PaperLib.Order.PartialOrder.Mereology.Basic` and
`PaperLib.Order.PartialOrder.Mereology.Supplementation`, together with canonical noncomputable
mereological operations (`condProd`, `condBinSum`, `mereoDiff`, `binSum`, `unity`, `mereoCompl`),
the one-element top extension `withTopPart` on `WithTop U`, and core structural bridges required for
lattice-theoretic correspondence.

## Main declarations

- Existentially involved axioms and systems:
  `PaperLib.Mereology.SupSubSum`, `PaperLib.Mereology.SumEqSup`,
  `PaperLib.Mereology.NonemptySupSubSum`, `PaperLib.Mereology.SumEqNonemptySup`,
  `PaperLib.Mereology.IsMereologicalStrictPartialOrder`,
  `PaperLib.Mereology.IsWeakMereologicalStrictPartialOrder`, `PaperLib.Mereology.HasCondProd`,
  `PaperLib.Mereology.IsMinimalExtensionalMereology`, `PaperLib.Mereology.HasCondBinSum`,
  `PaperLib.Mereology.HasCondBinSumOv`, `PaperLib.Mereology.IsMinimalClosureMereology`,
  `PaperLib.Mereology.SatisfiesSSSP`, `PaperLib.Mereology.HasBinSum`,
  `PaperLib.Mereology.HasUnity`, `PaperLib.Mereology.IsGrzegorczykMereology`,
  `PaperLib.Mereology.IsGrzegorczykMereologyWithUnity`,
  `PaperLib.Mereology.HasArbitraryNonemptySum`, `PaperLib.Mereology.IsClassicalMereology`.
- Mereological operations and `withTopPart`:
  `PaperLib.Mereology.condProd`, `PaperLib.Mereology.condProd_spec`,
  `PaperLib.Mereology.condProd_eq`, `PaperLib.Mereology.condBinSum`,
  `PaperLib.Mereology.condBinSum_spec`, `PaperLib.Mereology.mereoDiff`,
  `PaperLib.Mereology.mereoDiff_spec`, `PaperLib.Mereology.ingrediens_mereoDiff_iff`,
  `PaperLib.Mereology.isPartSum_mereoDiff`, `PaperLib.Mereology.mereoDiff_eq`,
  `PaperLib.Mereology.binSum`, `PaperLib.Mereology.binSum_spec`, `PaperLib.Mereology.binSum_eq`,
  `PaperLib.Mereology.unity`, `PaperLib.Mereology.unity_spec`, `PaperLib.Mereology.unity_eq`,
  `PaperLib.Mereology.not_ingrediens_unity_of_ne`, `PaperLib.Mereology.mereoCompl`,
  `PaperLib.Mereology.mereoCompl_spec`, `PaperLib.Mereology.isPartSum_mereoCompl`,
  `PaperLib.Mereology.binSum_mereoCompl`, `PaperLib.Mereology.withTopPart`,
  `PaperLib.Mereology.isStrictOrder_withTopPart`, `PaperLib.Mereology.isUnity_top_withTopPart`.
- Core structural bridges:
  `PaperLib.Mereology.SatisfiesSSSP.satisfiesSSP`,
  `PaperLib.Mereology.SatisfiesSSSP.sumEqNonemptySup`,
  `PaperLib.Mereology.SatisfiesSSSP.hasCondProd`,
  `PaperLib.Mereology.IsClassicalMereology.hasUnity`,
  `PaperLib.Mereology.IsClassicalMereology.hasBinSum`,
  `PaperLib.Mereology.IsClassicalMereology.satisfiesSSP`,
  `PaperLib.Mereology.IsClassicalMereology.satisfiesSSSP`,
  `PaperLib.Mereology.IsClassicalMereology.isGrzegorczykMereology`,
  `PaperLib.Mereology.IsClassicalMereology.isGrzegorczykMereologyWithUnity`,
  `PaperLib.Mereology.IsClassicalMereology.sumEqNonemptySup`.

## References

* Andrzej Pietruszczak, *Different Theories of Parts*, arXiv:2412.06663 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.Mereology

/-! ### Involved Systems and Definitions -/

section Definitions

variable {U : Type*} {P : U → U → Prop}

/-- Inclusion of mereological suprema into mereological sums: every supremum of `S` is a sum of
`S`. -/
def SupSubSum (P : U → U → Prop) : Prop :=
  ∀ S x, IsSup P x S → IsPartSum P x S

theorem supSubSum_def (P : U → U → Prop) :
    SupSubSum P ↔ ∀ S x, IsSup P x S → IsPartSum P x S :=
  Iff.rfl

/-- Equality of mereological sums and mereological suprema: `x` is a sum of `S` if and only if
`x` is a supremum of `S`. -/
def SumEqSup (P : U → U → Prop) : Prop :=
  ∀ S x, IsPartSum P x S ↔ IsSup P x S

theorem sumEqSup_def (P : U → U → Prop) :
    SumEqSup P ↔ ∀ S x, IsPartSum P x S ↔ IsSup P x S :=
  Iff.rfl

/-- Nonempty supremum-to-sum inclusion (`†`): every supremum of a nonempty set `S` is a sum of
`S`. -/
def NonemptySupSubSum (P : U → U → Prop) : Prop :=
  ∀ S x, S.Nonempty → IsSup P x S → IsPartSum P x S

theorem nonemptySupSubSum_def (P : U → U → Prop) :
    NonemptySupSubSum P ↔ ∀ S x, S.Nonempty → IsSup P x S → IsPartSum P x S :=
  Iff.rfl

/-- Agreement of sums with suprema of nonempty sets (`‡`): `x` is a sum of `S` if and only if `S`
is nonempty and `x` is a supremum of `S`. -/
def SumEqNonemptySup (P : U → U → Prop) : Prop :=
  ∀ S x, IsPartSum P x S ↔ S.Nonempty ∧ IsSup P x S

theorem sumEqNonemptySup_def (P : U → U → Prop) :
    SumEqNonemptySup P ↔ ∀ S x, IsPartSum P x S ↔ S.Nonempty ∧ IsSup P x S :=
  Iff.rfl

/-- Mereological strict partial order (non-degenerate variant): `P` is a strict partial order
(`IsStrictOrder U P`) satisfying `SumEqSup P`. -/
def IsMereologicalStrictPartialOrder (P : U → U → Prop) : Prop :=
  IsStrictOrder U P ∧ SumEqSup P

theorem isMereologicalStrictPartialOrder_def (P : U → U → Prop) :
    IsMereologicalStrictPartialOrder P ↔ IsStrictOrder U P ∧ SumEqSup P :=
  Iff.rfl

/-- Projection to `IsStrictOrder U P` from a mereological strict partial order. -/
theorem IsMereologicalStrictPartialOrder.isStrictOrder
    (h : IsMereologicalStrictPartialOrder P) : IsStrictOrder U P :=
  h.1

/-- Projection to `SumEqSup P` from a mereological strict partial order. -/
theorem IsMereologicalStrictPartialOrder.sumEqSup
    (h : IsMereologicalStrictPartialOrder P) : SumEqSup P :=
  h.2

/-- Weak mereological strict partial order (allowing degenerate one-element structures): `P` is a
strict partial order (`IsStrictOrder U P`) satisfying `SumEqNonemptySup P`. -/
def IsWeakMereologicalStrictPartialOrder (P : U → U → Prop) : Prop :=
  IsStrictOrder U P ∧ SumEqNonemptySup P

theorem isWeakMereologicalStrictPartialOrder_def (P : U → U → Prop) :
    IsWeakMereologicalStrictPartialOrder P ↔ IsStrictOrder U P ∧ SumEqNonemptySup P :=
  Iff.rfl

/-- Projection to `IsStrictOrder U P` from a weak mereological strict partial order. -/
theorem IsWeakMereologicalStrictPartialOrder.isStrictOrder
    (h : IsWeakMereologicalStrictPartialOrder P) : IsStrictOrder U P :=
  h.1

/-- Projection to `SumEqNonemptySup P` from a weak mereological strict partial order. -/
theorem IsWeakMereologicalStrictPartialOrder.sumEqNonemptySup
    (h : IsWeakMereologicalStrictPartialOrder P) : SumEqNonemptySup P :=
  h.2

/-- Conditional binary product axiom (`c∃⊓`): any two overlapping objects `x` and `y` admit an
object `z` whose ingredienses are precisely the common ingredienses of `x` and `y`. -/
def HasCondProd (P : U → U → Prop) : Prop :=
  ∀ x y, overlaps P x y → ∃ z, ∀ u, ingrediens P u z ↔ ingrediens P u x ∧ ingrediens P u y

theorem hasCondProd_def (P : U → U → Prop) :
    HasCondProd P ↔
      ∀ x y, overlaps P x y → ∃ z, ∀ u, ingrediens P u z ↔ ingrediens P u x ∧ ingrediens P u y :=
  Iff.rfl

/-- Simons' Minimal Extensional Mereology (`MEM`): a transitive parthood relation satisfying
`SatisfiesWSP` and conditional binary products `HasCondProd`. -/
def IsMinimalExtensionalMereology (P : U → U → Prop) : Prop :=
  IsTrans U P ∧ SatisfiesWSP P ∧ HasCondProd P

theorem isMinimalExtensionalMereology_def (P : U → U → Prop) :
    IsMinimalExtensionalMereology P ↔ IsTrans U P ∧ SatisfiesWSP P ∧ HasCondProd P :=
  Iff.rfl

/-- Transitivity of `P` in Minimal Extensional Mereology. -/
theorem IsMinimalExtensionalMereology.trans (h : IsMinimalExtensionalMereology P) :
    IsTrans U P :=
  h.1

/-- Weak Supplementation in Minimal Extensional Mereology. -/
theorem IsMinimalExtensionalMereology.satisfiesWSP (h : IsMinimalExtensionalMereology P) :
    SatisfiesWSP P :=
  h.2.1

/-- Conditional binary products in Minimal Extensional Mereology. -/
theorem IsMinimalExtensionalMereology.hasCondProd (h : IsMinimalExtensionalMereology P) :
    HasCondProd P :=
  h.2.2

/-- Strict partial order induced by Minimal Extensional Mereology (since `WSP` gives irrefl). -/
theorem IsMinimalExtensionalMereology.isStrictOrder
    (h : IsMinimalExtensionalMereology P) : IsStrictOrder U P :=
  @IsStrictOrder.mk U P h.satisfiesWSP.irrefl h.trans

/-- Conditional binary sum axiom (`c∃⊔`): whenever `x` and `y` share a common upper bound under
`ingrediens P`, there exists a mereological sum of `{x, y}`. -/
def HasCondBinSum (P : U → U → Prop) : Prop :=
  ∀ x y, (∃ u, ingrediens P x u ∧ ingrediens P y u) → ∃ z, IsPartSum P z ({x, y} : Set U)

theorem hasCondBinSum_def (P : U → U → Prop) :
    HasCondBinSum P ↔
      ∀ x y, (∃ u, ingrediens P x u ∧ ingrediens P y u) → ∃ z, IsPartSum P z ({x, y} : Set U) :=
  Iff.rfl

/-- Overlapping formulation of `HasCondBinSum`: bounded pairs `{x, y}` admit an element `z`
overlapping precisely the elements overlapping `x` or `y`. -/
def HasCondBinSumOv (P : U → U → Prop) : Prop :=
  ∀ x y, (∃ u, ingrediens P x u ∧ ingrediens P y u) →
    ∃ z, ∀ u, overlaps P u z ↔ overlaps P u x ∨ overlaps P u y

theorem hasCondBinSumOv_def (P : U → U → Prop) :
    HasCondBinSumOv P ↔
      ∀ x y, (∃ u, ingrediens P x u ∧ ingrediens P y u) →
        ∃ z, ∀ u, overlaps P u z ↔ overlaps P u x ∨ overlaps P u y :=
  Iff.rfl

/-- Minimal Closure Mereology (`MCM`): Minimal Extensional Mereology strengthened with
`HasCondBinSum`. -/
def IsMinimalClosureMereology (P : U → U → Prop) : Prop :=
  IsMinimalExtensionalMereology P ∧ HasCondBinSum P

theorem isMinimalClosureMereology_def (P : U → U → Prop) :
    IsMinimalClosureMereology P ↔ IsMinimalExtensionalMereology P ∧ HasCondBinSum P :=
  Iff.rfl

/-- Projection to `IsMinimalExtensionalMereology P` from Minimal Closure Mereology. -/
theorem IsMinimalClosureMereology.isMinimalExtensionalMereology
    (h : IsMinimalClosureMereology P) : IsMinimalExtensionalMereology P :=
  h.1

/-- Projection to `HasCondBinSum P` from Minimal Closure Mereology. -/
theorem IsMinimalClosureMereology.hasCondBinSum (h : IsMinimalClosureMereology P) :
    HasCondBinSum P :=
  h.2

/-- Strong Super-Supplementation Principle (`SSP+`): whenever `x` is not an ingrediens of `y`,
there exists a greatest ingrediens `z` of `x` exterior to `y`. -/
def SatisfiesSSSP (P : U → U → Prop) : Prop :=
  ∀ x y, ¬ ingrediens P x y →
    ∃ z, ingrediens P z x ∧ exterior P z y ∧
      ∀ u, ingrediens P u x ∧ exterior P u y → ingrediens P u z

theorem satisfiesSSSP_def (P : U → U → Prop) :
    SatisfiesSSSP P ↔
      ∀ x y, ¬ ingrediens P x y →
        ∃ z, ingrediens P z x ∧ exterior P z y ∧
          ∀ u, ingrediens P u x ∧ exterior P u y → ingrediens P u z :=
  Iff.rfl

/-- Unconditional binary sum axiom (`∃⊔`): any two objects `x` and `y` admit a mereological sum.
-/
def HasBinSum (P : U → U → Prop) : Prop :=
  ∀ x y, ∃ z, IsPartSum P z ({x, y} : Set U)

theorem hasBinSum_def (P : U → U → Prop) :
    HasBinSum P ↔ ∀ x y, ∃ z, IsPartSum P z ({x, y} : Set U) :=
  Iff.rfl

/-- Existence of a mereological unity: there exists `x` of which every object is an ingrediens. -/
def HasUnity (P : U → U → Prop) : Prop :=
  ∃ x, IsUnity P x

theorem hasUnity_def (P : U → U → Prop) : HasUnity P ↔ ∃ x, IsUnity P x :=
  Iff.rfl

/-- Grzegorczykian mereology: a strict partial order (`IsStrictOrder U P`) satisfying
`SatisfiesSSSP` (`SSP+`) and unconditional binary sums `HasBinSum` (`∃⊔`). -/
def IsGrzegorczykMereology (P : U → U → Prop) : Prop :=
  IsStrictOrder U P ∧ SatisfiesSSSP P ∧ HasBinSum P

theorem isGrzegorczykMereology_def (P : U → U → Prop) :
    IsGrzegorczykMereology P ↔ IsStrictOrder U P ∧ SatisfiesSSSP P ∧ HasBinSum P :=
  Iff.rfl

/-- Strict partial order component of a Grzegorczykian mereology. -/
theorem IsGrzegorczykMereology.isStrictOrder (h : IsGrzegorczykMereology P) :
    IsStrictOrder U P :=
  h.1

/-- Strong Super-Supplementation component of a Grzegorczykian mereology. -/
theorem IsGrzegorczykMereology.satisfiesSSSP (h : IsGrzegorczykMereology P) :
    SatisfiesSSSP P :=
  h.2.1

/-- Unconditional binary sum component of a Grzegorczykian mereology. -/
theorem IsGrzegorczykMereology.hasBinSum (h : IsGrzegorczykMereology P) : HasBinSum P :=
  h.2.2

/-- Grzegorczykian mereology with unity: a Grzegorczykian mereology possessing a unity. -/
def IsGrzegorczykMereologyWithUnity (P : U → U → Prop) : Prop :=
  IsGrzegorczykMereology P ∧ HasUnity P

theorem isGrzegorczykMereologyWithUnity_def (P : U → U → Prop) :
    IsGrzegorczykMereologyWithUnity P ↔ IsGrzegorczykMereology P ∧ HasUnity P :=
  Iff.rfl

/-- Underlying Grzegorczykian mereology from `IsGrzegorczykMereologyWithUnity`. -/
theorem IsGrzegorczykMereologyWithUnity.isGrzegorczykMereology
    (h : IsGrzegorczykMereologyWithUnity P) : IsGrzegorczykMereology P :=
  h.1

/-- Unity component from `IsGrzegorczykMereologyWithUnity`. -/
theorem IsGrzegorczykMereologyWithUnity.hasUnity
    (h : IsGrzegorczykMereologyWithUnity P) : HasUnity P :=
  h.2

/-- Unrestricted fusion axiom (`∃Sum`): every nonempty subset `S` of `U` admits a sum. -/
def HasArbitraryNonemptySum (P : U → U → Prop) : Prop :=
  ∀ S : Set U, S.Nonempty → ∃ x, IsPartSum P x S

theorem hasArbitraryNonemptySum_def (P : U → U → Prop) :
    HasArbitraryNonemptySum P ↔ ∀ S : Set U, S.Nonempty → ∃ x, IsPartSum P x S :=
  Iff.rfl

/-- Classical (Leśniewskian) mereology: a strict partial order (`IsStrictOrder U P`) satisfying
`HasUniqueSum` and unrestricted nonempty fusion `HasArbitraryNonemptySum`. -/
def IsClassicalMereology (P : U → U → Prop) : Prop :=
  IsStrictOrder U P ∧ HasUniqueSum P ∧ HasArbitraryNonemptySum P

theorem isClassicalMereology_def (P : U → U → Prop) :
    IsClassicalMereology P ↔ IsStrictOrder U P ∧ HasUniqueSum P ∧ HasArbitraryNonemptySum P :=
  Iff.rfl

/-- Strict partial order component of a classical mereological structure. -/
theorem IsClassicalMereology.isStrictOrder (h : IsClassicalMereology P) : IsStrictOrder U P :=
  h.1

/-- Uniqueness of sums in a classical mereological structure. -/
theorem IsClassicalMereology.hasUniqueSum (h : IsClassicalMereology P) : HasUniqueSum P :=
  h.2.1

/-- Unrestricted nonempty fusion in a classical mereological structure. -/
theorem IsClassicalMereology.hasArbitraryNonemptySum (h : IsClassicalMereology P) :
    HasArbitraryNonemptySum P :=
  h.2.2

end Definitions

/-! ### Operations and Core Structural Bridges -/

section OperationsAndBridges

variable {U : Type*} {P : U → U → Prop}

/-- The mereological product `x ⊓ y` of two overlapping elements `x` and `y` under `HasCondProd`.
-/
noncomputable def condProd (hcp : HasCondProd P) {x y : U} (hxy : overlaps P x y) : U :=
  (hcp x y hxy).choose

/-- Defining specification of `condProd`: `u` is an ingrediens of `condProd hcp hxy` if and only
if `u` is an ingrediens of both `x` and `y`. -/
theorem condProd_spec (hcp : HasCondProd P) {x y : U} (hxy : overlaps P x y) (u : U) :
    ingrediens P u (condProd hcp hxy) ↔ ingrediens P u x ∧ ingrediens P u y :=
  (hcp x y hxy).choose_spec u

/-- Uniqueness characterization of `condProd` under strict antisymmetry. -/
theorem condProd_eq (hant : IsAntisymmStrict P) (hcp : HasCondProd P) {x y z : U}
    (hxy : overlaps P x y)
    (hz : ∀ u, ingrediens P u z ↔ ingrediens P u x ∧ ingrediens P u y) :
    z = condProd hcp hxy :=
  (hasIngrediensExtensionality_def P).1 (hasIngrediensExtensionality_of_antisymm hant) z
    (condProd hcp hxy) fun u ↦ (hz u).trans (condProd_spec hcp hxy u).symm

/-- Conditional binary sum `x ⊔ y` of two elements with a common upper bound under `HasCondBinSum`.
-/
noncomputable def condBinSum (hcb : HasCondBinSum P) {x y : U}
    (hbdd : ∃ u, ingrediens P x u ∧ ingrediens P y u) : U :=
  (hcb x y hbdd).choose

/-- Defining specification of `condBinSum`: `condBinSum` is a mereological sum of `{x, y}`. -/
theorem condBinSum_spec (hcb : HasCondBinSum P) {x y : U}
    (hbdd : ∃ u, ingrediens P x u ∧ ingrediens P y u) :
    IsPartSum P (condBinSum hcb hbdd) ({x, y} : Set U) :=
  (hcb x y hbdd).choose_spec

/-- Strong Super-Supplementation entails Strong Supplementation. -/
theorem SatisfiesSSSP.satisfiesSSP (h : SatisfiesSSSP P) : SatisfiesSSP P :=
  (satisfiesSSP_def P).2 fun x y hnxy ↦
    let ⟨z, hzx, hzy, _⟩ := h x y hnxy
    ⟨z, hzx, hzy⟩

/-- In a strict partial order (`IsStrictOrder U P`), `SatisfiesSSSP P` entails `SumEqNonemptySup P`
(`‡`). -/
theorem SatisfiesSSSP.sumEqNonemptySup (hspo : IsStrictOrder U P) (h : SatisfiesSSSP P) :
    SumEqNonemptySup P := by
  have _ := hspo
  rw [sumEqNonemptySup_def]
  intro S x
  refine ⟨fun hx ↦ ⟨hx.nonempty, (sumSubSup_def P).1
    ((satisfiesSSP_iff_sumSubSup hspo.toIsTrans).1 h.satisfiesSSP) S x hx⟩,
    fun ⟨⟨s₀, hs₀⟩, hsup⟩ ↦ ?_⟩
  rw [isSup_def] at hsup
  rw [isPartSum_def]
  refine ⟨hsup.1, fun u hux ↦ ?_⟩
  by_contra hno
  push Not at hno
  have hnxu : ¬ ingrediens P x u := fun hxu ↦
    hno s₀ hs₀ (overlaps_of_ingrediens (ingrediens_trans (hsup.1 s₀ hs₀) hxu))
  rcases h x u hnxu with ⟨z, _, hzu, hmax⟩
  have hxz : ingrediens P x z :=
    hsup.2 z fun s hsS ↦ hmax s ⟨hsup.1 s hsS, (not_overlaps_iff_exterior P s u).1 (hno s hsS)⟩
  exact (not_overlaps_iff_exterior P z u).2 hzu (overlaps_symm (overlaps_of_ingrediens
    (ingrediens_trans hux hxz)))

/-- Under `SatisfiesSSSP P`, the mereological difference `x - y` when `¬ ingrediens P x y`. -/
noncomputable def mereoDiff (hsssp : SatisfiesSSSP P) {x y : U} (hnxy : ¬ ingrediens P x y) : U :=
  (hsssp x y hnxy).choose

/-- Defining specification of `mereoDiff`. -/
theorem mereoDiff_spec (hsssp : SatisfiesSSSP P) {x y : U} (hnxy : ¬ ingrediens P x y) :
    ingrediens P (mereoDiff hsssp hnxy) x ∧ exterior P (mereoDiff hsssp hnxy) y ∧
      ∀ u, ingrediens P u x ∧ exterior P u y → ingrediens P u (mereoDiff hsssp hnxy) :=
  (hsssp x y hnxy).choose_spec

/-- Under `IsStrictOrder U P` and `SatisfiesSSSP P`, `u` is an ingrediens of `mereoDiff hsssp hnxy`
if and only if `u` is an ingrediens of `x` exterior to `y`. -/
theorem ingrediens_mereoDiff_iff (hspo : IsStrictOrder U P) (hsssp : SatisfiesSSSP P)
    {x y : U} (hnxy : ¬ ingrediens P x y) (u : U) :
    ingrediens P u (mereoDiff hsssp hnxy) ↔ ingrediens P u x ∧ exterior P u y := by
  have _ := hspo
  rcases mereoDiff_spec hsssp hnxy with ⟨hdx, hdy, hmax⟩
  exact ⟨fun hud ↦ ⟨ingrediens_trans hud hdx,
    exterior_symm (exterior_anti_right (exterior_symm hdy) hud)⟩, hmax u⟩

/-- Under `IsStrictOrder U P` and `SatisfiesSSSP P`, `mereoDiff hsssp hnxy` is a mereological sum
of `{u : U | ingrediens P u x ∧ exterior P u y}`. -/
theorem isPartSum_mereoDiff (hspo : IsStrictOrder U P) (hsssp : SatisfiesSSSP P)
    {x y : U} (hnxy : ¬ ingrediens P x y) :
    IsPartSum P (mereoDiff hsssp hnxy) {u : U | ingrediens P u x ∧ exterior P u y} := by
  have hset : {u : U | ingrediens P u x ∧ exterior P u y} =
      {u : U | ingrediens P u (mereoDiff hsssp hnxy)} :=
    Set.ext fun u ↦ (ingrediens_mereoDiff_iff hspo hsssp hnxy u).symm
  rw [hset]
  exact isPartSum_ingredienses P (mereoDiff hsssp hnxy)

/-- Uniqueness characterization of `mereoDiff`. -/
theorem mereoDiff_eq (hspo : IsStrictOrder U P) (hsssp : SatisfiesSSSP P)
    {x y z : U} (hnxy : ¬ ingrediens P x y)
    (hz : IsPartSum P z {u : U | ingrediens P u x ∧ exterior P u y}) :
    z = mereoDiff hsssp hnxy :=
  have _ := hspo
  (hasUniqueSum_def P).1
    (hsssp.satisfiesSSP.hasUniqueSum isAntisymmStrict_of_isStrictOrder hspo.toIsTrans)
    {u : U | ingrediens P u x ∧ exterior P u y} z (mereoDiff hsssp hnxy)
    hz (isPartSum_mereoDiff hspo hsssp hnxy)

/-- When `x` and `y` overlap and `¬ ingrediens P x y`, `x` is not an ingrediens of `x - y`. -/
theorem not_ingrediens_mereoDiff_of_overlaps (htr : IsTrans U P) (hsssp : SatisfiesSSSP P)
    {x y : U} (hov : overlaps P x y) (hnxy : ¬ ingrediens P x y) :
    ¬ ingrediens P x (mereoDiff hsssp hnxy) := by
  have _ := htr
  intro hxd
  rw [overlaps_part_def] at hov
  rcases hov with ⟨w, hwx, hwy⟩
  exact (not_overlaps_iff_exterior P _ y).2 (mereoDiff_spec hsssp hnxy).2.1
    ((overlaps_part_def P _ y).2 ⟨w, ingrediens_trans hwx hxd, hwy⟩)

/-- Under `IsStrictOrder U P`, `SatisfiesSSSP P` entails `HasCondProd P`. -/
theorem SatisfiesSSSP.hasCondProd (hspo : IsStrictOrder U P) (hsssp : SatisfiesSSSP P) :
    HasCondProd P := by
  have _ := hspo
  intro x y hov
  by_cases hxy : ingrediens P x y
  · exact ⟨x, fun u ↦ ⟨fun hux ↦ ⟨hux, ingrediens_trans hux hxy⟩, fun h ↦ h.1⟩⟩
  · have hnd := not_ingrediens_mereoDiff_of_overlaps hspo.toIsTrans hsssp hov hxy
    refine ⟨mereoDiff hsssp hnd, fun u ↦ ?_⟩
    rw [ingrediens_mereoDiff_iff hspo hsssp hnd u]
    refine and_congr_right fun hux ↦ ⟨fun hud ↦ ?_, fun huy ↦ ?_⟩
    · by_contra hnuy
      rcases (satisfiesSSP_def P).1 hsssp.satisfiesSSP u y hnuy with ⟨v, hvu, hvy⟩
      exact (not_overlaps_iff_exterior P u _).2 hud
        ((overlaps_part_def P u _).2
          ⟨v, hvu, (mereoDiff_spec hsssp hxy).2.2 v ⟨ingrediens_trans hvu hux, hvy⟩⟩)
    · exact exterior_symm (exterior_anti_right (mereoDiff_spec hsssp hxy).2.1 huy)

/-- The binary mereological sum `x ⊔ y` under `HasBinSum`. -/
noncomputable def binSum (hbs : HasBinSum P) (x y : U) : U :=
  (hbs x y).choose

/-- Defining specification of `binSum`: `binSum hbs x y` is a mereological sum of `{x, y}`. -/
theorem binSum_spec (hbs : HasBinSum P) (x y : U) :
    IsPartSum P (binSum hbs x y) ({x, y} : Set U) :=
  (hbs x y).choose_spec

/-- Under `HasUniqueSum`, any mereological sum of `{x, y}` equals `binSum hbs x y`. -/
theorem binSum_eq (hus : HasUniqueSum P) (hbs : HasBinSum P) {x y z : U}
    (hz : IsPartSum P z ({x, y} : Set U)) : z = binSum hbs x y :=
  (hasUniqueSum_def P).1 hus {x, y} z (binSum hbs x y) hz (binSum_spec hbs x y)

/-- A mereological unity chosen from `HasUnity P`. -/
noncomputable def unity (hu : HasUnity P) : U :=
  hu.choose

/-- Defining specification of `unity`: `unity hu` is a mereological unity. -/
theorem unity_spec (hu : HasUnity P) : IsUnity P (unity hu) :=
  hu.choose_spec

/-- Under strict antisymmetry, any mereological unity equals `unity hu`. -/
theorem unity_eq (hant : IsAntisymmStrict P) (hu : HasUnity P) {x : U} (hx : IsUnity P x) :
    x = unity hu :=
  eq_of_isUnity hant hx (unity_spec hu)

/-- Under strict antisymmetry, no element other than a unity `one` has `one` as an ingrediens. -/
theorem not_ingrediens_unity_of_ne (hant : IsAntisymmStrict P) {one x : U}
    (hone : IsUnity P one) (hx : x ≠ one) : ¬ ingrediens P one x := by
  have hone' := (isUnity_def P one).1 hone
  exact fun h1x ↦ hx (ingrediens_antisymm hant (hone' x) h1x)

/-- The mereological complement `one - x` of `x ≠ one` under `SatisfiesSSSP P` and `IsUnity`. -/
noncomputable def mereoCompl (hant : IsAntisymmStrict P) (hsssp : SatisfiesSSSP P) {one x : U}
    (hone : IsUnity P one) (hx : x ≠ one) : U :=
  mereoDiff hsssp (not_ingrediens_unity_of_ne hant hone hx)

/-- Defining specification of `mereoCompl`: `mereoCompl` is exterior to `x` and is the greatest
element exterior to `x`. -/
theorem mereoCompl_spec (hant : IsAntisymmStrict P) (hsssp : SatisfiesSSSP P) {one x : U}
    (hone : IsUnity P one) (hx : x ≠ one) :
    exterior P x (mereoCompl hant hsssp hone hx) ∧
      ∀ u, exterior P u x → ingrediens P u (mereoCompl hant hsssp hone hx) := by
  have hone' := (isUnity_def P one).1 hone
  have hspec := mereoDiff_spec hsssp (not_ingrediens_unity_of_ne hant hone hx)
  exact ⟨exterior_symm hspec.2.1, fun u hu ↦ hspec.2.2 u ⟨hone' u, hu⟩⟩

/-- In a strict partial order with `SatisfiesSSSP P` and a unity `one`, `mereoCompl` is a
mereological sum of `{u : U | exterior P u x}`. -/
theorem isPartSum_mereoCompl (hspo : IsStrictOrder U P) (hsssp : SatisfiesSSSP P) {one x : U}
    (hone : IsUnity P one) (hx : x ≠ one) :
    IsPartSum P (mereoCompl (@isAntisymmStrict_of_isStrictOrder U P hspo) hsssp hone hx)
      {u : U | exterior P u x} := by
  have hone' := (isUnity_def P one).1 hone
  have hset : {u : U | exterior P u x} = {u : U | ingrediens P u one ∧ exterior P u x} :=
    Set.ext fun u ↦ ⟨fun hu ↦ ⟨hone' u, hu⟩, fun hu ↦ hu.2⟩
  rw [hset]
  exact isPartSum_mereoDiff hspo hsssp
    (not_ingrediens_unity_of_ne (@isAntisymmStrict_of_isStrictOrder U P hspo) hone hx)

/-- In a Grzegorczykian mereology with unity `one`, joining `x ≠ one` with its complement yields
`one`. -/
theorem binSum_mereoCompl (hgm : IsGrzegorczykMereology P) {one x : U}
    (hone : IsUnity P one) (hx : x ≠ one) :
    binSum hgm.hasBinSum x
      (mereoCompl (@isAntisymmStrict_of_isStrictOrder U P hgm.isStrictOrder)
        hgm.satisfiesSSSP hone hx) = one := by
  have _ := hgm.isStrictOrder
  have hone' := (isUnity_def P one).1 hone
  let c := mereoCompl (@isAntisymmStrict_of_isStrictOrder U P hgm.isStrictOrder)
    hgm.satisfiesSSSP hone hx
  have hc_spec := mereoCompl_spec (@isAntisymmStrict_of_isStrictOrder U P hgm.isStrictOrder)
    hgm.satisfiesSSSP hone hx
  have hsup_one : IsSup P one ({x, c} : Set U) := by
    rw [isSup_def]
    refine ⟨fun s _ ↦ hone' s, fun v hv ↦ ?_⟩
    by_contra hnov
    rcases (satisfiesSSP_def P).1 hgm.satisfiesSSSP.satisfiesSSP one v hnov with ⟨w, _, hwv⟩
    have hwx : exterior P w x := exterior_anti_right hwv (hv x (Set.mem_insert x {c}))
    exact (not_overlaps_iff_exterior P w v).2 hwv
      ((overlaps_part_def P w v).2 ⟨w, ingrediens_refl P w,
        ingrediens_trans (hc_spec.2 w hwx) (hv c (Set.mem_insert_of_mem x rfl))⟩)
  have hsum_one : IsPartSum P one ({x, c} : Set U) :=
    ((sumEqNonemptySup_def P).1 (hgm.satisfiesSSSP.sumEqNonemptySup hgm.isStrictOrder)
      {x, c} one).2 ⟨Set.insert_nonempty x {c}, hsup_one⟩
  exact (binSum_eq (hgm.satisfiesSSSP.satisfiesSSP.hasUniqueSum isAntisymmStrict_of_isStrictOrder
    hgm.isStrictOrder.toIsTrans) hgm.hasBinSum hsum_one).symm

/-! ### One-Element Top Extension on `WithTop U` -/

/-- Strict parthood on `WithTop U` adjoining a new top element `⊤` strictly above all elements of
`U` while preserving `P` on `U`. -/
def withTopPart (P : U → U → Prop) (x y : WithTop U) : Prop :=
  match x, y with
  | (a : U), (b : U) => P a b
  | (_ : U), ⊤ => True
  | ⊤, _ => False

@[simp, grind =]
theorem withTopPart_coe_coe (P : U → U → Prop) (a b : U) :
    withTopPart P (a : WithTop U) (b : WithTop U) ↔ P a b :=
  Iff.rfl

@[simp, grind .]
theorem withTopPart_coe_top (P : U → U → Prop) (a : U) :
    withTopPart P (a : WithTop U) ⊤ :=
  trivial

@[simp, grind .]
theorem not_withTopPart_top (P : U → U → Prop) (y : WithTop U) :
    ¬ withTopPart P ⊤ y := by
  cases y <;> exact id

@[simp, grind =]
theorem ingrediens_withTopPart_coe_coe (P : U → U → Prop) (a b : U) :
    ingrediens (withTopPart P) (a : WithTop U) (b : WithTop U) ↔ ingrediens P a b := by
  rw [ingrediens_def, ingrediens_def, withTopPart_coe_coe, WithTop.coe_eq_coe]

@[simp, grind .]
theorem ingrediens_withTopPart_top (P : U → U → Prop) (x : WithTop U) :
    ingrediens (withTopPart P) x ⊤ := by
  cases x with
  | top => exact ingrediens_refl _ ⊤
  | coe a => exact ingrediens_of_part (withTopPart_coe_top P a)

@[simp, grind .]
theorem not_ingrediens_withTopPart_top_coe (P : U → U → Prop) (a : U) :
    ¬ ingrediens (withTopPart P) ⊤ (a : WithTop U) := by
  rw [ingrediens_def, not_or]
  exact ⟨WithTop.top_ne_coe, not_withTopPart_top P a⟩

@[simp, grind =]
theorem overlaps_withTopPart_coe_coe (P : U → U → Prop) (a b : U) :
    overlaps (withTopPart P) (a : WithTop U) (b : WithTop U) ↔ overlaps P a b := by
  rw [overlaps_part_def, overlaps_part_def]
  constructor
  · rintro ⟨w, hwa, hwb⟩
    cases w with
    | top => exact (not_ingrediens_withTopPart_top_coe P a hwa).elim
    | coe c =>
      rw [ingrediens_withTopPart_coe_coe] at hwa hwb
      exact ⟨c, hwa, hwb⟩
  · rintro ⟨c, hca, hcb⟩
    exact ⟨(c : WithTop U), (ingrediens_withTopPart_coe_coe P c a).2 hca,
      (ingrediens_withTopPart_coe_coe P c b).2 hcb⟩

@[simp, grind =]
theorem exterior_withTopPart_coe_coe (P : U → U → Prop) (a b : U) :
    exterior (withTopPart P) (a : WithTop U) (b : WithTop U) ↔ exterior P a b := by
  rw [← not_overlaps_iff_exterior, ← not_overlaps_iff_exterior, overlaps_withTopPart_coe_coe]

/-- Adjoining `⊤` via `withTopPart P` preserves strict partial orders (`IsStrictOrder`). -/
theorem isStrictOrder_withTopPart (hspo : IsStrictOrder U P) :
    IsStrictOrder (WithTop U) (withTopPart P) := by
  have _ := hspo
  refine @IsStrictOrder.mk (WithTop U) (withTopPart P) ⟨fun x hx ↦ ?_⟩ ⟨fun x y z hxy hyz ↦ ?_⟩
  · cases x with
    | top => exact not_withTopPart_top P ⊤ hx
    | coe a => exact irrefl_of P a ((withTopPart_coe_coe P a a).1 hx)
  · cases x with
    | top => exact not_withTopPart_top P y hxy
    | coe a => cases z with
      | top => exact withTopPart_coe_top P a
      | coe c => cases y with
        | top => exact (not_withTopPart_top P c hyz).elim
        | coe b =>
          exact (withTopPart_coe_coe P a c).2
            (trans_of P ((withTopPart_coe_coe P a b).1 hxy) ((withTopPart_coe_coe P b c).1 hyz))

/-- `⊤` is a mereological unity for `withTopPart P`. -/
theorem isUnity_top_withTopPart (P : U → U → Prop) : IsUnity (withTopPart P) ⊤ := by
  rw [isUnity_def]
  exact ingrediens_withTopPart_top P

/-! ### Classical Mereology Bridges -/

/-- Every nonempty classical mereological structure possesses a mereological unity. -/
theorem IsClassicalMereology.hasUnity [Nonempty U] (h : IsClassicalMereology P) : HasUnity P :=
  let ⟨x, hx⟩ := h.hasArbitraryNonemptySum Set.univ Set.univ_nonempty
  ⟨x, isPartSum_univ_iff_isUnity.1 hx⟩

/-- Every classical mereological structure satisfies `HasBinSum`. -/
theorem IsClassicalMereology.hasBinSum (h : IsClassicalMereology P) : HasBinSum P :=
  fun x y ↦ h.hasArbitraryNonemptySum {x, y} (Set.insert_nonempty x {y})

/-- Every classical mereological structure satisfies Strong Supplementation (`SatisfiesSSP`). -/
theorem IsClassicalMereology.satisfiesSSP (h : IsClassicalMereology P) : SatisfiesSSP P := by
  have _ := h.isStrictOrder
  rw [satisfiesSSP_def]
  intro x y hnxy
  by_contra hno
  push Not at hno
  rcases h.hasBinSum x y with ⟨s, hs⟩
  rw [isPartSum_def] at hs
  have hsum_y : IsPartSum P s {y} := by
    rw [isPartSum_def]
    refine ⟨fun t ht ↦ ?_, fun u hus ↦ ⟨y, rfl, ?_⟩⟩
    · rcases ht with rfl
      exact hs.1 t (Set.mem_insert_of_mem x rfl)
    · rcases hs.2 u hus with ⟨t, ht, htu⟩
      rcases ht with rfl | hty
      · rw [overlaps_part_def] at htu
        rcases htu with ⟨w, hwx, hwu⟩
        rw [overlaps_part_def]
        rcases (overlaps_part_def P w y).1 ((not_exterior_iff_overlaps P w y).1 (hno w hwx)) with
          ⟨v, hvw, hvy⟩
        exact ⟨v, hvy, ingrediens_trans hvw hwu⟩
      · rw [Set.mem_singleton_iff] at hty
        subst hty
        exact htu
  exact hnxy (((hasUniqueSingletonSum_def P).1
    h.hasUniqueSum.hasUniqueSingletonSum s y hsum_y) ▸ hs.1 x (Set.mem_insert x {y}))

/-- Every classical mereological structure satisfies `SatisfiesSSSP` (`SSP+`). -/
theorem IsClassicalMereology.satisfiesSSSP (h : IsClassicalMereology P) : SatisfiesSSSP P := by
  have _ := h.isStrictOrder
  intro x y hnxy
  let D : Set U := {u : U | ingrediens P u x ∧ exterior P u y}
  rcases h.hasArbitraryNonemptySum D ((satisfiesSSP_def P).1 h.satisfiesSSP x y hnxy) with ⟨z, hz⟩
  have hz_sup : IsSup P z D := (sumSubSup_def P).1
    ((satisfiesSSP_iff_sumSubSup h.isStrictOrder.toIsTrans).1 h.satisfiesSSP) D z hz
  rw [isPartSum_def] at hz
  rw [isSup_def] at hz_sup
  refine ⟨z, hz_sup.2 x fun _ hu ↦ hu.1, ?_, fun u hu ↦ hz.1 u hu⟩
  rw [← not_overlaps_iff_exterior, overlaps_part_def]
  rintro ⟨w, hwz, hwy⟩
  rcases hz.2 w hwz with ⟨d, hdD, hov_dw⟩
  rw [overlaps_part_def] at hov_dw
  rcases hov_dw with ⟨v, hvd, hvw⟩
  exact (not_overlaps_iff_exterior P d y).2 hdD.2
    ((overlaps_part_def P d y).2 ⟨v, hvd, ingrediens_trans hvw hwy⟩)

/-- Every classical mereological structure is a Grzegorczykian mereology. -/
theorem IsClassicalMereology.isGrzegorczykMereology (h : IsClassicalMereology P) :
    IsGrzegorczykMereology P :=
  ⟨h.isStrictOrder, h.satisfiesSSSP, h.hasBinSum⟩

/-- Every nonempty classical mereological structure is a Grzegorczykian mereology with unity. -/
theorem IsClassicalMereology.isGrzegorczykMereologyWithUnity [Nonempty U]
    (h : IsClassicalMereology P) : IsGrzegorczykMereologyWithUnity P :=
  ⟨h.isGrzegorczykMereology, h.hasUnity⟩

/-- Every classical mereological structure satisfies `SumEqNonemptySup` (`‡`). -/
theorem IsClassicalMereology.sumEqNonemptySup (h : IsClassicalMereology P) :
    SumEqNonemptySup P :=
  h.satisfiesSSSP.sumEqNonemptySup h.isStrictOrder

end OperationsAndBridges

end PaperLib.Mereology
