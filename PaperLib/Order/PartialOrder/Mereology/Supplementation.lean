module

public import PaperLib.Order.PartialOrder.Mereology.Basic

/-!
# Relational Mereology: Supplementation Principles and Extensionality

This module defines the existentially neutral mereological supplementation and extensionality
principles over an arbitrary carrier `U` equipped with a primitive strict parthood relation
`P : U → U → Prop`, building on `PaperLib.Order.PartialOrder.Mereology.Basic`, and provides the
core bridges required downstream for existentially involved and lattice-theoretic mereologies.

## Main declarations

- Neutral supplementation and extensionality principles:
  `PaperLib.Mereology.SatisfiesWSP`, `PaperLib.Mereology.SumSupAgree`,
  `PaperLib.Mereology.SatisfiesSSP`, `PaperLib.Mereology.SatisfiesSSPOv`,
  `PaperLib.Mereology.SatisfiesSSPExt`, `PaperLib.Mereology.SumSubSup`,
  `PaperLib.Mereology.LesniewskiSumExt`, `PaperLib.Mereology.LesniewskiSumOv`,
  `PaperLib.Mereology.SatisfiesPPP`, `PaperLib.Mereology.HasOverlapExtensionality`,
  `PaperLib.Mereology.HasExteriorExtensionality`.
- Core supplementation bridges:
  `PaperLib.Mereology.SatisfiesWSP.irrefl`, `PaperLib.Mereology.SatisfiesWSP.hasExterior`,
  `PaperLib.Mereology.SatisfiesWSP.noZero`, `PaperLib.Mereology.SatisfiesSSP.satisfiesWSP`,
  `PaperLib.Mereology.SatisfiesSSP.hasUniqueSum`, `PaperLib.Mereology.satisfiesSSP_iff_sumSubSup`,
  `PaperLib.Mereology.IsPartSum.lesniewskiSumOv`,
  `PaperLib.Mereology.SatisfiesSSP.isPartSum_iff_lesniewskiSumOv`.

## References

* Andrzej Pietruszczak, *Different Theories of Parts*, arXiv:2412.06663 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.Mereology

/-! ### Existentially Neutral Principles -/

section Definitions

variable {U : Type*}

/-- Weak Supplementation Principle (`WSP`): whenever `y` is a proper part of `x`, there exists a
proper part `z` of `x` exterior to `y`. -/
def SatisfiesWSP (P : U → U → Prop) : Prop :=
  ∀ x y, P y x → ∃ z, P z x ∧ exterior P z y

theorem satisfiesWSP_def (P : U → U → Prop) :
    SatisfiesWSP P ↔ ∀ x y, P y x → ∃ z, P z x ∧ exterior P z y :=
  Iff.rfl

/-- Agreement of mereological sums and suprema (`SumSupAgree`): whenever `x` is a sum of `S` and
`y` is a supremum of `S`, we have `x = y`. -/
def SumSupAgree (P : U → U → Prop) : Prop :=
  ∀ S x y, IsPartSum P x S → IsSup P y S → x = y

theorem sumSupAgree_def (P : U → U → Prop) :
    SumSupAgree P ↔ ∀ S x y, IsPartSum P x S → IsSup P y S → x = y :=
  Iff.rfl

/-- Strong Supplementation Principle (`SSP`): whenever `x` is not an ingrediens of `y`, some
ingrediens `z` of `x` is exterior to `y`. -/
def SatisfiesSSP (P : U → U → Prop) : Prop :=
  ∀ x y, ¬ ingrediens P x y → ∃ z, ingrediens P z x ∧ exterior P z y

theorem satisfiesSSP_def (P : U → U → Prop) :
    SatisfiesSSP P ↔ ∀ x y, ¬ ingrediens P x y → ∃ z, ingrediens P z x ∧ exterior P z y :=
  Iff.rfl

/-- Overlapping formulation of Strong Supplementation (`SatisfiesSSPOv`): if every object
overlapping `x` also overlaps `y`, then `x` is an ingrediens of `y`. -/
def SatisfiesSSPOv (P : U → U → Prop) : Prop :=
  ∀ x y, (∀ u, overlaps P u x → overlaps P u y) → ingrediens P x y

theorem satisfiesSSPOv_def (P : U → U → Prop) :
    SatisfiesSSPOv P ↔ ∀ x y, (∀ u, overlaps P u x → overlaps P u y) → ingrediens P x y :=
  Iff.rfl

/-- Exteriority formulation of Strong Supplementation (`SatisfiesSSPExt`): if every object exterior
to `y` is exterior to `x`, then `x` is an ingrediens of `y`. -/
def SatisfiesSSPExt (P : U → U → Prop) : Prop :=
  ∀ x y, (∀ u, exterior P u y → exterior P u x) → ingrediens P x y

theorem satisfiesSSPExt_def (P : U → U → Prop) :
    SatisfiesSSPExt P ↔ ∀ x y, (∀ u, exterior P u y → exterior P u x) → ingrediens P x y :=
  Iff.rfl

/-- Inclusion of mereological sums into mereological suprema (`SumSubSup`): every sum of `S` is a
supremum of `S`. -/
def SumSubSup (P : U → U → Prop) : Prop :=
  ∀ S x, IsPartSum P x S → IsSup P x S

theorem sumSubSup_def (P : U → U → Prop) :
    SumSubSup P ↔ ∀ S x, IsPartSum P x S → IsSup P x S :=
  Iff.rfl

/-- Leśniewski's exteriority characterization of a mereological sum of `S`: an object `u` is
exterior to `x` if and only if every member of `S` is exterior to `u`. -/
def LesniewskiSumExt (P : U → U → Prop) (x : U) (S : Set U) : Prop :=
  ∀ u, exterior P u x ↔ ∀ s ∈ S, exterior P s u

theorem lesniewskiSumExt_def (P : U → U → Prop) (x : U) (S : Set U) :
    LesniewskiSumExt P x S ↔ ∀ u, exterior P u x ↔ ∀ s ∈ S, exterior P s u :=
  Iff.rfl

/-- Leśniewski's overlapping characterization of a mereological sum of `S`: an object `u` overlaps
`x` if and only if some member of `S` overlaps `u`. -/
def LesniewskiSumOv (P : U → U → Prop) (x : U) (S : Set U) : Prop :=
  ∀ u, overlaps P u x ↔ ∃ s ∈ S, overlaps P s u

theorem lesniewskiSumOv_def (P : U → U → Prop) (x : U) (S : Set U) :
    LesniewskiSumOv P x S ↔ ∀ u, overlaps P u x ↔ ∃ s ∈ S, overlaps P s u :=
  Iff.rfl

/-- Proper Parts Principle (`PPP`): if `x` is non-atomic and every proper part of `x` is a proper
part of `y`, then `x` is an ingrediens of `y`. -/
def SatisfiesPPP (P : U → U → Prop) : Prop :=
  ∀ x y, (∃ z, P z x) → (∀ u, P u x → P u y) → ingrediens P x y

theorem satisfiesPPP_def (P : U → U → Prop) :
    SatisfiesPPP P ↔ ∀ x y, (∃ z, P z x) → (∀ u, P u x → P u y) → ingrediens P x y :=
  Iff.rfl

/-- Extensionality with respect to overlapping: two objects overlapping the exact same elements
are equal. -/
def HasOverlapExtensionality (P : U → U → Prop) : Prop :=
  ∀ x y, (∀ u, overlaps P u x ↔ overlaps P u y) → x = y

theorem hasOverlapExtensionality_def (P : U → U → Prop) :
    HasOverlapExtensionality P ↔ ∀ x y, (∀ u, overlaps P u x ↔ overlaps P u y) → x = y :=
  Iff.rfl

/-- Extensionality with respect to exteriority: two objects exterior to the exact same elements are
equal. -/
def HasExteriorExtensionality (P : U → U → Prop) : Prop :=
  ∀ x y, (∀ u, exterior P u x ↔ exterior P u y) → x = y

theorem hasExteriorExtensionality_def (P : U → U → Prop) :
    HasExteriorExtensionality P ↔ ∀ x y, (∀ u, exterior P u x ↔ exterior P u y) → x = y :=
  Iff.rfl

end Definitions

/-! ### Core Supplementation Bridges -/

section Bridges

variable {U : Type*} {P : U → U → Prop}

/-- Weak Supplementation entails irreflexivity of `P` with no further hypotheses. -/
theorem SatisfiesWSP.irrefl (hwsp : SatisfiesWSP P) : Std.Irrefl P :=
  ⟨fun x hxx ↦
    let ⟨_, hzx, hzext⟩ := hwsp x x hxx
    (not_overlaps_iff_exterior P _ x).2 hzext (overlaps_of_part hzx)⟩

/-- Weak Supplementation entails `HasExterior P` with no extra assumptions on `P`. -/
theorem SatisfiesWSP.hasExterior (hwsp : SatisfiesWSP P) : HasExterior P := by
  rw [hasExterior_def]
  intro hnt
  rcases hnt.exists_pair_ne with ⟨a, b, hab⟩
  by_cases hext : exterior P a b
  · exact ⟨a, b, hext⟩
  · rw [not_exterior_iff_overlaps, overlaps_part_def] at hext
    rcases hext with ⟨c, hca, hcb⟩
    rcases (ingrediens_def P c a).1 hca with rfl | hca_part
    · rcases (ingrediens_def P c b).1 hcb with rfl | hcb_part
      · exact (hab rfl).elim
      · rcases hwsp b c hcb_part with ⟨z, _, hzc⟩
        exact ⟨z, c, hzc⟩
    · rcases hwsp a c hca_part with ⟨z, _, hzc⟩
      exact ⟨z, c, hzc⟩

/-- Weak Supplementation entails absence of a mereological zero in every non-degenerate universe.
-/
theorem SatisfiesWSP.noZero (hwsp : SatisfiesWSP P) : NoZero P :=
  hwsp.hasExterior.noZero

/-- Under asymmetry of `P`, Strong Supplementation implies Weak Supplementation. -/
theorem SatisfiesSSP.satisfiesWSP (hasym : Std.Asymm P) (hssp : SatisfiesSSP P) :
    SatisfiesWSP P := by
  have _ := hasym
  intro x y hyx
  have hnxy : ¬ ingrediens P x y := (part_iff_ingrediens_and_not_ingrediens.1 hyx).2
  rcases hssp x y hnxy with ⟨z, hzx, hzext⟩
  rcases (ingrediens_def P z x).1 hzx with rfl | hzx_part
  · exact ((not_overlaps_iff_exterior P z y).2 hzext (overlaps_symm (overlaps_of_part hyx))).elim
  · exact ⟨z, hzx_part, hzext⟩

private lemma ingrediens_of_forall_overlaps_subset (htr : IsTrans U P) (hssp : SatisfiesSSP P)
    {x y : U} {S Z : Set U} (hcov : ∀ u, ingrediens P u x → ∃ s ∈ S, overlaps P s u)
    (hSZ : S ⊆ Z) (hy : ∀ z ∈ Z, ingrediens P z y) : ingrediens P x y := by
  have _ := htr
  by_contra hnxy
  rcases hssp x y hnxy with ⟨w, hwx, hwext⟩
  rcases hcov w hwx with ⟨s, hsS, hsw⟩
  exact (not_overlaps_iff_exterior P w y).2 hwext
    (overlaps_mono_right (overlaps_symm hsw) (hy s (hSZ hsS)))

/-- Under strict antisymmetry and transitivity, Strong Supplementation implies uniqueness of
mereological sums. -/
theorem SatisfiesSSP.hasUniqueSum (hant : IsAntisymmStrict P) (htr : IsTrans U P)
    (hssp : SatisfiesSSP P) : HasUniqueSum P := by
  rw [hasUniqueSum_def]
  intro S x y hx hy
  rw [isPartSum_def] at hx hy
  have hxy : ingrediens P x y :=
    ingrediens_of_forall_overlaps_subset htr hssp hx.2 Set.Subset.rfl hy.1
  have hyx : ingrediens P y x :=
    ingrediens_of_forall_overlaps_subset htr hssp hy.2 Set.Subset.rfl hx.1
  exact ingrediens_antisymm hant hxy hyx

/-- Under transitivity of `P`, Strong Supplementation is equivalent to `SumSubSup P`. -/
theorem satisfiesSSP_iff_sumSubSup (htr : IsTrans U P) :
    SatisfiesSSP P ↔ SumSubSup P := by
  have _ := htr
  constructor
  · intro hssp S x hx
    rw [isPartSum_def] at hx
    rw [isSup_def]
    exact ⟨hx.1, fun u hu ↦
      ingrediens_of_forall_overlaps_subset htr hssp hx.2 Set.Subset.rfl hu⟩
  · intro hsub x y hnxy
    by_contra hno
    push Not at hno
    let S : Set U := {z : U | ingrediens P z x ∧ ingrediens P z y}
    have hsum : IsPartSum P x S := by
      rw [isPartSum_def]
      refine ⟨fun s hs ↦ hs.1, fun u hux ↦ ?_⟩
      have huy : overlaps P u y := (not_exterior_iff_overlaps P u y).1 (hno u hux)
      rw [overlaps_part_def] at huy
      rcases huy with ⟨w, hwu, hwy⟩
      exact ⟨w, ⟨ingrediens_trans hwu hux, hwy⟩, overlaps_of_ingrediens hwu⟩
    have hsup : IsSup P x S := hsub S x hsum
    rw [isSup_def] at hsup
    exact hnxy (hsup.2 y fun _ hs ↦ hs.2)

/-- Under transitivity of `P`, every mereological sum satisfies Leśniewski's overlapping
condition. -/
theorem IsPartSum.lesniewskiSumOv (htr : IsTrans U P) {x : U} {S : Set U} (hx : IsPartSum P x S) :
    LesniewskiSumOv P x S := by
  have _ := htr
  rw [isPartSum_def] at hx
  intro u
  constructor
  · intro hux
    rw [overlaps_part_def] at hux
    rcases hux with ⟨w, hwu, hwx⟩
    rcases hx.2 w hwx with ⟨s, hsS, hsw⟩
    exact ⟨s, hsS, overlaps_mono_right hsw hwu⟩
  · rintro ⟨s, hsS, hsu⟩
    exact overlaps_mono_right (overlaps_symm hsu) (hx.1 s hsS)

/-- Every object satisfies Leśniewski's overlapping sum condition on its singleton `{x}`. -/
@[simp]
theorem lesniewskiSumOv_singleton (P : U → U → Prop) (x : U) : LesniewskiSumOv P x {x} :=
  fun _ ↦ ⟨fun h ↦ ⟨x, rfl, overlaps_symm h⟩, fun ⟨_, hs, h⟩ ↦ hs ▸ overlaps_symm h⟩

/-- Every object satisfies Leśniewski's exteriority sum condition on its singleton `{x}`. -/
@[simp]
theorem lesniewskiSumExt_singleton (P : U → U → Prop) (x : U) : LesniewskiSumExt P x {x} :=
  fun _ ↦ ⟨fun h _ hs ↦ hs ▸ exterior_symm h, fun h ↦ exterior_symm (h x rfl)⟩

/-- Under transitivity and Strong Supplementation, `IsPartSum P x S` coincides with
`LesniewskiSumOv P x S`. -/
theorem SatisfiesSSP.isPartSum_iff_lesniewskiSumOv (htr : IsTrans U P) (hssp : SatisfiesSSP P) :
    ∀ S x, IsPartSum P x S ↔ LesniewskiSumOv P x S := by
  have _ := htr
  intro S x
  refine ⟨fun hx ↦ hx.lesniewskiSumOv htr, fun hlov ↦ ?_⟩
  rw [isPartSum_def]
  refine ⟨fun s hs ↦ ?_, fun u hux ↦ (hlov u).1 (overlaps_of_ingrediens hux)⟩
  by_contra hnsx
  rcases hssp s x hnsx with ⟨z, hzs, hzx⟩
  exact (not_overlaps_iff_exterior P z x).2 hzx
    ((hlov z).2 ⟨s, hs, overlaps_symm (overlaps_of_ingrediens hzs)⟩)

end Bridges

end PaperLib.Mereology
