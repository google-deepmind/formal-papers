module

public import PaperLib.Analysis.AbstractConvexity.ClosureSpace
public import PaperLib.Analysis.AbstractConvexity.Defs

/-!
# Minkowski Duality, Linear Support Counterexamples, and Compact-Domain Convexity Extensions

This module connects abstract convexity in `PaperLib.Analysis.AbstractConvexity.Defs` with
the axiomatic closure spaces and convexity structures of
`PaperLib.Analysis.AbstractConvexity.ClosureSpace`:

1. **Minkowski duality between `EReal` support sets and closure spaces**:
   - `Convex.erealSupportClosureSpaceOn` and `Convex.supportClosureSpace`: closure-space
     structures formed by `EReal` support sets on `L : Set (X → EReal)` (when `⊥ ∉ L`) and on
     real-valued `L : Set (X → ℝ)` (when `[Nonempty X]`), both satisfying
     `Convex.ClosureSpace.IsT0`.
   - Converse duality for any `C : Convex.ClosureSpace Y`: order isomorphism
     `Convex.setsOrderIsoSupportClosureSpace` onto the closed sets of
     `Convex.supportClosureSpace (Convex.closureDualFamily C)`, the $T_0$ closure-space
     equivalence `Convex.closureDualEquiv`, and the effective-domain and `0`-sublevel
     characterizations via `Convex.erealIndicator` for arbitrary (possibly non-$T_0$) spaces.
2. **Linear-support counterexample**:
   - `Convex.linearForms1D`: the chain `{abstractSupp linearForms1D (fun x ↦ α * |x|) | α ∈ (0, 1)}`
     has union `{l | ∃ β ∈ (-1, 1), l = fun x ↦ β * x}`, which is not a support set of any
     `ℝ`- or `EReal`-valued function, refuting `Convex.ConvexStructure` closure on
     `supportClosureSpace`.
3. **Convexity extensions, compact-domain theorem, and non-compact counterexamples**:
   - `Convex.convexityExtension` and `Convex.convexityExtensionOn`: sets sandwiched between strict
     and non-strict `EReal` support sets (equivalent for `L`-convex vs. arbitrary `f : X → EReal`).
   - `Convex.convexityExtensionConvexStructure`: under `[TopologicalSpace X] [CompactSpace X]
     [Nonempty X]` and continuity of `L`, `convexityExtensionOn L` is a `Convex.ConvexStructure L`.
   - `Convex.noncompactTentFn`, `Convex.noncompactLipFamily`, and `Convex.hingedExp`: bounded
     `2`-Lipschitz and classical-affine counterexamples showing compactness cannot be dropped.

## Main declarations

- `Convex.erealSupportClosureSpaceOn`, `Convex.isT0_erealSupportClosureSpaceOn`,
  `Convex.supportClosureSpace`, `Convex.isT0_supportClosureSpace`,
  `Convex.supportClosureSpace_hull_eq`.
- `Convex.closureDualEval`, `Convex.closureDualFamily`, `Convex.closureDualMap`,
  `Convex.setsOrderIsoSupportClosureSpace`, `Convex.closureDualEquiv`, `Convex.erealIndicator`,
  `Convex.mem_sets_iff_exists_isERealAbstractConvex_indicator`,
  `Convex.mem_sets_iff_exists_isERealAbstractConvex_indicator_le_zero`.
- `Convex.linearForms1D`, `Convex.abstractSupp_linearForms1D_mul_abs`,
  `Convex.sUnion_abstractSupp_linearForms1D_Ioo_eq`,
  `Convex.not_exists_erealRealSupp_linearForms1D_sUnion`,
  `Convex.not_exists_convexStructure_supportClosureSpace_linearForms1D`.
- `Convex.convexityExtension`, `Convex.convexityExtensionOn`,
  `Convex.mem_convexityExtension_iff_exists_arbitrary`,
  `Convex.convexityExtensionConvexStructure`.
- `Convex.noncompactTentFn`, `Convex.noncompactLipFamily`,
  `Convex.abs_noncompactLipFamily_le_one`,
  `Convex.notMem_convexityExtension_range_noncompactTentFn`,
  `Convex.not_exists_convexStructure_convexityExtensionOn_noncompactLipFamily`,
  `Convex.classicalAffine`, `Convex.hingedExp`,
  `Convex.notMem_convexityExtension_iUnion_hingedExp`.

## References

* Reinier Díaz Millán, Nadezda Sukhorukova, Julien Ugon, *Application and issues in abstract
  convexity*, arXiv:2202.09959 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace Convex

/-! ### 1. Minkowski Duality Between `EReal` Support Sets and Closure Spaces -/

section MinkowskiDuality

section SupportClosure

variable {X : Type*}

/-- The closure space on a family `L : Set (X → EReal)` (not containing constant `⊥`) whose
closed sets are the `L`-support sets `{l : L | l.1 ≤ f}` of extended-real `L`-convex
functions. -/
def erealSupportClosureSpaceOn (L : Set (X → EReal)) (hbot : (⊥ : X → EReal) ∉ L) :
    ClosureSpace L where
  sets := {S : Set L | ∃ f : X → EReal, IsERealAbstractConvex L f ∧ {l : L | l.val ≤ f} = S}
  empty_mem := ⟨⊥, isERealAbstractConvex_bot L, by
    ext l; simp only [mem_ofPred_eq, le_bot_iff, mem_empty_iff_false, iff_false]
    exact fun hl ↦ hbot (hl ▸ l.property)⟩
  univ_mem := ⟨erealEnvelope L, isERealAbstractConvex_erealEnvelope Subset.rfl,
    by ext l; simp [le_erealEnvelope l.property]⟩
  sInter_mem := by
    intro D hD; rcases D.eq_empty_or_nonempty with rfl | _
    · simpa using ⟨erealEnvelope L, isERealAbstractConvex_erealEnvelope Subset.rfl,
        by ext l; simp [le_erealEnvelope l.property]⟩
    · classical
      choose F hF using fun S : D ↦
        let ⟨f, _, hf⟩ := hD S.property; (⟨f, hf⟩ : ∃ f, {l : L | l.val ≤ f} = S.val)
      let f : X → EReal := ⨅ S : D, F S
      refine ⟨erealEnvelope (abstractSupp L f),
        isERealAbstractConvex_erealEnvelope (abstractSupp_subset L f), ?_⟩
      ext l
      have hmem : l.val ≤ erealEnvelope (abstractSupp L f) ↔ l.val ≤ f := by
        have h := congrArg (fun T : Set (X → EReal) ↦ l.val ∈ T)
          (abstractSupp_erealEnvelope_abstractSupp L f)
        simp only [mem_abstractSupp_iff, l.property, true_and] at h; exact h.to_iff
      simp only [mem_ofPred_eq, hmem, f, le_iInf_iff, mem_sInter]
      refine ⟨fun h S hS ↦ ?_, fun h S ↦ by
        have hl := h S.val S.property; rw [← hF S] at hl; exact hl⟩
      have hFS := hF ⟨S, hS⟩; dsimp only at hFS; rw [← hFS]; exact h ⟨S, hS⟩

/-- Characterization of closed sets in `Convex.erealSupportClosureSpaceOn`. -/
theorem mem_erealSupportClosureSpaceOn_iff {L : Set (X → EReal)} (hbot : (⊥ : X → EReal) ∉ L)
    {S : Set L} : S ∈ (erealSupportClosureSpaceOn L hbot).sets ↔
      ∃ f : X → EReal, IsERealAbstractConvex L f ∧ {l : L | l.val ≤ f} = S := Iff.rfl

/-- Arbitrary-function characterization of closed sets in `Convex.erealSupportClosureSpaceOn`. -/
theorem mem_erealSupportClosureSpaceOn_iff_exists {L : Set (X → EReal)}
    (hbot : (⊥ : X → EReal) ∉ L) {S : Set L} :
    S ∈ (erealSupportClosureSpaceOn L hbot).sets ↔ ∃ f : X → EReal, {l : L | l.val ≤ f} = S := by
  refine ⟨fun ⟨f, _, hf⟩ ↦ ⟨f, hf⟩, fun ⟨f, hf⟩ ↦ ⟨erealEnvelope (abstractSupp L f),
    isERealAbstractConvex_erealEnvelope (abstractSupp_subset L f), ?_⟩⟩
  rw [← hf]; ext l
  have h := congrArg (fun T : Set (X → EReal) ↦ l.val ∈ T)
    (abstractSupp_erealEnvelope_abstractSupp L f)
  simp only [mem_abstractSupp_iff, l.property, true_and] at h; exact h.to_iff

/-- Closed sets of `Convex.erealSupportClosureSpaceOn` correspond to `IsERealAbstractConvexSet`. -/
theorem mem_erealSupportClosureSpaceOn_iff_isERealAbstractConvexSet {L : Set (X → EReal)}
    (hbot : (⊥ : X → EReal) ∉ L) {S : Set L} :
    S ∈ (erealSupportClosureSpaceOn L hbot).sets ↔
      IsERealAbstractConvexSet L (Subtype.val '' S) := by
  rw [mem_erealSupportClosureSpaceOn_iff, isERealAbstractConvexSet_def]
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ ⟨?_, fun h ↦ ?_⟩
  · rintro rfl; ext v; simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right,
      exists_eq_right, mem_abstractSupp_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  · ext l; have hl := congrArg (fun T : Set (X → EReal) ↦ l.val ∈ T) h
    simp only [mem_image, Subtype.coe_inj, exists_eq_right, mem_abstractSupp_iff, l.property,
      true_and] at hl; exact hl.to_iff

/-- `Convex.erealSupportClosureSpaceOn` satisfies the $T_0$ separation axiom. -/
theorem isT0_erealSupportClosureSpaceOn (L : Set (X → EReal)) (hbot : (⊥ : X → EReal) ∉ L) :
    (erealSupportClosureSpaceOn L hbot).IsT0 := by
  intro l₁ l₂ h
  have h1 : ({u : L | u.val ≤ l₁.val} : Set L) ∈ (erealSupportClosureSpaceOn L hbot).sets :=
    ⟨l₁.val, isERealAbstractConvex_of_mem l₁.property, rfl⟩
  have h2 : ({u : L | u.val ≤ l₂.val} : Set L) ∈ (erealSupportClosureSpaceOn L hbot).sets :=
    ⟨l₂.val, isERealAbstractConvex_of_mem l₂.property, rfl⟩
  exact Subtype.ext (le_antisymm ((h _ h2).mpr (show l₂.val ≤ l₂.val from le_rfl))
    ((h _ h1).mp (show l₁.val ≤ l₁.val from le_rfl)))

/-- The closure space on a real-valued family `L : Set (X → ℝ)` over a nonempty domain `X`,
whose closed sets are `{l : L | ∀ x, (l.1 x : EReal) ≤ f x}` for `realCoeSet L`-convex `f`. -/
def supportClosureSpace [Nonempty X] (L : Set (X → ℝ)) : ClosureSpace L where
  sets := {S : Set L | ∃ f : X → EReal, IsERealAbstractConvex (realCoeSet L) f ∧
    {l : L | ∀ x : X, (l.val x : EReal) ≤ f x} = S}
  empty_mem := ⟨⊥, isERealAbstractConvex_bot _, by
    ext l; simp only [mem_ofPred_eq, Pi.bot_apply, le_bot_iff, EReal.coe_ne_bot,
      mem_empty_iff_false, iff_false, not_forall, not_false_eq_true]
    exact ⟨Classical.arbitrary X, trivial⟩⟩
  univ_mem := ⟨erealEnvelope (realCoeSet L), isERealAbstractConvex_erealEnvelope Subset.rfl, by
    ext l; simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact fun x ↦ le_erealEnvelope_apply (U := realCoeSet L) ⟨l.val, l.property, rfl⟩ x⟩
  sInter_mem := by
    intro D hD; rcases D.eq_empty_or_nonempty with rfl | _
    · refine ⟨erealEnvelope (realCoeSet L), isERealAbstractConvex_erealEnvelope Subset.rfl, ?_⟩
      ext l; simp only [mem_ofPred_eq, sInter_empty, mem_univ, iff_true]
      exact fun x ↦ le_erealEnvelope_apply (U := realCoeSet L) ⟨l.val, l.property, rfl⟩ x
    · classical
      choose F hF using fun S : D ↦ let ⟨f, _, hf⟩ := hD S.property;
        (⟨f, hf⟩ : ∃ f : X → EReal, {l : L | ∀ x : X, (l.val x : EReal) ≤ f x} = S.val)
      let f : X → EReal := ⨅ S : D, F S
      refine ⟨erealEnvelope (realCoeSet (erealRealSupp L f)),
        isERealAbstractConvex_erealEnvelope (realCoeSet_mono (erealRealSupp_subset L f)), ?_⟩
      ext l
      have hmem : (∀ x : X, (l.val x : EReal) ≤ erealEnvelope (realCoeSet (erealRealSupp L f)) x) ↔
          ∀ x : X, (l.val x : EReal) ≤ f x := by
        have h := congrArg (fun T : Set (X → ℝ) ↦ l.val ∈ T)
          (erealRealSupp_erealEnvelope_realCoeSet_erealRealSupp L f)
        simp only [mem_erealRealSupp_iff, l.property, true_and] at h; exact h.to_iff
      simp only [mem_ofPred_eq, hmem, f, iInf_apply, le_iInf_iff, mem_sInter]
      refine ⟨fun h S hS ↦ ?_, fun h x S ↦ by
        have hl := h S.val S.property; rw [← hF S] at hl; exact hl x⟩
      have hFS := hF ⟨S, hS⟩; dsimp only at hFS; rw [← hFS]; exact fun x ↦ h x ⟨S, hS⟩

/-- Characterization of closed sets in `Convex.supportClosureSpace`. -/
theorem mem_supportClosureSpace_iff [Nonempty X] {L : Set (X → ℝ)} {S : Set L} :
    S ∈ (supportClosureSpace L).sets ↔ ∃ f : X → EReal,
      IsERealAbstractConvex (realCoeSet L) f ∧ {l : L | ∀ x : X, (l.val x : EReal) ≤ f x} = S :=
  Iff.rfl

/-- Arbitrary-function characterization of closed sets in `Convex.supportClosureSpace`. -/
theorem mem_supportClosureSpace_iff_exists [Nonempty X] {L : Set (X → ℝ)} {S : Set L} :
    S ∈ (supportClosureSpace L).sets ↔
      ∃ f : X → EReal, {l : L | ∀ x : X, (l.val x : EReal) ≤ f x} = S := by
  refine ⟨fun ⟨f, _, hf⟩ ↦ ⟨f, hf⟩, fun ⟨f, hf⟩ ↦ ⟨erealEnvelope (realCoeSet (erealRealSupp L f)),
    isERealAbstractConvex_erealEnvelope (realCoeSet_mono (erealRealSupp_subset L f)), ?_⟩⟩
  rw [← hf]; ext l
  have h := congrArg (fun T : Set (X → ℝ) ↦ l.val ∈ T)
    (erealRealSupp_erealEnvelope_realCoeSet_erealRealSupp L f)
  simp only [mem_erealRealSupp_iff, l.property, true_and] at h; exact h.to_iff

/-- Image characterization of closed sets in `Convex.supportClosureSpace`. -/
theorem mem_supportClosureSpace_iff_erealRealSupp [Nonempty X] {L : Set (X → ℝ)} {S : Set L} :
    S ∈ (supportClosureSpace L).sets ↔ ∃ f : X → EReal, Subtype.val '' S = erealRealSupp L f := by
  rw [mem_supportClosureSpace_iff_exists]
  refine exists_congr fun f ↦ ⟨?_, fun h ↦ ?_⟩
  · rintro rfl; ext u; simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right,
      exists_eq_right, mem_erealRealSupp_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  · ext l; have hl := congrArg (fun T : Set (X → ℝ) ↦ l.val ∈ T) h
    simp only [mem_image, Subtype.coe_inj, exists_eq_right, mem_erealRealSupp_iff, l.property,
      true_and] at hl; exact hl.symm.to_iff

/-- The closure hull of `S : Set L` in `Convex.supportClosureSpace L` is the support set of
`erealEnvelope (realCoeSet (Subtype.val '' S))`. -/
theorem supportClosureSpace_hull_eq [Nonempty X] (L : Set (X → ℝ)) (S : Set L) :
    (supportClosureSpace L).hull S =
      {l : L | ∀ x : X, (l.val x : EReal) ≤ erealEnvelope (realCoeSet (Subtype.val '' S)) x} := by
  refine Subset.antisymm ?_ ?_
  · refine (supportClosureSpace L).hull_min (fun l hlS x ↦ ?_)
      ((mem_supportClosureSpace_iff_exists (L := L)).mpr
        ⟨erealEnvelope (realCoeSet (Subtype.val '' S)), rfl⟩)
    exact le_erealEnvelope_apply (U := realCoeSet (Subtype.val '' S)) ⟨l.val, ⟨l, hlS, rfl⟩, rfl⟩ x
  · intro l hl; rw [ClosureSpace.mem_hull_iff]; rintro T ⟨f, _, rfl⟩ hST x
    refine (hl x).trans (erealEnvelope_le_iff.mpr ?_ x)
    rintro _ ⟨_, ⟨lu, hluS, rfl⟩, rfl⟩ y; exact hST hluS y

/-- Every real-function support closure space `Convex.supportClosureSpace L` is $T_0$. -/
theorem isT0_supportClosureSpace [Nonempty X] (L : Set (X → ℝ)) :
    (supportClosureSpace L).IsT0 := by
  intro l₁ l₂ h
  have h1 := (mem_supportClosureSpace_iff_exists (L := L)).mpr ⟨fun x ↦ (l₁.val x : EReal), rfl⟩
  have h2 := (mem_supportClosureSpace_iff_exists (L := L)).mpr ⟨fun x ↦ (l₂.val x : EReal), rfl⟩
  exact Subtype.ext (le_antisymm
    (fun x ↦ EReal.coe_le_coe_iff.mp ((h _ h2).mpr (fun _ ↦ le_rfl) x))
    (fun x ↦ EReal.coe_le_coe_iff.mp ((h _ h1).mp (fun _ ↦ le_rfl) x)))

end SupportClosure

section ConverseDuality

variable {Y : Type*}

/-- Canonical `Nonempty` instance on `{B : Set Y // B ∈ C.sets}` via `∅ ∈ C.sets`. -/
instance instNonemptyClosedSubsets (C : ClosureSpace Y) : Nonempty {B : Set Y // B ∈ C.sets} :=
  ⟨⟨∅, C.empty_mem⟩⟩

/-- Dual evaluation functional on `{B : Set Y // B ∈ C.sets}`, `0` on `B` and `1` off `B`. -/
noncomputable def closureDualEval (C : ClosureSpace Y) (y : Y)
    (B : {B : Set Y // B ∈ C.sets}) : ℝ := by
  classical exact if y ∈ B.val then 0 else 1

theorem closureDualEval_def (C : ClosureSpace Y) (y : Y) (B : {B : Set Y // B ∈ C.sets}) :
    closureDualEval C y B = @ite ℝ (y ∈ B.val) (Classical.propDecidable _) 0 1 := rfl

@[simp] theorem closureDualEval_of_mem {C : ClosureSpace Y} {y : Y} {B : {B : Set Y // B ∈ C.sets}}
    (hy : y ∈ B.val) : closureDualEval C y B = 0 := by
  rw [closureDualEval_def]; exact ite_eq_left hy

@[simp] theorem closureDualEval_of_notMem {C : ClosureSpace Y} {y : Y}
    {B : {B : Set Y // B ∈ C.sets}} (hy : y ∉ B.val) : closureDualEval C y B = 1 := by
  rw [closureDualEval_def]; exact ite_eq_right hy

/-- The dual family `{closureDualEval C y | y : Y}` on `{B : Set Y // B ∈ C.sets}`. -/
noncomputable def closureDualFamily (C : ClosureSpace Y) :
    Set ({B : Set Y // B ∈ C.sets} → ℝ) := Set.range (closureDualEval C)

/-- Canonical point-to-dual evaluation map `Y → closureDualFamily C`. -/
noncomputable def closureDualMap (C : ClosureSpace Y) (y : Y) : closureDualFamily C :=
  ⟨closureDualEval C y, ⟨y, rfl⟩⟩

@[simp] theorem closureDualMap_coe (C : ClosureSpace Y) (y : Y) :
    (closureDualMap C y : {B : Set Y // B ∈ C.sets} → ℝ) = closureDualEval C y := rfl

/-- Two points map to the same dual functional iff they belong to the same closed sets of `C`. -/
theorem closureDualMap_eq_iff (C : ClosureSpace Y) {y₁ y₂ : Y} :
    closureDualMap C y₁ = closureDualMap C y₂ ↔ ∀ B ∈ C.sets, y₁ ∈ B ↔ y₂ ∈ B := by
  constructor
  · intro h B hB; have hval := congrFun (congrArg Subtype.val h) ⟨B, hB⟩
    simp only [closureDualMap_coe] at hval
    by_cases h1 : y₁ ∈ B <;> by_cases h2 : y₂ ∈ B <;> simp [h1, h2] at hval ⊢
  · intro h; apply Subtype.ext; ext ⟨B, hB⟩
    by_cases h1 : y₁ ∈ B <;> [simp [h1, (h B hB).mp h1]; simp [h1, mt (h B hB).mpr h1]]

/-- `Convex.closureDualMap C` is injective iff `C` satisfies $T_0$ separation. -/
theorem injective_closureDualMap_iff (C : ClosureSpace Y) :
    Function.Injective (closureDualMap C) ↔ C.IsT0 := by
  simp only [Function.Injective, closureDualMap_eq_iff, ClosureSpace.isT0_iff]

/-- Preimage of the `Convex.closureDualMap C`-image of a closed set `A ∈ C.sets` equals `A`. -/
theorem closureDualMap_preimage_image_of_mem (C : ClosureSpace Y) {A : Set Y} (hA : A ∈ C.sets) :
    closureDualMap C ⁻¹' (closureDualMap C '' A) = A := by
  refine Subset.antisymm (fun y ⟨a, haA, hay⟩ ↦ ?_) (subset_preimage_image _ _)
  exact ((closureDualMap_eq_iff C).mp hay A hA).mp haA

/-- Images of closed sets `A ∈ C.sets` under `Convex.closureDualMap C` are closed in
`Convex.supportClosureSpace (Convex.closureDualFamily C)`. -/
theorem image_closureDualMap_mem_supportClosureSpace (C : ClosureSpace Y) {A : Set Y}
    (hA : A ∈ C.sets) :
    closureDualMap C '' A ∈ (supportClosureSpace (closureDualFamily C)).sets := by
  classical
  rw [mem_supportClosureSpace_iff_exists]
  let f : {B : Set Y // B ∈ C.sets} → EReal := fun B ↦ if A ⊆ B.val then 0 else 1
  refine ⟨f, ?_⟩
  ext ⟨_, ⟨y, rfl⟩⟩; simp only [mem_ofPred_eq, mem_image]
  constructor
  · intro hy
    have hyA : y ∈ A := by
      rw [← C.hull_eq_self_iff.mpr hA, ClosureSpace.mem_hull_iff]
      intro B hB hAB; have hle := hy ⟨B, hB⟩; by_contra hyB
      simp only [f, hAB, ↓reduceIte, closureDualEval_of_notMem (B := ⟨B, hB⟩) hyB,
        EReal.coe_one] at hle
      exact absurd hle (by norm_num)
    exact ⟨y, hyA, rfl⟩
  · rintro ⟨a, haA, ha⟩ B
    have hyB : a ∈ B.val ↔ y ∈ B.val := (closureDualMap_eq_iff C).mp ha B.val B.property
    simp only [f]; split_ifs with hAB
    · simp [hyB.mp (hAB haA)]
    · by_cases hy : y ∈ B.val <;> simp [hy]

/-- Preimages of closed sets in `Convex.supportClosureSpace (Convex.closureDualFamily C)` are
closed in `C` and satisfy `image ∘ preimage = id`. -/
theorem preimage_closureDualMap_mem_of_mem_supportClosureSpace (C : ClosureSpace Y)
    {S : Set (closureDualFamily C)}
    (hS : S ∈ (supportClosureSpace (closureDualFamily C)).sets) :
    closureDualMap C ⁻¹' S ∈ C.sets ∧ closureDualMap C '' (closureDualMap C ⁻¹' S) = S := by
  classical
  rw [mem_supportClosureSpace_iff_exists] at hS; obtain ⟨f, rfl⟩ := hS
  by_cases hneg : ∃ B : {B : Set Y // B ∈ C.sets}, f B < 0
  · obtain ⟨B, hB⟩ := hneg
    have hnonneg : ∀ y : Y, (0 : EReal) ≤ (closureDualEval C y B : EReal) := fun y ↦ by
      by_cases hy : y ∈ B.val <;> simp [hy]
    have hpre : closureDualMap C ⁻¹' {l : closureDualFamily C | ∀ B, (l.val B : EReal) ≤ f B} =
        ∅ := by
      ext y; simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
      exact ⟨B, not_le_of_gt (hB.trans_le (hnonneg y))⟩
    have himg : {l : closureDualFamily C | ∀ B, (l.val B : EReal) ≤ f B} = ∅ := by
      ext ⟨_, ⟨y, rfl⟩⟩; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
      exact ⟨B, not_le_of_gt (hB.trans_le (hnonneg y))⟩
    rw [hpre, himg, image_empty]; exact ⟨C.empty_mem, rfl⟩
  · push Not at hneg
    let A : Set Y := ⋂ (B : {B : Set Y // B ∈ C.sets}) (_ : f B < 1), B.val
    have hA_mem : A ∈ C.sets := C.iInter_mem fun B ↦ by
      by_cases hlt : f B < 1 <;> simp [hlt, B.property, C.univ_mem]
    have hmem_iff : ∀ y : Y, (∀ B, (closureDualEval C y B : EReal) ≤ f B) ↔ y ∈ A := by
      intro y
      have hA_iff : y ∈ A ↔ ∀ B : {B : Set Y // B ∈ C.sets}, f B < 1 → y ∈ B.val := by
        dsimp only [A]; simp_rw [Set.mem_iInter]
      rw [hA_iff]
      refine ⟨fun hy B hlt ↦ ?_, fun hy B ↦ ?_⟩
      · by_contra hyB
        have hle := hy B; simp only [closureDualEval_of_notMem hyB, EReal.coe_one] at hle
        exact absurd (hle.trans_lt hlt) (lt_irrefl 1)
      · by_cases hyB : y ∈ B.val
        · simp [hyB, hneg B]
        · have hge : (1 : EReal) ≤ f B := not_lt.mp fun hlt ↦ hyB (hy B hlt)
          simpa [hyB] using hge
    have hpre : closureDualMap C ⁻¹' {l : closureDualFamily C | ∀ B, (l.val B : EReal) ≤ f B} =
        A := by ext y; exact hmem_iff y
    refine ⟨hpre ▸ hA_mem, ?_⟩
    rw [hpre]; ext ⟨_, ⟨y, rfl⟩⟩; simp only [mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨a, haA, ha⟩ ↦ (hmem_iff y).mpr (((closureDualMap_eq_iff C).mp ha A hA_mem).mp haA),
      fun hy ↦ ⟨y, (hmem_iff y).mp hy, rfl⟩⟩

/-- **Minkowski closure-space duality (arbitrary closure spaces)**: for every closure space `C`
on `Y` (without requiring $T_0$ separation), `(C.sets, ⊆)` is order isomorphic to the closed sets
of `Convex.supportClosureSpace (Convex.closureDualFamily C)`. -/
noncomputable def setsOrderIsoSupportClosureSpace (C : ClosureSpace Y) :
    {A : Set Y // A ∈ C.sets} ≃o
      {S : Set (closureDualFamily C) // S ∈ (supportClosureSpace (closureDualFamily C)).sets} where
  toFun A := ⟨closureDualMap C '' A.val, image_closureDualMap_mem_supportClosureSpace C A.property⟩
  invFun S := ⟨closureDualMap C ⁻¹' S.val,
    (preimage_closureDualMap_mem_of_mem_supportClosureSpace C S.property).1⟩
  left_inv A := Subtype.ext (closureDualMap_preimage_image_of_mem C A.property)
  right_inv S := Subtype.ext (preimage_closureDualMap_mem_of_mem_supportClosureSpace C S.property).2
  map_rel_iff' {A₁ A₂} := by
    refine ⟨fun h y hy₁ ↦ ?_, fun h ↦ image_mono h⟩
    rw [← closureDualMap_preimage_image_of_mem C A₂.property]; exact h ⟨y, hy₁, rfl⟩

/-- **Minkowski closure-space duality ($T_0$ equivalence)**: when `C : ClosureSpace Y` is $T_0$,
`Convex.closureDualMap C` gives a bijection `Y ≃ Convex.closureDualFamily C` preserving and
reflecting closed sets. -/
noncomputable def closureDualEquiv (C : ClosureSpace Y) (hT0 : C.IsT0) :
    Y ≃ closureDualFamily C :=
  Equiv.ofBijective (closureDualMap C)
    ⟨(injective_closureDualMap_iff C).mpr hT0, fun ⟨_, ⟨y, rfl⟩⟩ ↦ ⟨y, rfl⟩⟩

/-- Under $T_0$ separation, `Convex.closureDualEquiv` preserves and reflects closed sets. -/
theorem closureDualEquiv_mem_iff (C : ClosureSpace Y) (hT0 : C.IsT0) {A : Set Y} :
    A ∈ C.sets ↔
      closureDualEquiv C hT0 '' A ∈ (supportClosureSpace (closureDualFamily C)).sets := by
  have hcoe : (⇑(closureDualEquiv C hT0) : Y → closureDualFamily C) = closureDualMap C := rfl
  rw [hcoe]
  refine ⟨image_closureDualMap_mem_supportClosureSpace C, fun hImg ↦ ?_⟩
  have hpre := (preimage_closureDualMap_mem_of_mem_supportClosureSpace C hImg).1
  have heq : closureDualMap C ⁻¹' (closureDualMap C '' A) = A := by
    ext y; simp [((injective_closureDualMap_iff C).mpr hT0).eq_iff]
  rwa [heq] at hpre

/-- Extended-real indicator function `0` on `A` and `⊤` off `A`, used to embed arbitrary
(possibly non-$T_0$) closure spaces as effective domains and `0`-sublevel sets of `EReal` abstract
convex functions. -/
noncomputable def erealIndicator (A : Set Y) (y : Y) : EReal := by
  classical exact if y ∈ A then 0 else ⊤

theorem erealIndicator_def (A : Set Y) (y : Y) :
    erealIndicator A y = @ite EReal (y ∈ A) (Classical.propDecidable _) 0 ⊤ := rfl

@[simp] theorem erealIndicator_of_mem {A : Set Y} {y : Y} (hy : y ∈ A) :
    erealIndicator A y = 0 := by rw [erealIndicator_def]; exact ite_eq_left hy

@[simp] theorem erealIndicator_of_notMem {A : Set Y} {y : Y} (hy : y ∉ A) :
    erealIndicator A y = ⊤ := by rw [erealIndicator_def]; exact ite_eq_right hy

@[simp] theorem erealIndicator_eq_top_iff {A : Set Y} {y : Y} :
    erealIndicator A y = ⊤ ↔ y ∉ A := by by_cases hy : y ∈ A <;> simp [hy]

@[simp] theorem erealIndicator_univ : (erealIndicator (Set.univ : Set Y)) = 0 := by ext y; simp

@[simp] theorem erealIndicator_empty : (erealIndicator (∅ : Set Y)) = ⊤ := by ext y; simp

/-- `Convex.erealIndicator` reverses subset inclusion. -/
theorem erealIndicator_le_iff {A B : Set Y} :
    erealIndicator A ≤ erealIndicator B ↔ B ⊆ A := by
  refine ⟨fun h y hyB ↦ ?_, fun h y ↦ ?_⟩
  · by_contra hyA; have hle := h y; simp [hyA, hyB] at hle
  · by_cases hyB : y ∈ B <;> simp [hyB, fun hy ↦ h hy]

/-- Pointwise supremum of indicators of a nonempty family equals the indicator of `⋂₀ D`. -/
theorem iSup_erealIndicator_eq_erealIndicator_sInter {D : Set (Set Y)} (hne : D.Nonempty) :
    (⨆ A ∈ D, erealIndicator A) = erealIndicator (⋂₀ D) := by
  ext y; simp only [iSup_apply]
  by_cases hy : y ∈ ⋂₀ D
  · rw [erealIndicator_of_mem hy]
    refine le_antisymm (iSup₂_le fun A hA ↦ by simp [hy A hA]) ?_
    obtain ⟨A₀, hA₀⟩ := hne; exact le_iSup₂_of_le A₀ hA₀ (by simp [hy A₀ hA₀])
  · rw [erealIndicator_of_notMem hy]; simp only [mem_sInter, not_forall] at hy
    obtain ⟨A₀, hA₀, hyA₀⟩ := hy
    exact eq_top_iff.mpr (le_iSup₂_of_le A₀ hA₀ (by simp [hyA₀]))

private lemma indicator_convex_ne_top_iff_le_zero {C : ClosureSpace Y} {f : Y → EReal}
    (hf : IsERealAbstractConvex (erealIndicator '' C.sets) f) (y : Y) :
    f y ≠ ⊤ ↔ f y ≤ 0 := by
  rcases hf with ⟨U, hU, rfl⟩; rw [erealEnvelope_apply]
  refine ⟨fun hne ↦ iSup₂_le fun v hv ↦ ?_, fun hle ↦ (hle.trans_lt (EReal.coe_lt_top 0)).ne⟩
  obtain ⟨B, -, rfl⟩ := hU hv
  by_cases hyB : y ∈ B
  · simp [hyB]
  · exact False.elim (hne (eq_top_iff.mpr (le_iSup₂_of_le (erealIndicator B) hv (by simp [hyB]))))

/-- **General indicator duality (no $T_0$ required)**: for any closure space `C` on `Y`, a subset
`A ⊆ Y` is closed in `C` iff it is the effective domain `{y | f y ≠ ⊤}` of an extended-real
`(erealIndicator '' C.sets)`-convex function `f`. -/
theorem mem_sets_iff_exists_isERealAbstractConvex_indicator (C : ClosureSpace Y) {A : Set Y} :
    A ∈ C.sets ↔
      ∃ f : Y → EReal, IsERealAbstractConvex (erealIndicator '' C.sets) f ∧
        {y : Y | f y ≠ ⊤} = A := by
  constructor
  · intro hA; refine ⟨erealIndicator A, isERealAbstractConvex_of_mem ⟨A, hA, rfl⟩, ?_⟩; ext y; simp
  · rintro ⟨f, ⟨U, hU, rfl⟩, rfl⟩
    let D : Set (Set Y) := {B ∈ C.sets | erealIndicator B ∈ U}
    rcases D.eq_empty_or_nonempty with hDempty | hDne
    · have hUempty : U = ∅ := by
        ext v; simp only [mem_empty_iff_false, iff_false]; intro hv
        obtain ⟨B, hB, rfl⟩ := hU hv
        exact (Set.eq_empty_iff_forall_notMem.mp hDempty B) ⟨hB, hv⟩
      rw [hUempty, erealEnvelope_empty]; simpa using C.univ_mem
    · have hEq : erealEnvelope U = erealIndicator (⋂₀ D) := by
        rw [← iSup_erealIndicator_eq_erealIndicator_sInter hDne]
        ext y; simp only [erealEnvelope_apply, iSup_apply]
        refine le_antisymm (iSup₂_le fun v hv ↦ ?_) (iSup₂_le fun B hB ↦ ?_)
        · obtain ⟨B, hBC, rfl⟩ := hU hv; exact le_iSup₂_of_le B ⟨hBC, hv⟩ le_rfl
        · exact le_iSup₂_of_le (erealIndicator B) hB.2 le_rfl
      rw [hEq]; have hdom : {y : Y | erealIndicator (⋂₀ D) y ≠ ⊤} = ⋂₀ D := by ext y; simp
      rw [hdom]; exact C.sInter_mem fun B hB ↦ hB.1

/-- `0`-sublevel characterization of closed sets via `Convex.erealIndicator` without $T_0$. -/
theorem mem_sets_iff_exists_isERealAbstractConvex_indicator_le_zero (C : ClosureSpace Y)
    {A : Set Y} :
    A ∈ C.sets ↔
      ∃ f : Y → EReal, IsERealAbstractConvex (erealIndicator '' C.sets) f ∧
        {y : Y | f y ≤ 0} = A := by
  rw [mem_sets_iff_exists_isERealAbstractConvex_indicator]
  refine exists_congr fun f ↦ and_congr_right fun hf ↦ ?_
  have heq : {y : Y | f y ≠ ⊤} = {y : Y | f y ≤ 0} := by
    ext y; exact indicator_convex_ne_top_iff_le_zero hf y
  rw [heq]

end ConverseDuality

end MinkowskiDuality

/-! ### 2. Linear-Support Counterexample on `ℝ` -/

section LinearCounterexample

/-- The family of homogeneous linear functions `x ↦ β * x` on `ℝ`. -/
def linearForms1D : Set (ℝ → ℝ) := {l : ℝ → ℝ | ∃ β : ℝ, l = fun x ↦ β * x}

theorem linearForms1D_def : linearForms1D = {l : ℝ → ℝ | ∃ β : ℝ, l = fun x ↦ β * x} := rfl

@[simp, grind =] theorem mem_linearForms1D_iff {l : ℝ → ℝ} :
    l ∈ linearForms1D ↔ ∃ β : ℝ, l = fun x ↦ β * x := Iff.rfl

/-- For `α ≥ 0`, `x ↦ α * |x|` is directly `linearForms1D`-convex. -/
theorem isDirectAbstractConvex_linearForms1D_mul_abs {α : ℝ} (hα : 0 ≤ α) :
    IsDirectAbstractConvex linearForms1D (fun x ↦ α * |x|) := by
  refine ⟨{fun x ↦ α * x, fun x ↦ (-α) * x}, ?_, fun x ↦ ?_⟩
  · rintro u (rfl | rfl) <;> [exact ⟨α, rfl⟩; exact ⟨-α, rfl⟩]
  · have himg : (fun u : ℝ → ℝ ↦ u x) '' {fun y ↦ α * y, fun y ↦ (-α) * y} =
        {α * x, (-α) * x} := by ext r; simp
    have habs : α * |x| = α * x ⊔ (-α) * x := by
      rw [abs_eq_max_neg, mul_max_of_nonneg _ _ hα, mul_neg, neg_mul]
    rw [himg]; change IsLUB {α * x, (-α) * x} (α * |x|); rw [habs]; exact isLUB_pair

/-- For `α ≥ 0`, `x ↦ α * |x|` is `linearForms1D`-convex. -/
theorem isRealAbstractConvex_linearForms1D_mul_abs {α : ℝ} (hα : 0 ≤ α) :
    IsRealAbstractConvex linearForms1D (fun x ↦ α * |x|) :=
  (isDirectAbstractConvex_linearForms1D_mul_abs hα).isRealAbstractConvex

/-- The `linearForms1D`-support set of `x ↦ α * |x|` consists of `x ↦ β * x` with `β ∈ [-α, α]`. -/
theorem abstractSupp_linearForms1D_mul_abs {α : ℝ} :
    abstractSupp linearForms1D (fun x ↦ α * |x|) =
      {l : ℝ → ℝ | ∃ β ∈ Set.Icc (-α) α, l = fun x ↦ β * x} := by
  ext l; simp only [mem_abstractSupp_iff, mem_linearForms1D_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨β, rfl⟩, hle⟩
    have h1 := hle 1; have hm1 := hle (-1)
    simp only [mul_one, abs_one, mul_neg, abs_neg] at h1 hm1
    exact ⟨β, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨β, ⟨h1, h2⟩, rfl⟩; refine ⟨⟨β, rfl⟩, fun x ↦ ?_⟩
    dsimp only; rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; exact mul_le_mul_of_nonneg_right h2 hx
    · rw [abs_of_nonpos hx]; nlinarith

/-- Extended-real version of `Convex.abstractSupp_linearForms1D_mul_abs`. -/
theorem erealRealSupp_linearForms1D_mul_abs {α : ℝ} :
    erealRealSupp linearForms1D (fun x ↦ ((α * |x| : ℝ) : EReal)) =
      {l : ℝ → ℝ | ∃ β ∈ Set.Icc (-α) α, l = fun x ↦ β * x} := by
  rw [← abstractSupp_linearForms1D_mul_abs (α := α)]
  ext l; rw [mem_erealRealSupp_iff, mem_abstractSupp_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ EReal.coe_le_coe_iff

/-- The family `{abstractSupp linearForms1D (fun x ↦ α * |x|) | α ∈ (0, 1)}` is a chain. -/
theorem isChain_abstractSupp_linearForms1D_Ioo :
    IsChain (· ⊆ ·) {S : Set (ℝ → ℝ) |
      ∃ α ∈ Set.Ioo (0 : ℝ) 1, S = abstractSupp linearForms1D (fun x ↦ α * |x|)} := by
  rintro _ ⟨α₁, -, rfl⟩ _ ⟨α₂, -, rfl⟩ _; simp only [abstractSupp_linearForms1D_mul_abs]
  rcases le_total α₁ α₂ with h12 | h21
  · exact Or.inl (by
      rintro _ ⟨β, hβ, rfl⟩; exact ⟨β, ⟨by linarith [hβ.1], by linarith [hβ.2]⟩, rfl⟩)
  · exact Or.inr (by
      rintro _ ⟨β, hβ, rfl⟩; exact ⟨β, ⟨by linarith [hβ.1], by linarith [hβ.2]⟩, rfl⟩)

/-- The union of `{abstractSupp linearForms1D (fun x ↦ α * |x|) | α ∈ (0, 1)}` equals
`{l | ∃ β ∈ (-1, 1), l = fun x ↦ β * x}`. -/
theorem sUnion_abstractSupp_linearForms1D_Ioo_eq :
    ⋃₀ {S : Set (ℝ → ℝ) |
      ∃ α ∈ Set.Ioo (0 : ℝ) 1, S = abstractSupp linearForms1D (fun x ↦ α * |x|)} =
      {l : ℝ → ℝ | ∃ β ∈ Set.Ioo (-1 : ℝ) 1, l = fun x ↦ β * x} := by
  ext l; simp only [mem_sUnion, mem_ofPred_eq, abstractSupp_linearForms1D_mul_abs]
  constructor
  · rintro ⟨_, ⟨α, ⟨_, hα1⟩, rfl⟩, ⟨β, ⟨h1, h2⟩, rfl⟩⟩; exact ⟨β, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨β, ⟨h1, h2⟩, rfl⟩
    let α : ℝ := (max |β| 0 + 1) / 2
    have hmax_lt : max |β| 0 < 1 := max_lt (abs_lt.mpr ⟨h1, h2⟩) zero_lt_one
    have hle_max : |β| ≤ max |β| 0 := le_max_left _ _
    exact ⟨_, ⟨α, ⟨by dsimp only [α]; positivity, by dsimp only [α]; linarith⟩, rfl⟩,
      ⟨β, abs_le.mp (by dsimp only [α]; linarith), rfl⟩⟩

private lemma pos_le_of_forall_Ioo_mul_le {y r : ℝ} (hy : 0 < y)
    (h : ∀ β ∈ Set.Ioo (-1 : ℝ) 1, β * y ≤ r) : y ≤ r := by
  by_contra hlt; rw [not_le] at hlt
  let γ : ℝ := ((max (-y) r) / y + 1) / 2
  have hmx_lt : max (-y) r < y := max_lt (by linarith) hlt
  have hmx_ge : -1 ≤ max (-y) r / y := (le_div_iff₀ hy).mpr (by linarith [le_max_left (-y) r])
  have hmx_div : max (-y) r / y < 1 := (div_lt_one hy).mpr hmx_lt
  have hle := h γ ⟨by dsimp only [γ]; linarith, by dsimp only [γ]; linarith⟩
  have hlt_div : r / y < γ := by
    have : r / y ≤ max (-y) r / y := div_le_div_of_nonneg_right (le_max_right _ _) hy.le
    dsimp only [γ]; linarith
  have := (div_lt_iff₀ hy).mp hlt_div; linarith

private lemma abs_le_of_forall_Ioo_mul_le {x r : ℝ}
    (h : ∀ β ∈ Set.Ioo (-1 : ℝ) 1, β * x ≤ r) : |x| ≤ r := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx]
    exact pos_le_of_forall_Ioo_mul_le (neg_pos.mpr hx) fun β hβ ↦ by
      have := h (-β) ⟨by linarith [hβ.2], by linarith [hβ.1]⟩; linarith
  · simpa using h 0 ⟨by norm_num, by norm_num⟩
  · rw [abs_of_pos hx]; exact pos_le_of_forall_Ioo_mul_le hx h

/-- The union `{l | ∃ β ∈ (-1, 1), l = fun x ↦ β * x}` is not `erealRealSupp linearForms1D f`
for any `f : ℝ → EReal`. -/
theorem not_exists_erealRealSupp_linearForms1D_sUnion (f : ℝ → EReal) :
    erealRealSupp linearForms1D f ≠
      {l : ℝ → ℝ | ∃ β ∈ Set.Ioo (-1 : ℝ) 1, l = fun x ↦ β * x} := by
  intro hEq
  have hid : (fun x : ℝ ↦ (1 : ℝ) * x) ∈ erealRealSupp linearForms1D f := by
    refine ⟨⟨1, rfl⟩, fun x ↦ ?_⟩
    have hsub : ∀ β ∈ Set.Ioo (-1 : ℝ) 1, ((β * x : ℝ) : EReal) ≤ f x := fun β hβ ↦
      (show (fun t ↦ β * t) ∈ erealRealSupp linearForms1D f from hEq ▸ ⟨β, hβ, rfl⟩).2 x
    by_cases htop : f x = ⊤
    · rw [htop]; exact le_top
    · have hbot : f x ≠ ⊥ := fun h ↦ by
        have h0 := hsub 0 ⟨by norm_num, by norm_num⟩; simp [h] at h0
      rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
      have hreal : ∀ β ∈ Set.Ioo (-1 : ℝ) 1, β * x ≤ (f x).toReal := fun β hβ ↦ by
        have h1 := hsub β hβ; rwa [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at h1
      exact le_trans (by simp [le_abs_self]) (abs_le_of_forall_Ioo_mul_le hreal)
  rw [hEq] at hid; obtain ⟨β, hβ, hfun⟩ := hid
  have h1 := congrFun hfun 1; simp only [mul_one] at h1; linarith [hβ.2]

/-- The union `{l | ∃ β ∈ (-1, 1), l = fun x ↦ β * x}` is not `abstractSupp linearForms1D f`
for any real-valued `f : ℝ → ℝ`. -/
theorem not_exists_abstractSupp_linearForms1D_sUnion (f : ℝ → ℝ) :
    abstractSupp linearForms1D f ≠
      {l : ℝ → ℝ | ∃ β ∈ Set.Ioo (-1 : ℝ) 1, l = fun x ↦ β * x} := by
  have heq : abstractSupp linearForms1D f =
      erealRealSupp linearForms1D (fun x ↦ (f x : EReal)) := by
    ext l; rw [mem_abstractSupp_iff, mem_erealRealSupp_iff]
    exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ EReal.coe_le_coe_iff.symm
  rw [heq]; exact not_exists_erealRealSupp_linearForms1D_sUnion (fun x ↦ (f x : EReal))

/-- `Convex.supportClosureSpace linearForms1D` does not extend to a `ConvexStructure` with the
same closed sets: it fails the chain-union axiom. -/
theorem not_exists_convexStructure_supportClosureSpace_linearForms1D :
    ¬ ∃ C : ConvexStructure linearForms1D,
      C.toClosureSpace = supportClosureSpace linearForms1D := by
  rintro ⟨C, hC⟩
  let 𝒟 : Set (Set linearForms1D) :=
    {S : Set linearForms1D | ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      S = {l : linearForms1D | ∀ x : ℝ, (l.val x : EReal) ≤ ((α * |x| : ℝ) : EReal)}}
  have h𝒟_sub : 𝒟 ⊆ C.sets := by
    rintro _ ⟨α, -, rfl⟩
    rw [show C.sets = (supportClosureSpace linearForms1D).sets from congrArg ClosureSpace.sets hC]
    exact (mem_supportClosureSpace_iff_exists).mpr ⟨fun x ↦ ((α * |x| : ℝ) : EReal), rfl⟩
  have h𝒟_chain : IsChain (· ⊆ ·) 𝒟 := by
    rintro _ ⟨α₁, -, rfl⟩ _ ⟨α₂, -, rfl⟩ _
    rcases le_total α₁ α₂ with h12 | h21
    · exact Or.inl fun l hl x ↦
        (hl x).trans (EReal.coe_le_coe (mul_le_mul_of_nonneg_right h12 (abs_nonneg x)))
    · exact Or.inr fun l hl x ↦
        (hl x).trans (EReal.coe_le_coe (mul_le_mul_of_nonneg_right h21 (abs_nonneg x)))
  have hU_mem : ⋃₀ 𝒟 ∈ (supportClosureSpace linearForms1D).sets := by
    rw [← show C.sets = (supportClosureSpace linearForms1D).sets from congrArg ClosureSpace.sets hC]
    exact C.sUnion_chain_mem h𝒟_sub h𝒟_chain
  obtain ⟨f, hf⟩ := (mem_supportClosureSpace_iff_erealRealSupp).mp hU_mem
  have himg : Subtype.val '' ⋃₀ 𝒟 =
      {l : ℝ → ℝ | ∃ β ∈ Set.Ioo (-1 : ℝ) 1, l = fun x ↦ β * x} := by
    rw [← sUnion_abstractSupp_linearForms1D_Ioo_eq]; ext u
    simp only [mem_image, mem_sUnion, mem_ofPred_eq, Subtype.exists, exists_and_right,
      exists_eq_right, abstractSupp_linearForms1D_mul_abs, 𝒟]
    constructor
    · rintro ⟨hu, ⟨_, ⟨α, hα, rfl⟩, hle⟩⟩
      have h1 : u ∈ abstractSupp linearForms1D (fun x ↦ α * |x|) :=
        ⟨hu, fun x ↦ EReal.coe_le_coe_iff.mp (hle x)⟩
      rw [abstractSupp_linearForms1D_mul_abs] at h1; exact ⟨_, ⟨α, hα, rfl⟩, h1⟩
    · rintro ⟨_, ⟨α, hα, rfl⟩, ⟨β, hβ, rfl⟩⟩
      refine ⟨⟨β, rfl⟩, ⟨_, ⟨α, hα, rfl⟩, fun x ↦ EReal.coe_le_coe ?_⟩⟩
      have h1 : (fun t ↦ β * t) ∈ {l : ℝ → ℝ | ∃ γ ∈ Set.Icc (-α) α, l = fun x ↦ γ * x} :=
        ⟨β, hβ, rfl⟩
      rw [← abstractSupp_linearForms1D_mul_abs] at h1; exact h1.2 x
  exact not_exists_erealRealSupp_linearForms1D_sUnion f (hf.symm.trans himg)

end LinearCounterexample

/-! ### 3. Convexity Extensions, Compact-Domain Theorem, and Non-Compact Counterexamples -/

section ConvexityExtension

section Defs

variable {X : Type*}

/-- The *convexity extension* of `L : Set (X → ℝ)` as subsets of `X → ℝ`: sets `A ⊆ L` lying
between `erealRealStrictSupp L f` and `erealRealSupp L f` for an extended-real
`(realCoeSet L)`-convex function `f : X → EReal`. -/
def convexityExtension (L : Set (X → ℝ)) : Set (Set (X → ℝ)) :=
  {A : Set (X → ℝ) | ∃ f : X → EReal, IsERealAbstractConvex (realCoeSet L) f ∧
    erealRealStrictSupp L f ⊆ A ∧ A ⊆ erealRealSupp L f}

theorem convexityExtension_def (L : Set (X → ℝ)) : convexityExtension L =
    {A : Set (X → ℝ) | ∃ f : X → EReal, IsERealAbstractConvex (realCoeSet L) f ∧
      erealRealStrictSupp L f ⊆ A ∧ A ⊆ erealRealSupp L f} := rfl

theorem mem_convexityExtension_iff {L : Set (X → ℝ)} {A : Set (X → ℝ)} :
    A ∈ convexityExtension L ↔ ∃ f : X → EReal, IsERealAbstractConvex (realCoeSet L) f ∧
      erealRealStrictSupp L f ⊆ A ∧ A ⊆ erealRealSupp L f := Iff.rfl

/-- The *convexity extension* of `L : Set (X → ℝ)` on the subtype `L`. -/
def convexityExtensionOn (L : Set (X → ℝ)) : Set (Set L) :=
  {S : Set L | ∃ f : X → EReal, IsERealAbstractConvex (realCoeSet L) f ∧
    {l : L | ∀ x : X, (l.val x : EReal) < f x} ⊆ S ∧ S ⊆ {l : L | ∀ x : X, (l.val x : EReal) ≤ f x}}

theorem convexityExtensionOn_def (L : Set (X → ℝ)) : convexityExtensionOn L =
    {S : Set L | ∃ f : X → EReal, IsERealAbstractConvex (realCoeSet L) f ∧
      {l : L | ∀ x : X, (l.val x : EReal) < f x} ⊆ S ∧
      S ⊆ {l : L | ∀ x : X, (l.val x : EReal) ≤ f x}} := rfl

theorem mem_convexityExtensionOn_iff {L : Set (X → ℝ)} {S : Set L} :
    S ∈ convexityExtensionOn L ↔ ∃ f : X → EReal, IsERealAbstractConvex (realCoeSet L) f ∧
      {l : L | ∀ x : X, (l.val x : EReal) < f x} ⊆ S ∧
      S ⊆ {l : L | ∀ x : X, (l.val x : EReal) ≤ f x} := Iff.rfl

/-- Membership in `Convex.convexityExtension L` is unchanged for arbitrary `f : X → EReal`. -/
theorem mem_convexityExtension_iff_exists_arbitrary {L : Set (X → ℝ)} {A : Set (X → ℝ)} :
    A ∈ convexityExtension L ↔
      ∃ f : X → EReal, erealRealStrictSupp L f ⊆ A ∧ A ⊆ erealRealSupp L f := by
  refine ⟨fun ⟨f, _, h1, h2⟩ ↦ ⟨f, h1, h2⟩, fun ⟨g, h1, h2⟩ ↦ ⟨erealEnvelope
    (realCoeSet (erealRealSupp L g)), isERealAbstractConvex_erealEnvelope
    (realCoeSet_mono (erealRealSupp_subset L g)),
    (erealRealStrictSupp_mono_right L (erealEnvelope_realCoeSet_erealRealSupp_le L g)).trans h1,
    by rwa [erealRealSupp_erealEnvelope_realCoeSet_erealRealSupp]⟩⟩

/-- Membership in `Convex.convexityExtensionOn L` is unchanged for arbitrary `f : X → EReal`. -/
theorem mem_convexityExtensionOn_iff_exists_arbitrary {L : Set (X → ℝ)} {S : Set L} :
    S ∈ convexityExtensionOn L ↔ ∃ f : X → EReal,
      {l : L | ∀ x : X, (l.val x : EReal) < f x} ⊆ S ∧
      S ⊆ {l : L | ∀ x : X, (l.val x : EReal) ≤ f x} := by
  refine ⟨fun ⟨f, _, h1, h2⟩ ↦ ⟨f, h1, h2⟩, fun ⟨g, h1, h2⟩ ↦ ⟨erealEnvelope
    (realCoeSet (erealRealSupp L g)), isERealAbstractConvex_erealEnvelope
    (realCoeSet_mono (erealRealSupp_subset L g)), fun l hl ↦ h1 fun x ↦
      (hl x).trans_le (erealEnvelope_realCoeSet_erealRealSupp_le L g x), fun l hl x ↦ ?_⟩⟩
  have hle : l.val ∈ erealRealSupp L g := ⟨l.property, h2 hl⟩
  rw [← erealRealSupp_erealEnvelope_realCoeSet_erealRealSupp L g] at hle; exact hle.2 x

/-- Bridge between `Convex.convexityExtensionOn` and `Convex.convexityExtension`. -/
theorem mem_convexityExtensionOn_iff_convexityExtension {L : Set (X → ℝ)} {S : Set L} :
    S ∈ convexityExtensionOn L ↔ Subtype.val '' S ∈ convexityExtension L := by
  rw [mem_convexityExtensionOn_iff_exists_arbitrary, mem_convexityExtension_iff_exists_arbitrary]
  refine exists_congr fun f ↦ ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · refine ⟨fun u ⟨hu, hlt⟩ ↦ ⟨⟨u, hu⟩, h1 hlt, rfl⟩, ?_⟩
    rintro _ ⟨l, hl, rfl⟩; exact ⟨l.property, h2 hl⟩
  · refine ⟨fun l hl ↦ ?_, fun l hl ↦ (h2 ⟨l, hl, rfl⟩).2⟩
    obtain ⟨l', hl'S, hl'eq⟩ := h1 ⟨l.property, hl⟩
    have hl' : l' = l := Subtype.ext hl'eq; rwa [← hl']

/-- Every closed set of `Convex.supportClosureSpace L` belongs to `Convex.convexityExtensionOn L`.
-/
theorem supportClosureSpace_sets_subset_convexityExtensionOn [Nonempty X] (L : Set (X → ℝ)) :
    (supportClosureSpace L).sets ⊆ convexityExtensionOn L := by
  rintro S ⟨f, hf, rfl⟩; exact ⟨f, hf, fun _ hl x ↦ (hl x).le, Subset.rfl⟩

end Defs

section CompactExtension

/-- **Compact-domain convexity extension theorem**: if `X` is a nonempty compact topological space
and every function in `L : Set (X → ℝ)` is continuous, then `(L, convexityExtensionOn L)` is a
`ConvexStructure`. -/
noncomputable def convexityExtensionConvexStructure {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] (L : Set (X → ℝ)) (hL : ∀ l ∈ L, Continuous l) :
    ConvexStructure L where
  sets := convexityExtensionOn L
  empty_mem := ⟨⊥, isERealAbstractConvex_bot _, fun _ hl ↦
    False.elim (not_lt_bot (hl (Classical.arbitrary X))), Set.empty_subset _⟩
  univ_mem := ⟨erealEnvelope (realCoeSet L), isERealAbstractConvex_erealEnvelope Subset.rfl,
    Set.subset_univ _, fun l _ x ↦
      le_erealEnvelope_apply (U := realCoeSet L) ⟨l.val, l.property, rfl⟩ x⟩
  sInter_mem := by
    intro D hD; rcases D.eq_empty_or_nonempty with rfl | _
    · rw [sInter_empty]
      exact ⟨erealEnvelope (realCoeSet L), isERealAbstractConvex_erealEnvelope Subset.rfl,
        Set.subset_univ _, fun l _ x ↦
          le_erealEnvelope_apply (U := realCoeSet L) ⟨l.val, l.property, rfl⟩ x⟩
    · classical
      choose F hF1 hF2 using fun A : D ↦ let ⟨f, _, h1, h2⟩ := hD A.property;
        (⟨f, h1, h2⟩ : ∃ f : X → EReal, {l : L | ∀ x : X, (l.val x : EReal) < f x} ⊆ A.val ∧
          A.val ⊆ {l : L | ∀ x : X, (l.val x : EReal) ≤ f x})
      let g : X → EReal := ⨅ A : D, F A
      refine (mem_convexityExtensionOn_iff_exists_arbitrary).mpr ⟨g, fun l hl A hA ↦ ?_, ?_⟩
      · exact hF1 ⟨A, hA⟩ fun x ↦ (hl x).trans_le (by
          dsimp only [g]; rw [iInf_apply]; exact iInf_le (fun B : D ↦ F B x) ⟨A, hA⟩)
      · intro l hl x; simp only [g, iInf_apply, le_iInf_iff]
        exact fun A ↦ hF2 A (hl A.val A.property) x
  sUnion_chain_mem := by
    intro D hD hchain; rcases D.eq_empty_or_nonempty with rfl | hne
    · rw [sUnion_empty]
      exact ⟨⊥, isERealAbstractConvex_bot _, fun _ hl ↦
        False.elim (not_lt_bot (hl (Classical.arbitrary X))), Set.empty_subset _⟩
    · classical
      let h : D → X → EReal := fun A ↦ erealEnvelope (realCoeSet (Subtype.val '' A.val))
      have hh1 : ∀ A : D, {l : L | ∀ x : X, (l.val x : EReal) < h A x} ⊆ A.val := fun A l hl ↦ by
        obtain ⟨gA, _, hg1, hg2⟩ := hD A.property
        have hle : h A ≤ gA := by
          rw [erealEnvelope_le_iff]; rintro _ ⟨_, ⟨_, hluA, rfl⟩, rfl⟩ x; exact hg2 hluA x
        exact hg1 fun x ↦ (hl x).trans_le (hle x)
      let S : Set L := ⋃₀ D
      let f : X → EReal := erealEnvelope (realCoeSet (Subtype.val '' S))
      refine ⟨f, isERealAbstractConvex_erealEnvelope (realCoeSet_mono (by
        rintro _ ⟨l, _, rfl⟩; exact l.property)), ?_, fun l hl x ↦
          le_erealEnvelope_apply (U := realCoeSet (Subtype.val '' S))
            ⟨l.val, ⟨l, hl, rfl⟩, rfl⟩ x⟩
      intro u hu; by_contra huS
      let K : D → Set X := fun A ↦ {x : X | h A x ≤ (u.val x : EReal)}
      have hK_ne : ∀ A : D, (K A).Nonempty := fun A ↦ by
        by_contra hKempty; rw [Set.not_nonempty_iff_eq_empty] at hKempty
        have hlt : ∀ x : X, (u.val x : EReal) < h A x := fun x ↦ by
          by_contra hle; have : x ∈ K A := le_of_not_gt hle; rw [hKempty] at this; exact this
        exact huS (Set.mem_sUnion.mpr ⟨A.val, A.property, hh1 A hlt⟩)
      have hK_eq : ∀ A : D, K A = ⋂ (v : L) (_ : v ∈ A.val), {x : X | v.val x ≤ u.val x} := by
        intro A; ext x
        simp only [K, h, mem_ofPred_eq, mem_iInter, erealEnvelope_apply, iSup₂_le_iff]
        refine ⟨fun hx v hvA ↦ EReal.coe_le_coe_iff.mp
          (hx (fun y ↦ (v.val y : EReal)) ⟨v.val, ⟨v, hvA, rfl⟩, rfl⟩), ?_⟩
        rintro hx _ ⟨_, ⟨lv, hlvA, rfl⟩, rfl⟩; exact EReal.coe_le_coe (hx lv hlvA)
      have hK_closed : ∀ A : D, IsClosed (K A) := fun A ↦ by
        rw [hK_eq A]
        exact isClosed_biInter fun v _ ↦ isClosed_le (hL v.val v.property) (hL u.val u.property)
      have hK_dir : Directed (· ⊇ ·) K := fun A B ↦ by
        rcases hchain.total A.property B.property with hAB | hBA
        · exact ⟨B, fun x hxB ↦ (erealEnvelope_mono (realCoeSet_mono (image_mono hAB)) x).trans hxB,
            Subset.rfl⟩
        · exact ⟨A, Subset.rfl,
            fun x hxA ↦ (erealEnvelope_mono (realCoeSet_mono (image_mono hBA)) x).trans hxA⟩
      have : Nonempty D := hne.to_subtype
      obtain ⟨x₀, hx₀⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        K hK_dir hK_ne (fun A ↦ (hK_closed A).isCompact) hK_closed
      have hf_le : f x₀ ≤ (u.val x₀ : EReal) := by
        dsimp only [f]; rw [erealEnvelope_apply, iSup₂_le_iff]
        rintro _ ⟨_, ⟨lv, hlvS, rfl⟩, rfl⟩
        obtain ⟨A, hAD, hlvA⟩ := Set.mem_sUnion.mp hlvS
        exact (le_erealEnvelope_apply (U := realCoeSet (Subtype.val '' A))
          ⟨lv.val, ⟨lv, hlvA, rfl⟩, rfl⟩ x₀).trans (Set.mem_iInter.mp hx₀ ⟨A, hAD⟩)
      exact (not_le_of_gt (hu x₀)) hf_le

@[simp] theorem convexityExtensionConvexStructure_sets {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] (L : Set (X → ℝ)) (hL : ∀ l ∈ L, Continuous l) :
    (convexityExtensionConvexStructure L hL).sets = convexityExtensionOn L := rfl

end CompactExtension

section NoncompactCounterexamples

/-- Piecewise linear `2`-Lipschitz bump functions `1 - 2 * max 0 (min 1 (x - n))` on `ℝ`
used for the bounded uniformly continuous noncompact convexity-extension counterexample. -/
def noncompactTentFn (n : ℕ) (x : ℝ) : ℝ := 1 - 2 * max 0 (min 1 (x - (n : ℝ)))

theorem noncompactTentFn_def (n : ℕ) (x : ℝ) :
    noncompactTentFn n x = 1 - 2 * max 0 (min 1 (x - (n : ℝ))) := rfl

/-- Continuity of `Convex.noncompactTentFn`. -/
theorem continuous_noncompactTentFn (n : ℕ) : Continuous (noncompactTentFn n) := by
  unfold noncompactTentFn; fun_prop

/-- Every `Convex.noncompactTentFn n` is bounded in `[-1, 1]`. -/
theorem abs_noncompactTentFn_le_one (n : ℕ) (x : ℝ) : |noncompactTentFn n x| ≤ 1 := by
  have h0 : 0 ≤ max 0 (min 1 (x - (n : ℝ))) := le_max_left _ _
  have h1 : max 0 (min 1 (x - (n : ℝ))) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  unfold noncompactTentFn; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Monotonicity of `Convex.noncompactTentFn` in `n : ℕ`. -/
theorem noncompactTentFn_mono {k N : ℕ} (hkN : k ≤ N) (x : ℝ) :
    noncompactTentFn k x ≤ noncompactTentFn N x := by
  have hsub : x - (N : ℝ) ≤ x - (k : ℝ) := by
    have : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hkN; linarith
  have hmax : max 0 (min 1 (x - (N : ℝ))) ≤ max 0 (min 1 (x - (k : ℝ))) :=
    max_le_max_left 0 (min_le_min_left 1 hsub)
  unfold noncompactTentFn; linarith

theorem noncompactTentFn_eq_one_of_le {n : ℕ} {x : ℝ} (hx : x ≤ (n : ℝ)) :
    noncompactTentFn n x = 1 := by
  have hmin : min 1 (x - (n : ℝ)) ≤ 0 := min_le_of_right_le (by linarith)
  simp [noncompactTentFn, max_eq_left hmin]

theorem noncompactTentFn_eq_neg_one_of_succ_le {n : ℕ} {x : ℝ} (hx : (n : ℝ) + 1 ≤ x) :
    noncompactTentFn n x = -1 := by
  have hmin : min 1 (x - (n : ℝ)) = 1 := min_eq_left (by linarith)
  simp [noncompactTentFn, hmin]; norm_num

/-- The bounded uniformly continuous family `{0} ∪ {noncompactTentFn n | n : ℕ}` on `ℝ`. -/
def noncompactLipFamily : Set (ℝ → ℝ) := {fun _ ↦ 0} ∪ Set.range noncompactTentFn

/-- Every member of `Convex.noncompactLipFamily` is continuous on `ℝ`. -/
theorem continuous_noncompactLipFamily : ∀ l ∈ noncompactLipFamily, Continuous l := by
  rintro l (rfl | ⟨n, rfl⟩) <;> [exact continuous_const; exact continuous_noncompactTentFn n]

/-- Every member of `Convex.noncompactLipFamily` is uniformly bounded by `1` on `ℝ`. -/
theorem abs_noncompactLipFamily_le_one : ∀ l ∈ noncompactLipFamily, ∀ x : ℝ, |l x| ≤ 1 := by
  rintro l (rfl | ⟨n, rfl⟩) x <;> [norm_num; exact abs_noncompactTentFn_le_one n x]

/-- For each `N : ℕ`, the `noncompactLipFamily`-support set of `noncompactTentFn N` is
precisely `{noncompactTentFn k | k ≤ N}`. -/
theorem erealRealSupp_noncompactLipFamily_tentFn (N : ℕ) :
    erealRealSupp noncompactLipFamily (fun x ↦ (noncompactTentFn N x : EReal)) =
      {l : ℝ → ℝ | ∃ k ≤ N, l = noncompactTentFn k} := by
  ext l; simp only [mem_erealRealSupp_iff, noncompactLipFamily, mem_union, mem_singleton_iff,
    mem_range, mem_ofPred_eq]
  constructor
  · rintro ⟨rfl | ⟨k, rfl⟩, hle⟩
    · have h0 := EReal.coe_le_coe_iff.mp (hle ((N : ℝ) + 1))
      rw [noncompactTentFn_eq_neg_one_of_succ_le le_rfl] at h0; exfalso; linarith
    · by_cases hkN : k ≤ N
      · exact ⟨k, hkN, rfl⟩
      · have hk1 : (N : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast lt_of_not_ge hkN
        have hkm := EReal.coe_le_coe_iff.mp (hle (k : ℝ))
        rw [noncompactTentFn_eq_one_of_le le_rfl, noncompactTentFn_eq_neg_one_of_succ_le hk1] at hkm
        exfalso; linarith
  · rintro ⟨k, hkN, rfl⟩
    exact ⟨Or.inr ⟨k, rfl⟩, fun x ↦ EReal.coe_le_coe (noncompactTentFn_mono hkN x)⟩

/-- The chain `{erealRealSupp noncompactLipFamily (noncompactTentFn N) | N : ℕ}` has union
`Set.range noncompactTentFn`, which is not in `Convex.convexityExtension noncompactLipFamily`. -/
theorem notMem_convexityExtension_range_noncompactTentFn :
    Set.range noncompactTentFn ∉ convexityExtension noncompactLipFamily := by
  rw [mem_convexityExtension_iff_exists_arbitrary]; rintro ⟨f, h1, h2⟩
  have hu_mem : (fun _ : ℝ ↦ (0 : ℝ)) ∈ erealRealStrictSupp noncompactLipFamily f := by
    refine ⟨Or.inl rfl, fun x ↦ ?_⟩; obtain ⟨n, hxn⟩ := exists_nat_ge x
    calc ((0 : ℝ) : EReal) < ((1 : ℝ) : EReal) := EReal.coe_lt_coe zero_lt_one
      _ = (noncompactTentFn n x : EReal) := by rw [noncompactTentFn_eq_one_of_le hxn]
      _ ≤ f x := (h2 ⟨n, rfl⟩).2 x
  obtain ⟨n, hn⟩ := h1 hu_mem
  have h0 := congrFun hn 0; rw [noncompactTentFn_eq_one_of_le (Nat.cast_nonneg n)] at h0; linarith

/-- Without compactness of `X`, `Convex.convexityExtensionOn noncompactLipFamily` is not a
`ConvexStructure`, even though every function in `noncompactLipFamily` is continuous and bounded. -/
theorem not_exists_convexStructure_convexityExtensionOn_noncompactLipFamily :
    ¬ ∃ C : ConvexStructure noncompactLipFamily,
      C.sets = convexityExtensionOn noncompactLipFamily := by
  rintro ⟨C, hC⟩
  let A : ℕ → Set noncompactLipFamily := fun N ↦
    {l : noncompactLipFamily | ∀ x : ℝ, (l.val x : EReal) ≤ (noncompactTentFn N x : EReal)}
  have hA_mem : ∀ N : ℕ, A N ∈ C.sets := fun N ↦ by
    rw [hC]; exact (mem_convexityExtensionOn_iff_exists_arbitrary).mpr
      ⟨fun x ↦ (noncompactTentFn N x : EReal), fun _ hl x ↦ (hl x).le, Subset.rfl⟩
  have hA_mono : Monotone A := fun m n hmn l hl x ↦
    (hl x).trans (EReal.coe_le_coe (noncompactTentFn_mono hmn x))
  have hU_mem : (⋃ N : ℕ, A N) ∈ convexityExtensionOn noncompactLipFamily := by
    rw [← hC, ← sUnion_range]
    exact C.sUnion_chain_mem (Set.range_subset_iff.mpr hA_mem) hA_mono.isChain_range
  rw [mem_convexityExtensionOn_iff_convexityExtension] at hU_mem
  have himg : Subtype.val '' (⋃ N : ℕ, A N) = Set.range noncompactTentFn := by
    ext l; simp only [mem_image, mem_iUnion, mem_ofPred_eq, Subtype.exists, exists_and_right,
      exists_eq_right, mem_range, A]
    constructor
    · rintro ⟨hl, N, hle⟩
      have hsupp : l ∈ erealRealSupp noncompactLipFamily (fun x ↦ (noncompactTentFn N x : EReal)) :=
        ⟨hl, hle⟩
      rw [erealRealSupp_noncompactLipFamily_tentFn] at hsupp
      obtain ⟨k, -, rfl⟩ := hsupp; exact ⟨k, rfl⟩
    · rintro ⟨N, rfl⟩; exact ⟨Or.inr ⟨N, rfl⟩, N, fun _ ↦ le_rfl⟩
  rw [himg] at hU_mem; exact notMem_convexityExtension_range_noncompactTentFn hU_mem

/-- The classical family of affine functions `x ↦ a * x + b` on `ℝ`. -/
def classicalAffine : Set (ℝ → ℝ) := {l : ℝ → ℝ | ∃ a b : ℝ, l = fun x ↦ a * x + b}

/-- Hinged exponential function on `ℝ`, agreeing with `Real.exp` on `[-n, ∞)` and extending
linearly along the tangent line at `-n` on `(-∞, -n]`. -/
noncomputable def hingedExp (n : ℕ) (x : ℝ) : ℝ :=
  if x ≤ -(n : ℝ) then Real.exp (-(n : ℝ)) * (1 + x + n) else Real.exp x

private lemma exp_tangent_le_hingedExp (n : ℕ) {t : ℝ} (ht : -(n : ℝ) ≤ t) (x : ℝ) :
    Real.exp t * (1 + x - t) ≤ hingedExp n x := by
  unfold hingedExp; split_ifs with hx
  · let u : ℝ := -(n : ℝ) - x; let s : ℝ := t + (n : ℝ)
    have hu : 0 ≤ u := by dsimp only [u]; linarith
    have hs : 0 ≤ s := by dsimp only [s]; linarith
    have h1 : 1 + x - t = 1 - u - s := by dsimp only [u, s]; ring
    have h2 : 1 + x + (n : ℝ) = 1 - u := by dsimp only [u]; ring
    have hts : t = -(n : ℝ) + s := by dsimp only [s]; ring
    rw [h1, h2, hts, Real.exp_add, mul_assoc, mul_le_mul_iff_right₀ (Real.exp_pos _)]
    have hneg : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
    have hmul : Real.exp s * (1 - s) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hneg (Real.exp_pos s).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    have hdiff : 0 ≤ (Real.exp s - 1) * u := mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hs)) hu
    nlinarith
  · have h := Real.add_one_le_exp (x - t)
    have hmul := mul_le_mul_of_nonneg_left (show 1 + x - t ≤ Real.exp (x - t) by linarith)
      (Real.exp_pos t).le
    rwa [← Real.exp_add, add_sub_cancel] at hmul

/-- Each `Convex.hingedExp n` is directly `Convex.classicalAffine`-convex. -/
theorem isDirectAbstractConvex_classicalAffine_hingedExp (n : ℕ) :
    IsDirectAbstractConvex classicalAffine (hingedExp n) := by
  let U : Set (ℝ → ℝ) := {l : ℝ → ℝ | ∃ t : ℝ, -(n : ℝ) ≤ t ∧ l = fun x ↦ Real.exp t * (1 + x - t)}
  refine ⟨U, fun _ ⟨t, _, ht⟩ ↦ ⟨Real.exp t, Real.exp t * (1 - t), by subst ht; ext y; ring⟩,
    fun x ↦ ⟨?_, fun b hb ↦ ?_⟩⟩
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact exp_tangent_le_hingedExp n ht x
  · by_cases hx : x ≤ -(n : ℝ)
    · simpa [hingedExp, hx, sub_neg_eq_add] using hb ⟨_, ⟨-(n : ℝ), le_rfl, rfl⟩, rfl⟩
    · simpa [hingedExp, hx] using hb ⟨_, ⟨x, (lt_of_not_ge hx).le, rfl⟩, rfl⟩

/-- `Convex.hingedExp` is monotone in `n : ℕ`. -/
theorem hingedExp_mono_nat {m n : ℕ} (hmn : m ≤ n) : hingedExp m ≤ hingedExp n := by
  intro x; have hnm : -(n : ℝ) ≤ -(m : ℝ) := by
    have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn; linarith
  unfold hingedExp; split_ifs with hx₁ hx₂
  · simpa [hingedExp, hx₂, sub_neg_eq_add] using exp_tangent_le_hingedExp n hnm x
  · simpa [hingedExp, hx₂, sub_neg_eq_add] using exp_tangent_le_hingedExp n hnm x
  · exfalso; linarith
  · exact le_rfl

/-- The union of the increasing chain of support sets of `Convex.hingedExp n` inside
`Convex.classicalAffine` does not belong to `Convex.convexityExtension classicalAffine`. -/
theorem notMem_convexityExtension_iUnion_hingedExp :
    (⋃ n : ℕ, erealRealSupp classicalAffine (fun x ↦ (hingedExp n x : EReal))) ∉
      convexityExtension classicalAffine := by
  rw [mem_convexityExtension_iff_exists_arbitrary]; rintro ⟨f, h1, h2⟩
  have h0_mem : (fun _ : ℝ ↦ (0 : ℝ)) ∈ erealRealStrictSupp classicalAffine f := by
    refine ⟨⟨0, 0, by ext; simp⟩, fun x ↦ ?_⟩; obtain ⟨n, hn⟩ := exists_nat_ge (-x)
    let l : ℝ → ℝ := fun y ↦ Real.exp x * (1 + y - x)
    have hl_supp : l ∈ erealRealSupp classicalAffine (fun y ↦ (hingedExp n y : EReal)) :=
      ⟨⟨Real.exp x, Real.exp x * (1 - x), by ext y; ring⟩,
        fun y ↦ EReal.coe_le_coe (exp_tangent_le_hingedExp n (by linarith) y)⟩
    calc ((0 : ℝ) : EReal) < (Real.exp x : EReal) := EReal.coe_lt_coe (Real.exp_pos x)
      _ = (l x : EReal) := by simp [l]
      _ ≤ f x := (h2 (mem_iUnion.mpr ⟨n, hl_supp⟩)).2 x
  obtain ⟨n, hn⟩ := mem_iUnion.mp (h1 h0_mem)
  have hle := EReal.coe_le_coe_iff.mp (hn.2 (-(n : ℝ) - 2))
  have hexp : hingedExp n (-(n : ℝ) - 2) = -Real.exp (-(n : ℝ)) := by
    have hx : -(n : ℝ) - 2 ≤ -(n : ℝ) := by linarith
    simp [hingedExp, hx]; ring
  rw [hexp] at hle; linarith [Real.exp_pos (-(n : ℝ))]

end NoncompactCounterexamples

end ConvexityExtension

end Convex
