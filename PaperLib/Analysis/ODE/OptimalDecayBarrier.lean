module

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.GlobalRay
public import PaperLib.Data.EReal.Lattice

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Superlevel Control Barrier Functions, Input-to-State Safety, and Optimal-Decay Verification

Reusable control-theoretic foundation infrastructure for scalar superlevel Control Barrier
Functions (CBFs), Input-to-State Safety (ISSf), Input-to-State Safety Control Barrier Functions
(ISSf-CBFs), and Optimal-Decay Control Barrier Functions (OD-CBFs) for control-affine and
disturbed control-affine ODEs in real normed and Banach spaces:

1. **Restricted-domain class $\mathcal{K}$ and extended class $\mathcal{K}$ comparison functions**:
   `ODE.classKInterval`, `ODE.IsClassKOn`, `ODE.isClassKOn_top_iff_isClassK`,
   `ODE.IsExtendedClassKOn`, `ODE.barrierLowerRadius`, `ODE.barrierUpperRadius`,
   `ODE.superlevelSafeSet`, `ODE.superlevelZeroSet`, `ODE.superlevelThickening`,
   `ODE.barrierDomain`, `ODE.barrierClassKDomain`, `ODE.extendedClassKNegInv`,
   `ODE.iSup_extendedClassKNegInv_eq_barrierLowerRadius`, and
   `ODE.isClassKOn_extendedClassKNegInv_sq`.
2. **Lie derivatives, forward ODE solutions, and barrier verification**:
   `ODE.lieDeriv`, `ODE.lieDerivMap`, `ODE.disturbedControlAffine`,
   `ODE.IsForwardODESolutionOn`, `ODE.IsForwardODESolutionIciOn`, `ODE.IsCBFOn`,
   `ODE.IsISSfOn`, `ODE.IsISSfCBFOn`, `ODE.IsODCBFWithOn`, `ODE.IsODCBFOn`,
   `ODE.IsDisturbanceMatchedOn`, `EReal`-supremum and kernel verification equivalences,
   CBF vs. ISSf-CBF separation, and regular-value criteria.

## Main declarations

- `ODE.classKInterval`, `ODE.IsClassKOn`, `ODE.isClassKOn_top_iff_isClassK`,
  `ODE.IsExtendedClassKOn`, `ODE.barrierLowerRadius`, `ODE.barrierUpperRadius`,
  `ODE.superlevelSafeSet`, `ODE.superlevelZeroSet`, `ODE.superlevelThickening`,
  `ODE.barrierDomain`, `ODE.barrierClassKDomain`, `ODE.extendedClassKLowerSup`,
  `ODE.extendedClassKNegInv`, `ODE.isClassKOn_extendedClassKNegInv`,
  `ODE.iSup_extendedClassKNegInv_eq_barrierLowerRadius`,
  `ODE.isClassKOn_extendedClassKNegInv_sq`:
  restricted comparison functions, barrier domains, lower inverse, and quadratic rescaling.
- `ODE.lieDeriv`, `ODE.lieDerivMap`, `ODE.disturbedControlAffine`,
  `ODE.lieDeriv_disturbedControlAffine`, `ODE.IsForwardODESolutionOn`,
  `ODE.IsForwardODESolutionIciOn`, `ODE.IsCBFOn`, `ODE.IsISSfOn`, `ODE.IsISSfCBFOn`,
  `ODE.IsODCBFWithOn`, `ODE.IsODCBFOn`, `ODE.IsDisturbanceMatchedOn`: control-affine Lie
  derivatives, forward solution predicates, and barrier definitions.
- `ODE.isCBFOn_iff_iSup_gt`, `ODE.isISSfCBFOn_iff_iSup_gt`, `ODE.isODCBFWithOn_iff_iSup_gt`,
  `ODE.isCBFOn_iff_lieDerivMap_eq_zero`, `ODE.isISSfCBFOn_iff_lieDerivMap_eq_zero`,
  `ODE.isODCBFWithOn_iff_nonpos_and_lieDerivMap_eq_zero`,
  `ODE.isODCBFOn_iff_nonpos_and_lieDerivMap_eq_zero`, `ODE.isCBFOn_of_isISSfCBFOn`,
  `ODE.isISSfCBFOn_of_isCBFOn_of_fderiv_eq_zero`, `ODE.exists_isCBFOn_not_isISSfCBFOn`,
  `ODE.isODCBFWithOn_of_isCBFOn`, `ODE.isODCBFOn_of_isCBFOn`,
  `ODE.isODCBFOn_of_lieDerivMap_ne_zero`, `ODE.fderiv_ne_zero_of_isODCBFWithOn`,
  `ODE.fderiv_ne_zero_of_isODCBFOn`, `ODE.isODCBFWithOn_of_surjective_and_fderiv_ne_zero`:
  verification equivalences, hierarchy bridges, strict separation, and regular-value criteria.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped NNReal RealInnerProductSpace

namespace ODE

/-! ## 1. Restricted-Domain Comparison Functions, Barrier Domains, and Inverse Rescaling -/

section ComparisonAndDomains

/-- Half-open nonnegative interval `[0, a)` in `ℝ` parameterized by `a : EReal`. -/
def classKInterval (a : EReal) : Set ℝ := {r : ℝ | 0 ≤ r ∧ (r : EReal) < a}

theorem classKInterval_def (a : EReal) :
    classKInterval a = {r : ℝ | 0 ≤ r ∧ (r : EReal) < a} := rfl

@[simp, grind =] theorem mem_classKInterval_iff {a : EReal} {r : ℝ} :
    r ∈ classKInterval a ↔ 0 ≤ r ∧ (r : EReal) < a := Iff.rfl

/-- `0` belongs to `ODE.classKInterval a` whenever `0 < a`. -/
theorem zero_mem_classKInterval {a : EReal} (ha : 0 < a) : (0 : ℝ) ∈ classKInterval a :=
  ⟨le_rfl, by simpa using ha⟩

/-- Equivalence characterizing `0 ∈ ODE.classKInterval a`. -/
@[grind =] theorem zero_mem_classKInterval_iff {a : EReal} :
    (0 : ℝ) ∈ classKInterval a ↔ 0 < a := by simp [mem_classKInterval_iff]

/-- At `a = ⊤`, `ODE.classKInterval ⊤` coincides with `Set.Ici 0`. -/
@[simp] theorem classKInterval_top : classKInterval ⊤ = Ici 0 := by ext r; simp [EReal.coe_lt_top]

/-- `ODE.classKInterval a` is convex for every `a : EReal`. -/
theorem convex_classKInterval (a : EReal) : Convex ℝ (classKInterval a) := by
  intro x hx y hy u v hu hv huv
  refine ⟨add_nonneg (mul_nonneg hu hx.1) (mul_nonneg hv hy.1), ?_⟩
  have hle : u * x + v * y ≤ max x y := by
    calc u * x + v * y
      _ ≤ u * max x y + v * max x y := add_le_add (mul_le_mul_of_nonneg_left (le_max_left x y) hu)
          (mul_le_mul_of_nonneg_left (le_max_right x y) hv)
      _ = max x y := by linear_combination (max x y) * huv
  have hmax : ((max x y : ℝ) : EReal) < a := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; exact hy.2
    · rw [max_eq_left h]; exact hx.2
  exact (EReal.coe_le_coe_iff.mpr hle).trans_lt hmax

/-- Restricted class-$\mathcal{K}$ predicate on `[0, a)`. -/
def IsClassKOn (γ : ℝ → ℝ) (a : EReal) : Prop :=
  0 < a ∧ ContinuousOn γ (classKInterval a) ∧ γ 0 = 0 ∧ StrictMonoOn γ (classKInterval a)

theorem isClassKOn_def (γ : ℝ → ℝ) (a : EReal) : IsClassKOn γ a =
    (0 < a ∧ ContinuousOn γ (classKInterval a) ∧ γ 0 = 0 ∧ StrictMonoOn γ (classKInterval a)) :=
  rfl

@[grind =] theorem isClassKOn_iff {γ : ℝ → ℝ} {a : EReal} : IsClassKOn γ a ↔
    0 < a ∧ ContinuousOn γ (classKInterval a) ∧ γ 0 = 0 ∧ StrictMonoOn γ (classKInterval a) :=
  Iff.rfl

/-- At `a = ⊤`, `ODE.IsClassKOn γ ⊤` is equivalent to `ODE.IsClassK γ`. -/
@[simp] theorem isClassKOn_top_iff_isClassK {γ : ℝ → ℝ} :
    IsClassKOn γ ⊤ ↔ IsClassK γ := by
  simp [isClassKOn_iff, EReal.zero_lt_top]

namespace IsClassKOn
variable {γ : ℝ → ℝ} {a : EReal}
theorem pos (h : IsClassKOn γ a) : 0 < a := h.1

theorem continuousOn (h : IsClassKOn γ a) : ContinuousOn γ (classKInterval a) := h.2.1

theorem map_zero (h : IsClassKOn γ a) : γ 0 = 0 := h.2.2.1

theorem strictMonoOn (h : IsClassKOn γ a) : StrictMonoOn γ (classKInterval a) := h.2.2.2

theorem monotoneOn (h : IsClassKOn γ a) : MonotoneOn γ (classKInterval a) :=
  h.strictMonoOn.monotoneOn

theorem nonneg (h : IsClassKOn γ a) {r : ℝ} (hr : r ∈ classKInterval a) : 0 ≤ γ r :=
  h.map_zero ▸ h.monotoneOn (zero_mem_classKInterval h.pos) hr hr.1

theorem pos_of_pos (h : IsClassKOn γ a) {r : ℝ} (hr : r ∈ classKInterval a) (hr0 : 0 < r) :
    0 < γ r := h.map_zero ▸ h.strictMonoOn (zero_mem_classKInterval h.pos) hr hr0

theorem lt_of_apply_lt (h : IsClassKOn γ a) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ classKInterval a) (hr₂ : r₂ ∈ classKInterval a) (hlt : γ r₁ < γ r₂) : r₁ < r₂ :=
  by_contra fun hle ↦ not_le_of_gt hlt (h.monotoneOn hr₂ hr₁ (not_lt.mp hle))

theorem le_of_apply_le (h : IsClassKOn γ a) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ classKInterval a) (hr₂ : r₂ ∈ classKInterval a) (hle : γ r₁ ≤ γ r₂) : r₁ ≤ r₂ :=
  by_contra fun hlt ↦ not_lt_of_ge hle (h.strictMonoOn hr₂ hr₁ (not_le.mp hlt))
end IsClassKOn

/-- Extended class-$\mathcal{K}$ predicate on a subset `I : Set ℝ` containing `0`. -/
def IsExtendedClassKOn (α : ℝ → ℝ) (I : Set ℝ) : Prop :=
  (0 : ℝ) ∈ I ∧ ContinuousOn α I ∧ α 0 = 0 ∧ StrictMonoOn α I

theorem isExtendedClassKOn_def (α : ℝ → ℝ) (I : Set ℝ) :
    IsExtendedClassKOn α I = ((0 : ℝ) ∈ I ∧ ContinuousOn α I ∧ α 0 = 0 ∧ StrictMonoOn α I) := rfl

@[simp, grind =] theorem isExtendedClassKOn_iff {α : ℝ → ℝ} {I : Set ℝ} :
    IsExtendedClassKOn α I ↔ (0 : ℝ) ∈ I ∧ ContinuousOn α I ∧ α 0 = 0 ∧ StrictMonoOn α I :=
  Iff.rfl

namespace IsExtendedClassKOn
variable {α : ℝ → ℝ} {I : Set ℝ}
theorem zero_mem (h : IsExtendedClassKOn α I) : (0 : ℝ) ∈ I := h.1

theorem continuousOn (h : IsExtendedClassKOn α I) : ContinuousOn α I := h.2.1

theorem map_zero (h : IsExtendedClassKOn α I) : α 0 = 0 := h.2.2.1

theorem strictMonoOn (h : IsExtendedClassKOn α I) : StrictMonoOn α I := h.2.2.2

theorem monotoneOn (h : IsExtendedClassKOn α I) : MonotoneOn α I := h.strictMonoOn.monotoneOn

theorem nonpos_of_nonpos (h : IsExtendedClassKOn α I) {r : ℝ} (hr : r ∈ I) (hr0 : r ≤ 0) :
    α r ≤ 0 := h.map_zero ▸ h.monotoneOn hr h.zero_mem hr0

theorem neg_of_neg (h : IsExtendedClassKOn α I) {r : ℝ} (hr : r ∈ I) (hr0 : r < 0) : α r < 0 :=
  h.map_zero ▸ h.strictMonoOn hr h.zero_mem hr0

theorem nonneg_of_nonneg (h : IsExtendedClassKOn α I) {r : ℝ} (hr : r ∈ I) (hr0 : 0 ≤ r) :
    0 ≤ α r := h.map_zero ▸ h.monotoneOn h.zero_mem hr hr0

theorem pos_of_pos (h : IsExtendedClassKOn α I) {r : ℝ} (hr : r ∈ I) (hr0 : 0 < r) : 0 < α r :=
  h.map_zero ▸ h.strictMonoOn h.zero_mem hr hr0

theorem lt_of_apply_lt (h : IsExtendedClassKOn α I) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ I) (hr₂ : r₂ ∈ I) (hlt : α r₁ < α r₂) : r₁ < r₂ :=
  by_contra fun hle ↦ not_le_of_gt hlt (h.monotoneOn hr₂ hr₁ (not_lt.mp hle))

theorem le_of_apply_le (h : IsExtendedClassKOn α I) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ I) (hr₂ : r₂ ∈ I) (hle : α r₁ ≤ α r₂) : r₁ ≤ r₂ :=
  by_contra fun hlt ↦ not_lt_of_ge hle (h.strictMonoOn hr₂ hr₁ (not_le.mp hlt))

theorem mono {J : Set ℝ} (h : IsExtendedClassKOn α I) (h0 : (0 : ℝ) ∈ J) (hJI : J ⊆ I) :
    IsExtendedClassKOn α J := ⟨h0, h.continuousOn.mono hJI, h.map_zero, h.strictMonoOn.mono hJI⟩
end IsExtendedClassKOn

section BarrierDomains

variable {E : Type*}

/-- Lower barrier radius `b = -inf_{x : E} h x` in `EReal`. -/
noncomputable def barrierLowerRadius (h : E → ℝ) : EReal := -⨅ x : E, (h x : EReal)

theorem barrierLowerRadius_def (h : E → ℝ) : barrierLowerRadius h = -⨅ x : E, (h x : EReal) := rfl

/-- Upper barrier radius `sup_{x : E} h x` in `EReal`. -/
noncomputable def barrierUpperRadius (h : E → ℝ) : EReal := ⨆ x : E, (h x : EReal)

theorem barrierUpperRadius_def (h : E → ℝ) : barrierUpperRadius h = ⨆ x : E, (h x : EReal) := rfl

/-- Superlevel safe set `{x | 0 ≤ h x}` of a scalar barrier candidate `h : E → ℝ`. -/
def superlevelSafeSet (h : E → ℝ) : Set E := {x | 0 ≤ h x}

theorem superlevelSafeSet_def (h : E → ℝ) : superlevelSafeSet h = {x | 0 ≤ h x} := rfl

@[simp, grind =] theorem mem_superlevelSafeSet_iff {h : E → ℝ} {x : E} :
    x ∈ superlevelSafeSet h ↔ 0 ≤ h x := Iff.rfl

/-- Zero level set `{x | h x = 0}` of a scalar barrier candidate `h : E → ℝ`. -/
def superlevelZeroSet (h : E → ℝ) : Set E := {x | h x = 0}

theorem superlevelZeroSet_def (h : E → ℝ) : superlevelZeroSet h = {x | h x = 0} := rfl

@[simp, grind =] theorem mem_superlevelZeroSet_iff {h : E → ℝ} {x : E} :
    x ∈ superlevelZeroSet h ↔ h x = 0 := Iff.rfl

/-- `r`-thickened superlevel set `{x | 0 ≤ h x + r}` of `h : E → ℝ`. -/
def superlevelThickening (h : E → ℝ) (r : ℝ) : Set E := {x | 0 ≤ h x + r}

theorem superlevelThickening_def (h : E → ℝ) (r : ℝ) :
    superlevelThickening h r = {x | 0 ≤ h x + r} := rfl

@[simp, grind =] theorem mem_superlevelThickening_iff {h : E → ℝ} {r : ℝ} {x : E} :
    x ∈ superlevelThickening h r ↔ 0 ≤ h x + r := Iff.rfl

@[simp] theorem superlevelThickening_zero (h : E → ℝ) :
    superlevelThickening h 0 = superlevelSafeSet h := by ext x; simp

/-- Strict sub-infimum barrier domain `{x : E | -barrierLowerRadius h < (h x : EReal)}`. -/
def barrierDomain (h : E → ℝ) : Set E := {x : E | -barrierLowerRadius h < (h x : EReal)}

theorem barrierDomain_def (h : E → ℝ) :
    barrierDomain h = {x : E | -barrierLowerRadius h < (h x : EReal)} := rfl

@[simp, grind =] theorem mem_barrierDomain_iff {h : E → ℝ} {x : E} :
    x ∈ barrierDomain h ↔ -barrierLowerRadius h < (h x : EReal) := Iff.rfl

/-- When `h` is continuous, `ODE.barrierDomain h` is open. -/
theorem isOpen_barrierDomain [TopologicalSpace E] {h : E → ℝ} (hh : Continuous h) :
    IsOpen (barrierDomain h) := by
  have heq : barrierDomain h = {x : E | -barrierLowerRadius h < (h x : EReal)} := rfl
  rw [heq]; generalize -barrierLowerRadius h = c
  induction c with
  | bot =>
    have : {x : E | (⊥ : EReal) < (h x : EReal)} = univ := by ext x; simp [EReal.bot_lt_coe]
    rw [this]; exact isOpen_univ
  | coe r =>
    have : {x : E | (r : EReal) < (h x : EReal)} = h ⁻¹' Ioi r := by
      ext x; simp [EReal.coe_lt_coe_iff]
    rw [this]; exact isOpen_Ioi.preimage hh
  | top =>
    have : {x : E | (⊤ : EReal) < (h x : EReal)} = ∅ := by ext x; simp
    rw [this]; exact isOpen_empty

/-- When `0 < barrierLowerRadius h`, `ODE.superlevelSafeSet h` is contained in
`ODE.barrierDomain h`. -/
theorem superlevelSafeSet_subset_barrierDomain {h : E → ℝ} (hb : 0 < barrierLowerRadius h) :
    superlevelSafeSet h ⊆ barrierDomain h := fun x hx ↦ by
  rw [mem_barrierDomain_iff, barrierLowerRadius_def, neg_neg]
  exact (EReal.neg_pos.mp hb).trans_le (EReal.coe_le_coe_iff.mpr hx)

/-- Canonical domain `{r : ℝ | -b < r ∧ (r < sup h ∨ ∃ x, h x = r)}` for extended
class-$\mathcal{K}$ functions associated with `h`. -/
def barrierClassKDomain (h : E → ℝ) : Set ℝ :=
  {r : ℝ | -barrierLowerRadius h < (r : EReal) ∧
    ((r : EReal) < barrierUpperRadius h ∨ ∃ x : E, h x = r)}

theorem barrierClassKDomain_def (h : E → ℝ) : barrierClassKDomain h =
    {r : ℝ | -barrierLowerRadius h < (r : EReal) ∧
      ((r : EReal) < barrierUpperRadius h ∨ ∃ x : E, h x = r)} := rfl

@[simp, grind =] theorem mem_barrierClassKDomain_iff {h : E → ℝ} {r : ℝ} :
    r ∈ barrierClassKDomain h ↔ -barrierLowerRadius h < (r : EReal) ∧
      ((r : EReal) < barrierUpperRadius h ∨ ∃ x : E, h x = r) := Iff.rfl

/-- Every point in `ODE.barrierDomain h` maps under `h` into `ODE.barrierClassKDomain h`. -/
theorem mem_barrierClassKDomain_of_mem_barrierDomain {h : E → ℝ} {x : E}
    (hx : x ∈ barrierDomain h) : h x ∈ barrierClassKDomain h := ⟨hx, Or.inr ⟨x, rfl⟩⟩

/-- `ODE.barrierClassKDomain h` is order-convex (`OrdConnected`). -/
theorem mem_barrierClassKDomain_of_mem_Icc {h : E → ℝ} {a b r : ℝ}
    (ha : a ∈ barrierClassKDomain h) (hb : b ∈ barrierClassKDomain h) (hr : r ∈ Icc a b) :
    r ∈ barrierClassKDomain h := by
  refine ⟨ha.1.trans_le (EReal.coe_le_coe_iff.mpr hr.1), ?_⟩
  rcases hr.2.eq_or_lt with rfl | hlt
  · exact hb.2
  · left; rcases hb.2 with hlt_sup | ⟨x, rfl⟩
    · exact (EReal.coe_lt_coe_iff.mpr hlt).trans hlt_sup
    · exact (EReal.coe_lt_coe_iff.mpr hlt).trans_le (le_iSup (fun y : E ↦ (h y : EReal)) x)

/-- `0 ∈ ODE.barrierClassKDomain h` if and only if `0 < barrierLowerRadius h` and
`ODE.superlevelSafeSet h` is nonempty. -/
theorem zero_mem_barrierClassKDomain_iff {h : E → ℝ} :
    (0 : ℝ) ∈ barrierClassKDomain h ↔
      0 < barrierLowerRadius h ∧ (superlevelSafeSet h).Nonempty := by
  rw [mem_barrierClassKDomain_iff, EReal.coe_zero, EReal.neg_lt_zero]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro (hpos | ⟨x, hx⟩)
    · obtain ⟨x, hx⟩ := lt_iSup_iff.mp hpos; exact ⟨x, (EReal.coe_lt_coe_iff.mp hx).le⟩
    · exact ⟨x, hx.symm.le⟩
  · rintro ⟨x, hx⟩
    rcases lt_or_eq_of_le (mem_superlevelSafeSet_iff.mp hx) with hpos | h0
    · exact Or.inl ((EReal.coe_lt_coe_iff.mpr hpos).trans_le
        (le_iSup (fun y : E ↦ (h y : EReal)) x))
    · exact Or.inr ⟨x, h0.symm⟩

/-- The identity function is an extended class-$\mathcal{K}$ function on `ODE.barrierClassKDomain h`
whenever `0 ∈ ODE.barrierClassKDomain h`. -/
theorem isExtendedClassKOn_id_barrierClassKDomain {h : E → ℝ}
    (h0 : (0 : ℝ) ∈ barrierClassKDomain h) : IsExtendedClassKOn id (barrierClassKDomain h) :=
  ⟨h0, continuousOn_id, rfl, fun _ _ _ _ hab ↦ hab⟩

private lemma zero_le_barrierUpperRadius_of_zero_mem {h : E → ℝ}
    (h0 : (0 : ℝ) ∈ barrierClassKDomain h) : (0 : EReal) ≤ barrierUpperRadius h :=
  h0.2.elim le_of_lt fun ⟨x, hx⟩ ↦ by
    rw [← EReal.coe_zero, ← hx]; exact le_iSup (fun y : E ↦ (h y : EReal)) x

private lemma mem_barrierClassKDomain_of_le_of_gt_neg_rad {h : E → ℝ} {r s : ℝ}
    (hr : r ∈ barrierClassKDomain h) (hsB : -barrierLowerRadius h < (s : EReal)) (hsr : s ≤ r) :
    s ∈ barrierClassKDomain h := by
  refine ⟨hsB, ?_⟩
  rcases hsr.eq_or_lt with rfl | hlt
  · exact hr.2
  · left; rcases hr.2 with hlt_sup | ⟨x, rfl⟩
    · exact (EReal.coe_lt_coe_iff.mpr hlt).trans hlt_sup
    · exact (EReal.coe_lt_coe_iff.mpr hlt).trans_le (le_iSup (fun y : E ↦ (h y : EReal)) x)

private lemma exists_neg_mem_barrierClassKDomain {h : E → ℝ}
    (h0 : (0 : ℝ) ∈ barrierClassKDomain h) : ∃ r ∈ barrierClassKDomain h, r < 0 := by
  obtain ⟨r, hrB, hr0⟩ := EReal.exists_between_coe_real h0.1
  exact ⟨r, ⟨hrB, Or.inl (hr0.trans_le (zero_le_barrierUpperRadius_of_zero_mem h0))⟩,
    EReal.coe_lt_coe_iff.mp (by simpa using hr0)⟩

/-- Supremum `-inf_{r ∈ I} α r` of `-α` over the negative branch of `I`. -/
noncomputable def extendedClassKLowerSup (α : ℝ → ℝ) (I : Set ℝ) : EReal :=
  -⨅ r : I, (α r.val : EReal)

theorem extendedClassKLowerSup_def (α : ℝ → ℝ) (I : Set ℝ) :
    extendedClassKLowerSup α I = -⨅ r : I, (α r.val : EReal) := rfl

/-- For any extended class-$\mathcal{K}$ function `α` on `ODE.barrierClassKDomain h`,
`ODE.extendedClassKLowerSup α (barrierClassKDomain h)` is strictly positive. -/
theorem pos_extendedClassKLowerSup {h : E → ℝ} {α : ℝ → ℝ}
    (hα : IsExtendedClassKOn α (barrierClassKDomain h)) :
    0 < extendedClassKLowerSup α (barrierClassKDomain h) := by
  obtain ⟨r, hr, hr0⟩ := exists_neg_mem_barrierClassKDomain hα.zero_mem
  exact EReal.neg_pos.mpr <|
    (iInf_le (fun s : barrierClassKDomain h ↦ (α s.val : EReal)) ⟨r, hr⟩).trans_lt
      (by simpa using EReal.coe_lt_coe_iff.mpr (hα.neg_of_neg hr hr0))

/-- Unique solvability of `α r = -y` on `barrierClassKDomain h ∩ Iic 0` for
`0 ≤ y < extendedClassKLowerSup α (barrierClassKDomain h)`. -/
theorem existsUnique_eq_neg_of_isExtendedClassKOn {h : E → ℝ} {α : ℝ → ℝ} {y : ℝ}
    (hα : IsExtendedClassKOn α (barrierClassKDomain h)) (hy0 : 0 ≤ y)
    (hy : (y : EReal) < extendedClassKLowerSup α (barrierClassKDomain h)) :
    ∃! r ∈ barrierClassKDomain h ∩ Iic 0, α r = -y := by
  rcases hy0.eq_or_lt with rfl | hypos
  · exact ⟨0, ⟨⟨hα.zero_mem, le_rfl⟩, by simp [hα.map_zero]⟩,
      fun r₁ hr₁ ↦ hα.strictMonoOn.injOn hr₁.1.1 hα.zero_mem (hr₁.2.trans (by simp [hα.map_zero]))⟩
  · have hinf : ⨅ s : barrierClassKDomain h, (α s.val : EReal) < (-y : EReal) := by
      rw [extendedClassKLowerSup_def, EReal.lt_neg_comm] at hy; simpa [EReal.coe_neg] using hy
    obtain ⟨⟨r₀, hr₀⟩, hlt⟩ := iInf_lt_iff.mp hinf
    have hαr₀ : α r₀ < -y := EReal.coe_lt_coe_iff.mp hlt
    have hr₀_neg : r₀ < 0 := by by_contra hge; linarith [hα.nonneg_of_nonneg hr₀ (not_lt.mp hge)]
    have hsub : Icc r₀ 0 ⊆ barrierClassKDomain h := fun t ht ↦
      mem_barrierClassKDomain_of_mem_Icc hr₀ hα.zero_mem ht
    obtain ⟨r, hrIcc, hαr⟩ := intermediate_value_Icc hr₀_neg.le
      (hα.continuousOn.mono hsub) ⟨hαr₀.le, by rw [hα.map_zero]; linarith⟩
    exact ⟨r, ⟨⟨hsub hrIcc, hrIcc.2⟩, hαr⟩,
      fun r₁ hr₁ ↦ hα.strictMonoOn.injOn hr₁.1.1 (hsub hrIcc) (hr₁.2.trans hαr.symm)⟩

/-- Negative-branch inverse `γ(y) = -r` for `r ∈ I ∩ Iic 0` solving `α r = -y`,
defaulting to `0`. -/
noncomputable def extendedClassKNegInv (α : ℝ → ℝ) (I : Set ℝ) (y : ℝ) : ℝ :=
  @dite ℝ (∃ r ∈ I ∩ Iic 0, α r = -y) (Classical.propDecidable _)
    (fun h ↦ -h.choose) (fun _ ↦ 0)

theorem extendedClassKNegInv_def (α : ℝ → ℝ) (I : Set ℝ) (y : ℝ) :
    extendedClassKNegInv α I y =
      @dite ℝ (∃ r ∈ I ∩ Iic 0, α r = -y) (Classical.propDecidable _)
        (fun h ↦ -h.choose) (fun _ ↦ 0) := rfl

/-- Evaluation of `ODE.extendedClassKNegInv` when `α r = -y` has a solution in `I ∩ Iic 0`. -/
theorem extendedClassKNegInv_eq_neg_of_eq {α : ℝ → ℝ} {I : Set ℝ} {r y : ℝ}
    (hmono : StrictMonoOn α I) (hr : r ∈ I ∩ Iic 0) (hαr : α r = -y) :
    extendedClassKNegInv α I y = -r := by
  classical
  rw [extendedClassKNegInv_def]
  split_ifs with hex
  · congr 1; exact hmono.injOn hex.choose_spec.1.1 hr.1 (hex.choose_spec.2.trans hαr.symm)
  · exact absurd ⟨r, hr, hαr⟩ hex

/-- `ODE.extendedClassKNegInv α I 0 = 0` whenever `0 ∈ I`, `α 0 = 0`, and `α` is strictly
increasing on `I`. -/
@[simp] theorem extendedClassKNegInv_zero {α : ℝ → ℝ} {I : Set ℝ}
    (h0 : (0 : ℝ) ∈ I) (hα0 : α 0 = 0) (hmono : StrictMonoOn α I) :
    extendedClassKNegInv α I 0 = 0 := by
  simpa using extendedClassKNegInv_eq_neg_of_eq hmono ⟨h0, le_rfl⟩ (by simp [hα0])

/-- Specification of `ODE.extendedClassKNegInv` on `ODE.barrierClassKDomain h` for
`0 ≤ y < extendedClassKLowerSup α (barrierClassKDomain h)`. -/
theorem extendedClassKNegInv_spec {h : E → ℝ} {α : ℝ → ℝ} {y : ℝ}
    (hα : IsExtendedClassKOn α (barrierClassKDomain h)) (hy0 : 0 ≤ y)
    (hy : (y : EReal) < extendedClassKLowerSup α (barrierClassKDomain h)) :
    -extendedClassKNegInv α (barrierClassKDomain h) y ∈ barrierClassKDomain h ∧
      0 ≤ extendedClassKNegInv α (barrierClassKDomain h) y ∧
      α (-extendedClassKNegInv α (barrierClassKDomain h) y) = -y := by
  obtain ⟨r, ⟨hr, hαr⟩, _⟩ := existsUnique_eq_neg_of_isExtendedClassKOn hα hy0 hy
  rw [extendedClassKNegInv_eq_neg_of_eq hα.strictMonoOn hr hαr, neg_neg]
  exact ⟨hr.1, neg_nonneg.mpr hr.2, hαr⟩

/-- `ODE.extendedClassKNegInv α (barrierClassKDomain h)` belongs to `ODE.IsClassKOn` on
`[0, extendedClassKLowerSup α (barrierClassKDomain h))`. -/
theorem isClassKOn_extendedClassKNegInv {h : E → ℝ} {α : ℝ → ℝ}
    (hα : IsExtendedClassKOn α (barrierClassKDomain h)) :
    IsClassKOn (extendedClassKNegInv α (barrierClassKDomain h))
      (extendedClassKLowerSup α (barrierClassKDomain h)) := by
  set a := extendedClassKLowerSup α (barrierClassKDomain h)
  set γ := extendedClassKNegInv α (barrierClassKDomain h)
  have ha_pos : 0 < a := pos_extendedClassKLowerSup hα
  have hmono : StrictMonoOn γ (classKInterval a) := fun y₁ hy₁ y₂ hy₂ hlt ↦ by
    have hs₁ := extendedClassKNegInv_spec hα hy₁.1 hy₁.2
    have hs₂ := extendedClassKNegInv_spec hα hy₂.1 hy₂.2
    linarith [hα.lt_of_apply_lt hs₂.1 hs₁.1 (by linarith [hs₁.2.2, hs₂.2.2])]
  refine ⟨ha_pos, fun y₀ hy₀ ↦ ?_,
    extendedClassKNegInv_zero hα.zero_mem hα.map_zero hα.strictMonoOn, hmono⟩
  obtain ⟨y₁, hy₀₁, hy₁a⟩ := EReal.exists_between_coe_real hy₀.2
  have hy₀_lt_y₁ : y₀ < y₁ := EReal.coe_lt_coe_iff.mp hy₀₁
  have hsub_y : Icc 0 y₁ ⊆ classKInterval a := fun y hy ↦
    ⟨hy.1, (EReal.coe_le_coe_iff.mpr hy.2).trans_lt hy₁a⟩
  have hnhds : Icc 0 y₁ ∈ 𝓝[classKInterval a] y₀ :=
    mem_of_superset (inter_mem_nhdsWithin (classKInterval a) (Iio_mem_nhds hy₀_lt_y₁))
      fun y hy ↦ ⟨hy.1.1, hy.2.le⟩
  have hs₁ := extendedClassKNegInv_spec hα (hy₀.1.trans hy₀_lt_y₁.le) hy₁a
  set r₁ : ℝ := -γ y₁
  have hsub_r : Icc r₁ 0 ⊆ barrierClassKDomain h := fun r hr ↦
    mem_barrierClassKDomain_of_mem_Icc hs₁.1 hα.zero_mem hr
  let φ : Icc r₁ 0 → Icc 0 y₁ := fun r ↦
    ⟨-α r.val, ⟨neg_nonneg.mpr (hα.nonpos_of_nonpos (hsub_r r.property) r.property.2), by
      have hle := hα.monotoneOn (hsub_r ⟨le_rfl, neg_nonpos.mpr hs₁.2.1⟩)
          (hsub_r r.property) r.property.1
      have hαr₁ : α r₁ = -y₁ := hs₁.2.2; linarith⟩⟩
  let ψ : Icc 0 y₁ → Icc r₁ 0 := fun y ↦
    ⟨-γ y.val, ⟨by
      have hle := hmono.monotoneOn (hsub_y y.property)
        (hsub_y ⟨hy₀.1.trans hy₀_lt_y₁.le, le_rfl⟩) y.property.2
      dsimp only [r₁]; linarith,
      neg_nonpos.mpr (extendedClassKNegInv_spec hα y.property.1 (hsub_y y.property).2).2.1⟩⟩
  let e : Icc r₁ 0 ≃ₜ Icc 0 y₁ :=
    @Continuous.homeoOfEquivCompactToT2 (Icc r₁ 0) (Icc 0 y₁) _ _
      (isCompact_iff_compactSpace.mp isCompact_Icc) _
      ⟨φ, ψ,
        fun r ↦ by
          ext; dsimp only [φ, ψ]
          have := extendedClassKNegInv_eq_neg_of_eq hα.strictMonoOn ⟨hsub_r r.property,
              r.property.2⟩
            (neg_neg (α r.val)).symm
          linarith,
        fun y ↦ by
          ext; dsimp only [φ, ψ]
          linarith [(extendedClassKNegInv_spec hα y.property.1 (hsub_y y.property).2).2.2]⟩
      (Continuous.subtype_mk
        ((hα.continuousOn.mono hsub_r).comp_continuous continuous_subtypeVal Subtype.prop).neg _)
  have hγ_Icc : ContinuousOn γ (Icc 0 y₁) := by
    have hdom : ContinuousOn (fun y : ℝ ↦ if hy : y ∈ Icc 0 y₁ then -(ψ ⟨y, hy⟩).val else γ y)
        (Icc 0 y₁) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hfun : (Icc 0 y₁).domRestrict (fun y : ℝ ↦ if hy : y ∈ Icc 0 y₁ then -(ψ ⟨y, hy⟩).val
          else γ y) = (fun z : Icc 0 y₁ ↦ -(e.symm z).val) := by
        ext z; dsimp only [Set.domRestrict]; rw [dite_eq_left z.property]; rfl
      rw [hfun]; exact continuous_subtypeVal.neg.comp e.symm.continuous
    exact hdom.congr fun y hy ↦ by dsimp only [ψ]; rw [dite_eq_left hy]; ring
  exact (hγ_Icc y₀ ⟨hy₀.1, hy₀_lt_y₁.le⟩).mono_of_mem_nhdsWithin hnhds

/-- The supremum of `ODE.extendedClassKNegInv α (barrierClassKDomain h)` over its domain equals
`ODE.barrierLowerRadius h`. -/
theorem iSup_extendedClassKNegInv_eq_barrierLowerRadius {h : E → ℝ} {α : ℝ → ℝ}
    (hα : IsExtendedClassKOn α (barrierClassKDomain h)) :
    ⨆ y : classKInterval (extendedClassKLowerSup α (barrierClassKDomain h)),
      (extendedClassKNegInv α (barrierClassKDomain h) y.val : EReal) = barrierLowerRadius h := by
  set a := extendedClassKLowerSup α (barrierClassKDomain h)
  set γ := extendedClassKNegInv α (barrierClassKDomain h)
  apply le_antisymm
  · refine iSup_le fun y ↦ ?_
    have hs := extendedClassKNegInv_spec hα y.property.1 y.property.2
    exact (EReal.neg_lt_neg_iff.mp (by rw [← EReal.coe_neg]; exact hs.1.1)).le
  · by_contra hnot
    have hlt : ⨆ y : classKInterval a, (γ y.val : EReal) < barrierLowerRadius h := lt_of_not_ge hnot
    have h0_le : (0 : EReal) ≤ ⨆ y : classKInterval a, (γ y.val : EReal) := by
      have hγ0 : (γ 0 : EReal) = 0 := by
        simp [γ, extendedClassKNegInv_zero hα.zero_mem hα.map_zero hα.strictMonoOn]
      simpa [hγ0] using le_iSup (fun y : classKInterval a ↦ (γ y.val : EReal))
        ⟨0, zero_mem_classKInterval (pos_extendedClassKLowerSup hα)⟩
    obtain ⟨c, hSc, hcB⟩ := EReal.exists_between_coe_real hlt
    have hc_pos : 0 < c := EReal.coe_lt_coe_iff.mp (by simpa using h0_le.trans_lt hSc)
    have hneg_c_B : -barrierLowerRadius h < ((-c : ℝ) : EReal) := by
      rw [EReal.coe_neg]; exact EReal.neg_lt_neg_iff.mpr hcB
    have hneg_c_mem : -c ∈ barrierClassKDomain h :=
      ⟨hneg_c_B, Or.inl ((EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le
        (zero_le_barrierUpperRadius_of_zero_mem hα.zero_mem))⟩
    obtain ⟨r', hBr', hr'c⟩ := EReal.exists_between_coe_real hneg_c_B
    have hr'_lt : r' < -c := EReal.coe_lt_coe_iff.mp hr'c
    have hr'_mem : r' ∈ barrierClassKDomain h :=
      mem_barrierClassKDomain_of_le_of_gt_neg_rad hneg_c_mem hBr' hr'_lt.le
    let y : ℝ := -α (-c)
    have hy0 : 0 < y := neg_pos.mpr (hα.neg_of_neg hneg_c_mem (by linarith))
    have hya : (y : EReal) < a := by
      have hinf : ⨅ s : barrierClassKDomain h, (α s.val : EReal) < (-y : EReal) :=
        (iInf_le (fun s : barrierClassKDomain h ↦ (α s.val : EReal)) ⟨r', hr'_mem⟩).trans_lt
          (EReal.coe_lt_coe_iff.mpr
            (by dsimp only [y]; linarith [hα.strictMonoOn hr'_mem hneg_c_mem hr'_lt]))
      dsimp only [a]; rw [extendedClassKLowerSup_def, EReal.lt_neg_comm]
      simpa [EReal.coe_neg] using hinf
    have hγy : γ y = c :=
      (extendedClassKNegInv_eq_neg_of_eq hα.strictMonoOn
        ⟨hneg_c_mem, neg_nonpos.mpr hc_pos.le⟩ (by dsimp only [y]; ring)).trans (neg_neg c)
    have hle : (c : EReal) ≤ ⨆ z : classKInterval a, (γ z.val : EReal) := by
      simpa only [hγy] using le_iSup (fun z : classKInterval a ↦
          (γ z.val : EReal)) ⟨y, ⟨hy0.le, hya⟩⟩
    exact not_le_of_gt hSc hle

/-- Quadratic rescaling `δ ↦ extendedClassKNegInv α (barrierClassKDomain h) (c * δ ^ 2)` (`0 < c`)
belongs to `ODE.IsClassKOn` on its maximal `EReal` interval `[0, a)` and saturates
`ODE.barrierLowerRadius h`. -/
theorem isClassKOn_extendedClassKNegInv_sq {h : E → ℝ} {α : ℝ → ℝ} {c : ℝ}
    (hα : IsExtendedClassKOn α (barrierClassKDomain h)) (hc : 0 < c) :
    let a : EReal := ⨆ δ : {δ : ℝ // 0 ≤ δ ∧
      ((c * δ ^ 2 : ℝ) : EReal) < extendedClassKLowerSup α (barrierClassKDomain h)},
      (δ.val : EReal)
    0 < a ∧
      IsClassKOn (fun δ ↦ extendedClassKNegInv α (barrierClassKDomain h) (c * δ ^ 2)) a ∧
      ⨆ r : classKInterval a,
        (extendedClassKNegInv α (barrierClassKDomain h) (c * r.val ^ 2) : EReal) =
        barrierLowerRadius h := by
  classical
  set a₀ := extendedClassKLowerSup α (barrierClassKDomain h)
  set γ₀ := extendedClassKNegInv α (barrierClassKDomain h)
  set P : ℝ → Prop := fun δ ↦ 0 ≤ δ ∧ ((c * δ ^ 2 : ℝ) : EReal) < a₀
  set a : EReal := ⨆ δ : {δ : ℝ // P δ}, (δ.val : EReal)
  let q : ℝ → ℝ := fun δ ↦ c * δ ^ 2
  have hγ₀_k : IsClassKOn γ₀ a₀ := isClassKOn_extendedClassKNegInv hα
  have hq_mono : StrictMonoOn q (Ici 0) := fun x hx y _ hxy ↦
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx two_ne_zero) hc
  have hlt_iff : ∀ δ : ℝ, 0 ≤ δ → ((δ : EReal) < a ↔ (q δ : EReal) < a₀) := fun δ hδ ↦ by
    constructor
    · intro hδa; obtain ⟨⟨δ', _, hδ'lt⟩, hlt⟩ := lt_iSup_iff.mp hδa
      exact (EReal.coe_lt_coe_iff.mpr (hq_mono hδ (hδ.trans (EReal.coe_lt_coe_iff.mp hlt).le)
        (EReal.coe_lt_coe_iff.mp hlt))).trans hδ'lt
    · intro hq_lt; obtain ⟨y₁, hy₁_gt, hy₁_lt⟩ := EReal.exists_between_coe_real hq_lt
      have hy₁_pos : 0 < y₁ :=
        (by dsimp only [q]; positivity : 0 ≤ q δ).trans_lt (EReal.coe_lt_coe_iff.mp hy₁_gt)
      let δ₁ : ℝ := Real.sqrt (y₁ / c)
      have hδ₁_pos : 0 < δ₁ := Real.sqrt_pos.mpr (by positivity)
      have hqδ₁ : q δ₁ = y₁ := by
        dsimp only [q, δ₁]; rw [Real.sq_sqrt (by positivity)]; field_simp [hc.ne']
      have hδ_lt : δ < δ₁ := by
        by_contra hge
        have hq_le := hq_mono.monotoneOn hδ₁_pos.le hδ (not_lt.mp hge)
        linarith [EReal.coe_lt_coe_iff.mp hy₁_gt]
      exact (EReal.coe_lt_coe_iff.mpr hδ_lt).trans_le
        (le_iSup (fun x : {δ : ℝ // P δ} ↦ (x.val : EReal))
          ⟨δ₁, hδ₁_pos.le, by simpa [P, q, hqδ₁] using hy₁_lt⟩)
  have ha_pos : 0 < a := by rw [← EReal.coe_zero, hlt_iff 0 le_rfl]; simpa [q] using hγ₀_k.pos
  have hmaps : MapsTo q (classKInterval a) (classKInterval a₀) := fun δ hδ ↦
    ⟨by dsimp only [q]; positivity, (hlt_iff δ hδ.1).mp hδ.2⟩
  have hq0 : γ₀ (q 0) = 0 := by
    have hq_zero : q 0 = 0 := by dsimp only [q]; ring
    rw [hq_zero, hγ₀_k.map_zero]
  refine ⟨ha_pos, ⟨ha_pos, hγ₀_k.continuousOn.comp (Continuous.continuousOn (by fun_prop)) hmaps,
    hq0, fun _ h₁ _ h₂ hlt ↦ hγ₀_k.strictMonoOn (hmaps h₁) (hmaps h₂) (hq_mono h₁.1 h₂.1 hlt)⟩,
    le_antisymm ?_ ?_⟩
  · refine iSup_le fun r ↦ ?_
    have hs := extendedClassKNegInv_spec hα (hmaps r.property).1 (hmaps r.property).2
    exact (EReal.neg_lt_neg_iff.mp (by rw [← EReal.coe_neg]; exact hs.1.1)).le
  · rw [← iSup_extendedClassKNegInv_eq_barrierLowerRadius hα]
    refine iSup_le fun y ↦ ?_
    let δ : ℝ := Real.sqrt (y.val / c)
    have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
    have hpos_arg : 0 ≤ y.val / c := div_nonneg y.property.1 hc.le
    have hqδ : q δ = y.val := by
      dsimp only [q, δ]; rw [Real.sq_sqrt hpos_arg]; field_simp [hc.ne']
    have heq : (γ₀ y.val : EReal) = (γ₀ (q δ) : EReal) := by rw [hqδ]
    rw [heq]; exact le_iSup (fun r : classKInterval a ↦ (γ₀ (q r.val) : EReal))
      ⟨δ, ⟨hδ0, (hlt_iff δ hδ0).mpr (by simpa [hqδ] using y.property.2)⟩⟩

end BarrierDomains
end ComparisonAndDomains

/-! ## 2. Lie Derivatives, Disturbed Control-Affine Systems, and Barrier Verification -/

section BarrierDefinitionsAndVerification

section LieDerivatives

variable {E U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Lie derivative `L_v h(x) = fderiv ℝ h x (v x)` of `h : E → ℝ` along `v : E → E`. -/
noncomputable def lieDeriv (v : E → E) (h : E → ℝ) (x : E) : ℝ := fderiv ℝ h x (v x)

theorem lieDeriv_def (v : E → E) (h : E → ℝ) (x : E) : lieDeriv v h x = fderiv ℝ h x (v x) := rfl

@[simp] theorem lieDeriv_apply (v : E → E) (h : E → ℝ) (x : E) :
    lieDeriv v h x = fderiv ℝ h x (v x) := rfl

/-- Lie-derivative operator `L_g h(x) = (fderiv ℝ h x).comp (g x) : U →L[ℝ] ℝ`. -/
noncomputable def lieDerivMap (g : E → (U →L[ℝ] E)) (h : E → ℝ) (x : E) : U →L[ℝ] ℝ :=
  (fderiv ℝ h x).comp (g x)

theorem lieDerivMap_def (g : E → (U →L[ℝ] E)) (h : E → ℝ) (x : E) :
    lieDerivMap g h x = (fderiv ℝ h x).comp (g x) := rfl

@[simp] theorem lieDerivMap_apply (g : E → (U →L[ℝ] E)) (h : E → ℝ) (x : E) :
    lieDerivMap g h x = (fderiv ℝ h x).comp (g x) := rfl

/-- Disturbed control-affine vector field `f x + g x u + w x d`. -/
def disturbedControlAffine (f : E → E) (g : E → (U →L[ℝ] E)) (w : E → (W →L[ℝ] E))
    (u : U) (d : W) (x : E) : E := f x + g x u + w x d

theorem disturbedControlAffine_def (f : E → E) (g : E → (U →L[ℝ] E)) (w : E → (W →L[ℝ] E))
    (u : U) (d : W) (x : E) : disturbedControlAffine f g w u d x = f x + g x u + w x d := rfl

@[simp] theorem disturbedControlAffine_apply (f : E → E) (g : E → (U →L[ℝ] E))
    (w : E → (W →L[ℝ] E)) (u : U) (d : W) (x : E) :
    disturbedControlAffine f g w u d x = f x + g x u + w x d := rfl

/-- Linearity expansion of `ODE.lieDeriv` along `ODE.disturbedControlAffine`. -/
theorem lieDeriv_disturbedControlAffine (f : E → E) (g : E → (U →L[ℝ] E)) (w : E → (W →L[ℝ] E))
    (h : E → ℝ) (u : U) (d : W) (x : E) :
    lieDeriv (disturbedControlAffine f g w u d) h x =
      lieDeriv f h x + lieDerivMap g h x u + lieDerivMap w h x d := by
  simp [lieDeriv_apply, lieDerivMap_apply, disturbedControlAffine_apply, map_add]

end LieDerivatives

section ForwardSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Forward ODE solution predicate on a time set `J` (`0 ∈ J`) inside a domain `Ω : Set E`. -/
def IsForwardODESolutionOn (v : ℝ → E → E) (Ω : Set E) (J : Set ℝ) (x₀ : E) (x : ℝ → E) : Prop :=
  (0 : ℝ) ∈ J ∧ ContinuousOn x J ∧ x 0 = x₀ ∧ (∀ t ∈ J, x t ∈ Ω) ∧
    ∀ t ∈ J, HasDerivWithinAt x (v t (x t)) (J ∩ Ici t) t

theorem isForwardODESolutionOn_def (v : ℝ → E → E) (Ω : Set E) (J : Set ℝ) (x₀ : E) (x : ℝ → E) :
    IsForwardODESolutionOn v Ω J x₀ x = ((0 : ℝ) ∈ J ∧ ContinuousOn x J ∧ x 0 = x₀ ∧
      (∀ t ∈ J, x t ∈ Ω) ∧ ∀ t ∈ J, HasDerivWithinAt x (v t (x t)) (J ∩ Ici t) t) := rfl

@[simp, grind =] theorem isForwardODESolutionOn_iff {v : ℝ → E → E} {Ω : Set E} {J : Set ℝ}
    {x₀ : E} {x : ℝ → E} :
    IsForwardODESolutionOn v Ω J x₀ x ↔ (0 : ℝ) ∈ J ∧ ContinuousOn x J ∧ x 0 = x₀ ∧
      (∀ t ∈ J, x t ∈ Ω) ∧ ∀ t ∈ J, HasDerivWithinAt x (v t (x t)) (J ∩ Ici t) t := Iff.rfl

namespace IsForwardODESolutionOn
variable {v : ℝ → E → E} {Ω : Set E} {J : Set ℝ} {x₀ : E} {x : ℝ → E}
theorem zero_mem (hx : IsForwardODESolutionOn v Ω J x₀ x) : (0 : ℝ) ∈ J := hx.1

theorem continuousOn (hx : IsForwardODESolutionOn v Ω J x₀ x) : ContinuousOn x J := hx.2.1

theorem apply_zero (hx : IsForwardODESolutionOn v Ω J x₀ x) : x 0 = x₀ := hx.2.2.1

theorem mem_domain (hx : IsForwardODESolutionOn v Ω J x₀ x) {t : ℝ} (ht : t ∈ J) :
    x t ∈ Ω := hx.2.2.2.1 t ht

theorem hasDerivWithinAt (hx : IsForwardODESolutionOn v Ω J x₀ x) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt x (v t (x t)) (J ∩ Ici t) t := hx.2.2.2.2 t ht

theorem mono (hx : IsForwardODESolutionOn v Ω J x₀ x) {J' : Set ℝ} (h0 : (0 : ℝ) ∈ J')
    (hJ' : J' ⊆ J) : IsForwardODESolutionOn v Ω J' x₀ x :=
  ⟨h0, hx.continuousOn.mono hJ', hx.apply_zero, fun _ ht ↦ hx.mem_domain (hJ' ht),
    fun _ ht ↦ (hx.hasDerivWithinAt (hJ' ht)).mono (inter_subset_inter_left _ hJ')⟩

theorem hasDerivWithinAt_Ici_of_nhdsWithin (hx : IsForwardODESolutionOn v Ω J x₀ x)
    {t : ℝ} (ht : t ∈ J) (hnhds : J ∩ Ici t ∈ 𝓝[Ici t] t) :
    HasDerivWithinAt x (v t (x t)) (Ici t) t :=
  (hx.hasDerivWithinAt ht).mono_of_mem_nhdsWithin hnhds

theorem hasDerivWithinAt_Ici_of_Ico {T : ℝ} (hx : IsForwardODESolutionOn v Ω (Ico 0 T) x₀ x)
    {t : ℝ} (ht : t ∈ Ico 0 T) : HasDerivWithinAt x (v t (x t)) (Ici t) t :=
  hx.hasDerivWithinAt_Ici_of_nhdsWithin ht
    (mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2)) fun _ hs ↦
      ⟨⟨ht.1.trans hs.1, hs.2⟩, hs.1⟩)
end IsForwardODESolutionOn

/-- Forward ODE solution predicate on `[0, ∞)` inside a domain `Ω : Set E`. -/
def IsForwardODESolutionIciOn (v : ℝ → E → E) (Ω : Set E) (x₀ : E) (x : ℝ → E) : Prop :=
  ContinuousOn x (Ici 0) ∧ x 0 = x₀ ∧ (∀ t ∈ Ici 0, x t ∈ Ω) ∧
    ∀ t ∈ Ici 0, HasDerivWithinAt x (v t (x t)) (Ici t) t

theorem isForwardODESolutionIciOn_def (v : ℝ → E → E) (Ω : Set E) (x₀ : E) (x : ℝ → E) :
    IsForwardODESolutionIciOn v Ω x₀ x = (ContinuousOn x (Ici 0) ∧ x 0 = x₀ ∧
      (∀ t ∈ Ici 0, x t ∈ Ω) ∧ ∀ t ∈ Ici 0, HasDerivWithinAt x (v t (x t)) (Ici t) t) := rfl

@[simp, grind =] theorem isForwardODESolutionIciOn_iff {v : ℝ → E → E} {Ω : Set E}
    {x₀ : E} {x : ℝ → E} :
    IsForwardODESolutionIciOn v Ω x₀ x ↔ ContinuousOn x (Ici 0) ∧ x 0 = x₀ ∧
      (∀ t ∈ Ici 0, x t ∈ Ω) ∧ ∀ t ∈ Ici 0, HasDerivWithinAt x (v t (x t)) (Ici t) t := Iff.rfl

namespace IsForwardODESolutionIciOn
variable {v : ℝ → E → E} {Ω : Set E} {x₀ : E} {x : ℝ → E}
theorem continuousOn (hx : IsForwardODESolutionIciOn v Ω x₀ x) : ContinuousOn x (Ici 0) := hx.1

theorem apply_zero (hx : IsForwardODESolutionIciOn v Ω x₀ x) : x 0 = x₀ := hx.2.1

theorem mem_domain (hx : IsForwardODESolutionIciOn v Ω x₀ x) {t : ℝ} (ht : t ∈ Ici 0) :
    x t ∈ Ω := hx.2.2.1 t ht

theorem hasDerivWithinAt (hx : IsForwardODESolutionIciOn v Ω x₀ x) {t : ℝ} (ht : t ∈ Ici 0) :
    HasDerivWithinAt x (v t (x t)) (Ici t) t := hx.2.2.2 t ht

/-- Every forward ODE solution on `[0, ∞)` is a forward ODE solution on `Set.Ici 0`. -/
theorem isForwardODESolutionOn (hx : IsForwardODESolutionIciOn v Ω x₀ x) :
    IsForwardODESolutionOn v Ω (Ici 0) x₀ x :=
  ⟨le_rfl, hx.continuousOn, hx.apply_zero, hx.2.2.1, fun t ht ↦ by
    rw [Ici_inter_Ici, max_eq_right ht]
    exact hx.hasDerivWithinAt ht⟩

/-- Every forward ODE solution on `[0, ∞)` restricts to a forward ODE solution on any subset
`J ⊆ Set.Ici 0` containing `0`. -/
theorem isForwardODESolutionOn_of_subset (hx : IsForwardODESolutionIciOn v Ω x₀ x) {J : Set ℝ}
    (h0 : (0 : ℝ) ∈ J) (hJ : J ⊆ Ici 0) : IsForwardODESolutionOn v Ω J x₀ x :=
  hx.isForwardODESolutionOn.mono h0 hJ
end IsForwardODESolutionIciOn

/-- Equivalence between `ODE.IsForwardODESolutionOn` on `Set.Ici 0` and
`ODE.IsForwardODESolutionIciOn`. -/
theorem isForwardODESolutionOn_Ici_iff {v : ℝ → E → E} {Ω : Set E} {x₀ : E} {x : ℝ → E} :
    IsForwardODESolutionOn v Ω (Ici 0) x₀ x ↔ IsForwardODESolutionIciOn v Ω x₀ x :=
  ⟨fun hx ↦ ⟨hx.continuousOn, hx.apply_zero, hx.2.2.2.1, fun t ht ↦ by
    have hd := hx.hasDerivWithinAt ht
    rwa [Ici_inter_Ici, max_eq_right ht] at hd⟩,
    IsForwardODESolutionIciOn.isForwardODESolutionOn⟩

/-- Every global ODE solution on `[0, ∞)` (`ODE.IsGlobalODESolutionIci`) remaining in `Ω` is a
forward ODE solution on `[0, ∞)` inside `Ω`. -/
theorem IsGlobalODESolutionIci.isForwardODESolutionIciOn {v : ℝ → E → E} {Ω : Set E}
    {x₀ : E} {x : ℝ → E} (hx : IsGlobalODESolutionIci v x₀ x)
    (hΩ : ∀ t ∈ Ici 0, x t ∈ Ω) : IsForwardODESolutionIciOn v Ω x₀ x :=
  ⟨hx.continuousOn, hx.apply_zero, hΩ, fun _ ht ↦ hx.hasDerivWithinAt_Ici ht⟩

/-- Every global ODE solution on `[0, ∞)` (`ODE.IsGlobalODESolutionIci`) remaining in `Ω` is a
forward ODE solution on `Set.Ici 0` inside `Ω`. -/
theorem IsGlobalODESolutionIci.isForwardODESolutionOn {v : ℝ → E → E} {Ω : Set E}
    {x₀ : E} {x : ℝ → E} (hx : IsGlobalODESolutionIci v x₀ x)
    (hΩ : ∀ t ∈ Ici 0, x t ∈ Ω) : IsForwardODESolutionOn v Ω (Ici 0) x₀ x :=
  (hx.isForwardODESolutionIciOn hΩ).isForwardODESolutionOn

end ForwardSolutions

section BarrierPredicates

variable {E U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Control Barrier Function (CBF) predicate on `D` for $\dot{x} = f(x) + g(x) u$. -/
def IsCBFOn (f : E → E) (g : E → (U →L[ℝ] E)) (D : Set E) (h : E → ℝ) : Prop :=
  (∀ x ∈ D, DifferentiableAt ℝ h x) ∧
    ∃ α : ℝ → ℝ, IsExtendedClassKOn α (barrierClassKDomain h) ∧
      ∀ x ∈ D, ∃ u : U, lieDeriv f h x + lieDerivMap g h x u > -α (h x)

theorem isCBFOn_def (f : E → E) (g : E → (U →L[ℝ] E)) (D : Set E) (h : E → ℝ) :
    IsCBFOn f g D h = ((∀ x ∈ D, DifferentiableAt ℝ h x) ∧
      ∃ α : ℝ → ℝ, IsExtendedClassKOn α (barrierClassKDomain h) ∧
        ∀ x ∈ D, ∃ u : U, lieDeriv f h x + lieDerivMap g h x u > -α (h x)) := rfl

@[simp, grind =] theorem isCBFOn_iff {f : E → E} {g : E → (U →L[ℝ] E)} {D : Set E} {h : E → ℝ} :
    IsCBFOn f g D h ↔ (∀ x ∈ D, DifferentiableAt ℝ h x) ∧
      ∃ α : ℝ → ℝ, IsExtendedClassKOn α (barrierClassKDomain h) ∧
        ∀ x ∈ D, ∃ u : U, lieDeriv f h x + lieDerivMap g h x u > -α (h x) := Iff.rfl

/-- Closed-loop Input-to-State Safety (ISSf) predicate on `D` for a controller `k : E → U`. -/
def IsISSfOn (f : E → E) (g : E → (U →L[ℝ] E)) (w : E → (W →L[ℝ] E))
    (k : E → U) (D : Set E) (h : E → ℝ) : Prop :=
  ∃ a : EReal, 0 < a ∧ ∃ γ : ℝ → ℝ, IsClassKOn γ a ∧
    ⨆ r : classKInterval a, (γ r.val : EReal) = barrierLowerRadius h ∧
      ∀ δ : ℝ, 0 ≤ δ → (δ : EReal) < a → ∀ d : ℝ → W, (∀ t ∈ Ici 0, ‖d t‖ ≤ δ) →
        ∀ x₀ ∈ superlevelThickening h (γ δ) ∩ D, ∀ x : ℝ → E,
          IsForwardODESolutionIciOn (fun t y ↦ disturbedControlAffine f g w (k y) (d t) y)
            D x₀ x → ∀ t ∈ Ici 0, x t ∈ superlevelThickening h (γ δ)

theorem isISSfOn_def (f : E → E) (g : E → (U →L[ℝ] E)) (w : E → (W →L[ℝ] E))
    (k : E → U) (D : Set E) (h : E → ℝ) :
    IsISSfOn f g w k D h = (∃ a : EReal, 0 < a ∧ ∃ γ : ℝ → ℝ, IsClassKOn γ a ∧
      ⨆ r : classKInterval a, (γ r.val : EReal) = barrierLowerRadius h ∧
        ∀ δ : ℝ, 0 ≤ δ → (δ : EReal) < a → ∀ d : ℝ → W, (∀ t ∈ Ici 0, ‖d t‖ ≤ δ) →
          ∀ x₀ ∈ superlevelThickening h (γ δ) ∩ D, ∀ x : ℝ → E,
            IsForwardODESolutionIciOn (fun t y ↦ disturbedControlAffine f g w (k y) (d t) y)
              D x₀ x → ∀ t ∈ Ici 0, x t ∈ superlevelThickening h (γ δ)) := rfl

@[simp, grind =] theorem isISSfOn_iff {f : E → E} {g : E → (U →L[ℝ] E)} {w : E → (W →L[ℝ] E)}
    {k : E → U} {D : Set E} {h : E → ℝ} :
    IsISSfOn f g w k D h ↔ ∃ a : EReal, 0 < a ∧ ∃ γ : ℝ → ℝ, IsClassKOn γ a ∧
      ⨆ r : classKInterval a, (γ r.val : EReal) = barrierLowerRadius h ∧
        ∀ δ : ℝ, 0 ≤ δ → (δ : EReal) < a → ∀ d : ℝ → W, (∀ t ∈ Ici 0, ‖d t‖ ≤ δ) →
          ∀ x₀ ∈ superlevelThickening h (γ δ) ∩ D, ∀ x : ℝ → E,
            IsForwardODESolutionIciOn (fun t y ↦ disturbedControlAffine f g w (k y) (d t) y)
              D x₀ x → ∀ t ∈ Ici 0, x t ∈ superlevelThickening h (γ δ) := Iff.rfl

/-- Input-to-State Safety Control Barrier Function (ISSf-CBF) predicate on `D`. -/
def IsISSfCBFOn (f : E → E) (g : E → (U →L[ℝ] E)) (D : Set E) (h : E → ℝ) : Prop :=
  (∀ x ∈ D, DifferentiableAt ℝ h x) ∧
    ∃ α : ℝ → ℝ, IsExtendedClassKOn α (barrierClassKDomain h) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ D, ∃ u : U,
        lieDeriv f h x + lieDerivMap g h x u > -α (h x) + (1 / ε) * ‖fderiv ℝ h x‖ ^ 2

theorem isISSfCBFOn_def (f : E → E) (g : E → (U →L[ℝ] E)) (D : Set E) (h : E → ℝ) :
    IsISSfCBFOn f g D h = ((∀ x ∈ D, DifferentiableAt ℝ h x) ∧
      ∃ α : ℝ → ℝ, IsExtendedClassKOn α (barrierClassKDomain h) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ D, ∃ u : U,
          lieDeriv f h x + lieDerivMap g h x u >
            -α (h x) + (1 / ε) * ‖fderiv ℝ h x‖ ^ 2) := rfl

@[simp, grind =] theorem isISSfCBFOn_iff {f : E → E} {g : E → (U →L[ℝ] E)} {D : Set E} {h : E → ℝ} :
    IsISSfCBFOn f g D h ↔ (∀ x ∈ D, DifferentiableAt ℝ h x) ∧
      ∃ α : ℝ → ℝ, IsExtendedClassKOn α (barrierClassKDomain h) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ D, ∃ u : U,
          lieDeriv f h x + lieDerivMap g h x u >
            -α (h x) + (1 / ε) * ‖fderiv ℝ h x‖ ^ 2 := Iff.rfl

/-- Parameterized disturbance-free Optimal-Decay Control Barrier Function (OD-CBF) predicate on
`D` for $\dot{x} = f(x) + g(x) u$. -/
def IsODCBFWithOn (f : E → E) (g : E → (U →L[ℝ] E)) (D : Set E) (h : E → ℝ)
    (α : ℝ → ℝ) (θd : ℝ) : Prop :=
  (∀ x ∈ D, DifferentiableAt ℝ h x) ∧ 0 < θd ∧
    IsExtendedClassKOn α (barrierClassKDomain h) ∧
    ∀ x ∈ D, ∃ u : U, ∃ θ : ℝ, θd ≤ θ ∧
      lieDeriv f h x + lieDerivMap g h x u + θ * α (h x) > 0

theorem isODCBFWithOn_def (f : E → E) (g : E → (U →L[ℝ] E)) (D : Set E) (h : E → ℝ)
    (α : ℝ → ℝ) (θd : ℝ) :
    IsODCBFWithOn f g D h α θd = ((∀ x ∈ D, DifferentiableAt ℝ h x) ∧ 0 < θd ∧
      IsExtendedClassKOn α (barrierClassKDomain h) ∧
      ∀ x ∈ D, ∃ u : U, ∃ θ : ℝ, θd ≤ θ ∧
        lieDeriv f h x + lieDerivMap g h x u + θ * α (h x) > 0) := rfl

@[simp, grind =] theorem isODCBFWithOn_iff {f : E → E} {g : E → (U →L[ℝ] E)}
    {D : Set E} {h : E → ℝ} {α : ℝ → ℝ} {θd : ℝ} :
    IsODCBFWithOn f g D h α θd ↔ (∀ x ∈ D, DifferentiableAt ℝ h x) ∧ 0 < θd ∧
      IsExtendedClassKOn α (barrierClassKDomain h) ∧
      ∀ x ∈ D, ∃ u : U, ∃ θ : ℝ, θd ≤ θ ∧
        lieDeriv f h x + lieDerivMap g h x u + θ * α (h x) > 0 := Iff.rfl

/-- Existential disturbance-free Optimal-Decay Control Barrier Function (OD-CBF) predicate on
`D`. -/
def IsODCBFOn (f : E → E) (g : E → (U →L[ℝ] E)) (D : Set E) (h : E → ℝ) : Prop :=
  ∃ α : ℝ → ℝ, ∃ θd : ℝ, IsODCBFWithOn f g D h α θd

theorem isODCBFOn_def (f : E → E) (g : E → (U →L[ℝ] E)) (D : Set E) (h : E → ℝ) :
    IsODCBFOn f g D h = ∃ α : ℝ → ℝ, ∃ θd : ℝ, IsODCBFWithOn f g D h α θd := rfl

@[simp, grind =] theorem isODCBFOn_iff {f : E → E} {g : E → (U →L[ℝ] E)}
    {D : Set E} {h : E → ℝ} :
    IsODCBFOn f g D h ↔ ∃ α : ℝ → ℝ, ∃ θd : ℝ, IsODCBFWithOn f g D h α θd := Iff.rfl

/-- Disturbance matching on `D`: `range (w x) ⊆ range (g x)` for every `x ∈ D`. -/
def IsDisturbanceMatchedOn (g : E → (U →L[ℝ] E)) (w : E → (W →L[ℝ] E)) (D : Set E) : Prop :=
  ∀ x ∈ D, ∀ d : W, ∃ u : U, w x d = g x u

theorem isDisturbanceMatchedOn_def (g : E → (U →L[ℝ] E)) (w : E → (W →L[ℝ] E)) (D : Set E) :
    IsDisturbanceMatchedOn g w D = ∀ x ∈ D, ∀ d : W, ∃ u : U, w x d = g x u := rfl

@[simp, grind =] theorem isDisturbanceMatchedOn_iff {g : E → (U →L[ℝ] E)} {w : E → (W →L[ℝ] E)}
    {D : Set E} : IsDisturbanceMatchedOn g w D ↔ ∀ x ∈ D, ∀ d : W, ∃ u : U, w x d = g x u :=
  Iff.rfl

/-- Characterization of `ODE.IsDisturbanceMatchedOn` via a state-dependent matching map
`φ : E → W → U`. -/
theorem isDisturbanceMatchedOn_iff_exists_map {g : E → (U →L[ℝ] E)} {w : E → (W →L[ℝ] E)}
    {D : Set E} :
    IsDisturbanceMatchedOn g w D ↔ ∃ φ : E → W → U, ∀ x ∈ D, ∀ d : W, w x d = g x (φ x d) := by
  classical
  constructor
  · intro h
    refine ⟨fun x d ↦ if hx : x ∈ D then (h x hx d).choose else 0, fun x hx d ↦ ?_⟩
    dsimp only; rw [dite_eq_left hx]; exact (h x hx d).choose_spec
  · rintro ⟨φ, hφ⟩ x hx d; exact ⟨φ x d, hφ x hx d⟩

/-- Under disturbance matching, vanishing of `ODE.lieDerivMap g h x` implies vanishing of
`ODE.lieDerivMap w h x`. -/
theorem matched_lieDerivMap_eq_zero {g : E → (U →L[ℝ] E)} {w : E → (W →L[ℝ] E)}
    {D : Set E} {h : E → ℝ} {x : E}
    (hmatch : IsDisturbanceMatchedOn g w D) (hx : x ∈ D) (hg0 : lieDerivMap g h x = 0) :
    lieDerivMap w h x = 0 := by
  ext d; obtain ⟨u, hu⟩ := hmatch x hx d
  simp only [lieDerivMap_apply, ContinuousLinearMap.comp_apply, zero_apply, hu]
  exact DFunLike.congr_fun hg0 u

/-- Supremum (`EReal`) characterization of `ODE.IsCBFOn`. -/
theorem isCBFOn_iff_iSup_gt {f : E → E} {g : E → (U →L[ℝ] E)} {D : Set E} {h : E → ℝ} :
    IsCBFOn f g D h ↔
      (∀ x ∈ D, DifferentiableAt ℝ h x) ∧
        ∃ α : ℝ → ℝ, IsExtendedClassKOn α (barrierClassKDomain h) ∧
          ∀ x ∈ D, ⨆ u : U, ((lieDeriv f h x + lieDerivMap g h x u : ℝ) : EReal) >
            (-α (h x) : EReal) := by
  refine and_congr_right fun _ ↦ exists_congr fun α ↦ and_congr_right fun _ ↦
    forall₂_congr fun x _ ↦ ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    exact (EReal.coe_lt_coe_iff.mpr hu).trans_le
      (le_iSup (fun u : U ↦ ((lieDeriv f h x + lieDerivMap g h x u : ℝ) : EReal)) u)
  · intro hsup
    obtain ⟨u, hu⟩ := lt_iSup_iff.mp hsup
    exact ⟨u, EReal.coe_lt_coe_iff.mp hu⟩

/-- Supremum (`EReal`) characterization of `ODE.IsISSfCBFOn`. -/
theorem isISSfCBFOn_iff_iSup_gt {f : E → E} {g : E → (U →L[ℝ] E)} {D : Set E} {h : E → ℝ} :
    IsISSfCBFOn f g D h ↔
      (∀ x ∈ D, DifferentiableAt ℝ h x) ∧
        ∃ α : ℝ → ℝ, IsExtendedClassKOn α (barrierClassKDomain h) ∧
          ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ D,
            ⨆ u : U, ((lieDeriv f h x + lieDerivMap g h x u : ℝ) : EReal) >
              ((-α (h x) + (1 / ε) * ‖fderiv ℝ h x‖ ^ 2 : ℝ) : EReal) := by
  refine and_congr_right fun _ ↦ exists_congr fun α ↦ and_congr_right fun _ ↦
    exists_congr fun ε ↦ and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    exact (EReal.coe_lt_coe_iff.mpr hu).trans_le
      (le_iSup (fun u : U ↦ ((lieDeriv f h x + lieDerivMap g h x u : ℝ) : EReal)) u)
  · intro hsup
    obtain ⟨u, hu⟩ := lt_iSup_iff.mp hsup
    exact ⟨u, EReal.coe_lt_coe_iff.mp hu⟩

/-- Supremum (`EReal`) characterization of `ODE.IsODCBFWithOn`. -/
theorem isODCBFWithOn_iff_iSup_gt {f : E → E} {g : E → (U →L[ℝ] E)}
    {D : Set E} {h : E → ℝ} {α : ℝ → ℝ} {θd : ℝ} :
    IsODCBFWithOn f g D h α θd ↔
      (∀ x ∈ D, DifferentiableAt ℝ h x) ∧ 0 < θd ∧
        IsExtendedClassKOn α (barrierClassKDomain h) ∧
        ∀ x ∈ D,
          ⨆ u : U, ⨆ ω : Ici θd,
            ((lieDeriv f h x + lieDerivMap g h x u + ω.val * α (h x) : ℝ) : EReal) >
            (0 : EReal) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun x _ ↦ ⟨?_, ?_⟩
  · rintro ⟨u, θ, hθ, hu⟩
    exact ((EReal.coe_lt_coe_iff.mpr hu).trans_le
      (le_iSup (fun ω : Ici θd ↦
        ((lieDeriv f h x + lieDerivMap g h x u + ω.val * α (h x) : ℝ) : EReal)) ⟨θ, hθ⟩)).trans_le
      (le_iSup (fun u : U ↦ ⨆ ω : Ici θd,
        ((lieDeriv f h x + lieDerivMap g h x u + ω.val * α (h x) : ℝ) : EReal)) u)
  · intro hsup
    obtain ⟨u, hu⟩ := lt_iSup_iff.mp hsup
    obtain ⟨⟨θ, hθ⟩, hθu⟩ := lt_iSup_iff.mp hu
    exact ⟨u, θ, hθ, EReal.coe_lt_coe_iff.mp hθu⟩

private lemma exists_clm_gt_of_ne_zero {L : U →L[ℝ] ℝ} (hL : L ≠ 0) (c : ℝ) :
    ∃ u : U, c < L u := by
  obtain ⟨v, hv⟩ := ContinuousLinearMap.exists_ne_zero hL
  exact ⟨((c + 1) / L v) • v, by
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ (c + 1) hv]
    linarith⟩

/-- Kernel characterization of `ODE.IsCBFOn`. -/
theorem isCBFOn_iff_lieDerivMap_eq_zero {f : E → E} {g : E → (U →L[ℝ] E)} {D : Set E} {h : E → ℝ} :
    IsCBFOn f g D h ↔
      (∀ x ∈ D, DifferentiableAt ℝ h x) ∧
        ∃ α : ℝ → ℝ, IsExtendedClassKOn α (barrierClassKDomain h) ∧
          ∀ x ∈ D, lieDerivMap g h x = 0 → lieDeriv f h x > -α (h x) := by
  refine and_congr_right fun _ ↦ exists_congr fun α ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro hforall x hx hg0; obtain ⟨u, hu⟩ := hforall x hx
    have hgu : lieDerivMap g h x u = 0 := by rw [hg0]; simp
    linarith
  · intro hker x hx; by_cases hg0 : lieDerivMap g h x = 0
    · exact ⟨0, by rw [map_zero, add_zero]; exact hker x hx hg0⟩
    · obtain ⟨u, hu⟩ := exists_clm_gt_of_ne_zero hg0 (-α (h x) - lieDeriv f h x)
      exact ⟨u, by linarith⟩

/-- Kernel characterization of `ODE.IsISSfCBFOn`. -/
theorem isISSfCBFOn_iff_lieDerivMap_eq_zero {f : E → E} {g : E → (U →L[ℝ] E)}
    {D : Set E} {h : E → ℝ} :
    IsISSfCBFOn f g D h ↔
      (∀ x ∈ D, DifferentiableAt ℝ h x) ∧
        ∃ α : ℝ → ℝ, IsExtendedClassKOn α (barrierClassKDomain h) ∧
          ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ D, lieDerivMap g h x = 0 →
            lieDeriv f h x > -α (h x) + (1 / ε) * ‖fderiv ℝ h x‖ ^ 2 := by
  refine and_congr_right fun _ ↦ exists_congr fun α ↦ and_congr_right fun _ ↦
    exists_congr fun ε ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro hforall x hx hg0; obtain ⟨u, hu⟩ := hforall x hx
    have hgu : lieDerivMap g h x u = 0 := by rw [hg0]; simp
    linarith
  · intro hker x hx; by_cases hg0 : lieDerivMap g h x = 0
    · exact ⟨0, by rw [map_zero, add_zero]; exact hker x hx hg0⟩
    · obtain ⟨u, hu⟩ :=
        exists_clm_gt_of_ne_zero hg0 (-α (h x) + (1 / ε) * ‖fderiv ℝ h x‖ ^ 2 - lieDeriv f h x)
      exact ⟨u, by linarith⟩

/-- Every ISSf control barrier function is a control barrier function. -/
theorem isCBFOn_of_isISSfCBFOn {f : E → E} {g : E → (U →L[ℝ] E)} {D : Set E} {h : E → ℝ}
    (hissf : IsISSfCBFOn f g D h) : IsCBFOn f g D h := by
  obtain ⟨hdiff, α, hα, ε, hε, hforall⟩ := hissf
  refine ⟨hdiff, α, hα, fun x hx ↦ ?_⟩
  obtain ⟨u, hu⟩ := hforall x hx
  have hnn : 0 ≤ (1 / ε) * ‖fderiv ℝ h x‖ ^ 2 := by positivity
  exact ⟨u, by linarith⟩

/-- When `fderiv ℝ h` vanishes on `D`, every CBF on `D` is an ISSf-CBF on `D`. -/
theorem isISSfCBFOn_of_isCBFOn_of_fderiv_eq_zero {f : E → E} {g : E → (U →L[ℝ] E)}
    {D : Set E} {h : E → ℝ} (hcbf : IsCBFOn f g D h) (hfd : ∀ x ∈ D, fderiv ℝ h x = 0) :
    IsISSfCBFOn f g D h := by
  obtain ⟨hdiff, α, hα, hforall⟩ := hcbf
  refine ⟨hdiff, α, hα, 1, zero_lt_one, fun x hx ↦ ?_⟩
  obtain ⟨u, hu⟩ := hforall x hx
  refine ⟨u, ?_⟩
  rw [hfd x hx, norm_zero]
  linarith [show (1 / 1 : ℝ) * (0 : ℝ) ^ 2 = 0 by ring]

/-- Strict separation between `ODE.IsCBFOn` and `ODE.IsISSfCBFOn`: on `ℝ × ℝ` with
`f(x, y) = (1 - x, 0)`, `g = 0`, and `h(x, y) = x * (1 + y ^ 2)`, `h` is a CBF on `Set.univ`
(via `α = id`), yet `h` is not an ISSf-CBF on `Set.univ` because along `{0} × ℝ` (`h = 0`)
`L_f h(0, y) = 1 + y ^ 2` grows quadratically while `‖fderiv ℝ h (0, y)‖ ^ 2 ≥ (1 + y ^ 2) ^ 2`
grows quartically. -/
theorem exists_isCBFOn_not_isISSfCBFOn :
    ∃ (f : ℝ × ℝ → ℝ × ℝ) (g : ℝ × ℝ → (ℝ →L[ℝ] ℝ × ℝ)) (h : ℝ × ℝ → ℝ),
      IsCBFOn f g univ h ∧ ¬ IsISSfCBFOn f g univ h := by
  let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (1 - p.1, 0)
  let g : ℝ × ℝ → (ℝ →L[ℝ] ℝ × ℝ) := fun _ ↦ 0
  let h : ℝ × ℝ → ℝ := fun p ↦ p.1 * (1 + p.2 ^ 2)
  have hfd : ∀ p : ℝ × ℝ, HasFDerivAt h
      ((1 + p.2 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * p.1 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := fun p ↦ by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 + q.2 ^ 2)
        ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have hs := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)).pow 2
      refine ((hasFDerivAt_const (1 : ℝ) p).add hs).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp
    refine (h1.mul h2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp
    ring
  have hinf_bot : (⨅ p : ℝ × ℝ, (h p : EReal)) = ⊥ :=
    (EReal.eq_bot_iff_forall_lt _).mpr fun c ↦
      (iInf_le (fun q : ℝ × ℝ ↦ (h q : EReal)) (c - 1, 0)).trans_lt
        (EReal.coe_lt_coe_iff.mpr (by dsimp only [h]; norm_num))
  have h0_dom : (0 : ℝ) ∈ barrierClassKDomain h :=
    zero_mem_barrierClassKDomain_iff.mpr
      ⟨by rw [barrierLowerRadius_def, hinf_bot]; exact EReal.zero_lt_top,
        ⟨(0, 0), by simp [h]⟩⟩
  refine ⟨f, g, h, ?_, ?_⟩
  · refine ⟨fun p _ ↦ (hfd p).differentiableAt, id,
      isExtendedClassKOn_id_barrierClassKDomain h0_dom, fun p _ ↦ ⟨0, ?_⟩⟩
    rw [lieDeriv_apply, (hfd p).fderiv, lieDerivMap_apply]
    simp only [f, g, id_eq, h, ContinuousLinearMap.comp_zero, zero_apply, add_zero,
      add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero]
    nlinarith [sq_nonneg p.2]
  · rintro ⟨_, α, hα, ε, hε, hforall⟩
    let y : ℝ := Real.sqrt ε + 1
    obtain ⟨u, hu⟩ := hforall (0, y) (mem_univ _)
    have hnorm_ge : 1 + y ^ 2 ≤ ‖fderiv ℝ h (0, y)‖ := by
      have hval : (fderiv ℝ h (0, y)) (1, 0) = 1 + y ^ 2 := by
        rw [(hfd (0, y)).fderiv]
        simp
      have hn1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      calc 1 + y ^ 2
        _ = ‖(fderiv ℝ h (0, y)) (1, 0)‖ := by
            rw [hval, Real.norm_eq_abs, abs_of_pos (by positivity)]
        _ ≤ ‖fderiv ℝ h (0, y)‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
            (fderiv ℝ h (0, y)).le_opNorm (1, 0)
        _ = ‖fderiv ℝ h (0, y)‖ := by rw [hn1, mul_one]
    have hsq_ge : (1 + y ^ 2) ^ 2 ≤ ‖fderiv ℝ h (0, y)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hnorm_ge 2
    have hmul_ge : (1 / ε) * (1 + y ^ 2) ^ 2 ≤ (1 / ε) * ‖fderiv ℝ h (0, y)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_ge (by positivity)
    have hh0 : h (0, y) = 0 := by simp [h]
    have hlf : lieDeriv f h (0, y) = 1 + y ^ 2 := by
      rw [lieDeriv_apply, (hfd (0, y)).fderiv]; simp [f]
    have hlg : lieDerivMap g h (0, y) u = 0 := by simp [lieDerivMap_apply, g]
    rw [hlf, hlg, add_zero, hh0, hα.map_zero, neg_zero, zero_add] at hu
    have hy_gt : ε < 1 + y ^ 2 := by
      dsimp only [y]
      have hsq : (Real.sqrt ε + 1) ^ 2 = ε + 2 * Real.sqrt ε + 1 := by
        calc (Real.sqrt ε + 1) ^ 2 = Real.sqrt ε ^ 2 + 2 * Real.sqrt ε + 1 := by ring
          _ = ε + 2 * Real.sqrt ε + 1 := by rw [Real.sq_sqrt hε.le]
      linarith [Real.sqrt_nonneg ε]
    have hdiv : 1 + y ^ 2 < (1 / ε) * (1 + y ^ 2) ^ 2 := by
      rw [one_div, inv_mul_eq_div, lt_div_iff₀ hε]
      nlinarith
    linarith

/-- Every CBF with comparison function `α` is a parameterized OD-CBF with `θd = 1`. -/
theorem isODCBFWithOn_of_isCBFOn {f : E → E} {g : E → (U →L[ℝ] E)} {D : Set E} {h : E → ℝ}
    (hcbf : IsCBFOn f g D h) :
    ∃ α : ℝ → ℝ, IsODCBFWithOn f g D h α 1 := by
  obtain ⟨hdiff, α, hα, hforall⟩ := hcbf
  refine ⟨α, hdiff, zero_lt_one, hα, fun x hx ↦ ?_⟩
  obtain ⟨u, hu⟩ := hforall x hx
  exact ⟨u, 1, le_rfl, by linarith⟩

/-- Every CBF is an existential OD-CBF. -/
theorem isODCBFOn_of_isCBFOn {f : E → E} {g : E → (U →L[ℝ] E)} {D : Set E} {h : E → ℝ}
    (hcbf : IsCBFOn f g D h) : IsODCBFOn f g D h := by
  obtain ⟨α, hwith⟩ := isODCBFWithOn_of_isCBFOn hcbf
  exact ⟨α, 1, hwith⟩

private lemma mem_barrierClassKDomain_of_fderiv_ne_zero {h : E → ℝ} {x : E}
    (hf : fderiv ℝ h x ≠ 0) : h x ∈ barrierClassKDomain h := by
  refine ⟨?_, Or.inr ⟨x, rfl⟩⟩; by_contra hnot
  have hle : (h x : EReal) ≤ -barrierLowerRadius h := not_lt.mp hnot
  have hmin : IsLocalMin h x := Filter.Eventually.of_forall fun y ↦ EReal.coe_le_coe_iff.mp
    (hle.trans (by
      rw [barrierLowerRadius_def, neg_neg]
      exact iInf_le (fun z : E ↦ (h z : EReal)) y))
  exact hf hmin.fderiv_eq_zero

/-- Kernel and nonpositive-level characterization of `ODE.IsODCBFWithOn`. -/
theorem isODCBFWithOn_iff_nonpos_and_lieDerivMap_eq_zero {f : E → E} {g : E → (U →L[ℝ] E)}
    {D : Set E} {h : E → ℝ} {α : ℝ → ℝ} {θd : ℝ} :
    IsODCBFWithOn f g D h α θd ↔
      (∀ x ∈ D, DifferentiableAt ℝ h x) ∧ 0 < θd ∧
        IsExtendedClassKOn α (barrierClassKDomain h) ∧
        ∀ x ∈ D, h x ≤ 0 → lieDerivMap g h x = 0 →
          lieDeriv f h x + θd * α (h x) > 0 := by
  refine and_congr_right fun _ ↦ and_congr_right fun hθd ↦ and_congr_right fun hα ↦ ⟨?_, ?_⟩
  · intro hforall x hx hx_le hg0; obtain ⟨u, θ, hθ_ge, hu⟩ := hforall x hx
    have hg0_u : lieDerivMap g h x u = 0 := by rw [hg0]; simp
    by_cases hf0 : fderiv ℝ h x = 0
    · have hlf : lieDeriv f h x = 0 := by rw [lieDeriv_apply, hf0]; simp
      rw [hlf, hg0_u] at hu; rw [hlf]
      have hθ_pos : 0 < θ := hθd.trans_le hθ_ge
      have hα_pos : 0 < α (h x) := by nlinarith
      nlinarith
    · have hhx_mem : h x ∈ barrierClassKDomain h := mem_barrierClassKDomain_of_fderiv_ne_zero hf0
      have hα_np : α (h x) ≤ 0 := hα.nonpos_of_nonpos hhx_mem hx_le
      have hmul : θ * α (h x) ≤ θd * α (h x) := by nlinarith
      linarith
  · intro hker x hx; rcases le_or_gt (h x) 0 with hx_le | hx_pos
    · by_cases hg0 : lieDerivMap g h x = 0
      · exact ⟨0, θd, le_rfl, by rw [map_zero, add_zero]; exact hker x hx hx_le hg0⟩
      · obtain ⟨u, hu⟩ := exists_clm_gt_of_ne_zero hg0 (-lieDeriv f h x - θd * α (h x))
        exact ⟨u, θd, le_rfl, by linarith⟩
    · have hhx_mem : h x ∈ barrierClassKDomain h :=
        ⟨hα.zero_mem.1.trans (EReal.coe_lt_coe_iff.mpr hx_pos), Or.inr ⟨x, rfl⟩⟩
      have hα_pos : 0 < α (h x) := hα.pos_of_pos hhx_mem hx_pos
      let θ : ℝ := max θd ((-lieDeriv f h x) / α (h x) + 1)
      refine ⟨0, θ, le_max_left _ _, ?_⟩
      have hdiv : (-lieDeriv f h x) / α (h x) < θ :=
        lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
      have hmul := (div_lt_iff₀ hα_pos).mp hdiv
      rw [map_zero, add_zero]; linarith

/-- Kernel and nonpositive-level characterization of `ODE.IsODCBFOn`. -/
theorem isODCBFOn_iff_nonpos_and_lieDerivMap_eq_zero {f : E → E} {g : E → (U →L[ℝ] E)}
    {D : Set E} {h : E → ℝ} :
    IsODCBFOn f g D h ↔
      (∀ x ∈ D, DifferentiableAt ℝ h x) ∧
        ∃ α : ℝ → ℝ, IsExtendedClassKOn α (barrierClassKDomain h) ∧
          ∃ θd : ℝ, 0 < θd ∧
            ∀ x ∈ D, h x ≤ 0 → lieDerivMap g h x = 0 →
              lieDeriv f h x + θd * α (h x) > 0 := by
  rw [isODCBFOn_iff]
  refine ⟨fun ⟨α, θd, h⟩ ↦ ?_, fun ⟨hdiff, α, hα, θd, hθd, hker⟩ ↦ ?_⟩
  · obtain ⟨hdiff, hθd, hα, hker⟩ :=
      isODCBFWithOn_iff_nonpos_and_lieDerivMap_eq_zero.mp h
    exact ⟨hdiff, α, hα, θd, hθd, hker⟩
  · exact ⟨α, θd,
      isODCBFWithOn_iff_nonpos_and_lieDerivMap_eq_zero.mpr ⟨hdiff, hθd, hα, hker⟩⟩

/-- If `0 ∈ ODE.barrierClassKDomain h`, `h` is differentiable on `D`, and `lieDerivMap g h x ≠ 0`
on `{x ∈ D | h x ≤ 0}`, then `h` is an OD-CBF on `D`. -/
theorem isODCBFOn_of_lieDerivMap_ne_zero {f : E → E} {g : E → (U →L[ℝ] E)}
    {D : Set E} {h : E → ℝ}
    (h0 : (0 : ℝ) ∈ barrierClassKDomain h) (hdiff : ∀ x ∈ D, DifferentiableAt ℝ h x)
    (hne : ∀ x ∈ D, h x ≤ 0 → lieDerivMap g h x ≠ 0) : IsODCBFOn f g D h :=
  ⟨id, 1, isODCBFWithOn_iff_nonpos_and_lieDerivMap_eq_zero.mpr
    ⟨hdiff, zero_lt_one, isExtendedClassKOn_id_barrierClassKDomain h0,
      fun x hx hx_le hg0 ↦ absurd hg0 (hne x hx hx_le)⟩⟩

/-- Regular-value theorem: if `h` is a parameterized OD-CBF on `D`, then `fderiv ℝ h x ≠ 0` at
every `x ∈ D ∩ ODE.barrierDomain h` with `h x ≤ 0`. -/
theorem fderiv_ne_zero_of_isODCBFWithOn {f : E → E} {g : E → (U →L[ℝ] E)}
    {D : Set E} {h : E → ℝ} {α : ℝ → ℝ} {θd : ℝ}
    (hod : IsODCBFWithOn f g D h α θd) {x : E} (hx : x ∈ D)
    (hxD : x ∈ barrierDomain h) (hx_le : h x ≤ 0) : fderiv ℝ h x ≠ 0 := by
  intro hf0
  obtain ⟨_, hθd, hα, hforall⟩ := hod
  obtain ⟨u, θ, hθ_ge, hu⟩ := hforall x hx
  have hlf : lieDeriv f h x = 0 := by rw [lieDeriv_apply, hf0]; simp
  have hlg : lieDerivMap g h x u = 0 := by rw [lieDerivMap_apply]; simp [hf0]
  rw [hlf, hlg] at hu
  have hα_np : α (h x) ≤ 0 :=
    hα.nonpos_of_nonpos (mem_barrierClassKDomain_of_mem_barrierDomain hxD) hx_le
  have hθ_pos : 0 < θ := hθd.trans_le hθ_ge
  nlinarith

/-- Regular-value theorem for `ODE.IsODCBFOn`: `fderiv ℝ h x ≠ 0` at every
`x ∈ D ∩ ODE.barrierDomain h` with `h x ≤ 0`. -/
theorem fderiv_ne_zero_of_isODCBFOn {f : E → E} {g : E → (U →L[ℝ] E)}
    {D : Set E} {h : E → ℝ}
    (hod : IsODCBFOn f g D h) {x : E} (hx : x ∈ D)
    (hxD : x ∈ barrierDomain h) (hx_le : h x ≤ 0) : fderiv ℝ h x ≠ 0 := by
  obtain ⟨α, θd, hwith⟩ := hod
  exact fderiv_ne_zero_of_isODCBFWithOn hwith hx hxD hx_le

/-- Sufficient regular-value and actuator-surjectivity criterion for `ODE.IsODCBFWithOn`. -/
theorem isODCBFWithOn_of_surjective_and_fderiv_ne_zero {f : E → E} {g : E → (U →L[ℝ] E)}
    {D : Set E} {h : E → ℝ} {α : ℝ → ℝ} {θd : ℝ}
    (hdiff : ∀ x ∈ D, DifferentiableAt ℝ h x) (hθd : 0 < θd)
    (hα : IsExtendedClassKOn α (barrierClassKDomain h))
    (hg : ∀ x ∈ D, h x ≤ 0 → Function.Surjective (g x))
    (hreg : ∀ x ∈ D, h x ≤ 0 → fderiv ℝ h x ≠ 0) : IsODCBFWithOn f g D h α θd := by
  refine isODCBFWithOn_iff_nonpos_and_lieDerivMap_eq_zero.mpr
    ⟨hdiff, hθd, hα, fun x hx hx_le hg0 ↦ ?_⟩
  exfalso; apply hreg x hx hx_le; ext v
  obtain ⟨u, rfl⟩ := hg x hx hx_le v; exact DFunLike.congr_fun hg0 u

end BarrierPredicates
end BarrierDefinitionsAndVerification

end ODE
