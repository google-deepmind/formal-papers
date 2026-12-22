module

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.Normed.Lp.lpSpace

import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Analysis.Normed.Module.Dual.ClosedRangeCounterexample

/-!
# Bounded Disks, Minkowski Gauge Normed Spans, and Convenient Spaces

Bounded disks, closed bounded disks, Banach disks, Minkowski-gauge normed linear spans, Mackey
convergence, Mackey–Cauchy sequences, and Kriegl–Michor convenient locally convex spaces

## Main declarations

- `Bornology.IsVonNBounded.balancedHull`, `Bornology.IsVonNBounded.convexHull`,
  `Bornology.IsVonNBounded.absConvexHull`, `Bornology.IsVonNBounded.closedAbsConvexHull`:
  hull permanence of von Neumann boundedness over `[RCLike 𝕜]`.
- `IsBoundedDisk`, `IsClosedBoundedDisk`, `exists_isClosedBoundedDisk_superset`, `DiskSpan`,
  `DiskSpan.nontrivial_of_exists_ne_zero`, `diskSpanInclusion`, `diskSpanMap`, `IsBanachDisk`:
  bounded disks, gauge normed spans, and Banach disks.
- `MackeyTendsto`, `IsMackeyCauchySeq`, `ConvenientSpace`, `convenientSpace_tfae`,
  `convenientSpace_iff_completeSpace`, `finitelySupportedLp2`: Mackey convergence, convenient
  spaces, Kriegl–Michor characterizations, permanence, and separation witnesses.

## References

* Thomas E. Gilsdorf, *Valdivia's lifting theorem for non-metrizable spaces. Preprint*,
  arXiv:2205.15497 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Bornology
open scoped ComplexOrder Pointwise Topology

namespace Bornology

section BalancedHull
variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E]

/-- The balanced hull of a von Neumann bounded set is von Neumann bounded. -/
theorem IsVonNBounded.balancedHull {s : Set E} (hs : IsVonNBounded 𝕜 s) :
    IsVonNBounded 𝕜 (_root_.balancedHull 𝕜 s) := by
  rw [(nhds_basis_balanced 𝕜 E).isVonNBounded_iff]
  rintro V ⟨hV_nhds, hV_bal⟩
  filter_upwards [hs hV_nhds] with a ha
  exact (hV_bal.smul a).balancedHull_subset_of_subset ha
end BalancedHull

section RCLikeHulls
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- Over `[RCLike 𝕜]`, the `𝕜`-convex hull of a `𝕜`-von Neumann bounded set is bounded. -/
theorem IsVonNBounded.convexHull [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [LocallyConvexSpace ℝ E]
    {s : Set E} (hs : IsVonNBounded 𝕜 s) : IsVonNBounded 𝕜 (_root_.convexHull 𝕜 s) := by
  have : LocallyConvexSpace 𝕜 E :=
    LocallyConvexSpace.ofBases 𝕜 E (fun _ ↦ id) (fun x t ↦ t ∈ 𝓝 x ∧ Convex ℝ t)
      (fun x ↦ LocallyConvexSpace.convex_basis (𝕜 := ℝ) x) fun _ _ ht ↦
        convex_RCLike_iff_convex_real.mpr ht.2
  rw [(LocallyConvexSpace.convex_basis_zero 𝕜 E).isVonNBounded_iff]
  rintro V ⟨hV_nhds, hV_conv⟩
  filter_upwards [hs hV_nhds] with a ha
  exact convexHull_min ha (hV_conv.smul a)

/-- Over `[RCLike 𝕜]`, the absolutely convex hull of a `𝕜`-von Neumann bounded set is bounded. -/
theorem IsVonNBounded.absConvexHull [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] {s : Set E} (hs : IsVonNBounded 𝕜 s) :
    IsVonNBounded 𝕜 (_root_.absConvexHull 𝕜 s) := by
  rw [absConvexHull_eq_convexHull_balancedHull]; exact hs.balancedHull.convexHull

/-- Over `[RCLike 𝕜]`, `closedAbsConvexHull 𝕜 s` of a `𝕜`-von Neumann bounded set is bounded. -/
theorem IsVonNBounded.closedAbsConvexHull [IsTopologicalAddGroup E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T1Space E]
    {s : Set E} (hs : IsVonNBounded 𝕜 s) :
    IsVonNBounded 𝕜 (_root_.closedAbsConvexHull 𝕜 s) := by
  rw [closedAbsConvexHull_eq_closure_absConvexHull]; exact hs.absConvexHull.closure
end RCLikeHulls

end Bornology

section BoundedDisk
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- A subset `B` of a real TVS `E` is a **bounded disk** (`IsBoundedDisk B`) if `0 ∈ B`, `B` is
`ℝ`-balanced, `B` is `ℝ`-convex, and `B` is von Neumann bounded over `ℝ`. -/
class IsBoundedDisk (B : Set E) : Prop where
  /-- A bounded disk contains `0`. -/ zero_mem : (0 : E) ∈ B
  /-- A bounded disk is balanced over `ℝ`. -/ balanced : Balanced ℝ B
  /-- A bounded disk is convex over `ℝ`. -/ convex : Convex ℝ B
  /-- A bounded disk is von Neumann bounded over `ℝ`. -/ isVonNBounded : IsVonNBounded ℝ B

/-- Characterization of `IsBoundedDisk`. -/
@[simp, grind =] theorem isBoundedDisk_iff {B : Set E} :
    IsBoundedDisk B ↔ (0 : E) ∈ B ∧ Balanced ℝ B ∧ Convex ℝ B ∧ IsVonNBounded ℝ B :=
  ⟨fun h ↦ ⟨h.zero_mem, h.balanced, h.convex, h.isVonNBounded⟩, fun ⟨h0, hb, hc, hv⟩ ↦ ⟨h0, hb, hc,
    hv⟩⟩

/-- A **closed bounded disk** (`IsClosedBoundedDisk B`) is a closed bounded disk in `E`. -/
class IsClosedBoundedDisk (B : Set E) : Prop extends IsBoundedDisk B where
  /-- A closed bounded disk is topologically closed in `E`. -/ isClosed : IsClosed B

/-- Equivalence characterizing `IsClosedBoundedDisk` as a closed `IsBoundedDisk`. -/
@[grind =] theorem isClosedBoundedDisk_iff_isBoundedDisk {B : Set E} :
    IsClosedBoundedDisk B ↔ IsBoundedDisk B ∧ IsClosed B :=
  ⟨fun h ↦ ⟨h.toIsBoundedDisk, h.isClosed⟩, fun ⟨hB, hc⟩ ↦ { toIsBoundedDisk := hB, isClosed :=
    hc }⟩

/-- Full characterization of `IsClosedBoundedDisk`. -/
@[simp, grind =] theorem isClosedBoundedDisk_iff {B : Set E} :
    IsClosedBoundedDisk B ↔
      ((0 : E) ∈ B ∧ Balanced ℝ B ∧ Convex ℝ B ∧ IsVonNBounded ℝ B) ∧ IsClosed B := by
  rw [isClosedBoundedDisk_iff_isBoundedDisk, isBoundedDisk_iff]

namespace IsBoundedDisk

/-- A bounded disk is nonempty. -/
theorem nonempty {B : Set E} (hB : IsBoundedDisk B) : B.Nonempty := ⟨0, hB.zero_mem⟩

/-- A bounded disk is absolutely convex over `ℝ`. -/
theorem absConvex {B : Set E} (hB : IsBoundedDisk B) : AbsConvex ℝ B := ⟨hB.balanced, hB.convex⟩

/-- Scaling a bounded disk by a real scalar yields a bounded disk. -/
theorem smul [ContinuousSMul ℝ E] {B : Set E} (hB : IsBoundedDisk B) (c : ℝ) :
    IsBoundedDisk (c • B) := by
  refine ⟨⟨0, hB.zero_mem, smul_zero c⟩, hB.balanced.smul c, hB.convex.smul c, ?_⟩
  have himg : c • B = (c • ContinuousLinearMap.id ℝ E) '' B := by ext x; simp
  exact himg ▸ hB.isVonNBounded.image (c • ContinuousLinearMap.id ℝ E)

/-- The Minkowski sum of two bounded disks is a bounded disk when addition is continuous. -/
theorem add [ContinuousAdd E] {B₁ B₂ : Set E} (hB₁ : IsBoundedDisk B₁) (hB₂ : IsBoundedDisk B₂) :
    IsBoundedDisk (B₁ + B₂) :=
  ⟨⟨0, hB₁.zero_mem, 0, hB₂.zero_mem, zero_add 0⟩, hB₁.balanced.add hB₂.balanced,
    hB₁.convex.add hB₂.convex, hB₁.isVonNBounded.add hB₂.isVonNBounded⟩

/-- The intersection of two bounded disks is a bounded disk. -/
theorem inter {B₁ B₂ : Set E} (hB₁ : IsBoundedDisk B₁) (hB₂ : IsBoundedDisk B₂) :
    IsBoundedDisk (B₁ ∩ B₂) :=
  ⟨⟨hB₁.zero_mem, hB₂.zero_mem⟩, hB₁.balanced.inter hB₂.balanced, hB₁.convex.inter hB₂.convex,
    hB₁.isVonNBounded.subset inter_subset_left⟩

/-- Image of a bounded disk under a linear map whose image on `B` is von Neumann bounded. -/
theorem image_linearMap {B : Set E} (hB : IsBoundedDisk B) (T : E →ₗ[ℝ] F)
    (hTB : IsVonNBounded ℝ (T '' B)) : IsBoundedDisk (T '' B) := by
  refine ⟨⟨0, hB.zero_mem, map_zero T⟩, balanced_iff_smul_mem.mpr ?_,
    hB.convex.linear_image T, hTB⟩
  rintro c hc _ ⟨x, hx, rfl⟩
  exact ⟨c • x, hB.balanced.smul_mem hc hx, map_smul T c x⟩

/-- The image of a bounded disk under a continuous linear map is a bounded disk. -/
theorem image {B : Set E} (hB : IsBoundedDisk B) (T : E →L[ℝ] F) : IsBoundedDisk (T '' B) :=
  hB.image_linearMap T.toLinearMap (hB.isVonNBounded.image T)

/-- In a `T1Space` real TVS, the closure of a bounded disk is a closed bounded disk. -/
theorem closure [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T1Space E] {B : Set E}
    (hB : IsBoundedDisk B) : IsClosedBoundedDisk (_root_.closure B) :=
  { zero_mem := subset_closure hB.zero_mem, balanced := hB.balanced.closure,
    convex := hB.convex.closure, isVonNBounded := hB.isVonNBounded.closure,
    isClosed := isClosed_closure }

end IsBoundedDisk

namespace IsClosedBoundedDisk

/-- Underlying bounded disk of a closed bounded disk. -/
theorem isBoundedDisk {B : Set E} (hB : IsClosedBoundedDisk B) : IsBoundedDisk B :=
    hB.toIsBoundedDisk

/-- A closed bounded disk is nonempty. -/
theorem nonempty {B : Set E} (hB : IsClosedBoundedDisk B) : B.Nonempty :=
    hB.toIsBoundedDisk.nonempty

/-- A closed bounded disk is absolutely convex over `ℝ`. -/
theorem absConvex {B : Set E} (hB : IsClosedBoundedDisk B) : AbsConvex ℝ B :=
    hB.toIsBoundedDisk.absConvex

/-- Scaling a closed bounded disk by a nonzero real scalar yields a closed bounded disk. -/
theorem smul_ne_zero [ContinuousSMul ℝ E] {B : Set E} (hB : IsClosedBoundedDisk B) {c : ℝ}
    (hc : c ≠ 0) : IsClosedBoundedDisk (c • B) :=
  { toIsBoundedDisk := hB.isBoundedDisk.smul c
    isClosed := isClosedMap_smul_of_ne_zero hc B hB.isClosed }

/-- In a `T1Space` real TVS, scaling a closed bounded disk by any real scalar preserves it. -/
theorem smul [ContinuousSMul ℝ E] [T1Space E] {B : Set E} (hB : IsClosedBoundedDisk B) (c : ℝ) :
    IsClosedBoundedDisk (c • B) := by
  rcases eq_or_ne c 0 with rfl | hc
  · refine { toIsBoundedDisk := hB.isBoundedDisk.smul 0, isClosed := ?_ }
    rw [zero_smul_set hB.nonempty]; exact isClosed_singleton
  · exact hB.smul_ne_zero hc

/-- The intersection of two closed bounded disks is a closed bounded disk. -/
theorem inter {B₁ B₂ : Set E} (hB₁ : IsClosedBoundedDisk B₁) (hB₂ : IsClosedBoundedDisk B₂) :
    IsClosedBoundedDisk (B₁ ∩ B₂) :=
  { toIsBoundedDisk := hB₁.isBoundedDisk.inter hB₂.isBoundedDisk
    isClosed := hB₁.isClosed.inter hB₂.isClosed }

end IsClosedBoundedDisk

/-- In a `T1Space` locally convex real TVS, `closedAbsConvexHull ℝ (insert 0 s)` is a closed
bounded disk for every von Neumann bounded set `s`. -/
theorem isClosedBoundedDisk_closedAbsConvexHull_insert_zero [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T1Space E] {s : Set E}
    (hs : IsVonNBounded ℝ s) : IsClosedBoundedDisk (closedAbsConvexHull ℝ (insert (0 : E) s)) := by
  rw [closedAbsConvexHull_eq_closure_absConvexHull]
  exact (⟨subset_absConvexHull (mem_insert 0 s), balanced_absConvexHull, convex_absConvexHull,
    (hs.insert 0).absConvexHull⟩ : IsBoundedDisk _).closure

/-- Every von Neumann bounded subset `s` of a `T1Space` locally convex real TVS is contained in the
closed bounded disk `closedAbsConvexHull ℝ (insert 0 s)`. -/
theorem exists_isClosedBoundedDisk_superset [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T1Space E] {s : Set E} (hs : IsVonNBounded ℝ s) :
    ∃ B : Set E, IsClosedBoundedDisk B ∧ s ⊆ B :=
  ⟨closedAbsConvexHull ℝ (insert (0 : E) s),
    isClosedBoundedDisk_closedAbsConvexHull_insert_zero hs,
    (subset_insert (0 : E) s).trans subset_closedAbsConvexHull⟩

end BoundedDisk

section DiskSpanAlgebraic
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Nominal linear span `E_B = Submodule.span ℝ B` equipped with the Minkowski gauge of `B`. -/
def DiskSpan (B : Set E) : Type _ := ↥(Submodule.span ℝ B)

namespace DiskSpan

/-- Additive commutative group structure on `DiskSpan B`. -/
instance instAddCommGroup (B : Set E) : AddCommGroup (DiskSpan B) :=
  inferInstanceAs (AddCommGroup ↥(Submodule.span ℝ B))

/-- Real vector space structure on `DiskSpan B`. -/
instance instModule (B : Set E) : Module ℝ (DiskSpan B) :=
  inferInstanceAs (Module ℝ ↥(Submodule.span ℝ B))

/-- Canonical `ℝ`-linear equivalence between `DiskSpan B` and `↥(Submodule.span ℝ B)`. -/
def equivSubmodule (B : Set E) : DiskSpan B ≃ₗ[ℝ] Submodule.span ℝ B :=
  LinearEquiv.refl ℝ ↥(Submodule.span ℝ B)

/-- Coercion from `DiskSpan B` into the ambient vector space `E`. -/
instance instCoeOut (B : Set E) : CoeOut (DiskSpan B) E := ⟨fun x ↦ (equivSubmodule B x : E)⟩

/-- Algebraic linear inclusion `DiskSpan B →ₗ[ℝ] E`. -/
def inclusionLinear (B : Set E) : DiskSpan B →ₗ[ℝ] E :=
  (Submodule.span ℝ B).subtype.comp (equivSubmodule B).toLinearMap

/-- Evaluation of `DiskSpan.inclusionLinear B` as ambient coercion. -/
@[simp, grind =] theorem inclusionLinear_apply (B : Set E) (x : DiskSpan B) :
    inclusionLinear B x = (x : E) := rfl

/-- Coercion of `0 : DiskSpan B` to `E` is `0`. -/
@[simp] theorem coe_zero (B : Set E) : ((0 : DiskSpan B) : E) = 0 := rfl

/-- Coercion of a sum in `DiskSpan B` to `E`. -/
@[simp] theorem coe_add (B : Set E) (x y : DiskSpan B) :
    ((x + y : DiskSpan B) : E) = (x : E) + (y : E) := rfl

/-- Coercion of a negation in `DiskSpan B` to `E`. -/
@[simp] theorem coe_neg (B : Set E) (x : DiskSpan B) : ((-x : DiskSpan B) : E) = -(x : E) := rfl

/-- Coercion of a difference in `DiskSpan B` to `E`. -/
@[simp] theorem coe_sub (B : Set E) (x y : DiskSpan B) :
    ((x - y : DiskSpan B) : E) = (x : E) - (y : E) := rfl

/-- Coercion of a scalar multiple in `DiskSpan B` to `E`. -/
@[simp] theorem coe_smul (B : Set E) (c : ℝ) (x : DiskSpan B) :
    ((c • x : DiskSpan B) : E) = c • (x : E) := rfl

/-- Every element of `DiskSpan B` belongs to `Submodule.span ℝ B`. -/
theorem coe_mem (B : Set E) (x : DiskSpan B) : (x : E) ∈ Submodule.span ℝ B :=
  (equivSubmodule B x).property

/-- Extensionality for `DiskSpan B` via coercion to the ambient space `E`. -/
@[ext] theorem ext {B : Set E} {x y : DiskSpan B} (h : (x : E) = (y : E)) : x = y :=
  (equivSubmodule B).injective (Subtype.ext h)

/-- Places an element `x ∈ Submodule.span ℝ B` into `DiskSpan B`. -/
def ofMem (B : Set E) {x : E} (hx : x ∈ Submodule.span ℝ B) : DiskSpan B :=
  (equivSubmodule B).symm ⟨x, hx⟩

/-- Coercion of `DiskSpan.ofMem B hx` recovers `x`. -/
@[simp, grind =] theorem coe_ofMem (B : Set E) {x : E} (hx : x ∈ Submodule.span ℝ B) :
    ((ofMem B hx : DiskSpan B) : E) = x := rfl

/-- `DiskSpan B` is nontrivial whenever `B` contains a nonzero vector. -/
theorem nontrivial_of_exists_ne_zero {B : Set E} (hB : ∃ x ∈ B, x ≠ 0) :
    Nontrivial (DiskSpan B) := by
  rcases hB with ⟨x, hxB, hx0⟩
  exact ⟨0, ofMem B (Submodule.subset_span hxB), fun h ↦
    hx0 (congr_arg (fun z : DiskSpan B ↦ (z : E)) h.symm)⟩

/-- Minkowski-gauge norm functional `‖x‖ = gauge B (x : E)` on `DiskSpan B`. -/
noncomputable instance instNorm (B : Set E) : Norm (DiskSpan B) := ⟨fun x ↦ gauge B (x : E)⟩

/-- Norm on `DiskSpan B` expressed directly via the Minkowski gauge `gauge B`. -/
@[simp, grind =] theorem norm_def (B : Set E) (x : DiskSpan B) : ‖x‖ = gauge B (x : E) := rfl

/-- For `0 ≤ r` and `(x : E) ∈ r • B`, `‖x‖ ≤ r` in `DiskSpan B`. -/
theorem norm_le_of_mem_smul {B : Set E} {x : DiskSpan B} {r : ℝ} (hr : 0 ≤ r)
    (hx : (x : E) ∈ r • B) : ‖x‖ ≤ r := gauge_le_of_mem hr hx

/-- Every `x : DiskSpan B` with `(x : E) ∈ B` satisfies `‖x‖ ≤ 1`. -/
theorem norm_le_one_of_mem {B : Set E} {x : DiskSpan B} (hx : (x : E) ∈ B) : ‖x‖ ≤ 1 :=
  gauge_le_one_of_mem hx

private lemma exists_pos_mem_smul_of_mem_span {B : Set E} (h0 : (0 : E) ∈ B) (hb : Balanced ℝ B)
    (hc : Convex ℝ B) {v : E} (hv : v ∈ Submodule.span ℝ B) : ∃ R : ℝ, 0 < R ∧ v ∈ R • B := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_pos, ⟨x, hx, one_smul ℝ x⟩⟩
  | zero => exact ⟨1, one_pos, ⟨0, h0, smul_zero (1 : ℝ)⟩⟩
  | add _ _ _ _ ihx ihy =>
    rcases ihx with ⟨R₁, hR₁, hxB⟩; rcases ihy with ⟨R₂, hR₂, hyB⟩
    exact ⟨R₁ + R₂, add_pos hR₁ hR₂, hc.add_smul hR₁.le hR₂.le ▸ add_mem_add hxB hyB⟩
  | smul a _ _ ihx =>
    rcases ihx with ⟨R, hR, z, hz, rfl⟩
    refine ⟨(|a| + 1) * R, mul_pos (by positivity) hR, hb.smul_mono ?_ ⟨z, hz, mul_smul a R z⟩⟩
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hR, abs_of_pos (by positivity : 0 < |a| + 1)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hR.le

private lemma absorbent_preimage_subtype_of_balanced_convex {B : Set E} (h0 : (0 : E) ∈ B)
    (hb : Balanced ℝ B) (hc : Convex ℝ B) :
    Absorbent ℝ ((Submodule.span ℝ B).subtype ⁻¹' B) := by
  intro x
  rcases exists_pos_mem_smul_of_mem_span h0 hb hc x.property with ⟨R, hR, b, hbB, hxb⟩
  have hbal : Balanced ℝ ((Submodule.span ℝ B).subtype ⁻¹' B) :=
    hb.mulActionHom_preimage (Submodule.span ℝ B).subtype.toMulActionHom
  refine Absorbs.of_norm ⟨R, fun a ha ↦ singleton_subset_iff.mpr ?_⟩
  exact hbal.smul_mono (by simpa [Real.norm_eq_abs, abs_of_pos hR] using ha)
    ⟨⟨b, Submodule.subset_span hbB⟩, hbB, Subtype.ext hxb⟩

end DiskSpan

/-- If `T : E →ₗ[ℝ] F` satisfies `T '' B ⊆ c • D`, then `T` maps `Submodule.span ℝ B` into
`Submodule.span ℝ D`. -/
theorem span_map_le_of_image_subset_smul {B : Set E} {D : Set F} {T : E →ₗ[ℝ] F} {c : ℝ}
    (hTD : T '' B ⊆ c • D) :
    Submodule.map T (Submodule.span ℝ B) ≤ Submodule.span ℝ D := by
  rw [LinearMap.map_span]
  refine Submodule.span_le.mpr (hTD.trans ?_)
  rintro _ ⟨d, hd, rfl⟩; exact (Submodule.span ℝ D).smul_mem c (Submodule.subset_span hd)

end DiskSpanAlgebraic

section DiskSpanTopological
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

namespace DiskSpan

/-- For a bounded disk `B ⊆ E`, `(Submodule.span ℝ B).subtype ⁻¹' B` is absorbent in `E_B`. -/
theorem absorbent_preimage_subtype {B : Set E} (hB : IsBoundedDisk B) :
    Absorbent ℝ ((Submodule.span ℝ B).subtype ⁻¹' B) :=
  absorbent_preimage_subtype_of_balanced_convex hB.zero_mem hB.balanced hB.convex

/-- Minkowski-gauge `SeminormedAddCommGroup` structure on `DiskSpan B` for a bounded disk `B`. -/
noncomputable instance instSeminormedAddCommGroup (B : Set E) [hB : IsBoundedDisk B] :
    SeminormedAddCommGroup (DiskSpan B) :=
  SeminormedAddCommGroup.ofCore (𝕜 := ℝ)
    { norm_nonneg := fun x ↦ gauge_nonneg (x : E)
      norm_triangle := fun x y ↦ by
        have h := gauge_add_le (hB.convex.linear_preimage (Submodule.span ℝ B).subtype)
          (absorbent_preimage_subtype hB) (equivSubmodule B x) (equivSubmodule B y)
        simp only [LinearMap.gauge_preimage] at h
        simpa [norm_def] using h
      norm_smul := fun c x ↦ by simpa [norm_def] using gauge_smul hB.balanced c (x : E) }

/-- Minkowski-gauge `NormedSpace ℝ` structure on `DiskSpan B` for a bounded disk `B`. -/
noncomputable instance instNormedSpace (B : Set E) [hB : IsBoundedDisk B] :
    NormedSpace ℝ (DiskSpan B) where
  norm_smul_le c x := by
    rw [norm_def, norm_def, coe_smul, Real.norm_eq_abs]
    exact (gauge_smul hB.balanced c (x : E)).le

private lemma isVonNBounded_preimage_subtype {B : Set E} (hB : IsVonNBounded ℝ B) :
    IsVonNBounded ℝ ((Submodule.span ℝ B).subtype ⁻¹' B) := by
  intro U hU
  rw [nhds_induced, Filter.mem_comap] at hU; rcases hU with ⟨V, hV, hVU⟩
  rcases (hB hV).exists_pos with ⟨r, _, hrV⟩
  refine Absorbs.of_norm ⟨max r 1, fun a ha x hx ↦ ?_⟩
  have hane : a ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le ((le_max_right r 1).trans ha))
  rcases hrV a ((le_max_left r 1).trans ha) hx with ⟨v, hvV, hxv⟩
  have hv_mem : v ∈ Submodule.span ℝ B := by
    have hmem : a⁻¹ • (x : E) ∈ Submodule.span ℝ B := (Submodule.span ℝ B).smul_mem a⁻¹ x.property
    change a • v = (x : E) at hxv; rwa [← hxv, inv_smul_smul₀ hane] at hmem
  exact ⟨⟨v, hv_mem⟩, hVU hvV, Subtype.ext hxv⟩

/-- In a `T1Space` real TVS, `DiskSpan B` is a `NormedAddCommGroup` under `gauge B`. -/
noncomputable instance instNormedAddCommGroup [T1Space E] (B : Set E) [hB : IsBoundedDisk B] :
    NormedAddCommGroup (DiskSpan B) :=
  { instSeminormedAddCommGroup B with
    eq_of_dist_eq_zero := fun {x y} hxy ↦ by
      change ‖-x + y‖ = 0 at hxy
      rw [norm_def, ← Submodule.coe_subtype, ← LinearMap.gauge_preimage,
        gauge_eq_zero (absorbent_preimage_subtype hB)
          (isVonNBounded_preimage_subtype hB.isVonNBounded)] at hxy
      exact neg_add_eq_zero.mp ((equivSubmodule B).injective hxy) }

/-- If `‖x‖ < r` in `DiskSpan B` for a bounded disk `B`, then `(x : E) ∈ r • B`. -/
theorem norm_lt_imp_mem_smul {B : Set E} [hB : IsBoundedDisk B] {x : DiskSpan B} {r : ℝ}
    (hr : ‖x‖ < r) : (x : E) ∈ r • B := by
  have hr_pos : 0 < r := (gauge_nonneg (x : E)).trans_lt (norm_def B x ▸ hr)
  rw [norm_def, ← Submodule.coe_subtype, ← LinearMap.gauge_preimage] at hr
  rcases exists_lt_of_gauge_lt (absorbent_preimage_subtype hB) hr with ⟨b, hb0, hbr, z, hzB, hxz⟩
  exact hB.balanced.smul_mono
    (by simp [Real.norm_eq_abs, abs_of_pos hb0, abs_of_pos hr_pos, hbr.le])
    ⟨z.val, hzB, congrArg Subtype.val hxz⟩

/-- When `B` is a closed bounded disk in a real TVS with continuous scalar multiplication,
`‖x‖ ≤ 1 ↔ (x : E) ∈ B` for all `x : DiskSpan B`. -/
theorem norm_le_one_iff_mem [ContinuousSMul ℝ E] {B : Set E} [hB : IsBoundedDisk B]
    (hB_closed : IsClosed B) (x : DiskSpan B) : ‖x‖ ≤ 1 ↔ (x : E) ∈ B := by
  refine ⟨fun hx ↦ ?_, norm_le_one_of_mem⟩
  rw [norm_def, ← Submodule.coe_subtype, ← LinearMap.gauge_preimage] at hx
  have hcl : IsClosed ((Submodule.span ℝ B).subtype ⁻¹' B) :=
    hB_closed.preimage continuous_subtypeVal
  have hmem := mem_closure_of_gauge_le_one
    (hB.convex.linear_preimage (Submodule.span ℝ B).subtype)
    hB.zero_mem (absorbent_preimage_subtype hB) hx
  rwa [hcl.closure_eq] at hmem

end DiskSpan

/-- Canonical continuous `ℝ`-linear inclusion `i_B : DiskSpan B →L[ℝ] E`. -/
noncomputable def diskSpanInclusion [IsTopologicalAddGroup E] (B : Set E) [hB : IsBoundedDisk B] :
    DiskSpan B →L[ℝ] E where
  toLinearMap := DiskSpan.inclusionLinear B
  cont := by
    refine continuous_of_continuousAt_zero (DiskSpan.inclusionLinear B) ?_
    rw [continuousAt_def, map_zero]; intro U hU
    rcases (hB.isVonNBounded hU).exists_pos with ⟨r, hr, hrU⟩
    have hrB : B ⊆ r • U := hrU r (by simp [Real.norm_eq_abs, abs_of_pos hr])
    refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (inv_pos.mpr hr)) fun x hx ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hx
    rcases DiskSpan.norm_lt_imp_mem_smul hx with ⟨b, hbB, hxb⟩
    rcases hrB hbB with ⟨u, huU, hbu⟩
    dsimp only at hxb hbu
    rw [Set.mem_preimage, DiskSpan.inclusionLinear_apply, ← hxb, ← hbu, inv_smul_smul₀ hr.ne']
    exact huU

/-- Evaluation of `diskSpanInclusion B` as coercion into `E`. -/
@[simp, grind =] theorem diskSpanInclusion_apply [IsTopologicalAddGroup E] (B : Set E)
    [IsBoundedDisk B] (x : DiskSpan B) : diskSpanInclusion B x = (x : E) := rfl

/-- `diskSpanInclusion B` is injective. -/
theorem diskSpanInclusion_injective [IsTopologicalAddGroup E] (B : Set E) [IsBoundedDisk B] :
    Function.Injective (diskSpanInclusion B) := fun _ _ ↦ DiskSpan.ext

/-- When `B` is a closed bounded disk, `diskSpanInclusion B ⁻¹' B = Metric.closedBall 0 1`. -/
@[simp] theorem preimage_diskSpanInclusion_eq_closedBall [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E]
    {B : Set E} [IsBoundedDisk B] (hB : IsClosed B) :
    diskSpanInclusion B ⁻¹' B = Metric.closedBall (0 : DiskSpan B) 1 := by
  ext x; simpa using (DiskSpan.norm_le_one_iff_mem hB x).symm

/-- If `B ⊆ E` and `D ⊆ F` are bounded disks and `T '' B ⊆ c • D` (`0 ≤ c`), `T` restricts to a
continuous linear operator `DiskSpan B →L[ℝ] DiskSpan D` of norm at most `c`. -/
noncomputable def diskSpanMap {B : Set E} {D : Set F} [IsBoundedDisk B] [IsBoundedDisk D]
    (T : E →ₗ[ℝ] F) {c : ℝ} (hc : 0 ≤ c) (hTD : T '' B ⊆ c • D) :
    DiskSpan B →L[ℝ] DiskSpan D :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ DiskSpan.ofMem D
        (span_map_le_of_image_subset_smul hTD (Submodule.mem_map_of_mem x.coe_mem))
      map_add' := fun x y ↦ DiskSpan.ext (map_add T (x : E) (y : E))
      map_smul' := fun r x ↦ DiskSpan.ext (map_smul T r (x : E)) }
    c fun x ↦ by
      let y : DiskSpan D := DiskSpan.ofMem D
        (span_map_le_of_image_subset_smul hTD (Submodule.mem_map_of_mem x.coe_mem))
      change ‖y‖ ≤ c * ‖x‖
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rcases hc.eq_or_lt with rfl | hc_pos
      · rcases DiskSpan.norm_lt_imp_mem_smul (lt_add_of_pos_right ‖x‖ hε) with ⟨b, hbB, hxb⟩
        rcases hTD ⟨b, hbB, rfl⟩ with ⟨d, _, hdb⟩
        have hy0 : y = 0 := DiskSpan.ext (by
          dsimp only [y, DiskSpan.coe_ofMem, DiskSpan.coe_zero] at hxb hdb ⊢
          rw [← hxb, map_smul, ← hdb, zero_smul, smul_zero])
        simp [hy0, hε.le]
      · rcases DiskSpan.norm_lt_imp_mem_smul (lt_add_of_pos_right ‖x‖ (div_pos hε hc_pos)) with
          ⟨b, hbB, hxb⟩
        rcases hTD ⟨b, hbB, rfl⟩ with ⟨d, hdD, hdb⟩
        have hTx : (y : F) ∈ (c * (‖x‖ + ε / c)) • D := ⟨d, hdD, by
          dsimp only [y, DiskSpan.coe_ofMem] at hxb hdb ⊢
          rw [← hxb, map_smul, ← hdb, smul_smul, mul_comm]⟩
        calc ‖y‖ ≤ c * (‖x‖ + ε / c) := DiskSpan.norm_le_of_mem_smul (by positivity) hTx
          _ = c * ‖x‖ + ε := by rw [mul_add, mul_div_cancel₀ ε hc_pos.ne']

/-- Coercion of `diskSpanMap T hc hTD x` agrees with `T (x : E)`. -/
@[simp, grind =] theorem coe_diskSpanMap {B : Set E} {D : Set F} [IsBoundedDisk B]
    [IsBoundedDisk D]
    (T : E →ₗ[ℝ] F) {c : ℝ} (hc : 0 ≤ c) (hTD : T '' B ⊆ c • D) (x : DiskSpan B) :
    ((diskSpanMap T hc hTD x : DiskSpan D) : F) = T (x : E) := rfl

/-- The restricted operator `diskSpanMap T hc hTD` has operator norm at most `c`. -/
theorem norm_diskSpanMap_le {B : Set E} {D : Set F} [IsBoundedDisk B] [IsBoundedDisk D]
    (T : E →ₗ[ℝ] F) {c : ℝ} (hc : 0 ≤ c) (hTD : T '' B ⊆ c • D) :
    ‖diskSpanMap T hc hTD‖ ≤ c := LinearMap.mkContinuous_norm_le _ hc _


end DiskSpanTopological

section BanachDiskAndMackeyDefs
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- A **Banach disk** (`IsBanachDisk B`) is a bounded disk with complete `DiskSpan B`. -/
class IsBanachDisk (B : Set E) : Prop extends IsBoundedDisk B where
  /-- Completeness of the Minkowski-gauge span `DiskSpan B`. -/
  completeSpace : CompleteSpace (DiskSpan B)

/-- Characterization of `IsBanachDisk`. -/
@[simp, grind =] theorem isBanachDisk_iff {B : Set E} :
    IsBanachDisk B ↔ ∃ _ : IsBoundedDisk B, CompleteSpace (DiskSpan B) :=
  ⟨fun h ↦ ⟨h.toIsBoundedDisk, h.completeSpace⟩,
    fun ⟨hB, hcomp⟩ ↦ { toIsBoundedDisk := hB, completeSpace := hcomp }⟩

/-- Underlying bounded disk of a Banach disk. -/
theorem IsBanachDisk.isBoundedDisk {B : Set E} (hB : IsBanachDisk B) : IsBoundedDisk B :=
    hB.toIsBoundedDisk

/-- `DiskSpan B` is a `CompleteSpace` whenever `B` is a Banach disk. -/
instance DiskSpan.instCompleteSpace (B : Set E) [hB : IsBanachDisk B] :
    CompleteSpace (DiskSpan B) := hB.completeSpace

/-- A family `u : α → E` **Mackey-converges** to `x ∈ E` along `l` (`MackeyTendsto u l x`) if
`u a - x ∈ lam a • B` eventually for some bounded disk `B ⊆ E` and `lam : α → ℝ` tending to `0`. -/
def MackeyTendsto {α : Type*} (u : α → E) (l : Filter α) (x : E) : Prop :=
  ∃ B : Set E, IsBoundedDisk B ∧
    ∃ lam : α → ℝ, Tendsto lam l (𝓝 0) ∧ ∀ᶠ a in l, u a - x ∈ lam a • B

/-- Characterization of `MackeyTendsto`. -/
@[simp, grind =] theorem mackeyTendsto_iff {α : Type*} {u : α → E} {l : Filter α} {x : E} :
    MackeyTendsto u l x ↔
      ∃ B : Set E, IsBoundedDisk B ∧
        ∃ lam : α → ℝ, Tendsto lam l (𝓝 0) ∧ ∀ᶠ a in l, u a - x ∈ lam a • B := Iff.rfl

/-- A sequence `u : ℕ → E` is a **Mackey–Cauchy sequence** (`IsMackeyCauchySeq u`) if
`u n - u m ∈ μ (min n m) • B` for all `n, m : ℕ` for some bounded disk `B` and `μ → 0`. -/
def IsMackeyCauchySeq (u : ℕ → E) : Prop :=
  ∃ B : Set E, IsBoundedDisk B ∧
    ∃ μ : ℕ → ℝ, Tendsto μ atTop (𝓝 0) ∧ ∀ n m : ℕ, u n - u m ∈ μ (min n m) • B

/-- Characterization of `IsMackeyCauchySeq`. -/
@[simp, grind =] theorem isMackeyCauchySeq_iff {u : ℕ → E} :
    IsMackeyCauchySeq u ↔
      ∃ B : Set E, IsBoundedDisk B ∧
        ∃ μ : ℕ → ℝ, Tendsto μ atTop (𝓝 0) ∧ ∀ n m : ℕ, u n - u m ∈ μ (min n m) • B := Iff.rfl

/-- Mackey convergence implies topological convergence in any topological additive group. -/
theorem MackeyTendsto.tendsto [IsTopologicalAddGroup E] {α : Type*} {u : α → E} {l : Filter α}
    {x : E} (h : MackeyTendsto u l x) : Tendsto u l (𝓝 x) := by
  rcases h with ⟨B, hB, lam, hlam, hmem⟩
  classical
  let b : α → E := fun a ↦ if ha : u a - x ∈ lam a • B then Classical.choose ha else 0
  have hbB : ∀ a, b a ∈ B := fun a ↦ by
    by_cases ha : u a - x ∈ lam a • B
    · simpa [b, dite_eq_left ha] using (Classical.choose_spec ha).1
    · simp [b, dite_eq_right ha, hB.zero_mem]
  have hsmul := hB.isVonNBounded.smul_tendsto_zero (Eventually.of_forall hbB) hlam
  have hsub : Tendsto (fun a ↦ u a - x) l (𝓝 0) := hsmul.congr'
    (by filter_upwards [hmem] with a ha; simpa [b, dite_eq_left ha] using
      (Classical.choose_spec ha).2)
  simpa using hsub.add (tendsto_const_nhds (x := x))

/-- Linear maps preserving von Neumann bounded sets preserve Mackey–Cauchy sequences. -/
theorem IsMackeyCauchySeq.map_linearMap {u : ℕ → E} (hu : IsMackeyCauchySeq u) (T : E →ₗ[ℝ] F)
    (hT : ∀ S : Set E, IsVonNBounded ℝ S → IsVonNBounded ℝ (T '' S)) :
    IsMackeyCauchySeq (fun n ↦ T (u n)) := by
  rcases hu with ⟨B, hB, μ, hμ, hmem⟩
  refine ⟨T '' B, hB.image_linearMap T (hT B hB.isVonNBounded), μ, hμ, fun n m ↦ ?_⟩
  rcases hmem n m with ⟨b, hbB, hnm⟩
  exact ⟨T b, mem_image_of_mem T hbB, by dsimp only at hnm ⊢; rw [← map_sub, ← map_smul, hnm]⟩

/-- Continuous linear maps preserve Mackey–Cauchy sequences. -/
theorem IsMackeyCauchySeq.map {u : ℕ → E} (hu : IsMackeyCauchySeq u) (T : E →L[ℝ] F) :
    IsMackeyCauchySeq (fun n ↦ T (u n)) :=
  hu.map_linearMap T.toLinearMap fun _ hS ↦ hS.image T

end BanachDiskAndMackeyDefs

section ConvenientSpaceDef

/-- A real TVS `E` is a **convenient space** (`ConvenientSpace E`) if every closed bounded disk
in `E` is a Banach disk. -/
class ConvenientSpace (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] : Prop where
  /-- Every closed bounded disk in `E` is a Banach disk. -/
  isBanachDisk_of_isClosedBoundedDisk : ∀ ⦃B : Set E⦄, IsClosedBoundedDisk B → IsBanachDisk B

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Characterization of `ConvenientSpace E` via Banach disks. -/
theorem convenientSpace_iff :
    ConvenientSpace E ↔ ∀ ⦃B : Set E⦄, IsClosedBoundedDisk B → IsBanachDisk B :=
  ⟨fun h ↦ h.isBanachDisk_of_isClosedBoundedDisk, fun h ↦ ⟨h⟩⟩

/-- In a `ConvenientSpace`, every closed bounded disk is a Banach disk. -/
instance instIsBanachDiskOfConvenientSpace [ConvenientSpace E] (B : Set E)
    [hB : IsClosedBoundedDisk B] : IsBanachDisk B :=
  ConvenientSpace.isBanachDisk_of_isClosedBoundedDisk hB

end ConvenientSpaceDef

section CauchyBridge
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

private lemma cauchySeq_exists_pos_null_mem_smul {B : Set E} [IsBoundedDisk B]
    {v : ℕ → DiskSpan B} (hv : CauchySeq v) :
    ∃ μ : ℕ → ℝ, (∀ k, 0 < μ k) ∧ Tendsto μ atTop (𝓝 0) ∧
      ∀ n m : ℕ, ((v n - v m : DiskSpan B) : E) ∈ μ (min n m) • B := by
  rcases hv.isBounded_range.exists_pos_norm_le with ⟨C, _, hC⟩
  let tailSet : ℕ → Set ℝ := fun k ↦
    (fun p : ℕ × ℕ ↦ ‖v p.1 - v p.2‖) '' {p : ℕ × ℕ | k ≤ p.1 ∧ k ≤ p.2}
  have htail_ne : ∀ k, (tailSet k).Nonempty :=
    fun k ↦ ⟨‖v k - v k‖, (k, k), ⟨le_rfl, le_rfl⟩, rfl⟩
  have htail_bdd : ∀ k, BddAbove (tailSet k) := fun k ↦ ⟨2 * C, by
    rintro _ ⟨⟨n, m⟩, _, rfl⟩
    calc ‖v n - v m‖ ≤ ‖v n‖ + ‖v m‖ := norm_sub_le _ _
      _ ≤ 2 * C := by linarith [hC (v n) ⟨n, rfl⟩, hC (v m) ⟨m, rfl⟩]⟩
  let μ : ℕ → ℝ := fun k ↦ sSup (tailSet k) + 1 / ((k : ℝ) + 1)
  have hsup_nonneg : ∀ k, 0 ≤ sSup (tailSet k) := fun k ↦
    (norm_nonneg (v k - v k)).trans (le_csSup (htail_bdd k) ⟨(k, k), ⟨le_rfl, le_rfl⟩, rfl⟩)
  have hμ_pos : ∀ k, 0 < μ k := fun k ↦ by have := hsup_nonneg k; dsimp only [μ]; positivity
  refine ⟨μ, hμ_pos, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_,
    fun n m ↦ DiskSpan.norm_lt_imp_mem_smul ?_⟩
  · obtain ⟨K₁, hK₁⟩ := Metric.cauchySeq_iff.mp hv (ε / 3) (by positivity)
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0)) (ε / 3) (by positivity)
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have hsup_le : sSup (tailSet k) ≤ ε / 3 := by
      refine csSup_le (htail_ne k) ?_; rintro _ ⟨⟨n, m⟩, ⟨hn, hm⟩, rfl⟩
      have hlt := hK₁ n ((le_max_left _ _).trans hk |>.trans hn)
        m ((le_max_left _ _).trans hk |>.trans hm)
      rw [dist_eq_norm] at hlt; exact hlt.le
    have hinv_lt := hK₂ k ((le_max_right _ _).trans hk)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hinv_lt
    rw [Real.dist_eq, sub_zero, abs_of_pos (hμ_pos k)]; dsimp only [μ]; linarith
  · have hle : ‖v n - v m‖ ≤ sSup (tailSet (min n m)) :=
      le_csSup (htail_bdd _) ⟨(n, m), ⟨min_le_left n m, min_le_right n m⟩, rfl⟩
    dsimp only [μ]; linarith [show (0 : ℝ) < 1 / (((min n m : ℕ) : ℝ) + 1) by positivity]

private lemma tendsto_of_cauchySeq_of_tendsto_coe [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {B : Set E} [hB : IsBoundedDisk B] (hB_closed : IsClosed B) {v : ℕ → DiskSpan B}
    (hv : CauchySeq v) {x : E} (hx : Tendsto (fun n ↦ (v n : E)) atTop (𝓝 x)) :
    ∃ hx_mem : x ∈ Submodule.span ℝ B, Tendsto v atTop (𝓝 (DiskSpan.ofMem B hx_mem)) := by
  obtain ⟨μ, hμ_pos, hμ_tendsto, hmem⟩ := cauchySeq_exists_pos_null_mem_smul hv
  have hBc : IsClosedBoundedDisk B := { toIsBoundedDisk := hB, isClosed := hB_closed }
  have hdiff : ∀ n : ℕ, (v n : E) - x ∈ μ n • B := fun n ↦
    ((hBc.smul_ne_zero (hμ_pos n).ne').isClosed).mem_of_tendsto (tendsto_const_nhds.sub hx)
      ((eventually_ge_atTop n).mono fun m hm ↦ by simpa [Nat.min_eq_left hm] using hmem n m)
  have hx_mem : x ∈ Submodule.span ℝ B := by
    rcases hdiff 0 with ⟨b, hbB, hb0⟩; dsimp only at hb0
    rw [eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hb0.symm).symm]
    exact (Submodule.span ℝ B).sub_mem (v 0).coe_mem
      ((Submodule.span ℝ B).smul_mem _ (Submodule.subset_span hbB))
  exact ⟨hx_mem, tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ DiskSpan.norm_le_of_mem_smul (hμ_pos n).le (by simpa [DiskSpan.coe_sub] using hdiff n))
    hμ_tendsto)⟩

end CauchyBridge

section ConvenientCharacterizations
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T1Space E]

/-- **Kriegl–Michor Characterization of Convenient Spaces**: in a Hausdorff locally convex real
topological vector space `E`, the following five conditions are equivalent (`List.TFAE`):
1. `ConvenientSpace E` (every closed bounded disk in `E` is a Banach disk);
2. every Mackey–Cauchy sequence in `E` Mackey-converges in `E`;
3. every Mackey–Cauchy sequence in `E` converges topologically in `E`;
4. every bounded disk `B ⊆ E` is contained in a Banach disk `D ⊆ E`;
5. every von Neumann bounded subset `S ⊆ E` is contained in a Banach disk `D ⊆ E`. -/
theorem convenientSpace_tfae :
    List.TFAE
      [ ConvenientSpace E,
        ∀ u : ℕ → E, IsMackeyCauchySeq u → ∃ x : E, MackeyTendsto u atTop x,
        ∀ u : ℕ → E, IsMackeyCauchySeq u → ∃ x : E, Tendsto u atTop (𝓝 x),
        ∀ B : Set E, IsBoundedDisk B → ∃ D : Set E, IsBanachDisk D ∧ B ⊆ D,
        ∀ S : Set E, IsVonNBounded ℝ S → ∃ D : Set E, IsBanachDisk D ∧ S ⊆ D ] := by
  tfae_have 1 → 4 := fun h B hB ↦
    ⟨closure B, h.isBanachDisk_of_isClosedBoundedDisk hB.closure, subset_closure⟩
  tfae_have 4 → 5 := fun h S hS ↦ by
    obtain ⟨B, hB, hSB⟩ := exists_isClosedBoundedDisk_superset hS
    obtain ⟨D, hD, hBD⟩ := h B hB.isBoundedDisk
    exact ⟨D, hD, hSB.trans hBD⟩
  tfae_have 5 → 4 := fun h B hB ↦ h B hB.isVonNBounded
  tfae_have 5 → 2 := fun h u hu ↦ by
    rcases hu with ⟨B₀, hB₀, μ, hμ, hmem⟩
    obtain ⟨D, hD, hsub⟩ := h (insert (u 0) B₀) (hB₀.isVonNBounded.insert (u 0))
    have : IsBanachDisk D := hD
    have hu0_D : u 0 ∈ D := hsub (mem_insert (u 0) B₀)
    have hB₀_D : B₀ ⊆ D := (subset_insert (u 0) B₀).trans hsub
    have hun_span : ∀ n : ℕ, u n ∈ Submodule.span ℝ D := fun n ↦ by
      rcases hmem n 0 with ⟨b, hbB₀, hnb⟩; dsimp only at hnb
      rw [eq_add_of_sub_eq' hnb.symm]
      exact (Submodule.span ℝ D).add_mem (Submodule.subset_span hu0_D)
        ((Submodule.span ℝ D).smul_mem _ (Submodule.subset_span (hB₀_D hbB₀)))
    let v : ℕ → DiskSpan D := fun n ↦ DiskSpan.ofMem D (hun_span n)
    have hv_cauchy : CauchySeq v := by
      refine cauchySeq_of_le_tendsto_0' (fun k ↦ |μ k|) (fun n m hnm ↦ ?_) (by simpa using hμ.abs)
      rw [dist_eq_norm]
      have h1 : ((v n - v m : DiskSpan D) : E) ∈ μ n • D := by
        simpa [v, Nat.min_eq_left hnm] using smul_set_mono hB₀_D (hmem n m)
      exact DiskSpan.norm_le_of_mem_smul (abs_nonneg _)
        (hD.balanced.smul_mono (by simp [Real.norm_eq_abs]) h1)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hv_cauchy
    refine ⟨(y : E), D, hD.isBoundedDisk,
      fun n ↦ ‖v n - y‖ + (1 / 2 : ℝ) ^ n, ?_, Eventually.of_forall fun n ↦ ?_⟩
    · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hy).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num))
    · simpa [v] using DiskSpan.norm_lt_imp_mem_smul
        (lt_add_of_pos_right ‖v n - y‖ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n))
  tfae_have 2 → 3 := fun h u hu ↦ let ⟨x, hx⟩ := h u hu; ⟨x, hx.tendsto⟩
  tfae_have 3 → 1 := fun h ↦
    ⟨fun B hB ↦ by
      have : IsClosedBoundedDisk B := hB
      refine { toIsBoundedDisk := hB.isBoundedDisk, completeSpace := ?_ }
      refine Metric.complete_of_cauchySeq_tendsto fun v hv ↦ ?_
      obtain ⟨μ, _, hμ, hmem⟩ := cauchySeq_exists_pos_null_mem_smul hv
      obtain ⟨x, hx⟩ := h _ ⟨B, hB.isBoundedDisk, μ, hμ, hmem⟩
      obtain ⟨hx_mem, hlim⟩ := tendsto_of_cauchySeq_of_tendsto_coe hB.isClosed hv hx
      exact ⟨DiskSpan.ofMem B hx_mem, hlim⟩⟩
  tfae_finish

/-- `ConvenientSpace E` holds iff every Mackey–Cauchy sequence Mackey-converges in `E`. -/
theorem convenientSpace_iff_forall_isMackeyCauchySeq_mackeyTendsto :
    ConvenientSpace E ↔ ∀ u : ℕ → E, IsMackeyCauchySeq u → ∃ x : E, MackeyTendsto u atTop x :=
  (convenientSpace_tfae (E := E)).out 1 2

/-- `ConvenientSpace E` holds iff every Mackey–Cauchy sequence converges topologically in `E`. -/
theorem convenientSpace_iff_forall_isMackeyCauchySeq_tendsto :
    ConvenientSpace E ↔ ∀ u : ℕ → E, IsMackeyCauchySeq u → ∃ x : E, Tendsto u atTop (𝓝 x) :=
  (convenientSpace_tfae (E := E)).out 1 3

/-- `ConvenientSpace E` holds iff every bounded disk in `E` lies in a Banach disk. -/
theorem convenientSpace_iff_forall_isBoundedDisk_subset_isBanachDisk :
    ConvenientSpace E ↔ ∀ B : Set E, IsBoundedDisk B → ∃ D : Set E, IsBanachDisk D ∧ B ⊆ D :=
  (convenientSpace_tfae (E := E)).out 1 4

/-- `ConvenientSpace E` holds iff every von Neumann bounded set in `E` lies in a Banach disk. -/
theorem convenientSpace_iff_forall_isVonNBounded_subset_isBanachDisk :
    ConvenientSpace E ↔ ∀ S : Set E, IsVonNBounded ℝ S → ∃ D : Set E, IsBanachDisk D ∧ S ⊆ D :=
  (convenientSpace_tfae (E := E)).out 1 5

/-- Mackey and topological convergence of Mackey–Cauchy sequences are equivalent in `E`. -/
theorem forall_isMackeyCauchySeq_mackeyTendsto_iff_tendsto :
    (∀ u : ℕ → E, IsMackeyCauchySeq u → ∃ x : E, MackeyTendsto u atTop x) ↔
      (∀ u : ℕ → E, IsMackeyCauchySeq u → ∃ x : E, Tendsto u atTop (𝓝 x)) :=
  (convenientSpace_tfae (E := E)).out 2 3

/-- Banach-disk supersets of bounded disks and of von Neumann bounded sets are equivalent in `E`. -/
theorem forall_isBoundedDisk_subset_isBanachDisk_iff_forall_isVonNBounded :
    (∀ B : Set E, IsBoundedDisk B → ∃ D : Set E, IsBanachDisk D ∧ B ⊆ D) ↔
      (∀ S : Set E, IsVonNBounded ℝ S → ∃ D : Set E, IsBanachDisk D ∧ S ⊆ D) :=
  (convenientSpace_tfae (E := E)).out 4 5

end ConvenientCharacterizations

section PermanenceAndNormed

/-- Every sequentially complete real uniform TVS is a `ConvenientSpace`. -/
theorem ConvenientSpace.of_seqComplete {E : Type*} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E]
    (hseq : ∀ u : ℕ → E, CauchySeq u → ∃ x : E, Tendsto u atTop (𝓝 x)) : ConvenientSpace E := by
  refine ⟨fun B hB ↦ ?_⟩
  have : IsClosedBoundedDisk B := hB
  refine { toIsBoundedDisk := hB.isBoundedDisk, completeSpace := ?_ }
  refine Metric.complete_of_cauchySeq_tendsto fun v hv ↦ ?_
  obtain ⟨x, hx⟩ := hseq _ ((diskSpanInclusion B).uniformContinuous.comp_cauchySeq hv)
  obtain ⟨hx_mem, hlim⟩ := tendsto_of_cauchySeq_of_tendsto_coe hB.isClosed hv hx
  exact ⟨DiskSpan.ofMem B hx_mem, hlim⟩

/-- Every complete real uniform TVS is a `ConvenientSpace`. -/
theorem CompleteSpace.convenientSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E] [CompleteSpace E] :
    ConvenientSpace E :=
  ConvenientSpace.of_seqComplete fun _ hu ↦ cauchySeq_tendsto_of_complete hu

/-- Arbitrary products `∀ i, E i` of Hausdorff locally convex convenient spaces are convenient. -/
theorem ConvenientSpace.pi {ι : Type*} {E : ι → Type*} [∀ i, AddCommGroup (E i)]
    [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalAddGroup (E i)]
    [∀ i, ContinuousSMul ℝ (E i)] [∀ i, LocallyConvexSpace ℝ (E i)] [∀ i, T1Space (E i)]
    (hE : ∀ i, ConvenientSpace (E i)) : ConvenientSpace (∀ i, E i) := by
  have : ∀ i, T2Space (E i) := fun _ ↦ inferInstance
  rw [convenientSpace_iff_forall_isMackeyCauchySeq_tendsto]; intro u hu
  choose x hx using fun i : ι ↦ convenientSpace_iff_forall_isMackeyCauchySeq_tendsto.mp (hE i) _
    (hu.map (ContinuousLinearMap.proj (R := ℝ) (φ := E) i))
  exact ⟨x, tendsto_pi_nhds.mpr hx⟩

/-- Binary products `E₁ × E₂` of Hausdorff locally convex convenient spaces are convenient. -/
theorem ConvenientSpace.prod {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁] [IsTopologicalAddGroup E₁]
    [ContinuousSMul ℝ E₁] [LocallyConvexSpace ℝ E₁] [T1Space E₁]
    [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂] [IsTopologicalAddGroup E₂]
    [ContinuousSMul ℝ E₂] [LocallyConvexSpace ℝ E₂] [T1Space E₂]
    (hE₁ : ConvenientSpace E₁) (hE₂ : ConvenientSpace E₂) : ConvenientSpace (E₁ × E₂) := by
  have : T2Space E₁ := inferInstance; have : T2Space E₂ := inferInstance
  rw [convenientSpace_iff_forall_isMackeyCauchySeq_tendsto]; intro u hu
  obtain ⟨x, hx⟩ := convenientSpace_iff_forall_isMackeyCauchySeq_tendsto.mp hE₁ _
    (hu.map (ContinuousLinearMap.fst ℝ E₁ E₂))
  obtain ⟨y, hy⟩ := convenientSpace_iff_forall_isMackeyCauchySeq_tendsto.mp hE₂ _
    (hu.map (ContinuousLinearMap.snd ℝ E₁ E₂))
  exact ⟨(x, y), hx.prodMk_nhds hy⟩

/-- Closed linear subspaces of Hausdorff locally convex convenient spaces are convenient. -/
theorem ConvenientSpace.submodule_of_isClosed {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [T1Space E] [hE : ConvenientSpace E] {M : Submodule ℝ E} (hM : IsClosed (M : Set E)) :
    ConvenientSpace M := by
  rw [convenientSpace_iff_forall_isMackeyCauchySeq_tendsto]; intro u hu
  obtain ⟨x, hx⟩ := convenientSpace_iff_forall_isMackeyCauchySeq_tendsto.mp hE _ (hu.map M.subtypeL)
  exact ⟨⟨x, hM.mem_of_tendsto hx (Eventually.of_forall fun n ↦ (u n).property)⟩,
    tendsto_subtype_rng.mpr hx⟩

section NormedEquivalence
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In any real normed space `E`, `Metric.closedBall (0 : E) 1` is a closed bounded disk. -/
instance instIsClosedBoundedDiskClosedBallUnit :
    IsClosedBoundedDisk (Metric.closedBall (0 : E) 1) where
  zero_mem := Metric.mem_closedBall_self zero_le_one
  balanced := balanced_closedBall_zero
  convex := convex_closedBall 0 1
  isVonNBounded := NormedSpace.isVonNBounded_closedBall ℝ E 1
  isClosed := Metric.isClosed_closedBall

private lemma span_closedBall_unit_eq_top :
    Submodule.span ℝ (Metric.closedBall (0 : E) 1) = ⊤ :=
  ((absorbent_nhds_zero (Metric.closedBall_mem_nhds (0 : E) zero_lt_one)).mono
    Submodule.subset_span).submodule_eq_top

variable (E) in
private noncomputable def diskSpanClosedBallUnitEquiv :
    DiskSpan (Metric.closedBall (0 : E) 1) ≃ₗᵢ[ℝ] E where
  toFun x := (x : E)
  invFun y := DiskSpan.ofMem (Metric.closedBall (0 : E) 1) (by simp [span_closedBall_unit_eq_top])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := DiskSpan.ext rfl
  right_inv _ := rfl
  norm_map' x := by
    change ‖(x : E)‖ = ‖x‖; rw [DiskSpan.norm_def, gauge_closedBall zero_le_one, div_one]

/-- On any real normed space `E`, `ConvenientSpace E` is equivalent to `CompleteSpace E`. -/
theorem convenientSpace_iff_completeSpace : ConvenientSpace E ↔ CompleteSpace E := by
  refine ⟨fun h ↦ ?_, fun _ ↦ CompleteSpace.convenientSpace⟩
  have hcomp := (h.isBanachDisk_of_isClosedBoundedDisk
    (instIsClosedBoundedDiskClosedBallUnit (E := E))).completeSpace
  exact (diskSpanClosedBallUnitEquiv E).toIsometryEquiv.completeSpace_iff.mp hcomp

end NormedEquivalence

end PermanenceAndNormed

section SeparationWitnesses

/-- The subspace `c₀₀(ℕ; ℝ) ≤ lp (fun _ : ℕ ↦ ℝ) 2` of finitely supported real sequences. -/
def finitelySupportedLp2 : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) where
  carrier := {x | (Function.support (x : ℕ → ℝ)).Finite}
  zero_mem' := by change (Function.support (0 : ℕ → ℝ)).Finite; simp
  add_mem' {x y} hx hy := (hx.union hy).subset (Function.support_add (x : ℕ → ℝ) (y : ℕ → ℝ))
  smul_mem' c {x} hx := hx.subset (Function.support_const_smul_subset c (x : ℕ → ℝ))

/-- Membership characterization for `finitelySupportedLp2`. -/
@[simp, grind =] theorem mem_finitelySupportedLp2_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ finitelySupportedLp2 ↔ (Function.support (x : ℕ → ℝ)).Finite := Iff.rfl

/-- Standard coordinate vectors `lp.single 2 n c` belong to `finitelySupportedLp2`. -/
theorem single_mem_finitelySupportedLp2 (n : ℕ) (c : ℝ) :
    lp.single 2 n c ∈ finitelySupportedLp2 := by
  rw [mem_finitelySupportedLp2_iff]
  exact (Set.finite_singleton n).subset fun k hk ↦ by
    rw [Set.mem_singleton_iff]; by_contra hkn
    exact hk (by simp [lp.single_apply, Pi.single_eq_of_ne hkn])

/-- `finitelySupportedLp2` is a `Nontrivial` real normed space. -/
instance instNontrivialFinitelySupportedLp2 : Nontrivial finitelySupportedLp2 :=
  ⟨⟨0, finitelySupportedLp2.zero_mem⟩, ⟨lp.single 2 0 1, single_mem_finitelySupportedLp2 0 1⟩,
    fun h ↦ by simpa using congr_arg (fun z : finitelySupportedLp2 ↦ (z.val : ℕ → ℝ) 0) h⟩

/-- `finitelySupportedLp2` is not complete under the `ℓ²` norm. -/
theorem not_completeSpace_finitelySupportedLp2 : ¬ CompleteSpace finitelySupportedLp2 := by
  have heq : finitelySupportedLp2 = TauCeti.finiteSupportL2 ℝ :=
    Submodule.ext fun _ ↦ (TauCeti.mem_finiteSupportL2_iff ℝ _).symm
  exact heq ▸ TauCeti.not_completeSpace_finiteSupportL2 ℝ

/-- The Euclidean plane `EuclideanSpace ℝ (Fin 2)` is a nontrivial `ConvenientSpace`. -/
theorem convenientSpace_euclideanSpace_fin_two :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ ConvenientSpace (EuclideanSpace ℝ (Fin 2)) :=
  ⟨inferInstance, CompleteSpace.convenientSpace⟩

/-- Non-vacuity witness: the gauge span of the closed unit ball in `EuclideanSpace ℝ (Fin 2)` is
nontrivial. -/
theorem nontrivial_diskSpan_closedBall_euclideanSpace_fin_two :
    Nontrivial (DiskSpan (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
  DiskSpan.nontrivial_of_exists_ne_zero
    ⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single], fun h ↦ by
      simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h⟩

/-- The finitely supported subspace `c₀₀(ℕ; ℝ)` of `ℓ²(ℕ; ℝ)` is nontrivial, Hausdorff
(`T2Space`), locally convex over `ℝ`, and not a `ConvenientSpace`. -/
theorem not_convenientSpace_finitelySupportedLp2 :
    Nontrivial finitelySupportedLp2 ∧ T2Space finitelySupportedLp2 ∧
      LocallyConvexSpace ℝ finitelySupportedLp2 ∧ ¬ ConvenientSpace finitelySupportedLp2 :=
  ⟨inferInstance, inferInstance, inferInstance,
    convenientSpace_iff_completeSpace.not.mpr not_completeSpace_finitelySupportedLp2⟩

/-- Positive and negative witnesses for `IsBoundedDisk`, `IsClosedBoundedDisk`, and `IsBanachDisk`
on `EuclideanSpace ℝ (Fin 2)` and `finitelySupportedLp2`. -/
theorem disk_predicates_separation_witnesses :
    IsBanachDisk (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      ¬ IsBoundedDisk (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (IsBoundedDisk (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
        ¬ IsClosedBoundedDisk (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∧
      (IsClosedBoundedDisk (Metric.closedBall (0 : finitelySupportedLp2) 1) ∧
        ¬ IsBanachDisk (Metric.closedBall (0 : finitelySupportedLp2) 1)) := by
  refine ⟨CompleteSpace.convenientSpace.isBanachDisk_of_isClosedBoundedDisk
    instIsClosedBoundedDiskClosedBallUnit, fun h ↦ ?_, ⟨⟨Metric.mem_ball_self zero_lt_one,
      balanced_ball_zero, convex_ball 0 1, NormedSpace.isVonNBounded_ball ℝ _ 1⟩, fun h ↦ ?_⟩,
      ⟨inferInstance, fun h ↦ not_completeSpace_finitelySupportedLp2 ?_⟩⟩
  · rcases ((NormedSpace.isVonNBounded_iff ℝ).mp h.isVonNBounded).exists_pos_norm_le with
      ⟨R, _, hR⟩
    have hv_le := hR (EuclideanSpace.single 0 (R + 1)) (mem_univ _)
    simp only [PiLp.norm_single, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ R + 1)] at hv_le
    linarith
  · have heq : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [← closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, h.isClosed.closure_eq]
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have hmem_cb : e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp [he₀_norm]
    rw [← heq, Metric.mem_ball, dist_zero_right, he₀_norm] at hmem_cb
    exact lt_irrefl (1 : ℝ) hmem_cb
  · exact (diskSpanClosedBallUnitEquiv finitelySupportedLp2).toIsometryEquiv.completeSpace_iff.mp
      h.completeSpace

/-- Positive and negative witnesses for `MackeyTendsto` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem mackeyTendsto_and_not_mackeyTendsto_euclideanSpace_fin_two :
    MackeyTendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        atTop 0 ∧
      ¬ MackeyTendsto (fun _ : ℕ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) atTop 0 := by
  refine ⟨⟨Metric.closedBall 0 1, inferInstance, fun n : ℕ ↦ 1 / ((n : ℝ) + 1),
    tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun _ ↦
      ⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single], by simp⟩⟩, fun h ↦ ?_⟩
  simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
    (tendsto_nhds_unique tendsto_const_nhds h.tendsto)

/-- Positive and negative witnesses for `IsMackeyCauchySeq` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isMackeyCauchySeq_and_not_isMackeyCauchySeq_euclideanSpace_fin_two :
    IsMackeyCauchySeq
        (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∧
      ¬ IsMackeyCauchySeq
        (fun n : ℕ ↦ (n : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  refine ⟨⟨Metric.closedBall 0 1, inferInstance, fun k : ℕ ↦ 2 * (1 / 2 : ℝ) ^ k,
    by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by positivity) (by norm_num)).const_mul 2, fun n m ↦ ?_⟩, ?_⟩
  · have hk_pos : 0 < 2 * (1 / 2 : ℝ) ^ min n m := by positivity
    rw [mem_smul_set_iff_inv_smul_mem₀ hk_pos.ne', Metric.mem_closedBall, dist_zero_right,
      ← sub_smul, smul_smul, norm_smul, PiLp.norm_single, Real.norm_of_nonneg zero_le_one,
      mul_one, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hk_pos, inv_mul_le_iff₀ hk_pos,
      mul_one, abs_le]
    have hn : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ min n m :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (min_le_left n m)
    have hm : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ min n m :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (min_le_right n m)
    constructor <;> linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity,
      show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m by positivity]
  · rintro ⟨B, hB, μ, hμ, hmem⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hμ 1 zero_lt_one
    have hμN : |μ N| < 1 := by simpa [Real.dist_eq] using hN N le_rfl
    rcases ((NormedSpace.isVonNBounded_iff ℝ).mp hB.isVonNBounded).exists_pos_norm_le with
      ⟨R, _, hR⟩
    obtain ⟨M, hM⟩ := exists_nat_gt R
    rcases hmem (N + M + 1) N with ⟨b, hbB, hnb⟩
    dsimp only at hnb; rw [Nat.min_eq_right (by omega)] at hnb
    have hnorm_lhs : ‖((N + M + 1 : ℕ) : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
        (N : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = (M : ℝ) + 1 := by
      rw [← sub_smul, norm_smul, PiLp.norm_single, Real.norm_of_nonneg zero_le_one, mul_one,
        Nat.cast_add, Nat.cast_add, Nat.cast_one, Real.norm_eq_abs,
        show (N : ℝ) + (M : ℝ) + 1 - (N : ℝ) = (M : ℝ) + 1 by ring]
      exact abs_of_nonneg (by positivity)
    have hnorm_rhs : ‖μ N • b‖ ≤ R := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hμN.le (hR b hbB) (norm_nonneg b) zero_le_one).trans_eq (one_mul R)
    rw [hnb, hnorm_lhs] at hnorm_rhs; linarith

end SeparationWitnesses

end
