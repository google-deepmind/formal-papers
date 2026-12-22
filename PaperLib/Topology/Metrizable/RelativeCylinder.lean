module

public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
public import PaperLib.Topology.InfiniteDimensionalManifolds.DeformationNegligible
public import PaperLib.Topology.Metrizable.CylinderDeformation
public import PaperLib.Topology.Metrizable.MappingCylinder
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Maps.Proper.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Sequences

/-!
# Relative Metrizable Mapping Cylinders, Coercive Scales, and Negligibility

This module develops the **relative metrizable mapping cylinder** of `f : C(M, N)` relative to a
closed subset `X : Set M` on which `X.domRestrict f` is proper, realized inside
`MetrizableCylinder f` under standard Lean axioms.

## Main declarations

- `TopologicalSpace.relativeMetrizableCylinderSet`, `TopologicalSpace.ScaledRelativeCylinder`:
  height-clamped closed subspace of `MetrizableCylinder f` and structural API.
- `TopologicalSpace.ScaledRelativeCylinder.cylinderDeformation`, `retractFromCylinder`,
  `homotopyEquivBase`: strong deformation retraction and base homotopy equivalence.
- `TopologicalSpace.IsCoerciveScale`, `canonicalScale`, `isCoerciveScale_canonicalScale`,
  `exists_isCoerciveScale`: coercive scales and canonical graph-distance scale.
- `TopologicalSpace.ScaledRelativeCylinder.scaleHomeomorph`, `isClosedEmbedding_inclDom`,
  `complHomeomorphCylinder`, `isDeformationNegligible_image_mkBase`, and
  `TopologicalSpace.RelativeMetrizableCylinder`: scale independence, closed embedding, complement
  homeomorphism, negligibility transfer, and canonical relative mapping cylinder.
- `TopologicalSpace.compactSpace_scaledRelativeCylinder_decaying`,
  `not_compactSpace_scaledRelativeCylinder_unit`,
  `isEmpty_homeomorph_scaledRelativeCylinder_nonCoercive`,
  `not_isEmbedding_inclDom_nonCoerciveDecayingScale`: sharpness counterexample.

## References

* Vladislav Zemlyanoy, *Fine shape of metrizable spaces as a left fraction localization*,
  arXiv:2311.11624 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open Filter Function Set Topology unitInterval
universe u v
namespace TopologicalSpace

/-! ### 1. Scaled Relative Mapping Cylinder Subspace and Structural API -/

section ScaledCarrier
variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
private lemma tendsto_mkCyl_iff_height_leftProj [MetrizableSpace M] [MetrizableSpace N]
    {f : C(M, N)} {u : ℕ → MetrizableCylinder f} {m : M} {s : Set.Ioc (0 : ℝ) 1} :
    Tendsto u atTop (𝓝 (MetrizableCylinder.mkCyl m s)) ↔
      Tendsto (fun k ↦ ((u k).height : ℝ)) atTop (𝓝 s.val) ∧
        Tendsto (fun k ↦ (u k).toJoin.leftProj m) atTop (𝓝 m) := by
  by_cases hs1 : s.val = 1
  · rw [MetrizableCylinder.mkCyl_of_eq_one m hs1, hs1]
    exact MetrizableCylinder.tendsto_mkTop_iff_seq
  · exact MetrizableCylinder.tendsto_mkCyl_iff_seq (lt_of_le_of_ne (mem_Ioc.mp s.property).2 hs1)
private def cylElim {α : Type*} {f : C(M, N)} (x : MetrizableCylinder f)
    (cyl : ∀ (m : M) (s : Set.Ioc (0 : ℝ) 1), x = MetrizableCylinder.mkCyl m s → α)
    (base : ∀ n : N, x = MetrizableCylinder.mkBase n → α) : α := by
  classical
  exact if hb : ∃ n, x = MetrizableCylinder.mkBase n then base hb.choose hb.choose_spec
  else
    let hc : ∃ m s, x = MetrizableCylinder.mkCyl m s :=
      MetrizableCylinder.exists_mkCyl_of_notMem_range_mkBase fun ⟨n, hn⟩ ↦ hb ⟨n, hn.symm⟩
    cyl hc.choose hc.choose_spec.choose hc.choose_spec.choose_spec
private lemma cylElim_spec {α : Type*} {f : C(M, N)} (x : MetrizableCylinder f)
    (cyl : ∀ (m : M) (s : Set.Ioc (0 : ℝ) 1), x = MetrizableCylinder.mkCyl m s → α)
    (base : ∀ n : N, x = MetrizableCylinder.mkBase n → α) :
    (∃ m s hx, cylElim x cyl base = cyl m s hx) ∨
      (∃ n hx, cylElim x cyl base = base n hx) := by
  dsimp [cylElim]; split_ifs with hb
  · exact Or.inr ⟨hb.choose, hb.choose_spec, rfl⟩
  · let hc : ∃ m s, x = MetrizableCylinder.mkCyl m s :=
      MetrizableCylinder.exists_mkCyl_of_notMem_range_mkBase fun ⟨n, hn⟩ ↦ hb ⟨n, hn.symm⟩
    exact Or.inl ⟨hc.choose, hc.choose_spec.choose, hc.choose_spec.choose_spec, rfl⟩
attribute [irreducible] cylElim
private lemma cylElim_mkBase {α : Type*} {f : C(M, N)} (n : N)
    (cyl : ∀ (m : M) (s : Set.Ioc (0 : ℝ) 1),
      MetrizableCylinder.mkBase (f := f) n = MetrizableCylinder.mkCyl m s → α)
    (base : ∀ n' : N, MetrizableCylinder.mkBase (f := f) n = MetrizableCylinder.mkBase n' → α) :
    cylElim (MetrizableCylinder.mkBase n) cyl base = base n rfl := by
  rcases cylElim_spec (MetrizableCylinder.mkBase n) cyl base with ⟨m', s', hx, _⟩ | ⟨n', hx, h⟩
  · exact (MetrizableCylinder.mkCyl_ne_mkBase m' s' n hx.symm).elim
  · cases MetrizableCylinder.mkBase_inj.mp hx.symm; exact h
private lemma cylElim_mkCyl {α : Type*} {f : C(M, N)} (m : M) (s : Set.Ioc (0 : ℝ) 1)
    (cyl : ∀ (m' : M) (s' : Set.Ioc (0 : ℝ) 1),
      MetrizableCylinder.mkCyl (f := f) m s = MetrizableCylinder.mkCyl m' s' → α)
    (base : ∀ n : N, MetrizableCylinder.mkCyl (f := f) m s = MetrizableCylinder.mkBase n → α) :
    cylElim (MetrizableCylinder.mkCyl m s) cyl base = cyl m s rfl := by
  rcases cylElim_spec (MetrizableCylinder.mkCyl m s) cyl base with ⟨m', s', hx, h⟩ | ⟨n', hx, _⟩
  · obtain ⟨rfl, rfl⟩ := MetrizableCylinder.mkCyl_inj.mp hx; exact h
  · exact (MetrizableCylinder.mkCyl_ne_mkBase m s n' hx).elim
/-- Canonical subset of `MetrizableCylinder f` bounded in height by `h : C(M, unitInterval)`. -/
def relativeMetrizableCylinderSet (f : C(M, N)) (h : C(M, unitInterval)) :
    Set (MetrizableCylinder f) :=
  Set.range (MetrizableCylinder.mkBase (f := f)) ∪
    { z | ∃ (m : M) (s : Set.Ioc (0 : ℝ) 1), z = MetrizableCylinder.mkCyl m s ∧ s.val ≤ (h m : ℝ) }
theorem relativeMetrizableCylinderSet_def (f : C(M, N)) (h : C(M, unitInterval)) :
    relativeMetrizableCylinderSet f h = Set.range (MetrizableCylinder.mkBase (f := f)) ∪
      { z | ∃ (m : M) (s : Set.Ioc (0 : ℝ) 1),
        z = MetrizableCylinder.mkCyl m s ∧ s.val ≤ (h m : ℝ) } := by rfl
theorem mem_relativeMetrizableCylinderSet_iff {f : C(M, N)}
    {h : C(M, unitInterval)} {z : MetrizableCylinder f} :
    z ∈ relativeMetrizableCylinderSet f h ↔ (∃ n : N, z = MetrizableCylinder.mkBase n) ∨
      ∃ (m : M) (s : Set.Ioc (0 : ℝ) 1), z = MetrizableCylinder.mkCyl m s ∧ s.val ≤ (h m : ℝ) := by
  simp [relativeMetrizableCylinderSet, eq_comm]
@[simp]
theorem mkBase_mem_relativeMetrizableCylinderSet (f : C(M, N)) (h : C(M, unitInterval))
    (n : N) : MetrizableCylinder.mkBase n ∈ relativeMetrizableCylinderSet f h := Or.inl ⟨n, rfl⟩
@[simp]
theorem mkCyl_mem_relativeMetrizableCylinderSet_iff {f : C(M, N)} {h : C(M, unitInterval)}
    {m : M} {s : Set.Ioc (0 : ℝ) 1} :
    MetrizableCylinder.mkCyl m s ∈ relativeMetrizableCylinderSet f h ↔ s.val ≤ (h m : ℝ) := by
  rw [mem_relativeMetrizableCylinderSet_iff]; refine ⟨?_, fun hs ↦ Or.inr ⟨m, s, rfl, hs⟩⟩
  rintro (⟨n, hn⟩ | ⟨m', s', heq, hle⟩)
  · exact (MetrizableCylinder.mkCyl_ne_mkBase m s n hn).elim
  · obtain ⟨rfl, rfl⟩ := MetrizableCylinder.mkCyl_inj.mp heq; exact hle
@[simp]
theorem mkPair_mem_relativeMetrizableCylinderSet_iff {f : C(M, N)} {h : C(M, unitInterval)}
    {m : M} {s : unitInterval} :
    MetrizableCylinder.mkPair m s ∈ relativeMetrizableCylinderSet f h ↔ s ≤ h m := by
  by_cases hs0 : (s : ℝ) = 0
  · rw [show s = 0 from Subtype.ext hs0, MetrizableCylinder.mkPair_zero]
    exact iff_of_true (mkBase_mem_relativeMetrizableCylinderSet f h (f m)) (h m).property.1
  · rw [MetrizableCylinder.mkPair_of_pos m (lt_of_le_of_ne s.property.1 (Ne.symm hs0)),
      mkCyl_mem_relativeMetrizableCylinderSet_iff]; rfl
theorem isClosed_relativeMetrizableCylinderSet [MetrizableSpace M] [MetrizableSpace N]
    (f : C(M, N)) (h : C(M, unitInterval)) : IsClosed (relativeMetrizableCylinderSet f h) := by
  refine IsSeqClosed.isClosed fun u z hu huz ↦ ?_
  induction z using MetrizableCylinder.ind with
  | base n => exact mkBase_mem_relativeMetrizableCylinderSet f h n
  | cyl m s =>
    rw [mkCyl_mem_relativeMetrizableCylinderSet_iff]
    obtain ⟨hht, hleft⟩ := tendsto_mkCyl_iff_height_leftProj.mp huz
    refine le_of_tendsto_of_tendsto hht
      ((continuous_subtypeVal.comp h.continuous).continuousAt.tendsto.comp hleft) ?_
    filter_upwards [hht.eventually (Ioi_mem_nhds (mem_Ioc.mp s.property).1)] with k hk
    dsimp only [Function.comp_apply]
    rcases mem_relativeMetrizableCylinderSet_iff.mp (hu k) with ⟨n, hn⟩ | ⟨mk, sk, hmk, hsk⟩
    · rw [hn, MetrizableCylinder.height_mkBase, Icc.coe_zero] at hk; exact (lt_irrefl 0 hk).elim
    · rw [hmk, MetrizableCylinder.height_mkCyl, MetrizableCylinder.leftProj_mkCyl]; exact hsk
/-- The **scaled relative mapping cylinder** of `f : C(M, N)` with scale `h`. -/
def ScaledRelativeCylinder (f : C(M, N)) (h : C(M, unitInterval)) : Type max u v :=
  ↥(relativeMetrizableCylinderSet f h)

namespace ScaledRelativeCylinder
section BasicDefs
variable {f : C(M, N)} {h : C(M, unitInterval)}
@[no_expose] instance instTopologicalSpace : TopologicalSpace (ScaledRelativeCylinder f h) :=
  inferInstanceAs (TopologicalSpace ↥(relativeMetrizableCylinderSet f h))
instance instMetrizableSpace [MetrizableSpace M] [MetrizableSpace N] :
    MetrizableSpace (ScaledRelativeCylinder f h) :=
  inferInstanceAs (MetrizableSpace ↥(relativeMetrizableCylinderSet f h))
/-- Canonical inclusion of `ScaledRelativeCylinder f h` into `MetrizableCylinder f`. -/
def toCylinder (z : ScaledRelativeCylinder f h) : MetrizableCylinder f := z.val
theorem toCylinder_mem (z : ScaledRelativeCylinder f h) :
    z.toCylinder ∈ relativeMetrizableCylinderSet f h := z.property
@[ext] theorem ext {z₁ z₂ : ScaledRelativeCylinder f h} (heq : z₁.toCylinder = z₂.toCylinder) :
    z₁ = z₂ := Subtype.ext heq
theorem toCylinder_injective : Injective (toCylinder (f := f) (h := h)) := Subtype.val_injective
theorem range_toCylinder (f : C(M, N)) (h : C(M, unitInterval)) :
    Set.range (toCylinder (f := f) (h := h)) = relativeMetrizableCylinderSet f h :=
  Subtype.range_coe
theorem isEmbedding_toCylinder : IsEmbedding (toCylinder (f := f) (h := h)) :=
  IsEmbedding.subtypeVal
theorem isClosedEmbedding_toCylinder [MetrizableSpace M] [MetrizableSpace N] :
    IsClosedEmbedding (toCylinder (f := f) (h := h)) :=
  (isClosed_relativeMetrizableCylinderSet f h).isClosedEmbedding_subtypeVal
/-- Base inclusion `N → ScaledRelativeCylinder f h` at height `0`. -/
def mkBase (n : N) : ScaledRelativeCylinder f h :=
  ⟨MetrizableCylinder.mkBase n, mkBase_mem_relativeMetrizableCylinderSet f h n⟩
/-- Positive-height cylinder constructor for `s : Set.Ioc (0 : ℝ) 1` with `s.1 ≤ (h m : ℝ)`. -/
def mkCyl {m : M} (s : Set.Ioc (0 : ℝ) 1) (hs : s.val ≤ (h m : ℝ)) : ScaledRelativeCylinder f h :=
  ⟨MetrizableCylinder.mkCyl m s, mkCyl_mem_relativeMetrizableCylinderSet_iff.mpr hs⟩
/-- Rescaled pair map `M × unitInterval → ScaledRelativeCylinder f h` at height `t * h m`. -/
def mkPair (m : M) (t : unitInterval) : ScaledRelativeCylinder f h :=
  ⟨MetrizableCylinder.mkPair m (t * h m),
    mkPair_mem_relativeMetrizableCylinderSet_iff.mpr mul_le_right⟩
/-- Unscaled pair constructor for `s : unitInterval` bounded by `s ≤ h m`. -/
def mkSubPair {m : M} (s : unitInterval) (hs : s ≤ h m) : ScaledRelativeCylinder f h :=
  ⟨MetrizableCylinder.mkPair m s, mkPair_mem_relativeMetrizableCylinderSet_iff.mpr hs⟩
@[simp, grind =] theorem toCylinder_mkBase (n : N) :
    (mkBase (f := f) (h := h) n).toCylinder = MetrizableCylinder.mkBase n := by rfl
@[simp, grind =] theorem toCylinder_mkCyl {m : M} (s : Set.Ioc (0 : ℝ) 1) (hs : s.val ≤ (h m : ℝ)) :
    (mkCyl (f := f) (h := h) s hs).toCylinder = MetrizableCylinder.mkCyl m s := by rfl
@[simp, grind =] theorem toCylinder_mkPair (m : M) (t : unitInterval) :
    (mkPair (f := f) (h := h) m t).toCylinder = MetrizableCylinder.mkPair m (t * h m) := by rfl
@[simp, grind =] theorem toCylinder_mkSubPair {m : M} (s : unitInterval) (hs : s ≤ h m) :
    (mkSubPair (f := f) (h := h) s hs).toCylinder = MetrizableCylinder.mkPair m s := by rfl
@[simp] theorem mkPair_zero (m : M) : mkPair (f := f) (h := h) m 0 = mkBase (f m) := ext (by simp)
@[simp] theorem mkBase_inj {n₁ n₂ : N} : mkBase (f := f) (h := h) n₁ = mkBase n₂ ↔ n₁ = n₂ := by
  rw [ScaledRelativeCylinder.ext_iff, toCylinder_mkBase, toCylinder_mkBase,
    MetrizableCylinder.mkBase_inj]
@[simp] theorem mkCyl_ne_mkBase {m : M} (s : Set.Ioc (0 : ℝ) 1) (hs : s.val ≤ (h m : ℝ)) (n : N) :
    mkCyl (f := f) (h := h) s hs ≠ mkBase n :=
  fun heq ↦ MetrizableCylinder.mkCyl_ne_mkBase m s n (congrArg toCylinder heq)
@[simp] theorem mkCyl_inj {m₁ m₂ : M} {s₁ s₂ : Set.Ioc (0 : ℝ) 1}
    {hs₁ : s₁.val ≤ (h m₁ : ℝ)} {hs₂ : s₂.val ≤ (h m₂ : ℝ)} :
    mkCyl (f := f) (h := h) s₁ hs₁ = mkCyl s₂ hs₂ ↔ m₁ = m₂ ∧ s₁ = s₂ := by
  rw [ScaledRelativeCylinder.ext_iff, toCylinder_mkCyl, toCylinder_mkCyl,
    MetrizableCylinder.mkCyl_inj]
theorem ind {motive : ScaledRelativeCylinder f h → Prop}
    (cyl : ∀ (m : M) (s : Set.Ioc (0 : ℝ) 1) (hs : s.val ≤ (h m : ℝ)), motive (mkCyl (m := m) s hs))
    (base : ∀ n : N, motive (mkBase n)) (z : ScaledRelativeCylinder f h) : motive z := by
  rcases z with ⟨x, hx⟩; induction x using MetrizableCylinder.ind with
  | cyl m s => exact cyl m s (mkCyl_mem_relativeMetrizableCylinderSet_iff.mp hx)
  | base n => exact base n
private def elim {α : Type*} (z : ScaledRelativeCylinder f h)
    (cyl : ∀ (m : M) (s : Set.Ioc (0 : ℝ) 1) (hs : s.val ≤ (h m : ℝ)), z = mkCyl s hs → α)
    (base : ∀ n : N, z = mkBase n → α) : α :=
  cylElim z.toCylinder (fun m s hx ↦ cyl m s
    (mkCyl_mem_relativeMetrizableCylinderSet_iff.mp (hx ▸ z.toCylinder_mem)) (ext hx))
    (fun n hx ↦ base n (ext hx))
private lemma elim_mkBase {α : Type*} (n : N)
    (cyl : ∀ (m : M) (s : Set.Ioc (0 : ℝ) 1) (hs : s.val ≤ (h m : ℝ)),
      mkBase (f := f) (h := h) n = mkCyl s hs → α)
    (base : ∀ n' : N, mkBase (f := f) (h := h) n = mkBase n' → α) :
    elim (mkBase n) cyl base = base n rfl := cylElim_mkBase n _ _
private lemma elim_mkCyl {α : Type*} {m : M} (s : Set.Ioc (0 : ℝ) 1) (hs : s.val ≤ (h m : ℝ))
    (cyl : ∀ (m' : M) (s' : Set.Ioc (0 : ℝ) 1) (hs' : s'.val ≤ (h m' : ℝ)),
      mkCyl (f := f) (h := h) s hs = mkCyl s' hs' → α)
    (base : ∀ n : N, mkCyl (f := f) (h := h) s hs = mkBase n → α) :
    elim (mkCyl s hs) cyl base = cyl m s hs rfl := cylElim_mkCyl m s _ _
attribute [irreducible] elim
end BasicDefs

private def clampHeight (h : C(M, unitInterval)) (m : M) (s u : unitInterval) : unitInterval :=
  ⟨(1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * min (s : ℝ) (h m : ℝ),
    ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr u.property.2) s.property.1)
      (mul_nonneg u.property.1 (le_min s.property.1 (h m).property.1)),
     by linarith [s.property.2,
       mul_le_mul_of_nonneg_left (min_le_left (s : ℝ) (h m : ℝ)) u.property.1]⟩⟩
private def cylinderDeformationFun (f : C(M, N)) (h : C(M, unitInterval))
    (p : MetrizableCylinder f × unitInterval) : MetrizableCylinder f :=
  cylElim p.1 (fun m s _ ↦ MetrizableCylinder.mkPair m
    (clampHeight h m ⟨s.val, Set.Ioc_subset_Icc_self s.property⟩ p.2))
    (fun n _ ↦ MetrizableCylinder.mkBase n)
private lemma cylinderDeformationFun_mkBase (f : C(M, N)) (h : C(M, unitInterval))
    (n : N) (u : unitInterval) :
    cylinderDeformationFun f h (MetrizableCylinder.mkBase n, u) =
      MetrizableCylinder.mkBase n := cylElim_mkBase n _ _
private lemma cylinderDeformationFun_mkCyl (f : C(M, N)) (h : C(M, unitInterval))
    (m : M) (s : Set.Ioc (0 : ℝ) 1) (u : unitInterval) :
    cylinderDeformationFun f h (MetrizableCylinder.mkCyl m s, u) =
      MetrizableCylinder.mkPair m (clampHeight h m ⟨s.val, Set.Ioc_subset_Icc_self s.property⟩ u) :=
  cylElim_mkCyl m s _ _
private lemma eventually_cyl_of_height_pos {f : C(M, N)} {x : ℕ → MetrizableCylinder f}
    {r : ℝ} (hr : 0 < r) (hht : Tendsto (fun k ↦ ((x k).height : ℝ)) atTop (𝓝 r))
    {P : MetrizableCylinder f → Prop}
    (hcyl : ∀ m (s : Set.Ioc (0 : ℝ) 1), P (MetrizableCylinder.mkCyl m s)) :
    ∀ᶠ k in atTop, P (x k) :=
  (hht.eventually (Ioi_mem_nhds hr)).mono fun k hk ↦ by
    induction xk : x k using MetrizableCylinder.ind with
    | base _ => rw [xk, MetrizableCylinder.height_mkBase, Icc.coe_zero] at hk; linarith
    | cyl m s => exact hcyl m s
private lemma eventually_scaledCyl_of_height_pos {f : C(M, N)} {h : C(M, unitInterval)}
    {z : ℕ → ScaledRelativeCylinder f h} {r : ℝ} (hr : 0 < r)
    (hht : Tendsto (fun k ↦ ((z k).toCylinder.height : ℝ)) atTop (𝓝 r))
    {P : ScaledRelativeCylinder f h → Prop}
    (hcyl : ∀ (m : M) (s : Set.Ioc (0 : ℝ) 1) (hs : s.val ≤ (h m : ℝ)), P (mkCyl s hs)) :
    ∀ᶠ k in atTop, P (z k) :=
  (hht.eventually (Ioi_mem_nhds hr)).mono fun k hk ↦ by
    induction zk : z k using ind with
    | base _ =>
      rw [zk, toCylinder_mkBase, MetrizableCylinder.height_mkBase, Icc.coe_zero] at hk; linarith
    | cyl m s hs => exact hcyl m s hs

section MetrizableAPI
variable [MetrizableSpace M] [MetrizableSpace N]
theorem isClosedEmbedding_mkBase {f : C(M, N)} {h : C(M, unitInterval)} :
    IsClosedEmbedding (mkBase (f := f) (h := h)) := by
  refine ⟨isEmbedding_toCylinder.of_comp_iff.mp
    MetrizableCylinder.isClosedEmbedding_mkBase.isEmbedding, ?_⟩
  have hrange : Set.range (mkBase (f := f) (h := h)) =
      toCylinder ⁻¹' Set.range (MetrizableCylinder.mkBase (f := f)) := Set.ext fun z ↦
    ⟨fun ⟨n, hn⟩ ↦ ⟨n, hn ▸ toCylinder_mkBase (f := f) (h := h) n⟩,
     fun ⟨n, hn⟩ ↦ ⟨n, ext ((toCylinder_mkBase n).trans hn)⟩⟩
  exact hrange ▸ MetrizableCylinder.isClosedEmbedding_mkBase.isClosed_range.preimage
    isEmbedding_toCylinder.continuous
theorem continuous_mkBase {f : C(M, N)} {h : C(M, unitInterval)} :
    Continuous (mkBase (f := f) (h := h)) := isClosedEmbedding_mkBase.continuous
theorem continuous_mkPair {f : C(M, N)} {h : C(M, unitInterval)} :
    Continuous (fun p : M × unitInterval ↦ mkPair (f := f) (h := h) p.1 p.2) :=
  (MetrizableCylinder.continuous_mkPair.comp
    (continuous_fst.prodMk (continuous_snd.mul (h.continuous.comp continuous_fst)))).subtype_mk _

section ExplicitFH
variable (f : C(M, N)) (h : C(M, unitInterval))
/-- Continuous base projection `ScaledRelativeCylinder f h → N`. -/
def proj : C(ScaledRelativeCylinder f h, N) :=
  (MetrizableCylinder.proj f).comp ⟨toCylinder, isEmbedding_toCylinder.continuous⟩
theorem proj_def :
    proj f h = (MetrizableCylinder.proj f).comp ⟨toCylinder, isEmbedding_toCylinder.continuous⟩ :=
  by rfl
@[simp, grind =] theorem proj_apply (z : ScaledRelativeCylinder f h) :
    proj f h z = MetrizableCylinder.proj f z.toCylinder := by rfl
theorem proj_mkBase (n : N) : proj f h (mkBase n) = n := by simp
theorem proj_mkCyl {m : M} (s : Set.Ioc (0 : ℝ) 1) (hs : s.val ≤ (h m : ℝ)) :
    proj f h (mkCyl s hs) = f m := by simp
theorem proj_mkPair (m : M) (t : unitInterval) : proj f h (mkPair m t) = f m := by simp
/-- Continuous height coordinate `ScaledRelativeCylinder f h → unitInterval`. -/
def height : C(ScaledRelativeCylinder f h, unitInterval) :=
  ⟨fun z ↦ z.toCylinder.height,
    MetrizableCylinder.continuous_height.comp isEmbedding_toCylinder.continuous⟩
theorem height_def :
    ⇑(height f h) = fun z : ScaledRelativeCylinder f h ↦ z.toCylinder.height := by rfl
@[simp, grind =] theorem height_apply (z : ScaledRelativeCylinder f h) :
    height f h z = z.toCylinder.height := by rfl
theorem height_mkBase (n : N) : height f h (mkBase n) = 0 := by simp
theorem coe_height_mkCyl {m : M} (s : Set.Ioc (0 : ℝ) 1) (hs : s.val ≤ (h m : ℝ)) :
    (height f h (mkCyl s hs) : ℝ) = s.val := by simp [MetrizableCylinder.height_mkCyl]
theorem height_mkPair (m : M) (t : unitInterval) : height f h (mkPair m t) = t * h m := by simp
theorem height_eq_zero_iff (z : ScaledRelativeCylinder f h) :
    height f h z = 0 ↔ z ∈ Set.range (mkBase (f := f) (h := h)) :=
  (MetrizableCylinder.height_eq_zero_iff z.toCylinder).trans
    ⟨fun ⟨n, hn⟩ ↦ ⟨n, ext ((toCylinder_mkBase n).trans hn)⟩,
     fun ⟨n, hn⟩ ↦ ⟨n, hn ▸ toCylinder_mkBase (f := f) (h := h) n⟩⟩
/-- Domain map `inclDom f h : C(M, ScaledRelativeCylinder f h)` sending `m` to `(m, h m)`. -/
def inclDom : C(M, ScaledRelativeCylinder f h) where
  toFun m := mkSubPair (h m) le_rfl
  continuous_toFun :=
    (MetrizableCylinder.continuous_mkPair.comp (continuous_id.prodMk h.continuous)).subtype_mk _
theorem inclDom_def :
    ⇑(inclDom f h) = fun m : M ↦ mkSubPair (f := f) (h := h) (h m) le_rfl := by rfl
@[simp, grind =] theorem toCylinder_inclDom (m : M) :
    (inclDom f h m).toCylinder = MetrizableCylinder.mkPair m (h m) := by rfl
theorem proj_inclDom (m : M) : proj f h (inclDom f h m) = f m := by simp
theorem height_inclDom (m : M) : height f h (inclDom f h m) = h m := by simp

/-! ### 2. Strong Deformation Retraction and Base Homotopy Equivalence -/
/-- Strong deformation retraction of `MetrizableCylinder f` onto
`relativeMetrizableCylinderSet f h`, linearly interpolating heights `s` to `min s (h m)`. -/
def cylinderDeformation : C(MetrizableCylinder f × unitInterval, MetrizableCylinder f) where
  toFun := cylinderDeformationFun f h
  continuous_toFun := SeqContinuous.continuous fun seq ⟨z, u⟩ hseq ↦ by
    have hz := continuous_fst.continuousAt.tendsto.comp hseq
    have hu := (continuous_subtypeVal.comp continuous_snd).continuousAt.tendsto.comp hseq
    induction z using MetrizableCylinder.ind with
    | base n =>
      rw [cylinderDeformationFun_mkBase]
      obtain ⟨hz_ht, hz_pr⟩ := MetrizableCylinder.tendsto_mkBase_iff_seq.mp hz
      refine MetrizableCylinder.tendsto_mkBase_iff_seq.mpr
        ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz_ht
          (fun k ↦ ((cylinderDeformationFun f h (seq k)).height).property.1) fun k ↦ ?_,
         hz_pr.congr fun k ↦ ?_⟩ <;>
        · dsimp only [Function.comp_apply]; rcases seq k with ⟨xk, uk⟩
          induction xk using MetrizableCylinder.ind with
          | base _ => rw [cylinderDeformationFun_mkBase]
          | cyl m s =>
            rw [cylinderDeformationFun_mkCyl]
            first | (rw [MetrizableCylinder.proj_mkPair, MetrizableCylinder.proj_mkCyl]) |
              (rw [MetrizableCylinder.height_mkPair, MetrizableCylinder.height_mkCyl]
               dsimp [clampHeight]
               linarith [mul_le_mul_of_nonneg_left (min_le_left s.val (h m : ℝ)) uk.property.1])
    | cyl m s =>
      rw [cylinderDeformationFun_mkCyl]
      obtain ⟨hht, hleft⟩ := tendsto_mkCyl_iff_height_leftProj.mp hz
      have hclamp : Tendsto (fun k ↦ clampHeight h (((seq k).1).toJoin.leftProj m)
          ((seq k).1).height (seq k).2) atTop
          (𝓝 (clampHeight h m ⟨s.val, Set.Ioc_subset_Icc_self s.property⟩ u)) :=
        tendsto_subtype_rng.mpr (((tendsto_const_nhds.sub hu).mul hht).add (hu.mul (hht.min
          ((continuous_subtypeVal.comp h.continuous).continuousAt.tendsto.comp hleft))))
      refine (MetrizableCylinder.continuous_mkPair.continuousAt.tendsto.comp
        (hleft.prodMk_nhds hclamp)).congr'
        ((eventually_cyl_of_height_pos (x := fun k ↦ (seq k).1) (mem_Ioc.mp s.property).1 hht
          (P := fun xk ↦ ∀ uk, MetrizableCylinder.mkPair (xk.toJoin.leftProj m)
            (clampHeight h (xk.toJoin.leftProj m) xk.height uk) =
            cylinderDeformationFun f h (xk, uk)) fun mk sk uk ↦ by
            rw [MetrizableCylinder.leftProj_mkCyl, cylinderDeformationFun_mkCyl,
              show (MetrizableCylinder.mkCyl (f := f) mk sk).height =
                ⟨sk.val, Set.Ioc_subset_Icc_self sk.property⟩ from
                Subtype.ext (MetrizableCylinder.height_mkCyl _ _)]).mono
          fun k hk ↦ hk (seq k).2)
@[simp] theorem cylinderDeformation_zero (x : MetrizableCylinder f) :
    cylinderDeformation f h (x, 0) = x := by
  induction x using MetrizableCylinder.ind with
  | base n => exact cylinderDeformationFun_mkBase f h n 0
  | cyl m s =>
    change cylinderDeformationFun f h (MetrizableCylinder.mkCyl m s, 0) = _
    rw [cylinderDeformationFun_mkCyl,
      show clampHeight h m ⟨s.val, Set.Ioc_subset_Icc_self s.property⟩ 0 =
      ⟨s.val, Set.Ioc_subset_Icc_self s.property⟩ from Subtype.ext (by dsimp [clampHeight]; ring),
      MetrizableCylinder.mkPair_of_pos m (mem_Ioc.mp s.property).1]
@[simp] theorem cylinderDeformation_mkBase (n : N) (u : unitInterval) :
    cylinderDeformation f h (MetrizableCylinder.mkBase n, u) = MetrizableCylinder.mkBase n :=
  cylinderDeformationFun_mkBase f h n u
end ExplicitFH

theorem cylinderDeformation_fixed {f : C(M, N)} {h : C(M, unitInterval)}
    {x : MetrizableCylinder f} (hx : x ∈ relativeMetrizableCylinderSet f h) (u : unitInterval) :
    cylinderDeformation f h (x, u) = x := by
  rcases mem_relativeMetrizableCylinderSet_iff.mp hx with ⟨n, rfl⟩ | ⟨m, s, rfl, hs⟩
  · exact cylinderDeformation_mkBase f h n u
  · change cylinderDeformationFun f h (MetrizableCylinder.mkCyl m s, u) = _
    rw [cylinderDeformationFun_mkCyl,
      show clampHeight h m ⟨s.val, Set.Ioc_subset_Icc_self s.property⟩ u =
      ⟨s.val, Set.Ioc_subset_Icc_self s.property⟩ from Subtype.ext (by
        dsimp [clampHeight]; rw [min_eq_left hs]; ring),
      MetrizableCylinder.mkPair_of_pos m (mem_Ioc.mp s.property).1]

section RetractAndHomotopy
variable (f : C(M, N)) (h : C(M, unitInterval))
theorem cylinderDeformation_one_mem (x : MetrizableCylinder f) :
    cylinderDeformation f h (x, 1) ∈ relativeMetrizableCylinderSet f h := by
  induction x using MetrizableCylinder.ind with
  | base n =>
    rw [cylinderDeformation_mkBase]; exact mkBase_mem_relativeMetrizableCylinderSet f h n
  | cyl m s =>
    change cylinderDeformationFun f h (MetrizableCylinder.mkCyl m s, 1) ∈ _
    rw [cylinderDeformationFun_mkCyl, mkPair_mem_relativeMetrizableCylinderSet_iff]
    change (1 - (1 : ℝ)) * s.val + (1 : ℝ) * min s.val (h m : ℝ) ≤ (h m : ℝ)
    linarith [min_le_right s.val (h m : ℝ)]
/-- Canonical clamping retraction `MetrizableCylinder f → ScaledRelativeCylinder f h`. -/
def retractFromCylinder : C(MetrizableCylinder f, ScaledRelativeCylinder f h) where
  toFun x := ⟨cylinderDeformation f h (x, 1), cylinderDeformation_one_mem f h x⟩
  continuous_toFun :=
    ((cylinderDeformation f h).continuous.comp
      (continuous_id.prodMk continuous_const)).subtype_mk _
@[simp, grind =] theorem toCylinder_retractFromCylinder (x : MetrizableCylinder f) :
    (retractFromCylinder f h x).toCylinder = cylinderDeformation f h (x, 1) := by rfl
@[simp] theorem retractFromCylinder_toCylinder (z : ScaledRelativeCylinder f h) :
    retractFromCylinder f h z.toCylinder = z := ext (cylinderDeformation_fixed z.toCylinder_mem 1)
@[simp] theorem retractFromCylinder_mkBase (n : N) :
    retractFromCylinder f h (MetrizableCylinder.mkBase n) = mkBase n :=
  ext (cylinderDeformation_mkBase f h n 1)
theorem isRetract_scaledRelativeCylinder :
    IsRetract (ScaledRelativeCylinder f h) (MetrizableCylinder f) :=
  ⟨⟨toCylinder, isEmbedding_toCylinder.continuous⟩, retractFromCylinder f h,
    ContinuousMap.ext (retractFromCylinder_toCylinder f h)⟩
private lemma deformation_mem_set {z : ScaledRelativeCylinder f h} (t : unitInterval) :
    MetrizableCylinder.deformation f (z.toCylinder, t) ∈ relativeMetrizableCylinderSet f h := by
  induction z using ind with
  | base n =>
    rw [toCylinder_mkBase, MetrizableCylinder.deformation_mkBase]
    exact mkBase_mem_relativeMetrizableCylinderSet f h n
  | cyl m s hs =>
    rw [toCylinder_mkCyl, MetrizableCylinder.deformation_mkCyl,
      mkPair_mem_relativeMetrizableCylinderSet_iff]
    exact le_trans mul_le_right hs
/-- Canonical homotopy equivalence between `ScaledRelativeCylinder f h` and `N`. -/
def homotopyEquivBase : ContinuousMap.HomotopyEquiv (ScaledRelativeCylinder f h) N where
  toFun := proj f h
  invFun := ⟨mkBase (f := f) (h := h), continuous_mkBase⟩
  left_inv := ⟨{
    toFun := fun p ↦ ⟨MetrizableCylinder.deformation f (p.2.toCylinder, σ p.1),
      deformation_mem_set f h (σ p.1)⟩
    continuous_toFun := ((MetrizableCylinder.deformation f).continuous.comp
      ((isEmbedding_toCylinder.continuous.comp continuous_snd).prodMk
        (continuous_symm.comp continuous_fst))).subtype_mk _
    map_zero_left := fun z ↦ ext (by
      change MetrizableCylinder.deformation f (z.toCylinder, σ 0) = _
      rw [symm_zero, MetrizableCylinder.deformation_one]; rfl)
    map_one_left := fun z ↦ ext (by
      change MetrizableCylinder.deformation f (z.toCylinder, σ 1) = _
      rw [symm_one, MetrizableCylinder.deformation_zero]; rfl) }⟩
  right_inv := by
    rw [show (proj f h).comp ⟨mkBase (f := f) (h := h), continuous_mkBase⟩ = ContinuousMap.id N
      from ContinuousMap.ext (proj_mkBase f h)]
@[simp] theorem homotopyEquivBase_toFun : (homotopyEquivBase f h).toFun = proj f h := by rfl
@[simp] theorem homotopyEquivBase_invFun :
    (homotopyEquivBase f h).invFun = ⟨mkBase (f := f) (h := h), continuous_mkBase⟩ := by rfl
theorem isRetract_base : IsRetract N (ScaledRelativeCylinder f h) :=
  ⟨⟨mkBase (f := f) (h := h), continuous_mkBase⟩, proj f h, ContinuousMap.ext (proj_mkBase f h)⟩
theorem isSubsetRetract_range_mkBase :
    IsSubsetRetract (Set.range (mkBase (f := f) (h := h))) :=
  isSubsetRetract_range_of_comp_eq_id (i := ⟨mkBase (f := f) (h := h), continuous_mkBase⟩)
    (r := proj f h) (ContinuousMap.ext (proj_mkBase f h))
end RetractAndHomotopy
end MetrizableAPI
end ScaledRelativeCylinder

theorem isSubsetRetract_relativeMetrizableCylinderSet [MetrizableSpace M] [MetrizableSpace N]
    (f : C(M, N)) (h : C(M, unitInterval)) :
    IsSubsetRetract (relativeMetrizableCylinderSet f h) :=
  isSubsetRetract_iff.mpr ⟨ScaledRelativeCylinder.retractFromCylinder f h,
    ScaledRelativeCylinder.retractFromCylinder_toCylinder f h⟩
end ScaledCarrier

/-! ### 3. Coercive Scales and Canonical Scale Existence -/

section CoerciveScales
variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
/-- A continuous scale `h : C(M, unitInterval)` is **coercive** for `f : C(M, N)` relative to `X`
if `h ⁻¹' {0} = X` and sequences with `h (u k) → 0` and `f (u k) → n` subconverge in `X`. -/
def IsCoerciveScale (f : C(M, N)) (X : Set M) (h : C(M, unitInterval)) : Prop :=
  (∀ m : M, h m = 0 ↔ m ∈ X) ∧ ∀ (u : ℕ → M) (n : N), Tendsto (fun k ↦ h (u k)) atTop (𝓝 0) →
    Tendsto (fun k ↦ f (u k)) atTop (𝓝 n) →
    ∃ x ∈ X, ∃ ns : ℕ → ℕ, StrictMono ns ∧ Tendsto (u ∘ ns) atTop (𝓝 x)
theorem isCoerciveScale_iff {f : C(M, N)} {X : Set M} {h : C(M, unitInterval)} :
    IsCoerciveScale f X h ↔ (∀ m : M, h m = 0 ↔ m ∈ X) ∧ ∀ (u : ℕ → M) (n : N),
      Tendsto (fun k ↦ h (u k)) atTop (𝓝 0) → Tendsto (fun k ↦ f (u k)) atTop (𝓝 n) →
      ∃ x ∈ X, ∃ ns : ℕ → ℕ, StrictMono ns ∧ Tendsto (u ∘ ns) atTop (𝓝 x) := by rfl
theorem IsCoerciveScale.eq_zero_iff {f : C(M, N)} {X : Set M} {h : C(M, unitInterval)}
    (hh : IsCoerciveScale f X h) (m : M) : h m = 0 ↔ m ∈ X := hh.1 m
theorem IsCoerciveScale.coe_eq_zero_iff {f : C(M, N)} {X : Set M} {h : C(M, unitInterval)}
    (hh : IsCoerciveScale f X h) (m : M) : (h m : ℝ) = 0 ↔ m ∈ X :=
  ⟨fun h0 ↦ (hh.1 m).mp (Subtype.ext h0), fun hm ↦ congrArg Subtype.val ((hh.1 m).mpr hm)⟩
theorem IsCoerciveScale.pos_iff {f : C(M, N)} {X : Set M} {h : C(M, unitInterval)}
    (hh : IsCoerciveScale f X h) (m : M) : 0 < (h m : ℝ) ↔ m ∉ X :=
  ⟨fun hp heq ↦ hp.ne' ((hh.coe_eq_zero_iff m).mpr heq), fun hne ↦ lt_of_le_of_ne (h m).property.1
    (Ne.symm fun h0 ↦ hne ((hh.coe_eq_zero_iff m).mp h0))⟩
theorem IsCoerciveScale.isClosed {f : C(M, N)} {X : Set M} {h : C(M, unitInterval)}
    (hh : IsCoerciveScale f X h) : IsClosed X :=
  (Set.ext hh.1 : h ⁻¹' {(0 : unitInterval)} = X) ▸ isClosed_singleton.preimage h.continuous
end CoerciveScales

section CanonicalScaleMetric
variable {M : Type u} {N : Type v}
private def metricGraphSet [TopologicalSpace M] [TopologicalSpace N]
    (f : C(M, N)) (X : Set M) : Set (M × N) := { p : M × N | p.1 ∈ X ∧ p.2 = f p.1 }
private def metricCanonicalScale [MetricSpace M] [MetricSpace N]
    (f : C(M, N)) (X : Set M) : C(M, unitInterval) := by
  classical
  exact if X.Nonempty then
    { toFun := fun m ↦ ⟨min (Metric.infDist (m, f m) (metricGraphSet f X)) 1,
        ⟨le_min Metric.infDist_nonneg zero_le_one, min_le_right _ _⟩⟩
      continuous_toFun := (((Metric.continuous_infDist_pt (metricGraphSet f X)).comp
        (continuous_id.prodMk f.continuous)).min continuous_const).subtype_mk _ }
  else ContinuousMap.const M 1
private lemma isCoerciveScale_metricCanonicalScale [MetricSpace M] [MetricSpace N]
    (f : C(M, N)) {X : Set M} (hX : IsClosed X) (hfX : IsProperMap (X.domRestrict f)) :
    IsCoerciveScale f X (metricCanonicalScale f X) := by
  classical
  have hΓ : IsClosed (metricGraphSet f X) := (hX.preimage continuous_fst).inter
    (isClosed_eq continuous_snd (f.continuous.comp continuous_fst))
  refine ⟨fun m ↦ ?_, fun u n huh huf ↦ ?_⟩
  · by_cases hXne : X.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hXne
      have hΓne : (metricGraphSet f X).Nonempty := ⟨(x₀, f x₀), hx₀, rfl⟩
      dsimp [metricCanonicalScale]
      rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨x₀, hx₀⟩).elim, ContinuousMap.coe_mk, Subtype.ext_iff]
      dsimp only [Icc.coe_zero]; refine ⟨fun hmin ↦ ?_, fun hm ↦ ?_⟩
      · have hd0 : Metric.infDist (m, f m) (metricGraphSet f X) = 0 := by
          rcases min_choice (Metric.infDist (m, f m) (metricGraphSet f X)) 1 with h1 | h2 <;>
            linarith [show min (Metric.infDist (m, f m) (metricGraphSet f X)) 1 = 0 from hmin]
        exact ((hΓ.mem_iff_infDist_zero hΓne).mpr hd0).1
      · rw [(hΓ.mem_iff_infDist_zero hΓne).mp ⟨hm, rfl⟩, min_eq_left zero_le_one]
    · dsimp [metricCanonicalScale]; rw [ite_eq_right_iff.mpr fun h ↦ (hXne h).elim]
      exact ⟨fun h10 ↦ (one_ne_zero h10).elim, fun hm ↦ (hXne ⟨m, hm⟩).elim⟩
  · have hXne : X.Nonempty := by
      by_contra hXemp
      have hc : (fun k ↦ metricCanonicalScale f X (u k)) = fun _ ↦ (1 : unitInterval) :=
        funext fun k ↦ by
          dsimp [metricCanonicalScale]; rw [ite_eq_right_iff.mpr fun h ↦ (hXemp h).elim]; rfl
      exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (hc ▸ huh))
    obtain ⟨x₀, hx₀⟩ := hXne
    have hΓne : (metricGraphSet f X).Nonempty := ⟨(x₀, f x₀), hx₀, rfl⟩
    have hmin_lim : Tendsto (fun k ↦ min (Metric.infDist (u k, f (u k)) (metricGraphSet f X)) 1)
        atTop (𝓝 (0 : ℝ)) := (continuous_subtypeVal.continuousAt.tendsto.comp huh).congr fun k ↦
      by dsimp [metricCanonicalScale]; rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨x₀, hx₀⟩).elim]; rfl
    have hd_lim : Tendsto (fun k ↦ Metric.infDist (u k, f (u k)) (metricGraphSet f X))
        atTop (𝓝 (0 : ℝ)) := hmin_lim.congr'
      ((hmin_lim.eventually (Iio_mem_nhds zero_lt_one)).mono fun k hk ↦ by
        rcases min_choice (Metric.infDist (u k, f (u k)) (metricGraphSet f X)) 1 with h1 | h2 <;>
          [exact h1; linarith])
    have hex : ∀ k : ℕ, ∃ v : ↥X, dist (u k, f (u k)) (v.val, f v.val) <
        Metric.infDist (u k, f (u k)) (metricGraphSet f X) + 1 / ((k : ℝ) + 1) := fun k ↦ by
      obtain ⟨⟨m', n'⟩, hmem, hdist⟩ := (Metric.infDist_lt_iff hΓne).mp
        (lt_add_of_pos_right _ (by positivity : 0 < 1 / ((k : ℝ) + 1)))
      have hn' : n' = f m' := hmem.2; subst hn'; exact ⟨⟨m', hmem.1⟩, hdist⟩
    choose v hv using hex
    have hd_pair : Tendsto (fun k ↦ dist (u k, f (u k)) ((v k).val, f (v k).val)) atTop
        (𝓝 (0 : ℝ)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hd_lim.add tendsto_one_div_add_atTop_nhds_zero_nat)
        (fun _ ↦ dist_nonneg) fun k ↦ (hv k).le
    have hdu : Tendsto (fun k ↦ dist (u k) (v k).val) atTop (𝓝 (0 : ℝ)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd_pair (fun _ ↦ dist_nonneg)
        fun k ↦ (le_max_left (dist (u k) (v k).val) (dist (f (u k)) (f (v k).val))).trans
          (Prod.dist_eq (x := (u k, f (u k))) (y := ((v k).val, f (v k).val))).symm.le
    have hdf : Tendsto (fun k ↦ dist (f (u k)) (f (v k).val)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd_pair (fun _ ↦ dist_nonneg)
        fun k ↦ (le_max_right (dist (u k) (v k).val) (dist (f (u k)) (f (v k).val))).trans
          (Prod.dist_eq (x := (u k, f (u k))) (y := ((v k).val, f (v k).val))).symm.le
    have hfv_lim : Tendsto (fun k ↦ X.domRestrict f (v k)) atTop (𝓝 n) :=
      tendsto_iff_dist_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds (by simpa using hdf.add (tendsto_iff_dist_tendsto_zero.mp huf))
        (fun _ ↦ dist_nonneg) fun k ↦ by
          rw [Set.domRestrict_apply, dist_comm (f (u k))]; exact dist_triangle _ _ _)
    obtain ⟨xLim, -, ns, hns, hv_sub⟩ := (hfX.isCompact_preimage
      hfv_lim.isCompact_insert_range).tendsto_subseq fun k ↦
      Set.mem_preimage.mpr (Set.mem_insert_of_mem _ (Set.mem_range_self k))
    have hv_dist := tendsto_iff_dist_tendsto_zero.mp
      (continuous_subtypeVal.continuousAt.tendsto.comp hv_sub)
    exact ⟨xLim.val, xLim.property, ns, hns, tendsto_iff_dist_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (hdu.comp hns.tendsto_atTop).add hv_dist)
        (fun _ ↦ dist_nonneg) fun _ ↦ dist_triangle _ _ _)⟩
/-- Canonical coercive scale `C(M, unitInterval)` for `f : C(M, N)` relative to `X : Set M`. -/
def canonicalScale [TopologicalSpace M] [TopologicalSpace N]
    [MetrizableSpace M] [MetrizableSpace N]
    (f : C(M, N)) {X : Set M} (_hX : IsClosed X) (_hfX : IsProperMap (X.domRestrict f)) :
    C(M, unitInterval) :=
  let _ : MetricSpace M := metrizableSpaceMetric M
  let _ : MetricSpace N := metrizableSpaceMetric N
  metricCanonicalScale f X
theorem isCoerciveScale_canonicalScale [TopologicalSpace M] [TopologicalSpace N]
    [MetrizableSpace M] [MetrizableSpace N] (f : C(M, N)) {X : Set M}
    (hX : IsClosed X) (hfX : IsProperMap (X.domRestrict f)) :
    IsCoerciveScale f X (canonicalScale f hX hfX) := by
  let _ : MetricSpace M := metrizableSpaceMetric M
  let _ : MetricSpace N := metrizableSpaceMetric N
  exact isCoerciveScale_metricCanonicalScale f hX hfX
theorem exists_isCoerciveScale [TopologicalSpace M] [TopologicalSpace N]
    [MetrizableSpace M] [MetrizableSpace N] (f : C(M, N)) {X : Set M}
    (hX : IsClosed X) (hfX : IsProperMap (X.domRestrict f)) :
    ∃ h : C(M, unitInterval), IsCoerciveScale f X h :=
  ⟨canonicalScale f hX hfX, isCoerciveScale_canonicalScale f hX hfX⟩
end CanonicalScaleMetric

/-! ### 4. Scale Independence, Domain Closed Embedding, Complement, and Negligibility -/
/-- Induced continuous map `C(↥(Xᶜ), ↥(Yᶜ))` between complements when `f ⁻¹' Y = X`. -/
def complRestrict {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    (f : C(M, N)) {X : Set M} {Y : Set N} (hpre : f ⁻¹' Y = X) : C(↥(Xᶜ), ↥(Yᶜ)) where
  toFun x := ⟨f x.val, fun hy ↦ x.property (by have hx : x.val ∈ f ⁻¹' Y := hy; rwa [hpre] at hx)⟩
  continuous_toFun := (f.continuous.comp continuous_subtypeVal).subtype_mk _
@[simp, grind =] theorem coe_complRestrict_apply {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (f : C(M, N)) {X : Set M} {Y : Set N}
    (hpre : f ⁻¹' Y = X) (x : ↥(Xᶜ)) : ((complRestrict f hpre x) : N) = f x.val := by rfl

namespace ScaledRelativeCylinder
section PureScaleMaps
variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
private lemma pos_of_scale_bound {X : Set M} {h₁ h₂ : C(M, unitInterval)}
    (hh₁ : ∀ m, h₁ m = 0 ↔ m ∈ X) (hh₂ : ∀ m, h₂ m = 0 ↔ m ∈ X) {m : M}
    {s : Set.Ioc (0 : ℝ) 1} (hs : s.val ≤ (h₁ m : ℝ)) :
    0 < (h₁ m : ℝ) ∧ 0 < (h₂ m : ℝ) ∧ s.val * (h₂ m : ℝ) / (h₁ m : ℝ) ≤ (h₂ m : ℝ) := by
  have hp₁ : 0 < (h₁ m : ℝ) := lt_of_lt_of_le (mem_Ioc.mp s.property).1 hs
  have hp₂ : 0 < (h₂ m : ℝ) := lt_of_le_of_ne (h₂ m).property.1 (Ne.symm fun h0 ↦
    hp₁.ne' (congrArg Subtype.val ((hh₁ m).mpr ((hh₂ m).mp (Subtype.ext h0)))))
  exact ⟨hp₁, hp₂, (div_le_iff₀ hp₁).mpr (by linarith [mul_le_mul_of_nonneg_right hs hp₂.le])⟩
private def rescaleFun {f : C(M, N)} {X : Set M} {h₁ h₂ : C(M, unitInterval)}
    (hh₁ : ∀ m, h₁ m = 0 ↔ m ∈ X) (hh₂ : ∀ m, h₂ m = 0 ↔ m ∈ X)
    (z : ScaledRelativeCylinder f h₁) : ScaledRelativeCylinder f h₂ :=
  z.elim (fun m s hs _ ↦
    have hp := pos_of_scale_bound hh₁ hh₂ hs
    mkCyl (m := m) ⟨s.val * (h₂ m : ℝ) / (h₁ m : ℝ), mem_Ioc.mpr
      ⟨div_pos (mul_pos (mem_Ioc.mp s.property).1 hp.2.1) hp.1,
       le_trans hp.2.2 (mem_Icc.mp (h₂ m).property).2⟩⟩ hp.2.2) (fun n _ ↦ mkBase n)
private lemma rescaleFun_mkBase {f : C(M, N)} {X : Set M} {h₁ h₂ : C(M, unitInterval)}
    (hh₁ : ∀ m, h₁ m = 0 ↔ m ∈ X) (hh₂ : ∀ m, h₂ m = 0 ↔ m ∈ X) (n : N) :
    rescaleFun (f := f) hh₁ hh₂ (mkBase n) = mkBase n := elim_mkBase n _ _
private lemma rescaleFun_mkCyl {f : C(M, N)} {X : Set M} {h₁ h₂ : C(M, unitInterval)}
    (hh₁ : ∀ m, h₁ m = 0 ↔ m ∈ X) (hh₂ : ∀ m, h₂ m = 0 ↔ m ∈ X)
    {m : M} (s : Set.Ioc (0 : ℝ) 1) (hs : s.val ≤ (h₁ m : ℝ)) :
    let hp := pos_of_scale_bound hh₁ hh₂ hs
    rescaleFun (f := f) hh₁ hh₂ (mkCyl s hs) = mkCyl (m := m) ⟨s.val * (h₂ m : ℝ) / (h₁ m : ℝ),
      mem_Ioc.mpr ⟨div_pos (mul_pos (mem_Ioc.mp s.property).1 hp.2.1) hp.1,
        le_trans hp.2.2 (mem_Icc.mp (h₂ m).property).2⟩⟩ hp.2.2 := elim_mkCyl s hs _ _
private lemma rescaleFun_left_inv {f : C(M, N)} {X : Set M} {h₁ h₂ : C(M, unitInterval)}
    (hh₁ : ∀ m, h₁ m = 0 ↔ m ∈ X) (hh₂ : ∀ m, h₂ m = 0 ↔ m ∈ X)
    (z : ScaledRelativeCylinder f h₁) : rescaleFun hh₂ hh₁ (rescaleFun hh₁ hh₂ z) = z := by
  induction z using ind with
  | base n => rw [rescaleFun_mkBase, rescaleFun_mkBase]
  | cyl m s hs =>
    rw [rescaleFun_mkCyl, rescaleFun_mkCyl, mkCyl_inj]; refine ⟨rfl, Subtype.ext ?_⟩; dsimp only
    have hp := pos_of_scale_bound hh₁ hh₂ hs
    have hne₁ : (h₁ m : ℝ) ≠ 0 := hp.1.ne'; have hne₂ : (h₂ m : ℝ) ≠ 0 := hp.2.1.ne'; field_simp
private def complToCylFun {f : C(M, N)} {X : Set M} {h : C(M, unitInterval)}
    (hh : IsCoerciveScale f X h) {Y : Set N} (hpre : f ⁻¹' Y = X)
    (w : ↥((mkBase (f := f) (h := h) '' Y)ᶜ)) : MetrizableCylinder (complRestrict f hpre) :=
  w.val.elim (fun m s hs _ ↦
    have hh_pos : 0 < (h m : ℝ) := lt_of_lt_of_le (mem_Ioc.mp s.property).1 hs
    MetrizableCylinder.mkCyl ⟨m, (hh.pos_iff m).mp hh_pos⟩
      ⟨s.val / (h m : ℝ), mem_Ioc.mpr ⟨div_pos (mem_Ioc.mp s.property).1 hh_pos,
        (div_le_one hh_pos).mpr hs⟩⟩)
    (fun n hz ↦ MetrizableCylinder.mkBase ⟨n, fun hy ↦ w.property ⟨n, hy, hz.symm⟩⟩)
private lemma complToCylFun_mkBase {f : C(M, N)} {X : Set M} {h : C(M, unitInterval)}
    (hh : IsCoerciveScale f X h) {Y : Set N} (hpre : f ⁻¹' Y = X)
    {n : N} (hn : n ∉ Y) (hmem : mkBase (f := f) (h := h) n ∈ (mkBase '' Y)ᶜ) :
    complToCylFun hh hpre ⟨mkBase n, hmem⟩ = MetrizableCylinder.mkBase ⟨n, hn⟩ :=
  elim_mkBase n _ _
private lemma complToCylFun_mkCyl {f : C(M, N)} {X : Set M} {h : C(M, unitInterval)}
    (hh : IsCoerciveScale f X h) {Y : Set N} (hpre : f ⁻¹' Y = X) {m : M}
    (s : Set.Ioc (0 : ℝ) 1) (hs : s.val ≤ (h m : ℝ))
    (hmem : mkCyl (f := f) (h := h) s hs ∈ (mkBase '' Y)ᶜ) :
    have hh_pos : 0 < (h m : ℝ) := lt_of_lt_of_le (mem_Ioc.mp s.property).1 hs
    complToCylFun hh hpre ⟨mkCyl s hs, hmem⟩ =
      MetrizableCylinder.mkCyl ⟨m, (hh.pos_iff m).mp hh_pos⟩
        ⟨s.val / (h m : ℝ), mem_Ioc.mpr ⟨div_pos (mem_Ioc.mp s.property).1 hh_pos,
          (div_le_one hh_pos).mpr hs⟩⟩ := elim_mkCyl s hs _ _
private def cylToComplRaw {f : C(M, N)} {X : Set M} {h : C(M, unitInterval)}
    (hh : IsCoerciveScale f X h) {Y : Set N} (hpre : f ⁻¹' Y = X)
    (q : MetrizableCylinder (complRestrict f hpre)) : ScaledRelativeCylinder f h :=
  cylElim q (fun m t _ ↦
    have hh_pos : 0 < (h m.val : ℝ) := (hh.pos_iff m.val).mpr m.property
    have hle : t.val * (h m.val : ℝ) ≤ (h m.val : ℝ) :=
      mul_le_of_le_one_left hh_pos.le (mem_Ioc.mp t.property).2
    mkCyl (m := m.val) ⟨t.val * (h m.val : ℝ), mem_Ioc.mpr
      ⟨mul_pos (mem_Ioc.mp t.property).1 hh_pos, le_trans hle (h m.val).property.2⟩⟩ hle)
      (fun n _ ↦ mkBase n.val)
private lemma cylToComplRaw_mkBase {f : C(M, N)} {X : Set M} {h : C(M, unitInterval)}
    (hh : IsCoerciveScale f X h) {Y : Set N} (hpre : f ⁻¹' Y = X) (n : ↥(Yᶜ)) :
    cylToComplRaw hh hpre (MetrizableCylinder.mkBase n) = mkBase n.val := cylElim_mkBase n _ _
private lemma cylToComplRaw_mkCyl {f : C(M, N)} {X : Set M} {h : C(M, unitInterval)}
    (hh : IsCoerciveScale f X h) {Y : Set N} (hpre : f ⁻¹' Y = X)
    (m : ↥(Xᶜ)) (t : Set.Ioc (0 : ℝ) 1) :
    have hle :=
      mul_le_of_le_one_left ((hh.pos_iff m.val).mpr m.property).le (mem_Ioc.mp t.property).2
    cylToComplRaw hh hpre (MetrizableCylinder.mkCyl m t) = mkCyl (m := m.val)
      ⟨t.val * (h m.val : ℝ), mem_Ioc.mpr
        ⟨mul_pos (mem_Ioc.mp t.property).1 ((hh.pos_iff m.val).mpr m.property),
          le_trans hle (h m.val).property.2⟩⟩ hle := cylElim_mkCyl m t _ _
private def cylToComplFun {f : C(M, N)} {X : Set M} {h : C(M, unitInterval)}
    (hh : IsCoerciveScale f X h) {Y : Set N} (hpre : f ⁻¹' Y = X)
    (q : MetrizableCylinder (complRestrict f hpre)) : ↥((mkBase (f := f) (h := h) '' Y)ᶜ) :=
  ⟨cylToComplRaw hh hpre q, by
    induction q using MetrizableCylinder.ind with
    | base n =>
      rw [cylToComplRaw_mkBase]; rintro ⟨y, hy, heq⟩; exact n.property (mkBase_inj.mp heq ▸ hy)
    | cyl m t =>
      rw [cylToComplRaw_mkCyl]; rintro ⟨y, _, heq⟩; exact mkCyl_ne_mkBase _ _ y heq.symm⟩
private def subClamp (s t : unitInterval) : unitInterval :=
  ⟨max ((s : ℝ) - (t : ℝ)) 0,
    ⟨le_max_right _ _, max_le (by linarith [t.property.1, s.property.2]) zero_le_one⟩⟩
private def pushCylFun (f : C(M, N)) (H : C(N × unitInterval, N))
    (p : MetrizableCylinder f × unitInterval) : MetrizableCylinder f :=
  cylElim p.1 (fun m s _ ↦
    let su : unitInterval := ⟨s.val, Set.Ioc_subset_Icc_self s.property⟩
    if (p.2 : ℝ) < s.val then MetrizableCylinder.mkPair m (subClamp su p.2)
    else MetrizableCylinder.mkBase (H (f m, subClamp p.2 su)))
    (fun n _ ↦ MetrizableCylinder.mkBase (H (n, p.2)))
private lemma pushCylFun_mkBase (f : C(M, N)) (H : C(N × unitInterval, N))
    (n : N) (t : unitInterval) :
    pushCylFun f H (MetrizableCylinder.mkBase n, t) = MetrizableCylinder.mkBase (H (n, t)) :=
  cylElim_mkBase n _ _
private lemma pushCylFun_mkCyl (f : C(M, N)) (H : C(N × unitInterval, N))
    (m : M) (s : Set.Ioc (0 : ℝ) 1) (t : unitInterval) :
    pushCylFun f H (MetrizableCylinder.mkCyl m s, t) =
      if (t : ℝ) < s.val then
        MetrizableCylinder.mkPair m (subClamp ⟨s.val, Set.Ioc_subset_Icc_self s.property⟩ t)
      else MetrizableCylinder.mkBase
        (H (f m, subClamp t ⟨s.val, Set.Ioc_subset_Icc_self s.property⟩)) :=
  cylElim_mkCyl m s _ _
end PureScaleMaps

section CoerciveProperties
variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  [MetrizableSpace M] [MetrizableSpace N] {f : C(M, N)} {X : Set M}
private lemma tendsto_zero_of_coercive_bound {h₁ : C(M, unitInterval)}
    (hh₁ : IsCoerciveScale f X h₁) {z : ℕ → ScaledRelativeCylinder f h₁} {n : N}
    (hz : Tendsto z atTop (𝓝 (mkBase n))) {φ : M → ℝ} (hφ0 : ∀ m, 0 ≤ φ m) (hφ1 : ∀ m, φ m ≤ 1)
    (hφX : ∀ x ∈ X, f x = n → ContinuousAt φ x ∧ φ x = 0) {val : ℕ → ℝ} (hval0 : ∀ k, 0 ≤ val k)
    (hval_base : ∀ k n', z k = mkBase n' → val k = 0)
    (hval_cyl : ∀ k (m : M) (s : Set.Ioc (0 : ℝ) 1) (hs : s.val ≤ (h₁ m : ℝ)),
      z k = mkCyl s hs → val k = s.val / (h₁ m : ℝ) * φ m) : Tendsto val atTop (𝓝 (0 : ℝ)) := by
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot; obtain ⟨ε, hε, hex⟩ := hnot
  have hex' : ∀ N : ℕ, ∃ k ≥ N, ε ≤ val k := fun N ↦ by
    obtain ⟨k, hk, hd⟩ := hex N; rw [Real.dist_0_eq_abs, abs_of_nonneg (hval0 k)] at hd
    exact ⟨k, hk, hd⟩
  let ns : ℕ → ℕ := Nat.rec (hex' 0).choose fun _ prev ↦ (hex' (prev + 1)).choose
  have hns : StrictMono ns := strictMono_nat_of_lt_succ fun j ↦
    Nat.lt_of_succ_le (hex' (ns j + 1)).choose_spec.1
  have hval_ge : ∀ j, ε ≤ val (ns j) := fun j ↦ by
    cases j <;> [exact (hex' 0).choose_spec.2; exact (hex' _).choose_spec.2]
  have hcyl : ∀ j, ∃ (m : M) (s : Set.Ioc (0 : ℝ) 1) (hs : s.val ≤ (h₁ m : ℝ)),
      z (ns j) = mkCyl s hs := fun j ↦ by
    induction zj : z (ns j) using ind with
    | cyl m s hs => exact ⟨m, s, hs, rfl⟩
    | base n' => linarith [hval_base (ns j) n' zj, hval_ge j]
  choose u s hs hz_eq using hcyl
  obtain ⟨hht_lim, hproj_lim⟩ := MetrizableCylinder.tendsto_mkBase_iff_seq.mp
    ((isEmbedding_toCylinder.tendsto_nhds_iff.mp hz).comp hns.tendsto_atTop)
  have hs_lim : Tendsto (fun j ↦ (s j).val) atTop (𝓝 (0 : ℝ)) := hht_lim.congr fun j ↦ by
    simp [Function.comp_apply, hz_eq j, MetrizableCylinder.height_mkCyl]
  have hfu_lim : Tendsto (fun j ↦ f (u j)) atTop (𝓝 n) :=
    hproj_lim.congr fun j ↦ by simp [Function.comp_apply, hz_eq j]
  have hh₁_lim : Tendsto (fun j ↦ h₁ (u j)) atTop (𝓝 0) := by
    rw [tendsto_subtype_rng, Icc.coe_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hs_lim.div_const ε) (fun j ↦ (h₁ (u j)).property.1) fun j ↦ ?_
    have hv := hval_ge j; rw [hval_cyl (ns j) (u j) (s j) (hs j) (hz_eq j)] at hv
    have hh_pos : 0 < (h₁ (u j) : ℝ) := lt_of_lt_of_le (mem_Ioc.mp (s j).property).1 (hs j)
    have hε_le : ε ≤ (s j).val / (h₁ (u j) : ℝ) := le_trans hv
      (by nlinarith [div_nonneg (mem_Ioc.mp (s j).property).1.le hh_pos.le, hφ1 (u j)])
    rw [le_div_iff₀ hh_pos] at hε_le; rw [le_div_iff₀ hε]; linarith
  obtain ⟨x, hxX, ms, hms, hu_sub⟩ := hh₁.2 u n hh₁_lim hfu_lim
  obtain ⟨hφ_cont, hφ_zero⟩ := hφX x hxX (tendsto_nhds_unique
    (f.continuous.continuousAt.tendsto.comp hu_sub) (hfu_lim.comp hms.tendsto_atTop))
  have hφ_lim : Tendsto (fun i ↦ φ (u (ms i))) atTop (𝓝 (0 : ℝ)) :=
    hφ_zero ▸ hφ_cont.tendsto.comp hu_sub
  refine absurd (ge_of_tendsto hφ_lim (Filter.Eventually.of_forall fun i ↦ ?_)) (not_le.mpr hε)
  have hv := hval_ge (ms i)
  rw [hval_cyl (ns (ms i)) (u (ms i)) (s (ms i)) (hs (ms i)) (hz_eq (ms i))] at hv
  have hs_le1 : (s (ms i)).val / (h₁ (u (ms i)) : ℝ) ≤ 1 :=
    (div_le_one (lt_of_lt_of_le (mem_Ioc.mp (s (ms i)).property).1 (hs (ms i)))).mpr (hs (ms i))
  nlinarith [hs_le1, hφ0 (u (ms i))]
private lemma continuous_rescaleFun {h₁ h₂ : C(M, unitInterval)}
    (hh₁ : IsCoerciveScale f X h₁) (hh₂ : IsCoerciveScale f X h₂) :
    Continuous (rescaleFun (f := f) hh₁.eq_zero_iff hh₂.eq_zero_iff) := by
  rw [isEmbedding_toCylinder.continuous_iff]; refine SeqContinuous.continuous fun u z huz ↦ ?_
  induction z using ind with
  | base n =>
    rw [Function.comp_apply, rescaleFun_mkBase, toCylinder_mkBase]
    refine MetrizableCylinder.tendsto_mkBase_iff_seq.mpr ⟨?_, ?_⟩
    · refine tendsto_zero_of_coercive_bound hh₁ huz
        (fun m ↦ (h₂ m).property.1) (fun m ↦ (h₂ m).property.2)
        (fun x hx _ ↦ ⟨(continuous_subtypeVal.comp h₂.continuous).continuousAt,
          (hh₂.coe_eq_zero_iff x).mpr hx⟩)
        (fun k ↦ ((rescaleFun hh₁.eq_zero_iff hh₂.eq_zero_iff (u k)).toCylinder.height).property.1)
        (fun k _ hk ↦ by simp [hk, rescaleFun_mkBase, MetrizableCylinder.height_mkBase])
        (fun k m s hs hk ↦ by
          simp [hk, rescaleFun_mkCyl, MetrizableCylinder.height_mkCyl]; ring)
    · have hlim := ((proj f h₁).continuous.continuousAt.tendsto.comp huz)
      rw [proj_mkBase] at hlim; refine hlim.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]; induction u k using ind with
      | base _ => simp [rescaleFun_mkBase]
      | cyl _ _ _ => simp [rescaleFun_mkCyl]
  | cyl m s hs =>
    rw [Function.comp_apply, rescaleFun_mkCyl, toCylinder_mkCyl]
    obtain ⟨hht, hleft⟩ := tendsto_mkCyl_iff_height_leftProj.mp
      (by simpa using isEmbedding_toCylinder.tendsto_nhds_iff.mp huz)
    have hh₂_l := (continuous_subtypeVal.comp h₂.continuous).continuousAt.tendsto.comp hleft
    have hh₁_l := (continuous_subtypeVal.comp h₁.continuous).continuousAt.tendsto.comp hleft
    have hev := eventually_scaledCyl_of_height_pos (mem_Ioc.mp s.property).1 hht
      (P := fun zk ↦ (((rescaleFun hh₁.eq_zero_iff hh₂.eq_zero_iff zk).toCylinder).height : ℝ) =
        (zk.toCylinder.height : ℝ) * (h₂ (zk.toCylinder.toJoin.leftProj m) : ℝ) /
          (h₁ (zk.toCylinder.toJoin.leftProj m) : ℝ) ∧
        (rescaleFun hh₁.eq_zero_iff hh₂.eq_zero_iff zk).toCylinder.toJoin.leftProj m =
          zk.toCylinder.toJoin.leftProj m) fun mk sk hsk ↦ by
      simp [rescaleFun_mkCyl, MetrizableCylinder.height_mkCyl, MetrizableCylinder.leftProj_mkCyl]
    exact tendsto_mkCyl_iff_height_leftProj.mpr ⟨((hht.mul hh₂_l).div hh₁_l
      (pos_of_scale_bound hh₁.eq_zero_iff hh₂.eq_zero_iff hs).1.ne').congr'
      (hev.mono fun k hk ↦ hk.1.symm), hleft.congr' (hev.mono fun k hk ↦ hk.2.symm)⟩
/-- Canonical base-fixing homeomorphism
`ScaledRelativeCylinder f h₁ ≃ₜ ScaledRelativeCylinder f h₂` for coercive scales. -/
def scaleHomeomorph {h₁ h₂ : C(M, unitInterval)}
    (hh₁ : IsCoerciveScale f X h₁) (hh₂ : IsCoerciveScale f X h₂) :
    ScaledRelativeCylinder f h₁ ≃ₜ ScaledRelativeCylinder f h₂ where
  toFun := rescaleFun hh₁.eq_zero_iff hh₂.eq_zero_iff
  invFun := rescaleFun hh₂.eq_zero_iff hh₁.eq_zero_iff
  left_inv := rescaleFun_left_inv hh₁.eq_zero_iff hh₂.eq_zero_iff
  right_inv := rescaleFun_left_inv hh₂.eq_zero_iff hh₁.eq_zero_iff
  continuous_toFun := continuous_rescaleFun hh₁ hh₂
  continuous_invFun := continuous_rescaleFun hh₂ hh₁
@[simp] theorem scaleHomeomorph_mkBase {h₁ h₂ : C(M, unitInterval)}
    (hh₁ : IsCoerciveScale f X h₁) (hh₂ : IsCoerciveScale f X h₂) (n : N) :
    scaleHomeomorph hh₁ hh₂ (mkBase n) = mkBase n :=
  rescaleFun_mkBase hh₁.eq_zero_iff hh₂.eq_zero_iff n
@[simp] theorem scaleHomeomorph_symm {h₁ h₂ : C(M, unitInterval)}
    (hh₁ : IsCoerciveScale f X h₁) (hh₂ : IsCoerciveScale f X h₂) :
    (scaleHomeomorph hh₁ hh₂).symm = scaleHomeomorph hh₂ hh₁ := by rfl
@[simp] theorem inclDom_of_eq_zero {h : C(M, unitInterval)} {m : M} (hm : h m = 0) :
    inclDom f h m = mkBase (f m) :=
  ext (by rw [toCylinder_inclDom, hm, MetrizableCylinder.mkPair_zero, toCylinder_mkBase])
theorem inclDom_of_mem {h : C(M, unitInterval)} (hh : IsCoerciveScale f X h) {m : M}
    (hm : m ∈ X) : inclDom f h m = mkBase (f m) := inclDom_of_eq_zero ((hh.eq_zero_iff m).mpr hm)
theorem inclDom_of_notMem {h : C(M, unitInterval)} (hh : IsCoerciveScale f X h) {m : M}
    (hm : m ∉ X) :
    inclDom f h m =
      mkCyl ⟨(h m : ℝ), mem_Ioc.mpr ⟨(hh.pos_iff m).mpr hm, (h m).property.2⟩⟩ le_rfl :=
  ext (by rw [toCylinder_inclDom, MetrizableCylinder.mkPair_of_pos m ((hh.pos_iff m).mpr hm),
    toCylinder_mkCyl])
@[simp] theorem scaleHomeomorph_inclDom {h₁ h₂ : C(M, unitInterval)}
    (hh₁ : IsCoerciveScale f X h₁) (hh₂ : IsCoerciveScale f X h₂) (m : M) :
    scaleHomeomorph hh₁ hh₂ (inclDom f h₁ m) = inclDom f h₂ m := by
  by_cases hm : m ∈ X
  · rw [inclDom_of_mem hh₁ hm, inclDom_of_mem hh₂ hm, scaleHomeomorph_mkBase]
  · rw [inclDom_of_notMem hh₁ hm, inclDom_of_notMem hh₂ hm]
    change rescaleFun hh₁.eq_zero_iff hh₂.eq_zero_iff _ = _; rw [rescaleFun_mkCyl, mkCyl_inj]
    exact ⟨rfl, Subtype.ext (mul_div_cancel_left₀ (h₂ m : ℝ) ((hh₁.pos_iff m).mpr hm).ne')⟩
theorem inclDom_preimage_range_mkBase {h : C(M, unitInterval)} (hh : IsCoerciveScale f X h) :
    inclDom f h ⁻¹' Set.range (mkBase (f := f) (h := h)) = X := by
  ext m; rw [mem_preimage, ← height_eq_zero_iff, height_inclDom, hh.eq_zero_iff]
theorem inclDom_preimage_image_mkBase {h : C(M, unitInterval)} (hh : IsCoerciveScale f X h)
    {Y : Set N} (hpre : f ⁻¹' Y = X) : inclDom f h ⁻¹' (mkBase (f := f) (h := h) '' Y) = X := by
  ext m; simp only [mem_preimage, mem_image]
  exact ⟨fun ⟨y, _, hy⟩ ↦ inclDom_preimage_range_mkBase hh ▸ ⟨y, hy⟩,
    fun hm ↦ ⟨f m, by rwa [← mem_preimage, hpre], (inclDom_of_mem hh hm).symm⟩⟩
theorem range_inclDom_inter_image_mkBase {h : C(M, unitInterval)} (hh : IsCoerciveScale f X h)
    {Y : Set N} (hpre : f ⁻¹' Y = X) : Set.range (inclDom f h) ∩ (mkBase (f := f) (h := h) '' Y) =
      mkBase (f := f) (h := h) '' (f '' X) := by
  ext z; simp only [mem_inter_iff, mem_range, mem_image]; refine ⟨?_, ?_⟩
  · rintro ⟨⟨m, rfl⟩, y, hy, hmy⟩
    have hm : m ∈ X := inclDom_preimage_image_mkBase hh hpre ▸ ⟨y, hy, hmy⟩
    exact ⟨f m, ⟨m, hm, rfl⟩, (inclDom_of_mem hh hm).symm⟩
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨⟨m, inclDom_of_mem hh hm⟩, f m, by rwa [← mem_preimage, hpre], rfl⟩
theorem range_inclDom_inter_image_mkBase_eq_image {h : C(M, unitInterval)}
    (hh : IsCoerciveScale f X h) {Y : Set N} (hpre : f ⁻¹' Y = X) :
    Set.range (inclDom f h) ∩ (mkBase (f := f) (h := h) '' Y) = inclDom f h '' X := by
  rw [range_inclDom_inter_image_mkBase hh hpre]; ext z; simp only [mem_image]
  exact ⟨fun ⟨_, ⟨m, hm, rfl⟩, hnz⟩ ↦ hnz ▸ ⟨m, hm, inclDom_of_mem hh hm⟩,
    fun ⟨m, hm, hmz⟩ ↦ hmz ▸ ⟨f m, ⟨m, hm, rfl⟩, (inclDom_of_mem hh hm).symm⟩⟩
theorem isEmbedding_inclDomCompl {h : C(M, unitInterval)} (hh : IsCoerciveScale f X h) :
    IsEmbedding (fun m : ↥(Xᶜ) ↦ inclDom f h m.val) := by
  let γ : ↥(Xᶜ) → M × Set.Ioc (0 : ℝ) 1 :=
    fun m ↦ (m.val, ⟨(h m.val : ℝ),
      mem_Ioc.mpr ⟨(hh.pos_iff m.val).mpr m.property, (h m.val).property.2⟩⟩)
  have hγ : IsEmbedding γ := IsEmbedding.of_comp (continuous_subtypeVal.prodMk
    ((continuous_subtypeVal.comp (h.continuous.comp continuous_subtypeVal)).subtype_mk _))
    continuous_fst IsEmbedding.subtypeVal
  have hcomp :
      (toCylinder ∘ fun m : ↥(Xᶜ) ↦ inclDom f h m.val) = MetrizableCylinder.cylOpen f ∘ γ :=
    funext fun m ↦ by
      dsimp [Function.comp, γ]
      rw [toCylinder_inclDom,
        MetrizableCylinder.mkPair_of_pos m.val ((hh.pos_iff m.val).mpr m.property),
        MetrizableCylinder.cylOpen_apply]
  exact isEmbedding_toCylinder.of_comp_iff.mp
    (hcomp ▸ (MetrizableCylinder.isOpenEmbedding_cylOpen f).isEmbedding.comp hγ)
theorem isClosedMap_inclDom {h : C(M, unitInterval)} (hh : IsCoerciveScale f X h) :
    IsClosedMap (inclDom f h) := fun S hS ↦ IsSeqClosed.isClosed fun w z hw hwz ↦ by
  choose u huS huw using hw
  have huz : Tendsto (fun k ↦ (inclDom f h (u k)).toCylinder) atTop (𝓝 z.toCylinder) :=
    (isEmbedding_toCylinder.tendsto_nhds_iff.mp hwz).congr fun k ↦
      congrArg toCylinder (huw k).symm
  induction z using ind with
  | base n =>
    rw [toCylinder_mkBase] at huz
    obtain ⟨hht, hp⟩ := MetrizableCylinder.tendsto_mkBase_iff_seq.mp huz
    obtain ⟨x, -, ns, hns, hsub⟩ := hh.2 u n
      ((tendsto_subtype_rng.trans (by rw [Icc.coe_zero])).mpr
        (hht.congr fun k ↦ by rw [toCylinder_inclDom, MetrizableCylinder.height_mkPair]))
      (hp.congr fun k ↦ by rw [toCylinder_inclDom, MetrizableCylinder.proj_mkPair])
    exact tendsto_nhds_unique (hwz.comp hns.tendsto_atTop)
      (((inclDom f h).continuous.continuousAt.tendsto.comp hsub).congr fun j ↦ huw (ns j)) ▸
      mem_image_of_mem _ (hS.isSeqClosed (fun j ↦ huS (ns j)) hsub)
  | cyl m s _ =>
    rw [toCylinder_mkCyl] at huz
    obtain ⟨hht, hleft⟩ := tendsto_mkCyl_iff_height_leftProj.mp huz
    have hu_lim : Tendsto u atTop (𝓝 m) := hleft.congr'
      ((hht.eventually (Ioi_mem_nhds (mem_Ioc.mp s.property).1)).mono fun k hk ↦ by
        rw [toCylinder_inclDom, MetrizableCylinder.height_mkPair] at hk
        rw [toCylinder_inclDom, MetrizableCylinder.mkPair_of_pos (u k) hk,
          MetrizableCylinder.leftProj_mkCyl])
    exact tendsto_nhds_unique hwz
      (((inclDom f h).continuous.continuousAt.tendsto.comp hu_lim).congr huw) ▸
      mem_image_of_mem _ (hS.isSeqClosed huS hu_lim)
theorem inclDom_injective {h : C(M, unitInterval)} (hh : IsCoerciveScale f X h)
    (hinj : Set.InjOn f X) : Injective (inclDom f h) := fun m₁ m₂ heq ↦ by
  by_cases hm₁ : m₁ ∈ X
  · have hm₂ : m₂ ∈ X := inclDom_preimage_range_mkBase hh ▸
      (show inclDom f h m₂ ∈ Set.range mkBase by
        rw [← heq, inclDom_of_mem hh hm₁]; exact ⟨_, rfl⟩)
    rw [inclDom_of_mem hh hm₁, inclDom_of_mem hh hm₂, mkBase_inj] at heq; exact hinj hm₁ hm₂ heq
  · have hm₂ : m₂ ∉ X := fun h2 ↦ hm₁ (inclDom_preimage_range_mkBase hh ▸
      (show inclDom f h m₁ ∈ Set.range mkBase by rw [heq, inclDom_of_mem hh h2]; exact ⟨_, rfl⟩))
    rw [inclDom_of_notMem hh hm₁, inclDom_of_notMem hh hm₂, mkCyl_inj] at heq; exact heq.1
theorem isClosedEmbedding_inclDom {h : C(M, unitInterval)} (hh : IsCoerciveScale f X h)
    (hinj : Set.InjOn f X) : IsClosedEmbedding (inclDom f h) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap (inclDom f h).continuous
    (inclDom_injective hh hinj) (isClosedMap_inclDom hh)
private lemma continuous_complToCyl {h : C(M, unitInterval)} (hh : IsCoerciveScale f X h)
    {Y : Set N} (hpre : f ⁻¹' Y = X) : Continuous (complToCylFun hh hpre) := by
  refine SeqContinuous.continuous fun u ⟨z, hz_mem⟩ huw ↦ ?_
  have huz : Tendsto (fun k ↦ (u k).val) atTop (𝓝 z) :=
    continuous_subtypeVal.continuousAt.tendsto.comp huw
  induction z using ind with
  | base n =>
    have hn : n ∉ Y := fun hy ↦ hz_mem ⟨n, hy, rfl⟩
    rw [complToCylFun_mkBase hh hpre hn hz_mem]
    refine MetrizableCylinder.tendsto_mkBase_iff_seq.mpr ⟨?_, tendsto_subtype_rng.mpr ?_⟩
    · refine tendsto_zero_of_coercive_bound hh huz (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
        (fun x _ hfxn ↦ (hn (by rwa [← hfxn, ← mem_preimage, hpre])).elim)
        (fun k ↦ ((complToCylFun hh hpre (u k)).height).property.1) (fun k n' hk ↦ ?_)
        (fun k m s hs hk ↦ ?_)
      · have hsub : u k = ⟨mkBase n', hk ▸ (u k).property⟩ := Subtype.ext hk
        change ((complToCylFun hh hpre (u k)).height : ℝ) = 0
        rw [hsub, complToCylFun_mkBase hh hpre (fun hy ↦ (u k).property ⟨n', hy, hk.symm⟩),
          MetrizableCylinder.height_mkBase, Icc.coe_zero]
      · have hsub : u k = ⟨mkCyl s hs, hk ▸ (u k).property⟩ := Subtype.ext hk
        change ((complToCylFun hh hpre (u k)).height : ℝ) = s.val / (h m : ℝ) * 1
        rw [hsub, complToCylFun_mkCyl hh hpre s hs, MetrizableCylinder.height_mkCyl, mul_one]
    · have hp_lim := (proj f h).continuous.continuousAt.tendsto.comp huz
      rw [proj_mkBase] at hp_lim; refine hp_lim.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]; rcases u k with ⟨zk, hzk⟩; induction zk using ind with
      | base nk =>
        change proj f h (mkBase nk) = (MetrizableCylinder.proj (complRestrict f hpre)
          (complToCylFun hh hpre ⟨mkBase nk, hzk⟩) : N)
        rw [complToCylFun_mkBase hh hpre (fun hy ↦ hzk ⟨nk, hy, rfl⟩) hzk,
          MetrizableCylinder.proj_mkBase, proj_mkBase]
      | cyl mk sk hsk =>
        change proj f h (mkCyl sk hsk) = (MetrizableCylinder.proj (complRestrict f hpre)
          (complToCylFun hh hpre ⟨mkCyl sk hsk, hzk⟩) : N)
        rw [complToCylFun_mkCyl hh hpre sk hsk hzk, MetrizableCylinder.proj_mkCyl,
          coe_complRestrict_apply, proj_mkCyl]
  | cyl m s hs =>
    rw [complToCylFun_mkCyl hh hpre s hs hz_mem]
    obtain ⟨hht, hleft⟩ := tendsto_mkCyl_iff_height_leftProj.mp
      (by simpa using isEmbedding_toCylinder.tendsto_nhds_iff.mp huz)
    have hdiv := hht.div ((continuous_subtypeVal.comp h.continuous).continuousAt.tendsto.comp
      hleft) (lt_of_lt_of_le (mem_Ioc.mp s.property).1 hs).ne'
    have hev := eventually_scaledCyl_of_height_pos (z := fun k ↦ (u k).val)
      (mem_Ioc.mp s.property).1 hht
      (P := fun zk ↦ ∀ hzk, (((complToCylFun hh hpre ⟨zk, hzk⟩).height : ℝ) =
        (zk.toCylinder.height : ℝ) / (h (zk.toCylinder.toJoin.leftProj m) : ℝ)) ∧
        ((complToCylFun hh hpre ⟨zk, hzk⟩).toJoin.leftProj
          ⟨m, (hh.pos_iff m).mp (lt_of_lt_of_le (mem_Ioc.mp s.property).1 hs)⟩).val =
          zk.toCylinder.toJoin.leftProj m) fun mk sk hsk hzk ↦ by
        simp [complToCylFun_mkCyl hh hpre sk hsk hzk, MetrizableCylinder.height_mkCyl,
          MetrizableCylinder.leftProj_mkCyl]
    exact tendsto_mkCyl_iff_height_leftProj.mpr
      ⟨hdiv.congr' (hev.mono fun k hk ↦ (hk (u k).property).1.symm),
       tendsto_subtype_rng.mpr (hleft.congr' (hev.mono fun k hk ↦ (hk (u k).property).2.symm))⟩
private lemma continuous_cylToCompl {h : C(M, unitInterval)} (hh : IsCoerciveScale f X h)
    {Y : Set N} (hpre : f ⁻¹' Y = X) : Continuous (cylToComplFun hh hpre) := by
  rw [IsEmbedding.subtypeVal.continuous_iff]; refine SeqContinuous.continuous fun u q huq ↦ ?_
  rw [isEmbedding_toCylinder.tendsto_nhds_iff]
  change Tendsto (fun k ↦ (cylToComplRaw hh hpre (u k)).toCylinder) atTop
    (𝓝 (cylToComplRaw hh hpre q).toCylinder)
  induction q using MetrizableCylinder.ind with
  | base n =>
    rw [cylToComplRaw_mkBase, toCylinder_mkBase]
    obtain ⟨hht, hp⟩ := MetrizableCylinder.tendsto_mkBase_iff_seq.mp huq
    refine MetrizableCylinder.tendsto_mkBase_iff_seq.mpr
      ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hht
        (fun k ↦ (((cylToComplRaw hh hpre (u k)).toCylinder).height).property.1) fun k ↦ ?_,
       (continuous_subtypeVal.continuousAt.tendsto.comp hp).congr fun k ↦ ?_⟩
    · dsimp only [Function.comp_apply]; induction u k using MetrizableCylinder.ind with
      | base _ => simp [cylToComplRaw_mkBase]
      | cyl mk tk =>
        simp only [cylToComplRaw_mkCyl, toCylinder_mkCyl, MetrizableCylinder.height_mkCyl]
        exact mul_le_of_le_one_right (mem_Ioc.mp tk.property).1.le (h mk.val).property.2
    · dsimp only [Function.comp_apply]; induction u k using MetrizableCylinder.ind with
      | base _ => simp [cylToComplRaw_mkBase]
      | cyl mk tk =>
        rw [cylToComplRaw_mkCyl, toCylinder_mkCyl, MetrizableCylinder.proj_mkCyl,
          MetrizableCylinder.proj_mkCyl, coe_complRestrict_apply]
  | cyl m t =>
    rw [cylToComplRaw_mkCyl, toCylinder_mkCyl]
    obtain ⟨hht, hleft⟩ := tendsto_mkCyl_iff_height_leftProj.mp huq
    have hm_val := continuous_subtypeVal.continuousAt.tendsto.comp hleft
    have hev := eventually_cyl_of_height_pos (mem_Ioc.mp t.property).1 hht
      (P := fun qk ↦ (((cylToComplRaw hh hpre qk).toCylinder).height : ℝ) =
        (qk.height : ℝ) * (h (qk.toJoin.leftProj m).val : ℝ) ∧
        (cylToComplRaw hh hpre qk).toCylinder.toJoin.leftProj m.val =
        (qk.toJoin.leftProj m).val) fun mk tk ↦ by
      simp [cylToComplRaw_mkCyl, MetrizableCylinder.height_mkCyl,
        MetrizableCylinder.leftProj_mkCyl]
    exact tendsto_mkCyl_iff_height_leftProj.mpr
      ⟨(hht.mul ((continuous_subtypeVal.comp h.continuous).continuousAt.tendsto.comp
        hm_val)).congr' (hev.mono fun k hk ↦ hk.1.symm),
       hm_val.congr' (hev.mono fun k hk ↦ hk.2.symm)⟩
/-- Homeomorphism between `(mkBase '' Y)ᶜ` in `ScaledRelativeCylinder f h` and
`MetrizableCylinder (complRestrict f hpre)` for any coercive scale `h` and `f ⁻¹' Y = X`. -/
def complHomeomorphCylinder {h : C(M, unitInterval)} (hh : IsCoerciveScale f X h)
    {Y : Set N} (hpre : f ⁻¹' Y = X) :
    ↥((mkBase (f := f) (h := h) '' Y)ᶜ) ≃ₜ MetrizableCylinder (complRestrict f hpre) where
  toFun := complToCylFun hh hpre; invFun := cylToComplFun hh hpre
  left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext <| by
    induction z using ind with
    | base n =>
      rw [complToCylFun_mkBase hh hpre (fun hy ↦ hz ⟨n, hy, rfl⟩) hz]
      exact cylToComplRaw_mkBase hh hpre _
    | cyl m s hs =>
      rw [complToCylFun_mkCyl hh hpre s hs hz]; change cylToComplRaw hh hpre _ = _
      rw [cylToComplRaw_mkCyl hh hpre, mkCyl_inj]
      exact ⟨rfl, Subtype.ext
        (div_mul_cancel₀ s.val (lt_of_lt_of_le (mem_Ioc.mp s.property).1 hs).ne')⟩
  right_inv q := by
    induction q using MetrizableCylinder.ind with
    | base n =>
      have hmem : mkBase (f := f) (h := h) n.val ∈ (mkBase '' Y)ᶜ :=
        fun ⟨y, hy, heq⟩ ↦ n.property (mkBase_inj.mp heq ▸ hy)
      rw [show cylToComplFun hh hpre (MetrizableCylinder.mkBase n) = ⟨mkBase n.val, hmem⟩ from
        Subtype.ext (cylToComplRaw_mkBase hh hpre n), complToCylFun_mkBase hh hpre n.property hmem]
    | cyl m t =>
      have hmem : (cylToComplRaw hh hpre (MetrizableCylinder.mkCyl m t)) ∈ (mkBase '' Y)ᶜ := by
        rw [cylToComplRaw_mkCyl]; rintro ⟨y, _, heq⟩; exact mkCyl_ne_mkBase _ _ y heq.symm
      have hsub : cylToComplFun hh hpre (MetrizableCylinder.mkCyl m t) = ⟨_, hmem⟩ := rfl
      rw [hsub]; change complToCylFun hh hpre ⟨cylToComplRaw hh hpre _, hmem⟩ = _
      simp only [cylToComplRaw_mkCyl] at hmem ⊢
      rw [complToCylFun_mkCyl hh hpre _ _ hmem, MetrizableCylinder.mkCyl_inj]
      exact ⟨Subtype.ext rfl,
        Subtype.ext (mul_div_cancel_right₀ t.val ((hh.pos_iff m.val).mpr m.property).ne')⟩
  continuous_toFun := continuous_complToCyl hh hpre
  continuous_invFun := continuous_cylToCompl hh hpre
@[simp] theorem complHomeomorphCylinder_mkBase {h : C(M, unitInterval)}
    (hh : IsCoerciveScale f X h) {Y : Set N} (hpre : f ⁻¹' Y = X) {n : N} (hn : n ∉ Y)
    (hmem : mkBase (f := f) (h := h) n ∈ (mkBase '' Y)ᶜ) :
    complHomeomorphCylinder hh hpre ⟨mkBase n, hmem⟩ = MetrizableCylinder.mkBase ⟨n, hn⟩ :=
  complToCylFun_mkBase hh hpre hn hmem
@[simp] theorem complHomeomorphCylinder_inclDom {h : C(M, unitInterval)}
    (hh : IsCoerciveScale f X h) {Y : Set N} (hpre : f ⁻¹' Y = X) (m : ↥(Xᶜ))
    (hmem : inclDom f h m.val ∈ (mkBase (f := f) (h := h) '' Y)ᶜ) :
    complHomeomorphCylinder hh hpre ⟨inclDom f h m.val, hmem⟩ = MetrizableCylinder.mkTop m := by
  have hsub : (⟨inclDom f h m.val, hmem⟩ : ↥((mkBase (f := f) (h := h) '' Y)ᶜ)) =
      ⟨mkCyl ⟨(h m.val : ℝ),
          mem_Ioc.mpr ⟨(hh.pos_iff m.val).mpr m.property, (h m.val).property.2⟩⟩ le_rfl,
        fun ⟨y, _, heq⟩ ↦ mkCyl_ne_mkBase _ _ y heq.symm⟩ :=
    Subtype.ext (inclDom_of_notMem hh m.property)
  change complToCylFun hh hpre _ = _
  rw [hsub, complToCylFun_mkCyl, MetrizableCylinder.mkCyl_of_eq_one]
  exact div_self ((hh.pos_iff m.val).mpr m.property).ne'
omit [MetrizableSpace M] [MetrizableSpace N] in
private lemma height_pushCylFun {H : C(N × unitInterval, N)} (x : MetrizableCylinder f)
    (t : unitInterval) :
    ((pushCylFun f H (x, t)).height : ℝ) = max ((x.height : ℝ) - (t : ℝ)) 0 := by
  induction x using MetrizableCylinder.ind with
  | base n => simp [pushCylFun_mkBase, max_eq_right (neg_nonpos.mpr t.property.1)]
  | cyl m s =>
    rw [pushCylFun_mkCyl, MetrizableCylinder.height_mkCyl]; split_ifs with ht
    · rw [MetrizableCylinder.height_mkPair]; rfl
    · rw [MetrizableCylinder.height_mkBase, Icc.coe_zero, max_eq_right (by linarith)]
private lemma proj_pushCylFun {H : C(N × unitInterval, N)}
    (hH0 : ∀ n, H (n, 0) = n) (x : MetrizableCylinder f) (t : unitInterval) :
    MetrizableCylinder.proj f (pushCylFun f H (x, t)) =
      H (MetrizableCylinder.proj f x, subClamp t x.height) := by
  induction x using MetrizableCylinder.ind with
  | base n =>
    simp only [pushCylFun_mkBase, MetrizableCylinder.proj_mkBase,
      MetrizableCylinder.height_mkBase]
    exact congrArg H (Prod.ext rfl
      (Subtype.ext (by dsimp [subClamp]; simp [max_eq_left t.property.1])))
  | cyl m s =>
    have hm_ht : (MetrizableCylinder.mkCyl (f := f) m s).height =
        ⟨s.val, Set.Ioc_subset_Icc_self s.property⟩ :=
      Subtype.ext (MetrizableCylinder.height_mkCyl _ _)
    rw [pushCylFun_mkCyl, MetrizableCylinder.proj_mkCyl, hm_ht]; split_ifs with ht
    · rw [MetrizableCylinder.proj_mkPair,
        show subClamp t ⟨s.val, Set.Ioc_subset_Icc_self s.property⟩ = 0 from
          Subtype.ext (max_eq_right (by linarith)), hH0]
    · rw [MetrizableCylinder.proj_mkBase]
private lemma continuous_pushCylFun {H : C(N × unitInterval, N)} (hH0 : ∀ n, H (n, 0) = n) :
    Continuous (pushCylFun f H) := SeqContinuous.continuous fun seq ⟨x, t⟩ hseq ↦ by
  have hx := continuous_fst.continuousAt.tendsto.comp hseq
  have ht := (continuous_subtypeVal.comp continuous_snd).continuousAt.tendsto.comp hseq
  have hx_ht := (continuous_subtypeVal.comp
    MetrizableCylinder.continuous_height).continuousAt.tendsto.comp hx
  have hht_lim : Tendsto (fun k ↦ ((pushCylFun f H (seq k)).height : ℝ)) atTop
      (𝓝 (max ((x.height : ℝ) - (t : ℝ)) 0)) :=
    ((hx_ht.sub ht).max tendsto_const_nhds).congr fun k ↦ (height_pushCylFun _ _).symm
  have hproj_lim : Tendsto (fun k ↦ MetrizableCylinder.proj f (pushCylFun f H (seq k))) atTop
      (𝓝 (MetrizableCylinder.proj f (pushCylFun f H (x, t)))) := by
    rw [proj_pushCylFun hH0 x t]
    exact (H.continuous.continuousAt.tendsto.comp
      (((MetrizableCylinder.proj f).continuous.continuousAt.tendsto.comp hx).prodMk_nhds
        (tendsto_subtype_rng.mpr ((ht.sub hx_ht).max tendsto_const_nhds)))).congr
      fun k ↦ (proj_pushCylFun hH0 (seq k).1 (seq k).2).symm
  by_cases hpos0 : max ((x.height : ℝ) - (t : ℝ)) 0 = 0
  · obtain ⟨n, hn⟩ := (MetrizableCylinder.height_eq_zero_iff _).mp
      (Subtype.ext ((height_pushCylFun x t).trans hpos0))
    rw [← hn] at hproj_lim ⊢
    rw [MetrizableCylinder.proj_mkBase] at hproj_lim; rw [hpos0] at hht_lim
    exact MetrizableCylinder.tendsto_mkBase_iff_seq.mpr ⟨hht_lim, hproj_lim⟩
  · have hts : (t : ℝ) < (x.height : ℝ) := by
      by_contra hle; exact hpos0 (max_eq_right (by linarith))
    induction x using MetrizableCylinder.ind with
    | base n =>
      rw [MetrizableCylinder.height_mkBase, Icc.coe_zero] at hts
      exact (not_lt_of_ge t.property.1 hts).elim
    | cyl m s =>
      rw [MetrizableCylinder.height_mkCyl] at hts hht_lim
      rw [pushCylFun_mkCyl, ite_eq_left_iff.mpr fun h ↦ (h hts).elim]
      have hsub_pos : 0 < (subClamp ⟨s.val, Set.Ioc_subset_Icc_self s.property⟩ t : ℝ) := by
        dsimp [subClamp]; rw [max_eq_left (by linarith)]; linarith
      rw [MetrizableCylinder.mkPair_of_pos m hsub_pos]
      obtain ⟨_, hleft_x⟩ := tendsto_mkCyl_iff_height_leftProj.mp hx
      refine tendsto_mkCyl_iff_height_leftProj.mpr ⟨hht_lim,
        hleft_x.congr' ((hht_lim.eventually (Ioi_mem_nhds hsub_pos)).mono fun k hk ↦ ?_)⟩
      dsimp only [Function.comp_apply] at hk ⊢; rcases hsk : seq k with ⟨xk, tk⟩
      rw [hsk] at hk; dsimp only at hk ⊢
      induction xk using MetrizableCylinder.ind with
      | base _ =>
        rw [pushCylFun_mkBase, MetrizableCylinder.height_mkBase, Icc.coe_zero] at hk; linarith
      | cyl mk sk =>
        rw [pushCylFun_mkCyl] at hk ⊢; split_ifs at hk ⊢ with htk
        · rw [MetrizableCylinder.mkPair_of_pos mk (by
              dsimp [subClamp]; rw [max_eq_left (by linarith)]; linarith),
            MetrizableCylinder.leftProj_mkCyl, MetrizableCylinder.leftProj_mkCyl]
        · rw [MetrizableCylinder.height_mkBase, Icc.coe_zero] at hk; linarith
theorem isDeformationNegligible_image_mkBase {Y : Set N} (hY : IsDeformationNegligible Y)
    (hpre : f ⁻¹' Y = X) {h : C(M, unitInterval)} (hh0 : ∀ m, h m = 0 ↔ m ∈ X) :
    IsDeformationNegligible (mkBase (f := f) (h := h) '' Y) := by
  obtain ⟨H, hH0, hHY⟩ := hY.exists_homotopy; rw [isDeformationNegligible_iff]
  refine ⟨isClosedEmbedding_mkBase.isClosedMap Y hY.isClosed, ?_⟩
  have hmem_push : ∀ (z : ScaledRelativeCylinder f h) (t : unitInterval),
      pushCylFun f H (z.toCylinder, t) ∈ relativeMetrizableCylinderSet f h := fun z t ↦ by
    induction z using ind with
    | base n =>
      rw [toCylinder_mkBase, pushCylFun_mkBase]
      exact mkBase_mem_relativeMetrizableCylinderSet f h _
    | cyl m s hs =>
      rw [toCylinder_mkCyl, pushCylFun_mkCyl]; split_ifs
      · rw [mkPair_mem_relativeMetrizableCylinderSet_iff, Subtype.mk_le_mk]
        exact max_le (le_trans (sub_le_self s.val t.property.1) hs) (h m).property.1
      · exact mkBase_mem_relativeMetrizableCylinderSet f h _
  refine ⟨{ toFun := fun p ↦ ⟨pushCylFun f H (p.1.toCylinder, p.2), hmem_push p.1 p.2⟩
            continuous_toFun := ((continuous_pushCylFun hH0).comp
              ((isEmbedding_toCylinder.continuous.comp continuous_fst).prodMk
                continuous_snd)).subtype_mk _ }, fun z ↦ ?_, fun z t ht ⟨y, hy, hGy⟩ ↦ ?_⟩
  · apply ext; change pushCylFun f H (z.toCylinder, 0) = z.toCylinder
    induction z using ind with
    | base n => rw [toCylinder_mkBase, pushCylFun_mkBase, hH0]
    | cyl m s _ =>
      rw [toCylinder_mkCyl, pushCylFun_mkCyl]; split_ifs with hs0
      · rw [MetrizableCylinder.mkPair_of_pos m (by
          dsimp [subClamp]; rw [sub_zero, max_eq_left (mem_Ioc.mp s.property).1.le]
          exact (mem_Ioc.mp s.property).1)]
        congr 1; ext; dsimp [subClamp]; rw [sub_zero, max_eq_left (mem_Ioc.mp s.property).1.le]
      · exact (hs0 (by rw [Icc.coe_zero]; exact (mem_Ioc.mp s.property).1)).elim
  · have hGy_cyl : pushCylFun f H (z.toCylinder, t) = MetrizableCylinder.mkBase y :=
      congrArg toCylinder hGy.symm
    induction z using ind with
    | base n =>
      rw [toCylinder_mkBase, pushCylFun_mkBase, MetrizableCylinder.mkBase_inj] at hGy_cyl
      exact hHY n t ht (hGy_cyl ▸ hy)
    | cyl m s hs =>
      rw [toCylinder_mkCyl, pushCylFun_mkCyl] at hGy_cyl; split_ifs at hGy_cyl with hts
      · rw [MetrizableCylinder.mkPair_of_pos m (by
          dsimp [subClamp]; rw [max_eq_left (by linarith)]; linarith)] at hGy_cyl
        exact MetrizableCylinder.mkCyl_ne_mkBase _ _ y hGy_cyl
      · rw [MetrizableCylinder.mkBase_inj] at hGy_cyl; by_cases hteq : (t : ℝ) = s.val
        · rw [show subClamp t ⟨s.val, Set.Ioc_subset_Icc_self s.property⟩ = 0 from
            Subtype.ext (by dsimp [subClamp]; rw [hteq, sub_self, max_self]), hH0] at hGy_cyl
          exact (lt_of_lt_of_le (mem_Ioc.mp s.property).1 hs).ne'
            (congrArg Subtype.val ((hh0 m).mpr (hpre ▸ (show f m ∈ Y from hGy_cyl ▸ hy))))
        · exact hHY (f m) _ (by
            dsimp [subClamp]; rw [max_eq_left (by linarith [not_lt.mp hts])]
            linarith [lt_of_le_of_ne (not_lt.mp hts) (Ne.symm hteq)]) (hGy_cyl ▸ hy)
end CoerciveProperties
end ScaledRelativeCylinder

/-- The canonical **relative metrizable mapping cylinder** of `f : C(M, N)` relative to a closed
subset `X : Set M` on which `X.domRestrict f` is proper. -/
def RelativeMetrizableCylinder {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] [MetrizableSpace M] [MetrizableSpace N]
    (f : C(M, N)) {X : Set M} (hX : IsClosed X) (hfX : IsProperMap (X.domRestrict f)) :
    Type max u v :=
  ScaledRelativeCylinder f (canonicalScale f hX hfX)

namespace RelativeMetrizableCylinder
section CanonicalAPI
variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  [MetrizableSpace M] [MetrizableSpace N]
  {f : C(M, N)} {X : Set M} {hX : IsClosed X} {hfX : IsProperMap (X.domRestrict f)}
@[no_expose] instance instTopologicalSpace :
    TopologicalSpace (RelativeMetrizableCylinder f hX hfX) :=
  inferInstanceAs (TopologicalSpace (ScaledRelativeCylinder f (canonicalScale f hX hfX)))
instance instMetrizableSpace : MetrizableSpace (RelativeMetrizableCylinder f hX hfX) :=
  inferInstanceAs (MetrizableSpace (ScaledRelativeCylinder f (canonicalScale f hX hfX)))
/-- Canonical closed embedding into `MetrizableCylinder f`. -/
def toCylinder (z : RelativeMetrizableCylinder f hX hfX) : MetrizableCylinder f :=
  ScaledRelativeCylinder.toCylinder z
theorem isClosedEmbedding_toCylinder :
    IsClosedEmbedding (toCylinder (f := f) (hX := hX) (hfX := hfX)) :=
  ScaledRelativeCylinder.isClosedEmbedding_toCylinder
/-- Base inclusion `N → RelativeMetrizableCylinder f hX hfX`. -/
def mkBase (n : N) : RelativeMetrizableCylinder f hX hfX := ScaledRelativeCylinder.mkBase n
theorem isClosedEmbedding_mkBase :
    IsClosedEmbedding (mkBase (f := f) (hX := hX) (hfX := hfX)) :=
  ScaledRelativeCylinder.isClosedEmbedding_mkBase
theorem continuous_mkBase : Continuous (mkBase (f := f) (hX := hX) (hfX := hfX)) :=
  isClosedEmbedding_mkBase.continuous
@[simp] theorem mkBase_inj {n₁ n₂ : N} :
    mkBase (f := f) (hX := hX) (hfX := hfX) n₁ = mkBase n₂ ↔ n₁ = n₂ :=
  ScaledRelativeCylinder.mkBase_inj
section Maps
variable (f) (hX) (hfX)
/-- Domain inclusion `C(M, RelativeMetrizableCylinder f hX hfX)`. -/
def inclDom : C(M, RelativeMetrizableCylinder f hX hfX) :=
  ScaledRelativeCylinder.inclDom f (canonicalScale f hX hfX)
/-- Continuous base projection `C(RelativeMetrizableCylinder f hX hfX, N)`. -/
def proj : C(RelativeMetrizableCylinder f hX hfX, N) :=
  ScaledRelativeCylinder.proj f (canonicalScale f hX hfX)
/-- Continuous height coordinate `C(RelativeMetrizableCylinder f hX hfX, unitInterval)`. -/
def height : C(RelativeMetrizableCylinder f hX hfX, unitInterval) :=
  ScaledRelativeCylinder.height f (canonicalScale f hX hfX)
/-- Clamping retraction from `MetrizableCylinder f` onto `RelativeMetrizableCylinder f hX hfX`. -/
def retractFromCylinder : C(MetrizableCylinder f, RelativeMetrizableCylinder f hX hfX) :=
  ScaledRelativeCylinder.retractFromCylinder f (canonicalScale f hX hfX)
end Maps
@[simp] theorem proj_mkBase (n : N) : proj f hX hfX (mkBase n) = n :=
  ScaledRelativeCylinder.proj_mkBase f (canonicalScale f hX hfX) n
@[simp] theorem proj_inclDom (m : M) : proj f hX hfX (inclDom f hX hfX m) = f m :=
  ScaledRelativeCylinder.proj_inclDom f (canonicalScale f hX hfX) m
@[simp] theorem height_mkBase (n : N) : height f hX hfX (mkBase n) = 0 :=
  ScaledRelativeCylinder.height_mkBase f (canonicalScale f hX hfX) n
@[simp] theorem retractFromCylinder_toCylinder (z : RelativeMetrizableCylinder f hX hfX) :
    retractFromCylinder f hX hfX z.toCylinder = z :=
  ScaledRelativeCylinder.retractFromCylinder_toCylinder f (canonicalScale f hX hfX) z
theorem isRetract_cylinder (f : C(M, N)) {X : Set M} (hX : IsClosed X)
    (hfX : IsProperMap (X.domRestrict f)) :
    IsRetract (RelativeMetrizableCylinder f hX hfX) (MetrizableCylinder f) :=
  ScaledRelativeCylinder.isRetract_scaledRelativeCylinder f (canonicalScale f hX hfX)
/-- Canonical homotopy equivalence between `RelativeMetrizableCylinder f hX hfX` and `N`. -/
def homotopyEquivBase (f : C(M, N)) {X : Set M} (hX : IsClosed X)
    (hfX : IsProperMap (X.domRestrict f)) :
    ContinuousMap.HomotopyEquiv (RelativeMetrizableCylinder f hX hfX) N :=
  ScaledRelativeCylinder.homotopyEquivBase f (canonicalScale f hX hfX)
/-- Canonical homeomorphism to `ScaledRelativeCylinder f h` for any coercive scale `h`. -/
def homeomorphScaled {h : C(M, unitInterval)} (hh : IsCoerciveScale f X h) :
    RelativeMetrizableCylinder f hX hfX ≃ₜ ScaledRelativeCylinder f h :=
  ScaledRelativeCylinder.scaleHomeomorph (isCoerciveScale_canonicalScale f hX hfX) hh
theorem inclDom_of_mem {m : M} (hm : m ∈ X) : inclDom f hX hfX m = mkBase (f m) :=
  ScaledRelativeCylinder.inclDom_of_mem (isCoerciveScale_canonicalScale f hX hfX) hm
theorem inclDom_preimage_image_mkBase {Y : Set N} (hpre : f ⁻¹' Y = X) :
    inclDom f hX hfX ⁻¹' (mkBase (f := f) (hX := hX) (hfX := hfX) '' Y) = X :=
  ScaledRelativeCylinder.inclDom_preimage_image_mkBase
    (isCoerciveScale_canonicalScale f hX hfX) hpre
theorem isEmbedding_inclDomCompl : IsEmbedding (fun m : ↥(Xᶜ) ↦ inclDom f hX hfX m.val) :=
  ScaledRelativeCylinder.isEmbedding_inclDomCompl (isCoerciveScale_canonicalScale f hX hfX)
theorem isClosedEmbedding_inclDom (hinj : Set.InjOn f X) : IsClosedEmbedding (inclDom f hX hfX) :=
  ScaledRelativeCylinder.isClosedEmbedding_inclDom (isCoerciveScale_canonicalScale f hX hfX) hinj
/-- Complement homeomorphism `(mkBase '' Y)ᶜ ≃ₜ MetrizableCylinder (complRestrict f hpre)`. -/
def complHomeomorphCylinder {Y : Set N} (hpre : f ⁻¹' Y = X) :
    ↥((mkBase (f := f) (hX := hX) (hfX := hfX) '' Y)ᶜ) ≃ₜ
      MetrizableCylinder (complRestrict f hpre) :=
  ScaledRelativeCylinder.complHomeomorphCylinder (isCoerciveScale_canonicalScale f hX hfX) hpre
theorem isDeformationNegligible_image_mkBase {Y : Set N} (hY : IsDeformationNegligible Y)
    (hpre : f ⁻¹' Y = X) :
    IsDeformationNegligible (mkBase (f := f) (hX := hX) (hfX := hfX) '' Y) :=
  ScaledRelativeCylinder.isDeformationNegligible_image_mkBase hY hpre
    (isCoerciveScale_canonicalScale f hX hfX).1
end CanonicalAPI
end RelativeMetrizableCylinder

/-! ### 5. Non-Coercive Scale Sharpness Counterexample -/

/-- Domain subset `{0} ∪ [1, ∞) ⊆ ℝ` for the non-coercive scale counterexample. -/
def nonCoerciveDomainSet : Set ℝ := {0} ∪ Set.Ici 1
/-- Subspace `↥({0} ∪ [1, ∞))` of `ℝ`. -/
abbrev NonCoerciveDomain : Type := ↥nonCoerciveDomainSet
/-- Isolated basepoint `0` in `NonCoerciveDomain`. -/
def nonCoerciveZero : NonCoerciveDomain := ⟨0, Or.inl rfl⟩
/-- Continuous map `f : C(NonCoerciveDomain, unitInterval)` sending `0 ↦ 0` and `m ↦ 1 / m`. -/
def nonCoerciveBaseMap : C(NonCoerciveDomain, unitInterval) where
  toFun x := ⟨min (max x.val 0) (1 / max x.val 1),
    ⟨le_min (le_max_right _ _) (by positivity),
     le_trans (min_le_right _ _) (div_le_one_of_le₀ (le_max_right _ _) (by positivity))⟩⟩
  continuous_toFun := (((continuous_subtypeVal.max continuous_const).min
    (continuous_const.div (continuous_subtypeVal.max continuous_const)
      fun _ ↦ by positivity))).subtype_mk _
private lemma nonCoercive_cases (x : NonCoerciveDomain) : x.val = 0 ∨ 1 ≤ x.val := x.property
private lemma nonCoerciveBaseMap_zero : nonCoerciveBaseMap nonCoerciveZero = 0 :=
  Subtype.ext (by dsimp [nonCoerciveBaseMap, nonCoerciveZero]; norm_num)
private lemma coe_nonCoerciveBaseMap_of_ge_one {x : NonCoerciveDomain} (hx : 1 ≤ x.val) :
    (nonCoerciveBaseMap x : ℝ) = 1 / x.val := by
  change min (max x.val 0) (1 / max x.val 1) = 1 / x.val
  rw [max_eq_left (by linarith), max_eq_left hx,
    min_eq_right (le_trans (div_le_one_of_le₀ hx (by linarith)) hx)]
/-- Decaying non-coercive scale `h₁(0) = 0`, `h₁(m) = 1 / m` ($m \ge 1$). -/
def nonCoerciveDecayingScale : C(NonCoerciveDomain, unitInterval) := nonCoerciveBaseMap
/-- Coercive unit scale `h₂(0) = 0`, `h₂(m) = 1` ($m \ge 1$). -/
def nonCoerciveUnitScale : C(NonCoerciveDomain, unitInterval) where
  toFun x := ⟨min (max x.val 0) 1, ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩
  continuous_toFun :=
    ((continuous_subtypeVal.max continuous_const).min continuous_const).subtype_mk _
private lemma nonCoerciveUnitScale_of_ge_one {x : NonCoerciveDomain} (hx : 1 ≤ x.val) :
    nonCoerciveUnitScale x = 1 :=
  Subtype.ext (by change min (max x.val 0) 1 = 1; rw [max_eq_left (by linarith), min_eq_right hx])
theorem isProperMap_nonCoerciveBaseMap_domRestrict :
    IsProperMap (({nonCoerciveZero} : Set NonCoerciveDomain).domRestrict nonCoerciveBaseMap) :=
  (nonCoerciveBaseMap.continuous.comp continuous_subtypeVal).isProperMap
theorem injOn_nonCoerciveBaseMap_singleton :
    Set.InjOn nonCoerciveBaseMap ({nonCoerciveZero} : Set NonCoerciveDomain) :=
  Set.injOn_singleton _ _
theorem nonCoerciveDecayingScale_eq_zero_iff (x : NonCoerciveDomain) :
    nonCoerciveDecayingScale x = 0 ↔ x ∈ ({nonCoerciveZero} : Set NonCoerciveDomain) := by
  rw [mem_singleton_iff]; rcases nonCoercive_cases x with hx0 | hx1
  · rw [show x = nonCoerciveZero from Subtype.ext hx0]
    exact ⟨fun _ ↦ rfl, fun _ ↦ nonCoerciveBaseMap_zero⟩
  · have hpos : 0 < (nonCoerciveDecayingScale x : ℝ) := by
      change 0 < (nonCoerciveBaseMap x : ℝ)
      rw [coe_nonCoerciveBaseMap_of_ge_one hx1]; exact div_pos zero_lt_one (by linarith)
    exact ⟨fun h0 ↦ (hpos.ne' (congrArg Subtype.val h0)).elim,
      fun heq ↦ by have h0 : x.val = 0 := congrArg Subtype.val heq; linarith⟩
theorem nonCoerciveUnitScale_eq_zero_iff (x : NonCoerciveDomain) :
    nonCoerciveUnitScale x = 0 ↔ x ∈ ({nonCoerciveZero} : Set NonCoerciveDomain) := by
  rw [mem_singleton_iff]; rcases nonCoercive_cases x with hx0 | hx1
  · rw [show x = nonCoerciveZero from Subtype.ext hx0]
    exact ⟨fun _ ↦ rfl, fun _ ↦ Subtype.ext (by change min (max (0 : ℝ) 0) 1 = 0; norm_num)⟩
  · exact ⟨fun h0 ↦ (one_ne_zero ((nonCoerciveUnitScale_of_ge_one hx1).symm.trans h0)).elim,
      fun heq ↦ by have h0 : x.val = 0 := congrArg Subtype.val heq; linarith⟩
theorem isCoerciveScale_nonCoerciveUnitScale :
    IsCoerciveScale nonCoerciveBaseMap ({nonCoerciveZero} : Set NonCoerciveDomain)
      nonCoerciveUnitScale := by
  refine ⟨nonCoerciveUnitScale_eq_zero_iff, fun u _ huh _ ↦ ⟨nonCoerciveZero, rfl, id,
    strictMono_id, tendsto_const_nhds.congr' ?_⟩⟩
  filter_upwards [(continuous_subtypeVal.continuousAt.tendsto.comp huh).eventually
    (Iio_mem_nhds zero_lt_one)] with k hk
  dsimp only [Function.comp_apply, Icc.coe_zero] at hk ⊢
  rcases nonCoercive_cases (u k) with hx0 | hx1
  · exact (Subtype.ext hx0).symm
  · rw [nonCoerciveUnitScale_of_ge_one hx1, Icc.coe_one] at hk; exact (lt_irrefl 1 hk).elim
theorem compactSpace_scaledRelativeCylinder_decaying :
    CompactSpace (ScaledRelativeCylinder nonCoerciveBaseMap nonCoerciveDecayingScale) := by
  rw [← isCompact_univ_iff]; refine IsSeqCompact.isCompact fun z _ ↦ ?_
  obtain ⟨⟨s₀, n₀⟩, -, ns, hns, hpair⟩ := isCompact_univ.tendsto_subseq fun k ↦
    mem_univ (ScaledRelativeCylinder.height nonCoerciveBaseMap nonCoerciveDecayingScale (z k),
      ScaledRelativeCylinder.proj nonCoerciveBaseMap nonCoerciveDecayingScale (z k))
  have hs_lim : Tendsto (fun j ↦ ((z (ns j)).toCylinder.height : ℝ)) atTop (𝓝 (s₀ : ℝ)) :=
    (continuous_subtypeVal.comp continuous_fst).continuousAt.tendsto.comp hpair
  have hp_lim : Tendsto (fun j ↦ MetrizableCylinder.proj nonCoerciveBaseMap (z (ns j)).toCylinder)
      atTop (𝓝 n₀) := continuous_snd.continuousAt.tendsto.comp hpair
  by_cases hs0 : (s₀ : ℝ) = 0
  · refine ⟨ScaledRelativeCylinder.mkBase n₀, mem_univ _, ns, hns, ?_⟩
    rw [ScaledRelativeCylinder.isEmbedding_toCylinder.tendsto_nhds_iff,
      ScaledRelativeCylinder.toCylinder_mkBase]; rw [hs0] at hs_lim
    exact MetrizableCylinder.tendsto_mkBase_iff_seq.mpr ⟨hs_lim, hp_lim⟩
  · have hs_pos : 0 < (s₀ : ℝ) := lt_of_le_of_ne s₀.property.1 (Ne.symm hs0)
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
      (hs_lim.eventually (Ioi_mem_nhds (half_lt_self hs_pos)))
    have hcyl : ∀ i : ℕ, ∃ (m : NonCoerciveDomain) (s : Set.Ioc (0 : ℝ) 1)
        (hs : s.val ≤ (nonCoerciveDecayingScale m : ℝ)),
        z (ns (i + J)) = ScaledRelativeCylinder.mkCyl s hs ∧ 1 ≤ m.val ∧ m.val ≤ 2 / (s₀ : ℝ) :=
      fun i ↦ by
      have hi : (s₀ : ℝ) / 2 < ((z (ns (i + J))).toCylinder.height : ℝ) := hJ (i + J) (by omega)
      induction zi : z (ns (i + J)) using ScaledRelativeCylinder.ind with
      | base nk =>
        rw [zi, ScaledRelativeCylinder.toCylinder_mkBase, MetrizableCylinder.height_mkBase,
          Icc.coe_zero] at hi; linarith
      | cyl mk sk hsk =>
        rw [zi, ScaledRelativeCylinder.toCylinder_mkCyl, MetrizableCylinder.height_mkCyl] at hi
        have hmk1 : 1 ≤ mk.val := (nonCoercive_cases mk).resolve_left fun h0 ↦
          (lt_of_lt_of_le (mem_Ioc.mp sk.property).1 hsk).ne' (congrArg Subtype.val
            ((nonCoerciveDecayingScale_eq_zero_iff mk).mpr (Subtype.ext h0)))
        have h1 : (s₀ : ℝ) / 2 < 1 / mk.val :=
          lt_of_lt_of_le hi ((coe_nonCoerciveBaseMap_of_ge_one hmk1) ▸ hsk)
        rw [div_lt_div_iff₀ zero_lt_two (by linarith)] at h1
        exact ⟨mk, sk, hsk, rfl, hmk1, (le_div_iff₀ hs_pos).mpr (by linarith)⟩
    choose mSeq sSeq hsSeq hz_eq hm1 hm_le using hcyl
    have hK_dom : IsCompact { x : NonCoerciveDomain | 1 ≤ x.val ∧ x.val ≤ 2 / (s₀ : ℝ) } :=
      (isClosed_singleton.union isClosed_Ici).isClosedEmbedding_subtypeVal.isCompact_preimage
        isCompact_Icc
    obtain ⟨m₀, -, ms, hms, hm_sub⟩ := hK_dom.tendsto_subseq fun i ↦ ⟨hm1 i, hm_le i⟩
    have hs_sub : Tendsto (fun k ↦ (sSeq (ms k)).val) atTop (𝓝 (s₀ : ℝ)) :=
      (hs_lim.comp (hms.add_const J).tendsto_atTop).congr fun k ↦ by
        simp [Function.comp_apply, hz_eq (ms k), MetrizableCylinder.height_mkCyl]
    have hs₀_le : (s₀ : ℝ) ≤ (nonCoerciveDecayingScale m₀ : ℝ) := le_of_tendsto_of_tendsto hs_sub
      ((continuous_subtypeVal.comp nonCoerciveDecayingScale.continuous).continuousAt.tendsto.comp
        hm_sub) (Filter.Eventually.of_forall fun k ↦ hsSeq (ms k))
    refine ⟨ScaledRelativeCylinder.mkCyl ⟨(s₀ : ℝ), mem_Ioc.mpr ⟨hs_pos, s₀.property.2⟩⟩ hs₀_le,
      mem_univ _, fun k ↦ ns (ms k + J), hns.comp (hms.add_const J), ?_⟩
    rw [ScaledRelativeCylinder.isEmbedding_toCylinder.tendsto_nhds_iff,
      ScaledRelativeCylinder.toCylinder_mkCyl]
    refine tendsto_mkCyl_iff_height_leftProj.mpr
      ⟨hs_sub.congr fun k ↦ ?_, hm_sub.congr fun k ↦ ?_⟩
    · simp [Function.comp_apply, hz_eq (ms k), MetrizableCylinder.height_mkCyl]
    · simp [Function.comp_apply, hz_eq (ms k), MetrizableCylinder.leftProj_mkCyl]
theorem not_compactSpace_scaledRelativeCylinder_unit :
    ¬ CompactSpace (ScaledRelativeCylinder nonCoerciveBaseMap nonCoerciveUnitScale) := by
  intro _
  have _ : CompactSpace NonCoerciveDomain := (ScaledRelativeCylinder.isClosedEmbedding_inclDom
    isCoerciveScale_nonCoerciveUnitScale injOn_nonCoerciveBaseMap_singleton).compactSpace
  obtain ⟨B, hB⟩ := ((isClosed_le continuous_const
    (continuous_subtypeVal (p := fun x : ℝ ↦ x ∈ nonCoerciveDomainSet))).isCompact.image
    continuous_subtypeVal).bddAbove
  have hle : max B 1 + 1 ≤ B := hB
    ⟨⟨max B 1 + 1, Or.inr (Set.mem_Ici.mpr (by linarith [le_max_right B 1]))⟩,
     by change (1 : ℝ) ≤ max B 1 + 1; linarith [le_max_right B 1], rfl⟩
  linarith [le_max_left B 1]
theorem isEmpty_homeomorph_scaledRelativeCylinder_nonCoercive :
    IsEmpty (ScaledRelativeCylinder nonCoerciveBaseMap nonCoerciveDecayingScale ≃ₜ
      ScaledRelativeCylinder nonCoerciveBaseMap nonCoerciveUnitScale) :=
  ⟨fun e ↦ not_compactSpace_scaledRelativeCylinder_unit
    (@Homeomorph.compactSpace _ _ _ _ compactSpace_scaledRelativeCylinder_decaying e)⟩
theorem not_isCoerciveScale_nonCoerciveDecayingScale :
    ¬ IsCoerciveScale nonCoerciveBaseMap ({nonCoerciveZero} : Set NonCoerciveDomain)
      nonCoerciveDecayingScale := fun hh₁ ↦
  isEmpty_homeomorph_scaledRelativeCylinder_nonCoercive.false
    (ScaledRelativeCylinder.scaleHomeomorph hh₁ isCoerciveScale_nonCoerciveUnitScale)
theorem not_isEmbedding_inclDom_nonCoerciveDecayingScale :
    ¬ IsEmbedding
      (ScaledRelativeCylinder.inclDom nonCoerciveBaseMap nonCoerciveDecayingScale) := by
  intro hemb
  let u : ℕ → NonCoerciveDomain :=
    fun k ↦ ⟨(k : ℝ) + 1, Or.inr (le_add_of_nonneg_left (Nat.cast_nonneg k))⟩
  have h1k : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hval : ∀ k, (nonCoerciveDecayingScale (u k) : ℝ) = 1 / ((k : ℝ) + 1) :=
    fun k ↦ coe_nonCoerciveBaseMap_of_ge_one (le_add_of_nonneg_left (Nat.cast_nonneg k))
  have hlim : Tendsto (ScaledRelativeCylinder.inclDom nonCoerciveBaseMap
      nonCoerciveDecayingScale ∘ u) atTop (𝓝 (ScaledRelativeCylinder.mkBase 0)) := by
    rw [ScaledRelativeCylinder.isEmbedding_toCylinder.tendsto_nhds_iff,
      ScaledRelativeCylinder.toCylinder_mkBase]
    refine MetrizableCylinder.tendsto_mkBase_iff_seq.mpr
      ⟨h1k.congr fun k ↦ by simp [Function.comp_apply, (hval k).symm],
       tendsto_subtype_rng.mpr (h1k.congr fun k ↦ by
         simp [Function.comp_apply, (hval k).symm]; rfl)⟩
  have hlim' : Tendsto (ScaledRelativeCylinder.inclDom nonCoerciveBaseMap
      nonCoerciveDecayingScale ∘ u) atTop (𝓝 (ScaledRelativeCylinder.inclDom nonCoerciveBaseMap
        nonCoerciveDecayingScale nonCoerciveZero)) := by
    rwa [ScaledRelativeCylinder.inclDom_of_eq_zero (f := nonCoerciveBaseMap)
      (h := nonCoerciveDecayingScale) nonCoerciveBaseMap_zero, nonCoerciveBaseMap_zero]
  have hu0 : Tendsto (fun k ↦ (u k : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    continuous_subtypeVal.continuousAt.tendsto.comp (hemb.tendsto_nhds_iff.mpr hlim')
  linarith [ge_of_tendsto hu0 (Filter.Eventually.of_forall fun k ↦
    le_add_of_nonneg_left (Nat.cast_nonneg k))]
end TopologicalSpace
