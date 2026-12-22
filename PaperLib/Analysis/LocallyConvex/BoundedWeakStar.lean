/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Data.List.TFAE
public import TauCeti.Analysis.Normed.Operator.MetricMaps
public import TauCeti.Analysis.Normed.Operator.WeaklyCompact.Basic

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Dual.KreinSmulian
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Operator.Compact.Adjoint

/-!
# Bounded Weak* Topology and Adjoint Continuity Criteria

Develops `NormedSpace.BoundedWeakStar` (`bw*`) on `StrongDual 𝕜 E` and proves Banach–Dieudonné,
`w*`-to-`w*` adjoint representation, Schauder's `bw*`-to-norm criterion, Gantmacher–Nakamura
weak compactness, Kim's dual-Banach compactness equivalence, and metric injection/surjection
duality with Banach–Schauder lifting.

## References
* R. E. Megginson, *An Introduction to Banach Space Theory*, Springer, 1998, §§2.7, 3.1, 3.4, 3.5.
* J. M. Kim, *On compact operators from dual Banach spaces*, 2013, Prop. 3.1.
* A. Pietsch, *Operator Ideals*, North-Holland, 1980, §B.3.9.
* A. Jiménez-Vargas, D. Ruiz-Casternado, *Compact Bloch mappings on the complex unit disc*,
  arXiv:2308.02461 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Bornology Filter Metric Set Topology

private lemma isCompact_image_closedBall_of_continuous {𝕜 E Z : Type*} [NontriviallyNormedField 𝕜]
    [ProperSpace 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace Z]
    {φ : StrongDual 𝕜 E → Z} {r : ℝ}
    (hφ : Continuous (fun x : {f : WeakDual 𝕜 E // ‖WeakDual.toStrongDual f‖ ≤ r} ↦
      φ (WeakDual.toStrongDual x.val))) : IsCompact (φ '' closedBall 0 r) := by
  have hCpt := WeakDual.isCompact_closedBall (𝕜 := 𝕜) (E := E) 0 r
  rw [show WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual 𝕜 E) r =
      {f : WeakDual 𝕜 E | ‖WeakDual.toStrongDual f‖ ≤ r} from by ext f; simp] at hCpt
  rw [show φ '' closedBall 0 r = (fun f : WeakDual 𝕜 E ↦ φ (WeakDual.toStrongDual f)) ''
      {f : WeakDual 𝕜 E | ‖WeakDual.toStrongDual f‖ ≤ r} from by
    ext z; simp only [mem_image, mem_ofPred_eq, mem_closedBall_zero_iff]
    exact ⟨fun ⟨f, hf, hz⟩ ↦ ⟨StrongDual.toWeakDual f, by simpa using hf, by simpa using hz⟩,
      fun ⟨f, hf, hz⟩ ↦ ⟨WeakDual.toStrongDual f, hf, hz⟩⟩]
  exact hCpt.image_of_continuousOn (continuousOn_iff_continuous_domRestrict.mpr hφ)

private lemma exists_bound_of_closedBall_one_bound {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →ₗ[𝕜] F) {C : ℝ} (hC : ∀ x : E, ‖x‖ ≤ 1 → ‖T x‖ ≤ C) :
    ∃ C' : ℝ, ∀ x : E, ‖T x‖ ≤ C' * ‖x‖ := by
  obtain ⟨k, hk⟩ := @NontriviallyNormedField.non_trivial 𝕜 _
  have hC0 : 0 ≤ C := (norm_nonneg (T 0)).trans (hC 0 (by simp))
  refine ⟨C * ‖k‖, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ = 0
  · rw [hx, mul_zero]
    have hlim : Filter.Tendsto (fun n : ℕ ↦ C * (‖k‖⁻¹) ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (zero_le_one.trans hk.le))
          (inv_lt_one_of_one_lt₀ hk))
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n ↦ ?_
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (zero_lt_one.trans hk) n), mul_comm]
    simpa [norm_smul, norm_pow] using hC (k ^ n • x) (by simp [norm_smul, hx])
  · refine SemilinearMapClass.bound_of_shell_semi_normed T one_pos hk (fun y hlo hhi ↦ ?_) hx
    have hk1 : 1 ≤ ‖y‖ * ‖k‖ := by rwa [div_le_iff₀ (zero_lt_one.trans hk)] at hlo
    exact (hC y hhi.le).trans <| (le_mul_of_one_le_right hC0 hk1).trans_eq (by ring)

namespace NormedSpace

/-! ### 1. The bounded weak-star topology -/

variable (𝕜 E : Type*) [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Type synonym for `StrongDual 𝕜 E` with the **bounded weak-star topology** (`bw*`),
the finest topology agreeing with `w*` on closed balls centered at `0` of positive radius. -/
@[ext] structure BoundedWeakStar where
  /-- The underlying continuous linear functional in `StrongDual 𝕜 E`. -/
  toStrongDual : StrongDual 𝕜 E

variable {𝕜 E}
namespace BoundedWeakStar

/-- Injectivity of `BoundedWeakStar.toStrongDual`. -/
theorem toStrongDual_injective : Function.Injective
    (BoundedWeakStar.toStrongDual : BoundedWeakStar 𝕜 E → StrongDual 𝕜 E) :=
  fun _ _ ↦ BoundedWeakStar.ext

@[simp, grind =] theorem toStrongDual_inj {x y : BoundedWeakStar 𝕜 E} :
    x.toStrongDual = y.toStrongDual ↔ x = y := toStrongDual_injective.eq_iff

/-- Equivalence between `StrongDual 𝕜 E` and `BoundedWeakStar 𝕜 E`. -/
def ofStrongDual : StrongDual 𝕜 E ≃ BoundedWeakStar 𝕜 E :=
  ⟨BoundedWeakStar.mk, BoundedWeakStar.toStrongDual, fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem ofStrongDual_def : (ofStrongDual : StrongDual 𝕜 E ≃ BoundedWeakStar 𝕜 E) =
    ⟨BoundedWeakStar.mk, BoundedWeakStar.toStrongDual, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

@[simp, grind =] theorem toStrongDual_ofStrongDual (f : StrongDual 𝕜 E) :
    (ofStrongDual f).toStrongDual = f := by rfl

@[simp, grind =] theorem ofStrongDual_toStrongDual (x : BoundedWeakStar 𝕜 E) :
    ofStrongDual x.toStrongDual = x := by rfl

@[simp, grind =] theorem ofStrongDual_symm_apply (x : BoundedWeakStar 𝕜 E) :
    ofStrongDual.symm x = x.toStrongDual := by rfl

/-- View an element of `BoundedWeakStar 𝕜 E` in `WeakDual 𝕜 E`. -/
def toWeakDual (x : BoundedWeakStar 𝕜 E) : WeakDual 𝕜 E := StrongDual.toWeakDual x.toStrongDual

theorem toWeakDual_def : (toWeakDual : BoundedWeakStar 𝕜 E → WeakDual 𝕜 E) =
    fun x ↦ StrongDual.toWeakDual x.toStrongDual := by rfl

@[simp, grind =] theorem toWeakDual_ofStrongDual (f : StrongDual 𝕜 E) :
    (ofStrongDual f).toWeakDual = StrongDual.toWeakDual f := by rfl

@[simp, grind =] theorem toStrongDual_toWeakDual (x : BoundedWeakStar 𝕜 E) :
    WeakDual.toStrongDual x.toWeakDual = x.toStrongDual := by rfl

/-- Injectivity of `toWeakDual`. -/
theorem toWeakDual_injective : Function.Injective
    (toWeakDual : BoundedWeakStar 𝕜 E → WeakDual 𝕜 E) :=
  fun _ _ h ↦ toStrongDual_injective (congrArg WeakDual.toStrongDual h)

@[simp, grind =] theorem toWeakDual_inj {x y : BoundedWeakStar 𝕜 E} :
    x.toWeakDual = y.toWeakDual ↔ x = y := toWeakDual_injective.eq_iff

instance instInhabited : Inhabited (BoundedWeakStar 𝕜 E) := ⟨ofStrongDual 0⟩

instance instZero : Zero (BoundedWeakStar 𝕜 E) := ⟨ofStrongDual 0⟩

instance instAdd : Add (BoundedWeakStar 𝕜 E) :=
    ⟨fun x y ↦ ofStrongDual (x.toStrongDual + y.toStrongDual)⟩

instance instNeg : Neg (BoundedWeakStar 𝕜 E) := ⟨fun x ↦ ofStrongDual (-x.toStrongDual)⟩

instance instSub : Sub (BoundedWeakStar 𝕜 E) :=
    ⟨fun x y ↦ ofStrongDual (x.toStrongDual - y.toStrongDual)⟩

instance instSMul {R : Type*} [SMul R (StrongDual 𝕜 E)] : SMul R (BoundedWeakStar 𝕜 E) :=
  ⟨fun c x ↦ ofStrongDual (c • x.toStrongDual)⟩

@[simp, grind =] theorem toStrongDual_zero : (0 : BoundedWeakStar 𝕜 E).toStrongDual = 0 := by rfl

@[simp, grind =] theorem toStrongDual_add (x y : BoundedWeakStar 𝕜 E) :
    (x + y).toStrongDual = x.toStrongDual + y.toStrongDual := by rfl

@[simp, grind =] theorem toStrongDual_neg (x : BoundedWeakStar 𝕜 E) :
    (-x).toStrongDual = -x.toStrongDual := by rfl

@[simp, grind =] theorem toStrongDual_sub (x y : BoundedWeakStar 𝕜 E) :
    (x - y).toStrongDual = x.toStrongDual - y.toStrongDual := by rfl

@[simp, grind =] theorem toStrongDual_smul {R : Type*} [SMul R (StrongDual 𝕜 E)] (c : R)
    (x : BoundedWeakStar 𝕜 E) : (c • x).toStrongDual = c • x.toStrongDual := by rfl

@[simp, grind =] theorem toWeakDual_zero : (0 : BoundedWeakStar 𝕜 E).toWeakDual = 0 := by rfl

@[simp, grind =] theorem toWeakDual_add (x y : BoundedWeakStar 𝕜 E) :
    (x + y).toWeakDual = x.toWeakDual + y.toWeakDual := by rfl

@[simp, grind =] theorem toWeakDual_neg (x : BoundedWeakStar 𝕜 E) :
    (-x).toWeakDual = -x.toWeakDual := by rfl

@[simp, grind =] theorem toWeakDual_sub (x y : BoundedWeakStar 𝕜 E) :
    (x - y).toWeakDual = x.toWeakDual - y.toWeakDual := by rfl

@[simp, grind =] theorem toWeakDual_smul (c : 𝕜) (x : BoundedWeakStar 𝕜 E) :
    (c • x).toWeakDual = c • x.toWeakDual := by rfl

instance instAddCommGroup : AddCommGroup (BoundedWeakStar 𝕜 E) :=
  toStrongDual_injective.addCommGroup _ toStrongDual_zero toStrongDual_add toStrongDual_neg
    toStrongDual_sub (fun x n ↦ toStrongDual_smul n x) (fun x n ↦ toStrongDual_smul n x)

instance instModule : Module 𝕜 (BoundedWeakStar 𝕜 E) := toStrongDual_injective.module 𝕜
  { toFun := BoundedWeakStar.toStrongDual, map_zero' := toStrongDual_zero
    map_add' := toStrongDual_add } fun c x ↦ toStrongDual_smul c x

/-- Linear equivalence identifying `BoundedWeakStar 𝕜 E` with `StrongDual 𝕜 E`. -/
def toStrongDualLinearEquiv : BoundedWeakStar 𝕜 E ≃ₗ[𝕜] StrongDual 𝕜 E where
  toFun := BoundedWeakStar.toStrongDual
  invFun := ofStrongDual
  left_inv := ofStrongDual_toStrongDual
  right_inv := toStrongDual_ofStrongDual
  map_add' := toStrongDual_add
  map_smul' := toStrongDual_smul

theorem toStrongDualLinearEquiv_def :
    (toStrongDualLinearEquiv : BoundedWeakStar 𝕜 E ≃ₗ[𝕜] StrongDual 𝕜 E) =
      { toFun := BoundedWeakStar.toStrongDual, invFun := ofStrongDual,
        left_inv := ofStrongDual_toStrongDual, right_inv := toStrongDual_ofStrongDual,
        map_add' := toStrongDual_add, map_smul' := toStrongDual_smul } := by rfl

@[simp, grind =] theorem toStrongDualLinearEquiv_apply (x : BoundedWeakStar 𝕜 E) :
    toStrongDualLinearEquiv x = x.toStrongDual := by rfl

@[simp, grind =] theorem toStrongDualLinearEquiv_symm_apply (f : StrongDual 𝕜 E) :
    (toStrongDualLinearEquiv (𝕜 := 𝕜) (E := E)).symm f = ofStrongDual f := by rfl

instance instTopologicalSpace : TopologicalSpace (BoundedWeakStar 𝕜 E) :=
  ⨆ r : {r : ℝ // 0 < r}, TopologicalSpace.coinduced
    (fun x : {f : WeakDual 𝕜 E // ‖WeakDual.toStrongDual f‖ ≤ r.val} ↦
      ofStrongDual (WeakDual.toStrongDual x.val)) inferInstance

theorem topologicalSpace_def : (instTopologicalSpace : TopologicalSpace (BoundedWeakStar 𝕜 E)) =
    ⨆ r : {r : ℝ // 0 < r}, TopologicalSpace.coinduced
      (fun x : {f : WeakDual 𝕜 E // ‖WeakDual.toStrongDual f‖ ≤ r.val} ↦
        ofStrongDual (WeakDual.toStrongDual x.val)) instTopologicalSpaceSubtype := by rfl

/-- `g : BoundedWeakStar 𝕜 E → Y` is continuous iff it is `w*`-continuous on closed balls. -/
theorem continuous_iff_forall_closedBall {Y : Type*} [TopologicalSpace Y]
    {g : BoundedWeakStar 𝕜 E → Y} : Continuous g ↔ ∀ r : ℝ, 0 < r →
      Continuous (fun x : {f : WeakDual 𝕜 E // ‖WeakDual.toStrongDual f‖ ≤ r} ↦
        g (ofStrongDual (WeakDual.toStrongDual x.val))) := by
  rw [topologicalSpace_def, continuous_iSup_dom]; simp only [continuous_coinduced_dom]
  exact ⟨fun h r hr ↦ h ⟨r, hr⟩, fun h ⟨r, hr⟩ ↦ h r hr⟩

/-- The bounded weak-star topology is finer than the weak-star topology. -/
theorem continuous_toWeakDual : Continuous (toWeakDual : BoundedWeakStar 𝕜 E → WeakDual 𝕜 E) :=
  continuous_iff_forall_closedBall.mpr fun _ _ ↦ by
    simpa only [toWeakDual_ofStrongDual, WeakDual.toWeakDual_toStrongDual] using
      continuous_subtypeVal

/-- Any weak-star continuous map out of `WeakDual 𝕜 E` pulls back to a `bw*`-continuous map. -/
theorem continuous_of_continuous_weakDual {Y : Type*} [TopologicalSpace Y] {g : WeakDual 𝕜 E → Y}
    (hg : Continuous g) : Continuous (fun x : BoundedWeakStar 𝕜 E ↦ g x.toWeakDual) :=
  hg.comp continuous_toWeakDual

/-- The norm topology on `StrongDual 𝕜 E` is finer than the bounded weak-star topology. -/
theorem continuous_ofStrongDual :
    Continuous (ofStrongDual : StrongDual 𝕜 E → BoundedWeakStar 𝕜 E) := by
  rw [continuous_iff_continuousAt]; intro f₀
  have hsub := continuous_iff_forall_closedBall.mp
    (continuous_id : Continuous (id : BoundedWeakStar 𝕜 E → _)) (‖f₀‖ + 1) (by positivity)
  have hψ : Continuous (fun x : closedBall (0 : StrongDual 𝕜 E) (‖f₀‖ + 1) ↦
      (⟨StrongDual.toWeakDual x.val, mem_closedBall_zero_iff.mp x.property⟩ :
        {f : WeakDual 𝕜 E // ‖WeakDual.toStrongDual f‖ ≤ ‖f₀‖ + 1})) :=
    (NormedSpace.Dual.toWeakDual_continuous.comp continuous_subtypeVal).subtype_mk _
  refine (continuousOn_iff_continuous_domRestrict.mpr (hsub.comp hψ)).continuousAt
    (mem_nhds_iff.mpr ⟨ball f₀ 1, fun f hf ↦ ?_, isOpen_ball, mem_ball_self one_pos⟩)
  rw [mem_closedBall_zero_iff, ← sub_add_cancel f f₀]; rw [mem_ball, dist_eq_norm] at hf
  exact (norm_add_le _ _).trans ((add_le_add hf.le le_rfl).trans_eq (add_comm 1 _))
end BoundedWeakStar
end NormedSpace

open NormedSpace NormedSpace.BoundedWeakStar

private lemma continuous_unitBall_of_bw {𝕜 E Y : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace Y] {g : StrongDual 𝕜 E → Y}
    (hg : Continuous (fun x : BoundedWeakStar 𝕜 E ↦ g x.toStrongDual)) :
    Continuous (fun x : {f : WeakDual 𝕜 E // ‖WeakDual.toStrongDual f‖ ≤ 1} ↦
      g (WeakDual.toStrongDual x.val)) := by
  simpa only [toStrongDual_ofStrongDual] using continuous_iff_forall_closedBall.mp hg 1 one_pos

/-! ### 2. Banach–Dieudonné / Krein–Šmulian characterization -/

section BanachDieudonne
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Over Banach `E`, `Φ : StrongDual 𝕜 E →ₗ[𝕜] 𝕜` is `w*`-continuous iff `bw*`-continuous. -/
theorem LinearMap.continuous_weakDual_iff_continuous_boundedWeakStar
    (Φ : StrongDual 𝕜 E →ₗ[𝕜] 𝕜) :
    Continuous (fun x : WeakDual 𝕜 E ↦ Φ (WeakDual.toStrongDual x)) ↔
      Continuous (fun x : BoundedWeakStar 𝕜 E ↦ Φ x.toStrongDual) := by
  refine ⟨continuous_of_continuous_weakDual, fun hbw ↦ ?_⟩
  let ψ : WeakDual 𝕜 E →ₗ[𝕜] 𝕜 := Φ.comp WeakDual.toStrongDual.toLinearMap
  have hCpt : IsCompact {f : WeakDual 𝕜 E | ‖WeakDual.toStrongDual f‖ ≤ 1} := by
    convert WeakDual.isCompact_closedBall (𝕜 := 𝕜) (E := E) 0 1 using 1; ext f; simp
  have : CompactSpace {f : WeakDual 𝕜 E // ‖WeakDual.toStrongDual f‖ ≤ 1} :=
    isCompact_iff_compactSpace.mp hCpt
  have hZ : IsCompact {x : {f : WeakDual 𝕜 E // ‖WeakDual.toStrongDual f‖ ≤ 1} | ψ x.val = 0} :=
    (isClosed_eq (continuous_unitBall_of_bw (g := Φ) hbw) continuous_const).isCompact
  refine LinearMap.continuous_of_isClosed_ker ψ
    ((Submodule.isClosed_iff_isClosed_inter_closedBall_zero_one (LinearMap.ker ψ)).mpr ?_)
  convert (hZ.image continuous_subtypeVal).isClosed; ext f
  simp only [mem_inter_iff, SetLike.mem_coe, LinearMap.mem_ker, mem_preimage,
    mem_closedBall_zero_iff, mem_image, mem_ofPred_eq, Subtype.exists]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨f, h1, h0, rfl⟩, fun ⟨g, hg1, hg0, hgf⟩ ↦ hgf ▸ ⟨hg0, hg1⟩⟩

namespace ContinuousLinearMap

/-- Over Banach `E`, `Φ : E**` is `w*`-continuous iff it is `bw*`-continuous. -/
theorem continuous_weakDual_iff_continuous_boundedWeakStar (Φ : StrongDual 𝕜 (StrongDual 𝕜 E)) :
    Continuous (fun x : WeakDual 𝕜 E ↦ Φ (WeakDual.toStrongDual x)) ↔
      Continuous (fun x : BoundedWeakStar 𝕜 E ↦ Φ x.toStrongDual) :=
  LinearMap.continuous_weakDual_iff_continuous_boundedWeakStar Φ.toLinearMap

/-- **Banach–Dieudonné**: `Φ` lies in `range (inclusionInDoubleDual 𝕜 E)` iff `bw*`-continuous. -/
theorem mem_range_inclusionInDoubleDual_iff_continuous_boundedWeakStar
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 E)) :
    Φ ∈ Set.range (NormedSpace.inclusionInDoubleDual 𝕜 E) ↔
      Continuous (fun x : BoundedWeakStar 𝕜 E ↦ Φ x.toStrongDual) := by
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ continuous_of_continuous_weakDual
      (g := fun f : WeakDual 𝕜 E ↦ f x) (WeakDual.continuous_eval (𝕜 := 𝕜) continuous_id x),
    fun hbw ↦ ?_⟩
  obtain ⟨x, hx⟩ := WeakDual.exists_forall_apply_eq_apply
    ({ toLinearMap := Φ.toLinearMap.comp WeakDual.toStrongDual.toLinearMap,
       cont := (continuous_weakDual_iff_continuous_boundedWeakStar Φ).mpr hbw } :
      StrongDual 𝕜 (WeakDual 𝕜 E))
  exact ⟨x, ContinuousLinearMap.ext fun f ↦ (hx (StrongDual.toWeakDual f)).symm⟩
end ContinuousLinearMap
end BanachDieudonne

/-! ### 3. Weak-star to weak-star adjoint characterization -/

namespace ContinuousLinearMap

/-- The adjoint `precomp 𝕜 S` of any `S : E →L[𝕜] F` is weak-star to weak-star continuous. -/
theorem continuous_weakDual_precomp {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (S : E →L[𝕜] F) : Continuous (fun yStar : WeakDual 𝕜 F ↦
      StrongDual.toWeakDual (precomp 𝕜 S (WeakDual.toStrongDual yStar))) :=
  WeakDual.continuous_of_continuous_eval fun x ↦ by
    simpa only [StrongDual.toWeakDual_apply, precomp_apply, comp_apply,
      WeakDual.toStrongDual_apply, id_eq] using
      WeakDual.continuous_eval (𝕜 := 𝕜) continuous_id (S x)

/-- Any `w*`-to-`w*` continuous `T : StrongDual 𝕜 F →ₗ[𝕜] StrongDual 𝕜 E` is `precomp 𝕜 S`. -/
theorem existsUnique_eq_precomp_of_continuous_weakDual {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {T : StrongDual 𝕜 F →ₗ[𝕜] StrongDual 𝕜 E}
    (hT : Continuous (fun yStar : WeakDual 𝕜 F ↦
      StrongDual.toWeakDual (T (WeakDual.toStrongDual yStar)))) :
    ∃! S : E →L[𝕜] F, ∀ yStar : StrongDual 𝕜 F, T yStar = precomp 𝕜 S yStar := by
  have hex : ∀ x : E, ∃ y : F, ∀ φ : StrongDual 𝕜 F, T φ x = φ y := fun x ↦ by
    obtain ⟨y, hy⟩ := WeakDual.exists_forall_apply_eq_apply
      ({ toFun := fun yStar ↦ T (WeakDual.toStrongDual yStar) x, map_add' := fun _ _ ↦ by simp,
         map_smul' := fun _ _ ↦ by simp,
         cont := WeakDual.continuous_eval hT x } : StrongDual 𝕜 (WeakDual 𝕜 F))
    exact ⟨y, fun φ ↦ hy (StrongDual.toWeakDual φ)⟩
  choose s hs using hex
  have hsep : ∀ {y₁ y₂ : F}, (∀ φ : StrongDual 𝕜 F, φ y₁ = φ y₂) → y₁ = y₂ := fun {y₁ y₂} h ↦ by
    obtain ⟨φ, -, hφ⟩ := exists_dual_vector'' 𝕜 (y₁ - y₂)
    exact sub_eq_zero.mp <| norm_eq_zero.mp <|
      RCLike.ofReal_eq_zero.mp (by rw [← hφ, map_sub, h φ, sub_self])
  let S₀ : E →ₗ[𝕜] F :=
    { toFun := s
      map_add' := fun _ _ ↦ hsep fun φ ↦ by rw [map_add, ← hs, map_add, hs, hs]
      map_smul' := fun _ _ ↦ hsep fun φ ↦ by rw [map_smul, ← hs, map_smul, hs]; rfl }
  have hbdd : Bornology.IsBounded (S₀ '' closedBall 0 1) := by
    rw [TauCeti.NormedSpace.isBounded_iff_forall_dual_isBounded 𝕜]
    refine fun φ ↦ isBounded_iff_forall_norm_le.mpr ⟨‖T φ‖, fun _ hy ↦ ?_⟩
    rcases hy with ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    change ‖φ (s x)‖ ≤ ‖T φ‖; rw [← hs x φ]
    exact ((T φ).le_opNorm x).trans <|
      mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hx)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  refine ⟨S₀.mkContinuousOfExistsBound (exists_bound_of_closedBall_one_bound S₀ fun x hx ↦
    hC (S₀ x) (mem_image_of_mem S₀ (mem_closedBall_zero_iff.mpr hx))),
    fun yStar ↦ ContinuousLinearMap.ext fun x ↦ hs x yStar, fun S' hS' ↦
    ContinuousLinearMap.ext fun x ↦ hsep fun φ ↦ by
      have h1 := congrArg (fun f : StrongDual 𝕜 E ↦ f x) (hS' φ)
      simpa [precomp_apply, comp_apply, S₀, hs x φ] using h1.symm⟩

/-- Over Banach `F`, any `bw*`-to-`w*` continuous `T` is uniquely `precomp 𝕜 S`. -/
theorem existsUnique_eq_precomp_of_continuous_boundedWeakStar_weakDual {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] {T : StrongDual 𝕜 F →ₗ[𝕜] StrongDual 𝕜 E}
    (hT : Continuous (fun yStar : BoundedWeakStar 𝕜 F ↦
      StrongDual.toWeakDual (T yStar.toStrongDual))) :
    ∃! S : E →L[𝕜] F, ∀ yStar : StrongDual 𝕜 F, T yStar = precomp 𝕜 S yStar := by
  refine existsUnique_eq_precomp_of_continuous_weakDual (T := T)
    (WeakDual.continuous_of_continuous_eval fun x ↦ ?_)
  let Φ : StrongDual 𝕜 F →ₗ[𝕜] 𝕜 :=
    ⟨⟨fun yStar ↦ T yStar x, fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
  exact (LinearMap.continuous_weakDual_iff_continuous_boundedWeakStar Φ).mpr
    (WeakDual.continuous_eval hT x)

/-! ### 4. Schauder bw*-to-norm compactness criterion -/

/-- **Schauder `bw*`-to-norm criterion**: `S : E →L[𝕜] F` into Banach `F` is compact iff
`precomp 𝕜 S` is continuous from `BoundedWeakStar 𝕜 F` to `StrongDual 𝕜 E`. -/
theorem isCompactOperator_iff_continuous_boundedWeakStar_precomp {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] (S : E →L[𝕜] F) :
    IsCompactOperator S ↔
      Continuous (fun yStar : BoundedWeakStar 𝕜 F ↦ precomp 𝕜 S yStar.toStrongDual) := by
  refine ⟨fun hS ↦ continuous_iff_forall_closedBall.mpr fun r hr ↦
      continuous_iff_continuousAt.mpr fun f₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_,
    fun hcont ↦ IsCompactOperator.of_precomp ((isCompactOperator_iff_totallyBounded_image_closedBall
      ((precomp 𝕜 S : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) :
        StrongDual 𝕜 F →ₗ[𝕜] StrongDual 𝕜 E) one_pos).mpr
      (isCompact_image_closedBall_of_continuous (continuous_unitBall_of_bw hcont)).totallyBounded)⟩
  let δ : ℝ := ε / (4 * r)
  obtain ⟨t, ht, hcover⟩ := totallyBounded_iff.mp
    (hS.totallyBounded_image_closedBall (σ₁₂ := RingHom.id 𝕜) 1) δ (by positivity)
  have hU : IsOpen (⋂ y ∈ ht.toFinset,
      {f : {f : WeakDual 𝕜 F // ‖WeakDual.toStrongDual f‖ ≤ r} | ‖f.val y - f₀.val y‖ < ε / 4}) :=
    isOpen_biInter_finset fun y _ ↦ isOpen_lt
      ((WeakDual.continuous_eval continuous_subtypeVal y).sub continuous_const).norm
      continuous_const
  refine eventually_of_mem (hU.mem_nhds <| mem_iInter₂.mpr fun y _ ↦ by
      dsimp; rw [sub_self, norm_zero]; positivity) fun f hf ↦ ?_
  dsimp only
  rw [dist_eq_norm, toStrongDual_ofStrongDual, toStrongDual_ofStrongDual,
    ← map_sub (precomp 𝕜 S), ← map_sub WeakDual.toStrongDual]
  refine (opNorm_le_of_unit_norm (show 0 ≤ 3 * ε / 4 by positivity) fun x hx1 ↦ ?_).trans_lt
    (by linarith)
  obtain ⟨y, hyt, hy_ball⟩ := mem_iUnion₂.mp (hcover ⟨x, mem_closedBall_zero_iff.mpr hx1.le, rfl⟩)
  rw [mem_ball, dist_eq_norm] at hy_ball
  have hf_sub : ‖WeakDual.toStrongDual (f.val - f₀.val)‖ ≤ 2 * r := by
    rw [map_sub]; exact (norm_sub_le _ _).trans (by linarith [f.property, f₀.property])
  have h1 : ‖(f.val - f₀.val) (S x - y)‖ ≤ 2 * r * δ :=
    ((WeakDual.toStrongDual (f.val - f₀.val)).le_opNorm _).trans
      (mul_le_mul hf_sub hy_ball.le (norm_nonneg _) (by positivity))
  rw [show precomp 𝕜 S (WeakDual.toStrongDual (f.val - f₀.val)) x = (f.val - f₀.val) (S x - y) +
    (f.val - f₀.val) y from by simp only [precomp_apply, comp_apply, WeakDual.toStrongDual_apply,
      ← map_add, sub_add_cancel]]
  refine (norm_add_le _ _).trans ((add_le_add h1 (mem_iInter₂.mp hf y
    (ht.mem_toFinset.mpr hyt)).le).trans_eq (by dsimp [δ]; field_simp; ring))

/-! ### 5. Gantmacher–Nakamura weak-star to weak criterion -/

/-- **Gantmacher–Nakamura criterion**: `S : E →L[𝕜] F` is weakly compact iff `precomp 𝕜 S` is
`w*`-to-weak continuous. -/
theorem isWeaklyCompact_iff_continuous_weakDual_toWeakSpace_precomp {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (S : E →L[𝕜] F) :
    S.IsWeaklyCompact ↔ Continuous (fun yStar : WeakDual 𝕜 F ↦
      toWeakSpace 𝕜 (StrongDual 𝕜 E) (precomp 𝕜 S (WeakDual.toStrongDual yStar))) := by
  rw [isWeaklyCompact_iff_range_subset]
  refine ⟨fun hsub ↦ WeakSpace.continuous_of_continuous_eval fun Φ ↦ ?_, fun hcont ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hsub ⟨Φ, rfl⟩
    rw [show (fun yStar : WeakDual 𝕜 F ↦ WeakSpace.pairing 𝕜 (StrongDual 𝕜 E)
        (toWeakSpace 𝕜 (StrongDual 𝕜 E) (precomp 𝕜 S (WeakDual.toStrongDual yStar))) Φ) =
        fun yStar : WeakDual 𝕜 F ↦ yStar y from funext fun yStar ↦ by
      rw [WeakSpace.pairing_apply_toWeakSpace_apply]
      simpa only [precomp_apply, comp_apply, NormedSpace.dual_def, WeakDual.toStrongDual_apply]
        using (congrArg (fun Ψ : StrongDual 𝕜 (StrongDual 𝕜 F) ↦
          Ψ (WeakDual.toStrongDual yStar)) hy).symm]
    exact WeakDual.continuous_eval (𝕜 := 𝕜) continuous_id y
  · rintro _ ⟨Φ, rfl⟩
    obtain ⟨y, hy⟩ := WeakDual.exists_forall_apply_eq_apply
      ({ toFun := fun yStar ↦ Φ (precomp 𝕜 S (WeakDual.toStrongDual yStar)),
         map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp,
         cont := by
           simpa only [Function.comp_def, WeakSpace.pairing_apply_toWeakSpace_apply] using
             (LinearMap.IsWeak.continuous_eval (WeakSpace.pairing 𝕜 (StrongDual 𝕜 E)) Φ).comp
               hcont } : StrongDual 𝕜 (WeakDual 𝕜 F))
    exact ⟨y, ContinuousLinearMap.ext fun φ ↦ (hy (StrongDual.toWeakDual φ)).symm⟩

/-! ### 6. Compactness and bw*-continuity on dual Banach spaces -/

section
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
/-- A `bw*`-to-norm continuous linear map `T : StrongDual 𝕜 E →ₗ[𝕜] F` is bounded. -/
def clmOfContinuousBoundedWeakStar (T : StrongDual 𝕜 E →ₗ[𝕜] F)
    (hT : Continuous (fun x : BoundedWeakStar 𝕜 E ↦ T x.toStrongDual)) : StrongDual 𝕜 E →L[𝕜] F :=
  T.mkContinuousOfExistsBound <| by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
      (isCompact_image_closedBall_of_continuous (continuous_unitBall_of_bw hT)).isBounded
    exact exists_bound_of_closedBall_one_bound T fun f hf ↦
      hC (T f) (mem_image_of_mem T (mem_closedBall_zero_iff.mpr hf))

theorem clmOfContinuousBoundedWeakStar_toLinearMap (T : StrongDual 𝕜 E →ₗ[𝕜] F)
    (hT : Continuous (fun x : BoundedWeakStar 𝕜 E ↦ T x.toStrongDual)) :
    (clmOfContinuousBoundedWeakStar T hT : StrongDual 𝕜 E →ₗ[𝕜] F) = T := by rfl

@[simp, grind =] theorem clmOfContinuousBoundedWeakStar_apply (T : StrongDual 𝕜 E →ₗ[𝕜] F)
    (hT : Continuous (fun x : BoundedWeakStar 𝕜 E ↦ T x.toStrongDual)) (f : StrongDual 𝕜 E) :
    clmOfContinuousBoundedWeakStar T hT f = T f := by rfl
end

section
variable {𝕜 E F : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
/-- A `w*`-to-weak continuous linear map `T : StrongDual 𝕜 E →ₗ[𝕜] F` is bounded. -/
def clmOfContinuousWeakDualWeakSpace (T : StrongDual 𝕜 E →ₗ[𝕜] F)
    (hT : Continuous (fun x : WeakDual 𝕜 E ↦ toWeakSpace 𝕜 F (T (WeakDual.toStrongDual x)))) :
    StrongDual 𝕜 E →L[𝕜] F :=
  T.mkContinuousOfExistsBound <| by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp ((WeakDual.isCompact_closedBall
      (𝕜 := 𝕜) (E := E) 0 1).image hT).isBounded_toWeakSpace_preimage
    exact exists_bound_of_closedBall_one_bound T fun f hf ↦
      hC (T f) ⟨StrongDual.toWeakDual f, by simpa [mem_closedBall_zero_iff] using hf, by simp⟩

theorem clmOfContinuousWeakDualWeakSpace_toLinearMap (T : StrongDual 𝕜 E →ₗ[𝕜] F)
    (hT : Continuous (fun x : WeakDual 𝕜 E ↦ toWeakSpace 𝕜 F (T (WeakDual.toStrongDual x)))) :
    (clmOfContinuousWeakDualWeakSpace T hT : StrongDual 𝕜 E →ₗ[𝕜] F) = T := by rfl

@[simp, grind =] theorem clmOfContinuousWeakDualWeakSpace_apply (T : StrongDual 𝕜 E →ₗ[𝕜] F)
    (hT : Continuous (fun x : WeakDual 𝕜 E ↦ toWeakSpace 𝕜 F (T (WeakDual.toStrongDual x))))
    (f : StrongDual 𝕜 E) : clmOfContinuousWeakDualWeakSpace T hT f = T f := by rfl
end

/-- **Kim's equivalence**: on the dual of a Banach space `E`, `bw*`-to-norm continuity,
compactness with `bw*`-to-weak continuity, and compactness with `w*`-to-weak continuity agree. -/
theorem tfae_continuous_boundedWeakStar_compact {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : StrongDual 𝕜 E →L[𝕜] F) :
    List.TFAE
      [ Continuous (fun x : BoundedWeakStar 𝕜 E ↦ T x.toStrongDual)
      , IsCompactOperator T ∧
          Continuous (fun x : BoundedWeakStar 𝕜 E ↦ toWeakSpace 𝕜 F (T x.toStrongDual))
      , IsCompactOperator T ∧ Continuous (fun x : WeakDual 𝕜 E ↦
          toWeakSpace 𝕜 F (T (WeakDual.toStrongDual x))) ] := by
  tfae_have 1 → 2 := fun hbw ↦
    ⟨(isCompactOperator_iff_image_closedBall_subset_compact (T : StrongDual 𝕜 E →ₗ[𝕜] F)
        one_pos).mpr ⟨T '' closedBall 0 1,
          isCompact_image_closedBall_of_continuous (continuous_unitBall_of_bw hbw), Subset.rfl⟩,
      (toWeakSpaceCLM 𝕜 F).continuous.comp hbw⟩
  tfae_have 2 → 3 := fun ⟨hcomp, hbw⟩ ↦
    ⟨hcomp, WeakSpace.continuous_of_continuous_eval fun g ↦ by
      simpa only [WeakSpace.pairing_apply_toWeakSpace_apply, comp_apply] using
        (continuous_weakDual_iff_continuous_boundedWeakStar (g.comp T)).mpr (by
          simpa only [Function.comp_def, WeakSpace.pairing_apply_toWeakSpace_apply,
            comp_apply] using
            (LinearMap.IsWeak.continuous_eval (WeakSpace.pairing 𝕜 F) g).comp hbw)⟩
  tfae_have 3 → 1 := fun ⟨hcomp, hw⟩ ↦ continuous_iff_forall_closedBall.mpr fun r _ ↦ by
    obtain ⟨C, hC_cpt, hC_sub⟩ := hcomp.image_closedBall_subset_compact (σ₁₂ := RingHom.id 𝕜) r
    have : CompactSpace C := isCompact_iff_compactSpace.mp hC_cpt
    let ι : C → WeakSpace 𝕜 F := fun y ↦ toWeakSpace 𝕜 F y.val
    have hι_ind : IsInducing ι := ((toWeakSpaceCLM 𝕜 F).continuous.comp
      continuous_subtypeVal).isClosedEmbedding
      ((toWeakSpace 𝕜 F).injective.comp Subtype.val_injective) |>.isInducing
    let φC : {f : WeakDual 𝕜 E // ‖WeakDual.toStrongDual f‖ ≤ r} → C := fun x ↦
      ⟨T (WeakDual.toStrongDual x.val), hC_sub ⟨_, mem_closedBall_zero_iff.mpr x.property, rfl⟩⟩
    have hcomp_eq : ι ∘ φC = (fun x ↦ toWeakSpace 𝕜 F (T (WeakDual.toStrongDual x))) ∘
        Subtype.val := rfl
    exact continuous_subtypeVal.comp
      (hι_ind.continuous_iff.mpr (by rw [hcomp_eq]; exact hw.comp continuous_subtypeVal))
  tfae_finish

/-! ### 7. Metric injection/surjection duality and open mapping -/

private lemma inv_smul_mem_ball {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {t : ℝ} (ht : 0 < t) (x : E) (hx : ‖x‖ < t) :
    ((t : 𝕜)⁻¹ • x) ∈ Metric.ball (0 : E) 1 := by
  rwa [mem_ball_zero_iff, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos ht,
    inv_mul_lt_iff₀ ht, mul_one]

private lemma exists_dual_norm_precomp_le {𝕜 E F : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) (x : E) :
    ∃ g : StrongDual 𝕜 F, ‖g‖ ≤ 1 ∧ ‖T x‖ ≤ ‖precomp 𝕜 T g‖ * ‖x‖ := by
  obtain ⟨g, hg1, hgx⟩ := exists_dual_vector'' 𝕜 (T x)
  exact ⟨g, hg1, (le_of_eq <| by rw [precomp_apply, comp_apply, hgx, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)]).trans ((precomp 𝕜 T g).le_opNorm x)⟩

private lemma norm_precomp_le_of_opNorm_le_one {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {T : E →L[𝕜] F} (hT : ‖T‖ ≤ 1) (g : StrongDual 𝕜 F) : ‖precomp 𝕜 T g‖ ≤ ‖g‖ :=
  opNorm_le_bound _ (norm_nonneg g) fun x ↦ (g.le_opNorm (T x)).trans <| mul_le_mul_of_nonneg_left
    ((T.le_opNorm x).trans <| mul_le_of_le_one_left (norm_nonneg x) hT) (norm_nonneg g)

private lemma mul_div_add_one_le {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    a * (ε / (a + 1)) ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

section MetricBasic
variable {𝕜 E F : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
  [SeminormedAddCommGroup F] [Module 𝕜 F]

/-- A bounded linear operator is a metric injection iff it is an isometry. -/
theorem isMetricInjection_iff_isometry (T : E →L[𝕜] F) : T.IsMetricInjection ↔ Isometry T :=
  ⟨fun h ↦ AddMonoidHomClass.isometry_of_norm T h.norm_map,
    fun h ↦ ⟨fun x ↦ by simpa [dist_zero_right] using h.dist_eq x 0⟩⟩

/-- A metric surjection is surjective. -/
theorem IsMetricSurjection.surjective {T : E →L[𝕜] F} (hT : T.IsMetricSurjection) :
    Function.Surjective T := fun y ↦
  let ⟨x, hx, _⟩ := hT.norm_lift y one_pos; ⟨x, hx⟩

/-- A bounded linear operator is a metric surjection iff it is surjective and
`‖T x‖ = inf {‖y‖ | T y = T x}` for all `x`. -/
theorem isMetricSurjection_iff_surjective_and_norm_eq_sInf (T : E →L[𝕜] F) :
    T.IsMetricSurjection ↔
      Function.Surjective T ∧ ∀ x : E, ‖T x‖ = sInf {r : ℝ | ∃ y : E, T y = T x ∧ r = ‖y‖} := by
  refine ⟨fun hT ↦ ⟨hT.surjective, fun x ↦ le_antisymm
      (le_csInf ⟨‖x‖, x, rfl, rfl⟩ fun _ ⟨y, hy, hr⟩ ↦ hr ▸ hy ▸ hT.norm_le y)
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)⟩,
    fun ⟨hsurj, hinf⟩ ↦ ⟨fun x ↦ ?_, fun y ε hε ↦ ?_⟩⟩
  · obtain ⟨y, hy, hyn⟩ := hT.norm_lift (T x) hε
    exact (csInf_le (s := {r : ℝ | ∃ z : E, T z = T x ∧ r = ‖z‖})
      ⟨0, fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _⟩ ⟨y, hy, rfl⟩).trans hyn.le
  · rw [hinf x]
    exact csInf_le ⟨0, fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _⟩ (a := ‖x‖) ⟨x, rfl, rfl⟩
  · obtain ⟨x₀, rfl⟩ := hsurj y
    obtain ⟨_, ⟨x, hx, rfl⟩, hrx⟩ := exists_lt_of_csInf_lt
      (s := {r : ℝ | ∃ z : E, T z = T x₀ ∧ r = ‖z‖}) (b := ‖T x₀‖ + ε) ⟨‖x₀‖, x₀, rfl, rfl⟩
      (by rw [← hinf x₀]; linarith)
    exact ⟨x, hx, hrx⟩
end MetricBasic

/-- A metric injection from a normed space is injective. -/
theorem IsMetricInjection.injective {𝕜 E F : Type*} [Semiring 𝕜] [NormedAddCommGroup E]
    [Module 𝕜 E] [SeminormedAddCommGroup F] [Module 𝕜 F]
    {T : E →L[𝕜] F} (hT : T.IsMetricInjection) : Function.Injective T :=
  ((isMetricInjection_iff_isometry T).mp hT).injective

section
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
/-- Every metric injection has operator norm at most `1`. -/
theorem IsMetricInjection.opNorm_le_one {T : E →L[𝕜] F} (hT : T.IsMetricInjection) : ‖T‖ ≤ 1 :=
  opNorm_le_bound T zero_le_one fun x ↦ by rw [one_mul, hT.norm_map]

/-- Every metric surjection has operator norm at most `1`. -/
theorem IsMetricSurjection.opNorm_le_one {T : E →L[𝕜] F} (hT : T.IsMetricSurjection) : ‖T‖ ≤ 1 :=
  opNorm_le_bound T zero_le_one fun x ↦ by rw [one_mul]; exact hT.norm_le x

/-- Characterization of `IsMetricSurjection` via `‖T‖ ≤ 1` and approximate lifts. -/
theorem isMetricSurjection_iff_norm_le_one_and_forall (T : E →L[𝕜] F) :
    T.IsMetricSurjection ↔ ‖T‖ ≤ 1 ∧ ∀ y : F, ∀ ε > 0, ∃ x : E, T x = y ∧ ‖x‖ ≤ ‖y‖ + ε := by
  refine ⟨fun hT ↦ ⟨hT.opNorm_le_one, fun y ε hε ↦
      let ⟨x, hx, hxn⟩ := hT.norm_lift y hε; ⟨x, hx, hxn.le⟩⟩,
    fun ⟨hnorm, hex⟩ ↦ ⟨fun x ↦ (T.le_opNorm x).trans
        (mul_le_of_le_one_left (norm_nonneg x) hnorm),
      fun y ε hε ↦ let ⟨x, hx, hxn⟩ := hex y (ε / 2) (half_pos hε)
        ⟨x, hx, hxn.trans_lt (by linarith)⟩⟩⟩
end

section
variable {𝕜 E F : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
/-- Over `ℝ` or `ℂ`, `T.IsMetricSurjection` iff `‖T‖ ≤ 1` and `ball 0 1 ⊆ T '' ball 0 1`. -/
theorem isMetricSurjection_iff_ball_subset_image_ball (T : E →L[𝕜] F) :
    T.IsMetricSurjection ↔ ‖T‖ ≤ 1 ∧ Metric.ball (0 : F) 1 ⊆ T '' Metric.ball (0 : E) 1 := by
  rw [isMetricSurjection_iff_norm_le_one_and_forall]
  refine and_congr_right fun _ ↦ ⟨fun hex y hy ↦ ?_, fun hball y ε hε ↦ ?_⟩
  · rw [mem_ball_zero_iff] at hy
    obtain ⟨x, hTx, hx⟩ := hex y ((1 - ‖y‖) / 2) (by linarith)
    exact ⟨x, mem_ball_zero_iff.mpr (by linarith), hTx⟩
  · let t : ℝ := ‖y‖ + ε / 2; have ht : 0 < t := by positivity
    obtain ⟨z, hz, hTz⟩ := hball (inv_smul_mem_ball (𝕜 := 𝕜) ht y (by dsimp [t]; linarith))
    rw [mem_ball_zero_iff] at hz
    refine ⟨(t : 𝕜) • z, by rw [map_smul, hTz, smul_smul,
      mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr ht.ne'), one_smul], by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos ht]
      exact (mul_le_mul_of_nonneg_left hz.le ht.le).trans (by dsimp [t]; linarith)⟩

/-- Over `ℝ` or `ℂ`, `T.IsMetricSurjection` iff `T '' ball (0 : E) 1 = ball (0 : F) 1`. -/
theorem isMetricSurjection_iff_image_ball_eq (T : E →L[𝕜] F) :
    T.IsMetricSurjection ↔ T '' Metric.ball (0 : E) 1 = Metric.ball (0 : F) 1 := by
  rw [isMetricSurjection_iff_ball_subset_image_ball]
  refine ⟨fun ⟨_, hsub⟩ ↦ Subset.antisymm (fun _ ⟨x, hx, hTx⟩ ↦ ?_) hsub, fun heq ↦ ?_⟩
  · rw [mem_ball_zero_iff] at hx ⊢
    exact hTx ▸ (T.le_opNorm x).trans_lt (by nlinarith [norm_nonneg x])
  · refine ⟨opNorm_le_bound T zero_le_one fun x ↦ ?_, heq.symm.subset⟩
    rw [one_mul]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let t : ℝ := ‖x‖ + ε; have ht : 0 < t := by positivity
    have hTx := heq ▸ mem_image_of_mem T
      (inv_smul_mem_ball (𝕜 := 𝕜) ht x (by dsimp [t]; linarith))
    rw [mem_ball_zero_iff, map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos ht,
      inv_mul_lt_iff₀ ht, mul_one] at hTx; exact hTx.le
end

/-- **Banach–Schauder open-ball lifting**: if `E` is complete and
`closedBall (0 : F) 1 ⊆ closure (T '' closedBall (0 : E) 1)`, then `ball 0 1 ⊆ T '' ball 0 1`. -/
theorem ball_subset_image_ball_of_closedBall_subset_closure {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {T : E →L[𝕜] F}
    (h : closedBall (0 : F) 1 ⊆ closure (T '' closedBall (0 : E) 1)) :
    Metric.ball (0 : F) 1 ⊆ T '' Metric.ball (0 : E) 1 := by
  intro y hy; rw [mem_ball_zero_iff] at hy
  let δ : ℝ := (1 - ‖y‖) / 2
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδ1 : δ < 1 := by have := norm_nonneg y; dsimp [δ]; linarith
  have approx : ∀ z : F, ∃ u : E, ‖u‖ ≤ ‖z‖ ∧ ‖z - T u‖ ≤ δ * ‖z‖ := fun z ↦ by
    rcases eq_or_ne z 0 with rfl | hz
    · exact ⟨0, by simp⟩
    · have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
      obtain ⟨_, ⟨w, hw, rfl⟩, hv⟩ := Metric.mem_closure_iff.mp
        (h (by simp [norm_smul, hz0.ne'] : ((‖z‖ : 𝕜)⁻¹ • z) ∈ closedBall (0 : F) 1)) δ hδ0
      rw [mem_closedBall_zero_iff] at hw; rw [dist_eq_norm] at hv
      have hu : ‖(‖z‖ : 𝕜) • w‖ ≤ ‖z‖ := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hz0]
        exact mul_le_of_le_one_right hz0.le hw
      refine ⟨(‖z‖ : 𝕜) • w, hu, ?_⟩
      rw [show z - T ((‖z‖ : 𝕜) • w) = (‖z‖ : 𝕜) • ((‖z‖ : 𝕜)⁻¹ • z - T w) by rw [smul_sub,
        smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hz0.ne'), one_smul, map_smul],
        norm_smul, RCLike.norm_ofReal, abs_of_pos hz0]
      exact (mul_le_mul_of_nonneg_left hv.le hz0.le).trans_eq (mul_comm _ _)
  choose g hg using approx; let r : F → F := fun z ↦ z - T (g z); let u := fun n ↦ g (r^[n] y)
  have hr_iter : ∀ n : ℕ, ‖r^[n] y‖ ≤ δ ^ n * ‖y‖ := fun n ↦ by
    induction n with | zero => simp | succ n ih =>
      rw [Function.iterate_succ', Function.comp_apply, pow_succ', mul_assoc]
      exact (hg _).2.trans (mul_le_mul_of_nonneg_left ih hδ0.le)
  have hu_le : ∀ n : ℕ, ‖u n‖ ≤ δ ^ n * ‖y‖ := fun n ↦ (hg _).1.trans (hr_iter n)
  have hsum : Summable (fun n ↦ ‖u n‖) := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    hu_le ((summable_geometric_of_lt_one hδ0.le hδ1).mul_right ‖y‖)
  refine ⟨∑' n, u n, mem_ball_zero_iff.mpr ?_, ?_⟩
  · have hgeo := hsum.tsum_le_tsum hu_le ((summable_geometric_of_lt_one hδ0.le hδ1).mul_right ‖y‖)
    rw [tsum_mul_right, tsum_geometric_of_lt_one hδ0.le hδ1] at hgeo
    exact (norm_tsum_le_tsum_norm hsum).trans_lt
      (hgeo.trans_lt (by rw [inv_mul_lt_iff₀ (by linarith), mul_one]; dsimp [δ]; linarith))
  · have hT_part : ∀ n : ℕ, T (∑ i ∈ Finset.range n, u i) = y - r^[n] y := fun n ↦ by
      induction n with | zero => simp | succ n ih =>
        rw [Finset.sum_range_succ, map_add, ih, Function.iterate_succ_apply']; dsimp [r, u]; abel
    have hlim1 : Filter.Tendsto (fun n ↦ y - r^[n] y) Filter.atTop (nhds (T (∑' n, u n))) := by
      have h0 := (T.continuous.tendsto (∑' n, u n)).comp hsum.of_norm.hasSum.tendsto_sum_nat
      simpa only [Function.comp_def, hT_part] using h0
    have hlim2 : Filter.Tendsto (fun n ↦ y - r^[n] y) Filter.atTop (nhds y) := by
      have hzero : Filter.Tendsto (fun n ↦ r^[n] y) Filter.atTop (nhds 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hr_iter <| by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0.le hδ1).mul
            (tendsto_const_nhds (x := ‖y‖)))
      simpa only [sub_zero] using (tendsto_const_nhds (x := y)).sub hzero
    exact tendsto_nhds_unique hlim1 hlim2

/-- **Metric surjection–injection duality**: `T` out of Banach `E` is a metric surjection iff
`precomp 𝕜 T` is a metric injection. -/
theorem isMetricSurjection_iff_isMetricInjection_precomp {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) :
    T.IsMetricSurjection ↔
      (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).IsMetricInjection := by
  refine ⟨fun hT ↦ ⟨fun g ↦ ?_⟩, fun hpre ↦ ?_⟩
  · rw [isMetricSurjection_iff_norm_le_one_and_forall] at hT
    refine le_antisymm (norm_precomp_le_of_opNorm_le_one hT.1 g)
      (opNorm_le_bound g (norm_nonneg _) fun y ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨x, hx, hxn⟩ := hT.2 y (ε / (‖precomp 𝕜 T g‖ + 1)) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left hxn (norm_nonneg (precomp 𝕜 T g))
    have h2 := mul_div_add_one_le (norm_nonneg (precomp 𝕜 T g)) hε
    have hgx : ‖g y‖ ≤ ‖precomp 𝕜 T g‖ * ‖x‖ := by
      simpa [precomp_apply, hx] using (precomp 𝕜 T g).le_opNorm x
    rw [mul_add] at h1; linarith
  · rw [isMetricSurjection_iff_ball_subset_image_ball]
    refine ⟨opNorm_le_bound T zero_le_one fun x ↦ ?_,
      ball_subset_image_ball_of_closedBall_subset_closure fun y₀ hy₀ ↦ ?_⟩
    · obtain ⟨g, hg1, hgx⟩ := exists_dual_norm_precomp_le T x
      exact hgx.trans
        (by rw [hpre.norm_map g]; exact mul_le_mul_of_nonneg_right hg1 (norm_nonneg x))
    · by_contra hy₀_not
      let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
      let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
      let : IsScalarTower ℝ 𝕜 E := .of_algebraMap_smul fun _ _ ↦ rfl
      let : IsScalarTower ℝ 𝕜 F := .of_algebraMap_smul fun _ _ ↦ rfl
      obtain ⟨g, u, hS_lt, hu_lt⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜)
        ((convex_closedBall (0 : E) 1).linear_image ((T : E →ₗ[𝕜] F).restrictScalars ℝ)).closure
        isClosed_closure hy₀_not
      have hu_pos : 0 < u := by
        simpa using hS_lt 0 (subset_closure ⟨0, mem_closedBall_self zero_le_one, map_zero T⟩)
      have hpre_le : ‖precomp 𝕜 T g‖ ≤ u := opNorm_le_of_unit_norm hu_pos.le fun x hx1 ↦ by
        change ‖g (T x)‖ ≤ u; rcases eq_or_ne (g (T x)) 0 with h0 | hne
        · simp [h0, hu_pos.le]
        · let c : 𝕜 := (‖g (T x)‖ : 𝕜) / g (T x)
          have hc : ‖c‖ = 1 := by simp [c, norm_div, div_self (norm_ne_zero_iff.mpr hne)]
          have hre := hS_lt (T (c • x)) <| subset_closure
            ⟨c • x, mem_closedBall_zero_iff.mpr (by rw [norm_smul, hc, one_mul, hx1]), rfl⟩
          rw [show g (T (c • x)) = (‖g (T x)‖ : 𝕜) from by
            rw [map_smul, map_smul, smul_eq_mul]; exact div_mul_cancel₀ _ hne,
            RCLike.ofReal_re] at hre; exact hre.le
      rw [hpre.norm_map g] at hpre_le; rw [mem_closedBall_zero_iff] at hy₀
      exact lt_irrefl u <| hu_lt.trans_le <| (RCLike.re_le_norm (g y₀)).trans <|
        (g.le_opNorm y₀).trans <|
          (mul_le_mul hpre_le hy₀ (norm_nonneg y₀) hu_pos.le).trans_eq (mul_one u)

/-- **Metric injection–surjection duality**: `T` is a metric injection iff `precomp 𝕜 T` is a
metric surjection. -/
theorem isMetricInjection_iff_isMetricSurjection_precomp {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) :
    T.IsMetricInjection ↔
      (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).IsMetricSurjection := by
  refine ⟨fun hT ↦ (isMetricSurjection_iff_norm_le_one_and_forall _).mpr ?_,
    fun hpre ↦ ⟨fun x ↦ ?_⟩⟩
  · refine ⟨opNorm_le_bound _ zero_le_one fun g ↦
        (norm_precomp_le_of_opNorm_le_one hT.opNorm_le_one g).trans_eq (one_mul _).symm,
      fun f ε hε ↦ ?_⟩
    let e := LinearEquiv.ofInjective (T : E →ₗ[𝕜] F) hT.injective
    let f₀ : LinearMap.range (T : E →ₗ[𝕜] F) →ₗ[𝕜] 𝕜 := f.toLinearMap.comp e.symm.toLinearMap
    have hf₀ : ∀ y : LinearMap.range (T : E →ₗ[𝕜] F), ‖f₀ y‖ ≤ ‖f‖ * ‖y‖ := fun y ↦ by
      have hTy : T (e.symm y) = y.val := congrArg Subtype.val (e.apply_symm_apply y)
      exact (f.le_opNorm (e.symm y)).trans_eq (by rw [← hT.norm_map, hTy]; rfl)
    obtain ⟨g, hg_ext, hg_norm⟩ := exists_extension_norm_eq _ (f₀.mkContinuous ‖f‖ hf₀)
    refine ⟨g, ContinuousLinearMap.ext fun x ↦ (hg_ext (e x)).trans ?_,
      hg_norm.symm ▸ (LinearMap.mkContinuous_norm_le _ (norm_nonneg f) hf₀).trans (by linarith)⟩
    change f (e.symm (e x)) = f x; rw [e.symm_apply_apply]
  · rw [isMetricSurjection_iff_norm_le_one_and_forall] at hpre
    refine le_antisymm ?_ (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    · obtain ⟨g, hg1, hgx⟩ := exists_dual_norm_precomp_le T x
      exact hgx.trans ((mul_le_mul_of_nonneg_right (((precomp 𝕜 T).le_opNorm g).trans
        (by simpa using mul_le_mul hpre.1 hg1 (norm_nonneg g) zero_le_one))
          (norm_nonneg x)).trans_eq (one_mul _))
    · obtain ⟨f, hf1, hfx⟩ := exists_dual_vector'' 𝕜 x
      obtain ⟨g, hg_eq, hg_norm⟩ := hpre.2 f (ε / (‖T x‖ + 1)) (by positivity)
      have hfg : ‖x‖ ≤ (1 + ε / (‖T x‖ + 1)) * ‖T x‖ := by
        have hfx' : ‖x‖ = ‖g (T x)‖ :=
          (by rw [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x)] :
            ‖x‖ = ‖(‖x‖ : 𝕜)‖).trans (by rw [← hfx, ← hg_eq]; rfl)
        exact hfx'.trans_le ((g.le_opNorm (T x)).trans (mul_le_mul_of_nonneg_right
          (hg_norm.trans (add_le_add hf1 le_rfl)) (norm_nonneg (T x))))
      have h2 := mul_div_add_one_le (norm_nonneg (T x)) hε
      rw [add_mul, one_mul, mul_comm _ (‖T x‖)] at hfg; linarith

end ContinuousLinearMap
end
