/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Comass
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.Orientation.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.FormMetric
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm

import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.PartitionOfUnity
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Banach Space of Continuous Differential Forms on Riemannian Manifolds

This module develops the pointwise Euclidean (Gram) norm on alternating forms and the Banach space
`DifferentialForm.ContinuousForm I M k` of continuous real-valued differential `k`-forms on a `C¹`
manifold `M` under standard Lean axioms. On a compact manifold with a continuous Riemannian metric,
`ContinuousForm I M k` carries the supremum Euclidean fiber norm, making it a Banach space, and is
separable whenever `M` is Hausdorff.

## Main declarations
* `DifferentialForm.fiberEuclidNorm`: pointwise Euclidean norm `√⟨α, α⟩` on `V [⋀^Fin k]→L[ℝ] ℝ`.
* `DifferentialForm.ContinuousForm`: `C⁰` real differential `k`-forms on `M`, with `AddCommGroup`,
  `Module ℝ`, `funSMul`, `ofSmoothForm`, `wedge`, Banach norm, completeness, and separability.
* `DifferentialForm.sphereVolumeContinuousForm`: unit-norm witness on round spheres.

## References

* Ryohei Chihara, *Proximal algorithm and calibrated cycles*, arXiv:2312.11304 (2023) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section
open Bundle Filter Function Metric Module Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology
namespace DifferentialForm

section FiberEuclidNorm
/-- Pointwise Euclidean (Gram) norm `√(TauCeti.alternatingFormInner V k α α)` on `k`-forms. -/
def fiberEuclidNorm (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℝ) : ℝ :=
  Real.sqrt (TauCeti.alternatingFormInner V k α α)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ}

section Props
variable (α β : V [⋀^Fin k]→L[ℝ] ℝ)
/-- Unfolding equation for `fiberEuclidNorm`. -/
theorem fiberEuclidNorm_def :
    fiberEuclidNorm V α = Real.sqrt (TauCeti.alternatingFormInner V k α α) := by rfl

/-- `fiberEuclidNorm V α` equals `‖(TauCeti.alternatingFormEquiv V k).symm α‖` in `⋀[ℝ]^k V`. -/
theorem fiberEuclidNorm_eq_norm_symm :
    fiberEuclidNorm V α = ‖(TauCeti.alternatingFormEquiv V k).symm α‖ := by
  rw [fiberEuclidNorm_def, TauCeti.alternatingFormInner_apply, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

/-- Nonnegativity of `fiberEuclidNorm`. -/
theorem fiberEuclidNorm_nonneg : 0 ≤ fiberEuclidNorm V α := Real.sqrt_nonneg _

/-- Squaring `fiberEuclidNorm` recovers `TauCeti.alternatingFormInner V k α α`. -/
theorem fiberEuclidNorm_sq : fiberEuclidNorm V α ^ 2 = TauCeti.alternatingFormInner V k α α :=
  Real.sq_sqrt (TauCeti.alternatingFormInner_self_nonneg α)

@[simp] theorem fiberEuclidNorm_zero : fiberEuclidNorm V (0 : V [⋀^Fin k]→L[ℝ] ℝ) = 0 := by
  rw [fiberEuclidNorm_eq_norm_symm, map_zero, norm_zero]

/-- Homogeneity of `fiberEuclidNorm` under real scalar multiplication. -/
theorem fiberEuclidNorm_smul (c : ℝ) : fiberEuclidNorm V (c • α) = |c| * fiberEuclidNorm V α := by
  rw [fiberEuclidNorm_eq_norm_symm, map_smul, norm_smul, Real.norm_eq_abs,
    ← fiberEuclidNorm_eq_norm_symm]

@[simp] theorem fiberEuclidNorm_neg : fiberEuclidNorm V (-α) = fiberEuclidNorm V α := by
  rw [fiberEuclidNorm_eq_norm_symm, map_neg, norm_neg, ← fiberEuclidNorm_eq_norm_symm]

/-- Triangle inequality for `fiberEuclidNorm`. -/
theorem fiberEuclidNorm_add_le :
    fiberEuclidNorm V (α + β) ≤ fiberEuclidNorm V α + fiberEuclidNorm V β := by
  simpa only [fiberEuclidNorm_eq_norm_symm, map_add] using norm_add_le
    ((TauCeti.alternatingFormEquiv V k).symm α) ((TauCeti.alternatingFormEquiv V k).symm β)

/-- Reverse triangle inequality for `fiberEuclidNorm`. -/
theorem abs_fiberEuclidNorm_sub_le :
    |fiberEuclidNorm V α - fiberEuclidNorm V β| ≤ fiberEuclidNorm V (α - β) := by
  simpa only [fiberEuclidNorm_eq_norm_symm, map_sub] using abs_norm_sub_norm_le
    ((TauCeti.alternatingFormEquiv V k).symm α) ((TauCeti.alternatingFormEquiv V k).symm β)

@[simp] theorem fiberEuclidNorm_eq_zero_iff {α : V [⋀^Fin k]→L[ℝ] ℝ} :
    fiberEuclidNorm V α = 0 ↔ α = 0 := by
  rw [fiberEuclidNorm_eq_norm_symm, norm_eq_zero, LinearEquiv.map_eq_zero_iff]

/-- Cauchy--Schwarz inequality for `TauCeti.alternatingFormInner` and `fiberEuclidNorm`. -/
theorem abs_alternatingFormInner_le_fiberEuclidNorm :
    |TauCeti.alternatingFormInner V k α β| ≤ fiberEuclidNorm V α * fiberEuclidNorm V β := by
  rw [TauCeti.alternatingFormInner_apply, fiberEuclidNorm_eq_norm_symm,
    fiberEuclidNorm_eq_norm_symm]; exact abs_real_inner_le_norm _ _

/-- The operator (comass) norm of an alternating form is bounded by its Euclidean norm. -/
theorem opNorm_le_fiberEuclidNorm : ‖α‖ ≤ fiberEuclidNorm V α := by
  rw [fiberEuclidNorm_eq_norm_symm]; simpa only [LinearEquiv.apply_symm_apply] using
    TauCeti.norm_alternatingFormEquiv_le ((TauCeti.alternatingFormEquiv V k).symm α)

/-- Equivalence bound `fiberEuclidNorm V α ≤ √((finrank ℝ V).choose k) * ‖α‖`. -/
theorem fiberEuclidNorm_le_sqrt_choose_mul_opNorm :
    fiberEuclidNorm V α ≤ Real.sqrt ((finrank ℝ V).choose k) * ‖α‖ := by
  let b : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V := stdOrthonormalBasis ℝ V
  have hcard : Fintype.card (powersetCard (Fin (finrank ℝ V)) k) = (finrank ℝ V).choose k := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_fin]
  have hsum : TauCeti.alternatingFormInner V k α α ≤ ((finrank ℝ V).choose k : ℝ) * ‖α‖ ^ 2 := by
    rw [TauCeti.alternatingFormInner_eq_sum b]
    calc ∑ s : powersetCard (Fin (finrank ℝ V)) k,
          α (b ∘ powersetCard.ofFinEmbEquiv.symm s) * α (b ∘ powersetCard.ofFinEmbEquiv.symm s)
        ≤ ∑ _s : powersetCard (Fin (finrank ℝ V)) k, ‖α‖ ^ 2 := Finset.sum_le_sum fun s _ ↦ by
            have habs : |α (b ∘ powersetCard.ofFinEmbEquiv.symm s)| ≤ ‖α‖ := by
              simpa [b.norm_eq_one] using α.le_opNorm (b ∘ powersetCard.ofFinEmbEquiv.symm s)
            simpa only [sq] using sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg α)])
      _ = ((finrank ℝ V).choose k : ℝ) * ‖α‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  rw [fiberEuclidNorm_def, ← Real.sqrt_sq (norm_nonneg α), ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt hsum
end Props
/-- Continuity of `fiberEuclidNorm V` with respect to the operator-norm topology. -/
theorem continuous_fiberEuclidNorm_map :
    Continuous (fiberEuclidNorm V : (V [⋀^Fin k]→L[ℝ] ℝ) → ℝ) :=
  (continuous_norm.comp
    (TauCeti.alternatingFormEquiv V k).symm.toLinearMap.continuous_of_finiteDimensional).congr
    fun α ↦ (fiberEuclidNorm_eq_norm_symm α).symm

/-- The algebraic Hodge star preserves `fiberEuclidNorm`. -/
@[simp] theorem fiberEuclidNorm_formHodgeStar {m l : ℕ} [Fact (finrank ℝ V = m)]
    (o : Orientation ℝ V (Fin m)) (hkl : k + l = finrank ℝ V) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    fiberEuclidNorm V (o.formHodgeStar hkl α) = fiberEuclidNorm V α := by
  rw [fiberEuclidNorm_def, fiberEuclidNorm_def, o.alternatingFormInner_formHodgeStar]
end FiberEuclidNorm
section Carrier
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
/-- A continuous real-valued differential `k`-form on a `C¹` manifold `M`, packaged as a rough
differential form whose section of the alternating bundle has `C⁰` regularity. -/
@[ext] structure ContinuousForm (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (k : ℕ) where
  /-- The underlying rough differential `k`-form. -/
  toRoughForm : TauCeti.RoughForm I M ℝ k
  /-- Continuity (`C⁰` section regularity) of the underlying rough form. -/
  isSmoothForm_zero : TauCeti.IsSmoothForm I 0 toRoughForm
variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {k l : ℕ}
namespace ContinuousForm
/-- Pointwise evaluation coercion of a continuous `k`-form to its rough form. -/
instance instCoeFun : CoeFun (ContinuousForm I M k)
    (fun _ ↦ (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) := ⟨ContinuousForm.toRoughForm⟩

/-- Over an empty manifold, `ContinuousForm I M k` is a subsingleton. -/
instance instSubsingletonOfIsEmpty [IsEmpty M] : Subsingleton (ContinuousForm I M k) :=
  ⟨fun _ _ ↦ ContinuousForm.ext (funext fun x ↦ isEmptyElim x)⟩

/-- Zero continuous `k`-form. -/
instance instZero : Zero (ContinuousForm I M k) := ⟨⟨0, TauCeti.IsSmoothForm.zero 0⟩⟩

/-- Pointwise sum of continuous `k`-forms. -/
instance instAdd : Add (ContinuousForm I M k) :=
  ⟨fun ρ₁ ρ₂ ↦ ⟨ρ₁.toRoughForm + ρ₂.toRoughForm, ρ₁.isSmoothForm_zero.add ρ₂.isSmoothForm_zero⟩⟩

/-- Pointwise negation of a continuous `k`-form. -/
instance instNeg : Neg (ContinuousForm I M k) := ⟨fun ρ ↦ ⟨-ρ.toRoughForm, ρ.isSmoothForm_zero.neg⟩⟩

/-- Pointwise difference of continuous `k`-forms. -/
instance instSub : Sub (ContinuousForm I M k) := ⟨fun ρ₁ ρ₂ ↦ ⟨ρ₁.toRoughForm - ρ₂.toRoughForm,
  by simpa only [sub_eq_add_neg] using ρ₁.isSmoothForm_zero.add ρ₂.isSmoothForm_zero.neg⟩⟩

/-- Real scalar multiplication on continuous `k`-forms. -/
instance instSMulReal : SMul ℝ (ContinuousForm I M k) :=
  ⟨fun c ρ ↦ ⟨c • ρ.toRoughForm, ρ.isSmoothForm_zero.smul c⟩⟩

/-- Natural-number scalar multiplication on continuous `k`-forms. -/
instance instSMulNat : SMul ℕ (ContinuousForm I M k) := ⟨fun n ρ ↦ ⟨n • ρ.toRoughForm,
  Nat.cast_smul_eq_nsmul ℝ n ρ.toRoughForm ▸ ρ.isSmoothForm_zero.smul (n : ℝ)⟩⟩

/-- Integer scalar multiplication on continuous `k`-forms. -/
instance instSMulInt : SMul ℤ (ContinuousForm I M k) := ⟨fun n ρ ↦ ⟨n • ρ.toRoughForm,
  Int.cast_smul_eq_zsmul ℝ n ρ.toRoughForm ▸ ρ.isSmoothForm_zero.smul (n : ℝ)⟩⟩

section BasicSimp
variable (ρ ρ₁ ρ₂ : ContinuousForm I M k) (x : M) (c : ℝ)
theorem ext_apply_iff {ρ₁ ρ₂ : ContinuousForm I M k} : ρ₁ = ρ₂ ↔ ∀ y : M, ρ₁ y = ρ₂ y :=
  ⟨fun h y ↦ by rw [h], fun h ↦ ContinuousForm.ext (funext h)⟩

@[simp] theorem zero_apply : (0 : ContinuousForm I M k) x = 0 := by rfl

@[simp] theorem add_apply : (ρ₁ + ρ₂) x = ρ₁ x + ρ₂ x := by rfl

@[simp] theorem neg_apply : (-ρ) x = -ρ x := by rfl

@[simp] theorem sub_apply : (ρ₁ - ρ₂) x = ρ₁ x - ρ₂ x := by rfl

@[simp] theorem smul_apply : (c • ρ) x = c • ρ x := by rfl

@[simp] theorem toRoughForm_zero : (0 : ContinuousForm I M k).toRoughForm = 0 := by rfl

@[simp] theorem toRoughForm_add : (ρ₁ + ρ₂).toRoughForm = ρ₁.toRoughForm + ρ₂.toRoughForm := by rfl

@[simp] theorem toRoughForm_neg : (-ρ).toRoughForm = -ρ.toRoughForm := by rfl

@[simp] theorem toRoughForm_sub : (ρ₁ - ρ₂).toRoughForm = ρ₁.toRoughForm - ρ₂.toRoughForm := by rfl

@[simp] theorem toRoughForm_smul : (c • ρ).toRoughForm = c • ρ.toRoughForm := by rfl
end BasicSimp

/-- Additive commutative group structure on `ContinuousForm I M k`. -/
instance instAddCommGroup : AddCommGroup (ContinuousForm I M k) :=
  Function.Injective.addCommGroup ContinuousForm.toRoughForm (fun _ _ h ↦ ContinuousForm.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `ContinuousForm I M k`. -/
instance instModuleReal : Module ℝ (ContinuousForm I M k) :=
  Function.Injective.module ℝ
    { toFun := ContinuousForm.toRoughForm, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ ContinuousForm.ext h) (fun _ _ ↦ rfl)

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → ContinuousForm I M k) (x : M) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Pointwise multiplication of a continuous `k`-form by a continuous real-valued function. -/
def funSMul (f : C(M, ℝ)) (ρ : ContinuousForm I M k) : ContinuousForm I M k :=
  ⟨fun x ↦ f x • ρ x, ρ.isSmoothForm_zero.fun_smul (contMDiff_zero_iff.mpr f.continuous)⟩

@[simp] theorem funSMul_apply (f : C(M, ℝ)) (ρ : ContinuousForm I M k) (x : M) :
    funSMul f ρ x = f x • ρ x := by rw [funSMul]

/-- Canonical `ℝ`-linear inclusion of smooth `k`-forms into continuous `k`-forms. -/
def ofSmoothForm : TauCeti.SmoothForm I M ℝ k →ₗ[ℝ] ContinuousForm I M k :=
  { toFun := fun α ↦ ⟨α.val, α.isSmoothForm.of_le bot_le⟩
    map_add' := fun _ _ ↦ ContinuousForm.ext rfl, map_smul' := fun _ _ ↦ ContinuousForm.ext rfl }

@[simp] theorem toRoughForm_ofSmoothForm (α : TauCeti.SmoothForm I M ℝ k) :
    (ofSmoothForm α).toRoughForm = (α : TauCeti.RoughForm I M ℝ k) := by rw [ofSmoothForm]; rfl

@[simp] theorem ofSmoothForm_apply (α : TauCeti.SmoothForm I M ℝ k) (x : M) :
    ofSmoothForm α x = α.val x := congrFun (toRoughForm_ofSmoothForm α) x

/-- `ofSmoothForm` is injective. -/
theorem ofSmoothForm_injective :
    Function.Injective (ofSmoothForm : TauCeti.SmoothForm I M ℝ k → ContinuousForm I M k) :=
  fun _ _ h ↦ Subtype.ext (by simpa only [toRoughForm_ofSmoothForm] using congrArg toRoughForm h)

/-- Pointwise wedge product of continuous differential forms as an `ℝ`-bilinear map. -/
def wedge : ContinuousForm I M k →ₗ[ℝ] ContinuousForm I M l →ₗ[ℝ] ContinuousForm I M (k + l) :=
  LinearMap.mk₂ ℝ (fun ρ₁ ρ₂ ↦ ⟨ρ₁.toRoughForm.wedge ρ₂.toRoughForm,
      ρ₁.isSmoothForm_zero.wedge ρ₂.isSmoothForm_zero⟩)
    (fun _ _ _ ↦ ContinuousForm.ext <| TauCeti.RoughForm.wedge_add_left _ _ _)
    (fun _ _ _ ↦ ContinuousForm.ext <| TauCeti.RoughForm.wedge_smul_left _ _ _)
    (fun _ _ _ ↦ ContinuousForm.ext <| TauCeti.RoughForm.wedge_add_right _ _ _)
    (fun _ _ _ ↦ ContinuousForm.ext <| TauCeti.RoughForm.wedge_smul_right _ _ _)

@[simp] theorem toRoughForm_wedge (ρ₁ : ContinuousForm I M k) (ρ₂ : ContinuousForm I M l) :
    (wedge ρ₁ ρ₂).toRoughForm = ρ₁.toRoughForm.wedge ρ₂.toRoughForm := by
  rw [wedge, LinearMap.mk₂_apply]

@[simp] theorem wedge_apply (ρ₁ : ContinuousForm I M k) (ρ₂ : ContinuousForm I M l) (x : M) :
    wedge ρ₁ ρ₂ x = ρ₁.toRoughForm.wedge ρ₂.toRoughForm x :=
  congrFun (toRoughForm_wedge ρ₁ ρ₂) x

/-- Compatibility of `ContinuousForm.wedge` with `TauCeti.SmoothForm.wedge`. -/
theorem wedge_ofSmoothForm (α : TauCeti.SmoothForm I M ℝ k) (β : TauCeti.SmoothForm I M ℝ l) :
    wedge (ofSmoothForm α) (ofSmoothForm β) = ofSmoothForm (TauCeti.SmoothForm.wedge α β) := by
  ext x v; simp
end ContinuousForm
end Carrier

section NormedBanach
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {k : ℕ}

namespace ContinuousForm
/-- Supremum norm `‖ρ‖ = sSup (Set.range fun x ↦ fiberEuclidNorm (TangentSpace I x) (ρ x))`. -/
instance instNorm : Norm (ContinuousForm I M k) :=
  ⟨fun ρ ↦ sSup (Set.range fun x : M ↦ fiberEuclidNorm (TangentSpace I x) (ρ x))⟩

/-- Unfolding equation for the supremum norm on `ContinuousForm I M k`. -/
theorem norm_def (ρ : ContinuousForm I M k) :
    ‖ρ‖ = sSup (Set.range fun x : M ↦ fiberEuclidNorm (TangentSpace I x) (ρ x)) := by rfl

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
/-- Continuity of `x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k (ρ₁ x) (ρ₂ x)`. -/
theorem continuous_alternatingFormInner (ρ₁ ρ₂ : ContinuousForm I M k) :
    Continuous (fun x : M ↦ TauCeti.alternatingFormInner (TangentSpace I x) k (ρ₁ x) (ρ₂ x)) := by
  let _ : IsManifold I ((0 : ℕ∞ω) + 1) M := by
    simpa only [zero_add] using (inferInstance : IsManifold I 1 M)
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
  exact (ρ₁.isSmoothForm_zero.contMDiff_alternatingFormInner ρ₂.isSmoothForm_zero).continuous

/-- Continuity of `x ↦ fiberEuclidNorm (TangentSpace I x) (ρ x)` on `M`. -/
theorem continuous_fiberEuclidNorm (ρ : ContinuousForm I M k) :
    Continuous (fun x : M ↦ fiberEuclidNorm (TangentSpace I x) (ρ x)) :=
  Real.continuous_sqrt.comp (continuous_alternatingFormInner ρ ρ)

section Compact
variable [CompactSpace M]
/-- Pointwise evaluation is bounded by the `C⁰` supremum norm. -/
theorem fiberEuclidNorm_apply_le_norm (ρ : ContinuousForm I M k) (x : M) :
    fiberEuclidNorm (TangentSpace I x) (ρ x) ≤ ‖ρ‖ :=
  le_csSup (isCompact_range (continuous_fiberEuclidNorm ρ)).bddAbove (Set.mem_range_self x)

/-- Pointwise operator (comass) norm is bounded by the `C⁰` supremum norm. -/
theorem opNorm_apply_le_norm (ρ : ContinuousForm I M k) (x : M) : ‖ρ x‖ ≤ ‖ρ‖ :=
  (opNorm_le_fiberEuclidNorm (ρ x)).trans (fiberEuclidNorm_apply_le_norm ρ x)

/-- Characterization of upper bounds on `‖ρ‖` for `0 ≤ C`. -/
theorem norm_le_iff {ρ : ContinuousForm I M k} {C : ℝ} (hC : 0 ≤ C) :
    ‖ρ‖ ≤ C ↔ ∀ x : M, fiberEuclidNorm (TangentSpace I x) (ρ x) ≤ C := by
  refine ⟨fun h x ↦ (fiberEuclidNorm_apply_le_norm ρ x).trans h, fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty M with _ | _
  · rwa [norm_def, Set.range_eq_empty, Real.sSup_empty]
  · exact csSup_le (Set.range_nonempty _) (forall_mem_range.2 h)

/-- Normed additive commutative group structure on `ContinuousForm I M k`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (ContinuousForm I M k) := by
  have hnn (ρ : ContinuousForm I M k) : 0 ≤ ‖ρ‖ := by
    rcases isEmpty_or_nonempty M with _ | hne
    · rw [norm_def, Set.range_eq_empty, Real.sSup_empty]
    · obtain ⟨x₀⟩ := hne
      exact (fiberEuclidNorm_nonneg _).trans (fiberEuclidNorm_apply_le_norm ρ x₀)
  exact { AddGroupNorm.toNormedAddCommGroup
    { toFun := Norm.norm
      map_zero' := le_antisymm ((norm_le_iff le_rfl).mpr fun _ ↦ by simp) (hnn 0)
      add_le' := fun ρ₁ ρ₂ ↦ (norm_le_iff (add_nonneg (hnn ρ₁) (hnn ρ₂))).mpr fun x ↦
        (fiberEuclidNorm_add_le (ρ₁ x) (ρ₂ x)).trans
          (add_le_add (fiberEuclidNorm_apply_le_norm ρ₁ x) (fiberEuclidNorm_apply_le_norm ρ₂ x))
      neg' := fun ρ ↦ by simp only [norm_def, neg_apply, fiberEuclidNorm_neg]
      eq_zero_of_map_eq_zero' := fun ρ h0 ↦ ContinuousForm.ext (funext fun x ↦
        fiberEuclidNorm_eq_zero_iff.mp (le_antisymm (h0 ▸ fiberEuclidNorm_apply_le_norm ρ x)
          (fiberEuclidNorm_nonneg (ρ x)))) } with }

/-- Real normed space structure on `ContinuousForm I M k`. -/
instance instNormedSpace : NormedSpace ℝ (ContinuousForm I M k) where
  norm_smul_le c ρ := by
    rw [Real.norm_eq_abs]; refine (norm_le_iff (by positivity)).mpr fun x ↦ ?_
    rw [smul_apply, fiberEuclidNorm_smul]
    exact mul_le_mul_of_nonneg_left (fiberEuclidNorm_apply_le_norm ρ x) (abs_nonneg c)

/-- Completeness of `ContinuousForm I M k` under uniform Cauchy convergence. -/
instance instCompleteSpace : CompleteSpace (ContinuousForm I M k) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy_pt (x : M) : CauchySeq (fun n ↦ (u n x : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) :=
    (Metric.cauchySeq_iff (α := TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)).mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      exact ⟨N, fun m hm n hn ↦ by
        rw [dist_eq_norm, ← sub_apply]; exact (opNorm_apply_le_norm (u m - u n) x).trans_lt
          (by simpa [dist_eq_norm] using hN m hm n hn)⟩
  choose φ hφ_lim using fun x ↦ cauchySeq_tendsto_of_complete (hcauchy_pt x)
  have hunif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : M,
      fiberEuclidNorm (TangentSpace I x) (u n x - φ x) ≤ ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn x ↦ (le_of_tendsto (continuous_fiberEuclidNorm_map.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub (hφ_lim x))) (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)).trans
      (half_le_self hε.le)⟩
    exact (fiberEuclidNorm_apply_le_norm (u n - u m) x).trans
      (by simpa [dist_eq_norm] using (hN n hn m hm).le)
  have hφ_cont : TauCeti.IsSmoothForm I 0 φ := by
    rw [TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]; intro x₀ v
    let e := trivializationAt E (TangentSpace I) x₀
    have hcont_on : ContinuousOn (fun y ↦ φ y (e.symmL ℝ y ∘ v)) e.baseSet := fun x hx ↦ by
      refine ContinuousAt.continuousWithinAt ?_
      have hbase : e.baseSet ∈ 𝓝 x := e.open_baseSet.mem_nhds hx
      have hfac (i : Fin k) : ContinuousAt (fun y : M ↦ ‖e.symmL ℝ y (v i)‖) x :=
        (((e.continuousOn_symm.comp (continuousOn_id.prodMk (continuousOn_const (c := v i)))
          fun y hy ↦ ⟨hy, trivial⟩).congr fun y hy ↦ by
            simp [Trivialization.symmL_apply _ hy]).continuousAt
              hbase).norm_bundle_of_continuousFiberNorm
      have hprod_cont : ContinuousAt (fun y : M ↦ ∏ i : Fin k, ‖e.symmL ℝ y (v i)‖) x := by fun_prop
      let B : ℝ := (∏ i : Fin k, ‖e.symmL ℝ x (v i)‖) + 1
      have hBpos : 0 < B := by positivity
      have hU : ∀ᶠ y in 𝓝 x, ∏ i : Fin k, ‖e.symmL ℝ y (v i)‖ < B :=
        hprod_cont.eventually (gt_mem_nhds (lt_add_one _))
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := hunif (ε / (3 * B)) (div_pos hε (by positivity))
      have hun_cont : ContinuousAt (fun y ↦ u N y (e.symmL ℝ y ∘ v)) x := by
        let eA := trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
          (fun z ↦ TangentSpace I z [⋀^Fin k]→L[ℝ] ℝ) x₀
        let evL : (E [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
          { toFun := fun A ↦ A v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        have hbase_sub : e.baseSet ⊆ eA.baseSet := fun y hy ↦ by
          rw [FiberBundle.trivializationAt_continuousAlternatingMap_baseSet]
          exact ⟨hy, by simp [Bundle.Trivial.eq_trivialization]⟩
        exact ((evL.continuous_of_finiteDimensional.comp_continuousOn
          (continuous_snd.comp_continuousOn (eA.continuousOn.comp
            (u N).isSmoothForm_zero.contMDiff.continuous.continuousOn
            fun y hy ↦ eA.mem_source.mpr (hbase_sub hy)))).continuousAt hbase).congr
          (Filter.Eventually.of_forall fun y ↦ by
            simp [evL, eA, e, FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd])
      have hV := hun_cont.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 3 by positivity))
      have hpt_bound (z : M) (hzB : (∏ i : Fin k, ‖e.symmL ℝ z (v i)‖) ≤ B) :
          |u N z (e.symmL ℝ z ∘ v) - φ z (e.symmL ℝ z ∘ v)| ≤ ε / 3 :=
        calc |u N z (e.symmL ℝ z ∘ v) - φ z (e.symmL ℝ z ∘ v)|
            ≤ ‖u N z - φ z‖ * ∏ i : Fin k, ‖e.symmL ℝ z (v i)‖ := (u N z - φ z).le_opNorm _
          _ ≤ fiberEuclidNorm (TangentSpace I z) (u N z - φ z) * B := mul_le_mul
              (opNorm_le_fiberEuclidNorm _) hzB (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
              (fiberEuclidNorm_nonneg _)
          _ ≤ (ε / (3 * B)) * B := mul_le_mul_of_nonneg_right (hN N le_rfl z) hBpos.le
          _ = ε / 3 := by field_simp
      have hx_err := hpt_bound x (le_add_of_nonneg_right zero_le_one)
      filter_upwards [hU, hV] with y hyB hyV
      have hy_err := hpt_bound y hyB.le; rw [Real.dist_eq] at hyV ⊢
      have htri := abs_add_three (φ y (e.symmL ℝ y ∘ v) - u N y (e.symmL ℝ y ∘ v))
        (u N y (e.symmL ℝ y ∘ v) - u N x (e.symmL ℝ x ∘ v))
        (u N x (e.symmL ℝ x ∘ v) - φ x (e.symmL ℝ x ∘ v))
      have hsum_eq : φ y (e.symmL ℝ y ∘ v) - u N y (e.symmL ℝ y ∘ v) +
          (u N y (e.symmL ℝ y ∘ v) - u N x (e.symmL ℝ x ∘ v)) +
          (u N x (e.symmL ℝ x ∘ v) - φ x (e.symmL ℝ x ∘ v)) =
          φ y (e.symmL ℝ y ∘ v) - φ x (e.symmL ℝ x ∘ v) := by ring
      rw [hsum_eq, abs_sub_comm (φ y _) (u N y _)] at htri; linarith
    exact (contMDiffOn_zero_iff.mpr hcont_on).contMDiffAt
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀))
  refine ⟨⟨φ, hφ_cont⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
  exact ⟨N, fun n hn ↦ by
    rw [dist_eq_norm]; exact ((norm_le_iff (half_pos hε).le).mpr (hN n hn)).trans_lt
      (half_lt_self hε)⟩
end Compact
end ContinuousForm
end NormedBanach

section Separable
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]
/-- Every compact manifold modelled on a finite-dimensional real normed space is
second-countable. -/
theorem secondCountableTopology_of_compact_manifold (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] :
    SecondCountableTopology M := by
  have _ : SecondCountableTopology H := I.secondCountableTopology
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : M ↦ (chartAt H x).source)
    (fun x ↦ (chartAt H x).open_source) (fun x _ ↦ mem_iUnion.2 ⟨x, mem_chart_source H x⟩)
  have _hsc (x : M) : SecondCountableTopology (chartAt H x).source :=
    (chartAt H x).toHomeomorphSourceTarget.secondCountableTopology
  let B : Set (Set M) := ⋃ x ∈ s,
    (fun U : Set (chartAt H x).source ↦ ((↑) : (chartAt H x).source → M) '' U) ''
      countableBasis (chartAt H x).source
  refine IsTopologicalBasis.secondCountableTopology (b := B)
    (isTopologicalBasis_of_isOpen_of_nhds ?_ ?_)
    (s.countable_toSet.biUnion fun x _ ↦ (countable_countableBasis _).image _)
  · rintro W hW; simp only [B, mem_iUnion, mem_image] at hW; rcases hW with ⟨x, _, U, hU, rfl⟩
    exact ((chartAt H x).open_source.isOpenMap_subtypeVal) U (isOpen_of_mem_countableBasis hU)
  · intro y W hyW hW; obtain ⟨x, hxs, hyx⟩ := mem_iUnion₂.1 (hs (mem_univ y))
    obtain ⟨U, hU, hyU, hUW⟩ := (isBasis_countableBasis (chartAt H x).source
      ).exists_subset_of_mem_open (a := ⟨y, hyx⟩) hyW (hW.preimage continuous_subtypeVal)
    exact ⟨((↑) : (chartAt H x).source → M) '' U,
      mem_iUnion₂.2 ⟨x, hxs, mem_image_of_mem _ hU⟩, ⟨⟨y, hyx⟩, hyU, rfl⟩,
      by rintro _ ⟨z, hz, rfl⟩; exact hUW hz⟩

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
namespace ContinuousForm
section SeparableManifold
variable [IsManifold I 1 M] [CompactSpace M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {k : ℕ}
private def cutoffTrivForm (x₀ : M) (η : C(M, ℝ))
    (hη : tsupport η ⊆ (trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) x₀).baseSet)
    (f : C(M, E [⋀^Fin k]→L[ℝ] ℝ)) : ContinuousForm I M k where
  toRoughForm x := η x • (trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
    (fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ) x₀).symmL ℝ x (f x)
  isSmoothForm_zero := by
    let F := E [⋀^Fin k]→L[ℝ] ℝ; let V := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ
    let e := trivializationAt F V x₀
    rw [TauCeti.isSmoothForm_def, contMDiff_zero_iff, continuous_iff_continuousAt]; intro x
    by_cases hx : x ∈ e.baseSet
    · exact (((e.continuousOn_symm.comp
        (continuousOn_id.prodMk (η.continuous.smul f.continuous).continuousOn)
        fun y hy ↦ ⟨hy, trivial⟩).congr fun y hy ↦ by
          congr 1; rw [← map_smul]; exact e.symmL_apply hy (η y • f y)).continuousAt
            (e.open_baseSet.mem_nhds hx))
    · refine (((TauCeti.IsSmoothForm.zero (I := I) (M := M) (F := ℝ) (k := k)
        0).contMDiff.continuous).continuousAt).congr ?_
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds fun hmem ↦ hx (hη hmem)]
        with y hy; simp [image_eq_zero_of_notMem_tsupport hy]

/-- `ContinuousForm I M k` is separable on any compact Hausdorff manifold with a continuous
Riemannian metric. -/
instance instSeparableSpace : SeparableSpace (ContinuousForm I M k) := by
  have _ : SecondCountableTopology M := secondCountableTopology_of_compact_manifold I M
  let F := E [⋀^Fin k]→L[ℝ] ℝ; let V := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M ↦ (trivializationAt F V x).baseSet) (fun x ↦ (trivializationAt F V x).open_baseSet)
    (fun x _ ↦ mem_iUnion.2 ⟨x, FiberBundle.mem_baseSet_trivializationAt F V x⟩)
  let N := s.card; let eqv : Fin N ≃ s := s.equivFin.symm; let c : Fin N → M := fun i ↦ (eqv i).val
  let U : Fin N → Set M := fun i ↦ (trivializationAt F V (c i)).baseSet
  have hU_open (i : Fin N) : IsOpen (U i) := (trivializationAt F V (c i)).open_baseSet
  have hU_cov : (Set.univ : Set M) ⊆ ⋃ i : Fin N, U i := fun x hx ↦ by
    obtain ⟨y, hys, hxy⟩ := mem_iUnion₂.1 (hs hx)
    exact mem_iUnion.2 ⟨eqv.symm ⟨y, hys⟩, by simpa [U, c] using hxy⟩
  obtain ⟨χ, hχ_sub, hχ_sum, _, _⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact hU_open isCompact_univ hU_cov
  let Ψ : (Fin N → C(M, F)) → ContinuousForm I M k :=
    fun g ↦ ∑ i : Fin N, cutoffTrivForm (c i) (χ i) (hχ_sub i) (g i)
  have hΨ_piece (i : Fin N) : Continuous fun g : Fin N → C(M, F) ↦
      cutoffTrivForm (c i) (χ i) (hχ_sub i) (g i) := by
    let d := finrank ℝ F; let bF : Basis (Fin d) ℝ F := finBasis ℝ F
    let ψ : Fin d → ContinuousForm I M k := fun j ↦
      cutoffTrivForm (c i) (χ i) (hχ_sub i) (ContinuousMap.const M (bF j))
    let coordCLM : Fin d → (F →L[ℝ] ℝ) := fun j ↦ (bF.coord j).toContinuousLinearMap
    let Lmap : BoundedContinuousFunction M F →ₗ[ℝ] ContinuousForm I M k :=
      { toFun := fun f ↦ cutoffTrivForm (c i) (χ i) (hχ_sub i) f.toContinuousMap
        map_add' := fun _ _ ↦ ContinuousForm.ext (funext fun _ ↦ by simp [cutoffTrivForm, smul_add])
        map_smul' := fun r _ ↦ ContinuousForm.ext (funext fun x ↦ by
          simp [cutoffTrivForm, map_smul, smul_comm (χ i x) r]) }
    let Lclm : BoundedContinuousFunction M F →L[ℝ] ContinuousForm I M k :=
      Lmap.mkContinuous (∑ j : Fin d, ‖coordCLM j‖ * ‖ψ j‖)
        fun (f : BoundedContinuousFunction M F) ↦ by
        refine (norm_le_iff (mul_nonneg (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (norm_nonneg (coordCLM j)) (norm_nonneg (ψ j)))
          (norm_nonneg f))).mpr fun x ↦ ?_
        have hfx : Lmap f x = ∑ j : Fin d, coordCLM j (f x) • ψ j x := by
          have hrepr : f x = ∑ j : Fin d, coordCLM j (f x) • bF j := by
            simp only [coordCLM, LinearMap.coe_toContinuousLinearMap', Basis.coord_apply]
            exact (bF.sum_repr (f x)).symm
          change χ i x • (trivializationAt F V (c i)).symmL ℝ x (f x) = _
          conv_lhs => rw [hrepr]
          simp [ψ, cutoffTrivForm, map_sum, map_smul, Finset.smul_sum, smul_comm (χ i x)]
        rw [hfx, Finset.sum_mul]
        calc fiberEuclidNorm (TangentSpace I x) (∑ j : Fin d, coordCLM j (f x) • ψ j x)
            ≤ ∑ j : Fin d, fiberEuclidNorm (TangentSpace I x) (coordCLM j (f x) • ψ j x) := by
                classical
                induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
                | empty => simp
                | insert a t ha ih =>
                  rw [Finset.sum_insert ha, Finset.sum_insert ha]
                  exact (fiberEuclidNorm_add_le _ _).trans (add_le_add le_rfl ih)
          _ ≤ ∑ j : Fin d, ‖coordCLM j‖ * ‖ψ j‖ * ‖f‖ := Finset.sum_le_sum fun j _ ↦ by
                rw [fiberEuclidNorm_smul]
                have hc := ((coordCLM j).le_opNorm (f x)).trans
                  (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (norm_nonneg _))
                exact (mul_le_mul hc (fiberEuclidNorm_apply_le_norm (ψ j) x)
                  (fiberEuclidNorm_nonneg _) (by positivity)).trans_eq (by ring)
    exact (Lclm.continuous.comp
      (ContinuousMap.isUniformInducing_equivBoundedOfCompact M F).isInducing.continuous).comp
      (continuous_apply i)
  have hΨ_cont : Continuous Ψ := by dsimp only [Ψ]; fun_prop
  have hΨ_surj : Function.Surjective Ψ := fun ρ ↦ by
    have hex_g (i : Fin N) : ∃ g : C(M, F), ∀ x ∈ tsupport (χ i),
        g x = (trivializationAt F V (c i)).continuousLinearMapAt ℝ x (ρ x) := by
      let e := trivializationAt F V (c i)
      obtain ⟨W, hW_open, hχW, hclW⟩ := normal_exists_closure_subset
        (isClosed_tsupport (χ i)) (hU_open i) (hχ_sub i)
      obtain ⟨η, hη0, hη1, _⟩ := exists_continuous_zero_one_of_isClosed
        hW_open.isClosed_compl (isClosed_tsupport (χ i)) (disjoint_compl_left.mono_right hχW)
      refine ⟨⟨fun x ↦ η x • e.continuousLinearMapAt ℝ x (ρ x),
        continuous_iff_continuousAt.mpr fun x ↦ ?_⟩,
        fun x hx ↦ by simp only [ContinuousMap.coe_mk, hη1 hx, Pi.one_apply, one_smul]; rfl⟩
      by_cases hx : x ∈ U i
      · exact (η.continuousAt x).smul (((continuous_snd.comp_continuousOn
          (e.continuousOn.comp ρ.isSmoothForm_zero.contMDiff.continuous.continuousOn
            fun y hy ↦ e.mem_source.2 hy)).congr fun y hy ↦
          e.continuousLinearMapAt_apply_of_mem (R := ℝ) hy (ρ y)).continuousAt
          ((hU_open i).mem_nhds hx))
      · refine (continuousAt_const (y := (0 : F))).congr ?_
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun hcl ↦ hx (hclW hcl)] with y hy
        simp [hη0 fun hy' ↦ hy (subset_closure hy')]
    choose g hg using hex_g; refine ⟨g, ContinuousForm.ext (funext fun x ↦ ?_)⟩
    change (∑ i : Fin N, cutoffTrivForm (c i) (χ i) (hχ_sub i) (g i)) x = ρ x; rw [sum_apply]
    have hterm (i : Fin N) : cutoffTrivForm (c i) (χ i) (hχ_sub i) (g i) x = χ i x • ρ x := by
      by_cases hx : x ∈ tsupport (χ i)
      · change χ i x • (trivializationAt F V (c i)).symmL ℝ x (g i x) = χ i x • ρ x
        rw [hg i x hx, (trivializationAt F V (c i)).symmL_continuousLinearMapAt (hχ_sub i hx)]
      · change χ i x • _ = χ i x • ρ x; simp [image_eq_zero_of_notMem_tsupport hx]
    simp_rw [hterm, ← Finset.sum_smul]
    rw [show ∑ i : Fin N, χ i x = 1 by simpa using hχ_sum (mem_univ x), one_smul]
  exact hΨ_surj.denseRange.separableSpace hΨ_cont
end SeparableManifold
end ContinuousForm
end Separable

section Witness
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (finrank ℝ E = n + 1)] (o : Orientation ℝ E (Fin (n + 1)))

/-- The Riemannian volume form of an oriented round unit sphere `Sⁿ ⊂ E` as a continuous
`n`-form. -/
def sphereVolumeContinuousForm : ContinuousForm (𝓡 n) (Metric.sphere (0 : E) 1) n :=
  ⟨TauCeti.riemannianVolumeForm o.sphereOrientation,
    let _ : IsContMDiffRiemannianBundle (𝓡 n) 0 (EuclideanSpace ℝ (Fin n))
        (fun x : Metric.sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) :=
      Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
    TauCeti.isSmoothForm_riemannianVolumeForm (n := 0) o.sphereOrientation⟩

/-- At every point of `Sⁿ`, `sphereVolumeContinuousForm o` has pointwise Euclidean norm `1`. -/
@[simp] theorem fiberEuclidNorm_sphereVolumeContinuousForm (x : Metric.sphere (0 : E) 1) :
    fiberEuclidNorm (TangentSpace (𝓡 n) x) (sphereVolumeContinuousForm o x) = 1 := by
  let hf := o.sphereOrientation.fact_finrank_tangentSpace x
  let ox := o.sphereOrientation.orientationAt x
  have hvol : sphereVolumeContinuousForm o x = ox.volumeFormL :=
    TauCeti.riemannianVolumeForm_def o.sphereOrientation x
  have hn : n + 0 = finrank ℝ (TangentSpace (𝓡 n) x) := (Nat.add_zero n).trans hf.out.symm
  rw [hvol, ← fiberEuclidNorm_formHodgeStar ox hn, ox.formHodgeStar_volumeFormL hn]
  let b : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) x) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)).reindex (finCongr hf.out)
  have hcard : Fintype.card (powersetCard (Fin n) 0) = 1 := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.choose_zero_right]
  rw [fiberEuclidNorm_def, TauCeti.alternatingFormInner_eq_sum b]; simp

/-- The Banach norm of `sphereVolumeContinuousForm o` on `Sⁿ` equals `1`. -/
@[simp] theorem norm_sphereVolumeContinuousForm [FiniteDimensional ℝ E] :
    ‖sphereVolumeContinuousForm o‖ = 1 := by
  have _ : Nontrivial E :=
    Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ E = n + 1)
  obtain ⟨x₀, hx₀⟩ := NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1) |>.2 zero_le_one
  refine le_antisymm ((ContinuousForm.norm_le_iff zero_le_one).mpr fun x ↦ ?_) ?_
  · rw [fiberEuclidNorm_sphereVolumeContinuousForm]
  · simpa only [fiberEuclidNorm_sphereVolumeContinuousForm] using
      ContinuousForm.fiberEuclidNorm_apply_le_norm (sphereVolumeContinuousForm o) ⟨x₀, hx₀⟩

/-- `sphereVolumeContinuousForm o` is non-zero in `ContinuousForm (𝓡 n) (Sⁿ) n`. -/
theorem sphereVolumeContinuousForm_ne_zero [FiniteDimensional ℝ E] :
    sphereVolumeContinuousForm o ≠ 0 := by
  intro h
  have h1 : ‖sphereVolumeContinuousForm o‖ =
      ‖(0 : ContinuousForm (𝓡 n) (Metric.sphere (0 : E) 1) n)‖ := congrArg Norm.norm h
  rw [norm_sphereVolumeContinuousForm, norm_zero] at h1; exact one_ne_zero h1
end Witness
end DifferentialForm
end
