/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import PaperLib.Analysis.PDE.Biharmonic

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.GradientEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.HessianEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.LaplacianLeibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Linear
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Matrix
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Real
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Hilbert Divergence Sobolev Space `H(div; Ω)` in Arbitrary Dimension

Dimension-agnostic construction of the real Hilbert Sobolev space
`H(div; Ω) = {v ∈ L²(Ω; ℝ^d) : div v ∈ L²(Ω)}` on an arbitrary open set
`Ω ⊆ ℝ^d` (`d : ℕ`), directly over `TauCeti.testFunctionLp`,
`TauCeti.gradientTestFunctionLp`, `TauCeti.W1p`, and `TauCeti.PDE.SobolevH1Vec`:

1. **Ambient `L²` jet space and closed subspace `H(div; Ω)`**:
   `PaperLib.PDE.HDivAmbient`, `PaperLib.PDE.divTestFunctional`,
   `PaperLib.PDE.hdivSubmodule`, `PaperLib.PDE.HDiv`, closedness
   (`PaperLib.PDE.isClosed_hdivSubmodule`), and Hilbert completeness.
2. **Projections, Hilbert norm identity, injectivity, and constructors**:
   `PaperLib.PDE.HDiv.valueL`, `PaperLib.PDE.HDiv.value`,
   `PaperLib.PDE.HDiv.divL`, `PaperLib.PDE.HDiv.div`,
   `PaperLib.PDE.norm_sq_hdiv_eq`, `PaperLib.PDE.inner_hdiv_eq`,
   `PaperLib.PDE.HDiv.ext`, `PaperLib.PDE.HDiv.ext_value`,
   `PaperLib.PDE.HDiv.valueL_injective`, `PaperLib.PDE.HDiv.mk`, and
   `PaperLib.PDE.HDiv.integral_inner_gradient_eq_neg_integral_mul_div`.
3. **Smooth, constant, and `H¹(Ω; ℝ^d)` bridges**:
   `PaperLib.PDE.HDiv.ofContDiffOn`, `PaperLib.PDE.HDiv.const`, and
   `PaperLib.PDE.sobolevH1VecToHDivL`.
4. **Non-vacuity and sharpness witnesses**:
   `PaperLib.PDE.nontrivial_hdiv`, `PaperLib.PDE.not_div_const_one_of_zero`, and
   `PaperLib.PDE.not_div_lp_const_one_of_zero`.

## Main declarations

* `PaperLib.PDE.HDivAmbient`, `PaperLib.PDE.divTestFunctional`,
  `PaperLib.PDE.hdivSubmodule`, `PaperLib.PDE.HDiv`,
  `PaperLib.PDE.isClosed_hdivSubmodule`, `PaperLib.PDE.completeSpace_hdivSubmodule`.
* `PaperLib.PDE.HDiv.valueL`, `PaperLib.PDE.HDiv.value`,
  `PaperLib.PDE.HDiv.divL`, `PaperLib.PDE.HDiv.div`,
  `PaperLib.PDE.norm_sq_hdiv_eq`, `PaperLib.PDE.inner_hdiv_eq`,
  `PaperLib.PDE.HDiv.ext`, `PaperLib.PDE.HDiv.ext_value`,
  `PaperLib.PDE.HDiv.valueL_injective`, `PaperLib.PDE.HDiv.mk`,
  `PaperLib.PDE.HDiv.integral_inner_gradient_eq_neg_integral_mul_div`.
* `PaperLib.PDE.HDiv.ofContDiffOn`, `PaperLib.PDE.HDiv.const`,
  `PaperLib.PDE.sobolevH1VecToHDivL`.
* `PaperLib.PDE.nontrivial_hdiv`, `PaperLib.PDE.not_div_const_one_of_zero`,
  `PaperLib.PDE.not_div_lp_const_one_of_zero`.

## References

* V. Girault and P.-A. Raviart, *Finite Element Methods for Navier-Stokes Equations*,
  Springer, 1986. DOI: `10.1007/978-3-642-61623-5`.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, 2011. DOI: `10.1007/978-0-387-70914-7`.
* Tameem Almani, Kundan Kumar, *Fixed stress splitting approach for contact problems in a porous
  medium*, arXiv:2407.13459 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.PDE

open PaperLib.Analysis.PDE

open MeasureTheory Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace

/-! ### Section 1: Ambient `L²` Jet Space and Closed `H(div; Ω)` Submodule -/

section SpaceDef

variable {d : ℕ}

/-- Ambient `L²` jet space `L²(Ω; ℝ^d) × L²(Ω; ℝ)` with the Hilbert `ℓ²` product
norm `‖(v, g)‖² = ‖v‖² + ‖g‖²`. -/
abbrev HDivAmbient (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  WithLp 2
    (Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ×
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))

variable {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Distributional divergence functional on `HDivAmbient Ω` paired against a
test function `φ ∈ C_c^∞(Ω)`:
`P ↦ ⟪∇φ, P.fst⟫_{L²} + ⟪φ, P.snd⟫_{L²}`. -/
def divTestFunctional (φ : 𝓓(Ω, ℝ)) : HDivAmbient Ω →L[ℝ] ℝ :=
  (innerSL ℝ (gradientTestFunctionLp (mu := volume) (Omega := Ω) 2 φ)).comp
      (WithLp.fstL 2 ℝ _ _) +
    (innerSL ℝ (testFunctionLp (mu := volume) (Omega := Ω) 2 φ)).comp
      (WithLp.sndL 2 ℝ _ _)

/-- Definitional unfolding of `PaperLib.PDE.divTestFunctional`. -/
theorem divTestFunctional_def (φ : 𝓓(Ω, ℝ)) :
    divTestFunctional φ =
      (innerSL ℝ (gradientTestFunctionLp (mu := volume) (Omega := Ω) 2 φ)).comp
          (WithLp.fstL 2 ℝ _ _) +
        (innerSL ℝ (testFunctionLp (mu := volume) (Omega := Ω) 2 φ)).comp
          (WithLp.sndL 2 ℝ _ _) := by rfl

@[simp, grind =]
theorem divTestFunctional_apply (φ : 𝓓(Ω, ℝ)) (P : HDivAmbient Ω) :
    divTestFunctional φ P =
      ⟪gradientTestFunctionLp (mu := volume) (Omega := Ω) 2 φ, P.fst⟫_ℝ +
        ⟪testFunctionLp (mu := volume) (Omega := Ω) 2 φ, P.snd⟫_ℝ := by rfl

private lemma inner_gradientTestFunctionLp_eq_setIntegral (φ : 𝓓(Ω, ℝ))
    (v : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪gradientTestFunctionLp (mu := volume) (Omega := Ω) 2 φ, v⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, v x⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ] with x hx
  rw [hx, real_inner_comm]

private lemma inner_testFunctionLp_eq_setIntegral (φ : 𝓓(Ω, ℝ))
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪testFunctionLp (mu := volume) (Omega := Ω) 2 φ, g⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ] with x hx
  simp [hx, RCLike.inner_apply, mul_comm]

/-- The closed divergence-graph submodule `H(div; Ω)` inside `HDivAmbient Ω`, cut out
as the intersection of the kernels of `divTestFunctional φ` over all `φ ∈ C_c^∞(Ω)`. -/
def hdivSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Submodule ℝ (HDivAmbient Ω) :=
  ⨅ φ : 𝓓(Ω, ℝ), LinearMap.ker (divTestFunctional φ).toLinearMap

/-- Definitional unfolding of `PaperLib.PDE.hdivSubmodule`. -/
theorem hdivSubmodule_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    hdivSubmodule Ω = ⨅ φ : 𝓓(Ω, ℝ), LinearMap.ker (divTestFunctional φ).toLinearMap := by rfl

@[grind =]
theorem mem_hdivSubmodule_iff (P : HDivAmbient Ω) :
    P ∈ hdivSubmodule Ω ↔ ∀ φ : 𝓓(Ω, ℝ), divTestFunctional φ P = 0 := by
  simp [hdivSubmodule_def]

/-- Integral integration-by-parts characterization of membership in `hdivSubmodule Ω`. -/
theorem mem_hdivSubmodule_iff_integral (P : HDivAmbient Ω) :
    P ∈ hdivSubmodule Ω ↔
      ∀ φ : 𝓓(Ω, ℝ),
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, P.fst x⟫_ℝ =
          -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * P.snd x := by
  rw [mem_hdivSubmodule_iff]
  refine forall_congr' fun φ ↦ ?_
  rw [divTestFunctional_apply, inner_gradientTestFunctionLp_eq_setIntegral,
    inner_testFunctionLp_eq_setIntegral, add_eq_zero_iff_eq_neg]

/-- The Hilbert divergence Sobolev space `H(div; Ω)` on an open domain `Ω ⊆ ℝ^d`, wrapping
the closed subspace `hdivSubmodule Ω` of `HDivAmbient Ω`. -/
@[ext]
structure HDiv (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type _ where
  /-- Construct an `HDiv Ω` element from an element of `hdivSubmodule Ω`. -/
  ofSubmodule ::
  /-- Underlying element of the closed divergence subspace `hdivSubmodule Ω`. -/
  toSubmodule : hdivSubmodule Ω

/-- `hdivSubmodule Ω` is norm-closed in `HDivAmbient Ω`. -/
theorem isClosed_hdivSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    IsClosed (hdivSubmodule Ω : Set (HDivAmbient Ω)) := by
  have hset : (hdivSubmodule Ω : Set (HDivAmbient Ω)) =
      ⋂ φ : 𝓓(Ω, ℝ), (LinearMap.ker (divTestFunctional φ).toLinearMap : Set (HDivAmbient Ω)) := by
    ext P; simp [mem_hdivSubmodule_iff]
  exact hset ▸ isClosed_iInter fun φ ↦ (divTestFunctional φ).isClosed_ker

/-- `HDiv.toSubmodule` is injective. -/
theorem HDiv.toSubmodule_injective (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Function.Injective (HDiv.toSubmodule (Ω := Ω)) :=
  fun _ _ h ↦ HDiv.ext h

instance instCoeOutHDivAmbient (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    CoeOut (HDiv Ω) (HDivAmbient Ω) :=
  ⟨fun z ↦ z.toSubmodule.val⟩

instance instZeroHDiv (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Zero (HDiv Ω) := ⟨⟨0⟩⟩

instance instAddHDiv (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Add (HDiv Ω) :=
  ⟨fun x y ↦ ⟨x.toSubmodule + y.toSubmodule⟩⟩

instance instNegHDiv (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Neg (HDiv Ω) :=
  ⟨fun x ↦ ⟨-x.toSubmodule⟩⟩

instance instSubHDiv (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Sub (HDiv Ω) :=
  ⟨fun x y ↦ ⟨x.toSubmodule - y.toSubmodule⟩⟩

instance instSMulNatHDiv (Ω : Opens (EuclideanSpace ℝ (Fin d))) : SMul ℕ (HDiv Ω) :=
  ⟨fun n x ↦ ⟨n • x.toSubmodule⟩⟩

instance instSMulIntHDiv (Ω : Opens (EuclideanSpace ℝ (Fin d))) : SMul ℤ (HDiv Ω) :=
  ⟨fun n x ↦ ⟨n • x.toSubmodule⟩⟩

instance instSMulRealHDiv (Ω : Opens (EuclideanSpace ℝ (Fin d))) : SMul ℝ (HDiv Ω) :=
  ⟨fun c x ↦ ⟨c • x.toSubmodule⟩⟩

noncomputable instance instAddCommGroupHDiv (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    AddCommGroup (HDiv Ω) :=
  (HDiv.toSubmodule_injective Ω).addCommGroup HDiv.toSubmodule rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instModuleRealHDiv (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Module ℝ (HDiv Ω) :=
  (HDiv.toSubmodule_injective Ω).module ℝ
    { toFun := HDiv.toSubmodule, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

noncomputable instance instNormHDiv (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Norm (HDiv Ω) :=
  ⟨fun z ↦ ‖z.toSubmodule‖⟩

noncomputable instance instDistHDiv (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Dist (HDiv Ω) :=
  ⟨fun x y ↦ dist x.toSubmodule y.toSubmodule⟩

noncomputable instance instNormedAddCommGroupHDiv (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    NormedAddCommGroup (HDiv Ω) :=
  { MetricSpace.induced HDiv.toSubmodule (HDiv.toSubmodule_injective Ω) inferInstance with
    dist_eq := fun x y ↦ dist_eq_norm_neg_add x.toSubmodule y.toSubmodule }

noncomputable instance instInnerRealHDiv (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Inner ℝ (HDiv Ω) :=
  ⟨fun x y ↦ ⟪x.toSubmodule, y.toSubmodule⟫_ℝ⟩

noncomputable instance instInnerProductSpaceHDiv (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    InnerProductSpace ℝ (HDiv Ω) :=
  { norm_smul_le := fun c x ↦ by
      change ‖c • x.toSubmodule‖ ≤ ‖c‖ * ‖x.toSubmodule‖
      exact norm_smul_le c x.toSubmodule
    norm_sq_eq_re_inner := fun x ↦ by
      change ‖x.toSubmodule‖ ^ 2 = RCLike.re ⟪x.toSubmodule, x.toSubmodule⟫_ℝ
      exact InnerProductSpace.norm_sq_eq_re_inner x.toSubmodule
    conj_inner_symm := fun x y ↦ by
      change starRingEnd ℝ ⟪y.toSubmodule, x.toSubmodule⟫_ℝ = ⟪x.toSubmodule, y.toSubmodule⟫_ℝ
      exact InnerProductSpace.conj_inner_symm x.toSubmodule y.toSubmodule
    add_left := fun x y z ↦ by
      change ⟪x.toSubmodule + y.toSubmodule, z.toSubmodule⟫_ℝ =
        ⟪x.toSubmodule, z.toSubmodule⟫_ℝ + ⟪y.toSubmodule, z.toSubmodule⟫_ℝ
      exact InnerProductSpace.add_left x.toSubmodule y.toSubmodule z.toSubmodule
    smul_left := fun x y c ↦ by
      change ⟪c • x.toSubmodule, y.toSubmodule⟫_ℝ =
        starRingEnd ℝ c * ⟪x.toSubmodule, y.toSubmodule⟫_ℝ
      exact InnerProductSpace.smul_left x.toSubmodule y.toSubmodule c }

/-- Canonical linear isometry equivalence `H(div; Ω) ≃ₗᵢ[ℝ] hdivSubmodule Ω`. -/
def HDiv.toSubmoduleLI {Ω : Opens (EuclideanSpace ℝ (Fin d))} : HDiv Ω ≃ₗᵢ[ℝ] hdivSubmodule Ω :=
  { toFun := HDiv.toSubmodule
    invFun := HDiv.ofSubmodule
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    norm_map' := fun _ ↦ rfl }

/-- `H(div; Ω)` is a complete real Hilbert space as a closed subspace of `HDivAmbient Ω`. -/
instance completeSpace_hdivSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    CompleteSpace (HDiv Ω) := by
  have : CompleteSpace (hdivSubmodule Ω) := (isClosed_hdivSubmodule Ω).completeSpace_coe
  exact (HDiv.toSubmoduleLI (Ω := Ω)).toIsometryEquiv.completeSpace

end SpaceDef

/-! ### Section 2: Projections, Norm Identity, Injectivity, and Constructors -/

section ProjectionsAndAPI

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Continuous linear value projection `H(div; Ω) →L[ℝ] L²(Ω; ℝ^d)`. -/
def HDiv.valueL :
    HDiv Ω →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (WithLp.fstL 2 ℝ _ _).comp ((hdivSubmodule Ω).subtypeL.comp
    HDiv.toSubmoduleLI.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Underlying `L²(Ω; ℝ^d)` vector field of an element of `H(div; Ω)`. -/
def HDiv.value (z : HDiv Ω) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  HDiv.valueL z

@[simp, grind =]
theorem HDiv.valueL_apply (z : HDiv Ω) : HDiv.valueL z = HDiv.value z := by rfl

/-- Continuous linear weak-divergence projection `H(div; Ω) →L[ℝ] L²(Ω; ℝ)`. -/
def HDiv.divL :
    HDiv Ω →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (WithLp.sndL 2 ℝ _ _).comp ((hdivSubmodule Ω).subtypeL.comp
    HDiv.toSubmoduleLI.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Weak `L²(Ω)` divergence of an element of `H(div; Ω)`. -/
def HDiv.div (z : HDiv Ω) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  HDiv.divL z

@[simp, grind =]
theorem HDiv.divL_apply (z : HDiv Ω) : HDiv.divL z = HDiv.div z := by rfl

/-- The value projection agrees with the first component of the underlying ambient jet. -/
theorem HDiv.value_coe (z : HDiv Ω) : HDiv.value z = (z : HDivAmbient Ω).fst := by rfl

/-- The weak divergence agrees with the second component of the underlying ambient jet. -/
theorem HDiv.div_coe (z : HDiv Ω) : HDiv.div z = (z : HDivAmbient Ω).snd := by rfl

@[simp]
theorem HDiv.value_zero : HDiv.value (0 : HDiv Ω) = 0 := by
  rw [← HDiv.valueL_apply, map_zero]

@[simp]
theorem HDiv.value_add (z₁ z₂ : HDiv Ω) :
    HDiv.value (z₁ + z₂) = HDiv.value z₁ + HDiv.value z₂ := by
  simp only [← HDiv.valueL_apply, map_add]

@[simp]
theorem HDiv.value_neg (z : HDiv Ω) : HDiv.value (-z) = -HDiv.value z := by
  simp only [← HDiv.valueL_apply, map_neg]

@[simp]
theorem HDiv.value_sub (z₁ z₂ : HDiv Ω) :
    HDiv.value (z₁ - z₂) = HDiv.value z₁ - HDiv.value z₂ := by
  simp only [← HDiv.valueL_apply, map_sub]

@[simp]
theorem HDiv.value_smul (c : ℝ) (z : HDiv Ω) :
    HDiv.value (c • z) = c • HDiv.value z := by
  simp only [← HDiv.valueL_apply, map_smul]

@[simp]
theorem HDiv.div_zero : HDiv.div (0 : HDiv Ω) = 0 := by
  rw [← HDiv.divL_apply, map_zero]

@[simp]
theorem HDiv.div_add (z₁ z₂ : HDiv Ω) :
    HDiv.div (z₁ + z₂) = HDiv.div z₁ + HDiv.div z₂ := by
  simp only [← HDiv.divL_apply, map_add]

@[simp]
theorem HDiv.div_neg (z : HDiv Ω) : HDiv.div (-z) = -HDiv.div z := by
  simp only [← HDiv.divL_apply, map_neg]

@[simp]
theorem HDiv.div_sub (z₁ z₂ : HDiv Ω) :
    HDiv.div (z₁ - z₂) = HDiv.div z₁ - HDiv.div z₂ := by
  simp only [← HDiv.divL_apply, map_sub]

@[simp]
theorem HDiv.div_smul (c : ℝ) (z : HDiv Ω) :
    HDiv.div (c • z) = c • HDiv.div z := by
  simp only [← HDiv.divL_apply, map_smul]

/-- Orthogonal Hilbert graph norm identity `‖z‖² = ‖HDiv.value z‖² + ‖HDiv.div z‖²`. -/
theorem norm_sq_hdiv_eq (z : HDiv Ω) :
    ‖z‖ ^ 2 = ‖HDiv.value z‖ ^ 2 + ‖HDiv.div z‖ ^ 2 := by
  rw [HDiv.value_coe, HDiv.div_coe]
  exact WithLp.prod_norm_sq_eq_of_L2 z.toSubmodule.val

/-- The `L²` norm of `HDiv.value z` is bounded by the `H(div)` graph norm `‖z‖`. -/
theorem HDiv.norm_value_le (z : HDiv Ω) : ‖HDiv.value z‖ ≤ ‖z‖ :=
  le_of_sq_le_sq (by rw [norm_sq_hdiv_eq]; linarith [sq_nonneg ‖HDiv.div z‖]) (norm_nonneg z)

/-- The `L²` norm of `HDiv.div z` is bounded by the `H(div)` graph norm `‖z‖`. -/
theorem HDiv.norm_div_le (z : HDiv Ω) : ‖HDiv.div z‖ ≤ ‖z‖ :=
  le_of_sq_le_sq (by rw [norm_sq_hdiv_eq]; linarith [sq_nonneg ‖HDiv.value z‖]) (norm_nonneg z)

/-- Inner product decomposition in `H(div; Ω)`:
`⟪z₁, z₂⟫ = ⟪HDiv.value z₁, HDiv.value z₂⟫ + ⟪HDiv.div z₁, HDiv.div z₂⟫`. -/
theorem inner_hdiv_eq (z₁ z₂ : HDiv Ω) :
    ⟪z₁, z₂⟫_ℝ = ⟪HDiv.value z₁, HDiv.value z₂⟫_ℝ + ⟪HDiv.div z₁, HDiv.div z₂⟫_ℝ := by
  rw [HDiv.value_coe, HDiv.value_coe, HDiv.div_coe, HDiv.div_coe]; rfl

/-- Weak-divergence test-function identity `⟪∇φ, HDiv.value z⟫ + ⟪φ, HDiv.div z⟫ = 0` for
`φ ∈ C_c^∞(Ω)`. -/
theorem HDiv.inner_gradientTestFunction_add_inner_testFunction_eq_zero (z : HDiv Ω)
    (φ : 𝓓(Ω, ℝ)) :
    ⟪gradientTestFunctionLp (mu := volume) (Omega := Ω) 2 φ, HDiv.value z⟫_ℝ +
      ⟪testFunctionLp (mu := volume) (Omega := Ω) 2 φ, HDiv.div z⟫_ℝ = 0 := by
  have hdiv : divTestFunctional φ z.toSubmodule.val = 0 :=
    (mem_hdivSubmodule_iff z.toSubmodule.val).mp z.toSubmodule.property φ
  rwa [divTestFunctional_apply, ← HDiv.value_coe, ← HDiv.div_coe] at hdiv

/-- Distributional integration-by-parts identity for any `z ∈ H(div; Ω)` against `φ ∈ C_c^∞(Ω)`. -/
theorem HDiv.integral_inner_gradient_eq_neg_integral_mul_div (z : HDiv Ω) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, HDiv.value z x⟫_ℝ =
      -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * HDiv.div z x := by
  rw [HDiv.value_coe, HDiv.div_coe]
  exact (mem_hdivSubmodule_iff_integral z.toSubmodule.val).mp z.toSubmodule.property φ

/-- Extensionality for `HDiv Ω` via both value and weak-divergence components. -/
@[ext]
theorem HDiv.ext_components {z₁ z₂ : HDiv Ω}
    (hval : HDiv.value z₁ = HDiv.value z₂) (hdiv : HDiv.div z₁ = HDiv.div z₂) : z₁ = z₂ := by
  rw [HDiv.value_coe, HDiv.value_coe] at hval
  rw [HDiv.div_coe, HDiv.div_coe] at hdiv
  apply HDiv.ext; apply Subtype.ext
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
  exact Prod.ext hval hdiv

/-- Weak-divergence uniqueness: two elements of `H(div; Ω)` with equal `L²` vector
fields are equal in `H(div; Ω)`. -/
@[ext]
theorem HDiv.ext_value {z₁ z₂ : HDiv Ω} (hval : HDiv.value z₁ = HDiv.value z₂) : z₁ = z₂ := by
  refine HDiv.ext_components hval ?_
  rw [← sub_eq_zero]
  apply Lp.ext
  have hdiff : HDiv.div (z₁ - z₂) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
    have htest : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ),
        ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) →
          ∫ x, g x • (HDiv.div (z₁ - z₂) : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
      intro g hg hgc hgs
      let φ : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩
      have hibp := HDiv.integral_inner_gradient_eq_neg_integral_mul_div (z₁ - z₂) φ
      have hval0 : HDiv.value (z₁ - z₂) = 0 := by simp [hval]
      have hlhs : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, HDiv.value (z₁ - z₂) x⟫_ℝ = 0 := by
        refine integral_eq_zero_of_ae ?_
        have h0ae : (HDiv.value (z₁ - z₂) :
            EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
            volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
          rw [hval0]
          exact Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        filter_upwards [h0ae] with x hx
        rw [hx, Pi.zero_apply, inner_zero_right]; rfl
      rw [hlhs, eq_comm, neg_eq_zero] at hibp
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set _)) fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hc ↦ hx (hgs hc)]]
      simp_rw [smul_eq_mul]
      exact hibp
    have hzero := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (Lp.locallyIntegrableOn _ one_le_two) htest
    rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
    filter_upwards [hzero] with x hx hxΩ
    exact hx hxΩ
  simpa only [HDiv.div_sub] using
    hdiff.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).symm

/-- The value projection `HDiv.valueL : H(div; Ω) →L[ℝ] L²(Ω; ℝ^d)` is injective. -/
theorem HDiv.valueL_injective : Function.Injective (HDiv.valueL (Ω := Ω)) :=
  fun _ _ h ↦ HDiv.ext_value h

/-- Construct an element of `H(div; Ω)` from an `L²` vector field `v`, an `L²` scalar
divergence candidate `g`, and the distributional divergence identity against all test functions. -/
def HDiv.mk
    (v : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (h : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, v x⟫_ℝ =
        -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * g x) :
    HDiv Ω :=
  ⟨⟨WithLp.toLp 2 (v, g), (mem_hdivSubmodule_iff_integral _).mpr h⟩⟩

@[simp]
theorem HDiv.value_mk
    (v : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (h : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, v x⟫_ℝ =
        -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * g x) :
    HDiv.value (HDiv.mk v g h) = v := by rfl

@[simp]
theorem HDiv.div_mk
    (v : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (h : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, v x⟫_ℝ =
        -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * g x) :
    HDiv.div (HDiv.mk v g h) = g := by rfl

end ProjectionsAndAPI

/-! ### Section 3: `C¹`, Constant, and `H¹(Ω; ℝ^d)` Bridges -/

section Bridges

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Embed a `C¹` vector field `v` on an open superset `U ⊇ Ω` whose value and classical
divergence `spatialDiv v` lie in `L²(Ω)` into `H(div; Ω)`. -/
def HDiv.ofContDiffOn {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hΩU : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ U)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hv : ContDiffOn ℝ 1 v U)
    (hvL2 : MemLp v 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hdivL2 : MemLp (spatialDiv v) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    HDiv Ω :=
  HDiv.mk (hvL2.toLp v) (hdivL2.toLp (spatialDiv v)) fun φ ↦ by
    have hvΩ : ContDiffOn ℝ 1 v (Ω : Set (EuclideanSpace ℝ (Fin d))) := hv.mono hΩU
    have hD : ContinuousOn (fderiv ℝ v) (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      hvΩ.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl
    have hweak : HasWeakFDerivOn volume Ω v (fderiv ℝ v) :=
      hasWeakFDerivOn_of_differentiableOn (hD.locallyIntegrableOn Ω.isOpen.measurableSet)
        fun x hx ↦ (hv.differentiableOn one_ne_zero x (hΩU hx)).differentiableAt
          (hU.mem_nhds (hΩU hx))
    have hibp := hweak.integral_inner_gradient_eq_neg_integral_smul_trace φ
    have hlhs_supp : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, v x⟫_ℝ =
        ∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, v x⟫_ℝ := by
      have hsub : tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ (Ω : Set _) := φ.tsupport_subset
      simpa only [real_inner_comm] using
        TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient (μ := volume) φ v hsub
    have hlhs_ae : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, (hvL2.toLp v) x⟫_ℝ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, v x⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [hvL2.coeFn_toLp] with x hx
      rw [hx]
    have hrhs_ae : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (hdivL2.toLp (spatialDiv v)) x =
        ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ v x : _ →ₗ[ℝ] _) := by
      have hset : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (hdivL2.toLp (spatialDiv v)) x =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
              LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ v x : _ →ₗ[ℝ] _) := by
        refine setIntegral_congr_ae₀ Ω.isOpen.measurableSet.nullMeasurableSet ?_
        have hae : ∀ᵐ x ∂volume, x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) →
            (hdivL2.toLp (spatialDiv v)) x = spatialDiv v x :=
          (ae_restrict_iff' Ω.isOpen.measurableSet).mp hdivL2.coeFn_toLp
        filter_upwards [hae] with x hx hxΩ
        have hdiff : DifferentiableAt ℝ v x :=
          (hv.differentiableOn one_ne_zero x (hΩU hxΩ)).differentiableAt (hU.mem_nhds (hΩU hxΩ))
        rw [hx hxΩ, smul_eq_mul, spatialDiv_eq_trace_fderiv hdiff]
      rw [hset, setIntegral_smul_eq_integral_smul]
    rw [hlhs_ae, hlhs_supp, hrhs_ae]
    exact hibp

/-- Almost everywhere on `Ω`, the value of `HDiv.ofContDiffOn` agrees with `v`. -/
theorem HDiv.value_ofContDiffOn_ae {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hΩU : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ U)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hv : ContDiffOn ℝ 1 v U)
    (hvL2 : MemLp v 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hdivL2 : MemLp (spatialDiv v) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    HDiv.value (HDiv.ofContDiffOn hU hΩU hv hvL2 hdivL2) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] v := by
  rw [HDiv.ofContDiffOn, HDiv.value_mk]
  exact hvL2.coeFn_toLp

/-- Almost everywhere on `Ω`, the weak divergence of `HDiv.ofContDiffOn` agrees with
`spatialDiv v`. -/
theorem HDiv.div_ofContDiffOn_ae {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hΩU : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ U)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hv : ContDiffOn ℝ 1 v U)
    (hvL2 : MemLp v 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hdivL2 : MemLp (spatialDiv v) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    HDiv.div (HDiv.ofContDiffOn hU hΩU hv hvL2 hdivL2) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] spatialDiv v := by
  rw [HDiv.ofContDiffOn, HDiv.div_mk]
  exact hdivL2.coeFn_toLp

/-- Constant vector field `v ∈ ℝ^d` as an element of `H(div; Ω)` with zero weak divergence
on any domain `Ω` of finite Lebesgue measure. -/
def HDiv.const (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (v : EuclideanSpace ℝ (Fin d)) : HDiv Ω :=
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using hfin⟩
  HDiv.mk (Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) v) 0 fun φ ↦ by
    have hweak : HasWeakFDerivOn volume Ω (fun _ ↦ v) 0 :=
      hasWeakFDerivOn_iff.mpr fun w ↦ hasWeakLineDerivOn_const v
    have hibp : ∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, v⟫_ℝ = 0 := by
      have h1 := hweak.integral_inner_gradient_eq_neg_integral_smul_trace φ
      simpa only [Pi.zero_apply, ContinuousLinearMap.toLinearMap_zero, map_zero, smul_zero,
        integral_zero, neg_zero] using h1
    have hsupp : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, v⟫_ℝ =
        ∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, v⟫_ℝ := by
      simpa only [real_inner_comm] using
        TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient (μ := volume) φ
          (fun _ ↦ v) φ.tsupport_subset
    have hlhs : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x,
          (Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) v) x⟫_ℝ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, v⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) v]
        with x hx
      rw [hx, Function.const_apply]
    have hrhs : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
          (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) x = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
        with x hx
      rw [hx, Pi.zero_apply, mul_zero]
    rw [hlhs, hsupp, hibp, hrhs, neg_zero]

@[simp]
theorem HDiv.value_const (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (v : EuclideanSpace ℝ (Fin d)) :
    HDiv.value (HDiv.const hfin v) =
      have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
        ⟨by simpa using hfin⟩
      Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) v := by rfl

@[simp]
theorem HDiv.div_const (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (v : EuclideanSpace ℝ (Fin d)) : HDiv.div (HDiv.const hfin v) = 0 := by rfl

/-- Almost everywhere on `Ω`, the value component of `HDiv.const hfin v` equals `v`. -/
theorem HDiv.value_const_ae (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (v : EuclideanSpace ℝ (Fin d)) :
    HDiv.value (HDiv.const hfin v) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun _ ↦ v := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using hfin⟩
  rw [HDiv.value_const]
  exact Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) v

/-- The squared `H(div; Ω)` norm of a constant field `v` equals `‖v‖² * volume(Ω)`. -/
theorem norm_sq_hdiv_const (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖HDiv.const hfin v‖ ^ 2 =
      ‖v‖ ^ 2 * (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using hfin⟩
  rw [norm_sq_hdiv_eq, HDiv.div_const, norm_zero, zero_pow two_ne_zero, add_zero,
    ← Lp.integral_norm_sq_eq_norm_sq]
  have hae : (fun x ↦ ‖HDiv.value (HDiv.const hfin v) x‖ ^ 2) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ ‖v‖ ^ 2 := by
    filter_upwards [HDiv.value_const_ae hfin v] with x hx
    rw [hx]
  rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]

private def singleBasisCLM (i : Fin d) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))

private def sobolevH1VecValueEuclidL :
    SobolevH1Vec Ω →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ∑ i : Fin d,
    ((singleBasisCLM i).compLpL 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).comp
      (W1p.value.comp (PiLp.proj 2 (fun _ : Fin d ↦ W1p volume Ω 2) i))

private lemma sobolevH1VecValueEuclidL_apply_ae (u : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i : Fin d, sobolevH1VecValueEuclidL u x i = W1p.value (u i) x := by
  have hsum : sobolevH1VecValueEuclidL u =
      ∑ i : Fin d,
        (singleBasisCLM i).compLpL 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
          (W1p.value (u i)) := by
    simp [sobolevH1VecValueEuclidL]
  have hae_sum : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevH1VecValueEuclidL u x =
        ∑ i : Fin d, W1p.value (u i) x • EuclideanSpace.single i (1 : ℝ) := by
    rw [hsum]
    have hcomp : ∀ i : Fin d,
        (((singleBasisCLM i).compLpL 2
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
            (W1p.value (u i)) :
            Lp (EuclideanSpace ℝ (Fin d)) 2 _) :
            EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          fun x ↦ W1p.value (u i) x • EuclideanSpace.single i (1 : ℝ) := fun i ↦ by
      filter_upwards [(singleBasisCLM i).coeFn_compLpL (W1p.value (u i))] with x hx
      simpa [singleBasisCLM] using hx
    have hfinset : ∀ s : Finset (Fin d),
        ((∑ i ∈ s, (singleBasisCLM i).compLpL 2
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (W1p.value (u i)) :
            Lp (EuclideanSpace ℝ (Fin d)) 2 _) :
            EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          fun x ↦ ∑ i ∈ s, W1p.value (u i) x • EuclideanSpace.single i (1 : ℝ) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx
        simpa using hx
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add ((singleBasisCLM a).compLpL 2 _ (W1p.value (u a)))
            (∑ i ∈ s, (singleBasisCLM i).compLpL 2 _ (W1p.value (u i))),
          hcomp a, ih] with x hx1 hx2 hx3
        rw [hx1, Pi.add_apply, hx2, hx3, Finset.sum_insert ha]
    exact hfinset Finset.univ
  filter_upwards [hae_sum] with x hx i
  rw [hx]
  simp [Pi.single_apply]

private lemma sobolevH1VecToHDiv_mem (u : SobolevH1Vec Ω) :
    WithLp.toLp 2 (sobolevH1VecValueEuclidL u, sobolevDivL u) ∈ hdivSubmodule Ω := by
  rw [mem_hdivSubmodule_iff]
  intro φ
  rw [divTestFunctional_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    inner_gradientTestFunctionLp_eq_setIntegral, inner_testFunctionLp_eq_setIntegral]
  change (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, sobolevH1VecValueEuclidL u x⟫_ℝ) +
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * sobolevDivL u x) = 0
  have hval_ae := sobolevH1VecValueEuclidL_apply_ae u
  have hdiv_ae : (sobolevDivL u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ∑ i : Fin d, w1pPartialDerivL i (u i) x := by
    rw [sobolevDivL_apply]
    have hfin : ∀ s : Finset (Fin d),
        ((∑ i ∈ s, w1pPartialDerivL i (u i) :
            Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
            EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          fun x ↦ ∑ i ∈ s, w1pPartialDerivL i (u i) x := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℝ 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx
        simpa using hx
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (w1pPartialDerivL a (u a))
            (∑ i ∈ s, w1pPartialDerivL i (u i)), ih] with x h1 h2
        rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]
    exact hfin Finset.univ
  have hpartial_ae : ∀ i : Fin d,
      (w1pPartialDerivL i (u i) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ ⟪W1p.gradient (u i) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := fun i ↦
    w1pPartialDerivL_apply_ae i (u i)
  have hlhs_eq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, sobolevH1VecValueEuclidL u x⟫_ℝ =
      ∑ i : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1) *
          W1p.value (u i) x := by
    have hcongr : (fun x ↦
        ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, sobolevH1VecValueEuclidL u x⟫_ℝ) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ ∑ i : Fin d,
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1) *
            W1p.value (u i) x := by
      filter_upwards [hval_ae] with x hx
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hld : lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1) =
          ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x i := by
        rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
          ← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
      rw [hx i, hld, mul_comm]
    have hint : ∀ i : Fin d, Integrable
        (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1) *
          W1p.value (u i) x)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun i ↦ by
      have hint0 : Integrable
          (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1) *
            W1p.value (u i) x) volume := by
        simpa only [smul_eq_mul] using integrable_lineDeriv_smul_of_locallyIntegrableOn
          (Lp.locallyIntegrableOn (W1p.value (u i)) one_le_two) φ (EuclideanSpace.single i (1 : ℝ))
      exact hint0.restrict
    rw [integral_congr_ae hcongr, integral_finsetSum Finset.univ fun i _ ↦ hint i]
  have hrhs_eq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * sobolevDivL u x =
      ∑ i : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
          ⟪W1p.gradient (u i) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
    have hcongr : (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * sobolevDivL u x) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ ∑ i : Fin d, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
          ⟪W1p.gradient (u i) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
      filter_upwards [hdiv_ae, ae_all_iff.2 hpartial_ae] with x h1 h2
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [h2 i]
    have hint : ∀ i : Fin d, Integrable
        (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
          ⟪W1p.gradient (u i) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun i ↦ by
      have hloc := ((W1p.hasWeakFDerivOn (u i)).hasWeakLineDerivOn
        (EuclideanSpace.single i (1 : ℝ))).locallyIntegrableOn_deriv
      convert (φ.integrable_smul hloc).restrict using 2 with x
      simp [innerSL_apply_apply, real_inner_comm, smul_eq_mul]
    rw [integral_congr_ae hcongr, integral_finsetSum Finset.univ fun i _ ↦ hint i]
  have hibp_sum : ∀ i : Fin d,
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1) *
            W1p.value (u i) x) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
            ⟪W1p.gradient (u i) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) = 0 := fun i ↦ by
    have hline := ((W1p.hasWeakFDerivOn (u i)).hasWeakLineDerivOn
      (EuclideanSpace.single i (1 : ℝ))).integral_lineDeriv_smul_eq_neg_integral_smul φ
    simp only [innerSL_apply_apply] at hline
    have hs1 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1) *
          W1p.value (u i) x) =
        ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1) •
          W1p.value (u i) x := by
      simpa only [smul_eq_mul] using
        setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume)
          (w := (W1p.value (u i) : _ → ℝ)) φ (EuclideanSpace.single i (1 : ℝ))
    have hs2 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
          ⟪W1p.gradient (u i) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) =
        ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
          ⟪W1p.gradient (u i) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
      simpa only [smul_eq_mul] using
        setIntegral_smul_eq_integral_smul (μ := volume)
          (w := fun x ↦ ⟪W1p.gradient (u i) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) φ
    rw [hs1, hs2, hline, neg_add_cancel]
  calc (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, sobolevH1VecValueEuclidL u x⟫_ℝ) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * sobolevDivL u x)
      = (∑ i : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1) *
              W1p.value (u i) x) +
          (∑ i : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
              ⟪W1p.gradient (u i) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) := by
        rw [hlhs_eq, hrhs_eq]
    _ = ∑ i : Fin d, ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1) *
              W1p.value (u i) x) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
              ⟪W1p.gradient (u i) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ)) := by
        rw [← Finset.sum_add_distrib]
    _ = 0 := Finset.sum_eq_zero fun i _ ↦ hibp_sum i

/-- Continuous linear embedding `SobolevH1Vec Ω →L[ℝ] HDiv Ω` bridging vector-valued
`H¹(Ω; ℝ^d)` fields into `H(div; Ω)` with `HDiv.divL (sobolevH1VecToHDivL u) = sobolevDivL u`. -/
def sobolevH1VecToHDivL : SobolevH1Vec Ω →L[ℝ] HDiv Ω :=
  HDiv.toSubmoduleLI.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
        (sobolevH1VecValueEuclidL.prod sobolevDivL)).codRestrict
      (hdivSubmodule Ω) sobolevH1VecToHDiv_mem)

/-- Weak divergence of `sobolevH1VecToHDivL u` via `HDiv.divL` equals `sobolevDivL u`. -/
theorem HDiv.divL_sobolevH1VecToHDivL (u : SobolevH1Vec Ω) :
    HDiv.divL (sobolevH1VecToHDivL u) = sobolevDivL u := by rfl

/-- Weak divergence of `sobolevH1VecToHDivL u` equals `sobolevDivL u`. -/
@[simp]
theorem HDiv.div_sobolevH1VecToHDivL (u : SobolevH1Vec Ω) :
    HDiv.div (sobolevH1VecToHDivL u) = sobolevDivL u := by rfl

/-- Almost everywhere on `Ω`, the `i`-th coordinate of `HDiv.value (sobolevH1VecToHDivL u)`
agrees with `W1p.value (u i)`. -/
theorem HDiv.value_sobolevH1VecToHDivL_ae (u : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i : Fin d, HDiv.value (sobolevH1VecToHDivL u) x i = W1p.value (u i) x := by
  have hval : HDiv.value (sobolevH1VecToHDivL u) = sobolevH1VecValueEuclidL u := rfl
  rw [hval]
  exact sobolevH1VecValueEuclidL_apply_ae u

/-- The squared `L²` norm of `HDiv.value (sobolevH1VecToHDivL u)` equals
`‖sobolevH1VecValueL u‖²`. -/
theorem norm_sobolevH1VecToHDivL_value_sq_eq (u : SobolevH1Vec Ω) :
    ‖HDiv.value (sobolevH1VecToHDivL u)‖ ^ 2 = ‖sobolevH1VecValueL u‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq, norm_sobolevH1VecValueL_sq_eq]
  have hint : ∀ i : Fin d, Integrable (fun x ↦ (W1p.value (u i) x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun i ↦ by
    simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp (W1p.value (u i))).norm.integrable_sq
  have hsum : ∑ i : Fin d, ‖W1p.value (u i)‖ ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ∑ i : Fin d, (W1p.value (u i) x) ^ 2 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (W1p.integral_value_sq_eq_norm_value_sq (u i)).symm
  rw [hsum]
  refine integral_congr_ae ?_
  filter_upwards [HDiv.value_sobolevH1VecToHDivL_ae u] with x hx
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hx i, Real.norm_eq_abs, sq_abs]

end Bridges

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- In every positive dimension `d > 0`, `H(div; Ω)` is nontrivial on any nonempty open
domain `Ω ⊆ ℝ^d`, witnessed by embedding a nonzero `W^{1,2}_0(Ω)` bump via
`sobolevH1VecToHDivL`. -/
theorem nontrivial_hdiv {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) : Nontrivial (HDiv Ω) := by
  obtain ⟨w, hw⟩ := W1p0.exists_value_ne_zero (mu := volume) (Omega := Ω) (p := 2) hne
  let i₀ : Fin d := ⟨0, hd⟩
  let u : SobolevH1Vec Ω := WithLp.toLp 2 fun i ↦ if i = i₀ then (w : W1p volume Ω 2) else 0
  refine ⟨⟨sobolevH1VecToHDivL u, 0, fun h0 ↦ hw ?_⟩⟩
  have hval : HDiv.value (sobolevH1VecToHDivL u) = 0 := by rw [h0, HDiv.value_zero]
  apply Lp.ext
  have h0ae : (HDiv.value (sobolevH1VecToHDivL u) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
    rw [hval]
    exact Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
  filter_upwards [HDiv.value_sobolevH1VecToHDivL_ae u, h0ae,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx1 hx2 hx3
  have hui : u i₀ = (w : W1p volume Ω 2) := by simp [u]
  have hxi : HDiv.value (sobolevH1VecToHDivL u) x i₀ = 0 := by rw [hx2]; rfl
  rw [hx1 i₀, hui] at hxi
  exact hxi.trans hx3.symm

/-- On any nonempty open domain `Ω`, the zero vector field in `H(div; Ω)` cannot have weak
divergence equal almost everywhere to `1`. -/
theorem not_div_const_one_of_zero {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ¬ ∃ z : HDiv Ω, HDiv.value z = 0 ∧
      (HDiv.div z : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ (1 : ℝ) := by
  rintro ⟨z, hzval, hzdiv⟩
  have hz0 : z = 0 := HDiv.ext_value (by simpa using hzval)
  have hd0 : (HDiv.div z : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
    rw [hz0, HDiv.div_zero]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
  have h01 : ∀ᵐ _ ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), False := by
    filter_upwards [hd0, hzdiv] with _ hx1 hx2
    exact zero_ne_one (hx1.symm.trans hx2)
  rw [ae_iff] at h01
  simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at h01
  exact (Ω.isOpen.measure_pos volume hne).ne' h01

/-- On any nonempty open domain `Ω` of finite measure, no element of `H(div; Ω)` has value
`0` and weak divergence `Lp.const 2 _ 1`. -/
theorem not_div_lp_const_one_of_zero {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ¬ ∃ z : HDiv Ω, HDiv.value z = 0 ∧
      have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
        ⟨by simpa using hfin⟩
      HDiv.div z = Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ) := by
  rintro ⟨z, hzval, hzdiv⟩
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using hfin⟩
  exact not_div_const_one_of_zero hne ⟨z, hzval,
    hzdiv ▸ Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ)⟩

end Witnesses

end PaperLib.PDE

end
