module

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.Distribution.PointSupport
public import TauCeti.Analysis.Distribution.LinearEquiv
public import TauCeti.Analysis.Distribution.SmulLeft
public import TauCeti.Analysis.Distribution.TemperedDistribution.Cutoff
public import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
public import TauCeti.Analysis.Distribution.TestFunction.Schwartz

import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# One-Dimensional Distributions, Tempered Embeddings, and Heaviside Calculus

This module bridges `ℝ` and `EuclideanSpace ℝ (Fin 1)` across test functions, classical
distributions, Schwartz functions, and tempered distributions; embeds tempered distributions into
classical distributions via `TemperedDistribution.toDistribution` and
`Distribution.cutoffTempered`; and develops 1D tempered Dirac derivatives, the Heaviside
distribution, and the 1D tempered point-support structure theorem.

## Main declarations

* `EuclideanSpace.finOneEquivReal`: canonical linear isometry `EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ`.
* `TestFunction.realToFin1CLE`, `Distribution.realToFin1CLE`, `SchwartzMap.realToFin1CLE`,
  `TemperedDistribution.realToFin1CLE`: continuous linear equivalences intertwining `∂_1` and
  coordinate multiplication.
* `TestFunction.toSchwartzMapCLM_smulLeftCLM`,
  `TemperedDistribution.toDistribution_delta`,
  `TemperedDistribution.toDistribution_smulLeftCLM_ofReal`,
  `TemperedDistribution.toDistribution_realToFin1CLE`,
  `SchwartzMap.smulCutoffToTestFunctionCLM`,
  `Distribution.toDistribution_cutoffTempered_postcompCLM_ofRealCLM`: compatibility of
  `TestFunction.toSchwartzMapCLM`, `TemperedDistribution.toDistribution`, and
  `Distribution.cutoffTempered` with `delta`, `smulLeftCLM`, and `realToFin1CLE`.
* `TemperedDistribution.diracDeriv1D`, `TemperedDistribution.smulLeftCLM_pow_diracDeriv1D`:
  1D tempered Dirac derivatives and coordinate-power shift/annihilation laws.
* `TemperedDistribution.heavisideReal`, `TemperedDistribution.heaviside1D`,
  `TemperedDistribution.lineDerivOp_heaviside1D`: 1D Heaviside distribution and its derivative.
* `TemperedDistribution.dsupport_toDistribution_subset_zero_iff`,
  `TemperedDistribution.forall_apply_eq_zero_of_iteratedDeriv_eq_zero_iff`,
  `TemperedDistribution.linearIndependent_diracDeriv1D`: 1D tempered point-support structure
  theorem and linear independence.
* `TemperedDistribution.diracDeriv1D_ne_zero`, `TemperedDistribution.heaviside1D_ne_zero`,
  `TemperedDistribution.not_dsupport_toDistribution_delta_one_subset_zero`: witnesses.
-/

@[expose] public section

noncomputable section

open Complex Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions NNReal SchwartzMap Topology

/-! ### One-dimensional Euclidean bridge (`ℝ` ↔ `EuclideanSpace ℝ (Fin 1)`) -/

namespace EuclideanSpace

/-- Every vector in `EuclideanSpace ℝ (Fin 1)` equals `EuclideanSpace.single 0 (x 0)`. -/
@[simp]
theorem single_zero_apply (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace.single (0 : Fin 1) (x 0) = x := by
  ext i; fin_cases i; simp

/-- Canonical linear isometry identifying `EuclideanSpace ℝ (Fin 1)` with `ℝ` via coordinate `0`. -/
def finOneEquivReal : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := EuclideanSpace.single (0 : Fin 1) t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv := single_zero_apply
  right_inv t := by simp
  norm_map' x := by change |x 0| = ‖x‖; simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

/-- Definitional unfolding of `EuclideanSpace.finOneEquivReal`. -/
theorem finOneEquivReal_def : ⇑finOneEquivReal = fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 := rfl

@[simp, grind =]
theorem finOneEquivReal_apply (x : EuclideanSpace ℝ (Fin 1)) : finOneEquivReal x = x 0 := rfl

@[simp, grind =]
theorem finOneEquivReal_symm_apply (t : ℝ) :
    finOneEquivReal.symm t = EuclideanSpace.single (0 : Fin 1) t := rfl

/-- `finOneEquivReal` preserves Lebesgue measure between `EuclideanSpace ℝ (Fin 1)` and `ℝ`. -/
theorem finOneEquivReal_measurePreserving : MeasurePreserving finOneEquivReal volume volume :=
  finOneEquivReal.measurePreserving

end EuclideanSpace

namespace TestFunction

section RealToFin1

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞}

/-- Continuous `ℝ`-linear equivalence transporting test functions on `ℝ` to test functions on
`EuclideanSpace ℝ (Fin 1)` via `φ ↦ (x ↦ φ (x 0))`. -/
def realToFin1CLE :
    𝓓^{n}((⊤ : Opens ℝ), F) ≃L[ℝ] 𝓓^{n}((⊤ : Opens (EuclideanSpace ℝ (Fin 1))), F) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (EuclideanSpace.finOneEquivReal.symm.toContinuousLinearEquiv.transportTestFunction ℝ
      (V := (⊤ : Opens ℝ)) (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))) (mapsTo_univ _ _))
    (EuclideanSpace.finOneEquivReal.toContinuousLinearEquiv.transportTestFunction ℝ
      (V := (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))) (Ω := (⊤ : Opens ℝ)) (mapsTo_univ _ _))
    (ContinuousLinearMap.ext fun _ ↦ by ext x; simp)
    (ContinuousLinearMap.ext fun _ ↦ by ext t; simp)

@[simp, grind =]
theorem realToFin1CLE_apply (φ : 𝓓^{n}((⊤ : Opens ℝ), F)) (x : EuclideanSpace ℝ (Fin 1)) :
    realToFin1CLE φ x = φ (x 0) := by simp [realToFin1CLE]

@[simp, grind =]
theorem realToFin1CLE_symm_apply (ψ : 𝓓^{n}((⊤ : Opens (EuclideanSpace ℝ (Fin 1))), F)) (t : ℝ) :
    realToFin1CLE.symm ψ t = ψ (EuclideanSpace.single (0 : Fin 1) t) := by
  simp [realToFin1CLE, ContinuousLinearEquiv.symm_ofContinuousLinearMap]

/-- `TestFunction.realToFin1CLE` intertwines `∂_1` with `∂_{single 0 1}`. -/
theorem lineDerivOp_realToFin1CLE (φ : 𝓓((⊤ : Opens ℝ), F)) :
    ∂_{EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} (realToFin1CLE φ) =
      realToFin1CLE (∂_{(1 : ℝ)} φ) := by
  ext x
  rw [TestFunction.lineDerivOp_apply_eq_fderiv, realToFin1CLE_apply,
    TestFunction.lineDerivOp_apply_eq_fderiv]
  have hf := ContinuousLinearEquiv.fderiv_transportTestFunction (𝕜 := ℝ)
    (V := (⊤ : Opens ℝ)) (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin 1))))
    EuclideanSpace.finOneEquivReal.symm.toContinuousLinearEquiv (mapsTo_univ _ _) φ x
  change fderiv ℝ
    (⇑(EuclideanSpace.finOneEquivReal.symm.toContinuousLinearEquiv.transportTestFunction ℝ
      (V := (⊤ : Opens ℝ)) (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))) (mapsTo_univ _ _) φ))
    x (EuclideanSpace.single 0 1) = fderiv ℝ (φ : ℝ → F) (x 0) 1
  rw [hf]; simp

/-- `TestFunction.realToFin1CLE.symm` intertwines `∂_{single 0 1}` with `∂_1`. -/
theorem lineDerivOp_realToFin1CLE_symm (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 1))), F)) :
    ∂_{(1 : ℝ)} (realToFin1CLE.symm ψ) =
      realToFin1CLE.symm (∂_{EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} ψ) := by
  apply realToFin1CLE.injective; rw [← lineDerivOp_realToFin1CLE]; simp

/-- `TestFunction.realToFin1CLE` intertwines smooth multiplication by `g : ℝ → ℝ`. -/
theorem smulLeftCLM_realToFin1CLE {g : ℝ → ℝ} (hg : ContDiff ℝ n g)
    (φ : 𝓓^{n}((⊤ : Opens ℝ), F)) :
    TestFunction.smulLeftCLM (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) F n
        (g ∘ EuclideanSpace.finOneEquivReal) (realToFin1CLE φ) =
      realToFin1CLE (TestFunction.smulLeftCLM (⊤ : Opens ℝ) F n g φ) := by
  ext x
  simp [TestFunction.smulLeftCLM_apply_apply hg,
    TestFunction.smulLeftCLM_apply_apply (hg.comp EuclideanSpace.finOneEquivReal.contDiff)]

end RealToFin1

end TestFunction

namespace Distribution

section RealToFin1

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [Module ℂ F] [SMulCommClass ℝ ℂ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [ContinuousConstSMul ℂ F]
  {n : ℕ∞}

/-- Continuous `ℂ`-linear equivalence transporting classical distributions on `ℝ` to classical
distributions on `EuclideanSpace ℝ (Fin 1)`. -/
def realToFin1CLE :
    𝓓'^{n}((⊤ : Opens ℝ), F) ≃L[ℂ] 𝓓'^{n}((⊤ : Opens (EuclideanSpace ℝ (Fin 1))), F) where
  toFun := Distribution.transportCLM (V := (⊤ : Opens ℝ))
    (Ω' := (⊤ : Opens (EuclideanSpace ℝ (Fin 1))))
    EuclideanSpace.finOneEquivReal.toContinuousLinearEquiv (mapsTo_univ _ _)
  invFun := Distribution.transportCLM (V := (⊤ : Opens (EuclideanSpace ℝ (Fin 1))))
    (Ω' := (⊤ : Opens ℝ))
    EuclideanSpace.finOneEquivReal.symm.toContinuousLinearEquiv (mapsTo_univ _ _)
  map_add' _ _ := by ext ψ; simp [Distribution.transportCLM_apply]
  map_smul' _ _ := by ext ψ; simp [Distribution.transportCLM_apply]
  left_inv _ := by ext φ; simp
  right_inv _ := by ext ψ; simp
  continuous_toFun :=
    (Distribution.transportCLM (V := (⊤ : Opens ℝ))
      (Ω' := (⊤ : Opens (EuclideanSpace ℝ (Fin 1))))
      EuclideanSpace.finOneEquivReal.toContinuousLinearEquiv
      (mapsTo_univ _ _) : 𝓓'^{n}((⊤ : Opens ℝ), F) →L[ℝ] _).continuous
  continuous_invFun :=
    (Distribution.transportCLM (V := (⊤ : Opens (EuclideanSpace ℝ (Fin 1))))
      (Ω' := (⊤ : Opens ℝ))
      EuclideanSpace.finOneEquivReal.symm.toContinuousLinearEquiv
      (mapsTo_univ _ _) : 𝓓'^{n}((⊤ : Opens (EuclideanSpace ℝ (Fin 1))), F) →L[ℝ] _).continuous

@[simp, grind =]
theorem realToFin1CLE_apply (T : 𝓓'^{n}((⊤ : Opens ℝ), F))
    (ψ : 𝓓^{n}((⊤ : Opens (EuclideanSpace ℝ (Fin 1))), ℝ)) :
    realToFin1CLE T ψ = T (TestFunction.realToFin1CLE.symm ψ) := by
  simp [realToFin1CLE, TestFunction.realToFin1CLE]

@[simp, grind =]
theorem realToFin1CLE_symm_apply (S : 𝓓'^{n}((⊤ : Opens (EuclideanSpace ℝ (Fin 1))), F))
    (φ : 𝓓^{n}((⊤ : Opens ℝ), ℝ)) :
    realToFin1CLE.symm S φ = S (TestFunction.realToFin1CLE φ) :=
  Distribution.transportCLM_apply
    (V := (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))) (Ω' := (⊤ : Opens ℝ))
    EuclideanSpace.finOneEquivReal.symm.toContinuousLinearEquiv (mapsTo_univ _ _) S φ

/-- `Distribution.realToFin1CLE` intertwines `∂_1` with `∂_{single 0 1}`. -/
theorem lineDerivOp_realToFin1CLE (T : 𝓓'((⊤ : Opens ℝ), F)) :
    ∂_{EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} (realToFin1CLE T) =
      realToFin1CLE (∂_{(1 : ℝ)} T) := by
  ext ψ
  rw [lineDerivOp_apply_apply, realToFin1CLE_apply, realToFin1CLE_apply, lineDerivOp_apply_apply,
    TestFunction.lineDerivOp_realToFin1CLE_symm, map_neg]

/-- `Distribution.realToFin1CLE` intertwines smooth multiplication by `g : ℝ → ℝ`. -/
theorem smulLeftCLM_realToFin1CLE {g : ℝ → ℝ} (hg : ContDiff ℝ n g)
    (T : 𝓓'^{n}((⊤ : Opens ℝ), F)) :
    Distribution.smulLeftCLM (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) F n
        (g ∘ EuclideanSpace.finOneEquivReal) (realToFin1CLE T) =
      realToFin1CLE (Distribution.smulLeftCLM (⊤ : Opens ℝ) F n g T) := by
  ext ψ
  rw [Distribution.smulLeftCLM_apply_apply, realToFin1CLE_apply, realToFin1CLE_apply,
    Distribution.smulLeftCLM_apply_apply]
  congr 1; ext t
  simp [TestFunction.smulLeftCLM_apply_apply hg,
    TestFunction.smulLeftCLM_apply_apply (hg.comp EuclideanSpace.finOneEquivReal.contDiff)]

/-- Coordinate multiplication `x ↦ x 0` intertwines with `Distribution.realToFin1CLE`. -/
theorem smulLeftCLM_coord_realToFin1CLE (T : 𝓓'^{n}((⊤ : Opens ℝ), F)) :
    Distribution.smulLeftCLM (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) F n
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) (realToFin1CLE T) =
      realToFin1CLE (Distribution.smulLeftCLM (⊤ : Opens ℝ) F n id T) :=
  smulLeftCLM_realToFin1CLE contDiff_id T

/-- The distributional support of `realToFin1CLE.symm S` lies in the preimage of `dsupport S`. -/
theorem dsupport_realToFin1CLE_symm_subset
    (S : 𝓓'^{n}((⊤ : Opens (EuclideanSpace ℝ (Fin 1))), F)) :
    dsupport (realToFin1CLE.symm S) ⊆ EuclideanSpace.finOneEquivReal.symm ⁻¹' dsupport S :=
  Distribution.dsupport_transportCLM_subset
    (V := (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))) (Ω' := (⊤ : Opens ℝ))
    EuclideanSpace.finOneEquivReal.symm.toContinuousLinearEquiv (mapsTo_univ _ _) S

/-- The distributional support of `realToFin1CLE T` lies in the preimage of `dsupport T`. -/
theorem dsupport_realToFin1CLE_subset (T : 𝓓'^{n}((⊤ : Opens ℝ), F)) :
    dsupport (realToFin1CLE T) ⊆ EuclideanSpace.finOneEquivReal ⁻¹' dsupport T :=
  Distribution.dsupport_transportCLM_subset
    (V := (⊤ : Opens ℝ)) (Ω' := (⊤ : Opens (EuclideanSpace ℝ (Fin 1))))
    EuclideanSpace.finOneEquivReal.toContinuousLinearEquiv (mapsTo_univ _ _) T

end RealToFin1

end Distribution

namespace SchwartzMap

section RealToFin1

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Continuous `ℂ`-linear equivalence identifying `𝓢(ℝ, F)` and
`𝓢(EuclideanSpace ℝ (Fin 1), F)` via `φ ↦ (x ↦ φ (x 0))`. -/
def realToFin1CLE : 𝓢(ℝ, F) ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin 1), F) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      EuclideanSpace.finOneEquivReal.toContinuousLinearEquiv)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      EuclideanSpace.finOneEquivReal.symm.toContinuousLinearEquiv)
    (ContinuousLinearMap.ext fun _ ↦ by ext x; simp)
    (ContinuousLinearMap.ext fun _ ↦ by ext t; simp)

@[simp, grind =]
theorem realToFin1CLE_apply (φ : 𝓢(ℝ, F)) (x : EuclideanSpace ℝ (Fin 1)) :
    realToFin1CLE φ x = φ (x 0) := rfl

@[simp, grind =]
theorem realToFin1CLE_symm_apply (ψ : 𝓢(EuclideanSpace ℝ (Fin 1), F)) (t : ℝ) :
    realToFin1CLE.symm ψ t = ψ (EuclideanSpace.single (0 : Fin 1) t) := rfl

/-- `SchwartzMap.realToFin1CLE` intertwines `∂_1` with `∂_{single 0 1}`. -/
theorem lineDerivOp_realToFin1CLE (φ : 𝓢(ℝ, F)) :
    ∂_{EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} (realToFin1CLE φ) =
      realToFin1CLE (∂_{(1 : ℝ)} φ) := by
  simpa [realToFin1CLE] using SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv (𝕜 := ℂ)
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    EuclideanSpace.finOneEquivReal.toContinuousLinearEquiv φ

/-- `SchwartzMap.realToFin1CLE.symm` intertwines `∂_{single 0 1}` with `∂_1`. -/
theorem lineDerivOp_realToFin1CLE_symm (ψ : 𝓢(EuclideanSpace ℝ (Fin 1), F)) :
    ∂_{(1 : ℝ)} (realToFin1CLE.symm ψ) =
      realToFin1CLE.symm (∂_{EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} ψ) := by
  simpa [realToFin1CLE] using SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv (𝕜 := ℂ)
    (1 : ℝ) EuclideanSpace.finOneEquivReal.symm.toContinuousLinearEquiv ψ

/-- `SchwartzMap.realToFin1CLE` intertwines temperate multiplication by `g : ℝ → ℂ`. -/
theorem smulLeftCLM_realToFin1CLE {g : ℝ → ℂ} (hg : g.HasTemperateGrowth) (φ : 𝓢(ℝ, F)) :
    SchwartzMap.smulLeftCLM F (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0)) (realToFin1CLE φ) =
      realToFin1CLE (SchwartzMap.smulLeftCLM F g φ) := by
  have hg' : (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0)).HasTemperateGrowth :=
    hg.comp EuclideanSpace.finOneEquivReal.toContinuousLinearMap.hasTemperateGrowth
  ext x; simp [SchwartzMap.smulLeftCLM_apply_apply hg, SchwartzMap.smulLeftCLM_apply_apply hg']

end RealToFin1

end SchwartzMap

namespace TemperedDistribution

section RealToFin1

variable {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousConstSMul ℂ F]

/-- Continuous `ℂ`-linear equivalence identifying `𝓢'(ℝ, F)` and
`𝓢'(EuclideanSpace ℝ (Fin 1), F)`. -/
def realToFin1CLE : 𝓢'(ℝ, F) ≃L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin 1), F) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (PointwiseConvergenceCLM.precomp F SchwartzMap.realToFin1CLE.symm.toContinuousLinearMap)
    (PointwiseConvergenceCLM.precomp F SchwartzMap.realToFin1CLE.toContinuousLinearMap)
    (ContinuousLinearMap.ext fun S ↦ by
      ext ψ; exact congrArg S (SchwartzMap.realToFin1CLE.apply_symm_apply ψ))
    (ContinuousLinearMap.ext fun T ↦ by
      ext φ; exact congrArg T (SchwartzMap.realToFin1CLE.symm_apply_apply φ))

@[simp, grind =]
theorem realToFin1CLE_apply (T : 𝓢'(ℝ, F)) (ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    realToFin1CLE T ψ = T (SchwartzMap.realToFin1CLE.symm ψ) := rfl

@[simp, grind =]
theorem realToFin1CLE_symm_apply (S : 𝓢'(EuclideanSpace ℝ (Fin 1), F)) (φ : 𝓢(ℝ, ℂ)) :
    realToFin1CLE.symm S φ = S (SchwartzMap.realToFin1CLE φ) := rfl

/-- `TemperedDistribution.realToFin1CLE` intertwines `∂_1` with `∂_{single 0 1}`. -/
theorem lineDerivOp_realToFin1CLE (T : 𝓢'(ℝ, F)) :
    ∂_{EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} (realToFin1CLE T) =
      realToFin1CLE (∂_{(1 : ℝ)} T) := by
  ext ψ
  rw [lineDerivOp_apply_apply, realToFin1CLE_apply, realToFin1CLE_apply, lineDerivOp_apply_apply,
    SchwartzMap.lineDerivOp_realToFin1CLE_symm, map_neg]

/-- `TemperedDistribution.realToFin1CLE` intertwines temperate multiplication by `g : ℝ → ℂ`. -/
theorem smulLeftCLM_realToFin1CLE {g : ℝ → ℂ} (hg : g.HasTemperateGrowth) (T : 𝓢'(ℝ, F)) :
    TemperedDistribution.smulLeftCLM F (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0))
        (realToFin1CLE T) =
      realToFin1CLE (TemperedDistribution.smulLeftCLM F g T) := by
  have hg' : (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0)).HasTemperateGrowth :=
    hg.comp EuclideanSpace.finOneEquivReal.toContinuousLinearMap.hasTemperateGrowth
  ext ψ
  rw [TemperedDistribution.smulLeftCLM_apply_apply, realToFin1CLE_apply, realToFin1CLE_apply,
    TemperedDistribution.smulLeftCLM_apply_apply]
  congr 1; ext t
  simp [SchwartzMap.smulLeftCLM_apply_apply hg, SchwartzMap.smulLeftCLM_apply_apply hg']

/-- Coordinate multiplication `x ↦ (x 0 : ℂ)` intertwines with
`TemperedDistribution.realToFin1CLE`. -/
theorem smulLeftCLM_coord_realToFin1CLE (T : 𝓢'(ℝ, F)) :
    TemperedDistribution.smulLeftCLM F (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℂ))
        (realToFin1CLE T) =
      realToFin1CLE (TemperedDistribution.smulLeftCLM F (fun t : ℝ ↦ (t : ℂ)) T) :=
  smulLeftCLM_realToFin1CLE Complex.hasTemperateGrowth_ofReal T

@[simp]
theorem realToFin1CLE_delta (a : ℝ) :
    realToFin1CLE (delta a) = delta (EuclideanSpace.single (0 : Fin 1) a) := by ext ψ; simp

end RealToFin1

end TemperedDistribution

/-! ### Compatibility of `TemperedDistribution.toDistribution` and `Distribution.cutoffTempered` -/

/-- `TestFunction.toSchwartzMapCLM` intertwines smooth temperate multiplication. -/
theorem TestFunction.toSchwartzMapCLM_smulLeftCLM {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {g : E → ℝ}
    (hg : g.HasTemperateGrowth) (φ : 𝓓(Ω, F)) :
    TestFunction.toSchwartzMapCLM ℝ (TestFunction.smulLeftCLM Ω F ⊤ g φ) =
      SchwartzMap.smulLeftCLM F g (TestFunction.toSchwartzMapCLM ℝ φ) := by
  ext x
  simp [TestFunction.smulLeftCLM_apply_apply (hg.1.of_le (by simp)),
    SchwartzMap.smulLeftCLM_apply_apply hg]

namespace TemperedDistribution

section ToDistributionOps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `toDistribution (⊤ : Opens E)` sends `delta a` to the complexified classical
`Distribution.delta a`. -/
theorem toDistribution_delta (a : E) :
    toDistribution (⊤ : Opens E) (delta a) =
      Distribution.mapCLM Complex.ofRealCLM (Distribution.delta a : 𝓓'((⊤ : Opens E), ℝ)) := by
  ext φ; simp [toDistribution_apply]

/-- `TemperedDistribution.toDistribution` intertwines real temperate multiplication. -/
theorem toDistribution_smulLeftCLM_ofReal {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [ContinuousConstSMul ℂ F]
    {g : E → ℝ} (hg : g.HasTemperateGrowth) (T : 𝓢'(E, F)) :
    toDistribution (⊤ : Opens E) (TemperedDistribution.smulLeftCLM F (fun x ↦ (g x : ℂ)) T) =
      Distribution.smulLeftCLM (⊤ : Opens E) F ⊤ g (toDistribution (⊤ : Opens E) T) := by
  ext φ
  rw [toDistribution_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    Distribution.smulLeftCLM_apply_apply, toDistribution_apply]
  congr 1; ext x
  have hgC : (fun x ↦ (g x : ℂ)).HasTemperateGrowth := Complex.hasTemperateGrowth_ofReal.comp hg
  simp [SchwartzMap.smulLeftCLM_apply_apply hgC,
    TestFunction.smulLeftCLM_apply_apply (hg.1.of_le (by simp))]

/-- `TemperedDistribution.toDistribution` intertwines `realToFin1CLE`. -/
theorem toDistribution_realToFin1CLE {F : Type*} [AddCommGroup F] [Module ℂ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [ContinuousConstSMul ℂ F]
    (T : 𝓢'(ℝ, F)) :
    toDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) (realToFin1CLE T) =
      Distribution.realToFin1CLE (toDistribution (⊤ : Opens ℝ) T) := by
  ext ψ
  rw [toDistribution_apply, realToFin1CLE_apply, Distribution.realToFin1CLE_apply,
    toDistribution_apply]
  congr 1; ext t; simp

end ToDistributionOps

end TemperedDistribution

namespace SchwartzMap

section SmulCutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous `ℂ`-linear cutoff multiplication `φ ↦ χ • φ` from `𝓢(E, ℂ)` to
`𝓓((⊤ : Opens E), ℂ)` for a real test function `χ ∈ 𝓓((⊤ : Opens E), ℝ)`. -/
def smulCutoffToTestFunctionCLM (χ : 𝓓((⊤ : Opens E), ℝ)) :
    𝓢(E, ℂ) →L[ℂ] 𝓓((⊤ : Opens E), ℂ) :=
  let K : Compacts E := ⟨tsupport (χ : E → ℝ), χ.hasCompactSupport⟩
  let P : 𝓢(E, ℂ) →ₗ[ℂ] 𝓓^{⊤}_{K}(E, ℂ) :=
    { toFun φ :=
        ⟨fun x ↦ (χ x : ℂ) * φ x,
          (Complex.ofRealCLM.contDiff.comp χ.contDiff).mul (φ.smooth ⊤),
          fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]⟩
      map_add' φ ψ := ContDiffMapSupportedIn.ext fun x ↦ by
        change (χ x : ℂ) * (φ x + ψ x) = (χ x : ℂ) * φ x + (χ x : ℂ) * ψ x; ring
      map_smul' c φ := ContDiffMapSupportedIn.ext fun x ↦ by
        change (χ x : ℂ) * (c * φ x) = c * ((χ x : ℂ) * φ x); ring }
  let L : 𝓢(E, ℂ) →L[ℂ] 𝓓^{⊤}_{K}(E, ℂ) :=
    { toLinearMap := P
      cont := by
        refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ E ℂ)
          (ContDiffMapSupportedIn.withSeminorms ℂ E ℂ ⊤ K) P (.of_real fun i ↦ ?_)
        have hχ_bound : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧
            ∀ x : E, ‖iteratedFDeriv ℝ j (χ : E → ℝ) x‖ ≤ B := fun j ↦ by
          obtain ⟨B, hB⟩ := ((χ.contDiff.continuous_iteratedFDeriv
            (mod_cast le_top)).norm).bddAbove_range_of_hasCompactSupport
            ((χ.hasCompactSupport.iteratedFDeriv j).comp_left norm_zero)
          exact ⟨max 0 B, le_max_left _ _, fun x ↦ (hB (mem_range_self x)).trans (le_max_right _ _)⟩
        choose B hB_nonneg hB using hχ_bound
        let C : ℝ := ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * B j
        have hC_nonneg : 0 ≤ C :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hB_nonneg j)
        let s : Finset (ℕ × ℕ) := (Finset.range (i + 1)).image (fun j ↦ (0, j))
        refine ⟨s, C, fun φ ↦ ((P φ).seminorm_le_iff ℂ (by positivity) i).2 fun _ x _ ↦ ?_⟩
        have hfun : (P φ : E → ℂ) = fun y ↦ (χ y : ℝ) • φ y := funext fun y ↦ by
          change (χ y : ℂ) * φ y = (χ y : ℝ) • φ y; rw [Complex.real_smul]
        rw [hfun]
        have hχi : ContDiff ℝ (i : WithTop ℕ∞) (χ : E → ℝ) :=
          χ.contDiff.of_le (by exact_mod_cast le_top)
        have hφi : ContDiff ℝ (i : WithTop ℕ∞) (φ : E → ℂ) :=
          (φ.smooth ⊤).of_le (by exact_mod_cast le_top)
        refine (norm_iteratedFDeriv_smul_le (n := i) hχi hφi x le_rfl).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjle : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hij_mem : (0, i - j) ∈ s :=
          Finset.mem_image.mpr ⟨i - j, Finset.mem_range.mpr (by omega), rfl⟩
        have hφ_le : ‖iteratedFDeriv ℝ (i - j) (φ : E → ℂ) x‖ ≤
            (s.sup (schwartzSeminormFamily ℂ E ℂ)) φ :=
          (by simpa using φ.le_seminorm ℂ 0 (i - j) x :
            ‖iteratedFDeriv ℝ (i - j) (φ : E → ℂ) x‖ ≤
              schwartzSeminormFamily ℂ E ℂ (0, i - j) φ).trans
            (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ E ℂ) hij_mem) φ)
        calc (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j (χ : E → ℝ) x‖ *
                ‖iteratedFDeriv ℝ (i - j) (φ : E → ℂ) x‖
            ≤ (i.choose j : ℝ) * B j * (s.sup (schwartzSeminormFamily ℂ E ℂ)) φ := by
              gcongr
              · exact mul_nonneg (Nat.cast_nonneg _) (hB_nonneg j)
              · exact hB j x }
  (TestFunction.ofSupportedInCLM ℂ (K := K) (subset_univ _)).comp L

@[simp, grind =]
theorem smulCutoffToTestFunctionCLM_apply (χ : 𝓓((⊤ : Opens E), ℝ)) (φ : 𝓢(E, ℂ)) (x : E) :
    smulCutoffToTestFunctionCLM χ φ x = (χ x : ℂ) * φ x := rfl

end SmulCutoff

end SchwartzMap

namespace Distribution

section CutoffToTempered

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restricting `T.cutoffTempered (TestFunction.postcompCLM Complex.ofRealCLM χ)` back to
`𝓓'((⊤ : Opens E), ℂ)` recovers `χ • T`. -/
@[simp]
theorem toDistribution_cutoffTempered_postcompCLM_ofRealCLM (χ : 𝓓((⊤ : Opens E), ℝ))
    (T : 𝓓'((⊤ : Opens E), ℂ)) :
    TemperedDistribution.toDistribution (⊤ : Opens E)
        (T.cutoffTempered (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM χ)) =
      Distribution.smulLeftCLM (⊤ : Opens E) ℂ ⊤ χ T := by
  ext φ
  rw [TemperedDistribution.toDistribution_apply,
    cutoffTempered_apply T _ (χ := TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
      (TestFunction.smulLeftCLM (⊤ : Opens E) ℝ ⊤ χ φ)) fun x ↦ by
        simp [TestFunction.smulLeftCLM_apply_apply χ.contDiff],
    complexPairing_postcompCLM_ofRealCLM, Distribution.smulLeftCLM_apply_apply]

end CutoffToTempered

end Distribution

/-! ### 1D Tempered Dirac Derivatives, Heaviside Distribution, and Point-Support Structure -/

namespace TemperedDistribution

section DiracDeriv1D

/-- The `k`-th one-dimensional tempered Dirac derivative `(∂_{single 0 1})^[k] δ_0` on
`EuclideanSpace ℝ (Fin 1)`. -/
def diracDeriv1D (k : ℕ) : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ) :=
  (LineDeriv.lineDerivOp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))^[k]
    (delta (0 : EuclideanSpace ℝ (Fin 1)))

/-- Definitional unfolding of `TemperedDistribution.diracDeriv1D`. -/
theorem diracDeriv1D_def (k : ℕ) :
    diracDeriv1D k =
      (LineDeriv.lineDerivOp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))^[k]
        (delta (0 : EuclideanSpace ℝ (Fin 1))) := rfl

@[simp]
theorem diracDeriv1D_zero : diracDeriv1D 0 = delta (0 : EuclideanSpace ℝ (Fin 1)) := rfl

/-- Successor recursion for `TemperedDistribution.diracDeriv1D`. -/
theorem diracDeriv1D_succ (k : ℕ) :
    diracDeriv1D (k + 1) = ∂_{EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} (diracDeriv1D k) :=
  Function.iterate_succ_apply' _ k _

@[simp]
theorem lineDerivOp_diracDeriv1D (k : ℕ) :
    ∂_{EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} (diracDeriv1D k) = diracDeriv1D (k + 1) :=
  (diracDeriv1D_succ k).symm

@[simp]
theorem diracDeriv1D_apply (k : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    diracDeriv1D k φ =
      (-1 : ℂ) ^ k *
        ((LineDeriv.lineDerivOp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))^[k] φ) 0 := by
  induction k generalizing φ with
  | zero => simp
  | succ k ih =>
    rw [diracDeriv1D_succ, lineDerivOp_apply_apply, map_neg, ih, Function.iterate_succ_apply,
      pow_succ']; ring

/-- Evaluation of `diracDeriv1D k` in terms of `LineDeriv.iteratedLineDerivOp`. -/
theorem diracDeriv1D_apply_eq_iteratedLineDerivOp (k : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    diracDeriv1D k φ =
      (-1 : ℂ) ^ k * (∂^{fun _ : Fin k ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} φ) 0 := by
  rw [diracDeriv1D_apply, LineDeriv.iteratedLineDerivOp_const_eq_iter_lineDerivOp]

private lemma iterate_lineDerivOp_apply_single (k : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ))
    (t : ℝ) :
    ((LineDeriv.lineDerivOp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))^[k] φ)
        (EuclideanSpace.single (0 : Fin 1) t) =
      iteratedDeriv k (fun s : ℝ ↦ φ (EuclideanSpace.single (0 : Fin 1) s)) t := by
  induction k generalizing φ t with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, iteratedDeriv_succ', ih]
    congr 1; ext s
    have h := congrArg (fun ψ : 𝓢(ℝ, ℂ) ↦ ψ s) (SchwartzMap.lineDerivOp_realToFin1CLE_symm φ)
    have hfun : (SchwartzMap.realToFin1CLE.symm φ : ℝ → ℂ) =
        fun u ↦ φ (EuclideanSpace.single (0 : Fin 1) u) := rfl
    simpa [SchwartzMap.realToFin1CLE_symm_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
      fderiv_apply_one_eq_deriv, hfun] using h.symm

/-- Evaluation of `diracDeriv1D k` via `iteratedDeriv` along `t ↦ φ (single 0 t)`. -/
theorem diracDeriv1D_apply_eq_iteratedDeriv (k : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    diracDeriv1D k φ =
      (-1 : ℂ) ^ k * iteratedDeriv k (fun t : ℝ ↦ φ (EuclideanSpace.single (0 : Fin 1) t)) 0 := by
  rw [diracDeriv1D_apply]
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single (0 : Fin 1) (0 : ℝ) := by
    ext i; fin_cases i; simp
  rw [h0, iterate_lineDerivOp_apply_single]

private lemma iteratedDeriv_ofReal {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ (f t : ℂ)) x = Complex.ofReal (iteratedDeriv k f x) := by
  induction k generalizing f x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hd : deriv (fun t : ℝ ↦ (f t : ℂ)) = fun t : ℝ ↦ Complex.ofReal (deriv f t) :=
      funext fun t ↦ (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        (hf.differentiable (by simp) t).hasDerivAt).deriv
    rw [hd]
    exact ih ((contDiff_succ_iff_deriv (n := (⊤ : ℕ∞))).mp (by simpa using hf) |>.2.2) x

/-- Under `toDistribution`, `c • diracDeriv1D k` corresponds via `Distribution.realToFin1CLE`
to `Distribution.deltaDerivSMul 0 k c` on `ℝ`. -/
theorem toDistribution_smul_diracDeriv1D (k : ℕ) (c : ℂ) :
    toDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) (c • diracDeriv1D k) =
      Distribution.realToFin1CLE
        (Distribution.deltaDerivSMul (Ω := (⊤ : Opens ℝ)) (0 : ℝ) k c) := by
  ext ψ
  rw [map_smul, smul_apply, toDistribution_apply, Distribution.realToFin1CLE_apply,
    diracDeriv1D_apply_eq_iteratedDeriv, Distribution.deltaDerivSMul_apply]
  have hcoe : (fun t : ℝ ↦ (TestFunction.toSchwartzMapCLM ℝ
        (TestFunction.postcompCLM Complex.ofRealCLM ψ)) (EuclideanSpace.single (0 : Fin 1) t)) =
      fun t : ℝ ↦ ((TestFunction.realToFin1CLE.symm ψ : ℝ → ℝ) t : ℂ) := by ext t; simp
  rw [hcoe, iteratedDeriv_ofReal (TestFunction.realToFin1CLE.symm ψ).contDiff k 0,
    Complex.real_smul, smul_eq_mul]
  push_cast; ring

private lemma hasTemperateGrowth_coord_complex :
    (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp
    EuclideanSpace.finOneEquivReal.toContinuousLinearMap.hasTemperateGrowth

/-- Multiplication by the coordinate $x_0$ annihilates `diracDeriv1D 0 = δ_0`. -/
theorem smulLeftCLM_coord_diracDeriv1D_zero :
    TemperedDistribution.smulLeftCLM ℂ
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℂ)) (diracDeriv1D 0) = 0 := by
  ext φ; simp [SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_coord_complex]

@[simp]
theorem smulLeftCLM_coord_diracDeriv1D_succ (k : ℕ) :
    TemperedDistribution.smulLeftCLM ℂ
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℂ)) (diracDeriv1D (k + 1)) =
      -((k + 1 : ℂ) • diracDeriv1D k) := by
  have hconst : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0 : ℂ)) x
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) = fun _ ↦ (1 : ℂ) := funext fun x ↦ by
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp EuclideanSpace.finOneEquivReal.toContinuousLinearMap
    change fderiv ℝ L x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 1; rw [L.fderiv]; simp [L]
  have hstep : ∀ j : ℕ,
      TemperedDistribution.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℂ))
          (diracDeriv1D (j + 1)) =
        ∂_{EuclideanSpace.single (0 : Fin 1) (1 : ℝ)}
            (TemperedDistribution.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℂ))
              (diracDeriv1D j)) -
          diracDeriv1D j := fun j ↦ by
    have hleib := TemperedDistribution.lineDerivOp_smulLeftCLM hasTemperateGrowth_coord_complex
      (diracDeriv1D j) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    rw [hconst, TemperedDistribution.smulLeftCLM_const, one_smul, lineDerivOp_diracDeriv1D] at hleib
    exact eq_sub_of_add_eq' hleib.symm
  induction k with
  | zero => rw [hstep 0, smulLeftCLM_coord_diracDeriv1D_zero, LineDeriv.lineDerivOp_zero]; simp
  | succ k ih =>
    rw [hstep (k + 1), ih, LineDeriv.lineDerivOp_neg, LineDeriv.lineDerivOp_smul,
      lineDerivOp_diracDeriv1D]
    ext φ; simp only [sub_apply, neg_apply, smul_apply, smul_eq_mul]; push_cast; ring

/-- **Complete coordinate-power formula for 1D tempered Dirac derivatives**:
`(x 0)^m • diracDeriv1D k` equals `((-1)^m * k.descFactorial m) • diracDeriv1D (k - m)` when
`m ≤ k` and `0` when `k < m`. -/
theorem smulLeftCLM_pow_diracDeriv1D (m k : ℕ) :
    TemperedDistribution.smulLeftCLM ℂ
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℂ) ^ m) (diracDeriv1D k) =
      if m ≤ k then
        ((-1 : ℂ) ^ m * (Nat.descFactorial k m : ℂ)) • diracDeriv1D (k - m)
      else 0 := by
  induction m generalizing k with
  | zero =>
    have h1 : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℂ) ^ 0) = fun _ ↦ (1 : ℂ) :=
      funext fun _ ↦ pow_zero _
    rw [h1, TemperedDistribution.smulLeftCLM_const]; simp
  | succ m ih =>
    have hpow : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℂ) ^ (m + 1)) =
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℂ)) *
          (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℂ) ^ m) :=
      funext fun x ↦ pow_succ' (x 0 : ℂ) m
    have hm : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℂ) ^ m).HasTemperateGrowth :=
      hasTemperateGrowth_coord_complex.pow m
    rw [hpow, ← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
      hasTemperateGrowth_coord_complex hm]
    cases k with
    | zero => rw [smulLeftCLM_coord_diracDeriv1D_zero, map_zero]; simp
    | succ k =>
      rw [smulLeftCLM_coord_diracDeriv1D_succ, map_neg, map_smul, ih k]
      split_ifs with hmk hmk'
      · rw [Nat.succ_sub_succ_eq_sub, Nat.succ_descFactorial_succ, smul_smul, ← neg_smul]
        congr 1; push_cast; ring
      · omega
      · omega
      · simp

/-- Coordinate-power shift law for `diracDeriv1D` when `m ≤ k`. -/
theorem smulLeftCLM_pow_diracDeriv1D_of_le {m k : ℕ} (hmk : m ≤ k) :
    TemperedDistribution.smulLeftCLM ℂ
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℂ) ^ m) (diracDeriv1D k) =
      ((-1 : ℂ) ^ m * (Nat.descFactorial k m : ℂ)) • diracDeriv1D (k - m) := by
  rw [smulLeftCLM_pow_diracDeriv1D, ite_eq_left hmk]

/-- Coordinate-power annihilation law for `diracDeriv1D` when `k < m`. -/
theorem smulLeftCLM_pow_diracDeriv1D_of_lt {m k : ℕ} (hkm : k < m) :
    TemperedDistribution.smulLeftCLM ℂ
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℂ) ^ m) (diracDeriv1D k) = 0 := by
  rw [smulLeftCLM_pow_diracDeriv1D, ite_eq_right (not_le.mpr hkm)]

end DiracDeriv1D

section Heaviside

/-- The 1D Heaviside step function as a tempered distribution on `ℝ`, acting by
`φ ↦ ∫ t in Set.Ioi 0, φ t`. -/
def heavisideReal : 𝓢'(ℝ, ℂ) :=
  @Measure.toTemperedDistribution ℝ _ _ _ _ _ (volume.restrict (Set.Ioi (0 : ℝ)))
    ⟨⟨Measure.integrablePower (volume : Measure ℝ),
      (Measure.integrable_pow_neg_integrablePower (volume : Measure ℝ)).restrict⟩⟩

@[simp, grind =]
theorem heavisideReal_apply (φ : 𝓢(ℝ, ℂ)) :
    heavisideReal φ = ∫ t in Set.Ioi (0 : ℝ), φ t := by
  let _ : (volume.restrict (Set.Ioi (0 : ℝ))).HasTemperateGrowth :=
    ⟨⟨Measure.integrablePower (volume : Measure ℝ),
      (Measure.integrable_pow_neg_integrablePower (volume : Measure ℝ)).restrict⟩⟩
  exact Measure.toTemperedDistribution_apply (volume.restrict (Set.Ioi (0 : ℝ))) φ

/-- The distributional derivative of `heavisideReal` on `ℝ` is `delta 0`. -/
@[simp]
theorem lineDerivOp_heavisideReal : ∂_{(1 : ℝ)} heavisideReal = delta (0 : ℝ) := by
  ext φ
  rw [lineDerivOp_apply_apply, map_neg, heavisideReal_apply, delta_apply]
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (φ : ℝ → ℂ) ((∂_{(1 : ℝ)} φ) t) t := fun t _ ↦ by
    simpa [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv] using φ.hasDerivAt t
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (∂_{(1 : ℝ)} φ).integrable.integrableOn
    (φ.tendsto_cocompact.mono_left atTop_le_cocompact)]; simp

/-- The 1D Heaviside step function as a tempered distribution on `EuclideanSpace ℝ (Fin 1)`. -/
def heaviside1D : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ) := realToFin1CLE heavisideReal

/-- Definitional unfolding of `TemperedDistribution.heaviside1D`. -/
theorem heaviside1D_def : heaviside1D = realToFin1CLE heavisideReal := rfl

@[simp, grind =]
theorem heaviside1D_apply (φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    heaviside1D φ = ∫ t in Set.Ioi (0 : ℝ), φ (EuclideanSpace.single (0 : Fin 1) t) := by
  rw [heaviside1D_def, realToFin1CLE_apply, heavisideReal_apply]; rfl

/-- Equivalent Euclidean-space integral representation of `TemperedDistribution.heaviside1D`. -/
theorem heaviside1D_apply_eq_integral (φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    heaviside1D φ = ∫ x : EuclideanSpace ℝ (Fin 1), if 0 ≤ x 0 then φ x else 0 := by
  rw [heaviside1D_apply, ← MeasureTheory.integral_Ici_eq_integral_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ici]
  have hcov := MeasureTheory.integral_map_equiv (μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))))
    EuclideanSpace.finOneEquivReal.toHomeomorph.toMeasurableEquiv
    (fun t : ℝ ↦ (Set.Ici (0 : ℝ)).indicator (fun s ↦ φ (EuclideanSpace.single (0 : Fin 1) s)) t)
  simp only [Homeomorph.toMeasurableEquiv_coe, LinearIsometryEquiv.coe_toHomeomorph] at hcov
  rw [EuclideanSpace.finOneEquivReal_measurePreserving.map_eq] at hcov
  rw [hcov]
  exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Set.indicator_apply])

/-- **Fundamental distributional derivative of the 1D Heaviside distribution**:
`∂_{EuclideanSpace.single 0 1} heaviside1D = diracDeriv1D 0`. -/
@[simp]
theorem lineDerivOp_heaviside1D :
    ∂_{EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} heaviside1D = diracDeriv1D 0 := by
  rw [heaviside1D_def, lineDerivOp_realToFin1CLE, lineDerivOp_heavisideReal, realToFin1CLE_delta,
    diracDeriv1D_zero]
  congr 1; ext i; fin_cases i; simp

end Heaviside

section PointSupport1D

/-- Coefficients in a vanishing finite linear combination of `diracDeriv1D` are all zero. -/
theorem eq_zero_of_sum_smul_diracDeriv1D_eq_zero {N : ℕ} {c : Fin (N + 1) → ℂ}
    (h : ∑ k : Fin (N + 1), c k • diracDeriv1D k.val = 0) (k : Fin (N + 1)) : c k = 0 := by
  let c' : ℕ → ℂ := fun j ↦ if hj : j < N + 1 then c ⟨j, hj⟩ else 0
  have hsum : ∑ j ∈ Finset.range (N + 1),
      (Distribution.deltaDerivSMul (Ω := (⊤ : Opens ℝ)) (0 : ℝ) j (c' j) :
        𝓓'((⊤ : Opens ℝ), ℂ)) = 0 := by
    apply Distribution.realToFin1CLE.injective
    rw [map_zero, map_sum]
    have hmap := congrArg (toDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))) h
    rw [map_zero, map_sum] at hmap
    rw [← hmap, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by
      have hj : c' j.val = c j := dite_eq_left j.isLt; rw [hj, ← toDistribution_smul_diracDeriv1D]
  have h0 := Distribution.eq_zero_of_sum_deltaDerivSMul_eq_zero (Ω := (⊤ : Opens ℝ))
    (a := (0 : ℝ)) trivial hsum (Nat.lt_succ_iff.mp k.isLt)
  have hk : c' k.val = c k := dite_eq_left k.isLt
  rwa [hk] at h0

/-- The 1D tempered Dirac derivative family `k ↦ diracDeriv1D k` is `ℂ`-linearly independent. -/
theorem linearIndependent_diracDeriv1D : LinearIndependent ℂ diracDeriv1D := by
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_cases hs : s.Nonempty
  · let N : ℕ := s.max' hs
    let c : Fin (N + 1) → ℂ := fun k ↦ if k.val ∈ s then g k.val else 0
    have hfin : ∑ k : Fin (N + 1), c k • diracDeriv1D k.val = 0 := by
      rw [← hsum]
      calc ∑ k : Fin (N + 1), c k • diracDeriv1D k.val
          = ∑ k ∈ Finset.range (N + 1), (if k ∈ s then g k • diracDeriv1D k else 0) := by
            rw [← Fin.sum_univ_eq_sum_range]
            exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k.val ∈ s <;> simp [c, hk]
        _ = ∑ k ∈ s, g k • diracDeriv1D k := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext k; simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
            exact fun hk ↦ Nat.lt_succ_of_le (Finset.le_max' s k hk)
    simpa [c, hi] using eq_zero_of_sum_smul_diracDeriv1D_eq_zero hfin
      ⟨i, Nat.lt_succ_of_le (Finset.le_max' s i hi)⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs] at hi; exact (Finset.notMem_empty i hi).elim

/-- **1D tempered point-support structure theorem (distributional-support form)**: a tempered
distribution `T ∈ 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)` satisfies
`Distribution.dsupport (toDistribution (⊤ : Opens _) T) ⊆ {0}` if and only if `T` is a finite
linear combination of `diracDeriv1D`. -/
theorem dsupport_toDistribution_subset_zero_iff (T : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) :
    Distribution.dsupport (toDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) T) ⊆ {0} ↔
      ∃ (N : ℕ) (c : Fin (N + 1) → ℂ), T = ∑ k : Fin (N + 1), c k • diracDeriv1D k.val := by
  constructor
  · intro hsupp
    let S : 𝓓'((⊤ : Opens ℝ), ℂ) :=
      Distribution.realToFin1CLE.symm (toDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) T)
    have hS_supp : Distribution.dsupport S ⊆ {(0 : ℝ)} := fun t ht ↦ by
      have h0 : EuclideanSpace.finOneEquivReal.symm t = 0 :=
        mem_singleton_iff.mp (hsupp (Distribution.dsupport_realToFin1CLE_symm_subset _ ht))
      exact mem_singleton_iff.mpr (by simpa using congrArg EuclideanSpace.finOneEquivReal h0)
    obtain ⟨N, c, hS_eq⟩ := Distribution.dsupport_subset_singleton_iff.mp hS_supp
    refine ⟨N, fun k ↦ c k.val, toDistribution_injective ?_⟩
    have hT_eq : toDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) T =
        Distribution.realToFin1CLE S := by simp [S]
    rw [hT_eq, hS_eq, map_sum, map_sum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ (toDistribution_smul_diracDeriv1D k.val (c k.val)).symm
  · rintro ⟨N, c, rfl⟩
    let c' : ℕ → ℂ := fun k ↦ if hk : k < N + 1 then c ⟨k, hk⟩ else 0
    let S : 𝓓'((⊤ : Opens ℝ), ℂ) :=
      ∑ k ∈ Finset.range (N + 1), Distribution.deltaDerivSMul (Ω := (⊤ : Opens ℝ)) (0 : ℝ) k (c' k)
    have hS : toDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))
          (∑ k : Fin (N + 1), c k • diracDeriv1D k.val) =
        Distribution.realToFin1CLE S := by
      rw [map_sum, map_sum, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by
        have hk : c' k.val = c k := dite_eq_left k.isLt; rw [hk, toDistribution_smul_diracDeriv1D]
    rw [hS]
    have hsupp_real : Distribution.dsupport S ⊆ {(0 : ℝ)} :=
      Distribution.dsupport_subset_singleton_iff.mpr ⟨N, c', rfl⟩
    intro x hx
    have hx0 : x 0 = 0 :=
      mem_singleton_iff.mp (hsupp_real (Distribution.dsupport_realToFin1CLE_subset S hx))
    rw [mem_singleton_iff]; ext i; fin_cases i; exact hx0

/-- **1D tempered point-support structure theorem (flat-test-function form)**: a tempered
distribution `T ∈ 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)` vanishes on every Schwartz function flat at
`0` if and only if `T` is a finite linear combination of `diracDeriv1D`. -/
theorem forall_apply_eq_zero_of_iteratedDeriv_eq_zero_iff (T : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) :
    (∀ φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ),
        (∀ k : ℕ, iteratedDeriv k (fun t : ℝ ↦ φ (EuclideanSpace.single (0 : Fin 1) t)) 0 = 0) →
        T φ = 0) ↔
      ∃ (N : ℕ) (c : Fin (N + 1) → ℂ), T = ∑ k : Fin (N + 1), c k • diracDeriv1D k.val := by
  rw [← dsupport_toDistribution_subset_zero_iff]
  constructor
  · intro hflat x hx
    by_contra hx0
    have hvan :
        Distribution.IsVanishingOn (toDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) T)
          ({(0 : EuclideanSpace ℝ (Fin 1))}ᶜ) := by
      intro φ hφ
      rw [toDistribution_apply]
      refine hflat (TestFunction.toSchwartzMapCLM ℝ
        (TestFunction.postcompCLM Complex.ofRealCLM φ)) fun k ↦ ?_
      have h0not : (0 : EuclideanSpace ℝ (Fin 1)) ∉ tsupport (φ : EuclideanSpace ℝ (Fin 1) → ℝ) :=
        fun hmem ↦ hφ hmem rfl
      have hnhds :
          (fun t : ℝ ↦ (TestFunction.toSchwartzMapCLM ℝ
            (TestFunction.postcompCLM Complex.ofRealCLM φ))
              (EuclideanSpace.single (0 : Fin 1) t)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
        have hopen : (tsupport (φ : EuclideanSpace ℝ (Fin 1) → ℝ))ᶜ ∈
            𝓝 (0 : EuclideanSpace ℝ (Fin 1)) :=
          (isClosed_tsupport _).isOpen_compl.mem_nhds h0not
        have h0eq : EuclideanSpace.finOneEquivReal.symm (0 : ℝ) = 0 := by ext i; fin_cases i; simp
        have hpre : (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) ⁻¹'
            (tsupport (φ : EuclideanSpace ℝ (Fin 1) → ℝ))ᶜ ∈ 𝓝 (0 : ℝ) :=
          EuclideanSpace.finOneEquivReal.symm.continuous.continuousAt.preimage_mem_nhds
            (by rw [h0eq]; exact hopen)
        filter_upwards [hpre] with t ht
        simp [image_eq_zero_of_notMem_tsupport ht]
      rw [hnhds.iteratedDeriv_eq k]; simp
    exact Set.disjoint_left.mp (hvan.disjoint_dsupport isClosed_singleton.isOpen_compl) hx0 hx
  · intro hsupp φ hφ
    obtain ⟨N, c, rfl⟩ := (dsupport_toDistribution_subset_zero_iff T).mp hsupp
    have heval : ∀ s : Finset (Fin (N + 1)),
        (∑ k ∈ s, c k • diracDeriv1D k.val) φ = ∑ k ∈ s, c k * diracDeriv1D k.val φ := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, smul_apply, smul_eq_mul, ih]
    rw [heval]
    simp only [diracDeriv1D_apply_eq_iteratedDeriv, hφ, mul_zero, Finset.sum_const_zero]

/-- Forward direction of the 1D tempered point-support structure theorem. -/
theorem exists_eq_sum_diracDeriv1D_of_forall_flat {T : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)}
    (h : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ),
      (∀ k : ℕ, iteratedDeriv k (fun t : ℝ ↦ φ (EuclideanSpace.single (0 : Fin 1) t)) 0 = 0) →
      T φ = 0) :
    ∃ (N : ℕ) (c : Fin (N + 1) → ℂ), T = ∑ k : Fin (N + 1), c k • diracDeriv1D k.val :=
  (forall_apply_eq_zero_of_iteratedDeriv_eq_zero_iff T).mp h

end PointSupport1D

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Non-vacuity witness: every 1D tempered Dirac derivative `diracDeriv1D k` is nonzero. -/
theorem diracDeriv1D_ne_zero (k : ℕ) : diracDeriv1D k ≠ 0 :=
  linearIndependent_diracDeriv1D.ne_zero k

/-- Non-vacuity witness: the 1D Heaviside tempered distribution `heaviside1D` is nonzero. -/
theorem heaviside1D_ne_zero : heaviside1D ≠ 0 := by
  intro h0
  have hd : ∂_{EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} heaviside1D = 0 := by
    rw [h0]; exact LineDeriv.lineDerivOp_zero _
  rw [lineDerivOp_heaviside1D] at hd
  exact diracDeriv1D_ne_zero 0 hd

/-- Non-tautology witness: `delta (EuclideanSpace.single 0 1)` is not supported in `{0}`. -/
theorem not_dsupport_toDistribution_delta_one_subset_zero :
    ¬ Distribution.dsupport
        (toDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))
          (delta (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))) ⊆ {0} := by
  intro hsub
  have h1mem : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈
      Distribution.dsupport
        (toDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))
          (delta (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))) := by
    rw [toDistribution_delta, Distribution.mem_dsupport_iff_forall_exists_ne]
    intro s hs hopen
    obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.mp hopen _ hs
    let ρ : ContDiffBump (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
      ⟨r / 4, r / 2, by positivity, by linarith⟩
    let χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 1))), ℝ) :=
      ⟨ρ, ρ.contDiff, ρ.hasCompactSupport, fun _ _ ↦ trivial⟩
    have htsupp : tsupport (χ : EuclideanSpace ℝ (Fin 1) → ℝ) ⊆ s := by
      change tsupport (ρ : EuclideanSpace ℝ (Fin 1) → ℝ) ⊆ s
      rw [ρ.tsupport_eq]
      exact (Metric.closedBall_subset_ball (by change r / 2 < r; linarith)).trans hrs
    refine ⟨χ, htsupp, ?_⟩
    have hval : χ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 1 :=
      ρ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    simp [hval]
  have h0 := mem_singleton_iff.mp (hsub h1mem)
  exact (one_ne_zero : (1 : ℝ) ≠ 0)
    (by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x (0 : Fin 1)) h0)

end Witnesses

end TemperedDistribution
