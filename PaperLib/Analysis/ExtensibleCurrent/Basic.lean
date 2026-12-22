/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.ExtDeriv
public import TauCeti.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.DifferentialForm.Integral
import TauCeti.Analysis.Distribution.Order

/-!
# Complex Currents, Extensible Currents, and Extensible de Rham Cohomology

This module builds complex-linear test-form operators, complex currents of dimension `r` on an open
subset `Ω` of a real normed space `E`, extensible currents (currents on `Ω` admitting an extension
to a global current on `⊤ : Opens E`), test forms supported in `closure Ω`, extensible de Rham
cohomology, and top-degree Stokes vanishing for complex test forms on `⊤`.

## Main declarations

* `TestFunction.monoCLMℂ` (`TestFunction.monoCLMℂ_def`), `TestFunction.postcompCLMℂ`
  (`TestFunction.postcompCLMℂ_def`), `TestFunction.extDerivCLMℂ` (`TestFunction.extDerivCLMℂ_def`):
  complex-linear lifts of test-function extension, coefficient postcomposition, and exterior
  differentiation.
* `Distribution.CurrentDim`: complex currents of dimension `r` on `Ω : Opens E`.
* `Distribution.currentRestrictCLM`, `Distribution.currentBoundaryCLM`,
  `Distribution.currentExtDerivCLM`: restriction, boundary, and exterior derivative of complex
  currents.
* `Distribution.IsExtensibleCurrent`, `Distribution.extensibleCurrentSubmodule`: extensible
  currents on `Ω`, with positive (`Distribution.exists_nonzero_isExtensibleCurrent`) and negative
  (`Distribution.exists_not_isExtensibleCurrent`) witnesses on the open half-line in
  `EuclideanSpace ℝ (Fin 1)`.
* `Distribution.closedSupportTestForms`: smooth compactly supported complex `r`-forms on `⊤`
  whose support lies in `closure Ω`.
* `Distribution.IsClosedCurrentDim`, `Distribution.extensibleClosedDimSubmodule`,
  `Distribution.extensibleExactDimSubmodule`, `Distribution.extensibleExactDimSubmodule_le_closed`,
  `Distribution.ExtensibleDeRhamCohomology`,
  `Distribution.subsingleton_extensibleDeRhamCohomology_iff`: closed/exact extensible currents and
  extensible de Rham cohomology.
* `Distribution.integral_extDerivCLMℂ_top_eq_zero`: top-degree Stokes vanishing for complex test
  forms on `⊤`.
-/

public section

open scoped Distributions Topology

namespace TestFunction

open TopologicalSpace ContinuousAlternatingMap

section MonoAndPostcomp

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [SMulCommClass ℝ ℂ G]
  {Ω Ω' Ω'' : Opens E}

/-- The complex-linear extension-by-zero map `𝓓(Ω', F) →L[ℂ] 𝓓(Ω, F)` for open sets `Ω', Ω`
in `E`. It agrees pointwise with `TestFunction.monoCLM ℝ` and is zero when `¬ Ω' ≤ Ω`. -/
noncomputable def monoCLMℂ : 𝓓(Ω', F) →L[ℂ] 𝓓(Ω, F) where
  toFun := monoCLM ℝ
  map_add' := map_add (monoCLM ℝ)
  map_smul' c f := by
    ext x
    by_cases h : Ω' ≤ Ω <;> simp [h]
  cont := (monoCLM ℝ).continuous

theorem monoCLMℂ_def (f : 𝓓(Ω', F)) :
    (monoCLMℂ f : 𝓓(Ω, F)) = monoCLM ℝ f := by
  rfl

@[simp]
theorem monoCLMℂ_apply (h : Ω' ≤ Ω) (f : 𝓓(Ω', F)) (x : E) :
    (monoCLMℂ f : 𝓓(Ω, F)) x = f x := by
  change (monoCLM ℝ f : 𝓓(Ω, F)) x = f x
  simp [h]

theorem monoCLMℂ_apply_of_not_le (h : ¬ Ω' ≤ Ω) (f : 𝓓(Ω', F)) (x : E) :
    (monoCLMℂ f : 𝓓(Ω, F)) x = 0 := by
  change (monoCLM ℝ f : 𝓓(Ω, F)) x = 0
  simp [h]

theorem monoCLMℂ_eq_zero (h : ¬ Ω' ≤ Ω) :
    (monoCLMℂ : 𝓓(Ω', F) →L[ℂ] 𝓓(Ω, F)) = 0 := by
  ext f x
  exact monoCLMℂ_apply_of_not_le h f x

@[simp]
theorem monoCLMℂ_self (f : 𝓓(Ω, F)) : (monoCLMℂ f : 𝓓(Ω, F)) = f := by
  ext x
  exact monoCLMℂ_apply le_rfl f x

theorem monoCLMℂ_comp (h₁ : Ω'' ≤ Ω') (h₂ : Ω' ≤ Ω) :
    (monoCLMℂ : 𝓓(Ω', F) →L[ℂ] 𝓓(Ω, F)).comp (monoCLMℂ : 𝓓(Ω'', F) →L[ℂ] 𝓓(Ω', F)) =
      monoCLMℂ := by
  ext f x
  simp [h₁, h₂, h₁.trans h₂]

/-- Complex-linear postcomposition on test functions induced by a continuous `ℂ`-linear map
`L : F →L[ℂ] G`. -/
noncomputable def postcompCLMℂ (L : F →L[ℂ] G) : 𝓓(Ω, F) →L[ℂ] 𝓓(Ω, G) where
  toFun := postcompCLM (L.restrictScalars ℝ)
  map_add' := map_add (postcompCLM (L.restrictScalars ℝ))
  map_smul' c f := by
    ext x
    simp
  cont := (postcompCLM (L.restrictScalars ℝ)).continuous

theorem postcompCLMℂ_def (L : F →L[ℂ] G) (f : 𝓓(Ω, F)) :
    postcompCLMℂ L f = postcompCLM (L.restrictScalars ℝ) f := by
  rfl

@[simp]
theorem postcompCLMℂ_apply (L : F →L[ℂ] G) (f : 𝓓(Ω, F)) (x : E) :
    postcompCLMℂ L f x = L (f x) := by
  rfl

@[simp]
theorem postcompCLMℂ_id :
    postcompCLMℂ (Ω := Ω) (ContinuousLinearMap.id ℂ F) = ContinuousLinearMap.id ℂ 𝓓(Ω, F) := by
  ext f x
  simp

theorem postcompCLMℂ_comp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedSpace ℂ H]
    [SMulCommClass ℝ ℂ H] (L₂ : G →L[ℂ] H) (L₁ : F →L[ℂ] G) :
    postcompCLMℂ (Ω := Ω) (L₂.comp L₁) = (postcompCLMℂ L₂).comp (postcompCLMℂ L₁) := by
  ext f x
  simp

end MonoAndPostcomp

section ExtDerivComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω Ω' : Opens E} {k : ℕ}

/-- The complex-linear **exterior derivative** on smooth compactly supported complex-valued
`k`-forms on `Ω`, wrapping `TestFunction.extDerivCLM`. -/
noncomputable def extDerivCLMℂ :
    𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℂ) →L[ℂ] 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] ℂ) where
  toFun := extDerivCLM
  map_add' := map_add extDerivCLM
  map_smul' c ω := by
    ext x : 1
    change extDerivCLM (c • ω) x = c • extDerivCLM ω x
    simp only [extDerivCLM_apply]
    exact TauCeti.extDeriv_smul_field c (ω : E → E [⋀^Fin k]→L[ℝ] ℂ)
  cont := extDerivCLM.continuous

theorem extDerivCLMℂ_def (ω : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℂ)) :
    extDerivCLMℂ ω = extDerivCLM ω := by
  rfl

@[simp]
theorem extDerivCLMℂ_apply (ω : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℂ)) (x : E) :
    extDerivCLMℂ ω x = extDeriv (ω : E → E [⋀^Fin k]→L[ℝ] ℂ) x :=
  extDerivCLM_apply ω x

/-- **`d ∘ d = 0`** for the complex-linear exterior derivative on test forms. -/
@[simp]
theorem extDerivCLMℂ_extDerivCLMℂ (ω : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℂ)) :
    extDerivCLMℂ (extDerivCLMℂ ω) = 0 :=
  extDerivCLM_extDerivCLM ω

/-- The complex-linear exterior derivative commutes with extension by zero from `Ω'` to `Ω`. -/
@[simp]
theorem extDerivCLMℂ_monoCLMℂ (ω : 𝓓(Ω', E [⋀^Fin k]→L[ℝ] ℂ)) :
    extDerivCLMℂ (monoCLMℂ ω : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℂ)) =
      (monoCLMℂ (extDerivCLMℂ ω) : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] ℂ)) :=
  extDerivCLM_monoCLM ω

/-- The complex-linear exterior derivative does not enlarge the topological support of a test
form. -/
theorem tsupport_extDerivCLMℂ_subset (ω : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℂ)) :
    tsupport (extDerivCLMℂ ω : E → E [⋀^Fin (k + 1)]→L[ℝ] ℂ) ⊆ tsupport ω :=
  tsupport_extDerivCLM_subset ω

end ExtDerivComplex

end TestFunction

namespace Distribution

open TopologicalSpace ContinuousAlternatingMap MeasureTheory Set

section Currents

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A **complex current of dimension `r`** on an open set `Ω ⊆ E` is a continuous `ℂ`-linear
functional on smooth compactly supported complex `r`-forms on `Ω`. -/
abbrev CurrentDim (Ω : Opens E) (r : ℕ) : Type _ :=
  𝓓(Ω, E [⋀^Fin r]→L[ℝ] ℂ) →L[ℂ] ℂ

variable {Ω Ω' Ω'' : Opens E} {r : ℕ}

/-- Restriction of a complex current of dimension `r` from `Ω` to `Ω'` by precomposition with
`TestFunction.monoCLMℂ`. It is zero unless `Ω' ≤ Ω`. -/
noncomputable def currentRestrictCLM : CurrentDim Ω r →L[ℂ] CurrentDim Ω' r :=
  (TestFunction.monoCLMℂ :
    𝓓(Ω', E [⋀^Fin r]→L[ℝ] ℂ) →L[ℂ] 𝓓(Ω, E [⋀^Fin r]→L[ℝ] ℂ)).precomp ℂ

theorem currentRestrictCLM_def (T : CurrentDim Ω r) :
    (currentRestrictCLM T : CurrentDim Ω' r) = T.comp TestFunction.monoCLMℂ := by
  rfl

@[simp]
theorem currentRestrictCLM_apply (T : CurrentDim Ω r) (ω : 𝓓(Ω', E [⋀^Fin r]→L[ℝ] ℂ)) :
    (currentRestrictCLM T : CurrentDim Ω' r) ω = T (TestFunction.monoCLMℂ ω) := by
  rfl

@[simp]
theorem currentRestrictCLM_self (T : CurrentDim Ω r) :
    (currentRestrictCLM T : CurrentDim Ω r) = T := by
  ext ω
  simp

theorem currentRestrictCLM_comp (h₁ : Ω'' ≤ Ω') (h₂ : Ω' ≤ Ω) :
    (currentRestrictCLM : CurrentDim Ω' r →L[ℂ] CurrentDim Ω'' r).comp
        (currentRestrictCLM : CurrentDim Ω r →L[ℂ] CurrentDim Ω' r) =
      currentRestrictCLM := by
  ext T ω
  simp only [ContinuousLinearMap.comp_apply, currentRestrictCLM_apply]
  have hcomp := congrArg (fun L ↦ L ω) (TestFunction.monoCLMℂ_comp (F := E [⋀^Fin r]→L[ℝ] ℂ) h₁ h₂)
  simpa only [ContinuousLinearMap.comp_apply] using congrArg T hcomp

/-- The **boundary** `∂T = T ∘ d` of a complex current of dimension `r + 1` on `Ω`, as a
continuous `ℂ`-linear map to currents of dimension `r`. -/
noncomputable def currentBoundaryCLM : CurrentDim Ω (r + 1) →L[ℂ] CurrentDim Ω r :=
  (TestFunction.extDerivCLMℂ :
    𝓓(Ω, E [⋀^Fin r]→L[ℝ] ℂ) →L[ℂ] 𝓓(Ω, E [⋀^Fin (r + 1)]→L[ℝ] ℂ)).precomp ℂ

theorem currentBoundaryCLM_def (T : CurrentDim Ω (r + 1)) :
    currentBoundaryCLM T = T.comp TestFunction.extDerivCLMℂ := by
  rfl

@[simp]
theorem currentBoundaryCLM_apply (T : CurrentDim Ω (r + 1)) (ω : 𝓓(Ω, E [⋀^Fin r]→L[ℝ] ℂ)) :
    currentBoundaryCLM T ω = T (TestFunction.extDerivCLMℂ ω) := by
  rfl

/-- **`∂ ∘ ∂ = 0`** on complex currents. -/
@[simp]
theorem currentBoundaryCLM_currentBoundaryCLM (T : CurrentDim Ω (r + 2)) :
    currentBoundaryCLM (currentBoundaryCLM T) = 0 := by
  ext ω
  simp

/-- Restriction commutes with the current boundary operator. -/
@[simp]
theorem currentRestrictCLM_currentBoundaryCLM (T : CurrentDim Ω (r + 1)) :
    (currentRestrictCLM (currentBoundaryCLM T) : CurrentDim Ω' r) =
      currentBoundaryCLM (currentRestrictCLM T : CurrentDim Ω' (r + 1)) := by
  ext ω
  simp

/-- The **exterior derivative** `dT = (-1)^{dim E - r} ∂T` of a complex current of dimension
`r + 1` on `Ω`. -/
noncomputable def currentExtDerivCLM (Ω : Opens E) (r : ℕ) :
    CurrentDim Ω (r + 1) →L[ℂ] CurrentDim Ω r :=
  ((-1 : ℂ) ^ (Module.finrank ℝ E - r)) • currentBoundaryCLM

theorem currentExtDerivCLM_def (Ω : Opens E) (r : ℕ) :
    currentExtDerivCLM Ω r = ((-1 : ℂ) ^ (Module.finrank ℝ E - r)) • currentBoundaryCLM := by
  rfl

@[simp]
theorem currentExtDerivCLM_apply (T : CurrentDim Ω (r + 1)) (ω : 𝓓(Ω, E [⋀^Fin r]→L[ℝ] ℂ)) :
    currentExtDerivCLM Ω r T ω =
      (-1 : ℂ) ^ (Module.finrank ℝ E - r) * T (TestFunction.extDerivCLMℂ ω) := by
  rfl

/-- **`d ∘ d = 0`** on complex currents. -/
@[simp]
theorem currentExtDerivCLM_currentExtDerivCLM (T : CurrentDim Ω (r + 2)) :
    currentExtDerivCLM Ω r (currentExtDerivCLM Ω (r + 1) T) = 0 := by
  ext ω
  simp

/-- Restriction commutes with the current exterior derivative. -/
@[simp]
theorem currentRestrictCLM_currentExtDerivCLM (T : CurrentDim Ω (r + 1)) :
    (currentRestrictCLM (currentExtDerivCLM Ω r T) : CurrentDim Ω' r) =
      currentExtDerivCLM Ω' r (currentRestrictCLM T : CurrentDim Ω' (r + 1)) := by
  ext ω
  simp

end Currents

section Extensible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω Ω' : Opens E} {r : ℕ}

/-- A complex current `T` of dimension `r` on `Ω` is **extensible** if it is the restriction to
`Ω` of a global complex current `T'` of dimension `r` on `⊤ : Opens E`. -/
def IsExtensibleCurrent (T : CurrentDim Ω r) : Prop :=
  ∃ T' : CurrentDim (⊤ : Opens E) r, currentRestrictCLM T' = T

theorem isExtensibleCurrent_def (T : CurrentDim Ω r) :
    IsExtensibleCurrent T ↔ ∃ T' : CurrentDim (⊤ : Opens E) r, currentRestrictCLM T' = T :=
  Iff.rfl

@[simp]
theorem isExtensibleCurrent_iff (T : CurrentDim Ω r) :
    IsExtensibleCurrent T ↔ ∃ T' : CurrentDim (⊤ : Opens E) r, currentRestrictCLM T' = T :=
  Iff.rfl

theorem isExtensibleCurrent_zero : IsExtensibleCurrent (0 : CurrentDim Ω r) :=
  ⟨0, map_zero currentRestrictCLM⟩

theorem IsExtensibleCurrent.add {T₁ T₂ : CurrentDim Ω r}
    (h₁ : IsExtensibleCurrent T₁) (h₂ : IsExtensibleCurrent T₂) :
    IsExtensibleCurrent (T₁ + T₂) := by
  obtain ⟨T₁', rfl⟩ := h₁
  obtain ⟨T₂', rfl⟩ := h₂
  exact ⟨T₁' + T₂', map_add currentRestrictCLM T₁' T₂'⟩

theorem IsExtensibleCurrent.neg {T : CurrentDim Ω r} (h : IsExtensibleCurrent T) :
    IsExtensibleCurrent (-T) := by
  obtain ⟨T', rfl⟩ := h
  exact ⟨-T', map_neg currentRestrictCLM T'⟩

theorem IsExtensibleCurrent.sub {T₁ T₂ : CurrentDim Ω r}
    (h₁ : IsExtensibleCurrent T₁) (h₂ : IsExtensibleCurrent T₂) :
    IsExtensibleCurrent (T₁ - T₂) := by
  obtain ⟨T₁', rfl⟩ := h₁
  obtain ⟨T₂', rfl⟩ := h₂
  exact ⟨T₁' - T₂', map_sub currentRestrictCLM T₁' T₂'⟩

theorem IsExtensibleCurrent.smul {T : CurrentDim Ω r} (c : ℂ) (h : IsExtensibleCurrent T) :
    IsExtensibleCurrent (c • T) := by
  obtain ⟨T', rfl⟩ := h
  exact ⟨c • T', map_smul currentRestrictCLM c T'⟩

/-- The boundary of an extensible current is extensible. -/
theorem IsExtensibleCurrent.currentBoundaryCLM {T : CurrentDim Ω (r + 1)}
    (h : IsExtensibleCurrent T) :
    IsExtensibleCurrent (Distribution.currentBoundaryCLM T) := by
  obtain ⟨T', rfl⟩ := h
  exact ⟨Distribution.currentBoundaryCLM T', currentRestrictCLM_currentBoundaryCLM T'⟩

/-- The exterior derivative of an extensible current is extensible. -/
theorem IsExtensibleCurrent.currentExtDerivCLM {T : CurrentDim Ω (r + 1)}
    (h : IsExtensibleCurrent T) :
    IsExtensibleCurrent (Distribution.currentExtDerivCLM Ω r T) := by
  obtain ⟨T', rfl⟩ := h
  exact ⟨Distribution.currentExtDerivCLM ⊤ r T', currentRestrictCLM_currentExtDerivCLM T'⟩

/-- The `ℂ`-submodule of extensible currents of dimension `r` on `Ω`. -/
def extensibleCurrentSubmodule (Ω : Opens E) (r : ℕ) : Submodule ℂ (CurrentDim Ω r) where
  carrier := {T | IsExtensibleCurrent T}
  zero_mem' := isExtensibleCurrent_zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ h := h.smul c

@[simp]
theorem mem_extensibleCurrentSubmodule_iff {T : CurrentDim Ω r} :
    T ∈ extensibleCurrentSubmodule Ω r ↔ IsExtensibleCurrent T :=
  Iff.rfl

end Extensible

section Witnesses

private noncomputable def evalZeroFormCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E [⋀^Fin 0]→L[ℝ] ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun α ↦ α Fin.elim0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun α ↦ by simpa using α.le_opNorm Fin.elim0)

private noncomputable def constZeroFormCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ℝ →L[ℝ] (E [⋀^Fin 0]→L[ℝ] ℂ) :=
  (constOfIsEmptyLIE ℝ E ℂ (Fin 0)).toContinuousLinearMap.comp Complex.ofRealCLM

/-- Positive non-vacuity witness: the open half-line `{x ∈ ℝ¹ | x₀ > 0}` admits a nonzero
extensible `0`-current (the Dirac mass at `e₀`). -/
theorem exists_nonzero_isExtensibleCurrent :
    ∃ T : CurrentDim
        (⟨{x : EuclideanSpace ℝ (Fin 1) | 0 < x.ofLp 0},
          isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous⟩ :
          Opens (EuclideanSpace ℝ (Fin 1))) 0,
      T ≠ 0 ∧ IsExtensibleCurrent T := by
  let E := EuclideanSpace ℝ (Fin 1)
  let Ω : Opens E :=
    ⟨{x : E | 0 < x.ofLp 0},
      isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous⟩
  let x₀ : E := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let δ : CurrentDim (⊤ : Opens E) 0 :=
    (evalZeroFormCLM E).comp
      ((BoundedContinuousFunction.evalCLM ℂ x₀).comp
        (TestFunction.toBoundedContinuousFunctionCLM ℂ))
  refine ⟨currentRestrictCLM δ, ?_, ⟨δ, rfl⟩⟩
  intro hzero
  let ρ : ContDiffBump x₀ := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hsupp : tsupport (fun x : E ↦ ρ x) ⊆ (Ω : Set E) := by
    intro y hy
    have hball : y ∈ Metric.closedBall x₀ (1 / 2) := by
      simpa [ρ] using ρ.tsupport_eq.subset hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hball
    have hcoord : |y.ofLp 0 - 1| ≤ 1 / 2 := by
      have h1 := PiLp.norm_apply_le (y - x₀) (0 : Fin 1)
      have h2 : (y - x₀).ofLp 0 = y.ofLp 0 - 1 := rfl
      rw [h2, Real.norm_eq_abs] at h1
      exact h1.trans hball
    have hpos : 0 < y.ofLp 0 := by linarith [(abs_le.mp hcoord).1]
    exact hpos
  let φ : 𝓓(Ω, ℝ) := ⟨ρ, ρ.contDiff, ρ.hasCompactSupport, hsupp⟩
  let ω : 𝓓(Ω, E [⋀^Fin 0]→L[ℝ] ℂ) := TestFunction.postcompCLM (constZeroFormCLM E) φ
  have heval : (currentRestrictCLM δ : CurrentDim Ω 0) ω = 1 := by
    change (TestFunction.monoCLMℂ ω : 𝓓((⊤ : Opens E), E [⋀^Fin 0]→L[ℝ] ℂ)) x₀ Fin.elim0 = 1
    have h1 : ρ x₀ = 1 := ρ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    simp [ω, φ, constZeroFormCLM, h1]
  have h0 : (currentRestrictCLM δ : CurrentDim Ω 0) ω = 0 := by rw [hzero]; rfl
  rw [heval] at h0
  exact one_ne_zero h0

/-- Negative non-tautology witness: on the open half-line `{x ∈ ℝ¹ | x₀ > 0}`, the locally
integrable current `ω ↦ ∫ x, exp(1 / x₀) * ω(x)` is not extensible to `ℝ¹`. -/
theorem exists_not_isExtensibleCurrent :
    ∃ T : CurrentDim
        (⟨{x : EuclideanSpace ℝ (Fin 1) | 0 < x.ofLp 0},
          isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous⟩ :
          Opens (EuclideanSpace ℝ (Fin 1))) 0,
      ¬ IsExtensibleCurrent T := by
  open scoped Pointwise in
  let E := EuclideanSpace ℝ (Fin 1)
  let Ω : Opens E :=
    ⟨{x : E | 0 < x.ofLp 0},
      isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous⟩
  let g : E → ℂ := fun x ↦ (Real.exp (1 / x.ofLp 0) : ℂ)
  have hg_cont : ContinuousOn g (Ω : Set E) := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine Real.continuous_exp.comp_continuousOn ?_
    refine continuousOn_const.div (EuclideanSpace.proj (0 : Fin 1)).continuous.continuousOn ?_
    intro x hx
    exact ne_of_gt hx
  have hg_loc : LocallyIntegrableOn g (Ω : Set E) volume :=
    hg_cont.locallyIntegrableOn Ω.isOpen.measurableSet
  let B : (E [⋀^Fin 0]→L[ℝ] ℂ) →L[ℂ] ℂ →L[ℂ] ℂ :=
    (ContinuousLinearMap.mul ℂ ℂ).comp (evalZeroFormCLM E)
  let T : CurrentDim Ω 0 := TestFunction.integralAgainstBilinCLM B volume g
  refine ⟨T, ?_⟩
  rintro ⟨T', hT'⟩
  -- Restrict `T'` to a real scalar distribution on `⊤` for finite-order bounds on `closedBall 0 2`.
  let S : 𝓓'((⊤ : Opens E), ℂ) :=
    (T'.restrictScalars ℝ).comp (TestFunction.postcompCLM (constZeroFormCLM E))
  let K : Compacts E := ⟨Metric.closedBall (0 : E) 2, isCompact_closedBall 0 2⟩
  obtain ⟨N, C, _, hC, hbound⟩ :=
    Distribution.exists_norm_apply_le S (K := K) (Set.subset_univ _)
  -- Choose a fixed bump function at the origin and bound its derivatives up to order `N`.
  let ρ : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hρ_bdd : ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ i ≤ N, ∀ x : E, ‖iteratedFDeriv ℝ i ρ x‖ ≤ B₀ := by
    have h_each : ∀ i : Fin (N + 1), ∃ M : ℝ, ∀ x : E, ‖iteratedFDeriv ℝ i.val ρ x‖ ≤ M := by
      intro i
      have hcont : Continuous (fun x : E ↦ iteratedFDeriv ℝ i.val ρ x) :=
        ρ.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)
      have hsupp : HasCompactSupport (fun x : E ↦ iteratedFDeriv ℝ i.val ρ x) :=
        ρ.hasCompactSupport.iteratedFDeriv i.val
      exact hcont.bounded_above_of_compact_support hsupp
    choose M hM using h_each
    refine ⟨max 1 (Finset.univ.sup' Finset.univ_nonempty M), by positivity, fun i hi x ↦ ?_⟩
    have hle : M ⟨i, Nat.lt_succ_of_le hi⟩ ≤ Finset.univ.sup' Finset.univ_nonempty M :=
      Finset.le_sup' M (Finset.mem_univ _)
    exact (hM ⟨i, Nat.lt_succ_of_le hi⟩ x).trans (hle.trans (le_max_right _ _))
  obtain ⟨B₀, hB₀, hρ_deriv⟩ := hρ_bdd
  -- Measure of `closedBall 0 (1 / 4)` is strictly positive.
  let v₀ : ℝ := volume.real (Metric.closedBall (0 : E) (1 / 4))
  have hv₀ : 0 < v₀ := by
    have hpos : 0 < volume (Metric.closedBall (0 : E) (1 / 4)) :=
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num))).trans_le
        (measure_mono Metric.ball_subset_closedBall)
    have hfin : volume (Metric.closedBall (0 : E) (1 / 4)) ≠ ⊤ :=
      measure_closedBall_lt_top.ne
    exact ENNReal.toReal_pos hpos.ne' hfin
  -- Choose `u ≥ 1` large enough to violate the order-`N` polynomial bound against `exp u`.
  let u : ℝ :=
    max 1 ((C * B₀ * (3 : ℝ) ^ (N + 1) + 1) * ((N + 2).factorial : ℝ) / v₀)
  have hu1 : 1 ≤ u := le_max_left _ _
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  let a : ℝ := 1 / (3 * u)
  have ha_pos : 0 < a := by positivity
  have ha_le : a ≤ 1 / 2 := by
    rw [show a = 1 / (3 * u) from rfl, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hainv_ge : 1 ≤ a⁻¹ := by
    rw [one_le_inv₀ ha_pos]
    linarith
  let c : E := WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * a)
  let f : E → ℝ := fun x ↦ ρ (a⁻¹ • (x - c))
  have hf_contDiff : ContDiff ℝ (⊤ : ℕ∞) f :=
    ρ.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul a⁻¹)
  have hf_supp_ball : tsupport f ⊆ Metric.closedBall c (a / 2) := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro x hx
    have hne : ρ (a⁻¹ • (x - c)) ≠ 0 := hx
    have hmem : a⁻¹ • (x - c) ∈ Metric.closedBall (0 : E) (1 / 2) := by
      simpa [ρ] using ρ.tsupport_eq.subset (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ha_pos)] at hmem
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hmul := mul_le_mul_of_nonneg_left hmem ha_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul] at hmul
    linarith
  have hf_compact : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c (a / 2))
      ((subset_tsupport f).trans hf_supp_ball)
  have hball_sub_Ω : Metric.closedBall c (a / 2) ⊆ (Ω : Set E) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have h1 := PiLp.norm_apply_le (y - c) (0 : Fin 1)
    have h2 : (y - c).ofLp 0 = y.ofLp 0 - 2 * a := rfl
    rw [h2, Real.norm_eq_abs] at h1
    have hcoord : |y.ofLp 0 - 2 * a| ≤ a / 2 := h1.trans hy
    have hpos : 0 < y.ofLp 0 := by linarith [(abs_le.mp hcoord).1]
    exact hpos
  have hball_sub_K : Metric.closedBall c (a / 2) ⊆ (K : Set E) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    change y ∈ Metric.closedBall (0 : E) 2
    rw [Metric.mem_closedBall, dist_zero_right]
    have hc_norm : ‖c‖ = 2 * a := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      change Real.sqrt (‖2 * a‖ ^ 2) = 2 * a
      rw [Real.norm_eq_abs, sq_abs, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * a)]
    calc ‖y‖ = ‖(y - c) + c‖ := by abel_nf
      _ ≤ ‖y - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ a / 2 + 2 * a := by rw [hc_norm]; linarith
      _ ≤ 2 := by linarith
  -- Build the test functions on `⊤` and on `Ω`.
  let φ_top : 𝓓((⊤ : Opens E), ℝ) := ⟨f, hf_contDiff, hf_compact, Set.subset_univ _⟩
  let φ_Ω : 𝓓(Ω, ℝ) := ⟨f, hf_contDiff, hf_compact, hf_supp_ball.trans hball_sub_Ω⟩
  let ω_Ω : 𝓓(Ω, E [⋀^Fin 0]→L[ℝ] ℂ) := TestFunction.postcompCLM (constZeroFormCLM E) φ_Ω
  -- Upper bound on `‖S φ_top‖` from finite order `N` on `K`.
  have hderiv_le : ∀ i ≤ N, ∀ x : E, ‖iteratedFDeriv ℝ i φ_top x‖ ≤ a⁻¹ ^ N * B₀ := by
    intro i hi x
    let L : E →L[ℝ] E := a⁻¹ • ContinuousLinearMap.id ℝ E
    have hshift : iteratedFDeriv ℝ i (fun y ↦ ρ (L (y - c))) x =
        iteratedFDeriv ℝ i ((↑ρ : E → ℝ) ∘ L) (x - c) :=
      iteratedFDeriv_comp_sub (f := (↑ρ : E → ℝ) ∘ L) i c x
    change ‖iteratedFDeriv ℝ i (fun y ↦ ρ (L (y - c))) x‖ ≤ a⁻¹ ^ N * B₀
    rw [hshift, L.iteratedFDeriv_comp_right ρ.contDiff (x - c) (by exact_mod_cast le_top)]
    have hL_op : ‖L‖ ≤ a⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (inv_pos.mpr ha_pos).le fun v ↦ ?_
      simp [L, norm_smul, abs_of_pos ha_pos]
    have hnorm := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ i ρ (L (x - c))) (fun _ : Fin i ↦ L)
    calc ‖(iteratedFDeriv ℝ i ρ (L (x - c))).compContinuousLinearMap (fun _ : Fin i ↦ L)‖
        ≤ ‖iteratedFDeriv ℝ i ρ (L (x - c))‖ * ∏ _ : Fin i, ‖L‖ := hnorm
      _ ≤ B₀ * (a⁻¹ ^ i) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact mul_le_mul (hρ_deriv i hi _) (pow_le_pow_left₀ (norm_nonneg L) hL_op i)
            (pow_nonneg (norm_nonneg L) i) hB₀.le
      _ ≤ B₀ * (a⁻¹ ^ N) := by gcongr
      _ = a⁻¹ ^ N * B₀ := mul_comm _ _
  have hupper : ‖S φ_top‖ ≤ C * (a⁻¹ ^ N * B₀) :=
    hbound φ_top (hf_supp_ball.trans hball_sub_K) (a⁻¹ ^ N * B₀) (by positivity) hderiv_le
  -- Identify `S φ_top = T ω_Ω = ∫ x, f x * exp(1 / x₀)`.
  have hmono : (TestFunction.monoCLMℂ ω_Ω : 𝓓((⊤ : Opens E), E [⋀^Fin 0]→L[ℝ] ℂ)) =
      TestFunction.postcompCLM (constZeroFormCLM E) φ_top := by
    ext x : 1
    simp [ω_Ω, φ_Ω, φ_top]
  have hS_eq : S φ_top = T ω_Ω := by
    have h1 : S φ_top = T' (TestFunction.postcompCLM (constZeroFormCLM E) φ_top) := rfl
    rw [h1, ← hmono, ← currentRestrictCLM_apply T' ω_Ω, hT']
  have hB_eval : ∀ x : E, B (ω_Ω x) (g x) = ((f x * Real.exp (1 / x.ofLp 0) : ℝ) : ℂ) := by
    intro x
    change (constZeroFormCLM E (f x)) Fin.elim0 * g x = ((f x * Real.exp (1 / x.ofLp 0) : ℝ) : ℂ)
    have h0 : (constZeroFormCLM E (f x)) Fin.elim0 = (f x : ℂ) := rfl
    rw [h0, Complex.ofReal_mul]
  have hreal_int : Integrable (fun x : E ↦ f x * Real.exp (1 / x.ofLp 0)) volume := by
    have hci : Integrable (fun x : E ↦ B (ω_Ω x) (g x)) volume :=
      ω_Ω.integrable_bilin B hg_loc
    have hre : (fun x : E ↦ f x * Real.exp (1 / x.ofLp 0)) =
        fun x : E ↦ Complex.re (B (ω_Ω x) (g x)) := by
      funext x
      rw [hB_eval x, Complex.ofReal_re]
    rw [hre]
    exact Complex.reCLM.integrable_comp hci
  have hT_eval : T ω_Ω = Complex.ofReal (∫ x : E, f x * Real.exp (1 / x.ofLp 0)) := by
    rw [show T ω_Ω = TestFunction.integralAgainstBilinCLM B volume g ω_Ω from rfl,
      TestFunction.integralAgainstBilinCLM_eq_integral hg_loc]
    have hfun : (fun x : E ↦ B (ω_Ω x) (g x)) =
        fun x : E ↦ Complex.ofRealCLM (f x * Real.exp (1 / x.ofLp 0)) := by
      funext x
      exact hB_eval x
    rw [hfun, Complex.ofRealCLM.integral_comp_comm hreal_int]
    rfl
  -- Lower bound on `∫ x, f x * exp(1 / x₀)` via the inner ball `closedBall c (a / 4)`.
  have hnonneg : ∀ x : E, 0 ≤ f x * Real.exp (1 / x.ofLp 0) :=
    fun x ↦ mul_nonneg (ρ.nonneg' _) (Real.exp_pos _).le
  have hball_vol : volume.real (Metric.closedBall c (a / 4)) = a * v₀ := by
    have hset : Metric.closedBall c (a / 4) =
        (fun x : E ↦ x + c) '' ((a • ·) '' Metric.closedBall (0 : E) (1 / 4)) := by
      ext y
      simp only [Set.mem_image, Metric.mem_closedBall, dist_eq_norm, sub_zero]
      constructor
      · intro hy
        refine ⟨y - c, ⟨a⁻¹ • (y - c), ?_, ?_⟩, sub_add_cancel y c⟩
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha_pos)]
          have hmul := mul_le_mul_of_nonneg_left hy (inv_pos.mpr ha_pos).le
          have heq : a⁻¹ * (a / 4) = 1 / 4 := by field_simp
          linarith
        · rw [smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul]
      · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
        rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos]
        nlinarith
    have hmeas_trans :
        volume ((fun x : E ↦ x + c) '' ((a • ·) '' Metric.closedBall (0 : E) (1 / 4))) =
          volume ((a • ·) '' Metric.closedBall (0 : E) (1 / 4)) := by
      simp
    have hsmul_set : ((a • ·) '' Metric.closedBall (0 : E) (1 / 4)) =
        a • Metric.closedBall (0 : E) (1 / 4) := rfl
    rw [Measure.real, hset, hmeas_trans, hsmul_set, Measure.addHaar_smul,
      finrank_euclideanSpace_fin, pow_one, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg a), abs_of_pos ha_pos]
    rfl
  have hlower_int : a * v₀ * Real.exp u ≤ ∫ x : E, f x * Real.exp (1 / x.ofLp 0) := by
    have h1 : ∫ x in Metric.closedBall c (a / 4), Real.exp u ≤
        ∫ x in Metric.closedBall c (a / 4), f x * Real.exp (1 / x.ofLp 0) := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_closedBall_lt_top.ne))
        hreal_int.integrableOn Metric.isClosed_closedBall.measurableSet ?_
      intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      have hf1 : f y = 1 := by
        apply ρ.one_of_mem_closedBall
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr ha_pos)]
        have hmul := mul_le_mul_of_nonneg_left hy (inv_pos.mpr ha_pos).le
        have heq : a⁻¹ * (a / 4) = 1 / 4 := by field_simp
        change a⁻¹ * ‖y - c‖ ≤ 1 / 4
        linarith
      have hcoord : |y.ofLp 0 - 2 * a| ≤ a / 4 := by
        have h1' := PiLp.norm_apply_le (y - c) (0 : Fin 1)
        have h2' : (y - c).ofLp 0 = y.ofLp 0 - 2 * a := rfl
        rw [h2', Real.norm_eq_abs] at h1'
        exact h1'.trans hy
      have hy_pos : 0 < y.ofLp 0 := by linarith [(abs_le.mp hcoord).1]
      have hy_le : y.ofLp 0 ≤ 3 * a := by linarith [(abs_le.mp hcoord).2]
      have hinv : u ≤ 1 / y.ofLp 0 := by
        have hu_eq : u = 1 / (3 * a) := by
          dsimp [a]
          field_simp
        rw [hu_eq]
        exact one_div_le_one_div_of_le hy_pos hy_le
      rw [hf1, one_mul]
      exact Real.exp_le_exp.mpr hinv
    have h2 : ∫ x in Metric.closedBall c (a / 4), f x * Real.exp (1 / x.ofLp 0) ≤
        ∫ x : E, f x * Real.exp (1 / x.ofLp 0) :=
      setIntegral_le_integral hreal_int (Filter.Eventually.of_forall hnonneg)
    have hconst : ∫ _ in Metric.closedBall c (a / 4), Real.exp u = a * v₀ * Real.exp u := by
      rw [setIntegral_const, smul_eq_mul, hball_vol]
    linarith
  -- Combine lower and upper bounds to contradict the choice of `u`.
  have hnorm_S : ‖S φ_top‖ = ∫ x : E, f x * Real.exp (1 / x.ofLp 0) := by
    rw [hS_eq, hT_eval, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg hnonneg)]
  have hcomb : a * v₀ * Real.exp u ≤ C * (a⁻¹ ^ N * B₀) := by
    linarith [hlower_int, hupper, hnorm_S]
  have hainv_eq : a⁻¹ = 3 * u := by
    dsimp [a]
    field_simp
  have hpoly : v₀ * Real.exp u ≤ C * B₀ * (3 : ℝ) ^ (N + 1) * u ^ (N + 1) := by
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 3 * u)
    have hlhs : 3 * u * (a * v₀ * Real.exp u) = v₀ * Real.exp u := by
      dsimp [a]
      field_simp
    have hrhs : 3 * u * (C * (a⁻¹ ^ N * B₀)) = C * B₀ * (3 : ℝ) ^ (N + 1) * u ^ (N + 1) := by
      rw [hainv_eq, mul_pow, pow_succ, pow_succ]
      ring
    linarith
  have hexp_lb : u ^ (N + 2) / ((N + 2).factorial : ℝ) ≤ Real.exp u :=
    Real.pow_div_factorial_le_exp u hu_pos.le (N + 2)
  have hfact_pos : (0 : ℝ) < ((N + 2).factorial : ℝ) := by positivity
  have hkey : v₀ * (u ^ (N + 2) / ((N + 2).factorial : ℝ)) ≤
      C * B₀ * (3 : ℝ) ^ (N + 1) * u ^ (N + 1) :=
    (mul_le_mul_of_nonneg_left hexp_lb hv₀.le).trans hpoly
  have hu_pow_pos : (0 : ℝ) < u ^ (N + 1) := pow_pos hu_pos (N + 1)
  have hdiv : v₀ * u / ((N + 2).factorial : ℝ) ≤ C * B₀ * (3 : ℝ) ^ (N + 1) := by
    have hrew : v₀ * (u ^ (N + 2) / ((N + 2).factorial : ℝ)) =
        (v₀ * u / ((N + 2).factorial : ℝ)) * u ^ (N + 1) := by
      rw [show N + 2 = (N + 1) + 1 from rfl, pow_succ]
      ring
    rw [hrew] at hkey
    exact le_of_mul_le_mul_right hkey hu_pow_pos
  have hu_ge : (C * B₀ * (3 : ℝ) ^ (N + 1) + 1) * ((N + 2).factorial : ℝ) / v₀ ≤ u :=
    le_max_right _ _
  have hcontra : C * B₀ * (3 : ℝ) ^ (N + 1) + 1 ≤ v₀ * u / ((N + 2).factorial : ℝ) := by
    rw [le_div_iff₀ hfact_pos]
    have hmul := mul_le_mul_of_nonneg_left hu_ge hv₀.le
    have hsimp : v₀ * ((C * B₀ * (3 : ℝ) ^ (N + 1) + 1) * ((N + 2).factorial : ℝ) / v₀) =
        (C * B₀ * (3 : ℝ) ^ (N + 1) + 1) * ((N + 2).factorial : ℝ) := by
      field_simp
    linarith
  linarith

end Witnesses

section ClosedSupportAndCohomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth compactly supported complex `r`-forms on `⊤` whose topological support lies in
`closure Ω` (`A_c^r(cl Ω)`). -/
def closedSupportTestForms (Ω : Opens E) (r : ℕ) :
    Submodule ℂ 𝓓((⊤ : Opens E), E [⋀^Fin r]→L[ℝ] ℂ) where
  carrier := {φ | tsupport (φ : E → E [⋀^Fin r]→L[ℝ] ℂ) ⊆ closure (Ω : Set E)}
  zero_mem' := by simp
  add_mem' {φ ψ} hφ hψ :=
    (tsupport_add (φ : E → E [⋀^Fin r]→L[ℝ] ℂ) ψ).trans (Set.union_subset hφ hψ)
  smul_mem' c {φ} hφ :=
    (tsupport_smul_subset_right (fun _ : E ↦ c) (φ : E → E [⋀^Fin r]→L[ℝ] ℂ)).trans hφ

@[simp]
theorem mem_closedSupportTestForms_iff {Ω : Opens E} {r : ℕ}
    {φ : 𝓓((⊤ : Opens E), E [⋀^Fin r]→L[ℝ] ℂ)} :
    φ ∈ closedSupportTestForms Ω r ↔
      tsupport (φ : E → E [⋀^Fin r]→L[ℝ] ℂ) ⊆ closure (Ω : Set E) := by
  rfl

/-- The exterior derivative preserves `closedSupportTestForms Ω`. -/
theorem extDerivCLMℂ_mem_closedSupportTestForms {Ω : Opens E} {r : ℕ}
    {φ : 𝓓((⊤ : Opens E), E [⋀^Fin r]→L[ℝ] ℂ)} (hφ : φ ∈ closedSupportTestForms Ω r) :
    TestFunction.extDerivCLMℂ φ ∈ closedSupportTestForms Ω (r + 1) :=
  mem_closedSupportTestForms_iff.mpr
    ((TestFunction.tsupport_extDerivCLMℂ_subset φ).trans (mem_closedSupportTestForms_iff.mp hφ))

/-- A complex current `T` of dimension `r` on `Ω` is **closed** if `dT = 0` when `r = r' + 1`
(and automatically closed when `r = 0`). -/
def IsClosedCurrentDim {Ω : Opens E} {r : ℕ} (T : CurrentDim Ω r) : Prop :=
  match r with
  | 0 => True
  | r' + 1 => currentExtDerivCLM Ω r' T = 0

@[simp]
theorem isClosedCurrentDim_zero {Ω : Opens E} (T : CurrentDim Ω 0) :
    IsClosedCurrentDim T :=
  trivial

@[simp]
theorem isClosedCurrentDim_succ {Ω : Opens E} {r : ℕ} (T : CurrentDim Ω (r + 1)) :
    IsClosedCurrentDim T ↔ currentExtDerivCLM Ω r T = 0 :=
  Iff.rfl

theorem isClosedCurrentDim_zero_current {Ω : Opens E} {r : ℕ} :
    IsClosedCurrentDim (0 : CurrentDim Ω r) := by
  cases r with
  | zero => trivial
  | succ r' => exact map_zero (currentExtDerivCLM Ω r')

theorem IsClosedCurrentDim.add {Ω : Opens E} {r : ℕ} {T₁ T₂ : CurrentDim Ω r}
    (h₁ : IsClosedCurrentDim T₁) (h₂ : IsClosedCurrentDim T₂) :
    IsClosedCurrentDim (T₁ + T₂) := by
  cases r with
  | zero => trivial
  | succ r' =>
    change currentExtDerivCLM Ω r' (T₁ + T₂) = 0
    rw [map_add, h₁, h₂, add_zero]

theorem IsClosedCurrentDim.smul {Ω : Opens E} {r : ℕ} (c : ℂ) {T : CurrentDim Ω r}
    (h : IsClosedCurrentDim T) :
    IsClosedCurrentDim (c • T) := by
  cases r with
  | zero => trivial
  | succ r' =>
    change currentExtDerivCLM Ω r' (c • T) = 0
    rw [map_smul, h, smul_zero]

/-- Every exact current `dT` is closed. -/
theorem isClosedCurrentDim_currentExtDerivCLM {Ω : Opens E} {r : ℕ} (T : CurrentDim Ω (r + 1)) :
    IsClosedCurrentDim (currentExtDerivCLM Ω r T) := by
  cases r with
  | zero => trivial
  | succ r' => exact currentExtDerivCLM_currentExtDerivCLM T

/-- The `ℂ`-submodule of closed extensible currents of dimension `r` on `Ω`. -/
def extensibleClosedDimSubmodule (Ω : Opens E) (r : ℕ) : Submodule ℂ (CurrentDim Ω r) where
  carrier := {T | IsExtensibleCurrent T ∧ IsClosedCurrentDim T}
  zero_mem' := ⟨isExtensibleCurrent_zero, isClosedCurrentDim_zero_current⟩
  add_mem' h₁ h₂ := ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩
  smul_mem' c _ h := ⟨h.1.smul c, h.2.smul c⟩

@[simp]
theorem mem_extensibleClosedDimSubmodule_iff {Ω : Opens E} {r : ℕ} {T : CurrentDim Ω r} :
    T ∈ extensibleClosedDimSubmodule Ω r ↔ IsExtensibleCurrent T ∧ IsClosedCurrentDim T := by
  rfl

/-- The `ℂ`-submodule of exact extensible currents of dimension `r` on `Ω`, i.e., images under
`currentExtDerivCLM Ω r` of extensible currents of dimension `r + 1`. -/
noncomputable def extensibleExactDimSubmodule (Ω : Opens E) (r : ℕ) :
    Submodule ℂ (CurrentDim Ω r) :=
  LinearMap.range
    ((currentExtDerivCLM Ω r).toLinearMap.domRestrict (extensibleCurrentSubmodule Ω (r + 1)))

@[simp]
theorem mem_extensibleExactDimSubmodule_iff {Ω : Opens E} {r : ℕ} {T : CurrentDim Ω r} :
    T ∈ extensibleExactDimSubmodule Ω r ↔
      ∃ S : CurrentDim Ω (r + 1), IsExtensibleCurrent S ∧ currentExtDerivCLM Ω r S = T := by
  constructor
  · rintro ⟨⟨S, hS⟩, rfl⟩
    exact ⟨S, hS, rfl⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨⟨S, hS⟩, rfl⟩

/-- Every exact extensible current is closed and extensible. -/
theorem extensibleExactDimSubmodule_le_closed (Ω : Opens E) (r : ℕ) :
    extensibleExactDimSubmodule Ω r ≤ extensibleClosedDimSubmodule Ω r := by
  intro T hT
  obtain ⟨S, hS, rfl⟩ := mem_extensibleExactDimSubmodule_iff.mp hT
  exact ⟨hS.currentExtDerivCLM, isClosedCurrentDim_currentExtDerivCLM S⟩

/-- The `p`-th **extensible de Rham cohomology** `Ȟ^p(Ω)` of `Ω`, defined as the quotient of
closed extensible currents of dimension `dim E - p` by exact extensible currents of dimension
`dim E - p`. -/
abbrev ExtensibleDeRhamCohomology (Ω : Opens E) (p : ℕ) : Type _ :=
  extensibleClosedDimSubmodule Ω (Module.finrank ℝ E - p) ⧸
    (extensibleExactDimSubmodule Ω (Module.finrank ℝ E - p)).comap
      (extensibleClosedDimSubmodule Ω (Module.finrank ℝ E - p)).subtype

/-- Vanishing of the `p`-th extensible de Rham cohomology `Ȟ^p(Ω)` is equivalent to every
closed extensible current of dimension `dim E - p` being the exterior derivative of an extensible
current of dimension `dim E - p + 1`. -/
theorem subsingleton_extensibleDeRhamCohomology_iff (Ω : Opens E) (p : ℕ) :
    Subsingleton (ExtensibleDeRhamCohomology Ω p) ↔
      ∀ T : CurrentDim Ω (Module.finrank ℝ E - p),
        IsExtensibleCurrent T → IsClosedCurrentDim T →
          ∃ S : CurrentDim Ω (Module.finrank ℝ E - p + 1),
            IsExtensibleCurrent S ∧ currentExtDerivCLM Ω (Module.finrank ℝ E - p) S = T := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  constructor
  · intro h T hExt hClosed
    exact mem_extensibleExactDimSubmodule_iff.mp (h ⟨T, hExt, hClosed⟩)
  · rintro h ⟨T, hExt, hClosed⟩
    exact mem_extensibleExactDimSubmodule_iff.mpr (h T hExt hClosed)

end ClosedSupportAndCohomology

section StokesTop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Top-degree Stokes vanishing for complex test forms on `⊤`.** For any basis `b` of `E` of
size `k + 1` and any smooth compactly supported complex `k`-form `ω` on `⊤`, the integral of the
top-degree coefficient `(dω)(b)` against the Haar measure `b.addHaar` vanishes. -/
theorem integral_extDerivCLMℂ_top_eq_zero {k : ℕ} (b : Module.Basis (Fin (k + 1)) ℝ E)
    (ω : 𝓓((⊤ : Opens E), E [⋀^Fin k]→L[ℝ] ℂ)) :
    ∫ x, (TestFunction.extDerivCLMℂ ω x) b ∂b.addHaar = 0 := by
  have hpart (L : ℂ →L[ℝ] ℝ) :
      L (∫ x, (TestFunction.extDerivCLMℂ ω x) b ∂b.addHaar) = 0 := by
    let φ : E → E [⋀^Fin k]→L[ℝ] ℝ := fun x ↦ L.compContinuousAlternatingMap (ω x)
    let C : (E [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ) :=
      LinearMap.mkContinuous
        { toFun := fun α ↦ L.compContinuousAlternatingMap α
          map_add' := fun _ _ ↦ by ext v; simp
          map_smul' := fun r α ↦ by
            ext v
            simpa [Complex.real_smul] using L.map_smul r (α v) }
        ‖L‖
        (fun α ↦ by
          refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
          calc ‖L (α v)‖ ≤ ‖L‖ * ‖α v‖ := L.le_opNorm (α v)
            _ ≤ ‖L‖ * (‖α‖ * ∏ i, ‖v i‖) :=
              mul_le_mul_of_nonneg_left (α.le_opNorm v) (norm_nonneg L)
            _ = ‖L‖ * ‖α‖ * ∏ i, ‖v i‖ := by ring)
    have hφ_eq : φ = C ∘ (ω : E → E [⋀^Fin k]→L[ℝ] ℂ) := rfl
    have hφ_cd : ContDiff ℝ 1 φ :=
      C.contDiff.comp (ω.contDiff.of_le (by exact_mod_cast le_top))
    have hφ_supp : HasCompactSupport φ :=
      ω.hasCompactSupport.comp_left (map_zero C)
    have hzero : (∫ x, extDeriv φ x b ∂b.addHaar) = 0 :=
      (b.integral_extDeriv_eq_zero hφ_cd hφ_supp).2
    have hint : Integrable (fun x ↦ (TestFunction.extDerivCLMℂ ω x) b) b.addHaar := by
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · exact (TestFunction.extDerivCLMℂ ω).continuous.eval_const (⇑b)
      · exact (TestFunction.extDerivCLMℂ ω).hasCompactSupport.comp_left
          (g := fun A : E [⋀^Fin (k + 1)]→L[ℝ] ℂ ↦ A b) rfl
    rw [← L.integral_comp_comm hint]
    have hcongr : ∀ x, L ((TestFunction.extDerivCLMℂ ω x) b) = extDeriv φ x b := by
      intro x
      rw [TestFunction.extDerivCLMℂ_apply]
      have hd := L.extDeriv_compContinuousAlternatingMap
        (ω.contDiff.differentiable (by simp) x)
      exact (congrArg (fun A : E [⋀^Fin (k + 1)]→L[ℝ] ℝ ↦ A b) hd).symm
    simpa only [hcongr] using hzero
  exact Complex.ext (hpart Complex.reCLM) (hpart Complex.imCLM)

end StokesTop

end Distribution
