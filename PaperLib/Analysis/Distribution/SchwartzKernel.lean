module

public import PaperLib.Topology.TopologicalSpace.Bases.BundledOpens
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Distribution.Support
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.OpenPos
public import TauCeti.Analysis.Distribution.TestFunction.Lp
public import TauCeti.Analysis.Distribution.TestFunction.Prod

import Mathlib.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Distribution.Gluing
import TauCeti.Analysis.Distribution.LinearEquiv
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.SchwartzKernel
import TauCeti.Analysis.Distribution.TestFunction.TensorDensity

/-!
# The Global Schwartz Kernel Theorem on Open Products

This module establishes the global Schwartz kernel theorem for real-valued distributions on
products of open subsets of finite-dimensional real normed spaces, together with uniqueness on
separable test functions, regular and continuous integral-kernel representations, and concrete
non-vacuity witnesses on the real line.

## Main declarations

* `TestFunction.prodMul`: the separable tensor-product test function
  `(x, y) ↦ φ x * ψ y` in `𝓓(Ω₁ ×ˢ Ω₂, ℝ)`, defined via `TestFunction.prodSMulCLM`.
* `Distribution.eq_of_forall_prodSMulCLM`, `Distribution.eq_of_forall_prodMul`: uniqueness of
  distributions on `Ω₁ ×ˢ Ω₂` from agreement on separable test functions.
* `Distribution.HasLocalSeminormBound`, `Distribution.hasLocalSeminormBound_of_normedBilin`:
  local compact-support `C^k`-seminorm continuity condition for bilinear forms on
  `𝓓(Ω₁, ℝ) × 𝓓(Ω₂, ℝ)`, satisfied by every continuous normed-space bilinear pairing.
* `Distribution.existsUnique_schwartzKernel`, `Distribution.schwartzKernel`,
  `Distribution.schwartzKernelOfNormedBilin`: existence and uniqueness of the global Schwartz
  kernel `K : 𝓓'(Ω₁ ×ˢ Ω₂, ℝ)` representing `B`.
* `Distribution.ofFun_apply_prodMul`, `Distribution.ofFun_apply_prodMul_iterated`,
  `Distribution.ae_eq_of_forall_integral_prod_eq`, `Distribution.ae_eq_of_ofFun_eq`,
  `Distribution.eqOn_of_forall_integral_prod_eq`, `Distribution.eqOn_of_ofFun_eq`: regular
  `LocallyIntegrableOn` and continuous kernel representation and uniqueness.
* `Distribution.diagInnerBilin`, `Distribution.diagSchwartzKernel`,
  `Distribution.dsupport_diagSchwartzKernel_subset_diagonal`,
  `Distribution.diagSchwartzKernel_ne_zero`, `Distribution.exists_continuous_separable_kernel`:
  nontrivial singular and continuous kernel witnesses on `ℝ`.

## References

* Giovanni Covi, *Uniqueness for the fractional Calderón problem with quasilocal perturbations*,
  arXiv:2110.11063 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace TestFunction
open scoped ContDiff Distributions Topology

namespace TestFunction

section ProdMul

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {Ω₁ : Opens E₁} {Ω₂ : Opens E₂}

/-- The separable tensor-product test function `(x, y) ↦ φ x * ψ y` in `𝓓(Ω₁ ×ˢ Ω₂, ℝ)` formed
from `φ : 𝓓(Ω₁, ℝ)` and `ψ : 𝓓(Ω₂, ℝ)`. -/
def prodMul (φ : 𝓓(Ω₁, ℝ)) (ψ : 𝓓(Ω₂, ℝ)) : 𝓓(Ω₁ ×ˢ Ω₂, ℝ) :=
  prodSMulCLM ψ subset_rfl φ

/-- Definitional unfolding of `TestFunction.prodMul`. -/
theorem prodMul_def (φ : 𝓓(Ω₁, ℝ)) (ψ : 𝓓(Ω₂, ℝ)) :
    prodMul φ ψ = prodSMulCLM ψ subset_rfl φ := rfl

@[simp, grind =]
theorem prodMul_apply (φ : 𝓓(Ω₁, ℝ)) (ψ : 𝓓(Ω₂, ℝ)) (p : E₁ × E₂) :
    prodMul φ ψ p = φ p.1 * ψ p.2 := by
  rw [prodMul_def, prodSMulCLM_apply, smul_eq_mul, mul_comm]

@[simp]
theorem zero_prodMul (ψ : 𝓓(Ω₂, ℝ)) : prodMul (0 : 𝓓(Ω₁, ℝ)) ψ = 0 :=
  map_zero (prodSMulCLM ψ subset_rfl)

@[simp]
theorem prodMul_zero (φ : 𝓓(Ω₁, ℝ)) : prodMul φ (0 : 𝓓(Ω₂, ℝ)) = 0 := by ext p; simp

theorem add_prodMul (φ₁ φ₂ : 𝓓(Ω₁, ℝ)) (ψ : 𝓓(Ω₂, ℝ)) :
    prodMul (φ₁ + φ₂) ψ = prodMul φ₁ ψ + prodMul φ₂ ψ :=
  map_add (prodSMulCLM ψ subset_rfl) φ₁ φ₂

theorem prodMul_add (φ : 𝓓(Ω₁, ℝ)) (ψ₁ ψ₂ : 𝓓(Ω₂, ℝ)) :
    prodMul φ (ψ₁ + ψ₂) = prodMul φ ψ₁ + prodMul φ ψ₂ := by ext p; simp [mul_add]

theorem smul_prodMul (c : ℝ) (φ : 𝓓(Ω₁, ℝ)) (ψ : 𝓓(Ω₂, ℝ)) :
    prodMul (c • φ) ψ = c • prodMul φ ψ :=
  map_smul (prodSMulCLM ψ subset_rfl) c φ

theorem prodMul_smul (c : ℝ) (φ : 𝓓(Ω₁, ℝ)) (ψ : 𝓓(Ω₂, ℝ)) :
    prodMul φ (c • ψ) = c • prodMul φ ψ := by ext p; simp [mul_left_comm]

theorem monoCLM_prodMul {U₁ : Opens E₁} {U₂ : Opens E₂} (h₁ : U₁ ≤ Ω₁) (h₂ : U₂ ≤ Ω₂)
    (φ : 𝓓(U₁, ℝ)) (ψ : 𝓓(U₂, ℝ)) :
    (monoCLM ℝ (prodMul φ ψ) : 𝓓(Ω₁ ×ˢ Ω₂, ℝ)) =
      prodMul (monoCLM ℝ φ : 𝓓(Ω₁, ℝ)) (monoCLM ℝ ψ : 𝓓(Ω₂, ℝ)) := by
  have hprod : U₁ ×ˢ U₂ ≤ Ω₁ ×ˢ Ω₂ := Set.prod_mono h₁ h₂
  ext p; simp [monoCLM_apply, h₁, h₂, hprod]

end ProdMul

end TestFunction

namespace Distribution

open TopologicalSpace TestFunction
open scoped Distributions ContDiff

/-! ### Uniqueness on open products -/

section Uniqueness

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {Ω₁ : Opens E₁} {Ω₂ : Opens E₂}

/-- Two real-valued distributions on `Ω₁ ×ˢ Ω₂` that agree on every separable test function
`prodSMulCLM ψ subset_rfl φ` are equal. -/
theorem eq_of_forall_prodSMulCLM {K₁ K₂ : 𝓓'(Ω₁ ×ˢ Ω₂, ℝ)}
    (h : ∀ (φ : 𝓓(Ω₁, ℝ)) (ψ : 𝓓(Ω₂, ℝ)),
      K₁ (prodSMulCLM ψ subset_rfl φ) = K₂ (prodSMulCLM ψ subset_rfl φ)) :
    K₁ = K₂ :=
  TestFunction.ext_prodSMulCLM (V := Ω₁ ×ˢ Ω₂) rfl fun ψ φ ↦ h φ ψ

/-- Two real-valued distributions on `Ω₁ ×ˢ Ω₂` that agree on every separable test function
`prodMul φ ψ` are equal. -/
theorem eq_of_forall_prodMul {K₁ K₂ : 𝓓'(Ω₁ ×ˢ Ω₂, ℝ)}
    (h : ∀ (φ : 𝓓(Ω₁, ℝ)) (ψ : 𝓓(Ω₂, ℝ)), K₁ (prodMul φ ψ) = K₂ (prodMul φ ψ)) :
    K₁ = K₂ :=
  eq_of_forall_prodSMulCLM h

end Uniqueness

/-! ### Local seminorm bounds for bilinear forms -/

section SeminormBound

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {Ω₁ : Opens E₁} {Ω₂ : Opens E₂}

/-- A bilinear form `B : 𝓓(Ω₁, ℝ) →ₗ[ℝ] 𝓓(Ω₂, ℝ) →ₗ[ℝ] ℝ` satisfies `HasLocalSeminormBound B`
if on every pair of compact subsets `K₁ ⊆ Ω₁` and `K₂ ⊆ Ω₂` it is bounded by a constant multiple
of the product of two `C^k` supremum seminorms. This is separate/joint continuity on every
Fréchet step `𝓓_{K₁}(E₁, ℝ) × 𝓓_{K₂}(E₂, ℝ)`. -/
def HasLocalSeminormBound (B : 𝓓(Ω₁, ℝ) →ₗ[ℝ] 𝓓(Ω₂, ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ (K₁ : Compacts E₁) (hK₁ : (K₁ : Set E₁) ⊆ Ω₁) (K₂ : Compacts E₂) (hK₂ : (K₂ : Set E₂) ⊆ Ω₂),
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ (φ : 𝓓_{K₁}(E₁, ℝ)) (ψ : 𝓓_{K₂}(E₂, ℝ)),
      |B (ofSupportedIn hK₁ φ) (ofSupportedIn hK₂ ψ)| ≤
        C * ContDiffMapSupportedIn.supSeminorm ℝ E₁ ℝ ⊤ K₁ k φ *
          ContDiffMapSupportedIn.supSeminorm ℝ E₂ ℝ ⊤ K₂ k ψ

/-- Definitional unfolding of `Distribution.HasLocalSeminormBound`. -/
theorem hasLocalSeminormBound_def (B : 𝓓(Ω₁, ℝ) →ₗ[ℝ] 𝓓(Ω₂, ℝ) →ₗ[ℝ] ℝ) :
    HasLocalSeminormBound B =
      ∀ (K₁ : Compacts E₁) (hK₁ : (K₁ : Set E₁) ⊆ Ω₁)
        (K₂ : Compacts E₂) (hK₂ : (K₂ : Set E₂) ⊆ Ω₂),
        ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ (φ : 𝓓_{K₁}(E₁, ℝ)) (ψ : 𝓓_{K₂}(E₂, ℝ)),
          |B (ofSupportedIn hK₁ φ) (ofSupportedIn hK₂ ψ)| ≤
            C * ContDiffMapSupportedIn.supSeminorm ℝ E₁ ℝ ⊤ K₁ k φ *
              ContDiffMapSupportedIn.supSeminorm ℝ E₂ ℝ ⊤ K₂ k ψ :=
  rfl

@[grind =]
theorem hasLocalSeminormBound_iff {B : 𝓓(Ω₁, ℝ) →ₗ[ℝ] 𝓓(Ω₂, ℝ) →ₗ[ℝ] ℝ} :
    HasLocalSeminormBound B ↔
      ∀ (K₁ : Compacts E₁) (hK₁ : (K₁ : Set E₁) ⊆ Ω₁)
        (K₂ : Compacts E₂) (hK₂ : (K₂ : Set E₂) ⊆ Ω₂),
        ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ (φ : 𝓓_{K₁}(E₁, ℝ)) (ψ : 𝓓_{K₂}(E₂, ℝ)),
          |B (ofSupportedIn hK₁ φ) (ofSupportedIn hK₂ ψ)| ≤
            C * ContDiffMapSupportedIn.supSeminorm ℝ E₁ ℝ ⊤ K₁ k φ *
              ContDiffMapSupportedIn.supSeminorm ℝ E₂ ℝ ⊤ K₂ k ψ :=
  Iff.rfl

/-- Construction of the algebraic bilinear form `(φ, ψ) ↦ M (ι₁ φ) (ι₂ ψ)` induced by continuous
linear maps `ι₁ : 𝓓(Ω₁, ℝ) →L[ℝ] X₁`, `ι₂ : 𝓓(Ω₂, ℝ) →L[ℝ] X₂` into seminormed spaces and a
continuous bilinear form `M : X₁ →L[ℝ] X₂ →L[ℝ] ℝ`. -/
def normedBilin {X₁ X₂ : Type*} [SeminormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [SeminormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    (ι₁ : 𝓓(Ω₁, ℝ) →L[ℝ] X₁) (ι₂ : 𝓓(Ω₂, ℝ) →L[ℝ] X₂) (M : X₁ →L[ℝ] X₂ →L[ℝ] ℝ) :
    𝓓(Ω₁, ℝ) →ₗ[ℝ] 𝓓(Ω₂, ℝ) →ₗ[ℝ] ℝ :=
  M.toLinearMap₁₂.compl₁₂ ι₁.toLinearMap ι₂.toLinearMap

/-- Definitional unfolding of `Distribution.normedBilin`. -/
theorem normedBilin_def {X₁ X₂ : Type*} [SeminormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [SeminormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    (ι₁ : 𝓓(Ω₁, ℝ) →L[ℝ] X₁) (ι₂ : 𝓓(Ω₂, ℝ) →L[ℝ] X₂) (M : X₁ →L[ℝ] X₂ →L[ℝ] ℝ) :
    normedBilin ι₁ ι₂ M = M.toLinearMap₁₂.compl₁₂ ι₁.toLinearMap ι₂.toLinearMap :=
  rfl

@[simp, grind =]
theorem normedBilin_apply {X₁ X₂ : Type*} [SeminormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [SeminormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    (ι₁ : 𝓓(Ω₁, ℝ) →L[ℝ] X₁) (ι₂ : 𝓓(Ω₂, ℝ) →L[ℝ] X₂) (M : X₁ →L[ℝ] X₂ →L[ℝ] ℝ)
    (φ : 𝓓(Ω₁, ℝ)) (ψ : 𝓓(Ω₂, ℝ)) :
    normedBilin ι₁ ι₂ M φ ψ = M (ι₁ φ) (ι₂ ψ) :=
  rfl

/-- Every bilinear form factored through continuous linear maps into seminormed `ℝ`-spaces and a
continuous bilinear map satisfies `HasLocalSeminormBound`. -/
theorem hasLocalSeminormBound_of_normedBilin {X₁ X₂ : Type*}
    [SeminormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [SeminormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    (ι₁ : 𝓓(Ω₁, ℝ) →L[ℝ] X₁) (ι₂ : 𝓓(Ω₂, ℝ) →L[ℝ] X₂) (M : X₁ →L[ℝ] X₂ →L[ℝ] ℝ) :
    HasLocalSeminormBound (normedBilin ι₁ ι₂ M) := by
  intro K₁ hK₁ K₂ hK₂
  let L₁ : 𝓓_{K₁}(E₁, ℝ) →L[ℝ] X₁ := ι₁ ∘L ofSupportedInCLM ℝ hK₁
  let L₂ : 𝓓_{K₂}(E₂, ℝ) →L[ℝ] X₂ := ι₂ ∘L ofSupportedInCLM ℝ hK₂
  obtain ⟨s₁, C₁, -, hL₁⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℝ E₁ ℝ ⊤ K₁)
    ((normSeminorm ℝ X₁).comp L₁.toLinearMap) (continuous_norm.comp L₁.continuous)
  obtain ⟨s₂, C₂, -, hL₂⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℝ E₂ ℝ ⊤ K₂)
    ((normSeminorm ℝ X₂).comp L₂.toLinearMap) (continuous_norm.comp L₂.continuous)
  let k : ℕ := max (s₁.sup id) (s₂.sup id)
  have hs₁ : s₁ ⊆ Finset.Iic k := fun i hi ↦
    Finset.mem_Iic.2 ((Finset.le_sup (f := id) hi).trans (le_max_left _ _))
  have hs₂ : s₂ ⊆ Finset.Iic k := fun i hi ↦
    Finset.mem_Iic.2 ((Finset.le_sup (f := id) hi).trans (le_max_right _ _))
  refine ⟨‖M‖ * (C₁ : ℝ) * (C₂ : ℝ), k, by positivity, fun φ ψ ↦ ?_⟩
  have hsup₁ : s₁.sup (ContDiffMapSupportedIn.seminorm ℝ E₁ ℝ ⊤ K₁) φ ≤
      ContDiffMapSupportedIn.supSeminorm ℝ E₁ ℝ ⊤ K₁ k φ :=
    (Finset.sup_mono hs₁ :
      s₁.sup (ContDiffMapSupportedIn.seminorm ℝ E₁ ℝ ⊤ K₁) ≤
        ContDiffMapSupportedIn.supSeminorm ℝ E₁ ℝ ⊤ K₁ k) φ
  have hsup₂ : s₂.sup (ContDiffMapSupportedIn.seminorm ℝ E₂ ℝ ⊤ K₂) ψ ≤
      ContDiffMapSupportedIn.supSeminorm ℝ E₂ ℝ ⊤ K₂ k ψ :=
    (Finset.sup_mono hs₂ :
      s₂.sup (ContDiffMapSupportedIn.seminorm ℝ E₂ ℝ ⊤ K₂) ≤
        ContDiffMapSupportedIn.supSeminorm ℝ E₂ ℝ ⊤ K₂ k) ψ
  have hb₁ : ‖ι₁ (ofSupportedIn hK₁ φ)‖ ≤
      (C₁ : ℝ) * ContDiffMapSupportedIn.supSeminorm ℝ E₁ ℝ ⊤ K₁ k φ := by
    calc ‖ι₁ (ofSupportedIn hK₁ φ)‖
        = (normSeminorm ℝ X₁).comp L₁.toLinearMap φ := rfl
      _ ≤ (C₁ • s₁.sup (ContDiffMapSupportedIn.seminorm ℝ E₁ ℝ ⊤ K₁)) φ := hL₁ φ
      _ = (C₁ : ℝ) * s₁.sup (ContDiffMapSupportedIn.seminorm ℝ E₁ ℝ ⊤ K₁) φ := by
          rw [smul_apply, NNReal.smul_def, smul_eq_mul]
      _ ≤ (C₁ : ℝ) * ContDiffMapSupportedIn.supSeminorm ℝ E₁ ℝ ⊤ K₁ k φ := by gcongr
  have hb₂ : ‖ι₂ (ofSupportedIn hK₂ ψ)‖ ≤
      (C₂ : ℝ) * ContDiffMapSupportedIn.supSeminorm ℝ E₂ ℝ ⊤ K₂ k ψ := by
    calc ‖ι₂ (ofSupportedIn hK₂ ψ)‖
        = (normSeminorm ℝ X₂).comp L₂.toLinearMap ψ := rfl
      _ ≤ (C₂ • s₂.sup (ContDiffMapSupportedIn.seminorm ℝ E₂ ℝ ⊤ K₂)) ψ := hL₂ ψ
      _ = (C₂ : ℝ) * s₂.sup (ContDiffMapSupportedIn.seminorm ℝ E₂ ℝ ⊤ K₂) ψ := by
          rw [smul_apply, NNReal.smul_def, smul_eq_mul]
      _ ≤ (C₂ : ℝ) * ContDiffMapSupportedIn.supSeminorm ℝ E₂ ℝ ⊤ K₂ k ψ := by gcongr
  rw [normedBilin_apply, ← Real.norm_eq_abs]
  calc ‖M (ι₁ (ofSupportedIn hK₁ φ)) (ι₂ (ofSupportedIn hK₂ ψ))‖
      ≤ ‖M‖ * ‖ι₁ (ofSupportedIn hK₁ φ)‖ * ‖ι₂ (ofSupportedIn hK₂ ψ)‖ :=
        M.le_opNorm₂ _ _
    _ ≤ ‖M‖ * ((C₁ : ℝ) * ContDiffMapSupportedIn.supSeminorm ℝ E₁ ℝ ⊤ K₁ k φ) *
          ((C₂ : ℝ) * ContDiffMapSupportedIn.supSeminorm ℝ E₂ ℝ ⊤ K₂ k ψ) := by
        gcongr
    _ = ‖M‖ * (C₁ : ℝ) * (C₂ : ℝ) * ContDiffMapSupportedIn.supSeminorm ℝ E₁ ℝ ⊤ K₁ k φ *
          ContDiffMapSupportedIn.supSeminorm ℝ E₂ ℝ ⊤ K₂ k ψ := by ring

/-- Transport of `HasLocalSeminormBound` along continuous linear equivalences on the factors. -/
private theorem HasLocalSeminormBound.comp_transportTestFunction
    {E₁' E₂' : Type*} [NormedAddCommGroup E₁'] [NormedSpace ℝ E₁']
    [NormedAddCommGroup E₂'] [NormedSpace ℝ E₂']
    {Ω₁' : Opens E₁'} {Ω₂' : Opens E₂'}
    (e₁ : E₁' ≃L[ℝ] E₁) (h₁ : MapsTo e₁ Ω₁' Ω₁)
    (e₂ : E₂' ≃L[ℝ] E₂) (h₂ : MapsTo e₂ Ω₂' Ω₂)
    {B : 𝓓(Ω₁, ℝ) →ₗ[ℝ] 𝓓(Ω₂, ℝ) →ₗ[ℝ] ℝ} (hB : HasLocalSeminormBound B) :
    HasLocalSeminormBound
      (B.compl₁₂ (e₁.transportTestFunction ℝ h₁).toLinearMap
        (e₂.transportTestFunction ℝ h₂).toLinearMap) := by
  intro K₁' hK₁' K₂' hK₂'
  let K₁ : Compacts E₁ := K₁'.map e₁ e₁.continuous
  let K₂ : Compacts E₂ := K₂'.map e₂ e₂.continuous
  have hK₁ : (K₁ : Set E₁) ⊆ Ω₁ := by
    rw [Compacts.coe_map]
    exact image_subset_iff.2 fun x hx ↦ h₁ (hK₁' hx)
  have hK₂ : (K₂ : Set E₂) ⊆ Ω₂ := by
    rw [Compacts.coe_map]
    exact image_subset_iff.2 fun y hy ↦ h₂ (hK₂' hy)
  obtain ⟨C, k, hC, hCk⟩ := hB K₁ hK₁ K₂ hK₂
  let τ₁ := e₁.transportSupportedIn ℝ (n := ⊤) (F := ℝ) K₁'
  let τ₂ := e₂.transportSupportedIn ℝ (n := ⊤) (F := ℝ) K₂'
  have hc₁ : Continuous ((ContDiffMapSupportedIn.supSeminorm ℝ E₁ ℝ ⊤ K₁ k).comp τ₁.toLinearMap) :=
    ((ContDiffMapSupportedIn.withSeminorms' ℝ E₁ ℝ ⊤ K₁).continuous_seminorm k).comp τ₁.continuous
  have hc₂ : Continuous ((ContDiffMapSupportedIn.supSeminorm ℝ E₂ ℝ ⊤ K₂ k).comp τ₂.toLinearMap) :=
    ((ContDiffMapSupportedIn.withSeminorms' ℝ E₂ ℝ ⊤ K₂).continuous_seminorm k).comp τ₂.continuous
  obtain ⟨s₁, D₁, -, hτ₁⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℝ E₁' ℝ ⊤ K₁')
    ((ContDiffMapSupportedIn.supSeminorm ℝ E₁ ℝ ⊤ K₁ k).comp τ₁.toLinearMap) hc₁
  obtain ⟨s₂, D₂, -, hτ₂⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℝ E₂' ℝ ⊤ K₂')
    ((ContDiffMapSupportedIn.supSeminorm ℝ E₂ ℝ ⊤ K₂ k).comp τ₂.toLinearMap) hc₂
  let m : ℕ := max (s₁.sup id) (s₂.sup id)
  have hs₁ : s₁ ⊆ Finset.Iic m := fun i hi ↦
    Finset.mem_Iic.2 ((Finset.le_sup (f := id) hi).trans (le_max_left _ _))
  have hs₂ : s₂ ⊆ Finset.Iic m := fun i hi ↦
    Finset.mem_Iic.2 ((Finset.le_sup (f := id) hi).trans (le_max_right _ _))
  refine ⟨C * (D₁ : ℝ) * (D₂ : ℝ), m, by positivity, fun φ ψ ↦ ?_⟩
  have heq₁ : e₁.transportTestFunction ℝ h₁ (ofSupportedIn hK₁' φ) = ofSupportedIn hK₁ (τ₁ φ) := by
    ext x
    simp [τ₁, coe_ofSupportedIn, e₁.transportSupportedIn_apply]
  have heq₂ : e₂.transportTestFunction ℝ h₂ (ofSupportedIn hK₂' ψ) = ofSupportedIn hK₂ (τ₂ ψ) := by
    ext y
    simp [τ₂, coe_ofSupportedIn, e₂.transportSupportedIn_apply]
  have hsup₁ : s₁.sup (ContDiffMapSupportedIn.seminorm ℝ E₁' ℝ ⊤ K₁') φ ≤
      ContDiffMapSupportedIn.supSeminorm ℝ E₁' ℝ ⊤ K₁' m φ :=
    (Finset.sup_mono hs₁ :
      s₁.sup (ContDiffMapSupportedIn.seminorm ℝ E₁' ℝ ⊤ K₁') ≤
        ContDiffMapSupportedIn.supSeminorm ℝ E₁' ℝ ⊤ K₁' m) φ
  have hsup₂ : s₂.sup (ContDiffMapSupportedIn.seminorm ℝ E₂' ℝ ⊤ K₂') ψ ≤
      ContDiffMapSupportedIn.supSeminorm ℝ E₂' ℝ ⊤ K₂' m ψ :=
    (Finset.sup_mono hs₂ :
      s₂.sup (ContDiffMapSupportedIn.seminorm ℝ E₂' ℝ ⊤ K₂') ≤
        ContDiffMapSupportedIn.supSeminorm ℝ E₂' ℝ ⊤ K₂' m) ψ
  have hb₁ : ContDiffMapSupportedIn.supSeminorm ℝ E₁ ℝ ⊤ K₁ k (τ₁ φ) ≤
      (D₁ : ℝ) * ContDiffMapSupportedIn.supSeminorm ℝ E₁' ℝ ⊤ K₁' m φ := by
    calc ContDiffMapSupportedIn.supSeminorm ℝ E₁ ℝ ⊤ K₁ k (τ₁ φ)
        ≤ (D₁ • s₁.sup (ContDiffMapSupportedIn.seminorm ℝ E₁' ℝ ⊤ K₁')) φ := hτ₁ φ
      _ = (D₁ : ℝ) * s₁.sup (ContDiffMapSupportedIn.seminorm ℝ E₁' ℝ ⊤ K₁') φ := by
          rw [smul_apply, NNReal.smul_def, smul_eq_mul]
      _ ≤ (D₁ : ℝ) * ContDiffMapSupportedIn.supSeminorm ℝ E₁' ℝ ⊤ K₁' m φ := by gcongr
  have hb₂ : ContDiffMapSupportedIn.supSeminorm ℝ E₂ ℝ ⊤ K₂ k (τ₂ ψ) ≤
      (D₂ : ℝ) * ContDiffMapSupportedIn.supSeminorm ℝ E₂' ℝ ⊤ K₂' m ψ := by
    calc ContDiffMapSupportedIn.supSeminorm ℝ E₂ ℝ ⊤ K₂ k (τ₂ ψ)
        ≤ (D₂ • s₂.sup (ContDiffMapSupportedIn.seminorm ℝ E₂' ℝ ⊤ K₂')) ψ := hτ₂ ψ
      _ = (D₂ : ℝ) * s₂.sup (ContDiffMapSupportedIn.seminorm ℝ E₂' ℝ ⊤ K₂') ψ := by
          rw [smul_apply, NNReal.smul_def, smul_eq_mul]
      _ ≤ (D₂ : ℝ) * ContDiffMapSupportedIn.supSeminorm ℝ E₂' ℝ ⊤ K₂' m ψ := by gcongr
  rw [LinearMap.compl₁₂_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
    heq₁, heq₂]
  calc |B (ofSupportedIn hK₁ (τ₁ φ)) (ofSupportedIn hK₂ (τ₂ ψ))|
      ≤ C * ContDiffMapSupportedIn.supSeminorm ℝ E₁ ℝ ⊤ K₁ k (τ₁ φ) *
          ContDiffMapSupportedIn.supSeminorm ℝ E₂ ℝ ⊤ K₂ k (τ₂ ψ) := hCk _ _
    _ ≤ C * ((D₁ : ℝ) * ContDiffMapSupportedIn.supSeminorm ℝ E₁' ℝ ⊤ K₁' m φ) *
          ((D₂ : ℝ) * ContDiffMapSupportedIn.supSeminorm ℝ E₂' ℝ ⊤ K₂' m ψ) := by
        gcongr
    _ = C * (D₁ : ℝ) * (D₂ : ℝ) * ContDiffMapSupportedIn.supSeminorm ℝ E₁' ℝ ⊤ K₁' m φ *
          ContDiffMapSupportedIn.supSeminorm ℝ E₂' ℝ ⊤ K₂' m ψ := by ring

end SeminormBound

/-! ### Complexification and local coordinate Schwartz kernel -/

section LocalCoordKernel

variable {a b : Type*} [Fintype a] [Fintype b]

/-- Complexification of a real bilinear form on compactly supported smooth functions. -/
private def complexifySupportedInBilin {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {K₁ : Compacts E₁} {K₂ : Compacts E₂}
    (B₀ : 𝓓_{K₁}(E₁, ℝ) →ₗ[ℝ] 𝓓_{K₂}(E₂, ℝ) →ₗ[ℝ] ℝ) :
    𝓓_{K₁}(E₁, ℂ) →ₗ[ℂ] 𝓓_{K₂}(E₂, ℂ) →ₗ[ℂ] ℂ where
  toFun φ :=
    { toFun ψ :=
        let φr := ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.reCLM φ
        let φi := ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.imCLM φ
        let ψr := ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.reCLM ψ
        let ψi := ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.imCLM ψ
        ((B₀ φr ψr - B₀ φi ψi : ℝ) : ℂ) + Complex.I * ((B₀ φr ψi + B₀ φi ψr : ℝ) : ℂ)
      map_add' ψ₁ ψ₂ := by simp only [map_add, Complex.ofReal_sub, Complex.ofReal_add]; ring
      map_smul' c ψ := by
        have hre : ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.reCLM (c • ψ) =
            c.re • ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.reCLM ψ -
              c.im • ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.imCLM ψ := by ext y; simp
        have him : ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.imCLM (c • ψ) =
            c.re • ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.imCLM ψ +
              c.im • ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.reCLM ψ := by ext y; simp
        simp only [hre, him, map_sub, map_add, map_smul, RingHom.id_apply, smul_eq_mul,
          Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
        conv_rhs => rw [← Complex.re_add_im c]
        ring_nf; rw [Complex.I_sq]; ring }
  map_add' φ₁ φ₂ := LinearMap.ext fun ψ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
      Complex.ofReal_sub, Complex.ofReal_add]; ring
  map_smul' c φ := LinearMap.ext fun ψ ↦ by
    have hre : ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.reCLM (c • φ) =
        c.re • ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.reCLM φ -
          c.im • ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.imCLM φ := by ext x; simp
    have him : ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.imCLM (c • φ) =
        c.re • ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.imCLM φ +
          c.im • ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.reCLM φ := by ext x; simp
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, hre, him, map_sub, map_add,
      map_smul, RingHom.id_apply, smul_eq_mul, LinearMap.sub_apply, LinearMap.add_apply,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
    conv_rhs => rw [← Complex.re_add_im c]
    ring_nf; rw [Complex.I_sq]; ring

private theorem complexifySupportedInBilin_ofReal {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {K₁ : Compacts E₁} {K₂ : Compacts E₂}
    (B₀ : 𝓓_{K₁}(E₁, ℝ) →ₗ[ℝ] 𝓓_{K₂}(E₂, ℝ) →ₗ[ℝ] ℝ) (φ : 𝓓_{K₁}(E₁, ℝ)) (ψ : 𝓓_{K₂}(E₂, ℝ)) :
    complexifySupportedInBilin B₀
        (ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)
        (ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM ψ) = (B₀ φ ψ : ℂ) := by
  have hφr : ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.reCLM
      (ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ) = φ := by ext x; simp
  have hφi : ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.imCLM
      (ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ) = 0 := by ext x; simp
  have hψr : ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.reCLM
      (ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM ψ) = ψ := by ext y; simp
  have hψi : ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.imCLM
      (ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM ψ) = 0 := by ext y; simp
  simp [complexifySupportedInBilin, hφr, hφi, hψr, hψi]

private theorem supSeminorm_postcompCLM_le {E F F' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {K : Compacts E} (L : F →L[ℝ] F') (hL : ‖L‖ ≤ 1) (k : ℕ) (φ : 𝓓_{K}(E, F)) :
    ContDiffMapSupportedIn.supSeminorm ℝ E F' ⊤ K k
        (ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) L φ) ≤
      ContDiffMapSupportedIn.supSeminorm ℂ E F ⊤ K k φ := by
  refine Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun i hi ↦ ?_
  calc N[ℝ; F']_{K, i} (ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) L φ)
      ≤ ‖L‖ * N[ℝ; F]_{K, i} φ := ContDiffMapSupportedIn.seminorm_postcompLM_le ℝ L φ
    _ ≤ 1 * N[ℝ; F]_{K, i} φ := mul_le_mul_of_nonneg_right hL (apply_nonneg _ _)
    _ = N[ℂ; F]_{K, i} φ := by
        rw [one_mul]
        rfl
    _ ≤ ContDiffMapSupportedIn.supSeminorm ℂ E F ⊤ K k φ :=
        Seminorm.le_finset_sup_apply hi

private theorem norm_complexifySupportedInBilin_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {K₁ : Compacts E₁} {K₂ : Compacts E₂}
    (B₀ : 𝓓_{K₁}(E₁, ℝ) →ₗ[ℝ] 𝓓_{K₂}(E₂, ℝ) →ₗ[ℝ] ℝ)
    {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hB₀ : ∀ φ ψ, |B₀ φ ψ| ≤
      C * ContDiffMapSupportedIn.supSeminorm ℝ E₁ ℝ ⊤ K₁ k φ *
        ContDiffMapSupportedIn.supSeminorm ℝ E₂ ℝ ⊤ K₂ k ψ)
    (φ : 𝓓_{K₁}(E₁, ℂ)) (ψ : 𝓓_{K₂}(E₂, ℂ)) :
    ‖complexifySupportedInBilin B₀ φ ψ‖ ≤
      (4 * C) * ContDiffMapSupportedIn.supSeminorm ℂ E₁ ℂ ⊤ K₁ k φ *
        ContDiffMapSupportedIn.supSeminorm ℂ E₂ ℂ ⊤ K₂ k ψ := by
  let S₁ := ContDiffMapSupportedIn.supSeminorm ℂ E₁ ℂ ⊤ K₁ k φ
  let S₂ := ContDiffMapSupportedIn.supSeminorm ℂ E₂ ℂ ⊤ K₂ k ψ
  have hpart (L₁ L₂ : ℂ →L[ℝ] ℝ) (hL₁ : ‖L₁‖ ≤ 1) (hL₂ : ‖L₂‖ ≤ 1) :
      |B₀ (ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) L₁ φ)
          (ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) L₂ ψ)| ≤ C * S₁ * S₂ := by
    have h₁ := supSeminorm_postcompCLM_le L₁ hL₁ k φ
    have h₂ := supSeminorm_postcompCLM_le L₂ hL₂ k ψ
    exact (hB₀ _ _).trans (by gcongr)
  have hrr := hpart Complex.reCLM Complex.reCLM Complex.reCLM_norm.le Complex.reCLM_norm.le
  have hii := hpart Complex.imCLM Complex.imCLM Complex.imCLM_norm.le Complex.imCLM_norm.le
  have hri := hpart Complex.reCLM Complex.imCLM Complex.reCLM_norm.le Complex.imCLM_norm.le
  have hir := hpart Complex.imCLM Complex.reCLM Complex.imCLM_norm.le Complex.reCLM_norm.le
  dsimp [complexifySupportedInBilin]
  calc ‖((B₀ _ _ - B₀ _ _ : ℝ) : ℂ) + Complex.I * ((B₀ _ _ + B₀ _ _ : ℝ) : ℂ)‖
      ≤ ‖((B₀ _ _ - B₀ _ _ : ℝ) : ℂ)‖ + ‖Complex.I * ((B₀ _ _ + B₀ _ _ : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ = |B₀ _ _ - B₀ _ _| + |B₀ _ _ + B₀ _ _| := by
        rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (|B₀ _ _| + |B₀ _ _|) + (|B₀ _ _| + |B₀ _ _|) :=
        add_le_add (abs_sub _ _) (abs_add_le _ _)
    _ ≤ (C * S₁ * S₂ + C * S₁ * S₂) + (C * S₁ * S₂ + C * S₁ * S₂) := by gcongr
    _ = (4 * C) * S₁ * S₂ := by ring

/-- On a rectangle of open balls of radii `< 1 / 6` whose double closed balls lie inside
`Ω₁, Ω₂ ⊆ ℝ^a, ℝ^b`, a locally seminorm-bounded bilinear form admits a local Schwartz kernel. -/
private theorem exists_local_schwartzKernel_ball
    {Ω₁ : Opens (a → ℝ)} {Ω₂ : Opens (b → ℝ)}
    {B : 𝓓(Ω₁, ℝ) →ₗ[ℝ] 𝓓(Ω₂, ℝ) →ₗ[ℝ] ℝ} (hB : HasLocalSeminormBound B)
    {x : a → ℝ} {r₁ : ℝ} (hr₁0 : 0 < r₁) (hr₁ : r₁ < 1 / 6)
    (hxΩ : closedBall x (2 * r₁) ⊆ Ω₁)
    {y : b → ℝ} {r₂ : ℝ} (hr₂0 : 0 < r₂) (hr₂ : r₂ < 1 / 6)
    (hyΩ : closedBall y (2 * r₂) ⊆ Ω₂) :
    let U₁ : Opens (a → ℝ) := ⟨ball x r₁, isOpen_ball⟩
    let U₂ : Opens (b → ℝ) := ⟨ball y r₂, isOpen_ball⟩
    ∃ T : 𝓓'(U₁ ×ˢ U₂, ℝ), ∀ (φ : 𝓓(U₁, ℝ)) (ψ : 𝓓(U₂, ℝ)),
      T (prodMul φ ψ) = B (monoCLM ℝ φ) (monoCLM ℝ ψ) := by
  intro U₁ U₂
  have hU₁Ω : U₁ ≤ Ω₁ := ball_subset_closedBall.trans ((closedBall_subset_closedBall
    (by linarith)).trans hxΩ)
  have hU₂Ω : U₂ ≤ Ω₂ := ball_subset_closedBall.trans ((closedBall_subset_closedBall
    (by linarith)).trans hyΩ)
  let K₁' : Compacts (a → ℝ) := ⟨closedBall x (2 * r₁), isCompact_closedBall x (2 * r₁)⟩
  let K₂' : Compacts (b → ℝ) := ⟨closedBall y (2 * r₂), isCompact_closedBall y (2 * r₂)⟩
  have htr₁ : ∀ z ∈ K₁', ∀ ℓ : a → ℤ, z + (fun i ↦ (ℓ i : ℝ)) ∈ K₁' → ℓ = 0 := by
    intro z hz ℓ hzℓ
    refine UnitAddTorus.eq_zero_of_add_mem_of_diam_lt_one isBounded_closedBall ?_ hz hzℓ
    exact (diam_closedBall (by positivity)).trans_lt (by linarith)
  have htr₂ : ∀ w ∈ K₂', ∀ ℓ : b → ℤ, w + (fun i ↦ (ℓ i : ℝ)) ∈ K₂' → ℓ = 0 := by
    intro w hw ℓ hwℓ
    refine UnitAddTorus.eq_zero_of_add_mem_of_diam_lt_one isBounded_closedBall ?_ hw hwℓ
    exact (diam_closedBall (by positivity)).trans_lt (by linarith)
  -- Restrict and complexify `B` on `K₁' × K₂'`.
  let B₀ : 𝓓_{K₁'}(a → ℝ, ℝ) →ₗ[ℝ] 𝓓_{K₂'}(b → ℝ, ℝ) →ₗ[ℝ] ℝ :=
    B.compl₁₂ (ofSupportedInCLM ℝ hxΩ).toLinearMap (ofSupportedInCLM ℝ hyΩ).toLinearMap
  obtain ⟨C, k, hC, hCk⟩ := hB K₁' hxΩ K₂' hyΩ
  let BC := complexifySupportedInBilin B₀
  have hBC : ∃ (C' : ℝ) (k' : ℕ), ∀ φ ψ, ‖BC φ ψ‖ ≤
      C' * ContDiffMapSupportedIn.supSeminorm ℂ _ ℂ ⊤ K₁' k' φ *
        ContDiffMapSupportedIn.supSeminorm ℂ _ ℂ ⊤ K₂' k' ψ :=
    ⟨4 * C, k, fun φ ψ ↦ norm_complexifySupportedInBilin_le B₀ hC hCk φ ψ⟩
  -- Intermediate compact balls `M₁ ×ˢ M₂` containing `U₁ ×ˢ U₂` inside `interior (K₁' ×ˢ K₂')`.
  let M₁ : Compacts (a → ℝ) :=
    ⟨closedBall x (3 * r₁ / 2), isCompact_closedBall x (3 * r₁ / 2)⟩
  let M₂ : Compacts (b → ℝ) :=
    ⟨closedBall y (3 * r₂ / 2), isCompact_closedBall y (3 * r₂ / 2)⟩
  have hM₁ : (M₁ : Set (a → ℝ)) ⊆ interior (K₁' : Set (a → ℝ)) :=
    (closedBall_subset_ball (ε₂ := 7 * r₁ / 4) (by linarith)).trans <|
      interior_maximal (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith))) isOpen_ball
  have hM₂ : (M₂ : Set (b → ℝ)) ⊆ interior (K₂' : Set (b → ℝ)) :=
    (closedBall_subset_ball (ε₂ := 7 * r₂ / 4) (by linarith)).trans <|
      interior_maximal (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith))) isOpen_ball
  obtain ⟨TM, hTM_tensor, -⟩ :=
    LinearMap.exists_schwartzKernel_supportedIn BC hBC htr₁ htr₂ hM₁ hM₂
  have hsubM₁ : (U₁ : Set (a → ℝ)) ⊆ M₁ :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hsubM₂ : (U₂ : Set (b → ℝ)) ⊆ M₂ :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hsubM : (U₁ ×ˢ U₂ : Set ((a → ℝ) × (b → ℝ))) ⊆ M₁ ×ˢ M₂ :=
    Set.prod_mono hsubM₁ hsubM₂
  let TR : 𝓓_{M₁ ×ˢ M₂}((a → ℝ) × (b → ℝ), ℝ) →L[ℝ] ℝ :=
    Complex.reCLM ∘L TM.restrictScalars ℝ ∘L
      ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
  let toFun : 𝓓(U₁ ×ˢ U₂, ℝ) → ℝ := fun Φ ↦
    TR (.of_support_subset Φ.contDiff ((subset_tsupport _).trans (Φ.tsupport_subset.trans hsubM)))
  let T : 𝓓(U₁ ×ˢ U₂, ℝ) →L[ℝ] ℝ := TestFunction.limitCLM ℝ toFun
    (fun L hLU ↦ TR ∘L ContDiffMapSupportedIn.monoCLM ℝ)
    (fun L hLU f ↦ by
      have hLM : L ≤ M₁ ×ˢ M₂ := hLU.trans hsubM
      dsimp [toFun]
      congr 1
      ext p
      simp [ContDiffMapSupportedIn.monoCLM_apply, hLM])
  refine ⟨T, fun φ ψ ↦ ?_⟩
  let φM : 𝓓_{M₁}(a → ℝ, ℝ) :=
    .of_support_subset φ.contDiff ((subset_tsupport _).trans (φ.tsupport_subset.trans hsubM₁))
  let ψM : 𝓓_{M₂}(b → ℝ, ℝ) :=
    .of_support_subset ψ.contDiff ((subset_tsupport _).trans (ψ.tsupport_subset.trans hsubM₂))
  let φC : 𝓓_{M₁}(a → ℝ, ℂ) :=
    ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φM
  let ψC : 𝓓_{M₂}(b → ℝ, ℂ) :=
    ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM ψM
  have hprod_eq : ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
      (.of_support_subset (prodMul φ ψ).contDiff
        ((subset_tsupport _).trans ((prodMul φ ψ).tsupport_subset.trans hsubM)) :
          𝓓_{M₁ ×ˢ M₂}((a → ℝ) × (b → ℝ), ℝ)) = φC.tensor ψC := by
    ext p
    simp [φC, ψC, φM, ψM]
  have hmono₁ : ContDiffMapSupportedIn.monoCLM ℂ φC =
      ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
        (ContDiffMapSupportedIn.monoCLM ℝ φM : 𝓓_{K₁'}(a → ℝ, ℝ)) := by
    have hle₁ : M₁ ≤ K₁' := hM₁.trans interior_subset
    ext x
    simp [φC, ContDiffMapSupportedIn.monoCLM_apply, hle₁]
  have hmono₂ : ContDiffMapSupportedIn.monoCLM ℂ ψC =
      ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
        (ContDiffMapSupportedIn.monoCLM ℝ ψM : 𝓓_{K₂'}(b → ℝ, ℝ)) := by
    have hle₂ : M₂ ≤ K₂' := hM₂.trans interior_subset
    ext y
    simp [ψC, ContDiffMapSupportedIn.monoCLM_apply, hle₂]
  have hφ_eq : ofSupportedIn (K := K₁') hxΩ (ContDiffMapSupportedIn.monoCLM ℝ φM) =
      (monoCLM ℝ φ : 𝓓(Ω₁, ℝ)) := by
    have hle₁ : M₁ ≤ K₁' := hM₁.trans interior_subset
    ext x
    simp [φM, ContDiffMapSupportedIn.monoCLM_apply, monoCLM_apply, hle₁, hU₁Ω]
  have hψ_eq : ofSupportedIn (K := K₂') hyΩ (ContDiffMapSupportedIn.monoCLM ℝ ψM) =
      (monoCLM ℝ ψ : 𝓓(Ω₂, ℝ)) := by
    have hle₂ : M₂ ≤ K₂' := hM₂.trans interior_subset
    ext y
    simp [ψM, ContDiffMapSupportedIn.monoCLM_apply, monoCLM_apply, hle₂, hU₂Ω]
  change toFun (prodMul φ ψ) = B (monoCLM ℝ φ) (monoCLM ℝ ψ)
  dsimp [toFun, TR]
  rw [hprod_eq, hTM_tensor, hmono₁, hmono₂]
  change (BC _ _).re = _
  rw [complexifySupportedInBilin_ofReal, Complex.ofReal_re]
  simp only [B₀, LinearMap.compl₁₂_apply, ContinuousLinearMap.coe_coe, coe_ofSupportedInCLM,
    hφ_eq, hψ_eq]

/-- Existence of the global Schwartz kernel on open subsets of finite-dimensional coordinate
spaces `a → ℝ` and `b → ℝ`. -/
private theorem exists_schwartzKernel_coord
    {Ω₁ : Opens (a → ℝ)} {Ω₂ : Opens (b → ℝ)}
    {B : 𝓓(Ω₁, ℝ) →ₗ[ℝ] 𝓓(Ω₂, ℝ) →ₗ[ℝ] ℝ} (hB : HasLocalSeminormBound B) :
    ∃ K : 𝓓'(Ω₁ ×ˢ Ω₂, ℝ), ∀ (φ : 𝓓(Ω₁, ℝ)) (ψ : 𝓓(Ω₂, ℝ)),
      K (prodMul φ ψ) = B φ ψ := by
  classical
  -- For each `p = (x, y) ∈ Ω₁ ×ˢ Ω₂`, choose radii `0 < r₁, r₂ < 1 / 6` with `closedBall` in `Ωᵢ`.
  have hrad₁ (x : Ω₁) : ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ < 1 / 6 ∧ closedBall x.val (2 * r₁) ⊆ Ω₁ := by
    obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.1 Ω₁.isOpen x.val x.property
    let r₁ := min (δ / 4) (1 / 12)
    have hr₁0 : 0 < r₁ := lt_min (by positivity) (by norm_num)
    refine ⟨r₁, hr₁0, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
    exact (closedBall_subset_ball (by
      have : r₁ ≤ δ / 4 := min_le_left _ _
      linarith)).trans hδ
  have hrad₂ (y : Ω₂) : ∃ r₂ : ℝ, 0 < r₂ ∧ r₂ < 1 / 6 ∧ closedBall y.val (2 * r₂) ⊆ Ω₂ := by
    obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.1 Ω₂.isOpen y.val y.property
    let r₂ := min (δ / 4) (1 / 12)
    have hr₂0 : 0 < r₂ := lt_min (by positivity) (by norm_num)
    refine ⟨r₂, hr₂0, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
    exact (closedBall_subset_ball (by
      have : r₂ ≤ δ / 4 := min_le_left _ _
      linarith)).trans hδ
  choose r₁ hr₁0 hr₁lt hball₁ using hrad₁
  choose r₂ hr₂0 hr₂lt hball₂ using hrad₂
  let U₁ (x : Ω₁) : Opens (a → ℝ) := ⟨ball x.val (r₁ x), isOpen_ball⟩
  let U₂ (y : Ω₂) : Opens (b → ℝ) := ⟨ball y.val (r₂ y), isOpen_ball⟩
  let W (p : Ω₁ × Ω₂) : Opens ((a → ℝ) × (b → ℝ)) := U₁ p.1 ×ˢ U₂ p.2
  have hU₁Ω (x : Ω₁) : U₁ x ≤ Ω₁ :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall
      (by linarith [hr₁0 x])).trans (hball₁ x))
  have hU₂Ω (y : Ω₂) : U₂ y ≤ Ω₂ :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall
      (by linarith [hr₂0 y])).trans (hball₂ y))
  have hcover : (⨆ p : Ω₁ × Ω₂, W p) = Ω₁ ×ˢ Ω₂ := by
    refine Opens.ext (Set.ext fun ⟨x, y⟩ ↦ ?_)
    rw [SetLike.mem_coe, Opens.mem_iSup, SetLike.mem_coe,
      PaperLib.TopologicalSpace.Opens.mem_prod]
    refine ⟨fun ⟨p, hx, hy⟩ ↦ ⟨hU₁Ω p.1 hx, hU₂Ω p.2 hy⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), mem_ball_self (hr₁0 ⟨x, hx⟩), mem_ball_self (hr₂0 ⟨y, hy⟩)⟩
  have hloc_ex (p : Ω₁ × Ω₂) :
      ∃ T : 𝓓'(W p, ℝ), ∀ (φ : 𝓓(U₁ p.1, ℝ)) (ψ : 𝓓(U₂ p.2, ℝ)),
        T (prodMul φ ψ) = B (monoCLM ℝ φ) (monoCLM ℝ ψ) :=
    exists_local_schwartzKernel_ball hB (hr₁0 p.1) (hr₁lt p.1) (hball₁ p.1)
      (hr₂0 p.2) (hr₂lt p.2) (hball₂ p.2)
  choose Tloc hTloc using hloc_ex
  -- Convert `Tloc p : 𝓓'(W p, ℝ)` to `𝓓(W p, ℝ) →L[ℝ] ℝ` for `existsUnique_gluing`.
  let Tclm (p : Ω₁ × Ω₂) : 𝓓(W p, ℝ) →L[ℝ] ℝ := (Tloc p : 𝓓(W p, ℝ) →L[ℝ] ℝ)
  have hoverlap (p q : Ω₁ × Ω₂) (Φ : 𝓓(W p ⊓ W q, ℝ)) :
      Tclm p (monoCLM ℝ Φ) = Tclm q (monoCLM ℝ Φ) := by
    let I₁ : Opens (a → ℝ) := U₁ p.1 ⊓ U₁ q.1
    let I₂ : Opens (b → ℝ) := U₂ p.2 ⊓ U₂ q.2
    have hWp : W p ⊓ W q = I₁ ×ˢ I₂ := PaperLib.TopologicalSpace.Opens.prod_inf_prod _ _ _ _
    let L₁ : 𝓓(I₁ ×ˢ I₂, ℝ) →L[ℝ] ℝ :=
      Tclm p ∘L (monoCLM ℝ : 𝓓(I₁ ×ˢ I₂, ℝ) →L[ℝ] 𝓓(W p, ℝ))
    let L₂ : 𝓓(I₁ ×ˢ I₂, ℝ) →L[ℝ] ℝ :=
      Tclm q ∘L (monoCLM ℝ : 𝓓(I₁ ×ˢ I₂, ℝ) →L[ℝ] 𝓓(W q, ℝ))
    have hL : L₁ = L₂ := by
      refine TestFunction.ext_prodSMulCLM (V := I₁ ×ˢ I₂) rfl fun ψ φ ↦ ?_
      change Tclm p (monoCLM ℝ (prodMul φ ψ)) = Tclm q (monoCLM ℝ (prodMul φ ψ))
      have hp₁ : I₁ ≤ U₁ p.1 := inf_le_left
      have hp₂ : I₂ ≤ U₂ p.2 := inf_le_left
      have hq₁ : I₁ ≤ U₁ q.1 := inf_le_right
      have hq₂ : I₂ ≤ U₂ q.2 := inf_le_right
      rw [monoCLM_prodMul hp₁ hp₂, monoCLM_prodMul hq₁ hq₂]
      change Tloc p (prodMul _ _) = Tloc q (prodMul _ _)
      rw [hTloc p, hTloc q]
      have heq₁ : (monoCLM ℝ (monoCLM ℝ φ : 𝓓(U₁ p.1, ℝ)) : 𝓓(Ω₁, ℝ)) =
          (monoCLM ℝ (monoCLM ℝ φ : 𝓓(U₁ q.1, ℝ)) : 𝓓(Ω₁, ℝ)) := by
        ext x
        simp [monoCLM_apply, hp₁, hq₁, hU₁Ω p.1, hU₁Ω q.1]
      have heq₂ : (monoCLM ℝ (monoCLM ℝ ψ : 𝓓(U₂ p.2, ℝ)) : 𝓓(Ω₂, ℝ)) =
          (monoCLM ℝ (monoCLM ℝ ψ : 𝓓(U₂ q.2, ℝ)) : 𝓓(Ω₂, ℝ)) := by
        ext y
        simp [monoCLM_apply, hp₂, hq₂, hU₂Ω p.2, hU₂Ω q.2]
      rw [heq₁, heq₂]
    let Φ' : 𝓓(I₁ ×ˢ I₂, ℝ) :=
      ⟨Φ, Φ.contDiff, Φ.hasCompactSupport, hWp ▸ Φ.tsupport_subset⟩
    have hWp_le_p : W p ⊓ W q ≤ W p := inf_le_left
    have hWp_le_q : W p ⊓ W q ≤ W q := inf_le_right
    have hI_le_p : I₁ ×ˢ I₂ ≤ W p := hWp ▸ hWp_le_p
    have hI_le_q : I₁ ×ˢ I₂ ≤ W q := hWp ▸ hWp_le_q
    have hΦp : (monoCLM ℝ Φ : 𝓓(W p, ℝ)) = monoCLM ℝ Φ' := by
      ext z
      simp [Φ', monoCLM_apply, hWp_le_p, hI_le_p]
    have hΦq : (monoCLM ℝ Φ : 𝓓(W q, ℝ)) = monoCLM ℝ Φ' := by
      ext z
      simp [Φ', monoCLM_apply, hWp_le_q, hI_le_q]
    rw [hΦp, hΦq]
    exact DFunLike.congr_fun hL Φ'
  obtain ⟨S, hSglue, -⟩ := existsUnique_gluing hcover hoverlap
  let K : 𝓓'(Ω₁ ×ˢ Ω₂, ℝ) := S
  refine ⟨K, fun φ ψ ↦ ?_⟩
  -- Decompose `φ` and `ψ` into finite sums subordinate to `{U₁ x}` and `{U₂ y}`.
  have hcov₁ : (Ω₁ : Set (a → ℝ)) ⊆ ⋃ x : Ω₁, (U₁ x : Set (a → ℝ)) := fun x hx ↦
    mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr₁0 ⟨x, hx⟩)⟩
  have hcov₂ : (Ω₂ : Set (b → ℝ)) ⊆ ⋃ y : Ω₂, (U₂ y : Set (b → ℝ)) := fun y hy ↦
    mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hr₂0 ⟨y, hy⟩)⟩
  obtain ⟨s₁, φs, hφs_supp, hφs_sum, -⟩ :=
    φ.exists_sum_subordinate (fun x : Ω₁ ↦ (U₁ x : Set (a → ℝ)))
      (fun x ↦ (U₁ x).isOpen) (φ.tsupport_subset.trans hcov₁)
  obtain ⟨s₂, ψs, hψs_supp, hψs_sum, -⟩ :=
    ψ.exists_sum_subordinate (fun y : Ω₂ ↦ (U₂ y : Set (b → ℝ)))
      (fun y ↦ (U₂ y).isOpen) (ψ.tsupport_subset.trans hcov₂)
  let φloc (i : s₁) : 𝓓(U₁ i.val, ℝ) :=
    ⟨φs i, (φs i).contDiff, (φs i).hasCompactSupport, hφs_supp i⟩
  let ψloc (j : s₂) : 𝓓(U₂ j.val, ℝ) :=
    ⟨ψs j, (ψs j).contDiff, (ψs j).hasCompactSupport, hψs_supp j⟩
  have hφmono (i : s₁) : (monoCLM ℝ (φloc i) : 𝓓(Ω₁, ℝ)) = φs i := by
    ext z
    simp [φloc, monoCLM_apply, hU₁Ω i.val]
  have hψmono (j : s₂) : (monoCLM ℝ (ψloc j) : 𝓓(Ω₂, ℝ)) = ψs j := by
    ext w
    simp [ψloc, monoCLM_apply, hU₂Ω j.val]
  have hprod_sum : prodMul φ ψ =
      ∑ i : s₁, ∑ j : s₂,
        (monoCLM ℝ (prodMul (φloc i) (ψloc j)) : 𝓓(Ω₁ ×ˢ Ω₂, ℝ)) := by
    ext ⟨z, w⟩
    have h₁ : φ z = ∑ i : s₁, φs i z := by
      rw [← hφs_sum]
      exact sum_apply Finset.univ φs z
    have h₂ : ψ w = ∑ j : s₂, ψs j w := by
      rw [← hψs_sum]
      exact sum_apply Finset.univ ψs w
    rw [prodMul_apply, h₁, h₂, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hWΩ : U₁ i.val ×ˢ U₂ j.val ≤ Ω₁ ×ˢ Ω₂ := Set.prod_mono (hU₁Ω i.val) (hU₂Ω j.val)
    simp [monoCLM_apply, hWΩ, φloc, ψloc]
  change S (prodMul φ ψ) = B φ ψ
  rw [hprod_sum, map_sum]
  simp_rw [map_sum]
  have hterm (i : s₁) (j : s₂) :
      S (monoCLM ℝ (prodMul (φloc i) (ψloc j))) = B (φs i) (ψs j) := by
    have hg := DFunLike.congr_fun (hSglue (i.val, j.val)) (prodMul (φloc i) (ψloc j))
    rw [ContinuousLinearMap.comp_apply] at hg
    rw [hg]
    exact (hTloc (i.val, j.val) (φloc i) (ψloc j)).trans (by rw [hφmono i, hψmono j])
  simp_rw [hterm]
  rw [← hφs_sum, ← hψs_sum, map_sum]
  simp_rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_comm

end LocalCoordKernel

/-! ### Global Schwartz kernel theorem on open products -/

section GlobalKernel

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {Ω₁ : Opens E₁} {Ω₂ : Opens E₂}

/-- **The Global Schwartz Kernel Theorem on Open Products.** Let `Ω₁ ⊆ E₁` and `Ω₂ ⊆ E₂` be open
subsets of finite-dimensional real normed spaces, and let `B : 𝓓(Ω₁, ℝ) →ₗ[ℝ] 𝓓(Ω₂, ℝ) →ₗ[ℝ] ℝ`
satisfy `HasLocalSeminormBound B`. Then there exists a unique distribution
`K : 𝓓'(Ω₁ ×ˢ Ω₂, ℝ)` such that `K (prodSMulCLM ψ subset_rfl φ) = B φ ψ` for all `φ : 𝓓(Ω₁, ℝ)`
and `ψ : 𝓓(Ω₂, ℝ)`. -/
theorem existsUnique_schwartzKernel {B : 𝓓(Ω₁, ℝ) →ₗ[ℝ] 𝓓(Ω₂, ℝ) →ₗ[ℝ] ℝ}
    (hB : HasLocalSeminormBound B) :
    ∃! K : 𝓓'(Ω₁ ×ˢ Ω₂, ℝ), ∀ (φ : 𝓓(Ω₁, ℝ)) (ψ : 𝓓(Ω₂, ℝ)),
      K (prodSMulCLM ψ subset_rfl φ) = B φ ψ := by
  let e₁ : E₁ ≃L[ℝ] Fin (Module.finrank ℝ E₁) → ℝ := (Module.finBasis ℝ E₁).equivFunL
  let e₂ : E₂ ≃L[ℝ] Fin (Module.finrank ℝ E₂) → ℝ := (Module.finBasis ℝ E₂).equivFunL
  let Ω₁' : Opens (Fin (Module.finrank ℝ E₁) → ℝ) := e₁.toHomeomorph.opensCongr Ω₁
  let Ω₂' : Opens (Fin (Module.finrank ℝ E₂) → ℝ) := e₂.toHomeomorph.opensCongr Ω₂
  have h₁ : MapsTo e₁.symm Ω₁' Ω₁ := fun x hx ↦ hx
  have h₂ : MapsTo e₂.symm Ω₂' Ω₂ := fun y hy ↦ hy
  let B' := B.compl₁₂ (e₁.symm.transportTestFunction ℝ h₁).toLinearMap
    (e₂.symm.transportTestFunction ℝ h₂).toLinearMap
  have hB' : HasLocalSeminormBound B' := hB.comp_transportTestFunction e₁.symm h₁ e₂.symm h₂
  obtain ⟨K', hK'⟩ := exists_schwartzKernel_coord hB'
  let eProd : (E₁ × E₂) ≃L[ℝ] (Fin (Module.finrank ℝ E₁) → ℝ) × (Fin (Module.finrank ℝ E₂) → ℝ) :=
    e₁.prodCongr e₂
  have heProd : MapsTo eProd (Ω₁ ×ˢ Ω₂) (Ω₁' ×ˢ Ω₂') := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨?_, ?_⟩
    · change e₁.symm (e₁ x) ∈ Ω₁
      simpa using hx
    · change e₂.symm (e₂ y) ∈ Ω₂
      simpa using hy
  let K : 𝓓'(Ω₁ ×ˢ Ω₂, ℝ) := transportCLM eProd heProd K'
  have hK (φ : 𝓓(Ω₁, ℝ)) (ψ : 𝓓(Ω₂, ℝ)) :
      K (prodSMulCLM ψ subset_rfl φ) = B φ ψ := by
    have h₁' : MapsTo e₁ Ω₁ Ω₁' := fun x hx ↦ by
      change e₁.symm (e₁ x) ∈ Ω₁
      simpa using hx
    have h₂' : MapsTo e₂ Ω₂ Ω₂' := fun y hy ↦ by
      change e₂.symm (e₂ y) ∈ Ω₂
      simpa using hy
    let φ' : 𝓓(Ω₁', ℝ) := e₁.transportTestFunction ℝ h₁' φ
    let ψ' : 𝓓(Ω₂', ℝ) := e₂.transportTestFunction ℝ h₂' ψ
    have htrans_prod :
        eProd.transportTestFunction ℝ heProd (prodSMulCLM (V := Ω₁ ×ˢ Ω₂) ψ subset_rfl φ) =
          prodMul φ' ψ' := by
      ext ⟨x, y⟩
      simp [eProd, φ', ψ', prodMul_apply, prodSMulCLM_apply, mul_comm]
    rw [transportCLM_apply, htrans_prod, hK' φ' ψ']
    simp only [B', LinearMap.compl₁₂_apply, ContinuousLinearMap.coe_coe]
    have hφ_inv : e₁.symm.transportTestFunction ℝ h₁ φ' = φ := by
      ext x; simp [φ']
    have hψ_inv : e₂.symm.transportTestFunction ℝ h₂ ψ' = ψ := by
      ext y; simp [ψ']
    rw [hφ_inv, hψ_inv]
  exact ⟨K, hK, fun K₂ hK₂ ↦ eq_of_forall_prodSMulCLM fun φ ψ ↦ (hK₂ φ ψ).trans (hK φ ψ).symm⟩

/-- The global Schwartz kernel `K : 𝓓'(Ω₁ ×ˢ Ω₂, ℝ)` associated to a bilinear form `B` on
`𝓓(Ω₁, ℝ) × 𝓓(Ω₂, ℝ)`. Returns `0` when `B` does not satisfy `HasLocalSeminormBound`. -/
def schwartzKernel (B : 𝓓(Ω₁, ℝ) →ₗ[ℝ] 𝓓(Ω₂, ℝ) →ₗ[ℝ] ℝ) : 𝓓'(Ω₁ ×ˢ Ω₂, ℝ) := by
  classical
  exact if hB : HasLocalSeminormBound B then (existsUnique_schwartzKernel hB).choose else 0

/-- Definitional unfolding of `Distribution.schwartzKernel`. -/
theorem schwartzKernel_def (B : 𝓓(Ω₁, ℝ) →ₗ[ℝ] 𝓓(Ω₂, ℝ) →ₗ[ℝ] ℝ) :
    schwartzKernel B = by
      classical
      exact if hB : HasLocalSeminormBound B then (existsUnique_schwartzKernel hB).choose else 0 :=
  rfl

@[simp]
theorem schwartzKernel_apply_prodSMulCLM {B : 𝓓(Ω₁, ℝ) →ₗ[ℝ] 𝓓(Ω₂, ℝ) →ₗ[ℝ] ℝ}
    (hB : HasLocalSeminormBound B) (φ : 𝓓(Ω₁, ℝ)) (ψ : 𝓓(Ω₂, ℝ)) :
    schwartzKernel B (prodSMulCLM ψ subset_rfl φ) = B φ ψ := by
  classical
  rw [schwartzKernel_def, dite_eq_left hB]
  exact (existsUnique_schwartzKernel hB).choose_spec.1 φ ψ

@[simp]
theorem schwartzKernel_apply_prodMul {B : 𝓓(Ω₁, ℝ) →ₗ[ℝ] 𝓓(Ω₂, ℝ) →ₗ[ℝ] ℝ}
    (hB : HasLocalSeminormBound B) (φ : 𝓓(Ω₁, ℝ)) (ψ : 𝓓(Ω₂, ℝ)) :
    schwartzKernel B (prodMul φ ψ) = B φ ψ :=
  schwartzKernel_apply_prodSMulCLM hB φ ψ

/-- Uniqueness characterization of `Distribution.schwartzKernel`. -/
theorem eq_schwartzKernel_iff {B : 𝓓(Ω₁, ℝ) →ₗ[ℝ] 𝓓(Ω₂, ℝ) →ₗ[ℝ] ℝ}
    (hB : HasLocalSeminormBound B) {K : 𝓓'(Ω₁ ×ˢ Ω₂, ℝ)} :
    K = schwartzKernel B ↔
      ∀ (φ : 𝓓(Ω₁, ℝ)) (ψ : 𝓓(Ω₂, ℝ)), K (prodSMulCLM ψ subset_rfl φ) = B φ ψ :=
  ⟨fun h φ ψ ↦ h ▸ schwartzKernel_apply_prodSMulCLM hB φ ψ,
    fun h ↦ eq_of_forall_prodSMulCLM fun φ ψ ↦
      (h φ ψ).trans (schwartzKernel_apply_prodSMulCLM hB φ ψ).symm⟩

/-- The global Schwartz kernel `K : 𝓓'(Ω₁ ×ˢ Ω₂, ℝ)` of a continuous bilinear form
`M : X₁ →L[ℝ] X₂ →L[ℝ] ℝ` pulled back along continuous linear maps `ι₁ : 𝓓(Ω₁, ℝ) →L[ℝ] X₁` and
`ι₂ : 𝓓(Ω₂, ℝ) →L[ℝ] X₂` into seminormed `ℝ`-spaces. -/
def schwartzKernelOfNormedBilin {X₁ X₂ : Type*}
    [SeminormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [SeminormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    (ι₁ : 𝓓(Ω₁, ℝ) →L[ℝ] X₁) (ι₂ : 𝓓(Ω₂, ℝ) →L[ℝ] X₂) (M : X₁ →L[ℝ] X₂ →L[ℝ] ℝ) :
    𝓓'(Ω₁ ×ˢ Ω₂, ℝ) :=
  schwartzKernel (normedBilin ι₁ ι₂ M)

/-- Definitional unfolding of `Distribution.schwartzKernelOfNormedBilin`. -/
theorem schwartzKernelOfNormedBilin_def {X₁ X₂ : Type*}
    [SeminormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [SeminormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    (ι₁ : 𝓓(Ω₁, ℝ) →L[ℝ] X₁) (ι₂ : 𝓓(Ω₂, ℝ) →L[ℝ] X₂) (M : X₁ →L[ℝ] X₂ →L[ℝ] ℝ) :
    schwartzKernelOfNormedBilin ι₁ ι₂ M = schwartzKernel (normedBilin ι₁ ι₂ M) :=
  rfl

@[simp]
theorem schwartzKernelOfNormedBilin_apply_prodSMulCLM {X₁ X₂ : Type*}
    [SeminormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [SeminormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    (ι₁ : 𝓓(Ω₁, ℝ) →L[ℝ] X₁) (ι₂ : 𝓓(Ω₂, ℝ) →L[ℝ] X₂) (M : X₁ →L[ℝ] X₂ →L[ℝ] ℝ)
    (φ : 𝓓(Ω₁, ℝ)) (ψ : 𝓓(Ω₂, ℝ)) :
    schwartzKernelOfNormedBilin ι₁ ι₂ M (prodSMulCLM ψ subset_rfl φ) = M (ι₁ φ) (ι₂ ψ) :=
  schwartzKernel_apply_prodSMulCLM (hasLocalSeminormBound_of_normedBilin ι₁ ι₂ M) φ ψ

@[simp]
theorem schwartzKernelOfNormedBilin_apply_prodMul {X₁ X₂ : Type*}
    [SeminormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [SeminormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    (ι₁ : 𝓓(Ω₁, ℝ) →L[ℝ] X₁) (ι₂ : 𝓓(Ω₂, ℝ) →L[ℝ] X₂) (M : X₁ →L[ℝ] X₂ →L[ℝ] ℝ)
    (φ : 𝓓(Ω₁, ℝ)) (ψ : 𝓓(Ω₂, ℝ)) :
    schwartzKernelOfNormedBilin ι₁ ι₂ M (prodMul φ ψ) = M (ι₁ φ) (ι₂ ψ) :=
  schwartzKernelOfNormedBilin_apply_prodSMulCLM ι₁ ι₂ M φ ψ

end GlobalKernel

/-! ### Regular `LocallyIntegrableOn` and continuous integral kernels -/

section RegularKernel

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [MeasureSpace E₁] [BorelSpace E₁] [MeasureSpace E₂] [BorelSpace E₂]
  [SecondCountableTopologyEither E₁ E₂]
  {Ω₁ : Opens E₁} {Ω₂ : Opens E₂}

/-- Evaluation of the regular distribution `ofFun (Ω₁ ×ˢ Ω₂) k volume ⊤` of a locally integrable
kernel `k : E₁ × E₂ → ℝ` on a separable test function `prodSMulCLM ψ subset_rfl φ`. -/
theorem ofFun_apply_prodSMulCLM {k : E₁ × E₂ → ℝ}
    (hk : LocallyIntegrableOn k (Ω₁ ×ˢ Ω₂) volume) (φ : 𝓓(Ω₁, ℝ)) (ψ : 𝓓(Ω₂, ℝ)) :
    ofFun (Ω₁ ×ˢ Ω₂) k volume ⊤ (prodSMulCLM ψ subset_rfl φ) =
      ∫ p : E₁ × E₂, k p * (φ p.1 * ψ p.2) := by
  rw [ofFun_apply hk]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  change prodSMulCLM (V := Ω₁ ×ˢ Ω₂) ψ subset_rfl φ p • k p = k p * (φ p.1 * ψ p.2)
  rw [prodSMulCLM_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- Evaluation of `ofFun (Ω₁ ×ˢ Ω₂) k volume ⊤` on `prodMul φ ψ`. -/
theorem ofFun_apply_prodMul {k : E₁ × E₂ → ℝ}
    (hk : LocallyIntegrableOn k (Ω₁ ×ˢ Ω₂) volume) (φ : 𝓓(Ω₁, ℝ)) (ψ : 𝓓(Ω₂, ℝ)) :
    ofFun (Ω₁ ×ˢ Ω₂) k volume ⊤ (prodMul φ ψ) =
      ∫ p : E₁ × E₂, k p * (φ p.1 * ψ p.2) :=
  ofFun_apply_prodSMulCLM hk φ ψ

/-- Fubini iterated-integral formula for `ofFun (Ω₁ ×ˢ Ω₂) k volume ⊤` on a separable test
function when the factor `volume` measures are `SigmaFinite`. -/
theorem ofFun_apply_prodSMulCLM_iterated [SigmaFinite (volume : Measure E₁)]
    [SigmaFinite (volume : Measure E₂)] {k : E₁ × E₂ → ℝ}
    (hk : LocallyIntegrableOn k (Ω₁ ×ˢ Ω₂) volume) (φ : 𝓓(Ω₁, ℝ)) (ψ : 𝓓(Ω₂, ℝ)) :
    ofFun (Ω₁ ×ˢ Ω₂) k volume ⊤ (prodSMulCLM ψ subset_rfl φ) =
      ∫ x : E₁, ∫ y : E₂, k (x, y) * φ x * ψ y := by
  have hint₀ : Integrable (fun p : E₁ × E₂ ↦ prodSMulCLM (V := Ω₁ ×ˢ Ω₂) ψ subset_rfl φ p • k p)
      volume :=
    (prodSMulCLM (V := Ω₁ ×ˢ Ω₂) ψ subset_rfl φ).integrable_smul hk
  have hint : Integrable (fun p : E₁ × E₂ ↦ k p * φ p.1 * ψ p.2) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    refine hint₀.congr (.of_forall fun p ↦ ?_)
    change prodSMulCLM (V := Ω₁ ×ˢ Ω₂) ψ subset_rfl φ p • k p = k p * φ p.1 * ψ p.2
    rw [prodSMulCLM_apply, smul_eq_mul, smul_eq_mul]
    ring
  rw [ofFun_apply_prodSMulCLM hk φ ψ, Measure.volume_eq_prod]
  calc ∫ p : E₁ × E₂, k p * (φ p.1 * ψ p.2) ∂(volume.prod volume)
      = ∫ p : E₁ × E₂, k p * φ p.1 * ψ p.2 ∂(volume.prod volume) :=
        integral_congr_ae (.of_forall fun p ↦ by ring)
    _ = ∫ x : E₁, ∫ y : E₂, k (x, y) * φ x * ψ y := integral_prod _ hint

/-- Fubini iterated-integral formula for `ofFun (Ω₁ ×ˢ Ω₂) k volume ⊤ (prodMul φ ψ)`. -/
theorem ofFun_apply_prodMul_iterated [SigmaFinite (volume : Measure E₁)]
    [SigmaFinite (volume : Measure E₂)] {k : E₁ × E₂ → ℝ}
    (hk : LocallyIntegrableOn k (Ω₁ ×ˢ Ω₂) volume) (φ : 𝓓(Ω₁, ℝ)) (ψ : 𝓓(Ω₂, ℝ)) :
    ofFun (Ω₁ ×ˢ Ω₂) k volume ⊤ (prodMul φ ψ) =
      ∫ x : E₁, ∫ y : E₂, k (x, y) * φ x * ψ y :=
  ofFun_apply_prodSMulCLM_iterated hk φ ψ

end RegularKernel

section RegularKernelUniqueness

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasureSpace E₁] [BorelSpace E₁] [MeasureSpace E₂] [BorelSpace E₂]
  {Ω₁ : Opens E₁} {Ω₂ : Opens E₂}

/-- Two locally integrable kernels on `Ω₁ ×ˢ Ω₂` inducing the same regular distribution agree
almost everywhere on `(Ω₁ : Set E₁) ×ˢ (Ω₂ : Set E₂)`. -/
theorem ae_eq_of_ofFun_eq {k₁ k₂ : E₁ × E₂ → ℝ}
    (hk₁ : LocallyIntegrableOn k₁ ((Ω₁ : Set E₁) ×ˢ (Ω₂ : Set E₂)) volume)
    (hk₂ : LocallyIntegrableOn k₂ ((Ω₁ : Set E₁) ×ˢ (Ω₂ : Set E₂)) volume)
    (h : ofFun (Ω₁ ×ˢ Ω₂) k₁ volume ⊤ = ofFun (Ω₁ ×ˢ Ω₂) k₂ volume ⊤) :
    k₁ =ᵐ[volume.restrict ((Ω₁ : Set E₁) ×ˢ (Ω₂ : Set E₂))] k₂ :=
  ofFun_injective hk₁ hk₂ h

/-- Two locally integrable kernels on `(Ω₁ : Set E₁) ×ˢ (Ω₂ : Set E₂)` that have equal integrals
against `φ x * ψ y` for all `φ : 𝓓(Ω₁, ℝ)` and `ψ : 𝓓(Ω₂, ℝ)` coincide almost everywhere on
`(Ω₁ : Set E₁) ×ˢ (Ω₂ : Set E₂)`. -/
theorem ae_eq_of_forall_integral_prod_eq {k₁ k₂ : E₁ × E₂ → ℝ}
    (hk₁ : LocallyIntegrableOn k₁ ((Ω₁ : Set E₁) ×ˢ (Ω₂ : Set E₂)) volume)
    (hk₂ : LocallyIntegrableOn k₂ ((Ω₁ : Set E₁) ×ˢ (Ω₂ : Set E₂)) volume)
    (h : ∀ (φ : 𝓓(Ω₁, ℝ)) (ψ : 𝓓(Ω₂, ℝ)),
      ∫ p : E₁ × E₂, k₁ p * (φ p.1 * ψ p.2) = ∫ p : E₁ × E₂, k₂ p * (φ p.1 * ψ p.2)) :
    k₁ =ᵐ[volume.restrict ((Ω₁ : Set E₁) ×ˢ (Ω₂ : Set E₂))] k₂ := by
  refine ae_eq_of_ofFun_eq hk₁ hk₂ (eq_of_forall_prodSMulCLM fun φ ψ ↦ ?_)
  rw [ofFun_apply_prodSMulCLM hk₁ φ ψ, ofFun_apply_prodSMulCLM hk₂ φ ψ, h φ ψ]

/-- Pointwise agreement on `(Ω₁ : Set E₁) ×ˢ (Ω₂ : Set E₂)` for continuous locally integrable
kernels whose regular distributions coincide, under `[IsOpenPosMeasure (volume : Measure E₁)]`
and `[IsOpenPosMeasure (volume : Measure E₂)]`. -/
theorem eqOn_of_ofFun_eq [SigmaFinite (volume : Measure E₂)]
    [(volume : Measure E₁).IsOpenPosMeasure] [(volume : Measure E₂).IsOpenPosMeasure]
    {k₁ k₂ : E₁ × E₂ → ℝ}
    (hk₁ : LocallyIntegrableOn k₁ ((Ω₁ : Set E₁) ×ˢ (Ω₂ : Set E₂)) volume)
    (hk₂ : LocallyIntegrableOn k₂ ((Ω₁ : Set E₁) ×ˢ (Ω₂ : Set E₂)) volume)
    (hc₁ : ContinuousOn k₁ ((Ω₁ : Set E₁) ×ˢ (Ω₂ : Set E₂)))
    (hc₂ : ContinuousOn k₂ ((Ω₁ : Set E₁) ×ˢ (Ω₂ : Set E₂)))
    (h : ofFun (Ω₁ ×ˢ Ω₂) k₁ volume ⊤ = ofFun (Ω₁ ×ˢ Ω₂) k₂ volume ⊤) :
    Set.EqOn k₁ k₂ ((Ω₁ : Set E₁) ×ˢ (Ω₂ : Set E₂)) := by
  have hae := ae_eq_of_ofFun_eq hk₁ hk₂ h
  have hpos : (volume : Measure (E₁ × E₂)).IsOpenPosMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  exact Measure.eqOn_open_of_ae_eq hae (Ω₁.isOpen.prod Ω₂.isOpen) hc₁ hc₂

/-- Pointwise agreement on `(Ω₁ : Set E₁) ×ˢ (Ω₂ : Set E₂)` for continuous locally integrable
kernels that agree against all separable test functions `φ x * ψ y`. -/
theorem eqOn_of_forall_integral_prod_eq [SigmaFinite (volume : Measure E₂)]
    [(volume : Measure E₁).IsOpenPosMeasure] [(volume : Measure E₂).IsOpenPosMeasure]
    {k₁ k₂ : E₁ × E₂ → ℝ}
    (hk₁ : LocallyIntegrableOn k₁ ((Ω₁ : Set E₁) ×ˢ (Ω₂ : Set E₂)) volume)
    (hk₂ : LocallyIntegrableOn k₂ ((Ω₁ : Set E₁) ×ˢ (Ω₂ : Set E₂)) volume)
    (hc₁ : ContinuousOn k₁ ((Ω₁ : Set E₁) ×ˢ (Ω₂ : Set E₂)))
    (hc₂ : ContinuousOn k₂ ((Ω₁ : Set E₁) ×ˢ (Ω₂ : Set E₂)))
    (h : ∀ (φ : 𝓓(Ω₁, ℝ)) (ψ : 𝓓(Ω₂, ℝ)),
      ∫ p : E₁ × E₂, k₁ p * (φ p.1 * ψ p.2) = ∫ p : E₁ × E₂, k₂ p * (φ p.1 * ψ p.2)) :
    Set.EqOn k₁ k₂ ((Ω₁ : Set E₁) ×ˢ (Ω₂ : Set E₂)) := by
  refine eqOn_of_ofFun_eq hk₁ hk₂ hc₁ hc₂ (eq_of_forall_prodSMulCLM fun φ ψ ↦ ?_)
  rw [ofFun_apply_prodSMulCLM hk₁ φ ψ, ofFun_apply_prodSMulCLM hk₂ φ ψ, h φ ψ]

end RegularKernelUniqueness

/-! ### Nontrivial singular and continuous kernel witnesses on `ℝ` -/

section Witnesses

open scoped RealInnerProductSpace

/-- The `L²(ℝ)` diagonal bilinear pairing `(φ, ψ) ↦ ∫ x : ℝ, φ x * ψ x` on `𝓓(⊤, ℝ)`. -/
def diagInnerBilin : 𝓓((⊤ : Opens ℝ), ℝ) →ₗ[ℝ] 𝓓((⊤ : Opens ℝ), ℝ) →ₗ[ℝ] ℝ :=
  normedBilin (TestFunction.ambientToLp ℝ 2 (volume : Measure ℝ))
    (TestFunction.ambientToLp ℝ 2 (volume : Measure ℝ)) (innerSL ℝ)

/-- Definitional unfolding of `Distribution.diagInnerBilin`. -/
theorem diagInnerBilin_def :
    diagInnerBilin =
      normedBilin (TestFunction.ambientToLp ℝ 2 (volume : Measure ℝ))
        (TestFunction.ambientToLp ℝ 2 (volume : Measure ℝ)) (innerSL ℝ) :=
  rfl

@[simp]
theorem diagInnerBilin_apply (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    diagInnerBilin φ ψ = ∫ x : ℝ, φ x * ψ x := by
  rw [diagInnerBilin_def, normedBilin_apply, innerSL_apply_apply, TestFunction.inner_ambientToLp]
  refine integral_congr_ae ?_
  filter_upwards
    [TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := 2) (ν := (volume : Measure ℝ)) φ] with x hx
  rw [hx, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, mul_comm]

theorem hasLocalSeminormBound_diagInnerBilin : HasLocalSeminormBound diagInnerBilin :=
  hasLocalSeminormBound_of_normedBilin _ _ _

/-- The global Schwartz kernel `K_diag : 𝓓'((⊤ : Opens ℝ) ×ˢ (⊤ : Opens ℝ), ℝ)` of the `L²(ℝ)`
diagonal pairing `(φ, ψ) ↦ ∫ x : ℝ, φ x * ψ x`, i.e. the surface Dirac measure along `x = y`. -/
def diagSchwartzKernel : 𝓓'((⊤ : Opens ℝ) ×ˢ (⊤ : Opens ℝ), ℝ) :=
  schwartzKernel diagInnerBilin

/-- Definitional unfolding of `Distribution.diagSchwartzKernel`. -/
theorem diagSchwartzKernel_def : diagSchwartzKernel = schwartzKernel diagInnerBilin :=
  rfl

@[simp]
theorem diagSchwartzKernel_apply_prodSMulCLM (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    diagSchwartzKernel (prodSMulCLM ψ subset_rfl φ) = ∫ x : ℝ, φ x * ψ x := by
  rw [diagSchwartzKernel_def, schwartzKernel_apply_prodSMulCLM hasLocalSeminormBound_diagInnerBilin,
    diagInnerBilin_apply]

/-- Uniqueness of `diagSchwartzKernel`: it is the unique distribution on `⊤ ×ˢ ⊤` pairing with
every separable test `(x, y) ↦ φ x * ψ y` to `∫ x, φ x * ψ x`. -/
theorem eq_diagSchwartzKernel_iff {K : 𝓓'((⊤ : Opens ℝ) ×ˢ (⊤ : Opens ℝ), ℝ)} :
    K = diagSchwartzKernel ↔
      ∀ φ ψ : 𝓓((⊤ : Opens ℝ), ℝ), K (prodSMulCLM ψ subset_rfl φ) = ∫ x : ℝ, φ x * ψ x := by
  rw [diagSchwartzKernel_def, eq_schwartzKernel_iff hasLocalSeminormBound_diagInnerBilin]
  simp_rw [diagInnerBilin_apply]

/-- `diagSchwartzKernel` is nonzero. -/
theorem diagSchwartzKernel_ne_zero : diagSchwartzKernel ≠ 0 := by
  obtain ⟨φ, -, -, hφ_int⟩ :=
    TestFunction.exists_nonneg_integral_eq_one (Ω := (⊤ : Opens ℝ)) (n := ⊤)
      (μ := volume) isOpen_univ ⟨(0 : ℝ), trivial⟩ subset_rfl
  intro hzero
  have hsq : 0 < ∫ x : ℝ, φ x * φ x := by
    have hcont : Continuous fun x : ℝ ↦ φ x * φ x := φ.continuous.mul φ.continuous
    have hint : Integrable (fun x : ℝ ↦ φ x * φ x) volume :=
      hcont.integrable_of_hasCompactSupport (φ.hasCompactSupport.mul_left)
    have hne : ∃ x : ℝ, φ x * φ x ≠ 0 := by
      by_contra! hall
      have hφ0 : ∀ x : ℝ, φ x = 0 := fun x ↦ mul_self_eq_zero.1 (hall x)
      simp [hφ0] at hφ_int
    obtain ⟨x₀, hx₀⟩ := hne
    exact integral_pos_of_integrable_nonneg_ne_zero hcont hint (fun x ↦ mul_self_nonneg _) hx₀
  have heval := congrArg (· (prodSMulCLM φ subset_rfl φ)) hzero
  rw [diagSchwartzKernel_apply_prodSMulCLM, zero_apply] at heval
  exact hsq.ne' heval

/-- The distributional support of `diagSchwartzKernel` is contained in the diagonal
`{p : ℝ × ℝ | p.1 = p.2}`. -/
theorem dsupport_diagSchwartzKernel_subset_diagonal :
    dsupport diagSchwartzKernel ⊆ {p : ℝ × ℝ | p.1 = p.2} := by
  let diagEmbed : ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ)
  have hsupp_diag (Φ : 𝓓((⊤ : Opens ℝ) ×ˢ (⊤ : Opens ℝ), ℝ)) :
      HasCompactSupport fun x : ℝ ↦ Φ (x, x) := by
    have hcomp : IsCompact (Prod.fst '' tsupport (Φ : ℝ × ℝ → ℝ)) :=
      Φ.hasCompactSupport.image continuous_fst
    refine HasCompactSupport.of_support_subset_isCompact hcomp fun x hx ↦ ?_
    exact ⟨(x, x), subset_tsupport _ hx, rfl⟩
  let sliceDiag (Φ : 𝓓((⊤ : Opens ℝ) ×ˢ (⊤ : Opens ℝ), ℝ)) : 𝓓((⊤ : Opens ℝ), ℝ) :=
    ⟨fun x ↦ Φ (x, x), Φ.contDiff.comp diagEmbed.contDiff, hsupp_diag Φ, fun _ _ ↦ trivial⟩
  let D : 𝓓'((⊤ : Opens ℝ) ×ˢ (⊤ : Opens ℝ), ℝ) :=
    TestFunction.limitCLM ℝ (fun Φ ↦ ∫ x : ℝ, sliceDiag Φ x)
      (fun L _ ↦
        let L₁ : Compacts ℝ := L.map Prod.fst continuous_fst
        let pullLM : 𝓓_{L}(ℝ × ℝ, ℝ) →ₗ[ℝ] 𝓓_{L₁}(ℝ, ℝ) :=
          { toFun f := ⟨fun x ↦ f (x, x), f.contDiff.comp diagEmbed.contDiff,
              fun x hx ↦ f.zero_on_compl fun hp ↦ hx ⟨(x, x), hp, rfl⟩⟩
            map_add' _ _ := ContDiffMapSupportedIn.ext fun _ ↦ rfl
            map_smul' _ _ := ContDiffMapSupportedIn.ext fun _ ↦ rfl }
        let pull : 𝓓_{L}(ℝ × ℝ, ℝ) →L[ℝ] 𝓓_{L₁}(ℝ, ℝ) :=
          { toLinearMap := pullLM
            cont := by
              refine WithSeminorms.continuous_of_isBounded
                (ContDiffMapSupportedIn.withSeminorms ℝ (ℝ × ℝ) ℝ ⊤ L)
                (ContDiffMapSupportedIn.withSeminorms ℝ ℝ ℝ ⊤ L₁) _ (.of_real fun i ↦ ?_)
              refine ⟨{i}, ‖diagEmbed‖ ^ i, fun f ↦ ((pullLM f).seminorm_le_iff ℝ
                (by positivity) i).2 fun _ x _ ↦ ?_⟩
              rw [Finset.sup_singleton]
              have hcomp := ContinuousLinearMap.norm_iteratedFDeriv_comp_right_le diagEmbed
                f.contDiff x (i := i) (mod_cast le_top)
              have hsem : ‖iteratedFDeriv ℝ i f (diagEmbed x)‖ ≤ N[ℝ]_{L, i} f :=
                ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ
              calc ‖iteratedFDeriv ℝ i (pullLM f) x‖
                  = ‖iteratedFDeriv ℝ i (⇑f ∘ ⇑diagEmbed) x‖ := rfl
                _ ≤ ‖iteratedFDeriv ℝ i f (diagEmbed x)‖ * ‖diagEmbed‖ ^ i := hcomp
                _ ≤ N[ℝ]_{L, i} f * ‖diagEmbed‖ ^ i :=
                    mul_le_mul_of_nonneg_right hsem (by positivity)
                _ = ‖diagEmbed‖ ^ i * N[ℝ]_{L, i} f := mul_comm _ _ }
        ContDiffMapSupportedIn.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ)
          (volume : Measure ℝ) (fun _ : ℝ ↦ (1 : ℝ)) ∘L pull)
      (fun L _ f ↦ by
        rw [ContinuousLinearMap.comp_apply,
          ContDiffMapSupportedIn.integralAgainstBilinCLM_eq_integral
            ((locallyIntegrable_const (1 : ℝ)).integrableOn_isCompact
              (L.map Prod.fst continuous_fst).isCompact)]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        change f (x, x) = f (x, x) * 1
        exact (mul_one _).symm)
  have hD_eq : D = diagSchwartzKernel := by
    rw [eq_diagSchwartzKernel_iff]
    intro φ ψ
    change (∫ x : ℝ, prodSMulCLM (V := (⊤ : Opens ℝ) ×ˢ (⊤ : Opens ℝ)) ψ subset_rfl φ (x, x)) =
      ∫ x : ℝ, φ x * ψ x
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change prodSMulCLM (V := (⊤ : Opens ℝ) ×ˢ (⊤ : Opens ℝ)) ψ subset_rfl φ (x, x) = φ x * ψ x
    rw [prodSMulCLM_apply, smul_eq_mul, mul_comm]
  rw [← hD_eq]
  intro p hp
  by_contra hne
  change p.1 ≠ p.2 at hne
  have hopen : IsOpen {q : ℝ × ℝ | q.1 ≠ q.2} := isOpen_ne_fun continuous_fst continuous_snd
  refine (notMem_dsupport_iff (f := D) p).2 ⟨{q : ℝ × ℝ | q.1 ≠ q.2}, fun Φ hΦ ↦ ?_, hopen, hne⟩ hp
  change (∫ x : ℝ, Φ (x, x)) = 0
  have hzero (x : ℝ) : Φ (x, x) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hΦ hmem rfl
  simp [hzero]

/-- Concrete continuous nonzero separable kernel witness on `ℝ × ℝ`: the smooth Gaussian kernel
`k(x, y) = exp (-(x ^ 2 + y ^ 2))` induces a nonzero regular distribution whose pairing on
separable tests is `(∫ x, exp (-x ^ 2) * φ x) * (∫ y, exp (-y ^ 2) * ψ y)`. -/
theorem exists_continuous_separable_kernel :
    ∃ k : ℝ × ℝ → ℝ,
      Continuous k ∧
      LocallyIntegrableOn k (((⊤ : Opens ℝ) : Set ℝ) ×ˢ ((⊤ : Opens ℝ) : Set ℝ)) volume ∧
      ofFun ((⊤ : Opens ℝ) ×ˢ (⊤ : Opens ℝ)) k volume ⊤ ≠ 0 ∧
      ∀ φ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
        ofFun ((⊤ : Opens ℝ) ×ˢ (⊤ : Opens ℝ)) k volume ⊤ (prodSMulCLM ψ subset_rfl φ) =
          (∫ x : ℝ, Real.exp (-(x ^ 2)) * φ x) * (∫ y : ℝ, Real.exp (-(y ^ 2)) * ψ y) := by
  let k : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-(p.1 ^ 2)) * Real.exp (-(p.2 ^ 2))
  have hk_cont : Continuous k := by fun_prop
  have hk_loc : LocallyIntegrableOn k
      (((⊤ : Opens ℝ) : Set ℝ) ×ˢ ((⊤ : Opens ℝ) : Set ℝ)) volume :=
    hk_cont.locallyIntegrable.locallyIntegrableOn _
  have hfactor (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
      (∫ p : ℝ × ℝ, k p * (φ p.1 * ψ p.2)) =
        (∫ x : ℝ, Real.exp (-(x ^ 2)) * φ x) * (∫ y : ℝ, Real.exp (-(y ^ 2)) * ψ y) := by
    rw [Measure.volume_eq_prod]
    let f₁ : ℝ → ℝ := fun x ↦ Real.exp (-(x ^ 2)) * φ x
    let f₂ : ℝ → ℝ := fun y ↦ Real.exp (-(y ^ 2)) * ψ y
    have heq : (fun p : ℝ × ℝ ↦ k p * (φ p.1 * ψ p.2)) = fun p : ℝ × ℝ ↦ f₁ p.1 * f₂ p.2 := by
      ext p; dsimp [k, f₁, f₂]; ring
    rw [heq, integral_prod_mul f₁ f₂]
  refine ⟨k, hk_cont, hk_loc, ?_, fun φ ψ ↦ ?_⟩
  · obtain ⟨φ, -, hφ0, hφ_int⟩ :=
      TestFunction.exists_nonneg_integral_eq_one (Ω := (⊤ : Opens ℝ)) (n := ⊤)
        (μ := volume) isOpen_univ ⟨(0 : ℝ), trivial⟩ subset_rfl
    intro hzero
    have hpos : 0 < ∫ x : ℝ, Real.exp (-(x ^ 2)) * φ x := by
      have hcont : Continuous fun x : ℝ ↦ Real.exp (-(x ^ 2)) * φ x := by fun_prop
      have hint : Integrable (fun x : ℝ ↦ Real.exp (-(x ^ 2)) * φ x) volume :=
        hcont.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
      have hne : ∃ x : ℝ, Real.exp (-(x ^ 2)) * φ x ≠ 0 := by
        by_contra! hall
        have hφz : ∀ x : ℝ, φ x = 0 := fun x ↦
          (mul_eq_zero.1 (hall x)).resolve_left (Real.exp_pos _).ne'
        simp [hφz] at hφ_int
      obtain ⟨x₀, hx₀⟩ := hne
      exact integral_pos_of_integrable_nonneg_ne_zero hcont hint
        (fun x ↦ mul_nonneg (Real.exp_pos _).le (hφ0 x)) hx₀
    have heval := congrArg (· (prodSMulCLM φ subset_rfl φ)) hzero
    rw [ofFun_apply_prodSMulCLM hk_loc φ φ, zero_apply, hfactor φ φ] at heval
    exact (mul_pos hpos hpos).ne' heval
  · rw [ofFun_apply_prodSMulCLM hk_loc φ ψ, hfactor φ ψ]

end Witnesses

end Distribution

end
