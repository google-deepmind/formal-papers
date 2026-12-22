module

public import PaperLib.Analysis.C1Vanishing.Basic
public import PaperLib.MeasureTheory.Integral.LocallyCompactRiesz

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.MeasureTheory.VectorMeasure.IntegrationByParts

/-!
# Riesz Dual Representation and Integration-by-Parts Non-Uniqueness on $C^1_0(\mathbb{R})$

Establishes the signed and complex Riesz dual representation theorems for continuous linear
functionals on `C1VanishingMap` ($C^1_0(\mathbb{R})$), together with the integration-by-parts
kernel description and explicit non-uniqueness witnesses.

## Main declarations

* **Signed dual pairing and representation**:
  * `C1VanishingMap.signedDualPairing`, `C1VanishingMap.signedDualPairing_def`,
    `C1VanishingMap.signedDualPairing_apply`, `C1VanishingMap.signedDualPairing_eq_integral`,
    `C1VanishingMap.signedDualPairing_ofTestFunction`, `C1VanishingMap.norm_signedDualPairing_le`,
    `C1VanishingMap.exists_regular_signedDualPairing_eq`:
    every `ℓ : StrongDual ℝ C1VanishingMap` is represented by regular finite signed Borel
    measures `(ν, μ)` with `signedDualPairing ν μ = ℓ` and
    `max ν.radonNorm μ.radonNorm = ‖ℓ‖`.
* **Complex dual pairing and representation**:
  * `C1VanishingMap.complexDualPairing`, `C1VanishingMap.complexDualPairing_def`,
    `C1VanishingMap.complexDualPairing_apply`, `C1VanishingMap.complexDualPairing_eq_integral`,
    `C1VanishingMap.complexDualPairing_ofTestFunction`,
    `C1VanishingMap.re_complexDualPairing_apply`,
    `C1VanishingMap.im_complexDualPairing_apply`, `C1VanishingMap.norm_complexDualPairing_le`,
    `C1VanishingMap.exists_regular_complexDualPairing_eq`:
    every continuous `ℝ`-linear map `Λ : C1VanishingMap →L[ℝ] ℂ` is represented by regular
    complex Borel measures `(ν, μ)` via `Λ(f) = ∫ f dν + i ∫ f' dμ`, with
    `ν.variation.real Set.univ ≤ 2 * ‖Λ‖` and `μ.variation.real Set.univ ≤ 2 * ‖Λ‖`.
* **Integration-by-parts kernel and concrete witnesses**:
  * `C1VanishingMap.complexDualPairing_dirac`,
    `C1VanishingMap.exists_regular_complexDualPairing_dirac_witness`,
    `C1VanishingMap.complexDualPairing_ibp_kernel_eq_zero`,
    `C1VanishingMap.complexDualPairing_add_ibp_kernel`,
    `C1VanishingMap.complexDualPairing_smooth_ibp_kernel_eq_zero`,
    `C1VanishingMap.exists_nonzero_regular_complexDualPairing_eq_zero`,
    `C1VanishingMap.exists_nonzero_regular_signedDualPairing_eq_zero`.

## References

* José Afonso Barrionuevo, Felipe Gonçalves, José Victor Medeiros, Lucas Oliveira, *On the
  Uniqueness of the Norton-Sullivan Quasiconformal extension*, arXiv:2409.19805 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions Topology ZeroAtInfty

namespace C1VanishingMap

section SignedDual

/-- Continuous real linear dual pairing on `C1VanishingMap` induced by a pair `(ν, μ)` of signed
Borel measures via `f ↦ ν(f) + μ(f')`. -/
def signedDualPairing (ν μ : SignedMeasure ℝ) : StrongDual ℝ C1VanishingMap :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ν.toC0DualCLM f.toC0 + μ.toC0DualCLM f.derivC0
      map_add' := fun f g ↦ by simp only [map_add]; ring
      map_smul' := fun c f ↦ by simp only [map_smul, smul_eq_mul, RingHom.id_apply]; ring }
    (max ν.radonNorm μ.radonNorm) fun f ↦ by
      have h0 : |ν.toC0DualCLM f.toC0| ≤ ν.radonNorm * ‖f.toC0‖ :=
        (ν.toC0DualCLM.le_opNorm f.toC0).trans
          (mul_le_mul_of_nonneg_right (SignedMeasure.norm_toC0DualCLM_le ν) (norm_nonneg _))
      have h1 : |μ.toC0DualCLM f.derivC0| ≤ μ.radonNorm * ‖f.derivC0‖ :=
        (μ.toC0DualCLM.le_opNorm f.derivC0).trans
          (mul_le_mul_of_nonneg_right (SignedMeasure.norm_toC0DualCLM_le μ) (norm_nonneg _))
      calc ‖ν.toC0DualCLM f.toC0 + μ.toC0DualCLM f.derivC0‖
          ≤ |ν.toC0DualCLM f.toC0| + |μ.toC0DualCLM f.derivC0| := by
            simpa only [Real.norm_eq_abs] using abs_add_le _ _
        _ ≤ ν.radonNorm * ‖f.toC0‖ + μ.radonNorm * ‖f.derivC0‖ := add_le_add h0 h1
        _ ≤ max ν.radonNorm μ.radonNorm * ‖f.toC0‖ +
              max ν.radonNorm μ.radonNorm * ‖f.derivC0‖ := by
            gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
        _ = max ν.radonNorm μ.radonNorm * ‖f‖ := by rw [← mul_add, norm_eq_add]

/-- Definitional unfolding of `C1VanishingMap.signedDualPairing`. -/
theorem signedDualPairing_def (ν μ : SignedMeasure ℝ) (f : C1VanishingMap) :
    signedDualPairing ν μ f = ν.toC0DualCLM f.toC0 + μ.toC0DualCLM f.derivC0 :=
  rfl

/-- Evaluation of `C1VanishingMap.signedDualPairing`. -/
@[simp, grind =]
theorem signedDualPairing_apply (ν μ : SignedMeasure ℝ) (f : C1VanishingMap) :
    signedDualPairing ν μ f = ν.toC0DualCLM f.toC0 + μ.toC0DualCLM f.derivC0 :=
  rfl

/-- Vector-measure integral representation of `C1VanishingMap.signedDualPairing`. -/
theorem signedDualPairing_eq_integral (ν μ : SignedMeasure ℝ) (f : C1VanishingMap) :
    signedDualPairing ν μ f =
      (∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; ν]) +
        ∫ᵛ x, deriv f x ∂[ContinuousLinearMap.mul ℝ ℝ; μ] := by
  rw [signedDualPairing_apply, SignedMeasure.toC0DualCLM_eq_integral_mul,
    SignedMeasure.toC0DualCLM_eq_integral_mul]
  rfl

/-- Action of `C1VanishingMap.signedDualPairing` on test functions `ofTestFunction φ`. -/
theorem signedDualPairing_ofTestFunction (ν μ : SignedMeasure ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    signedDualPairing ν μ (ofTestFunction φ) =
      (∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; ν]) +
        ∫ᵛ x, deriv φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μ] := by
  rw [signedDualPairing_eq_integral]
  simp only [coe_ofTestFunction]

/-- `signedDualPairing 0 0` is the zero functional. -/
@[simp]
theorem signedDualPairing_zero : signedDualPairing (0 : SignedMeasure ℝ) 0 = 0 := by
  ext f; simp

/-- Additivity of `signedDualPairing` in the pair of signed measures `(ν, μ)`. -/
theorem signedDualPairing_add (ν₁ ν₂ μ₁ μ₂ : SignedMeasure ℝ) :
    signedDualPairing (ν₁ + ν₂) (μ₁ + μ₂) =
      signedDualPairing ν₁ μ₁ + signedDualPairing ν₂ μ₂ := by
  ext f
  simp only [signedDualPairing_apply, map_add, _root_.add_apply]
  ring

/-- Negation of `(ν, μ)` negates `signedDualPairing ν μ`. -/
theorem signedDualPairing_neg (ν μ : SignedMeasure ℝ) :
    signedDualPairing (-ν) (-μ) = -signedDualPairing ν μ := by
  ext f
  simp only [signedDualPairing_apply, map_neg, _root_.neg_apply]
  ring

/-- Subtraction of pairs of signed measures in `signedDualPairing`. -/
theorem signedDualPairing_sub (ν₁ ν₂ μ₁ μ₂ : SignedMeasure ℝ) :
    signedDualPairing (ν₁ - ν₂) (μ₁ - μ₂) =
      signedDualPairing ν₁ μ₁ - signedDualPairing ν₂ μ₂ := by
  ext f
  simp only [signedDualPairing_apply, map_sub, _root_.sub_apply]
  ring

/-- Real scalar homogeneity of `signedDualPairing` in `(ν, μ)`. -/
theorem signedDualPairing_smul (c : ℝ) (ν μ : SignedMeasure ℝ) :
    signedDualPairing (c • ν) (c • μ) = c • signedDualPairing ν μ := by
  ext f
  simp only [signedDualPairing_apply, map_smul, _root_.smul_apply, smul_eq_mul]
  ring

/-- Sharp operator norm upper bound `‖signedDualPairing ν μ‖ ≤ max ν.radonNorm μ.radonNorm`. -/
theorem norm_signedDualPairing_le (ν μ : SignedMeasure ℝ) :
    ‖signedDualPairing ν μ‖ ≤ max ν.radonNorm μ.radonNorm :=
  LinearMap.mkContinuous_norm_le _
    (le_max_of_le_left (SignedMeasure.radonNorm_nonneg ν)) _

/-- Additive operator norm upper bound `‖signedDualPairing ν μ‖ ≤ ν.radonNorm + μ.radonNorm`. -/
theorem norm_signedDualPairing_le_add (ν μ : SignedMeasure ℝ) :
    ‖signedDualPairing ν μ‖ ≤ ν.radonNorm + μ.radonNorm :=
  (norm_signedDualPairing_le ν μ).trans
    (max_le (le_add_of_nonneg_right (SignedMeasure.radonNorm_nonneg μ))
      (le_add_of_nonneg_left (SignedMeasure.radonNorm_nonneg ν)))

/-- **Signed $C^1_0(\mathbb{R})$ Riesz Representation Theorem**: every continuous real linear
functional `ℓ : StrongDual ℝ C1VanishingMap` is represented by a pair `(ν, μ)` of finite signed
Borel measures with regular total variations (equivalently regular Jordan parts) such that
`signedDualPairing ν μ = ℓ` and `max ν.radonNorm μ.radonNorm = ‖ℓ‖` (hence
`max ν.radonNorm μ.radonNorm ≤ ‖ℓ‖` and `‖signedDualPairing ν μ‖ = ‖ℓ‖`). -/
theorem exists_regular_signedDualPairing_eq (ℓ : StrongDual ℝ C1VanishingMap) :
    ∃ ν μ : SignedMeasure ℝ,
      ν.variation.Regular ∧ μ.variation.Regular ∧
      signedDualPairing ν μ = ℓ ∧
      max ν.radonNorm μ.radonNorm = ‖ℓ‖ := by
  let e : C1VanishingMap ≃ₗᵢ[ℝ] LinearMap.range toPairLi.toLinearMap := toPairLi.equivRange
  let ℓS : StrongDual ℝ (LinearMap.range toPairLi.toLinearMap) :=
    ℓ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hℓS_le : ‖ℓS‖ ≤ ‖ℓ‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ℓ) fun y ↦
    (ℓ.le_opNorm (e.symm y)).trans_eq (congrArg (‖ℓ‖ * ·) (e.symm.norm_map y))
  have hℓ_le : ‖ℓ‖ ≤ ‖ℓS‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ℓS) fun f ↦ by
    have hcomp : ℓS (e f) = ℓ f := congrArg ℓ (e.symm_apply_apply f)
    rw [← hcomp]
    exact (ℓS.le_opNorm (e f)).trans_eq (congrArg (‖ℓS‖ * ·) (e.norm_map f))
  have hℓS_norm : ‖ℓS‖ = ‖ℓ‖ := le_antisymm hℓS_le hℓ_le
  obtain ⟨L, hL_ext, hL_norm⟩ :=
    exists_extension_norm_eq (LinearMap.range toPairLi.toLinearMap) ℓS
  let singleLM (i : Fin 2) : C₀(ℝ, ℝ) →ₗ[ℝ] PiLp 1 (fun _ : Fin 2 ↦ C₀(ℝ, ℝ)) :=
    { toFun := PiLp.single (β := fun _ : Fin 2 ↦ C₀(ℝ, ℝ)) 1 i
      map_add' := fun _ _ ↦ PiLp.single_add (β := fun _ : Fin 2 ↦ C₀(ℝ, ℝ)) 1 i
      map_smul' := fun c u ↦ by
        ext j x
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj] }
  let singleCLM (i : Fin 2) : C₀(ℝ, ℝ) →L[ℝ] PiLp 1 (fun _ : Fin 2 ↦ C₀(ℝ, ℝ)) :=
    LinearMap.mkContinuous (singleLM i) 1 fun u ↦ by
      rw [one_mul]
      exact (PiLp.norm_single 1 (fun _ : Fin 2 ↦ C₀(ℝ, ℝ)) i u).le
  have h_split (f : C1VanishingMap) :
      toPairLi f = singleCLM 0 f.toC0 + singleCLM 1 f.derivC0 := by
    ext i x
    fin_cases i
    · dsimp only [singleCLM, singleLM]
      simp [toPairLi_apply_zero]
    · dsimp only [singleCLM, singleLM]
      simp [toPairLi_apply_one]
  let φ₀ : StrongDual ℝ C₀(ℝ, ℝ) := L.comp (singleCLM 0)
  let φ₁ : StrongDual ℝ C₀(ℝ, ℝ) := L.comp (singleCLM 1)
  have hφ_norm (i : Fin 2) : ‖L.comp (singleCLM i)‖ ≤ ‖ℓ‖ := by
    calc ‖L.comp (singleCLM i)‖ ≤ ‖L‖ * ‖singleCLM i‖ := L.opNorm_comp_le (singleCLM i)
      _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left
          (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg L)
      _ = ‖ℓ‖ := by rw [mul_one, hL_norm, hℓS_norm]
  obtain ⟨ν, hνp, hνn, hν_eq, hν_norm⟩ := SignedMeasure.exists_regular_toC0DualCLM_eq_and_norm φ₀
  obtain ⟨μ, hμp, hμn, hμ_eq, hμ_norm⟩ := SignedMeasure.exists_regular_toC0DualCLM_eq_and_norm φ₁
  have hν_reg : ν.variation.Regular :=
    (SignedMeasure.variation_regular_iff_jordanParts_regular ν).mpr ⟨hνp, hνn⟩
  have hμ_reg : μ.variation.Regular :=
    (SignedMeasure.variation_regular_iff_jordanParts_regular μ).mpr ⟨hμp, hμn⟩
  have h_eq : signedDualPairing ν μ = ℓ := by
    ext f
    rw [signedDualPairing_apply, hν_eq, hμ_eq]
    change L (singleCLM 0 f.toC0) + L (singleCLM 1 f.derivC0) = ℓ f
    rw [← map_add, ← h_split f]
    have hL_ef : L ((e f : LinearMap.range toPairLi.toLinearMap) :
        PiLp 1 (fun _ : Fin 2 ↦ C₀(ℝ, ℝ))) = ℓS (e f) := hL_ext (e f)
    have hℓS_ef : ℓS (e f) = ℓ f := congrArg ℓ (e.symm_apply_apply f)
    have hee : ((e f : LinearMap.range toPairLi.toLinearMap) :
        PiLp 1 (fun _ : Fin 2 ↦ C₀(ℝ, ℝ))) = toPairLi f := rfl
    rw [hee] at hL_ef
    exact hL_ef.trans hℓS_ef
  have hmax_le : max ν.radonNorm μ.radonNorm ≤ ‖ℓ‖ :=
    max_le (hν_norm ▸ hφ_norm 0) (hμ_norm ▸ hφ_norm 1)
  have hnorm_le : ‖ℓ‖ ≤ max ν.radonNorm μ.radonNorm := by
    rw [← h_eq]
    exact norm_signedDualPairing_le ν μ
  exact ⟨ν, μ, hν_reg, hμ_reg, h_eq, le_antisymm hmax_le hnorm_le⟩

end SignedDual

section ComplexDual

/-- Continuous `ℝ`-linear complex-valued dual pairing on `C1VanishingMap` induced by a pair
`(ν, μ)` of complex Borel measures via `f ↦ ∫ f dν + i ∫ f' dμ`. -/
def complexDualPairing (ν μ : ComplexMeasure ℝ) : C1VanishingMap →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ν.toC0DualCLM f.toC0 + Complex.I * μ.toC0DualCLM f.derivC0
      map_add' := fun f g ↦ by simp only [map_add]; ring
      map_smul' := fun c f ↦ by
        simp only [map_smul, Complex.real_smul, RingHom.id_apply]
        ring }
    (max (ν.variation.real Set.univ) (μ.variation.real Set.univ)) fun f ↦ by
      have h0 : ‖ν.toC0DualCLM f.toC0‖ ≤ ν.variation.real Set.univ * ‖f.toC0‖ :=
        (ν.toC0DualCLM.le_opNorm f.toC0).trans
          (mul_le_mul_of_nonneg_right (ComplexMeasure.norm_toC0DualCLM_le ν) (norm_nonneg _))
      have h1 :
          ‖Complex.I * μ.toC0DualCLM f.derivC0‖ ≤ μ.variation.real Set.univ * ‖f.derivC0‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
        exact (μ.toC0DualCLM.le_opNorm f.derivC0).trans
          (mul_le_mul_of_nonneg_right (ComplexMeasure.norm_toC0DualCLM_le μ) (norm_nonneg _))
      calc ‖ν.toC0DualCLM f.toC0 + Complex.I * μ.toC0DualCLM f.derivC0‖
          ≤ ‖ν.toC0DualCLM f.toC0‖ + ‖Complex.I * μ.toC0DualCLM f.derivC0‖ := norm_add_le _ _
        _ ≤ ν.variation.real Set.univ * ‖f.toC0‖ +
              μ.variation.real Set.univ * ‖f.derivC0‖ := add_le_add h0 h1
        _ ≤ max (ν.variation.real Set.univ) (μ.variation.real Set.univ) * ‖f.toC0‖ +
              max (ν.variation.real Set.univ) (μ.variation.real Set.univ) * ‖f.derivC0‖ := by
            gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
        _ = max (ν.variation.real Set.univ) (μ.variation.real Set.univ) * ‖f‖ := by
            rw [← mul_add, norm_eq_add]

/-- Definitional unfolding of `C1VanishingMap.complexDualPairing`. -/
theorem complexDualPairing_def (ν μ : ComplexMeasure ℝ) (f : C1VanishingMap) :
    complexDualPairing ν μ f = ν.toC0DualCLM f.toC0 + Complex.I * μ.toC0DualCLM f.derivC0 :=
  rfl

/-- Evaluation of `C1VanishingMap.complexDualPairing`. -/
@[simp, grind =]
theorem complexDualPairing_apply (ν μ : ComplexMeasure ℝ) (f : C1VanishingMap) :
    complexDualPairing ν μ f = ν.toC0DualCLM f.toC0 + Complex.I * μ.toC0DualCLM f.derivC0 :=
  rfl

/-- Vector-measure integral formula for `C1VanishingMap.complexDualPairing`. -/
theorem complexDualPairing_eq_integral (ν μ : ComplexMeasure ℝ) (f : C1VanishingMap) :
    complexDualPairing ν μ f =
      (∫ᵛ x, (f x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) +
        Complex.I * ∫ᵛ x, ((deriv f x : ℝ) : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  rw [complexDualPairing_apply, ComplexMeasure.toC0DualCLM_apply, ComplexMeasure.toC0DualCLM_apply]
  rfl

/-- Action of `C1VanishingMap.complexDualPairing` on test functions `ofTestFunction φ`. -/
theorem complexDualPairing_ofTestFunction (ν μ : ComplexMeasure ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    complexDualPairing ν μ (ofTestFunction φ) =
      (∫ᵛ x, (φ x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) +
        Complex.I * ∫ᵛ x, ((deriv φ x : ℝ) : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  rw [complexDualPairing_eq_integral]
  simp only [coe_ofTestFunction]

/-- Real part of `complexDualPairing ν μ f` in terms of `ComplexMeasure.re ν` and
`ComplexMeasure.im μ`. -/
theorem re_complexDualPairing_apply (ν μ : ComplexMeasure ℝ) (f : C1VanishingMap) :
    (complexDualPairing ν μ f).re =
      (ComplexMeasure.re ν).toC0DualCLM f.toC0 - (ComplexMeasure.im μ).toC0DualCLM f.derivC0 := by
  rw [complexDualPairing_apply, Complex.add_re, Complex.I_mul_re,
    ComplexMeasure.re_toC0DualCLM_apply, ComplexMeasure.im_toC0DualCLM_apply, sub_eq_add_neg]

/-- Imaginary part of `complexDualPairing ν μ f` in terms of `ComplexMeasure.im ν` and
`ComplexMeasure.re μ`. -/
theorem im_complexDualPairing_apply (ν μ : ComplexMeasure ℝ) (f : C1VanishingMap) :
    (complexDualPairing ν μ f).im =
      (ComplexMeasure.im ν).toC0DualCLM f.toC0 + (ComplexMeasure.re μ).toC0DualCLM f.derivC0 := by
  rw [complexDualPairing_apply, Complex.add_im, Complex.I_mul_im,
    ComplexMeasure.im_toC0DualCLM_apply, ComplexMeasure.re_toC0DualCLM_apply]

/-- `complexDualPairing 0 0` is the zero operator. -/
@[simp]
theorem complexDualPairing_zero : complexDualPairing (0 : ComplexMeasure ℝ) 0 = 0 := by
  ext f; simp

/-- Additivity of `complexDualPairing` in `(ν, μ)`. -/
theorem complexDualPairing_add (ν₁ ν₂ μ₁ μ₂ : ComplexMeasure ℝ) :
    complexDualPairing (ν₁ + ν₂) (μ₁ + μ₂) =
      complexDualPairing ν₁ μ₁ + complexDualPairing ν₂ μ₂ := by
  ext f
  simp only [complexDualPairing_apply, map_add, _root_.add_apply]
  ring

/-- Negation of `(ν, μ)` negates `complexDualPairing ν μ`. -/
theorem complexDualPairing_neg (ν μ : ComplexMeasure ℝ) :
    complexDualPairing (-ν) (-μ) = -complexDualPairing ν μ := by
  ext f
  simp only [complexDualPairing_apply, map_neg, _root_.neg_apply]
  ring

/-- Subtraction of pairs of complex measures in `complexDualPairing`. -/
theorem complexDualPairing_sub (ν₁ ν₂ μ₁ μ₂ : ComplexMeasure ℝ) :
    complexDualPairing (ν₁ - ν₂) (μ₁ - μ₂) =
      complexDualPairing ν₁ μ₁ - complexDualPairing ν₂ μ₂ := by
  ext f
  simp only [complexDualPairing_apply, map_sub, _root_.sub_apply]
  ring

/-- Real scalar homogeneity of `complexDualPairing` in `(ν, μ)`. -/
theorem complexDualPairing_smul (c : ℝ) (ν μ : ComplexMeasure ℝ) :
    complexDualPairing (c • ν) (c • μ) = c • complexDualPairing ν μ := by
  ext f
  simp only [complexDualPairing_apply, map_smul, _root_.smul_apply, Complex.real_smul]
  ring

/-- Sharp operator norm upper bound
`‖complexDualPairing ν μ‖ ≤ max (ν.variation.real Set.univ) (μ.variation.real Set.univ)`. -/
theorem norm_complexDualPairing_le (ν μ : ComplexMeasure ℝ) :
    ‖complexDualPairing ν μ‖ ≤ max (ν.variation.real Set.univ) (μ.variation.real Set.univ) :=
  LinearMap.mkContinuous_norm_le _ (le_max_of_le_left measureReal_nonneg) _

private lemma complexMeasure_variation_real_univ_le (σ : ComplexMeasure ℝ) :
    σ.variation.real Set.univ ≤
      (ComplexMeasure.re σ).radonNorm + (ComplexMeasure.im σ).radonNorm := by
  have hle : σ.variation ≤ (ComplexMeasure.re σ).variation + (ComplexMeasure.im σ).variation := by
    conv_lhs =>
      rw [← VectorMeasure.scalarMeasureOfReal_realPart_add_I_smul_imagPart (μ := σ),
        VectorMeasure.scalarMeasureRealPart_eq_re, VectorMeasure.scalarMeasureImagPart_eq_im]
    refine VectorMeasure.variation_add_le.trans (add_le_add ?_ ?_)
    · rw [VectorMeasure.variation_scalarMeasureOfReal]
    · rw [VectorMeasure.variation_smul]
      simp [VectorMeasure.variation_scalarMeasureOfReal]
  rw [measureReal_def, SignedMeasure.radonNorm_def, SignedMeasure.radonNorm_def,
    SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_eq_variation,
    measureReal_def, measureReal_def,
    ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) (hle Set.univ)

/-- **Complex $C^1_0(\mathbb{R})$ Riesz Representation Theorem**: every continuous `ℝ`-linear
functional `Λ : C1VanishingMap →L[ℝ] ℂ` is represented by a pair `(ν, μ)` of complex Borel
measures with regular variations such that `complexDualPairing ν μ = Λ`,
`ν.variation.real Set.univ ≤ 2 * ‖Λ‖`, and `μ.variation.real Set.univ ≤ 2 * ‖Λ‖`. -/
theorem exists_regular_complexDualPairing_eq (Λ : C1VanishingMap →L[ℝ] ℂ) :
    ∃ ν μ : ComplexMeasure ℝ,
      ν.variation.Regular ∧ μ.variation.Regular ∧
      complexDualPairing ν μ = Λ ∧
      ν.variation.real Set.univ ≤ 2 * ‖Λ‖ ∧
      μ.variation.real Set.univ ≤ 2 * ‖Λ‖ := by
  let Λre : StrongDual ℝ C1VanishingMap := Complex.reCLM.comp Λ
  let Λim : StrongDual ℝ C1VanishingMap := Complex.imCLM.comp Λ
  have hΛre_norm : ‖Λre‖ ≤ ‖Λ‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Λ) fun f ↦ by
      simpa [Λre, Real.norm_eq_abs] using (Complex.abs_re_le_norm (Λ f)).trans (Λ.le_opNorm f)
  have hΛim_norm : ‖Λim‖ ≤ ‖Λ‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Λ) fun f ↦ by
      simpa [Λim, Real.norm_eq_abs] using (Complex.abs_im_le_norm (Λ f)).trans (Λ.le_opNorm f)
  obtain ⟨ν₁, μ₁, hν₁_reg, hμ₁_reg, h₁_eq, h₁_norm⟩ := exists_regular_signedDualPairing_eq Λre
  obtain ⟨ν₂, μ₂, hν₂_reg, hμ₂_reg, h₂_eq, h₂_norm⟩ := exists_regular_signedDualPairing_eq Λim
  let ν : ComplexMeasure ℝ := ν₁.toComplexMeasure ν₂
  let μ : ComplexMeasure ℝ := μ₂.toComplexMeasure (-μ₁)
  have hnegμ₁_reg : (-μ₁).variation.Regular := by
    simpa only [VectorMeasure.variation_neg] using hμ₁_reg
  have hν_reg : ν.variation.Regular :=
    (ComplexMeasure.variation_regular_iff_re_im_regular ν).mpr (by
      simpa only [ν, SignedMeasure.re_toComplexMeasure, SignedMeasure.im_toComplexMeasure] using
        ⟨hν₁_reg, hν₂_reg⟩)
  have hμ_reg : μ.variation.Regular :=
    (ComplexMeasure.variation_regular_iff_re_im_regular μ).mpr (by
      simpa only [μ, SignedMeasure.re_toComplexMeasure, SignedMeasure.im_toComplexMeasure] using
        ⟨hμ₂_reg, hnegμ₁_reg⟩)
  have h_eq : complexDualPairing ν μ = Λ := by
    ext f
    apply Complex.ext
    · have hre := DFunLike.congr_fun h₁_eq f
      rw [re_complexDualPairing_apply]
      simp only [ν, μ, SignedMeasure.re_toComplexMeasure, SignedMeasure.im_toComplexMeasure,
        map_neg, _root_.neg_apply, sub_neg_eq_add]
      simpa only [Λre, signedDualPairing_apply, ContinuousLinearMap.comp_apply,
        Complex.reCLM_apply] using hre
    · have him := DFunLike.congr_fun h₂_eq f
      rw [im_complexDualPairing_apply]
      simp only [ν, μ, SignedMeasure.re_toComplexMeasure, SignedMeasure.im_toComplexMeasure]
      simpa only [Λim, signedDualPairing_apply, ContinuousLinearMap.comp_apply,
        Complex.imCLM_apply] using him
  have hν₁_le : ν₁.radonNorm ≤ ‖Λ‖ :=
    (le_max_left ν₁.radonNorm μ₁.radonNorm).trans (h₁_norm.trans_le hΛre_norm)
  have hμ₁_le : μ₁.radonNorm ≤ ‖Λ‖ :=
    (le_max_right ν₁.radonNorm μ₁.radonNorm).trans (h₁_norm.trans_le hΛre_norm)
  have hν₂_le : ν₂.radonNorm ≤ ‖Λ‖ :=
    (le_max_left ν₂.radonNorm μ₂.radonNorm).trans (h₂_norm.trans_le hΛim_norm)
  have hμ₂_le : μ₂.radonNorm ≤ ‖Λ‖ :=
    (le_max_right ν₂.radonNorm μ₂.radonNorm).trans (h₂_norm.trans_le hΛim_norm)
  have hν_var : ν.variation.real Set.univ ≤ 2 * ‖Λ‖ := by
    have h := complexMeasure_variation_real_univ_le ν
    simp only [ν, SignedMeasure.re_toComplexMeasure, SignedMeasure.im_toComplexMeasure] at h
    linarith
  have hμ_var : μ.variation.real Set.univ ≤ 2 * ‖Λ‖ := by
    have h := complexMeasure_variation_real_univ_le μ
    simp only [μ, SignedMeasure.re_toComplexMeasure, SignedMeasure.im_toComplexMeasure,
      SignedMeasure.radonNorm_neg] at h
    linarith
  exact ⟨ν, μ, hν_reg, hμ_reg, h_eq, hν_var, hμ_var⟩

end ComplexDual

section IntegrationByPartsAndWitnesses

/-- Evaluation of `complexDualPairing` on a pair of complex Dirac measures `(z₁ δ_u, z₃ δ_v)`. -/
theorem complexDualPairing_dirac (u v : ℝ) (z₁ z₃ : ℂ) (f : C1VanishingMap) :
    complexDualPairing (VectorMeasure.dirac u z₁) (VectorMeasure.dirac v z₃) f =
      z₁ * (f u : ℂ) + Complex.I * z₃ * ((deriv f v : ℝ) : ℂ) := by
  rw [complexDualPairing_eq_integral]
  change (∫ᵛ x, (Complex.ofReal ∘ ⇑f) x ∂[ContinuousLinearMap.mul ℝ ℂ; VectorMeasure.dirac u z₁]) +
      Complex.I * ∫ᵛ x, (Complex.ofReal ∘ deriv (⇑f)) x
        ∂[ContinuousLinearMap.mul ℝ ℂ; VectorMeasure.dirac v z₃] = _
  rw [VectorMeasure.integral_dirac'
      (Complex.continuous_ofReal.comp f.continuous).stronglyMeasurable,
    VectorMeasure.integral_dirac'
      (Complex.continuous_ofReal.comp f.continuous_deriv).stronglyMeasurable]
  simp only [Function.comp_def, ContinuousLinearMap.mul_apply']
  ring

/-- **Positive Dirac witness on `C1VanishingMap`**: the Dirac pair `(δ₀, δ₀)` has regular
variation, evaluates `f ↦ f(0) + i f'(0)`, and defines a nonzero functional on
`C1VanishingMap`. -/
theorem exists_regular_complexDualPairing_dirac_witness :
    let ν : ComplexMeasure ℝ := VectorMeasure.dirac (0 : ℝ) (1 : ℂ)
    let μ : ComplexMeasure ℝ := VectorMeasure.dirac (0 : ℝ) (1 : ℂ)
    ν.variation.Regular ∧ μ.variation.Regular ∧
    (∀ f : C1VanishingMap,
      complexDualPairing ν μ f = (f 0 : ℂ) + Complex.I * ((deriv f 0 : ℝ) : ℂ)) ∧
    complexDualPairing ν μ ≠ 0 := by
  intro ν μ
  have hreg : (VectorMeasure.dirac (0 : ℝ) (1 : ℂ)).variation.Regular := by
    rw [VectorMeasure.variation_dirac, eNorm_one, one_smul]
    infer_instance
  have heval (f : C1VanishingMap) :
      complexDualPairing ν μ f = (f 0 : ℂ) + Complex.I * ((deriv f 0 : ℝ) : ℂ) := by
    rw [show ν = VectorMeasure.dirac 0 1 from rfl, show μ = VectorMeasure.dirac 0 1 from rfl,
      complexDualPairing_dirac, one_mul, mul_one]
  have hne : complexDualPairing ν μ ≠ 0 := by
    intro h0
    obtain ⟨_, χ, _, _, _, hχ_one, _⟩ := exists_mollifier_and_cutoff_testFunctions
    have hb := DFunLike.congr_fun h0 (ofTestFunction χ)
    have hval := heval (ofTestFunction χ)
    have hχ0 : χ 0 = 1 := hχ_one 0 (by constructor <;> norm_num)
    have hderiv0 : deriv χ 0 = 0 := by
      have hev : (χ : ℝ → ℝ) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num) (by norm_num)) fun x hx ↦
          hχ_one x (Ioo_subset_Icc_self hx)
      rw [hev.deriv_eq, deriv_const]
    rw [hval, ofTestFunction_apply, coe_ofTestFunction, hχ0, hderiv0] at hb
    norm_num at hb
  exact ⟨hreg, hreg, heval, hne⟩

/-- **Integration-by-parts kernel on `C1VanishingMap`**: if a complex Borel measure `w` on `ℝ`
is supported in a compact interval `[a, b]` (`w.variation [a, b]ᶜ = 0`) and has zero total mass
`w Set.univ = 0`, then `(i • w, w((-∞, ·]) dt)` is a regular pair representing the zero
functional on `C1VanishingMap`. -/
theorem complexDualPairing_ibp_kernel_eq_zero (w : ComplexMeasure ℝ) {a b : ℝ}
    (hw_supp : w.variation (Set.Icc a b)ᶜ = 0) (hw_univ : w Set.univ = 0) :
    let ν : ComplexMeasure ℝ := Complex.I • w
    let μ : ComplexMeasure ℝ := volume.withDensityᵥ (fun t : ℝ ↦ w (Set.Iic t))
    ν.variation.Regular ∧ μ.variation.Regular ∧ complexDualPairing ν μ = 0 := by
  intro ν μ
  let g : ℝ → ℂ := fun t ↦ w (Set.Iic t)
  have hg_zero : ∀ t ∉ Set.Icc a b, g t = 0 := by
    intro t ht
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with hta | hbt
    · have hsub : Set.Iic t ⊆ (Set.Icc a b)ᶜ := fun x hx hmem ↦ by
        rw [mem_Iic] at hx; rw [mem_Icc] at hmem; linarith [hmem.1]
      have hvar : w.variation (Set.Iic t) = 0 :=
        nonpos_iff_eq_zero.mp ((measure_mono hsub).trans hw_supp.le)
      have hnorm : ‖w (Set.Iic t)‖ₑ = 0 :=
        nonpos_iff_eq_zero.mp ((VectorMeasure.eNorm_measure_le_variation w (Set.Iic t)).trans
          hvar.le)
      exact eNorm_eq_zero.mp hnorm
    · have hsub : Set.Ioi t ⊆ (Set.Icc a b)ᶜ := fun x hx hmem ↦ by
        rw [mem_Ioi] at hx; rw [mem_Icc] at hmem; linarith [hmem.2]
      have hvar : w.variation (Set.Ioi t) = 0 :=
        nonpos_iff_eq_zero.mp ((measure_mono hsub).trans hw_supp.le)
      have hIoi : w (Set.Ioi t) = 0 := eNorm_eq_zero.mp <| nonpos_iff_eq_zero.mp <|
        (VectorMeasure.eNorm_measure_le_variation w (Set.Ioi t)).trans hvar.le
      have hunion : w (Set.Iic t) + w (Set.Ioi t) = w Set.univ := by
        rw [← VectorMeasure.of_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Iic
          measurableSet_Ioi, Iic_union_Ioi]
      simpa [g, hw_univ, hIoi] using hunion
  have hg_meas : Measurable g := by
    let σ₁ := ComplexMeasure.re w
    let σ₂ := ComplexMeasure.im w
    have hsm (σ : SignedMeasure ℝ) : Measurable (fun t : ℝ ↦ σ (Set.Iic t)) := by
      have hsub : (fun t : ℝ ↦ σ (Set.Iic t)) = fun t : ℝ ↦
          σ.toJordanDecomposition.posPart.real (Set.Iic t) -
            σ.toJordanDecomposition.negPart.real (Set.Iic t) := funext fun t ↦
        σ.apply_eq_posPart_real_sub_negPart_real measurableSet_Iic
      rw [hsub]
      have hmono₁ : Monotone (fun t : ℝ ↦ σ.toJordanDecomposition.posPart.real (Set.Iic t)) :=
        fun _ _ h ↦ measureReal_mono (Iic_subset_Iic.mpr h)
      have hmono₂ : Monotone (fun t : ℝ ↦ σ.toJordanDecomposition.negPart.real (Set.Iic t)) :=
        fun _ _ h ↦ measureReal_mono (Iic_subset_Iic.mpr h)
      exact hmono₁.measurable.sub hmono₂.measurable
    have hg_split : g = fun t : ℝ ↦ (σ₁ (Set.Iic t) : ℂ) + Complex.I * (σ₂ (Set.Iic t) : ℂ) := by
      ext t
      have hre : (w (Set.Iic t)).re = σ₁ (Set.Iic t) := rfl
      have him : (w (Set.Iic t)).im = σ₂ (Set.Iic t) := rfl
      apply Complex.ext <;> simp [g, hre, him]
    rw [hg_split]
    exact (Complex.continuous_ofReal.measurable.comp (hsm σ₁)).add
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hsm σ₂)))
  have hg_int : Integrable g volume := by
    have hbd : ∀ t, ‖g t‖ ≤ (Set.Icc a b).indicator (fun _ ↦ w.variation.real Set.univ) t := by
      intro t
      by_cases ht : t ∈ Set.Icc a b
      · rw [indicator_of_mem ht]
        exact (VectorMeasure.norm_measure_le_variation).trans (measureReal_mono (subset_univ _))
      · simp [hg_zero t ht, indicator_of_notMem ht]
    refine ((integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
      measurableSet_Icc).mono' hg_meas.aestronglyMeasurable (ae_of_all _ hbd)
  have hν_reg : ν.variation.Regular := by infer_instance
  have hμ_reg : μ.variation.Regular := by infer_instance
  have hzero : complexDualPairing ν μ = 0 := by
    refine continuousLinearMap_ext fun φ ↦ ?_
    rw [_root_.zero_apply, complexDualPairing_ofTestFunction]
    have h1 : ∫ᵛ x, (φ x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; ν] =
        Complex.I * ∫ᵛ x, (φ x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; w] :=
      VectorMeasure.integral_smul_vectorMeasure_mul w Complex.I _
    have h2 : ∫ᵛ x, ((deriv φ x : ℝ) : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
        ∫ x, deriv φ x • g x := by
      rw [VectorMeasure.integral_mul_withDensityᵥ hg_int]
      congr 1 with x
    have hibp : ∫ x, deriv φ x • g x = -∫ᵛ x, φ x ∂•w :=
      VectorMeasure.integral_deriv_smul_apply_Iic_eq_neg_integral w
        (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
    have hφw : w.Integrable (φ : ℝ → ℝ) :=
      φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    have hcompat : ∫ᵛ x, (φ x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; w] = ∫ᵛ x, φ x ∂•w := by
      have hm := VectorMeasure.map_integral_comp_eq_integral_mapRangeL w hφw
        Complex.ofRealCLM (ContinuousLinearMap.id ℝ ℂ) (ContinuousLinearMap.id ℝ ℂ)
        (B := ContinuousLinearMap.mul ℝ ℂ)
        (B' := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ))
        fun x y ↦ by simp [Complex.real_smul]
      have hid : VectorMeasure.mapRangeL (ContinuousLinearMap.id ℝ ℂ) w = w := by
        ext s; simp
      simpa only [hid, ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply] using hm
    rw [h1, h2, hibp, hcompat]
    ring
  exact ⟨hν_reg, hμ_reg, hzero⟩

/-- **Integration-by-parts non-uniqueness invariance**: adding `(i • w, w((-∞, ·]) dt)` for a
compactly supported zero-mass complex measure `w` leaves `complexDualPairing` unchanged. -/
theorem complexDualPairing_add_ibp_kernel (ν₀ μ₀ w : ComplexMeasure ℝ) {a b : ℝ}
    (hw_supp : w.variation (Set.Icc a b)ᶜ = 0) (hw_univ : w Set.univ = 0) :
    complexDualPairing (ν₀ + Complex.I • w)
        (μ₀ + volume.withDensityᵥ (fun t : ℝ ↦ w (Set.Iic t))) =
      complexDualPairing ν₀ μ₀ := by
  have hk := (complexDualPairing_ibp_kernel_eq_zero w hw_supp hw_univ).2.2
  rw [complexDualPairing_add, hk, add_zero]

/-- **Smooth integration-by-parts kernel on `C1VanishingMap`**: for any `C¹` compactly
supported function `w : ℝ → ℂ`, the pair `(i w' dt, w dt)` has regular variations and represents
the zero functional on `C1VanishingMap`. -/
theorem complexDualPairing_smooth_ibp_kernel_eq_zero {w : ℝ → ℂ}
    (hw : ContDiff ℝ 1 w) (hw_supp : HasCompactSupport w) :
    let ν : ComplexMeasure ℝ := Complex.I • volume.withDensityᵥ (deriv w)
    let μ : ComplexMeasure ℝ := volume.withDensityᵥ w
    ν.variation.Regular ∧ μ.variation.Regular ∧ complexDualPairing ν μ = 0 := by
  intro ν μ
  have hw_int : Integrable w volume := hw.continuous.integrable_of_hasCompactSupport hw_supp
  have hdw_int : Integrable (deriv w) volume :=
    (hw.continuous_deriv le_rfl).integrable_of_hasCompactSupport hw_supp.deriv
  have hν_reg : ν.variation.Regular := by infer_instance
  have hμ_reg : μ.variation.Regular := by infer_instance
  refine ⟨hν_reg, hμ_reg, ?_⟩
  ext f
  rw [_root_.zero_apply, complexDualPairing_eq_integral]
  have h1 : ∫ᵛ x, (f x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; ν] =
      Complex.I * ∫ x, (f x : ℂ) * deriv w x := by
    rw [VectorMeasure.integral_smul_vectorMeasure_mul,
      VectorMeasure.integral_mul_withDensityᵥ hdw_int]
  have h2 : ∫ᵛ x, ((deriv f x : ℝ) : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
      ∫ x, ((deriv f x : ℝ) : ℂ) * w x :=
    VectorMeasure.integral_mul_withDensityᵥ hw_int
  have hprod_int : Integrable (fun x : ℝ ↦ (f x : ℂ) * w x) volume :=
    ((Complex.continuous_ofReal.comp f.continuous).mul
      hw.continuous).integrable_of_hasCompactSupport hw_supp.mul_left
  have hderiv_int :
      Integrable (fun x : ℝ ↦ ((deriv f x : ℝ) : ℂ) * w x + (f x : ℂ) * deriv w x) volume :=
    (((Complex.continuous_ofReal.comp f.continuous_deriv).mul hw.continuous).add
      ((Complex.continuous_ofReal.comp f.continuous).mul
        (hw.continuous_deriv le_rfl))).integrable_of_hasCompactSupport
      (hw_supp.mul_left.add hw_supp.deriv.mul_left)
  have hhasDeriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (f t : ℂ) * w t)
      (((deriv f x : ℝ) : ℂ) * w x + (f x : ℂ) * deriv w x) x := fun x ↦ by
    have hf' : HasDerivAt (fun t : ℝ ↦ (f t : ℂ)) ((deriv f x : ℝ) : ℂ) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (f.hasDerivAt x)
    exact hf'.mul (hw.differentiable one_ne_zero x).hasDerivAt
  have hftc : ∫ x, (((deriv f x : ℝ) : ℂ) * w x + (f x : ℂ) * deriv w x) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hhasDeriv hderiv_int hprod_int
  have hadd1 : Integrable (fun x : ℝ ↦ ((deriv f x : ℝ) : ℂ) * w x) volume :=
    ((Complex.continuous_ofReal.comp f.continuous_deriv).mul
      hw.continuous).integrable_of_hasCompactSupport hw_supp.mul_left
  have hadd2 : Integrable (fun x : ℝ ↦ (f x : ℂ) * deriv w x) volume :=
    ((Complex.continuous_ofReal.comp f.continuous).mul
      (hw.continuous_deriv le_rfl)).integrable_of_hasCompactSupport hw_supp.deriv.mul_left
  rw [h1, h2, ← mul_add, add_comm (∫ x, (f x : ℂ) * deriv w x), ← integral_add hadd1 hadd2,
    hftc, mul_zero]

/-- **Non-uniqueness witness for complex `C¹₀(ℝ)` representation**: the pair
`(i (δ₀ - δ₁), 1_{[0,1]} dt)` consists of nonzero complex Borel measures with regular variations
whose `complexDualPairing` vanishes identically on `C1VanishingMap`. -/
theorem exists_nonzero_regular_complexDualPairing_eq_zero :
    let ν : ComplexMeasure ℝ :=
      Complex.I • (VectorMeasure.dirac (0 : ℝ) (1 : ℂ) - VectorMeasure.dirac (1 : ℝ) (1 : ℂ))
    let μ : ComplexMeasure ℝ :=
      (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensityᵥ (fun _ ↦ (1 : ℂ))
    ν.variation.Regular ∧ μ.variation.Regular ∧
    ν ≠ 0 ∧ μ ≠ 0 ∧ complexDualPairing ν μ = 0 := by
  intro ν μ
  have hν_reg : ν.variation.Regular := by infer_instance
  have hμ_reg : μ.variation.Regular := by infer_instance
  have hν_one : ν ({1} : Set ℝ) = -Complex.I := by
    simp [ν, VectorMeasure.dirac_apply_of_mem, VectorMeasure.dirac_apply_of_notMem]
  have hν_ne : ν ≠ 0 := by
    intro h0
    have hval := congrArg (fun m : ComplexMeasure ℝ ↦ m ({1} : Set ℝ)) h0
    rw [hν_one] at hval
    norm_num at hval
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hμ_icc : μ (Set.Icc (0 : ℝ) 1) = (1 : ℂ) := by
    rw [withDensityᵥ_one_apply measurableSet_Icc, measureReal_restrict_apply measurableSet_Icc,
      Set.inter_self, Real.volume_real_Icc]
    norm_num
  have hμ_ne : μ ≠ 0 := by
    intro h0
    have hval := congrArg (fun m : ComplexMeasure ℝ ↦ m (Set.Icc (0 : ℝ) 1)) h0
    rw [hμ_icc] at hval
    norm_num at hval
  have hzero : complexDualPairing ν μ = 0 := by
    ext f
    rw [_root_.zero_apply, complexDualPairing_eq_integral]
    have h1 : ∫ᵛ x, (f x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; ν] =
        Complex.I * ((f 0 : ℂ) - (f 1 : ℂ)) := by
      have hf_int₀ : (VectorMeasure.dirac (0 : ℝ) (1 : ℂ)).Integrable (fun x ↦ (f x : ℂ)) :=
        Integrable.of_bound (Complex.continuous_ofReal.comp f.continuous).aestronglyMeasurable
          ‖f‖ (ae_of_all _ fun x ↦ by simpa [Complex.norm_real] using f.abs_apply_le_norm x)
      have hf_int₁ : (VectorMeasure.dirac (1 : ℝ) (1 : ℂ)).Integrable (fun x ↦ (f x : ℂ)) :=
        Integrable.of_bound (Complex.continuous_ofReal.comp f.continuous).aestronglyMeasurable
          ‖f‖ (ae_of_all _ fun x ↦ by simpa [Complex.norm_real] using f.abs_apply_le_norm x)
      rw [VectorMeasure.integral_smul_vectorMeasure_mul,
        VectorMeasure.integral_sub_vectorMeasure hf_int₀ hf_int₁]
      change Complex.I *
          ((∫ᵛ x, (Complex.ofReal ∘ ⇑f) x ∂[ContinuousLinearMap.mul ℝ ℂ; VectorMeasure.dirac 0 1]) -
          ∫ᵛ x, (Complex.ofReal ∘ ⇑f) x ∂[ContinuousLinearMap.mul ℝ ℂ; VectorMeasure.dirac 1 1]) = _
      rw [VectorMeasure.integral_dirac'
          (Complex.continuous_ofReal.comp f.continuous).stronglyMeasurable,
        VectorMeasure.integral_dirac'
          (Complex.continuous_ofReal.comp f.continuous).stronglyMeasurable]
      simp [ContinuousLinearMap.mul_apply']
    have h2 : ∫ᵛ x, ((deriv f x : ℝ) : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
        ((f 1 - f 0 : ℝ) : ℂ) := by
      rw [VectorMeasure.integral_mul_withDensityᵥ_one]
      have hcomm := Complex.ofRealCLM.integral_comp_comm
        (f.continuous_deriv.integrableOn_Icc (μ := volume) (a := (0 : ℝ)) (b := 1))
      dsimp only [Complex.ofRealCLM_apply] at hcomm
      rw [hcomm]
      congr 1
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ f.hasDerivAt x)
        (f.continuous_deriv.intervalIntegrable 0 1)
    rw [h1, h2]
    push_cast
    ring
  exact ⟨hν_reg, hμ_reg, hν_ne, hμ_ne, hzero⟩

/-- **Non-uniqueness witness for signed `C¹₀(ℝ)` representation**: the pair
`(δ₀ - δ₁, 1_{[0,1]} dt)` consists of nonzero signed Borel measures with regular variations
whose `signedDualPairing` vanishes identically on `C1VanishingMap`. -/
theorem exists_nonzero_regular_signedDualPairing_eq_zero :
    let ν : SignedMeasure ℝ :=
      (Measure.dirac (0 : ℝ)).toSignedMeasure - (Measure.dirac (1 : ℝ)).toSignedMeasure
    let μ : SignedMeasure ℝ :=
      (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensityᵥ (fun _ ↦ (1 : ℝ))
    ν.variation.Regular ∧ μ.variation.Regular ∧
    ν ≠ 0 ∧ μ ≠ 0 ∧ signedDualPairing ν μ = 0 := by
  intro ν μ
  have hν_reg : ν.variation.Regular := by infer_instance
  have hμ_reg : μ.variation.Regular := by infer_instance
  have hν_one : ν ({1} : Set ℝ) = -1 := by
    simp [ν, Measure.toSignedMeasure_apply_measurable (measurableSet_singleton (1 : ℝ)),
      measureReal_def]
  have hν_ne : ν ≠ 0 := by
    intro h0
    have hval := congrArg (fun m : SignedMeasure ℝ ↦ m ({1} : Set ℝ)) h0
    rw [hν_one] at hval
    norm_num at hval
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hμ_icc : μ (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [withDensityᵥ_one_apply measurableSet_Icc, measureReal_restrict_apply measurableSet_Icc,
      Set.inter_self, Real.volume_real_Icc]
    norm_num
  have hμ_ne : μ ≠ 0 := by
    intro h0
    have hval := congrArg (fun m : SignedMeasure ℝ ↦ m (Set.Icc (0 : ℝ) 1)) h0
    rw [hμ_icc] at hval
    norm_num at hval
  have hzero : signedDualPairing ν μ = 0 := by
    ext f
    rw [_root_.zero_apply, signedDualPairing_eq_integral]
    have h1 : ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; ν] = f 0 - f 1 := by
      have hf_int₀ : Integrable (f : ℝ → ℝ) (Measure.dirac (0 : ℝ)) :=
        Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
          (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using f.abs_apply_le_norm x)
      have hf_int₁ : Integrable (f : ℝ → ℝ) (Measure.dirac (1 : ℝ)) :=
        Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
          (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using f.abs_apply_le_norm x)
      rw [VectorMeasure.integral_mul_toSignedMeasure_sub hf_int₀ hf_int₁,
        integral_dirac, integral_dirac]
    have h2 : ∫ᵛ x, deriv f x ∂[ContinuousLinearMap.mul ℝ ℝ; μ] = f 1 - f 0 := by
      rw [VectorMeasure.integral_mul_withDensityᵥ_one,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ f.hasDerivAt x)
        (f.continuous_deriv.intervalIntegrable 0 1)
    rw [h1, h2]
    ring
  exact ⟨hν_reg, hμ_reg, hν_ne, hμ_ne, hzero⟩

end IntegrationByPartsAndWitnesses

end C1VanishingMap
