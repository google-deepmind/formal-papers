module

public import PaperLib.Analysis.Sobolev.PeriodicBox.RealSpace

import TauCeti.Analysis.Normed.Lp.DiscreteConvolution

/-!
# Fourier Multipliers, Differential Operators, Leray Projection, and Tame Sobolev Products

Fourier multiplier operators, periodic differential operators, the Leray divergence-free
projection, and tame `Hˢ × Hᵗ → Hᵗ` bilinear products with Leibniz rules on
`PeriodicBoxSobolev` and `RealPeriodicBoxSobolev`.

## Main declarations

* Multipliers: `PeriodicBox.multiplier`, `PeriodicBox.realMultiplier`,
  `PeriodicBox.realMultiplierEquiv`, `PeriodicBox.zeroMeanRealMultiplier`,
  `PeriodicBox.zeroMeanRealMultiplierEquiv`.
* Differential operators & inverse Laplacian: `PeriodicBox.partialDerivLe`,
  `PeriodicBox.realPartialDeriv`, `PeriodicBox.inner_realInclusion_realPartialDeriv_eq_neg`,
  `PeriodicBox.realPartialDeriv_realCosMode`, `PeriodicBox.realPartialDeriv_realSinMode`,
  `PeriodicBox.laplacian`, `PeriodicBox.realLaplacian`, `PeriodicBox.invLaplacianBound`,
  `PeriodicBox.invLaplacian`, `PeriodicBox.realLaplacian_invLaplacian`,
  `PeriodicBox.invLaplacian_realLaplacian`.
* Riesz & Leray: `PeriodicBox.rieszSymbol`, `PeriodicBox.rieszTransform`,
  `PeriodicBox.sum_rieszTransform_sq`, `PeriodicBox.lerayProj`, `PeriodicBox.lerayProj_idem`,
  `PeriodicBox.div_lerayProj`, `PeriodicBox.lerayProj_grad_eq_zero`,
  `PeriodicBox.id_sub_lerayProj_eq_grad_invLaplacian_div`,
  `PeriodicBox.sum_norm_sq_lerayProj_le`, `PeriodicBox.lerayProj_mixedParity`.
* Tame `Hˢ × Hᵗ → Hᵗ` & Leibniz: `PeriodicBox.mulHsHt`, `PeriodicBox.realMulHsHt`,
  `PeriodicBox.norm_realMulHsHt_le`, `PeriodicBox.realPartialDeriv_realMulHsHt`.

## References

* Noah Stevenson, *Periodic Gravity-Capillary Roll Wave Solutions to the Inclined Viscous
  Shallow Water Equations in Two Dimensions*, arXiv:2407.03478 (2024) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace DiscreteConvolution

namespace PeriodicBox

section Helpers
variable {d : ℕ} {L : Fin d → ℝ} {s : ℝ}

@[simp] theorem RealPeriodicBoxSobolev.sum_coeff {ι : Type*} (S : Finset ι)
    (u : ι → RealPeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (∑ i ∈ S, u i).coeff k = ∑ i ∈ S, (u i).coeff k := by
  simpa only [realCoeffCLM_apply] using map_sum (realCoeffCLM L s k) u S

private theorem r_ext {u v : RealPeriodicBoxSobolev L s} (h : ∀ k, u.coeff k = v.coeff k) :
    u = v := RealPeriodicBoxSobolev.coeff_injective (funext h)

private theorem hasSum_sq_normWeight_mul_norm_coeff (u : PeriodicBoxSobolev L s) :
    HasSum (fun k ↦ (normWeight L s k * ‖u.coeff k‖) ^ 2) (‖u‖ ^ 2) := by
  convert hasSum_norm_sq u using 2 with k; rw [mul_pow, normWeight_sq]

private theorem memℓp_of_forall_le {t : ℝ} {u : PeriodicBoxSobolev L s} {c : (Fin d → ℤ) → ℂ}
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, normWeight L t k * ‖c k‖ ≤ C * (normWeight L s k * ‖u.coeff k‖)) :
    Memℓp (fun k ↦ normWeight L t k • c k) 2 := by
  refine (u.memℓp.const_smul C).mono' fun k ↦ ?_
  simpa [norm_smul, Real.norm_of_nonneg (normWeight_nonneg L _ k),
    Real.norm_of_nonneg hC] using h k

private theorem norm_le_of_forall_le {t : ℝ} {u : PeriodicBoxSobolev L s}
    {v : PeriodicBoxSobolev L t} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, normWeight L t k * ‖v.coeff k‖ ≤ C * (normWeight L s k * ‖u.coeff k‖)) :
    ‖v‖ ≤ C * ‖u‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow]; refine hasSum_le (fun k ↦ ?_) (hasSum_sq_normWeight_mul_norm_coeff v)
    ((hasSum_sq_normWeight_mul_norm_coeff u).mul_left (C ^ 2))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (normWeight_nonneg L t k) (norm_nonneg _)) (h k) 2

private theorem normWeight_mul_le {t : ℝ} (m : (Fin d → ℤ) → ℂ) {C : ℝ}
    (hm : ∀ k, sobolevWeight L t k * ‖m k‖ ≤ C * sobolevWeight L s k)
    (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    normWeight L t k * ‖m k * u.coeff k‖ ≤ C * (normWeight L s k * ‖u.coeff k‖) := by
  rw [norm_mul, normWeight_def, normWeight_def]
  simpa only [_root_.mul_assoc, _root_.mul_left_comm C] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hm k) (Real.sqrt_nonneg (boxVol L))) (norm_nonneg (u.coeff k))
end Helpers

/-! ### 1. Complex and Real Fourier Multipliers -/

section Multipliers
variable {d : ℕ}

/-- Bounded complex Fourier multiplier `PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L t`. -/
def multiplier (L : Fin d → ℝ) (s t : ℝ) (m : (Fin d → ℤ) → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ k, sobolevWeight L t k * ‖m k‖ ≤ C * sobolevWeight L s k) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L t :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ m k * u.coeff k, memℓp_of_forall_le hC (normWeight_mul_le m hm u)⟩
      map_add' := fun u v ↦ by ext k; simp [_root_.mul_add]
      map_smul' := fun c u ↦ by ext k; simp [mul_left_comm] }
    C fun u ↦ norm_le_of_forall_le hC (normWeight_mul_le m hm u)

section MultiplierAPI
variable (L : Fin d → ℝ) (s t : ℝ) (m : (Fin d → ℤ) → ℂ) {C : ℝ} (hC : 0 ≤ C)
  (hm : ∀ k, sobolevWeight L t k * ‖m k‖ ≤ C * sobolevWeight L s k)
theorem multiplier_def (u : PeriodicBoxSobolev L s) :
    (multiplier L s t m hC hm u).coeff = fun k ↦ m k * u.coeff k := by rfl
@[simp] theorem multiplier_coeff (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (multiplier L s t m hC hm u).coeff k = m k * u.coeff k := by rfl
theorem norm_multiplier_le (u : PeriodicBoxSobolev L s) :
    ‖multiplier L s t m hC hm u‖ ≤ C * ‖u‖ := norm_le_of_forall_le hC (normWeight_mul_le m hm u)
theorem conj_multiplier (hm_conj : ∀ k, m (-k) = starRingEnd ℂ (m k))
    (u : PeriodicBoxSobolev L s) :
    conj (multiplier L s t m hC hm u) = multiplier L s t m hC hm (conj u) := by
  ext k; simp [hm_conj]
end MultiplierAPI

theorem multiplier_congr (L : Fin d → ℝ) (s t : ℝ) {m₁ m₂ : (Fin d → ℤ) → ℂ} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hm₁ : ∀ k, sobolevWeight L t k * ‖m₁ k‖ ≤ C₁ * sobolevWeight L s k)
    (hm₂ : ∀ k, sobolevWeight L t k * ‖m₂ k‖ ≤ C₂ * sobolevWeight L s k) (h : ∀ k, m₁ k = m₂ k) :
    multiplier L s t m₁ hC₁ hm₁ = multiplier L s t m₂ hC₂ hm₂ := by ext u k; simp [h k]

theorem multiplier_comp (L : Fin d → ℝ) (s r t : ℝ) {m₁ m₂ m₃ : (Fin d → ℤ) → ℂ} {C₁ C₂ C₃ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hm₁ : ∀ k, sobolevWeight L r k * ‖m₁ k‖ ≤ C₁ * sobolevWeight L s k)
    (hm₂ : ∀ k, sobolevWeight L t k * ‖m₂ k‖ ≤ C₂ * sobolevWeight L r k)
    (hm₃ : ∀ k, sobolevWeight L t k * ‖m₃ k‖ ≤ C₃ * sobolevWeight L s k)
    (hcomp : ∀ k, m₂ k * m₁ k = m₃ k) (u : PeriodicBoxSobolev L s) :
    multiplier L r t m₂ hC₂ hm₂ (multiplier L s r m₁ hC₁ hm₁ u) =
      multiplier L s t m₃ hC₃ hm₃ u := by ext k; simp [← _root_.mul_assoc, hcomp k]

/-- Bounded real Fourier multiplier
`RealPeriodicBoxSobolev L s →L[ℝ] RealPeriodicBoxSobolev L t`. -/
def realMultiplier (L : Fin d → ℝ) (s t : ℝ) (m : (Fin d → ℤ) → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ k, sobolevWeight L t k * ‖m k‖ ≤ C * sobolevWeight L s k)
    (hm_conj : ∀ k, m (-k) = starRingEnd ℂ (m k)) :
    RealPeriodicBoxSobolev L s →L[ℝ] RealPeriodicBoxSobolev L t :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨multiplier L s t m hC hm u.toComplex, by
        rw [conj_multiplier L s t m hC hm hm_conj, u.conj_toComplex]⟩
      map_add' := fun _ _ ↦ RealPeriodicBoxSobolev.ext (map_add _ _ _)
      map_smul' := fun r u ↦ RealPeriodicBoxSobolev.ext <| by
        change multiplier L s t m hC hm (r • u.toComplex) =
          r • multiplier L s t m hC hm u.toComplex
        rw [← Complex.coe_smul, map_smul, Complex.coe_smul] }
    C fun u ↦ norm_multiplier_le L s t m hC hm u.toComplex

section RealMultiplierAPI
variable (L : Fin d → ℝ) (s t : ℝ) (m : (Fin d → ℤ) → ℂ) {C : ℝ} (hC : 0 ≤ C)
  (hm : ∀ k, sobolevWeight L t k * ‖m k‖ ≤ C * sobolevWeight L s k)
  (hm_conj : ∀ k, m (-k) = starRingEnd ℂ (m k))
theorem realMultiplier_def (u : RealPeriodicBoxSobolev L s) :
    (realMultiplier L s t m hC hm hm_conj u).toComplex =
      multiplier L s t m hC hm u.toComplex := by rfl
@[simp] theorem toComplex_realMultiplier (u : RealPeriodicBoxSobolev L s) :
    (realMultiplier L s t m hC hm hm_conj u).toComplex =
      multiplier L s t m hC hm u.toComplex := by rfl
@[simp] theorem realMultiplier_coeff (u : RealPeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (realMultiplier L s t m hC hm hm_conj u).coeff k = m k * u.coeff k := by
  rw [RealPeriodicBoxSobolev.coeff_def, toComplex_realMultiplier, multiplier_coeff,
    RealPeriodicBoxSobolev.coeff_def]
theorem norm_realMultiplier_le (u : RealPeriodicBoxSobolev L s) :
    ‖realMultiplier L s t m hC hm hm_conj u‖ ≤ C * ‖u‖ :=
  norm_multiplier_le L s t m hC hm u.toComplex
theorem realMultiplier_mem_zeroMeanSubmodule {u : RealPeriodicBoxSobolev L s}
    (hu : u ∈ zeroMeanSubmodule L s) :
    realMultiplier L s t m hC hm hm_conj u ∈ zeroMeanSubmodule L t := by
  simp [mem_zeroMeanSubmodule_iff.1 hu]
theorem realMultiplier_mem_zeroMeanSubmodule_of_zero (hm0 : m 0 = 0)
    (u : RealPeriodicBoxSobolev L s) :
    realMultiplier L s t m hC hm hm_conj u ∈ zeroMeanSubmodule L t := by simp [hm0]
theorem reflectCoord_realMultiplier_of_even (j : Fin d)
    (heven : ∀ k, m (Function.update k j (-k j)) = m k) (u : RealPeriodicBoxSobolev L s) :
    reflectCoord j (realMultiplier L s t m hC hm hm_conj u) =
      realMultiplier L s t m hC hm hm_conj (reflectCoord j u) := r_ext fun k ↦ by simp [heven k]
theorem realMultiplier_mem_evenInCoord_of_even (j : Fin d)
    (heven : ∀ k, m (Function.update k j (-k j)) = m k) {u : RealPeriodicBoxSobolev L s}
    (hu : u ∈ evenInCoord L s j) :
    realMultiplier L s t m hC hm hm_conj u ∈ evenInCoord L t j := by
  rw [mem_evenInCoord_iff, reflectCoord_realMultiplier_of_even _ _ _ _ _ _ _ j heven,
    mem_evenInCoord_iff.1 hu]
theorem realMultiplier_mem_oddInCoord_of_even (j : Fin d)
    (heven : ∀ k, m (Function.update k j (-k j)) = m k) {u : RealPeriodicBoxSobolev L s}
    (hu : u ∈ oddInCoord L s j) : realMultiplier L s t m hC hm hm_conj u ∈ oddInCoord L t j := by
  rw [mem_oddInCoord_iff, reflectCoord_realMultiplier_of_even _ _ _ _ _ _ _ j heven,
    mem_oddInCoord_iff.1 hu, map_neg]
theorem reflectCoord_realMultiplier_of_odd (j : Fin d)
    (hodd : ∀ k, m (Function.update k j (-k j)) = -m k) (u : RealPeriodicBoxSobolev L s) :
    reflectCoord j (realMultiplier L s t m hC hm hm_conj u) =
      -realMultiplier L s t m hC hm hm_conj (reflectCoord j u) := r_ext fun k ↦ by simp [hodd k]
theorem realMultiplier_mem_oddInCoord_of_even_of_odd (j : Fin d)
    (hodd : ∀ k, m (Function.update k j (-k j)) = -m k) {u : RealPeriodicBoxSobolev L s}
    (hu : u ∈ evenInCoord L s j) : realMultiplier L s t m hC hm hm_conj u ∈ oddInCoord L t j := by
  rw [mem_oddInCoord_iff, reflectCoord_realMultiplier_of_odd _ _ _ _ _ _ _ j hodd,
    mem_evenInCoord_iff.1 hu]
theorem realMultiplier_mem_evenInCoord_of_odd_of_odd (j : Fin d)
    (hodd : ∀ k, m (Function.update k j (-k j)) = -m k) {u : RealPeriodicBoxSobolev L s}
    (hu : u ∈ oddInCoord L s j) : realMultiplier L s t m hC hm hm_conj u ∈ evenInCoord L t j := by
  rw [mem_evenInCoord_iff, reflectCoord_realMultiplier_of_odd _ _ _ _ _ _ _ j hodd,
    mem_oddInCoord_iff.1 hu, map_neg, neg_neg]
end RealMultiplierAPI

theorem realMultiplier_congr (L : Fin d → ℝ) (s t : ℝ) {m₁ m₂ : (Fin d → ℤ) → ℂ} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hm₁ : ∀ k, sobolevWeight L t k * ‖m₁ k‖ ≤ C₁ * sobolevWeight L s k)
    (hm₂ : ∀ k, sobolevWeight L t k * ‖m₂ k‖ ≤ C₂ * sobolevWeight L s k)
    (hc₁ : ∀ k, m₁ (-k) = starRingEnd ℂ (m₁ k)) (hc₂ : ∀ k, m₂ (-k) = starRingEnd ℂ (m₂ k))
    (h : ∀ k, m₁ k = m₂ k) :
    realMultiplier L s t m₁ hC₁ hm₁ hc₁ = realMultiplier L s t m₂ hC₂ hm₂ hc₂ := by
  ext u k; simp [h k]

theorem realMultiplier_comp (L : Fin d → ℝ) (s r t : ℝ) {m₁ m₂ m₃ : (Fin d → ℤ) → ℂ}
    {C₁ C₂ C₃ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hm₁ : ∀ k, sobolevWeight L r k * ‖m₁ k‖ ≤ C₁ * sobolevWeight L s k)
    (hm₂ : ∀ k, sobolevWeight L t k * ‖m₂ k‖ ≤ C₂ * sobolevWeight L r k)
    (hm₃ : ∀ k, sobolevWeight L t k * ‖m₃ k‖ ≤ C₃ * sobolevWeight L s k)
    (hc₁ : ∀ k, m₁ (-k) = starRingEnd ℂ (m₁ k)) (hc₂ : ∀ k, m₂ (-k) = starRingEnd ℂ (m₂ k))
    (hc₃ : ∀ k, m₃ (-k) = starRingEnd ℂ (m₃ k)) (hcomp : ∀ k, m₂ k * m₁ k = m₃ k)
    (u : RealPeriodicBoxSobolev L s) :
    realMultiplier L r t m₂ hC₂ hm₂ hc₂ (realMultiplier L s r m₁ hC₁ hm₁ hc₁ u) =
      realMultiplier L s t m₃ hC₃ hm₃ hc₃ u := r_ext fun k ↦ by simp [← _root_.mul_assoc, hcomp k]

/-- Continuous real linear equivalence induced by an invertible Fourier multiplier `m`. -/
def realMultiplierEquiv (L : Fin d → ℝ) (s t : ℝ) (m : (Fin d → ℤ) → ℂ) {C C_inv : ℝ}
    (hC : 0 ≤ C) (hC_inv : 0 ≤ C_inv)
    (hm : ∀ k, sobolevWeight L t k * ‖m k‖ ≤ C * sobolevWeight L s k)
    (hm_inv : ∀ k, sobolevWeight L s k * ‖(m k)⁻¹‖ ≤ C_inv * sobolevWeight L t k)
    (hm_ne : ∀ k, m k ≠ 0) (hm_conj : ∀ k, m (-k) = starRingEnd ℂ (m k)) :
    RealPeriodicBoxSobolev L s ≃L[ℝ] RealPeriodicBoxSobolev L t :=
  ContinuousLinearEquiv.ofContinuousLinearMap (realMultiplier L s t m hC hm hm_conj)
    (realMultiplier L t s (fun k ↦ (m k)⁻¹) hC_inv hm_inv (fun k ↦ by rw [hm_conj k, map_inv₀]))
    (ContinuousLinearMap.ext fun _ ↦ r_ext fun k ↦ by
      simp [← _root_.mul_assoc, mul_inv_cancel₀ (hm_ne k)])
    (ContinuousLinearMap.ext fun _ ↦ r_ext fun k ↦ by
      simp [← _root_.mul_assoc, inv_mul_cancel₀ (hm_ne k)])

section RealMultiplierEquivAPI
variable (L : Fin d → ℝ) (s t : ℝ) (m : (Fin d → ℤ) → ℂ) {C C_inv : ℝ}
  (hC : 0 ≤ C) (hC_inv : 0 ≤ C_inv)
  (hm : ∀ k, sobolevWeight L t k * ‖m k‖ ≤ C * sobolevWeight L s k)
  (hm_inv : ∀ k, sobolevWeight L s k * ‖(m k)⁻¹‖ ≤ C_inv * sobolevWeight L t k)
  (hm_ne : ∀ k, m k ≠ 0) (hm_conj : ∀ k, m (-k) = starRingEnd ℂ (m k))
theorem realMultiplierEquiv_apply (u : RealPeriodicBoxSobolev L s) :
    realMultiplierEquiv L s t m hC hC_inv hm hm_inv hm_ne hm_conj u =
      realMultiplier L s t m hC hm hm_conj u := by rfl
theorem realMultiplierEquiv_symm_apply (v : RealPeriodicBoxSobolev L t) :
    (realMultiplierEquiv L s t m hC hC_inv hm hm_inv hm_ne hm_conj).symm v =
      realMultiplier L t s (fun k ↦ (m k)⁻¹) hC_inv hm_inv
        (fun k ↦ by rw [hm_conj k, map_inv₀]) v := by rfl
@[simp] theorem realMultiplierEquiv_coeff (u : RealPeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (realMultiplierEquiv L s t m hC hC_inv hm hm_inv hm_ne hm_conj u).coeff k =
      m k * u.coeff k := by rw [realMultiplierEquiv_apply, realMultiplier_coeff]
@[simp] theorem realMultiplierEquiv_symm_coeff (v : RealPeriodicBoxSobolev L t) (k : Fin d → ℤ) :
    ((realMultiplierEquiv L s t m hC hC_inv hm hm_inv hm_ne hm_conj).symm v).coeff k =
      (m k)⁻¹ * v.coeff k := by rw [realMultiplierEquiv_symm_apply, realMultiplier_coeff]
end RealMultiplierEquivAPI

private theorem zeroMeanWeightBound {L : Fin d → ℝ} {s t : ℝ} {m : (Fin d → ℤ) → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hm : ∀ k, k ≠ 0 → sobolevWeight L t k * ‖m k‖ ≤ C * sobolevWeight L s k)
    (k : Fin d → ℤ) :
    sobolevWeight L t k * ‖if k = 0 then 0 else m k‖ ≤ C * sobolevWeight L s k := by
  split_ifs with hk
  · rw [norm_zero, MulZeroClass.mul_zero]; exact mul_nonneg hC (sobolevWeight_nonneg L s k)
  · exact hm k hk

private theorem zeroMeanConjSymm {m : (Fin d → ℤ) → ℂ}
    (hm_conj : ∀ k, k ≠ 0 → m (-k) = starRingEnd ℂ (m k)) (k : Fin d → ℤ) :
    (if -k = 0 then (0 : ℂ) else m (-k)) = starRingEnd ℂ (if k = 0 then 0 else m k) := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk, neg_ne_zero.2 hk, hm_conj k hk]

/-- Bounded real Fourier multiplier on `zeroMeanSubmodule` (bounds/symmetry on `k ≠ 0`). -/
def zeroMeanRealMultiplier (L : Fin d → ℝ) (s t : ℝ) (m : (Fin d → ℤ) → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hm : ∀ k, k ≠ 0 → sobolevWeight L t k * ‖m k‖ ≤ C * sobolevWeight L s k)
    (hm_conj : ∀ k, k ≠ 0 → m (-k) = starRingEnd ℂ (m k)) :
    zeroMeanSubmodule L s →L[ℝ] zeroMeanSubmodule L t :=
  let m₀ : (Fin d → ℤ) → ℂ := fun k ↦ if k = 0 then 0 else m k
  let T := realMultiplier L s t m₀ hC (zeroMeanWeightBound hC hm) (zeroMeanConjSymm hm_conj)
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨T u.val, realMultiplier_mem_zeroMeanSubmodule_of_zero L s t m₀ hC
        (zeroMeanWeightBound hC hm) (zeroMeanConjSymm hm_conj) (ite_eq_left_iff.2 (by simp)) u.val⟩
      map_add' := fun _ _ ↦ Subtype.ext (T.map_add _ _)
      map_smul' := fun r u ↦ Subtype.ext (T.map_smul r u.val) }
    C fun u ↦ norm_realMultiplier_le L s t m₀ hC (zeroMeanWeightBound hC hm)
      (zeroMeanConjSymm hm_conj) u.val

section ZeroMeanRealMultiplierAPI
variable (L : Fin d → ℝ) (s t : ℝ) (m : (Fin d → ℤ) → ℂ) {C : ℝ} (hC : 0 ≤ C)
  (hm : ∀ k, k ≠ 0 → sobolevWeight L t k * ‖m k‖ ≤ C * sobolevWeight L s k)
  (hm_conj : ∀ k, k ≠ 0 → m (-k) = starRingEnd ℂ (m k))
theorem zeroMeanRealMultiplier_def (u : zeroMeanSubmodule L s) :
    (zeroMeanRealMultiplier L s t m hC hm hm_conj u : RealPeriodicBoxSobolev L t).coeff =
      fun k ↦ (if k = 0 then 0 else m k) * (u : RealPeriodicBoxSobolev L s).coeff k := by
  ext k; exact realMultiplier_coeff L s t _ hC _ _ u.val k
@[simp] theorem zeroMeanRealMultiplier_coeff (u : zeroMeanSubmodule L s) (k : Fin d → ℤ) :
    (zeroMeanRealMultiplier L s t m hC hm hm_conj u : RealPeriodicBoxSobolev L t).coeff k =
      (if k = 0 then 0 else m k) * (u : RealPeriodicBoxSobolev L s).coeff k := by
  rw [zeroMeanRealMultiplier_def]
theorem zeroMeanRealMultiplier_coeff_of_ne (u : zeroMeanSubmodule L s) {k : Fin d → ℤ}
    (hk : k ≠ 0) :
    (zeroMeanRealMultiplier L s t m hC hm hm_conj u : RealPeriodicBoxSobolev L t).coeff k =
      m k * (u : RealPeriodicBoxSobolev L s).coeff k := by simp [hk]
theorem norm_zeroMeanRealMultiplier_le (u : zeroMeanSubmodule L s) :
    ‖zeroMeanRealMultiplier L s t m hC hm hm_conj u‖ ≤ C * ‖u‖ :=
  norm_realMultiplier_le L s t _ hC (zeroMeanWeightBound hC hm) (zeroMeanConjSymm hm_conj) u.val
end ZeroMeanRealMultiplierAPI

theorem zeroMeanRealMultiplier_congr (L : Fin d → ℝ) (s t : ℝ) {m₁ m₂ : (Fin d → ℤ) → ℂ}
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hm₁ : ∀ k, k ≠ 0 → sobolevWeight L t k * ‖m₁ k‖ ≤ C₁ * sobolevWeight L s k)
    (hm₂ : ∀ k, k ≠ 0 → sobolevWeight L t k * ‖m₂ k‖ ≤ C₂ * sobolevWeight L s k)
    (hc₁ : ∀ k, k ≠ 0 → m₁ (-k) = starRingEnd ℂ (m₁ k))
    (hc₂ : ∀ k, k ≠ 0 → m₂ (-k) = starRingEnd ℂ (m₂ k)) (h : ∀ k, k ≠ 0 → m₁ k = m₂ k) :
    zeroMeanRealMultiplier L s t m₁ hC₁ hm₁ hc₁ =
      zeroMeanRealMultiplier L s t m₂ hC₂ hm₂ hc₂ := by
  ext1 u; exact Subtype.ext <| r_ext fun k ↦ by
    simp only [zeroMeanRealMultiplier_coeff]; split_ifs with hk <;> simp [*]

theorem zeroMeanRealMultiplier_comp (L : Fin d → ℝ) (s r t : ℝ) {m₁ m₂ m₃ : (Fin d → ℤ) → ℂ}
    {C₁ C₂ C₃ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hm₁ : ∀ k, k ≠ 0 → sobolevWeight L r k * ‖m₁ k‖ ≤ C₁ * sobolevWeight L s k)
    (hm₂ : ∀ k, k ≠ 0 → sobolevWeight L t k * ‖m₂ k‖ ≤ C₂ * sobolevWeight L r k)
    (hm₃ : ∀ k, k ≠ 0 → sobolevWeight L t k * ‖m₃ k‖ ≤ C₃ * sobolevWeight L s k)
    (hc₁ : ∀ k, k ≠ 0 → m₁ (-k) = starRingEnd ℂ (m₁ k))
    (hc₂ : ∀ k, k ≠ 0 → m₂ (-k) = starRingEnd ℂ (m₂ k))
    (hc₃ : ∀ k, k ≠ 0 → m₃ (-k) = starRingEnd ℂ (m₃ k)) (hcomp : ∀ k, k ≠ 0 → m₂ k * m₁ k = m₃ k)
    (u : zeroMeanSubmodule L s) :
    zeroMeanRealMultiplier L r t m₂ hC₂ hm₂ hc₂
        (zeroMeanRealMultiplier L s r m₁ hC₁ hm₁ hc₁ u) =
      zeroMeanRealMultiplier L s t m₃ hC₃ hm₃ hc₃ u := by
  refine Subtype.ext <| r_ext fun k ↦ ?_
  simp only [zeroMeanRealMultiplier_coeff]
  split_ifs with hk <;> [simp; rw [← _root_.mul_assoc, hcomp k hk]]

/-- Continuous real linear equivalence on `zeroMeanSubmodule` from an invertible symbol. -/
def zeroMeanRealMultiplierEquiv (L : Fin d → ℝ) (s t : ℝ) (m : (Fin d → ℤ) → ℂ) {C C_inv : ℝ}
    (hC : 0 ≤ C) (hC_inv : 0 ≤ C_inv)
    (hm : ∀ k, k ≠ 0 → sobolevWeight L t k * ‖m k‖ ≤ C * sobolevWeight L s k)
    (hm_inv : ∀ k, k ≠ 0 → sobolevWeight L s k * ‖(m k)⁻¹‖ ≤ C_inv * sobolevWeight L t k)
    (hm_ne : ∀ k, k ≠ 0 → m k ≠ 0) (hm_conj : ∀ k, k ≠ 0 → m (-k) = starRingEnd ℂ (m k)) :
    zeroMeanSubmodule L s ≃L[ℝ] zeroMeanSubmodule L t :=
  ContinuousLinearEquiv.ofContinuousLinearMap (zeroMeanRealMultiplier L s t m hC hm hm_conj)
    (zeroMeanRealMultiplier L t s (fun k ↦ (m k)⁻¹) hC_inv hm_inv
      (fun k hk ↦ by rw [hm_conj k hk, map_inv₀]))
    (ContinuousLinearMap.ext fun v ↦ Subtype.ext <| r_ext fun k ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        zeroMeanRealMultiplier_coeff]
      split_ifs with hk
      · subst hk; rw [MulZeroClass.zero_mul, mem_zeroMeanSubmodule_iff.1 v.property]
      · rw [← _root_.mul_assoc, mul_inv_cancel₀ (hm_ne k hk), one_mul])
    (ContinuousLinearMap.ext fun u ↦ Subtype.ext <| r_ext fun k ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        zeroMeanRealMultiplier_coeff]
      split_ifs with hk
      · subst hk; rw [MulZeroClass.zero_mul, mem_zeroMeanSubmodule_iff.1 u.property]
      · rw [← _root_.mul_assoc, inv_mul_cancel₀ (hm_ne k hk), one_mul])

section ZeroMeanRealMultiplierEquivAPI
variable (L : Fin d → ℝ) (s t : ℝ) (m : (Fin d → ℤ) → ℂ) {C C_inv : ℝ}
  (hC : 0 ≤ C) (hC_inv : 0 ≤ C_inv)
  (hm : ∀ k, k ≠ 0 → sobolevWeight L t k * ‖m k‖ ≤ C * sobolevWeight L s k)
  (hm_inv : ∀ k, k ≠ 0 → sobolevWeight L s k * ‖(m k)⁻¹‖ ≤ C_inv * sobolevWeight L t k)
  (hm_ne : ∀ k, k ≠ 0 → m k ≠ 0) (hm_conj : ∀ k, k ≠ 0 → m (-k) = starRingEnd ℂ (m k))
theorem zeroMeanRealMultiplierEquiv_apply (u : zeroMeanSubmodule L s) :
    zeroMeanRealMultiplierEquiv L s t m hC hC_inv hm hm_inv hm_ne hm_conj u =
      zeroMeanRealMultiplier L s t m hC hm hm_conj u := by rfl
theorem zeroMeanRealMultiplierEquiv_symm_apply (v : zeroMeanSubmodule L t) :
    (zeroMeanRealMultiplierEquiv L s t m hC hC_inv hm hm_inv hm_ne hm_conj).symm v =
      zeroMeanRealMultiplier L t s (fun k ↦ (m k)⁻¹) hC_inv hm_inv
        (fun k hk ↦ by rw [hm_conj k hk, map_inv₀]) v := by rfl
@[simp] theorem zeroMeanRealMultiplierEquiv_apply_coeff (u : zeroMeanSubmodule L s)
    (k : Fin d → ℤ) :
    (zeroMeanRealMultiplierEquiv L s t m hC hC_inv hm hm_inv hm_ne hm_conj u :
        RealPeriodicBoxSobolev L t).coeff k =
      (if k = 0 then 0 else m k) * (u : RealPeriodicBoxSobolev L s).coeff k := by
  rw [zeroMeanRealMultiplierEquiv_apply, zeroMeanRealMultiplier_coeff]
@[simp] theorem zeroMeanRealMultiplierEquiv_symm_coeff (v : zeroMeanSubmodule L t)
    (k : Fin d → ℤ) :
    ((zeroMeanRealMultiplierEquiv L s t m hC hC_inv hm hm_inv hm_ne hm_conj).symm v :
        RealPeriodicBoxSobolev L s).coeff k =
      (if k = 0 then 0 else (m k)⁻¹) * (v : RealPeriodicBoxSobolev L t).coeff k := by
  rw [zeroMeanRealMultiplierEquiv_symm_apply, zeroMeanRealMultiplier_coeff]
theorem zeroMeanRealMultiplierEquiv_apply_coeff_of_ne (u : zeroMeanSubmodule L s)
    {k : Fin d → ℤ} (hk : k ≠ 0) :
    (zeroMeanRealMultiplierEquiv L s t m hC hC_inv hm hm_inv hm_ne hm_conj u :
        RealPeriodicBoxSobolev L t).coeff k = m k * (u : RealPeriodicBoxSobolev L s).coeff k := by
  simp [hk]
theorem zeroMeanRealMultiplierEquiv_symm_coeff_of_ne (v : zeroMeanSubmodule L t)
    {k : Fin d → ℤ} (hk : k ≠ 0) :
    ((zeroMeanRealMultiplierEquiv L s t m hC hC_inv hm hm_inv hm_ne hm_conj).symm v :
        RealPeriodicBoxSobolev L s).coeff k =
      (m k)⁻¹ * (v : RealPeriodicBoxSobolev L t).coeff k := by simp [hk]
end ZeroMeanRealMultiplierEquivAPI
end Multipliers

/-! ### 2. Partial Derivatives, Laplacian, and Inverse Laplacian -/

section DifferentialOperators
variable {d : ℕ} {L : Fin d → ℝ} {r s t : ℝ}

private theorem sobolevWeight_two_eq (L : Fin d → ℝ) (k : Fin d → ℤ) :
    sobolevWeight L 2 k = 1 + freqSq L k := by
  rw [sobolevWeight_def, div_self two_ne_zero, Real.rpow_one]

private theorem abs_freq_le_sobolevWeight_one (L : Fin d → ℝ) (k : Fin d → ℤ) (j : Fin d) :
    |freq L k j| ≤ sobolevWeight L 1 k := by
  have hsq : freq L k j ^ 2 ≤ 1 + freqSq L k := by
    have := Finset.single_le_sum (fun i _ ↦ sq_nonneg (freq L k i)) (Finset.mem_univ j)
    linarith [freqSq_def L k]
  calc |freq L k j| = Real.sqrt (freq L k j ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (1 + freqSq L k) := Real.sqrt_le_sqrt hsq
    _ = sobolevWeight L 1 k := by rw [sobolevWeight_def, Real.sqrt_eq_rpow, one_div]

private theorem partialDerivLe_weight_bound (h : t + 1 ≤ s) (j : Fin d) (k : Fin d → ℤ) :
    sobolevWeight L t k * ‖Complex.I * (freq L k j : ℂ)‖ ≤ 1 * sobolevWeight L s k := by
  rw [one_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  calc sobolevWeight L t k * |freq L k j| ≤ sobolevWeight L t k * sobolevWeight L 1 k :=
        mul_le_mul_of_nonneg_left (abs_freq_le_sobolevWeight_one L k j)
          (sobolevWeight_nonneg L t k)
    _ = sobolevWeight L (t + 1) k := (sobolevWeight_add L t 1 k).symm
    _ ≤ sobolevWeight L s k := sobolevWeight_le_of_le L h k

private theorem partialDerivLe_conj_symm (L : Fin d → ℝ) (j : Fin d) (k : Fin d → ℤ) :
    Complex.I * (freq L (-k) j : ℂ) = starRingEnd ℂ (Complex.I * (freq L k j : ℂ)) := by
  simp [freq_neg]

/-- The `j`-th partial derivative `∂_j : Hˢ →L[ℂ] Hᵗ` (`t + 1 ≤ s`). -/
def partialDerivLe (L : Fin d → ℝ) {s t : ℝ} (h : t + 1 ≤ s) (j : Fin d) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L t :=
  multiplier L s t (fun k ↦ Complex.I * (freq L k j : ℂ)) zero_le_one
    (partialDerivLe_weight_bound h j)

theorem partialDerivLe_def (L : Fin d → ℝ) (h : t + 1 ≤ s) (j : Fin d)
    (u : PeriodicBoxSobolev L s) :
    (partialDerivLe L h j u).coeff = fun k ↦ Complex.I * (freq L k j : ℂ) * u.coeff k := by rfl
@[simp] theorem partialDerivLe_coeff (L : Fin d → ℝ) (h : t + 1 ≤ s) (j : Fin d)
    (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (partialDerivLe L h j u).coeff k = Complex.I * (freq L k j : ℂ) * u.coeff k := by rfl
theorem norm_partialDerivLe_le (L : Fin d → ℝ) (h : t + 1 ≤ s) (j : Fin d)
    (u : PeriodicBoxSobolev L s) : ‖partialDerivLe L h j u‖ ≤ ‖u‖ :=
  (norm_multiplier_le L s t _ zero_le_one (partialDerivLe_weight_bound h j) u).trans_eq (one_mul _)
theorem partialDerivLe_comp_comm (h₁ : t + 1 ≤ r) (h₂ : r + 1 ≤ s) (i j : Fin d)
    (u : PeriodicBoxSobolev L s) :
    partialDerivLe L h₁ i (partialDerivLe L h₂ j u) =
      partialDerivLe L h₁ j (partialDerivLe L h₂ i u) := by
  ext k; simp only [partialDerivLe_coeff]; ring
theorem inclusion_partialDerivLe (hrt : r ≤ t) (hts : t + 1 ≤ s) (hrs : r + 1 ≤ s) (j : Fin d)
    (u : PeriodicBoxSobolev L s) :
    inclusion hrt (partialDerivLe L hts j u) = partialDerivLe L hrs j u := by ext k; simp
theorem partialDerivLe_inclusion_eq (htr : t + 1 ≤ r) (hrs : r ≤ s) (hts : t + 1 ≤ s) (j : Fin d)
    (u : PeriodicBoxSobolev L s) :
    partialDerivLe L htr j (inclusion hrs u) = partialDerivLe L hts j u := by ext k; simp

/-- The `j`-th real partial derivative `∂_j : Hˢ(Ω; ℝ) →L[ℝ] Hᵗ(Ω; ℝ)` (`t + 1 ≤ s`). -/
def realPartialDeriv (L : Fin d → ℝ) {s t : ℝ} (h : t + 1 ≤ s) (j : Fin d) :
    RealPeriodicBoxSobolev L s →L[ℝ] RealPeriodicBoxSobolev L t :=
  realMultiplier L s t (fun k ↦ Complex.I * (freq L k j : ℂ)) zero_le_one
    (partialDerivLe_weight_bound h j) (partialDerivLe_conj_symm L j)

theorem realPartialDeriv_def (L : Fin d → ℝ) (h : t + 1 ≤ s) (j : Fin d)
    (u : RealPeriodicBoxSobolev L s) :
    (realPartialDeriv L h j u).toComplex = partialDerivLe L h j u.toComplex := by rfl
@[simp] theorem toComplex_realPartialDeriv (L : Fin d → ℝ) (h : t + 1 ≤ s) (j : Fin d)
    (u : RealPeriodicBoxSobolev L s) :
    (realPartialDeriv L h j u).toComplex = partialDerivLe L h j u.toComplex := by rfl
@[simp] theorem realPartialDeriv_coeff (L : Fin d → ℝ) (h : t + 1 ≤ s) (j : Fin d)
    (u : RealPeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (realPartialDeriv L h j u).coeff k = Complex.I * (freq L k j : ℂ) * u.coeff k := by
  rw [RealPeriodicBoxSobolev.coeff_def, toComplex_realPartialDeriv, partialDerivLe_coeff,
    RealPeriodicBoxSobolev.coeff_def]
theorem norm_realPartialDeriv_le (L : Fin d → ℝ) (h : t + 1 ≤ s) (j : Fin d)
    (u : RealPeriodicBoxSobolev L s) : ‖realPartialDeriv L h j u‖ ≤ ‖u‖ :=
  norm_partialDerivLe_le L h j u.toComplex
theorem realPartialDeriv_mem_zeroMeanSubmodule (L : Fin d → ℝ) (h : t + 1 ≤ s) (j : Fin d)
    (u : RealPeriodicBoxSobolev L s) : realPartialDeriv L h j u ∈ zeroMeanSubmodule L t := by simp
theorem realInclusion_realPartialDeriv (hrt : r ≤ t) (hts : t + 1 ≤ s) (hrs : r + 1 ≤ s)
    (j : Fin d) (u : RealPeriodicBoxSobolev L s) :
    realInclusion hrt (realPartialDeriv L hts j u) = realPartialDeriv L hrs j u :=
  r_ext fun _ ↦ by simp
theorem realPartialDeriv_inclusion_eq (htr : t + 1 ≤ r) (hrs : r ≤ s) (hts : t + 1 ≤ s)
    (j : Fin d) (u : RealPeriodicBoxSobolev L s) :
    realPartialDeriv L htr j (realInclusion hrs u) = realPartialDeriv L hts j u :=
  r_ext fun _ ↦ by simp
theorem realPartialDeriv_comm_coeff {r₁ r₂ : ℝ} (h₁ : t + 1 ≤ r₁) (h₂ : r₁ + 1 ≤ s)
    (h₃ : t + 1 ≤ r₂) (h₄ : r₂ + 1 ≤ s) (i j : Fin d) (u : RealPeriodicBoxSobolev L s)
    (k : Fin d → ℤ) :
    (realPartialDeriv L h₁ i (realPartialDeriv L h₂ j u)).coeff k =
      (realPartialDeriv L h₃ j (realPartialDeriv L h₄ i u)).coeff k := by
  simp only [realPartialDeriv_coeff]; ring
theorem realPartialDeriv_comp_comm (h₁ : t + 1 ≤ r) (h₂ : r + 1 ≤ s) (i j : Fin d)
    (u : RealPeriodicBoxSobolev L s) :
    realPartialDeriv L h₁ i (realPartialDeriv L h₂ j u) =
      realPartialDeriv L h₁ j (realPartialDeriv L h₂ i u) :=
  r_ext fun k ↦ realPartialDeriv_comm_coeff h₁ h₂ h₁ h₂ i j u k
theorem reflectCoord_realPartialDeriv_self (L : Fin d → ℝ) (h : t + 1 ≤ s) (j : Fin d)
    (u : RealPeriodicBoxSobolev L s) :
    reflectCoord j (realPartialDeriv L h j u) = -realPartialDeriv L h j (reflectCoord j u) :=
  reflectCoord_realMultiplier_of_odd L s t _ zero_le_one (partialDerivLe_weight_bound h j)
    (partialDerivLe_conj_symm L j) j (fun k ↦ by simp [freq_def, neg_div]) u
theorem reflectCoord_realPartialDeriv_ne (L : Fin d → ℝ) (h : t + 1 ≤ s) {i j : Fin d}
    (hij : i ≠ j) (u : RealPeriodicBoxSobolev L s) :
    reflectCoord i (realPartialDeriv L h j u) = realPartialDeriv L h j (reflectCoord i u) :=
  reflectCoord_realMultiplier_of_even L s t _ zero_le_one (partialDerivLe_weight_bound h j)
    (partialDerivLe_conj_symm L j) i (fun k ↦ by simp [freq_def, hij.symm]) u
theorem realPartialDeriv_mem_oddInCoord_of_even (h : t + 1 ≤ s) (j : Fin d)
    {u : RealPeriodicBoxSobolev L s} (hu : u ∈ evenInCoord L s j) :
    realPartialDeriv L h j u ∈ oddInCoord L t j := by
  rw [mem_oddInCoord_iff, reflectCoord_realPartialDeriv_self, mem_evenInCoord_iff.1 hu]
theorem realPartialDeriv_mem_evenInCoord_of_odd (h : t + 1 ≤ s) (j : Fin d)
    {u : RealPeriodicBoxSobolev L s} (hu : u ∈ oddInCoord L s j) :
    realPartialDeriv L h j u ∈ evenInCoord L t j := by
  rw [mem_evenInCoord_iff, reflectCoord_realPartialDeriv_self, mem_oddInCoord_iff.1 hu,
    map_neg, neg_neg]
theorem realPartialDeriv_mem_evenInCoord_of_ne (h : t + 1 ≤ s) {i j : Fin d} (hij : i ≠ j)
    {u : RealPeriodicBoxSobolev L s} (hu : u ∈ evenInCoord L s i) :
    realPartialDeriv L h j u ∈ evenInCoord L t i := by
  rw [mem_evenInCoord_iff, reflectCoord_realPartialDeriv_ne L h hij, mem_evenInCoord_iff.1 hu]
theorem realPartialDeriv_mem_oddInCoord_of_ne (h : t + 1 ≤ s) {i j : Fin d} (hij : i ≠ j)
    {u : RealPeriodicBoxSobolev L s} (hu : u ∈ oddInCoord L s i) :
    realPartialDeriv L h j u ∈ oddInCoord L t i := by
  rw [mem_oddInCoord_iff, reflectCoord_realPartialDeriv_ne L h hij, mem_oddInCoord_iff.1 hu]; simp

/-- **Integration by parts in `Hʳ`**:
`⟪realInclusion hrs u, ∂_j v⟫_ℝ = -⟪∂_j u, realInclusion hrs v⟫_ℝ`. -/
theorem inner_realInclusion_realPartialDeriv_eq_neg (hrs : r ≤ s) (h₁ : r + 1 ≤ s) (j : Fin d)
    (u v : RealPeriodicBoxSobolev L s) :
    ⟪realInclusion hrs u, realPartialDeriv L h₁ j v⟫_ℝ =
      -⟪realPartialDeriv L h₁ j u, realInclusion hrs v⟫_ℝ := by
  refine ((realInclusion hrs u).hasSum_inner (realPartialDeriv L h₁ j v)).unique ?_
  refine ((realPartialDeriv L h₁ j u).hasSum_inner (realInclusion hrs v)).neg.congr_fun fun k ↦ ?_
  simp only [realInclusion_coeff, realPartialDeriv_coeff, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  rw [← mul_neg]; congr 1; rw [← Complex.neg_re]; congr 1; ring

theorem inner_realInclusion_realPartialDeriv_eq_zero (hrs : r ≤ s) (h₁ : r + 1 ≤ s) (j : Fin d)
    (u : RealPeriodicBoxSobolev L s) :
    ⟪realInclusion hrs u, realPartialDeriv L h₁ j u⟫_ℝ = 0 := by
  have h := inner_realInclusion_realPartialDeriv_eq_neg hrs h₁ j u u
  rw [real_inner_comm (realInclusion hrs u)] at h; linarith

/-- Explicit action on `realCosMode`: `∂_j cos(k·x) = -freq L k j • sin(k·x)`. -/
theorem realPartialDeriv_realCosMode (L : Fin d → ℝ) (h : t + 1 ≤ s) (j : Fin d)
    (k : Fin d → ℤ) :
    realPartialDeriv L h j (realCosMode L s k) =
      (-freq L k j) • realSinMode L t k := r_ext fun m ↦ by
  simp only [realPartialDeriv_coeff, RealPeriodicBoxSobolev.smul_coeff, realCosMode_coeff,
    realSinMode_coeff, _root_.mul_add]
  congr 1 <;> split_ifs with hm <;> simp [hm, freq_neg] <;> ring

/-- Explicit action on `realSinMode`: `∂_j sin(k·x) = freq L k j • cos(k·x)`. -/
theorem realPartialDeriv_realSinMode (L : Fin d → ℝ) (h : t + 1 ≤ s) (j : Fin d)
    (k : Fin d → ℤ) :
    realPartialDeriv L h j (realSinMode L s k) =
      freq L k j • realCosMode L t k := r_ext fun m ↦ by
  simp only [realPartialDeriv_coeff, RealPeriodicBoxSobolev.smul_coeff, realSinMode_coeff,
    realCosMode_coeff, _root_.mul_add]
  congr 1 <;> split_ifs with hm <;> simp [hm, freq_neg] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

private theorem laplacian_weight_bound (h : t + 2 ≤ s) (k : Fin d → ℤ) :
    sobolevWeight L t k * ‖-(freqSq L k : ℂ)‖ ≤ 1 * sobolevWeight L s k := by
  rw [one_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (freqSq_nonneg L k)]
  calc sobolevWeight L t k * freqSq L k ≤ sobolevWeight L t k * sobolevWeight L 2 k := by
        rw [sobolevWeight_two_eq]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
          (sobolevWeight_nonneg L t k)
    _ = sobolevWeight L (t + 2) k := (sobolevWeight_add L t 2 k).symm
    _ ≤ sobolevWeight L s k := sobolevWeight_le_of_le L h k

/-- The periodic Laplacian `Δ : Hˢ →L[ℂ] Hᵗ` (`t + 2 ≤ s`). -/
def laplacian (L : Fin d → ℝ) {s t : ℝ} (h : t + 2 ≤ s) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L t :=
  multiplier L s t (fun k ↦ -(freqSq L k : ℂ)) zero_le_one (laplacian_weight_bound h)

theorem laplacian_def (L : Fin d → ℝ) (h : t + 2 ≤ s) (u : PeriodicBoxSobolev L s) :
    (laplacian L h u).coeff = fun k ↦ -(freqSq L k : ℂ) * u.coeff k := by rfl
@[simp] theorem laplacian_coeff (L : Fin d → ℝ) (h : t + 2 ≤ s) (u : PeriodicBoxSobolev L s)
    (k : Fin d → ℤ) : (laplacian L h u).coeff k = -(freqSq L k : ℂ) * u.coeff k := by rfl
theorem norm_laplacian_le (L : Fin d → ℝ) (h : t + 2 ≤ s) (u : PeriodicBoxSobolev L s) :
    ‖laplacian L h u‖ ≤ ‖u‖ :=
  (norm_multiplier_le L s t _ zero_le_one (laplacian_weight_bound h) u).trans_eq (one_mul _)
theorem laplacian_eq_sum_partialDerivLe (h₁ : t + 1 ≤ r) (h₂ : r + 1 ≤ s) (h : t + 2 ≤ s)
    (u : PeriodicBoxSobolev L s) :
    laplacian L h u = ∑ j : Fin d, partialDerivLe L h₁ j (partialDerivLe L h₂ j u) := by
  ext k; simp only [laplacian_coeff, sum_coeff, partialDerivLe_coeff, freqSq_def,
    Complex.ofReal_sum, Complex.ofReal_pow, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc -((freq L k j : ℂ) ^ 2 * u.coeff k) =
        (Complex.I * Complex.I) * (freq L k j : ℂ) ^ 2 * u.coeff k := by simp
    _ = Complex.I * (freq L k j : ℂ) * (Complex.I * (freq L k j : ℂ) * u.coeff k) := by ring

/-- The real periodic Laplacian `Δ : Hˢ(Ω; ℝ) →L[ℝ] Hᵗ(Ω; ℝ)` (`t + 2 ≤ s`). -/
def realLaplacian (L : Fin d → ℝ) {s t : ℝ} (h : t + 2 ≤ s) :
    RealPeriodicBoxSobolev L s →L[ℝ] RealPeriodicBoxSobolev L t :=
  realMultiplier L s t (fun k ↦ -(freqSq L k : ℂ)) zero_le_one
    (laplacian_weight_bound h) (fun _ ↦ by simp)

theorem realLaplacian_def (L : Fin d → ℝ) (h : t + 2 ≤ s) (u : RealPeriodicBoxSobolev L s) :
    (realLaplacian L h u).toComplex = laplacian L h u.toComplex := by rfl
@[simp] theorem toComplex_realLaplacian (L : Fin d → ℝ) (h : t + 2 ≤ s)
    (u : RealPeriodicBoxSobolev L s) :
    (realLaplacian L h u).toComplex = laplacian L h u.toComplex := by rfl
@[simp] theorem realLaplacian_coeff (L : Fin d → ℝ) (h : t + 2 ≤ s)
    (u : RealPeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (realLaplacian L h u).coeff k = -(freqSq L k : ℂ) * u.coeff k := by
  rw [RealPeriodicBoxSobolev.coeff_def, toComplex_realLaplacian, laplacian_coeff,
    RealPeriodicBoxSobolev.coeff_def]
theorem norm_realLaplacian_le (L : Fin d → ℝ) (h : t + 2 ≤ s) (u : RealPeriodicBoxSobolev L s) :
    ‖realLaplacian L h u‖ ≤ ‖u‖ := norm_laplacian_le L h u.toComplex
theorem realLaplacian_mem_zeroMeanSubmodule (L : Fin d → ℝ) (h : t + 2 ≤ s)
    (u : RealPeriodicBoxSobolev L s) : realLaplacian L h u ∈ zeroMeanSubmodule L t := by simp

private theorem freqSq_flipCoord (L : Fin d → ℝ) (j : Fin d) (k : Fin d → ℤ) :
    freqSq L (Function.update k j (-k j)) = freqSq L k := by
  rw [freqSq_def, freqSq_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i = j <;> simp [hi, freq_def, neg_div]

theorem reflectCoord_realLaplacian (L : Fin d → ℝ) (h : t + 2 ≤ s) (j : Fin d)
    (u : RealPeriodicBoxSobolev L s) :
    reflectCoord j (realLaplacian L h u) = realLaplacian L h (reflectCoord j u) :=
  r_ext fun k ↦ by simp [freqSq_flipCoord]
theorem realLaplacian_mem_evenInCoord (h : t + 2 ≤ s) (j : Fin d) {u : RealPeriodicBoxSobolev L s}
    (hu : u ∈ evenInCoord L s j) : realLaplacian L h u ∈ evenInCoord L t j := by
  rw [mem_evenInCoord_iff, reflectCoord_realLaplacian, mem_evenInCoord_iff.1 hu]
theorem realLaplacian_mem_oddInCoord (h : t + 2 ≤ s) (j : Fin d) {u : RealPeriodicBoxSobolev L s}
    (hu : u ∈ oddInCoord L s j) : realLaplacian L h u ∈ oddInCoord L t j := by
  rw [mem_oddInCoord_iff, reflectCoord_realLaplacian, mem_oddInCoord_iff.1 hu, map_neg]
theorem realLaplacian_eq_sum_realPartialDeriv (h₁ : t + 1 ≤ r) (h₂ : r + 1 ≤ s) (h : t + 2 ≤ s)
    (u : RealPeriodicBoxSobolev L s) :
    realLaplacian L h u =
      ∑ j : Fin d, realPartialDeriv L h₁ j (realPartialDeriv L h₂ j u) := r_ext fun k ↦ by
  have hc := congrArg (fun w : PeriodicBoxSobolev L t ↦ w.coeff k)
    (laplacian_eq_sum_partialDerivLe h₁ h₂ h u.toComplex)
  rw [realLaplacian_coeff, RealPeriodicBoxSobolev.sum_coeff]
  simp_rw [realPartialDeriv_coeff]; rw [RealPeriodicBoxSobolev.coeff_def]
  simpa only [laplacian_coeff, sum_coeff, partialDerivLe_coeff] using hc
theorem realInclusion_realLaplacian (hrt : r ≤ t) (hts : t + 2 ≤ s) (hrs : r + 2 ≤ s)
    (u : RealPeriodicBoxSobolev L s) :
    realInclusion hrt (realLaplacian L hts u) = realLaplacian L hrs u := r_ext fun _ ↦ by simp
theorem realLaplacian_inclusion_eq (htr : t + 2 ≤ r) (hrs : r ≤ s) (hts : t + 2 ≤ s)
    (u : RealPeriodicBoxSobolev L s) :
    realLaplacian L htr (realInclusion hrs u) = realLaplacian L hts u := r_ext fun _ ↦ by simp

/-- Operator norm bound `1 + (maxLen L / (2 * π)) ^ 2` for `invLaplacian`. -/
def invLaplacianBound (L : Fin d → ℝ) : ℝ := 1 + (maxLen L / (2 * Real.pi)) ^ 2
theorem invLaplacianBound_def (L : Fin d → ℝ) :
    invLaplacianBound L = 1 + (maxLen L / (2 * Real.pi)) ^ 2 := by rfl
theorem invLaplacianBound_nonneg (L : Fin d → ℝ) : 0 ≤ invLaplacianBound L := by
  rw [invLaplacianBound_def]; positivity

/-- Spectral gap on nonzero modes: `(2 * π / maxLen L) ^ 2 ≤ freqSq L k` for `k ≠ 0`. -/
theorem two_pi_div_maxLen_sq_le_freqSq (L : Fin d → ℝ) {k : Fin d → ℤ} (hk : k ≠ 0) :
    (2 * Real.pi / maxLen L) ^ 2 ≤ freqSq L k := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hk
  have hLmax : 0 < maxLen L := (safeLen_pos (L j)).trans_le (le_maxLen L j)
  have hkj : (1 : ℝ) ≤ |(k j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  have hfreq : 2 * Real.pi / maxLen L ≤ |freq L k j| := by
    rw [freq_def, abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos,
      abs_of_pos (safeLen_pos (L j))]
    refine (div_le_div₀ (by positivity) ?_ (safeLen_pos (L j)) (le_maxLen L j)).trans' le_rfl
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hkj (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  exact (pow_le_pow_left₀ (by positivity) hfreq 2).trans <| by
    rw [sq_abs, freqSq_def]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)

private theorem freqSq_pos_of_ne_zero (L : Fin d → ℝ) {k : Fin d → ℤ} (hk : k ≠ 0) :
    0 < freqSq L k := by
  obtain ⟨j, _⟩ := Function.ne_iff.1 hk
  have hLmax : 0 < maxLen L := (safeLen_pos (L j)).trans_le (le_maxLen L j)
  exact lt_of_lt_of_le (by positivity) (two_pi_div_maxLen_sq_le_freqSq L hk)

private theorem invLaplacian_weight_bound (h : t ≤ s + 2) (k : Fin d → ℤ) (hk : k ≠ 0) :
    sobolevWeight L t k * ‖-((freqSq L k : ℂ)⁻¹)‖ ≤
      invLaplacianBound L * sobolevWeight L s k := by
  have hfq : 0 < freqSq L k := freqSq_pos_of_ne_zero L hk
  have hgap : (freqSq L k)⁻¹ ≤ (maxLen L / (2 * Real.pi)) ^ 2 := by
    obtain ⟨j, _⟩ := Function.ne_iff.1 hk
    have hLmax : 0 < maxLen L := (safeLen_pos (L j)).trans_le (le_maxLen L j)
    simpa only [← inv_pow, inv_div] using inv_anti₀
      (sq_pos_of_pos (div_pos (mul_pos two_pos Real.pi_pos) hLmax))
      (two_pi_div_maxLen_sq_le_freqSq L hk)
  rw [norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg hfq.le]
  calc sobolevWeight L t k * (freqSq L k)⁻¹ ≤ sobolevWeight L (s + 2) k * (freqSq L k)⁻¹ :=
        mul_le_mul_of_nonneg_right (sobolevWeight_le_of_le L h k) (inv_nonneg.2 hfq.le)
    _ = sobolevWeight L s k * (1 + (freqSq L k)⁻¹) := by
        rw [sobolevWeight_add, sobolevWeight_two_eq, _root_.mul_assoc, _root_.add_mul, one_mul,
          mul_inv_cancel₀ hfq.ne', add_comm]
    _ ≤ invLaplacianBound L * sobolevWeight L s k := by
        rw [_root_.mul_comm (invLaplacianBound L), invLaplacianBound_def]
        exact mul_le_mul_of_nonneg_left (add_le_add_right hgap 1) (sobolevWeight_nonneg L s k)

/-- The inverse periodic Laplacian `Δ⁻¹ : zeroMeanSubmodule L s →L[ℝ] zeroMeanSubmodule L t`. -/
def invLaplacian (L : Fin d → ℝ) {s t : ℝ} (h : t ≤ s + 2) :
    zeroMeanSubmodule L s →L[ℝ] zeroMeanSubmodule L t :=
  zeroMeanRealMultiplier L s t (fun k ↦ -((freqSq L k : ℂ)⁻¹)) (invLaplacianBound_nonneg L)
    (invLaplacian_weight_bound h) (fun _ _ ↦ by simp)

theorem invLaplacian_def (L : Fin d → ℝ) (h : t ≤ s + 2) (u : zeroMeanSubmodule L s) :
    (invLaplacian L h u : RealPeriodicBoxSobolev L t).coeff =
      fun k ↦ (if k = 0 then 0 else -((freqSq L k : ℂ)⁻¹)) *
        (u : RealPeriodicBoxSobolev L s).coeff k := by
  ext k; exact zeroMeanRealMultiplier_coeff L s t _ _ _ _ u k
@[simp] theorem invLaplacian_coeff (L : Fin d → ℝ) (h : t ≤ s + 2) (u : zeroMeanSubmodule L s)
    (k : Fin d → ℤ) :
    (invLaplacian L h u : RealPeriodicBoxSobolev L t).coeff k =
      (if k = 0 then 0 else -((freqSq L k : ℂ)⁻¹)) *
        (u : RealPeriodicBoxSobolev L s).coeff k :=
  zeroMeanRealMultiplier_coeff L s t _ _ _ _ u k
theorem invLaplacian_coeff_of_ne (L : Fin d → ℝ) (h : t ≤ s + 2) (u : zeroMeanSubmodule L s)
    {k : Fin d → ℤ} (hk : k ≠ 0) :
    (invLaplacian L h u : RealPeriodicBoxSobolev L t).coeff k =
      -((freqSq L k : ℂ)⁻¹) * (u : RealPeriodicBoxSobolev L s).coeff k := by simp [hk]
theorem norm_invLaplacian_le (L : Fin d → ℝ) (h : t ≤ s + 2) (u : zeroMeanSubmodule L s) :
    ‖invLaplacian L h u‖ ≤ invLaplacianBound L * ‖u‖ :=
  norm_zeroMeanRealMultiplier_le L s t _ _ _ _ u

theorem realLaplacian_invLaplacian (h₁ : r ≤ s + 2) (h₂ : t + 2 ≤ r)
    (u : zeroMeanSubmodule L s) :
    realLaplacian L h₂ (invLaplacian L h₁ u : RealPeriodicBoxSobolev L r) =
      realInclusion (le_of_add_le_add_right (h₂.trans h₁))
        (u : RealPeriodicBoxSobolev L s) := r_ext fun k ↦ by
  rw [realLaplacian_coeff, invLaplacian_coeff, realInclusion_coeff]
  by_cases hk : k = 0
  · subst hk; simp [mem_zeroMeanSubmodule_iff.1 u.property]
  · have hfq : (freqSq L k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (freqSq_pos_of_ne_zero L hk).ne'
    simp [hk, ← _root_.mul_assoc, mul_inv_cancel₀ hfq]

theorem invLaplacian_realLaplacian (h₁ : r + 2 ≤ s) (h₂ : t ≤ r + 2)
    {u : RealPeriodicBoxSobolev L s} (hu : u ∈ zeroMeanSubmodule L s) :
    (invLaplacian L h₂ ⟨realLaplacian L h₁ u,
        realLaplacian_mem_zeroMeanSubmodule L h₁ u⟩ : RealPeriodicBoxSobolev L t) =
      realInclusion (h₂.trans h₁) u := r_ext fun k ↦ by
  rw [invLaplacian_coeff, realLaplacian_coeff, realInclusion_coeff]
  by_cases hk : k = 0
  · subst hk; simp [mem_zeroMeanSubmodule_iff.1 hu]
  · have hfq : (freqSq L k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (freqSq_pos_of_ne_zero L hk).ne'
    simp [hk, ← _root_.mul_assoc, inv_mul_cancel₀ hfq]

private theorem flipCoord_eq_zero_iff (j : Fin d) (k : Fin d → ℤ) :
    Function.update k j (-k j) = 0 ↔ k = 0 := by
  refine ⟨fun hk ↦ funext fun i ↦ ?_,
    fun hk ↦ by subst hk; ext i; by_cases hi : i = j <;> simp [hi]⟩
  by_cases hi : i = j
  · subst hi; simpa using congrFun hk i
  · simpa [hi] using congrFun hk i

theorem reflectCoord_invLaplacian (h : t ≤ s + 2) (j : Fin d) (u : zeroMeanSubmodule L s) :
    reflectCoord j (invLaplacian L h u : RealPeriodicBoxSobolev L t) =
      (invLaplacian L h ⟨reflectCoord j (u : RealPeriodicBoxSobolev L s),
        (mem_zeroMeanSubmodule_reflectCoord j).2 u.property⟩ : RealPeriodicBoxSobolev L t) :=
  r_ext fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simp
    · have hfk : Function.update k j (-k j) ≠ 0 :=
        fun h0 ↦ hk ((flipCoord_eq_zero_iff j k).1 h0)
      simp [hk, hfk, freqSq_flipCoord]

theorem invLaplacian_mem_evenInCoord (h : t ≤ s + 2) (j : Fin d) {u : zeroMeanSubmodule L s}
    (hu : (u : RealPeriodicBoxSobolev L s) ∈ evenInCoord L s j) :
    (invLaplacian L h u : RealPeriodicBoxSobolev L t) ∈ evenInCoord L t j := by
  rw [mem_evenInCoord_iff, reflectCoord_invLaplacian]
  exact congrArg Subtype.val
    (congrArg (invLaplacian L h) (Subtype.ext (mem_evenInCoord_iff.1 hu)))

theorem invLaplacian_mem_oddInCoord (h : t ≤ s + 2) (j : Fin d) {u : zeroMeanSubmodule L s}
    (hu : (u : RealPeriodicBoxSobolev L s) ∈ oddInCoord L s j) :
    (invLaplacian L h u : RealPeriodicBoxSobolev L t) ∈ oddInCoord L t j := by
  rw [mem_oddInCoord_iff, reflectCoord_invLaplacian]
  have hsub : (⟨reflectCoord j (u : RealPeriodicBoxSobolev L s),
      (mem_zeroMeanSubmodule_reflectCoord j).2 u.property⟩ : zeroMeanSubmodule L s) = -u :=
    Subtype.ext (mem_oddInCoord_iff.1 hu)
  rw [hsub, map_neg]; rfl
end DifferentialOperators

/-! ### 3. Riesz Transforms and Leray Projection -/

section RieszAndLeray
variable {d : ℕ} {L : Fin d → ℝ} {r s t : ℝ}

/-- The Fourier symbol of the `j`-th Riesz transform `R_j`: `0` at `k = 0` and
`i * freq L k j / √(freqSq L k)` at `k ≠ 0`. -/
def rieszSymbol (L : Fin d → ℝ) (j : Fin d) (k : Fin d → ℤ) : ℂ :=
  if k = 0 then 0 else Complex.I * ((freq L k j / Real.sqrt (freqSq L k) : ℝ) : ℂ)

theorem rieszSymbol_def (L : Fin d → ℝ) (j : Fin d) (k : Fin d → ℤ) :
    rieszSymbol L j k =
      if k = 0 then 0 else Complex.I * ((freq L k j / Real.sqrt (freqSq L k) : ℝ) : ℂ) := by
  rfl
@[simp] theorem rieszSymbol_zero (L : Fin d → ℝ) (j : Fin d) : rieszSymbol L j 0 = 0 := by
  simp [rieszSymbol_def]
theorem rieszSymbol_neg (L : Fin d → ℝ) (j : Fin d) (k : Fin d → ℤ) :
    rieszSymbol L j (-k) = starRingEnd ℂ (rieszSymbol L j k) := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp [rieszSymbol_def, hk, neg_ne_zero.2 hk]; ring

theorem norm_rieszSymbol_le (L : Fin d → ℝ) (j : Fin d) (k : Fin d → ℤ) :
    ‖rieszSymbol L j k‖ ≤ 1 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hfq : 0 < freqSq L k := freqSq_pos_of_ne_zero L hk
    have habs : |freq L k j| ≤ Real.sqrt (freqSq L k) := by
      rw [← Real.sqrt_sq_eq_abs, freqSq_def]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j))
    simp only [rieszSymbol_def, hk, ↓reduceIte, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.2 hfq)]
    exact (div_le_one (Real.sqrt_pos.2 hfq)).2 habs

private theorem rieszSymbol_mul_rieszSymbol (L : Fin d → ℝ) (i j : Fin d) (k : Fin d → ℤ) :
    rieszSymbol L i k * rieszSymbol L j k =
      if k = 0 then 0 else -((freq L k i : ℂ) * (freq L k j : ℂ) / (freqSq L k : ℂ)) := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hfq : 0 < freqSq L k := freqSq_pos_of_ne_zero L hk
    have hsqrt : (Real.sqrt (freqSq L k) : ℂ) * (Real.sqrt (freqSq L k) : ℂ) =
        (freqSq L k : ℂ) := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hfq.le]
    simp only [rieszSymbol_def, hk, ↓reduceIte, Complex.ofReal_div]
    calc Complex.I * ((freq L k i : ℂ) / (Real.sqrt (freqSq L k) : ℂ)) *
            (Complex.I * ((freq L k j : ℂ) / (Real.sqrt (freqSq L k) : ℂ))) =
          (Complex.I * Complex.I) * ((freq L k i : ℂ) * (freq L k j : ℂ) /
            ((Real.sqrt (freqSq L k) : ℂ) * (Real.sqrt (freqSq L k) : ℂ))) := by ring
      _ = -((freq L k i : ℂ) * (freq L k j : ℂ) / (freqSq L k : ℂ)) := by
          rw [hsqrt, Complex.I_mul_I, neg_one_mul]

private theorem rieszTransform_weight_bound (L : Fin d → ℝ) (s : ℝ) (j : Fin d) (k : Fin d → ℤ) :
    sobolevWeight L s k * ‖rieszSymbol L j k‖ ≤ 1 * sobolevWeight L s k := by
  rw [one_mul]
  exact mul_le_of_le_one_right (sobolevWeight_nonneg L s k) (norm_rieszSymbol_le L j k)

/-- The `j`-th Riesz transform
`R_j : RealPeriodicBoxSobolev L s →L[ℝ] RealPeriodicBoxSobolev L s`. -/
def rieszTransform (L : Fin d → ℝ) (s : ℝ) (j : Fin d) :
    RealPeriodicBoxSobolev L s →L[ℝ] RealPeriodicBoxSobolev L s :=
  realMultiplier L s s (rieszSymbol L j) zero_le_one
    (rieszTransform_weight_bound L s j) (rieszSymbol_neg L j)

theorem rieszTransform_def (L : Fin d → ℝ) (s : ℝ) (j : Fin d) (u : RealPeriodicBoxSobolev L s) :
    (rieszTransform L s j u).coeff = fun k ↦ rieszSymbol L j k * u.coeff k := by
  ext k; exact realMultiplier_coeff L s s _ _ _ _ u k
@[simp] theorem rieszTransform_coeff (L : Fin d → ℝ) (s : ℝ) (j : Fin d)
    (u : RealPeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (rieszTransform L s j u).coeff k = rieszSymbol L j k * u.coeff k :=
  realMultiplier_coeff L s s _ _ _ _ u k
theorem norm_rieszTransform_le (L : Fin d → ℝ) (s : ℝ) (j : Fin d)
    (u : RealPeriodicBoxSobolev L s) : ‖rieszTransform L s j u‖ ≤ ‖u‖ :=
  (norm_realMultiplier_le L s s _ zero_le_one (rieszTransform_weight_bound L s j)
    (rieszSymbol_neg L j) u).trans_eq (one_mul _)
theorem rieszTransform_mem_zeroMeanSubmodule (L : Fin d → ℝ) (s : ℝ) (j : Fin d)
    (u : RealPeriodicBoxSobolev L s) : rieszTransform L s j u ∈ zeroMeanSubmodule L s := by simp
theorem rieszTransform_comm (L : Fin d → ℝ) (s : ℝ) (i j : Fin d)
    (u : RealPeriodicBoxSobolev L s) :
    rieszTransform L s i (rieszTransform L s j u) =
      rieszTransform L s j (rieszTransform L s i u) :=
  r_ext fun k ↦ by simp only [rieszTransform_coeff]; ring

/-- Identity of Riesz transforms on zero-mean fields: `∑ j, R_j^2 u = -u`. -/
theorem sum_rieszTransform_sq {u : RealPeriodicBoxSobolev L s} (hu : u ∈ zeroMeanSubmodule L s) :
    ∑ j : Fin d, rieszTransform L s j (rieszTransform L s j u) = -u := r_ext fun k ↦ by
  rw [RealPeriodicBoxSobolev.sum_coeff, RealPeriodicBoxSobolev.neg_coeff]
  by_cases hk : k = 0
  · subst hk; simp [mem_zeroMeanSubmodule_iff.1 hu]
  · have hfq : (freqSq L k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (freqSq_pos_of_ne_zero L hk).ne'
    simp_rw [rieszTransform_coeff, ← _root_.mul_assoc, rieszSymbol_mul_rieszSymbol,
      ite_eq_right_iff.2 (fun h0 ↦ absurd h0 hk), ← Finset.sum_mul, Finset.sum_neg_distrib,
      ← Finset.sum_div, ← sq, ← Complex.ofReal_pow, ← Complex.ofReal_sum, ← freqSq_def,
      div_self hfq, neg_one_mul]

private theorem rieszSymbol_flip_self (L : Fin d → ℝ) (j : Fin d) (k : Fin d → ℤ) :
    rieszSymbol L j (Function.update k j (-k j)) = -rieszSymbol L j k := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hfk : Function.update k j (-k j) ≠ 0 :=
      fun h0 ↦ hk ((flipCoord_eq_zero_iff j k).1 h0)
    simp [rieszSymbol_def, hk, hfk, freqSq_flipCoord, freq_def, neg_div]

private theorem rieszSymbol_flip_ne (L : Fin d → ℝ) {i j : Fin d} (hij : i ≠ j) (k : Fin d → ℤ) :
    rieszSymbol L j (Function.update k i (-k i)) = rieszSymbol L j k := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hfk : Function.update k i (-k i) ≠ 0 :=
      fun h0 ↦ hk ((flipCoord_eq_zero_iff i k).1 h0)
    simp [rieszSymbol_def, hk, hfk, freqSq_flipCoord, freq_def, hij.symm]

theorem reflectCoord_rieszTransform_self (L : Fin d → ℝ) (s : ℝ) (j : Fin d)
    (u : RealPeriodicBoxSobolev L s) :
    reflectCoord j (rieszTransform L s j u) = -rieszTransform L s j (reflectCoord j u) :=
  reflectCoord_realMultiplier_of_odd L s s _ zero_le_one
    (rieszTransform_weight_bound L s j) (rieszSymbol_neg L j) j (rieszSymbol_flip_self L j) u
theorem reflectCoord_rieszTransform_ne (L : Fin d → ℝ) (s : ℝ) {i j : Fin d} (hij : i ≠ j)
    (u : RealPeriodicBoxSobolev L s) :
    reflectCoord i (rieszTransform L s j u) = rieszTransform L s j (reflectCoord i u) :=
  reflectCoord_realMultiplier_of_even L s s _ zero_le_one
    (rieszTransform_weight_bound L s j) (rieszSymbol_neg L j) i (rieszSymbol_flip_ne L hij) u
theorem rieszTransform_mem_oddInCoord_of_even (L : Fin d → ℝ) (s : ℝ) (j : Fin d)
    {u : RealPeriodicBoxSobolev L s} (hu : u ∈ evenInCoord L s j) :
    rieszTransform L s j u ∈ oddInCoord L s j := by
  rw [mem_oddInCoord_iff, reflectCoord_rieszTransform_self, mem_evenInCoord_iff.1 hu]
theorem rieszTransform_mem_evenInCoord_of_odd (L : Fin d → ℝ) (s : ℝ) (j : Fin d)
    {u : RealPeriodicBoxSobolev L s} (hu : u ∈ oddInCoord L s j) :
    rieszTransform L s j u ∈ evenInCoord L s j := by
  rw [mem_evenInCoord_iff, reflectCoord_rieszTransform_self, mem_oddInCoord_iff.1 hu,
    map_neg, neg_neg]
theorem rieszTransform_mem_evenInCoord_of_ne (L : Fin d → ℝ) (s : ℝ) {i j : Fin d} (hij : i ≠ j)
    {u : RealPeriodicBoxSobolev L s} (hu : u ∈ evenInCoord L s i) :
    rieszTransform L s j u ∈ evenInCoord L s i := by
  rw [mem_evenInCoord_iff, reflectCoord_rieszTransform_ne L s hij, mem_evenInCoord_iff.1 hu]
theorem rieszTransform_mem_oddInCoord_of_ne (L : Fin d → ℝ) (s : ℝ) {i j : Fin d} (hij : i ≠ j)
    {u : RealPeriodicBoxSobolev L s} (hu : u ∈ oddInCoord L s i) :
    rieszTransform L s j u ∈ oddInCoord L s i := by
  rw [mem_oddInCoord_iff, reflectCoord_rieszTransform_ne L s hij, mem_oddInCoord_iff.1 hu]; simp
theorem rieszTransform_realInclusion (h : t ≤ s) (j : Fin d) (u : RealPeriodicBoxSobolev L s) :
    realInclusion h (rieszTransform L s j u) = rieszTransform L t j (realInclusion h u) :=
  r_ext fun _ ↦ by simp
theorem rieszTransform_realPartialDeriv (h : t + 1 ≤ s) (i j : Fin d)
    (u : RealPeriodicBoxSobolev L s) :
    rieszTransform L t j (realPartialDeriv L h i u) =
      realPartialDeriv L h i (rieszTransform L s j u) :=
  r_ext fun _ ↦ by simp only [rieszTransform_coeff, realPartialDeriv_coeff]; ring

theorem realLaplacian_rieszTransform_eq (h₁ : t + 1 ≤ r) (h₂ : r + 1 ≤ s) (h : t + 2 ≤ s)
    (i j : Fin d) (u : RealPeriodicBoxSobolev L s) :
    realLaplacian L h (rieszTransform L s i (rieszTransform L s j u)) =
      -realPartialDeriv L h₁ i (realPartialDeriv L h₂ j u) := r_ext fun k ↦ by
  rw [realLaplacian_coeff, rieszTransform_coeff, rieszTransform_coeff,
    ← _root_.mul_assoc (rieszSymbol L i k), rieszSymbol_mul_rieszSymbol,
    RealPeriodicBoxSobolev.neg_coeff, realPartialDeriv_coeff, realPartialDeriv_coeff]
  by_cases hk : k = 0
  · subst hk; simp
  · have hfq : (freqSq L k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (freqSq_pos_of_ne_zero L hk).ne'
    simp only [hk, ↓reduceIte, neg_mul, mul_neg, neg_neg]
    rw [← _root_.mul_assoc _ _ (u.coeff k), _root_.mul_comm (freqSq L k : ℂ) _,
      div_mul_cancel₀ _ hfq]
    calc (freq L k i : ℂ) * (freq L k j : ℂ) * u.coeff k =
          -(Complex.I * Complex.I) * ((freq L k i : ℂ) * (freq L k j : ℂ) * u.coeff k) := by simp
      _ = -(Complex.I * (freq L k i : ℂ) * (Complex.I * (freq L k j : ℂ) * u.coeff k)) := by ring

theorem invLaplacian_realPartialDeriv_eq {s' : ℝ} (hdiv : t + 1 ≤ s) (hinv : r ≤ t + 2)
    (hgrad : s' + 1 ≤ r) (hs' : s' ≤ s) (i j : Fin d) (u : RealPeriodicBoxSobolev L s) :
    realPartialDeriv L hgrad i (invLaplacian L hinv ⟨realPartialDeriv L hdiv j u,
        realPartialDeriv_mem_zeroMeanSubmodule L hdiv j u⟩ : RealPeriodicBoxSobolev L r) =
      -rieszTransform L s' i (rieszTransform L s' j (realInclusion hs' u)) := r_ext fun k ↦ by
  rw [realPartialDeriv_coeff, invLaplacian_coeff, realPartialDeriv_coeff,
    RealPeriodicBoxSobolev.neg_coeff, rieszTransform_coeff, rieszTransform_coeff,
    ← _root_.mul_assoc (rieszSymbol L i k), rieszSymbol_mul_rieszSymbol, realInclusion_coeff]
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte, div_eq_mul_inv]
    calc Complex.I * (freq L k i : ℂ) *
          (-((freqSq L k : ℂ)⁻¹) * (Complex.I * (freq L k j : ℂ) * u.coeff k)) =
        -(Complex.I * Complex.I) * ((freq L k i : ℂ) * (freq L k j : ℂ) * (freqSq L k : ℂ)⁻¹ *
          u.coeff k) := by ring
      _ = -(-((freq L k i : ℂ) * (freq L k j : ℂ) * (freqSq L k : ℂ)⁻¹) * u.coeff k) := by
        simp [neg_mul]

/-- The Leray divergence-free projection `ℙ u i = u i + ∑ j, R_i (R_j (u j))`. -/
def lerayProj (L : Fin d → ℝ) (s : ℝ) :
    (Fin d → RealPeriodicBoxSobolev L s) →L[ℝ] (Fin d → RealPeriodicBoxSobolev L s) :=
  ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.proj i +
      ∑ j : Fin d, ((rieszTransform L s i).comp (rieszTransform L s j)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ RealPeriodicBoxSobolev L s) j)

theorem lerayProj_def (L : Fin d → ℝ) (s : ℝ) (u : Fin d → RealPeriodicBoxSobolev L s)
    (i : Fin d) :
    lerayProj L s u i = u i + ∑ j : Fin d, rieszTransform L s i (rieszTransform L s j (u j)) := by
  simp [lerayProj]
@[simp] theorem lerayProj_apply (L : Fin d → ℝ) (s : ℝ)
    (u : Fin d → RealPeriodicBoxSobolev L s) (i : Fin d) :
    lerayProj L s u i = u i + ∑ j : Fin d, rieszTransform L s i (rieszTransform L s j (u j)) :=
  lerayProj_def L s u i

theorem lerayProj_coeff (L : Fin d → ℝ) (s : ℝ) (u : Fin d → RealPeriodicBoxSobolev L s)
    (i : Fin d) (k : Fin d → ℤ) :
    (lerayProj L s u i).coeff k =
      if k = 0 then (u i).coeff 0
      else (u i).coeff k - ((freq L k i / freqSq L k : ℝ) : ℂ) *
        ∑ j : Fin d, (freq L k j : ℂ) * (u j).coeff k := by
  rw [lerayProj_apply, RealPeriodicBoxSobolev.add_coeff, RealPeriodicBoxSobolev.sum_coeff]
  by_cases hk : k = 0
  · subst hk; simp
  · simp_rw [rieszTransform_coeff, ← _root_.mul_assoc, rieszSymbol_mul_rieszSymbol,
      ite_eq_right_iff.2 (fun h0 ↦ absurd h0 hk), neg_mul, Finset.sum_neg_distrib,
      ← sub_eq_add_neg]
    congr 1; push_cast; simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

@[simp] theorem lerayProj_idem (L : Fin d → ℝ) (s : ℝ)
    (u : Fin d → RealPeriodicBoxSobolev L s) :
    lerayProj L s (lerayProj L s u) = lerayProj L s u := funext fun i ↦ r_ext fun k ↦ by
  by_cases hk : k = 0
  · subst hk; simp
  · have hfq : (freqSq L k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (freqSq_pos_of_ne_zero L hk).ne'
    have hdiv : (∑ j : Fin d, (freq L k j : ℂ) * (lerayProj L s u j).coeff k) = 0 := by
      simp_rw [lerayProj_coeff, ite_eq_right_iff.2 (fun h0 ↦ absurd h0 hk), _root_.mul_sub,
        Finset.sum_sub_distrib]
      have hterm (j : Fin d) : (freq L k j : ℂ) * (((freq L k j / freqSq L k : ℝ) : ℂ) *
            ∑ l : Fin d, (freq L k l : ℂ) * (u l).coeff k) =
          ((freq L k j : ℂ) ^ 2 / (freqSq L k : ℂ)) *
            ∑ l : Fin d, (freq L k l : ℂ) * (u l).coeff k := by push_cast; ring
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.sum_div, ← Complex.ofReal_pow,
        ← Complex.ofReal_sum, ← freqSq_def, div_self hfq, one_mul, sub_self]
    rw [lerayProj_coeff, ite_eq_right_iff.2 (fun h0 ↦ absurd h0 hk), hdiv, MulZeroClass.mul_zero,
      sub_zero]

/-- Energy non-expansiveness of the Leray projection in `Hˢ`. -/
theorem sum_norm_sq_lerayProj_le (L : Fin d → ℝ) (s : ℝ)
    (u : Fin d → RealPeriodicBoxSobolev L s) :
    ∑ i : Fin d, ‖lerayProj L s u i‖ ^ 2 ≤ ∑ i : Fin d, ‖u i‖ ^ 2 := by
  refine hasSum_le (fun k ↦ ?_) (hasSum_sum fun i _ ↦ (lerayProj L s u i).hasSum_norm_sq)
    (hasSum_sum fun i _ ↦ (u i).hasSum_norm_sq)
  simp_rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (boxVol_pos L).le (Real.rpow_nonneg (by linarith [freqSq_nonneg L k]) _))
  by_cases hk : k = 0
  · subst hk; simp
  · have hfq : 0 < freqSq L k := freqSq_pos_of_ne_zero L hk
    let q := freqSq L k; let S : ℂ := ∑ j : Fin d, (freq L k j : ℂ) * (u j).coeff k
    have hpt (i : Fin d) : ‖(lerayProj L s u i).coeff k‖ ^ 2 =
        Complex.normSq ((u i).coeff k) -
          2 * q⁻¹ * (((freq L k i : ℂ) * (u i).coeff k) * starRingEnd ℂ S).re +
          (freq L k i / q) ^ 2 * Complex.normSq S := by
      rw [lerayProj_coeff, ite_eq_right_iff.2 (fun h0 ↦ absurd h0 hk),
        ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_mul,
        Complex.normSq_ofReal, sq, map_mul, Complex.conj_ofReal]
      have hre : ((u i).coeff k * ((freq L k i / q : ℝ) * starRingEnd ℂ S)).re =
          q⁻¹ * (((freq L k i : ℂ) * (u i).coeff k) * starRingEnd ℂ S).re := by
        rw [← Complex.re_ofReal_mul]; congr 1; push_cast; rw [div_eq_mul_inv]; ring
      rw [hre]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Complex.re_sum]
    have hre_sum : (∑ i, ((freq L k i : ℂ) * (u i).coeff k) * starRingEnd ℂ S).re =
        Complex.normSq S := by
      rw [← Finset.sum_mul]
      exact show (S * starRingEnd ℂ S).re = _ by rw [Complex.mul_conj, Complex.ofReal_re]
    have hsq_sum : (∑ i : Fin d, (freq L k i / q) ^ 2) = q⁻¹ := by
      simp_rw [div_pow, ← Finset.sum_div, ← freqSq_def]
      rw [show q = freqSq L k from rfl, sq, ← div_div, div_self hfq.ne', one_div]
    simp_rw [hre_sum, hsq_sum, Complex.normSq_eq_norm_sq]
    linarith [mul_nonneg (inv_nonneg.2 hfq.le) (sq_nonneg ‖S‖)]

theorem div_lerayProj (L : Fin d → ℝ) (h : t + 1 ≤ s)
    (u : Fin d → RealPeriodicBoxSobolev L s) :
    ∑ i : Fin d, realPartialDeriv L h i (lerayProj L s u i) = 0 := r_ext fun k ↦ by
  rw [RealPeriodicBoxSobolev.sum_coeff, RealPeriodicBoxSobolev.zero_coeff]
  by_cases hk : k = 0
  · subst hk; simp
  · have hfq : (freqSq L k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (freqSq_pos_of_ne_zero L hk).ne'
    simp_rw [realPartialDeriv_coeff, lerayProj_coeff, ite_eq_right_iff.2 (fun h0 ↦ absurd h0 hk)]
    have hfact (i : Fin d) : Complex.I * (freq L k i : ℂ) * ((u i).coeff k -
          ((freq L k i / freqSq L k : ℝ) : ℂ) * ∑ j, (freq L k j : ℂ) * (u j).coeff k) =
        Complex.I * ((freq L k i : ℂ) * (u i).coeff k - ((freq L k i : ℂ) ^ 2 /
          (freqSq L k : ℂ)) * ∑ j, (freq L k j : ℂ) * (u j).coeff k) := by push_cast; ring
    simp_rw [hfact, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
      ← Complex.ofReal_pow, ← Complex.ofReal_sum, ← freqSq_def, div_self hfq, one_mul, sub_self,
      MulZeroClass.mul_zero]

theorem lerayProj_grad_eq_zero (L : Fin d → ℝ) {s r : ℝ} (h : s + 1 ≤ r)
    (η : RealPeriodicBoxSobolev L r) :
    lerayProj L s (fun i ↦ realPartialDeriv L h i η) = 0 := funext fun i ↦ r_ext fun k ↦ by
  rw [Pi.zero_apply, RealPeriodicBoxSobolev.zero_coeff, lerayProj_coeff]
  by_cases hk : k = 0
  · subst hk; simp
  · have hfq : (freqSq L k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (freqSq_pos_of_ne_zero L hk).ne'
    simp only [ite_eq_right_iff.2 (fun h0 ↦ absurd h0 hk), realPartialDeriv_coeff]
    have hterm (j : Fin d) : (freq L k j : ℂ) * (Complex.I * (freq L k j : ℂ) * η.coeff k) =
        (freq L k j : ℂ) ^ 2 * (Complex.I * η.coeff k) := by ring
    simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_pow, ← Complex.ofReal_sum, ← freqSq_def]
    push_cast; rw [div_eq_mul_inv]
    calc Complex.I * (freq L k i : ℂ) * η.coeff k -
          (freq L k i : ℂ) * (freqSq L k : ℂ)⁻¹ * ((freqSq L k : ℂ) * (Complex.I * η.coeff k)) =
        Complex.I * (freq L k i : ℂ) * η.coeff k * (1 - (freqSq L k : ℂ)⁻¹ * (freqSq L k : ℂ)) :=
        by ring
      _ = 0 := by rw [inv_mul_cancel₀ hfq, sub_self, MulZeroClass.mul_zero]

/-- **Helmholtz-Hodge decomposition**: `u - ℙ u = ∇ Δ⁻¹ (∇ · u)`. -/
theorem id_sub_lerayProj_eq_grad_invLaplacian_div (L : Fin d → ℝ) (ht1 : t + 1 ≤ s)
    (ht2 : s ≤ t + 1) (u : Fin d → RealPeriodicBoxSobolev L s) :
    u - lerayProj L s u = fun i ↦
      realPartialDeriv L (show s + 1 ≤ t + 2 by linarith) i
        (invLaplacian L (le_refl (t + 2))
          ⟨∑ j : Fin d, realPartialDeriv L ht1 j (u j),
            Submodule.sum_mem _ fun j _ ↦ realPartialDeriv_mem_zeroMeanSubmodule L ht1 j (u j)⟩ :
          RealPeriodicBoxSobolev L (t + 2)) := funext fun i ↦ r_ext fun k ↦ by
  rw [Pi.sub_apply, RealPeriodicBoxSobolev.sub_coeff, lerayProj_coeff, realPartialDeriv_coeff,
    invLaplacian_coeff, RealPeriodicBoxSobolev.sum_coeff]
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [ite_eq_right_iff.2 (fun h0 ↦ absurd h0 hk), realPartialDeriv_coeff]
    have hsum : ∑ j : Fin d, Complex.I * (freq L k j : ℂ) * (u j).coeff k =
        Complex.I * ∑ j : Fin d, (freq L k j : ℂ) * (u j).coeff k := by
      simp_rw [_root_.mul_assoc, ← Finset.mul_sum]
    rw [hsum]; push_cast; rw [div_eq_mul_inv]
    calc (u i).coeff k - ((u i).coeff k - (freq L k i : ℂ) * (freqSq L k : ℂ)⁻¹ *
          ∑ j : Fin d, (freq L k j : ℂ) * (u j).coeff k) =
        -((Complex.I * Complex.I) * ((freq L k i : ℂ) * (freqSq L k : ℂ)⁻¹ *
          ∑ j : Fin d, (freq L k j : ℂ) * (u j).coeff k)) := by simp
      _ = Complex.I * (freq L k i : ℂ) * (-((freqSq L k : ℂ)⁻¹) *
          (Complex.I * ∑ j : Fin d, (freq L k j : ℂ) * (u j).coeff k)) := by ring

theorem lerayProj_realInclusion (L : Fin d → ℝ) (h : t ≤ s)
    (u : Fin d → RealPeriodicBoxSobolev L s) (i : Fin d) :
    realInclusion h (lerayProj L s u i) =
      lerayProj L t (fun j ↦ realInclusion h (u j)) i := r_ext fun _ ↦ by simp

/-- **Mixed-parity invariance of the Leray projection**: if `u j ∈ oddInCoord L s j` and
`u i ∈ evenInCoord L s j` for all `i ≠ j`, then `lerayProj L s u` preserves this mixed parity. -/
theorem lerayProj_mixedParity (L : Fin d → ℝ) (s : ℝ) (j : Fin d)
    {u : Fin d → RealPeriodicBoxSobolev L s} (hj : u j ∈ oddInCoord L s j)
    (hi : ∀ i, i ≠ j → u i ∈ evenInCoord L s j) :
    lerayProj L s u j ∈ oddInCoord L s j ∧
      ∀ i, i ≠ j → lerayProj L s u i ∈ evenInCoord L s j := by
  refine ⟨?_, fun i hij ↦ ?_⟩ <;> rw [lerayProj_apply]
  · refine Submodule.add_mem _ hj (Submodule.sum_mem _ fun m _ ↦ ?_)
    rcases eq_or_ne m j with rfl | hm
    · exact rieszTransform_mem_oddInCoord_of_even L s m
        (rieszTransform_mem_evenInCoord_of_odd L s m hj)
    · exact rieszTransform_mem_oddInCoord_of_even L s j
        (rieszTransform_mem_evenInCoord_of_ne L s hm.symm (hi m hm))
  · refine Submodule.add_mem _ (hi i hij) (Submodule.sum_mem _ fun m _ ↦ ?_)
    rcases eq_or_ne m j with rfl | hm
    · exact rieszTransform_mem_evenInCoord_of_ne L s hij.symm
        (rieszTransform_mem_evenInCoord_of_odd L s m hj)
    · exact rieszTransform_mem_evenInCoord_of_ne L s hij.symm
        (rieszTransform_mem_evenInCoord_of_ne L s hm.symm (hi m hm))
end RieszAndLeray

/-! ### 4. Tame `Hˢ × Hᵗ → Hᵗ` Product Estimate and Leibniz Rule -/

section TameHsHtAndLeibniz
variable {d : ℕ} {L : Fin d → ℝ} {r s t : ℝ}

private def shiftByWeight (u : PeriodicBoxSobolev L s) : PeriodicBoxSobolev L (s - t) where
  coeff k := ((sobolevWeight L t k : ℝ) : ℂ) * u.coeff k
  memℓp := by
    convert u.memℓp using 1; ext k
    rw [Complex.real_smul, Complex.real_smul, normWeight_def, normWeight_def, Complex.ofReal_mul,
      Complex.ofReal_mul, _root_.mul_assoc (Real.sqrt (boxVol L) : ℂ),
      _root_.mul_assoc (Real.sqrt (boxVol L) : ℂ),
      ← _root_.mul_assoc (sobolevWeight L (s - t) k : ℂ), ← Complex.ofReal_mul,
      ← sobolevWeight_add, sub_add_cancel]

private theorem norm_shiftByWeight (u : PeriodicBoxSobolev L s) :
    ‖shiftByWeight (t := t) u‖ = ‖u‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  refine (hasSum_sq_normWeight_mul_norm_coeff (shiftByWeight (t := t) u)).unique ?_
  convert hasSum_sq_normWeight_mul_norm_coeff u using 2 with k
  change (normWeight L (s - t) k * ‖((sobolevWeight L t k : ℝ) : ℂ) * u.coeff k‖) ^ 2 =
    (normWeight L s k * ‖u.coeff k‖) ^ 2
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sobolevWeight_nonneg L t k),
    ← _root_.mul_assoc, normWeight_def, normWeight_def, _root_.mul_assoc (Real.sqrt (boxVol L)),
    ← sobolevWeight_add, sub_add_cancel]

private theorem summable_sobolevWeight_mul_norm_coeff (hst : t + (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev L s) : Summable fun k ↦ sobolevWeight L t k * ‖u.coeff k‖ := by
  refine (summable_norm_coeff (lt_sub_iff_add_lt'.2 hst) (shiftByWeight (t := t) u)).congr
    fun k ↦ ?_
  change ‖((sobolevWeight L t k : ℝ) : ℂ) * u.coeff k‖ = sobolevWeight L t k * ‖u.coeff k‖
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sobolevWeight_nonneg L t k)]

private theorem tsum_sobolevWeight_mul_norm_coeff_le (hst : t + (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev L s) :
    ∑' k, sobolevWeight L t k * ‖u.coeff k‖ ≤ embeddingConst L (s - t) * ‖u‖ := by
  have h := tsum_norm_coeff_le (lt_sub_iff_add_lt'.2 hst) (shiftByWeight (t := t) u)
  rw [norm_shiftByWeight] at h; refine (le_of_eq (tsum_congr fun k ↦ ?_)).trans h
  change sobolevWeight L t k * ‖u.coeff k‖ = ‖((sobolevWeight L t k : ℝ) : ℂ) * u.coeff k‖
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sobolevWeight_nonneg L t k)]

private theorem summable_coeff_mul_sub_ht (ht : 0 ≤ t) (hst : t + (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev L s) (v : PeriodicBoxSobolev L t) (k : Fin d → ℤ) :
    Summable fun m ↦ u.coeff m * v.coeff (k - m) := by
  have hu : Summable fun m ↦ ‖u.coeff m‖ :=
    (summable_sobolevWeight_mul_norm_coeff hst u).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun m ↦ le_mul_of_one_le_left (norm_nonneg _) (one_le_sobolevWeight L ht m)
  have hv (m : Fin d → ℤ) : ‖v.coeff (k - m)‖ ≤ (Real.sqrt (boxVol L))⁻¹ * ‖v‖ := by
    rw [le_inv_mul_iff₀ (Real.sqrt_pos.2 (boxVol_pos L))]
    refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (norm_coeff_le v (k - m))
    rw [normWeight_def]; exact le_mul_of_one_le_right (Real.sqrt_nonneg _)
      (one_le_sobolevWeight L ht _)
  exact (hu.mul_right ((Real.sqrt (boxVol L))⁻¹ * ‖v‖)).of_norm_bounded fun m ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hv m) (norm_nonneg _)

private theorem tsum_sq_conv_ht_enorm_le (ht : 0 ≤ t) (hst : t + (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev L s) (v : PeriodicBoxSobolev L t) :
    ∑' k, (ENNReal.ofReal (normWeight L t k) * ‖∑' m, u.coeff m * v.coeff (k - m)‖ₑ) ^ 2 ≤
      ENNReal.ofReal (((2 : ℝ) ^ (t / 2) * embeddingConst L (s - t) * ‖u‖ * ‖v‖) ^ 2) := by
  let α : (Fin d → ℤ) → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (sobolevWeight L t m * ‖u.coeff m‖)
  let β : (Fin d → ℤ) → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (normWeight L t n * ‖v.coeff n‖)
  have hα : ∑' m, α m ≤ ENNReal.ofReal (embeddingConst L (s - t) * ‖u‖) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ mul_nonneg (sobolevWeight_nonneg L _ _) (norm_nonneg _))
      (summable_sobolevWeight_mul_norm_coeff hst u)]
    exact ENNReal.ofReal_le_ofReal (tsum_sobolevWeight_mul_norm_coeff_le hst u)
  have hβ : ∑' n, β n ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := by
    have hs := hasSum_sq_normWeight_mul_norm_coeff v
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs.summable]
    exact tsum_congr fun n ↦
      (ENNReal.ofReal_pow (mul_nonneg (normWeight_nonneg L _ _) (norm_nonneg _)) 2).symm
  have hpt (k : Fin d → ℤ) :
      ENNReal.ofReal (normWeight L t k) * ‖∑' m, u.coeff m * v.coeff (k - m)‖ₑ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (t / 2)) * (α ⋆ᵣ₊ β) k := by
    have hconv : (α ⋆ᵣ₊ β) k = ∑' m, α m * β (k - m) := by
      rw [DiscreteConvolution.addRingConvolution_eq_tsum_sub, ← (Equiv.subLeft k).tsum_eq]; simp
    rw [hconv, ← ENNReal.tsum_mul_left]
    refine (mul_le_mul_right eNorm_tsum_le_tsum_eNorm _).trans ?_
    rw [← ENNReal.tsum_mul_left]; refine _root_.tsum_le_tsum fun m ↦ ?_
    simp only [α, β, ← ofReal_norm]
    rw [← ENNReal.ofReal_mul (normWeight_nonneg L t k),
      ← ENNReal.ofReal_mul (mul_nonneg (sobolevWeight_nonneg L t m) (norm_nonneg _)),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_; rw [norm_mul, normWeight_def, normWeight_def]
    have hpe := mul_le_mul_of_nonneg_left
      (by simpa only [add_sub_cancel] using sobolevWeight_add_le L ht m (k - m))
      (Real.sqrt_nonneg (boxVol L))
    exact (mul_le_mul_of_nonneg_right hpe (by positivity)).trans_eq (by ring)
  calc ∑' k, (ENNReal.ofReal (normWeight L t k) * ‖∑' m, u.coeff m * v.coeff (k - m)‖ₑ) ^ 2
        ≤ ∑' k, (ENNReal.ofReal ((2 : ℝ) ^ (t / 2)) * (α ⋆ᵣ₊ β) k) ^ 2 :=
      _root_.tsum_le_tsum fun k ↦ pow_le_pow_left (hpt k) 2
    _ = ENNReal.ofReal ((2 : ℝ) ^ (t / 2)) ^ 2 * ∑' k, (α ⋆ᵣ₊ β) k ^ 2 := by
      simp_rw [mul_pow, ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (t / 2)) ^ 2 * ((∑' m, α m) ^ 2 * ∑' n, β n ^ 2) :=
      mul_le_mul_right (DiscreteConvolution.tsum_addRingConvolution_sq_le' α β) _
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (t / 2)) ^ 2 *
          (ENNReal.ofReal (embeddingConst L (s - t) * ‖u‖) ^ 2 * ENNReal.ofReal (‖v‖ ^ 2)) := by
      rw [hβ]; gcongr
    _ = ENNReal.ofReal (((2 : ℝ) ^ (t / 2) * embeddingConst L (s - t) * ‖u‖ * ‖v‖) ^ 2) := by
      rw [← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_pow (mul_nonneg (embeddingConst_nonneg L _) (norm_nonneg _)),
        ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1; ring

private def mulHsHtAux (ht : 0 ≤ t) (hst : t + (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev L s) (v : PeriodicBoxSobolev L t) : PeriodicBoxSobolev L t where
  coeff k := ∑' m : Fin d → ℤ, u.coeff m * v.coeff (k - m)
  memℓp := by
    rw [memℓp_gen_iff (by norm_num)]
    have hle : ∑' k, ENNReal.ofReal ((normWeight L t k *
        ‖∑' m, u.coeff m * v.coeff (k - m)‖) ^ 2) ≤
        ENNReal.ofReal (((2 : ℝ) ^ (t / 2) * embeddingConst L (s - t) * ‖u‖ * ‖v‖) ^ 2) := by
      refine (le_of_eq (tsum_congr fun k ↦ ?_)).trans (tsum_sq_conv_ht_enorm_le ht hst u v)
      rw [ENNReal.ofReal_pow (mul_nonneg (normWeight_nonneg L t k) (norm_nonneg _)),
        ENNReal.ofReal_mul (normWeight_nonneg L t k), ofReal_norm]
    have hsum := (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)).congr
      fun _ ↦ ENNReal.toReal_ofReal (sq_nonneg _)
    convert hsum using 1; ext k
    simp [ENNReal.toReal_ofNat, abs_of_nonneg (normWeight_nonneg L t k)]

private theorem norm_mulHsHtAux_le (ht : 0 ≤ t) (hst : t + (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev L s) (v : PeriodicBoxSobolev L t) :
    ‖mulHsHtAux ht hst u v‖ ≤ (2 : ℝ) ^ (t / 2) * embeddingConst L (s - t) * ‖u‖ * ‖v‖ := by
  have hsq : ENNReal.ofReal (‖mulHsHtAux ht hst u v‖ ^ 2) ≤
      ENNReal.ofReal (((2 : ℝ) ^ (t / 2) * embeddingConst L (s - t) * ‖u‖ * ‖v‖) ^ 2) := by
    have h0 := hasSum_sq_normWeight_mul_norm_coeff (mulHsHtAux ht hst u v)
    rw [← h0.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) h0.summable]
    refine (le_of_eq (tsum_congr fun k ↦ ?_)).trans (tsum_sq_conv_ht_enorm_le ht hst u v)
    rw [ENNReal.ofReal_pow (mul_nonneg (normWeight_nonneg L t k) (norm_nonneg _)),
      ENNReal.ofReal_mul (normWeight_nonneg L t k), ofReal_norm]; rfl
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (mul_nonneg
    (mul_nonneg (by positivity) (embeddingConst_nonneg _ _)) (norm_nonneg _)) (norm_nonneg _))
    two_ne_zero).1 ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 hsq)

/-- Tame complex bilinear product `Hˢ × Hᵗ → Hᵗ` for `0 ≤ t` and `t + d / 2 < s`. -/
def mulHsHt (ht : 0 ≤ t) (hst : t + (d : ℝ) / 2 < s) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L t →L[ℂ] PeriodicBoxSobolev L t :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ mulHsHtAux ht hst u v
          map_add' := fun v w ↦ PeriodicBoxSobolev.ext <| funext fun k ↦ by
            change (∑' m, u.coeff m * (v.coeff (k - m) + w.coeff (k - m))) =
              (∑' m, u.coeff m * v.coeff (k - m)) + ∑' m, u.coeff m * w.coeff (k - m)
            simp_rw [_root_.mul_add]; exact (summable_coeff_mul_sub_ht ht hst u v k).tsum_add
              (summable_coeff_mul_sub_ht ht hst u w k)
          map_smul' := fun c v ↦ PeriodicBoxSobolev.ext <| funext fun k ↦ by
            change (∑' m, u.coeff m * (c * v.coeff (k - m))) =
              c * ∑' m, u.coeff m * v.coeff (k - m)
            simp_rw [mul_left_comm, tsum_mul_left] }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ PeriodicBoxSobolev.ext <| funext fun k ↦ by
        change (∑' m, (u₁.coeff m + u₂.coeff m) * v.coeff (k - m)) =
          (∑' m, u₁.coeff m * v.coeff (k - m)) + ∑' m, u₂.coeff m * v.coeff (k - m)
        simp_rw [_root_.add_mul]; exact (summable_coeff_mul_sub_ht ht hst u₁ v k).tsum_add
          (summable_coeff_mul_sub_ht ht hst u₂ v k)
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ PeriodicBoxSobolev.ext <| funext fun k ↦ by
        change (∑' m, (c * u.coeff m) * v.coeff (k - m)) = c * ∑' m, u.coeff m * v.coeff (k - m)
        simp_rw [_root_.mul_assoc, tsum_mul_left] }
    ((2 : ℝ) ^ (t / 2) * embeddingConst L (s - t)) (norm_mulHsHtAux_le ht hst)

theorem mulHsHt_def (ht : 0 ≤ t) (hst : t + (d : ℝ) / 2 < s) (u : PeriodicBoxSobolev L s)
    (v : PeriodicBoxSobolev L t) :
    (mulHsHt ht hst u v).coeff = fun k ↦ ∑' m : Fin d → ℤ, u.coeff m * v.coeff (k - m) := by rfl
@[simp] theorem mulHsHt_coeff (ht : 0 ≤ t) (hst : t + (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev L s) (v : PeriodicBoxSobolev L t) (k : Fin d → ℤ) :
    (mulHsHt ht hst u v).coeff k = ∑' m : Fin d → ℤ, u.coeff m * v.coeff (k - m) := by rfl
theorem norm_mulHsHt_le (ht : 0 ≤ t) (hst : t + (d : ℝ) / 2 < s) (u : PeriodicBoxSobolev L s)
    (v : PeriodicBoxSobolev L t) :
    ‖mulHsHt ht hst u v‖ ≤ (2 : ℝ) ^ (t / 2) * embeddingConst L (s - t) * ‖u‖ * ‖v‖ :=
  norm_mulHsHtAux_le ht hst u v
theorem conj_mulHsHt (ht : 0 ≤ t) (hst : t + (d : ℝ) / 2 < s) (u : PeriodicBoxSobolev L s)
    (v : PeriodicBoxSobolev L t) :
    conj (mulHsHt ht hst u v) = mulHsHt ht hst (conj u) (conj v) := by
  ext k; simp only [conj_coeff, mulHsHt_coeff]
  rw [← Complex.conjCLE_apply, Complex.conjCLE.map_tsum, ← (Equiv.neg (Fin d → ℤ)).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.neg_apply, Complex.conjCLE_apply, map_mul]; congr 2; abel_nf

/-- Complex **Leibniz rule** for `partialDerivLe` and `mulHsHt`. -/
theorem partialDerivLe_mulHsHt (ht : 0 ≤ t) (htr : t + 1 ≤ r) (hrs : t + 1 + (d : ℝ) / 2 < s)
    (j : Fin d) (u : PeriodicBoxSobolev L s) (v : PeriodicBoxSobolev L r) :
    partialDerivLe L le_rfl j (mulHsHt (add_nonneg ht zero_le_one) hrs u (inclusion htr v)) =
      mulHsHt ht (lt_sub_iff_add_lt.2 (by linarith))
          (partialDerivLe L (sub_add_cancel s 1).le j u)
          (inclusion ((le_add_of_nonneg_right zero_le_one).trans htr) v) +
        mulHsHt ht (lt_of_le_of_lt (by linarith) hrs) u (partialDerivLe L htr j v) := by
  have hs1 : t + (d : ℝ) / 2 < s - 1 := lt_sub_iff_add_lt.2 (by linarith)
  have hs0 : t + (d : ℝ) / 2 < s := lt_of_le_of_lt (by linarith) hrs
  have htr0 : t ≤ r := (le_add_of_nonneg_right zero_le_one).trans htr
  ext k; simp only [partialDerivLe_coeff, mulHsHt_coeff, inclusion_coeff, add_coeff]
  have hS1 := summable_coeff_mul_sub_ht ht hs1 (partialDerivLe L (sub_add_cancel s 1).le j u)
    (inclusion htr0 v) k
  have hS2 := summable_coeff_mul_sub_ht ht hs0 u (partialDerivLe L htr j v) k
  simp only [partialDerivLe_coeff, inclusion_coeff] at hS1 hS2
  rw [← hS1.tsum_add hS2, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hfreq : freq L k j = freq L m j + freq L (k - m) j := by rw [← freq_add, add_sub_cancel]
  rw [hfreq, Complex.ofReal_add]; ring

/-- Tame real bilinear product `Hˢ(Ω; ℝ) →L[ℝ] Hᵗ(Ω; ℝ) →L[ℝ] Hᵗ(Ω; ℝ)`
(`0 ≤ t`, `t + d / 2 < s`). -/
def realMulHsHt (ht : 0 ≤ t) (hst : t + (d : ℝ) / 2 < s) :
    RealPeriodicBoxSobolev L s →L[ℝ] RealPeriodicBoxSobolev L t →L[ℝ]
      RealPeriodicBoxSobolev L t :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟨mulHsHt ht hst u.toComplex v.toComplex, by
            rw [conj_mulHsHt, u.conj_toComplex, v.conj_toComplex]⟩
          map_add' := fun _ _ ↦ RealPeriodicBoxSobolev.ext (map_add _ _ _)
          map_smul' := fun c v ↦ RealPeriodicBoxSobolev.ext <| by
            change mulHsHt ht hst u.toComplex (c • v.toComplex) =
              c • mulHsHt ht hst u.toComplex v.toComplex
            rw [← Complex.coe_smul, map_smul, Complex.coe_smul] }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ RealPeriodicBoxSobolev.ext <| by
        change mulHsHt ht hst (u₁.toComplex + u₂.toComplex) v.toComplex =
          mulHsHt ht hst u₁.toComplex v.toComplex + mulHsHt ht hst u₂.toComplex v.toComplex
        rw [map_add, add_apply]
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ RealPeriodicBoxSobolev.ext <| by
        change mulHsHt ht hst (c • u.toComplex) v.toComplex =
          c • mulHsHt ht hst u.toComplex v.toComplex
        rw [← Complex.coe_smul, map_smul, smul_apply, Complex.coe_smul] }
    ((2 : ℝ) ^ (t / 2) * embeddingConst L (s - t)) fun u v ↦
      norm_mulHsHt_le ht hst u.toComplex v.toComplex

theorem realMulHsHt_def (ht : 0 ≤ t) (hst : t + (d : ℝ) / 2 < s)
    (u : RealPeriodicBoxSobolev L s) (v : RealPeriodicBoxSobolev L t) :
    (realMulHsHt ht hst u v).toComplex = mulHsHt ht hst u.toComplex v.toComplex := by rfl
@[simp] theorem toComplex_realMulHsHt (ht : 0 ≤ t) (hst : t + (d : ℝ) / 2 < s)
    (u : RealPeriodicBoxSobolev L s) (v : RealPeriodicBoxSobolev L t) :
    (realMulHsHt ht hst u v).toComplex = mulHsHt ht hst u.toComplex v.toComplex := by rfl
@[simp] theorem realMulHsHt_coeff (ht : 0 ≤ t) (hst : t + (d : ℝ) / 2 < s)
    (u : RealPeriodicBoxSobolev L s) (v : RealPeriodicBoxSobolev L t) (k : Fin d → ℤ) :
    (realMulHsHt ht hst u v).coeff k = ∑' m : Fin d → ℤ, u.coeff m * v.coeff (k - m) := by
  simp only [RealPeriodicBoxSobolev.coeff_def, toComplex_realMulHsHt, mulHsHt_coeff]
theorem norm_realMulHsHt_le (ht : 0 ≤ t) (hst : t + (d : ℝ) / 2 < s)
    (u : RealPeriodicBoxSobolev L s) (v : RealPeriodicBoxSobolev L t) :
    ‖realMulHsHt ht hst u v‖ ≤ (2 : ℝ) ^ (t / 2) * embeddingConst L (s - t) * ‖u‖ * ‖v‖ :=
  norm_mulHsHt_le ht hst u.toComplex v.toComplex
theorem realMulHsHt_realConst_left (ht : 0 ≤ t) (hst : t + (d : ℝ) / 2 < s) (c : ℝ)
    (v : RealPeriodicBoxSobolev L t) : realMulHsHt ht hst (realConst L s c) v = c • v :=
  r_ext fun k ↦ by
    rw [realMulHsHt_coeff, RealPeriodicBoxSobolev.smul_coeff,
      tsum_eq_single (0 : Fin d → ℤ) fun m hm ↦ by simp [hm]]; simp
theorem realInclusion_realMulHsHt (hr : 0 ≤ r) (hrt : r ≤ t) (ht : 0 ≤ t)
    (hst : t + (d : ℝ) / 2 < s) (hrs : r + (d : ℝ) / 2 < s)
    (u : RealPeriodicBoxSobolev L s) (v : RealPeriodicBoxSobolev L t) :
    realInclusion hrt (realMulHsHt ht hst u v) = realMulHsHt hr hrs u (realInclusion hrt v) :=
  r_ext fun _ ↦ by simp
theorem realMulHsHt_eq_realMul (ht : 0 ≤ t) (hst : t + (d : ℝ) / 2 < s) (hts : t ≤ s)
    (hs : (d : ℝ) / 2 < s) (u v : RealPeriodicBoxSobolev L s) :
    realMulHsHt ht hst u (realInclusion hts v) = realInclusion hts (realMul hs u v) :=
  r_ext fun _ ↦ by simp
theorem realMulHsHt_eq_realMulL2 (hs : (d : ℝ) / 2 < s) (hs0 : 0 + (d : ℝ) / 2 < s)
    (u : RealPeriodicBoxSobolev L s) (v : RealPeriodicBoxSobolev L 0) :
    realMulHsHt le_rfl hs0 u v = realMulL2 hs u v := r_ext fun _ ↦ by simp

theorem reflectCoord_realMulHsHt (ht : 0 ≤ t) (hst : t + (d : ℝ) / 2 < s) (j : Fin d)
    (u : RealPeriodicBoxSobolev L s) (v : RealPeriodicBoxSobolev L t) :
    reflectCoord j (realMulHsHt ht hst u v) =
      realMulHsHt ht hst (reflectCoord j u) (reflectCoord j v) := by
  let flip : (Fin d → ℤ) ≃ (Fin d → ℤ) :=
    { toFun := fun k ↦ Function.update k j (-k j)
      invFun := fun k ↦ Function.update k j (-k j)
      left_inv := fun k ↦ by ext i; by_cases hi : i = j <;> simp [hi]
      right_inv := fun k ↦ by ext i; by_cases hi : i = j <;> simp [hi] }
  have hsub (k m : Fin d → ℤ) : flip k - flip m = flip (k - m) := by
    ext i; by_cases hi : i = j <;> simp [flip, hi, sub_eq_add_neg, add_comm]
  refine r_ext fun k ↦ ?_; simp only [reflectCoord_coeff, realMulHsHt_coeff]
  rw [← flip.tsum_eq]; refine tsum_congr fun m ↦ ?_
  change u.coeff (flip m) * v.coeff (flip k - flip m) = u.coeff (flip m) * v.coeff (flip (k - m))
  rw [hsub]

theorem realMulHsHt_mem_evenInCoord_of_even_even (ht : 0 ≤ t) (hst : t + (d : ℝ) / 2 < s)
    {j : Fin d} {u : RealPeriodicBoxSobolev L s} {v : RealPeriodicBoxSobolev L t}
    (hu : u ∈ evenInCoord L s j) (hv : v ∈ evenInCoord L t j) :
    realMulHsHt ht hst u v ∈ evenInCoord L t j := by
  rw [mem_evenInCoord_iff, reflectCoord_realMulHsHt, mem_evenInCoord_iff.1 hu,
    mem_evenInCoord_iff.1 hv]
theorem realMulHsHt_mem_evenInCoord_of_odd_odd (ht : 0 ≤ t) (hst : t + (d : ℝ) / 2 < s)
    {j : Fin d} {u : RealPeriodicBoxSobolev L s} {v : RealPeriodicBoxSobolev L t}
    (hu : u ∈ oddInCoord L s j) (hv : v ∈ oddInCoord L t j) :
    realMulHsHt ht hst u v ∈ evenInCoord L t j := by
  simp only [mem_evenInCoord_iff, reflectCoord_realMulHsHt, mem_oddInCoord_iff.1 hu,
    mem_oddInCoord_iff.1 hv, map_neg, neg_apply, neg_neg]
theorem realMulHsHt_mem_oddInCoord_of_even_odd (ht : 0 ≤ t) (hst : t + (d : ℝ) / 2 < s)
    {j : Fin d} {u : RealPeriodicBoxSobolev L s} {v : RealPeriodicBoxSobolev L t}
    (hu : u ∈ evenInCoord L s j) (hv : v ∈ oddInCoord L t j) :
    realMulHsHt ht hst u v ∈ oddInCoord L t j := by
  rw [mem_oddInCoord_iff, reflectCoord_realMulHsHt, mem_evenInCoord_iff.1 hu,
    mem_oddInCoord_iff.1 hv, map_neg]
theorem realMulHsHt_mem_oddInCoord_of_odd_even (ht : 0 ≤ t) (hst : t + (d : ℝ) / 2 < s)
    {j : Fin d} {u : RealPeriodicBoxSobolev L s} {v : RealPeriodicBoxSobolev L t}
    (hu : u ∈ oddInCoord L s j) (hv : v ∈ evenInCoord L t j) :
    realMulHsHt ht hst u v ∈ oddInCoord L t j := by
  simp only [mem_oddInCoord_iff, reflectCoord_realMulHsHt, mem_oddInCoord_iff.1 hu,
    mem_evenInCoord_iff.1 hv, map_neg, neg_apply]

/-- **Real Leibniz rule**: `∂_j (u * v) = (∂_j u) * v + u * (∂_j v)`
for `0 ≤ t`, `t + 1 ≤ r`, `t + 1 + d / 2 < s`. -/
theorem realPartialDeriv_realMulHsHt (ht : 0 ≤ t) (htr : t + 1 ≤ r)
    (hrs : t + 1 + (d : ℝ) / 2 < s) (j : Fin d) (u : RealPeriodicBoxSobolev L s)
    (v : RealPeriodicBoxSobolev L r) :
    realPartialDeriv L le_rfl j (realMulHsHt (add_nonneg ht zero_le_one) hrs u
        (realInclusion htr v)) =
      realMulHsHt ht (lt_sub_iff_add_lt.2 (by linarith))
          (realPartialDeriv L (sub_add_cancel s 1).le j u)
          (realInclusion ((le_add_of_nonneg_right zero_le_one).trans htr) v) +
        realMulHsHt ht (lt_of_le_of_lt (by linarith) hrs) u (realPartialDeriv L htr j v) := by
  apply RealPeriodicBoxSobolev.ext
  simpa only [toComplex_realPartialDeriv, toComplex_realMulHsHt, toComplex_realInclusion,
    toComplex_add] using partialDerivLe_mulHsHt ht htr hrs j u.toComplex v.toComplex

/-- Variant of the real Leibniz rule when `r + d / 2 < s`. -/
theorem realPartialDeriv_realMulHsHt_of_le (ht : 0 ≤ t) (htr : t + 1 ≤ r)
    (hrs : r + (d : ℝ) / 2 < s) (j : Fin d) (u : RealPeriodicBoxSobolev L s)
    (v : RealPeriodicBoxSobolev L r) :
    realPartialDeriv L htr j (realMulHsHt (le_trans (add_nonneg ht zero_le_one) htr) hrs u v) =
      realMulHsHt ht (lt_sub_iff_add_lt.2 (by linarith))
          (realPartialDeriv L (sub_add_cancel s 1).le j u)
          (realInclusion ((le_add_of_nonneg_right zero_le_one).trans htr) v) +
        realMulHsHt ht (lt_of_le_of_lt (by linarith) hrs) u (realPartialDeriv L htr j v) := by
  have h1 : t + 1 + (d : ℝ) / 2 < s := by linarith
  have hL : realPartialDeriv L htr j
      (realMulHsHt (le_trans (add_nonneg ht zero_le_one) htr) hrs u v) =
      realPartialDeriv L le_rfl j
        (realMulHsHt (add_nonneg ht zero_le_one) h1 u (realInclusion htr v)) :=
    r_ext fun _ ↦ by simp
  rw [hL]; exact realPartialDeriv_realMulHsHt ht htr h1 j u v

end TameHsHtAndLeibniz

end PeriodicBox
