module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Loewner Order Interval Integrals and Positive-Definite Quadratic-Form Sandwiches

For real square matrices equipped with the Loewner partial order and elementwise norm
(`open scoped MatrixOrder Matrix.Norms.Elementwise`), this module establishes foundational
quadratic-form characterizations, congruence monotonicity, Bochner interval-integral preservation
laws on `[0, 1]`, and the sharp positive-definite quadratic-form sandwich inequality used in
self-concordant and strongly self-concordant Newton analyses:

1. **Symmetric Loewner order, congruence, and interval integrals**:
   - Quadratic-form characterization `A ≤ B ↔ ∀ x, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)` for symmetric
     matrices, one-way quadratic-form monotonicity for arbitrary Loewner-ordered matrices, and
     congruence monotonicity `Cᵀ * A * C ≤ Cᵀ * B * C`.
   - Preservation of symmetry, entrywise evaluation, matrix-vector multiplication, quadratic-form
     evaluation, Loewner monotonicity, and positive definiteness under Bochner interval integration
     `∫ t in (0 : ℝ)..1, H t`.
2. **Symmetric positive-definite quadratic-form sandwich**:
   - For positive definite `B` and symmetric `H` satisfying `a • B ≤ H ≤ b • B`, spectral
     diagonalization of `B^(-1/2) * H * B^(-1/2)` yields
     `H * B⁻¹ * H ≤ (max |a| |b|) ^ 2 • B`, specialized to `H = G - B` and `H = G - s • B`
     (`0 < s`).
3. **Non-vacuity and sharpness witnesses on `Fin 2`**:
   - Non-diagonal positive-definite `2 × 2` matrices `B` and `G` attaining quadratic-form equality
     in the sandwich bound along an eigenvector.
   - Non-symmetric `2 × 2` sharpness counterexamples showing that quadratic-form bounds alone fail
     both the Loewner order characterization and the quadratic-form sandwich without symmetry.

## Main declarations

- `Matrix.IsSymm.le_iff_dotProduct_mulVec`, `Matrix.transpose_mul_mul_le_of_le`,
  `Matrix.dotProduct_mulVec_le_of_loewner`.
- `Matrix.isSymm_intervalIntegral`, `Matrix.intervalIntegral_apply`,
  `Matrix.mulVec_intervalIntegral`, `Matrix.dotProduct_mulVec_intervalIntegral`,
  `Matrix.intervalIntegral_mono_loewner`, `Matrix.posDef_intervalIntegral`.
- `Matrix.PosDef.mul_inv_mul_le`, `Matrix.PosDef.sub_mul_inv_mul_sub_le`,
  `Matrix.PosDef.sub_mul_inv_mul_sub_le_of_posDef`,
  `Matrix.PosDef.sub_smul_mul_inv_mul_sub_smul_le`,
  `Matrix.PosDef.sub_smul_mul_inv_mul_sub_smul_le_of_posDef`.
- `Matrix.quadFormSandwich_nonDiag_fin_two`,
  `Matrix.not_transpose_mul_self_le_of_quadForm_bounds_fin_two`,
  `Matrix.not_sub_mul_inv_mul_sub_le_of_not_isSymm_fin_two`.

## References

* Nick Tsipinakis, Panos Parpas, *Convergence rates of Newton's method for strongly
  self-concordant minimization*, arXiv:2507.23558 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Unitary
open scoped MatrixOrder Matrix.Norms.Elementwise

namespace Matrix

/-! ### Symmetric Loewner Order and Congruence Monotonicity -/

section LoewnerQuadForm

variable {ι : Type*} [Fintype ι]

/-- For symmetric real matrices `A` and `B`, `A ≤ B` in the Loewner order holds if and only if
`x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)` for every vector `x : ι → ℝ`. -/
theorem IsSymm.le_iff_dotProduct_mulVec {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    A ≤ B ↔ ∀ x : ι → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) := by
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm]
  refine ⟨fun h x ↦ ?_, fun h ↦ ⟨hB.sub hA, fun x ↦ ?_⟩⟩
  · have hx := h.2 x
    rwa [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] at hx
  · rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg]
    exact h x

/-- Loewner order implies pointwise quadratic-form order: if `A ≤ B`, then
`x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)` for every `x : ι → ℝ`. -/
theorem dotProduct_mulVec_le_of_loewner {A B : Matrix ι ι ℝ} (hAB : A ≤ B) (x : ι → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) := by
  have hx := (Matrix.le_iff.mp hAB).dotProduct_mulVec_nonneg x
  rwa [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] at hx

/-- Congruence preserves the Loewner order on real matrices: if `A ≤ B`, then
`Cᵀ * A * C ≤ Cᵀ * B * C` for every rectangular matrix `C : Matrix ι κ ℝ`. -/
theorem transpose_mul_mul_le_of_le {κ : Type*} [Finite κ] {A B : Matrix ι ι ℝ} (hAB : A ≤ B)
    (C : Matrix ι κ ℝ) :
    Cᵀ * A * C ≤ Cᵀ * B * C := by
  rw [Matrix.le_iff] at hAB ⊢
  have hsub : Cᵀ * B * C - Cᵀ * A * C = Cᴴ * (B - A) * C := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, conjTranspose_eq_transpose_of_trivial]
  exact hsub ▸ hAB.conjTranspose_mul_mul_same C

end LoewnerQuadForm

/-! ### Interval Integrals of Symmetric, Monotone, and Positive-Definite Matrix Curves -/

section IntervalIntegral

variable {ι : Type*} [Fintype ι]

private def entryCLM (i j : ι) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Entrywise evaluation of a Bochner interval integral of a continuous matrix curve on `[0, 1]`. -/
theorem intervalIntegral_apply {H : ℝ → Matrix ι ι ℝ} (hcont : ContinuousOn H (uIcc 0 1))
    (i j : ι) :
    (∫ t in (0 : ℝ)..1, H t) i j = ∫ t in (0 : ℝ)..1, H t i j :=
  ((entryCLM i j).intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume))).symm

/-- Matrix-vector multiplication commutes with Bochner interval integration of continuous matrix
curves on `[0, 1]`. -/
theorem mulVec_intervalIntegral {H : ℝ → Matrix ι ι ℝ} (hcont : ContinuousOn H (uIcc 0 1))
    (x : ι → ℝ) :
    (∫ t in (0 : ℝ)..1, H t) *ᵥ x = ∫ t in (0 : ℝ)..1, H t *ᵥ x := by
  let mulVecCLM : Matrix ι ι ℝ →L[ℝ] (ι → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M *ᵥ x
        map_add' := fun M₁ M₂ ↦ add_mulVec M₁ M₂ x
        map_smul' := fun r M ↦ smul_mulVec r M x }
  exact (mulVecCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume))).symm

/-- Quadratic forms commute with Bochner interval integration of continuous matrix curves on
`[0, 1]`. -/
theorem dotProduct_mulVec_intervalIntegral {H : ℝ → Matrix ι ι ℝ}
    (hcont : ContinuousOn H (uIcc 0 1)) (x : ι → ℝ) :
    x ⬝ᵥ ((∫ t in (0 : ℝ)..1, H t) *ᵥ x) = ∫ t in (0 : ℝ)..1, x ⬝ᵥ (H t *ᵥ x) := by
  let quadCLM : Matrix ι ι ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ x ⬝ᵥ (M *ᵥ x)
        map_add' := fun M₁ M₂ ↦ by rw [add_mulVec, dotProduct_add]
        map_smul' := fun r M ↦ by rw [smul_mulVec, dotProduct_smul, RingHom.id_apply] }
  exact (quadCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume))).symm

/-- The Bochner interval integral `∫ t in (0 : ℝ)..1, H t` of a curve of symmetric real matrices on
`[0, 1]` is symmetric. -/
theorem isSymm_intervalIntegral {H : ℝ → Matrix ι ι ℝ}
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, (H t).IsSymm) :
    (∫ t in (0 : ℝ)..1, H t).IsSymm := by
  let _ : TopologicalSpace (Matrix ι ι ℝ) := PseudoMetricSpace.toUniformSpace.toTopologicalSpace
  rw [intervalIntegral.integral_of_le zero_le_one]
  by_cases hint : IntegrableOn H (Ioc 0 1) volume
  · refine IsSymm.ext fun i j ↦ ?_
    have hcomm (a b : ι) : (∫ t in Ioc 0 1, H t) a b = ∫ t in Ioc 0 1, H t a b :=
      ((entryCLM a b).integral_comp_comm hint).symm
    rw [hcomm j i, hcomm i j]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      (hH t (Ioc_subset_Icc_self ht)).apply i j
  · rw [integral_undef hint]
    exact isSymm_zero

/-- Monotonicity of the Bochner interval integral on `[0, 1]` with respect to the Loewner order. -/
theorem intervalIntegral_mono_loewner {A B : ℝ → Matrix ι ι ℝ}
    (hA : ContinuousOn A (uIcc 0 1)) (hB : ContinuousOn B (uIcc 0 1))
    (hAB : ∀ t ∈ Icc (0 : ℝ) 1, A t ≤ B t) :
    (∫ t in (0 : ℝ)..1, A t) ≤ ∫ t in (0 : ℝ)..1, B t := by
  rw [Matrix.le_iff, ← intervalIntegral.integral_sub hB.intervalIntegrable hA.intervalIntegrable]
  have hsub_cont : ContinuousOn (fun t ↦ B t - A t) (uIcc 0 1) := hB.sub hA
  have hsymm : (∫ t in (0 : ℝ)..1, (B t - A t)).IsSymm :=
    isSymm_intervalIntegral fun t ht ↦
      isHermitian_iff_isSymm.mp (Matrix.le_iff.mp (hAB t ht)).isHermitian
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hsymm) fun x ↦ ?_
  rw [star_trivial, dotProduct_mulVec_intervalIntegral hsub_cont x]
  refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
  simpa only [star_trivial] using (Matrix.le_iff.mp (hAB t ht)).dotProduct_mulVec_nonneg x

/-- If `H : ℝ → Matrix ι ι ℝ` is continuous on `[0, 1]` and positive definite at every
`t ∈ [0, 1]`, then its Bochner interval integral `∫ t in (0 : ℝ)..1, H t` is positive definite. -/
theorem posDef_intervalIntegral {H : ℝ → Matrix ι ι ℝ}
    (hcont : ContinuousOn H (uIcc 0 1)) (hpos : ∀ t ∈ Icc (0 : ℝ) 1, (H t).PosDef) :
    (∫ t in (0 : ℝ)..1, H t).PosDef := by
  have hsymm : (∫ t in (0 : ℝ)..1, H t).IsSymm :=
    isSymm_intervalIntegral fun t ht ↦ isHermitian_iff_isSymm.mp (hpos t ht).isHermitian
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsymm) fun x hx ↦ ?_
  rw [star_trivial, dotProduct_mulVec_intervalIntegral hcont x]
  let quadCLM : Matrix ι ι ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ x ⬝ᵥ (M *ᵥ x)
        map_add' := fun M₁ M₂ ↦ by rw [add_mulVec, dotProduct_add]
        map_smul' := fun r M ↦ by rw [smul_mulVec, dotProduct_smul, RingHom.id_apply] }
  have hcont_Icc : ContinuousOn H (Icc 0 1) := by
    rwa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hcont
  have hg_cont : ContinuousOn (fun t ↦ x ⬝ᵥ (H t *ᵥ x)) (Icc 0 1) :=
    quadCLM.continuous.comp_continuousOn hcont_Icc
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hg_cont
  have ht₀_pos : 0 < x ⬝ᵥ (H t₀ *ᵥ x) := by
    simpa only [star_trivial] using (hpos t₀ ht₀_mem).dotProduct_mulVec_pos hx
  have hg_int : IntervalIntegrable (fun t ↦ x ⬝ᵥ (H t *ᵥ x)) volume 0 1 :=
    (quadCLM.continuous.comp_continuousOn hcont).intervalIntegrable
  calc
    0 < x ⬝ᵥ (H t₀ *ᵥ x) := ht₀_pos
    _ = ∫ _ in (0 : ℝ)..1, x ⬝ᵥ (H t₀ *ᵥ x) := by simp
    _ ≤ ∫ t in (0 : ℝ)..1, x ⬝ᵥ (H t *ᵥ x) :=
      intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hg_int ht₀_min

end IntervalIntegral

/-! ### Positive-Definite Quadratic-Form Sandwich Inequality -/

section QuadFormSandwich

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isHermitian_sq_le_smul_one {C : Matrix ι ι ℝ} {a b : ℝ} (hC : C.IsHermitian)
    (ha : a • (1 : Matrix ι ι ℝ) ≤ C) (hb : C ≤ b • (1 : Matrix ι ι ℝ)) :
    C * C ≤ (max |a| |b|) ^ 2 • (1 : Matrix ι ι ℝ) := by
  let U : Matrix ι ι ℝ := hC.eigenvectorUnitary
  let d : ι → ℝ := hC.eigenvalues
  have hUT : Uᵀ = star U := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hstarU_U : star U * U = 1 := Unitary.coe_star_mul_self hC.eigenvectorUnitary
  have hU_starU : U * star U = 1 := Unitary.coe_mul_star_self hC.eigenvectorUnitary
  have hdiagC : Uᵀ * C * U = diagonal d := by
    have h := hC.conjStarAlgAut_star_eigenvectorUnitary
    simpa only [conjStarAlgAut_apply, Unitary.coe_star, star_star, Function.comp_def,
      RCLike.ofReal_real_eq_id, id_eq, U, d, hUT] using h
  have hsmul_one (r : ℝ) : r • (1 : Matrix ι ι ℝ) = diagonal (fun _ ↦ r) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hdiag_smul (r : ℝ) : Uᵀ * (r • (1 : Matrix ι ι ℝ)) * U = diagonal (fun _ ↦ r) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUT, hstarU_U, hsmul_one]
  have ha_diag : diagonal (fun _ ↦ a) ≤ diagonal d := by
    simpa only [hdiag_smul, hdiagC] using transpose_mul_mul_le_of_le ha U
  have hb_diag : diagonal d ≤ diagonal (fun _ ↦ b) := by
    simpa only [hdiag_smul, hdiagC] using transpose_mul_mul_le_of_le hb U
  have ha_le (i : ι) : a ≤ d i := by
    simpa using dotProduct_mulVec_le_of_loewner ha_diag (Pi.single i 1)
  have hb_le (i : ι) : d i ≤ b := by
    simpa using dotProduct_mulVec_le_of_loewner hb_diag (Pi.single i 1)
  set c : ℝ := max |a| |b|
  have hc_nonneg : 0 ≤ c := le_trans (abs_nonneg a) (le_max_left |a| |b|)
  have hsq_le (i : ι) : (d i) ^ 2 ≤ c ^ 2 := by
    have habs : |d i| ≤ c := abs_le.mpr
      ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, ha_le i],
       by linarith [le_abs_self b, le_max_right |a| |b|, hb_le i]⟩
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg hc_nonneg])
  have hdiag_sq : diagonal (fun i ↦ (d i) ^ 2) ≤ diagonal (fun _ ↦ c ^ 2) := by
    rw [Matrix.le_iff, diagonal_sub, posSemidef_diagonal_iff]
    exact fun i ↦ sub_nonneg.mpr (hsq_le i)
  have hconj_back := transpose_mul_mul_le_of_le hdiag_sq Uᵀ
  rw [transpose_transpose] at hconj_back
  have hC_eq : C = U * diagonal d * star U := by
    simpa only [conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq, U, d]
      using hC.spectral_theorem
  have hCC_eq : U * diagonal (fun i ↦ (d i) ^ 2) * Uᵀ = C * C := by
    rw [hC_eq, hUT]
    calc
      U * diagonal (fun i ↦ (d i) ^ 2) * star U
        = U * (diagonal d * diagonal d) * star U := by
          simp only [diagonal_mul_diagonal, sq]
      _ = U * diagonal d * (star U * U) * diagonal d * star U := by
          rw [hstarU_U, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = (U * diagonal d * star U) * (U * diagonal d * star U) := by
          simp only [Matrix.mul_assoc]
  have hrhs_eq : U * diagonal (fun _ ↦ c ^ 2) * Uᵀ = c ^ 2 • (1 : Matrix ι ι ℝ) := by
    rw [← hsmul_one (c ^ 2), hUT, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_starU]
  rwa [hCC_eq, hrhs_eq] at hconj_back

/-- General positive-definite quadratic-form sandwich: if `B` is positive definite, `H` is
symmetric, and `a • B ≤ H ≤ b • B`, then `H * B⁻¹ * H ≤ (max |a| |b|) ^ 2 • B`. -/
theorem PosDef.mul_inv_mul_le {B H : Matrix ι ι ℝ} {a b : ℝ} (hB : B.PosDef) (hH : H.IsSymm)
    (ha : a • B ≤ H) (hb : H ≤ b • B) :
    H * B⁻¹ * H ≤ (max |a| |b|) ^ 2 • B := by
  let S : Matrix ι ι ℝ := CFC.sqrt B
  have hS_psd : S.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hS_symm : S.IsSymm := isHermitian_iff_isSymm.mp hS_psd.isHermitian
  have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hS_det : IsUnit S.det := by
    have hB_det : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hB.isUnit
    rw [← hSS, det_mul] at hB_det
    exact isUnit_of_mul_isUnit_left hB_det
  let R : Matrix ι ι ℝ := S⁻¹
  have hSR : S * R = 1 := mul_nonsing_inv S hS_det
  have hRS : R * S = 1 := nonsing_inv_mul S hS_det
  have hRT : Rᵀ = R := by
    dsimp only [R]
    rw [transpose_nonsing_inv, hS_symm.eq]
  have hBinv : B⁻¹ = R * R := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      B * (R * R) = S * (S * R) * R := by rw [← hSS]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSR, Matrix.mul_one, hSR]
  have hRBR : R * B * R = 1 := by
    calc
      R * B * R = (R * S) * (S * R) := by rw [← hSS]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hRS, hSR, Matrix.mul_one]
  let C : Matrix ι ι ℝ := R * H * R
  have hC_herm : C.IsHermitian := by
    rw [isHermitian_iff_isSymm]
    calc
      Cᵀ = Rᵀ * Hᵀ * Rᵀ := by simp only [C, transpose_mul, Matrix.mul_assoc]
      _ = C := by rw [hRT, hH.eq]
  have ha_C : a • (1 : Matrix ι ι ℝ) ≤ C := by
    have h := transpose_mul_mul_le_of_le ha R
    rwa [hRT, Matrix.mul_smul, Matrix.smul_mul, hRBR] at h
  have hb_C : C ≤ b • (1 : Matrix ι ι ℝ) := by
    have h := transpose_mul_mul_le_of_le hb R
    rwa [hRT, Matrix.mul_smul, Matrix.smul_mul, hRBR] at h
  have hCC := isHermitian_sq_le_smul_one hC_herm ha_C hb_C
  have hconj := transpose_mul_mul_le_of_le hCC S
  rw [hS_symm.eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hSS] at hconj
  have hLHS : S * (C * C) * S = H * B⁻¹ * H := by
    calc
      S * (C * C) * S = (S * R) * H * (R * R) * H * (R * S) := by
        simp only [C, Matrix.mul_assoc]
      _ = H * B⁻¹ * H := by rw [hSR, hRS, ← hBinv, Matrix.one_mul, Matrix.mul_one]
  rwa [hLHS] at hconj

/-- Positive-definite quadratic-form sandwich for `G - B`: if `B` is positive definite, `G` is
symmetric, and `a • B ≤ G - B ≤ b • B`, then `(G - B) * B⁻¹ * (G - B) ≤ (max |a| |b|) ^ 2 • B`. -/
theorem PosDef.sub_mul_inv_mul_sub_le {B G : Matrix ι ι ℝ} {a b : ℝ} (hB : B.PosDef)
    (hG : G.IsSymm) (ha : a • B ≤ G - B) (hb : G - B ≤ b • B) :
    (G - B) * B⁻¹ * (G - B) ≤ (max |a| |b|) ^ 2 • B :=
  hB.mul_inv_mul_le (hG.sub (isHermitian_iff_isSymm.mp hB.isHermitian)) ha hb

/-- Positive-definite quadratic-form sandwich when both `B` and `G` are positive definite. -/
theorem PosDef.sub_mul_inv_mul_sub_le_of_posDef {B G : Matrix ι ι ℝ} {a b : ℝ} (hB : B.PosDef)
    (hG : G.PosDef) (ha : a • B ≤ G - B) (hb : G - B ≤ b • B) :
    (G - B) * B⁻¹ * (G - B) ≤ (max |a| |b|) ^ 2 • B :=
  hB.sub_mul_inv_mul_sub_le (isHermitian_iff_isSymm.mp hG.isHermitian) ha hb

/-- Scaled positive-definite quadratic-form sandwich: for `0 < s`, positive definite `B`, and
symmetric `G` satisfying `a • B ≤ G - s • B ≤ b • B`, one has
`(G - s • B) * B⁻¹ * (G - s • B) ≤ (max |a| |b|) ^ 2 • B`. -/
theorem PosDef.sub_smul_mul_inv_mul_sub_smul_le {B G : Matrix ι ι ℝ} {s a b : ℝ} (hs : 0 < s)
    (hB : B.PosDef) (hG : G.IsSymm) (ha : a • B ≤ G - s • B) (hb : G - s • B ≤ b • B) :
    (G - s • B) * B⁻¹ * (G - s • B) ≤ (max |a| |b|) ^ 2 • B := by
  have hBs : (s • B).PosDef := hB.smul hs
  have ha' : (a / s) • (s • B) ≤ G - s • B := by
    rwa [smul_smul, div_mul_cancel₀ a hs.ne']
  have hb' : G - s • B ≤ (b / s) • (s • B) := by
    rwa [smul_smul, div_mul_cancel₀ b hs.ne']
  have hstep := hBs.sub_mul_inv_mul_sub_le hG ha' hb'
  have hinv : (s • B)⁻¹ = s⁻¹ • B⁻¹ := by
    let _ : Invertible s := invertibleOfNonzero hs.ne'
    rw [Matrix.inv_smul B s ((isUnit_iff_isUnit_det B).mp hB.isUnit), invOf_eq_inv]
  have hmax : max |a / s| |b / s| = max |a| |b| / s := by
    rw [abs_div, abs_div, abs_of_pos hs, max_div_div_right hs.le]
  rw [hinv, hmax, Matrix.mul_smul, Matrix.smul_mul, smul_smul] at hstep
  have hscaled := smul_le_smul_of_nonneg_left hstep hs.le
  have hcancel : s * ((max |a| |b| / s) ^ 2 * s) = (max |a| |b|) ^ 2 := by
    field_simp [hs.ne']
  rwa [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, smul_smul, hcancel] at hscaled

/-- Scaled positive-definite quadratic-form sandwich when both `B` and `G` are positive definite. -/
theorem PosDef.sub_smul_mul_inv_mul_sub_smul_le_of_posDef {B G : Matrix ι ι ℝ} {s a b : ℝ}
    (hs : 0 < s) (hB : B.PosDef) (hG : G.PosDef) (ha : a • B ≤ G - s • B)
    (hb : G - s • B ≤ b • B) :
    (G - s • B) * B⁻¹ * (G - s • B) ≤ (max |a| |b|) ^ 2 • B :=
  hB.sub_smul_mul_inv_mul_sub_smul_le hs (isHermitian_iff_isSymm.mp hG.isHermitian) ha hb

end QuadFormSandwich

/-! ### Non-Vacuity and Symmetry-Sharpness Witnesses on `Fin 2` -/

section WitnessesFinTwo

private lemma ne_zero_or_ne_zero_of_ne_zero {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  by_contra! h
  exact hx (funext fun i ↦ by fin_cases i <;> simp [h])

private lemma dotProduct_mulVec_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = x 0 * (A 0 0 * x 0 + A 0 1 * x 1) + x 1 * (A 1 0 * x 0 + A 1 1 * x 1) := by
  simp [dotProduct, mulVec, Fin.sum_univ_two]

private lemma mulVec_fin_two_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : Fin 2 → ℝ)
    (h0 : A 0 0 * x 0 + A 0 1 * x 1 = y 0) (h1 : A 1 0 * x 0 + A 1 1 * x 1 = y 1) :
    A *ᵥ x = y := by
  ext i; fin_cases i
  · simpa [mulVec, Fin.sum_univ_two] using h0
  · simpa [mulVec, Fin.sum_univ_two] using h1

/-- Non-diagonal `2 × 2` positive-definite witness `B = [[3, 1], [1, 3]]` and
`G = [[4, -2], [-2, 4]]` satisfying `(-1 / 2) • B ≤ G - B ≤ 2 • B`, where the quadratic-form
sandwich `(G - B) * B⁻¹ * (G - B) ≤ (max |(-1 / 2 : ℝ)| |2|) ^ 2 • B` holds and attains nonzero
quadratic-form equality along the eigenvector `![1, -1]`. -/
theorem quadFormSandwich_nonDiag_fin_two :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 1], ![1, 3]]
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, -2], ![-2, 4]]
    let v : Fin 2 → ℝ := ![1, -1]
    B 0 1 ≠ 0 ∧ G 0 1 ≠ 0 ∧ B.PosDef ∧ G.PosDef ∧
      (-1 / 2 : ℝ) • B ≤ G - B ∧ G - B ≤ (2 : ℝ) • B ∧
      (G - B) * B⁻¹ * (G - B) ≤ (max |(-1 / 2 : ℝ)| |(2 : ℝ)|) ^ 2 • B ∧
      v ≠ 0 ∧
      v ⬝ᵥ (((G - B) * B⁻¹ * (G - B)) *ᵥ v) =
        v ⬝ᵥ (((max |(-1 / 2 : ℝ)| |(2 : ℝ)|) ^ 2 • B) *ᵥ v) := by
  intro B G v
  have hB_symm : B.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hG_symm : G.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [G]
  have hB : B.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hB_symm) fun x hx ↦ ?_
    have hquad : star x ⬝ᵥ (B *ᵥ x) = (x 0 + x 1) ^ 2 + 2 * x 0 ^ 2 + 2 * x 1 ^ 2 := by
      rw [star_trivial, dotProduct_mulVec_fin_two]
      simp only [B, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Fin.isValue]
      ring
    rw [hquad]
    rcases ne_zero_or_ne_zero_of_ne_zero hx with h0 | h1
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      positivity
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      positivity
  have hG : G.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hG_symm) fun x hx ↦ ?_
    have hquad : star x ⬝ᵥ (G *ᵥ x) = 2 * (x 0 - x 1) ^ 2 + 2 * x 0 ^ 2 + 2 * x 1 ^ 2 := by
      rw [star_trivial, dotProduct_mulVec_fin_two]
      simp only [G, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Fin.isValue]
      ring
    rw [hquad]
    rcases ne_zero_or_ne_zero_of_ne_zero hx with h0 | h1
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      positivity
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      positivity
  have ha : (-1 / 2 : ℝ) • B ≤ G - B := by
    rw [(hB_symm.smul (-1 / 2)).le_iff_dotProduct_mulVec (hG_symm.sub hB_symm)]
    intro x
    have hdiff : x ⬝ᵥ ((G - B) *ᵥ x) - x ⬝ᵥ (((-1 / 2 : ℝ) • B) *ᵥ x) =
        (5 / 2 : ℝ) * (x 0 - x 1) ^ 2 := by
      rw [dotProduct_mulVec_fin_two, dotProduct_mulVec_fin_two]
      simp only [B, G, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, of_apply, cons_val',
        cons_val_zero, cons_val_one, cons_val_fin_one, Fin.isValue]
      ring
    linarith [sq_nonneg (x 0 - x 1)]
  have hb : G - B ≤ (2 : ℝ) • B := by
    rw [(hG_symm.sub hB_symm).le_iff_dotProduct_mulVec (hB_symm.smul 2)]
    intro x
    have hdiff : x ⬝ᵥ (((2 : ℝ) • B) *ᵥ x) - x ⬝ᵥ ((G - B) *ᵥ x) =
        5 * (x 0 + x 1) ^ 2 := by
      rw [dotProduct_mulVec_fin_two, dotProduct_mulVec_fin_two]
      simp only [B, G, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, of_apply, cons_val',
        cons_val_zero, cons_val_one, cons_val_fin_one, Fin.isValue]
      ring
    linarith [sq_nonneg (x 0 + x 1)]
  have hsand := hB.sub_mul_inv_mul_sub_le_of_posDef hG ha hb
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h0 : v 0 = 0 := congr($h 0)
    simp [v] at h0
  have hBv : B *ᵥ v = (2 : ℝ) • v :=
    mulVec_fin_two_eq B v ((2 : ℝ) • v) (by norm_num [B, v]) (by norm_num [B, v])
  have hGBv : (G - B) *ᵥ v = (4 : ℝ) • v :=
    mulVec_fin_two_eq (G - B) v ((4 : ℝ) • v) (by norm_num [B, G, v]) (by norm_num [B, G, v])
  have hBinv_v : B⁻¹ *ᵥ v = (1 / 2 : ℝ) • v := by
    have hdet : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hB.isUnit
    have h1 : B⁻¹ *ᵥ (B *ᵥ v) = v := by
      rw [mulVec_mulVec, nonsing_inv_mul B hdet, one_mulVec]
    rw [hBv, mulVec_smul] at h1
    calc
      B⁻¹ *ᵥ v = (1 / 2 : ℝ) • ((2 : ℝ) • (B⁻¹ *ᵥ v)) := by rw [smul_smul]; norm_num
      _ = (1 / 2 : ℝ) • v := by rw [h1]
  have hmax_sq : (max |(-1 / 2 : ℝ)| |(2 : ℝ)|) ^ 2 = 4 := by
    norm_num
  have heq : v ⬝ᵥ (((G - B) * B⁻¹ * (G - B)) *ᵥ v) =
      v ⬝ᵥ (((max |(-1 / 2 : ℝ)| |(2 : ℝ)|) ^ 2 • B) *ᵥ v) := by
    rw [← mulVec_mulVec, hGBv, mulVec_smul, ← mulVec_mulVec, hBinv_v,
      mulVec_smul, hGBv, hmax_sq, smul_mulVec, hBv]
    norm_num [v, dotProduct, Fin.sum_univ_two]
  refine ⟨by simp [B], by simp [G], hB, hG, ha, hb, hsand, hv_ne, heq⟩

/-- Asymmetry sharpness on `Fin 2`: the non-symmetric matrix `M = [[0, 2], [0, 0]]` satisfies the
quadratic-form bounds `-x ⬝ᵥ x ≤ x ⬝ᵥ (M *ᵥ x) ≤ x ⬝ᵥ x` for every `x : Fin 2 → ℝ` (corresponding
to `B = 1`, `a = -1`, `b = 1`), yet neither `(-1 : ℝ) • 1 ≤ M` nor `M ≤ (1 : ℝ) • 1` holds in the
Loewner order and `Mᵀ * 1⁻¹ * M ≤ (max |(-1 : ℝ)| |1|) ^ 2 • 1` fails. -/
theorem not_transpose_mul_self_le_of_quadForm_bounds_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 2], ![0, 0]]
    ¬ M.IsSymm ∧
      (∀ x : Fin 2 → ℝ,
        x ⬝ᵥ (((-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) ∧
          x ⬝ᵥ (M *ᵥ x) ≤ x ⬝ᵥ (((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x)) ∧
      ¬ ((-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ M) ∧
      ¬ (M ≤ (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      ¬ (Mᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * M ≤
          (max |(-1 : ℝ)| |(1 : ℝ)|) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro M
  have hnot_symm : ¬ M.IsSymm := fun h ↦ by
    have h01 := h.apply 0 1
    simp [M] at h01
  have hquad (x : Fin 2 → ℝ) :
      x ⬝ᵥ (((-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) ∧
        x ⬝ᵥ (M *ᵥ x) ≤ x ⬝ᵥ (((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) := by
    have hl : x ⬝ᵥ (M *ᵥ x) - x ⬝ᵥ (((-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) =
        (x 0 + x 1) ^ 2 := by
      rw [dotProduct_mulVec_fin_two, dotProduct_mulVec_fin_two]
      simp only [M, Matrix.smul_apply, smul_eq_mul, one_apply_eq, one_apply_ne, ne_eq, zero_ne_one,
        one_ne_zero, not_false_eq_true, of_apply, cons_val', cons_val_zero, cons_val_one,
        cons_val_fin_one, Fin.isValue]
      ring
    have hu : x ⬝ᵥ (((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) - x ⬝ᵥ (M *ᵥ x) =
        (x 0 - x 1) ^ 2 := by
      rw [dotProduct_mulVec_fin_two, dotProduct_mulVec_fin_two]
      simp only [M, Matrix.smul_apply, smul_eq_mul, one_apply_eq, one_apply_ne, ne_eq, zero_ne_one,
        one_ne_zero, not_false_eq_true, of_apply, cons_val', cons_val_zero, cons_val_one,
        cons_val_fin_one, Fin.isValue]
      ring
    exact ⟨by linarith [sq_nonneg (x 0 + x 1)], by linarith [sq_nonneg (x 0 - x 1)]⟩
  have hnot_lo : ¬ ((-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ M) := fun h ↦ by
    have hs := isHermitian_iff_isSymm.mp (Matrix.le_iff.mp h).isHermitian
    have h01 := hs.apply 0 1
    simp [M] at h01
  have hnot_hi : ¬ (M ≤ (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := fun h ↦ by
    have hs := isHermitian_iff_isSymm.mp (Matrix.le_iff.mp h).isHermitian
    have h01 := hs.apply 0 1
    simp [M] at h01
  have hnot_gram : ¬ (Mᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * M ≤
      (max |(-1 : ℝ)| |(1 : ℝ)|) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := fun h ↦ by
    let e₁ : Fin 2 → ℝ := ![0, 1]
    have hv := dotProduct_mulVec_le_of_loewner h e₁
    have hlhs : e₁ ⬝ᵥ ((Mᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * M) *ᵥ e₁) = 4 := by
      norm_num [M, e₁, dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_two]
    have hrhs : e₁ ⬝ᵥ (((max |(-1 : ℝ)| |(1 : ℝ)|) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ e₁) =
        1 := by
      simp [e₁, dotProduct, mulVec, Fin.sum_univ_two]
    rw [hlhs, hrhs] at hv
    norm_num at hv
  exact ⟨hnot_symm, hquad, hnot_lo, hnot_hi, hnot_gram⟩

/-- Direct sandwich asymmetry sharpness on `Fin 2`: for `B = 1` and non-symmetric
`G = [[2, 1], [0, 1]]`, `G` has strictly positive quadratic form on all nonzero vectors and `G - B`
satisfies quadratic-form bounds with `a = -1 / 2` and `b = 3 / 2`, yet
`(G - B) * B⁻¹ * (G - B) ≤ c • B` fails for every `c : ℝ`. -/
theorem not_sub_mul_inv_mul_sub_le_of_not_isSymm_fin_two :
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![0, 1]]
    B.PosDef ∧ ¬ G.IsSymm ∧ (∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (G *ᵥ x)) ∧
      (∀ x : Fin 2 → ℝ,
        x ⬝ᵥ (((-1 / 2 : ℝ) • B) *ᵥ x) ≤ x ⬝ᵥ ((G - B) *ᵥ x) ∧
          x ⬝ᵥ ((G - B) *ᵥ x) ≤ x ⬝ᵥ (((3 / 2 : ℝ) • B) *ᵥ x)) ∧
      ∀ c : ℝ, ¬ ((G - B) * B⁻¹ * (G - B) ≤ c • B) := by
  intro B G
  have hnot_symm : ¬ G.IsSymm := fun h ↦ by
    have h01 := h.apply 0 1
    simp [G] at h01
  have hG_pos (x : Fin 2 → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ (G *ᵥ x) := by
    have hq : x ⬝ᵥ (G *ᵥ x) = (7 / 4 : ℝ) * x 0 ^ 2 + (x 0 / 2 + x 1) ^ 2 := by
      rw [dotProduct_mulVec_fin_two]
      simp only [G, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Fin.isValue]
      ring
    rw [hq]
    rcases ne_zero_or_ne_zero_of_ne_zero hx with h0 | h1
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      positivity
    · by_cases h0 : x 0 = 0
      · simp [h0, sq_pos_of_ne_zero h1]
      · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
        positivity
  have hbounds (x : Fin 2 → ℝ) :
      x ⬝ᵥ (((-1 / 2 : ℝ) • B) *ᵥ x) ≤ x ⬝ᵥ ((G - B) *ᵥ x) ∧
        x ⬝ᵥ ((G - B) *ᵥ x) ≤ x ⬝ᵥ (((3 / 2 : ℝ) • B) *ᵥ x) := by
    have hl : x ⬝ᵥ ((G - B) *ᵥ x) - x ⬝ᵥ (((-1 / 2 : ℝ) • B) *ᵥ x) =
        x 0 ^ 2 + (1 / 2 : ℝ) * (x 0 + x 1) ^ 2 := by
      rw [dotProduct_mulVec_fin_two, dotProduct_mulVec_fin_two]
      simp only [B, G, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply_eq, one_apply_ne,
        ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one, Fin.isValue]
      ring
    have hu : x ⬝ᵥ (((3 / 2 : ℝ) • B) *ᵥ x) - x ⬝ᵥ ((G - B) *ᵥ x) =
        (1 / 2 : ℝ) * (x 0 - x 1) ^ 2 + x 1 ^ 2 := by
      rw [dotProduct_mulVec_fin_two, dotProduct_mulVec_fin_two]
      simp only [B, G, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply_eq, one_apply_ne,
        ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one, Fin.isValue]
      ring
    exact ⟨by linarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1)],
      by linarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1)]⟩
  have hnot_le (c : ℝ) : ¬ ((G - B) * B⁻¹ * (G - B) ≤ c • B) := fun h ↦ by
    have hs := isHermitian_iff_isSymm.mp (Matrix.le_iff.mp h).isHermitian
    have h01 := hs.apply 0 1
    norm_num [B, G, Matrix.mul_apply, Fin.sum_univ_two] at h01
  exact ⟨PosDef.one, hnot_symm, hG_pos, hbounds, hnot_le⟩

end WitnessesFinTwo

end Matrix
