module

public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability
public import PaperLib.NumericalAnalysis.TimeIntegration.RadauRungeKutta
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.Normed.Algebra.Spectrum
import TauCeti.LinearAlgebra.Matrix.Polynomial

/-!
# Runge–Kutta Convolution Quadrature Generating Symbols and Weights

Develops the spectral and Cauchy-integral foundations for Runge–Kutta convolution quadrature
(RKCQ) weights associated with a Butcher tableau `T` and a holomorphic Laplace transfer symbol
`K : ℂ → ℂ`:

* The RKCQ generating matrix pencil `A + (z / (1 - z)) 𝟙 bᵀ`, generating symbol `γ(z)`, and
  spectral lower bound `c₀ ≤ Re μ` for `μ ∈ σ(γ(z))` on `closedBall 0 r` (`r < 1`) under
  A-stability, `IsUnit A.det`, and `‖R(∞)‖ < 1`, together with step-size spectral inclusion on
  arbitrary right half-planes `Re s > σ₀`.
* Matrix-valued kernel symbol `K(γ(z) / h)` via the holomorphic functional calculus, contour
  weights `W_n = (2πi)⁻¹ ∮ z^{-n-1} K(γ(z)/h) dz`, Taylor-derivative formula, radius
  independence, entry reality under Schwarz conjugate symmetry, and Cauchy-product multiplicativity.

## References

* Khaled Hariz, Sina Ober-Blöbaum, Fernando Jimenez, *On Runge-Kutta convolution quadrature
  based fractional variational integrators*, arXiv:2510.11082 (2025) (source licensed under CC
  BY 4.0).
-/

open Complex MeasureTheory Metric Set Filter Topology
open scoped Real Matrix Matrix.Norms.Operator

public section

namespace ButcherTableau

/-! ### 1. RKCQ Generating Matrix Pencil and Spectral Positivity -/

section RKCQSymbol
variable {s : ℕ}

/-- The RKCQ generating matrix pencil `A + (z / (1 - z)) 𝟙 bᵀ` in `Matrix (Fin s) (Fin s) ℂ`. -/
noncomputable def rkcqPencil (T : ButcherTableau s) (z : ℂ) : Matrix (Fin s) (Fin s) ℂ :=
  T.complexMatrix + (z / (1 - z)) • Matrix.vecMulVec (fun _ ↦ 1) T.complexWeights

/-- Unfolding lemma for `ButcherTableau.rkcqPencil`. -/
lemma rkcqPencil_def (T : ButcherTableau s) (z : ℂ) :
    T.rkcqPencil z =
      T.complexMatrix + (z / (1 - z)) • Matrix.vecMulVec (fun _ ↦ 1) T.complexWeights := by
  rw [rkcqPencil]

/-- The RKCQ generating matrix symbol `γ(z) = (A + (z / (1 - z)) 𝟙 bᵀ)⁻¹`. -/
noncomputable def rkcqSymbol (T : ButcherTableau s) (z : ℂ) : Matrix (Fin s) (Fin s) ℂ :=
  (T.rkcqPencil z)⁻¹

/-- Unfolding lemma for `ButcherTableau.rkcqSymbol`. -/
lemma rkcqSymbol_def (T : ButcherTableau s) (z : ℂ) :
    T.rkcqSymbol z = (T.rkcqPencil z)⁻¹ := by
  rw [rkcqSymbol]

@[simp]
lemma rkcqPencil_zero (T : ButcherTableau s) : T.rkcqPencil 0 = T.complexMatrix := by
  simp [rkcqPencil_def]

@[simp]
lemma rkcqSymbol_zero (T : ButcherTableau s) : T.rkcqSymbol 0 = T.complexMatrix⁻¹ := by
  simp [rkcqSymbol_def]

private lemma isUnit_complexMatrix_det {T : ButcherTableau s} (hA : IsUnit T.matrix.det) :
    IsUnit T.complexMatrix.det := by
  have hmap : T.complexMatrix = RingHom.mapMatrix Complex.ofRealHom T.matrix := rfl
  rw [hmap, ← RingHom.map_det]
  exact hA.map Complex.ofRealHom

private lemma complexMatrix_inv_eq {T : ButcherTableau s} (hA : IsUnit T.matrix.det) :
    T.complexMatrix⁻¹ = T.matrix⁻¹.map Complex.ofRealHom := by
  refine Matrix.inv_eq_right_inv ?_
  have hmap : T.complexMatrix = T.matrix.map Complex.ofRealHom := rfl
  rw [hmap, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hA]
  simp

private lemma dotProduct_complexWeights_inv {T : ButcherTableau s} (hA : IsUnit T.matrix.det) :
    dotProduct T.complexWeights (T.complexMatrix⁻¹ *ᵥ 1) =
      1 - (T.stabilityAtInfinity : ℂ) := by
  rw [complexMatrix_inv_eq hA, ButcherTableau.stabilityAtInfinity_def]
  have h1 : ((T.matrix⁻¹.map Complex.ofRealHom) *ᵥ (1 : Fin s → ℂ)) =
      fun i ↦ ((T.matrix⁻¹ *ᵥ (1 : Fin s → ℝ)) i : ℂ) := by
    ext i; simp [Matrix.mulVec, dotProduct]
  rw [h1]
  have h2 : dotProduct T.complexWeights (fun i ↦ ((T.matrix⁻¹ *ᵥ (1 : Fin s → ℝ)) i : ℂ)) =
      ((dotProduct T.weights (T.matrix⁻¹ *ᵥ (1 : Fin s → ℝ)) : ℝ) : ℂ) := by
    simp [dotProduct, ButcherTableau.complexWeights_apply]
  rw [h2]
  push_cast
  ring

/-- Sherman–Morrison determinant formula for the RKCQ generating pencil:
when `IsUnit T.matrix.det` and `z ≠ 1`,
`det(A + (z/(1-z)) 𝟙 bᵀ) = det(A) * (1 - z * R(∞)) / (1 - z)`. -/
theorem det_rkcqPencil_eq (T : ButcherTableau s) (hA : IsUnit T.matrix.det)
    {z : ℂ} (hz : z ≠ 1) :
    (T.rkcqPencil z).det =
      T.complexMatrix.det * (1 - z * (T.stabilityAtInfinity : ℂ)) / (1 - z) := by
  have hAc := isUnit_complexMatrix_det hA
  have hsmul : (z / (1 - z)) • Matrix.vecMulVec (fun _ : Fin s ↦ (1 : ℂ)) T.complexWeights =
      Matrix.vecMulVec (fun _ : Fin s ↦ z / (1 - z)) T.complexWeights := by
    ext i j; simp [Matrix.vecMulVec_apply]
  rw [rkcqPencil_def, hsmul, Matrix.det_add_vecMulVec_of_isUnit hAc]
  have hdot : dotProduct T.complexWeights (T.complexMatrix⁻¹ *ᵥ fun _ : Fin s ↦ z / (1 - z)) =
      (z / (1 - z)) * dotProduct T.complexWeights (T.complexMatrix⁻¹ *ᵥ 1) := by
    have hmul : T.complexMatrix⁻¹ *ᵥ (fun _ : Fin s ↦ z / (1 - z)) =
        (z / (1 - z)) • (T.complexMatrix⁻¹ *ᵥ 1) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
    rw [hmul, dotProduct_smul, smul_eq_mul]
  rw [hdot, dotProduct_complexWeights_inv hA]
  have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz.symm
  field_simp [h1z]
  ring

/-- On the open unit disc `‖z‖ < 1`, if `IsUnit T.matrix.det` and `‖T.stabilityAtInfinity‖ < 1`,
then `T.rkcqPencil z` is nonsingular and `T.rkcqPencil z * T.rkcqSymbol z = 1`. -/
theorem rkcqPencil_det_ne_zero {T : ButcherTableau s} (hA : IsUnit T.matrix.det)
    (hinf : ‖T.stabilityAtInfinity‖ < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    (T.rkcqPencil z).det ≠ 0 := by
  have hz1 : z ≠ 1 := by intro h; rw [h, norm_one] at hz; exact lt_irrefl 1 hz
  rw [det_rkcqPencil_eq T hA hz1]
  have hAc : T.complexMatrix.det ≠ 0 := (isUnit_complexMatrix_det hA).ne_zero
  have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hnorm_prod : ‖z * (T.stabilityAtInfinity : ℂ)‖ < 1 := by
    rw [norm_mul]
    calc ‖z‖ * ‖(T.stabilityAtInfinity : ℂ)‖ ≤ ‖z‖ * 1 :=
        mul_le_mul_of_nonneg_left (by simpa [Complex.norm_real] using hinf.le) (norm_nonneg z)
      _ < 1 := by simpa using hz
  have h1zr : 1 - z * (T.stabilityAtInfinity : ℂ) ≠ 0 := by
    intro h0
    have h1 : z * (T.stabilityAtInfinity : ℂ) = 1 := by linear_combination -h0
    rw [h1, norm_one] at hnorm_prod
    exact lt_irrefl 1 hnorm_prod
  exact div_ne_zero (mul_ne_zero hAc h1zr) h1z

/-- Inverse identity `T.rkcqPencil z * T.rkcqSymbol z = 1` on `‖z‖ < 1`. -/
theorem rkcqPencil_mul_rkcqSymbol {T : ButcherTableau s} (hA : IsUnit T.matrix.det)
    (hinf : ‖T.stabilityAtInfinity‖ < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    T.rkcqPencil z * T.rkcqSymbol z = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (rkcqPencil_det_ne_zero hA hinf hz))

/-- Inverse identity `T.rkcqSymbol z * T.rkcqPencil z = 1` on `‖z‖ < 1`. -/
theorem rkcqSymbol_mul_rkcqPencil {T : ButcherTableau s} (hA : IsUnit T.matrix.det)
    (hinf : ‖T.stabilityAtInfinity‖ < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    T.rkcqSymbol z * T.rkcqPencil z = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (rkcqPencil_det_ne_zero hA hinf hz))

/-- Holomorphicity of `T.rkcqSymbol` on the open unit disc `Metric.ball 0 1`. -/
theorem differentiableOn_rkcqSymbol {T : ButcherTableau s} (hA : IsUnit T.matrix.det)
    (hinf : ‖T.stabilityAtInfinity‖ < 1) :
    DifferentiableOn ℂ T.rkcqSymbol (Metric.ball 0 1) := by
  have hpencil : DifferentiableOn ℂ T.rkcqPencil (Metric.ball 0 1) := by
    intro z hz
    have hz1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (by
      intro h; have : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
      rw [← h, norm_one] at this; exact lt_irrefl 1 this)
    have hcoeff : DifferentiableAt ℂ (fun w : ℂ ↦ w / (1 - w)) z :=
      differentiableAt_id.div (differentiableAt_const 1 |>.sub differentiableAt_id) hz1
    have hmat : DifferentiableAt ℂ
        (fun w : ℂ ↦ T.complexMatrix +
          (w / (1 - w)) • Matrix.vecMulVec (fun _ ↦ 1) T.complexWeights) z :=
      (differentiableAt_const _).add (hcoeff.smul_const _)
    have hpeq : T.rkcqPencil = fun w ↦ T.complexMatrix +
        (w / (1 - w)) • Matrix.vecMulVec (fun _ ↦ 1) T.complexWeights :=
      funext (rkcqPencil_def T)
    exact (hpeq ▸ hmat).differentiableWithinAt
  intro z hz
  have hz_norm : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
  have hunit : IsUnit (T.rkcqPencil z) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact rkcqPencil_det_ne_zero hA hinf hz_norm
  have hinv_diff : DifferentiableAt ℂ (Ring.inverse : Matrix (Fin s) (Fin s) ℂ → _)
      (T.rkcqPencil z) :=
    (hasFDerivAt_ringInverse (𝕜 := ℂ) hunit.unit).differentiableAt
  have hcomp : DifferentiableAt ℂ (fun w ↦ Ring.inverse (T.rkcqPencil w)) z :=
    hinv_diff.comp z ((hpencil z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz))
  have hfun : T.rkcqSymbol = fun w ↦ Ring.inverse (T.rkcqPencil w) := by
    ext w i j
    simp [rkcqSymbol_def, Matrix.nonsing_inv_eq_ringInverse]
  exact (hfun ▸ hcomp).differentiableWithinAt

/-- Determinant identity connecting `μ I - γ(z)` with `det(I - μ A)` and `1 - z R(μ)`:
for `‖z‖ < 1` and `(T.stabilityPencil μ).det ≠ 0`,
`det(μ I - γ(z)) * det(T.rkcqPencil z) = (-1)^s * det(I - μ A) * (1 - z R(μ)) / (1 - z)`. -/
theorem det_sub_smul_rkcqSymbol_mul_eq {T : ButcherTableau s} (hA : IsUnit T.matrix.det)
    (hinf : ‖T.stabilityAtInfinity‖ < 1) {z : ℂ} (hz : ‖z‖ < 1) {μ : ℂ}
    (hμ : (T.stabilityPencil μ).det ≠ 0) :
    (μ • (1 : Matrix (Fin s) (Fin s) ℂ) - T.rkcqSymbol z).det * (T.rkcqPencil z).det =
      (-1 : ℂ) ^ s * (T.stabilityPencil μ).det * (1 - z * T.stabilityFunction μ) / (1 - z) := by
  have hz1 : z ≠ 1 := by intro h; rw [h, norm_one] at hz; exact lt_irrefl 1 hz
  have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hprod : (μ • (1 : Matrix (Fin s) (Fin s) ℂ) - T.rkcqSymbol z) * T.rkcqPencil z =
      -(T.stabilityPencil μ) +
        Matrix.vecMulVec (fun _ : Fin s ↦ μ * (z / (1 - z))) T.complexWeights := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, rkcqSymbol_mul_rkcqPencil hA hinf hz,
      rkcqPencil_def, ButcherTableau.stabilityPencil_def, smul_add, smul_smul]
    ext i j
    simp [Matrix.vecMulVec_apply]
    ring
  rw [← Matrix.det_mul, hprod]
  have hneg_unit : IsUnit (-(T.stabilityPencil μ)).det := by
    rw [Matrix.det_neg, Fintype.card_fin, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero s (by norm_num)) hμ
  rw [Matrix.det_add_vecMulVec_of_isUnit hneg_unit, Matrix.det_neg, Fintype.card_fin]
  have hneg_inv : (-(T.stabilityPencil μ))⁻¹ = -(T.stabilityPencil μ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [neg_mul_neg, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hμ)]
  have hdot : dotProduct T.complexWeights
      ((-(T.stabilityPencil μ))⁻¹ *ᵥ fun _ : Fin s ↦ μ * (z / (1 - z))) =
      -(z / (1 - z)) * (μ * dotProduct T.complexWeights ((T.stabilityPencil μ)⁻¹ *ᵥ 1)) := by
    rw [hneg_inv]
    have h1 : (-(T.stabilityPencil μ)⁻¹) *ᵥ (fun _ : Fin s ↦ μ * (z / (1 - z))) =
        (-(μ * (z / (1 - z)))) • ((T.stabilityPencil μ)⁻¹ *ᵥ 1) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, Pi.smul_apply, smul_eq_mul,
        Pi.one_apply, Finset.mul_sum, neg_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, dotProduct_smul, smul_eq_mul]
    ring
  have hstab := ButcherTableau.stabilityFunction_of_det_ne_zero T hμ
  have hdotR : μ * dotProduct T.complexWeights ((T.stabilityPencil μ)⁻¹ *ᵥ 1) =
      T.stabilityFunction μ - 1 := by
    rw [hstab]; ring
  rw [hdot, hdotR]
  field_simp [h1z]
  ring

/-- For an invertible A-stable tableau with `‖R(∞)‖ < 1`, every point `μ` in the spectrum of
`T.rkcqSymbol z` (`‖z‖ < 1`) has strictly positive real part `0 < μ.re`. -/
theorem re_pos_of_mem_spectrum_rkcqSymbol {T : ButcherTableau s} (hA : IsUnit T.matrix.det)
    (hast : T.IsAStable) (hinf : ‖T.stabilityAtInfinity‖ < 1) {z : ℂ} (hz : ‖z‖ < 1)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (T.rkcqSymbol z)) : 0 < μ.re := by
  by_contra hle
  push Not at hle
  obtain ⟨hstab_det, hstab_norm⟩ := (ButcherTableau.isAStable_iff.mp hast) μ hle
  have hdet_eq := det_sub_smul_rkcqSymbol_mul_eq hA hinf hz hstab_det
  have hz1 : z ≠ 1 := by intro h; rw [h, norm_one] at hz; exact lt_irrefl 1 hz
  have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have h1zR : 1 - z * T.stabilityFunction μ ≠ 0 := by
    intro h0
    have hprod : z * T.stabilityFunction μ = 1 := by linear_combination -h0
    have hlt : ‖z * T.stabilityFunction μ‖ < 1 := by
      rw [norm_mul]
      calc ‖z‖ * ‖T.stabilityFunction μ‖ ≤ ‖z‖ * 1 :=
          mul_le_mul_of_nonneg_left hstab_norm (norm_nonneg z)
        _ < 1 := by simpa using hz
    rw [hprod, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hdet_ne : (μ • (1 : Matrix (Fin s) (Fin s) ℂ) - T.rkcqSymbol z).det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdet_eq
    have hrhs_ne : (-1 : ℂ) ^ s * (T.stabilityPencil μ).det *
        (1 - z * T.stabilityFunction μ) / (1 - z) ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero s (by norm_num)) hstab_det) h1zR) h1z
    exact hrhs_ne hdet_eq.symm
  have hunit : IsUnit (algebraMap ℂ (Matrix (Fin s) (Fin s) ℂ) μ - T.rkcqSymbol z) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    simpa [Algebra.algebraMap_eq_smul_one] using hdet_ne
  exact (spectrum.notMem_iff.mpr hunit) hμ

/-- Uniform spectral positivity on any closed disc `closedBall 0 r` (`0 < r < 1`):
there exists `c₀ > 0` such that `c₀ ≤ μ.re` for all `z ∈ closedBall 0 r` and
`μ ∈ spectrum ℂ (T.rkcqSymbol z)`. -/
theorem exists_pos_re_bound_spectrum_rkcqSymbol {T : ButcherTableau s} (hA : IsUnit T.matrix.det)
    (hast : T.IsAStable) (hinf : ‖T.stabilityAtInfinity‖ < 1) {r : ℝ} (hr1 : r < 1) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) r,
      ∀ μ ∈ spectrum ℂ (T.rkcqSymbol z), c₀ ≤ μ.re := by
  by_cases hr0 : r < 0
  · refine ⟨1, zero_lt_one, fun z hz ↦ ?_⟩
    rw [Metric.closedBall_eq_empty.mpr hr0] at hz
    exact False.elim hz
  push Not at hr0
  have hcont : ContinuousOn T.rkcqSymbol (Metric.closedBall (0 : ℂ) r) :=
    (differentiableOn_rkcqSymbol hA hinf).continuousOn.mono
      (Metric.closedBall_subset_ball hr1)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hcont
  set M₀ : ℝ := max M 0 + 1
  set D : ℂ × ℂ → ℂ := fun p ↦ (p.2 • (1 : Matrix (Fin s) (Fin s) ℂ) - T.rkcqSymbol p.1).det
  have hD_cont : ContinuousOn D (Metric.closedBall (0 : ℂ) r ×ˢ Metric.closedBall (0 : ℂ) M₀) := by
    have hmat : ContinuousOn
        (fun p : ℂ × ℂ ↦ p.2 • (1 : Matrix (Fin s) (Fin s) ℂ) - T.rkcqSymbol p.1)
        (Metric.closedBall (0 : ℂ) r ×ˢ Metric.closedBall (0 : ℂ) M₀) :=
      (continuousOn_snd.smul continuousOn_const).sub
        (hcont.comp continuousOn_fst fun _ hp ↦ hp.1)
    exact continuousOn_iff_continuous_domRestrict.mpr
      (Continuous.matrix_det (continuousOn_iff_continuous_domRestrict.mp hmat))
  set Z : Set (ℂ × ℂ) :=
    (Metric.closedBall (0 : ℂ) r ×ˢ Metric.closedBall (0 : ℂ) M₀) ∩ D ⁻¹' {0}
  have hZ_closed : IsClosed Z :=
    hD_cont.preimage_isClosed_of_isClosed
      ((isCompact_closedBall (0 : ℂ) r).prod (isCompact_closedBall (0 : ℂ) M₀)).isClosed
      isClosed_singleton
  have hZ_comp : IsCompact Z :=
    ((isCompact_closedBall (0 : ℂ) r).prod (isCompact_closedBall (0 : ℂ) M₀)).of_isClosed_subset
      hZ_closed Set.inter_subset_left
  have hspec_in_Z : ∀ z ∈ Metric.closedBall (0 : ℂ) r,
      ∀ μ ∈ spectrum ℂ (T.rkcqSymbol z), (z, μ) ∈ Z := by
    intro z hz μ hμ
    have hnorm_μ : ‖μ‖ ≤ M₀ := by
      have h1 := spectrum.norm_le_norm_of_mem hμ
      have h2 := hM z hz
      linarith [le_max_left M 0]
    have hD0 : D (z, μ) = 0 := by
      by_contra hne
      have hunit : IsUnit (algebraMap ℂ (Matrix (Fin s) (Fin s) ℂ) μ - T.rkcqSymbol z) := by
        rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
        simpa [D, Algebra.algebraMap_eq_smul_one] using hne
      exact (spectrum.notMem_iff.mpr hunit) hμ
    refine ⟨⟨hz, by simpa [Metric.mem_closedBall] using hnorm_μ⟩, hD0⟩
  by_cases hZ_empty : Z = ∅
  · refine ⟨1, zero_lt_one, fun z hz μ hμ ↦ ?_⟩
    have := hspec_in_Z z hz μ hμ
    rw [hZ_empty] at this
    exact False.elim this
  obtain ⟨p₀, hp₀Z, hp₀_min⟩ :=
    hZ_comp.exists_isMinOn (Set.ne_empty_iff_nonempty.mp hZ_empty)
      (Complex.continuous_re.comp continuous_snd).continuousOn
  have hp₀_re_pos : 0 < p₀.2.re := by
    have hz_ball : ‖p₀.1‖ < 1 := by
      have : ‖p₀.1‖ ≤ r := by simpa [Metric.mem_closedBall] using hp₀Z.1.1
      linarith
    have hp₀_spec : p₀.2 ∈ spectrum ℂ (T.rkcqSymbol p₀.1) := by
      rw [spectrum.mem_iff]
      intro hunit
      have hdet_u : IsUnit (D p₀) := by
        have := (Matrix.isUnit_iff_isUnit_det _).mp hunit
        simpa [D, Algebra.algebraMap_eq_smul_one] using this
      exact hdet_u.ne_zero hp₀Z.2
    exact re_pos_of_mem_spectrum_rkcqSymbol hA hast hinf hz_ball hp₀_spec
  exact ⟨p₀.2.re, hp₀_re_pos, fun z hz μ hμ ↦ hp₀_min (hspec_in_Z z hz μ hμ)⟩

/-- Scaling step-size bound ensuring `spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ {w | σ₀ < w.re}`
on `closedBall 0 r` (`r < 1`) for all small `h > 0` (and for ALL `h > 0` if `σ₀ ≤ 0`). -/
theorem exists_step_spectrum_rkcqSymbol_subset {T : ButcherTableau s} (hA : IsUnit T.matrix.det)
    (hast : T.IsAStable) (hinf : ‖T.stabilityAtInfinity‖ < 1) {r : ℝ} (hr1 : r < 1) (σ₀ : ℝ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h ∈ Set.Ioc 0 h₀, ∀ z ∈ Metric.closedBall (0 : ℂ) r,
      spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ {w : ℂ | σ₀ < w.re} := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_pos_re_bound_spectrum_rkcqSymbol hA hast hinf hr1
  let h₀ : ℝ := c₀ / (max σ₀ 0 + 1)
  have hh₀_pos : 0 < h₀ := div_pos hc₀_pos (by positivity)
  refine ⟨h₀, hh₀_pos, fun h hh z hz w hw ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hmul_mem : (h : ℂ) * w ∈ spectrum ℂ (T.rkcqSymbol z) := by
    rw [spectrum.mem_iff]
    intro hunit
    have hscale : algebraMap ℂ (Matrix (Fin s) (Fin s) ℂ) w - (h⁻¹ : ℂ) • T.rkcqSymbol z =
        (h⁻¹ : ℂ) • (algebraMap ℂ (Matrix (Fin s) (Fin s) ℂ) ((h : ℂ) * w) - T.rkcqSymbol z) := by
      have hne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh_pos.ne'
      simp only [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, inv_mul_cancel_left₀ hne]
    have hinv_u : IsUnit (h⁻¹ : ℂ) := isUnit_iff_ne_zero.mpr
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr hh_pos.ne'))
    have hunit2 : IsUnit (algebraMap ℂ (Matrix (Fin s) (Fin s) ℂ) w -
        (h⁻¹ : ℂ) • T.rkcqSymbol z) := by
      rw [hscale, Algebra.smul_def]
      exact (hinv_u.map (algebraMap ℂ (Matrix (Fin s) (Fin s) ℂ))).mul hunit
    exact (spectrum.notMem_iff.mpr hunit2) hw
  have hc₀_le := hc₀ z hz ((h : ℂ) * w) hmul_mem
  have hre : ((h : ℂ) * w).re = h * w.re := by simp
  rw [hre] at hc₀_le
  have hbound : h * (max σ₀ 0 + 1) ≤ c₀ := (le_div_iff₀ (by positivity)).mp hh.2
  have h1 : h * σ₀ < h * (max σ₀ 0 + 1) := by
    have : σ₀ < max σ₀ 0 + 1 := lt_of_le_of_lt (le_max_left σ₀ 0) (lt_add_one _)
    exact mul_lt_mul_of_pos_left this hh_pos
  have h2 : h * σ₀ < h * w.re := lt_of_lt_of_le (h1.trans_le hbound) hc₀_le
  exact lt_of_mul_lt_mul_left h2 hh_pos.le

/-- When `σ₀ ≤ 0`, `spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ {w | σ₀ < w.re}` holds for ALL
`h > 0` on any disc `closedBall 0 r` (`r < 1`). -/
theorem spectrum_rkcqSymbol_subset_of_nonpos {T : ButcherTableau s} (hA : IsUnit T.matrix.det)
    (hast : T.IsAStable) (hinf : ‖T.stabilityAtInfinity‖ < 1) {r σ₀ : ℝ} (hr1 : r < 1)
    (hσ₀ : σ₀ ≤ 0) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ {w : ℂ | σ₀ < w.re} := by
  intro w hw
  have hz_norm : ‖z‖ < 1 := by
    have : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall] using hz
    linarith
  have hmul_mem : (h : ℂ) * w ∈ spectrum ℂ (T.rkcqSymbol z) := by
    rw [spectrum.mem_iff]
    intro hunit
    have hscale : algebraMap ℂ (Matrix (Fin s) (Fin s) ℂ) w - (h⁻¹ : ℂ) • T.rkcqSymbol z =
        (h⁻¹ : ℂ) • (algebraMap ℂ (Matrix (Fin s) (Fin s) ℂ) ((h : ℂ) * w) - T.rkcqSymbol z) := by
      have hne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
      simp only [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, inv_mul_cancel_left₀ hne]
    have hinv_u : IsUnit (h⁻¹ : ℂ) := isUnit_iff_ne_zero.mpr
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr hh.ne'))
    have hunit2 : IsUnit (algebraMap ℂ (Matrix (Fin s) (Fin s) ℂ) w -
        (h⁻¹ : ℂ) • T.rkcqSymbol z) := by
      rw [hscale, Algebra.smul_def]
      exact (hinv_u.map (algebraMap ℂ (Matrix (Fin s) (Fin s) ℂ))).mul hunit
    exact (spectrum.notMem_iff.mpr hunit2) hw
  have hpos := re_pos_of_mem_spectrum_rkcqSymbol hA hast hinf hz_norm hmul_mem
  have hre : ((h : ℂ) * w).re = h * w.re := by simp
  rw [hre] at hpos
  have hw_pos : 0 < w.re := (mul_pos_iff_of_pos_left hh).mp hpos
  exact hσ₀.trans_lt hw_pos

/-- Exact Sherman–Morrison expansion for the RKCQ generating symbol when `IsUnit T.matrix.det`,
`‖T.stabilityAtInfinity‖ < 1`, and `‖z‖ < 1`:
`T.rkcqSymbol z = A⁻¹ - (z / (1 - z R(∞))) • (A⁻¹ 𝟙 bᵀ A⁻¹)`. -/
theorem rkcqSymbol_eq_shermanMorrison {T : ButcherTableau s} (hA : IsUnit T.matrix.det)
    (hinf : ‖T.stabilityAtInfinity‖ < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    T.rkcqSymbol z =
      T.complexMatrix⁻¹ -
        (z / (1 - z * (T.stabilityAtInfinity : ℂ))) •
          (T.complexMatrix⁻¹ * Matrix.vecMulVec (fun _ ↦ 1) T.complexWeights *
            T.complexMatrix⁻¹) := by
  have hAc := isUnit_complexMatrix_det hA
  have hAAinv : T.complexMatrix * T.complexMatrix⁻¹ = 1 := Matrix.mul_nonsing_inv _ hAc
  have hz1 : z ≠ 1 := by intro h; rw [h, norm_one] at hz; exact lt_irrefl 1 hz
  have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hnorm_prod : ‖z * (T.stabilityAtInfinity : ℂ)‖ < 1 := by
    rw [norm_mul]
    calc ‖z‖ * ‖(T.stabilityAtInfinity : ℂ)‖ ≤ ‖z‖ * 1 :=
        mul_le_mul_of_nonneg_left (by simpa [Complex.norm_real] using hinf.le) (norm_nonneg z)
      _ < 1 := by simpa using hz
  have h1zr : 1 - z * (T.stabilityAtInfinity : ℂ) ≠ 0 := by
    intro h0
    have h1 : z * (T.stabilityAtInfinity : ℂ) = 1 := by linear_combination -h0
    rw [h1, norm_one] at hnorm_prod
    exact lt_irrefl 1 hnorm_prod
  set U : Matrix (Fin s) (Fin s) ℂ :=
    Matrix.vecMulVec (fun _ : Fin s ↦ (1 : ℂ)) T.complexWeights
  have hdot : dotProduct T.complexWeights (T.complexMatrix⁻¹ *ᵥ 1) =
      1 - (T.stabilityAtInfinity : ℂ) := dotProduct_complexWeights_inv hA
  have hU2 : U * T.complexMatrix⁻¹ * U = (1 - (T.stabilityAtInfinity : ℂ)) • U := by
    ext i j
    simp only [U, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      dotProduct, Matrix.mulVec, Pi.one_apply] at hdot ⊢
    calc ∑ k : Fin s, (∑ l : Fin s, 1 * T.complexWeights l * T.complexMatrix⁻¹ l k) *
          (1 * T.complexWeights j)
        = (∑ l : Fin s, T.complexWeights l * ∑ k : Fin s, T.complexMatrix⁻¹ l k * 1) *
            T.complexWeights j := by
          simp only [one_mul, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (1 - (T.stabilityAtInfinity : ℂ)) * (1 * T.complexWeights j) := by
          rw [hdot, one_mul]
  set c : ℂ := z / (1 - z)
  set d : ℂ := z / (1 - z * (T.stabilityAtInfinity : ℂ))
  have hcoeff : c - d - c * d * (1 - (T.stabilityAtInfinity : ℂ)) = 0 := by
    dsimp only [c, d]
    field_simp [h1z, h1zr]
    ring
  rw [rkcqSymbol_def]
  refine Matrix.inv_eq_right_inv ?_
  rw [rkcqPencil_def]
  calc (T.complexMatrix + c • U) *
        (T.complexMatrix⁻¹ - d • (T.complexMatrix⁻¹ * U * T.complexMatrix⁻¹))
      = T.complexMatrix * T.complexMatrix⁻¹ -
          d • (T.complexMatrix * T.complexMatrix⁻¹ * U * T.complexMatrix⁻¹) +
          c • (U * T.complexMatrix⁻¹) -
          (c * d) • ((U * T.complexMatrix⁻¹ * U) * T.complexMatrix⁻¹) := by
        rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm d c, ← Matrix.mul_assoc,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        abel
    _ = 1 - d • (U * T.complexMatrix⁻¹) + c • (U * T.complexMatrix⁻¹) -
          (c * d * (1 - (T.stabilityAtInfinity : ℂ))) • (U * T.complexMatrix⁻¹) := by
        rw [hAAinv, Matrix.one_mul, hU2, Matrix.smul_mul, smul_smul]
    _ = 1 + (c - d - c * d * (1 - (T.stabilityAtInfinity : ℂ))) • (U * T.complexMatrix⁻¹) := by
        rw [sub_smul, sub_smul]; abel
    _ = 1 := by rw [hcoeff, zero_smul, add_zero]

end RKCQSymbol

end ButcherTableau

/-! ### 3. Holomorphic Functional Calculus Kernel Symbol and RKCQ Weights -/

namespace NumericalAnalysis

section RKCQWeights

/-- Matrix-valued RKCQ kernel symbol `K(γ(z) / h)` defined on `spectrum ℂ (h⁻¹ • γ(z)) ⊆ U` via
TauCeti's holomorphic functional calculus (and `0` outside the spectral inclusion locus). -/
noncomputable def rkcqKernelSymbol {s : ℕ} (T : ButcherTableau s) (K : ℂ → ℂ)
    (U : TopologicalSpace.Opens ℂ) (hU : DifferentiableOn ℂ K (U : Set ℂ)) (h : ℝ) (z : ℂ) :
    Matrix (Fin s) (Fin s) ℂ := by
  classical
  exact if hspec : spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ (U : Set ℂ) then
    TauCeti.holomorphicCalculusOn ((h⁻¹ : ℂ) • T.rkcqSymbol z) U hspec
      (TauCeti.HolomorphicFunctions.of U K hU)
  else 0

/-- Unfolding lemma for `NumericalAnalysis.rkcqKernelSymbol`. -/
lemma rkcqKernelSymbol_def {s : ℕ} (T : ButcherTableau s) (K : ℂ → ℂ)
    (U : TopologicalSpace.Opens ℂ) (hU : DifferentiableOn ℂ K (U : Set ℂ)) (h : ℝ) (z : ℂ) :
    rkcqKernelSymbol T K U hU h z =
      (by
        classical
        exact if hspec : spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ (U : Set ℂ) then
          TauCeti.holomorphicCalculusOn ((h⁻¹ : ℂ) • T.rkcqSymbol z) U hspec
            (TauCeti.HolomorphicFunctions.of U K hU)
        else 0) := by
  rw [rkcqKernelSymbol]

/-- Evaluation of `NumericalAnalysis.rkcqKernelSymbol` when
`spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ U`. -/
theorem rkcqKernelSymbol_eq_of_subset {s : ℕ} {T : ButcherTableau s} {K : ℂ → ℂ}
    {U : TopologicalSpace.Opens ℂ} {hU : DifferentiableOn ℂ K (U : Set ℂ)} {h : ℝ} {z : ℂ}
    (hspec : spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ (U : Set ℂ)) :
    rkcqKernelSymbol T K U hU h z =
      TauCeti.holomorphicCalculusOn ((h⁻¹ : ℂ) • T.rkcqSymbol z) U hspec
        (TauCeti.HolomorphicFunctions.of U K hU) := by
  classical
  simp [rkcqKernelSymbol_def, hspec]

/-- Constant transfer function `K ≡ 1` maps to the identity matrix. -/
theorem rkcqKernelSymbol_one {s : ℕ} {T : ButcherTableau s}
    {U : TopologicalSpace.Opens ℂ} (hU : DifferentiableOn ℂ (fun _ : ℂ ↦ (1 : ℂ)) (U : Set ℂ))
    {h : ℝ} {z : ℂ} (hspec : spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ (U : Set ℂ)) :
    rkcqKernelSymbol T (fun _ : ℂ ↦ (1 : ℂ)) U hU h z = 1 := by
  rw [rkcqKernelSymbol_eq_of_subset hspec]
  have h1 : TauCeti.HolomorphicFunctions.of U (fun _ : ℂ ↦ (1 : ℂ)) hU = 1 := by
    ext w; simp
  rw [h1, map_one]

/-- Identity transfer function `K(s) = s` maps to `h⁻¹ • γ(z)`. -/
theorem rkcqKernelSymbol_id {s : ℕ} {T : ButcherTableau s}
    {U : TopologicalSpace.Opens ℂ} (hU : DifferentiableOn ℂ (id : ℂ → ℂ) (U : Set ℂ))
    {h : ℝ} {z : ℂ} (hspec : spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ (U : Set ℂ)) :
    rkcqKernelSymbol T id U hU h z = (h⁻¹ : ℂ) • T.rkcqSymbol z := by
  rw [rkcqKernelSymbol_eq_of_subset hspec, TauCeti.holomorphicCalculusOn_id]

/-- Multiplicativity of `NumericalAnalysis.rkcqKernelSymbol` for products `K₁ * K₂`. -/
theorem rkcqKernelSymbol_mul {s : ℕ} {T : ButcherTableau s} {K₁ K₂ : ℂ → ℂ}
    {U : TopologicalSpace.Opens ℂ} (hU₁ : DifferentiableOn ℂ K₁ (U : Set ℂ))
    (hU₂ : DifferentiableOn ℂ K₂ (U : Set ℂ))
    (hU₁₂ : DifferentiableOn ℂ (fun w ↦ K₁ w * K₂ w) (U : Set ℂ))
    {h : ℝ} {z : ℂ} (hspec : spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ (U : Set ℂ)) :
    rkcqKernelSymbol T (fun w ↦ K₁ w * K₂ w) U hU₁₂ h z =
      rkcqKernelSymbol T K₁ U hU₁ h z * rkcqKernelSymbol T K₂ U hU₂ h z := by
  rw [rkcqKernelSymbol_eq_of_subset hspec, rkcqKernelSymbol_eq_of_subset hspec,
    rkcqKernelSymbol_eq_of_subset hspec]
  have hmul : TauCeti.HolomorphicFunctions.of U (fun w ↦ K₁ w * K₂ w) hU₁₂ =
      TauCeti.HolomorphicFunctions.of U K₁ hU₁ * TauCeti.HolomorphicFunctions.of U K₂ hU₂ := by
    ext w; simp
  rw [hmul, map_mul]

private lemma differentiableOn_holomorphicCalculusOn {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {a : ℂ → A} {K : ℂ → ℂ}
    {U : TopologicalSpace.Opens ℂ} (hU : DifferentiableOn ℂ K (U : Set ℂ))
    {S : Set ℂ} (hS_open : IsOpen S) (ha_diff : DifferentiableOn ℂ a S)
    (hspec : ∀ z ∈ S, spectrum ℂ (a z) ⊆ (U : Set ℂ))
    (f : ℂ → A)
    (hf_eq : ∀ z ∈ S, ∀ hsp : spectrum ℂ (a z) ⊆ (U : Set ℂ),
      f z = TauCeti.holomorphicCalculusOn (a z) U hsp
        (TauCeti.HolomorphicFunctions.of U K hU)) :
    DifferentiableOn ℂ f S := by
  intro z₀ hz₀
  obtain ⟨Γ, hΓ, hn, hw⟩ :=
    (spectrum.isCompact ℂ (a z₀)).exists_cycle_windingNumber_eq_one U.isOpen (hspec z₀ hz₀)
  let V₁ : Set {w : ℂ // w ∉ TauCeti.Contour.Cycle.trace Γ} :=
    {w | TauCeti.Contour.Cycle.windingNumber w.val Γ = 1}
  have hV₁_open : IsOpen V₁ :=
    (TauCeti.Contour.Cycle.isLocallyConstant_windingNumber Γ).isOpen_fiber 1
  have htr_open : IsOpen (TauCeti.Contour.Cycle.trace Γ)ᶜ :=
    (TauCeti.Contour.Cycle.isCompact_trace Γ).isClosed.isOpen_compl
  let V : Set ℂ := (U : Set ℂ) ∩ (Subtype.val '' V₁)
  have hV_open : IsOpen V := U.isOpen.inter (htr_open.isOpenMap_subtypeVal _ hV₁_open)
  have ha₀V : spectrum ℂ (a z₀) ⊆ V := by
    intro w hwm
    have hwU : w ∈ (U : Set ℂ) := hspec z₀ hz₀ hwm
    have hw_not : w ∉ TauCeti.Contour.Cycle.trace Γ := fun hwt ↦
      (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hwt).2 hwm
    exact ⟨hwU, ⟨⟨w, hw_not⟩, hw w hwm, rfl⟩⟩
  have hev_a : ∀ᶠ b in 𝓝 (a z₀), spectrum ℂ b ⊆ V := by
    simpa only [Set.disjoint_compl_left_iff_subset] using
      spectrum.eventually_disjoint_of_isClosed hV_open.isClosed_compl
        (Set.disjoint_compl_left_iff_subset.mpr ha₀V)
  have ha_cont : ContinuousAt a z₀ := (ha_diff.differentiableAt (hS_open.mem_nhds hz₀)).continuousAt
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp
    ((ha_cont.eventually hev_a).and (hS_open.mem_nhds hz₀))
  have heq_ball : ∀ z ∈ Metric.ball z₀ r₀,
      f z = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        TauCeti.Contour.Cycle.integral (fun w ↦ K w • resolvent (a z) w) Γ := by
    intro z hz
    have hV_z : spectrum ℂ (a z) ⊆ V := (hr₀_sub hz).1
    have hU_z : spectrum ℂ (a z) ⊆ (U : Set ℂ) := hV_z.trans Set.inter_subset_left
    have hΓ_z : Γ.IsIn ((U : Set ℂ) \ spectrum ℂ (a z)) :=
      TauCeti.Contour.Cycle.isIn_iff.mpr fun w hwt ↦
        ⟨(TauCeti.Contour.Cycle.isIn_iff.mp hΓ hwt).1,
          fun hws ↦ by obtain ⟨⟨w', hw'⟩, _, rfl⟩ := (hV_z hws).2; exact hw' hwt⟩
    have hw_z : ∀ w ∈ spectrum ℂ (a z), TauCeti.Contour.Cycle.windingNumber w Γ = 1 :=
      fun w hws ↦ by obtain ⟨⟨w', _⟩, hw', rfl⟩ := (hV_z hws).2; exact hw'
    rw [hf_eq z (hr₀_sub hz).2 hU_z,
      TauCeti.holomorphicCalculusOn_eq_integral (a z) U hU_z _ Γ hΓ_z hn hw_z]
    congr 1
    refine TauCeti.Contour.Cycle.integral_congr fun w hwt ↦ ?_
    have hwU : w ∈ (U : Set ℂ) := (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hwt).1
    rw [TauCeti.HolomorphicFunctions.extend_apply _ ⟨w, hwU⟩,
      TauCeti.HolomorphicFunctions.of_apply]
  have hr₂_pos : 0 < r₀ / 2 := half_pos hr₀_pos
  have hclosed_sub : Metric.closedBall z₀ (r₀ / 2) ⊆ Metric.ball z₀ r₀ :=
    Metric.closedBall_subset_ball (half_lt_self hr₀_pos)
  have hterm_diff : ∀ γ ∈ FreeAddCommGroup.support Γ,
      DifferentiableAt ℂ
        (fun z ↦ ∫ t in γ.a..γ.b, deriv (⇑γ) t • (K (γ t) • resolvent (a z) (γ t))) z₀ := by
    intro γ hγ
    have hγ_res : ∀ z ∈ Metric.closedBall z₀ (r₀ / 2), ∀ t ∈ Set.uIcc γ.a γ.b,
        γ t ∈ resolventSet ℂ (a z) := by
      intro z hz t ht
      have hV_z : spectrum ℂ (a z) ⊆ V := (hr₀_sub (hclosed_sub hz)).1
      have htr : γ t ∈ TauCeti.Contour.Cycle.trace Γ :=
        (TauCeti.Contour.Cycle.mem_trace_iff.mpr ⟨γ, hγ, t, ht, rfl⟩)
      refine spectrum.notMem_iff.mp fun hs ↦ ?_
      obtain ⟨⟨w', hw'⟩, _, heq⟩ := (hV_z hs).2
      rw [← heq] at htr
      exact hw' htr
    have ha'_cont : ContinuousOn (deriv a) (Metric.closedBall z₀ (r₀ / 2)) := by
      have ha_ball : DifferentiableOn ℂ a (Metric.ball z₀ r₀) :=
        ha_diff.mono fun z hz ↦ (hr₀_sub hz).2
      exact (ha_ball.deriv Metric.isOpen_ball).continuousOn.mono hclosed_sub
    have ha_cont_cb : ContinuousOn a (Metric.closedBall z₀ (r₀ / 2)) :=
      (ha_diff.mono fun z hz ↦ (hr₀_sub (hclosed_sub hz)).2).continuousOn
    have hsnd_γ : ContinuousOn (fun p : ℂ × ℝ ↦ γ p.2)
        (Metric.closedBall z₀ (r₀ / 2) ×ˢ Set.uIcc γ.a γ.b) :=
      γ.continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2
    have hfst_a : ContinuousOn (fun p : ℂ × ℝ ↦ a p.1)
        (Metric.closedBall z₀ (r₀ / 2) ×ˢ Set.uIcc γ.a γ.b) :=
      ha_cont_cb.comp continuousOn_fst fun _ hp ↦ hp.1
    have hdiff_mat : ContinuousOn (fun p : ℂ × ℝ ↦ algebraMap ℂ A (γ p.2) - a p.1)
        (Metric.closedBall z₀ (r₀ / 2) ×ˢ Set.uIcc γ.a γ.b) :=
      ((continuous_algebraMap ℂ A).comp_continuousOn hsnd_γ).sub hfst_a
    have hunit : ∀ p ∈ Metric.closedBall z₀ (r₀ / 2) ×ˢ Set.uIcc γ.a γ.b,
        IsUnit (algebraMap ℂ A (γ p.2) - a p.1) :=
      fun p hp ↦ spectrum.mem_resolventSet_iff.mp (hγ_res p.1 hp.1 p.2 hp.2)
    have hres_cont : ContinuousOn (fun p : ℂ × ℝ ↦ resolvent (a p.1) (γ p.2))
        (Metric.closedBall z₀ (r₀ / 2) ×ˢ Set.uIcc γ.a γ.b) := by
      intro p hp
      have hu := hunit p hp
      have hinv_at : ContinuousAt Ring.inverse (algebraMap ℂ A (γ p.2) - a p.1) := by
        rw [← hu.unit_spec]
        exact NormedRing.inverse_continuousAt hu.unit
      exact hinv_at.continuousWithinAt.comp
        (f := fun q : ℂ × ℝ ↦ algebraMap ℂ A (γ q.2) - a q.1)
        (g := Ring.inverse) (t := Set.univ) (hdiff_mat p hp) (Set.mapsTo_univ _ _)
    have hK_cont : ContinuousOn (fun t ↦ K (γ t)) (Set.uIcc γ.a γ.b) :=
      hU.continuousOn.comp γ.continuousOn fun t ht ↦
        (TauCeti.Contour.Cycle.isIn_iff.mp hΓ
          (TauCeti.Contour.Cycle.mem_trace_iff.mpr ⟨γ, hγ, t, ht, rfl⟩)).1
    let g' : ℂ → ℝ → A := fun z t ↦
      K (γ t) • (resolvent (a z) (γ t) * deriv a z * resolvent (a z) (γ t))
    have hsnd_K : ContinuousOn (fun p : ℂ × ℝ ↦ K (γ p.2))
        (Metric.closedBall z₀ (r₀ / 2) ×ˢ Set.uIcc γ.a γ.b) :=
      hK_cont.comp continuousOn_snd fun _ hp ↦ hp.2
    have hfst_a' : ContinuousOn (fun p : ℂ × ℝ ↦ deriv a p.1)
        (Metric.closedBall z₀ (r₀ / 2) ×ˢ Set.uIcc γ.a γ.b) :=
      ha'_cont.comp continuousOn_fst fun _ hp ↦ hp.1
    have hg'_cont : ContinuousOn (fun p : ℂ × ℝ ↦ g' p.1 p.2)
        (Metric.closedBall z₀ (r₀ / 2) ×ˢ Set.uIcc γ.a γ.b) :=
      hsnd_K.smul ((hres_cont.mul hfst_a').mul hres_cont)
    obtain ⟨M_k, hM_k⟩ :=
      ((isCompact_closedBall z₀ (r₀ / 2)).prod isCompact_uIcc).exists_bound_of_continuousOn hg'_cont
    let F : ℂ → ℝ → A := fun z t ↦ deriv (⇑γ) t • (K (γ t) • resolvent (a z) (γ t))
    let F' : ℂ → ℝ → A := fun z t ↦ deriv (⇑γ) t • g' z t
    have hF_int : ∀ z ∈ Metric.closedBall z₀ (r₀ / 2), IntervalIntegrable (F z) volume γ.a γ.b := by
      intro z hz
      have hres_t : ContinuousOn (fun t : ℝ ↦ resolvent (a z) (γ t)) (Set.uIcc γ.a γ.b) :=
        hres_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦ ⟨hz, ht⟩
      exact γ.intervalIntegrable_deriv.smul_continuousOn (hK_cont.smul hres_t)
    have hF_meas : ∀ᶠ z in 𝓝 z₀,
        AEStronglyMeasurable (F z) (volume.restrict (Set.uIoc γ.a γ.b)) := by
      filter_upwards [Metric.closedBall_mem_nhds z₀ hr₂_pos] with z hz
      exact (hF_int z hz).def'.aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.uIoc γ.a γ.b)) := by
      have hcont_t : ContinuousOn (fun t : ℝ ↦ g' z₀ t) (Set.uIcc γ.a γ.b) :=
        hg'_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ ht ↦ ⟨Metric.mem_closedBall_self hr₂_pos.le, ht⟩
      exact (γ.intervalIntegrable_deriv.smul_continuousOn hcont_t).def'.aestronglyMeasurable
    have h_diff : ∀ᵐ t ∂volume, t ∈ Set.uIoc γ.a γ.b →
        ∀ z ∈ Metric.ball z₀ (r₀ / 2), HasDerivAt (fun x ↦ F x t) (F' z t) z := by
      refine Filter.Eventually.of_forall fun t ht z hz ↦ ?_
      have ht_uIcc : t ∈ Set.uIcc γ.a γ.b := Set.uIoc_subset_uIcc ht
      have hz_cb : z ∈ Metric.closedBall z₀ (r₀ / 2) := Metric.ball_subset_closedBall hz
      have hres_d := (spectrum.hasFDerivAt_resolvent (hγ_res z hz_cb t ht_uIcc)).comp_hasDerivAt z
        ((ha_diff.differentiableAt (hS_open.mem_nhds (hr₀_sub (hclosed_sub hz_cb)).2)).hasDerivAt)
      have hres_d' : HasDerivAt (fun x ↦ resolvent (a x) (γ t))
          (resolvent (a z) (γ t) * deriv a z * resolvent (a z) (γ t)) z := by
        simpa [Function.comp_def, ContinuousLinearMap.mulLeftRight_apply] using hres_d
      exact (hres_d'.const_smul (K (γ t))).const_smul (deriv (⇑γ) t)
    have h_bound : ∀ᵐ t ∂volume, t ∈ Set.uIoc γ.a γ.b →
        ∀ z ∈ Metric.ball z₀ (r₀ / 2), ‖F' z t‖ ≤ ‖deriv (⇑γ) t‖ * max M_k 0 := by
      refine Filter.Eventually.of_forall fun t ht z hz ↦ ?_
      have hp : (z, t) ∈ Metric.closedBall z₀ (r₀ / 2) ×ˢ Set.uIcc γ.a γ.b :=
        ⟨Metric.ball_subset_closedBall hz, Set.uIoc_subset_uIcc ht⟩
      dsimp only [F']
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((hM_k (z, t) hp).trans (le_max_left M_k 0)) (norm_nonneg _)
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z₀ hr₂_pos) hF_meas (hF_int z₀ (Metric.mem_closedBall_self hr₂_pos.le))
      hF'_meas h_bound ((γ.intervalIntegrable_deriv.norm).mul_const _) h_diff).2.differentiableAt
  have hsum_diff : DifferentiableAt ℂ
      (fun z ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        TauCeti.Contour.Cycle.integral (fun w ↦ K w • resolvent (a z) w) Γ) z₀ := by
    have hsum : DifferentiableAt ℂ
        (fun z ↦ ∑ γ ∈ FreeAddCommGroup.support Γ,
          ((FreeAddCommGroup.coeff γ Γ : ℂ)) •
            ∫ t in γ.a..γ.b, deriv (⇑γ) t • (K (γ t) • resolvent (a z) (γ t))) z₀ :=
      DifferentiableAt.fun_sum fun γ hγ ↦
        (hterm_diff γ hγ).const_smul ((FreeAddCommGroup.coeff γ Γ : ℂ))
    have heq_int : ∀ z, TauCeti.Contour.Cycle.integral (fun w ↦ K w • resolvent (a z) w) Γ =
        ∑ γ ∈ FreeAddCommGroup.support Γ,
          ((FreeAddCommGroup.coeff γ Γ : ℂ)) •
            ∫ t in γ.a..γ.b, deriv (⇑γ) t • (K (γ t) • resolvent (a z) (γ t)) := by
      intro z
      rw [TauCeti.Contour.Cycle.integral_eq_sum_support]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      exact (Int.cast_smul_eq_zsmul ℂ (FreeAddCommGroup.coeff γ Γ) _).symm
    simp_rw [heq_int]
    exact hsum.const_smul ((2 * Real.pi * Complex.I : ℂ)⁻¹)
  have hev_eq : f =ᶠ[𝓝 z₀]
      fun z ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        TauCeti.Contour.Cycle.integral (fun w ↦ K w • resolvent (a z) w) Γ :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hr₀_pos) heq_ball
  exact (hsum_diff.congr_of_eventuallyEq hev_eq).differentiableWithinAt

/-- Holomorphicity of `NumericalAnalysis.rkcqKernelSymbol` on any open set `S ⊆ ball 0 1` where
`spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ U`. -/
theorem differentiableOn_rkcqKernelSymbol {s : ℕ} {T : ButcherTableau s}
    (hA : IsUnit T.matrix.det) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    {K : ℂ → ℂ} {U : TopologicalSpace.Opens ℂ} (hU : DifferentiableOn ℂ K (U : Set ℂ))
    {h : ℝ} {S : Set ℂ} (hS_open : IsOpen S) (hS_sub : S ⊆ Metric.ball 0 1)
    (hspec : ∀ z ∈ S, spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ (U : Set ℂ)) :
    DifferentiableOn ℂ (rkcqKernelSymbol T K U hU h) S :=
  differentiableOn_holomorphicCalculusOn hU hS_open
    (((ButcherTableau.differentiableOn_rkcqSymbol hA hinf).mono hS_sub).const_smul (h⁻¹ : ℂ))
    hspec (rkcqKernelSymbol T K U hU h) (fun _ _ hsp ↦ rkcqKernelSymbol_eq_of_subset hsp)

/-- RKCQ matrix convolution weights `W_n = (2πi)⁻¹ ∮_{|z|=R} z^{-n-1} K(γ(z)/h) dz`. -/
noncomputable def rkcqWeight {s : ℕ} (T : ButcherTableau s) (K : ℂ → ℂ)
    (U : TopologicalSpace.Opens ℂ) (hU : DifferentiableOn ℂ K (U : Set ℂ))
    (R h : ℝ) (n : ℕ) : Matrix (Fin s) (Fin s) ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ •
    ∮ z in C(0, R), (1 / (z - 0) ^ (n + 1)) • rkcqKernelSymbol T K U hU h z

/-- Unfolding lemma for `NumericalAnalysis.rkcqWeight`. -/
lemma rkcqWeight_def {s : ℕ} (T : ButcherTableau s) (K : ℂ → ℂ)
    (U : TopologicalSpace.Opens ℂ) (hU : DifferentiableOn ℂ K (U : Set ℂ)) (R h : ℝ) (n : ℕ) :
    rkcqWeight T K U hU R h n =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ z in C(0, R), (1 / (z - 0) ^ (n + 1)) • rkcqKernelSymbol T K U hU h z := by
  rw [rkcqWeight]

/-- Cauchy Taylor-derivative representation `W_n = (n!)⁻¹ • (d^n/dz^n)|_{z=0} K(γ(z)/h)`. -/
theorem rkcqWeight_eq_iteratedDeriv {s : ℕ} {T : ButcherTableau s}
    (hA : IsUnit T.matrix.det) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    {K : ℂ → ℂ} {U : TopologicalSpace.Opens ℂ} (hU : DifferentiableOn ℂ K (U : Set ℂ))
    {R r₀ h : ℝ} (hR0 : 0 < R) (hRr : R < r₀) (hr1 : r₀ ≤ 1)
    (hspec : ∀ z ∈ Metric.ball (0 : ℂ) r₀, spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ (U : Set ℂ))
    (n : ℕ) :
    rkcqWeight T K U hU R h n =
      ((n.factorial : ℂ)⁻¹) • iteratedDeriv n (rkcqKernelSymbol T K U hU h) 0 := by
  have hdiff : DifferentiableOn ℂ (rkcqKernelSymbol T K U hU h) (Metric.closedBall 0 R) :=
    (differentiableOn_rkcqKernelSymbol hA hinf hU Metric.isOpen_ball
      (Metric.ball_subset_ball hr1) hspec).mono (Metric.closedBall_subset_ball hRr)
  rw [rkcqWeight_def, hdiff.circleIntegral_one_div_sub_center_pow_smul hR0 n, smul_smul]
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  congr 1
  field_simp [h2pi]

/-- Radius independence of `NumericalAnalysis.rkcqWeight`:
`W_n` does not depend on `R ∈ (0, r₀)`. -/
theorem rkcqWeight_eq_of_radius {s : ℕ} {T : ButcherTableau s}
    (hA : IsUnit T.matrix.det) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    {K : ℂ → ℂ} {U : TopologicalSpace.Opens ℂ} (hU : DifferentiableOn ℂ K (U : Set ℂ))
    {R₁ R₂ r₀ h : ℝ} (hR1 : 0 < R₁) (hR2 : 0 < R₂) (hR1r : R₁ < r₀) (hR2r : R₂ < r₀)
    (hr1 : r₀ ≤ 1)
    (hspec : ∀ z ∈ Metric.ball (0 : ℂ) r₀, spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ (U : Set ℂ))
    (n : ℕ) :
    rkcqWeight T K U hU R₁ h n = rkcqWeight T K U hU R₂ h n := by
  rw [rkcqWeight_eq_iteratedDeriv hA hinf hU hR1 hR1r hr1 hspec n,
    rkcqWeight_eq_iteratedDeriv hA hinf hU hR2 hR2r hr1 hspec n]

/-- Real-valued RKCQ matrix convolution weights obtained entrywise via `Complex.re`. -/
noncomputable def rkcqWeightReal {s : ℕ} (T : ButcherTableau s) (K : ℂ → ℂ)
    (U : TopologicalSpace.Opens ℂ) (hU : DifferentiableOn ℂ K (U : Set ℂ))
    (R h : ℝ) (n : ℕ) : Matrix (Fin s) (Fin s) ℝ :=
  (rkcqWeight T K U hU R h n).map Complex.re

/-- Unfolding lemma for `NumericalAnalysis.rkcqWeightReal`. -/
lemma rkcqWeightReal_def {s : ℕ} (T : ButcherTableau s) (K : ℂ → ℂ)
    (U : TopologicalSpace.Opens ℂ) (hU : DifferentiableOn ℂ K (U : Set ℂ)) (R h : ℝ) (n : ℕ) :
    rkcqWeightReal T K U hU R h n = (rkcqWeight T K U hU R h n).map Complex.re := by
  rw [rkcqWeightReal]

@[simp]
lemma rkcqWeightReal_apply {s : ℕ} (T : ButcherTableau s) (K : ℂ → ℂ)
    (U : TopologicalSpace.Opens ℂ) (hU : DifferentiableOn ℂ K (U : Set ℂ))
    (R h : ℝ) (n : ℕ) (i j : Fin s) :
    rkcqWeightReal T K U hU R h n i j = (rkcqWeight T K U hU R h n i j).re := by
  rw [rkcqWeightReal_def, Matrix.map_apply]

private lemma dslope_poly_remainder (U : TopologicalSpace.Opens ℂ) :
    ∀ (L : List ℂ), (∀ μ ∈ L, μ ∈ (U : Set ℂ)) →
      ∀ (g : ℂ → ℂ), DifferentiableOn ℂ g (U : Set ℂ) →
        ∃ q : Polynomial ℂ, ∃ r : ℂ → ℂ, DifferentiableOn ℂ r (U : Set ℂ) ∧
          ∀ w ∈ (U : Set ℂ), g w = q.eval w + (L.map (fun μ ↦ w - μ)).prod * r w
  | [], _, g, hg => ⟨0, g, hg, fun w _ ↦ by simp⟩
  | μ :: L, hL, g, hg => by
    obtain ⟨q₁, r₁, hr₁, heq₁⟩ :=
      dslope_poly_remainder U L (fun x hx ↦ hL x (List.mem_cons_of_mem μ hx)) g hg
    have hμU : μ ∈ (U : Set ℂ) := hL μ (List.mem_cons_self)
    have hr₂ : DifferentiableOn ℂ (dslope r₁ μ) (U : Set ℂ) :=
      (Complex.differentiableOn_dslope (U.isOpen.mem_nhds hμU)).mpr hr₁
    let P_L : Polynomial ℂ := (L.map fun x ↦ Polynomial.X - Polynomial.C x).prod
    refine ⟨q₁ + Polynomial.C (r₁ μ) * P_L, dslope r₁ μ, hr₂, fun w hw ↦ ?_⟩
    have hdsl : (w - μ) * dslope r₁ μ w + r₁ μ = r₁ w := by
      have h := sub_smul_dslope r₁ μ w
      rw [smul_eq_mul] at h
      linear_combination h
    have hPL_eval : P_L.eval w = (L.map fun x ↦ w - x).prod := by
      simp only [P_L, Polynomial.eval_list_prod, List.map_map]
      congr 1
      simp [Function.comp_def]
    rw [heq₁ w hw]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hPL_eval,
      List.map_cons, List.prod_cons]
    calc q₁.eval w + (L.map fun x ↦ w - x).prod * r₁ w
        = q₁.eval w + (L.map fun x ↦ w - x).prod * ((w - μ) * dslope r₁ μ w + r₁ μ) := by
            rw [hdsl]
      _ = q₁.eval w + r₁ μ * (L.map fun x ↦ w - x).prod +
            (w - μ) * (L.map fun x ↦ w - x).prod * dslope r₁ μ w := by ring

private lemma differentiableOn_conj_comp_conj {U : TopologicalSpace.Opens ℂ}
    (hU_conj : ∀ w ∈ (U : Set ℂ), star w ∈ (U : Set ℂ))
    {r : ℂ → ℂ} (hr : DifferentiableOn ℂ r (U : Set ℂ)) :
    DifferentiableOn ℂ (fun w ↦ star (r (star w))) (U : Set ℂ) := by
  intro w₀ hw₀
  have hstar_diff : DifferentiableAt ℂ r (star w₀) :=
    hr.differentiableAt (U.isOpen.mem_nhds (hU_conj w₀ hw₀))
  have hlim : Tendsto (slope r (star w₀)) (𝓝[≠] (star w₀)) (𝓝 (deriv r (star w₀))) :=
    hasDerivAt_iff_tendsto_slope.mp hstar_diff.hasDerivAt
  have hmaps : Tendsto (fun w : ℂ ↦ star w) (𝓝[≠] w₀) (𝓝[≠] (star w₀)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_star.tendsto w₀).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw h0
      exact hw (star_injective h0)
  have hlim2 : Tendsto (fun w ↦ star (slope r (star w₀) (star w))) (𝓝[≠] w₀)
      (𝓝 (star (deriv r (star w₀)))) :=
    (continuous_star.tendsto _).comp (hlim.comp hmaps)
  have hslope_eq : (fun w ↦ slope (fun z ↦ star (r (star z))) w₀ w) =
      fun w ↦ star (slope r (star w₀) (star w)) := by
    ext w
    simp [slope_def_field]
  exact (hasDerivAt_iff_tendsto_slope.mpr
    (hslope_eq ▸ hlim2)).differentiableAt.differentiableWithinAt

private lemma holomorphicCalculusOn_conj_eq_of_conjMat {s : ℕ}
    {a : Matrix (Fin s) (Fin s) ℂ} (ha_conj : a.map (starRingEnd ℂ) = a)
    {U : TopologicalSpace.Opens ℂ} (hU_conj : ∀ w ∈ (U : Set ℂ), star w ∈ (U : Set ℂ))
    {K : ℂ → ℂ} (hU : DifferentiableOn ℂ K (U : Set ℂ))
    (hK_conj : ∀ w ∈ (U : Set ℂ), K (star w) = star (K w))
    (ha : spectrum ℂ a ⊆ (U : Set ℂ)) :
    (TauCeti.holomorphicCalculusOn a U ha (TauCeti.HolomorphicFunctions.of U K hU)).map
        (starRingEnd ℂ) =
      TauCeti.holomorphicCalculusOn a U ha (TauCeti.HolomorphicFunctions.of U K hU) := by
  let L : List ℂ := a.charpoly.roots.toList
  have hL_mem : ∀ μ ∈ L, μ ∈ (U : Set ℂ) := by
    intro μ hμ
    have hroot : a.charpoly.IsRoot μ :=
      Polynomial.isRoot_of_mem_roots (Multiset.mem_toList.mp hμ)
    have hdet : (μ • (1 : Matrix (Fin s) (Fin s) ℂ) - a).det = 0 := by
      have hsc : Matrix.scalar (Fin s) μ = μ • (1 : Matrix (Fin s) (Fin s) ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
      rw [← hsc, ← Matrix.eval_charpoly a μ]
      exact hroot
    have hnot : ¬ IsUnit (algebraMap ℂ (Matrix (Fin s) (Fin s) ℂ) μ - a) := by
      intro hu
      exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
        (by simpa [Algebra.algebraMap_eq_smul_one] using hdet)
    exact ha (spectrum.mem_iff.mpr hnot)
  have hsplits : a.charpoly.Splits := IsAlgClosed.splits a.charpoly
  have hchar_eq : ∀ w : ℂ, a.charpoly.eval w = (L.map (fun μ ↦ w - μ)).prod := by
    intro w
    have hprod : a.charpoly =
        (a.charpoly.roots.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod := by
      simpa using hsplits.eq_prod_roots_of_monic (Matrix.charpoly_monic a)
    rw [hprod]
    simp [L, Polynomial.eval_multiset_prod]
  obtain ⟨q, r, hr, hdecomp⟩ := dslope_poly_remainder U L hL_mem K hU
  have hcalc_eq : TauCeti.holomorphicCalculusOn a U ha (TauCeti.HolomorphicFunctions.of U K hU) =
      Polynomial.aeval a q := by
    let q_f := TauCeti.HolomorphicFunctions.of U (fun w ↦ q.eval w)
      q.differentiable.differentiableOn
    let p_f := TauCeti.HolomorphicFunctions.of U (fun w ↦ a.charpoly.eval w)
      a.charpoly.differentiable.differentiableOn
    let r_f := TauCeti.HolomorphicFunctions.of U r hr
    have hfun : TauCeti.HolomorphicFunctions.of U K hU = q_f + p_f * r_f := by
      ext w
      simpa [q_f, p_f, r_f, hchar_eq w.val] using hdecomp w.val w.property
    rw [hfun, map_add, map_mul, TauCeti.holomorphicCalculusOn_polynomial,
      TauCeti.holomorphicCalculusOn_polynomial, Matrix.aeval_self_charpoly, zero_mul, add_zero]
  let q_conj : Polynomial ℂ := q.map (starRingEnd ℂ)
  let r' : ℂ → ℂ := fun w ↦ star (r (star w))
  have hr' : DifferentiableOn ℂ r' (U : Set ℂ) := differentiableOn_conj_comp_conj hU_conj hr
  have hchar_conj : a.charpoly.map (starRingEnd ℂ) = a.charpoly := by
    rw [← Matrix.charpoly_map a (starRingEnd ℂ), ha_conj]
  have hdecomp' : ∀ w ∈ (U : Set ℂ),
      K w = q_conj.eval w + (L.map (fun μ ↦ w - μ)).prod * r' w := by
    intro w hw
    have hw_star := hU_conj w hw
    have hs := congrArg star (hdecomp (star w) hw_star)
    have hKc : star (K (star w)) = K w := by rw [hK_conj w hw, star_star]
    have hqc : star (q.eval (star w)) = q_conj.eval w := by
      change (starRingEnd ℂ) (q.eval₂ (RingHom.id ℂ) (star w)) =
        (q.map (starRingEnd ℂ)).eval w
      rw [Polynomial.hom_eval₂, Polynomial.eval_map, RingHom.comp_id, Complex.star_def,
        starRingEnd_self_apply]
    have hpc : star (a.charpoly.eval (star w)) = a.charpoly.eval w := by
      conv_rhs => rw [← hchar_conj]
      change (starRingEnd ℂ) (a.charpoly.eval₂ (RingHom.id ℂ) (star w)) =
        (a.charpoly.map (starRingEnd ℂ)).eval w
      rw [Polynomial.hom_eval₂, Polynomial.eval_map, RingHom.comp_id, Complex.star_def,
        starRingEnd_self_apply]
    rw [hKc, star_add, hqc, star_mul, ← hchar_eq (star w), hpc, hchar_eq w, mul_comm] at hs
    exact hs
  have hcalc_eq' : TauCeti.holomorphicCalculusOn a U ha (TauCeti.HolomorphicFunctions.of U K hU) =
      Polynomial.aeval a q_conj := by
    let q_f := TauCeti.HolomorphicFunctions.of U (fun w ↦ q_conj.eval w)
      q_conj.differentiable.differentiableOn
    let p_f := TauCeti.HolomorphicFunctions.of U (fun w ↦ a.charpoly.eval w)
      a.charpoly.differentiable.differentiableOn
    let r_f := TauCeti.HolomorphicFunctions.of U r' hr'
    have hfun : TauCeti.HolomorphicFunctions.of U K hU = q_f + p_f * r_f := by
      ext w
      simpa [q_f, p_f, r_f, hchar_eq w.val] using hdecomp' w.val w.property
    rw [hfun, map_add, map_mul, TauCeti.holomorphicCalculusOn_polynomial,
      TauCeti.holomorphicCalculusOn_polynomial, Matrix.aeval_self_charpoly, zero_mul, add_zero]
  have haeval_map : (Polynomial.aeval a q).map (starRingEnd ℂ) =
      Polynomial.aeval (a.map (starRingEnd ℂ)) q_conj :=
    (Matrix.aeval_map a (starRingEnd ℂ) q).symm
  conv_lhs => rw [hcalc_eq, haeval_map, ha_conj, ← hcalc_eq']

private lemma rkcqSymbol_conjMat_ofReal {s : ℕ} {T : ButcherTableau s} (hA : IsUnit T.matrix.det)
    (hinf : ‖T.stabilityAtInfinity‖ < 1) {t : ℝ} (ht : |(t : ℝ)| < 1) :
    (T.rkcqSymbol (t : ℂ)).map (starRingEnd ℂ) = T.rkcqSymbol (t : ℂ) := by
  have ht_norm : ‖(t : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using ht
  have hpencil_conj : (T.rkcqPencil (t : ℂ)).map (starRingEnd ℂ) = T.rkcqPencil (t : ℂ) := by
    ext i j
    simp [ButcherTableau.rkcqPencil_def, ButcherTableau.complexMatrix_apply,
      ButcherTableau.complexWeights_apply, Matrix.vecMulVec_apply]
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← hpencil_conj, ← Matrix.map_mul, ButcherTableau.rkcqPencil_mul_rkcqSymbol hA hinf ht_norm]
  simp

private lemma iteratedDeriv_comp_ofReal {r : ℝ} (hr : 0 < r) :
    ∀ (k : ℕ) (g : ℂ → ℂ), DifferentiableOn ℂ g (Metric.ball 0 r) →
      ∀ t ∈ Set.Ioo (-r) r, iteratedDeriv k (fun x : ℝ ↦ g (x : ℂ)) t = iteratedDeriv k g (t : ℂ)
  | 0, _, _, _, _ => rfl
  | k + 1, g, hg, t, ht => by
    have hg' : DifferentiableOn ℂ (deriv g) (Metric.ball 0 r) := hg.deriv Metric.isOpen_ball
    have hev : deriv (fun x : ℝ ↦ g (x : ℂ)) =ᶠ[𝓝 t] fun x : ℝ ↦ deriv g (x : ℂ) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) r := by
        simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using
          abs_lt.mpr hx
      have hd : HasDerivAt (fun y : ℝ ↦ g (y : ℂ)) (Complex.ofRealCLM 1 • deriv g (x : ℂ)) x :=
        (hg.differentiableAt (Metric.isOpen_ball.mem_nhds hx_ball)).hasDerivAt.scomp x
          Complex.ofRealCLM.hasDerivAt
      simpa using hd.deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq k,
      iteratedDeriv_comp_ofReal hr k (deriv g) hg' t ht,
      ← iteratedDeriv_succ']

private lemma iteratedDeriv_comp_ofRealCLM {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∀ (n : ℕ) (f : ℝ → ℝ), ContDiffOn ℝ ⊤ f (Set.Ioo (-r₀) r₀) →
      ∀ t ∈ Set.Ioo (-r₀) r₀,
        iteratedDeriv n (fun x : ℝ ↦ (f x : ℂ)) t = ((iteratedDeriv n f t : ℝ) : ℂ)
  | 0, _, _, _, _ => rfl
  | n + 1, f, hf, t, ht => by
    have hf' : ContDiffOn ℝ ⊤ (deriv f) (Set.Ioo (-r₀) r₀) := by
      simpa using hf.deriv_of_isOpen isOpen_Ioo (by simp)
    have hev : deriv (fun x : ℝ ↦ (f x : ℂ)) =ᶠ[𝓝 t] fun x : ℝ ↦ ((deriv f x : ℝ) : ℂ) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      have hfd : HasDerivAt f (deriv f x) x :=
        ((hf.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hfd).deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq n,
      iteratedDeriv_comp_ofRealCLM hr₀ n (deriv f) hf' t ht, ← iteratedDeriv_succ']

private lemma iteratedDeriv_matrix_apply_aux {s : ℕ} {r₀ : ℝ} :
    ∀ (n : ℕ) (f : ℂ → Matrix (Fin s) (Fin s) ℂ),
      DifferentiableOn ℂ f (Metric.ball 0 r₀) →
      ∀ z ∈ Metric.ball (0 : ℂ) r₀,
        iteratedDeriv n f z = fun i j ↦ iteratedDeriv n (fun w ↦ f w i j) z := by
  intro n
  induction n with
  | zero => intro f _ _ _; rfl
  | succ k ih =>
    intro f hf z hz
    let ev (i j : Fin s) : Matrix (Fin s) (Fin s) ℂ →L[ℂ] ℂ :=
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_apply_apply i j }
    have hf' : DifferentiableOn ℂ (deriv f) (Metric.ball 0 r₀) := hf.deriv Metric.isOpen_ball
    ext i j
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hev : deriv (fun w ↦ f w i j) =ᶠ[𝓝 z] fun w ↦ deriv f w i j := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      have hfd : HasDerivAt f (deriv f w) w :=
        (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
      exact ((ev i j).hasFDerivAt.comp_hasDerivAt w hfd).deriv
    rw [hev.iteratedDeriv_eq k]
    exact congrArg (fun M : Matrix (Fin s) (Fin s) ℂ ↦ M i j) (ih (deriv f) hf' z hz)

private lemma iteratedDeriv_matrix_apply {s : ℕ} (f : ℂ → Matrix (Fin s) (Fin s) ℂ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hf : DifferentiableOn ℂ f (Metric.ball 0 r₀)) (n : ℕ)
    (i j : Fin s) :
    iteratedDeriv n f 0 i j = iteratedDeriv n (fun z ↦ f z i j) 0 := by
  have h := iteratedDeriv_matrix_apply_aux n f hf 0 (Metric.mem_ball_self hr₀)
  exact congrArg (fun M : Matrix (Fin s) (Fin s) ℂ ↦ M i j) h

/-- Under Schwarz conjugate symmetry of `(U, K)`, every RKCQ weight matrix is real-valued. -/
theorem im_rkcqWeight_eq_zero {s : ℕ} {T : ButcherTableau s}
    (hA : IsUnit T.matrix.det) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    {K : ℂ → ℂ} {U : TopologicalSpace.Opens ℂ} (hU : DifferentiableOn ℂ K (U : Set ℂ))
    (hU_conj : ∀ w ∈ (U : Set ℂ), star w ∈ (U : Set ℂ))
    (hK_conj : ∀ w ∈ (U : Set ℂ), K (star w) = star (K w))
    {R r₀ h : ℝ} (hR0 : 0 < R) (hRr : R < r₀) (hr1 : r₀ ≤ 1)
    (hspec : ∀ z ∈ Metric.ball (0 : ℂ) r₀, spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ (U : Set ℂ))
    (n : ℕ) (i j : Fin s) :
    (rkcqWeight T K U hU R h n i j).im = 0 := by
  have hr₀_pos : 0 < r₀ := hR0.trans hRr
  have hdiff : DifferentiableOn ℂ (rkcqKernelSymbol T K U hU h) (Metric.ball 0 r₀) :=
    differentiableOn_rkcqKernelSymbol hA hinf hU Metric.isOpen_ball (Metric.ball_subset_ball hr1)
      hspec
  rw [rkcqWeight_eq_iteratedDeriv hA hinf hU hR0 hRr hr1 hspec n, Matrix.smul_apply, smul_eq_mul,
    iteratedDeriv_matrix_apply _ hr₀_pos hdiff n i j]
  let ev : Matrix (Fin s) (Fin s) ℂ →L[ℂ] ℂ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_apply_apply i j }
  let g : ℂ → ℂ := fun z ↦ rkcqKernelSymbol T K U hU h z i j
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 r₀) := fun z hz ↦
    (ev.differentiableAt.comp z
      (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hz))).differentiableWithinAt
  have hg_real : ∀ t ∈ Set.Ioo (-r₀) r₀, (g (t : ℂ)).im = 0 := by
    intro t ht
    have ht_abs : |t| < r₀ := abs_lt.mpr ht
    have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using ht_abs
    have ha_conj : ((h⁻¹ : ℂ) • T.rkcqSymbol (t : ℂ)).map (starRingEnd ℂ) =
        (h⁻¹ : ℂ) • T.rkcqSymbol (t : ℂ) := by
      have hsym := rkcqSymbol_conjMat_ofReal hA hinf (ht_abs.trans_le hr1)
      ext p q
      have hpq := congrArg (fun M : Matrix (Fin s) (Fin s) ℂ ↦ M p q) hsym
      simp only [Matrix.map_apply] at hpq
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀,
        Complex.conj_ofReal]
      rw [hpq]
    have hcalc := holomorphicCalculusOn_conj_eq_of_conjMat ha_conj hU_conj hU hK_conj
      (hspec (t : ℂ) ht_ball)
    have hcon := congrArg (fun M : Matrix (Fin s) (Fin s) ℂ ↦ M i j) hcalc
    rw [← rkcqKernelSymbol_eq_of_subset (hspec (t : ℂ) ht_ball)] at hcon
    change star (g (t : ℂ)) = g (t : ℂ) at hcon
    have him := congrArg Complex.im hcon
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have hev_real : (fun t : ℝ ↦ g (t : ℂ)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ ((g (t : ℂ)).re : ℂ) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr₀_pos) hr₀_pos] with t ht
    exact Complex.ext rfl (by simp [hg_real t ht])
  have hg_cd : ContDiffOn ℝ ⊤ (fun t : ℝ ↦ g (t : ℂ)) (Set.Ioo (-r₀) r₀) := by
    have hcd_c : ContDiffOn ℂ ⊤ g (Metric.ball 0 r₀) :=
      (hg_diff.analyticOnNhd Metric.isOpen_ball).contDiffOn Metric.isOpen_ball.uniqueDiffOn
    have hmaps : Set.MapsTo (fun t : ℝ ↦ (t : ℂ)) (Set.Ioo (-r₀) r₀) (Metric.ball 0 r₀) := by
      intro t ht
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using
        abs_lt.mpr ht
    exact (hcd_c.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff.contDiffOn hmaps
  have hre_cd : ContDiffOn ℝ ⊤ (fun t : ℝ ↦ (g (t : ℂ)).re) (Set.Ioo (-r₀) r₀) :=
    Complex.reCLM.contDiff.contDiffOn.comp hg_cd (Set.mapsTo_univ _ _)
  have hid_eq : iteratedDeriv n g 0 =
      ((iteratedDeriv n (fun t : ℝ ↦ (g (t : ℂ)).re) 0 : ℝ) : ℂ) := by
    have h0 : iteratedDeriv n g ((0 : ℝ) : ℂ) = iteratedDeriv n (fun x : ℝ ↦ g (x : ℂ)) 0 :=
      (iteratedDeriv_comp_ofReal hr₀_pos n g hg_diff 0 ⟨neg_lt_zero.mpr hr₀_pos, hr₀_pos⟩).symm
    change iteratedDeriv n g ((0 : ℝ) : ℂ) = _
    rw [h0, hev_real.iteratedDeriv_eq n]
    exact iteratedDeriv_comp_ofRealCLM hr₀_pos n _ hre_cd 0 ⟨neg_lt_zero.mpr hr₀_pos, hr₀_pos⟩
  change ((n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0).im = 0
  rw [hid_eq]
  simp

/-- Lifting `rkcqWeightReal` back to `ℂ` recovers `rkcqWeight` when entries are real. -/
theorem ofReal_rkcqWeightReal_eq {s : ℕ} {T : ButcherTableau s}
    (hA : IsUnit T.matrix.det) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    {K : ℂ → ℂ} {U : TopologicalSpace.Opens ℂ} (hU : DifferentiableOn ℂ K (U : Set ℂ))
    (hU_conj : ∀ w ∈ (U : Set ℂ), star w ∈ (U : Set ℂ))
    (hK_conj : ∀ w ∈ (U : Set ℂ), K (star w) = star (K w))
    {R r₀ h : ℝ} (hR0 : 0 < R) (hRr : R < r₀) (hr1 : r₀ ≤ 1)
    (hspec : ∀ z ∈ Metric.ball (0 : ℂ) r₀, spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ (U : Set ℂ))
    (n : ℕ) :
    (rkcqWeightReal T K U hU R h n).map Complex.ofRealHom = rkcqWeight T K U hU R h n := by
  ext i j
  exact Complex.ext rfl
    (im_rkcqWeight_eq_zero hA hinf hU hU_conj hK_conj hR0 hRr hr1 hspec n i j).symm

/-- Complex RKCQ weights for `K ≡ 1` are `1` at `n = 0` and `0` for `n ≥ 1`. -/
theorem rkcqWeight_one {s : ℕ} {T : ButcherTableau s}
    (hA : IsUnit T.matrix.det) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    {U : TopologicalSpace.Opens ℂ} (hU : DifferentiableOn ℂ (fun _ : ℂ ↦ (1 : ℂ)) (U : Set ℂ))
    {R r₀ h : ℝ} (hR0 : 0 < R) (hRr : R < r₀) (hr1 : r₀ ≤ 1)
    (hspec : ∀ z ∈ Metric.ball (0 : ℂ) r₀, spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ (U : Set ℂ))
    (n : ℕ) :
    rkcqWeight T (fun _ : ℂ ↦ (1 : ℂ)) U hU R h n = if n = 0 then 1 else 0 := by
  have hr₀ : 0 < r₀ := hR0.trans hRr
  rw [rkcqWeight_eq_iteratedDeriv hA hinf hU hR0 hRr hr1 hspec n]
  have hev : rkcqKernelSymbol T (fun _ : ℂ ↦ (1 : ℂ)) U hU h =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀] with z hz
    exact rkcqKernelSymbol_one hU (hspec z hz)
  rw [hev.iteratedDeriv_eq n]
  cases n <;> simp [iteratedDeriv_const]

/-- Real RKCQ weights for `K ≡ 1` are `1` at `n = 0` and `0` for `n ≥ 1`. -/
theorem rkcqWeightReal_one {s : ℕ} {T : ButcherTableau s}
    (hA : IsUnit T.matrix.det) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    {U : TopologicalSpace.Opens ℂ} (hU : DifferentiableOn ℂ (fun _ : ℂ ↦ (1 : ℂ)) (U : Set ℂ))
    {R r₀ h : ℝ} (hR0 : 0 < R) (hRr : R < r₀) (hr1 : r₀ ≤ 1)
    (hspec : ∀ z ∈ Metric.ball (0 : ℂ) r₀, spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ (U : Set ℂ))
    (n : ℕ) :
    rkcqWeightReal T (fun _ : ℂ ↦ (1 : ℂ)) U hU R h n = if n = 0 then 1 else 0 := by
  rw [rkcqWeightReal_def, rkcqWeight_one hA hinf hU hR0 hRr hr1 hspec n]
  cases n <;> ext i j <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma iteratedDeriv_inv_one_sub_mul (c : ℂ) :
    ∀ n : ℕ, iteratedDeriv n (fun z : ℂ ↦ (1 - c * z)⁻¹) 0 = (n.factorial : ℂ) * c ^ n
  | 0 => by simp
  | n + 1 => by
    have hm : (fun z : ℂ ↦ (1 - c * z) * (1 - c * z)⁻¹) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℂ) := by
      have hne0 : (fun z : ℂ ↦ 1 - c * z) 0 ≠ 0 := by simp
      have hcont : Continuous (fun z : ℂ ↦ 1 - c * z) := by fun_prop
      filter_upwards [hcont.continuousAt.eventually_ne hne0] with z hz
      exact mul_inv_cancel₀ hz
    have hcd1 : ContDiffAt ℂ (n + 1) (fun z : ℂ ↦ 1 - c * z) 0 := by fun_prop
    have hcd2 : ContDiffAt ℂ (n + 1) (fun z : ℂ ↦ (1 - c * z)⁻¹) 0 :=
      (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).inv (by norm_num)
    have hmul := iteratedDeriv_mul (n := n + 1) hcd1 hcd2
    have h1 : iteratedDeriv (n + 1) (fun z : ℂ ↦ (1 - c * z) * (1 - c * z)⁻¹) 0 = 0 := by
      rw [hm.iteratedDeriv_eq (n + 1), iteratedDeriv_const]
      simp
    rw [show ((fun z : ℂ ↦ 1 - c * z) * fun z ↦ (1 - c * z)⁻¹) =
        fun z ↦ (1 - c * z) * (1 - c * z)⁻¹ from rfl, h1] at hmul
    have hd_lin : ∀ k : ℕ, iteratedDeriv k (fun z : ℂ ↦ 1 - c * z) 0 =
        if k = 0 then 1 else if k = 1 then -c else 0 := by
      intro k
      rcases k with _ | _ | k
      · simp
      · have hd : HasDerivAt (fun z : ℂ ↦ 1 - c * z) (-c) 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).const_mul c).const_sub 1
        simp [iteratedDeriv_one, hd.deriv]
      · have h0 : deriv (fun z : ℂ ↦ 1 - c * z) = fun _ ↦ -c := by
          ext z
          have hd : HasDerivAt (fun w : ℂ ↦ 1 - c * w) (-c) z := by
            simpa using ((hasDerivAt_id z).const_mul c).const_sub 1
          exact hd.deriv
        rw [iteratedDeriv_succ', h0, iteratedDeriv_const]
        simp
    have h0_val : iteratedDeriv 0 (fun z : ℂ ↦ 1 - c * z) 0 = 1 := by simp [hd_lin 0]
    have h1_val : iteratedDeriv 1 (fun z : ℂ ↦ 1 - c * z) 0 = -c := by simp [hd_lin 1]
    have hge2_val : ∀ k ≥ 2, iteratedDeriv k (fun z : ℂ ↦ 1 - c * z) 0 = 0 := by
      intro k hk
      rw [hd_lin k]
      have hk0 : k ≠ 0 := by omega
      have hk1 : k ≠ 1 := by omega
      simp [hk0, hk1]
    rw [Finset.sum_range_succ', h0_val, Nat.choose_zero_right, Nat.cast_one,
      one_mul, one_mul, Nat.sub_zero, Finset.sum_range_succ',
      show n + 1 - (0 + 1) = n by omega, h1_val] at hmul
    have hrest : (∑ x ∈ Finset.range n,
        ((n + 1).choose (x + 1 + 1) : ℂ) * iteratedDeriv (x + 1 + 1) (fun z : ℂ ↦ 1 - c * z) 0 *
          iteratedDeriv (n + 1 - (x + 1 + 1)) (fun z ↦ (1 - c * z)⁻¹) 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [hge2_val (x + 1 + 1) (by omega), mul_zero, zero_mul]
    rw [hrest, zero_add, Nat.choose_one_right] at hmul
    have heq : iteratedDeriv (n + 1) (fun z : ℂ ↦ (1 - c * z)⁻¹) 0 =
        ((n + 1 : ℕ) : ℂ) * c * iteratedDeriv n (fun z : ℂ ↦ (1 - c * z)⁻¹) 0 := by
      linear_combination -hmul
    rw [heq, iteratedDeriv_inv_one_sub_mul c n, Nat.factorial_succ, pow_succ']
    push_cast; ring

/-- Complex RKCQ weights for `K(s) = s`: `W_0 = h⁻¹ • A⁻¹`, and for `n ≥ 1`,
`W_n = -(h⁻¹ * R(∞)^{n-1}) • (A⁻¹ 𝟙 bᵀ A⁻¹)`. -/
theorem rkcqWeight_id {s : ℕ} {T : ButcherTableau s}
    (hA : IsUnit T.matrix.det) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    {U : TopologicalSpace.Opens ℂ} (hU : DifferentiableOn ℂ (id : ℂ → ℂ) (U : Set ℂ))
    {R r₀ h : ℝ} (hR0 : 0 < R) (hRr : R < r₀) (hr1 : r₀ ≤ 1)
    (hspec : ∀ z ∈ Metric.ball (0 : ℂ) r₀, spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ (U : Set ℂ))
    (n : ℕ) :
    rkcqWeight T id U hU R h n =
      if n = 0 then (h⁻¹ : ℂ) • T.complexMatrix⁻¹
      else -((h⁻¹ : ℂ) * (T.stabilityAtInfinity : ℂ) ^ (n - 1)) •
        (T.complexMatrix⁻¹ * Matrix.vecMulVec (fun _ ↦ 1) T.complexWeights *
          T.complexMatrix⁻¹) := by
  have hr₀ : 0 < r₀ := hR0.trans hRr
  rw [rkcqWeight_eq_iteratedDeriv hA hinf hU hR0 hRr hr1 hspec n]
  let M : Matrix (Fin s) (Fin s) ℂ :=
    T.complexMatrix⁻¹ * Matrix.vecMulVec (fun _ ↦ 1) T.complexWeights * T.complexMatrix⁻¹
  let c : ℂ := (T.stabilityAtInfinity : ℂ)
  have hev : rkcqKernelSymbol T id U hU h =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ (h⁻¹ : ℂ) • T.complexMatrix⁻¹ - ((h⁻¹ : ℂ) * (z * (1 - c * z)⁻¹)) • M := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀] with z hz
    have hz1 : ‖z‖ < 1 := lt_of_lt_of_le (by simpa [Metric.mem_ball] using hz) hr1
    rw [rkcqKernelSymbol_id hU (hspec z hz),
      ButcherTableau.rkcqSymbol_eq_shermanMorrison hA hinf hz1,
      smul_sub, smul_smul]
    congr 2; dsimp only [c]; ring_nf
  rw [hev.iteratedDeriv_eq n]
  have hcd1 : ContDiffAt ℂ n (fun _ : ℂ ↦ (h⁻¹ : ℂ) • T.complexMatrix⁻¹) 0 := contDiffAt_const
  have hinv_cd : ContDiffAt ℂ n (fun z : ℂ ↦ (1 - c * z)⁻¹) 0 :=
    (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).inv (by norm_num)
  have hsc_cd : ContDiffAt ℂ n (fun z : ℂ ↦ (h⁻¹ : ℂ) * (z * (1 - c * z)⁻¹)) 0 :=
    contDiffAt_const.mul (contDiffAt_id.mul hinv_cd)
  have hcd2 : ContDiffAt ℂ n (fun z : ℂ ↦ ((h⁻¹ : ℂ) * (z * (1 - c * z)⁻¹)) • M) 0 :=
    hsc_cd.smul contDiffAt_const
  rw [show (fun z : ℂ ↦ (h⁻¹ : ℂ) • T.complexMatrix⁻¹ -
      ((h⁻¹ : ℂ) * (z * (1 - c * z)⁻¹)) • M) =
      (fun _ : ℂ ↦ (h⁻¹ : ℂ) • T.complexMatrix⁻¹) -
      (fun z : ℂ ↦ ((h⁻¹ : ℂ) * (z * (1 - c * z)⁻¹)) • M) from rfl,
    iteratedDeriv_sub hcd1 hcd2, iteratedDeriv_smul_const hsc_cd M]
  cases n with
  | zero =>
    simp [iteratedDeriv_const]
  | succ m =>
    have hconst0 : iteratedDeriv (m + 1) (fun _ : ℂ ↦ (h⁻¹ : ℂ) • T.complexMatrix⁻¹) 0 = 0 := by
      simp [iteratedDeriv_const]
    have hmul := iteratedDeriv_mul (n := m + 1) (contDiffAt_id (x := (0 : ℂ))) hinv_cd
    have hid_sum : iteratedDeriv (m + 1) (fun z : ℂ ↦ z * (1 - c * z)⁻¹) 0 =
        ((m + 1).factorial : ℂ) * c ^ m := by
      rw [show (fun z : ℂ ↦ z * (1 - c * z)⁻¹) = (id : ℂ → ℂ) * fun z ↦ (1 - c * z)⁻¹ from rfl,
        hmul, Finset.sum_range_succ']
      have h0 : iteratedDeriv 0 id (0 : ℂ) = 0 := by simp
      have h1 : iteratedDeriv 1 id (0 : ℂ) = 1 := by simp [iteratedDeriv_one]
      have hderiv_id : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := by ext w; simp
      have hrest : (∑ x ∈ Finset.range m,
          ((m + 1).choose (x + 1 + 1) : ℂ) * iteratedDeriv (x + 1 + 1) id (0 : ℂ) *
            iteratedDeriv (m + 1 - (x + 1 + 1)) (fun z ↦ (1 - c * z)⁻¹) 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hx : iteratedDeriv (x + 1 + 1) id (0 : ℂ) = 0 := by
          rw [iteratedDeriv_succ', hderiv_id, iteratedDeriv_const]
          simp
        simp [hx]
      rw [Finset.sum_range_succ']
      simp only [h0, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_mul, add_zero] at hrest ⊢
      rw [show m + 1 - (0 + 1) = m by omega, hrest, zero_add, h1, Nat.choose_one_right, mul_one,
        iteratedDeriv_inv_one_sub_mul c m, Nat.factorial_succ]
      push_cast; ring
    have hfact_ne : (((m + 1).factorial : ℕ) : ℂ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hconst0, zero_sub, iteratedDeriv_const_mul_field, hid_sum, smul_neg, smul_smul]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [← neg_smul]
    dsimp only [c, M]
    congr 1
    field_simp [hfact_ne]

/-- Real RKCQ weights for `K(s) = s`: `W_0 = h⁻¹ • A⁻¹`, and for `n ≥ 1`,
`W_n = -(h⁻¹ * R(∞)^{n-1}) • (A⁻¹ 𝟙 bᵀ A⁻¹)`. -/
theorem rkcqWeightReal_id {s : ℕ} {T : ButcherTableau s}
    (hA : IsUnit T.matrix.det) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    {U : TopologicalSpace.Opens ℂ} (hU : DifferentiableOn ℂ (id : ℂ → ℂ) (U : Set ℂ))
    {R r₀ h : ℝ} (hR0 : 0 < R) (hRr : R < r₀) (hr1 : r₀ ≤ 1)
    (hspec : ∀ z ∈ Metric.ball (0 : ℂ) r₀, spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ (U : Set ℂ))
    (n : ℕ) :
    rkcqWeightReal T id U hU R h n =
      if n = 0 then (h⁻¹ : ℝ) • T.matrix⁻¹
      else -(h⁻¹ * T.stabilityAtInfinity ^ (n - 1)) •
        (T.matrix⁻¹ * Matrix.vecMulVec (fun _ ↦ 1) T.weights * T.matrix⁻¹) := by
  have hinv_c : T.complexMatrix⁻¹ = T.matrix⁻¹.map Complex.ofRealHom := by
    refine Matrix.inv_eq_right_inv ?_
    have hmap : T.complexMatrix = T.matrix.map Complex.ofRealHom := rfl
    rw [hmap, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hA]
    simp
  rw [rkcqWeightReal_def, rkcqWeight_id hA hinf hU hR0 hRr hr1 hspec n]
  cases n with
  | zero =>
    ext i j
    simp [hinv_c]
  | succ m =>
    ext i j
    simp [hinv_c, Matrix.mul_apply, Matrix.vecMulVec_apply, ButcherTableau.complexWeights_apply,
      ← Complex.ofReal_pow]

/-- Cauchy-product multiplicativity for complex RKCQ weights:
`(W(K₁ * K₂))_n = ∑_{j=0}^n W(K₁)_j * W(K₂)_{n-j}`. -/
theorem rkcqWeight_mul {s : ℕ} {T : ButcherTableau s} {K₁ K₂ : ℂ → ℂ}
    (hA : IsUnit T.matrix.det) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    {U : TopologicalSpace.Opens ℂ} (hU₁ : DifferentiableOn ℂ K₁ (U : Set ℂ))
    (hU₂ : DifferentiableOn ℂ K₂ (U : Set ℂ))
    (hU₁₂ : DifferentiableOn ℂ (fun w ↦ K₁ w * K₂ w) (U : Set ℂ))
    {R r₀ h : ℝ} (hR0 : 0 < R) (hRr : R < r₀) (hr1 : r₀ ≤ 1)
    (hspec : ∀ z ∈ Metric.ball (0 : ℂ) r₀, spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ (U : Set ℂ))
    (n : ℕ) :
    rkcqWeight T (fun w ↦ K₁ w * K₂ w) U hU₁₂ R h n =
      ∑ j ∈ Finset.range (n + 1),
        rkcqWeight T K₁ U hU₁ R h j * rkcqWeight T K₂ U hU₂ R h (n - j) := by
  have hr₀ : 0 < r₀ := hR0.trans hRr
  have hd₁ : DifferentiableOn ℂ (rkcqKernelSymbol T K₁ U hU₁ h) (Metric.ball 0 r₀) :=
    differentiableOn_rkcqKernelSymbol hA hinf hU₁ Metric.isOpen_ball (Metric.ball_subset_ball hr1)
      hspec
  have hd₂ : DifferentiableOn ℂ (rkcqKernelSymbol T K₂ U hU₂ h) (Metric.ball 0 r₀) :=
    differentiableOn_rkcqKernelSymbol hA hinf hU₂ Metric.isOpen_ball (Metric.ball_subset_ball hr1)
      hspec
  have hev : rkcqKernelSymbol T (fun w ↦ K₁ w * K₂ w) U hU₁₂ h =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ rkcqKernelSymbol T K₁ U hU₁ h z * rkcqKernelSymbol T K₂ U hU₂ h z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀] with z hz
    exact rkcqKernelSymbol_mul hU₁ hU₂ hU₁₂ (hspec z hz)
  have hcd₁ : ContDiffAt ℂ n (rkcqKernelSymbol T K₁ U hU₁ h) 0 :=
    (hd₁.analyticOnNhd Metric.isOpen_ball 0 (Metric.mem_ball_self hr₀)).contDiffAt.of_le le_top
  have hcd₂ : ContDiffAt ℂ n (rkcqKernelSymbol T K₂ U hU₂ h) 0 :=
    (hd₂.analyticOnNhd Metric.isOpen_ball 0 (Metric.mem_ball_self hr₀)).contDiffAt.of_le le_top
  rw [rkcqWeight_eq_iteratedDeriv hA hinf hU₁₂ hR0 hRr hr1 hspec n, hev.iteratedDeriv_eq n,
    show (fun z ↦ rkcqKernelSymbol T K₁ U hU₁ h z * rkcqKernelSymbol T K₂ U hU₂ h z) =
      rkcqKernelSymbol T K₁ U hU₁ h * rkcqKernelSymbol T K₂ U hU₂ h from rfl,
    iteratedDeriv_mul hcd₁ hcd₂, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [rkcqWeight_eq_iteratedDeriv hA hinf hU₁ hR0 hRr hr1 hspec j,
    rkcqWeight_eq_iteratedDeriv hA hinf hU₂ hR0 hRr hr1 hspec (n - j),
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hch_eq : ((n.factorial : ℂ)⁻¹) * (n.choose j : ℂ) =
      (j.factorial : ℂ)⁻¹ * ((n - j).factorial : ℂ)⁻¹ := by
    have hnat : n.choose j * j.factorial * (n - j).factorial = n.factorial :=
      Nat.choose_mul_factorial_mul_factorial hj_le
    have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hfnj : ((n - j).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
    have hc : (n.choose j : ℂ) * (j.factorial : ℂ) * ((n - j).factorial : ℂ) =
        (n.factorial : ℂ) := by exact_mod_cast hnat
    field_simp [hfn, hfj, hfnj]
    exact hc
  have hcast_mul : ((n.choose j : Matrix (Fin s) (Fin s) ℂ) *
      iteratedDeriv j (rkcqKernelSymbol T K₁ U hU₁ h) 0 *
      iteratedDeriv (n - j) (rkcqKernelSymbol T K₂ U hU₂ h) 0) =
      ((n.choose j : ℂ) •
        (iteratedDeriv j (rkcqKernelSymbol T K₁ U hU₁ h) 0 *
          iteratedDeriv (n - j) (rkcqKernelSymbol T K₂ U hU₂ h) 0)) := by
    rw [Algebra.smul_def, Matrix.mul_assoc]; simp
  rw [hcast_mul, smul_smul, hch_eq]

/-- Cauchy-product multiplicativity for real RKCQ weights under Schwarz conjugate symmetry:
`(W(K₁ * K₂))_n = ∑_{j=0}^n W(K₁)_j * W(K₂)_{n-j}`. -/
theorem rkcqWeightReal_mul {s : ℕ} {T : ButcherTableau s} {K₁ K₂ : ℂ → ℂ}
    (hA : IsUnit T.matrix.det) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    {U : TopologicalSpace.Opens ℂ} (hU₁ : DifferentiableOn ℂ K₁ (U : Set ℂ))
    (hU₂ : DifferentiableOn ℂ K₂ (U : Set ℂ))
    (hU₁₂ : DifferentiableOn ℂ (fun w ↦ K₁ w * K₂ w) (U : Set ℂ))
    (hU_conj : ∀ w ∈ (U : Set ℂ), star w ∈ (U : Set ℂ))
    (hK₁_conj : ∀ w ∈ (U : Set ℂ), K₁ (star w) = star (K₁ w))
    (hK₂_conj : ∀ w ∈ (U : Set ℂ), K₂ (star w) = star (K₂ w))
    {R r₀ h : ℝ} (hR0 : 0 < R) (hRr : R < r₀) (hr1 : r₀ ≤ 1)
    (hspec : ∀ z ∈ Metric.ball (0 : ℂ) r₀, spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ (U : Set ℂ))
    (n : ℕ) :
    rkcqWeightReal T (fun w ↦ K₁ w * K₂ w) U hU₁₂ R h n =
      ∑ j ∈ Finset.range (n + 1),
        rkcqWeightReal T K₁ U hU₁ R h j * rkcqWeightReal T K₂ U hU₂ R h (n - j) := by
  have hK₁₂_conj : ∀ w ∈ (U : Set ℂ), K₁ (star w) * K₂ (star w) = star (K₁ w * K₂ w) := by
    intro w hw; rw [hK₁_conj w hw, hK₂_conj w hw, star_mul']
  have hlift := ofReal_rkcqWeightReal_eq hA hinf hU₁₂ hU_conj hK₁₂_conj hR0 hRr hr1 hspec n
  rw [rkcqWeight_mul hA hinf hU₁ hU₂ hU₁₂ hR0 hRr hr1 hspec n] at hlift
  have hlift_rhs : (∑ j ∈ Finset.range (n + 1),
      rkcqWeight T K₁ U hU₁ R h j * rkcqWeight T K₂ U hU₂ R h (n - j)) =
      (∑ j ∈ Finset.range (n + 1),
        rkcqWeightReal T K₁ U hU₁ R h j * rkcqWeightReal T K₂ U hU₂ R h (n - j)).map
          Complex.ofRealHom := by
    change _ = RingHom.mapMatrix Complex.ofRealHom
      (∑ j ∈ Finset.range (n + 1),
        rkcqWeightReal T K₁ U hU₁ R h j * rkcqWeightReal T K₂ U hU₂ R h (n - j))
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change _ = (rkcqWeightReal T K₁ U hU₁ R h k *
      rkcqWeightReal T K₂ U hU₂ R h (n - k)).map Complex.ofRealHom
    rw [Matrix.map_mul,
      ofReal_rkcqWeightReal_eq hA hinf hU₁ hU_conj hK₁_conj hR0 hRr hr1 hspec k,
      ofReal_rkcqWeightReal_eq hA hinf hU₂ hU_conj hK₂_conj hR0 hRr hr1 hspec (n - k)]
  rw [hlift_rhs] at hlift
  exact Matrix.map_injective Complex.ofReal_injective hlift

end RKCQWeights

end NumericalAnalysis


