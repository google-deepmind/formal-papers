module

public import PaperLib.Geometry.StrebelDessinModuli.RingDomainMetric
public import PaperLib.Geometry.StrebelDessinModuli.ConeSphericalMetric

import Mathlib.Analysis.Analytic.Order

/-!
# `SU(2)` Möbius Group and `PSU(2)` Rigidity for Spherical Developing Maps

This module defines explicit `SU(2)` Möbius matrices `su2GL a b hab : GL (Fin 2) ℂ`, proves that
`SU(2)` preserves the unit-curvature spherical metric density `roundSphereDensity` and acts
transitively on points and unit tangent directions of `OnePoint ℂ`, defines spherical developing
maps `IsSphericalDevMap ρ f U`, and proves local and global `PSU(2)` rigidity
(`psu2_rigidity_local` and `psu2_rigidity_onePoint`).

## Main declarations

* `su2Mat`, `su2GL`, `IsSU2`, `su2InvGL`: explicit `SU(2)` matrices in `GL (Fin 2) ℂ`.
* `IsSphericalDevMap`: holomorphic developing maps `ℂ → OnePoint ℂ` pulling back the round
  sphere metric to `ρ`.
* `IsSphericalDevMap.smul_su2`: left invariance of `IsSphericalDevMap` under `SU(2)`.
* `psu2_rigidity_onePoint`: any two spherical developing maps for the same positive density on a
  preconnected open set differ by a left `SU(2)` Möbius action.
-/

public noncomputable section

open Complex Filter Function Matrix Metric OnePoint Set Topology
open scoped Manifold MatrixGroups

namespace TauCeti.RiemannSurface

/-! ### 1. Explicit `SU(2)` Möbius Matrices -/

/-- The `2 × 2` matrix `!![a, b; -star b, star a]`, which lies in `SU(2)` when
`‖a‖² + ‖b‖² = 1`. -/
@[expose] def su2Mat (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a, b; -star b, star a]

/-- Determinant of `su2Mat a b` is `(‖a‖² + ‖b‖² : ℂ)`. -/
lemma det_su2Mat (a b : ℂ) :
    (su2Mat a b).det = ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) := by
  simp only [su2Mat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.star_def]
  have ha : a * (starRingEnd ℂ) a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hb : b * (starRingEnd ℂ) b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_add]
  linear_combination ha + hb

/-- An element of `GL (Fin 2) ℂ` representing an `SU(2)` matrix `!![a, b; -star b, star a]`
with `‖a‖² + ‖b‖² = 1`. -/
@[expose] def su2GL (a b : ℂ) (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (su2Mat a b) (by
    rw [det_su2Mat, hab]; norm_num)

@[simp] lemma su2GL_00 (a b : ℂ) (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : (su2GL a b hab) 0 0 = a := by rfl

@[simp] lemma su2GL_01 (a b : ℂ) (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : (su2GL a b hab) 0 1 = b := by rfl

@[simp] lemma su2GL_10 (a b : ℂ) (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    (su2GL a b hab) 1 0 = -star b := by rfl

@[simp] lemma su2GL_11 (a b : ℂ) (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    (su2GL a b hab) 1 1 = star a := by rfl

lemma det_su2GL (a b : ℂ) (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    ((su2GL a b hab : Matrix (Fin 2) (Fin 2) ℂ)).det = 1 := by
  change (su2Mat a b).det = 1; rw [det_su2Mat, hab]; norm_num

/-- Predicate asserting that `A : GL (Fin 2) ℂ` is an `SU(2)` matrix. -/
@[expose] def IsSU2 (A : GL (Fin 2) ℂ) : Prop :=
  ∃ a b : ℂ, ∃ hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1, A = su2GL a b hab

/-- The `SU(2)` matrix `!![0, i; i, 0]`, which acts as inversion `z ↦ z⁻¹` on `OnePoint ℂ`. -/
@[expose] def su2InvGL : GL (Fin 2) ℂ :=
  su2GL 0 I (by simp)

@[simp] lemma su2InvGL_00 : su2InvGL 0 0 = 0 := by rfl

@[simp] lemma su2InvGL_01 : su2InvGL 0 1 = I := by rfl

@[simp] lemma su2InvGL_10 : su2InvGL 1 0 = I := by simp [su2InvGL]

@[simp] lemma su2InvGL_11 : su2InvGL 1 1 = 0 := by simp [su2InvGL]

lemma isSU2_su2GL (a b : ℂ) (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : IsSU2 (su2GL a b hab) :=
  ⟨a, b, hab, rfl⟩

lemma isSU2_one : IsSU2 (1 : GL (Fin 2) ℂ) := by
  refine ⟨1, 0, by simp, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [su2GL, su2Mat]

lemma isSU2_su2InvGL : IsSU2 su2InvGL := isSU2_su2GL 0 I (by simp)

lemma isSU2_mul {A B : GL (Fin 2) ℂ} (hA : IsSU2 A) (hB : IsSU2 B) : IsSU2 (A * B) := by
  rcases hA with ⟨a₁, b₁, h₁, rfl⟩
  rcases hB with ⟨a₂, b₂, h₂, rfl⟩
  have hnorm : ‖a₁ * a₂ - b₁ * star b₂‖ ^ 2 + ‖a₁ * b₂ + b₁ * star a₂‖ ^ 2 = 1 := by
    have heq : (‖a₁ * a₂ - b₁ * star b₂‖ ^ 2 + ‖a₁ * b₂ + b₁ * star a₂‖ ^ 2 : ℝ) =
        (‖a₁‖ ^ 2 + ‖b₁‖ ^ 2) * (‖a₂‖ ^ 2 + ‖b₂‖ ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [heq, h₁, h₂, mul_one]
  refine ⟨a₁ * a₂ - b₁ * star b₂, a₁ * b₂ + b₁ * star a₂, hnorm, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [su2GL, su2Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma isSU2_inv {A : GL (Fin 2) ℂ} (hA : IsSU2 A) : IsSU2 A⁻¹ := by
  rcases hA with ⟨a, b, hab, rfl⟩
  have hab' : ‖star a‖ ^ 2 + ‖-b‖ ^ 2 = 1 := by simpa using hab
  refine ⟨star a, -b, hab', ?_⟩
  apply inv_eq_of_mul_eq_one_left
  ext i j
  have ha : (starRingEnd ℂ) a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hb : (starRingEnd ℂ) b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have habC : ((‖a‖ ^ 2 : ℝ) : ℂ) + ((‖b‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hab
  fin_cases i <;> fin_cases j <;>
    simp [su2GL, su2Mat, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination ha + hb + habC
  · ring
  · ring
  · linear_combination ha + hb + habC

/-- `su2InvGL` acts as inversion `z ↦ z⁻¹` on `ℂ` (sending `0 ↦ ∞` and `∞ ↦ 0`). -/
lemma su2InvGL_smul_coe (z : ℂ) :
    su2InvGL • (z : OnePoint ℂ) = if z = 0 then ∞ else ((z⁻¹ : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]
  have hden : su2InvGL 1 0 * z + su2InvGL 1 1 = I * z := by simp [su2InvGL]
  have hnum : su2InvGL 0 0 * z + su2InvGL 0 1 = I := by simp [su2InvGL]
  rw [hden, hnum]
  by_cases hz : z = 0
  · simp [hz]
  · have hIz : I * z ≠ 0 := mul_ne_zero I_ne_zero hz
    simp only [hz, ↓reduceIte, hIz]
    congr 1
    field_simp [I_ne_zero, hz]

lemma su2InvGL_smul_infty : su2InvGL • (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_infty_eq_ite]
  simp [su2InvGL, I_ne_zero]

/-- `affineChart (su2InvGL • x) = invChart x` for every `x ≠ 0`. -/
lemma affineChart_su2InvGL_smul {x : OnePoint ℂ} (hx : x ≠ ((0 : ℂ) : OnePoint ℂ)) :
    affineChart (su2InvGL • x) = invChart x := by
  cases x with
  | infty => rw [su2InvGL_smul_infty, OnePoint.affineChart_coe, OnePoint.invChart_infty]
  | coe z =>
    have hz : z ≠ 0 := fun h ↦ hx (by simp [h])
    rw [su2InvGL_smul_coe, ite_eq_right_iff.mpr (fun h ↦ absurd h hz),
      OnePoint.affineChart_coe, OnePoint.invChart_coe]

/-- Core algebraic identity: `SU(2)` preserves the unit-curvature spherical metric density. -/
lemma roundSphereDensity_su2GL (a b : ℂ) (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) {w : ℂ}
    (hden : -star b * w + star a ≠ 0) :
    roundSphereDensity ((a * w + b) / (-star b * w + star a)) *
      ‖(1 : ℂ) / (-star b * w + star a) ^ 2‖ ^ 2 = roundSphereDensity w := by
  set d : ℝ := ‖-star b * w + star a‖
  have hd_pos : 0 < d := norm_pos_iff.mpr hden
  have hsq : ‖a * w + b‖ ^ 2 + d ^ 2 = 1 + ‖w‖ ^ 2 := by
    have hexp : ‖a * w + b‖ ^ 2 + d ^ 2 =
        (‖a‖ ^ 2 + ‖b‖ ^ 2) * (1 + ‖w‖ ^ 2) := by
      simp only [d, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [hexp, hab, one_mul]
  have hnum_pos : 0 < 1 + ‖w‖ ^ 2 := by positivity
  rw [roundSphereDensity_def, roundSphereDensity_def, norm_div, norm_div, norm_one, norm_pow,
    div_pow, div_pow, one_pow]
  change 4 / (1 + ‖a * w + b‖ ^ 2 / d ^ 2) ^ 2 * (1 / (d ^ 2) ^ 2) = 4 / (1 + ‖w‖ ^ 2) ^ 2
  have h1 : 1 + ‖a * w + b‖ ^ 2 / d ^ 2 = (1 + ‖w‖ ^ 2) / d ^ 2 := by
    rw [← hsq, add_div, div_self (pow_ne_zero 2 hd_pos.ne'), add_comm]
  rw [h1, div_pow]
  field_simp [hd_pos.ne', hnum_pos.ne']

/-- Transitivity of `SU(2)` on `OnePoint ℂ`: every `x : OnePoint ℂ` can be mapped to `0`. -/
lemma exists_su2_smul_eq_zero (x : OnePoint ℂ) :
    ∃ A : GL (Fin 2) ℂ, IsSU2 A ∧ A • x = ((0 : ℂ) : OnePoint ℂ) := by
  cases x with
  | infty => exact ⟨su2InvGL, isSU2_su2InvGL, su2InvGL_smul_infty⟩
  | coe z₀ =>
    set r : ℝ := Real.sqrt (1 + ‖z₀‖ ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_sq : r ^ 2 = 1 + ‖z₀‖ ^ 2 := Real.sq_sqrt (by positivity)
    set a : ℂ := ((r⁻¹ : ℝ) : ℂ)
    set b : ℂ := -((r⁻¹ : ℝ) : ℂ) * z₀
    have hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
      have ha : ‖a‖ ^ 2 = (r ^ 2)⁻¹ := by
        simp [a, norm_inv, Real.norm_of_nonneg hr_pos.le, inv_pow]
      have hb : ‖b‖ ^ 2 = (r ^ 2)⁻¹ * ‖z₀‖ ^ 2 := by
        simp [b, norm_inv, Real.norm_of_nonneg hr_pos.le, mul_pow, inv_pow]
      rw [ha, hb, ← mul_one_add, hr_sq, inv_mul_cancel₀ (by positivity)]
    refine ⟨su2GL a b hab, isSU2_su2GL a b hab, ?_⟩
    rw [OnePoint.smul_some_eq_ite]
    have hden : su2GL a b hab 1 0 * z₀ + su2GL a b hab 1 1 = (r : ℂ) := by
      simp only [su2GL_10, su2GL_11, a, b, map_neg, map_mul, Complex.star_def, Complex.conj_ofReal]
      have hz : (starRingEnd ℂ) z₀ * z₀ = ((‖z₀‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
      have hrsqC : (r : ℂ) ^ 2 = 1 + ((‖z₀‖ ^ 2 : ℝ) : ℂ) := by exact_mod_cast hr_sq
      calc -(-↑r⁻¹ * (starRingEnd ℂ) z₀) * z₀ + ↑r⁻¹
          = (r : ℂ)⁻¹ * (1 + (starRingEnd ℂ) z₀ * z₀) := by push_cast; ring
        _ = (r : ℂ)⁻¹ * (r : ℂ) ^ 2 := by rw [hz, hrsqC]
        _ = (r : ℂ) := by field_simp [hrc]
    have hden_ne : su2GL a b hab 1 0 * z₀ + su2GL a b hab 1 1 ≠ 0 := by
      rw [hden]; exact_mod_cast hr_pos.ne'
    have hnum : su2GL a b hab 0 0 * z₀ + su2GL a b hab 0 1 = 0 := by
      simp only [su2GL_00, su2GL_01, a, b]; ring
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hden_ne), hnum, zero_div]

/-- For any unit complex number `c` (`‖c‖ = 1`), there is a diagonal `SU(2)` matrix acting as
rotation `z ↦ c * z` on `ℂ`. -/
lemma exists_su2_rotation {c : ℂ} (hc : ‖c‖ = 1) :
    ∃ A : GL (Fin 2) ℂ, IsSU2 A ∧
      (∀ z : ℂ, A • (z : OnePoint ℂ) = ((c * z : ℂ) : OnePoint ℂ)) := by
  set θ : ℝ := Complex.arg c / 2
  set u : ℂ := Complex.exp ((θ : ℂ) * I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hab : ‖u‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 := by simp [hu_norm]
  have hu_sq : u ^ 2 = c := by
    rw [sq, ← Complex.exp_add]
    have h2 : (θ : ℂ) * I + (θ : ℂ) * I = (Complex.arg c : ℂ) * I := by
      simp only [θ]; push_cast; ring
    rw [h2]
    simpa [hc] using Complex.norm_mul_exp_arg_mul_I c
  have hu_star : star u = u⁻¹ := by
    have h := Complex.mul_conj u
    rw [Complex.normSq_eq_norm_sq, hu_norm, one_pow, Complex.ofReal_one] at h
    exact eq_inv_of_mul_eq_one_right (by simpa [Complex.star_def] using h)
  refine ⟨su2GL u 0 hab, isSU2_su2GL u 0 hab, fun z ↦ ?_⟩
  rw [OnePoint.smul_some_eq_ite]
  have hu_ne : u ≠ 0 := by intro h0; simp [h0] at hu_norm
  have hden : su2GL u 0 hab 1 0 * z + su2GL u 0 hab 1 1 = u⁻¹ := by
    simp [su2GL_10, su2GL_11, hu_star]
  rw [hden, ite_eq_right_iff.mpr (fun h ↦ absurd h (inv_ne_zero hu_ne))]
  congr 1
  simp only [su2GL_00, su2GL_01, add_zero, div_inv_eq_mul]
  rw [← hu_sq]; ring

/-! ### 2. Spherical Developing Maps and `SU(2)` Invariance -/

/-- A holomorphic map `f : ℂ → OnePoint ℂ` on `U` is a *spherical developing map* for `ρ : ℂ → ℝ`
on `U` if it is `MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ)` on `U` and pulls back the unit-curvature spherical
metric to `ρ` at every point of `U` (in `affineChart` where `f z ≠ ∞`, and in `invChart` where
`f z = ∞`). -/
@[expose] def IsSphericalDevMap (ρ : ℂ → ℝ) (f : ℂ → OnePoint ℂ) (U : Set ℂ) : Prop :=
  MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U ∧
  (∀ z ∈ U, f z ≠ ∞ →
    roundSphereDensity (affineChart (f z)) * ‖deriv (affineChart ∘ f) z‖ ^ 2 = ρ z) ∧
  (∀ z ∈ U, f z = ∞ →
    4 * ‖deriv (invChart ∘ f) z‖ ^ 2 = ρ z)

lemma IsSphericalDevMap.mono {ρ : ℂ → ℝ} {f : ℂ → OnePoint ℂ} {U V : Set ℂ}
    (hf : IsSphericalDevMap ρ f U) (hVU : V ⊆ U) : IsSphericalDevMap ρ f V :=
  ⟨hf.1.mono hVU, fun z hz ↦ hf.2.1 z (hVU hz), fun z hz ↦ hf.2.2 z (hVU hz)⟩

/-- If `f` is a spherical developing map on open `U` and `f z ≠ ∞`, then `affineChart ∘ f` is
complex differentiable at `z`. -/
lemma IsSphericalDevMap.differentiableAt_affine {ρ : ℂ → ℝ} {f : ℂ → OnePoint ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hf : IsSphericalDevMap ρ f U) {z : ℂ} (hz : z ∈ U) (hne : f z ≠ ∞) :
    DifferentiableAt ℂ (affineChart ∘ f) z := by
  have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z := hf.1.mdifferentiableAt (hUo.mem_nhds hz)
  have haff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) affineChart (f z) :=
    mdifferentiableAt_of_mem_maximalAtlas affineChart_mem_maxAtlas
      (by rwa [OnePoint.affineChart_source])
  exact mdifferentiableAt_iff_differentiableAt.mp (haff.comp z hmd)

/-- If `f` is a spherical developing map on open `U` and `f z = ∞`, then `invChart ∘ f` is
complex differentiable at `z`. -/
lemma IsSphericalDevMap.differentiableAt_inv {ρ : ℂ → ℝ} {f : ℂ → OnePoint ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hf : IsSphericalDevMap ρ f U) {z : ℂ} (hz : z ∈ U) (heq : f z = ∞) :
    DifferentiableAt ℂ (invChart ∘ f) z := by
  have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z := hf.1.mdifferentiableAt (hUo.mem_nhds hz)
  have hinv_mem := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (∞ : OnePoint ℂ)
  rw [OnePoint.chartAt_infty] at hinv_mem
  have hinv : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) invChart (f z) :=
    mdifferentiableAt_of_mem_maximalAtlas hinv_mem (by
      rw [OnePoint.invChart_source, heq]; exact (OnePoint.coe_ne_infty 0).symm)
  exact mdifferentiableAt_iff_differentiableAt.mp (hinv.comp z hmd)

private lemma affineChart_smul_of_ne_infty (A : GL (Fin 2) ℂ) {x : OnePoint ℂ} (hx : x ≠ ∞) :
    (A • x ≠ ∞ ↔ A 1 0 * affineChart x + A 1 1 ≠ 0) ∧
    (A 1 0 * affineChart x + A 1 1 ≠ 0 →
      affineChart (A • x) =
        (A 0 0 * affineChart x + A 0 1) / (A 1 0 * affineChart x + A 1 1)) := by
  cases x with
  | infty => exact absurd rfl hx
  | coe w =>
    simp only [OnePoint.affineChart_coe, OnePoint.smul_some_eq_ite]
    constructor
    · by_cases hd : A 1 0 * w + A 1 1 = 0
      · simp [hd]
      · simp [hd, OnePoint.coe_ne_infty]
    · intro hd
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd), OnePoint.affineChart_coe]

/-- Left composition of a spherical developing map by an `SU(2)` matrix preserves
`IsSphericalDevMap`. -/
theorem IsSphericalDevMap.smul_su2 {ρ : ℂ → ℝ} {f : ℂ → OnePoint ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hf : IsSphericalDevMap ρ f U) {A : GL (Fin 2) ℂ} (hA : IsSU2 A) :
    IsSphericalDevMap ρ (fun z ↦ A • f z) U := by
  have hmd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ A • f z) U := fun z hz ↦ by
    have hsm : (fun t ↦ A • f t) = (mobiusDiffeomorph A) ∘ f := funext fun t ↦ by
      simp [mobiusDiffeomorph_apply]
    rw [hsm]
    exact ((mobiusDiffeomorph A).contMDiff.mdifferentiable (by simp)
      (f z)).comp_mdifferentiableWithinAt z (hf.1 z hz)
  have hpull_finite : ∀ {B : GL (Fin 2) ℂ}, IsSU2 B → ∀ {z : ℂ}, z ∈ U → B • f z ≠ ∞ →
      roundSphereDensity (affineChart (B • f z)) *
        ‖deriv (affineChart ∘ fun t ↦ B • f t) z‖ ^ 2 = ρ z := by
    intro B hB z hz hBne
    by_cases hfz : f z = ∞
    · set C := B * su2InvGL⁻¹
      have hC : IsSU2 C := isSU2_mul hB (isSU2_inv isSU2_su2InvGL)
      rcases hC with ⟨a, b, hab, hCeq⟩
      have hfg_ev : ∀ᶠ t in 𝓝 z, f t ≠ ((0 : ℂ) : OnePoint ℂ) := by
        have hcont : ContinuousAt f z := (hf.1.mdifferentiableAt (hUo.mem_nhds hz)).continuousAt
        exact hcont.eventually
          (isOpen_ne.mem_nhds (by rw [hfz]; exact (OnePoint.coe_ne_infty 0).symm))
      have hinv_diff : DifferentiableAt ℂ (invChart ∘ f) z := hf.differentiableAt_inv hUo hz hfz
      have hinv_z : invChart (f z) = 0 := by rw [hfz, OnePoint.invChart_infty]
      have hCz : C • ((0 : ℂ) : OnePoint ℂ) = B • f z := by
        simp only [C, mul_smul, hfz]
        rw [← su2InvGL_smul_infty, inv_smul_smul]
      have hCden_ne : C 1 0 * (0 : ℂ) + C 1 1 ≠ 0 := by
        have := (affineChart_smul_of_ne_infty C (OnePoint.coe_ne_infty 0)).1.mp (by rwa [hCz])
        simpa [OnePoint.affineChart_coe] using this
      have hev_aff : (affineChart ∘ fun t ↦ B • f t) =ᶠ[𝓝 z]
          fun t ↦ (a * (invChart ∘ f) t + b) / (-star b * (invChart ∘ f) t + star a) := by
        have hcont_inv : ContinuousAt (invChart ∘ f) z := hinv_diff.continuousAt
        have hden_ev : ∀ᶠ t in 𝓝 z, C 1 0 * invChart (f t) + C 1 1 ≠ 0 :=
          ((by fun_prop : ContinuousAt (fun w : ℂ ↦ C 1 0 * w + C 1 1)
            ((invChart ∘ f) z)).comp hcont_inv).eventually_ne
            (by simpa [Function.comp_apply, hinv_z] using hCden_ne)
        filter_upwards [hfg_ev, hden_ev] with t ht0 htd
        have hsu : B • f t = C • ((invChart (f t) : ℂ) : OnePoint ℂ) := by
          have h1 : su2InvGL • f t = ((invChart (f t) : ℂ) : OnePoint ℂ) := by
            have hne_inf : su2InvGL • f t ≠ ∞ := by
              cases hft : f t with
              | infty => rw [su2InvGL_smul_infty]; exact OnePoint.coe_ne_infty 0
              | coe w =>
                have hw : w ≠ 0 := fun h ↦ ht0 (by simp [hft, h])
                rw [su2InvGL_smul_coe, ite_eq_right_iff.mpr (fun h ↦ absurd h hw)]
                exact OnePoint.coe_ne_infty _
            have hsrc : su2InvGL • f t ∈
                (affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
              rwa [OnePoint.affineChart_source]
            have hleft := affineChart.left_inv hsrc
            rw [affineChart_su2InvGL_smul ht0] at hleft
            simpa [OnePoint.affineChart_symm_apply] using hleft.symm
          rw [← h1]; simp [C, mul_smul]
        rw [Function.comp_apply, hsu, (affineChart_smul_of_ne_infty C (OnePoint.coe_ne_infty _)).2
          (by simpa [OnePoint.affineChart_coe] using htd)]
        simp [OnePoint.affineChart_coe, hCeq]
      have hden0 : -star b * (invChart ∘ f) z + star a ≠ 0 := by
        simpa [hCeq, Function.comp_apply, hinv_z] using hCden_ne
      have hmob_d : HasDerivAt (fun w : ℂ ↦ (a * w + b) / (-star b * w + star a))
          ((1 : ℂ) / (-star b * (invChart ∘ f) z + star a) ^ 2) ((invChart ∘ f) z) := by
        have hnum := ((hasDerivAt_id ((invChart ∘ f) z)).const_mul a).add_const b
        have hden' := ((hasDerivAt_id ((invChart ∘ f) z)).const_mul (-star b)).add_const (star a)
        refine (hnum.div hden' hden0).congr_deriv ?_
        have hdet : a * star a - b * (-star b) = 1 := by
          have := det_su2Mat a b; rw [hab] at this
          simpa [su2Mat, Matrix.det_fin_two] using this
        dsimp only [id]
        congr 1; linear_combination hdet
      have hder : deriv (affineChart ∘ fun t ↦ B • f t) z =
          (1 / (-star b * (invChart ∘ f) z + star a) ^ 2) * deriv (invChart ∘ f) z := by
        have hcomp : HasDerivAt (fun t ↦ (a * (invChart ∘ f) t + b) /
            (-star b * (invChart ∘ f) t + star a))
            ((1 / (-star b * (invChart ∘ f) z + star a) ^ 2) * deriv (invChart ∘ f) z) z :=
          hmob_d.comp z hinv_diff.hasDerivAt
        rw [hev_aff.deriv_eq, hcomp.deriv]
      have hval : affineChart (B • f z) =
          (a * (invChart ∘ f) z + b) / (-star b * (invChart ∘ f) z + star a) :=
        hev_aff.self_of_nhds
      rw [hval, hder, norm_mul, mul_pow, ← mul_assoc,
        roundSphereDensity_su2GL a b hab hden0, Function.comp_apply, hinv_z,
        roundSphereDensity_zero]
      exact hf.2.2 z hz hfz
    · rcases hB with ⟨a, b, hab, rfl⟩
      have haff_diff : DifferentiableAt ℂ (affineChart ∘ f) z :=
        hf.differentiableAt_affine hUo hz hfz
      have hden0 : -star b * affineChart (f z) + star a ≠ 0 := by
        simpa using (affineChart_smul_of_ne_infty (su2GL a b hab) hfz).1.mp hBne
      have hev_aff : (affineChart ∘ fun t ↦ su2GL a b hab • f t) =ᶠ[𝓝 z]
          fun t ↦ (a * (affineChart ∘ f) t + b) / (-star b * (affineChart ∘ f) t + star a) := by
        have hcont_f : ContinuousAt f z := (hf.1.mdifferentiableAt (hUo.mem_nhds hz)).continuousAt
        have hne_ev : ∀ᶠ t in 𝓝 z, f t ≠ ∞ := hcont_f.eventually (isOpen_ne.mem_nhds hfz)
        have hden_ev : ∀ᶠ t in 𝓝 z, -star b * (affineChart ∘ f) t + star a ≠ 0 :=
          ((by fun_prop : ContinuousAt (fun w : ℂ ↦ -star b * w + star a)
            ((affineChart ∘ f) z)).comp haff_diff.continuousAt).eventually_ne hden0
        filter_upwards [hne_ev, hden_ev] with t htne htd
        rw [Function.comp_apply,
          (affineChart_smul_of_ne_infty (su2GL a b hab) htne).2 (by simpa using htd)]
        simp
      have hmob_d : HasDerivAt (fun w : ℂ ↦ (a * w + b) / (-star b * w + star a))
          ((1 : ℂ) / (-star b * (affineChart ∘ f) z + star a) ^ 2) ((affineChart ∘ f) z) := by
        have hnum := ((hasDerivAt_id ((affineChart ∘ f) z)).const_mul a).add_const b
        have hden' := ((hasDerivAt_id ((affineChart ∘ f) z)).const_mul (-star b)).add_const (star a)
        refine (hnum.div hden' hden0).congr_deriv ?_
        have hdet : a * star a - b * (-star b) = 1 := by
          have := det_su2Mat a b; rw [hab] at this
          simpa [su2Mat, Matrix.det_fin_two] using this
        dsimp only [id]
        congr 1; linear_combination hdet
      have hder : deriv (affineChart ∘ fun t ↦ su2GL a b hab • f t) z =
          (1 / (-star b * (affineChart ∘ f) z + star a) ^ 2) * deriv (affineChart ∘ f) z := by
        have hcomp : HasDerivAt (fun t ↦ (a * (affineChart ∘ f) t + b) /
            (-star b * (affineChart ∘ f) t + star a))
            ((1 / (-star b * (affineChart ∘ f) z + star a) ^ 2) * deriv (affineChart ∘ f) z) z :=
          hmob_d.comp z haff_diff.hasDerivAt
        rw [hev_aff.deriv_eq, hcomp.deriv]
      have hval : affineChart (su2GL a b hab • f z) =
          (a * (affineChart ∘ f) z + b) / (-star b * (affineChart ∘ f) z + star a) :=
        hev_aff.self_of_nhds
      rw [hval, hder, norm_mul, mul_pow, ← mul_assoc]
      simp only [Function.comp_apply]
      rw [roundSphereDensity_su2GL a b hab hden0]
      exact hf.2.1 z hz hfz
  refine ⟨hmd, fun z hz hne ↦ hpull_finite hA hz hne, fun z hz heq ↦ ?_⟩
  have heq' : A • f z = ∞ := heq
  have hB : IsSU2 (su2InvGL * A) := isSU2_mul isSU2_su2InvGL hA
  have hB0 : (su2InvGL * A) • f z = ((0 : ℂ) : OnePoint ℂ) := by
    rw [mul_smul, heq', su2InvGL_smul_infty]
  have hBne : (su2InvGL * A) • f z ≠ ∞ := by rw [hB0]; exact OnePoint.coe_ne_infty 0
  have hcont : ContinuousAt (fun t ↦ A • f t) z :=
    (hmd.mdifferentiableAt (hUo.mem_nhds hz)).continuousAt
  have hev_inv : (invChart ∘ fun t ↦ A • f t) =ᶠ[𝓝 z]
      (affineChart ∘ fun t ↦ (su2InvGL * A) • f t) := by
    filter_upwards [hcont.eventually ((isOpen_ne (x := ((0 : ℂ) : OnePoint ℂ))).mem_nhds
      (by simp [heq']))] with t ht
    simp only [Function.comp_apply, mul_smul]
    exact (affineChart_su2InvGL_smul ht).symm
  have hres := hpull_finite hB hz hBne
  rw [hB0, OnePoint.affineChart_coe, roundSphereDensity_zero, ← hev_inv.deriv_eq] at hres
  exact hres

/-! ### 3. Local and Global `PSU(2)` Rigidity -/

/-- Local `PSU(2)` rigidity: if two analytic functions `f, g : ℂ → ℂ` at `z₀` satisfy
`f z₀ = g z₀ = 0`, `deriv f z₀ = deriv g z₀ ≠ 0`, and pull back `roundSphereDensity` to the same
density near `z₀`, then `f =ᶠ[𝓝 z₀] g`. -/
lemma psu2_rigidity_local {f g : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hg : AnalyticAt ℂ g z₀)
    (hf0 : f z₀ = 0) (hg0 : g z₀ = 0)
    (hd : deriv f z₀ = deriv g z₀) (hd0 : deriv g z₀ ≠ 0)
    (hmet : ∀ᶠ z in 𝓝 z₀,
      roundSphereDensity (f z) * ‖deriv f z‖ ^ 2 =
        roundSphereDensity (g z) * ‖deriv g z‖ ^ 2) :
    f =ᶠ[𝓝 z₀] g := by
  by_contra hne
  set d : ℂ → ℂ := fun z ↦ f z - g z
  have hd_an : AnalyticAt ℂ d z₀ := hf.sub hg
  have hord_ne_top : analyticOrderAt d z₀ ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    exact hne (htop.mono fun z hz ↦ sub_eq_zero.mp hz)
  obtain ⟨q, hq_an, hq0, hdeq⟩ := hd_an.analyticOrderAt_ne_top.mp hord_ne_top
  set n : ℕ := analyticOrderNatAt d z₀
  have hn_ge2 : 2 ≤ n := by
    by_contra hlt
    have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with hn0 | hn1
    · have := hdeq.self_of_nhds
      simp [d, hf0, hg0, hn0] at this
      exact hq0 this.symm
    · have hder_d : deriv d z₀ = q z₀ := by
        have h1 : HasDerivAt (fun z : ℂ ↦ (z - z₀) * q z) (1 * q z₀ + (z₀ - z₀) * deriv q z₀) z₀ :=
          ((hasDerivAt_id z₀).sub_const z₀).mul hq_an.differentiableAt.hasDerivAt
        have hdeq1 : d =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) * q z :=
          hdeq.mono fun z hz ↦ by simpa [hn1, smul_eq_mul] using hz
        rw [hdeq1.deriv_eq, h1.deriv]; simp
      have hder0 : deriv d z₀ = 0 := by
        have hsub : HasDerivAt d (deriv f z₀ - deriv g z₀) z₀ :=
          hf.differentiableAt.hasDerivAt.sub hg.differentiableAt.hasDerivAt
        rw [hsub.deriv, hd, sub_self]
      exact hq0 (hder_d.symm.trans hder0)
  set a : ℂ := deriv g z₀
  set c : ℂ := q z₀ / a
  have hc0 : c ≠ 0 := div_ne_zero hq0 hd0
  set m : ℕ := n - 1
  have hm_pos : 0 < m := by omega
  have hm_add : m + 1 = n := by omega
  set φ : ℝ := -Complex.arg c / (m : ℝ)
  set ζ : ℂ := Complex.exp ((φ : ℂ) * I)
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have hcζ : c * ζ ^ m = (‖c‖ : ℂ) := by
    have hpow : ζ ^ m = Complex.exp ((-(Complex.arg c : ℂ)) * I) := by
      rw [← exp_natCast_mul]
      congr 1
      have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
      simp only [φ]; push_cast; field_simp [hmC]
    rw [hpow]
    have hpolar := Complex.norm_mul_exp_arg_mul_I c
    calc c * Complex.exp (-(Complex.arg c : ℂ) * I)
        = (‖c‖ : ℂ) * Complex.exp ((Complex.arg c : ℂ) * I) *
            Complex.exp (-(Complex.arg c : ℂ) * I) := by rw [hpolar]
      _ = (‖c‖ : ℂ) * Complex.exp ((Complex.arg c : ℂ) * I + -(Complex.arg c : ℂ) * I) := by
          rw [mul_assoc, ← Complex.exp_add]
      _ = (‖c‖ : ℂ) := by simp
  let γ : ℝ → ℂ := fun t ↦ z₀ + (t : ℂ) * ζ
  have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 z₀) := by
    have h0 : ContinuousAt γ 0 := by fun_prop
    simpa [γ] using h0.tendsto.mono_left nhdsWithin_le_nhds
  have hdg_cont : ContinuousAt (deriv g) z₀ := hg.deriv.continuousAt
  have hRatio_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ((deriv d (γ t) / deriv g (γ t)).re) / t ^ m ≤
        ((‖f (γ t)‖ ^ 2 - ‖g (γ t)‖ ^ 2) / (1 + ‖g (γ t)‖ ^ 2)) / t ^ m := by
    filter_upwards [self_mem_nhdsWithin, hγ_tend.eventually hmet,
      hγ_tend.eventually (hdg_cont.eventually_ne hd0),
      hγ_tend.eventually hf.eventually_analyticAt,
      hγ_tend.eventually hg.eventually_analyticAt] with t ht hmt hdg hft hgt
    have ht_pos : 0 < t := ht
    have htm_pos : 0 < t ^ m := pow_pos ht_pos m
    refine div_le_div_of_nonneg_right ?_ htm_pos.le
    have hsq_eq : (‖deriv f (γ t)‖ / (1 + ‖f (γ t)‖ ^ 2)) ^ 2 =
        (‖deriv g (γ t)‖ / (1 + ‖g (γ t)‖ ^ 2)) ^ 2 := by
      simp only [roundSphereDensity_def] at hmt
      rw [div_pow, div_pow]
      have h4 : 4 * (‖deriv f (γ t)‖ ^ 2 / (1 + ‖f (γ t)‖ ^ 2) ^ 2) =
          4 * (‖deriv g (γ t)‖ ^ 2 / (1 + ‖g (γ t)‖ ^ 2) ^ 2) := by
        calc 4 * (‖deriv f (γ t)‖ ^ 2 / (1 + ‖f (γ t)‖ ^ 2) ^ 2)
            = 4 / (1 + ‖f (γ t)‖ ^ 2) ^ 2 * ‖deriv f (γ t)‖ ^ 2 := by ring
          _ = 4 / (1 + ‖g (γ t)‖ ^ 2) ^ 2 * ‖deriv g (γ t)‖ ^ 2 := hmt
          _ = 4 * (‖deriv g (γ t)‖ ^ 2 / (1 + ‖g (γ t)‖ ^ 2) ^ 2) := by ring
      linarith
    have hlin : ‖deriv f (γ t)‖ / (1 + ‖f (γ t)‖ ^ 2) =
        ‖deriv g (γ t)‖ / (1 + ‖g (γ t)‖ ^ 2) := by
      have h1 : 0 ≤ ‖deriv f (γ t)‖ / (1 + ‖f (γ t)‖ ^ 2) := by positivity
      have h2 : 0 ≤ ‖deriv g (γ t)‖ / (1 + ‖g (γ t)‖ ^ 2) := by positivity
      nlinarith [sq_nonneg (‖deriv f (γ t)‖ / (1 + ‖f (γ t)‖ ^ 2) -
        ‖deriv g (γ t)‖ / (1 + ‖g (γ t)‖ ^ 2))]
    have hdiv : ‖deriv f (γ t) / deriv g (γ t)‖ =
        (1 + ‖f (γ t)‖ ^ 2) / (1 + ‖g (γ t)‖ ^ 2) := by
      rw [norm_div]
      have h1 : 0 < 1 + ‖f (γ t)‖ ^ 2 := by positivity
      have h2 : 0 < 1 + ‖g (γ t)‖ ^ 2 := by positivity
      have hdg_pos : 0 < ‖deriv g (γ t)‖ := norm_pos_iff.mpr hdg
      rw [div_eq_div_iff hdg_pos.ne' h2.ne']
      have hlin' := (div_eq_div_iff h1.ne' h2.ne').mp hlin
      linarith
    have hsub_der : deriv d (γ t) = deriv f (γ t) - deriv g (γ t) :=
      (hft.differentiableAt.hasDerivAt.sub hgt.differentiableAt.hasDerivAt).deriv
    have hre_le : (deriv d (γ t) / deriv g (γ t)).re ≤ ‖deriv f (γ t) / deriv g (γ t)‖ - 1 := by
      have h1 : deriv f (γ t) / deriv g (γ t) = 1 + deriv d (γ t) / deriv g (γ t) := by
        rw [hsub_der]; field_simp [hdg]; ring
      have h2 : (deriv f (γ t) / deriv g (γ t)).re ≤ ‖deriv f (γ t) / deriv g (γ t)‖ :=
        Complex.re_le_norm _
      have h3 : (deriv f (γ t) / deriv g (γ t)).re = 1 + (deriv d (γ t) / deriv g (γ t)).re := by
        rw [h1, Complex.add_re, Complex.one_re]
      linarith
    have hrhs : ‖deriv f (γ t) / deriv g (γ t)‖ - 1 =
        (‖f (γ t)‖ ^ 2 - ‖g (γ t)‖ ^ 2) / (1 + ‖g (γ t)‖ ^ 2) := by
      rw [hdiv]
      have h2 : (1 + ‖g (γ t)‖ ^ 2 : ℝ) ≠ 0 := (by positivity : 0 < 1 + ‖g (γ t)‖ ^ 2).ne'
      field_simp [h2]; ring
    linarith [hre_le, hrhs]
  have hLHS : Tendsto (fun t : ℝ ↦ ((deriv d (γ t) / deriv g (γ t)).re) / t ^ m)
      (𝓝[>] (0 : ℝ)) (𝓝 ((n : ℝ) * ‖c‖)) := by
    have hder_eq : ∀ᶠ z in 𝓝 z₀,
        deriv d z = (n : ℂ) * (z - z₀) ^ m * q z + (z - z₀) ^ n * deriv q z := by
      filter_upwards [eventually_eventuallyEq_nhds.mpr hdeq, hq_an.eventually_analyticAt]
        with z hz hqz
      rw [hz.deriv_eq]
      have h1 : HasDerivAt (fun w : ℂ ↦ (w - z₀) ^ n) ((n : ℂ) * (z - z₀) ^ m) z := by
        have hp := ((hasDerivAt_id z).sub_const z₀).pow n
        have hfun : ((fun x : ℂ ↦ id x - z₀) ^ n) = fun w : ℂ ↦ (w - z₀) ^ n := rfl
        rw [hfun] at hp
        simpa [m] using hp
      have h2 : HasDerivAt (fun w : ℂ ↦ (w - z₀) ^ n * q w)
          ((n : ℂ) * (z - z₀) ^ m * q z + (z - z₀) ^ n * deriv q z) z :=
        h1.mul hqz.differentiableAt.hasDerivAt
      have heq_f : (fun w : ℂ ↦ (w - z₀) ^ n • q w) = fun w ↦ (w - z₀) ^ n * q w :=
        funext fun _ ↦ smul_eq_mul _ _
      rw [heq_f, h2.deriv]
    have hC_lim : Tendsto (fun t : ℝ ↦ (deriv d (γ t) / deriv g (γ t)) / (t : ℂ) ^ m)
        (𝓝[>] (0 : ℝ)) (𝓝 (((n : ℝ) * ‖c‖ : ℝ) : ℂ)) := by
      have hnum_lim : Tendsto (fun t : ℝ ↦
          ((n : ℂ) * ζ ^ m * q (γ t) + (t : ℂ) * ζ ^ n * deriv q (γ t)) / deriv g (γ t))
          (𝓝[>] (0 : ℝ)) (𝓝 (((n : ℂ) * ζ ^ m * q z₀ + 0) / deriv g z₀)) := by
        have hq_t : Tendsto (fun t : ℝ ↦ q (γ t)) (𝓝[>] 0) (𝓝 (q z₀)) :=
          hq_an.continuousAt.tendsto.comp hγ_tend
        have hdq_t : Tendsto (fun t : ℝ ↦ deriv q (γ t)) (𝓝[>] 0) (𝓝 (deriv q z₀)) :=
          hq_an.deriv.continuousAt.tendsto.comp hγ_tend
        have hdg_t : Tendsto (fun t : ℝ ↦ deriv g (γ t)) (𝓝[>] 0) (𝓝 (deriv g z₀)) :=
          hdg_cont.tendsto.comp hγ_tend
        have ht_t : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) :=
          (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
        refine ((tendsto_const_nhds.mul hq_t).add ?_).div hdg_t hd0
        simpa using (ht_t.mul tendsto_const_nhds).mul hdq_t
      have hval : ((n : ℂ) * ζ ^ m * q z₀ + 0) / deriv g z₀ = (((n : ℝ) * ‖c‖ : ℝ) : ℂ) := by
        rw [add_zero, show ((n : ℂ) * ζ ^ m * q z₀) / deriv g z₀ =
          (n : ℂ) * (c * ζ ^ m) by simp only [c, a]; ring, hcζ]
        push_cast; ring
      rw [hval] at hnum_lim
      refine hnum_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hγ_tend.eventually hder_eq] with t ht hdt
      have ht_ne : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
      have hsub : γ t - z₀ = (t : ℂ) * ζ := by simp [γ]
      rw [hdt, hsub, mul_pow, mul_pow, ← hm_add, pow_succ]
      field_simp [ht_ne]; ring
    have hre := (Complex.continuous_re.tendsto _).comp hC_lim
    refine hre.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [Function.comp_apply]
    rw [show (t : ℂ) ^ m = ((t ^ m : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
  have hRHS : Tendsto (fun t : ℝ ↦
      ((‖f (γ t)‖ ^ 2 - ‖g (γ t)‖ ^ 2) / (1 + ‖g (γ t)‖ ^ 2)) / t ^ m)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hd_lim : Tendsto (fun t : ℝ ↦ ‖d (γ t)‖ / t ^ m) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ t * ‖q (γ t)‖) (𝓝[>] 0) (𝓝 (0 * ‖q z₀‖)) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).mul
          ((continuous_norm.tendsto _).comp (hq_an.continuousAt.tendsto.comp hγ_tend))
      rw [zero_mul] at h0
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hγ_tend.eventually hdeq] with t ht hdt
      have ht_pos : 0 < t := ht
      have hsub : γ t - z₀ = (t : ℂ) * ζ := by simp [γ]
      rw [hdt, hsub, smul_eq_mul, norm_mul, norm_pow, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le, hζ_norm, mul_one, ← hm_add, pow_succ]
      have htm_ne : t ^ m ≠ 0 := (pow_pos ht_pos m).ne'
      field_simp [htm_ne]
    have hsum_lim : Tendsto (fun t : ℝ ↦ (‖f (γ t)‖ + ‖g (γ t)‖) / (1 + ‖g (γ t)‖ ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
      have hf_t : Tendsto (fun t : ℝ ↦ ‖f (γ t)‖) (𝓝[>] 0) (𝓝 ‖f z₀‖) :=
        (continuous_norm.tendsto _).comp (hf.continuousAt.tendsto.comp hγ_tend)
      have hg_t : Tendsto (fun t : ℝ ↦ ‖g (γ t)‖) (𝓝[>] 0) (𝓝 ‖g z₀‖) :=
        (continuous_norm.tendsto _).comp (hg.continuousAt.tendsto.comp hγ_tend)
      have hden_ne : (1 : ℝ) + ‖g z₀‖ ^ 2 ≠ 0 := by positivity
      have hdiv : Tendsto (fun t : ℝ ↦ (‖f (γ t)‖ + ‖g (γ t)‖) / (1 + ‖g (γ t)‖ ^ 2))
          (𝓝[>] 0) (𝓝 ((‖f z₀‖ + ‖g z₀‖) / (1 + ‖g z₀‖ ^ 2))) :=
        Tendsto.div (hf_t.add hg_t) (tendsto_const_nhds.add (hg_t.pow 2)) hden_ne
      simpa [hf0, hg0] using hdiv
    have hprod : Tendsto (fun t : ℝ ↦
        (‖d (γ t)‖ / t ^ m) * ((‖f (γ t)‖ + ‖g (γ t)‖) / (1 + ‖g (γ t)‖ ^ 2)))
        (𝓝[>] 0) (𝓝 0) := by simpa using hd_lim.mul hsum_lim
    refine squeeze_zero_norm' ?_ hprod
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    have htm_pos : 0 < t ^ m := pow_pos ht_pos m
    have hden_pos : 0 < 1 + ‖g (γ t)‖ ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_div, abs_of_pos htm_pos, abs_of_pos hden_pos,
      show ‖f (γ t)‖ ^ 2 - ‖g (γ t)‖ ^ 2 = (‖f (γ t)‖ - ‖g (γ t)‖) * (‖f (γ t)‖ + ‖g (γ t)‖) by
        ring, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have htri : |‖f (γ t)‖ - ‖g (γ t)‖| ≤ ‖d (γ t)‖ := abs_norm_sub_norm_le (f (γ t)) (g (γ t))
    calc |‖f (γ t)‖ - ‖g (γ t)‖| * (‖f (γ t)‖ + ‖g (γ t)‖) / (1 + ‖g (γ t)‖ ^ 2) / t ^ m
        ≤ ‖d (γ t)‖ * (‖f (γ t)‖ + ‖g (γ t)‖) / (1 + ‖g (γ t)‖ ^ 2) / t ^ m := by gcongr
      _ = ‖d (γ t)‖ / t ^ m * ((‖f (γ t)‖ + ‖g (γ t)‖) / (1 + ‖g (γ t)‖ ^ 2)) := by ring
  have hle : (n : ℝ) * ‖c‖ ≤ 0 := le_of_tendsto_of_tendsto hLHS hRHS hRatio_ev
  have hpos : 0 < (n : ℝ) * ‖c‖ :=
    mul_pos (by exact_mod_cast (show 0 < n by omega)) (norm_pos_iff.mpr hc0)
  linarith

/-- Global `PSU(2)` rigidity on a preconnected open set `U ⊆ ℂ`: if `f, g : ℂ → OnePoint ℂ` are
spherical developing maps for the same positive density `ρ` on `U`, then there exists an `SU(2)`
matrix `A` such that `∀ z ∈ U, g z = A • f z`. -/
theorem psu2_rigidity_onePoint {ρ : ℂ → ℝ} {f g : ℂ → OnePoint ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hUne : U.Nonempty)
    (hpos : ∀ z ∈ U, 0 < ρ z)
    (hf : IsSphericalDevMap ρ f U) (hg : IsSphericalDevMap ρ g U) :
    ∃ A : GL (Fin 2) ℂ, IsSU2 A ∧ ∀ z ∈ U, g z = A • f z := by
  obtain ⟨z₀, hz₀⟩ := hUne
  obtain ⟨U₁, hU₁, hU₁0⟩ := exists_su2_smul_eq_zero (f z₀)
  obtain ⟨U₂, hU₂, hU₂0⟩ := exists_su2_smul_eq_zero (g z₀)
  set f₁ : ℂ → OnePoint ℂ := fun z ↦ U₁ • f z
  set g₁ : ℂ → OnePoint ℂ := fun z ↦ U₂ • g z
  have hf₁ : IsSphericalDevMap ρ f₁ U := hf.smul_su2 hUo hU₁
  have hg₁ : IsSphericalDevMap ρ g₁ U := hg.smul_su2 hUo hU₂
  have hf₁_0 : f₁ z₀ = ((0 : ℂ) : OnePoint ℂ) := hU₁0
  have hg₁_0 : g₁ z₀ = ((0 : ℂ) : OnePoint ℂ) := hU₂0
  have hnorm_eq : ‖deriv (affineChart ∘ f₁) z₀‖ = ‖deriv (affineChart ∘ g₁) z₀‖ := by
    have h1 := hf₁.2.1 z₀ hz₀ (by rw [hf₁_0]; exact OnePoint.coe_ne_infty 0)
    have h2 := hg₁.2.1 z₀ hz₀ (by rw [hg₁_0]; exact OnePoint.coe_ne_infty 0)
    rw [hf₁_0, OnePoint.affineChart_coe, roundSphereDensity_zero] at h1
    rw [hg₁_0, OnePoint.affineChart_coe, roundSphereDensity_zero] at h2
    have hsq : ‖deriv (affineChart ∘ f₁) z₀‖ ^ 2 = ‖deriv (affineChart ∘ g₁) z₀‖ ^ 2 := by
      linarith
    nlinarith [norm_nonneg (deriv (affineChart ∘ f₁) z₀),
      norm_nonneg (deriv (affineChart ∘ g₁) z₀),
      sq_nonneg (‖deriv (affineChart ∘ f₁) z₀‖ - ‖deriv (affineChart ∘ g₁) z₀‖)]
  have hdf₁_ne : deriv (affineChart ∘ f₁) z₀ ≠ 0 := by
    intro h0
    have h1 := hf₁.2.1 z₀ hz₀ (by rw [hf₁_0]; exact OnePoint.coe_ne_infty 0)
    rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero] at h1
    linarith [hpos z₀ hz₀]
  have hdg₁_ne : deriv (affineChart ∘ g₁) z₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm_eq; exact hdf₁_ne (norm_eq_zero.mp hnorm_eq)
  set c : ℂ := deriv (affineChart ∘ g₁) z₀ / deriv (affineChart ∘ f₁) z₀
  have hc_norm : ‖c‖ = 1 := by
    rw [norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr hdg₁_ne)]
  obtain ⟨R, hR, hRact⟩ := exists_su2_rotation hc_norm
  set f₂ : ℂ → OnePoint ℂ := fun z ↦ R • f₁ z
  have hf₂ : IsSphericalDevMap ρ f₂ U := hf₁.smul_su2 hUo hR
  have hf₂_0 : f₂ z₀ = ((0 : ℂ) : OnePoint ℂ) := by
    change R • f₁ z₀ = _; rw [hf₁_0, hRact, mul_zero]
  have hcont_f₁ : ContinuousAt f₁ z₀ := (hf₁.1.mdifferentiableAt (hUo.mem_nhds hz₀)).continuousAt
  have hf₂_aff_ev : (affineChart ∘ f₂) =ᶠ[𝓝 z₀] fun z ↦ c * (affineChart ∘ f₁) z := by
    filter_upwards [hcont_f₁.eventually (isOpen_ne.mem_nhds
      (by rw [hf₁_0]; exact OnePoint.coe_ne_infty 0))] with z hz
    cases hfz : f₁ z with
    | infty => exact absurd hfz hz
    | coe w => simp [Function.comp_apply, f₂, hfz, hRact, OnePoint.affineChart_coe]
  have hdf₂_eq : deriv (affineChart ∘ f₂) z₀ = deriv (affineChart ∘ g₁) z₀ := by
    have hd1 : DifferentiableAt ℂ (affineChart ∘ f₁) z₀ :=
      hf₁.differentiableAt_affine hUo hz₀ (by rw [hf₁_0]; exact OnePoint.coe_ne_infty 0)
    rw [hf₂_aff_ev.deriv_eq, (hd1.hasDerivAt.const_mul c).deriv]
    simp only [c]; field_simp [hdf₁_ne]
  set V : Set ℂ := U ∩ f₂ ⁻¹' {∞}ᶜ ∩ g₁ ⁻¹' {∞}ᶜ
  have hopen_fin : IsOpen V := by
    have h1 : IsOpen (U ∩ f₂ ⁻¹' {∞}ᶜ) := by
      rw [isOpen_iff_mem_nhds]
      intro z ⟨hzU, hzf⟩
      have hc := (hf₂.1.mdifferentiableAt (hUo.mem_nhds hzU)).continuousAt
      exact Filter.inter_mem (hUo.mem_nhds hzU) (hc.eventually (isOpen_ne.mem_nhds hzf))
    rw [isOpen_iff_mem_nhds]
    intro z ⟨⟨hzU, hzf⟩, hzg⟩
    have hc := (hg₁.1.mdifferentiableAt (hUo.mem_nhds hzU)).continuousAt
    exact Filter.inter_mem (h1.mem_nhds ⟨hzU, hzf⟩) (hc.eventually (isOpen_ne.mem_nhds hzg))
  have hz₀_fin : z₀ ∈ V := by
    refine ⟨⟨hz₀, ?_⟩, ?_⟩
    · change f₂ z₀ ≠ ∞; rw [hf₂_0]; exact OnePoint.coe_ne_infty 0
    · change g₁ z₀ ≠ ∞; rw [hg₁_0]; exact OnePoint.coe_ne_infty 0
  have hf₂_diff : DifferentiableOn ℂ (affineChart ∘ f₂) V := fun z hz ↦
    (hf₂.differentiableAt_affine hUo hz.1.1 hz.1.2).differentiableWithinAt
  have hg₁_diff : DifferentiableOn ℂ (affineChart ∘ g₁) V := fun z hz ↦
    (hg₁.differentiableAt_affine hUo hz.1.1 hz.2).differentiableWithinAt
  have hf₂_an : AnalyticAt ℂ (affineChart ∘ f₂) z₀ :=
    hf₂_diff.analyticOnNhd hopen_fin z₀ hz₀_fin
  have hg₁_an : AnalyticAt ℂ (affineChart ∘ g₁) z₀ :=
    hg₁_diff.analyticOnNhd hopen_fin z₀ hz₀_fin
  have hmet_ev : ∀ᶠ z in 𝓝 z₀,
      roundSphereDensity ((affineChart ∘ f₂) z) * ‖deriv (affineChart ∘ f₂) z‖ ^ 2 =
        roundSphereDensity ((affineChart ∘ g₁) z) * ‖deriv (affineChart ∘ g₁) z‖ ^ 2 := by
    filter_upwards [hopen_fin.mem_nhds hz₀_fin] with z ⟨⟨hzU, hzf⟩, hzg⟩
    rw [Function.comp_apply, Function.comp_apply, hf₂.2.1 z hzU hzf, hg₁.2.1 z hzU hzg]
  have heq_aff : (affineChart ∘ f₂) =ᶠ[𝓝 z₀] (affineChart ∘ g₁) :=
    psu2_rigidity_local hf₂_an hg₁_an (by simp [hf₂_0, OnePoint.affineChart_coe])
      (by simp [hg₁_0, OnePoint.affineChart_coe]) hdf₂_eq hdg₁_ne hmet_ev
  have heq_ev : f₂ =ᶠ[𝓝 z₀] g₁ := by
    filter_upwards [hopen_fin.mem_nhds hz₀_fin, heq_aff] with z ⟨⟨_, hzf⟩, hzg⟩ heq
    have h1 : f₂ z ∈ (affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
      rwa [OnePoint.affineChart_source]
    have h2 : g₁ z ∈ (affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
      rwa [OnePoint.affineChart_source]
    have := congrArg affineChart.symm heq
    rwa [Function.comp_apply, Function.comp_apply, affineChart.left_inv h1,
      affineChart.left_inv h2] at this
  have heq_on : EqOn f₂ g₁ U :=
    mdifferentiableOn_eqOn_of_eventuallyEq hUo hUc hf₂.1 hg₁.1 hz₀ heq_ev
  refine ⟨U₂⁻¹ * R * U₁, isSU2_mul (isSU2_mul (isSU2_inv hU₂) hR) hU₁, fun z hz ↦ ?_⟩
  have h1 := heq_on hz
  have h2 : U₂ • g z = (R * U₁) • f z := by simpa [f₂, f₁, g₁, mul_smul] using h1.symm
  calc g z = U₂⁻¹ • (U₂ • g z) := by rw [inv_smul_smul]
    _ = U₂⁻¹ • ((R * U₁) • f z) := by rw [h2]
    _ = (U₂⁻¹ * R * U₁) • f z := by simp [mul_smul, mul_assoc]

end TauCeti.RiemannSurface
