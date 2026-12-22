/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Basic

import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Whole-Space Leray Matrix Symbol and `Lᵖ` Leray Projection

In `d` dimensions (`Euc d := EuclideanSpace ℝ (Fin d)`, `CVec d := EuclideanSpace ℂ (Fin d)`),
this module develops the whole-space Leray projection via Riesz transforms and Mihlin–Hörmander
`Lᵖ` multiplier theory:

1. **The Leray matrix symbol** `lerayMatrixSymbol d j k ξ = δ_{jk} + r_j(ξ) r_k(ξ)`:
   explicit real-valued formula `δ_{jk} - ξ_j ξ_k / ‖ξ‖²`, symmetry, self-conjugacy, uniform
   pointwise bound `≤ 1`, degree-`0` positive homogeneity, smoothness away from `{0}`,
   transversality `∑_j ξ_j M_{jk}(ξ) = 0`, and matrix idempotence
   `∑_l M_{jl}(ξ) M_{lk}(ξ) = M_{jk}(ξ)`.
2. **The `L²` and `Lᵖ` (`1 < p < ∞`) Leray projection**:
   `lerayProjL2 d` on `L²(ℝ^d; ℂ^d)` (Fourier multiplier description, idempotence, self-adjointness,
   `L²` contractivity, and Mihlin–Hörmander `Lᵖ` bound), its continuous extension
   `lerayProjLp d p hp1 hp` on `Lᵖ(ℝ^d; ℂ^d)` for `1 < p < ∞`, agreement with `lerayProjL2 d`
   on Schwartz functions and at `p = 2`, and the non-vacuity positive witness
   `exists_lerayProjLp_pos` for `d ≥ 2`.

## Main declarations

* `TauCeti.PDE.Euc`, `TauCeti.PDE.CVec`:
  canonical real and complex `d`-dimensional Euclidean spaces.
* `TauCeti.PDE.lerayMatrixSymbol`, `TauCeti.PDE.lerayMatrixSymbol_def`,
  `TauCeti.PDE.lerayMatrixSymbol_eq_ofReal`, `TauCeti.PDE.lerayMatrixSymbol_symm`,
  `TauCeti.PDE.star_lerayMatrixSymbol`, `TauCeti.PDE.norm_lerayMatrixSymbol_le`,
  `TauCeti.PDE.lerayMatrixSymbol_smul`, `TauCeti.PDE.contDiffOn_lerayMatrixSymbol`,
  `TauCeti.PDE.sum_mul_lerayMatrixSymbol`, `TauCeti.PDE.sum_lerayMatrixSymbol_mul`.
* `TauCeti.PDE.lerayProjL2`, `TauCeti.PDE.lerayProjL2_def`,
  `TauCeti.PDE.fourier_lerayProjL2_apply_ae`, `TauCeti.PDE.lerayProjL2_compL_lerayProjL2`,
  `TauCeti.PDE.lerayProjL2_idem`, `TauCeti.PDE.adjoint_lerayProjL2`,
  `TauCeti.PDE.norm_lerayProjL2_apply_le`, `TauCeti.PDE.norm_lerayProjL2_le`,
  `TauCeti.PDE.exists_eLpNorm_lerayProjL2_le`.
* `TauCeti.PDE.lerayProjLp`, `TauCeti.PDE.lerayProjLp_toLp_ae_eq`,
  `TauCeti.PDE.exists_norm_lerayProjLp_le`, `TauCeti.PDE.lerayProjLp_two_eq_lerayProjL2`,
  `TauCeti.PDE.exists_lerayProjLp_pos`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open ContinuousLinearMap FourierTransform MeasureTheory
open scoped ENNReal LineDeriv NNReal RealInnerProductSpace SchwartzMap

/-- Canonical real `d`-dimensional Euclidean space. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Canonical complex `d`-dimensional Euclidean space. -/
abbrev CVec (d : ℕ) := EuclideanSpace ℂ (Fin d)

private abbrev toE (d : ℕ) (k : Fin d) : ℂ →L[ℂ] CVec d :=
  toSpanSingleton ℂ (EuclideanSpace.single k (1 : ℂ))

private abbrev projE (d : ℕ) (k : Fin d) : CVec d →L[ℂ] ℂ := EuclideanSpace.proj k

/-! ### Section 1: The `d`-Dimensional Leray Matrix Symbol -/

section Symbol

/-- The matrix entry `δ_{jk} + r_j(ξ) r_k(ξ) = δ_{jk} - ξ_j ξ_k / ‖ξ‖²` of the whole-space
Leray projection symbol on `Euc d`. -/
def lerayMatrixSymbol (d : ℕ) (j k : Fin d) (ξ : Euc d) : ℂ :=
  (if j = k then 1 else 0) +
    TauCeti.rieszSymbol (EuclideanSpace.single j (1 : ℝ)) ξ *
      TauCeti.rieszSymbol (EuclideanSpace.single k (1 : ℝ)) ξ

theorem lerayMatrixSymbol_def (d : ℕ) (j k : Fin d) (ξ : Euc d) :
    lerayMatrixSymbol d j k ξ =
      (if j = k then 1 else 0) +
        TauCeti.rieszSymbol (EuclideanSpace.single j (1 : ℝ)) ξ *
          TauCeti.rieszSymbol (EuclideanSpace.single k (1 : ℝ)) ξ := (rfl)

/-- Explicit real-valued formula `((if j = k then 1 else 0) - ξ j * ξ k / ‖ξ‖ ^ 2 : ℝ)`. -/
theorem lerayMatrixSymbol_eq_ofReal (d : ℕ) (j k : Fin d) (ξ : Euc d) :
    lerayMatrixSymbol d j k ξ =
      (((if j = k then 1 else 0) - ξ j * ξ k / ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [lerayMatrixSymbol_def, TauCeti.rieszSymbol_mul_rieszSymbol, TauCeti.hessianSymbol_apply,
    EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
  simp only [one_mul, sub_eq_add_neg]; split_ifs <;> simp

/-- Symmetry of the Leray matrix symbol in its coordinate indices. -/
theorem lerayMatrixSymbol_symm (d : ℕ) (j k : Fin d) (ξ : Euc d) :
    lerayMatrixSymbol d j k ξ = lerayMatrixSymbol d k j ξ := by
  rw [lerayMatrixSymbol_def, mul_comm (TauCeti.rieszSymbol _ ξ)]
  by_cases h : j = k
  · subst h; rfl
  · simp [lerayMatrixSymbol_def, h, Ne.symm h]

/-- The Leray matrix symbol is real-valued, hence self-conjugate. -/
@[simp]
theorem star_lerayMatrixSymbol (d : ℕ) (j k : Fin d) (ξ : Euc d) :
    star (lerayMatrixSymbol d j k ξ) = lerayMatrixSymbol d j k ξ := by
  rw [lerayMatrixSymbol_eq_ofReal, Complex.star_def, Complex.conj_ofReal]

/-- Uniform pointwise bound `‖lerayMatrixSymbol d j k ξ‖ ≤ 1`. -/
theorem norm_lerayMatrixSymbol_le (d : ℕ) (j k : Fin d) (ξ : Euc d) :
    ‖lerayMatrixSymbol d j k ξ‖ ≤ 1 := by
  rw [lerayMatrixSymbol_eq_ofReal, Complex.norm_real, Real.norm_eq_abs]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · split_ifs <;> norm_num
  · have hnorm : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    have hcoord (i : Fin d) : (ξ i) ^ 2 / ‖ξ‖ ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos hnorm 2), EuclideanSpace.norm_sq_eq]
      simpa using Finset.single_le_sum (fun m _ ↦ sq_nonneg ‖ξ m‖) (Finset.mem_univ i)
    have hle_one (i : Fin d) : |ξ i| / ‖ξ‖ ≤ 1 :=
      (abs_le_of_sq_le_sq' (by simpa [div_pow, sq_abs] using hcoord i) zero_le_one).2
    by_cases hjk : j = k
    · subst hjk
      have h0 : 0 ≤ 1 - ξ j * ξ j / ‖ξ‖ ^ 2 := by rw [← sq]; exact sub_nonneg.2 (hcoord j)
      simp only [ite_true, abs_of_nonneg h0]
      linarith [div_nonneg (mul_self_nonneg (ξ j)) (sq_nonneg ‖ξ‖)]
    · simp only [hjk, ite_false, zero_sub, abs_neg, abs_div, abs_mul, abs_norm, sq,
        ← div_mul_div_comm]
      exact (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) hnorm.le) (hle_one j)).trans
        (hle_one k)

/-- The Leray matrix symbol is positively homogeneous of degree `0`. -/
@[simp]
theorem lerayMatrixSymbol_smul (d : ℕ) (j k : Fin d) {t : ℝ} (ht : 0 < t) (ξ : Euc d) :
    lerayMatrixSymbol d j k (t • ξ) = lerayMatrixSymbol d j k ξ := by
  simp only [lerayMatrixSymbol_def, TauCeti.rieszSymbol_smul_right ht]

/-- The Leray matrix symbol is smooth away from the origin. -/
theorem contDiffOn_lerayMatrixSymbol (d : ℕ) (j k : Fin d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (lerayMatrixSymbol d j k) {0}ᶜ :=
  contDiffOn_const.add ((TauCeti.contDiffOn_rieszSymbol _).mul (TauCeti.contDiffOn_rieszSymbol _))

/-- **Transversality (orthogonality to `ξ`):** `∑ j, ξ j * M_{jk}(ξ) = 0`. -/
theorem sum_mul_lerayMatrixSymbol (d : ℕ) (k : Fin d) (ξ : Euc d) :
    ∑ j : Fin d, (ξ j : ℂ) * lerayMatrixSymbol d j k ξ = 0 := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · have hnorm : (‖ξ‖ : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)
    have hsum : ∑ j : Fin d, (ξ j) ^ 2 = ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun j _ ↦ by simp
    simp_rw [lerayMatrixSymbol_eq_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      Complex.ofReal_eq_zero]
    have hsplit (j : Fin d) : ξ j * ((if j = k then (1 : ℝ) else 0) - ξ j * ξ k / ‖ξ‖ ^ 2) =
        (if j = k then ξ j else 0) - (ξ j) ^ 2 * (ξ k / ‖ξ‖ ^ 2) := by split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum,
      Finset.sum_ite_eq' Finset.univ k, Finset.mem_univ, ite_true]
    field_simp; ring

/-- **Matrix idempotence of the Leray symbol:** `∑ l, M_{jl}(ξ) M_{lk}(ξ) = M_{jk}(ξ)`. -/
theorem sum_lerayMatrixSymbol_mul (d : ℕ) (j k : Fin d) (ξ : Euc d) :
    ∑ l : Fin d, lerayMatrixSymbol d j l ξ * lerayMatrixSymbol d l k ξ =
      lerayMatrixSymbol d j k ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [lerayMatrixSymbol_def]
  · set r : Fin d → ℂ := fun i ↦ TauCeti.rieszSymbol (EuclideanSpace.single i (1 : ℝ)) ξ
    have hnorm : (‖ξ‖ : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)
    have hsum_sq : ∑ l : Fin d, (ξ l) ^ 2 = ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun l _ ↦ by simp
    have hr_mul (a b : Fin d) : r a * r b = -(((ξ a * ξ b / ‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
      dsimp only [r]; rw [TauCeti.rieszSymbol_mul_rieszSymbol, TauCeti.hessianSymbol_apply,
        EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]; simp
    have hr_sq_sum : ∑ l : Fin d, r l * r l = -1 := by
      simp_rw [hr_mul, ← sq, Finset.sum_neg_distrib, ← Complex.ofReal_sum, ← Finset.sum_div,
        hsum_sq, div_self hnorm, Complex.ofReal_one]
    have hterm (l : Fin d) :
        lerayMatrixSymbol d j l ξ * lerayMatrixSymbol d l k ξ =
          (if j = l then (if l = k then (1 : ℂ) else 0) else 0) +
            (if j = l then r l * r k else 0) + (if l = k then r j * r l else 0) +
            r j * r k * (r l * r l) := by
      change ((if j = l then (1 : ℂ) else 0) + r j * r l) *
        ((if l = k then (1 : ℂ) else 0) + r l * r k) = _
      split_ifs with hjl hlk <;> simp_all <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hr_sq_sum, mul_neg_one,
      Finset.sum_ite_eq Finset.univ j, Finset.sum_ite_eq' Finset.univ k, Finset.mem_univ, ite_true]
    change _ = (if j = k then (1 : ℂ) else 0) + r j * r k; ring

end Symbol

/-! ### Section 2: `L²` and `Lᵖ` (`1 < p < ∞`) Leray Projection -/

section LpProjection

private lemma fourier_postcompCLM_apply {E F G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup G]
    [NormedSpace ℂ G] [CompleteSpace G] (L : F →L[ℂ] G) (φ : 𝓢(E, F)) (ξ : E) :
    𝓕 (SchwartzMap.postcompCLM L φ) ξ = L (𝓕 φ ξ) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq,
    ← L.integral_comp_comm]
  · simp [Circle.smul_def]
  · exact φ.integrable.norm.mono' (((Real.continuous_fourierChar.comp
      ((continuous_id.inner continuous_const).neg)).smul φ.continuous).aestronglyMeasurable)
      (.of_forall fun v ↦ by simp [Circle.norm_smul])

private lemma compLpL_toLp_schwartz {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (L : F →L[ℂ] G) (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : 𝓢(E, F)) :
    L.compLpL p (volume : Measure E) (φ.toLp p) = (SchwartzMap.postcompCLM L φ).toLp p := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  apply Lp.ext; filter_upwards [L.coeFn_compLpL (φ.toLp p), φ.coeFn_toLp hp0,
    (SchwartzMap.postcompCLM L φ).coeFn_toLp hp0] with x h1 h2 h3; rw [h1, h2, h3]; rfl

private lemma compLpL_fourier_eq {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (L : F →L[ℂ] G) (f : Lp F 2 (volume : Measure E)) :
    L.compLpL 2 (volume : Measure E) (𝓕 f) = 𝓕 (L.compLpL 2 (volume : Measure E) f) := by
  refine DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (E := E) (F := F) (p := 2)
      (μ := volume) ENNReal.ofNat_ne_top) f
    (isClosed_eq ((L.compLpL 2 volume).continuous.comp (Lp.fourierTransformₗᵢ E F).continuous)
      ((Lp.fourierTransformₗᵢ E G).continuous.comp (L.compLpL 2 volume).continuous)) fun φ ↦ ?_
  change L.compLpL 2 volume (𝓕 (φ.toLp 2)) = 𝓕 (L.compLpL 2 volume (φ.toLp 2))
  rw [SchwartzMap.toLp_fourier_eq, compLpL_toLp_schwartz, compLpL_toLp_schwartz,
    SchwartzMap.toLp_fourier_eq]
  congr 1; ext ξ; exact (fourier_postcompCLM_apply L φ ξ).symm

private lemma eLpNorm_compLpL_le {E F G : Type*} [MeasurableSpace E] {μ : Measure E}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (L : F →L[ℂ] G) (p : ℝ≥0∞) (f : Lp F q μ) :
    eLpNorm (L.compLpL q μ f) p μ ≤ ‖L‖₊ * eLpNorm f p μ := by
  have hae : ∀ᵐ x ∂μ, ‖L.compLpL q μ f x‖ ≤ ‖(‖L‖ • (f : E → F)) x‖ := by
    filter_upwards [L.coeFn_compLpL f] with x hx
    rw [hx, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]; exact L.le_opNorm (f x)
  exact (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae).trans
    (by simpa [eNorm_norm, eNorm_eq_nnNorm] using
      eLpNorm_const_smul_le (c := ‖L‖) (f := (f : E → F)) (p := p) (μ := μ))

private lemma norm_toE_le_one {d : ℕ} (j : Fin d) : ‖toE d j‖ ≤ 1 := by
  rw [norm_toSpanSingleton, PiLp.norm_single, norm_one]

private lemma norm_projE_le_one {d : ℕ} (k : Fin d) : ‖projE d k‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun v ↦ by simpa using PiLp.norm_apply_le v k

private def lerayTermL2 (d : ℕ) (j k : Fin d) :
    Lp (CVec d) 2 (volume : Measure (Euc d)) →L[ℂ] Lp (CVec d) 2 (volume : Measure (Euc d)) :=
  (toE d j).compLpL 2 volume ∘L
    TauCeti.rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ)) ∘L
      TauCeti.rieszTransform ℂ (EuclideanSpace.single k (1 : ℝ)) ∘L
        (projE d k).compLpL 2 volume

private lemma fourier_lerayTermL2_ae (d : ℕ) (j k : Fin d)
    (u : Lp (CVec d) 2 (volume : Measure (Euc d))) :
    ∀ᵐ ξ ∂(volume : Measure (Euc d)),
      𝓕 (lerayTermL2 d j k u) ξ =
        (TauCeti.rieszSymbol (EuclideanSpace.single j (1 : ℝ)) ξ *
          TauCeti.rieszSymbol (EuclideanSpace.single k (1 : ℝ)) ξ * (𝓕 u ξ) k) •
          EuclideanSpace.single j (1 : ℂ) := by
  have hsingle : 𝓕 (lerayTermL2 d j k u) =
      (toE d j).compLpL 2 volume (TauCeti.rieszSymbolLp (EuclideanSpace.single j (1 : ℝ)) •
        (TauCeti.rieszSymbolLp (EuclideanSpace.single k (1 : ℝ)) •
          (projE d k).compLpL 2 volume (𝓕 u))) := by
    simp only [lerayTermL2, comp_apply]
    rw [← compLpL_fourier_eq, TauCeti.fourier_rieszTransform, TauCeti.fourier_rieszTransform,
      ← compLpL_fourier_eq]
  rw [hsingle]
  set rj := TauCeti.rieszSymbolLp (EuclideanSpace.single j (1 : ℝ))
  set rk := TauCeti.rieszSymbolLp (EuclideanSpace.single k (1 : ℝ))
  set uk := (projE d k).compLpL 2 (volume : Measure (Euc d)) (𝓕 u)
  filter_upwards [(toE d j).coeFn_compLpL (rj • (rk • uk) : Lp ℂ 2 volume),
    Lp.coeFn_lpSMul (r := 2) rj (rk • uk), Lp.coeFn_lpSMul (r := 2) rk uk,
    (projE d k).coeFn_compLpL (𝓕 u),
    TauCeti.coeFn_rieszSymbolLp (EuclideanSpace.single j (1 : ℝ)),
    TauCeti.coeFn_rieszSymbolLp (EuclideanSpace.single k (1 : ℝ))] with ξ h1 h2 h3 h4 hrj hrk
  rw [h1, h2]; change toE d j (rj ξ • (rk • uk) ξ) = _
  rw [h3]; change toE d j (rj ξ • (rk ξ • uk ξ)) = _
  rw [h4, hrj, hrk]; simp [smul_eq_mul, mul_assoc]

/-- **Whole-space `L²` Leray projection:** `ℙ = Id + ∑_{j,k} e_j ⊗ R_j R_k proj_k`, acting on
`L²(ℝ^d; ℂ^d)`. -/
def lerayProjL2 (d : ℕ) :
    Lp (CVec d) 2 (volume : Measure (Euc d)) →L[ℂ] Lp (CVec d) 2 (volume : Measure (Euc d)) :=
  ContinuousLinearMap.id ℂ _ +
    ∑ j : Fin d, ∑ k : Fin d,
      (toSpanSingleton ℂ (EuclideanSpace.single j (1 : ℂ))).compLpL 2 volume ∘L
        TauCeti.rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ)) ∘L
          TauCeti.rieszTransform ℂ (EuclideanSpace.single k (1 : ℝ)) ∘L
            (EuclideanSpace.proj k : CVec d →L[ℂ] ℂ).compLpL 2 volume

theorem lerayProjL2_def (d : ℕ) :
    lerayProjL2 d = ContinuousLinearMap.id ℂ _ +
      ∑ j : Fin d, ∑ k : Fin d,
        (toSpanSingleton ℂ (EuclideanSpace.single j (1 : ℂ))).compLpL 2 volume ∘L
          TauCeti.rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ)) ∘L
            TauCeti.rieszTransform ℂ (EuclideanSpace.single k (1 : ℝ)) ∘L
              (EuclideanSpace.proj k : CVec d →L[ℂ] ℂ).compLpL 2 volume := (rfl)

private lemma lerayProjL2_eq_sum_lerayTermL2 (d : ℕ) :
    lerayProjL2 d = ContinuousLinearMap.id ℂ _ + ∑ j : Fin d, ∑ k : Fin d, lerayTermL2 d j k :=
  rfl

/-- On the Fourier side, `lerayProjL2 d` multiplies componentwise by `lerayMatrixSymbol d`. -/
theorem fourier_lerayProjL2_apply_ae (d : ℕ) (u : Lp (CVec d) 2 (volume : Measure (Euc d))) :
    ∀ᵐ ξ ∂(volume : Measure (Euc d)), ∀ j : Fin d,
      (𝓕 (lerayProjL2 d u) ξ) j = ∑ k : Fin d, lerayMatrixSymbol d j k ξ * (𝓕 u ξ) k := by
  have hlin : 𝓕 (lerayProjL2 d u) =
      𝓕 u + ∑ j : Fin d, ∑ k : Fin d, 𝓕 (lerayTermL2 d j k u) := by
    change Lp.fourierTransformₗᵢ (Euc d) (CVec d) (lerayProjL2 d u) =
      Lp.fourierTransformₗᵢ (Euc d) (CVec d) u +
        ∑ j : Fin d, ∑ k : Fin d, Lp.fourierTransformₗᵢ (Euc d) (CVec d) (lerayTermL2 d j k u)
    simp only [lerayProjL2_eq_sum_lerayTermL2, add_apply, id_apply, sum_apply, map_add, map_sum]
  rw [hlin]
  filter_upwards [Lp.coeFn_add (𝓕 u) _,
    Lp.coeFn_finsetSum Finset.univ (fun j : Fin d ↦ ∑ k : Fin d, 𝓕 (lerayTermL2 d j k u)),
    ae_all_iff.2 fun j ↦ Lp.coeFn_finsetSum Finset.univ (fun k : Fin d ↦ 𝓕 (lerayTermL2 d j k u)),
    ae_all_iff.2 fun j ↦ ae_all_iff.2 fun k ↦ fourier_lerayTermL2_ae d j k u]
    with ξ hadd hsum1 hsum2 hjk j
  rw [hadd, Pi.add_apply, PiLp.add_apply, hsum1, Finset.sum_apply, WithLp.ofLp_sum,
    Finset.sum_apply]
  have hterm (m : Fin d) :
      (∑ k : Fin d, 𝓕 (lerayTermL2 d m k u) ξ) j =
        if m = j then ∑ k : Fin d,
          TauCeti.rieszSymbol (EuclideanSpace.single m (1 : ℝ)) ξ *
            TauCeti.rieszSymbol (EuclideanSpace.single k (1 : ℝ)) ξ * (𝓕 u ξ) k else 0 := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, hjk m _, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply]
    by_cases hm : m = j
    · subst hm; simp
    · simp [hm, Ne.symm hm]
  simp_rw [hsum2 _, Finset.sum_apply, hterm, Finset.sum_ite_eq' Finset.univ j, Finset.mem_univ,
    ite_true]
  have hdiag : (𝓕 u ξ) j = ∑ k : Fin d, if j = k then (𝓕 u ξ) k else 0 := by
    simp [Finset.sum_ite_eq Finset.univ j]
  conv_lhs => rw [hdiag, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lerayMatrixSymbol_def, add_mul, mul_assoc]; by_cases hjk' : j = k <;> simp [hjk']

/-- **Idempotence of `lerayProjL2`:** `ℙ ∘L ℙ = ℙ`. -/
@[simp]
theorem lerayProjL2_compL_lerayProjL2 (d : ℕ) :
    lerayProjL2 d ∘L lerayProjL2 d = lerayProjL2 d := by
  ext1 u; apply (Lp.fourierTransformₗᵢ (Euc d) (CVec d)).injective; apply Lp.ext
  filter_upwards [fourier_lerayProjL2_apply_ae d (lerayProjL2 d u),
    fourier_lerayProjL2_apply_ae d u] with ξ h1 h2
  ext j; change (𝓕 (lerayProjL2 d (lerayProjL2 d u)) ξ) j = (𝓕 (lerayProjL2 d u) ξ) j
  rw [h1 j, h2 j]; simp_rw [h2 _, Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_lerayMatrixSymbol_mul]

/-- Applying `lerayProjL2` twice equals applying it once. -/
@[simp]
theorem lerayProjL2_idem (d : ℕ) (u : Lp (CVec d) 2 (volume : Measure (Euc d))) :
    lerayProjL2 d (lerayProjL2 d u) = lerayProjL2 d u :=
  congrArg (fun T ↦ T u) (lerayProjL2_compL_lerayProjL2 d)

/-- **Self-adjointness of `lerayProjL2`:** `(lerayProjL2 d)† = lerayProjL2 d`. -/
@[simp]
theorem adjoint_lerayProjL2 (d : ℕ) :
    ContinuousLinearMap.adjoint (lerayProjL2 d) = lerayProjL2 d := by
  refine ((eq_adjoint_iff _ _).2 fun u v ↦ ?_).symm
  rw [← Lp.inner_fourier_eq, ← Lp.inner_fourier_eq u, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [fourier_lerayProjL2_apply_ae d u, fourier_lerayProjL2_apply_ae d v] with ξ hu hv
  simp_rw [PiLp.inner_apply, RCLike.inner_apply, hu, hv, map_sum, map_mul,
    ← Complex.star_def, star_lerayMatrixSymbol, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lerayMatrixSymbol_symm d j k ξ]; ring

/-- `lerayProjL2 d` is non-expansive on `L²`: `‖ℙ u‖₂ ≤ ‖u‖₂`. -/
theorem norm_lerayProjL2_apply_le (d : ℕ) (u : Lp (CVec d) 2 (volume : Measure (Euc d))) :
    ‖lerayProjL2 d u‖ ≤ ‖u‖ := by
  by_cases h0 : ‖lerayProjL2 d u‖ = 0
  · rw [h0]; exact norm_nonneg u
  have hsq : ‖lerayProjL2 d u‖ ^ 2 ≤ ‖u‖ * ‖lerayProjL2 d u‖ := by
    rw [@norm_sq_eq_re_inner ℂ, ← ContinuousLinearMap.adjoint_inner_right, adjoint_lerayProjL2,
      lerayProjL2_idem]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  exact le_of_mul_le_mul_right (sq (‖lerayProjL2 d u‖) ▸ hsq)
    (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

/-- The operator norm of `lerayProjL2 d` is at most `1`. -/
theorem norm_lerayProjL2_le (d : ℕ) : ‖lerayProjL2 d‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun u ↦ (norm_lerayProjL2_apply_le d u).trans (one_mul _).symm.le

/-- **Mihlin–Hörmander `Lᵖ` bound on `lerayProjL2`:** for `1 < p < ∞`, `‖ℙ u‖_p ≤ C ‖u‖_p` for
every `u ∈ L²`. -/
theorem exists_eLpNorm_lerayProjL2_le (d : ℕ) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ u : Lp (CVec d) 2 (volume : Measure (Euc d)),
      eLpNorm (lerayProjL2 d u) p volume ≤ C * eLpNorm u p volume := by
  by_cases hd : d = 0
  · subst hd; refine ⟨1, fun u ↦ ?_⟩; simp [lerayProjL2_def]
  have : Nontrivial (Euc d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨C, hC⟩ := TauCeti.exists_eLpNorm_rieszTransform_le (E := Euc d) (F := ℂ) hp hp_top
  refine ⟨1 + (d : ℝ≥0) ^ 2 * C ^ 2, fun u ↦ ?_⟩
  have hterm (j k : Fin d) :
      eLpNorm (lerayTermL2 d j k u) p volume ≤ (C : ℝ≥0∞) ^ 2 * eLpNorm u p volume := by
    have hn (i : Fin d) : ‖EuclideanSpace.single i (1 : ℝ)‖₊ = 1 := by
      rw [← NNReal.coe_inj, coe_nnNorm, PiLp.norm_single, norm_one]; rfl
    set x₁ := TauCeti.rieszTransform ℂ (EuclideanSpace.single k (1 : ℝ))
      ((projE d k).compLpL 2 volume u)
    set x₂ := TauCeti.rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ)) x₁
    have hL1 : eLpNorm ((toE d j).compLpL 2 volume x₂) p volume ≤ eLpNorm x₂ p volume :=
      (eLpNorm_compLpL_le (toE d j) p x₂).trans (by
        have h : ‖toE d j‖₊ ≤ 1 := NNReal.coe_le_coe.1 (norm_toE_le_one j)
        exact (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.2 h) bot_le).trans (by simp))
    have hL2 : eLpNorm ((projE d k).compLpL 2 volume u) p volume ≤ eLpNorm u p volume :=
      (eLpNorm_compLpL_le (projE d k) p u).trans (by
        have h : ‖projE d k‖₊ ≤ 1 := NNReal.coe_le_coe.1 (norm_projE_le_one k)
        exact (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.2 h) bot_le).trans (by simp))
    simp only [lerayTermL2, comp_apply]
    calc eLpNorm ((toE d j).compLpL 2 volume x₂) p volume ≤ eLpNorm x₂ p volume := hL1
      _ ≤ C * ‖EuclideanSpace.single j (1 : ℝ)‖₊ * eLpNorm x₁ p volume := hC _ _
      _ ≤ C * (C * ‖EuclideanSpace.single k (1 : ℝ)‖₊ *
            eLpNorm ((projE d k).compLpL 2 volume u) p volume) := by
          rw [hn j, ENNReal.coe_one, mul_one]; exact mul_le_mul_of_nonneg_left (hC _ _) bot_le
      _ ≤ C * (C * eLpNorm u p volume) := by
          rw [hn k, ENNReal.coe_one, mul_one]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL2 bot_le) bot_le
      _ = (C : ℝ≥0∞) ^ 2 * eLpNorm u p volume := by ring
  have hlin : (lerayProjL2 d u : Euc d → CVec d) =ᵐ[volume]
      fun x ↦ u x + ∑ j : Fin d, ∑ k : Fin d, lerayTermL2 d j k u x := by
    simp only [lerayProjL2_eq_sum_lerayTermL2, add_apply, id_apply, sum_apply]
    filter_upwards [Lp.coeFn_add u _,
      Lp.coeFn_finsetSum Finset.univ (fun j : Fin d ↦ ∑ k : Fin d, lerayTermL2 d j k u),
      ae_all_iff.2 fun j ↦ Lp.coeFn_finsetSum Finset.univ (fun k : Fin d ↦ lerayTermL2 d j k u)]
      with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, Finset.sum_apply]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [h3 j, Finset.sum_apply]
  have hsum_bound :
      eLpNorm (fun x ↦ ∑ j : Fin d, ∑ k : Fin d, lerayTermL2 d j k u x) p volume ≤
        ∑ j : Fin d, ∑ k : Fin d, eLpNorm (lerayTermL2 d j k u) p volume := by
    have h1 : (fun x ↦ ∑ j : Fin d, ∑ k : Fin d, lerayTermL2 d j k u x) =
        ∑ j : Fin d, (fun x ↦ ∑ k : Fin d, lerayTermL2 d j k u x) := by ext x; simp
    rw [h1]
    refine (eLpNorm_sum_le hp.le).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have h2 : (fun x ↦ ∑ k : Fin d, lerayTermL2 d j k u x) =
        ∑ k : Fin d, (lerayTermL2 d j k u : Euc d → CVec d) := by ext x; simp
    rw [h2]; exact eLpNorm_sum_le hp.le
  rw [eLpNorm_congr_ae hlin]
  calc eLpNorm (fun x ↦ u x + ∑ j : Fin d, ∑ k : Fin d, lerayTermL2 d j k u x) p volume
      ≤ eLpNorm u p volume +
          eLpNorm (fun x ↦ ∑ j : Fin d, ∑ k : Fin d, lerayTermL2 d j k u x) p volume :=
        eLpNorm_add_le hp.le
    _ ≤ eLpNorm u p volume + ∑ j : Fin d, ∑ k : Fin d, eLpNorm (lerayTermL2 d j k u) p volume :=
        add_le_add le_rfl hsum_bound
    _ ≤ eLpNorm u p volume + ∑ _j : Fin d, ∑ _k : Fin d, (C : ℝ≥0∞) ^ 2 * eLpNorm u p volume :=
        add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hterm j k)
    _ = ((1 + (d : ℝ≥0) ^ 2 * C ^ 2 : ℝ≥0) : ℝ≥0∞) * eLpNorm u p volume := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

private lemma memLp_lerayProjL2 (d : ℕ) {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞)
    (φ : 𝓢(Euc d, CVec d)) :
    MemLp (lerayProjL2 d (φ.toLp 2 volume) : Euc d → CVec d) p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_lerayProjL2_le d hp1 hp
  refine (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans hp1)).2 ((hC (φ.toLp 2 volume)).trans_lt ?_)
  rw [eLpNorm_congr_ae (φ.coeFn_toLp (p := 2) (by norm_num) volume)]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top
    (φ.memLp p (zero_lt_one.trans hp1).ne' volume).eLpNorm_lt_top

private def lerayProjSchwartzMap (d : ℕ) (p : ℝ≥0∞) (hp1 : 1 < p) (hp : p ≠ ∞) :
    𝓢(Euc d, CVec d) →ₗ[ℂ] Lp (CVec d) p (volume : Measure (Euc d)) where
  toFun φ := (memLp_lerayProjL2 d hp1 hp φ).toLp _
  map_add' φ ψ := by
    apply Lp.ext
    have hlin : lerayProjL2 d ((φ + ψ).toLp 2 volume) =
        lerayProjL2 d (φ.toLp 2 volume) + lerayProjL2 d (ψ.toLp 2 volume) := by
      rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_add, map_add]; rfl
    filter_upwards [(memLp_lerayProjL2 d hp1 hp (φ + ψ)).coeFn_toLp,
      Lp.coeFn_add ((memLp_lerayProjL2 d hp1 hp φ).toLp _)
        ((memLp_lerayProjL2 d hp1 hp ψ).toLp _),
      (memLp_lerayProjL2 d hp1 hp φ).coeFn_toLp, (memLp_lerayProjL2 d hp1 hp ψ).coeFn_toLp,
      Lp.coeFn_add (lerayProjL2 d (φ.toLp 2)) (lerayProjL2 d (ψ.toLp 2))] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, hlin, h5, Pi.add_apply]
  map_smul' c φ := by
    apply Lp.ext
    have hlin : lerayProjL2 d ((c • φ).toLp 2 volume) = c • lerayProjL2 d (φ.toLp 2 volume) := by
      rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_smul, map_smul]; rfl
    filter_upwards [(memLp_lerayProjL2 d hp1 hp (c • φ)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_lerayProjL2 d hp1 hp φ).toLp _),
      (memLp_lerayProjL2 d hp1 hp φ).coeFn_toLp,
      Lp.coeFn_smul c (lerayProjL2 d (φ.toLp 2 volume))] with x h1 h2 h3 h4
    simp only [RingHom.id_apply] at *; rw [h1, h2, Pi.smul_apply, h3, hlin, h4, Pi.smul_apply]

private lemma lerayProjSchwartzMap_norm_le (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp : p ≠ ∞) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : 𝓢(Euc d, CVec d),
      ‖lerayProjSchwartzMap d p hp1 hp ψ‖ ≤
        C * ‖(SchwartzMap.toLpCLM ℂ (CVec d) p volume).toLinearMap ψ‖ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_lerayProjL2_le d hp1 hp
  refine ⟨C, C.coe_nonneg, fun ψ ↦ ?_⟩
  dsimp only [lerayProjSchwartzMap]
  rw [Lp.norm_def, Lp.norm_def]
  change (eLpNorm ((memLp_lerayProjL2 d hp1 hp ψ).toLp _) p volume).toReal ≤
    (C : ℝ) * (eLpNorm (SchwartzMap.toLpCLM ℂ (CVec d) p volume ψ) p volume).toReal
  rw [eLpNorm_congr_ae (memLp_lerayProjL2 d hp1 hp ψ).coeFn_toLp, SchwartzMap.toLpCLM_apply,
    eLpNorm_congr_ae (ψ.coeFn_toLp (zero_lt_one.trans hp1).ne' volume),
    ← eLpNorm_congr_ae (ψ.coeFn_toLp (p := 2) (by norm_num) volume)]
  have hfin : (C : ℝ≥0∞) * eLpNorm (ψ.toLp 2 volume) p volume ≠ ∞ := by
    rw [eLpNorm_congr_ae (ψ.coeFn_toLp (p := 2) (by norm_num) volume)]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ψ.memLp p (zero_lt_one.trans hp1).ne' volume).eLpNorm_lt_top.ne
  calc (eLpNorm (lerayProjL2 d (ψ.toLp 2 volume)) p volume).toReal
      ≤ ((C : ℝ≥0∞) * eLpNorm (ψ.toLp 2 volume) p volume).toReal := ENNReal.toReal_mono hfin (hC _)
    _ = (C : ℝ) * (eLpNorm (ψ.toLp 2 volume) p volume).toReal := by simp [ENNReal.toReal_mul]

private lemma denseRange_toLpCLM_complex {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    DenseRange (SchwartzMap.toLpCLM ℂ (CVec d) p (volume : Measure (Euc d))) :=
  SchwartzMap.denseRange_toLpCLM (E := Euc d) (F := CVec d) hp

/-- **Whole-space `Lᵖ` (`1 < p < ∞`) Leray projection:** continuous linear extension of
`lerayProjL2 d` from Schwartz functions to `Lᵖ(ℝ^d; ℂ^d)`. -/
def lerayProjLp (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞) :
    Lp (CVec d) p (volume : Measure (Euc d)) →L[ℂ] Lp (CVec d) p (volume : Measure (Euc d)) :=
  (lerayProjSchwartzMap d p hp1 hp).extendOfNorm
    (SchwartzMap.toLpCLM ℂ (CVec d) p volume).toLinearMap

/-- On Schwartz functions, `lerayProjLp d p` agrees a.e. with `lerayProjL2 d`. -/
theorem lerayProjLp_toLp_ae_eq (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞)
    (φ : 𝓢(Euc d, CVec d)) :
    (lerayProjLp d p hp1 hp (φ.toLp p volume) : Euc d → CVec d) =ᵐ[volume]
      lerayProjL2 d (φ.toLp 2 volume) := by
  obtain ⟨C, _, hbdd⟩ := lerayProjSchwartzMap_norm_le d p hp1 hp
  have h1 : lerayProjLp d p hp1 hp (φ.toLp p volume) = lerayProjSchwartzMap d p hp1 hp φ := by
    rw [lerayProjLp, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ)]
    exact LinearMap.extendOfNorm_eq (denseRange_toLpCLM_complex hp) ⟨C, hbdd⟩ φ
  rw [h1]; exact (memLp_lerayProjL2 d hp1 hp φ).coeFn_toLp

/-- `Lᵖ`-boundedness of `lerayProjLp d p` for `1 < p < ∞`. -/
theorem exists_norm_lerayProjLp_le (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Lp (CVec d) p (volume : Measure (Euc d)),
      ‖lerayProjLp d p hp1 hp u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC, hbdd⟩ := lerayProjSchwartzMap_norm_le d p hp1 hp
  exact ⟨C, hC, LinearMap.norm_extendOfNorm_apply_le (denseRange_toLpCLM_complex hp) C hbdd⟩

/-- `lerayProjLp d 2` equals `lerayProjL2 d`. -/
@[simp]
theorem lerayProjLp_two_eq_lerayProjL2 (d : ℕ) :
    lerayProjLp d 2 (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top = lerayProjL2 d := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  refine (denseRange_toLpCLM_complex (d := d) (p := 2) ENNReal.ofNat_ne_top).induction_on u ?_
    fun φ ↦ Lp.ext (lerayProjLp_toLp_ae_eq d 2 _ ENNReal.ofNat_ne_top φ)
  exact isClosed_eq (X := Lp (CVec d) 2 (volume : Measure (Euc d)))
    (lerayProjLp d 2 _ ENNReal.ofNat_ne_top).continuous (lerayProjL2 d).continuous

/-- Non-vacuity positive witness for `lerayProjLp` in dimension `d ≥ 2` for `1 < p < ∞`: there
exists a nonzero `u ∈ Lᵖ(ℝ^d; ℂ^d)` fixed by `lerayProjLp d p`, hence `lerayProjLp d p u ≠ 0`. -/
theorem exists_lerayProjLp_pos {d : ℕ} (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp : p ≠ ∞) :
    ∃ u : Lp (CVec d) p (volume : Measure (Euc d)), u ≠ 0 ∧ lerayProjLp d p hp1 hp u = u := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let e₀ : Euc d := EuclideanSpace.single i₀ (1 : ℝ)
  let e₁ : Euc d := EuclideanSpace.single i₁ (1 : ℝ)
  let g : 𝓢(Euc d, ℂ) := SchwartzMap.gaussian (V := Euc d) (b := 1) one_pos
  let ψ : 𝓢(Euc d, CVec d) :=
    SchwartzMap.postcompCLM (toE d i₀) (∂_{e₁} g) -
      SchwartzMap.postcompCLM (toE d i₁) (∂_{e₀} g)
  have hL2 : lerayProjL2 d (ψ.toLp 2 volume) = ψ.toLp 2 volume := by
    apply (Lp.fourierTransformₗᵢ (Euc d) (CVec d)).injective
    apply Lp.ext
    filter_upwards [fourier_lerayProjL2_apply_ae d (ψ.toLp 2 volume),
      (SchwartzMap.toLp_fourier_eq (E := Euc d) (F := CVec d) ψ).symm ▸
        (𝓕 ψ).coeFn_toLp (by norm_num) volume] with ξ hL hF
    have hψF (k : Fin d) :
        (𝓕 ψ ξ) k =
          (if k = i₀ then (2 * Real.pi * Complex.I * (ξ i₁ : ℂ)) * 𝓕 g ξ else 0) -
            (if k = i₁ then (2 * Real.pi * Complex.I * (ξ i₀ : ℂ)) * 𝓕 g ξ else 0) := by
      have hsub : 𝓕 ψ ξ = 𝓕 (SchwartzMap.postcompCLM (toE d i₀) (∂_{e₁} g)) ξ -
          𝓕 (SchwartzMap.postcompCLM (toE d i₁) (∂_{e₀} g)) ξ := by
        change (SchwartzMap.fourierTransformCLM ℂ
            (SchwartzMap.postcompCLM (toE d i₀) (∂_{e₁} g) -
              SchwartzMap.postcompCLM (toE d i₁) (∂_{e₀} g))) ξ =
          (SchwartzMap.fourierTransformCLM ℂ
              (SchwartzMap.postcompCLM (toE d i₀) (∂_{e₁} g))) ξ -
            (SchwartzMap.fourierTransformCLM ℂ
              (SchwartzMap.postcompCLM (toE d i₁) (∂_{e₀} g))) ξ
        rw [map_sub, sub_apply]
      rw [hsub, PiLp.sub_apply, fourier_postcompCLM_apply, fourier_postcompCLM_apply,
        SchwartzMap.fourier_lineDerivOp_apply, SchwartzMap.fourier_lineDerivOp_apply,
        EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
      simp [toE, smul_eq_mul, mul_one, mul_assoc]
    have hdiv_zero : ∑ k : Fin d, (ξ k : ℂ) * (𝓕 ψ ξ) k = 0 := by
      simp_rw [hψF, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq' Finset.univ i₀, Finset.sum_ite_eq' Finset.univ i₁,
        Finset.mem_univ, ite_true]
      ring
    ext j
    change (𝓕 (lerayProjL2 d (ψ.toLp 2 volume)) ξ) j = (𝓕 (ψ.toLp 2 volume) ξ) j
    rw [hL j]
    simp_rw [hF, lerayMatrixSymbol_eq_ofReal, Complex.ofReal_sub, apply_ite Complex.ofReal,
      Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_pow, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq Finset.univ j, Finset.mem_univ, ite_true]
    have hrest : ∑ k : Fin d,
        ((ξ j : ℂ) * (ξ k : ℂ) / ((‖ξ‖ : ℂ) ^ 2)) * (𝓕 ψ ξ) k = 0 := by
      have hfactor (k : Fin d) :
          ((ξ j : ℂ) * (ξ k : ℂ) / ((‖ξ‖ : ℂ) ^ 2)) * (𝓕 ψ ξ) k =
            ((ξ j : ℂ) / ((‖ξ‖ : ℂ) ^ 2)) * ((ξ k : ℂ) * (𝓕 ψ ξ) k) := by ring
      simp_rw [hfactor, ← Finset.mul_sum, hdiv_zero, mul_zero]
    rw [hrest, sub_zero]
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hLp : lerayProjLp d p hp1 hp (ψ.toLp p volume) = ψ.toLp p volume := by
    apply Lp.ext
    filter_upwards [lerayProjLp_toLp_ae_eq d p hp1 hp ψ,
      (by rw [hL2] : (lerayProjL2 d (ψ.toLp 2 volume) : Euc d → CVec d) =
        (ψ.toLp 2 volume : Euc d → CVec d)) ▸ ψ.coeFn_toLp (by norm_num) volume,
      ψ.coeFn_toLp hp0 volume] with x h1 h2 h3
    rw [h1, h2, h3]
  have hg_fderiv : fderiv ℝ (g : Euc d → ℂ) e₁ e₁ = (-2 : ℂ) * Complex.exp (-1) := by
    have hfn : (g : Euc d → ℂ) = fun x : Euc d ↦ Complex.exp (-1 * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
      ext x; simp [g]
    have hd_sq : HasFDerivAt (fun x : Euc d ↦ ((‖x‖ ^ 2 : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (2 • innerSL ℝ e₁)) e₁ :=
      Complex.ofRealCLM.hasFDerivAt.comp e₁ (hasStrictFDerivAt_norm_sq e₁).hasFDerivAt
    have hd_exp : HasFDerivAt (fun x : Euc d ↦ Complex.exp (-1 * ((‖x‖ ^ 2 : ℝ) : ℂ)))
        ((Complex.exp (-1 * ((‖e₁‖ ^ 2 : ℝ) : ℂ))) •
          ((-1 : ℂ) • (Complex.ofRealCLM.comp (2 • innerSL ℝ e₁)))) e₁ :=
      (hd_sq.const_mul (-1 : ℂ)).cexp
    rw [hfn, hd_exp.fderiv]
    have he1_norm : ‖e₁‖ = 1 := by simp [e₁]
    simp [he1_norm, smul_eq_mul]
    ring
  have hψ_ne : ψ e₁ ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun v : CVec d ↦ v i₀) h0
    simp only [ψ, sub_apply, PiLp.sub_apply, SchwartzMap.postcompCLM_apply,
      toE, toSpanSingleton_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
      ite_true, hi01, ite_false, mul_zero, mul_one, sub_zero, PiLp.zero_apply] at hcoord
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hg_fderiv] at hcoord
    exact absurd hcoord (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) (Complex.exp_ne_zero _))
  have hne : ψ.toLp p volume ≠ 0 := by
    intro hzero
    have hae : ∀ᵐ x ∂(volume : Measure (Euc d)), ψ x = 0 := by
      filter_upwards [ψ.coeFn_toLp hp0 volume,
        hzero ▸ Lp.coeFn_zero (CVec d) p (volume : Measure (Euc d))] with x hx1 hx2
      rw [← hx1, hx2, Pi.zero_apply]
    have hmeas0 : volume {x : Euc d | ψ x ≠ 0} = 0 := by
      simpa [ae_iff] using hae
    have hpos : 0 < volume {x : Euc d | ψ x ≠ 0} :=
      (isOpen_ne.preimage ψ.continuous).measure_pos volume ⟨e₁, hψ_ne⟩
    exact hpos.ne' hmeas0
  exact ⟨ψ.toLp p volume, hne, hLp⟩

end LpProjection

end TauCeti.PDE
