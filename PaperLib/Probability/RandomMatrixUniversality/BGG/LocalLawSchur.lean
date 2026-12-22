module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.ResolventSchur
public import PaperLib.Probability.RandomMatrixUniversality.BGG.VarianceStability

/-!
# Deterministic Schur Estimates and Vertical Bootstrap for the Local Semicircle Law

This module derives deterministic single-point Schur-complement resolvent bounds, linear-stability
self-improvement (including the exterior spectral regime), and the deterministic vertical
step-down bootstrap from the self-normalized conditional Schur tails in `ResolventSchur` and the
quadratic stability framework in `VarianceStability`.

## Main results

* `ProbabilityTheory.norm_resolventTransform_le_inv_of_im_pos`,
  `ProbabilityTheory.norm_resolventTransform_sub_le_of_im_pos`,
  `ProbabilityTheory.norm_resolvent_diag_sub_m_sc_le_two_div_im`,
  `ProbabilityTheory.norm_resolvent_avg_sub_m_sc_le_of_diag`,
  `ProbabilityTheory.norm_resolvent_avg_sub_avg_le`: upper half-plane bounds and Lipschitz
  estimates for the Stieltjes transform and normalized resolvent trace.
* `ProbabilityTheory.im_minorResolvent_diag_le_two_mul`,
  `ProbabilityTheory.im_minorResolvent_trace_le_two_mul`,
  `ProbabilityTheory.norm_resolvent_offDiag_le_of_schur`,
  `ProbabilityTheory.norm_wignerSchurError_le_sharp`,
  `ProbabilityTheory.norm_wignerSchurError_le_of_im_avg_le`,
  `ProbabilityTheory.norm_wignerSchurError_le_weak`: deterministic single-point Schur
  consequences turning self-normalized row/quadratic bounds into minor-trace and error bounds.
* `ProbabilityTheory.norm_resolvent_diag_sub_m_sc_le_of_linear_stability`,
  `ProbabilityTheory.norm_resolvent_diag_sub_m_sc_le_exterior_of_schur`: AM-GM feedback elimination
  from linear self-consistent stability bounds (specialized to the exterior regime
  `2.1 ≤ |z.re|`).
* `ProbabilityTheory.vertical_weak_local_law`: deterministic vertical step-down induction from
  `η_max = max 4000 (120 (1 + 4 c₂ / c₁))` to `η_min` via monotonicity of `‖D(E + i η)‖`
  for branch selection without IVT.

Note: declarations remain in `ProbabilityTheory` to preserve downstream API compatibility.
-/

open scoped Matrix BigOperators NNReal
open Matrix MeasureTheory ProbabilityTheory Set Complex TauCeti.Probability

namespace ProbabilityTheory

@[expose] public section

/-! ### 1. Analytic semicircle and resolvent Lipschitz bounds -/

section AnalyticBounds

/-- For any probability measure `μ` on `ℝ` and `z` in the upper half-plane,
`‖m_μ(z)‖ ≤ (Im z)⁻¹`. -/
theorem norm_resolventTransform_le_inv_of_im_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {z : ℂ} (hz : 0 < z.im) :
    ‖resolventTransform μ z‖ ≤ z.im⁻¹ := by
  have h := norm_resolventTransform_le (μ := μ) hz.ne'
  rwa [abs_of_pos hz, probReal_univ, mul_one] at h

/-- For any probability measure `μ` on `ℝ` and `z, w` in the upper half-plane,
`‖m_μ(z) - m_μ(w)‖ ≤ ‖z - w‖ / (Im z · Im w)`. -/
theorem norm_resolventTransform_sub_le_of_im_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖resolventTransform μ z - resolventTransform μ w‖ ≤ ‖z - w‖ / (z.im * w.im) := by
  have h := norm_resolventTransform_sub_le (μ := μ) hz.ne' hw.ne'
  rwa [abs_of_pos hz, abs_of_pos hw, probReal_univ, mul_one] at h

/-- Legacy specialization of `norm_resolventTransform_le_inv_of_im_pos` to
`semicircleReal 0 1`. -/
theorem bgg_norm_resTrans_semi_le_inv {z : ℂ} (hz : 0 < z.im) :
    ‖resolventTransform (semicircleReal 0 1) z‖ ≤ z.im⁻¹ :=
  norm_resolventTransform_le_inv_of_im_pos hz

/-- Legacy specialization of `norm_resolventTransform_sub_le_of_im_pos` to
`semicircleReal 0 1`. -/
theorem bgg_norm_resTrans_semi_sub_le {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖resolventTransform (semicircleReal 0 1) z - resolventTransform (semicircleReal 0 1) w‖ ≤
      ‖z - w‖ / (z.im * w.im) :=
  norm_resolventTransform_sub_le_of_im_pos hz hw

/-- Coarse diagonal deviation bound `‖G_{ii}(z) - m_sc(z)‖ ≤ 2 / Im z`. -/
theorem norm_resolvent_diag_sub_m_sc_le_two_div_im {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) (i : Fin N) :
    ‖(A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤ 2 / z.im := by
  have h1 := norm_resolvent_apply_le hA hz i i
  have h2 := norm_resolventTransform_le_inv_of_im_pos (μ := semicircleReal 0 1) hz
  calc ‖(A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖
      ≤ ‖(A - z • 1)⁻¹ i i‖ + ‖resolventTransform (semicircleReal 0 1) z‖ := norm_sub_le _ _
    _ ≤ z.im⁻¹ + z.im⁻¹ := add_le_add h1 h2
    _ = 2 / z.im := by ring

/-- Averaging preserves uniform diagonal bounds against `m_sc(z)`. -/
theorem norm_resolvent_avg_sub_m_sc_le_of_diag {N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} {z : ℂ} {B : ℝ}
    (hdiag : ∀ i : Fin N, ‖(A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤ B) :
    ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i) -
        resolventTransform (semicircleReal 0 1) z‖ ≤ B := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
  have hrew : ((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i) -
        resolventTransform (semicircleReal 0 1) z =
      (N : ℂ)⁻¹ * ∑ i : Fin N,
        ((A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hN_ne]
  rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ i : Fin N,
          ((A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z)‖
      ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
          ‖(A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hdiag i) (by positivity)
    _ = B := by simp [inv_mul_cancel_left₀ hN_pos.ne']

/-- Lipschitz bound for the normalized trace `m_N(z) = N⁻¹ ∑_i G_{ii}(z)`. -/
theorem norm_resolvent_avg_sub_avg_le {N : ℕ} (hN : 1 ≤ N) {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i) -
        ((N : ℂ)⁻¹ * ∑ i : Fin N, (A - w • 1)⁻¹ i i)‖ ≤ ‖z - w‖ / (z.im * w.im) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, ((A - z • 1)⁻¹ i i - (A - w • 1)⁻¹ i i)‖
      ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(A - z • 1)⁻¹ i i - (A - w • 1)⁻¹ i i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (‖z - w‖ / (z.im * w.im)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ bgg_norm_res_apply_sub_le hA hz hw i i) (by positivity)
    _ = ‖z - w‖ / (z.im * w.im) := by simp [inv_mul_cancel_left₀ hN_pos.ne']

end AnalyticBounds

/-! ### 2. Deterministic single-point Schur consequences -/

section DeterministicSchur

/-- **Minor-diagonal bootstrap**: if `‖G_{ii}‖ ≤ 2`, `4 B ≤ Im z`, and the self-normalized
off-diagonal row bound holds with factor `√B`, then `Im G^{(i)}_{jj} ≤ 2 Im G_{jj}`. -/
theorem im_minorResolvent_diag_le_two_mul {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hR : ∀ a b, (A a b).im = 0) {z : ℂ} (hz : 0 < z.im)
    {B : ℝ} (hB : 0 ≤ B) (hBη : 4 * B ≤ z.im) (i : Fin N)
    (hGii : ‖(A - z • 1)⁻¹ i i‖ ≤ 2) (j : {a : Fin N // a ≠ i})
    (hoff : ‖∑ a : {a : Fin N // a ≠ i},
        (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j a *
          A a.val i‖ ≤
      Real.sqrt B * Real.sqrt
        (((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j).im /
          z.im)) :
    ((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j).im ≤
      2 * ((A - z • 1)⁻¹ j.val j.val).im := by
  let Bmat : Matrix {a // a ≠ i} {a // a ≠ i} ℂ := A.submatrix (↑) (↑)
  let R' : Matrix {a // a ≠ i} {a // a ≠ i} ℂ := (Bmat - z • 1)⁻¹
  let aᵢ : {a // a ≠ i} → ℂ := fun a ↦ A a.val i
  have hB_herm : Bmat.IsHermitian := hA.submatrix _
  have hB_real : ∀ a b, (Bmat a b).im = 0 := fun a b ↦ hR a.val b.val
  have hR'_t : R'ᵀ = R' := resolvent_transpose_of_realSym hB_herm hB_real z
  have hsym_vec : (star aᵢ ᵥ* R') j = (R' *ᵥ aᵢ) j := by
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hstar : star (aᵢ a) = aᵢ a := Complex.conj_eq_iff_im.mpr (hR a.val i)
    have hRa : R' a j = R' j a := by
      have := congrFun (congrFun hR'_t j) a
      simpa [Matrix.transpose_apply] using this
    rw [Pi.star_apply, hstar, hRa, mul_comm]
  have hdiff : (A - z • 1)⁻¹ j.val j.val - R' j j = (A - z • 1)⁻¹ i i * ((R' *ᵥ aᵢ) j) ^ 2 := by
    have h := hA.inv_sub_smul_one_apply_minor hz.ne' i j j
    change (A - z • 1)⁻¹ j.val j.val =
        R' j j + (A - z • 1)⁻¹ i i * ((R' *ᵥ aᵢ) j * (star aᵢ ᵥ* R') j)
      at h
    rw [hsym_vec] at h
    linear_combination h
  have him_pos : 0 < (R' j j).im := hB_herm.im_inv_sub_smul_one_apply_self_pos (by simpa using hz) j
  have him_div_nn : 0 ≤ (R' j j).im / z.im := div_nonneg him_pos.le hz.le
  have hsq : ‖(R' *ᵥ aᵢ) j‖ ^ 2 ≤ B * ((R' j j).im / z.im) := by
    calc ‖(R' *ᵥ aᵢ) j‖ ^ 2
        ≤ (Real.sqrt B * Real.sqrt ((R' j j).im / z.im)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hoff 2
      _ = B * ((R' j j).im / z.im) := by rw [mul_pow, Real.sq_sqrt hB, Real.sq_sqrt him_div_nn]
  have hnorm_diff : ‖(A - z • 1)⁻¹ j.val j.val - R' j j‖ ≤ (1 / 2 : ℝ) * (R' j j).im := by
    rw [hdiff, norm_mul, norm_pow]
    have h1 : ‖(A - z • 1)⁻¹ i i‖ * ‖(R' *ᵥ aᵢ) j‖ ^ 2 ≤ 2 * (B * ((R' j j).im / z.im)) :=
      mul_le_mul hGii hsq (sq_nonneg _) (by positivity)
    have h2 : 2 * B / z.im ≤ 1 / 2 := by rw [div_le_iff₀ hz]; linarith
    calc ‖(A - z • 1)⁻¹ i i‖ * ‖(R' *ᵥ aᵢ) j‖ ^ 2
        ≤ (2 * B / z.im) * (R' j j).im := by
          have heq : 2 * (B * ((R' j j).im / z.im)) = (2 * B / z.im) * (R' j j).im := by ring
          linarith
      _ ≤ (1 / 2 : ℝ) * (R' j j).im := mul_le_mul_of_nonneg_right h2 him_pos.le
  have him_sub : (R' j j).im - ((A - z • 1)⁻¹ j.val j.val).im ≤
      ‖(A - z • 1)⁻¹ j.val j.val - R' j j‖ := by
    have h1 : (R' j j).im - ((A - z • 1)⁻¹ j.val j.val).im =
        -(((A - z • 1)⁻¹ j.val j.val - R' j j).im) := by simp
    rw [h1]
    exact (neg_le_abs _).trans (abs_im_le_norm _)
  linarith

/-- **Minor-trace bootstrap**: summing `im_minorResolvent_diag_le_two_mul` over `j ≠ i` yields
`Im tr G^{(i)} ≤ 2 N Im m_N(z)`. -/
theorem im_minorResolvent_trace_le_two_mul {N : ℕ} (hN : 1 ≤ N) {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hR : ∀ a b, (A a b).im = 0) {z : ℂ} (hz : 0 < z.im)
    {B : ℝ} (hB : 0 ≤ B) (hBη : 4 * B ≤ z.im) (i : Fin N)
    (hGii : ‖(A - z • 1)⁻¹ i i‖ ≤ 2)
    (hoff : ∀ j : {a : Fin N // a ≠ i},
      ‖∑ a : {a : Fin N // a ≠ i},
          (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j a *
            A a.val i‖ ≤
        Real.sqrt B * Real.sqrt
          (((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j).im /
            z.im)) :
    ((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹).trace).im ≤
      2 * (N : ℝ) * (((N : ℂ)⁻¹ * ∑ j : Fin N, (A - z • 1)⁻¹ j j).im) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have htr_minor :
      ((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹).trace).im =
      ∑ j : {a // a ≠ i},
        ((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j).im := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
  have hsum_full : (N : ℝ) * (((N : ℂ)⁻¹ * ∑ j : Fin N, (A - z • 1)⁻¹ j j).im) =
      ∑ j : Fin N, ((A - z • 1)⁻¹ j j).im := by
    have hinv : ((N : ℂ)⁻¹ * ∑ j : Fin N, (A - z • 1)⁻¹ j j).im =
        (N : ℝ)⁻¹ * ∑ j : Fin N, ((A - z • 1)⁻¹ j j).im := by
      have hcast : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by simp
      rw [hcast, Complex.im_ofReal_mul, Complex.im_sum]
    rw [hinv, mul_inv_cancel_left₀ hN_pos.ne']
  have hsplit : ∑ j : Fin N, ((A - z • 1)⁻¹ j j).im =
      ((A - z • 1)⁻¹ i i).im + ∑ j : {a // a ≠ i}, ((A - z • 1)⁻¹ j.val j.val).im :=
    Fintype.sum_eq_add_sum_subtype_ne (fun j ↦ ((A - z • 1)⁻¹ j j).im) i
  have him_i : 0 < ((A - z • 1)⁻¹ i i).im :=
    hA.im_inv_sub_smul_one_apply_self_pos (by simpa using hz) i
  rw [htr_minor, mul_assoc, hsum_full, hsplit]
  calc ∑ j : {a // a ≠ i},
          ((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j).im
      ≤ ∑ j : {a // a ≠ i}, (2 * ((A - z • 1)⁻¹ j.val j.val).im) :=
        Finset.sum_le_sum fun j _ ↦ im_minorResolvent_diag_le_two_mul hA hR hz hB hBη i hGii j
          (hoff j)
    _ = 2 * ∑ j : {a // a ≠ i}, ((A - z • 1)⁻¹ j.val j.val).im := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (((A - z • 1)⁻¹ i i).im + ∑ j : {a // a ≠ i}, ((A - z • 1)⁻¹ j.val j.val).im) := by
        linarith

/-- **Off-diagonal resolvent entry bound**: for `j ≠ i`,
`‖G_{ji}‖ ≤ 3 √(N B) √(Im G_{jj} / (N Im z))`. -/
theorem norm_resolvent_offDiag_le_of_schur {N : ℕ} (hN : 1 ≤ N) {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hR : ∀ a b, (A a b).im = 0) {z : ℂ} (hz : 0 < z.im)
    {B : ℝ} (hB : 0 ≤ B) (hBη : 4 * B ≤ z.im) {i j : Fin N} (hji : j ≠ i)
    (hGii : ‖(A - z • 1)⁻¹ i i‖ ≤ 2)
    (hoff : ‖∑ a : {a : Fin N // a ≠ i},
        (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹)
          ⟨j, hji⟩ a * A a.val i‖ ≤
      Real.sqrt B * Real.sqrt
        (((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹)
          ⟨j, hji⟩ ⟨j, hji⟩).im / z.im)) :
    ‖(A - z • 1)⁻¹ j i‖ ≤
      3 * Real.sqrt ((N : ℝ) * B) *
        Real.sqrt (((A - z • 1)⁻¹ j j).im / ((N : ℝ) * z.im)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcol := resolvent_offDiag_col_eq hA hz.ne' i ⟨j, hji⟩
  have him_le := im_minorResolvent_diag_le_two_mul hA hR hz hB hBη i hGii ⟨j, hji⟩ hoff
  have him_j_nn : 0 ≤ ((A - z • 1)⁻¹ j j).im :=
    (hA.im_inv_sub_smul_one_apply_self_pos (by simpa using hz) j).le
  have h2sqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
    have hsq : (2 * Real.sqrt 2) ^ 2 ≤ 3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hrew : Real.sqrt B * Real.sqrt (2 * ((A - z • 1)⁻¹ j j).im / z.im) =
      Real.sqrt 2 * Real.sqrt ((N : ℝ) * B) *
        Real.sqrt (((A - z • 1)⁻¹ j j).im / ((N : ℝ) * z.im)) := by
    have h1 : 2 * ((A - z • 1)⁻¹ j j).im / z.im =
        2 * (N : ℝ) * (((A - z • 1)⁻¹ j j).im / ((N : ℝ) * z.im)) := by
      field_simp [hN_pos.ne', hz.ne']
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      Real.sqrt_mul hN_pos.le]
    ring
  calc ‖(A - z • 1)⁻¹ j i‖
      = ‖(A - z • 1)⁻¹ i i‖ *
          ‖∑ a : {a : Fin N // a ≠ i},
            (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹)
              ⟨j, hji⟩ a * A a.val i‖ := by
        rw [hcol, norm_mul, norm_neg]
    _ ≤ 2 * (Real.sqrt B * Real.sqrt
          (((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹)
            ⟨j, hji⟩ ⟨j, hji⟩).im / z.im)) :=
        mul_le_mul hGii hoff (norm_nonneg _) (by positivity)
    _ ≤ 2 * (Real.sqrt B * Real.sqrt (2 * ((A - z • 1)⁻¹ j j).im / z.im)) := by
        gcongr
    _ = (2 * Real.sqrt 2) * (Real.sqrt ((N : ℝ) * B) *
          Real.sqrt (((A - z • 1)⁻¹ j j).im / ((N : ℝ) * z.im))) := by
        rw [hrew]; ring
    _ ≤ 3 * (Real.sqrt ((N : ℝ) * B) *
          Real.sqrt (((A - z • 1)⁻¹ j j).im / ((N : ℝ) * z.im))) :=
        mul_le_mul_of_nonneg_right h2sqrt2 (by positivity)
    _ = 3 * Real.sqrt ((N : ℝ) * B) *
          Real.sqrt (((A - z • 1)⁻¹ j j).im / ((N : ℝ) * z.im)) := by ring

/-- **Sharp single-point Schur error bound** (retaining `Im m_N(z)` explicitly for both weak
bootstrapping and sharp exterior/fluctuation-averaging bounds). -/
theorem norm_wignerSchurError_le_sharp {N : ℕ} (hN : 1 ≤ N) {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hR : ∀ a b, (A a b).im = 0)
    (S : Fin N → Fin N → ℝ) {c₂ : ℝ} (hS_nn : ∀ i j, 0 ≤ S i j)
    (hS_le : ∀ i j, S i j ≤ c₂ / (N : ℝ)) {z : ℂ} (hz : 0 < z.im)
    {B : ℝ} (hB : 0 ≤ B) (hBη : 4 * B ≤ z.im) (i : Fin N)
    (hGii : ‖(A - z • 1)⁻¹ i i‖ ≤ 2)
    (hdiag : ‖A i i‖ ≤ Real.sqrt B)
    (hoff : ∀ j : {a : Fin N // a ≠ i},
      ‖∑ a : {a : Fin N // a ≠ i},
          (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j a *
            A a.val i‖ ≤
        Real.sqrt B * Real.sqrt
          (((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j).im /
            z.im))
    (hquad : ‖star (fun a : {a // a ≠ i} ↦ A a.val i) ⬝ᵥ
          ((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) *ᵥ
            fun a : {a // a ≠ i} ↦ A a.val i) -
        ∑ j : {a // a ≠ i}, (S i j.val : ℂ) *
          (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j‖ ≤
      B * Real.sqrt
        (((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹).trace).im /
          z.im)) :
    let mN : ℂ := (N : ℂ)⁻¹ * ∑ j : Fin N, (A - z • 1)⁻¹ j j
    ‖wignerSchurError A S z i‖ ≤
      Real.sqrt B + ((N : ℝ) * B) * Real.sqrt (2 * mN.im / ((N : ℝ) * z.im)) +
        4 * c₂ * ((N : ℝ) * B) * mN.im / ((N : ℝ) * z.im) + 2 * c₂ / (N : ℝ) := by
  intro mN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc₂_nn : 0 ≤ c₂ := by
    have := (hS_nn i i).trans (hS_le i i)
    exact (div_nonneg_iff.mp this).elim (fun h ↦ h.1) (fun h ↦ by linarith)
  have htr := im_minorResolvent_trace_le_two_mul hN hA hR hz hB hBη i hGii hoff
  have hmN_im_nn : 0 ≤ mN.im := by
    have hcast : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by simp
    simp only [mN, hcast, Complex.im_ofReal_mul, Complex.im_sum]
    exact mul_nonneg (inv_nonneg.mpr hN_pos.le)
      (Finset.sum_nonneg fun j _ ↦
        (hA.im_inv_sub_smul_one_apply_self_pos (by simpa using hz) j).le)
  have hquad_le : ‖wignerQuadFluct A S z i‖ ≤
      Real.sqrt B + ((N : ℝ) * B) * Real.sqrt (2 * mN.im / ((N : ℝ) * z.im)) := by
    rw [wignerQuadFluct_def]
    have hq2 : B * Real.sqrt
        (((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹).trace).im /
          z.im) ≤ ((N : ℝ) * B) * Real.sqrt (2 * mN.im / ((N : ℝ) * z.im)) := by
      have h1 : B * Real.sqrt (2 * (N : ℝ) * mN.im / z.im) =
          ((N : ℝ) * B) * Real.sqrt (2 * mN.im / ((N : ℝ) * z.im)) := by
        have h2 : 2 * (N : ℝ) * mN.im / z.im =
            (N : ℝ) ^ 2 * (2 * mN.im / ((N : ℝ) * z.im)) := by
          field_simp [hN_pos.ne', hz.ne']
        rw [h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN_pos.le]
        ring
      calc B * Real.sqrt
              (((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹).trace).im /
                z.im)
          ≤ B * Real.sqrt (2 * (N : ℝ) * mN.im / z.im) := by gcongr
        _ = ((N : ℝ) * B) * Real.sqrt (2 * mN.im / ((N : ℝ) * z.im)) := h1
    exact (norm_sub_le _ _).trans (add_le_add hdiag (hquad.trans hq2))
  have hshift_le : ‖wignerMinorShift A S z i‖ ≤
      4 * c₂ * ((N : ℝ) * B) * mN.im / ((N : ℝ) * z.im) := by
    have hms := norm_wignerMinorShift_le_of_offDiag_le hA hR S hz i (hS_nn i) (hS_le i) hoff
    rw [Real.sq_sqrt hB] at hms
    have htr_div : ((((A.submatrix (↑) (↑) :
        Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹).trace.im / z.im) ≤
        2 * (N : ℝ) * mN.im / z.im := div_le_div_of_nonneg_right htr hz.le
    have htr_nn : 0 ≤ ((((A.submatrix (↑) (↑) :
        Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹).trace.im / z.im) := by
      have : 0 ≤ ((((A.submatrix (↑) (↑) :
          Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹).trace.im) := by
        simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
        exact Finset.sum_nonneg fun j _ ↦
          ((hA.submatrix _).im_inv_sub_smul_one_apply_self_pos (by simpa using hz) j).le
      exact div_nonneg this hz.le
    calc ‖wignerMinorShift A S z i‖
        ≤ ‖(A - z • 1)⁻¹ i i‖ * (c₂ / (N : ℝ)) * B *
            ((((A.submatrix (↑) (↑) :
              Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹).trace.im / z.im) := hms
      _ ≤ 2 * (c₂ / (N : ℝ)) * B * (2 * (N : ℝ) * mN.im / z.im) := by
          gcongr
      _ = 4 * c₂ * ((N : ℝ) * B) * mN.im / ((N : ℝ) * z.im) := by
          field_simp [hN_pos.ne', hz.ne']; ring
  have hSii_le : ‖(S i i : ℂ) * (A - z • 1)⁻¹ i i‖ ≤ 2 * c₂ / (N : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS_nn i i)]
    calc S i i * ‖(A - z • 1)⁻¹ i i‖ ≤ (c₂ / (N : ℝ)) * 2 :=
          mul_le_mul (hS_le i i) hGii (norm_nonneg _) (by positivity)
      _ = 2 * c₂ / (N : ℝ) := by ring
  rw [wignerSchurError_def]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)

/-- **Parameterized weak single-point Schur error bound**: when `‖G_{ii}‖ ≤ 2`,
`Im m_N(z) ≤ M`, `z.im ≤ η_max`, `1 ≤ N B`, and `4 B ≤ z.im`, the total error satisfies
`‖wignerSchurError A S z i‖ ≤ (√η_max + √(2 M) + 4 c₂ M + 2 c₂ η_max) (N B) / √(N Im z)`. -/
theorem norm_wignerSchurError_le_of_im_avg_le {N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hR : ∀ a b, (A a b).im = 0)
    (S : Fin N → Fin N → ℝ) {c₂ η_max M : ℝ} (hS_nn : ∀ i j, 0 ≤ S i j)
    (hS_le : ∀ i j, S i j ≤ c₂ / (N : ℝ)) {z : ℂ} (hz : 0 < z.im) (hz_le : z.im ≤ η_max)
    {B : ℝ} (hNB : 1 ≤ (N : ℝ) * B) (hBη : 4 * B ≤ z.im) (i : Fin N)
    (hGii : ‖(A - z • 1)⁻¹ i i‖ ≤ 2)
    (hmN : ((N : ℂ)⁻¹ * ∑ j : Fin N, (A - z • 1)⁻¹ j j).im ≤ M)
    (hdiag : ‖A i i‖ ≤ Real.sqrt B)
    (hoff : ∀ j : {a : Fin N // a ≠ i},
      ‖∑ a : {a : Fin N // a ≠ i},
          (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j a *
            A a.val i‖ ≤
        Real.sqrt B * Real.sqrt
          (((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j).im /
            z.im))
    (hquad : ‖star (fun a : {a // a ≠ i} ↦ A a.val i) ⬝ᵥ
          ((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) *ᵥ
            fun a : {a // a ≠ i} ↦ A a.val i) -
        ∑ j : {a // a ≠ i}, (S i j.val : ℂ) *
          (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j‖ ≤
      B * Real.sqrt
        (((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹).trace).im /
          z.im)) :
    ‖wignerSchurError A S z i‖ ≤
      (Real.sqrt η_max + Real.sqrt (2 * M) + 4 * c₂ * M + 2 * c₂ * η_max) * ((N : ℝ) * B) /
        Real.sqrt ((N : ℝ) * z.im) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hη_max_nn : 0 ≤ η_max := hz.le.trans hz_le
  have hB : 0 ≤ B := by
    have : 0 < (N : ℝ) * B := lt_of_lt_of_le zero_lt_one hNB
    exact (mul_pos_iff.mp this).elim (fun h ↦ h.2.le) (fun h ↦ by linarith)
  have hc₂_nn : 0 ≤ c₂ := by
    have := (hS_nn i i).trans (hS_le i i)
    exact (div_nonneg_iff.mp this).elim (fun h ↦ h.1) (fun h ↦ by linarith)
  set mN : ℂ := (N : ℂ)⁻¹ * ∑ j : Fin N, (A - z • 1)⁻¹ j j
  have hmN_im_nn : 0 ≤ mN.im := by
    have hcast : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by simp
    simp only [mN, hcast, Complex.im_ofReal_mul, Complex.im_sum]
    exact mul_nonneg (inv_nonneg.mpr hN_pos.le)
      (Finset.sum_nonneg fun j _ ↦
        (hA.im_inv_sub_smul_one_apply_self_pos (by simpa using hz) j).le)
  have hM_nn : 0 ≤ M := hmN_im_nn.trans hmN
  have hNη_ge : 1 ≤ (N : ℝ) * z.im := by nlinarith
  have hsqrtNη_ge : 1 ≤ Real.sqrt ((N : ℝ) * z.im) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hNη_ge
  have hsqrtNη_pos : 0 < Real.sqrt ((N : ℝ) * z.im) := by linarith
  have hsharp := norm_wignerSchurError_le_sharp hN hA hR S hS_nn hS_le hz hB hBη i hGii hdiag
    hoff hquad
  have ht1 : Real.sqrt B ≤ Real.sqrt η_max * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im) := by
    have hsqrtNB : Real.sqrt ((N : ℝ) * B) ≤ (N : ℝ) * B := by
      have h1 : Real.sqrt ((N : ℝ) * B) ^ 2 ≤ ((N : ℝ) * B) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; nlinarith
      nlinarith [Real.sqrt_nonneg ((N : ℝ) * B)]
    have h1 : Real.sqrt B =
        Real.sqrt z.im * Real.sqrt ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im) := by
      rw [← Real.sqrt_mul hz.le, ← Real.sqrt_div (by positivity)]
      congr 1; field_simp [hN_pos.ne', hz.ne']
    rw [h1]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (Real.sqrt_le_sqrt hz_le) hsqrtNB (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      hsqrtNη_pos.le
  have ht2 : ((N : ℝ) * B) * Real.sqrt (2 * mN.im / ((N : ℝ) * z.im)) ≤
      Real.sqrt (2 * M) * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im) := by
    have h1 : Real.sqrt (2 * mN.im / ((N : ℝ) * z.im)) ≤
        Real.sqrt (2 * M) / Real.sqrt ((N : ℝ) * z.im) := by
      rw [Real.sqrt_div (by positivity)]
      exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hsqrtNη_pos.le
    calc ((N : ℝ) * B) * Real.sqrt (2 * mN.im / ((N : ℝ) * z.im))
        ≤ ((N : ℝ) * B) * (Real.sqrt (2 * M) / Real.sqrt ((N : ℝ) * z.im)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Real.sqrt (2 * M) * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im) := by ring
  have hsq : Real.sqrt ((N : ℝ) * z.im) ≤ (N : ℝ) * z.im := by
    have h1 : Real.sqrt ((N : ℝ) * z.im) ^ 2 = (N : ℝ) * z.im := Real.sq_sqrt (by positivity)
    nlinarith
  have ht3 : 4 * c₂ * ((N : ℝ) * B) * mN.im / ((N : ℝ) * z.im) ≤
      4 * c₂ * M * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im) := by
    calc 4 * c₂ * ((N : ℝ) * B) * mN.im / ((N : ℝ) * z.im)
        ≤ 4 * c₂ * ((N : ℝ) * B) * M / ((N : ℝ) * z.im) := by gcongr
      _ = 4 * c₂ * M * ((N : ℝ) * B) / ((N : ℝ) * z.im) := by ring
      _ ≤ 4 * c₂ * M * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im) :=
          div_le_div_of_nonneg_left (by positivity) hsqrtNη_pos hsq
  have ht4 : 2 * c₂ / (N : ℝ) ≤
      2 * c₂ * η_max * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im) := by
    calc 2 * c₂ / (N : ℝ) = 2 * c₂ * z.im / ((N : ℝ) * z.im) := by
          field_simp [hN_pos.ne', hz.ne']
      _ ≤ 2 * c₂ * η_max * ((N : ℝ) * B) / ((N : ℝ) * z.im) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          calc 2 * c₂ * z.im ≤ 2 * c₂ * η_max := by nlinarith
            _ ≤ 2 * c₂ * η_max * ((N : ℝ) * B) := le_mul_of_one_le_right (by positivity) hNB
      _ ≤ 2 * c₂ * η_max * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im) :=
          div_le_div_of_nonneg_left (by positivity) hsqrtNη_pos hsq
  calc ‖wignerSchurError A S z i‖
      ≤ Real.sqrt B + ((N : ℝ) * B) * Real.sqrt (2 * mN.im / ((N : ℝ) * z.im)) +
          4 * c₂ * ((N : ℝ) * B) * mN.im / ((N : ℝ) * z.im) + 2 * c₂ / (N : ℝ) := hsharp
    _ ≤ Real.sqrt η_max * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im) +
          Real.sqrt (2 * M) * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im) +
          4 * c₂ * M * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im) +
          2 * c₂ * η_max * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im) := by linarith
    _ = (Real.sqrt η_max + Real.sqrt (2 * M) + 4 * c₂ * M + 2 * c₂ * η_max) * ((N : ℝ) * B) /
          Real.sqrt ((N : ℝ) * z.im) := by ring

/-- **Weak single-point Schur error bound**: specialization of
`norm_wignerSchurError_le_of_im_avg_le` (with `M = 2`) when
`∀ j, ‖G_{jj} - m_sc(z)‖ ≤ 1 / 1000`, `z.im ≤ η_max`, `1 ≤ N B`, and `4 B ≤ z.im`. -/
theorem norm_wignerSchurError_le_weak {N : ℕ} (hN : 1 ≤ N) {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hR : ∀ a b, (A a b).im = 0)
    (S : Fin N → Fin N → ℝ) {c₂ η_max : ℝ} (hS_nn : ∀ i j, 0 ≤ S i j)
    (hS_le : ∀ i j, S i j ≤ c₂ / (N : ℝ)) {z : ℂ} (hz : 0 < z.im) (hz_le : z.im ≤ η_max)
    {B : ℝ} (hNB : 1 ≤ (N : ℝ) * B) (hBη : 4 * B ≤ z.im) (i : Fin N)
    (hsmall : ∀ j : Fin N,
      ‖(A - z • 1)⁻¹ j j - resolventTransform (semicircleReal 0 1) z‖ ≤ 1 / 1000)
    (hdiag : ‖A i i‖ ≤ Real.sqrt B)
    (hoff : ∀ j : {a : Fin N // a ≠ i},
      ‖∑ a : {a : Fin N // a ≠ i},
          (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j a *
            A a.val i‖ ≤
        Real.sqrt B * Real.sqrt
          (((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j).im /
            z.im))
    (hquad : ‖star (fun a : {a // a ≠ i} ↦ A a.val i) ⬝ᵥ
          ((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) *ᵥ
            fun a : {a // a ≠ i} ↦ A a.val i) -
        ∑ j : {a // a ≠ i}, (S i j.val : ℂ) *
          (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j‖ ≤
      B * Real.sqrt
        (((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹).trace).im /
          z.im)) :
    ‖wignerSchurError A S z i‖ ≤
      (Real.sqrt η_max + 2 + 8 * c₂ + 2 * c₂ * η_max) * ((N : ℝ) * B) /
        Real.sqrt ((N : ℝ) * z.im) := by
  have hm_le : ‖resolventTransform (semicircleReal 0 1) z‖ ≤ 1 :=
    norm_resolventTransform_semicircleReal_zero_one_le_one hz
  have hGii : ‖(A - z • 1)⁻¹ i i‖ ≤ 2 := by
    have h1 := norm_sub_norm_le ((A - z • 1)⁻¹ i i) (resolventTransform (semicircleReal 0 1) z)
    linarith [hsmall i]
  have hmN_im_le : ((N : ℂ)⁻¹ * ∑ j : Fin N, (A - z • 1)⁻¹ j j).im ≤ 2 := by
    have havg := norm_resolvent_avg_sub_m_sc_le_of_diag hN hsmall
    have hmN_norm : ‖(N : ℂ)⁻¹ * ∑ j : Fin N, (A - z • 1)⁻¹ j j‖ ≤ 2 := by
      have h1 := norm_sub_norm_le ((N : ℂ)⁻¹ * ∑ j : Fin N, (A - z • 1)⁻¹ j j)
        (resolventTransform (semicircleReal 0 1) z)
      linarith
    exact (le_abs_self _).trans ((abs_im_le_norm _).trans hmN_norm)
  have h := norm_wignerSchurError_le_of_im_avg_le hN hA hR S hS_nn hS_le hz hz_le hNB hBη i
    hGii hmN_im_le hdiag hoff hquad
  have hsqrt4 : Real.sqrt (2 * (2 : ℝ)) = 2 := by
    rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt4] at h
  refine h.trans (le_of_eq ?_)
  ring

/-- **Linear-stability diagonal self-improvement**: given any stability constant `K` and row
error `ε` such that `‖G_{ii} - m_sc(z)‖ ≤ K (ε + r)` whenever
`∀ j, ‖wignerSchurError A S z j‖ ≤ r`, together with `‖G_{ii}‖ ≤ 2`, `4 B ≤ Im z`, and
`16 K c₂ B ≤ Im z`, AM-GM eliminates the `√Λ` and `Λ` feedback terms in one step, yielding an
explicit diagonal bound depending only on `Im m_sc(z)` and `(N B)² / (N Im z)`. -/
theorem norm_resolvent_diag_sub_m_sc_le_of_linear_stability {N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hR : ∀ a b, (A a b).im = 0)
    (S : Fin N → Fin N → ℝ) {c₂ K ε : ℝ} (hS_nn : ∀ i j, 0 ≤ S i j)
    (hS_le : ∀ i j, S i j ≤ c₂ / (N : ℝ))
    {z : ℂ} (hz : 0 < z.im) {B : ℝ} (hB : 0 ≤ B) (hBη : 4 * B ≤ z.im)
    (hBη_stab : 16 * K * c₂ * B ≤ z.im)
    (hGii : ∀ i : Fin N, ‖(A - z • 1)⁻¹ i i‖ ≤ 2)
    (hstab : ∀ r : ℝ, 0 ≤ r → (∀ i : Fin N, ‖wignerSchurError A S z i‖ ≤ r) →
      ∀ i : Fin N,
        ‖(A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤ K * (ε + r))
    (hdiag : ∀ i : Fin N, ‖A i i‖ ≤ Real.sqrt B)
    (hoff : ∀ i : Fin N, ∀ j : {a : Fin N // a ≠ i},
      ‖∑ a : {a : Fin N // a ≠ i},
          (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j a *
            A a.val i‖ ≤
        Real.sqrt B * Real.sqrt
          (((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j).im /
            z.im))
    (hquad : ∀ i : Fin N,
      ‖star (fun a : {a // a ≠ i} ↦ A a.val i) ⬝ᵥ
            ((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) *ᵥ
              fun a : {a // a ≠ i} ↦ A a.val i) -
          ∑ j : {a // a ≠ i}, (S i j.val : ℂ) *
            (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j‖ ≤
        B * Real.sqrt
          (((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹).trace).im /
            z.im)) :
    let m := resolventTransform (semicircleReal 0 1) z
    ∀ i : Fin N, ‖(A - z • 1)⁻¹ i i - m‖ ≤
      2 * K * (ε + Real.sqrt B + 2 * c₂ / (N : ℝ) +
          ((N : ℝ) * B) * Real.sqrt (2 * m.im / ((N : ℝ) * z.im)) +
          4 * c₂ * ((N : ℝ) * B) * m.im / ((N : ℝ) * z.im)) +
        4 * K ^ 2 * ((N : ℝ) * B) ^ 2 / ((N : ℝ) * z.im) := by
  intro m
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc₂_nn : 0 ≤ c₂ := by
    have := (hS_nn ⟨0, hN⟩ ⟨0, hN⟩).trans (hS_le ⟨0, hN⟩ ⟨0, hN⟩)
    exact (div_nonneg_iff.mp this).elim (fun h ↦ h.1) (fun h ↦ by linarith)
  have hm_im_pos : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  let Λ : ℝ := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    fun i ↦ ‖(A - z • 1)⁻¹ i i - m‖
  have hΛ_ge (i : Fin N) : ‖(A - z • 1)⁻¹ i i - m‖ ≤ Λ :=
    Finset.le_sup' (fun k ↦ ‖(A - z • 1)⁻¹ k k - m‖) (Finset.mem_univ i)
  have hΛ_nn : 0 ≤ Λ := (norm_nonneg _).trans (hΛ_ge ⟨0, hN⟩)
  set mN : ℂ := (N : ℂ)⁻¹ * ∑ j : Fin N, (A - z • 1)⁻¹ j j
  have hmN_im_le : mN.im ≤ m.im + Λ := by
    have h1 := norm_resolvent_avg_sub_m_sc_le_of_diag hN hΛ_ge
    have h2 : mN.im - m.im ≤ ‖mN - m‖ := (le_abs_self _).trans (abs_im_le_norm (mN - m))
    linarith
  have hsqrt_split : Real.sqrt (2 * mN.im / ((N : ℝ) * z.im)) ≤
      Real.sqrt (2 * m.im / ((N : ℝ) * z.im)) + Real.sqrt (2 * Λ / ((N : ℝ) * z.im)) := by
    have hadd : 2 * mN.im / ((N : ℝ) * z.im) ≤
        2 * m.im / ((N : ℝ) * z.im) + 2 * Λ / ((N : ℝ) * z.im) := by
      have : 2 * m.im / ((N : ℝ) * z.im) + 2 * Λ / ((N : ℝ) * z.im) =
          2 * (m.im + Λ) / ((N : ℝ) * z.im) := by ring
      rw [this]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    refine (Real.sqrt_le_sqrt hadd).trans ?_
    rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    nlinarith [Real.sqrt_nonneg (2 * m.im / ((N : ℝ) * z.im)),
      Real.sqrt_nonneg (2 * Λ / ((N : ℝ) * z.im))]
  set ρ : ℝ := Real.sqrt B +
      ((N : ℝ) * B) * (Real.sqrt (2 * m.im / ((N : ℝ) * z.im)) +
        Real.sqrt (2 * Λ / ((N : ℝ) * z.im))) +
      4 * c₂ * ((N : ℝ) * B) * (m.im + Λ) / ((N : ℝ) * z.im) + 2 * c₂ / (N : ℝ)
  have hr_le (i : Fin N) : ‖wignerSchurError A S z i‖ ≤ ρ := by
    have hsharp := norm_wignerSchurError_le_sharp hN hA hR S hS_nn hS_le hz hB hBη i (hGii i)
      (hdiag i) (hoff i) (hquad i)
    have ht1 : ((N : ℝ) * B) * Real.sqrt (2 * mN.im / ((N : ℝ) * z.im)) ≤
        ((N : ℝ) * B) * (Real.sqrt (2 * m.im / ((N : ℝ) * z.im)) +
          Real.sqrt (2 * Λ / ((N : ℝ) * z.im))) :=
      mul_le_mul_of_nonneg_left hsqrt_split (by positivity)
    have ht2 : 4 * c₂ * ((N : ℝ) * B) * mN.im / ((N : ℝ) * z.im) ≤
        4 * c₂ * ((N : ℝ) * B) * (m.im + Λ) / ((N : ℝ) * z.im) := by
      gcongr
    linarith
  have hext := hstab ρ (by positivity) hr_le
  have hΛ_le : Λ ≤ K * (ε + ρ) := Finset.sup'_le _ _ fun i _ ↦ hext i
  have hamgm : K * ((N : ℝ) * B) * Real.sqrt (2 * Λ / ((N : ℝ) * z.im)) ≤
      Λ / 4 + 2 * K ^ 2 * ((N : ℝ) * B) ^ 2 / ((N : ℝ) * z.im) := by
    have hsq := sq_nonneg (Real.sqrt (Λ / 4) -
      K * ((N : ℝ) * B) * Real.sqrt (2 / ((N : ℝ) * z.im)))
    have hcross : 2 * Real.sqrt (Λ / 4) *
        (K * ((N : ℝ) * B) * Real.sqrt (2 / ((N : ℝ) * z.im))) =
        K * ((N : ℝ) * B) * Real.sqrt (2 * Λ / ((N : ℝ) * z.im)) := by
      have h1 : Real.sqrt (Λ / 4) = Real.sqrt Λ / 2 := by
        rw [Real.sqrt_div hΛ_nn, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h2 : Real.sqrt Λ * Real.sqrt (2 / ((N : ℝ) * z.im)) =
          Real.sqrt (2 * Λ / ((N : ℝ) * z.im)) := by
        rw [← Real.sqrt_mul hΛ_nn]; congr 1; ring
      rw [h1]; linear_combination K * ((N : ℝ) * B) * h2
    have hsq1 : Real.sqrt (Λ / 4) ^ 2 = Λ / 4 := Real.sq_sqrt (by positivity)
    have hsq2 : (K * ((N : ℝ) * B) * Real.sqrt (2 / ((N : ℝ) * z.im))) ^ 2 =
        2 * K ^ 2 * ((N : ℝ) * B) ^ 2 / ((N : ℝ) * z.im) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    linarith
  have hlin : K * (4 * c₂ * ((N : ℝ) * B) * Λ / ((N : ℝ) * z.im)) ≤ Λ / 4 := by
    have h1 : 4 * K * c₂ * ((N : ℝ) * B) / ((N : ℝ) * z.im) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have hmul : 4 * K * c₂ * ((N : ℝ) * B) = (1 / 4 : ℝ) * ((N : ℝ) * (16 * K * c₂ * B)) := by
        ring
      have hle := mul_le_mul_of_nonneg_left hBη_stab hN_pos.le
      linarith
    calc K * (4 * c₂ * ((N : ℝ) * B) * Λ / ((N : ℝ) * z.im))
        = (4 * K * c₂ * ((N : ℝ) * B) / ((N : ℝ) * z.im)) * Λ := by ring
      _ ≤ (1 / 4 : ℝ) * Λ := mul_le_mul_of_nonneg_right h1 hΛ_nn
      _ = Λ / 4 := by ring
  have hfinal : Λ ≤ 2 * K * (ε + Real.sqrt B + 2 * c₂ / (N : ℝ) +
        ((N : ℝ) * B) * Real.sqrt (2 * m.im / ((N : ℝ) * z.im)) +
        4 * c₂ * ((N : ℝ) * B) * m.im / ((N : ℝ) * z.im)) +
      4 * K ^ 2 * ((N : ℝ) * B) ^ 2 / ((N : ℝ) * z.im) := by
    have hexp : K * (ε + ρ) =
        K * (ε + Real.sqrt B + 2 * c₂ / (N : ℝ) +
          ((N : ℝ) * B) * Real.sqrt (2 * m.im / ((N : ℝ) * z.im)) +
          4 * c₂ * ((N : ℝ) * B) * m.im / ((N : ℝ) * z.im)) +
        K * ((N : ℝ) * B) * Real.sqrt (2 * Λ / ((N : ℝ) * z.im)) +
        K * (4 * c₂ * ((N : ℝ) * B) * Λ / ((N : ℝ) * z.im)) := by
      simp only [ρ]; ring
    have h2 : 2 * (2 * K ^ 2 * ((N : ℝ) * B) ^ 2 / ((N : ℝ) * z.im)) =
        4 * K ^ 2 * ((N : ℝ) * B) ^ 2 / ((N : ℝ) * z.im) := by ring
    have h3 : 2 * (K * (ε + Real.sqrt B + 2 * c₂ / (N : ℝ) +
          ((N : ℝ) * B) * Real.sqrt (2 * m.im / ((N : ℝ) * z.im)) +
          4 * c₂ * ((N : ℝ) * B) * m.im / ((N : ℝ) * z.im))) =
        2 * K * (ε + Real.sqrt B + 2 * c₂ / (N : ℝ) +
          ((N : ℝ) * B) * Real.sqrt (2 * m.im / ((N : ℝ) * z.im)) +
          4 * c₂ * ((N : ℝ) * B) * m.im / ((N : ℝ) * z.im)) := by ring
    linarith [hΛ_le, hexp, hamgm, hlin, h2, h3]
  exact fun i ↦ (hΛ_ge i).trans hfinal

/-- **Sharp exterior diagonal self-improvement**: specialization of
`norm_resolvent_diag_sub_m_sc_le_of_linear_stability` (with `K = 800`, `ε = c₃ / N`) for
`2.1 ≤ |z.re|` and `‖G_{jj} - m_sc‖ ≤ 10⁻³`, using `selfConsistent_exterior_stability`. -/
theorem norm_resolvent_diag_sub_m_sc_le_exterior_of_schur {N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hR : ∀ a b, (A a b).im = 0)
    (S : Fin N → Fin N → ℝ) {c₂ c₃ : ℝ} (hc₃ : 0 ≤ c₃) (hN_ge : 202 * c₃ ≤ (N : ℝ))
    (hsym : ∀ i j, S i j = S j i) (hS_nn : ∀ i j, 0 ≤ S i j)
    (hS_le : ∀ i j, S i j ≤ c₂ / (N : ℝ))
    (hrow : ∀ i, |∑ j : Fin N, S i j - 1| ≤ c₃ / (N : ℝ))
    {z : ℂ} (hz : 0 < z.im) (hre : (21 / 10 : ℝ) ≤ |z.re|)
    {B : ℝ} (hB : 0 ≤ B) (hBη : 4 * B ≤ z.im) (hBη_ext : 12800 * c₂ * B ≤ z.im)
    (hsmall : ∀ j : Fin N,
      ‖(A - z • 1)⁻¹ j j - resolventTransform (semicircleReal 0 1) z‖ ≤ 1 / 1000)
    (hdiag : ∀ i : Fin N, ‖A i i‖ ≤ Real.sqrt B)
    (hoff : ∀ i : Fin N, ∀ j : {a : Fin N // a ≠ i},
      ‖∑ a : {a : Fin N // a ≠ i},
          (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j a *
            A a.val i‖ ≤
        Real.sqrt B * Real.sqrt
          (((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j).im /
            z.im))
    (hquad : ∀ i : Fin N,
      ‖star (fun a : {a // a ≠ i} ↦ A a.val i) ⬝ᵥ
            ((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) *ᵥ
              fun a : {a // a ≠ i} ↦ A a.val i) -
          ∑ j : {a // a ≠ i}, (S i j.val : ℂ) *
            (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j‖ ≤
        B * Real.sqrt
          (((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹).trace).im /
            z.im)) :
    let m := resolventTransform (semicircleReal 0 1) z
    ∀ i : Fin N, ‖(A - z • 1)⁻¹ i i - m‖ ≤
      1600 * (c₃ / (N : ℝ) + Real.sqrt B + 2 * c₂ / (N : ℝ) +
          ((N : ℝ) * B) * Real.sqrt (2 * m.im / ((N : ℝ) * z.im)) +
          4 * c₂ * ((N : ℝ) * B) * m.im / ((N : ℝ) * z.im)) +
        2560000 * ((N : ℝ) * B) ^ 2 / ((N : ℝ) * z.im) := by
  intro m
  have hm_le : ‖m‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz
  let Λ : ℝ := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    fun i ↦ ‖(A - z • 1)⁻¹ i i - m‖
  have hΛ_ge (i : Fin N) : ‖(A - z • 1)⁻¹ i i - m‖ ≤ Λ :=
    Finset.le_sup' (fun k ↦ ‖(A - z • 1)⁻¹ k k - m‖) (Finset.mem_univ i)
  have hΛ_nn : 0 ≤ Λ := (norm_nonneg _).trans (hΛ_ge ⟨0, hN⟩)
  have hΛ_small : Λ ≤ 1 / 1000 := Finset.sup'_le _ _ fun i _ ↦ hsmall i
  have hGii (i : Fin N) : ‖(A - z • 1)⁻¹ i i‖ ≤ 2 := by
    have h1 := norm_sub_norm_le ((A - z • 1)⁻¹ i i) m
    linarith [hsmall i]
  have hstab : ∀ r : ℝ, 0 ≤ r → (∀ i : Fin N, ‖wignerSchurError A S z i‖ ≤ r) →
      ∀ i : Fin N, ‖(A - z • 1)⁻¹ i i - m‖ ≤ 800 * (c₃ / (N : ℝ) + r) :=
    fun _ hr_nn hr_le ↦ (selfConsistent_exterior_stability hN hc₃ hN_ge hz hre S hsym hS_nn hrow
      (fun i ↦ (A - z • 1)⁻¹ i i) (wignerSchurError A S z)
      (fun i ↦ resolvent_diag_mul_selfConsistent_eq_neg_one hA S hz i)
      hΛ_nn hΛ_small hr_nn hΛ_ge hr_le).1
  have hgen := norm_resolvent_diag_sub_m_sc_le_of_linear_stability hN hA hR S hS_nn hS_le
    (K := 800) (ε := c₃ / (N : ℝ)) hz hB hBη (by norm_num; exact hBη_ext) hGii hstab hdiag hoff
    hquad
  intro i
  refine (hgen i).trans (le_of_eq ?_)
  dsimp only [m]
  ring

end DeterministicSchur

/-! ### 3. Deterministic vertical step-down bootstrap -/

section VerticalBootstrap

/-- Top imaginary height `η_max(c₁, c₂) = max 4000 (120 (1 + 4 c₂ / c₁))` where
`2 / η_max ≤ Λ₀ / 2` holds deterministically. -/
noncomputable def localLawEtaMax (c₁ c₂ : ℝ) : ℝ := max 4000 (120 * (1 + 4 * c₂ / c₁))

/-- Definitional expansion of `ProbabilityTheory.localLawEtaMax`. -/
theorem localLawEtaMax_def (c₁ c₂ : ℝ) :
    localLawEtaMax c₁ c₂ = max 4000 (120 * (1 + 4 * c₂ / c₁)) := rfl

/-- Stability radius cap `Λ₀(c₁, c₂) = min (1 / 1000) ((28 (1 + 4 c₂ / c₁))⁻¹)`. -/
noncomputable def localLawLambdaCap (c₁ c₂ : ℝ) : ℝ :=
  min (1 / 1000) ((28 * (1 + 4 * c₂ / c₁))⁻¹)

/-- Definitional expansion of `ProbabilityTheory.localLawLambdaCap`. -/
theorem localLawLambdaCap_def (c₁ c₂ : ℝ) :
    localLawLambdaCap c₁ c₂ = min (1 / 1000) ((28 * (1 + 4 * c₂ / c₁))⁻¹) := rfl

/-- Constant multiplying `(N B) / √(N η)` in the weak Schur error bound. -/
noncomputable def localLawErrorConst (c₁ c₂ : ℝ) : ℝ :=
  Real.sqrt (localLawEtaMax c₁ c₂) + 2 + 8 * c₂ + 2 * c₂ * localLawEtaMax c₁ c₂

/-- Definitional expansion of `ProbabilityTheory.localLawErrorConst`. -/
theorem localLawErrorConst_def (c₁ c₂ : ℝ) :
    localLawErrorConst c₁ c₂ =
      Real.sqrt (localLawEtaMax c₁ c₂) + 2 + 8 * c₂ + 2 * c₂ * localLawEtaMax c₁ c₂ := rfl

/-- Constant multiplying `(N B) / √(N η)` in the centered diagonal bound `U`. -/
noncomputable def localLawDiagConst (c₁ c₂ c₃ : ℝ) : ℝ :=
  20 * (1 + 4 * c₂ / c₁) * c₃ * localLawEtaMax c₁ c₂ +
    8 * (1 + 4 * c₂ / c₁) * localLawErrorConst c₁ c₂

/-- Definitional expansion of `ProbabilityTheory.localLawDiagConst`. -/
theorem localLawDiagConst_def (c₁ c₂ c₃ : ℝ) :
    localLawDiagConst c₁ c₂ c₃ =
      20 * (1 + 4 * c₂ / c₁) * c₃ * localLawEtaMax c₁ c₂ +
        8 * (1 + 4 * c₂ / c₁) * localLawErrorConst c₁ c₂ := rfl

/-- Constant multiplying `(N B) / √(N η)` in the semicircle quadratic residual bound. -/
noncomputable def localLawResConst (c₁ c₂ c₃ : ℝ) : ℝ :=
  3 * localLawErrorConst c₁ c₂ + 6 * c₃ * localLawEtaMax c₁ c₂ + 2 * localLawDiagConst c₁ c₂ c₃

/-- Definitional expansion of `ProbabilityTheory.localLawResConst`. -/
theorem localLawResConst_def (c₁ c₂ c₃ : ℝ) :
    localLawResConst c₁ c₂ c₃ =
      3 * localLawErrorConst c₁ c₂ + 6 * c₃ * localLawEtaMax c₁ c₂ +
        2 * localLawDiagConst c₁ c₂ c₃ := rfl

/-- Coarse top-height inequality `2 / η_max ≤ Λ₀ / 2`. -/
theorem two_div_localLawEtaMax_le_half_cap {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    2 / localLawEtaMax c₁ c₂ ≤ localLawLambdaCap c₁ c₂ / 2 := by
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  set Cperp := 1 + 4 * c₂ / c₁
  have hCperp : 1 ≤ Cperp := by
    have : 0 ≤ 4 * c₂ / c₁ := by positivity
    linarith
  have hη1 : (4000 : ℝ) ≤ localLawEtaMax c₁ c₂ := le_max_left _ _
  have hη2 : 120 * Cperp ≤ localLawEtaMax c₁ c₂ := le_max_right _ _
  have hη_pos : 0 < localLawEtaMax c₁ c₂ := by linarith
  rw [localLawLambdaCap_def, le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_min_iff]
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hη_pos]; linarith
  · rw [div_mul_eq_mul_div, le_inv_comm₀ (by positivity) (by positivity), inv_div,
      le_div_iff₀ (by norm_num : (0 : ℝ) < 2 * 2)]
    linarith

/-- Vertical weak-law radius `R(η) = √(C_res · (N B) / √(N η))`. -/
noncomputable def weakLocalLawRadius (c₁ c₂ c₃ : ℝ) (N : ℕ) (B η : ℝ) : ℝ :=
  Real.sqrt (localLawResConst c₁ c₂ c₃ * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * η))

/-- Definitional expansion of `ProbabilityTheory.weakLocalLawRadius`. -/
theorem weakLocalLawRadius_def (c₁ c₂ c₃ : ℝ) (N : ℕ) (B η : ℝ) :
    weakLocalLawRadius c₁ c₂ c₃ N B η =
      Real.sqrt (localLawResConst c₁ c₂ c₃ * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * η)) := rfl

/-- At `B = 0`, the weak local law radius vanishes. -/
@[simp] theorem weakLocalLawRadius_zero (c₁ c₂ c₃ : ℝ) (N : ℕ) (η : ℝ) :
    weakLocalLawRadius c₁ c₂ c₃ N 0 η = 0 := by
  simp [weakLocalLawRadius_def]

/-- `weakLocalLawRadius` is antitone in `η > 0`. -/
theorem weakLocalLawRadius_antitone {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    {N : ℕ} (hN : 1 ≤ N) {B η₁ η₂ : ℝ} (hB : 0 ≤ B) (hη₁ : 0 < η₁) (hle : η₁ ≤ η₂) :
    weakLocalLawRadius c₁ c₂ c₃ N B η₂ ≤ weakLocalLawRadius c₁ c₂ c₃ N B η₁ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  have hCres_nn : 0 ≤ localLawResConst c₁ c₂ c₃ := by
    rw [localLawResConst_def, localLawDiagConst_def, localLawErrorConst_def, localLawEtaMax_def]
    positivity
  rw [weakLocalLawRadius_def, weakLocalLawRadius_def]
  exact Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (mul_pos hN_pos hη₁))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle hN_pos.le)))

private lemma norm_sub_m_sc_le_five_mul {z w : ℂ} (hz : 0 < z.im) {R : ℝ} (hR : 0 ≤ R)
    (hmin : min ‖w - resolventTransform (semicircleReal 0 1) z‖
        ‖w - semicircleUnstableRoot 0 1 z‖ ≤ R)
    (hcase2 : 4 * R < ‖semicircleStabilityDenom 0 1 z‖ →
      ‖w - resolventTransform (semicircleReal 0 1) z‖ ≤ R) :
    ‖w - resolventTransform (semicircleReal 0 1) z‖ ≤ 5 * R := by
  by_cases hD : 4 * R < ‖semicircleStabilityDenom 0 1 z‖
  · linarith [hcase2 hD]
  · push Not at hD
    rcases min_le_iff.mp hmin with h1 | h2
    · linarith
    · have hdiff := resolventTransform_sub_unstableRoot_eq_denom hz
      have hrew : w - resolventTransform (semicircleReal 0 1) z =
          (w - semicircleUnstableRoot 0 1 z) -
            (resolventTransform (semicircleReal 0 1) z - semicircleUnstableRoot 0 1 z) := by ring
      have htri : ‖w - resolventTransform (semicircleReal 0 1) z‖ ≤
          ‖w - semicircleUnstableRoot 0 1 z‖ + ‖semicircleStabilityDenom 0 1 z‖ := by
        rw [hrew, hdiff]; exact norm_sub_le _ _
      linarith

private lemma vertical_single_point_schur {N : ℕ} (hN : 1 ≤ N) {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hR : ∀ a b, (A a b).im = 0)
    (S : Fin N → Fin N → ℝ) {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hN_ge : 2 * c₃ / c₁ + 4 ≤ (N : ℝ)) (hc₃_le : c₃ ≤ (N : ℝ))
    (hsym : ∀ i j, S i j = S j i) (hS_nn : ∀ i j, 0 ≤ S i j)
    (hS_lo : ∀ i j, i ≠ j → c₁ / (N : ℝ) ≤ S i j) (hS_le : ∀ i j, S i j ≤ c₂ / (N : ℝ))
    (hrow : ∀ i, |∑ j : Fin N, S i j - 1| ≤ c₃ / (N : ℝ))
    {η_min B : ℝ} {z : ℂ} (hη_pos : 0 < η_min) (hη_ge : η_min ≤ z.im)
    (hη_le : z.im ≤ localLawEtaMax c₁ c₂)
    (hNB : 1 ≤ (N : ℝ) * B) (hBη : 4 * B ≤ η_min)
    (hU_small : localLawDiagConst c₁ c₂ c₃ * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * η_min) ≤
      localLawLambdaCap c₁ c₂ / 4)
    (hcap : ∀ i : Fin N,
      ‖(A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
        localLawLambdaCap c₁ c₂)
    (hdiag : ∀ i : Fin N, ‖A i i‖ ≤ Real.sqrt B)
    (hoff : ∀ i : Fin N, ∀ j : {a : Fin N // a ≠ i},
      ‖∑ a : {a : Fin N // a ≠ i},
          (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j a *
            A a.val i‖ ≤
        Real.sqrt B * Real.sqrt
          (((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j).im /
            z.im))
    (hquad : ∀ i : Fin N,
      ‖star (fun a : {a // a ≠ i} ↦ A a.val i) ⬝ᵥ
            ((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) *ᵥ
              fun a : {a // a ≠ i} ↦ A a.val i) -
          ∑ j : {a // a ≠ i}, (S i j.val : ℂ) *
            (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j‖ ≤
        B * Real.sqrt
          (((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹).trace).im /
            z.im)) :
    let mN : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i
    (∀ i : Fin N, ‖(A - z • 1)⁻¹ i i - mN‖ ≤
      localLawDiagConst c₁ c₂ c₃ * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im)) ∧
    min ‖mN - resolventTransform (semicircleReal 0 1) z‖
        ‖mN - semicircleUnstableRoot 0 1 z‖ ≤
      weakLocalLawRadius c₁ c₂ c₃ N B z.im := by
  intro mN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  have hz_pos : 0 < z.im := lt_of_lt_of_le hη_pos hη_ge
  set Cperp := 1 + 4 * c₂ / c₁
  set η_max := localLawEtaMax c₁ c₂
  set Λ₀ := localLawLambdaCap c₁ c₂
  set M₀ := localLawErrorConst c₁ c₂
  set C_U := localLawDiagConst c₁ c₂ c₃
  set C_res := localLawResConst c₁ c₂ c₃
  have hCperp_ge : 1 ≤ Cperp := by
    have : 0 ≤ 4 * c₂ / c₁ := by positivity
    linarith
  have hηmax_ge : 4000 ≤ η_max := le_max_left _ _
  have hΛ₀_le1000 : Λ₀ ≤ 1 / 1000 := min_le_left _ _
  have hΛ₀_le28 : Λ₀ ≤ (28 * Cperp)⁻¹ := min_le_right _ _
  have hM₀_nn : 0 ≤ M₀ := by simp only [M₀, localLawErrorConst_def]; positivity
  have hCU_ge_M₀ : M₀ ≤ C_U := by
    have h1 : 0 ≤ 20 * Cperp * c₃ * η_max := by positivity
    simp only [C_U, localLawDiagConst_def]
    nlinarith
  have hCU_nn : 0 ≤ C_U := hM₀_nn.trans hCU_ge_M₀
  have hNη_ge : 1 ≤ (N : ℝ) * z.im := by
    have : 4 * ((N : ℝ) * B) ≤ (N : ℝ) * z.im := by nlinarith
    linarith
  have hsqrt_ge : Real.sqrt ((N : ℝ) * η_min) ≤ Real.sqrt ((N : ℝ) * z.im) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hη_ge hN_pos.le)
  have hsqrt_pos : 0 < Real.sqrt ((N : ℝ) * z.im) := Real.sqrt_pos.mpr (by positivity)
  set ρ : ℝ := M₀ * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im)
  have hr (i : Fin N) : ‖wignerSchurError A S z i‖ ≤ ρ := by
    have h := norm_wignerSchurError_le_weak hN hA hR S hS_nn hS_le hz_pos hη_le hNB
      (hBη.trans hη_ge) i (fun j ↦ (hcap j).trans hΛ₀_le1000) (hdiag i) (hoff i) (hquad i)
    simpa only [ρ, M₀, localLawErrorConst_def, η_max] using h
  have hint := selfConsistent_interior_stability hN hc₁ hc₂ hc₃ hN_ge hc₃_le hz_pos S hsym hS_nn
    hS_lo hS_le hrow (fun i ↦ (A - z • 1)⁻¹ i i) (wignerSchurError A S z)
    (fun i ↦ resolvent_diag_mul_selfConsistent_eq_neg_one hA S hz_pos i)
    (by positivity : 0 ≤ ρ) (fun i ↦ (hcap i).trans hΛ₀_le28) hr
  set U : ℝ := 20 * Cperp * (c₃ / (N : ℝ)) + 8 * Cperp * ρ
  have hc3_div : c₃ / (N : ℝ) ≤ c₃ * η_max * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im) := by
    have hsq : Real.sqrt ((N : ℝ) * z.im) ≤ (N : ℝ) * z.im := by
      have h1 : Real.sqrt ((N : ℝ) * z.im) ^ 2 = (N : ℝ) * z.im := Real.sq_sqrt (by positivity)
      have h2 : 1 ≤ Real.sqrt ((N : ℝ) * z.im) := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hNη_ge
      nlinarith
    calc c₃ / (N : ℝ) = c₃ * z.im / ((N : ℝ) * z.im) := by field_simp [hN_pos.ne', hz_pos.ne']
      _ ≤ c₃ * η_max * ((N : ℝ) * B) / ((N : ℝ) * z.im) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          calc c₃ * z.im ≤ c₃ * η_max := by nlinarith
            _ ≤ c₃ * η_max * ((N : ℝ) * B) := le_mul_of_one_le_right (by positivity) hNB
      _ ≤ c₃ * η_max * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im) :=
          div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsq
  have hU_le : U ≤ C_U * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im) := by
    have h1 : 20 * Cperp * (c₃ / (N : ℝ)) ≤
        20 * Cperp * (c₃ * η_max * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im)) :=
      mul_le_mul_of_nonneg_left hc3_div (by positivity)
    have hring : 20 * Cperp * (c₃ * η_max * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im)) +
        8 * Cperp * ρ = C_U * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im) := by
      simp only [C_U, localLawDiagConst_def, ρ, Cperp, η_max, M₀]; ring
    simp only [U]; linarith
  have hmono_CU : C_U * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im) ≤
      C_U * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * η_min) :=
    div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity)) hsqrt_ge
  have hU_le1 : U ≤ 1 := by linarith
  have havg_r : ‖(N : ℂ)⁻¹ * ∑ i : Fin N, wignerSchurError A S z i‖ ≤ ρ := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, wignerSchurError A S z i‖
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖wignerSchurError A S z i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, ρ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hr i) (by positivity)
      _ = ρ := by simp [inv_mul_cancel_left₀ hN_pos.ne']
  have hres_le : ‖semicircleResidual 0 1 z mN‖ ≤
      C_res * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im) := by
    have hU_nn : 0 ≤ U := by positivity
    have hρU : ρ * U ≤ ρ := mul_le_of_le_one_right (by positivity) hU_le1
    have hU2 : U ^ 2 ≤ U := by nlinarith
    have h2 : ‖semicircleResidual 0 1 z mN‖ ≤
        2 * ‖(N : ℂ)⁻¹ * ∑ i : Fin N, wignerSchurError A S z i‖ +
          ρ * U + 6 * (c₃ / (N : ℝ)) + 2 * U ^ 2 := hint.2
    have hstep : 3 * ρ + 6 * (c₃ * η_max * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im)) +
        2 * (C_U * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im)) =
        C_res * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * z.im) := by
      simp only [C_res, localLawResConst_def, ρ, M₀, η_max, C_U]; ring
    linarith
  refine ⟨fun i ↦ (hint.1 i).trans hU_le, ?_⟩
  have hmin := min_norm_sub_semicircleReal_roots_le_sqrt (a := 0) (v := 1) zero_lt_one hz_pos mN
  simp only [NNReal.coe_one, div_one] at hmin
  exact hmin.trans (Real.sqrt_le_sqrt hres_le)

/-- **Deterministic vertical step-down weak local semicircle law**:
given a real symmetric matrix `A` satisfying the self-normalized Schur bounds at vertical grid
points `z_k = E + i · max η_min (η_max - k Δ)` (`k = 0, ..., M`), induction down from `η_max`
yields `‖m_N(z_k) - m_sc(z_k)‖ ≤ 5 R(η_k)` and
`‖G_{ii}(z_k) - m_sc(z_k)‖ ≤ C_U (N B) / √(N η_k) + 5 R(η_k)` uniformly for all `k ≤ M`. -/
theorem vertical_weak_local_law {N : ℕ} (hN : 1 ≤ N) {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hR : ∀ a b, (A a b).im = 0)
    (S : Fin N → Fin N → ℝ) {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hN_ge : 2 * c₃ / c₁ + 4 ≤ (N : ℝ)) (hc₃_le : c₃ ≤ (N : ℝ))
    (hsym : ∀ i j, S i j = S j i) (hS_nn : ∀ i j, 0 ≤ S i j)
    (hS_lo : ∀ i j, i ≠ j → c₁ / (N : ℝ) ≤ S i j) (hS_le : ∀ i j, S i j ≤ c₂ / (N : ℝ))
    (hrow : ∀ i, |∑ j : Fin N, S i j - 1| ≤ c₃ / (N : ℝ))
    (E η_min Δ B : ℝ) (hη_pos : 0 < η_min) (hη_le : η_min ≤ localLawEtaMax c₁ c₂)
    (hΔ_nn : 0 ≤ Δ) (hNB : 1 ≤ (N : ℝ) * B) (hBη : 4 * B ≤ η_min)
    (hU_small : localLawDiagConst c₁ c₂ c₃ * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * η_min) ≤
      localLawLambdaCap c₁ c₂ / 4)
    (hR_small : 5 * weakLocalLawRadius c₁ c₂ c₃ N B η_min ≤ localLawLambdaCap c₁ c₂ / 4)
    (hΔ_cap : 2 * Δ / η_min ^ 2 ≤ localLawLambdaCap c₁ c₂ / 2)
    (hΔ_rad : 2 * Δ / η_min ^ 2 ≤ weakLocalLawRadius c₁ c₂ c₃ N B (localLawEtaMax c₁ c₂))
    (M : ℕ)
    (hdiag : ∀ i : Fin N, ‖A i i‖ ≤ Real.sqrt B)
    (hoff : ∀ k ≤ M,
      let z := (E : ℂ) + ((max η_min (localLawEtaMax c₁ c₂ - (k : ℝ) * Δ) : ℝ) : ℂ) * I
      ∀ i : Fin N, ∀ j : {a : Fin N // a ≠ i},
        ‖∑ a : {a : Fin N // a ≠ i},
            (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j a *
              A a.val i‖ ≤
          Real.sqrt B * Real.sqrt
            (((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j).im /
              z.im))
    (hquad : ∀ k ≤ M,
      let z := (E : ℂ) + ((max η_min (localLawEtaMax c₁ c₂ - (k : ℝ) * Δ) : ℝ) : ℂ) * I
      ∀ i : Fin N,
        ‖star (fun a : {a // a ≠ i} ↦ A a.val i) ⬝ᵥ
              ((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) *ᵥ
                fun a : {a // a ≠ i} ↦ A a.val i) -
            ∑ j : {a // a ≠ i}, (S i j.val : ℂ) *
              (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j‖ ≤
          B * Real.sqrt
            (((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹).trace).im /
              z.im)) :
    ∀ k ≤ M,
      let η := max η_min (localLawEtaMax c₁ c₂ - (k : ℝ) * Δ)
      let z := (E : ℂ) + (η : ℂ) * I
      let mN : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i
      let R := weakLocalLawRadius c₁ c₂ c₃ N B η
      (∀ i : Fin N, ‖(A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
        localLawDiagConst c₁ c₂ c₃ * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * η) + 5 * R) ∧
      ‖mN - resolventTransform (semicircleReal 0 1) z‖ ≤ 5 * R ∧
      (4 * R < ‖semicircleStabilityDenom 0 1 z‖ →
        ‖mN - resolventTransform (semicircleReal 0 1) z‖ ≤ R) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  set η_max := localLawEtaMax c₁ c₂
  set Λ₀ := localLawLambdaCap c₁ c₂
  set C_U := localLawDiagConst c₁ c₂ c₃
  have hηmax_ge : 4000 ≤ η_max := le_max_left _ _
  have hΛ₀_pos : 0 < Λ₀ := lt_min (by norm_num) (by positivity)
  have hB : 0 ≤ B := by
    have : 0 < (N : ℝ) * B := lt_of_lt_of_le zero_lt_one hNB
    exact (mul_pos_iff.mp this).elim (fun h ↦ h.2.le) (fun h ↦ by linarith)
  have hCU_nn : 0 ≤ C_U := by
    simp only [C_U, localLawDiagConst_def, localLawErrorConst_def, localLawEtaMax_def]; positivity
  let ηG : ℕ → ℝ := fun k ↦ max η_min (η_max - (k : ℝ) * Δ)
  let zG : ℕ → ℂ := fun k ↦ (E : ℂ) + (ηG k : ℂ) * I
  let mNG : ℕ → ℂ := fun k ↦ (N : ℂ)⁻¹ * ∑ i : Fin N, (A - zG k • 1)⁻¹ i i
  let RG : ℕ → ℝ := fun k ↦ weakLocalLawRadius c₁ c₂ c₃ N B (ηG k)
  have hηG_ge (k : ℕ) : η_min ≤ ηG k := le_max_left _ _
  have hηG_pos (k : ℕ) : 0 < ηG k := lt_of_lt_of_le hη_pos (hηG_ge k)
  have hηG_le (k : ℕ) : ηG k ≤ η_max := max_le hη_le (by nlinarith)
  have hzG_im (k : ℕ) : (zG k).im = ηG k := by simp [zG]
  have hηG_anti (k : ℕ) : ηG (k + 1) ≤ ηG k := by
    refine max_le (le_max_left _ _) ((sub_le_sub_left ?_ _).trans (le_max_right _ _))
    push_cast; nlinarith
  have hηG_step (k : ℕ) : ηG k - ηG (k + 1) ≤ Δ := by
    have h1 : ηG k ≤ ηG (k + 1) + Δ := by
      refine max_le ?_ ?_
      · linarith [le_max_left η_min (η_max - ((k + 1 : ℕ) : ℝ) * Δ)]
      · have h2 : η_max - ((k + 1 : ℕ) : ℝ) * Δ ≤ ηG (k + 1) := le_max_right _ _
        have h3 : η_max - (k : ℝ) * Δ = (η_max - ((k + 1 : ℕ) : ℝ) * Δ) + Δ := by push_cast; ring
        linarith
    linarith
  intro k
  induction k with
  | zero =>
    intro hk
    have hη0 : ηG 0 = η_max := by simp [ηG, max_eq_right hη_le]
    have hz0_pos : 0 < (zG 0).im := by rw [hzG_im, hη0]; linarith
    have hcap0 (i : Fin N) :
        ‖(A - zG 0 • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) (zG 0)‖ ≤ Λ₀ := by
      have h1 := norm_resolvent_diag_sub_m_sc_le_two_div_im hA hz0_pos i
      rw [hzG_im, hη0] at h1
      have h2 := two_div_localLawEtaMax_le_half_cap hc₁ hc₂
      linarith
    obtain ⟨hdiag0, hmin0⟩ := vertical_single_point_schur hN hA hR S hc₁ hc₂ hc₃ hN_ge hc₃_le
      hsym hS_nn hS_lo hS_le hrow hη_pos (by rw [hzG_im]; exact hηG_ge 0)
      (by rw [hzG_im]; exact hηG_le 0) hNB hBη hU_small hcap0 hdiag (hoff 0 hk) (hquad 0 hk)
    rw [hzG_im] at hdiag0 hmin0
    have hcase0 : 4 * RG 0 < ‖semicircleStabilityDenom 0 1 (zG 0)‖ →
        ‖mNG 0 - resolventTransform (semicircleReal 0 1) (zG 0)‖ ≤ RG 0 := by
      intro hD0
      rcases min_le_iff.mp hmin0 with h1 | h2
      · exact h1
      · exfalso
        have hmN0 : ‖mNG 0 - resolventTransform (semicircleReal 0 1) (zG 0)‖ ≤ 2 / η_max := by
          refine norm_resolvent_avg_sub_m_sc_le_of_diag hN fun i ↦ ?_
          have := norm_resolvent_diag_sub_m_sc_le_two_div_im hA hz0_pos i
          rwa [hzG_im, hη0] at this
        have h2div : 2 / η_max ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        have hD_ge : 4000 ≤ ‖semicircleStabilityDenom 0 1 (zG 0)‖ := by
          have h1 := two_mul_im_add_im_le_norm_semicircleStabilityDenom (zG 0)
          have hm_im : 0 < (resolventTransform (semicircleReal 0 1) (zG 0)).im :=
            im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz0_pos
          rw [hzG_im, hη0] at h1; linarith
        have hdiff := resolventTransform_sub_unstableRoot_eq_denom hz0_pos
        have htri : ‖semicircleStabilityDenom 0 1 (zG 0)‖ ≤
            ‖mNG 0 - resolventTransform (semicircleReal 0 1) (zG 0)‖ +
              ‖mNG 0 - semicircleUnstableRoot 0 1 (zG 0)‖ := by
          rw [← hdiff]
          have hrew : resolventTransform (semicircleReal 0 1) (zG 0) -
                semicircleUnstableRoot 0 1 (zG 0) =
              (mNG 0 - semicircleUnstableRoot 0 1 (zG 0)) -
                (mNG 0 - resolventTransform (semicircleReal 0 1) (zG 0)) := by ring
          rw [hrew]; linarith [norm_sub_le (mNG 0 - semicircleUnstableRoot 0 1 (zG 0))
            (mNG 0 - resolventTransform (semicircleReal 0 1) (zG 0))]
        linarith
    have havg0 := norm_sub_m_sc_le_five_mul hz0_pos (Real.sqrt_nonneg _) hmin0 hcase0
    refine ⟨fun i ↦ ?_, havg0, hcase0⟩
    have hrew : (A - zG 0 • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) (zG 0) =
        ((A - zG 0 • 1)⁻¹ i i - mNG 0) +
          (mNG 0 - resolventTransform (semicircleReal 0 1) (zG 0)) := by ring
    rw [hrew]; exact (norm_add_le _ _).trans (add_le_add (hdiag0 i) havg0)
  | succ k ih =>
    intro hk1
    have hk : k ≤ M := Nat.le_of_succ_le hk1
    obtain ⟨ih_diag, _, ih_case⟩ := ih hk
    have hzk_pos : 0 < (zG k).im := by rw [hzG_im]; exact hηG_pos k
    have hzk1_pos : 0 < (zG (k + 1)).im := by rw [hzG_im]; exact hηG_pos (k + 1)
    have hdist_z : ‖zG (k + 1) - zG k‖ ≤ Δ := by
      have h1 : zG (k + 1) - zG k = ((ηG (k + 1) - ηG k : ℝ) : ℂ) * I := by
        simp only [zG, ofReal_sub]; ring
      rw [h1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hηG_anti k))]
      exact hηG_step k
    have hprod_ge : η_min ^ 2 ≤ (zG (k + 1)).im * (zG k).im := by
      rw [hzG_im, hzG_im, sq]
      exact mul_le_mul (hηG_ge (k + 1)) (hηG_ge k) hη_pos.le (hηG_pos (k + 1)).le
    have hlip_div : ‖zG (k + 1) - zG k‖ / ((zG (k + 1)).im * (zG k).im) ≤ Δ / η_min ^ 2 :=
      div_le_div₀ hΔ_nn hdist_z (sq_pos_of_pos hη_pos) hprod_ge
    have hcap1 (i : Fin N) :
        ‖(A - zG (k + 1) • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) (zG (k + 1))‖ ≤
          Λ₀ := by
      have hUk_le : C_U * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * ηG k) ≤ Λ₀ / 4 := by
        have hmono : C_U * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * ηG k) ≤
            C_U * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * η_min) :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
            (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hηG_ge k) hN_pos.le))
        exact hmono.trans hU_small
      have hRk_le : 5 * RG k ≤ Λ₀ / 4 := by
        have hanti := weakLocalLawRadius_antitone hc₁ hc₂ hc₃ hN hB hη_pos (hηG_ge k)
        linarith
      have hstepG := (bgg_norm_res_apply_sub_le hA hzk1_pos hzk_pos i i).trans hlip_div
      have hstepM :=
        (norm_resolventTransform_sub_le_of_im_pos (μ := semicircleReal 0 1)
          hzk1_pos hzk_pos).trans hlip_div
      have hrew : (A - zG (k + 1) • 1)⁻¹ i i -
            resolventTransform (semicircleReal 0 1) (zG (k + 1)) =
          ((A - zG (k + 1) • 1)⁻¹ i i - (A - zG k • 1)⁻¹ i i) +
            ((A - zG k • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) (zG k)) -
            (resolventTransform (semicircleReal 0 1) (zG (k + 1)) -
              resolventTransform (semicircleReal 0 1) (zG k)) := by ring
      have hih_i : ‖(A - zG k • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) (zG k)‖ ≤
          C_U * ((N : ℝ) * B) / Real.sqrt ((N : ℝ) * ηG k) + 5 * RG k := ih_diag i
      have htwo_div : 2 * (Δ / η_min ^ 2) = 2 * Δ / η_min ^ 2 := by ring
      rw [hrew]
      exact ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
    obtain ⟨hdiag1, hmin1⟩ := vertical_single_point_schur hN hA hR S hc₁ hc₂ hc₃ hN_ge hc₃_le
      hsym hS_nn hS_lo hS_le hrow hη_pos (by rw [hzG_im]; exact hηG_ge (k + 1))
      (by rw [hzG_im]; exact hηG_le (k + 1)) hNB hBη hU_small hcap1 hdiag
      (hoff (k + 1) hk1) (hquad (k + 1) hk1)
    rw [hzG_im] at hdiag1 hmin1
    have hcase1 : 4 * RG (k + 1) < ‖semicircleStabilityDenom 0 1 (zG (k + 1))‖ →
        ‖mNG (k + 1) - resolventTransform (semicircleReal 0 1) (zG (k + 1))‖ ≤ RG (k + 1) := by
      intro hD1
      rcases min_le_iff.mp hmin1 with h1 | h2
      · exact h1
      · exfalso
        have h2' : ‖mNG (k + 1) - semicircleUnstableRoot 0 1 (zG (k + 1))‖ ≤ RG (k + 1) := h2
        have hD_mono : ‖semicircleStabilityDenom 0 1 (zG (k + 1))‖ ≤
            ‖semicircleStabilityDenom 0 1 (zG k)‖ :=
          (strictMonoOn_norm_semicircleStabilityDenom_vert E).monotoneOn
            (hηG_pos (k + 1)) (hηG_pos k) (hηG_anti k)
        have hR_mono : RG k ≤ RG (k + 1) :=
          weakLocalLawRadius_antitone hc₁ hc₂ hc₃ hN hB (hηG_pos (k + 1)) (hηG_anti k)
        have hR_ge_max : weakLocalLawRadius c₁ c₂ c₃ N B η_max ≤ RG (k + 1) :=
          weakLocalLawRadius_antitone hc₁ hc₂ hc₃ hN hB (hηG_pos (k + 1)) (hηG_le (k + 1))
        have hprev : ‖mNG k - resolventTransform (semicircleReal 0 1) (zG k)‖ ≤ RG k :=
          ih_case (by linarith)
        have hstepAvg : ‖mNG (k + 1) - mNG k‖ ≤ Δ / η_min ^ 2 :=
          (norm_resolvent_avg_sub_avg_le hN hA hzk1_pos hzk_pos).trans hlip_div
        have hstepM := (bgg_norm_resTrans_semi_sub_le hzk1_pos hzk_pos).trans
          hlip_div
        have hclose : ‖mNG (k + 1) - resolventTransform (semicircleReal 0 1) (zG (k + 1))‖ ≤
            2 * RG (k + 1) := by
          have hrew : mNG (k + 1) - resolventTransform (semicircleReal 0 1) (zG (k + 1)) =
              (mNG (k + 1) - mNG k) +
                (mNG k - resolventTransform (semicircleReal 0 1) (zG k)) -
                (resolventTransform (semicircleReal 0 1) (zG (k + 1)) -
                  resolventTransform (semicircleReal 0 1) (zG k)) := by ring
          have htwo_div : 2 * (Δ / η_min ^ 2) = 2 * Δ / η_min ^ 2 := by ring
          rw [hrew]
          exact ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
        have hdiff := resolventTransform_sub_unstableRoot_eq_denom hzk1_pos
        have htri : ‖semicircleStabilityDenom 0 1 (zG (k + 1))‖ ≤
            ‖mNG (k + 1) - resolventTransform (semicircleReal 0 1) (zG (k + 1))‖ +
              ‖mNG (k + 1) - semicircleUnstableRoot 0 1 (zG (k + 1))‖ := by
          rw [← hdiff]
          have hrew : resolventTransform (semicircleReal 0 1) (zG (k + 1)) -
                semicircleUnstableRoot 0 1 (zG (k + 1)) =
              (mNG (k + 1) - semicircleUnstableRoot 0 1 (zG (k + 1))) -
                (mNG (k + 1) - resolventTransform (semicircleReal 0 1) (zG (k + 1))) := by ring
          rw [hrew]; linarith [norm_sub_le (mNG (k + 1) - semicircleUnstableRoot 0 1 (zG (k + 1)))
            (mNG (k + 1) - resolventTransform (semicircleReal 0 1) (zG (k + 1)))]
        have hRG_nn : 0 ≤ RG (k + 1) := Real.sqrt_nonneg _
        linarith
    have havg1 := norm_sub_m_sc_le_five_mul hzk1_pos (Real.sqrt_nonneg _) hmin1 hcase1
    refine ⟨fun i ↦ ?_, havg1, hcase1⟩
    have hrew : (A - zG (k + 1) • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) (zG (k + 1)) =
        ((A - zG (k + 1) • 1)⁻¹ i i - mNG (k + 1)) +
          (mNG (k + 1) - resolventTransform (semicircleReal 0 1) (zG (k + 1))) := by ring
    rw [hrew]; exact (norm_add_le _ _).trans (add_le_add (hdiag1 i) havg1)

end VerticalBootstrap

end

end ProbabilityTheory
