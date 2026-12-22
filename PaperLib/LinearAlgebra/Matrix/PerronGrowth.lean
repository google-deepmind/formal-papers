module

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Exponential Power Growth and Communicating-Class Spectral Radius Characterization

This module extends the Perron–Frobenius theory of reducible nonnegative real square matrices
(`PaperLib.LinearAlgebra.Matrix.PerronReducible` and
`PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit`) with the general exponential bilinear power
growth rate via Gelfand's formula, self-communicating class existence under row positivity, and the
exact characterization of `Matrix.perronRoot` as the maximal Perron root over communicating classes
and over Rached–Alajaji–Campbell essential and inessential-reachable classes:

1. **Gelfand / Perron–Frobenius bilinear power growth**:
   `Matrix.tendsto_inv_mul_log_dotProduct_pow_mulVec`, proving that for any entrywise nonnegative
   `A : Matrix ι ι ℝ` on a nonempty finite type with `0 < A.perronRoot` and strictly positive
   vectors `s, v : ι → ℝ`, `(n : ℝ)⁻¹ * Real.log (s ⬝ᵥ (A ^ (n - 1) *ᵥ v))` converges to
   `Real.log A.perronRoot`.
2. **Row-positivity class existence and positivity**:
   `Matrix.exists_isCommunicatingClass_of_row_pos` and `Matrix.perronRoot_pos_of_row_pos`.
3. **Communicating-class spectral radius characterization**:
   `Matrix.selfCommMaxPerronRoot` and `Matrix.perronRoot_eq_selfCommMaxPerronRoot`, proving that
   `A.perronRoot` equals the supremum of `perronRoot (submatrixClass A J)` over all communicating
   classes `J` of `A`, for every entrywise nonnegative matrix `A`.
4. **Rached–Alajaji–Campbell (2001) essential / inessential class maximum**:
   `Matrix.IsInessentialClass`, `Matrix.inessentialReachMaxPerronRoot`,
   `Matrix.perronRoot_eq_max_selfComm_inessentialReach`, and the vector-`1` bilinear growth limit
   `Matrix.tendsto_inv_mul_log_dotProduct_pow_mulVec_one`.
5. **Concrete `Fin 2` witnesses**:
   non-vacuity and sharpness witnesses on `[[2, 1], [0, 3]]`, the nilpotent matrix
   `[[0, 1], [0, 0]]`, and the diagonal matrix `[[3, 0], [0, 2]]`.

## Main declarations

* `Matrix.tendsto_inv_mul_log_dotProduct_pow_mulVec`.
* `Matrix.exists_isCommunicatingClass_of_row_pos`, `Matrix.perronRoot_pos_of_row_pos`,
  `Matrix.nonempty_of_perronRoot_pos`,
  `Matrix.perronRoot_submatrixClass_singleton`.
* `Matrix.selfCommMaxPerronRoot`, `Matrix.perronRoot_submatrixClass_le_selfCommMaxPerronRoot`,
  `Matrix.selfCommMaxPerronRoot_le_perronRoot`, `Matrix.perronRoot_eq_selfCommMaxPerronRoot`,
  `Matrix.exists_isBasicClass_of_nonneg_of_perronRoot_pos`.
* `Matrix.IsInessentialClass`, `Matrix.inessentialReachMaxPerronRoot`,
  `Matrix.inessentialReachMaxPerronRoot_le_selfCommMaxPerronRoot`,
  `Matrix.perronRoot_eq_max_selfComm_inessentialReach`,
  `Matrix.tendsto_inv_mul_log_dotProduct_pow_mulVec_one`.
* `Fin 2` witnesses: `Matrix.perronRoot_fin_two_upper`,
  `Matrix.selfCommMaxPerronRoot_fin_two_upper`,
  `Matrix.inessentialReachMaxPerronRoot_fin_two_upper`,
  `Matrix.tendsto_inv_mul_log_fin_two_upper`,
  `Matrix.selfCommMaxPerronRoot_fin_two_nilpotent`,
  `Matrix.inessentialReachMaxPerronRoot_fin_two_nilpotent`,
  `Matrix.perronRoot_fin_two_diag_three_two`,
  `Matrix.selfCommMaxPerronRoot_fin_two_diag_three_two`,
  `Matrix.inessentialReachMaxPerronRoot_fin_two_diag_three_two`.

## References

* Ferenc Cole Thierrin, Fady Alajaji, Tamás Linder, *On the R\'{e}nyi Cross-Entropy*,
  arXiv:2206.14329 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix NNReal ENNReal Topology
open Filter

namespace Matrix

/-! ### 1. Helpers and Gelfand / Perron–Frobenius bilinear power growth -/

section BilinearGrowth

private lemma map_ofReal_pow_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (k : ℕ) :
    (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
  induction k with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [h]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp [Matrix.mul_apply]

private lemma linfty_opNorm_map_ofReal_eq_sup'_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
    ‖M.map Complex.ofReal‖ =
      Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ ∑ j : ι, M i j) := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  dsimp only
  rw [Matrix.linfty_opNorm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  have hcoe :
      ((Finset.univ.sup' Finset.univ_nonempty
        (fun i : ι ↦ ∑ j : ι, ‖(M.map Complex.ofReal) i j‖₊) : ℝ≥0) : ℝ) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : ι ↦ ((∑ j : ι, ‖(M.map Complex.ofReal) i j‖₊ : ℝ≥0) : ℝ)) := by
    simpa only [Function.comp_def] using
      Finset.apply_sup'_eq_sup'_comp
        (f := fun i : ι ↦ ∑ j : ι, ‖(M.map Complex.ofReal) i j‖₊)
        (g := ((↑) : ℝ≥0 → ℝ)) Finset.univ_nonempty (fun _ _ ↦ rfl)
  rw [hcoe]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  rw [NNReal.coe_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coe_nnNorm, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (hM i j)]

private lemma perronRoot_pow_le_linfty_opNorm_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℝ) (m : ℕ) :
    let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
    A.perronRoot ^ m ≤ ‖(A.map Complex.ofReal) ^ m‖ := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  dsimp only
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero, pow_zero, Matrix.linfty_opNorm_def (1 : Matrix ι ι ℂ),
      ← Finset.sup'_eq_sup Finset.univ_nonempty]
    have h1 : ∀ i ∈ (Finset.univ : Finset ι), ∑ j : ι, ‖(1 : Matrix ι ι ℂ) i j‖₊ = 1 := by
      intro i _
      simp [Matrix.one_apply, apply_ite nnNorm]
    have hsup : (Finset.univ.sup' Finset.univ_nonempty
        fun i : ι ↦ ∑ j : ι, ‖(1 : Matrix ι ι ℂ) i j‖₊) = 1 := by
      refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ (h1 i hi).le) ?_
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact (h1 i₀ (Finset.mem_univ i₀)).symm.le.trans
        (Finset.le_sup' (f := fun i : ι ↦ ∑ j : ι, ‖(1 : Matrix ι ι ℂ) i j‖₊)
          (Finset.mem_univ i₀))
    rw [hsup]
    exact le_rfl
  · rw [perronRoot_eq_gelfandRadius]
    exact gelfandRadius_pow_le_norm_pow (A.map Complex.ofReal) hm.ne'

private lemma dotProduct_pow_mulVec_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {s v : ι → ℝ}
    (hs : ∀ i, 0 < s i) (hv : ∀ i, 0 < v i) (m : ℕ) :
    let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
    let smin := Finset.univ.inf' Finset.univ_nonempty s
    let vmin := Finset.univ.inf' Finset.univ_nonempty v
    let smax := Finset.univ.sup' Finset.univ_nonempty s
    let vmax := Finset.univ.sup' Finset.univ_nonempty v
    smin * vmin * ‖(A.map Complex.ofReal) ^ m‖ ≤ s ⬝ᵥ (A ^ m *ᵥ v) ∧
      s ⬝ᵥ (A ^ m *ᵥ v) ≤ smax * vmax * (Fintype.card ι : ℝ) * ‖(A.map Complex.ofReal) ^ m‖ := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  dsimp only
  set smin := Finset.univ.inf' Finset.univ_nonempty s
  set vmin := Finset.univ.inf' Finset.univ_nonempty v
  set smax := Finset.univ.sup' Finset.univ_nonempty s
  set vmax := Finset.univ.sup' Finset.univ_nonempty v
  have hsmin_pos : 0 < smin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hs i
  have hvmin_pos : 0 < vmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hv i
  have hAm_nn : ∀ i j, 0 ≤ (A ^ m) i j := pow_apply_nonneg hA m
  have hnorm_eq : ‖(A.map Complex.ofReal) ^ m‖ =
      Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ ∑ j : ι, (A ^ m) i j) := by
    rw [map_ofReal_pow_eq, linfty_opNorm_map_ofReal_eq_sup'_of_nonneg hAm_nn]
  have hdot_eq : s ⬝ᵥ (A ^ m *ᵥ v) = ∑ i : ι, s i * ∑ j : ι, (A ^ m) i j * v j := by
    simp [dotProduct, mulVec]
  constructor
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : ι ↦ ∑ j : ι, (A ^ m) i j)
    have hrow_ge : smin * vmin * ∑ j : ι, (A ^ m) i₀ j ≤ s i₀ * ∑ j : ι, (A ^ m) i₀ j * v j := by
      rw [mul_assoc, Finset.mul_sum]
      refine mul_le_mul (Finset.inf'_le s (Finset.mem_univ i₀)) ?_
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg hvmin_pos.le (hAm_nn i₀ j)) (hs i₀).le
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [mul_comm ((A ^ m) i₀ j) (v j)]
      exact mul_le_mul_of_nonneg_right (Finset.inf'_le v (Finset.mem_univ j)) (hAm_nn i₀ j)
    have hsingle : s i₀ * ∑ j : ι, (A ^ m) i₀ j * v j ≤
        ∑ i : ι, s i * ∑ j : ι, (A ^ m) i j * v j :=
      Finset.single_le_sum
        (fun i _ ↦ mul_nonneg (hs i).le (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (hAm_nn i j) (hv j).le))
        (Finset.mem_univ i₀)
    calc smin * vmin * ‖(A.map Complex.ofReal) ^ m‖
        = smin * vmin * ∑ j : ι, (A ^ m) i₀ j := by rw [hnorm_eq, hi₀]
      _ ≤ s i₀ * ∑ j : ι, (A ^ m) i₀ j * v j := hrow_ge
      _ ≤ s ⬝ᵥ (A ^ m *ᵥ v) := hdot_eq ▸ hsingle
  · have hrow_le (i : ι) : ∑ j : ι, (A ^ m) i j ≤ ‖(A.map Complex.ofReal) ^ m‖ := by
      rw [hnorm_eq]
      exact Finset.le_sup' (f := fun r : ι ↦ ∑ j : ι, (A ^ m) r j) (Finset.mem_univ i)
    have hterm_le (i : ι) :
        s i * ∑ j : ι, (A ^ m) i j * v j ≤ smax * vmax * ‖(A.map Complex.ofReal) ^ m‖ := by
      have h1 : ∑ j : ι, (A ^ m) i j * v j ≤ vmax * ∑ j : ι, (A ^ m) i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [mul_comm vmax _]
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' v (Finset.mem_univ j)) (hAm_nn i j)
      have h2 : s i * ∑ j : ι, (A ^ m) i j * v j ≤ smax * (vmax * ∑ j : ι, (A ^ m) i j) :=
        mul_le_mul (Finset.le_sup' s (Finset.mem_univ i)) h1
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hAm_nn i j) (hv j).le)
          (hsmin_pos.le.trans (Finset.inf'_le s (Finset.mem_univ i)) |>.trans
            (Finset.le_sup' s (Finset.mem_univ i)))
      have hsmax_nn : 0 ≤ smax :=
        hsmin_pos.le.trans (Finset.inf'_le s (Finset.mem_univ i) |>.trans
          (Finset.le_sup' s (Finset.mem_univ i)))
      have hvmax_nn : 0 ≤ vmax :=
        hvmin_pos.le.trans (Finset.inf'_le v (Finset.mem_univ i) |>.trans
          (Finset.le_sup' v (Finset.mem_univ i)))
      calc s i * ∑ j : ι, (A ^ m) i j * v j
          ≤ smax * (vmax * ∑ j : ι, (A ^ m) i j) := h2
        _ = smax * vmax * ∑ j : ι, (A ^ m) i j := by ring
        _ ≤ smax * vmax * ‖(A.map Complex.ofReal) ^ m‖ :=
            mul_le_mul_of_nonneg_left (hrow_le i) (mul_nonneg hsmax_nn hvmax_nn)
    rw [hdot_eq]
    calc ∑ i : ι, s i * ∑ j : ι, (A ^ m) i j * v j
        ≤ ∑ _i : ι, smax * vmax * ‖(A.map Complex.ofReal) ^ m‖ :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = (Fintype.card ι : ℝ) * (smax * vmax * ‖(A.map Complex.ofReal) ^ m‖) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = smax * vmax * (Fintype.card ι : ℝ) * ‖(A.map Complex.ofReal) ^ m‖ := by ring

/-- **Gelfand / Perron–Frobenius bilinear power growth**: for an entrywise nonnegative matrix `A`
with strictly positive Perron root and strictly positive vectors `s` and `v`,
`n⁻¹ * log (s ⬝ᵥ (A ^ (n - 1) *ᵥ v))` converges to `log A.perronRoot` as `n → ∞`. -/
theorem tendsto_inv_mul_log_dotProduct_pow_mulVec
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hρ : 0 < A.perronRoot)
    {s v : ι → ℝ} (hs : ∀ i, 0 < s i) (hv : ∀ i, 0 < v i) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (s ⬝ᵥ (A ^ (n - 1) *ᵥ v)))
      atTop (𝓝 (Real.log A.perronRoot)) := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set smin := Finset.univ.inf' Finset.univ_nonempty s
  set vmin := Finset.univ.inf' Finset.univ_nonempty v
  set smax := Finset.univ.sup' Finset.univ_nonempty s
  set vmax := Finset.univ.sup' Finset.univ_nonempty v
  set c₁ : ℝ := smin * vmin
  set c₂ : ℝ := smax * vmax * (Fintype.card ι : ℝ)
  have hsmin_pos : 0 < smin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hs i
  have hvmin_pos : 0 < vmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hv i
  have hsmax_pos : 0 < smax := hsmin_pos.trans_le
    ((Finset.inf'_le s (Finset.mem_univ i₀)).trans (Finset.le_sup' s (Finset.mem_univ i₀)))
  have hvmax_pos : 0 < vmax := hvmin_pos.trans_le
    ((Finset.inf'_le v (Finset.mem_univ i₀)).trans (Finset.le_sup' v (Finset.mem_univ i₀)))
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc₁_pos : 0 < c₁ := mul_pos hsmin_pos hvmin_pos
  have hc₂_pos : 0 < c₂ := mul_pos (mul_pos hsmax_pos hvmax_pos) hcard_pos
  have hsub_atTop : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩
  have hnorm_rpow : Tendsto (fun n : ℕ ↦
      ‖(A.map Complex.ofReal) ^ (n - 1)‖ ^ ((n - 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 A.perronRoot) := by
    rw [perronRoot_eq_gelfandRadius]
    exact (tendsto_gelfandRadius (A.map Complex.ofReal)).comp hsub_atTop
  have hlog_rpow : Tendsto (fun n : ℕ ↦
      Real.log (‖(A.map Complex.ofReal) ^ (n - 1)‖ ^ ((n - 1 : ℕ) : ℝ)⁻¹))
      atTop (𝓝 (Real.log A.perronRoot)) :=
    (Real.continuousAt_log hρ.ne').tendsto.comp hnorm_rpow
  have hratio : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_inv_atTop_nhds_zero_nat
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub hn, Nat.cast_one, sub_div, div_self hn0, one_div]
  have hmid : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖(A.map Complex.ofReal) ^ (n - 1)‖)
      atTop (𝓝 (Real.log A.perronRoot)) := by
    have hmul := hratio.mul hlog_rpow
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hm_pos : 0 < n - 1 := by omega
    have hm0 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hN_pos : 0 < ‖(A.map Complex.ofReal) ^ (n - 1)‖ :=
      (pow_pos hρ (n - 1)).trans_le (perronRoot_pow_le_linfty_opNorm_pow A (n - 1))
    rw [Real.log_rpow hN_pos]
    field_simp [hm0]
  have hlow : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * Real.log c₁ + (n : ℝ)⁻¹ * Real.log ‖(A.map Complex.ofReal) ^ (n - 1)‖)
      atTop (𝓝 (Real.log A.perronRoot)) := by
    simpa [zero_add] using (tendsto_inv_atTop_nhds_zero_nat.mul_const (Real.log c₁)).add hmid
  have hhigh : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * Real.log c₂ + (n : ℝ)⁻¹ * Real.log ‖(A.map Complex.ofReal) ^ (n - 1)‖)
      atTop (𝓝 (Real.log A.perronRoot)) := by
    simpa [zero_add] using (tendsto_inv_atTop_nhds_zero_nat.mul_const (Real.log c₂)).add hmid
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_nonneg : 0 ≤ (n : ℝ)⁻¹ := by positivity
    have hN_pos : 0 < ‖(A.map Complex.ofReal) ^ (n - 1)‖ :=
      (pow_pos hρ (n - 1)).trans_le (perronRoot_pow_le_linfty_opNorm_pow A (n - 1))
    have hlo := (dotProduct_pow_mulVec_bounds hA hs hv (n - 1)).1
    have hprod_pos : 0 < c₁ * ‖(A.map Complex.ofReal) ^ (n - 1)‖ := mul_pos hc₁_pos hN_pos
    rw [← mul_add, ← Real.log_mul hc₁_pos.ne' hN_pos.ne']
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hprod_pos hlo) hn_nonneg
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_nonneg : 0 ≤ (n : ℝ)⁻¹ := by positivity
    have hN_pos : 0 < ‖(A.map Complex.ofReal) ^ (n - 1)‖ :=
      (pow_pos hρ (n - 1)).trans_le (perronRoot_pow_le_linfty_opNorm_pow A (n - 1))
    have ⟨hlo, hhi⟩ := dotProduct_pow_mulVec_bounds hA hs hv (n - 1)
    have hdot_pos : 0 < s ⬝ᵥ (A ^ (n - 1) *ᵥ v) :=
      (mul_pos hc₁_pos hN_pos).trans_le hlo
    rw [← mul_add, ← Real.log_mul hc₂_pos.ne' hN_pos.ne']
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hdot_pos hhi) hn_nonneg

end BilinearGrowth

/-! ### 2. Self-communicating class existence and spectral radius positivity -/

section RowPosExistence

private lemma hasAccess_iterate_of_row_pos {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {A : Matrix ι ι R} (hA : ∀ i j, 0 ≤ A i j) {f : ι → ι} (hf : ∀ i, 0 < A i (f i)) :
    ∀ m : ℕ, 1 ≤ m → ∀ x : ι, HasAccess A x (f^[m] x)
  | 0, hm, _ => by omega
  | 1, _, x => by simpa using hasAccess_of_pos (hf x)
  | m + 2, _, x => by
    rw [Function.iterate_succ_apply']
    exact (hasAccess_iterate_of_row_pos hA hf (m + 1) (by omega) x).trans hA
      (hasAccess_of_pos (hf (f^[m + 1] x)))

/-- If `A` is entrywise nonnegative on a nonempty finite index type and every row contains a
strictly positive entry, then `A` has at least one communicating class. -/
theorem exists_isCommunicatingClass_of_row_pos {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {A : Matrix ι ι R} (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∃ j, 0 < A i j) :
    ∃ J : Set ι, IsCommunicatingClass A J := by
  choose f hf using hrow
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ f^[k] i₀)
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm heq.symm (by omega)
  set x : ι := f^[a] i₀
  have hfix : f^[b - a] x = x := by
    dsimp only [x]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact heq.symm
  have hxx : HasAccess A x x := by
    nth_rw 2 [← hfix]
    exact hasAccess_iterate_of_row_pos hA hf (b - a) (by omega) x
  exact ⟨communicatingClass A x, isCommunicatingClass_communicatingClass hA hxx⟩

/-- If `A` is entrywise nonnegative on a nonempty finite index type and every row contains a
strictly positive entry, then `0 < A.perronRoot`. -/
theorem perronRoot_pos_of_row_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∃ j, 0 < A i j) :
    0 < A.perronRoot := by
  set c : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : ι ↦ ∑ j : ι, A i j)
  have hc_pos : 0 < c := by
    refine (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ?_
    obtain ⟨j, hj⟩ := hrow i
    exact Finset.sum_pos' (fun k _ ↦ hA i k) ⟨j, Finset.mem_univ j, hj⟩
  have hle : ∀ i : ι, c ≤ ∑ j : ι, A i j := fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
  exact hc_pos.trans_le (le_perronRoot_of_le_rowSum hA hc_pos.le hle)

private lemma perronRoot_eq_zero_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (A : Matrix ι ι ℝ) : A.perronRoot = 0 := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  rw [perronRoot_eq_gelfandRadius]
  refine gelfandRadius_of_norm_nonpos ?_
  rw [Matrix.linfty_opNorm_def]
  simp

/-- A matrix with strictly positive Perron root must have a nonempty index type. -/
theorem nonempty_of_perronRoot_pos {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hρ : 0 < A.perronRoot) : Nonempty ι := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  rw [perronRoot_eq_zero_of_isEmpty A] at hρ
  exact lt_irrefl 0 hρ

/-- The Perron root of a `1 × 1` principal submatrix on `{x}` with `0 < A x x` equals `A x x`. -/
theorem perronRoot_submatrixClass_singleton {ι : Type*}
    {A : Matrix ι ι ℝ} {x : ι} (hx : 0 < A x x) [Fintype ({x} : Set ι)] :
    perronRoot (submatrixClass A {x}) = A x x := by
  classical
  have hirr : (submatrixClass A {x}).IsIrreducible := by
    have hnn : ∀ a b : ({x} : Set ι), 0 ≤ submatrixClass A {x} a b := fun a b ↦ by
      rw [submatrixClass_apply, a.property, b.property]
      exact hx.le
    rw [isIrreducible_iff_forall_hasAccess hnn]
    intro a b
    refine ⟨1, le_rfl, ?_⟩
    rw [pow_one, submatrixClass_apply, a.property, b.property]
    exact hx
  refine perronRoot_eq_of_isIrreducible_mulVec hirr hx.le (u := fun _ ↦ 1)
    (fun _ ↦ zero_lt_one) ?_
  ext a
  have huniv : (Finset.univ : Finset ({x} : Set ι)) = {⟨x, rfl⟩} := by
    ext b; simp [Subtype.ext_iff]
  simp only [mulVec, dotProduct, huniv, Finset.sum_singleton, submatrixClass_apply,
    Pi.smul_apply, smul_eq_mul, mul_one]
  rw [a.property]

end RowPosExistence

/-! ### 3. Communicating-class spectral radius characterization -/

section SelfCommMax

private lemma isUnit_transpose_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : IsUnit Mᵀ ↔ IsUnit M := by
  have hfwd : ∀ N : Matrix ι ι ℂ, IsUnit N → IsUnit Nᵀ := by
    rintro N ⟨u, hu⟩
    refine ⟨⟨u.valᵀ, u.invᵀ, ?_, ?_⟩, ?_⟩
    · simp [← transpose_mul]
    · simp [← transpose_mul]
    · dsimp only; rw [hu]
  exact ⟨fun h ↦ transpose_transpose M ▸ hfwd Mᵀ h, hfwd M⟩

private lemma perronRoot_transpose_eq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    perronRoot Aᵀ = perronRoot A := by
  classical
  have hmap : Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᵀ := by ext i j; rfl
  have hspec : spectrum ℂ (A.map Complex.ofReal)ᵀ = spectrum ℂ (A.map Complex.ofReal) := by
    ext μ
    simp only [spectrum.mem_iff]
    have hsub : algebraMap ℂ (Matrix ι ι ℂ) μ - (A.map Complex.ofReal)ᵀ =
        (algebraMap ℂ (Matrix ι ι ℂ) μ - A.map Complex.ofReal)ᵀ := by
      ext i j
      simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, eq_comm]
    rw [hsub, isUnit_transpose_iff]
  simp only [perronRoot_def, hmap, spectralRadius, quasispectrum_eq_spectrum_union_zero, hspec]

/-- The supremum of the Perron roots of all principal submatrices `submatrixClass A J` over
communicating classes `J` of `A` (returning `0` when `A` has no communicating classes). -/
noncomputable def selfCommMaxPerronRoot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ℝ :=
  sSup { r : ℝ | ∃ J : Set ι, IsCommunicatingClass A J ∧
    ∀ [Fintype J], perronRoot (submatrixClass A J) = r }

theorem selfCommMaxPerronRoot_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    selfCommMaxPerronRoot A = sSup { r : ℝ | ∃ J : Set ι, IsCommunicatingClass A J ∧
      ∀ [Fintype J], perronRoot (submatrixClass A J) = r } := rfl

private lemma finite_selfCommMaxPerronRoot_set {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    { r : ℝ | ∃ J : Set ι, IsCommunicatingClass A J ∧
      ∀ [Fintype J], perronRoot (submatrixClass A J) = r }.Finite := by
  let f : Set ι → ℝ := fun J ↦
    let _ : Fintype J := Fintype.ofFinite J
    perronRoot (submatrixClass A J)
  refine (Set.finite_range f).subset ?_
  rintro r ⟨J, _, hJ⟩
  exact ⟨J, @hJ (Fintype.ofFinite J)⟩

private lemma bddAbove_selfCommMaxPerronRoot_set {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    BddAbove { r : ℝ | ∃ J : Set ι, IsCommunicatingClass A J ∧
      ∀ [Fintype J], perronRoot (submatrixClass A J) = r } :=
  (finite_selfCommMaxPerronRoot_set A).bddAbove

/-- `selfCommMaxPerronRoot A` is always nonnegative. -/
theorem selfCommMaxPerronRoot_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : 0 ≤ selfCommMaxPerronRoot A := by
  rw [selfCommMaxPerronRoot_def]
  refine Real.sSup_nonneg ?_
  rintro r ⟨J, _, hJ⟩
  have : Fintype J := Fintype.ofFinite J
  rw [← hJ]
  exact perronRoot_nonneg _

/-- The Perron root of any communicating-class submatrix is at most `selfCommMaxPerronRoot A`. -/
theorem perronRoot_submatrixClass_le_selfCommMaxPerronRoot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {J : Set ι} (hJ : IsCommunicatingClass A J) [Fintype J] :
    perronRoot (submatrixClass A J) ≤ selfCommMaxPerronRoot A := by
  rw [selfCommMaxPerronRoot_def]
  refine le_csSup (bddAbove_selfCommMaxPerronRoot_set A) ⟨J, hJ, ?_⟩
  intro inst
  convert rfl

/-- Any nonnegative upper bound on every communicating-class Perron root bounds
`selfCommMaxPerronRoot A`. -/
theorem selfCommMaxPerronRoot_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hle : ∀ J : Set ι, IsCommunicatingClass A J →
      ∀ [Fintype J], perronRoot (submatrixClass A J) ≤ b) :
    selfCommMaxPerronRoot A ≤ b := by
  rw [selfCommMaxPerronRoot_def]
  refine Real.sSup_le ?_ hb
  rintro r ⟨J, hJ, hr⟩
  have : Fintype J := Fintype.ofFinite J
  rw [← hr]
  exact hle J hJ

/-- For any entrywise nonnegative matrix `A`, `selfCommMaxPerronRoot A ≤ A.perronRoot`. -/
theorem selfCommMaxPerronRoot_le_perronRoot {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    selfCommMaxPerronRoot A ≤ A.perronRoot :=
  selfCommMaxPerronRoot_le (perronRoot_nonneg A) fun J _ _ ↦ perronRoot_submatrixClass_le hA J

/-- If `A` has at least one communicating class, then `selfCommMaxPerronRoot A` is attained by some
communicating class of `A`. -/
theorem exists_isCommunicatingClass_perronRoot_eq_selfCommMaxPerronRoot
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hex : ∃ J : Set ι, IsCommunicatingClass A J) :
    ∃ J : Set ι, IsCommunicatingClass A J ∧
      ∀ [Fintype J], perronRoot (submatrixClass A J) = selfCommMaxPerronRoot A := by
  obtain ⟨J₀, hJ₀⟩ := hex
  have _ : Fintype J₀ := Fintype.ofFinite J₀
  have hne : { r : ℝ | ∃ J : Set ι, IsCommunicatingClass A J ∧
      ∀ [Fintype J], perronRoot (submatrixClass A J) = r }.Nonempty :=
    ⟨perronRoot (submatrixClass A J₀), J₀, hJ₀, fun {_} ↦ by convert rfl⟩
  rw [selfCommMaxPerronRoot_def]
  exact (finite_selfCommMaxPerronRoot_set A).isClosed.csSup_mem hne
    (bddAbove_selfCommMaxPerronRoot_set A)

@[simp, grind =]
theorem selfCommMaxPerronRoot_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    selfCommMaxPerronRoot (0 : Matrix ι ι ℝ) = 0 := by
  refine le_antisymm ?_ (selfCommMaxPerronRoot_nonneg _)
  refine selfCommMaxPerronRoot_le le_rfl fun J hJ ↦ ?_
  obtain ⟨i, hi⟩ := hJ.1
  obtain ⟨m, hm1, hm⟩ := (hJ.2.1 i hi i hi).1
  rw [zero_pow (by omega)] at hm
  simp at hm

/-- Transposing a matrix preserves its communicating classes. -/
theorem isCommunicatingClass_transpose_iff {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] [PartialOrder R] (A : Matrix ι ι R) (J : Set ι) :
    IsCommunicatingClass Aᵀ J ↔ IsCommunicatingClass A J := by
  simp only [isCommunicatingClass_def, communicates_transpose_iff]

@[simp, grind =]
theorem selfCommMaxPerronRoot_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    selfCommMaxPerronRoot Aᵀ = selfCommMaxPerronRoot A := by
  rw [selfCommMaxPerronRoot_def, selfCommMaxPerronRoot_def]
  congr 1
  ext r
  constructor <;> rintro ⟨J, hJ, hr⟩
  · refine ⟨J, (isCommunicatingClass_transpose_iff A J).mp hJ, fun {inst} ↦ ?_⟩
    have hsub : submatrixClass Aᵀ J = (submatrixClass A J)ᵀ := by ext a b; rfl
    rw [← perronRoot_transpose_eq (submatrixClass A J), ← hsub]
    exact hr
  · refine ⟨J, (isCommunicatingClass_transpose_iff A J).mpr hJ, fun {inst} ↦ ?_⟩
    have hsub : submatrixClass Aᵀ J = (submatrixClass A J)ᵀ := by ext a b; rfl
    rw [hsub, perronRoot_transpose_eq]
    exact hr

private noncomputable def downstreamSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (i : ι) : Finset ι := by
  classical
  exact Finset.univ.filter fun j ↦ HasAccess A i j ∧ ¬ HasAccess A j i

private lemma mem_downstreamSet_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (i j : ι) :
    j ∈ downstreamSet A i ↔ HasAccess A i j ∧ ¬ HasAccess A j i := by
  classical
  simp [downstreamSet]

private lemma downstreamSet_eq_of_communicates {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {i w : ι} (hiw : Communicates A i w) :
    downstreamSet A w = downstreamSet A i := by
  ext z
  simp only [mem_downstreamSet_iff]
  exact ⟨fun ⟨hwz, hzw⟩ ↦ ⟨hiw.1.trans hA hwz, fun hzi ↦ hzw (hzi.trans hA hiw.1)⟩,
    fun ⟨hiz, hzi⟩ ↦ ⟨hiw.2.trans hA hiz, fun hzw ↦ hzi (hzw.trans hA hiw.2)⟩⟩

private lemma downstreamSet_card_lt_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {i l : ι} (hl : l ∈ downstreamSet A i) :
    (downstreamSet A l).card < (downstreamSet A i).card := by
  have hl' := (mem_downstreamSet_iff A i l).mp hl
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨l, hl, fun hll ↦ ?_⟩
    rw [mem_downstreamSet_iff] at hll
    exact hll.2 hll.1
  · intro z hz
    rw [mem_downstreamSet_iff] at hz ⊢
    exact ⟨hl'.1.trans hA hz.1, fun hzi ↦ hz.2 (hzi.trans hA hl'.1)⟩

private lemma pow_apply_le_sum_exit_of_not_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {J : Set ι} (hJ : IsCommunicatingClass A J)
    {j : ι} (hj : j ∉ J) :
    ∀ k : ℕ, ∀ i ∈ J,
      (A ^ k) i j ≤
        ∑ t ∈ Finset.range k,
          ∑ u ∈ (by classical exact Finset.univ.filter (· ∈ J)),
            ∑ l ∈ downstreamSet A i, (A ^ t) i u * A u l * (A ^ (k - 1 - t)) l j := by
  classical
  set Jfin : Finset ι := Finset.univ.filter (· ∈ J)
  intro k
  induction k with
  | zero =>
    intro i hi
    have hne : i ≠ j := fun heq ↦ hj (heq ▸ hi)
    simp [hne]
  | succ k ih =>
    intro i hi
    rw [pow_succ', Matrix.mul_apply]
    have hsplit : ∑ w : ι, A i w * (A ^ k) w j =
        (∑ w ∈ Jfin, A i w * (A ^ k) w j) + (∑ w ∈ Jfinᶜ, A i w * (A ^ k) w j) := by
      rw [Finset.sum_add_sum_compl]
    rw [hsplit]
    have hpiece1 : ∑ w ∈ Jfin, A i w * (A ^ k) w j ≤
        ∑ t ∈ Finset.range k, ∑ u ∈ Jfin, ∑ l ∈ downstreamSet A i,
          (A ^ (t + 1)) i u * A u l * (A ^ (k - 1 - t)) l j := by
      have hstep : ∀ w ∈ Jfin, A i w * (A ^ k) w j ≤
          ∑ t ∈ Finset.range k, ∑ u ∈ Jfin, ∑ l ∈ downstreamSet A i,
            A i w * ((A ^ t) w u * A u l * (A ^ (k - 1 - t)) l j) := fun w hw ↦ by
        have hwJ : w ∈ J := (Finset.mem_filter.mp hw).2
        have hdw : downstreamSet A w = downstreamSet A i :=
          downstreamSet_eq_of_communicates hA (hJ.2.1 i hi w hwJ)
        have hih := ih w hwJ
        rw [hdw] at hih
        calc A i w * (A ^ k) w j
            ≤ A i w * ∑ t ∈ Finset.range k, ∑ u ∈ Jfin, ∑ l ∈ downstreamSet A i,
                (A ^ t) w u * A u l * (A ^ (k - 1 - t)) l j :=
              mul_le_mul_of_nonneg_left hih (hA i w)
          _ = _ := by simp only [Finset.mul_sum]
      calc ∑ w ∈ Jfin, A i w * (A ^ k) w j
          ≤ ∑ w ∈ Jfin, ∑ t ∈ Finset.range k, ∑ u ∈ Jfin, ∑ l ∈ downstreamSet A i,
              A i w * ((A ^ t) w u * A u l * (A ^ (k - 1 - t)) l j) :=
            Finset.sum_le_sum hstep
        _ = ∑ t ∈ Finset.range k, ∑ w ∈ Jfin, ∑ u ∈ Jfin, ∑ l ∈ downstreamSet A i,
              A i w * ((A ^ t) w u * A u l * (A ^ (k - 1 - t)) l j) := Finset.sum_comm
        _ = ∑ t ∈ Finset.range k, ∑ u ∈ Jfin, ∑ w ∈ Jfin, ∑ l ∈ downstreamSet A i,
              A i w * ((A ^ t) w u * A u l * (A ^ (k - 1 - t)) l j) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ t ∈ Finset.range k, ∑ u ∈ Jfin, ∑ l ∈ downstreamSet A i, ∑ w ∈ Jfin,
              (A i w * (A ^ t) w u) * (A u l * (A ^ (k - 1 - t)) l j) := by
            refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
        _ ≤ ∑ t ∈ Finset.range k, ∑ u ∈ Jfin, ∑ l ∈ downstreamSet A i,
              (A ^ (t + 1)) i u * A u l * (A ^ (k - 1 - t)) l j := by
            refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun u _ ↦
              Finset.sum_le_sum fun l _ ↦ ?_
            have hmul_sum : ∑ w ∈ Jfin, A i w * (A ^ t) w u ≤ (A ^ (t + 1)) i u := by
              rw [pow_succ', Matrix.mul_apply]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun w _ _ ↦ mul_nonneg (hA i w) (pow_apply_nonneg hA t w u))
            have hnn_tail : 0 ≤ A u l * (A ^ (k - 1 - t)) l j :=
              mul_nonneg (hA u l) (pow_apply_nonneg hA (k - 1 - t) l j)
            rw [← Finset.sum_mul, mul_assoc ((A ^ (t + 1)) i u)]
            exact mul_le_mul_of_nonneg_right hmul_sum hnn_tail
    have hpiece2 : ∑ w ∈ Jfinᶜ, A i w * (A ^ k) w j ≤
        ∑ u ∈ Jfin, ∑ l ∈ downstreamSet A i, (A ^ 0) i u * A u l * (A ^ k) l j := by
      have hzero : ∀ w ∈ Jfinᶜ, w ∉ downstreamSet A i → A i w * (A ^ k) w j = 0 := by
        intro w hw hnot
        have hwJ : w ∉ J := by
          simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, Jfin] at hw
          exact hw
        have hAi0 : A i w = 0 := by
          refine le_antisymm (le_of_not_gt fun hpos ↦ hnot ?_) (hA i w)
          rw [mem_downstreamSet_iff]
          refine ⟨hasAccess_of_pos hpos, fun hwi ↦ ?_⟩
          exact hJ.2.2 i hi w hwJ ⟨hasAccess_of_pos hpos, hwi⟩
        rw [hAi0, zero_mul]
      have hle_down : ∑ w ∈ Jfinᶜ, A i w * (A ^ k) w j ≤
          ∑ l ∈ downstreamSet A i, A i l * (A ^ k) l j := by
        calc ∑ w ∈ Jfinᶜ, A i w * (A ^ k) w j
            = ∑ w ∈ Jfinᶜ ∩ downstreamSet A i, A i w * (A ^ k) w j := by
              rw [← Finset.sum_subset Finset.inter_subset_left]
              intro w hw hnot
              exact hzero w hw fun hl ↦ hnot (Finset.mem_inter.mpr ⟨hw, hl⟩)
          _ ≤ ∑ l ∈ downstreamSet A i, A i l * (A ^ k) l j :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
                (fun l _ _ ↦ mul_nonneg (hA i l) (pow_apply_nonneg hA k l j))
      have hsingle_u : ∑ l ∈ downstreamSet A i, A i l * (A ^ k) l j ≤
          ∑ l ∈ downstreamSet A i, ∑ u ∈ Jfin, (A ^ 0) i u * A u l * (A ^ k) l j := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        have hi_mem : i ∈ Jfin := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hterm : A i l * (A ^ k) l j = (A ^ 0) i i * A i l * (A ^ k) l j := by simp
        rw [hterm]
        exact Finset.single_le_sum
          (fun u _ ↦ mul_nonneg (mul_nonneg (pow_apply_nonneg hA 0 i u) (hA u l))
            (pow_apply_nonneg hA k l j)) hi_mem
      exact hle_down.trans (hsingle_u.trans_eq Finset.sum_comm)
    have htotal : (∑ t ∈ Finset.range k, ∑ u ∈ Jfin, ∑ l ∈ downstreamSet A i,
          (A ^ (t + 1)) i u * A u l * (A ^ (k - 1 - t)) l j) +
        (∑ u ∈ Jfin, ∑ l ∈ downstreamSet A i, (A ^ 0) i u * A u l * (A ^ k) l j) =
        ∑ t ∈ Finset.range (k + 1), ∑ u ∈ Jfin, ∑ l ∈ downstreamSet A i,
          (A ^ t) i u * A u l * (A ^ (k + 1 - 1 - t)) l j := by
      rw [Finset.sum_range_succ']
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦
        Finset.sum_congr rfl fun l _ ↦ ?_
      rw [show k + 1 - 1 - (t + 1) = k - 1 - t by omega]
    exact (add_le_add hpiece1 hpiece2).trans_eq htotal

private lemma exists_pow_le_poly_mul_pow {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_gt : A.selfCommMaxPerronRoot < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (i j : ι),
      (A ^ k) i j ≤ C * ((k : ℝ) + 1) ^ (Fintype.card ι) * ρ ^ k := by
  have hclass : ∀ x : ι, ∃ Cx : ℝ, 0 < Cx ∧
      (HasAccess A x x → ∀ (m : ℕ) (a b : ι),
        a ∈ communicatingClass A x → b ∈ communicatingClass A x → (A ^ m) a b ≤ Cx * ρ ^ m) := by
    intro x
    by_cases hxx : HasAccess A x x
    · have hJ : IsCommunicatingClass A (communicatingClass A x) :=
        isCommunicatingClass_communicatingClass hA hxx
      have : Fintype (communicatingClass A x) := Fintype.ofFinite _
      have hlt : perronRoot (submatrixClass A (communicatingClass A x)) < ρ :=
        (perronRoot_submatrixClass_le_selfCommMaxPerronRoot A hJ).trans_lt hρ_gt
      obtain ⟨Cx, hCx_pos, ρx, hρx, hbound⟩ := exists_norm_pow_le_of_perronRoot_lt hlt
      refine ⟨Cx, hCx_pos, fun _ m a b ha hb ↦ ?_⟩
      have heq := pow_submatrixClass_eq_of_isCommunicatingClass hA hJ m ⟨a, ha⟩ ⟨b, hb⟩
      have habs := hbound m ⟨a, ha⟩ ⟨b, hb⟩
      rw [heq] at habs
      calc (A ^ m) a b ≤ |(A ^ m) a b| := le_abs_self _
        _ ≤ Cx * ρx ^ m := habs
        _ ≤ Cx * ρ ^ m := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hρx.1.le hρx.2.le m) hCx_pos.le
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hxx⟩
  choose Cx hCx_pos hCx_bound using hclass
  set C₀ : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty Cx)
  have hC₀_ge_one : 1 ≤ C₀ := le_max_left 1 _
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀_ge_one
  have hC₀_bound : ∀ (x : ι) (hx : HasAccess A x x) (m : ℕ) (a b : ι),
      a ∈ communicatingClass A x → b ∈ communicatingClass A x →
      (A ^ m) a b ≤ C₀ * ρ ^ m := fun x hx m a b ha hb ↦ by
    have hle : Cx x ≤ C₀ := (Finset.le_sup' Cx (Finset.mem_univ x)).trans (le_max_right 1 _)
    exact (hCx_bound x hx m a b ha hb).trans
      (mul_le_mul_of_nonneg_right hle (pow_nonneg hρ_pos.le m))
  set M : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty (fun p : ι × ι ↦ A p.1 p.2))
  have hM_ge_one : 1 ≤ M := le_max_left 1 _
  have hM_bound : ∀ i j : ι, A i j ≤ M := fun i j ↦
    (Finset.le_sup' (fun p : ι × ι ↦ A p.1 p.2) (Finset.mem_univ (i, j))).trans (le_max_right 1 _)
  set K : ℝ := (Fintype.card ι : ℝ) ^ 2 * C₀ * (M / ρ)
  have hK_nonneg : 0 ≤ K := by positivity
  let B : ℕ → ℝ := fun d ↦ Nat.rec C₀ (fun _ prev ↦ max prev (K * prev)) d
  have hB_ge_C₀ : ∀ d, C₀ ≤ B d := fun d ↦ by
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact ih.trans (le_max_left _ _)
  have hB_pos : ∀ d, 0 < B d := fun d ↦ hC₀_pos.trans_le (hB_ge_C₀ d)
  have hB_step : ∀ d, B d ≤ B (d + 1) ∧ K * B d ≤ B (d + 1) := fun d ↦
    ⟨le_max_left _ _, le_max_right _ _⟩
  have hmain : ∀ d : ℕ, ∀ i : ι, (downstreamSet A i).card ≤ d →
      ∀ (k : ℕ) (j : ι), (A ^ k) i j ≤ B d * ((k : ℝ) + 1) ^ d * ρ ^ k := by
    intro d
    induction d with
    | zero =>
      intro i hi k j
      have hcard0 : (downstreamSet A i).card = 0 := Nat.le_zero.mp hi
      have hempty : downstreamSet A i = ∅ := Finset.card_eq_zero.mp hcard0
      have hB0_pos : 0 < B 0 := hB_pos 0
      have hB0_ge : 1 ≤ B 0 := hC₀_ge_one.trans (hB_ge_C₀ 0)
      by_cases hii : HasAccess A i i
      · set J := communicatingClass A i
        have hJ : IsCommunicatingClass A J := isCommunicatingClass_communicatingClass hA hii
        have hiJ : i ∈ J := ⟨hii, hii⟩
        by_cases hjJ : j ∈ J
        · calc (A ^ k) i j ≤ C₀ * ρ ^ k := hC₀_bound i hii k i j hiJ hjJ
            _ = B 0 * ((k : ℝ) + 1) ^ 0 * ρ ^ k := by simp [B]
        · have hle := pow_apply_le_sum_exit_of_not_mem hA hJ hjJ k i hiJ
          rw [hempty] at hle
          simp only [Finset.sum_empty, Finset.sum_const_zero] at hle
          have hnonneg : 0 ≤ B 0 * ((k : ℝ) + 1) ^ 0 * ρ ^ k := by positivity
          exact hle.trans hnonneg
      · rcases k with _ | m
        · by_cases hij : i = j
          · subst hij; simpa [B] using hC₀_ge_one
          · simp only [pow_zero, Matrix.one_apply, hij, ↓reduceIte]
            exact mul_nonneg (mul_nonneg hB0_pos.le (by positivity)) (pow_nonneg hρ_pos.le 0)
        · have hrow0 : (A ^ (m + 1)) i j = 0 := by
            rw [pow_succ', Matrix.mul_apply]
            refine Finset.sum_eq_zero fun l _ ↦ ?_
            have hA0 : A i l = 0 := by
              refine le_antisymm (le_of_not_gt fun hpos ↦ ?_) (hA i l)
              have hl_mem : l ∈ downstreamSet A i := by
                rw [mem_downstreamSet_iff]
                exact ⟨hasAccess_of_pos hpos, fun hli ↦ hii ((hasAccess_of_pos hpos).trans hA hli)⟩
              rw [hempty] at hl_mem
              simp at hl_mem
            rw [hA0, zero_mul]
          rw [hrow0]
          exact mul_nonneg (mul_nonneg hB0_pos.le (by positivity))
            (pow_nonneg hρ_pos.le (m + 1))
    | succ d ih =>
      intro i hi k j
      have hBd_pos : 0 < B d := hB_pos d
      have hBd1_pos : 0 < B (d + 1) := hB_pos (d + 1)
      have hk1_ge : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
      have hpow_ge1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ (d + 1) := one_le_pow₀ hk1_ge
      by_cases hii : HasAccess A i i
      · set J := communicatingClass A i
        have hJ : IsCommunicatingClass A J := isCommunicatingClass_communicatingClass hA hii
        have hiJ : i ∈ J := ⟨hii, hii⟩
        by_cases hjJ : j ∈ J
        · calc (A ^ k) i j ≤ C₀ * ρ ^ k := hC₀_bound i hii k i j hiJ hjJ
            _ ≤ B (d + 1) * 1 * ρ ^ k := by
                rw [mul_one]
                exact mul_le_mul_of_nonneg_right (hB_ge_C₀ (d + 1)) (pow_nonneg hρ_pos.le k)
            _ ≤ B (d + 1) * ((k : ℝ) + 1) ^ (d + 1) * ρ ^ k := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow_ge1 hBd1_pos.le)
                  (pow_nonneg hρ_pos.le k)
        · classical
          have hle := pow_apply_le_sum_exit_of_not_mem hA hJ hjJ k i hiJ
          set Jfin := Finset.univ.filter (· ∈ J)
          have hterm : ∀ t ∈ Finset.range k, ∀ u ∈ Jfin, ∀ l ∈ downstreamSet A i,
              (A ^ t) i u * A u l * (A ^ (k - 1 - t)) l j ≤
                C₀ * (M / ρ) * B d * ((k : ℝ) + 1) ^ d * ρ ^ k := by
            intro t ht u hu l hl
            have ht_lt : t < k := Finset.mem_range.mp ht
            have huJ : u ∈ J := (Finset.mem_filter.mp hu).2
            have h1 : (A ^ t) i u ≤ C₀ * ρ ^ t := hC₀_bound i hii t i u hiJ huJ
            have h2 : A u l ≤ (M / ρ) * ρ := by
              rw [div_mul_cancel₀ _ hρ_pos.ne']
              exact hM_bound u l
            have hcard_l : (downstreamSet A l).card ≤ d :=
              Nat.lt_succ_iff.mp ((downstreamSet_card_lt_of_mem hA hl).trans_le hi)
            have h3_base := ih l hcard_l (k - 1 - t) j
            have hbase_le : (((k - 1 - t : ℕ) : ℝ) + 1) ^ d ≤ ((k : ℝ) + 1) ^ d := by
              refine pow_le_pow_left₀ (by positivity) ?_ d
              have : k - 1 - t ≤ k := by omega
              exact_mod_cast Nat.add_le_add_right this 1
            have h3 : (A ^ (k - 1 - t)) l j ≤ B d * ((k : ℝ) + 1) ^ d * ρ ^ (k - 1 - t) :=
              h3_base.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hbase_le hBd_pos.le)
                (pow_nonneg hρ_pos.le (k - 1 - t)))
            have hpow_eq : ρ ^ t * ρ * ρ ^ (k - 1 - t) = ρ ^ k := by
              rw [← pow_succ, ← pow_add]
              congr 1
              omega
            have h12_nonneg : 0 ≤ C₀ * ρ ^ t := mul_nonneg hC₀_pos.le (pow_nonneg hρ_pos.le t)
            have h3_nonneg : 0 ≤ B d * ((k : ℝ) + 1) ^ d * ρ ^ (k - 1 - t) :=
              mul_nonneg (mul_nonneg hBd_pos.le (by positivity))
                (pow_nonneg hρ_pos.le (k - 1 - t))
            calc (A ^ t) i u * A u l * (A ^ (k - 1 - t)) l j
                ≤ (C₀ * ρ ^ t) * ((M / ρ) * ρ) * (B d * ((k : ℝ) + 1) ^ d * ρ ^ (k - 1 - t)) := by
                  refine mul_le_mul (mul_le_mul h1 h2 (hA u l) h12_nonneg) h3
                    (pow_apply_nonneg hA (k - 1 - t) l j) (mul_nonneg h12_nonneg (by positivity))
              _ = C₀ * (M / ρ) * B d * ((k : ℝ) + 1) ^ d * (ρ ^ t * ρ * ρ ^ (k - 1 - t)) := by
                  ring
              _ = C₀ * (M / ρ) * B d * ((k : ℝ) + 1) ^ d * ρ ^ k := by rw [hpow_eq]
          have hsum_l : ∀ t ∈ Finset.range k, ∀ u ∈ Jfin,
              ∑ l ∈ downstreamSet A i, (A ^ t) i u * A u l * (A ^ (k - 1 - t)) l j ≤
                (Fintype.card ι : ℝ) * (C₀ * (M / ρ) * B d * ((k : ℝ) + 1) ^ d * ρ ^ k) := by
            intro t ht u hu
            have hconst_nn : 0 ≤ C₀ * (M / ρ) * B d * ((k : ℝ) + 1) ^ d * ρ ^ k :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC₀_pos.le (by positivity))
                hBd_pos.le) (by positivity)) (pow_nonneg hρ_pos.le k)
            calc ∑ l ∈ downstreamSet A i, (A ^ t) i u * A u l * (A ^ (k - 1 - t)) l j
                ≤ ∑ _l ∈ downstreamSet A i, C₀ * (M / ρ) * B d * ((k : ℝ) + 1) ^ d * ρ ^ k :=
                  Finset.sum_le_sum fun l hl ↦ hterm t ht u hu l hl
              _ = ((downstreamSet A i).card : ℝ) *
                    (C₀ * (M / ρ) * B d * ((k : ℝ) + 1) ^ d * ρ ^ k) := by
                  simp [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (Fintype.card ι : ℝ) *
                    (C₀ * (M / ρ) * B d * ((k : ℝ) + 1) ^ d * ρ ^ k) := by
                  refine mul_le_mul_of_nonneg_right ?_ hconst_nn
                  exact_mod_cast Finset.card_le_univ (downstreamSet A i)
          have hsum_u : ∀ t ∈ Finset.range k,
              ∑ u ∈ Jfin, ∑ l ∈ downstreamSet A i,
                  (A ^ t) i u * A u l * (A ^ (k - 1 - t)) l j ≤
                (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) *
                  (C₀ * (M / ρ) * B d * ((k : ℝ) + 1) ^ d * ρ ^ k)) := by
            intro t ht
            have hconst_nn : 0 ≤ (Fintype.card ι : ℝ) *
                (C₀ * (M / ρ) * B d * ((k : ℝ) + 1) ^ d * ρ ^ k) :=
              mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg
                (mul_nonneg hC₀_pos.le (by positivity)) hBd_pos.le) (by positivity))
                (pow_nonneg hρ_pos.le k))
            calc ∑ u ∈ Jfin, ∑ l ∈ downstreamSet A i,
                    (A ^ t) i u * A u l * (A ^ (k - 1 - t)) l j
                ≤ ∑ _u ∈ Jfin, (Fintype.card ι : ℝ) *
                    (C₀ * (M / ρ) * B d * ((k : ℝ) + 1) ^ d * ρ ^ k) :=
                  Finset.sum_le_sum fun u hu ↦ hsum_l t ht u hu
              _ = (Jfin.card : ℝ) * ((Fintype.card ι : ℝ) *
                    (C₀ * (M / ρ) * B d * ((k : ℝ) + 1) ^ d * ρ ^ k)) := by
                  simp [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) *
                    (C₀ * (M / ρ) * B d * ((k : ℝ) + 1) ^ d * ρ ^ k)) := by
                  refine mul_le_mul_of_nonneg_right ?_ hconst_nn
                  exact_mod_cast Finset.card_le_univ Jfin
          have hconst2_nn : 0 ≤ (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) *
              (C₀ * (M / ρ) * B d * ((k : ℝ) + 1) ^ d * ρ ^ k)) :=
            mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
              (mul_nonneg (mul_nonneg (mul_nonneg hC₀_pos.le (by positivity)) hBd_pos.le)
              (by positivity)) (pow_nonneg hρ_pos.le k)))
          calc (A ^ k) i j
              ≤ ∑ t ∈ Finset.range k, ∑ u ∈ Jfin, ∑ l ∈ downstreamSet A i,
                  (A ^ t) i u * A u l * (A ^ (k - 1 - t)) l j := hle
            _ ≤ ∑ _t ∈ Finset.range k, (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) *
                  (C₀ * (M / ρ) * B d * ((k : ℝ) + 1) ^ d * ρ ^ k)) :=
                Finset.sum_le_sum hsum_u
            _ = (k : ℝ) * ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) *
                  (C₀ * (M / ρ) * B d * ((k : ℝ) + 1) ^ d * ρ ^ k))) := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((k : ℝ) + 1) * ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) *
                  (C₀ * (M / ρ) * B d * ((k : ℝ) + 1) ^ d * ρ ^ k))) :=
                mul_le_mul_of_nonneg_right (by linarith) hconst2_nn
            _ = (K * B d) * ((k : ℝ) + 1) ^ (d + 1) * ρ ^ k := by
                rw [pow_succ']
                simp only [K]
                ring
            _ ≤ B (d + 1) * ((k : ℝ) + 1) ^ (d + 1) * ρ ^ k := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (hB_step d).2 (by positivity))
                  (pow_nonneg hρ_pos.le k)
      · rcases k with _ | m
        · by_cases hij : i = j
          · subst hij
            simpa using mul_le_mul_of_nonneg_right (hC₀_ge_one.trans (hB_ge_C₀ (d + 1)))
              (zero_le_one.trans hpow_ge1)
          · simp only [pow_zero, Matrix.one_apply, hij, ↓reduceIte]
            exact mul_nonneg (mul_nonneg hBd1_pos.le (by positivity)) (pow_nonneg hρ_pos.le 0)
        · rw [pow_succ', Matrix.mul_apply]
          have hfilter : ∑ l : ι, A i l * (A ^ m) l j =
              ∑ l ∈ downstreamSet A i, A i l * (A ^ m) l j := by
            rw [← Finset.sum_subset (Finset.subset_univ (downstreamSet A i))]
            intro l _ hl
            have hA0 : A i l = 0 := by
              refine le_antisymm (le_of_not_gt fun hpos ↦ hl ?_) (hA i l)
              rw [mem_downstreamSet_iff]
              exact ⟨hasAccess_of_pos hpos, fun hli ↦ hii ((hasAccess_of_pos hpos).trans hA hli)⟩
            rw [hA0, zero_mul]
          rw [hfilter]
          have hterm_m : ∀ l ∈ downstreamSet A i, A i l * (A ^ m) l j ≤
              (M / ρ) * B d * (((m + 1 : ℕ) : ℝ) + 1) ^ d * ρ ^ (m + 1) := by
            intro l hl
            have h1 : A i l ≤ (M / ρ) * ρ := by
              rw [div_mul_cancel₀ _ hρ_pos.ne']
              exact hM_bound i l
            have hcard_l : (downstreamSet A l).card ≤ d :=
              Nat.lt_succ_iff.mp ((downstreamSet_card_lt_of_mem hA hl).trans_le hi)
            have h2_base := ih l hcard_l m j
            have hbase_le : ((m : ℝ) + 1) ^ d ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ d := by
              refine pow_le_pow_left₀ (by positivity) ?_ d
              push_cast
              linarith
            have h2 : (A ^ m) l j ≤ B d * (((m + 1 : ℕ) : ℝ) + 1) ^ d * ρ ^ m :=
              h2_base.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hbase_le hBd_pos.le)
                (pow_nonneg hρ_pos.le m))
            calc A i l * (A ^ m) l j
                ≤ ((M / ρ) * ρ) * (B d * (((m + 1 : ℕ) : ℝ) + 1) ^ d * ρ ^ m) :=
                  mul_le_mul h1 h2 (pow_apply_nonneg hA m l j) (by positivity)
              _ = (M / ρ) * B d * (((m + 1 : ℕ) : ℝ) + 1) ^ d * ρ ^ (m + 1) := by
                  rw [pow_succ']
                  ring
          have hcard_le_K : ((downstreamSet A i).card : ℝ) * (M / ρ) ≤ K := by
            have h1 : ((downstreamSet A i).card : ℝ) ≤ (Fintype.card ι : ℝ) := by
              exact_mod_cast Finset.card_le_univ (downstreamSet A i)
            have h2 : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 * C₀ := by
              have hc1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
                exact_mod_cast Fintype.card_pos (α := ι)
              calc (Fintype.card ι : ℝ)
                  = (Fintype.card ι : ℝ) * 1 * 1 := by ring
                _ ≤ (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ) * C₀ :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hc1 (by positivity)) hC₀_ge_one
                      zero_le_one (by positivity)
                _ = (Fintype.card ι : ℝ) ^ 2 * C₀ := by ring
            exact mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
          have hm1_ge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by
            push_cast
            linarith
          have hBpow_nn : 0 ≤ B d * (((m + 1 : ℕ) : ℝ) + 1) ^ d * ρ ^ (m + 1) :=
            mul_nonneg (mul_nonneg hBd_pos.le (by positivity)) (pow_nonneg hρ_pos.le (m + 1))
          calc ∑ l ∈ downstreamSet A i, A i l * (A ^ m) l j
              ≤ ∑ _l ∈ downstreamSet A i,
                  (M / ρ) * B d * (((m + 1 : ℕ) : ℝ) + 1) ^ d * ρ ^ (m + 1) :=
                Finset.sum_le_sum fun l hl ↦ hterm_m l hl
            _ = (((downstreamSet A i).card : ℝ) * (M / ρ)) *
                  (B d * (((m + 1 : ℕ) : ℝ) + 1) ^ d * ρ ^ (m + 1)) := by
                simp [Finset.sum_const, nsmul_eq_mul]
                ring
            _ ≤ K * (B d * (((m + 1 : ℕ) : ℝ) + 1) ^ d * ρ ^ (m + 1)) :=
                mul_le_mul_of_nonneg_right hcard_le_K hBpow_nn
            _ = (K * B d) * (1 * (((m + 1 : ℕ) : ℝ) + 1) ^ d) * ρ ^ (m + 1) := by ring
            _ ≤ (K * B d) * ((((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 1) ^ d) *
                  ρ ^ (m + 1) := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hm1_ge (by positivity))
                    (mul_nonneg hK_nonneg hBd_pos.le))
                  (pow_nonneg hρ_pos.le (m + 1))
            _ = (K * B d) * (((m + 1 : ℕ) : ℝ) + 1) ^ (d + 1) * ρ ^ (m + 1) := by
                ring
            _ ≤ B (d + 1) * (((m + 1 : ℕ) : ℝ) + 1) ^ (d + 1) * ρ ^ (m + 1) := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (hB_step d).2 (by positivity))
                  (pow_nonneg hρ_pos.le (m + 1))
  refine ⟨B (Fintype.card ι), hB_pos (Fintype.card ι), fun k i j ↦ ?_⟩
  exact hmain (Fintype.card ι) i (Finset.card_le_univ (downstreamSet A i)) k j

/-- **Communicating-class spectral radius characterization**: for any entrywise nonnegative
matrix `A : Matrix ι ι ℝ`, its Perron root equals the supremum of the Perron roots of its
communicating-class principal submatrices. -/
theorem perronRoot_eq_selfCommMaxPerronRoot {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    A.perronRoot = A.selfCommMaxPerronRoot := by
  refine le_antisymm ?_ (selfCommMaxPerronRoot_le_perronRoot hA)
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [perronRoot_eq_zero_of_isEmpty]
    exact selfCommMaxPerronRoot_nonneg A
  · refine le_of_forall_gt_imp_ge_of_dense fun θ hθ ↦ ?_
    have hθ_pos : 0 < θ := (selfCommMaxPerronRoot_nonneg A).trans_lt hθ
    set ρ : ℝ := (A.selfCommMaxPerronRoot + θ) / 2 with hρ_def
    have hnn := selfCommMaxPerronRoot_nonneg A
    have hρ_pos : 0 < ρ := by linarith [hρ_def]
    have hρ_gt : A.selfCommMaxPerronRoot < ρ := by linarith [hρ_def]
    have hρ_lt : ρ < θ := by linarith [hρ_def]
    set ρ' : ℝ := (ρ + θ) / 2 with hρ'_def
    have hρ'_gt : ρ < ρ' := by linarith [hρ'_def]
    have hρ'_lt : ρ' < θ := by linarith [hρ'_def]
    have hρ'_pos : 0 < ρ' := hρ_pos.trans hρ'_gt
    obtain ⟨C, hC_pos, hpoly⟩ := exists_pow_le_poly_mul_pow hA hρ_pos hρ_gt
    have hratio_gt : 1 < ρ' / ρ := (one_lt_div hρ_pos).mpr hρ'_gt
    have hdiv_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (Fintype.card ι) / (ρ' / ρ) ^ k)
        atTop (𝓝 0) := by
      have h1 := (tendsto_pow_const_div_const_pow_of_one_lt (Fintype.card ι) hratio_gt).comp
        (tendsto_add_atTop_nat 1)
      have h2 := h1.const_mul (ρ' / ρ)
      rw [mul_zero] at h2
      refine h2.congr fun k ↦ ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ']
      field_simp [(div_pos hρ'_pos hρ_pos).ne']
    obtain ⟨D, hD⟩ := (hdiv_lim.isBoundedUnder_le).bddAbove_range
    have hD_nonneg : 0 ≤ D := by
      have := hD ⟨0, rfl⟩
      simp only [Nat.cast_zero, zero_add, one_pow, pow_zero, div_one] at this
      exact zero_le_one.trans this
    let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
    have hnorm_bound : ∀ k : ℕ, ‖(A.map Complex.ofReal) ^ k‖ ≤
        ((Fintype.card ι : ℝ) * C * D) * ρ' ^ k := by
      intro k
      have hAm_nn : ∀ i j, 0 ≤ (A ^ k) i j := pow_apply_nonneg hA k
      rw [map_ofReal_pow_eq, linfty_opNorm_map_ofReal_eq_sup'_of_nonneg hAm_nn]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hpoly_k : ((k : ℝ) + 1) ^ (Fintype.card ι) * ρ ^ k ≤ D * ρ' ^ k := by
        have hDk := hD ⟨k, rfl⟩
        have hpow_pos : 0 < (ρ' / ρ) ^ k := pow_pos (div_pos hρ'_pos hρ_pos) k
        have h1 : ((k : ℝ) + 1) ^ (Fintype.card ι) ≤ D * (ρ' / ρ) ^ k :=
          (div_le_iff₀ hpow_pos).mp hDk
        calc ((k : ℝ) + 1) ^ (Fintype.card ι) * ρ ^ k
            ≤ (D * (ρ' / ρ) ^ k) * ρ ^ k := mul_le_mul_of_nonneg_right h1 (pow_nonneg hρ_pos.le k)
          _ = D * ρ' ^ k := by
              rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero k hρ_pos.ne')]
      calc ∑ j : ι, (A ^ k) i j
          ≤ ∑ _j : ι, C * ((k : ℝ) + 1) ^ (Fintype.card ι) * ρ ^ k :=
            Finset.sum_le_sum fun j _ ↦ hpoly k i j
        _ = (Fintype.card ι : ℝ) * (C * (((k : ℝ) + 1) ^ (Fintype.card ι) * ρ ^ k)) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ (Fintype.card ι : ℝ) * (C * (D * ρ' ^ k)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpoly_k hC_pos.le) (Nat.cast_nonneg _)
        _ = ((Fintype.card ι : ℝ) * C * D) * ρ' ^ k := by ring
    have hg_le : gelfandRadius (A.map Complex.ofReal) ≤ ρ' :=
      gelfandRadius_le_of_bound hρ'_pos.le hnorm_bound
    rw [perronRoot_eq_gelfandRadius]
    exact hg_le.trans hρ'_lt.le

/-- Every nonnegative matrix with strictly positive Perron root admits at least one basic
communicating class. -/
theorem exists_isBasicClass_of_nonneg_of_perronRoot_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hρ : 0 < A.perronRoot) :
    ∃ J : Set ι, IsBasicClass A J := by
  have hex : ∃ J : Set ι, IsCommunicatingClass A J := by
    by_contra hno
    have hempty : { r : ℝ | ∃ J : Set ι, IsCommunicatingClass A J ∧
        ∀ [Fintype J], perronRoot (submatrixClass A J) = r } = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨J, hJ, _⟩
      exact hno ⟨J, hJ⟩
    have h0 : A.selfCommMaxPerronRoot = 0 := by
      rw [selfCommMaxPerronRoot_def, hempty, Real.sSup_empty]
    rw [perronRoot_eq_selfCommMaxPerronRoot hA, h0] at hρ
    exact lt_irrefl 0 hρ
  obtain ⟨J, hJ, hmax⟩ := exists_isCommunicatingClass_perronRoot_eq_selfCommMaxPerronRoot hex
  refine ⟨J, hJ, fun {inst} ↦ ?_⟩
  rw [hmax, ← perronRoot_eq_selfCommMaxPerronRoot hA]

end SelfCommMax

/-! ### 4. Inessential classes and Rached–Alajaji–Campbell (2001) characterization -/

section InessentialReach

/-- A subset `I ⊆ ι` is an inessential class of `A` if either `I` is a non-closed communicating
class (some `x ∈ I` has one-way access to some `y`) or `I = {x}` is a singleton
non-self-communicating state (`¬ HasAccess A x x`). -/
def IsInessentialClass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (I : Set ι) : Prop :=
  (IsCommunicatingClass A I ∧ ∃ x ∈ I, ∃ y, HasAccess A x y ∧ ¬ HasAccess A y x) ∨
    (∃ x, I = {x} ∧ ¬ HasAccess A x x)

theorem isInessentialClass_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (I : Set ι) :
    IsInessentialClass A I ↔
      (IsCommunicatingClass A I ∧ ∃ x ∈ I, ∃ y, HasAccess A x y ∧ ¬ HasAccess A y x) ∨
        (∃ x, I = {x} ∧ ¬ HasAccess A x x) := Iff.rfl

@[simp, grind =]
theorem isInessentialClass_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Set ι) :
    IsInessentialClass (0 : Matrix ι ι ℝ) I ↔ ∃ x, I = {x} := by
  rw [isInessentialClass_def]
  have hno_acc : ∀ x y : ι, ¬ HasAccess (0 : Matrix ι ι ℝ) x y := by
    rintro x y ⟨m, hm1, hm⟩
    rw [zero_pow (by omega)] at hm
    simp at hm
  have hno_comm : ¬ IsCommunicatingClass (0 : Matrix ι ι ℝ) I := by
    intro hI
    obtain ⟨i, hi⟩ := hI.1
    exact hno_acc i i (hI.2.1 i hi i hi).1
  simp [hno_comm, hno_acc]

/-- An irreducible matrix on a nonempty finite index type has no inessential classes. -/
theorem not_isInessentialClass_of_isIrreducible {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) (I : Set ι) :
    ¬ IsInessentialClass A I := by
  rw [isInessentialClass_def]
  rintro (⟨_, x, _, y, _, hnyx⟩ | ⟨x, _, hnxx⟩)
  · exact hnyx (hA.hasAccess y x)
  · exact hnxx (hA.hasAccess x x)

/-- The supremum of the Perron roots `perronRoot (submatrixClass A J)` over communicating classes
`J` accessible from at least one inessential class `I` of `A` (and `0` when no such pair exists).
-/
noncomputable def inessentialReachMaxPerronRoot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ℝ :=
  sSup { r : ℝ | ∃ I J : Set ι, IsInessentialClass A I ∧ IsCommunicatingClass A J ∧
    (∃ x ∈ I, ∃ y ∈ J, HasAccess A x y) ∧
    ∀ [Fintype J], perronRoot (submatrixClass A J) = r }

theorem inessentialReachMaxPerronRoot_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    inessentialReachMaxPerronRoot A =
      sSup { r : ℝ | ∃ I J : Set ι, IsInessentialClass A I ∧ IsCommunicatingClass A J ∧
        (∃ x ∈ I, ∃ y ∈ J, HasAccess A x y) ∧
        ∀ [Fintype J], perronRoot (submatrixClass A J) = r } := rfl

private lemma bddAbove_inessentialReachMaxPerronRoot_set {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    BddAbove { r : ℝ | ∃ I J : Set ι, IsInessentialClass A I ∧ IsCommunicatingClass A J ∧
      (∃ x ∈ I, ∃ y ∈ J, HasAccess A x y) ∧
      ∀ [Fintype J], perronRoot (submatrixClass A J) = r } := by
  refine (bddAbove_selfCommMaxPerronRoot_set A).mono ?_
  rintro r ⟨I, J, _, hJ, _, hr⟩
  exact ⟨J, hJ, hr⟩

/-- `inessentialReachMaxPerronRoot A` is always nonnegative. -/
theorem inessentialReachMaxPerronRoot_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : 0 ≤ inessentialReachMaxPerronRoot A := by
  rw [inessentialReachMaxPerronRoot_def]
  refine Real.sSup_nonneg ?_
  rintro r ⟨_, J, _, _, _, hJ⟩
  have : Fintype J := Fintype.ofFinite J
  rw [← hJ]
  exact perronRoot_nonneg _

/-- If a communicating class `J` is accessible from an inessential class `I`, then
`perronRoot (submatrixClass A J) ≤ inessentialReachMaxPerronRoot A`. -/
theorem perronRoot_submatrixClass_le_inessentialReachMaxPerronRoot {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) {I J : Set ι}
    (hI : IsInessentialClass A I) (hJ : IsCommunicatingClass A J)
    {x y : ι} (hx : x ∈ I) (hy : y ∈ J) (hxy : HasAccess A x y) [Fintype J] :
    perronRoot (submatrixClass A J) ≤ inessentialReachMaxPerronRoot A := by
  rw [inessentialReachMaxPerronRoot_def]
  refine le_csSup (bddAbove_inessentialReachMaxPerronRoot_set A)
    ⟨I, J, hI, hJ, ⟨x, hx, y, hy, hxy⟩, ?_⟩
  intro inst
  convert rfl

/-- Every inessential-reachable communicating class contributes to `selfCommMaxPerronRoot A`, so
`inessentialReachMaxPerronRoot A ≤ selfCommMaxPerronRoot A`. -/
theorem inessentialReachMaxPerronRoot_le_selfCommMaxPerronRoot {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) :
    inessentialReachMaxPerronRoot A ≤ selfCommMaxPerronRoot A := by
  rw [inessentialReachMaxPerronRoot_def]
  refine Real.sSup_le ?_ (selfCommMaxPerronRoot_nonneg A)
  rintro r ⟨_, J, _, hJ, _, hr⟩
  have : Fintype J := Fintype.ofFinite J
  rw [← hr]
  exact perronRoot_submatrixClass_le_selfCommMaxPerronRoot A hJ

@[simp, grind =]
theorem inessentialReachMaxPerronRoot_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    inessentialReachMaxPerronRoot (0 : Matrix ι ι ℝ) = 0 := by
  refine le_antisymm ?_ (inessentialReachMaxPerronRoot_nonneg _)
  exact (inessentialReachMaxPerronRoot_le_selfCommMaxPerronRoot 0).trans_eq
    selfCommMaxPerronRoot_zero

/-- For any irreducible matrix on a nonempty finite type, `inessentialReachMaxPerronRoot A = 0`. -/
theorem inessentialReachMaxPerronRoot_eq_zero_of_isIrreducible {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    inessentialReachMaxPerronRoot A = 0 := by
  rw [inessentialReachMaxPerronRoot_def]
  have hempty : { r : ℝ | ∃ I J : Set ι, IsInessentialClass A I ∧ IsCommunicatingClass A J ∧
      (∃ x ∈ I, ∃ y ∈ J, HasAccess A x y) ∧
      ∀ [Fintype J], perronRoot (submatrixClass A J) = r } = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨I, _, hI, _⟩
    exact not_isInessentialClass_of_isIrreducible hA I hI
  rw [hempty, Real.sSup_empty]

/-- **Rached–Alajaji–Campbell (2001) essential / inessential class maximum**: for any entrywise
nonnegative matrix `A`,
`max A.selfCommMaxPerronRoot A.inessentialReachMaxPerronRoot = A.perronRoot`. -/
theorem perronRoot_eq_max_selfComm_inessentialReach {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    max A.selfCommMaxPerronRoot A.inessentialReachMaxPerronRoot = A.perronRoot := by
  rw [max_eq_left (inessentialReachMaxPerronRoot_le_selfCommMaxPerronRoot A)]
  exact (perronRoot_eq_selfCommMaxPerronRoot hA).symm

/-- For an entrywise nonnegative matrix `A` with `0 < A.perronRoot` and a strictly positive vector
`s`, the logarithmic growth rate of `s ⬝ᵥ (A ^ (n - 1) *ᵥ 1)` equals
`Real.log (max A.selfCommMaxPerronRoot A.inessentialReachMaxPerronRoot)`. -/
theorem tendsto_inv_mul_log_dotProduct_pow_mulVec_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hρ : 0 < A.perronRoot)
    {s : ι → ℝ} (hs : ∀ i, 0 < s i) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (s ⬝ᵥ (A ^ (n - 1) *ᵥ 1)))
      atTop
      (𝓝 (Real.log (max A.selfCommMaxPerronRoot A.inessentialReachMaxPerronRoot))) := by
  have _ : Nonempty ι := nonempty_of_perronRoot_pos hρ
  rw [perronRoot_eq_max_selfComm_inessentialReach hA]
  exact tendsto_inv_mul_log_dotProduct_pow_mulVec hA hρ hs (fun _ ↦ zero_lt_one)

end InessentialReach

/-! ### 5. Concrete `Fin 2` witnesses -/

section Witnesses

private lemma pow_fin_two_upper_apply_one_zero (k : ℕ) :
    ((Matrix.of ![![(2 : ℝ), 1], ![0, 3]]) ^ k) 1 0 = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h0 : ((Matrix.of ![![(2 : ℝ), 1], ![0, 3]]) ^ k) 1 0 = 0 := ih
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    simp [h0]

/-- The upper-triangular reducible matrix `[[2, 1], [0, 3]]` has Perron root `3`. -/
theorem perronRoot_fin_two_upper :
    perronRoot (Matrix.of ![![(2 : ℝ), 1], ![0, 3]]) = 3 := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![0, 3]]
  have hnn : ∀ i j, 0 ≤ A i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [A]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun θ hθ ↦ ?_
    have hrow : ∀ i : Fin 2, ∑ j : Fin 2, (A ^ 1) i j < θ := fun i ↦ by
      fin_cases i <;> norm_num [A, Fin.sum_univ_two] <;> linarith
    simpa using (perronRoot_lt_of_pow_rowSum_lt hnn Nat.one_pos hrow).le
  · refine le_perronRoot_of_le_rowSum hnn (by norm_num) fun i ↦ ?_
    fin_cases i <;> norm_num [A, Fin.sum_univ_two]

/-- The upper-triangular matrix `[[2, 1], [0, 3]]` has `selfCommMaxPerronRoot = 3`. -/
theorem selfCommMaxPerronRoot_fin_two_upper :
    selfCommMaxPerronRoot (Matrix.of ![![(2 : ℝ), 1], ![0, 3]]) = 3 := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![0, 3]]
  have hnn : ∀ i j, 0 ≤ A i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [A]
  rw [← perronRoot_eq_selfCommMaxPerronRoot hnn, perronRoot_fin_two_upper]

/-- The upper-triangular matrix `[[2, 1], [0, 3]]` has `inessentialReachMaxPerronRoot = 3`. -/
theorem inessentialReachMaxPerronRoot_fin_two_upper :
    inessentialReachMaxPerronRoot (Matrix.of ![![(2 : ℝ), 1], ![0, 3]]) = 3 := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![0, 3]]
  have hno10 : ¬ HasAccess A 1 0 := by
    rintro ⟨m, _, hm⟩
    rw [pow_fin_two_upper_apply_one_zero m] at hm
    exact lt_irrefl 0 hm
  have hacc00 : HasAccess A 0 0 := hasAccess_of_pos (by simp [A])
  have hacc01 : HasAccess A 0 1 := hasAccess_of_pos (by simp [A])
  have hacc11 : HasAccess A 1 1 := hasAccess_of_pos (by simp [A])
  have hJ0 : IsCommunicatingClass A ({0} : Set (Fin 2)) := by
    refine ⟨⟨0, rfl⟩, fun a ha b hb ↦ ?_, fun a ha k hk hcomm ↦ ?_⟩
    · rw [Set.mem_singleton_iff] at ha hb; subst ha; subst hb; exact ⟨hacc00, hacc00⟩
    · rw [Set.mem_singleton_iff] at ha; subst ha
      fin_cases k
      · exact hk rfl
      · exact hno10 hcomm.2
  have hJ1 : IsCommunicatingClass A ({1} : Set (Fin 2)) := by
    refine ⟨⟨1, rfl⟩, fun a ha b hb ↦ ?_, fun a ha k hk hcomm ↦ ?_⟩
    · rw [Set.mem_singleton_iff] at ha hb; subst ha; subst hb; exact ⟨hacc11, hacc11⟩
    · rw [Set.mem_singleton_iff] at ha; subst ha
      fin_cases k
      · exact hno10 hcomm.1
      · exact hk rfl
  have hI0 : IsInessentialClass A ({0} : Set (Fin 2)) :=
    Or.inl ⟨hJ0, 0, rfl, 1, hacc01, hno10⟩
  have h3_le : 3 ≤ inessentialReachMaxPerronRoot A := by
    have _ : Fintype ({1} : Set (Fin 2)) := Fintype.ofFinite _
    have hsub3 : perronRoot (submatrixClass A {1}) = 3 := by
      have h11 : A 1 1 = 3 := by simp [A]
      simpa [h11] using perronRoot_submatrixClass_singleton (A := A) (x := 1) (by simp [A])
    rw [← hsub3]
    exact perronRoot_submatrixClass_le_inessentialReachMaxPerronRoot A hI0 hJ1 rfl rfl hacc01
  have hle3 : inessentialReachMaxPerronRoot A ≤ 3 :=
    (inessentialReachMaxPerronRoot_le_selfCommMaxPerronRoot A).trans_eq
      selfCommMaxPerronRoot_fin_two_upper
  exact le_antisymm hle3 h3_le

/-- For `A = [[2, 1], [0, 3]]` and strictly positive `s, v`, `(n : ℝ)⁻¹ * Real.log (s ⬝ᵥ
(A ^ (n - 1) *ᵥ v))` converges to `Real.log 3`. -/
theorem tendsto_inv_mul_log_fin_two_upper {s v : Fin 2 → ℝ}
    (hs : ∀ i, 0 < s i) (hv : ∀ i, 0 < v i) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        Real.log (s ⬝ᵥ ((Matrix.of ![![(2 : ℝ), 1], ![0, 3]]) ^ (n - 1) *ᵥ v)))
      atTop (𝓝 (Real.log 3)) := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![0, 3]]
  have hnn : ∀ i j, 0 ≤ A i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hρ : 0 < A.perronRoot := by
    rw [perronRoot_fin_two_upper]
    norm_num
  have hlim := tendsto_inv_mul_log_dotProduct_pow_mulVec hnn hρ hs hv
  rwa [perronRoot_fin_two_upper] at hlim

/-- Sharpness witness: the nilpotent matrix `[[0, 1], [0, 0]]` has `selfCommMaxPerronRoot = 0`.
-/
theorem selfCommMaxPerronRoot_fin_two_nilpotent :
    selfCommMaxPerronRoot (Matrix.of ![![(0 : ℝ), 1], ![0, 0]]) = 0 := by
  set N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![0, 0]]
  have hnn : ∀ i j, 0 ≤ N i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [N]
  rw [← perronRoot_eq_selfCommMaxPerronRoot hnn, perronRoot_fin_two_nilpotent]

/-- Sharpness witness: the nilpotent matrix `[[0, 1], [0, 0]]` has
`inessentialReachMaxPerronRoot = 0`. -/
theorem inessentialReachMaxPerronRoot_fin_two_nilpotent :
    inessentialReachMaxPerronRoot (Matrix.of ![![(0 : ℝ), 1], ![0, 0]]) = 0 :=
  le_antisymm
    ((inessentialReachMaxPerronRoot_le_selfCommMaxPerronRoot _).trans_eq
      selfCommMaxPerronRoot_fin_two_nilpotent)
    (inessentialReachMaxPerronRoot_nonneg _)

/-- The diagonal matrix `[[3, 0], [0, 2]]` has `perronRoot = 3`. -/
theorem perronRoot_fin_two_diag_three_two :
    perronRoot (Matrix.of ![![(3 : ℝ), 0], ![0, 2]]) = 3 := by
  set D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ), 0], ![0, 2]]
  have hnn : ∀ i j, 0 ≤ D i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [D]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun θ hθ ↦ ?_
    have hrow : ∀ i : Fin 2, ∑ j : Fin 2, (D ^ 1) i j < θ := fun i ↦ by
      fin_cases i <;> norm_num [D, Fin.sum_univ_two] <;> linarith
    simpa using (perronRoot_lt_of_pow_rowSum_lt hnn Nat.one_pos hrow).le
  · have hD0 : perronRoot (submatrixClass D {0}) = 3 := by
      have h00 : D 0 0 = 3 := by simp [D]
      simpa [h00] using perronRoot_submatrixClass_singleton (A := D) (x := 0) (by simp [D])
    exact hD0 ▸ perronRoot_submatrixClass_le hnn {0}

/-- The diagonal matrix `[[3, 0], [0, 2]]` has `selfCommMaxPerronRoot = 3`. -/
theorem selfCommMaxPerronRoot_fin_two_diag_three_two :
    selfCommMaxPerronRoot (Matrix.of ![![(3 : ℝ), 0], ![0, 2]]) = 3 := by
  set D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ), 0], ![0, 2]]
  have hnn : ∀ i j, 0 ≤ D i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [D]
  rw [← perronRoot_eq_selfCommMaxPerronRoot hnn, perronRoot_fin_two_diag_three_two]

/-- Sharpness witness: the diagonal matrix `[[3, 0], [0, 2]]` has no inessential classes, so
`inessentialReachMaxPerronRoot = 0` while `selfCommMaxPerronRoot = 3 = perronRoot`. -/
theorem inessentialReachMaxPerronRoot_fin_two_diag_three_two :
    inessentialReachMaxPerronRoot (Matrix.of ![![(3 : ℝ), 0], ![0, 2]]) = 0 := by
  set D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ), 0], ![0, 2]]
  have hpow_diag : ∀ k : ℕ, ∀ i j : Fin 2, i ≠ j → (D ^ k) i j = 0 := by
    intro k
    induction k with
    | zero => intro i j hij; simp [hij]
    | succ k ih =>
      intro i j hij
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp [D, ih 0 1 (by decide)]
      · simp [D, ih 1 0 (by decide)]
      · exact absurd rfl hij
  have hno_acc : ∀ x y : Fin 2, HasAccess D x y → x = y := by
    rintro x y ⟨m, _, hm⟩
    by_contra hne
    rw [hpow_diag m x y hne] at hm
    exact lt_irrefl 0 hm
  have hself : ∀ x : Fin 2, HasAccess D x x := fun x ↦ by
    fin_cases x <;> exact hasAccess_of_pos (by simp [D])
  have hno_iness : ∀ I : Set (Fin 2), ¬ IsInessentialClass D I := by
    intro I hI
    rw [isInessentialClass_def] at hI
    rcases hI with ⟨_, x, _, y, hxy, hnyx⟩ | ⟨x, _, hnxx⟩
    · obtain rfl := hno_acc x y hxy
      exact hnyx hxy
    · exact hnxx (hself x)
  rw [inessentialReachMaxPerronRoot_def]
  have hempty : { r : ℝ | ∃ I J : Set (Fin 2), IsInessentialClass D I ∧
      IsCommunicatingClass D J ∧ (∃ x ∈ I, ∃ y ∈ J, HasAccess D x y) ∧
      ∀ [Fintype J], perronRoot (submatrixClass D J) = r } = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨I, _, hI, _⟩
    exact hno_iness I hI
  rw [hempty, Real.sSup_empty]

end Witnesses

end Matrix
