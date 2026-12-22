module

public import PaperLib.Analysis.Polynomial.Norm
public import TauCeti.NumberTheory.Height.MahlerMeasure

import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Mahler's Discriminant, Resultant, and Root-Separation Inequalities

Hadamard's determinant inequality in row and column $\ell^2$ form over $\mathbb{C}$, weighted and
differenced Vandermonde–Hadamard bounds, Mahler's 1964 discriminant inequality and conjugate root
separation, the polynomial $\ell^2$ coefficient norm with its Sylvester–Hadamard resultant bound,
Mahler-measure resultant bounds, and universal separation of distinct algebraic complex numbers.

## Main declarations

* `Matrix.norm_det_le_prod_col_l2`, `Matrix.norm_det_le_prod_row_l2`,
  `Matrix.norm_det_sq_le_prod_row_sum_sq`: Hadamard's determinant inequality over $\mathbb{C}$.
* `Matrix.prod_norm_sub_le_vandermonde_hadamard`, `Matrix.prod_norm_sub_sq_le_vandermonde_hadamard`,
  `Matrix.three_mul_max_sq_mul_prod_norm_sub_sq_le`,
  `Matrix.sqrt_three_mul_max_mul_prod_norm_sub_le`: Vandermonde–Hadamard inequalities.
* `Polynomial.norm_discr_le_natDegree_pow_mul_mahlerMeasure_pow`,
  `Polynomial.three_mul_norm_discr_mul_max_sq_le`, `Polynomial.mahler_root_separation_of_int`,
  `Polynomial.mahler_root_separation_of_int_unweighted`,
  `TauCeti.mahler_conjugate_separation_absMulHeight₁`: Mahler's discriminant and root separation.
* `Polynomial.l2Norm`, `Polynomial.mahlerMeasure_le_l2Norm`,
  `Polynomial.norm_resultant_le_l2Norm_pow`, `Polynomial.norm_resultant_eq_prod_roots_sub`,
  `Polynomial.norm_resultant_le_two_pow_mul_mahlerMeasure_pow`,
  `Polynomial.norm_resultant_mul_max_le_mahlerMeasure_pow_mul_norm_sub`: resultant bounds.
* `TauCeti.norm_sub_ge_of_minpoly_ne`, `TauCeti.norm_sub_ge_absMulHeight₁_of_minpoly_ne`,
  `TauCeti.mahler_nonconjugate_rhs_eq_absMulHeight₁`,
  `TauCeti.norm_sub_ge_min_of_isAlgebraic_ne`, `TauCeti.norm_sub_ge_of_isAlgebraic_ne`:
  algebraic number separation, with sharpness witnesses
  `Polynomial.norm_discr_X_sq_sub_one_eq_mahler_bound` and
  `Polynomial.norm_resultant_X_sub_one_X_add_one_eq_mahler_bound`.

## References

* Mrityunjoy Charan, Jaban Meher, Siddhi Pathak, *Variant of Ramanujan polynomials and a
  conjecture of Maji & Sarkar*, arXiv:2507.12080 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset Matrix NumberField Polynomial

namespace Matrix

section Hadamard
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Hadamard's determinant inequality in column $\ell^2$ form for complex matrices. -/
theorem norm_det_le_prod_col_l2 (A : Matrix ι ι ℂ) :
    ‖A.det‖ ≤ ∏ j, Real.sqrt (∑ i, ‖A i j‖ ^ 2) := by
  let v : ι → EuclideanSpace ℂ ι := fun j ↦ WithLp.toLp 2 (A · j)
  have hdet : (EuclideanSpace.basisFun ι ℂ).toBasis.det v = A.det := by
    rw [Module.Basis.det_apply]; congr 1
  have h := (EuclideanSpace.basisFun ι ℂ).norm_det_le_prod_norm v
  exact (hdet ▸ h).trans_eq (prod_congr rfl fun j _ ↦ by simp [v, EuclideanSpace.norm_eq])

/-- Hadamard's determinant inequality in row $\ell^2$ form for complex matrices. -/
theorem norm_det_le_prod_row_l2 (A : Matrix ι ι ℂ) :
    ‖A.det‖ ≤ ∏ i, Real.sqrt (∑ j, ‖A i j‖ ^ 2) := by
  simpa [det_transpose] using norm_det_le_prod_col_l2 Aᵀ

/-- Squared Hadamard row inequality for complex matrices. -/
theorem norm_det_sq_le_prod_row_sum_sq (A : Matrix ι ι ℂ) :
    ‖A.det‖ ^ 2 ≤ ∏ i, ∑ j, ‖A i j‖ ^ 2 := by
  have hrow := norm_det_le_prod_row_l2 A
  calc ‖A.det‖ ^ 2
      ≤ (∏ i, Real.sqrt (∑ j, ‖A i j‖ ^ 2)) ^ 2 := by gcongr
    _ = ∏ i, Real.sqrt (∑ j, ‖A i j‖ ^ 2) ^ 2 := by rw [← prod_pow]
    _ = ∏ i, ∑ j, ‖A i j‖ ^ 2 :=
        prod_congr rfl fun i _ ↦ Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)

end Hadamard

section Vandermonde

private lemma norm_det_vandermonde {n : ℕ} (z : Fin n → ℂ) :
    ‖(vandermonde z).det‖ = ∏ i : Fin n, ∏ j ∈ Ioi i, ‖z i - z j‖ := by
  rw [det_vandermonde, norm_prod]
  exact prod_congr rfl fun i _ ↦ by
    rw [norm_prod]; exact prod_congr rfl fun j _ ↦ norm_sub_rev (z j) (z i)

private lemma rescaled_vandermonde_row_sum_sq_le {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    ∑ k : Fin n, ‖((max 1 ‖z i‖ : ℝ) : ℂ)⁻¹ ^ (n - 1) * z i ^ (k : ℕ)‖ ^ 2 ≤ n := by
  let w : ℝ := max 1 ‖z i‖
  have hw1 : 1 ≤ w := le_max_left 1 ‖z i‖
  have hwpos : 0 < w := zero_lt_one.trans_le hw1
  calc ∑ k : Fin n, ‖(w : ℂ)⁻¹ ^ (n - 1) * z i ^ (k : ℕ)‖ ^ 2
      ≤ ∑ _k : Fin n, (1 : ℝ) := sum_le_sum fun k _ ↦ by
        have hk : (k : ℕ) ≤ n - 1 := by have := k.isLt; omega
        have hle1 : ‖(w : ℂ)⁻¹ ^ (n - 1) * z i ^ (k : ℕ)‖ ≤ 1 := by
          rw [show ‖(w : ℂ)⁻¹ ^ (n - 1) * z i ^ (k : ℕ)‖ = w⁻¹ ^ (n - 1) * ‖z i‖ ^ (k : ℕ) by
            simp [Complex.norm_real, abs_of_pos hwpos]]
          calc w⁻¹ ^ (n - 1) * ‖z i‖ ^ (k : ℕ)
              ≤ w⁻¹ ^ (n - 1) * w ^ (k : ℕ) := by gcongr; exact le_max_right 1 _
            _ ≤ w⁻¹ ^ (n - 1) * w ^ (n - 1) := by gcongr
            _ = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hwpos.ne')]
        simpa using pow_le_pow_left₀ (norm_nonneg _) hle1 2
    _ = n := by simp

/-- Weighted Vandermonde–Hadamard inequality: for every $n \ge 0$ and $z \in \mathbb{C}^n$,
$\prod_{i < j} |z_i - z_j| \le n^{n/2} \prod_i \max(1, |z_i|)^{n - 1}$. -/
theorem prod_norm_sub_le_vandermonde_hadamard {n : ℕ} (z : Fin n → ℂ) :
    ∏ i : Fin n, ∏ j ∈ Ioi i, ‖z i - z j‖ ≤
      (n : ℝ) ^ ((n : ℝ) / 2) * ∏ i : Fin n, max 1 ‖z i‖ ^ (n - 1) := by
  rcases eq_or_ne n 0 with rfl | _
  · simp
  let w : Fin n → ℝ := fun i ↦ max 1 ‖z i‖
  have hwpos : ∀ i, 0 < w i := fun i ↦ zero_lt_one.trans_le (le_max_left 1 ‖z i‖)
  let W : Matrix (Fin n) (Fin n) ℂ := .of fun i k ↦ ((w i : ℂ)⁻¹) ^ (n - 1) * z i ^ (k : ℕ)
  have hV : vandermonde z = .of fun i k ↦ (w i : ℂ) ^ (n - 1) * W i k := by
    ext i k
    have hwc : (w i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hwpos i).ne'
    simp [W, vandermonde_apply, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ hwc)]
  have hdet : ‖(vandermonde z).det‖ = (∏ i, w i ^ (n - 1)) * ‖W.det‖ := by
    rw [hV, det_mul_column, norm_mul, norm_prod]
    exact congrArg (· * ‖W.det‖) (prod_congr rfl fun i _ ↦ by
      simp [Complex.norm_real, abs_of_pos (hwpos i)])
  have hWdet : ‖W.det‖ ≤ (n : ℝ) ^ ((n : ℝ) / 2) := by
    calc ‖W.det‖
        ≤ ∏ i : Fin n, Real.sqrt (∑ k : Fin n, ‖W i k‖ ^ 2) := norm_det_le_prod_row_l2 W
      _ ≤ ∏ _i : Fin n, Real.sqrt n := prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _) fun i _ ↦
          Real.sqrt_le_sqrt (rescaled_vandermonde_row_sum_sq_le z i)
      _ = Real.sqrt n ^ n := by simp
      _ = (n : ℝ) ^ ((n : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n),
            one_div_mul_eq_div]
  rw [← norm_det_vandermonde, hdet, mul_comm]; gcongr

/-- Squared weighted Vandermonde–Hadamard inequality: for every $n \ge 0$ and $z \in \mathbb{C}^n$,
$\prod_{i < j} |z_i - z_j|^2 \le n^n \prod_i \max(1, |z_i|)^{2n - 2}$. -/
theorem prod_norm_sub_sq_le_vandermonde_hadamard {n : ℕ} (z : Fin n → ℂ) :
    ∏ i : Fin n, ∏ j ∈ Ioi i, ‖z i - z j‖ ^ 2 ≤
      (n : ℝ) ^ n * ∏ i : Fin n, max 1 ‖z i‖ ^ (2 * n - 2) := by
  rcases eq_or_ne n 0 with rfl | _
  · simp
  have h1 := prod_norm_sub_le_vandermonde_hadamard z
  have hsq : (∏ i : Fin n, ∏ j ∈ Ioi i, ‖z i - z j‖) ^ 2 ≤
      ((n : ℝ) ^ ((n : ℝ) / 2) * ∏ i : Fin n, max 1 ‖z i‖ ^ (n - 1)) ^ 2 := by gcongr
  have hlhs : (∏ i : Fin n, ∏ j ∈ Ioi i, ‖z i - z j‖) ^ 2 =
      ∏ i : Fin n, ∏ j ∈ Ioi i, ‖z i - z j‖ ^ 2 := by
    rw [← prod_pow]; exact prod_congr rfl fun i _ ↦ (prod_pow _ 2 _).symm
  have hn_pow : ((n : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (n : ℝ) ^ n := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg n)]
    push_cast; rw [div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  have hexp : (n - 1) * 2 = 2 * n - 2 := by omega
  have hrhs_prod : (∏ i : Fin n, max 1 ‖z i‖ ^ (n - 1)) ^ 2 =
      ∏ i : Fin n, max 1 ‖z i‖ ^ (2 * n - 2) := by
    rw [← prod_pow]; exact prod_congr rfl fun i _ ↦ by rw [← pow_mul, hexp]
  rwa [hlhs, mul_pow, hn_pow, hrhs_prod] at hsq

private lemma sum_fin_sq_mul_three_le_cube {n : ℕ} (hn : 2 ≤ n) :
    3 * ∑ k : Fin n, ((k : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
  have hsum : ∀ m : ℕ, 6 * ∑ k ∈ range m, (k : ℝ) ^ 2 =
      (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ) ^ 2)]
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [hsum n]

private lemma exists_perm_zero_one {n : ℕ} (hn : 2 ≤ n) {a b : Fin n} (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin n), σ ⟨0, by omega⟩ = a ∧ σ ⟨1, by omega⟩ = b := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let τ₁ := Equiv.swap i₀ a
  let τ₂ := Equiv.swap i₁ (τ₁ b)
  refine ⟨τ₂.trans τ₁, ?_, by change τ₁ (τ₂ i₁) = b; simp [τ₁, τ₂]⟩
  have hb : τ₁ b ≠ i₀ := fun h ↦ hab (by simpa [τ₁] using (congrArg τ₁ h).symm)
  change τ₁ (τ₂ i₀) = a
  rw [Equiv.swap_apply_of_ne_of_ne (by simp [i₀, i₁, Fin.ext_iff]) hb.symm]; simp [τ₁]

private lemma vandermonde_diff_ordered {n : ℕ} (hn : 2 ≤ n) (u : Fin n → ℂ)
    (hu : ‖u ⟨1, by omega⟩‖ ≤ ‖u ⟨0, by omega⟩‖) :
    3 * max 1 ‖u ⟨0, by omega⟩‖ ^ 2 * ‖(vandermonde u).det‖ ^ 2 ≤
      (n : ℝ) ^ (n + 2) * ‖u ⟨0, by omega⟩ - u ⟨1, by omega⟩‖ ^ 2 *
        ∏ i : Fin n, max 1 ‖u i‖ ^ (2 * n - 2) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let w : Fin n → ℝ := fun i ↦ max 1 ‖u i‖
  have hw1 : ∀ i, 1 ≤ w i := fun i ↦ le_max_left 1 ‖u i‖
  have hwpos : ∀ i, 0 < w i := fun i ↦ zero_lt_one.trans_le (hw1 i)
  let q : Fin n → ℂ := fun k ↦ ∑ l ∈ range (k : ℕ), u i₀ ^ l * u i₁ ^ ((k : ℕ) - 1 - l)
  let W : Matrix (Fin n) (Fin n) ℂ := .of fun i k ↦
    if i = i₀ then ((w i₀ : ℂ)⁻¹) ^ (n - 2) * q k else ((w i : ℂ)⁻¹) ^ (n - 1) * u i ^ (k : ℕ)
  let V₁ : Matrix (Fin n) (Fin n) ℂ :=
    (vandermonde u).updateRow i₀ ((vandermonde u) i₀ + (-1 : ℂ) • (vandermonde u) i₁)
  let scale : Fin n → ℂ := fun i ↦
    if i = i₀ then (u i₀ - u i₁) * (w i₀ : ℂ) ^ (n - 2) else (w i : ℂ) ^ (n - 1)
  have hV₁_eq : V₁ = .of fun i k ↦ scale i * W i k := by
    ext i k
    have hwc0 : (w i₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hwpos i₀).ne'
    have hwci : (w i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hwpos i).ne'
    by_cases hi : i = i₀
    · subst hi
      simp only [V₁, scale, W, updateRow_self, Pi.add_apply, Pi.smul_apply, vandermonde_apply,
        smul_eq_mul, of_apply, ↓reduceIte, inv_pow]
      have hgeom : (u i₀ - u i₁) * q k = u i₀ ^ (k : ℕ) - u i₁ ^ (k : ℕ) := by
        simpa [q, mul_comm] using geom_sum₂_mul (u i₀) (u i₁) (k : ℕ)
      calc u i₀ ^ (k : ℕ) + -1 * u i₁ ^ (k : ℕ)
          = (u i₀ - u i₁) * q k := by linear_combination -hgeom
        _ = (u i₀ - u i₁) * ((w i₀ : ℂ) ^ (n - 2) * (((w i₀ : ℂ) ^ (n - 2))⁻¹ * q k)) := by
            rw [mul_inv_cancel_left₀ (pow_ne_zero _ hwc0)]
        _ = (u i₀ - u i₁) * (w i₀ : ℂ) ^ (n - 2) * (((w i₀ : ℂ) ^ (n - 2))⁻¹ * q k) := by ring
    · simp only [V₁, scale, W, updateRow_ne hi, vandermonde_apply, of_apply, hi, ↓reduceIte,
        inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ hwci)]
  have hdetV₁ : V₁.det = (vandermonde u).det :=
    det_updateRow_add_smul_self (vandermonde u) hi₀₁ (-1)
  have hdet_scale : (vandermonde u).det = (∏ i, scale i) * W.det := by
    rw [← hdetV₁, hV₁_eq, det_mul_column]
  have hprod_norm : w i₀ * ‖∏ i, scale i‖ = ‖u i₀ - u i₁‖ * ∏ i, w i ^ (n - 1) := by
    rw [norm_prod, ← prod_erase_mul _ _ (mem_univ i₀), ← prod_erase_mul _ _ (mem_univ i₀)]
    have h1 : ∀ i ∈ univ.erase i₀, ‖scale i‖ = w i ^ (n - 1) := fun i hi ↦ by
      simp [scale, ne_of_mem_erase hi, Complex.norm_real, abs_of_pos (hwpos i)]
    have h0 : ‖scale i₀‖ = ‖u i₀ - u i₁‖ * w i₀ ^ (n - 2) := by
      simp [scale, Complex.norm_real, abs_of_pos (hwpos i₀)]
    have hexp : (n - 2) + 1 = n - 1 := by omega
    rw [prod_congr rfl h1, h0]
    calc w i₀ * ((∏ x ∈ univ.erase i₀, w x ^ (n - 1)) * (‖u i₀ - u i₁‖ * w i₀ ^ (n - 2)))
        = ‖u i₀ - u i₁‖ * ((∏ x ∈ univ.erase i₀, w x ^ (n - 1)) * (w i₀ ^ (n - 2) * w i₀)) := by
          ring
      _ = ‖u i₀ - u i₁‖ * ((∏ x ∈ univ.erase i₀, w x ^ (n - 1)) * w i₀ ^ (n - 1)) := by
          rw [← pow_succ, hexp]
  have hrow0 : ∑ k : Fin n, ‖W i₀ k‖ ^ 2 ≤ ∑ k : Fin n, ((k : ℕ) : ℝ) ^ 2 :=
    sum_le_sum fun k _ ↦ by
      have hk_le : ‖W i₀ k‖ ≤ (k : ℕ) := by
        rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | _
        · simp [W, q, hk0]
        · have hqk : ‖q k‖ ≤ (k : ℕ) * w i₀ ^ ((k : ℕ) - 1) := by
            calc ‖q k‖ ≤ ∑ l ∈ range (k : ℕ), ‖u i₀ ^ l * u i₁ ^ ((k : ℕ) - 1 - l)‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ _l ∈ range (k : ℕ), w i₀ ^ ((k : ℕ) - 1) := sum_le_sum fun l hl ↦ by
                  have hl_lt : l < (k : ℕ) := mem_range.mp hl
                  rw [norm_mul, norm_pow, norm_pow]
                  have hu0 : ‖u i₀‖ ≤ w i₀ := le_max_right 1 _
                  have hu1 : ‖u i₁‖ ≤ w i₀ := hu.trans hu0
                  calc ‖u i₀‖ ^ l * ‖u i₁‖ ^ ((k : ℕ) - 1 - l)
                      ≤ w i₀ ^ l * w i₀ ^ ((k : ℕ) - 1 - l) := by gcongr
                    _ = w i₀ ^ (l + ((k : ℕ) - 1 - l)) := (pow_add _ _ _).symm
                    _ = w i₀ ^ ((k : ℕ) - 1) := by congr 1; omega
              _ = (k : ℕ) * w i₀ ^ ((k : ℕ) - 1) := by simp
          have hk_bound : (k : ℕ) - 1 ≤ n - 2 := by have := k.isLt; omega
          have hpow_le : (w i₀)⁻¹ ^ (n - 2) * w i₀ ^ ((k : ℕ) - 1) ≤ 1 := by
            calc (w i₀)⁻¹ ^ (n - 2) * w i₀ ^ ((k : ℕ) - 1)
                ≤ (w i₀)⁻¹ ^ (n - 2) * w i₀ ^ (n - 2) := by gcongr; exact hw1 i₀
              _ = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (hwpos i₀).ne')]
          rw [show ‖W i₀ k‖ = (w i₀)⁻¹ ^ (n - 2) * ‖q k‖ by
            simp [W, Complex.norm_real, abs_of_pos (hwpos i₀)]]
          calc (w i₀)⁻¹ ^ (n - 2) * ‖q k‖
              ≤ (w i₀)⁻¹ ^ (n - 2) * ((k : ℕ) * w i₀ ^ ((k : ℕ) - 1)) := by gcongr
            _ = (k : ℕ) * ((w i₀)⁻¹ ^ (n - 2) * w i₀ ^ ((k : ℕ) - 1)) := by ring
            _ ≤ (k : ℕ) * 1 := by gcongr
            _ = (k : ℕ) := mul_one _
      exact pow_le_pow_left₀ (norm_nonneg _) hk_le 2
  have hrow_other : ∀ i ∈ univ.erase i₀, ∑ k : Fin n, ‖W i k‖ ^ 2 ≤ n := fun i hi ↦ by
    simpa [W, ne_of_mem_erase hi] using rescaled_vandermonde_row_sum_sq_le u i
  have hWdet : 3 * ‖W.det‖ ^ 2 ≤ (n : ℝ) ^ (n + 2) := by
    have hprod_other := prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) hrow_other
    have hrow0' := (mul_le_mul_of_nonneg_left hrow0 (by positivity)).trans
      (sum_fin_sq_mul_three_le_cube hn)
    calc 3 * ‖W.det‖ ^ 2
        ≤ 3 * ∏ i : Fin n, ∑ k : Fin n, ‖W i k‖ ^ 2 := by
          gcongr; exact norm_det_sq_le_prod_row_sum_sq W
      _ = (3 * ∑ k : Fin n, ‖W i₀ k‖ ^ 2) * ∏ i ∈ univ.erase i₀, ∑ k : Fin n, ‖W i k‖ ^ 2 := by
          rw [← prod_erase_mul _ _ (mem_univ i₀)]; ring
      _ ≤ (n : ℝ) ^ 3 * ∏ _i ∈ univ.erase i₀, (n : ℝ) :=
          mul_le_mul hrow0' hprod_other
            (prod_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = (n : ℝ) ^ 3 * (n : ℝ) ^ (n - 1) := by simp [card_erase_of_mem (mem_univ i₀)]
      _ = (n : ℝ) ^ (n + 2) := by rw [← pow_add]; congr 1; omega
  have hmain_id : w i₀ * ‖(vandermonde u).det‖ =
      ‖u i₀ - u i₁‖ * (∏ i, w i ^ (n - 1)) * ‖W.det‖ := by
    rw [hdet_scale, norm_mul, ← mul_assoc, hprod_norm, mul_assoc]
  have hexp2 : (n - 1) * 2 = 2 * n - 2 := by omega
  have hprod_sq : (∏ i, w i ^ (n - 1)) ^ 2 = ∏ i, w i ^ (2 * n - 2) := by
    rw [← prod_pow]; exact prod_congr rfl fun i _ ↦ by rw [← pow_mul, hexp2]
  calc 3 * w i₀ ^ 2 * ‖(vandermonde u).det‖ ^ 2
      = 3 * (w i₀ * ‖(vandermonde u).det‖) ^ 2 := by ring
    _ = (3 * ‖W.det‖ ^ 2) * (‖u i₀ - u i₁‖ ^ 2 * (∏ i, w i ^ (n - 1)) ^ 2) := by
        rw [hmain_id]; ring
    _ ≤ (n : ℝ) ^ (n + 2) * (‖u i₀ - u i₁‖ ^ 2 * (∏ i, w i ^ (n - 1)) ^ 2) := by gcongr
    _ = (n : ℝ) ^ (n + 2) * ‖u i₀ - u i₁‖ ^ 2 * ∏ i, w i ^ (2 * n - 2) := by rw [hprod_sq]; ring

/-- Mahler's differenced Vandermonde inequality (squared form): for $n \ge 2$, $z \in \mathbb{C}^n$,
and distinct indices $r \neq s$ (in particular $r < s$),
$3 \max(1, |z_r|, |z_s|)^2 \prod_{i < j} |z_i - z_j|^2 \le
n^{n + 2} |z_r - z_s|^2 \prod_i \max(1, |z_i|)^{2n - 2}$. -/
theorem three_mul_max_sq_mul_prod_norm_sub_sq_le {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ)
    {r s : Fin n} (hrs : r ≠ s) :
    3 * max 1 (max ‖z r‖ ‖z s‖) ^ 2 * ∏ i : Fin n, ∏ j ∈ Ioi i, ‖z i - z j‖ ^ 2 ≤
      (n : ℝ) ^ (n + 2) * ‖z r - z s‖ ^ 2 * ∏ i : Fin n, max 1 ‖z i‖ ^ (2 * n - 2) := by
  have hlhs_det : ∏ i : Fin n, ∏ j ∈ Ioi i, ‖z i - z j‖ ^ 2 = ‖(vandermonde z).det‖ ^ 2 := by
    rw [norm_det_vandermonde, ← prod_pow]; exact prod_congr rfl fun i _ ↦ prod_pow _ 2 _
  rw [hlhs_det]
  by_cases heq : z r = z s
  · simp [det_vandermonde_eq_zero_iff.mpr ⟨r, s, heq, hrs⟩, heq]
  · have hperm_step : ∀ {a b : Fin n}, a ≠ b → ‖z b‖ ≤ ‖z a‖ →
        3 * max 1 ‖z a‖ ^ 2 * ‖(vandermonde z).det‖ ^ 2 ≤
          (n : ℝ) ^ (n + 2) * ‖z a - z b‖ ^ 2 * ∏ i : Fin n, max 1 ‖z i‖ ^ (2 * n - 2) := by
      intro a b hab hba
      obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_zero_one hn hab
      let u : Fin n → ℂ := z ∘ σ
      have hord := vandermonde_diff_ordered hn u (by simpa [u, hσ0, hσ1] using hba)
      have hvand : ‖(vandermonde u).det‖ = ‖(vandermonde z).det‖ := by
        have hsub : vandermonde u = (vandermonde z).submatrix σ id := by ext i j; simp [u]
        rw [hsub, det_permute, norm_mul]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
      have hprod : ∏ i : Fin n, max 1 ‖u i‖ ^ (2 * n - 2) =
          ∏ i : Fin n, max 1 ‖z i‖ ^ (2 * n - 2) :=
        Equiv.prod_comp σ fun i ↦ max 1 ‖z i‖ ^ (2 * n - 2)
      rw [hvand, hprod] at hord
      simpa only [u, Function.comp_apply, hσ0, hσ1] using hord
    rcases le_total ‖z s‖ ‖z r‖ with hsr | hrs_norm
    · rw [show max 1 (max ‖z r‖ ‖z s‖) = max 1 ‖z r‖ by rw [max_eq_left hsr]]
      exact hperm_step hrs hsr
    · rw [show max 1 (max ‖z r‖ ‖z s‖) = max 1 ‖z s‖ by rw [max_eq_right hrs_norm],
        norm_sub_rev (z r) (z s)]
      exact hperm_step hrs.symm hrs_norm

/-- Mahler's differenced Vandermonde inequality: for $n \ge 2$, $z \in \mathbb{C}^n$, and distinct
indices $r \neq s$ (in particular $r < s$),
$\sqrt{3} \max(1, |z_r|, |z_s|) \prod_{i < j} |z_i - z_j| \le
n^{(n + 2) / 2} |z_r - z_s| \prod_i \max(1, |z_i|)^{n - 1}$. -/
theorem sqrt_three_mul_max_mul_prod_norm_sub_le {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ)
    {r s : Fin n} (hrs : r ≠ s) :
    Real.sqrt 3 * max 1 (max ‖z r‖ ‖z s‖) * ∏ i : Fin n, ∏ j ∈ Ioi i, ‖z i - z j‖ ≤
      (n : ℝ) ^ (((n : ℝ) + 2) / 2) * ‖z r - z s‖ * ∏ i : Fin n, max 1 ‖z i‖ ^ (n - 1) := by
  have hsq := three_mul_max_sq_mul_prod_norm_sub_sq_le hn z hrs
  have hprod_sq1 : (∏ i : Fin n, ∏ j ∈ Ioi i, ‖z i - z j‖) ^ 2 =
      ∏ i : Fin n, ∏ j ∈ Ioi i, ‖z i - z j‖ ^ 2 := by
    rw [← prod_pow]; exact prod_congr rfl fun i _ ↦ (prod_pow _ 2 _).symm
  have hnpow : ((n : ℝ) ^ (((n : ℝ) + 2) / 2)) ^ 2 = (n : ℝ) ^ (n + 2) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg n),
      show ((n : ℝ) + 2) / 2 * (2 : ℕ) = ((n + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hexp : (n - 1) * 2 = 2 * n - 2 := by omega
  have hprod_sq2 : (∏ i : Fin n, max 1 ‖z i‖ ^ (n - 1)) ^ 2 =
      ∏ i : Fin n, max 1 ‖z i‖ ^ (2 * n - 2) := by
    rw [← prod_pow]; exact prod_congr rfl fun i _ ↦ by rw [← pow_mul, hexp]
  refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
  rw [← sq, ← sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hprod_sq1,
    mul_pow, mul_pow, hnpow, hprod_sq2]
  exact hsq

end Vandermonde
end Matrix
namespace Polynomial

private lemma exists_root_enum_complex (f : ℂ[X]) :
    ∃ r : Fin f.natDegree → ℂ, IsRootEnumeration f r :=
  (exists_isRootEnumeration_iff_splits (L := ℂ) (by simp)).mpr (by simpa using IsAlgClosed.splits f)

private lemma exists_root_enum_of_two_linear_dvd {f : ℂ[X]} (hd : 2 ≤ f.natDegree)
    {α β : ℂ} (hdvd : (X - C α) * (X - C β) ∣ f) :
    ∃ r : Fin f.natDegree → ℂ, IsRootEnumeration f r ∧
      r ⟨0, by omega⟩ = α ∧ r ⟨1, by omega⟩ = β := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨q, hfq⟩ := hdvd
  have hq0 : q ≠ 0 := fun h ↦ hf0 (by simp [hfq, h])
  have hdeg_f : f.natDegree = q.natDegree + 2 := by
    rw [hfq, natDegree_mul (mul_ne_zero (X_sub_C_ne_zero α) (X_sub_C_ne_zero β)) hq0,
      natDegree_mul (X_sub_C_ne_zero α) (X_sub_C_ne_zero β), natDegree_X_sub_C, natDegree_X_sub_C]
    omega
  obtain ⟨rq, hrq⟩ := exists_root_enum_complex q
  have hqroots : q.roots = univ.val.map rq := by simpa [isRootEnumeration_iff] using hrq
  let r0 : Fin (q.natDegree + 2) → ℂ := Fin.cons α (Fin.cons β rq)
  let e : Fin f.natDegree ≃ Fin (q.natDegree + 2) := finCongr hdeg_f
  have h1 : f.roots = α ::ₘ β ::ₘ q.roots := by
    rw [hfq, roots_mul (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero α) (X_sub_C_ne_zero β)) hq0),
      roots_mul (mul_ne_zero (X_sub_C_ne_zero α) (X_sub_C_ne_zero β)), roots_X_sub_C, roots_X_sub_C]
    simp [Multiset.singleton_add]
  have hcons_val : ∀ {m : ℕ} (a : ℂ) (g : Fin m → ℂ),
      (univ : Finset (Fin (m + 1))).val.map (Fin.cons a g) = a ::ₘ univ.val.map g := fun a g ↦ by
    rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, Fin.cons_zero, map_val, Multiset.map_map]
    rfl
  refine ⟨r0 ∘ e, ?_, by simp [e, r0], by simp [e, r0]⟩
  rw [isRootEnumeration_iff, show f.map (algebraMap ℂ ℂ) = f by simp,
    ← Multiset.map_map, Multiset.map_univ_val_equiv e, h1, hqroots,
    hcons_val α (Fin.cons β rq), hcons_val β rq]

private lemma mahlerMeasure_pow_eq_of_isRootEnumeration {f : ℂ[X]}
    {r : Fin f.natDegree → ℂ} (hr : IsRootEnumeration f r) (k : ℕ) :
    f.mahlerMeasure ^ k =
      ‖f.leadingCoeff‖ ^ k * ∏ i : Fin f.natDegree, max 1 ‖r i‖ ^ k := by
  have hfroots : f.roots = univ.val.map r := by simpa [isRootEnumeration_iff] using hr
  have hm : f.mahlerMeasure = ‖f.leadingCoeff‖ * ∏ i : Fin f.natDegree, max 1 ‖r i‖ := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hfroots, Multiset.map_map,
      ← prod_eq_multiset_prod]; rfl
  rw [hm, mul_pow, prod_pow]

private lemma norm_discr_eq_of_isRootEnumeration {f : ℂ[X]}
    {r : Fin f.natDegree → ℂ} (hr : IsRootEnumeration f r) :
    ‖f.discr‖ = ‖f.leadingCoeff‖ ^ (2 * f.natDegree - 2) *
      ∏ i : Fin f.natDegree, ∏ j ∈ Ioi i, ‖r i - r j‖ ^ 2 := by
  have hd := discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq hr
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hd
  rw [hd, norm_mul, norm_pow, norm_prod]
  exact congrArg (‖f.leadingCoeff‖ ^ (2 * f.natDegree - 2) * ·)
    (prod_congr rfl fun i _ ↦ by rw [norm_prod]; exact prod_congr rfl fun _ _ ↦ norm_pow _ 2)

/-- Mahler's discriminant inequality (1964): for every $f \in \mathbb{C}[X]$ of degree
$d = \deg_{\mathrm{nat}}(f) \ge 1$, $|\mathrm{discr}(f)| \le d^d M(f)^{2d - 2}$. -/
theorem norm_discr_le_natDegree_pow_mul_mahlerMeasure_pow {f : ℂ[X]} (hd : 1 ≤ f.natDegree) :
    ‖f.discr‖ ≤ (f.natDegree : ℝ) ^ f.natDegree * f.mahlerMeasure ^ (2 * f.natDegree - 2) := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨r, hr⟩ := exists_root_enum_complex f
  rw [norm_discr_eq_of_isRootEnumeration hr, mahlerMeasure_pow_eq_of_isRootEnumeration hr]
  have hlc := pow_pos (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hf0)) (2 * f.natDegree - 2)
  calc ‖f.leadingCoeff‖ ^ (2 * f.natDegree - 2) *
        ∏ i : Fin f.natDegree, ∏ j ∈ Ioi i, ‖r i - r j‖ ^ 2
      ≤ ‖f.leadingCoeff‖ ^ (2 * f.natDegree - 2) *
        ((f.natDegree : ℝ) ^ f.natDegree *
          ∏ i : Fin f.natDegree, max 1 ‖r i‖ ^ (2 * f.natDegree - 2)) :=
        mul_le_mul_of_nonneg_left (Matrix.prod_norm_sub_sq_le_vandermonde_hadamard r) hlc.le
    _ = _ := by ring

/-- Mahler's differenced discriminant inequality: for $f \in \mathbb{C}[X]$ of degree
$d = \deg_{\mathrm{nat}}(f) \ge 2$ and $\alpha, \beta \in \mathbb{C}$ with
$(X - \alpha)(X - \beta) \mid f$,
$3 |\mathrm{discr}(f)| \max(1, |\alpha|, |\beta|)^2 \le d^{d + 2} M(f)^{2d - 2} |\alpha - \beta|^2$.
-/
theorem three_mul_norm_discr_mul_max_sq_le {f : ℂ[X]} (hd : 2 ≤ f.natDegree) {α β : ℂ}
    (hdvd : (X - C α) * (X - C β) ∣ f) :
    3 * ‖f.discr‖ * max 1 (max ‖α‖ ‖β‖) ^ 2 ≤
      (f.natDegree : ℝ) ^ (f.natDegree + 2) * f.mahlerMeasure ^ (2 * f.natDegree - 2) *
        ‖α - β‖ ^ 2 := by
  obtain ⟨r, hr, hr0, hr1⟩ := exists_root_enum_of_two_linear_dvd hd hdvd
  let i₀ : Fin f.natDegree := ⟨0, by omega⟩
  let i₁ : Fin f.natDegree := ⟨1, by omega⟩
  have hvand := Matrix.three_mul_max_sq_mul_prod_norm_sub_sq_le hd r
    (show i₀ ≠ i₁ by simp [i₀, i₁, Fin.ext_iff])
  rw [show r i₀ = α from hr0, show r i₁ = β from hr1] at hvand
  rw [norm_discr_eq_of_isRootEnumeration hr, mahlerMeasure_pow_eq_of_isRootEnumeration hr]
  calc 3 * (‖f.leadingCoeff‖ ^ (2 * f.natDegree - 2) *
          ∏ i : Fin f.natDegree, ∏ j ∈ Ioi i, ‖r i - r j‖ ^ 2) * max 1 (max ‖α‖ ‖β‖) ^ 2
      = ‖f.leadingCoeff‖ ^ (2 * f.natDegree - 2) *
        (3 * max 1 (max ‖α‖ ‖β‖) ^ 2 *
          ∏ i : Fin f.natDegree, ∏ j ∈ Ioi i, ‖r i - r j‖ ^ 2) := by ring
    _ ≤ ‖f.leadingCoeff‖ ^ (2 * f.natDegree - 2) *
        ((f.natDegree : ℝ) ^ (f.natDegree + 2) * ‖α - β‖ ^ 2 *
          ∏ i : Fin f.natDegree, max 1 ‖r i‖ ^ (2 * f.natDegree - 2)) := by gcongr
    _ = _ := by ring

/-- Mahler's root separation bound for integer polynomials of degree $d \ge 2$ with nonzero
discriminant: any distinct complex roots $\alpha \neq \beta$ of $f$ satisfy
$|\alpha - \beta| \ge \sqrt{3}\, d^{-(d + 2)/2}\, M(f)^{-(d - 1)}\, \max(1, |\alpha|, |\beta|)$. -/
theorem mahler_root_separation_of_int {f : ℤ[X]} (hd : 2 ≤ f.natDegree) (hdiscr : f.discr ≠ 0)
    {α β : ℂ} (hα : aeval α f = 0) (hβ : aeval β f = 0) (hne : α ≠ β) :
    Real.sqrt 3 * (f.natDegree : ℝ) ^ (-(((f.natDegree : ℝ) + 2) / 2)) *
        ((f.map (Int.castRingHom ℂ)).mahlerMeasure ^ (f.natDegree - 1))⁻¹ *
        max 1 (max ‖α‖ ‖β‖) ≤ ‖α - β‖ := by
  let fc : ℂ[X] := f.map (Int.castRingHom ℂ)
  have hdeg_fc : fc.natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) f
  have hfc_ne : fc ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr (by rintro rfl; simp at hd)
  have hdiscr_ge : 1 ≤ ‖fc.discr‖ := by
    rw [discr_map_of_natDegree_eq (Int.castRingHom ℂ) hdeg_fc, Int.coe_castRingHom,
      Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hdiscr
  have hα_root : fc.IsRoot α := by rw [IsRoot.def, ← eval₂_eq_eval_map]; simpa [aeval_def] using hα
  have hβ_root : fc.IsRoot β := by rw [IsRoot.def, ← eval₂_eq_eval_map]; simpa [aeval_def] using hβ
  have hdvd : (X - C α) * (X - C β) ∣ fc :=
    (isCoprime_X_sub_C_of_isUnit_sub (by simpa [sub_ne_zero] using hne)).mul_dvd
      (dvd_iff_isRoot.mpr hα_root) (dvd_iff_isRoot.mpr hβ_root)
  have hmain := three_mul_norm_discr_mul_max_sq_le (hdeg_fc.symm ▸ hd) hdvd
  rw [hdeg_fc] at hmain
  have hsq : 3 * max 1 (max ‖α‖ ‖β‖) ^ 2 ≤
      (f.natDegree : ℝ) ^ (f.natDegree + 2) * fc.mahlerMeasure ^ (2 * f.natDegree - 2) *
        ‖α - β‖ ^ 2 :=
    (by ring : 3 * max 1 (max ‖α‖ ‖β‖) ^ 2 = 3 * 1 * max 1 (max ‖α‖ ‖β‖) ^ 2).trans_le
      ((by gcongr : 3 * 1 * max 1 (max ‖α‖ ‖β‖) ^ 2 ≤
        3 * ‖fc.discr‖ * max 1 (max ‖α‖ ‖β‖) ^ 2).trans hmain)
  have hMpos : 0 < fc.mahlerMeasure := mahlerMeasure_pos_of_ne_zero hfc_ne
  have hdpos : (0 : ℝ) < f.natDegree := by positivity
  let A : ℝ := (f.natDegree : ℝ) ^ (((f.natDegree : ℝ) + 2) / 2) *
    fc.mahlerMeasure ^ (f.natDegree - 1)
  have hApos : 0 < A := by positivity
  have hAsq : A ^ 2 =
      (f.natDegree : ℝ) ^ (f.natDegree + 2) * fc.mahlerMeasure ^ (2 * f.natDegree - 2) := by
    have hdpow : ((f.natDegree : ℝ) ^ (((f.natDegree : ℝ) + 2) / 2)) ^ 2 =
        (f.natDegree : ℝ) ^ (f.natDegree + 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hdpos.le,
        show ((f.natDegree : ℝ) + 2) / 2 * (2 : ℕ) = ((f.natDegree + 2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    have hexp : (f.natDegree - 1) * 2 = 2 * f.natDegree - 2 := by omega
    dsimp [A]; rw [mul_pow, hdpow, ← pow_mul, hexp]
  have hlin : Real.sqrt 3 * max 1 (max ‖α‖ ‖β‖) ≤ A * ‖α - β‖ := by
    refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
    rw [← sq, ← sq, mul_pow, Real.sq_sqrt (by positivity), mul_pow, hAsq]; exact hsq
  calc Real.sqrt 3 * (f.natDegree : ℝ) ^ (-(((f.natDegree : ℝ) + 2) / 2)) *
        (fc.mahlerMeasure ^ (f.natDegree - 1))⁻¹ * max 1 (max ‖α‖ ‖β‖)
      = A⁻¹ * (Real.sqrt 3 * max 1 (max ‖α‖ ‖β‖)) := by
        dsimp [A]; rw [mul_inv, Real.rpow_neg hdpos.le]; ring
    _ ≤ A⁻¹ * (A * ‖α - β‖) := by gcongr
    _ = ‖α - β‖ := inv_mul_cancel_left₀ hApos.ne' _

/-- Unweighted Mahler root separation bound for integer polynomials:
$|\alpha - \beta| \ge \sqrt{3}\, d^{-(d + 2)/2}\, M(f)^{-(d - 1)}$. -/
theorem mahler_root_separation_of_int_unweighted {f : ℤ[X]} (hd : 2 ≤ f.natDegree)
    (hdiscr : f.discr ≠ 0) {α β : ℂ} (hα : aeval α f = 0) (hβ : aeval β f = 0) (hne : α ≠ β) :
    Real.sqrt 3 * (f.natDegree : ℝ) ^ (-(((f.natDegree : ℝ) + 2) / 2)) *
        ((f.map (Int.castRingHom ℂ)).mahlerMeasure ^ (f.natDegree - 1))⁻¹ ≤ ‖α - β‖ := by
  have hdpos : (0 : ℝ) ≤ (f.natDegree : ℝ) ^ (-(((f.natDegree : ℝ) + 2) / 2)) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hmpos : 0 ≤ ((f.map (Int.castRingHom ℂ)).mahlerMeasure ^ (f.natDegree - 1))⁻¹ :=
    inv_nonneg.mpr (pow_nonneg (mahlerMeasure_nonneg _) _)
  exact (le_mul_of_one_le_right (by positivity) (le_max_left 1 (max ‖α‖ ‖β‖))).trans
    (mahler_root_separation_of_int hd hdiscr hα hβ hne)

private lemma sum_shifted_coeff_sq_le {N d : ℕ} (p : ℂ[X]) (sh : ℕ) :
    ∑ i : Fin N, ‖if sh ≤ (i : ℕ) ∧ (i : ℕ) ≤ sh + d then p.coeff ((i : ℕ) - sh) else 0‖ ^ 2 ≤
      ∑ k ∈ p.support, ‖p.coeff k‖ ^ 2 := by
  let s : Finset (Fin N) := univ.filter fun i : Fin N ↦ sh ≤ (i : ℕ) ∧ (i : ℕ) ≤ sh + d
  have hinj : Set.InjOn (fun i : Fin N ↦ (i : ℕ) - sh) s := fun i₁ hi₁ i₂ hi₂ heq ↦ by
    simp only [s, mem_coe, mem_filter, mem_univ, true_and] at hi₁ hi₂
    ext; dsimp at heq; omega
  have hsplit : (s.image fun i : Fin N ↦ (i : ℕ) - sh).filter (fun k ↦ p.coeff k ≠ 0) ⊆
      p.support := fun k hk ↦ mem_support_iff.mpr (mem_filter.mp hk).2
  calc ∑ i : Fin N, ‖if sh ≤ (i : ℕ) ∧ (i : ℕ) ≤ sh + d then p.coeff ((i : ℕ) - sh) else 0‖ ^ 2
      = ∑ i ∈ s, ‖p.coeff ((i : ℕ) - sh)‖ ^ 2 := by
        rw [sum_filter]; refine sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp
    _ = ∑ k ∈ s.image fun i : Fin N ↦ (i : ℕ) - sh, ‖p.coeff k‖ ^ 2 :=
        (sum_image (f := fun k ↦ ‖p.coeff k‖ ^ 2) hinj).symm
    _ = ∑ k ∈ (s.image fun i : Fin N ↦ (i : ℕ) - sh).filter (fun k ↦ p.coeff k ≠ 0),
          ‖p.coeff k‖ ^ 2 := by
        rw [sum_filter]; refine sum_congr rfl fun k _ ↦ ?_
        by_cases hk : p.coeff k = 0 <;> simp [hk]
    _ ≤ ∑ k ∈ p.support, ‖p.coeff k‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsplit fun _ _ _ ↦ sq_nonneg _

/-- Sylvester–Hadamard $\ell^2$ resultant bound: for any $f, g \in \mathbb{C}[X]$ and $m, n \ge 0$
(in particular when $\deg_{\mathrm{nat}}(f) \le m$ and $\deg_{\mathrm{nat}}(g) \le n$),
$|\mathrm{Res}_{m,n}(f, g)| \le \|f\|_2^n\, \|g\|_2^m$. -/
theorem norm_resultant_le_l2Norm_pow (f g : ℂ[X]) (m n : ℕ) :
    ‖f.resultant g m n‖ ≤ f.l2Norm ^ n * g.l2Norm ^ m := by
  rw [resultant]
  have hcol_g : ∀ j : Fin m,
      Real.sqrt (∑ i : Fin (m + n), ‖f.sylvester g m n i (Fin.castAdd n j)‖ ^ 2) ≤ g.l2Norm :=
    fun j ↦ Real.sqrt_le_sqrt (by
      simpa [sylvester, Set.mem_Icc] using sum_shifted_coeff_sq_le (d := n) g (j : ℕ))
  have hcol_f : ∀ j : Fin n,
      Real.sqrt (∑ i : Fin (m + n), ‖f.sylvester g m n i (Fin.natAdd m j)‖ ^ 2) ≤ f.l2Norm :=
    fun j ↦ Real.sqrt_le_sqrt (by
      simpa [sylvester, Set.mem_Icc] using sum_shifted_coeff_sq_le (d := m) f (j : ℕ))
  calc ‖(f.sylvester g m n).det‖
      ≤ ∏ col : Fin (m + n), Real.sqrt (∑ i : Fin (m + n), ‖f.sylvester g m n i col‖ ^ 2) :=
        Matrix.norm_det_le_prod_col_l2 _
    _ = (∏ j : Fin m, Real.sqrt (∑ i : Fin (m + n), ‖f.sylvester g m n i (Fin.castAdd n j)‖ ^ 2)) *
        (∏ j : Fin n, Real.sqrt (∑ i : Fin (m + n), ‖f.sylvester g m n i (Fin.natAdd m j)‖ ^ 2)) :=
        Fin.prod_univ_add _
    _ ≤ (∏ _j : Fin m, g.l2Norm) * (∏ _j : Fin n, f.l2Norm) :=
        mul_le_mul (prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _) fun j _ ↦ hcol_g j)
          (prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _) fun j _ ↦ hcol_f j)
          (prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (prod_nonneg fun _ _ ↦ l2Norm_nonneg _)
    _ = f.l2Norm ^ n * g.l2Norm ^ m := by simp [mul_comm]

private lemma two_mul_max_mul_max_ge_norm_sub (z w : ℂ) :
    ‖z - w‖ ≤ 2 * max 1 ‖z‖ * max 1 ‖w‖ := by
  have hz1 : 1 ≤ max 1 ‖z‖ := le_max_left 1 ‖z‖
  have hw1 : 1 ≤ max 1 ‖w‖ := le_max_left 1 ‖w‖
  have hz : ‖z‖ ≤ max 1 ‖z‖ := le_max_right 1 ‖z‖
  have hw : ‖w‖ ≤ max 1 ‖w‖ := le_max_right 1 ‖w‖
  calc ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
    _ ≤ max 1 ‖z‖ * 1 + 1 * max 1 ‖w‖ := by linarith
    _ ≤ max 1 ‖z‖ * max 1 ‖w‖ + max 1 ‖z‖ * max 1 ‖w‖ := by gcongr
    _ = 2 * max 1 ‖z‖ * max 1 ‖w‖ := by ring

/-- Poisson product formula for the modulus of the resultant of two nonzero complex polynomials:
$|\mathrm{Res}(f, g)| = |a_m|^n |b_n|^m \prod_{(\alpha, \beta) \in \mathrm{roots}(f) \times
\mathrm{roots}(g)} |\alpha - \beta|$. -/
theorem norm_resultant_eq_prod_roots_sub {f g : ℂ[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    ‖f.resultant g‖ =
      ‖f.leadingCoeff‖ ^ g.natDegree * ‖g.leadingCoeff‖ ^ f.natDegree *
        ((f.roots ×ˢ g.roots).map fun pq ↦ ‖pq.1 - pq.2‖).prod := by
  have hfc : f.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hf)
  have hgc : g.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hg)
  let fm := C f.leadingCoeff⁻¹ * f
  let gm := C g.leadingCoeff⁻¹ * g
  have hfm : fm.Monic := by
    change (C f.leadingCoeff⁻¹ * f).Monic; rw [mul_comm]; exact monic_mul_leadingCoeff_inv hf
  have hgm : gm.Monic := by
    change (C g.leadingCoeff⁻¹ * g).Monic; rw [mul_comm]; exact monic_mul_leadingCoeff_inv hg
  have hf_eq : f = C f.leadingCoeff * fm := by
    simp [fm, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hf)]
  have hg_eq : g = C g.leadingCoeff * gm := by
    simp [gm, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hg)]
  have hres : f.resultant g =
      f.leadingCoeff ^ g.natDegree * (g.leadingCoeff ^ f.natDegree * fm.resultant gm) := by
    conv_lhs => rw [hf_eq, hg_eq]
    rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr hf),
      natDegree_C_mul (leadingCoeff_ne_zero.mpr hg),
      resultant_C_mul_left, resultant_C_mul_right, natDegree_C_mul hfc, natDegree_C_mul hgc]
  rw [hres, norm_mul, norm_mul, norm_pow, norm_pow, ← mul_assoc,
    resultant_eq_prod_roots_sub fm gm hfm hgm (IsAlgClosed.splits fm) (IsAlgClosed.splits gm),
    roots_C_mul f hfc, roots_C_mul g hgc, Multiset.norm_prod_map]

private lemma multiset_prod_max_product {s t : Multiset ℂ} :
    ((s ×ˢ t).map fun pq : ℂ × ℂ ↦ 2 * max 1 ‖pq.1‖ * max 1 ‖pq.2‖).prod =
      2 ^ (Multiset.card s * Multiset.card t) *
        (s.map fun z ↦ max 1 ‖z‖).prod ^ Multiset.card t *
        (t.map fun w ↦ max 1 ‖w‖).prod ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.cons_product, Multiset.map_add, Multiset.prod_add, ih, Multiset.card_cons,
      Multiset.map_cons, Multiset.prod_cons, add_mul, one_mul, pow_add, mul_pow, pow_succ]
    have hhead : ((t.map (Prod.mk a)).map fun pq : ℂ × ℂ ↦ 2 * max 1 ‖pq.1‖ * max 1 ‖pq.2‖).prod =
        2 ^ Multiset.card t * max 1 ‖a‖ ^ Multiset.card t * (t.map fun w ↦ max 1 ‖w‖).prod := by
      rw [Multiset.map_map,
        show (t.map ((fun pq : ℂ × ℂ ↦ 2 * max 1 ‖pq.1‖ * max 1 ‖pq.2‖) ∘ Prod.mk a)) =
          t.map fun w ↦ (2 * max 1 ‖a‖) * max 1 ‖w‖ from rfl,
        Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, mul_pow]
    rw [hhead]; ring

/-- Mahler-measure resultant bound: for nonzero $f, g \in \mathbb{C}[X]$ of degrees
$m = \deg_{\mathrm{nat}}(f)$ and $n = \deg_{\mathrm{nat}}(g)$,
$|\mathrm{Res}(f, g)| \le 2^{m n}\, M(f)^n\, M(g)^m$. -/
theorem norm_resultant_le_two_pow_mul_mahlerMeasure_pow {f g : ℂ[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    ‖f.resultant g‖ ≤
      2 ^ (f.natDegree * g.natDegree) * f.mahlerMeasure ^ g.natDegree *
        g.mahlerMeasure ^ f.natDegree := by
  rw [norm_resultant_eq_prod_roots_sub hf hg]
  have hprod_le := Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ norm_nonneg _)
    fun pq (_ : pq ∈ f.roots ×ˢ g.roots) ↦ two_mul_max_mul_max_ge_norm_sub pq.1 pq.2
  calc ‖f.leadingCoeff‖ ^ g.natDegree * ‖g.leadingCoeff‖ ^ f.natDegree *
        ((f.roots ×ˢ g.roots).map fun pq ↦ ‖pq.1 - pq.2‖).prod
      ≤ ‖f.leadingCoeff‖ ^ g.natDegree * ‖g.leadingCoeff‖ ^ f.natDegree *
        ((f.roots ×ˢ g.roots).map fun pq : ℂ × ℂ ↦ 2 * max 1 ‖pq.1‖ * max 1 ‖pq.2‖).prod := by
        gcongr
    _ = _ := by
        rw [multiset_prod_max_product, (IsAlgClosed.splits f).natDegree_eq_card_roots.symm,
          (IsAlgClosed.splits g).natDegree_eq_card_roots.symm,
          f.mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
          g.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, mul_pow, mul_pow]; ring

/-- Mahler-measure root-pair separation bound for resultants: if $f, g \in \mathbb{C}[X]$ have
degrees $m = \deg_{\mathrm{nat}}(f) \ge 1$ and $n = \deg_{\mathrm{nat}}(g) \ge 1$ with
$f(\alpha) = 0$ and $g(\beta) = 0$, then
$|\mathrm{Res}(f, g)| \max(1, |\alpha|) \max(1, |\beta|) \le 2^{m n - 1} M(f)^n M(g)^m
|\alpha - \beta|$. -/
theorem norm_resultant_mul_max_le_mahlerMeasure_pow_mul_norm_sub {f g : ℂ[X]}
    (hfdeg : 1 ≤ f.natDegree) (hgdeg : 1 ≤ g.natDegree) {α β : ℂ}
    (hα : f.IsRoot α) (hβ : g.IsRoot β) :
    ‖f.resultant g‖ * max 1 ‖α‖ * max 1 ‖β‖ ≤
      2 ^ (f.natDegree * g.natDegree - 1) * f.mahlerMeasure ^ g.natDegree *
        g.mahlerMeasure ^ f.natDegree * ‖α - β‖ := by
  have hf : f ≠ 0 := by rintro rfl; simp at hfdeg
  have hg : g ≠ 0 := by rintro rfl; simp at hgdeg
  let rest := (f.roots ×ˢ g.roots).erase (α, β)
  have hcons : (α, β) ::ₘ rest = f.roots ×ˢ g.roots :=
    Multiset.cons_erase (Multiset.mem_product.mpr ⟨(mem_roots hf).mpr hα, (mem_roots hg).mpr hβ⟩)
  have hrest_le := Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ norm_nonneg _)
    fun pq (_ : pq ∈ rest) ↦ two_mul_max_mul_max_ge_norm_sub pq.1 pq.2
  have hpow2 : (2 : ℝ) ^ (f.natDegree * g.natDegree) =
      2 * 2 ^ (f.natDegree * g.natDegree - 1) := by
    have hmn : 1 ≤ f.natDegree * g.natDegree := Nat.mul_le_mul hfdeg hgdeg
    conv_lhs => rw [show f.natDegree * g.natDegree = (f.natDegree * g.natDegree - 1) + 1 by omega]
    rw [pow_succ']
  have hfull := multiset_prod_max_product (s := f.roots) (t := g.roots)
  rw [← hcons, Multiset.map_cons, Multiset.prod_cons,
    (IsAlgClosed.splits f).natDegree_eq_card_roots.symm,
    (IsAlgClosed.splits g).natDegree_eq_card_roots.symm, hpow2] at hfull
  have hrest_eq : max 1 ‖α‖ * max 1 ‖β‖ *
      (rest.map fun pq : ℂ × ℂ ↦ 2 * max 1 ‖pq.1‖ * max 1 ‖pq.2‖).prod =
      2 ^ (f.natDegree * g.natDegree - 1) * (f.roots.map fun z ↦ max 1 ‖z‖).prod ^ g.natDegree *
        (g.roots.map fun w ↦ max 1 ‖w‖).prod ^ f.natDegree := by linarith
  rw [norm_resultant_eq_prod_roots_sub hf hg, ← hcons, Multiset.map_cons, Multiset.prod_cons]
  calc ‖f.leadingCoeff‖ ^ g.natDegree * ‖g.leadingCoeff‖ ^ f.natDegree *
        (‖α - β‖ * (rest.map fun pq ↦ ‖pq.1 - pq.2‖).prod) * max 1 ‖α‖ * max 1 ‖β‖
      ≤ ‖f.leadingCoeff‖ ^ g.natDegree * ‖g.leadingCoeff‖ ^ f.natDegree *
        (‖α - β‖ * (rest.map fun pq : ℂ × ℂ ↦ 2 * max 1 ‖pq.1‖ * max 1 ‖pq.2‖).prod) *
        max 1 ‖α‖ * max 1 ‖β‖ := by gcongr
    _ = ‖f.leadingCoeff‖ ^ g.natDegree * ‖g.leadingCoeff‖ ^ f.natDegree * ‖α - β‖ *
        (max 1 ‖α‖ * max 1 ‖β‖ *
          (rest.map fun pq : ℂ × ℂ ↦ 2 * max 1 ‖pq.1‖ * max 1 ‖pq.2‖).prod) := by ring
    _ = _ := by
        rw [hrest_eq, f.mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
          g.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, mul_pow, mul_pow]; ring

/-- Sharpness witness for Mahler's discriminant inequality at $d = 2$: $f(X) = X^2 - 1$ satisfies
$|\mathrm{discr}(X^2 - 1)| = 4 = 2^2 \cdot M(X^2 - 1)^2$. -/
theorem norm_discr_X_sq_sub_one_eq_mahler_bound :
    ‖(X ^ 2 - 1 : ℂ[X]).discr‖ =
      ((X ^ 2 - 1 : ℂ[X]).natDegree : ℝ) ^ (X ^ 2 - 1 : ℂ[X]).natDegree *
        (X ^ 2 - 1 : ℂ[X]).mahlerMeasure ^ (2 * (X ^ 2 - 1 : ℂ[X]).natDegree - 2) ∧
      ‖(X ^ 2 - 1 : ℂ[X]).discr‖ = 4 := by
  have hM : (X ^ 2 - 1 : ℂ[X]).mahlerMeasure = 1 := by
    rw [show (X ^ 2 - 1 : ℂ[X]) = (X - C 1) * (X + C 1) by simp [C_1]; ring,
      mahlerMeasure_mul, mahlerMeasure_X_sub_C, mahlerMeasure_X_add_C]; simp
  have hdeg : (X ^ 2 - 1 : ℂ[X]).natDegree = 2 := by
    simpa using natDegree_X_pow_sub_C (n := 2) (a := (1 : ℂ))
  have hdiscr : ‖(X ^ 2 - 1 : ℂ[X]).discr‖ = 4 := by
    rw [show (X ^ 2 - 1 : ℂ[X]) = X ^ 2 - C 1 by simp, discr_X_pow_sub_C]; norm_num
  rw [hdiscr, hdeg, hM]; norm_num

/-- Sharpness witness for the Mahler-measure resultant bound: $f(X) = X - 1$ and $g(X) = X + 1$
satisfy $|\mathrm{Res}(X - 1, X + 1)| = 2 = 2^{1 \cdot 1} M(X - 1)^1 M(X + 1)^1$. -/
theorem norm_resultant_X_sub_one_X_add_one_eq_mahler_bound :
    ‖(X - C 1 : ℂ[X]).resultant (X + C 1)‖ =
      2 ^ ((X - C 1 : ℂ[X]).natDegree * (X + C 1 : ℂ[X]).natDegree) *
        (X - C 1 : ℂ[X]).mahlerMeasure ^ (X + C 1 : ℂ[X]).natDegree *
        (X + C 1 : ℂ[X]).mahlerMeasure ^ (X - C 1 : ℂ[X]).natDegree ∧
      ‖(X - C 1 : ℂ[X]).resultant (X + C 1)‖ = 2 := by
  have hdeg1 : (X - C 1 : ℂ[X]).natDegree = 1 := natDegree_X_sub_C 1
  have hdeg2 : (X + C 1 : ℂ[X]).natDegree = 1 := natDegree_X_add_C 1
  have hres : ‖(X - C 1 : ℂ[X]).resultant (X + C 1)‖ = 2 := by
    change ‖(X - C 1 : ℂ[X]).resultant (X + C 1) (X - C 1 : ℂ[X]).natDegree
      (X + C 1 : ℂ[X]).natDegree‖ = 2
    rw [hdeg1, hdeg2, resultant_X_sub_C_left _ _ _ hdeg2.le]; norm_num
  rw [hres, hdeg1, hdeg2, mahlerMeasure_X_sub_C, mahlerMeasure_X_add_C]; norm_num

end Polynomial
namespace TauCeti

/-- Mahler's conjugate root separation in terms of the absolute multiplicative Weil height: for any
element $x$ of a characteristic-zero field of degree $d = [\mathbb{Q}(x) : \mathbb{Q}] \ge 2$ and
distinct complex conjugates $\alpha \neq \beta \in \mathbb{C}$ of $x$,
$|\alpha - \beta| \ge \sqrt{3}\, d^{-(d + 2)/2}\, H_{\mathrm{abs}}(x)^{-d(d - 1)}\,
\max(1, |\alpha|, |\beta|)$. -/
theorem mahler_conjugate_separation_absMulHeight₁ {F : Type*} [Field F] [CharZero F] {x : F}
    (hd : 2 ≤ (minpoly ℚ x).natDegree) {α β : ℂ}
    (hα : α ∈ (minpoly ℚ x).rootSet ℂ) (hβ : β ∈ (minpoly ℚ x).rootSet ℂ) (hne : α ≠ β) :
    Real.sqrt 3 * ((minpoly ℚ x).natDegree : ℝ) ^ (-((((minpoly ℚ x).natDegree : ℝ) + 2) / 2)) *
        (absMulHeight₁ x ^ ((minpoly ℚ x).natDegree * ((minpoly ℚ x).natDegree - 1)))⁻¹ *
        max 1 (max ‖α‖ ‖β‖) ≤ ‖α - β‖ := by
  have hx : IsAlgebraic ℚ x := by
    by_contra hna
    rw [minpoly.eq_zero (isAlgebraic_iff_isIntegral.not.mp hna), natDegree_zero] at hd; omega
  let Fx := primitiveMinpoly x
  have hdeg : Fx.natDegree = (minpoly ℚ x).natDegree := natDegree_primitiveMinpoly x
  have hsep := Polynomial.mahler_root_separation_of_int (hdeg.symm ▸ hd)
    (irreducible_primitiveMinpoly hx).squarefree.discr_ne_zero
    (mem_rootSet.mp ((rootSet_primitiveMinpoly x ℂ).symm ▸ hα)).2
    (mem_rootSet.mp ((rootSet_primitiveMinpoly x ℂ).symm ▸ hβ)).2 hne
  have hM : (Fx.map (Int.castRingHom ℂ)).mahlerMeasure ^ (Fx.natDegree - 1) =
      absMulHeight₁ x ^ ((minpoly ℚ x).natDegree * ((minpoly ℚ x).natDegree - 1)) := by
    rw [← mahlerMeasure_def x, mahlerMeasure_eq_absMulHeight₁_pow x, hdeg, ← pow_mul]
  rwa [hM, hdeg] at hsep

private lemma one_le_norm_int_resultant_of_minpoly_ne {α β : ℂ}
    (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β) (hmin : minpoly ℚ α ≠ minpoly ℚ β) :
    1 ≤ ‖((primitiveMinpoly α).map (Int.castRingHom ℂ)).resultant
      ((primitiveMinpoly β).map (Int.castRingHom ℂ))‖ := by
  let Fα := primitiveMinpoly α
  let Fβ := primitiveMinpoly β
  have hirrα : Irreducible (minpoly ℚ α) := minpoly.irreducible hα.isIntegral
  have hndvd : ¬ minpoly ℚ α ∣ minpoly ℚ β := fun hdvd ↦
    hmin (eq_of_monic_of_associated (minpoly.monic hα.isIntegral) (minpoly.monic hβ.isIntegral)
      (hirrα.associated_of_dvd (minpoly.irreducible hβ.isIntegral) hdvd))
  have hlcα : (Fα.leadingCoeff : ℚ) ≠ 0 :=
    by exact_mod_cast (leadingCoeff_primitiveMinpoly_pos α).ne'
  have hlcβ : (Fβ.leadingCoeff : ℚ) ≠ 0 :=
    by exact_mod_cast (leadingCoeff_primitiveMinpoly_pos β).ne'
  have hresQ_ne : (Fα.map (Int.castRingHom ℚ)).resultant (Fβ.map (Int.castRingHom ℚ)) ≠ 0 := by
    rw [map_primitiveMinpoly hα, map_primitiveMinpoly hβ,
      natDegree_C_mul hlcα, natDegree_C_mul hlcβ, resultant_C_mul_left, resultant_C_mul_right]
    exact mul_ne_zero (pow_ne_zero _ hlcα) (mul_ne_zero (pow_ne_zero _ hlcβ)
      (resultant_ne_zero _ _ (hirrα.coprime_iff_not_dvd.mpr hndvd)))
  rw [resultant_map_of_natDegree_eq (Int.castRingHom ℚ)
    (natDegree_map_eq_of_injective (RingHom.injective_int _) Fα)
    (natDegree_map_eq_of_injective (RingHom.injective_int _) Fβ)] at hresQ_ne
  have hresZ_ne : Fα.resultant Fβ ≠ 0 := fun h ↦ hresQ_ne (by simp [h])
  rw [resultant_map_of_natDegree_eq (Int.castRingHom ℂ)
    (natDegree_map_eq_of_injective (RingHom.injective_int _) Fα)
    (natDegree_map_eq_of_injective (RingHom.injective_int _) Fβ),
    Int.coe_castRingHom, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hresZ_ne

/-- Equality of the Mahler-measure and absolute-height lower bounds for non-conjugate algebraic
numbers in $\mathbb{C}$. -/
theorem mahler_nonconjugate_rhs_eq_absMulHeight₁ (α β : ℂ) :
    ((2 : ℝ) ^ ((minpoly ℚ α).natDegree * (minpoly ℚ β).natDegree - 1))⁻¹ *
        (mahlerMeasure α ^ (minpoly ℚ β).natDegree)⁻¹ *
        (mahlerMeasure β ^ (minpoly ℚ α).natDegree)⁻¹ * max 1 ‖α‖ * max 1 ‖β‖ =
      ((2 : ℝ) ^ ((minpoly ℚ α).natDegree * (minpoly ℚ β).natDegree - 1))⁻¹ *
        ((absMulHeight₁ α * absMulHeight₁ β) ^
          ((minpoly ℚ α).natDegree * (minpoly ℚ β).natDegree))⁻¹ * max 1 ‖α‖ * max 1 ‖β‖ := by
  rw [mahlerMeasure_eq_absMulHeight₁_pow α, mahlerMeasure_eq_absMulHeight₁_pow β,
    ← pow_mul, ← pow_mul, mul_comm (minpoly ℚ β).natDegree (minpoly ℚ α).natDegree,
    mul_pow, mul_inv]; ring

/-- Non-conjugate algebraic separation in Mahler-measure form: if $\alpha, \beta \in \mathbb{C}$ are
algebraic over $\mathbb{Q}$ of degrees $m$ and $n$ with $\mu_{\mathbb{Q},\alpha} \neq
\mu_{\mathbb{Q},\beta}$, then $|\alpha - \beta| \ge 2^{1 - m n} M(\alpha)^{-n} M(\beta)^{-m}
\max(1, |\alpha|) \max(1, |\beta|)$. -/
theorem norm_sub_ge_of_minpoly_ne {α β : ℂ} (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β)
    (hmin : minpoly ℚ α ≠ minpoly ℚ β) :
    ((2 : ℝ) ^ ((minpoly ℚ α).natDegree * (minpoly ℚ β).natDegree - 1))⁻¹ *
        (mahlerMeasure α ^ (minpoly ℚ β).natDegree)⁻¹ *
        (mahlerMeasure β ^ (minpoly ℚ α).natDegree)⁻¹ * max 1 ‖α‖ * max 1 ‖β‖ ≤ ‖α - β‖ := by
  let f : ℂ[X] := (primitiveMinpoly α).map (Int.castRingHom ℂ)
  let g : ℂ[X] := (primitiveMinpoly β).map (Int.castRingHom ℂ)
  have hfdeg : f.natDegree = (minpoly ℚ α).natDegree := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), natDegree_primitiveMinpoly]
  have hgdeg : g.natDegree = (minpoly ℚ β).natDegree := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), natDegree_primitiveMinpoly]
  have hres_ge : 1 ≤ ‖f.resultant g‖ := one_le_norm_int_resultant_of_minpoly_ne hα hβ hmin
  have hmain := Polynomial.norm_resultant_mul_max_le_mahlerMeasure_pow_mul_norm_sub
    (hfdeg ▸ minpoly.natDegree_pos hα.isIntegral)
    (hgdeg ▸ minpoly.natDegree_pos hβ.isIntegral)
    (by rw [IsRoot.def, ← eval₂_eq_eval_map]; simpa [aeval_def] using aeval_primitiveMinpoly hα)
    (by rw [IsRoot.def, ← eval₂_eq_eval_map]; simpa [aeval_def] using aeval_primitiveMinpoly hβ)
  have hMα : 0 < mahlerMeasure α := zero_lt_one.trans_le (one_le_mahlerMeasure α)
  have hMβ : 0 < mahlerMeasure β := zero_lt_one.trans_le (one_le_mahlerMeasure β)
  let D : ℝ := (2 : ℝ) ^ ((minpoly ℚ α).natDegree * (minpoly ℚ β).natDegree - 1) *
    mahlerMeasure α ^ (minpoly ℚ β).natDegree * mahlerMeasure β ^ (minpoly ℚ α).natDegree
  have hDpos : 0 < D := by positivity
  have hD_eq : 2 ^ (f.natDegree * g.natDegree - 1) * f.mahlerMeasure ^ g.natDegree *
      g.mahlerMeasure ^ f.natDegree = D := by
    dsimp [D, f, g]; rw [← mahlerMeasure_def α, ← mahlerMeasure_def β, hfdeg, hgdeg]
  have h1 : max 1 ‖α‖ * max 1 ‖β‖ ≤ D * ‖α - β‖ :=
    (by ring : max 1 ‖α‖ * max 1 ‖β‖ = 1 * max 1 ‖α‖ * max 1 ‖β‖).trans_le
      ((by gcongr : 1 * max 1 ‖α‖ * max 1 ‖β‖ ≤ ‖f.resultant g‖ * max 1 ‖α‖ * max 1 ‖β‖).trans
        (hD_eq ▸ hmain))
  calc ((2 : ℝ) ^ ((minpoly ℚ α).natDegree * (minpoly ℚ β).natDegree - 1))⁻¹ *
        (mahlerMeasure α ^ (minpoly ℚ β).natDegree)⁻¹ *
        (mahlerMeasure β ^ (minpoly ℚ α).natDegree)⁻¹ * max 1 ‖α‖ * max 1 ‖β‖
      = D⁻¹ * (max 1 ‖α‖ * max 1 ‖β‖) := by dsimp [D]; rw [mul_inv, mul_inv]; ring
    _ ≤ D⁻¹ * (D * ‖α - β‖) := by gcongr
    _ = ‖α - β‖ := inv_mul_cancel_left₀ hDpos.ne' _

/-- Non-conjugate algebraic separation in absolute-height form: if $\alpha, \beta \in \mathbb{C}$
are algebraic over $\mathbb{Q}$ of degrees $m$ and $n$ with $\mu_{\mathbb{Q},\alpha} \neq
\mu_{\mathbb{Q},\beta}$, then $|\alpha - \beta| \ge 2^{1 - m n}
(H_{\mathrm{abs}}(\alpha) H_{\mathrm{abs}}(\beta))^{-m n} \max(1, |\alpha|) \max(1, |\beta|)$. -/
theorem norm_sub_ge_absMulHeight₁_of_minpoly_ne {α β : ℂ} (hα : IsAlgebraic ℚ α)
    (hβ : IsAlgebraic ℚ β) (hmin : minpoly ℚ α ≠ minpoly ℚ β) :
    ((2 : ℝ) ^ ((minpoly ℚ α).natDegree * (minpoly ℚ β).natDegree - 1))⁻¹ *
        ((absMulHeight₁ α * absMulHeight₁ β) ^
          ((minpoly ℚ α).natDegree * (minpoly ℚ β).natDegree))⁻¹ *
        max 1 ‖α‖ * max 1 ‖β‖ ≤ ‖α - β‖ := by
  rw [← mahler_nonconjugate_rhs_eq_absMulHeight₁]; exact norm_sub_ge_of_minpoly_ne hα hβ hmin

private lemma two_le_natDegree_of_distinct_roots {p : ℚ[X]}
    {α β : ℂ} (hα : α ∈ p.rootSet ℂ) (hβ : β ∈ p.rootSet ℂ) (hne : α ≠ β) :
    2 ≤ p.natDegree := by
  classical
  have hαr : α ∈ (p.map (algebraMap ℚ ℂ)).roots := by simpa [mem_rootSet', mem_aroots'] using hα
  have hβr : β ∈ (p.map (algebraMap ℚ ℂ)).roots := by simpa [mem_rootSet', mem_aroots'] using hβ
  have hsub : ({α, β} : Finset ℂ).val ≤ (p.map (algebraMap ℚ ℂ)).roots := by
    rw [Finset.insert_val_of_notMem (by simp [hne]), Finset.singleton_val,
      Multiset.le_iff_subset (Multiset.nodup_cons.mpr ⟨by simp [hne], Multiset.nodup_singleton β⟩)]
    intro z hz
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  exact ((Finset.card_pair hne).symm.trans_le (Multiset.card_le_card hsub)).trans
    ((card_roots' _).trans natDegree_map_le)

private lemma max_le_mul_max (α β : ℂ) :
    max 1 (max ‖α‖ ‖β‖) ≤ max 1 ‖α‖ * max 1 ‖β‖ := by
  have hα1 : 1 ≤ max 1 ‖α‖ := le_max_left 1 ‖α‖
  have hβ1 : 1 ≤ max 1 ‖β‖ := le_max_left 1 ‖β‖
  refine max_le ?_ (max_le ?_ ?_)
  · simpa using mul_le_mul hα1 hβ1 zero_le_one (zero_le_one.trans hα1)
  · simpa using mul_le_mul (le_max_right 1 ‖α‖) hβ1 zero_le_one (zero_le_one.trans hα1)
  · simpa using mul_le_mul hα1 (le_max_right 1 ‖β‖) (norm_nonneg β) (zero_le_one.trans hα1)

/-- Universal separation of arbitrary distinct algebraic complex numbers (sharp minimum form):
$|\alpha - \beta| \ge \min\bigl(2^{1 - m n},\, \sqrt{3}\, m^{-(m + 2)/2}\bigr)\,
(H_{\mathrm{abs}}(\alpha) H_{\mathrm{abs}}(\beta))^{-m n}\, \max(1, |\alpha|, |\beta|)$. -/
theorem norm_sub_ge_min_of_isAlgebraic_ne {α β : ℂ} (hα : IsAlgebraic ℚ α)
    (hβ : IsAlgebraic ℚ β) (hne : α ≠ β) :
    min (((2 : ℝ) ^ ((minpoly ℚ α).natDegree * (minpoly ℚ β).natDegree - 1))⁻¹)
        (Real.sqrt 3 *
          ((minpoly ℚ α).natDegree : ℝ) ^ (-((((minpoly ℚ α).natDegree : ℝ) + 2) / 2))) *
      ((absMulHeight₁ α * absMulHeight₁ β) ^
        ((minpoly ℚ α).natDegree * (minpoly ℚ β).natDegree))⁻¹ *
      max 1 (max ‖α‖ ‖β‖) ≤ ‖α - β‖ := by
  let m := (minpoly ℚ α).natDegree
  let n := (minpoly ℚ β).natDegree
  let c₁ : ℝ := ((2 : ℝ) ^ (m * n - 1))⁻¹
  let c₂ : ℝ := Real.sqrt 3 * (m : ℝ) ^ (-(((m : ℝ) + 2) / 2))
  have hHα1 : 1 ≤ absMulHeight₁ α := one_le_absMulHeight₁ α
  have hHα0 : 0 < absMulHeight₁ α := zero_lt_one.trans_le hHα1
  have hHβ0 : 0 < absMulHeight₁ β := zero_lt_one.trans_le (one_le_absMulHeight₁ β)
  by_cases hmin : minpoly ℚ α = minpoly ℚ β
  · have hp0 : minpoly ℚ α ≠ 0 := minpoly.ne_zero hα.isIntegral
    have hα_mem : α ∈ (minpoly ℚ α).rootSet ℂ := mem_rootSet.mpr ⟨hp0, minpoly.aeval ℚ α⟩
    have hβ_mem : β ∈ (minpoly ℚ α).rootSet ℂ := mem_rootSet.mpr ⟨hp0, hmin ▸ minpoly.aeval ℚ β⟩
    have hm2 : 2 ≤ m := two_le_natDegree_of_distinct_roots hα_mem hβ_mem hne
    have hpow_le : absMulHeight₁ α ^ (m * (m - 1)) ≤
        (absMulHeight₁ α * absMulHeight₁ β) ^ (m * n) := by
      rw [absMulHeight₁_eq_of_minpoly_eq hmin.symm, show n = m by dsimp [m, n]; rw [hmin],
        ← sq, ← pow_mul]
      have : m * (m - 1) ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le m 1)
      exact pow_le_pow_right₀ hHα1 (by omega)
    have hinv_le : ((absMulHeight₁ α * absMulHeight₁ β) ^ (m * n))⁻¹ ≤
        (absMulHeight₁ α ^ (m * (m - 1)))⁻¹ := inv_anti₀ (pow_pos hHα0 _) hpow_le
    have hc₂_nonneg : 0 ≤ c₂ := mul_nonneg (Real.sqrt_nonneg 3) (Real.rpow_nonneg (by positivity) _)
    calc min c₁ c₂ * ((absMulHeight₁ α * absMulHeight₁ β) ^ (m * n))⁻¹ * max 1 (max ‖α‖ ‖β‖)
        ≤ c₂ * (absMulHeight₁ α ^ (m * (m - 1)))⁻¹ * max 1 (max ‖α‖ ‖β‖) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (min_le_right c₁ c₂) hinv_le (by positivity) hc₂_nonneg) (by positivity)
      _ ≤ ‖α - β‖ := mahler_conjugate_separation_absMulHeight₁ hm2 hα_mem hβ_mem hne
  · calc min c₁ c₂ * ((absMulHeight₁ α * absMulHeight₁ β) ^ (m * n))⁻¹ * max 1 (max ‖α‖ ‖β‖)
        ≤ c₁ * ((absMulHeight₁ α * absMulHeight₁ β) ^ (m * n))⁻¹ * (max 1 ‖α‖ * max 1 ‖β‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (by positivity))
            (max_le_mul_max α β) (by positivity) (by positivity)
      _ = c₁ * ((absMulHeight₁ α * absMulHeight₁ β) ^ (m * n))⁻¹ * max 1 ‖α‖ * max 1 ‖β‖ := by ring
      _ ≤ ‖α - β‖ := norm_sub_ge_absMulHeight₁_of_minpoly_ne hα hβ hmin

/-- Universal separation of arbitrary distinct algebraic complex numbers (simplified form):
$|\alpha - \beta| \ge 2^{-m n}\, m^{-(m + 2)/2}\,
(H_{\mathrm{abs}}(\alpha) H_{\mathrm{abs}}(\beta))^{-m n}\, \max(1, |\alpha|, |\beta|)$. -/
theorem norm_sub_ge_of_isAlgebraic_ne {α β : ℂ} (hα : IsAlgebraic ℚ α)
    (hβ : IsAlgebraic ℚ β) (hne : α ≠ β) :
    ((2 : ℝ) ^ ((minpoly ℚ α).natDegree * (minpoly ℚ β).natDegree))⁻¹ *
      ((minpoly ℚ α).natDegree : ℝ) ^ (-((((minpoly ℚ α).natDegree : ℝ) + 2) / 2)) *
      ((absMulHeight₁ α * absMulHeight₁ β) ^
        ((minpoly ℚ α).natDegree * (minpoly ℚ β).natDegree))⁻¹ *
      max 1 (max ‖α‖ ‖β‖) ≤ ‖α - β‖ := by
  let m := (minpoly ℚ α).natDegree
  let n := (minpoly ℚ β).natDegree
  have hmR1 : (1 : ℝ) ≤ m := by exact_mod_cast minpoly.natDegree_pos hα.isIntegral
  have hHα0 : 0 < absMulHeight₁ α := zero_lt_one.trans_le (one_le_absMulHeight₁ α)
  have hHβ0 : 0 < absMulHeight₁ β := zero_lt_one.trans_le (one_le_absMulHeight₁ β)
  have hrpow0 : 0 ≤ (m : ℝ) ^ (-(((m : ℝ) + 2) / 2)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hrpow1 : (m : ℝ) ^ (-(((m : ℝ) + 2) / 2)) ≤ 1 := by
    rw [Real.rpow_neg (Nat.cast_nonneg _)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hmR1 (by positivity))
  have htwo_le : ((2 : ℝ) ^ (m * n))⁻¹ ≤ ((2 : ℝ) ^ (m * n - 1))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.sub_le (m * n) 1))
  have htwo_s3 : ((2 : ℝ) ^ (m * n))⁻¹ ≤ Real.sqrt 3 :=
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))).trans
      (Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num))
  have hconst : ((2 : ℝ) ^ (m * n))⁻¹ * (m : ℝ) ^ (-(((m : ℝ) + 2) / 2)) ≤
      min (((2 : ℝ) ^ (m * n - 1))⁻¹) (Real.sqrt 3 * (m : ℝ) ^ (-(((m : ℝ) + 2) / 2))) :=
    le_min ((mul_le_mul htwo_le hrpow1 hrpow0 (by positivity)).trans_eq (mul_one _))
      (mul_le_mul_of_nonneg_right htwo_s3 hrpow0)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hconst (by positivity)) (by positivity)).trans
    (norm_sub_ge_min_of_isAlgebraic_ne hα hβ hne)

end TauCeti
end
