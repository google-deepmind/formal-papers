module

public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal
public import PaperLib.Analysis.OrthogonalPolynomials.SturmLiouvilleDarboux
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import TauCeti.Probability.Moments.VanishingMoments

/-!
# Orthonormal Polynomial Operators and Cholesky--QR Weight Modifications

Operator-theoretic infrastructure for positive-leading orthonormal polynomial sequences
`IsPosOrthonormalOn μ P` on `ℝ`, symmetric tridiagonal Jacobi operators `opJacobiMatrix`,
polynomial functional calculus `opJacobiPoly`, Cholesky connection matrices `opConnectionMatrix`,
QR orthogonal factor matrices `opQRMatrix`, Jacobi similarity transformations, and non-vacuity /
atomic-root sharpness witnesses.

## Main declarations

* `Polynomial.IsPosOrthonormalOn`, `Polynomial.orthonormalFromMonic`,
  `IsMonicOrthogonalOn.isPosOrthonormalOn`, `Polynomial.exists_isPosOrthonormalOn`,
  `IsPosOrthonormalOn.hasFiniteMoments`, `IsPosOrthonormalOn.eq_of_isPosOrthonormalOn`,
  `IsPosOrthonormalOn.poly_eq_sum_of_natDegree_le`, `IsPosOrthonormalOn.hilbertBasis`,
  `IsPosOrthonormalOn.polyInner_eq_zero_of_natDegree_lt`, `IsPosOrthonormalOn.polyInner_X_pow_self`,
  `IsPosOrthonormalOn.coeFn_hilbertBasis`, `IsPosOrthonormalOn.hilbertBasis_repr_apply_apply`.
* `Polynomial.opJacobiMatrix`, `Polynomial.opJacobiPoly`, `opJacobiMatrix_symm`,
  `opJacobiMatrix_eq_zero_of_succ_lt`, `opJacobiMatrix_eq_zero_of_one_lt_dist`,
  `X_mul_eq_sum_opJacobiMatrix`, `opJacobiMatrix_succ_left`, `opJacobiMatrix_succ_left_pos`,
  `opJacobiPoly_mul`, `aeval_opJacobiMatrix_apply`.
* `Polynomial.opConnectionMatrix`, `opConnectionMatrix_eq_zero_of_lt`, `opConnectionMatrix_diag`,
  `opConnectionMatrix_diag_pos`, `poly_eq_sum_opConnectionMatrix`,
  `opConnectionMatrix_cholesky_apply`, `opConnectionMatrix_cholesky_matrix`,
  `opConnectionMatrix_cholesky_poly_eq`, `posDef_opConnectionMatrix_transpose_mul_self`,
  `opConnectionMatrix_eq_zero_of_natDegree_add_lt`, `poly_mul_eq_sum_opConnectionMatrix`,
  `hasSum_opConnectionMatrix_hilbertBasis`.
* `Polynomial.opQRMatrix`, `opQRMatrix_eq_zero_of_add_lt`, `poly_mul_eq_sum_opQRMatrix`,
  `opQRMatrix_mul_opConnectionMatrix_apply`, `opQRMatrix_mul_opConnectionMatrix_matrix`,
  `opQRMatrix_transpose_mul_self_apply`, `opQRMatrix_hasSum_transpose_mul_self`,
  `opQRMatrix_hasSum_mul_transpose`, `opQRMatrix_mul_transpose_tsum`.
* `Polynomial.opConnectionMatrix_mul_opJacobiMatrix_eq`,
  `opConnectionMatrix_mul_opJacobiMatrix_matrix`, `opConnectionMatrix_similarity_matrix`,
  `opJacobiMatrix_eq_opQRMatrix_conj`, `opJacobiMatrix_eq_opQRMatrix_conj_matrix`.
* `Polynomial.isPosOrthonormalOn_Ioo_zero_one_const_one`,
  `isPosOrthonormalOn_Ioo_zero_one_two_sub`, `isPosOrthonormalOn_Ioo_zero_one_two_sub_sq`,
  `witness_cholesky_Ioo_zero_one_two_sub`, `witness_qr_Ioo_zero_one_two_sub_sq`,
  `not_isPosOrthonormalOn_zero_measure`, `not_isPosOrthonormalOn_dirac`,
  `exists_isPosOrthonormalOn_dirac_add_Ioo`, `tsum_opQRMatrix_dirac_add_Ioo_zero`.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped Matrix Nat Polynomial

namespace Polynomial

section Helpers

private lemma integrable_withDensity_iff_mul {μ : Measure ℝ} {w g : ℝ → ℝ}
    (hwm : AEMeasurable w μ) (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x) :
    Integrable g (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) ↔
      Integrable (fun x ↦ g x * w x) μ := by
  rw [integrable_withDensity_iff_integrable_smul₀' hwm.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (hwnn.mono fun x hx ↦ by
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal hx, mul_comm])

private lemma integral_withDensity_eq_mul {μ : Measure ℝ} {w g : ℝ → ℝ}
    (hwm : AEMeasurable w μ) (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x) :
    ∫ x, g x ∂(μ.withDensity fun x ↦ ENNReal.ofReal (w x)) = ∫ x, g x * w x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hwm.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (hwnn.mono fun x hx ↦ by
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal hx, mul_comm])

private lemma sub_leading_natDegree_lt {p q : ℝ[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree = n) (hq0 : q.leadingCoeff ≠ 0) :
    p - C (p.coeff n / q.leadingCoeff) * q = 0 ∨
      (p - C (p.coeff n / q.leadingCoeff) * q).natDegree < n := by
  by_cases h0 : p - C (p.coeff n / q.leadingCoeff) * q = 0
  · exact Or.inl h0
  · refine Or.inr (lt_of_le_of_ne
      ((natDegree_sub_le _ _).trans (max_le hp ((natDegree_C_mul_le _ _).trans hq.le)))
      fun heq ↦ h0 (leadingCoeff_eq_zero.mp ?_))
    rw [leadingCoeff, heq, coeff_sub, coeff_C_mul, ← hq, ← leadingCoeff,
      div_mul_cancel₀ _ hq0, sub_self]

private lemma sum_fin_eq_sum_range {N M : ℕ} (hMN : M ≤ N) (f : ℕ → ℝ)
    (hf : ∀ k, M ≤ k → k < N → f k = 0) :
    ∑ k : Fin N, f k.val = ∑ k ∈ Finset.range M, f k := by
  rw [Fin.sum_univ_eq_sum_range]
  exact (Finset.sum_subset (Finset.range_mono hMN) fun k hk hkn ↦
    hf k (by simpa [Finset.mem_range] using hkn) (Finset.mem_range.mp hk)).symm

private lemma exists_upperTriangular_inv {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ}
    (hU : ∀ i j : Fin N, j < i → R i j = 0) (hD : ∀ i : Fin N, 0 < R i i) :
    IsUnit R ∧ ∀ i j : Fin N, j < i → R⁻¹ i j = 0 := by
  have hDet : R.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular fun i j hij ↦ hU i j hij]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hD i).ne'
  refine ⟨(Matrix.isUnit_iff_isUnit_det R).mpr (Ne.isUnit hDet), ?_⟩
  have hRB : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R (Ne.isUnit hDet)
  have hdown : ∀ m : ℕ, ∀ a j : Fin N, N - a.val ≤ m → j < a → R⁻¹ a j = 0 := by
    intro m; induction m with
    | zero => intro a j ha _; omega
    | succ m ih =>
      intro a j ha hja
      have h0 : (R * R⁻¹) a j = 0 := by rw [hRB, Matrix.one_apply_ne (Fin.ne_of_gt hja)]
      rw [Matrix.mul_apply, Finset.sum_eq_single a (fun k _ hka ↦ by
        rcases lt_or_gt_of_ne hka with hlt | hgt
        · rw [hU a k hlt, zero_mul]
        · rw [ih k j (by omega) (lt_trans hja hgt), mul_zero])
        (fun ha' ↦ absurd (Finset.mem_univ a) ha')] at h0
      exact (mul_eq_zero.mp h0).resolve_left (hD a).ne'
  exact fun i j hij ↦ hdown N i j (by omega) hij

private lemma exp_moment_withDensity_poly {μ : Measure ℝ} {w : ℝ → ℝ}
    (hwm : AEMeasurable w μ) (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (q : ℝ[X]) (hwq : ∀ᵐ x ∂μ, w x = q.eval x)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) μ) :
    ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ ↦ Real.exp (b * |x|))
      (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) := by
  obtain ⟨a, ha, hexpa⟩ := hexp
  have hb : 0 < a / 2 := half_pos ha
  refine ⟨a / 2, hb, (integrable_withDensity_iff_mul hwm hwnn).mpr ?_⟩
  have hmono : ∀ k : ℕ, Integrable (fun x : ℝ ↦ Real.exp ((a / 2) * |x|) * x ^ k) μ := fun k ↦ by
    refine (hexpa.const_mul ((k ! : ℝ) / (a / 2) ^ k)).mono
      (((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
        (continuous_pow k)).aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ ?_)
    have hpow := Real.pow_div_factorial_le_exp (a / 2 * |x|) (mul_nonneg hb.le (abs_nonneg x)) k
    have hfac : (0 : ℝ) < k ! := Nat.cast_pos.mpr k.factorial_pos
    have hbp : (0 : ℝ) < (a / 2) ^ k := pow_pos hb k
    have hxpow : |x| ^ k ≤ ((k ! : ℝ) / (a / 2) ^ k) * Real.exp (a / 2 * |x|) := by
      rw [mul_pow] at hpow
      calc |x| ^ k = ((k ! : ℝ) / (a / 2) ^ k) * ((a / 2) ^ k * |x| ^ k / (k ! : ℝ)) := by
            field_simp [hfac.ne', hbp.ne']
        _ ≤ ((k ! : ℝ) / (a / 2) ^ k) * Real.exp (a / 2 * |x|) := by gcongr
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hbp.le) (Real.exp_pos _).le)]
    calc Real.exp ((a / 2) * |x|) * |x| ^ k
        ≤ Real.exp ((a / 2) * |x|) * (((k ! : ℝ) / (a / 2) ^ k) * Real.exp (a / 2 * |x|)) := by
          gcongr
      _ = ((k ! : ℝ) / (a / 2) ^ k) * Real.exp (a * |x|) := by
          rw [mul_left_comm, ← Real.exp_add, show a / 2 * |x| + a / 2 * |x| = a * |x| by ring]
  have hpoly : Integrable (fun x : ℝ ↦ Real.exp ((a / 2) * |x|) * q.eval x) μ := by
    have hsum : (fun x : ℝ ↦ Real.exp ((a / 2) * |x|) * q.eval x) = fun x ↦
        ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * (Real.exp ((a / 2) * |x|) * x ^ k) := by
      ext x; rw [q.eval_eq_sum_range, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]; exact integrable_finsetSum _ fun k _ ↦ (hmono k).const_mul (q.coeff k)
  exact hpoly.congr (hwq.mono fun x hx ↦ by dsimp only; rw [hx])

end Helpers

/-! ### Positive-leading orthonormal polynomial systems and completeness -/

section PosOrthonormal

/-- A polynomial sequence `P : ℕ → ℝ[X]` is positive-leading orthonormal for `μ` if it is
orthonormal in `L²(μ)` and each `P n` has exact degree `n` with strictly positive leading coeff. -/
@[expose] def IsPosOrthonormalOn (μ : Measure ℝ) (P : ℕ → ℝ[X]) : Prop :=
  MeasureTheory.IsOrthonormalPolySystem μ P ∧
    ∀ n : ℕ, (P n).natDegree = n ∧ 0 < (P n).leadingCoeff

theorem isPosOrthonormalOn_def (μ : Measure ℝ) (P : ℕ → ℝ[X]) :
    IsPosOrthonormalOn μ P ↔
      MeasureTheory.IsOrthonormalPolySystem μ P ∧
        ∀ n : ℕ, (P n).natDegree = n ∧ 0 < (P n).leadingCoeff := Iff.rfl

@[simp, grind =] theorem isPosOrthonormalOn_iff {μ : Measure ℝ} {P : ℕ → ℝ[X]} :
    IsPosOrthonormalOn μ P ↔
      MeasureTheory.IsOrthonormalPolySystem μ P ∧
        ∀ n : ℕ, (P n).natDegree = n ∧ 0 < (P n).leadingCoeff := Iff.rfl

/-- Normalize a monic polynomial sequence `P_m` by its squared norms `h`. -/
@[expose] noncomputable def orthonormalFromMonic (P_m : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) : ℝ[X] :=
  C ((Real.sqrt (h n))⁻¹) * P_m n

theorem orthonormalFromMonic_def (P_m : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) :
    orthonormalFromMonic P_m h n = C ((Real.sqrt (h n))⁻¹) * P_m n := rfl

@[simp, grind =]
theorem orthonormalFromMonic_apply (P_m : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    (orthonormalFromMonic P_m h n).eval x = (Real.sqrt (h n))⁻¹ * (P_m n).eval x := by
  simp [orthonormalFromMonic_def]

@[simp, grind =]
theorem orthonormalFromMonic_zero (P_m : ℕ → ℝ[X]) (h : ℕ → ℝ) (hm0 : P_m 0 = 1) :
    orthonormalFromMonic P_m h 0 = C ((Real.sqrt (h 0))⁻¹) := by
  simp [orthonormalFromMonic_def, hm0]

namespace IsPosOrthonormalOn

variable {μ : Measure ℝ} {P : ℕ → ℝ[X]}

lemma isOrthonormalPolySystem (hP : IsPosOrthonormalOn μ P) :
    MeasureTheory.IsOrthonormalPolySystem μ P := hP.1

lemma natDegree_eq (hP : IsPosOrthonormalOn μ P) (n : ℕ) : (P n).natDegree = n := (hP.2 n).1

lemma leadingCoeff_pos (hP : IsPosOrthonormalOn μ P) (n : ℕ) : 0 < (P n).leadingCoeff :=
  (hP.2 n).2

lemma ne_zero (hP : IsPosOrthonormalOn μ P) (n : ℕ) : P n ≠ 0 :=
  hP.isOrthonormalPolySystem.ne_zero n

lemma degree_eq (hP : IsPosOrthonormalOn μ P) (n : ℕ) : (P n).degree = (n : WithBot ℕ) := by
  rw [degree_eq_natDegree (hP.ne_zero n), hP.natDegree_eq n]

lemma memLp (hP : IsPosOrthonormalOn μ P) (n : ℕ) : MemLp (fun x : ℝ ↦ (P n).eval x) 2 μ :=
  hP.isOrthonormalPolySystem.memLp n

lemma polyInner_eq (hP : IsPosOrthonormalOn μ P) (m n : ℕ) :
    polyInner μ (P m) (P n) = if m = n then 1 else 0 :=
  hP.isOrthonormalPolySystem.polyInner_eq m n

lemma polyInner_self (hP : IsPosOrthonormalOn μ P) (n : ℕ) : polyInner μ (P n) (P n) = 1 :=
  hP.isOrthonormalPolySystem.polyInner_self n

lemma polyInner_ne (hP : IsPosOrthonormalOn μ P) {m n : ℕ} (hmn : m ≠ n) :
    polyInner μ (P m) (P n) = 0 := hP.isOrthonormalPolySystem.polyInner_ne hmn

private lemma exists_sum_repr (hP : IsPosOrthonormalOn μ P) :
    ∀ (d : ℕ) (q : ℝ[X]), q.natDegree ≤ d →
      ∃ c : ℕ → ℝ, q = ∑ i ∈ Finset.range (d + 1), C (c i) * P i := by
  intro d; induction d with
  | zero =>
    intro q hq
    have hP0 : P 0 = C ((P 0).leadingCoeff) := by
      conv_rhs => rw [leadingCoeff, hP.natDegree_eq 0]
      exact eq_C_of_natDegree_le_zero (hP.natDegree_eq 0).le
    refine ⟨fun _ ↦ q.coeff 0 / (P 0).leadingCoeff, ?_⟩
    rw [Finset.range_one, Finset.sum_singleton]; nth_rw 2 [hP0]
    rw [← C.map_mul, div_mul_cancel₀ _ (hP.leadingCoeff_pos 0).ne']
    exact eq_C_of_natDegree_le_zero hq
  | succ d ih =>
    intro q hq
    let a : ℝ := q.coeff (d + 1) / (P (d + 1)).leadingCoeff
    let r : ℝ[X] := q - C a * P (d + 1)
    have hr_deg : r.natDegree ≤ d := by
      rcases sub_leading_natDegree_lt hq (hP.natDegree_eq (d + 1))
          (hP.leadingCoeff_pos (d + 1)).ne' with h0 | hlt
      · change r = 0 at h0; simp [h0]
      · exact Nat.le_of_lt_succ hlt
    obtain ⟨c', hc'⟩ := ih r hr_deg
    refine ⟨fun i ↦ if i = d + 1 then a else c' i, ?_⟩
    rw [Finset.sum_range_succ]; simp only [↓reduceIte]
    have hsum : ∑ i ∈ Finset.range (d + 1), C (if i = d + 1 then a else c' i) * P i =
        ∑ i ∈ Finset.range (d + 1), C (c' i) * P i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_range.mp hi).ne]
    rw [hsum, ← hc']; simp [r]

theorem memLp_eval (hP : IsPosOrthonormalOn μ P) (q : ℝ[X]) : MemLp (fun x : ℝ ↦ q.eval x) 2 μ := by
  obtain ⟨c, hc⟩ := hP.exists_sum_repr q.natDegree q le_rfl
  have hfun : (fun x : ℝ ↦ q.eval x) =
      ∑ i ∈ Finset.range (q.natDegree + 1), fun x : ℝ ↦ c i * (P i).eval x := by
    ext x; conv_lhs => rw [hc]
    rw [eval_finsetSum, Finset.sum_apply]; simp [eval_mul]
  rw [hfun]; exact memLp_finsetSum' _ fun i _ ↦ (hP.memLp i).const_mul (c i)

theorem integrable_mul_eval (hP : IsPosOrthonormalOn μ P) (f g : ℝ[X]) :
    Integrable (fun x : ℝ ↦ f.eval x * g.eval x) μ :=
  (hP.memLp_eval f).integrable_mul (hP.memLp_eval g)

/-- Every measure admitting a positive-leading orthonormal polynomial system has finite moments. -/
theorem hasFiniteMoments (hP : IsPosOrthonormalOn μ P) : HasFiniteMoments μ :=
  hasFiniteMoments_iff.mpr fun k ↦ by
    simpa [Pi.mul_def] using (hP.memLp_eval (X ^ k)).integrable_mul (hP.memLp_eval 1)

theorem isFiniteMeasure (hP : IsPosOrthonormalOn μ P) : IsFiniteMeasure μ :=
  isFiniteMeasure_of_hasFiniteMoments hP.hasFiniteMoments

/-- Expansion of a polynomial of degree at most `d` in the orthonormal basis `{P i}`. -/
theorem poly_eq_sum_of_natDegree_le (hP : IsPosOrthonormalOn μ P) {q : ℝ[X]} {d : ℕ}
    (hq : q.natDegree ≤ d) :
    q = ∑ i ∈ Finset.range (d + 1), C (polyInner μ q (P i)) * P i := by
  obtain ⟨c, hc⟩ := hP.exists_sum_repr d q hq
  conv_lhs => rw [hc]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hc, polyInner_sum_eq_coeff hP.isOrthonormalPolySystem]; simp [hi]

theorem poly_eq_sum (hP : IsPosOrthonormalOn μ P) (q : ℝ[X]) :
    q = ∑ i ∈ Finset.range (q.natDegree + 1), C (polyInner μ q (P i)) * P i :=
  hP.poly_eq_sum_of_natDegree_le le_rfl

/-- Orthogonality of `P n` to all polynomials of degree strictly below `n`. -/
theorem polyInner_eq_zero_of_natDegree_lt (hP : IsPosOrthonormalOn μ P) {q : ℝ[X]} {n : ℕ}
    (hq : q = 0 ∨ q.natDegree < n) : polyInner μ q (P n) = 0 := by
  rcases hq with rfl | hdeg
  · exact polyInner_zero_left μ (P n)
  · obtain ⟨c, hc⟩ := hP.exists_sum_repr (n - 1) q (by omega)
    rw [hc, polyInner_sum_eq_coeff hP.isOrthonormalPolySystem]; simp [show ¬ n < n - 1 + 1 by omega]

theorem polyInner_X_pow_self (hP : IsPosOrthonormalOn μ P) (n : ℕ) :
    polyInner μ (X ^ n) (P n) = 1 / (P n).leadingCoeff := by
  have hr := sub_leading_natDegree_lt (natDegree_X_pow_le n) (hP.natDegree_eq n)
    (hP.leadingCoeff_pos n).ne'
  rw [coeff_X_pow_self] at hr
  have h0 := hP.polyInner_eq_zero_of_natDegree_lt hr
  rw [polyInner_sub_left hP.hasFiniteMoments, polyInner_C_mul_left, hP.polyInner_self,
    mul_one, sub_eq_zero] at h0
  simpa [one_div] using h0

/-- Uniqueness of positive-leading orthonormal polynomial systems for a measure `μ`. -/
theorem eq_of_isPosOrthonormalOn {Q : ℕ → ℝ[X]}
    (hP : IsPosOrthonormalOn μ P) (hQ : IsPosOrthonormalOn μ Q) : P = Q := by
  funext n
  have hzero : ∀ i ∈ Finset.range n, polyInner μ (Q n) (P i) = 0 := fun i hi ↦ by
    rw [polyInner_comm]
    exact hQ.polyInner_eq_zero_of_natDegree_lt
      (Or.inr (by rw [hP.natDegree_eq]; exact Finset.mem_range.mp hi))
  have hQn : Q n = C (polyInner μ (Q n) (P n)) * P n := by
    conv_lhs => rw [hP.poly_eq_sum_of_natDegree_le (hQ.natDegree_eq n).le]
    rw [Finset.sum_range_succ,
      Finset.sum_eq_zero (fun i hi ↦ by rw [hzero i hi, map_zero, zero_mul]), zero_add]
  have hnorm : polyInner μ (Q n) (P n) ^ 2 = 1 := by
    have h1 := hQ.polyInner_self n; conv_lhs at h1 => rw [hQn]
    rw [polyInner_C_mul_left, polyInner_C_mul_right, hP.polyInner_self] at h1; linarith
  have hc0 : polyInner μ (Q n) (P n) ≠ 0 := fun hc ↦ by
    rw [hc, zero_pow two_ne_zero] at hnorm; norm_num at hnorm
  have hlead : (Q n).leadingCoeff = polyInner μ (Q n) (P n) * (P n).leadingCoeff := by
    conv_lhs => rw [hQn, leadingCoeff, natDegree_C_mul hc0, coeff_C_mul, ← leadingCoeff]
  have hpos : 0 < polyInner μ (Q n) (P n) :=
    pos_of_mul_pos_left (hlead ▸ hQ.leadingCoeff_pos n) (hP.leadingCoeff_pos n).le
  have hcn : polyInner μ (Q n) (P n) = 1 := by nlinarith
  rw [hQn, hcn, map_one, one_mul]

/-- Hilbert basis of `Lp ℝ 2 μ` formed by `P` under a positive-rate exponential moment on `μ`. -/
def hilbertBasis (hP : IsPosOrthonormalOn μ P)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) μ) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 μ) := by
  let v : ℕ → Lp ℝ 2 μ := fun n ↦ (hP.memLp n).toLp (fun x : ℝ ↦ (P n).eval x)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro m n
    rw [MeasureTheory.L2.inner_def, ← hP.polyInner_eq m n, polyInner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hP.memLp m).coeFn_toLp, (hP.memLp n).coeFn_toLp] with x hm hn
    rw [hm, hn, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  have hbot : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro f hf; rw [Submodule.mem_orthogonal] at hf
    have hPzero : ∀ n : ℕ, ∫ x, (P n).eval x * f x ∂μ = 0 := fun n ↦ by
      have hfn := hf (v n) (Submodule.subset_span ⟨n, rfl⟩)
      rw [MeasureTheory.L2.inner_def] at hfn
      refine (integral_congr_ae ?_).symm.trans hfn
      filter_upwards [(hP.memLp n).coeFn_toLp] with x hn
      rw [hn, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
    have hmom : ∀ k : ℕ, ∫ x : ℝ, (algebraMap ℝ ℝ x) ^ k * f x ∂μ = 0 := fun k ↦ by
      obtain ⟨c, hc⟩ := hP.exists_sum_repr k (X ^ k) (natDegree_X_pow_le k)
      have hfun : (fun x : ℝ ↦ (algebraMap ℝ ℝ x) ^ k * f x) =
          fun x ↦ ∑ i ∈ Finset.range (k + 1), c i * ((P i).eval x * f x) := by
        ext x; have hpx : x ^ k = (X ^ k : ℝ[X]).eval x := by simp
        rw [Algebra.algebraMap_self, RingHom.id_apply, hpx, hc, eval_finsetSum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_assoc]
      rw [hfun, integral_finsetSum _ fun i _ ↦
        (((hP.memLp i).integrable_mul (Lp.memLp f)).const_mul (c i)).congr
          (Filter.Eventually.of_forall fun _ ↦ by simp)]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hPzero i, mul_zero]
    exact Lp.eq_zero_iff_ae_eq_zero.mpr
      (TauCeti.ae_eq_zero_of_forall_moment_eq_zero_of_exists_integrable_exp hexp (Lp.memLp f) hmom)
  exact HilbertBasis.mkOfOrthogonalEqBot hv hbot

/-- Almost-everywhere equality between the Hilbert-basis element `n` and evaluation of `P n`. -/
theorem coeFn_hilbertBasis (hP : IsPosOrthonormalOn μ P)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) μ) (n : ℕ) :
    ⇑(hP.hilbertBasis hexp n) =ᵐ[μ] fun x : ℝ ↦ (P n).eval x := by
  simpa [hilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot] using (hP.memLp n).coeFn_toLp

/-- Integral formula for Hilbert-basis expansion coefficients in `{P n}`. -/
theorem hilbertBasis_repr_apply_apply (hP : IsPosOrthonormalOn μ P)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) μ)
    (f : Lp ℝ 2 μ) (n : ℕ) :
    (hP.hilbertBasis hexp).repr f n = ∫ x, (P n).eval x * f x ∂μ := by
  rw [(hP.hilbertBasis hexp).repr_apply_apply, MeasureTheory.L2.inner_def]
  exact integral_congr_ae ((hP.coeFn_hilbertBasis hexp n).mono fun x hx ↦ by
    dsimp only; rw [hx, RCLike.inner_apply, RCLike.conj_to_real, mul_comm])

end IsPosOrthonormalOn

/-- Rescaling a monic orthogonal polynomial system yields a positive-leading orthonormal system. -/
theorem IsMonicOrthogonalOn.isPosOrthonormalOn {s : Set ℝ} {w : ℝ → ℝ} {P_m : ℕ → ℝ[X]}
    {h : ℕ → ℝ} (hO : IsMonicOrthogonalOn s w P_m h) (hs : MeasurableSet s)
    (hwm : AEMeasurable w (volume.restrict s)) (hw : ∀ x ∈ s, 0 ≤ w x) :
    IsPosOrthonormalOn ((volume.restrict s).withDensity fun x ↦ ENNReal.ofReal (w x))
      (orthonormalFromMonic P_m h) := by
  let μ := (volume.restrict s).withDensity fun x ↦ ENNReal.ofReal (w x)
  have hwnn : ∀ᵐ x ∂(volume.restrict s), 0 ≤ w x := (ae_restrict_mem hs).mono fun _ hx ↦ hw _ hx
  have hmem : ∀ n : ℕ, MemLp (fun x : ℝ ↦ (orthonormalFromMonic P_m h n).eval x) 2 μ := fun n ↦ by
    rw [memLp_two_iff_integrable_sq (Polynomial.continuous _).aestronglyMeasurable,
      integrable_withDensity_iff_mul hwm hwnn]
    have hfun : (fun x : ℝ ↦ ((orthonormalFromMonic P_m h n).eval x) ^ 2 * w x) =
        fun x ↦ (h n)⁻¹ * ((P_m n).eval x * (P_m n).eval x * w x) := by
      ext x; rw [orthonormalFromMonic_apply, mul_pow, inv_pow, Real.sq_sqrt (hO.normSq_pos n).le]
      ring
    rw [hfun]; exact (hO.integrable n n).const_mul (h n)⁻¹
  have hortho : ∀ m n : ℕ,
      polyInner μ (orthonormalFromMonic P_m h m) (orthonormalFromMonic P_m h n) =
        if m = n then 1 else 0 := fun m n ↦ by
    rw [polyInner_def, integral_withDensity_eq_mul hwm hwnn]
    have hfun : (fun x : ℝ ↦
          (orthonormalFromMonic P_m h m).eval x * (orthonormalFromMonic P_m h n).eval x * w x) =
        fun x ↦ (Real.sqrt (h m))⁻¹ * (Real.sqrt (h n))⁻¹ *
          ((P_m m).eval x * (P_m n).eval x * w x) := by
      ext x; simp only [orthonormalFromMonic_apply]; ring
    rw [hfun, integral_const_mul, hO.ortho m n]
    split_ifs with hmn
    · subst hmn; have hsq : Real.sqrt (h m) ^ 2 = h m := Real.sq_sqrt (hO.normSq_pos m).le
      field_simp [(Real.sqrt_pos.mpr (hO.normSq_pos m)).ne', hsq]; linarith
    · simp
  refine ⟨isOrthonormalPolySystem_iff.mpr ⟨hmem, hortho⟩, fun n ↦ ?_⟩
  have hcn : (Real.sqrt (h n))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (hO.normSq_pos n)).ne'
  refine ⟨by rw [orthonormalFromMonic_def, natDegree_C_mul hcn, hO.natDegree n], ?_⟩
  rw [orthonormalFromMonic_def, leadingCoeff, natDegree_C_mul hcn, coeff_C_mul, ← leadingCoeff,
    (hO.monic n).leadingCoeff, mul_one]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (hO.normSq_pos n))

private noncomputable def gramSchmidtMeasureMonic (μ : Measure ℝ) : ℕ → ℝ[X] :=
  WellFounded.fix Nat.lt_wfRel.wf fun n rec ↦
    X ^ n - ∑ j ∈ (Finset.range n).attach,
      C (polyInner μ (X ^ n) (rec j.val (Finset.mem_range.mp j.property)) /
        polyInner μ (rec j.val (Finset.mem_range.mp j.property))
          (rec j.val (Finset.mem_range.mp j.property))) *
      rec j.val (Finset.mem_range.mp j.property)

private lemma gramSchmidtMeasureMonic_eq (μ : Measure ℝ) (n : ℕ) :
    gramSchmidtMeasureMonic μ n =
      X ^ n - ∑ j ∈ Finset.range n,
        C (polyInner μ (X ^ n) (gramSchmidtMeasureMonic μ j) /
          polyInner μ (gramSchmidtMeasureMonic μ j) (gramSchmidtMeasureMonic μ j)) *
        gramSchmidtMeasureMonic μ j := by
  conv_lhs => rw [gramSchmidtMeasureMonic, WellFounded.fix_eq]
  congr 1; rw [← Finset.sum_attach (Finset.range n)]; rfl

private lemma gramSchmidtMeasureMonic_monic_and_natDegree (μ : Measure ℝ) (n : ℕ) :
    (gramSchmidtMeasureMonic μ n).Monic ∧ (gramSchmidtMeasureMonic μ n).natDegree = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [gramSchmidtMeasureMonic_eq]
    have hdeg : (∑ j ∈ Finset.range n,
        C (polyInner μ (X ^ n) (gramSchmidtMeasureMonic μ j) /
          polyInner μ (gramSchmidtMeasureMonic μ j) (gramSchmidtMeasureMonic μ j)) *
        gramSchmidtMeasureMonic μ j).degree < (X ^ n : ℝ[X]).degree := by
      refine Finset.sum_induction _ (fun q : ℝ[X] ↦ q.degree < (X ^ n : ℝ[X]).degree)
        (fun _ _ ha hb ↦ lt_of_le_of_lt (degree_add_le _ _) (max_lt ha hb))
        (by rw [degree_zero, degree_X_pow]; exact WithBot.bot_lt_coe n) fun j hj ↦ ?_
      have hjn : j < n := Finset.mem_range.mp hj
      rw [degree_X_pow]
      calc (C _ * gramSchmidtMeasureMonic μ j).degree
          ≤ (C _).degree + (gramSchmidtMeasureMonic μ j).degree := degree_mul_le _ _
        _ ≤ 0 + (gramSchmidtMeasureMonic μ j).degree := by gcongr; exact degree_C_le
        _ = (gramSchmidtMeasureMonic μ j).degree := zero_add _
        _ ≤ ((gramSchmidtMeasureMonic μ j).natDegree : WithBot ℕ) := degree_le_natDegree
        _ = (j : WithBot ℕ) := by rw [(ih j hjn).2]
        _ < (n : WithBot ℕ) := WithBot.coe_lt_coe.mpr hjn
    refine ⟨(monic_X_pow n).sub_of_left hdeg, ?_⟩
    have hdeq := degree_sub_eq_left_of_degree_lt hdeg
    rw [degree_X_pow] at hdeq; exact natDegree_eq_of_degree_eq_some hdeq

/-- Existence of a positive-leading orthonormal polynomial system for any Borel measure `μ` on `ℝ`
with finite moments and strictly positive polynomial quadratic form. -/
theorem exists_isPosOrthonormalOn {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (hPos : ∀ q : ℝ[X], q ≠ 0 → 0 < polyInner μ q q) :
    ∃ P : ℕ → ℝ[X], IsPosOrthonormalOn μ P := by
  let Pm := gramSchmidtMeasureMonic μ
  have hnorm_pos : ∀ n : ℕ, 0 < polyInner μ (Pm n) (Pm n) := fun n ↦
    hPos (Pm n) (gramSchmidtMeasureMonic_monic_and_natDegree μ n).1.ne_zero
  have hortho : ∀ n : ℕ, ∀ m < n, polyInner μ (Pm m) (Pm n) = 0 := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro m hmn
      have hsymm : ∀ j < n, j ≠ m → polyInner μ (Pm j) (Pm m) = 0 := fun j hjn hne ↦ by
        rcases lt_or_gt_of_ne hne with hjm | hmj
        · exact ih m hmn j hjm
        · rw [polyInner_comm]; exact ih j hjn m hmj
      rw [polyInner_comm]; conv_lhs => dsimp only [Pm]; rw [gramSchmidtMeasureMonic_eq]
      rw [polyInner_sub_left hμ, polyInner_sum_left hμ,
        Finset.sum_eq_single m (fun j hj hne ↦ by
          rw [polyInner_C_mul_left, hsymm j (Finset.mem_range.mp hj) hne, mul_zero])
          (fun hm ↦ absurd (Finset.mem_range.mpr hmn) hm),
        polyInner_C_mul_left, div_mul_cancel₀ _ (hnorm_pos m).ne', sub_self]
  let h : ℕ → ℝ := fun n ↦ polyInner μ (Pm n) (Pm n)
  let P := orthonormalFromMonic Pm h
  refine ⟨P, isOrthonormalPolySystem_iff.mpr ⟨fun n ↦ memLp_two_eval_of_hasFiniteMoments hμ (P n),
    fun m n ↦ ?_⟩, fun n ↦ ?_⟩
  · simp only [P, orthonormalFromMonic_def, polyInner_C_mul_left, polyInner_C_mul_right]
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · simp [hlt.ne, hortho n m hlt]
    · simp only [↓reduceIte]
      change (Real.sqrt (h m))⁻¹ * ((Real.sqrt (h m))⁻¹ * h m) = 1
      rw [← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt (hnorm_pos m).le,
        inv_mul_cancel₀ (hnorm_pos m).ne']
    · rw [show (if m = n then (1 : ℝ) else 0) = 0 from by simp [hgt.ne'],
        polyInner_comm, hortho m n hgt, mul_zero, mul_zero]
  · have hcn : (Real.sqrt (h n))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (hnorm_pos n)).ne'
    have hmn := gramSchmidtMeasureMonic_monic_and_natDegree μ n
    refine ⟨by dsimp only [P]; rw [orthonormalFromMonic_def, natDegree_C_mul hcn, hmn.2], ?_⟩
    dsimp only [P]
    rw [orthonormalFromMonic_def, leadingCoeff, natDegree_C_mul hcn, coeff_C_mul, ← leadingCoeff,
      hmn.1.leadingCoeff, mul_one]
    exact inv_pos.mpr (Real.sqrt_pos.mpr (hnorm_pos n))

end PosOrthonormal

/-! ### Jacobi operators and polynomial functional calculus -/

section JacobiOperators

/-- The `(i, j)`-entry of the Jacobi matrix `X_P` representing multiplication by `X` in `P`. -/
@[expose] def opJacobiMatrix (μ : Measure ℝ) (P : ℕ → ℝ[X]) (i j : ℕ) : ℝ :=
  polyInner μ (P i) (X * P j)

theorem opJacobiMatrix_def (μ : Measure ℝ) (P : ℕ → ℝ[X]) (i j : ℕ) :
    opJacobiMatrix μ P i j = polyInner μ (P i) (X * P j) := rfl

/-- The `(i, j)`-entry of the polynomial functional calculus `q(X_P)`. -/
@[expose] def opJacobiPoly (μ : Measure ℝ) (P : ℕ → ℝ[X]) (q : ℝ[X]) (i j : ℕ) : ℝ :=
  polyInner μ (P i) (q * P j)

theorem opJacobiPoly_def (μ : Measure ℝ) (P : ℕ → ℝ[X]) (q : ℝ[X]) (i j : ℕ) :
    opJacobiPoly μ P q i j = polyInner μ (P i) (q * P j) := rfl

@[simp, grind =] theorem opJacobiPoly_X (μ : Measure ℝ) (P : ℕ → ℝ[X]) (i j : ℕ) :
    opJacobiPoly μ P X i j = opJacobiMatrix μ P i j := rfl

@[simp, grind =] theorem opJacobiPoly_zero (μ : Measure ℝ) (P : ℕ → ℝ[X]) (i j : ℕ) :
    opJacobiPoly μ P 0 i j = 0 := by simp [opJacobiPoly_def]

@[simp, grind =] theorem opJacobiPoly_neg (μ : Measure ℝ) (P : ℕ → ℝ[X]) (q : ℝ[X]) (i j : ℕ) :
    opJacobiPoly μ P (-q) i j = -opJacobiPoly μ P q i j := by simp [opJacobiPoly_def, neg_mul]

@[simp, grind =]
theorem opJacobiPoly_C_mul (μ : Measure ℝ) (P : ℕ → ℝ[X]) (c : ℝ) (q : ℝ[X]) (i j : ℕ) :
    opJacobiPoly μ P (C c * q) i j = c * opJacobiPoly μ P q i j := by
  simp [opJacobiPoly_def, mul_assoc]

@[simp, grind =]
theorem opJacobiPoly_smul (μ : Measure ℝ) (P : ℕ → ℝ[X]) (c : ℝ) (q : ℝ[X]) (i j : ℕ) :
    opJacobiPoly μ P (c • q) i j = c * opJacobiPoly μ P q i j := by
  rw [smul_eq_C_mul, opJacobiPoly_C_mul]

theorem opJacobiPoly_symm (μ : Measure ℝ) (P : ℕ → ℝ[X]) (q : ℝ[X]) (i j : ℕ) :
    opJacobiPoly μ P q i j = opJacobiPoly μ P q j i := by
  rw [opJacobiPoly_def, opJacobiPoly_def, ← polyInner_mul_left_comm, polyInner_comm]

/-- Symmetry of the Jacobi operator matrix `(X_P)_{i, j} = (X_P)_{j, i}`. -/
theorem opJacobiMatrix_symm (μ : Measure ℝ) (P : ℕ → ℝ[X]) (i j : ℕ) :
    opJacobiMatrix μ P i j = opJacobiMatrix μ P j i := opJacobiPoly_symm μ P X i j

theorem opJacobiPoly_add {μ : Measure ℝ} {P : ℕ → ℝ[X]} (hμ : HasFiniteMoments μ)
    (q₁ q₂ : ℝ[X]) (i j : ℕ) :
    opJacobiPoly μ P (q₁ + q₂) i j = opJacobiPoly μ P q₁ i j + opJacobiPoly μ P q₂ i j := by
  simp_rw [opJacobiPoly_def, add_mul]; exact polyInner_add_right hμ (P i) (q₁ * P j) (q₂ * P j)

theorem opJacobiPoly_sub {μ : Measure ℝ} {P : ℕ → ℝ[X]} (hμ : HasFiniteMoments μ)
    (q₁ q₂ : ℝ[X]) (i j : ℕ) :
    opJacobiPoly μ P (q₁ - q₂) i j = opJacobiPoly μ P q₁ i j - opJacobiPoly μ P q₂ i j := by
  simp_rw [opJacobiPoly_def, sub_mul]; exact polyInner_sub_right hμ (P i) (q₁ * P j) (q₂ * P j)

section WithPosOrtho

variable {μ : Measure ℝ} {P : ℕ → ℝ[X]}

@[grind =] theorem opJacobiPoly_one (hP : IsPosOrthonormalOn μ P) (i j : ℕ) :
    opJacobiPoly μ P 1 i j = if i = j then 1 else 0 := by
  rw [opJacobiPoly_def, one_mul, hP.polyInner_eq]

@[grind =] theorem opJacobiPoly_C (hP : IsPosOrthonormalOn μ P) (c : ℝ) (i j : ℕ) :
    opJacobiPoly μ P (C c) i j = if i = j then c else 0 := by
  rw [← mul_one (C c), opJacobiPoly_C_mul, opJacobiPoly_one hP]; split_ifs <;> simp

theorem opJacobiPoly_eq_zero_of_natDegree_lt (hP : IsPosOrthonormalOn μ P)
    {q : ℝ[X]} {i j : ℕ} (h : j + q.natDegree < i ∨ i + q.natDegree < j) :
    opJacobiPoly μ P q i j = 0 := by
  have hleft : ∀ a b : ℕ, b + q.natDegree < a → opJacobiPoly μ P q a b = 0 := fun a b hab ↦ by
    rw [opJacobiPoly_def, polyInner_comm]
    refine hP.polyInner_eq_zero_of_natDegree_lt ?_
    by_cases hq : q = 0
    · exact Or.inl (by simp [hq])
    · exact Or.inr ((natDegree_mul_le).trans_lt (by rw [hP.natDegree_eq b]; omega))
  rcases h with h₁ | h₂
  · exact hleft i j h₁
  · rw [opJacobiPoly_symm]; exact hleft j i h₂

/-- Tridiagonality of `opJacobiMatrix`: entries vanish when `j + 1 < i` or `i + 1 < j`. -/
theorem opJacobiMatrix_eq_zero_of_succ_lt (hP : IsPosOrthonormalOn μ P)
    {i j : ℕ} (hij : j + 1 < i ∨ i + 1 < j) : opJacobiMatrix μ P i j = 0 :=
  opJacobiPoly_eq_zero_of_natDegree_lt hP (q := X) (by simpa using hij)

/-- Tridiagonality of `opJacobiMatrix` expressed via `1 < |(i : ℤ) - j|`. -/
theorem opJacobiMatrix_eq_zero_of_one_lt_dist (hP : IsPosOrthonormalOn μ P)
    {i j : ℕ} (hij : 1 < ((i : ℤ) - j).natAbs) : opJacobiMatrix μ P i j = 0 :=
  opJacobiMatrix_eq_zero_of_succ_lt hP (by omega)

/-- Orthonormal three-term recurrence `X * P j = ∑ i ∈ range (j + 2), (X_P)_{i,j} * P i`. -/
theorem X_mul_eq_sum_opJacobiMatrix (hP : IsPosOrthonormalOn μ P) (j : ℕ) :
    X * P j = ∑ i ∈ Finset.range (j + 2), C (opJacobiMatrix μ P i j) * P i := by
  have hdeg : (X * P j).natDegree ≤ j + 1 :=
    (natDegree_mul_le).trans (by rw [natDegree_X, hP.natDegree_eq j]; omega)
  simpa only [opJacobiMatrix_def, polyInner_comm] using hP.poly_eq_sum_of_natDegree_le hdeg

/-- Subdiagonal Jacobi entry `(X_P)_{j+1, j} = k_j(P) / k_{j+1}(P)`. -/
theorem opJacobiMatrix_succ_left (hP : IsPosOrthonormalOn μ P) (j : ℕ) :
    opJacobiMatrix μ P (j + 1) j = (P j).leadingCoeff / (P (j + 1)).leadingCoeff := by
  have hdeg : (X * P j).natDegree ≤ j + 1 :=
    (natDegree_mul_le).trans (by rw [natDegree_X, hP.natDegree_eq j]; omega)
  have hc : (X * P j).coeff (j + 1) = (P j).leadingCoeff := by
    rw [coeff_X_mul]; simp [leadingCoeff, hP.natDegree_eq j]
  have hr := sub_leading_natDegree_lt hdeg (hP.natDegree_eq (j + 1))
    (hP.leadingCoeff_pos (j + 1)).ne'
  rw [hc] at hr
  have h0 := hP.polyInner_eq_zero_of_natDegree_lt hr
  rw [polyInner_sub_left hP.hasFiniteMoments, polyInner_C_mul_left, hP.polyInner_self,
    mul_one, sub_eq_zero] at h0
  rw [opJacobiMatrix_def, polyInner_comm, h0]

/-- Strict positivity of subdiagonal Jacobi entries `(X_P)_{j+1, j} > 0`. -/
theorem opJacobiMatrix_succ_left_pos (hP : IsPosOrthonormalOn μ P) (j : ℕ) :
    0 < opJacobiMatrix μ P (j + 1) j :=
  opJacobiMatrix_succ_left hP j ▸ div_pos (hP.leadingCoeff_pos j) (hP.leadingCoeff_pos (j + 1))

theorem opJacobiMatrix_succ_right (hP : IsPosOrthonormalOn μ P) (j : ℕ) :
    opJacobiMatrix μ P j (j + 1) = (P j).leadingCoeff / (P (j + 1)).leadingCoeff := by
  rw [opJacobiMatrix_symm, opJacobiMatrix_succ_left hP j]

theorem opJacobiMatrix_succ_right_pos (hP : IsPosOrthonormalOn μ P) (j : ℕ) :
    0 < opJacobiMatrix μ P j (j + 1) := by
  rw [opJacobiMatrix_symm]; exact opJacobiMatrix_succ_left_pos hP j

/-- Matrix multiplication rule for polynomial functional calculus `(q₁ * q₂)(X_P)`. -/
theorem opJacobiPoly_mul (hP : IsPosOrthonormalOn μ P) (q₁ q₂ : ℝ[X]) (i j : ℕ) :
    opJacobiPoly μ P (q₁ * q₂) i j =
      ∑ k ∈ Finset.range (j + q₂.natDegree + 1),
        opJacobiPoly μ P q₁ i k * opJacobiPoly μ P q₂ k j := by
  have hdeg : (q₂ * P j).natDegree ≤ j + q₂.natDegree :=
    (natDegree_mul_le).trans (by rw [hP.natDegree_eq j, add_comm])
  have hmul : q₁ * (q₂ * P j) =
      ∑ k ∈ Finset.range (j + q₂.natDegree + 1), C (opJacobiPoly μ P q₂ k j) * (q₁ * P k) := by
    conv_lhs => rw [hP.poly_eq_sum_of_natDegree_le hdeg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [opJacobiPoly_def, polyInner_comm]; ring
  rw [opJacobiPoly_def, mul_assoc, hmul, polyInner_sum_right hP.hasFiniteMoments]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [polyInner_C_mul_right]; simp only [opJacobiPoly_def]; ring

private lemma pow_opJacobiMatrix_apply (hP : IsPosOrthonormalOn μ P) (N : ℕ) :
    ∀ (m i j : ℕ) (hi : i < N) (hj : j + m < N),
      ((Matrix.of fun a b : Fin N ↦ opJacobiMatrix μ P a.val b.val) ^ m) ⟨i, hi⟩ ⟨j, by omega⟩ =
        opJacobiPoly μ P (X ^ m) i j := by
  intro m; induction m with
  | zero =>
    intro i j hi hj
    rw [pow_zero, Matrix.one_apply, pow_zero, opJacobiPoly_one hP]; simp [Fin.ext_iff]
  | succ m ih =>
    intro i j hi hj; rw [pow_succ, Matrix.mul_apply]
    let f : ℕ → ℝ := fun l ↦ if hl : l < N then
      ((Matrix.of fun a b : Fin N ↦ opJacobiMatrix μ P a.val b.val) ^ m) ⟨i, hi⟩ ⟨l, hl⟩ *
        opJacobiMatrix μ P l j else 0
    have h0 : (∑ l : Fin N, ((Matrix.of fun a b : Fin N ↦ opJacobiMatrix μ P a.val b.val) ^ m)
          ⟨i, hi⟩ l * (Matrix.of fun a b : Fin N ↦ opJacobiMatrix μ P a.val b.val) l ⟨j,
            by omega⟩) =
        ∑ l : Fin N, f l.val := Finset.sum_congr rfl fun l _ ↦ by simp [f, l.isLt]
    have hsum : ∑ l : Fin N, f l.val =
        ∑ l ∈ Finset.range (j + 2), opJacobiPoly μ P (X ^ m) i l * opJacobiMatrix μ P l j := by
      rw [sum_fin_eq_sum_range (by omega : j + 2 ≤ N) f fun k hk hkN ↦ by
        simp only [f, hkN, ↓reduceDIte]
        rw [opJacobiMatrix_eq_zero_of_succ_lt hP (Or.inl (by omega)), mul_zero]]
      exact Finset.sum_congr rfl fun l hl ↦ by
        have hl' : l < j + 2 := Finset.mem_range.mp hl
        simp only [f, show l < N by omega, ↓reduceDIte, ih i l hi (by omega)]
    rw [h0, hsum, pow_succ, opJacobiPoly_mul hP (X ^ m) X i j]
    simp only [natDegree_X, opJacobiPoly_X]

/-- Finite-truncation agreement between `Polynomial.aeval X_N q` and `opJacobiPoly μ P q`. -/
theorem aeval_opJacobiMatrix_apply (hP : IsPosOrthonormalOn μ P) (q : ℝ[X])
    {N i j : ℕ} (hN : max i j + q.natDegree + 1 ≤ N) :
    (Polynomial.aeval (Matrix.of fun a b : Fin N ↦ opJacobiMatrix μ P a.val b.val) q)
        ⟨i, by omega⟩ ⟨j, by omega⟩ = opJacobiPoly μ P q i j := by
  let XN : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun a b : Fin N ↦ opJacobiMatrix μ P a.val b.val
  have hpoly : opJacobiPoly μ P q i j =
      ∑ m ∈ Finset.range (q.natDegree + 1), q.coeff m * opJacobiPoly μ P (X ^ m) i j := by
    conv_lhs => rw [q.as_sum_range, opJacobiPoly_def]
    simp_rw [← C_mul_X_pow_eq_monomial, Finset.sum_mul, mul_assoc]
    rw [polyInner_sum_right hP.hasFiniteMoments]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [polyInner_C_mul_right, opJacobiPoly_def]
  rw [Polynomial.aeval_eq_sum_range XN, Matrix.sum_apply, hpoly]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [Matrix.smul_apply, smul_eq_mul, pow_opJacobiMatrix_apply hP N m i j (by omega) (by omega)]

theorem aeval_opJacobiMatrix_apply_of_natDegree_le_one (hP : IsPosOrthonormalOn μ P) {q : ℝ[X]}
    (hq : q.natDegree ≤ 1) {N i j : ℕ} (hi : i < N) (hj : j < N) :
    (Polynomial.aeval (Matrix.of fun a b : Fin N ↦ opJacobiMatrix μ P a.val b.val) q)
        ⟨i, hi⟩ ⟨j, hj⟩ = opJacobiPoly μ P q i j := by
  let XN : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun a b : Fin N ↦ opJacobiMatrix μ P a.val b.val
  have hq1 : q = C (q.coeff 0) + C (q.coeff 1) * X := by
    ext k; rcases k with _ | _ | k
    · simp
    · simp
    · simp [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < k + 2)]
  have haeval : Polynomial.aeval XN q =
      q.coeff 0 • (1 : Matrix (Fin N) (Fin N) ℝ) + q.coeff 1 • XN := by
    conv_lhs => rw [hq1]; simp [Algebra.algebraMap_eq_smul_one]
  rw [haeval, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  conv_rhs => rw [hq1, opJacobiPoly_add hP.hasFiniteMoments, opJacobiPoly_C hP,
    opJacobiPoly_C_mul, opJacobiPoly_X]
  simp only [XN, Matrix.one_apply, Matrix.of_apply, Fin.ext_iff]; split_ifs <;> ring

end WithPosOrtho

end JacobiOperators

/-! ### Cholesky weight-modification connection matrices -/

section ConnectionMatrices

/-- The `(i, j)`-entry of the connection matrix `R` from `{P_n}` (`μ`) to `{Q_n}` (`w dμ`). -/
@[expose] def opConnectionMatrix (μ : Measure ℝ) (P Q : ℕ → ℝ[X]) (w : ℝ → ℝ) (i j : ℕ) : ℝ :=
  ∫ x, (Q i).eval x * (P j).eval x * w x ∂μ

theorem opConnectionMatrix_def (μ : Measure ℝ) (P Q : ℕ → ℝ[X]) (w : ℝ → ℝ) (i j : ℕ) :
    opConnectionMatrix μ P Q w i j = ∫ x, (Q i).eval x * (P j).eval x * w x ∂μ := rfl

section WithWeight

variable {μ : Measure ℝ} {P Q : ℕ → ℝ[X]} {w : ℝ → ℝ}

theorem opConnectionMatrix_eq_polyInner (hwm : AEMeasurable w μ) (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (i j : ℕ) :
    opConnectionMatrix μ P Q w i j =
      polyInner (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) (Q i) (P j) := by
  rw [opConnectionMatrix_def, polyInner_def, integral_withDensity_eq_mul hwm hwnn]

/-- Upper triangularity of the connection matrix `R`: `R_{i, j} = 0` for `j < i`. -/
theorem opConnectionMatrix_eq_zero_of_lt (hwm : AEMeasurable w μ) (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hP : IsPosOrthonormalOn μ P)
    (hQ : IsPosOrthonormalOn (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q)
    {i j : ℕ} (hij : j < i) : opConnectionMatrix μ P Q w i j = 0 := by
  rw [opConnectionMatrix_eq_polyInner hwm hwnn, polyInner_comm]
  exact hQ.polyInner_eq_zero_of_natDegree_lt (Or.inr (by rw [hP.natDegree_eq j]; exact hij))

/-- Diagonal formula `R_{i, i} = k_i(P) / k_i(Q)`. -/
theorem opConnectionMatrix_diag (hwm : AEMeasurable w μ) (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hP : IsPosOrthonormalOn μ P)
    (hQ : IsPosOrthonormalOn (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q) (i : ℕ) :
    opConnectionMatrix μ P Q w i i = (P i).leadingCoeff / (Q i).leadingCoeff := by
  have hc : (P i).coeff i = (P i).leadingCoeff := by rw [leadingCoeff, hP.natDegree_eq i]
  have hr := sub_leading_natDegree_lt (hP.natDegree_eq i).le (hQ.natDegree_eq i)
    (hQ.leadingCoeff_pos i).ne'
  rw [hc] at hr
  have h0 := hQ.polyInner_eq_zero_of_natDegree_lt hr
  rw [polyInner_sub_left hQ.hasFiniteMoments, polyInner_C_mul_left, hQ.polyInner_self,
    mul_one, sub_eq_zero] at h0
  rw [opConnectionMatrix_eq_polyInner hwm hwnn, polyInner_comm, h0]

/-- Strict positivity of diagonal entries `R_{i, i} > 0`. -/
theorem opConnectionMatrix_diag_pos (hwm : AEMeasurable w μ) (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hP : IsPosOrthonormalOn μ P)
    (hQ : IsPosOrthonormalOn (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q) (i : ℕ) :
    0 < opConnectionMatrix μ P Q w i i :=
  opConnectionMatrix_diag hwm hwnn hP hQ i ▸
    div_pos (hP.leadingCoeff_pos i) (hQ.leadingCoeff_pos i)

/-- Basis conversion `P_j = ∑_{i ≤ j} R_{i, j} Q_i`. -/
theorem poly_eq_sum_opConnectionMatrix (hwm : AEMeasurable w μ) (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hP : IsPosOrthonormalOn μ P)
    (hQ : IsPosOrthonormalOn (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q) (j : ℕ) :
    P j = ∑ i ∈ Finset.range (j + 1), C (opConnectionMatrix μ P Q w i j) * Q i := by
  refine (hQ.poly_eq_sum_of_natDegree_le (q := P j) (hP.natDegree_eq j).le).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [opConnectionMatrix_eq_polyInner hwm hwnn, polyInner_comm]

/-- Entrywise Cholesky identity `∑_{k ≤ min i j} R_{k, i} R_{k, j} = ∫ P_i P_j w dμ`. -/
theorem opConnectionMatrix_cholesky_apply (hwm : AEMeasurable w μ) (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hP : IsPosOrthonormalOn μ P)
    (hQ : IsPosOrthonormalOn (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q) (i j : ℕ) :
    ∑ k ∈ Finset.range (min i j + 1),
        opConnectionMatrix μ P Q w k i * opConnectionMatrix μ P Q w k j =
      ∫ x, (P i).eval x * (P j).eval x * w x ∂μ := by
  let ν := μ.withDensity fun x ↦ ENNReal.ofReal (w x)
  have hnu : polyInner ν (P i) (P j) = ∫ x, (P i).eval x * (P j).eval x * w x ∂μ := by
    rw [polyInner_def, integral_withDensity_eq_mul hwm hwnn]
  have hsum : polyInner ν (P i) (P j) = ∑ k ∈ Finset.range (i + 1),
      opConnectionMatrix μ P Q w k i * opConnectionMatrix μ P Q w k j := by
    rw [poly_eq_sum_opConnectionMatrix hwm hwnn hP hQ i, polyInner_sum_left hQ.hasFiniteMoments]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [polyInner_C_mul_left, ← opConnectionMatrix_eq_polyInner hwm hwnn]
  rw [← hnu, hsum]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left i j)))
    fun k hk hknot ↦ ?_
  rw [Finset.mem_range] at hk hknot
  rw [opConnectionMatrix_eq_zero_of_lt (i := k) (j := j) hwm hwnn hP hQ (by omega), mul_zero]

/-- Matrix Cholesky factorization `(Rᵀ R)_{ij} = ∫ P_i P_j w dμ` on every principal submatrix. -/
theorem opConnectionMatrix_cholesky_matrix (hwm : AEMeasurable w μ) (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hP : IsPosOrthonormalOn μ P)
    (hQ : IsPosOrthonormalOn (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q)
    {N : ℕ} (i j : Fin N) :
    ((Matrix.of fun a b : Fin N ↦ opConnectionMatrix μ P Q w a.val b.val)ᵀ *
        Matrix.of fun a b : Fin N ↦ opConnectionMatrix μ P Q w a.val b.val) i j =
      ∫ x, (P i.val).eval x * (P j.val).eval x * w x ∂μ := by
  rw [Matrix.mul_apply, ← opConnectionMatrix_cholesky_apply hwm hwnn hP hQ i.val j.val]
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  exact sum_fin_eq_sum_range (by omega : min i.val j.val + 1 ≤ N)
    (fun k ↦ opConnectionMatrix μ P Q w k i.val * opConnectionMatrix μ P Q w k j.val)
    fun k hk _ ↦ by
      rcases le_or_gt i.val j.val with hij | hij
      · rw [opConnectionMatrix_eq_zero_of_lt hwm hwnn hP hQ (by omega), zero_mul]
      · rw [opConnectionMatrix_eq_zero_of_lt hwm hwnn hP hQ (by omega : j.val < k), mul_zero]

/-- Positive definiteness of every principal submatrix `R_Nᵀ R_N`. -/
theorem posDef_opConnectionMatrix_transpose_mul_self (hwm : AEMeasurable w μ)
    (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x) (hP : IsPosOrthonormalOn μ P)
    (hQ : IsPosOrthonormalOn (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q) (N : ℕ) :
    ((Matrix.of fun a b : Fin N ↦ opConnectionMatrix μ P Q w a.val b.val)ᵀ *
      Matrix.of fun a b : Fin N ↦ opConnectionMatrix μ P Q w a.val b.val).PosDef := by
  let R : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun a b : Fin N ↦ opConnectionMatrix μ P Q w a.val b.val
  have htri := exists_upperTriangular_inv (R := R)
    (fun a b hab ↦ opConnectionMatrix_eq_zero_of_lt hwm hwnn hP hQ hab)
    (fun a ↦ opConnectionMatrix_diag_pos hwm hwnn hP hQ a.val)
  have hsymm : (Rᵀ * R).IsHermitian := by
    ext a b; simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  have hRx : R *ᵥ x ≠ 0 := fun h ↦ hx
    ((Matrix.mulVec_injective_of_isUnit htri.1) (h.trans (Matrix.mulVec_zero R).symm))
  have hpos : 0 < dotProduct (R *ᵥ x) (R *ᵥ x) := by
    rw [dotProduct]; obtain ⟨k, hk⟩ := Function.ne_iff.mp hRx
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _) ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
  have hdot : dotProduct (star x) ((Rᵀ * R) *ᵥ x) = dotProduct (R *ᵥ x) (R *ᵥ x) := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rwa [hdot]

/-- Polynomial Cholesky identity `(R_Nᵀ R_N)_{i, j} = s(X_P)_{i, j}` when `w = s` μ-a.e. -/
theorem opConnectionMatrix_cholesky_poly_eq (hwm : AEMeasurable w μ) (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hP : IsPosOrthonormalOn μ P)
    (hQ : IsPosOrthonormalOn (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q)
    (s : ℝ[X]) (hws : ∀ᵐ x ∂μ, w x = s.eval x) {N : ℕ} (i j : Fin N) :
    ((Matrix.of fun a b : Fin N ↦ opConnectionMatrix μ P Q w a.val b.val)ᵀ *
        Matrix.of fun a b : Fin N ↦ opConnectionMatrix μ P Q w a.val b.val) i j =
      opJacobiPoly μ P s i.val j.val := by
  rw [opConnectionMatrix_cholesky_matrix hwm hwnn hP hQ i j, opJacobiPoly_def, polyInner_def]
  exact integral_congr_ae (hws.mono fun x hx ↦ by dsimp only; rw [hx, eval_mul]; ring)

/-- Upper bandwidth bound `R_{i, j} = 0` for `i + s.natDegree < j` when `w = s` μ-a.e. -/
theorem opConnectionMatrix_eq_zero_of_natDegree_add_lt (hP : IsPosOrthonormalOn μ P)
    (hQ : IsPosOrthonormalOn (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q)
    (s : ℝ[X]) (hws : ∀ᵐ x ∂μ, w x = s.eval x) {i j : ℕ} (hij : i + s.natDegree < j) :
    opConnectionMatrix μ P Q w i j = 0 := by
  have hcongr : opConnectionMatrix μ P Q w i j = polyInner μ (s * Q i) (P j) := by
    rw [opConnectionMatrix_def, polyInner_def]
    exact integral_congr_ae (hws.mono fun x hx ↦ by dsimp only; rw [hx, eval_mul]; ring)
  rw [hcongr]
  refine hP.polyInner_eq_zero_of_natDegree_lt ?_
  by_cases hs : s = 0
  · exact Or.inl (by simp [hs])
  · exact Or.inr ((natDegree_mul_le).trans_lt (by rw [hQ.natDegree_eq i]; omega))

/-- Polynomial adjoint expansion `s * Q_i = ∑_{j ∈ [i, i + deg s]} R_{i, j} P_j`. -/
theorem poly_mul_eq_sum_opConnectionMatrix (hwm : AEMeasurable w μ) (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hP : IsPosOrthonormalOn μ P)
    (hQ : IsPosOrthonormalOn (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q)
    (s : ℝ[X]) (hws : ∀ᵐ x ∂μ, w x = s.eval x) (i : ℕ) :
    s * Q i = ∑ j ∈ Finset.Icc i (i + s.natDegree), C (opConnectionMatrix μ P Q w i j) * P j := by
  have hsum := hP.poly_eq_sum_of_natDegree_le
    ((natDegree_mul_le).trans (by rw [hQ.natDegree_eq i, add_comm]) : (s * Q i).natDegree ≤ _)
  have hcoef : ∀ j : ℕ, polyInner μ (s * Q i) (P j) = opConnectionMatrix μ P Q w i j := fun j ↦ by
    rw [opConnectionMatrix_def, polyInner_def]
    exact integral_congr_ae (hws.mono fun x hx ↦ by dsimp only; rw [hx, eval_mul]; ring)
  simp_rw [hcoef] at hsum
  rw [hsum, ← Finset.sum_subset (fun j hj ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2))]
  intro j hj hnot; rw [Finset.mem_range] at hj
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
  rcases hnot with hlt | hgt
  · rw [opConnectionMatrix_eq_zero_of_lt hwm hwnn hP hQ hlt, map_zero, zero_mul]
  · omega

/-- Hilbert-space `ℓ²` row expansion of `w * Q_i` in `{P_j}`. -/
theorem hasSum_opConnectionMatrix_hilbertBasis (hP : IsPosOrthonormalOn μ P)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) μ)
    (i : ℕ) (hmem : MemLp (fun x : ℝ ↦ w x * (Q i).eval x) 2 μ) :
    HasSum (fun j : ℕ ↦ opConnectionMatrix μ P Q w i j • (hP.hilbertBasis hexp j))
      (hmem.toLp (fun x : ℝ ↦ w x * (Q i).eval x)) := by
  let F := hmem.toLp (fun x : ℝ ↦ w x * (Q i).eval x)
  have hcoeff : ∀ j : ℕ, (hP.hilbertBasis hexp).repr F j = opConnectionMatrix μ P Q w i j := by
    intro j; rw [hP.hilbertBasis_repr_apply_apply hexp F j, opConnectionMatrix_def]
    exact integral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]; ring)
  simpa only [hcoeff] using (hP.hilbertBasis hexp).hasSum_repr F

end WithWeight

end ConnectionMatrices

/-! ### QR weight-modification factorizations -/

section QRMatrices

/-- The `(i, j)`-entry of the QR orthogonal factor `Q` for `s(X_P) = Q R`. -/
@[expose] def opQRMatrix (μ : Measure ℝ) (P Q : ℕ → ℝ[X]) (s : ℝ[X]) (i j : ℕ) : ℝ :=
  ∫ x, (P i).eval x * s.eval x * (Q j).eval x ∂μ

theorem opQRMatrix_def (μ : Measure ℝ) (P Q : ℕ → ℝ[X]) (s : ℝ[X]) (i j : ℕ) :
    opQRMatrix μ P Q s i j = ∫ x, (P i).eval x * s.eval x * (Q j).eval x ∂μ := rfl

theorem opQRMatrix_eq_polyInner (μ : Measure ℝ) (P Q : ℕ → ℝ[X]) (s : ℝ[X]) (i j : ℕ) :
    opQRMatrix μ P Q s i j = polyInner μ (P i) (s * Q j) := by
  rw [opQRMatrix_def, polyInner_def]; congr 1; ext x; rw [eval_mul]; ring

section WithQR

variable {μ : Measure ℝ} {P Q : ℕ → ℝ[X]} {w : ℝ → ℝ} {s : ℝ[X]}

/-- Lower bandwidth bound `(Q_mat)_{i, j} = 0` for `j + s.natDegree < i`. -/
theorem opQRMatrix_eq_zero_of_add_lt (hP : IsPosOrthonormalOn μ P)
    (hQ : IsPosOrthonormalOn (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q)
    {i j : ℕ} (hij : j + s.natDegree < i) : opQRMatrix μ P Q s i j = 0 := by
  rw [opQRMatrix_eq_polyInner, polyInner_comm]
  refine hP.polyInner_eq_zero_of_natDegree_lt ?_
  by_cases hs : s = 0
  · exact Or.inl (by simp [hs])
  · exact Or.inr ((natDegree_mul_le).trans_lt (by rw [hQ.natDegree_eq j]; omega))

/-- Basis expansion `s * Q_j = ∑_{i ≤ j + deg s} (Q_mat)_{i, j} P_i`. -/
theorem poly_mul_eq_sum_opQRMatrix (hP : IsPosOrthonormalOn μ P)
    (hQ : IsPosOrthonormalOn (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q) (j : ℕ) :
    s * Q j = ∑ i ∈ Finset.range (j + s.natDegree + 1), C (opQRMatrix μ P Q s i j) * P i := by
  have hdeg : (s * Q j).natDegree ≤ j + s.natDegree :=
    (natDegree_mul_le).trans (by rw [hQ.natDegree_eq j, add_comm])
  simpa only [opQRMatrix_eq_polyInner, polyInner_comm] using hP.poly_eq_sum_of_natDegree_le hdeg

/-- Entrywise QR factorization `∑_{k ≤ j} (Q_mat)_{i, k} R_{k, j} = s(X_P)_{i, j}`. -/
theorem opQRMatrix_mul_opConnectionMatrix_apply (hwm : AEMeasurable w μ)
    (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x) (hP : IsPosOrthonormalOn μ P)
    (hQ : IsPosOrthonormalOn (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q) (i j : ℕ) :
    ∑ k ∈ Finset.range (j + 1), opQRMatrix μ P Q s i k * opConnectionMatrix μ P Q w k j =
      opJacobiPoly μ P s i j := by
  have hmul : s * P j =
      ∑ k ∈ Finset.range (j + 1), C (opConnectionMatrix μ P Q w k j) * (s * Q k) := by
    conv_lhs => rw [poly_eq_sum_opConnectionMatrix hwm hwnn hP hQ j, Finset.mul_sum]
    simp_rw [mul_left_comm s]
  rw [opJacobiPoly_def, hmul, polyInner_sum_right hP.hasFiniteMoments]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [polyInner_C_mul_right, ← opQRMatrix_eq_polyInner, mul_comm]

/-- Matrix QR factorization `Q_N R_N = s(X_P)` at entries `(i, j)` of finite truncations. -/
theorem opQRMatrix_mul_opConnectionMatrix_matrix (hwm : AEMeasurable w μ)
    (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x) (hP : IsPosOrthonormalOn μ P)
    (hQ : IsPosOrthonormalOn (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q)
    {N : ℕ} (i j : Fin N) :
    (Matrix.of (fun a b : Fin N ↦ opQRMatrix μ P Q s a.val b.val) *
        Matrix.of (fun a b : Fin N ↦ opConnectionMatrix μ P Q w a.val b.val)) i j =
      opJacobiPoly μ P s i.val j.val := by
  rw [Matrix.mul_apply, ← opQRMatrix_mul_opConnectionMatrix_apply hwm hwnn hP hQ i.val j.val]
  simp only [Matrix.of_apply]
  exact sum_fin_eq_sum_range (by omega : j.val + 1 ≤ N)
    (fun k ↦ opQRMatrix μ P Q s i.val k * opConnectionMatrix μ P Q w k j.val)
    fun k hk _ ↦ by rw [opConnectionMatrix_eq_zero_of_lt hwm hwnn hP hQ (by omega), mul_zero]

/-- Finite-sum column orthonormality `(Q_matᵀ Q_mat)_{i, j} = δ_{i, j}` when `w = s²` μ-a.e. -/
theorem opQRMatrix_transpose_mul_self_apply (hwm : AEMeasurable w μ)
    (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x) (hP : IsPosOrthonormalOn μ P)
    (hQ : IsPosOrthonormalOn (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q)
    (hw_sq : ∀ᵐ x ∂μ, w x = (s.eval x) ^ 2) (i j : ℕ) :
    ∑ k ∈ Finset.range (min i j + s.natDegree + 1),
        opQRMatrix μ P Q s k i * opQRMatrix μ P Q s k j = if i = j then 1 else 0 := by
  let ν := μ.withDensity fun x ↦ ENNReal.ofReal (w x)
  have hnu : polyInner μ (s * Q i) (s * Q j) = polyInner ν (Q i) (Q j) := by
    rw [polyInner_def, polyInner_def, integral_withDensity_eq_mul hwm hwnn]
    exact integral_congr_ae (hw_sq.mono fun x hx ↦ by
      dsimp only; rw [hx, eval_mul, eval_mul]; ring)
  have hsum : polyInner μ (s * Q i) (s * Q j) =
      ∑ k ∈ Finset.range (i + s.natDegree + 1),
        opQRMatrix μ P Q s k i * opQRMatrix μ P Q s k j := by
    rw [poly_mul_eq_sum_opQRMatrix (w := w) hP hQ i, polyInner_sum_left hP.hasFiniteMoments]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [polyInner_C_mul_left, ← opQRMatrix_eq_polyInner]
  rw [← hQ.polyInner_eq i j, ← hnu, hsum]
  refine Finset.sum_subset (Finset.range_mono
      (Nat.succ_le_succ (Nat.add_le_add_right (min_le_left i j) s.natDegree)))
    fun k hk hknot ↦ ?_
  rw [Finset.mem_range] at hk hknot
  rcases le_or_gt i j with hij | hij
  · rw [min_eq_left hij] at hknot; omega
  · rw [min_eq_right hij.le] at hknot
    rw [opQRMatrix_eq_zero_of_add_lt (w := w) hP hQ (j := j) (by omega), mul_zero]

/-- `HasSum` column orthonormality for `Q_mat` when `w = s²` μ-a.e. -/
theorem opQRMatrix_hasSum_transpose_mul_self (hwm : AEMeasurable w μ)
    (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x) (hP : IsPosOrthonormalOn μ P)
    (hQ : IsPosOrthonormalOn (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q)
    (hw_sq : ∀ᵐ x ∂μ, w x = (s.eval x) ^ 2) (i j : ℕ) :
    HasSum (fun k : ℕ ↦ opQRMatrix μ P Q s k i * opQRMatrix μ P Q s k j)
      (if i = j then 1 else 0) := by
  rw [← opQRMatrix_transpose_mul_self_apply hwm hwnn hP hQ hw_sq i j]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rcases le_or_gt i j with hij | hij
  · rw [min_eq_left hij] at hk
    rw [opQRMatrix_eq_zero_of_add_lt (w := w) hP hQ (j := i) (by omega), zero_mul]
  · rw [min_eq_right hij.le] at hk
    rw [opQRMatrix_eq_zero_of_add_lt (w := w) hP hQ (j := j) (by omega), mul_zero]

/-- `tsum` column orthonormality `(Q_matᵀ Q_mat)_{i, j} = δ_{i, j}` when `w = s²` μ-a.e. -/
theorem opQRMatrix_transpose_mul_self_tsum (hwm : AEMeasurable w μ)
    (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x) (hP : IsPosOrthonormalOn μ P)
    (hQ : IsPosOrthonormalOn (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q)
    (hw_sq : ∀ᵐ x ∂μ, w x = (s.eval x) ^ 2) (i j : ℕ) :
    ∑' k : ℕ, opQRMatrix μ P Q s k i * opQRMatrix μ P Q s k j = if i = j then 1 else 0 :=
  (opQRMatrix_hasSum_transpose_mul_self hwm hwnn hP hQ hw_sq i j).tsum_eq

/-- Infinite-dimensional right-orthogonality `Q_mat * Q_matᵀ = I` when `s` has no μ-atoms. -/
theorem opQRMatrix_hasSum_mul_transpose (hwm : AEMeasurable w μ)
    (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x) (hP : IsPosOrthonormalOn μ P)
    (hQ : IsPosOrthonormalOn (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q)
    (hw_sq : ∀ᵐ x ∂μ, w x = (s.eval x) ^ 2)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) μ)
    (hzero : μ {x : ℝ | s.eval x = 0} = 0) (i k : ℕ) :
    HasSum (fun j : ℕ ↦ opQRMatrix μ P Q s i j * opQRMatrix μ P Q s k j)
      (if i = k then 1 else 0) := by
  let ν := μ.withDensity fun x ↦ ENNReal.ofReal (w x)
  have hexp_ν := exp_moment_withDensity_poly hwm hwnn (s ^ 2)
    (hw_sq.mono fun x hx ↦ by simp [hx]) hexp
  let b := hQ.hilbertBasis hexp_ν
  have hs_ne : ∀ᵐ x ∂μ, s.eval x ≠ 0 := ae_iff.mpr (by simpa using hzero)
  have hmem : ∀ r : ℕ, MemLp (fun x : ℝ ↦ (P r).eval x / s.eval x) 2 ν := fun r ↦ by
    have hm : AEStronglyMeasurable (fun x : ℝ ↦ (P r).eval x / s.eval x) ν :=
      ((P r).continuous.measurable.div s.continuous.measurable).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hm, integrable_withDensity_iff_mul hwm hwnn]
    refine (hP.integrable_mul_eval (P r) (P r)).congr ?_
    filter_upwards [hs_ne, hw_sq] with x hxs hxw
    rw [hxw, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hxs), sq]
  let F : ℕ → Lp ℝ 2 ν := fun r ↦ (hmem r).toLp (fun x : ℝ ↦ (P r).eval x / s.eval x)
  have hinner_F : inner ℝ (F i) (F k) = if i = k then 1 else 0 := by
    rw [MeasureTheory.L2.inner_def, ← hP.polyInner_eq i k, polyInner_def]
    have hnu : ∫ x, inner ℝ (F i x) (F k x) ∂ν =
        ∫ x, ((P i).eval x / s.eval x) * ((P k).eval x / s.eval x) ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [(hmem i).coeFn_toLp, (hmem k).coeFn_toLp] with x hi hk
      rw [hi, hk, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
    rw [hnu, integral_withDensity_eq_mul hwm hwnn]
    refine integral_congr_ae ?_
    filter_upwards [hs_ne, hw_sq] with x hxs hxw; rw [hxw]; field_simp [hxs]
  have hinner_b : ∀ r j : ℕ, inner ℝ (b j) (F r) = opQRMatrix μ P Q s r j := fun r j ↦ by
    rw [MeasureTheory.L2.inner_def, opQRMatrix_def]
    have hnu : ∫ x, inner ℝ (b j x) (F r x) ∂ν =
        ∫ x, (Q j).eval x * ((P r).eval x / s.eval x) ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hQ.coeFn_hilbertBasis hexp_ν j, (hmem r).coeFn_toLp] with x hj hr
      rw [hj, hr, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
    rw [hnu, integral_withDensity_eq_mul hwm hwnn]
    refine integral_congr_ae ?_
    filter_upwards [hs_ne, hw_sq] with x hxs hxw; rw [hxw]; field_simp [hxs]
  have hsum := b.hasSum_inner_mul_inner (F i) (F k)
  rw [hinner_F] at hsum
  exact hsum.congr_fun fun j ↦ by rw [real_inner_comm, hinner_b i j, hinner_b k j]

/-- `tsum` row orthonormality `(Q_mat Q_matᵀ)_{i, k} = δ_{i, k}` when `s` has no μ-atoms. -/
theorem opQRMatrix_mul_transpose_tsum (hwm : AEMeasurable w μ)
    (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x) (hP : IsPosOrthonormalOn μ P)
    (hQ : IsPosOrthonormalOn (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q)
    (hw_sq : ∀ᵐ x ∂μ, w x = (s.eval x) ^ 2)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) μ)
    (hzero : μ {x : ℝ | s.eval x = 0} = 0) (i k : ℕ) :
    ∑' j : ℕ, opQRMatrix μ P Q s i j * opQRMatrix μ P Q s k j = if i = k then 1 else 0 :=
  (opQRMatrix_hasSum_mul_transpose hwm hwnn hP hQ hw_sq hexp hzero i k).tsum_eq

end WithQR

end QRMatrices

/-! ### Similarity transformations for Jacobi matrices -/

section JacobiSimilarity

variable {μ : Measure ℝ} {P Q : ℕ → ℝ[X]} {w : ℝ → ℝ}

/-- Entrywise intertwining identity `R X_P = X_Q R`. -/
theorem opConnectionMatrix_mul_opJacobiMatrix_eq (hwm : AEMeasurable w μ)
    (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x) (hP : IsPosOrthonormalOn μ P)
    (hQ : IsPosOrthonormalOn (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q) (i j : ℕ) :
    ∑ k ∈ Finset.range (j + 2),
        opConnectionMatrix μ P Q w i k * opJacobiMatrix μ P k j =
      ∑ k ∈ Finset.range (min (i + 1) j + 1),
        opJacobiMatrix (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q i k *
          opConnectionMatrix μ P Q w k j := by
  let ν := μ.withDensity fun x ↦ ENNReal.ofReal (w x)
  have h1 : polyInner ν (Q i) (X * P j) =
      ∑ k ∈ Finset.range (j + 2), opConnectionMatrix μ P Q w i k * opJacobiMatrix μ P k j := by
    rw [X_mul_eq_sum_opJacobiMatrix hP j, polyInner_sum_right hQ.hasFiniteMoments]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [polyInner_C_mul_right, ← opConnectionMatrix_eq_polyInner hwm hwnn, mul_comm]
  have h2 : polyInner ν (X * Q i) (P j) =
      ∑ k ∈ Finset.range (i + 2), opJacobiMatrix ν Q i k * opConnectionMatrix μ P Q w k j := by
    rw [X_mul_eq_sum_opJacobiMatrix hQ i, polyInner_sum_left hQ.hasFiniteMoments]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [polyInner_C_mul_left, ← opConnectionMatrix_eq_polyInner hwm hwnn, opJacobiMatrix_symm,
        mul_comm]
  have hmin : ∑ k ∈ Finset.range (i + 2),
        opJacobiMatrix ν Q i k * opConnectionMatrix μ P Q w k j =
      ∑ k ∈ Finset.range (min (i + 1) j + 1),
        opJacobiMatrix ν Q i k * opConnectionMatrix μ P Q w k j := by
    symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hkn ↦ ?_
    rw [Finset.mem_range] at hk hkn
    rw [opConnectionMatrix_eq_zero_of_lt hwm hwnn hP hQ (by omega), mul_zero]
  rw [← h1, ← hmin, ← h2, polyInner_mul_left_comm]

/-- Finite-block intertwining `(R_N X_{P,N})_{i, j} = (X_{Q,N} R_N)_{i, j}` for `j + 1 < N`. -/
theorem opConnectionMatrix_mul_opJacobiMatrix_matrix (hwm : AEMeasurable w μ)
    (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x) (hP : IsPosOrthonormalOn μ P)
    (hQ : IsPosOrthonormalOn (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q)
    {N : ℕ} (i j : Fin N) (hj : j.val + 1 < N) :
    (Matrix.of (fun a b : Fin N ↦ opConnectionMatrix μ P Q w a.val b.val) *
        Matrix.of (fun a b : Fin N ↦ opJacobiMatrix μ P a.val b.val)) i j =
      (Matrix.of (fun a b : Fin N ↦
          opJacobiMatrix (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q a.val b.val) *
        Matrix.of (fun a b : Fin N ↦ opConnectionMatrix μ P Q w a.val b.val)) i j := by
  rw [Matrix.mul_apply, Matrix.mul_apply]; simp only [Matrix.of_apply]
  rw [sum_fin_eq_sum_range (by omega : j.val + 2 ≤ N)
      (fun k ↦ opConnectionMatrix μ P Q w i.val k * opJacobiMatrix μ P k j.val)
      (fun k hk _ ↦ by rw [opJacobiMatrix_eq_zero_of_succ_lt hP (Or.inl (by omega)), mul_zero]),
    sum_fin_eq_sum_range (by omega : min (i.val + 1) j.val + 1 ≤ N)
      (fun k ↦ opJacobiMatrix (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q i.val k *
        opConnectionMatrix μ P Q w k j.val)
      (fun k hk _ ↦ by
        rcases Nat.lt_or_ge (i.val + 1) k with h1 | h2
        · rw [opJacobiMatrix_eq_zero_of_succ_lt hQ (Or.inr h1), zero_mul]
        · rw [opConnectionMatrix_eq_zero_of_lt hwm hwnn hP hQ (by omega), mul_zero])]
  exact opConnectionMatrix_mul_opJacobiMatrix_eq hwm hwnn hP hQ i.val j.val

/-- Cholesky upper-triangular Jacobi similarity `(R_N X_{P,N} R_N⁻¹)_{ij} = (X_Q)_{ij}`. -/
theorem opConnectionMatrix_similarity_matrix (hwm : AEMeasurable w μ)
    (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x) (hP : IsPosOrthonormalOn μ P)
    (hQ : IsPosOrthonormalOn (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q)
    {N : ℕ} (i j : Fin N) (hj : j.val + 1 < N) :
    let RN : Matrix (Fin N) (Fin N) ℝ :=
      Matrix.of fun a b : Fin N ↦ opConnectionMatrix μ P Q w a.val b.val
    let XPN : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun a b : Fin N ↦ opJacobiMatrix μ P a.val b.val
    (RN * XPN * RN⁻¹) i j =
      opJacobiMatrix (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q i.val j.val := by
  intro RN XPN
  let XQN : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun a b : Fin N ↦
    opJacobiMatrix (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q a.val b.val
  have htri := exists_upperTriangular_inv (R := RN)
    (fun a b hab ↦ opConnectionMatrix_eq_zero_of_lt hwm hwnn hP hQ hab)
    (fun a ↦ opConnectionMatrix_diag_pos hwm hwnn hP hQ a.val)
  rw [Matrix.mul_apply]
  have hcongr : ∑ l : Fin N, (RN * XPN) i l * RN⁻¹ l j =
      ∑ l : Fin N, (XQN * RN) i l * RN⁻¹ l j := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hlj : j < l
    · rw [htri.2 l j hlj, mul_zero, mul_zero]
    · have hl1 : l.val + 1 < N := by rw [Fin.lt_def] at hlj; omega
      rw [opConnectionMatrix_mul_opJacobiMatrix_matrix hwm hwnn hP hQ i l hl1]
  rw [hcongr, ← Matrix.mul_apply, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv RN ((Matrix.isUnit_iff_isUnit_det RN).mp htri.1), Matrix.mul_one]
  rfl

/-- Entrywise QR Jacobi conjugation `(X_Q)_{i, j} = (Q_matᵀ X_P Q_mat)_{i, j}` under `w = s²`. -/
theorem opJacobiMatrix_eq_opQRMatrix_conj (hwm : AEMeasurable w μ)
    (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x) (hP : IsPosOrthonormalOn μ P)
    (hQ : IsPosOrthonormalOn (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q)
    (s : ℝ[X]) (hw_sq : ∀ᵐ x ∂μ, w x = (s.eval x) ^ 2) (i j : ℕ) :
    opJacobiMatrix (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q i j =
      ∑ k ∈ Finset.range (i + s.natDegree + 1),
        ∑ l ∈ Finset.range (j + s.natDegree + 1),
          opQRMatrix μ P Q s k i * opJacobiMatrix μ P k l * opQRMatrix μ P Q s l j := by
  let ν := μ.withDensity fun x ↦ ENNReal.ofReal (w x)
  have hnu : opJacobiMatrix ν Q i j = polyInner μ (s * Q i) (X * (s * Q j)) := by
    rw [opJacobiMatrix_def, polyInner_def, polyInner_def, integral_withDensity_eq_mul hwm hwnn]
    exact integral_congr_ae (hw_sq.mono fun x hx ↦ by
      dsimp only; simp only [hx, eval_mul, eval_X]; ring)
  rw [hnu]
  conv_lhs =>
    rw [poly_mul_eq_sum_opQRMatrix (w := w) hP hQ j, Finset.mul_sum,
      polyInner_sum_right hP.hasFiniteMoments]
  have hinner : ∀ l ∈ Finset.range (j + s.natDegree + 1),
      polyInner μ (s * Q i) (X * (C (opQRMatrix μ P Q s l j) * P l)) =
        ∑ k ∈ Finset.range (i + s.natDegree + 1),
          opQRMatrix μ P Q s k i * opJacobiMatrix μ P k l * opQRMatrix μ P Q s l j := fun l _ ↦ by
    rw [mul_left_comm, polyInner_C_mul_right, poly_mul_eq_sum_opQRMatrix (w := w) hP hQ i,
      polyInner_sum_left hP.hasFiniteMoments, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [polyInner_C_mul_left, ← opJacobiMatrix_def]; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]

/-- QR orthogonal Jacobi similarity `(Q_Nᵀ X_{P,N} Q_N)_{ij} = (X_Q)_{ij}`. -/
theorem opJacobiMatrix_eq_opQRMatrix_conj_matrix (hwm : AEMeasurable w μ)
    (hwnn : ∀ᵐ x ∂μ, 0 ≤ w x) (hP : IsPosOrthonormalOn μ P)
    (hQ : IsPosOrthonormalOn (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q)
    (s : ℝ[X]) (hw_sq : ∀ᵐ x ∂μ, w x = (s.eval x) ^ 2)
    {N i j : ℕ} (hN : max i j + s.natDegree + 1 ≤ N) :
    let QN : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun a b : Fin N ↦ opQRMatrix μ P Q s a.val b.val
    let XPN : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun a b : Fin N ↦ opJacobiMatrix μ P a.val b.val
    (QNᵀ * XPN * QN) ⟨i, by omega⟩ ⟨j, by omega⟩ =
      opJacobiMatrix (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) Q i j := by
  intro QN XPN
  rw [opJacobiMatrix_eq_opQRMatrix_conj hwm hwnn hP hQ s hw_sq i j, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
  have h1 : ∀ l : Fin N, ∑ k : Fin N, QN k ⟨i, by omega⟩ * XPN k l =
      ∑ k ∈ Finset.range (i + s.natDegree + 1),
        opQRMatrix μ P Q s k i * opJacobiMatrix μ P k l.val := fun l ↦ by
    simp only [QN, XPN, Matrix.of_apply]
    exact sum_fin_eq_sum_range (by omega : i + s.natDegree + 1 ≤ N)
      (fun k ↦ opQRMatrix μ P Q s k i * opJacobiMatrix μ P k l.val)
      fun k hk _ ↦ by rw [opQRMatrix_eq_zero_of_add_lt (w := w) hP hQ (by omega), zero_mul]
  simp_rw [h1]; dsimp only [QN, Matrix.of_apply]
  rw [sum_fin_eq_sum_range (by omega : j + s.natDegree + 1 ≤ N)
    (fun l ↦ (∑ k ∈ Finset.range (i + s.natDegree + 1),
      opQRMatrix μ P Q s k i * opJacobiMatrix μ P k l) * opQRMatrix μ P Q s l j)
    (fun l hl _ ↦ by rw [opQRMatrix_eq_zero_of_add_lt (w := w) hP hQ (by omega), mul_zero]),
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_mul]

end JacobiSimilarity

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma pos_integral_Ioo_zero_one_eval_sq {q : ℝ[X]} (hq : q ≠ 0) :
    0 < ∫ x in Set.Ioo (0 : ℝ) 1, (q.eval x) ^ 2 := by
  obtain ⟨x₀, hx₀, hx₀_nr⟩ :=
    ((Set.Ioo_infinite zero_lt_one).sdiff q.roots.toFinset.finite_toSet).nonempty
  have hne : q.eval x₀ ≠ 0 := fun h ↦ hx₀_nr (by simp [Multiset.mem_toFinset, mem_roots hq, h])
  have hint := intervalIntegral.integral_pos zero_lt_one (q.continuous.pow 2).continuousOn
    (fun _ _ ↦ sq_nonneg _) ⟨x₀, Set.Ioo_subset_Icc_self hx₀, sq_pos_of_ne_zero hne⟩
  rwa [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    at hint

private lemma isMonicOrthogonalOn_Ioo_zero_one_of_pos {w : ℝ → ℝ} (hwc : Continuous w)
    (hwpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < w x) :
    IsMonicOrthogonalOn (Set.Ioo (0 : ℝ) 1) w
      (gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) w)
      (gramSchmidtNormSq (Set.Ioo (0 : ℝ) 1) w) := by
  refine isMonicOrthogonalOn_gramSchmidt (Set.Ioo (0 : ℝ) 1) w
    (fun k ↦ ((continuous_pow k).mul hwc).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
    fun Q hQ ↦ ?_
  obtain ⟨m, hm⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hwc.continuousOn
  have hle : ∫ x in Set.Ioo (0 : ℝ) 1, w m * (Q.eval x) ^ 2 ≤
      ∫ x in Set.Ioo (0 : ℝ) 1, (Q.eval x) ^ 2 * w x := by
    refine setIntegral_mono_on
      ((continuous_const.mul (Q.continuous.pow 2)).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self)
      (((Q.continuous.pow 2).mul hwc).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      measurableSet_Ioo fun x hx ↦ ?_
    have hwx : w m ≤ w x := hm.2 (Set.Ioo_subset_Icc_self hx)
    nlinarith [sq_nonneg (Q.eval x)]
  rw [integral_const_mul] at hle
  exact (mul_pos (hwpos m hm.1) (pos_integral_Ioo_zero_one_eval_sq hQ)).trans_le hle

/-- Positive witness: normalized shifted Legendre polynomials on `(0, 1)`. -/
theorem isPosOrthonormalOn_Ioo_zero_one_const_one :
    IsPosOrthonormalOn (volume.restrict (Set.Ioo (0 : ℝ) 1))
      (orthonormalFromMonic (gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1))
        (gramSchmidtNormSq (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1))) := by
  simpa using (isMonicOrthogonalOn_Ioo_zero_one_const_one).isPosOrthonormalOn
    measurableSet_Ioo aemeasurable_const fun _ _ ↦ zero_le_one

/-- Positive Cholesky witness: linear modification `w₁(x) = 2 - x` on `(0, 1)`. -/
theorem isPosOrthonormalOn_Ioo_zero_one_two_sub :
    IsPosOrthonormalOn
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun x ↦ ENNReal.ofReal (2 - x))
      (orthonormalFromMonic (gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun x ↦ 2 - x))
        (gramSchmidtNormSq (Set.Ioo (0 : ℝ) 1) (fun x ↦ 2 - x))) :=
  (isMonicOrthogonalOn_Ioo_zero_one_of_pos (continuous_const.sub continuous_id)
    fun x hx ↦ by change 0 < 2 - x; linarith [hx.2]).isPosOrthonormalOn
    measurableSet_Ioo (continuous_const.sub continuous_id).aemeasurable
    fun x hx ↦ by change 0 ≤ 2 - x; linarith [hx.2]

/-- Positive QR witness: quadratic modification `w₂(x) = (2 - x)²` on `(0, 1)`. -/
theorem isPosOrthonormalOn_Ioo_zero_one_two_sub_sq :
    IsPosOrthonormalOn
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun x ↦ ENNReal.ofReal ((2 - x) ^ 2))
      (orthonormalFromMonic (gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun x ↦ (2 - x) ^ 2))
        (gramSchmidtNormSq (Set.Ioo (0 : ℝ) 1) (fun x ↦ (2 - x) ^ 2))) :=
  (isMonicOrthogonalOn_Ioo_zero_one_of_pos ((continuous_const.sub continuous_id).pow 2)
    fun x hx ↦ by
      change 0 < (2 - x) ^ 2; exact sq_pos_of_pos (by linarith [hx.2])).isPosOrthonormalOn
    measurableSet_Ioo ((continuous_const.sub continuous_id).pow 2).aemeasurable
    fun _ _ ↦ sq_nonneg _

/-- Joint witness instantiating Cholesky factorization, positive definiteness, and Jacobi
similarity on `(0, 1)` for `w₁(x) = 2 - x`. -/
theorem witness_cholesky_Ioo_zero_one_two_sub (N : ℕ) :
    let μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    let P := orthonormalFromMonic (gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1))
      (gramSchmidtNormSq (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1))
    let Q := orthonormalFromMonic (gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun x ↦ 2 - x))
      (gramSchmidtNormSq (Set.Ioo (0 : ℝ) 1) (fun x ↦ 2 - x))
    let R : Matrix (Fin N) (Fin N) ℝ :=
      Matrix.of fun a b : Fin N ↦ opConnectionMatrix μ P Q (fun x ↦ 2 - x) a.val b.val
    let XP : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun a b : Fin N ↦ opJacobiMatrix μ P a.val b.val
    (Rᵀ * R).PosDef ∧ Rᵀ * R = Polynomial.aeval XP (C (2 : ℝ) - X) ∧
      ∀ i j : Fin N, j.val + 1 < N → (R * XP * R⁻¹) i j =
        opJacobiMatrix (μ.withDensity fun x ↦ ENNReal.ofReal (2 - x)) Q i.val j.val := by
  intro μ P Q R XP
  have hP := isPosOrthonormalOn_Ioo_zero_one_const_one
  have hQ := isPosOrthonormalOn_Ioo_zero_one_two_sub
  have hwm : AEMeasurable (fun x : ℝ ↦ 2 - x) μ := (continuous_const.sub continuous_id).aemeasurable
  have hwnn : ∀ᵐ x ∂μ, 0 ≤ 2 - x :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ by linarith [hx.2]
  have hws : ∀ᵐ x ∂μ, (2 - x) = (C (2 : ℝ) - X).eval x := Filter.Eventually.of_forall (by simp)
  refine ⟨posDef_opConnectionMatrix_transpose_mul_self hwm hwnn hP hQ N, ?_, fun i j hj ↦
    opConnectionMatrix_similarity_matrix hwm hwnn hP hQ i j hj⟩
  ext i j
  rw [opConnectionMatrix_cholesky_poly_eq hwm hwnn hP hQ (C (2 : ℝ) - X) hws i j,
    ← aeval_opJacobiMatrix_apply_of_natDegree_le_one hP
      (by simpa using (natDegree_sub_le (C (2 : ℝ)) X).trans (by simp)) i.isLt j.isLt]

/-- Joint witness instantiating QR factorization and two-sided orthogonality `Qᵀ Q = I`, `Q Qᵀ = I`
on `(0, 1)` for `s(X) = 2 - X`. -/
theorem witness_qr_Ioo_zero_one_two_sub_sq (N : ℕ) :
    let μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    let P := orthonormalFromMonic (gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1))
      (gramSchmidtNormSq (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1))
    let Q := orthonormalFromMonic (gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun x ↦ (2 - x) ^ 2))
      (gramSchmidtNormSq (Set.Ioo (0 : ℝ) 1) (fun x ↦ (2 - x) ^ 2))
    let s : ℝ[X] := C (2 : ℝ) - X
    let QN : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun a b : Fin N ↦ opQRMatrix μ P Q s a.val b.val
    let RN : Matrix (Fin N) (Fin N) ℝ :=
      Matrix.of fun a b : Fin N ↦ opConnectionMatrix μ P Q (fun x ↦ (2 - x) ^ 2) a.val b.val
    let XP : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun a b : Fin N ↦ opJacobiMatrix μ P a.val b.val
    QN * RN = Polynomial.aeval XP s ∧
      (∀ i j : ℕ, ∑' k, opQRMatrix μ P Q s k i * opQRMatrix μ P Q s k j = if i = j then 1 else 0) ∧
      (∀ i k : ℕ, ∑' j, opQRMatrix μ P Q s i j * opQRMatrix μ P Q s k j =
        if i = k then 1 else 0) := by
  intro μ P Q s QN RN XP
  have hP := isPosOrthonormalOn_Ioo_zero_one_const_one
  have hQ := isPosOrthonormalOn_Ioo_zero_one_two_sub_sq
  have hwm : AEMeasurable (fun x : ℝ ↦ (2 - x) ^ 2) μ :=
    ((continuous_const.sub continuous_id).pow 2).aemeasurable
  have hwnn : ∀ᵐ x ∂μ, 0 ≤ (2 - x) ^ 2 := Filter.Eventually.of_forall fun _ ↦ sq_nonneg _
  have hwsq : ∀ᵐ x ∂μ, (2 - x) ^ 2 = (s.eval x) ^ 2 :=
    Filter.Eventually.of_forall fun x ↦ by simp [s]
  have hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) μ :=
    ⟨1, zero_lt_one, ((Real.continuous_exp.comp
      (continuous_const.mul continuous_abs)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)⟩
  have hzero : μ {x : ℝ | s.eval x = 0} = 0 := by
    rw [Measure.restrict_apply (measurableSet_eq_fun s.continuous.measurable measurable_const)]
    have hsub : {x : ℝ | s.eval x = 0} ∩ Set.Ioo 0 1 = ∅ := by
      ext x; simp only [s, Set.mem_inter_iff, Set.mem_ofPred_eq, eval_sub, eval_C, eval_X,
        Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]; intro h _; linarith
    rw [hsub, measure_empty]
  refine ⟨?_, opQRMatrix_transpose_mul_self_tsum hwm hwnn hP hQ hwsq,
    opQRMatrix_mul_transpose_tsum hwm hwnn hP hQ hwsq hexp hzero⟩
  ext i j
  rw [opQRMatrix_mul_opConnectionMatrix_matrix hwm hwnn hP hQ i j,
    ← aeval_opJacobiMatrix_apply_of_natDegree_le_one hP
      (by simpa [s] using (natDegree_sub_le (C (2 : ℝ)) X).trans (by simp)) i.isLt j.isLt]

/-- Negative witness: the zero measure admits no positive-leading orthonormal polynomial system. -/
theorem not_isPosOrthonormalOn_zero_measure (P : ℕ → ℝ[X]) : ¬ IsPosOrthonormalOn 0 P := by
  intro hP; have h1 := hP.polyInner_self 0; rw [polyInner_def, integral_zero_measure] at h1
  norm_num at h1

/-- Negative witness: Dirac measures admit no positive-leading orthonormal polynomial system. -/
theorem not_isPosOrthonormalOn_dirac (a : ℝ) (P : ℕ → ℝ[X]) :
    ¬ IsPosOrthonormalOn (Measure.dirac a) P := fun hP ↦
  not_isOrthonormalPolySystem_dirac a P hP.isOrthonormalPolySystem

private lemma dirac_add_Ioo_abs_le_one :
    ∀ᵐ x ∂(Measure.dirac (0 : ℝ) + volume.restrict (Set.Ioo (0 : ℝ) 1)), |x| ≤ 1 := by
  rw [ae_add_measure_iff]
  exact ⟨by simp, (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
    abs_le.mpr ⟨by linarith [hx.1], hx.2.le⟩⟩

private lemma integrable_dirac_add_Ioo_div_mul_sq (c : ℝ) :
    Integrable (fun x : ℝ ↦ (c / x) ^ 2 * x ^ 2)
      (Measure.dirac (0 : ℝ) + volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  (integrable_dirac (by simp)).add_measure
    ((integrableOn_const (hs := by simp [Real.volume_Ioo]) (C := c ^ 2)).congr_fun
      (fun x hx ↦ by rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hx.1.ne')]) measurableSet_Ioo)

/-- Existence of positive-leading orthonormal polynomial systems on `δ₀ + Leb|_{(0,1)}` and its
`x²`-weighted measure. -/
theorem exists_isPosOrthonormalOn_dirac_add_Ioo :
    let μ : Measure ℝ := Measure.dirac 0 + volume.restrict (Set.Ioo (0 : ℝ) 1)
    let ν : Measure ℝ := μ.withDensity fun x ↦ ENNReal.ofReal (x ^ 2)
    (∃ P : ℕ → ℝ[X], IsPosOrthonormalOn μ P) ∧ (∃ Q : ℕ → ℝ[X], IsPosOrthonormalOn ν Q) := by
  intro μ ν
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioo]⟩
  have hμ_mom : HasFiniteMoments μ := hasFiniteMoments_of_ae_abs_le dirac_add_Ioo_abs_le_one
  have hwm : AEMeasurable (fun x : ℝ ↦ x ^ 2) μ := (continuous_pow 2).aemeasurable
  have hwnn : ∀ᵐ x ∂μ, 0 ≤ x ^ 2 := Filter.Eventually.of_forall fun _ ↦ sq_nonneg _
  have hν_fin : IsFiniteMeasure ν :=
    isFiniteMeasure_withDensity_ofReal ((hasFiniteMoments_iff.mp hμ_mom) 2).hasFiniteIntegral
  have hν_mom : HasFiniteMoments ν := hasFiniteMoments_of_ae_abs_le
    (ae_iff.mpr (withDensity_absolutelyContinuous μ _ (ae_iff.mp dirac_add_Ioo_abs_le_one)))
  refine ⟨exists_isPosOrthonormalOn hμ_mom fun q hq ↦ ?_,
      exists_isPosOrthonormalOn hν_mom fun q hq ↦ ?_⟩
  · have h1 : Integrable (fun x : ℝ ↦ (q.eval x) ^ 2) (Measure.dirac 0) :=
      integrable_dirac (by simp)
    have h2 : Integrable (fun x : ℝ ↦ (q.eval x) ^ 2) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (q.continuous.pow 2).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    rw [polyInner_def]; simp_rw [← sq]; dsimp only [μ]
    rw [integral_add_measure h1 h2, integral_dirac]
    linarith [sq_nonneg (q.eval 0), pos_integral_Ioo_zero_one_eval_sq hq]
  · have h1 : Integrable (fun x : ℝ ↦ (q.eval x) ^ 2 * x ^ 2) (Measure.dirac 0) :=
      integrable_dirac (by simp)
    have h2 : Integrable (fun x : ℝ ↦ (q.eval x) ^ 2 * x ^ 2)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      ((q.continuous.pow 2).mul (continuous_pow 2)).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    rw [polyInner_def, integral_withDensity_eq_mul hwm hwnn]; simp_rw [← sq]; dsimp only [μ]
    rw [integral_add_measure h1 h2, integral_dirac]
    have hpos := pos_integral_Ioo_zero_one_eval_sq (mul_ne_zero hq X_ne_zero)
    have heq : ∫ x in Set.Ioo (0 : ℝ) 1, ((q * X).eval x) ^ 2 =
        ∫ x in Set.Ioo (0 : ℝ) 1, (q.eval x) ^ 2 * x ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by simp [eval_mul, mul_pow]
    rw [heq] at hpos; linarith [mul_nonneg (sq_nonneg (q.eval 0)) (sq_nonneg (0 : ℝ))]

/-- Atomic-root sharpness counterexample: for `μ = δ₀ + Leb|_{(0, 1)}` and `s = X`, row `0` of
`Q_mat` has squared `ℓ²`-norm `1 / 2 ≠ 1`. -/
theorem tsum_opQRMatrix_dirac_add_Ioo_zero {P Q : ℕ → ℝ[X]}
    (hP : IsPosOrthonormalOn (Measure.dirac 0 + volume.restrict (Set.Ioo (0 : ℝ) 1)) P)
    (hQ : IsPosOrthonormalOn
      ((Measure.dirac 0 + volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
        fun x ↦ ENNReal.ofReal (x ^ 2)) Q) :
    ∑' j : ℕ, (opQRMatrix (Measure.dirac 0 + volume.restrict (Set.Ioo (0 : ℝ) 1)) P Q X 0 j) ^ 2 =
      1 / 2 := by
  let μ : Measure ℝ := Measure.dirac 0 + volume.restrict (Set.Ioo (0 : ℝ) 1)
  let ν : Measure ℝ := μ.withDensity fun x ↦ ENNReal.ofReal (x ^ 2)
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioo]⟩
  have hwm : AEMeasurable (fun x : ℝ ↦ x ^ 2) μ := (continuous_pow 2).aemeasurable
  have hwnn : ∀ᵐ x ∂μ, 0 ≤ x ^ 2 := Filter.Eventually.of_forall fun _ ↦ sq_nonneg _
  let c₀ : ℝ := (P 0).leadingCoeff
  have hP0 : P 0 = C c₀ := by
    conv_rhs => rw [show c₀ = (P 0).leadingCoeff from rfl, leadingCoeff, hP.natDegree_eq 0]
    exact eq_C_of_natDegree_le_zero (hP.natDegree_eq 0).le
  have hμ_univ : μ.real Set.univ = 2 := by
    simp only [μ, measureReal_def, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_one]; norm_num
  have hc0_sq : c₀ ^ 2 = 1 / 2 := by
    have h1 := hP.polyInner_self 0
    rw [polyInner_def, hP0] at h1; simp only [eval_C] at h1
    rw [show (fun _ : ℝ ↦ c₀ * c₀) = fun _ ↦ c₀ ^ 2 by ext; ring, integral_const,
      smul_eq_mul, hμ_univ] at h1; linarith
  have hexp_ν : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) ν := by
    have : IsFiniteMeasure ν := hQ.isFiniteMeasure
    refine ⟨1, zero_lt_one, Integrable.of_bound (Real.continuous_exp.comp
      (continuous_const.mul continuous_abs)).aestronglyMeasurable (Real.exp 1) ?_⟩
    exact (ae_iff.mpr (withDensity_absolutelyContinuous μ _
      (ae_iff.mp dirac_add_Ioo_abs_le_one))).mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (by linarith)
  have hmem : MemLp (fun x : ℝ ↦ c₀ / x) 2 ν := by
    have hm : AEStronglyMeasurable (fun x : ℝ ↦ c₀ / x) ν :=
      (measurable_const.div measurable_id).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hm, integrable_withDensity_iff_mul hwm hwnn]
    exact integrable_dirac_add_Ioo_div_mul_sq c₀
  let b := hQ.hilbertBasis hexp_ν
  let F : Lp ℝ 2 ν := hmem.toLp (fun x : ℝ ↦ c₀ / x)
  have hrepr : ∀ j : ℕ, b.repr F j = opQRMatrix μ P Q X 0 j := fun j ↦ by
    rw [hQ.hilbertBasis_repr_apply_apply hexp_ν F j, opQRMatrix_def]
    have hnu : ∫ x, (Q j).eval x * F x ∂ν = ∫ x, (Q j).eval x * (c₀ / x) ∂ν :=
      integral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hnu, integral_withDensity_eq_mul hwm hwnn,
      integral_add_measure (integrable_dirac (by simp))
        (((Q j * C c₀ * X).continuous.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
          (fun x hx ↦ by simp only [eval_mul, eval_C, eval_X]; field_simp [hx.1.ne'])
          measurableSet_Ioo),
      integral_add_measure (integrable_dirac (by simp))
        (((P 0 * X * Q j).continuous.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
          (fun x _ ↦ by simp only [eval_mul]) measurableSet_Ioo),
      integral_dirac, integral_dirac]
    simp only [eval_X, mul_zero, zero_mul, zero_add, hP0, eval_C, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by field_simp [hx.1.ne']
  have hnorm : inner ℝ F F = 1 / 2 := by
    rw [MeasureTheory.L2.inner_def]
    have hnu : ∫ x, inner ℝ (F x) (F x) ∂ν = ∫ x, (c₀ / x) ^ 2 ∂ν :=
      integral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ by
        dsimp only; rw [hx, RCLike.inner_apply, RCLike.conj_to_real, sq])
    rw [hnu, integral_withDensity_eq_mul hwm hwnn,
      integral_add_measure (integrable_dirac (by simp))
        ((integrableOn_const (hs := by simp [Real.volume_Ioo]) (C := c₀ ^ 2)).congr_fun
          (fun x hx ↦ by rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hx.1.ne')])
          measurableSet_Ioo), integral_dirac]
    have hIoo : ∫ x in Set.Ioo (0 : ℝ) 1, (c₀ / x) ^ 2 * x ^ 2 = c₀ ^ 2 := by
      rw [setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
          rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hx.1.ne')],
        setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo]; norm_num
    simp [hIoo, hc0_sq]
  have hparseval := b.tsum_inner_mul_inner F F
  rw [← hnorm, ← hparseval]
  refine tsum_congr fun j ↦ ?_
  rw [sq, real_inner_comm (b j) F, ← b.repr_apply_apply F j, hrepr j]

end Witnesses

end Polynomial

end
