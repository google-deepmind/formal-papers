module

public import TauCeti.LinearAlgebra.Matrix.Triangular
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import PaperLib.Analysis.Matrix.SchurTriangular
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Henrici's Schur Eigenvalue Perturbation Theorem and Jordan Fractional-Exponent Sharpness

This module develops Henrici's eigenvalue perturbation theory for arbitrary complex square matrices
via Schur unitary upper triangularization $U^* A U = D + N$ ($D$ diagonal, $N$ strictly upper
triangular) in the Euclidean $\ell^2$ operator norm (`Matrix.Norms.L2Operator`):

1. **Strict upper-triangular nilpotency and finite Neumann inversion**: preservation of strict
   upper triangularity under left and right multiplication by diagonal matrices and exact two-sided
   finite geometric Neumann inversion of `1 + M` when `M ^ m = 0` (using
   `Matrix.pow_card_eq_zero_of_apply_eq_zero_of_le` from `TauCeti.LinearAlgebra.Matrix.Triangular`).
2. **Henrici's Schur eigenvalue perturbation bounds**: spectrum identification
   `spectrum ℂ A = Set.range (fun i ↦ D i i)` from a Schur decomposition `star U * A * U = D + N`
   and all three forms of Henrici's bound on perturbed eigenvalues `μ ∈ spectrum ℂ (A + E)` in
   terms of `‖E‖ * ∑ k ∈ Finset.range (Fintype.card ι), ‖N‖ ^ k`.
3. **Normal matrix perturbation corollary**: for any normal matrix `A : Matrix n n ℂ`
   (`[IsStarNormal A]`) on a finite index set without ordering assumptions, every
   `μ ∈ spectrum ℂ (A + E)` lies within Euclidean operator distance `‖E‖` of `spectrum ℂ A`.
4. **Jordan `2 × 2` fractional-exponent sharpness witness**: explicit `2 × 2` nilpotent Jordan block
   `Matrix.jordanTwoNilpotent` and perturbation `Matrix.jordanTwoPerturb` producing perturbed
   eigenvalue `√ε` at spectral distance `√ε > 2 * ε` for `0 < ε < 1 / 4`, ruling out any linear
   perturbation bound while matching Henrici's `O(ε ^ (1 / 2))` exponent.

## Main declarations

- `Matrix.mul_apply_eq_zero_of_isDiag_left`, `Matrix.mul_apply_eq_zero_of_isDiag_right`,
  `Matrix.one_add_mul_geom_sum_neg_of_pow_eq_zero`,
  `Matrix.geom_sum_neg_mul_one_add_of_pow_eq_zero`.
- `Matrix.spectrum_eq_range_diag_of_schur`, `Matrix.henrici_exists_mem_spectrum_min_pow_le`,
  `Matrix.henrici_exists_mem_spectrum_norm_sub_le`, `Matrix.henrici_sInf_norm_sub_le`.
- `Matrix.exists_mem_spectrum_norm_sub_le_of_isStarNormal`,
  `Matrix.sInf_norm_sub_le_of_isStarNormal`.
- `Matrix.jordanTwoNilpotent`, `Matrix.jordanTwoNilpotent_def`,
  `Matrix.jordanTwoNilpotent_zero_zero`, `Matrix.jordanTwoNilpotent_zero_one`,
  `Matrix.jordanTwoNilpotent_one_zero`, `Matrix.jordanTwoNilpotent_one_one`,
  `Matrix.jordanTwoPerturb`, `Matrix.jordanTwoPerturb_def`,
  `Matrix.jordanTwoPerturb_zero_zero`, `Matrix.jordanTwoPerturb_zero_one`,
  `Matrix.jordanTwoPerturb_one_zero`, `Matrix.jordanTwoPerturb_one_one`,
  `Matrix.jordanTwoPerturb_zero`, `Matrix.jordanTwoNilpotent_apply_eq_zero_of_le`,
  `Matrix.jordanTwoNilpotent_schur_decomp`, `Matrix.norm_jordanTwoNilpotent`,
  `Matrix.norm_jordanTwoPerturb`, `Matrix.spectrum_jordanTwoNilpotent`,
  `Matrix.ofReal_sqrt_mem_spectrum_jordanTwoNilpotent_add_perturb`,
  `Matrix.henrici_linear_bound_fails_jordanTwo`,
  `Matrix.henrici_fractional_bound_jordanTwo`.

## References

* Susie Lu, John Urschel, *On the Maximum Spread of Non-Negative Matrices*, arXiv:2508.05760
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Matrix

open scoped Matrix.Norms.L2Operator

/-! ### 1. Strict Upper-Triangular Nilpotency and Finite Neumann Inversion -/

section NilpotencyAndNeumann

/-- Left multiplication by a diagonal matrix preserves strict upper triangularity
(`∀ i j, j ≤ i → M i j = 0`). -/
theorem mul_apply_eq_zero_of_isDiag_left {R ι : Type*} [LinearOrder ι] [Fintype ι]
    [NonUnitalNonAssocSemiring R] {D M : Matrix ι ι R} (hD : D.IsDiag)
    (hM : ∀ i j : ι, j ≤ i → M i j = 0) (i j : ι) (hji : j ≤ i) :
    (D * M) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hik : i = k
  · subst hik; rw [hM i j hji, mul_zero]
  · rw [hD hik, zero_mul]

/-- Right multiplication by a diagonal matrix preserves strict upper triangularity
(`∀ i j, j ≤ i → M i j = 0`). -/
theorem mul_apply_eq_zero_of_isDiag_right {R ι : Type*} [LinearOrder ι] [Fintype ι]
    [NonUnitalNonAssocSemiring R] {M D : Matrix ι ι R}
    (hM : ∀ i j : ι, j ≤ i → M i j = 0) (hD : D.IsDiag) (i j : ι) (hji : j ≤ i) :
    (M * D) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hkj : k = j
  · subst hkj; rw [hM i k hji, zero_mul]
  · rw [hD hkj, mul_zero]

private lemma one_sub_mul_geom_sum {A : Type*} [Ring A] (x : A) (m : ℕ) :
    (1 - x) * (∑ k ∈ Finset.range m, x ^ k) = 1 - x ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
    abel

private lemma geom_sum_mul_one_sub {A : Type*} [Ring A] (x : A) (m : ℕ) :
    (∑ k ∈ Finset.range m, x ^ k) * (1 - x) = 1 - x ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
    abel

private lemma neg_pow_eq_zero_of_pow_eq_zero {A : Type*} [Ring A] {x : A} {m : ℕ}
    (hx : x ^ m = 0) : (-x) ^ m = 0 := by
  have haux : ∀ k : ℕ, (-x) ^ k = (-1 : A) ^ k * x ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, pow_succ]
      simp [mul_assoc]
  rw [haux m, hx, mul_zero]

/-- Right finite geometric Neumann inverse for a nilpotent matrix: if `M ^ m = 0`, then
`(1 + M) * (∑ k ∈ Finset.range m, (-M) ^ k) = 1`. -/
theorem one_add_mul_geom_sum_neg_of_pow_eq_zero {R ι : Type*} [Fintype ι] [DecidableEq ι]
    [Ring R] {M : Matrix ι ι R} {m : ℕ} (hM : M ^ m = 0) :
    (1 + M) * (∑ k ∈ Finset.range m, (-M) ^ k) = 1 := by
  have h := one_sub_mul_geom_sum (-M) m
  rwa [sub_neg_eq_add, neg_pow_eq_zero_of_pow_eq_zero hM, sub_zero] at h

/-- Left finite geometric Neumann inverse for a nilpotent matrix: if `M ^ m = 0`, then
`(∑ k ∈ Finset.range m, (-M) ^ k) * (1 + M) = 1`. -/
theorem geom_sum_neg_mul_one_add_of_pow_eq_zero {R ι : Type*} [Fintype ι] [DecidableEq ι]
    [Ring R] {M : Matrix ι ι R} {m : ℕ} (hM : M ^ m = 0) :
    (∑ k ∈ Finset.range m, (-M) ^ k) * (1 + M) = 1 := by
  have h := geom_sum_mul_one_sub (-M) m
  rwa [sub_neg_eq_add, neg_pow_eq_zero_of_pow_eq_zero hM, sub_zero] at h

end NilpotencyAndNeumann

/-! ### 2. Henrici's Schur Eigenvalue Perturbation Theorem -/

section HenriciPerturbation

private lemma isUnit_neg_iff_local {R : Type*} [Ring R] (x : R) :
    IsUnit (-x) ↔ IsUnit x :=
  ⟨fun h ↦ neg_neg x ▸ h.neg, IsUnit.neg⟩

private lemma isUnit_unitary_conj_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U X : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    IsUnit (star U * X * U) ↔ IsUnit X := by
  have hU_unit : IsUnit U := isUnit_iff_exists.mpr
    ⟨star U, mem_unitaryGroup_iff.mp hU, mem_unitaryGroup_iff'.mp hU⟩
  have hUstar_unit : IsUnit (star U) := isUnit_iff_exists.mpr
    ⟨U, mem_unitaryGroup_iff'.mp hU, mem_unitaryGroup_iff.mp hU⟩
  refine ⟨fun h ↦ ?_, fun h ↦ (hUstar_unit.mul h).mul hU_unit⟩
  have h2 : U * (star U * X * U) * star U = X := by
    calc
      U * (star U * X * U) * star U = (U * star U) * X * (U * star U) := by
        simp only [Matrix.mul_assoc]
      _ = X := by rw [mem_unitaryGroup_iff.mp hU, Matrix.one_mul, Matrix.mul_one]
  exact h2 ▸ (hU_unit.mul h).mul hUstar_unit

private lemma norm_pow_le_of_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} {c : ℝ} (hc : 0 ≤ c) (hM : ‖M‖ ≤ c) :
    ∀ k : ℕ, ‖M ^ k‖ ≤ c ^ k := by
  intro k
  induction k with
  | zero => simpa only [pow_zero] using l2_opNorm_one_le
  | succ k ih =>
    calc
      ‖M ^ (k + 1)‖ = ‖M ^ k * M‖ := by rw [pow_succ]
      _ ≤ ‖M ^ k‖ * ‖M‖ := norm_mul_le _ _
      _ ≤ c ^ k * c := mul_le_mul ih hM (norm_nonneg _) (pow_nonneg hc k)
      _ = c ^ (k + 1) := (pow_succ c k).symm

private lemma isDiag_add_sub_smul_one {ι : Type*} [DecidableEq ι] {D N : Matrix ι ι ℂ}
    (hD : D.IsDiag) (z : ℂ) :
    D + N - z • (1 : Matrix ι ι ℂ) = diagonal (fun i ↦ D i i - z) + N := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, diagonal_apply_eq]
    ring
  · simp [hij, hD hij]

variable {ι : Type*} [LinearOrder ι] [Fintype ι] [DecidableEq ι]

private lemma diagonal_add_strictUpper_mul_inv {d : ι → ℂ} (hd : ∀ i : ι, d i ≠ 0)
    {N : Matrix ι ι ℂ} (hN : ∀ i j : ι, j ≤ i → N i j = 0) :
    let Dinv : Matrix ι ι ℂ := diagonal (fun i ↦ (d i)⁻¹)
    let M : Matrix ι ι ℂ := Dinv * N
    let R : Matrix ι ι ℂ := (∑ k ∈ Finset.range (Fintype.card ι), (-M) ^ k) * Dinv
    (diagonal d + N) * R = 1 ∧ R * (diagonal d + N) = 1 := by
  intro Dinv M R
  have hD_mul : diagonal d * Dinv = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hd i)]
    · simp [hij]
  have hDinv_mul : Dinv * diagonal d = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ (hd i)]
    · simp [hij]
  have hM_strict : ∀ i j : ι, j ≤ i → M i j = 0 :=
    mul_apply_eq_zero_of_isDiag_left (isDiag_diagonal _) hN
  have hM_nilp : M ^ Fintype.card ι = 0 := pow_card_eq_zero_of_apply_eq_zero_of_le hM_strict
  have hfactor : diagonal d + N = diagonal d * (1 + M) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hD_mul, Matrix.one_mul]
  refine ⟨?_, ?_⟩
  · calc
      (diagonal d + N) * R
          = diagonal d * ((1 + M) * ∑ k ∈ Finset.range (Fintype.card ι), (-M) ^ k) * Dinv := by
            rw [hfactor]; simp only [R, Matrix.mul_assoc]
      _ = diagonal d * 1 * Dinv := by rw [one_add_mul_geom_sum_neg_of_pow_eq_zero hM_nilp]
      _ = 1 := by rw [Matrix.mul_one, hD_mul]
  · calc
      R * (diagonal d + N)
          = (∑ k ∈ Finset.range (Fintype.card ι), (-M) ^ k) * (Dinv * diagonal d) * (1 + M) := by
            rw [hfactor]; simp only [R, Matrix.mul_assoc]
      _ = (∑ k ∈ Finset.range (Fintype.card ι), (-M) ^ k) * (1 + M) := by
            rw [hDinv_mul, Matrix.mul_one]
      _ = 1 := geom_sum_neg_mul_one_add_of_pow_eq_zero hM_nilp

/-- If `U ∈ unitaryGroup ι ℂ` puts `A` into Schur upper-triangular form `star U * A * U = D + N`
with `D` diagonal and `N` strictly upper triangular, then `spectrum ℂ A` is the range of the
diagonal entries of `D`. -/
theorem spectrum_eq_range_diag_of_schur {A U D N : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (hSchur : star U * A * U = D + N) (hD : D.IsDiag)
    (hN : ∀ i j : ι, j ≤ i → N i j = 0) :
    spectrum ℂ A = Set.range (fun i : ι ↦ D i i) := by
  ext lam
  rw [spectrum.mem_iff, Set.mem_range, Algebra.algebraMap_eq_smul_one]
  have hneg : IsUnit (lam • (1 : Matrix ι ι ℂ) - A) ↔ IsUnit (A - lam • (1 : Matrix ι ι ℂ)) := by
    rw [← isUnit_neg_iff_local, neg_sub]
  have hconj : star U * (A - lam • (1 : Matrix ι ι ℂ)) * U =
      diagonal (fun i ↦ D i i - lam) + N := by
    calc
      star U * (A - lam • (1 : Matrix ι ι ℂ)) * U
          = star U * A * U - lam • (star U * U) := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = D + N - lam • (1 : Matrix ι ι ℂ) := by rw [hSchur, mem_unitaryGroup_iff'.mp hU]
      _ = diagonal (fun i ↦ D i i - lam) + N := isDiag_add_sub_smul_one hD lam
  rw [hneg, ← isUnit_unitary_conj_iff hU, hconj]
  constructor
  · intro hnot
    by_contra! hne
    have hd : ∀ i : ι, D i i - lam ≠ 0 := fun i ↦ sub_ne_zero.mpr (hne i)
    obtain ⟨hR1, hR2⟩ := diagonal_add_strictUpper_mul_inv hd hN
    exact hnot (isUnit_iff_exists.mpr ⟨_, hR1, hR2⟩)
  · rintro ⟨i₀, hi₀⟩ hunit
    let T : Matrix ι ι ℂ := diagonal (fun i ↦ D i i - lam) + N
    have hT_upper : ∀ i j : ι, j < i → T i j = 0 := fun i j hji ↦ by
      simp only [T, Matrix.add_apply, diagonal_apply_ne _ hji.ne', hN i j hji.le, add_zero]
    have hT_diag : ∀ i : ι, T i i = D i i - lam := fun i ↦ by
      simp only [T, Matrix.add_apply, diagonal_apply_eq, hN i i le_rfl, add_zero]
    obtain ⟨m, hm_zero, hm_min⟩ : ∃ m : ι, T m m = 0 ∧ ∀ i < m, D i i - lam ≠ 0 := by
      classical
      let S : Finset ι := Finset.univ.filter (fun i ↦ T i i = 0)
      have hi₀_mem : i₀ ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by rw [hT_diag, hi₀, sub_self]⟩
      refine ⟨S.min' ⟨i₀, hi₀_mem⟩, (Finset.mem_filter.mp (S.min'_mem ⟨i₀, hi₀_mem⟩)).2,
        fun i him h0 ↦ him.not_ge (S.min'_le i
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hT_diag, h0]⟩))⟩
    let d' : ι → ℂ := fun i ↦ if i < m then D i i - lam else 1
    have hd' : ∀ i : ι, d' i ≠ 0 := fun i ↦ by
      dsimp only [d']
      split_ifs with him
      · exact hm_min i him
      · exact one_ne_zero
    let N' : Matrix ι ι ℂ := Matrix.of fun i j ↦ if j < m then N i j else 0
    have hN' : ∀ i j : ι, j ≤ i → N' i j = 0 := fun i j hji ↦ by
      simp [N', hN i j hji]
    let D'inv : Matrix ι ι ℂ := diagonal (fun i ↦ (d' i)⁻¹)
    let R' : Matrix ι ι ℂ :=
      (∑ k ∈ Finset.range (Fintype.card ι), (-(D'inv * N')) ^ k) * D'inv
    have hR'_right : (diagonal d' + N') * R' = 1 :=
      (diagonal_add_strictUpper_mul_inv hd' hN').1
    let u : ι → ℂ := fun i ↦ if i < m then T i m else 0
    let w : ι → ℂ := -(R' *ᵥ u)
    have hw : (diagonal d' + N') *ᵥ w = -u := by
      change (diagonal d' + N') *ᵥ -(R' *ᵥ u) = -u
      rw [mulVec_neg, mulVec_mulVec, hR'_right, one_mulVec]
    have hw_ge : ∀ i : ι, m ≤ i → w i = 0 := fun i hmi ↦ by
      have hrow : ((diagonal d' + N') *ᵥ w) i = w i := by
        rw [mulVec, dotProduct]
        refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
          (fun hiF ↦ False.elim (hiF (Finset.mem_univ i)))).trans ?_
        · simp only [Matrix.add_apply, diagonal_apply_ne _ hji.symm, zero_add, N', Matrix.of_apply]
          split_ifs with hjm
          · rw [hN i j (hjm.trans_le hmi).le, zero_mul]
          · rw [zero_mul]
        · simp [d', N', not_lt.mpr hmi]
      have hu_i : (-u) i = 0 := by simp [u, not_lt.mpr hmi]
      exact hrow.symm.trans ((congrFun hw i).trans hu_i)
    let v : ι → ℂ := fun j ↦ if j = m then 1 else w j
    have hv_m : v m = 1 := by simp [v]
    have hTv : T *ᵥ v = 0 := by
      ext i
      rw [Pi.zero_apply, mulVec, dotProduct]
      rcases lt_trichotomy i m with him | rfl | hmi
      · have hsum_eq : (∑ j : ι, T i j * v j) =
            ((diagonal d' + N') *ᵥ w) i + u i := by
          rw [mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m),
            ← Finset.add_sum_erase Finset.univ
              (fun j ↦ (diagonal d' + N') i j * w j) (Finset.mem_univ m)]
          have hm_w : (diagonal d' + N') i m * w m = 0 := by rw [hw_ge m le_rfl, mul_zero]
          rw [hm_w, zero_add, hv_m, mul_one]
          have hui : u i = T i m := by simp [u, him]
          rw [hui, add_comm (T i m)]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjm_ne : j ≠ m := Finset.ne_of_mem_erase hj
          rcases lt_or_gt_of_ne hjm_ne with hjm | hmj
          · simp only [v, hjm_ne, ↓reduceIte, T, N', Matrix.add_apply, Matrix.of_apply, hjm]
            congr 2
            by_cases hij : i = j
            · subst hij; simp [d', him]
            · simp [diagonal_apply_ne _ hij]
          · simp [v, hjm_ne, hw_ge j hmj.le]
        rw [hsum_eq, hw, Pi.neg_apply, neg_add_cancel]
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        rcases lt_trichotomy j i with hji | rfl | hij
        · rw [hT_upper i j hji, zero_mul]
        · rw [hm_zero, zero_mul]
        · simp [v, hij.ne', hw_ge j hij.le]
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hji : j < i
        · rw [hT_upper i j hji, zero_mul]
        · have hmj : m < j := hmi.trans_le (not_lt.mp hji)
          simp [v, hmj.ne', hw_ge j hmj.le]
    obtain ⟨Q, hQT⟩ := hunit.exists_left_inv
    have hv0 : v = 0 := by
      calc
        v = (1 : Matrix ι ι ℂ) *ᵥ v := (one_mulVec v).symm
        _ = (Q * T) *ᵥ v := by rw [hQT]
        _ = Q *ᵥ (T *ᵥ v) := (mulVec_mulVec v Q T).symm
        _ = 0 := by rw [hTv, mulVec_zero]
    exact one_ne_zero (hv_m.symm.trans (congrFun hv0 m))

/-- Core Henrici resolvent estimate: from `star U * A * U = D + N` and `μ ∈ spectrum ℂ (A + E)`,
there exists `lam₀ ∈ spectrum ℂ A` attaining `δ = sInf ((fun lam ↦ ‖lam - μ‖) '' spectrum ℂ A)`
such that whenever `0 < δ`,
`1 ≤ ‖E‖ * ∑ k ∈ Finset.range (Fintype.card ι), ‖N‖ ^ k * (δ⁻¹) ^ (k + 1)`. -/
private lemma henrici_resolvent_core {A E U D N : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (hSchur : star U * A * U = D + N) (hD : D.IsDiag)
    (hN : ∀ i j : ι, j ≤ i → N i j = 0) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A + E)) :
    1 ≤ Fintype.card ι ∧
      ∃ lam₀ ∈ spectrum ℂ A,
        ‖lam₀ - μ‖ = sInf ((fun lam ↦ ‖lam - μ‖) '' spectrum ℂ A) ∧
          (0 < ‖lam₀ - μ‖ →
            1 ≤ ‖E‖ * ∑ k ∈ Finset.range (Fintype.card ι),
              ‖N‖ ^ k * (‖lam₀ - μ‖⁻¹) ^ (k + 1)) := by
  have hne_ι : Nonempty ι := by
    by_contra h_empty
    have : IsEmpty ι := not_nonempty_iff.mp h_empty
    exact spectrum.mem_iff.mp hμ
      ((show algebraMap ℂ (Matrix ι ι ℂ) μ - (A + E) = 1 by ext i; exact isEmptyElim i) ▸
        isUnit_one)
  let : Nonempty ι := hne_ι
  have hm_ge_one : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hspec : spectrum ℂ A = Set.range (fun i : ι ↦ D i i) :=
    spectrum_eq_range_diag_of_schur hU hSchur hD hN
  obtain ⟨i₀, -, hi₀_min⟩ :=
    Finset.exists_min_image Finset.univ (fun i : ι ↦ ‖D i i - μ‖) Finset.univ_nonempty
  let lam₀ : ℂ := D i₀ i₀
  have hlam₀_mem : lam₀ ∈ spectrum ℂ A := by rw [hspec]; exact ⟨i₀, rfl⟩
  have hsInf_eq : ‖lam₀ - μ‖ = sInf ((fun lam ↦ ‖lam - μ‖) '' spectrum ℂ A) := by
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨‖lam₀ - μ‖, lam₀, hlam₀_mem, rfl⟩ ?_
      rintro _ ⟨lam, hlam, rfl⟩
      rw [hspec] at hlam
      obtain ⟨i, rfl⟩ := hlam
      exact hi₀_min i (Finset.mem_univ i)
    · exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨lam₀, hlam₀_mem, rfl⟩
  refine ⟨hm_ge_one, lam₀, hlam₀_mem, hsInf_eq, fun hδ_pos ↦ ?_⟩
  set δ : ℝ := ‖lam₀ - μ‖
  have hd_ge : ∀ i : ι, δ ≤ ‖D i i - μ‖ := fun i ↦ hi₀_min i (Finset.mem_univ i)
  have hd_ne : ∀ i : ι, D i i - μ ≠ 0 := fun i ↦
    sub_ne_zero.mpr fun heq ↦ (hd_ge i).not_gt (by simpa [heq] using hδ_pos)
  let Dinv : Matrix ι ι ℂ := diagonal (fun i ↦ (D i i - μ)⁻¹)
  let M : Matrix ι ι ℂ := Dinv * N
  let R : Matrix ι ι ℂ := (∑ k ∈ Finset.range (Fintype.card ι), (-M) ^ k) * Dinv
  have hR_inv : (diagonal (fun i ↦ D i i - μ) + N) * R = 1 ∧
      R * (diagonal (fun i ↦ D i i - μ) + N) = 1 :=
    diagonal_add_strictUpper_mul_inv hd_ne hN
  have hDinv_norm : ‖Dinv‖ ≤ δ⁻¹ := by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hδ_pos.le)).mpr fun i ↦ ?_
    rw [norm_inv]
    exact inv_anti₀ hδ_pos (hd_ge i)
  let E' : Matrix ι ι ℂ := star U * E * U
  have hE'_norm : ‖E'‖ = ‖E‖ := by
    change ‖((⟨star U, Unitary.star_mem hU⟩ : unitary (Matrix ι ι ℂ)) : Matrix ι ι ℂ) * E *
      ((⟨U, hU⟩ : unitary (Matrix ι ι ℂ)) : Matrix ι ι ℂ)‖ = ‖E‖
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hnot_unit : ¬ IsUnit (1 + R * E') := fun h1RE ↦ by
    have hconj : star U * ((A + E) - μ • (1 : Matrix ι ι ℂ)) * U =
        (diagonal (fun i ↦ D i i - μ) + N) * (1 + R * E') := by
      calc
        star U * ((A + E) - μ • (1 : Matrix ι ι ℂ)) * U
            = (star U * A * U - μ • (star U * U)) + E' := by
              simp only [E', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
                Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, add_sub_right_comm]
        _ = (diagonal (fun i ↦ D i i - μ) + N) + E' := by
              rw [hSchur, mem_unitaryGroup_iff'.mp hU, isDiag_add_sub_smul_one hD μ]
        _ = (diagonal (fun i ↦ D i i - μ) + N) * (1 + R * E') := by
              rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hR_inv.1, Matrix.one_mul]
    have hDN_unit : IsUnit (diagonal (fun i ↦ D i i - μ) + N) :=
      isUnit_iff_exists.mpr ⟨R, hR_inv.1, hR_inv.2⟩
    have hAE_unit : IsUnit ((A + E) - μ • (1 : Matrix ι ι ℂ)) :=
      (isUnit_unitary_conj_iff hU).mp (hconj ▸ hDN_unit.mul h1RE)
    refine spectrum.mem_iff.mp hμ ?_
    rw [Algebra.algebraMap_eq_smul_one, ← neg_sub (A + E), isUnit_neg_iff_local]
    exact hAE_unit
  have h1_le_RE : 1 ≤ ‖R * E'‖ := by
    by_contra! hlt
    have hlt' : ‖-(R * E')‖ < 1 := by rwa [norm_neg]
    have hu := isUnit_one_sub_of_norm_lt_one hlt'
    rw [sub_neg_eq_add] at hu
    exact hnot_unit hu
  have hnegM_norm : ‖-M‖ ≤ δ⁻¹ * ‖N‖ := by
    rw [norm_neg]
    exact (norm_mul_le Dinv N).trans (mul_le_mul_of_nonneg_right hDinv_norm (norm_nonneg N))
  have hR_norm : ‖R‖ ≤ ∑ k ∈ Finset.range (Fintype.card ι), ‖N‖ ^ k * (δ⁻¹) ^ (k + 1) := by
    calc
      ‖R‖ ≤ ‖∑ k ∈ Finset.range (Fintype.card ι), (-M) ^ k‖ * ‖Dinv‖ := norm_mul_le _ _
      _ ≤ (∑ k ∈ Finset.range (Fintype.card ι), ‖(-M) ^ k‖) * δ⁻¹ :=
        mul_le_mul (norm_sum_le _ _) hDinv_norm (norm_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      _ ≤ (∑ k ∈ Finset.range (Fintype.card ι), (δ⁻¹ * ‖N‖) ^ k) * δ⁻¹ := by
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ ?_)
          (inv_nonneg.mpr hδ_pos.le)
        exact norm_pow_le_of_l2_opNorm (mul_nonneg (inv_nonneg.mpr hδ_pos.le) (norm_nonneg N))
          hnegM_norm k
      _ = ∑ k ∈ Finset.range (Fintype.card ι), ‖N‖ ^ k * (δ⁻¹) ^ (k + 1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, pow_succ]; ring
  calc
    (1 : ℝ) ≤ ‖R * E'‖ := h1_le_RE
    _ ≤ ‖R‖ * ‖E'‖ := norm_mul_le R E'
    _ = ‖E‖ * ‖R‖ := by rw [hE'_norm, mul_comm]
    _ ≤ ‖E‖ * ∑ k ∈ Finset.range (Fintype.card ι), ‖N‖ ^ k * (δ⁻¹) ^ (k + 1) :=
      mul_le_mul_of_nonneg_left hR_norm (norm_nonneg E)

private lemma min_pow_le_of_resolvent_bound {m : ℕ} {δ e nrm : ℝ}
    (hδ : 0 ≤ δ) (he : 0 ≤ e) (hn : 0 ≤ nrm)
    (hres : 0 < δ → 1 ≤ e * ∑ k ∈ Finset.range m, nrm ^ k * (δ⁻¹) ^ (k + 1)) :
    min δ (δ ^ m) ≤ e * ∑ k ∈ Finset.range m, nrm ^ k := by
  have hθ_nonneg : 0 ≤ e * ∑ k ∈ Finset.range m, nrm ^ k :=
    mul_nonneg he (Finset.sum_nonneg fun k _ ↦ pow_nonneg hn k)
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · exact (min_le_left _ _).trans hθ_nonneg
  · have h1 := hres hδ_pos
    rcases le_or_gt 1 δ with h1δ | hδ1
    · have hinv_le : δ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1δ
      have hsum_le : (∑ k ∈ Finset.range m, nrm ^ k * (δ⁻¹) ^ (k + 1)) ≤
          (∑ k ∈ Finset.range m, nrm ^ k) * δ⁻¹ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hn k)
        simpa only [pow_one] using
          pow_le_pow_of_le_one (inv_nonneg.mpr hδ_pos.le) hinv_le (Nat.succ_pos k)
      have h1' : 1 ≤ (e * ∑ k ∈ Finset.range m, nrm ^ k) * δ⁻¹ := by
        calc
          1 ≤ e * ∑ k ∈ Finset.range m, nrm ^ k * (δ⁻¹) ^ (k + 1) := h1
          _ ≤ e * ((∑ k ∈ Finset.range m, nrm ^ k) * δ⁻¹) := mul_le_mul_of_nonneg_left hsum_le he
          _ = (e * ∑ k ∈ Finset.range m, nrm ^ k) * δ⁻¹ := (mul_assoc _ _ _).symm
      have hδ_le : δ ≤ e * ∑ k ∈ Finset.range m, nrm ^ k := by
        have hmul := mul_le_mul_of_nonneg_right h1' hδ_pos.le
        rwa [ one_mul, inv_mul_cancel_right₀ hδ_pos.ne'] at hmul
      exact (min_le_left _ _).trans hδ_le
    · have h1_le_inv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ_pos).mpr hδ1.le
      have hsum_le : (∑ k ∈ Finset.range m, nrm ^ k * (δ⁻¹) ^ (k + 1)) ≤
          (∑ k ∈ Finset.range m, nrm ^ k) * (δ ^ m)⁻¹ := by
        rw [Finset.sum_mul, ← inv_pow]
        refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hn k)
        exact pow_le_pow_right₀ h1_le_inv (Finset.mem_range.mp hk)
      have h1' : 1 ≤ (e * ∑ k ∈ Finset.range m, nrm ^ k) * (δ ^ m)⁻¹ := by
        calc
          1 ≤ e * ∑ k ∈ Finset.range m, nrm ^ k * (δ⁻¹) ^ (k + 1) := h1
          _ ≤ e * ((∑ k ∈ Finset.range m, nrm ^ k) * (δ ^ m)⁻¹) :=
            mul_le_mul_of_nonneg_left hsum_le he
          _ = (e * ∑ k ∈ Finset.range m, nrm ^ k) * (δ ^ m)⁻¹ := (mul_assoc _ _ _).symm
      have hpow_pos : 0 < δ ^ m := pow_pos hδ_pos m
      have hpow_le : δ ^ m ≤ e * ∑ k ∈ Finset.range m, nrm ^ k := by
        have hmul := mul_le_mul_of_nonneg_right h1' hpow_pos.le
        rwa [one_mul, inv_mul_cancel_right₀ hpow_pos.ne'] at hmul
      exact (min_le_right _ _).trans hpow_le

private lemma le_max_rpow_of_min_pow_le {m : ℕ} (hm : 1 ≤ m) {δ θ : ℝ}
    (hδ : 0 ≤ δ) (hmin : min δ (δ ^ m) ≤ θ) :
    δ ≤ max θ (θ ^ (1 / (m : ℝ))) := by
  rcases le_total 1 δ with h1δ | hδ1
  · have hmin_eq : min δ (δ ^ m) = δ :=
      min_eq_left (le_self_pow₀ h1δ (by omega))
    rw [hmin_eq] at hmin
    exact hmin.trans (le_max_left _ _)
  · have hmin_eq : min δ (δ ^ m) = δ ^ m :=
      min_eq_right (by simpa only [pow_one] using pow_le_pow_of_le_one hδ hδ1 hm)
    rw [hmin_eq] at hmin
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hrpow : (δ ^ m) ^ (1 / (m : ℝ)) ≤ θ ^ (1 / (m : ℝ)) :=
      Real.rpow_le_rpow (pow_nonneg hδ m) hmin (one_div_nonneg.mpr hm_pos.le)
    have hlhs : (δ ^ m) ^ (1 / (m : ℝ)) = δ := by
      rw [← Real.rpow_natCast δ m, ← Real.rpow_mul hδ, mul_one_div_cancel hm_pos.ne',
        Real.rpow_one]
    rw [hlhs] at hrpow
    exact hrpow.trans (le_max_right _ _)

/-- **Henrici's Schur eigenvalue perturbation theorem (minimum-power form)**: if
`U ∈ unitaryGroup ι ℂ`, `star U * A * U = D + N` with `D` diagonal and `N` strictly upper
triangular (`∀ i j, j ≤ i → N i j = 0`), and `μ ∈ spectrum ℂ (A + E)`, then some
`lam ∈ spectrum ℂ A` satisfies `min ‖lam - μ‖ (‖lam - μ‖ ^ Fintype.card ι) ≤
‖E‖ * ∑ k ∈ Finset.range (Fintype.card ι), ‖N‖ ^ k`. -/
theorem henrici_exists_mem_spectrum_min_pow_le
    {A E U D N : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (hSchur : star U * A * U = D + N) (hD : D.IsDiag)
    (hN : ∀ i j : ι, j ≤ i → N i j = 0) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A + E)) :
    ∃ lam ∈ spectrum ℂ A,
      min ‖lam - μ‖ (‖lam - μ‖ ^ Fintype.card ι) ≤
        ‖E‖ * ∑ k ∈ Finset.range (Fintype.card ι), ‖N‖ ^ k := by
  obtain ⟨-, lam₀, hlam₀_mem, -, hres⟩ := henrici_resolvent_core hU hSchur hD hN hμ
  exact ⟨lam₀, hlam₀_mem,
    min_pow_le_of_resolvent_bound (norm_nonneg _) (norm_nonneg E) (norm_nonneg N) hres⟩

/-- **Henrici's Schur eigenvalue perturbation theorem (fractional-exponent existential form)**: if
`U ∈ unitaryGroup ι ℂ`, `star U * A * U = D + N` with `D` diagonal and `N` strictly upper
triangular, and `μ ∈ spectrum ℂ (A + E)`, then there exists `lam ∈ spectrum ℂ A` within distance
`max θ (θ ^ (1 / Fintype.card ι))` of `μ`, where
`θ = ‖E‖ * ∑ k ∈ Finset.range (Fintype.card ι), ‖N‖ ^ k`. -/
theorem henrici_exists_mem_spectrum_norm_sub_le
    {A E U D N : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (hSchur : star U * A * U = D + N) (hD : D.IsDiag)
    (hN : ∀ i j : ι, j ≤ i → N i j = 0) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A + E)) :
    ∃ lam ∈ spectrum ℂ A,
      ‖lam - μ‖ ≤
        max (‖E‖ * ∑ k ∈ Finset.range (Fintype.card ι), ‖N‖ ^ k)
          ((‖E‖ * ∑ k ∈ Finset.range (Fintype.card ι), ‖N‖ ^ k) ^
            (1 / (Fintype.card ι : ℝ))) := by
  obtain ⟨hm, lam₀, hlam₀_mem, -, hres⟩ := henrici_resolvent_core hU hSchur hD hN hμ
  have hmin := min_pow_le_of_resolvent_bound (norm_nonneg _) (norm_nonneg E)
    (norm_nonneg N) hres
  exact ⟨lam₀, hlam₀_mem, le_max_rpow_of_min_pow_le hm (norm_nonneg _) hmin⟩

/-- **Henrici's Schur eigenvalue perturbation theorem (spectral distance `sInf` form)**: if
`U ∈ unitaryGroup ι ℂ`, `star U * A * U = D + N` with `D` diagonal and `N` strictly upper
triangular, and `μ ∈ spectrum ℂ (A + E)`, then
`sInf ((fun lam ↦ ‖lam - μ‖) '' spectrum ℂ A)` is at most `max θ (θ ^ (1 / Fintype.card ι))`,
where `θ = ‖E‖ * ∑ k ∈ Finset.range (Fintype.card ι), ‖N‖ ^ k`. -/
theorem henrici_sInf_norm_sub_le
    {A E U D N : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (hSchur : star U * A * U = D + N) (hD : D.IsDiag)
    (hN : ∀ i j : ι, j ≤ i → N i j = 0) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A + E)) :
    sInf ((fun lam ↦ ‖lam - μ‖) '' spectrum ℂ A) ≤
      max (‖E‖ * ∑ k ∈ Finset.range (Fintype.card ι), ‖N‖ ^ k)
        ((‖E‖ * ∑ k ∈ Finset.range (Fintype.card ι), ‖N‖ ^ k) ^
          (1 / (Fintype.card ι : ℝ))) := by
  obtain ⟨hm, lam₀, -, hsInf_eq, hres⟩ := henrici_resolvent_core hU hSchur hD hN hμ
  have hmin := min_pow_le_of_resolvent_bound (norm_nonneg _) (norm_nonneg E)
    (norm_nonneg N) hres
  rw [← hsInf_eq]
  exact le_max_rpow_of_min_pow_le hm (norm_nonneg _) hmin

end HenriciPerturbation

/-! ### 3. Normal Matrix Perturbation Corollary -/

section NormalCorollary

private lemma l2_opNorm_reindex_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (E : Matrix m m ℂ) :
    ‖reindex e e E‖ ≤ ‖E‖ := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine (toEuclideanCLM (n := n) (𝕜 := ℂ) (reindex e e E)).opNorm_le_bound (norm_nonneg E)
    fun x ↦ ?_
  let y : EuclideanSpace ℂ m := WithLp.toLp 2 (fun i ↦ x.ofLp (e i))
  have hy_norm : ‖y‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg y) (norm_nonneg x)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← e.sum_comp]
  have hEy : ‖(toEuclideanCLM (n := n) (𝕜 := ℂ) (reindex e e E)) x‖ =
      ‖(toEuclideanCLM (n := m) (𝕜 := ℂ) E) y‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    simp only [ofLp_toEuclideanCLM, mulVec, dotProduct, reindex_apply, submatrix_apply, y]
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [e.symm_apply_apply]
  rw [hEy, ← hy_norm]
  exact E.l2_opNorm_mulVec y

/-- **Normal matrix eigenvalue perturbation theorem**: for any normal complex matrix
`A : Matrix n n ℂ` (`[IsStarNormal A]`) and perturbation `E : Matrix n n ℂ` on a finite index set,
every `μ ∈ spectrum ℂ (A + E)` satisfies `‖lam - μ‖ ≤ ‖E‖` for some `lam ∈ spectrum ℂ A`. -/
theorem exists_mem_spectrum_norm_sub_le_of_isStarNormal {n : Type*} [Fintype n] [DecidableEq n]
    {A E : Matrix n n ℂ} [IsStarNormal A] {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A + E)) :
    ∃ lam ∈ spectrum ℂ A, ‖lam - μ‖ ≤ ‖E‖ := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let φ : Matrix n n ℂ ≃ₐ[ℂ] Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ :=
    reindexAlgEquiv ℂ ℂ e
  let A' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := reindex e e A
  let E' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := reindex e e E
  have hspecA' : spectrum ℂ A' = spectrum ℂ A := AlgEquiv.spectrum_eq φ A
  have hμ' : μ ∈ spectrum ℂ (A' + E') := by
    have hmap : φ (A + E) = A' + E' := map_add φ A E
    rw [← hmap, AlgEquiv.spectrum_eq φ (A + E)]
    exact hμ
  have hA'_norm : IsStarNormal A' := by
    rw [isStarNormal_iff, commute_iff_eq]
    have hstar : star A' = φ (star A) := by
      ext i j; simp [A', φ, star_eq_conjTranspose]
    have hA'_eq : A' = φ A := rfl
    rw [hstar, hA'_eq, ← map_mul, ‹IsStarNormal A›.star_comm_self.eq, map_mul]
  obtain ⟨U, hU, hT⟩ := exists_mem_unitaryGroup_isUpperTriangular A'
  have hT_norm : IsStarNormal (star U * A' * U) := by
    rw [isStarNormal_iff, commute_iff_eq]
    have hstar : star (star U * A' * U) = star U * star A' * U := by
      simp [star_mul, Matrix.mul_assoc]
    have hconj (X Y : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ) :
        (star U * X * U) * (star U * Y * U) = star U * (X * Y) * U := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U (star U), mem_unitaryGroup_iff.mp hU, Matrix.one_mul]
    rw [hstar, hconj, hconj, hA'_norm.star_comm_self.eq]
  have hD : (star U * A' * U).IsDiag := hT.isDiag_of_isStarNormal
  have hSchur : star U * A' * U = (star U * A' * U) + 0 := (add_zero _).symm
  obtain ⟨hm, lam₀, hlam₀_mem, -, hres⟩ := henrici_resolvent_core hU hSchur hD
    (fun _ _ _ ↦ rfl) hμ'
  rw [hspecA'] at hlam₀_mem
  refine ⟨lam₀, hlam₀_mem, ?_⟩
  rcases eq_or_lt_of_le (norm_nonneg (lam₀ - μ)) with h0 | hδ_pos
  · rw [← h0]; exact norm_nonneg E
  · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
    have h1 := hres hδ_pos
    rw [hm', Finset.sum_range_succ', norm_zero, pow_zero, pow_one, one_mul] at h1
    have htail : (∑ k ∈ Finset.range m',
        (0 : ℝ) ^ (k + 1) * (‖lam₀ - μ‖⁻¹) ^ (k + 1 + 1)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [zero_pow (Nat.succ_ne_zero k), zero_mul]
    rw [htail, zero_add] at h1
    have hle_E' : ‖lam₀ - μ‖ ≤ ‖E'‖ := by
      have hmul := mul_le_mul_of_nonneg_right h1 hδ_pos.le
      rwa [one_mul, inv_mul_cancel_right₀ hδ_pos.ne'] at hmul
    exact hle_E'.trans (l2_opNorm_reindex_le e E)

/-- Spectral distance (`sInf`) form of the normal matrix eigenvalue perturbation corollary: for
normal `A : Matrix n n ℂ` (`[IsStarNormal A]`) and `μ ∈ spectrum ℂ (A + E)`,
`sInf ((fun lam ↦ ‖lam - μ‖) '' spectrum ℂ A) ≤ ‖E‖`. -/
theorem sInf_norm_sub_le_of_isStarNormal {n : Type*} [Fintype n] [DecidableEq n]
    {A E : Matrix n n ℂ} [IsStarNormal A] {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A + E)) :
    sInf ((fun lam ↦ ‖lam - μ‖) '' spectrum ℂ A) ≤ ‖E‖ := by
  obtain ⟨lam, hlam, hle⟩ := exists_mem_spectrum_norm_sub_le_of_isStarNormal hμ
  refine (csInf_le ⟨0, ?_⟩ (Set.mem_image_of_mem _ hlam)).trans hle
  rintro _ ⟨_, _, rfl⟩
  exact norm_nonneg _

end NormalCorollary

/-! ### 4. Jordan `2 × 2` Fractional-Exponent Sharpness Witness -/

section JordanTwoSharpness

/-- The `2 × 2` complex nilpotent Jordan block `!![0, 1; 0, 0]`. -/
def jordanTwoNilpotent : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- Definitional expansion of `Matrix.jordanTwoNilpotent`. -/
theorem jordanTwoNilpotent_def : jordanTwoNilpotent = !![0, 1; 0, 0] := by
  rw [jordanTwoNilpotent]

@[simp, grind =]
theorem jordanTwoNilpotent_zero_zero : jordanTwoNilpotent 0 0 = 0 := by
  rw [jordanTwoNilpotent]; rfl

@[simp, grind =]
theorem jordanTwoNilpotent_zero_one : jordanTwoNilpotent 0 1 = 1 := by
  rw [jordanTwoNilpotent]; rfl

@[simp, grind =]
theorem jordanTwoNilpotent_one_zero : jordanTwoNilpotent 1 0 = 0 := by
  rw [jordanTwoNilpotent]; rfl

@[simp, grind =]
theorem jordanTwoNilpotent_one_one : jordanTwoNilpotent 1 1 = 0 := by
  rw [jordanTwoNilpotent]; rfl

/-- The `2 × 2` lower-left perturbation matrix `!![0, 0; (ε : ℂ), 0]` for `ε : ℝ`. -/
def jordanTwoPerturb (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; (ε : ℂ), 0]

/-- Definitional expansion of `Matrix.jordanTwoPerturb`. -/
theorem jordanTwoPerturb_def (ε : ℝ) : jordanTwoPerturb ε = !![0, 0; (ε : ℂ), 0] := by
  rw [jordanTwoPerturb]

@[simp, grind =]
theorem jordanTwoPerturb_zero_zero (ε : ℝ) : jordanTwoPerturb ε 0 0 = 0 := by
  rw [jordanTwoPerturb]; rfl

@[simp, grind =]
theorem jordanTwoPerturb_zero_one (ε : ℝ) : jordanTwoPerturb ε 0 1 = 0 := by
  rw [jordanTwoPerturb]; rfl

@[simp, grind =]
theorem jordanTwoPerturb_one_zero (ε : ℝ) : jordanTwoPerturb ε 1 0 = (ε : ℂ) := by
  rw [jordanTwoPerturb]; rfl

@[simp, grind =]
theorem jordanTwoPerturb_one_one (ε : ℝ) : jordanTwoPerturb ε 1 1 = 0 := by
  rw [jordanTwoPerturb]; rfl

@[simp, grind =]
theorem jordanTwoPerturb_zero : jordanTwoPerturb 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `Matrix.jordanTwoNilpotent` is strictly upper triangular (`j ≤ i → M i j = 0`). -/
theorem jordanTwoNilpotent_apply_eq_zero_of_le (i j : Fin 2) (hji : j ≤ i) :
    jordanTwoNilpotent i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all

/-- Trivial-unitary Schur decomposition witness `U = 1`, `D = 0`, `N = jordanTwoNilpotent` for
`Matrix.jordanTwoNilpotent`. -/
theorem jordanTwoNilpotent_schur_decomp :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitaryGroup (Fin 2) ℂ ∧
      star (1 : Matrix (Fin 2) (Fin 2) ℂ) * jordanTwoNilpotent * 1 = 0 + jordanTwoNilpotent ∧
      (0 : Matrix (Fin 2) (Fin 2) ℂ).IsDiag ∧
      ∀ i j : Fin 2, j ≤ i → jordanTwoNilpotent i j = 0 :=
  ⟨Submonoid.one_mem _, by simp, isDiag_zero, jordanTwoNilpotent_apply_eq_zero_of_le⟩

/-- Under `Matrix.Norms.L2Operator`, `‖jordanTwoNilpotent‖ = 1`. -/
@[simp]
theorem norm_jordanTwoNilpotent : ‖jordanTwoNilpotent‖ = 1 := by
  have hJJ : jordanTwoNilpotentᴴ * jordanTwoNilpotent = diagonal ![(0 : ℂ), 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hsq : ‖jordanTwoNilpotent‖ * ‖jordanTwoNilpotent‖ = 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self, hJJ, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp
    · simpa using norm_le_pi_norm ![(0 : ℂ), 1] 1
  nlinarith [norm_nonneg jordanTwoNilpotent]

/-- Under `Matrix.Norms.L2Operator`, `‖jordanTwoPerturb ε‖ = ε` for every `0 ≤ ε`. -/
theorem norm_jordanTwoPerturb {ε : ℝ} (hε : 0 ≤ ε) : ‖jordanTwoPerturb ε‖ = ε := by
  have hEE : (jordanTwoPerturb ε)ᴴ * jordanTwoPerturb ε =
      diagonal ![((ε ^ 2 : ℝ) : ℂ), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sq]
  have hsq : ‖jordanTwoPerturb ε‖ * ‖jordanTwoPerturb ε‖ = ε * ε := by
    rw [← l2_opNorm_conjTranspose_mul_self, hEE, l2_opNorm_diagonal]
    have hsup : ‖![((ε ^ 2 : ℝ) : ℂ), 0]‖ = ε ^ 2 := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (sq_nonneg ε)).mpr fun i ↦ ?_) ?_
      · fin_cases i <;> simp [Complex.norm_real, sq_nonneg ε]
      · have h0 := norm_le_pi_norm ![((ε ^ 2 : ℝ) : ℂ), 0] 0
        simpa [Complex.norm_real, abs_of_nonneg (sq_nonneg ε)] using h0
    linarith [hsup, sq ε]
  nlinarith [norm_nonneg (jordanTwoPerturb ε), hε]

/-- The spectrum of `Matrix.jordanTwoNilpotent` over `ℂ` is `{0}`. -/
@[simp]
theorem spectrum_jordanTwoNilpotent : spectrum ℂ jordanTwoNilpotent = {0} := by
  obtain ⟨hU, hSchur, hD, hN⟩ := jordanTwoNilpotent_schur_decomp
  rw [spectrum_eq_range_diag_of_schur hU hSchur hD hN]
  exact Set.range_const

/-- For every `0 ≤ ε`, `(Real.sqrt ε : ℂ)` belongs to
`spectrum ℂ (jordanTwoNilpotent + jordanTwoPerturb ε)`, witnessed by eigenvector
`![1, (Real.sqrt ε : ℂ)]`. -/
theorem ofReal_sqrt_mem_spectrum_jordanTwoNilpotent_add_perturb {ε : ℝ} (hε : 0 ≤ ε) :
    (Real.sqrt ε : ℂ) ∈ spectrum ℂ (jordanTwoNilpotent + jordanTwoPerturb ε) := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  intro hunit
  let v : Fin 2 → ℂ := ![1, (Real.sqrt ε : ℂ)]
  have hv_eig : (jordanTwoNilpotent + jordanTwoPerturb ε) *ᵥ v = (Real.sqrt ε : ℂ) • v := by
    ext i
    fin_cases i
    · simp [v, mulVec, dotProduct, Fin.sum_univ_two]
    · suffices (ε : ℂ) = (Real.sqrt ε : ℂ) ^ 2 by
        simpa [v, mulVec, dotProduct, Fin.sum_univ_two, ← sq] using this
      norm_cast
      exact (Real.sq_sqrt hε).symm
  have hker : ((Real.sqrt ε : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (jordanTwoNilpotent + jordanTwoPerturb ε)) *ᵥ v = 0 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, hv_eig, sub_self]
  obtain ⟨Q, hQ⟩ := hunit.exists_left_inv
  have hv0 : v = 0 := by
    calc
      v = (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v := (one_mulVec v).symm
      _ = (Q * _) *ᵥ v := by rw [hQ]
      _ = Q *ᵥ (_ *ᵥ v) := (mulVec_mulVec v Q _).symm
      _ = 0 := by rw [hker, mulVec_zero]
  exact one_ne_zero (congrFun hv0 0)

/-- **Failure of linear perturbation bounds on a `2 × 2` Jordan block**: for `0 < ε < 1 / 4`, the
unexponentiated Henrici product
`‖jordanTwoPerturb ε‖ * ∑ k ∈ Finset.range 2, ‖jordanTwoNilpotent‖ ^ k` (`= 2 * ε`) is strictly
smaller than the spectral distance `√ε` from `(Real.sqrt ε : ℂ)` to
`spectrum ℂ jordanTwoNilpotent`. -/
theorem henrici_linear_bound_fails_jordanTwo {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4) :
    ‖jordanTwoPerturb ε‖ * ∑ k ∈ Finset.range 2, ‖jordanTwoNilpotent‖ ^ k <
      sInf ((fun lam ↦ ‖lam - (Real.sqrt ε : ℂ)‖) '' spectrum ℂ jordanTwoNilpotent) := by
  have hlhs : ‖jordanTwoPerturb ε‖ * ∑ k ∈ Finset.range 2, ‖jordanTwoNilpotent‖ ^ k = 2 * ε := by
    rw [norm_jordanTwoPerturb hε_pos.le, norm_jordanTwoNilpotent]
    norm_num [Finset.sum_range_succ]
    ring
  have hrhs : sInf ((fun lam ↦ ‖lam - (Real.sqrt ε : ℂ)‖) '' spectrum ℂ jordanTwoNilpotent) =
      Real.sqrt ε := by
    rw [spectrum_jordanTwoNilpotent, Set.image_singleton, zero_sub, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg ε), csInf_singleton]
  rw [hlhs, hrhs, Real.lt_sqrt (by positivity)]
  nlinarith

/-- **Joint instantiation of Henrici's fractional bound on the `2 × 2` Jordan block**: for
`0 ≤ ε ≤ 1 / 2`, applying `Matrix.henrici_sInf_norm_sub_le` directly to
`Matrix.jordanTwoNilpotent` and `Matrix.jordanTwoPerturb ε` yields `√ε ≤ (2 * ε) ^ (1 / 2)`. -/
theorem henrici_fractional_bound_jordanTwo {ε : ℝ} (hε_nonneg : 0 ≤ ε) (hε_le : ε ≤ 1 / 2) :
    Real.sqrt ε ≤ (2 * ε) ^ (1 / (2 : ℝ)) := by
  obtain ⟨hU, hSchur, hD, hN⟩ := jordanTwoNilpotent_schur_decomp
  have hbound := henrici_sInf_norm_sub_le hU hSchur hD hN
    (ofReal_sqrt_mem_spectrum_jordanTwoNilpotent_add_perturb hε_nonneg)
  have hsInf : sInf ((fun lam ↦ ‖lam - (Real.sqrt ε : ℂ)‖) '' spectrum ℂ jordanTwoNilpotent) =
      Real.sqrt ε := by
    rw [spectrum_jordanTwoNilpotent, Set.image_singleton, zero_sub, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg ε), csInf_singleton]
  have hθ : ‖jordanTwoPerturb ε‖ * ∑ k ∈ Finset.range (Fintype.card (Fin 2)),
      ‖jordanTwoNilpotent‖ ^ k = 2 * ε := by
    rw [Fintype.card_fin, norm_jordanTwoPerturb hε_nonneg, norm_jordanTwoNilpotent]
    norm_num [Finset.sum_range_succ]
    ring
  rw [hsInf, hθ, Fintype.card_fin, Nat.cast_ofNat] at hbound
  have hmax : max (2 * ε) ((2 * ε) ^ (1 / (2 : ℝ))) = (2 * ε) ^ (1 / (2 : ℝ)) := by
    refine max_eq_right ?_
    rcases eq_or_lt_of_le hε_nonneg with rfl | hε_pos
    · norm_num
    · have h2ε_le : 2 * ε ≤ 1 := by linarith
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge (by positivity) h2ε_le (by norm_num : (1 / (2 : ℝ)) ≤ 1)
  rwa [hmax] at hbound

end JordanTwoSharpness

end Matrix
