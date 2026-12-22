module

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.LinearAlgebra.Matrix.InducedLpNorm
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# General `ℓ_p` Matrix Condition Numbers and Bauer–Fike Eigenvalue Perturbation

For `1 ≤ p ≤ ∞` (`p : ℝ≥0∞`, `[Fact (1 ≤ p)]`), finite index sets, and `[RCLike 𝕜]` scalar fields
(`ℝ` or `ℂ`), this module builds on the induced `ℓ_p → ℓ_p` matrix operator norm
`Matrix.lpOpNorm` (`PaperLib.LinearAlgebra.Matrix.InducedLpNorm`) to establish:

1. **Additional `ℓ_p` operator-norm identities**: negation, subtraction triangle inequality,
   action-bound characterization (`Matrix.lpOpNorm_le_iff`), exact diagonal evaluation
   (`Matrix.lpOpNorm_diagonal`), and `[RCLike 𝕜]` bridges to `L2Operator` and
   `Matrix.Norms.Operator`.
2. **Induced `ℓ_p` condition number (`Matrix.lpCondNumber`)**: algebraic identities,
   submultiplicativity, lower bound `1 ≤ lpCondNumber p A` for units on nonempty index types, and
   bridges to `Matrix.l2CondNumber` and `Matrix.linftyCondNumber`.
3. **Banach perturbation stability and `ℓ_p` Bauer–Fike theorem**: Neumann-series invertibility of
   `A + E` and inverse norm bound when `lpOpNorm p A⁻¹ * lpOpNorm p E < 1`, plus the general `ℓ_p`
   Bauer–Fike eigenvalue perturbation theorem (in both `mulVec` and `HasEigenvalue` forms) and its
   unit-condition specialization.
4. **Sharp `2 × 2` witnesses**: exact evaluation of `lpOpNorm p (diagonal ![3, -2])` and a
   `2 × 2` non-normal shear family demonstrating linear condition-number amplification across all
   `1 ≤ p ≤ ∞`.

## Main declarations

- `Matrix.lpOpNorm_le_iff`, `Matrix.lpOpNorm_diagonal`, `Matrix.lpOpNorm_two_eq_l2OpNorm_rclike`,
  `Matrix.lpOpNorm_top_eq_linftyOpNorm_rclike`.
- `Matrix.lpCondNumber`, `Matrix.one_le_lpCondNumber`, `Matrix.lpCondNumber_two_eq_l2CondNumber`,
  `Matrix.lpCondNumber_top_eq_linftyCondNumber`.
- `Matrix.isUnit_add_and_lpOpNorm_inv_le`,
  `Matrix.exists_norm_sub_le_lpCondNumber_mul_of_mulVec_eq_smul`,
  `Matrix.exists_norm_sub_le_lpCondNumber_mul_of_hasEigenvalue`,
  `Matrix.exists_norm_sub_le_lpOpNorm_of_lpCondNumber_eq_one`.
- `Matrix.lpOpNorm_diag_fin_two_witness`, `Matrix.bauerFike_lp_cond_amplification_twoByTwo`.

## References

* Sergey Dolgov, Dante Kalise, Luca Saluzzi, *Statistical Proper Orthogonal Decomposition for
  model reduction in feedback control*, arXiv:2311.16332 (2023) (source licensed under CC BY
  4.0).
-/

public section

open scoped ENNReal

namespace Matrix

/-! ### Additional `ℓ_p` matrix operator-norm properties -/

section LpOpNorm
variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Negation preserves `Matrix.lpOpNorm`. -/
@[simp, grind =] theorem lpOpNorm_neg (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix m n 𝕜) :
    lpOpNorm p (-A) = lpOpNorm p A := by
  rw [← neg_one_smul 𝕜 A, lpOpNorm_smul, norm_neg, norm_one, one_mul]

/-- Subadditivity of `Matrix.lpOpNorm` under subtraction. -/
theorem lpOpNorm_sub_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (A B : Matrix m n 𝕜) :
    lpOpNorm p (A - B) ≤ lpOpNorm p A + lpOpNorm p B := by
  rw [sub_eq_add_neg]
  exact (lpOpNorm_add_le p A (-B)).trans_eq (by rw [lpOpNorm_neg])

/-- Action bound for `Matrix.lpOpNorm` on `PiLp p` vectors. -/
theorem norm_toLp_mulVec_le_lpOpNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix m n 𝕜)
    (x : PiLp p (fun _ : n ↦ 𝕜)) :
    ‖WithLp.toLp p (A *ᵥ x.ofLp)‖ ≤ lpOpNorm p A * ‖x‖ :=
  norm_toLp_mulVec_le p A x.ofLp

/-- Characterization of upper bounds on `Matrix.lpOpNorm` via `PiLp p` vector actions. -/
theorem lpOpNorm_le_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {A : Matrix m n 𝕜} {C : ℝ} (hC : 0 ≤ C) :
    lpOpNorm p A ≤ C ↔
      ∀ x : PiLp p (fun _ : n ↦ 𝕜), ‖WithLp.toLp p (A *ᵥ x.ofLp)‖ ≤ C * ‖x‖ := by
  rw [lpOpNorm_def]
  exact ContinuousLinearMap.opNorm_le_iff hC

end LpOpNorm

section LpOpNormSquare
variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The induced `ℓ_p` matrix operator norm of `diagonal w` equals the supremum norm `‖w‖`. -/
@[simp, grind =] theorem lpOpNorm_diagonal (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : n → 𝕜) :
    lpOpNorm p (diagonal w : Matrix n n 𝕜) = ‖w‖ := by
  refine le_antisymm ?_ ?_
  · refine (lpOpNorm_le_iff (norm_nonneg w)).mpr fun x ↦ ?_
    rcases p.dichotomy with rfl | hp
    · rcases isEmpty_or_nonempty n with _ | _
      · simp [PiLp.norm_eq_ciSup]
      · rw [PiLp.norm_eq_ciSup]
        refine ciSup_le fun i ↦ ?_
        simp only [mulVec_diagonal, norm_mul]
        exact mul_le_mul (norm_le_pi_norm w i) (PiLp.norm_apply_le x i)
          (norm_nonneg _) (norm_nonneg _)
    · have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp
      rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
      have hsum :
          ∑ i : n, ‖(WithLp.toLp p (diagonal w *ᵥ x.ofLp)) i‖ ^ p.toReal ≤
            ‖w‖ ^ p.toReal * ∑ i : n, ‖x i‖ ^ p.toReal := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [mulVec_diagonal, norm_mul]
        rw [← Real.mul_rpow (norm_nonneg w) (norm_nonneg (x i))]
        exact Real.rpow_le_rpow (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (norm_le_pi_norm w i) (norm_nonneg _)) hp_pos.le
      calc
        (∑ i : n, ‖(WithLp.toLp p (diagonal w *ᵥ x.ofLp)) i‖ ^ p.toReal) ^ (1 / p.toReal)
            ≤ (‖w‖ ^ p.toReal * ∑ i : n, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hsum (one_div_nonneg.mpr hp_pos.le)
        _ = (‖w‖ ^ p.toReal) ^ (1 / p.toReal) *
              (∑ i : n, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal) :=
          Real.mul_rpow (Real.rpow_nonneg (norm_nonneg w) _)
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        _ = ‖w‖ * (∑ i : n, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← Real.rpow_mul (norm_nonneg w), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  · refine (pi_norm_le_iff_of_nonneg (lpOpNorm_nonneg p (diagonal w))).mpr fun i ↦ ?_
    have hact := norm_toLp_mulVec_le_lpOpNorm p (diagonal w) (PiLp.single p i (1 : 𝕜))
    have hdiag :
        WithLp.toLp p (diagonal w *ᵥ (PiLp.single p i (1 : 𝕜)).ofLp) =
          PiLp.single p i (w i) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rw [hdiag, PiLp.norm_single, PiLp.norm_single, norm_one, mul_one] at hact
    exact hact

end LpOpNormSquare

/-! ### Bridges to `L2Operator` and `Matrix.Norms.Operator` -/

section OpNormBridges

section L2Bridge
variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- At `p = 2` over `[RCLike 𝕜]`, `Matrix.lpOpNorm 2 A` agrees with the `L2Operator` norm. -/
theorem lpOpNorm_two_eq_l2OpNorm_rclike (A : Matrix m n 𝕜) :
    lpOpNorm 2 A = (open scoped Matrix.Norms.L2Operator in ‖A‖) := by
  open scoped Matrix.Norms.L2Operator in
  rw [lpOpNorm_def, toPiLpCLM_def, Matrix.l2_opNorm_def]
  rfl

end L2Bridge

section LinftyBridge
variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- At `p = ∞` over `[RCLike 𝕜]`, `Matrix.lpOpNorm ⊤ A` agrees with the `Matrix.Norms.Operator`
(`ℓ_∞`) norm. -/
theorem lpOpNorm_top_eq_linftyOpNorm_rclike (A : Matrix m n 𝕜) :
    lpOpNorm ⊤ A = (open scoped Matrix.Norms.Operator in ‖A‖) := by
  open scoped Matrix.Norms.Operator in
  rw [lpOpNorm_def, toPiLpCLM_def, Matrix.linfty_opNorm_eq_opNorm]
  let T : PiLp ⊤ (fun _ : n ↦ 𝕜) →L[𝕜] PiLp ⊤ (fun _ : m ↦ 𝕜) :=
    LinearMap.toContinuousLinearMap (A.toLpLin ⊤ ⊤)
  let S : (n → 𝕜) →L[𝕜] (m → 𝕜) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  let en : PiLp ⊤ (fun _ : n ↦ 𝕜) ≃ₗᵢ[𝕜] (n → 𝕜) := PiLp.equivₗᵢ (fun _ : n ↦ 𝕜)
  let em : PiLp ⊤ (fun _ : m ↦ 𝕜) ≃ₗᵢ[𝕜] (m → 𝕜) := PiLp.equivₗᵢ (fun _ : m ↦ 𝕜)
  have hcomm : ∀ x : PiLp ⊤ (fun _ : n ↦ 𝕜), em (T x) = S (en x) := fun _ ↦ rfl
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg S) fun x ↦ ?_
    calc
      ‖T x‖ = ‖em (T x)‖ := (em.norm_map (T x)).symm
      _ = ‖S (en x)‖ := by rw [hcomm]
      _ ≤ ‖S‖ * ‖en x‖ := S.le_opNorm (en x)
      _ = ‖S‖ * ‖x‖ := by rw [en.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound S (norm_nonneg T) fun y ↦ ?_
    calc
      ‖S y‖ = ‖S (en (en.symm y))‖ := by rw [en.apply_symm_apply]
      _ = ‖em (T (en.symm y))‖ := by rw [← hcomm]
      _ = ‖T (en.symm y)‖ := em.norm_map _
      _ ≤ ‖T‖ * ‖en.symm y‖ := T.le_opNorm _
      _ = ‖T‖ * ‖y‖ := by rw [en.symm.norm_map]

end LinftyBridge

end OpNormBridges

/-! ### Induced `ℓ_p` condition number -/

section LpCondNumber
variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The induced `ℓ_p` matrix condition number `lpOpNorm p A * lpOpNorm p A⁻¹`. -/
noncomputable def lpCondNumber (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix n n 𝕜) : ℝ :=
  lpOpNorm p A * lpOpNorm p A⁻¹

/-- Definitional expansion of `Matrix.lpCondNumber`. -/
theorem lpCondNumber_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix n n 𝕜) :
    lpCondNumber p A = lpOpNorm p A * lpOpNorm p A⁻¹ := by rfl

/-- The induced `ℓ_p` condition number is nonnegative. -/
theorem lpCondNumber_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix n n 𝕜) :
    0 ≤ lpCondNumber p A :=
  mul_nonneg (lpOpNorm_nonneg p A) (lpOpNorm_nonneg p A⁻¹)

/-- The induced `ℓ_p` condition number of the zero matrix is `0`. -/
@[simp, grind =] theorem lpCondNumber_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lpCondNumber p (0 : Matrix n n 𝕜) = 0 := by
  simp [lpCondNumber_def]

/-- Every singular matrix (`A.det = 0`) has `lpCondNumber p A = 0`. -/
theorem lpCondNumber_eq_zero_of_det_eq_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] {A : Matrix n n 𝕜}
    (hA : A.det = 0) : lpCondNumber p A = 0 := by
  rw [lpCondNumber_def, nonsing_inv_apply_not_isUnit A (by simp [hA]), lpOpNorm_zero, mul_zero]

/-- Inversion preserves `Matrix.lpCondNumber` unconditionally. -/
@[simp, grind =] theorem lpCondNumber_inv (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix n n 𝕜) :
    lpCondNumber p A⁻¹ = lpCondNumber p A := by
  by_cases hA : IsUnit A
  · rw [lpCondNumber_def, lpCondNumber_def,
      Matrix.inv_eq_right_inv (nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA)), mul_comm]
  · have hnotA : ¬ IsUnit A.det := mt A.isUnit_iff_isUnit_det.mpr hA
    have hdet0 : A.det = 0 := by
      by_contra hne
      exact hnotA (Ne.isUnit hne)
    rw [nonsing_inv_apply_not_isUnit A hnotA, lpCondNumber_zero,
      lpCondNumber_eq_zero_of_det_eq_zero p hdet0]

/-- Scaling by any nonzero scalar `c : 𝕜` preserves `Matrix.lpCondNumber`. -/
theorem lpCondNumber_smul_of_ne_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix n n 𝕜) {c : 𝕜}
    (hc : c ≠ 0) : lpCondNumber p (c • A) = lpCondNumber p A := by
  have hinv : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
    by_cases hA : IsUnit A
    · exact Matrix.inv_eq_right_inv (by
        rw [smul_mul_smul_comm, mul_inv_cancel₀ hc,
          mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA), one_smul])
    · have hnotA : ¬ IsUnit A.det := mt A.isUnit_iff_isUnit_det.mpr hA
      have hdet0 : A.det = 0 := by
        by_contra hne
        exact hnotA (Ne.isUnit hne)
      have hnotcA : ¬ IsUnit (c • A).det := by
        rw [det_smul, hdet0, mul_zero]
        exact not_isUnit_zero
      rw [nonsing_inv_apply_not_isUnit A hnotA, nonsing_inv_apply_not_isUnit (c • A) hnotcA,
        smul_zero]
  rw [lpCondNumber_def, lpCondNumber_def, hinv, lpOpNorm_smul, lpOpNorm_smul, norm_inv]
  calc
    ‖c‖ * lpOpNorm p A * (‖c‖⁻¹ * lpOpNorm p A⁻¹) =
        (‖c‖ * ‖c‖⁻¹) * (lpOpNorm p A * lpOpNorm p A⁻¹) := by ring
    _ = lpOpNorm p A * lpOpNorm p A⁻¹ := by
      rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul]

/-- Submultiplicativity of `Matrix.lpCondNumber` under matrix multiplication. -/
theorem lpCondNumber_mul_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (A B : Matrix n n 𝕜) :
    lpCondNumber p (A * B) ≤ lpCondNumber p A * lpCondNumber p B := by
  rw [lpCondNumber_def, lpCondNumber_def, lpCondNumber_def, Matrix.mul_inv_rev]
  calc
    lpOpNorm p (A * B) * lpOpNorm p (B⁻¹ * A⁻¹)
        ≤ (lpOpNorm p A * lpOpNorm p B) * (lpOpNorm p B⁻¹ * lpOpNorm p A⁻¹) :=
      mul_le_mul (lpOpNorm_mul_le p A B) (lpOpNorm_mul_le p B⁻¹ A⁻¹)
        (lpOpNorm_nonneg p _) (mul_nonneg (lpOpNorm_nonneg p _) (lpOpNorm_nonneg p _))
    _ = lpOpNorm p A * lpOpNorm p A⁻¹ * (lpOpNorm p B * lpOpNorm p B⁻¹) := by ring

/-- On `[Nonempty n]`, the identity matrix has `lpCondNumber p 1 = 1`. -/
@[simp, grind =] theorem lpCondNumber_one (p : ℝ≥0∞) [Fact (1 ≤ p)] [Nonempty n] :
    lpCondNumber p (1 : Matrix n n 𝕜) = 1 := by
  rw [lpCondNumber_def, inv_one, lpOpNorm_one, mul_one]

/-- On a nonempty index type, every nonsingular matrix satisfies `1 ≤ lpCondNumber p A`. -/
theorem one_le_lpCondNumber (p : ℝ≥0∞) [Fact (1 ≤ p)] [Nonempty n] {A : Matrix n n 𝕜}
    (hA : IsUnit A) : 1 ≤ lpCondNumber p A := by
  calc
    (1 : ℝ) = lpOpNorm p (1 : Matrix n n 𝕜) := (lpOpNorm_one p).symm
    _ = lpOpNorm p (A * A⁻¹) := by rw [mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)]
    _ ≤ lpOpNorm p A * lpOpNorm p A⁻¹ := lpOpNorm_mul_le p A A⁻¹

end LpCondNumber

section LpCondBridges

section L2CondBridge
variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- At `p = 2` over `[RCLike 𝕜]`, `Matrix.lpCondNumber 2 A` agrees with `A.l2CondNumber`. -/
theorem lpCondNumber_two_eq_l2CondNumber (A : Matrix n n 𝕜) :
    lpCondNumber 2 A = A.l2CondNumber := by
  rw [lpCondNumber_def, l2CondNumber_def, lpOpNorm_two_eq_l2OpNorm_rclike,
    lpOpNorm_two_eq_l2OpNorm_rclike]

end L2CondBridge

section LinftyCondBridge
variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- At `p = ∞` over `[RCLike 𝕜]`, `Matrix.lpCondNumber ⊤ A` agrees with `A.linftyCondNumber`. -/
theorem lpCondNumber_top_eq_linftyCondNumber (A : Matrix n n 𝕜) :
    lpCondNumber ⊤ A = A.linftyCondNumber := by
  rw [lpCondNumber_def, linftyCondNumber_def, lpOpNorm_top_eq_linftyOpNorm_rclike,
    lpOpNorm_top_eq_linftyOpNorm_rclike]

end LinftyCondBridge

end LpCondBridges

/-! ### Banach perturbation stability and `ℓ_p` Bauer–Fike theorem -/

section AlgebraicLpHelpers

private lemma isUnit_add_and_inv_eq_sub_lp {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K]
    {A E : Matrix n n K} (hA : IsUnit A) (hu1 : IsUnit (1 - -(A⁻¹ * E))) :
    IsUnit (A + E) ∧ (A + E)⁻¹ = A⁻¹ - A⁻¹ * E * (A + E)⁻¹ := by
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hfac : A * (1 - -(A⁻¹ * E)) = A + E := by
    rw [sub_neg_eq_add, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
      mul_nonsing_inv A hdetA, Matrix.one_mul]
  have hunit : IsUnit (A + E) := hfac ▸ hA.mul hu1
  have hdetAE : IsUnit (A + E).det := (A + E).isUnit_iff_isUnit_det.mp hunit
  have h1 : A⁻¹ * (A + E) * (A + E)⁻¹ = A⁻¹ := by
    rw [Matrix.mul_assoc, mul_nonsing_inv (A + E) hdetAE, Matrix.mul_one]
  have h2 : A⁻¹ * (A + E) * (A + E)⁻¹ = (A + E)⁻¹ + A⁻¹ * E * (A + E)⁻¹ := by
    rw [Matrix.mul_add, nonsing_inv_mul A hdetA, Matrix.add_mul, Matrix.one_mul]
  exact ⟨hunit, eq_sub_of_add_eq (h2.symm.trans h1)⟩

private lemma not_isUnit_one_sub_diagonal_inv_mul_lp {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] {A V E : Matrix n n K} {d : n → K} (hV : IsUnit V) (hA : A = V * diagonal d * V⁻¹)
    {x : n → K} {μ : K} (hEx : (A + E) *ᵥ x = μ • x) (hx : x ≠ 0)
    (hne : ∀ i : n, μ - d i ≠ 0) :
    ¬ IsUnit (1 - diagonal (fun i ↦ (μ - d i)⁻¹) * (V⁻¹ * E * V)) := by
  let D : Matrix n n K := diagonal fun i ↦ μ - d i
  let Dinv : Matrix n n K := diagonal fun i ↦ (μ - d i)⁻¹
  have hDinvD : Dinv * D = 1 := by
    rw [diagonal_mul_diagonal, show (fun i : n ↦ (μ - d i)⁻¹ * (μ - d i)) = 1 from
      funext fun i ↦ inv_mul_cancel₀ (hne i)]
    rfl
  have hdetV : IsUnit V.det := V.isUnit_iff_isUnit_det.mp hV
  let y : n → K := V⁻¹ *ᵥ x
  have hVy : V *ᵥ y = x := by rw [mulVec_mulVec, mul_nonsing_inv V hdetV, one_mulVec]
  have hy_ne : y ≠ 0 := fun hy0 ↦ hx (by rw [← hVy, hy0, mulVec_zero])
  have hDy : D *ᵥ y = (V⁻¹ * E * V) *ᵥ y := by
    have hsim : V⁻¹ * (A + E) * V = diagonal d + V⁻¹ * E * V := by
      rw [hA, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        nonsing_inv_mul V hdetV, Matrix.one_mul, Matrix.mul_assoc _ V⁻¹ V,
        nonsing_inv_mul V hdetV, Matrix.mul_one]
    have hμy : μ • y = (diagonal d + V⁻¹ * E * V) *ᵥ y := by
      calc
        μ • y = V⁻¹ *ᵥ ((A + E) *ᵥ (V *ᵥ y)) := by rw [hVy, hEx, mulVec_smul]
        _ = (diagonal d + V⁻¹ * E * V) *ᵥ y := by rw [mulVec_mulVec, mulVec_mulVec, hsim]
    ext i
    have hi := congr_fun hμy i
    simp only [D, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, add_mulVec, Pi.add_apply] at hi ⊢
    linear_combination hi
  have hker : (1 - Dinv * (V⁻¹ * E * V)) *ᵥ y = 0 := by
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, ← hDy, mulVec_mulVec, hDinvD, one_mulVec,
      sub_self]
  exact fun hu ↦ hy_ne (mulVec_injective_iff_isUnit.mpr hu (hker.trans (mulVec_zero _).symm))

end AlgebraicLpHelpers

section BanachAndBauerFike
variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

private noncomputable def toLpCLMAlgEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Matrix n n 𝕜 ≃ₐ[𝕜]
      (PiLp p (fun _ : n ↦ 𝕜) →L[𝕜] PiLp p (fun _ : n ↦ 𝕜)) :=
  (Matrix.toLpLinAlgEquiv p).trans (Module.End.toContinuousLinearMap (PiLp p (fun _ : n ↦ 𝕜)))

private lemma coe_toLpCLMAlgEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix n n 𝕜) :
    toLpCLMAlgEquiv p A = toPiLpCLM p A :=
  ContinuousLinearMap.ext fun _ ↦ rfl

private lemma norm_toLpCLMAlgEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix n n 𝕜) :
    ‖toLpCLMAlgEquiv p A‖ = lpOpNorm p A := by
  rw [coe_toLpCLMAlgEquiv, lpOpNorm_def]

/-- **Banach perturbation stability (`ℓ_p` operator norm)**: if `IsUnit A` and
`lpOpNorm p A⁻¹ * lpOpNorm p E < 1`, then `IsUnit (A + E)` and
`lpOpNorm p (A + E)⁻¹ ≤ lpOpNorm p A⁻¹ / (1 - lpOpNorm p A⁻¹ * lpOpNorm p E)`. -/
theorem isUnit_add_and_lpOpNorm_inv_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {A E : Matrix n n 𝕜}
    (hA : IsUnit A) (hAE : lpOpNorm p A⁻¹ * lpOpNorm p E < 1) :
    IsUnit (A + E) ∧
      lpOpNorm p (A + E)⁻¹ ≤ lpOpNorm p A⁻¹ / (1 - lpOpNorm p A⁻¹ * lpOpNorm p E) := by
  have hnorm : ‖(toLpCLMAlgEquiv p (-(A⁻¹ * E)) :
      PiLp p (fun _ : n ↦ 𝕜) →L[𝕜] PiLp p (fun _ : n ↦ 𝕜))‖ < 1 := by
    rw [norm_toLpCLMAlgEquiv, lpOpNorm_neg]
    exact (lpOpNorm_mul_le p A⁻¹ E).trans_lt hAE
  have hu_clm : IsUnit (toLpCLMAlgEquiv p (1 - -(A⁻¹ * E))) := by
    rw [map_sub, map_one]
    exact _root_.isUnit_one_sub_of_norm_lt_one hnorm
  have hu_mat : IsUnit (1 - -(A⁻¹ * E)) :=
    (MulEquiv.isUnit_map (toLpCLMAlgEquiv (n := n) (𝕜 := 𝕜) p)).mp hu_clm
  obtain ⟨hunit, hid⟩ := isUnit_add_and_inv_eq_sub_lp hA hu_mat
  refine ⟨hunit, (le_div_iff₀ (sub_pos.mpr hAE)).mpr ?_⟩
  have hsub := lpOpNorm_sub_le p A⁻¹ (A⁻¹ * E * (A + E)⁻¹)
  rw [← hid] at hsub
  have hmul1 := lpOpNorm_mul_le p (A⁻¹ * E) (A + E)⁻¹
  have hmul2 := lpOpNorm_mul_le p A⁻¹ E
  nlinarith [lpOpNorm_nonneg p (A + E)⁻¹]

/-- **General `ℓ_p` Bauer–Fike eigenvalue perturbation theorem (`mulVec` form)**: if `IsUnit V`,
`A = V * diagonal d * V⁻¹`, and `(A + E) *ᵥ x = μ • x` (`x ≠ 0`), then there exists `i : n` such
that `‖μ - d i‖ ≤ lpCondNumber p V * lpOpNorm p E`. -/
theorem exists_norm_sub_le_lpCondNumber_mul_of_mulVec_eq_smul (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {A V E : Matrix n n 𝕜} {d : n → 𝕜} (hV : IsUnit V) (hA : A = V * diagonal d * V⁻¹)
    {x : n → 𝕜} {μ : 𝕜} (hEx : (A + E) *ᵥ x = μ • x) (hx : x ≠ 0) :
    ∃ i : n, ‖μ - d i‖ ≤ lpCondNumber p V * lpOpNorm p E := by
  obtain ⟨i₀, -⟩ := Function.ne_iff.mp hx
  let : Nonempty n := ⟨i₀⟩
  by_cases hmem : ∃ i : n, μ = d i
  · obtain ⟨i, rfl⟩ := hmem
    exact ⟨i, by
      rw [sub_self, norm_zero]
      exact mul_nonneg (lpCondNumber_nonneg p V) (lpOpNorm_nonneg p E)⟩
  push Not at hmem
  have hne : ∀ i : n, μ - d i ≠ 0 := fun i ↦ sub_ne_zero.mpr (hmem i)
  let w : n → 𝕜 := fun i ↦ (μ - d i)⁻¹
  have hnot := not_isUnit_one_sub_diagonal_inv_mul_lp hV hA hEx hx hne
  have h1le : 1 ≤ lpOpNorm p (diagonal w * (V⁻¹ * E * V)) := by
    by_contra! hlt
    have hlt' : ‖(toLpCLMAlgEquiv p (diagonal w * (V⁻¹ * E * V)) :
        PiLp p (fun _ : n ↦ 𝕜) →L[𝕜] PiLp p (fun _ : n ↦ 𝕜))‖ < 1 := by
      rwa [norm_toLpCLMAlgEquiv]
    have hu_clm : IsUnit (toLpCLMAlgEquiv p (1 - diagonal w * (V⁻¹ * E * V))) := by
      rw [map_sub, map_one]
      exact _root_.isUnit_one_sub_of_norm_lt_one hlt'
    exact hnot ((MulEquiv.isUnit_map (toLpCLMAlgEquiv (n := n) (𝕜 := 𝕜) p)).mp hu_clm)
  have hprod : 1 ≤ ‖w‖ * (lpCondNumber p V * lpOpNorm p E) := by
    calc
      1 ≤ lpOpNorm p (diagonal w * (V⁻¹ * E * V)) := h1le
      _ ≤ lpOpNorm p (diagonal w) * lpOpNorm p (V⁻¹ * E * V) := lpOpNorm_mul_le p _ _
      _ ≤ lpOpNorm p (diagonal w) * (lpOpNorm p (V⁻¹ * E) * lpOpNorm p V) :=
        mul_le_mul_of_nonneg_left (lpOpNorm_mul_le p _ _) (lpOpNorm_nonneg p _)
      _ ≤ lpOpNorm p (diagonal w) * (lpOpNorm p V⁻¹ * lpOpNorm p E * lpOpNorm p V) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (lpOpNorm_mul_le p _ _) (lpOpNorm_nonneg p _))
          (lpOpNorm_nonneg p _)
      _ = ‖w‖ * (lpCondNumber p V * lpOpNorm p E) := by
        rw [lpOpNorm_diagonal, lpCondNumber_def]
        ring
  obtain ⟨⟨i, hi⟩, -⟩ := IsGreatest.pi_norm w
  dsimp only [w] at hi
  rw [← hi, norm_inv] at hprod
  exact ⟨i, (one_le_inv_mul₀ (norm_pos_iff.mpr (hne i))).mp hprod⟩

/-- **General `ℓ_p` Bauer–Fike eigenvalue perturbation theorem (`HasEigenvalue` form)**: if
`IsUnit V` and `A = V * diagonal d * V⁻¹`, every eigenvalue `μ` of `Matrix.toLin' (A + E)`
satisfies `‖μ - d i‖ ≤ lpCondNumber p V * lpOpNorm p E` for some `i : n`. -/
theorem exists_norm_sub_le_lpCondNumber_mul_of_hasEigenvalue (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {A V E : Matrix n n 𝕜} {d : n → 𝕜} (hV : IsUnit V) (hA : A = V * diagonal d * V⁻¹) {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A + E)) μ) :
    ∃ i : n, ‖μ - d i‖ ≤ lpCondNumber p V * lpOpNorm p E :=
  let ⟨_, hx_eig, hx_ne⟩ := hμ.exists_hasEigenvector
  exists_norm_sub_le_lpCondNumber_mul_of_mulVec_eq_smul p hV hA
    (Module.End.mem_eigenspace_iff.mp hx_eig) hx_ne

/-- **Well-conditioned `ℓ_p` Bauer–Fike corollary (`mulVec` form)**: if `IsUnit V`,
`lpCondNumber p V = 1`, `A = V * diagonal d * V⁻¹`, and `(A + E) *ᵥ x = μ • x` (`x ≠ 0`), then
there exists `i : n` such that `‖μ - d i‖ ≤ lpOpNorm p E`. -/
theorem exists_norm_sub_le_lpOpNorm_of_lpCondNumber_eq_one {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {A V E : Matrix n n 𝕜} {d : n → 𝕜} (hV : IsUnit V) (hV1 : lpCondNumber p V = 1)
    (hA : A = V * diagonal d * V⁻¹) {x : n → 𝕜} {μ : 𝕜} (hEx : (A + E) *ᵥ x = μ • x)
    (hx : x ≠ 0) : ∃ i : n, ‖μ - d i‖ ≤ lpOpNorm p E := by
  obtain ⟨i, hi⟩ := exists_norm_sub_le_lpCondNumber_mul_of_mulVec_eq_smul p hV hA hEx hx
  rw [hV1, one_mul] at hi
  exact ⟨i, hi⟩

/-- **Well-conditioned `ℓ_p` Bauer–Fike corollary (`HasEigenvalue` form)**: if `IsUnit V`,
`lpCondNumber p V = 1`, and `A = V * diagonal d * V⁻¹`, every eigenvalue `μ` of
`Matrix.toLin' (A + E)` satisfies `‖μ - d i‖ ≤ lpOpNorm p E` for some `i : n`. -/
theorem exists_norm_sub_le_lpOpNorm_of_lpCondNumber_eq_one_of_hasEigenvalue {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {A V E : Matrix n n 𝕜} {d : n → 𝕜} (hV : IsUnit V)
    (hV1 : lpCondNumber p V = 1) (hA : A = V * diagonal d * V⁻¹) {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A + E)) μ) :
    ∃ i : n, ‖μ - d i‖ ≤ lpOpNorm p E :=
  let ⟨_, hx_eig, hx_ne⟩ := hμ.exists_hasEigenvector
  exists_norm_sub_le_lpOpNorm_of_lpCondNumber_eq_one hV hV1 hA
    (Module.End.mem_eigenspace_iff.mp hx_eig) hx_ne

end BanachAndBauerFike

/-! ### Base-case and sharpness `2 × 2` witnesses -/

section LpWitnesses

/-- **Diagonal `ℓ_p` operator norm witness**: for all `1 ≤ p ≤ ∞`,
`lpOpNorm p (diagonal ![(3 : ℝ), -2]) = 3`. -/
theorem lpOpNorm_diag_fin_two_witness (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lpOpNorm p (diagonal ![(3 : ℝ), -2]) = 3 := by
  rw [lpOpNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
  · fin_cases i <;> norm_num
  · have h0 := norm_le_pi_norm ![(3 : ℝ), -2] 0
    simpa only [Matrix.cons_val_zero, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      using h0

private lemma lpOpNorm_lower_offDiag_twoByTwo (p : ℝ≥0∞) [Fact (1 ≤ p)] {c : ℝ} (hc : 0 ≤ c) :
    lpOpNorm p (Matrix.of ![![(0 : ℝ), 0], ![-c, 0]]) = c := by
  set E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![-c, 0]]
  have hact : ∀ x : PiLp p (fun _ : Fin 2 ↦ ℝ),
      WithLp.toLp p (E *ᵥ x.ofLp) = PiLp.single p 1 (-c * x 0) := by
    intro x
    ext i
    fin_cases i <;> simp [E, mulVec, dotProduct, Fin.sum_univ_two]
  refine le_antisymm ?_ ?_
  · refine (lpOpNorm_le_iff hc).mpr fun x ↦ ?_
    rw [hact x, PiLp.norm_single, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0) hc
  · have hsingle := norm_toLp_mulVec_le_lpOpNorm p E (PiLp.single p (0 : Fin 2) (1 : ℝ))
    rw [hact, PiLp.single_eq_same, PiLp.norm_single, PiLp.norm_single, norm_one, mul_one,
      mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg hc] at hsingle
    exact hsingle

/-- **General `ℓ_p` Bauer–Fike condition-amplification witness**: for all `1 ≤ p ≤ ∞`, `1 ≤ t`,
and `0 < ε ≤ 1 / (2 * t)`, the shear similarity `V_t = Matrix.of ![![1, -t], ![0, 1]]` and
`d = ![1, -1]` yield `A_t = V_t * diagonal d * V_t⁻¹ = Matrix.of ![![1, 2 * t], ![0, -1]]` and
perturbation `E = Matrix.of ![![0, 0], ![-ε, 0]]` satisfying `lpOpNorm p E = ε`, while `A_t + E`
has eigenvalue `μ = Real.sqrt (1 - 2 * t * ε)` with `t * lpOpNorm p E ≤ |μ - d i|` for every
`i : Fin 2` and `|μ - d i| ≤ lpCondNumber p V_t * lpOpNorm p E` for some `i : Fin 2`. -/
theorem bauerFike_lp_cond_amplification_twoByTwo {p : ℝ≥0∞} [Fact (1 ≤ p)] {t ε : ℝ}
    (ht : 1 ≤ t) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / (2 * t)) :
    let V_t : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -t], ![0, 1]]
    let d : Fin 2 → ℝ := ![(1 : ℝ), -1]
    let A_t : Matrix (Fin 2) (Fin 2) ℝ := V_t * diagonal d * V_t⁻¹
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![-ε, 0]]
    let μ : ℝ := Real.sqrt (1 - 2 * t * ε)
    IsUnit V_t ∧ A_t = Matrix.of ![![1, 2 * t], ![0, -1]] ∧ lpOpNorm p E = ε ∧
      (∃ x : Fin 2 → ℝ, x ≠ 0 ∧ (A_t + E) *ᵥ x = μ • x) ∧
      (∀ i : Fin 2, t * lpOpNorm p E ≤ |μ - d i|) ∧
      (∃ i : Fin 2, |μ - d i| ≤ lpCondNumber p V_t * lpOpNorm p E) := by
  dsimp only
  set V_t : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -t], ![0, 1]]
  set W_t : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), t], ![0, 1]]
  set d : Fin 2 → ℝ := ![(1 : ℝ), -1]
  set E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![-ε, 0]]
  set μ : ℝ := Real.sqrt (1 - 2 * t * ε)
  have hVW : V_t * W_t = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V_t, W_t, Matrix.mul_apply, Fin.sum_univ_two]
  have hV_unit : IsUnit V_t := V_t.isUnit_iff_isUnit_det.mpr (by rw [det_fin_two]; simp [V_t])
  have hAt : V_t * diagonal d * V_t⁻¹ = Matrix.of ![![(1 : ℝ), 2 * t], ![0, -1]] := by
    rw [Matrix.inv_eq_right_inv hVW]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [V_t, W_t, d, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two]
    · simp [V_t, W_t, d, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two]; ring
    · simp [V_t, W_t, d, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two]
    · simp [V_t, W_t, d, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two]
  have hE_norm : lpOpNorm p E = ε := lpOpNorm_lower_offDiag_twoByTwo p hε_pos.le
  have h2tε_le : 2 * t * ε ≤ 1 := by
    have h := (le_div_iff₀ (show (0 : ℝ) < 2 * t by linarith)).mp hε_le
    linarith
  have hμ_sq : μ ^ 2 = 1 - 2 * t * ε := Real.sq_sqrt (by linarith)
  have heig : ∃ x : Fin 2 → ℝ, x ≠ 0 ∧ (V_t * diagonal d * V_t⁻¹ + E) *ᵥ x = μ • x := by
    refine ⟨![2 * t, μ - 1], fun h0 ↦ ?_, ?_⟩
    · have h00 := congr_fun h0 0
      simp at h00
      linarith
    · rw [hAt]
      ext i
      fin_cases i
      · simp [E, mulVec, dotProduct, Fin.sum_univ_two]; ring
      · simp [E, mulVec, dotProduct, Fin.sum_univ_two]; linear_combination -hμ_sq
  have hamp : ∀ i : Fin 2, t * lpOpNorm p E ≤ |μ - d i| := by
    rw [hE_norm]
    have hμ_nonneg : 0 ≤ μ := Real.sqrt_nonneg _
    have hμ_ub : μ ≤ 1 - t * ε := by
      have h1 : 0 ≤ 1 - t * ε := by nlinarith
      nlinarith [hμ_sq, sq_nonneg (t * ε)]
    intro i
    fin_cases i
    · change t * ε ≤ |μ - 1|
      rw [abs_of_nonpos (by nlinarith)]
      linarith
    · change t * ε ≤ |μ - -1|
      rw [abs_of_nonneg (by linarith)]
      nlinarith
  obtain ⟨x, hx_ne, hEx⟩ := heig
  have hbf := exists_norm_sub_le_lpCondNumber_mul_of_mulVec_eq_smul p hV_unit rfl hEx hx_ne
  exact ⟨hV_unit, hAt, hE_norm, ⟨x, hx_ne, hEx⟩, hamp, hbf⟩

end LpWitnesses

end Matrix
