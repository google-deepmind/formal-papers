module

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.Analysis.Matrix.NumericalRange
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection

/-!
# Reduced Digraph Out-Laplacians, Strict Accretivity, and Hurwitz Stability

Spectral dissipativity, strict accretivity, and Hurwitz stability of out-Laplacians of weighted
directed graphs restricted to the disagreement orthogonal complement via an orthonormal disagreement
basis `R : Matrix ι κ ℝ`:

1. **Reduced out-Laplacian matrix & Kronecker identities**: `Matrix.reducedOutLaplacian`,
   `Matrix.reducedOutLaplacian_symm_part`, and consensus annihilation / zero-sum preservation for
   `Matrix.kronIdMap A.outLaplacian`.
2. **Strict accretivity implies Hurwitz stability of `-M`**:
   `Matrix.IsStrictlyAccretive.isHurwitzStable_neg`.
3. **Rayleigh dissipativity, strict accretivity, and Hurwitz stability of reduced Laplacians**:
   `Matrix.inner_kronIdMap_reducedOutLaplacian_ge`,
   `Matrix.inner_kronIdMap_neg_reducedOutLaplacian_le`,
   `Matrix.isStrictlyAccretive_reducedOutLaplacian`, `Matrix.isDissipative_neg_reducedOutLaplacian`,
   and `Matrix.isHurwitzStable_neg_reducedOutLaplacian`.
4. **Concrete `Fin 3` witnesses (active and sharpness)**:
   `Matrix.directedCycle3_reducedOutLaplacian_stable`,
   `Matrix.disconnected_balanced_not_isHurwitzStable_fin_three`,
   `Matrix.unbalancedCycle3_not_isDissipative_fin_three`,
   `Matrix.unbalancedCycle3_reducedOutLaplacian_isDissipative_fin_three`, and
   `Matrix.exists_unbalanced_reducedOutLaplacian_not_isDissipative_fin_three`.

## Main declarations

- `Matrix.reducedOutLaplacian`, `Matrix.reducedOutLaplacian_def`,
  `Matrix.reducedOutLaplacian_apply`, `Matrix.reducedOutLaplacian_symm_part`
- `Matrix.kronIdMap_outLaplacian_replicate`, `Matrix.kronIdMap_outLaplacian_consensusEmbed`,
  `Matrix.sum_kronIdMap_outLaplacian_eq_zero`, `Matrix.consensusCoord_kronIdMap_outLaplacian`
- `Matrix.IsStrictlyAccretive.isHurwitzStable_neg`
- `Matrix.inner_kronIdMap_reducedOutLaplacian_ge`,
  `Matrix.inner_kronIdMap_neg_reducedOutLaplacian_le`,
  `Matrix.isStrictlyAccretive_reducedOutLaplacian`,
  `Matrix.isDissipative_neg_reducedOutLaplacian`, `Matrix.isHurwitzStable_neg_reducedOutLaplacian`
- `Matrix.directedCycle3_reducedOutLaplacian_stable`,
  `Matrix.disconnected_balanced_not_isHurwitzStable_fin_three`,
  `Matrix.unbalancedCycle3_not_isDissipative_fin_three`,
  `Matrix.unbalancedCycle3_reducedOutLaplacian_isDissipative_fin_three`,
  `Matrix.exists_unbalanced_reducedOutLaplacian_not_isDissipative_fin_three`

## References

* Guido Carnevale, Nicola Mimmo, Giuseppe Notarstefano, *Nonconvex Distributed Feedback
  Optimization for Aggregative Cooperative Robotics*, arXiv:2302.01892 (2023) (source licensed
  under CC BY 4.0).
-/

public section

namespace Matrix

open scoped InnerProductSpace

/-! ### Reduced out-Laplacian matrix and Kronecker identities -/

section ReducedOutLaplacian

variable {ι κ E : Type*} [Fintype ι] [DecidableEq ι]

/-- The reduced out-Laplacian `Rᵀ * A.outLaplacian * R` of a square weight matrix `A` along a
disagreement matrix `R : Matrix ι κ ℝ`. -/
@[expose] def reducedOutLaplacian (A : Matrix ι ι ℝ) (R : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  Rᵀ * A.outLaplacian * R

/-- Definitional unfolding of `Matrix.reducedOutLaplacian`. -/
theorem reducedOutLaplacian_def (A : Matrix ι ι ℝ) (R : Matrix ι κ ℝ) :
    A.reducedOutLaplacian R = Rᵀ * A.outLaplacian * R := rfl

/-- Entrywise evaluation of `Matrix.reducedOutLaplacian`. -/
@[simp, grind =] theorem reducedOutLaplacian_apply (A : Matrix ι ι ℝ) (R : Matrix ι κ ℝ)
    (j k : κ) :
    A.reducedOutLaplacian R j k = ∑ i, R i j * ∑ l, A i l * (R i k - R l k) := by
  rw [reducedOutLaplacian_def, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [transpose_apply, Matrix.mul_apply]
  change R i j * (A.outLaplacian *ᵥ fun l ↦ R l k) i = R i j * ∑ l, A i l * (R i k - R l k)
  rw [outLaplacian_mulVec_apply]

/-- The symmetric part `(2 : ℝ)⁻¹ • (M + Mᵀ)` of `M = A.reducedOutLaplacian R` coincides with the
reduced symmetric out-Laplacian `Rᵀ * A.symOutLaplacian * R`. -/
theorem reducedOutLaplacian_symm_part (A : Matrix ι ι ℝ) (R : Matrix ι κ ℝ) :
    (2 : ℝ)⁻¹ • (A.reducedOutLaplacian R + (A.reducedOutLaplacian R)ᵀ) =
      Rᵀ * A.symOutLaplacian * R := by
  rw [reducedOutLaplacian_def, symOutLaplacian_def]
  have htr : (Rᵀ * A.outLaplacian * R)ᵀ = Rᵀ * A.outLaplacianᵀ * R := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [htr, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]

section KroneckerIdentities

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any constant `PiLp 2` vector `(fun _ ↦ z)` lies in the kernel of `kronIdMap A.outLaplacian`. -/
theorem kronIdMap_outLaplacian_replicate (A : Matrix ι ι ℝ) (z : E) :
    kronIdMap A.outLaplacian (WithLp.toLp 2 fun _ : ι ↦ z) = 0 := by
  ext i
  have hrow : ∑ j, A.outLaplacian i j = 0 := by
    simpa [mulVec, dotProduct] using congrFun (outLaplacian_mulVec_const A (1 : ℝ)) i
  simp only [kronIdMap_apply, PiLp.zero_apply]
  rw [← Finset.sum_smul, hrow, zero_smul]

/-- The consensus embedding `consensusEmbed z` lies in the kernel of `kronIdMap A.outLaplacian`. -/
theorem kronIdMap_outLaplacian_consensusEmbed (A : Matrix ι ι ℝ) (z : E) :
    kronIdMap A.outLaplacian (consensusEmbed (ι := ι) z) = 0 := by
  have heq : consensusEmbed (ι := ι) z =
      WithLp.toLp 2 (fun _ : ι ↦ (Real.sqrt (Fintype.card ι))⁻¹ • z) := by
    ext i
    simp [consensusEmbed_apply, consensusUnitVec_apply]
  rw [heq]
  exact kronIdMap_outLaplacian_replicate A ((Real.sqrt (Fintype.card ι))⁻¹ • z)

/-- For a weight-balanced matrix `A`, the coordinates of `kronIdMap A.outLaplacian x` sum to `0`. -/
theorem sum_kronIdMap_outLaplacian_eq_zero {A : Matrix ι ι ℝ} (hbal : A.IsWeightBalanced)
    (x : PiLp 2 fun _ : ι ↦ E) : ∑ i : ι, kronIdMap A.outLaplacian x i = 0 := by
  have hcol : ∀ j : ι, ∑ i : ι, A.outLaplacian i j = 0 := fun j ↦ by
    have h0 := congrFun ((isWeightBalanced_iff_vecMul_one_outLaplacian A).mp hbal) j
    simpa [vecMul, dotProduct] using h0
  calc ∑ i : ι, kronIdMap A.outLaplacian x i
      = ∑ i : ι, ∑ j : ι, A.outLaplacian i j • x j := by simp [kronIdMap_apply]
    _ = ∑ j : ι, ∑ i : ι, A.outLaplacian i j • x j := Finset.sum_comm
    _ = ∑ j : ι, (∑ i : ι, A.outLaplacian i j) • x j := by
        simp_rw [← Finset.sum_smul]
    _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hcol j, zero_smul]

/-- For a weight-balanced matrix `A`, `kronIdMap A.outLaplacian x` has zero consensus coordinate. -/
theorem consensusCoord_kronIdMap_outLaplacian {A : Matrix ι ι ℝ} (hbal : A.IsWeightBalanced)
    (x : PiLp 2 fun _ : ι ↦ E) : consensusCoord (kronIdMap A.outLaplacian x) = 0 := by
  rw [consensusCoord_apply]
  simp only [consensusUnitVec_apply, ← Finset.smul_sum,
    sum_kronIdMap_outLaplacian_eq_zero hbal x, smul_zero]

end KroneckerIdentities

end ReducedOutLaplacian

/-! ### Strict accretivity and Hurwitz stability -/

section AccretiveHurwitz

/-- Any real square matrix `M` that is strictly accretive has Hurwitz-stable negation `-M`. -/
theorem IsStrictlyAccretive.isHurwitzStable_neg {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℝ} (hM : M.IsStrictlyAccretive) : (-M).IsHurwitzStable := by
  rw [isHurwitzStable_iff_forall_eigenvector]
  intro z w hw hMw
  let u : κ → ℝ := fun i ↦ (w i).re
  let v : κ → ℝ := fun i ↦ (w i).im
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    push Not at h
    apply hw
    ext i
    exact Complex.ext (by simpa [u] using congrFun h.1 i) (by simpa [v] using congrFun h.2 i)
  have hsplit : M *ᵥ u = (-z.re) • u + z.im • v ∧ M *ᵥ v = (-z.im) • u + (-z.re) • v := by
    have hMw' : (M.map (algebraMap ℝ ℂ)) *ᵥ w = (-z) • w := by
      have hneg : ((-M).map (algebraMap ℝ ℂ)) *ᵥ w = -((M.map (algebraMap ℝ ℂ)) *ᵥ w) := by
        rw [Matrix.map_neg _ (map_neg _), Matrix.neg_mulVec]
      rw [hneg, neg_eq_iff_eq_neg, ← neg_smul] at hMw
      exact hMw
    constructor <;> ext i
    · have hre := congrArg Complex.re (congrFun hMw' i)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
        Pi.smul_apply, smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.neg_re, Complex.neg_im, Pi.add_apply]
        at hre ⊢
      linarith
    · have him := congrArg Complex.im (congrFun hMw' i)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
        Pi.smul_apply, smul_eq_mul, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.neg_re, Complex.neg_im, Pi.add_apply]
        at him ⊢
      linarith
  have hquad : u ⬝ᵥ (M *ᵥ u) + v ⬝ᵥ (M *ᵥ v) = (-z.re) * (u ⬝ᵥ u + v ⬝ᵥ v) := by
    rw [hsplit.1, hsplit.2, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm v u]
    ring
  have hM_nn : ∀ x : κ → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
    simpa [RCLike.re_to_real, star_trivial] using isAccretive_iff_dotProduct.mp hM.isAccretive
  have hM_pos : ∀ x : κ → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x) := by
    simpa [RCLike.re_to_real, star_trivial] using isStrictlyAccretive_iff_dotProduct.mp hM
  have hnorm_nn : ∀ x : κ → ℝ, 0 ≤ x ⬝ᵥ x := fun x ↦
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  have hnorm_pos : ∀ x : κ → ℝ, x ≠ 0 → 0 < x ⬝ᵥ x := fun x hx ↦
    lt_of_le_of_ne' (hnorm_nn x) (mt dotProduct_self_eq_zero.mp hx)
  have hnum_pos : 0 < u ⬝ᵥ (M *ᵥ u) + v ⬝ᵥ (M *ᵥ v) := by
    rcases huv_ne with hu | hv
    · exact add_pos_of_pos_of_nonneg (hM_pos u hu) (hM_nn v)
    · exact add_pos_of_nonneg_of_pos (hM_nn u) (hM_pos v hv)
  have hden_pos : 0 < u ⬝ᵥ u + v ⬝ᵥ v := by
    rcases huv_ne with hu | hv
    · exact add_pos_of_pos_of_nonneg (hnorm_pos u hu) (hnorm_nn v)
    · exact add_pos_of_nonneg_of_pos (hnorm_nn u) (hnorm_pos v hv)
  have hneg_re : 0 < -z.re := by nlinarith
  linarith

end AccretiveHurwitz

/-! ### Spectral Rayleigh dissipativity, strict accretivity, and Hurwitz stability -/

section SpectralDissipationAndStability

variable {ι κ E : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private lemma kronIdMap_real_eq_toEuclideanLin (M : Matrix κ κ ℝ) (w : EuclideanSpace ℝ κ) :
    kronIdMap (E := ℝ) M w = M.toEuclideanLin w := by
  ext j
  simp [kronIdMap_apply, toLpLin_apply, mulVec, dotProduct]

private lemma isEmpty_of_disagreementBasis_small {R : Matrix ι κ ℝ} (hR : IsDisagreementBasis R)
    (hle : Fintype.card ι ≤ 1) : IsEmpty κ := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    have hc : (Fintype.card κ : ℝ) = 0 := by
      calc (Fintype.card κ : ℝ) = (Rᵀ * R).trace := by
            rw [hR.transpose_mul_self]; simp [trace]
        _ = (R * Rᵀ).trace := trace_mul_comm Rᵀ R
        _ = 0 := trace_eq_zero_of_isEmpty _
    exact Fintype.card_eq_zero_iff.mp (Nat.cast_eq_zero.mp hc)
  | inr _ =>
    exact Fintype.card_eq_zero_iff.mp (by rw [hR.card_eq_sub_one]; omega)

/-- Spectral Rayleigh lower bound for `kronIdMap (A.reducedOutLaplacian R)` on `PiLp 2`. -/
theorem inner_kronIdMap_reducedOutLaplacian_ge [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Matrix ι ι ℝ} (hnn : A.IsNonnegWeightMatrix) (hbal : A.IsWeightBalanced)
    (hconn : A.IsStronglyConnected) (hcard : 2 ≤ Fintype.card ι) {R : Matrix ι κ ℝ}
    (hR : IsDisagreementBasis R) (w : PiLp 2 fun _ : κ ↦ E) :
    secondSmallestEigenvalue (isHermitian_symOutLaplacian A) hcard * ‖w‖ ^ 2 ≤
      ⟪w, kronIdMap (A.reducedOutLaplacian R) w⟫_ℝ := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hpsd : A.symOutLaplacian.PosSemidef :=
    posSemidef_symOutLaplacian_of_isWeightBalanced (fun i j ↦ hnn.apply_nonneg i j) hbal
  have hker : ∀ x, A.symOutLaplacian *ᵥ x = 0 → ∀ i j, x i = x j := fun _ hx ↦
    (symOutLaplacian_mulVec_eq_zero_iff_forall_eq
      (fun i j ↦ hnn.apply_nonneg i j) hbal hconn).mp hx
  have hsand := (kronIdMap_rayleigh_sandwich (E := E) hpsd (symOutLaplacian_mulVec_const hbal 1)
    hker hcard hR w).1
  rwa [← reducedOutLaplacian_symm_part, inner_kronIdMap_symm_part] at hsand

/-- Spectral Rayleigh dissipation bound for `kronIdMap (-(A.reducedOutLaplacian R))` on `PiLp 2`. -/
theorem inner_kronIdMap_neg_reducedOutLaplacian_le [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Matrix ι ι ℝ} (hnn : A.IsNonnegWeightMatrix) (hbal : A.IsWeightBalanced)
    (hconn : A.IsStronglyConnected) (hcard : 2 ≤ Fintype.card ι) {R : Matrix ι κ ℝ}
    (hR : IsDisagreementBasis R) (w : PiLp 2 fun _ : κ ↦ E) :
    ⟪w, kronIdMap (-(A.reducedOutLaplacian R)) w⟫_ℝ ≤
      -secondSmallestEigenvalue (isHermitian_symOutLaplacian A) hcard * ‖w‖ ^ 2 := by
  rw [kronIdMap_neg, LinearMap.neg_apply, inner_neg_right, neg_mul]
  exact neg_le_neg (inner_kronIdMap_reducedOutLaplacian_ge hnn hbal hconn hcard hR w)

/-- For any nonnegative, weight-balanced, strongly connected weight matrix `A` and any orthonormal
disagreement basis `R`, the reduced out-Laplacian `A.reducedOutLaplacian R` is strictly
accretive. -/
theorem isStrictlyAccretive_reducedOutLaplacian {A : Matrix ι ι ℝ} (hnn : A.IsNonnegWeightMatrix)
    (hbal : A.IsWeightBalanced) (hconn : A.IsStronglyConnected) {R : Matrix ι κ ℝ}
    (hR : IsDisagreementBasis R) : (A.reducedOutLaplacian R).IsStrictlyAccretive := by
  rw [isStrictlyAccretive_iff]
  intro w hw
  by_cases hcard : 2 ≤ Fintype.card ι
  · have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have hpsd : A.symOutLaplacian.PosSemidef :=
      posSemidef_symOutLaplacian_of_isWeightBalanced (fun i j ↦ hnn.apply_nonneg i j) hbal
    have hker : ∀ x, A.symOutLaplacian *ᵥ x = 0 → ∀ i j, x i = x j := fun _ hx ↦
      (symOutLaplacian_mulVec_eq_zero_iff_forall_eq
        (fun i j ↦ hnn.apply_nonneg i j) hbal hconn).mp hx
    have hlam : 0 < secondSmallestEigenvalue (isHermitian_symOutLaplacian A) hcard :=
      secondSmallestEigenvalue_pos hpsd (symOutLaplacian_mulVec_const hbal 1) hker hcard
    have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
    have hge := inner_kronIdMap_reducedOutLaplacian_ge hnn hbal hconn hcard hR w
    rw [kronIdMap_real_eq_toEuclideanLin] at hge
    rw [RCLike.re_to_real]
    exact (mul_pos hlam hw_pos).trans_le hge
  · have hempty : IsEmpty κ := isEmpty_of_disagreementBasis_small hR (by omega)
    exact absurd (Subsingleton.elim w 0) hw

/-- For any nonnegative, weight-balanced, strongly connected weight matrix `A` and any orthonormal
disagreement basis `R`, the negated reduced out-Laplacian `-(A.reducedOutLaplacian R)` is
dissipative. -/
theorem isDissipative_neg_reducedOutLaplacian {A : Matrix ι ι ℝ} (hnn : A.IsNonnegWeightMatrix)
    (hbal : A.IsWeightBalanced) (hconn : A.IsStronglyConnected) {R : Matrix ι κ ℝ}
    (hR : IsDisagreementBasis R) : (-(A.reducedOutLaplacian R)).IsDissipative :=
  isDissipative_iff_neg_isAccretive.mpr (by
    rw [neg_neg]
    exact (isStrictlyAccretive_reducedOutLaplacian hnn hbal hconn hR).isAccretive)

/-- For any nonnegative, weight-balanced, strongly connected weight matrix `A` and any orthonormal
disagreement basis `R`, the negated reduced out-Laplacian `-(A.reducedOutLaplacian R)` is
Hurwitz stable. -/
theorem isHurwitzStable_neg_reducedOutLaplacian {A : Matrix ι ι ℝ} (hnn : A.IsNonnegWeightMatrix)
    (hbal : A.IsWeightBalanced) (hconn : A.IsStronglyConnected) {R : Matrix ι κ ℝ}
    (hR : IsDisagreementBasis R) : (-(A.reducedOutLaplacian R)).IsHurwitzStable :=
  (_root_.Matrix.IsStrictlyAccretive.isHurwitzStable_neg
    (isStrictlyAccretive_reducedOutLaplacian hnn hbal hconn hR))

end SpectralDissipationAndStability

/-! ### Concrete `Fin 3` witnesses (active and sharpness) -/

section Witnesses

/-- Active `Fin 3` witness: for `directedCycle3` and `R₀ := householderDisagreementBasis 2`, the
reduced out-Laplacian is strictly accretive, its negation is dissipative and Hurwitz stable, and it
satisfies the explicit Rayleigh bound with spectral gap `3 / 2`. -/
theorem directedCycle3_reducedOutLaplacian_stable :
    let R₀ := householderDisagreementBasis 2
    (directedCycle3.reducedOutLaplacian R₀).IsStrictlyAccretive ∧
      (-(directedCycle3.reducedOutLaplacian R₀)).IsDissipative ∧
      (-(directedCycle3.reducedOutLaplacian R₀)).IsHurwitzStable ∧
      ∀ w : EuclideanSpace ℝ (Fin 2),
        (3 / 2 : ℝ) * ‖w‖ ^ 2 ≤ ⟪w, kronIdMap (directedCycle3.reducedOutLaplacian R₀) w⟫_ℝ ∧
          ⟪w, kronIdMap (-(directedCycle3.reducedOutLaplacian R₀)) w⟫_ℝ ≤
            -(3 / 2 : ℝ) * ‖w‖ ^ 2 := by
  dsimp only
  set R₀ := householderDisagreementBasis 2
  have hR₀ : IsDisagreementBasis R₀ := isDisagreementBasis_householderDisagreementBasis 2
  obtain ⟨hnn, hbal, hconn, -⟩ := directedCycle3_properties
  have hsym_eq : directedCycle3.symOutLaplacian = (3 / 2 : ℝ) • consensusProjMatrix (Fin 3) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [symOutLaplacian_apply, outWeight_def, consensusProjMatrix_apply] <;>
      norm_num
  have hred_sym :
      R₀ᵀ * directedCycle3.symOutLaplacian * R₀ = (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    calc R₀ᵀ * directedCycle3.symOutLaplacian * R₀
        = (3 / 2 : ℝ) • (R₀ᵀ * (R₀ * R₀ᵀ) * R₀) := by
            rw [hsym_eq, Matrix.mul_smul, Matrix.smul_mul, ← hR₀.mul_transpose]
      _ = (3 / 2 : ℝ) • ((R₀ᵀ * R₀) * (R₀ᵀ * R₀)) := by
            simp only [Matrix.mul_assoc]
      _ = (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
            rw [hR₀.transpose_mul_self, Matrix.mul_one]
  refine ⟨isStrictlyAccretive_reducedOutLaplacian hnn hbal hconn hR₀,
    isDissipative_neg_reducedOutLaplacian hnn hbal hconn hR₀,
    isHurwitzStable_neg_reducedOutLaplacian hnn hbal hconn hR₀, fun w ↦ ?_⟩
  have hinner :
      ⟪w, kronIdMap (directedCycle3.reducedOutLaplacian R₀) w⟫_ℝ = (3 / 2 : ℝ) * ‖w‖ ^ 2 := by
    rw [← inner_kronIdMap_symm_part, reducedOutLaplacian_symm_part, hred_sym, kronIdMap_smul,
      kronIdMap_id, LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right,
      real_inner_self_eq_norm_sq]
  have hneg : ⟪w, kronIdMap (-(directedCycle3.reducedOutLaplacian R₀)) w⟫_ℝ =
      -(3 / 2 : ℝ) * ‖w‖ ^ 2 := by
    rw [kronIdMap_neg, LinearMap.neg_apply, inner_neg_right, hinner, neg_mul]
  exact ⟨le_of_eq hinner.symm, le_of_eq hneg⟩

/-- Sharpness witness for strong connectivity on `Fin 3`: a disconnected balanced graph with a
single undirected edge on `{0, 1}` has non-Hurwitz negated reduced out-Laplacian. -/
theorem disconnected_balanced_not_isHurwitzStable_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A ≠ 0 ∧ A.IsNonnegWeightMatrix ∧ A.IsSymm ∧ A.IsWeightBalanced ∧
        ¬ A.IsStronglyConnected ∧
        ¬ (-(A.reducedOutLaplacian (householderDisagreementBasis 2))).IsHurwitzStable := by
  obtain ⟨A, hAne, hnn, hsym, hbal, hnc, x, hAx, hx02⟩ :
      ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A ≠ 0 ∧ A.IsNonnegWeightMatrix ∧ A.IsSymm ∧
        A.IsWeightBalanced ∧ ¬ A.IsStronglyConnected ∧
        ∃ x : Fin 3 → ℝ, A.outLaplacian *ᵥ x = 0 ∧ x 0 ≠ x 2 := by
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
    have hnn : A.IsNonnegWeightMatrix := fun i j ↦ by
      simp only [A, of_apply]; split_ifs <;> norm_num
    have hsym : A.IsSymm := ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A]
    have hnc : ¬ A.IsStronglyConnected := fun hc ↦ by
      refine (isStronglyConnected_iff_no_cut fun i j _ ↦ hnn i j).mp hc {0, 1} ⟨0, by simp⟩
        (fun hu ↦ by
          have : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hu.symm ▸ trivial
          simp at this)
        fun i hi j hj ↦ ?_
      have hj2 : j = 2 := by fin_cases j <;> simp_all
      subst hj2; fin_cases i <;> simp [A]
    refine ⟨A, fun h ↦ by have h01 := congrFun₂ h 0 1; simp [A] at h01, hnn, hsym,
      hsym.isWeightBalanced, hnc, ![(0 : ℝ), 0, 1], ?_, by norm_num⟩
    ext i; fin_cases i <;> simp [A, outLaplacian_mulVec_apply]
  refine ⟨A, hAne, hnn, hsym, hbal, hnc, fun hH ↦ ?_⟩
  set R₀ := householderDisagreementBasis 2
  have hR₀ : IsDisagreementBasis R₀ := isDisagreementBasis_householderDisagreementBasis 2
  let w : Fin 2 → ℝ := R₀ᵀ *ᵥ x
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have hproj : consensusProjMatrix (Fin 3) *ᵥ x = 0 := by
      rw [← hR₀.mulVec_transpose_mulVec, show R₀ᵀ *ᵥ x = w from rfl, hw0, mulVec_zero]
    obtain ⟨c, rfl⟩ := (consensusProjMatrix_mulVec_eq_zero_iff x).mp hproj
    exact hx02 rfl
  have hRw : A.outLaplacian *ᵥ (R₀ *ᵥ w) = 0 := by
    have hsplit := hR₀.eq_consensus_add_mulVec x
    have hconst : A.outLaplacian *ᵥ
        ((consensusUnitVec (Fin 3) ⬝ᵥ x) • consensusUnitVec (Fin 3)) = 0 := by
      rw [mulVec_smul, consensusUnitVec_def, mulVec_smul, outLaplacian_mulVec_const, smul_zero,
        smul_zero]
    have hadd := congrArg (A.outLaplacian *ᵥ ·) hsplit
    rw [hAx, mulVec_add, hconst, zero_add] at hadd
    exact hadd.symm
  have hMw : (-(A.reducedOutLaplacian R₀)) *ᵥ w = 0 := by
    rw [neg_mulVec, reducedOutLaplacian_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      hRw, mulVec_zero, neg_zero]
  let v : Fin 2 → ℂ := fun j ↦ (w j : ℂ)
  have hv_ne : v ≠ 0 := fun hv0 ↦ hw_ne (funext fun j ↦ by
    simpa [v] using congrArg Complex.re (congrFun hv0 j))
  have hv_eig : ((-(A.reducedOutLaplacian R₀)).map (algebraMap ℝ ℂ)) *ᵥ v = (0 : ℂ) • v := by
    rw [zero_smul]
    ext j
    have hj := congrFun hMw j
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, v,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum, Pi.zero_apply] at hj ⊢
    exact Complex.ofReal_eq_zero.mpr hj
  have hre := (isHurwitzStable_iff_forall_eigenvector (-(A.reducedOutLaplacian R₀))).mp hH
    (0 : ℂ) v hv_ne hv_eig
  simp at hre

/-- Sharpness witness for weight balance on the full vertex space `Fin 3`:
`-unbalancedCycle3.outLaplacian` fails dissipativity because `unbalancedCycle3.symOutLaplacian`
is not positive semidefinite. -/
theorem unbalancedCycle3_not_isDissipative_fin_three :
    ¬ (-unbalancedCycle3.outLaplacian).IsDissipative := by
  obtain ⟨-, -, -, hnotpsd⟩ := unbalancedCycle3_properties
  intro hdiss
  apply hnotpsd
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_symOutLaplacian unbalancedCycle3)
    fun x ↦ ?_
  have hq := isDissipative_iff_dotProduct.mp hdiss x
  rw [neg_mulVec, dotProduct_neg, neg_nonpos] at hq
  simpa [star_trivial, dotProduct_symOutLaplacian_mulVec] using hq

private lemma dotProduct_neg_reducedOutLaplacian_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ)
    (R : Matrix (Fin 3) (Fin 2) ℝ) (w : Fin 2 → ℝ) :
    w ⬝ᵥ (-(A.reducedOutLaplacian R) *ᵥ w) = -((R *ᵥ w) ⬝ᵥ (A.outLaplacian *ᵥ (R *ᵥ w))) := by
  rw [neg_mulVec, dotProduct_neg, reducedOutLaplacian_def, Matrix.mul_assoc, ← mulVec_mulVec,
    ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]

/-- Even though `unbalancedCycle3` is not weight-balanced, its reduced out-Laplacian along
`householderDisagreementBasis 2` has strictly positive symmetric part on `1⊥` and therefore has
dissipative negation. -/
theorem unbalancedCycle3_reducedOutLaplacian_isDissipative_fin_three :
    (-(unbalancedCycle3.reducedOutLaplacian (householderDisagreementBasis 2))).IsDissipative := by
  rw [isDissipative_iff_dotProduct]
  intro w
  set R₀ := householderDisagreementBasis 2
  have hR₀ : IsDisagreementBasis R₀ := isDisagreementBasis_householderDisagreementBasis 2
  let x : Fin 3 → ℝ := R₀ *ᵥ w
  have hx_sum : ∑ i : Fin 3, x i = 0 := by
    calc ∑ i : Fin 3, x i = (fun _ ↦ (1 : ℝ)) ⬝ᵥ (R₀ *ᵥ w) := by simp [x, dotProduct]
      _ = (R₀ᵀ *ᵥ fun _ ↦ 1) ⬝ᵥ w := by rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = 0 := by rw [hR₀.transpose_mulVec_const, zero_dotProduct]
  have hx2 : x 2 = -(x 0 + x 1) := by rw [Fin.sum_univ_three] at hx_sum; linarith
  have hpos : x ⬝ᵥ (unbalancedCycle3.outLaplacian *ᵥ x) =
      (2 * x 0 + x 1 / 2) ^ 2 + (11 / 4) * (x 1) ^ 2 := by
    simp only [dotProduct, outLaplacian_mulVec_apply, Fin.sum_univ_three, unbalancedCycle3_apply,
      hx2]
    norm_num; ring
  rw [dotProduct_neg_reducedOutLaplacian_mulVec, show R₀ *ᵥ w = x from rfl, hpos]
  nlinarith [sq_nonneg (2 * x 0 + x 1 / 2), sq_nonneg (x 1)]

/-- Sharpness witness for weight balance on the disagreement subspace: there exists a nonnegative,
strongly connected `Fin 3` weight matrix (with weight `21` on `0 → 1` and `1` on `1 → 2 → 0`)
that is not weight-balanced and whose negated reduced out-Laplacian fails dissipativity. -/
theorem exists_unbalanced_reducedOutLaplacian_not_isDissipative_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.IsNonnegWeightMatrix ∧ A.IsStronglyConnected ∧ ¬ A.IsWeightBalanced ∧
        ¬ (-(A.reducedOutLaplacian (householderDisagreementBasis 2))).IsDissipative := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 21 else if j = i + 1 then 1 else 0
  have hnn : A.IsNonnegWeightMatrix := fun i j ↦ by
    simp only [A, of_apply]; split_ifs <;> norm_num
  have h01 : A.supportDigraph.Adj 0 1 := by simp [A]
  have h12 : A.supportDigraph.Adj 1 2 := by simp [A]
  have h20 : A.supportDigraph.Adj 2 0 := by simp [A]
  have hconn : A.IsStronglyConnected := fun i j ↦ by
    fin_cases i <;> fin_cases j
    exacts [.refl, .single h01, .tail (.single h01) h12, .tail (.single h12) h20, .refl,
      .single h12, .single h20, .tail (.single h20) h01, .refl]
  have hnbal : ¬ A.IsWeightBalanced := fun hb ↦ by
    have h0 := hb 0
    rw [outWeight_def, inWeight_def, Fin.sum_univ_three, Fin.sum_univ_three] at h0
    simp [A] at h0
  refine ⟨A, hnn, hconn, hnbal, fun hdiss ↦ ?_⟩
  set R₀ := householderDisagreementBasis 2
  have hR₀ : IsDisagreementBasis R₀ := isDisagreementBasis_householderDisagreementBasis 2
  let x : Fin 3 → ℝ := ![(1 : ℝ), 3, -4]
  let w : Fin 2 → ℝ := R₀ᵀ *ᵥ x
  have hRw : R₀ *ᵥ w = x := by
    dsimp only [w]
    rw [hR₀.mulVec_transpose_mulVec]
    ext i
    rw [consensusProjMatrix_mulVec_apply]
    have hsum : ∑ j : Fin 3, x j = 0 := by simp [x, Fin.sum_univ_three]; norm_num
    rw [hsum, zero_div, sub_zero]
  have hw := isDissipative_iff_dotProduct.mp hdiss w
  rw [dotProduct_neg_reducedOutLaplacian_mulVec, hRw] at hw
  have hval : x ⬝ᵥ (A.outLaplacian *ᵥ x) = -1 := by
    simp [A, x, dotProduct, outLaplacian_mulVec_apply, Fin.sum_univ_three]; norm_num
  linarith

end Witnesses

end Matrix
