module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeStability
import PaperLib.Probability.RandomMatrix.SpectralConcentration

/-!
# Support-Event Estimates and Conditional LDI Bounds for Edge Local Semicircle Law

This file provides the deterministic support-event operator/Frobenius/trace bounds,
Lipschitz continuity of the block resolvent, and conditional fiberwise linear/quadratic
large-deviation inequality (LDI) tail bounds for `EdgeEnsembleHyp` ensembles.
-/

open MeasureTheory ProbabilityTheory Matrix Complex TauCeti.Probability
open scoped BigOperators NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

public section

/-! ### Section 1: Deterministic support, block-total, and Lipschitz bounds -/

/-- Almost-sure support event of `Measure.pi E.ν`: block coordinates vanish and complementary
coordinates satisfy the Stage 2 truncation cutoff `2 * stage2Cutoff N ε p`. -/
def supportEvent {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) : Set (Fin N × Fin N → ℝ) :=
  {g | (∀ p ∈ blockCoords E.T, g p = 0) ∧
    (∀ p ∉ blockCoords E.T, |g p| ≤ 2 * stage2Cutoff N ε p)}

/-- Definitional expansion of `supportEvent`. -/
@[simp] theorem mem_supportEvent_iff {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ) :
    g ∈ supportEvent E ↔ (∀ p ∈ blockCoords E.T, g p = 0) ∧
      (∀ p ∉ blockCoords E.T, |g p| ≤ 2 * stage2Cutoff N ε p) := by rfl

/-- `supportEvent E` is measurable. -/
theorem measurableSet_supportEvent {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) : MeasurableSet (supportEvent E) := by
  have h1 : MeasurableSet {g : Fin N × Fin N → ℝ | ∀ p ∈ blockCoords E.T, g p = 0} := by
    have : {g : Fin N × Fin N → ℝ | ∀ p ∈ blockCoords E.T, g p = 0} =
        ⋂ p ∈ blockCoords E.T, {g | g p = 0} := by ext g; simp
    rw [this]; exact Finset.measurableSet_biInter _ fun p _ ↦
      measurableSet_eq_fun (measurable_pi_apply p) measurable_const
  have h2 : MeasurableSet {g : Fin N × Fin N → ℝ |
      ∀ p ∉ blockCoords E.T, |g p| ≤ 2 * stage2Cutoff N ε p} := by
    have : {g : Fin N × Fin N → ℝ | ∀ p ∉ blockCoords E.T, |g p| ≤ 2 * stage2Cutoff N ε p} =
        ⋂ p ∈ (blockCoords E.T)ᶜ, {g | |g p| ≤ 2 * stage2Cutoff N ε p} := by ext g; simp
    rw [this]; exact Finset.measurableSet_biInter _ fun p _ ↦
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply p)) measurable_const
  exact h1.inter h2

/-- `supportEvent E` holds almost surely under `Measure.pi E.ν`. -/
theorem ae_supportEvent {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) :
    ∀ᵐ g ∂(Measure.pi E.ν), g ∈ supportEvent E := by
  let _ := E.hν_prob
  have h1 : ∀ᵐ g ∂(Measure.pi E.ν), ∀ p ∈ blockCoords E.T, g p = 0 := by
    rw [ae_all_iff]; intro p; rw [ae_all_iff]; intro hp
    exact (measurePreserving_eval E.ν p).quasiMeasurePreserving.ae (E.hν_block p hp)
  have h2 : ∀ᵐ g ∂(Measure.pi E.ν), ∀ p ∉ blockCoords E.T, |g p| ≤ 2 * stage2Cutoff N ε p := by
    rw [ae_all_iff]; intro p; rw [ae_all_iff]; intro hp
    exact (measurePreserving_eval E.ν p).quasiMeasurePreserving.ae (E.hν_bdd p hp)
  filter_upwards [h1, h2] with g hg1 hg2 using ⟨hg1, hg2⟩

/-- Complement of `supportEvent E` has zero probability under `Measure.pi E.ν`. -/
theorem prob_compl_supportEvent {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) :
    (Measure.pi E.ν).real (supportEvent E)ᶜ = 0 := by
  have h0 : Measure.pi E.ν (supportEvent E)ᶜ = 0 := ae_iff.mp (ae_supportEvent E)
  simp [Measure.real, h0]

/-- Coordinatewise bound `|g p| ≤ 2 * stage2Cutoff N ε p` for all `p` on `supportEvent E`. -/
theorem abs_coord_le_of_supportEvent {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    {E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4} {g : Fin N × Fin N → ℝ}
    (hg : g ∈ supportEvent E) (p : Fin N × Fin N) : |g p| ≤ 2 * stage2Cutoff N ε p := by
  by_cases hp : p ∈ blockCoords E.T
  · rw [hg.1 p hp, abs_zero, stage2Cutoff_def]
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
    split_ifs <;> positivity
  · exact hg.2 p hp

/-- Diagonal entry bound `‖hermOfCoord g i i‖ ≤ 2 * N ^ (-stage2DiagExp ε)` on `supportEvent E`. -/
theorem norm_hermOfCoord_diag_le_of_support {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    {E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4} {g : Fin N × Fin N → ℝ}
    (hg : g ∈ supportEvent E) (i : Fin N) :
    ‖hermOfCoord g i i‖ ≤ 2 * (N : ℝ) ^ (-stage2DiagExp ε) := by
  rw [norm_hermOfCoord_diag]
  simpa [stage2Cutoff_def] using abs_coord_le_of_supportEvent hg (i, i)

/-- Off-diagonal entry bound `‖hermOfCoord g i j‖ ≤ 3 * N ^ (-stage2OffExp ε)` on
`supportEvent E`. -/
theorem norm_hermOfCoord_off_le_of_support {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    {E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4} {g : Fin N × Fin N → ℝ}
    (hg : g ∈ supportEvent E) {i j : Fin N} (hij : i ≠ j) :
    ‖hermOfCoord g i j‖ ≤ 3 * (N : ℝ) ^ (-stage2OffExp ε) := by
  have h1 : |g (i, j)| ≤ 2 * (N : ℝ) ^ (-stage2OffExp ε) := by
    simpa [stage2Cutoff_def, hij] using abs_coord_le_of_supportEvent hg (i, j)
  have h2 : |g (j, i)| ≤ 2 * (N : ℝ) ^ (-stage2OffExp ε) := by
    simpa [stage2Cutoff_def, hij.symm] using abs_coord_le_of_supportEvent hg (j, i)
  have hnn : 0 ≤ (N : ℝ) ^ (-stage2OffExp ε) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hsq : ‖hermOfCoord g i j‖ ^ 2 ≤ (3 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2 := by
    rw [hermOfCoord_def, ite_eq_right hij]
    have hsq1 : g (i, j) ^ 2 ≤ (2 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hsq2 : g (j, i) ^ 2 ≤ (2 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    split_ifs <;> (rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Uniform entry bound `‖hermOfCoord g i j‖ ≤ 3 * N ^ (-stage2OffExp ε)` for all `i, j` on
`supportEvent E`. -/
theorem norm_hermOfCoord_le_of_support {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    {E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4} {g : Fin N × Fin N → ℝ}
    (hg : g ∈ supportEvent E) (i j : Fin N) :
    ‖hermOfCoord g i j‖ ≤ 3 * (N : ℝ) ^ (-stage2OffExp ε) := by
  by_cases hij : i = j
  · subst hij
    refine (norm_hermOfCoord_diag_le_of_support hg i).trans ?_
    have hpow := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr E.hN)
      (show -stage2DiagExp ε ≤ -stage2OffExp ε by
        rw [stage2DiagExp_def, stage2OffExp_def]; linarith)
    linarith [Real.rpow_nonneg (Nat.cast_nonneg N) (-stage2OffExp ε)]
  · exact norm_hermOfCoord_off_le_of_support hg hij

private lemma l2_opNorm_le_of_row_sum_herm {n : Type*} [Fintype n] [DecidableEq n]
    {D : Matrix n n ℂ} (hD : D.IsHermitian) {M : ℝ} (hM : 0 ≤ M)
    (hrow : ∀ i : n, ∑ j : n, ‖D i j‖ ≤ M) : ‖D‖ ≤ M := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) D).opNorm_le_bound hM fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hpt (i : n) : ‖(D *ᵥ x.ofLp) i‖ ^ 2 ≤ M * ∑ j : n, ‖D i j‖ * ‖x.ofLp j‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j : n ↦ Real.sqrt ‖D i j‖) (fun j : n ↦ Real.sqrt ‖D i j‖ * ‖x.ofLp j‖)
    have h1 : ∑ j : n, Real.sqrt ‖D i j‖ * (Real.sqrt ‖D i j‖ * ‖x.ofLp j‖) =
        ∑ j : n, ‖D i j‖ * ‖x.ofLp j‖ := Finset.sum_congr rfl fun j _ ↦ by
      rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    have h2 : ∑ j : n, Real.sqrt ‖D i j‖ ^ 2 = ∑ j : n, ‖D i j‖ :=
      Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (norm_nonneg _)
    have h3 : ∑ j : n, (Real.sqrt ‖D i j‖ * ‖x.ofLp j‖) ^ 2 =
        ∑ j : n, ‖D i j‖ * ‖x.ofLp j‖ ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    rw [h1, h2, h3] at hcs
    have hnorm : ‖(D *ᵥ x.ofLp) i‖ ≤ ∑ j : n, ‖D i j‖ * ‖x.ofLp j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_mul])
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_right (hrow i)
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))))
  calc ∑ i : n, ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) D x).ofLp i‖ ^ 2
      ≤ ∑ i : n, M * ∑ j : n, ‖D i j‖ * ‖x.ofLp j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by simpa [Matrix.ofLp_toEuclideanCLM] using hpt i
    _ = M * ∑ j : n, (∑ i : n, ‖D i j‖) * ‖x.ofLp j‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ M * ∑ j : n, M * ‖x.ofLp j‖ ^ 2 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (by
          have hcol : ∑ i : n, ‖D i j‖ = ∑ i : n, ‖D j i‖ :=
            Finset.sum_congr rfl fun i _ ↦ by
              have hji := congrFun (congrFun hD.eq j) i
              rw [Matrix.conjTranspose_apply] at hji; rw [← hji, norm_star]
          rw [hcol]; exact hrow j) (sq_nonneg _)) hM
    _ = M ^ 2 * ∑ j : n, ‖x.ofLp j‖ ^ 2 := by rw [← Finset.mul_sum, ← mul_assoc, sq]

/-- Operator norm bound `‖E.blockTotal g - E.B‖ ≤ 9 * N ^ (-stage2OffExp ε)` on `supportEvent E`. -/
theorem l2_opNorm_blockTotal_sub_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    {E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4} {g : Fin N × Fin N → ℝ}
    (hg : g ∈ supportEvent E) :
    ‖E.blockTotal g - E.B‖ ≤ 9 * (N : ℝ) ^ (-stage2OffExp ε) := by
  refine l2_opNorm_le_of_row_sum_herm ((E.isHermitian_blockTotal g).sub E.hB_herm)
    (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg N) _)) fun i ↦ ?_
  have hsupp : ∀ j : Fin N, j ∉ comp E.T i → (E.blockTotal g - E.B) i j = 0 := fun j hj ↦ by
    have hnot : ¬ twoStepAdj E.T i j := fun h ↦ hj (by
      rw [comp_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp only [Matrix.sub_apply, E.blockTotal_def, add_sub_cancel_left]
    exact ite_eq_right fun h ↦ hnot h.2.2
  calc ∑ j : Fin N, ‖(E.blockTotal g - E.B) i j‖ =
        ∑ j ∈ comp E.T i, ‖(E.blockTotal g - E.B) i j‖ :=
        (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by rw [hsupp j hj, norm_zero]).symm
    _ ≤ ∑ _j ∈ comp E.T i, (3 * (N : ℝ) ^ (-stage2OffExp ε)) := Finset.sum_le_sum fun j _ ↦ by
        simp only [Matrix.sub_apply, E.blockTotal_def, add_sub_cancel_left]
        split_ifs
        · exact norm_hermOfCoord_le_of_support hg i j
        · rw [norm_zero]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    _ = ((comp E.T i).card : ℝ) * (3 * (N : ℝ) ^ (-stage2OffExp ε)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * (3 * (N : ℝ) ^ (-stage2OffExp ε)) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_comp_le_three_of_goodGraph E.hT i)
        (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg N) _))
    _ = 9 * (N : ℝ) ^ (-stage2OffExp ε) := by ring

/-- Operator norm bound `‖E.blockTotal g‖ ≤ C_B * N ^ (-stage1OffExp ε) +
9 * N ^ (-stage2OffExp ε)` on `supportEvent E`. -/
theorem l2_opNorm_blockTotal_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    {E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4} {g : Fin N × Fin N → ℝ}
    (hg : g ∈ supportEvent E) :
    ‖E.blockTotal g‖ ≤ C_B * (N : ℝ) ^ (-stage1OffExp ε) + 9 * (N : ℝ) ^ (-stage2OffExp ε) := by
  have h1 : E.blockTotal g = E.B + (E.blockTotal g - E.B) := (add_sub_cancel _ _).symm
  rw [h1]
  exact (norm_add_le _ _).trans (add_le_add E.hB_op (l2_opNorm_blockTotal_sub_le hg))

/-- Normalized diagonal `ℓ¹` bound on `E.blockTotal g` on `supportEvent E`. -/
theorem sum_norm_blockTotal_diag_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    {E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4} {g : Fin N × Fin N → ℝ}
    (hg : g ∈ supportEvent E) :
    (∑ i : Fin N, ‖E.blockTotal g i i‖) / (N : ℝ) ≤
      (C_B + 28) * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr E.hN
  have htri : ∑ i : Fin N, ‖E.blockTotal g i i‖ ≤
      ∑ i : Fin N, ‖E.B i i‖ + ∑ i ∈ blockVerts E.T, ‖hermOfCoord g i i‖ := by
    have hsplit : ∑ i : Fin N, ‖E.blockTotal g i i‖ ≤
        ∑ i : Fin N, (‖E.B i i‖ + ‖if i ∈ blockVerts E.T then hermOfCoord g i i else 0‖) :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [E.blockTotal_def]
        have hcond : (i ∈ blockVerts E.T ∧ i ∈ blockVerts E.T ∧ twoStepAdj E.T i i) ↔
            i ∈ blockVerts E.T :=
          ⟨fun h ↦ h.1, fun h ↦ ⟨h, h, (equivalence_twoStepAdj_of_goodGraph E.hT).refl i⟩⟩
        simp only [hcond]; exact norm_add_le _ _
    refine hsplit.trans_eq ?_
    rw [Finset.sum_add_distrib]; congr 1
    rw [← Finset.sum_subset (Finset.subset_univ (blockVerts E.T))
      (fun i _ hi ↦ by rw [ite_eq_right hi, norm_zero])]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_left hi]
  have hbv : ∑ i ∈ blockVerts E.T, ‖hermOfCoord g i i‖ ≤
      28 * (N : ℝ) ^ ((1 : ℝ) / 3 - min ε 1 / 8 - stage2Delta ε) := by
    calc ∑ i ∈ blockVerts E.T, ‖hermOfCoord g i i‖
        ≤ ∑ _i ∈ blockVerts E.T, (2 * (N : ℝ) ^ (-stage2DiagExp ε)) :=
          Finset.sum_le_sum fun i _ ↦ norm_hermOfCoord_diag_le_of_support hg i
      _ = ((blockVerts E.T).card : ℝ) * (2 * (N : ℝ) ^ (-stage2DiagExp ε)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (14 * (N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8)) * (2 * (N : ℝ) ^ (-stage2DiagExp ε)) :=
          mul_le_mul_of_nonneg_right (card_blockVerts_le E.hN E.hε E.hT)
            (mul_nonneg (by norm_num) (Real.rpow_nonneg hNpos.le _))
      _ = 28 * (N : ℝ) ^ ((1 : ℝ) / 3 - min ε 1 / 8 - stage2Delta ε) := by
          rw [mul_assoc, mul_left_comm ((N : ℝ) ^ _), ← Real.rpow_add hNpos, stage2DiagExp_def]
          ring_nf
  have hdiv2 : (∑ i ∈ blockVerts E.T, ‖hermOfCoord g i i‖) / (N : ℝ) ≤
      28 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) := by
    refine (div_le_div_of_nonneg_right hbv hNpos.le).trans ?_
    rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hNpos]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_) (by norm_num)
    rw [stage2Delta_def]; linarith [le_min E.hε.le zero_le_one]
  calc (∑ i : Fin N, ‖E.blockTotal g i i‖) / (N : ℝ)
      ≤ (∑ i : Fin N, ‖E.B i i‖) / (N : ℝ) +
          (∑ i ∈ blockVerts E.T, ‖hermOfCoord g i i‖) / (N : ℝ) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right htri hNpos.le
    _ ≤ C_B * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) +
          28 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) := add_le_add E.hB_diag hdiv2
    _ = (C_B + 28) * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) := by ring

/-- Normalized Frobenius squared bound on `E.blockTotal g` on `supportEvent E`. -/
theorem sum_norm_blockTotal_sq_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    {E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4} {g : Fin N × Fin N → ℝ}
    (hg : g ∈ supportEvent E) :
    (∑ i : Fin N, ∑ j : Fin N, ‖E.blockTotal g i j‖ ^ 2) / (N : ℝ) ≤
      (2 * C_B + 756) * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr E.hN
  let Sij (i j : Fin N) : ℂ :=
    if i ∈ blockVerts E.T ∧ j ∈ blockVerts E.T ∧ twoStepAdj E.T i j then hermOfCoord g i j else 0
  have hpt (i j : Fin N) : ‖E.blockTotal g i j‖ ^ 2 ≤ 2 * ‖E.B i j‖ ^ 2 + 2 * ‖Sij i j‖ ^ 2 := by
    rw [E.blockTotal_def]
    have htri : ‖E.B i j + Sij i j‖ ≤ ‖E.B i j‖ + ‖Sij i j‖ := norm_add_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖E.B i j‖ - ‖Sij i j‖)]
  have hsmall : ∑ i : Fin N, ∑ j : Fin N, ‖Sij i j‖ ^ 2 ≤
      378 * (N : ℝ) ^ ((1 : ℝ) / 3 - min ε 1 / 8 - 2 * stage2Delta ε) := by
    have hrow (i : Fin N) : ∑ j : Fin N, ‖Sij i j‖ ^ 2 ≤
        if i ∈ blockVerts E.T then 27 * (N : ℝ) ^ (-(1 : ℝ) / 3 - 2 * stage2Delta ε) else 0 := by
      by_cases hi : i ∈ blockVerts E.T
      · rw [ite_eq_left hi]
        have hsub : ∑ j : Fin N, ‖Sij i j‖ ^ 2 = ∑ j ∈ comp E.T i, ‖Sij i j‖ ^ 2 :=
          (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
            have hnot : ¬ twoStepAdj E.T i j := fun h ↦ hj (by
              rw [comp_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp [Sij, hnot]).symm
        rw [hsub]
        calc _ ≤ ∑ _j ∈ comp E.T i, (9 * (N : ℝ) ^ (-(1 : ℝ) / 3 - 2 * stage2Delta ε)) :=
              Finset.sum_le_sum fun j _ ↦ by
                dsimp only [Sij]; split_ifs
                · refine (pow_le_pow_left₀ (norm_nonneg _)
                    (norm_hermOfCoord_le_of_support hg i j) 2).trans_eq ?_
                  rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le,
                    stage2OffExp_def]
                  norm_num; congr 1; ring
                · rw [norm_zero, zero_pow two_ne_zero]; positivity
          _ = ((comp E.T i).card : ℝ) * (9 * (N : ℝ) ^ (-(1 : ℝ) / 3 - 2 * stage2Delta ε)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 3 * (9 * (N : ℝ) ^ (-(1 : ℝ) / 3 - 2 * stage2Delta ε)) :=
              mul_le_mul_of_nonneg_right
                (by exact_mod_cast card_comp_le_three_of_goodGraph E.hT i) (by positivity)
          _ = 27 * (N : ℝ) ^ (-(1 : ℝ) / 3 - 2 * stage2Delta ε) := by ring
      · rw [ite_eq_right hi]
        exact (Finset.sum_eq_zero fun j _ ↦ by simp [Sij, hi]).le
    calc _ ≤ ∑ i : Fin N, (if i ∈ blockVerts E.T
            then 27 * (N : ℝ) ^ (-(1 : ℝ) / 3 - 2 * stage2Delta ε) else 0) :=
          Finset.sum_le_sum fun i _ ↦ hrow i
      _ = ((blockVerts E.T).card : ℝ) * (27 * (N : ℝ) ^ (-(1 : ℝ) / 3 - 2 * stage2Delta ε)) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          congr 3; ext i; simp
      _ ≤ (14 * (N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8)) *
            (27 * (N : ℝ) ^ (-(1 : ℝ) / 3 - 2 * stage2Delta ε)) :=
          mul_le_mul_of_nonneg_right (card_blockVerts_le E.hN E.hε E.hT) (by positivity)
      _ = 378 * (N : ℝ) ^ ((1 : ℝ) / 3 - min ε 1 / 8 - 2 * stage2Delta ε) := by
          rw [mul_assoc, mul_left_comm ((N : ℝ) ^ _), ← Real.rpow_add hNpos]; ring_nf
  have hsum : ∑ i : Fin N, ∑ j : Fin N, ‖E.blockTotal g i j‖ ^ 2 ≤
      2 * (∑ i : Fin N, ∑ j : Fin N, ‖E.B i j‖ ^ 2) +
        756 * (N : ℝ) ^ ((1 : ℝ) / 3 - min ε 1 / 8 - 2 * stage2Delta ε) := by
    calc ∑ i : Fin N, ∑ j : Fin N, ‖E.blockTotal g i j‖ ^ 2
        ≤ ∑ i : Fin N, ∑ j : Fin N, (2 * ‖E.B i j‖ ^ 2 + 2 * ‖Sij i j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
      _ = 2 * (∑ i : Fin N, ∑ j : Fin N, ‖E.B i j‖ ^ 2) +
            2 * ∑ i : Fin N, ∑ j : Fin N, ‖Sij i j‖ ^ 2 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := by linarith
  have hdiv2 : 756 * (N : ℝ) ^ ((1 : ℝ) / 3 - min ε 1 / 8 - 2 * stage2Delta ε) / (N : ℝ) ≤
      756 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) := by
    rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hNpos]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_) (by norm_num)
    rw [stage2Delta_def]; linarith [le_min E.hε.le zero_le_one]
  calc (∑ i : Fin N, ∑ j : Fin N, ‖E.blockTotal g i j‖ ^ 2) / (N : ℝ)
      ≤ 2 * ((∑ i : Fin N, ∑ j : Fin N, ‖E.B i j‖ ^ 2) / (N : ℝ)) +
          756 * (N : ℝ) ^ ((1 : ℝ) / 3 - min ε 1 / 8 - 2 * stage2Delta ε) / (N : ℝ) := by
        rw [← mul_div_assoc, ← add_div]; exact div_le_div_of_nonneg_right hsum hNpos.le
    _ ≤ 2 * (C_B * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24)) +
          756 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) :=
        add_le_add (mul_le_mul_of_nonneg_left E.hB_frob (by norm_num)) hdiv2
    _ = (2 * C_B + 756) * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) := by ring

/-- Deterministic coarse operator norm bound `‖E.mat g‖ ≤ 3 * N ^ (5 / 6) + C_B N ^ (-s1) +
C_M / √N` on `supportEvent E`. -/
theorem l2_opNorm_mat_le_of_support {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    {E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4} {g : Fin N × Fin N → ℝ}
    (hg : g ∈ supportEvent E) :
    ‖E.mat g‖ ≤ 3 * (N : ℝ) ^ ((5 : ℝ) / 6) + C_B * (N : ℝ) ^ (-stage1OffExp ε) +
      C_M / Real.sqrt N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr E.hN
  have hX_op : ‖hermOfCoord g‖ ≤ 3 * (N : ℝ) ^ ((5 : ℝ) / 6) :=
    l2_opNorm_le_of_row_sum_herm (isHermitian_hermOfCoord g) (by positivity) fun i ↦ by
      calc ∑ j : Fin N, ‖hermOfCoord g i j‖
          ≤ ∑ _j : Fin N, (3 * (N : ℝ) ^ (-stage2OffExp ε)) :=
            Finset.sum_le_sum fun j _ ↦ norm_hermOfCoord_le_of_support hg i j
        _ = (N : ℝ) * (3 * (N : ℝ) ^ (-stage2OffExp ε)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = 3 * (N : ℝ) ^ ((1 : ℝ) - stage2OffExp ε) := by
            rw [mul_left_comm, ← Real.rpow_one_add' hNpos.le (by
              rw [stage2OffExp_def, stage2Delta_def]
              linarith [le_min E.hε.le zero_le_one, min_le_right ε 1])]; ring_nf
        _ ≤ 3 * (N : ℝ) ^ ((5 : ℝ) / 6) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN1 (by
              rw [stage2OffExp_def, stage2Delta_def]; linarith [le_min E.hε.le zero_le_one]))
            (by norm_num)
  rw [E.mat_def]
  calc ‖hermOfCoord g + (E.B + E.M₂)‖ ≤ ‖hermOfCoord g‖ + ‖E.B + E.M₂‖ := norm_add_le _ _
    _ ≤ ‖hermOfCoord g‖ + (‖E.B‖ + ‖E.M₂‖) := add_le_add_right (norm_add_le _ _) _
    _ ≤ 3 * (N : ℝ) ^ ((5 : ℝ) / 6) + (C_B * (N : ℝ) ^ (-stage1OffExp ε) +
          C_M / Real.sqrt N) := add_le_add hX_op (add_le_add E.hB_op E.hM₂_op)
    _ = _ := by ring

/-- Averaged trace perturbation bound for `blockResolvent B z ^ 2 - m_sc(z)^2 • 1`:
`‖(card n)⁻¹ * tr(M_B(z)^2 - m_sc(z)^2 • 1)‖ ≤ 2 * D_bd + 12 * F_bd`. -/
theorem norm_avg_trace_blockResolvent_sq_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (hB_norm : ‖B‖ ≤ 1 / 4) {z : ℂ} (hz : 0 < z.im) :
    ‖(Fintype.card n : ℂ)⁻¹ *
        ((blockResolvent B z * blockResolvent B z -
          (resolventTransform (semicircleReal 0 1) z) ^ 2 • 1).trace)‖ ≤
      2 * ((Fintype.card n : ℝ)⁻¹ * ∑ i : n, ‖B i i‖) +
        12 * ((Fintype.card n : ℝ)⁻¹ * ∑ i : n, ∑ j : n, ‖B i j‖ ^ 2) := by
  set m := resolventTransform (semicircleReal 0 1) z
  set w := z + m
  set U : Matrix n n ℂ := ↑hB.eigenvectorUnitary
  have hw_im : 0 < w.im := by
    have hm_im : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
    simp only [w, add_im]; linarith
  have hUU : Uᴴ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose, Unitary.coe_star] using
      Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have htr_d (d : n → ℂ) : (U * Matrix.diagonal d * Uᴴ).trace = ∑ k : n, d k := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.trace_diagonal]
  have hcmul (d₁ d₂ : n → ℂ) : (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ) =
      U * Matrix.diagonal (fun k ↦ d₁ k * d₂ k) * Uᴴ := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal d₁), Matrix.diagonal_mul_diagonal]
  have hB_s : B = U * Matrix.diagonal (fun k : n ↦ (hB.eigenvalues k : ℂ)) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hB.spectral_theorem
  have hM_s : blockResolvent B z =
      U * Matrix.diagonal (fun k : n ↦ ((hB.eigenvalues k : ℂ) - w)⁻¹) * Uᴴ := by
    simpa only [U, blockResolvent_def, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
      hB.inv_sub_smul_one_eq_conjStarAlgAut_diagonal (hB.notMem_spectrum_of_im_ne_zero hw_im.ne')
  have hBB_tr : ∑ k : n, hB.eigenvalues k ^ 2 = ∑ i : n, ∑ j : n, ‖B i j‖ ^ 2 := by
    have hBB_eq : B * B = U * Matrix.diagonal (fun k : n ↦ (hB.eigenvalues k : ℂ) ^ 2) * Uᴴ := by
      conv_lhs => rw [hB_s]
      rw [hcmul]; simp_rw [← sq]
    have h2 : (B * B).trace = ((∑ i : n, ∑ j : n, ‖B i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [show (B * B).trace = ∑ i : n, ∑ j : n, Bᴴ i j * B j i by
        simp only [Matrix.trace, Matrix.diag_apply, hB.eq, Matrix.mul_apply], Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by
        rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hconj : star (B j i) = B i j := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hB.eq i) j
        rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow,
          ← hconj, norm_star]
    exact Complex.ofReal_injective (by
      rw [← h2, hBB_eq, htr_d]; simp [Complex.ofReal_sum, Complex.ofReal_pow])
  have hq : m * w = -1 := by
    have h := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
    rw [semicircleResidual_def] at h
    simp only [ofReal_zero, sub_zero, NNReal.coe_one, ofReal_one, one_mul] at h
    dsimp only [w]; linear_combination h
  have hinv_le (k : n) : ‖((hB.eigenvalues k : ℂ) - w)⁻¹‖ ≤ 4 / 3 := by
    have hnorm := Matrix.norm_apply_le_l2_opNorm
      (Uᴴ * blockResolvent B z * U) k k
    have hdiag : (Uᴴ * blockResolvent B z * U) k k = ((hB.eigenvalues k : ℂ) - w)⁻¹ := by
      have hmat : Uᴴ * blockResolvent B z * U =
          Matrix.diagonal (fun k : n ↦ ((hB.eigenvalues k : ℂ) - w)⁻¹) := by
        rw [hM_s, Matrix.mul_assoc Uᴴ, Matrix.mul_assoc (U * _), hUU, Matrix.mul_one,
          ← Matrix.mul_assoc, hUU, Matrix.one_mul]
      rw [hmat, Matrix.diagonal_apply_eq]
    rw [← hdiag]
    have hU_op : ‖U‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      refine (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) U).opNorm_le_bound zero_le_one fun x ↦ ?_
      rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      have hdot : star (U *ᵥ x.ofLp) ⬝ᵥ (U *ᵥ x.ofLp) = star x.ofLp ⬝ᵥ x.ofLp := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUU,
          Matrix.vecMul_one]
      have hsq (v : n → ℂ) : (star v ⬝ᵥ v).re = ∑ j : n, ‖v j‖ ^ 2 := by
        rw [dotProduct, Complex.re_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
            Complex.ofReal_re]
      have hre := congrArg Complex.re hdot; rw [hsq, hsq] at hre
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simpa [Matrix.ofLp_toEuclideanCLM] using hre.le
    have hUh_op : ‖Uᴴ‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      refine (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Uᴴ).opNorm_le_bound zero_le_one fun x ↦ ?_
      rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      have hUU' : U * Uᴴ = 1 := by
        simpa only [U, Matrix.star_eq_conjTranspose, Unitary.coe_star] using
          Unitary.coe_mul_star_self hB.eigenvectorUnitary
      have hdot : star (Uᴴ *ᵥ x.ofLp) ⬝ᵥ (Uᴴ *ᵥ x.ofLp) = star x.ofLp ⬝ᵥ x.ofLp := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
          Matrix.vecMul_vecMul, hUU', Matrix.vecMul_one]
      have hsq (v : n → ℂ) : (star v ⬝ᵥ v).re = ∑ j : n, ‖v j‖ ^ 2 := by
        rw [dotProduct, Complex.re_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
            Complex.ofReal_re]
      have hre := congrArg Complex.re hdot; rw [hsq, hsq] at hre
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simpa [Matrix.ofLp_toEuclideanCLM] using hre.le
    calc ‖(Uᴴ * blockResolvent B z * U) k k‖ ≤ ‖Uᴴ * blockResolvent B z * U‖ := hnorm
      _ ≤ ‖Uᴴ * blockResolvent B z‖ * ‖U‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Uᴴ‖ * ‖blockResolvent B z‖) * ‖U‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * (4 / 3)) * 1 := mul_le_mul
          (mul_le_mul hUh_op (l2_opNorm_blockResolvent_le hB hB_norm hz)
            (norm_nonneg _) zero_le_one)
          hU_op (norm_nonneg _) (by positivity)
      _ = 4 / 3 := by ring
  have htr_eq : (blockResolvent B z * blockResolvent B z - m ^ 2 • 1).trace =
      -(2 * m ^ 3) * B.trace + ∑ k : n,
        (2 * m ^ 3 * ((hB.eigenvalues k : ℂ) - w)⁻¹ + m ^ 2 * ((hB.eigenvalues k : ℂ) - w)⁻¹ ^ 2) *
          (hB.eigenvalues k : ℂ) ^ 2 := by
    have h1 : (blockResolvent B z * blockResolvent B z - m ^ 2 • 1).trace =
        ∑ k : n, (((hB.eigenvalues k : ℂ) - w)⁻¹ ^ 2 - m ^ 2) := by
      rw [hM_s, hcmul, Matrix.trace_sub, htr_d, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hBtr : B.trace = ∑ k : n, (hB.eigenvalues k : ℂ) := by
      conv_lhs => rw [hB_s]
      exact htr_d _
    rw [h1, hBtr, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    set lam : ℂ := (hB.eigenvalues k : ℂ)
    set d : ℂ := (lam - w)⁻¹
    have hne : lam - w ≠ 0 := by
      intro h0; have him := congrArg Complex.im h0
      simp only [lam, sub_im, ofReal_im, zero_sub, zero_im, neg_eq_zero] at him; linarith
    have hd_id : d - m = -m * d * lam := by
      have h1' : (lam - w) * (d - m) = (lam - w) * (-m * d * lam) := by
        rw [mul_sub, mul_inv_cancel₀ hne]
        have : (lam - w) * (-m * d * lam) = -m * lam * ((lam - w) * d) := by ring
        rw [this, mul_inv_cancel₀ hne, mul_one]; linear_combination hq
      exact mul_left_cancel₀ hne h1'
    have h2 : d ^ 2 - m ^ 2 = 2 * m * (d - m) + (d - m) ^ 2 := by ring
    have h3 : d - m = -(m ^ 2) * lam + m ^ 2 * d * lam ^ 2 := by
      have := congrArg (fun t ↦ -m * lam * t) hd_id
      linear_combination hd_id + this
    rw [h2]; linear_combination 2 * m * h3 + (hd_id) * (d - m + (-m * d * lam))
  rw [htr_eq, norm_mul, norm_inv, Complex.norm_natCast]
  have hm1 : ‖m‖ ≤ 1 := (edge_norm_resolventTransform_semicircleReal_lt_one hz).le
  have htri : ‖-(2 * m ^ 3) * B.trace + ∑ k : n,
      (2 * m ^ 3 * ((hB.eigenvalues k : ℂ) - w)⁻¹ + m ^ 2 * ((hB.eigenvalues k : ℂ) - w)⁻¹ ^ 2) *
        (hB.eigenvalues k : ℂ) ^ 2‖ ≤
      2 * ∑ i : n, ‖B i i‖ + 12 * ∑ i : n, ∑ j : n, ‖B i j‖ ^ 2 := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_neg, norm_mul, Complex.norm_ofNat, norm_pow]
      have htrB : ‖B.trace‖ ≤ ∑ i : n, ‖B i i‖ := norm_sum_le _ _
      have h3 : ‖m‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg m) hm1
      nlinarith [norm_nonneg B.trace]
    · rw [← hBB_tr, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, norm_mul, norm_pow, norm_pow]
      have h1 : ‖m‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg m) hm1
      have h2 : ‖m‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg m) hm1
      have hd := hinv_le k
      have hd2 : ‖((hB.eigenvalues k : ℂ) - w)⁻¹‖ ^ 2 ≤ (4 / 3) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hd 2
      nlinarith [norm_nonneg ((hB.eigenvalues k : ℂ) - w)⁻¹]
  calc (Fintype.card n : ℝ)⁻¹ * _ ≤ (Fintype.card n : ℝ)⁻¹ *
        (2 * ∑ i : n, ‖B i i‖ + 12 * ∑ i : n, ∑ j : n, ‖B i j‖ ^ 2) :=
      mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = 2 * ((Fintype.card n : ℝ)⁻¹ * ∑ i : n, ‖B i i‖) +
        12 * ((Fintype.card n : ℝ)⁻¹ * ∑ i : n, ∑ j : n, ‖B i j‖ ^ 2) := by ring

/-- Lipschitz bound for `resolventTransform (semicircleReal 0 1)` on the upper half-plane. -/
theorem norm_resolventTransform_sub_le {z₁ z₂ : ℂ} (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im) :
    ‖resolventTransform (semicircleReal 0 1) z₁ - resolventTransform (semicircleReal 0 1) z₂‖ ≤
      ‖z₁ - z₂‖ / (z₁.im * z₂.im) := by
  set m₁ := resolventTransform (semicircleReal 0 1) z₁
  set m₂ := resolventTransform (semicircleReal 0 1) z₂
  have hq1 : m₁ * m₁ + z₁ * m₁ + 1 = 0 := by
    have h := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz₁
    rw [semicircleResidual_def] at h; simpa [m₁, sq] using h
  have hq2 : m₂ * m₂ + z₂ * m₂ + 1 = 0 := by
    have h := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz₂
    rw [semicircleResidual_def] at h; simpa [m₂, sq] using h
  have hdiff : (m₁ - m₂) * (m₁ + m₂ + z₁) = -(z₁ - z₂) * m₂ := by linear_combination hq1 - hq2
  have hden : z₁.im ≤ ‖m₁ + m₂ + z₁‖ := by
    have hm1 : 0 < m₁.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz₁
    have hm2 : 0 < m₂.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz₂
    exact (show z₁.im ≤ (m₁ + m₂ + z₁).im by simp only [add_im]; linarith).trans
      ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hm2_le : ‖m₂‖ ≤ 1 / z₂.im := by
    have hq2' : m₂ * (z₂ + m₂) = -1 := by linear_combination hq2
    have hnorm : (1 : ℝ) = ‖m₂‖ * ‖z₂ + m₂‖ := by rw [← norm_mul, hq2', norm_neg, norm_one]
    have him2 : z₂.im ≤ ‖z₂ + m₂‖ := by
      have hm2p : 0 < m₂.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz₂
      exact (show z₂.im ≤ (z₂ + m₂).im by simp only [add_im]; linarith).trans
        ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    rw [le_div_iff₀ hz₂]; nlinarith [norm_nonneg m₂]
  have hmul : ‖m₁ - m₂‖ * z₁.im ≤ ‖z₁ - z₂‖ * (1 / z₂.im) := by
    calc ‖m₁ - m₂‖ * z₁.im ≤ ‖m₁ - m₂‖ * ‖m₁ + m₂ + z₁‖ :=
          mul_le_mul_of_nonneg_left hden (norm_nonneg _)
      _ = ‖-(z₁ - z₂) * m₂‖ := by rw [← norm_mul, hdiff]
      _ = ‖z₁ - z₂‖ * ‖m₂‖ := by rw [norm_mul, norm_neg]
      _ ≤ ‖z₁ - z₂‖ * (1 / z₂.im) := mul_le_mul_of_nonneg_left hm2_le (norm_nonneg _)
  rw [le_div_iff₀ (mul_pos hz₁ hz₂)]
  have h2 := mul_le_mul_of_nonneg_right hmul hz₂.le
  rw [mul_assoc, mul_assoc, one_div, inv_mul_cancel₀ hz₂.ne', mul_one] at h2
  exact h2

/-- Lipschitz bound on `blockResolvent B` for `‖B‖ ≤ 1 / 4`, `0 < z₁.im, z₂.im ≤ 2`. -/
theorem l2_opNorm_blockResolvent_sub_blockResolvent_le {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (hB_norm : ‖B‖ ≤ 1 / 4) {z₁ z₂ : ℂ}
    (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im) (hz₁2 : z₁.im ≤ 2) (hz₂2 : z₂.im ≤ 2) :
    ‖blockResolvent B z₁ - blockResolvent B z₂‖ ≤ 10 * ‖z₁ - z₂‖ / (z₁.im * z₂.im) := by
  set w₁ := z₁ + resolventTransform (semicircleReal 0 1) z₁
  set w₂ := z₂ + resolventTransform (semicircleReal 0 1) z₂
  have hw₁_im : 0 < w₁.im := by
    have hm1 : 0 < (resolventTransform (semicircleReal 0 1) z₁).im :=
      im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz₁
    simp only [w₁, add_im]; linarith
  have hw₂_im : 0 < w₂.im := by
    have hm2 : 0 < (resolventTransform (semicircleReal 0 1) z₂).im :=
      im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz₂
    simp only [w₂, add_im]; linarith
  have h1 : blockResolvent B z₁ - blockResolvent B z₂ =
      (w₁ - w₂) • (blockResolvent B z₁ * blockResolvent B z₂) := by
    rw [blockResolvent_def, blockResolvent_def]
    have hu1 := (Matrix.isUnit_iff_isUnit_det _).mp
      (hB.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hw₁_im.ne'))
    have hu2 := (Matrix.isUnit_iff_isUnit_det _).mp
      (hB.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hw₂_im.ne'))
    have hid : (B - w₁ • 1)⁻¹ - (B - w₂ • 1)⁻¹ =
        (B - w₁ • 1)⁻¹ * ((B - w₂ • 1) - (B - w₁ • 1)) * (B - w₂ • 1)⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu2,
        Matrix.mul_one, Matrix.nonsing_inv_mul _ hu1, Matrix.one_mul]
    rw [hid, show (B - w₂ • 1) - (B - w₁ • 1) = (w₁ - w₂) • (1 : Matrix n n ℂ) by
      rw [sub_smul]; abel, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [h1, norm_smul]
  have hpos : 0 < z₁.im * z₂.im := mul_pos hz₁ hz₂
  have hwdiff : ‖w₁ - w₂‖ ≤ (5 / (z₁.im * z₂.im)) * ‖z₁ - z₂‖ := by
    have : w₁ - w₂ = (z₁ - z₂) + (resolventTransform (semicircleReal 0 1) z₁ -
        resolventTransform (semicircleReal 0 1) z₂) := by dsimp only [w₁, w₂]; ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    have hm := norm_resolventTransform_sub_le hz₁ hz₂
    have h4 : z₁.im * z₂.im ≤ 4 := by nlinarith
    have hle1 : ‖z₁ - z₂‖ ≤ (4 / (z₁.im * z₂.im)) * ‖z₁ - z₂‖ := by
      have : (1 : ℝ) ≤ 4 / (z₁.im * z₂.im) := (le_div_iff₀ hpos).mpr (by linarith)
      nlinarith [norm_nonneg (z₁ - z₂)]
    have hsum : (4 / (z₁.im * z₂.im)) * ‖z₁ - z₂‖ + ‖z₁ - z₂‖ / (z₁.im * z₂.im) =
        (5 / (z₁.im * z₂.im)) * ‖z₁ - z₂‖ := by ring
    linarith
  have hprod : ‖blockResolvent B z₁ * blockResolvent B z₂‖ ≤ 16 / 9 := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    have hM1 := l2_opNorm_blockResolvent_le hB hB_norm hz₁
    have hM2 := l2_opNorm_blockResolvent_le hB hB_norm hz₂
    nlinarith [norm_nonneg (blockResolvent B z₁), norm_nonneg (blockResolvent B z₂)]
  calc ‖w₁ - w₂‖ * ‖blockResolvent B z₁ * blockResolvent B z₂‖
      ≤ ((5 / (z₁.im * z₂.im)) * ‖z₁ - z₂‖) * (16 / 9) :=
        mul_le_mul hwdiff hprod (norm_nonneg _) (by positivity)
    _ ≤ 10 * ‖z₁ - z₂‖ / (z₁.im * z₂.im) := by
        rw [le_div_iff₀ hpos]
        have h1 : (5 / (z₁.im * z₂.im) * ‖z₁ - z₂‖) * (16 / 9) * (z₁.im * z₂.im) =
            (80 / 9) * ‖z₁ - z₂‖ := by field_simp [hpos.ne']; ring
        rw [h1]; nlinarith [norm_nonneg (z₁ - z₂)]

/-! ### Section 2: Conditional block-quadratic and linear LDI tail bounds -/

/-- General Fubini conditioning helper on `Measure.pi ν`: if `Φ` depends only on coordinates
outside `S` and every fiber over `g₂` satisfying `Φ` has `Bad`-measure `≤ δ`, then
`(Measure.pi ν).real (Φ ∩ Bad) ≤ δ`. -/
theorem prob_inter_le_of_fiber {ι : Type*} [Fintype ι] [DecidableEq ι] {ν : ι → Measure ℝ}
    [∀ p, IsProbabilityMeasure (ν p)] (S : Finset ι) {Φ Bad : Set (ι → ℝ)}
    (hΦ_meas : MeasurableSet Φ) (hBad_meas : MeasurableSet Bad)
    (hΦ_indep : ∀ g g', (∀ p ∉ S, g p = g' p) → (g ∈ Φ ↔ g' ∈ Φ))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hfiber : ∀ g₂ : {p // p ∉ S} → ℝ,
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (· ∈ S)).symm (0, g₂) ∈ Φ) →
      (Measure.pi (fun p : {p // p ∈ S} ↦ ν p.val)).real
        {g₁ | (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (· ∈ S)).symm (g₁, g₂) ∈ Bad} ≤
        δ) :
    (Measure.pi ν).real (Φ ∩ Bad) ≤ δ := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (· ∈ S)
  have hmp := measurePreserving_piEquivPiSubtypeProd ν (· ∈ S)
  set P₁ := Measure.pi (fun p : {p // p ∈ S} ↦ ν p.val)
  set P₂ := Measure.pi (fun p : {p // p ∉ S} ↦ ν p.val)
  have hmeas_pre : MeasurableSet (e.symm ⁻¹' (Φ ∩ Bad)) :=
    e.symm.measurable (hΦ_meas.inter hBad_meas)
  have hrew : (Measure.pi ν) (Φ ∩ Bad) = (P₁.prod P₂) (e.symm ⁻¹' (Φ ∩ Bad)) := by
    have hmap := hmp.symm.map_eq
    rw [← hmap, Measure.map_apply e.symm.measurable (hΦ_meas.inter hBad_meas)]
    congr 2
    exact (Measure.pi_eq fun s _ ↦ by convert Measure.pi_pi (fun p : ↥S ↦ ν p.val) s).symm
  have hswap : (P₁.prod P₂) (e.symm ⁻¹' (Φ ∩ Bad)) =
      ∫⁻ g₂, P₁ {g₁ | e.symm (g₁, g₂) ∈ Φ ∩ Bad} ∂P₂ := by
    rw [Measure.prod_apply_symm hmeas_pre]; rfl
  have hpt (g₂ : {p // p ∉ S} → ℝ) : P₁ {g₁ | e.symm (g₁, g₂) ∈ Φ ∩ Bad} ≤ ENNReal.ofReal δ := by
    by_cases hφ : e.symm (0, g₂) ∈ Φ
    · calc P₁ {g₁ | e.symm (g₁, g₂) ∈ Φ ∩ Bad} ≤ P₁ {g₁ | e.symm (g₁, g₂) ∈ Bad} :=
            measure_mono fun _ h ↦ h.2
        _ = ENNReal.ofReal (P₁.real {g₁ | e.symm (g₁, g₂) ∈ Bad}) :=
            (ENNReal.ofReal_toReal (measure_ne_top P₁ _)).symm
        _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (hfiber g₂ hφ)
    · have hempty : {g₁ | e.symm (g₁, g₂) ∈ Φ ∩ Bad} = ∅ := by
        ext g₁; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        intro h; apply hφ
        refine (hΦ_indep (e.symm (g₁, g₂)) (e.symm (0, g₂)) fun p hp ↦ ?_).mp h.1
        simp [e, hp]
      rw [hempty, measure_empty]; exact bot_le
  have hle : (Measure.pi ν) (Φ ∩ Bad) ≤ ENNReal.ofReal δ := by
    rw [hrew, hswap]
    exact (lintegral_mono hpt).trans_eq (by simp)
  rw [Measure.real, ← ENNReal.toReal_ofReal hδ]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- Coordinate set `rowCutCoords C` of all pairs `(a, k)` and `(k, a)` with `a ∈ C, k ∉ C`. -/
def rowCutCoords {N : ℕ} (C : Finset (Fin N)) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p : Fin N × Fin N ↦ (p.1 ∈ C ∧ p.2 ∉ C) ∨ (p.1 ∉ C ∧ p.2 ∈ C)

/-- Membership in `rowCutCoords C`. -/
@[simp] theorem mem_rowCutCoords_iff {N : ℕ} (C : Finset (Fin N)) (p : Fin N × Fin N) :
    p ∈ rowCutCoords C ↔ (p.1 ∈ C ∧ p.2 ∉ C) ∨ (p.1 ∉ C ∧ p.2 ∈ C) := by
  simp [rowCutCoords]

/-- The minor submatrix `(E.mat g)_{Cᶜ, Cᶜ}` depends only on coordinates outside
`rowCutCoords C`. -/
theorem mat_submatrix_compl_eq_of_eq_compl {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (C : Finset (Fin N))
    {g g' : Fin N × Fin N → ℝ} (heq : ∀ p ∉ rowCutCoords C, g p = g' p) :
    (E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
      (Subtype.val : {k // k ∉ C} → Fin N) =
      (E.mat g').submatrix (Subtype.val : {k // k ∉ C} → Fin N)
        (Subtype.val : {k // k ∉ C} → Fin N) := by
  ext a b
  simp only [Matrix.submatrix_apply, E.mat_def, Matrix.add_apply]; congr 1
  have h1 : (a.val, b.val) ∉ rowCutCoords C := by simp [a.property, b.property]
  have h2 : (b.val, a.val) ∉ rowCutCoords C := by simp [a.property, b.property]
  have h3 : (a.val, a.val) ∉ rowCutCoords C := by simp [a.property]
  rw [hermOfCoord_def, hermOfCoord_def, heq _ h1, heq _ h2, heq _ h3]

private lemma continuous_hermOfCoord_apply {N : ℕ} (u v : Fin N) :
    Continuous (fun g : Fin N × Fin N → ℝ ↦ hermOfCoord g u v) := by
  have heq : (fun g : Fin N × Fin N → ℝ ↦ hermOfCoord g u v) = fun g ↦
      if u < v then (g (u, v) : ℂ) + Complex.I * (g (v, u) : ℂ)
      else if u = v then (g (u, u) : ℂ)
      else (g (v, u) : ℂ) - Complex.I * (g (u, v) : ℂ) := funext fun g ↦ by
    rw [hermOfCoord_def]; split_ifs <;> apply Complex.ext <;> simp
  rw [heq]; split_ifs
  · exact (Complex.continuous_ofReal.comp (continuous_apply _)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply _)))
  · exact Complex.continuous_ofReal.comp (continuous_apply _)
  · exact (Complex.continuous_ofReal.comp (continuous_apply _)).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply _)))

/-- On the cut fiber, off-block Hermitian entries `C × Cᶜ` are mutually independent. -/
theorem iIndepFun_hermOfCoord_cut {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (C : Finset (Fin N))
    (g₂ : {p // p ∉ rowCutCoords C} → ℝ) :
    iIndepFun (fun (q : {a // a ∈ C} × {k // k ∉ C}) (g₁ : {p // p ∈ rowCutCoords C} → ℝ) ↦
        hermOfCoord ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N × Fin N ↦ ℝ)
          (· ∈ rowCutCoords C)).symm (g₁, g₂)) q.1.val q.2.val)
      (Measure.pi (fun p : {p // p ∈ rowCutCoords C} ↦ E.ν p.val)) := by
  let _ := E.hν_prob
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N × Fin N ↦ ℝ) (· ∈ rowCutCoords C)
  set P₁ := Measure.pi (fun p : {p // p ∈ rowCutCoords C} ↦ E.ν p.val)
  have hpi : iIndepFun (fun (p : {p // p ∈ rowCutCoords C}) (g₁ : {p // p ∈ rowCutCoords C} → ℝ) ↦
      g₁ p) P₁ :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  let mk1 (q : {a // a ∈ C} × {k // k ∉ C}) : {p // p ∈ rowCutCoords C} :=
    ⟨(q.1.val, q.2.val), (mem_rowCutCoords_iff C _).mpr (Or.inl ⟨q.1.property, q.2.property⟩)⟩
  let mk2 (q : {a // a ∈ C} × {k // k ∉ C}) : {p // p ∈ rowCutCoords C} :=
    ⟨(q.2.val, q.1.val), (mem_rowCutCoords_iff C _).mpr (Or.inr ⟨q.2.property, q.1.property⟩)⟩
  let S (q : {a // a ∈ C} × {k // k ∉ C}) : Finset {p // p ∈ rowCutCoords C} := {mk1 q, mk2 q}
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro q₁ q₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro x hx1 hx2
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2; apply hne
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
    · exact Prod.ext (Subtype.ext (Prod.mk.inj (Subtype.mk.inj h)).1)
        (Subtype.ext (Prod.mk.inj (Subtype.mk.inj h)).2)
    · exact absurd ((Prod.mk.inj (Subtype.mk.inj h)).1 ▸ q₁.1.property) q₂.2.property
    · exact absurd ((Prod.mk.inj (Subtype.mk.inj h)).1 ▸ q₂.1.property) q₁.2.property
    · exact Prod.ext (Subtype.ext (Prod.mk.inj (Subtype.mk.inj h)).2)
        (Subtype.ext (Prod.mk.inj (Subtype.mk.inj h)).1)
  let φ (q : {a // a ∈ C} × {k // k ∉ C}) (u : S q → ℝ) : ℂ :=
    if q.1.val < q.2.val then (u ⟨mk1 q, by simp [S]⟩ : ℂ) +
        Complex.I * (u ⟨mk2 q, by simp [S]⟩ : ℂ)
    else (u ⟨mk2 q, by simp [S]⟩ : ℂ) - Complex.I * (u ⟨mk1 q, by simp [S]⟩ : ℂ)
  refine ((hpi.finsets_comp (fun p ↦ (measurable_pi_apply p).aemeasurable) S hdisj).comp
    φ fun q ↦ by
      dsimp only [φ]; split_ifs
      · exact (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply _)).add
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply _)))
      · exact (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply _)).sub
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
            (measurable_pi_apply _)))).congr
    fun q ↦ .of_forall fun g₁ ↦ ?_
  dsimp only [Function.comp_def, φ]
  have hne : q.1.val ≠ q.2.val := fun heq ↦ q.2.property (heq ▸ q.1.property)
  have hm1 : e.symm (g₁, g₂) (q.1.val, q.2.val) = g₁ (mk1 q) := by
    change (if h : (q.1.val, q.2.val) ∈ rowCutCoords C then g₁ ⟨(q.1.val, q.2.val), h⟩
      else g₂ ⟨(q.1.val, q.2.val), h⟩) = g₁ (mk1 q)
    rw [dite_eq_left (mk1 q).property]
  have hm2 : e.symm (g₁, g₂) (q.2.val, q.1.val) = g₁ (mk2 q) := by
    change (if h : (q.2.val, q.1.val) ∈ rowCutCoords C then g₁ ⟨(q.2.val, q.1.val), h⟩
      else g₂ ⟨(q.2.val, q.1.val), h⟩) = g₁ (mk2 q)
    rw [dite_eq_left (mk2 q).property]
  change (if q.1.val < q.2.val then (g₁ (mk1 q) : ℂ) + Complex.I * (g₁ (mk2 q) : ℂ)
    else (g₁ (mk2 q) : ℂ) - Complex.I * (g₁ (mk1 q) : ℂ)) =
      hermOfCoord (e.symm (g₁, g₂)) q.1.val q.2.val
  rw [hermOfCoord_def]
  by_cases hlt : q.1.val < q.2.val
  · rw [ite_eq_left hlt, ite_eq_left hlt]; apply Complex.ext <;> simp [hm1, hm2]
  · rw [ite_eq_right hlt, ite_eq_right hlt, ite_eq_right hne]; apply Complex.ext <;> simp [hm1, hm2]

private lemma integrable_pow_of_ae_abs_le {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {f : α → ℝ} {B : ℝ} (hf : Measurable f)
    (hb : ∀ᵐ x ∂P, |f x| ≤ B) (k : ℕ) : Integrable (fun x ↦ f x ^ k) P :=
  Integrable.of_bound (hf.pow_const k).aestronglyMeasurable (B ^ k)
    (hb.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx k)

/-- Moment and support bounds for `hermOfCoord (e.symm (g₁, g₂)) a k` on the cut fiber when
`a ∈ comp E.T i` and `k ∉ comp E.T i`. -/
theorem hermOfCoord_cut_moments {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {i : Fin N}
    (g₂ : {p // p ∉ rowCutCoords (comp E.T i)} → ℝ)
    {a k : Fin N} (ha : a ∈ comp E.T i) (hk : k ∉ comp E.T i) :
    let C := comp E.T i
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N × Fin N ↦ ℝ) (· ∈ rowCutCoords C)
    let P₁ := Measure.pi (fun p : {p // p ∈ rowCutCoords C} ↦ E.ν p.val)
    let X := fun g₁ ↦ hermOfCoord (e.symm (g₁, g₂)) a k
    Measurable X ∧ (∫ g₁, X g₁ ∂P₁ = 0) ∧
    (∀ᵐ g₁ ∂P₁, ‖X g₁‖ ≤ 3 * (N : ℝ) ^ (-stage2OffExp ε)) ∧
    (∫ g₁, ‖X g₁‖ ^ 2 ∂P₁ = (∫ x, x ^ 2 ∂(E.ν (a, k))) + ∫ x, x ^ 2 ∂(E.ν (k, a))) ∧
    (∫ g₁, ‖X g₁‖ ^ 2 ∂P₁ ≤ 2 * C_v / N) ∧
    (|∫ g₁, ‖X g₁‖ ^ 2 ∂P₁ - E.s a k| ≤ 2 * C_v * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4)) ∧
    (∫ g₁, ‖X g₁‖ ^ 4 ∂P₁ ≤ 4 * C_4 / (N : ℝ) ^ 2) := by
  let _ := E.hν_prob
  intro C e P₁ X
  have heq_rel := equivalence_twoStepAdj_of_goodGraph E.hT
  have hne : a ≠ k := fun h ↦ hk (h ▸ ha)
  have hnot_adj : ¬ twoStepAdj E.T a k := fun hak ↦ hk (by
    rw [comp_def, Finset.mem_filter] at ha ⊢; exact ⟨Finset.mem_univ _, heq_rel.trans ha.2 hak⟩)
  have hnot_bc1 : (a, k) ∉ blockCoords E.T := fun hbc ↦
    hnot_adj (twoStepAdj_of_mem_blockCoords hbc)
  have hnot_bc2 : (k, a) ∉ blockCoords E.T := fun hbc ↦
    hnot_adj (heq_rel.symm (twoStepAdj_of_mem_blockCoords hbc))
  set p1 : {p // p ∈ rowCutCoords C} := ⟨(a, k), (mem_rowCutCoords_iff C _).mpr (Or.inl ⟨ha, hk⟩)⟩
  set p2 : {p // p ∈ rowCutCoords C} := ⟨(k, a), (mem_rowCutCoords_iff C _).mpr (Or.inr ⟨hk, ha⟩)⟩
  have hmp1 := measurePreserving_eval (fun p : {p // p ∈ rowCutCoords C} ↦ E.ν p.val) p1
  have hmp2 := measurePreserving_eval (fun p : {p // p ∈ rowCutCoords C} ↦ E.ν p.val) p2
  have hX_eq (g₁ : {p // p ∈ rowCutCoords C} → ℝ) :
      X g₁ = if a < k then ⟨g₁ p1, g₁ p2⟩ else ⟨g₁ p2, -g₁ p1⟩ := by
    have hm1 : e.symm (g₁, g₂) (a, k) = g₁ p1 := by
      change (if h : (a, k) ∈ rowCutCoords C then g₁ ⟨(a, k), h⟩ else g₂ ⟨(a, k), h⟩) = g₁ p1
      rw [dite_eq_left p1.property]
    have hm2 : e.symm (g₁, g₂) (k, a) = g₁ p2 := by
      change (if h : (k, a) ∈ rowCutCoords C then g₁ ⟨(k, a), h⟩ else g₂ ⟨(k, a), h⟩) = g₁ p2
      rw [dite_eq_left p2.property]
    dsimp only [X]; rw [hermOfCoord_def, ite_eq_right hne]; split_ifs <;> simp [hm1, hm2]
  have hX_meas : Measurable X := by
    have : X = fun g₁ ↦ if a < k then (g₁ p1 : ℂ) + Complex.I * (g₁ p2 : ℂ)
        else (g₁ p2 : ℂ) - Complex.I * (g₁ p1 : ℂ) := funext fun g₁ ↦ by
      rw [hX_eq]; split_ifs <;> apply Complex.ext <;> simp
    rw [this]; split_ifs
    · exact (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply p1)).add
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply p2)))
    · exact (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply p2)).sub
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply p1)))
  have hbdd1 : ∀ᵐ g₁ ∂P₁, |g₁ p1| ≤ 2 * (N : ℝ) ^ (-stage2OffExp ε) :=
    hmp1.quasiMeasurePreserving.ae (by
      simpa [stage2Cutoff_def, hne] using E.hν_bdd (a, k) hnot_bc1)
  have hbdd2 : ∀ᵐ g₁ ∂P₁, |g₁ p2| ≤ 2 * (N : ℝ) ^ (-stage2OffExp ε) :=
    hmp2.quasiMeasurePreserving.ae (by
      simpa [stage2Cutoff_def, hne.symm] using E.hν_bdd (k, a) hnot_bc2)
  have hX_norm_sq (g₁ : {p // p ∈ rowCutCoords C} → ℝ) : ‖X g₁‖ ^ 2 = g₁ p1 ^ 2 + g₁ p2 ^ 2 := by
    rw [hX_eq]; split_ifs <;> (rw [Complex.sq_norm, Complex.normSq_apply]; ring)
  have hX_bdd : ∀ᵐ g₁ ∂P₁, ‖X g₁‖ ≤ 3 * (N : ℝ) ^ (-stage2OffExp ε) := by
    filter_upwards [hbdd1, hbdd2] with g₁ h1 h2
    have hnn : 0 ≤ (N : ℝ) ^ (-stage2OffExp ε) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hsq1 : g₁ p1 ^ 2 ≤ (2 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hsq2 : g₁ p2 ^ 2 ≤ (2 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by rw [hX_norm_sq g₁]; nlinarith)
  have hint_g1 := (integrable_pow_of_ae_abs_le (measurable_pi_apply p1) hbdd1 1).congr
    (.of_forall fun _ ↦ pow_one _)
  have hint_g2 := (integrable_pow_of_ae_abs_le (measurable_pi_apply p2) hbdd2 1).congr
    (.of_forall fun _ ↦ pow_one _)
  have hint_sq1 := integrable_pow_of_ae_abs_le (measurable_pi_apply p1) hbdd1 2
  have hint_sq2 := integrable_pow_of_ae_abs_le (measurable_pi_apply p2) hbdd2 2
  have hint_p4_1 := integrable_pow_of_ae_abs_le (measurable_pi_apply p1) hbdd1 4
  have hint_p4_2 := integrable_pow_of_ae_abs_le (measurable_pi_apply p2) hbdd2 4
  have hmap_pow (p : {p // p ∈ rowCutCoords C}) (n : ℕ) :
      ∫ g₁, g₁ p ^ n ∂P₁ = ∫ x, x ^ n ∂(E.ν p.val) := by
    have hmp := measurePreserving_eval (fun q : {q // q ∈ rowCutCoords C} ↦ E.ν q.val) p
    exact (integral_map (measurable_pi_apply p).aemeasurable
      (continuous_pow n).aestronglyMeasurable).symm.trans (by rw [hmp.map_eq])
  have hzero1 : ∫ g₁, g₁ p1 ∂P₁ = 0 := by
    simpa only [pow_one] using
      (hmap_pow p1 1).trans (by simpa only [pow_one] using E.hν_zero (a, k))
  have hzero2 : ∫ g₁, g₁ p2 ∂P₁ = 0 := by
    simpa only [pow_one] using
      (hmap_pow p2 1).trans (by simpa only [pow_one] using E.hν_zero (k, a))
  have hX_zero : ∫ g₁, X g₁ ∂P₁ = 0 := by
    have hsplit : ∀ g₁, X g₁ = if a < k then
        Complex.ofRealCLM (g₁ p1) + Complex.I * Complex.ofRealCLM (g₁ p2)
      else Complex.ofRealCLM (g₁ p2) - Complex.I * Complex.ofRealCLM (g₁ p1) := fun g₁ ↦ by
      rw [hX_eq]; split_ifs <;> apply Complex.ext <;> simp
    simp_rw [hsplit]; split_ifs
    · rw [integral_add (Complex.ofRealCLM.integrable_comp hint_g1)
        ((Complex.ofRealCLM.integrable_comp hint_g2).const_mul _),
        integral_const_mul, Complex.ofRealCLM.integral_comp_comm hint_g1,
        Complex.ofRealCLM.integral_comp_comm hint_g2]; simp [hzero1, hzero2]
    · rw [integral_sub (Complex.ofRealCLM.integrable_comp hint_g2)
        ((Complex.ofRealCLM.integrable_comp hint_g1).const_mul _),
        integral_const_mul, Complex.ofRealCLM.integral_comp_comm hint_g1,
        Complex.ofRealCLM.integral_comp_comm hint_g2]; simp [hzero1, hzero2]
  have hsq_int : ∫ g₁, ‖X g₁‖ ^ 2 ∂P₁ = (∫ x, x ^ 2 ∂(E.ν (a, k))) + ∫ x, x ^ 2 ∂(E.ν (k, a)) := by
    simp_rw [hX_norm_sq]
    rw [integral_add hint_sq1 hint_sq2, hmap_pow p1 2, hmap_pow p2 2]
  have hX_var : ∫ g₁, ‖X g₁‖ ^ 2 ∂P₁ ≤ 2 * C_v / N := by
    rw [hsq_int]
    exact (add_le_add (E.hν_var (a, k)) (E.hν_var (k, a))).trans_eq (by ring)
  have hX_match : |∫ g₁, ‖X g₁‖ ^ 2 ∂P₁ - E.s a k| ≤
      2 * C_v * (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4) := by
    rw [hsq_int, show (∫ x, x ^ 2 ∂E.ν (a, k)) + (∫ x, x ^ 2 ∂E.ν (k, a)) - E.s a k =
      ((∫ x, x ^ 2 ∂E.ν (a, k)) - E.s a k / 2) + ((∫ x, x ^ 2 ∂E.ν (k, a)) - E.s k a / 2) by
      rw [E.hs_symm k a]; ring]
    exact (abs_add_le _ _).trans (by
      linarith [E.hν_match (a, k) hnot_bc1 hne, E.hν_match (k, a) hnot_bc2 hne.symm])
  have hX_fourth : ∫ g₁, ‖X g₁‖ ^ 4 ∂P₁ ≤ 4 * C_4 / (N : ℝ) ^ 2 := by
    have hle : ∀ g₁, ‖X g₁‖ ^ 4 ≤ 2 * g₁ p1 ^ 4 + 2 * g₁ p2 ^ 4 := fun g₁ ↦ by
      rw [show ‖X g₁‖ ^ 4 = (‖X g₁‖ ^ 2) ^ 2 by ring, hX_norm_sq g₁]
      nlinarith [sq_nonneg (g₁ p1 ^ 2 - g₁ p2 ^ 2)]
    have hint4 := integrable_pow_of_ae_abs_le hX_meas.norm (hX_bdd.mono fun _ h ↦ by
      rwa [abs_of_nonneg (norm_nonneg _)]) 4
    calc ∫ g₁, ‖X g₁‖ ^ 4 ∂P₁ ≤ ∫ g₁, (2 * g₁ p1 ^ 4 + 2 * g₁ p2 ^ 4) ∂P₁ :=
          integral_mono hint4 ((hint_p4_1.const_mul 2).add (hint_p4_2.const_mul 2)) hle
      _ = 2 * (∫ x, x ^ 4 ∂(E.ν (a, k))) + 2 * (∫ x, x ^ 4 ∂(E.ν (k, a))) := by
          rw [integral_add (hint_p4_1.const_mul 2) (hint_p4_2.const_mul 2),
            integral_const_mul, integral_const_mul, hmap_pow p1 4, hmap_pow p2 4]
      _ ≤ 4 * C_4 / (N : ℝ) ^ 2 :=
          (add_le_add (mul_le_mul_of_nonneg_left (E.hν_fourth (a, k)) zero_le_two)
            (mul_le_mul_of_nonneg_left (E.hν_fourth (k, a)) zero_le_two)).trans_eq (by ring)
  exact ⟨hX_meas, hX_zero, hX_bdd, hsq_int, hX_var, hX_match, hX_fourth⟩

/-- Minor-resolvent regularity event `MinorBdd E z C I_G M_G`. -/
def MinorBdd {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (z : ℂ) (C : Finset (Fin N))
    (I_G M_G : ℝ) : Set (Fin N × Fin N → ℝ) :=
  {g | let R := ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
        (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹
    (∀ k : {k // k ∉ C}, (R k k).im ≤ I_G) ∧ (∀ k l : {k // k ∉ C}, ‖R k l‖ ≤ M_G)}

/-- Membership in `MinorBdd`. -/
@[simp] theorem mem_minorBdd_iff {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (z : ℂ) (C : Finset (Fin N))
    (I_G M_G : ℝ) (g : Fin N × Fin N → ℝ) :
    g ∈ MinorBdd E z C I_G M_G ↔
      (∀ k : {k // k ∉ C}, (((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
        (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k k).im ≤ I_G) ∧
      (∀ k l : {k // k ∉ C}, ‖((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
        (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k l‖ ≤ M_G) := by rfl

/-- Continuity of the minor resolvent entry map when `z.im ≠ 0`. -/
theorem continuous_minorResolvent_apply {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ} (hz : z.im ≠ 0)
    (C : Finset (Fin N)) (k l : {k // k ∉ C}) :
    Continuous (fun g : Fin N × Fin N → ℝ ↦ ((E.mat g).submatrix
      (Subtype.val : {k // k ∉ C} → Fin N) (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k l) :=
  by
  have hmat : Continuous (fun g : Fin N × Fin N → ℝ ↦ (E.mat g).submatrix
      (Subtype.val : {k // k ∉ C} → Fin N) (Subtype.val : {k // k ∉ C} → Fin N) - z • 1) := by
    refine Continuous.sub ?_ continuous_const
    refine continuous_matrix fun a b ↦ ?_
    simp only [Matrix.submatrix_apply, E.mat_def, Matrix.add_apply]
    exact (continuous_hermOfCoord_apply a.val b.val).add continuous_const
  have hdet : ∀ g, IsUnit (((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
      (Subtype.val : {k // k ∉ C} → Fin N) - z • 1).det) := fun g ↦
    (Matrix.isUnit_iff_isUnit_det _).mp
      (((E.isHermitian_mat g).submatrix _).isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hadj : Continuous (fun g : Fin N × Fin N → ℝ ↦ ((E.mat g).submatrix
      (Subtype.val : {k // k ∉ C} → Fin N) (Subtype.val : {k // k ∉ C} → Fin N) -
        z • 1).adjugate) :=
    continuous_matrix fun a b ↦ by
      simp only [Matrix.adjugate_apply]
      refine (continuous_matrix fun r c ↦ ?_).matrix_det
      simp only [Matrix.updateRow_apply]
      split_ifs
      · exact continuous_const
      · exact (continuous_apply c).comp ((continuous_apply r).comp hmat)
  have hinv : Continuous (fun g : Fin N × Fin N → ℝ ↦ ((E.mat g).submatrix
      (Subtype.val : {k // k ∉ C} → Fin N) (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹) := by
    have hfun : (fun g ↦ ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
        (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹) =
        fun g ↦ (((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
          (Subtype.val : {k // k ∉ C} → Fin N) - z • 1).det)⁻¹ •
          ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
            (Subtype.val : {k // k ∉ C} → Fin N) - z • 1).adjugate := funext fun g ↦ by
      rw [Matrix.inv_def, Ring.inverse_of_isUnit (hdet g), Units.val_inv_eq_inv_val]
      simp [IsUnit.unit_spec]
    rw [hfun]
    exact (hmat.matrix_det.inv₀ fun g ↦ (hdet g).ne_zero).smul hadj
  exact (continuous_apply l).comp ((continuous_apply k).comp hinv)

/-- `MinorBdd E z C I_G M_G` is measurable when `z.im ≠ 0`. -/
theorem measurableSet_minorBdd {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ} (hz : z.im ≠ 0)
    (C : Finset (Fin N)) (I_G M_G : ℝ) : MeasurableSet (MinorBdd E z C I_G M_G) := by
  have h1 : MeasurableSet {g : Fin N × Fin N → ℝ | ∀ k : {k // k ∉ C},
      (((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
        (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k k).im ≤ I_G} := by
    have : {g : Fin N × Fin N → ℝ | ∀ k : {k // k ∉ C}, (((E.mat g).submatrix
        (Subtype.val : {k // k ∉ C} → Fin N) (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹
          k k).im ≤ I_G} = ⋂ k : {k // k ∉ C}, {g | (((E.mat g).submatrix
            (Subtype.val : {k // k ∉ C} → Fin N) (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹
              k k).im ≤ I_G} := by ext g; simp
    rw [this]; exact MeasurableSet.iInter fun k ↦ measurableSet_le
      (Complex.continuous_im.comp (continuous_minorResolvent_apply E hz C k k)).measurable
      measurable_const
  have h2 : MeasurableSet {g : Fin N × Fin N → ℝ | ∀ k l : {k // k ∉ C},
      ‖((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
        (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k l‖ ≤ M_G} := by
    have : {g : Fin N × Fin N → ℝ | ∀ k l : {k // k ∉ C}, ‖((E.mat g).submatrix
        (Subtype.val : {k // k ∉ C} → Fin N) (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹
          k l‖ ≤ M_G} = ⋂ k : {k // k ∉ C}, ⋂ l : {k // k ∉ C}, {g | ‖((E.mat g).submatrix
            (Subtype.val : {k // k ∉ C} → Fin N) (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹
              k l‖ ≤ M_G} := by ext g; simp
    rw [this]; exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun l ↦ measurableSet_le
      (continuous_norm.comp (continuous_minorResolvent_apply E hz C k l)).measurable
      measurable_const
  exact h1.inter h2

private lemma prob_minorBdd_cut_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ} (hz : z.im ≠ 0)
    (C : Finset (Fin N)) (I_G M_G δ : ℝ) (hδ : 0 ≤ δ) {Bad : Set (Fin N × Fin N → ℝ)}
    (hBad : MeasurableSet Bad)
    (hfiber : ∀ g₂ : {p // p ∉ rowCutCoords C} → ℝ,
      let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N × Fin N ↦ ℝ)
        (· ∈ rowCutCoords C)
      let R : Matrix {k // k ∉ C} {k // k ∉ C} ℂ :=
        ((E.mat (e.symm (0, g₂))).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
          (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹
      (∀ k, (R k k).im ≤ I_G) → (∀ k l, ‖R k l‖ ≤ M_G) →
      (∀ g₁ : {p // p ∈ rowCutCoords C} → ℝ, ((E.mat (e.symm (g₁, g₂))).submatrix
        (Subtype.val : {k // k ∉ C} → Fin N) (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ = R) →
      (Measure.pi (fun p : {p // p ∈ rowCutCoords C} ↦ E.ν p.val)).real
        {g₁ | e.symm (g₁, g₂) ∈ Bad} ≤ δ) :
    (Measure.pi E.ν).real (MinorBdd E z C I_G M_G ∩ Bad) ≤ δ := by
  let _ := E.hν_prob
  refine prob_inter_le_of_fiber (rowCutCoords C) (measurableSet_minorBdd E hz C I_G M_G) hBad
    (fun g g' heq ↦ by simp only [mem_minorBdd_iff, mat_submatrix_compl_eq_of_eq_compl E C heq])
    hδ fun g₂ hg₂ ↦ ?_
  refine hfiber g₂ hg₂.1 hg₂.2 fun g₁ ↦ ?_
  congr 2; refine mat_submatrix_compl_eq_of_eq_compl E C fun p hp ↦ ?_
  simp [hp]

private lemma iIndepFun_hermOfCoord_cut_row {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (C : Finset (Fin N))
    (g₂ : {p // p ∉ rowCutCoords C} → ℝ) {a : Fin N} (ha : a ∈ C) :
    iIndepFun (fun (k : {k // k ∉ C}) (g₁ : {p // p ∈ rowCutCoords C} → ℝ) ↦
        hermOfCoord ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N × Fin N ↦ ℝ)
          (· ∈ rowCutCoords C)).symm (g₁, g₂)) a k.val)
      (Measure.pi (fun p : {p // p ∈ rowCutCoords C} ↦ E.ν p.val)) :=
  (iIndepFun_hermOfCoord_cut E C g₂).precomp
    (g := fun k : {k // k ∉ C} ↦ ((⟨a, ha⟩ : {u // u ∈ C}), k)) fun _ _ h ↦
      (Prod.mk.inj h).2

/-- Conditional LDI tail bound for the off-diagonal linear form
`∑_{k ∉ C} hermOfCoord g a k * G^{(C)}_{k, j}` (`a ∈ C = comp E.T i`, `j ∉ C`). -/
theorem prob_offdiag_linear_bad_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ} (hz : 0 < z.im)
    {i a j : Fin N} (ha : a ∈ comp E.T i) (hj : j ∉ comp E.T i)
    {I_G M_G t : ℝ} (hM : 0 ≤ M_G) (ht : 0 < t) {m : ℕ} (hm : 1 ≤ m) :
    let C := comp E.T i
    (Measure.pi E.ν).real (MinorBdd E z C I_G M_G ∩ {g |
      t < ‖∑ k : {k // k ∉ C}, hermOfCoord g a k.val *
        ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
          (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k ⟨j, hj⟩‖}) ≤
      (8 * (m : ℝ) * (Real.sqrt (2 * C_v * I_G / (N * z.im)) +
        3 * (N : ℝ) ^ (-stage2OffExp ε) * M_G) / t) ^ (2 * m) := by
  let _ := E.hν_prob
  intro C
  refine prob_minorBdd_cut_le E hz.ne' C I_G M_G _ (by positivity)
    (measurableSet_lt measurable_const (continuous_norm.measurable.comp
      (Finset.measurable_sum _ fun k _ ↦ (continuous_hermOfCoord_apply a k.val).measurable.mul
        (continuous_minorResolvent_apply E hz.ne' C k ⟨j, hj⟩).measurable)))
    fun g₂ hR_im hR_bdd hR_eq ↦ ?_
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N × Fin N ↦ ℝ) (· ∈ rowCutCoords C)
  let R := ((E.mat (e.symm (0, g₂))).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
    (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹
  set P₁ := Measure.pi (fun p : {p // p ∈ rowCutCoords C} ↦ E.ν p.val)
  have hset : {g₁ | e.symm (g₁, g₂) ∈ {g | t < ‖∑ k : {k // k ∉ C}, hermOfCoord g a k.val *
      ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
        (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k ⟨j, hj⟩‖}} =
      {g₁ | t < ‖∑ k : {k // k ∉ C}, R k ⟨j, hj⟩ * hermOfCoord (e.symm (g₁, g₂)) a k.val‖} := by
    ext g₁; change (t < ‖∑ k : {k // k ∉ C}, hermOfCoord (e.symm (g₁, g₂)) a k.val *
      ((E.mat (e.symm (g₁, g₂))).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
        (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k ⟨j, hj⟩‖) ↔ _
    refine iff_of_eq (congrArg (t < ‖·‖) (Finset.sum_congr rfl fun k _ ↦ ?_))
    rw [congrFun (congrFun (hR_eq g₁) k) ⟨j, hj⟩, mul_comm]
  rw [hset]
  have hmom (k : {k // k ∉ C}) := hermOfCoord_cut_moments E g₂ ha k.property
  have hprob := prob_linear_gt_le (iIndepFun_hermOfCoord_cut_row E C g₂ ha)
    (fun k ↦ (hmom k).1) (fun k ↦ (hmom k).2.1)
    (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg N) _))
    (fun k ↦ (hmom k).2.2.1) (Real.sqrt_nonneg (2 * C_v / N))
    (fun k ↦ by
      rw [Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) E.hC_v.le) (Nat.cast_nonneg N))]
      exact (hmom k).2.2.2.2.1)
    hM (fun k ↦ hR_bdd k ⟨j, hj⟩) hm ht
  have hward : ∑ k : {k // k ∉ C}, ‖R k ⟨j, hj⟩‖ ^ 2 ≤ I_G / z.im := by
    have hAherm := (E.isHermitian_mat (e.symm (0, g₂))).submatrix
      (Subtype.val : {k // k ∉ C} → Fin N)
    exact (sum_norm_inv_sub_smul_one_col_sq hAherm hz.ne' ⟨j, hj⟩).le.trans
      (div_le_div_of_nonneg_right (hR_im ⟨j, hj⟩) hz.le)
  have hinner : Real.sqrt (2 * C_v / N) * Real.sqrt (∑ k : {k // k ∉ C}, ‖R k ⟨j, hj⟩‖ ^ 2) ≤
      Real.sqrt (2 * C_v * I_G / (N * z.im)) :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hward) (Real.sqrt_nonneg _)).trans_eq (by
      rw [← Real.sqrt_mul (div_nonneg (mul_nonneg (by norm_num) E.hC_v.le) (Nat.cast_nonneg N)),
        div_mul_div_comm])
  exact hprob.trans (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add hinner le_rfl) (by positivity)) ht.le) _)

/-- Conditional LDI tail bound for the `M₂`-linear term
`∑_{k ∉ C} hermOfCoord g a k * (G^{(C)} *ᵥ (E.M₂)_{Cᶜ, b}) k` (`a, b ∈ C = comp E.T i`). -/
theorem prob_block_linear_M2_bad_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ} (hz : 0 < z.im)
    {i a b : Fin N} (ha : a ∈ comp E.T i) (hb : b ∈ comp E.T i)
    {I_G M_G t : ℝ} (hI : 0 ≤ I_G) (ht : 0 < t) {m : ℕ} (hm : 1 ≤ m) :
    let C := comp E.T i
    (Measure.pi E.ν).real (MinorBdd E z C I_G M_G ∩ {g |
      t < ‖∑ k : {k // k ∉ C}, hermOfCoord g a k.val *
        ∑ l : {l // l ∉ C}, ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
          (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k l * E.M₂ l.val b‖}) ≤
      (8 * (m : ℝ) * (Real.sqrt (2 * C_v * C_M * I_G / ((N : ℝ) ^ 2 * z.im)) +
        3 * (N : ℝ) ^ (-stage2OffExp ε) * Real.sqrt (C_M * I_G / ((N : ℝ) ^ 2 * z.im))) / t) ^
        (2 * m) := by
  let _ := E.hν_prob
  intro C
  refine prob_minorBdd_cut_le E hz.ne' C I_G M_G _ (by positivity)
    (measurableSet_lt measurable_const (continuous_norm.measurable.comp
      (Finset.measurable_sum _ fun k _ ↦ (continuous_hermOfCoord_apply a k.val).measurable.mul
        (Finset.measurable_sum _ fun l _ ↦
          (continuous_minorResolvent_apply E hz.ne' C k l).measurable.mul measurable_const))))
    fun g₂ hR_im _hR_bdd hR_eq ↦ ?_
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N × Fin N ↦ ℝ) (· ∈ rowCutCoords C)
  let R := ((E.mat (e.symm (0, g₂))).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
    (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹
  set P₁ := Measure.pi (fun p : {p // p ∈ rowCutCoords C} ↦ E.ν p.val)
  let w (k : {k // k ∉ C}) : ℂ := ∑ l : {l // l ∉ C}, R k l * E.M₂ l.val b
  have hset : {g₁ | e.symm (g₁, g₂) ∈ {g | t < ‖∑ k : {k // k ∉ C}, hermOfCoord g a k.val *
      ∑ l : {l // l ∉ C}, ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
        (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k l * E.M₂ l.val b‖}} =
      {g₁ | t < ‖∑ k : {k // k ∉ C}, w k * hermOfCoord (e.symm (g₁, g₂)) a k.val‖} := by
    ext g₁; change (t < ‖∑ k : {k // k ∉ C}, hermOfCoord (e.symm (g₁, g₂)) a k.val *
      ∑ l : {l // l ∉ C}, ((E.mat (e.symm (g₁, g₂))).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
        (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k l * E.M₂ l.val b‖) ↔ _
    refine iff_of_eq (congrArg (t < ‖·‖) (Finset.sum_congr rfl fun k _ ↦ ?_))
    rw [mul_comm]; congr 1
    exact Finset.sum_congr rfl fun l _ ↦ by rw [congrFun (congrFun (hR_eq g₁) k) l]
  rw [hset]
  have hmom (k : {k // k ∉ C}) := hermOfCoord_cut_moments E g₂ ha k.property
  have hM2_sq : ∑ l : {l // l ∉ C}, ‖E.M₂ l.val b‖ ^ 2 ≤ C_M / (N : ℝ) ^ 2 := by
    have hsub : ∑ l : {l // l ∉ C}, ‖E.M₂ l.val b‖ ^ 2 = ∑ l ∈ Cᶜ, ‖E.M₂ b l‖ ^ 2 := by
      rw [← Finset.sum_coe_sort Cᶜ]
      refine Finset.sum_bij (fun l _ ↦ ⟨l.val, Finset.mem_compl.mpr l.property⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun y _ ↦ ⟨⟨y.val, Finset.mem_compl.mp y.property⟩, Finset.mem_univ _, rfl⟩) fun l _ ↦ ?_
      have hsym := congrFun (congrFun E.hM₂_herm.eq b) l.val
      rw [Matrix.conjTranspose_apply] at hsym; rw [← hsym, norm_star]
    rw [hsub]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ Finset.mem_erase.mpr
      ⟨fun hlb ↦ Finset.mem_compl.mp hl (hlb ▸ hb), Finset.mem_univ l⟩)
      (fun _ _ _ ↦ sq_nonneg _)).trans (E.hM₂_row b)
  have hAherm := (E.isHermitian_mat (e.symm (0, g₂))).submatrix
    (Subtype.val : {k // k ∉ C} → Fin N)
  have hw_pt (k : {k // k ∉ C}) : ‖w k‖ ≤ Real.sqrt (C_M * I_G / ((N : ℝ) ^ 2 * z.im)) := by
    have h1 := norm_res_mulVec_apply_le hAherm hz hM2_sq hI hR_im k
    simpa [w, R, Matrix.mulVec, dotProduct, div_mul_div_comm] using h1
  have hw_l2 : ∑ k : {k // k ∉ C}, ‖w k‖ ^ 2 ≤ C_M * I_G / ((N : ℝ) * z.im) := by
    have hcard : (Fintype.card {k // k ∉ C} : ℝ) ≤ N := by
      have hle : Fintype.card {k // k ∉ C} ≤ Fintype.card (Fin N) := Fintype.card_subtype_le _
      rw [Fintype.card_fin] at hle; exact_mod_cast hle
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
    calc ∑ k : {k // k ∉ C}, ‖w k‖ ^ 2
        ≤ (Fintype.card {k // k ∉ C} : ℝ) * (C_M / (N : ℝ) ^ 2) * (I_G / z.im) := by
          simpa [w, R, Matrix.mulVec, dotProduct] using
            sum_norm_res_mulVec_sq_le hAherm hz hM2_sq hI hR_im
      _ ≤ (N : ℝ) * (C_M / (N : ℝ) ^ 2) * (I_G / z.im) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard
            (div_nonneg E.hC_M.le (sq_nonneg _))) (div_nonneg hI hz.le)
      _ = C_M * I_G / ((N : ℝ) * z.im) := by field_simp [hNpos.ne', hz.ne']
  have hprob := prob_linear_gt_le (iIndepFun_hermOfCoord_cut_row E C g₂ ha)
    (fun k ↦ (hmom k).1) (fun k ↦ (hmom k).2.1)
    (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg N) _))
    (fun k ↦ (hmom k).2.2.1) (Real.sqrt_nonneg (2 * C_v / N))
    (fun k ↦ by
      rw [Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) E.hC_v.le) (Nat.cast_nonneg N))]
      exact (hmom k).2.2.2.2.1)
    (Real.sqrt_nonneg _) hw_pt hm ht
  have hinner : Real.sqrt (2 * C_v / N) * Real.sqrt (∑ k : {k // k ∉ C}, ‖w k‖ ^ 2) ≤
      Real.sqrt (2 * C_v * C_M * I_G / ((N : ℝ) ^ 2 * z.im)) :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hw_l2) (Real.sqrt_nonneg _)).trans_eq (by
      rw [← Real.sqrt_mul (div_nonneg (mul_nonneg (by norm_num) E.hC_v.le) (Nat.cast_nonneg N)),
        div_mul_div_comm]; congr 1; ring)
  exact hprob.trans (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add hinner le_rfl) (by positivity)) ht.le) _)

/-- Conditional LDI tail bound for the off-diagonal block quadratic form (`a, b ∈ C = comp E.T i`).
-/
theorem prob_block_offdiag_quad_bad_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ} (hz : 0 < z.im)
    {i a b : Fin N} (ha : a ∈ comp E.T i) (hb : b ∈ comp E.T i)
    {I_G M_G t : ℝ} (hI : 0 ≤ I_G) (hM : 0 ≤ M_G) (ht : 0 < t) {r : ℕ} (hr : 1 ≤ r) :
    let C := comp E.T i
    (Measure.pi E.ν).real (MinorBdd E z C I_G M_G ∩ {g |
      t < ‖∑ k : {k // k ∉ C}, ∑ l : {l // l ∉ C},
        (if a = b ∧ k = l then (0 : ℂ) else
          ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
            (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k l) *
        hermOfCoord g a k.val * star (hermOfCoord g b l.val)‖}) ≤
      (quadLdiConst r * quadLdiScale (Real.sqrt (2 * C_v / N)) (3 * (N : ℝ) ^ (-stage2OffExp ε))
        (Real.sqrt ((N : ℝ) * I_G / z.im)) (Real.sqrt (I_G / z.im))
        (Real.sqrt (I_G / z.im)) M_G / t) ^ (2 ^ r) := by
  let _ := E.hν_prob
  intro C
  have hb_nn : 0 ≤ 3 * (N : ℝ) ^ (-stage2OffExp ε) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hQ_nn : 0 ≤ quadLdiScale (Real.sqrt (2 * C_v / N)) (3 * (N : ℝ) ^ (-stage2OffExp ε))
      (Real.sqrt ((N : ℝ) * I_G / z.im)) (Real.sqrt (I_G / z.im))
      (Real.sqrt (I_G / z.im)) M_G :=
    quadLdiScale_nonneg (Real.sqrt_nonneg _) hb_nn (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hM
  have hδ_nn : 0 ≤ (quadLdiConst r * quadLdiScale (Real.sqrt (2 * C_v / N))
      (3 * (N : ℝ) ^ (-stage2OffExp ε)) (Real.sqrt ((N : ℝ) * I_G / z.im))
      (Real.sqrt (I_G / z.im)) (Real.sqrt (I_G / z.im)) M_G / t) ^ (2 ^ r) :=
    pow_nonneg (div_nonneg (mul_nonneg (quadLdiConst_pos r).le hQ_nn) ht.le) _
  refine prob_minorBdd_cut_le E hz.ne' C I_G M_G _ hδ_nn
    (measurableSet_lt measurable_const (continuous_norm.measurable.comp
      (Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun l _ ↦
        have hB_m : Measurable (fun g : Fin N × Fin N → ℝ ↦
            if a = b ∧ k = l then (0 : ℂ) else ((E.mat g).submatrix
              (Subtype.val : {k // k ∉ C} → Fin N) (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹
                k l) := by
          split_ifs
          · exact measurable_const
          · exact (continuous_minorResolvent_apply E hz.ne' C k l).measurable
        (hB_m.mul (continuous_hermOfCoord_apply a k.val).measurable).mul
          (continuous_star.measurable.comp (continuous_hermOfCoord_apply b l.val).measurable))))
    fun g₂ hR_im hR_bdd hR_eq ↦ ?_
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N × Fin N ↦ ℝ) (· ∈ rowCutCoords C)
  let R := ((E.mat (e.symm (0, g₂))).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
    (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹
  set P₁ := Measure.pi (fun p : {p // p ∈ rowCutCoords C} ↦ E.ν p.val)
  have hAherm := (E.isHermitian_mat (e.symm (0, g₂))).submatrix
    (Subtype.val : {k // k ∉ C} → Fin N)
  have hrow_ward (k : {k // k ∉ C}) : ∑ l : {l // l ∉ C}, ‖R k l‖ ^ 2 ≤ I_G / z.im := by
    rw [sum_norm_inv_sub_smul_one_row_sq hAherm hz.ne' k]
    exact div_le_div_of_nonneg_right (hR_im k) hz.le
  have hcol_ward (l : {l // l ∉ C}) : ∑ k : {k // k ∉ C}, ‖R k l‖ ^ 2 ≤ I_G / z.im := by
    rw [sum_norm_inv_sub_smul_one_col_sq hAherm hz.ne' l]
    exact div_le_div_of_nonneg_right (hR_im l) hz.le
  have hfrob : ∑ k : {k // k ∉ C}, ∑ l : {l // l ∉ C}, ‖R k l‖ ^ 2 ≤ (N : ℝ) * I_G / z.im := by
    have hcard : (Fintype.card {k // k ∉ C} : ℝ) ≤ N := by
      have hle : Fintype.card {k // k ∉ C} ≤ Fintype.card (Fin N) := Fintype.card_subtype_le _
      rw [Fintype.card_fin] at hle; exact_mod_cast hle
    calc ∑ k : {k // k ∉ C}, ∑ l : {l // l ∉ C}, ‖R k l‖ ^ 2
        ≤ ∑ _k : {k // k ∉ C}, (I_G / z.im) := Finset.sum_le_sum fun k _ ↦ hrow_ward k
      _ = (Fintype.card {k // k ∉ C} : ℝ) * (I_G / z.im) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (I_G / z.im) := mul_le_mul_of_nonneg_right hcard (div_nonneg hI hz.le)
      _ = (N : ℝ) * I_G / z.im := by ring
  have hF_sq : (Real.sqrt ((N : ℝ) * I_G / z.im)) ^ 2 = (N : ℝ) * I_G / z.im :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (Nat.cast_nonneg N) hI) hz.le)
  have hR_sq : (Real.sqrt (I_G / z.im)) ^ 2 = I_G / z.im :=
    Real.sq_sqrt (div_nonneg hI hz.le)
  by_cases hab : a = b
  · subst hab
    let B (k l : {k // k ∉ C}) : ℂ := if k = l then 0 else R k l
    have hset : {g₁ | e.symm (g₁, g₂) ∈ {g | t < ‖∑ k : {k // k ∉ C}, ∑ l : {l // l ∉ C},
        (if a = a ∧ k = l then (0 : ℂ) else ((E.mat g).submatrix
          (Subtype.val : {k // k ∉ C} → Fin N) (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹
            k l) * hermOfCoord g a k.val * star (hermOfCoord g a l.val)‖}} =
        {g₁ | t < ‖∑ k : {k // k ∉ C}, ∑ l : {l // l ∉ C},
          B k l * hermOfCoord (e.symm (g₁, g₂)) a k.val *
            star (hermOfCoord (e.symm (g₁, g₂)) a l.val)‖} := by
      ext g₁; change (t < ‖∑ k : {k // k ∉ C}, ∑ l : {l // l ∉ C},
        (if a = a ∧ k = l then (0 : ℂ) else ((E.mat (e.symm (g₁, g₂))).submatrix
          (Subtype.val : {k // k ∉ C} → Fin N) (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹
            k l) * hermOfCoord (e.symm (g₁, g₂)) a k.val *
              star (hermOfCoord (e.symm (g₁, g₂)) a l.val)‖) ↔ _
      refine iff_of_eq (congrArg (t < ‖·‖) (Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun l _ ↦ ?_))
      rw [congrFun (congrFun (hR_eq g₁) k) l]
      by_cases hkl : k = l
      · simp [B, hkl]
      · dsimp only [B]; rw [ite_eq_right (fun h ↦ hkl h.2), ite_eq_right hkl]
    rw [hset]
    have hmom (k : {k // k ∉ C}) := hermOfCoord_cut_moments E g₂ ha k.property
    have hB_le (k l : {k // k ∉ C}) : ‖B k l‖ ^ 2 ≤ ‖R k l‖ ^ 2 := by
      dsimp only [B]; split_ifs <;> simp
    exact prob_quad_gt_le (iIndepFun_hermOfCoord_cut_row E C g₂ ha)
      (fun k ↦ (hmom k).1) (fun k ↦ (hmom k).2.1) hb_nn
      (fun k ↦ (hmom k).2.2.1) (Real.sqrt_nonneg (2 * C_v / N)) (fun k ↦ by
        rw [Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) E.hC_v.le) (Nat.cast_nonneg N))]
        exact (hmom k).2.2.2.2.1)
      (fun k ↦ by simp [B]) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hM
      ((Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hB_le k l).trans
        (hfrob.trans_eq hF_sq.symm))
      (fun k ↦ (Finset.sum_le_sum fun l _ ↦ hB_le k l).trans ((hrow_ward k).trans_eq hR_sq.symm))
      (fun l ↦ (Finset.sum_le_sum fun k _ ↦ hB_le k l).trans ((hcol_ward l).trans_eq hR_sq.symm))
      (fun k l ↦ by
        dsimp only [B]; split_ifs
        · rw [norm_zero]; exact hM
        · exact hR_bdd k l) hr ht
  · let ι := {k // k ∉ C} ⊕ {l // l ∉ C}
    let Z (u : ι) (g₁ : {p // p ∈ rowCutCoords C} → ℝ) : ℂ := match u with
      | Sum.inl k => hermOfCoord (e.symm (g₁, g₂)) a k.val
      | Sum.inr l => hermOfCoord (e.symm (g₁, g₂)) b l.val
    let B (u v : ι) : ℂ := match u, v with
      | Sum.inl k, Sum.inr l => R k l
      | _, _ => 0
    have hset : {g₁ | e.symm (g₁, g₂) ∈ {g | t < ‖∑ k : {k // k ∉ C}, ∑ l : {l // l ∉ C},
        (if a = b ∧ k = l then (0 : ℂ) else ((E.mat g).submatrix
          (Subtype.val : {k // k ∉ C} → Fin N) (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹
            k l) * hermOfCoord g a k.val * star (hermOfCoord g b l.val)‖}} =
        {g₁ | t < ‖∑ u : ι, ∑ v : ι, B u v * Z u g₁ * star (Z v g₁)‖} := by
      ext g₁; change (t < ‖∑ k : {k // k ∉ C}, ∑ l : {l // l ∉ C},
        (if a = b ∧ k = l then (0 : ℂ) else ((E.mat (e.symm (g₁, g₂))).submatrix
          (Subtype.val : {k // k ∉ C} → Fin N) (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹
            k l) * hermOfCoord (e.symm (g₁, g₂)) a k.val *
              star (hermOfCoord (e.symm (g₁, g₂)) b l.val)‖) ↔ _
      refine iff_of_eq (congrArg (t < ‖·‖) ?_)
      simp only [ι, Fintype.sum_sum_type, B, Z, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
        rw [congrFun (congrFun (hR_eq g₁) k) l, ite_eq_right (fun h ↦ hab h.1)]
    rw [hset]
    let φ : ι → {x // x ∈ C} × {k // k ∉ C} := fun u ↦ match u with
      | Sum.inl k => (⟨a, ha⟩, k)
      | Sum.inr l => (⟨b, hb⟩, l)
    have hφ_inj : Function.Injective φ := fun u₁ u₂ h ↦ by
      cases u₁ <;> cases u₂
      · exact congrArg Sum.inl (Prod.mk.inj h).2
      · exact absurd (Subtype.mk.inj (Prod.mk.inj h).1) hab
      · exact absurd (Subtype.mk.inj (Prod.mk.inj h).1).symm hab
      · exact congrArg Sum.inr (Prod.mk.inj h).2
    have hindep : iIndepFun Z P₁ :=
      ((iIndepFun_hermOfCoord_cut E C g₂).precomp (g := φ) hφ_inj).congr fun u ↦
        .of_forall fun g₁ ↦ by cases u <;> rfl
    have hmomA (k : {k // k ∉ C}) := hermOfCoord_cut_moments E g₂ ha k.property
    have hmomB (l : {l // l ∉ C}) := hermOfCoord_cut_moments E g₂ hb l.property
    exact prob_quad_gt_le hindep
      (fun u ↦ by cases u with | inl k => exact (hmomA k).1 | inr l => exact (hmomB l).1)
      (fun u ↦ by cases u with | inl k => exact (hmomA k).2.1 | inr l => exact (hmomB l).2.1)
      hb_nn
      (fun u ↦ by cases u with | inl k => exact (hmomA k).2.2.1 | inr l => exact (hmomB l).2.2.1)
      (Real.sqrt_nonneg (2 * C_v / N))
      (fun u ↦ by
        rw [Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) E.hC_v.le) (Nat.cast_nonneg N))]
        cases u with | inl k => exact (hmomA k).2.2.2.2.1 | inr l => exact (hmomB l).2.2.2.2.1)
      (fun u ↦ by cases u <;> rfl) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) hM
      (by simp only [ι, Fintype.sum_sum_type, B, norm_zero, zero_pow two_ne_zero,
            Finset.sum_const_zero, add_zero, zero_add]; exact hfrob.trans_eq hF_sq.symm)
      (fun u ↦ by
        cases u with
        | inl k =>
          simp only [ι, Fintype.sum_sum_type, B, norm_zero, zero_pow two_ne_zero,
            Finset.sum_const_zero, zero_add]; exact (hrow_ward k).trans_eq hR_sq.symm
        | inr l =>
          simp only [ι, B, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero]
          exact sq_nonneg _)
      (fun v ↦ by
        cases v with
        | inl k =>
          simp only [ι, B, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero]
          exact sq_nonneg _
        | inr l =>
          simp only [ι, Fintype.sum_sum_type, B, norm_zero, zero_pow two_ne_zero,
            Finset.sum_const_zero, add_zero]; exact (hcol_ward l).trans_eq hR_sq.symm)
      (fun u v ↦ by
        cases u with
        | inl k =>
          cases v with
          | inl _ => dsimp only [B]; rw [norm_zero]; exact hM
          | inr l => exact hR_bdd k l
        | inr _ => dsimp only [B]; rw [norm_zero]; exact hM) hr ht

/-- Conditional LDI tail bound for the centered diagonal quadratic sum
`∑_{k ∉ C} G^{(C)}_{kk} * (‖X_{ak}‖^2 - E[‖X_{ak}‖^2])` (`a ∈ C = comp E.T i`). -/
theorem prob_block_diag_quad_bad_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ} (hz : 0 < z.im)
    {i a : Fin N} (ha : a ∈ comp E.T i) {I_G M_G t : ℝ} (hM : 0 ≤ M_G) (ht : 0 < t)
    {m : ℕ} (hm : 1 ≤ m) :
    let C := comp E.T i
    (Measure.pi E.ν).real (MinorBdd E z C I_G M_G ∩ {g |
      t < ‖∑ k : {k // k ∉ C}, ((E.mat g).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
        (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k k *
        ((‖hermOfCoord g a k.val‖ ^ 2 -
          ((∫ x, x ^ 2 ∂(E.ν (a, k.val))) + ∫ x, x ^ 2 ∂(E.ν (k.val, a))) : ℝ) : ℂ)‖}) ≤
      (8 * (m : ℝ) * (2 * Real.sqrt C_4 * M_G / Real.sqrt N +
        18 * (N : ℝ) ^ (-2 * stage2OffExp ε) * M_G) / t) ^ (2 * m) := by
  let _ := E.hν_prob
  intro C
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  refine prob_minorBdd_cut_le E hz.ne' C I_G M_G _ (by positivity)
    (measurableSet_lt measurable_const (continuous_norm.measurable.comp
      (Finset.measurable_sum _ fun k _ ↦
        (continuous_minorResolvent_apply E hz.ne' C k k).measurable.mul
          (Complex.continuous_ofReal.measurable.comp
            ((((continuous_norm.comp (continuous_hermOfCoord_apply a k.val)).pow 2).measurable).sub
              measurable_const)))))
    fun g₂ _hR_im hR_bdd hR_eq ↦ ?_
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N × Fin N ↦ ℝ) (· ∈ rowCutCoords C)
  let R := ((E.mat (e.symm (0, g₂))).submatrix (Subtype.val : {k // k ∉ C} → Fin N)
    (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹
  set P₁ := Measure.pi (fun p : {p // p ∈ rowCutCoords C} ↦ E.ν p.val)
  let μk (k : {k // k ∉ C}) : ℝ := (∫ x, x ^ 2 ∂(E.ν (a, k.val))) + ∫ x, x ^ 2 ∂(E.ν (k.val, a))
  let Y (k : {k // k ∉ C}) (g₁ : {p // p ∈ rowCutCoords C} → ℝ) : ℂ :=
    ((‖hermOfCoord (e.symm (g₁, g₂)) a k.val‖ ^ 2 - μk k : ℝ) : ℂ)
  have hset : {g₁ | e.symm (g₁, g₂) ∈ {g | t < ‖∑ k : {k // k ∉ C}, ((E.mat g).submatrix
      (Subtype.val : {k // k ∉ C} → Fin N) (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k k *
      ((‖hermOfCoord g a k.val‖ ^ 2 - μk k : ℝ) : ℂ)‖}} =
      {g₁ | t < ‖∑ k : {k // k ∉ C}, R k k * Y k g₁‖} := by
    ext g₁; change (t < ‖∑ k : {k // k ∉ C}, ((E.mat (e.symm (g₁, g₂))).submatrix
      (Subtype.val : {k // k ∉ C} → Fin N) (Subtype.val : {k // k ∉ C} → Fin N) - z • 1)⁻¹ k k *
      ((‖hermOfCoord (e.symm (g₁, g₂)) a k.val‖ ^ 2 - μk k : ℝ) : ℂ)‖) ↔ _
    refine iff_of_eq (congrArg (t < ‖·‖) (Finset.sum_congr rfl fun k _ ↦ ?_))
    rw [congrFun (congrFun (hR_eq g₁) k) k]
  rw [hset]
  have hindep_Y : iIndepFun Y P₁ :=
    (iIndepFun_hermOfCoord_cut_row E C g₂ ha).comp (fun k w ↦ ((‖w‖ ^ 2 - μk k : ℝ) : ℂ)) fun _ ↦
      Complex.continuous_ofReal.measurable.comp ((continuous_norm.pow 2).measurable.sub
        measurable_const)
  have hmom (k : {k // k ∉ C}) := hermOfCoord_cut_moments E g₂ ha k.property
  have hY_meas (k : {k // k ∉ C}) : Measurable (Y k) :=
    Complex.continuous_ofReal.measurable.comp (((hmom k).1.norm.pow_const 2).sub measurable_const)
  have hint_sq (k : {k // k ∉ C}) :
      Integrable (fun g₁ ↦ ‖hermOfCoord (e.symm (g₁, g₂)) a k.val‖ ^ 2) P₁ :=
    integrable_pow_of_ae_abs_le (hmom k).1.norm
      ((hmom k).2.2.1.mono fun _ h ↦ by rwa [abs_of_nonneg (norm_nonneg _)]) 2
  have hint_4 (k : {k // k ∉ C}) :
      Integrable (fun g₁ ↦ ‖hermOfCoord (e.symm (g₁, g₂)) a k.val‖ ^ 4) P₁ :=
    integrable_pow_of_ae_abs_le (hmom k).1.norm
      ((hmom k).2.2.1.mono fun _ h ↦ by rwa [abs_of_nonneg (norm_nonneg _)]) 4
  have hmu_eq (k : {k // k ∉ C}) :
      ∫ g₁, ‖hermOfCoord (e.symm (g₁, g₂)) a k.val‖ ^ 2 ∂P₁ = μk k := (hmom k).2.2.2.1
  have hY_zero (k : {k // k ∉ C}) : ∫ g₁, Y k g₁ ∂P₁ = 0 := by
    have hsub : Integrable (fun g₁ ↦ ‖hermOfCoord (e.symm (g₁, g₂)) a k.val‖ ^ 2 - μk k) P₁ :=
      (hint_sq k).sub (integrable_const (μk k))
    have hr := Complex.ofRealCLM.integral_comp_comm hsub
    change ∫ g₁, Complex.ofRealCLM (‖hermOfCoord (e.symm (g₁, g₂)) a k.val‖ ^ 2 - μk k) ∂P₁ = 0
    rw [hr, integral_sub (hint_sq k) (integrable_const _), integral_const, probReal_univ, one_smul,
      hmu_eq k, sub_self, map_zero]
  have hμk_le (k : {k // k ∉ C}) : 0 ≤ μk k ∧ μk k ≤ 9 * (N : ℝ) ^ (-2 * stage2OffExp ε) := by
    refine ⟨add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _), ?_⟩
    rw [← hmu_eq k]
    calc ∫ g₁, ‖hermOfCoord (e.symm (g₁, g₂)) a k.val‖ ^ 2 ∂P₁
        ≤ ∫ _g₁, (3 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2 ∂P₁ :=
          integral_mono_ae (hint_sq k) (integrable_const _)
            ((hmom k).2.2.1.mono fun _ h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2)
      _ = 9 * (N : ℝ) ^ (-2 * stage2OffExp ε) := by
          rw [integral_const, probReal_univ, one_smul, mul_pow,
            ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]; norm_num; ring_nf
  have hY_bdd (k : {k // k ∉ C}) : ∀ᵐ g₁ ∂P₁, ‖Y k g₁‖ ≤ 18 * (N : ℝ) ^ (-2 * stage2OffExp ε) := by
    filter_upwards [(hmom k).2.2.1] with g₁ h1
    dsimp only [Y]; rw [Complex.norm_real, Real.norm_eq_abs]
    have hsq : ‖hermOfCoord (e.symm (g₁, g₂)) a k.val‖ ^ 2 ≤
        9 * (N : ℝ) ^ (-2 * stage2OffExp ε) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]; norm_num; ring_nf
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hμk_le k).1]; linarith [(hμk_le k).2])
  have hY_var (k : {k // k ∉ C}) : ∫ g₁, ‖Y k g₁‖ ^ 2 ∂P₁ ≤ (2 * Real.sqrt C_4 / N) ^ 2 := by
    have hexp : ∀ g₁, ‖Y k g₁‖ ^ 2 = ‖hermOfCoord (e.symm (g₁, g₂)) a k.val‖ ^ 4 -
        2 * μk k * ‖hermOfCoord (e.symm (g₁, g₂)) a k.val‖ ^ 2 + μk k ^ 2 := fun g₁ ↦ by
      dsimp only [Y]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    simp_rw [hexp]
    have hsub : Integrable (fun g₁ ↦ ‖hermOfCoord (e.symm (g₁, g₂)) a k.val‖ ^ 4 -
        2 * μk k * ‖hermOfCoord (e.symm (g₁, g₂)) a k.val‖ ^ 2) P₁ :=
      (hint_4 k).sub ((hint_sq k).const_mul _)
    rw [integral_add hsub (integrable_const _),
      integral_sub (hint_4 k) ((hint_sq k).const_mul _), integral_const_mul, hmu_eq k,
      integral_const, probReal_univ, one_smul]
    have h4 : ∫ g₁, ‖hermOfCoord (e.symm (g₁, g₂)) a k.val‖ ^ 4 ∂P₁ ≤ 4 * C_4 / (N : ℝ) ^ 2 :=
      (hmom k).2.2.2.2.2.2
    have hsq : (2 * Real.sqrt C_4 / N) ^ 2 = 4 * C_4 / (N : ℝ) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt E.hC_4.le]; ring
    rw [hsq]; nlinarith [sq_nonneg (μk k)]
  have hprob := prob_linear_gt_le hindep_Y hY_meas hY_zero (by positivity) hY_bdd
    (by positivity) hY_var hM (fun k ↦ hR_bdd k k) hm ht
  have hsum_R : ∑ k : {k // k ∉ C}, ‖R k k‖ ^ 2 ≤ (N : ℝ) * M_G ^ 2 := by
    have hcard : (Fintype.card {k // k ∉ C} : ℝ) ≤ N := by
      have hle : Fintype.card {k // k ∉ C} ≤ Fintype.card (Fin N) := Fintype.card_subtype_le _
      rw [Fintype.card_fin] at hle; exact_mod_cast hle
    calc ∑ k : {k // k ∉ C}, ‖R k k‖ ^ 2 ≤ ∑ _k : {k // k ∉ C}, M_G ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hR_bdd k k) 2
      _ = (Fintype.card {k // k ∉ C} : ℝ) * M_G ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * M_G ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  have hinner : (2 * Real.sqrt C_4 / N) * Real.sqrt (∑ k : {k // k ∉ C}, ‖R k k‖ ^ 2) ≤
      2 * Real.sqrt C_4 * M_G / Real.sqrt N := by
    calc (2 * Real.sqrt C_4 / N) * Real.sqrt (∑ k : {k // k ∉ C}, ‖R k k‖ ^ 2)
        ≤ (2 * Real.sqrt C_4 / N) * Real.sqrt ((N : ℝ) * M_G ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_R) (by positivity)
      _ = 2 * Real.sqrt C_4 * M_G / Real.sqrt N := by
          rw [Real.sqrt_mul hNpos.le, Real.sqrt_sq hM]
          have hsqrt_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
          field_simp [hNpos.ne', hsqrt_ne]; rw [Real.sq_sqrt hNpos.le]
  exact hprob.trans (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add hinner le_rfl) (by positivity)) ht.le) _)

end

end ProbabilityTheory
