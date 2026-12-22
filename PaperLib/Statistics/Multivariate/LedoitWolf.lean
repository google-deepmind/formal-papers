module
public import PaperLib.Statistics.HighDimensional.EmpiricalCovarianceConcentration
public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.Frobenius
/-! # Ledoit–Wolf Linear Covariance Shrinkage and Non-Asymptotic Risk Bounds
Population geometry, oracle risk minimization, plug-in estimation, positive definiteness, and
non-asymptotic finite-sample risk bounds (Ledoit and Wolf, *J. Multivariate Anal.* 88(2), 2004,
365–411), corresponding to.

## References

* Charlie Cowen-Breen, Alekh Agarwal, Stephen Bates, William W. Cohen, Jacob Eisenstein, et al.,
  *Multiple-Prediction-Powered Inference*, arXiv:2603.27414 (2026) (source licensed under CC BY
  4.0).
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory TauCeti WithLp
open scoped ENNReal Matrix NNReal RealInnerProductSpace
namespace ProbabilityTheory
/-! ### 1. Normalized Frobenius Geometry, Population Quantities, and Oracle Risk -/
section NormalizedFrobenius
variable {ι : Type*} [Fintype ι]
/-- Dimension-normalized squared Frobenius norm `p⁻¹ * ∑ i, ∑ j, (A i j) ^ 2` of a real matrix. -/
def normFrobSq (A : Matrix ι ι ℝ) : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ j : ι, (A i j) ^ 2

lemma normFrobSq_def (A : Matrix ι ι ℝ) :
    normFrobSq A = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ j : ι, (A i j) ^ 2 := by rfl

theorem normFrobSq_nonneg (A : Matrix ι ι ℝ) : 0 ≤ normFrobSq A := mul_nonneg (inv_nonneg.mpr
    (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma normFrobSq_eq_zero_iff [Nonempty ι] {A : Matrix ι ι ℝ} : normFrobSq A = 0 ↔ A = 0 :=
    by
  have hp : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero; refine
    ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ by simp [h, normFrobSq]⟩; have hs := (mul_eq_zero.mp
    h).resolve_left (inv_ne_zero hp); have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hs i (Finset.mem_univ i); exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j))

open scoped Matrix.Norms.Frobenius in
theorem normFrobSq_eq_frobenius_norm_sq (A : Matrix ι ι ℝ) : normFrobSq A = (Fintype.card ι : ℝ)⁻¹ *
    ‖A‖ ^ 2 := by
  rw [normFrobSq, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp_rw [sq]
open scoped Matrix.Norms.L2Operator
private lemma l2_opNorm_sq_le_sum_sq_aux [DecidableEq ι] (A : Matrix ι ι ℝ) : ‖A‖ ^ 2 ≤ ∑ i : ι, ∑ j
    : ι, (A i j) ^ 2 := by
  have hsum : 0 ≤ ∑ i : ι, ∑ j : ι, (A i j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun
    _ _ ↦ sq_nonneg _
  have hle : ‖A‖ ≤ Real.sqrt (∑ i : ι, ∑ j : ι, (A i j) ^ 2) := by
    rw [Matrix.l2_opNorm_def]; set L := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := ι) (n := ι)).trans
      LinearMap.toContinuousLinearMap A; refine ContinuousLinearMap.opNorm_le_bound L
      (Real.sqrt_nonneg _) fun x ↦ le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg
      x)); rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hsum, EuclideanSpace.norm_sq_eq,
      Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_; have hv : (L x).ofLp i = ∑ j : ι, A i
      j * x.ofLp j :=
      (by simp [L, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]); rw [hv,
      Real.norm_eq_abs, sq_abs]; exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j)
      (fun j ↦ x.ofLp j)).trans_eq (by simp [Real.norm_eq_abs, sq_abs])
  exact (pow_le_pow_left₀ (norm_nonneg A) hle 2).trans_eq (Real.sq_sqrt hsum)

theorem l2_opNorm_le_sqrt_card_mul_normFrobSq [DecidableEq ι] (A : Matrix ι ι ℝ) : ‖A‖ ≤ Real.sqrt
    ((Fintype.card ι : ℝ) * normFrobSq A) := by
  rw [← Real.sqrt_sq (norm_nonneg A)]; refine Real.sqrt_le_sqrt ?_; rcases isEmpty_or_nonempty ι
    with _ | _
  · simp [Subsingleton.elim A 0, normFrobSq]
  · rw [normFrobSq, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
      one_mul]; exact l2_opNorm_sq_le_sum_sq_aux A

/-- Population Ledoit–Wolf isotropic scale `m = tr(M) / p`. -/
def ledoitWolfScale (M : Matrix ι ι ℝ) : ℝ := M.trace / (Fintype.card ι : ℝ)

lemma ledoitWolfScale_def (M : Matrix ι ι ℝ) :
    ledoitWolfScale M = M.trace / (Fintype.card ι : ℝ) := by rfl

private lemma ledoitWolfScale_sub (A B : Matrix ι ι ℝ) : ledoitWolfScale (A - B) = ledoitWolfScale A
    - ledoitWolfScale B := (by simp only [ledoitWolfScale, Matrix.trace_sub, sub_div])

theorem sq_ledoitWolfScale_le_normFrobSq (D : Matrix ι ι ℝ) : (ledoitWolfScale D) ^ 2 ≤ normFrobSq D
    := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [ledoitWolfScale, normFrobSq]
  · set p := (Fintype.card ι : ℝ); have hp : 0 < p := Nat.cast_pos.mpr Fintype.card_pos
    have hcs : D.trace ^ 2 ≤ p * ∑ i : ι, (D i i) ^ 2 := by
      simpa [p, Matrix.trace, Matrix.diag_apply] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : ι ↦ (1 : ℝ)) (fun i : ι ↦ D i i)
    have hdiag : ∑ i : ι, (D i i) ^ 2 ≤ ∑ i : ι, ∑ j : ι, (D i j) ^ 2 := Finset.sum_le_sum fun i _ ↦
      Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i); rw [ledoitWolfScale,
      normFrobSq, div_pow, div_le_iff₀ (sq_pos_of_pos hp)]
    calc D.trace ^ 2 ≤ p * ∑ i : ι, ∑ j : ι, (D i j) ^ 2 :=
          hcs.trans (mul_le_mul_of_nonneg_left hdiag hp.le)
      _ = (p * p⁻¹) * (p * ∑ i : ι, ∑ j : ι, (D i j) ^ 2) := by rw [mul_inv_cancel₀ hp.ne', one_mul]
      _ = (p⁻¹ * ∑ i : ι, ∑ j : ι, (D i j) ^ 2) * p ^ 2 := by ring
end NormalizedFrobenius
open scoped Matrix.Norms.L2Operator
section PopulationLedoitWolf
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private lemma sum_sq_ledoitWolfScale_smul_one_le (D : Matrix ι ι ℝ) : ∑ i : ι, ∑ j : ι,
    ((ledoitWolfScale D • (1 : Matrix ι ι ℝ)) i j) ^ 2 ≤ ∑ i : ι, ∑ j : ι, (D i j) ^ 2 := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  · have hp : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos; have h :=
      mul_le_mul_of_nonneg_left (sq_ledoitWolfScale_le_normFrobSq D) hp.le
    have h1 : (∑ i : ι, ∑ j : ι, ((1 : Matrix ι ι ℝ) i j) ^ 2) = Fintype.card ι :=
      (by simp [Matrix.one_apply]); simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ←
      Finset.mul_sum, h1]; rw [normFrobSq, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at h;
      linarith

/-- Population Ledoit–Wolf non-isotropy parameter `a² = normFrobSq (M - ledoitWolfScale M • 1)`. -/
def ledoitWolfDispersionSq (M : Matrix ι ι ℝ) : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∑ j, (M i j -
    ledoitWolfScale M * (1 : Matrix ι ι ℝ) i j) ^ 2

lemma ledoitWolfDispersionSq_def (M : Matrix ι ι ℝ) :
    ledoitWolfDispersionSq M =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∑ j,
        (M i j - ledoitWolfScale M * (1 : Matrix ι ι ℝ) i j) ^ 2 := by
  rfl

private lemma ledoitWolfDispersionSq_eq_normFrobSq (M : Matrix ι ι ℝ) : ledoitWolfDispersionSq M =
    normFrobSq
    (M - ledoitWolfScale M • 1) := (by simp [ledoitWolfDispersionSq, normFrobSq])

theorem ledoitWolfDispersionSq_nonneg (M : Matrix ι ι ℝ) : 0 ≤ ledoitWolfDispersionSq M :=
    (by rw [ledoitWolfDispersionSq_eq_normFrobSq]; exact normFrobSq_nonneg _)

theorem normFrobSq_sub_smul_one_eq [Nonempty ι] (S : Matrix ι ι ℝ) (c : ℝ) : normFrobSq (S - c • (1
    : Matrix ι ι ℝ)) = normFrobSq (S - ledoitWolfScale S • (1 : Matrix ι ι ℝ)) + (ledoitWolfScale S
    - c) ^ 2 := by
  have hp : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero; set m :=
    ledoitWolfScale S; have h1 : (∑ i : ι, ∑ j : ι, ((1 : Matrix ι ι ℝ) i j) ^ 2) = Fintype.card ι
    := (by simp [Matrix.one_apply])
  have hcross : ∑ i, ∑ j, (S i j - m * (1 : Matrix ι ι ℝ) i j) * (1 : Matrix ι ι ℝ) i j = 0 := by
    have hrow (i : ι) : ∑ j, (S i j - m * (1 : Matrix ι ι ℝ) i j) * (1 : Matrix ι ι ℝ) i j = S i i -
      m := by
      rw [Finset.sum_eq_single i]; · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rw
      [show (Fintype.card ι : ℝ) * m = S.trace from mul_div_cancel₀ _ hp, Matrix.trace]; simp
      [Matrix.diag_apply]
  have hsq (i j : ι) : ((S - c • (1 : Matrix ι ι ℝ)) i j) ^ 2 = ((S - m • (1 : Matrix ι ι ℝ)) i j) ^
    2 + 2 * (m - c) * ((S i j - m * (1 : Matrix ι ι ℝ) i j) * (1 : Matrix ι ι ℝ) i j) + (m - c) ^ 2
    * ((1 : Matrix ι ι ℝ) i j) ^ 2 :=
    (by simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring); simp only [normFrobSq];
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, h1, mul_zero, add_zero]; rw
    [mul_add, mul_comm ((m - c) ^ 2), ← mul_assoc, inv_mul_cancel₀ hp, one_mul]

theorem normFrobSq_sub_ledoitWolfScale_smul_one [Nonempty ι] (S M : Matrix ι ι ℝ) : normFrobSq (S -
    ledoitWolfScale M • 1) = normFrobSq (S - ledoitWolfScale S • 1) + (ledoitWolfScale S -
    ledoitWolfScale M) ^ 2 := normFrobSq_sub_smul_one_eq S _

theorem ledoitWolfDispersionSq_eq_zero_iff [Nonempty ι] {M : Matrix ι ι ℝ}
    : ledoitWolfDispersionSq M = 0 ↔ M
    = ledoitWolfScale M • 1 :=
    (by rw [ledoitWolfDispersionSq_eq_normFrobSq, normFrobSq_eq_zero_iff, sub_eq_zero])

theorem ledoitWolfDispersionSq_pos_iff [Nonempty ι] {M : Matrix ι ι ℝ}
    : 0 < ledoitWolfDispersionSq M ↔ M ≠
    ledoitWolfScale M • 1 := by
  rw [lt_iff_le_and_ne]; exact ⟨fun ⟨_, h⟩ hM ↦ h (ledoitWolfDispersionSq_eq_zero_iff.mpr hM).symm,
    fun h
    ↦ ⟨ledoitWolfDispersionSq_nonneg M, fun h0 ↦ h (ledoitWolfDispersionSq_eq_zero_iff.mp h0.symm)⟩⟩
section OracleRisk
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (S : Ω → Matrix ι
    ι ℝ) (M : Matrix ι ι ℝ) (hLp : ∀ i j : ι, MemLp (fun ω ↦ S ω i j) 2 P) (hunb : ∀ i j : ι, ∫ ω, S
    ω i j ∂P = M i j)
include hLp hunb
private lemma integral_normFrobSq_lin (a b : ℝ) : ∫ ω, normFrobSq (a • (S ω - M) + b • (M -
    ledoitWolfScale M • 1)) ∂P =
      a ^ 2 * (∫ ω, normFrobSq (S ω - M) ∂P) + b ^ 2 * ledoitWolfDispersionSq
    M := by
  set C : Matrix ι ι ℝ := M - ledoitWolfScale M • 1
  have hpt (ω : Ω) (q : ι × ι) : ((a • (S ω - M) + b • C) q.1 q.2) ^ 2 = (a ^ 2 * (S ω q.1 q.2 - M
    q.1 q.2) ^ 2 + b ^ 2 * (C q.1 q.2) ^ 2) + 2 * a * b * C q.1 q.2 * (S ω q.1 q.2 - M q.1 q.2) :=
    by
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  have hentry (q : ι × ι) : Integrable (fun ω ↦ ((a • (S ω - M) + b • C) q.1 q.2) ^ 2) P ∧ ∫ ω, ((a
    • (S ω - M) + b • C) q.1 q.2) ^ 2 ∂P = a ^ 2 * (∫ ω, (S ω q.1 q.2 - M q.1 q.2) ^ 2 ∂P) + b ^ 2 *
    (C q.1 q.2) ^ 2 := by
    have hZ : MemLp (fun ω ↦ S ω q.1 q.2 - M q.1 q.2) 2 P := (hLp q.1 q.2).sub (memLp_const (M q.1
      q.2)); have h1s : Integrable (fun ω ↦ a ^ 2 * (S ω q.1 q.2 - M q.1 q.2) ^ 2) P :=
      hZ.integrable_sq.const_mul _; have h1 : Integrable (fun ω ↦ a ^ 2 * (S ω q.1 q.2 - M q.1 q.2)
      ^ 2 + b ^ 2 * (C q.1 q.2) ^ 2) P := h1s.add (integrable_const _); have h2 : Integrable (fun ω
      ↦ 2 * a * b * C q.1 q.2 * (S ω q.1 q.2 - M q.1 q.2)) P := (hZ.integrable one_le_two).const_mul
      _; refine ⟨(h1.add h2).congr (ae_of_all _ fun ω ↦ (hpt ω q).symm), ?_⟩; simp_rw [hpt]; rw
      [integral_add h1 h2, integral_add h1s (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, integral_sub ((hLp
      q.1 q.2).integrable one_le_two) (integrable_const _), hunb q.1 q.2, integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero, add_zero]
  simp only [normFrobSq, ledoitWolfDispersionSq_eq_normFrobSq, ← Fintype.sum_prod_type',
    integral_const_mul, Matrix.sub_apply]; rw [integral_finsetSum _ fun q _ ↦ (hentry q).1,
    integral_finsetSum _ fun q _ ↦ ((hLp q.1 q.2).sub (memLp_const _)).integrable_sq]; simp_rw
    [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [(hentry q).2]; simp only [C, Matrix.sub_apply]; ring

theorem oracleShrinkageRisk_eq (δ : ℝ) : ∫ ω, normFrobSq (covShrinkage δ (S ω) (ledoitWolfScale M •
    1) - M) ∂P = (1 - δ) ^ 2 * (∫ ω, normFrobSq (S ω - M) ∂P) +
      δ ^ 2 * ledoitWolfDispersionSq M := by
  have h (ω : Ω) : covShrinkage δ (S ω) (ledoitWolfScale M • 1) - M = (1 - δ) • (S ω - M) + (-δ) •
    (M - ledoitWolfScale M • 1) := by
    ext i j; simp only [Matrix.sub_apply, covShrinkage_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  simp_rw [h]; rw [integral_normFrobSq_lin S M hLp hunb (1 - δ) (-δ), neg_sq]

theorem oracleShrinkageDistSq_eq_add : ∫ ω, normFrobSq (S ω - ledoitWolfScale M • 1) ∂P = (∫ ω,
    normFrobSq (S ω - M) ∂P) + ledoitWolfDispersionSq M :=
    (by simpa [one_smul] using integral_normFrobSq_lin S M hLp hunb 1 1)

theorem oracleShrinkageRisk_ge_min (δ : ℝ) (hd : 0 < (∫ ω, normFrobSq (S ω - M) ∂P) +
    ledoitWolfDispersionSq M) :
    let bSq := ∫ ω, normFrobSq (S ω - M) ∂P
    let aSq := ledoitWolfDispersionSq M
    let dSq := bSq + aSq
    0 ≤ bSq / dSq ∧ bSq / dSq ≤ 1 ∧ ∫ ω, normFrobSq (covShrinkage δ (S ω)
    (ledoitWolfScale M • 1) - M) ∂P = aSq * bSq / dSq + dSq * (δ - bSq / dSq) ^ 2 ∧ aSq * bSq / dSq
    ≤ ∫ ω, normFrobSq (covShrinkage δ (S ω) (ledoitWolfScale M • 1) - M) ∂P := by
  intro bSq aSq dSq; have hb : 0 ≤ bSq := integral_nonneg fun _ ↦ normFrobSq_nonneg _; have ha : 0 ≤
    aSq := ledoitWolfDispersionSq_nonneg M
  have hq : (1 - δ) ^ 2 * bSq + δ ^ 2 * aSq = aSq * bSq / dSq + dSq * (δ - bSq / dSq) ^ 2 := by
    apply mul_left_cancel₀ (hd.ne' : dSq ≠ 0); have h1 : dSq * (aSq * bSq / dSq) = aSq * bSq :=
      mul_div_cancel₀ _ hd.ne'; have h2 : dSq * (δ - bSq / dSq) = dSq * δ - bSq :=
      (by rw [mul_sub, mul_div_cancel₀ _ hd.ne']); have h3 : dSq * (aSq * bSq / dSq + dSq * (δ - bSq
      / dSq) ^ 2) = dSq * (aSq * bSq / dSq) + (dSq * (δ - bSq / dSq)) ^ 2 := (by ring); rw [h3, h1,
      h2]; dsimp only [dSq]; ring
  rw [oracleShrinkageRisk_eq S M hLp hunb δ]; refine
    ⟨div_nonneg hb hd.le, (div_le_one hd).mpr (by linarith), hq, ?_⟩; rw [hq]; nlinarith [sq_nonneg
    (δ - bSq / dSq)]
end OracleRisk
end PopulationLedoitWolf
/-! ### 2. Data-Driven Ledoit–Wolf Plug-in Shrinkage Estimator -/
private abbrev SVec (ι : Type*) (N : ℕ) := Fin N → EuclideanSpace ℝ ι
section SampleMeanAndCov
variable {ι : Type*} {N : ℕ}
private lemma sampleMeanVec_translate_aux (hN : 0 < N) (x : SVec ι N) (c : EuclideanSpace ℝ ι) :
    sampleMeanVec (fun k ↦ x k + c) = sampleMeanVec x + c := by
  ext i; simp only [sampleMeanVec_apply, PiLp.add_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne')]

private lemma empiricalCovMatrix_eq_sub_aux (hN : 0 < N) (x : SVec ι N) (i j : ι) :
    empiricalCovMatrix x i j = ((N : ℝ)⁻¹ * ∑ k : Fin N, (x k).ofLp i * (x k).ofLp j) -
      (sampleMeanVec x).ofLp i * (sampleMeanVec x).ofLp j := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; rw [empiricalCovMatrix_apply]
  set mi := (sampleMeanVec x).ofLp i; set mj := (sampleMeanVec x).ofLp j
  have hsi : ∑ k : Fin N, (x k).ofLp i = (N : ℝ) * mi := by
    rw [show mi = _ from sampleMeanVec_apply x i, mul_inv_cancel_left₀ hN_ne]
  have hsj : ∑ k : Fin N, (x k).ofLp j = (N : ℝ) * mj := by
    rw [show mj = _ from sampleMeanVec_apply x j, mul_inv_cancel_left₀ hN_ne]
  have hterm (k : Fin N) : ((x k).ofLp i - mi) * ((x k).ofLp j - mj) = (x k).ofLp i * (x k).ofLp j -
      mi * (x k).ofLp j - mj * (x k).ofLp i + mi * mj := by ring
  have hexp : ∑ k : Fin N, ((x k).ofLp i - mi) * ((x k).ofLp j - mj) = (∑ k : Fin N, (x k).ofLp i *
      (x k).ofLp j) - (N : ℝ) * (mi * mj) := by
    simp_rw [hterm]; rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ←
      Finset.mul_sum, ← Finset.mul_sum, hsi, hsj, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hexp, mul_sub, inv_mul_cancel_left₀ hN_ne]

private lemma continuous_sampleMeanVec_aux [Finite ι] : Continuous (sampleMeanVec : SVec ι N →
    EuclideanSpace ℝ ι) := by
  cases nonempty_fintype ι; unfold sampleMeanVec
  exact (continuous_finsetSum _ fun k _ ↦ continuous_apply k).const_smul ((N : ℝ)⁻¹)

private lemma continuous_empiricalCovMatrix_entry_aux [Finite ι] (i j : ι) : Continuous (fun x :
    SVec ι N ↦ empiricalCovMatrix x i j) := by
  cases nonempty_fintype ι
  have hp (r : ι) : Continuous (fun v : EuclideanSpace ℝ ι ↦ v.ofLp r) :=
    (continuous_apply r).comp (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ))
  have hm := continuous_sampleMeanVec_aux (ι := ι) (N := N); simp_rw [empiricalCovMatrix_apply]
  exact continuous_const.mul (continuous_finsetSum _ fun k _ ↦ (((hp i).comp (continuous_apply
    k)).sub ((hp i).comp hm)).mul (((hp j).comp (continuous_apply k)).sub ((hp j).comp hm)))
end SampleMeanAndCov
section SampleScaleAndBetaBar
variable {ι : Type*} [Fintype ι] {N : ℕ}
/-- Empirical Ledoit–Wolf isotropic scale `m̂ = tr(S) / p`. -/
def sampleLedoitWolfScale (x : Fin N → EuclideanSpace ℝ ι) : ℝ := ledoitWolfScale
    (empiricalCovMatrix x)

lemma sampleLedoitWolfScale_def (x : Fin N → EuclideanSpace ℝ ι) :
    sampleLedoitWolfScale x = ledoitWolfScale (empiricalCovMatrix x) := by rfl

theorem sampleLedoitWolfScale_nonneg (x : Fin N → EuclideanSpace ℝ ι) : 0 ≤ sampleLedoitWolfScale x
    := by
  rw [sampleLedoitWolfScale, ledoitWolfScale]; refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_)
    (Nat.cast_nonneg _); rw [Matrix.diag_apply, empiricalCovMatrix_apply]; exact mul_nonneg
    (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

/-- Untruncated Ledoit–Wolf fourth-moment plug-in variance proxy `b̄²`. -/
def sampleLedoitWolfBetaBarSq (x : Fin N → EuclideanSpace ℝ ι) : ℝ := ((Fintype.card ι : ℝ) * (N :
    ℝ) ^ 2)⁻¹ * ∑ k : Fin N, ∑ i : ι, ∑ j : ι, ((x k - sampleMeanVec x).ofLp i * (x k -
    sampleMeanVec x).ofLp j - empiricalCovMatrix x i j) ^ 2

lemma sampleLedoitWolfBetaBarSq_def (x : Fin N → EuclideanSpace ℝ ι) :
    sampleLedoitWolfBetaBarSq x = ((Fintype.card ι : ℝ) * (N : ℝ) ^ 2)⁻¹ *
      ∑ k : Fin N, ∑ i : ι, ∑ j : ι, ((x k - sampleMeanVec x).ofLp i *
        (x k - sampleMeanVec x).ofLp j - empiricalCovMatrix x i j) ^ 2 := by rfl

theorem sampleLedoitWolfBetaBarSq_nonneg (x : Fin N → EuclideanSpace ℝ ι) : 0 ≤
    sampleLedoitWolfBetaBarSq x := mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _)
    (sq_nonneg _))) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _
    _ ↦ sq_nonneg _)

private lemma sampleLedoitWolfBetaBarSq_translate (x : SVec ι N) (c : EuclideanSpace ℝ ι) :
    sampleLedoitWolfBetaBarSq (fun k ↦ x k + c) = sampleLedoitWolfBetaBarSq x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · congr 1; funext k; exact k.elim0
  · simp only [sampleLedoitWolfBetaBarSq, sampleMeanVec_translate_aux hN x c,
      empiricalCovMatrix_translate, add_sub_add_right_eq_sub]

theorem sampleLedoitWolfBetaBarSq_fin2_eq_zero (x : Fin 2 → EuclideanSpace ℝ ι) :
    sampleLedoitWolfBetaBarSq x = 0 := by
  rw [sampleLedoitWolfBetaBarSq]
  suffices h : ∀ k : Fin 2, ∀ i j : ι, (x k - sampleMeanVec x).ofLp i * (x k -
    sampleMeanVec x).ofLp j - empiricalCovMatrix x i j = 0 by simp only [h, sq,
    Finset.sum_const_zero, mul_zero]
  intro k i j; rw [empiricalCovMatrix_apply, Fin.sum_univ_two]; fin_cases k <;> simp only
    [Fin.zero_eta, Fin.mk_one, PiLp.sub_apply, sampleMeanVec_apply, Fin.sum_univ_two,
    Nat.cast_ofNat] <;> ring

private lemma continuous_sampleLedoitWolfScale : Continuous (sampleLedoitWolfScale : SVec ι N → ℝ)
    := by
  unfold sampleLedoitWolfScale ledoitWolfScale Matrix.trace; dsimp only [Matrix.diag_apply]; exact
    (continuous_finsetSum _ fun i _ ↦ continuous_empiricalCovMatrix_entry_aux i i).div_const _

private lemma continuous_sampleLedoitWolfBetaBarSq : Continuous (sampleLedoitWolfBetaBarSq : SVec ι
    N → ℝ) := by
  have hp (r : ι) : Continuous (fun v : EuclideanSpace ℝ ι ↦ v.ofLp r) := (continuous_apply r).comp
    (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)); have hm := continuous_sampleMeanVec_aux (ι := ι) (N
    := N); unfold sampleLedoitWolfBetaBarSq; exact continuous_const.mul (continuous_finsetSum _ fun
    k _ ↦ continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ((((hp i).comp
    ((continuous_apply k).sub hm)).mul ((hp j).comp ((continuous_apply k).sub hm))).sub
    (continuous_empiricalCovMatrix_entry_aux i j)).pow 2)
end SampleScaleAndBetaBar
section SampleLedoitWolf
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
/-- Empirical Ledoit–Wolf dispersion `d̂² = ledoitWolfDispersionSq S = normFrobSq (S - m̂ • 1)`. -/
def sampleLedoitWolfDistSq (x : Fin N → EuclideanSpace ℝ ι) : ℝ := ledoitWolfDispersionSq
    (empiricalCovMatrix x)

lemma sampleLedoitWolfDistSq_def (x : Fin N → EuclideanSpace ℝ ι) :
    sampleLedoitWolfDistSq x = ledoitWolfDispersionSq (empiricalCovMatrix x) := by rfl

/-- Truncated Ledoit–Wolf variance proxy `b̂² = min(b̄², d̂²)`. -/
def sampleLedoitWolfBetaSq (x : Fin N → EuclideanSpace ℝ ι) : ℝ := min (sampleLedoitWolfBetaBarSq x)
    (sampleLedoitWolfDistSq x)

lemma sampleLedoitWolfBetaSq_def (x : Fin N → EuclideanSpace ℝ ι) :
    sampleLedoitWolfBetaSq x =
      min (sampleLedoitWolfBetaBarSq x) (sampleLedoitWolfDistSq x) := by rfl

/-- Data-driven Ledoit–Wolf shrinkage intensity `δ̂ = b̂² / d̂²` (`1` when `d̂² = 0`). -/
def sampleLedoitWolfDelta (x : Fin N → EuclideanSpace ℝ ι) : ℝ := if sampleLedoitWolfDistSq x = 0
    then 1 else sampleLedoitWolfBetaSq x / sampleLedoitWolfDistSq x

lemma sampleLedoitWolfDelta_def (x : Fin N → EuclideanSpace ℝ ι) :
    sampleLedoitWolfDelta x = if sampleLedoitWolfDistSq x = 0 then 1
      else sampleLedoitWolfBetaSq x / sampleLedoitWolfDistSq x := by rfl

theorem sampleLedoitWolfDelta_nonneg (x : Fin N → EuclideanSpace ℝ ι) : 0 ≤ sampleLedoitWolfDelta x
    := by
  rw [sampleLedoitWolfDelta]; split_ifs
  · exact zero_le_one
  · exact div_nonneg (le_min (sampleLedoitWolfBetaBarSq_nonneg x) (ledoitWolfDispersionSq_nonneg _))
      (ledoitWolfDispersionSq_nonneg _)

theorem sampleLedoitWolfDelta_le_one (x : Fin N → EuclideanSpace ℝ ι) : sampleLedoitWolfDelta x ≤ 1
    := by
  rw [sampleLedoitWolfDelta]; split_ifs with h0
  · exact le_rfl
  · exact (div_le_one (lt_of_le_of_ne (ledoitWolfDispersionSq_nonneg _)
      (Ne.symm h0))).mpr (min_le_right _ _)

theorem sq_sampleLedoitWolfDelta_le (x : Fin N → EuclideanSpace ℝ ι) : (sampleLedoitWolfDelta x) ^ 2
    ≤ sampleLedoitWolfDelta x :=
    (by nlinarith [sampleLedoitWolfDelta_nonneg x, sampleLedoitWolfDelta_le_one x])

/-- Data-driven Ledoit–Wolf linear covariance shrinkage estimator `(1 - δ̂) • S + δ̂ • (m̂ • 1)`. -/
def ledoitWolfEstimator (x : Fin N → EuclideanSpace ℝ ι) : Matrix ι ι ℝ := covShrinkage
    (sampleLedoitWolfDelta x) (empiricalCovMatrix x) (sampleLedoitWolfScale x • 1)

lemma ledoitWolfEstimator_def (x : Fin N → EuclideanSpace ℝ ι) :
    ledoitWolfEstimator x =
      covShrinkage (sampleLedoitWolfDelta x) (empiricalCovMatrix x)
        (sampleLedoitWolfScale x • 1) := by
  rfl

@[simp, grind =] theorem ledoitWolfEstimator_apply (x : Fin N → EuclideanSpace ℝ ι) (i j : ι) :
    ledoitWolfEstimator x i j = (1 - sampleLedoitWolfDelta x) * empiricalCovMatrix x i j +
    sampleLedoitWolfDelta x * (sampleLedoitWolfScale x * (1 : Matrix ι ι ℝ) i j) :=
    (by simp [ledoitWolfEstimator])

theorem isSymm_ledoitWolfEstimator (x : Fin N → EuclideanSpace ℝ ι) : (ledoitWolfEstimator x).IsSymm
    := isSymm_covShrinkage _ (isSymm_empiricalCovMatrix x) (Matrix.isSymm_one.smul _)

theorem isHermitian_ledoitWolfEstimator (x : Fin N → EuclideanSpace ℝ ι) : (ledoitWolfEstimator
    x).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (isSymm_ledoitWolfEstimator x)

theorem posSemidef_ledoitWolfEstimator (x : Fin N → EuclideanSpace ℝ ι) : (ledoitWolfEstimator
    x).PosSemidef := PosSemidef.covShrinkage (sampleLedoitWolfDelta_nonneg x)
    (sampleLedoitWolfDelta_le_one x) (posSemidef_empiricalCovMatrix x)
    (Matrix.PosDef.one.posSemidef.smul (sampleLedoitWolfScale_nonneg x))

theorem posDef_ledoitWolfEstimator {x : Fin N → EuclideanSpace ℝ ι} (hδ : 0 < sampleLedoitWolfDelta
    x) (hm : 0 < sampleLedoitWolfScale x) : (ledoitWolfEstimator x).PosDef :=
    PosSemidef.posDef_covShrinkage_right hδ (sampleLedoitWolfDelta_le_one x)
    (posSemidef_empiricalCovMatrix x) (Matrix.PosDef.one.smul hm)

theorem ledoitWolfEstimator_translate (x : Fin N → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι) :
    ledoitWolfEstimator (fun k ↦ x k + c) = ledoitWolfEstimator x := by
  have hδ : sampleLedoitWolfDelta (fun k ↦ x k + c) = sampleLedoitWolfDelta x := by
    rw [sampleLedoitWolfDelta, sampleLedoitWolfDelta, sampleLedoitWolfBetaSq,
      sampleLedoitWolfBetaSq, sampleLedoitWolfDistSq, sampleLedoitWolfDistSq,
      empiricalCovMatrix_translate, sampleLedoitWolfBetaBarSq_translate]
  rw [ledoitWolfEstimator, ledoitWolfEstimator, hδ, sampleLedoitWolfScale, sampleLedoitWolfScale,
    empiricalCovMatrix_translate]

private lemma measurable_sampleLedoitWolfDelta : Measurable (sampleLedoitWolfDelta : SVec ι N → ℝ)
    := by
  have hd : Continuous (sampleLedoitWolfDistSq : SVec ι N → ℝ) := by
    change Continuous fun x : SVec ι N ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∑ j, (empiricalCovMatrix x i
      j - sampleLedoitWolfScale x * (1 : Matrix ι ι ℝ) i j) ^ 2; exact continuous_const.mul
      (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      ((continuous_empiricalCovMatrix_entry_aux i j).sub (continuous_sampleLedoitWolfScale.mul
      continuous_const)).pow 2)
  have hb := (continuous_sampleLedoitWolfBetaBarSq (ι := ι) (N := N)).min hd; exact Measurable.ite
    (measurableSet_eq_fun hd.measurable measurable_const) measurable_const (hb.measurable.div
    hd.measurable)

private lemma measurable_ledoitWolfEstimator_apply (i j : ι) : Measurable (fun x : SVec ι N ↦
    ledoitWolfEstimator x i j) := by
  have hδ := measurable_sampleLedoitWolfDelta (ι := ι) (N := N); simp_rw
    [ledoitWolfEstimator_apply]; exact ((measurable_const.sub hδ).mul
    (continuous_empiricalCovMatrix_entry_aux i j).measurable).add (hδ.mul
    (continuous_sampleLedoitWolfScale.measurable.mul measurable_const))

theorem measurable_ledoitWolfEstimator : Measurable (ledoitWolfEstimator : (Fin N → EuclideanSpace ℝ
    ι) → Matrix ι ι ℝ) := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    measurable_ledoitWolfEstimator_apply i j

/-! ### 3. Deterministic Decomposition and Non-Asymptotic Sub-Gaussian Risk Bounds -/

theorem sum_sq_ledoitWolfEstimator_sub_le (x : Fin N → EuclideanSpace ℝ ι) (M : Matrix ι ι ℝ) : ∑ i
    : ι, ∑ j : ι, (ledoitWolfEstimator x i j - M i j) ^ 2 ≤ 2 * ∑ i : ι, ∑ j : ι,
    (empiricalCovMatrix x i j - M i j) ^ 2 + 2 * (sampleLedoitWolfDelta x) ^ 2 * ∑ i : ι, ∑ j : ι,
    (M i j - ledoitWolfScale M * (1 : Matrix ι ι ℝ) i j) ^ 2 := by
  set S := empiricalCovMatrix x; set δ := sampleLedoitWolfDelta x; set m := ledoitWolfScale M; have
    hδ0 := sampleLedoitWolfDelta_nonneg x; have hδ1 := sampleLedoitWolfDelta_le_one x
  have hpt (i j : ι) : (ledoitWolfEstimator x i j - M i j) ^ 2 ≤ 2 * ((1 - δ) * (S i j - M i j) ^ 2
    + δ * ((ledoitWolfScale (S - M) • (1 : Matrix ι ι ℝ)) i j) ^ 2) + 2 * δ ^ 2 * (M i j - m * (1 :
    Matrix ι ι ℝ) i j) ^ 2 := by
    have hid : ledoitWolfEstimator x i j - M i j = ((1 - δ) * (S i j - M i j) + δ *
      ((ledoitWolfScale S - m) * (1 : Matrix ι ι ℝ) i j)) - δ * (M i j - m * (1 : Matrix ι ι ℝ) i j)
      := (by simp only [ledoitWolfEstimator_apply, sampleLedoitWolfScale]; ring); rw [hid,
      (ledoitWolfScale_sub S M).symm]; simp only [Matrix.smul_apply, smul_eq_mul]; set a := S i j -
      M i j; set b := ledoitWolfScale (S - M) * (1 : Matrix ι ι ℝ) i j; set v := M i j - m * (1 :
      Matrix ι ι ℝ) i j
    have : ((1 - δ) * a + δ * b) ^ 2 ≤ (1 - δ) * a ^ 2 + δ * b ^ 2 := by
      have : ((1 - δ) * a ^ 2 + δ * b ^ 2) - ((1 - δ) * a + δ * b) ^ 2 = δ * (1 - δ) * (a - b) ^ 2
        := (by ring); linarith [mul_nonneg (mul_nonneg hδ0 (sub_nonneg.mpr hδ1)) (sq_nonneg (a -
        b))]
    nlinarith [sq_nonneg (((1 - δ) * a + δ * b) + δ * v)]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ Finset.sum_le_sum fun j (_ : j ∈
    Finset.univ) ↦ hpt i j; simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, mul_assoc]
    at hsum; have htr := mul_le_mul_of_nonneg_left (sum_sq_ledoitWolfScale_smul_one_le (S - M)) hδ0;
    simp only [Matrix.sub_apply] at htr; linarith

theorem sampleLedoitWolfDelta_le_add_indicator {Ω : Type*} (X : Fin N → Ω → EuclideanSpace ℝ ι) {M :
    Matrix ι ι ℝ} (ha : 0 < ledoitWolfDispersionSq M) (ω : Ω)
      : sampleLedoitWolfDelta (fun k ↦ X k ω) ≤ 2
    * sampleLedoitWolfBetaBarSq (fun k ↦ X k ω) / ledoitWolfDispersionSq M + Set.indicator {ω' |
    sampleLedoitWolfDistSq (fun k ↦ X k ω') ≤ ledoitWolfDispersionSq M / 2} 1 ω := by
  set x := fun k ↦ X k ω; set aSq :=
    ledoitWolfDispersionSq M; by_cases hE : sampleLedoitWolfDistSq x ≤
    aSq / 2
  · rw [Set.indicator_of_mem hE, Pi.one_apply]; linarith [sampleLedoitWolfDelta_le_one x, div_nonneg
      (mul_nonneg zero_le_two (sampleLedoitWolfBetaBarSq_nonneg x)) ha.le]
  · rw [Set.indicator_of_notMem hE, add_zero]; push Not at hE
    have hd_pos : 0 < sampleLedoitWolfDistSq x := (by linarith); rw [sampleLedoitWolfDelta,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hd_pos.ne']; exact (div_le_div_of_nonneg_right
      (min_le_left _ _) hd_pos.le).trans ((div_le_div_of_nonneg_left
      (sampleLedoitWolfBetaBarSq_nonneg x) (half_pos ha) hE.le).trans_eq (by ring))

private lemma sq_sampleLedoitWolfDelta_mul_alphaSq_le [Nonempty ι] (x : SVec ι N) (M : Matrix ι ι ℝ)
    : (sampleLedoitWolfDelta x) ^ 2 * ledoitWolfDispersionSq M ≤
      2 * sampleLedoitWolfBetaBarSq x + 12 *
    normFrobSq (empiricalCovMatrix x - M) := by
  rcases eq_or_lt_of_le (ledoitWolfDispersionSq_nonneg M) with ha0 | ha_pos
  · rw [← ha0, mul_zero]; linarith [sampleLedoitWolfBetaBarSq_nonneg x, normFrobSq_nonneg
      (empiricalCovMatrix x - M)]
  · have hδ := (sq_sampleLedoitWolfDelta_le x).trans (sampleLedoitWolfDelta_le_add_indicator (fun k
      (_ : Unit) ↦ x k) ha_pos ())
    have hind : Set.indicator {u : Unit | sampleLedoitWolfDistSq x ≤
      ledoitWolfDispersionSq M / 2} (1 :
      Unit → ℝ) () * ledoitWolfDispersionSq M ≤ 12 * normFrobSq (empiricalCovMatrix x - M) := by
      by_cases hE : sampleLedoitWolfDistSq x ≤ ledoitWolfDispersionSq M / 2
      · rw [Set.indicator_of_mem hE, Pi.one_apply, one_mul]; set S := empiricalCovMatrix x
        have hpy : ledoitWolfDispersionSq M ≤ normFrobSq (M - ledoitWolfScale S • 1) := by
          rw [normFrobSq_sub_smul_one_eq M (ledoitWolfScale S),
            ← ledoitWolfDispersionSq_eq_normFrobSq];
            linarith [sq_nonneg (ledoitWolfScale M - ledoitWolfScale S)]
        have hpt (i j : ι) : (M i j - ledoitWolfScale S * (1 : Matrix ι ι ℝ) i j) ^ 2 ≤ 3 * (S i j -
          M i j) ^ 2 + (3 / 2 : ℝ) * (S i j - ledoitWolfScale S * (1 : Matrix ι ι ℝ) i j) ^ 2 := by
          nlinarith [sq_nonneg (2 * (S i j - M i j) + (S i j - ledoitWolfScale S * (1 : Matrix ι ι
            ℝ) i j))]
        have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ Finset.sum_le_sum fun j (_ : j ∈
          Finset.univ) ↦ hpt i j; simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs; have
          hm := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card ι)));
          simp only [normFrobSq, sampleLedoitWolfDistSq, ledoitWolfDispersionSq, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul] at hpy hE ⊢; linarith
      · rw [Set.indicator_of_notMem hE, zero_mul]; exact mul_nonneg (by norm_num) (normFrobSq_nonneg
          _)
    have h1 := mul_le_mul_of_nonneg_right hδ ha_pos.le; rw [add_mul, div_mul_cancel₀ _ ha_pos.ne']
      at h1; linarith

theorem sum_sq_ledoitWolfEstimator_sub_le_linear (x : Fin N → EuclideanSpace ℝ ι) (M : Matrix ι ι ℝ)
    : ∑ i : ι, ∑ j : ι, (ledoitWolfEstimator x i j - M i j) ^ 2 ≤ 26 * ∑ i : ι, ∑ j : ι,
    (empiricalCovMatrix x i j - M i j) ^ 2 + 4 * (Fintype.card ι : ℝ) * sampleLedoitWolfBetaBarSq x
    := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [sampleLedoitWolfBetaBarSq]
  · have hp : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos; have hbase :=
      sum_sq_ledoitWolfEstimator_sub_le x M; have h2 := mul_le_mul_of_nonneg_left
      (sq_sampleLedoitWolfDelta_mul_alphaSq_le x M) (mul_nonneg zero_le_two hp.le)
    have hS : (Fintype.card ι : ℝ) * normFrobSq (empiricalCovMatrix x - M) = ∑ i : ι, ∑ j : ι,
      (empiricalCovMatrix x i j - M i j) ^ 2 := by
      rw [normFrobSq, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]; simp [Matrix.sub_apply]
    have ha : ∑ i : ι, ∑ j : ι, (M i j - ledoitWolfScale M * (1 : Matrix ι ι ℝ) i j) ^ 2 =
      (Fintype.card ι : ℝ) * ledoitWolfDispersionSq M :=
      (by rw [ledoitWolfDispersionSq, ← mul_assoc, mul_inv_cancel₀ hp.ne',
        one_mul]); rw [ha] at hbase;
      nlinarith
end SampleLedoitWolf
section SubgaussianHelpers
variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] {N : ℕ}
private lemma integral_finsetSum_le_const {α : Type*} (s : Finset α) {f : α → Ω → ℝ} {B : ℝ} (hf : ∀
    a ∈ s, Integrable (f a) P ∧ ∫ ω, f a ω ∂P ≤ B) : Integrable (fun ω ↦ ∑ a ∈ s, f a ω) P ∧ ∫ ω, (∑
    a ∈ s, f a ω) ∂P ≤ (s.card : ℝ) * B := ⟨integrable_finsetSum s fun a ha ↦ (hf a ha).1,
    (integral_finsetSum s fun a ha ↦ (hf a ha).1).trans_le
    ((Finset.sum_le_sum fun a ha ↦ (hf a ha).2).trans_eq (by simp))⟩

private lemma int_and_le_lin2 {f g₁ g₂ : Ω → ℝ} {a₁ a₂ B₁ B₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hf
    : AEStronglyMeasurable f P) (hf0 : ∀ ω, 0 ≤ f ω) (hg₁ : Integrable g₁ P ∧ ∫ ω, g₁ ω ∂P ≤ B₁)
    (hg₂ : Integrable g₂ P ∧ ∫ ω, g₂ ω ∂P ≤ B₂) (hdom : ∀ ω, f ω ≤ a₁ * g₁ ω + a₂ * g₂ ω) :
    Integrable f P ∧ ∫ ω, f ω ∂P ≤ a₁ * B₁ + a₂ * B₂ := by
  have ht₁ := hg₁.1.const_mul a₁; have ht₂ := hg₂.1.const_mul a₂; have hmaj : Integrable (fun ω ↦ a₁
    * g₁ ω + a₂ * g₂ ω) P := ht₁.add ht₂; have hint : Integrable f P := Integrable.mono' hmaj hf
    (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hf0 ω)]; exact hdom ω); have hi :=
    integral_mono hint hmaj hdom; rw [integral_add ht₁ ht₂, integral_const_mul, integral_const_mul]
    at hi; exact ⟨hint, hi.trans (add_le_add (mul_le_mul_of_nonneg_left hg₁.2 ha₁)
    (mul_le_mul_of_nonneg_left hg₂.2 ha₂))⟩

private lemma integrable_pow_four_of_subG {Z : Ω → ℝ} {c : ℝ≥0} (hZ : HasSubgaussianMGF Z c P) :
    Integrable (fun ω ↦ (Z ω) ^ 4) P := by
  simpa only [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using (hZ.memLp
    4).integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)

private lemma integral_pow_four_le_of_hasSubgaussianMGF {Z : Ω → ℝ} {c :
    ℝ≥0} (hZ : HasSubgaussianMGF Z c P) : ∫ ω, (Z ω) ^ 4 ∂P ≤ 36 * (c : ℝ) ^ 2 := by
  rcases eq_zero_or_pos c with rfl | hc
  · have hae : (fun ω ↦ (Z ω) ^ 4) =ᵐ[P] 0 := by
      filter_upwards [hZ.ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω; simp [hω]
    rw [integral_congr_ae hae]; simp
  · have hc' : (0 : ℝ) < c := mod_cast hc; set t : ℝ := Real.sqrt (2 / (c : ℝ)); have ht_sq : t ^ 2
      = 2 / (c : ℝ) := Real.sq_sqrt (div_nonneg zero_le_two hc'.le)
    have hpt (ω : Ω) : (Z ω) ^ 4 ≤ 6 * (c : ℝ) ^ 2 * (Real.exp (t * Z ω) + Real.exp ((-t) * Z ω)) :=
      by
        have hu : 0 ≤ t * |Z ω| := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
        have hterm : (t * |Z ω|) ^ 4 / 24 ≤ Real.exp (t * |Z ω|) := by
          rw [show (24 : ℝ) = Nat.factorial 4 by norm_num [Nat.factorial]]; exact
            (Finset.single_le_sum (f := fun k ↦ (t * |Z ω|) ^ k / (Nat.factorial k : ℝ)) (fun k _ ↦
            div_nonneg (pow_nonneg hu k) (Nat.cast_nonneg _))
            (by decide : 4 ∈ Finset.range 5)).trans (Real.sum_le_exp_of_nonneg hu 5)
        have hexp : Real.exp (t * |Z ω|) ≤ Real.exp (t * Z ω) + Real.exp ((-t) * Z ω) := by
          rcases abs_choice (Z ω) with h | h <;> [rw [h]; (rw [h]; ring_nf)] <;> linarith
            [Real.exp_pos ((-t) * Z ω), Real.exp_pos (t * Z ω)]
        have hid : 6 * (c : ℝ) ^ 2 * ((t * |Z ω|) ^ 4 / 24) = (Z ω) ^ 4 := by
          have h1 : (t * |Z ω|) ^ 4 = (t ^ 2) ^ 2 * (|Z ω| ^ 2) ^ 2 := (by ring); have h2 : 6 * (c :
            ℝ) ^ 2 * (2 ^ 2 * ((c : ℝ) ^ 2)⁻¹ * ((Z ω) ^ 2) ^ 2 * 24⁻¹) = (c : ℝ) ^ 2 * ((c : ℝ) ^
            2)⁻¹ * (Z ω) ^ 4 := (by ring); rw [h1, ht_sq, sq_abs, div_pow]; simp only
            [div_eq_mul_inv]; rw [h2, mul_inv_cancel₀ (pow_ne_zero 2 hc'.ne'), one_mul]
        nlinarith [sq_nonneg (c : ℝ)]
    have hm1 : ∫ ω, Real.exp (t * Z ω) ∂P ≤ Real.exp 1 := (hZ.mgf_le t).trans_eq
      (by rw [ht_sq, mul_div_cancel₀ _ hc'.ne', div_self two_ne_zero])
    have hm2 : ∫ ω, Real.exp ((-t) * Z ω) ∂P ≤ Real.exp 1 := (hZ.mgf_le (-t)).trans_eq
      (by rw [neg_sq, ht_sq, mul_div_cancel₀ _ hc'.ne', div_self two_ne_zero])
    have hbd := (int_and_le_lin2 (a₁ := 6 * (c : ℝ) ^ 2) (a₂ := 6 * (c : ℝ) ^ 2)
      (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (by norm_num) (sq_nonneg _))
      (integrable_pow_four_of_subG hZ).aestronglyMeasurable (fun _ ↦ by positivity)
      ⟨hZ.integrable_exp_mul t, hm1⟩ ⟨hZ.integrable_exp_mul (-t), hm2⟩
      (fun ω ↦ by linarith [hpt ω])).2; nlinarith [Real.exp_one_lt_d9, sq_nonneg (c : ℝ)]

private lemma integral_mul_sq_le_of_hasSubgaussianMGF {U V : Ω → ℝ} {c :
    ℝ≥0} (hU : HasSubgaussianMGF U c P) (hV : HasSubgaussianMGF V c P) : Integrable (fun ω ↦ (U ω *
    V ω) ^ 2) P ∧ ∫ ω, (U ω * V ω) ^ 2 ∂P ≤ 36 * (c : ℝ) ^ 2 := by
  obtain ⟨hi, hle⟩ := int_and_le_lin2 (f := fun ω ↦ (U ω * V ω) ^ 2) (a₁ := 1 / 2) (a₂ := 1 / 2)
    (by norm_num) (by norm_num) ((hU.aestronglyMeasurable.mul hV.aestronglyMeasurable).pow 2)
    (fun _ ↦ sq_nonneg _) ⟨integrable_pow_four_of_subG hU, integral_pow_four_le_of_hasSubgaussianMGF
    hU⟩ ⟨integrable_pow_four_of_subG hV, integral_pow_four_le_of_hasSubgaussianMGF hV⟩
    (fun ω ↦ by nlinarith [sq_nonneg ((U ω) ^ 2 - (V ω) ^ 2)])
  exact ⟨hi, hle.trans_eq (by ring)⟩

private lemma covMatrix_map_eq_integral_centered [IsProbabilityMeasure P] {X₀ : Ω → EuclideanSpace ℝ
    ι} {c : ℝ≥0} (h_subG : IsSubgaussianVec (fun ω ↦ X₀ ω - ∫ ω', X₀ ω' ∂P) c P) (i j : ι) :
    covMatrix (P.map X₀) i j = ∫ ω, ((X₀ ω - ∫ ω', X₀ ω' ∂P).ofLp i * (X₀ ω - ∫ ω', X₀ ω' ∂P).ofLp
    j) ∂P := by
  set μ := ∫ ω', X₀ ω' ∂P; set Y := fun ω ↦ X₀ ω - μ; have hY_coord (r : ι) : HasSubgaussianMGF (fun
    ω ↦ (Y ω).ofLp r) c P := h_subG.hasSubgaussianMGF_coord_euclideanSpace r; have hX_int (r : ι) :
    Integrable (fun ω ↦ (X₀ ω).ofLp r) P := ((hY_coord r).integrable.add (integrable_const (μ.ofLp
    r))).congr (ae_of_all _ fun _ ↦ by simp [Y]); have hX_aemeas : AEMeasurable X₀ P :=
    (((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp_aemeasurable (AEMeasurable.of_eval
    fun r ↦ (hY_coord r).aemeasurable)).add_const μ).congr (ae_of_all _ fun _ ↦ by simp [Y]); rw
    [covMatrix_apply, covariance_map (μ := P) (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ)
    i).measurable.aestronglyMeasurable (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ)
    j).measurable.aestronglyMeasurable hX_aemeas]
  simp only [Function.comp_def, covariance, (eval_integral_piLp (q := 2) hX_int i).symm,
    (eval_integral_piLp (q := 2) hX_int j).symm, PiLp.sub_apply]; rfl

private lemma hasSubgaussianMGF_sampleMean_coord_div [NeZero N] {Y : Fin N → Ω → EuclideanSpace ℝ ι}
    (hY_indep : iIndepFun Y P) {c : ℝ≥0} (hY_subG : ∀ k : Fin N, IsSubgaussianVec (Y k) c P) (i : ι)
    : HasSubgaussianMGF (fun ω ↦ (sampleMeanVec (fun k ↦ Y k ω)).ofLp i) (c / (N : ℝ≥0)) P :=
    by
  have hc_indep : iIndepFun (fun k ω ↦ (Y k ω).ofLp i) P := hY_indep.comp (fun _ v ↦ v.ofLp i) (fun
    _ ↦ (PiLp.continuous_apply 2 _ i).measurable); have hscaled :=
    (HasSubgaussianMGF.sum_of_iIndepFun hc_indep (s := (Finset.univ : Finset (Fin N))) (fun k _ ↦
    (hY_subG k).hasSubgaussianMGF_coord_euclideanSpace i)).const_mul (N : ℝ)⁻¹; refine (hscaled.mono
    ?_).congr (ae_of_all _ fun ω ↦ by simp [sampleMeanVec_apply]); rw [Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← NNReal.coe_le_coe]; change ((N : ℝ)⁻¹) ^ 2 *
    (((N : ℝ≥0) : ℝ) * (c : ℝ)) ≤ (c : ℝ) / ((N : ℝ≥0) : ℝ); have halg : ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ)
    * (c : ℝ)) = ((N : ℝ)⁻¹ * (N : ℝ)) * ((c : ℝ) / (N : ℝ)) := (by rw [div_eq_mul_inv]; ring); rw
    [NNReal.coe_natCast, halg, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)), one_mul]

private lemma centered_iid_subG [NeZero N] {X : Fin N → Ω → EuclideanSpace ℝ ι} (h_indep : iIndepFun
    X P) (h_ident : ∀ k : Fin N, IdentDistrib (X k) (X 0) P P) {c : ℝ≥0} (h_subG : IsSubgaussianVec
    (fun ω ↦ X 0 ω - ∫ ω', X 0 ω' ∂P) c P) :
    let Y : Fin N → Ω → EuclideanSpace ℝ ι := fun k ω ↦ X k ω - ∫ ω', X 0 ω' ∂P
    iIndepFun Y P ∧ (∀ k, IdentDistrib (Y k) (Y 0) P P) ∧ (∀ k, IsSubgaussianVec (Y k) c P) ∧
      AEMeasurable (fun ω k ↦ Y k ω) P := by
  intro Y; set μ := ∫ ω', X 0 ω' ∂P; have hYi (k : Fin N) : IdentDistrib (Y k) (Y 0) P P := (h_ident
    k).comp (measurable_id.sub_const μ); exact ⟨h_indep.comp (fun _ ↦ (· - μ)) fun _ ↦
    measurable_id.sub_const μ, hYi, fun k u ↦ (h_subG u).congr_identDistrib ((hYi k).symm.comp
    (innerSL ℝ u).measurable), AEMeasurable.of_eval fun k ↦ (hYi k).aemeasurable_fst⟩
end SubgaussianHelpers
section SubgaussianRisk
variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] {N :
    ℕ} [NeZero N] {X : Fin N → Ω → EuclideanSpace ℝ ι} {c : ℝ≥0} (h_indep : iIndepFun X P) (h_ident
    : ∀ k : Fin N, IdentDistrib (X k) (X 0) P P) (h_subG : IsSubgaussianVec (fun ω ↦ X 0 ω - ∫ ω', X
    0 ω' ∂P) c P)
include h_indep h_ident h_subG
private lemma empiricalCovMatrix_frobSq_integral_le_aux : Integrable (fun ω ↦ ∑ i : ι, ∑ j : ι,
    (empiricalCovMatrix (fun k ↦ X k ω) i j - covMatrix (P.map (X 0)) i j) ^ 2) P ∧ ∫ ω, ∑ i : ι, ∑
    j : ι, (empiricalCovMatrix (fun k ↦ X k ω) i j - covMatrix (P.map (X 0)) i j) ^ 2 ∂P ≤ 144 * (c
    : ℝ) ^ 2 * ((Fintype.card ι : ℝ) ^ 2 / (N : ℝ)) := by
  have hN_pos : 0 < N := NeZero.pos N; have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne';
    set μ := ∫ ω', X 0 ω' ∂P; set M := covMatrix (P.map (X 0)); set Y : Fin N → Ω → EuclideanSpace ℝ
    ι := fun k ω ↦ X k ω - μ; obtain ⟨hY_indep, hY_ident, hY_subG, hY_pi⟩ := centered_iid_subG
    h_indep h_ident h_subG
  have htr_cov (ω : Ω) : empiricalCovMatrix (fun k ↦ X k ω) = empiricalCovMatrix (fun k ↦ Y k ω)
    := by simp [Y, sub_eq_add_neg]
  simp_rw [htr_cov]
  have hcov_entry (i j : ι) : Integrable (fun ω ↦ (empiricalCovMatrix (fun k ↦ Y k ω) i j - M i j)
    ^ 2) P ∧ ∫ ω, (empiricalCovMatrix (fun k ↦ Y k ω) i j - M i j) ^ 2 ∂P ≤ 144 * (c : ℝ) ^ 2 / (N
    : ℝ) := by
    set Z : Fin N → Ω → ℝ := fun k ω ↦ (Y k ω).ofLp i * (Y k ω).ofLp j; set b : Ω → ℝ := fun ω ↦
      (sampleMeanVec (fun k ↦ Y k ω)).ofLp i * (sampleMeanVec (fun k ↦ Y k ω)).ofLp j;
      have hpm : Measurable (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i * v.ofLp j) :=
      (PiLp.continuous_apply 2 _ i).measurable.mul (PiLp.continuous_apply 2 _ j).measurable; have
      hZ_indep : iIndepFun Z P := hY_indep.comp (fun _ v ↦ v.ofLp i * v.ofLp j) (fun _ ↦ hpm); have
      hZ_int2 (k : Fin N) : Integrable (fun ω ↦ (Z k ω) ^ 2) P ∧ ∫ ω, (Z k ω) ^ 2 ∂P ≤ 36 * (c : ℝ)
      ^ 2 := integral_mul_sq_le_of_hasSubgaussianMGF ((hY_subG
      k).hasSubgaussianMGF_coord_euclideanSpace i) ((hY_subG
      k).hasSubgaussianMGF_coord_euclideanSpace j)
    have hZ_Lp (k : Fin N) : MemLp (Z k) 2 P := (memLp_two_iff_integrable_sq (((hY_subG
      k).hasSubgaussianMGF_coord_euclideanSpace i).aestronglyMeasurable.mul ((hY_subG
      k).hasSubgaussianMGF_coord_euclideanSpace j).aestronglyMeasurable)).2 (hZ_int2 k).1; set SZ :
      Ω → ℝ := ∑ k : Fin N, Z k; have hSZ_Lp : MemLp SZ 2 P := memLp_finsetSum' Finset.univ fun k _
      ↦ hZ_Lp k
    have hSZ_mean : P[SZ] = (N : ℝ) * M i j := by
      simp_rw [SZ, Finset.sum_apply]; rw [integral_finsetSum _ fun k _ ↦ (hZ_Lp k).integrable
        one_le_two]; have hM (k : Fin N) : ∫ ω, Z k ω ∂P = M i j := ((hY_ident k).comp
        hpm).integral_eq.trans (covMatrix_map_eq_integral_centered h_subG i j).symm; simp [hM]
    have hSZ_var : ∫ ω, (SZ ω - P[SZ]) ^ 2 ∂P ≤ (N : ℝ) * (36 * (c : ℝ) ^ 2) := by
      rw [← variance_eq_integral hSZ_Lp.aemeasurable, IndepFun.variance_sum (fun k _ ↦ hZ_Lp k) (fun
        k _ l _ hne ↦ hZ_indep.indepFun hne)]; exact (Finset.sum_le_sum fun k _ ↦
        (variance_le_expectation_sq (hZ_Lp k).aestronglyMeasurable).trans (hZ_int2 k).2).trans_eq
        (by simp)
    have hm_int := integral_mul_sq_le_of_hasSubgaussianMGF (hasSubgaussianMGF_sampleMean_coord_div
      hY_indep hY_subG i) (hasSubgaussianMGF_sampleMean_coord_div hY_indep hY_subG j)
    have hm_bd : ∫ ω, (b ω) ^ 2 ∂P ≤ 36 * (c : ℝ) ^ 2 / (N : ℝ) := by
      have h1 := hm_int.2; simp only [NNReal.coe_div, NNReal.coe_natCast] at h1; refine h1.trans ?_;
        rw [div_pow, ← mul_div_assoc]; exact div_le_div_of_nonneg_left (by positivity)
        (Nat.cast_pos.mpr hN_pos) (by nlinarith [(by exact_mod_cast hN_pos : (1 : ℝ) ≤ N)])
    have hmeas_c : AEStronglyMeasurable (fun ω ↦ (empiricalCovMatrix (fun k ↦ Y k ω) i j - M i j) ^
      2) P := (((continuous_empiricalCovMatrix_entry_aux i j).sub
      (continuous_const : Continuous fun _ : SVec ι N ↦ M i j)).pow 2).measurable.comp_aemeasurable
      hY_pi |>.aestronglyMeasurable
    obtain ⟨hi, hle⟩ := int_and_le_lin2 (f := fun ω ↦ (empiricalCovMatrix (fun k ↦ Y k ω) i j - M i
      j) ^ 2) (g₁ := fun ω ↦ (SZ ω - P[SZ]) ^ 2) (g₂ := fun ω ↦ (b ω) ^ 2) (mul_nonneg zero_le_two
      (sq_nonneg (N : ℝ)⁻¹)) zero_le_two hmeas_c (fun _ ↦ sq_nonneg _) ⟨(hSZ_Lp.sub (memLp_const
      P[SZ])).integrable_sq, hSZ_var⟩ ⟨hm_int.1, hm_bd⟩ fun ω ↦ by
        have hd : empiricalCovMatrix (fun k ↦ Y k ω) i j - M i j = (N : ℝ)⁻¹ * (SZ ω - P[SZ]) - b ω
          := by
          rw [empiricalCovMatrix_eq_sub_aux hN_pos, hSZ_mean, mul_sub, inv_mul_cancel_left₀ hN_ne];
            simp only [SZ, Z, b, Finset.sum_apply]; ring
        rw [hd]; nlinarith [sq_nonneg ((N : ℝ)⁻¹ * (SZ ω - P[SZ]) + b ω)]
    have halg : 2 * ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) * (36 * (c : ℝ) ^ 2)) + 2 * (36 * (c : ℝ) ^ 2 / (N :
      ℝ)) = ((N : ℝ)⁻¹ * (N : ℝ) + 1) * (72 * (c : ℝ) ^ 2 / (N : ℝ)) :=
      (by simp only [div_eq_mul_inv]; ring); refine ⟨hi, hle.trans_eq ?_⟩; rw [halg, inv_mul_cancel₀
      hN_ne]; ring
  obtain ⟨hint, hle⟩ := integral_finsetSum_le_const Finset.univ fun i _ ↦
    integral_finsetSum_le_const Finset.univ fun j _ ↦ hcov_entry i j; exact
    ⟨hint, hle.trans_eq (by simp only [Finset.card_univ]; ring)⟩

omit [IsProbabilityMeasure P] in
theorem sampleLedoitWolfBetaBarSq_integral_le : Integrable (fun ω ↦ sampleLedoitWolfBetaBarSq (fun k
    ↦ X k ω)) P ∧ ∫ ω, sampleLedoitWolfBetaBarSq (fun k ↦ X k ω) ∂P ≤ 576 * (c : ℝ) ^ 2 *
    ((Fintype.card ι : ℝ) / (N : ℝ)) := by
  have hN_pos : 0 < N := NeZero.pos N; have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne';
    set μ := ∫ ω', X 0 ω' ∂P; set Y : Fin N → Ω → EuclideanSpace ℝ ι := fun k ω ↦ X k ω - μ; obtain
    ⟨hY_indep, _, hY_subG, hY_pi⟩ := centered_iid_subG h_indep h_ident h_subG
  have htr_b (ω : Ω) : sampleLedoitWolfBetaBarSq (fun k ↦ X k ω) = sampleLedoitWolfBetaBarSq (fun k
    ↦ Y k ω) := by
    simpa [Y, sub_eq_add_neg] using (sampleLedoitWolfBetaBarSq_translate (fun k ↦ X k ω) (-μ)).symm
  simp_rw [htr_b]; set R : Fin N → Ω → EuclideanSpace ℝ ι := fun k ω ↦ Y k ω - sampleMeanVec
    (fun l ↦ Y l ω)
  have hmean_subG (r : ι) : HasSubgaussianMGF (fun ω ↦ (sampleMeanVec (fun l ↦ Y l ω)).ofLp
    r) c P := by
    refine (hasSubgaussianMGF_sampleMean_coord_div hY_indep hY_subG r).mono ?_; rw [←
      NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_natCast]; exact div_le_self c.coe_nonneg
      (by exact_mod_cast hN_pos)
  have hres_subG (k : Fin N) (r : ι) : HasSubgaussianMGF (fun ω ↦ (R k ω).ofLp r) (4 * c) P := by
    have hadd := ((hY_subG k).hasSubgaussianMGF_coord_euclideanSpace r).add (hmean_subG r).neg
    have hpar : (c.sqrt + c.sqrt) ^ 2 = 4 * c := by
      have h1 : (c.sqrt + c.sqrt) ^ 2 = 4 * (c.sqrt ^ 2) := (by ring); rw [h1, NNReal.sq_sqrt]
    exact (hpar ▸ hadd).congr (ae_of_all _ fun ω ↦ by simp [R, Y, μ, sub_eq_add_neg])
  have hA_int (k : Fin N) (i j : ι) : Integrable (fun ω ↦ ((R k ω).ofLp i * (R k ω).ofLp j) ^ 2) P ∧
    ∫ ω, ((R k ω).ofLp i * (R k ω).ofLp j) ^ 2 ∂P ≤ 576 * (c : ℝ) ^ 2 := by
    obtain ⟨hint, hle⟩ := integral_mul_sq_le_of_hasSubgaussianMGF (hres_subG k i) (hres_subG k j);
      exact ⟨hint, hle.trans_eq (by push_cast; ring)⟩
  have hpt_dom (ω : Ω) : sampleLedoitWolfBetaBarSq (fun k ↦ Y k ω) ≤ ((Fintype.card ι : ℝ) * (N : ℝ)
    ^ 2)⁻¹ * ∑ k : Fin N, ∑ i : ι, ∑ j : ι, ((R k ω).ofLp i * (R k ω).ofLp j) ^ 2 := by
    rw [sampleLedoitWolfBetaBarSq]; refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (mul_nonneg
      (Nat.cast_nonneg _) (sq_nonneg _)))
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ ↦ ?_; set A : Fin N → ℝ := fun k ↦ (R k ω).ofLp i * (R k
      ω).ofLp j; set Sij := empiricalCovMatrix (fun k ↦ Y k ω) i j
    have hmean : ∑ k : Fin N, A k = (N : ℝ) * Sij := by
      rw [show Sij = (N : ℝ)⁻¹ * ∑ k, A k from empiricalCovMatrix_apply _ i j, mul_inv_cancel_left₀
        hN_ne]
    have hsub (k : Fin N) : (A k) ^ 2 - (A k - Sij) ^ 2 = 2 * Sij * A k - Sij ^ 2 := (by ring)
    have hexp : ∑ k : Fin N, (A k) ^ 2 - ∑ k : Fin N, (A k - Sij) ^ 2 = (N : ℝ) * Sij ^ 2 := by
      rw [← Finset.sum_sub_distrib]; simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum, hmean,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    nlinarith [sq_nonneg Sij]
  obtain ⟨hsum_int, hsum_le⟩ := integral_finsetSum_le_const Finset.univ fun k _ ↦
    integral_finsetSum_le_const Finset.univ fun i _ ↦ integral_finsetSum_le_const Finset.univ fun j
    _ ↦ hA_int k i j; have hmeas_b :=
    (continuous_sampleLedoitWolfBetaBarSq.measurable.comp_aemeasurable hY_pi).aestronglyMeasurable
  obtain ⟨hint_b, hle_b⟩ := int_and_le_lin2 (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _)
    (sq_nonneg _))) le_rfl hmeas_b (fun _ ↦ sampleLedoitWolfBetaBarSq_nonneg _) ⟨hsum_int, hsum_le⟩
    ⟨integrable_zero _ _ _, le_rfl⟩ fun ω ↦ by simpa using hpt_dom ω
  refine ⟨hint_b, ?_⟩; rcases isEmpty_or_nonempty ι with _ | _
  · simp [sampleLedoitWolfBetaBarSq]
  · simp only [Finset.card_univ, Fintype.card_fin, zero_mul, add_zero] at hle_b
    set p := (Fintype.card ι : ℝ); have hp_ne : p ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have halg : p * (N : ℝ) ^ 2 * (576 * (c : ℝ) ^ 2 * (p / (N : ℝ))) = p * (N : ℝ) * 576 * (c : ℝ)
      ^ 2 * ((N : ℝ) * (p / (N : ℝ))) := (by ring); refine hle_b.trans_eq ?_; apply
      mul_left_cancel₀ (mul_ne_zero hp_ne (pow_ne_zero 2 hN_ne)); rw [mul_inv_cancel_left₀
      (mul_ne_zero hp_ne (pow_ne_zero 2 hN_ne)), halg, mul_div_cancel₀ _ hN_ne]; ring
section WithDecidable
variable [DecidableEq ι]
theorem sampleLedoitWolfDelta_sq_integral_le [Nonempty ι]
    (ha : 0 < ledoitWolfDispersionSq (covMatrix
    (P.map (X 0)))) : ∫ ω, (sampleLedoitWolfDelta (fun k ↦ X k ω)) ^ 2 ∂P ≤ 2880 * (c : ℝ) ^ 2 *
    ((Fintype.card ι : ℝ) / ((N : ℝ) * ledoitWolfDispersionSq (covMatrix (P.map (X 0))))) := by
  set M := covMatrix (P.map (X 0)); set aSq := ledoitWolfDispersionSq M; set p :=
    (Fintype.card ι : ℝ);
    have hp : p ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero; have hp0 : 0 < p :=
    Nat.cast_pos.mpr Fintype.card_pos; have hmeas := ((measurable_sampleLedoitWolfDelta.pow_const
    2).comp_aemeasurable (AEMeasurable.of_eval fun k ↦ (h_ident
    k).aemeasurable_fst)).aestronglyMeasurable
  obtain ⟨_, hle⟩ := int_and_le_lin2 (a₁ := 2 / aSq) (a₂ := 12 / (p * aSq)) (div_nonneg zero_le_two
    ha.le) (div_nonneg (by norm_num) (mul_nonneg hp0.le ha.le)) hmeas (fun _ ↦ sq_nonneg _)
    (sampleLedoitWolfBetaBarSq_integral_le h_indep h_ident h_subG)
    (empiricalCovMatrix_frobSq_integral_le_aux h_indep h_ident h_subG) fun ω ↦ by
      have h1 := mul_le_mul_of_nonneg_right (sq_sampleLedoitWolfDelta_mul_alphaSq_le (fun k ↦ X k ω)
        M) (inv_nonneg.mpr ha.le); rw [mul_inv_cancel_right₀ ha.ne'] at h1; refine h1.trans_eq ?_;
        simp only [normFrobSq, Matrix.sub_apply, div_eq_mul_inv, mul_inv, p, aSq, M]; ring
  have halg : (2 / aSq) * (576 * (c : ℝ) ^ 2 * (p / (N : ℝ))) + (12 / (p * aSq)) * (144 * (c : ℝ) ^
    2 * (p ^ 2 / (N : ℝ))) = (1152 + p⁻¹ * p * 1728) * (c : ℝ) ^ 2 * (p / ((N : ℝ) * aSq)) :=
    (by simp only [div_eq_mul_inv, mul_inv]; ring); refine hle.trans_eq ?_; rw [halg,
    inv_mul_cancel₀ hp]; ring

/-- Non-asymptotic $O(1/N)$ squared Frobenius risk bound for `ledoitWolfEstimator`. -/
theorem ledoitWolf_frobSq_integral_le : Integrable (fun ω ↦ ∑ i : ι, ∑ j : ι, (ledoitWolfEstimator
    (fun k ↦ X k ω) i j - covMatrix (P.map (X 0)) i j) ^ 2) P ∧ ∫ ω, ∑ i : ι, ∑ j : ι,
    (ledoitWolfEstimator (fun k ↦ X k ω) i j - covMatrix (P.map (X 0)) i j) ^ 2 ∂P ≤ 6048 * (c : ℝ)
    ^ 2 * ((Fintype.card ι : ℝ) ^ 2 / (N : ℝ)) := by
  have hX_pi : AEMeasurable (fun ω k ↦ X k ω) P := AEMeasurable.of_eval fun k ↦ (h_ident
    k).aemeasurable_fst; have hmeas : AEMeasurable (fun ω ↦ ∑ i : ι, ∑ j : ι, (ledoitWolfEstimator
    (fun k ↦ X k ω) i j - covMatrix (P.map (X 0)) i j) ^ 2) P := Finset.aemeasurable_fun_sum _ fun i
    _ ↦ Finset.aemeasurable_fun_sum _ fun j _ ↦ (((measurable_ledoitWolfEstimator_apply i
    j).comp_aemeasurable hX_pi).sub_const _).pow_const 2; obtain ⟨hint_F, hle⟩ := int_and_le_lin2
    (by norm_num : (0 : ℝ) ≤ 26) (by positivity) hmeas.aestronglyMeasurable (fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (empiricalCovMatrix_frobSq_integral_le_aux h_indep h_ident h_subG)
    (sampleLedoitWolfBetaBarSq_integral_le h_indep h_ident h_subG) fun ω ↦
    sum_sq_ledoitWolfEstimator_sub_le_linear (fun k ↦ X k ω) _; exact
    ⟨hint_F, hle.trans_eq (by ring)⟩

theorem ledoitWolf_normFrobSq_integral_le : ∫ ω, normFrobSq (ledoitWolfEstimator (fun k ↦ X k ω) -
    covMatrix (P.map (X 0))) ∂P ≤ 6048 * (c : ℝ) ^ 2 * ((Fintype.card ι : ℝ) / (N : ℝ)) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [normFrobSq]
  · set p := (Fintype.card ι : ℝ); have hp : p ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have halg : p⁻¹ * (6048 * (c : ℝ) ^ 2 * (p ^ 2 / (N : ℝ))) = (p⁻¹ * p) * (6048 * (c : ℝ) ^ 2 *
      (p / (N : ℝ))) := (by simp only [div_eq_mul_inv]; ring); simp only [normFrobSq,
      Matrix.sub_apply, integral_const_mul]; refine (mul_le_mul_of_nonneg_left
      (ledoitWolf_frobSq_integral_le h_indep h_ident h_subG).2 (inv_nonneg.mpr (Nat.cast_nonneg
      _))).trans_eq ?_; rw [halg, inv_mul_cancel₀ hp, one_mul]

private lemma memLp_two_norm_ledoitWolfEstimator_sub : MemLp (fun ω ↦ ‖ledoitWolfEstimator (fun k ↦
    X k ω) - covMatrix (P.map (X 0))‖) 2 P := by
  have hmeas_op : AEStronglyMeasurable (fun ω ↦ ‖ledoitWolfEstimator (fun k ↦ X k ω) - covMatrix
    (P.map (X 0))‖) P := ((continuous_norm (E := Matrix ι ι ℝ)).comp (continuous_id.sub
    continuous_const)).measurable |>.comp_aemeasurable
    (measurable_ledoitWolfEstimator.comp_aemeasurable (AEMeasurable.of_eval fun k ↦ (h_ident
    k).aemeasurable_fst)) |>.aestronglyMeasurable
  have hdom : ∀ᵐ ω ∂P, ‖(‖ledoitWolfEstimator (fun k ↦ X k ω) - covMatrix (P.map (X 0))‖) ^ 2‖ ≤ ∑ i
      : ι, ∑ j : ι, (ledoitWolfEstimator (fun k ↦ X k ω) i j - covMatrix (P.map (X 0)) i j) ^ 2 :=
    ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact l2_opNorm_sq_le_sum_sq_aux _
  exact (memLp_two_iff_integrable_sq hmeas_op).2 (Integrable.mono' (ledoitWolf_frobSq_integral_le
    h_indep h_ident h_subG).1 (hmeas_op.pow 2) hdom)

theorem integrable_norm_ledoitWolfEstimator_sub : Integrable (fun ω ↦ ‖ledoitWolfEstimator (fun k ↦
    X k ω) - covMatrix (P.map (X 0))‖) P := (memLp_two_norm_ledoitWolfEstimator_sub h_indep h_ident
    h_subG).integrable one_le_two

/-- Non-asymptotic $O(1/\sqrt{N})$ expected operator-norm error bound for `ledoitWolfEstimator`. -/
theorem ledoitWolf_l2_opNorm_integral_le : ∫ ω, ‖ledoitWolfEstimator (fun k ↦ X k ω) - covMatrix
    (P.map (X 0))‖ ∂P ≤ 78 * (c : ℝ) * (Fintype.card ι : ℝ) / Real.sqrt (N : ℝ) := by
  set g : Ω → ℝ := fun ω ↦ ‖ledoitWolfEstimator (fun k ↦ X k ω) - covMatrix (P.map (X 0))‖; have
    hg_Lp : MemLp g 2 P := memLp_two_norm_ledoitWolfEstimator_sub h_indep h_ident h_subG; obtain
    ⟨hint_F, hle_F⟩ := ledoitWolf_frobSq_integral_le h_indep h_ident h_subG
  have hjensen : (∫ ω, g ω ∂P) ^ 2 ≤ ∫ ω, (g ω) ^ 2 ∂P := by
    have hv := variance_nonneg g P; rw [variance_eq_sub hg_Lp] at hv; exact sub_nonneg.mp hv
  have hg2_le : ∫ ω, (g ω) ^ 2 ∂P ≤ (78 * (c : ℝ) * (Fintype.card ι : ℝ) / Real.sqrt (N : ℝ)) ^ 2 :=
    by
    refine ((integral_mono hg_Lp.integrable_sq hint_F fun _ ↦ l2_opNorm_sq_le_sum_sq_aux _).trans
      hle_F).trans ?_; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg N), ← mul_div_assoc]; exact
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ((c : ℝ) * Fintype.card ι)])
      (Nat.cast_nonneg N)
  have hrhs : 0 ≤ 78 * (c : ℝ) * (Fintype.card ι : ℝ) / Real.sqrt (N : ℝ) := div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) c.coe_nonneg) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _);
    have habs := sq_le_sq.mp (hjensen.trans hg2_le); rwa [abs_of_nonneg (integral_nonneg fun _ ↦
    norm_nonneg _), abs_of_nonneg hrhs] at habs
end WithDecidable
end SubgaussianRisk
/-! ### 4. Nontrivial `Fin 2` Witness -/
theorem exists_fin2_ledoitWolf_posDef_witness : ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 3 →
    EuclideanSpace ℝ (Fin 2)), M.PosDef ∧ 0 < ledoitWolfDispersionSq M ∧
      (empiricalCovMatrix x).det = 0
    ∧ sampleLedoitWolfDelta x = 1 / 3 ∧ 0 < sampleLedoitWolfDelta x ∧ sampleLedoitWolfDelta x < 1 ∧
    (ledoitWolfEstimator x).PosDef := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]; let x : Fin 3 → EuclideanSpace ℝ (Fin
    2) := ![WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]]; have hmean :
    sampleMeanVec x = 0 :=
    (by ext i; fin_cases i <;> simp [sampleMeanVec_apply, x, Fin.sum_univ_three])
  have hS (i j : Fin 2) : empiricalCovMatrix x i j = if i = 0 ∧ j = 0 then 2 / 3 else 0 := by
    fin_cases i <;> fin_cases j <;> simp [empiricalCovMatrix_apply, hmean, x, Fin.sum_univ_three];
      norm_num
  have hm : sampleLedoitWolfScale x = 1 / 3 := by
    simp only [sampleLedoitWolfScale, ledoitWolfScale, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_two, hS, Fintype.card_fin]; norm_num
  have hd : sampleLedoitWolfDistSq x = 1 / 9 := by
    rw [sampleLedoitWolfDistSq, ledoitWolfDispersionSq, ← sampleLedoitWolfScale, hm]
    simp only [Fin.sum_univ_two, hS, Matrix.one_apply, Fintype.card_fin]; norm_num
  have hb : sampleLedoitWolfBetaBarSq x = 1 / 27 := by
    rw [sampleLedoitWolfBetaBarSq]; simp only [hmean, sub_zero, Fin.sum_univ_three,
      Fin.sum_univ_two, hS, Fintype.card_fin, x, Matrix.cons_val_zero, Matrix.cons_val_one];
      norm_num
  have hδ : sampleLedoitWolfDelta x = 1 / 3 := by
    rw [sampleLedoitWolfDelta, sampleLedoitWolfBetaSq, hb, hd]; norm_num
  refine ⟨M, x, Matrix.posDef_diagonal_iff.mpr (fun i ↦ by fin_cases i <;> norm_num), ?_, ?_, hδ,
    (by linarith), (by linarith), posDef_ledoitWolfEstimator (by linarith) (by linarith)⟩
  · simp [ledoitWolfDispersionSq, ledoitWolfScale, M, Fin.sum_univ_two, Matrix.trace,
    Matrix.diag_apply,
      Matrix.diagonal_apply, Matrix.one_apply]; norm_num
  · rw [Matrix.det_fin_two]; simp only [hS]; norm_num
end ProbabilityTheory
