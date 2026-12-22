module

public import TauCeti.Probability.Moments.SubGaussian.ExponentialMoments
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Probability.Moments.Covariance.Basic
public import TauCeti.Probability.Moments.Covariance.InfiniteMeasure
import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.InnerProductSpace.BilinearNet
import TauCeti.Analysis.Normed.Module.CoveringNumber
/-!
# Sub-Gaussian and Bounded High-Dimensional Sample Covariance Concentration

Concentration and moment bounds for `ProbabilityTheory.empiricalCovMatrix` in `EuclideanSpace ℝ ι`.

## References

* Charlie Cowen-Breen, Alekh Agarwal, Stephen Bates, William W. Cohen, Jacob Eisenstein, et al.,
  *Multiple-Prediction-Powered Inference*, arXiv:2603.27414 (2026) (source licensed under CC BY
  4.0).
-/
public section
noncomputable section
open Filter MeasureTheory Metric Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory Topology
namespace ProbabilityTheory
section Helpers
variable {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
private abbrev Euc (ι : Type*) := EuclideanSpace ℝ ι

private abbrev vm (z : Euc ι) : Matrix ι ι ℝ := Matrix.vecMulVec z.ofLp z.ofLp

private abbrev fc (ι : Type*) [Fintype ι] : ℝ := (Fintype.card ι : ℝ)

private abbrev covM (μ : Measure (Euc ι)) := TauCeti.covMatrix μ

private abbrev lux (p : ℝ) (f : Ω → ℝ) (P : Measure Ω) := eLuxemburgNorm (expPowerYoung p) f P

private abbrev IdD (f g : Ω → α) (P : Measure Ω) := IdentDistrib f g P P

private abbrev SGV [Fintype ι] (Y : Ω → Euc ι) (c : ℝ≥0) (P : Measure Ω) := IsSubgaussianVec Y c P

private abbrev SGM (Y : Ω → ℝ) (c : ℝ≥0) (P : Measure Ω) := HasSubgaussianMGF Y c P
end Helpers
/-! ### 1. Sample Mean Vector and Centered Empirical Covariance Matrix -/
section EmpiricalCovariance
variable {ι : Type*} {N : ℕ}
section SampleDefs
variable (x : Fin N → EuclideanSpace ℝ ι)
/-- Empirical mean vector in `EuclideanSpace ℝ ι`. -/
@[expose] def sampleMeanVec : EuclideanSpace ℝ ι := (N : ℝ)⁻¹ • ∑ j : Fin N, x j

lemma sampleMeanVec_def : sampleMeanVec x = (N : ℝ)⁻¹ • ∑ j : Fin N, x j := rfl

@[simp, grind =] lemma sampleMeanVec_apply (i : ι) : (sampleMeanVec x).ofLp i = (N : ℝ)⁻¹ * ∑ j :
  Fin N, (x j).ofLp i := by simp [sampleMeanVec_def]

/-- Centered empirical covariance matrix in `Matrix ι ι ℝ`. -/
@[expose] def empiricalCovMatrix : Matrix ι ι ℝ := (N : ℝ)⁻¹ • ∑ j : Fin N, Matrix.vecMulVec (x j -
  sampleMeanVec x).ofLp (x j - sampleMeanVec x).ofLp

lemma empiricalCovMatrix_def : empiricalCovMatrix x = (N : ℝ)⁻¹ • ∑ j : Fin N, Matrix.vecMulVec (x j
  - sampleMeanVec x).ofLp (x j - sampleMeanVec x).ofLp := rfl

@[simp, grind =] lemma empiricalCovMatrix_apply (a b : ι) : empiricalCovMatrix x a b = (N : ℝ)⁻¹ * ∑
  j : Fin N, ((x j).ofLp a - (sampleMeanVec x).ofLp a) * ((x j).ofLp b - (sampleMeanVec x).ofLp b)
  := by simp [empiricalCovMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- `empiricalCovMatrix x` is symmetric over `ℝ`. -/
theorem isSymm_empiricalCovMatrix : (empiricalCovMatrix x).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, empiricalCovMatrix_apply]; exact (congrArg ((N : ℝ)⁻¹
    * ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _))

/-- `empiricalCovMatrix x` is Hermitian. -/
theorem isHermitian_empiricalCovMatrix : (empiricalCovMatrix x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_empiricalCovMatrix x)

/-- `empiricalCovMatrix x` is positive semidefinite. -/
theorem posSemidef_empiricalCovMatrix : (empiricalCovMatrix x).PosSemidef := by
  refine (Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ↦ .add) .zero fun j _ ↦ ?_).smul
    (by positivity); set w := (x j - sampleMeanVec x).ofLp
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by ext; simp [Matrix.vecMulVec_apply, mul_comm]), fun v
    ↦ (sq_nonneg (v.sum fun a xa ↦ xa * w a)).trans_eq ?_⟩; simp only [Finsupp.sum, star_trivial,
    Matrix.vecMulVec_apply, sq, Finset.sum_mul, Finset.mul_sum]; exact (Finset.sum_congr rfl fun _ _
    ↦ Finset.sum_congr rfl fun _ _ ↦ (by ring))

/-- Translation invariance of `empiricalCovMatrix`. -/
@[simp] theorem empiricalCovMatrix_translate (c : EuclideanSpace ℝ ι) : empiricalCovMatrix (fun j ↦
  x j + c) = empiricalCovMatrix x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp [empiricalCovMatrix_def]
  have hm : (sampleMeanVec (fun j ↦ x j + c) = sampleMeanVec x + c) := (by
    ext i; simp [sampleMeanVec_apply, Finset.sum_add_distrib, mul_add, (Nat.cast_ne_zero.mpr hN.ne'
      : (N : ℝ) ≠ 0)]); simp only [empiricalCovMatrix_def, hm, add_sub_add_right_eq_sub]
end SampleDefs
@[simp] lemma sampleMeanVec_zero (x : Fin 0 → EuclideanSpace ℝ ι) : sampleMeanVec x = 0 := by
  simp [sampleMeanVec_def]

@[simp] lemma empiricalCovMatrix_zero (x : Fin 0 → EuclideanSpace ℝ ι) : empiricalCovMatrix x = 0
  := by simp [empiricalCovMatrix_def]

private abbrev sMn (x : Fin N → Euc ι) : Euc ι := sampleMeanVec x

private abbrev empC (x : Fin N → Euc ι) : Matrix ι ι ℝ := empiricalCovMatrix x

/-- Centering decomposition of `empiricalCovMatrix` ($N > 0$). -/
theorem empiricalCovMatrix_eq_uncentered_sub (hN : 0 < N) (x : Fin N → EuclideanSpace ℝ ι) (μ :
  EuclideanSpace ℝ ι) : empiricalCovMatrix x = (N : ℝ)⁻¹ • ∑ j : Fin N, Matrix.vecMulVec (x j -
  μ).ofLp (x j - μ).ofLp - Matrix.vecMulVec (sampleMeanVec x - μ).ofLp (sampleMeanVec x - μ).ofLp
  := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; set y := (fun j ↦ x j - μ)
  have hy1 : (empiricalCovMatrix x = empC y) := (by simp [y, empC, sub_eq_add_neg])
  have hy2 : (sampleMeanVec x - μ = sMn y) := (by
    ext i; simp [y, sMn, sampleMeanVec_apply, Finset.sum_sub_distrib, mul_sub, hN0]); rw [hy1, hy2]
  ext a b; simp only [empC, empiricalCovMatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul]; have hs (c : ι) : (∑ j : Fin N, (y
    j).ofLp c = (N : ℝ) * (sMn y).ofLp c) := (by simp [sMn, sampleMeanVec_apply]; field_simp [hN0])
  simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hs a, hs b]
  field_simp [hN0]; ring

@[fun_prop] private lemma cPrj (i : ι) : Continuous (fun z : Euc ι ↦ z.ofLp i) := (continuous_apply
  i).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).continuous

private lemma linV [Fintype ι] [DecidableEq ι] (u w : Euc ι) : (vm u).toEuclideanLin w = ⟪u, w⟫_ℝ •
  u := by
  ext i; simp [vm, Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec, PiLp.inner_apply, dotProduct,
    mul_comm]
open scoped Matrix.Norms.L2Operator
private lemma opZ [Fintype ι] [DecidableEq ι] [IsEmpty ι] (M : Matrix ι ι ℝ) : ‖M‖ = 0 :=
  Subsingleton.elim M 0 ▸ norm_zero

private lemma opV [Fintype ι] [DecidableEq ι] (u : Euc ι) : ‖vm u‖ ≤ ‖u‖ ^ 2 := by
  rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]; refine ((LinearMap.toContinuousLinearMap
    _).opNorm_le_bound (sq_nonneg ‖u‖) fun w ↦ ?_); change ‖(vm u).toEuclideanLin w‖ ≤ _; rw [linV,
    norm_smul, Real.norm_eq_abs]; exact ((mul_le_mul_of_nonneg_right (abs_real_inner_le_norm u w)
    (norm_nonneg u)).trans_eq (by ring))

/-- Operator-norm triangle bound from the centering decomposition. -/
theorem l2_opNorm_empiricalCovMatrix_sub_le [Fintype ι] [DecidableEq ι] (hN : 0 < N) (x : Fin N →
  EuclideanSpace ℝ ι) (μ : EuclideanSpace ℝ ι) (Sig : Matrix ι ι ℝ) : ‖empiricalCovMatrix x - Sig‖ ≤
  ‖(N : ℝ)⁻¹ • ∑ j : Fin N, Matrix.vecMulVec (x j - μ).ofLp (x j - μ).ofLp - Sig‖ + ‖sampleMeanVec x
  - μ‖ ^ 2 := by
  rw [empiricalCovMatrix_eq_uncentered_sub hN x μ, sub_right_comm]; linarith [(norm_sub_le ((N :
    ℝ)⁻¹ • ∑ j, vm (x j - μ) - Sig) (vm (sMn x - μ))), (opV (sMn x - μ))]

private lemma iVm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι] {Z : Ω
  → Euc ι} (hZ : MemLp Z 2 P) : Integrable (fun ω ↦ vm (Z ω)) P := by
  refine ((memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).mp hZ).mono'
    ((continuous_matrix fun _ _ ↦ ?_).comp_aestronglyMeasurable hZ.aestronglyMeasurable) (ae_of_all
    _ fun ω ↦ opV (Z ω)); simp_rw [vm, Matrix.vecMulVec_apply]; fun_prop

private lemma iEmp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] [Fintype ι]
  [DecidableEq ι] {X : Fin N → Ω → Euc ι} {μ : Euc ι} (S : Matrix ι ι ℝ) (hL2 : ∀ j, MemLp (fun ω ↦
  X j ω - μ) 2 P) : Integrable (fun ω ↦ ‖empC (fun j ↦ X j ω) - S‖) P := by
  have hm : MemLp (fun ω ↦ (N : ℝ)⁻¹ • ∑ j, (X j ω - μ)) 2 P := by
    have hsm := (memLp_finsetSum Finset.univ
      fun j (_ : j ∈ Finset.univ) ↦ hL2 j).const_smul (N : ℝ)⁻¹
    refine hsm.ae_eq (ae_of_all _ fun ω ↦ ?_)
    simp
  have heq (ω : Ω) : (empC (fun j ↦ X j ω) = (N : ℝ)⁻¹ • ∑ j, vm
    (X j ω - μ - (N : ℝ)⁻¹ • ∑ k, (X k ω - μ))) := (by rw [show empC (fun j ↦ X j ω) = empC (fun j ↦
    X j ω - μ) by simp [empC, sub_eq_add_neg], empC, empiricalCovMatrix_def, sampleMeanVec_def])
  simp_rw [heq]; exact ((((integrable_finsetSum Finset.univ fun j _ ↦ iVm ((hL2 j).sub hm)).smul (N
    : ℝ)⁻¹).sub (integrable_const S)).norm)
end EmpiricalCovariance
/-! ### 2. Sub-Gaussian Moments and High-Dimensional Sample Covariance Concentration -/
section SubgaussianMomentsAndCovariance
variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
private lemma eh2 : exp (1 / 2) ≤ 2 := by
  have h := exp_add (1 / 2) (1 / 2); norm_num at h; nlinarith [exp_pos (1 / 2), exp_one_lt_d9]

private lemma lgP {a : ℝ} {n : ℕ} (ha : 0 < a) (h : a ≤ (2.7 : ℝ) ^ n) : log a ≤ n :=
  (log_le_iff_le_exp ha).mpr ((h.trans (pow_le_pow_left₀ (by norm_num)
  (by linarith [exp_one_gt_d9] : (2.7 : ℝ) ≤
      exp 1) n)).trans_eq (by rw [← exp_natCast_mul, mul_one]))

private lemma pow2m {X : Ω → ℝ} {c : ℝ≥0} (hX : SGM X c P) {m : ℕ} (hm : 0 < m) : Integrable (fun ω
  ↦ X ω ^ (2 * m)) P ∧ ∫ ω, X ω ^ (2 * m) ∂P ≤ 4 * ((2 * m).factorial : ℝ) * (c : ℝ) ^ m := by
  rcases eq_zero_or_pos c with rfl | hcp
  · have hae : ((fun ω ↦ X ω ^ (2 * m)) =ᵐ[P] 0) := (hX.ae_eq_zero_of_hasSubgaussianMGF_zero.mono
      fun ω h ↦ (by change X ω = 0 at h; simp [h, zero_pow (Nat.mul_ne_zero two_ne_zero hm.ne')]))
    exact ⟨(integrable_zero Ω ℝ P).congr hae.symm,
      (by rw [integral_congr_ae hae]; simp [zero_pow hm.ne'])⟩
  have hc : (0 : ℝ) < c := mod_cast hcp; set t : ℝ := (√c)⁻¹; have ht2 : (t ^ 2 = (c :
    ℝ)⁻¹) := (by simp [t, inv_pow, sq_sqrt hc.le]); let d := (fun ω ↦ exp (t * X ω) + exp (-t * X
    ω)); have hdi := (hX.integrable_exp_mul t).fun_add (hX.integrable_exp_mul (-t)); have hdle : (∫
    ω, d ω ∂P ≤ 4) := (by
    have h1 {s : ℝ} (hs : s ^ 2 = t ^ 2) : ∫ ω, exp (s * X ω) ∂P ≤ 2 := (hX.mgf_le s).trans
      (by rw [hs, ht2, mul_inv_cancel₀ hc.ne']; exact eh2); rw [integral_add (hX.integrable_exp_mul
      t) (hX.integrable_exp_mul (-t))]; linarith [h1 rfl, h1 (neg_sq t)]); set K : (ℝ) := (((2 *
    m).factorial : ℝ) * (c : ℝ) ^ m); have hpt (ω : Ω) : (X ω ^ (2 * m) ≤ K * d ω) := (by
    have hs : (|t * X ω| ^ (2 * m) ≤ d ω * ((2 * m).factorial : ℝ)) := (by
      rw [← div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]; refine ((pow_div_factorial_le_exp
        _ (abs_nonneg _) (2 * m)).trans ?_); dsimp [d]; rw [neg_mul]; exact ((abs_cases (t * X
        ω)).elim (fun h ↦ (by rw [h.1]; linarith [exp_pos (-(t * X ω))])) (fun h ↦
        (by rw [h.1]; linarith [exp_pos (t * X ω)])))); have hx : (X ω ^ (2 * m) = (c : ℝ) ^ m * |t
      * X ω| ^ (2 * m)) := by
        rw [pow_mul, pow_mul, sq_abs, mul_pow, ht2, mul_pow, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ hc.ne', one_pow, one_mul]
    rw [hx]; dsimp [K]; nlinarith [mul_le_mul_of_nonneg_left hs (pow_nonneg hc.le m)])
  have hi := (hdi.const_mul K).mono' (hX.aestronglyMeasurable.pow (2 * m)) (ae_of_all _ fun ω ↦
    (Real.norm_of_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m)).trans_le (hpt ω))
  refine ⟨hi, (integral_mono hi (hdi.const_mul K) hpt).trans ?_⟩; rw [integral_const_mul]
  nlinarith [mul_le_mul_of_nonneg_left hdle (by positivity : 0 ≤ K)]

/-- Scalar eighth-moment bound for `HasSubgaussianMGF`. -/
theorem HasSubgaussianMGF.integral_pow_eight_le {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c P)
  : ∫ ω, X ω ^ 8 ∂P ≤ 161280 * (c : ℝ) ^ 4 := (pow2m (P := P) hX (by decide : 0 < 4)).2.trans_eq
  (by norm_num)

private lemma mulSq {U V : Ω → ℝ} {c : ℝ≥0} (hU : SGM U c P) (hV : SGM V c P) : MemLp (fun ω ↦ U ω *
  V ω) 2 P ∧ ∫ ω, (U ω * V ω) ^ 2 ∂P ≤ 96 * (c : ℝ) ^ 2 := by
  have ha : Integrable (fun ω ↦ U ω ^ 4) P := (pow2m hU two_pos).1
  have hb : Integrable (fun ω ↦ V ω ^ 4) P := (pow2m hV two_pos).1
  have hd := (ha.fun_add hb).div_const 2
  have hp : ∀ ω, (U ω * V ω) ^ 2 ≤ (U ω ^ 4 + V ω ^ 4) / 2 := fun ω ↦ by
    rw [mul_pow]; nlinarith [sq_nonneg (U ω ^ 2 - V ω ^ 2)]
  have hm := hU.aestronglyMeasurable.mul hV.aestronglyMeasurable
  have hi := hd.mono' (hm.pow 2)
    (ae_of_all _ fun ω ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hp ω))
  refine ⟨(memLp_two_iff_integrable_sq hm).2 hi, (integral_mono hi hd hp).trans ?_⟩
  have hsq2 : √2 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [integral_div, integral_add ha hb]
  nlinarith [hU.integral_pow_four_le, hV.integral_pow_four_le, hsq2, sq_nonneg (c : ℝ)]

private lemma ep4 [Fintype ι] (v : Euc ι) : ‖v‖ ^ 4 ≤ fc ι * ∑ i : ι, v.ofLp i ^ 4 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : ι ↦ v.ofLp i ^ 2)
  rw [Finset.card_univ, ← EuclideanSpace.real_norm_sq_eq] at h; simpa only [← pow_mul] using h

private lemma nrmPow [Fintype ι] {Y : Ω → Euc ι} {c : ℝ≥0} (hY : SGV Y c P) {m : ℕ} (hm : 0 < m) {K
  : ℝ} (hK : 0 ≤ K) (hpt : ∀ v : Euc ι, ‖v‖ ^ (2 * m) ≤ K * ∑ i : ι, v.ofLp i ^ (2 * m)) : ∫ ω, ‖Y
  ω‖ ^ (2 * m) ∂P ≤ K * fc ι * (4 * ((2 * m).factorial : ℝ) * (c : ℝ) ^ m) := by
  have hc := (fun i ↦ pow2m (hY.hasSubgaussianMGF_coord_euclideanSpace i) hm)
  have hd := (integrable_finsetSum Finset.univ fun i _ ↦ (hc i).1).const_mul K; have hi := (hd.mono'
    (hY.integrable_norm_euclideanSpace.aestronglyMeasurable.pow (2 * m)) (ae_of_all _ fun ω ↦
    (Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)).trans_le (hpt (Y ω))))
  refine (integral_mono hi hd fun ω ↦ hpt (Y ω)).trans ?_; rw [integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ (hc i).1]; refine ((mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ (hc i).2) hK).trans_eq ?_); rw [Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]; dsimp [fc]; ring

/-- Euclidean fourth-moment bound for `IsSubgaussianVec`. -/
theorem IsSubgaussianVec.integral_norm_pow_four_le [Fintype ι] {Y : Ω → EuclideanSpace ℝ ι} {c :
  ℝ≥0} (hY : IsSubgaussianVec Y c P) : ∫ ω, ‖Y ω‖ ^ 4 ∂P ≤ 96 * (c : ℝ) ^ 2 * (Fintype.card ι : ℝ) ^
  2 := (nrmPow (P := P) hY two_pos (Nat.cast_nonneg _) ep4).trans_eq (by dsimp [fc]; norm_num; ring)

/-- Euclidean eighth-moment bound for `IsSubgaussianVec`. -/
theorem IsSubgaussianVec.integral_norm_pow_eight_le [Fintype ι] {Y : Ω → EuclideanSpace ℝ ι} {c :
  ℝ≥0} (hY : IsSubgaussianVec Y c P) : ∫ ω, ‖Y ω‖ ^ 8 ∂P ≤ 161280 * (c : ℝ) ^ 4 * (Fintype.card ι :
  ℝ) ^ 4 := by
  refine (nrmPow hY (by decide : 0 < 4) (pow_nonneg (Nat.cast_nonneg _) 3) fun v ↦ ?_).trans_eq
    (by dsimp [fc]; norm_num; ring); change ‖v‖ ^ 8 ≤ fc ι ^ 3 * ∑ i : ι, v.ofLp i ^ 8
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : ι ↦ v.ofLp i ^ 4)
  simp only [Finset.card_univ, ← pow_mul] at h2; refine ((show ‖v‖ ^ 8 = (‖v‖ ^ 4) ^ 2 by ring) ▸
    (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) 4) (ep4 v) 2).trans ?_); rw [mul_pow]; dsimp [fc]
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (fc ι))]

private lemma sgId [Fintype ι] {Y X₀ : Ω → Euc ι} {μ : Euc ι} {c : ℝ≥0} (hd : IdD Y X₀ P) (hg : SGV
  (fun ω ↦ X₀ ω - μ) c P) : SGV (fun ω ↦ Y ω - μ) c P := fun u ↦ (hg u).congr_identDistrib
  (hd.symm.comp (by fun_prop : Measurable fun z : Euc ι ↦ ⟪u, z - μ⟫_ℝ))

private lemma sgMn [Fintype ι] {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → Euc ι} {X₀ : Ω → Euc ι} {c :
  ℝ≥0} (hi : iIndepFun X P) (hd : ∀ j, IdD (X j) X₀ P) (hg : SGV (fun ω ↦ X₀ ω - ∫ ω', X₀ ω' ∂P) c
  P) : SGV (fun ω ↦ sMn (fun j ↦ X j ω) - ∫ ω', X₀ ω' ∂P) ((N : ℝ≥0)⁻¹ * c) P := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN; set μ := ∫ ω', X₀ ω' ∂P; have hmn : ((fun ω ↦ sMn
    (fun j ↦ X j ω) - μ) = fun ω ↦ (N : ℝ)⁻¹ • ∑ j, (X j ω - μ)) := (by
    ext ω i; simp [sMn, sampleMeanVec_apply, Finset.sum_sub_distrib, mul_sub, hNr.ne']); rw [hmn]
  exact ((IsSubgaussianVec.sum_of_iIndepFun (hi.comp (fun _ z ↦ z - μ) (fun _ ↦ by fun_prop)) (c :=
    fun _ ↦ c) (s := Finset.univ) fun j _ ↦ sgId (hd j) hg).const_smul (N : ℝ)⁻¹).mono (le_of_eq
    (by ext; push_cast; simp; field_simp [hNr.ne']))

private lemma iPrj [IsFiniteMeasure P] [Fintype ι] {X₀ : Ω → Euc ι} (hL2 : MemLp X₀ 2 P) (i : ι) :
  Integrable (fun ω ↦ (X₀ ω).ofLp i) P := by
  simpa only [id_eq, EuclideanSpace.coe_proj] using (hL2.continuousLinearMap_comp (𝕜 := ℝ)
    (EuclideanSpace.proj i)).integrable one_le_two

private lemma powCe [Fintype ι] (b : ℝ) (hb : 0 < b) : b ^ Fintype.card ι = exp (log b * fc ι) := by
  rw [← rpow_natCast, rpow_def_of_pos hb]

private lemma lp2S [Fintype ι] {Z : Ω → Euc ι} {c : ℝ≥0} (hm : AEMeasurable Z P) (hg : SGV Z c P) :
  MemLp Z 2 P := by
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 ?_
  simp_rw [EuclideanSpace.real_norm_sq_eq]; exact (integrable_finsetSum _ fun i _ ↦
    ((hg.hasSubgaussianMGF_coord_euclideanSpace i).memLp 2).integrable_sq)
variable [IsProbabilityMeasure P]
private lemma iTl {W : Ω → ℝ} (hWi : Integrable W P) {C α β L m M : ℝ} (hC : 0 < C) (hα : 0 ≤ α) (hβ
  : 0 < β) (hL : 1 ≤ L) (hm : 1 ≤ m) (hM : 0 ≤ M) (ht : ∀ x : ℝ, 0 < x → P.real {ω | C * (√(α * (m *
  L + x)) + β * (m * L + x)) < W ω} ≤ M * exp (-x)) : ∫ ω, W ω ∂P ≤ (m + 3 * M) * C * (√(α * L) + β
  * L) := by
  set a := √(α * L); set b := β * L; set B := C * (a + b); set A0 := m * B; have hBp : (0 <
    B) := (mul_pos hC (add_pos_of_nonneg_of_pos (sqrt_nonneg _) (mul_pos hβ (zero_lt_one.trans_le
    hL)))); let U := (fun ω ↦ max ((W ω - A0) / B) 0); have hUi : (Integrable U P) := (((hWi.sub'
    (integrable_const A0)).div_const B).sup (integrable_const 0)); have hWU : (∫ ω, W ω ∂P ≤ A0 + B
    * ∫ u in Ioi (0 : ℝ), P.real {ω | u < U ω}) := (by
    rw [← hUi.integral_eq_integral_meas_lt (ae_of_all _ fun _ ↦ le_max_right _ _)]
    have hptW (ω : Ω) : (W ω ≤ A0 + B * U ω) := (by linarith [(mul_div_cancel₀ (W ω - A0) hBp.ne'),
      (mul_le_mul_of_nonneg_left (le_max_left ((W ω - A0) / B) 0) hBp.le)])
    have h1 := integral_mono hWi ((integrable_const A0).fun_add (hUi.const_mul B)) hptW
    rwa [integral_add (integrable_const A0) (hUi.const_mul B), integral_const, probReal_univ,
      one_smul, integral_const_mul] at h1); let g := (fun u : ℝ ↦ 3 * M * exp (-u))
  have hgi : IntegrableOn g (Ioi 0) := (integrableOn_exp_neg_Ioi 0).const_mul (3 * M); have hpt : (∀
    u ∈ Ioi (0 : ℝ), P.real {ω | u < U ω} ≤ g u) := (by
    intro u hu0; have hu : 0 < u := mem_Ioi.mp hu0; set x := min (u ^ 2) u; have hsub : ({ω | u < U
      ω} ⊆ {ω | C * (√(α * (m * L + x)) + β * (m * L + x)) < W ω}) := (by
      intro ω hω; dsimp only [U, mem_ofPred_eq] at hω ⊢; have hBW : (A0 + B * u < W
        ω) := (by linarith [((lt_div_iff₀ hBp).mp ((lt_max_iff.mp hω).resolve_right (not_lt_of_gt
        hu))), (mul_comm u B)]); have h1 : (√(α * (m * L + x)) ≤ (m + u) * a) := (by
        have hm0 : 0 ≤ m := zero_le_one.trans hm
        have hL0 : 0 ≤ L := zero_le_one.trans hL
        have hx1 : x ≤ u ^ 2 := min_le_left (u ^ 2) u
        have hx2 : x ≤ u := min_le_right (u ^ 2) u
        have ha2 : a ^ 2 = α * L := sq_sqrt (mul_nonneg hα hL0)
        rw [← sqrt_sq (by positivity : 0 ≤ (m + u) * a), mul_pow, ha2]
        refine sqrt_le_sqrt ?_
        have hmx : m * L + x ≤ (m + u) ^ 2 * L := by
          have hm2 : m * L ≤ m ^ 2 * L :=
            mul_le_mul_of_nonneg_right (by nlinarith [hm]) hL0
          have h1' : x ≤ (2 * m * u + u ^ 2) * L :=
            (show x ≤ 2 * m * u + u ^ 2 by nlinarith [mul_nonneg hm0 hu.le, sq_nonneg u]).trans
              (le_mul_of_one_le_right (by positivity) hL)
          linarith [show (m + u) ^ 2 * L = m ^ 2 * L + (2 * m * u + u ^ 2) * L by ring]
        nlinarith [mul_le_mul_of_nonneg_left hmx hα])
      have h2 : (β * (m * L + x) ≤ (m + u) * b) := (by
        have hL0 : 0 ≤ L := zero_le_one.trans hL
        have hx2 : x ≤ u := min_le_right (u ^ 2) u
        have hmx : m * L + x ≤ (m + u) * L := by nlinarith
        dsimp only [b]
        nlinarith [mul_le_mul_of_nonneg_left hmx hβ.le])
      have hmC := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC.le; dsimp only [A0, B] at hBW
      linarith [show C * ((m + u) * a + (m + u) * b) = m * (C * (a + b)) + C * (a + b) * u by ring])
    refine (measureReal_mono hsub).trans ((ht x (lt_min (by positivity) hu)).trans ?_)
    have hexp2 : exp (-(u ^ 2)) ≤ 3 * exp (-u) := (exp_le_exp.mpr
      (by nlinarith [sq_nonneg (u - 1 / 2)] : -u ^ 2 ≤ 1 + (-u))).trans ((exp_add 1 (-u)).le.trans
      (mul_le_mul_of_nonneg_right (exp_one_lt_d9.le.trans (by norm_num)) (exp_nonneg _)))
    dsimp only [g, x]; exact ((min_choice (u ^ 2) u).elim (fun hmn ↦
      (by rw [hmn]; nlinarith [mul_le_mul_of_nonneg_left hexp2 hM])) (fun hmn ↦
      (by rw [hmn]; nlinarith [exp_nonneg (-u)])))); have hmi : (IntegrableOn (fun u : ℝ ↦ P.real {ω
    | u < U ω}) (Ioi 0)) := (hgi.mono' (Antitone.measurable fun _ _ hst ↦ measure_mono fun _ h ↦
    lt_of_le_of_lt hst h).ennreal_toReal.aestronglyMeasurable ((ae_restrict_mem
    measurableSet_Ioi).mono fun u hu ↦ (Real.norm_of_nonneg measureReal_nonneg).trans_le (hpt u
    hu))); have hle := (mul_le_mul_of_nonneg_left (setIntegral_mono_on hmi hgi measurableSet_Ioi
    hpt) hBp.le); have hgint : (∫ u in Ioi (0 : ℝ), g u = 3 * M) := (by
    dsimp [g]; rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]); rw [hgint] at hle
  dsimp only [A0, B, a, b] at hWU hle; linarith

private lemma prGt {f : Ω → ℝ} {τ δ : ℝ} (htail : P.real {ω | τ < f ω} ≤ δ) : 1 - δ ≤ P.real {ω | f
  ω ≤ τ} := by
  have h1 : (1 ≤ P.real {ω | f ω ≤ τ} + P.real ({ω | f ω ≤
    τ}ᶜ)) := (by simpa only [union_compl_self, probReal_univ] using (measureReal_union_le (μ := P)
    {ω | f ω ≤ τ} ({ω | f ω ≤ τ}ᶜ))); linarith [((measureReal_mono
    (by intro _ h; simpa using h : {ω | f ω ≤ τ}ᶜ ⊆ {ω | τ < f ω})).trans htail)]
variable [Fintype ι] {N : ℕ} {X : Fin N → Ω → EuclideanSpace ℝ ι} {X₀ : Ω → EuclideanSpace ℝ ι} {c :
  ℝ≥0}
private lemma lp2G (hm : AEMeasurable X₀ P) {μ : Euc ι} (hg : SGV (fun ω ↦ X₀ ω - μ) c P) : MemLp X₀
  2 P := ((lp2S (hm.sub_const μ) hg).add (memLp_const μ)).ae_eq (ae_of_all _ fun _ ↦ sub_add_cancel
  _ _)

private lemma iCov {Y : Ω → Euc ι} (hd : IdD Y X₀ P) (hL2 : MemLp X₀ 2 P) (a b : ι) : ∫ ω, ((Y
  ω).ofLp a - (∫ ω', X₀ ω' ∂P).ofLp a) * ((Y ω).ofLp b - (∫ ω', X₀ ω' ∂P).ofLp b) ∂P = covM (P.map
  X₀) a b := by
  have hm := hd.aemeasurable_snd; have hmi (i : ι) := ((integral_map hm (cPrj
    i).aestronglyMeasurable).trans (eval_integral_piLp (iPrj hL2) i).symm); let ψ : (Euc ι →
    ℝ) := (fun z ↦ (z.ofLp a - (∫ ω', X₀ ω' ∂P).ofLp a) * (z.ofLp b - (∫ ω', X₀ ω' ∂P).ofLp b))
  have hψ : Continuous ψ := (by fun_prop); rw [covM, TauCeti.covMatrix_apply, covariance, hmi a, hmi
    b, integral_map hm hψ.aestronglyMeasurable]; exact (hd.comp hψ.measurable).integral_eq

private lemma iInn [DecidableEq ι] {Y : Ω → Euc ι} (hd : IdD Y X₀ P) (hL2 : MemLp X₀ 2 P) (u v : Euc
  ι) : ∫ ω, ⟪u, Y ω - ∫ ω', X₀ ω' ∂P⟫_ℝ * ⟪v, Y ω - ∫ ω', X₀ ω' ∂P⟫_ℝ ∂P = ⟪u, (covM (P.map
  X₀)).toEuclideanLin v⟫_ℝ := by
  set μ := ∫ ω', X₀ ω' ∂P; have hm := hd.aemeasurable_snd; have hmap : (MemLp id 2 (P.map
    X₀)) := ((memLp_map_measure_iff aestronglyMeasurable_id hm).2 hL2); let ψ : (Euc ι → ℝ) := (fun
    z ↦ ⟪u, z - μ⟫_ℝ * ⟪v, z - μ⟫_ℝ); have hψ : Continuous ψ := (by fun_prop); have h1 : ((P.map
    X₀)[id] = μ) := (integral_map hm aestronglyMeasurable_id); rw [covM, ←
    TauCeti.covarianceBilin_eq_covMatrix (P.map X₀) hmap u v, covarianceBilin_apply hmap u v, h1,
    integral_map hm hψ.aestronglyMeasurable]; exact (hd.comp hψ.measurable).integral_eq

private lemma aeZ (hN : 0 < N) (hd : ∀ j, IdD (X j) X₀ P) (hg : SGV (fun ω ↦ X₀ ω - ∫ ω', X₀ ω' ∂P)
  0 P) : ∀ᵐ ω ∂P, empC (fun j ↦ X j ω) - covM (P.map X₀) = 0 := by
  set μ := ∫ ω', X₀ ω' ∂P; have hm := (hd ⟨0, hN⟩).aemeasurable_snd
  have hae {Z : Ω → Euc ι} (hz : IdD Z X₀ P) : (Z =ᵐ[P] fun _ ↦ μ) := ((eventually_all.mpr fun i ↦
    ((sgId hz hg).hasSubgaussianMGF_coord_euclideanSpace
    i).ae_eq_zero_of_hasSubgaussianMGF_zero).mono fun _ hω ↦ WithLp.ofLp_injective 2 (funext fun i ↦
    sub_eq_zero.mp (hω i)))
  have hS : covM (P.map X₀) = 0 := by
    ext a b; rw [← iCov (.refl hm) (lp2G hm hg) a b]; exact (integral_eq_zero_of_ae ((hae (.refl
      hm)).mono fun _ h ↦ (by dsimp; rw [h]; simp [μ])))
  refine ((eventually_all.mpr fun j ↦ hae (hd j)).mono fun ω hω ↦ ?_); rw [hS, sub_zero, show (fun j
    ↦ X j ω) = fun _ : Fin N ↦ (0 : Euc ι) + μ by ext j; simp [hω j], empC,
    empiricalCovMatrix_translate]; ext a b; simp [empiricalCovMatrix_apply, sampleMeanVec_apply]
variable (hN : 0 < N) (hi : iIndepFun X P) (hd : ∀ j : Fin N, IdentDistrib (X j) X₀ P P) (hg :
  IsSubgaussianVec (fun ω ↦ X₀ ω - ∫ ω', X₀ ω' ∂P) c P)
include hN hi hd hg
section SubgaussianOpNorm
open scoped Matrix.Norms.L2Operator
variable [DecidableEq ι]
/-- **Sub-Gaussian sample covariance operator-norm concentration**. -/
theorem empiricalCovMatrix_opNorm_tail_of_isSubgaussianVec {x : ℝ} (hx : 0 ≤ x) : P.real {ω | 1168 *
  (c : ℝ) * (sqrt (((Fintype.card ι : ℝ) + x) / N) + ((Fintype.card ι : ℝ) + x) / N) <
  ‖empiricalCovMatrix (fun j ↦ X j ω) - TauCeti.covMatrix (P.map X₀)‖} ≤ 2 * exp (-x) := by
  rcases eq_zero_or_pos c with rfl | hc
  · rw [Measure.real, measure_eq_zero_iff_ae_notMem.mpr ((aeZ hN hd hg).mono fun _ h ↦
      (by dsimp [empC, covM] at h; simp [h])), ENNReal.toReal_zero]; positivity
  rcases eq_or_lt_of_le hx with rfl | hx
  · simpa using (measureReal_le_one (μ := P)).trans (by norm_num : (1 : ℝ) ≤ 2)
  set S := covM (P.map X₀); set k : ℝ := fc ι; set r : ℝ := √((k + x) / N) + (k + x) / N
  have hle_set : {ω | 1168 * (c : ℝ) * r < ‖empC (fun j ↦ X j ω) - S‖} ⊆
      {ω | 1168 * (c : ℝ) * r ≤ ‖empC (fun j ↦ X j ω) - S‖} :=
    ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt
  refine (measureReal_mono hle_set (measure_ne_top P _)).trans ?_
  have hcr : ((0 : ℝ) < c) := (mod_cast hc); have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases isEmpty_or_nonempty ι with hι | hι
  · change P.real {ω | 1168 * (c : ℝ) * r ≤ ‖empC (fun j ↦ X j ω) - S‖} ≤ _; have hk0 : (0 ≤
      k) := (Nat.cast_nonneg _)
    rw [show {ω | 1168 * (c : ℝ) * r ≤ ‖empC (fun j ↦ X j ω) - S‖} = ∅ by
      ext; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le, opZ]; positivity,
      measureReal_empty]; positivity
  · have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr Fintype.card_pos; set μ := ∫ ω', X₀ ω' ∂P
    let Y := (fun j ω ↦ X j ω - μ); let S₀ := (fun ω ↦ (N : ℝ)⁻¹ • ∑ j, vm (Y j ω))
    have hL2 := lp2G (hd ⟨0, hN⟩).aemeasurable_snd hg; have hu1 : (P.real {ω | 1152 * (c : ℝ) * r ≤
      ‖S₀ ω - S‖} ≤ exp (-x)) := (by
      obtain ⟨Nt, hsp, hcov, hcd⟩ := TauCeti.exists_finset_isCover_sphere (E := Euc ι) (η := (1 / 4
        : ℝ≥0)) (by norm_num); have hcd9 : ((Nt.card : ℝ) ≤ 9 ^ Fintype.card
        ι) := (by simpa only [finrank_euclideanSpace, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_ofNat, show (1 + 2 / (1 / 4 : ℝ)) = 9 by norm_num] using (hcd))
      have hb := hsp.trans sphere_subset_closedBall; set y : ℝ := k * log 81 + log 2 + x
      have hyp : (0 < y) := (by linarith [(mul_nonneg (by linarith : 0 ≤ k) (log_nonneg
        (by norm_num : (1 : ℝ) ≤ 81))), (log_pos one_lt_two)]); have hylt : (y < 6 * (k + x)) := (by
        have hl : log 81 + log 2 ≤ 6 := (log_mul (by norm_num : (81 : ℝ) ≠ 0)
          (by norm_num : (2 : ℝ) ≠ 0)).symm ▸
          (by exact_mod_cast lgP (n := 6) (by norm_num) (by norm_num)); dsimp only [y]
        nlinarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]); set tp : (ℝ) := (96 * (c : ℝ) * (√(y /
        N) + y / N)); have htplt : (2 * tp < 1152 * (c : ℝ) * r) := (by
        have hlin : y / N < 6 * ((k + x) / N) := (mul_div_assoc 6 (k + x) N).symm ▸
          div_lt_div_of_pos_right hylt hNr
        have hsq : √(y / N) ≤ 6 * √((k + x) / N) :=
          (sqrt_le_sqrt (by nlinarith [div_nonneg (by linarith : 0 ≤ k + x) hNr.le] :
            y / N ≤ 36 * ((k + x) / N))).trans_eq
            (by rw [sqrt_mul (by norm_num), show (36 : ℝ) = 6 ^ 2 by norm_num,
              sqrt_sq (by norm_num)])
        dsimp only [tp, r]; nlinarith)
      have hsn : ({ω | 1152 * (c : ℝ) * r ≤ ‖S₀ ω - S‖} ⊆ ⋃ p ∈ Nt ×ˢ Nt, {ω | tp ≤ |⟪p.1, (S₀ ω -
        S).toEuclideanLin p.2⟫_ℝ|}) := (by
        intro ω hω; by_contra hnot; simp only [mem_iUnion, Finset.mem_product, mem_ofPred_eq,
          not_exists, not_le, Prod.exists] at hnot; have hop := ((Matrix.toEuclideanCLM (n := ι) (𝕜
          := ℝ) (S₀ ω - S)).opNorm_le_of_isCover_sphere (η := (1 / 4 : ℝ≥0)) (M := tp) (by norm_num)
          (by positivity) hb (fun u hu v hv ↦ (hnot v u ⟨Finset.mem_coe.mp hv, Finset.mem_coe.mp
          hu⟩).le) hcov hcov); simp only [Matrix.l2_opNorm_toEuclideanCLM, NNReal.coe_div,
          NNReal.coe_one, NNReal.coe_ofNat, show (1 - 2 * (1 / 4 : ℝ))⁻¹ = 2 by norm_num] at hop
        dsimp only [mem_ofPred_eq] at hω; linarith)
      have hSg {w : Euc ι} (hw : w ∈ Nt) (j : Fin N) : SGM (fun ω ↦ ⟪w, Y j ω⟫_ℝ) c P := (sgId (hd
        j) hg).hasSubgaussianMGF_inner_of_norm_le_one (mem_closedBall_zero_iff.mp (hb
        (Finset.mem_coe.mpr hw))); have hp2 {Z : Ω → ℝ} (hZ : SGM Z c P) : (lux 2 Z P ≤
        ENNReal.ofReal √(6 * (c : ℝ))) := (by
        refine (eLuxemburgNorm_expPowerYoung_two_le_of_tail hZ.aestronglyMeasurable zero_lt_two
          (sqrt_pos.mpr (by positivity : 0 < 2 * (c : ℝ))) (fun t ht ↦ ?_)).trans_eq
          (by congr 1; rw [← sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 + 2)]; congr 1; ring); rw [←
          ofReal_measureReal (μ := P) (h := measure_ne_top P _)]; refine ENNReal.ofReal_le_ofReal ?_
        simpa only [Real.norm_eq_abs, div_pow, sq_sqrt (by positivity : 0 ≤ 2 * (c : ℝ)), neg_div]
          using hZ.measure_abs_ge_le hc ht); have hl2 : (1 / 2 ≤ log 2) := ((le_log_iff_exp_le
        zero_lt_two).mpr eh2); have hpr : (∀ p ∈ Nt ×ˢ Nt, P.real {ω | tp ≤ |⟪p.1, (S₀ ω -
        S).toEuclideanLin p.2⟫_ℝ|} ≤ 2 * exp (-y)) := (by
        rintro ⟨u, v⟩ hp; rcases Finset.mem_product.mp hp with ⟨hu, hv⟩; let W := (fun j ω ↦ ⟪u, Y j
          ω⟫_ℝ * ⟪v, Y j ω⟫_ℝ - ⟪u, S.toEuclideanLin v⟫_ℝ); have hWi : (iIndepFun W P) := ((hi.comp
          (fun _ z ↦ z - μ) (fun _ ↦ by fun_prop)).comp (fun _ z ↦ ⟪u, z⟫_ℝ * ⟪v, z⟫_ℝ - ⟪u,
          S.toEuclideanLin v⟫_ℝ) (fun _ ↦ by fun_prop))
        have hWm (j : Fin N) : AEStronglyMeasurable (W j) P := ((hSg hu j).aestronglyMeasurable.mul
          (hSg hv j).aestronglyMeasurable).sub aestronglyMeasurable_const; have hW0 (j : Fin N) : (∫
          ω, W j ω ∂P = 0) := (by
          dsimp only [W]; rw [integral_sub ((mulSq (hSg hu j) (hSg hv j)).1.integrable one_le_two)
            (integrable_const _), iInn (hd j) hL2 u v, integral_const, probReal_univ, one_smul,
            sub_self]); have hWp (j : Fin N) : (lux 1 (W j) P ≤ ENNReal.ofReal (8 * (c : ℝ))) := (by
          let U := (fun ω ↦ ⟪u, Y j ω⟫_ℝ); let V := (fun ω ↦ ⟪v, Y j ω⟫_ℝ); have hU : (SGM U c
            P) := (hSg hu j); have hV : SGM V c P := hSg hv j; have hmul : (lux 1 (fun ω ↦ U ω * V
            ω) P ≤ ENNReal.ofReal (6 * (c : ℝ))) := ((eLuxemburgNorm_expPowerYoung_one_mul_le
            hU.aestronglyMeasurable hV.aestronglyMeasurable).trans ((mul_le_mul (hp2 hU) (hp2 hV)
            zero_le zero_le).trans_eq (by rw [← ENNReal.ofReal_mul (sqrt_nonneg _), mul_self_sqrt
            (by positivity)]))); set m : ℝ := ⟪u, S.toEuclideanLin v⟫_ℝ; have hU2 : (MemLp U 2
            P) := (by simpa using hU.memLp 2); have hV2 : (MemLp V 2 P) := (by
            simpa using hV.memLp 2); have hiU := hU2.integrable_sq; have hiV := hV2.integrable_sq
          have hma : (|m| ≤ (c : ℝ)) := (by
            have h0 : (|m| ≤ ∫ ω, |U ω * V ω| ∂P) := (by
              rw [show m = ∫ ω, U ω * V ω ∂P from (iInn (hd j) hL2 u v).symm]
              simpa only [Real.norm_eq_abs] using
                (norm_integral_le_integral_norm (fun ω ↦ U ω * V ω)))
            have h1 := integral_mono (hU2.integrable_mul hV2).norm ((hiU.fun_add hiV).div_const 2)
              fun ω ↦ by
                dsimp
                rw [abs_mul]
                nlinarith [sq_nonneg (|U ω| - |V ω|), sq_abs (U ω), sq_abs (V ω)]
            simp only [Pi.mul_apply, Real.norm_eq_abs] at h1
            rw [integral_div, integral_add hiU hiV] at h1; linarith [(hU.integral_sq_le),
              (hV.integral_sq_le)]); have hcst : (lux 1 (fun _ : Ω ↦ -m) P ≤ ENNReal.ofReal (2 * (c
            : ℝ))) := ((eLuxemburgNorm_expPowerYoung_one_const (-m)).trans (ENNReal.ofReal_le_ofReal
            (by rw [abs_neg, div_le_iff₀ (log_pos one_lt_two)]; nlinarith [c.coe_nonneg])))
          have hadd := (eLuxemburgNorm_add_le (isYoungFunction_expPowerYoung le_rfl)
            (hU.aestronglyMeasurable.mul hV.aestronglyMeasurable) (aestronglyMeasurable_const (b :=
            -m))).trans (add_le_add hmul hcst); rwa [← ENNReal.ofReal_add (by positivity)
            (by positivity), show 6 * (c : ℝ) + 2 * (c : ℝ) = 8 * (c : ℝ) by ring] at hadd)
        have hseq (ω : Ω) : (N : ℝ)⁻¹ * ∑ j, W j ω = ⟪u, (S₀ ω - S).toEuclideanLin v⟫_ℝ := by
          simp only [W, S₀, S, map_sub, map_smul, map_sum, LinearMap.sub_apply,
            LinearMap.smul_apply, LinearMap.sum_apply, inner_sub_right, real_inner_smul_right,
            inner_sum, linV, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; field_simp [hNr.ne']; congr 1; exact (Finset.sum_congr
            rfl fun j _ ↦ (by rw [real_inner_comm v (Y j ω), mul_comm]))
        simpa only [tp, show 12 * (8 * (c : ℝ)) = 96 * (c : ℝ) by ring, hseq] using
          bernstein_orliczPsi1_tail_le (Nat.succ_le_of_lt hN) (by positivity : 0 < 8 * (c : ℝ)) hyp
          hWi hWm hW0 hWp); refine (((measureReal_mono hsn (measure_ne_top P _)).trans
        ((measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hpr).trans ?_))))
      rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]; push_cast
      refine (mul_le_mul_of_nonneg_right (mul_self_le_mul_self (Nat.cast_nonneg _) hcd9)
        (by positivity)).trans_eq ?_; rw [← mul_pow, show (9 : ℝ) * 9 = 81 by norm_num, powCe 81
        (by norm_num), ← exp_log zero_lt_two, ← exp_add, ← exp_add]; congr 1; dsimp only [y, k]
      ring); let Yb := (fun ω ↦ sMn (fun j ↦ X j ω) - μ)
    let e := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin ι)); have hZs := ((sgMn hN
      hi hd hg).comp_linearIsometryEquiv e); set tm : ℝ := √(8 * (c : ℝ) * (k * log 5 + x) / N)
    have hl5 : log 5 ≤ 2 := (by exact_mod_cast lgP (n := 2) (by norm_num) (by norm_num))
    have hrad : 0 ≤ 8 * (c : ℝ) * (k * log 5 + x) / N := div_nonneg (mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))) hx.le)) hNr.le
    have hm1 : (P.real {ω | 16 * (c : ℝ) * r ≤ ‖Yb ω‖ ^ 2} ≤ exp (-x)) := (by
      have ht2 : (tm ^ 2 ≤ 16 * (c : ℝ) * r) := (by
        rw [sq_sqrt hrad]; dsimp only [r]
        have h1 : (k * log 5 + x) / N ≤ 2 * ((k + x) / N) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by nlinarith) hNr.le
        nlinarith [sqrt_nonneg ((k + x) / N), show 8 * (c : ℝ) * (k * log 5 + x) / N = 8 * (c : ℝ) *
          ((k * log 5 + x) / N) by ring]); have hsm : ({ω | 16 * (c : ℝ) * r ≤ ‖Yb ω‖ ^ 2} ⊆ {ω | tm
        ≤ ‖(e ∘ Yb) ω‖}) := (by
        intro ω hω; change tm ≤ ‖e (Yb ω)‖; rw [← sq_le_sq₀ (sqrt_nonneg _) (norm_nonneg _),
          e.norm_map]; exact ht2.trans hω); refine ((measureReal_mono hsm).trans
        ((hZs.measure_norm_ge_le_five_pow_mul_exp (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hN)) hc)
        (sqrt_nonneg _) (t := tm)).trans_eq ?_)); push_cast; rw [powCe 5 (by norm_num), ← exp_add]
      congr 1; rw [sq_sqrt hrad]; dsimp only [k]; field_simp [hNr.ne', hcr.ne']; ring)
    have hsa : ({ω | 1168 * (c : ℝ) * r ≤ ‖empC (fun j ↦ X j ω) - S‖} ⊆ {ω | 1152 * (c : ℝ) * r ≤
      ‖S₀ ω - S‖} ∪ {ω | 16 * (c : ℝ) * r ≤ ‖Yb ω‖ ^ 2}) := (by
      intro ω hω; dsimp only [mem_ofPred_eq] at hω
      have htri := l2_opNorm_empiricalCovMatrix_sub_le hN (fun j ↦ X j ω) μ S; by_contra hnot
      simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot; dsimp only [S₀, Y, Yb, vm, empC,
        sMn] at hnot hω; linarith); exact ((measureReal_mono hsa).trans ((measureReal_union_le _
      _).trans (by linarith)))

/-- **High-probability confidence bound for sub-Gaussian sample covariance**. -/
theorem probReal_empiricalCovMatrix_opNorm_le_of_isSubgaussianVec {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ <
  1) : 1 - δ ≤ P.real {ω | ‖empiricalCovMatrix (fun j ↦ X j ω) - TauCeti.covMatrix (P.map X₀)‖ ≤
  1168 * (c : ℝ) * (sqrt (((Fintype.card ι : ℝ) + log (2 / δ)) / N) + ((Fintype.card ι : ℝ) + log (2
  / δ)) / N)} := by
  have hx : 0 ≤ log (2 / δ) := log_nonneg (by linarith [(one_lt_div hδ0).mpr (by linarith : δ < 2)])
  refine prGt ((empiricalCovMatrix_opNorm_tail_of_isSubgaussianVec hN hi hd hg hx).trans_eq ?_)
  rw [exp_neg, exp_log (by positivity)]; field_simp [hδ0.ne']

/-- **Expected $L^1$ operator-norm bound for sub-Gaussian sample covariance**. -/
theorem integral_empiricalCovMatrix_opNorm_le_of_isSubgaussianVec : ∫ ω, ‖empiricalCovMatrix (fun j
  ↦ X j ω) - TauCeti.covMatrix (P.map X₀)‖ ∂P ≤ 16000 * (c : ℝ) * (sqrt ((Fintype.card ι : ℝ) / N) +
  (Fintype.card ι : ℝ) / N) := by
  rcases eq_zero_or_pos c with rfl | hc
  · rw [integral_eq_zero_of_ae ((aeZ hN hd hg).mono fun _ h ↦
      (by dsimp [empC, covM] at h; simp [h]))]; simp
  set S := covM (P.map X₀); set k : ℝ := fc ι; rcases isEmpty_or_nonempty ι with hι | hι
  · change ∫ ω, ‖empC (fun j ↦ X j ω) - S‖ ∂P ≤ 16000 * (c : ℝ) * (√(k / N) + k / N); simp [k, fc,
      opZ]
  · have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr Fintype.card_pos; have hcr : ((0 : ℝ) <
      c) := (mod_cast hc); have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hWi := (iEmp (μ := ∫
      ω', X₀ ω' ∂P) S fun j ↦ lp2S ((hd j).aemeasurable_fst.sub_const _) (sgId (hd j) hg))
    have hbd := iTl hWi (C := 1168 * (c : ℝ)) (α := (N : ℝ)⁻¹) (β := (N : ℝ)⁻¹) (L := k) (m := 1) (M
      := 2) (by positivity) (by positivity) (by positivity) hk1 le_rfl zero_le_two fun x hx ↦ by
      simpa only [one_mul, inv_mul_eq_div, empC, S, covM, k, fc] using
        empiricalCovMatrix_opNorm_tail_of_isSubgaussianVec hN hi hd hg hx.le
    simp only [inv_mul_eq_div, empC, S, covM, k, fc] at hbd; linarith [(mul_nonneg c.coe_nonneg
      (sqrt_nonneg (fc ι / N))), (mul_nonneg c.coe_nonneg (div_nonneg (Nat.cast_nonneg (Fintype.card
      ι)) hNr.le))]
end SubgaussianOpNorm
/-- **Expected entrywise squared error bound for sub-Gaussian sample covariance**. -/
theorem integral_sum_sq_empiricalCovMatrix_sub_le_of_isSubgaussianVec : ∫ ω, ∑ a : ι, ∑ b : ι,
  (empiricalCovMatrix (fun j ↦ X j ω) a b - TauCeti.covMatrix (P.map X₀) a b) ^ 2 ∂P ≤ 384 * (c : ℝ)
  ^ 2 * ((Fintype.card ι : ℝ) ^ 2 / N) := by
  set S := covM (P.map X₀); set μ := ∫ ω', X₀ ω' ∂P; have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let Y := (fun j ω ↦ X j ω - μ); have hYs (j : Fin N) := sgId (hd j) hg; have hYi := (hi.comp (fun
    _ z ↦ z - μ) (fun _ ↦ by fun_prop)); have hL2 := lp2G (hd ⟨0, hN⟩).aemeasurable_snd hg
  have hYb := sgMn hN hi hd hg; have he (a b : ι) : (Integrable (fun ω ↦ (empC (fun j ↦ X j ω) a b -
    S a b) ^ 2) P ∧ ∫ ω, (empC (fun j ↦ X j ω) a b - S a b) ^ 2 ∂P ≤ 384 * (c : ℝ) ^ 2 / N) := (by
    let U : (Fin N → Ω → ℝ) := (fun j ω ↦ (Y j ω).ofLp a * (Y j ω).ofLp b); have hUi := (hYi.comp
      (fun _ z ↦ z.ofLp a * z.ofLp b) (fun _ ↦ by fun_prop)); have hab (j : Fin N) := (mulSq ((hYs
      j).hasSubgaussianMGF_coord_euclideanSpace a) ((hYs j).hasSubgaussianMGF_coord_euclideanSpace
      b)); let av : (Ω → ℝ) := ((N : ℝ)⁻¹ • ∑ j ∈ (Finset.univ : Finset (Fin N)), U j)
    have haL2 : MemLp av 2 P := (memLp_finsetSum' Finset.univ fun j _ ↦ (hab j).1).const_smul (N :
      ℝ)⁻¹; have ham : (∫ ω, av ω ∂P = S a b) := (by
      simp only [av, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]; rw [integral_const_mul,
        integral_finsetSum Finset.univ fun j _ ↦ ((hab j).1).integrable one_le_two, Finset.sum_congr
        rfl (fun j _ ↦ (by simpa only [U, Y, PiLp.sub_apply] using iCov (hd j) hL2 a b)),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hNr.ne']
      rfl); let p : (Ω → ℝ) := (fun ω ↦ av ω - ∫ ω', av ω' ∂P); let q : (Ω → ℝ) := (fun ω ↦ (sMn
      (fun j ↦ X j ω) - μ).ofLp a * (sMn (fun j ↦ X j ω) - μ).ofLp b); have hq := (mulSq
      (hYb.hasSubgaussianMGF_coord_euclideanSpace a) (hYb.hasSubgaussianMGF_coord_euclideanSpace b))
    have hpL2 : MemLp p 2 P := haL2.sub (memLp_const _); have hpi : (∫ ω, p ω ^ 2 ∂P ≤ 96 * (c : ℝ)
      ^ 2 / N) := (by
      rw [← variance_eq_integral haL2.aemeasurable, variance_smul, IndepFun.variance_sum (fun j _ ↦
        (hab j).1) (fun i _ j _ hij ↦ hUi.indepFun hij)]; refine ((mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ (variance_le_expectation_sq (hab
        j).1.aestronglyMeasurable).trans (hab j).2) (sq_nonneg _)).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hNr.ne'])
    have hqi : (∫ ω, q ω ^ 2 ∂P ≤ 96 * (c : ℝ) ^ 2 / N) := (by
      refine hq.2.trans ?_; push_cast; have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; rw [show 96
        * ((N : ℝ)⁻¹ * (c : ℝ)) ^ 2 = 96 * (c : ℝ) ^ 2 / (N : ℝ) ^ 2 by ring]
      exact div_le_div_of_nonneg_left (by positivity) hNr (by nlinarith)); have hse (ω : Ω) : (empC
      (fun j ↦ X j ω) a b - S a b = p ω - q ω) := (by
      have h1 := congrArg (fun M : Matrix ι ι ℝ ↦ M a b) (empiricalCovMatrix_eq_uncentered_sub hN
        (fun j ↦ X j ω) μ); simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.vecMulVec_apply, smul_eq_mul] at h1; dsimp only [empC, p, q, av, U, Y, sMn, μ]
      rw [h1, ham]; simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, PiLp.sub_apply]; ring)
    have hip : Integrable (fun ω ↦ (p ω - q ω) ^ 2) P := (hpL2.sub hq.1).integrable_sq
    simp_rw [hse]; refine ⟨hip, ?_⟩; have hi1 := hpL2.integrable_sq.const_mul 2
    have hi2 := hq.1.integrable_sq.const_mul 2; have hle := (integral_mono hip (hi1.fun_add hi2)
      (fun ω ↦ (by change (p ω - q ω) ^ 2 ≤ _; nlinarith [sq_nonneg (p ω + q ω)])))
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul] at hle; linarith [(show 384 *
      (c : ℝ) ^ 2 / N = 4 * (96 * (c : ℝ) ^ 2 / N) by ring)]); rw [integral_finsetSum Finset.univ
    fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦ (he a b).1, Finset.sum_congr rfl fun a _ ↦
    integral_finsetSum Finset.univ fun b _ ↦ (he a b).1]; refine ((Finset.sum_le_sum fun _ _ ↦
    Finset.sum_le_sum fun _ _ ↦ (he _ _).2).trans_eq ?_); simp only [Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]; ring
open scoped Matrix.Norms.Frobenius
/-- **Expected squared Frobenius-norm error bound for sub-Gaussian sample covariance**. -/
theorem integral_frobenius_sq_empiricalCovMatrix_sub_le_of_isSubgaussianVec : ∫ ω,
  ‖empiricalCovMatrix (fun j ↦ X j ω) - TauCeti.covMatrix (P.map X₀)‖ ^ 2 ∂P ≤ 384 * (c : ℝ) ^ 2 *
  ((Fintype.card ι : ℝ) ^ 2 / N) := by
  have hF (A : Matrix ι ι ℝ) : (‖A‖ ^ 2 = ∑ a : ι, ∑ b : ι, (A a b) ^ 2) := (by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul, RCLike.re_to_real]
    simp [sq]); simp_rw [hF]; exact (integral_sum_sq_empiricalCovMatrix_sub_le_of_isSubgaussianVec
    hN hi hd hg)
end SubgaussianMomentsAndCovariance
/-! ### 3. Bounded `[0, 1]^ι` Sample Covariance Concentration with `‖Σ‖` Scaling -/
section BoundedCubeCovariance
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
private abbrev Cube {ι : Type*} (z : Euc ι) : Prop := ∀ i : ι, z.ofLp i ∈ Icc (0 : ℝ) 1

private lemma iccId [Countable ι] {Y X₀ : Ω → Euc ι} (hd : IdD Y X₀ P) (hb : ∀ᵐ ω ∂P, Cube (X₀ ω)) :
  ∀ᵐ ω ∂P, Cube (Y ω) := by
  have hm : (MeasurableSet {z : Euc ι | Cube z}) := (by
    rw [show {z : Euc ι | Cube z} = ⋂ i, (fun z : Euc ι ↦ z.ofLp i) ⁻¹' Icc 0 1 by ext; simp [Cube]]
    exact (MeasurableSet.iInter fun i ↦ (cPrj i).measurable measurableSet_Icc))
  exact hd.symm.ae_mem_snd hm hb

private lemma nIcc [Fintype ι] {z μ : Euc ι} (hz : Cube z) (hμ : Cube μ) : ‖z - μ‖ ^ 2 ≤ fc ι := by
  rw [EuclideanSpace.real_norm_sq_eq]; exact ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) (fun i _ ↦
    (by rw [PiLp.sub_apply]; nlinarith [(hz i).1, (hz i).2, (hμ i).1, (hμ i).2]))).trans_eq
    (by simp [fc]))

private def eCLM [Fintype ι] (a b : ι) : Matrix ι ι ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  ⟨⟨fun M ↦ M a b, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private def qCLM [Fintype ι] (u v : ι → ℝ) : Matrix ι ι ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  ⟨⟨fun M ↦ u ⬝ᵥ (M *ᵥ v), fun _ _ ↦ by simp [Matrix.add_mulVec, dotProduct_add]⟩, fun _ _ ↦
  by simp [Matrix.smul_mulVec, dotProduct_smul]⟩

@[simp] private lemma qCLM_apply [Fintype ι] (u v : ι → ℝ) (M : Matrix ι ι ℝ) : qCLM u v M = u ⬝ᵥ (M
  *ᵥ v) := rfl

private lemma qSq [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsSymm) (w : ι → ℝ) : w ⬝ᵥ
  (M ^ 2 *ᵥ w) = (M *ᵥ w) ⬝ᵥ (M *ᵥ w) := by
  rw [sq, ← Matrix.mulVec_mulVec, hM.dotProduct_mulVec_comm, dotProduct_comm]

private lemma lp2I [IsFiniteMeasure P] [Fintype ι] {X₀ : Ω → Euc ι} (hm : AEMeasurable X₀ P) (hb :
  ∀ᵐ ω ∂P, Cube (X₀ ω)) : MemLp X₀ 2 P := by
  refine MemLp.of_bound hm.aestronglyMeasurable √(fc ι) ?_; filter_upwards [hb] with ω hω; rw [←
    sqrt_sq (norm_nonneg _), ← sub_zero (X₀ ω)]; exact sqrt_le_sqrt (nIcc hω fun _ ↦ (by simp))

private lemma sgI [IsProbabilityMeasure P] [Fintype ι] {Y X₀ : Ω → Euc ι} (hd : IdD Y X₀ P) (hb : ∀ᵐ
  ω ∂P, Cube (X₀ ω)) (i : ι) : SGM (fun ω ↦ (Y ω).ofLp i - (∫ ω', X₀ ω' ∂P).ofLp i) (1 / 4) P := by
  have hc := iPrj (lp2I hd.aemeasurable_snd hb); have hYm : (AEMeasurable (fun ω ↦ (Y ω).ofLp i)
    P) := ((cPrj i).measurable.comp_aemeasurable hd.aemeasurable_fst)
  have hm := hasSubgaussianMGF_of_mem_Icc hYm ((iccId hd hb).mono fun _ h ↦ h i); have hmj : (∫ ω,
    (Y ω).ofLp i ∂P = (∫ ω', X₀ ω' ∂P).ofLp i) := (((hd.comp (cPrj i).measurable).integral_eq).trans
    (eval_integral_piLp hc i).symm); rwa [hmj, show ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = 1 / 4
    by ext; norm_num] at hm

/-- Mutually independent `[0, 1]` coordinates form a $(1/4)$-sub-Gaussian centered vector. -/
theorem isSubgaussianVec_sub_integral_of_iIndepFun_mem_Icc_zero_one [IsProbabilityMeasure P]
  [Fintype ι] {X₀ : Ω → EuclideanSpace ℝ ι} (hm : AEMeasurable X₀ P) (hci : iIndepFun (fun i ω ↦ (X₀
  ω).ofLp i) P) (hb : ∀ i : ι, ∀ᵐ ω ∂P, (X₀ ω).ofLp i ∈ Icc (0 : ℝ) 1) : IsSubgaussianVec (fun ω ↦
  X₀ ω - ∫ ω', X₀ ω' ∂P) (1 / 4) P := (isSubgaussianVec_euclideanSpace_of_iIndepFun (hci.comp (fun i
  r ↦ r - (∫ ω', X₀ ω' ∂P).ofLp i) fun _ ↦ measurable_id.sub_const _) fun i ↦ sgI (.refl hm)
  (eventually_all.mpr hb) i).congr (ae_of_all _ fun _ ↦ (by ext; rfl))
variable [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] {N : ℕ} {X : Fin N → Ω →
  EuclideanSpace ℝ ι} {X₀ : Ω → EuclideanSpace ℝ ι}
section BoundedSample
variable [Nonempty ι] (hN : 0 < N) (hi : iIndepFun X P) (hd : ∀ j : Fin N, IdentDistrib (X j) X₀ P
  P) (hb : ∀ᵐ ω ∂P, ∀ i : ι, (X₀ ω).ofLp i ∈ Icc (0 : ℝ) 1)
include hN hi hd hb
/-- **Bounded `[0, 1]^ι` sample covariance operator-norm tail bound with `‖Σ‖` scaling**. -/
theorem empiricalCovMatrix_opNorm_tail_of_mem_Icc_zero_one {u : ℝ} (hu : 0 < u) : P.real {ω | 3 *
  (sqrt (‖TauCeti.covMatrix (P.map X₀)‖ * (Fintype.card ι : ℝ) * u / N) + (Fintype.card ι : ℝ) * u /
  N) ≤ ‖empiricalCovMatrix (fun j ↦ X j ω) - TauCeti.covMatrix (P.map X₀)‖} ≤ 8 * (Fintype.card ι :
  ℝ) * exp (-u) := by
  set S := covM (P.map X₀); set k : ℝ := fc ι; set μ := ∫ ω', X₀ ω' ∂P; have hkp : (0 <
    k) := (Nat.cast_pos.mpr Fintype.card_pos); have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hm := (hd ⟨0, hN⟩).aemeasurable_snd; have hL2 := lp2I hm hb; have hμI : (Cube μ) := (by
    intro i; have hc := iPrj hL2; rw [eval_integral_piLp hc i]; refine (⟨integral_nonneg_of_ae
      (hb.mono fun ω hω ↦ (hω i).1), ?_⟩); have h1 := (integral_mono_ae (hc i) (integrable_const 1)
      (hb.mono fun ω hω ↦ (hω i).2)); rwa [integral_const, probReal_univ, one_smul] at h1)
  have hY2 (j : Fin N) : (∀ᵐ ω ∂P, ‖X j ω - μ‖ ^ 2 ≤ k) := ((iccId (hd j) hb).mono fun _ hω ↦ nIcc
    hω hμI); have hSp := (TauCeti.posSemidef_covMatrix (P.map X₀) ((memLp_map_measure_iff
    aestronglyMeasurable_id hm).2 hL2)); have hSs : (S.IsSymm) := (Matrix.isHermitian_iff_isSymm.mp
    (TauCeti.isHermitian_covMatrix _)); let Ψ : (Euc ι → Matrix ι ι ℝ) := (fun z ↦ vm (z - μ))
  have hΨm : (Measurable Ψ) := (by
    refine (continuous_matrix fun a b ↦ ?_).measurable; simp_rw [Ψ, vm, Matrix.vecMulVec_apply]
    fun_prop); have hAm (j : Fin N) : (Integrable (fun ω ↦ Ψ (X j ω)) P ∧ ∫ ω, Ψ (X j ω) ∂P =
    S) := (by
    have h1 : Integrable (fun ω ↦ Ψ (X j ω)) P := iVm ((lp2I (hd j).aemeasurable_fst (iccId (hd j)
      hb)).sub (memLp_const μ)); refine ⟨h1, Matrix.ext fun a b ↦ ?_⟩; have hcm : (∫ ω, (Ψ (X j ω))
      a b ∂P = (∫ ω, Ψ (X j ω) ∂P) a b) := ((eCLM a b).integral_comp_comm h1); rw [← hcm]
    simpa only [Ψ, vm, Matrix.vecMulVec_apply, PiLp.sub_apply] using iCov (hd j) hL2 a b)
  have hSn : ‖S‖ ≤ k := (hAm ⟨0, hN⟩).2 ▸ (norm_integral_le_of_norm_le_const ((hY2 ⟨0, hN⟩).mono fun
    ω hω ↦ (opV (X ⟨0, hN⟩ ω - μ)).trans hω)).trans_eq (by rw [probReal_univ, mul_one])
  let Φ := (fun z ↦ (N : ℝ)⁻¹ • (Ψ z - S)); have hΦm : (Measurable Φ) := ((hΨm.sub_const
    S).const_smul (N : ℝ)⁻¹); let Z := (fun j ω ↦ Φ (X j ω)); have hBb (j : Fin N) : (∀ᵐ ω ∂P, ‖Ψ (X
    j ω) - S‖ ≤ 2 * k) := ((hY2 j).mono fun ω hω ↦ (norm_sub_le _ _).trans ((add_le_add ((opV (X j ω
    - μ)).trans hω) hSn).trans_eq (two_mul k).symm)); have hZb (j : Fin N) : (∀ᵐ ω ∂P, ‖Z j ω‖ ≤ 2 *
    k / N) := (by
    refine ((hBb j).mono fun ω hω ↦ ?_); dsimp only [Z, Φ]; rw [norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr hNr.le), div_eq_mul_inv, mul_comm _ (N : ℝ)⁻¹]
    exact mul_le_mul_of_nonneg_left hω (inv_nonneg.mpr hNr.le)); have hZ0 (j : Fin N) : (∫ ω, Z j ω
    ∂P = 0) := (by
    dsimp only [Z, Φ]; rw [integral_smul, integral_sub (hAm j).1 (integrable_const _), (hAm j).2,
      integral_const, probReal_univ, one_smul, sub_self, smul_zero])
  have hZs (j : Fin N) (ω : Ω) : ((Z j ω).IsSymm) := (by
    ext a b; simp [Z, Φ, Ψ, vm, Matrix.vecMulVec_apply, mul_comm, hSs.apply])
  have hZv : ∑ j ∈ (Finset.univ : Finset (Fin N)), ∫ ω, (Z j ω) ^ 2 ∂P ≤ (k / N) • S := by
    have hj (j : Fin N) : (((N : ℝ)⁻¹ ^ 2 * k) • S - ∫ ω, (Z j ω) ^ 2 ∂P).PosSemidef := by
      have hBi : Integrable (fun ω ↦ (Ψ (X j ω) - S) ^ 2) P := Integrable.of_bound (((hΨm.sub_const
        S).comp_aemeasurable (hd j).aemeasurable_fst).pow_const 2).aestronglyMeasurable ((2 * k) ^
        2) ((hBb j).mono fun ω hω ↦ (norm_pow_le' _ two_pos).trans (pow_le_pow_left₀ (norm_nonneg _)
        hω 2)); let B := (fun ω ↦ Ψ (X j ω) - S); have hBs (ω : Ω) : ((B ω).IsSymm) := (by
        ext a b; simp [B, Ψ, vm, Matrix.vecMulVec_apply, mul_comm, hSs.apply])
      have hpsd : (k • S - ∫ ω, (B ω) ^ 2 ∂P).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine (⟨Matrix.isHermitian_iff_isSymm.mpr ?_,
          fun w ↦ ?_⟩)
        · ext a b; simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
            smul_eq_mul, hSs.apply]; refine (congrArg (_ - ·) ((((eCLM b a).integral_comp_comm
            hBi).symm.trans ?_).trans ((eCLM a b).integral_comp_comm hBi)))
          exact integral_congr_ae (ae_of_all _ fun ω ↦ (show ((B ω) ^ 2).IsSymm by rw [sq,
            Matrix.IsSymm, Matrix.transpose_mul, (hBs ω).eq]).apply a b)
        · simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg,
            Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; let q1 := (qCLM w w); let q2 := (qCLM
            w (S *ᵥ w)); rw [← qCLM_apply w w, ← q1.integral_comp_comm hBi]; have hpq : (∀ᵐ ω ∂P, q1
            ((B ω) ^ 2) ≤ (k * q1 (Ψ (X j ω)) - 2 * q2 (Ψ (X j ω))) + q1 (S ^ 2)) := (by
            refine ((hY2 j).mono fun ω hω ↦ ?_)
            have hy : (X j ω - μ).ofLp ⬝ᵥ (X j ω - μ).ofLp ≤ k := by
              have hsq : ∑ i : ι, ((X j ω - μ).ofLp i) ^ 2 ≤ k := by
                simpa [EuclideanSpace.real_norm_sq_eq] using hω
              simpa [dotProduct, sq] using hsq
            simp only [q1, q2, qCLM_apply, qSq (hBs ω), qSq hSs, B, Ψ, Matrix.sub_mulVec, vm,
              Matrix.vecMulVec_mulVec, dotProduct_sub, dotProduct_smul, smul_dotProduct,
              op_smul_eq_smul, smul_eq_mul, dotProduct_comm]
            nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg (w ⬝ᵥ (X j ω - μ).ofLp))])
          have hq1 := (q1.integrable_comp (hAm j).1).const_mul k
          have hq2 := (q2.integrable_comp (hAm j).1).const_mul 2; refine ((integral_mono_ae
            (q1.integrable_comp hBi) ((hq1.sub' hq2).fun_add (integrable_const _)) hpq).trans ?_)
          rw [integral_add (hq1.sub' hq2) (integrable_const _), integral_sub hq1 hq2,
            integral_const_mul, integral_const_mul, q1.integral_comp_comm (hAm j).1,
            q2.integral_comp_comm (hAm j).1, (hAm j).2, integral_const, probReal_univ, one_smul]
          simp only [q1, q2, qCLM_apply, qSq hSs]
          linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ mul_self_nonneg ((S *ᵥ w) i),
            show (S *ᵥ w) ⬝ᵥ (S *ᵥ w) = ∑ i : ι, (S *ᵥ w) i * (S *ᵥ w) i from rfl,
            show w ⬝ᵥ (S *ᵥ (S *ᵥ w)) = (S *ᵥ w) ⬝ᵥ (S *ᵥ w) by
              rw [hSs.dotProduct_mulVec_comm, dotProduct_comm]]
      have hp := hpsd.smul (sq_nonneg (N : ℝ)⁻¹); have heqZ : ((fun ω ↦ (N : ℝ)⁻¹ ^ 2 • (B ω) ^ 2) =
        fun ω ↦ (Z j ω) ^ 2) := (by ext ω; simp [Z, Φ, B, smul_pow]); rwa [smul_sub, smul_smul, ←
        integral_smul, heqZ] at hp
    rw [Matrix.le_iff]; have hsum := (Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ↦ .add)
      .zero (s := Finset.univ) fun j _ ↦ hj j); rwa [Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, show (N : ℝ) * ((N
      : ℝ)⁻¹ ^ 2 * k) = k / N by field_simp [hNr.ne']] at hsum
  let V := ((k / N) • S); have hVp : V.PosSemidef := hSp.smul (by positivity); set sm : (ℝ) := (2 *
    √(‖S‖ * k * u / N) + 2 * k * u / N); have hsmp : (0 < sm) := (add_pos_of_nonneg_of_pos
    (by positivity) (by positivity)); have hu1 : (P.real {ω | sm ≤ ‖∑ j, Z j ω‖} ≤ 4 * k * exp
    (-u)) := (by
    refine (Matrix.intrinsic_matrix_bernstein_norm (hi.comp (fun _ ↦ Φ) fun _ ↦ hΦm) (fun j ↦
      hΦm.comp_aemeasurable (hd j).aemeasurable_fst) (by positivity : 0 ≤ 2 * k / N) (fun j _ ↦
      ae_of_all _ (hZs j)) (fun j _ ↦ hZ0 j) (fun j _ ↦ hZb j) hVp hZv hsmp.le (Or.inl hsmp)).trans
      ?_; have hVn : (‖V‖ = k / N * ‖S‖) := (by
      dsimp [V]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]); have hden : (0 < ‖V‖ + (2 * k
      / N) * sm / 3) := (add_pos_of_nonneg_of_pos (norm_nonneg V) (by positivity))
    refine mul_le_mul (by linarith [hVp.intrinsicDim_le_card]) (exp_le_exp.mpr ?_) (exp_nonneg _)
      (by positivity); rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden, hVn]; set A0 := (√(‖S‖ * k * u
      / N)); set B0 := k * u / N; have hA2 : A0 ^ 2 = ‖S‖ * k * u / N := sq_sqrt (by positivity)
    rw [show sm = 2 * A0 + 2 * B0 by dsimp [sm, A0, B0]; ring, show u * (k / N * ‖S‖ + (2 * k / N) *
      (2 * A0 + 2 * B0) / 3) = A0 ^ 2 + (4 / 3) * B0 * A0 + (4 / 3) * B0 ^ 2
      by rw [hA2]; dsimp [B0]; ring]; nlinarith [(mul_nonneg (sqrt_nonneg (‖S‖ * k * u / N))
      (by positivity : 0 ≤ B0)), (sq_nonneg A0), (sq_nonneg B0)]); let Yb := (fun ω ↦ sMn (fun j ↦ X
    j ω) - μ); have hm1 : (P.real {ω | k * u / (2 * N) ≤ ‖Yb ω‖ ^ 2} ≤ 2 * k * exp (-u)) := (by
    let S₁ := (fun (i : ι) (ω : Ω) ↦ ∑ j, ((X j ω).ofLp i - μ.ofLp i)); set tc : (ℝ) := (√((N : ℝ) *
      u / 2)); have hsc : ({ω | k * u / (2 * N) ≤ ‖Yb ω‖ ^ 2} ⊆ ⋃ i ∈ (Finset.univ : Finset ι), {ω |
      tc ≤ |S₁ i ω|}) := (by
      intro ω hω; by_contra hni; simp only [mem_iUnion, Finset.mem_univ, mem_ofPred_eq, not_exists,
        not_le] at hni; have hsum : (‖Yb ω‖ ^ 2 < k * (u / (2 * N))) := (by
        rw [EuclideanSpace.real_norm_sq_eq]; refine ((Finset.sum_lt_sum_of_nonempty
          Finset.univ_nonempty (g := fun _ ↦ u / (2 * N)) fun i _ ↦ ?_).trans_eq (by simp [k, fc]))
        have h1 := mul_self_lt_mul_self (abs_nonneg _) (hni i trivial); rw [← sq, sq_abs, ← sq,
          sq_sqrt (by positivity)] at h1; have h2 : ((Yb ω).ofLp i = (N : ℝ)⁻¹ * S₁ i
          ω) := (by simp [Yb, S₁, sMn, sampleMeanVec_apply, Finset.sum_sub_distrib, mul_sub,
          hNr.ne']); rw [h2, mul_pow, inv_pow, ← div_eq_inv_mul]; exact ((div_lt_iff₀ (sq_pos_of_pos
          hNr)).mpr (by field_simp [hNr.ne'] at h1 ⊢; nlinarith))); dsimp only [mem_ofPred_eq] at hω
      linarith [mul_div_assoc k u (2 * N)]); have hbs (i : ι) : (P.real {ω | tc ≤ |S₁ i ω|} ≤ 2 *
      exp (-u)) := (by
      have hg1 : SGM (S₁ i) ((N : ℝ≥0) * (1 / 4)) P := (HasSubgaussianMGF.sum_of_iIndepFun (hi.comp
        (fun _ z ↦ z.ofLp i - μ.ofLp i) fun _ ↦ by fun_prop) (s := Finset.univ) fun j _ ↦ sgI (hd j)
        hb i).mono (by simp [Finset.sum_const, nsmul_eq_mul]); refine ((hg1.measure_abs_ge_le
        (mul_pos (Nat.cast_pos.mpr hN) (by norm_num)) (sqrt_nonneg _)).trans_eq ?_); push_cast
      congr 2; rw [sq_sqrt (by positivity : 0 ≤ (N : ℝ) * u / 2)]; field_simp [hNr.ne']; ring)
    refine (measureReal_mono hsc (measure_ne_top P _)).trans ((measureReal_biUnion_finset_le _
      _).trans ((Finset.sum_le_sum fun i _ ↦ hbs i).trans_eq ?_)); rw [Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]; dsimp [k, fc]; ring); have hsZ (ω : Ω) : (∑ j, Z j ω = (N :
    ℝ)⁻¹ • ∑ j, vm (X j ω - μ) - S) := (by simp [Z, Φ, Ψ, vm, ← Finset.smul_sum,
    Finset.sum_sub_distrib, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, hNr.ne'])
  have hsa : ({ω | 3 * (√(‖S‖ * k * u / N) + k * u / N) ≤ ‖empC (fun j ↦ X j ω) - S‖} ⊆ {ω | sm ≤ ‖∑
    j, Z j ω‖} ∪ {ω | k * u / (2 * N) ≤ ‖Yb ω‖ ^ 2}) := (by
    intro ω hω; dsimp only [mem_ofPred_eq] at hω; have htri := (l2_opNorm_empiricalCovMatrix_sub_le
      hN (fun j ↦ X j ω) μ S); rw [← hsZ ω] at htri; by_contra hnot; simp only [mem_union,
      mem_ofPred_eq, not_or, not_le] at hnot; dsimp only [sm, Yb, empC, sMn] at hnot hω
    linarith [sqrt_nonneg (‖S‖ * k * u / N), show 0 ≤ k * u / N by positivity, show k * u / (2 * N)
      = (1 / 2) * (k * u / N) by ring, show 2 * k * u / N = 2 * (k * u / N) by ring])
  exact (measureReal_mono hsa).trans ((measureReal_union_le _ _).trans
    (by dsimp [k, fc] at hu1 hm1 hkp ⊢; linarith [mul_nonneg hkp.le (exp_nonneg (-u))]))

/-- **High-probability `[0, 1]^ι` sample covariance bound (Wainwright Corollary 6.20)**. -/
theorem probReal_empiricalCovMatrix_opNorm_le_of_mem_Icc_zero_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ <
  1) : 1 - δ ≤ P.real {ω | ‖empiricalCovMatrix (fun j ↦ X j ω) - TauCeti.covMatrix (P.map X₀)‖ ≤ 3 *
  (sqrt (‖TauCeti.covMatrix (P.map X₀)‖ * (Fintype.card ι : ℝ) * log (8 * (Fintype.card ι : ℝ) / δ)
  / N) + (Fintype.card ι : ℝ) * log (8 * (Fintype.card ι : ℝ) / δ) / N)} := by
  have hk1 : (1 : ℝ) ≤ fc ι := Nat.one_le_cast.mpr Fintype.card_pos; set u := log (8 * fc ι / δ)
  have hu : 0 < u := log_pos (by rw [one_lt_div hδ0]; linarith)
  refine (prGt ((measureReal_mono fun _ h ↦ ?_).trans
    ((empiricalCovMatrix_opNorm_tail_of_mem_Icc_zero_one hN hi hd hb hu).trans_eq ?_)))
  · dsimp only [mem_ofPred_eq] at h ⊢
    exact le_of_lt h
  · dsimp only [u, fc]
    rw [exp_neg, exp_log (by positivity)]
    field_simp [(by positivity : 0 < 8 * (Fintype.card ι : ℝ)).ne']

/-- **Expected $L^1$ operator-norm bound for `[0, 1]^ι` sample covariance with `‖Σ‖` scaling**. -/
theorem integral_empiricalCovMatrix_opNorm_le_of_mem_Icc_zero_one : ∫ ω, ‖empiricalCovMatrix (fun j
  ↦ X j ω) - TauCeti.covMatrix (P.map X₀)‖ ∂P ≤ 30 * (sqrt (‖TauCeti.covMatrix (P.map X₀)‖ *
  (Fintype.card ι : ℝ) * log (2 * (Fintype.card ι : ℝ) + 2) / N) + (Fintype.card ι : ℝ) * log (2 *
  (Fintype.card ι : ℝ) + 2) / N) := by
  set S := covM (P.map X₀); set k : ℝ := fc ι; set L : ℝ := log (2 * k + 2); have hk1 : ((1 : ℝ) ≤
    k) := (Nat.one_le_cast.mpr Fintype.card_pos); have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hL1 : 1 ≤ L := (le_log_iff_exp_le (by linarith)).mpr (exp_one_lt_d9.le.trans (by linarith))
  have hl8 : (log (8 * k) ≤ 2 * L) := (by
    dsimp only [L]; rw [← log_rpow (by linarith), rpow_two, log_le_log_iff (by positivity)
      (by positivity)]; nlinarith); have hWi := (iEmp (μ := 0) S fun j ↦ (lp2I (hd
    j).aemeasurable_fst (iccId (hd j) hb)).ae_eq (ae_of_all _ fun _ ↦ (sub_zero _).symm))
  have hbd := iTl hWi (C := 3) (α := ‖S‖ * k / N) (β := k / N) (L := L) (m := 2) (M := 1)
    (by norm_num) (by positivity) (by positivity) hL1 one_le_two zero_le_one fun x hx ↦ by
    set u : ℝ := log (8 * k) + x; have hu : (0 < u) := (add_pos_of_nonneg_of_pos (log_nonneg
      (by linarith)) hx); have hule : (u ≤ 2 * L + x) := (by dsimp [u]; linarith)
    refine (measureReal_mono fun ω hω ↦ ?_).trans
      ((empiricalCovMatrix_opNorm_tail_of_mem_Icc_zero_one hN hi hd hb hu).trans_eq ?_)
    · dsimp only [mem_ofPred_eq] at hω ⊢; have h1 : (√(‖S‖ * k * u / N) ≤ √(‖S‖ * k / N * (2 * L +
        x))) := (sqrt_le_sqrt (by rw [mul_div_right_comm]; gcongr)); have h2 : (k * u / N ≤ k / N
        * (2 * L + x)) := (by rw [mul_div_right_comm]; gcongr); dsimp only [empC, S, covM] at hω ⊢
      linarith
    · dsimp only [u, k, fc]; rw [neg_add, exp_add, ← mul_assoc, exp_neg, exp_log (by positivity),
        mul_inv_cancel₀ (by positivity), one_mul]
  rw [show ‖S‖ * k / N * L = ‖S‖ * k * L / N by ring, show k / N * L = k * L / N by ring] at hbd
  dsimp only [empC, S, covM, L, k, fc] at hbd ⊢; linarith [(sqrt_nonneg (‖covM (P.map X₀)‖ * fc ι *
    log (2 * fc ι + 2) / N)), (show 0 ≤ fc ι * log (2 * fc ι + 2) / N by positivity)]
end BoundedSample
/-- **$\log$-free expected operator-norm bound for independent `[0, 1]^ι` coordinates**. -/
theorem integral_empiricalCovMatrix_opNorm_le_of_iIndepFun_mem_Icc_zero_one (hN : 0 < N) (hi :
  iIndepFun X P) (hd : ∀ j : Fin N, IdentDistrib (X j) X₀ P P) (hci : iIndepFun (fun i ω ↦ (X₀
  ω).ofLp i) P) (hb : ∀ i : ι, ∀ᵐ ω ∂P, (X₀ ω).ofLp i ∈ Icc (0 : ℝ) 1) : ∫ ω, ‖empiricalCovMatrix
  (fun j ↦ X j ω) - TauCeti.covMatrix (P.map X₀)‖ ∂P ≤ 4000 * (sqrt ((Fintype.card ι : ℝ) / N) +
  (Fintype.card ι : ℝ) / N) := by
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, show (16000 : ℝ) * (1 / 4) = 4000
    by norm_num] using integral_empiricalCovMatrix_opNorm_le_of_isSubgaussianVec hN hi hd
    (isSubgaussianVec_sub_integral_of_iIndepFun_mem_Icc_zero_one (hd ⟨0, hN⟩).aemeasurable_snd hci
    hb)
end BoundedCubeCovariance
/-! ### 4. Constructive `Fin 2` Witness -/
section BernoulliWitness
open scoped Matrix.Norms.L2Operator
/-- Canonical `{0, 1}`-valued hypercube sample in `EuclideanSpace ℝ ι`. -/
@[expose] def bernoulliCubeSample {N : ℕ} (ι : Type*) (ω : Fin N → ι → Bool) (j : Fin N) :
  EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ if ω j i then (1 : ℝ) else 0

lemma bernoulliCubeSample_def {N : ℕ} (ι : Type*) : bernoulliCubeSample (N := N) ι = fun ω j ↦
  WithLp.toLp 2 fun i ↦ if ω j i then (1 : ℝ) else 0 := rfl

@[simp, grind =] lemma bernoulliCubeSample_apply {N : ℕ} (ι : Type*) (ω : Fin N → ι → Bool) (j : Fin
  N) (i : ι) : (bernoulliCubeSample ι ω j).ofLp i = if ω j i then 1 else 0 := rfl

private abbrev Q₂ : Measure (Fin 2 → Bool) := rademacherProductMeasure (Fin 2)

private abbrev P₂ : Measure (Fin 2 → Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ Q₂

private def g₂ (b : Fin 2 → Bool) : Euc (Fin 2) := WithLp.toLp 2 fun i ↦ if b i then 1 else 0

private def φ₂ (c : Bool) : ℝ := if c then 1 else 0

private lemma mPj {α : Type*} [MeasurableSpace α] (f : (Fin 2 → Bool) → α) (hf : Measurable f) (j :
  Fin 2) : P₂.map (fun ω ↦ f (ω j)) = Q₂.map f := by
  rw [show (fun ω : Fin 2 → Fin 2 → Bool ↦ f (ω j)) = f ∘ (fun ω ↦ ω j) from rfl, ← Measure.map_map
    hf (measurable_pi_apply j), (measurePreserving_eval _ j).map_eq]

private lemma hiφ : iIndepFun (fun (i : Fin 2) (b : Fin 2 → Bool) ↦ φ₂ (b i)) Q₂ := by
  rw [show Q₂ = _ from rademacherProductMeasure_def (Fin 2)]; exact (iIndepFun_pi fun _ ↦
    (Measurable.of_discrete (f := φ₂)).aemeasurable)

/-- Exact population covariance `(1 / 4 : ℝ) • 1` for the `Fin 2` fair Bernoulli hypercube. -/
theorem covMatrix_bernoulliCubeSample_fin_two :
  let P₀ : Measure (Fin 2 → Fin 2 → Bool) := Measure.pi fun _ ↦ rademacherProductMeasure (Fin 2);
  TauCeti.covMatrix (P₀.map (fun ω ↦ bernoulliCubeSample (Fin 2) ω 0)) =
    (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro P₀; rw [show P₀.map (fun ω ↦ bernoulliCubeSample (Fin 2) ω 0) = Q₂.map g₂ from mPj g₂
    .of_discrete 0]; ext a b; have hL2 (i : Fin 2) : (MemLp (fun b : Fin 2 → Bool ↦ φ₂ (b i)) 2
    Q₂) := (MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun b ↦
    (by dsimp [φ₂]; cases b _ <;> norm_num))); rw [TauCeti.covMatrix_apply, covariance_map_fun (cPrj
    a).aestronglyMeasurable (cPrj b).aestronglyMeasurable Measurable.of_discrete.aemeasurable]
  change cov[fun x : Fin 2 → Bool ↦ φ₂ (x a), fun x : Fin 2 → Bool ↦ φ₂ (x b); Q₂] = _
  by_cases hab : a = b
  · subst hab; rw [covariance_self Measurable.of_discrete.aemeasurable, variance_eq_sub (hL2 a)]
    have hm1 : (∫ x, φ₂ (x a) ∂Q₂ = 1 / 2) := (by
      rw [← integral_map (measurable_pi_apply a).aemeasurable (Measurable.of_discrete (f :=
        φ₂)).aestronglyMeasurable, show Q₂ = _ from rademacherProductMeasure_def (Fin 2),
        (measurePreserving_eval _ a).map_eq, integral_bernoulliMeasure]; norm_num [φ₂])
    have hsq : ((fun x : Fin 2 → Bool ↦ φ₂ (x a)) ^ 2 = fun x ↦ φ₂ (x a)) := (by
      ext x; dsimp [φ₂]; cases x a <;> norm_num); rw [hsq, hm1]; simp; norm_num
  · rw [(hiφ.indepFun hab).covariance_eq_zero (hL2 a) (hL2 b), Matrix.smul_apply,
      Matrix.one_apply_ne hab, smul_zero]

/-- **Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**. -/
theorem exists_nontrivial_subgaussian_and_bounded_empiricalCovMatrix_fin_two :
  let P₀ : Measure (Fin 2 → Fin 2 → Bool) := Measure.pi fun _ ↦ rademacherProductMeasure (Fin 2);
  let X : Fin 2 → (Fin 2 → Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) :=
    fun j ω ↦ bernoulliCubeSample (Fin 2) ω j;
  iIndepFun X P₀ ∧ (∀ j : Fin 2, IdentDistrib (X j) (X 0) P₀ P₀) ∧
    IsSubgaussianVec (fun ω ↦ X 0 ω - ∫ ω', X 0 ω' ∂P₀) (1 / 4) P₀ ∧
    (∀ᵐ ω ∂P₀, ∀ i : Fin 2, (X 0 ω).ofLp i ∈ Icc (0 : ℝ) 1) ∧ ‖TauCeti.covMatrix (P₀.map (X 0))‖ =
    1 / 4 ∧ ∃ ω : Fin 2 → Fin 2 → Bool, empiricalCovMatrix (fun j ↦ X j ω) ≠ 0 := by
  intro P₀ X; have hg : Measurable g₂ := .of_discrete; have hd (j : Fin 2) : (IdentDistrib (X j) (X
    0) P₀ P₀) := (⟨(hg.comp (measurable_pi_apply j)).aemeasurable, (hg.comp (measurable_pi_apply
    0)).aemeasurable, (mPj g₂ hg j).trans (mPj g₂ hg 0).symm⟩); have hc0 : (iIndepFun (fun i (ω :
    Fin 2 → Fin 2 → Bool) ↦ (X 0 ω).ofLp i) P₀) := (by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun _ ↦ Measurable.of_discrete.aemeasurable, show P₀.map
      (fun (ω : Fin 2 → Fin 2 → Bool) (i : Fin 2) ↦ (X 0 ω).ofLp i) = Q₂.map (fun b i ↦ φ₂ (b i))
      from mPj (fun b i ↦ φ₂ (b i)) .of_discrete 0, (iIndepFun_iff_map_fun_eq_pi_map fun _ ↦
      Measurable.of_discrete.aemeasurable).mp hiφ]; exact (congrArg Measure.pi (funext fun i ↦ (mPj
      (fun b ↦ φ₂ (b i)) .of_discrete 0).symm))); have hbi (i : Fin 2) : (∀ᵐ ω ∂P₀, (X 0 ω).ofLp i ∈
    Icc (0 : ℝ) 1) := (ae_of_all _ fun ω ↦ (by dsimp [X]; cases ω 0 i <;> simp))
  refine ⟨iIndepFun_pi fun _ ↦ hg.aemeasurable, hd,
    isSubgaussianVec_sub_integral_of_iIndepFun_mem_Icc_zero_one (hd 0).aemeasurable_snd hc0 hbi,
    eventually_all.mpr hbi,
    (by rw [covMatrix_bernoulliCubeSample_fin_two, Matrix.l2_opNorm_smul_one]; norm_num), ⟨fun j _ ↦
    j == 0, fun h0 ↦ ?_⟩⟩; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
  simp [X, empiricalCovMatrix_apply, Fin.sum_univ_two] at h00; norm_num at h00
end BernoulliWitness
end ProbabilityTheory
