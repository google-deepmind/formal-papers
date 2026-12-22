module

public import PaperLib.Probability.Moments.OrliczSubgaussianMGF
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import PaperLib.MeasureTheory.Function.OrliczSpace
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sub-Gaussian Population and Sample Second-Moment Operator-Norm Concentration

Non-asymptotic spectral-norm control for population and empirical second-moment matrices of
random vectors whose unit-sphere projections have bounded $\psi_2$-Orlicz norm:

1. **Population second-moment spectral bounds**: $X \in L^2(\mu)$ from directional
   $\psi_2$-membership, plus $(\log 2)\,K^2$ and $K^2$ quadratic-form and spectral-norm bounds
   for `ProbabilityTheory.secondMomentMatrix`.
2. **Empirical second-moment bridge**: identification with `TauCeti.sampleSecondMoment` on
   `EuclideanSpace` samples and control of $n^{-1} \sum_i \langle v, X_i \rangle^2$ by the
   empirical spectral norm.
3. **Sample second-moment concentration**: $(1/4)$-net discretization of the unit sphere and
   the $\psi_1$-Orlicz Bernstein inequality yield non-asymptotic spectral-norm tail bounds for
   $\hat{\Sigma} - \bar{\Sigma}$ and $\hat{\Sigma}$, plus uniform quadratic-form bounds.
4. **Constructive witnesses**: a four-point sharpness family showing necessity of the $K^2$ scale
   factor (alongside a private 2D Rademacher witness).

## Main declarations

* `ProbabilityTheory.memLp_two_of_psiOrliczNorm_inner`,
  `ProbabilityTheory.dotProduct_secondMomentMatrix_mulVec_le_log_two_mul_sq`,
  `ProbabilityTheory.spectralNorm_secondMomentMatrix_le_log_two_mul_sq`,
  `ProbabilityTheory.spectralNorm_secondMomentMatrix_le_sq`,
  `ProbabilityTheory.l2_opNorm_secondMomentMatrix_le_log_two_mul_sq`,
  `ProbabilityTheory.l2_opNorm_secondMomentMatrix_le_sq`.
* `ProbabilityTheory.sampleSecondMoment_ofLp_eq`,
  `ProbabilityTheory.dotProduct_sampleSecondMoment_mulVec_eq_sum_inner_sq`,
  `ProbabilityTheory.sum_inner_sq_le_spectralNorm_sampleSecondMoment`.
* `ProbabilityTheory.subgaussian_sampleSecondMoment_deviation_tail`,
  `ProbabilityTheory.subgaussian_sampleSecondMoment_deviation_prob_ge`,
  `ProbabilityTheory.subgaussian_sampleSecondMoment_spectralNorm_tail`,
  `ProbabilityTheory.exists_subgaussian_sampleSecondMoment_spectralNorm_le`,
  `ProbabilityTheory.subgaussian_sampleSecondMoment_quadForm_prob_ge`,
  `ProbabilityTheory.exists_subgaussian_sampleSecondMoment_quadForm_le`.
* `ProbabilityTheory.exists_sharpness_subgaussian_sampleSecondMoment_deviation`.

## References

* Mohammad Hossein Amani, Simone Bombari, Marco Mondelli, Rattana Pukdee, Stefano Rini, *Sharp
  asymptotics on the compression of two-layer neural networks*, arXiv:2205.08199 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal
  ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Population second-moment operator-norm bounds from directional $\psi_2$ norm -/

section PopulationSecondMoment

variable {Ω ι : Type*} [MeasurableSpace Ω]

private lemma inner_eq_dotProduct_ofLp [Fintype ι] (u v : EuclideanSpace ℝ ι) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma dotProduct_ofLp_self_eq_norm_sq [Fintype ι] (u : EuclideanSpace ℝ ι) :
    u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
  rw [← inner_eq_dotProduct_ofLp, real_inner_self_eq_norm_sq]

private lemma inner_toEuclideanLin_eq_dotProduct {κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (B : Matrix ι κ ℝ) (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    ⟪u, B.toEuclideanLin v⟫_ℝ = u.ofLp ⬝ᵥ (B *ᵥ v.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by
    change (B *ᵥ v.ofLp) i * u.ofLp i = u.ofLp i * (B *ᵥ v.ofLp) i; ring

private lemma abs_dotProduct_mulVec_le_spectralNorm {κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (B : Matrix ι κ ℝ) (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    |u.ofLp ⬝ᵥ (B *ᵥ v.ofLp)| ≤ Matrix.spectralNorm B * ‖u‖ * ‖v‖ := by
  rw [← inner_toEuclideanLin_eq_dotProduct]
  calc |⟪u, B.toEuclideanLin v⟫_ℝ|
      ≤ ‖u‖ * ‖B.toEuclideanLin v‖ := abs_real_inner_le_norm u (B.toEuclideanLin v)
    _ ≤ ‖u‖ * (Matrix.spectralNorm B * ‖v‖) :=
        mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm B v) (norm_nonneg u)
    _ = Matrix.spectralNorm B * ‖u‖ * ‖v‖ := by ring

/-- Square-integrability $X \in L^2(\mu)$ from directional $\psi_2$-membership on the sphere. -/
theorem memLp_two_of_psiOrliczNorm_inner [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ ι} (hX : AEStronglyMeasurable X μ)
    (hmem : ∀ u : EuclideanSpace ℝ ι, ‖u‖ = 1 → MemOrliczPsi 2 (fun ω ↦ ⟪u, X ω⟫_ℝ) μ) :
    MemLp X 2 μ := by
  classical
  have hcoord : ∀ j : ι, MemLp (fun ω ↦ (X ω).ofLp j) 2 μ := fun j ↦ by
    let e : EuclideanSpace ℝ ι := EuclideanSpace.single j (1 : ℝ)
    have he_norm : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
    have hmeas_e : AEStronglyMeasurable (fun ω ↦ ⟪e, X ω⟫_ℝ) μ :=
      (continuous_const.inner continuous_id).comp_aestronglyMeasurable hX
    have hmeas_j : AEStronglyMeasurable (fun ω ↦ (X ω).ofLp j) μ :=
      (EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable hX
    refine (memLp_two_of_memOrliczPsi_two hmeas_e (hmem e he_norm)).congr_norm hmeas_j
      (ae_of_all _ fun ω ↦ ?_)
    simp [e, EuclideanSpace.inner_single_left]
  rw [show X = fun ω ↦ ∑ j : ι, (X ω).ofLp j • EuclideanSpace.single j (1 : ℝ) by
    ext ω j; simp [EuclideanSpace.single, Pi.single_apply]]
  have hsum : ∀ s : Finset ι,
      MemLp (fun ω ↦ ∑ j ∈ s, (X ω).ofLp j • EuclideanSpace.single j (1 : ℝ)) 2 μ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hterm : MemLp (fun ω ↦ (X ω).ofLp a • EuclideanSpace.single a (1 : ℝ)) 2 μ := by
        refine (hcoord a).mono ((hcoord a).aestronglyMeasurable.smul_const _)
          (ae_of_all _ fun ω ↦ ?_)
        rw [norm_smul, show ‖EuclideanSpace.single a (1 : ℝ)‖ = 1 by simp [PiLp.norm_single],
          mul_one]
      exact hterm.add ih
  exact hsum Finset.univ

/-- Quadratic-form bound $u^\top \mathbb{E}[X X^\top] u \le (\log 2)\,K^2 \|u\|_2^2$ from
directional $\psi_2$-Orlicz control. -/
theorem dotProduct_secondMomentMatrix_mulVec_le_log_two_mul_sq [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 ≤ K)
    {X : Ω → EuclideanSpace ℝ ι} (hX : AEStronglyMeasurable X μ)
    (hdir : ∀ u : EuclideanSpace ℝ ι, ‖u‖ = 1 →
      MemOrliczPsi 2 (fun ω ↦ ⟪u, X ω⟫_ℝ) μ ∧ psiOrliczNorm 2 (fun ω ↦ ⟪u, X ω⟫_ℝ) μ ≤ K)
    (u : EuclideanSpace ℝ ι) :
    u.ofLp ⬝ᵥ (secondMomentMatrix μ X *ᵥ u.ofLp) ≤ Real.log 2 * K ^ 2 * ‖u‖ ^ 2 := by
  have hX2 : MemLp X 2 μ := memLp_two_of_psiOrliczNorm_inner hX fun v hv ↦ (hdir v hv).1
  rw [dotProduct_secondMomentMatrix_mulVec hX2]
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let w : EuclideanSpace ℝ ι := ‖u‖⁻¹ • u
    have hw_norm : ‖w‖ = 1 := by
      dsimp only [w]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_pos.ne']
    obtain ⟨hmem_w, hle_w⟩ := hdir w hw_norm
    have hmeas_w : AEStronglyMeasurable (fun ω ↦ ⟪w, X ω⟫_ℝ) μ :=
      (continuous_const.inner continuous_id).comp_aestronglyMeasurable hX
    have hsq_w := integral_sq_le_log_two_mul_sq_of_memOrliczPsi hK hmeas_w hmem_w hle_w
    have hpt : (fun ω ↦ (u.ofLp ⬝ᵥ (X ω).ofLp) ^ 2) = fun ω ↦ ‖u‖ ^ 2 * ⟪w, X ω⟫_ℝ ^ 2 := by
      ext ω; rw [← inner_eq_dotProduct_ofLp]; dsimp only [w]
      rw [real_inner_smul_left, mul_pow, inv_pow, mul_inv_cancel_left₀ (sq_pos_of_pos hu_pos).ne']
    rw [hpt, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hsq_w (sq_nonneg ‖u‖)).trans_eq (by ring)

/-- **Sharp population second-moment spectral-norm bound**: under directional $\psi_2$-norm
control $\|\langle u, X \rangle\|_{\psi_2} \le K$ ($K \ge 0$), $X \in L^2(\mu)$ and
$\|\mathbb{E}[X X^\top]\|_{\mathrm{op}} \le (\log 2)\,K^2$. -/
theorem spectralNorm_secondMomentMatrix_le_log_two_mul_sq [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 ≤ K)
    {X : Ω → EuclideanSpace ℝ ι} (hX : AEStronglyMeasurable X μ)
    (hdir : ∀ u : EuclideanSpace ℝ ι, ‖u‖ = 1 →
      MemOrliczPsi 2 (fun ω ↦ ⟪u, X ω⟫_ℝ) μ ∧ psiOrliczNorm 2 (fun ω ↦ ⟪u, X ω⟫_ℝ) μ ≤ K) :
    MemLp X 2 μ ∧ Matrix.spectralNorm (secondMomentMatrix μ X) ≤ Real.log 2 * K ^ 2 := by
  have hX2 : MemLp X 2 μ := memLp_two_of_psiOrliczNorm_inner hX fun v hv ↦ (hdir v hv).1
  refine ⟨hX2, ?_⟩
  have hc_nn : 0 ≤ Real.log 2 * K ^ 2 := mul_nonneg (Real.log_nonneg one_le_two) (sq_nonneg K)
  have hquad : ∀ v : ι → ℝ,
      v ⬝ᵥ secondMomentMatrix μ X *ᵥ v ≤ (Real.log 2 * K ^ 2) * (v ⬝ᵥ v) := fun v ↦ by
    have h := dotProduct_secondMomentMatrix_mulVec_le_log_two_mul_sq hK hX hdir (WithLp.toLp 2 v)
    rwa [← dotProduct_ofLp_self_eq_norm_sq (WithLp.toLp 2 v)] at h
  rw [Matrix.spectralNorm_eq_l2OpNorm, secondMomentMatrix_eq_crossSecondMomentMatrix_self]
  exact (l2_opNorm_crossSecondMoment_le_of_quad_le hX2 hX2 hc_nn hc_nn hquad hquad).trans_eq
    (Real.mul_self_sqrt hc_nn)

/-- **Coarse population second-moment spectral-norm bound**: $X \in L^2(\mu)$ and
$\|\mathbb{E}[X X^\top]\|_{\mathrm{op}} \le K^2$. -/
theorem spectralNorm_secondMomentMatrix_le_sq [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 ≤ K)
    {X : Ω → EuclideanSpace ℝ ι} (hX : AEStronglyMeasurable X μ)
    (hdir : ∀ u : EuclideanSpace ℝ ι, ‖u‖ = 1 →
      MemOrliczPsi 2 (fun ω ↦ ⟪u, X ω⟫_ℝ) μ ∧ psiOrliczNorm 2 (fun ω ↦ ⟪u, X ω⟫_ℝ) μ ≤ K) :
    MemLp X 2 μ ∧ Matrix.spectralNorm (secondMomentMatrix μ X) ≤ K ^ 2 := by
  obtain ⟨hX2, hle⟩ := spectralNorm_secondMomentMatrix_le_log_two_mul_sq hK hX hdir
  have hlog1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  exact ⟨hX2, hle.trans ((mul_le_mul_of_nonneg_right hlog1 (sq_nonneg K)).trans_eq (one_mul _))⟩

/-- `Matrix.Norms.L2Operator` norm form of `spectralNorm_secondMomentMatrix_le_log_two_mul_sq`. -/
theorem l2_opNorm_secondMomentMatrix_le_log_two_mul_sq [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 ≤ K)
    {X : Ω → EuclideanSpace ℝ ι} (hX : AEStronglyMeasurable X μ)
    (hdir : ∀ u : EuclideanSpace ℝ ι, ‖u‖ = 1 →
      MemOrliczPsi 2 (fun ω ↦ ⟪u, X ω⟫_ℝ) μ ∧ psiOrliczNorm 2 (fun ω ↦ ⟪u, X ω⟫_ℝ) μ ≤ K) :
    ‖secondMomentMatrix μ X‖ ≤ Real.log 2 * K ^ 2 :=
  (spectralNorm_secondMomentMatrix_le_log_two_mul_sq hK hX hdir).2

/-- `Matrix.Norms.L2Operator` norm form of `spectralNorm_secondMomentMatrix_le_sq`. -/
theorem l2_opNorm_secondMomentMatrix_le_sq [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 ≤ K)
    {X : Ω → EuclideanSpace ℝ ι} (hX : AEStronglyMeasurable X μ)
    (hdir : ∀ u : EuclideanSpace ℝ ι, ‖u‖ = 1 →
      MemOrliczPsi 2 (fun ω ↦ ⟪u, X ω⟫_ℝ) μ ∧ psiOrliczNorm 2 (fun ω ↦ ⟪u, X ω⟫_ℝ) μ ≤ K) :
    ‖secondMomentMatrix μ X‖ ≤ K ^ 2 :=
  (spectralNorm_secondMomentMatrix_le_sq hK hX hdir).2

end PopulationSecondMoment

/-! ### 2. Empirical second-moment bridge and quadratic-form representation -/

section SampleSecondMomentBridge

private lemma dotProduct_vecMulVec_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u x : ι → ℝ) (v y : κ → ℝ) :
    u ⬝ᵥ (Matrix.vecMulVec x y *ᵥ v) = (u ⬝ᵥ x) * (v ⬝ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Identification between `TauCeti.sampleSecondMoment` on real Euclidean sample vectors and
$n^{-1} \sum_{i=1}^n X_i(\omega) X_i(\omega)^\top$. -/
theorem sampleSecondMoment_ofLp_eq {Ω ι : Type*} {n : ℕ}
    (X : Fin n → Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    TauCeti.sampleSecondMoment (fun i : Fin n ↦ (X i ω).ofLp) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (X i ω).ofLp (X i ω).ofLp := by
  rw [TauCeti.sampleSecondMoment_def, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]
  simp only [star_trivial]

/-- Quadratic-form identity
$v^\top \hat{\Sigma}(\omega) v = n^{-1} \sum_{i=1}^n \langle v, X_i(\omega) \rangle^2$. -/
theorem dotProduct_sampleSecondMoment_mulVec_eq_sum_inner_sq {Ω ι : Type*} [Fintype ι] {n : ℕ}
    (X : Fin n → Ω → EuclideanSpace ℝ ι) (ω : Ω) (v : EuclideanSpace ℝ ι) :
    v.ofLp ⬝ᵥ (((n : ℝ)⁻¹ • ∑ i : Fin n,
        Matrix.vecMulVec (X i ω).ofLp (X i ω).ofLp) *ᵥ v.ofLp) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪v, X i ω⟫_ℝ ^ 2 := by
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct_vecMulVec_mulVec, ← inner_eq_dotProduct_ofLp, sq]

/-- Deterministic bound on the empirical directional second moment by the spectral norm of the
empirical second-moment matrix. -/
theorem sum_inner_sq_le_spectralNorm_sampleSecondMoment {Ω ι : Type*} [Fintype ι]
    [DecidableEq ι] {n : ℕ} (X : Fin n → Ω → EuclideanSpace ℝ ι) (ω : Ω)
    (v : EuclideanSpace ℝ ι) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪v, X i ω⟫_ℝ ^ 2 ≤
      Matrix.spectralNorm
        ((n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (X i ω).ofLp (X i ω).ofLp) * ‖v‖ ^ 2 := by
  let S := (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (X i ω).ofLp (X i ω).ofLp
  rw [← dotProduct_sampleSecondMoment_mulVec_eq_sum_inner_sq]
  exact (le_abs_self (v.ofLp ⬝ᵥ (S *ᵥ v.ofLp))).trans
    ((abs_dotProduct_mulVec_le_spectralNorm S v v).trans_eq (by ring))

end SampleSecondMomentBridge

/-! ### 3. Vershynin Remark 5.40: sub-Gaussian sample second-moment spectral concentration -/

section SampleCovarianceConcentration

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma ae_zero_of_psiOrliczNorm_inner_le_zero {d : ℕ} {μ : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X μ)
    (hdir : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      MemOrliczPsi 2 (fun ω ↦ ⟪u, X ω⟫_ℝ) μ ∧ psiOrliczNorm 2 (fun ω ↦ ⟪u, X ω⟫_ℝ) μ ≤ 0) :
    X =ᵐ[μ] 0 := by
  have hcoord : ∀ j : Fin d, ∀ᵐ ω ∂μ, (X ω).ofLp j = 0 := fun j ↦ by
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
    have he_norm : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
    obtain ⟨hmem_e, hle_e⟩ := hdir e he_norm
    have hzero_e : psiOrliczNorm 2 (fun ω ↦ ⟪e, X ω⟫_ℝ) μ = 0 :=
      le_antisymm hle_e (psiOrliczNorm_nonneg 2 _ μ)
    have hmeas_e : AEStronglyMeasurable (fun ω ↦ ⟪e, X ω⟫_ℝ) μ :=
      (continuous_const.inner continuous_id).comp_aestronglyMeasurable hX
    have hae_e : (fun ω ↦ ⟪e, X ω⟫_ℝ) =ᵐ[μ] 0 :=
      (eOrliczPsiNorm_eq_zero_iff zero_lt_two hmeas_e).mp
        ((ENNReal.toReal_eq_zero_iff _).mp hzero_e |>.resolve_right hmem_e)
    exact hae_e.mono fun ω (hω : ⟪e, X ω⟫_ℝ = 0) ↦ by
      simpa [e, EuclideanSpace.inner_single_left] using hω
  exact (eventually_all.mpr hcoord).mono fun ω hω ↦ by ext j; exact hω j

private lemma centered_inner_mul_psi1_le {d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : ℝ} (hK : 0 < K) {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X μ)
    (hdir : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      MemOrliczPsi 2 (fun ω ↦ ⟪u, X ω⟫_ℝ) μ ∧ psiOrliczNorm 2 (fun ω ↦ ⟪u, X ω⟫_ℝ) μ ≤ K)
    {u v : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    let m : ℝ := ∫ ω', ⟪u, X ω'⟫_ℝ * ⟪v, X ω'⟫_ℝ ∂μ
    (∫ ω, (⟪u, X ω⟫_ℝ * ⟪v, X ω⟫_ℝ - m) ∂μ = 0) ∧
      MeasureTheory.eLuxemburgNorm (expPowerYoung 1)
        (fun ω ↦ ⟪u, X ω⟫_ℝ * ⟪v, X ω⟫_ℝ - m) μ ≤ ENNReal.ofReal (2 * K ^ 2) := by
  intro m
  obtain ⟨hmem_u, hle_u⟩ := hdir u hu; obtain ⟨hmem_v, hle_v⟩ := hdir v hv
  have hmeas_u : AEStronglyMeasurable (fun ω ↦ ⟪u, X ω⟫_ℝ) μ :=
    (continuous_const.inner continuous_id).comp_aestronglyMeasurable hX
  have hmeas_v : AEStronglyMeasurable (fun ω ↦ ⟪v, X ω⟫_ℝ) μ :=
    (continuous_const.inner continuous_id).comp_aestronglyMeasurable hX
  have hlp_u := memLp_two_of_memOrliczPsi_two hmeas_u hmem_u
  have hlp_v := memLp_two_of_memOrliczPsi_two hmeas_v hmem_v
  have hint_uv : Integrable (fun ω ↦ ⟪u, X ω⟫_ℝ * ⟪v, X ω⟫_ℝ) μ := hlp_u.integrable_mul hlp_v
  have hmean : ∫ ω, (⟪u, X ω⟫_ℝ * ⟪v, X ω⟫_ℝ - m) ∂μ = 0 := by
    rw [integral_sub hint_uv (integrable_const m), integral_const, probReal_univ, one_smul]
    exact sub_self m
  have hm_abs : |m| ≤ Real.log 2 * K ^ 2 := by
    have hsq_u := integral_sq_le_log_two_mul_sq_of_memOrliczPsi hK.le hmeas_u hmem_u hle_u
    have hsq_v := integral_sq_le_log_two_mul_sq_of_memOrliczPsi hK.le hmeas_v hmem_v hle_v
    have hint_u2 : Integrable (fun ω ↦ ⟪u, X ω⟫_ℝ ^ 2) μ := hlp_u.integrable_sq
    have hint_v2 : Integrable (fun ω ↦ ⟪v, X ω⟫_ℝ ^ 2) μ := hlp_v.integrable_sq
    calc |m| ≤ ∫ ω, |⟪u, X ω⟫_ℝ * ⟪v, X ω⟫_ℝ| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (⟪u, X ω⟫_ℝ ^ 2 + ⟪v, X ω⟫_ℝ ^ 2) / 2 ∂μ := by
          refine integral_mono hint_uv.abs ((hint_u2.add hint_v2).div_const 2) fun ω ↦ ?_
          rw [abs_mul]
          linarith [sq_nonneg (|⟪u, X ω⟫_ℝ| - |⟪v, X ω⟫_ℝ|),
            sq_abs ⟪u, X ω⟫_ℝ, sq_abs ⟪v, X ω⟫_ℝ]
      _ = ((∫ ω, ⟪u, X ω⟫_ℝ ^ 2 ∂μ) + ∫ ω, ⟪v, X ω⟫_ℝ ^ 2 ∂μ) / 2 := by
          rw [integral_div, integral_add hint_u2 hint_v2]
      _ ≤ Real.log 2 * K ^ 2 := by linarith
  have hprod_norm : MeasureTheory.eLuxemburgNorm (expPowerYoung 1)
      (fun ω ↦ ⟪u, X ω⟫_ℝ * ⟪v, X ω⟫_ℝ) μ ≤ ENNReal.ofReal (K ^ 2) := by
    have hnu := eLuxemburgNorm_expPowerYoung_le_of_memOrliczPsi hK.le hmem_u hle_u
    have hnv := eLuxemburgNorm_expPowerYoung_le_of_memOrliczPsi hK.le hmem_v hle_v
    exact (eLuxemburgNorm_expPowerYoung_one_mul_le hmeas_u hmeas_v).trans
      ((mul_le_mul' hnu hnv).trans_eq ((ENNReal.ofReal_mul hK.le).symm.trans (by rw [sq])))
  have hconst_norm : MeasureTheory.eLuxemburgNorm (expPowerYoung 1)
      (fun _ : Ω ↦ -m) μ ≤ ENNReal.ofReal (K ^ 2) := by
    refine (eLuxemburgNorm_expPowerYoung_one_const (-m)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_neg, div_le_iff₀ (Real.log_pos one_lt_two)]; linarith
  refine ⟨hmean, ?_⟩
  rw [show (fun ω ↦ ⟪u, X ω⟫_ℝ * ⟪v, X ω⟫_ℝ - m) =
      (fun ω ↦ ⟪u, X ω⟫_ℝ * ⟪v, X ω⟫_ℝ) + fun _ ↦ -m by ext ω; simp [sub_eq_add_neg]]
  exact (MeasureTheory.eLuxemburgNorm_add_le (isYoungFunction_expPowerYoung le_rfl)
    (hmeas_u.mul hmeas_v) aestronglyMeasurable_const).trans
    ((add_le_add hprod_norm hconst_norm).trans_eq (by
      rw [← ENNReal.ofReal_add (sq_nonneg K) (sq_nonneg K), two_mul]))

/-- **Sub-Gaussian sample second-moment spectral deviation inequality**: for independent
random vectors $X_1, \dots, X_n : \Omega \to \mathbb{R}^d$ ($n, d \ge 1$) with directional
$\psi_2$-norm at most $K \ge 0$ and any $s \ge 0$,
$\mathbb{P}(\|\hat{\Sigma} - \bar{\Sigma}\|_{\mathrm{op}} >
48 K^2 (\sqrt{(d \log 81 + s)/n} + (d \log 81 + s)/n)) \le 2 e^{-s}$. -/
theorem subgaussian_sampleSecondMoment_deviation_tail {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {K s : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun X μ)
    (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hdir : ∀ i (u : EuclideanSpace ℝ (Fin d)), ‖u‖ = 1 →
      MemOrliczPsi 2 (fun ω ↦ ⟪u, X i ω⟫_ℝ) μ ∧ psiOrliczNorm 2 (fun ω ↦ ⟪u, X i ω⟫_ℝ) μ ≤ K) :
    μ.real {ω |
      48 * K ^ 2 * (Real.sqrt (((d : ℝ) * Real.log 81 + s) / n) +
          ((d : ℝ) * Real.log 81 + s) / n) <
        Matrix.spectralNorm
          (((n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (X i ω).ofLp (X i ω).ofLp) -
            ((n : ℝ)⁻¹ • ∑ i : Fin n, secondMomentMatrix μ (X i)))} ≤
      2 * Real.exp (-s) := by
  let Shat : Ω → Matrix (Fin d) (Fin d) ℝ :=
    fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (X i ω).ofLp (X i ω).ofLp
  let Sbar : Matrix (Fin d) (Fin d) ℝ := (n : ℝ)⁻¹ • ∑ i : Fin n, secondMomentMatrix μ (X i)
  rcases hK.eq_or_lt with rfl | hKpos
  · have hae_i : ∀ i : Fin n, X i =ᵐ[μ] 0 := fun i ↦
      ae_zero_of_psiOrliczNorm_inner_le_zero (hX i) (hdir i)
    have hSbar0 : Sbar = 0 := by
      dsimp only [Sbar]
      have h0 : ∀ i : Fin n, secondMomentMatrix μ (X i) = 0 := fun i ↦
        (secondMomentMatrix_congr_ae (hae_i i)).trans (secondMomentMatrix_zero μ)
      simp [h0]
    have hae_all : ∀ᵐ ω ∂μ, ∀ i : Fin n, X i ω = 0 := eventually_all.mpr hae_i
    have hsub : {ω | 0 < Matrix.spectralNorm (Shat ω - Sbar)} ⊆
        {ω | ¬ ∀ i : Fin n, X i ω = 0} := fun ω hω h0 ↦ by
      have hShat0 : Shat ω = 0 := by dsimp only [Shat]; simp [h0]
      simp [hShat0, hSbar0] at hω
    have hnull : μ {ω | ¬ ∀ i : Fin n, X i ω = 0} = 0 := by rwa [← ae_iff]
    have hmr : μ.real {ω | ¬ ∀ i : Fin n, X i ω = 0} = 0 := by
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul]
    exact ((measureReal_mono hsub (measure_ne_top μ _)).trans_eq hmr).trans (by positivity)
  · obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
      exists_finset_isCover_sphere_euclideanSpace d (by norm_num : (1 / 4 : ℝ≥0) ≠ 0)
    have hN_card9 : (N.card : ℝ) ≤ (9 : ℝ) ^ d := hN_card.trans_eq (by norm_num)
    have hN_ball : (N : Set (EuclideanSpace ℝ (Fin d))) ⊆ closedBall 0 1 :=
      hN_sub.trans sphere_subset_closedBall
    set x : ℝ := (d : ℝ) * Real.log 81 + s
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hx_pos : 0 < x := by
      have hlog81 : 0 < Real.log 81 := Real.log_pos (by norm_num)
      dsimp only [x]; nlinarith
    set M : ℝ := 24 * K ^ 2 * (Real.sqrt (x / n) + x / n)
    have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
    have hX2 : ∀ i : Fin n, MemLp (X i) 2 μ := fun i ↦
      memLp_two_of_psiOrliczNorm_inner (hX i) fun u hu ↦ (hdir i u hu).1
    let Bad : Set Ω := ⋃ p ∈ (N ×ˢ N),
      {ω | M < |p.1.ofLp ⬝ᵥ ((Shat ω - Sbar) *ᵥ p.2.ofLp)|}
    have hsub_bad : {ω | 2 * M < Matrix.spectralNorm (Shat ω - Sbar)} ⊆ Bad := by
      intro ω hω; by_contra hnot
      have hall : ∀ u ∈ N, ∀ v ∈ N,
          |u.ofLp ⬝ᵥ ((Shat ω - Sbar) *ᵥ v.ofLp)| ≤ M := fun u hu v hv ↦ by
        by_contra! hgt
        exact hnot (Set.mem_biUnion (Finset.mk_mem_product hu hv) hgt)
      have hspec := spectralNorm_le_of_isCover_sphere (Shat ω - Sbar)
        (by norm_num : (1 / 4 : ℝ≥0) < 1 / 2) hM_nn hN_ball hN_cov hN_cov hall
      rw [show (1 - 2 * ((1 / 4 : ℝ≥0) : ℝ))⁻¹ = (2 : ℝ) by norm_num] at hspec
      exact not_le_of_gt (Set.mem_ofPred_eq.mp hω) hspec
    have hterm : ∀ p ∈ (N ×ˢ N),
        μ.real {ω | M < |p.1.ofLp ⬝ᵥ ((Shat ω - Sbar) *ᵥ p.2.ofLp)|} ≤
          2 * Real.exp (-x) := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨huN, hvN⟩
      have hu : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp (hN_sub huN)
      have hv : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.mp (hN_sub hvN)
      let m_i : Fin n → ℝ := fun i ↦ ∫ ω', ⟪p.1, X i ω'⟫_ℝ * ⟪p.2, X i ω'⟫_ℝ ∂μ
      let Y : Fin n → Ω → ℝ := fun i ω ↦ ⟪p.1, X i ω⟫_ℝ * ⟪p.2, X i ω⟫_ℝ - m_i i
      have hY_indep : iIndepFun Y μ := h_indep.comp
        (fun i z ↦ ⟪p.1, z⟫_ℝ * ⟪p.2, z⟫_ℝ - m_i i)
        (fun _ ↦ (((continuous_const.inner continuous_id).mul
          (continuous_const.inner continuous_id)).sub continuous_const).measurable)
      have hY_meas : ∀ i, AEStronglyMeasurable (Y i) μ := fun i ↦
        (((continuous_const.inner continuous_id).mul
          (continuous_const.inner continuous_id)).sub continuous_const)
          |>.comp_aestronglyMeasurable (hX i)
      have hY_props : ∀ i, (∫ ω, Y i ω ∂μ = 0) ∧
          MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (Y i) μ ≤
            ENNReal.ofReal (2 * K ^ 2) := fun i ↦
        centered_inner_mul_psi1_le hKpos (hX i) (hdir i) hu hv
      have hdot_eq : ∀ ω, p.1.ofLp ⬝ᵥ ((Shat ω - Sbar) *ᵥ p.2.ofLp) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω := fun ω ↦ by
        dsimp only [Shat, Sbar]
        rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
          Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          Matrix.sum_mulVec, dotProduct_sum, Matrix.sum_mulVec, dotProduct_sum,
          ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [dotProduct_vecMulVec_mulVec, ← inner_eq_dotProduct_ofLp,
          ← inner_eq_dotProduct_ofLp, secondMomentMatrix_eq_crossSecondMomentMatrix_self,
          dotProduct_crossSecondMomentMatrix_mulVec (hX2 i) (hX2 i)]
        dsimp only [Y, m_i]; simp_rw [← inner_eq_dotProduct_ofLp]
      have hbern := bernstein_orliczPsi1_tail hn (by positivity : 0 < 2 * K ^ 2) hx_pos
        hY_indep hY_meas (fun i ↦ (hY_props i).1) (fun i ↦ (hY_props i).2)
      refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _)).trans hbern
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [← hdot_eq ω]
      exact (show 12 * (2 * K ^ 2) * (Real.sqrt (x / n) + x / n) = M by
        dsimp only [M]; ring).trans_lt hω
    have h2M : 48 * K ^ 2 * (Real.sqrt (x / n) + x / n) = 2 * M := by dsimp only [M]; ring
    rw [h2M]
    calc μ.real {ω | 2 * M < Matrix.spectralNorm (Shat ω - Sbar)}
        ≤ μ.real Bad := measureReal_mono hsub_bad (measure_ne_top μ _)
      _ ≤ ∑ p ∈ (N ×ˢ N),
            μ.real {ω | M < |p.1.ofLp ⬝ᵥ ((Shat ω - Sbar) *ᵥ p.2.ofLp)|} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ (N ×ˢ N), (2 * Real.exp (-x)) := Finset.sum_le_sum hterm
      _ = ((N ×ˢ N).card : ℝ) * (2 * Real.exp (-x)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (81 : ℝ) ^ d * (2 * Real.exp (-x)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Finset.card_product, Nat.cast_mul,
            show (81 : ℝ) ^ d = (9 : ℝ) ^ d * (9 : ℝ) ^ d by rw [← mul_pow]; norm_num]
          exact mul_le_mul hN_card9 hN_card9 (Nat.cast_nonneg _) (by positivity)
      _ = 2 * Real.exp (-s) := by
          rw [show (81 : ℝ) ^ d = Real.exp ((d : ℕ) * Real.log 81) by
            rw [exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 81)],
            mul_left_comm, ← Real.exp_add]
          congr 2; dsimp only [x]; ring

/-- High-probability event form of `subgaussian_sampleSecondMoment_deviation_tail`. -/
theorem subgaussian_sampleSecondMoment_deviation_prob_ge {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {K s : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun X μ)
    (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hdir : ∀ i (u : EuclideanSpace ℝ (Fin d)), ‖u‖ = 1 →
      MemOrliczPsi 2 (fun ω ↦ ⟪u, X i ω⟫_ℝ) μ ∧ psiOrliczNorm 2 (fun ω ↦ ⟪u, X i ω⟫_ℝ) μ ≤ K) :
    1 - 2 * Real.exp (-s) ≤
      μ.real {ω | Matrix.spectralNorm
        (((n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (X i ω).ofLp (X i ω).ofLp) -
          ((n : ℝ)⁻¹ • ∑ i : Fin n, secondMomentMatrix μ (X i))) ≤
        48 * K ^ 2 * (Real.sqrt (((d : ℝ) * Real.log 81 + s) / n) +
          ((d : ℝ) * Real.log 81 + s) / n)} := by
  let D : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω ↦
    ((n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (X i ω).ofLp (X i ω).ofLp) -
      ((n : ℝ)⁻¹ • ∑ i : Fin n, secondMomentMatrix μ (X i))
  let B : ℝ := 48 * K ^ 2 *
    (Real.sqrt (((d : ℝ) * Real.log 81 + s) / n) + ((d : ℝ) * Real.log 81 + s) / n)
  let A : Set Ω := {ω | Matrix.spectralNorm (D ω) ≤ B}
  have hcompl : Aᶜ = {ω | B < Matrix.spectralNorm (D ω)} := by ext ω; simp [A]
  have htail : μ.real Aᶜ ≤ 2 * Real.exp (-s) := by
    rw [hcompl]; exact subgaussian_sampleSecondMoment_deviation_tail hn hd hK hs h_indep hX hdir
  have hunion : (1 : ℝ) ≤ μ.real A + μ.real Aᶜ := by
    have h := measureReal_union_le (μ := μ) A Aᶜ; rwa [Set.union_compl_self, probReal_univ] at h
  linarith

private lemma log_81_add_one_le_six : Real.log 81 + 1 ≤ 6 := by
  have hle128 : Real.log 81 ≤ Real.log ((2 : ℝ) ^ 7) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at hle128; norm_num at hle128; linarith [Real.log_two_lt_d9]

/-- **Uncentered sub-Gaussian sample second-moment spectral-norm tail bound** ($C = 288$):
$\mathbb{P}(\|n^{-1} \sum_i X_i X_i^\top\|_{\mathrm{op}} > 288 K^2 (1 + \sqrt{d/n} + d/n))
\le 2 e^{-d}$. -/
theorem subgaussian_sampleSecondMoment_spectralNorm_tail {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {K : ℝ} (hK : 0 ≤ K)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun X μ)
    (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hdir : ∀ i (u : EuclideanSpace ℝ (Fin d)), ‖u‖ = 1 →
      MemOrliczPsi 2 (fun ω ↦ ⟪u, X i ω⟫_ℝ) μ ∧ psiOrliczNorm 2 (fun ω ↦ ⟪u, X i ω⟫_ℝ) μ ≤ K) :
    μ.real {ω | 288 * K ^ 2 * (1 + Real.sqrt ((d : ℝ) / n) + (d : ℝ) / n) <
        Matrix.spectralNorm
          ((n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (X i ω).ofLp (X i ω).ofLp)} ≤
      2 * Real.exp (-(d : ℝ)) := by
  let Shat : Ω → Matrix (Fin d) (Fin d) ℝ :=
    fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (X i ω).ofLp (X i ω).ofLp
  let Sbar : Matrix (Fin d) (Fin d) ℝ := (n : ℝ)⁻¹ • ∑ i : Fin n, secondMomentMatrix μ (X i)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hSbar_le : Matrix.spectralNorm Sbar ≤ K ^ 2 := by
    rw [Matrix.spectralNorm_eq_l2OpNorm]; dsimp only [Sbar]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos)]
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, secondMomentMatrix μ (X i)‖
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖secondMomentMatrix μ (X i)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, K ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ l2_opNorm_secondMomentMatrix_le_sq hK (hX i) (hdir i))
            (inv_nonneg.mpr hn_pos.le)
      _ = K ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hn_pos.ne']
  have hdev := subgaussian_sampleSecondMoment_deviation_tail hn hd hK (Nat.cast_nonneg d)
    h_indep hX hdir
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _)).trans hdev
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have htri : Matrix.spectralNorm (Shat ω) ≤
      Matrix.spectralNorm (Shat ω - Sbar) + Matrix.spectralNorm Sbar := by
    simpa [sub_add_cancel] using Matrix.spectralNorm_add_le (Shat ω - Sbar) Sbar
  have hx_le : ((d : ℝ) * Real.log 81 + (d : ℝ)) / n ≤ 6 * ((d : ℝ) / n) := by
    rw [show (d : ℝ) * Real.log 81 + (d : ℝ) = (Real.log 81 + 1) * (d : ℝ) by ring,
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_right log_81_add_one_le_six (by positivity)
  have hsqrt_le : Real.sqrt (((d : ℝ) * Real.log 81 + (d : ℝ)) / n) ≤
      3 * Real.sqrt ((d : ℝ) / n) := by
    calc Real.sqrt (((d : ℝ) * Real.log 81 + (d : ℝ)) / n)
        ≤ Real.sqrt (6 * ((d : ℝ) / n)) := Real.sqrt_le_sqrt hx_le
      _ = Real.sqrt 6 * Real.sqrt ((d : ℝ) / n) := Real.sqrt_mul (by norm_num) _
      _ ≤ 3 * Real.sqrt ((d : ℝ) / n) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_le_sqrt (by norm_num)
  have h1 : 48 * K ^ 2 * (Real.sqrt (((d : ℝ) * Real.log 81 + (d : ℝ)) / n) +
      ((d : ℝ) * Real.log 81 + (d : ℝ)) / n) ≤
      48 * K ^ 2 * (3 * Real.sqrt ((d : ℝ) / n) + 6 * ((d : ℝ) / n)) :=
    mul_le_mul_of_nonneg_left (add_le_add hsqrt_le hx_le) (by positivity)
  have hdn : 0 ≤ (d : ℝ) / n := by positivity
  nlinarith [sq_nonneg K, Real.sqrt_nonneg ((d : ℝ) / n)]

/-- Universal-constant existential form of `subgaussian_sampleSecondMoment_spectralNorm_tail`. -/
theorem exists_subgaussian_sampleSecondMoment_spectralNorm_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {n d : ℕ}, 1 ≤ n → 1 ≤ d → ∀ {K : ℝ}, 0 ≤ K →
        ∀ {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)},
          iIndepFun X μ → (∀ i, AEStronglyMeasurable (X i) μ) →
          (∀ i (u : EuclideanSpace ℝ (Fin d)), ‖u‖ = 1 →
            MemOrliczPsi 2 (fun ω ↦ ⟪u, X i ω⟫_ℝ) μ ∧
              psiOrliczNorm 2 (fun ω ↦ ⟪u, X i ω⟫_ℝ) μ ≤ K) →
          μ.real {ω | C * K ^ 2 * (1 + Real.sqrt ((d : ℝ) / n) + (d : ℝ) / n) <
            Matrix.spectralNorm
              ((n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (X i ω).ofLp (X i ω).ofLp)} ≤
            2 * Real.exp (-(d : ℝ)) := by
  refine ⟨288, by norm_num, ?_⟩
  intro Ω _ μ _ n d hn hd K hK X h_indep hX hdir
  exact subgaussian_sampleSecondMoment_spectralNorm_tail hn hd hK h_indep hX hdir

/-- **Uniform empirical quadratic-form concentration** ($C = 288$): with probability at least
$1 - 2 e^{-d}$, $\sup_{\|v\|_2 = 1} n^{-1} \sum_i \langle v, X_i \rangle^2 \le
288 K^2 (1 + \sqrt{d/n} + d/n)$. -/
theorem subgaussian_sampleSecondMoment_quadForm_prob_ge {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {K : ℝ} (hK : 0 ≤ K)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun X μ)
    (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hdir : ∀ i (u : EuclideanSpace ℝ (Fin d)), ‖u‖ = 1 →
      MemOrliczPsi 2 (fun ω ↦ ⟪u, X i ω⟫_ℝ) μ ∧ psiOrliczNorm 2 (fun ω ↦ ⟪u, X i ω⟫_ℝ) μ ≤ K) :
    1 - 2 * Real.exp (-(d : ℝ)) ≤
      μ.real {ω | ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
        (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪v, X i ω⟫_ℝ ^ 2 ≤
          288 * K ^ 2 * (1 + Real.sqrt ((d : ℝ) / n) + (d : ℝ) / n)} := by
  let Shat : Ω → Matrix (Fin d) (Fin d) ℝ :=
    fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (X i ω).ofLp (X i ω).ofLp
  let B : ℝ := 288 * K ^ 2 * (1 + Real.sqrt ((d : ℝ) / n) + (d : ℝ) / n)
  let G : Set Ω := {ω | Matrix.spectralNorm (Shat ω) ≤ B}
  have hGc : Gᶜ = {ω | B < Matrix.spectralNorm (Shat ω)} := by ext ω; simp [G]
  have htail : μ.real Gᶜ ≤ 2 * Real.exp (-(d : ℝ)) := by
    rw [hGc]; exact subgaussian_sampleSecondMoment_spectralNorm_tail hn hd hK h_indep hX hdir
  have hunion : (1 : ℝ) ≤ μ.real G + μ.real Gᶜ := by
    have h := measureReal_union_le (μ := μ) G Gᶜ; rwa [Set.union_compl_self, probReal_univ] at h
  have hG_prob : 1 - 2 * Real.exp (-(d : ℝ)) ≤ μ.real G := by linarith
  refine hG_prob.trans (measureReal_mono
    (fun ω (hω : Matrix.spectralNorm (Shat ω) ≤ B) v hv ↦ ?_) (measure_ne_top μ _))
  exact (sum_inner_sq_le_spectralNorm_sampleSecondMoment X ω v).trans
    (by rw [hv, one_pow, mul_one]; exact hω)

/-- Existential universal-constant form of `subgaussian_sampleSecondMoment_quadForm_prob_ge`. -/
theorem exists_subgaussian_sampleSecondMoment_quadForm_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {n d : ℕ}, 1 ≤ n → 1 ≤ d → ∀ {K : ℝ}, 0 ≤ K →
        ∀ {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)},
          iIndepFun X μ → (∀ i, AEStronglyMeasurable (X i) μ) →
          (∀ i (u : EuclideanSpace ℝ (Fin d)), ‖u‖ = 1 →
            MemOrliczPsi 2 (fun ω ↦ ⟪u, X i ω⟫_ℝ) μ ∧
              psiOrliczNorm 2 (fun ω ↦ ⟪u, X i ω⟫_ℝ) μ ≤ K) →
          1 - 2 * Real.exp (-(d : ℝ)) ≤
            μ.real {ω | ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
              (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪v, X i ω⟫_ℝ ^ 2 ≤
                C * K ^ 2 * (1 + Real.sqrt ((d : ℝ) / n) + (d : ℝ) / n)} := by
  refine ⟨288, by norm_num, ?_⟩
  intro Ω _ μ _ n d hn hd K hK X h_indep hX hdir
  exact subgaussian_sampleSecondMoment_quadForm_prob_ge hn hd hK h_indep hX hdir

end SampleCovarianceConcentration

/-! ### 4. Constructive Rademacher witness and quadratic-scaling sharpness -/

section Witnesses

private lemma memOrliczPsi_two_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ} (hB : 0 ≤ B) {Z : Ω → ℝ} (hZ : ∀ᵐ ω ∂μ, |Z ω| ≤ B) :
    MemOrliczPsi 2 Z μ ∧ psiOrliczNorm 2 Z μ ≤ B / Real.sqrt (Real.log 2) := by
  have hc_mem : MemOrliczPsi 2 (fun _ : Ω ↦ B) μ := by
    rw [memOrliczPsi_iff, eOrliczPsiNorm_const zero_lt_two B μ]; exact ENNReal.ofReal_ne_top
  have hle_ext : eOrliczPsiNorm 2 Z μ ≤ eOrliczPsiNorm 2 (fun _ : Ω ↦ B) μ :=
    eOrliczPsiNorm_mono_ae zero_lt_two (hZ.mono fun _ hω ↦ hω.trans (le_abs_self B))
  refine ⟨memOrliczPsi_iff.mpr (ne_top_of_le_ne_top (memOrliczPsi_iff.mp hc_mem) hle_ext), ?_⟩
  calc psiOrliczNorm 2 Z μ
      ≤ psiOrliczNorm 2 (fun _ : Ω ↦ B) μ :=
        psiOrliczNorm_mono_ae zero_lt_two hc_mem (hZ.mono fun _ hω ↦ hω.trans (le_abs_self B))
    _ = |B| / (Real.log 2) ^ (1 / (2 : ℝ)) := psiOrliczNorm_const zero_lt_two B μ
    _ = B / Real.sqrt (Real.log 2) := by rw [abs_of_nonneg hB, Real.sqrt_eq_rpow]

private def unifBoolProd : Measure (Bool × Bool) :=
  (1 / 4 : ℝ≥0∞) • (Measure.dirac (true, true) + Measure.dirac (true, false) +
    Measure.dirac (false, true) + Measure.dirac (false, false))

private lemma isProbabilityMeasure_unifBoolProd : IsProbabilityMeasure unifBoolProd := ⟨by
  simp only [unifBoolProd, smul_apply, add_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
  norm_num [show (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 by norm_num, ENNReal.inv_mul_cancel]⟩

private lemma unifBoolProd_real_singleton (ω : Bool × Bool) :
    unifBoolProd.real {ω} = 1 / 4 := by
  rcases ω with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂ <;> simp [Measure.real, unifBoolProd, smul_apply, add_apply]

private lemma integral_unifBoolProd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool × Bool → E) :
    ∫ ω, f ω ∂unifBoolProd =
      (1 / 4 : ℝ) • (f (true, true) + f (true, false) + f (false, true) + f (false, false)) := by
  have : IsProbabilityMeasure unifBoolProd := isProbabilityMeasure_unifBoolProd
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, unifBoolProd_real_singleton, smul_add]; abel

/-- **Isotropic two-dimensional Rademacher vector witness**: on `Bool × Bool` with uniform
measure, $X(\omega_1, \omega_2) = (\pm 1, \pm 1)$ is non-constant, centered, satisfies
$\|\langle u, X \rangle\|_{\psi_2} \le K = \sqrt{2 / \log 2}$, and has identity second-moment
matrix with $\|\mathbb{E}[X X^\top]\|_{\mathrm{op}} = 1 \le (\log 2)\,K^2$. -/
private theorem rademacher_fin_two_secondMomentMatrix_witness :
    ∃ (μ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure μ)
      (X : Bool × Bool → EuclideanSpace ℝ (Fin 2)),
      let K : ℝ := Real.sqrt 2 / Real.sqrt (Real.log 2)
      X (true, true) ≠ X (false, true) ∧ ∫ ω, X ω ∂μ = 0 ∧
      (∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 →
        MemOrliczPsi 2 (fun ω ↦ ⟪u, X ω⟫_ℝ) μ ∧ psiOrliczNorm 2 (fun ω ↦ ⟪u, X ω⟫_ℝ) μ ≤ K) ∧
      secondMomentMatrix μ X = (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      Matrix.spectralNorm (secondMomentMatrix μ X) = 1 ∧
      Matrix.spectralNorm (secondMomentMatrix μ X) ≤ Real.log 2 * K ^ 2 := by
  have : IsProbabilityMeasure unifBoolProd := isProbabilityMeasure_unifBoolProd
  let r : Bool → ℝ := fun b ↦ if b then 1 else -1
  let X : Bool × Bool → EuclideanSpace ℝ (Fin 2) := fun ω ↦ WithLp.toLp 2 ![r ω.1, r ω.2]
  have hX_ne : X (true, true) ≠ X (false, true) := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [X, r] at h0
  have hX_mean : ∫ ω, X ω ∂unifBoolProd = 0 := by
    rw [integral_unifBoolProd]; ext j; fin_cases j <;> norm_num [X, r]
  have hX_norm : ∀ ω : Bool × Bool, ‖X ω‖ = Real.sqrt 2 := fun ⟨b₁, b₂⟩ ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _)]; congr 1
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; cases b₁ <;> cases b₂ <;> norm_num [X, r]
  have hdir : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 →
      MemOrliczPsi 2 (fun ω ↦ ⟪u, X ω⟫_ℝ) unifBoolProd ∧
        psiOrliczNorm 2 (fun ω ↦ ⟪u, X ω⟫_ℝ) unifBoolProd ≤
          Real.sqrt 2 / Real.sqrt (Real.log 2) :=
    fun u hu ↦ memOrliczPsi_two_of_ae_abs_le (Real.sqrt_nonneg 2) (ae_of_all _ fun ω ↦ by
      calc |⟪u, X ω⟫_ℝ| ≤ ‖u‖ * ‖X ω‖ := abs_real_inner_le_norm u (X ω)
        _ = Real.sqrt 2 := by rw [hu, hX_norm ω, one_mul])
  have hSM : secondMomentMatrix unifBoolProd X = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; rw [secondMomentMatrix_apply, integral_unifBoolProd]
    fin_cases i <;> fin_cases j <;> norm_num [X, r]
  have hspec1 : Matrix.spectralNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    apply le_antisymm
    · rw [Matrix.spectralNorm_eq_l2OpNorm]; exact Matrix.l2_opNorm_one_le
    · let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
      have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
      have hle := Matrix.norm_toEuclideanLin_le_spectralNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) e₀
      have hid : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin e₀ = e₀ := by
        ext j; fin_cases j <;> simp [e₀, Matrix.toEuclideanLin]
      rwa [hid, he₀, mul_one] at hle
  have hK_le := (spectralNorm_secondMomentMatrix_le_log_two_mul_sq
    (by positivity : 0 ≤ Real.sqrt 2 / Real.sqrt (Real.log 2))
    (Measurable.of_discrete (f := X)).aestronglyMeasurable hdir).2
  exact ⟨unifBoolProd, inferInstance, X, hX_ne, hX_mean, hdir, hSM, hSM ▸ hspec1, hK_le⟩

/-- **Quadratic-scaling sharpness for sample second-moment deviations**: for every $d \ge 1$
and $B \ge 0$, there exist a four-point probability space $(\Omega, \mu)$, $K > 0$, and an
independent centered $K$-sub-Gaussian sample $X : \mathrm{Fin}\ 1 \to \Omega \to \mathbb{R}^d$
with $\|\hat{\Sigma}(\omega) - \bar{\Sigma}\|_{\mathrm{op}} \ge (\frac{1}{2} \log 2) K^2 > B$
for every $\omega \in \Omega$, giving tail probability $1$. -/
theorem exists_sharpness_subgaussian_sampleSecondMoment_deviation {d : ℕ} (hd : 1 ≤ d)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Fintype Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (K : ℝ) (X : Fin 1 → Ω → EuclideanSpace ℝ (Fin d)),
      0 < K ∧ iIndepFun X μ ∧ (∀ i, AEStronglyMeasurable (X i) μ) ∧
      (∀ i, ∫ ω, X i ω ∂μ = 0) ∧
      (∀ i (u : EuclideanSpace ℝ (Fin d)), ‖u‖ = 1 →
        MemOrliczPsi 2 (fun ω ↦ ⟪u, X i ω⟫_ℝ) μ ∧
          psiOrliczNorm 2 (fun ω ↦ ⟪u, X i ω⟫_ℝ) μ ≤ K) ∧
      B < (Real.log 2 / 2) * K ^ 2 ∧
      (∀ ω : Ω, (Real.log 2 / 2) * K ^ 2 ≤
        Matrix.spectralNorm
          (((1 : ℝ)⁻¹ • ∑ i : Fin 1, Matrix.vecMulVec (X i ω).ofLp (X i ω).ofLp) -
            ((1 : ℝ)⁻¹ • ∑ i : Fin 1, secondMomentMatrix μ (X i)))) ∧
      μ.real {ω | B < Matrix.spectralNorm
        (((1 : ℝ)⁻¹ • ∑ i : Fin 1, Matrix.vecMulVec (X i ω).ofLp (X i ω).ofLp) -
          ((1 : ℝ)⁻¹ • ∑ i : Fin 1, secondMomentMatrix μ (X i)))} = 1 := by
  have : IsProbabilityMeasure unifBoolProd := isProbabilityMeasure_unifBoolProd
  set M : ℝ := Real.sqrt (2 * B + 2)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by linarith)
  have hM_sq : M ^ 2 = 2 * B + 2 := Real.sq_sqrt (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℝ := M / Real.sqrt (Real.log 2)
  have hK_pos : 0 < K := div_pos hM_pos (Real.sqrt_pos.mpr hlog2)
  have hK_sq : (Real.log 2 / 2) * K ^ 2 = M ^ 2 / 2 := by
    dsimp only [K]; rw [div_pow, Real.sq_sqrt hlog2.le]; field_simp [hlog2.ne']
  let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₀_i₀ : e₀ i₀ = 1 := by simp [e₀, EuclideanSpace.single]
  let c : Bool × Bool → ℝ := fun ω ↦ if ω.1 then (if ω.2 then M else -M) else 0
  let X : Fin 1 → Bool × Bool → EuclideanSpace ℝ (Fin d) := fun _ ω ↦ c ω • e₀
  have hX_meas : ∀ i : Fin 1, AEStronglyMeasurable (X i) unifBoolProd := fun i ↦
    (Measurable.of_discrete (f := X i)).aestronglyMeasurable
  have hX_mean : ∀ i : Fin 1, ∫ ω, X i ω ∂unifBoolProd = 0 := fun _ ↦ by
    rw [integral_unifBoolProd]; simp [X, c]
  have hdir : ∀ i (u : EuclideanSpace ℝ (Fin d)), ‖u‖ = 1 →
      MemOrliczPsi 2 (fun ω ↦ ⟪u, X i ω⟫_ℝ) unifBoolProd ∧
        psiOrliczNorm 2 (fun ω ↦ ⟪u, X i ω⟫_ℝ) unifBoolProd ≤ K := fun _ u hu ↦ by
    refine memOrliczPsi_two_of_ae_abs_le hM_pos.le (ae_of_all _ fun ⟨b₁, b₂⟩ ↦ ?_)
    calc |⟪u, X 0 (b₁, b₂)⟫_ℝ| ≤ ‖u‖ * ‖c (b₁, b₂) • e₀‖ := abs_real_inner_le_norm u _
      _ = |c (b₁, b₂)| := by rw [hu, one_mul, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
      _ ≤ M := by
          cases b₁ <;> cases b₂ <;> simp only [c, Bool.false_eq_true, ↓reduceIte, abs_zero, abs_neg,
            abs_of_pos hM_pos, le_refl, hM_pos.le]
  have hSbar00 : secondMomentMatrix unifBoolProd (X 0) i₀ i₀ = M ^ 2 / 2 := by
    rw [secondMomentMatrix_apply, integral_unifBoolProd]
    simp only [X, PiLp.smul_apply, he₀_i₀, smul_eq_mul, mul_one, c, Bool.false_eq_true,
      ↓reduceIte]; ring
  let D : Bool × Bool → Matrix (Fin d) (Fin d) ℝ := fun ω ↦
    ((1 : ℝ)⁻¹ • ∑ i : Fin 1, Matrix.vecMulVec (X i ω).ofLp (X i ω).ofLp) -
      ((1 : ℝ)⁻¹ • ∑ i : Fin 1, secondMomentMatrix unifBoolProd (X i))
  have hdev_ge : ∀ ω : Bool × Bool, (Real.log 2 / 2) * K ^ 2 ≤ Matrix.spectralNorm (D ω) :=
    fun ⟨b₁, b₂⟩ ↦ by
      rw [hK_sq, Matrix.spectralNorm_eq_l2OpNorm]
      refine (le_of_eq ?_).trans (Matrix.norm_apply_le_l2_opNorm (D (b₁, b₂)) i₀ i₀)
      rw [Real.norm_eq_abs]; dsimp only [D]
      rw [Matrix.sub_apply, Fin.sum_univ_one, Fin.sum_univ_one, inv_one, one_smul, one_smul,
        hSbar00, Matrix.vecMulVec_apply,
        show (X 0 (b₁, b₂)).ofLp i₀ = c (b₁, b₂) by
          change c (b₁, b₂) * e₀ i₀ = c (b₁, b₂); rw [he₀_i₀, mul_one]]
      cases b₁ <;> cases b₂ <;> dsimp only [c] <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [show 0 * 0 - M ^ 2 / 2 = -(M ^ 2 / 2) by ring, abs_neg, abs_of_pos (by positivity)]
      · rw [show 0 * 0 - M ^ 2 / 2 = -(M ^ 2 / 2) by ring, abs_neg, abs_of_pos (by positivity)]
      · rw [show (-M) * (-M) - M ^ 2 / 2 = M ^ 2 / 2 by ring, abs_of_pos (by positivity)]
      · rw [show M * M - M ^ 2 / 2 = M ^ 2 / 2 by ring, abs_of_pos (by positivity)]
  have hB_lt : B < (Real.log 2 / 2) * K ^ 2 := by rw [hK_sq, hM_sq]; linarith
  have hprob1 : unifBoolProd.real {ω | B < Matrix.spectralNorm (D ω)} = 1 := by
    have huniv : {ω : Bool × Bool | B < Matrix.spectralNorm (D ω)} = Set.univ :=
      Set.eq_univ_of_forall fun ω ↦ hB_lt.trans_le (hdev_ge ω)
    rw [huniv, probReal_univ]
  exact ⟨Bool × Bool, inferInstance, inferInstance, unifBoolProd, inferInstance, K, X, hK_pos,
    iIndepFun.of_subsingleton, hX_meas, hX_mean, hdir, hB_lt, hdev_ge, hprob1⟩

end Witnesses

end ProbabilityTheory

end
