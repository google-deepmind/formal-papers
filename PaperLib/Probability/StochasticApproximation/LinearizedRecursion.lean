module

public import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
public import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
public import PaperLib.Probability.StochasticApproximation.FabianArray
public import PaperLib.Probability.StochasticApproximation.LinearizedStability

import Mathlib.Analysis.Normed.Lp.Matrix

/-!
# Uniform $L^2$ Bounds and Linearized Fabian Perturbation CLT

This module establishes the uniform $L^2$ second-moment bound for the diagonal Fabian recursion
`ProbabilityTheory.fabianDiagIter` and deduces Fabian's central limit theorem for perturbed
linearized multivariate stochastic approximation recursions with almost-surely vanishing matrix,
noise-loading, and drift perturbations (`0 < α ≤ 1`, `μ i > 0`).

## Main declarations

* `ProbabilityTheory.integral_norm_sq_fabianDiagIter_le`: uniform $L^2$ second-moment bound for
  `ProbabilityTheory.fabianDiagIter` independent of the starting horizon `N` and step `k`.
* `ProbabilityTheory.fabian_linearized_tendstoInDistribution`: Fabian's central limit theorem for
  perturbed diagonal stochastic approximation recursions converging in distribution to
  `multivariateGaussian (WithLp.toLp 2 fun i ↦ (μ i)⁻¹ * T₀ i)`
  `(cauchyWeightedMatrix (Φ₀ * SigmaV * Φ₀ᵀ) μ)`.

## References

* Shiru Li, Yong Xia, Zi Xu, *Simultaneous perturbation stochastic approximation: towards
  one-measurement per iteration*, arXiv:2203.03075 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Matrix MeasureTheory Set Topology
open scoped NNReal ENNReal Matrix MeasureTheory ProbabilityTheory InnerProductSpace

namespace ProbabilityTheory

section LinearizedFabianCLT

private lemma norm_toLp_mulVec_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 ≤ δ) (hA : ∀ r c, |A r c| ≤ δ) :
    ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ (n : ℝ) * δ * ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
  have hcoord : ∀ r : Fin n, (∑ c : Fin n, A r c * v.ofLp c) ^ 2 ≤ (n : ℝ) * δ ^ 2 * ‖v‖ ^ 2 :=
    fun r ↦ by
      have habs : |∑ c : Fin n, A r c * v.ofLp c| ≤ δ * ∑ c : Fin n, ‖v.ofLp c‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (by
          simp_rw [abs_mul, Real.norm_eq_abs]; exact (Finset.sum_le_sum fun c _ ↦
            mul_le_mul_of_nonneg_right (hA r c) (norm_nonneg (v.ofLp c))).trans_eq
            (Finset.mul_sum _ _ _).symm)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n ↦ (1 : ℝ))
        (fun c ↦ ‖v.ofLp c‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hcs
      rw [EuclideanSpace.norm_sq_eq, ← sq_abs (∑ c : Fin n, A r c * v.ofLp c)]
      calc |∑ c : Fin n, A r c * v.ofLp c| ^ 2
          ≤ (δ * ∑ c : Fin n, ‖v.ofLp c‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ ≤ δ ^ 2 * ((n : ℝ) * ∑ c : Fin n, ‖v.ofLp c‖ ^ 2) := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg δ)
        _ = (n : ℝ) * δ ^ 2 * ∑ c : Fin n, ‖v.ofLp c‖ ^ 2 := by ring
  exact (Finset.sum_le_sum fun r _ ↦ hcoord r).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

private lemma norm_diagShrink_le {n : ℕ} {h μ_min : ℝ} {μ : Fin n → ℝ}
    (h_nonneg : ∀ i, 0 ≤ 1 - h * μ i) (h_le : ∀ i, 1 - h * μ i ≤ 1 - h * μ_min)
    (h_min_nn : 0 ≤ 1 - h * μ_min) (w : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (fun i ↦ (1 - h * μ i) * w.ofLp i)‖ ≤ (1 - h * μ_min) * ‖w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg h_min_nn (norm_nonneg _)),
    EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h_nonneg i) (h_le i) 2) (sq_nonneg _)

private lemma add_sq_le_one_add_mul_sq {u v r : ℝ} (hr : 0 < r) :
    (u + v) ^ 2 ≤ (1 + r) * u ^ 2 + (1 + r⁻¹) * v ^ 2 := by
  have hsq : 0 ≤ (√r * u - (√r)⁻¹ * v) ^ 2 := sq_nonneg _
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hr.le, inv_pow, Real.sq_sqrt hr.le] at hsq
  have h2 : 2 * (√r * u) * ((√r)⁻¹ * v) = 2 * u * v := by
    calc 2 * (√r * u) * ((√r)⁻¹ * v) = 2 * (√r * (√r)⁻¹) * u * v := by ring
      _ = 2 * u * v := by rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hr).ne', mul_one]
  linarith

private lemma one_add_mul_one_sub_three_sq_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    (1 + x) * (1 - 3 * x) ^ 2 ≤ 1 - 3 * x := by
  have hpos : 0 ≤ x * (2 - 3 * x - 9 * x ^ 2) := mul_nonneg hx0 (by nlinarith); linarith

private lemma stronglyMeasurable_fabianDiagIter_filtration
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}
    (μ : Fin n → ℝ) (α : ℝ) (Φ₀ : Matrix (Fin n) (Fin n) ℝ) (T₀ : EuclideanSpace ℝ (Fin n))
    {V : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hV : ∀ k, StronglyMeasurable[ℱ (k + 1)] (V k))
    (N k : ℕ) :
    StronglyMeasurable[ℱ k] (fabianDiagIter μ α Φ₀ T₀ V N k) := by
  induction k with
  | zero =>
    rw [show fabianDiagIter μ α Φ₀ T₀ V N 0 = 0 from
      funext (fabianDiagIter_zero μ α Φ₀ T₀ V N)]
    exact stronglyMeasurable_zero
  | succ k ih =>
    rcases lt_or_ge k N with hlt | hle
    · rw [show fabianDiagIter μ α Φ₀ T₀ V N (k + 1) = 0 from
        funext (fabianDiagIter_of_le μ α Φ₀ T₀ V hlt)]
      exact stronglyMeasurable_zero
    · have heq : fabianDiagIter μ α Φ₀ T₀ V N (k + 1) = fun ω ↦ WithLp.toLp 2 fun i ↦
          (1 - (k : ℝ) ^ (-α) * μ i) * fabianDiagIter μ α Φ₀ T₀ V N k ω i +
            (k : ℝ) ^ (-α / 2) * (Φ₀ *ᵥ (V k ω).ofLp) i + (k : ℝ) ^ (-α) * T₀ i :=
        funext fun ω ↦ by ext i; exact fabianDiagIter_succ_of_le μ α Φ₀ T₀ V hle ω i
      rw [heq]
      have hZ_prev : StronglyMeasurable[ℱ (k + 1)] (fabianDiagIter μ α Φ₀ T₀ V N k) :=
        ih.mono (ℱ.mono (Nat.le_succ k))
      have hcoord : ∀ i : Fin n, StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ (1 - (k : ℝ) ^ (-α) * μ i) * fabianDiagIter μ α Φ₀ T₀ V N k ω i +
            (k : ℝ) ^ (-α / 2) * (Φ₀ *ᵥ (V k ω).ofLp) i + (k : ℝ) ^ (-α) * T₀ i) := fun i ↦ by
        have h1 : StronglyMeasurable[ℱ (k + 1)]
            (fun ω ↦ (1 - (k : ℝ) ^ (-α) * μ i) * fabianDiagIter μ α Φ₀ T₀ V N k ω i) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable hZ_prev).const_mul _
        have h2 : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ (Φ₀ *ᵥ (V k ω).ofLp) i) := by
          simp only [Matrix.mulVec, dotProduct]
          exact Finset.stronglyMeasurable_fun_sum Finset.univ fun l _ ↦
            ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp_stronglyMeasurable
              (hV k)).const_mul _
        exact (h1.add (h2.const_mul _)).add stronglyMeasurable_const
      rw [@stronglyMeasurable_iff_measurable _ _ _ (ℱ (k + 1))]
      exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
        ((@measurable_pi_iff _ _ _ (ℱ (k + 1)) _).mpr fun i ↦ (hcoord i).measurable)

/-- **Uniform $L^2$ second-moment bound for `ProbabilityTheory.fabianDiagIter`**:
if `0 < α`, `μ i > 0` for all `i`, and the martingale difference noise `V` has uniformly
bounded second moments `∫ ω, ‖V k ω‖ ^ 2 ∂P ≤ C_V`, then for every starting horizon `N ≥ 1`
satisfying `(N : ℝ) ^ (-α) * sup_i μ i ≤ 1` and `(inf_i μ i / 4) * (N : ℝ) ^ (-α) ≤ 1 / 4`, the
iterates `Z k = fabianDiagIter μ α Φ₀ T₀ V N k` are square-integrable and satisfy
`∫ ω, ‖Z k ω‖ ^ 2 ∂P ≤ C_Z` for all `k ≥ N`, with a finite constant `C_Z` independent of
`N` and `k`. -/
theorem integral_norm_sq_fabianDiagIter_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} [NeZero n] {α : ℝ} (hα_pos : 0 < α)
    {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i)
    (Φ₀ : Matrix (Fin n) (Fin n) ℝ) (T₀ : EuclideanSpace ℝ (Fin n))
    {V : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hV_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (V k))
    (hV_L2 : ∀ k, MemLp (V k) 2 P) (hV_cond : ∀ k, P[V k | ℱ k] =ᵐ[P] 0)
    {C_V : ℝ} (hC_V_nn : 0 ≤ C_V) (hV_bdd : ∀ k, ∫ ω, ‖V k ω‖ ^ 2 ∂P ≤ C_V)
    {N : ℕ} (h1N : 1 ≤ N)
    (hN_step : (N : ℝ) ^ (-α) * (Finset.univ.sup' Finset.univ_nonempty μ) ≤ 1 ∧
      ((Finset.univ.inf' Finset.univ_nonempty μ) / 4) * (N : ℝ) ^ (-α) ≤ 1 / 4) :
    let c : ℝ := (Finset.univ.inf' Finset.univ_nonempty μ) / 4
    let Φ_max : ℝ := Finset.univ.sup' (Finset.univ_nonempty (α := Fin n × Fin n))
      (fun p ↦ |Φ₀ p.1 p.2|)
    let C_Z : ℝ := ((1 + c⁻¹) * ‖T₀‖ ^ 2 + (n : ℝ) ^ 2 * Φ_max ^ 2 * C_V) / (3 * c)
    (∀ k ≥ N, MemLp (fabianDiagIter μ α Φ₀ T₀ V N k) 2 P) ∧
      (∀ k ≥ N, ∫ ω, ‖fabianDiagIter μ α Φ₀ T₀ V N k ω‖ ^ 2 ∂P ≤ C_Z) := by
  intro c Φ_max C_Z
  let μ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty μ
  let μ_max : ℝ := Finset.univ.sup' Finset.univ_nonempty μ
  have hμ_min_le : ∀ i, μ_min ≤ μ i := fun i ↦ Finset.inf'_le μ (Finset.mem_univ i)
  have hμ_le_max : ∀ i, μ i ≤ μ_max := fun i ↦ Finset.le_sup' μ (Finset.mem_univ i)
  have hμ_max_pos : 0 < μ_max :=
    lt_of_lt_of_le (hμ ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) (hμ_le_max _)
  have hc_pos : 0 < c :=
    div_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hμ i) (by norm_num)
  have hΦ_nn : 0 ≤ Φ_max :=
    le_trans (abs_nonneg _) (Finset.le_sup' (fun p : Fin n × Fin n ↦ |Φ₀ p.1 p.2|)
      (Finset.mem_univ (⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩,
        ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩)))
  have hC_Z_nn : 0 ≤ C_Z := by dsimp only [C_Z]; positivity
  let Z := fabianDiagIter μ α Φ₀ T₀ V N
  have hZ_meas : ∀ k, StronglyMeasurable[ℱ k] (Z k) :=
    stronglyMeasurable_fabianDiagIter_filtration μ α Φ₀ T₀ hV_meas N
  have hstep : ∀ k ≥ N, MemLp (Z k) 2 P → ∫ ω, ‖Z k ω‖ ^ 2 ∂P ≤ C_Z →
      MemLp (Z (k + 1)) 2 P ∧ ∫ ω, ‖Z (k + 1) ω‖ ^ 2 ∂P ≤ C_Z := by
    intro k hk hZk_L2 hZk_int
    have hk_pos : (0 : ℝ) < (k : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (h1N.trans hk))
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one h1N)
    have hrpow_le : (k : ℝ) ^ (-α) ≤ (N : ℝ) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hN_pos (Nat.cast_le.mpr hk) (neg_nonpos.mpr hα_pos.le)
    let hk_pow : ℝ := (k : ℝ) ^ (-α)
    have hkp_pos : 0 < hk_pow := Real.rpow_pos_of_pos hk_pos _
    have hkp_le1 : hk_pow ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (h1N.trans hk)) (by linarith)
    have hstep_max : hk_pow * μ_max ≤ 1 :=
      (mul_le_mul_of_nonneg_right hrpow_le hμ_max_pos.le).trans hN_step.1
    have hc_hk : c * hk_pow ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left hrpow_le hc_pos.le).trans hN_step.2
    let X_k : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
      WithLp.toLp 2 (fun i ↦ (1 - hk_pow * μ i) * (Z k ω).ofLp i) + hk_pow • T₀
    let L_Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (Matrix.toLpLin 2 2 Φ₀).toContinuousLinearMap
    let Y_k : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ (k : ℝ) ^ (-α / 2) • L_Φ (V k ω)
    have hZ_split : ∀ ω, Z (k + 1) ω = X_k ω + Y_k ω := fun ω ↦ by
      ext i
      rw [fabianDiagIter_succ_of_le μ α Φ₀ T₀ V hk ω i, PiLp.add_apply]
      dsimp only [X_k, Y_k, L_Φ]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLpLin_apply]
      ring
    have hX_meas : StronglyMeasurable[ℱ k] X_k :=
      (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_const.mul
        ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)))).comp_stronglyMeasurable
        (hZ_meas k)).add stronglyMeasurable_const
    have hX_bound : ∀ ω, ‖X_k ω‖ ≤ (1 - 3 * c * hk_pow) * ‖Z k ω‖ + hk_pow * ‖T₀‖ := fun ω ↦ by
      have h0_le : hk_pow * μ ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ ≤ 1 :=
        (mul_le_mul_of_nonneg_left (hμ_le_max _) hkp_pos.le).trans hstep_max
      have hD_le := norm_diagShrink_le (fun i ↦ sub_nonneg.mpr
          ((mul_le_mul_of_nonneg_left (hμ_le_max i) hkp_pos.le).trans hstep_max))
        (fun i ↦ sub_le_sub_left (mul_le_mul_of_nonneg_left (hμ_min_le i) hkp_pos.le) 1)
        (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left
          (hμ_min_le ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) hkp_pos.le).trans h0_le)) (Z k ω)
      have h1_le : 1 - hk_pow * μ_min ≤ 1 - 3 * c * hk_pow := by
        have hμ_eq : μ_min = 4 * c := by dsimp only [c]; ring
        rw [hμ_eq]; linarith [mul_nonneg hc_pos.le hkp_pos.le]
      calc ‖X_k ω‖ ≤ ‖WithLp.toLp 2 (fun i ↦ (1 - hk_pow * μ i) * (Z k ω).ofLp i)‖ +
            ‖hk_pow • T₀‖ := norm_add_le _ _
        _ ≤ (1 - hk_pow * μ_min) * ‖Z k ω‖ + hk_pow * ‖T₀‖ := by
            rw [norm_smul, Real.norm_of_nonneg hkp_pos.le]; exact add_le_add hD_le le_rfl
        _ ≤ (1 - 3 * c * hk_pow) * ‖Z k ω‖ + hk_pow * ‖T₀‖ :=
            add_le_add (mul_le_mul_of_nonneg_right h1_le (norm_nonneg _)) le_rfl
    have hX_L2 : MemLp X_k 2 P := by
      refine MemLp.of_le (hZk_L2.norm.add (memLp_const ‖T₀‖))
        ((hX_meas.mono (ℱ.le k)).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
      change ‖X_k ω‖ ≤ ‖‖Z k ω‖ + ‖T₀‖‖
      rw [Real.norm_of_nonneg (by positivity)]
      exact (hX_bound ω).trans (add_le_add
        (mul_le_of_le_one_left (norm_nonneg _) (by linarith [mul_nonneg hc_pos.le hkp_pos.le]))
        (mul_le_of_le_one_left (norm_nonneg _) hkp_le1))
    have hY_meas : StronglyMeasurable[ℱ (k + 1)] Y_k :=
      (L_Φ.continuous.comp_stronglyMeasurable (hV_meas k)).const_smul ((k : ℝ) ^ (-α / 2))
    have hY_bound : ∀ ω, ‖Y_k ω‖ ≤ ((n : ℝ) * Φ_max * (k : ℝ) ^ (-α / 2)) * ‖V k ω‖ := fun ω ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _)]
      have hL : ‖L_Φ (V k ω)‖ ≤ (n : ℝ) * Φ_max * ‖V k ω‖ := by
        rw [show L_Φ (V k ω) = WithLp.toLp 2 (Φ₀ *ᵥ (V k ω).ofLp) from
          Matrix.toLpLin_apply 2 2 Φ₀ (V k ω)]
        exact norm_toLp_mulVec_le Φ₀ (V k ω) hΦ_nn fun r c' ↦
          Finset.le_sup' (fun p : Fin n × Fin n ↦ |Φ₀ p.1 p.2|) (Finset.mem_univ (r, c'))
      exact (mul_le_mul_of_nonneg_left hL (Real.rpow_nonneg hk_pos.le _)).trans_eq (by ring)
    have hY_L2 : MemLp Y_k 2 P :=
      (hV_L2 k).of_le_mul ((hY_meas.mono (ℱ.le (k + 1))).aestronglyMeasurable)
        (ae_of_all _ hY_bound)
    refine ⟨(hX_L2.add hY_L2).ae_eq (ae_of_all _ fun ω ↦ (hZ_split ω).symm), ?_⟩
    have hd_step : IsMartingaleDifference (fun j ω ↦ if j = k then Y_k ω else 0) ℱ P := by
      rw [isMartingaleDifference_iff]; refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
      · by_cases hj : j = k
        · subst hj; simpa only [↓reduceIte] using hY_meas
        · simp only [hj, ↓reduceIte]; exact stronglyMeasurable_zero
      · by_cases hj : j = k
        · subst hj; simpa only [↓reduceIte] using hY_L2.integrable one_le_two
        · simp only [hj, ↓reduceIte]; exact integrable_zero Ω (EuclideanSpace ℝ (Fin n)) P
      · by_cases hj : j = k
        · subst hj; simp only [↓reduceIte]
          have hsmul : P[fun ω ↦ (j : ℝ) ^ (-α / 2) • L_Φ (V j ω) | ℱ j] =ᵐ[P]
              fun ω ↦ (j : ℝ) ^ (-α / 2) • P[fun ω' ↦ L_Φ (V j ω') | ℱ j] ω :=
            condExp_smul ((j : ℝ) ^ (-α / 2)) (fun ω ↦ L_Φ (V j ω)) (ℱ j)
          have hlin : P[fun ω' ↦ L_Φ (V j ω') | ℱ j] =ᵐ[P] fun ω ↦ L_Φ (P[V j | ℱ j] ω) :=
            (L_Φ.comp_condExp_comm ((hV_L2 j).integrable one_le_two)).symm
          filter_upwards [hsmul, hlin, hV_cond j] with ω hs hl hv
          rw [Pi.zero_apply, hs, hl, hv, Pi.zero_apply, map_zero, smul_zero]
        · rw [show (fun ω ↦ if j = k then Y_k ω else (0 : EuclideanSpace ℝ (Fin n))) = 0 from
            funext fun _ ↦ by split_ifs; rfl, condExp_zero]
    have hcross : ∫ ω, ⟪X_k ω, Y_k ω⟫_ℝ ∂P = 0 := by
      have hL2_step : MemLp (fun ω ↦ if k = k then Y_k ω else 0) 2 P := by simpa using hY_L2
      simpa using hd_step.integral_inner_left_eq_zero hX_meas hX_L2 hL2_step
    have hX_sq_int : Integrable (fun ω ↦ ‖X_k ω‖ ^ 2) P := hX_L2.norm.integrable_sq
    have hY_sq_int : Integrable (fun ω ↦ ‖Y_k ω‖ ^ 2) P := hY_L2.norm.integrable_sq
    have hin_int : Integrable (fun ω ↦ ⟪X_k ω, Y_k ω⟫_ℝ) P := (hX_sq_int.add hY_sq_int).mono'
      ((hX_meas.mono (ℱ.le k)).aestronglyMeasurable.inner
        (hY_meas.mono (ℱ.le (k + 1))).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; change |⟪X_k ω, Y_k ω⟫_ℝ| ≤ ‖X_k ω‖ ^ 2 + ‖Y_k ω‖ ^ 2
        exact (abs_real_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖X_k ω‖ - ‖Y_k ω‖)]))
    have h2in_int : Integrable (fun ω ↦ 2 * ⟪X_k ω, Y_k ω⟫_ℝ) P := hin_int.const_mul 2
    have h12_int : Integrable (fun ω ↦ ‖X_k ω‖ ^ 2 + 2 * ⟪X_k ω, Y_k ω⟫_ℝ) P :=
      hX_sq_int.add h2in_int
    have hpyth : ∫ ω, ‖Z (k + 1) ω‖ ^ 2 ∂P = (∫ ω, ‖X_k ω‖ ^ 2 ∂P) + ∫ ω, ‖Y_k ω‖ ^ 2 ∂P := by
      simp_rw [hZ_split, norm_add_sq_real]
      rw [integral_add h12_int hY_sq_int, integral_add hX_sq_int h2in_int,
        integral_const_mul, hcross, mul_zero, add_zero]
    have hX_int_le : ∫ ω, ‖X_k ω‖ ^ 2 ∂P ≤
        (1 - 3 * c * hk_pow) * (∫ ω, ‖Z k ω‖ ^ 2 ∂P) + (1 + c⁻¹) * ‖T₀‖ ^ 2 * hk_pow := by
      have hpt : ∀ ω, ‖X_k ω‖ ^ 2 ≤
          (1 - 3 * c * hk_pow) * ‖Z k ω‖ ^ 2 + (1 + c⁻¹) * ‖T₀‖ ^ 2 * hk_pow := fun ω ↦ by
        have hsq1 := pow_le_pow_left₀ (norm_nonneg _) (hX_bound ω) 2
        have hsq2 := add_sq_le_one_add_mul_sq (mul_pos hc_pos hkp_pos)
          (u := (1 - 3 * c * hk_pow) * ‖Z k ω‖) (v := hk_pow * ‖T₀‖)
        have hterm1 : (1 + c * hk_pow) * ((1 - 3 * c * hk_pow) * ‖Z k ω‖) ^ 2 ≤
            (1 - 3 * c * hk_pow) * ‖Z k ω‖ ^ 2 := by
          rw [mul_pow, ← mul_assoc, show 1 - 3 * c * hk_pow = 1 - 3 * (c * hk_pow) by ring]
          exact mul_le_mul_of_nonneg_right
            (one_add_mul_one_sub_three_sq_le (mul_nonneg hc_pos.le hkp_pos.le) hc_hk) (sq_nonneg _)
        have hterm2 : (1 + (c * hk_pow)⁻¹) * (hk_pow * ‖T₀‖) ^ 2 ≤
            (1 + c⁻¹) * ‖T₀‖ ^ 2 * hk_pow := by
          rw [show (1 + (c * hk_pow)⁻¹) * (hk_pow * ‖T₀‖) ^ 2 =
              (hk_pow + c⁻¹) * ‖T₀‖ ^ 2 * hk_pow by
            field_simp [hc_pos.ne', hkp_pos.ne']]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
            hkp_pos.le
        linarith
      have hrhs_int : Integrable
          (fun ω ↦ (1 - 3 * c * hk_pow) * ‖Z k ω‖ ^ 2 + (1 + c⁻¹) * ‖T₀‖ ^ 2 * hk_pow) P :=
        (hZk_L2.norm.integrable_sq.const_mul _).add (integrable_const _)
      refine (integral_mono hX_sq_int hrhs_int hpt).trans_eq ?_
      rw [integral_add (hZk_L2.norm.integrable_sq.const_mul _) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hY_int_le : ∫ ω, ‖Y_k ω‖ ^ 2 ∂P ≤ (n : ℝ) ^ 2 * Φ_max ^ 2 * C_V * hk_pow := by
      have hpow_eq : ((k : ℝ) ^ (-α / 2)) ^ 2 = hk_pow := by
        dsimp only [hk_pow]; rw [← Real.rpow_natCast ((k : ℝ) ^ (-α / 2)) 2,
          ← Real.rpow_mul hk_pos.le]; congr 1; ring
      have hpt : ∀ ω, ‖Y_k ω‖ ^ 2 ≤ (n : ℝ) ^ 2 * Φ_max ^ 2 * hk_pow * ‖V k ω‖ ^ 2 := fun ω ↦
        (pow_le_pow_left₀ (norm_nonneg _) (hY_bound ω) 2).trans_eq (by rw [← hpow_eq]; ring)
      have hle_int := integral_mono hY_sq_int ((hV_L2 k).norm.integrable_sq.const_mul _) hpt
      rw [integral_const_mul] at hle_int
      exact (hle_int.trans
        (mul_le_mul_of_nonneg_left (hV_bdd k) (by positivity))).trans_eq (by ring)
    have hsum_le : (1 + c⁻¹) * ‖T₀‖ ^ 2 * hk_pow + (n : ℝ) ^ 2 * Φ_max ^ 2 * C_V * hk_pow =
        (3 * c * hk_pow) * C_Z := by
      dsimp only [C_Z]; field_simp [hc_pos.ne']
    have h13_nn : 0 ≤ 1 - 3 * c * hk_pow := by linarith
    have hcontr : (1 - 3 * c * hk_pow) * (∫ ω, ‖Z k ω‖ ^ 2 ∂P) + (3 * c * hk_pow) * C_Z ≤ C_Z := by
      nlinarith
    linarith
  have hind : ∀ k ≥ N, MemLp (Z k) 2 P ∧ ∫ ω, ‖Z k ω‖ ^ 2 ∂P ≤ C_Z := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have hZN0 : Z N = 0 := funext fun ω ↦ fabianDiagIter_init μ α Φ₀ T₀ V N ω
      rw [hZN0]; exact ⟨MemLp.zero, by simp [hC_Z_nn]⟩
    | succ k hk ih => exact hstep k hk ih.1 ih.2
  exact ⟨fun k hk ↦ (hind k hk).1, fun k hk ↦ (hind k hk).2⟩

/-- **Fabian's central limit theorem for perturbed linearized diagonal stochastic approximation**:
on a probability space `(Ω, mΩ, P)` with filtration `ℱ : Filtration ℕ mΩ`, let `0 < α ≤ 1`,
`μ : Fin n → ℝ` with `∀ i, 0 < μ i`, `Φ₀ : Matrix (Fin n) (Fin n) ℝ`, and
`T₀ : EuclideanSpace ℝ (Fin n)`. Suppose `X : ℕ → Ω → EuclideanSpace ℝ (Fin n)` is
`AEMeasurable` for all `k`, `X k`, `Γ_err k`, `Φ_err k`, and `T_err k` are `ℱ k`-measurable for
`k ≥ m₀`, and `X` satisfies for `k ≥ m₀` the linearized recursion
`X (k + 1) ω i = (1 - k^{-α} * μ i) * X k ω i + k^{-α} * (Γ_err k ω *ᵥ X k ω) i +
  k^{-α/2} * ((Φ₀ + Φ_err k ω) *ᵥ V k ω) i + k^{-α} * (T₀ i + T_err k ω i)`,
where `V` is an `L²` martingale difference sequence (`P[V k | ℱ k] =ᵐ[P] 0`,
`sup_k E‖V k‖² < ∞`, conditional covariances `P[V k i * V k j | ℱ k] → SigmaV i j` `P`-a.e. with
`SigmaV.PosSemidef`, and unconditional Lindeberg condition), and `Γ_err k → 0`, `Φ_err k → 0`,
`T_err k → 0` `P`-a.e.
Then `X k` converges in distribution to
`multivariateGaussian (WithLp.toLp 2 fun i ↦ (μ i)⁻¹ * T₀ i)`
`(cauchyWeightedMatrix (Φ₀ * SigmaV * Φ₀ᵀ) μ)`. -/
theorem fabian_linearized_tendstoInDistribution
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i)
    (Φ₀ : Matrix (Fin n) (Fin n) ℝ) (T₀ : EuclideanSpace ℝ (Fin n))
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {Γ_err Φ_err : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {T_err V : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {m₀ : ℕ}
    (hX_meas : ∀ k ≥ m₀, StronglyMeasurable[ℱ k] (X k))
    (hX_aemeas : ∀ k, AEMeasurable (X k) P)
    (hΓ_meas : ∀ k ≥ m₀, StronglyMeasurable[ℱ k] (Γ_err k))
    (hΦ_meas : ∀ k ≥ m₀, StronglyMeasurable[ℱ k] (Φ_err k))
    (hT_meas : ∀ k ≥ m₀, StronglyMeasurable[ℱ k] (T_err k))
    (hV_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (V k))
    (hV_L2 : ∀ k, MemLp (V k) 2 P) (hV_cond : ∀ k, P[V k | ℱ k] =ᵐ[P] 0)
    (hV_bdd : ∃ C_V : ℝ, ∀ k, ∫ ω, ‖V k ω‖ ^ 2 ∂P ≤ C_V)
    {SigmaV : Matrix (Fin n) (Fin n) ℝ} (hSigmaV : SigmaV.PosSemidef)
    (hV_cov : ∀ i j, ∀ᵐ ω ∂P,
      Tendsto (fun k ↦ P[fun ω' ↦ V k ω' i * V k ω' j | ℱ k] ω) atTop (𝓝 (SigmaV i j)))
    (hV_lind : ∀ r > 0, Tendsto (fun k : ℕ ↦ ∫ ω,
      if r * (k : ℝ) ^ α ≤ ‖V k ω‖ ^ 2 then ‖V k ω‖ ^ 2 else 0 ∂P) atTop (𝓝 0))
    (hrec : ∀ k ≥ m₀, ∀ ω i, X (k + 1) ω i =
        (1 - (k : ℝ) ^ (-α) * μ i) * X k ω i + (k : ℝ) ^ (-α) * (Γ_err k ω *ᵥ (X k ω).ofLp) i +
          (k : ℝ) ^ (-α / 2) * ((Φ₀ + Φ_err k ω) *ᵥ (V k ω).ofLp) i +
          (k : ℝ) ^ (-α) * (T₀ i + T_err k ω i))
    (hΓ_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Γ_err k ω) atTop (𝓝 0))
    (hΦ_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Φ_err k ω) atTop (𝓝 0))
    (hT_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ T_err k ω) atTop (𝓝 0)) :
    TendstoInDistribution X atTop id (fun _ ↦ P)
      (multivariateGaussian (WithLp.toLp 2 fun i ↦ (μ i)⁻¹ * T₀ i)
        (cauchyWeightedMatrix (Φ₀ * SigmaV * Φ₀ᵀ) μ)) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨hX_aemeas, aemeasurable_id, tendsto_const_nhds.congr fun k ↦ ?_⟩
    exact Subtype.ext (Measure.ext fun s _ ↦ Subsingleton.set_cases (by simp) (by simp) s)
  · have : NeZero n := ⟨hn⟩
    obtain ⟨C_V_raw, hV_bdd_raw⟩ := hV_bdd
    let C_V : ℝ := max C_V_raw 0; have hC_V_nn : 0 ≤ C_V := le_max_right _ _
    have hV_bdd' : ∀ k, ∫ ω, ‖V k ω‖ ^ 2 ∂P ≤ C_V := fun k ↦ (hV_bdd_raw k).trans (le_max_left _ _)
    let μ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty μ
    let μ_max : ℝ := Finset.univ.sup' Finset.univ_nonempty μ
    have hμ_le_max : ∀ i, μ i ≤ μ_max := fun i ↦ Finset.le_sup' μ (Finset.mem_univ i)
    have hc_pos : 0 < μ_min / 4 :=
      div_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hμ i) (by norm_num)
    let c : ℝ := μ_min / 4
    have hrpow_zero : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-α)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hα_pos).comp tendsto_natCast_atTop_atTop
    have hstep1 : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (-α) * μ_max ≤ 1 / 2 := by
      rcases le_or_gt μ_max 0 with hμ_le | _
      · exact Eventually.of_forall fun k ↦
          (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (Nat.cast_nonneg k) _) hμ_le).trans
            (by norm_num)
      · exact ((hrpow_zero.const_mul μ_max).eventually
          (gt_mem_nhds (by norm_num : μ_max * 0 < 1 / 2))).mono fun k hk ↦ by
            rw [mul_comm]; exact hk.le
    have hstep2 : ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ (-α) ≤ 1 / 4 :=
      ((hrpow_zero.const_mul c).eventually (gt_mem_nhds (by norm_num : c * 0 < 1 / 4))).mono
        fun _ hk ↦ hk.le
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hstep1.and hstep2)
    let N : ℕ := max (max m₀ K₀) 1
    have hm₀N : m₀ ≤ N := (le_max_left m₀ K₀).trans (le_max_left _ _)
    have h1N : 1 ≤ N := le_max_right _ _
    have hN_half : ∀ i, (N : ℝ) ^ (-α) * μ i ≤ 1 / 2 := fun i ↦
      (mul_le_mul_of_nonneg_left (hμ_le_max i)
        (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans
        (hK₀ N ((le_max_right m₀ K₀).trans (le_max_left _ _))).1
    have hN_step : (N : ℝ) ^ (-α) * μ_max ≤ 1 ∧ c * (N : ℝ) ^ (-α) ≤ 1 / 4 :=
      ⟨(hK₀ N ((le_max_right m₀ K₀).trans (le_max_left _ _))).1.trans (by norm_num),
       (hK₀ N ((le_max_right m₀ K₀).trans (le_max_left _ _))).2⟩
    let Z := fabianDiagIter μ α Φ₀ T₀ V N
    have hZ_meas : ∀ k ≥ N, StronglyMeasurable[ℱ k] (Z k) :=
      fun k _ ↦ stronglyMeasurable_fabianDiagIter_filtration μ α Φ₀ T₀ hV_meas N k
    obtain ⟨hZ_L2, hZ_bdd⟩ := integral_norm_sq_fabianDiagIter_le hα_pos hμ Φ₀ T₀
      hV_meas hV_L2 hV_cond hC_V_nn hV_bdd' h1N hN_step
    have hW_rec : ∀ k ≥ N, ∀ ω i, (X (k + 1) ω - Z (k + 1) ω) i =
        (1 - (k : ℝ) ^ (-α) * μ i) * (X k ω - Z k ω) i +
          (k : ℝ) ^ (-α) * (Γ_err k ω *ᵥ (X k ω - Z k ω).ofLp) i +
          (k : ℝ) ^ (-α / 2) * (Φ_err k ω *ᵥ (V k ω).ofLp) i +
          (k : ℝ) ^ (-α) * (T_err k ω + Γ_err k ω *ᵥ (Z k ω).ofLp) i := by
      intro k hk ω i
      simp only [PiLp.sub_apply]
      rw [hrec k (hm₀N.trans hk) ω i, fabianDiagIter_succ_of_le μ α Φ₀ T₀ V hk ω i]
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, PiLp.sub_apply, Matrix.add_apply]
      have hsum1 : ∑ j : Fin n, Γ_err k ω i j * ((X k ω).ofLp j - (Z k ω).ofLp j) =
          ∑ j : Fin n, Γ_err k ω i j * (X k ω).ofLp j -
          ∑ j : Fin n, Γ_err k ω i j * (Z k ω).ofLp j := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hsum2 : ∑ j : Fin n, (Φ₀ i j + Φ_err k ω i j) * (V k ω).ofLp j =
          ∑ j : Fin n, Φ₀ i j * (V k ω).ofLp j +
          ∑ j : Fin n, Φ_err k ω i j * (V k ω).ofLp j := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum1, hsum2]; ring
    exact tendstoInDistribution_of_linearized_recursion_withRef hα_pos hα_le hμ hX_aemeas
      (fun k hk ↦ (hX_meas k (hm₀N.trans hk)).sub (hZ_meas k hk))
      hZ_meas hZ_L2 ⟨_, hZ_bdd⟩
      (fun k hk ↦ hΓ_meas k (hm₀N.trans hk)) (fun k hk ↦ hΦ_meas k (hm₀N.trans hk))
      (fun k hk ↦ hT_meas k (hm₀N.trans hk)) hV_meas hV_L2 hV_cond ⟨C_V, hV_bdd'⟩
      hW_rec hΓ_ae hΦ_ae hT_ae
      (fabian_diagonal_array_tendstoInDistribution hα_pos hα_le hμ h1N hN_half Φ₀ T₀
        hV_meas hV_L2 hV_cond hSigmaV hV_cov hV_lind)

end LinearizedFabianCLT

end ProbabilityTheory
