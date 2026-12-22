module

public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference

import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Previsible Stopping-Time $L^2$ Stability for Linearized Stochastic Approximation

This module develops previsible stopping-time $L^2$ contraction stability and Slutsky transfer for
linearized multivariate stochastic approximation recursions with almost-surely vanishing matrix,
noise-loading, and drift perturbations (`0 < α ≤ 1`, `μ i > 0`), together with nontrivial
`[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `ProbabilityTheory.tendstoInMeasure_sub_of_linearized_recursion_withRef`: previsible
  stopping-time $L^2$ contraction stability proving `W k → 0` in probability for adapted linearized
  error recursions forced by a bounded-$L^2$ reference process `Z_ref`.
* `ProbabilityTheory.tendstoInMeasure_sub_of_linearized_recursion`: specialization to `Z_ref = 0`.
* `ProbabilityTheory.tendstoInDistribution_of_linearized_recursion_withRef`: Slutsky transfer in
  distribution across linearized stochastic approximation recursions with reference process
  `Z_ref`.
* `ProbabilityTheory.tendstoInDistribution_of_linearized_recursion`: Slutsky transfer in
  distribution (`Z_ref = 0`).
* `ProbabilityTheory.exists_tendstoInMeasure_sub_of_linearized_recursion_and_not`: active
  positive and sharpness witnesses for linearized stochastic approximation stability on
  `EuclideanSpace ℝ (Fin 2)`.

## References

* Shiru Li, Yong Xia, Zi Xu, *Simultaneous perturbation stochastic approximation: towards
  one-measurement per iteration*, arXiv:2203.03075 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Matrix MeasureTheory Set Topology
open scoped NNReal ENNReal Matrix MeasureTheory ProbabilityTheory InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Algebraic Bounds and Previsible Stopping-Time $L^2$ Contraction -/

section LinearizedRecursionStability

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

private noncomputable def euclideanMatrixBilinAux (n : ℕ) :
    EuclideanSpace ℝ (Fin n × Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n) where
  toFun q :=
    { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin n, q.ofLp (i, j) * v.ofLp j)
      map_add' := fun u v ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  map_add' q₁ q₂ := by ext v i; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c q := by
    ext v i; simp only [PiLp.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
      RingHom.id_apply, LinearMap.smul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private noncomputable def euclideanMatrixBilin (n : ℕ) :
    EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous₂ (euclideanMatrixBilinAux n) (n : ℝ) fun q v ↦ by
    have hq : ∀ r c : Fin n, |(Matrix.of fun i j ↦ q.ofLp (i, j)) r c| ≤ ‖q‖ := fun r c ↦ by
      simpa only [Matrix.of_apply, Real.norm_eq_abs] using PiLp.norm_apply_le q (r, c)
    rw [show euclideanMatrixBilinAux n q v =
        WithLp.toLp 2 ((Matrix.of fun i j ↦ q.ofLp (i, j)) *ᵥ v.ofLp) from by
      ext i; simp [euclideanMatrixBilinAux, Matrix.mulVec, dotProduct]]
    exact norm_toLp_mulVec_le (Matrix.of fun i j ↦ q.ofLp (i, j)) v (norm_nonneg q) hq

private lemma euclideanMatrixBilin_apply (n : ℕ)
    (q : EuclideanSpace ℝ (Fin n × Fin n)) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (euclideanMatrixBilin n q v).ofLp i = ∑ j : Fin n, q.ofLp (i, j) * v.ofLp j := rfl

private lemma measurableSet_goodStep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {Γ_err Φ_err : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {T_err : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {δ : ℝ} {j : ℕ}
    (hΓ : StronglyMeasurable[ℱ j] (Γ_err j)) (hΦ : StronglyMeasurable[ℱ j] (Φ_err j))
    (hT : StronglyMeasurable[ℱ j] (T_err j)) :
    MeasurableSet[ℱ j]
      {ω | (∀ r c : Fin n, |Γ_err j ω r c| ≤ δ) ∧
           (∀ r c : Fin n, |Φ_err j ω r c| ≤ δ) ∧ ‖T_err j ω‖ ≤ δ} := by
  have hΓ_set : ∀ r c : Fin n, MeasurableSet[ℱ j] {ω | |Γ_err j ω r c| ≤ δ} := fun r c ↦
    ((continuous_abs.comp ((continuous_apply c).comp (continuous_apply r))).comp_stronglyMeasurable
      hΓ).measurableSet_le stronglyMeasurable_const
  have hΦ_set : ∀ r c : Fin n, MeasurableSet[ℱ j] {ω | |Φ_err j ω r c| ≤ δ} := fun r c ↦
    ((continuous_abs.comp ((continuous_apply c).comp (continuous_apply r))).comp_stronglyMeasurable
      hΦ).measurableSet_le stronglyMeasurable_const
  rw [show {ω | (∀ r c : Fin n, |Γ_err j ω r c| ≤ δ) ∧
        (∀ r c : Fin n, |Φ_err j ω r c| ≤ δ) ∧ ‖T_err j ω‖ ≤ δ} =
      ((⋂ r : Fin n, ⋂ c : Fin n, {ω | |Γ_err j ω r c| ≤ δ}) ∩
       (⋂ r : Fin n, ⋂ c : Fin n, {ω | |Φ_err j ω r c| ≤ δ})) ∩
       {ω | ‖T_err j ω‖ ≤ δ} by ext ω; simp [and_assoc]]
  exact ((MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun c ↦ hΓ_set r c).inter
    (MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun c ↦ hΦ_set r c)).inter
    (hT.norm.measurableSet_le stronglyMeasurable_const)

private lemma stoppedStepWithRef_memLp_and_norm_sq_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} [NeZero n] {α : ℝ} (hα_pos : 0 < α)
    {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i)
    {W Z_ref : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {Γ_err Φ_err : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {T_err V : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {m₀ N k : ℕ} (hm₀N : m₀ ≤ N) (h1N : 1 ≤ N) (hk : N ≤ k)
    (hZ_meas : ∀ j ≥ m₀, StronglyMeasurable[ℱ j] (Z_ref j))
    (hZ_L2 : ∀ j ≥ m₀, MemLp (Z_ref j) 2 P)
    {C_Z : ℝ} (hZ_bdd : ∀ j ≥ m₀, ∫ ω, ‖Z_ref j ω‖ ^ 2 ∂P ≤ C_Z)
    (hΓ_meas : ∀ j ≥ m₀, StronglyMeasurable[ℱ j] (Γ_err j))
    (hΦ_meas : ∀ j ≥ m₀, StronglyMeasurable[ℱ j] (Φ_err j))
    (hT_meas : ∀ j ≥ m₀, StronglyMeasurable[ℱ j] (T_err j))
    (hV_meas : ∀ j, StronglyMeasurable[ℱ (j + 1)] (V j))
    (hV_L2 : ∀ j, MemLp (V j) 2 P)
    (hV_cond : ∀ j, P[V j | ℱ j] =ᵐ[P] 0)
    {C_V : ℝ} (hV_bdd : ∀ j, ∫ ω, ‖V j ω‖ ^ 2 ∂P ≤ C_V)
    (hrec : ∀ j ≥ m₀, ∀ ω i, W (j + 1) ω i =
        (1 - (j : ℝ) ^ (-α) * μ i) * W j ω i + (j : ℝ) ^ (-α) * (Γ_err j ω *ᵥ (W j ω).ofLp) i +
          (j : ℝ) ^ (-α / 2) * (Φ_err j ω *ᵥ (V j ω).ofLp) i +
          (j : ℝ) ^ (-α) * (T_err j ω + Γ_err j ω *ᵥ (Z_ref j ω).ofLp) i)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_small : (n : ℝ) * δ ≤ (Finset.univ.inf' Finset.univ_nonempty μ) / 4)
    (hN_step : (k : ℝ) ^ (-α) * (Finset.univ.sup' Finset.univ_nonempty μ) ≤ 1 ∧
      ((Finset.univ.inf' Finset.univ_nonempty μ) / 4) * (k : ℝ) ^ (-α) ≤ 1 / 4)
    {I : ℕ → Ω → ℝ} {indStep : ℕ → Ω → ℝ} {U : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hI_meas : ∀ j ≥ N, StronglyMeasurable[ℱ j] (I j))
    (h_indStep_meas : ∀ j ≥ N, StronglyMeasurable[ℱ j] (indStep j))
    (hU_meas : ∀ j ≥ N, StronglyMeasurable[ℱ j] (U j))
    (hU_eq : ∀ j ω, U j ω = I j ω • W j ω)
    (hI_nn : ∀ j ω, 0 ≤ I j ω) (hI_le1 : ∀ j ω, I j ω ≤ 1)
    (hI_sq : ∀ j ω, I j ω * I j ω = I j ω)
    (hI_succ : ∀ j ≥ N, ∀ ω, I (j + 1) ω = indStep j ω * I j ω)
    (hindStep_spec : ∀ ω, (indStep k ω = 1 ∧ (∀ r c : Fin n, |Γ_err k ω r c| ≤ δ) ∧
        (∀ r c : Fin n, |Φ_err k ω r c| ≤ δ) ∧ ‖T_err k ω‖ ≤ δ) ∨ indStep k ω = 0)
    (hUk_L2 : MemLp (U k) 2 P) :
    let c : ℝ := (Finset.univ.inf' Finset.univ_nonempty μ) / 4
    let K_const : ℝ := (2 * (1 + c⁻¹) * (1 + (n : ℝ) ^ 2 * C_Z) + (n : ℝ) ^ 2 * C_V) / (3 * c)
    MemLp (U (k + 1)) 2 P ∧ ∫ ω, ‖U (k + 1) ω‖ ^ 2 ∂P ≤
        (1 - 3 * c * (k : ℝ) ^ (-α)) * (∫ ω, ‖U k ω‖ ^ 2 ∂P) +
          (3 * c * (k : ℝ) ^ (-α)) * (K_const * δ ^ 2) := by
  intro c K_const
  let μ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty μ
  let μ_max : ℝ := Finset.univ.sup' Finset.univ_nonempty μ
  have hμ_min_le : ∀ i, μ_min ≤ μ i := fun i ↦ Finset.inf'_le μ (Finset.mem_univ i)
  have hμ_le_max : ∀ i, μ i ≤ μ_max := fun i ↦ Finset.le_sup' μ (Finset.mem_univ i)
  have hc_pos : 0 < c :=
    div_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hμ i) (by norm_num)
  have hk_pos : (0 : ℝ) < (k : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (h1N.trans hk))
  let hk_pow : ℝ := (k : ℝ) ^ (-α); have hkp_pos : 0 < hk_pow := Real.rpow_pos_of_pos hk_pos _
  have hkp_le1 : hk_pow ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (h1N.trans hk)) (by linarith)
  let GZ_k : Ω → EuclideanSpace ℝ (Fin n) :=
    fun ω ↦ WithLp.toLp 2 (Γ_err k ω *ᵥ (Z_ref k ω).ofLp)
  let X_k : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
    indStep k ω • (WithLp.toLp 2 (fun i ↦ (1 - hk_pow * μ i) * (U k ω).ofLp i) +
      hk_pow • WithLp.toLp 2 (Γ_err k ω *ᵥ (U k ω).ofLp) +
      hk_pow • (I k ω • (T_err k ω + GZ_k ω)))
  let q_k : Ω → EuclideanSpace ℝ (Fin n × Fin n) := fun ω ↦
    WithLp.toLp 2 (fun p : Fin n × Fin n ↦ ((k : ℝ) ^ (-α / 2) * I (k + 1) ω) * Φ_err k ω p.1 p.2)
  let Y_k : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ euclideanMatrixBilin n (q_k ω) (V k ω)
  have hU_split : ∀ ω, U (k + 1) ω = X_k ω + Y_k ω := fun ω ↦ by
    ext i; rw [hU_eq (k + 1) ω, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      euclideanMatrixBilin_apply]
    dsimp only [X_k, q_k, GZ_k]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    rw [hrec k (hm₀N.trans hk) ω i, hI_succ k hk ω, hU_eq k ω]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [show ∑ j : Fin n, Γ_err k ω i j * (I k ω * (W k ω).ofLp j) =
          I k ω * ∑ j : Fin n, Γ_err k ω i j * (W k ω).ofLp j from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
      show ∑ j : Fin n, ((k : ℝ) ^ (-α / 2) * (indStep k ω * I k ω)) *
          Φ_err k ω i j * (V k ω).ofLp j = (indStep k ω * I k ω * (k : ℝ) ^ (-α / 2)) *
            ∑ j : Fin n, Φ_err k ω i j * (V k ω).ofLp j from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
    calc (indStep k ω * I k ω) * ((1 - hk_pow * μ i) * (W k ω).ofLp i +
          hk_pow * ∑ j : Fin n, Γ_err k ω i j * (W k ω).ofLp j +
          (k : ℝ) ^ (-α / 2) * ∑ j : Fin n, Φ_err k ω i j * (V k ω).ofLp j +
          hk_pow * ((T_err k ω).ofLp i + ∑ j : Fin n, Γ_err k ω i j * (Z_ref k ω).ofLp j))
        = indStep k ω * ((1 - hk_pow * μ i) * (I k ω * (W k ω).ofLp i) +
            hk_pow * (I k ω * ∑ j : Fin n, Γ_err k ω i j * (W k ω).ofLp j) +
            hk_pow * ((I k ω * I k ω) *
              ((T_err k ω).ofLp i + ∑ j : Fin n, Γ_err k ω i j * (Z_ref k ω).ofLp j))) +
          (indStep k ω * I k ω * (k : ℝ) ^ (-α / 2)) *
            ∑ j : Fin n, Φ_err k ω i j * (V k ω).ofLp j := by rw [hI_sq k ω]; ring
      _ = _ := by rw [hI_sq k ω]
  have hGZ_meas : StronglyMeasurable[ℱ k] GZ_k :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      continuous_finsetSum Finset.univ fun j _ ↦
        (Continuous.matrix_elem continuous_fst i j).mul ((continuous_apply j).comp
            ((PiLp.continuous_ofLp 2 _).comp continuous_snd)))).comp_stronglyMeasurable
      ((hΓ_meas k (hm₀N.trans hk)).prodMk (hZ_meas k (hm₀N.trans hk)))
  have hX_meas : StronglyMeasurable[ℱ k] X_k := by
    have hDk : StronglyMeasurable[ℱ k]
        (fun ω ↦ WithLp.toLp 2 (fun i ↦ (1 - hk_pow * μ i) * (U k ω).ofLp i)) :=
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_const.mul
        ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)))).comp_stronglyMeasurable
        (hU_meas k hk)
    have hΓu : StronglyMeasurable[ℱ k] (fun ω ↦ WithLp.toLp 2 (Γ_err k ω *ᵥ (U k ω).ofLp)) :=
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
        continuous_finsetSum Finset.univ fun j _ ↦
          (Continuous.matrix_elem continuous_fst i j).mul ((continuous_apply j).comp
              ((PiLp.continuous_ofLp 2 _).comp continuous_snd)))).comp_stronglyMeasurable
        ((hΓ_meas k (hm₀N.trans hk)).prodMk (hU_meas k hk))
    exact (h_indStep_meas k hk).smul ((hDk.add (hΓu.const_smul hk_pow)).add
      (((hI_meas k hk).smul ((hT_meas k (hm₀N.trans hk)).add hGZ_meas)).const_smul hk_pow))
  have hX_bound : ∀ ω, ‖X_k ω‖ ≤
      (1 - 3 * c * hk_pow) * ‖U k ω‖ + hk_pow * (δ + (n : ℝ) * δ * ‖Z_ref k ω‖) := fun ω ↦ by
    have hc_hk : c * hk_pow ≤ 1 / 4 := hN_step.2
    have h13_nn : 0 ≤ 1 - 3 * c * hk_pow := by linarith
    rcases hindStep_spec ω with ⟨hind1, hΓ_le_d, _, hT_le_d⟩ | hind0
    · have hstep_max : hk_pow * μ_max ≤ 1 := hN_step.1
      have h0_le : hk_pow * μ ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ ≤ 1 :=
        (mul_le_mul_of_nonneg_left (hμ_le_max _) hkp_pos.le).trans hstep_max
      have hD_le := norm_diagShrink_le (fun i ↦ sub_nonneg.mpr
          ((mul_le_mul_of_nonneg_left (hμ_le_max i) hkp_pos.le).trans hstep_max))
        (fun i ↦ sub_le_sub_left (mul_le_mul_of_nonneg_left (hμ_min_le i) hkp_pos.le) 1)
        (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left
          (hμ_min_le ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) hkp_pos.le).trans h0_le)) (U k ω)
      have hΓ_le : ‖hk_pow • WithLp.toLp 2 (Γ_err k ω *ᵥ (U k ω).ofLp)‖ ≤
          hk_pow * ((n : ℝ) * δ * ‖U k ω‖) := by
        rw [norm_smul, Real.norm_of_nonneg hkp_pos.le]
        exact mul_le_mul_of_nonneg_left (norm_toLp_mulVec_le (Γ_err k ω) (U k ω) hδ_pos.le hΓ_le_d)
          hkp_pos.le
      have hGZ_le : ‖GZ_k ω‖ ≤ (n : ℝ) * δ * ‖Z_ref k ω‖ :=
        norm_toLp_mulVec_le (Γ_err k ω) (Z_ref k ω) hδ_pos.le hΓ_le_d
      have hT_le : ‖hk_pow • (I k ω • (T_err k ω + GZ_k ω))‖ ≤
          hk_pow * (δ + (n : ℝ) * δ * ‖Z_ref k ω‖) := by
        rw [norm_smul, Real.norm_of_nonneg hkp_pos.le, norm_smul, Real.norm_of_nonneg (hI_nn k ω)]
        exact mul_le_mul_of_nonneg_left (by
          simpa only [one_mul] using mul_le_mul (hI_le1 k ω)
            ((norm_add_le _ _).trans (add_le_add hT_le_d hGZ_le)) (norm_nonneg _) zero_le_one)
          hkp_pos.le
      dsimp only [X_k]; rw [hind1, one_smul]
      have htri : ‖WithLp.toLp 2 (fun i ↦ (1 - hk_pow * μ i) * (U k ω).ofLp i) +
          hk_pow • WithLp.toLp 2 (Γ_err k ω *ᵥ (U k ω).ofLp) +
          hk_pow • (I k ω • (T_err k ω + GZ_k ω))‖ ≤
          ‖WithLp.toLp 2 (fun i ↦ (1 - hk_pow * μ i) * (U k ω).ofLp i)‖ +
          ‖hk_pow • WithLp.toLp 2 (Γ_err k ω *ᵥ (U k ω).ofLp)‖ +
          hk_pow * (δ + (n : ℝ) * δ * ‖Z_ref k ω‖) :=
        (norm_add_le _ (hk_pow • (I k ω • (T_err k ω + GZ_k ω)))).trans
          (add_le_add (norm_add_le _ _) hT_le)
      have hcoeff : 1 - hk_pow * μ_min + hk_pow * ((n : ℝ) * δ) ≤ 1 - 3 * c * hk_pow := by
        have hμ_eq : μ_min = 4 * c := by dsimp only [c]; ring
        nlinarith [hδ_small, hkp_pos]
      have hcomb : ‖WithLp.toLp 2 (fun i ↦ (1 - hk_pow * μ i) * (U k ω).ofLp i)‖ +
          ‖hk_pow • WithLp.toLp 2 (Γ_err k ω *ᵥ (U k ω).ofLp)‖ ≤
          (1 - 3 * c * hk_pow) * ‖U k ω‖ := ((add_le_add hD_le hΓ_le).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg (U k ω)))
      linarith
    · dsimp only [X_k]; rw [hind0, zero_smul, norm_zero]
      exact add_nonneg (mul_nonneg h13_nn (norm_nonneg _))
        (mul_nonneg hkp_pos.le (add_nonneg hδ_pos.le (mul_nonneg (by positivity) (norm_nonneg _))))
  have hX_L2 : MemLp X_k 2 P := by
    have hdom : MemLp (fun ω ↦ ‖U k ω‖ + δ + (n : ℝ) * δ * ‖Z_ref k ω‖) 2 P :=
      ((hUk_L2.norm.add (memLp_const δ)).add ((hZ_L2 k (hm₀N.trans hk)).norm.const_mul _))
    refine MemLp.of_le hdom ((hX_meas.mono (ℱ.le k)).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    have hdom_nn : 0 ≤ ‖U k ω‖ + δ + (n : ℝ) * δ * ‖Z_ref k ω‖ := by positivity
    change ‖X_k ω‖ ≤ ‖‖U k ω‖ + δ + (n : ℝ) * δ * ‖Z_ref k ω‖‖
    rw [Real.norm_of_nonneg hdom_nn]
    exact (hX_bound ω).trans (by
      have h1 : (1 - 3 * c * hk_pow) * ‖U k ω‖ ≤ ‖U k ω‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (by linarith [mul_nonneg hc_pos.le hkp_pos.le])
      have h2 : hk_pow * (δ + (n : ℝ) * δ * ‖Z_ref k ω‖) ≤ δ + (n : ℝ) * δ * ‖Z_ref k ω‖ :=
        mul_le_of_le_one_left (by positivity) hkp_le1
      linarith)
  have hI1_meas : StronglyMeasurable[ℱ k] (I (k + 1)) := by
    rw [show I (k + 1) = fun ω ↦ indStep k ω * I k ω from funext (hI_succ k hk)]
    exact (h_indStep_meas k hk).mul (hI_meas k hk)
  have hq_meas : StronglyMeasurable[ℱ k] q_k :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx : Fin n × Fin n ↦ continuous_fst.mul
        (Continuous.matrix_elem continuous_snd idx.1 idx.2))).comp_stronglyMeasurable
      ((hI1_meas.const_mul _).prodMk (hΦ_meas k (hm₀N.trans hk)))
  have hY_meas : StronglyMeasurable[ℱ (k + 1)] Y_k :=
    ((euclideanMatrixBilin n).continuous₂).comp_stronglyMeasurable
      ((hq_meas.mono (ℱ.mono (Nat.le_succ k))).prodMk (hV_meas k))
  have hY_bound : ∀ ω, ‖Y_k ω‖ ≤ ((n : ℝ) * (k : ℝ) ^ (-α / 2) * δ) * ‖V k ω‖ := fun ω ↦ by
    rcases hindStep_spec ω with ⟨_, _, hΦ_le_d, _⟩ | hind0
    · have hA : ∀ r c : Fin n,
          |((k : ℝ) ^ (-α / 2) * I (k + 1) ω) * Φ_err k ω r c| ≤ (k : ℝ) ^ (-α / 2) * δ :=
        fun r c ↦ by
          rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hk_pos.le _) (hI_nn _ _))]
          exact mul_le_mul (mul_le_of_le_one_right (Real.rpow_nonneg hk_pos.le _) (hI_le1 _ _))
            (hΦ_le_d r c) (abs_nonneg _) (Real.rpow_nonneg hk_pos.le (-α / 2))
      rw [show Y_k ω = WithLp.toLp 2
          ((Matrix.of fun r c ↦ ((k : ℝ) ^ (-α / 2) * I (k + 1) ω) * Φ_err k ω r c) *ᵥ
            (V k ω).ofLp) from by
        ext i; rw [euclideanMatrixBilin_apply]; simp [q_k, Matrix.mulVec, dotProduct]]
      exact (norm_toLp_mulVec_le
        (Matrix.of fun r c ↦ ((k : ℝ) ^ (-α / 2) * I (k + 1) ω) * Φ_err k ω r c)
        (V k ω) (mul_nonneg (Real.rpow_nonneg hk_pos.le _) hδ_pos.le) hA).trans_eq (by ring)
    · have hI0 : I (k + 1) ω = 0 := by rw [hI_succ k hk ω, hind0, zero_mul]
      have hq0 : q_k ω = 0 := by ext idx; simp [q_k, hI0]
      dsimp only [Y_k]; rw [hq0, map_zero, zero_apply, norm_zero]; positivity
  have hY_L2 : MemLp Y_k 2 P :=
    (hV_L2 k).of_le_mul ((hY_meas.mono (ℱ.le (k + 1))).aestronglyMeasurable) (ae_of_all _ hY_bound)
  refine ⟨(hX_L2.add hY_L2).ae_eq (ae_of_all _ fun ω ↦ (hU_split ω).symm), ?_⟩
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
        have hpull := condExp_bilin_of_stronglyMeasurable_left (euclideanMatrixBilin n) hq_meas
          (hY_L2.integrable one_le_two) ((hV_L2 j).integrable one_le_two)
        filter_upwards [hpull, hV_cond j] with ω hp hv
        rw [Pi.zero_apply, hp, hv, Pi.zero_apply, map_zero]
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
  have hpyth : ∫ ω, ‖U (k + 1) ω‖ ^ 2 ∂P = (∫ ω, ‖X_k ω‖ ^ 2 ∂P) + ∫ ω, ‖Y_k ω‖ ^ 2 ∂P := by
    simp_rw [hU_split, norm_add_sq_real]
    rw [integral_add h12_int hY_sq_int, integral_add hX_sq_int h2in_int,
      integral_const_mul, hcross, mul_zero, add_zero]
  have hX_int_le : ∫ ω, ‖X_k ω‖ ^ 2 ∂P ≤
      (1 - 3 * c * hk_pow) * (∫ ω, ‖U k ω‖ ^ 2 ∂P) +
        2 * (1 + c⁻¹) * (1 + (n : ℝ) ^ 2 * C_Z) * δ ^ 2 * hk_pow := by
    have hpt : ∀ ω, ‖X_k ω‖ ^ 2 ≤
        (1 - 3 * c * hk_pow) * ‖U k ω‖ ^ 2 +
          2 * (1 + c⁻¹) * (1 + (n : ℝ) ^ 2 * ‖Z_ref k ω‖ ^ 2) * δ ^ 2 * hk_pow := fun ω ↦ by
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) (hX_bound ω) 2
      have hsq2 := add_sq_le_one_add_mul_sq (mul_pos hc_pos hkp_pos)
        (u := (1 - 3 * c * hk_pow) * ‖U k ω‖)
        (v := hk_pow * (δ + (n : ℝ) * δ * ‖Z_ref k ω‖))
      have hterm1 : (1 + c * hk_pow) * ((1 - 3 * c * hk_pow) * ‖U k ω‖) ^ 2 ≤
          (1 - 3 * c * hk_pow) * ‖U k ω‖ ^ 2 := by
        rw [mul_pow, ← mul_assoc, show 1 - 3 * c * hk_pow = 1 - 3 * (c * hk_pow) by ring]
        exact mul_le_mul_of_nonneg_right
          (one_add_mul_one_sub_three_sq_le (mul_nonneg hc_pos.le hkp_pos.le) hN_step.2)
          (sq_nonneg _)
      have hdz : (δ + (n : ℝ) * δ * ‖Z_ref k ω‖) ^ 2 ≤
          2 * (1 + (n : ℝ) ^ 2 * ‖Z_ref k ω‖ ^ 2) * δ ^ 2 := by
        nlinarith [sq_nonneg (δ - (n : ℝ) * δ * ‖Z_ref k ω‖)]
      have hterm2 : (1 + (c * hk_pow)⁻¹) * (hk_pow * (δ + (n : ℝ) * δ * ‖Z_ref k ω‖)) ^ 2 ≤
          2 * (1 + c⁻¹) * (1 + (n : ℝ) ^ 2 * ‖Z_ref k ω‖ ^ 2) * δ ^ 2 * hk_pow := by
        rw [show (1 + (c * hk_pow)⁻¹) * (hk_pow * (δ + (n : ℝ) * δ * ‖Z_ref k ω‖)) ^ 2 =
          (hk_pow + c⁻¹) * hk_pow * (δ + (n : ℝ) * δ * ‖Z_ref k ω‖) ^ 2 by
            field_simp [hc_pos.ne', hkp_pos.ne']]
        calc (hk_pow + c⁻¹) * hk_pow * (δ + (n : ℝ) * δ * ‖Z_ref k ω‖) ^ 2
            ≤ (1 + c⁻¹) * hk_pow * (2 * (1 + (n : ℝ) ^ 2 * ‖Z_ref k ω‖ ^ 2) * δ ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hkp_pos.le) hdz
                (sq_nonneg _) (by positivity)
          _ = 2 * (1 + c⁻¹) * (1 + (n : ℝ) ^ 2 * ‖Z_ref k ω‖ ^ 2) * δ ^ 2 * hk_pow := by ring
      linarith
    have hZ_sq_int : Integrable (fun ω ↦ ‖Z_ref k ω‖ ^ 2) P :=
      (hZ_L2 k (hm₀N.trans hk)).norm.integrable_sq
    have hZ_inner_int : Integrable (fun ω ↦ 1 + (n : ℝ) ^ 2 * ‖Z_ref k ω‖ ^ 2) P :=
      (integrable_const (1 : ℝ)).add (hZ_sq_int.const_mul _)
    have hrhs2_int : Integrable
        (fun ω ↦ 2 * (1 + c⁻¹) * (1 + (n : ℝ) ^ 2 * ‖Z_ref k ω‖ ^ 2) * δ ^ 2 * hk_pow) P :=
      ((hZ_inner_int.const_mul (2 * (1 + c⁻¹))).mul_const (δ ^ 2)).mul_const hk_pow
    have hrhs_int : Integrable
        (fun ω ↦ (1 - 3 * c * hk_pow) * ‖U k ω‖ ^ 2 +
          2 * (1 + c⁻¹) * (1 + (n : ℝ) ^ 2 * ‖Z_ref k ω‖ ^ 2) * δ ^ 2 * hk_pow) P :=
      (hUk_L2.norm.integrable_sq.const_mul _).add hrhs2_int
    refine (integral_mono hX_sq_int hrhs_int hpt).trans ?_
    rw [integral_add (hUk_L2.norm.integrable_sq.const_mul _) hrhs2_int,
      integral_const_mul, integral_mul_const, integral_mul_const, integral_const_mul,
      integral_add (integrable_const (1 : ℝ)) (hZ_sq_int.const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    have hZb := hZ_bdd k (hm₀N.trans hk)
    have hmul_nn : 0 ≤ 2 * (1 + c⁻¹) * δ ^ 2 * hk_pow := by positivity
    calc (1 - 3 * c * hk_pow) * ∫ ω, ‖U k ω‖ ^ 2 ∂P +
          2 * (1 + c⁻¹) * (1 + (n : ℝ) ^ 2 * ∫ ω, ‖Z_ref k ω‖ ^ 2 ∂P) * δ ^ 2 * hk_pow
        ≤ (1 - 3 * c * hk_pow) * ∫ ω, ‖U k ω‖ ^ 2 ∂P +
            2 * (1 + c⁻¹) * (1 + (n : ℝ) ^ 2 * C_Z) * δ ^ 2 * hk_pow := by gcongr
      _ = _ := by ring
  have hY_int_le : ∫ ω, ‖Y_k ω‖ ^ 2 ∂P ≤ (n : ℝ) ^ 2 * C_V * δ ^ 2 * hk_pow := by
    have hpow_eq : ((k : ℝ) ^ (-α / 2)) ^ 2 = hk_pow := by
      dsimp only [hk_pow]; rw [← Real.rpow_natCast ((k : ℝ) ^ (-α / 2)) 2,
        ← Real.rpow_mul hk_pos.le]; congr 1; ring
    have hpt : ∀ ω, ‖Y_k ω‖ ^ 2 ≤ (n : ℝ) ^ 2 * δ ^ 2 * hk_pow * ‖V k ω‖ ^ 2 := fun ω ↦
      (pow_le_pow_left₀ (norm_nonneg _) (hY_bound ω) 2).trans_eq (by rw [← hpow_eq]; ring)
    have hle_int := integral_mono hY_sq_int ((hV_L2 k).norm.integrable_sq.const_mul _) hpt
    rw [integral_const_mul] at hle_int
    exact (hle_int.trans (mul_le_mul_of_nonneg_left (hV_bdd k) (by positivity))).trans_eq (by ring)
  have hsum_le : 2 * (1 + c⁻¹) * (1 + (n : ℝ) ^ 2 * C_Z) * δ ^ 2 * hk_pow +
      (n : ℝ) ^ 2 * C_V * δ ^ 2 * hk_pow = (3 * c * hk_pow) * (K_const * δ ^ 2) := by
    dsimp only [K_const]; field_simp [hc_pos.ne']
  dsimp only [hk_pow] at hX_int_le hY_int_le hsum_le; linarith

private noncomputable def stoppedIndicator {Ω : Type*} {n : ℕ}
    (Γ_err Φ_err : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (T_err W : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (δ : ℝ) (M N k : ℕ) (ω : Ω) : ℝ := by
  classical
  exact (if ‖W N ω‖ ≤ (M : ℝ) then 1 else 0) * ∏ j ∈ Finset.Ico N k,
      if (∀ r c : Fin n, |Γ_err j ω r c| ≤ δ) ∧
          (∀ r c : Fin n, |Φ_err j ω r c| ≤ δ) ∧ ‖T_err j ω‖ ≤ δ then 1 else 0

private lemma stoppedIndicator_stronglyMeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {n : ℕ} {Γ_err Φ_err : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {T_err W : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {m₀ N : ℕ} (hm₀N : m₀ ≤ N)
    (hW_meas : ∀ j ≥ m₀, StronglyMeasurable[ℱ j] (W j))
    (hΓ_meas : ∀ j ≥ m₀, StronglyMeasurable[ℱ j] (Γ_err j))
    (hΦ_meas : ∀ j ≥ m₀, StronglyMeasurable[ℱ j] (Φ_err j))
    (hT_meas : ∀ j ≥ m₀, StronglyMeasurable[ℱ j] (T_err j)) (δ : ℝ) (M : ℕ) :
    ∀ k ≥ N, StronglyMeasurable[ℱ k] (stoppedIndicator Γ_err Φ_err T_err W δ M N k) := by
  classical
  intro k hk
  let indStep : ℕ → Ω → ℝ := fun j ω ↦ if (∀ r c : Fin n, |Γ_err j ω r c| ≤ δ) ∧
      (∀ r c : Fin n, |Φ_err j ω r c| ≤ δ) ∧ ‖T_err j ω‖ ≤ δ then 1 else 0
  have hprod : StronglyMeasurable[ℱ k] (fun ω ↦ ∏ j ∈ Finset.Ico N k, indStep j ω) :=
    Finset.stronglyMeasurable_fun_prod (Finset.Ico N k) fun j hj ↦ (StronglyMeasurable.ite
      (measurableSet_goodStep (hΓ_meas j (hm₀N.trans (Finset.mem_Ico.mp hj).1))
        (hΦ_meas j (hm₀N.trans (Finset.mem_Ico.mp hj).1))
        (hT_meas j (hm₀N.trans (Finset.mem_Ico.mp hj).1)))
      stronglyMeasurable_const stronglyMeasurable_const).mono (ℱ.mono (Finset.mem_Ico.mp hj).2.le)
  exact ((StronglyMeasurable.ite ((hW_meas N hm₀N).norm.measurableSet_le stronglyMeasurable_const)
    stronglyMeasurable_const stronglyMeasurable_const).mono (ℱ.mono hk)).mul hprod

private lemma stoppedIndicator_zero_or_one {Ω : Type*} {n : ℕ}
    (Γ_err Φ_err : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (T_err W : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (δ : ℝ) (M N k : ℕ) (ω : Ω) :
    stoppedIndicator Γ_err Φ_err T_err W δ M N k ω = 0 ∨
      stoppedIndicator Γ_err Φ_err T_err W δ M N k ω = 1 := by
  classical
  dsimp only [stoppedIndicator]
  have h1 : (if ‖W N ω‖ ≤ (M : ℝ) then (1 : ℝ) else 0) = 0 ∨
      (if ‖W N ω‖ ≤ (M : ℝ) then (1 : ℝ) else 0) = 1 := by split_ifs <;> simp
  have h2 : (∏ j ∈ Finset.Ico N k, if (∀ r c : Fin n, |Γ_err j ω r c| ≤ δ) ∧
          (∀ r c : Fin n, |Φ_err j ω r c| ≤ δ) ∧ ‖T_err j ω‖ ≤ δ then (1 : ℝ) else 0) = 0 ∨
      (∏ j ∈ Finset.Ico N k, if (∀ r c : Fin n, |Γ_err j ω r c| ≤ δ) ∧
          (∀ r c : Fin n, |Φ_err j ω r c| ≤ δ) ∧ ‖T_err j ω‖ ≤ δ then (1 : ℝ) else 0) = 1 :=
    Finset.prod_induction _ (fun x ↦ x = 0 ∨ x = 1)
      (fun a b ha hb ↦ by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp)
      (Or.inr rfl) fun j _ ↦ by split_ifs <;> simp
  rcases h1 with a | a <;> rcases h2 with b | b <;> simp [a, b]

private lemma eventually_integral_stoppedWithRef_norm_sq_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} [NeZero n] {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) {W Z_ref : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {Γ_err Φ_err : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {T_err V : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {m₀ : ℕ}
    (hW_meas : ∀ k ≥ m₀, StronglyMeasurable[ℱ k] (W k))
    (hZ_meas : ∀ k ≥ m₀, StronglyMeasurable[ℱ k] (Z_ref k))
    (hZ_L2 : ∀ k ≥ m₀, MemLp (Z_ref k) 2 P)
    {C_Z : ℝ} (hZ_bdd : ∀ k ≥ m₀, ∫ ω, ‖Z_ref k ω‖ ^ 2 ∂P ≤ C_Z)
    (hΓ_meas : ∀ k ≥ m₀, StronglyMeasurable[ℱ k] (Γ_err k))
    (hΦ_meas : ∀ k ≥ m₀, StronglyMeasurable[ℱ k] (Φ_err k))
    (hT_meas : ∀ k ≥ m₀, StronglyMeasurable[ℱ k] (T_err k))
    (hV_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (V k))
    (hV_L2 : ∀ k, MemLp (V k) 2 P) (hV_cond : ∀ k, P[V k | ℱ k] =ᵐ[P] 0)
    {C_V : ℝ} (hV_bdd : ∀ k, ∫ ω, ‖V k ω‖ ^ 2 ∂P ≤ C_V)
    (hrec : ∀ k ≥ m₀, ∀ ω i, W (k + 1) ω i =
        (1 - (k : ℝ) ^ (-α) * μ i) * W k ω i + (k : ℝ) ^ (-α) * (Γ_err k ω *ᵥ (W k ω).ofLp) i +
          (k : ℝ) ^ (-α / 2) * (Φ_err k ω *ᵥ (V k ω).ofLp) i +
          (k : ℝ) ^ (-α) * (T_err k ω + Γ_err k ω *ᵥ (Z_ref k ω).ofLp) i)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_small : (n : ℝ) * δ ≤ (Finset.univ.inf' Finset.univ_nonempty μ) / 4)
    {N : ℕ} (hN_ge : max m₀ 1 ≤ N)
    (hN_step : ∀ k ≥ N, (k : ℝ) ^ (-α) * (Finset.univ.sup' Finset.univ_nonempty μ) ≤ 1 ∧
      ((Finset.univ.inf' Finset.univ_nonempty μ) / 4) * (k : ℝ) ^ (-α) ≤ 1 / 4) (M : ℕ) :
    let I := stoppedIndicator Γ_err Φ_err T_err W δ M N
    let c : ℝ := (Finset.univ.inf' Finset.univ_nonempty μ) / 4
    let K_const : ℝ := (2 * (1 + c⁻¹) * (1 + (n : ℝ) ^ 2 * C_Z) + (n : ℝ) ^ 2 * C_V) / (3 * c)
    (∀ k ≥ N, StronglyMeasurable[ℱ k] (I k)) ∧ (∀ k ≥ N, MemLp (fun ω ↦ I k ω • W k ω) 2 P) ∧
    (∀ᶠ k in atTop, ∫ ω, ‖I k ω • W k ω‖ ^ 2 ∂P ≤ (K_const + 1) * δ ^ 2) := by
  classical
  intro I c K_const
  have hc_pos : 0 < c := div_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hμ i)
    (by norm_num)
  have hm₀N : m₀ ≤ N := (le_max_left m₀ 1).trans hN_ge
  have h1N : 1 ≤ N := (le_max_right m₀ 1).trans hN_ge
  let indStep : ℕ → Ω → ℝ := fun j ω ↦ if (∀ r c : Fin n, |Γ_err j ω r c| ≤ δ) ∧
      (∀ r c : Fin n, |Φ_err j ω r c| ≤ δ) ∧ ‖T_err j ω‖ ≤ δ then 1 else 0
  have hI_meas := stoppedIndicator_stronglyMeasurable hm₀N hW_meas hΓ_meas hΦ_meas hT_meas δ M
  have h_indStep_meas : ∀ j ≥ N, StronglyMeasurable[ℱ j] (indStep j) := fun j hj ↦
    StronglyMeasurable.ite (measurableSet_goodStep (hΓ_meas j (hm₀N.trans hj))
      (hΦ_meas j (hm₀N.trans hj)) (hT_meas j (hm₀N.trans hj)))
      stronglyMeasurable_const stronglyMeasurable_const
  have hI_nn : ∀ k ω, 0 ≤ I k ω := fun k ω ↦ by
    rcases stoppedIndicator_zero_or_one Γ_err Φ_err T_err W δ M N k ω with h | h <;> simp [I, h]
  have hI_le1 : ∀ k ω, I k ω ≤ 1 := fun k ω ↦ by
    rcases stoppedIndicator_zero_or_one Γ_err Φ_err T_err W δ M N k ω with h | h <;> simp [I, h]
  have hI_sq : ∀ k ω, I k ω * I k ω = I k ω := fun k ω ↦ by
    rcases stoppedIndicator_zero_or_one Γ_err Φ_err T_err W δ M N k ω with h | h <;> simp [I, h]
  have hI_succ : ∀ k ≥ N, ∀ ω, I (k + 1) ω = indStep k ω * I k ω := fun k hk ω ↦ by
    dsimp only [I, stoppedIndicator, indStep]; rw [Finset.prod_Ico_succ_top hk]; ring
  have hindStep_spec : ∀ k ω, (indStep k ω = 1 ∧ (∀ r c : Fin n, |Γ_err k ω r c| ≤ δ) ∧
      (∀ r c : Fin n, |Φ_err k ω r c| ≤ δ) ∧ ‖T_err k ω‖ ≤ δ) ∨ indStep k ω = 0 := fun k ω ↦ by
    by_cases hg : (∀ r c : Fin n, |Γ_err k ω r c| ≤ δ) ∧
        (∀ r c : Fin n, |Φ_err k ω r c| ≤ δ) ∧ ‖T_err k ω‖ ≤ δ
    · exact Or.inl ⟨by dsimp [indStep]; split_ifs; rfl, hg.1, hg.2.1, hg.2.2⟩
    · exact Or.inr (by dsimp [indStep]; split_ifs; rfl)
  let U : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦ I k ω • W k ω
  have hU_meas : ∀ k ≥ N, StronglyMeasurable[ℱ k] (U k) := fun k hk ↦
    (hI_meas k hk).smul (hW_meas k (hm₀N.trans hk))
  have hU_L2 : ∀ k ≥ N, MemLp (U k) 2 P := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base =>
      refine MemLp.of_bound ((hU_meas N le_rfl).mono (ℱ.le N)).aestronglyMeasurable (M : ℝ)
        (ae_of_all _ fun ω ↦ ?_)
      dsimp only [U, I, stoppedIndicator]; rw [Finset.Ico_self, Finset.prod_empty, mul_one]
      split_ifs with hM
      · simpa only [one_smul] using hM
      · simp only [zero_smul, norm_zero, Nat.cast_nonneg]
    | succ k hk ih =>
      exact (stoppedStepWithRef_memLp_and_norm_sq_le hα_pos hμ hm₀N h1N hk
        hZ_meas hZ_L2 hZ_bdd hΓ_meas hΦ_meas hT_meas hV_meas hV_L2 hV_cond
        hV_bdd hrec hδ_pos hδ_small (hN_step k hk) hI_meas h_indStep_meas hU_meas
        (fun _ _ ↦ rfl) hI_nn hI_le1 hI_sq hI_succ (hindStep_spec k) ih).1
  refine ⟨hI_meas, hU_L2, ?_⟩
  let u : ℕ → ℝ := fun k ↦ ∫ ω, ‖U k ω‖ ^ 2 ∂P
  let α_seq : ℕ → ℝ := fun k ↦ 3 * c * (k : ℝ) ^ (-α)
  have hα_nn : ∀ k, 0 ≤ α_seq k := fun k ↦
    mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  have hα_ns : ¬ Summable α_seq := by
    dsimp only [α_seq]; rw [summable_mul_left_iff (by positivity), Real.summable_nat_rpow]; linarith
  have hα_tendsto : Tendsto α_seq atTop (𝓝 0) := by
    have h0 := ((tendsto_rpow_neg_atTop hα_pos).comp tendsto_natCast_atTop_atTop).const_mul (3 * c)
    rw [mul_zero] at h0; exact h0
  have hα_le1 : ∀ᶠ k in atTop, α_seq k ≤ 1 :=
    (hα_tendsto.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  let w : ℕ → ℝ := fun k ↦ max (u k - K_const * δ ^ 2) 0
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ le_max_right _ _
  have hw_rec : ∀ᶠ k in atTop, w (k + 1) ≤ (1 - α_seq k) * w k + α_seq k * 0 + 0 := by
    filter_upwards [eventually_ge_atTop N, hα_le1] with k hk hα1
    have hrec_u : u (k + 1) ≤ (1 - α_seq k) * u k + α_seq k * (K_const * δ ^ 2) :=
      (stoppedStepWithRef_memLp_and_norm_sq_le hα_pos hμ hm₀N h1N hk
        hZ_meas hZ_L2 hZ_bdd hΓ_meas hΦ_meas hT_meas hV_meas hV_L2 hV_cond
        hV_bdd hrec hδ_pos hδ_small (hN_step k hk) hI_meas h_indStep_meas hU_meas
        (fun _ _ ↦ rfl) hI_nn hI_le1 hI_sq hI_succ (hindStep_spec k) (hU_L2 k hk)).2
    have hsub_nn : 0 ≤ 1 - α_seq k := sub_nonneg.mpr hα1
    have hle := mul_le_mul_of_nonneg_left (le_max_left (u k - K_const * δ ^ 2) 0) hsub_nn
    rw [mul_zero, add_zero, add_zero]; exact max_le (by linarith) (mul_nonneg hsub_nn (hw_nn k))
  have hw_tendsto : Tendsto w atTop (𝓝 0) := tendsto_zero_of_contraction_perturbation
    hw_nn hα_nn (fun _ ↦ le_rfl) hα_ns hα_le1 tendsto_const_nhds summable_zero hw_rec
  filter_upwards [hw_tendsto.eventually (gt_mem_nhds (sq_pos_of_pos hδ_pos))] with k hk
  have hle : u k - K_const * δ ^ 2 ≤ w k := le_max_left _ _; dsimp only [u] at hle; linarith

/-- **Previsible stopping-time $L^2$ stability with bounded reference process**: on a probability
space `(Ω, mΩ, P)` with filtration `ℱ : Filtration ℕ mΩ`, let `0 < α ≤ 1`, `μ : Fin n → ℝ` with
`∀ i, 0 < μ i`, and let `W, Z_ref, Γ_err, Φ_err, T_err, V` be `ℱ`-adapted processes (with `V` a
square-integrable martingale difference sequence having uniformly bounded second moments and
`Z_ref` uniformly bounded in `L²`) satisfying for `k ≥ m₀`
`W (k + 1) ω i = (1 - k^{-α} * μ i) * W k ω i + k^{-α} * (Γ_err k ω *ᵥ W k ω) i +
  k^{-α/2} * (Φ_err k ω *ᵥ V k ω) i + k^{-α} * (T_err k ω + Γ_err k ω *ᵥ Z_ref k ω) i`.
If `Γ_err k → 0`, `Φ_err k → 0`, and `T_err k → 0` `P`-a.e., then `W k → 0` in probability. -/
theorem tendstoInMeasure_sub_of_linearized_recursion_withRef
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) {W Z_ref : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {Γ_err Φ_err : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {T_err V : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {m₀ : ℕ}
    (hW_meas : ∀ k ≥ m₀, StronglyMeasurable[ℱ k] (W k))
    (hZ_meas : ∀ k ≥ m₀, StronglyMeasurable[ℱ k] (Z_ref k))
    (hZ_L2 : ∀ k ≥ m₀, MemLp (Z_ref k) 2 P)
    (hZ_bdd : ∃ C_Z : ℝ, ∀ k ≥ m₀, ∫ ω, ‖Z_ref k ω‖ ^ 2 ∂P ≤ C_Z)
    (hΓ_meas : ∀ k ≥ m₀, StronglyMeasurable[ℱ k] (Γ_err k))
    (hΦ_meas : ∀ k ≥ m₀, StronglyMeasurable[ℱ k] (Φ_err k))
    (hT_meas : ∀ k ≥ m₀, StronglyMeasurable[ℱ k] (T_err k))
    (hV_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (V k))
    (hV_L2 : ∀ k, MemLp (V k) 2 P) (hV_cond : ∀ k, P[V k | ℱ k] =ᵐ[P] 0)
    (hV_bdd : ∃ C_V : ℝ, ∀ k, ∫ ω, ‖V k ω‖ ^ 2 ∂P ≤ C_V)
    (hrec : ∀ k ≥ m₀, ∀ ω i, W (k + 1) ω i =
        (1 - (k : ℝ) ^ (-α) * μ i) * W k ω i + (k : ℝ) ^ (-α) * (Γ_err k ω *ᵥ (W k ω).ofLp) i +
          (k : ℝ) ^ (-α / 2) * (Φ_err k ω *ᵥ (V k ω).ofLp) i +
          (k : ℝ) ^ (-α) * (T_err k ω + Γ_err k ω *ᵥ (Z_ref k ω).ofLp) i)
    (hΓ_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Γ_err k ω) atTop (𝓝 0))
    (hΦ_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Φ_err k ω) atTop (𝓝 0))
    (hT_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ T_err k ω) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun k ↦ P.real {ω | ε ≤ ‖W k ω‖}) atTop (𝓝 0) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · intro ε hε
    simp_rw [show ∀ k, {ω | ε ≤ ‖W k ω‖} = ∅ from fun k ↦ by
      ext ω; simp only [Set.mem_ofPred_eq, Subsingleton.elim (W k ω) 0, norm_zero,
        Set.mem_empty_iff_false, iff_false, not_le]; exact hε, measureReal_empty]
    exact tendsto_const_nhds
  · have : NeZero n := ⟨hn⟩
    obtain ⟨C_Z_raw, hZ_bdd_raw⟩ := hZ_bdd
    obtain ⟨C_V_raw, hV_bdd_raw⟩ := hV_bdd
    let C_Z : ℝ := max C_Z_raw 0; have hC_Z_nn : 0 ≤ C_Z := le_max_right _ _
    have hZ_bdd' : ∀ k ≥ m₀, ∫ ω, ‖Z_ref k ω‖ ^ 2 ∂P ≤ C_Z :=
      fun k hk ↦ (hZ_bdd_raw k hk).trans (le_max_left _ _)
    let C_V : ℝ := max C_V_raw 0; have hC_V_nn : 0 ≤ C_V := le_max_right _ _
    have hV_bdd' : ∀ k, ∫ ω, ‖V k ω‖ ^ 2 ∂P ≤ C_V := fun k ↦ (hV_bdd_raw k).trans (le_max_left _ _)
    let μ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty μ
    let μ_max : ℝ := Finset.univ.sup' Finset.univ_nonempty μ
    have hc_pos : 0 < μ_min / 4 :=
      div_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hμ i) (by norm_num)
    let c : ℝ := μ_min / 4
    let K_const : ℝ := (2 * (1 + c⁻¹) * (1 + (n : ℝ) ^ 2 * C_Z) + (n : ℝ) ^ 2 * C_V) / (3 * c)
    have hK_nn : 0 ≤ K_const := by dsimp only [K_const]; positivity
    intro ε hε; rw [Metric.tendsto_atTop]; intro η_raw hη_raw
    let η : ℝ := η_raw / 4; have hη_pos : 0 < η := by positivity
    let δ : ℝ := min (c / (n : ℝ)) (Real.sqrt (η * ε ^ 2 / (K_const + 1)))
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hδ_pos : 0 < δ := lt_min (div_pos hc_pos hn_pos)
      (Real.sqrt_pos.mpr (div_pos (mul_pos hη_pos (sq_pos_of_pos hε)) (by positivity)))
    have hδ_small : (n : ℝ) * δ ≤ c :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hn_pos.le).trans_eq
        (mul_div_cancel₀ c hn_pos.ne')
    have hδ_var : (K_const + 1) * δ ^ 2 ≤ η * ε ^ 2 := by
      have h1 : δ ^ 2 ≤ Real.sqrt (η * ε ^ 2 / (K_const + 1)) ^ 2 :=
        pow_le_pow_left₀ hδ_pos.le (min_le_right _ _) 2
      rw [Real.sq_sqrt (by positivity)] at h1
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity))
    let goodStep : ℕ → Ω → Prop := fun j ω ↦ (∀ r c' : Fin n, |Γ_err j ω r c'| ≤ δ) ∧
      (∀ r c' : Fin n, |Φ_err j ω r c'| ≤ δ) ∧ ‖T_err j ω‖ ≤ δ
    let B : ℕ → Set Ω := fun N ↦ (⋂ j ≥ N, {ω | goodStep j ω})ᶜ
    have hB_meas : ∀ N ≥ m₀, NullMeasurableSet (B N) P := fun N hN ↦
      (NullMeasurableSet.iInter fun j ↦ NullMeasurableSet.iInter fun hj ↦
        (ℱ.le j _ (measurableSet_goodStep (hΓ_meas j (hN.trans hj))
          (hΦ_meas j (hN.trans hj)) (hT_meas j (hN.trans hj)))).nullMeasurableSet).compl
    have hB_anti : Antitone B := fun N₁ N₂ h12 ω hω hgood ↦
      hω (Set.mem_iInter₂.mpr fun j hj ↦ Set.mem_iInter₂.mp hgood j (h12.trans hj))
    have hB_inter : P (⋂ k : ℕ, B (k + m₀)) = 0 := by
      refine measure_mono_null (s := ⋂ k : ℕ, B (k + m₀))
        (t := {ω | ¬ (Tendsto (fun k ↦ Γ_err k ω) atTop (𝓝 0) ∧
          Tendsto (fun k ↦ Φ_err k ω) atTop (𝓝 0) ∧
          Tendsto (fun k ↦ T_err k ω) atTop (𝓝 0))}) ?_ (ae_iff.mp (hΓ_ae.and (hΦ_ae.and hT_ae)))
      rintro ω hω ⟨hΓ, hΦ, hT⟩
      have hmat_ev : ∀ M_seq : ℕ → Matrix (Fin n) (Fin n) ℝ,
          Tendsto M_seq atTop (𝓝 0) → ∀ᶠ j in atTop, ∀ r c' : Fin n, |M_seq j r c'| ≤ δ := by
        intro M_seq hM; rw [eventually_all]; intro r; rw [eventually_all]; intro c'
        have hrc : Tendsto (fun k ↦ M_seq k r c') atTop
            (𝓝 ((0 : Matrix (Fin n) (Fin n) ℝ) r c')) := ((continuous_apply c').comp
            (continuous_apply r :
              Continuous fun A : Fin n → Fin n → ℝ ↦ A r)).continuousAt.tendsto.comp hM
        rw [Matrix.zero_apply] at hrc
        exact (eventually_atTop.mpr (Metric.tendsto_atTop.mp hrc δ hδ_pos)).mono fun j hj ↦ by
          simpa only [Real.dist_eq, sub_zero] using hj.le
      have hT_ev : ∀ᶠ j in atTop, ‖T_err j ω‖ ≤ δ :=
        (eventually_atTop.mpr (Metric.tendsto_atTop.mp hT δ hδ_pos)).mono fun j hj ↦ by
          simpa only [dist_zero_right] using hj.le
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
        ((hmat_ev (fun k ↦ Γ_err k ω) hΓ).and ((hmat_ev (fun k ↦ Φ_err k ω) hΦ).and hT_ev))
      exact (Set.mem_iInter.mp hω N₁) (Set.mem_iInter₂.mpr fun j hj ↦ hN₁ j (by omega))
    have hB_lim : Tendsto (fun k ↦ P.real (B (k + m₀))) atTop (𝓝 0) := by
      have hlim_enn : Tendsto (fun k ↦ P (B (k + m₀))) atTop (𝓝 0) :=
        hB_inter ▸ tendsto_measure_iInter_atTop (fun k ↦ hB_meas (k + m₀) (by omega))
          (fun i j hij ↦ hB_anti (by omega)) ⟨0, measure_ne_top P _⟩
      simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim_enn
    have hrpow_zero : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-α)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hα_pos).comp tendsto_natCast_atTop_atTop
    have hstep1 : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (-α) * μ_max ≤ 1 := by
      rcases le_or_gt μ_max 0 with hμ_le | _
      · exact Eventually.of_forall fun k ↦
          (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (Nat.cast_nonneg k) _) hμ_le).trans
            zero_le_one
      · exact ((hrpow_zero.const_mul μ_max).eventually
          (gt_mem_nhds (by norm_num : μ_max * 0 < 1))).mono fun k hk ↦ by rw [mul_comm]; exact hk.le
    have hstep2 : ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ (-α) ≤ 1 / 4 :=
      ((hrpow_zero.const_mul c).eventually (gt_mem_nhds (by norm_num : c * 0 < 1 / 4))).mono
        fun _ hk ↦ hk.le
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((hB_lim.eventually (gt_mem_nhds hη_pos)).and
      (hstep1.and hstep2))
    let N : ℕ := max (K₀ + m₀) 1; have hN_ge : max m₀ 1 ≤ N := max_le (by omega) (le_max_right _ _)
    have hN_step : ∀ k ≥ N, (k : ℝ) ^ (-α) * μ_max ≤ 1 ∧ c * (k : ℝ) ^ (-α) ≤ 1 / 4 :=
      fun k hk ↦ (hK₀ k (by omega)).2
    have hBN_le : P.real (B N) ≤ η :=
      (measureReal_mono (hB_anti (le_max_left (K₀ + m₀) 1))).trans (hK₀ K₀ le_rfl).1.le
    let F_set : ℕ → Set Ω := fun M ↦ {ω | (M : ℝ) < ‖W N ω‖}
    have hF_lim : Tendsto (fun M ↦ P.real (F_set M)) atTop (𝓝 0) := by
      have hlim_enn : Tendsto (fun M ↦ P (F_set M)) atTop (𝓝 0) := by
        rw [← measure_empty (μ := P), ← show (⋂ M : ℕ, F_set M) = ∅ by
          ext ω; simp only [Set.mem_iInter, F_set, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_forall, not_lt]; exact exists_nat_ge ‖W N ω‖]
        exact tendsto_measure_iInter_atTop (fun M ↦ (ℱ.le N _ ((stronglyMeasurable_const :
          StronglyMeasurable[ℱ N] fun _ ↦ (M : ℝ)).measurableSet_lt
            (hW_meas N ((le_max_left m₀ 1).trans hN_ge)).norm)).nullMeasurableSet)
          (fun M₁ M₂ h12 ω (hω : (M₂ : ℝ) < ‖W N ω‖) ↦ (Nat.cast_le.mpr h12).trans_lt hω)
          ⟨0, measure_ne_top P _⟩
      simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim_enn
    obtain ⟨M, hM_le⟩ := (hF_lim.eventually (gt_mem_nhds hη_pos)).exists
    obtain ⟨hI_meas, hU_L2, hU_ev⟩ := eventually_integral_stoppedWithRef_norm_sq_le
      hα_pos hα_le hμ hW_meas hZ_meas hZ_L2 hZ_bdd' hΓ_meas hΦ_meas hT_meas
      hV_meas hV_L2 hV_cond hV_bdd' hrec hδ_pos hδ_small hN_ge hN_step M
    let I := stoppedIndicator Γ_err Φ_err T_err W δ M N
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hU_ev.and (eventually_ge_atTop N))
    refine ⟨K₁, fun k hk ↦ ?_⟩; obtain ⟨hUk_int_le, hkN⟩ := hK₁ k hk
    have hsub : {ω | ε ≤ ‖W k ω‖} ⊆ B N ∪ F_set M ∪ {ω | ε ≤ ‖I k ω • W k ω‖} := by
      intro ω hω; by_cases hBN : ω ∈ B N
      · exact Or.inl (Or.inl hBN)
      · by_cases hFM : ω ∈ F_set M
        · exact Or.inl (Or.inr hFM)
        · refine Or.inr ?_
          have hgood_all : ∀ j ≥ N, goodStep j ω := by simpa [B] using hBN
          have hI1 : I k ω = 1 := by
            dsimp only [I, stoppedIndicator]
            rw [ite_eq_left (not_lt.mp hFM), Finset.prod_eq_one fun j hj ↦
              ite_eq_left (hgood_all j (Finset.mem_Ico.mp hj).1), mul_one]
          have hω' : ε ≤ ‖W k ω‖ := hω; simpa [hI1] using hω'
    have hmarkov : P.real {ω | ε ≤ ‖I k ω • W k ω‖} ≤ η := by
      let S_k : Set Ω := {ω | ε ≤ ‖I k ω • W k ω‖}
      have hS_meas : MeasurableSet S_k := ℱ.le k _ ((stronglyMeasurable_const :
        StronglyMeasurable[ℱ k] fun _ ↦ ε).measurableSet_le
          ((hI_meas k hkN).smul (hW_meas k (((le_max_left m₀ 1).trans hN_ge).trans hkN))).norm)
      have hle_int := integral_mono ((integrable_const (ε ^ 2)).indicator hS_meas)
        (hU_L2 k hkN).norm.integrable_sq fun ω ↦ by
          rw [Set.indicator_apply]; split_ifs with hmem
          · exact pow_le_pow_left₀ hε.le hmem 2
          · exact sq_nonneg _
      rw [integral_indicator_const _ hS_meas, smul_eq_mul, mul_comm] at hle_int
      exact le_of_mul_le_mul_left (hle_int.trans (hUk_int_le.trans (by linarith [hδ_var])))
        (sq_pos_of_pos hε)
    have hmeas_union : P.real {ω | ε ≤ ‖W k ω‖} ≤
        P.real (B N) + P.real (F_set M) + P.real {ω | ε ≤ ‖I k ω • W k ω‖} :=
      (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) le_rfl))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (measureReal_nonneg (μ := P))]
    linarith [show η = η_raw / 4 from rfl]

/-- **Previsible stopping-time $L^2$ stability for homogeneous linearized recursions**:
specialization of `ProbabilityTheory.tendstoInMeasure_sub_of_linearized_recursion_withRef` to
`Z_ref = 0`. -/
theorem tendstoInMeasure_sub_of_linearized_recursion
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) {W : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {Γ_err Φ_err : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {T_err V : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {m₀ : ℕ}
    (hW_meas : ∀ k ≥ m₀, StronglyMeasurable[ℱ k] (W k))
    (hΓ_meas : ∀ k ≥ m₀, StronglyMeasurable[ℱ k] (Γ_err k))
    (hΦ_meas : ∀ k ≥ m₀, StronglyMeasurable[ℱ k] (Φ_err k))
    (hT_meas : ∀ k ≥ m₀, StronglyMeasurable[ℱ k] (T_err k))
    (hV_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (V k))
    (hV_L2 : ∀ k, MemLp (V k) 2 P) (hV_cond : ∀ k, P[V k | ℱ k] =ᵐ[P] 0)
    (hV_bdd : ∃ C_V : ℝ, ∀ k, ∫ ω, ‖V k ω‖ ^ 2 ∂P ≤ C_V)
    (hrec : ∀ k ≥ m₀, ∀ ω i, W (k + 1) ω i =
        (1 - (k : ℝ) ^ (-α) * μ i) * W k ω i + (k : ℝ) ^ (-α) * (Γ_err k ω *ᵥ (W k ω).ofLp) i +
          (k : ℝ) ^ (-α / 2) * (Φ_err k ω *ᵥ (V k ω).ofLp) i + (k : ℝ) ^ (-α) * T_err k ω i)
    (hΓ_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Γ_err k ω) atTop (𝓝 0))
    (hΦ_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Φ_err k ω) atTop (𝓝 0))
    (hT_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ T_err k ω) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun k ↦ P.real {ω | ε ≤ ‖W k ω‖}) atTop (𝓝 0) :=
  tendstoInMeasure_sub_of_linearized_recursion_withRef hα_pos hα_le hμ hW_meas
    (fun _ _ ↦ stronglyMeasurable_zero) (fun _ _ ↦ MemLp.zero) ⟨0, fun _ _ ↦ by simp⟩
    hΓ_meas hΦ_meas hT_meas hV_meas hV_L2 hV_cond hV_bdd
    (fun k hk ω i ↦ by simpa using hrec k hk ω i) hΓ_ae hΦ_ae hT_ae

/-- **Slutsky transfer across linearized stochastic approximation recursions with reference**:
if `Z k → Y` in distribution in `EuclideanSpace ℝ (Fin n)` and `W k ω := X k ω - Z k ω`
satisfies the hypotheses of
`ProbabilityTheory.tendstoInMeasure_sub_of_linearized_recursion_withRef`, then `X k → Y` in
distribution. -/
theorem tendstoInDistribution_of_linearized_recursion_withRef
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ : Filtration ℕ mΩ} {n : ℕ} {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) {X Z Z_ref : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {Y : Ω' → EuclideanSpace ℝ (Fin n)} {Γ_err Φ_err : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {T_err V : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {m₀ : ℕ}
    (hX_aemeas : ∀ k, AEMeasurable (X k) P)
    (hXZ_meas : ∀ k ≥ m₀, StronglyMeasurable[ℱ k] (fun ω ↦ X k ω - Z k ω))
    (hZ_meas : ∀ k ≥ m₀, StronglyMeasurable[ℱ k] (Z_ref k))
    (hZ_L2 : ∀ k ≥ m₀, MemLp (Z_ref k) 2 P)
    (hZ_bdd : ∃ C_Z : ℝ, ∀ k ≥ m₀, ∫ ω, ‖Z_ref k ω‖ ^ 2 ∂P ≤ C_Z)
    (hΓ_meas : ∀ k ≥ m₀, StronglyMeasurable[ℱ k] (Γ_err k))
    (hΦ_meas : ∀ k ≥ m₀, StronglyMeasurable[ℱ k] (Φ_err k))
    (hT_meas : ∀ k ≥ m₀, StronglyMeasurable[ℱ k] (T_err k))
    (hV_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (V k))
    (hV_L2 : ∀ k, MemLp (V k) 2 P) (hV_cond : ∀ k, P[V k | ℱ k] =ᵐ[P] 0)
    (hV_bdd : ∃ C_V : ℝ, ∀ k, ∫ ω, ‖V k ω‖ ^ 2 ∂P ≤ C_V)
    (hrec : ∀ k ≥ m₀, ∀ ω i, (X (k + 1) ω - Z (k + 1) ω) i =
        (1 - (k : ℝ) ^ (-α) * μ i) * (X k ω - Z k ω) i +
          (k : ℝ) ^ (-α) * (Γ_err k ω *ᵥ (X k ω - Z k ω).ofLp) i +
          (k : ℝ) ^ (-α / 2) * (Φ_err k ω *ᵥ (V k ω).ofLp) i +
          (k : ℝ) ^ (-α) * (T_err k ω + Γ_err k ω *ᵥ (Z_ref k ω).ofLp) i)
    (hΓ_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Γ_err k ω) atTop (𝓝 0))
    (hΦ_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Φ_err k ω) atTop (𝓝 0))
    (hT_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ T_err k ω) atTop (𝓝 0))
    (hZY : TendstoInDistribution Z atTop Y (fun _ ↦ P) P') :
    TendstoInDistribution X atTop Y (fun _ ↦ P) P' :=
  tendstoInDistribution_of_tendsto_measure_dist_ge hZY hX_aemeas fun ε hε ↦ by
    simpa only [dist_eq_norm] using tendstoInMeasure_sub_of_linearized_recursion_withRef hα_pos
      hα_le hμ hXZ_meas hZ_meas hZ_L2 hZ_bdd hΓ_meas hΦ_meas hT_meas hV_meas hV_L2 hV_cond hV_bdd
      hrec hΓ_ae hΦ_ae hT_ae ε hε

/-- **Slutsky transfer across homogeneous linearized stochastic approximation recursions**:
if `Z k → Y` in distribution in `EuclideanSpace ℝ (Fin n)` and `W k ω := X k ω - Z k ω`
satisfies the hypotheses of `ProbabilityTheory.tendstoInMeasure_sub_of_linearized_recursion`,
then `X k → Y` in distribution. -/
theorem tendstoInDistribution_of_linearized_recursion
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ : Filtration ℕ mΩ} {n : ℕ} {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) {X Z : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {Y : Ω' → EuclideanSpace ℝ (Fin n)} {Γ_err Φ_err : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {T_err V : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {m₀ : ℕ}
    (hX_aemeas : ∀ k, AEMeasurable (X k) P)
    (hXZ_meas : ∀ k ≥ m₀, StronglyMeasurable[ℱ k] (fun ω ↦ X k ω - Z k ω))
    (hΓ_meas : ∀ k ≥ m₀, StronglyMeasurable[ℱ k] (Γ_err k))
    (hΦ_meas : ∀ k ≥ m₀, StronglyMeasurable[ℱ k] (Φ_err k))
    (hT_meas : ∀ k ≥ m₀, StronglyMeasurable[ℱ k] (T_err k))
    (hV_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (V k))
    (hV_L2 : ∀ k, MemLp (V k) 2 P) (hV_cond : ∀ k, P[V k | ℱ k] =ᵐ[P] 0)
    (hV_bdd : ∃ C_V : ℝ, ∀ k, ∫ ω, ‖V k ω‖ ^ 2 ∂P ≤ C_V)
    (hrec : ∀ k ≥ m₀, ∀ ω i, (X (k + 1) ω - Z (k + 1) ω) i =
        (1 - (k : ℝ) ^ (-α) * μ i) * (X k ω - Z k ω) i +
          (k : ℝ) ^ (-α) * (Γ_err k ω *ᵥ (X k ω - Z k ω).ofLp) i +
          (k : ℝ) ^ (-α / 2) * (Φ_err k ω *ᵥ (V k ω).ofLp) i + (k : ℝ) ^ (-α) * T_err k ω i)
    (hΓ_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Γ_err k ω) atTop (𝓝 0))
    (hΦ_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Φ_err k ω) atTop (𝓝 0))
    (hT_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ T_err k ω) atTop (𝓝 0))
    (hZY : TendstoInDistribution Z atTop Y (fun _ ↦ P) P') :
    TendstoInDistribution X atTop Y (fun _ ↦ P) P' :=
  tendstoInDistribution_of_tendsto_measure_dist_ge hZY hX_aemeas fun ε hε ↦ by
    simpa only [dist_eq_norm] using tendstoInMeasure_sub_of_linearized_recursion hα_pos hα_le hμ
      hXZ_meas hΓ_meas hΦ_meas hT_meas hV_meas hV_L2 hV_cond hV_bdd hrec hΓ_ae hΦ_ae hT_ae ε hε

end LinearizedRecursionStability

/-! ### 2. Nontrivial `[Nontrivial]` Perturbation Witnesses -/

section Witnesses

private noncomputable def fairCoinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private noncomputable def fairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_fairCoinMeasure : IsProbabilityMeasure fairCoinMeasure where
  measure_univ := by
    simp only [fairCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private noncomputable def e2Basis0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

private noncomputable def e2Basis1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

private lemma toLp_fin2_eq_smul (a b : ℝ) :
    (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) = a • e2Basis0 + b • e2Basis1 := by
  ext i; fin_cases i <;> simp [e2Basis0, e2Basis1]

private lemma tendsto_toLp_fin2 {α : Type*} {l : Filter α} {f g : α → ℝ} {a b : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun x ↦ (WithLp.toLp 2 ![f x, g x] : EuclideanSpace ℝ (Fin 2))) l
      (𝓝 (WithLp.toLp 2 ![a, b])) := by
  simp_rw [toLp_fin2_eq_smul]; exact (hf.smul_const e2Basis0).add (hg.smul_const e2Basis1)

private noncomputable def rademacherVec : ℕ → Bool → EuclideanSpace ℝ (Fin 2)
  | 0, true => WithLp.toLp 2 ![1, -1]
  | 0, false => WithLp.toLp 2 ![-1, 1]
  | _ + 1, _ => 0

private noncomputable def linWitnessW (μ : Fin 2 → ℝ)
    (Γ Φ : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℝ) (T V : ℕ → Bool → EuclideanSpace ℝ (Fin 2)) :
    ℕ → Bool → EuclideanSpace ℝ (Fin 2)
  | 0, _ => 0
  | k + 1, b => WithLp.toLp 2 fun i ↦
      (1 - (k : ℝ) ^ (-1 : ℝ) * μ i) * linWitnessW μ Γ Φ T V k b i +
        (k : ℝ) ^ (-1 : ℝ) * (Γ k b *ᵥ (linWitnessW μ Γ Φ T V k b).ofLp) i +
        (k : ℝ) ^ (-1 / 2 : ℝ) * (Φ k b *ᵥ (V k b).ofLp) i + (k : ℝ) ^ (-1 : ℝ) * T k b i

/-- **Positive and sharpness witnesses for `tendstoInMeasure_sub_of_linearized_recursion` on
`EuclideanSpace ℝ (Fin 2)`**:
1. Over the fair-coin space `Bool`, with nontrivial Rademacher martingale differences `V`,
   anisotropic contraction rates `μ = (1/2, 1/3)`, and `O(1/k)` vanishing perturbations
   `Γ_err, Φ_err, T_err`, the linearized recursion process `W` is nontrivial (`W 2 ≠ 0`) and
   converges to `0` in probability.
2. Replacing `T_err` by the non-vanishing unit bias `(1, 0)` preserves the exact linearized
   recursion for `k ≥ 1`, yet `P.real {ω | 1/2 ≤ ‖W_bad k ω‖} = 1` for every `k`. -/
theorem exists_tendstoInMeasure_sub_of_linearized_recursion_and_not :
    (∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (μ : Fin 2 → ℝ) (W : ℕ → Bool → EuclideanSpace ℝ (Fin 2))
      (Γ_err Φ_err : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℝ)
      (T_err V : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧ (∀ i, 0 < μ i) ∧ W 2 true ≠ 0 ∧
      (∀ k, StronglyMeasurable[ℱ k] (W k)) ∧ (∀ k, StronglyMeasurable[ℱ k] (Γ_err k)) ∧
      (∀ k, StronglyMeasurable[ℱ k] (Φ_err k)) ∧ (∀ k, StronglyMeasurable[ℱ k] (T_err k)) ∧
      (∀ k, StronglyMeasurable[ℱ (k + 1)] (V k)) ∧
      (∀ k, MemLp (V k) 2 P) ∧ (∀ k, P[V k | ℱ k] =ᵐ[P] 0) ∧
      (∃ C_V : ℝ, ∀ k, ∫ ω, ‖V k ω‖ ^ 2 ∂P ≤ C_V) ∧ (∀ k ≥ 1, ∀ ω i,
        W (k + 1) ω i = (1 - (k : ℝ) ^ (-1 : ℝ) * μ i) * W k ω i +
            (k : ℝ) ^ (-1 : ℝ) * (Γ_err k ω *ᵥ (W k ω).ofLp) i +
            (k : ℝ) ^ (-1 / 2 : ℝ) * (Φ_err k ω *ᵥ (V k ω).ofLp) i +
            (k : ℝ) ^ (-1 : ℝ) * T_err k ω i) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ Γ_err k ω) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ Φ_err k ω) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ T_err k ω) atTop (𝓝 0)) ∧
      (∀ ε > 0, Tendsto (fun k ↦ P.real {ω | ε ≤ ‖W k ω‖}) atTop (𝓝 0))) ∧
    (∃ (P : Measure Bool) (μ : Fin 2 → ℝ) (W_bad : ℕ → Bool → EuclideanSpace ℝ (Fin 2))
      (Γ_bad Φ_bad : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℝ)
      (T_bad V_bad : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧ (∀ i, 0 < μ i) ∧ (∀ k ≥ 1, ∀ ω i,
        W_bad (k + 1) ω i = (1 - (k : ℝ) ^ (-1 : ℝ) * μ i) * W_bad k ω i +
            (k : ℝ) ^ (-1 : ℝ) * (Γ_bad k ω *ᵥ (W_bad k ω).ofLp) i +
            (k : ℝ) ^ (-1 / 2 : ℝ) * (Φ_bad k ω *ᵥ (V_bad k ω).ofLp) i +
            (k : ℝ) ^ (-1 : ℝ) * T_bad k ω i) ∧
      ¬ (∀ᵐ ω ∂P, Tendsto (fun k ↦ T_bad k ω) atTop (𝓝 0)) ∧
      ∀ k, P.real {ω | (1 / 2 : ℝ) ≤ ‖W_bad k ω‖} = 1) := by
  let : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  let μ : Fin 2 → ℝ := ![1 / 2, 1 / 3]; let Γ_err : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k _ ↦ (1 / ((k : ℝ) + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let T_err : ℕ → Bool → EuclideanSpace ℝ (Fin 2) :=
    fun k _ ↦ WithLp.toLp 2 ![1 / ((k : ℝ) + 1), -1 / ((k : ℝ) + 1)]
  let W := linWitnessW μ Γ_err Γ_err T_err rademacherVec
  have hμ : ∀ i : Fin 2, 0 < μ i := fun i ↦ by fin_cases i <;> norm_num [μ]
  have hW_eq_bool : ∀ k, W k false = W k true := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      ext i; dsimp only [W, linWitnessW] at ih ⊢; rw [ih]
      cases k with
      | zero => simp [rademacherVec, Γ_err, T_err]
      | succ m => simp [rademacherVec, Γ_err, T_err]
  have hW_const : ∀ k, StronglyMeasurable[fairCoinFiltration k] (W k) := fun k ↦
    (show W k = fun _ ↦ W k true from funext fun b ↦ by cases b <;> [exact hW_eq_bool k; rfl]) ▸
      stronglyMeasurable_const
  have hV_meas : ∀ k, StronglyMeasurable[fairCoinFiltration (k + 1)] (rademacherVec k) :=
    fun k ↦ (@Measurable.of_discrete Bool _ ⊤ _ _ _).stronglyMeasurable
  have hV_L2 : ∀ k, MemLp (rademacherVec k) 2 fairCoinMeasure := fun k ↦
    MemLp.of_bound ((hV_meas k).mono (fairCoinFiltration.le (k + 1))).aestronglyMeasurable 2
      (ae_of_all _ fun b ↦ by
        cases k with
        | zero =>
          cases b
          · rw [EuclideanSpace.norm_eq]; simp [rademacherVec, Fin.sum_univ_two]; norm_num
          · rw [EuclideanSpace.norm_eq]; simp [rademacherVec, Fin.sum_univ_two]; norm_num
        | succ m => simp [rademacherVec])
  have hV_cond :
      ∀ k, fairCoinMeasure[rademacherVec k | fairCoinFiltration k] =ᵐ[fairCoinMeasure] 0 :=
    fun k ↦ by
      cases k with
      | zero =>
        change fairCoinMeasure[rademacherVec 0 | ⊥] =ᵐ[fairCoinMeasure] 0
        rw [condExp_bot]; refine ae_of_all _ fun _ ↦ ?_
        rw [fairCoinMeasure, integral_add_measure
            (Integrable.smul_measure Integrable.of_finite (by simp))
            (Integrable.smul_measure Integrable.of_finite (by simp)),
          integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
        ext i; fin_cases i <;> simp [rademacherVec, ENNReal.toReal_inv]
      | succ m => rw [show rademacherVec (m + 1) = 0 from rfl, condExp_zero]
  have hV_bdd : ∃ C_V : ℝ, ∀ k, ∫ ω, ‖rademacherVec k ω‖ ^ 2 ∂fairCoinMeasure ≤ C_V :=
    ⟨4, fun k ↦ (integral_mono (hV_L2 k).norm.integrable_sq (integrable_const 4) fun b ↦ by
      cases k with
      | zero =>
        cases b
        · rw [EuclideanSpace.norm_sq_eq]; simp [rademacherVec, Fin.sum_univ_two]; norm_num
        · rw [EuclideanSpace.norm_sq_eq]; simp [rademacherVec, Fin.sum_univ_two]; norm_num
      | succ m => simp [rademacherVec]).trans_eq
        (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])⟩
  have hrec : ∀ k ≥ 1, ∀ ω i, W (k + 1) ω i = (1 - (k : ℝ) ^ (-1 : ℝ) * μ i) * W k ω i +
      (k : ℝ) ^ (-1 : ℝ) * (Γ_err k ω *ᵥ (W k ω).ofLp) i +
      (k : ℝ) ^ (-1 / 2 : ℝ) * (Γ_err k ω *ᵥ (rademacherVec k ω).ofLp) i +
      (k : ℝ) ^ (-1 : ℝ) * T_err k ω i := fun k _ ω i ↦ rfl
  have hinv_tendsto : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hΓ_ae : ∀ᵐ ω ∂fairCoinMeasure, Tendsto (fun k ↦ Γ_err k ω) atTop (𝓝 0) :=
    ae_of_all _ fun _ ↦ by
      simpa only [zero_smul] using hinv_tendsto.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hT_ae : ∀ᵐ ω ∂fairCoinMeasure, Tendsto (fun k ↦ T_err k ω) atTop (𝓝 0) :=
    ae_of_all _ fun _ ↦
      (show (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 by
        ext i; fin_cases i <;> simp) ▸
        tendsto_toLp_fin2 hinv_tendsto (by simpa only [neg_div, neg_zero] using hinv_tendsto.neg)
  have hW_prob := tendstoInMeasure_sub_of_linearized_recursion (P := fairCoinMeasure)
    (ℱ := fairCoinFiltration) zero_lt_one le_rfl hμ (fun k _ ↦ hW_const k)
    (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ ↦ stronglyMeasurable_const) hV_meas hV_L2 hV_cond hV_bdd hrec hΓ_ae hΓ_ae hT_ae
  have hW2_ne : W 2 true ≠ 0 := fun h0 ↦ by
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    dsimp only [W, linWitnessW, Γ_err, T_err, rademacherVec] at hcoord
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hcoord
  refine ⟨⟨fairCoinMeasure, fairCoinFiltration, μ, W, Γ_err, Γ_err, T_err, rademacherVec,
    isProbabilityMeasure_fairCoinMeasure, hμ, hW2_ne, hW_const, fun _ ↦ stronglyMeasurable_const,
    fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const, hV_meas, hV_L2, hV_cond,
    hV_bdd, hrec, hΓ_ae, hΓ_ae, hT_ae, hW_prob⟩, ?_⟩
  let μ_bad : Fin 2 → ℝ := ![1, 1]
  let W_bad : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ WithLp.toLp 2 ![1, 0]
  refine ⟨fairCoinMeasure, μ_bad, W_bad, fun _ _ ↦ 0, fun _ _ ↦ 0, W_bad, fun _ _ ↦ 0,
    isProbabilityMeasure_fairCoinMeasure, fun i ↦ by fin_cases i <;> norm_num [μ_bad],
    fun k hk ω i ↦ ?_, fun hae ↦ ?_, fun k ↦ ?_⟩
  · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    fin_cases i
    · dsimp [W_bad, μ_bad]
      simp only [Matrix.zero_mulVec, Pi.zero_apply, mul_zero, add_zero, mul_one]
      rw [Real.rpow_neg_one]; field_simp; ring
    · simp [W_bad]
  · obtain ⟨b, hb⟩ := hae.exists
    have h0 : Tendsto (fun k : ℕ ↦ (W_bad k b).ofLp 0) atTop
        (𝓝 ((0 : EuclideanSpace ℝ (Fin 2)).ofLp 0)) := ((continuous_apply 0).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))).continuousAt.tendsto.comp hb
    simp only [W_bad, Fin.isValue, Matrix.cons_val_zero, PiLp.zero_apply] at h0
    exact one_ne_zero (tendsto_nhds_unique h0 tendsto_const_nhds).symm
  · rw [show {ω | (1 / 2 : ℝ) ≤ ‖W_bad k ω‖} = Set.univ from by
      ext b; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; rw [EuclideanSpace.norm_eq]
      simp only [W_bad, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, one_pow, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, Real.sqrt_one]; norm_num, probReal_univ]

end Witnesses

end ProbabilityTheory
