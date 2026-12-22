module

public import PaperLib.Statistics.TimeSeries.SetMembership
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.InfinitePi

/-!
# $\tilde{O}(1/T)$ Set-Membership Convergence Rates and Noise Distributions

This module formalizes $\tilde{O}(1/T)$ high-probability convergence rates for set-membership
parameter estimation under linear boundary-visiting rates and verifies the linear boundary-visiting
property for coordinatewise and product uniform and symmetric truncated-Gaussian disturbances on
$[-w_{\max}, w_{\max}]^{n_y}$, together with a concrete non-degenerate witness, proved under
standard Lean axioms.

## Main declarations

- `ProbabilityTheory.measureReal_smeDiameter_le_of_linear_boundary`,
  `ProbabilityTheory.measureReal_smeDiameter_le_max_of_linear_boundary`, and
  `ProbabilityTheory.exists_smeDiameter_rate_of_linear_boundary`: explicit $\tilde{O}(1/T)$
  diameter rates when $q_w(\ell) = c_w \ell$ on $(0, \ell_{\max})$.
- `ProbabilityTheory.isProbabilityMeasure_cond_Icc_volume`,
  `ProbabilityTheory.hasBoundaryVisiting_of_coord_map_uniform`,
  `ProbabilityTheory.hasBoundaryVisiting_of_map_pi_uniform`,
  `ProbabilityTheory.isProbabilityMeasure_cond_Icc_gaussianReal`,
  `ProbabilityTheory.hasBoundaryVisiting_of_coord_map_truncatedGaussian`, and
  `ProbabilityTheory.hasBoundaryVisiting_of_map_pi_truncatedGaussian`: boundary-visiting rates for
  uniform and truncated-Gaussian distributions on $[-w_{\max}, w_{\max}]^{n_y}$.
- `ProbabilityTheory.exists_nontrivial_sme_boundaryVisiting_witness`: concrete non-degenerate
  infinite-horizon stochastic linear system satisfying all BMSB and boundary-visiting hypotheses.

## References

* Negin Musavi, Ziyao Guo, Geir E. Dullerud, Yingying Li, *Finite Sample Identification of
  Analytic Nonlinear Systems*, arXiv:2608.29908 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Matrix MeasureTheory Metric Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.Frobenius NNReal

namespace ProbabilityTheory

private lemma one_sub_measureReal_compl_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Set Ω) : 1 - μ.real Aᶜ ≤ μ.real A := by
  have huniv : (1 : ℝ≥0∞) ≤ μ A + μ Aᶜ := by
    rw [← measure_univ (μ := μ), ← Set.union_compl_self A]; exact measure_union_le A Aᶜ
  have hreal : (1 : ℝ) ≤ (μ A + μ Aᶜ).toReal := by
    simpa using ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ A, measure_ne_top μ Aᶜ⟩) huniv
  rw [ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ Aᶜ)] at hreal
  dsimp only [Measure.real]; linarith

private lemma nonneg_of_ae_norm_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Type*} [SeminormedAddCommGroup E] {f : Ω → E} {c : ℝ}
    (hf : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ c) : 0 ≤ c :=
  let ⟨_, hω⟩ := hf.exists; (norm_nonneg _).trans hω


private lemma sqrt_quad_smul_one {nx : ℕ} {v : EuclideanSpace ℝ (Fin nx)} {s : ℝ}
    (hv : ‖v‖ = 1) (hs : 0 ≤ s) :
    Real.sqrt ⟪v, ((s ^ 2) • (1 : Matrix (Fin nx) (Fin nx) ℝ)).toEuclideanLin v⟫_ℝ = s := by
  rw [show ⟪v, ((s ^ 2) • (1 : Matrix (Fin nx) (Fin nx) ℝ)).toEuclideanLin v⟫_ℝ = s ^ 2 by
    simp [Matrix.toEuclideanLin, real_inner_smul_right, hv], Real.sqrt_sq hs]

private lemma exp_nat_lt_two_pow {n : ℕ} (hn : n ≠ 0) : Real.exp n < (2.72 : ℝ) ^ n := by
  have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le hn
  rwa [← exp_natCast_mul, mul_one] at hpow

private lemma a2_gt_64_and_log {nx : ℕ} (hnx : 0 < nx) {s_x p_x x_max : ℝ}
    (hs : 0 < s_x) (hs_le : s_x ≤ x_max) (hp0 : 0 < p_x) (hp1 : p_x < 1) :
    let a₂ := 64 * x_max ^ 2 / (s_x ^ 2 * p_x ^ 2)
    64 < a₂ ∧ 4 < Real.log (a₂ * (nx : ℝ)) := by
  dsimp only
  have ha₂ : 64 < 64 * x_max ^ 2 / (s_x ^ 2 * p_x ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    have hp2 : p_x ^ 2 < 1 := by nlinarith
    have hsx2 : s_x ^ 2 ≤ x_max ^ 2 := pow_le_pow_left₀ hs.le hs_le 2
    nlinarith [sq_pos_of_pos hs]
  have he4 : Real.exp 4 < 64 := lt_trans (by simpa using exp_nat_lt_two_pow (n := 4) (by decide))
    (by norm_num)
  refine ⟨ha₂, ?_⟩
  rw [← Real.log_exp 4]
  exact Real.log_lt_log (Real.exp_pos 4)
    (he4.trans (ha₂.trans_le (le_mul_of_one_le_right (by linarith) (Nat.one_le_cast.mpr hnx))))

private lemma a4_gt_16_and_log {nx ny : ℕ} (hnx : 0 < nx) (hny : 0 < ny)
    {s_x p_x x_max : ℝ} (hs : 0 < s_x) (hs_le : s_x ≤ x_max) (hp0 : 0 < p_x) (hp1 : p_x < 1) :
    let a₄ := max (4 * x_max * Real.sqrt (ny : ℝ) / (s_x * p_x / 4)) 1
    16 < a₄ ∧ 2 < Real.log (a₄ * (nx : ℝ) * (ny : ℝ)) ∧
      a₄ = 4 * x_max * Real.sqrt (ny : ℝ) / (s_x * p_x / 4) := by
  dsimp only
  have hny1 : (1 : ℝ) ≤ ny := Nat.one_le_cast.mpr hny
  have hnx1 : (1 : ℝ) ≤ nx := Nat.one_le_cast.mpr hnx
  have hsqrt1 : 1 ≤ Real.sqrt (ny : ℝ) := by simpa using Real.sqrt_le_sqrt hny1
  have hxm : 0 < x_max := lt_of_lt_of_le hs hs_le
  have hraw : 16 < 4 * x_max * Real.sqrt (ny : ℝ) / (s_x * p_x / 4) := by
    rw [show 4 * x_max * Real.sqrt (ny : ℝ) / (s_x * p_x / 4) =
      16 * x_max * Real.sqrt (ny : ℝ) / (s_x * p_x) by field_simp [hs.ne', hp0.ne']; ring,
      lt_div_iff₀ (mul_pos hs hp0)]
    have h1 : s_x * p_x < s_x := mul_lt_of_lt_one_right hs hp1
    have h2 : s_x ≤ x_max * Real.sqrt (ny : ℝ) :=
      hs_le.trans (le_mul_of_one_le_right hxm.le hsqrt1)
    linarith
  have ha₄_eq : max (4 * x_max * Real.sqrt (ny : ℝ) / (s_x * p_x / 4)) 1 =
      4 * x_max * Real.sqrt (ny : ℝ) / (s_x * p_x / 4) := max_eq_left (by linarith)
  have he2 : Real.exp 2 < 16 := lt_trans (by simpa using exp_nat_lt_two_pow (n := 2) (by decide))
    (by norm_num)
  have hprod : 16 < max (4 * x_max * Real.sqrt (ny : ℝ) / (s_x * p_x / 4)) 1 *
      (nx : ℝ) * (ny : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hnx1 hny1)
      (by linarith : (0 : ℝ) ≤ max (4 * x_max * Real.sqrt (ny : ℝ) / (s_x * p_x / 4)) 1)
    rw [mul_one] at hm; rw [mul_assoc]; linarith
  refine ⟨by linarith, ?_, ha₄_eq⟩
  rw [← Real.log_exp 2]; exact Real.log_lt_log (Real.exp_pos 2) (he2.trans hprod)

private lemma s_x_le_x_max_of_bmsb {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {nx : ℕ} (hnx : 0 < nx) {ℱ : Filtration ℕ m₀}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {s_x p_x x_max : ℝ}
    (hbmsb : IsBlockMartingaleSmallBall x ℱ μ 1
      ((s_x ^ 2) • (1 : Matrix (Fin nx) (Fin nx) ℝ)) p_x)
    (hs_x : 0 < s_x) (hx_bound : ∀ t, ∀ᵐ ω ∂μ, ‖x t ω‖ ≤ x_max) : s_x ≤ x_max := by
  let v₀ : EuclideanSpace ℝ (Fin nx) := EuclideanSpace.single ⟨0, hnx⟩ 1
  have hv₀ : ‖v₀‖ = 1 := by simp [v₀]
  have hquad := sqrt_quad_smul_one hv₀ hs_x.le
  have hchern := hbmsb.measureReal_blockSum_le_quarter_le_exp 0 hv₀ 1
  set bad0 : Set Ω := {ω | ∑ j ∈ Finset.range 1, (1 / ((1 : ℕ) : ℝ)) *
      (∑ i ∈ Finset.Icc 1 1, Set.indicator
        {ω' | Real.sqrt ⟪v₀, ((s_x ^ 2) • (1 : Matrix (Fin nx) (Fin nx) ℝ)).toEuclideanLin v₀⟫_ℝ ≤
          |⟪v₀, x (0 + j * 1 + i) ω'⟫_ℝ|} (fun _ ↦ (1 : ℝ)) ω) ≤
      (1 / 4 : ℝ) * ((1 : ℕ) : ℝ) * p_x}
  have hexp_lt : Real.exp (-((3 - Real.log 4) / 4) * ((1 : ℕ) : ℝ) * p_x) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hlog4 : Real.log 4 < 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_two_lt_d9]
    simp only [Nat.cast_one]; nlinarith [hbmsb.p_pos]
  have hnull_real : μ.real {ω | ¬ ‖x 1 ω‖ ≤ x_max} = 0 := by
    rw [measureReal_def, ae_iff.mp (hx_bound 1), ENNReal.toReal_zero]
  by_contra! hlt
  have hcov : (Set.univ : Set Ω) ⊆ {ω | ¬ ‖x 1 ω‖ ≤ x_max} ∪ bad0 := fun ω _ ↦ by
    by_cases hxω : ‖x 1 ω‖ ≤ x_max
    · right
      have hnot : ω ∉ {ω' | Real.sqrt
          ⟪v₀, ((s_x ^ 2) • (1 : Matrix (Fin nx) (Fin nx) ℝ)).toEuclideanLin v₀⟫_ℝ ≤
            |⟪v₀, x 1 ω'⟫_ℝ|} := by
        simp only [Set.mem_ofPred_eq, hquad, not_le]
        exact (abs_real_inner_le_norm v₀ (x 1 ω)).trans_lt (by rw [hv₀, one_mul]; linarith)
      simp only [bad0, Set.mem_ofPred_eq, Finset.sum_range_one,
        show (Finset.Icc 1 1 : Finset ℕ) = {1} from rfl, Finset.sum_singleton,
        Nat.cast_one, div_one, one_mul, zero_add, Set.indicator_of_notMem hnot]
      linarith [hbmsb.p_pos]
    · exact Or.inl hxω
  have h1 : (1 : ℝ) ≤ μ.real ({ω | ¬ ‖x 1 ω‖ ≤ x_max} ∪ bad0) := by
    rw [← probReal_univ (μ := μ)]; exact measureReal_mono hcov (measure_ne_top μ _)
  linarith [h1.trans (measureReal_union_le _ _)]


/-! ### 1. Linear Boundary-Visiting Rate Corollaries -/

section LinearBoundaryRate

private lemma term3_le_delta_of_hm_lb {nx m T : ℕ} (hnx : 0 < nx) (hm : 1 ≤ m) (hT : m < T)
    {s_x p_x x_max δ : ℝ} (hs_x : 0 < s_x) (hs_le : s_x ≤ x_max)
    (hp0 : 0 < p_x) (hp1 : p_x < 1) (hδ : 0 < δ)
    (hm_lb : (1 / (p_x ^ 2 / 8)) *
      (Real.log ((T : ℝ) / δ) + (nx : ℝ) * Real.log (64 * x_max ^ 2 / (s_x ^ 2 * p_x ^ 2)) +
        2.5 * Real.log (nx : ℝ) +
        Real.log (Real.log ((64 * x_max ^ 2 / (s_x ^ 2 * p_x ^ 2)) * (nx : ℝ))) +
        Real.log 544) ≤ (m : ℝ)) :
    544 * ((T : ℝ) / (m : ℝ)) * (nx : ℝ) ^ (2.5 : ℝ) *
      Real.log ((64 * x_max ^ 2 / (s_x ^ 2 * p_x ^ 2)) * (nx : ℝ)) *
      (64 * x_max ^ 2 / (s_x ^ 2 * p_x ^ 2)) ^ nx *
      Real.exp (-(p_x ^ 2 / 8) * (m : ℝ)) ≤ δ := by
  set a₂ := 64 * x_max ^ 2 / (s_x ^ 2 * p_x ^ 2); set a₃ := p_x ^ 2 / 8
  have ha₃_pos : 0 < a₃ := by dsimp only [a₃]; positivity
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hm.trans hT.le))
  obtain ⟨ha₂_gt64, hlog_a₂_gt4⟩ := a2_gt_64_and_log hnx hs_x hs_le hp0 hp1
  set S₃ := Real.log ((T : ℝ) / δ) + (nx : ℝ) * Real.log a₂ + 2.5 * Real.log (nx : ℝ) +
    Real.log (Real.log (a₂ * (nx : ℝ))) + Real.log 544
  have hS₃_le : S₃ ≤ a₃ * (m : ℝ) := by
    have hm1 := mul_le_mul_of_nonneg_left hm_lb ha₃_pos.le
    rwa [← mul_assoc, mul_one_div_cancel ha₃_pos.ne', one_mul] at hm1
  have hexp_S₃ : Real.exp S₃ =
      ((T : ℝ) / δ) * a₂ ^ nx * (nx : ℝ) ^ (2.5 : ℝ) * Real.log (a₂ * (nx : ℝ)) * 544 := by
    dsimp only [S₃]
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (div_pos hT_pos hδ),
      exp_natCast_mul, Real.exp_log (by linarith : 0 < a₂), mul_comm (2.5 : ℝ) (Real.log (nx : ℝ)),
      ← Real.rpow_def_of_pos (Nat.cast_pos.mpr hnx), Real.exp_log (by linarith),
      Real.exp_log (by norm_num : (0 : ℝ) < 544)]
  have hexp_prod_le1 : Real.exp S₃ * Real.exp (-a₃ * (m : ℝ)) ≤ 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have hnonneg_rest : 0 ≤ 544 * (nx : ℝ) ^ (2.5 : ℝ) * Real.log (a₂ * (nx : ℝ)) *
      a₂ ^ nx * Real.exp (-a₃ * (m : ℝ)) := by
    have : 0 ≤ Real.log (a₂ * (nx : ℝ)) := by linarith
    have : 0 ≤ a₂ := by linarith
    positivity
  calc 544 * ((T : ℝ) / (m : ℝ)) * (nx : ℝ) ^ (2.5 : ℝ) * Real.log (a₂ * (nx : ℝ)) *
          a₂ ^ nx * Real.exp (-a₃ * (m : ℝ))
      = ((T : ℝ) / (m : ℝ)) * (544 * (nx : ℝ) ^ (2.5 : ℝ) * Real.log (a₂ * (nx : ℝ)) *
          a₂ ^ nx * Real.exp (-a₃ * (m : ℝ))) := by ring
    _ ≤ (T : ℝ) * (544 * (nx : ℝ) ^ (2.5 : ℝ) * Real.log (a₂ * (nx : ℝ)) *
          a₂ ^ nx * Real.exp (-a₃ * (m : ℝ))) :=
        mul_le_mul_of_nonneg_right (div_le_self hT_pos.le (Nat.one_le_cast.mpr hm)) hnonneg_rest
    _ = δ * (Real.exp S₃ * Real.exp (-a₃ * (m : ℝ))) := by rw [hexp_S₃]; field_simp [hδ.ne']
    _ ≤ δ := (mul_le_mul_of_nonneg_left hexp_prod_le1 hδ.le).trans_eq (mul_one δ)

private lemma S4_pos_of_params {nx ny : ℕ} (hnx : 0 < nx) (hny : 0 < ny)
    {s_x p_x x_max δ : ℝ} (hs : 0 < s_x) (hs_le : s_x ≤ x_max)
    (hp0 : 0 < p_x) (hp1 : p_x < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let a₄ := max (4 * x_max * Real.sqrt (ny : ℝ) / (s_x * p_x / 4)) 1
    0 < Real.log (1 / δ) + ((nx * ny : ℕ) : ℝ) * Real.log a₄ +
      2.5 * Real.log ((nx * ny : ℕ) : ℝ) +
      Real.log (Real.log (a₄ * (nx : ℝ) * (ny : ℝ))) + Real.log 544 := by
  dsimp only
  obtain ⟨ha₄_gt16, hlog_a₄_gt2, _⟩ := a4_gt_16_and_log hnx hny hs hs_le hp0 hp1
  have h1 : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have h2 := Real.log_pos
    (by linarith : 1 < max (4 * x_max * Real.sqrt (ny : ℝ) / (s_x * p_x / 4)) 1)
  have h3 := Real.log_nonneg (Nat.one_le_cast.mpr (Nat.mul_pos hnx hny))
  have h4 := Real.log_pos (by linarith :
    1 < Real.log (max (4 * x_max * Real.sqrt (ny : ℝ) / (s_x * p_x / 4)) 1 * (nx : ℝ) * (ny : ℝ)))
  have h5 : 0 < Real.log 544 := Real.log_pos (by norm_num)
  have h6 : 0 ≤ ((nx * ny : ℕ) : ℝ) *
      Real.log (max (4 * x_max * Real.sqrt (ny : ℝ) / (s_x * p_x / 4)) 1) := by positivity
  linarith

/-- **High-probability $\tilde{O}(1/T)$ SME Frobenius diameter bound under linear boundary
visiting** (Li, Dasgupta, Musavi, and Dullerud, ICML 2024, Theorem 4.2): if $q_w(\ell) = c_w \ell$
for all $\ell \in (0, \ell_{\max})$ ($c_w, \ell_{\max} > 0$), $\delta > 0$, $m < T$ satisfies the
logarithmic block-size lower bound, and the explicit $\tilde{O}(m / T)$ radius $\varrho$ satisfies
$a_1 \varrho / (4\sqrt{n_y}) < \ell_{\max}$, then $\mathrm{diam}_F(\mathcal{U}_\Theta^T) \le
\varrho$ holds with probability at least $1 - 2\delta$. -/
theorem measureReal_smeDiameter_le_of_linear_boundary {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {nx ny : ℕ} (hnx : 0 < nx) (hny : 0 < ny)
    {ℱ : Filtration ℕ m₀} {x : ℕ → Ω → EuclideanSpace ℝ (Fin nx)}
    {w y : ℕ → Ω → EuclideanSpace ℝ (Fin ny)} {Θ_star : Matrix (Fin ny) (Fin nx) ℝ}
    {s_x p_x x_max w_max c_w ℓ_max δ : ℝ} {q_w : ℝ → ℝ}
    (hbmsb : IsBlockMartingaleSmallBall x ℱ μ 1 ((s_x ^ 2) • (1 : Matrix (Fin nx) (Fin nx) ℝ)) p_x)
    (hs_x : 0 < s_x) (hw_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (w t))
    (hw_indep : ∀ t, Indep (MeasurableSpace.comap (w t) inferInstance) (ℱ t) μ)
    (hx_bound : ∀ t, ∀ᵐ ω ∂μ, ‖x t ω‖ ≤ x_max) (hw_bound : ∀ t, ∀ᵐ ω ∂μ, ‖(w t ω).ofLp‖ ≤ w_max)
    (hbv : HasBoundaryVisiting w μ w_max q_w)
    (hy_obs : ∀ t, y t = fun ω ↦ Θ_star.toEuclideanLin (x t ω) + w t ω)
    (hc_w : 0 < c_w) (hq_lin : ∀ ℓ ∈ Set.Ioo 0 ℓ_max, q_w ℓ = c_w * ℓ)
    (hδ : 0 < δ) {m T : ℕ} (hm : 1 ≤ m) (hT : m < T)
    (hm_lb : (1 / (p_x ^ 2 / 8)) *
      (Real.log ((T : ℝ) / δ) + (nx : ℝ) * Real.log (64 * x_max ^ 2 / (s_x ^ 2 * p_x ^ 2)) +
        2.5 * Real.log (nx : ℝ) +
        Real.log (Real.log ((64 * x_max ^ 2 / (s_x ^ 2 * p_x ^ 2)) * (nx : ℝ))) +
        Real.log 544) ≤ (m : ℝ))
    (hℓ₀_lt :
      let a₁ := s_x * p_x / 4; let a₄ := max (4 * x_max * Real.sqrt (ny : ℝ) / a₁) 1
      let ϱ := (4 * Real.sqrt (ny : ℝ) * (m : ℝ)) / (c_w * a₁ * (T : ℝ)) *
        (Real.log (1 / δ) + ((nx * ny : ℕ) : ℝ) * Real.log a₄ +
          2.5 * Real.log ((nx * ny : ℕ) : ℝ) +
          Real.log (Real.log (a₄ * (nx : ℝ) * (ny : ℝ))) + Real.log 544)
      a₁ * ϱ / (4 * Real.sqrt (ny : ℝ)) < ℓ_max) :
    let a₁ := s_x * p_x / 4; let a₄ := max (4 * x_max * Real.sqrt (ny : ℝ) / a₁) 1
    let ϱ := (4 * Real.sqrt (ny : ℝ) * (m : ℝ)) / (c_w * a₁ * (T : ℝ)) *
      (Real.log (1 / δ) + ((nx * ny : ℕ) : ℝ) * Real.log a₄ +
        2.5 * Real.log ((nx * ny : ℕ) : ℝ) +
        Real.log (Real.log (a₄ * (nx : ℝ) * (ny : ℝ))) + Real.log 544)
    1 - 2 * δ ≤ μ.real {ω |
      smeDiameter (smeUncertaintySet (fun t ↦ x t ω) (fun t ↦ y t ω) w_max T) ≤
        ENNReal.ofReal ϱ} := by
  dsimp only at hℓ₀_lt ⊢
  by_cases hδ_half : (1 / 2 : ℝ) ≤ δ; · exact le_trans (by linarith) measureReal_nonneg
  push Not at hδ_half
  set a₁ := s_x * p_x / 4; set a₂ := 64 * x_max ^ 2 / (s_x ^ 2 * p_x ^ 2)
  set a₃ := p_x ^ 2 / 8; set a₄ := max (4 * x_max * Real.sqrt (ny : ℝ) / a₁) 1
  set S₄ := Real.log (1 / δ) + ((nx * ny : ℕ) : ℝ) * Real.log a₄ +
    2.5 * Real.log ((nx * ny : ℕ) : ℝ) +
    Real.log (Real.log (a₄ * (nx : ℝ) * (ny : ℝ))) + Real.log 544
  set ϱ := (4 * Real.sqrt (ny : ℝ) * (m : ℝ)) / (c_w * a₁ * (T : ℝ)) * S₄
  have hp0 := hbmsb.p_pos; have hp1 := hbmsb.p_lt_one
  have hs_le := s_x_le_x_max_of_bmsb hnx hbmsb hs_x hx_bound
  have ha₁_pos : 0 < a₁ := by dsimp only [a₁]; positivity
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hm.trans hT.le))
  have hsqrt_ny_pos : 0 < Real.sqrt (ny : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hny)
  obtain ⟨ha₄_gt16, hlog_a₄_gt2, _⟩ := a4_gt_16_and_log hnx hny hs_x hs_le hp0 hp1
  change 16 < a₄ at ha₄_gt16; change 2 < Real.log (a₄ * (nx : ℝ) * (ny : ℝ)) at hlog_a₄_gt2
  have hS₄_pos : 0 < S₄ := S4_pos_of_params hnx hny hs_x hs_le hp0 hp1 hδ hδ_half
  have hϱ_pos : 0 < ϱ := by dsimp only [ϱ]; positivity
  set ℓ₀ := a₁ * ϱ / (4 * Real.sqrt (ny : ℝ))
  have hℓ₀_pos : 0 < ℓ₀ := by dsimp only [ℓ₀]; positivity
  have htail := measureReal_smeDiameter_gt_le hnx hny hbmsb hs_x hw_meas hw_indep
    hx_bound hw_bound hbv hy_obs hm hT hϱ_pos
  have ht3_le := term3_le_delta_of_hm_lb hnx hm hT hs_x hs_le hp0 hp1 hδ hm_lb
  set K := Nat.ceil ((T : ℝ) / (m : ℝ))
  have ht4_le : 544 * (nx : ℝ) ^ (2.5 : ℝ) * (ny : ℝ) ^ (2.5 : ℝ) *
      Real.log (a₄ * (nx : ℝ) * (ny : ℝ)) * a₄ ^ (nx * ny) * (1 - q_w ℓ₀) ^ K ≤ δ := by
    have hq_eq : q_w ℓ₀ = ((m : ℝ) / (T : ℝ)) * S₄ := by
      rw [hq_lin ℓ₀ ⟨hℓ₀_pos, hℓ₀_lt⟩]; dsimp only [ℓ₀, ϱ]
      field_simp [hc_w.ne', ha₁_pos.ne', hT_pos.ne', hsqrt_ny_pos.ne']
    have hpow_exp : (1 - q_w ℓ₀) ^ K ≤ Real.exp (-S₄) := by
      have hp1 := pow_le_pow_left₀ (hbv.one_sub_nonneg hny hℓ₀_pos)
        (by linarith [Real.add_one_le_exp (-q_w ℓ₀)] : 1 - q_w ℓ₀ ≤ Real.exp (-q_w ℓ₀)) K
      rw [← exp_natCast_mul] at hp1
      refine hp1.trans (Real.exp_le_exp.mpr ?_)
      have hmK := mul_le_mul_of_nonneg_right (Nat.le_ceil ((T : ℝ) / (m : ℝ))) (hbv.pos hℓ₀_pos).le
      have hprod_S₄ : ((T : ℝ) / (m : ℝ)) * q_w ℓ₀ = S₄ := by
        rw [hq_eq]; field_simp [hm_pos.ne', hT_pos.ne']
      linarith
    have hexp_S₄ : Real.exp S₄ = (1 / δ) * a₄ ^ (nx * ny) *
        ((nx : ℝ) ^ (2.5 : ℝ) * (ny : ℝ) ^ (2.5 : ℝ)) *
        Real.log (a₄ * (nx : ℝ) * (ny : ℝ)) * 544 := by
      have hnxny_pos : (0 : ℝ) < ((nx * ny : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hnx hny)
      dsimp only [S₄]
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
        Real.exp_log (div_pos zero_lt_one hδ), exp_natCast_mul,
        Real.exp_log (by linarith : 0 < a₄),
        mul_comm (2.5 : ℝ) (Real.log ((nx * ny : ℕ) : ℝ)), ← Real.rpow_def_of_pos hnxny_pos,
        Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg nx) (Nat.cast_nonneg ny),
        Real.exp_log (by linarith), Real.exp_log (by norm_num : (0 : ℝ) < 544)]
    have hpref_nn : 0 ≤ 544 * (nx : ℝ) ^ (2.5 : ℝ) * (ny : ℝ) ^ (2.5 : ℝ) *
        Real.log (a₄ * (nx : ℝ) * (ny : ℝ)) * a₄ ^ (nx * ny) := by
      have : 0 ≤ Real.log (a₄ * (nx : ℝ) * (ny : ℝ)) := by linarith
      have : 0 ≤ a₄ := by linarith
      positivity
    calc 544 * (nx : ℝ) ^ (2.5 : ℝ) * (ny : ℝ) ^ (2.5 : ℝ) *
          Real.log (a₄ * (nx : ℝ) * (ny : ℝ)) * a₄ ^ (nx * ny) * (1 - q_w ℓ₀) ^ K
        ≤ 544 * (nx : ℝ) ^ (2.5 : ℝ) * (ny : ℝ) ^ (2.5 : ℝ) *
            Real.log (a₄ * (nx : ℝ) * (ny : ℝ)) * a₄ ^ (nx * ny) * Real.exp (-S₄) :=
          mul_le_mul_of_nonneg_left hpow_exp hpref_nn
      _ = δ * (Real.exp S₄ * Real.exp (-S₄)) := by rw [hexp_S₄]; field_simp [hδ.ne']
      _ = δ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have h1 := one_sub_measureReal_compl_le (μ := μ)
    {ω | smeDiameter (smeUncertaintySet (fun t ↦ x t ω) (fun t ↦ y t ω) w_max T) ≤ ENNReal.ofReal ϱ}
  rw [show ({ω | smeDiameter (smeUncertaintySet (fun t ↦ x t ω) (fun t ↦ y t ω) w_max T) ≤
    ENNReal.ofReal ϱ})ᶜ = {ω | ENNReal.ofReal ϱ < smeDiameter
      (smeUncertaintySet (fun t ↦ x t ω) (fun t ↦ y t ω) w_max T)} by ext ω; simp] at h1
  linarith [htail.trans (add_le_add ht3_le ht4_le)]

/-- **Unconditional-in-$T$ $\tilde{O}(1/T)$ SME Frobenius diameter bound under linear boundary
visiting**: combining `measureReal_smeDiameter_le_of_linear_boundary` (in the small-radius regime
$a_1 \varrho / (4\sqrt{n_y}) < \ell_{\max}$) with `measureReal_smeDiameter_gt_cap_le` (in the
moderate-horizon regime $a_1 \varrho / (4\sqrt{n_y}) \ge \ell_{\max}$) removes any upper-bound
restriction on $\varrho$, holding for all $1 \le m < T$ satisfying the block-length bound. -/
theorem measureReal_smeDiameter_le_max_of_linear_boundary {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {nx ny : ℕ} (hnx : 0 < nx) (hny : 0 < ny)
    {ℱ : Filtration ℕ m₀} {x : ℕ → Ω → EuclideanSpace ℝ (Fin nx)}
    {w y : ℕ → Ω → EuclideanSpace ℝ (Fin ny)} {Θ_star : Matrix (Fin ny) (Fin nx) ℝ}
    {s_x p_x x_max w_max c_w ℓ_max δ : ℝ} {q_w : ℝ → ℝ}
    (hbmsb : IsBlockMartingaleSmallBall x ℱ μ 1 ((s_x ^ 2) • (1 : Matrix (Fin nx) (Fin nx) ℝ)) p_x)
    (hs_x : 0 < s_x) (hw_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (w t))
    (hw_indep : ∀ t, Indep (MeasurableSpace.comap (w t) inferInstance) (ℱ t) μ)
    (hx_bound : ∀ t, ∀ᵐ ω ∂μ, ‖x t ω‖ ≤ x_max) (hw_bound : ∀ t, ∀ᵐ ω ∂μ, ‖(w t ω).ofLp‖ ≤ w_max)
    (hbv : HasBoundaryVisiting w μ w_max q_w)
    (hy_obs : ∀ t, y t = fun ω ↦ Θ_star.toEuclideanLin (x t ω) + w t ω)
    (hc_w : 0 < c_w) (hℓ_max : 0 < ℓ_max) (hq_lin : ∀ ℓ ∈ Set.Ioo 0 ℓ_max, q_w ℓ = c_w * ℓ)
    (hδ : 0 < δ) {m T : ℕ} (hm : 1 ≤ m) (hT : m < T)
    (hm_lb : (1 / (p_x ^ 2 / 8)) *
      (Real.log ((T : ℝ) / δ) + (nx : ℝ) * Real.log (64 * x_max ^ 2 / (s_x ^ 2 * p_x ^ 2)) +
        2.5 * Real.log (nx : ℝ) +
        Real.log (Real.log ((64 * x_max ^ 2 / (s_x ^ 2 * p_x ^ 2)) * (nx : ℝ))) +
        Real.log 544) ≤ (m : ℝ)) :
    let a₁ := s_x * p_x / 4; let a₄ := max (4 * x_max * Real.sqrt (ny : ℝ) / a₁) 1
    let ϱ := (4 * Real.sqrt (ny : ℝ) * (m : ℝ)) / (c_w * a₁ * (T : ℝ)) *
      (Real.log (1 / δ) + ((nx * ny : ℕ) : ℝ) * Real.log a₄ +
        2.5 * Real.log ((nx * ny : ℕ) : ℝ) +
        Real.log (Real.log (a₄ * (nx : ℝ) * (ny : ℝ))) + Real.log 544)
    1 - 2 * δ ≤ μ.real {ω |
      smeDiameter (smeUncertaintySet (fun t ↦ x t ω) (fun t ↦ y t ω) w_max T) ≤
        ENNReal.ofReal (max 1 (w_max / (2 * ℓ_max)) * ϱ)} := by
  dsimp only
  by_cases hδ_half : (1 / 2 : ℝ) ≤ δ; · exact le_trans (by linarith) measureReal_nonneg
  push Not at hδ_half
  set a₁ := s_x * p_x / 4; set a₄ := max (4 * x_max * Real.sqrt (ny : ℝ) / a₁) 1
  set ϱ := (4 * Real.sqrt (ny : ℝ) * (m : ℝ)) / (c_w * a₁ * (T : ℝ)) *
    (Real.log (1 / δ) + ((nx * ny : ℕ) : ℝ) * Real.log a₄ +
      2.5 * Real.log ((nx * ny : ℕ) : ℝ) +
      Real.log (Real.log (a₄ * (nx : ℝ) * (ny : ℝ))) + Real.log 544)
  by_cases hlt : a₁ * ϱ / (4 * Real.sqrt (ny : ℝ)) < ℓ_max
  · have hbase := measureReal_smeDiameter_le_of_linear_boundary hnx hny hbmsb hs_x hw_meas
      hw_indep hx_bound hw_bound hbv hy_obs hc_w hq_lin hδ hm hT hm_lb hlt
    dsimp only at hbase
    refine hbase.trans
      (measureReal_mono (fun ω (hω : smeDiameter _ ≤ _) ↦ hω.trans ?_) (measure_ne_top μ _))
    by_cases hϱ_nn : 0 ≤ ϱ
    · exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hϱ_nn (le_max_left 1 _))
    · push Not at hϱ_nn; rw [ENNReal.ofReal_of_nonpos hϱ_nn.le]; exact bot_le
  · push Not at hlt
    have hw_nn : 0 ≤ w_max := nonneg_of_ae_norm_le (hw_bound 0)
    have ha₁_pos : 0 < a₁ := div_pos (mul_pos hs_x hbmsb.p_pos) (by norm_num)
    have hsqrt_pos : 0 < Real.sqrt (ny : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hny)
    have hϱ_ge : 4 * Real.sqrt (ny : ℝ) * ℓ_max / a₁ ≤ ϱ := by
      have hm1 := mul_le_mul_of_nonneg_right hlt (show 0 ≤ 4 * Real.sqrt (ny : ℝ) by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at hm1; rw [div_le_iff₀ ha₁_pos]; linarith
    have hcap_le : 2 * Real.sqrt (ny : ℝ) * w_max / a₁ ≤ max 1 (w_max / (2 * ℓ_max)) * ϱ := by
      have hϱ_pos : 0 < ϱ := lt_of_lt_of_le (by positivity) hϱ_ge
      calc 2 * Real.sqrt (ny : ℝ) * w_max / a₁
          = (w_max / (2 * ℓ_max)) * (4 * Real.sqrt (ny : ℝ) * ℓ_max / a₁) := by
            field_simp [hℓ_max.ne', ha₁_pos.ne']; ring
        _ ≤ (w_max / (2 * ℓ_max)) * ϱ := mul_le_mul_of_nonneg_left hϱ_ge (by positivity)
        _ ≤ max 1 (w_max / (2 * ℓ_max)) * ϱ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hϱ_pos.le
    have hcap_prob := measureReal_smeDiameter_gt_cap_le hnx hny y hbmsb hs_x hx_bound hw_nn hm hT
    dsimp only at hcap_prob
    have hs_le := s_x_le_x_max_of_bmsb hnx hbmsb hs_x hx_bound
    have ht3_le := term3_le_delta_of_hm_lb hnx hm hT hs_x hs_le hbmsb.p_pos hbmsb.p_lt_one hδ hm_lb
    have hsub_compl : ({ω | smeDiameter
        (smeUncertaintySet (fun t ↦ x t ω) (fun t ↦ y t ω) w_max T) ≤
          ENNReal.ofReal (max 1 (w_max / (2 * ℓ_max)) * ϱ)})ᶜ ⊆
        {ω | ENNReal.ofReal (2 * Real.sqrt (ny : ℝ) * w_max / a₁) <
          smeDiameter (smeUncertaintySet (fun t ↦ x t ω) (fun t ↦ y t ω) w_max T)} := fun ω hω ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
      exact (ENNReal.ofReal_le_ofReal hcap_le).trans_lt hω
    have hcompl_le :=
      (measureReal_mono hsub_compl (measure_ne_top μ _)).trans (hcap_prob.trans ht3_le)
    linarith [one_sub_measureReal_compl_le (μ := μ)
      {ω | smeDiameter (smeUncertaintySet (fun t ↦ x t ω) (fun t ↦ y t ω) w_max T) ≤
        ENNReal.ofReal (max 1 (w_max / (2 * ℓ_max)) * ϱ)}]

/-- **Horizon-uniform $\tilde{O}((\log T) / T)$ SME convergence rate**: for fixed system and
disturbance parameters and any failure budget $\delta \in (0, 1 / 2)$, there exist positive
constants $C_m, C_\varrho > 0$ (independent of $T$) such that for every horizon $T$ satisfying
$\lceil C_m \log T \rceil < T$, the SME uncertainty set has Frobenius diameter at most
$C_\varrho (\log T) / T$ with probability at least $1 - 2\delta$. -/
theorem exists_smeDiameter_rate_of_linear_boundary {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {nx ny : ℕ} (hnx : 0 < nx) (hny : 0 < ny)
    {ℱ : Filtration ℕ m₀} {x : ℕ → Ω → EuclideanSpace ℝ (Fin nx)}
    {w y : ℕ → Ω → EuclideanSpace ℝ (Fin ny)} {Θ_star : Matrix (Fin ny) (Fin nx) ℝ}
    {s_x p_x x_max w_max c_w ℓ_max δ : ℝ} {q_w : ℝ → ℝ}
    (hbmsb : IsBlockMartingaleSmallBall x ℱ μ 1 ((s_x ^ 2) • (1 : Matrix (Fin nx) (Fin nx) ℝ)) p_x)
    (hs_x : 0 < s_x) (hw_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (w t))
    (hw_indep : ∀ t, Indep (MeasurableSpace.comap (w t) inferInstance) (ℱ t) μ)
    (hx_bound : ∀ t, ∀ᵐ ω ∂μ, ‖x t ω‖ ≤ x_max) (hw_bound : ∀ t, ∀ᵐ ω ∂μ, ‖(w t ω).ofLp‖ ≤ w_max)
    (hbv : HasBoundaryVisiting w μ w_max q_w)
    (hy_obs : ∀ t, y t = fun ω ↦ Θ_star.toEuclideanLin (x t ω) + w t ω)
    (hc_w : 0 < c_w) (hℓ_max : 0 < ℓ_max) (hq_lin : ∀ ℓ ∈ Set.Ioo 0 ℓ_max, q_w ℓ = c_w * ℓ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ (C_m C_ϱ : ℝ), 0 < C_m ∧ 0 < C_ϱ ∧
      ∀ T : ℕ, 2 ≤ T → Nat.ceil (C_m * Real.log (T : ℝ)) < T →
        1 - 2 * δ ≤ μ.real {ω |
          smeDiameter (smeUncertaintySet (fun t ↦ x t ω) (fun t ↦ y t ω) w_max T) ≤
            ENNReal.ofReal (C_ϱ * Real.log (T : ℝ) / (T : ℝ))} := by
  set a₁ := s_x * p_x / 4; set a₂ := 64 * x_max ^ 2 / (s_x ^ 2 * p_x ^ 2)
  set a₃ := p_x ^ 2 / 8; set a₄ := max (4 * x_max * Real.sqrt (ny : ℝ) / a₁) 1
  have hp0 := hbmsb.p_pos; have ha₁_pos : 0 < a₁ := by dsimp only [a₁]; positivity
  have ha₃_pos : 0 < a₃ := by dsimp only [a₃]; positivity
  have hs_le := s_x_le_x_max_of_bmsb hnx hbmsb hs_x hx_bound
  obtain ⟨ha₂_gt64, hlog_a₂_gt4⟩ := a2_gt_64_and_log hnx hs_x hs_le hp0 hbmsb.p_lt_one
  change 64 < a₂ at ha₂_gt64; change 4 < Real.log (a₂ * (nx : ℝ)) at hlog_a₂_gt4
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K₀ := Real.log (1 / δ) + (nx : ℝ) * Real.log a₂ + 2.5 * Real.log (nx : ℝ) +
    Real.log (Real.log (a₂ * (nx : ℝ))) + Real.log 544
  have hK₀_pos : 0 < K₀ := by
    have h1 : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
    have h2 : 0 < Real.log a₂ := Real.log_pos (by linarith)
    have h3 : 0 ≤ Real.log (nx : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hnx)
    have h4 : 0 < Real.log (Real.log (a₂ * (nx : ℝ))) := Real.log_pos (by linarith)
    have h5 : 0 < Real.log 544 := Real.log_pos (by norm_num)
    have h6 : 0 ≤ (nx : ℝ) * Real.log a₂ := by positivity
    dsimp only [K₀]; linarith
  set C_m := (1 / a₃) * (1 + K₀ / Real.log 2) + 1 / Real.log 2
  have hCm_pos : 0 < C_m := by dsimp only [C_m]; positivity
  set S₄ := Real.log (1 / δ) + ((nx * ny : ℕ) : ℝ) * Real.log a₄ +
    2.5 * Real.log ((nx * ny : ℕ) : ℝ) +
    Real.log (Real.log (a₄ * (nx : ℝ) * (ny : ℝ))) + Real.log 544
  have hS₄_pos : 0 < S₄ := S4_pos_of_params hnx hny hs_x hs_le hp0 hbmsb.p_lt_one hδ0 hδ1
  have hny_pos : (0 : ℝ) < ny := Nat.cast_pos.mpr hny
  set C_ϱ := max 1 (w_max / (2 * ℓ_max)) *
    ((4 * Real.sqrt (ny : ℝ) * (C_m + 1 / Real.log 2)) / (c_w * a₁) * S₄)
  have hmax_pos : 0 < max 1 (w_max / (2 * ℓ_max)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C_m, C_ϱ, hCm_pos, by dsimp only [C_ϱ]; positivity, fun T hT2 hT_gt ↦ ?_⟩
  set m := Nat.ceil (C_m * Real.log (T : ℝ))
  have hT_pos : (0 : ℝ) < T := by positivity
  have hlogT_ge : Real.log 2 ≤ Real.log (T : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hT2)
  have hlogT_pos : 0 < Real.log (T : ℝ) := lt_of_lt_of_le hlog2_pos hlogT_ge
  have hm_ge1 : 1 ≤ m := by
    have hm1 := mul_le_mul_of_nonneg_left hlogT_ge (show 0 ≤ 1 / Real.log 2 by positivity)
    rw [one_div_mul_cancel hlog2_pos.ne'] at hm1
    have hCm_ge : 1 / Real.log 2 ≤ C_m := by
      have : 0 ≤ (1 / a₃) * (1 + K₀ / Real.log 2) := by positivity
      dsimp only [C_m]; linarith
    exact Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one
      (hm1.trans (mul_le_mul_of_nonneg_right hCm_ge hlogT_pos.le)))
  have hm_lb : (1 / a₃) * (Real.log ((T : ℝ) / δ) + (nx : ℝ) * Real.log a₂ +
      2.5 * Real.log (nx : ℝ) + Real.log (Real.log (a₂ * (nx : ℝ))) + Real.log 544) ≤ (m : ℝ) := by
    have hK₀_le := mul_le_mul_of_nonneg_left hlogT_ge (show 0 ≤ K₀ / Real.log 2 by positivity)
    rw [div_mul_cancel₀ _ hlog2_pos.ne'] at hK₀_le
    have hsum_le : Real.log ((T : ℝ) / δ) + (nx : ℝ) * Real.log a₂ +
        2.5 * Real.log (nx : ℝ) + Real.log (Real.log (a₂ * (nx : ℝ))) + Real.log 544 ≤
        (1 + K₀ / Real.log 2) * Real.log (T : ℝ) := by
      rw [div_eq_mul_one_div, Real.log_mul hT_pos.ne' (one_div_pos.mpr hδ0).ne']
      dsimp only [K₀] at hK₀_le ⊢; rw [add_mul, one_mul]; linarith
    have h1 := (mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 1 / a₃ by positivity)).trans
      (show (1 / a₃) * ((1 + K₀ / Real.log 2) * Real.log (T : ℝ)) ≤ C_m * Real.log (T : ℝ) by
        rw [show C_m * Real.log (T : ℝ) =
          (1 / a₃) * ((1 + K₀ / Real.log 2) * Real.log (T : ℝ)) +
            (1 / Real.log 2) * Real.log (T : ℝ) by dsimp only [C_m]; ring]
        exact le_add_of_le_of_nonneg le_rfl (by positivity))
    exact h1.trans (Nat.le_ceil _)
  have hbase := measureReal_smeDiameter_le_max_of_linear_boundary hnx hny hbmsb hs_x hw_meas
    hw_indep hx_bound hw_bound hbv hy_obs hc_w hℓ_max hq_lin hδ0 hm_ge1 hT_gt hm_lb
  dsimp only at hbase
  refine hbase.trans (measureReal_mono (fun ω hω ↦ hω.trans (ENNReal.ofReal_le_ofReal ?_))
    (measure_ne_top μ _))
  have hm_ub : (m : ℝ) ≤ (C_m + 1 / Real.log 2) * Real.log (T : ℝ) := by
    linarith [Nat.ceil_lt_add_one (mul_nonneg hCm_pos.le hlogT_pos.le),
      show 1 ≤ (1 / Real.log 2) * Real.log (T : ℝ) by
        have := mul_le_mul_of_nonneg_left hlogT_ge (show 0 ≤ 1 / Real.log 2 by positivity)
        rwa [one_div_mul_cancel hlog2_pos.ne'] at this]
  have hϱ_ub : (4 * Real.sqrt (ny : ℝ) * (m : ℝ)) / (c_w * a₁ * (T : ℝ)) * S₄ ≤
      ((4 * Real.sqrt (ny : ℝ) * (C_m + 1 / Real.log 2)) / (c_w * a₁) * S₄) *
        Real.log (T : ℝ) / (T : ℝ) :=
    ((mul_le_mul_of_nonneg_left hm_ub
      (show 0 ≤ 4 * Real.sqrt (ny : ℝ) * S₄ / (c_w * a₁ * (T : ℝ)) by positivity)).trans_eq'
      (by ring)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hϱ_ub hmax_pos.le).trans_eq (by dsimp only [C_ϱ]; ring)

end LinearBoundaryRate

/-! ### 2. Uniform and Truncated-Gaussian Disturbances and Non-Degenerate Witness -/

section NoiseDistributionsAndWitness

private lemma Icc_inter_add_le (w_max ℓ : ℝ) :
    Set.Icc (-w_max) w_max ∩ {u : ℝ | u + w_max ≤ ℓ} =
      Set.Icc (-w_max) (min w_max (-w_max + ℓ)) := by
  ext u; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, le_min_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, by linarith⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, by linarith⟩⟩

private lemma Icc_inter_sub_le (w_max ℓ : ℝ) :
    Set.Icc (-w_max) w_max ∩ {u : ℝ | w_max - u ≤ ℓ} =
      Set.Icc (max (-w_max) (w_max - ℓ)) w_max := by
  ext u; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, max_le_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, by linarith⟩, h2⟩,
    fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨⟨h1, h2⟩, by linarith⟩⟩

private lemma min_sub_neg_eq_min (w_max ℓ : ℝ) :
    min w_max (-w_max + ℓ) - (-w_max) = min ℓ (2 * w_max) := by
  rcases le_total ℓ (2 * w_max) with h | h
  · rw [min_eq_right (by linarith), min_eq_left h]; ring
  · rw [min_eq_left (by linarith), min_eq_right h]; ring

private lemma sub_max_eq_min (w_max ℓ : ℝ) :
    w_max - max (-w_max) (w_max - ℓ) = min ℓ (2 * w_max) := by
  rcases le_total ℓ (2 * w_max) with h | h
  · rw [max_eq_right (by linarith), min_eq_left h]; ring
  · rw [max_eq_left (by linarith), min_eq_right h]; ring

private lemma hasBoundaryVisiting_of_coord_map_slab
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ny : ℕ}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin ny)} {μ₁ : Measure ℝ} {w_max c : ℝ}
    (hw : 0 < w_max) (hc : 0 < c)
    (hw_meas : ∀ (t : ℕ) (j : Fin ny), Measurable (fun ω ↦ (w t ω).ofLp j))
    (hmap : ∀ (t : ℕ) (j : Fin ny),
      μ.map (fun ω ↦ (w t ω).ofLp j) = μ₁[|Set.Icc (-w_max) w_max])
    (hIcc_lb : ∀ {a b : ℝ}, a ≤ b → Set.Icc a b ⊆ Set.Icc (-w_max) w_max →
      c * (b - a) ≤ (μ₁[|Set.Icc (-w_max) w_max]).real (Set.Icc a b)) :
    HasBoundaryVisiting w μ w_max (fun ℓ ↦ c * min ℓ (2 * w_max)) ∧
      ∀ ℓ ∈ Set.Ioo 0 (2 * w_max), c * min ℓ (2 * w_max) = c * ℓ := by
  refine ⟨hasBoundaryVisiting_iff.mpr fun ℓ hℓ ↦
      ⟨mul_pos hc (lt_min hℓ (by positivity)), fun t j ↦ ?_⟩,
    fun ℓ hℓ ↦ by rw [min_eq_left hℓ.2.le]⟩
  dsimp only; constructor
  · set b := min w_max (-w_max + ℓ)
    have hab : -w_max ≤ b := le_min (by linarith) (by linarith)
    have hsub : Set.Icc (-w_max) b ⊆ Set.Icc (-w_max) w_max :=
      Set.Icc_subset_Icc_right (min_le_left _ _)
    have hm_eq : μ {ω | (w t ω).ofLp j + w_max ≤ ℓ} =
        (μ₁[|Set.Icc (-w_max) w_max]) (Set.Icc (-w_max) b) := by
      rw [show {ω | (w t ω).ofLp j + w_max ≤ ℓ} =
          (fun ω ↦ (w t ω).ofLp j) ⁻¹' {u : ℝ | u + w_max ≤ ℓ} from rfl,
        ← Measure.map_apply (hw_meas t j) (measurableSet_le (by fun_prop) measurable_const),
        hmap t j, cond_apply measurableSet_Icc, cond_apply measurableSet_Icc,
        Icc_inter_add_le, Set.inter_eq_self_of_subset_right hsub]
    rw [measureReal_def, hm_eq, ← measureReal_def, ← min_sub_neg_eq_min]
    exact hIcc_lb hab hsub
  · set a := max (-w_max) (w_max - ℓ)
    have hab : a ≤ w_max := max_le (by linarith) (by linarith)
    have hsub : Set.Icc a w_max ⊆ Set.Icc (-w_max) w_max :=
      Set.Icc_subset_Icc_left (le_max_left _ _)
    have hm_eq : μ {ω | w_max - (w t ω).ofLp j ≤ ℓ} =
        (μ₁[|Set.Icc (-w_max) w_max]) (Set.Icc a w_max) := by
      rw [show {ω | w_max - (w t ω).ofLp j ≤ ℓ} =
          (fun ω ↦ (w t ω).ofLp j) ⁻¹' {u : ℝ | w_max - u ≤ ℓ} from rfl,
        ← Measure.map_apply (hw_meas t j) (measurableSet_le (by fun_prop) measurable_const),
        hmap t j, cond_apply measurableSet_Icc, cond_apply measurableSet_Icc,
        Icc_inter_sub_le, Set.inter_eq_self_of_subset_right hsub]
    rw [measureReal_def, hm_eq, ← measureReal_def, ← sub_max_eq_min]
    exact hIcc_lb hab hsub

private lemma coord_map_of_map_pi {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ny : ℕ}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin ny)} {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hw_meas : ∀ t : ℕ, Measurable (w t))
    (hmap : ∀ t : ℕ, μ.map (fun ω ↦ (w t ω).ofLp) = Measure.pi (fun _ : Fin ny ↦ μ₀)) :
    (∀ (t : ℕ) (j : Fin ny), Measurable (fun ω ↦ (w t ω).ofLp j)) ∧
      (∀ (t : ℕ) (j : Fin ny), μ.map (fun ω ↦ (w t ω).ofLp j) = μ₀) := by
  have hm : ∀ t : ℕ, Measurable (fun ω ↦ (w t ω).ofLp) := fun t ↦
    (PiLp.continuous_ofLp 2 (fun _ : Fin ny ↦ ℝ)).measurable.comp (hw_meas t)
  refine ⟨fun t j ↦ (measurable_pi_apply j).comp (hm t), fun t j ↦ ?_⟩
  have heval := (measurePreserving_eval (fun _ : Fin ny ↦ μ₀) j).map_eq
  rwa [← hmap t, Measure.map_map (measurable_pi_apply j) (hm t)] at heval

/-- Conditioning Lebesgue measure on $[-w_{\max}, w_{\max}]$ ($w_{\max} > 0$) yields a probability
measure (the uniform distribution on $[-w_{\max}, w_{\max}]$). -/
theorem isProbabilityMeasure_cond_Icc_volume {w_max : ℝ} (hw : 0 < w_max) :
    IsProbabilityMeasure ((volume : Measure ℝ)[|Set.Icc (-w_max) w_max]) := by
  have hvol : (volume : Measure ℝ) (Set.Icc (-w_max) w_max) = ENNReal.ofReal (2 * w_max) := by
    rw [Real.volume_Icc]; congr 1; ring
  refine cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [hvol]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · rw [hvol]; exact ENNReal.ofReal_ne_top

/-- **Boundary-visiting rate for coordinatewise uniform disturbances** (Li, Dasgupta, Musavi, and
Dullerud, ICML 2024): if each coordinate $(w_t)_j$ has marginal law equal to the uniform
distribution `(volume : Measure ℝ)[|Set.Icc (-w_max) w_max]` ($w_{\max} > 0$), then $w$ satisfies
`HasBoundaryVisiting` with $q_w(\ell) = \min(\ell / (2 w_{\max}), 1)$, which equals
$(1 / (2 w_{\max})) \ell$ for all $\ell \in (0, 2 w_{\max})$. -/
theorem hasBoundaryVisiting_of_coord_map_uniform
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ny : ℕ}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin ny)} {w_max : ℝ} (hw : 0 < w_max)
    (hw_meas : ∀ (t : ℕ) (j : Fin ny), Measurable (fun ω ↦ (w t ω).ofLp j))
    (hmap : ∀ (t : ℕ) (j : Fin ny),
      μ.map (fun ω ↦ (w t ω).ofLp j) = (volume : Measure ℝ)[|Set.Icc (-w_max) w_max]) :
    HasBoundaryVisiting w μ w_max (fun ℓ ↦ min (ℓ / (2 * w_max)) 1) ∧
      ∀ ℓ ∈ Set.Ioo 0 (2 * w_max), min (ℓ / (2 * w_max)) 1 = (1 / (2 * w_max)) * ℓ := by
  have hres := hasBoundaryVisiting_of_coord_map_slab (c := 1 / (2 * w_max)) hw (by positivity)
    hw_meas hmap (fun {a b} hab hsub ↦ by
      have hvol : (volume : Measure ℝ) (Set.Icc (-w_max) w_max) =
          ENNReal.ofReal (2 * w_max) := by rw [Real.volume_Icc]; congr 1; ring
      rw [measureReal_def, cond_apply measurableSet_Icc,
        Set.inter_eq_self_of_subset_right hsub, hvol, Real.volume_Icc, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
      exact le_of_eq (by ring))
  have hfun : ∀ ℓ : ℝ, (1 / (2 * w_max)) * min ℓ (2 * w_max) = min (ℓ / (2 * w_max)) 1 := fun ℓ ↦ by
    rcases le_total ℓ (2 * w_max) with h | h
    · rw [min_eq_left h, min_eq_left ((div_le_one (by positivity)).mpr h)]; ring
    · rw [min_eq_right h, min_eq_right ((one_le_div (by positivity)).mpr h)]; field_simp
  exact ⟨by simpa only [hfun] using hres.1, fun ℓ hℓ ↦ (hfun ℓ).symm.trans (hres.2 ℓ hℓ)⟩

/-- **Boundary-visiting rate for product-uniform disturbances on $[-w_{\max}, w_{\max}]^{n_y}$**:
specialization of `hasBoundaryVisiting_of_coord_map_uniform` when `(w t ·).ofLp` has pushforward
law `Measure.pi (fun _ : Fin ny ↦ (volume : Measure ℝ)[|Set.Icc (-w_max) w_max])`. -/
theorem hasBoundaryVisiting_of_map_pi_uniform
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ny : ℕ}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin ny)} {w_max : ℝ} (hw : 0 < w_max)
    (hw_meas : ∀ t : ℕ, Measurable (w t))
    (hmap : ∀ t : ℕ, μ.map (fun ω ↦ (w t ω).ofLp) =
      Measure.pi (fun _ : Fin ny ↦ (volume : Measure ℝ)[|Set.Icc (-w_max) w_max])) :
    HasBoundaryVisiting w μ w_max (fun ℓ ↦ min (ℓ / (2 * w_max)) 1) ∧
      ∀ ℓ ∈ Set.Ioo 0 (2 * w_max), min (ℓ / (2 * w_max)) 1 = (1 / (2 * w_max)) * ℓ := by
  have := isProbabilityMeasure_cond_Icc_volume hw
  obtain ⟨hc_meas, hc_map⟩ := coord_map_of_map_pi hw_meas hmap
  exact hasBoundaryVisiting_of_coord_map_uniform hw hc_meas hc_map

private lemma cond_Icc_gaussianReal_helper {w_max σ_w : ℝ} (hw : 0 < w_max) (hσ : 0 < σ_w) :
    (gaussianReal 0 ⟨σ_w ^ 2, sq_nonneg σ_w⟩) (Set.Icc (-w_max) w_max) ≠ 0 ∧
      ∀ {a b : ℝ}, a ≤ b → Set.Icc a b ⊆ Set.Icc (-w_max) w_max →
        ((1 / min (Real.sqrt (2 * Real.pi) * σ_w) (2 * w_max)) *
          Real.exp (-w_max ^ 2 / (2 * σ_w ^ 2))) * (b - a) ≤
          ((gaussianReal 0 ⟨σ_w ^ 2, sq_nonneg σ_w⟩)[|Set.Icc (-w_max) w_max]).real
            (Set.Icc a b) := by
  set v : ℝ≥0 := ⟨σ_w ^ 2, sq_nonneg σ_w⟩; set γ := gaussianReal 0 v
  have hv_coe : (v : ℝ) = σ_w ^ 2 := rfl
  have hv_ne : v ≠ 0 := fun h0 ↦ (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal h0)
  have hsqrt_denom : Real.sqrt (2 * Real.pi * (v : ℝ)) = Real.sqrt (2 * Real.pi) * σ_w := by
    rw [hv_coe, Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  have hpdf_cont : Continuous (gaussianPDFReal 0 v) := by
    rw [gaussianPDFReal_def]
    exact continuous_const.mul <| Real.continuous_exp.comp <|
      (((continuous_id.sub continuous_const).pow 2).neg).div_const (2 * (v : ℝ))
  have hpdf_bounds : ∀ u ∈ Set.Icc (-w_max) w_max,
      (Real.sqrt (2 * Real.pi) * σ_w)⁻¹ * Real.exp (-w_max ^ 2 / (2 * σ_w ^ 2)) ≤
        gaussianPDFReal 0 v u ∧ gaussianPDFReal 0 v u ≤ (Real.sqrt (2 * Real.pi) * σ_w)⁻¹ := by
    intro u hu; rw [gaussianPDFReal_def]; dsimp only; rw [sub_zero, hsqrt_denom, hv_coe]
    have hu_sq : u ^ 2 ≤ w_max ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) (abs_le.mpr hu) 2
    have hlo : Real.exp (-w_max ^ 2 / (2 * σ_w ^ 2)) ≤ Real.exp (-u ^ 2 / (2 * σ_w ^ 2)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have hhi : Real.exp (-u ^ 2 / (2 * σ_w ^ 2)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
    exact ⟨mul_le_mul_of_nonneg_left hlo (by positivity),
      (mul_le_mul_of_nonneg_left hhi (by positivity)).trans_eq (mul_one _)⟩
  have hint_lb : ∀ {a b : ℝ}, a ≤ b → Set.Icc a b ⊆ Set.Icc (-w_max) w_max →
      (b - a) * ((Real.sqrt (2 * Real.pi) * σ_w)⁻¹ * Real.exp (-w_max ^ 2 / (2 * σ_w ^ 2))) ≤
        ∫ u in Set.Icc a b, gaussianPDFReal 0 v u := fun {a b} hab hsub ↦ by
    have hm1 := setIntegral_mono_on (continuous_const.integrableOn_Icc (μ := volume))
      (hpdf_cont.integrableOn_Icc (μ := volume)) measurableSet_Icc
      fun u hu ↦ (hpdf_bounds u (hsub hu)).1
    rwa [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at hm1
  set Z := ∫ u in Set.Icc (-w_max) w_max, gaussianPDFReal 0 v u
  have hZ_pos : 0 < Z := by
    have hpos0 : 0 < (w_max - -w_max) *
        ((Real.sqrt (2 * Real.pi) * σ_w)⁻¹ * Real.exp (-w_max ^ 2 / (2 * σ_w ^ 2))) := by
      rw [sub_neg_eq_add]; positivity
    exact hpos0.trans_le (hint_lb (by linarith : -w_max ≤ w_max) Subset.rfl)
  have hγ_base : γ (Set.Icc (-w_max) w_max) = ENNReal.ofReal Z :=
    gaussianReal_apply_eq_integral 0 hv_ne _
  have hZ_le_one : Z ≤ 1 := by
    rw [← ENNReal.ofReal_le_one, ← hγ_base, ← measure_univ (μ := γ)]
    exact measure_mono (Set.subset_univ _)
  have hZ_le_rat : Z ≤ (2 * w_max) * (Real.sqrt (2 * Real.pi) * σ_w)⁻¹ := by
    have hm2 := setIntegral_mono_on (hpdf_cont.integrableOn_Icc (μ := volume))
      (continuous_const.integrableOn_Icc (μ := volume)) measurableSet_Icc
      fun u hu ↦ (hpdf_bounds u hu).2
    rwa [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
      show w_max - -w_max = 2 * w_max by ring, ENNReal.toReal_ofReal (by positivity)] at hm2
  have hdenom_pos : 0 < Real.sqrt (2 * Real.pi) * σ_w := by positivity
  have hZ_prod_le : Z * (Real.sqrt (2 * Real.pi) * σ_w) ≤
      min (Real.sqrt (2 * Real.pi) * σ_w) (2 * w_max) := by
    refine le_min (by simpa using mul_le_mul_of_nonneg_right hZ_le_one hdenom_pos.le) ?_
    have hm := mul_le_mul_of_nonneg_right hZ_le_rat hdenom_pos.le
    rwa [mul_assoc, inv_mul_cancel₀ hdenom_pos.ne', mul_one] at hm
  refine ⟨by rw [hγ_base]; exact (ENNReal.ofReal_pos.mpr hZ_pos).ne', fun {a b} hab hsub ↦ ?_⟩
  have hcond : (γ[|Set.Icc (-w_max) w_max]) (Set.Icc a b) =
      (ENNReal.ofReal Z)⁻¹ * ENNReal.ofReal (∫ u in Set.Icc a b, gaussianPDFReal 0 v u) := by
    rw [cond_apply measurableSet_Icc, Set.inter_eq_self_of_subset_right hsub, hγ_base,
      gaussianReal_apply_eq_integral 0 hv_ne]
  have hint_nn : 0 ≤ ∫ u in Set.Icc a b, gaussianPDFReal 0 v u :=
    le_trans (mul_nonneg (sub_nonneg.mpr hab) (by positivity)) (hint_lb hab hsub)
  rw [measureReal_def, hcond, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hZ_pos.le, ENNReal.toReal_ofReal hint_nn, inv_mul_eq_div]
  have hinv_le := inv_anti₀ (mul_pos hZ_pos hdenom_pos) hZ_prod_le
  calc (1 / min (Real.sqrt (2 * Real.pi) * σ_w) (2 * w_max)) *
          Real.exp (-w_max ^ 2 / (2 * σ_w ^ 2)) * (b - a)
      = (min (Real.sqrt (2 * Real.pi) * σ_w) (2 * w_max))⁻¹ *
          ((b - a) * Real.exp (-w_max ^ 2 / (2 * σ_w ^ 2))) := by ring
    _ ≤ (Z * (Real.sqrt (2 * Real.pi) * σ_w))⁻¹ *
          ((b - a) * Real.exp (-w_max ^ 2 / (2 * σ_w ^ 2))) :=
        mul_le_mul_of_nonneg_right hinv_le (mul_nonneg (sub_nonneg.mpr hab) (by positivity))
    _ = ((b - a) * ((Real.sqrt (2 * Real.pi) * σ_w)⁻¹ *
          Real.exp (-w_max ^ 2 / (2 * σ_w ^ 2)))) / Z := by
        field_simp [hZ_pos.ne', hdenom_pos.ne']
    _ ≤ (∫ u in Set.Icc a b, gaussianPDFReal 0 v u) / Z :=
        div_le_div_of_nonneg_right (hint_lb hab hsub) hZ_pos.le

/-- Conditioning $\mathcal{N}(0, \sigma_w^2)$ on $[-w_{\max}, w_{\max}]$ ($w_{\max}, \sigma_w >
0$) yields a probability measure (the symmetric truncated Gaussian distribution). -/
theorem isProbabilityMeasure_cond_Icc_gaussianReal {w_max σ_w : ℝ} (hw : 0 < w_max)
    (hσ : 0 < σ_w) :
    IsProbabilityMeasure
      ((gaussianReal 0 ⟨σ_w ^ 2, sq_nonneg σ_w⟩)[|Set.Icc (-w_max) w_max]) := by
  have hv : (⟨σ_w ^ 2, sq_nonneg σ_w⟩ : ℝ≥0) ≠ 0 :=
    fun h0 ↦ (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal h0)
  refine cond_isProbabilityMeasure_of_finite (cond_Icc_gaussianReal_helper hw hσ).1 ?_
  rw [gaussianReal_apply_eq_integral 0 hv]; exact ENNReal.ofReal_ne_top

/-- **Boundary-visiting rate for coordinatewise truncated-Gaussian disturbances** (Li, Dasgupta,
Musavi, and Dullerud, ICML 2024): if each coordinate $(w_t)_j$ has marginal law equal to
`(gaussianReal 0 ⟨σ_w ^ 2, sq_nonneg σ_w⟩)[|Set.Icc (-w_max) w_max]` ($w_{\max}, \sigma_w > 0$),
then $w$ satisfies `HasBoundaryVisiting` with
\[
  c_w = \frac{1}{\min(\sqrt{2\pi}\,\sigma_w,\, 2 w_{\max})}
    \exp\!\Bigl(-\frac{w_{\max}^2}{2\sigma_w^2}\Bigr),
  \qquad q_w(\ell) = c_w \min(\ell, 2 w_{\max}),
\]
which equals $c_w \ell$ for all $\ell \in (0, 2 w_{\max})$. -/
theorem hasBoundaryVisiting_of_coord_map_truncatedGaussian
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ny : ℕ}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin ny)} {w_max σ_w : ℝ} (hw : 0 < w_max) (hσ : 0 < σ_w)
    (hw_meas : ∀ (t : ℕ) (j : Fin ny), Measurable (fun ω ↦ (w t ω).ofLp j))
    (hmap : ∀ (t : ℕ) (j : Fin ny),
      μ.map (fun ω ↦ (w t ω).ofLp j) =
        (gaussianReal 0 ⟨σ_w ^ 2, sq_nonneg σ_w⟩)[|Set.Icc (-w_max) w_max]) :
    let c_w := (1 / min (Real.sqrt (2 * Real.pi) * σ_w) (2 * w_max)) *
      Real.exp (-w_max ^ 2 / (2 * σ_w ^ 2))
    HasBoundaryVisiting w μ w_max (fun ℓ ↦ c_w * min ℓ (2 * w_max)) ∧
      ∀ ℓ ∈ Set.Ioo 0 (2 * w_max), c_w * min ℓ (2 * w_max) = c_w * ℓ := by
  dsimp only
  have hmin : 0 < min (Real.sqrt (2 * Real.pi) * σ_w) (2 * w_max) :=
    lt_min (by positivity) (by positivity)
  exact hasBoundaryVisiting_of_coord_map_slab hw (by positivity) hw_meas hmap
    (cond_Icc_gaussianReal_helper hw hσ).2

/-- **Boundary-visiting rate for product truncated-Gaussian disturbances on
$[-w_{\max}, w_{\max}]^{n_y}$**: specialization of
`hasBoundaryVisiting_of_coord_map_truncatedGaussian` under product pushforward law on
$[-w_{\max}, w_{\max}]^{n_y}$. -/
theorem hasBoundaryVisiting_of_map_pi_truncatedGaussian
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ny : ℕ}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin ny)} {w_max σ_w : ℝ} (hw : 0 < w_max) (hσ : 0 < σ_w)
    (hw_meas : ∀ t : ℕ, Measurable (w t))
    (hmap : ∀ t : ℕ, μ.map (fun ω ↦ (w t ω).ofLp) = Measure.pi (fun _ : Fin ny ↦
      (gaussianReal 0 ⟨σ_w ^ 2, sq_nonneg σ_w⟩)[|Set.Icc (-w_max) w_max])) :
    let c_w := (1 / min (Real.sqrt (2 * Real.pi) * σ_w) (2 * w_max)) *
      Real.exp (-w_max ^ 2 / (2 * σ_w ^ 2))
    HasBoundaryVisiting w μ w_max (fun ℓ ↦ c_w * min ℓ (2 * w_max)) ∧
      ∀ ℓ ∈ Set.Ioo 0 (2 * w_max), c_w * min ℓ (2 * w_max) = c_w * ℓ := by
  have := isProbabilityMeasure_cond_Icc_gaussianReal hw hσ
  obtain ⟨hc_meas, hc_map⟩ := coord_map_of_map_pi hw_meas hmap
  exact hasBoundaryVisiting_of_coord_map_truncatedGaussian hw hσ hc_meas hc_map

/-- **Non-vacuity witness**: there exists a concrete infinite-horizon probability space
$(\Omega, \mathcal{F}, \mu)$ with filtration $(\mathcal{F}_t)_{t \in \mathbb{N}}$, adapted
bounded regressor $x$, and i.i.d. uniform disturbance $w$ on $[-1, 1]$ jointly satisfying every
hypothesis of `measureReal_smeDiameter_gt_le` and
`measureReal_smeDiameter_le_of_linear_boundary`. -/
theorem exists_nontrivial_sme_boundaryVisiting_witness :
    ∃ (Ω : Type) (m₀ : MeasurableSpace Ω) (μ : @Measure Ω m₀) (ℱ : Filtration ℕ m₀)
      (x w : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
      @IsProbabilityMeasure Ω m₀ μ ∧
      IsBlockMartingaleSmallBall x ℱ μ 1
        ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (1 / 2) ∧
      (∀ t, StronglyMeasurable[ℱ (t + 1)] (w t)) ∧
      (∀ t, @Indep Ω (MeasurableSpace.comap (w t) inferInstance) (ℱ t) m₀ μ) ∧
      (∀ t, ∀ᵐ ω ∂μ, ‖x t ω‖ ≤ 1) ∧
      (∀ t, ∀ᵐ ω ∂μ, ‖(w t ω).ofLp‖ ≤ 1) ∧
      @HasBoundaryVisiting Ω m₀ 1 w μ 1 (fun ℓ ↦ min (ℓ / 2) 1) := by
  classical
  let μ₁ : Measure ℝ := (volume : Measure ℝ)[|Set.Icc (-1 : ℝ) 1]
  have hμ₁_prob : IsProbabilityMeasure μ₁ := isProbabilityMeasure_cond_Icc_volume zero_lt_one
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ₁)
  let rFn : ∀ t : ℕ, (ℕ → ℝ) → (Finset.range t → ℝ) := fun t ↦ Finset.restrict (Finset.range t)
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
    { seq := fun t ↦ MeasurableSpace.comap (rFn t) inferInstance
      mono' := fun s t hst ↦ by
        dsimp only
        let proj : (Finset.range t → ℝ) → (Finset.range s → ℝ) :=
          fun f i ↦ f ⟨i.val, Finset.range_mono hst i.property⟩
        have hproj : Measurable proj := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
        have heq : rFn s = proj ∘ rFn t := rfl
        rw [heq, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hproj.comap_le
      le' := fun t ↦ (Finset.measurable_restrict (Finset.range t)).comap_le }
  let w : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 1) :=
    fun t ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ω t)
  let x : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 1) := fun t ω ↦
    match t with
    | 0 => 0
    | s + 1 => WithLp.toLp 2 (fun _ : Fin 1 ↦ if 0 ≤ ω s then (1 : ℝ) else (-1 : ℝ))
  have hw_sm : ∀ t, StronglyMeasurable[ℱ (t + 1)] (w t) := fun t ↦ by
    let φ : (Finset.range (t + 1) → ℝ) → EuclideanSpace ℝ (Fin 1) := fun r ↦
      WithLp.toLp 2 (fun _ : Fin 1 ↦ r ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t)⟩)
    have hφ : Measurable φ := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    exact (hφ.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hx_sm : StronglyAdapted ℱ x := fun t ↦ by
    cases t with
    | zero => exact stronglyMeasurable_const
    | succ s =>
      let ψ : (Finset.range (s + 1) → ℝ) → EuclideanSpace ℝ (Fin 1) := fun r ↦
        WithLp.toLp 2 (fun _ : Fin 1 ↦
          if 0 ≤ r ⟨s, Finset.mem_range.mpr (Nat.lt_succ_self s)⟩ then (1 : ℝ) else (-1 : ℝ))
      have hψ : Measurable ψ := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun _ ↦ Measurable.ite
          (measurableSet_le measurable_const (measurable_pi_apply _))
          measurable_const measurable_const)
      exact (hψ.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hbmsb : IsBlockMartingaleSmallBall x ℱ μ 1
      ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (1 / 2) := by
    rw [isBlockMartingaleSmallBall_iff]
    refine ⟨Nat.zero_lt_one, by simpa using Matrix.PosDef.one, by norm_num, by norm_num,
      hx_sm, fun t v hv ↦ ?_⟩
    have hset_univ : {ω' : ℕ → ℝ |
        Real.sqrt ⟪v, (((1 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin v⟫_ℝ ≤
          |⟪v, x (t + 1) ω'⟫_ℝ|} = Set.univ := by
      ext ω'; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hlhs : Real.sqrt ⟪v,
          (((1 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin v⟫_ℝ = 1 := by
        simp [Matrix.toEuclideanLin, hv]
      have hrhs : |⟪v, x (t + 1) ω'⟫_ℝ| = 1 := by
        have hv1 : |v.ofLp 0| = 1 := by
          have hnsq : ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 := by
            simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
          rw [hv, one_pow] at hnsq
          exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, ← hnsq, one_pow])
        simp only [x, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
        split_ifs <;> simp [hv1]
      rw [hlhs, hrhs]
    have hIcc : (Finset.Icc 1 1 : Finset ℕ) = {1} := rfl
    simp only [hIcc, Finset.sum_singleton, Nat.cast_one, div_one, one_mul, hset_univ,
      Set.indicator_univ]
    rw [condExp_const (ℱ.le t)]; exact ae_of_all _ fun _ ↦ by norm_num
  have hw_indep : ∀ t, Indep (MeasurableSpace.comap (w t) inferInstance) (ℱ t) μ := fun t ↦ by
    have hfin := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ₁)
      (fun _ : ℕ ↦ measurable_id)).indepFun_finset ({t} : Finset ℕ) (Finset.range t)
      (by simp) (fun i ↦ measurable_pi_apply i)
    let φ : (({t} : Finset ℕ) → ℝ) → EuclideanSpace ℝ (Fin 1) :=
      fun f ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ f ⟨t, Finset.mem_singleton_self t⟩)
    have hφ : Measurable φ := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    exact (IndepFun_iff_Indep (w t) (Finset.restrict (Finset.range t)) μ).mp
      (hfin.comp hφ measurable_id)
  have hx_bound : ∀ t, ∀ᵐ ω ∂μ, ‖x t ω‖ ≤ 1 := fun t ↦ ae_of_all _ fun ω ↦ by
    cases t with
    | zero => simp [x]
    | succ s =>
      have hsq : ‖x (s + 1) ω‖ ^ 2 = 1 := by
        simp only [x, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
        split_ifs <;> norm_num
      nlinarith [norm_nonneg (x (s + 1) ω)]
  have hmap_coord : ∀ (t : ℕ) (j : Fin 1), μ.map (fun ω ↦ (w t ω).ofLp j) = μ₁ := fun t _ ↦
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μ₁) t
  have hw_bound : ∀ t, ∀ᵐ ω ∂μ, ‖(w t ω).ofLp‖ ≤ 1 := fun t ↦ by
    rw [ae_iff]
    have hsub : {ω : ℕ → ℝ | ¬ ‖(w t ω).ofLp‖ ≤ 1} =
        (fun ω : ℕ → ℝ ↦ ω t) ⁻¹' (Set.Icc (-1 : ℝ) 1)ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc]
      refine not_congr ?_
      rw [pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_one]
      simpa only [w, Real.norm_eq_abs] using abs_le
    rw [hsub, ← Measure.map_apply (measurable_pi_apply t) measurableSet_Icc.compl,
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μ₁) t]
    dsimp only [μ₁]
    rw [cond_apply measurableSet_Icc, Set.inter_compl_self, measure_empty, mul_zero]
  have hbv : HasBoundaryVisiting w μ 1 (fun ℓ ↦ min (ℓ / 2) 1) := by
    have h1 := (hasBoundaryVisiting_of_coord_map_uniform (w := w) (μ := μ) zero_lt_one
      (fun t _ ↦ measurable_pi_apply t) hmap_coord).1
    simpa only [mul_one] using h1
  exact ⟨ℕ → ℝ, inferInstance, μ, ℱ, x, w, inferInstance, hbmsb, hw_sm, hw_indep,
    hx_bound, hw_bound, hbv⟩

end NoiseDistributionsAndWitness

end ProbabilityTheory
