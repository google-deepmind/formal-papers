module

public import PaperLib.Probability.EmpiricalProcess.GineGuillouExpectation

import PaperLib.Probability.EmpiricalProcess.MaximalBernsteinBousquet
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Giné–Guillou Polynomial-Covering Maximal Tail Bound

Maximal finite-horizon exponential tail inequality for suprema of partial sums of independent
centered bounded random functions satisfying polynomial uniform empirical $L^2$ covering bounds,
plus a universe-polymorphic nontrivial joint non-vacuity witness on `ULift.{u} (Fin 4 → ℝ)` under
standard Lean axioms.

## Main declarations

- `ProbabilityTheory.gineGuillouThresholdConst`,
  `ProbabilityTheory.gineGuillouThresholdConst_def`,
  `ProbabilityTheory.gineGuillouThresholdConst_pos`: threshold constant in the maximal tail bound.
- `ProbabilityTheory.gineGuillouDecayConst`, `ProbabilityTheory.gineGuillouDecayConst_def`,
  `ProbabilityTheory.gineGuillouDecayConst_pos`: exponential decay constant.
- `ProbabilityTheory.measureReal_exists_le_iSup_abs_sum_gt_le_of_polynomial_covering`: Giné–Guillou
  maximal exponential tail inequality.
- `ProbabilityTheory.exists_nontrivial_gine_guillou_and_cube_covering_witness`: universe-polymorphic
  nontrivial joint witness for Giné–Guillou and Lipschitz-cube empirical $L^2$ covering.

## References

* Cheikh Tidiane Seck, Salha Mamane, *Strong uniform convergence rates of the linear wavelet
  estimator of a multivariate copula density*, arXiv:2303.05627 (2023) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Giné–Guillou Maximal Exponential Tail Constants and Inequality -/

/-- Lower threshold constant `C₁ = 2 * (2 * K_exp + √(2 * (1 + 2 * K_exp)) + 1)` in the
Giné–Guillou maximal exponential tail bound. -/
def gineGuillouThresholdConst (C_cov v : ℝ) : ℝ :=
  let K_exp := gineGuillouExpConst C_cov v
  2 * (2 * K_exp + √(2 * (1 + 2 * K_exp)) + 1)

/-- Definitional expansion of `gineGuillouThresholdConst`. -/
theorem gineGuillouThresholdConst_def (C_cov v : ℝ) :
    gineGuillouThresholdConst C_cov v =
      2 * (2 * gineGuillouExpConst C_cov v +
        √(2 * (1 + 2 * gineGuillouExpConst C_cov v)) + 1) := by rfl

/-- Positivity of `gineGuillouThresholdConst`. -/
theorem gineGuillouThresholdConst_pos (C_cov v : ℝ) :
    0 < gineGuillouThresholdConst C_cov v := by
  have hK := gineGuillouExpConst_pos C_cov v
  rw [gineGuillouThresholdConst_def]; positivity

/-- Exponential decay constant `(4 * (2 * (1 + 2 * K_exp) + (2 / 3) * max 0 C₂))⁻¹` in the
Giné–Guillou maximal exponential tail bound. -/
def gineGuillouDecayConst (C_cov v C₂ : ℝ) : ℝ :=
  (4 * (2 * (1 + 2 * gineGuillouExpConst C_cov v) + (2 / 3) * max 0 C₂))⁻¹

/-- Definitional expansion of `gineGuillouDecayConst`. -/
theorem gineGuillouDecayConst_def (C_cov v C₂ : ℝ) :
    gineGuillouDecayConst C_cov v C₂ =
      (4 * (2 * (1 + 2 * gineGuillouExpConst C_cov v) + (2 / 3) * max 0 C₂))⁻¹ := by rfl

/-- Positivity of `gineGuillouDecayConst`. -/
theorem gineGuillouDecayConst_pos (C_cov v C₂ : ℝ) :
    0 < gineGuillouDecayConst C_cov v C₂ := by
  have hK := gineGuillouExpConst_pos C_cov v
  have hC₂ : 0 ≤ max 0 C₂ := le_max_left 0 C₂
  rw [gineGuillouDecayConst_def]; positivity

private lemma gineGuillou_tail_algebra {n_r U σ C_cov v C₂ t E σsq : ℝ}
    (hn : 0 < n_r) (hU : 0 < U) (hσ : 0 < σ) (hσU : σ ≤ U / 2)
    (hE_nn : 0 ≤ E) (hσsq_nn : 0 ≤ σsq) (hσsq_le : σsq ≤ n_r * σ ^ 2)
    (hn_cond : U ^ 2 * Real.log (U / σ) ≤ n_r * σ ^ 2)
    (hE_le : E ≤ gineGuillouExpConst C_cov v * √(n_r * σ ^ 2 * Real.log (U / σ)))
    (ht_lo : gineGuillouThresholdConst C_cov v * √(n_r * σ ^ 2 * Real.log (U / σ)) ≤ t)
    (ht_hi : t ≤ C₂ * (n_r * σ ^ 2) / U) :
    let s₀ := √(2 * (σsq + 2 * U * E) * Real.log 2) + (2 / 3) * U * Real.log 2
    0 < t - (2 * E + s₀) ∧
      gineGuillouDecayConst C_cov v C₂ * t ^ 2 / (n_r * σ ^ 2) ≤
        (t - (2 * E + s₀)) ^ 2 / (2 * (σsq + 2 * U * E) + (2 / 3) * U * (t - (2 * E + s₀))) := by
  intro s₀
  let K_exp := gineGuillouExpConst C_cov v
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogUσ_ge : Real.log 2 ≤ Real.log (U / σ) :=
    Real.log_le_log zero_lt_two ((le_div_iff₀ hσ).mpr (by linarith))
  have hlogUσ_pos : 0 < Real.log (U / σ) := hlog2_pos.trans_le hlogUσ_ge
  let S_rad : ℝ := √(n_r * σ ^ 2 * Real.log (U / σ))
  have hS_pos : 0 < S_rad := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S_rad ^ 2 = n_r * σ ^ 2 * Real.log (U / σ) := Real.sq_sqrt (by positivity)
  have hK_pos : 0 < K_exp := gineGuillouExpConst_pos C_cov v
  have hUS_le : U * S_rad ≤ n_r * σ ^ 2 := by
    have hsq : (U * S_rad) ^ 2 ≤ (n_r * σ ^ 2) ^ 2 := by
      rw [mul_pow, hS_sq]
      calc U ^ 2 * (n_r * σ ^ 2 * Real.log (U / σ))
          = (U ^ 2 * Real.log (U / σ)) * (n_r * σ ^ 2) := by ring
        _ ≤ (n_r * σ ^ 2) * (n_r * σ ^ 2) := mul_le_mul_of_nonneg_right hn_cond (by positivity)
        _ = (n_r * σ ^ 2) ^ 2 := (sq _).symm
    exact (Real.sqrt_sq (by positivity)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))
  have hV_le : σsq + 2 * U * E ≤ (1 + 2 * K_exp) * (n_r * σ ^ 2) := by
    have h1 : 2 * U * E ≤ 2 * K_exp * (U * S_rad) := by
      linarith [mul_le_mul_of_nonneg_left hE_le (show 0 ≤ 2 * U by positivity)]
    linarith [mul_le_mul_of_nonneg_left hUS_le (show 0 ≤ 2 * K_exp by positivity)]
  have hUlog_le : U * Real.log (U / σ) ≤ S_rad := by
    have hsq : (U * Real.log (U / σ)) ^ 2 ≤ S_rad ^ 2 := by
      rw [hS_sq]
      calc (U * Real.log (U / σ)) ^ 2 = U ^ 2 * Real.log (U / σ) * Real.log (U / σ) := by ring
        _ ≤ n_r * σ ^ 2 * Real.log (U / σ) :=
          mul_le_mul_of_nonneg_right hn_cond hlogUσ_pos.le
    exact (Real.sqrt_sq (by positivity)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hS_pos.le))
  have hs₀_le : s₀ ≤ (√(2 * (1 + 2 * K_exp)) + 1) * S_rad := by
    have h1 : 2 * (σsq + 2 * U * E) ≤ 2 * ((1 + 2 * K_exp) * (n_r * σ ^ 2)) := by
      linarith [hV_le]
    have hrt : √(2 * (σsq + 2 * U * E) * Real.log 2) ≤ √(2 * (1 + 2 * K_exp)) * S_rad :=
      (Real.sqrt_le_sqrt (mul_le_mul h1 hlogUσ_ge hlog2_pos.le (by positivity))).trans_eq (by
        dsimp only [S_rad]; rw [← Real.sqrt_mul (by positivity)]
        congr 1; ring)
    have h2 : (2 / 3 : ℝ) * U * Real.log 2 ≤ (2 / 3 : ℝ) * (U * Real.log (U / σ)) := by
      linarith [mul_le_mul_of_nonneg_left hlogUσ_ge (show 0 ≤ (2 / 3 : ℝ) * U by positivity)]
    have hlin : (2 / 3 : ℝ) * U * Real.log 2 ≤ S_rad := by linarith [hUlog_le]
    dsimp only [s₀]; linarith
  have hshift_le : 2 * E + s₀ ≤ gineGuillouThresholdConst C_cov v * S_rad / 2 := by
    rw [gineGuillouThresholdConst_def]; dsimp only [K_exp] at hs₀_le ⊢; linarith
  have ht_pos : 0 < t :=
    lt_of_lt_of_le (mul_pos (gineGuillouThresholdConst_pos C_cov v) hS_pos) ht_lo
  let u : ℝ := t - (2 * E + s₀)
  have hu_ge : t / 2 ≤ u := by dsimp only [u]; linarith
  have hu_pos : 0 < u := lt_of_lt_of_le (half_pos ht_pos) hu_ge
  refine ⟨hu_pos, ?_⟩
  have hu_le_t : u ≤ t := by
    have hs₀_nn : 0 ≤ s₀ := by dsimp only [s₀]; positivity
    dsimp only [u]; linarith
  have hC₂_nn : 0 ≤ C₂ := ((mul_pos_iff_of_pos_right (by positivity)).mp
    ((div_pos_iff_of_pos_right hU).mp (ht_pos.trans_le ht_hi))).le
  have hden_pos : 0 < 2 * (σsq + 2 * U * E) + (2 / 3) * U * u := by positivity
  have hden_le : 2 * (σsq + 2 * U * E) + (2 / 3) * U * u ≤
      (2 * (1 + 2 * K_exp) + (2 / 3) * max 0 C₂) * (n_r * σ ^ 2) := by
    have hu_hi : U * u ≤ max 0 C₂ * (n_r * σ ^ 2) := by
      have : U * t ≤ C₂ * (n_r * σ ^ 2) :=
        (mul_le_mul_of_nonneg_left ht_hi hU.le).trans_eq (by field_simp)
      rw [max_eq_right hC₂_nn]; linarith [mul_le_mul_of_nonneg_left hu_le_t hU.le]
    linarith [hV_le]
  calc gineGuillouDecayConst C_cov v C₂ * t ^ 2 / (n_r * σ ^ 2)
      = (t ^ 2 / 4) / ((2 * (1 + 2 * K_exp) + (2 / 3) * max 0 C₂) * (n_r * σ ^ 2)) := by
        rw [gineGuillouDecayConst_def]; dsimp only [K_exp]
        have : 0 < 2 * (1 + 2 * gineGuillouExpConst C_cov v) + (2 / 3) * max 0 C₂ := by
          have : 0 ≤ max 0 C₂ := le_max_left 0 C₂; positivity
        field_simp
    _ ≤ u ^ 2 / ((2 * (1 + 2 * K_exp) + (2 / 3) * max 0 C₂) * (n_r * σ ^ 2)) :=
        div_le_div_of_nonneg_right (by
          linarith [pow_le_pow_left₀ (half_pos ht_pos).le hu_ge 2,
            show (t / 2) ^ 2 = t ^ 2 / 4 by ring]) (by positivity)
    _ ≤ u ^ 2 / (2 * (σsq + 2 * U * E) + (2 / 3) * U * u) :=
        div_le_div_of_nonneg_left (sq_nonneg u) hden_pos hden_le

/-- **Giné–Guillou maximal exponential tail bound**: under the polynomial-covering hypotheses of
`integral_iSup_abs_sum_le_of_polynomial_covering`, for every `t` satisfying
`gineGuillouThresholdConst C_cov v * √(n * σ^2 * log (U / σ)) ≤ t` and
`t ≤ C₂ * (n * σ^2) / U`,
`μ.real {ω | ∃ k ≤ n, t ≤ ⨆ j, |∑_{i < k} f j (X i ω)|}` is bounded by
`2 * exp (-(gineGuillouDecayConst C_cov v C₂ * t^2 / (n * σ^2)))`. -/
theorem measureReal_exists_le_iSup_abs_sum_gt_le_of_polynomial_covering {Ω S ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure S} [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → S}
    (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P)
    [Countable ι] [Nonempty ι] {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {U σ C_cov v C₂ t : ℝ} (hU : 0 < U) (hσ : 0 < σ) (hσU : σ ≤ U / 2)
    (hC_cov : 1 ≤ C_cov) (hv : 1 ≤ v) (hbound : ∀ j a, |f j a| ≤ U)
    (hmean : ∀ j, ∫ a, f j a ∂P = 0) (hvar : ∀ j, ∫ a, (f j a) ^ 2 ∂P ≤ σ ^ 2)
    (hcov : ∀ x : Fin n → S, ∀ ε : ℝ, 0 < ε → ε ≤ U →
      ((Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' Set.range f)).toNat : ℝ) ≤
        C_cov * (U / ε) ^ v)
    (hn_cond : U ^ 2 * Real.log (U / σ) ≤ (n : ℝ) * σ ^ 2)
    (ht_lo : gineGuillouThresholdConst C_cov v * √((n : ℝ) * σ ^ 2 * Real.log (U / σ)) ≤ t)
    (ht_hi : t ≤ C₂ * ((n : ℝ) * σ ^ 2) / U) :
    μ.real {ω | ∃ k ≤ n, t ≤ ⨆ j,
        |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), f j (X i ω)|} ≤
      2 * Real.exp (-(gineGuillouDecayConst C_cov v C₂ * t ^ 2 / ((n : ℝ) * σ ^ 2))) := by
  have hlogUσ_pos : 0 < Real.log (U / σ) := (Real.log_pos (by norm_num)).trans_le
    (Real.log_le_log zero_lt_two ((le_div_iff₀ hσ).mpr (by linarith)))
  have hn_pos_real : (0 : ℝ) < n := (mul_pos_iff_of_pos_right (sq_pos_of_pos hσ)).mp
    ((mul_pos (sq_pos_of_pos hU) hlogUσ_pos).trans_le hn_cond)
  let Z : Ω → ℝ := fun ω ↦ ⨆ j, |∑ i : Fin n, f j (X i ω)|
  let E : ℝ := ∫ ω, Z ω ∂μ
  let σsq : ℝ := ⨆ j, ∑ i : Fin n, ∫ ω, (f j (X i ω)) ^ 2 ∂μ
  let s₀ : ℝ := √(2 * (σsq + 2 * U * E) * Real.log 2) + (2 / 3) * U * Real.log 2
  have hE_le := integral_iSup_abs_sum_le_of_polynomial_covering hX h_indep hlaw hf hU hσ hσU hC_cov
    hv hbound hmean hvar hcov hn_cond
  have hσsq_le : σsq ≤ (n : ℝ) * σ ^ 2 := ciSup_le fun j ↦
    (Finset.sum_le_sum (g := fun _ : Fin n ↦ σ ^ 2) fun i _ ↦ by
      rw [← integral_map (hX i).aemeasurable ((hf j).pow_const 2).aestronglyMeasurable, hlaw i]
      exact hvar j).trans_eq (by simp)
  obtain ⟨hu_pos, htail_alg⟩ := gineGuillou_tail_algebra hn_pos_real hU hσ hσU
    (integral_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _)
    (Real.iSup_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    hσsq_le hn_cond hE_le ht_lo ht_hi
  have hmean_X : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0 := fun j i ↦ by
    rw [← integral_map (hX i).aemeasurable (hf j).aestronglyMeasurable, hlaw i]; exact hmean j
  have hbous := measureReal_exists_le_iSup_abs_sum_gt_le_bousquet hX h_indep hf hU.le hbound
    hmean_X hu_pos.le
  rw [show {ω | ∃ k ≤ n, t ≤ ⨆ j,
      |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), f j (X i ω)|} =
      {ω | ∃ k ≤ n, 2 * E + s₀ + (t - (2 * E + s₀)) ≤ ⨆ j,
        |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), f j (X i ω)|} from by
    ext ω; simp [add_sub_cancel]]
  exact hbous.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg htail_alg))
    zero_le_two)

/-! ### 2. Universe-Polymorphic Nontrivial Joint Witness -/

private def radClip : ℝ → ℝ := fun x ↦ max (-1) (min 1 x)

private lemma radClip_meas : Measurable radClip :=
  measurable_const.max (measurable_const.min measurable_id)

private lemma radClip_abs (x : ℝ) : |radClip x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma radClip_neg_one : radClip (-1) = -1 := by simp only [radClip]; norm_num

private lemma radClip_one : radClip 1 = 1 := by simp only [radClip]; norm_num

/-- Nontrivial universe-polymorphic non-vacuity witness for the Giné–Guillou polynomial-covering
bounds and Lipschitz-cube empirical $L^2$ covering bound on `ULift.{u} (Fin 4 → ℝ)` equipped with
the pushforward of `Measure.pi (fun _ ↦ rademacherMeasure)`, with `U = 2`, `σ = 1`, `C_cov = 3`,
`v = 1`, and positive expected supremum. -/
theorem exists_nontrivial_gine_guillou_and_cube_covering_witness.{u} :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (P : Measure ℝ) (_ : IsProbabilityMeasure P)
      (X : Fin 4 → Ω → ℝ) (f : ℕ → ℝ → ℝ) (U σ C_cov v C₂ t : ℝ),
      (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧ (∀ i, μ.map (X i) = P) ∧
      (∀ j, Measurable (f j)) ∧ 0 < U ∧ 0 < σ ∧ σ ≤ U / 2 ∧ 1 ≤ C_cov ∧ 1 ≤ v ∧
      (∀ j a, |f j a| ≤ U) ∧ (∀ j, ∫ a, f j a ∂P = 0) ∧ (∀ j, ∫ a, (f j a) ^ 2 ∂P ≤ σ ^ 2) ∧
      (∀ x : Fin 4 → ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ U →
        ((Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' Set.range f)).toNat : ℝ) ≤
          C_cov * (U / ε) ^ v) ∧
      U ^ 2 * Real.log (U / σ) ≤ (4 : ℝ) * σ ^ 2 ∧
      gineGuillouThresholdConst C_cov v * √((4 : ℝ) * σ ^ 2 * Real.log (U / σ)) ≤ t ∧
      t ≤ C₂ * ((4 : ℝ) * σ ^ 2) / U ∧
      0 < ∫ ω, (⨆ j, |∑ i : Fin 4, f j (X i ω)|) ∂μ := by
  let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let ν : Fin 4 → Measure ℝ := fun _ ↦ P
  let μ₀ : Measure (Fin 4 → ℝ) := Measure.pi ν
  let eU : (Fin 4 → ℝ) ≃ᵐ ULift.{u} (Fin 4 → ℝ) := MeasurableEquiv.ulift.symm
  let μ : Measure (ULift.{u} (Fin 4 → ℝ)) := μ₀.map eU
  have : IsProbabilityMeasure μ := ⟨by
    rw [show μ = μ₀.map eU by rfl, Measure.map_apply eU.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let X₀ : Fin 4 → (Fin 4 → ℝ) → ℝ := fun i ω ↦ ω i
  let X : Fin 4 → ULift.{u} (Fin 4 → ℝ) → ℝ := fun i ω ↦ X₀ i ω.down
  let φ : (Fin 1 → ℝ) → ℝ → ℝ := fun w x ↦ w 0 * radClip x
  let f : ℕ → ℝ → ℝ := fun k ↦ φ (fun _ ↦ (k : ℝ) / ((k : ℝ) + 1))
  have hX₀ : ∀ i, Measurable (X₀ i) := fun i ↦ measurable_pi_apply i
  have hX : ∀ i, Measurable (X i) := fun i ↦ (hX₀ i).comp eU.symm.measurable
  have h_indep₀ : iIndepFun X₀ μ₀ := iIndepFun_pi fun _ ↦ aemeasurable_id
  have h_indep : iIndepFun X μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro T sets hsets
    have hpre : ∀ i, X i ⁻¹' sets i = eU.symm ⁻¹' (X₀ i ⁻¹' sets i) := fun _ ↦ rfl
    have hset_meas : ∀ i ∈ T, MeasurableSet (eU.symm ⁻¹' (X₀ i ⁻¹' sets i)) := fun i hi ↦
      ((hsets i hi).preimage (hX₀ i)).preimage eU.symm.measurable
    have hinter : (⋂ i ∈ T, X i ⁻¹' sets i) = eU.symm ⁻¹' (⋂ i ∈ T, X₀ i ⁻¹' sets i) := by
      simp_rw [hpre, Set.preimage_iInter₂]
    have hmeas_inter : MeasurableSet (eU.symm ⁻¹' (⋂ i ∈ T, X₀ i ⁻¹' sets i)) :=
      (MeasurableSet.biInter T.countable_toSet fun i hi ↦ (hsets i hi).preimage (hX₀ i)).preimage
        eU.symm.measurable
    have hcomp_eq : ∀ S : Set (Fin 4 → ℝ), eU ⁻¹' (eU.symm ⁻¹' S) = S := fun S ↦ by
      ext ω₀; simp [eU]
    rw [hinter, Measure.map_apply eU.measurable hmeas_inter, hcomp_eq,
      h_indep₀.measure_inter_preimage_eq_mul T hsets]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hpre, Measure.map_apply eU.measurable (hset_meas i hi), hcomp_eq]
  have hmap₀ : ∀ i, μ₀.map (X₀ i) = P := fun i ↦ (measurePreserving_eval ν i).map_eq
  have hmap : ∀ i, μ.map (X i) = P := fun i ↦ by
    have hcomp : X i ∘ eU = X₀ i := by ext ω₀; rfl
    rw [show μ = μ₀.map eU by rfl, Measure.map_map (hX i) eU.measurable, hcomp, hmap₀ i]
  have hf_m : ∀ j, Measurable (f j) := fun j ↦ measurable_const.mul radClip_meas
  have hk_mem : ∀ k : ℕ, (0 : ℝ) ≤ (k : ℝ) / ((k : ℝ) + 1) ∧ (k : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
    fun k ↦ ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have hf_bd : ∀ j a, |f j a| ≤ 2 := fun j a ↦ by
    rw [show f j a = ((j : ℝ) / ((j : ℝ) + 1)) * radClip a by rfl, abs_mul,
      abs_of_nonneg (hk_mem j).1]
    nlinarith [radClip_abs a, (hk_mem j).2, abs_nonneg (radClip a)]
  have hcov : ∀ x : Fin 4 → ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 2 →
      ((Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' Set.range f)).toNat : ℝ) ≤
        3 * (2 / ε) ^ (1 : ℝ) := by
    intro x ε hε0 hε2
    let K : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
    have hsub : toEmpiricalL2 x '' Set.range f ⊆ toEmpiricalL2 x '' (φ '' K) := by
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨f k, ⟨fun _ ↦ (k : ℝ) / ((k : ℝ) + 1), fun _ _ ↦ hk_mem k, rfl⟩, rfl⟩
    have h_enat := Metric.coveringNumber_subset_le (ε := Real.toNNReal ε) hsub
    rw [show Real.toNNReal ε / 2 = Real.toNNReal (ε / 2) by
      apply NNReal.coe_injective; push_cast
      rw [Real.coe_toNNReal _ hε0.le, Real.coe_toNNReal _ (by positivity)]] at h_enat
    have hne : Metric.coveringNumber (Real.toNNReal (ε / 2)) (toEmpiricalL2 x '' (φ '' K)) ≠ ⊤ :=
      coveringNumber_empiricalL2_ne_top_of_bdd x (M := 1) (by
        rintro _ ⟨w, hw, rfl⟩ a
        have hw0 := (Set.mem_pi.mp hw) 0 (Set.mem_univ 0)
        rw [abs_mul, abs_of_nonneg hw0.1]; nlinarith [radClip_abs a, hw0.2, abs_nonneg (radClip a)])
        (Real.toNNReal_pos.mpr (by positivity))
    have hcast : ((Metric.coveringNumber (Real.toNNReal ε)
        (toEmpiricalL2 x '' Set.range f)).toNat : ℝ) ≤
        ((Metric.coveringNumber (Real.toNNReal (ε / 2)) (toEmpiricalL2 x '' (φ '' K))).toNat : ℝ) :=
      Nat.cast_le.mpr (ENat.toNat_le_of_le_natCast (h_enat.trans_eq (ENat.natCast_toNat hne).symm))
    have hcube := coveringNumber_empiricalL2_lipschitz_cube_le x (d := 1) (φ := φ) (K := K)
      (L := 1) zero_le_one (fun w₁ w₂ a ↦ by
        rw [one_mul, show φ w₁ a - φ w₂ a = (w₁ 0 - w₂ 0) * radClip a by dsimp only [φ]; ring,
          abs_mul]
        calc |w₁ 0 - w₂ 0| * |radClip a| ≤ ‖w₁ - w₂‖ * 1 :=
              mul_le_mul (norm_le_pi_norm (w₁ - w₂) 0) (radClip_abs a)
                (abs_nonneg _) (norm_nonneg _)
          _ = ‖w₁ - w₂‖ := mul_one _)
      (a := fun _ ↦ 0) (δ := 1) zero_le_one (fun w hw m hm ↦ by
        have hmem := (Set.mem_pi.mp hw) m hm; simpa using hmem)
      (ε := ε / 2) (by positivity)
    refine hcast.trans (hcube.trans ?_)
    have h1_le : 1 ≤ 2 / ε := (one_le_div hε0).mpr hε2
    rw [pow_one, Real.rpow_one]
    calc 1 + 2 * 1 * 1 / (ε / 2) = 1 + 4 / ε := by ring
      _ ≤ 2 / ε + 4 / ε := by linarith
      _ = 3 * (2 / ε) := by ring
  have hn_cond : (2 : ℝ) ^ 2 * Real.log (2 / 1) ≤ (4 : ℝ) * 1 ^ 2 := by
    have hlog2 : Real.log 2 < 1 := Real.log_lt_iff_lt_exp zero_lt_two |>.mpr
      (by linarith [Real.add_one_lt_exp one_ne_zero])
    norm_num; linarith
  let t : ℝ := gineGuillouThresholdConst 3 1 * √((4 : ℝ) * 1 ^ 2 * Real.log (2 / 1))
  let C₂ : ℝ := t / 2
  have hpos_E : 0 < ∫ ω, (⨆ j, |∑ i : Fin 4, f j (X i ω)|) ∂μ := by
    let Z : ULift.{u} (Fin 4 → ℝ) → ℝ := fun ω ↦ ⨆ j, |∑ i : Fin 4, f j (X i ω)|
    let A₀ : Set (Fin 4 → ℝ) := Set.univ.pi fun _ ↦ ({1} : Set ℝ)
    let A : Set (ULift.{u} (Fin 4 → ℝ)) := eU.symm ⁻¹' A₀
    have hsum_bd : ∀ ω j, |∑ i : Fin 4, f j (X i ω)| ≤ 8 := fun ω j ↦
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin 4 ↦ (2 : ℝ))
        fun i _ ↦ hf_bd j (X i ω)).trans_eq (by norm_num))
    have hZ_int : Integrable Z μ := Integrable.of_bound
      (Measurable.iSup fun j ↦ continuous_abs.measurable.comp
        (Finset.measurable_sum _ fun i _ ↦ (hf_m j).comp (hX i))).aestronglyMeasurable 8
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)]
        exact ciSup_le fun j ↦ hsum_bd ω j)
    have hA_sub : A ⊆ {ω | (2 : ℝ) ≤ Z ω} := fun ω hω ↦ by
      have h1_le : (2 : ℝ) ≤ |∑ i : Fin 4, f 1 (X i ω)| := by
        have hi : ∀ i : Fin 4, f 1 (X i ω) = 1 / 2 := fun i ↦ by
          have hωi : ω.down i = 1 := Set.mem_singleton_iff.mp (hω i (Set.mem_univ _))
          simp [f, φ, X, X₀, hωi, radClip_one]; norm_num
        simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      exact h1_le.trans
        (le_ciSup (f := fun j ↦ |∑ i : Fin 4, f j (X i ω)|)
          ⟨8, by rintro _ ⟨j, rfl⟩; exact hsum_bd ω j⟩ 1)
    have hA₀_meas : MeasurableSet A₀ :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton 1
    have hμA : μ.real A = 1 / 16 := by
      have hA_eq : eU ⁻¹' A = A₀ := by ext ω₀; simp [A, eU]
      rw [measureReal_def, show μ = μ₀.map eU by rfl,
        Measure.map_apply eU.measurable (hA₀_meas.preimage eU.symm.measurable), hA_eq]
      simp only [A₀, μ₀, Measure.pi_pi, ν, P, TauCeti.Probability.rademacherMeasure_singleton]
      norm_num
    have h_low : (2 : ℝ) * μ.real {ω | (2 : ℝ) ≤ Z ω} ≤ ∫ ω, Z ω ∂μ := by
      simpa [measureReal_def] using mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _) hZ_int 2
    have : (1 / 16 : ℝ) ≤ μ.real {ω | (2 : ℝ) ≤ Z ω} := hμA ▸ measureReal_mono hA_sub
    linarith
  refine ⟨ULift.{u} (Fin 4 → ℝ), inferInstance, inferInstance, μ, inferInstance, P, inferInstance,
    X, f, 2, 1, 3, 1, C₂, t, hX, h_indep, hmap, hf_m, by norm_num, zero_lt_one, by norm_num,
    by norm_num, le_rfl, hf_bd, fun j ↦ ?_, fun j ↦ ?_, hcov, hn_cond, le_rfl, ?_, hpos_E⟩
  · simp only [f, φ, P, TauCeti.Probability.integral_rademacherMeasure, radClip_neg_one,
      radClip_one, smul_eq_mul]; ring
  · simp only [f, φ, P, TauCeti.Probability.integral_rademacherMeasure, radClip_neg_one,
      radClip_one, smul_eq_mul]
    nlinarith [(hk_mem j).1, (hk_mem j).2, sq_nonneg ((j : ℝ) / ((j : ℝ) + 1))]
  · dsimp only [C₂]; ring_nf; exact le_rfl

end ProbabilityTheory
