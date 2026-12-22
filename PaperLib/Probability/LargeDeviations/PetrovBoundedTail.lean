module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.Moments.Basic
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Moments.Basic

/-!
# Petrov Exponential Tail Bounds for Bounded I.I.D. Sums

This module establishes Petrov's moderate-deviation upper and uniform lower exponential tail
inequalities for sums of centered, bounded, independent identically distributed real random
variables, under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.petrov_upper_tail_bounded_iid₀`,
  `ProbabilityTheory.petrov_upper_tail_bounded_iid`: Petrov upper exponential tail bound for
  bounded centered i.i.d. sums.
- `ProbabilityTheory.petrov_upper_tail_bounded_iid_strict₀`,
  `ProbabilityTheory.petrov_upper_tail_bounded_iid_strict`: strict-inequality variants of the
  Petrov upper tail bound.
- `ProbabilityTheory.petrov_lower_tail_bounded_iid_uniform₀`,
  `ProbabilityTheory.petrov_lower_tail_bounded_iid_uniform`: uniform Petrov lower exponential tail
  bound across all probability spaces with uniform bound `M` and variance floor `σ₀²`.
- `ProbabilityTheory.petrov_lower_tail_bounded_iid₀`,
  `ProbabilityTheory.petrov_lower_tail_bounded_iid`: fixed-sequence Petrov lower exponential tail
  bound for `0 < x ≤ r` and sufficiently large `n`.

## Source correspondence

- V. V. Petrov, *Limit Theorems of Probability Theory*, Oxford University Press (1995),
  Lemmas 7.1 and 7.2 (with uniform exponential tilting for bounded i.i.d. sums).

## References

* Kazuki Okamura, *Asymptotics of the maximum likelihood estimator of the location parameter of
  Pearson Type VII distribution*, arXiv:2511.03535 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Elementary exponential, logarithmic, and algebraic bounds -/

section ElementaryBounds

private lemma exp_bound_three_sum (u : ℝ) :
    ∑ m ∈ Finset.range 3, u ^ m / (m.factorial : ℝ) = 1 + u + u ^ 2 / 2 := by
  simp [Finset.sum_range_succ, Nat.factorial]

private lemma exp_le_one_add_sq_mul {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 * (1 + |u| / 2) := by
  have hb := Real.exp_bound hu (n := 3) (by decide)
  rw [exp_bound_three_sum] at hb
  have hcoeff : ((3 : ℕ).succ : ℝ) / ((3 : ℕ).factorial * (3 : ℕ) : ℝ) ≤ 1 / 4 := by
    norm_num [Nat.factorial]
  have h_err : |u| ^ 3 * (((3 : ℕ).succ : ℝ) / ((3 : ℕ).factorial * (3 : ℕ) : ℝ)) ≤
      u ^ 2 / 2 * (|u| / 2) := by
    rw [show |u| ^ 3 = u ^ 2 * |u| by rw [pow_succ, sq_abs],
      show u ^ 2 / 2 * (|u| / 2) = u ^ 2 * |u| * (1 / 4) by ring]
    exact mul_le_mul_of_nonneg_left hcoeff (by positivity)
  linarith [(abs_sub_le_iff.mp hb).1]

private lemma abs_exp_sub_quad_le {u : ℝ} (hu : |u| ≤ 1) :
    |Real.exp u - 1 - u - u ^ 2 / 2| ≤ |u| ^ 3 := by
  have hb := Real.exp_bound hu (n := 3) (by decide)
  rw [exp_bound_three_sum] at hb
  have hcoeff : ((3 : ℕ).succ : ℝ) / ((3 : ℕ).factorial * (3 : ℕ) : ℝ) ≤ 1 := by
    norm_num [Nat.factorial]
  rw [show Real.exp u - 1 - u - u ^ 2 / 2 = Real.exp u - (1 + u + u ^ 2 / 2) by ring]
  exact hb.trans (mul_le_of_le_one_right (by positivity) hcoeff)

private lemma sub_two_mul_sq_le_log_one_add {u : ℝ} (hu : -1 / 2 ≤ u) :
    u - 2 * u ^ 2 ≤ Real.log (1 + u) := by
  have hpos : 0 < 1 + u := by linarith
  have h_one_add : 0 ≤ 1 + 2 * u := by linarith
  have h_id : 1 - (1 + u)⁻¹ - (u - 2 * u ^ 2) = u ^ 2 * (1 + 2 * u) / (1 + u) := by
    field_simp [hpos.ne']; ring
  have h_nonneg : 0 ≤ 1 - (1 + u)⁻¹ - (u - 2 * u ^ 2) := by rw [h_id]; positivity
  linarith [Real.one_sub_inv_le_log_of_pos hpos]

private lemma integral_quad_centered {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {X : Ω' → ℝ} (hX : MemLp X 2 ν) (hmean : ∫ ω, X ω ∂ν = 0)
    (a b c : ℝ) : ∫ ω, (a + b * X ω + c * X ω ^ 2) ∂ν = a + c * variance X ν := by
  have h1 := hX.integrable one_le_two; have h2 := hX.integrable_sq
  have h_add1 : ∫ ω, (a + b * X ω + c * X ω ^ 2) ∂ν =
      ∫ ω, (a + b * X ω) ∂ν + ∫ ω, c * X ω ^ 2 ∂ν :=
    integral_add ((integrable_const a).add (h1.const_mul b)) (h2.const_mul c)
  have h_add2 : ∫ ω, (a + b * X ω) ∂ν = a + b * ∫ ω, X ω ∂ν := by
    rw [integral_add (integrable_const a) (h1.const_mul b), integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_const_mul]
  rw [h_add1, h_add2, hmean, mul_zero, add_zero, integral_const_mul,
    variance_of_integral_eq_zero hX.aemeasurable hmean]

private lemma lower_tail_h_mul_le {M σ0sq σ2 δ x : ℝ} (hM : 0 < M) (hσ2 : σ0sq ≤ σ2)
    (hσ0 : 0 < σ0sq) (hδq : δ ≤ 1 / 4) (hx0 : 0 < x) (hr1 : x ≤ 2 * σ0sq / (5 * M)) :
    ((1 + δ) * x / σ2) * M ≤ 1 / 2 := by
  have hσ2_pos : 0 < σ2 := lt_of_lt_of_le hσ0 hσ2
  have hxM : x * (5 * M) ≤ 2 * σ0sq := (le_div_iff₀ (by positivity)).mp hr1
  have h1 : (1 + δ) * (x * (5 * M)) ≤ (5 / 4) * (2 * σ0sq) :=
    mul_le_mul (by linarith) hxM (by positivity) (by norm_num)
  have h2 : (1 + δ) * x * M ≤ σ2 / 2 := by linarith [hσ2]
  rw [div_mul_eq_mul_div, div_le_iff₀ hσ2_pos]; linarith

private lemma lower_tail_tilt_err_le {M σ0sq σ2 δ x : ℝ} (hσ0 : 0 < σ0sq) (hσ2 : σ0sq ≤ σ2)
    (hδ0 : 0 < δ) (hδq : δ ≤ 1 / 4) (hM : 0 < M) (hx0 : 0 < x)
    (hr2 : x ≤ δ * σ0sq ^ 2 / (24 * M ^ 3)) :
    3 * M ^ 3 * ((1 + δ) * x / σ2) ^ 2 ≤ δ / 2 * x := by
  have hσ2_pos : 0 < σ2 := lt_of_lt_of_le hσ0 hσ2
  have h_sq : (1 + δ) ^ 2 ≤ 2 :=
    (pow_le_pow_left₀ (by linarith) (by linarith : 1 + δ ≤ 5 / 4) 2).trans (by norm_num)
  have h_xm : 4 * (6 * M ^ 3 * x) ≤ δ * σ0sq ^ 2 :=
    ((le_div_iff₀ (by positivity)).mp hr2).trans' (by ring_nf; rfl)
  have h_dσ : δ * σ0sq ^ 2 ≤ δ * σ2 ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ0.le hσ2 2) hδ0.le
  have h_pos : 0 ≤ δ * σ2 ^ 2 := mul_nonneg hδ0.le (sq_nonneg σ2)
  have h_prod : 6 * M ^ 3 * x ≤ δ / 2 * σ2 ^ 2 := by linarith
  calc 3 * M ^ 3 * ((1 + δ) * x / σ2) ^ 2
      = 3 * M ^ 3 * (1 + δ) ^ 2 * x * (x / σ2 ^ 2) := by ring
    _ ≤ 3 * M ^ 3 * 2 * x * (x / σ2 ^ 2) := by gcongr
    _ = (6 * M ^ 3 * x) * (x / σ2 ^ 2) := by ring
    _ ≤ (δ / 2 * σ2 ^ 2) * (x / σ2 ^ 2) := by gcongr
    _ = δ / 2 * x := by field_simp [hσ2_pos.ne']

private lemma lower_tail_cubic_err_le {M σ0sq σ2 η δ x : ℝ} (hM : 0 < M) (hσ0 : 0 < σ0sq)
    (hσ2 : σ0sq ≤ σ2) (hδ0 : 0 < δ) (hδq : δ ≤ 1 / 4) (hδη : δ ≤ η / 21) (hx0 : 0 < x)
    (hr2 : x ≤ δ * σ0sq ^ 2 / (24 * M ^ 3)) :
    2 * M ^ 3 * ((1 + δ) * x / σ2) ^ 3 ≤ η / 3 * (x ^ 2 / (2 * σ2)) := by
  have hσ2_pos : 0 < σ2 := lt_of_lt_of_le hσ0 hσ2
  have h_cube : (1 + δ) ^ 3 ≤ 2 :=
    (pow_le_pow_left₀ (by linarith) (by linarith : 1 + δ ≤ 5 / 4) 3).trans (by norm_num)
  have h_xm : 6 * (4 * M ^ 3 * x) ≤ δ * σ0sq ^ 2 :=
    ((le_div_iff₀ (by positivity)).mp hr2).trans' (by ring_nf; rfl)
  have h_dσ : δ * σ0sq ^ 2 ≤ η / 21 * σ2 ^ 2 :=
    mul_le_mul hδη (pow_le_pow_left₀ hσ0.le hσ2 2) (sq_nonneg _) (by linarith)
  have h_pos : 0 ≤ η / 21 * σ2 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h_prod : 4 * M ^ 3 * x ≤ η / 6 * σ2 ^ 2 := by linarith
  calc 2 * M ^ 3 * ((1 + δ) * x / σ2) ^ 3
      = 2 * M ^ 3 * (1 + δ) ^ 3 * x * (x ^ 2 / σ2 ^ 3) := by ring
    _ ≤ 2 * M ^ 3 * 2 * x * (x ^ 2 / σ2 ^ 3) := by gcongr
    _ = (4 * M ^ 3 * x) * (x ^ 2 / σ2 ^ 3) := by ring
    _ ≤ (η / 6 * σ2 ^ 2) * (x ^ 2 / σ2 ^ 3) := by gcongr
    _ = η / 3 * (x ^ 2 / (2 * σ2)) := by field_simp [hσ2_pos.ne']; ring

end ElementaryBounds

/-! ### Upper tail inequality for bounded i.i.d. sums -/

section UpperTail

/-- **Petrov's upper exponential tail bound** for bounded, centered, independent identically
distributed real random variables (a.e.-measurable version). -/
theorem petrov_upper_tail_bounded_iid₀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ i, AEMeasurable (Z i) P)
    (h_indep : iIndepFun Z P) (h_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P) {M : ℝ}
    (hM : 0 < M) (h_bdd : ∀ᵐ ω ∂P, |Z 0 ω| ≤ M) (h_mean : ∫ ω, Z 0 ω ∂P = 0)
    (h_var_pos : 0 < variance (Z 0) P) (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x)
    (hxM : x ≤ variance (Z 0) P / M) :
    P.real {ω | (n : ℝ) * x ≤ ∑ i ∈ Finset.range n, Z i ω} ≤
      Real.exp (-((n : ℝ) * x ^ 2 / (2 * variance (Z 0) P)) *
        (1 - M * x / (2 * variance (Z 0) P))) := by
  set σ2 := variance (Z 0) P; set t := x / σ2
  have ht0 : 0 ≤ t := div_nonneg hx0 h_var_pos.le
  have htM : t * M ≤ 1 := by
    have hxM' : x * M ≤ σ2 := (le_div_iff₀ hM).mp hxM
    dsimp [t]; rw [div_mul_eq_mul_div, div_le_one h_var_pos]; exact hxM'
  have h_icc0 : ∀ᵐ ω ∂P, Z 0 ω ∈ Set.Icc (-M) M := h_bdd.mono fun _ hω ↦ abs_le.mp hω
  have hZ0_memLp : MemLp (Z 0) 2 P := memLp_of_bounded h_icc0 (hZ_meas 0).aestronglyMeasurable 2
  have h_exp_int0 : Integrable (fun ω ↦ Real.exp (t * Z 0 ω)) P :=
    integrable_exp_mul_of_mem_Icc (hZ_meas 0) h_icc0
  have h_mgf0_le : mgf (Z 0) P t ≤ Real.exp (t ^ 2 * σ2 / 2 * (1 + t * M / 2)) := by
    have h_ae : ∀ᵐ ω ∂P, Real.exp (t * Z 0 ω) ≤
        1 + t * Z 0 ω + (t ^ 2 / 2 * (1 + t * M / 2)) * Z 0 ω ^ 2 := by
      filter_upwards [h_bdd] with ω hω
      have h_mid : |t * Z 0 ω| ≤ t * M := by
        rw [abs_mul, abs_of_nonneg ht0]; exact mul_le_mul_of_nonneg_left hω ht0
      have h2 : (t * Z 0 ω) ^ 2 / 2 * (1 + |t * Z 0 ω| / 2) ≤
          (t ^ 2 / 2 * (1 + t * M / 2)) * Z 0 ω ^ 2 :=
        calc (t * Z 0 ω) ^ 2 / 2 * (1 + |t * Z 0 ω| / 2)
            ≤ (t * Z 0 ω) ^ 2 / 2 * (1 + t * M / 2) := by gcongr
          _ = (t ^ 2 / 2 * (1 + t * M / 2)) * Z 0 ω ^ 2 := by ring
      linarith [exp_le_one_add_sq_mul (h_mid.trans htM)]
    have h_rhs_int : Integrable (fun ω ↦
        1 + t * Z 0 ω + (t ^ 2 / 2 * (1 + t * M / 2)) * Z 0 ω ^ 2) P :=
      ((integrable_const 1).add ((hZ0_memLp.integrable one_le_two).const_mul t)).add
        (hZ0_memLp.integrable_sq.const_mul _)
    have h_int_le := integral_mono_ae h_exp_int0 h_rhs_int h_ae
    have h_eval := integral_quad_centered hZ0_memLp h_mean 1 t (t ^ 2 / 2 * (1 + t * M / 2))
    change mgf (Z 0) P t ≤ _ at h_int_le
    rw [h_eval] at h_int_le
    have h_ring : 1 + t ^ 2 / 2 * (1 + t * M / 2) * σ2 =
        1 + t ^ 2 * σ2 / 2 * (1 + t * M / 2) := by ring
    linarith [h_int_le, Real.add_one_le_exp (t ^ 2 * σ2 / 2 * (1 + t * M / 2))]
  have h_exp_int_i : ∀ i ∈ Finset.range n, Integrable (fun ω ↦ Real.exp (t * Z i ω)) P :=
    fun i _ ↦ ((h_ident i).symm.comp (measurable_const_mul t).exp).integrable_iff.mp h_exp_int0
  have h_sum_int : Integrable (fun ω ↦ Real.exp (t * ∑ i ∈ Finset.range n, Z i ω)) P :=
    h_indep.integrable_exp_mul_fun_sum h_exp_int_i
  have h_chern := measure_ge_le_exp_mul_mgf (μ := P) (X := fun ω ↦ ∑ i ∈ Finset.range n, Z i ω)
    ((n : ℝ) * x) ht0 h_sum_int
  have h_mgf_sum : mgf (fun ω ↦ ∑ i ∈ Finset.range n, Z i ω) P t = mgf (Z 0) P t ^ n := by
    rw [h_indep.mgf_sum_of_aemeasurable (fun i _ ↦ hZ_meas i)]
    refine (Finset.prod_congr rfl fun i _ ↦
      mgf_congr_of_identDistrib (Z i) (Z 0) (h_ident i) t).trans ?_
    simp [Finset.prod_const, Finset.card_range]
  have h_pow_le : mgf (Z 0) P t ^ n ≤
      Real.exp ((n : ℝ) * (t ^ 2 * σ2 / 2 * (1 + t * M / 2))) := by
    have h1 := pow_le_pow_left₀ mgf_nonneg h_mgf0_le n; rwa [← exp_natCast_mul] at h1
  refine h_chern.trans ?_; rw [h_mgf_sum]
  refine (mul_le_mul_of_nonneg_left h_pow_le (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]; congr 1; dsimp [t]; field_simp [h_var_pos.ne']; ring

/-- **Petrov's upper exponential tail bound** for bounded, centered, independent identically
distributed real random variables. -/
theorem petrov_upper_tail_bounded_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ i, Measurable (Z i))
    (h_indep : iIndepFun Z P) (h_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P) {M : ℝ}
    (hM : 0 < M) (h_bdd : ∀ᵐ ω ∂P, |Z 0 ω| ≤ M) (h_mean : ∫ ω, Z 0 ω ∂P = 0)
    (h_var_pos : 0 < variance (Z 0) P) (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x)
    (hxM : x ≤ variance (Z 0) P / M) :
    P.real {ω | (n : ℝ) * x ≤ ∑ i ∈ Finset.range n, Z i ω} ≤
      Real.exp (-((n : ℝ) * x ^ 2 / (2 * variance (Z 0) P)) *
        (1 - M * x / (2 * variance (Z 0) P))) :=
  petrov_upper_tail_bounded_iid₀ (fun i ↦ (hZ_meas i).aemeasurable) h_indep h_ident
    hM h_bdd h_mean h_var_pos n hx0 hxM

/-- Strict-inequality variant of `ProbabilityTheory.petrov_upper_tail_bounded_iid₀`. -/
theorem petrov_upper_tail_bounded_iid_strict₀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ i, AEMeasurable (Z i) P)
    (h_indep : iIndepFun Z P) (h_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P) {M : ℝ}
    (hM : 0 < M) (h_bdd : ∀ᵐ ω ∂P, |Z 0 ω| ≤ M) (h_mean : ∫ ω, Z 0 ω ∂P = 0)
    (h_var_pos : 0 < variance (Z 0) P) (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x)
    (hxM : x ≤ variance (Z 0) P / M) :
    P.real {ω | (n : ℝ) * x < ∑ i ∈ Finset.range n, Z i ω} ≤
      Real.exp (-((n : ℝ) * x ^ 2 / (2 * variance (Z 0) P)) *
        (1 - M * x / (2 * variance (Z 0) P))) := by
  refine (measureReal_mono ?_).trans
    (petrov_upper_tail_bounded_iid₀ hZ_meas h_indep h_ident hM h_bdd h_mean h_var_pos n hx0 hxM)
  intro ω (hω : (n : ℝ) * x < ∑ i ∈ Finset.range n, Z i ω); exact hω.le

/-- Strict-inequality variant of `ProbabilityTheory.petrov_upper_tail_bounded_iid`. -/
theorem petrov_upper_tail_bounded_iid_strict {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ i, Measurable (Z i))
    (h_indep : iIndepFun Z P) (h_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P) {M : ℝ}
    (hM : 0 < M) (h_bdd : ∀ᵐ ω ∂P, |Z 0 ω| ≤ M) (h_mean : ∫ ω, Z 0 ω ∂P = 0)
    (h_var_pos : 0 < variance (Z 0) P) (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x)
    (hxM : x ≤ variance (Z 0) P / M) :
    P.real {ω | (n : ℝ) * x < ∑ i ∈ Finset.range n, Z i ω} ≤
      Real.exp (-((n : ℝ) * x ^ 2 / (2 * variance (Z 0) P)) *
        (1 - M * x / (2 * variance (Z 0) P))) :=
  petrov_upper_tail_bounded_iid_strict₀ (fun i ↦ (hZ_meas i).aemeasurable) h_indep h_ident
    hM h_bdd h_mean h_var_pos n hx0 hxM

end UpperTail

/-! ### Exponentially tilted estimates and uniform lower tail inequality -/

section LowerTail

private lemma ae_Icc_of_ae_abs_le {μ : Measure ℝ} {M : ℝ} (hsupp : ∀ᵐ z ∂μ, |z| ≤ M) :
    ∀ᵐ z ∂μ, z ∈ Set.Icc (-M) M := hsupp.mono fun _ hz ↦ abs_le.mp hz

private lemma variance_le_sq_of_ae_abs_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ}
    (hsupp : ∀ᵐ z ∂μ, |z| ≤ M) : variance id μ ≤ M ^ 2 :=
  (variance_le_sq_of_bounded (ae_Icc_of_ae_abs_le hsupp) measurable_id.aemeasurable).trans_eq
    (by ring)

private lemma mgf_id_sub_quad_abs_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ}
    (hsupp : ∀ᵐ z ∂μ, |z| ≤ M) (hmean : ∫ z, z ∂μ = 0) {h : ℝ} (hh0 : 0 ≤ h)
    (hhM : h * M ≤ 1 / 2) :
    |∫ z, Real.exp (h * z) ∂μ - (1 + variance id μ * h ^ 2 / 2)| ≤ M ^ 3 * h ^ 3 := by
  have h_icc := ae_Icc_of_ae_abs_le hsupp
  have h_memLp : MemLp (id : ℝ → ℝ) 2 μ :=
    memLp_of_bounded h_icc measurable_id.aestronglyMeasurable 2
  have hexp_int : Integrable (fun z : ℝ ↦ Real.exp (h * z)) μ :=
    integrable_exp_mul_of_mem_Icc measurable_id.aemeasurable h_icc
  have hquad_int : Integrable (fun z : ℝ ↦ 1 + h * z + h ^ 2 / 2 * z ^ 2) μ :=
    ((integrable_const 1).add ((h_memLp.integrable one_le_two).const_mul h)).add
      (h_memLp.integrable_sq.const_mul _)
  have hquad_eval : ∫ z : ℝ, (1 + h * z + h ^ 2 / 2 * z ^ 2) ∂μ =
      1 + variance id μ * h ^ 2 / 2 :=
    (integral_quad_centered h_memLp hmean 1 h (h ^ 2 / 2)).trans (by ring)
  rw [← hquad_eval, ← integral_sub hexp_int hquad_int, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h_ae : ∀ᵐ z ∂μ, ‖Real.exp (h * z) - (1 + h * z + h ^ 2 / 2 * z ^ 2)‖ ≤ M ^ 3 * h ^ 3 := by
    filter_upwards [hsupp] with z hz
    have h_abs : |h * z| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hh0]
      exact ((mul_le_mul_of_nonneg_left hz hh0).trans hhM).trans (by norm_num)
    rw [Real.norm_eq_abs, show Real.exp (h * z) - (1 + h * z + h ^ 2 / 2 * z ^ 2) =
        Real.exp (h * z) - 1 - h * z - (h * z) ^ 2 / 2 by ring]
    refine (abs_exp_sub_quad_le h_abs).trans ?_
    rw [abs_mul, abs_of_nonneg hh0, mul_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hz 3)
      (pow_nonneg hh0 3)).trans_eq (by ring)
  refine (integral_mono_ae (hexp_int.sub hquad_int).norm (integrable_const _) h_ae).trans_eq ?_
  simp

private lemma integral_mul_exp_sub_abs_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ}
    (hM : 0 < M) (hsupp : ∀ᵐ z ∂μ, |z| ≤ M) (hmean : ∫ z, z ∂μ = 0)
    {h : ℝ} (hh0 : 0 ≤ h) (hhM : h * M ≤ 1 / 2) :
    |∫ z, z * Real.exp (h * z) ∂μ - variance id μ * h| ≤ M ^ 3 * h ^ 2 := by
  have h_icc := ae_Icc_of_ae_abs_le hsupp
  have h_memLp : MemLp (id : ℝ → ℝ) 2 μ :=
    memLp_of_bounded h_icc measurable_id.aestronglyMeasurable 2
  have hz_exp_int : Integrable (fun z : ℝ ↦ z * Real.exp (h * z)) μ := by
    refine (integrable_const (M * Real.exp (1 / 2))).mono' (by fun_prop) ?_
    filter_upwards [hsupp] with z hz
    have hle : h * z ≤ 1 / 2 := by
      have : h * z ≤ |h * z| := le_abs_self _
      rw [abs_mul, abs_of_nonneg hh0] at this
      exact this.trans ((mul_le_mul_of_nonneg_left hz hh0).trans hhM)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hz (Real.exp_le_exp.mpr hle) (Real.exp_pos _).le hM.le
  have hlin_int : Integrable (fun z : ℝ ↦ 0 + 1 * z + h * z ^ 2) μ :=
    ((integrable_const 0).add ((h_memLp.integrable one_le_two).const_mul 1)).add
      (h_memLp.integrable_sq.const_mul h)
  have hlin_eval : ∫ z : ℝ, (0 + 1 * z + h * z ^ 2) ∂μ = variance id μ * h :=
    (integral_quad_centered h_memLp hmean 0 1 h).trans (by ring)
  rw [← hlin_eval, ← integral_sub hz_exp_int hlin_int, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h_ae : ∀ᵐ z ∂μ, ‖z * Real.exp (h * z) - (0 + 1 * z + h * z ^ 2)‖ ≤ M ^ 3 * h ^ 2 := by
    filter_upwards [hsupp] with z hz
    have h_abs : |h * z| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hh0]
      exact ((mul_le_mul_of_nonneg_left hz hh0).trans hhM).trans (by norm_num)
    have hb := Real.abs_exp_sub_one_sub_id_le h_abs
    rw [Real.norm_eq_abs, show z * Real.exp (h * z) - (0 + 1 * z + h * z ^ 2) =
        z * (Real.exp (h * z) - 1 - h * z) by ring, abs_mul]
    have hsq : (h * z) ^ 2 ≤ h ^ 2 * M ^ 2 := by
      rw [mul_pow, ← sq_abs z]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hz 2) (sq_nonneg h)
    exact (mul_le_mul_of_nonneg_left hb (abs_nonneg z)).trans
      ((mul_le_mul hz hsq (sq_nonneg _) hM.le).trans_eq (by ring))
  refine (integral_mono_ae (hz_exp_int.sub hlin_int).norm (integrable_const _) h_ae).trans_eq ?_
  simp

private lemma mgf_id_ge_half_and_sub_one_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ}
    (hM : 0 < M) (hsupp : ∀ᵐ z ∂μ, |z| ≤ M) (hmean : ∫ z, z ∂μ = 0)
    {h : ℝ} (hh0 : 0 ≤ h) (hhM : h * M ≤ 1 / 2) :
    1 / 2 ≤ ∫ z, Real.exp (h * z) ∂μ ∧ |∫ z, Real.exp (h * z) ∂μ - 1| ≤ M ^ 2 * h ^ 2 := by
  set M0 := ∫ z, Real.exp (h * z) ∂μ
  have hmgf := mgf_id_sub_quad_abs_le hsupp hmean hh0 hhM
  have hvar_nn : 0 ≤ variance id μ := variance_nonneg id μ
  have hvar_le : variance id μ ≤ M ^ 2 := variance_le_sq_of_ae_abs_le hsupp
  have h_err : M ^ 3 * h ^ 3 ≤ 1 / 8 := by
    rw [show M ^ 3 * h ^ 3 = (h * M) ^ 3 by ring]
    exact (pow_le_pow_left₀ (mul_nonneg hh0 hM.le) hhM 3).trans (by norm_num)
  have h1 := (abs_sub_le_iff.mp hmgf).2; have h2 := (abs_sub_le_iff.mp hmgf).1
  have h_vh0 : 0 ≤ variance id μ * h ^ 2 / 2 := by positivity
  have h_vh : variance id μ * h ^ 2 / 2 ≤ M ^ 2 * h ^ 2 / 2 := by gcongr
  have h_cub : M ^ 3 * h ^ 3 ≤ M ^ 2 * h ^ 2 / 2 := by
    rw [show M ^ 3 * h ^ 3 = M ^ 2 * h ^ 2 * (h * M) by ring]
    exact (mul_le_mul_of_nonneg_left hhM (by positivity)).trans_eq (by ring)
  exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma integral_id_tilted_sub_abs_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ}
    (hM : 0 < M) (hsupp : ∀ᵐ z ∂μ, |z| ≤ M) (hmean : ∫ z, z ∂μ = 0)
    {h : ℝ} (hh0 : 0 ≤ h) (hhM : h * M ≤ 1 / 2) :
    |∫ z, z ∂(μ.tilted (fun z ↦ h * z)) - variance id μ * h| ≤ 3 * M ^ 3 * h ^ 2 := by
  set M0 := ∫ z, Real.exp (h * z) ∂μ; set M1 := ∫ z, z * Real.exp (h * z) ∂μ
  have ⟨hM0_ge, hM0_sub⟩ := mgf_id_ge_half_and_sub_one_le hM hsupp hmean hh0 hhM
  have hM0_pos : 0 < M0 := lt_of_lt_of_le (by norm_num) hM0_ge
  have hM1 := integral_mul_exp_sub_abs_le hM hsupp hmean hh0 hhM
  have hvar_nn : 0 ≤ variance id μ := variance_nonneg id μ
  have hvar_le : variance id μ ≤ M ^ 2 := variance_le_sq_of_ae_abs_le hsupp
  have h_tilt_eq : ∫ z, z ∂(μ.tilted (fun z ↦ h * z)) = M1 / M0 := by
    rw [integral_tilted]; simp_rw [smul_eq_mul, div_mul_eq_mul_div, mul_comm (Real.exp (h * _)) _]
    exact integral_div M0 (fun z ↦ z * Real.exp (h * z))
  rw [h_tilt_eq, show M1 / M0 - variance id μ * h =
      ((M1 - variance id μ * h) - variance id μ * h * (M0 - 1)) / M0 by
        field_simp [hM0_pos.ne']; ring, abs_div, abs_of_pos hM0_pos, div_le_iff₀ hM0_pos]
  have h_num_le : |M1 - variance id μ * h - variance id μ * h * (M0 - 1)| ≤
      3 / 2 * M ^ 3 * h ^ 2 := by
    have h_tri := abs_sub_le (M1 - variance id μ * h) 0 (variance id μ * h * (M0 - 1))
    rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg hvar_nn hh0)] at h_tri
    have h_prod : variance id μ * h * |M0 - 1| ≤ M ^ 2 * h * (M ^ 2 * h ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hvar_le hh0) hM0_sub (abs_nonneg _)
        (mul_nonneg (sq_nonneg M) hh0)
    have h_half : M ^ 2 * h * (M ^ 2 * h ^ 2) ≤ 1 / 2 * (M ^ 3 * h ^ 2) := by
      rw [show M ^ 2 * h * (M ^ 2 * h ^ 2) = M ^ 3 * h ^ 2 * (h * M) by ring]
      exact (mul_le_mul_of_nonneg_left hhM (by positivity)).trans_eq (by ring)
    linarith
  have h_half_M0 := mul_le_mul_of_nonneg_left hM0_ge (show 0 ≤ 3 * M ^ 3 * h ^ 2 by positivity)
  linarith

private lemma log_mgf_id_ge {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ}
    (hM : 0 < M) (hsupp : ∀ᵐ z ∂μ, |z| ≤ M) (hmean : ∫ z, z ∂μ = 0)
    {h : ℝ} (hh0 : 0 ≤ h) (hhM : h * M ≤ 1 / 2) :
    variance id μ * h ^ 2 / 2 - 2 * M ^ 3 * h ^ 3 ≤ Real.log (∫ z, Real.exp (h * z) ∂μ) := by
  set M0 := ∫ z, Real.exp (h * z) ∂μ; set u := M0 - 1
  have hmgf := mgf_id_sub_quad_abs_le hsupp hmean hh0 hhM
  have ⟨hM0_ge, hM0_sub⟩ := mgf_id_ge_half_and_sub_one_le hM hsupp hmean hh0 hhM
  have h_log := sub_two_mul_sq_le_log_one_add (u := u) (by dsimp [u]; linarith)
  rw [show 1 + u = M0 by dsimp [u]; ring] at h_log
  have h_u_lo : variance id μ * h ^ 2 / 2 - M ^ 3 * h ^ 3 ≤ u := by
    have h2 := (abs_sub_le_iff.mp hmgf).2; dsimp [u]; linarith
  have h_u_sq : u ^ 2 ≤ 1 / 2 * M ^ 3 * h ^ 3 := by
    have hu_sq_le : u ^ 2 ≤ (M ^ 2 * h ^ 2) ^ 2 := by
      rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hM0_sub 2
    rw [show (M ^ 2 * h ^ 2) ^ 2 = M ^ 3 * h ^ 3 * (h * M) by ring] at hu_sq_le
    exact hu_sq_le.trans ((mul_le_mul_of_nonneg_left hhM (by positivity)).trans_eq (by ring))
  linarith

private lemma pi_sum_ge_lower_of_tilted {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ}
    (hsupp : ∀ᵐ z ∂μ, |z| ≤ M) {h x b δ : ℝ} (hh0 : 0 ≤ h)
    (hx_lo : x + δ / 2 * x ≤ ∫ z, z ∂(μ.tilted (fun z ↦ h * z)))
    (hx_hi : ∫ z, z ∂(μ.tilted (fun z ↦ h * z)) ≤ b - δ / 2 * x)
    (hδ : 0 < δ) (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n)
    (hcheb : 8 * M ^ 2 / δ ^ 2 ≤ (n : ℝ) * x ^ 2) :
    Real.exp (-Real.log 2 + (n : ℝ) * (Real.log (∫ z, Real.exp (h * z) ∂μ) - h * b)) ≤
      (Measure.pi (fun _ : Fin n ↦ μ)).real {y : Fin n → ℝ | (n : ℝ) * x ≤ ∑ i : Fin n, y i} := by
  let f : ℝ → ℝ := fun z ↦ h * z; let ν : Measure ℝ := μ.tilted f
  let M0 : ℝ := ∫ z, Real.exp (h * z) ∂μ; let m : ℝ := ∫ z, z ∂ν
  have hint : Integrable (fun z ↦ Real.exp (f z)) μ :=
    integrable_exp_mul_of_mem_Icc measurable_id.aemeasurable (ae_Icc_of_ae_abs_le hsupp)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_tilted hint
  have hM0_pos : 0 < M0 := integral_exp_pos hint
  let Q : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ ν)
  let S : (Fin n → ℝ) → ℝ := fun y ↦ ∑ i : Fin n, y i
  have h_ae_ν : ∀ᵐ z ∂ν, |z| ≤ M := (tilted_absolutelyContinuous μ f).ae_le hsupp
  have h_memLp_ν : MemLp (id : ℝ → ℝ) 2 ν :=
    memLp_of_bounded (ae_Icc_of_ae_abs_le h_ae_ν) measurable_id.aestronglyMeasurable 2
  have h_memLp_coord : ∀ i : Fin n, MemLp (fun y : Fin n → ℝ ↦ y i) 2 Q := fun i ↦
    h_memLp_ν.comp_measurePreserving (measurePreserving_eval _ i)
  have h_memLp_S : MemLp S 2 Q := by
    have h_eq : S = ∑ i : Fin n, fun y : Fin n → ℝ ↦ y i := by ext y; simp [S]
    rw [h_eq]; exact memLp_finsetSum' Finset.univ fun i _ ↦ h_memLp_coord i
  have h_mean_S : Q[S] = (n : ℝ) * m := by
    have h_int_sum : Q[S] = ∑ i : Fin n, Q[fun y : Fin n → ℝ ↦ y i] :=
      integral_finsetSum Finset.univ fun i _ ↦ (h_memLp_coord i).integrable one_le_two
    have h_coord : ∀ i : Fin n, Q[fun y : Fin n → ℝ ↦ y i] = m := fun i ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ ν) i
      have hi :=
        integral_map (μ := Q) hmp.measurable.aemeasurable measurable_id.aestronglyMeasurable
      dsimp [Q] at hi; rw [hmp.map_eq] at hi; exact hi.symm
    rw [h_int_sum]; simp_rw [h_coord, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have h_var_S : variance S Q ≤ (n : ℝ) * M ^ 2 := by
    have hv := variance_sum_pi (μ := fun _ : Fin n ↦ ν) (X := fun _ ↦ id) (fun _ ↦ h_memLp_ν)
    have h_eq : (∑ i : Fin n, fun y : Fin n → ℝ ↦ id (y i)) = S := by ext y; simp [S]
    rw [h_eq] at hv; rw [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (variance_le_sq_of_ae_abs_le h_ae_ν) (Nat.cast_nonneg n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let c : ℝ := (n : ℝ) * (δ / 2 * x); have hc_pos : 0 < c := by positivity
  let B : Set (Fin n → ℝ) := {y | |S y - (n : ℝ) * m| < c}
  have hS_meas : Measurable S := Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  have hB_meas : MeasurableSet B :=
    measurableSet_lt (continuous_abs.measurable.comp (hS_meas.sub_const _)) measurable_const
  have hB_compl : Bᶜ = {y : Fin n → ℝ | c ≤ |S y - Q[S]|} := by ext y; simp [B, h_mean_S]
  have h_cheb_le : variance S Q / c ^ 2 ≤ 1 / 2 := by
    have h1 : variance S Q / c ^ 2 ≤ (n : ℝ) * M ^ 2 / c ^ 2 :=
      div_le_div_of_nonneg_right h_var_S (sq_nonneg c)
    have h_alg : (n : ℝ) * M ^ 2 / c ^ 2 = 4 * M ^ 2 / (δ ^ 2 * ((n : ℝ) * x ^ 2)) := by
      dsimp [c]; field_simp [hn_pos.ne', hδ.ne', hx.ne']; norm_num
    have h_mul := (div_le_iff₀ (sq_pos_of_pos hδ)).mp hcheb
    have h2 : 4 * M ^ 2 / (δ ^ 2 * ((n : ℝ) * x ^ 2)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hδ) (mul_pos hn_pos (sq_pos_of_pos hx)))
        zero_lt_two]; linarith
    exact h1.trans (h_alg ▸ h2)
  have h_QB_ge : ENNReal.ofReal (1 / 2) ≤ Q B := by
    have h_QB_compl : Q Bᶜ ≤ ENNReal.ofReal (1 / 2) :=
      hB_compl ▸ (meas_ge_le_variance_div_sq h_memLp_S hc_pos).trans
        (ENNReal.ofReal_le_ofReal h_cheb_le)
    rw [show (1 / 2 : ℝ) = 1 - 1 / 2 by norm_num, ENNReal.ofReal_sub 1 (by norm_num),
      tsub_le_iff_right, ENNReal.ofReal_one, ← measure_univ (μ := Q),
      ← measure_add_measure_compl hB_meas]
    gcongr
  have h_B_bounds : ∀ y ∈ B, (n : ℝ) * x ≤ S y ∧ S y ≤ (n : ℝ) * b := by
    intro y hy; change |S y - (n : ℝ) * m| < c at hy; have h_abs := abs_lt.mp hy
    have hx_m : (n : ℝ) * x ≤ (n : ℝ) * m - c := by dsimp [c]; nlinarith [hx_lo, hn_pos]
    have hb_m : (n : ℝ) * m + c ≤ (n : ℝ) * b := by dsimp [c]; nlinarith [hx_hi, hn_pos]
    exact ⟨by linarith [h_abs.1], by linarith [h_abs.2]⟩
  have hμ_wd : μ = ν.withDensity (fun z ↦ ENNReal.ofReal (M0 * Real.exp (-(h * z)))) := by
    ext A hA
    rw [← tilted_neg_same hint, tilted_apply' _ _ hA, withDensity_apply _ hA]
    refine setLIntegral_congr_fun hA fun z _ ↦ ?_
    have h_int_neg : ∫ w, Real.exp ((-f) w) ∂ν = M0⁻¹ := by rw [integral_exp_tilted]; simp [f, M0]
    rw [h_int_neg, div_inv_eq_mul, mul_comm]; rfl
  have hpi_wd : Measure.pi (fun _ : Fin n ↦ μ) =
      Q.withDensity (fun y ↦ ∏ i : Fin n, ENNReal.ofReal (M0 * Real.exp (-(h * y i)))) := by
    have : SigmaFinite (ν.withDensity (fun z ↦ ENNReal.ofReal (M0 * Real.exp (-(h * z))))) := by
      rw [← hμ_wd]; infer_instance
    conv_lhs => rw [hμ_wd]
    exact TauCeti.pi_withDensity (fun _ : Fin n ↦ ν) fun _ ↦
      ((measurable_const_mul h).neg.exp.const_mul M0).ennreal_ofReal
  have h_dens_ge : ∀ y ∈ B, ENNReal.ofReal ((M0 * Real.exp (-h * b)) ^ n) ≤
      ∏ i : Fin n, ENNReal.ofReal (M0 * Real.exp (-(h * y i))) := by
    intro y hy; rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    have h_prod_eq : ∏ i : Fin n, M0 * Real.exp (-(h * y i)) = M0 ^ n * Real.exp (-h * S y) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum]
      congr 2; simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, S]
    have h_rhs_eq : (M0 * Real.exp (-h * b)) ^ n = M0 ^ n * Real.exp (-h * ((n : ℝ) * b)) := by
      rw [mul_pow, ← exp_natCast_mul]; congr 2; ring
    rw [h_prod_eq, h_rhs_eq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hM0_pos.le n)
    have hy_ub : S y ≤ (n : ℝ) * b := (h_B_bounds y hy).2; nlinarith [hh0]
  have h_enn : ENNReal.ofReal (1 / 2 * (M0 * Real.exp (-h * b)) ^ n) ≤
      Measure.pi (fun _ : Fin n ↦ μ) {y : Fin n → ℝ | (n : ℝ) * x ≤ S y} := by
    calc ENNReal.ofReal (1 / 2 * (M0 * Real.exp (-h * b)) ^ n)
        = ENNReal.ofReal ((M0 * Real.exp (-h * b)) ^ n) * ENNReal.ofReal (1 / 2) := by
          rw [mul_comm, ENNReal.ofReal_mul (pow_nonneg (by positivity) n)]
      _ ≤ ENNReal.ofReal ((M0 * Real.exp (-h * b)) ^ n) * Q B := by gcongr
      _ = ∫⁻ _ in B, ENNReal.ofReal ((M0 * Real.exp (-h * b)) ^ n) ∂Q :=
          (setLIntegral_const B _).symm
      _ ≤ ∫⁻ y in B, ∏ i : Fin n, ENNReal.ofReal (M0 * Real.exp (-(h * y i))) ∂Q :=
          setLIntegral_mono' hB_meas h_dens_ge
      _ = Measure.pi (fun _ : Fin n ↦ μ) B := by rw [hpi_wd, withDensity_apply _ hB_meas]
      _ ≤ Measure.pi (fun _ : Fin n ↦ μ) {y : Fin n → ℝ | (n : ℝ) * x ≤ S y} :=
          measure_mono fun y hy ↦ (h_B_bounds y hy).1
  have h_real : 1 / 2 * (M0 * Real.exp (-h * b)) ^ n ≤
      (Measure.pi (fun _ : Fin n ↦ μ)).real {y : Fin n → ℝ | (n : ℝ) * x ≤ S y} :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp h_enn
  refine le_trans (le_of_eq ?_) h_real
  have h_half_exp : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have h_pow_exp : (M0 * Real.exp (-h * b)) ^ n = Real.exp ((n : ℝ) * (Real.log M0 - h * b)) := by
    conv_lhs => rw [← Real.exp_log hM0_pos, ← Real.exp_add, ← exp_natCast_mul]
    congr 1; ring
  rw [h_half_exp, h_pow_exp, ← Real.exp_add]

universe u

/-- **Uniform Petrov lower exponential tail bound** for bounded, centered, independent identically
distributed real random variables (a.e.-measurable version). -/
theorem petrov_lower_tail_bounded_iid_uniform₀ {M σ0sq η : ℝ}
    (hM : 0 < M) (hσ0 : 0 < σ0sq) (hη : 0 < η) :
    ∃ r > 0, ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ},
      (∀ i, AEMeasurable (Z i) P) → iIndepFun Z P → (∀ i, IdentDistrib (Z i) (Z 0) P P) →
      (∀ᵐ ω ∂P, |Z 0 ω| ≤ M) → (∫ ω, Z 0 ω ∂P = 0) → σ0sq ≤ variance (Z 0) P →
      ∀ {n : ℕ} {x : ℝ}, 0 < x → x ≤ r → C ≤ (n : ℝ) * x ^ 2 →
      Real.exp (-((n : ℝ) * x ^ 2 / (2 * variance (Z 0) P)) * (1 + η)) ≤
        P.real {ω | (n : ℝ) * x ≤ ∑ i ∈ Finset.range n, Z i ω} := by
  let δ : ℝ := min (1 / 4) (η / 21)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_eta : δ ≤ η / 21 := min_le_right _ _
  let r : ℝ := min (2 * σ0sq / (5 * M)) (δ * σ0sq ^ 2 / (24 * M ^ 3))
  let C : ℝ := max (8 * M ^ 2 / δ ^ 2) (6 * M ^ 2 / η)
  have hC_pos : 0 < C := lt_max_of_lt_left (by positivity)
  refine ⟨r, lt_min (by positivity) (by positivity), C, hC_pos, ?_⟩
  intro Ω _ P _ Z hZ_meas h_indep h_ident h_bdd h_mean h_var_ge n x hx0 hxr hCnx
  have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hCnx; linarith
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let μ : Measure ℝ := P.map (Z 0)
  have hsupp_μ : ∀ᵐ z ∂μ, |z| ≤ M := by
    rw [ae_iff, show {z : ℝ | ¬|z| ≤ M} = {z : ℝ | |z| ≤ M}ᶜ from rfl,
      Measure.map_apply_of_aemeasurable (hZ_meas 0)
        (measurableSet_le continuous_abs.measurable measurable_const).compl]
    exact ae_iff.mp h_bdd
  have hmean_μ : ∫ z, z ∂μ = 0 :=
    (integral_map (hZ_meas 0) measurable_id.aestronglyMeasurable).trans h_mean
  have hvar_μ : variance id μ = variance (Z 0) P := variance_id_map (hZ_meas 0)
  set σ2 := variance (Z 0) P
  have hσ2_pos : 0 < σ2 := lt_of_lt_of_le hσ0 h_var_ge
  have hσ2_le : σ2 ≤ M ^ 2 := hvar_μ ▸ variance_le_sq_of_ae_abs_le hsupp_μ
  let φ : Ω → (Fin n → ℝ) := fun ω i ↦ Z i ω
  have hφ_meas : AEMeasurable φ P := AEMeasurable.of_eval fun i ↦ hZ_meas i
  have h_pi_eq : P.map φ = Measure.pi (fun _ : Fin n ↦ μ) := by
    have h_indep_fin : iIndepFun (fun i : Fin n ↦ Z i) P := h_indep.precomp Fin.val_injective
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i : Fin n ↦ hZ_meas i).mp h_indep_fin]
    congr 1; ext i : 1; exact (h_ident i).map_eq
  let E : Set (Fin n → ℝ) := {y | (n : ℝ) * x ≤ ∑ i : Fin n, y i}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
  have h_pre : φ ⁻¹' E = {ω | (n : ℝ) * x ≤ ∑ i ∈ Finset.range n, Z i ω} := by
    ext ω; simp only [E, φ, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ Z i ω) n]
  have h_prob_eq : P.real {ω | (n : ℝ) * x ≤ ∑ i ∈ Finset.range n, Z i ω} =
      (Measure.pi (fun _ : Fin n ↦ μ)).real E := by
    rw [← h_pre, measureReal_def, ← Measure.map_apply_of_aemeasurable hφ_meas hE_meas, h_pi_eq]; rfl
  rw [h_prob_eq]
  let h : ℝ := (1 + δ) * x / σ2; let b : ℝ := (1 + 2 * δ) * x
  have hh0 : 0 ≤ h := by positivity
  have hhM : h * M ≤ 1 / 2 :=
    lower_tail_h_mul_le hM h_var_ge hσ0 hδ_le_quarter hx0 (hxr.trans (min_le_left _ _))
  have h_tilt_mean := integral_id_tilted_sub_abs_le hM hsupp_μ hmean_μ hh0 hhM
  rw [hvar_μ] at h_tilt_mean
  have h_σh : σ2 * h = (1 + δ) * x := by dsimp [h]; field_simp [hσ2_pos.ne']
  have h_tilt_err : 3 * M ^ 3 * h ^ 2 ≤ δ / 2 * x :=
    lower_tail_tilt_err_le hσ0 h_var_ge hδ_pos hδ_le_quarter hM hx0 (hxr.trans (min_le_right _ _))
  have hx_lo : x + δ / 2 * x ≤ ∫ z, z ∂(μ.tilted (fun z ↦ h * z)) := by
    have h1 := (abs_sub_le_iff.mp h_tilt_mean).2; linarith [h_σh]
  have hx_hi : ∫ z, z ∂(μ.tilted (fun z ↦ h * z)) ≤ b - δ / 2 * x := by
    have h1 := (abs_sub_le_iff.mp h_tilt_mean).1; dsimp [b]; linarith [h_σh]
  refine le_trans ?_ (pi_sum_ge_lower_of_tilted hsupp_μ hh0 hx_lo hx_hi hδ_pos hx0 hn
    ((le_max_left _ _).trans hCnx))
  refine Real.exp_le_exp.mpr ?_
  have h_log_mgf := log_mgf_id_ge hM hsupp_μ hmean_μ hh0 hhM
  rw [hvar_μ] at h_log_mgf
  have h_quad_id : σ2 * h ^ 2 / 2 - h * b = -(x ^ 2 / (2 * σ2)) * (1 + 4 * δ + 3 * δ ^ 2) := by
    dsimp [h, b]; field_simp [hσ2_pos.ne']; ring
  have h_delta_eta : 1 + 4 * δ + 3 * δ ^ 2 ≤ 1 + η / 3 := by
    have : δ ^ 2 ≤ δ := by nlinarith [hδ_pos, hδ_le_quarter]
    linarith [hδ_le_eta]
  have h_cubic_err : 2 * M ^ 3 * h ^ 3 ≤ η / 3 * (x ^ 2 / (2 * σ2)) :=
    lower_tail_cubic_err_le hM hσ0 h_var_ge hδ_pos hδ_le_quarter hδ_le_eta hx0
      (hxr.trans (min_le_right _ _))
  have h_step_log : -(x ^ 2 / (2 * σ2)) * (1 + 2 * η / 3) ≤
      Real.log (∫ z, Real.exp (h * z) ∂μ) - h * b := by
    have h_q : -(x ^ 2 / (2 * σ2)) * (1 + η / 3) ≤ σ2 * h ^ 2 / 2 - h * b := by
      rw [h_quad_id, neg_mul, neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left h_delta_eta (by positivity))
    linarith
  have h_log2_err : Real.log 2 ≤ η / 3 * ((n : ℝ) * x ^ 2 / (2 * σ2)) := by
    have h1 := (div_le_iff₀ hη).mp ((le_max_right _ _).trans hCnx)
    have h2 : 1 ≤ η / 3 * ((n : ℝ) * x ^ 2 / (2 * M ^ 2)) := by
      rw [show η / 3 * ((n : ℝ) * x ^ 2 / (2 * M ^ 2)) = (n : ℝ) * x ^ 2 * η / (6 * M ^ 2) by
        ring]
      exact (one_le_div (by positivity)).mpr h1
    have h3 : η / 3 * ((n : ℝ) * x ^ 2 / (2 * M ^ 2)) ≤
        η / 3 * ((n : ℝ) * x ^ 2 / (2 * σ2)) := by gcongr
    have h_log2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    linarith
  have h_mul_n := mul_le_mul_of_nonneg_left h_step_log hn_pos_real.le
  have h_alg : -((n : ℝ) * x ^ 2 / (2 * σ2)) * (1 + η) =
      (n : ℝ) * (-(x ^ 2 / (2 * σ2)) * (1 + 2 * η / 3)) -
        η / 3 * ((n : ℝ) * x ^ 2 / (2 * σ2)) := by ring
  linarith

/-- **Uniform Petrov lower exponential tail bound** for bounded, centered, independent identically
distributed real random variables. -/
theorem petrov_lower_tail_bounded_iid_uniform {M σ0sq η : ℝ}
    (hM : 0 < M) (hσ0 : 0 < σ0sq) (hη : 0 < η) :
    ∃ r > 0, ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ},
      (∀ i, Measurable (Z i)) → iIndepFun Z P → (∀ i, IdentDistrib (Z i) (Z 0) P P) →
      (∀ᵐ ω ∂P, |Z 0 ω| ≤ M) → (∫ ω, Z 0 ω ∂P = 0) → σ0sq ≤ variance (Z 0) P →
      ∀ {n : ℕ} {x : ℝ}, 0 < x → x ≤ r → C ≤ (n : ℝ) * x ^ 2 →
      Real.exp (-((n : ℝ) * x ^ 2 / (2 * variance (Z 0) P)) * (1 + η)) ≤
        P.real {ω | (n : ℝ) * x ≤ ∑ i ∈ Finset.range n, Z i ω} := by
  obtain ⟨r, hr, C, hC, h_unif⟩ := petrov_lower_tail_bounded_iid_uniform₀.{u} hM hσ0 hη
  exact ⟨r, hr, C, hC, fun hZ ↦ h_unif fun i ↦ (hZ i).aemeasurable⟩

/-- **Petrov's lower exponential tail bound** for a fixed sequence of bounded, centered i.i.d.
random variables (a.e.-measurable version). -/
theorem petrov_lower_tail_bounded_iid₀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ i, AEMeasurable (Z i) P)
    (h_indep : iIndepFun Z P) (h_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P) {M : ℝ}
    (hM : 0 < M) (h_bdd : ∀ᵐ ω ∂P, |Z 0 ω| ≤ M) (h_mean : ∫ ω, Z 0 ω ∂P = 0)
    (h_var_pos : 0 < variance (Z 0) P) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ {x : ℝ}, 0 < x → x ≤ r → ∃ N : ℕ, ∀ n ≥ N,
      Real.exp (-((n : ℝ) * x ^ 2 / (2 * variance (Z 0) P)) * (1 + η)) ≤
        P.real {ω | (n : ℝ) * x ≤ ∑ i ∈ Finset.range n, Z i ω} := by
  obtain ⟨r, hr, C, _, h_unif⟩ := petrov_lower_tail_bounded_iid_uniform₀ hM h_var_pos hη
  refine ⟨r, hr, fun {x} hx0 hxr ↦ ⟨⌈C / x ^ 2⌉₊ + 1, fun n hn ↦ ?_⟩⟩
  have hCnx : C ≤ (n : ℝ) * x ^ 2 := (div_le_iff₀ (sq_pos_of_pos hx0)).mp
    ((Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hn))
  exact h_unif hZ_meas h_indep h_ident h_bdd h_mean le_rfl hx0 hxr hCnx

/-- **Petrov's lower exponential tail bound** for a fixed sequence of bounded, centered i.i.d.
random variables. -/
theorem petrov_lower_tail_bounded_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ i, Measurable (Z i))
    (h_indep : iIndepFun Z P) (h_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P) {M : ℝ}
    (hM : 0 < M) (h_bdd : ∀ᵐ ω ∂P, |Z 0 ω| ≤ M) (h_mean : ∫ ω, Z 0 ω ∂P = 0)
    (h_var_pos : 0 < variance (Z 0) P) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ {x : ℝ}, 0 < x → x ≤ r → ∃ N : ℕ, ∀ n ≥ N,
      Real.exp (-((n : ℝ) * x ^ 2 / (2 * variance (Z 0) P)) * (1 + η)) ≤
        P.real {ω | (n : ℝ) * x ≤ ∑ i ∈ Finset.range n, Z i ω} :=
  petrov_lower_tail_bounded_iid₀ (fun i ↦ (hZ_meas i).aemeasurable) h_indep h_ident
    hM h_bdd h_mean h_var_pos hη

end LowerTail

end ProbabilityTheory
