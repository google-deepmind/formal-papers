module

public import PaperLib.Analysis.Prestarlike.Basic

import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff

/-!
# Dixit–Pal Class $\mathcal{R}^\tau(A, B)$ and Sharp Coefficient Bounds

This module defines and develops the Dixit–Pal class $\mathcal{R}^\tau(A, B)$
(`Complex.IsDixitPalClass`) of normalized analytic functions on `Metric.ball (0 : ℂ) 1`
satisfying
$$
  \left|\frac{f'(z) - 1}{(A - B)\tau - B(f'(z) - 1)}\right| < 1
  \qquad (z \in B(0, 1))
$$
for $\tau \in \mathbb{C} \setminus \{0\}$ and $-1 \le B < A \le 1$, including the Padmanabhan
specialization $\tau = 1$, $A = \beta$, $B = -\beta$ ($0 < \beta \le 1$), Clunie's sharp
coefficient bound $|a_n| \le (A - B)|\tau| / n$ ($n \ge 2$), and the explicit extremal power
series witness attaining equality.

## Main declarations

- `Complex.IsDixitPalClass`: the Dixit–Pal class $\mathcal{R}^\tau(A, B)$ on
  `Metric.ball (0 : ℂ) 1`, with `Complex.isDixitPalClass_def`, `Complex.isDixitPalClass_iff`,
  projection lemmas, `Complex.IsDixitPalClass.denominator_ne_zero`,
  `Complex.IsDixitPalClass.norm_div_lt_one`, `Complex.IsDixitPalClass.congr`,
  `Complex.isDixitPalClass_id`, `Complex.not_isDixitPalClass_const`,
  `Complex.exists_isDixitPalClass`, `Complex.exists_not_isDixitPalClass`, and the Padmanabhan
  specialization `Complex.isDixitPalClass_padmanabhan_iff`.
- `Complex.norm_taylorCoeffZero_le_of_isDixitPalClass`: Clunie's coefficient bound
  `‖taylorCoeffZero f n‖ ≤ (A - B) * ‖τ‖ / (n : ℝ)` for `2 ≤ n`.
- `Complex.dixitPalExtremal`: the sharpness extremal series witness, with
  `Complex.dixitPalExtremal_def`, `Complex.dixitPalExtremal_apply`,
  `Complex.dixitPalExtremal_zero`, `Complex.isDixitPalClass_dixitPalExtremal`,
  `Complex.taylorCoeffZero_dixitPalExtremal`, `Complex.norm_taylorCoeffZero_dixitPalExtremal`,
  and `Complex.exists_isDixitPalClass_norm_taylorCoeffZero_eq`.

## References

* K. Chandrasekran, D. J. Prabhakaran, *Univalent Functions involving Generalized Hypergeometric
  Series*, arXiv:2308.04165 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

/-! ### The Dixit–Pal class $\mathcal{R}^\tau(A, B)$ and Padmanabhan specialization -/

section DixitPalClass

/-- The Dixit–Pal class $\mathcal{R}^\tau(A, B)$ on `Metric.ball (0 : ℂ) 1`: normalized analytic
functions `f` (`Complex.IsNormalizedAnalytic f`) with `τ ≠ 0` and `-1 ≤ B < A ≤ 1` satisfying
`‖deriv f z - 1‖ < ‖((A - B : ℝ) : ℂ) * τ - (B : ℂ) * (deriv f z - 1)‖` on
`Metric.ball (0 : ℂ) 1`. -/
def IsDixitPalClass (τ : ℂ) (A B : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ τ ≠ 0 ∧ -1 ≤ B ∧ B < A ∧ A ≤ 1 ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖deriv f z - 1‖ < ‖((A - B : ℝ) : ℂ) * τ - (B : ℂ) * (deriv f z - 1)‖

/-- Definitional characterization of `Complex.IsDixitPalClass`. -/
theorem isDixitPalClass_def {τ : ℂ} {A B : ℝ} {f : ℂ → ℂ} :
    IsDixitPalClass τ A B f ↔
      IsNormalizedAnalytic f ∧ τ ≠ 0 ∧ -1 ≤ B ∧ B < A ∧ A ≤ 1 ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          ‖deriv f z - 1‖ < ‖((A - B : ℝ) : ℂ) * τ - (B : ℂ) * (deriv f z - 1)‖ :=
  Iff.rfl

/-- Definitional characterization of `Complex.IsDixitPalClass`. -/
@[simp, grind =]
theorem isDixitPalClass_iff {τ : ℂ} {A B : ℝ} {f : ℂ → ℂ} :
    IsDixitPalClass τ A B f ↔
      IsNormalizedAnalytic f ∧ τ ≠ 0 ∧ -1 ≤ B ∧ B < A ∧ A ≤ 1 ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          ‖deriv f z - 1‖ < ‖((A - B : ℝ) : ℂ) * τ - (B : ℂ) * (deriv f z - 1)‖ :=
  Iff.rfl

/-- Every function in `Complex.IsDixitPalClass` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsDixitPalClass.isNormalizedAnalytic {τ : ℂ} {A B : ℝ} {f : ℂ → ℂ}
    (hf : IsDixitPalClass τ A B f) : IsNormalizedAnalytic f := hf.1

/-- The complex order parameter `τ` of `Complex.IsDixitPalClass` is nonzero. -/
theorem IsDixitPalClass.tau_ne_zero {τ : ℂ} {A B : ℝ} {f : ℂ → ℂ}
    (hf : IsDixitPalClass τ A B f) : τ ≠ 0 := hf.2.1

/-- The lower parameter `B` of `Complex.IsDixitPalClass` satisfies `-1 ≤ B`. -/
theorem IsDixitPalClass.neg_one_le_B {τ : ℂ} {A B : ℝ} {f : ℂ → ℂ}
    (hf : IsDixitPalClass τ A B f) : -1 ≤ B := hf.2.2.1

/-- The parameters of `Complex.IsDixitPalClass` satisfy `B < A`. -/
theorem IsDixitPalClass.B_lt_A {τ : ℂ} {A B : ℝ} {f : ℂ → ℂ}
    (hf : IsDixitPalClass τ A B f) : B < A := hf.2.2.2.1

/-- The upper parameter `A` of `Complex.IsDixitPalClass` satisfies `A ≤ 1`. -/
theorem IsDixitPalClass.A_le_one {τ : ℂ} {A B : ℝ} {f : ℂ → ℂ}
    (hf : IsDixitPalClass τ A B f) : A ≤ 1 := hf.2.2.2.2.1

/-- The Dixit–Pal denominator `((A - B : ℝ) : ℂ) * τ - (B : ℂ) * (deriv f z - 1)` is nonzero on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsDixitPalClass.denominator_ne_zero {τ : ℂ} {A B : ℝ} {f : ℂ → ℂ}
    (hf : IsDixitPalClass τ A B f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ((A - B : ℝ) : ℂ) * τ - (B : ℂ) * (deriv f z - 1) ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (hf.2.2.2.2.2 z hz))

/-- Quotient form of the Dixit–Pal inequality on `Metric.ball (0 : ℂ) 1`. -/
theorem IsDixitPalClass.norm_div_lt_one {τ : ℂ} {A B : ℝ} {f : ℂ → ℂ}
    (hf : IsDixitPalClass τ A B f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖(deriv f z - 1) / (((A - B : ℝ) : ℂ) * τ - (B : ℂ) * (deriv f z - 1))‖ < 1 := by
  rw [norm_div, div_lt_one (norm_pos_iff.mpr (hf.denominator_ne_zero hz))]
  exact hf.2.2.2.2.2 z hz

/-- Membership in `Complex.IsDixitPalClass` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsDixitPalClass.congr {τ : ℂ} {A B : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsDixitPalClass τ A B f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsDixitPalClass τ A B f₂ := by
  refine ⟨hf.1.congr heq, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, fun z hz ↦ ?_⟩
  rw [← (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
  exact hf.2.2.2.2.2 z hz

/-- The identity map belongs to `Complex.IsDixitPalClass τ A B` whenever `τ ≠ 0` and
`-1 ≤ B < A ≤ 1`. -/
theorem isDixitPalClass_id {τ : ℂ} {A B : ℝ} (hτ : τ ≠ 0) (hB : -1 ≤ B) (hBA : B < A)
    (hA : A ≤ 1) : IsDixitPalClass τ A B id := by
  refine ⟨isNormalizedAnalytic_id, hτ, hB, hBA, hA, fun z _ ↦ ?_⟩
  simp only [deriv_id, sub_self, norm_zero, mul_zero, sub_zero, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sub_pos.mpr hBA).le]
  exact mul_pos (sub_pos.mpr hBA) (norm_pos_iff.mpr hτ)

/-- No constant function belongs to `Complex.IsDixitPalClass`. -/
theorem not_isDixitPalClass_const (τ : ℂ) (A B : ℝ) (c : ℂ) :
    ¬ IsDixitPalClass τ A B (fun _ ↦ c) :=
  fun hf ↦ not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic

/-- Positive non-vacuity witness for `Complex.IsDixitPalClass`. -/
theorem exists_isDixitPalClass : ∃ (τ : ℂ) (A B : ℝ) (f : ℂ → ℂ), IsDixitPalClass τ A B f :=
  ⟨1, 1, -1, id, isDixitPalClass_id one_ne_zero le_rfl (by norm_num) le_rfl⟩

/-- Negative non-tautology witness for `Complex.IsDixitPalClass`. -/
theorem exists_not_isDixitPalClass :
    ∃ (τ : ℂ) (A B : ℝ) (f : ℂ → ℂ), ¬ IsDixitPalClass τ A B f :=
  ⟨1, 1, -1, fun _ ↦ 0, not_isDixitPalClass_const 1 1 (-1) 0⟩

/-- Padmanabhan's specialization: for `0 < β ≤ 1`, `IsDixitPalClass 1 β (-β) f` holds iff
`f ∈ IsNormalizedAnalytic` and `deriv f z + 1 ≠ 0` with `‖(deriv f z - 1) / (deriv f z + 1)‖ < β`
on `Metric.ball (0 : ℂ) 1`. -/
theorem isDixitPalClass_padmanabhan_iff {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {f : ℂ → ℂ} :
    IsDixitPalClass 1 β (-β) f ↔
      IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          deriv f z + 1 ≠ 0 ∧ ‖(deriv f z - 1) / (deriv f z + 1)‖ < β := by
  have halg : ∀ w : ℂ,
      ((β - (-β) : ℝ) : ℂ) * 1 - ((-β : ℝ) : ℂ) * (w - 1) = (β : ℂ) * (w + 1) := fun w ↦ by
    push_cast; ring
  have hnorm : ∀ w : ℂ, ‖(β : ℂ) * (w + 1)‖ = β * ‖w + 1‖ := fun w ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ0.le]
  rw [isDixitPalClass_iff]
  refine ⟨fun ⟨hfA, _, _, _, _, hineq⟩ ↦ ⟨hfA, fun z hz ↦ ?_⟩, fun ⟨hfA, hineq⟩ ↦
    ⟨hfA, one_ne_zero, neg_le_neg hβ1, neg_lt_self hβ0, hβ1, fun z hz ↦ ?_⟩⟩
  · have hz' := hineq z hz
    rw [halg, hnorm] at hz'
    have hpos : 0 < ‖deriv f z + 1‖ :=
      pos_of_mul_pos_right ((norm_nonneg _).trans_lt hz') hβ0.le
    refine ⟨norm_pos_iff.mp hpos, ?_⟩
    rw [norm_div, div_lt_iff₀ hpos]; linarith
  · obtain ⟨hne, hdiv⟩ := hineq z hz
    rw [halg, hnorm]
    have hpos : 0 < ‖deriv f z + 1‖ := norm_pos_iff.mpr hne
    rw [norm_div, div_lt_iff₀ hpos] at hdiv; linarith

end DixitPalClass

/-! ### Clunie's method and sharp coefficient bound -/

section ClunieBound

private lemma eball_zero_one_eq_ball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
  simpa using (Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1))

private noncomputable def tailFun (h : ℂ → ℂ) (d : ℕ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, taylorCoeffZero h (k + d) * z ^ k

private lemma hasFPowerSeriesOnBall_tailFun {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (d : ℕ) :
    HasFPowerSeriesOnBall (tailFun h d)
      (FormalMultilinearSeries.ofScalars ℂ (fun k ↦ taylorCoeffZero h (k + d))) 0 1 := by
  let c : ℕ → ℂ := fun k ↦ taylorCoeffZero h (k + d)
  let p := FormalMultilinearSeries.ofScalars ℂ (taylorCoeffZero h)
  let q := FormalMultilinearSeries.ofScalars ℂ c
  have hp : (1 : ℝ≥0∞) ≤ p.radius := (hasFPowerSeriesOnBall_taylorCoeffZero hh).r_le
  have hrad : (1 : ℝ≥0∞) ≤ q.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    rcases eq_or_ne ρ 0 with rfl | hρ0
    · simp
    · obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius (hρ.trans_le hp)
      refine FormalMultilinearSeries.le_radius_of_bound _ (C / (ρ : ℝ) ^ d) fun k ↦ ?_
      have hk := hC (k + d)
      rw [FormalMultilinearSeries.ofScalars_norm] at hk ⊢
      rw [le_div_iff₀ (pow_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hρ0)) d)]
      calc ‖c k‖ * (ρ : ℝ) ^ k * (ρ : ℝ) ^ d
          = ‖taylorCoeffZero h (k + d)‖ * (ρ : ℝ) ^ (k + d) := by rw [pow_add]; ring
        _ ≤ C := hk
  refine (((q.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad).congr
    fun z _ ↦ ?_)
  change FormalMultilinearSeries.ofScalarsSum (E := ℂ) c z = tailFun h d z
  rw [FormalMultilinearSeries.ofScalars_sum_eq]; rfl

private lemma differentiableOn_tailFun {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (d : ℕ) :
    DifferentiableOn ℂ (tailFun h d) (Metric.ball 0 1) := by
  rw [← eball_zero_one_eq_ball]
  exact (hasFPowerSeriesOnBall_tailFun hh d).analyticOnNhd.differentiableOn

private lemma sub_sum_range_eq_pow_mul_tailFun {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (d : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    h z - ∑ k ∈ Finset.range d, taylorCoeffZero h k * z ^ k = z ^ d * tailFun h d z := by
  have hz_eb : z ∈ Metric.eball (0 : ℂ) (1 : ℝ≥0∞) := by rwa [eball_zero_one_eq_ball]
  have htail : HasSum (fun k : ℕ ↦ taylorCoeffZero h (k + d) * z ^ (k + d))
      (z ^ d * tailFun h d z) := by
    have hs := (hasFPowerSeriesOnBall_tailFun hh d).hasSum hz_eb
    rw [zero_add] at hs
    exact (hs.mul_left (z ^ d)).congr_fun fun k ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, pow_add]; ring
  exact ((hasSum_nat_add_iff' d).mpr (hasSum_taylorCoeffZero_mul_pow hh hz)).unique htail

private lemma intervalIntegral_exp_int_mul_I (k : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((k : ℂ) * ((θ : ℂ) * I))) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hkc : (k : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) I_ne_zero
    let F : ℝ → ℂ := fun θ ↦ ((k : ℂ) * I)⁻¹ * Complex.exp ((k : ℂ) * ((θ : ℂ) * I))
    have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp ((k : ℂ) * ((θ : ℂ) * I))) θ := fun θ _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ (k : ℂ) * ((t : ℂ) * I)) ((k : ℂ) * I) θ := by
        simpa using (((hasDerivAt_id θ).ofReal_comp.mul_const I).const_mul (k : ℂ))
      exact (hlin.cexp.const_mul ((k : ℂ) * I)⁻¹).congr_deriv
        (by rw [mul_comm (Complex.exp _), ← mul_assoc, inv_mul_cancel₀ hkc, one_mul])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((Continuous.cexp (continuous_const.mul
        (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable _ _)]
    have h2pi : Complex.exp ((k : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * I)) = 1 := by
      rw [show (k : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * I) = (k : ℂ) * (2 * Real.pi * I) by
        push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    dsimp only [F]; rw [h2pi]; simp

private lemma integral_norm_sq_sum_circleMap (c : ℕ → ℂ) (N : ℕ) (r : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖∑ k ∈ Finset.range N, c k * circleMap 0 r θ ^ k‖ ^ 2) =
      2 * Real.pi * ∑ k ∈ Finset.range N, ‖c k‖ ^ 2 * r ^ (2 * k) := by
  let S : ℝ → ℂ := fun θ ↦ ∑ k ∈ Finset.range N, c k * circleMap 0 r θ ^ k
  let F : ℝ → ℂ := fun θ ↦ starRingEnd ℂ (S θ) * S θ
  have hS_cont : Continuous S := continuous_finsetSum _ fun k _ ↦
    continuous_const.mul ((continuous_circleMap 0 r).pow k)
  have hF_cont : Continuous F := (Complex.continuous_conj.comp hS_cont).mul hS_cont
  let term : ℕ → ℕ → ℝ → ℂ := fun j k θ ↦
    (starRingEnd ℂ (c j) * c k * (r : ℂ) ^ (j + k)) *
      Complex.exp ((Int.cast ((k : ℤ) - (j : ℤ)) : ℂ) * ((θ : ℂ) * I))
  have hF_expand : ∀ θ : ℝ, F θ = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, term j k θ := by
    intro θ; dsimp only [F, S]; rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcm_c : starRingEnd ℂ (circleMap 0 r θ) = (r : ℂ) * Complex.exp (-((θ : ℂ) * I)) := by
      simp [circleMap, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hcm : circleMap 0 r θ = (r : ℂ) * Complex.exp ((θ : ℂ) * I) := by simp [circleMap]
    rw [map_mul, map_pow, hcm_c, hcm, mul_pow, mul_pow, ← exp_natCast_mul,
      ← exp_natCast_mul]
    have hexp : Complex.exp ((j : ℕ) * -((θ : ℂ) * I)) * Complex.exp ((k : ℕ) * ((θ : ℂ) * I)) =
        Complex.exp ((Int.cast ((k : ℤ) - (j : ℤ)) : ℂ) * ((θ : ℂ) * I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    dsimp only [term]
    rw [show starRingEnd ℂ (c j) * ((r : ℂ) ^ j * Complex.exp ((j : ℕ) * -((θ : ℂ) * I))) *
        (c k * ((r : ℂ) ^ k * Complex.exp ((k : ℕ) * ((θ : ℂ) * I)))) =
        (starRingEnd ℂ (c j) * c k * ((r : ℂ) ^ j * (r : ℂ) ^ k)) *
          (Complex.exp ((j : ℕ) * -((θ : ℂ) * I)) *
            Complex.exp ((k : ℕ) * ((θ : ℂ) * I))) by ring, ← pow_add, hexp]
  have hterm_int : ∀ j k : ℕ, IntervalIntegrable (term j k) volume 0 (2 * Real.pi) :=
    fun j k ↦ (Continuous.mul continuous_const (Continuous.cexp
      (continuous_const.mul (Complex.continuous_ofReal.mul continuous_const)))).intervalIntegrable
      0 (2 * Real.pi)
  have hterm_sum : ∀ j : ℕ,
      IntervalIntegrable (fun θ ↦ ∑ k ∈ Finset.range N, term j k θ) volume 0 (2 * Real.pi) :=
    fun j ↦ (continuous_finsetSum _ fun k _ ↦ Continuous.mul continuous_const (Continuous.cexp
      (continuous_const.mul (Complex.continuous_ofReal.mul continuous_const)))).intervalIntegrable
      0 (2 * Real.pi)
  have hF_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), F θ) =
      ((2 * Real.pi * ∑ k ∈ Finset.range N, ‖c k‖ ^ 2 * r ^ (2 * k) : ℝ) : ℂ) := by
    simp_rw [hF_expand]
    rw [intervalIntegral.integral_finsetSum (f := fun j θ ↦ ∑ k ∈ Finset.range N, term j k θ)
      fun j _ ↦ hterm_sum j]
    have hsum : (∑ j ∈ Finset.range N, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∑ k ∈ Finset.range N, term j k θ) =
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          (starRingEnd ℂ (c j) * c k * (r : ℂ) ^ (j + k)) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp ((Int.cast ((k : ℤ) - (j : ℤ)) : ℂ) * ((θ : ℂ) * I)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum (f := term j) fun k _ ↦ hterm_int j k]
      exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
    rw [hsum]
    have hsum2 : (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          (starRingEnd ℂ (c j) * c k * (r : ℂ) ^ (j + k)) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp ((Int.cast ((k : ℤ) - (j : ℤ)) : ℂ) * ((θ : ℂ) * I))) =
        ∑ j ∈ Finset.range N,
          (starRingEnd ℂ (c j) * c j * (r : ℂ) ^ (2 * j)) * (2 * Real.pi : ℂ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.sum_eq_single j]
      · rw [sub_self, intervalIntegral_exp_int_mul_I, ite_eq_left rfl, show j + j = 2 * j by ring]
      · intro k _ hkj
        have hne : (k : ℤ) - (j : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkj)
        rw [intervalIntegral_exp_int_mul_I, ite_eq_right hne, mul_zero]
      · intro hjn; exact absurd hj hjn
    rw [hsum2]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hconj : starRingEnd ℂ (c j) * c j = ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    rw [hconj]; push_cast; ring
  have hre := Complex.reCLM.intervalIntegral_comp_comm
    (hF_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
  have hF_re : ∀ θ : ℝ, ‖S θ‖ ^ 2 = (F θ).re := fun θ ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq (S θ)),
      Complex.normSq_eq_conj_mul_self]
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), (F θ).re) = (∫ θ in (0 : ℝ)..(2 * Real.pi), F θ).re at hre
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S θ‖ ^ 2) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (F θ).re :=
    intervalIntegral.integral_congr fun θ _ ↦ hF_re θ
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S θ‖ ^ 2) = _
  rw [hcongr, hre, hF_int, Complex.ofReal_re]

private lemma taylorCoeffZero_deriv_sub_one {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    taylorCoeffZero (fun z ↦ deriv f z - 1) 0 = 0 ∧
      ∀ k : ℕ, 1 ≤ k → taylorCoeffZero (fun z ↦ deriv f z - 1) k =
        ((k + 1 : ℕ) : ℂ) * taylorCoeffZero f (k + 1) := by
  let g : ℂ → ℂ := fun z ↦ deriv f z - 1
  refine ⟨by rw [taylorCoeffZero_zero]; simp [hf.deriv_zero], fun k hk ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hdg : deriv g = deriv (deriv f) := funext fun _ ↦ deriv_sub_const 1
  rw [taylorCoeffZero_def, taylorCoeffZero_def, iteratedDeriv_succ', hdg, ← iteratedDeriv_succ',
    ← iteratedDeriv_succ', Nat.factorial_succ (j + 1), Nat.cast_mul]
  have h1 : ((j + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have h2 : (((j + 1).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [h1, h2]

/-- **Clunie's coefficient bound** for `Complex.IsDixitPalClass`: every `f ∈ IsDixitPalClass τ A B`
satisfies `‖taylorCoeffZero f n‖ ≤ (A - B) * ‖τ‖ / (n : ℝ)` for every `2 ≤ n`. -/
theorem norm_taylorCoeffZero_le_of_isDixitPalClass {τ : ℂ} {A B : ℝ} {f : ℂ → ℂ}
    (hf : IsDixitPalClass τ A B f) {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero f n‖ ≤ (A - B) * ‖τ‖ / (n : ℝ) := by
  let m : ℕ := n - 1
  have hm : 1 ≤ m := by omega
  have hmn : m + 1 = n := by omega
  let g : ℂ → ℂ := fun z ↦ deriv f z - 1
  let ω : ℂ → ℂ := fun z ↦ g z / (((A - B : ℝ) : ℂ) * τ - (B : ℂ) * g z)
  have hfA := hf.isNormalizedAnalytic
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    (hfA.differentiableOn.deriv isOpen_ball).sub_const 1
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) :=
    hg_diff.div ((differentiableOn_const _).sub ((differentiableOn_const _).mul hg_diff))
      fun z hz ↦ hf.denominator_ne_zero hz
  have hω0 : ω 0 = 0 := by simp [ω, g, hfA.deriv_zero]
  have hω : IsSchwarzMap ω := isSchwarzMap_iff.mpr
    ⟨hω_diff, fun z hz ↦ mem_ball_zero_iff.mpr (hf.norm_div_lt_one hz), hω0⟩
  have hω_coeff0 : taylorCoeffZero ω 0 = 0 := by rw [taylorCoeffZero_zero, hω0]
  obtain ⟨hg_c0, hg_ck⟩ := taylorCoeffZero_deriv_sub_one hfA
  have hg_c0' : taylorCoeffZero g 0 = 0 := hg_c0
  let P : ℂ → ℂ := fun z ↦ ∑ k ∈ Finset.range (m + 1), taylorCoeffZero g k * z ^ k
  let Q : ℂ → ℂ := fun z ↦ ∑ k ∈ Finset.range m, taylorCoeffZero g k * z ^ k
  let H : ℂ → ℂ := fun z ↦ tailFun g (m + 1) z + (B : ℂ) * tailFun g m z * tailFun ω 1 z
  have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 1) :=
    (differentiableOn_tailFun hg_diff (m + 1)).add
      (((differentiableOn_const (B : ℂ)).mul (differentiableOn_tailFun hg_diff m)).mul
        (differentiableOn_tailFun hω.differentiableOn 1))
  have hid_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      P z + z ^ (m + 1) * H z = (((A - B : ℝ) : ℂ) * τ - (B : ℂ) * Q z) * ω z := fun z hz ↦ by
    have hR := sub_sum_range_eq_pow_mul_tailFun hg_diff (m + 1) hz
    have hG := sub_sum_range_eq_pow_mul_tailFun hg_diff m hz
    have hω_eq : ω z = z * tailFun ω 1 z := by
      simpa [Finset.sum_range_one, hω_coeff0] using
        sub_sum_range_eq_pow_mul_tailFun hω.differentiableOn 1 hz
    have hgω : g z = (((A - B : ℝ) : ℂ) * τ - (B : ℂ) * g z) * ω z := by
      dsimp only [ω]; rw [mul_div_cancel₀ _ (hf.denominator_ne_zero hz)]
    have hPQ : g z + (B : ℂ) * g z * ω z = P z + z ^ (m + 1) * H z + (B : ℂ) * Q z * ω z := by
      calc g z + (B : ℂ) * g z * ω z
          = (P z + (g z - P z)) + (B : ℂ) * (Q z + (g z - Q z)) * ω z := by ring
        _ = P z + (z ^ (m + 1) * tailFun g (m + 1) z +
              (B : ℂ) * (z ^ m * tailFun g m z) * (z * tailFun ω 1 z)) +
              (B : ℂ) * Q z * ω z := by rw [← hR, ← hG, ← hω_eq]; ring
        _ = P z + z ^ (m + 1) * H z + (B : ℂ) * Q z * ω z := by simp only [H, pow_succ]; ring
    linear_combination hgω - hPQ
  have hr_bound : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ‖taylorCoeffZero g m‖ ^ 2 * r ^ (2 * m) ≤ ((A - B) * ‖τ‖) ^ 2 := fun r ⟨hr0, hr1⟩ ↦ by
    let ζ : ℝ → ℂ := circleMap 0 r
    have hζ_mem : ∀ θ : ℝ, ζ θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]; exact hr1
    have hH_dc := hH_diff.diffContOnCl_ball (closedBall_subset_ball hr1)
    have hP_cont : Continuous (fun θ ↦ P (ζ θ)) :=
      continuous_finsetSum _ fun k _ ↦ continuous_const.mul ((continuous_circleMap 0 r).pow k)
    have hQ_cont : Continuous (fun θ ↦ Q (ζ θ)) :=
      continuous_finsetSum _ fun k _ ↦ continuous_const.mul ((continuous_circleMap 0 r).pow k)
    have hH_cont : Continuous (fun θ ↦ H (ζ θ)) :=
      hH_diff.continuousOn.comp_continuous (continuous_circleMap 0 r) hζ_mem
    have hTail_cont : Continuous (fun θ ↦ ζ θ ^ (m + 1) * H (ζ θ)) :=
      ((continuous_circleMap 0 r).pow (m + 1)).mul hH_cont
    have hcross_c : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        starRingEnd ℂ (P (ζ θ)) * (ζ θ ^ (m + 1) * H (ζ θ))) = 0 := by
      let cterm : ℕ → ℝ → ℂ := fun k θ ↦
        (starRingEnd ℂ (taylorCoeffZero g k) * (r : ℂ) ^ (2 * k)) *
          (ζ θ ^ ((m + 1 - k : ℕ) : ℤ) • H (ζ θ))
      have hexp : ∀ θ : ℝ, starRingEnd ℂ (P (ζ θ)) * (ζ θ ^ (m + 1) * H (ζ θ)) =
          ∑ k ∈ Finset.range (m + 1), cterm k θ := fun θ ↦ by
        simp only [P, map_sum, map_mul, map_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hzz : starRingEnd ℂ (ζ θ) * ζ θ = (r : ℂ) ^ 2 := by
          rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
            norm_circleMap_zero, abs_of_pos hr0]; push_cast; rfl
        have hk_pow : ζ θ ^ (m + 1) = ζ θ ^ k * ζ θ ^ (m + 1 - k) := by
          rw [← pow_add, Nat.add_sub_of_le (hkm.trans (Nat.le_succ m))]
        dsimp only [cterm]
        have halg : starRingEnd ℂ (taylorCoeffZero g k) * starRingEnd ℂ (ζ θ) ^ k *
            (ζ θ ^ k * ζ θ ^ (m + 1 - k) * H (ζ θ)) =
            starRingEnd ℂ (taylorCoeffZero g k) * ((starRingEnd ℂ (ζ θ) * ζ θ) ^ k) *
              (ζ θ ^ (m + 1 - k) * H (ζ θ)) := by rw [mul_pow]; ring
        rw [smul_eq_mul, hk_pow, halg, hzz, ← pow_mul, mul_comm 2 k, zpow_natCast, mul_assoc]
      simp_rw [hexp]
      rw [intervalIntegral.integral_finsetSum (f := cterm) fun k _ ↦
        (Continuous.mul continuous_const (((continuous_circleMap 0 r).zpow₀ _ fun θ ↦ Or.inl
          (circleMap_ne_center hr0.ne')).smul hH_cont)).intervalIntegrable 0 (2 * Real.pi)]
      exact Finset.sum_eq_zero fun k hk ↦ by
        rw [intervalIntegral.integral_const_mul, hH_dc.intervalIntegral_circleMap_zpow_smul_eq_zero
          hr0.le (by have := Finset.mem_range.mp hk; omega), mul_zero]
    have hcross_re : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (starRingEnd ℂ (P (ζ θ)) * (ζ θ ^ (m + 1) * H (ζ θ))).re) = 0 := by
      have hre := Complex.reCLM.intervalIntegral_comp_comm (μ := volume)
        (((Complex.continuous_conj.comp hP_cont).mul hTail_cont).intervalIntegrable 0 (2 * Real.pi))
      change (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (starRingEnd ℂ (P (ζ θ)) * (ζ θ ^ (m + 1) * H (ζ θ))).re) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          starRingEnd ℂ (P (ζ θ)) * (ζ θ ^ (m + 1) * H (ζ θ))).re at hre
      rw [hre, hcross_c, Complex.zero_re]
    have hsplit_norm : ∀ θ : ℝ, ‖P (ζ θ) + ζ θ ^ (m + 1) * H (ζ θ)‖ ^ 2 =
        ‖P (ζ θ)‖ ^ 2 + ‖ζ θ ^ (m + 1) * H (ζ θ)‖ ^ 2 +
          2 * (starRingEnd ℂ (P (ζ θ)) * (ζ θ ^ (m + 1) * H (ζ θ))).re := fun θ ↦ by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_add]
      congr 2; simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
      ring
    have hP_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖P (ζ θ)‖ ^ 2) ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖P (ζ θ) + ζ θ ^ (m + 1) * H (ζ θ)‖ ^ 2 := by
      have hi1 : IntervalIntegrable (fun θ ↦ ‖P (ζ θ)‖ ^ 2) volume 0 (2 * Real.pi) :=
        (hP_cont.norm.pow 2).intervalIntegrable 0 (2 * Real.pi)
      have hi2 : IntervalIntegrable (fun θ ↦ ‖ζ θ ^ (m + 1) * H (ζ θ)‖ ^ 2)
          volume 0 (2 * Real.pi) :=
        (hTail_cont.norm.pow 2).intervalIntegrable 0 (2 * Real.pi)
      have hi3 : IntervalIntegrable
          (fun θ ↦ 2 * (starRingEnd ℂ (P (ζ θ)) * (ζ θ ^ (m + 1) * H (ζ θ))).re)
          volume 0 (2 * Real.pi) :=
        ((continuous_const.mul (Complex.continuous_re.comp
          ((Complex.continuous_conj.comp hP_cont).mul hTail_cont)))).intervalIntegrable
          0 (2 * Real.pi)
      simp_rw [hsplit_norm]
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, hcross_re, mul_zero, add_zero]
      have hnn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖ζ θ ^ (m + 1) * H (ζ θ)‖ ^ 2 :=
        intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
      linarith
    have hQ_rhs : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖P (ζ θ) + ζ θ ^ (m + 1) * H (ζ θ)‖ ^ 2) ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖((A - B : ℝ) : ℂ) * τ - (B : ℂ) * Q (ζ θ)‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
        (((Continuous.add hP_cont hTail_cont).norm.pow 2).intervalIntegrable 0 (2 * Real.pi))
        (((continuous_const.sub (continuous_const.mul hQ_cont)).norm.pow 2).intervalIntegrable
          0 (2 * Real.pi)) fun θ _ ↦ ?_
      rw [hid_ball (ζ θ) (hζ_mem θ), norm_mul, mul_pow]
      have hω_sq : ‖ω (ζ θ)‖ ^ 2 ≤ 1 := by
        have hlt := mem_ball_zero_iff.mp (hω.mapsTo (hζ_mem θ))
        nlinarith [norm_nonneg (ω (ζ θ))]
      exact mul_le_of_le_one_right (sq_nonneg _) hω_sq
    let d : ℕ → ℂ := fun k ↦
      if k = 0 then ((A - B : ℝ) : ℂ) * τ else -(B : ℂ) * taylorCoeffZero g k
    have hQ_poly : ∀ z : ℂ, ((A - B : ℝ) : ℂ) * τ - (B : ℂ) * Q z =
        ∑ k ∈ Finset.range m, d k * z ^ k := fun z ↦ by
      have hm0 : 0 ∈ Finset.range m := Finset.mem_range.mpr hm
      dsimp only [Q]
      rw [← Finset.add_sum_erase (Finset.range m) (fun k ↦ taylorCoeffZero g k * z ^ k) hm0,
        ← Finset.add_sum_erase (Finset.range m) (fun k ↦ d k * z ^ k) hm0]
      simp only [d, ite_eq_left rfl, pow_zero, mul_one, hg_c0', zero_add]
      rw [sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_right (Finset.mem_erase.mp hk).1]; ring
    have hP_parseval := integral_norm_sq_sum_circleMap (taylorCoeffZero g) (m + 1) r
    have hQ_parseval := integral_norm_sq_sum_circleMap d m r
    simp_rw [← hQ_poly] at hQ_parseval
    have hcomb := hP_int.trans hQ_rhs
    rw [hP_parseval, hQ_parseval] at hcomb
    have hcancel := (mul_le_mul_iff_of_pos_left Real.two_pi_pos).mp hcomb
    have hB_sq : B ^ 2 ≤ 1 := by nlinarith [hf.B_lt_A, hf.A_le_one, hf.neg_one_le_B]
    have hQ_le : (∑ k ∈ Finset.range m, ‖d k‖ ^ 2 * r ^ (2 * k)) ≤
        ((A - B) * ‖τ‖) ^ 2 + ∑ k ∈ Finset.range m, ‖taylorCoeffZero g k‖ ^ 2 * r ^ (2 * k) := by
      have hm0 : 0 ∈ Finset.range m := Finset.mem_range.mpr hm
      rw [← Finset.add_sum_erase (Finset.range m) (fun k ↦ ‖d k‖ ^ 2 * r ^ (2 * k)) hm0,
        ← Finset.add_sum_erase (Finset.range m)
          (fun k ↦ ‖taylorCoeffZero g k‖ ^ 2 * r ^ (2 * k)) hm0]
      simp only [d, ite_eq_left rfl, mul_zero, pow_zero, mul_one, hg_c0', norm_zero,
        zero_pow two_ne_zero, zero_add, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sub_pos.mpr hf.B_lt_A).le]
      refine add_le_add le_rfl (Finset.sum_le_sum fun k hk ↦ ?_)
      rw [ite_eq_right (Finset.mem_erase.mp hk).1, norm_mul, norm_neg, Complex.norm_real, mul_pow,
        Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (sq_nonneg _) hB_sq) (pow_nonneg hr0.le _)
    rw [Finset.sum_range_succ] at hcancel
    linarith
  have hlim : ‖taylorCoeffZero g m‖ ^ 2 ≤ ((A - B) * ‖τ‖) ^ 2 := by
    have hcont : ContinuousAt (fun r : ℝ ↦ ‖taylorCoeffZero g m‖ ^ 2 * r ^ (2 * m)) 1 :=
      continuousAt_const.mul (continuousAt_id.pow (2 * m))
    exact le_of_tendsto (by simpa using (hcont.continuousWithinAt (s := Set.Iio 1)).tendsto)
      (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr; exact hr_bound r hr)
  have hnorm_g : ‖taylorCoeffZero g m‖ ≤ (A - B) * ‖τ‖ := by
    have hnn2 : 0 ≤ (A - B) * ‖τ‖ := mul_nonneg (sub_pos.mpr hf.B_lt_A).le (norm_nonneg _)
    nlinarith [norm_nonneg (taylorCoeffZero g m)]
  have hgm := hg_ck m hm
  rw [hmn] at hgm
  rw [hgm, norm_mul, Complex.norm_natCast] at hnorm_g
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact (le_div_iff₀ hn_pos).mpr (by linarith)

end ClunieBound

/-! ### Sharpness extremal witness -/

section Extremal

/-- Extremal power series witness for `Complex.IsDixitPalClass`:
`z ↦ z + ((A - B : ℝ) : ℂ) * τ * ∑' k, ((-B) ^ k / ((k + 1) * (n - 1) + 1)) * z ^ ...`. -/
noncomputable def dixitPalExtremal (τ : ℂ) (A B : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  z + ((A - B : ℝ) : ℂ) * τ *
    ∑' k : ℕ, ((-B : ℂ) ^ k / (((k + 1) * (n - 1) + 1 : ℕ) : ℂ)) * z ^ ((k + 1) * (n - 1) + 1)

/-- Definitional formula for `Complex.dixitPalExtremal`. -/
theorem dixitPalExtremal_def (τ : ℂ) (A B : ℝ) (n : ℕ) :
    dixitPalExtremal τ A B n = fun z ↦ z + ((A - B : ℝ) : ℂ) * τ *
      ∑' k : ℕ, ((-B : ℂ) ^ k / (((k + 1) * (n - 1) + 1 : ℕ) : ℂ)) *
        z ^ ((k + 1) * (n - 1) + 1) := by rfl

/-- Pointwise evaluation formula for `Complex.dixitPalExtremal`. -/
@[simp, grind =]
theorem dixitPalExtremal_apply (τ : ℂ) (A B : ℝ) (n : ℕ) (z : ℂ) :
    dixitPalExtremal τ A B n z = z + ((A - B : ℝ) : ℂ) * τ *
      ∑' k : ℕ, ((-B : ℂ) ^ k / (((k + 1) * (n - 1) + 1 : ℕ) : ℂ)) *
        z ^ ((k + 1) * (n - 1) + 1) := by rfl

/-- `Complex.dixitPalExtremal τ A B n` vanishes at `0`. -/
theorem dixitPalExtremal_zero (τ : ℂ) (A B : ℝ) (n : ℕ) :
    dixitPalExtremal τ A B n 0 = 0 := by simp [dixitPalExtremal_apply]

private noncomputable def dixitPalExtremalCoeff (τ : ℂ) (A B : ℝ) (n j : ℕ) : ℂ :=
  if j = 1 then 1
  else if 2 ≤ j ∧ (n - 1) ∣ (j - 1) then
    ((A - B : ℝ) : ℂ) * τ * ((-B : ℂ) ^ ((j - 1) / (n - 1) - 1) / (j : ℂ))
  else 0

private lemma dixitPalExtremalIdx_inj {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (fun k : ℕ ↦ (k + 1) * m + 1) := fun _ _ h ↦
  Nat.succ_injective (Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel h))

private lemma one_not_mem_range_dixitPalExtremalIdx {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℕ) ∉ Set.range (fun k : ℕ ↦ (k + 1) * m + 1) := fun ⟨_, hk⟩ ↦ by
  dsimp only at hk; nlinarith

private lemma dixitPalExtremalCoeff_self (τ : ℂ) (A B : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    dixitPalExtremalCoeff τ A B n n = ((A - B : ℝ) : ℂ) * τ / (n : ℂ) := by
  have hm_pos : 0 < n - 1 := by omega
  rw [dixitPalExtremalCoeff, ite_eq_right (by omega), ite_eq_left ⟨hn, dvd_refl _⟩,
    Nat.div_self hm_pos, Nat.sub_self, pow_zero, one_div, ← div_eq_mul_inv]

private lemma dixitPalExtremalCoeff_idx (τ : ℂ) (A B : ℝ) {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    dixitPalExtremalCoeff τ A B n ((k + 1) * (n - 1) + 1) =
      ((A - B : ℝ) : ℂ) * τ * ((-B : ℂ) ^ k / (((k + 1) * (n - 1) + 1 : ℕ) : ℂ)) := by
  have hm_pos : 0 < n - 1 := by omega
  have h2 : 2 ≤ (k + 1) * (n - 1) + 1 := by nlinarith
  have hdvd : (n - 1) ∣ ((k + 1) * (n - 1) + 1 - 1) := by
    rw [Nat.add_sub_cancel]; exact dvd_mul_left _ _
  rw [dixitPalExtremalCoeff, ite_eq_right (by omega), ite_eq_left ⟨h2, hdvd⟩,
    Nat.add_sub_cancel, Nat.mul_div_cancel _ hm_pos, Nat.add_sub_cancel]

private lemma dixitPalExtremalCoeff_eq_zero_of_not_mem {τ : ℂ} {A B : ℝ} {n : ℕ} (hn : 2 ≤ n)
    {j : ℕ} (hj1 : j ≠ 1) (hj : j ∉ Set.range fun k : ℕ ↦ (k + 1) * (n - 1) + 1) :
    dixitPalExtremalCoeff τ A B n j = 0 := by
  rw [dixitPalExtremalCoeff, ite_eq_right hj1, ite_eq_right]
  rintro ⟨hj2, q, hq⟩
  have hq0 : q ≠ 0 := by rintro rfl; omega
  refine hj ⟨q - 1, ?_⟩
  dsimp only
  rw [show (q - 1 + 1) * (n - 1) = j - 1 by
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hq0), mul_comm, ← hq]]
  omega

private lemma norm_dixitPalExtremal_term_le (B : ℝ) {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (k : ℕ) :
    ‖(-B : ℂ) ^ k / (((k + 1) * (n - 1) + 1 : ℕ) : ℂ)‖ * ρ ^ ((k + 1) * (n - 1) + 1) ≤
      (|B| * ρ) ^ k := by
  have hm : 1 ≤ n - 1 := by omega
  have hidx_ge : (1 : ℝ) ≤ (((k + 1) * (n - 1) + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ (k + 1) * (n - 1) + 1)
  have hpow_le : ρ ^ ((k + 1) * (n - 1) + 1) ≤ ρ ^ k :=
    pow_le_pow_of_le_one hρ0 hρ1 (by nlinarith)
  rw [norm_div, norm_pow, norm_neg, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs]
  calc (|B| ^ k / (((k + 1) * (n - 1) + 1 : ℕ) : ℝ)) * ρ ^ ((k + 1) * (n - 1) + 1)
      ≤ |B| ^ k * ρ ^ k :=
        mul_le_mul (div_le_self (pow_nonneg (abs_nonneg B) k) hidx_ge) hpow_le
          (pow_nonneg hρ0 _) (pow_nonneg (abs_nonneg B) k)
    _ = (|B| * ρ) ^ k := (mul_pow _ _ _).symm

private lemma hasSum_insert_one_dixitPalExtremalIdx {n : ℕ} (hn : 2 ≤ n) (f : ℕ → ℂ)
    (a₀ s : ℂ) (h1 : f 1 = a₀)
    (hother : ∀ j, j ≠ 1 → (j ∉ Set.range fun k : ℕ ↦ (k + 1) * (n - 1) + 1) → f j = 0)
    (hidx : HasSum (fun k : ℕ ↦ f ((k + 1) * (n - 1) + 1)) s) :
    HasSum f (a₀ + s) := by
  have hm : 1 ≤ n - 1 := by omega
  have hs1 : HasSum (fun j : ℕ ↦ if j = 1 then a₀ else 0) a₀ :=
    hasSum_single 1 fun j hj ↦ ite_eq_right hj
  have hs2 : HasSum (fun j : ℕ ↦ if j = 1 then 0 else f j) s := by
    rw [← (dixitPalExtremalIdx_inj hm).hasSum_iff (f := fun j : ℕ ↦ if j = 1 then 0 else f j)]
    · refine hidx.congr_fun fun k ↦ ?_
      dsimp only [Function.comp_def]
      exact ite_eq_right fun hk ↦ one_not_mem_range_dixitPalExtremalIdx hm ⟨k, hk⟩
    · intro j hj
      by_cases hj1 : j = 1
      · simp [hj1]
      · rw [ite_eq_right hj1, hother j hj1 hj]
  refine (hs1.add hs2).congr_fun fun j ↦ ?_
  by_cases hj1 : j = 1
  · subst hj1; simp [h1]
  · simp [hj1]

private lemma hasFPowerSeriesOnBall_dixitPalExtremal (τ : ℂ) (A B : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    let R₀ : ℝ≥0 := (max ‖B‖₊ 1)⁻¹
    HasFPowerSeriesOnBall (dixitPalExtremal τ A B n)
      (FormalMultilinearSeries.ofScalars ℂ (dixitPalExtremalCoeff τ A B n)) 0 (R₀ : ℝ≥0∞) := by
  intro R₀
  let c := dixitPalExtremalCoeff τ A B n
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hmax_ge : (1 : ℝ≥0) ≤ max ‖B‖₊ 1 := le_max_right _ _
  have hR₀_pos : 0 < R₀ := inv_pos.mpr (zero_lt_one.trans_le hmax_ge)
  have hR₀_le : R₀ ≤ 1 := inv_le_one_of_one_le₀ hmax_ge
  have hB_R₀ : |B| * (R₀ : ℝ) ≤ 1 := by
    have hmax_pos : (0 : ℝ) < max |B| 1 := by positivity
    have hR₀_eq : (R₀ : ℝ) = (max |B| 1)⁻¹ := by simp [R₀, Real.norm_eq_abs]
    rw [hR₀_eq, mul_inv_le_iff₀ hmax_pos, one_mul]; exact le_max_left _ _
  have hrad : (R₀ : ℝ≥0∞) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hρ_lt : ρ < R₀ := ENNReal.coe_lt_coe.mp hρ
    have hρ_le1 : (ρ : ℝ) ≤ 1 := hρ_lt.le.trans hR₀_le
    have hρB_le : |B| * (ρ : ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hρ_lt.le) (abs_nonneg B)).trans hB_R₀
    refine FormalMultilinearSeries.le_radius_of_bound _ (max 1 (|A - B| * ‖τ‖)) fun j ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    rcases eq_or_ne j 1 with rfl | hj1
    · simp only [c, dixitPalExtremalCoeff, ↓reduceIte, norm_one, pow_one, one_mul]
      exact hρ_le1.trans (le_max_left _ _)
    · by_cases hj : j ∈ Set.range fun k : ℕ ↦ (k + 1) * (n - 1) + 1
      · obtain ⟨k, rfl⟩ := hj
        dsimp only [c]; rw [dixitPalExtremalCoeff_idx τ A B hn k, norm_mul, mul_assoc]
        rw [show ‖((A - B : ℝ) : ℂ) * τ‖ = |A - B| * ‖τ‖ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]]
        calc |A - B| * ‖τ‖ * (‖(-B : ℂ) ^ k / (((k + 1) * (n - 1) + 1 : ℕ) : ℂ)‖ *
                (ρ : ℝ) ^ ((k + 1) * (n - 1) + 1))
            ≤ |A - B| * ‖τ‖ * (|B| * (ρ : ℝ)) ^ k :=
              mul_le_mul_of_nonneg_left
                (norm_dixitPalExtremal_term_le B hn (NNReal.coe_nonneg _) hρ_le1 k)
                (mul_nonneg (abs_nonneg _) (norm_nonneg _))
          _ ≤ |A - B| * ‖τ‖ * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hρB_le) (by positivity)
          _ ≤ max 1 (|A - B| * ‖τ‖) := by rw [mul_one]; exact le_max_right _ _
      · dsimp only [c]; rw [dixitPalExtremalCoeff_eq_zero_of_not_mem hn hj1 hj, norm_zero, zero_mul]
        exact zero_le_one.trans (le_max_left _ _)
  refine ⟨hrad, ENNReal.coe_pos.mpr hR₀_pos, fun {z} hz ↦ ?_⟩
  rw [zero_add]
  have hz_lt : ‖z‖ < (R₀ : ℝ) := by simpa [Metric.mem_eball] using hz
  have hz1 : ‖z‖ < 1 := hz_lt.trans_le hR₀_le
  have hBz : |B| * ‖z‖ < 1 := by
    rcases eq_or_ne B 0 with rfl | hB0
    · simp
    · exact (mul_lt_mul_of_pos_left hz_lt (abs_pos.mpr hB0)).trans_le hB_R₀
  have hsum_tail : Summable (fun k : ℕ ↦
      ((-B : ℂ) ^ k / (((k + 1) * (n - 1) + 1 : ℕ) : ℂ)) * z ^ ((k + 1) * (n - 1) + 1)) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (by positivity) hBz) fun k ↦ ?_
    rw [norm_mul, norm_pow]
    exact norm_dixitPalExtremal_term_le B hn (norm_nonneg z) hz1.le k
  have hs := hasSum_insert_one_dixitPalExtremalIdx hn (fun j ↦ c j * z ^ j) z _
    (by simp [c, dixitPalExtremalCoeff])
    (fun j hj1 hj ↦ by
      dsimp only [c]; rw [dixitPalExtremalCoeff_eq_zero_of_not_mem hn hj1 hj, zero_mul])
    ((hsum_tail.hasSum.mul_left (((A - B : ℝ) : ℂ) * τ)).congr_fun fun k ↦ by
      dsimp only [c]; rw [dixitPalExtremalCoeff_idx τ A B hn k]; ring)
  exact hs.congr_fun fun j ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- Exact `n`-th Taylor coefficient at `0` of `Complex.dixitPalExtremal τ A B n` for `2 ≤ n`. -/
theorem taylorCoeffZero_dixitPalExtremal (τ : ℂ) (A B : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    taylorCoeffZero (dixitPalExtremal τ A B n) n = ((A - B : ℝ) : ℂ) * τ / (n : ℂ) := by
  have hfps := hasFPowerSeriesOnBall_dixitPalExtremal τ A B hn
  have hit := hfps.iteratedDeriv_eq_tsum_descFactorial_mul_pow (y := 0) (by simp) n
  rw [tsum_eq_single n] at hit
  · rw [taylorCoeffZero_def, hit, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
      dixitPalExtremalCoeff_self τ A B hn]
  · intro k hk
    rcases hk.lt_or_gt with hlt | hgt
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hgt)]

/-- Exact modulus of the `n`-th Taylor coefficient of `Complex.dixitPalExtremal τ A B n` when
`B ≤ A` and `2 ≤ n`, witnessing sharpness of Clunie's bound. -/
theorem norm_taylorCoeffZero_dixitPalExtremal (τ : ℂ) {A B : ℝ} (hBA : B ≤ A) {n : ℕ}
    (hn : 2 ≤ n) :
    ‖taylorCoeffZero (dixitPalExtremal τ A B n) n‖ = (A - B) * ‖τ‖ / (n : ℝ) := by
  rw [taylorCoeffZero_dixitPalExtremal τ A B hn, norm_div, norm_mul, Complex.norm_real,
    Complex.norm_natCast, Real.norm_of_nonneg (sub_nonneg.mpr hBA)]

/-- The extremal map `Complex.dixitPalExtremal τ A B n` belongs to `Complex.IsDixitPalClass τ A B`
whenever `τ ≠ 0`, `-1 ≤ B < A ≤ 1`, and `2 ≤ n`. -/
theorem isDixitPalClass_dixitPalExtremal {τ : ℂ} {A B : ℝ} (hτ : τ ≠ 0) (hB : -1 ≤ B)
    (hBA : B < A) (hA : A ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    IsDixitPalClass τ A B (dixitPalExtremal τ A B n) := by
  let m : ℕ := n - 1
  have hB_abs : |B| ≤ 1 := abs_le.mpr ⟨hB, hBA.le.trans hA⟩
  have hR₀_one : ((max ‖B‖₊ 1)⁻¹ : ℝ≥0) = 1 := by
    have hnn : ‖B‖₊ ≤ (1 : ℝ≥0) := by exact_mod_cast hB_abs
    rw [max_eq_right hnn, inv_one]
  have hfps := hasFPowerSeriesOnBall_dixitPalExtremal τ A B hn
  dsimp only at hfps
  rw [hR₀_one, ENNReal.coe_one] at hfps
  have hf_diff : DifferentiableOn ℂ (dixitPalExtremal τ A B n) (Metric.ball 0 1) := by
    rw [← eball_zero_one_eq_ball]; exact hfps.analyticOnNhd.differentiableOn
  have hBz_lt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖-(B : ℂ) * z ^ m‖ < 1 := fun z hz ↦ by
    rw [norm_mul, norm_neg, Complex.norm_real, norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) m) hB_abs).trans_lt
      (pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by omega))
  have hderiv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (dixitPalExtremal τ A B n) z =
        1 + ((A - B : ℝ) : ℂ) * τ * z ^ m / (1 + (B : ℂ) * z ^ m) := fun z hz ↦ by
    have hz_eb : ‖z‖ₑ < (1 : ℝ≥0∞) := by
      rw [← eball_zero_one_eq_ball, Metric.mem_eball, edist_zero_right] at hz; exact hz
    have hit := hfps.iteratedDeriv_eq_tsum_descFactorial_mul_pow hz_eb 1
    rw [iteratedDeriv_one] at hit
    have hgeom : HasSum (fun k : ℕ ↦ ((A - B : ℝ) : ℂ) * τ * z ^ m * (-(B : ℂ) * z ^ m) ^ k)
        (((A - B : ℝ) : ℂ) * τ * z ^ m / (1 + (B : ℂ) * z ^ m)) := by
      have hs := (hasSum_geometric_of_norm_lt_one (hBz_lt z hz)).mul_left
        (((A - B : ℝ) : ℂ) * τ * z ^ m)
      simpa [div_eq_mul_inv, sub_neg_eq_add] using hs
    let term : ℕ → ℂ := fun j ↦
      (j.descFactorial 1 : ℂ) * dixitPalExtremalCoeff τ A B n j * z ^ (j - 1)
    have htot := hasSum_insert_one_dixitPalExtremalIdx hn term 1 _
      (by simp [term, dixitPalExtremalCoeff])
      (fun j hj1 hj ↦ by
        dsimp only [term]
        rw [dixitPalExtremalCoeff_eq_zero_of_not_mem hn hj1 hj, mul_zero, zero_mul])
      (hgeom.congr_fun fun k ↦ by
        have hidx_ne : (((k + 1) * (n - 1) + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hpow : z ^ ((k + 1) * (n - 1) + 1 - 1) = z ^ m * (z ^ m) ^ k := by
          dsimp only [m]
          rw [Nat.add_sub_cancel, show (k + 1) * (n - 1) = (n - 1) + (n - 1) * k by ring,
            pow_add, pow_mul]
        dsimp only [term]
        rw [Nat.descFactorial_one, dixitPalExtremalCoeff_idx τ A B hn k, hpow, mul_pow]
        field_simp [hidx_ne])
    exact hit.trans htot.tsum_eq
  have hf_deriv0 : deriv (dixitPalExtremal τ A B n) 0 = 1 := by
    rw [hderiv 0 (mem_ball_self one_pos), zero_pow (by omega)]; simp
  refine ⟨isNormalizedAnalytic_iff.mpr ⟨hf_diff, dixitPalExtremal_zero τ A B n, hf_deriv0⟩,
    hτ, hB, hBA, hA, fun z hz ↦ ?_⟩
  have hD_ne : (1 : ℂ) + (B : ℂ) * z ^ m ≠ 0 := by
    simpa [sub_neg_eq_add] using (isUnit_one_sub_of_norm_lt_one (hBz_lt z hz)).ne_zero
  rw [hderiv z hz]
  have hnum : 1 + ((A - B : ℝ) : ℂ) * τ * z ^ m / (1 + (B : ℂ) * z ^ m) - 1 =
      (((A - B : ℝ) : ℂ) * τ / (1 + (B : ℂ) * z ^ m)) * z ^ m := by ring
  have hden : ((A - B : ℝ) : ℂ) * τ -
      (B : ℂ) * ((((A - B : ℝ) : ℂ) * τ / (1 + (B : ℂ) * z ^ m)) * z ^ m) =
      ((A - B : ℝ) : ℂ) * τ / (1 + (B : ℂ) * z ^ m) := by
    field_simp [hD_ne]; ring
  rw [hnum, hden, norm_mul, norm_pow]
  have hpos : 0 < ‖((A - B : ℝ) : ℂ) * τ / (1 + (B : ℂ) * z ^ m)‖ := by
    rw [norm_div, norm_mul]
    refine div_pos (mul_pos ?_ (norm_pos_iff.mpr hτ)) (norm_pos_iff.mpr hD_ne)
    rw [Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hBA).le]
    exact sub_pos.mpr hBA
  simpa using mul_lt_mul_of_pos_left
    (pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by omega)) hpos

/-- Sharpness witness for Clunie's coefficient bound in `Complex.IsDixitPalClass`: for any
`τ ≠ 0`, `-1 ≤ B < A ≤ 1`, and `2 ≤ n`, there exists `f ∈ IsDixitPalClass τ A B` attaining
`‖taylorCoeffZero f n‖ = (A - B) * ‖τ‖ / (n : ℝ)`. -/
theorem exists_isDixitPalClass_norm_taylorCoeffZero_eq {τ : ℂ} {A B : ℝ} (hτ : τ ≠ 0)
    (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    ∃ f : ℂ → ℂ, IsDixitPalClass τ A B f ∧
      ‖taylorCoeffZero f n‖ = (A - B) * ‖τ‖ / (n : ℝ) :=
  ⟨dixitPalExtremal τ A B n, isDixitPalClass_dixitPalExtremal hτ hB hBA hA hn,
    norm_taylorCoeffZero_dixitPalExtremal τ hBA.le hn⟩

end Extremal

end Complex
