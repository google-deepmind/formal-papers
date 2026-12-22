module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential Cauchy Functional Equations

Theory of the complex-valued **exponential Cauchy functional equation** on `ℝ`,
$$\varphi(s + t) = \varphi(s)\,\varphi(t) \qquad (s, t \in \mathbb{R}),$$
together with neighborhood extension from a symmetric interval `[-ε, ε]`, differentiability
bootstrapping via integral averaging, and complete classification of continuous and unit-bounded
continuous solutions. In particular, every continuous unit-bounded solution with $\varphi(0) = 1$
has the form $\varphi(t) = \exp(i b t)$ for a real constant $b$.

## Main declarations

- `Complex.IsExponentialCauchy`, `Complex.isExponentialCauchy_def`,
  `Complex.isExponentialCauchy_iff`, `Complex.isExponentialCauchy_congr`:
  predicate and characterization for the complex exponential Cauchy functional equation on `ℝ`.
- `Complex.IsExponentialCauchy.apply_zero_eq_zero_or_one`,
  `Complex.IsExponentialCauchy.eq_zero_of_apply_zero_eq_zero`,
  `Complex.IsExponentialCauchy.ne_zero_of_apply_zero_eq_one`,
  `Complex.IsExponentialCauchy.apply_neg_eq_inv`,
  `Complex.IsExponentialCauchy.apply_nat_mul_add`,
  `Complex.isExponentialCauchy_of_local_Icc`:
  elementary algebraic properties and extension from `[-ε, ε] × ℝ` to `ℝ × ℝ`.
- `Complex.isExponentialCauchy_const_zero`, `Complex.isExponentialCauchy_const_one`,
  `Complex.isExponentialCauchy_exp_mul`, `Complex.not_isExponentialCauchy_id`,
  `Complex.not_isExponentialCauchy_const_two`,
  `Complex.exists_isExponentialCauchy_continuous_not_unit_bounded`:
  positive, negative, and unit-boundedness sharpness witnesses.
- `Complex.IsExponentialCauchy.differentiable_of_continuous`,
  `Complex.IsExponentialCauchy.deriv_eq_deriv_zero_mul`,
  `Complex.IsExponentialCauchy.exists_eq_exp_of_continuous`,
  `Complex.IsExponentialCauchy.eq_zero_or_exists_eq_exp_of_continuous`,
  `Complex.IsExponentialCauchy.exists_eq_exp_real_mul_I_of_continuous`:
  differentiability via integral averaging and classification of continuous and unit-bounded
  solutions.

## References

* Kazuki Okamura, *Non-existence of measurable solutions of certain functional equations via
  probabilistic approaches*, arXiv:2105.09804 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Complex

section Basic

/-- A function `φ : ℝ → ℂ` satisfies the **exponential Cauchy functional equation** if
`φ (s + t) = φ s * φ t` for all `s, t : ℝ`. -/
def IsExponentialCauchy (φ : ℝ → ℂ) : Prop :=
  ∀ s t : ℝ, φ (s + t) = φ s * φ t

/-- Definitional equality for `Complex.IsExponentialCauchy`. -/
theorem isExponentialCauchy_def (φ : ℝ → ℂ) :
    IsExponentialCauchy φ = ∀ s t : ℝ, φ (s + t) = φ s * φ t :=
  rfl

/-- Characterization of `Complex.IsExponentialCauchy` by the functional equation. -/
@[simp, grind =]
theorem isExponentialCauchy_iff (φ : ℝ → ℂ) :
    IsExponentialCauchy φ ↔ ∀ s t : ℝ, φ (s + t) = φ s * φ t :=
  Iff.rfl

/-- Congruence for `Complex.IsExponentialCauchy` under pointwise equality. -/
theorem isExponentialCauchy_congr {φ₁ φ₂ : ℝ → ℂ} (h : ∀ t, φ₁ t = φ₂ t) :
    IsExponentialCauchy φ₁ ↔ IsExponentialCauchy φ₂ := by
  simp only [isExponentialCauchy_iff, h]

/-- Every solution of the exponential Cauchy equation satisfies `φ 0 = 0` or `φ 0 = 1`. -/
theorem IsExponentialCauchy.apply_zero_eq_zero_or_one {φ : ℝ → ℂ}
    (hφ : IsExponentialCauchy φ) : φ 0 = 0 ∨ φ 0 = 1 := by
  have h := hφ 0 0
  rw [add_zero] at h
  have hfac : φ 0 * (φ 0 - 1) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- If a solution of the exponential Cauchy equation vanishes at `0`, it vanishes identically. -/
theorem IsExponentialCauchy.eq_zero_of_apply_zero_eq_zero {φ : ℝ → ℂ}
    (hφ : IsExponentialCauchy φ) (h0 : φ 0 = 0) (t : ℝ) : φ t = 0 := by
  have h := hφ t 0
  simpa only [add_zero, h0, mul_zero] using h

/-- If a solution of the exponential Cauchy equation satisfies `φ 0 = 1`, it never vanishes. -/
theorem IsExponentialCauchy.ne_zero_of_apply_zero_eq_one {φ : ℝ → ℂ}
    (hφ : IsExponentialCauchy φ) (h0 : φ 0 = 1) (t : ℝ) : φ t ≠ 0 := by
  intro ht
  have h := hφ t (-t)
  rw [add_neg_cancel, h0, ht, zero_mul] at h
  exact one_ne_zero h

/-- If a solution of the exponential Cauchy equation satisfies `φ 0 = 1`, then
`φ (-t) = (φ t)⁻¹` for all `t : ℝ`. -/
theorem IsExponentialCauchy.apply_neg_eq_inv {φ : ℝ → ℂ}
    (hφ : IsExponentialCauchy φ) (h0 : φ 0 = 1) (t : ℝ) : φ (-t) = (φ t)⁻¹ := by
  have h := hφ t (-t)
  rw [add_neg_cancel, h0] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- Natural-number multiple identity for a solution of the exponential Cauchy equation:
`φ (k * s + t) = φ s ^ k * φ t` for every `k ≥ 1`. -/
theorem IsExponentialCauchy.apply_nat_mul_add {φ : ℝ → ℂ}
    (hφ : IsExponentialCauchy φ) {k : ℕ} (hk : 1 ≤ k) (s t : ℝ) :
    φ (k * s + t) = φ s ^ k * φ t := by
  induction k, hk using Nat.le_induction with
  | base => simp [hφ s t]
  | succ m hm ih =>
    have hstep : (↑(m + 1) : ℝ) * s + t = s + (↑m * s + t) := by
      push_cast
      ring
    rw [hstep, hφ s (↑m * s + t), ih, pow_succ', mul_assoc]

/-- Local-to-global extension: if `φ` satisfies `φ (s + t) = φ s * φ t` for all
`s ∈ [-ε, ε]` with `ε > 0` and all `t : ℝ`, then `φ` satisfies the exponential Cauchy
equation on all of `ℝ`. -/
theorem isExponentialCauchy_of_local_Icc {φ : ℝ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hloc : ∀ s ∈ Set.Icc (-ε) ε, ∀ t : ℝ, φ (s + t) = φ s * φ t) :
    IsExponentialCauchy φ := by
  have hpow : ∀ {k : ℕ}, 1 ≤ k → ∀ {u : ℝ}, u ∈ Set.Icc (-ε) ε → ∀ t : ℝ,
      φ (k * u + t) = φ u ^ k * φ t := by
    intro k hk u hu t
    induction k, hk using Nat.le_induction with
    | base => simp [hloc u hu t]
    | succ m hm ih =>
      have hstep : (↑(m + 1) : ℝ) * u + t = u + (↑m * u + t) := by
        push_cast
        ring
      rw [hstep, hloc u hu (↑m * u + t), ih, pow_succ', mul_assoc]
  intro s t
  obtain ⟨m, hm⟩ := exists_nat_gt (|s| / ε)
  let n : ℕ := m + 2
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_gt : |s| / ε < n := hm.trans (by exact_mod_cast Nat.lt_add_of_pos_right (by norm_num))
  have hdiv : |s| / n ≤ ε := by
    rw [div_le_iff₀ hn_pos]
    rw [div_lt_iff₀ hε] at hn_gt
    nlinarith [abs_nonneg s]
  let u : ℝ := s / n
  have hu : u ∈ Set.Icc (-ε) ε := by
    rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hn_pos]
    exact hdiv
  have hnu : (n : ℝ) * u = s := by
    dsimp [u]
    exact mul_div_cancel₀ s hn_pos.ne'
  have hsub : 1 ≤ n - 1 := by omega
  have hsplit : ((↑(n - 1) : ℝ) * u + u) = s := by
    have : (↑(n - 1) : ℝ) + 1 = n := by
      have : 1 ≤ n := by omega
      exact_mod_cast Nat.sub_add_cancel this
    calc
      ((↑(n - 1) : ℝ) * u + u) = ((↑(n - 1) : ℝ) + 1) * u := by ring
      _ = (n : ℝ) * u := by rw [this]
      _ = s := hnu
  have hs_pow : φ s = φ u ^ n := by
    have h1 := hpow hsub hu u
    rw [hsplit] at h1
    rw [h1, ← pow_succ]
    congr 1
  calc
    φ (s + t) = φ ((n : ℝ) * u + t) := by rw [hnu]
    _ = φ u ^ n * φ t := hpow (by omega) hu t
    _ = φ s * φ t := by rw [← hs_pow]

end Basic

section Witnesses

/-- The zero function satisfies `Complex.IsExponentialCauchy`. -/
theorem isExponentialCauchy_const_zero : IsExponentialCauchy (fun _ ↦ (0 : ℂ)) :=
  fun _ _ ↦ by ring

/-- The constant function `1` satisfies `Complex.IsExponentialCauchy`. -/
theorem isExponentialCauchy_const_one : IsExponentialCauchy (fun _ ↦ (1 : ℂ)) :=
  fun _ _ ↦ by ring

/-- Every complex exponential `t ↦ Complex.exp (c * t)` satisfies
`Complex.IsExponentialCauchy`. -/
theorem isExponentialCauchy_exp_mul (c : ℂ) :
    IsExponentialCauchy (fun t : ℝ ↦ Complex.exp (c * t)) := by
  intro s t
  rw [← Complex.exp_add]
  push_cast
  ring_nf

/-- The real coercion `t ↦ (t : ℂ)` does not satisfy `Complex.IsExponentialCauchy`. -/
theorem not_isExponentialCauchy_id : ¬ IsExponentialCauchy (fun t : ℝ ↦ (t : ℂ)) := by
  intro h
  have h01 := h 0 1
  norm_num at h01

/-- The constant function `2` does not satisfy `Complex.IsExponentialCauchy`. -/
theorem not_isExponentialCauchy_const_two : ¬ IsExponentialCauchy (fun _ ↦ (2 : ℂ)) := by
  intro h
  have h00 := h 0 0
  norm_num at h00

end Witnesses

section Classification

/-- If `φ` is continuous and `φ 0 = 1`, there exists `a > 0` such that
`∫ y in (0 : ℝ)..a, φ y ≠ 0`. -/
private theorem exists_pos_intervalIntegral_ne_zero {φ : ℝ → ℂ}
    (hcont : Continuous φ) (h0 : φ 0 = 1) :
    ∃ a > 0, ∫ y in (0 : ℝ)..a, φ y ≠ 0 := by
  have hre_cont : Continuous (fun y : ℝ ↦ (φ y).re) := Complex.continuous_re.comp hcont
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hre_cont.continuousAt (1 / 2) (by norm_num)
  refine ⟨δ / 2, by linarith, fun hint ↦ ?_⟩
  have h_le : ∀ y ∈ Set.Icc (0 : ℝ) (δ / 2), (1 / 2 : ℝ) ≤ (φ y).re := by
    intro y hy
    have hdist : dist y 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hy.1]
      linarith [hy.2]
    have hre := hδ hdist
    rw [Real.dist_eq, h0, Complex.one_re, abs_lt] at hre
    linarith [hre.1]
  have hint_const : ∫ _ in (0 : ℝ)..(δ / 2), (1 / 2 : ℝ) = δ / 4 := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have hint_re : ∫ y in (0 : ℝ)..(δ / 2), (φ y).re = (∫ y in (0 : ℝ)..(δ / 2), φ y).re := by
    have hcomp := Complex.reCLM.intervalIntegral_comp_comm
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 (δ / 2))
    simpa only [Complex.reCLM_apply] using hcomp
  have hint_le : ∫ _ in (0 : ℝ)..(δ / 2), (1 / 2 : ℝ) ≤ ∫ y in (0 : ℝ)..(δ / 2), (φ y).re :=
    intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith)
      intervalIntegrable_const (hre_cont.intervalIntegrable _ _) h_le
  rw [hint_const, hint_re, hint, Complex.zero_re] at hint_le
  linarith

/-- Every continuous solution `φ` of `IsExponentialCauchy` with `φ 0 = 1` is differentiable on
`ℝ`. -/
theorem IsExponentialCauchy.differentiable_of_continuous {φ : ℝ → ℂ}
    (hφ : IsExponentialCauchy φ) (hcont : Continuous φ) (h0 : φ 0 = 1) :
    Differentiable ℝ φ := by
  obtain ⟨a, _, hI_ne⟩ := exists_pos_intervalIntegral_ne_zero hcont h0
  set I : ℂ := ∫ y in (0 : ℝ)..a, φ y
  set G : ℝ → ℂ := fun t ↦ ∫ u in (0 : ℝ)..t, φ u
  have hφ_eq : φ = fun t ↦ I⁻¹ * (G (t + a) - G t) := by
    ext t
    have h_lhs : ∫ y in (0 : ℝ)..a, φ (t + y) = φ t * I := by
      have hfun : (fun y : ℝ ↦ φ (t + y)) = fun y ↦ φ t * φ y := funext (hφ t)
      rw [hfun, intervalIntegral.integral_const_mul]
    have h_shift : ∫ y in (0 : ℝ)..a, φ (t + y) = ∫ u in t..(t + a), φ u := by
      simpa only [add_zero] using intervalIntegral.integral_comp_add_left φ t (a := 0) (b := a)
    have h_split : (∫ u in (0 : ℝ)..t, φ u) + ∫ u in t..(t + a), φ u =
        ∫ u in (0 : ℝ)..(t + a), φ u :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
    have hid : φ t * I = G (t + a) - G t := by
      dsimp only [G]
      rw [← h_lhs, h_shift, ← h_split]
      ring
    calc
      φ t = I⁻¹ * (φ t * I) := by field_simp [hI_ne]
      _ = I⁻¹ * (G (t + a) - G t) := by rw [hid]
  have hG_hasDeriv : ∀ s, HasDerivAt G (φ s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 s)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hG_diff : Differentiable ℝ G := fun s ↦ (hG_hasDeriv s).differentiableAt
  rw [hφ_eq]
  exact ((hG_diff.comp (differentiable_id.add_const a)).sub hG_diff).const_mul I⁻¹

/-- Any continuous solution `φ` of `IsExponentialCauchy` with `φ 0 = 1` satisfies the linear
ODE `deriv φ t = deriv φ 0 * φ t` for all `t : ℝ`. -/
theorem IsExponentialCauchy.deriv_eq_deriv_zero_mul {φ : ℝ → ℂ}
    (hφ : IsExponentialCauchy φ) (hcont : Continuous φ) (h0 : φ 0 = 1) (t : ℝ) :
    deriv φ t = deriv φ 0 * φ t := by
  have hdiff := hφ.differentiable_of_continuous hcont h0
  have hL : HasDerivAt (fun s : ℝ ↦ φ (t + s)) (deriv φ t) 0 := by
    have hc := (hdiff t).hasDerivAt.scomp_of_eq (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) t).add (hasDerivAt_id (0 : ℝ))) (add_zero t).symm
    simpa only [Function.comp_def, Pi.add_apply, id_eq, zero_add, one_smul] using hc
  have hR : HasDerivAt (fun s : ℝ ↦ φ t * φ s) (φ t * deriv φ 0) 0 :=
    (hdiff 0).hasDerivAt.const_mul (φ t)
  have hfun : (fun s : ℝ ↦ φ (t + s)) = fun s ↦ φ t * φ s := funext (hφ t)
  rw [hfun] at hL
  rw [hL.unique hR, mul_comm]

/-- Classification of normalized continuous solutions of the exponential Cauchy equation: every
continuous solution with `φ 0 = 1` has the form `φ t = Complex.exp (c * t)` for some
`c : ℂ`. -/
theorem IsExponentialCauchy.exists_eq_exp_of_continuous {φ : ℝ → ℂ}
    (hφ : IsExponentialCauchy φ) (hcont : Continuous φ) (h0 : φ 0 = 1) :
    ∃ c : ℂ, ∀ t : ℝ, φ t = Complex.exp (c * t) := by
  have hdiff := hφ.differentiable_of_continuous hcont h0
  let c : ℂ := deriv φ 0
  refine ⟨c, fun t ↦ ?_⟩
  let ψ : ℝ → ℂ := fun s ↦ Complex.exp (-c * s) * φ s
  have hψ : ∀ s : ℝ, HasDerivAt ψ 0 s := by
    intro s
    have hE : HasDerivAt (fun u : ℝ ↦ Complex.exp (-c * (u : ℂ)))
        (Complex.exp (-c * s) * (-c)) s := by
      have hc : HasDerivAt (fun u : ℝ ↦ -c * (u : ℂ)) (-c * 1) s :=
        Complex.ofRealCLM.hasDerivAt.const_mul (-c)
      simpa only [mul_one] using hc.cexp
    have hD : HasDerivAt φ (c * φ s) s := by
      rw [← hφ.deriv_eq_deriv_zero_mul hcont h0 s]
      exact (hdiff s).hasDerivAt
    convert hE.mul hD using 1
    ring
  have hψ_const : ψ t = ψ 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hψ s).differentiableAt) (fun s ↦ (hψ s).deriv) t 0
  have hval : Complex.exp (-c * t) * φ t = 1 := by
    simpa [ψ, h0] using hψ_const
  calc
    φ t = Complex.exp (c * t) * (Complex.exp (-c * t) * φ t) := by
      rw [← mul_assoc, ← Complex.exp_add]
      have hzero : c * t + -c * t = 0 := by ring
      rw [hzero, Complex.exp_zero, one_mul]
    _ = Complex.exp (c * t) := by rw [hval, mul_one]

/-- Every continuous solution of the exponential Cauchy equation on `ℝ` is either identically
zero or of the form `t ↦ Complex.exp (c * t)` for some `c : ℂ`. -/
theorem IsExponentialCauchy.eq_zero_or_exists_eq_exp_of_continuous {φ : ℝ → ℂ}
    (hφ : IsExponentialCauchy φ) (hcont : Continuous φ) :
    (∀ t : ℝ, φ t = 0) ∨ ∃ c : ℂ, ∀ t : ℝ, φ t = Complex.exp (c * t) := by
  rcases hφ.apply_zero_eq_zero_or_one with h0 | h1
  · exact Or.inl (hφ.eq_zero_of_apply_zero_eq_zero h0)
  · exact Or.inr (hφ.exists_eq_exp_of_continuous hcont h1)

/-- Every continuous unit-bounded solution `φ : ℝ → ℂ` of `IsExponentialCauchy` with
`φ 0 = 1` has the form `φ t = Complex.exp (b * t * Complex.I)` for some real constant
`b : ℝ`. -/
theorem IsExponentialCauchy.exists_eq_exp_real_mul_I_of_continuous {φ : ℝ → ℂ}
    (hφ : IsExponentialCauchy φ) (hcont : Continuous φ) (h0 : φ 0 = 1)
    (hbdd : ∀ t : ℝ, ‖φ t‖ ≤ 1) :
    ∃ b : ℝ, ∀ t : ℝ, φ t = Complex.exp (b * t * Complex.I) := by
  obtain ⟨c, hc⟩ := hφ.exists_eq_exp_of_continuous hcont h0
  have hpos : Real.exp c.re ≤ 1 := by
    have h1 := hbdd 1
    simpa [hc 1, Complex.norm_exp] using h1
  have hneg : Real.exp (-c.re) ≤ 1 := by
    have h1 := hbdd (-1)
    simpa [hc (-1), Complex.norm_exp] using h1
  have hre0 : c.re = 0 := by
    have hle : c.re ≤ 0 := Real.exp_le_one_iff.mp hpos
    have hge : 0 ≤ c.re := by linarith [Real.exp_le_one_iff.mp hneg]
    linarith
  refine ⟨c.im, fun t ↦ ?_⟩
  rw [hc t]
  congr 1
  apply Complex.ext <;> simp [hre0]

/-- Sharpness witness: the continuous solution `t ↦ Complex.exp (t : ℂ)` satisfies
`IsExponentialCauchy` and `φ 0 = 1`, yet violates unit boundedness and has no representation
`t ↦ Complex.exp (b * t * Complex.I)` with `b : ℝ`. -/
theorem exists_isExponentialCauchy_continuous_not_unit_bounded :
    ∃ φ : ℝ → ℂ, IsExponentialCauchy φ ∧ Continuous φ ∧ φ 0 = 1 ∧
      ¬ (∃ b : ℝ, ∀ t : ℝ, φ t = Complex.exp (b * t * Complex.I)) := by
  refine ⟨fun t : ℝ ↦ Complex.exp t, fun s t ↦ ?_, by fun_prop, by simp, ?_⟩
  · rw [← Complex.exp_add]
    push_cast
    rfl
  · rintro ⟨b, hb⟩
    have h1 := congrArg norm (hb 1)
    dsimp only at h1
    have hnorm_rhs : ‖Complex.exp ((b : ℂ) * (1 : ℝ) * Complex.I)‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    have hnorm_lhs : ‖Complex.exp ((1 : ℝ) : ℂ)‖ = Real.exp 1 := by
      rw [Complex.ofReal_one, Complex.norm_exp]
      simp
    rw [hnorm_lhs, hnorm_rhs] at h1
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

end Classification

end Complex
