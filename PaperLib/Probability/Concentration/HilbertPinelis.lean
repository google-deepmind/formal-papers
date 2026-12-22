module

public import PaperLib.Probability.Concentration.Bennett
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Pinelis Hyperbolic-Cosine, Hoeffding, and Bennett Inequalities in Hilbert Spaces

This module develops smooth regularized hyperbolic-cosine (`Real.cosh`) norm inequalities on real
inner product spaces together with Pinelis's exponential-moment, Hoeffding, and Bennett
concentration inequalities (including the Smale–Zhou confidence form) for sums and empirical
averages of mutually independent bounded random vectors in separable real Hilbert spaces:

1. **Pointwise & single-step `cosh` norm bounds**: using `r_ε(t) = √(‖x + t • v‖ ^ 2 + ε ^ 2)`
   and `γ_ε''(t) ≤ h ^ 2 * ‖v‖ ^ 2 * γ_ε(t)` for `γ_ε(t) = cosh (h * r_ε(t))`, we prove
   `ProbabilityTheory.cosh_mul_norm_add_le`, `ProbabilityTheory.cosh_mul_norm_add_le_cosh_mul`,
   `ProbabilityTheory.integral_cosh_mul_norm_add_le`, and
   `ProbabilityTheory.integral_cosh_mul_norm_add_le_cosh_mul`.
2. **Independent-sum `cosh` MGF & Hilbert-space Hoeffding inequalities**: Fubini induction across
   mutually independent summands yields `ProbabilityTheory.iIndepFun.integral_cosh_mul_norm_sum_le`,
   `ProbabilityTheory.iIndepFun.integral_cosh_mul_norm_sum_le_exp_sum`,
   `ProbabilityTheory.iIndepFun.integral_cosh_mul_norm_sum_le_cosh_pow`,
   `ProbabilityTheory.iIndepFun.integral_cosh_mul_norm_sum_le_exp_sq`,
   `ProbabilityTheory.iIndepFun.integral_cosh_norm_sum_le_of_norm_le`,
   `ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_le_of_norm_le`,
   `ProbabilityTheory.iIndepFun.measureReal_norm_sum_gt_le_of_norm_le`,
   `ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_le_hoeffding`, and
   `ProbabilityTheory.iIndepFun.measureReal_norm_average_ge_le_hoeffding`.
3. **Hilbert-space Bennett & Smale–Zhou confidence bounds**: combining the cumulant-sum `cosh`
   bound with `ProbabilityTheory.bennettPhi`, `ProbabilityTheory.bennettRate`, and Hilbert-space
   second-moment contraction `E[‖X - m‖ ^ 2] = E[‖X‖ ^ 2] - ‖m‖ ^ 2 ≤ σ ^ 2` yields
   `ProbabilityTheory.iIndepFun.integral_cosh_mul_norm_sum_le_exp_bennettPhi`,
   `ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_le_bennettRate`,
   `ProbabilityTheory.iIndepFun.measureReal_norm_sum_gt_le_bennett`,
   `ProbabilityTheory.iIndepFun.measureReal_norm_average_sub_mean_gt_le_bennett`, and
   `ProbabilityTheory.iIndepFun.one_sub_le_measureReal_norm_average_sub_mean_le_bennett`.

## Main declarations

- `ProbabilityTheory.cosh_mul_norm_add_le`,
  `ProbabilityTheory.cosh_mul_norm_add_le_cosh_mul`,
  `ProbabilityTheory.integral_cosh_mul_norm_add_le`,
  `ProbabilityTheory.integral_cosh_mul_norm_add_le_cosh_mul`.
- `ProbabilityTheory.iIndepFun.integral_cosh_mul_norm_sum_le_exp_sum`,
  `ProbabilityTheory.iIndepFun.integral_cosh_mul_norm_sum_le_cosh_pow`,
  `ProbabilityTheory.iIndepFun.integral_cosh_mul_norm_sum_le_exp_sq`,
  `ProbabilityTheory.iIndepFun.integral_cosh_norm_sum_le_of_norm_le`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_le_of_norm_le`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_sum_gt_le_of_norm_le`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_le_hoeffding`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_average_ge_le_hoeffding`.
- `ProbabilityTheory.iIndepFun.integral_cosh_mul_norm_sum_le_exp_bennettPhi`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_le_bennettRate`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_sum_gt_le_bennett`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_average_sub_mean_gt_le_bennett`,
  `ProbabilityTheory.iIndepFun.one_sub_le_measureReal_norm_average_sub_mean_le_bennett`.

## References

* Mattes Mollenhauer, Nicole Mücke, Dimitri Meunier, Arthur Gretton, *Regularized least squares
  learning with heavy-tailed noise is minimax optimal*, arXiv:2505.14214 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open MeasureTheory Finset Filter Set
open scoped RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Pointwise and single-step smooth regularized norm `cosh` bounds -/

section PointwiseAndSingleStep

private lemma hasDerivAt_of_eq {f : ℝ → ℝ} {f' g' t : ℝ} (h : HasDerivAt f g' t) (heq : g' = f') :
    HasDerivAt f f' t :=
  heq ▸ h

private lemma le_of_hasDerivAt_nonneg_on_Icc {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hnonneg : ∀ t ∈ Set.Icc a b, 0 ≤ f' t) :
    f a ≤ f b := by
  have hdiff : Differentiable ℝ f := fun t ↦ (hf t).differentiableAt
  exact monotoneOn_of_deriv_nonneg (convex_Icc a b) hdiff.continuous.continuousOn
    hdiff.differentiableOn
    (fun t ht ↦ by rw [(hf t).deriv]; exact hnonneg t (interior_subset ht))
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

private lemma cosh_le_exp_sub_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    Real.cosh u ≤ Real.exp u - u := by
  have hsinh := le_of_hasDerivAt_nonneg_on_Icc hu (f := fun t ↦ Real.sinh t - t)
    (f' := fun t ↦ Real.cosh t - 1)
    (fun t ↦ (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t))
    (fun t _ ↦ sub_nonneg.mpr (Real.one_le_cosh t))
  simp only [Real.sinh_zero, sub_zero] at hsinh
  linarith [Real.cosh_add_sinh u]

private lemma sinh_le_mul_cosh_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    Real.sinh u ≤ u * Real.cosh u := by
  have hderiv (t : ℝ) :
      HasDerivAt (fun s ↦ s * Real.cosh s - Real.sinh s) (t * Real.sinh t) t :=
    hasDerivAt_of_eq (((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub
      (Real.hasDerivAt_sinh t)) (by dsimp; ring)
  have h := le_of_hasDerivAt_nonneg_on_Icc hu hderiv
    (fun t ht ↦ mul_nonneg ht.1 (Real.sinh_nonneg_iff.mpr ht.1))
  simpa using h

private lemma cosh_add_le_cosh_mul_exp {a b : ℝ} (hb : 0 ≤ b) :
    Real.cosh (a + b) ≤ Real.cosh a * Real.exp b := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h_le : Real.exp (-(a + b)) ≤ Real.exp (-a + b) := Real.exp_le_exp.mpr (by linarith)
  linarith [Real.exp_add a b, Real.exp_add (-a) b]

private lemma cosh_mono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.cosh a ≤ Real.cosh b :=
  le_of_hasDerivAt_nonneg_on_Icc hab Real.hasDerivAt_cosh
    (fun _ ht ↦ Real.sinh_nonneg_iff.mpr (ha.trans ht.1))

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section InnerProductPointwise

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma regNorm_pos (x v : E) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 < √(‖x + t • v‖ ^ 2 + ε ^ 2) :=
  Real.sqrt_pos.mpr (by positivity)

private lemma hasDerivAt_regNorm (x v : E) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (fun s ↦ √(‖x + s • v‖ ^ 2 + ε ^ 2))
      (⟪x + t • v, v⟫ / √(‖x + t • v‖ ^ 2 + ε ^ 2)) t := by
  have hq_eq : (fun s : ℝ ↦ ‖x + s • v‖ ^ 2 + ε ^ 2) =
      fun s ↦ (‖x‖ ^ 2 + 2 * ⟪x, v⟫ * s) + (‖v‖ ^ 2 * s ^ 2 + ε ^ 2) := by
    ext s
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hq : HasDerivAt (fun s ↦ ‖x + s • v‖ ^ 2 + ε ^ 2) (2 * ⟪x + t • v, v⟫) t := by
    rw [hq_eq]
    have h1 := ((hasDerivAt_id t).const_mul (2 * ⟪x, v⟫)).const_add (‖x‖ ^ 2)
    have h2 := ((hasDerivAt_pow 2 t).const_mul (‖v‖ ^ 2)).add_const (ε ^ 2)
    refine hasDerivAt_of_eq (h1.add h2) ?_
    rw [inner_add_left, inner_smul_left]
    simp; ring
  have hr_pos : 0 < √(‖x + t • v‖ ^ 2 + ε ^ 2) := regNorm_pos x v hε t
  exact hasDerivAt_of_eq (hq.sqrt (by positivity)) (by field_simp [hr_pos.ne'])

private lemma sq_deriv_regNorm_le (x v : E) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    (⟪x + t • v, v⟫ / √(‖x + t • v‖ ^ 2 + ε ^ 2)) ^ 2 ≤ ‖v‖ ^ 2 := by
  have hq_pos : 0 < ‖x + t • v‖ ^ 2 + ε ^ 2 := by positivity
  rw [div_pow, Real.sq_sqrt hq_pos.le, div_le_iff₀ hq_pos]
  have hsq : ⟪x + t • v, v⟫ ^ 2 ≤ ‖x + t • v‖ ^ 2 * ‖v‖ ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (x + t • v) v) 2
    rwa [sq_abs, mul_pow] at this
  nlinarith [sq_nonneg ‖v‖, sq_nonneg ε]

private lemma hasDerivAt_cosh_regNorm_first_and_second (x v : E) {h ε : ℝ}
    (hh : 0 ≤ h) (hε : 0 < ε) :
    ∃ (γ' γ'' : ℝ → ℝ),
      (∀ t, γ' t = h * (⟪x + t • v, v⟫ / √(‖x + t • v‖ ^ 2 + ε ^ 2)) *
        Real.sinh (h * √(‖x + t • v‖ ^ 2 + ε ^ 2))) ∧
      (∀ t, HasDerivAt (fun s ↦ Real.cosh (h * √(‖x + s • v‖ ^ 2 + ε ^ 2))) (γ' t) t) ∧
      (∀ t, HasDerivAt γ' (γ'' t) t) ∧
      (∀ t, γ'' t ≤ h ^ 2 * ‖v‖ ^ 2 * Real.cosh (h * √(‖x + t • v‖ ^ 2 + ε ^ 2))) := by
  let r : ℝ → ℝ := fun t ↦ √(‖x + t • v‖ ^ 2 + ε ^ 2)
  let p : ℝ → ℝ := fun t ↦ ⟪x + t • v, v⟫
  let d : ℝ → ℝ := fun t ↦ p t / r t
  let γ : ℝ → ℝ := fun t ↦ Real.cosh (h * r t)
  let γ' : ℝ → ℝ := fun t ↦ h * d t * Real.sinh (h * r t)
  let d' : ℝ → ℝ := fun t ↦ (‖v‖ ^ 2 - d t ^ 2) / r t
  let γ'' : ℝ → ℝ := fun t ↦ h * d' t * Real.sinh (h * r t) + h ^ 2 * d t ^ 2 * γ t
  refine ⟨γ', γ'', fun _ ↦ rfl, ?_, ?_, ?_⟩
  · intro t
    exact hasDerivAt_of_eq (((hasDerivAt_regNorm x v hε t).const_mul h).cosh)
      (by dsimp [γ', d, p, r]; ring)
  · intro t
    have hp : HasDerivAt p (‖v‖ ^ 2) t := by
      have hp_eq : p = fun s ↦ ⟪x, v⟫ + s * ‖v‖ ^ 2 := by
        ext s; simp [p, inner_add_left, inner_smul_left]
      rw [hp_eq]
      exact hasDerivAt_of_eq (((hasDerivAt_id t).mul_const (‖v‖ ^ 2)).const_add ⟪x, v⟫) (by ring)
    have hr_pos : 0 < r t := regNorm_pos x v hε t
    have hd : HasDerivAt d (d' t) t :=
      hasDerivAt_of_eq (hp.div (hasDerivAt_regNorm x v hε t) hr_pos.ne')
        (by dsimp [d', d, p, r]; field_simp [hr_pos.ne'])
    have hsinh : HasDerivAt (fun s ↦ Real.sinh (h * r s)) (h * d t * γ t) t :=
      hasDerivAt_of_eq (((hasDerivAt_regNorm x v hε t).const_mul h).sinh)
        (by dsimp [d, p, r, γ]; ring)
    exact hasDerivAt_of_eq ((hd.const_mul h).mul hsinh)
      (by dsimp [γ'', γ', d', d, r, γ]; ring)
  · intro t
    have hr_pos : 0 < r t := regNorm_pos x v hε t
    have hd'_nonneg : 0 ≤ d' t :=
      div_nonneg (sub_nonneg.mpr (sq_deriv_regNorm_le x v hε t)) hr_pos.le
    have hsinh_le : h * Real.sinh (h * r t) ≤ h ^ 2 * r t * γ t := by
      simpa [γ, pow_two, mul_assoc] using
        mul_le_mul_of_nonneg_left (sinh_le_mul_cosh_of_nonneg (mul_nonneg hh hr_pos.le)) hh
    have hterm : d' t * (h * Real.sinh (h * r t)) ≤ (‖v‖ ^ 2 - d t ^ 2) * h ^ 2 * γ t :=
      (mul_le_mul_of_nonneg_left hsinh_le hd'_nonneg).trans_eq
        (by dsimp [d']; field_simp [hr_pos.ne'])
    dsimp [γ'']; linarith

private lemma cosh_regNorm_one_le_exp_sub (x v : E) {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 < ε) :
    Real.cosh (h * √(‖x + v‖ ^ 2 + ε ^ 2)) ≤
      Real.cosh (h * √(‖x‖ ^ 2 + ε ^ 2)) * (Real.exp (h * ‖v‖) - h * ‖v‖) +
        (h * Real.sinh (h * √(‖x‖ ^ 2 + ε ^ 2)) / √(‖x‖ ^ 2 + ε ^ 2)) * ⟪x, v⟫ := by
  obtain ⟨γ', γ'', hγ'_eq, hγ_deriv, hγ'_deriv, hγ''_le⟩ :=
    hasDerivAt_cosh_regNorm_first_and_second x v hh hε
  let r₀ : ℝ := √(‖x‖ ^ 2 + ε ^ 2)
  let γ₀ : ℝ := Real.cosh (h * r₀)
  let a : ℝ := h * ‖v‖
  have ha : 0 ≤ a := mul_nonneg hh (norm_nonneg v)
  have hγ_le (t : ℝ) (ht : 0 ≤ t) :
      Real.cosh (h * √(‖x + t • v‖ ^ 2 + ε ^ 2)) ≤ γ₀ * Real.exp (t * a) := by
    have hr_le : √(‖x + t • v‖ ^ 2 + ε ^ 2) ≤ r₀ + t * ‖v‖ := by
      rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg ht (norm_nonneg v)))]
      have hx_le : ‖x‖ ≤ r₀ := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
      have htri : ‖x + t • v‖ ≤ ‖x‖ + t * ‖v‖ :=
        (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg ht])
      have htri_sq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hr₀_sq : r₀ ^ 2 = ‖x‖ ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hx_le (mul_nonneg ht (norm_nonneg v))]
    exact (cosh_mono_nonneg (mul_nonneg hh (Real.sqrt_nonneg _))
      (by dsimp [a]; nlinarith)).trans (cosh_add_le_cosh_mul_exp (mul_nonneg ht ha))
  let Ψ : ℝ → ℝ := fun t ↦ γ₀ * (Real.exp (t * a) - t * a) + t * γ' 0 -
    Real.cosh (h * √(‖x + t • v‖ ^ 2 + ε ^ 2))
  let Ψ' : ℝ → ℝ := fun t ↦ γ₀ * (a * Real.exp (t * a) - a) + γ' 0 - γ' t
  let Ψ'' : ℝ → ℝ := fun t ↦ γ₀ * (a ^ 2 * Real.exp (t * a)) - γ'' t
  have hΨ_deriv (t : ℝ) : HasDerivAt Ψ (Ψ' t) t := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (s * a)) (a * Real.exp (t * a)) t :=
      hasDerivAt_of_eq (((hasDerivAt_id t).mul_const a).exp) (by dsimp; ring)
    exact hasDerivAt_of_eq
      ((((hexp.sub ((hasDerivAt_id t).mul_const a)).const_mul γ₀).add
        ((hasDerivAt_id t).mul_const (γ' 0))).sub (hγ_deriv t))
      (by dsimp [Ψ']; ring)
  have hΨ'_deriv (t : ℝ) : HasDerivAt Ψ' (Ψ'' t) t := by
    have h0 : HasDerivAt (fun s : ℝ ↦ Real.exp (s * a)) (a * Real.exp (t * a)) t :=
      hasDerivAt_of_eq (((hasDerivAt_id t).mul_const a).exp) (by dsimp; ring)
    exact hasDerivAt_of_eq
      (((((h0.const_mul a).sub_const a).const_mul γ₀).add_const (γ' 0)).sub (hγ'_deriv t))
      (by dsimp [Ψ'']; ring)
  have hΨ''_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ Ψ'' t := by
    dsimp [Ψ'', a]
    linarith [hγ''_le t,
      mul_le_mul_of_nonneg_left (hγ_le t ht) (by positivity : 0 ≤ h ^ 2 * ‖v‖ ^ 2)]
  have hΨ'_nonneg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ Ψ' t := by
    simpa [Ψ'] using le_of_hasDerivAt_nonneg_on_Icc ht.1 hΨ'_deriv (fun s hs ↦ hΨ''_nonneg s hs.1)
  have hΨ_one := le_of_hasDerivAt_nonneg_on_Icc (by norm_num : (0 : ℝ) ≤ 1) hΨ_deriv hΨ'_nonneg
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ, γ₀, r₀]
  have hγ'0 : γ' 0 = (h * Real.sinh (h * r₀) / r₀) * ⟪x, v⟫ := by
    rw [hγ'_eq 0]; simp [r₀]; ring
  rw [hΨ0] at hΨ_one
  dsimp [Ψ, γ₀, r₀, a] at hΨ_one
  rw [one_smul, one_mul, one_mul, hγ'0] at hΨ_one
  linarith

/-- **Pointwise Pinelis exponential-minus-linear `cosh` norm inequality** (Pinelis–Sakhanenko
1986, Theorem 3): for all vectors `x, v` in a real inner product space and `0 ≤ h`,
`cosh (h * ‖x + v‖) ≤ cosh (h * ‖x‖) * (exp (h * ‖v‖) - h * ‖v‖) + c_x * ⟪x, v⟫`, where
`c_x = 0` when `‖x‖ = 0` and `c_x = h * sinh (h * ‖x‖) / ‖x‖` when `‖x‖ ≠ 0`. -/
theorem cosh_mul_norm_add_le (x v : E) {h : ℝ} (hh : 0 ≤ h) :
    Real.cosh (h * ‖x + v‖) ≤
      Real.cosh (h * ‖x‖) * (Real.exp (h * ‖v‖) - h * ‖v‖) +
        (if ‖x‖ = 0 then 0 else h * Real.sinh (h * ‖x‖) / ‖x‖) * ⟪x, v⟫ := by
  by_cases hnx : ‖x‖ = 0
  · have hx : x = 0 := norm_eq_zero.mp hnx
    subst hx
    simp only [zero_add, norm_zero, mul_zero, Real.cosh_zero, one_mul, ↓reduceIte, inner_zero_left,
      add_zero]
    exact cosh_le_exp_sub_of_nonneg (mul_nonneg hh (norm_nonneg v))
  · simp only [hnx, ↓reduceIte]
    have hlhs : Tendsto (fun ε : ℝ ↦ Real.cosh (h * √(‖x + v‖ ^ 2 + ε ^ 2)))
        (𝓝[>] 0) (𝓝 (Real.cosh (h * ‖x + v‖))) := by
      have hcont : Continuous (fun ε : ℝ ↦ Real.cosh (h * √(‖x + v‖ ^ 2 + ε ^ 2))) := by fun_prop
      simpa [Real.sqrt_sq (norm_nonneg _)] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hrhs : Tendsto (fun ε : ℝ ↦
        Real.cosh (h * √(‖x‖ ^ 2 + ε ^ 2)) * (Real.exp (h * ‖v‖) - h * ‖v‖) +
          (h * Real.sinh (h * √(‖x‖ ^ 2 + ε ^ 2)) / √(‖x‖ ^ 2 + ε ^ 2)) * ⟪x, v⟫)
        (𝓝[>] 0)
        (𝓝 (Real.cosh (h * ‖x‖) * (Real.exp (h * ‖v‖) - h * ‖v‖) +
          (h * Real.sinh (h * ‖x‖) / ‖x‖) * ⟪x, v⟫)) := by
      have hsqrt0 : √(‖x‖ ^ 2 + (0 : ℝ) ^ 2) ≠ 0 := by
        simpa [Real.sqrt_sq (norm_nonneg _)] using hnx
      have hcont_at : ContinuousAt (fun ε : ℝ ↦
          Real.cosh (h * √(‖x‖ ^ 2 + ε ^ 2)) * (Real.exp (h * ‖v‖) - h * ‖v‖) +
            (h * Real.sinh (h * √(‖x‖ ^ 2 + ε ^ 2)) / √(‖x‖ ^ 2 + ε ^ 2)) * ⟪x, v⟫) 0 := by
        fun_prop (disch := exact hsqrt0)
      simpa [Real.sqrt_sq (norm_nonneg _)] using hcont_at.tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto hlhs hrhs
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun ε hε ↦
        cosh_regNorm_one_le_exp_sub x v hh hε))

private lemma cosh_regNorm_one_le_cosh_mul (x v : E) {h L ε : ℝ}
    (hh : 0 < h) (hL : 0 < L) (hv : ‖v‖ ≤ L) (hε : 0 < ε) :
    Real.cosh (h * √(‖x + v‖ ^ 2 + ε ^ 2)) ≤
      Real.cosh (h * √(‖x‖ ^ 2 + ε ^ 2)) * Real.cosh (h * L) +
        (Real.sinh (h * √(‖x‖ ^ 2 + ε ^ 2)) * Real.sinh (h * L) /
          (√(‖x‖ ^ 2 + ε ^ 2) * L)) * ⟪x, v⟫ := by
  obtain ⟨γ', γ'', hγ'_eq, hγ_deriv, hγ'_deriv, hγ''_le⟩ :=
    hasDerivAt_cosh_regNorm_first_and_second x v hh.le hε
  let a : ℝ := h * L
  have ha_pos : 0 < a := mul_pos hh hL
  let γ : ℝ → ℝ := fun t ↦ Real.cosh (h * √(‖x + t • v‖ ^ 2 + ε ^ 2))
  let Φ : ℝ → ℝ := fun t ↦ γ' t * Real.sinh (a * (1 - t)) + a * γ t * Real.cosh (a * (1 - t))
  let Φ' : ℝ → ℝ := fun t ↦ (γ'' t - a ^ 2 * γ t) * Real.sinh (a * (1 - t))
  have hΦ_deriv (t : ℝ) : HasDerivAt (fun s ↦ -Φ s) (-Φ' t) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ a * (1 - s)) (-a) t :=
      hasDerivAt_of_eq (((hasDerivAt_id t).const_sub 1).const_mul a) (by ring)
    exact hasDerivAt_of_eq (((hγ'_deriv t).mul hlin.sinh).add
      (((hγ_deriv t).const_mul a).mul hlin.cosh)).neg (by dsimp [Φ']; ring)
  have h_negΦ_nonneg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ -Φ' t := by
    have hv_sq : h ^ 2 * ‖v‖ ^ 2 ≤ a ^ 2 := by
      dsimp [a]
      have := pow_le_pow_left₀ (mul_nonneg hh.le (norm_nonneg v))
        (mul_le_mul_of_nonneg_left hv hh.le) 2
      linarith
    have hγ_pos : 0 ≤ γ t := (Real.cosh_pos _).le
    have hdiff_nonpos : γ'' t - a ^ 2 * γ t ≤ 0 := by
      linarith [hγ''_le t, mul_le_mul_of_nonneg_right hv_sq hγ_pos]
    have hsinh_nonneg : 0 ≤ Real.sinh (a * (1 - t)) :=
      Real.sinh_nonneg_iff.mpr (mul_nonneg ha_pos.le (sub_nonneg.mpr ht.2))
    dsimp [Φ']; nlinarith
  have h_cmp := le_of_hasDerivAt_nonneg_on_Icc (by norm_num : (0 : ℝ) ≤ 1) hΦ_deriv h_negΦ_nonneg
  let r₀ : ℝ := √(‖x‖ ^ 2 + ε ^ 2)
  have hΦ1 : Φ 1 = a * Real.cosh (h * √(‖x + v‖ ^ 2 + ε ^ 2)) := by simp [Φ, γ]
  have hΦ0 : Φ 0 = (h * Real.sinh (h * r₀) / r₀) * ⟪x, v⟫ * Real.sinh a +
      a * Real.cosh (h * r₀) * Real.cosh a := by
    dsimp [Φ, γ, r₀]
    rw [hγ'_eq 0, zero_smul, add_zero, sub_zero, mul_one]
    ring
  have h_le : Φ 1 ≤ Φ 0 := by linarith [show -Φ 0 ≤ -Φ 1 from h_cmp]
  rw [hΦ1, hΦ0] at h_le
  have hdiv := div_le_div_of_nonneg_right h_le ha_pos.le
  have hlhs : a * Real.cosh (h * √(‖x + v‖ ^ 2 + ε ^ 2)) / a =
      Real.cosh (h * √(‖x + v‖ ^ 2 + ε ^ 2)) := mul_div_cancel_left₀ _ ha_pos.ne'
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by positivity)
  have hrhs : ((h * Real.sinh (h * r₀) / r₀) * ⟪x, v⟫ * Real.sinh a +
      a * Real.cosh (h * r₀) * Real.cosh a) / a =
      Real.cosh (h * r₀) * Real.cosh a +
        (Real.sinh (h * r₀) * Real.sinh a / (r₀ * L)) * ⟪x, v⟫ := by
    dsimp [a]; field_simp [hh.ne', hL.ne', hr₀_pos.ne']; ring
  rwa [hlhs, hrhs] at hdiv

/-- **Pointwise Pinelis bounded Hoeffding `cosh` norm inequality** (Pinelis 1994, Theorem 3.5):
for vectors `x, v` in a real inner product space with `‖v‖ ≤ L` (`0 ≤ L`) and `0 ≤ h`,
`cosh (h * ‖x + v‖) ≤ cosh (h * ‖x‖) * cosh (h * L) + c_{x, L} * ⟪x, v⟫`, where
`c_{x, L} = 0` when `‖x‖ = 0 ∨ L = 0` and
`c_{x, L} = sinh (h * ‖x‖) * sinh (h * L) / (‖x‖ * L)` otherwise. -/
theorem cosh_mul_norm_add_le_cosh_mul {x v : E} {h L : ℝ}
    (hh : 0 ≤ h) (hL : 0 ≤ L) (hv : ‖v‖ ≤ L) :
    Real.cosh (h * ‖x + v‖) ≤
      Real.cosh (h * ‖x‖) * Real.cosh (h * L) +
        (if ‖x‖ = 0 ∨ L = 0 then 0
          else Real.sinh (h * ‖x‖) * Real.sinh (h * L) / (‖x‖ * L)) * ⟪x, v⟫ := by
  by_cases hxL : ‖x‖ = 0 ∨ L = 0
  · simp only [hxL, ↓reduceIte, zero_mul, add_zero]
    rcases hxL with hnx | rfl
    · rw [norm_eq_zero.mp hnx]
      simp only [zero_add, norm_zero, mul_zero, Real.cosh_zero, one_mul]
      exact cosh_mono_nonneg (mul_nonneg hh (norm_nonneg v)) (mul_le_mul_of_nonneg_left hv hh)
    · simp [norm_le_zero_iff.mp hv]
  · simp only [hxL, ↓reduceIte]
    push Not at hxL
    rcases hxL with ⟨hnx, hL_ne⟩
    have hL_pos : 0 < L := lt_of_le_of_ne hL hL_ne.symm
    rcases eq_or_lt_of_le hh with rfl | hh_pos
    · simp
    · have hlhs : Tendsto (fun ε : ℝ ↦ Real.cosh (h * √(‖x + v‖ ^ 2 + ε ^ 2)))
          (𝓝[>] 0) (𝓝 (Real.cosh (h * ‖x + v‖))) := by
        have hcont : Continuous (fun ε : ℝ ↦ Real.cosh (h * √(‖x + v‖ ^ 2 + ε ^ 2))) := by
          fun_prop
        simpa [Real.sqrt_sq (norm_nonneg _)] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      have hrhs : Tendsto (fun ε : ℝ ↦
          Real.cosh (h * √(‖x‖ ^ 2 + ε ^ 2)) * Real.cosh (h * L) +
            (Real.sinh (h * √(‖x‖ ^ 2 + ε ^ 2)) * Real.sinh (h * L) /
              (√(‖x‖ ^ 2 + ε ^ 2) * L)) * ⟪x, v⟫)
          (𝓝[>] 0)
          (𝓝 (Real.cosh (h * ‖x‖) * Real.cosh (h * L) +
            (Real.sinh (h * ‖x‖) * Real.sinh (h * L) / (‖x‖ * L)) * ⟪x, v⟫)) := by
        have hdenom0 : √(‖x‖ ^ 2 + (0 : ℝ) ^ 2) * L ≠ 0 := by
          simpa [Real.sqrt_sq (norm_nonneg _)] using mul_ne_zero hnx hL_ne
        have hcont_at : ContinuousAt (fun ε : ℝ ↦
            Real.cosh (h * √(‖x‖ ^ 2 + ε ^ 2)) * Real.cosh (h * L) +
              (Real.sinh (h * √(‖x‖ ^ 2 + ε ^ 2)) * Real.sinh (h * L) /
                (√(‖x‖ ^ 2 + ε ^ 2) * L)) * ⟪x, v⟫) 0 := by
          fun_prop (disch := exact hdenom0)
        simpa [Real.sqrt_sq (norm_nonneg _)] using hcont_at.tendsto.mono_left nhdsWithin_le_nhds
      exact le_of_tendsto_of_tendsto hlhs hrhs
        (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun ε hε ↦
          cosh_regNorm_one_le_cosh_mul x v hh_pos hL_pos hv hε))

end InnerProductPointwise

section SingleStepExpectation

variable [NormedAddCommGroup E]

private lemma integrable_cosh_mul_norm_add [IsFiniteMeasure P] {X : Ω → E}
    (hX : AEStronglyMeasurable X P) {M : ℝ} (hM : ∀ᵐ ω ∂P, ‖X ω‖ ≤ M) (x : E) (h : ℝ) :
    Integrable (fun ω ↦ Real.cosh (h * ‖x + X ω‖)) P := by
  have hcont : Continuous (fun z : E ↦ Real.cosh (h * ‖x + z‖)) := by fun_prop
  refine Integrable.of_bound (hcont.comp_aestronglyMeasurable hX)
    (Real.cosh (|h| * (‖x‖ + max M 0))) ?_
  filter_upwards [hM] with ω hω
  rw [Real.norm_of_nonneg (Real.cosh_pos _).le, ← Real.cosh_abs (h * ‖x + X ω‖), abs_mul,
    abs_of_nonneg (norm_nonneg _)]
  exact cosh_mono_nonneg (mul_nonneg (abs_nonneg h) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (by linarith [norm_add_le x (X ω), hω.trans (le_max_left M 0)])
      (abs_nonneg h))

private lemma integrable_exp_sub_mul_norm [IsFiniteMeasure P] {X : Ω → E}
    (hX : AEStronglyMeasurable X P) {M : ℝ} (hM : ∀ᵐ ω ∂P, ‖X ω‖ ≤ M) (h : ℝ) :
    Integrable (fun ω ↦ Real.exp (h * ‖X ω‖) - h * ‖X ω‖) P := by
  have hcont : Continuous (fun z : E ↦ Real.exp (h * ‖z‖) - h * ‖z‖) := by fun_prop
  refine Integrable.of_bound (hcont.comp_aestronglyMeasurable hX)
    (Real.exp (|h| * max M 0) + |h| * max M 0) ?_
  filter_upwards [hM] with ω hω
  have hnorm : ‖X ω‖ ≤ max M 0 := hω.trans (le_max_left M 0)
  have hmul : |h * ‖X ω‖| ≤ |h| * max M 0 := by
    rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left hnorm (abs_nonneg h)
  have hexp : Real.exp (h * ‖X ω‖) ≤ Real.exp (|h| * max M 0) :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans hmul)
  rw [Real.norm_eq_abs]
  exact (abs_sub _ _).trans (by rw [abs_of_pos (Real.exp_pos _)]; linarith)

private lemma integrable_norm_sq_of_bound [IsFiniteMeasure P] {X : Ω → E}
    (hX : AEStronglyMeasurable X P) {M : ℝ} (hM : ∀ᵐ ω ∂P, ‖X ω‖ ≤ M) :
    Integrable (fun ω ↦ ‖X ω‖ ^ 2) P := by
  refine Integrable.of_bound (hX.norm.pow 2) (max M 0 ^ 2) ?_
  filter_upwards [hM] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [hω.trans (le_max_left M 0), norm_nonneg (X ω), le_max_right M 0]

variable [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma integral_const_mul_inner_eq_zero {X : Ω → E} (hX : Integrable X P)
    (hmean : ∫ ω, X ω ∂P = 0) (c : ℝ) (x : E) :
    Integrable (fun ω ↦ c * ⟪x, X ω⟫) P ∧ ∫ ω, c * ⟪x, X ω⟫ ∂P = 0 := by
  have h_in : Integrable (fun ω ↦ innerSL ℝ x (X ω)) P := (innerSL ℝ x).integrable_comp hX
  refine ⟨h_in.const_mul c, ?_⟩
  calc
    ∫ ω, c * ⟪x, X ω⟫ ∂P = c * ∫ ω, innerSL ℝ x (X ω) ∂P := integral_const_mul c _
    _ = c * innerSL ℝ x (∫ ω, X ω ∂P) := by rw [(innerSL ℝ x).integral_comp_comm hX]
    _ = 0 := by simp [hmean]

/-- **Single-step Pinelis exponential-minus-linear `cosh` expectation bound**: if `X : Ω → E` is
a.e. strongly measurable with `∫ X ∂P = 0` and `‖X‖ ≤ L` a.s. on a probability space, then for
every `x : E` and `0 ≤ h`,
`∫ cosh (h * ‖x + X ω‖) ∂P ≤ cosh (h * ‖x‖) * ∫ (exp (h * ‖X ω‖) - h * ‖X ω‖) ∂P`. -/
private theorem integral_cosh_mul_norm_add_le [IsProbabilityMeasure P] {X : Ω → E}
    (hX : AEStronglyMeasurable X P) (hmean : ∫ ω, X ω ∂P = 0) {L : ℝ}
    (hbound : ∀ᵐ ω ∂P, ‖X ω‖ ≤ L) (x : E) {h : ℝ} (hh : 0 ≤ h) :
    ∫ ω, Real.cosh (h * ‖x + X ω‖) ∂P ≤
      Real.cosh (h * ‖x‖) * ∫ ω, (Real.exp (h * ‖X ω‖) - h * ‖X ω‖) ∂P := by
  let c : ℝ := if ‖x‖ = 0 then 0 else h * Real.sinh (h * ‖x‖) / ‖x‖
  have hX_int : Integrable X P := Integrable.of_bound hX L hbound
  have h_lhs := integrable_cosh_mul_norm_add hX hbound x h
  have h_exp := integrable_exp_sub_mul_norm hX hbound h
  obtain ⟨h_lin_int, h_lin_zero⟩ := integral_const_mul_inner_eq_zero hX_int hmean c x
  calc
    ∫ ω, Real.cosh (h * ‖x + X ω‖) ∂P ≤
        ∫ ω, (Real.cosh (h * ‖x‖) * (Real.exp (h * ‖X ω‖) - h * ‖X ω‖) +
          c * ⟪x, X ω⟫) ∂P :=
      integral_mono_ae h_lhs ((h_exp.const_mul _).add h_lin_int)
        (Eventually.of_forall fun ω ↦ cosh_mul_norm_add_le x (X ω) hh)
    _ = Real.cosh (h * ‖x‖) * (∫ ω, (Real.exp (h * ‖X ω‖) - h * ‖X ω‖) ∂P) +
        ∫ ω, c * ⟪x, X ω⟫ ∂P := by
      rw [integral_add (h_exp.const_mul _) h_lin_int, integral_const_mul]
    _ = Real.cosh (h * ‖x‖) * ∫ ω, (Real.exp (h * ‖X ω‖) - h * ‖X ω‖) ∂P := by
      rw [h_lin_zero, add_zero]

/-- **Single-step Pinelis bounded Hoeffding `cosh` expectation bound**: if `X : Ω → E` is a.e.
strongly measurable with `∫ X ∂P = 0` and `‖X‖ ≤ L` a.s. (`0 ≤ L`) on a probability space, then
for every `x : E` and `0 ≤ h`,
`∫ cosh (h * ‖x + X ω‖) ∂P ≤ cosh (h * ‖x‖) * cosh (h * L)`. -/
private theorem integral_cosh_mul_norm_add_le_cosh_mul [IsProbabilityMeasure P] {X : Ω → E}
    (hX : AEStronglyMeasurable X P) (hmean : ∫ ω, X ω ∂P = 0) {L : ℝ}
    (hbound : ∀ᵐ ω ∂P, ‖X ω‖ ≤ L) (hL : 0 ≤ L) (x : E) {h : ℝ} (hh : 0 ≤ h) :
    ∫ ω, Real.cosh (h * ‖x + X ω‖) ∂P ≤ Real.cosh (h * ‖x‖) * Real.cosh (h * L) := by
  let c : ℝ :=
    if ‖x‖ = 0 ∨ L = 0 then 0 else Real.sinh (h * ‖x‖) * Real.sinh (h * L) / (‖x‖ * L)
  have hX_int : Integrable X P := Integrable.of_bound hX L hbound
  have h_lhs := integrable_cosh_mul_norm_add hX hbound x h
  obtain ⟨h_lin_int, h_lin_zero⟩ := integral_const_mul_inner_eq_zero hX_int hmean c x
  calc
    ∫ ω, Real.cosh (h * ‖x + X ω‖) ∂P ≤
        ∫ ω, (Real.cosh (h * ‖x‖) * Real.cosh (h * L) + c * ⟪x, X ω⟫) ∂P := by
      refine integral_mono_ae h_lhs ((integrable_const _).add h_lin_int) ?_
      filter_upwards [hbound] with ω hω
      exact cosh_mul_norm_add_le_cosh_mul hh hL hω
    _ = Real.cosh (h * ‖x‖) * Real.cosh (h * L) + ∫ ω, c * ⟪x, X ω⟫ ∂P := by
      rw [integral_add (integrable_const _) h_lin_int, integral_const, smul_eq_mul,
        probReal_univ, one_mul]
    _ = Real.cosh (h * ‖x‖) * Real.cosh (h * L) := by
      rw [h_lin_zero, add_zero]

end SingleStepExpectation

end PointwiseAndSingleStep

/-! ### 2. Independent-sum `cosh` MGF and Hilbert-space Hoeffding inequalities -/

section IndependentSumAndHoeffding

variable {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma ae_norm_sum_le_sum [NormedAddCommGroup E] {X : ι → Ω → E} {s : Finset ι}
    {d : ι → ℝ} (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ d i) :
    ∀ᵐ ω ∂P, ‖∑ i ∈ s, X i ω‖ ≤ ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    filter_upwards [h_bound a (mem_insert_self a t),
      ih fun i hi ↦ h_bound i (mem_insert_of_mem hi)] with ω h1 h2
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma measureReal_norm_sum_ge_le_two_mul_exp_mul_integral_cosh [IsProbabilityMeasure P]
    [NormedAddCommGroup E] {X : ι → Ω → E} {s : Finset ι}
    (h_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) P)
    {d : ι → ℝ} (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ d i) (ε : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    P.real {ω | ε ≤ ‖∑ i ∈ s, X i ω‖} ≤
      2 * Real.exp (-h * ε) * ∫ ω, Real.cosh (h * ‖∑ i ∈ s, X i ω‖) ∂P := by
  let S : Ω → E := fun ω ↦ ∑ i ∈ s, X i ω
  have hS_meas : AEStronglyMeasurable S P :=
    (Finset.aestronglyMeasurable_sum s h_meas).congr
      (Eventually.of_forall fun ω ↦ Finset.sum_apply ω s X)
  have h_cosh_int : Integrable (fun ω ↦ Real.cosh (h * ‖S ω‖)) P := by
    simpa [S] using integrable_cosh_mul_norm_add hS_meas (ae_norm_sum_le_sum h_bound) 0 h
  have h_exp_le_two_cosh (ω : Ω) : Real.exp (h * ‖S ω‖) ≤ 2 * Real.cosh (h * ‖S ω‖) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(h * ‖S ω‖))]
  have h_exp_int : Integrable (fun ω ↦ Real.exp (h * ‖S ω‖)) P :=
    (h_cosh_int.const_mul 2).mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).comp_aestronglyMeasurable
        hS_meas)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact h_exp_le_two_cosh ω)
  have h_mgf : mgf (fun ω ↦ ‖S ω‖) P h ≤ 2 * ∫ ω, Real.cosh (h * ‖S ω‖) ∂P := by
    rw [mgf, ← integral_const_mul]
    exact integral_mono h_exp_int (h_cosh_int.const_mul 2) h_exp_le_two_cosh
  calc
    P.real {ω | ε ≤ ‖S ω‖} ≤ Real.exp (-h * ε) * mgf (fun ω ↦ ‖S ω‖) P h :=
      measure_ge_le_exp_mul_mgf ε hh h_exp_int
    _ ≤ Real.exp (-h * ε) * (2 * ∫ ω, Real.cosh (h * ‖S ω‖) ∂P) :=
      mul_le_mul_of_nonneg_left h_mgf (Real.exp_pos _).le
    _ = 2 * Real.exp (-h * ε) * ∫ ω, Real.cosh (h * ‖S ω‖) ∂P := by ring

variable [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private lemma integral_add_eq_double_integral [IsFiniteMeasure P]
    {V U : Ω → E} (hVU : IndepFun V U P) (hV : AEMeasurable V P) (hU : AEMeasurable U P)
    {H : E → ℝ} (hH : Continuous H) (h_int : Integrable (fun ω ↦ H (V ω + U ω)) P) :
    ∫ ω, H (V ω + U ω) ∂P = ∫ ω₁, (∫ ω₂, H (V ω₁ + U ω₂) ∂P) ∂P ∧
      Integrable (fun ω₁ ↦ ∫ ω₂, H (V ω₁ + U ω₂) ∂P) P := by
  let g : E × E → ℝ := fun p ↦ H (p.1 + p.2)
  have hg_cont : Continuous g := hH.comp continuous_add
  have h_prod_int : Integrable g ((P.map V).prod (P.map U)) := by
    rwa [← hVU.map_prod_eq_prod_map_map hV hU,
      integrable_map_measure hg_cont.aestronglyMeasurable (hV.prodMk hU)]
  have h_inner_eq (v : E) : ∫ u, H (v + u) ∂(P.map U) = ∫ ω₂, H (v + U ω₂) ∂P :=
    integral_map hU (hH.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  have h_left := h_prod_int.integral_prod_left
  refine ⟨?_, ((integrable_map_measure h_left.aestronglyMeasurable hV).mp h_left).congr
    (Eventually.of_forall fun ω₁ ↦ h_inner_eq (V ω₁))⟩
  calc
    ∫ ω, H (V ω + U ω) ∂P = ∫ p, g p ∂(P.map (fun ω ↦ (V ω, U ω))) :=
      (integral_map (hV.prodMk hU) hg_cont.aestronglyMeasurable).symm
    _ = ∫ p, g p ∂((P.map V).prod (P.map U)) := by rw [hVU.map_prod_eq_prod_map_map hV hU]
    _ = ∫ v, (∫ u, H (v + u) ∂(P.map U)) ∂(P.map V) := integral_prod g h_prod_int
    _ = ∫ ω₁, (∫ u, H (V ω₁ + u) ∂(P.map U)) ∂P := integral_map hV h_left.aestronglyMeasurable
    _ = ∫ ω₁, (∫ ω₂, H (V ω₁ + U ω₂) ∂P) ∂P := by simp_rw [h_inner_eq]

private lemma integral_cosh_mul_norm_sum_le_prod_of_step {X : ι → Ω → E}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι}
    {d : ι → ℝ} {h : ℝ} (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ d i)
    {B : ι → ℝ} (hB : ∀ i ∈ s, 0 ≤ B i)
    (h_step : ∀ i ∈ s, ∀ x : E,
      ∫ ω, Real.cosh (h * ‖x + X i ω‖) ∂P ≤ Real.cosh (h * ‖x‖) * B i) :
    ∫ ω, Real.cosh (h * ‖∑ i ∈ s, X i ω‖) ∂P ≤ ∏ i ∈ s, B i := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h_bound_t := fun i hi ↦ h_bound i (mem_insert_of_mem hi)
    let V : Ω → E := ∑ i ∈ t, X i
    have hV_eq (ω : Ω) : V ω = ∑ i ∈ t, X i ω := Finset.sum_apply ω t X
    have hV_meas : AEMeasurable V P := t.aemeasurable_sum fun i _ ↦ h_meas i
    have hV_bound : ∀ᵐ ω ∂P, ‖V ω‖ ≤ ∑ i ∈ t, d i := by
      simpa [hV_eq] using ae_norm_sum_le_sum h_bound_t
    have hVU : IndepFun V (X a) P := h_indep.indepFun_finsetSum_of_notMem₀ h_meas ha
    have hsum_bound : ∀ᵐ ω ∂P, ‖V ω + X a ω‖ ≤ (∑ i ∈ t, d i) + d a := by
      filter_upwards [hV_bound, h_bound a (mem_insert_self a t)] with ω h1 h2
      linarith [norm_add_le (V ω) (X a ω)]
    have h_int_sum : Integrable (fun ω ↦ Real.cosh (h * ‖V ω + X a ω‖)) P := by
      simpa using integrable_cosh_mul_norm_add
        (hV_meas.add (h_meas a)).aestronglyMeasurable hsum_bound 0 h
    obtain ⟨hfub, h_outer_int⟩ := integral_add_eq_double_integral hVU hV_meas (h_meas a)
      (by fun_prop : Continuous fun z : E ↦ Real.cosh (h * ‖z‖)) h_int_sum
    have hV_cosh_int : Integrable (fun ω ↦ Real.cosh (h * ‖V ω‖)) P := by
      simpa using integrable_cosh_mul_norm_add hV_meas.aestronglyMeasurable hV_bound 0 h
    have h_eq_lhs : (fun ω ↦ Real.cosh (h * ‖∑ i ∈ insert a t, X i ω‖)) =
        (fun ω ↦ Real.cosh (h * ‖V ω + X a ω‖)) := by
      ext ω; rw [Finset.sum_insert ha, ← hV_eq, add_comm]
    rw [h_eq_lhs, hfub, Finset.prod_insert ha]
    calc
      ∫ ω₁, (∫ ω₂, Real.cosh (h * ‖V ω₁ + X a ω₂‖) ∂P) ∂P ≤
          ∫ ω₁, Real.cosh (h * ‖V ω₁‖) * B a ∂P :=
        integral_mono h_outer_int (hV_cosh_int.mul_const (B a)) fun ω₁ ↦
          h_step a (mem_insert_self a t) (V ω₁)
      _ = B a * ∫ ω₁, Real.cosh (h * ‖∑ i ∈ t, X i ω₁‖) ∂P := by
        rw [integral_mul_const, mul_comm]; simp_rw [hV_eq]
      _ ≤ B a * ∏ i ∈ t, B i :=
        mul_le_mul_of_nonneg_left
          (ih h_bound_t (fun i hi ↦ hB i (mem_insert_of_mem hi))
            (fun i hi ↦ h_step i (mem_insert_of_mem hi)))
          (hB a (mem_insert_self a t))

variable [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Pinelis exponential-moment inequality for Hilbert-space independent sums**
(Pinelis–Sakhanenko 1986, Theorem 3): for mutually independent zero-mean bounded random vectors
`X i` (`i ∈ s`) in a separable real Hilbert space and `0 ≤ h`,
`∫ cosh (h * ‖∑ i ∈ s, X i ω‖) ∂P ≤ ∏ i ∈ s, ∫ (exp (h * ‖X i ω‖) - h * ‖X i ω‖) ∂P`. -/
private theorem iIndepFun.integral_cosh_mul_norm_sum_le {X : ι → Ω → E}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι} {L : ℝ}
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ L) {h : ℝ} (hh : 0 ≤ h) :
    ∫ ω, Real.cosh (h * ‖∑ i ∈ s, X i ω‖) ∂P ≤
      ∏ i ∈ s, ∫ ω, (Real.exp (h * ‖X i ω‖) - h * ‖X i ω‖) ∂P := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  exact integral_cosh_mul_norm_sum_le_prod_of_step h_indep h_meas h_bound
    (fun i _ ↦ integral_nonneg fun ω ↦ sub_nonneg.mpr
      (by linarith [Real.add_one_le_exp (h * ‖X i ω‖)]))
    (fun i hi x ↦ integral_cosh_mul_norm_add_le (h_meas i).aestronglyMeasurable
      (h_mean i hi) (h_bound i hi) x hh)

/-- **Cumulant-sum form of Pinelis's exponential-moment inequality**: for mutually independent
zero-mean bounded random vectors `X i` (`i ∈ s`) in a separable real Hilbert space and `0 ≤ h`,
`∫ cosh (h * ‖∑ i ∈ s, X i ω‖) ∂P ≤ exp (∑ i ∈ s, ∫ (exp (h * ‖X i ω‖) - 1 - h * ‖X i ω‖) ∂P)`. -/
theorem iIndepFun.integral_cosh_mul_norm_sum_le_exp_sum {X : ι → Ω → E}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι} {L : ℝ}
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ L) {h : ℝ} (hh : 0 ≤ h) :
    ∫ ω, Real.cosh (h * ‖∑ i ∈ s, X i ω‖) ∂P ≤
      Real.exp (∑ i ∈ s, ∫ ω, (Real.exp (h * ‖X i ω‖) - 1 - h * ‖X i ω‖) ∂P) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  refine (h_indep.integral_cosh_mul_norm_sum_le h_meas h_mean h_bound hh).trans ?_
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg fun ω ↦ sub_nonneg.mpr
    (by linarith [Real.add_one_le_exp (h * ‖X i ω‖)])) fun i hi ↦ ?_
  have h_int := integrable_exp_sub_mul_norm (h_meas i).aestronglyMeasurable (h_bound i hi) h
  have h_sub : ∫ ω, (Real.exp (h * ‖X i ω‖) - 1 - h * ‖X i ω‖) ∂P =
      (∫ ω, (Real.exp (h * ‖X i ω‖) - h * ‖X i ω‖) ∂P) - 1 := by
    have h_eq : (fun ω ↦ Real.exp (h * ‖X i ω‖) - 1 - h * ‖X i ω‖) =
        fun ω ↦ (Real.exp (h * ‖X i ω‖) - h * ‖X i ω‖) - 1 := by ext; ring
    rw [h_eq, integral_sub h_int (integrable_const 1), integral_const, smul_eq_mul,
      probReal_univ, one_mul]
  rw [h_sub]
  linarith [Real.add_one_le_exp ((∫ ω, (Real.exp (h * ‖X i ω‖) - h * ‖X i ω‖) ∂P) - 1)]

/-- **Pinelis bounded `cosh` power inequality for independent sums** (Pinelis 1994, Theorem 3.5):
for mutually independent zero-mean random vectors `X i` (`i ∈ s`) with `‖X i‖ ≤ L` a.s.
(`0 ≤ L`) and `0 ≤ h`, `∫ cosh (h * ‖∑ i ∈ s, X i ω‖) ∂P ≤ cosh (h * L) ^ #s`. -/
theorem iIndepFun.integral_cosh_mul_norm_sum_le_cosh_pow {X : ι → Ω → E}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι} {L : ℝ}
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ L) (hL : 0 ≤ L) {h : ℝ} (hh : 0 ≤ h) :
    ∫ ω, Real.cosh (h * ‖∑ i ∈ s, X i ω‖) ∂P ≤ Real.cosh (h * L) ^ #s := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  simpa [Finset.prod_const] using
    integral_cosh_mul_norm_sum_le_prod_of_step h_indep h_meas h_bound
      (B := fun _ ↦ Real.cosh (h * L)) (fun _ _ ↦ (Real.cosh_pos _).le)
      (fun i hi x ↦ integral_cosh_mul_norm_add_le_cosh_mul (h_meas i).aestronglyMeasurable
        (h_mean i hi) (h_bound i hi) hL x hh)

/-- **Sub-Gaussian `cosh` MGF bound for Hilbert-space independent sums** (Pinelis 1994,
Theorem 3.5): for mutually independent zero-mean random vectors `X i` (`i ∈ s`) with `‖X i‖ ≤ L`
a.s. (`0 ≤ L`) and `0 ≤ h`,
`∫ cosh (h * ‖∑ i ∈ s, X i ω‖) ∂P ≤ exp ((#s : ℝ) * h ^ 2 * L ^ 2 / 2)`. -/
theorem iIndepFun.integral_cosh_mul_norm_sum_le_exp_sq {X : ι → Ω → E}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι} {L : ℝ}
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ L) (hL : 0 ≤ L) {h : ℝ} (hh : 0 ≤ h) :
    ∫ ω, Real.cosh (h * ‖∑ i ∈ s, X i ω‖) ∂P ≤ Real.exp ((#s : ℝ) * h ^ 2 * L ^ 2 / 2) := by
  calc
    ∫ ω, Real.cosh (h * ‖∑ i ∈ s, X i ω‖) ∂P ≤ Real.cosh (h * L) ^ #s :=
      h_indep.integral_cosh_mul_norm_sum_le_cosh_pow h_meas h_mean h_bound hL hh
    _ ≤ Real.exp ((h * L) ^ 2 / 2) ^ #s :=
      pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq (h * L)) #s
    _ = Real.exp ((#s : ℝ) * h ^ 2 * L ^ 2 / 2) := by
      rw [← Real.exp_natCast_mul]; congr 1; ring

/-- **Hyperbolic cosine MGF bound for independent bounded Hilbert-space sums** (Pinelis 1992;
Pinelis 1994, Theorem 3.5): if `(Y i)_{i ∈ ι}` are mutually independent random vectors in a
separable real Hilbert space `H` with `∫ ω, Y i ω ∂P = 0` and `‖Y i ω‖ ≤ d i` almost surely
(`0 ≤ d i`) for all `i ∈ s`, then for every `lam : ℝ`, `ω ↦ Real.cosh (lam * ‖∑ i ∈ s, Y i ω‖)`
is `P`-integrable and satisfies
`∫ ω, Real.cosh (lam * ‖∑ i ∈ s, Y i ω‖) ∂P ≤ Real.exp ((lam ^ 2 / 2) * ∑ i ∈ s, d i ^ 2)`. -/
theorem iIndepFun.integral_cosh_norm_sum_le_of_norm_le
    {Ω ι H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} {Y : ι → Ω → H} {s : Finset ι} {d : ι → ℝ}
    (h_indep : iIndepFun Y P) (h_meas : ∀ i ∈ s, AEStronglyMeasurable (Y i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, Y i ω ∂P = 0)
    (hd_nonneg : ∀ i ∈ s, 0 ≤ d i)
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖Y i ω‖ ≤ d i) (lam : ℝ) :
    Integrable (fun ω ↦ Real.cosh (lam * ‖∑ i ∈ s, Y i ω‖)) P ∧
      ∫ ω, Real.cosh (lam * ‖∑ i ∈ s, Y i ω‖) ∂P ≤
        Real.exp ((lam ^ 2 / 2) * ∑ i ∈ s, d i ^ 2) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  classical
  have hS_meas : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s, Y i ω) P :=
    (Finset.aestronglyMeasurable_sum s h_meas).congr
      (Eventually.of_forall fun ω ↦ Finset.sum_apply ω s Y)
  have h_int : Integrable (fun ω ↦ Real.cosh (lam * ‖∑ i ∈ s, Y i ω‖)) P := by
    simpa using integrable_cosh_mul_norm_add hS_meas (ae_norm_sum_le_sum h_bound) 0 lam
  refine ⟨h_int, ?_⟩
  let Y' : ι → Ω → H := fun i ω ↦ if i ∈ s then Y i ω else 0
  have hY'_eq {i : ι} (hi : i ∈ s) : Y' i = Y i := by ext ω; simp [Y', hi]
  have h_indep' : iIndepFun Y' P := by
    refine h_indep.comp (fun i x ↦ if i ∈ s then x else 0) (fun i ↦ ?_)
    split_ifs <;> fun_prop
  have h_meas' : ∀ i, AEMeasurable (Y' i) P := by
    intro i
    by_cases hi : i ∈ s
    · simpa [Y', hi] using (h_meas i hi).aemeasurable
    · simp [Y', hi]
  have h_sum_eq (ω : Ω) : ∑ i ∈ s, Y i ω = ∑ i ∈ s, Y' i ω :=
    Finset.sum_congr rfl fun i hi ↦ (congr_fun (hY'_eq hi) ω).symm
  have h_abs_eq (ω : Ω) :
      Real.cosh (lam * ‖∑ i ∈ s, Y i ω‖) = Real.cosh (|lam| * ‖∑ i ∈ s, Y' i ω‖) := by
    rw [← Real.cosh_abs (lam * ‖∑ i ∈ s, Y i ω‖), abs_mul, abs_of_nonneg (norm_nonneg _),
      h_sum_eq]
  simp_rw [h_abs_eq]
  have h_prod := integral_cosh_mul_norm_sum_le_prod_of_step h_indep' h_meas' (d := d) (h := |lam|)
    (fun i hi ↦ by simpa [hY'_eq hi] using h_bound i hi)
    (B := fun i ↦ Real.cosh (|lam| * d i)) (fun _ _ ↦ (Real.cosh_pos _).le)
    (fun i hi x ↦ integral_cosh_mul_norm_add_le_cosh_mul (h_meas' i).aestronglyMeasurable
      (by simpa [hY'_eq hi] using h_mean i hi)
      (by simpa [hY'_eq hi] using h_bound i hi) (hd_nonneg i hi) x (abs_nonneg lam))
  refine h_prod.trans ?_
  calc
    ∏ i ∈ s, Real.cosh (|lam| * d i) ≤ ∏ i ∈ s, Real.exp ((|lam| * d i) ^ 2 / 2) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ (Real.cosh_pos _).le)
        fun i _ ↦ Real.cosh_le_exp_half_sq (|lam| * d i)
    _ = Real.exp (∑ i ∈ s, (|lam| * d i) ^ 2 / 2) := (Real.exp_sum s _).symm
    _ = Real.exp ((lam ^ 2 / 2) * ∑ i ∈ s, d i ^ 2) := by
      congr 1; simp_rw [mul_pow, sq_abs, ← Finset.sum_div, ← Finset.mul_sum]; ring

/-- **Pinelis–Hoeffding exponential tail inequality in Hilbert spaces (closed threshold).**
For mutually independent zero-mean random vectors `(Y i)_{i ∈ s}` in a separable real Hilbert space
`H` satisfying `‖Y i ω‖ ≤ d i` almost surely, if `0 < ∑ i ∈ s, d i ^ 2` and `0 ≤ t`, then
`P.real {ω | t ≤ ‖∑ i ∈ s, Y i ω‖} ≤ 2 * Real.exp (-t ^ 2 / (2 * ∑ i ∈ s, d i ^ 2))`. -/
theorem iIndepFun.measureReal_norm_sum_ge_le_of_norm_le
    {Ω ι H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} {Y : ι → Ω → H} {s : Finset ι} {d : ι → ℝ} {t : ℝ}
    (h_indep : iIndepFun Y P) (h_meas : ∀ i ∈ s, AEStronglyMeasurable (Y i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, Y i ω ∂P = 0)
    (hd_nonneg : ∀ i ∈ s, 0 ≤ d i)
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖Y i ω‖ ≤ d i)
    (hd_pos : 0 < ∑ i ∈ s, d i ^ 2) (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖∑ i ∈ s, Y i ω‖} ≤
      2 * Real.exp (-t ^ 2 / (2 * ∑ i ∈ s, d i ^ 2)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let V : ℝ := ∑ i ∈ s, d i ^ 2
  let h : ℝ := t / V
  have hh : 0 ≤ h := div_nonneg ht hd_pos.le
  calc
    P.real {ω | t ≤ ‖∑ i ∈ s, Y i ω‖} ≤
        2 * Real.exp (-h * t) * ∫ ω, Real.cosh (h * ‖∑ i ∈ s, Y i ω‖) ∂P :=
      measureReal_norm_sum_ge_le_two_mul_exp_mul_integral_cosh h_meas h_bound t hh
    _ ≤ 2 * Real.exp (-h * t) * Real.exp ((h ^ 2 / 2) * V) :=
      mul_le_mul_of_nonneg_left
        (h_indep.integral_cosh_norm_sum_le_of_norm_le h_meas h_mean hd_nonneg h_bound h).2
        (by positivity)
    _ = 2 * Real.exp (-t ^ 2 / (2 * ∑ i ∈ s, d i ^ 2)) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2
      dsimp [h, V]; field_simp [hd_pos.ne']; ring

/-- **Pinelis–Hoeffding exponential tail inequality in Hilbert spaces (strict threshold).**
For mutually independent zero-mean random vectors `(Y i)_{i ∈ s}` in a separable real Hilbert space
`H` satisfying `‖Y i ω‖ ≤ d i` almost surely, if `0 < ∑ i ∈ s, d i ^ 2` and `0 ≤ t`, then
`P.real {ω | t < ‖∑ i ∈ s, Y i ω‖} ≤ 2 * Real.exp (-t ^ 2 / (2 * ∑ i ∈ s, d i ^ 2))`. -/
theorem iIndepFun.measureReal_norm_sum_gt_le_of_norm_le
    {Ω ι H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} {Y : ι → Ω → H} {s : Finset ι} {d : ι → ℝ} {t : ℝ}
    (h_indep : iIndepFun Y P) (h_meas : ∀ i ∈ s, AEStronglyMeasurable (Y i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, Y i ω ∂P = 0)
    (hd_nonneg : ∀ i ∈ s, 0 ≤ d i)
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖Y i ω‖ ≤ d i)
    (hd_pos : 0 < ∑ i ∈ s, d i ^ 2) (ht : 0 ≤ t) :
    P.real {ω | t < ‖∑ i ∈ s, Y i ω‖} ≤
      2 * Real.exp (-t ^ 2 / (2 * ∑ i ∈ s, d i ^ 2)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have h_sub : {ω | t < ‖∑ i ∈ s, Y i ω‖} ⊆ {ω | t ≤ ‖∑ i ∈ s, Y i ω‖} :=
    fun _ (hω : t < _) ↦ le_of_lt hω
  exact (measureReal_mono h_sub).trans
    (h_indep.measureReal_norm_sum_ge_le_of_norm_le h_meas h_mean hd_nonneg h_bound hd_pos ht)

/-- **Hilbert-space Hoeffding inequality for sums** (Pinelis 1994, Theorem 3.5): for mutually
independent zero-mean random vectors `X i` (`i ∈ s`, `s.Nonempty`) in a separable real Hilbert
space with `‖X i‖ ≤ L` a.s. (`0 < L`) and `0 ≤ t`,
`P.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤ 2 * exp (-t ^ 2 / (2 * (#s : ℝ) * L ^ 2))`. -/
theorem iIndepFun.measureReal_norm_sum_ge_le_hoeffding {X : ι → Ω → E}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι}
    (hs : s.Nonempty) {L t : ℝ} (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ L) (hL : 0 < L) (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      2 * Real.exp (-t ^ 2 / (2 * (#s : ℝ) * L ^ 2)) := by
  have hs_pos : 0 < (#s : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hd_pos : 0 < ∑ _i ∈ s, L ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]; positivity
  refine (h_indep.measureReal_norm_sum_ge_le_of_norm_le
    (fun i _ ↦ (h_meas i).aestronglyMeasurable) h_mean (fun _ _ ↦ hL.le) h_bound hd_pos ht
    ).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]; ring_nf

/-- **Hilbert-space Hoeffding inequality for empirical averages** (Pinelis 1994, Theorem 3.5):
for `0 < n` mutually independent zero-mean random vectors `X : Fin n → Ω → E` in a separable real
Hilbert space with `‖X i‖ ≤ L` a.s. (`0 < L`) and `0 ≤ t`,
`P.real {ω | t ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖} ≤ 2 * exp (-(n : ℝ) * t ^ 2 / (2 * L ^ 2))`. -/
theorem iIndepFun.measureReal_norm_average_ge_le_hoeffding {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → E} (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P)
    {L t : ℝ} (h_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (h_bound : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ L) (hL : 0 < L) (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖} ≤
      2 * Real.exp (-(n : ℝ) * t ^ 2 / (2 * L ^ 2)) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hset : {ω | t ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖} =
      {ω | (n : ℝ) * t ≤ ‖∑ i : Fin n, X i ω‖} := by
    ext ω
    simp only [Set.mem_ofPred, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn_pos), inv_mul_eq_div, le_div_iff₀ hn_pos, mul_comm t]
  rw [hset]
  refine (h_indep.measureReal_norm_sum_ge_le_hoeffding h_meas huniv (fun i _ ↦ h_mean i)
    (fun i _ ↦ h_bound i) hL (mul_nonneg hn_pos.le ht)).trans_eq ?_
  congr 2
  rw [Finset.card_univ, Fintype.card_fin]
  field_simp

end IndependentSumAndHoeffding

/-! ### 3. Hilbert-space Bennett and Smale–Zhou inequalities -/

section HilbertBennett

variable {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma integral_norm_sub_mean_sq_le [IsProbabilityMeasure P] {X : Ω → E}
    (hX : AEStronglyMeasurable X P) {m : E} (hmean : ∫ ω, X ω ∂P = m) {L : ℝ}
    (hbound : ∀ᵐ ω ∂P, ‖X ω‖ ≤ L) :
    ∫ ω, ‖X ω - m‖ ^ 2 ∂P ≤ ∫ ω, ‖X ω‖ ^ 2 ∂P := by
  have hX_int : Integrable X P := Integrable.of_bound hX L hbound
  have hsq_int : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P := integrable_norm_sq_of_bound hX hbound
  have hin_int : Integrable (fun ω ↦ 2 * ⟪m, X ω⟫) P :=
    ((innerSL ℝ m).integrable_comp hX_int).const_mul 2
  have h_expand (ω : Ω) : ‖X ω - m‖ ^ 2 = (‖X ω‖ ^ 2 - 2 * ⟪m, X ω⟫) + ‖m‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have h_in_eq : ∫ ω, 2 * ⟪m, X ω⟫ ∂P = 2 * ‖m‖ ^ 2 := by
    calc
      ∫ ω, 2 * ⟪m, X ω⟫ ∂P = 2 * ∫ ω, innerSL ℝ m (X ω) ∂P := integral_const_mul 2 _
      _ = 2 * innerSL ℝ m (∫ ω, X ω ∂P) := by rw [(innerSL ℝ m).integral_comp_comm hX_int]
      _ = 2 * ‖m‖ ^ 2 := by simp [hmean]
  have h_eq : ∫ ω, ‖X ω - m‖ ^ 2 ∂P = (∫ ω, ‖X ω‖ ^ 2 ∂P) - ‖m‖ ^ 2 := by
    have hdiff_int : Integrable (fun ω ↦ ‖X ω‖ ^ 2 - 2 * ⟪m, X ω⟫) P := hsq_int.sub hin_int
    simp_rw [h_expand]
    rw [integral_add hdiff_int (integrable_const _),
      integral_sub hsq_int hin_int, h_in_eq, integral_const, smul_eq_mul, probReal_univ, one_mul]
    ring
  linarith [sq_nonneg ‖m‖]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- **Pinelis–Bennett `cosh` MGF bound for Hilbert-space independent sums** (Pinelis 1994,
Theorem 3.4): for mutually independent zero-mean random vectors `X i` (`i ∈ s`) with `‖X i‖ ≤ M`
a.s. (`0 < M`), `∫ ‖X i‖ ^ 2 ∂P ≤ σ ^ 2`, and `0 ≤ h`,
`∫ cosh (h * ‖∑ i ∈ s, X i ω‖) ∂P ≤ exp (((#s : ℝ) * σ ^ 2 / M ^ 2) * bennettPhi (h * M))`. -/
theorem iIndepFun.integral_cosh_mul_norm_sum_le_exp_bennettPhi {X : ι → Ω → E}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι} {M σ : ℝ}
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ M)
    (h_sq : ∀ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (hM : 0 < M) {h : ℝ} (hh : 0 ≤ h) :
    ∫ ω, Real.cosh (h * ‖∑ i ∈ s, X i ω‖) ∂P ≤
      Real.exp (((#s : ℝ) * σ ^ 2 / M ^ 2) * bennettPhi (h * M)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  refine (h_indep.integral_cosh_mul_norm_sum_le_exp_sum h_meas h_mean h_bound hh).trans ?_
  rw [Real.exp_le_exp]
  have h_term (i : ι) (hi : i ∈ s) :
      ∫ ω, (Real.exp (h * ‖X i ω‖) - 1 - h * ‖X i ω‖) ∂P ≤
        (σ ^ 2 / M ^ 2) * bennettPhi (h * M) := by
    have h_int_lhs : Integrable (fun ω ↦ Real.exp (h * ‖X i ω‖) - 1 - h * ‖X i ω‖) P := by
      have h1 := integrable_exp_sub_mul_norm (h_meas i).aestronglyMeasurable (h_bound i hi) h
      have h_eq : (fun ω ↦ Real.exp (h * ‖X i ω‖) - 1 - h * ‖X i ω‖) =
          fun ω ↦ (Real.exp (h * ‖X i ω‖) - h * ‖X i ω‖) - 1 := by ext; ring
      rw [h_eq]; exact h1.sub (integrable_const 1)
    have h_int_sq := integrable_norm_sq_of_bound (h_meas i).aestronglyMeasurable (h_bound i hi)
    have hc_nonneg : 0 ≤ bennettPhi (h * M) / M ^ 2 :=
      div_nonneg (bennettPhi_nonneg _) (sq_nonneg M)
    calc
      ∫ ω, (Real.exp (h * ‖X i ω‖) - 1 - h * ‖X i ω‖) ∂P ≤
          ∫ ω, (bennettPhi (h * M) / M ^ 2) * ‖X i ω‖ ^ 2 ∂P := by
        refine integral_mono_ae h_int_lhs (h_int_sq.const_mul _) ?_
        filter_upwards [h_bound i hi] with ω hω
        have hphi := bennettPhi_mul_le_div_sq_mul_bennettPhi hM hh hω
        rw [bennettPhi_def] at hphi
        exact hphi.trans_eq (by ring)
      _ = (bennettPhi (h * M) / M ^ 2) * ∫ ω, ‖X i ω‖ ^ 2 ∂P := integral_const_mul _ _
      _ ≤ (bennettPhi (h * M) / M ^ 2) * σ ^ 2 :=
        mul_le_mul_of_nonneg_left (h_sq i hi) hc_nonneg
      _ = (σ ^ 2 / M ^ 2) * bennettPhi (h * M) := by ring
  calc
    ∑ i ∈ s, ∫ ω, (Real.exp (h * ‖X i ω‖) - 1 - h * ‖X i ω‖) ∂P ≤
        ∑ _i ∈ s, (σ ^ 2 / M ^ 2) * bennettPhi (h * M) := Finset.sum_le_sum h_term
    _ = ((#s : ℝ) * σ ^ 2 / M ^ 2) * bennettPhi (h * M) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Hilbert-space Bennett inequality in `bennettRate` form** (Pinelis 1994, Theorem 3.4): for
mutually independent zero-mean random vectors `X i` (`i ∈ s`, `s.Nonempty`) in a separable real
Hilbert space with `‖X i‖ ≤ M` a.s. (`0 < M`), `∫ ‖X i‖ ^ 2 ∂P ≤ σ ^ 2` (`0 < σ`), and `0 ≤ ε`,
`P.real {ω | ε ≤ ‖∑ i ∈ s, X i ω‖} ≤`
`2 * exp (-((#s : ℝ) * σ ^ 2 / M ^ 2) * bennettRate (M * ε / ((#s : ℝ) * σ ^ 2)))`. -/
theorem iIndepFun.measureReal_norm_sum_ge_le_bennettRate {X : ι → Ω → E}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι}
    (hs : s.Nonempty) {M σ ε : ℝ} (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ M)
    (h_sq : ∀ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (hM : 0 < M) (hσ : 0 < σ) (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ ‖∑ i ∈ s, X i ω‖} ≤
      2 * Real.exp (-((#s : ℝ) * σ ^ 2 / M ^ 2) *
        bennettRate (M * ε / ((#s : ℝ) * σ ^ 2))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hs_pos : 0 < (#s : ℝ) := Nat.cast_pos.mpr hs.card_pos
  let V : ℝ := (#s : ℝ) * σ ^ 2
  have hV : 0 < V := by positivity
  let u : ℝ := M * ε / V
  have hu : 0 ≤ u := by positivity
  let h : ℝ := Real.log (1 + u) / M
  have hh : 0 ≤ h := div_nonneg (Real.log_nonneg (by linarith)) hM.le
  have hhM : h * M = Real.log (1 + u) := div_mul_cancel₀ _ hM.ne'
  calc
    P.real {ω | ε ≤ ‖∑ i ∈ s, X i ω‖} ≤
        2 * Real.exp (-h * ε) * ∫ ω, Real.cosh (h * ‖∑ i ∈ s, X i ω‖) ∂P :=
      measureReal_norm_sum_ge_le_two_mul_exp_mul_integral_cosh
        (fun i _ ↦ (h_meas i).aestronglyMeasurable) h_bound ε hh
    _ ≤ 2 * Real.exp (-h * ε) * Real.exp ((V / M ^ 2) * bennettPhi (h * M)) :=
      mul_le_mul_of_nonneg_left
        (h_indep.integral_cosh_mul_norm_sum_le_exp_bennettPhi h_meas h_mean h_bound h_sq hM hh)
        (by positivity)
    _ = 2 * Real.exp (-(V / M ^ 2) * bennettRate u) := by
      rw [mul_assoc, ← Real.exp_add, hhM, ← mul_sub_bennettPhi_log_one_add (by linarith : -1 < u)]
      congr 2; dsimp [h, u]; field_simp [hM.ne', hV.ne']; ring

/-- **Zero-mean Hilbert-space Bennett confidence bound for sums** (Pinelis 1994, Theorem 3.4;
Smale–Zhou 2007, Lemma 2): for `0 < n` mutually independent zero-mean random vectors
`Y : Fin n → Ω → E` with `‖Y i‖ ≤ M` a.s. (`0 ≤ M`), `∫ ‖Y i‖ ^ 2 ∂P ≤ σ ^ 2` (`0 ≤ σ`), and
`δ ∈ (0, 1)`,
`P.real {ω | M * log (2 / δ) + √(2 * n * σ ^ 2 * log (2 / δ)) < ‖∑ i, Y i ω‖} ≤ δ`. -/
theorem iIndepFun.measureReal_norm_sum_gt_le_bennett {n : ℕ} (hn : 0 < n)
    {Y : Fin n → Ω → E} (h_indep : iIndepFun Y P) (h_meas : ∀ i, AEMeasurable (Y i) P)
    {M σ δ : ℝ} (h_mean : ∀ i, ∫ ω, Y i ω ∂P = 0)
    (h_bound : ∀ i, ∀ᵐ ω ∂P, ‖Y i ω‖ ≤ M)
    (h_sq : ∀ i, ∫ ω, ‖Y i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (hM : 0 ≤ M) (hσ : 0 ≤ σ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    P.real {ω | M * Real.log (2 / δ) + √(2 * (n : ℝ) * σ ^ 2 * Real.log (2 / δ)) <
      ‖∑ i : Fin n, Y i ω‖} ≤ δ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let K : ℝ := Real.log (2 / δ)
  have hK : 0 < K := Real.log_pos (by rw [one_lt_div hδ₀]; linarith)
  let ε : ℝ := M * K + √(2 * (n : ℝ) * σ ^ 2 * K)
  have hε : 0 ≤ ε := add_nonneg (mul_nonneg hM hK.le) (Real.sqrt_nonneg _)
  by_cases h_deg : M = 0 ∨ σ = 0
  · have h_zero_ae : ∀ i : Fin n, ∀ᵐ ω ∂P, Y i ω = 0 := by
      intro i
      rcases h_deg with rfl | rfl
      · filter_upwards [h_bound i] with ω hω using norm_le_zero_iff.mp hω
      · have hint := integrable_norm_sq_of_bound (h_meas i).aestronglyMeasurable (h_bound i)
        have h0_le : 0 ≤ ∫ ω, ‖Y i ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
        have h_le0 : ∫ ω, ‖Y i ω‖ ^ 2 ∂P ≤ 0 := by simpa using h_sq i
        have h_ae0 := (integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun _ ↦ sq_nonneg _) hint).mp (le_antisymm h_le0 h0_le)
        filter_upwards [h_ae0] with ω hω using norm_eq_zero.mp (sq_eq_zero_iff.mp hω)
    have h_all : ∀ᵐ ω ∂P, ∀ i : Fin n, Y i ω = 0 := eventually_all.mpr h_zero_ae
    have h_sub : {ω | ε < ‖∑ i : Fin n, Y i ω‖} ⊆ {ω | ¬ ∀ i : Fin n, Y i ω = 0} := by
      intro ω (hω : ε < _) (hall : ∀ i : Fin n, Y i ω = 0)
      simp only [hall, Finset.sum_const_zero, norm_zero] at hω
      linarith
    have h_null : P {ω | ε < ‖∑ i : Fin n, Y i ω‖} = 0 :=
      measure_mono_null h_sub (ae_iff.mp h_all)
    rw [Measure.real, h_null, ENNReal.toReal_zero]
    exact hδ₀.le
  · push Not at h_deg
    rcases h_deg with ⟨hM_ne, hσ_ne⟩
    have hM_pos : 0 < M := lt_of_le_of_ne hM hM_ne.symm
    have hσ_pos : 0 < σ := lt_of_le_of_ne hσ hσ_ne.symm
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let V : ℝ := (n : ℝ) * σ ^ 2
    have hV_pos : 0 < V := by positivity
    let w : ℝ := M ^ 2 * K / V
    have hw_pos : 0 < w := by positivity
    let u : ℝ := M * ε / V
    have hu_nonneg : 0 ≤ u := by positivity
    have hu_eq : u = w + √(2 * w) := by
      have hsqrt_eq : M * √(2 * V * K) / V = √(2 * w) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ M * √(2 * V * K) / V)]
        congr 1
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * V * K)]
        dsimp [w]; field_simp [hV_pos.ne']
      calc
        u = M ^ 2 * K / V + M * √(2 * V * K) / V := by dsimp [u, ε, V]; ring
        _ = w + √(2 * w) := by rw [hsqrt_eq]
    have h_rate_ge : w ≤ bennettRate u := by
      have h12u : 1 + 2 * u = (1 + √(2 * w)) ^ 2 := by
        rw [hu_eq]
        have hsq : √(2 * w) ^ 2 = 2 * w := Real.sq_sqrt (by positivity)
        linarith
      have h_sub : 1 + u - √(1 + 2 * u) = w := by
        rw [h12u, Real.sqrt_sq (by positivity : 0 ≤ 1 + √(2 * w)), hu_eq]; ring
      linarith [sub_sqrt_le_bennettRate hu_nonneg]
    have h_exp_le : -((V / M ^ 2) * bennettRate u) ≤ -K := by
      have h_mul := mul_le_mul_of_nonneg_left h_rate_ge (by positivity : 0 ≤ V / M ^ 2)
      have hVw : (V / M ^ 2) * w = K := by dsimp [w]; field_simp [hM_pos.ne', hV_pos.ne']
      linarith
    calc
      P.real {ω | ε < ‖∑ i : Fin n, Y i ω‖} ≤ P.real {ω | ε ≤ ‖∑ i : Fin n, Y i ω‖} :=
        measureReal_mono fun _ (hω : ε < _) ↦ le_of_lt hω
      _ ≤ 2 * Real.exp (-(V / M ^ 2) * bennettRate u) := by
        simpa [V, u, Fintype.card_fin] using
          h_indep.measureReal_norm_sum_ge_le_bennettRate h_meas huniv (fun i _ ↦ h_mean i)
            (fun i _ ↦ h_bound i) (fun i _ ↦ h_sq i) hM_pos hσ_pos hε
      _ ≤ 2 * Real.exp (-K) := by
        rw [neg_mul]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_exp_le) (by positivity)
      _ = δ := by
        dsimp [K]
        rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ₀), inv_div]
        ring

/-- **Pinelis–Smale–Zhou Hilbert-space Bennett inequality for empirical averages**
(Pinelis 1994, Theorem 3.4; Smale–Zhou 2007, Lemma 2): for `0 < n` mutually independent random
vectors `X : Fin n → Ω → E` in a separable real Hilbert space with common Bochner mean `m`,
`‖X i‖ ≤ L` a.s. (`0 ≤ L`), `∫ ‖X i‖ ^ 2 ∂P ≤ σ ^ 2` (`0 ≤ σ`), and `δ ∈ (0, 1)`,
`P.real {ω | 2 * L * log (2 / δ) / n + √(2 * σ ^ 2 * log (2 / δ) / n) <`
`  ‖(n : ℝ)⁻¹ • (∑ i, X i ω) - m‖} ≤ δ`. -/
theorem iIndepFun.measureReal_norm_average_sub_mean_gt_le_bennett {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → E} (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P)
    {m : E} {L σ δ : ℝ} (h_mean : ∀ i, ∫ ω, X i ω ∂P = m)
    (h_bound : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ L)
    (h_sq : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (hL : 0 ≤ L) (hσ : 0 ≤ σ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    P.real {ω | 2 * L * Real.log (2 / δ) / n + √(2 * σ ^ 2 * Real.log (2 / δ) / n) <
      ‖(n : ℝ)⁻¹ • (∑ i : Fin n, X i ω) - m‖} ≤ δ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let Y : Fin n → Ω → E := fun i ω ↦ X i ω - m
  have hY_indep : iIndepFun Y P :=
    h_indep.comp (fun _ x ↦ x - m) (fun _ ↦ measurable_id.sub measurable_const)
  have hY_meas (i : Fin n) : AEMeasurable (Y i) P :=
    (measurable_id.sub measurable_const).comp_aemeasurable (h_meas i)
  have hm_norm : ‖m‖ ≤ L := by
    let i₀ : Fin n := ⟨0, hn⟩
    have hX₀_int : Integrable (X i₀) P :=
      Integrable.of_bound (h_meas i₀).aestronglyMeasurable L (h_bound i₀)
    calc
      ‖m‖ = ‖∫ ω, X i₀ ω ∂P‖ := by rw [h_mean i₀]
      _ ≤ ∫ ω, ‖X i₀ ω‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ _ω, L ∂P := integral_mono_ae hX₀_int.norm (integrable_const L) (h_bound i₀)
      _ = L := by rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hY_mean (i : Fin n) : ∫ ω, Y i ω ∂P = 0 := by
    have hXi_int : Integrable (X i) P :=
      Integrable.of_bound (h_meas i).aestronglyMeasurable L (h_bound i)
    dsimp [Y]
    rw [integral_sub hXi_int (integrable_const m), h_mean i, integral_const, probReal_univ,
      one_smul, sub_self]
  have hY_bound (i : Fin n) : ∀ᵐ ω ∂P, ‖Y i ω‖ ≤ 2 * L := by
    filter_upwards [h_bound i] with ω hω
    dsimp [Y]; linarith [norm_sub_le (X i ω) m]
  have hY_sq (i : Fin n) : ∫ ω, ‖Y i ω‖ ^ 2 ∂P ≤ σ ^ 2 :=
    (integral_norm_sub_mean_sq_le (h_meas i).aestronglyMeasurable (h_mean i) (h_bound i)).trans
      (h_sq i)
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let K : ℝ := Real.log (2 / δ)
  have h_sqrt_mul : (n : ℝ) * √(2 * σ ^ 2 * K / (n : ℝ)) = √(2 * (n : ℝ) * σ ^ 2 * K) := by
    calc
      (n : ℝ) * √(2 * σ ^ 2 * K / (n : ℝ)) =
          √((n : ℝ) ^ 2) * √(2 * σ ^ 2 * K / (n : ℝ)) := by rw [Real.sqrt_sq hn_pos.le]
      _ = √((n : ℝ) ^ 2 * (2 * σ ^ 2 * K / (n : ℝ))) := (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = √(2 * (n : ℝ) * σ ^ 2 * K) := by congr 1; field_simp
  have h_event :
      {ω | 2 * L * K / (n : ℝ) + √(2 * σ ^ 2 * K / (n : ℝ)) <
        ‖(n : ℝ)⁻¹ • (∑ i : Fin n, X i ω) - m‖} =
      {ω | (2 * L) * K + √(2 * (n : ℝ) * σ ^ 2 * K) < ‖∑ i : Fin n, Y i ω‖} := by
    ext ω
    have hsum_eq : (n : ℝ)⁻¹ • ∑ i : Fin n, Y i ω = (n : ℝ)⁻¹ • (∑ i : Fin n, X i ω) - m := by
      dsimp [Y]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ n m, smul_sub, inv_smul_smul₀ hn_pos.ne']
    have hnorm_eq : ‖(n : ℝ)⁻¹ • (∑ i : Fin n, X i ω) - m‖ =
        (n : ℝ)⁻¹ * ‖∑ i : Fin n, Y i ω‖ := by
      rw [← hsum_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    have h_lhs_mul : (2 * L * K / (n : ℝ) + √(2 * σ ^ 2 * K / (n : ℝ))) * (n : ℝ) =
        (2 * L) * K + √(2 * (n : ℝ) * σ ^ 2 * K) := by
      rw [add_mul, div_mul_cancel₀ _ hn_pos.ne', mul_comm (√_) (n : ℝ), h_sqrt_mul]
    simp only [Set.mem_ofPred, hnorm_eq, inv_mul_eq_div, lt_div_iff₀ hn_pos, h_lhs_mul]
  rw [show 2 * L * Real.log (2 / δ) / n + √(2 * σ ^ 2 * Real.log (2 / δ) / n) =
      2 * L * K / (n : ℝ) + √(2 * σ ^ 2 * K / (n : ℝ)) from rfl, h_event]
  exact hY_indep.measureReal_norm_sum_gt_le_bennett hn hY_meas hY_mean hY_bound hY_sq
    (by positivity) hσ hδ₀ hδ₁

/-- **Complementary `(1 - δ)` confidence bound for Hilbert-space empirical averages**
(Smale–Zhou 2007, Lemma 2): under the hypotheses of
`measureReal_norm_average_sub_mean_gt_le_bennett`,
`1 - δ ≤ P.real {ω | ‖(n : ℝ)⁻¹ • (∑ i, X i ω) - m‖ ≤`
`  2 * L * log (2 / δ) / n + √(2 * σ ^ 2 * log (2 / δ) / n)}`. -/
theorem iIndepFun.one_sub_le_measureReal_norm_average_sub_mean_le_bennett {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → E} (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P)
    {m : E} {L σ δ : ℝ} (h_mean : ∀ i, ∫ ω, X i ω ∂P = m)
    (h_bound : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ L)
    (h_sq : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (hL : 0 ≤ L) (hσ : 0 ≤ σ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    1 - δ ≤ P.real {ω | ‖(n : ℝ)⁻¹ • (∑ i : Fin n, X i ω) - m‖ ≤
      2 * L * Real.log (2 / δ) / n + √(2 * σ ^ 2 * Real.log (2 / δ) / n)} := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let τ : ℝ := 2 * L * Real.log (2 / δ) / n + √(2 * σ ^ 2 * Real.log (2 / δ) / n)
  let f : Ω → ℝ := fun ω ↦ ‖(n : ℝ)⁻¹ • (∑ i : Fin n, X i ω) - m‖
  have hS_meas : AEMeasurable (fun ω ↦ ∑ i : Fin n, X i ω) P :=
    (Finset.univ.aemeasurable_sum fun i _ ↦ h_meas i).congr
      (Eventually.of_forall fun ω ↦ Finset.sum_apply ω Finset.univ X)
  have hf_meas : AEMeasurable f P :=
    (by fun_prop : Continuous fun x : E ↦ ‖(n : ℝ)⁻¹ • x - m‖).measurable.comp_aemeasurable
      hS_meas
  have hA_null : NullMeasurableSet {ω | f ω ≤ τ} P := hf_meas.nullMeasurable measurableSet_Iic
  have hcompl : ({ω | f ω ≤ τ} : Set Ω)ᶜ = {ω | τ < f ω} := by ext ω; simp
  have h_eq : P.real {ω | τ < f ω} = 1 - P.real {ω | f ω ≤ τ} := by
    rw [← hcompl, probReal_compl_eq_one_sub₀ hA_null]
  have h_gt : P.real {ω | τ < f ω} ≤ δ :=
    h_indep.measureReal_norm_average_sub_mean_gt_le_bennett hn h_meas h_mean h_bound h_sq
      hL hσ hδ₀ hδ₁
  linarith

end HilbertBennett

/-! ### 4. Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityWitness

/- **Non-vacuity witness for the Pinelis Hoeffding and Bennett Hilbert-space inequalities**: on
the nontrivial real Hilbert space `EuclideanSpace ℝ (Fin 2)` under the product of two independent
Rademacher laws, the Rademacher-scaled orthonormal basis vectors `ω ↦ ω i • eᵢ` are mutually
independent, centered, unit-norm a.s., satisfy both the Hilbert-space Hoeffding empirical average
bound with strictly nontrivial right-hand side `2 * exp (-4) < 1` at `t = 2` and the
Pinelis–Smale–Zhou `(1 - δ)` confidence bound at `δ = 1 / 2`. -/
private theorem exists_nontrivial_hilbertPinelis_witness :
    ∃ (P : Measure (Fin 2 → ℝ))
      (X : Fin 2 → (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)),
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ IsProbabilityMeasure P ∧
        iIndepFun X P ∧ (∀ i, AEMeasurable (X i) P) ∧
        (∀ i, ∫ ω, X i ω ∂P = 0) ∧ (∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ (1 : ℝ)) ∧
        (∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ (1 : ℝ) ^ 2) ∧
        P.real {ω | (2 : ℝ) ≤ ‖(2 : ℝ)⁻¹ • ∑ i : Fin 2, X i ω‖} ≤ 2 * Real.exp (-4) ∧
        2 * Real.exp (-4 : ℝ) < 1 ∧
        (1 : ℝ) / 2 ≤ P.real {ω | ‖(2 : ℝ)⁻¹ • (∑ i : Fin 2, X i ω) - 0‖ ≤
          2 * 1 * Real.log (2 / (1 / 2)) / 2 + √(2 * 1 ^ 2 * Real.log (2 / (1 / 2)) / 2)} := by
  let P : Measure (Fin 2 → ℝ) :=
    Measure.pi (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let X : Fin 2 → (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ ω i • e i
  have hcoord_cont (i : Fin 2) : Continuous (fun r : ℝ ↦ r • e i) :=
    continuous_id.smul continuous_const
  have h_indep : iIndepFun X P :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)
      (X := fun i r ↦ r • e i) (fun i ↦ (hcoord_cont i).measurable.aemeasurable)
  have h_meas (i : Fin 2) : AEMeasurable (X i) P :=
    ((hcoord_cont i).comp (continuous_apply i)).measurable.aemeasurable
  have h_eval (i : Fin 2) :
      MeasurePreserving (fun ω : Fin 2 → ℝ ↦ ω i) P TauCeti.Probability.rademacherMeasure :=
    measurePreserving_eval (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) i
  have h_mean (i : Fin 2) : ∫ ω, X i ω ∂P = 0 := by
    have h_int : ∫ ω, ω i • e i ∂P = ∫ r, r • e i ∂TauCeti.Probability.rademacherMeasure := by
      rw [← (h_eval i).map_eq,
        integral_map (h_eval i).measurable.aemeasurable (hcoord_cont i).aestronglyMeasurable]
    rw [show ∫ ω, X i ω ∂P = ∫ ω, ω i • e i ∂P from rfl, h_int,
      TauCeti.Probability.integral_rademacherMeasure]; simp
  have h_ae_abs (i : Fin 2) : ∀ᵐ ω ∂P, |ω i| = 1 := by
    filter_upwards [(h_eval i).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (μ := TauCeti.Probability.rademacherMeasure) (ε := id) Measure.map_id)] with ω hω
    rcases hω with h | h <;> simp [show ω i = _ from h]
  have h_bound (i : Fin 2) : ∀ᵐ ω ∂P, ‖X i ω‖ ≤ (1 : ℝ) := by
    filter_upwards [h_ae_abs i] with ω hω; simp [X, e, norm_smul, hω]
  have h_sq (i : Fin 2) : ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ (1 : ℝ) ^ 2 := by
    have h_ae : (fun ω ↦ ‖X i ω‖ ^ 2) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      filter_upwards [h_ae_abs i] with ω hω; simp [X, e, norm_smul, hω]
    rw [integral_congr_ae h_ae, integral_const, smul_eq_mul, probReal_univ]; norm_num
  have h_hoeff : P.real {ω | (2 : ℝ) ≤ ‖(2 : ℝ)⁻¹ • ∑ i : Fin 2, X i ω‖} ≤ 2 * Real.exp (-4) := by
    have h := h_indep.measureReal_norm_average_ge_le_hoeffding (by decide : 0 < 2) h_meas
      h_mean h_bound (by norm_num) (t := 2) (by norm_num)
    exact h.trans_eq (by norm_num)
  have h_lt_one : 2 * Real.exp (-4 : ℝ) < 1 := by
    rw [Real.exp_neg]
    have hexp_pos : 0 < Real.exp (4 : ℝ) := Real.exp_pos 4
    exact (mul_inv_lt_iff₀ hexp_pos).mpr (by linarith [Real.add_one_le_exp (4 : ℝ)])
  have h_benn : (1 : ℝ) / 2 ≤ P.real {ω | ‖(2 : ℝ)⁻¹ • (∑ i : Fin 2, X i ω) - 0‖ ≤
      2 * 1 * Real.log (2 / (1 / 2)) / 2 + √(2 * 1 ^ 2 * Real.log (2 / (1 / 2)) / 2)} := by
    have h := h_indep.one_sub_le_measureReal_norm_average_sub_mean_le_bennett (by decide : 0 < 2)
      h_meas (m := 0) (L := 1) (σ := 1) (δ := 1 / 2) h_mean h_bound h_sq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show ((2 : ℕ) : ℝ) = 2 by norm_num]
  exact ⟨P, X, inferInstance, inferInstance, h_indep, h_meas, h_mean, h_bound, h_sq, h_hoeff,
    h_lt_one, h_benn⟩

end NonVacuityWitness

end ProbabilityTheory
