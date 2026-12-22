module

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex

/-!
# Online Projected Gradient Descent in Hilbert Spaces and on the Probability Simplex

Standard-axiom online projected gradient descent (OGD) in real Hilbert spaces, reusing
`Optimization.metricProj`, `Optimization.inner_sub_metricProj_le_zero`,
`Optimization.erealSubdifferential`, and `Optimization.stdSimplex`: Zinkevich's OGD iterate
sequence (`timeVaryingOgdIterate`), Pythagorean projection contraction
(`norm_metricProj_sub_sq_add_le`), one-step squared-distance and inner-product bounds, general
time-varying antitone step-size regret bounds for linear and convex losses (including an
`erealSubdifferential` specialization), explicit `O(√n)` regret bounds for `η t = c / √(t + 1)`
with optimal step-size calibration, Hilbert geometry and `O(√n)` regret on the standard probability
simplex `stdSimplex`, and a concrete two-dimensional OGD witness.

## Main declarations

- OGD iterates & contraction: `Optimization.timeVaryingOgdIterate`,
  `Optimization.timeVaryingOgdIterate_def`, `Optimization.timeVaryingOgdIterate_zero`,
  `Optimization.timeVaryingOgdIterate_succ`, `Optimization.timeVaryingOgdIterate_mem`,
  `Optimization.norm_metricProj_sub_sq_add_le`, `Optimization.norm_timeVaryingOgdIterate_sub_sq_le`,
  `Optimization.inner_timeVaryingOgdIterate_sub_le`.
- General & `O(√n)` OGD regret: `Optimization.sum_inner_timeVaryingOgdIterate_sub_le`,
  `Optimization.sum_sub_le_timeVaryingOgdIterate`,
  `Optimization.sum_sub_le_timeVaryingOgdIterate_of_erealSubdifferential`,
  `Optimization.sum_inv_sqrt_add_one_le_two_sqrt`,
  `Optimization.sum_inner_timeVaryingOgdIterate_sub_inv_sqrt_le`,
  `Optimization.sum_sub_le_timeVaryingOgdIterate_inv_sqrt`,
  `Optimization.sum_sub_le_timeVaryingOgdIterate_inv_sqrt_optimal`.
- Standard probability simplex bounds:
  `Optimization.norm_sq_le_one_of_mem_stdSimplex`,
  `Optimization.norm_sub_le_sqrt_two_of_mem_stdSimplex`,
  `Optimization.diam_stdSimplex_le`, `Optimization.sum_sub_le_timeVaryingOgdIterate_stdSimplex`
  (concrete two-dimensional OGD witness is `private`).

## References

* Shubhanshu Shekhar, Aaditya Ramdas, *Game-theoretic Formulations of Sequential Nonparametric
  One- and Two-Sample Tests*, arXiv:2112.09162 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace BigOperators
open Finset Set

namespace Optimization

section OGD

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Zinkevich's time-varying online projected gradient descent (OGD) iterate sequence on `Ω`. -/
@[expose] noncomputable def timeVaryingOgdIterate (Ω : Set H) (x₀ : H) (η : ℕ → ℝ) (g : ℕ → H) :
    ℕ → H
  | 0 => x₀
  | t + 1 => metricProj Ω (timeVaryingOgdIterate Ω x₀ η g t - η t • g t)

/-- Definitional unfolding lemma for `Optimization.timeVaryingOgdIterate`. -/
theorem timeVaryingOgdIterate_def (Ω : Set H) (x₀ : H) (η : ℕ → ℝ) (g : ℕ → H) (t : ℕ) :
    timeVaryingOgdIterate Ω x₀ η g t = match t with
      | 0 => x₀
      | k + 1 => metricProj Ω (timeVaryingOgdIterate Ω x₀ η g k - η k • g k) := by
  cases t <;> rfl

/-- Base step of `Optimization.timeVaryingOgdIterate` at `t = 0`. -/
@[simp, grind =] theorem timeVaryingOgdIterate_zero (Ω : Set H) (x₀ : H) (η : ℕ → ℝ) (g : ℕ → H) :
    timeVaryingOgdIterate Ω x₀ η g 0 = x₀ := by rfl

/-- Recursive step of `Optimization.timeVaryingOgdIterate` at `t + 1`. -/
@[simp, grind =] theorem timeVaryingOgdIterate_succ (Ω : Set H) (x₀ : H) (η : ℕ → ℝ) (g : ℕ → H)
    (t : ℕ) :
    timeVaryingOgdIterate Ω x₀ η g (t + 1) =
      metricProj Ω (timeVaryingOgdIterate Ω x₀ η g t - η t • g t) := by rfl

/-- Feasibility of all OGD iterates when `Ω` is closed, convex, and contains `x₀`. -/
theorem timeVaryingOgdIterate_mem {Ω : Set H} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω) {x₀ : H}
    (hx₀ : x₀ ∈ Ω) (η : ℕ → ℝ) (g : ℕ → H) (t : ℕ) :
    timeVaryingOgdIterate Ω x₀ η g t ∈ Ω := by
  induction t with
  | zero => exact hx₀
  | succ _ _ => exact metricProj_mem ⟨x₀, hx₀⟩ hclosed hconv _

/-- Pythagorean inequality for `Optimization.metricProj` onto a closed convex set `Ω`. -/
theorem norm_metricProj_sub_sq_add_le {Ω : Set H} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    (z : H) {y : H} (hy : y ∈ Ω) :
    ‖metricProj Ω z - y‖ ^ 2 + ‖z - metricProj Ω z‖ ^ 2 ≤ ‖z - y‖ ^ 2 := by
  set p := metricProj Ω z
  have hvi := inner_sub_metricProj_le_zero ⟨y, hy⟩ hclosed hconv z hy
  have hsq : ‖z - y‖ ^ 2 = ‖z - p‖ ^ 2 + 2 * ⟪z - p, p - y⟫_ℝ + ‖p - y‖ ^ 2 := by
    rw [show z - y = (z - p) + (p - y) by abel, norm_add_sq_real]
  have hopp : ⟪z - p, p - y⟫_ℝ = -⟪z - p, y - p⟫_ℝ := by
    rw [show p - y = -(y - p) by abel, inner_neg_right]
  linarith

/-- One-step squared-distance contraction for OGD against any `y ∈ Ω`. -/
theorem norm_timeVaryingOgdIterate_sub_sq_le {Ω : Set H} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    (x₀ : H) (η : ℕ → ℝ) (g : ℕ → H) {y : H} (hy : y ∈ Ω) (t : ℕ) :
    ‖timeVaryingOgdIterate Ω x₀ η g (t + 1) - y‖ ^ 2 ≤
      ‖timeVaryingOgdIterate Ω x₀ η g t - y‖ ^ 2 -
        2 * η t * ⟪g t, timeVaryingOgdIterate Ω x₀ η g t - y⟫_ℝ + η t ^ 2 * ‖g t‖ ^ 2 := by
  set x := timeVaryingOgdIterate Ω x₀ η g t
  have hfirm : ‖metricProj Ω (x - η t • g t) - y‖ ^ 2 ≤ ‖(x - η t • g t) - y‖ ^ 2 := by
    linarith [norm_metricProj_sub_sq_add_le hclosed hconv (x - η t • g t) hy,
      sq_nonneg ‖(x - η t • g t) - metricProj Ω (x - η t • g t)‖]
  have hexp : ‖(x - η t • g t) - y‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * η t * ⟪g t, x - y⟫_ℝ + η t ^ 2 * ‖g t‖ ^ 2 := by
    rw [show (x - η t • g t) - y = (x - y) - η t • g t by abel, norm_sub_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm]
    ring
  rw [timeVaryingOgdIterate_succ]; linarith

/-- Single-step inner-product regret bound for OGD when `0 < η t`. -/
theorem inner_timeVaryingOgdIterate_sub_le {Ω : Set H} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    (x₀ : H) {η : ℕ → ℝ} (g : ℕ → H) {y : H} (hy : y ∈ Ω) {t : ℕ} (hη : 0 < η t) :
    ⟪g t, timeVaryingOgdIterate Ω x₀ η g t - y⟫_ℝ ≤ (1 / (2 * η t)) *
      (‖timeVaryingOgdIterate Ω x₀ η g t - y‖ ^ 2 -
        ‖timeVaryingOgdIterate Ω x₀ η g (t + 1) - y‖ ^ 2) +
      (η t / 2) * ‖g t‖ ^ 2 := by
  have hstep := norm_timeVaryingOgdIterate_sub_sq_le hclosed hconv x₀ η g hy t
  have h2η : 0 < 2 * η t := by positivity
  calc ⟪g t, timeVaryingOgdIterate Ω x₀ η g t - y⟫_ℝ
      = (2 * η t * ⟪g t, timeVaryingOgdIterate Ω x₀ η g t - y⟫_ℝ) / (2 * η t) := by
          field_simp [h2η.ne']
    _ ≤ (‖timeVaryingOgdIterate Ω x₀ η g t - y‖ ^ 2 -
          ‖timeVaryingOgdIterate Ω x₀ η g (t + 1) - y‖ ^ 2 +
          η t ^ 2 * ‖g t‖ ^ 2) / (2 * η t) := div_le_div_of_nonneg_right (by linarith) h2η.le
    _ = _ := by field_simp [hη.ne']

private lemma sum_weighted_sub_succ_le {w a : ℕ → ℝ} {M : ℝ} (hw0 : 0 ≤ w 0) (hw : Monotone w)
    (ha : ∀ t, 0 ≤ a t) (haM : ∀ t, a t ≤ M) {n : ℕ} (hn : 1 ≤ n) :
    ∑ t ∈ range n, w t * (a t - a (t + 1)) ≤ w (n - 1) * M := by
  have haux : ∀ k : ℕ, 1 ≤ k →
      ∑ t ∈ range k, w t * (a t - a (t + 1)) + w (k - 1) * a k ≤ w (k - 1) * M := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base =>
      simp only [range_one, sum_singleton, Nat.sub_self, zero_add]
      linarith [mul_le_mul_of_nonneg_left (haM 0) hw0]
    | succ j _ ih =>
      rw [sum_range_succ, Nat.add_sub_cancel]
      linarith [mul_le_mul_of_nonneg_left (haM j) (sub_nonneg.mpr (hw (Nat.sub_le j 1)))]
  linarith [haux n hn, mul_nonneg (hw0.trans (hw (Nat.zero_le (n - 1)))) (ha n)]

/-- **Zinkevich's general OGD regret bound** for time-varying antitone step sizes `η : ℕ → ℝ`. -/
theorem sum_inner_timeVaryingOgdIterate_sub_le {Ω : Set H} (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {x₀ : H} (hx₀ : x₀ ∈ Ω) {D G : ℝ} (hD : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ D)
    {η : ℕ → ℝ} (hη_pos : ∀ t, 0 < η t) (hη_anti : Antitone η) {g : ℕ → H}
    (hg : ∀ t, ‖g t‖ ≤ G) {y : H} (hy : y ∈ Ω) (n : ℕ) :
    ∑ t ∈ range n, ⟪g t, timeVaryingOgdIterate Ω x₀ η g t - y⟫_ℝ ≤
      D ^ 2 / (2 * η (n - 1)) + (G ^ 2 / 2) * ∑ t ∈ range n, η t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [range_zero, sum_empty, mul_zero, add_zero]
    exact div_nonneg (sq_nonneg D) (by positivity [hη_pos 0])
  · have hsum : ∑ t ∈ range n, ⟪g t, timeVaryingOgdIterate Ω x₀ η g t - y⟫_ℝ ≤
        ∑ t ∈ range n, (1 / (2 * η t)) *
          (‖timeVaryingOgdIterate Ω x₀ η g t - y‖ ^ 2 -
            ‖timeVaryingOgdIterate Ω x₀ η g (t + 1) - y‖ ^ 2) +
        (G ^ 2 / 2) * ∑ t ∈ range n, η t := by
      rw [mul_sum, ← sum_add_distrib]; refine sum_le_sum fun t _ ↦ ?_
      linarith [inner_timeVaryingOgdIterate_sub_le hclosed hconv x₀ g hy (hη_pos t),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hg t) 2)
          (show 0 ≤ η t / 2 by positivity [hη_pos t])]
    have htele := sum_weighted_sub_succ_le (w := fun t ↦ 1 / (2 * η t))
      (a := fun t ↦ ‖timeVaryingOgdIterate Ω x₀ η g t - y‖ ^ 2) (M := D ^ 2)
      (by positivity [hη_pos 0])
      (fun _ j hij ↦ one_div_le_one_div_of_le (by positivity [hη_pos j])
        (mul_le_mul_of_nonneg_left (hη_anti hij) zero_le_two)) (fun _ ↦ sq_nonneg _)
      (fun t ↦ pow_le_pow_left₀ (norm_nonneg _)
        (hD _ (timeVaryingOgdIterate_mem hclosed hconv hx₀ η g t) y hy) 2) hn
    rw [one_div, inv_mul_eq_div] at htele; linarith

/-- **Zinkevich's OGD regret bound for convex functions**. -/
theorem sum_sub_le_timeVaryingOgdIterate {Ω : Set H} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {x₀ : H} (hx₀ : x₀ ∈ Ω) {D G : ℝ} (hD : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ D)
    {η : ℕ → ℝ} (hη_pos : ∀ t, 0 < η t) (hη_anti : Antitone η) (f : ℕ → H → ℝ) {g : ℕ → H}
    (hg : ∀ t, ‖g t‖ ≤ G) {n : ℕ} (hsub : ∀ t < n, ∀ y ∈ Ω,
      f t (timeVaryingOgdIterate Ω x₀ η g t) +
        ⟪g t, y - timeVaryingOgdIterate Ω x₀ η g t⟫_ℝ ≤ f t y)
    {y : H} (hy : y ∈ Ω) : ∑ t ∈ range n, (f t (timeVaryingOgdIterate Ω x₀ η g t) - f t y) ≤
      D ^ 2 / (2 * η (n - 1)) + (G ^ 2 / 2) * ∑ t ∈ range n, η t := by
  refine (sum_le_sum fun t ht ↦ ?_).trans
    (sum_inner_timeVaryingOgdIterate_sub_le hclosed hconv hx₀ hD hη_pos hη_anti hg hy n)
  rw [show timeVaryingOgdIterate Ω x₀ η g t - y = -(y - timeVaryingOgdIterate Ω x₀ η g t) by abel,
    inner_neg_right]
  linarith [hsub t (mem_range.mp ht) y hy]

/-- Specialization of `Optimization.sum_sub_le_timeVaryingOgdIterate` using
`Optimization.erealSubdifferential` for convex objectives plus indicator. -/
theorem sum_sub_le_timeVaryingOgdIterate_of_erealSubdifferential {Ω : Set H} (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {x₀ : H} (hx₀ : x₀ ∈ Ω) {D G : ℝ}
    (hD : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ D) {η : ℕ → ℝ} (hη_pos : ∀ t, 0 < η t)
    (hη_anti : Antitone η) (f : ℕ → H → ℝ) {g : ℕ → H} (hg : ∀ t, ‖g t‖ ≤ G) {n : ℕ}
    (hsub : ∀ t < n, g t ∈ erealSubdifferential
      (fun z ↦ (f t z : EReal) + erealIndicator Ω z) (timeVaryingOgdIterate Ω x₀ η g t))
    {y : H} (hy : y ∈ Ω) : ∑ t ∈ range n, (f t (timeVaryingOgdIterate Ω x₀ η g t) - f t y) ≤
      D ^ 2 / (2 * η (n - 1)) + (G ^ 2 / 2) * ∑ t ∈ range n, η t := by
  refine sum_sub_le_timeVaryingOgdIterate hclosed hconv hx₀ hD hη_pos hη_anti f hg
    (fun t ht z hz ↦ ?_) hy
  have hm := ((mem_erealSubdifferential_iff).mp (hsub t ht)).2.2 z
  rwa [erealIndicator_of_mem (timeVaryingOgdIterate_mem hclosed hconv hx₀ η g t),
    erealIndicator_of_mem hz, add_zero, add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff] at hm

/-- Harmonic square-root sum estimate `∑ t ∈ range n, (Real.sqrt (t + 1))⁻¹ ≤ 2 * √n`. -/
theorem sum_inv_sqrt_add_one_le_two_sqrt (n : ℕ) :
    ∑ t ∈ range n, (Real.sqrt (t + 1 : ℝ))⁻¹ ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have hk1 : (0 : ℝ) < Real.sqrt (k + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hdiff :
        (Real.sqrt (k + 1 : ℝ) - Real.sqrt k) * (Real.sqrt (k + 1 : ℝ) + Real.sqrt k) = 1 := by
      linarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1),
        Real.sq_sqrt (Nat.cast_nonneg k)]
    have hinv : (Real.sqrt (k + 1 : ℝ))⁻¹ ≤ 2 * (Real.sqrt (k + 1 : ℝ) - Real.sqrt k) := by
      rw [inv_eq_one_div, div_le_iff₀ hk1]
      nlinarith [Real.sqrt_le_sqrt (by linarith : (k : ℝ) ≤ k + 1)]
    push_cast; linarith

private lemma inv_sqrt_step_pos (c : ℝ) (hc : 0 < c) (t : ℕ) :
    0 < c / Real.sqrt (t + 1 : ℝ) := by positivity

private lemma inv_sqrt_step_antitone {c : ℝ} (hc : 0 < c) :
    Antitone (fun t : ℕ ↦ c / Real.sqrt (t + 1 : ℝ)) := fun _ _ hij ↦
  div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hij 1))

/-- **Explicit `O(√n)` OGD linear regret bound** for `η t = c / Real.sqrt (t + 1)` (`c > 0`). -/
theorem sum_inner_timeVaryingOgdIterate_sub_inv_sqrt_le {Ω : Set H} (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {x₀ : H} (hx₀ : x₀ ∈ Ω) {D G c : ℝ}
    (hD : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ D) (hc : 0 < c) {g : ℕ → H} (hg : ∀ t, ‖g t‖ ≤ G)
    {y : H} (hy : y ∈ Ω) (n : ℕ) :
    ∑ t ∈ range n,
        ⟪g t, timeVaryingOgdIterate Ω x₀ (fun t ↦ c / Real.sqrt (t + 1 : ℝ)) g t - y⟫_ℝ ≤
      (D ^ 2 / (2 * c) + c * G ^ 2) * Real.sqrt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hgen := sum_inner_timeVaryingOgdIterate_sub_le hclosed hconv hx₀ hD
      (inv_sqrt_step_pos c hc) (inv_sqrt_step_antitone hc) hg hy n
    have hterm1 : D ^ 2 / (2 * (c / Real.sqrt (((n - 1 : ℕ) : ℝ) + 1))) =
        (D ^ 2 / (2 * c)) * Real.sqrt n := by
      rw [show (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) by exact_mod_cast Nat.sub_add_cancel hn]
      field_simp [hc.ne', (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne']
    have hsum_eta : ∑ t ∈ range n, c / Real.sqrt (t + 1 : ℝ) ≤ 2 * c * Real.sqrt n := by
      simp_rw [div_eq_mul_inv, ← mul_sum]; nlinarith [sum_inv_sqrt_add_one_le_two_sqrt n]
    linarith [mul_le_mul_of_nonneg_left hsum_eta (show 0 ≤ G ^ 2 / 2 by positivity)]

/-- **Explicit `O(√n)` OGD convex-function regret bound** for `η t = c / Real.sqrt (t + 1)`. -/
theorem sum_sub_le_timeVaryingOgdIterate_inv_sqrt {Ω : Set H} (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {x₀ : H} (hx₀ : x₀ ∈ Ω) {D G c : ℝ}
    (hD : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ D) (hc : 0 < c) (f : ℕ → H → ℝ) {g : ℕ → H}
    (hg : ∀ t, ‖g t‖ ≤ G) {n : ℕ} (hsub : ∀ t < n, ∀ y ∈ Ω,
      f t (timeVaryingOgdIterate Ω x₀ (fun t ↦ c / Real.sqrt (t + 1 : ℝ)) g t) +
        ⟪g t, y - timeVaryingOgdIterate Ω x₀ (fun t ↦ c / Real.sqrt (t + 1 : ℝ)) g t⟫_ℝ ≤
          f t y)
    {y : H} (hy : y ∈ Ω) :
    ∑ t ∈ range n,
        (f t (timeVaryingOgdIterate Ω x₀ (fun t ↦ c / Real.sqrt (t + 1 : ℝ)) g t) - f t y) ≤
      (D ^ 2 / (2 * c) + c * G ^ 2) * Real.sqrt n := by
  refine (sum_le_sum fun t ht ↦ ?_).trans
    (sum_inner_timeVaryingOgdIterate_sub_inv_sqrt_le hclosed hconv hx₀ hD hc hg hy n)
  rw [show timeVaryingOgdIterate Ω x₀ (fun t ↦ c / Real.sqrt (t + 1 : ℝ)) g t - y =
    -(y - timeVaryingOgdIterate Ω x₀ (fun t ↦ c / Real.sqrt (t + 1 : ℝ)) g t) by abel,
    inner_neg_right]
  linarith [hsub t (mem_range.mp ht) y hy]

/-- Optimal `O(√n)` OGD convex-function regret bound with `c = D / (√2 * G)`. -/
theorem sum_sub_le_timeVaryingOgdIterate_inv_sqrt_optimal {Ω : Set H} (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {x₀ : H} (hx₀ : x₀ ∈ Ω) {D G : ℝ} (hD_pos : 0 < D) (hG_pos : 0 < G)
    (hD : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ D) (f : ℕ → H → ℝ) {g : ℕ → H} (hg : ∀ t, ‖g t‖ ≤ G)
    {n : ℕ} (hsub : ∀ t < n, ∀ y ∈ Ω, f t (timeVaryingOgdIterate Ω x₀
        (fun t ↦ (D / (Real.sqrt 2 * G)) / Real.sqrt (t + 1 : ℝ)) g t) +
        ⟪g t, y - timeVaryingOgdIterate Ω x₀ (fun t ↦ (D / (Real.sqrt 2 * G)) /
          Real.sqrt (t + 1 : ℝ)) g t⟫_ℝ ≤ f t y) {y : H} (hy : y ∈ Ω) :
    ∑ t ∈ range n, (f t (timeVaryingOgdIterate Ω x₀
      (fun t ↦ (D / (Real.sqrt 2 * G)) / Real.sqrt (t + 1 : ℝ)) g t) - f t y) ≤
      Real.sqrt 2 * D * G * Real.sqrt n := by
  refine (sum_sub_le_timeVaryingOgdIterate_inv_sqrt hclosed hconv hx₀ hD
    (show 0 < D / (Real.sqrt 2 * G) by positivity) f hg hsub hy).trans_eq ?_
  field_simp [hD_pos.ne', hG_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
  ring_nf; rw [Real.sq_sqrt zero_le_two]; ring

end OGD

section ProbSimplex

/-- Squared Euclidean norm bound `‖x‖ ^ 2 ≤ 1` for `x ∈ stdSimplex d`. -/
theorem norm_sq_le_one_of_mem_stdSimplex {d : Type*} [Fintype d] {x : EuclideanSpace ℝ d}
    (hx : x ∈ stdSimplex d) : ‖x‖ ^ 2 ≤ 1 := by
  rw [mem_stdSimplex_iff] at hx
  rw [PiLp.norm_sq_eq_of_L2]
  exact (sum_le_sum fun i _ ↦ by
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [hx.1 i,
      (single_le_sum (fun j _ ↦ hx.1 j) (mem_univ i)).trans_eq hx.2]).trans_eq hx.2

/-- Euclidean diameter bound on `Optimization.stdSimplex d`: `‖x - y‖ ≤ √2`. -/
theorem norm_sub_le_sqrt_two_of_mem_stdSimplex {d : Type*} [Fintype d]
    {x y : EuclideanSpace ℝ d} (hx : x ∈ stdSimplex d) (hy : y ∈ stdSimplex d) :
    ‖x - y‖ ≤ Real.sqrt 2 := by
  have hx' := mem_stdSimplex_iff.1 hx
  have hy' := mem_stdSimplex_iff.1 hy
  have hsq : ‖x - y‖ ^ 2 ≤ 2 := by
    rw [norm_sub_sq_real]
    have hinner : 0 ≤ ⟪x, y⟫_ℝ := by
      rw [PiLp.inner_apply]; exact sum_nonneg fun i _ ↦ mul_nonneg (hy'.1 i) (hx'.1 i)
    linarith [norm_sq_le_one_of_mem_stdSimplex hx, norm_sq_le_one_of_mem_stdSimplex hy]
  exact (Real.sqrt_sq (norm_nonneg (x - y))).symm.trans_le (Real.sqrt_le_sqrt hsq)

/-- Metric diameter bound `Metric.diam (stdSimplex d) ≤ √2`. -/
theorem diam_stdSimplex_le (d : Type*) [Fintype d] : Metric.diam (stdSimplex d) ≤ Real.sqrt 2 :=
  Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg 2) fun _ hx _ hy ↦
    (dist_eq_norm _ _).trans_le (norm_sub_le_sqrt_two_of_mem_stdSimplex hx hy)

/-- **OGD regret corollary on `stdSimplex d`** with `η t = c / Real.sqrt (t + 1)`. -/
theorem sum_sub_le_timeVaryingOgdIterate_stdSimplex {d : Type*} [Fintype d]
    {x₀ : EuclideanSpace ℝ d} (hx₀ : x₀ ∈ stdSimplex d) {G c : ℝ} (hc : 0 < c)
    (f : ℕ → EuclideanSpace ℝ d → ℝ) {g : ℕ → EuclideanSpace ℝ d}
    (hg : ∀ t, ‖g t‖ ≤ G) {n : ℕ} (hsub : ∀ t < n, ∀ y ∈ stdSimplex d,
      f t (timeVaryingOgdIterate (stdSimplex d) x₀ (fun t ↦ c / Real.sqrt (t + 1 : ℝ)) g t) +
        ⟪g t, y - timeVaryingOgdIterate (stdSimplex d) x₀
          (fun t ↦ c / Real.sqrt (t + 1 : ℝ)) g t⟫_ℝ ≤ f t y)
    {y : EuclideanSpace ℝ d} (hy : y ∈ stdSimplex d) :
    ∑ t ∈ range n, (f t (timeVaryingOgdIterate (stdSimplex d) x₀
        (fun t ↦ c / Real.sqrt (t + 1 : ℝ)) g t) - f t y) ≤
      (1 / c + c * G ^ 2) * Real.sqrt n := by
  refine (sum_sub_le_timeVaryingOgdIterate_inv_sqrt isClosed_stdSimplex convex_stdSimplex hx₀
    (fun _ hx _ hy ↦ norm_sub_le_sqrt_two_of_mem_stdSimplex hx hy)
    hc f hg hsub hy).trans_eq ?_
  rw [Real.sq_sqrt zero_le_two]; ring

end ProbSimplex

section Witnesses

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring

private lemma norm_fin2_unit {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ‖WithLp.toLp 2 ![a, b]‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 ![a, b]‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simpa using h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b])]

/-- Positive `O(√n)` OGD witness on `stdSimplex (Fin 2)` with linear losses `f t x = x 0`. -/
private theorem timeVaryingOgd_stdSimplex_two_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := stdSimplex (Fin 2)
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
    let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 0]
    let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ x 0
    let η : ℕ → ℝ := fun t ↦ 1 / Real.sqrt (t + 1 : ℝ)
    x₀ ∈ Ω ∧ y ∈ Ω ∧ x₀ ≠ y ∧ (∀ t, ‖g t‖ = 1) ∧
      (∀ n : ℕ,
        ∑ t ∈ range n, (f t (timeVaryingOgdIterate Ω x₀ η g t) - f t y) ≤ 2 * Real.sqrt n) := by
  intro Ω x₀ y g f η
  have hx₀ : x₀ ∈ Ω :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [x₀], by simp only [Fin.sum_univ_two]; norm_num [x₀]⟩
  have hy : y ∈ Ω :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [y], by simp only [Fin.sum_univ_two]; norm_num [y]⟩
  have hg : ∀ t, ‖g t‖ = 1 := fun _ ↦ norm_fin2_unit (by norm_num)
  refine ⟨hx₀, hy, fun h ↦ by have h0 := congrArg (fun v ↦ v 0) h; norm_num [x₀, y] at h0,
    hg, fun n ↦ ?_⟩
  linarith [sum_sub_le_timeVaryingOgdIterate_stdSimplex hx₀ (G := 1) (c := 1) one_pos f
    (fun t ↦ (hg t).le) (fun t _ z _ ↦ by
      rw [inner_fin2]
      change timeVaryingOgdIterate Ω x₀ η g t 0 + (1 * (z 0 - timeVaryingOgdIterate Ω x₀ η g t 0) +
        0 * (z 1 - timeVaryingOgdIterate Ω x₀ η g t 1)) ≤ z 0
      linarith) hy (n := n)]

end Witnesses

end Optimization
