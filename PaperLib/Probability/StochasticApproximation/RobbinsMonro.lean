module

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import PaperLib.Probability.StochasticApproximation.StepSize

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.MeasureTheory.Function.Holder

/-!
# Robbins–Monro Root-Finding and Gladyshev Convergence in Hilbert Spaces

Robbins–Monro stochastic root-finding iterations in real vector spaces and complete real inner
product spaces, establishing Gladyshev's almost-sure convergence theorem under acute-angle
coercivity and linear-growth second-moment bounds, mean-square convergence and optimal polynomial
convergence rates under strong monotonicity, and sharpness of the harmonic step-size gain
threshold:

1. **Robbins–Monro iterate recursion and algebraic API**
   (`ProbabilityTheory.robbinsMonroIter`, `ProbabilityTheory.robbinsMonroIter_def`,
   `ProbabilityTheory.robbinsMonroIter_zero`, `ProbabilityTheory.robbinsMonroIter_succ`,
   `ProbabilityTheory.robbinsMonroIter_eq_sub_sum`, `ProbabilityTheory.robbinsMonroIter_succ_sub`):
   recursive trajectory `x_{n+1} = x_n - a_n • (H x_n + ξ_n)` in any real module `E`, telescoped
   partial-sum expansion, and centered one-step error decomposition around `xStar`.
2. **Gladyshev–Robbins–Monro almost-sure convergence in Hilbert spaces**
   (`ProbabilityTheory.stronglyAdapted_and_memLp_two_robbinsMonroIter`,
   `ProbabilityTheory.gladyshev_robbinsMonro_ae_tendsto`,
   `ProbabilityTheory.robbinsMonro_ae_tendsto_of_stronglyMonotone`,
   `ProbabilityTheory.robbinsMonro_ae_tendsto_of_lipschitzWith_stronglyMonotone`):
   `L^2` adaptedness, almost-sure summability of `∑_n a_n ⟪H(X_n), X_n - xStar⟫_ℝ`, and
   almost-sure norm convergence `X_n → xStar` in arbitrary complete real inner product spaces
   (without finite-dimensionality or separability assumptions), with automatic verification for
   Lipschitz strongly monotone operators.
3. **Mean-square convergence and quantitative polynomial rates under strong monotonicity**
   (`ProbabilityTheory.memLp_two_robbinsMonroIter_of_lipschitz`,
   `ProbabilityTheory.integral_norm_robbinsMonroIter_succ_sub_sq_le`,
   `ProbabilityTheory.tendsto_integral_norm_robbinsMonroIter_sub_sq_zero`,
   `ProbabilityTheory.robbinsMonroIter_l2_rate_harmonic`,
   `ProbabilityTheory.robbinsMonroIter_l2_rate_subharmonic`):
   one-step mean-square contraction, global `L^2` convergence for Robbins–Monro schedules, optimal
   `O(1 / (n + γ))` harmonic rate when `2 c m > 1`, and subharmonic `O(a_n)` rate when
   `p ∈ (1/2, 1)`.
4. **Sharpness of the harmonic step-size gain threshold**
   (`ProbabilityTheory.robbinsMonroIter_harmonic_gain_one`,
   `ProbabilityTheory.robbinsMonroIter_harmonic_gain_one_fourth_diverge`):
   exact one-step root hit at `c = 1` versus divergence `(n + 1) x_n^2 → +∞` despite `x_n → 0`
   at `c = 1 / 4` for noiseless scalar linear root-finding `H = id` with `a_n = c / (n + 1)`.

## Main declarations

* `ProbabilityTheory.robbinsMonroIter`, `ProbabilityTheory.robbinsMonroIter_def`,
  `ProbabilityTheory.robbinsMonroIter_zero`, `ProbabilityTheory.robbinsMonroIter_succ`,
  `ProbabilityTheory.robbinsMonroIter_eq_sub_sum`, `ProbabilityTheory.robbinsMonroIter_succ_sub`.
* `ProbabilityTheory.stronglyAdapted_and_memLp_two_robbinsMonroIter`,
  `ProbabilityTheory.gladyshev_robbinsMonro_ae_tendsto`,
  `ProbabilityTheory.robbinsMonro_ae_tendsto_of_stronglyMonotone`,
  `ProbabilityTheory.robbinsMonro_ae_tendsto_of_lipschitzWith_stronglyMonotone`.
* `ProbabilityTheory.memLp_two_robbinsMonroIter_of_lipschitz`,
  `ProbabilityTheory.integral_norm_robbinsMonroIter_succ_sub_sq_le`,
  `ProbabilityTheory.tendsto_integral_norm_robbinsMonroIter_sub_sq_zero`,
  `ProbabilityTheory.robbinsMonroIter_l2_rate_harmonic`,
  `ProbabilityTheory.robbinsMonroIter_l2_rate_subharmonic`.
* `ProbabilityTheory.robbinsMonroIter_harmonic_gain_one`,
  `ProbabilityTheory.robbinsMonroIter_harmonic_gain_one_fourth_diverge`.

## References

* Washieu Anan, Gwyneth Liu, *Community Recovery on Noisy Stochastic Block Models*,
  arXiv:2505.08251 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Finset Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace ProbabilityTheory

/-! ### Robbins–Monro iterate sequence and structural identities -/

section IterDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Recursive Robbins–Monro iterate sequence `x_{n+1} = x_n - a_n • (H x_n + ξ_n)` starting from
`x₀ : E` with drift operator `H : E → E`, step-size schedule `a : ℕ → ℝ`, and additive noise
sequence `ξ : ℕ → E`. -/
def robbinsMonroIter (H : E → E) (a : ℕ → ℝ) (ξ : ℕ → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | m + 1 => robbinsMonroIter H a ξ x₀ m - a m • (H (robbinsMonroIter H a ξ x₀ m) + ξ m)

/-- Structural pattern-matching characterization of `ProbabilityTheory.robbinsMonroIter`. -/
theorem robbinsMonroIter_def (H : E → E) (a : ℕ → ℝ) (ξ : ℕ → E) (x₀ : E) (n : ℕ) :
    robbinsMonroIter H a ξ x₀ n =
      match n with
      | 0 => x₀
      | m + 1 => robbinsMonroIter H a ξ x₀ m - a m • (H (robbinsMonroIter H a ξ x₀ m) + ξ m) := by
  cases n <;> rfl

/-- At step `0`, the Robbins–Monro iterate `ProbabilityTheory.robbinsMonroIter` equals the
initial point `x₀`. -/
@[simp, grind =]
theorem robbinsMonroIter_zero (H : E → E) (a : ℕ → ℝ) (ξ : ℕ → E) (x₀ : E) :
    robbinsMonroIter H a ξ x₀ 0 = x₀ := by rfl

/-- One-step recursion for `ProbabilityTheory.robbinsMonroIter`:
`x_{n+1} = x_n - a_n • (H x_n + ξ_n)`. -/
@[simp, grind =]
theorem robbinsMonroIter_succ (H : E → E) (a : ℕ → ℝ) (ξ : ℕ → E) (x₀ : E) (n : ℕ) :
    robbinsMonroIter H a ξ x₀ (n + 1) =
      robbinsMonroIter H a ξ x₀ n - a n • (H (robbinsMonroIter H a ξ x₀ n) + ξ n) := by rfl

/-- Telescoped partial-sum expansion of `ProbabilityTheory.robbinsMonroIter`:
`x_n = x₀ - ∑ k ∈ Finset.range n, a_k • (H x_k + ξ_k)`. -/
theorem robbinsMonroIter_eq_sub_sum (H : E → E) (a : ℕ → ℝ) (ξ : ℕ → E) (x₀ : E) (n : ℕ) :
    robbinsMonroIter H a ξ x₀ n =
      x₀ - ∑ k ∈ Finset.range n, a k • (H (robbinsMonroIter H a ξ x₀ k) + ξ k) := by
  induction n with
  | zero => simp
  | succ m ih => rw [robbinsMonroIter_succ, Finset.sum_range_succ, ← sub_sub, ← ih]

/-- Centered one-step error identity for `ProbabilityTheory.robbinsMonroIter` relative to any
reference point `xStar : E`. -/
theorem robbinsMonroIter_succ_sub (H : E → E) (a : ℕ → ℝ) (ξ : ℕ → E) (x₀ xStar : E) (n : ℕ) :
    robbinsMonroIter H a ξ x₀ (n + 1) - xStar =
      (robbinsMonroIter H a ξ x₀ n - xStar) - a n • (H (robbinsMonroIter H a ξ x₀ n) + ξ n) := by
  rw [robbinsMonroIter_succ, sub_right_comm]

end IterDefs

/-! ### Gladyshev–Robbins–Monro almost-sure convergence in Hilbert spaces -/

section GladyshevHelpers

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] {μ : Measure Ω} [IsFiniteMeasure μ]

private lemma memLp_two_of_norm_sq_le_one_add_sub_sq {H : E → E} {X : Ω → E} {xStar : E}
    {C₁ : ℝ} (hHX_meas : AEStronglyMeasurable (fun ω ↦ H (X ω)) μ)
    (hX_L2 : MemLp X 2 μ) (hH_growth : ∀ x : E, ‖H x‖ ^ 2 ≤ C₁ * (1 + ‖x - xStar‖ ^ 2)) :
    MemLp (fun ω ↦ H (X ω)) 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm hHX_meas]
  have hsub_sq : Integrable (fun ω ↦ ‖X ω - xStar‖ ^ 2) μ :=
    (hX_L2.sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
  refine Integrable.mono' (((integrable_const (1 : ℝ)).add hsub_sq).const_mul C₁)
    (hHX_meas.norm.pow 2) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hH_growth (X ω)

private lemma stronglyAdapted_comp_robbinsMonroIter_of_continuous [NormedSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {H : E → E} (hH_cont : Continuous H) (a : ℕ → ℝ) {ξ : ℕ → Ω → E}
    (hξ_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) {X₀ : Ω → E}
    (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) :
    StronglyAdapted ℱ (fun n ω ↦ robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n) := by
  intro n
  induction n with
  | zero => simpa only [robbinsMonroIter_zero] using hX₀_meas
  | succ k ih =>
    change StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ robbinsMonroIter H a (fun j ↦ ξ j ω) (X₀ ω) k -
        a k • (H (robbinsMonroIter H a (fun j ↦ ξ j ω) (X₀ ω) k) + ξ k ω))
    have hXk_succ := ih.mono (ℱ.mono (Nat.le_succ k))
    exact hXk_succ.sub (((hH_cont.comp_stronglyMeasurable hXk_succ).add (hξ_meas k)).const_smul
      (a k))

private lemma lipschitz_linear_growth {F : Type*} [SeminormedAddCommGroup F]
    {H : F → F} {xStar : F} {L : ℝ}
    (hH_lip : ∀ x y : F, ‖H x - H y‖ ≤ L * ‖x - y‖) (hH_root : H xStar = 0) (x : F) :
    ‖H x‖ ^ 2 ≤ L ^ 2 * (1 + ‖x - xStar‖ ^ 2) := by
  have hnorm : ‖H x‖ ≤ L * ‖x - xStar‖ := by simpa only [hH_root, sub_zero] using hH_lip x xStar
  have hsq : ‖H x‖ ^ 2 ≤ (L * ‖x - xStar‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  nlinarith [sq_nonneg L]

end GladyshevHelpers

section AdaptedMemLp

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}

/-- **Strong adaptedness and `L^2` propagation for Robbins–Monro iterates**: on a finite measure
space, if `X₀` is strongly `ℱ 0`-measurable and in `L^2(μ; E)`, `ξ` is an `L^2`
martingale-difference sequence, `H ∘ X_n` is strongly `ℱ n`-measurable for every `n`, and `H`
satisfies the linear-growth bound `‖H x‖^2 ≤ C₁ * (1 + ‖x - xStar‖^2)`, then the Robbins–Monro
trajectory `X` is strongly adapted to `ℱ` and belongs to `L^2(μ; E)` at every step `n : ℕ`. -/
theorem stronglyAdapted_and_memLp_two_robbinsMonroIter
    {H : E → E} {a : ℕ → ℝ} {ξ : ℕ → Ω → E} {X₀ : Ω → E} {xStar : E} {C₁ : ℝ}
    (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_L2 : MemLp X₀ 2 μ)
    (hξ : IsMartingaleDifference ξ ℱ μ) (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ)
    (hHX_meas : ∀ n, StronglyMeasurable[ℱ n]
      (fun ω ↦ H (robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n)))
    (hH_growth : ∀ x : E, ‖H x‖ ^ 2 ≤ C₁ * (1 + ‖x - xStar‖ ^ 2)) :
    StronglyAdapted ℱ (fun n ω ↦ robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n) ∧
      ∀ n, MemLp (fun ω ↦ robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n) 2 μ := by
  let X : ℕ → Ω → E := fun n ω ↦ robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n
  have hboth : ∀ n, StronglyMeasurable[ℱ n] (X n) ∧ MemLp (X n) 2 μ := by
    intro n
    induction n with
    | zero =>
      exact ⟨by simpa only [X, robbinsMonroIter_zero] using hX₀_meas,
        by simpa only [X, robbinsMonroIter_zero] using hX₀_L2⟩
    | succ k ih =>
      obtain ⟨hXk_meas, hXk_L2⟩ := ih
      have hHX_L2 := memLp_two_of_norm_sq_le_one_add_sub_sq
        ((hHX_meas k).mono (ℱ.le k)).aestronglyMeasurable hXk_L2 hH_growth
      have hstep : X (k + 1) = fun ω ↦ X k ω - a k • (H (X k ω) + ξ k ω) :=
        funext fun ω ↦ robbinsMonroIter_succ H a (fun j ↦ ξ j ω) (X₀ ω) k
      rw [hstep]
      refine ⟨(hXk_meas.mono (ℱ.mono (Nat.le_succ k))).sub
        ((((hHX_meas k).mono (ℱ.mono (Nat.le_succ k))).add
          (hξ.stronglyMeasurable_succ k)).const_smul (a k)),
        hXk_L2.sub ((hHX_L2.add (hξ_L2 k)).const_smul (a k))⟩
  exact ⟨fun n ↦ (hboth n).1, fun n ↦ (hboth n).2⟩

/-- Under `L`-Lipschitz continuity of `H` (`0 ≤ L`) with `H xStar = 0`, `X₀ ∈ L^2(μ; E)` strongly
`ℱ 0`-measurable, and `L^2` martingale-difference noise `ξ`, every Robbins–Monro iterate belongs
to `L^2(μ; E)` and its squared error `‖X_n - xStar‖^2` is `μ`-integrable. -/
theorem memLp_two_robbinsMonroIter_of_lipschitz
    {H : E → E} {a : ℕ → ℝ} {ξ : ℕ → Ω → E} {X₀ : Ω → E} {xStar : E} {L : ℝ}
    (hL : 0 ≤ L) (hH_lip : ∀ x y : E, ‖H x - H y‖ ≤ L * ‖x - y‖) (hH_root : H xStar = 0)
    (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_L2 : MemLp X₀ 2 μ)
    (hξ : IsMartingaleDifference ξ ℱ μ) (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ) :
    (∀ n, MemLp (fun ω ↦ robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n) 2 μ) ∧
      ∀ n, Integrable (fun ω ↦
        ‖robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n - xStar‖ ^ 2) μ := by
  have hH_cont : Continuous H :=
    (lipschitzWith_iff_norm_sub_le (C := ⟨L, hL⟩).mpr hH_lip).continuous
  have hX_adp := stronglyAdapted_comp_robbinsMonroIter_of_continuous hH_cont a
    hξ.stronglyMeasurable_succ hX₀_meas
  obtain ⟨_, hX_L2⟩ := stronglyAdapted_and_memLp_two_robbinsMonroIter hX₀_meas hX₀_L2 hξ hξ_L2
    (fun n ↦ hH_cont.comp_stronglyMeasurable (hX_adp n)) (lipschitz_linear_growth hH_lip hH_root)
  exact ⟨hX_L2, fun n ↦ ((hX_L2 n).sub (memLp_const xStar)).integrable_norm_pow (by norm_num)⟩

end AdaptedMemLp

section Gladyshev

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}

/-- **Gladyshev–Robbins–Monro almost-sure convergence theorem in Hilbert spaces**: in any complete
real inner product space `E` on a finite measure space (with no finite-dimensionality or
separability assumption), under a Robbins–Monro step-size schedule `a`, `L^2` martingale-difference
noise `ξ`, linear-growth second-moment bounds on `H` and `μ[‖ξ_n‖^2 | ℱ n]`, and Gladyshev
acute-angle coercivity toward `xStar`, the Robbins–Monro iterates belong to `L^2(μ; E)`, satisfy
`∑_n a_n ⟪H(X_n(ω)), X_n(ω) - xStar⟫_ℝ < ∞` almost surely, and converge in norm to `xStar` almost
surely. -/
theorem gladyshev_robbinsMonro_ae_tendsto
    {H : E → E} {a : ℕ → ℝ} {ξ : ℕ → Ω → E} {X₀ : Ω → E} {xStar : E} {C₁ C₂ : ℝ}
    (ha : IsRobbinsMonroStepSize a)
    (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_L2 : MemLp X₀ 2 μ)
    (hξ : IsMartingaleDifference ξ ℱ μ) (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ)
    (hHX_meas : ∀ n, StronglyMeasurable[ℱ n]
      (fun ω ↦ H (robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n)))
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hH_growth : ∀ x : E, ‖H x‖ ^ 2 ≤ C₁ * (1 + ‖x - xStar‖ ^ 2))
    (hξ_growth : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ C₂ * (1 + ‖robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n - xStar‖ ^ 2))
    (hH_nonneg : ∀ x : E, 0 ≤ ⟪H x, x - xStar⟫_ℝ)
    (hH_coercive : ∀ ε > 0, ∃ δ > 0, ∀ x : E, ε ≤ ‖x - xStar‖ → δ ≤ ⟪H x, x - xStar⟫_ℝ) :
    (∀ n, MemLp (fun ω ↦ robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n) 2 μ) ∧
      (∀ᵐ ω ∂μ, Summable (fun n ↦
        a n * ⟪H (robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n),
          robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n - xStar⟫_ℝ)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦
        ‖robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n - xStar‖) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n)
        atTop (𝓝 xStar)) := by
  let X : ℕ → Ω → E := fun n ω ↦ robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n
  obtain ⟨hX_adp, hX_L2⟩ := stronglyAdapted_and_memLp_two_robbinsMonroIter
    hX₀_meas hX₀_L2 hξ hξ_L2 hHX_meas hH_growth
  let C : ℝ := 2 * (C₁ + C₂)
  have hC_nn : 0 ≤ C := by positivity
  let V : ℕ → Ω → ℝ := fun n ω ↦ ‖X n ω - xStar‖ ^ 2
  let β : ℕ → Ω → ℝ := fun n _ ↦ C * a n ^ 2
  let D : ℕ → Ω → ℝ := fun n ω ↦ 2 * a n * ⟪H (X n ω), X n ω - xStar⟫_ℝ
  have hΔ_meas : ∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ X n ω - xStar) :=
    fun n ↦ (hX_adp n).sub stronglyMeasurable_const
  have hΔ_L2 : ∀ n, MemLp (fun ω ↦ X n ω - xStar) 2 μ :=
    fun n ↦ (hX_L2 n).sub (memLp_const xStar)
  have hV_adp : StronglyAdapted ℱ V := fun n ↦ (hΔ_meas n).norm.pow 2
  have hV_int : ∀ n, Integrable (V n) μ := fun n ↦ (hΔ_L2 n).integrable_norm_pow (by norm_num)
  have hβ_adp : StronglyAdapted ℱ β := fun _ ↦ stronglyMeasurable_const
  have hD_adp : StronglyAdapted ℱ D := fun n ↦ by
    let : MeasurableSpace Ω := ℱ n
    exact stronglyMeasurable_const.mul ((hHX_meas n).inner (hΔ_meas n))
  have hRS : IsAlmostSupermartingale V β D β ℱ μ := by
    rw [isAlmostSupermartingale_iff]
    refine ⟨hV_adp, hβ_adp, hD_adp, hβ_adp, hV_int,
      fun _ ↦ ae_of_all _ fun _ ↦ sq_nonneg _,
      fun n ↦ ae_of_all _ fun _ ↦ mul_nonneg hC_nn (sq_nonneg (a n)),
      fun n ↦ ae_of_all _ fun ω ↦ mul_nonneg (mul_nonneg zero_le_two (ha.nonneg n))
        (hH_nonneg (X n ω)),
      fun n ↦ ae_of_all _ fun _ ↦ mul_nonneg hC_nn (sq_nonneg (a n)),
      fun n ↦ ?_⟩
    have hHX_L2 := memLp_two_of_norm_sq_le_one_add_sub_sq
      ((hHX_meas n).mono (ℱ.le n)).aestronglyMeasurable (hX_L2 n) hH_growth
    have hHX_sq_int : Integrable (fun ω ↦ ‖H (X n ω)‖ ^ 2) μ :=
      hHX_L2.integrable_norm_pow (by norm_num)
    have hξ_sq_int : Integrable (fun ω ↦ ‖ξ n ω‖ ^ 2) μ :=
      (hξ_L2 n).integrable_norm_pow (by norm_num)
    have hsum_sq_int : Integrable (fun ω ↦ ‖H (X n ω) + ξ n ω‖ ^ 2) μ :=
      (hHX_L2.add (hξ_L2 n)).integrable_norm_pow (by norm_num)
    have hD_int : Integrable (D n) μ :=
      (memLp_one_iff_integrable.mp
        ((innerSL ℝ).memLp_of_bilin 1 hHX_L2 (hΔ_L2 n))).const_mul (2 * a n)
    have hcross_int : Integrable (fun ω ↦ 2 * a n * ⟪ξ n ω, X n ω - xStar⟫_ℝ) μ :=
      (hξ.integrable_inner_right (hξ_L2 n) (hΔ_L2 n)).const_mul (2 * a n)
    have hV_expand : V (n + 1) =
        ((V n - D n) - fun ω ↦ 2 * a n * ⟪ξ n ω, X n ω - xStar⟫_ℝ) +
          fun ω ↦ a n ^ 2 * ‖H (X n ω) + ξ n ω‖ ^ 2 := by
      ext ω
      dsimp only [V, D, X]
      simp only [Pi.add_apply, Pi.sub_apply]
      rw [robbinsMonroIter_succ_sub, norm_sub_sq_real, real_inner_smul_right, inner_add_right,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_comm (X n ω - xStar) (H (X n ω)), real_inner_comm (X n ω - xStar) (ξ n ω)]
      ring
    have hcond_VD : μ[V n - D n | ℱ n] = V n - D n :=
      condExp_of_stronglyMeasurable (ℱ.le n) ((hV_adp n).sub (hD_adp n)) ((hV_int n).sub hD_int)
    have hcond_cross : μ[fun ω ↦ 2 * a n * ⟪ξ n ω, X n ω - xStar⟫_ℝ | ℱ n] =ᵐ[μ] 0 := by
      rw [show (fun ω ↦ 2 * a n * ⟪ξ n ω, X n ω - xStar⟫_ℝ) =
        (2 * a n) • fun ω ↦ ⟪ξ n ω, X n ω - xStar⟫_ℝ by ext; simp [smul_eq_mul]]
      filter_upwards [condExp_smul (2 * a n) (fun ω ↦ ⟪ξ n ω, X n ω - xStar⟫_ℝ) (ℱ n),
        hξ.condExp_inner_right_ae_eq_zero (hΔ_meas n) (hξ_L2 n) (hΔ_L2 n)] with ω hsm hz
      simp only [Pi.smul_apply, Pi.zero_apply] at hsm hz ⊢
      rw [hsm, hz, smul_zero]
    have hpt_sum_sq : (fun ω ↦ ‖H (X n ω) + ξ n ω‖ ^ 2) ≤ᵐ[μ]
        (fun ω ↦ 2 * ‖H (X n ω)‖ ^ 2) + fun ω ↦ 2 * ‖ξ n ω‖ ^ 2 :=
      ae_of_all _ fun ω ↦ by
        simp only [Pi.add_apply]
        nlinarith [norm_add_le (H (X n ω)) (ξ n ω), norm_nonneg (H (X n ω) + ξ n ω),
          sq_nonneg (‖H (X n ω)‖ - ‖ξ n ω‖)]
    have hcond_sum_sq : μ[fun ω ↦ ‖H (X n ω) + ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ]
        fun ω ↦ C * (1 + V n ω) := by
      have hmono := condExp_mono (m := ℱ n) hsum_sq_int
        ((hHX_sq_int.const_mul 2).add (hξ_sq_int.const_mul 2)) hpt_sum_sq
      have hadd := condExp_add (hHX_sq_int.const_mul 2) (hξ_sq_int.const_mul 2) (ℱ n)
      have hHX_cond : μ[fun ω ↦ 2 * ‖H (X n ω)‖ ^ 2 | ℱ n] = fun ω ↦ 2 * ‖H (X n ω)‖ ^ 2 :=
        condExp_of_stronglyMeasurable (ℱ.le n)
          (stronglyMeasurable_const.mul ((hHX_meas n).norm.pow 2)) (hHX_sq_int.const_mul 2)
      have hξ_smul : μ[fun ω ↦ 2 * ‖ξ n ω‖ ^ 2 | ℱ n] =ᵐ[μ]
          (2 : ℝ) • μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] := by
        rw [show (fun ω ↦ 2 * ‖ξ n ω‖ ^ 2) = (2 : ℝ) • fun ω ↦ ‖ξ n ω‖ ^ 2 by
          ext; simp [smul_eq_mul]]
        exact condExp_smul (2 : ℝ) (fun ω ↦ ‖ξ n ω‖ ^ 2) (ℱ n)
      filter_upwards [hmono, hadd, hξ_smul, hξ_growth n] with ω hm ha hs hg
      rw [hHX_cond] at ha
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hs
      have hHg : ‖H (X n ω)‖ ^ 2 ≤ C₁ * (1 + V n ω) := hH_growth (X n ω)
      have hξg : μ[fun ω' ↦ ‖ξ n ω'‖ ^ 2 | ℱ n] ω ≤ C₂ * (1 + V n ω) := hg
      dsimp only [C]
      linarith
    have hcond_a2 : μ[fun ω ↦ a n ^ 2 * ‖H (X n ω) + ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ]
        fun ω ↦ C * a n ^ 2 * (1 + V n ω) := by
      have hsm : μ[fun ω ↦ a n ^ 2 * ‖H (X n ω) + ξ n ω‖ ^ 2 | ℱ n] =ᵐ[μ]
          (a n ^ 2) • μ[fun ω ↦ ‖H (X n ω) + ξ n ω‖ ^ 2 | ℱ n] := by
        rw [show (fun ω ↦ a n ^ 2 * ‖H (X n ω) + ξ n ω‖ ^ 2) =
          (a n ^ 2) • fun ω ↦ ‖H (X n ω) + ξ n ω‖ ^ 2 by ext; simp [smul_eq_mul]]
        exact condExp_smul (a n ^ 2) (fun ω ↦ ‖H (X n ω) + ξ n ω‖ ^ 2) (ℱ n)
      filter_upwards [hsm, hcond_sum_sq] with ω hs hle
      simp only [Pi.smul_apply, smul_eq_mul] at hs
      rw [hs]
      calc
        a n ^ 2 * μ[fun ω' ↦ ‖H (X n ω') + ξ n ω'‖ ^ 2 | ℱ n] ω
          ≤ a n ^ 2 * (C * (1 + V n ω)) := mul_le_mul_of_nonneg_left hle (sq_nonneg (a n))
        _ = C * a n ^ 2 * (1 + V n ω) := by ring
    have hcond_split : μ[V (n + 1) | ℱ n] =ᵐ[μ]
        ((μ[V n - D n | ℱ n] - μ[fun ω ↦ 2 * a n * ⟪ξ n ω, X n ω - xStar⟫_ℝ | ℱ n]) +
          μ[fun ω ↦ a n ^ 2 * ‖H (X n ω) + ξ n ω‖ ^ 2 | ℱ n]) := by
      rw [hV_expand]
      exact (condExp_add (((hV_int n).sub hD_int).sub hcross_int)
        (hsum_sq_int.const_mul (a n ^ 2)) (ℱ n)).trans
        ((condExp_sub ((hV_int n).sub hD_int) hcross_int (ℱ n)).add EventuallyEq.rfl)
    filter_upwards [hcond_split, hcond_cross, hcond_a2] with ω hsp hcr ha2
    rw [hcond_VD] at hsp
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hsp hcr
    dsimp only [β]
    linarith
  have hβ_sum : ∀ᵐ ω ∂μ, Summable (fun n ↦ β n ω) :=
    ae_of_all _ fun _ ↦ ha.summable_sq.mul_left C
  obtain ⟨hD_sum_ae, hV_conv_ae⟩ := hRS.ae_summable_and_exists_tendsto hβ_sum hβ_sum
  have hsum_inner : ∀ᵐ ω ∂μ, Summable (fun n ↦ a n * ⟪H (X n ω), X n ω - xStar⟫_ℝ) := by
    filter_upwards [hD_sum_ae] with ω hDω
    exact (hDω.mul_left (1 / 2 : ℝ)).congr fun n ↦ by dsimp only [D]; ring
  have hnorm_zero : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ‖X n ω - xStar‖) atTop (𝓝 0) := by
    filter_upwards [hsum_inner, hV_conv_ae] with ω hsumω ⟨r, hr_nn, hr_lim⟩
    have hnorm_lim : Tendsto (fun n ↦ ‖X n ω - xStar‖) atTop (𝓝 (√r)) :=
      ((Real.continuous_sqrt.tendsto r).comp hr_lim).congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)
    have hr_eq : r = 0 := by
      by_contra hr_ne
      have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr_ne)
      let ε : ℝ := √r / 2
      have hε_pos : 0 < ε := div_pos (Real.sqrt_pos.mpr hr_pos) two_pos
      obtain ⟨δ, hδ_pos, hδ_coercive⟩ := hH_coercive ε hε_pos
      have hlt : ε < √r := by dsimp only [ε]; linarith [Real.sqrt_pos.mpr hr_pos]
      obtain ⟨N, hN⟩ := (hnorm_lim.eventually (lt_mem_nhds hlt)).exists_forall_of_atTop
      have ha_shift_sum : Summable (fun k ↦ δ * a (k + N)) := by
        refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg hδ_pos.le (ha.nonneg (k + N)))
          (fun k ↦ ?_) ((summable_nat_add_iff N).mpr hsumω)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left
          (hδ_coercive (X (k + N) ω) (hN (k + N) (Nat.le_add_left N k)).le) (ha.nonneg (k + N))
      exact ha.not_summable
        ((summable_nat_add_iff N).mp ((summable_mul_left_iff hδ_pos.ne').mp ha_shift_sum))
    simpa only [hr_eq, Real.sqrt_zero] using hnorm_lim
  exact ⟨hX_L2, hsum_inner, hnorm_zero,
    hnorm_zero.mono fun _ hω ↦ tendsto_iff_norm_sub_tendsto_zero.mpr hω⟩

/-- **Almost-sure convergence of Robbins–Monro root-finding for Lipschitz strongly monotone
operators**: if `H xStar = 0`, `H` is `L`-Lipschitz (`0 ≤ L`) and `m`-strongly monotone (`0 < m`),
and `μ[‖ξ_n‖^2 | ℱ n] ≤ᵐ[μ] C₂ * (1 + ‖X_n - xStar‖^2)` (`0 ≤ C₂`), then strong
`ℱ n`-measurability of `H ∘ X_n`, linear growth with `C₁ = L ^ 2`, and Gladyshev coercivity hold
automatically, and `X_n(ω) → xStar` for `μ`-almost every `ω`. -/
theorem robbinsMonro_ae_tendsto_of_stronglyMonotone
    {H : E → E} {a : ℕ → ℝ} {ξ : ℕ → Ω → E} {X₀ : Ω → E} {xStar : E} {L m C₂ : ℝ}
    (ha : IsRobbinsMonroStepSize a)
    (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_L2 : MemLp X₀ 2 μ)
    (hξ : IsMartingaleDifference ξ ℱ μ) (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ)
    (hH_root : H xStar = 0)
    (hL : 0 ≤ L) (hH_lip : ∀ x y : E, ‖H x - H y‖ ≤ L * ‖x - y‖)
    (hm : 0 < m) (hH_mono : ∀ x y : E, m * ‖x - y‖ ^ 2 ≤ ⟪H x - H y, x - y⟫_ℝ)
    (hC₂ : 0 ≤ C₂)
    (hξ_growth : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ C₂ * (1 + ‖robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n - xStar‖ ^ 2)) :
    (∀ n, StronglyMeasurable[ℱ n]
      (fun ω ↦ H (robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n))) ∧
      (∀ n, MemLp (fun ω ↦ robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n) 2 μ) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n)
        atTop (𝓝 xStar)) := by
  have hH_cont : Continuous H :=
    (lipschitzWith_iff_norm_sub_le (C := ⟨L, hL⟩).mpr hH_lip).continuous
  have hX_adp := stronglyAdapted_comp_robbinsMonroIter_of_continuous hH_cont a
    hξ.stronglyMeasurable_succ hX₀_meas
  have hHX_meas : ∀ n, StronglyMeasurable[ℱ n]
      (fun ω ↦ H (robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n)) :=
    fun n ↦ hH_cont.comp_stronglyMeasurable (hX_adp n)
  have hH_inner_ge : ∀ x : E, m * ‖x - xStar‖ ^ 2 ≤ ⟪H x, x - xStar⟫_ℝ := fun x ↦ by
    simpa only [hH_root, sub_zero] using hH_mono x xStar
  obtain ⟨hX_L2, _, _, hX_lim⟩ := gladyshev_robbinsMonro_ae_tendsto ha hX₀_meas hX₀_L2 hξ hξ_L2
    hHX_meas (sq_nonneg L) hC₂ (lipschitz_linear_growth hH_lip hH_root) hξ_growth
    (fun x ↦ (mul_nonneg hm.le (sq_nonneg _)).trans (hH_inner_ge x))
    (fun ε hε ↦ ⟨m * ε ^ 2, mul_pos hm (sq_pos_of_pos hε), fun x hx ↦
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hx 2) hm.le).trans (hH_inner_ge x)⟩)
  exact ⟨hHX_meas, hX_L2, hX_lim⟩

/-- Convenience specialization of
`ProbabilityTheory.robbinsMonro_ae_tendsto_of_stronglyMonotone` accepting a `LipschitzWith K H`
hypothesis directly. -/
theorem robbinsMonro_ae_tendsto_of_lipschitzWith_stronglyMonotone
    {H : E → E} {a : ℕ → ℝ} {ξ : ℕ → Ω → E} {X₀ : Ω → E} {xStar : E} {K : ℝ≥0} {m C₂ : ℝ}
    (ha : IsRobbinsMonroStepSize a)
    (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_L2 : MemLp X₀ 2 μ)
    (hξ : IsMartingaleDifference ξ ℱ μ) (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ)
    (hH_root : H xStar = 0) (hH_lip : LipschitzWith K H)
    (hm : 0 < m) (hH_mono : ∀ x y : E, m * ‖x - y‖ ^ 2 ≤ ⟪H x - H y, x - y⟫_ℝ)
    (hC₂ : 0 ≤ C₂)
    (hξ_growth : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ C₂ * (1 + ‖robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n - xStar‖ ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n) atTop (𝓝 xStar) :=
  (robbinsMonro_ae_tendsto_of_stronglyMonotone ha hX₀_meas hX₀_L2 hξ hξ_L2 hH_root K.coe_nonneg
    (fun x y ↦ by simpa only [dist_eq_norm] using hH_lip.dist_le_mul x y) hm hH_mono hC₂
    hξ_growth).2.2

end Gladyshev

/-! ### Mean-square convergence and quantitative polynomial rates under strong monotonicity -/

section L2Rates

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}

/-- **One-step mean-square contraction inequality for Robbins–Monro iterates**: for an `L`-Lipschitz
(`0 ≤ L`), `m`-monotone (`m * ‖x - y‖^2 ≤ ⟪H x - H y, x - y⟫_ℝ`) operator `H` with `H xStar = 0`,
nonnegative step size `0 ≤ a n`, and martingale-difference noise `ξ` with
`∫ ω, ‖ξ n ω‖^2 ∂μ ≤ σ^2`,
`∫ ‖X_{n+1} - xStar‖^2 ∂μ ≤ (1 - 2 m a_n + L^2 a_n^2) ∫ ‖X_n - xStar‖^2 ∂μ + σ^2 a_n^2`. -/
theorem integral_norm_robbinsMonroIter_succ_sub_sq_le
    {H : E → E} {a : ℕ → ℝ} {ξ : ℕ → Ω → E} {X₀ : Ω → E} {xStar : E} {L m σ : ℝ}
    (hL : 0 ≤ L) (hH_lip : ∀ x y : E, ‖H x - H y‖ ≤ L * ‖x - y‖)
    (hH_mono : ∀ x y : E, m * ‖x - y‖ ^ 2 ≤ ⟪H x - H y, x - y⟫_ℝ)
    (hH_root : H xStar = 0)
    (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_L2 : MemLp X₀ 2 μ)
    (hξ : IsMartingaleDifference ξ ℱ μ) (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ)
    (hξ_var : ∀ n, ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ ≤ σ ^ 2) (ha_nn : ∀ n, 0 ≤ a n) (n : ℕ) :
    ∫ ω, ‖robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) (n + 1) - xStar‖ ^ 2 ∂μ ≤
      (1 - 2 * m * a n + L ^ 2 * a n ^ 2) *
        ∫ ω, ‖robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n - xStar‖ ^ 2 ∂μ +
      σ ^ 2 * a n ^ 2 := by
  let X : ℕ → Ω → E := fun k ω ↦ robbinsMonroIter H a (fun j ↦ ξ j ω) (X₀ ω) k
  have hH_cont : Continuous H :=
    (lipschitzWith_iff_norm_sub_le (C := ⟨L, hL⟩).mpr hH_lip).continuous
  have hX_adp := stronglyAdapted_comp_robbinsMonroIter_of_continuous hH_cont a
    hξ.stronglyMeasurable_succ hX₀_meas
  obtain ⟨hX_L2, hΔ_sq_int⟩ := memLp_two_robbinsMonroIter_of_lipschitz hL hH_lip hH_root
    hX₀_meas hX₀_L2 hξ hξ_L2 (a := a)
  let Δ : Ω → E := fun ω ↦ X n ω - xStar
  let U : Ω → E := fun ω ↦ Δ ω - a n • H (X n ω)
  have hΔ_meas : StronglyMeasurable[ℱ n] Δ := (hX_adp n).sub stronglyMeasurable_const
  have hΔ_L2 : MemLp Δ 2 μ := (hX_L2 n).sub (memLp_const xStar)
  have hHX_meas : StronglyMeasurable[ℱ n] (fun ω ↦ H (X n ω)) :=
    hH_cont.comp_stronglyMeasurable (hX_adp n)
  have hH_norm_le : ∀ x : E, ‖H x‖ ≤ L * ‖x - xStar‖ := fun x ↦ by
    simpa only [hH_root, sub_zero] using hH_lip x xStar
  have hHX_L2 := memLp_two_of_norm_sq_le_one_add_sub_sq
    (hHX_meas.mono (ℱ.le n)).aestronglyMeasurable (hX_L2 n)
    (lipschitz_linear_growth hH_lip hH_root)
  have hU_meas : StronglyMeasurable[ℱ n] U := hΔ_meas.sub (hHX_meas.const_smul (a n))
  have hU_L2 : MemLp U 2 μ := hΔ_L2.sub (hHX_L2.const_smul (a n))
  have hU_sq_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2) μ := hU_L2.integrable_norm_pow (by norm_num)
  have haξ_sq_int : Integrable (fun ω ↦ a n ^ 2 * ‖ξ n ω‖ ^ 2) μ :=
    ((hξ_L2 n).integrable_norm_pow (by norm_num)).const_mul (a n ^ 2)
  have hcross_int : Integrable (fun ω ↦ 2 * a n * ⟪U ω, ξ n ω⟫_ℝ) μ :=
    (hξ.integrable_inner_left hU_L2 (hξ_L2 n)).const_mul (2 * a n)
  have hcross_zero : ∫ ω, ⟪U ω, ξ n ω⟫_ℝ ∂μ = 0 :=
    hξ.integral_inner_left_eq_zero hU_meas hU_L2 (hξ_L2 n)
  have hpt_expand : ∀ ω, ‖X (n + 1) ω - xStar‖ ^ 2 =
      (‖U ω‖ ^ 2 - 2 * a n * ⟪U ω, ξ n ω⟫_ℝ) + a n ^ 2 * ‖ξ n ω‖ ^ 2 := by
    intro ω
    have hstep : X (n + 1) ω - xStar = U ω - a n • ξ n ω := by
      dsimp only [X, U]
      rw [robbinsMonroIter_succ_sub, smul_add, ← sub_sub]
    rw [hstep, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    ring
  have hint_eq : ∫ ω, ‖X (n + 1) ω - xStar‖ ^ 2 ∂μ =
      ∫ ω, ‖U ω‖ ^ 2 ∂μ + a n ^ 2 * ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ := by
    simp_rw [hpt_expand]
    rw [integral_add (f := fun ω ↦ ‖U ω‖ ^ 2 - 2 * a n * ⟪U ω, ξ n ω⟫_ℝ)
        (hU_sq_int.sub hcross_int) haξ_sq_int,
      integral_sub (f := fun ω ↦ ‖U ω‖ ^ 2) hU_sq_int hcross_int,
      integral_const_mul, hcross_zero, mul_zero, sub_zero, integral_const_mul]
  have hU_pt_le : ∀ ω, ‖U ω‖ ^ 2 ≤ (1 - 2 * m * a n + L ^ 2 * a n ^ 2) * ‖Δ ω‖ ^ 2 := by
    intro ω
    have hmono_x : m * ‖Δ ω‖ ^ 2 ≤ ⟪H (X n ω), Δ ω⟫_ℝ := by
      simpa only [Δ, hH_root, sub_zero] using hH_mono (X n ω) xStar
    have hlip_sq : ‖H (X n ω)‖ ^ 2 ≤ L ^ 2 * ‖Δ ω‖ ^ 2 := by
      simpa only [Δ, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hH_norm_le (X n ω)) 2
    have hexp : ‖U ω‖ ^ 2 =
        ‖Δ ω‖ ^ 2 - 2 * a n * ⟪H (X n ω), Δ ω⟫_ℝ + a n ^ 2 * ‖H (X n ω)‖ ^ 2 := by
      dsimp only [U]
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_comm (Δ ω) (H (X n ω))]
      ring
    have h1 := mul_le_mul_of_nonneg_left hmono_x (mul_nonneg zero_le_two (ha_nn n))
    have h2 := mul_le_mul_of_nonneg_left hlip_sq (sq_nonneg (a n))
    linarith
  have hU_int_le : ∫ ω, ‖U ω‖ ^ 2 ∂μ ≤
      (1 - 2 * m * a n + L ^ 2 * a n ^ 2) * ∫ ω, ‖Δ ω‖ ^ 2 ∂μ :=
    (integral_mono hU_sq_int ((hΔ_sq_int n).const_mul _) hU_pt_le).trans_eq
      (integral_const_mul _ _)
  have hvar_le : a n ^ 2 * ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ ≤ σ ^ 2 * a n ^ 2 := by
    rw [mul_comm (σ ^ 2)]
    exact mul_le_mul_of_nonneg_left (hξ_var n) (sq_nonneg (a n))
  linarith

/-- **Global mean-square convergence of Robbins–Monro iterates**: under `L`-Lipschitz continuity,
`m`-strong monotonicity (`0 < m`), bounded noise second moments `∫ ‖ξ_n‖^2 ∂μ ≤ σ^2`, and any
Robbins–Monro step-size schedule `a`, `∫ ω, ‖X_n ω - xStar‖^2 ∂μ → 0` as `n → ∞`. -/
theorem tendsto_integral_norm_robbinsMonroIter_sub_sq_zero
    {H : E → E} {a : ℕ → ℝ} {ξ : ℕ → Ω → E} {X₀ : Ω → E} {xStar : E} {L m σ : ℝ}
    (ha : IsRobbinsMonroStepSize a)
    (hL : 0 ≤ L) (hH_lip : ∀ x y : E, ‖H x - H y‖ ≤ L * ‖x - y‖)
    (hm : 0 < m) (hH_mono : ∀ x y : E, m * ‖x - y‖ ^ 2 ≤ ⟪H x - H y, x - y⟫_ℝ)
    (hH_root : H xStar = 0)
    (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_L2 : MemLp X₀ 2 μ)
    (hξ : IsMartingaleDifference ξ ℱ μ) (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ)
    (hξ_var : ∀ n, ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ ≤ σ ^ 2) :
    Tendsto (fun n ↦
      ∫ ω, ‖robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n - xStar‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun n ↦ ∫ ω, ‖robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n - xStar‖ ^ 2 ∂μ
  have hu_nn : ∀ n, 0 ≤ u n := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have ha_zero : Tendsto a atTop (𝓝 0) := ha.tendsto_zero
  have hev_L : ∀ᶠ n in atTop, L ^ 2 * a n ≤ m := by
    have hlim : Tendsto (fun n ↦ L ^ 2 * a n) atTop (𝓝 0) := by
      simpa only [mul_zero] using ha_zero.const_mul (L ^ 2)
    filter_upwards [hlim.eventually (gt_mem_nhds hm)] with n hn using hn.le
  have hev_m : ∀ᶠ n in atTop, m * a n ≤ 1 := by
    have hlim : Tendsto (fun n ↦ m * a n) atTop (𝓝 0) := by
      simpa only [mul_zero] using ha_zero.const_mul m
    filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with n hn using hn.le
  refine tendsto_zero_of_contraction_perturbation hu_nn
    (fun n ↦ mul_nonneg hm.le (ha.nonneg n))
    (fun n ↦ mul_nonneg (sq_nonneg σ) (sq_nonneg (a n)))
    (ha.const_mul hm).not_summable hev_m (β := fun _ ↦ 0) tendsto_const_nhds
    (ha.summable_sq.mul_left (σ ^ 2)) ?_
  filter_upwards [hev_L] with n hnL
  have hstep := integral_norm_robbinsMonroIter_succ_sub_sq_le hL hH_lip hH_mono hH_root
    hX₀_meas hX₀_L2 hξ hξ_L2 hξ_var ha.nonneg n
  have hcoeff : 1 - 2 * m * a n + L ^ 2 * a n ^ 2 ≤ 1 - m * a n := by
    have hmul := mul_le_mul_of_nonneg_right hnL (ha.nonneg n)
    linarith [show L ^ 2 * a n ^ 2 = (L ^ 2 * a n) * a n by ring]
  have hprod_le := mul_le_mul_of_nonneg_right hcoeff (hu_nn n)
  dsimp only [u] at hprod_le ⊢
  linarith

/-- **Optimal `O(1 / (n + γ))` mean-square rate for harmonic Robbins–Monro step sizes**: when
`a = polyStepSize c γ 1` (`a_n = c / (n + γ)`) with `0 < γ` and gain above the critical threshold
`1 < 2 * c * m`, there exists `M ≥ 0` such that `(n + γ) * ∫ ‖X_n - xStar‖^2 ∂μ ≤ M` for all
`n : ℕ`. -/
theorem robbinsMonroIter_l2_rate_harmonic
    {H : E → E} {ξ : ℕ → Ω → E} {X₀ : Ω → E} {xStar : E} {L m σ c γ : ℝ}
    (hL : 0 ≤ L) (hH_lip : ∀ x y : E, ‖H x - H y‖ ≤ L * ‖x - y‖)
    (hm : 0 < m) (hH_mono : ∀ x y : E, m * ‖x - y‖ ^ 2 ≤ ⟪H x - H y, x - y⟫_ℝ)
    (hH_root : H xStar = 0)
    (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_L2 : MemLp X₀ 2 μ)
    (hξ : IsMartingaleDifference ξ ℱ μ) (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ)
    (hξ_var : ∀ n, ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hγ : 0 < γ) (hcm : 1 < 2 * c * m) :
    ∃ M ≥ 0, ∀ n : ℕ,
      ((n : ℝ) + γ) * ∫ ω,
        ‖robbinsMonroIter H (polyStepSize c γ 1) (fun k ↦ ξ k ω) (X₀ ω) n - xStar‖ ^ 2 ∂μ ≤ M := by
  have hc : 0 < c := by
    by_contra hle
    have hcm_le : 2 * c * m ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two (not_lt.mp hle))
        hm.le
    linarith
  let a : ℕ → ℝ := polyStepSize c γ 1
  have ha_rm : IsRobbinsMonroStepSize a := isRobbinsMonroStepSize_polyStepSize_one hc hγ
  let u : ℕ → ℝ := fun n ↦ ∫ ω, ‖robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n - xStar‖ ^ 2 ∂μ
  have hu_nn : ∀ n, 0 ≤ u n := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  let μ' : ℝ := (2 * c * m + 1) / 2
  have h1_lt_μ' : 1 < μ' := by dsimp only [μ']; linarith
  have hgap : 0 < 2 * c * m - μ' := by dsimp only [μ']; linarith
  have hLa_lim : Tendsto (fun n : ℕ ↦ L ^ 2 * c ^ 2 * ((n : ℝ) + γ)⁻¹) atTop (𝓝 0) := by
    have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) + γ) atTop atTop :=
      tendsto_atTop_add_const_right atTop γ tendsto_natCast_atTop_atTop
    simpa only [mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp htop).const_mul (L ^ 2 * c ^ 2)
  obtain ⟨n₀, hn₀⟩ := (hLa_lim.eventually (gt_mem_nhds hgap)).exists_forall_of_atTop
  obtain ⟨M, hM0, hM⟩ := chung_rate_harmonic_bigO hu_nn hγ one_pos h1_lt_μ'
    (K := σ ^ 2 * c ^ 2) (by positivity) (n₀ := n₀) (fun n hn ↦ by
      have hng_pos : 0 < (n : ℝ) + γ := by positivity
      have han_eq : a n = c / ((n : ℝ) + γ) := by
        dsimp only [a]; rw [polyStepSize_apply, Real.rpow_one]
      have hstep := integral_norm_robbinsMonroIter_succ_sub_sq_le hL hH_lip hH_mono hH_root
        hX₀_meas hX₀_L2 hξ hξ_L2 hξ_var ha_rm.nonneg n
      have hcoeff : 1 - 2 * m * a n + L ^ 2 * a n ^ 2 ≤ 1 - μ' / ((n : ℝ) + γ) := by
        rw [han_eq]
        have hmul := mul_le_mul_of_nonneg_right (hn₀ n hn).le (inv_nonneg.mpr hng_pos.le)
        have hlhs : L ^ 2 * (c / ((n : ℝ) + γ)) ^ 2 =
            (L ^ 2 * c ^ 2 * ((n : ℝ) + γ)⁻¹) * ((n : ℝ) + γ)⁻¹ := by
          rw [div_eq_mul_inv]; ring
        have hrhs : (2 * c * m - μ') * ((n : ℝ) + γ)⁻¹ =
            2 * m * (c / ((n : ℝ) + γ)) - μ' / ((n : ℝ) + γ) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; ring
        linarith
      have hprod_le := mul_le_mul_of_nonneg_right hcoeff (hu_nn n)
      have hnoise_eq : σ ^ 2 * a n ^ 2 = (σ ^ 2 * c ^ 2) / ((n : ℝ) + γ) ^ (1 + (1 : ℝ)) := by
        rw [han_eq, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, div_pow,
          mul_div_assoc']
      dsimp only [u, a] at hprod_le hnoise_eq ⊢
      linarith)
  exact ⟨M, hM0, fun n ↦ by simpa only [Real.rpow_one] using hM n⟩

/-- **Subharmonic `O(a_n)` mean-square rate for polynomial Robbins–Monro step sizes**: when
`a = polyStepSize c γ p` with `0 < c`, `0 < γ`, and `1 / 2 < p < 1`, there exists `M ≥ 0` such
that `∫ ‖X_n - xStar‖^2 ∂μ ≤ M * polyStepSize c γ p n` for all `n : ℕ`. -/
theorem robbinsMonroIter_l2_rate_subharmonic
    {H : E → E} {ξ : ℕ → Ω → E} {X₀ : Ω → E} {xStar : E} {L m σ c γ p : ℝ}
    (hL : 0 ≤ L) (hH_lip : ∀ x y : E, ‖H x - H y‖ ≤ L * ‖x - y‖)
    (hm : 0 < m) (hH_mono : ∀ x y : E, m * ‖x - y‖ ^ 2 ≤ ⟪H x - H y, x - y⟫_ℝ)
    (hH_root : H xStar = 0)
    (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_L2 : MemLp X₀ 2 μ)
    (hξ : IsMartingaleDifference ξ ℱ μ) (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ)
    (hξ_var : ∀ n, ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hc : 0 < c) (hγ : 0 < γ) (hp_low : 1 / 2 < p) (hp_high : p < 1) :
    ∃ M ≥ 0, ∀ n : ℕ,
      ∫ ω, ‖robbinsMonroIter H (polyStepSize c γ p) (fun k ↦ ξ k ω) (X₀ ω) n - xStar‖ ^ 2 ∂μ ≤
        M * polyStepSize c γ p n := by
  let a : ℕ → ℝ := polyStepSize c γ p
  have ha_rm : IsRobbinsMonroStepSize a :=
    (isRobbinsMonroStepSize_polyStepSize_iff hc hγ).mpr ⟨hp_low, hp_high.le⟩
  let u : ℕ → ℝ := fun n ↦ ∫ ω, ‖robbinsMonroIter H a (fun k ↦ ξ k ω) (X₀ ω) n - xStar‖ ^ 2 ∂μ
  have hu_nn : ∀ n, 0 ≤ u n := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hLa_lim : Tendsto (fun n ↦ L ^ 2 * a n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ha_rm.tendsto_zero.const_mul (L ^ 2)
  obtain ⟨n₀, hn₀⟩ := (hLa_lim.eventually (gt_mem_nhds hm)).exists_forall_of_atTop
  exact chung_rate_subharmonic_bigO hu_nn hc hγ (by linarith : 0 < p) hp_high hm
    (sq_nonneg σ) (n₀ := n₀) fun n hn ↦ by
      have hstep := integral_norm_robbinsMonroIter_succ_sub_sq_le hL hH_lip hH_mono hH_root
        hX₀_meas hX₀_L2 hξ hξ_L2 hξ_var ha_rm.nonneg n
      have hcoeff : 1 - 2 * m * a n + L ^ 2 * a n ^ 2 ≤ 1 - m * a n := by
        have hmul := mul_le_mul_of_nonneg_right (hn₀ n hn).le (ha_rm.nonneg n)
        linarith [show L ^ 2 * a n ^ 2 = (L ^ 2 * a n) * a n by ring]
      have hprod_le := mul_le_mul_of_nonneg_right hcoeff (hu_nn n)
      dsimp only [u, a] at hprod_le ⊢
      linarith

end L2Rates

/-! ### Sharpness of the harmonic step-size gain threshold -/

section Witnesses

private lemma robbinsMonroIter_scalar_id_zero_eq_prod (c x₀ : ℝ) (n : ℕ) :
    robbinsMonroIter id (polyStepSize c 1 1) 0 x₀ n =
      x₀ * ∏ k ∈ Finset.range n, (1 - c / ((k : ℝ) + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [robbinsMonroIter_succ, ih, Finset.prod_range_succ]
    simp only [id_eq, Pi.zero_apply, add_zero, polyStepSize_apply, Real.rpow_one, smul_eq_mul]
    ring

/-- **Harmonic gain above threshold (`c = 1`, `2 c m = 2 > 1`)**: for the noiseless scalar linear
Robbins–Monro recursion on `ℝ` with `H = id`, `xStar = 0`, `ξ = 0`, `x₀ = 1`, and harmonic step
size `a_n = 1 / (n + 1)`, the iteration hits `0` at step `n = 1` and satisfies
`((n : ℝ) + 1) * x_n ^ 2 = 0` for every `n ≥ 1`. -/
theorem robbinsMonroIter_harmonic_gain_one :
    robbinsMonroIter id (polyStepSize 1 1 1) 0 (1 : ℝ) 1 = 0 ∧
      ∀ n : ℕ, 1 ≤ n →
        ((n : ℝ) + 1) * (robbinsMonroIter id (polyStepSize 1 1 1) 0 (1 : ℝ) n) ^ 2 = 0 := by
  have hx1 : robbinsMonroIter id (polyStepSize 1 1 1) 0 (1 : ℝ) 1 = 0 := by
    simp [robbinsMonroIter_succ]
  have hxn : ∀ n : ℕ, 1 ≤ n → robbinsMonroIter id (polyStepSize 1 1 1) 0 (1 : ℝ) n = 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hx1
    | succ k _ ih => simp [robbinsMonroIter_succ, ih]
  refine ⟨hx1, fun n hn ↦ ?_⟩
  rw [hxn n hn]
  ring

/-- **Sharpness of the harmonic gain condition (`c = 1 / 4`, `2 c m = 1 / 2 < 1`)**: for the
noiseless scalar linear Robbins–Monro recursion on `ℝ` with `H = id`, `xStar = 0`, `ξ = 0`,
`x₀ = 1`, and harmonic step size `a_n = (1 / 4) / (n + 1)`, the iterates converge to `0` yet
`((n : ℝ) + 1) * x_n ^ 2 → +∞` as `n → ∞`, showing that `2 c m > 1` in
`ProbabilityTheory.robbinsMonroIter_l2_rate_harmonic` cannot be relaxed to `c > 0`. -/
theorem robbinsMonroIter_harmonic_gain_one_fourth_diverge :
    Tendsto (robbinsMonroIter id (polyStepSize (1 / 4) 1 1) 0 (1 : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦
        ((n : ℝ) + 1) * (robbinsMonroIter id (polyStepSize (1 / 4) 1 1) 0 (1 : ℝ) n) ^ 2)
        atTop atTop := by
  let x : ℕ → ℝ := robbinsMonroIter id (polyStepSize (1 / 4) 1 1) 0 (1 : ℝ)
  have hx_prod : ∀ n : ℕ, x n = ∏ k ∈ Finset.range n, (1 - 1 * polyStepSize (1 / 4) 1 1 k) := by
    intro n
    dsimp only [x]
    rw [robbinsMonroIter_scalar_id_zero_eq_prod, one_mul]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [one_mul, polyStepSize_apply, Real.rpow_one]
  have ha_rm : IsRobbinsMonroStepSize (polyStepSize (1 / 4) 1 1) :=
    isRobbinsMonroStepSize_polyStepSize_one (by norm_num) one_pos
  have hx_tendsto : Tendsto x atTop (𝓝 0) := by
    have hprod := tendsto_prod_one_sub_mul_zero ha_rm.nonneg ha_rm.not_summable one_pos
      (m := 0) (fun k _ ↦ by
        rw [one_mul, polyStepSize_apply, Real.rpow_one]
        have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        exact (div_le_div_of_nonneg_left (by norm_num) one_pos hk).trans (by norm_num))
    refine hprod.congr fun n ↦ ?_
    rw [Nat.Ico_zero_eq_range, ← hx_prod n]
  have hx_pow4 : ∀ n : ℕ, 1 ≤ n → (3 / 4 : ℝ) ^ 4 / (n : ℝ) ≤ x n ^ 4 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have hx1 : x 1 = 3 / 4 := by
        dsimp only [x]
        simp only [robbinsMonroIter_succ, robbinsMonroIter_zero, id_eq, Pi.zero_apply, add_zero,
          Nat.cast_zero, zero_add, polyStepSize_apply, Real.rpow_one, smul_eq_mul]
        norm_num
      rw [hx1, Nat.cast_one, div_one]
    | succ k hk ih =>
      have hx_step : x (k + 1) = (1 - 1 / (4 * ((k : ℝ) + 1))) * x k := by
        dsimp only [x]
        rw [robbinsMonroIter_succ]
        simp only [id_eq, Pi.zero_apply, add_zero, polyStepSize_apply, Real.rpow_one, smul_eq_mul]
        field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hfactor : (k : ℝ) / ((k : ℝ) + 1) ≤ (1 - 1 / (4 * ((k : ℝ) + 1))) ^ 4 := by
        have h1 : 1 - 1 / (4 * ((k : ℝ) + 1)) =
            (4 * ((k : ℝ) + 1) - 1) / (4 * ((k : ℝ) + 1)) := by
          field_simp [hk1_pos.ne']
        rw [h1, div_pow, div_le_div_iff₀ hk1_pos (by positivity)]
        have hdiff : (4 * ((k : ℝ) + 1) - 1) ^ 4 * ((k : ℝ) + 1) -
            (k : ℝ) * (4 * ((k : ℝ) + 1)) ^ 4 =
            (96 * (k : ℝ) ^ 2 + 176 * (k : ℝ) + 81) * ((k : ℝ) + 1) := by ring
        nlinarith
      calc
        (3 / 4 : ℝ) ^ 4 / ((k + 1 : ℕ) : ℝ)
          = ((k : ℝ) / ((k : ℝ) + 1)) * ((3 / 4 : ℝ) ^ 4 / (k : ℝ)) := by
              push_cast
              field_simp [hk_pos.ne', hk1_pos.ne']
        _ ≤ (1 - 1 / (4 * ((k : ℝ) + 1))) ^ 4 * x k ^ 4 :=
              mul_le_mul hfactor ih (by positivity) (by positivity)
        _ = x (k + 1) ^ 4 := by rw [hx_step, mul_pow]
  refine ⟨hx_tendsto, ?_⟩
  have hdiv : Tendsto (fun n : ℕ ↦ (9 / 16 : ℝ) * √(n : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num)
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_atTop_mono' atTop ?_ hdiv
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hx2_ge : (9 / 16 : ℝ) / √(n : ℝ) ≤ x n ^ 2 := by
    have hsqrt := Real.sqrt_le_sqrt (hx_pow4 n hn)
    have hlhs : √((3 / 4 : ℝ) ^ 4 / (n : ℝ)) = (9 / 16 : ℝ) / √(n : ℝ) := by
      rw [Real.sqrt_div (by positivity), show (3 / 4 : ℝ) ^ 4 = (9 / 16 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hrhs : √(x n ^ 4) = x n ^ 2 := by
      rw [show x n ^ 4 = (x n ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
    linarith
  calc
    (9 / 16 : ℝ) * √(n : ℝ)
      = (n : ℝ) * ((9 / 16 : ℝ) / √(n : ℝ)) := by
          field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
          rw [Real.sq_sqrt hn_pos.le]
    _ ≤ ((n : ℝ) + 1) * ((9 / 16 : ℝ) / √(n : ℝ)) := by
          gcongr
          linarith
    _ ≤ ((n : ℝ) + 1) * x n ^ 2 := by
          gcongr

end Witnesses

end ProbabilityTheory
