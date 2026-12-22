module

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Analysis.Convex.Deriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Holder

/-!
# Kushner–Yin Projected Robbins–Monro Stochastic Approximation with Biased Gradient Estimates

This module develops projected Robbins–Monro stochastic approximation onto nonempty complete and
compact convex sets in real inner product spaces and closed intervals `[a, b] ⊆ ℝ` in the presence
of biased stochastic gradient or operator estimates, following Kushner and Yin (*Stochastic
Approximation and Recursive Algorithms and Applications*, 2nd ed., Springer, 2003, Ch. 5,
§§5.2–5.4, p. 127) and Robbins and Siegmund (1971), all proved under standard Lean axioms:

1. **Hilbert-space projected Robbins–Monro recursion and projection residual**
   (`ProbabilityTheory.projRobbinsMonroStep`, `ProbabilityTheory.projRobbinsMonroResidual`,
   `ProbabilityTheory.projRobbinsMonroIter`): metric-projected update
   `Π_K(x - γ • gHat)` onto a nonempty complete convex set `K ⊆ E`, Fejér non-expansiveness toward
   points of `K`, the Kushner–Yin drift-noise-projection decomposition, trajectory invariance in
   `K`, and strong adaptedness along a discrete filtration.
2. **One-dimensional interval `[a, b]` specialization and Hilbert-projection bridge**
   (`ProbabilityTheory.projIcc`, `ProbabilityTheory.projIccRobbinsMonroStep`,
   `ProbabilityTheory.projIccRobbinsMonroResidual`, `ProbabilityTheory.projIccRobbinsMonroIter`):
   explicit interval clamping `max (min x b) a`, `1`-Lipschitz continuity, exact identification
   with `GameTheory.hilbertProjection` on `Set.Icc a b` for `a ≤ b`, and trajectory compatibility.
3. **Robbins–Siegmund drift inequality and Kushner–Yin almost-sure convergence**
   (`ProbabilityTheory.norm_condExp_le_sqrt_of_condExp_norm_sq_le`,
   `ProbabilityTheory.abs_condExp_le_div_sqrt_of_condExp_sq_le`,
   `ProbabilityTheory.isAlmostSupermartingale_projRobbinsMonro`,
   `ProbabilityTheory.ae_tendsto_projRobbinsMonro`,
   `ProbabilityTheory.ae_tendsto_projIccRobbinsMonro`,
   `ProbabilityTheory.ae_tendsto_projIccRobbinsMonro_of_condMSE`): conditional Cauchy–Schwarz bias
   bounds from conditional mean-square error bounds, the Robbins–Siegmund almost-supermartingale
   quadruple for `‖X_n - xStar‖^2` with bounded conditional second moment and summable weighted
   conditional bias, and almost-sure convergence `X_n → xStar` on compact convex sets in complete
   real inner product spaces and on `[a, b] ⊆ ℝ`.
4. **One-dimensional convexity, derivative continuity, and variational coercivity on `[a, b]`**
   (`ProbabilityTheory.monotoneOn_and_continuousOn_deriv_of_convexOn_Icc`,
   `ProbabilityTheory.isMinOn_iff_pos_mul_deriv_of_unique_zero_Icc`,
   `ProbabilityTheory.pos_mul_deriv_of_strictConvexOn_isMinOn_Icc`): monotonicity and automatic
   continuity of derivatives of convex functions on `[a, b]`, equivalence between global
   minimization and `(x - xStar) * F'(x) > 0` when `F'` vanishes at most at `xStar`, and strict
   variational coercivity at interior or boundary minimizers of strictly convex functions.
5. **Boundary, strict-maximizer sharpness, and stochastic non-vacuity witnesses**
   (`ProbabilityTheory.tendsto_projIccRobbinsMonroIter_boundary_witness`,
   `ProbabilityTheory.tendsto_projIccRobbinsMonro_strictMax_witness`,
   `ProbabilityTheory.exists_nontrivial_biased_projIccRobbinsMonro_bool`).

## Main declarations

* `ProbabilityTheory.projRobbinsMonroStep`, `ProbabilityTheory.projRobbinsMonroResidual`,
  `ProbabilityTheory.projRobbinsMonroIter`,
  `ProbabilityTheory.projRobbinsMonroStep_eq_add_residual`,
  `ProbabilityTheory.stronglyAdapted_projRobbinsMonroIter`: Hilbert-space projected Robbins–Monro
  update, projection residual, trajectory, drift-noise-residual decomposition, and adaptedness.
* `ProbabilityTheory.projIcc`, `ProbabilityTheory.projIcc_eq_hilbertProjection`,
  `ProbabilityTheory.projIccRobbinsMonroStep`, `ProbabilityTheory.projIccRobbinsMonroResidual`,
  `ProbabilityTheory.projIccRobbinsMonroIter`,
  `ProbabilityTheory.projIccRobbinsMonroIter_eq_projRobbinsMonroIter`: interval clamping on
  `Set.Icc a b` and exact specialization from `GameTheory.hilbertProjection`.
* `ProbabilityTheory.norm_condExp_le_sqrt_of_condExp_norm_sq_le`,
  `ProbabilityTheory.abs_condExp_le_div_sqrt_of_condExp_sq_le`,
  `ProbabilityTheory.isAlmostSupermartingale_projRobbinsMonro`,
  `ProbabilityTheory.ae_tendsto_projRobbinsMonro`,
  `ProbabilityTheory.ae_tendsto_projIccRobbinsMonro`,
  `ProbabilityTheory.ae_tendsto_projIccRobbinsMonro_of_condMSE`: conditional Cauchy–Schwarz bias
  bounds, Robbins–Siegmund drift quadruple, and Kushner–Yin almost-sure convergence theorems.
* `ProbabilityTheory.monotoneOn_and_continuousOn_deriv_of_convexOn_Icc`,
  `ProbabilityTheory.isMinOn_iff_pos_mul_deriv_of_unique_zero_Icc`,
  `ProbabilityTheory.pos_mul_deriv_of_strictConvexOn_isMinOn_Icc`: convex derivative continuity and
  one-dimensional variational coercivity on `Set.Icc a b`.
* `ProbabilityTheory.tendsto_projIccRobbinsMonroIter_boundary_witness`,
  `ProbabilityTheory.tendsto_projIccRobbinsMonro_strictMax_witness`,
  `ProbabilityTheory.exists_nontrivial_biased_projIccRobbinsMonro_bool`: active-boundary,
  strict-maximizer divergence, and nontrivial biased stochastic witnesses.

## References

* Yoshiaki Inoue, Michel Mandjes, Liron Ravner, *Structure-Aware Online Optimization of the Age
  of Information with Unknown System Statistics*, arXiv:2610.13142 (2026) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace ProbabilityTheory

/-! ### Hilbert-space projected Robbins–Monro step, residual, and trajectory -/

section HilbertProjRobbinsMonro

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One step `Π_K(x - γ • gHat)` of projected Robbins–Monro stochastic approximation onto a nonempty
complete convex subset `K ⊆ E` with step size `γ : ℝ`, current iterate `x : E`, and stochastic
direction estimate `gHat : E`. -/
noncomputable def projRobbinsMonroStep (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (γ : ℝ) (x gHat : E) : E :=
  GameTheory.hilbertProjection K hne hcomp hconv (x - γ • gHat)

/-- Function-level definitional expansion of `ProbabilityTheory.projRobbinsMonroStep`. -/
theorem projRobbinsMonroStep_def (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (γ : ℝ) :
    projRobbinsMonroStep K hne hcomp hconv γ =
      fun x gHat ↦ GameTheory.hilbertProjection K hne hcomp hconv (x - γ • gHat) := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.projRobbinsMonroStep`. -/
@[simp, grind =]
theorem projRobbinsMonroStep_apply (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (γ : ℝ) (x gHat : E) :
    projRobbinsMonroStep K hne hcomp hconv γ x gHat =
      GameTheory.hilbertProjection K hne hcomp hconv (x - γ • gHat) := by
  rfl

/-- Every projected Robbins–Monro update belongs to the constraint set `K`. -/
theorem projRobbinsMonroStep_mem (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (γ : ℝ) (x gHat : E) :
    projRobbinsMonroStep K hne hcomp hconv γ x gHat ∈ K :=
  GameTheory.hilbertProjection_mem K hne hcomp hconv (x - γ • gHat)

/-- Fejér non-expansiveness of `ProbabilityTheory.projRobbinsMonroStep` toward any feasible point
`y ∈ K`: projecting onto `K` does not increase distance to `y`. -/
theorem norm_projRobbinsMonroStep_sub_le {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (γ : ℝ) (x gHat : E) {y : E} (hy : y ∈ K) :
    ‖projRobbinsMonroStep K hne hcomp hconv γ x gHat - y‖ ≤ ‖(x - γ • gHat) - y‖ := by
  have hlip := (GameTheory.lipschitzWith_one_hilbertProjection K hne hcomp hconv).dist_le_mul
    (x - γ • gHat) y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    GameTheory.hilbertProjection_eq_self hne hcomp hconv hy] at hlip
  exact hlip

/-- The Kushner–Yin boundary projection residual
`projRobbinsMonroStep K hne hcomp hconv γ x gHat - (x - γ • gHat)` correcting an unconstrained step
back onto `K`. -/
noncomputable def projRobbinsMonroResidual (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (γ : ℝ) (x gHat : E) : E :=
  projRobbinsMonroStep K hne hcomp hconv γ x gHat - (x - γ • gHat)

/-- Function-level definitional expansion of `ProbabilityTheory.projRobbinsMonroResidual`. -/
theorem projRobbinsMonroResidual_def (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (γ : ℝ) :
    projRobbinsMonroResidual K hne hcomp hconv γ =
      fun x gHat ↦ projRobbinsMonroStep K hne hcomp hconv γ x gHat - (x - γ • gHat) := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.projRobbinsMonroResidual`. -/
@[simp, grind =]
theorem projRobbinsMonroResidual_apply (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (γ : ℝ) (x gHat : E) :
    projRobbinsMonroResidual K hne hcomp hconv γ x gHat =
      GameTheory.hilbertProjection K hne hcomp hconv (x - γ • gHat) - (x - γ • gHat) := by
  rfl

/-- Kushner–Yin decomposition of a projected Robbins–Monro step into mean drift `-γ • H x`,
observation error `γ • (H x - gHat)`, and boundary projection residual. -/
theorem projRobbinsMonroStep_eq_add_residual (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (H : E → E) (γ : ℝ) (x gHat : E) :
    projRobbinsMonroStep K hne hcomp hconv γ x gHat =
      x - γ • H x + γ • (H x - gHat) + projRobbinsMonroResidual K hne hcomp hconv γ x gHat := by
  simp only [projRobbinsMonroStep_apply, projRobbinsMonroResidual_apply, smul_sub]
  abel

/-- Recursive projected Robbins–Monro trajectory `x_{n+1} = Π_K(x_n - γ_n • gHat_n)` starting from
`x₀ : E` with step-size schedule `γ : ℕ → ℝ` and direction sequence `gHat : ℕ → E`. -/
noncomputable def projRobbinsMonroIter (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (γ : ℕ → ℝ) (gHat : ℕ → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | n + 1 =>
    projRobbinsMonroStep K hne hcomp hconv (γ n)
      (projRobbinsMonroIter K hne hcomp hconv γ gHat x₀ n) (gHat n)

/-- Structural recursion formula for `ProbabilityTheory.projRobbinsMonroIter`. -/
theorem projRobbinsMonroIter_def (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (γ : ℕ → ℝ) (gHat : ℕ → E) (x₀ : E) (n : ℕ) :
    projRobbinsMonroIter K hne hcomp hconv γ gHat x₀ n =
      match n with
      | 0 => x₀
      | m + 1 =>
        projRobbinsMonroStep K hne hcomp hconv (γ m)
          (projRobbinsMonroIter K hne hcomp hconv γ gHat x₀ m) (gHat m) := by
  cases n <;> rfl

/-- At step `0`, `ProbabilityTheory.projRobbinsMonroIter` equals the initial point `x₀`. -/
@[simp, grind =]
theorem projRobbinsMonroIter_zero (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (γ : ℕ → ℝ) (gHat : ℕ → E) (x₀ : E) :
    projRobbinsMonroIter K hne hcomp hconv γ gHat x₀ 0 = x₀ := by
  rfl

/-- One-step recursion for `ProbabilityTheory.projRobbinsMonroIter`. -/
@[simp, grind =]
theorem projRobbinsMonroIter_succ (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (γ : ℕ → ℝ) (gHat : ℕ → E) (x₀ : E) (n : ℕ) :
    projRobbinsMonroIter K hne hcomp hconv γ gHat x₀ (n + 1) =
      projRobbinsMonroStep K hne hcomp hconv (γ n)
        (projRobbinsMonroIter K hne hcomp hconv γ gHat x₀ n) (gHat n) := by
  rfl

/-- Forward invariance of `K` along `ProbabilityTheory.projRobbinsMonroIter` whenever `x₀ ∈ K`. -/
theorem projRobbinsMonroIter_mem {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (γ : ℕ → ℝ) (gHat : ℕ → E) {x₀ : E} (hx₀ : x₀ ∈ K) (n : ℕ) :
    projRobbinsMonroIter K hne hcomp hconv γ gHat x₀ n ∈ K := by
  induction n with
  | zero => exact hx₀
  | succ m _ => exact projRobbinsMonroStep_mem K hne hcomp hconv _ _ _

/-- Kushner–Yin drift, estimation-error, and projection-residual expansion for one step of
`ProbabilityTheory.projRobbinsMonroIter`. -/
theorem projRobbinsMonroIter_succ_eq_residual (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (H : E → E) (γ : ℕ → ℝ) (gHat : ℕ → E) (x₀ : E) (n : ℕ) :
    projRobbinsMonroIter K hne hcomp hconv γ gHat x₀ (n + 1) =
      projRobbinsMonroIter K hne hcomp hconv γ gHat x₀ n -
        γ n • H (projRobbinsMonroIter K hne hcomp hconv γ gHat x₀ n) +
        γ n • (H (projRobbinsMonroIter K hne hcomp hconv γ gHat x₀ n) - gHat n) +
        projRobbinsMonroResidual K hne hcomp hconv (γ n)
          (projRobbinsMonroIter K hne hcomp hconv γ gHat x₀ n) (gHat n) := by
  rw [projRobbinsMonroIter_succ]
  exact projRobbinsMonroStep_eq_add_residual K hne hcomp hconv H (γ n)
    (projRobbinsMonroIter K hne hcomp hconv γ gHat x₀ n) (gHat n)

/-- Strong adaptedness of random projected Robbins–Monro trajectories when `X₀` is strongly
`ℱ 0`-measurable and each direction estimate `gHat n` is strongly `ℱ (n + 1)`-measurable. -/
theorem stronglyAdapted_projRobbinsMonroIter {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (γ : ℕ → ℝ) {gHat : ℕ → Ω → E}
    (hgHat : ∀ n, StronglyMeasurable[ℱ (n + 1)] (gHat n)) {X₀ : Ω → E}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) :
    StronglyAdapted ℱ
      (fun n ω ↦ projRobbinsMonroIter K hne hcomp hconv γ (fun k ↦ gHat k ω) (X₀ ω) n) := by
  intro n
  induction n with
  | zero => exact hX₀
  | succ k ih =>
    have hcont := GameTheory.continuous_hilbertProjection K hne hcomp hconv
    have hsub : StronglyMeasurable[ℱ (k + 1)]
        (fun ω ↦ projRobbinsMonroIter K hne hcomp hconv γ (fun j ↦ gHat j ω) (X₀ ω) k -
          γ k • gHat k ω) :=
      (ih.mono (ℱ.mono k.le_succ)).sub ((hgHat k).const_smul (γ k))
    exact hcont.comp_stronglyMeasurable hsub

end HilbertProjRobbinsMonro

/-! ### One-dimensional interval `[a, b]` projected Robbins–Monro specialization -/

section IntervalProjRobbinsMonro

/-- Scalar clamping map `max (min x b) a` onto the closed interval `[a, b] ⊆ ℝ`. -/
def projIcc (a b x : ℝ) : ℝ :=
  max (min x b) a

/-- Function-level definitional expansion of `ProbabilityTheory.projIcc`. -/
theorem projIcc_def (a b : ℝ) : projIcc a b = fun x ↦ max (min x b) a := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.projIcc`. -/
@[simp, grind =]
theorem projIcc_apply (a b x : ℝ) : projIcc a b x = max (min x b) a := by
  rfl

/-- Whenever `a ≤ b`, `projIcc a b x` belongs to `Set.Icc a b`. -/
theorem projIcc_mem_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) : projIcc a b x ∈ Set.Icc a b :=
  ⟨le_max_right _ _, max_le (min_le_right x b) hab⟩

/-- Points already in `Set.Icc a b` are fixed by `ProbabilityTheory.projIcc`. -/
theorem projIcc_eq_self {a b x : ℝ} (hx : x ∈ Set.Icc a b) : projIcc a b x = x := by
  rw [projIcc_apply, min_eq_left hx.2, max_eq_left hx.1]

/-- For `a ≤ b` and `x ≤ a`, `projIcc a b x` evaluates to the left endpoint `a`. -/
theorem projIcc_of_le_left {a b x : ℝ} (hab : a ≤ b) (hx : x ≤ a) : projIcc a b x = a := by
  rw [projIcc_apply, min_eq_left (hx.trans hab), max_eq_right hx]

/-- For `a ≤ b` and `b ≤ x`, `projIcc a b x` evaluates to the right endpoint `b`. -/
theorem projIcc_of_ge_right {a b x : ℝ} (hab : a ≤ b) (hx : b ≤ x) : projIcc a b x = b := by
  rw [projIcc_apply, min_eq_right hx, max_eq_left hab]

/-- `1`-Lipschitz non-expansiveness of `ProbabilityTheory.projIcc`. -/
theorem lipschitzWith_one_projIcc (a b : ℝ) : LipschitzWith 1 (projIcc a b) := by
  have hmin : LipschitzWith 1 (fun x : ℝ ↦ min x b) := by
    simpa using LipschitzWith.id.min (LipschitzWith.const b)
  simpa [projIcc_def] using hmin.max (LipschitzWith.const a)

/-- Non-expansiveness of `ProbabilityTheory.projIcc` in absolute value for all `a, b, x, y : ℝ`. -/
theorem abs_projIcc_sub_projIcc_le (a b x y : ℝ) :
    |projIcc a b x - projIcc a b y| ≤ |x - y| := by
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
    (lipschitzWith_one_projIcc a b).dist_le_mul x y

/-- Exact identification of `ProbabilityTheory.projIcc` with the Hilbert metric projection onto
`Set.Icc a b` whenever `a ≤ b`. -/
theorem projIcc_eq_hilbertProjection {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    projIcc a b x =
      GameTheory.hilbertProjection (Set.Icc a b) (Set.nonempty_Icc.mpr hab)
        isClosed_Icc.isComplete (convex_Icc a b) x := by
  rw [GameTheory.eq_hilbertProjection_iff]
  refine ⟨projIcc_mem_Icc hab x, fun y hy ↦ ?_⟩
  rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
  rcases lt_trichotomy x a with hxa | rfl | hax
  · rw [projIcc_of_le_left hab hxa.le]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.1) (sub_nonpos.mpr hxa.le)
  · rw [projIcc_eq_self ⟨le_rfl, hab⟩, sub_self, mul_zero]
  · rcases le_or_gt x b with hxb | hbx
    · rw [projIcc_eq_self ⟨hax.le, hxb⟩, sub_self, mul_zero]
    · rw [projIcc_of_ge_right hab hbx.le]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.2) (sub_nonneg.mpr hbx.le)

/-- One step `projIcc a b (x - γ * gHat)` of scalar projected Robbins–Monro stochastic
approximation on `[a, b] ⊆ ℝ`. -/
def projIccRobbinsMonroStep (a b γ x gHat : ℝ) : ℝ :=
  projIcc a b (x - γ * gHat)

/-- Function-level definitional expansion of `ProbabilityTheory.projIccRobbinsMonroStep`. -/
theorem projIccRobbinsMonroStep_def (a b γ : ℝ) :
    projIccRobbinsMonroStep a b γ = fun x gHat ↦ projIcc a b (x - γ * gHat) := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.projIccRobbinsMonroStep`. -/
@[simp, grind =]
theorem projIccRobbinsMonroStep_apply (a b γ x gHat : ℝ) :
    projIccRobbinsMonroStep a b γ x gHat = projIcc a b (x - γ * gHat) := by
  rfl

/-- Whenever `a ≤ b`, `projIccRobbinsMonroStep a b γ x gHat` belongs to `Set.Icc a b`. -/
theorem projIccRobbinsMonroStep_mem_Icc {a b : ℝ} (hab : a ≤ b) (γ x gHat : ℝ) :
    projIccRobbinsMonroStep a b γ x gHat ∈ Set.Icc a b :=
  projIcc_mem_Icc hab (x - γ * gHat)

/-- Compatibility of `ProbabilityTheory.projIccRobbinsMonroStep` with
`ProbabilityTheory.projRobbinsMonroStep` on `Set.Icc a b` for `a ≤ b`. -/
theorem projIccRobbinsMonroStep_eq_projRobbinsMonroStep {a b : ℝ} (hab : a ≤ b) (γ x gHat : ℝ) :
    projIccRobbinsMonroStep a b γ x gHat =
      projRobbinsMonroStep (Set.Icc a b) (Set.nonempty_Icc.mpr hab)
        isClosed_Icc.isComplete (convex_Icc a b) γ x gHat := by
  rw [projIccRobbinsMonroStep_apply, projRobbinsMonroStep_apply, smul_eq_mul,
    projIcc_eq_hilbertProjection hab]

/-- Scalar boundary projection residual `projIccRobbinsMonroStep a b γ x gHat - (x - γ * gHat)` on
`[a, b] ⊆ ℝ`. -/
def projIccRobbinsMonroResidual (a b γ x gHat : ℝ) : ℝ :=
  projIccRobbinsMonroStep a b γ x gHat - (x - γ * gHat)

/-- Function-level definitional expansion of `ProbabilityTheory.projIccRobbinsMonroResidual`. -/
theorem projIccRobbinsMonroResidual_def (a b γ : ℝ) :
    projIccRobbinsMonroResidual a b γ =
      fun x gHat ↦ projIccRobbinsMonroStep a b γ x gHat - (x - γ * gHat) := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.projIccRobbinsMonroResidual`. -/
@[simp, grind =]
theorem projIccRobbinsMonroResidual_apply (a b γ x gHat : ℝ) :
    projIccRobbinsMonroResidual a b γ x gHat =
      projIcc a b (x - γ * gHat) - (x - γ * gHat) := by
  rfl

/-- Scalar Kushner–Yin drift-noise-residual decomposition for `projIccRobbinsMonroStep`. -/
theorem projIccRobbinsMonroStep_eq_add_residual (a b : ℝ) (H : ℝ → ℝ) (γ x gHat : ℝ) :
    projIccRobbinsMonroStep a b γ x gHat =
      x - γ * H x + γ * (H x - gHat) + projIccRobbinsMonroResidual a b γ x gHat := by
  simp only [projIccRobbinsMonroStep_apply, projIccRobbinsMonroResidual_apply]
  ring

/-- Compatibility of `ProbabilityTheory.projIccRobbinsMonroResidual` with
`ProbabilityTheory.projRobbinsMonroResidual` on `Set.Icc a b` for `a ≤ b`. -/
theorem projIccRobbinsMonroResidual_eq_projRobbinsMonroResidual {a b : ℝ} (hab : a ≤ b)
    (γ x gHat : ℝ) :
    projIccRobbinsMonroResidual a b γ x gHat =
      projRobbinsMonroResidual (Set.Icc a b) (Set.nonempty_Icc.mpr hab)
        isClosed_Icc.isComplete (convex_Icc a b) γ x gHat := by
  rw [projIccRobbinsMonroResidual_apply, projRobbinsMonroResidual_apply, smul_eq_mul,
    projIcc_eq_hilbertProjection hab]

/-- Recursive projected Robbins–Monro trajectory on `[a, b] ⊆ ℝ` starting from `x₀ : ℝ`. -/
def projIccRobbinsMonroIter (a b : ℝ) (γ : ℕ → ℝ) (gHat : ℕ → ℝ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 =>
    projIccRobbinsMonroStep a b (γ n) (projIccRobbinsMonroIter a b γ gHat x₀ n) (gHat n)

/-- Structural recursion formula for `ProbabilityTheory.projIccRobbinsMonroIter`. -/
theorem projIccRobbinsMonroIter_def (a b : ℝ) (γ : ℕ → ℝ) (gHat : ℕ → ℝ) (x₀ : ℝ) (n : ℕ) :
    projIccRobbinsMonroIter a b γ gHat x₀ n =
      match n with
      | 0 => x₀
      | m + 1 =>
        projIccRobbinsMonroStep a b (γ m) (projIccRobbinsMonroIter a b γ gHat x₀ m) (gHat m) := by
  cases n <;> rfl

/-- At step `0`, `ProbabilityTheory.projIccRobbinsMonroIter` equals `x₀`. -/
@[simp, grind =]
theorem projIccRobbinsMonroIter_zero (a b : ℝ) (γ : ℕ → ℝ) (gHat : ℕ → ℝ) (x₀ : ℝ) :
    projIccRobbinsMonroIter a b γ gHat x₀ 0 = x₀ := by
  rfl

/-- One-step recursion for `ProbabilityTheory.projIccRobbinsMonroIter`. -/
@[simp, grind =]
theorem projIccRobbinsMonroIter_succ (a b : ℝ) (γ : ℕ → ℝ) (gHat : ℕ → ℝ) (x₀ : ℝ) (n : ℕ) :
    projIccRobbinsMonroIter a b γ gHat x₀ (n + 1) =
      projIccRobbinsMonroStep a b (γ n) (projIccRobbinsMonroIter a b γ gHat x₀ n) (gHat n) := by
  rfl

/-- Forward invariance of `Set.Icc a b` along `projIccRobbinsMonroIter` when `a ≤ b` and
`x₀ ∈ Set.Icc a b`. -/
theorem projIccRobbinsMonroIter_mem_Icc {a b : ℝ} (hab : a ≤ b) (γ : ℕ → ℝ) (gHat : ℕ → ℝ)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) (n : ℕ) :
    projIccRobbinsMonroIter a b γ gHat x₀ n ∈ Set.Icc a b := by
  induction n with
  | zero => exact hx₀
  | succ m _ => exact projIcc_mem_Icc hab _

/-- Kushner–Yin drift, estimation-error, and projection-residual expansion for one step of
`ProbabilityTheory.projIccRobbinsMonroIter`. -/
theorem projIccRobbinsMonroIter_succ_eq_residual (a b : ℝ) (H : ℝ → ℝ) (γ : ℕ → ℝ)
    (gHat : ℕ → ℝ) (x₀ : ℝ) (n : ℕ) :
    projIccRobbinsMonroIter a b γ gHat x₀ (n + 1) =
      projIccRobbinsMonroIter a b γ gHat x₀ n -
        γ n * H (projIccRobbinsMonroIter a b γ gHat x₀ n) +
        γ n * (H (projIccRobbinsMonroIter a b γ gHat x₀ n) - gHat n) +
        projIccRobbinsMonroResidual a b (γ n)
          (projIccRobbinsMonroIter a b γ gHat x₀ n) (gHat n) := by
  rw [projIccRobbinsMonroIter_succ]
  exact projIccRobbinsMonroStep_eq_add_residual a b H (γ n)
    (projIccRobbinsMonroIter a b γ gHat x₀ n) (gHat n)

/-- Exact trajectory bridge identifying `ProbabilityTheory.projIccRobbinsMonroIter` with
`ProbabilityTheory.projRobbinsMonroIter` on `Set.Icc a b` when `a ≤ b`. -/
theorem projIccRobbinsMonroIter_eq_projRobbinsMonroIter {a b : ℝ} (hab : a ≤ b) (γ : ℕ → ℝ)
    (gHat : ℕ → ℝ) (x₀ : ℝ) (n : ℕ) :
    projIccRobbinsMonroIter a b γ gHat x₀ n =
      projRobbinsMonroIter (Set.Icc a b) (Set.nonempty_Icc.mpr hab)
        isClosed_Icc.isComplete (convex_Icc a b) γ gHat x₀ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [projIccRobbinsMonroIter_succ, projRobbinsMonroIter_succ, ih,
      projIccRobbinsMonroStep_eq_projRobbinsMonroStep hab]

/-- Strong adaptedness of random scalar projected Robbins–Monro trajectories on `[a, b]`. -/
theorem stronglyAdapted_projIccRobbinsMonroIter {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} (a b : ℝ) (γ : ℕ → ℝ) {gHat : ℕ → Ω → ℝ}
    (hgHat : ∀ n, StronglyMeasurable[ℱ (n + 1)] (gHat n)) {X₀ : Ω → ℝ}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) :
    StronglyAdapted ℱ
      (fun n ω ↦ projIccRobbinsMonroIter a b γ (fun k ↦ gHat k ω) (X₀ ω) n) := by
  intro n
  induction n with
  | zero => exact hX₀
  | succ k ih =>
    have hcont : Continuous (projIcc a b) := (lipschitzWith_one_projIcc a b).continuous
    have hsub : StronglyMeasurable[ℱ (k + 1)]
        (fun ω ↦ projIccRobbinsMonroIter a b γ (fun j ↦ gHat j ω) (X₀ ω) k -
          γ k * gHat k ω) :=
      (ih.mono (ℱ.mono k.le_succ)).sub (stronglyMeasurable_const.mul (hgHat k))
    exact hcont.comp_stronglyMeasurable hsub

end IntervalProjRobbinsMonro

/-! ### Conditional Cauchy–Schwarz, Robbins–Siegmund drift, and Kushner–Yin convergence -/

section KushnerYinConvergence

private lemma continuousOn_comp_stronglyMeasurable {Ω E F : Type*} {m : MeasurableSpace Ω}
    [PseudoMetricSpace E] [TopologicalSpace F]
    {K : Set E} {H : E → F} (hH : ContinuousOn H K) {f : Ω → E} (hf : StronglyMeasurable[m] f)
    (hmem : ∀ ω, f ω ∈ K) :
    StronglyMeasurable[m] (fun ω ↦ H (f ω)) := by
  let fK : Ω → ↥K := fun ω ↦ ⟨f ω, hmem ω⟩
  have hfK : StronglyMeasurable[m] fK :=
    (Embedding.comp_stronglyMeasurable_iff (m := m) Topology.IsEmbedding.subtypeVal).mp hf
  exact (continuousOn_iff_continuous_domRestrict.mp hH).comp_stronglyMeasurable hfK

private lemma stronglyMeasurable_ite_mem_closed {Ω E : Type*} {m : MeasurableSpace Ω}
    [PseudoMetricSpace E]
    {K : Set E} (hK : IsClosed K) {f : Ω → E} (hf : StronglyMeasurable[m] f) (x₀ : E) :
    have := Classical.propDecidable
    StronglyMeasurable[m] (fun ω ↦ if f ω ∈ K then f ω else x₀) := by
  classical
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have hmeas : MeasurableSet[m] {ω | f ω ∈ K} := hK.measurableSet.preimage hf.measurable
  exact hf.ite hmeas stronglyMeasurable_const

/-- **Conditional Cauchy–Schwarz / Jensen norm bound**: for any Banach-space-valued `L^2` random
vector `f : Ω → F` and sub-`σ`-algebra `m`, if `μ[fun ω ↦ ‖f ω‖ ^ 2 | m] ≤ᵐ[μ] g`, then
`‖μ[f | m] ω‖ ≤ √(g ω)` holds `μ`-almost everywhere. -/
theorem norm_condExp_le_sqrt_of_condExp_norm_sq_le {Ω F : Type*} {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure Ω} {f : Ω → F} {g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : μ[fun ω ↦ ‖f ω‖ ^ 2 | m] ≤ᵐ[μ] g) :
    (fun ω ↦ ‖μ[f | m] ω‖) ≤ᵐ[μ] fun ω ↦ √(g ω) := by
  have hint : Integrable (fun ω ↦ ‖f ω‖ ^ (2 : ℝ)) μ := by
    simpa only [Real.rpow_two] using hf.integrable_norm_pow (by norm_num)
  have hjensen := Integrable.norm_condExp_rpow_le (m := m) (p := 2) one_le_two hint
  filter_upwards [hjensen, hg] with ω hj hle
  simp only [Real.rpow_two] at hj
  calc ‖μ[f | m] ω‖ = √(‖μ[f | m] ω‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(g ω) := Real.sqrt_le_sqrt (hj.trans hle)

/-- Scalar conditional Cauchy–Schwarz bound under a conditional mean-square error rate `C / c`:
if `f ∈ L^2(μ; ℝ)`, `0 ≤ C`, and `μ[fun ω ↦ (f ω) ^ 2 | m] ≤ᵐ[μ] fun _ ↦ C / c`, then
`|μ[f | m] ω| ≤ √C / √c` holds `μ`-almost everywhere. -/
theorem abs_condExp_le_div_sqrt_of_condExp_sq_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {f : Ω → ℝ} {C c : ℝ} (hC : 0 ≤ C) (hf : MemLp f 2 μ)
    (hsq : μ[fun ω ↦ (f ω) ^ 2 | m] ≤ᵐ[μ] fun _ ↦ C / c) :
    (fun ω ↦ |μ[f | m] ω|) ≤ᵐ[μ] fun _ ↦ √C / √c := by
  have hsq' : μ[fun ω ↦ ‖f ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ ↦ C / c := by
    simpa only [Real.norm_eq_abs, sq_abs] using hsq
  filter_upwards [norm_condExp_le_sqrt_of_condExp_norm_sq_le hf hsq'] with ω hω
  simpa only [Real.norm_eq_abs, Real.sqrt_div hC c] using hω

section HilbertRobbinsSiegmund

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}

/-- **Robbins–Siegmund Lyapunov drift quadruple for projected Robbins–Monro with biased gradient
estimates**: for an adapted process `X : ℕ → Ω → E` evolving on a nonempty complete convex set
`K ⊆ E` via `X (n + 1) =ᵐ[μ] projRobbinsMonroStep K hne hcomp hconv (γ n) (X n) (gHat n)` with
`xStar ∈ K`, bounded iterate error `‖X_n - xStar‖ ≤ R`, bounded drift `‖H(X_n)‖ ≤ M_H`,
nonnegative acute-angle alignment `0 ≤ ⟪X_n - xStar, H(X_n)⟫_ℝ`, and bounded conditional mean
squared estimation error `μ[‖H(X_n) - gHat_n‖^2 | ℱ n] ≤ᵐ[μ] M`, the squared distance
`V_n = ‖X_n - xStar‖^2` forms a Robbins–Siegmund almost-supermartingale quadruple with `β = 0`,
`D_n = 2 γ_n ⟪X_n - xStar, H(X_n)⟫_ℝ`, and
`ξ_n = 2 R γ_n ‖μ[H(X_n) - gHat_n | ℱ n]‖ + 2 (M_H^2 + M) γ_n^2`. -/
theorem isAlmostSupermartingale_projRobbinsMonro
    {K : Set E} {hne : K.Nonempty} {hcomp : IsComplete K} {hconv : Convex ℝ K}
    {H : E → E} {γ : ℕ → ℝ} {X gHat : ℕ → Ω → E} {xStar : E} {R M_H M : ℝ}
    (hxStar : xStar ∈ K)
    (hstep : ∀ n, X (n + 1) =ᵐ[μ]
      fun ω ↦ projRobbinsMonroStep K hne hcomp hconv (γ n) (X n ω) (gHat n ω))
    (hX_adp : StronglyAdapted ℱ X)
    (hHX_adp : StronglyAdapted ℱ (fun n ω ↦ H (X n ω)))
    (hB_L2 : ∀ n, MemLp (fun ω ↦ H (X n ω) - gHat n ω) 2 μ)
    (hγ : ∀ n, 0 ≤ γ n)
    (hR : ∀ n, ∀ᵐ ω ∂μ, ‖X n ω - xStar‖ ≤ R)
    (hM_H : ∀ n, ∀ᵐ ω ∂μ, ‖H (X n ω)‖ ≤ M_H)
    (hinner : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ ⟪X n ω - xStar, H (X n ω)⟫_ℝ)
    (hM : ∀ n, μ[fun ω ↦ ‖H (X n ω) - gHat n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ M) :
    IsAlmostSupermartingale
      (fun n ω ↦ ‖X n ω - xStar‖ ^ 2)
      0
      (fun n ω ↦ 2 * γ n * ⟪X n ω - xStar, H (X n ω)⟫_ℝ)
      (fun n ω ↦
        2 * R * γ n * ‖μ[fun ω' ↦ H (X n ω') - gHat n ω' | ℱ n] ω‖ +
          2 * (M_H ^ 2 + M) * γ n ^ 2)
      ℱ μ := by
  let B : ℕ → Ω → E := fun n ω ↦ H (X n ω) - gHat n ω
  let V : ℕ → Ω → ℝ := fun n ω ↦ ‖X n ω - xStar‖ ^ 2
  let D : ℕ → Ω → ℝ := fun n ω ↦ 2 * γ n * ⟪X n ω - xStar, H (X n ω)⟫_ℝ
  let ξ : ℕ → Ω → ℝ := fun n ω ↦
    2 * R * γ n * ‖μ[B n | ℱ n] ω‖ + 2 * (M_H ^ 2 + M) * γ n ^ 2
  have hΔ_meas : ∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ X n ω - xStar) :=
    fun n ↦ (hX_adp n).sub stronglyMeasurable_const
  have hV_adp : StronglyAdapted ℱ V := fun n ↦ (hΔ_meas n).norm.pow 2
  have hD_adp : StronglyAdapted ℱ D := fun n ↦ by
    let _ : MeasurableSpace Ω := ℱ n
    exact stronglyMeasurable_const.mul ((hΔ_meas n).inner (hHX_adp n))
  have hξ_adp : StronglyAdapted ℱ ξ := fun n ↦ by
    let _ : MeasurableSpace Ω := ℱ n
    exact (stronglyMeasurable_const.mul stronglyMeasurable_condExp.norm).add
      stronglyMeasurable_const
  have hΔ_L2 : ∀ n, MemLp (fun ω ↦ X n ω - xStar) 2 μ := fun n ↦
    MemLp.of_bound ((hΔ_meas n).mono (ℱ.le n)).aestronglyMeasurable R (hR n)
  have hV_int : ∀ n, Integrable (V n) μ :=
    fun n ↦ (hΔ_L2 n).integrable_norm_pow (by norm_num)
  have hHX_L2 : ∀ n, MemLp (fun ω ↦ H (X n ω)) 2 μ := fun n ↦
    MemLp.of_bound ((hHX_adp n).mono (ℱ.le n)).aestronglyMeasurable M_H (hM_H n)
  have hRM_nonneg : ∀ᵐ ω ∂μ, 0 ≤ R ∧ 0 ≤ M := by
    have hB0_nn : 0 ≤ᵐ[μ] μ[fun ω ↦ ‖B 0 ω‖ ^ 2 | ℱ 0] :=
      condExp_nonneg (ae_of_all _ fun ω ↦ sq_nonneg ‖B 0 ω‖)
    filter_upwards [hR 0, hB0_nn, hM 0] with ω hRω h0ω hMω
    exact ⟨(norm_nonneg _).trans hRω, h0ω.trans hMω⟩
  rw [isAlmostSupermartingale_iff]
  refine ⟨hV_adp, stronglyAdapted_zero ℝ ℱ, hD_adp, hξ_adp, hV_int,
    fun _ ↦ ae_of_all _ fun _ ↦ sq_nonneg _,
    fun _ ↦ EventuallyLE.rfl,
    fun n ↦ (hinner n).mono fun ω hω ↦ mul_nonneg (mul_nonneg zero_le_two (hγ n)) hω,
    fun n ↦ hRM_nonneg.mono fun ω ⟨hR0, hM0⟩ ↦ by
      simp only [Pi.zero_apply]
      have h1 : 0 ≤ 2 * R * γ n * ‖μ[B n | ℱ n] ω‖ :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hR0) (hγ n)) (norm_nonneg _)
      have h2 : 0 ≤ 2 * (M_H ^ 2 + M) * γ n ^ 2 :=
        mul_nonneg (mul_nonneg zero_le_two (add_nonneg (sq_nonneg M_H) hM0)) (sq_nonneg (γ n))
      linarith,
    fun n ↦ ?_⟩
  have hD_int : Integrable (D n) μ :=
    (memLp_one_iff_integrable.mp
      ((innerSL ℝ).memLp_of_bilin 1 (hΔ_L2 n) (hHX_L2 n))).const_mul (2 * γ n)
  have hinnerB_int : Integrable (fun ω ↦ ⟪X n ω - xStar, B n ω⟫_ℝ) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (hΔ_L2 n) (hB_L2 n))
  have hcross_int : Integrable (fun ω ↦ 2 * γ n * ⟪X n ω - xStar, B n ω⟫_ℝ) μ :=
    hinnerB_int.const_mul (2 * γ n)
  have hBsq_int : Integrable (fun ω ↦ ‖B n ω‖ ^ 2) μ :=
    (hB_L2 n).integrable_norm_pow (by norm_num)
  let W : Ω → ℝ := fun ω ↦
    (V n ω - D n ω + 2 * M_H ^ 2 * γ n ^ 2) +
      2 * γ n * ⟪X n ω - xStar, B n ω⟫_ℝ +
      2 * γ n ^ 2 * ‖B n ω‖ ^ 2
  have hdet_meas : StronglyMeasurable[ℱ n]
      (fun ω ↦ V n ω - D n ω + 2 * M_H ^ 2 * γ n ^ 2) :=
    ((hV_adp n).sub (hD_adp n)).add stronglyMeasurable_const
  have hdet_int : Integrable (fun ω ↦ V n ω - D n ω + 2 * M_H ^ 2 * γ n ^ 2) μ :=
    ((hV_int n).sub hD_int).add (integrable_const _)
  have hW_int : Integrable W μ :=
    (hdet_int.add hcross_int).add (hBsq_int.const_mul (2 * γ n ^ 2))
  have hV_le_W : V (n + 1) ≤ᵐ[μ] W := by
    filter_upwards [hstep n, hM_H n] with ω hst hMHω
    dsimp only [V, D, W, B]
    rw [hst]
    have hproj : ‖projRobbinsMonroStep K hne hcomp hconv (γ n) (X n ω) (gHat n ω) - xStar‖ ≤
        ‖(X n ω - γ n • gHat n ω) - xStar‖ :=
      norm_projRobbinsMonroStep_sub_le hne hcomp hconv (γ n) (X n ω) (gHat n ω) hxStar
    have hsq_proj : ‖projRobbinsMonroStep K hne hcomp hconv (γ n) (X n ω) (gHat n ω) - xStar‖ ^ 2 ≤
        ‖(X n ω - xStar) - γ n • gHat n ω‖ ^ 2 := by
      rw [sub_right_comm (X n ω) (γ n • gHat n ω) xStar] at hproj
      exact pow_le_pow_left₀ (norm_nonneg _) hproj 2
    have hgHat_eq : gHat n ω = H (X n ω) - (H (X n ω) - gHat n ω) := (sub_sub_cancel _ _).symm
    have hexp : ‖(X n ω - xStar) - γ n • gHat n ω‖ ^ 2 =
        ‖X n ω - xStar‖ ^ 2 - 2 * γ n * ⟪X n ω - xStar, H (X n ω)⟫_ℝ +
          2 * γ n * ⟪X n ω - xStar, H (X n ω) - gHat n ω⟫_ℝ +
          γ n ^ 2 * ‖H (X n ω) - (H (X n ω) - gHat n ω)‖ ^ 2 := by
      nth_rw 1 [hgHat_eq]
      rw [norm_sub_sq_real, real_inner_smul_right, inner_sub_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      ring
    have hnorm_gHat_sq : ‖H (X n ω) - (H (X n ω) - gHat n ω)‖ ^ 2 ≤
        2 * M_H ^ 2 + 2 * ‖H (X n ω) - gHat n ω‖ ^ 2 := by
      have htri := norm_sub_le (H (X n ω)) (H (X n ω) - gHat n ω)
      have hMH_sq : ‖H (X n ω)‖ ^ 2 ≤ M_H ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hMHω 2
      nlinarith [norm_nonneg (H (X n ω) - (H (X n ω) - gHat n ω)),
        sq_nonneg (‖H (X n ω)‖ - ‖H (X n ω) - gHat n ω‖)]
    have hγ2 : γ n ^ 2 * ‖H (X n ω) - (H (X n ω) - gHat n ω)‖ ^ 2 ≤
        2 * M_H ^ 2 * γ n ^ 2 + 2 * γ n ^ 2 * ‖H (X n ω) - gHat n ω‖ ^ 2 := by
      calc γ n ^ 2 * ‖H (X n ω) - (H (X n ω) - gHat n ω)‖ ^ 2
          ≤ γ n ^ 2 * (2 * M_H ^ 2 + 2 * ‖H (X n ω) - gHat n ω‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hnorm_gHat_sq (sq_nonneg (γ n))
        _ = 2 * M_H ^ 2 * γ n ^ 2 + 2 * γ n ^ 2 * ‖H (X n ω) - gHat n ω‖ ^ 2 := by ring
    linarith
  have hcond_mono := condExp_mono (m := ℱ n) (hV_int (n + 1)) hW_int hV_le_W
  have hcond_det : μ[fun ω ↦ V n ω - D n ω + 2 * M_H ^ 2 * γ n ^ 2 | ℱ n] =
      fun ω ↦ V n ω - D n ω + 2 * M_H ^ 2 * γ n ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le n) hdet_meas hdet_int
  have hpull_inner : μ[fun ω ↦ ⟪X n ω - xStar, B n ω⟫_ℝ | ℱ n] =ᵐ[μ]
      fun ω ↦ ⟪X n ω - xStar, μ[B n | ℱ n] ω⟫_ℝ :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) (hΔ_meas n) hinnerB_int
      ((hB_L2 n).integrable one_le_two)
  have hcond_cross : μ[fun ω ↦ 2 * γ n * ⟪X n ω - xStar, B n ω⟫_ℝ | ℱ n] ≤ᵐ[μ]
      fun ω ↦ 2 * R * γ n * ‖μ[B n | ℱ n] ω‖ := by
    have hsm : μ[fun ω ↦ 2 * γ n * ⟪X n ω - xStar, B n ω⟫_ℝ | ℱ n] =ᵐ[μ]
        (2 * γ n) • μ[fun ω ↦ ⟪X n ω - xStar, B n ω⟫_ℝ | ℱ n] := by
      rw [show (fun ω ↦ 2 * γ n * ⟪X n ω - xStar, B n ω⟫_ℝ) =
        (2 * γ n) • fun ω ↦ ⟪X n ω - xStar, B n ω⟫_ℝ by ext; simp [smul_eq_mul]]
      exact condExp_smul (2 * γ n) _ (ℱ n)
    filter_upwards [hsm, hpull_inner, hR n] with ω hs hp hRω
    simp only [Pi.smul_apply, smul_eq_mul] at hs
    rw [hs, hp]
    have hcs : ⟪X n ω - xStar, μ[B n | ℱ n] ω⟫_ℝ ≤ R * ‖μ[B n | ℱ n] ω‖ :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hRω (norm_nonneg _))
    calc 2 * γ n * ⟪X n ω - xStar, μ[B n | ℱ n] ω⟫_ℝ
        ≤ 2 * γ n * (R * ‖μ[B n | ℱ n] ω‖) :=
          mul_le_mul_of_nonneg_left hcs (mul_nonneg zero_le_two (hγ n))
      _ = 2 * R * γ n * ‖μ[B n | ℱ n] ω‖ := by ring
  have hcond_Bsq : μ[fun ω ↦ 2 * γ n ^ 2 * ‖B n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun _ ↦ 2 * M * γ n ^ 2 := by
    have hsm : μ[fun ω ↦ 2 * γ n ^ 2 * ‖B n ω‖ ^ 2 | ℱ n] =ᵐ[μ]
        (2 * γ n ^ 2) • μ[fun ω ↦ ‖B n ω‖ ^ 2 | ℱ n] := by
      rw [show (fun ω ↦ 2 * γ n ^ 2 * ‖B n ω‖ ^ 2) =
        (2 * γ n ^ 2) • fun ω ↦ ‖B n ω‖ ^ 2 by ext; simp [smul_eq_mul]]
      exact condExp_smul (2 * γ n ^ 2) _ (ℱ n)
    filter_upwards [hsm, hM n] with ω hs hm
    simp only [Pi.smul_apply, smul_eq_mul] at hs
    rw [hs]
    calc 2 * γ n ^ 2 * μ[fun ω' ↦ ‖B n ω'‖ ^ 2 | ℱ n] ω
        ≤ 2 * γ n ^ 2 * M :=
          mul_le_mul_of_nonneg_left hm (mul_nonneg zero_le_two (sq_nonneg (γ n)))
      _ = 2 * M * γ n ^ 2 := by ring
  have hcond_W : μ[W | ℱ n] =ᵐ[μ]
      (μ[fun ω ↦ V n ω - D n ω + 2 * M_H ^ 2 * γ n ^ 2 | ℱ n] +
        μ[fun ω ↦ 2 * γ n * ⟪X n ω - xStar, B n ω⟫_ℝ | ℱ n]) +
        μ[fun ω ↦ 2 * γ n ^ 2 * ‖B n ω‖ ^ 2 | ℱ n] :=
    (condExp_add (hdet_int.add hcross_int) (hBsq_int.const_mul (2 * γ n ^ 2)) (ℱ n)).trans
      ((condExp_add hdet_int hcross_int (ℱ n)).add EventuallyEq.rfl)
  filter_upwards [hcond_mono, hcond_W, hcond_cross, hcond_Bsq] with ω hmo hWω hcr hbq
  rw [hcond_det] at hWω
  simp only [Pi.add_apply, Pi.zero_apply] at hWω ⊢
  linarith

/-- **Kushner–Yin almost-sure convergence theorem for projected Robbins–Monro on compact convex
subsets of Hilbert spaces**: let `K` be a compact convex subset of a complete real inner product
space `E`, `xStar ∈ K`, `H : E → E` be continuous on `K` and strictly variatonally coercive toward
`xStar` (`∀ x ∈ K, x ≠ xStar → 0 < ⟪x - xStar, H x⟫_ℝ`), and `γ` be a Robbins–Monro step-size
schedule. If an adapted process `X : ℕ → Ω → E` satisfies `X 0 ω ∈ K` `μ`-a.e.,
`X (n + 1) =ᵐ[μ] projRobbinsMonroStep K hne hK_comp hconv (γ n) (X n) (gHat n)`,
`H(X_n) - gHat_n ∈ L^2(μ; E)`, `μ[‖H(X_n) - gHat_n‖^2 | ℱ n] ≤ᵐ[μ] M`, and
`∑_n γ_n ‖μ[H(X_n) - gHat_n | ℱ n]‖ < ∞` `μ`-almost everywhere, then `X_n(ω) → xStar` as `n → ∞`
for `μ`-almost every `ω`. -/
theorem ae_tendsto_projRobbinsMonro
    {K : Set E} {hne : K.Nonempty} {hK_comp : IsComplete K}
    (hcomp : IsCompact K) (hconv : Convex ℝ K)
    {H : E → E} {γ : ℕ → ℝ} {X gHat : ℕ → Ω → E} {xStar : E} {M : ℝ}
    (hxStar : xStar ∈ K)
    (hH_cont : ContinuousOn H K)
    (hcoerc : ∀ x ∈ K, x ≠ xStar → 0 < ⟪x - xStar, H x⟫_ℝ)
    (hγ : IsRobbinsMonroStepSize γ)
    (hX_adp : StronglyAdapted ℱ X)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω ∈ K)
    (hstep : ∀ n, X (n + 1) =ᵐ[μ]
      fun ω ↦ projRobbinsMonroStep K hne hK_comp hconv (γ n) (X n ω) (gHat n ω))
    (hB_L2 : ∀ n, MemLp (fun ω ↦ H (X n ω) - gHat n ω) 2 μ)
    (hM : ∀ n, μ[fun ω ↦ ‖H (X n ω) - gHat n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ M)
    (hbias_sum : ∀ᵐ ω ∂μ, Summable (fun n ↦
      γ n * ‖μ[fun ω' ↦ H (X n ω') - gHat n ω' | ℱ n] ω‖)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 xStar) := by
  classical
  have hX_mem : ∀ n, ∀ᵐ ω ∂μ, X n ω ∈ K := by
    intro n
    induction n with
    | zero => exact hX0
    | succ k _ =>
      filter_upwards [hstep k] with ω hω
      rw [hω]
      exact projRobbinsMonroStep_mem K hne hK_comp hconv (γ k) (X k ω) (gHat k ω)
  let X' : ℕ → Ω → E := fun n ω ↦ if X n ω ∈ K then X n ω else xStar
  have hX'_mem : ∀ n ω, X' n ω ∈ K := fun n ω ↦ by
    dsimp only [X']
    split_ifs with h
    · exact h
    · exact hxStar
  have hX'_eq : ∀ n, X' n =ᵐ[μ] X n := fun n ↦ by
    filter_upwards [hX_mem n] with ω hω
    exact ite_eq_left_iff.mpr fun h ↦ (h hω).elim
  have hX'_adp : StronglyAdapted ℱ X' := fun n ↦
    stronglyMeasurable_ite_mem_closed hcomp.isClosed (hX_adp n) xStar
  have hHX'_adp : StronglyAdapted ℱ (fun n ω ↦ H (X' n ω)) := fun n ↦
    continuousOn_comp_stronglyMeasurable hH_cont (hX'_adp n) (hX'_mem n)
  have hstep' : ∀ n, X' (n + 1) =ᵐ[μ]
      fun ω ↦ projRobbinsMonroStep K hne hK_comp hconv (γ n) (X' n ω) (gHat n ω) := fun n ↦ by
    filter_upwards [hX'_eq (n + 1), hstep n, hX'_eq n] with ω heq1 hst heq0
    rw [heq1, hst, heq0]
  have hB'_eq : ∀ n, (fun ω ↦ H (X' n ω) - gHat n ω) =ᵐ[μ]
      fun ω ↦ H (X n ω) - gHat n ω := fun n ↦ by
    filter_upwards [hX'_eq n] with ω hω
    rw [hω]
  have hB'_L2 : ∀ n, MemLp (fun ω ↦ H (X' n ω) - gHat n ω) 2 μ :=
    fun n ↦ (hB_L2 n).ae_eq (hB'_eq n).symm
  have hM' : ∀ n, μ[fun ω ↦ ‖H (X' n ω) - gHat n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ M := fun n ↦ by
    have hsq_eq : (fun ω ↦ ‖H (X' n ω) - gHat n ω‖ ^ 2) =ᵐ[μ]
        fun ω ↦ ‖H (X n ω) - gHat n ω‖ ^ 2 :=
      (hX'_eq n).mono fun ω hω ↦ by dsimp only; rw [hω]
    exact (condExp_congr_ae hsq_eq).trans_le (hM n)
  obtain ⟨xMax, _, hxMax⟩ := hcomp.exists_isMaxOn ⟨xStar, hxStar⟩
    (continuous_id.sub continuous_const).norm.continuousOn
  obtain ⟨yMax, _, hyMax⟩ := hcomp.exists_isMaxOn ⟨xStar, hxStar⟩ hH_cont.norm
  let R : ℝ := ‖xMax - xStar‖
  let M_H : ℝ := ‖H yMax‖
  have hR' : ∀ n, ∀ᵐ ω ∂μ, ‖X' n ω - xStar‖ ≤ R :=
    fun n ↦ ae_of_all _ fun ω ↦ hxMax (hX'_mem n ω)
  have hMH' : ∀ n, ∀ᵐ ω ∂μ, ‖H (X' n ω)‖ ≤ M_H :=
    fun n ↦ ae_of_all _ fun ω ↦ hyMax (hX'_mem n ω)
  have hinner' : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ ⟪X' n ω - xStar, H (X' n ω)⟫_ℝ :=
    fun n ↦ ae_of_all _ fun ω ↦ by
      by_cases hne_x : X' n ω = xStar
      · rw [hne_x, sub_self, inner_zero_left]
      · exact (hcoerc (X' n ω) (hX'_mem n ω) hne_x).le
  have hRS := isAlmostSupermartingale_projRobbinsMonro hxStar hstep' hX'_adp hHX'_adp hB'_L2
    hγ.nonneg hR' hMH' hinner' hM'
  have hξ_sum : ∀ᵐ ω ∂μ, Summable (fun n ↦
      2 * R * γ n * ‖μ[fun ω' ↦ H (X' n ω') - gHat n ω' | ℱ n] ω‖ +
        2 * (M_H ^ 2 + M) * γ n ^ 2) := by
    have hcond_all : ∀ᵐ ω ∂μ, ∀ n,
        μ[fun ω' ↦ H (X' n ω') - gHat n ω' | ℱ n] ω =
          μ[fun ω' ↦ H (X n ω') - gHat n ω' | ℱ n] ω :=
      ae_all_iff.mpr fun n ↦ condExp_congr_ae (hB'_eq n)
    filter_upwards [hbias_sum, hcond_all] with ω hb hc
    have hb' : Summable (fun n ↦
        2 * R * γ n * ‖μ[fun ω' ↦ H (X' n ω') - gHat n ω' | ℱ n] ω‖) := by
      refine (hb.mul_left (2 * R)).congr fun n ↦ ?_
      rw [hc n]
      ring
    exact hb'.add (hγ.summable_sq.mul_left (2 * (M_H ^ 2 + M)))
  obtain ⟨hD_sum_ae, hV_conv_ae⟩ :=
    hRS.ae_summable_and_exists_tendsto (ae_of_all _ fun _ ↦ summable_zero) hξ_sum
  have hφ_cont : ContinuousOn (fun x ↦ ⟪x - xStar, H x⟫_ℝ) K :=
    (continuousOn_id.sub continuousOn_const).inner hH_cont
  filter_upwards [hD_sum_ae, hV_conv_ae, ae_all_iff.mpr hX'_eq] with ω hDω ⟨r, hr_nn, hr_lim⟩ heqω
  have hnorm_lim : Tendsto (fun n ↦ ‖X' n ω - xStar‖) atTop (𝓝 (√r)) :=
    ((Real.continuous_sqrt.tendsto r).comp hr_lim).congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  have hr_eq : r = 0 := by
    by_contra hr_ne
    have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr_ne)
    let ε : ℝ := √r / 2
    have hε_pos : 0 < ε := div_pos (Real.sqrt_pos.mpr hr_pos) two_pos
    have hlt : ε < √r := by dsimp only [ε]; linarith [Real.sqrt_pos.mpr hr_pos]
    obtain ⟨N, hN⟩ := (hnorm_lim.eventually (lt_mem_nhds hlt)).exists_forall_of_atTop
    let Kε : Set E := K ∩ {x : E | ε ≤ ‖x - xStar‖}
    have hKε_comp : IsCompact Kε :=
      hcomp.inter_right (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
    have hKε_ne : Kε.Nonempty := ⟨X' N ω, hX'_mem N ω, (hN N le_rfl).le⟩
    obtain ⟨z, hz_mem, hz_min⟩ :=
      hKε_comp.exists_isMinOn hKε_ne (hφ_cont.mono inter_subset_left)
    have hz_ne : z ≠ xStar := by
      intro hzeq
      have h0 : ε ≤ 0 := by simpa [hzeq] using hz_mem.2
      linarith
    have hδ_pos : 0 < ⟪z - xStar, H z⟫_ℝ := hcoerc z hz_mem.1 hz_ne
    have hshift_sum : Summable (fun k ↦ (2 * ⟪z - xStar, H z⟫_ℝ) * γ (k + N)) := by
      refine Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (mul_nonneg zero_le_two hδ_pos.le) (hγ.nonneg (k + N)))
        (fun k ↦ ?_) ((summable_nat_add_iff N).mpr hDω)
      have hk_mem : X' (k + N) ω ∈ Kε :=
        ⟨hX'_mem (k + N) ω, (hN (k + N) (Nat.le_add_left N k)).le⟩
      have hmin_k : ⟪z - xStar, H z⟫_ℝ ≤ ⟪X' (k + N) ω - xStar, H (X' (k + N) ω)⟫_ℝ :=
        hz_min hk_mem
      calc (2 * ⟪z - xStar, H z⟫_ℝ) * γ (k + N)
          = 2 * γ (k + N) * ⟪z - xStar, H z⟫_ℝ := by ring
        _ ≤ 2 * γ (k + N) * ⟪X' (k + N) ω - xStar, H (X' (k + N) ω)⟫_ℝ :=
            mul_le_mul_of_nonneg_left hmin_k (mul_nonneg zero_le_two (hγ.nonneg (k + N)))
    exact hγ.not_summable ((summable_nat_add_iff N).mp
      ((summable_mul_left_iff (mul_pos two_pos hδ_pos).ne').mp hshift_sum))
  have hX'_tendsto : Tendsto (fun n ↦ X' n ω) atTop (𝓝 xStar) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [hr_eq, Real.sqrt_zero] using hnorm_lim)
  exact hX'_tendsto.congr fun n ↦ heqω n

end HilbertRobbinsSiegmund

section IntervalKushnerYin

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ mΩ}

/-- **Kushner–Yin almost-sure convergence for scalar projected Robbins–Monro on `[a, b]`**: if
`a ≤ b`, `xStar ∈ Set.Icc a b`, `H` is continuous on `Set.Icc a b` with
`(x - xStar) * H x > 0` for all `x ∈ Set.Icc a b \ {xStar}`, `γ` is a Robbins–Monro step-size
schedule, `X` is adapted with `X 0 ω ∈ Set.Icc a b` `μ`-a.e. and
`X (n + 1) =ᵐ[μ] projIccRobbinsMonroStep a b (γ n) (X n) (gHat n)`, the estimation error
`B_n = H(X_n) - gHat_n` belongs to `L^2(μ; ℝ)` with `μ[(B_n)^2 | ℱ n] ≤ᵐ[μ] M`, and
`∑_n γ_n |μ[B_n | ℱ n]| < ∞` `μ`-almost everywhere, then `X_n(ω) → xStar` `μ`-almost everywhere. -/
theorem ae_tendsto_projIccRobbinsMonro
    {a b xStar M : ℝ} (hab : a ≤ b) (hxStar : xStar ∈ Set.Icc a b)
    {H : ℝ → ℝ} (hH_cont : ContinuousOn H (Set.Icc a b))
    (hcoerc : ∀ x ∈ Set.Icc a b, x ≠ xStar → 0 < (x - xStar) * H x)
    {γ : ℕ → ℝ} (hγ : IsRobbinsMonroStepSize γ)
    {X gHat : ℕ → Ω → ℝ} (hX_adp : StronglyAdapted ℱ X)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω ∈ Set.Icc a b)
    (hstep : ∀ n, X (n + 1) =ᵐ[μ]
      fun ω ↦ projIccRobbinsMonroStep a b (γ n) (X n ω) (gHat n ω))
    (hB_L2 : ∀ n, MemLp (fun ω ↦ H (X n ω) - gHat n ω) 2 μ)
    (hM : ∀ n, μ[fun ω ↦ (H (X n ω) - gHat n ω) ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ M)
    (hbias_sum : ∀ᵐ ω ∂μ, Summable (fun n ↦
      γ n * |μ[fun ω' ↦ H (X n ω') - gHat n ω' | ℱ n] ω|)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 xStar) := by
  refine ae_tendsto_projRobbinsMonro (hne := Set.nonempty_Icc.mpr hab)
    (hK_comp := isClosed_Icc.isComplete) (M := M) isCompact_Icc (convex_Icc a b) hxStar hH_cont
    (fun x hx hne_x ↦ ?_) hγ hX_adp hX0 (fun n ↦ ?_) hB_L2 (fun n ↦ ?_) ?_
  · rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, mul_comm]
    exact hcoerc x hx hne_x
  · filter_upwards [hstep n] with ω hω
    rw [hω, projIccRobbinsMonroStep_eq_projRobbinsMonroStep hab]
  · simpa only [Real.norm_eq_abs, sq_abs] using hM n
  · simpa only [Real.norm_eq_abs] using hbias_sum

/-- **Conditional-MSE corollary for projected Robbins–Monro on `[a, b]`**: if the conditional mean
squared error of `B_n = H(X_n) - gHat_n` decays at rate `μ[(B_n)^2 | ℱ n] ≤ᵐ[μ] C / c_n` with
`0 ≤ C`, `0 < c₀ ≤ c_n`, and `∑_n γ_n / √(c_n) < ∞`, then conditional Cauchy–Schwarz gives
`|μ[B_n | ℱ n]| ≤ᵐ[μ] √C / √(c_n)`, `∑_n γ_n |μ[B_n | ℱ n]| < ∞` `μ`-a.e., and
`X_n(ω) → xStar` `μ`-almost everywhere. -/
theorem ae_tendsto_projIccRobbinsMonro_of_condMSE
    {a b xStar C c₀ : ℝ} (hab : a ≤ b) (hxStar : xStar ∈ Set.Icc a b)
    (hC : 0 ≤ C) (hc₀ : 0 < c₀) {c : ℕ → ℝ} (hc : ∀ n, c₀ ≤ c n)
    {H : ℝ → ℝ} (hH_cont : ContinuousOn H (Set.Icc a b))
    (hcoerc : ∀ x ∈ Set.Icc a b, x ≠ xStar → 0 < (x - xStar) * H x)
    {γ : ℕ → ℝ} (hγ : IsRobbinsMonroStepSize γ)
    (hγc_sum : Summable (fun n ↦ γ n / √(c n)))
    {X gHat : ℕ → Ω → ℝ} (hX_adp : StronglyAdapted ℱ X)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω ∈ Set.Icc a b)
    (hstep : ∀ n, X (n + 1) =ᵐ[μ]
      fun ω ↦ projIccRobbinsMonroStep a b (γ n) (X n ω) (gHat n ω))
    (hB_L2 : ∀ n, MemLp (fun ω ↦ H (X n ω) - gHat n ω) 2 μ)
    (hMSE : ∀ n, μ[fun ω ↦ (H (X n ω) - gHat n ω) ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ C / c n) :
    (∀ n, (fun ω ↦ |μ[fun ω' ↦ H (X n ω') - gHat n ω' | ℱ n] ω|) ≤ᵐ[μ] fun _ ↦ √C / √(c n)) ∧
      (∀ᵐ ω ∂μ, Summable (fun n ↦ γ n * |μ[fun ω' ↦ H (X n ω') - gHat n ω' | ℱ n] ω|)) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 xStar) := by
  have hbias_bound : ∀ n,
      (fun ω ↦ |μ[fun ω' ↦ H (X n ω') - gHat n ω' | ℱ n] ω|) ≤ᵐ[μ] fun _ ↦ √C / √(c n) :=
    fun n ↦ abs_condExp_le_div_sqrt_of_condExp_sq_le hC (hB_L2 n) (hMSE n)
  have hbias_sum : ∀ᵐ ω ∂μ,
      Summable (fun n ↦ γ n * |μ[fun ω' ↦ H (X n ω') - gHat n ω' | ℱ n] ω|) := by
    filter_upwards [ae_all_iff.mpr hbias_bound] with ω hω
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (hγ.nonneg n) (abs_nonneg _))
      (fun n ↦ ?_) (hγc_sum.mul_left (√C))
    calc γ n * |μ[fun ω' ↦ H (X n ω') - gHat n ω' | ℱ n] ω|
        ≤ γ n * (√C / √(c n)) := mul_le_mul_of_nonneg_left (hω n) (hγ.nonneg n)
      _ = √C * (γ n / √(c n)) := by ring
  have hM : ∀ n, μ[fun ω ↦ (H (X n ω) - gHat n ω) ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ C / c₀ := fun n ↦
    (hMSE n).trans (ae_of_all _ fun _ ↦ div_le_div_of_nonneg_left hC hc₀ (hc n))
  exact ⟨hbias_bound, hbias_sum,
    ae_tendsto_projIccRobbinsMonro hab hxStar hH_cont hcoerc hγ hX_adp hX0 hstep hB_L2 hM
      hbias_sum⟩

end IntervalKushnerYin

end KushnerYinConvergence

/-! ### One-dimensional convexity, derivative continuity, and variational coercivity on `[a, b]` -/

section IntervalConvexCoercivity

/-- **Monotonicity and automatic continuity of the derivative of a convex function on `[a, b]`**:
if `κ : ℝ → ℝ` is convex on `Set.Icc a b` and has derivative `κ' x` within `Set.Icc a b` at every
`x ∈ Set.Icc a b`, then `κ'` is both monotone nondecreasing and continuous on `Set.Icc a b`. -/
theorem monotoneOn_and_continuousOn_deriv_of_convexOn_Icc {a b : ℝ} {κ κ' : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Icc a b) κ)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt κ (κ' x) (Set.Icc a b) x) :
    MonotoneOn κ' (Set.Icc a b) ∧ ContinuousOn κ' (Set.Icc a b) := by
  have hmono : MonotoneOn κ' (Set.Icc a b) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · exact (hconv.le_slope_of_hasDerivWithinAt hx hy hlt (hderiv x hx)).trans
        (hconv.slope_le_of_hasDerivWithinAt hx hy hlt (hderiv y hy))
  refine ⟨hmono, fun x₀ hx₀ ↦ Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_⟩
  have hslope := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivWithinAt_iff_tendsto_slope.mp (hderiv x₀ hx₀)) (ε / 2) (half_pos hε)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hslope
  have hright : ∃ δR > 0, ∀ t ∈ Set.Icc a b, x₀ ≤ t → t - x₀ < δR → κ' t < κ' x₀ + ε := by
    rcases eq_or_lt_of_le hx₀.2 with rfl | hx₀b
    · refine ⟨1, one_pos, fun t ht htx _ ↦ ?_⟩
      obtain rfl : t = x₀ := le_antisymm ht.2 htx
      linarith
    · let z₁ : ℝ := min b (x₀ + δ₀ / 2)
      have hx₀z₁ : x₀ < z₁ := lt_min hx₀b (by linarith)
      have hz₁_mem : z₁ ∈ Set.Icc a b := ⟨hx₀.1.trans hx₀z₁.le, min_le_left _ _⟩
      have hz₁_dist : dist z₁ x₀ < δ₀ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx₀z₁)]
        have hle : z₁ ≤ x₀ + δ₀ / 2 := min_le_right _ _
        linarith
      have hsl₁ : slope κ x₀ z₁ < κ' x₀ + ε / 2 := by
        have habs := Real.dist_eq (slope κ x₀ z₁) (κ' x₀) ▸
          hδ₀ ⟨hz₁_mem, hx₀z₁.ne'⟩ hz₁_dist
        linarith [(abs_lt.mp habs).2]
      let m₁ : ℝ := (x₀ + z₁) / 2
      have hx₀m₁ : x₀ < m₁ := by dsimp [m₁]; linarith
      have hm₁z₁ : m₁ < z₁ := by dsimp [m₁]; linarith
      have hm₁_mem : m₁ ∈ Set.Icc a b := ⟨hx₀.1.trans hx₀m₁.le, hm₁z₁.le.trans hz₁_mem.2⟩
      have h1 := hconv.le_slope_of_hasDerivWithinAt hx₀ hm₁_mem hx₀m₁ (hderiv x₀ hx₀)
      have h2 := hconv.le_slope_of_hasDerivWithinAt hm₁_mem hz₁_mem hm₁z₁ (hderiv m₁ hm₁_mem)
      have hmid : slope κ x₀ m₁ + slope κ m₁ z₁ = 2 * slope κ x₀ z₁ := by
        simp only [slope_def_field]
        have hden1 : m₁ - x₀ = (z₁ - x₀) / 2 := by dsimp [m₁]; ring
        have hden2 : z₁ - m₁ = (z₁ - x₀) / 2 := by dsimp [m₁]; ring
        rw [hden1, hden2, div_div_eq_mul_div, div_div_eq_mul_div, ← add_div]
        ring
      have hm₁_lt : κ' m₁ < κ' x₀ + ε := by linarith
      refine ⟨m₁ - x₀, sub_pos.mpr hx₀m₁, fun t ht htx htd ↦ ?_⟩
      have htm₁ : t ≤ m₁ := by linarith
      exact (hmono ht hm₁_mem htm₁).trans_lt hm₁_lt
  have hleft : ∃ δL > 0, ∀ t ∈ Set.Icc a b, t ≤ x₀ → x₀ - t < δL → κ' x₀ - ε < κ' t := by
    rcases eq_or_lt_of_le hx₀.1 with hax₀ | hax₀
    · refine ⟨1, one_pos, fun t ht htx _ ↦ ?_⟩
      obtain rfl : t = x₀ := le_antisymm htx (hax₀ ▸ ht.1)
      linarith
    · let z₀ : ℝ := max a (x₀ - δ₀ / 2)
      have hz₀x₀ : z₀ < x₀ := max_lt hax₀ (by linarith)
      have hz₀_mem : z₀ ∈ Set.Icc a b := ⟨le_max_left _ _, hz₀x₀.le.trans hx₀.2⟩
      have hz₀_dist : dist z₀ x₀ < δ₀ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hz₀x₀)]
        have hge : x₀ - δ₀ / 2 ≤ z₀ := le_max_right _ _
        linarith
      have hsl₀ : κ' x₀ - ε / 2 < slope κ z₀ x₀ := by
        have habs := Real.dist_eq (slope κ x₀ z₀) (κ' x₀) ▸
          hδ₀ ⟨hz₀_mem, hz₀x₀.ne⟩ hz₀_dist
        rw [slope_comm] at habs
        linarith [(abs_lt.mp habs).1]
      let m₀ : ℝ := (z₀ + x₀) / 2
      have hz₀m₀ : z₀ < m₀ := by dsimp [m₀]; linarith
      have hm₀x₀ : m₀ < x₀ := by dsimp [m₀]; linarith
      have hm₀_mem : m₀ ∈ Set.Icc a b := ⟨hz₀_mem.1.trans hz₀m₀.le, hm₀x₀.le.trans hx₀.2⟩
      have h1 := hconv.slope_le_of_hasDerivWithinAt hz₀_mem hm₀_mem hz₀m₀ (hderiv m₀ hm₀_mem)
      have h2 := hconv.slope_le_of_hasDerivWithinAt hm₀_mem hx₀ hm₀x₀ (hderiv x₀ hx₀)
      have hmid : slope κ z₀ m₀ + slope κ m₀ x₀ = 2 * slope κ z₀ x₀ := by
        simp only [slope_def_field]
        have hden1 : m₀ - z₀ = (x₀ - z₀) / 2 := by dsimp [m₀]; ring
        have hden2 : x₀ - m₀ = (x₀ - z₀) / 2 := by dsimp [m₀]; ring
        rw [hden1, hden2, div_div_eq_mul_div, div_div_eq_mul_div, ← add_div]
        ring
      have hm₀_gt : κ' x₀ - ε < κ' m₀ := by linarith
      refine ⟨x₀ - m₀, sub_pos.mpr hm₀x₀, fun t ht htx htd ↦ ?_⟩
      have hm₀t : m₀ ≤ t := by linarith
      exact hm₀_gt.trans_le (hmono hm₀_mem ht hm₀t)
  obtain ⟨δR, hδR_pos, hδR⟩ := hright
  obtain ⟨δL, hδL_pos, hδL⟩ := hleft
  refine ⟨min δL δR, lt_min hδL_pos hδR_pos, fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rcases le_total x₀ t with hxt | htx
  · have hge : κ' x₀ ≤ κ' t := hmono hx₀ ht hxt
    have hlt : κ' t < κ' x₀ + ε :=
      hδR t ht hxt ((le_abs_self (t - x₀)).trans_lt (hdist.trans_le (min_le_right _ _)))
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · have hle : κ' t ≤ κ' x₀ := hmono ht hx₀ htx
    have hgt : κ' x₀ - ε < κ' t :=
      hδL t ht htx ((abs_sub_comm t x₀ ▸ le_abs_self (x₀ - t)).trans_lt
        (hdist.trans_le (min_le_left _ _)))
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma exists_mem_Ioo_deriv_eq_slope_of_Icc {a b u v : ℝ} {F F' : ℝ → ℝ}
    (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) (huv : u < v)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt F (F' x) (Set.Icc a b) x) :
    ∃ c ∈ Set.Ioo u v, F' c = (F v - F u) / (v - u) := by
  have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hu.1 hv.2
  have hF_cont : ContinuousOn F (Set.Icc u v) :=
    fun x hx ↦ ((hderiv x (hsub hx)).continuousWithinAt).mono hsub
  refine exists_hasDerivAt_eq_slope F F' huv hF_cont fun x hx ↦ ?_
  have hx_mem : x ∈ Set.Icc a b := ⟨hu.1.trans hx.1.le, hx.2.le.trans hv.2⟩
  have hnhds : Set.Icc a b ∈ 𝓝 x :=
    Icc_mem_nhds (lt_of_le_of_lt hu.1 hx.1) (lt_of_lt_of_le hx.2 hv.2)
  exact (hderiv x hx_mem).hasDerivAt hnhds

/-- **Variational coercivity characterization of global minimizers under a unique critical-point
condition on `[a, b]`**: if `F` has continuous derivative `F'` within `Set.Icc a b`, `xStar ∈
Set.Icc a b`, and `xStar` is the only possible zero of `F'` in `Set.Icc a b`
(`∀ x ∈ Set.Icc a b, F' x = 0 → x = xStar`), then `xStar` minimizes `F` on `Set.Icc a b` if and
only if `0 < (x - xStar) * F' x` for every `x ∈ Set.Icc a b` with `x ≠ xStar`. -/
theorem isMinOn_iff_pos_mul_deriv_of_unique_zero_Icc {a b xStar : ℝ} {F F' : ℝ → ℝ}
    (hcont : ContinuousOn F' (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt F (F' x) (Set.Icc a b) x)
    (hxStar : xStar ∈ Set.Icc a b)
    (huniq : ∀ x ∈ Set.Icc a b, F' x = 0 → x = xStar) :
    IsMinOn F (Set.Icc a b) xStar ↔
      ∀ x ∈ Set.Icc a b, x ≠ xStar → 0 < (x - xStar) * F' x := by
  constructor
  · intro hmin x hx hne
    rcases lt_trichotomy x xStar with hlt | rfl | hgt
    · suffices hneg : F' x < 0 by exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) hneg
      by_contra hge
      push Not at hge
      have hpos_x : 0 < F' x := lt_of_le_of_ne hge fun h0 ↦ hne (huniq x hx h0.symm)
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_mem_Ioo_deriv_eq_slope_of_Icc hx hxStar hlt hderiv
      have hc_Icc : c ∈ Set.Icc a b := ⟨hx.1.trans hc_mem.1.le, hc_mem.2.le.trans hxStar.2⟩
      have hc_pos : 0 < F' c := by
        by_contra hle
        push Not at hle
        have hc_neg : F' c < 0 :=
          lt_of_le_of_ne hle fun h0 ↦ hc_mem.2.ne (huniq c hc_Icc h0)
        have h0_mem : (0 : ℝ) ∈ F' '' Set.Icc x c :=
          intermediate_value_Icc' hc_mem.1.le
            (hcont.mono (Set.Icc_subset_Icc hx.1 hc_Icc.2)) ⟨hc_neg.le, hpos_x.le⟩
        obtain ⟨z, hz_mem, hz0⟩ := h0_mem
        have hz_Icc : z ∈ Set.Icc a b := ⟨hx.1.trans hz_mem.1, hz_mem.2.trans hc_Icc.2⟩
        have hzeq : z = xStar := huniq z hz_Icc hz0
        linarith [hz_mem.2, hc_mem.2]
      have hdiv_pos : 0 < (F xStar - F x) / (xStar - x) := hc_eq ▸ hc_pos
      have hdiff_pos : 0 < F xStar - F x :=
        (div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hdiv_pos
      linarith [show F xStar ≤ F x from hmin hx]
    · exact (hne rfl).elim
    · suffices hpos : 0 < F' x by exact mul_pos (sub_pos.mpr hgt) hpos
      by_contra hle
      push Not at hle
      have hneg_x : F' x < 0 := lt_of_le_of_ne hle fun h0 ↦ hne (huniq x hx h0)
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_mem_Ioo_deriv_eq_slope_of_Icc hxStar hx hgt hderiv
      have hc_Icc : c ∈ Set.Icc a b := ⟨hxStar.1.trans hc_mem.1.le, hc_mem.2.le.trans hx.2⟩
      have hc_neg : F' c < 0 := by
        by_contra hge
        push Not at hge
        have hc_pos : 0 < F' c :=
          lt_of_le_of_ne hge fun h0 ↦ hc_mem.1.ne' (huniq c hc_Icc h0.symm)
        have h0_mem : (0 : ℝ) ∈ F' '' Set.Icc c x :=
          intermediate_value_Icc' hc_mem.2.le
            (hcont.mono (Set.Icc_subset_Icc hc_Icc.1 hx.2)) ⟨hneg_x.le, hc_pos.le⟩
        obtain ⟨z, hz_mem, hz0⟩ := h0_mem
        have hz_Icc : z ∈ Set.Icc a b := ⟨hc_Icc.1.trans hz_mem.1, hz_mem.2.trans hx.2⟩
        have hzeq : z = xStar := huniq z hz_Icc hz0
        linarith [hz_mem.1, hc_mem.1]
      have hdiv_neg : (F x - F xStar) / (x - xStar) < 0 := hc_eq ▸ hc_neg
      have hdiff_neg : F x - F xStar < 0 := by
        have hmul := mul_neg_of_neg_of_pos hdiv_neg (sub_pos.mpr hgt)
        rwa [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul
      linarith [show F xStar ≤ F x from hmin hx]
  · intro hcoerc x hx
    change F xStar ≤ F x
    rcases lt_trichotomy x xStar with hlt | rfl | hgt
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_mem_Ioo_deriv_eq_slope_of_Icc hx hxStar hlt hderiv
      have hc_Icc : c ∈ Set.Icc a b := ⟨hx.1.trans hc_mem.1.le, hc_mem.2.le.trans hxStar.2⟩
      have hprod : 0 < (c - xStar) * F' c := hcoerc c hc_Icc hc_mem.2.ne
      have hc_neg : F' c < 0 := by nlinarith [hc_mem.2]
      have hdiv_neg : (F xStar - F x) / (xStar - x) < 0 := hc_eq ▸ hc_neg
      have hmul := mul_neg_of_neg_of_pos hdiv_neg (sub_pos.mpr hlt)
      rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul
      linarith
    · exact le_rfl
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_mem_Ioo_deriv_eq_slope_of_Icc hxStar hx hgt hderiv
      have hc_Icc : c ∈ Set.Icc a b := ⟨hxStar.1.trans hc_mem.1.le, hc_mem.2.le.trans hx.2⟩
      have hprod : 0 < (c - xStar) * F' c := hcoerc c hc_Icc hc_mem.1.ne'
      have hc_pos : 0 < F' c := by nlinarith [hc_mem.1]
      have hdiv_pos : 0 < (F x - F xStar) / (x - xStar) := hc_eq ▸ hc_pos
      have hdiff_pos : 0 < F x - F xStar :=
        (div_pos_iff_of_pos_right (sub_pos.mpr hgt)).mp hdiv_pos
      linarith

/-- **Strict variational coercivity at minimizers of strictly convex functions on `[a, b]`**: if
`F` is strictly convex on `Set.Icc a b` with derivative `F'` within `Set.Icc a b` and `xStar ∈
Set.Icc a b` minimizes `F` on `Set.Icc a b` (including active boundary minimizers `xStar = a` or
`xStar = b` where `F' xStar ≠ 0`), then `0 < (x - xStar) * F' x` for all `x ∈ Set.Icc a b` with
`x ≠ xStar`. -/
theorem pos_mul_deriv_of_strictConvexOn_isMinOn_Icc {a b xStar : ℝ} {F F' : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ (Set.Icc a b) F)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt F (F' x) (Set.Icc a b) x)
    (hxStar : xStar ∈ Set.Icc a b) (hmin : IsMinOn F (Set.Icc a b) xStar) :
    ∀ x ∈ Set.Icc a b, x ≠ xStar → 0 < (x - xStar) * F' x := by
  intro x hx hne
  rcases lt_trichotomy x xStar with hlt | rfl | hgt
  · have hsl_lt : F' x < slope F x xStar :=
      hconv.lt_slope_of_hasDerivWithinAt hx hxStar hlt (hderiv x hx)
    have hsl_nonpos : slope F x xStar ≤ 0 := by
      rw [slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmin hx)) (sub_pos.mpr hlt).le
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (hsl_lt.trans_le hsl_nonpos)
  · exact (hne rfl).elim
  · have hsl_gt : slope F xStar x < F' x :=
      hconv.slope_lt_of_hasDerivWithinAt hxStar hx hgt (hderiv x hx)
    have hsl_nonneg : 0 ≤ slope F xStar x := by
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (hmin hx)) (sub_pos.mpr hgt).le
    exact mul_pos (sub_pos.mpr hgt) (hsl_nonneg.trans_lt hsl_gt)

end IntervalConvexCoercivity

/-! ### Active-boundary, strict-maximizer sharpness, and stochastic non-vacuity witnesses -/

section Witnesses

private noncomputable def strictMaxTrajectory : ℕ → ℝ
  | 0 => 5 / 2
  | n + 1 =>
    projIccRobbinsMonroStep 1 3 (polyStepSize 1 1 1 n) (strictMaxTrajectory n)
      (-2 * (strictMaxTrajectory n - 2))

private lemma strictMaxTrajectory_eq_three_of_succ (n : ℕ) :
    strictMaxTrajectory (n + 1) = 3 := by
  induction n with
  | zero =>
    change projIcc 1 3 (5 / 2 - polyStepSize 1 1 1 0 * (-2 * (5 / 2 - 2))) = 3
    rw [polyStepSize_apply]
    norm_num [projIcc]
  | succ k ih =>
    change projIcc 1 3 (strictMaxTrajectory (k + 1) -
      polyStepSize 1 1 1 (k + 1) * (-2 * (strictMaxTrajectory (k + 1) - 2))) = 3
    rw [ih]
    have hpos : 0 < polyStepSize 1 1 1 (k + 1) := polyStepSize_pos one_pos one_pos (k + 1)
    exact projIcc_of_ge_right (by norm_num) (by linarith)

private noncomputable def fairCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

private local instance instIsProbabilityMeasureFairCoin :
    IsProbabilityMeasure fairCoinMeasure := by
  constructor
  simp only [fairCoinMeasure, one_div, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply,
    Pi.add_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

/-- **Active-boundary convergence witness on `Set.Icc 1 2`**: for the linear objective `F(x) = x`
with non-vanishing derivative `H(x) = 1` at its boundary minimizer `xStar = 1`, the projected
Robbins–Monro trajectory starting from `x₀ = 2` under harmonic step sizes `polyStepSize 1 1 1`
converges to `1` while maintaining a strictly positive boundary projection residual at every step
`n ≥ 1`. -/
theorem tendsto_projIccRobbinsMonroIter_boundary_witness :
    IsMinOn id (Set.Icc (1 : ℝ) 2) 1 ∧
      (∀ n : ℕ, 0 < projIccRobbinsMonroResidual 1 2 (polyStepSize 1 1 1 n) 1 1) ∧
      Tendsto (projIccRobbinsMonroIter 1 2 (polyStepSize 1 1 1) (fun _ ↦ 1) 2) atTop (𝓝 1) := by
  have heq_one : ∀ n : ℕ,
      projIccRobbinsMonroIter 1 2 (polyStepSize 1 1 1) (fun _ ↦ 1) 2 (n + 1) = 1 := by
    intro n
    induction n with
    | zero =>
      rw [projIccRobbinsMonroIter_succ, projIccRobbinsMonroIter_zero, projIccRobbinsMonroStep_apply,
        projIcc_apply, polyStepSize_apply]
      norm_num
    | succ k ih =>
      rw [projIccRobbinsMonroIter_succ, projIccRobbinsMonroStep_apply, ih, mul_one]
      have hpos : 0 < polyStepSize 1 1 1 (k + 1) := polyStepSize_pos one_pos one_pos (k + 1)
      exact projIcc_of_le_left (by norm_num) (by linarith)
  refine ⟨fun _ hx ↦ hx.1, fun n ↦ ?_, ?_⟩
  · have hpos : 0 < polyStepSize 1 1 1 n := polyStepSize_pos one_pos one_pos n
    have hcl : projIcc 1 2 (1 - polyStepSize 1 1 1 n * 1) = 1 :=
      projIcc_of_le_left (by norm_num) (by linarith)
    rw [projIccRobbinsMonroResidual_apply, hcl, mul_one]
    linarith
  · rw [← tendsto_add_atTop_iff_nat 1]
    exact tendsto_const_nhds.congr fun n ↦ (heq_one n).symm

/-- **Strict-maximizer sharpness witness on `Set.Icc 1 3`**: for the concave objective
`F(x) = -(x - 2)^2` with gradient `H(x) = -2 * (x - 2)`, `xStar = 2` is the unique zero of `H` on
`Set.Icc 1 3` but is a strict maximizer (`¬ IsMinOn F (Set.Icc 1 3) 2`), and the projected
Robbins–Monro trajectory starting from `x₀ = 5 / 2` under `polyStepSize 1 1 1` moves strictly away
from `2` and converges to the boundary point `3 ≠ 2`. -/
theorem tendsto_projIccRobbinsMonro_strictMax_witness :
    (∀ x ∈ Set.Icc (1 : ℝ) 3, -2 * (x - 2) = 0 ↔ x = 2) ∧
      ¬ IsMinOn (fun x : ℝ ↦ -(x - 2) ^ 2) (Set.Icc (1 : ℝ) 3) 2 ∧
      ∃ X : ℕ → ℝ,
        X 0 = 5 / 2 ∧
        (∀ n, X (n + 1) =
          projIccRobbinsMonroStep 1 3 (polyStepSize 1 1 1 n) (X n) (-2 * (X n - 2))) ∧
        Tendsto X atTop (𝓝 3) ∧
        ¬ Tendsto X atTop (𝓝 2) := by
  refine ⟨fun x _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by rw [h]; ring⟩, ?_,
    strictMaxTrajectory, rfl, fun _ ↦ rfl, ?_, ?_⟩
  · intro hmin
    have hle : -((2 : ℝ) - 2) ^ 2 ≤ -((1 : ℝ) - 2) ^ 2 := hmin ⟨le_rfl, by norm_num⟩
    norm_num at hle
  · rw [← tendsto_add_atTop_iff_nat 1]
    exact tendsto_const_nhds.congr fun n ↦ (strictMaxTrajectory_eq_three_of_succ n).symm
  · intro h2
    have h3 : Tendsto strictMaxTrajectory atTop (𝓝 3) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      exact tendsto_const_nhds.congr fun n ↦ (strictMaxTrajectory_eq_three_of_succ n).symm
    have heq : (3 : ℝ) = 2 := tendsto_nhds_unique h3 h2
    norm_num at heq

/-- **Nontrivial biased stochastic projected Robbins–Monro witness on `Bool`**: on the fair-coin
probability space over `Bool`, there exist a filtration `ℱ`, a non-constant adapted trajectory
`X : ℕ → Bool → ℝ` on `Set.Icc 1 2` (`X 0 true ≠ X 0 false`), and biased gradient estimates `gHat`
with strictly positive conditional bias `|μ[1 - gHat_n | ℱ n] ω| > 0` and `O((n + 1)^{-2})`
conditional mean squared error such that `X_n(ω) → 1` `μ`-almost everywhere via
`ae_tendsto_projIccRobbinsMonro_of_condMSE`. -/
theorem exists_nontrivial_biased_projIccRobbinsMonro_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool))
      (X gHat : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      X 0 true ≠ X 0 false ∧
      (∀ ω, X 0 ω ∈ Set.Icc (1 : ℝ) 2) ∧
      (∀ n ω, X (n + 1) ω =
        projIccRobbinsMonroStep 1 2 (polyStepSize 1 1 1 n) (X n ω) (gHat n ω)) ∧
      (∀ n ω, 0 < |μ[fun ω' ↦ 1 - gHat n ω' | ℱ n] ω|) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 1) := by
  let ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool) := Filtration.const ℕ ⊤ le_rfl
  have hsm : ∀ f : Bool → ℝ, StronglyMeasurable[(⊤ : MeasurableSpace Bool)] f :=
    fun _ ↦ (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).stronglyMeasurable
  let X₀ : Bool → ℝ := fun ω ↦ if ω then 2 else 3 / 2
  let gHat : ℕ → Bool → ℝ := fun n ω ↦ 1 - (if ω then (1 : ℝ) else 1 / 2) / ((n : ℝ) + 1)
  let X : ℕ → Bool → ℝ := fun n ω ↦
    projIccRobbinsMonroIter 1 2 (polyStepSize 1 1 1) (fun k ↦ gHat k ω) (X₀ ω) n
  have hB_eq : ∀ n ω, (1 : ℝ) - gHat n ω = (if ω then (1 : ℝ) else 1 / 2) / ((n : ℝ) + 1) :=
    fun _ _ ↦ sub_sub_cancel _ _
  have hcond_id : ∀ n, fairCoinMeasure[fun ω' ↦ (1 : ℝ) - gHat n ω' | ℱ n] =
      fun ω ↦ (1 : ℝ) - gHat n ω :=
    fun n ↦ condExp_of_stronglyMeasurable (ℱ.le n) (hsm _) Integrable.of_finite
  refine ⟨fairCoinMeasure, ℱ, X, gHat, inferInstance, by norm_num [X, X₀],
    fun ω ↦ by cases ω <;> norm_num [X, X₀],
    fun _ _ ↦ rfl,
    fun n ω ↦ ?_, ?_⟩
  · rw [hcond_id n]
    dsimp only
    rw [hB_eq n]
    cases ω <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      exact abs_pos.mpr (div_pos (by norm_num) (by positivity)).ne'
  · have hγ : IsRobbinsMonroStepSize (polyStepSize 1 1 1) :=
      isRobbinsMonroStepSize_polyStepSize_one one_pos one_pos
    have hc : ∀ n : ℕ, (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := fun n ↦ by
      have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hγc : Summable (fun n : ℕ ↦ polyStepSize 1 1 1 n / √(((n : ℝ) + 1) ^ 2)) := by
      have heq : (fun n : ℕ ↦ polyStepSize 1 1 1 n / √(((n : ℝ) + 1) ^ 2)) =
          polyStepSize 1 1 2 := by
        ext n
        have hpos : 0 < (n : ℝ) + 1 := by positivity
        rw [polyStepSize_apply, polyStepSize_apply, Real.rpow_one, Real.rpow_two,
          Real.sqrt_sq hpos.le, div_div, ← sq]
      rw [heq]
      exact (summable_polyStepSize_iff one_pos one_pos).mpr one_lt_two
    have hMSE : ∀ n : ℕ,
        fairCoinMeasure[fun ω ↦ ((1 : ℝ) - gHat n ω) ^ 2 | ℱ n] ≤ᵐ[fairCoinMeasure]
          fun _ ↦ 1 / (((n : ℝ) + 1) ^ 2) := by
      intro n
      rw [condExp_of_stronglyMeasurable (ℱ.le n) (hsm _) Integrable.of_finite]
      refine ae_of_all _ fun ω ↦ ?_
      dsimp only
      rw [hB_eq n, div_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      cases ω <;> norm_num
    exact (ae_tendsto_projIccRobbinsMonro_of_condMSE (a := 1) (b := 2) (xStar := 1)
      (C := 1) (c₀ := 1) (by norm_num) ⟨le_rfl, by norm_num⟩ zero_le_one one_pos hc
      continuousOn_const (fun x hx hne ↦ by
        have hlt : 1 < x := lt_of_le_of_ne hx.1 (Ne.symm hne)
        linarith)
      hγ hγc (fun _ ↦ hsm _) (ae_of_all _ fun ω ↦ by cases ω <;> norm_num [X, X₀])
      (fun _ ↦ EventuallyEq.rfl)
      (fun n ↦ MemLp.of_bound (hsm _).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        rw [hB_eq, Real.norm_eq_abs, abs_of_pos (div_pos (by cases ω <;> norm_num) (by positivity))]
        exact div_le_one_of_le₀ (by cases ω <;> norm_num; linarith) (by positivity)))
      hMSE).2.2

end Witnesses

end ProbabilityTheory
