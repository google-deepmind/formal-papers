module

public import PaperLib.Combinatorics.Analytic.Pringsheim
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.RingTheory.PowerSeries.Exp.Eval
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Saddle-Point Bounds, Hayman Cumulants, and Legendre Convexity

For analytic generating series with nonnegative real coefficients, coefficients are bounded along
the positive real axis by the Rankin–Cauchy saddle-point quotient `f.evalAt r / r ^ n`. In
logarithmic coordinates `r = Real.exp t`, the objective `Real.log (f.evalAt (Real.exp t)) - n * t`
is a Legendre dual whose first and second cumulants are Hayman's tilted mean
`PowerSeries.tiltedMean` and tilted variance `PowerSeries.tiltedVar`. When `f` has at least two
positive coefficients (`PowerSeries.HasTwoPosCoeffs`), the tilted variance is strictly positive,
the tilted mean is strictly increasing on `(0, R₀)`, the logarithmic moment-generating function is
strictly convex, and any positive solution to the saddle-point equation `f.tiltedMean r⋆ = n`
uniquely and strictly minimizes `f.evalAt r / r ^ n`. Specializing to `exp ℝ` and `(1 + X) ^ N`
yields the exponential Stirling factorial lower bound and the binary-entropy Chernoff binomial
upper bound.

## Main declarations

* Rankin–Cauchy saddle-point envelopes:
  `PowerSeries.coeff_mul_pow_le_evalAt`, `PowerSeries.coeff_le_evalAt_div_pow`,
  `PowerSeries.coeff_le_exp_log_evalAt_sub`, `Complex.norm_iteratedDeriv_zero_div_factorial_le`,
  `PowerSeries.isGreatest_norm_evalAt_sphere`,
  `PowerSeries.isGreatest_norm_evalAt_map_ofReal_sphere`,
  `PowerSeries.sSup_norm_evalAt_sphere`, and
  `PowerSeries.sSup_norm_evalAt_map_ofReal_sphere`.
* Hayman's tilted cumulants and non-monomial positivity:
  `PowerSeries.tiltedMean` (`PowerSeries.tiltedMean_def`, `PowerSeries.tiltedMean_zero_right`),
  `PowerSeries.tiltedVar` (`PowerSeries.tiltedVar_def`, `PowerSeries.tiltedVar_zero_right`),
  `PowerSeries.HasTwoPosCoeffs` (`PowerSeries.hasTwoPosCoeffs_def`,
  `PowerSeries.hasTwoPosCoeffs_iff`, `PowerSeries.exists_hasTwoPosCoeffs_real`,
  `PowerSeries.exists_not_hasTwoPosCoeffs_real`).
* Termwise differentiation, variance series, differential laws, and strict Legendre convexity:
  `PowerSeries.OnOpenDisc.hasDerivAt_evalAt`,
  `PowerSeries.OnOpenDisc.hasSum_mul_evalAt_derivative`,
  `PowerSeries.OnOpenDisc.hasSum_sq_mul_evalAt_derivative`,
  `PowerSeries.summable_sq_sub_tiltedMean_mul_coeff_mul_pow`,
  `PowerSeries.hasSum_sq_sub_tiltedMean_mul_coeff_mul_pow`,
  `PowerSeries.tiltedVar_eq_inv_evalAt_mul_tsum`, `PowerSeries.tiltedVar_nonneg`,
  `PowerSeries.hasDerivAt_log_evalAt_sub_mul_log`, `PowerSeries.deriv_log_evalAt_sub_mul_log`,
  `PowerSeries.hasDerivAt_tiltedMean`, `PowerSeries.deriv_tiltedMean`,
  `PowerSeries.evalAt_pos_of_hasTwoPosCoeffs`, `PowerSeries.tiltedVar_pos_of_hasTwoPosCoeffs`,
  `PowerSeries.strictMonoOn_tiltedMean`, and `PowerSeries.strictConvexOn_log_evalAt_exp`.
* Uniqueness and global optimality of positive saddle points:
  `PowerSeries.injOn_tiltedMean`, `PowerSeries.eq_of_tiltedMean_eq`,
  `PowerSeries.evalAt_div_pow_lt_of_tiltedMean_eq`, and
  `PowerSeries.evalAt_div_pow_le_of_tiltedMean_eq`.
* Stirling factorial lower bound and binary-entropy Chernoff binomial upper bound:
  `PowerSeries.isEntire_exp_real`, `PowerSeries.evalAt_exp_real`,
  `PowerSeries.instHasTwoPosCoeffsExpReal`, `PowerSeries.tiltedMean_exp_real`,
  `PowerSeries.tiltedVar_exp_real`, `PowerSeries.div_exp_pow_le_factorial`,
  `PowerSeries.hasTwoPosCoeffs_one_add_X_pow`, `PowerSeries.tiltedMean_one_add_X_pow`,
  `PowerSeries.existsUnique_pos_tiltedMean_one_add_X_pow_eq`,
  `PowerSeries.cast_choose_le_div_pow_mul_div_pow`, and
  `PowerSeries.cast_choose_le_div_pow_mul_div_sub_cast_pow`.

## References

* O. Nabawanda, F. Rakotondrajao, A. S. Bamunoba, *Run Distribution Over Flattened Partitions*,
  arXiv:2007.03821 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped PowerSeries Topology

/-! ### Cauchy Derivative Supremum Bound on Closed Discs -/

namespace Complex

/-- **Cauchy's derivative estimate on closed discs** (normalized Taylor-coefficient form): if
`g : ℂ → ℂ` is continuous on the closed disc `Metric.closedBall 0 r` and complex-differentiable on
the open disc `Metric.ball 0 r` for `0 < r`, then for every `n : ℕ` the `n`-th Taylor coefficient
at `0` satisfies
`‖iteratedDeriv n g 0 / n.factorial‖ ≤ sSup ((‖g ·‖) '' Metric.sphere 0 r) / r ^ n`,
where the circle norm image is nonempty and bounded above by compactness. -/
theorem norm_iteratedDeriv_zero_div_factorial_le {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg_cont : ContinuousOn g (Metric.closedBall (0 : ℂ) r))
    (hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) r)) (n : ℕ) :
    ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ≤
      sSup ((fun z ↦ ‖g z‖) '' Metric.sphere (0 : ℂ) r) / r ^ n := by
  have hne : ((fun z ↦ ‖g z‖) '' Metric.sphere (0 : ℂ) r).Nonempty :=
    (NormedSpace.sphere_nonempty.mpr hr.le).image _
  have hcomp : IsCompact ((fun z ↦ ‖g z‖) '' Metric.sphere (0 : ℂ) r) :=
    (isCompact_sphere (0 : ℂ) r).image_of_continuousOn
      (continuous_norm.comp_continuousOn (hg_cont.mono Metric.sphere_subset_closedBall))
  have hbdd : BddAbove ((fun z ↦ ‖g z‖) '' Metric.sphere (0 : ℂ) r) := hcomp.bddAbove
  obtain ⟨M, ⟨z₀, hz₀, rfl⟩, hM⟩ := hcomp.exists_isGreatest hne
  have hsup_eq : sSup ((fun z ↦ ‖g z‖) '' Metric.sphere (0 : ℂ) r) = ‖g z₀‖ :=
    IsGreatest.csSup_eq ⟨⟨z₀, hz₀, rfl⟩, hM⟩
  have hd : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) r) :=
    ⟨hg_diff, hg_cont.mono Metric.closure_ball_subset_closedBall⟩
  have hC : ∀ z ∈ Metric.sphere (0 : ℂ) r,
      ‖g z‖ ≤ sSup ((fun z ↦ ‖g z‖) '' Metric.sphere (0 : ℂ) r) :=
    fun z hz ↦ hsup_eq ▸ le_csSup hbdd ⟨z, hz, rfl⟩
  have hcauchy := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hd hC
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hfac]
  calc ‖iteratedDeriv n g 0‖
      ≤ (n.factorial : ℝ) * sSup ((fun z ↦ ‖g z‖) '' Metric.sphere (0 : ℂ) r) / r ^ n := hcauchy
    _ = sSup ((fun z ↦ ‖g z‖) '' Metric.sphere (0 : ℂ) r) / r ^ n * (n.factorial : ℝ) := by ring

end Complex

namespace PowerSeries

/-! ### Rankin–Cauchy Saddle-Point Envelopes -/

section CauchyBounds

variable {f : ℝ⟦X⟧} [HasNonnegCoeffs f] {R₀ r : ℝ}

/-- **Rankin–Cauchy monomial bound**: for `f : ℝ⟦X⟧` with nonnegative coefficients on the open
disc of radius `R₀` and any `0 ≤ r < R₀`, every single term satisfies
`coeff n f * r ^ n ≤ f.evalAt r`. -/
theorem coeff_mul_pow_le_evalAt (hf : f.OnOpenDisc R₀) (hr0 : 0 ≤ r) (hr : r < R₀) (n : ℕ) :
    coeff n f * r ^ n ≤ f.evalAt r := by
  have hnorm : ‖r‖ < R₀ := by rwa [Real.norm_of_nonneg hr0]
  have hsum := hf.hasSum_evalAt hnorm
  rw [← hsum.tsum_eq]
  simpa only [smul_eq_mul] using hsum.summable.le_tsum n fun k _ ↦
    smul_nonneg (coeff_nonneg f k) (pow_nonneg hr0 k)

/-- **Rankin–Cauchy saddle-point coefficient bound**: for `f : ℝ⟦X⟧` with nonnegative coefficients
on the open disc of radius `R₀` and `0 < r < R₀`, `coeff n f ≤ f.evalAt r / r ^ n`. -/
theorem coeff_le_evalAt_div_pow (hf : f.OnOpenDisc R₀) (hr0 : 0 < r) (hr : r < R₀) (n : ℕ) :
    coeff n f ≤ f.evalAt r / r ^ n :=
  (le_div_iff₀ (pow_pos hr0 n)).mpr (coeff_mul_pow_le_evalAt hf hr0.le hr n)

/-- **Logarithmic Rankin–Cauchy saddle-point bound**: for `f : ℝ⟦X⟧` with nonnegative coefficients
on the open disc of radius `R₀`, `0 < r < R₀`, and `0 < f.evalAt r`,
`coeff n f ≤ Real.exp (Real.log (f.evalAt r) - n * Real.log r)`. -/
theorem coeff_le_exp_log_evalAt_sub (hf : f.OnOpenDisc R₀) (hr0 : 0 < r) (hr : r < R₀)
    (hfr : 0 < f.evalAt r) (n : ℕ) :
    coeff n f ≤ Real.exp (Real.log (f.evalAt r) - (n : ℝ) * Real.log r) := by
  rw [Real.exp_sub, Real.exp_log hfr, Real.exp_natCast_mul, Real.exp_log hr0]
  exact coeff_le_evalAt_div_pow hf hr0 hr n

/-- **Maximum modulus on circles along the positive real ray** (`evalAt` form): for `f : ℝ⟦X⟧`
with nonnegative coefficients on the open disc of radius `R₀` and `0 < r < R₀`, `f.evalAt r` is
the greatest element of `(fun z : ℂ ↦ ‖f.evalAt z‖) '' Metric.sphere 0 r`, attained at `z = r`. -/
theorem isGreatest_norm_evalAt_sphere (hf : f.OnOpenDisc R₀) (hr0 : 0 < r) (hr : r < R₀) :
    IsGreatest ((fun z : ℂ ↦ ‖f.evalAt z‖) '' Metric.sphere (0 : ℂ) r) (f.evalAt r) := by
  refine ⟨⟨(r : ℂ), ?_, ?_⟩, ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  · dsimp only
    rw [evalAt_complex_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (evalAt_nonneg hf hr0.le hr)]
  · rintro _ ⟨z, hz, rfl⟩
    have hzr : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    exact (norm_evalAt_complex_le hf (hzr ▸ hr)).trans_eq (congrArg f.evalAt hzr)

/-- **Maximum modulus on circles along the positive real ray** (complexified series form): for
`f : ℝ⟦X⟧` with nonnegative coefficients on the open disc of radius `R₀` and `0 < r < R₀`,
`f.evalAt r` is the greatest element of
`(fun z : ℂ ↦ ‖(f.map (algebraMap ℝ ℂ)).evalAt z‖) '' Metric.sphere 0 r`, attained at `z = r`. -/
theorem isGreatest_norm_evalAt_map_ofReal_sphere (hf : f.OnOpenDisc R₀) (hr0 : 0 < r)
    (hr : r < R₀) :
    IsGreatest ((fun z : ℂ ↦ ‖(f.map (algebraMap ℝ ℂ)).evalAt z‖) '' Metric.sphere (0 : ℂ) r)
      (f.evalAt r) := by
  simpa only [evalAt_map_algebraMap] using isGreatest_norm_evalAt_sphere hf hr0 hr

/-- **Circle supremum identity** (`evalAt` form): for `f : ℝ⟦X⟧` with nonnegative coefficients on
the open disc of radius `R₀` and `0 < r < R₀`,
`sSup ((fun z : ℂ ↦ ‖f.evalAt z‖) '' Metric.sphere 0 r) = f.evalAt r`. -/
theorem sSup_norm_evalAt_sphere (hf : f.OnOpenDisc R₀) (hr0 : 0 < r) (hr : r < R₀) :
    sSup ((fun z : ℂ ↦ ‖f.evalAt z‖) '' Metric.sphere (0 : ℂ) r) = f.evalAt r :=
  (isGreatest_norm_evalAt_sphere hf hr0 hr).csSup_eq

/-- **Circle supremum identity** (complexified series form): for `f : ℝ⟦X⟧` with nonnegative
coefficients on the open disc of radius `R₀` and `0 < r < R₀`,
`sSup ((fun z : ℂ ↦ ‖(f.map (algebraMap ℝ ℂ)).evalAt z‖) '' Metric.sphere 0 r) = f.evalAt r`. -/
theorem sSup_norm_evalAt_map_ofReal_sphere (hf : f.OnOpenDisc R₀) (hr0 : 0 < r) (hr : r < R₀) :
    sSup ((fun z : ℂ ↦ ‖(f.map (algebraMap ℝ ℂ)).evalAt z‖) '' Metric.sphere (0 : ℂ) r) =
      f.evalAt r :=
  (isGreatest_norm_evalAt_map_ofReal_sphere hf hr0 hr).csSup_eq

end CauchyBounds

/-! ### Hayman's Tilted Mean, Tilted Variance, and Non-Monomial Positivity -/

section CumulantDefs

/-- **Hayman's tilted mean function** $\mathfrak{a}_f(r) := r f'(r) / f(r)$ of a real formal power
series `f : ℝ⟦X⟧` at `r : ℝ`, where `f'` is the formal derivative `d⁄dX f` evaluated via
`PowerSeries.evalAt`. -/
noncomputable def tiltedMean (f : ℝ⟦X⟧) (r : ℝ) : ℝ :=
  r * (d⁄dX f).evalAt r / f.evalAt r

/-- Unfolding formula for `PowerSeries.tiltedMean`. -/
theorem tiltedMean_def (f : ℝ⟦X⟧) (r : ℝ) :
    f.tiltedMean r = r * (d⁄dX f).evalAt r / f.evalAt r :=
  (rfl)

/-- Evaluating `PowerSeries.tiltedMean` at `r = 0` gives `0`. -/
@[simp, grind =]
theorem tiltedMean_zero_right (f : ℝ⟦X⟧) : f.tiltedMean 0 = 0 := by
  simp [tiltedMean]

/-- **Hayman's tilted variance function**
$\mathfrak{b}_f(r) := (r^2 f''(r) + r f'(r)) / f(r) - \mathfrak{a}_f(r)^2$ of a real formal power
series `f : ℝ⟦X⟧` at `r : ℝ`. -/
noncomputable def tiltedVar (f : ℝ⟦X⟧) (r : ℝ) : ℝ :=
  (r ^ 2 * (d⁄dX (d⁄dX f)).evalAt r + r * (d⁄dX f).evalAt r) / f.evalAt r - (f.tiltedMean r) ^ 2

/-- Unfolding formula for `PowerSeries.tiltedVar`. -/
theorem tiltedVar_def (f : ℝ⟦X⟧) (r : ℝ) :
    f.tiltedVar r =
      (r ^ 2 * (d⁄dX (d⁄dX f)).evalAt r + r * (d⁄dX f).evalAt r) / f.evalAt r -
        (f.tiltedMean r) ^ 2 :=
  (rfl)

/-- Evaluating `PowerSeries.tiltedVar` at `r = 0` gives `0`. -/
@[simp, grind =]
theorem tiltedVar_zero_right (f : ℝ⟦X⟧) : f.tiltedVar 0 = 0 := by
  simp [tiltedVar]

/-- A formal power series `f` over a preordered type with `0` has *at least two positive
coefficients* (or is *non-monomial nonnegative*) if all its coefficients are nonnegative and there
exist distinct indices `i ≠ j` in `ℕ` at which `f` is strictly positive. Over a preordered
semiring, this is characterized in terms of `PowerSeries.coeff` by
`PowerSeries.hasTwoPosCoeffs_iff`. -/
class HasTwoPosCoeffs {R : Type*} [Zero R] [Preorder R] (f : R⟦X⟧) : Prop
    extends HasNonnegCoeffs f where
  /-- There exist two distinct univariate indices with strictly positive coefficients. -/
  exists_ne_apply_single_pos :
    ∃ i j : ℕ, i ≠ j ∧ 0 < f (Finsupp.single () i) ∧ 0 < f (Finsupp.single () j)

/-- Unfolding characterization of `PowerSeries.HasTwoPosCoeffs` over `[Zero R] [Preorder R]`. -/
theorem hasTwoPosCoeffs_def {R : Type*} [Zero R] [Preorder R] {f : R⟦X⟧} :
    HasTwoPosCoeffs f ↔
      HasNonnegCoeffs f ∧
        ∃ i j : ℕ, i ≠ j ∧ 0 < f (Finsupp.single () i) ∧ 0 < f (Finsupp.single () j) :=
  ⟨fun h ↦ ⟨h.toHasNonnegCoeffs, h.exists_ne_apply_single_pos⟩,
    fun ⟨h₁, h₂⟩ ↦ { toHasNonnegCoeffs := h₁, exists_ne_apply_single_pos := h₂ }⟩

/-- Over a preordered semiring, `f` satisfies `HasTwoPosCoeffs` if and only if `HasNonnegCoeffs f`
holds and there exist `i ≠ j` in `ℕ` with `0 < coeff i f` and `0 < coeff j f`. -/
@[simp, grind =]
theorem hasTwoPosCoeffs_iff {R : Type*} [Semiring R] [Preorder R] {f : R⟦X⟧} :
    HasTwoPosCoeffs f ↔
      HasNonnegCoeffs f ∧ ∃ i j : ℕ, i ≠ j ∧ 0 < coeff i f ∧ 0 < coeff j f :=
  hasTwoPosCoeffs_def

/-- A single monomial `monomial n c` never has two positive coefficients. -/
theorem not_hasTwoPosCoeffs_monomial {R : Type*} [Semiring R] [Preorder R] (n : ℕ) (c : R) :
    ¬HasTwoPosCoeffs (monomial n c : R⟦X⟧) := by
  rw [hasTwoPosCoeffs_iff]
  rintro ⟨_, i, j, hij, hi, hj⟩
  rw [coeff_monomial] at hi hj
  split_ifs at hi with hin
  · split_ifs at hj with hjn
    · exact hij (hin.trans hjn.symm)
    · exact lt_irrefl 0 hj
  · exact lt_irrefl 0 hi

/-- A constant formal power series `C c` never has two positive coefficients. -/
theorem not_hasTwoPosCoeffs_C {R : Type*} [Semiring R] [Preorder R] (c : R) :
    ¬HasTwoPosCoeffs (C c : R⟦X⟧) := by
  rw [← monomial_zero_eq_C_apply]
  exact not_hasTwoPosCoeffs_monomial 0 c

/-- The multiplicative identity `1 : R⟦X⟧` does not have two positive coefficients. -/
theorem not_hasTwoPosCoeffs_one {R : Type*} [Semiring R] [Preorder R] :
    ¬HasTwoPosCoeffs (1 : R⟦X⟧) := by
  simpa using not_hasTwoPosCoeffs_C (1 : R)

/-- The indeterminate `X : R⟦X⟧` does not have two positive coefficients. -/
theorem not_hasTwoPosCoeffs_X {R : Type*} [Semiring R] [Preorder R] :
    ¬HasTwoPosCoeffs (X : R⟦X⟧) := by
  rw [X_eq]
  exact not_hasTwoPosCoeffs_monomial 1 (1 : R)

/-- The real formal exponential series `exp ℝ` has at least two positive coefficients. -/
instance instHasTwoPosCoeffsExpReal : HasTwoPosCoeffs (exp ℝ) := by
  rw [hasTwoPosCoeffs_iff]
  refine ⟨inferInstance, 0, 1, Nat.zero_ne_one, ?_, ?_⟩
  · simp
  · simp

/-- Non-vacuity witness: there exists a real formal power series with at least two positive
coefficients. -/
theorem exists_hasTwoPosCoeffs_real : ∃ f : ℝ⟦X⟧, HasTwoPosCoeffs f :=
  ⟨exp ℝ, inferInstance⟩

/-- Non-tautology witness: there exists a real formal power series with nonnegative coefficients
that does not have two positive coefficients. -/
theorem exists_not_hasTwoPosCoeffs_real :
    ∃ f : ℝ⟦X⟧, HasNonnegCoeffs f ∧ ¬HasTwoPosCoeffs f :=
  ⟨1, inferInstance, not_hasTwoPosCoeffs_one⟩

end CumulantDefs

/-! ### Termwise Differentiation, Variance Series, and Strict Legendre Convexity -/

section TermwiseAndVariance

/-- **Termwise differentiation of real power series on an open disc**: if `f : ℝ⟦X⟧` lies on the
open disc of radius `R₀`, then at every `x : ℝ` with `|x| < R₀` the evaluation map `f.evalAt` has
derivative `(d⁄dX f).evalAt x`. -/
theorem OnOpenDisc.hasDerivAt_evalAt {f : ℝ⟦X⟧} {R₀ x : ℝ} (hf : f.OnOpenDisc R₀)
    (hx : |x| < R₀) : HasDerivAt f.evalAt ((d⁄dX f).evalAt x) x := by
  obtain ⟨s, hxs, hsR⟩ := exists_between hx
  have hs0 : 0 < s := (abs_nonneg x).trans_lt hxs
  let t : Set ℝ := Metric.ball 0 s
  have ht_open : IsOpen t := Metric.isOpen_ball
  have ht_pre : IsPreconnected t := (convex_ball (0 : ℝ) s).isPreconnected
  have hx_mem : x ∈ t := by rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
  let g : ℕ → ℝ → ℝ := fun n y ↦ coeff n f * y ^ n
  let g' : ℕ → ℝ → ℝ := fun n y ↦ coeff n f * ((n : ℝ) * y ^ (n - 1))
  let u : ℕ → ℝ := fun n ↦ ‖coeff n f‖ * ((n : ℝ) * s ^ (n - 1))
  have hs_abs : |s| < R₀ := by rwa [abs_of_pos hs0]
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hdf := hf.derivative.summable_norm_coeff_mul_pow hs_abs
    refine hdf.congr fun n ↦ ?_
    simp only [u, coeff_derivative, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [norm_mul, show ‖(n : ℝ) + 1‖ = (n : ℝ) + 1 from Real.norm_of_nonneg (by positivity)]
    ring
  have hg_deriv : ∀ n, ∀ y ∈ t, HasDerivAt (g n) (g' n y) y := fun n y _ ↦
    (hasDerivAt_pow n y).const_mul (coeff n f)
  have hg'_le : ∀ n, ∀ y ∈ t, ‖g' n y‖ ≤ u n := by
    intro n y hy
    have hy_le : |y| ≤ s := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
      exact hy.le
    simp only [g', u, norm_mul, norm_pow]
    rw [RCLike.norm_natCast, Real.norm_eq_abs y]
    gcongr
  have hg0 : Summable (fun n ↦ g n x) := by
    have hnorm : ‖x‖ < R₀ := by rwa [Real.norm_eq_abs]
    simpa only [g, smul_eq_mul] using (hf.hasSum_evalAt hnorm).summable
  have htsum := hasDerivAt_tsum_of_isPreconnected hu ht_open ht_pre hg_deriv hg'_le hx_mem hg0
    hx_mem
  have heq_f : (fun z : ℝ ↦ ∑' n : ℕ, g n z) = f.evalAt := by
    ext z
    simp [evalAt_def, g]
  have heq_df : (∑' n : ℕ, g' n x) = (d⁄dX f).evalAt x := by
    have hsum_g' : Summable (fun n ↦ g' n x) := .of_norm_bounded hu fun n ↦ hg'_le n x hx_mem
    rw [hsum_g'.tsum_eq_zero_add]
    simp only [g', Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    rw [evalAt_def]
    refine tsum_congr fun n ↦ ?_
    rw [coeff_derivative, smul_eq_mul]
    push_cast
    ring
  rwa [heq_f, heq_df] at htsum

/-- **First factorial moment series**: for `f : ℝ⟦X⟧` on the open disc of radius `R₀` and
`|r| < R₀`, `∑_{k=0}^∞ k ([X^k] f) r^k = r f'(r)`. -/
theorem OnOpenDisc.hasSum_mul_evalAt_derivative {f : ℝ⟦X⟧} {R₀ r : ℝ} (hf : f.OnOpenDisc R₀)
    (hr : |r| < R₀) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * coeff k f * r ^ k) (r * (d⁄dX f).evalAt r) := by
  have hr_norm : ‖r‖ < R₀ := by rwa [Real.norm_eq_abs]
  have hdf := (hf.derivative.hasSum_evalAt hr_norm).mul_left r
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  refine hdf.congr_fun fun k ↦ ?_
  rw [coeff_derivative, smul_eq_mul]
  push_cast
  ring

/-- **Second raw moment series**: for `f : ℝ⟦X⟧` on the open disc of radius `R₀` and `|r| < R₀`,
`∑_{k=0}^∞ k^2 ([X^k] f) r^k = r^2 f''(r) + r f'(r)`. -/
theorem OnOpenDisc.hasSum_sq_mul_evalAt_derivative {f : ℝ⟦X⟧} {R₀ r : ℝ} (hf : f.OnOpenDisc R₀)
    (hr : |r| < R₀) :
    HasSum (fun k : ℕ ↦ (k : ℝ) ^ 2 * coeff k f * r ^ k)
      (r ^ 2 * (d⁄dX (d⁄dX f)).evalAt r + r * (d⁄dX f).evalAt r) := by
  have h1 := hf.hasSum_mul_evalAt_derivative hr
  have h2 := (hf.derivative.hasSum_mul_evalAt_derivative hr).mul_left r
  have h2' : HasSum (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) * coeff k f * r ^ k)
      (r ^ 2 * (d⁄dX (d⁄dX f)).evalAt r) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    rw [show r ^ 2 * (d⁄dX (d⁄dX f)).evalAt r = r * (r * (d⁄dX (d⁄dX f)).evalAt r) by ring]
    refine h2.congr_fun fun k ↦ ?_
    rw [coeff_derivative]
    push_cast
    ring
  refine (h2'.add h1).congr_fun fun k ↦ ?_
  ring

/-- **Tilted central second-moment series (`HasSum` form)**: for `f : ℝ⟦X⟧` on the open disc of
radius `R₀` and `|r| < R₀` with `f.evalAt r ≠ 0`, the series
`∑_{k=0}^∞ (k - f.tiltedMean r)^2 ([X^k] f) r^k` converges to `f.evalAt r * f.tiltedVar r`. -/
theorem hasSum_sq_sub_tiltedMean_mul_coeff_mul_pow {f : ℝ⟦X⟧} {R₀ r : ℝ} (hf : f.OnOpenDisc R₀)
    (hr : |r| < R₀) (hfr : f.evalAt r ≠ 0) :
    HasSum (fun k : ℕ ↦ ((k : ℝ) - f.tiltedMean r) ^ 2 * coeff k f * r ^ k)
      (f.evalAt r * f.tiltedVar r) := by
  have hr_norm : ‖r‖ < R₀ := by rwa [Real.norm_eq_abs]
  have h0 : HasSum (fun k : ℕ ↦ coeff k f * r ^ k) (f.evalAt r) := by
    simpa only [smul_eq_mul] using hf.hasSum_evalAt hr_norm
  have h1 := hf.hasSum_mul_evalAt_derivative hr
  have h2 := hf.hasSum_sq_mul_evalAt_derivative hr
  set μ := f.tiltedMean r with hμ
  have hcomb := (h2.sub (h1.mul_left (2 * μ))).add (h0.mul_left (μ ^ 2))
  have hval : (r ^ 2 * (d⁄dX (d⁄dX f)).evalAt r + r * (d⁄dX f).evalAt r -
      2 * μ * (r * (d⁄dX f).evalAt r)) + μ ^ 2 * f.evalAt r =
      f.evalAt r * f.tiltedVar r := by
    have hμf : r * (d⁄dX f).evalAt r = μ * f.evalAt r := by
      rw [hμ, tiltedMean, div_mul_cancel₀ _ hfr]
    rw [tiltedVar, ← hμ, mul_sub, mul_div_cancel₀ _ hfr, hμf]
    ring
  rw [hval] at hcomb
  refine hcomb.congr_fun fun k ↦ ?_
  ring

/-- **Summability of the tilted variance series**: for `f : ℝ⟦X⟧` on the open disc of radius `R₀`
and `|r| < R₀` with `f.evalAt r ≠ 0`, `fun k ↦ (k - f.tiltedMean r)^2 * coeff k f * r ^ k` is
summable. -/
theorem summable_sq_sub_tiltedMean_mul_coeff_mul_pow {f : ℝ⟦X⟧} {R₀ r : ℝ} (hf : f.OnOpenDisc R₀)
    (hr : |r| < R₀) (hfr : f.evalAt r ≠ 0) :
    Summable fun k : ℕ ↦ ((k : ℝ) - f.tiltedMean r) ^ 2 * coeff k f * r ^ k :=
  (hasSum_sq_sub_tiltedMean_mul_coeff_mul_pow hf hr hfr).summable

/-- **Tilted variance identity**: for `f : ℝ⟦X⟧` on the open disc of radius `R₀` and `|r| < R₀`
with `f.evalAt r ≠ 0`,
`f.tiltedVar r = (f.evalAt r)⁻¹ * ∑' k, (k - f.tiltedMean r)^2 * coeff k f * r ^ k`. -/
theorem tiltedVar_eq_inv_evalAt_mul_tsum {f : ℝ⟦X⟧} {R₀ r : ℝ} (hf : f.OnOpenDisc R₀)
    (hr : |r| < R₀) (hfr : f.evalAt r ≠ 0) :
    f.tiltedVar r =
      (f.evalAt r)⁻¹ * ∑' k : ℕ, ((k : ℝ) - f.tiltedMean r) ^ 2 * coeff k f * r ^ k := by
  rw [(hasSum_sq_sub_tiltedMean_mul_coeff_mul_pow hf hr hfr).tsum_eq, inv_mul_cancel_left₀ hfr]

/-- **Nonnegativity of Hayman's tilted variance**: for `f : ℝ⟦X⟧` with nonnegative coefficients on
the open disc of radius `R₀` and `0 ≤ r < R₀`, `0 ≤ f.tiltedVar r`. -/
theorem tiltedVar_nonneg {f : ℝ⟦X⟧} [HasNonnegCoeffs f] {R₀ r : ℝ} (hf : f.OnOpenDisc R₀)
    (hr0 : 0 ≤ r) (hr : r < R₀) : 0 ≤ f.tiltedVar r := by
  rcases (evalAt_nonneg hf hr0 hr).eq_or_lt with hfr0 | hfr_pos
  · simp [tiltedVar, tiltedMean, ← hfr0]
  · have hr_abs : |r| < R₀ := by rwa [abs_of_nonneg hr0]
    rw [tiltedVar_eq_inv_evalAt_mul_tsum hf hr_abs hfr_pos.ne']
    exact mul_nonneg (inv_nonneg.mpr hfr_pos.le) (tsum_nonneg fun k ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (coeff_nonneg f k)) (pow_nonneg hr0 k))

/-- **Derivative of the logarithmic saddle-point objective**: for `f : ℝ⟦X⟧` on the open disc of
radius `R₀`, `0 < r < R₀`, `0 < f.evalAt r`, and `n : ℕ`, the function
`x ↦ Real.log (f.evalAt x) - n * Real.log x` has derivative `(f.tiltedMean r - n) / r` at `r`. -/
theorem hasDerivAt_log_evalAt_sub_mul_log {f : ℝ⟦X⟧} {R₀ r : ℝ} (hf : f.OnOpenDisc R₀)
    (hr0 : 0 < r) (hr : r < R₀) (hfr : 0 < f.evalAt r) (n : ℕ) :
    HasDerivAt (fun x ↦ Real.log (f.evalAt x) - (n : ℝ) * Real.log x)
      ((f.tiltedMean r - (n : ℝ)) / r) r := by
  have hr_abs : |r| < R₀ := by rwa [abs_of_pos hr0]
  have hd1 := (hf.hasDerivAt_evalAt hr_abs).log hfr.ne'
  have hd2 := (Real.hasDerivAt_log hr0.ne').const_mul (n : ℝ)
  refine (hd1.sub hd2).congr_deriv ?_
  rw [tiltedMean]
  have hr_ne : r ≠ 0 := hr0.ne'
  have hfr_ne : f.evalAt r ≠ 0 := hfr.ne'
  field_simp

/-- `deriv` companion to `PowerSeries.hasDerivAt_log_evalAt_sub_mul_log`. -/
theorem deriv_log_evalAt_sub_mul_log {f : ℝ⟦X⟧} {R₀ r : ℝ} (hf : f.OnOpenDisc R₀)
    (hr0 : 0 < r) (hr : r < R₀) (hfr : 0 < f.evalAt r) (n : ℕ) :
    deriv (fun x ↦ Real.log (f.evalAt x) - (n : ℝ) * Real.log x) r =
      (f.tiltedMean r - (n : ℝ)) / r :=
  (hasDerivAt_log_evalAt_sub_mul_log hf hr0 hr hfr n).deriv

/-- **Differential law for Hayman's tilted mean**: for `f : ℝ⟦X⟧` on the open disc of radius `R₀`
and `0 < r < R₀` with `f.evalAt r ≠ 0`, `f.tiltedMean` has derivative `f.tiltedVar r / r` at
`r`. -/
theorem hasDerivAt_tiltedMean {f : ℝ⟦X⟧} {R₀ r : ℝ} (hf : f.OnOpenDisc R₀)
    (hr0 : 0 < r) (hr : r < R₀) (hfr : f.evalAt r ≠ 0) :
    HasDerivAt f.tiltedMean (f.tiltedVar r / r) r := by
  have hr_abs : |r| < R₀ := by rwa [abs_of_pos hr0]
  have hdf := hf.hasDerivAt_evalAt hr_abs
  have hddf := hf.derivative.hasDerivAt_evalAt hr_abs
  have hnum : HasDerivAt (fun x ↦ x * (d⁄dX f).evalAt x)
      (1 * (d⁄dX f).evalAt r + r * (d⁄dX (d⁄dX f)).evalAt r) r :=
    (hasDerivAt_id r).mul hddf
  have hquot := hnum.div hdf hfr
  refine hquot.congr_deriv ?_
  rw [tiltedVar, tiltedMean]
  have hr_ne : r ≠ 0 := hr0.ne'
  field_simp
  ring

/-- `deriv` companion to `PowerSeries.hasDerivAt_tiltedMean`. -/
theorem deriv_tiltedMean {f : ℝ⟦X⟧} {R₀ r : ℝ} (hf : f.OnOpenDisc R₀)
    (hr0 : 0 < r) (hr : r < R₀) (hfr : f.evalAt r ≠ 0) :
    deriv f.tiltedMean r = f.tiltedVar r / r :=
  (hasDerivAt_tiltedMean hf hr0 hr hfr).deriv

end TermwiseAndVariance

section TwoPosConvexity

variable {f : ℝ⟦X⟧} [HasTwoPosCoeffs f] {R₀ r : ℝ}

/-- If `f : ℝ⟦X⟧` has at least two positive coefficients and lies on the open disc of radius `R₀`,
then `0 < f.evalAt r` for every `0 < r < R₀`. -/
theorem evalAt_pos_of_hasTwoPosCoeffs (hf : f.OnOpenDisc R₀) (hr0 : 0 < r) (hr : r < R₀) :
    0 < f.evalAt r := by
  obtain ⟨_, ⟨i, _, _, hi, _⟩⟩ := hasTwoPosCoeffs_iff.mp ‹HasTwoPosCoeffs f›
  exact (mul_pos hi (pow_pos hr0 i)).trans_le (coeff_mul_pow_le_evalAt hf hr0.le hr i)

/-- **Strict positivity of Hayman's tilted variance**: if `f : ℝ⟦X⟧` has at least two positive
coefficients and lies on the open disc of radius `R₀`, then `0 < f.tiltedVar r` for every
`0 < r < R₀`. -/
theorem tiltedVar_pos_of_hasTwoPosCoeffs (hf : f.OnOpenDisc R₀) (hr0 : 0 < r) (hr : r < R₀) :
    0 < f.tiltedVar r := by
  have hfr : 0 < f.evalAt r := evalAt_pos_of_hasTwoPosCoeffs hf hr0 hr
  have hr_abs : |r| < R₀ := by rwa [abs_of_pos hr0]
  have hsum := hasSum_sq_sub_tiltedMean_mul_coeff_mul_pow hf hr_abs hfr.ne'
  obtain ⟨_, ⟨i, j, hij, hi, hj⟩⟩ := hasTwoPosCoeffs_iff.mp ‹HasTwoPosCoeffs f›
  have hex : ∃ m : ℕ, (m : ℝ) ≠ f.tiltedMean r ∧ 0 < coeff m f := by
    by_cases him : (i : ℝ) = f.tiltedMean r
    · refine ⟨j, fun hjm ↦ hij ?_, hj⟩
      exact Nat.cast_injective (him.trans hjm.symm)
    · exact ⟨i, him, hi⟩
  obtain ⟨m, hm_ne, hm_pos⟩ := hex
  have hterm_pos : 0 < ((m : ℝ) - f.tiltedMean r) ^ 2 * coeff m f * r ^ m := by
    have hsq : 0 < ((m : ℝ) - f.tiltedMean r) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hm_ne)
    positivity
  have hle : ((m : ℝ) - f.tiltedMean r) ^ 2 * coeff m f * r ^ m ≤
      f.evalAt r * f.tiltedVar r := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.le_tsum m fun k _ ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (coeff_nonneg f k)) (pow_nonneg hr0.le k)
  exact pos_of_mul_pos_right (hterm_pos.trans_le hle) hfr.le

/-- **Strict monotonicity of Hayman's tilted mean**: if `f : ℝ⟦X⟧` has at least two positive
coefficients and lies on the open disc of radius `R₀`, then `f.tiltedMean` is strictly increasing
on `Set.Ioo 0 R₀`. -/
theorem strictMonoOn_tiltedMean (hf : f.OnOpenDisc R₀) :
    StrictMonoOn f.tiltedMean (Set.Ioo 0 R₀) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 R₀) ?_ fun x hx ↦ ?_
  · intro x hx
    exact (hasDerivAt_tiltedMean hf hx.1 hx.2
      (evalAt_pos_of_hasTwoPosCoeffs hf hx.1 hx.2).ne').continuousAt.continuousWithinAt
  · rw [interior_Ioo] at hx
    rw [deriv_tiltedMean hf hx.1 hx.2 (evalAt_pos_of_hasTwoPosCoeffs hf hx.1 hx.2).ne']
    exact div_pos (tiltedVar_pos_of_hasTwoPosCoeffs hf hx.1 hx.2) hx.1

/-- **Strict Legendre logarithmic convexity**: if `f : ℝ⟦X⟧` has at least two positive
coefficients and lies on the open disc of radius `R₀`, then the logarithmic moment-generating
function `t ↦ Real.log (f.evalAt (Real.exp t))` is strictly convex on `{t : ℝ | Real.exp t < R₀}`.
When `R₀ ≤ 0` the domain is empty and strict convexity holds vacuously; for `0 < R₀` it is an open
half-line (or `Set.univ`). -/
theorem strictConvexOn_log_evalAt_exp (hf : f.OnOpenDisc R₀) :
    StrictConvexOn ℝ {t : ℝ | Real.exp t < R₀} (fun t ↦ Real.log (f.evalAt (Real.exp t))) := by
  let D : Set ℝ := {t : ℝ | Real.exp t < R₀}
  have hD_open : IsOpen D := isOpen_lt Real.continuous_exp continuous_const
  have hD_conv : Convex ℝ D := by
    rintro x hx y hy a b ha hb hab
    have hmax : a • x + b • y ≤ max x y := by
      calc a • x + b • y = a * x + b * y := rfl
        _ ≤ a * max x y + b * max x y :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left x y) ha)
              (mul_le_mul_of_nonneg_left (le_max_right x y) hb)
        _ = max x y := by linear_combination max x y * hab
    have hlt : Real.exp (max x y) < R₀ := by
      rcases max_choice x y with h | h <;> rwa [h]
    exact (Real.exp_le_exp.mpr hmax).trans_lt hlt
  have hderiv : ∀ t ∈ D, HasDerivAt (fun s ↦ Real.log (f.evalAt (Real.exp s)))
      (f.tiltedMean (Real.exp t)) t := by
    intro t ht
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have hexp_abs : |Real.exp t| < R₀ := by
      rw [abs_of_pos hexp_pos]
      exact ht
    have hf_pos : 0 < f.evalAt (Real.exp t) := evalAt_pos_of_hasTwoPosCoeffs hf hexp_pos ht
    have hd := ((hf.hasDerivAt_evalAt hexp_abs).comp t (Real.hasDerivAt_exp t)).log hf_pos.ne'
    refine hd.congr_deriv ?_
    dsimp only [Function.comp_apply]
    rw [tiltedMean, mul_comm]
  refine StrictMonoOn.strictConvexOn_of_deriv hD_conv
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt) ?_
  rw [hD_open.interior_eq]
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [(hderiv t₁ ht₁).deriv, (hderiv t₂ ht₂).deriv]
  exact strictMonoOn_tiltedMean hf ⟨Real.exp_pos t₁, ht₁⟩ ⟨Real.exp_pos t₂, ht₂⟩
    (Real.exp_lt_exp.mpr hlt)

end TwoPosConvexity

/-! ### Uniqueness and Global Optimality of Positive Saddle Points -/

section SaddlePointOptimality

variable {f : ℝ⟦X⟧} [HasTwoPosCoeffs f] {R₀ : ℝ}

/-- **Injectivity of Hayman's tilted mean**: for `f : ℝ⟦X⟧` with at least two positive
coefficients on the open disc of radius `R₀`, `f.tiltedMean` is injective on `Set.Ioo 0 R₀`. -/
theorem injOn_tiltedMean (hf : f.OnOpenDisc R₀) : Set.InjOn f.tiltedMean (Set.Ioo 0 R₀) :=
  (strictMonoOn_tiltedMean hf).injOn

/-- **Uniqueness of positive saddle points**: for any target value `y : ℝ`, at most one
`r⋆ ∈ Set.Ioo 0 R₀` satisfies `f.tiltedMean r⋆ = y`. -/
theorem eq_of_tiltedMean_eq (hf : f.OnOpenDisc R₀) {r₁ r₂ y : ℝ}
    (hr₁ : r₁ ∈ Set.Ioo 0 R₀) (hr₂ : r₂ ∈ Set.Ioo 0 R₀)
    (h₁ : f.tiltedMean r₁ = y) (h₂ : f.tiltedMean r₂ = y) : r₁ = r₂ :=
  injOn_tiltedMean hf hr₁ hr₂ (h₁.trans h₂.symm)

/-- **Strict global optimality of positive saddle points**: if `f : ℝ⟦X⟧` has at least two
positive coefficients on the open disc of radius `R₀` and `r⋆ ∈ Set.Ioo 0 R₀` satisfies the
saddle-point equation `f.tiltedMean r⋆ = n` (`n : ℕ`), then
`f.evalAt r⋆ / r⋆ ^ n < f.evalAt r / r ^ n` for every `r ∈ Set.Ioo 0 R₀` with `r ≠ r⋆`. -/
theorem evalAt_div_pow_lt_of_tiltedMean_eq (hf : f.OnOpenDisc R₀) {n : ℕ} {rStar r : ℝ}
    (hrStar : rStar ∈ Set.Ioo 0 R₀) (hStar : f.tiltedMean rStar = (n : ℝ))
    (hr : r ∈ Set.Ioo 0 R₀) (hne : r ≠ rStar) :
    f.evalAt rStar / rStar ^ n < f.evalAt r / r ^ n := by
  let Φ : ℝ → ℝ := fun x ↦ Real.log (f.evalAt x) - (n : ℝ) * Real.log x
  have hΦ_exp : ∀ x ∈ Set.Ioo (0 : ℝ) R₀, Real.exp (Φ x) = f.evalAt x / x ^ n := fun x hx ↦ by
    rw [Real.exp_sub, Real.exp_log (evalAt_pos_of_hasTwoPosCoeffs hf hx.1 hx.2),
      Real.exp_natCast_mul, Real.exp_log hx.1]
  have hΦ_cont : ∀ x ∈ Set.Ioo (0 : ℝ) R₀, ContinuousAt Φ x := fun x hx ↦
    (hasDerivAt_log_evalAt_sub_mul_log hf hx.1 hx.2
      (evalAt_pos_of_hasTwoPosCoeffs hf hx.1 hx.2) n).continuousAt
  have hΦ_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) R₀, deriv Φ x = (f.tiltedMean x - (n : ℝ)) / x :=
    fun x hx ↦ deriv_log_evalAt_sub_mul_log hf hx.1 hx.2
      (evalAt_pos_of_hasTwoPosCoeffs hf hx.1 hx.2) n
  have hΦ_lt : Φ rStar < Φ r := by
    rcases hne.lt_or_gt with hlt | hgt
    · have hanti : StrictAntiOn Φ (Set.Icc r rStar) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc r rStar)
          (fun x hx ↦ (hΦ_cont x ⟨hr.1.trans_le hx.1, hx.2.trans_lt hrStar.2⟩).continuousWithinAt)
          fun x hx ↦ ?_
        rw [interior_Icc] at hx
        have hx0 : x ∈ Set.Ioo 0 R₀ := ⟨hr.1.trans hx.1, hx.2.trans hrStar.2⟩
        rw [hΦ_deriv x hx0]
        exact div_neg_of_neg_of_pos
          (sub_neg.mpr (hStar ▸ strictMonoOn_tiltedMean hf hx0 hrStar hx.2)) hx0.1
      exact hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
    · have hinc : StrictMonoOn Φ (Set.Icc rStar r) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc rStar r)
          (fun x hx ↦ (hΦ_cont x ⟨hrStar.1.trans_le hx.1, hx.2.trans_lt hr.2⟩).continuousWithinAt)
          fun x hx ↦ ?_
        rw [interior_Icc] at hx
        have hx0 : x ∈ Set.Ioo 0 R₀ := ⟨hrStar.1.trans hx.1, hx.2.trans hr.2⟩
        rw [hΦ_deriv x hx0]
        exact div_pos (sub_pos.mpr (hStar ▸ strictMonoOn_tiltedMean hf hrStar hx0 hx.1)) hx0.1
      exact hinc ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt
  rw [← hΦ_exp rStar hrStar, ← hΦ_exp r hr]
  exact Real.exp_lt_exp.mpr hΦ_lt

/-- **Global optimality of positive saddle points**: if `f : ℝ⟦X⟧` has at least two positive
coefficients on the open disc of radius `R₀` and `r⋆ ∈ Set.Ioo 0 R₀` satisfies
`f.tiltedMean r⋆ = n` (`n : ℕ`), then `f.evalAt r⋆ / r⋆ ^ n ≤ f.evalAt r / r ^ n` for all
`r ∈ Set.Ioo 0 R₀` (and `coeff n f ≤ f.evalAt r⋆ / r⋆ ^ n` by
`PowerSeries.coeff_le_evalAt_div_pow`). -/
theorem evalAt_div_pow_le_of_tiltedMean_eq (hf : f.OnOpenDisc R₀) {n : ℕ} {rStar r : ℝ}
    (hrStar : rStar ∈ Set.Ioo 0 R₀) (hStar : f.tiltedMean rStar = (n : ℝ))
    (hr : r ∈ Set.Ioo 0 R₀) :
    f.evalAt rStar / rStar ^ n ≤ f.evalAt r / r ^ n := by
  rcases eq_or_ne r rStar with rfl | hne
  · exact le_rfl
  · exact (evalAt_div_pow_lt_of_tiltedMean_eq hf hrStar hStar hr hne).le

end SaddlePointOptimality

/-! ### Exponential Stirling Lower Bound and Binary-Entropy Chernoff Bound -/

section StirlingAndChernoff

/-- The real formal exponential power series `exp ℝ` is entire (`PowerSeries.IsEntire`). -/
theorem isEntire_exp_real : (exp ℝ).IsEntire := by
  refine isEntire_iff.mpr fun r ↦ ?_
  rw [isRestricted_iff']
  refine (Real.summable_pow_div_factorial r).tendsto_atTop_zero.congr fun n ↦ ?_
  rw [coeff_exp]
  simp only [one_div, map_inv₀, map_natCast, norm_inv, RCLike.norm_natCast]
  ring

/-- Evaluating the real formal exponential series `exp ℝ` at any `x : ℝ` yields `Real.exp x`. -/
@[simp, grind =]
theorem evalAt_exp_real (x : ℝ) : (exp ℝ).evalAt x = Real.exp x := by
  rw [evalAt_exp, Real.exp_eq_exp_ℝ]

/-- Hayman's tilted mean of `exp ℝ` is the identity `r` for all `r : ℝ`. -/
@[simp, grind =]
theorem tiltedMean_exp_real (r : ℝ) : (exp ℝ).tiltedMean r = r := by
  rw [tiltedMean, derivative_exp, evalAt_exp_real, mul_div_cancel_right₀ _ (Real.exp_pos r).ne']

/-- Hayman's tilted variance of `exp ℝ` is `r` for all `r : ℝ`. -/
@[simp, grind =]
theorem tiltedVar_exp_real (r : ℝ) : (exp ℝ).tiltedVar r = r := by
  rw [tiltedVar, tiltedMean_exp_real, derivative_exp, derivative_exp, evalAt_exp_real]
  have hexp : Real.exp r ≠ 0 := (Real.exp_pos r).ne'
  field_simp
  ring

/-- **Exponential Stirling lower bound**: for every `n : ℕ` (in particular for `1 ≤ n`, attained
at the unique positive saddle point `r⋆ = n` of `exp ℝ`),
`((n : ℝ) / Real.exp 1) ^ n ≤ n.factorial`. -/
theorem div_exp_pow_le_factorial (n : ℕ) :
    ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hle := coeff_le_evalAt_div_pow (isEntire_exp_real.onOpenDisc ((n : ℝ) + 1)) hn_pos
      (lt_add_one (n : ℝ)) n
    rw [coeff_exp, evalAt_exp_real] at hle
    simp only [one_div, map_inv₀, map_natCast] at hle
    have hexp_pow : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
      rw [← Real.exp_natCast_mul, mul_one]
    rw [hexp_pow, inv_le_comm₀ (Nat.cast_pos.mpr n.factorial_pos)
      (div_pos (pow_pos (Real.exp_pos 1) n) (pow_pos hn_pos n)), inv_div, ← div_pow] at hle
    exact hle

/-- For every integer `N ≥ 2`, the binomial polynomial `(1 + X : ℝ⟦X⟧) ^ N` has at least two
positive coefficients. -/
theorem hasTwoPosCoeffs_one_add_X_pow {N : ℕ} (hN : 2 ≤ N) :
    HasTwoPosCoeffs ((1 + X : ℝ⟦X⟧) ^ N) := by
  have hpoly : ((1 + X : ℝ⟦X⟧) ^ N) =
      (((1 + Polynomial.X : Polynomial ℝ) ^ N : Polynomial ℝ) : ℝ⟦X⟧) := by simp
  rw [hasTwoPosCoeffs_iff]
  refine ⟨inferInstance, 0, 1, Nat.zero_ne_one, ?_, ?_⟩
  · rw [hpoly, Polynomial.coeff_coe, add_comm, Polynomial.coeff_X_add_one_pow,
      Nat.choose_zero_right, Nat.cast_one]
    exact zero_lt_one
  · rw [hpoly, Polynomial.coeff_coe, add_comm, Polynomial.coeff_X_add_one_pow,
      Nat.choose_one_right]
    exact Nat.cast_pos.mpr (by omega)

/-- Evaluating the binomial formal power series `(1 + X : ℝ⟦X⟧) ^ N` at `r : ℝ` yields
`(1 + r) ^ N`. -/
@[simp, grind =]
theorem evalAt_one_add_X_pow (N : ℕ) (r : ℝ) :
    ((1 + X : ℝ⟦X⟧) ^ N).evalAt r = (1 + r) ^ N := by
  have h1X : (1 + X : ℝ⟦X⟧).IsEntire := isEntire_one.add isEntire_X
  rw [h1X.evalAt_pow, isEntire_one.evalAt_add isEntire_X, evalAt_one, evalAt_X]

/-- **Tilted mean of the binomial polynomial**: for every `N : ℕ` and every `r : ℝ` with `-1 < r`
(in particular for every `0 < r`), `((1 + X : ℝ⟦X⟧) ^ N).tiltedMean r = N * r / (1 + r)`. -/
theorem tiltedMean_one_add_X_pow (N : ℕ) {r : ℝ} (hr : -1 < r) :
    ((1 + X : ℝ⟦X⟧) ^ N).tiltedMean r = (N : ℝ) * r / (1 + r) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [tiltedMean]
  · have h1r : 0 < 1 + r := by linarith
    have h1X : (1 + X : ℝ⟦X⟧).IsEntire := isEntire_one.add isEntire_X
    have hd : d⁄dX ((1 + X : ℝ⟦X⟧) ^ N) = (N : ℝ) • (1 + X : ℝ⟦X⟧) ^ (N - 1) := by
      rw [derivative_pow]
      have hd1 : d⁄dX (1 + X : ℝ⟦X⟧) = 1 := by simp
      rw [hd1, mul_one, smul_eq_C_mul, map_natCast]
    rw [tiltedMean, hd, (h1X.pow (N - 1)).evalAt_smul, evalAt_one_add_X_pow,
      evalAt_one_add_X_pow, smul_eq_mul]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
    rw [Nat.succ_sub_one, pow_succ (1 + r) m]
    have hpow : (1 + r) ^ m ≠ 0 := pow_ne_zero m h1r.ne'
    have h1r_ne : 1 + r ≠ 0 := h1r.ne'
    field_simp

/-- Characterization of the saddle-point equation for `(1 + X : ℝ⟦X⟧) ^ N` on `{r : ℝ | -1 < r}`
when `k < N`: `((1 + X) ^ N).tiltedMean r = k` holds if and only if `r = k / (N - k)`. -/
theorem tiltedMean_one_add_X_pow_eq_iff {N k : ℕ} (hkN : k < N) {r : ℝ} (hr : -1 < r) :
    ((1 + X : ℝ⟦X⟧) ^ N).tiltedMean r = (k : ℝ) ↔ r = (k : ℝ) / ((N : ℝ) - k) := by
  have h1r : 0 < 1 + r := by linarith
  have hNk : 0 < (N : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hkN)
  rw [tiltedMean_one_add_X_pow N hr, div_eq_iff h1r.ne', eq_div_iff hNk.ne']
  refine ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For `0 < k < N`, `r⋆ = k / (N - k)` is the unique positive solution `r ∈ Set.Ioi 0` to
`((1 + X : ℝ⟦X⟧) ^ N).tiltedMean r = k`. -/
theorem existsUnique_pos_tiltedMean_one_add_X_pow_eq {N k : ℕ} (hk0 : 0 < k) (hkN : k < N) :
    ∃! r : ℝ, r ∈ Set.Ioi (0 : ℝ) ∧ ((1 + X : ℝ⟦X⟧) ^ N).tiltedMean r = (k : ℝ) := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hNk_pos : 0 < (N : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hkN)
  have hr_pos : 0 < (k : ℝ) / ((N : ℝ) - k) := div_pos hk_pos hNk_pos
  refine ⟨(k : ℝ) / ((N : ℝ) - k), ⟨hr_pos, ?_⟩, ?_⟩
  · exact (tiltedMean_one_add_X_pow_eq_iff hkN (by linarith)).mpr rfl
  · rintro r ⟨hr0, hr_eq⟩
    exact (tiltedMean_one_add_X_pow_eq_iff hkN (by linarith [Set.mem_Ioi.mp hr0])).mp hr_eq

/-- **Binary-entropy Chernoff upper bound on binomial coefficients**: for integers `0 < k < N`,
`(N.choose k : ℝ) ≤ (N / k) ^ k * (N / (N - k)) ^ (N - k)`. -/
theorem cast_choose_le_div_pow_mul_div_pow {N k : ℕ} (hk0 : 0 < k) (hkN : k < N) :
    (N.choose k : ℝ) ≤ ((N : ℝ) / k) ^ k * ((N : ℝ) / ((N : ℝ) - k)) ^ (N - k) := by
  set r : ℝ := (k : ℝ) / ((N : ℝ) - k) with hr_def
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hNk_pos : 0 < (N : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hkN)
  have hr_pos : 0 < r := div_pos hk_pos hNk_pos
  have hpoly : ((1 + X : ℝ⟦X⟧) ^ N) =
      (((1 + Polynomial.X : Polynomial ℝ) ^ N : Polynomial ℝ) : ℝ⟦X⟧) := by simp
  have hcoeff_eq : coeff k ((1 + X : ℝ⟦X⟧) ^ N) = (N.choose k : ℝ) := by
    rw [hpoly, Polynomial.coeff_coe, add_comm, Polynomial.coeff_X_add_one_pow]
  have hf_disc : ((1 + X : ℝ⟦X⟧) ^ N).OnOpenDisc (r + 1) :=
    ((isEntire_one.add isEntire_X).pow N).onOpenDisc (r + 1)
  have hle := coeff_le_evalAt_div_pow hf_disc hr_pos (lt_add_one r) k
  rw [hcoeff_eq, evalAt_one_add_X_pow] at hle
  refine hle.trans_eq ?_
  have h1r : 1 + r = (N : ℝ) / ((N : ℝ) - k) := by
    rw [hr_def]
    field_simp
    ring
  have hsplit : ((N : ℝ) / ((N : ℝ) - k)) ^ N =
      ((N : ℝ) / ((N : ℝ) - k)) ^ k * ((N : ℝ) / ((N : ℝ) - k)) ^ (N - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkN.le]
  rw [h1r, hsplit, hr_def, mul_div_right_comm, ← div_pow]
  congr 2
  field_simp

/-- Natural-subtraction cast companion to `PowerSeries.cast_choose_le_div_pow_mul_div_pow`: for
`0 < k < N`, `(N.choose k : ℝ) ≤ (N / k) ^ k * (N / ↑(N - k)) ^ (N - k)`. -/
theorem cast_choose_le_div_pow_mul_div_sub_cast_pow {N k : ℕ} (hk0 : 0 < k) (hkN : k < N) :
    (N.choose k : ℝ) ≤ ((N : ℝ) / k) ^ k * ((N : ℝ) / ((N - k : ℕ) : ℝ)) ^ (N - k) := by
  rw [Nat.cast_sub hkN.le]
  exact cast_choose_le_div_pow_mul_div_pow hk0 hkN

end StirlingAndChernoff

end PowerSeries
