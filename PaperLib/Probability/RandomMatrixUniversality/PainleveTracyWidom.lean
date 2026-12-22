module

public import PaperLib.Analysis.ODE.PainleveEquations
public import PaperLib.Probability.RandomMatrixUniversality.EdgeUniversality
public import PaperLib.Probability.SpikedSampleCovariance.PhaseTransition

import PaperLib.Probability.RandomMatrixUniversality.AiryPainlevePositivity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Painlevé II Representation of Tracy--Widom Laws and Gavish--Donoho Shrinkage Continuity

This module develops the (under standard Lean axioms) differential-equation and
distribution-function
theory of the
Hastings--McLeod Painlevé II transcendent `q` (`IsPainleveII`, `ODE.IsPainleveII`,
`IsHastingsMcLeodSolution`),
deriving arbitrary-rate exponential right-tail decay, tail integrability, strict monotonicity,
continuity, `(0, 1)`-boundedness, and `0`/`1` boundary limits of the Painlevé II Tracy--Widom
functionals `tracyWidomGUEPainleve` and `tracyWidomGOEPainleve`. It then proves the
Tracy--Widom / Ferrari--Spohn Painlevé II representation theorem
`tracy_widom_painleve_representation`, deduces the cumulative distribution function properties for
the Airy Fredholm laws `tracyWidomGUECdf` and `tracyWidomGOECdf`, provides (Lean with standard
axioms) base-case
witnesses and sharpness counterexamples, and establishes the Marchenko--Pastur soft-edge
fluctuation scale `marchenkoPasturEdgeScale`, oracle and asymptotic Gavish--Donoho Frobenius
shrinkers, and global joint continuity of the data-driven shrinker `bbpFrobeniusShrinker` across
the Marchenko--Pastur edge.

## Main declarations

* standard Lean axioms Painlevé II & Hastings--McLeod CDF theory: `IsPainleveII`,
  `isPainleveII_iff`,
  `IsHastingsMcLeodSolution`, `isHastingsMcLeodSolution_iff`,
  `IsHastingsMcLeodSolution.deriv_neg`, `IsHastingsMcLeodSolution.le_exp_neg_mul`,
  `IsHastingsMcLeodSolution.integrableOn`, `IsHastingsMcLeodSolution.integrableOn_sq`,
  `IsHastingsMcLeodSolution.integrableOn_mul_sq`,
  `IsHastingsMcLeodSolution.integrableOn_sub_mul_sq`, `tracyWidomGUEPainleve`,
  `tracyWidomGOEPainleve`, `tracyWidomGUEPainleve_mem_Ioo`, `tracyWidomGOEPainleve_mem_Ioo`,
  `strictMono_tracyWidomGUEPainleve`, `strictMono_tracyWidomGOEPainleve`,
  `continuous_tracyWidomGUEPainleve`, `continuous_tracyWidomGOEPainleve`,
  `tendsto_tracyWidomGUEPainleve_atTop`, `tendsto_tracyWidomGUEPainleve_atBot`,
  `tendsto_tracyWidomGOEPainleve_atTop`, `tendsto_tracyWidomGOEPainleve_atBot`.
* standard Lean axioms Tracy--Widom Painlevé II representation:
  `tracy_widom_painleve_representation`.
* Proved CDF properties: `tracyWidomGUECdf_mem_Ioo`,
  `tracyWidomGOECdf_mem_Ioo`, `tracyWidomGUECdf_pos`, `tracyWidomGUECdf_lt_one`,
  `tracyWidomGOECdf_pos`, `tracyWidomGOECdf_lt_one`, `strictMono_tracyWidomGUECdf`,
  `strictMono_tracyWidomGOECdf`, `continuous_tracyWidomGUECdf`, `continuous_tracyWidomGOECdf`,
  `tendsto_tracyWidomGUECdf_atTop`, `tendsto_tracyWidomGUECdf_atBot`,
  `tendsto_tracyWidomGOECdf_atTop`, `tendsto_tracyWidomGOECdf_atBot`.
* Base-case (under standard Lean axioms) witnesses & sharpness counterexamples: `isPainleveII_zero`,
  `tracyWidomGUEPainleve_zero`, `tracyWidomGOEPainleve_zero`, `tracyWidom_fredholm_leading_terms`,
  `IsPainleveII.neg`, `not_isHastingsMcLeodSolution_zero`,
  `not_tendsto_tracyWidomGUEPainleve_zero_atBot`, `not_isPainleveII_const_one`.
* standard Lean axioms Marchenko--Pastur edge scale & Gavish--Donoho shrinkage continuity:
  `marchenkoPasturEdgeScale`, `marchenkoPasturEdgeScale_pos`,
  `continuousOn_marchenkoPasturEdgeScale`, `gavishDonohoOracleShrinker`,
  `isMinOn_frobenius_norm_sq_gavishDonohoOracleShrinker`, `gavishDonohoAsymptoticShrinker`,
  `gavishDonohoAsymptoticShrinker_of_le`, `gavishDonohoAsymptoticShrinker_of_gt`,
  `bbpFrobeniusShrinker_bbpOutlier_eq_gavishDonohoAsymptoticShrinker`,
  `continuousAt_bbpFrobeniusShrinker_uncurry`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped Matrix.Norms.Frobenius

namespace ProbabilityTheory

/-! ### standard Lean axioms Painlevé II equation and Hastings--McLeod exponential decay -/

/-- Homogeneous (`α = 0`) Painlevé II predicate `ODE.IsPainleveII q 0`, asserting that
`q : ℝ → ℝ` is a `C²` global solution of `q''(x) = x * q(x) + 2 * q(x) ^ 3`. -/
abbrev IsPainleveII (q : ℝ → ℝ) : Prop :=
  ODE.IsPainleveII q 0

/-- Characterization of `ProbabilityTheory.IsPainleveII` in `x * q(x) + 2 * q(x) ^ 3` form. -/
theorem isPainleveII_iff (q : ℝ → ℝ) :
    IsPainleveII q ↔
      ContDiff ℝ 2 q ∧ ∀ x : ℝ, deriv (deriv q) x = x * q x + 2 * (q x) ^ 3 := by
  dsimp only [IsPainleveII]
  rw [ODE.isPainleveII_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [add_zero, add_comm (2 * q x ^ 3)]

/-- Predicate asserting that `q : ℝ → ℝ` is a Hastings--McLeod solution of Painlevé II:
a globally positive `C²` solution decaying to `0` at `+∞` with Airy tail asymptotic
`q(x) / Ai(x) → 1` as `x → +∞`. -/
def IsHastingsMcLeodSolution (q : ℝ → ℝ) : Prop :=
  IsPainleveII q ∧ (∀ x : ℝ, 0 < q x) ∧
    Filter.Tendsto q Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun x : ℝ ↦ q x / (TauCeti.airyAi (x : ℂ)).re) Filter.atTop (nhds 1)

/-- Definitional unfolding of `ProbabilityTheory.IsHastingsMcLeodSolution`. -/
theorem isHastingsMcLeodSolution_iff (q : ℝ → ℝ) :
    IsHastingsMcLeodSolution q ↔
      IsPainleveII q ∧ (∀ x : ℝ, 0 < q x) ∧
        Filter.Tendsto q Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun x : ℝ ↦ q x / (TauCeti.airyAi (x : ℂ)).re) Filter.atTop (nhds 1) :=
  Iff.rfl

/-- Every Hastings--McLeod solution of Painlevé II has strictly negative first derivative on
`[0, ∞)`. -/
theorem IsHastingsMcLeodSolution.deriv_neg {q : ℝ → ℝ} (hq : IsHastingsMcLeodSolution q)
    {x : ℝ} (hx : 0 ≤ x) : deriv q x < 0 := by
  have hq_on := hq.1.on isOpen_univ
  have hdq : Differentiable ℝ q := fun t ↦ hq_on.differentiableAt (mem_univ t)
  have hddq : Differentiable ℝ (deriv q) := fun t ↦ hq_on.differentiableAt_deriv (mem_univ t)
  have hmono : StrictMonoOn (deriv q) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hddq.continuous.continuousOn fun t ht ↦ ?_
    rw [interior_Ici, mem_Ioi] at ht; rw [hq_on.deriv_deriv_eq (mem_univ t), add_zero]
    have hqt : 0 < q t := hq.2.1 t
    exact add_pos (by positivity) (mul_pos ht hqt)
  by_contra hnot; push Not at hnot
  have h1 : 0 < deriv q (x + 1) :=
    hnot.trans_lt (hmono hx (show (0 : ℝ) ≤ x + 1 by linarith) (lt_add_one x))
  have haff : MonotoneOn (fun t : ℝ ↦ q t - deriv q (x + 1) * t) (Set.Ici (x + 1)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (x + 1))
      (hdq.continuous.sub (continuous_const.mul continuous_id)).continuousOn
      ((hdq.sub (differentiable_id.const_mul _)).differentiableOn) fun t ht ↦ ?_
    rw [interior_Ici, mem_Ioi] at ht
    have hd : HasDerivAt (fun s : ℝ ↦ q s - deriv q (x + 1) * s) (deriv q t - deriv q (x + 1)) t :=
      ((hdq t).hasDerivAt.sub ((hasDerivAt_id t).const_mul (deriv q (x + 1)))).congr_deriv
        (by ring)
    rw [hd.deriv, sub_nonneg]
    exact hmono.monotoneOn (by linarith : (0 : ℝ) ≤ x + 1) (by linarith : (0 : ℝ) ≤ t) ht.le
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp hq.2.2.1).2 1 zero_lt_one)
  let y : ℝ := max M (x + 1 + 1 / deriv q (x + 1))
  have hy1 : x + 1 ≤ y := le_trans (by linarith [div_pos zero_lt_one h1]) (le_max_right M _)
  have hge := haff (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy1) hy1
  have hbig : 1 ≤ deriv q (x + 1) * (y - (x + 1)) := by
    have hsub : 1 / deriv q (x + 1) ≤ y - (x + 1) := by
      linarith [le_max_right M (x + 1 + 1 / deriv q (x + 1))]
    simpa only [mul_one_div_cancel h1.ne'] using mul_le_mul_of_nonneg_left hsub h1.le
  have hqy_lt : q y < 1 := hM y (le_max_left _ _)
  have hqx1_pos : 0 < q (x + 1) := hq.2.1 (x + 1)
  linarith

/-- Arbitrary-rate exponential right-tail decay of any Hastings--McLeod solution `q`:
for every `c > 0` and every `x ≥ c ^ 2`, `q x ≤ exp (c ^ 3) * q (c ^ 2) * exp (-c * x)`. -/
theorem IsHastingsMcLeodSolution.le_exp_neg_mul {q : ℝ → ℝ} (hq : IsHastingsMcLeodSolution q)
    {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : c ^ 2 ≤ x) :
    q x ≤ Real.exp (c ^ 3) * q (c ^ 2) * Real.exp (-c * x) := by
  have hq_on := hq.1.on isOpen_univ
  have hdq : Differentiable ℝ q := fun t ↦ hq_on.differentiableAt (mem_univ t)
  have hddq : Differentiable ℝ (deriv q) := fun t ↦ hq_on.differentiableAt_deriv (mem_univ t)
  let f : ℝ → ℝ := fun t ↦ deriv q t + c * q t
  let g : ℝ → ℝ := fun t ↦ Real.exp (-c * t) * f t
  have hdg (t : ℝ) : HasDerivAt g (Real.exp (-c * t) * (deriv (deriv q) t - c ^ 2 * q t)) t := by
    have hf : HasDerivAt f (deriv (deriv q) t + c * deriv q t) t :=
      (hddq t).hasDerivAt.add ((hdq t).hasDerivAt.const_mul c)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-c * s)) (Real.exp (-c * t) * (-c)) t :=
      ((Real.hasDerivAt_exp (-c * t)).comp t ((hasDerivAt_id t).const_mul (-c))).congr_deriv
        (by ring)
    exact (hexp.mul hf).congr_deriv (by dsimp only [f]; ring)
  have hg_mono : MonotoneOn g (Set.Ici (c ^ 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (c ^ 2))
      (fun t _ ↦ (hdg t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hdg t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici, mem_Ioi] at ht; rw [(hdg t).deriv, hq_on.deriv_deriv_eq (mem_univ t)]
    have hqt : 0 < q t := hq.2.1 t
    have hpos : 0 ≤ (t - c ^ 2) * q t + 2 * q t ^ 3 :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr ht.le) hqt.le) (by positivity)
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have hf_nonpos : ∀ t : ℝ, c ^ 2 ≤ t → f t ≤ 0 := by
    intro t ht; by_contra hpos; push Not at hpos
    have hg0 : 0 < g t := mul_pos (Real.exp_pos _) hpos
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp hq.2.2.1).2 (g t / c) (div_pos hg0 hc))
    let y : ℝ := max t M
    have hty : t ≤ y := le_max_left t M
    have hgy : g t ≤ g y := hg_mono ht (ht.trans hty) hty
    have hy0 : 0 ≤ y := (sq_nonneg c).trans (ht.trans hty)
    have hfy : g t ≤ f y := by
      have hexp1 : 1 ≤ Real.exp (c * y) := Real.one_le_exp (mul_nonneg hc.le hy0)
      have hfy_eq : f y = Real.exp (c * y) * g y := by
        dsimp only [g]
        rw [← mul_assoc, ← Real.exp_add, show c * y + -c * y = 0 by ring, Real.exp_zero, one_mul]
      calc g t ≤ 1 * g y := by simpa using hgy
        _ ≤ Real.exp (c * y) * g y := mul_le_mul_of_nonneg_right hexp1 (hg0.le.trans hgy)
        _ = f y := hfy_eq.symm
    have hdy : deriv q y < 0 := hq.deriv_neg hy0
    have hcq : c * q y < g t := (lt_div_iff₀' hc).mp (hM y (le_max_right t M))
    dsimp only [f] at hfy; linarith
  let h : ℝ → ℝ := fun t ↦ Real.exp (c * t) * q t
  have hdh (t : ℝ) : HasDerivAt h (Real.exp (c * t) * f t) t := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (Real.exp (c * t) * c) t :=
      ((Real.hasDerivAt_exp (c * t)).comp t ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring)
    exact (hexp.mul (hdq t).hasDerivAt).congr_deriv (by dsimp only [f]; ring)
  have hh_anti : AntitoneOn h (Set.Ici (c ^ 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici (c ^ 2))
      (fun t _ ↦ (hdh t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hdh t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici, mem_Ioi] at ht; rw [(hdh t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hf_nonpos t ht.le)
  have hmul := mul_le_mul_of_nonneg_right
    (hh_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx) (Real.exp_pos (-c * x)).le
  dsimp only [h] at hmul
  have hcancel : Real.exp (c * x) * q x * Real.exp (-c * x) = q x := by
    rw [mul_right_comm, ← Real.exp_add, show c * x + -c * x = 0 by ring, Real.exp_zero, one_mul]
  rwa [hcancel, show c * c ^ 2 = c ^ 3 by ring] at hmul

private lemma integrableOn_Ioi_of_continuous_of_exp_bound {f : ℝ → ℝ} (hf : Continuous f)
    {C : ℝ} (hbound : ∀ x : ℝ, 1 ≤ x → ‖f x‖ ≤ C * Real.exp (-x)) (s : ℝ) :
    IntegrableOn f (Set.Ioi s) volume := by
  let M : ℝ := max s 1
  rw [(Set.Ioc_union_Ioi_eq_Ioi (le_max_left s 1)).symm]
  refine hf.integrableOn_Ioc.union ?_
  have hexp : IntegrableOn (fun x : ℝ ↦ C * Real.exp ((-1 : ℝ) * x)) (Set.Ioi M) volume :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) M).const_mul C
  refine hexp.mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simpa only [neg_one_mul] using hbound x ((le_max_right s 1).trans (mem_Ioi.mp hx).le)

/-- Every Hastings--McLeod solution `q` is integrable on `(s, ∞)` for every `s : ℝ`. -/
theorem IsHastingsMcLeodSolution.integrableOn {q : ℝ → ℝ} (hq : IsHastingsMcLeodSolution q)
    (s : ℝ) : IntegrableOn q (Set.Ioi s) volume := by
  refine integrableOn_Ioi_of_continuous_of_exp_bound hq.1.contDiff_top.continuous
    (C := Real.exp 1 * q 1) (fun x hx ↦ ?_) s
  rw [Real.norm_eq_abs, abs_of_pos (hq.2.1 x)]
  simpa using hq.le_exp_neg_mul zero_lt_one (by simpa using hx)

/-- The square `q ^ 2` of any Hastings--McLeod solution `q` is integrable on `(s, ∞)`. -/
theorem IsHastingsMcLeodSolution.integrableOn_sq {q : ℝ → ℝ} (hq : IsHastingsMcLeodSolution q)
    (s : ℝ) : IntegrableOn (fun x : ℝ ↦ q x ^ 2) (Set.Ioi s) volume := by
  let C : ℝ := Real.exp 1 * q 1
  refine integrableOn_Ioi_of_continuous_of_exp_bound (hq.1.contDiff_top.continuous.pow 2)
    (C := C ^ 2) (fun x hx ↦ ?_) s
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 : q x ≤ C * Real.exp (-x) := by
    simpa [C] using hq.le_exp_neg_mul zero_lt_one (by simpa using hx)
  have hexp_le : Real.exp (-x) ^ 2 ≤ Real.exp (-x) := by
    rw [sq, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  calc q x ^ 2 ≤ C ^ 2 * Real.exp (-x) ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (hq.2.1 x).le h1 2
    _ ≤ C ^ 2 * Real.exp (-x) := mul_le_mul_of_nonneg_left hexp_le (sq_nonneg C)

/-- The weighted square `x * q(x) ^ 2` of any Hastings--McLeod solution `q` is integrable on
`(s, ∞)`. -/
theorem IsHastingsMcLeodSolution.integrableOn_mul_sq {q : ℝ → ℝ} (hq : IsHastingsMcLeodSolution q)
    (s : ℝ) : IntegrableOn (fun x : ℝ ↦ x * q x ^ 2) (Set.Ioi s) volume := by
  let C : ℝ := Real.exp 1 * q 1
  refine integrableOn_Ioi_of_continuous_of_exp_bound
    (show Continuous fun x : ℝ ↦ x * q x ^ 2 from
      continuous_id.mul (hq.1.contDiff_top.continuous.pow 2))
    (C := C ^ 2) (fun x hx ↦ ?_) s
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (sq_nonneg _))]
  have h1 : q x ≤ C * Real.exp (-x) := by
    simpa [C] using hq.le_exp_neg_mul zero_lt_one (by simpa using hx)
  have hsq : q x ^ 2 ≤ C ^ 2 * Real.exp (-2 * x) := by
    have hpow := pow_le_pow_left₀ (hq.2.1 x).le h1 2
    rwa [mul_pow, sq (Real.exp (-x)), ← Real.exp_add, show -x + -x = -2 * x by ring] at hpow
  calc x * q x ^ 2 ≤ Real.exp x * (C ^ 2 * Real.exp (-2 * x)) :=
        mul_le_mul (by linarith [Real.add_one_le_exp x]) hsq (sq_nonneg _) (Real.exp_pos x).le
    _ = C ^ 2 * Real.exp (-x) := by
        rw [mul_left_comm, ← Real.exp_add, show x + -2 * x = -x by ring]

/-- The shifted Tracy--Widom integrand `(x - s) * q(x) ^ 2` is integrable on `(t, ∞)` for any
Hastings--McLeod solution `q` and all `s, t : ℝ`. -/
theorem IsHastingsMcLeodSolution.integrableOn_sub_mul_sq {q : ℝ → ℝ}
    (hq : IsHastingsMcLeodSolution q) (s t : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (x - s) * q x ^ 2) (Set.Ioi t) volume := by
  rw [show (fun x : ℝ ↦ (x - s) * q x ^ 2) = fun x ↦ x * q x ^ 2 - s * q x ^ 2 from
    funext fun x ↦ sub_mul x s (q x ^ 2)]
  exact (hq.integrableOn_mul_sq t).sub ((hq.integrableOn_sq t).const_mul s)

/-! ### standard Lean axioms Painlevé II Tracy--Widom functionals and CDF properties -/

/-- The GUE (`β = 2`) Tracy--Widom Painlevé II functional
`F₂[q](s) = exp (- ∫_{x > s} (x - s) q(x)² dx)`. -/
def tracyWidomGUEPainleve (q : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.exp (-∫ x in Set.Ioi s, (x - s) * q x ^ 2)

/-- Definitional expansion of `ProbabilityTheory.tracyWidomGUEPainleve`. -/
theorem tracyWidomGUEPainleve_def (q : ℝ → ℝ) (s : ℝ) :
    tracyWidomGUEPainleve q s = Real.exp (-∫ x in Set.Ioi s, (x - s) * q x ^ 2) := (rfl)

/-- The GOE (`β = 1`) Tracy--Widom Painlevé II functional
`F₁[q](s) = √(F₂[q](s)) * exp (-(1 / 2) ∫_{x > s} q(x) dx)`. -/
def tracyWidomGOEPainleve (q : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.sqrt (tracyWidomGUEPainleve q s) * Real.exp (-(1 / 2) * ∫ x in Set.Ioi s, q x)

/-- Definitional expansion of `ProbabilityTheory.tracyWidomGOEPainleve`. -/
theorem tracyWidomGOEPainleve_def (q : ℝ → ℝ) (s : ℝ) :
    tracyWidomGOEPainleve q s =
      Real.sqrt (tracyWidomGUEPainleve q s) * Real.exp (-(1 / 2) * ∫ x in Set.Ioi s, q x) := (rfl)

private lemma integral_Ioc_sq_pos {q : ℝ → ℝ} (hq : IsHastingsMcLeodSolution q) (a : ℝ) :
    0 < ∫ x in Set.Ioc a (a + 1), q x ^ 2 := by
  have hcont : Continuous q := hq.1.contDiff_top.continuous
  obtain ⟨x₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith : a ≤ a + 1)) hcont.continuousOn
  have hm_pos : 0 < q x₀ ^ 2 := sq_pos_of_pos (hq.2.1 x₀)
  have hvol : volume (Set.Ioc a (a + 1)) < ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hle : (∫ _ in Set.Ioc a (a + 1), q x₀ ^ 2) ≤ ∫ x in Set.Ioc a (a + 1), q x ^ 2 :=
    setIntegral_mono_on (integrableOn_const hvol.ne) (hcont.pow 2).integrableOn_Ioc
      measurableSet_Ioc fun x hx ↦
        pow_le_pow_left₀ (hq.2.1 x₀).le (hmin (Set.Ioc_subset_Icc_self hx)) 2
  have hc_val : (∫ _ in Set.Ioc a (a + 1), q x₀ ^ 2) = q x₀ ^ 2 := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, show a + 1 - a = 1 by ring,
      ENNReal.ofReal_one, ENNReal.toReal_one, smul_eq_mul, one_mul]
  linarith

private lemma integral_Ioi_sq_pos {q : ℝ → ℝ} (hq : IsHastingsMcLeodSolution q) (t : ℝ) :
    0 < ∫ x in Set.Ioi t, q x ^ 2 :=
  (integral_Ioc_sq_pos hq t).trans_le <|
    setIntegral_mono_set (hq.integrableOn_sq t) (Eventually.of_forall fun x ↦ sq_nonneg (q x))
      (Eventually.of_forall fun _ hx ↦ mem_Ioi.mpr hx.1)

private lemma continuous_setIntegral_Ioi {f : ℝ → ℝ} (hf : Continuous f)
    (hint : ∀ a : ℝ, IntegrableOn f (Set.Ioi a) volume) :
    Continuous fun s : ℝ ↦ ∫ x in Set.Ioi s, f x := by
  rw [continuous_iff_continuousAt]; intro s₀
  have hcont_prim : Continuous fun s : ℝ ↦
      (∫ x in Set.Ioi (s₀ - 1), f x) - ∫ x in (s₀ - 1)..s, f x :=
    continuous_const.sub
      (intervalIntegral.continuous_primitive (fun a b ↦ hf.intervalIntegrable a b) (s₀ - 1))
  refine hcont_prim.continuousAt.congr ?_
  filter_upwards [Ici_mem_nhds (by linarith : s₀ - 1 < s₀)] with s hs
  have hs' : s₀ - 1 ≤ s := mem_Ici.mp hs
  have hadd : (∫ x in Set.Ioi (s₀ - 1), f x) =
      (∫ x in Set.Ioc (s₀ - 1) s, f x) + ∫ x in Set.Ioi s, f x := by
    rw [(Set.Ioc_union_Ioi_eq_Ioi hs').symm,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hf.integrableOn_Ioc (hint s)]
  rw [intervalIntegral.integral_of_le hs', hadd, add_sub_cancel_left]

private lemma tendsto_setIntegral_Ioi_atTop {f : ℝ → ℝ} (hf : Continuous f)
    (hint : IntegrableOn f (Set.Ioi (0 : ℝ)) volume) :
    Filter.Tendsto (fun s : ℝ ↦ ∫ x in Set.Ioi s, f x) Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun s : ℝ ↦ ∫ x in (0 : ℝ)..s, f x)
      Filter.atTop (nhds (∫ x in Set.Ioi (0 : ℝ), f x)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hint tendsto_id
  have hsub : Filter.Tendsto (fun s : ℝ ↦ (∫ x in Set.Ioi (0 : ℝ), f x) - ∫ x in (0 : ℝ)..s, f x)
      Filter.atTop (nhds 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := ∫ x in Set.Ioi (0 : ℝ), f x)).sub hlim
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  have hadd : (∫ x in Set.Ioi (0 : ℝ), f x) =
      (∫ x in Set.Ioc (0 : ℝ) s, f x) + ∫ x in Set.Ioi s, f x := by
    rw [(Set.Ioc_union_Ioi_eq_Ioi hs).symm, setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi hf.integrableOn_Ioc (hint.mono_set (Set.Ioi_subset_Ioi hs))]
  rw [intervalIntegral.integral_of_le hs, hadd, add_sub_cancel_left]

/-- For every Hastings--McLeod solution `q` and every `s : ℝ`, `tracyWidomGUEPainleve q s ∈ (0, 1)`.
-/
theorem tracyWidomGUEPainleve_mem_Ioo {q : ℝ → ℝ} (hq : IsHastingsMcLeodSolution q) (s : ℝ) :
    tracyWidomGUEPainleve q s ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [Set.mem_Ioo, tracyWidomGUEPainleve_def]
  refine ⟨Real.exp_pos _, ?_⟩
  rw [Real.exp_lt_one_iff, neg_lt_zero]
  have hsub : Set.Ioc (s + 1) (s + 1 + 1) ⊆ Set.Ioi s := fun x hx ↦ mem_Ioi.mpr (by linarith [hx.1])
  have hle₁ : (∫ x in Set.Ioc (s + 1) (s + 1 + 1), q x ^ 2) ≤
      ∫ x in Set.Ioc (s + 1) (s + 1 + 1), (x - s) * q x ^ 2 :=
    setIntegral_mono_on ((hq.integrableOn_sq s).mono_set hsub)
      ((hq.integrableOn_sub_mul_sq s s).mono_set hsub) measurableSet_Ioc fun x hx ↦
      le_mul_of_one_le_left (sq_nonneg (q x)) (by linarith [hx.1])
  have hle₂ : (∫ x in Set.Ioc (s + 1) (s + 1 + 1), (x - s) * q x ^ 2) ≤
      ∫ x in Set.Ioi s, (x - s) * q x ^ 2 := by
    refine setIntegral_mono_set (hq.integrableOn_sub_mul_sq s s) ?_ (Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (sub_nonneg.mpr (mem_Ioi.mp hx).le) (sq_nonneg (q x))
  exact (integral_Ioc_sq_pos hq (s + 1)).trans_le (hle₁.trans hle₂)

private lemma tracyWidomGOEPainleve_le_sqrt_tracyWidomGUEPainleve {q : ℝ → ℝ}
    (hq : IsHastingsMcLeodSolution q) (s : ℝ) :
    tracyWidomGOEPainleve q s ≤ Real.sqrt (tracyWidomGUEPainleve q s) := by
  rw [tracyWidomGOEPainleve_def]
  have hnonneg : 0 ≤ ∫ x in Set.Ioi s, q x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ ↦ (hq.2.1 x).le
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))

/-- For every Hastings--McLeod solution `q` and every `s : ℝ`, `tracyWidomGOEPainleve q s ∈ (0, 1)`.
-/
theorem tracyWidomGOEPainleve_mem_Ioo {q : ℝ → ℝ} (hq : IsHastingsMcLeodSolution q) (s : ℝ) :
    tracyWidomGOEPainleve q s ∈ Set.Ioo (0 : ℝ) 1 := by
  have h2 := tracyWidomGUEPainleve_mem_Ioo hq s
  exact ⟨by rw [tracyWidomGOEPainleve_def]; exact mul_pos (Real.sqrt_pos.mpr h2.1) (Real.exp_pos _),
    (tracyWidomGOEPainleve_le_sqrt_tracyWidomGUEPainleve hq s).trans_lt
      ((Real.sqrt_lt' zero_lt_one).mpr (by simpa using h2.2))⟩

/-- For every Hastings--McLeod solution `q`, `tracyWidomGUEPainleve q` is strictly increasing. -/
theorem strictMono_tracyWidomGUEPainleve {q : ℝ → ℝ} (hq : IsHastingsMcLeodSolution q) :
    StrictMono (tracyWidomGUEPainleve q) := by
  intro s t hst
  rw [tracyWidomGUEPainleve_def, tracyWidomGUEPainleve_def, Real.exp_lt_exp, neg_lt_neg_iff]
  have hsplit : (∫ x in Set.Ioi s, (x - s) * q x ^ 2) =
      (∫ x in Set.Ioc s t, (x - s) * q x ^ 2) + ∫ x in Set.Ioi t, (x - s) * q x ^ 2 := by
    rw [(Set.Ioc_union_Ioi_eq_Ioi hst.le).symm, setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi ((hq.integrableOn_sub_mul_sq s s).mono_set Set.Ioc_subset_Ioi_self)
      (hq.integrableOn_sub_mul_sq s t)]
  have hIoc_nonneg : 0 ≤ ∫ x in Set.Ioc s t, (x - s) * q x ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun x hx ↦
      mul_nonneg (sub_nonneg.mpr hx.1.le) (sq_nonneg _)
  have hdiff : (∫ x in Set.Ioi t, (x - s) * q x ^ 2) - (∫ x in Set.Ioi t, (x - t) * q x ^ 2) =
      (t - s) * ∫ x in Set.Ioi t, q x ^ 2 := by
    rw [← integral_sub (hq.integrableOn_sub_mul_sq s t) (hq.integrableOn_sub_mul_sq t t),
      ← integral_const_mul]
    congr 1; ext x; ring
  have hpos : 0 < (t - s) * ∫ x in Set.Ioi t, q x ^ 2 :=
    mul_pos (sub_pos.mpr hst) (integral_Ioi_sq_pos hq t)
  linarith

/-- For every Hastings--McLeod solution `q`, `tracyWidomGOEPainleve q` is strictly increasing. -/
theorem strictMono_tracyWidomGOEPainleve {q : ℝ → ℝ} (hq : IsHastingsMcLeodSolution q) :
    StrictMono (tracyWidomGOEPainleve q) := by
  intro s t hst
  rw [tracyWidomGOEPainleve_def, tracyWidomGOEPainleve_def]
  have hsqrt : Real.sqrt (tracyWidomGUEPainleve q s) < Real.sqrt (tracyWidomGUEPainleve q t) :=
    Real.sqrt_lt_sqrt (tracyWidomGUEPainleve_mem_Ioo hq s).1.le
      (strictMono_tracyWidomGUEPainleve hq hst)
  have hint_le : (∫ x in Set.Ioi t, q x) ≤ ∫ x in Set.Ioi s, q x :=
    setIntegral_mono_set (hq.integrableOn s) (Eventually.of_forall fun x ↦ (hq.2.1 x).le)
      (Eventually.of_forall (Set.Ioi_subset_Ioi hst.le))
  have hexp_le : Real.exp (-(1 / 2) * ∫ x in Set.Ioi s, q x) ≤
      Real.exp (-(1 / 2) * ∫ x in Set.Ioi t, q x) := Real.exp_le_exp.mpr (by linarith)
  calc Real.sqrt (tracyWidomGUEPainleve q s) * Real.exp (-(1 / 2) * ∫ x in Set.Ioi s, q x)
    _ < Real.sqrt (tracyWidomGUEPainleve q t) * Real.exp (-(1 / 2) * ∫ x in Set.Ioi s, q x) :=
        mul_lt_mul_of_pos_right hsqrt (Real.exp_pos _)
    _ ≤ Real.sqrt (tracyWidomGUEPainleve q t) * Real.exp (-(1 / 2) * ∫ x in Set.Ioi t, q x) :=
        mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg _)

/-- For every Hastings--McLeod solution `q`, `tracyWidomGUEPainleve q` is continuous on `ℝ`. -/
theorem continuous_tracyWidomGUEPainleve {q : ℝ → ℝ} (hq : IsHastingsMcLeodSolution q) :
    Continuous (tracyWidomGUEPainleve q) := by
  have heq (s : ℝ) : (∫ x in Set.Ioi s, (x - s) * q x ^ 2) =
      (∫ x in Set.Ioi s, x * q x ^ 2) - s * ∫ x in Set.Ioi s, q x ^ 2 := by
    rw [show (fun x : ℝ ↦ (x - s) * q x ^ 2) = fun x ↦ x * q x ^ 2 - s * q x ^ 2 from
        funext fun x ↦ sub_mul x s (q x ^ 2),
      integral_sub (hq.integrableOn_mul_sq s) ((hq.integrableOn_sq s).const_mul s),
      integral_const_mul]
  have h1 : Continuous fun s : ℝ ↦ ∫ x in Set.Ioi s, x * q x ^ 2 :=
    continuous_setIntegral_Ioi
      (show Continuous fun x : ℝ ↦ x * q x ^ 2 from
        continuous_id.mul (hq.1.contDiff_top.continuous.pow 2))
      hq.integrableOn_mul_sq
  have h2 : Continuous fun s : ℝ ↦ ∫ x in Set.Ioi s, q x ^ 2 :=
    continuous_setIntegral_Ioi
      (show Continuous fun x : ℝ ↦ q x ^ 2 from hq.1.contDiff_top.continuous.pow 2)
      hq.integrableOn_sq
  rw [show tracyWidomGUEPainleve q = fun s : ℝ ↦
      Real.exp (-((∫ x in Set.Ioi s, x * q x ^ 2) - s * ∫ x in Set.Ioi s, q x ^ 2)) from
    funext fun s ↦ by rw [tracyWidomGUEPainleve_def, heq s]]
  exact Real.continuous_exp.comp (h1.sub (continuous_id.mul h2)).neg

/-- For every Hastings--McLeod solution `q`, `tracyWidomGOEPainleve q` is continuous on `ℝ`. -/
theorem continuous_tracyWidomGOEPainleve {q : ℝ → ℝ} (hq : IsHastingsMcLeodSolution q) :
    Continuous (tracyWidomGOEPainleve q) := by
  rw [funext (tracyWidomGOEPainleve_def q)]
  have hq_cont := continuous_setIntegral_Ioi hq.1.contDiff_top.continuous hq.integrableOn
  exact (Real.continuous_sqrt.comp (continuous_tracyWidomGUEPainleve hq)).mul
    (Real.continuous_exp.comp (continuous_const.mul hq_cont))

/-- Right-tail limit `F₂[q](s) → 1` as `s → +∞` for every Hastings--McLeod solution `q`. -/
theorem tendsto_tracyWidomGUEPainleve_atTop {q : ℝ → ℝ} (hq : IsHastingsMcLeodSolution q) :
    Filter.Tendsto (tracyWidomGUEPainleve q) Filter.atTop (nhds 1) := by
  have hdom : Filter.Tendsto (fun s : ℝ ↦ ∫ x in Set.Ioi s, x * q x ^ 2) Filter.atTop (nhds 0) :=
    tendsto_setIntegral_Ioi_atTop
      (show Continuous fun x : ℝ ↦ x * q x ^ 2 from
        continuous_id.mul (hq.1.contDiff_top.continuous.pow 2))
      (hq.integrableOn_mul_sq 0)
  have hint : Filter.Tendsto (fun s : ℝ ↦ ∫ x in Set.Ioi s, (x - s) * q x ^ 2)
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Eventually.of_forall fun s ↦ setIntegral_nonneg measurableSet_Ioi fun x hx ↦
        mul_nonneg (sub_nonneg.mpr (mem_Ioi.mp hx).le) (sq_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    exact setIntegral_mono_on (hq.integrableOn_sub_mul_sq s s) (hq.integrableOn_mul_sq s)
      measurableSet_Ioi fun x _ ↦ mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hneg : Filter.Tendsto (fun s : ℝ ↦ -∫ x in Set.Ioi s, (x - s) * q x ^ 2)
      Filter.atTop (nhds 0) := by simpa only [neg_zero] using hint.neg
  rw [funext (tracyWidomGUEPainleve_def q)]
  simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hneg

/-- Left-tail limit `F₂[q](s) → 0` as `s → -∞` for every Hastings--McLeod solution `q`. -/
theorem tendsto_tracyWidomGUEPainleve_atBot {q : ℝ → ℝ} (hq : IsHastingsMcLeodSolution q) :
    Filter.Tendsto (tracyWidomGUEPainleve q) Filter.atBot (nhds 0) := by
  let c : ℝ := ∫ x in Set.Ioc (0 : ℝ) 1, q x ^ 2
  have hc_pos : 0 < c := by simpa [c] using integral_Ioc_sq_pos hq 0
  have hint_top : Filter.Tendsto (fun s : ℝ ↦ ∫ x in Set.Ioi s, (x - s) * q x ^ 2)
      Filter.atBot Filter.atTop := by
    refine tendsto_atTop_mono' Filter.atBot ?_ (tendsto_neg_atBot_atTop.atTop_mul_const hc_pos)
    filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
    have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi s := fun x hx ↦ lt_of_le_of_lt hs hx.1
    calc (-s) * c
      _ = ∫ x in Set.Ioc (0 : ℝ) 1, (-s) * q x ^ 2 := (integral_const_mul (-s) _).symm
      _ ≤ ∫ x in Set.Ioc (0 : ℝ) 1, (x - s) * q x ^ 2 :=
          setIntegral_mono_on (((hq.integrableOn_sq s).mono_set hsub).const_mul (-s))
            ((hq.integrableOn_sub_mul_sq s s).mono_set hsub) measurableSet_Ioc fun x hx ↦
            mul_le_mul_of_nonneg_right (by linarith [hx.1]) (sq_nonneg _)
      _ ≤ ∫ x in Set.Ioi s, (x - s) * q x ^ 2 := by
          refine setIntegral_mono_set (hq.integrableOn_sub_mul_sq s s) ?_
            (Eventually.of_forall hsub)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact mul_nonneg (sub_nonneg.mpr (mem_Ioi.mp hx).le) (sq_nonneg _)
  rw [funext (tracyWidomGUEPainleve_def q)]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hint_top)

/-- Right-tail limit `F₁[q](s) → 1` as `s → +∞` for every Hastings--McLeod solution `q`. -/
theorem tendsto_tracyWidomGOEPainleve_atTop {q : ℝ → ℝ} (hq : IsHastingsMcLeodSolution q) :
    Filter.Tendsto (tracyWidomGOEPainleve q) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun s ↦ Real.sqrt (tracyWidomGUEPainleve q s)) Filter.atTop (nhds 1) :=
    by simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp (tendsto_tracyWidomGUEPainleve_atTop hq)
  have hq0' : Filter.Tendsto (fun s ↦ -(1 / 2 : ℝ) * ∫ x in Set.Ioi s, q x) Filter.atTop (nhds 0) :=
    by simpa only [mul_zero] using
      (tendsto_setIntegral_Ioi_atTop hq.1.contDiff_top.continuous (hq.integrableOn 0)).const_mul
        (-(1 / 2 : ℝ))
  have h2 : Filter.Tendsto (fun s ↦ Real.exp (-(1 / 2) * ∫ x in Set.Ioi s, q x))
      Filter.atTop (nhds 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hq0'
  rw [funext (tracyWidomGOEPainleve_def q)]
  simpa only [mul_one] using h1.mul h2

/-- Left-tail limit `F₁[q](s) → 0` as `s → -∞` for every Hastings--McLeod solution `q`. -/
theorem tendsto_tracyWidomGOEPainleve_atBot {q : ℝ → ℝ} (hq : IsHastingsMcLeodSolution q) :
    Filter.Tendsto (tracyWidomGOEPainleve q) Filter.atBot (nhds 0) := by
  have hsqrt : Filter.Tendsto (fun s ↦ Real.sqrt (tracyWidomGUEPainleve q s))
      Filter.atBot (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp (tendsto_tracyWidomGUEPainleve_atBot hq)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt
    (Eventually.of_forall fun s ↦ (tracyWidomGOEPainleve_mem_Ioo hq s).1.le)
    (Eventually.of_forall fun s ↦ tracyWidomGOEPainleve_le_sqrt_tracyWidomGUEPainleve hq s)

/-! ### Tracy--Widom Painlevé II representation and CDF properties -/

/-- **Tracy--Widom Painlevé II representation and Hastings--McLeod existence**
(Hastings--McLeod 1980; Tracy--Widom 1994, 1996; Ferrari--Spohn 2005): there exists a
Hastings--McLeod solution `q` to Painlevé II representing both the Airy Fredholm GUE CDF `F₂`
and the Ferrari--Spohn Hankel Airy GOE CDF `F₁`. -/
theorem tracy_widom_painleve_representation :
    ∃ q : ℝ → ℝ, IsHastingsMcLeodSolution q ∧
      (∀ s : ℝ, tracyWidomGUECdf s = tracyWidomGUEPainleve q s) ∧
      (∀ s : ℝ, tracyWidomGOECdf s = tracyWidomGOEPainleve q s) := by
  refine ⟨airyq 1, ⟨ODE.isPainleveII_iff.mpr ⟨contDiff_airyq_one, fun x ↦ ?_⟩, airyq_one_pos,
    tendsto_airyq_atTop zero_le_one, tendsto_airyq_one_div_re_airyAi_atTop⟩,
    fun s ↦ ?_, fun s ↦ ?_⟩
  · rw [deriv_deriv_airyq_eq zero_le_one (by rw [abs_one, one_mul]; exact airyOpNorm_lt_one x)]
    ring
  · rw [tracyWidomGUECdf_eq_exp_integral, tracyWidomGUEPainleve_def]
  · rw [tracyWidomGOECdf_eq_sqrt_mul_exp, tracyWidomGOEPainleve_def, tracyWidomGUEPainleve_def]

/-- `tracyWidomGUECdf s ∈ (0, 1)` for every `s : ℝ`. -/
theorem tracyWidomGUECdf_mem_Ioo (s : ℝ) : tracyWidomGUECdf s ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨q, hq, h2, _⟩ := tracy_widom_painleve_representation
  rw [h2 s]; exact tracyWidomGUEPainleve_mem_Ioo hq s

/-- `tracyWidomGOECdf s ∈ (0, 1)` for every `s : ℝ`. -/
theorem tracyWidomGOECdf_mem_Ioo (s : ℝ) : tracyWidomGOECdf s ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨q, hq, _, h1⟩ := tracy_widom_painleve_representation
  rw [h1 s]; exact tracyWidomGOEPainleve_mem_Ioo hq s

/-- `0 < tracyWidomGUECdf s` for every `s : ℝ`. -/
theorem tracyWidomGUECdf_pos (s : ℝ) : 0 < tracyWidomGUECdf s := (tracyWidomGUECdf_mem_Ioo s).1

/-- `tracyWidomGUECdf s < 1` for every `s : ℝ`. -/
theorem tracyWidomGUECdf_lt_one (s : ℝ) : tracyWidomGUECdf s < 1 := (tracyWidomGUECdf_mem_Ioo s).2

/-- `0 < tracyWidomGOECdf s` for every `s : ℝ`. -/
theorem tracyWidomGOECdf_pos (s : ℝ) : 0 < tracyWidomGOECdf s := (tracyWidomGOECdf_mem_Ioo s).1

/-- `tracyWidomGOECdf s < 1` for every `s : ℝ`. -/
theorem tracyWidomGOECdf_lt_one (s : ℝ) : tracyWidomGOECdf s < 1 := (tracyWidomGOECdf_mem_Ioo s).2

/-- `tracyWidomGUECdf` is strictly increasing on `ℝ`. -/
theorem strictMono_tracyWidomGUECdf : StrictMono tracyWidomGUECdf := by
  obtain ⟨q, hq, h2, _⟩ := tracy_widom_painleve_representation
  rw [funext h2]; exact strictMono_tracyWidomGUEPainleve hq

/-- `tracyWidomGOECdf` is strictly increasing on `ℝ`. -/
theorem strictMono_tracyWidomGOECdf : StrictMono tracyWidomGOECdf := by
  obtain ⟨q, hq, _, h1⟩ := tracy_widom_painleve_representation
  rw [funext h1]; exact strictMono_tracyWidomGOEPainleve hq

/-- `tracyWidomGUECdf` is continuous on `ℝ`. -/
theorem continuous_tracyWidomGUECdf : Continuous tracyWidomGUECdf := by
  obtain ⟨q, hq, h2, _⟩ := tracy_widom_painleve_representation
  rw [funext h2]; exact continuous_tracyWidomGUEPainleve hq

/-- `tracyWidomGOECdf` is continuous on `ℝ`. -/
theorem continuous_tracyWidomGOECdf : Continuous tracyWidomGOECdf := by
  obtain ⟨q, hq, _, h1⟩ := tracy_widom_painleve_representation
  rw [funext h1]; exact continuous_tracyWidomGOEPainleve hq

/-- Right-tail CDF limit `tracyWidomGUECdf s → 1` as `s → +∞`. -/
theorem tendsto_tracyWidomGUECdf_atTop :
    Filter.Tendsto tracyWidomGUECdf Filter.atTop (nhds 1) := by
  obtain ⟨q, hq, h2, _⟩ := tracy_widom_painleve_representation
  rw [funext h2]; exact tendsto_tracyWidomGUEPainleve_atTop hq

/-- Left-tail CDF limit `tracyWidomGUECdf s → 0` as `s → -∞`. -/
theorem tendsto_tracyWidomGUECdf_atBot :
    Filter.Tendsto tracyWidomGUECdf Filter.atBot (nhds 0) := by
  obtain ⟨q, hq, h2, _⟩ := tracy_widom_painleve_representation
  rw [funext h2]; exact tendsto_tracyWidomGUEPainleve_atBot hq

/-- Right-tail CDF limit `tracyWidomGOECdf s → 1` as `s → +∞`. -/
theorem tendsto_tracyWidomGOECdf_atTop :
    Filter.Tendsto tracyWidomGOECdf Filter.atTop (nhds 1) := by
  obtain ⟨q, hq, _, h1⟩ := tracy_widom_painleve_representation
  rw [funext h1]; exact tendsto_tracyWidomGOEPainleve_atTop hq

/-- Left-tail CDF limit `tracyWidomGOECdf s → 0` as `s → -∞`. -/
theorem tendsto_tracyWidomGOECdf_atBot :
    Filter.Tendsto tracyWidomGOECdf Filter.atBot (nhds 0) := by
  obtain ⟨q, hq, _, h1⟩ := tracy_widom_painleve_representation
  rw [funext h1]; exact tendsto_tracyWidomGOEPainleve_atBot hq

/-! ### Base-case (under standard Lean axioms) witnesses and sharpness counterexamples -/

/-- **Base case 1**: the identically zero function solves the homogeneous Painlevé II equation. -/
theorem isPainleveII_zero : IsPainleveII 0 := ODE.isPainleveII_zero

/-- At `q ≡ 0`, the GUE Painlevé II functional is identically `1`. -/
@[simp, grind =]
theorem tracyWidomGUEPainleve_zero (s : ℝ) : tracyWidomGUEPainleve 0 s = 1 := by
  simp [tracyWidomGUEPainleve_def]

/-- At `q ≡ 0`, the GOE Painlevé II functional is identically `1`. -/
@[simp, grind =]
theorem tracyWidomGOEPainleve_zero (s : ℝ) : tracyWidomGOEPainleve 0 s = 1 := by
  simp [tracyWidomGOEPainleve_def]

/-- **Base case 2**: both Airy Fredholm determinant expansions have leading `k = 0` term `1`. -/
theorem tracyWidom_fredholm_leading_terms (s : ℝ) :
    airyFredholmTerm 0 s = 1 ∧ airyHankelFredholmTerm 0 s = 1 :=
  ⟨airyFredholmTerm_zero s, airyHankelFredholmTerm_zero s⟩

/-- **Odd reflection symmetry of Painlevé II**: if `q` solves Painlevé II, then so does `-q`. -/
theorem IsPainleveII.neg {q : ℝ → ℝ} (hq : IsPainleveII q) : IsPainleveII (-q) := by
  simpa only [neg_zero] using ODE.IsPainleveII.neg hq

/-- **Sharpness counterexample 1**: although `q ≡ 0` solves Painlevé II, it fails the positivity
condition of `IsHastingsMcLeodSolution`. -/
theorem not_isHastingsMcLeodSolution_zero : ¬ IsHastingsMcLeodSolution 0 :=
  fun h ↦ lt_irrefl (0 : ℝ) (h.2.1 0)

/-- Dropping the Hastings--McLeod condition destroys the left-tail CDF limit: for `q ≡ 0`,
`tracyWidomGUEPainleve 0` stays identically `1` and does not tend to `0` at `-∞`. -/
theorem not_tendsto_tracyWidomGUEPainleve_zero_atBot :
    ¬ Filter.Tendsto (tracyWidomGUEPainleve 0) Filter.atBot (nhds 0) := by
  intro h
  have h1 : Filter.Tendsto (tracyWidomGUEPainleve 0) Filter.atBot (nhds 1) := by
    simpa only [funext tracyWidomGUEPainleve_zero] using tendsto_const_nhds (x := (1 : ℝ))
  exact one_ne_zero (tendsto_nhds_unique h1 h)

/-- **Sharpness counterexample 2**: the globally positive constant function `q ≡ 1` fails
Painlevé II (the ODE fails at `x = 0`, giving `0 = 2`). -/
theorem not_isPainleveII_const_one : ¬ IsPainleveII (fun _ : ℝ ↦ (1 : ℝ)) :=
  ODE.not_isPainleveII_const_one

/-! ### standard Lean axioms Marchenko--Pastur edge scale and Gavish--Donoho shrinkage
continuity -/

/-- Soft-edge Marchenko--Pastur fluctuation scale
`σ_MP(γ) = γ ^ (-1 / 6) * (1 + √γ) ^ (4 / 3)`. -/
def marchenkoPasturEdgeScale (γ : ℝ) : ℝ :=
  γ ^ (-(1 : ℝ) / 6) * (1 + Real.sqrt γ) ^ ((4 : ℝ) / 3)

/-- Definitional expansion of `ProbabilityTheory.marchenkoPasturEdgeScale`. -/
theorem marchenkoPasturEdgeScale_def (γ : ℝ) :
    marchenkoPasturEdgeScale γ = γ ^ (-(1 : ℝ) / 6) * (1 + Real.sqrt γ) ^ ((4 : ℝ) / 3) := (rfl)

/-- At `γ = 0`, `marchenkoPasturEdgeScale 0 = 0` under Mathlib's totalized `0 ^ (-1/6) = 0`. -/
@[simp, grind =]
theorem marchenkoPasturEdgeScale_zero : marchenkoPasturEdgeScale 0 = 0 := by
  rw [marchenkoPasturEdgeScale_def, Real.zero_rpow (by norm_num), zero_mul]

/-- For every `0 < γ`, `marchenkoPasturEdgeScale γ` is strictly positive. -/
theorem marchenkoPasturEdgeScale_pos {γ : ℝ} (hγ : 0 < γ) : 0 < marchenkoPasturEdgeScale γ := by
  rw [marchenkoPasturEdgeScale_def]
  exact mul_pos (Real.rpow_pos_of_pos hγ _)
    (Real.rpow_pos_of_pos (by linarith [Real.sqrt_pos.mpr hγ]) _)

/-- `marchenkoPasturEdgeScale` is continuous on `(0, ∞)`. -/
theorem continuousOn_marchenkoPasturEdgeScale :
    ContinuousOn marchenkoPasturEdgeScale (Set.Ioi 0) := by
  rw [funext marchenkoPasturEdgeScale_def]
  refine (continuousOn_id.rpow_const fun γ hγ ↦ Or.inl (mem_Ioi.mp hγ).ne').mul ?_
  refine (show ContinuousOn (fun γ : ℝ ↦ 1 + Real.sqrt γ) (Set.Ioi 0) from
    continuousOn_const.add Real.continuous_sqrt.continuousOn).rpow_const fun γ hγ ↦ ?_
  exact Or.inl (by linarith [Real.sqrt_pos.mpr (mem_Ioi.mp hγ)])

/-- Finite-sample oracle Gavish--Donoho Frobenius-optimal eigenvalue shrinker `1 + θ * alignSq`
for a unit-bulk rank-one spiked covariance matrix `I + θ v v*` with squared eigenvector alignment
`alignSq`. -/
def gavishDonohoOracleShrinker (θ alignSq : ℝ) : ℝ := 1 + θ * alignSq

/-- Definitional expansion of `ProbabilityTheory.gavishDonohoOracleShrinker`. -/
theorem gavishDonohoOracleShrinker_def (θ alignSq : ℝ) :
    gavishDonohoOracleShrinker θ alignSq = 1 + θ * alignSq := (rfl)

/-- At zero spike `θ = 0`, `gavishDonohoOracleShrinker 0 alignSq = 1`. -/
@[simp, grind =]
theorem gavishDonohoOracleShrinker_zero_left (alignSq : ℝ) :
    gavishDonohoOracleShrinker 0 alignSq = 1 := by simp [gavishDonohoOracleShrinker_def]

/-- At zero alignment `alignSq = 0`, `gavishDonohoOracleShrinker θ 0 = 1`. -/
@[simp, grind =]
theorem gavishDonohoOracleShrinker_zero_right (θ : ℝ) :
    gavishDonohoOracleShrinker θ 0 = 1 := by simp [gavishDonohoOracleShrinker_def]

/-- Global Frobenius optimality of `gavishDonohoOracleShrinker` for unit-bulk rank-one spiked
covariance estimation `I + (η - 1) u u*` against `I + θ v v*`. -/
theorem isMinOn_frobenius_norm_sq_gavishDonohoOracleShrinker {𝕜 p : Type*} [RCLike 𝕜] [Fintype p]
    {u v : p → 𝕜} (hu : ∑ i, ‖u i‖ ^ 2 = 1) (hv : ∑ i, ‖v i‖ ^ 2 = 1) (θ : ℝ) :
    IsMinOn (fun η : ℝ ↦
        ‖Matrix.spikedCovariance 1 (η - 1) u - Matrix.spikedCovariance 1 θ v‖ ^ 2)
      Set.univ (gavishDonohoOracleShrinker θ (‖star v ⬝ᵥ u‖ ^ 2)) := by
  rw [isMinOn_univ_iff]; intro η
  simpa [gavishDonohoOracleShrinker_def] using
    (isMinOn_univ_iff.mp (Matrix.isMinOn_frobenius_norm_sq_spikedCovariance_sub hu hv θ)) (η - 1)

/-- Asymptotic Gavish--Donoho Frobenius-optimal eigenvalue shrinker `1 + θ * bbpAlignmentSq γ θ`
for a unit-bulk rank-one spiked covariance model `I + θ v v*` at aspect ratio `γ`. -/
def gavishDonohoAsymptoticShrinker (γ θ : ℝ) : ℝ := 1 + θ * bbpAlignmentSq γ θ

/-- Definitional expansion of `ProbabilityTheory.gavishDonohoAsymptoticShrinker`. -/
theorem gavishDonohoAsymptoticShrinker_def (γ θ : ℝ) :
    gavishDonohoAsymptoticShrinker γ θ = 1 + θ * bbpAlignmentSq γ θ := (rfl)

/-- In the subcritical/critical regime `θ ≤ √γ`, `gavishDonohoAsymptoticShrinker γ θ = 1`. -/
theorem gavishDonohoAsymptoticShrinker_of_le {γ θ : ℝ} (hθ : θ ≤ Real.sqrt γ) :
    gavishDonohoAsymptoticShrinker γ θ = 1 := by
  rw [gavishDonohoAsymptoticShrinker_def, bbpAlignmentSq_of_le hθ, mul_zero, add_zero]

/-- In the supercritical regime `√γ < θ`, `gavishDonohoAsymptoticShrinker γ θ` simplifies to
`1 + (θ ^ 2 - γ) / (θ + γ)`. -/
theorem gavishDonohoAsymptoticShrinker_of_gt {γ θ : ℝ} (hθ : Real.sqrt γ < θ) :
    gavishDonohoAsymptoticShrinker γ θ = 1 + (θ ^ 2 - γ) / (θ + γ) := by
  have hθ_ne : θ ≠ 0 := ((Real.sqrt_nonneg γ).trans_lt hθ).ne'
  rw [gavishDonohoAsymptoticShrinker_def, bbpAlignmentSq_of_gt hθ, ← mul_div_assoc,
    mul_div_mul_left _ _ hθ_ne]

/-- At the critical BBP threshold `θ = √γ`, `gavishDonohoAsymptoticShrinker γ (√γ) = 1`. -/
@[simp, grind =]
theorem gavishDonohoAsymptoticShrinker_sqrt (γ : ℝ) :
    gavishDonohoAsymptoticShrinker γ (Real.sqrt γ) = 1 :=
  gavishDonohoAsymptoticShrinker_of_le le_rfl

/-- In the supercritical regime `0 ≤ γ`, `√γ < θ`, `bbpFrobeniusShrinker γ (bbpOutlier γ θ)`
agrees identically with `gavishDonohoAsymptoticShrinker γ θ`. -/
theorem bbpFrobeniusShrinker_bbpOutlier_eq_gavishDonohoAsymptoticShrinker {γ θ : ℝ} (hγ : 0 ≤ γ)
    (hθ : Real.sqrt γ < θ) :
    bbpFrobeniusShrinker γ (bbpOutlier γ θ) = gavishDonohoAsymptoticShrinker γ θ :=
  bbpFrobeniusShrinker_bbpOutlier hγ hθ

private def clampedInverseSpike (p : ℝ × ℝ) : ℝ :=
  max (Real.sqrt p.1)
    ((p.2 - 1 - p.1 +
      Real.sqrt ((p.2 - marchenkoPasturLowerEdge p.1) * (p.2 - marchenkoPasturUpperEdge p.1))) / 2)

private lemma continuous_clampedInverseSpike : Continuous clampedInverseSpike := by
  have hlo : Continuous fun p : ℝ × ℝ ↦ marchenkoPasturLowerEdge p.1 := by
    simp_rw [marchenkoPasturLowerEdge_def]; fun_prop
  have hhi : Continuous fun p : ℝ × ℝ ↦ marchenkoPasturUpperEdge p.1 := by
    simp_rw [marchenkoPasturUpperEdge_def]; fun_prop
  change Continuous fun p : ℝ × ℝ ↦
    max (Real.sqrt p.1)
      ((p.2 - 1 - p.1 +
        Real.sqrt ((p.2 - marchenkoPasturLowerEdge p.1) * (p.2 - marchenkoPasturUpperEdge p.1))) /
        2)
  exact (Real.continuous_sqrt.comp continuous_fst).max
    (((continuous_snd.sub continuous_const |>.sub continuous_fst).add
      (Real.continuous_sqrt.comp ((continuous_snd.sub hlo).mul (continuous_snd.sub hhi)))).div_const
      2)

private lemma clampedInverseSpike_upperEdge {γ : ℝ} (hγ : 0 ≤ γ) :
    clampedInverseSpike (γ, marchenkoPasturUpperEdge γ) = Real.sqrt γ := by
  simp only [clampedInverseSpike, sub_self, mul_zero, Real.sqrt_zero, add_zero,
    marchenkoPasturUpperEdge_eq_of_nonneg hγ]
  rw [show (1 + 2 * Real.sqrt γ + γ - 1 - γ) / 2 = Real.sqrt γ by ring, max_self]

private lemma bbpFrobeniusShrinker_eq_one_or_clamped {g x : ℝ} (hg : 0 < g) :
    bbpFrobeniusShrinker g x = 1 ∨
      bbpFrobeniusShrinker g x =
        1 + (clampedInverseSpike (g, x) ^ 2 - g) / (clampedInverseSpike (g, x) + g) := by
  by_cases hgt : marchenkoPasturUpperEdge g < x
  · refine Or.inr ?_
    have hcl : clampedInverseSpike (g, x) = bbpInverseSpike g x := by
      dsimp only [clampedInverseSpike]
      rw [← bbpInverseSpike_of_gt hgt, max_eq_right (sqrt_lt_bbpInverseSpike hg.le hgt).le]
    rw [bbpFrobeniusShrinker_of_gt hgt, hcl]
  · exact Or.inl (bbpFrobeniusShrinker_of_le (le_of_not_gt hgt))

/-- **Joint continuity of the data-driven Gavish--Donoho Frobenius shrinker**: for every positive
aspect ratio `γ > 0` and every `ℓ : ℝ` (including across the Marchenko--Pastur edge
`ℓ = (1 + √γ)²`), `Function.uncurry bbpFrobeniusShrinker` is jointly continuous at `(γ, ℓ)`. -/
theorem continuousAt_bbpFrobeniusShrinker_uncurry {γ : ℝ} (hγ : 0 < γ) (ℓ : ℝ) :
    ContinuousAt (Function.uncurry bbpFrobeniusShrinker) (γ, ℓ) := by
  let G : ℝ × ℝ → ℝ := fun p ↦
    1 + (clampedInverseSpike p ^ 2 - p.1) / (clampedInverseSpike p + p.1)
  have hden_ne : clampedInverseSpike (γ, ℓ) + γ ≠ 0 := by
    have hle : Real.sqrt γ ≤ clampedInverseSpike (γ, ℓ) := le_max_left _ _
    linarith [Real.sqrt_pos.mpr hγ]
  have hG : ContinuousAt G (γ, ℓ) :=
    continuousAt_const.add
      (((continuous_clampedInverseSpike.continuousAt.pow 2).sub continuousAt_fst).div
        (continuous_clampedInverseSpike.continuousAt.add continuousAt_fst) hden_ne)
  have hcont_edge : Continuous fun p : ℝ × ℝ ↦ marchenkoPasturUpperEdge p.1 := by
    simp_rw [marchenkoPasturUpperEdge_def]; fun_prop
  rcases lt_trichotomy ℓ (marchenkoPasturUpperEdge γ) with hlt | rfl | hgt
  · have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (γ, ℓ), p.2 < marchenkoPasturUpperEdge p.1 :=
      continuous_snd.continuousAt.eventually_lt hcont_edge.continuousAt hlt
    refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [hev] with ⟨g, x⟩ hp; exact (bbpFrobeniusShrinker_of_le hp.le).symm
  · rw [Metric.continuousAt_iff]; intro ε hε
    have hG0 : G (γ, marchenkoPasturUpperEdge γ) = 1 := by
      dsimp only [G]
      rw [clampedInverseSpike_upperEdge hγ.le, Real.sq_sqrt hγ.le, sub_self, zero_div, add_zero]
    obtain ⟨δ₁, hδ₁, hballG⟩ := Metric.continuousAt_iff.mp hG ε hε
    refine ⟨min δ₁ γ, lt_min hδ₁ hγ, fun ⟨g, x⟩ hp ↦ ?_⟩
    have hd : |g - γ| < γ := by
      have hd1 : dist g γ ≤ dist (g, x) (γ, marchenkoPasturUpperEdge γ) := by
        rw [Prod.dist_eq]; exact le_max_left _ _
      rw [← Real.dist_eq]; exact hd1.trans_lt (hp.trans_le (min_le_right _ _))
    simp only [Function.uncurry_apply_pair, bbpFrobeniusShrinker_upperEdge]
    rcases bbpFrobeniusShrinker_eq_one_or_clamped (x := x) (by linarith [(abs_lt.mp hd).1] : 0 < g)
      with h1 | hGp
    · rw [h1, dist_self]; exact hε
    · have hball1 : dist (G (g, x)) 1 < ε := hG0 ▸ hballG (hp.trans_le (min_le_left _ _))
      exact hGp.symm ▸ hball1
  · have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (γ, ℓ), marchenkoPasturUpperEdge p.1 < p.2 ∧ 0 < p.1 :=
      (hcont_edge.continuousAt.eventually_lt continuous_snd.continuousAt hgt).and
        (continuous_fst.continuousAt.eventually (lt_mem_nhds hγ))
    refine hG.congr ?_
    filter_upwards [hev] with ⟨g, x⟩ ⟨hp_gt, hp_pos⟩
    have hcl : clampedInverseSpike (g, x) = bbpInverseSpike g x := by
      dsimp only [clampedInverseSpike]
      rw [← bbpInverseSpike_of_gt hp_gt, max_eq_right (sqrt_lt_bbpInverseSpike hp_pos.le hp_gt).le]
    dsimp only [G, Function.uncurry_apply_pair]; rw [bbpFrobeniusShrinker_of_gt hp_gt, hcl]

end ProbabilityTheory
