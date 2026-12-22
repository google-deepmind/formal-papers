module

public import PaperLib.Probability.GaussianTail.MillsRatio

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Curvature, Convex–Concave Structure, and PWL Error Bounds for the Standard Normal CDF

Reusable textbook infrastructure on top of
`ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)` and
`ProbabilityTheory.gaussianPDFReal 0 1`:

1. **First and second derivatives of $\Phi$**: `normalCdfSecondDeriv z = -z * φ(z)` and its
   derivative `(z ^ 2 - 1) * φ(z)`, together with `HasDerivAt`, `iteratedDeriv 2`, and the
   global bound `|Φ''(z)| ≤ φ(1) = exp (-1 / 2) / √(2 * π)`.
2. **Convex–concave and curvature monotonicity**: `Φ` is strictly convex on `(-∞, 0]` and
   strictly concave on `[0, ∞)`; `Φ''` is strictly increasing on `(-∞, -1]`, strictly decreasing on
   `[-1, 1]`, and strictly increasing on `[1, ∞)`, attaining its global maximum at `-1` and global
   minimum at `1`.
3. **Second-order Lagrange/Taylor bounds for tangent and secant approximations**: for any `C²`
   function `f` on `ℝ` with `∀ z ∈ [a, b], |f''(z)| ≤ C`,
   - if `f` is convex on `[a, b]`, the secant line `S` satisfies
     `0 ≤ S(x) - f(x) ≤ C * (b - x) * (x - a) / 2 ≤ C * (b - a) ^ 2 / 8` and the tangent line `T`
     at either endpoint satisfies `0 ≤ f(x) - T(x) ≤ C * (x - x₀) ^ 2 / 2 ≤ C * (b - a) ^ 2 / 2`;
   - if `f` is concave on `[a, b]`, the reversed inequalities hold.
4. **Gaussian tail inversion**: for `0 < τ ≤ 1 / 2`, choosing `R = √(2 * log (1 / (2 * τ)))` gives
   `1 - Φ(R) ≤ τ` and `Φ(-R) ≤ τ`.

## Main declarations

- `ProbabilityTheory.normalCdfSecondDeriv`, `ProbabilityTheory.normalCdfSecondDeriv_def`,
  `ProbabilityTheory.hasDerivAt_gaussianPDFReal_eq_normalCdfSecondDeriv`,
  `ProbabilityTheory.deriv_cdf_gaussianReal_zero_one`,
  `ProbabilityTheory.iteratedDeriv_two_cdf_gaussianReal_zero_one`,
  `ProbabilityTheory.hasDerivAt_normalCdfSecondDeriv`,
  `ProbabilityTheory.abs_normalCdfSecondDeriv_le`,
  `ProbabilityTheory.normalCdfCurvatureBound`.
- `ProbabilityTheory.strictMonoOn_normalCdfSecondDeriv_Iic`,
  `ProbabilityTheory.strictAntiOn_normalCdfSecondDeriv_Icc`,
  `ProbabilityTheory.strictMonoOn_normalCdfSecondDeriv_Ici`,
  `ProbabilityTheory.strictConvexOn_cdf_gaussianReal_zero_one`,
  `ProbabilityTheory.strictConcaveOn_cdf_gaussianReal_zero_one`,
  `ProbabilityTheory.convexOn_cdf_gaussianReal_zero_one`,
  `ProbabilityTheory.concaveOn_cdf_gaussianReal_zero_one`.
- `ProbabilityTheory.secant_sub_le_of_convexOn`,
  `ProbabilityTheory.sub_tangent_le_of_convexOn`,
  `ProbabilityTheory.tangent_sub_le_of_concaveOn`,
  `ProbabilityTheory.sub_secant_le_of_concaveOn`.
- `ProbabilityTheory.one_sub_cdf_le_of_sqrt_two_log`,
  `ProbabilityTheory.cdf_neg_le_of_sqrt_two_log`.

## References

* Shibshankar Dey, Sanjay Mehrotra, Anirudh Subramanyam, *On Solving Chance-Constrained Models
  with Gaussian Mixture Distribution*, arXiv:2511.16960 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Set
open scoped Topology

namespace ProbabilityTheory

/-! ### First and Second Derivatives of the Standard Normal CDF -/

section SecondDeriv

/-- Second derivative `Φ''(z) = -z * φ(z)` of the standard normal CDF `cdf (gaussianReal 0 1)`. -/
def normalCdfSecondDeriv (z : ℝ) : ℝ :=
  -z * gaussianPDFReal 0 1 z

/-- Definitional unfolding of `ProbabilityTheory.normalCdfSecondDeriv`. -/
theorem normalCdfSecondDeriv_def (z : ℝ) :
    normalCdfSecondDeriv z = -z * gaussianPDFReal 0 1 z := rfl

@[simp, grind =]
theorem normalCdfSecondDeriv_zero : normalCdfSecondDeriv 0 = 0 := by
  simp [normalCdfSecondDeriv_def]

@[simp, grind =]
theorem normalCdfSecondDeriv_neg (z : ℝ) :
    normalCdfSecondDeriv (-z) = -normalCdfSecondDeriv z := by
  rw [normalCdfSecondDeriv_def, normalCdfSecondDeriv_def,
    TauCeti.Probability.gaussianPDFReal_zero_neg]
  ring

/-- The standard normal PDF has derivative `-z * gaussianPDFReal 0 1 z` at `z`. -/
theorem hasDerivAt_gaussianPDFReal_eq_normalCdfSecondDeriv (z : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (normalCdfSecondDeriv z) z := by
  simpa [normalCdfSecondDeriv_def, sub_zero, NNReal.coe_one, div_one] using
    TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z

/-- The derivative of `cdf (gaussianReal 0 1)` equals `gaussianPDFReal 0 1` everywhere. -/
theorem deriv_cdf_gaussianReal_zero_one (z : ℝ) :
    deriv (cdf (gaussianReal 0 1)) z = gaussianPDFReal 0 1 z :=
  (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).deriv

/-- The second iterated derivative of `cdf (gaussianReal 0 1)` equals `normalCdfSecondDeriv`. -/
theorem iteratedDeriv_two_cdf_gaussianReal_zero_one (z : ℝ) :
    iteratedDeriv 2 (cdf (gaussianReal 0 1)) z = normalCdfSecondDeriv z := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfn : deriv (cdf (gaussianReal 0 1)) = gaussianPDFReal 0 1 :=
    funext deriv_cdf_gaussianReal_zero_one
  rw [hfn]
  exact (hasDerivAt_gaussianPDFReal_eq_normalCdfSecondDeriv z).deriv

/-- Derivative of `Φ''(z) = -z * φ(z)` is `(z ^ 2 - 1) * φ(z)`. -/
theorem hasDerivAt_normalCdfSecondDeriv (z : ℝ) :
    HasDerivAt normalCdfSecondDeriv ((z ^ 2 - 1) * gaussianPDFReal 0 1 z) z := by
  have hfn : normalCdfSecondDeriv = fun u ↦ -u * gaussianPDFReal 0 1 u := rfl
  rw [hfn]
  have h1 : HasDerivAt (fun u : ℝ ↦ -u) (-1) z := (hasDerivAt_id z).neg
  refine (h1.mul (hasDerivAt_gaussianPDFReal_eq_normalCdfSecondDeriv z)).congr_deriv ?_
  rw [normalCdfSecondDeriv_def]
  ring

/-- Compact-interval curvature bound `sup_{z ∈ [a, b]} |Φ''(z)|` of the standard normal CDF. -/
def normalCdfCurvatureBound (a b : ℝ) : ℝ :=
  ⨆ z : Set.Icc a b, |normalCdfSecondDeriv z|

/-- Definitional unfolding of `ProbabilityTheory.normalCdfCurvatureBound`. -/
theorem normalCdfCurvatureBound_def (a b : ℝ) :
    normalCdfCurvatureBound a b = ⨆ z : Set.Icc a b, |normalCdfSecondDeriv z| := rfl

/-- Continuity of `ProbabilityTheory.normalCdfSecondDeriv`. -/
theorem continuous_normalCdfSecondDeriv : Continuous normalCdfSecondDeriv :=
  continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_normalCdfSecondDeriv z).continuousAt

/-- Boundedness from above of `{|Φ''(z)| : z ∈ [a, b]}`. -/
theorem bddAbove_abs_normalCdfSecondDeriv_Icc (a b : ℝ) :
    BddAbove (Set.range fun z : Set.Icc a b ↦ |normalCdfSecondDeriv z|) := by
  have hcont : Continuous (fun z : Set.Icc a b ↦ |normalCdfSecondDeriv z|) :=
    continuous_normalCdfSecondDeriv.abs.comp continuous_subtypeVal
  exact isCompact_range hcont |>.bddAbove

/-- Pointwise bound `|Φ''(z)| ≤ normalCdfCurvatureBound a b` for `z ∈ [a, b]`. -/
theorem abs_normalCdfSecondDeriv_le_curvatureBound {a b z : ℝ} (hz : z ∈ Set.Icc a b) :
    |normalCdfSecondDeriv z| ≤ normalCdfCurvatureBound a b :=
  le_ciSup (bddAbove_abs_normalCdfSecondDeriv_Icc a b) ⟨z, hz⟩

/-- Nonnegativity of `ProbabilityTheory.normalCdfCurvatureBound`. -/
theorem normalCdfCurvatureBound_nonneg (a b : ℝ) : 0 ≤ normalCdfCurvatureBound a b := by
  by_cases hne : a ≤ b
  · exact le_trans (abs_nonneg _) (abs_normalCdfSecondDeriv_le_curvatureBound ⟨le_rfl, hne⟩)
  · have : IsEmpty (Set.Icc a b) := ⟨fun z ↦ hne (z.property.1.trans z.property.2)⟩
    simp [normalCdfCurvatureBound_def]

/-- Upper bound for `ProbabilityTheory.normalCdfCurvatureBound` from a pointwise bound on `[a, b]`.
-/
theorem normalCdfCurvatureBound_le_of_forall {a b M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z ∈ Set.Icc a b, |normalCdfSecondDeriv z| ≤ M) :
    normalCdfCurvatureBound a b ≤ M := by
  by_cases hne : a ≤ b
  · have : Nonempty (Set.Icc a b) := ⟨⟨a, le_rfl, hne⟩⟩
    exact ciSup_le fun z ↦ h z.val z.property
  · have : IsEmpty (Set.Icc a b) := ⟨fun z ↦ hne (z.property.1.trans z.property.2)⟩
    simpa [normalCdfCurvatureBound_def] using hM

end SecondDeriv

/-! ### Curvature Monotonicity and Convex–Concave Structure -/

section CurvatureAndConvexity

/-- `Φ''` is strictly increasing on `(-∞, -1]`. -/
theorem strictMonoOn_normalCdfSecondDeriv_Iic :
    StrictMonoOn normalCdfSecondDeriv (Set.Iic (-1 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic (-1))
    continuous_normalCdfSecondDeriv.continuousOn fun x hx ↦ ?_
  rw [interior_Iic] at hx
  rw [(hasDerivAt_normalCdfSecondDeriv x).deriv]
  have hx' : (x : ℝ) < -1 := hx
  have hsq : 0 < x ^ 2 - 1 := by nlinarith [hx']
  exact mul_pos hsq (gaussianPDFReal_pos 0 1 x one_ne_zero)

/-- `Φ''` is strictly decreasing on `[-1, 1]`. -/
theorem strictAntiOn_normalCdfSecondDeriv_Icc :
    StrictAntiOn normalCdfSecondDeriv (Set.Icc (-1 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (-1) 1)
    continuous_normalCdfSecondDeriv.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_normalCdfSecondDeriv x).deriv]
  have hsq : x ^ 2 - 1 < 0 := by nlinarith [hx.1, hx.2]
  exact mul_neg_of_neg_of_pos hsq (gaussianPDFReal_pos 0 1 x one_ne_zero)

/-- `Φ''` is strictly increasing on `[1, ∞)`. -/
theorem strictMonoOn_normalCdfSecondDeriv_Ici :
    StrictMonoOn normalCdfSecondDeriv (Set.Ici (1 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    continuous_normalCdfSecondDeriv.continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_normalCdfSecondDeriv x).deriv]
  have hx' : (1 : ℝ) < x := hx
  have hsq : 0 < x ^ 2 - 1 := by nlinarith [hx']
  exact mul_pos hsq (gaussianPDFReal_pos 0 1 x one_ne_zero)

/-- Strict negativity of `Φ''` on `(0, ∞)`. -/
theorem normalCdfSecondDeriv_neg_of_pos {z : ℝ} (hz : 0 < z) :
    normalCdfSecondDeriv z < 0 :=
  mul_neg_of_neg_of_pos (neg_lt_zero.mpr hz) (gaussianPDFReal_pos 0 1 z one_ne_zero)

/-- Strict positivity of `Φ''` on `(-∞, 0)`. -/
theorem normalCdfSecondDeriv_pos_of_neg {z : ℝ} (hz : z < 0) :
    0 < normalCdfSecondDeriv z :=
  mul_pos (neg_pos.mpr hz) (gaussianPDFReal_pos 0 1 z one_ne_zero)

/-- Nonnegativity of `Φ''` on `(-∞, 0]`. -/
theorem normalCdfSecondDeriv_nonneg_of_nonpos {z : ℝ} (hz : z ≤ 0) :
    0 ≤ normalCdfSecondDeriv z :=
  mul_nonneg (neg_nonneg.mpr hz) (gaussianPDFReal_nonneg 0 1 z)

/-- Nonpositivity of `Φ''` on `[0, ∞)`. -/
theorem normalCdfSecondDeriv_nonpos_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    normalCdfSecondDeriv z ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) (gaussianPDFReal_nonneg 0 1 z)

/-- Global curvature bound: `|Φ''(z)| ≤ φ(1)` for all `z ∈ ℝ`, attained at `z = ±1`. -/
theorem abs_normalCdfSecondDeriv_le (z : ℝ) :
    |normalCdfSecondDeriv z| ≤ gaussianPDFReal 0 1 1 := by
  have h1 : normalCdfSecondDeriv 1 = -gaussianPDFReal 0 1 1 := by
    simp [normalCdfSecondDeriv_def]
  have hn1 : normalCdfSecondDeriv (-1) = gaussianPDFReal 0 1 (-1) := by
    simp [normalCdfSecondDeriv_def]
  have hn1' : gaussianPDFReal 0 1 (-1) = gaussianPDFReal 0 1 1 :=
    TauCeti.Probability.gaussianPDFReal_zero_neg 1 1
  by_cases hz0 : 0 ≤ z
  · rw [abs_of_nonpos (normalCdfSecondDeriv_nonpos_of_nonneg hz0), neg_le]
    by_cases hz1 : z ≤ 1
    · rw [← h1]
      exact strictAntiOn_normalCdfSecondDeriv_Icc.antitoneOn
        ⟨by linarith, hz1⟩ ⟨by norm_num, le_rfl⟩ hz1
    · rw [← h1]
      exact strictMonoOn_normalCdfSecondDeriv_Ici.monotoneOn
        le_rfl (le_of_not_ge hz1) (le_of_not_ge hz1)
  · have hzlt : z < 0 := lt_of_not_ge hz0
    rw [abs_of_nonneg (normalCdfSecondDeriv_nonneg_of_nonpos hzlt.le), ← hn1', ← hn1]
    by_cases hzn1 : z ≤ -1
    · exact strictMonoOn_normalCdfSecondDeriv_Iic.monotoneOn hzn1 le_rfl hzn1
    · exact strictAntiOn_normalCdfSecondDeriv_Icc.antitoneOn
        ⟨le_rfl, by norm_num⟩ ⟨le_of_not_ge hzn1, hzlt.le.trans zero_le_one⟩ (le_of_not_ge hzn1)

/-- Explicit exponential-radical evaluation of `ϕ(1) = exp (-1 / 2) / √(2 * π)`. -/
theorem gaussianPDFReal_zero_one_one_eq :
    gaussianPDFReal 0 1 1 = Real.exp (-(1 / 2 : ℝ)) / Real.sqrt (2 * Real.pi) := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  simp [div_eq_inv_mul, mul_comm]

/-- Global upper bound `normalCdfCurvatureBound a b ≤ ϕ(1)`. -/
theorem normalCdfCurvatureBound_le_phi_one (a b : ℝ) :
    normalCdfCurvatureBound a b ≤ gaussianPDFReal 0 1 1 :=
  normalCdfCurvatureBound_le_of_forall (gaussianPDFReal_nonneg 0 1 1) fun z _ ↦
    abs_normalCdfSecondDeriv_le z

/-- On `[a, b] ⊆ [0, 1]`, the curvature bound equals `-Φ''(b) = b * ϕ(b)`. -/
theorem normalCdfCurvatureBound_eq_of_Icc_zero_one {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) :
    normalCdfCurvatureBound a b = -normalCdfSecondDeriv b := by
  refine le_antisymm ?_ ?_
  · refine normalCdfCurvatureBound_le_of_forall (neg_nonneg.mpr
        (normalCdfSecondDeriv_nonpos_of_nonneg (ha.trans hab))) fun z hz ↦ ?_
    have hz_nn : 0 ≤ z := ha.trans hz.1
    rw [abs_of_nonpos (normalCdfSecondDeriv_nonpos_of_nonneg hz_nn), neg_le_neg_iff]
    exact strictAntiOn_normalCdfSecondDeriv_Icc.antitoneOn
      ⟨by linarith, hz.2.trans hb⟩ ⟨by linarith, hb⟩ hz.2
  · have hmem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
    have h := abs_normalCdfSecondDeriv_le_curvatureBound hmem
    rwa [abs_of_nonpos (normalCdfSecondDeriv_nonpos_of_nonneg (ha.trans hab))] at h

/-- On `[a, b] ⊆ [1, ∞)`, the curvature bound equals `-Φ''(a) = a * ϕ(a)`. -/
theorem normalCdfCurvatureBound_eq_of_Ici_one {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    normalCdfCurvatureBound a b = -normalCdfSecondDeriv a := by
  refine le_antisymm ?_ ?_
  · refine normalCdfCurvatureBound_le_of_forall (neg_nonneg.mpr
        (normalCdfSecondDeriv_nonpos_of_nonneg (zero_le_one.trans ha))) fun z hz ↦ ?_
    have hz_nn : 0 ≤ z := zero_le_one.trans (ha.trans hz.1)
    rw [abs_of_nonpos (normalCdfSecondDeriv_nonpos_of_nonneg hz_nn), neg_le_neg_iff]
    exact strictMonoOn_normalCdfSecondDeriv_Ici.monotoneOn ha (ha.trans hz.1) hz.1
  · have hmem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
    have h := abs_normalCdfSecondDeriv_le_curvatureBound hmem
    rwa [abs_of_nonpos (normalCdfSecondDeriv_nonpos_of_nonneg (zero_le_one.trans ha))] at h

/-- On `[a, b] ⊆ [-1, 0]`, the curvature bound equals `Φ''(a) = -a * ϕ(a)`. -/
theorem normalCdfCurvatureBound_eq_of_Icc_neg_one_zero {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 0) :
    normalCdfCurvatureBound a b = normalCdfSecondDeriv a := by
  refine le_antisymm ?_ ?_
  · refine normalCdfCurvatureBound_le_of_forall
        (normalCdfSecondDeriv_nonneg_of_nonpos (hab.trans hb)) fun z hz ↦ ?_
    have hz_np : z ≤ 0 := hz.2.trans hb
    rw [abs_of_nonneg (normalCdfSecondDeriv_nonneg_of_nonpos hz_np)]
    exact strictAntiOn_normalCdfSecondDeriv_Icc.antitoneOn
      ⟨ha, (hab.trans hb).trans zero_le_one⟩ ⟨ha.trans hz.1, hz_np.trans zero_le_one⟩ hz.1
  · have hmem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
    have h := abs_normalCdfSecondDeriv_le_curvatureBound hmem
    rwa [abs_of_nonneg (normalCdfSecondDeriv_nonneg_of_nonpos (hab.trans hb))] at h

/-- On `[a, b] ⊆ (-∞, -1]`, the curvature bound equals `Φ''(b) = -b * ϕ(b)`. -/
theorem normalCdfCurvatureBound_eq_of_Iic_neg_one {a b : ℝ} (hab : a ≤ b) (hb : b ≤ -1) :
    normalCdfCurvatureBound a b = normalCdfSecondDeriv b := by
  refine le_antisymm ?_ ?_
  · refine normalCdfCurvatureBound_le_of_forall
        (normalCdfSecondDeriv_nonneg_of_nonpos (hb.trans (by norm_num))) fun z hz ↦ ?_
    have hz_np : z ≤ 0 := hz.2.trans (hb.trans (by norm_num))
    rw [abs_of_nonneg (normalCdfSecondDeriv_nonneg_of_nonpos hz_np)]
    exact strictMonoOn_normalCdfSecondDeriv_Iic.monotoneOn (hz.2.trans hb) hb hz.2
  · have hmem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
    have h := abs_normalCdfSecondDeriv_le_curvatureBound hmem
    rwa [abs_of_nonneg (normalCdfSecondDeriv_nonneg_of_nonpos (hb.trans (by norm_num)))] at h

private lemma strictAntiOn_gaussianPDFReal_zero_one_Ici :
    StrictAntiOn (gaussianPDFReal 0 1) (Set.Ici 0) := by
  intro u (hu : 0 ≤ u) v (hv : 0 ≤ v) huv
  rw [TauCeti.Probability.gaussianPDFReal_zero_one,
    TauCeti.Probability.gaussianPDFReal_zero_one]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_)
    (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
  have hsq : u ^ 2 < v ^ 2 := by nlinarith
  linarith

/-- `Φ` is strictly convex on `(-∞, 0]`. -/
theorem strictConvexOn_cdf_gaussianReal_zero_one :
    StrictConvexOn ℝ (Set.Iic (0 : ℝ)) (cdf (gaussianReal 0 1)) := by
  have hcont : ContinuousOn (cdf (gaussianReal 0 1)) (Set.Iic 0) :=
    (TauCeti.Probability.contDiff_cdf_gaussianReal 0 (n := 2) one_ne_zero).continuous.continuousOn
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Iic 0) hcont ?_
  rw [interior_Iic]
  intro x hx y hy hxy
  rw [deriv_cdf_gaussianReal_zero_one, deriv_cdf_gaussianReal_zero_one,
    ← TauCeti.Probability.gaussianPDFReal_zero_neg 1 x,
    ← TauCeti.Probability.gaussianPDFReal_zero_neg 1 y]
  exact strictAntiOn_gaussianPDFReal_zero_one_Ici (neg_nonneg.mpr hy.le) (neg_nonneg.mpr hx.le)
    (neg_lt_neg hxy)

/-- `Φ` is convex on `(-∞, 0]`. -/
theorem convexOn_cdf_gaussianReal_zero_one :
    ConvexOn ℝ (Set.Iic (0 : ℝ)) (cdf (gaussianReal 0 1)) :=
  strictConvexOn_cdf_gaussianReal_zero_one.convexOn

/-- `Φ` is strictly concave on `[0, ∞)`. -/
theorem strictConcaveOn_cdf_gaussianReal_zero_one :
    StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (cdf (gaussianReal 0 1)) := by
  have hcont : ContinuousOn (cdf (gaussianReal 0 1)) (Set.Ici 0) :=
    (TauCeti.Probability.contDiff_cdf_gaussianReal 0 (n := 2) one_ne_zero).continuous.continuousOn
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) hcont ?_
  rw [interior_Ici]
  intro x hx y hy hxy
  rw [deriv_cdf_gaussianReal_zero_one, deriv_cdf_gaussianReal_zero_one]
  exact strictAntiOn_gaussianPDFReal_zero_one_Ici hx.le hy.le hxy

/-- `Φ` is concave on `[0, ∞)`. -/
theorem concaveOn_cdf_gaussianReal_zero_one :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (cdf (gaussianReal 0 1)) :=
  strictConcaveOn_cdf_gaussianReal_zero_one.concaveOn

end CurvatureAndConvexity

/-! ### Second-Order Taylor Error Bounds for Secant and Tangent Approximations -/

section TaylorErrorBounds

private lemma convexOn_le_secant {f : ℝ → ℝ} {s : Set ℝ} (hf : ConvexOn ℝ s f)
    {a b x : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hx : x ∈ Set.Icc a b) (hab : a < b) :
    f x ≤ f a + (f b - f a) / (b - a) * (x - a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let t : ℝ := (x - a) / (b - a)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hba.le
  have ht1 : t ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right hx.2 a)
  have hcomb := hf.2 ha hb (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  have hpt : (1 - t) • a + t • b = x := by
    simp only [smul_eq_mul, t]
    field_simp [hba.ne']
    ring
  rw [hpt] at hcomb
  refine hcomb.trans_eq ?_
  simp only [smul_eq_mul, t]
  field_simp [hba.ne']
  ring

private lemma convexOn_sub_tangent_nonneg {f : ℝ → ℝ} {s : Set ℝ} (hf : ConvexOn ℝ s f)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ s) (hx : x ∈ s) (hdiff : DifferentiableAt ℝ f x₀) :
    0 ≤ f x - (f x₀ + deriv f x₀ * (x - x₀)) := by
  rcases lt_trichotomy x₀ x with hlt | rfl | hgt
  · have hle := hf.deriv_le_slope hx₀ hx hlt hdiff
    rw [slope_def_field] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul
    linarith
  · simp
  · have hle := hf.slope_le_deriv hx hx₀ hgt hdiff
    rw [slope_def_field] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (sub_pos.mpr hgt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul
    linarith

private lemma taylorWithinEval_one_univ (f : ℝ → ℝ) (x₀ x : ℝ) :
    taylorWithinEval f 1 Set.univ x₀ x = f x₀ + deriv f x₀ * (x - x₀) := by
  simp [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
    iteratedDeriv_one, smul_eq_mul, mul_comm]

private lemma secant_sub_bound_of_mvt2 {f : ℝ → ℝ} {a b x C : ℝ} (hx : x ∈ Set.Ioo a b)
    (hf : ∀ z ∈ Set.Icc a b, ContDiffAt ℝ 2 f z)
    (hC : ∀ z ∈ Set.Icc a b, |iteratedDeriv 2 f z| ≤ C) :
    |f a + (f b - f a) / (b - a) * (x - a) - f x| ≤ C * (b - x) * (x - a) / 2 := by
  have hba : a < b := hx.1.trans hx.2
  have hd_diff : DifferentiableOn ℝ (deriv f) (Set.Icc a b) := fun z hz ↦ by
    have hcd1 : ContDiffAt ℝ 1 (deriv f) z := by
      have hf' : ContDiffAt ℝ 2 f z := hf z hz
      have hdf : ContDiffAt ℝ 1 (fderiv ℝ f) z := hf'.fderiv_right (by norm_num)
      have happ : ContDiffAt ℝ 1 (fun u ↦ fderiv ℝ f u 1) z :=
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp z hdf
      refine happ.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
      simp [fderiv_eq_smul_deriv, smul_eq_mul]
    exact (hcd1.differentiableAt one_ne_zero).differentiableWithinAt
  let S : ℝ → ℝ := fun t ↦ f a + (f b - f a) / (b - a) * (t - a)
  let k : ℝ := (S x - f x) / ((b - x) * (x - a))
  have hden_pos : 0 < (b - x) * (x - a) := mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)
  let g : ℝ → ℝ := fun t ↦ S t - f t - k * ((b - t) * (t - a))
  let g' : ℝ → ℝ := fun t ↦ (f b - f a) / (b - a) - deriv f t - k * (a + b - 2 * t)
  have hg_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t := by
    intro t ht
    have hS : HasDerivAt S ((f b - f a) / (b - a)) t := by
      have h1 := (((hasDerivAt_id t).sub_const a).const_mul ((f b - f a) / (b - a))).const_add (f a)
      exact h1.congr_deriv (by ring)
    have hf_d : HasDerivAt f (deriv f t) t :=
      ((hf t ht).differentiableAt (by norm_num)).hasDerivAt
    have hq : HasDerivAt (fun u : ℝ ↦ k * ((b - u) * (u - a))) (k * (a + b - 2 * t)) t := by
      have hu : HasDerivAt (fun u : ℝ ↦ (b - u) * (u - a)) (a + b - 2 * t) t := by
        have h1 : HasDerivAt (fun u : ℝ ↦ b - u) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub b
        have h2 : HasDerivAt (fun u : ℝ ↦ u - a) 1 t := (hasDerivAt_id t).sub_const a
        exact (h1.mul h2).congr_deriv (by ring)
      exact hu.const_mul k
    exact (hS.sub hf_d).sub hq
  have hg'_deriv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt g' (-iteratedDeriv 2 f t + 2 * k) t := by
    intro t ht
    have hderiv_at : DifferentiableAt ℝ (deriv f) t :=
      (hd_diff t (Set.Ioo_subset_Icc_self ht)).differentiableAt
        (Icc_mem_nhds ht.1 ht.2)
    have h2 : HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact hderiv_at.hasDerivAt
    have hq' : HasDerivAt (fun u : ℝ ↦ k * (a + b - 2 * u)) (k * (-2)) t := by
      have hlin : HasDerivAt (fun u : ℝ ↦ a + b - 2 * u) (-2) t := by
        simpa using ((hasDerivAt_id t).const_mul 2).const_sub (a + b)
      exact hlin.const_mul k
    exact (((hasDerivAt_const t _).sub h2).sub hq').congr_deriv (by ring)
  have hga : g a = 0 := by simp [g, S]
  have hgb : g b = 0 := by
    simp only [g, S, sub_self]
    field_simp [(sub_pos.mpr hba).ne']
    ring
  have hgx : g x = 0 := by
    simp only [g, k]
    rw [div_mul_cancel₀ _ hden_pos.ne', sub_self]
  obtain ⟨ξ₁, hξ₁_mem, hξ₁⟩ := exists_hasDerivAt_eq_zero hx.1
    (fun t ht ↦ (hg_deriv t ⟨ht.1, le_trans ht.2 hx.2.le⟩).continuousAt.continuousWithinAt)
    (hga.trans hgx.symm)
    fun t ht ↦ hg_deriv t ⟨ht.1.le, ht.2.le.trans hx.2.le⟩
  obtain ⟨ξ₂, hξ₂_mem, hξ₂⟩ := exists_hasDerivAt_eq_zero hx.2
    (fun t ht ↦ (hg_deriv t ⟨le_trans hx.1.le ht.1, ht.2⟩).continuousAt.continuousWithinAt)
    (hgx.trans hgb.symm)
    fun t ht ↦ hg_deriv t ⟨hx.1.le.trans ht.1.le, ht.2.le⟩
  have hξ₁₂ : ξ₁ < ξ₂ := hξ₁_mem.2.trans hξ₂_mem.1
  obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_zero hξ₁₂
    (fun t ht ↦ (hg'_deriv t ⟨lt_of_lt_of_le hξ₁_mem.1 ht.1,
      lt_of_le_of_lt ht.2 hξ₂_mem.2⟩).continuousAt.continuousWithinAt)
    (hξ₁.trans hξ₂.symm)
    fun t ht ↦ hg'_deriv t ⟨hξ₁_mem.1.trans ht.1, ht.2.trans hξ₂_mem.2⟩
  have hk_eq : k = iteratedDeriv 2 f ξ / 2 := by linarith
  have hξ_cc : ξ ∈ Set.Icc a b := ⟨(hξ₁_mem.1.trans hξ_mem.1).le, (hξ_mem.2.trans hξ₂_mem.2).le⟩
  have hS_eq : S x - f x = (iteratedDeriv 2 f ξ / 2) * ((b - x) * (x - a)) := by
    rw [← hk_eq]
    simp only [k]
    rw [div_mul_cancel₀ _ hden_pos.ne']
  rw [show f a + (f b - f a) / (b - a) * (x - a) - f x = S x - f x from rfl, hS_eq, abs_mul,
    abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos hden_pos]
  calc (|iteratedDeriv 2 f ξ| / 2) * ((b - x) * (x - a))
      ≤ (C / 2) * ((b - x) * (x - a)) := by
        gcongr
        exact hC ξ hξ_cc
    _ = C * (b - x) * (x - a) / 2 := by ring

/-- **Secant error bound on a convex interval**: if `f` is `C²` and convex on `[a, b]` with
`|f''(z)| ≤ C` on `[a, b]`, then the secant interpolant `S(x)` satisfies
`0 ≤ S(x) - f(x) ≤ C * (b - x) * (x - a) / 2 ≤ C * (b - a) ^ 2 / 8`. -/
theorem secant_sub_le_of_convexOn {f : ℝ → ℝ} {a b x C : ℝ} (hab : a < b)
    (hf_conv : ConvexOn ℝ (Set.Icc a b) f)
    (hf_c2 : ∀ z ∈ Set.Icc a b, ContDiffAt ℝ 2 f z)
    (hC : ∀ z ∈ Set.Icc a b, |iteratedDeriv 2 f z| ≤ C)
    (hx : x ∈ Set.Icc a b) :
    0 ≤ (f a + (f b - f a) / (b - a) * (x - a)) - f x ∧
      (f a + (f b - f a) / (b - a) * (x - a)) - f x ≤ C * (b - x) * (x - a) / 2 ∧
      C * (b - x) * (x - a) / 2 ≤ C * (b - a) ^ 2 / 8 := by
  have hC_nn : 0 ≤ C := (abs_nonneg _).trans (hC a ⟨le_rfl, hab.le⟩)
  have hgeom : (b - x) * (x - a) ≤ (b - a) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((b - x) - (x - a))]
  have hgeom' : C * (b - x) * (x - a) / 2 ≤ C * (b - a) ^ 2 / 8 := by
    have hmul := mul_le_mul_of_nonneg_left hgeom hC_nn
    linarith
  have hnonneg : 0 ≤ f a + (f b - f a) / (b - a) * (x - a) - f x :=
    sub_nonneg.mpr (convexOn_le_secant hf_conv ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hx hab)
  rcases eq_or_lt_of_le hx.1 with hax | hax
  · refine ⟨hnonneg, ?_, hgeom'⟩
    simp only [← hax, sub_self, mul_zero, add_zero]
    positivity
  rcases eq_or_lt_of_le hx.2 with hxb | hxb
  · refine ⟨hnonneg, ?_, hgeom'⟩
    have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    have hval : f a + (f b - f a) / (b - a) * (x - a) - f x = 0 := by
      rw [hxb]
      field_simp [hne]; ring
    rw [hval, hxb, sub_self, mul_zero, zero_mul, zero_div]
  have hbd := secant_sub_bound_of_mvt2 ⟨hax, hxb⟩ hf_c2 hC
  exact ⟨hnonneg, (le_abs_self _).trans hbd, hgeom'⟩

/-- **Tangent error bound on a convex interval**: if `f` is `C²` and convex on `[a, b]` with
`|f''(z)| ≤ C` on `[a, b]`, then for `x₀, x ∈ [a, b]` the tangent line `T(x)` at `x₀` satisfies
`0 ≤ f(x) - T(x) ≤ C * (x - x₀) ^ 2 / 2 ≤ C * (b - a) ^ 2 / 2`. -/
theorem sub_tangent_le_of_convexOn {f : ℝ → ℝ} {a b x₀ x C : ℝ} (hab : a ≤ b)
    (hf_conv : ConvexOn ℝ (Set.Icc a b) f)
    (hf_c2 : ∀ z ∈ Set.Icc a b, ContDiffAt ℝ 2 f z)
    (hC : ∀ z ∈ Set.Icc a b, |iteratedDeriv 2 f z| ≤ C)
    (hx₀ : x₀ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) :
    0 ≤ f x - (f x₀ + deriv f x₀ * (x - x₀)) ∧
      f x - (f x₀ + deriv f x₀ * (x - x₀)) ≤ C * (x - x₀) ^ 2 / 2 ∧
      C * (x - x₀) ^ 2 / 2 ≤ C * (b - a) ^ 2 / 2 := by
  have hC_nn : 0 ≤ C := (abs_nonneg _).trans (hC a ⟨le_rfl, hab⟩)
  have hdiff : DifferentiableAt ℝ f x₀ := (hf_c2 x₀ hx₀).differentiableAt (by norm_num)
  have hnonneg := convexOn_sub_tangent_nonneg hf_conv hx₀ hx hdiff
  have hsq : (x - x₀) ^ 2 ≤ (b - a) ^ 2 := by
    have h1 : -(b - a) ≤ x - x₀ := by linarith [hx.1, hx₀.2]
    have h2 : x - x₀ ≤ b - a := by linarith [hx.2, hx₀.1]
    nlinarith [abs_le.mpr ⟨h1, h2⟩, sq_abs (x - x₀)]
  have hgeom : C * (x - x₀) ^ 2 / 2 ≤ C * (b - a) ^ 2 / 2 := by gcongr
  have hu_sub : uIcc x₀ x ⊆ Set.Icc a b := uIcc_subset_Icc hx₀ hx
  have hrem := TauCeti.abs_sub_taylorWithinEval_le (n := 1)
    (fun t ht ↦ hf_c2 t (hu_sub ht))
    (fun t ht ↦ hC t (hu_sub (uIoo_subset_uIcc_self ht)))
  rw [taylorWithinEval_one_univ] at hrem
  have hrem' : |f x - (f x₀ + deriv f x₀ * (x - x₀))| ≤ C * (x - x₀) ^ 2 / 2 := by
    have hpow : |x - x₀| ^ 2 = (x - x₀) ^ 2 := sq_abs (x - x₀)
    simpa [Nat.factorial_two, Nat.cast_ofNat, hpow] using hrem
  exact ⟨hnonneg, (le_abs_self _).trans hrem', hgeom⟩

/-- **Tangent error bound on a concave interval**: if `f` is `C²` and concave on `[a, b]` with
`|f''(z)| ≤ C` on `[a, b]`, then for `x₀, x ∈ [a, b]` the tangent line `T(x)` at `x₀` satisfies
`0 ≤ T(x) - f(x) ≤ C * (x - x₀) ^ 2 / 2 ≤ C * (b - a) ^ 2 / 2`. -/
theorem tangent_sub_le_of_concaveOn {f : ℝ → ℝ} {a b x₀ x C : ℝ} (hab : a ≤ b)
    (hf_conc : ConcaveOn ℝ (Set.Icc a b) f)
    (hf_c2 : ∀ z ∈ Set.Icc a b, ContDiffAt ℝ 2 f z)
    (hC : ∀ z ∈ Set.Icc a b, |iteratedDeriv 2 f z| ≤ C)
    (hx₀ : x₀ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) :
    0 ≤ (f x₀ + deriv f x₀ * (x - x₀)) - f x ∧
      (f x₀ + deriv f x₀ * (x - x₀)) - f x ≤ C * (x - x₀) ^ 2 / 2 ∧
      C * (x - x₀) ^ 2 / 2 ≤ C * (b - a) ^ 2 / 2 := by
  have hconv : ConvexOn ℝ (Set.Icc a b) (-f) := hf_conc.neg
  have hneg_c2 : ∀ z ∈ Set.Icc a b, ContDiffAt ℝ 2 (-f) z := fun z hz ↦ (hf_c2 z hz).neg
  have hneg_C : ∀ z ∈ Set.Icc a b, |iteratedDeriv 2 (-f) z| ≤ C := fun z hz ↦ by
    have hneg_id : iteratedDeriv 2 (-f) z = -iteratedDeriv 2 f z := by
      simp [iteratedDeriv_succ]
    rw [hneg_id, abs_neg]
    exact hC z hz
  have hres := sub_tangent_le_of_convexOn hab hconv hneg_c2 hneg_C hx₀ hx
  have hderiv_neg : deriv (-f) x₀ = -deriv f x₀ := by simp [deriv.neg]
  rw [Pi.neg_apply, Pi.neg_apply, hderiv_neg] at hres
  have hid : -f x - (-f x₀ + -deriv f x₀ * (x - x₀)) =
      (f x₀ + deriv f x₀ * (x - x₀)) - f x := by ring
  simpa only [hid] using hres

/-- **Secant error bound on a concave interval**: if `f` is `C²` and concave on `[a, b]` with
`|f''(z)| ≤ C` on `[a, b]`, then the secant interpolant `S(x)` satisfies
`0 ≤ f(x) - S(x) ≤ C * (b - x) * (x - a) / 2 ≤ C * (b - a) ^ 2 / 8`. -/
theorem sub_secant_le_of_concaveOn {f : ℝ → ℝ} {a b x C : ℝ} (hab : a < b)
    (hf_conc : ConcaveOn ℝ (Set.Icc a b) f)
    (hf_c2 : ∀ z ∈ Set.Icc a b, ContDiffAt ℝ 2 f z)
    (hC : ∀ z ∈ Set.Icc a b, |iteratedDeriv 2 f z| ≤ C)
    (hx : x ∈ Set.Icc a b) :
    0 ≤ f x - (f a + (f b - f a) / (b - a) * (x - a)) ∧
      f x - (f a + (f b - f a) / (b - a) * (x - a)) ≤ C * (b - x) * (x - a) / 2 ∧
      C * (b - x) * (x - a) / 2 ≤ C * (b - a) ^ 2 / 8 := by
  have hconv : ConvexOn ℝ (Set.Icc a b) (-f) := hf_conc.neg
  have hneg_c2 : ∀ z ∈ Set.Icc a b, ContDiffAt ℝ 2 (-f) z := fun z hz ↦ (hf_c2 z hz).neg
  have hneg_C : ∀ z ∈ Set.Icc a b, |iteratedDeriv 2 (-f) z| ≤ C := fun z hz ↦ by
    have hneg_id : iteratedDeriv 2 (-f) z = -iteratedDeriv 2 f z := by
      simp [iteratedDeriv_succ]
    rw [hneg_id, abs_neg]
    exact hC z hz
  have hres := secant_sub_le_of_convexOn hab hconv hneg_c2 hneg_C hx
  simp only [Pi.neg_apply] at hres
  have hid : -f a + (-f b - -f a) / (b - a) * (x - a) - -f x =
      f x - (f a + (f b - f a) / (b - a) * (x - a)) := by ring
  simpa only [hid] using hres

end TaylorErrorBounds

/-! ### Gaussian Tail Bound at `√(2 * log (1 / (2 * τ)))` -/

section TailInversion

/-- For `0 < τ ≤ 1 / 2`, choosing `R = √(2 * log (1 / (2 * τ)))` gives `1 - Φ(R) ≤ τ`. -/
theorem one_sub_cdf_le_of_sqrt_two_log {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 2) :
    1 - cdf (gaussianReal 0 1) (Real.sqrt (2 * Real.log (1 / (2 * τ)))) ≤ τ := by
  set R : ℝ := Real.sqrt (2 * Real.log (1 / (2 * τ)))
  have hlog_nn : 0 ≤ Real.log (1 / (2 * τ)) := Real.log_nonneg (by
    rw [le_div_iff₀ (by positivity), one_mul]
    linarith)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  rw [← gaussianQ_eq_one_sub_cdf]
  refine (gaussianQ_le_half_mul_exp_neg_sq_div_two hR_nn).trans_eq ?_
  have hR_sq : R ^ 2 = 2 * Real.log (1 / (2 * τ)) := Real.sq_sqrt (by positivity)
  rw [hR_sq]
  have hdiv : -(2 * Real.log (1 / (2 * τ))) / 2 = Real.log (2 * τ) := by
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub]
    ring
  rw [hdiv, Real.exp_log (by positivity)]
  ring

/-- For `0 < τ ≤ 1 / 2`, choosing `-R = -√(2 * log (1 / (2 * τ)))` gives `Φ(-R) ≤ τ`. -/
theorem cdf_neg_le_of_sqrt_two_log {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 2) :
    cdf (gaussianReal 0 1) (-Real.sqrt (2 * Real.log (1 / (2 * τ)))) ≤ τ := by
  rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  exact one_sub_cdf_le_of_sqrt_two_log hτ0 hτ1

end TailInversion

end ProbabilityTheory
