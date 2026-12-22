module

public import PaperLib.InformationTheory.Divergence.Bregman.Scalar
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Standard Scalar Bregman Generators and Block-Mass Profiles

This module instantiates the general scalar Bregman divergence framework of
`PaperLib.InformationTheory.Divergence.Bregman.Scalar` on the standard families of strictly convex
generators on $[0, \infty)$:

1. **Relative entropy (Kullback–Leibler) generator**:
   `PaperLib.InformationTheory.klGen` ($\phi(u) = u \log u - u + 1$) and unnormalized
   $u \mapsto u \log u$, strict admissibility, infinite right derivative at $0$, exact scalar
   Bregman divergence $B_{\mathrm{KL}}(u, v) = u \log(u / v) - u + v$ ($v > 0$), block-mass
   profile $h(a) = -a \log a$, and concavity on $(0, 1]$.
2. **Quadratic generators**: $u \mapsto (u - 1)^2$ and $u \mapsto u^2$, strict admissibility,
   finite right derivative at $0$, exact divergence $B(u, v) = (u - v)^2$ on $[0, \infty)^2$,
   and affine block-mass profile $h(a) = 1 - a$.
3. **Power generators $u \mapsto u^p$ ($p > 1$)**: strict admissibility, finite right derivative
   $0$ at $0$, exact divergence, block-mass profile $h(a) = a^{2 - p} - a$, concavity on $(0, 1]$
   for $1 < p < 2$, and strict convexity on $(0, 1]$ for $p > 2$.
4. **Negative fractional power generators $u \mapsto -u^p$ ($0 < p < 1$)**: strict admissibility,
   infinite right derivative at $0$, block-mass profile $h(a) = a - a^{2 - p}$, and concavity on
   $(0, 1]$.
5. **Hellinger / square-root generator $u \mapsto (\sqrt{u} - 1)^2$**: strict admissibility,
   infinite right derivative at $0$, block-mass profile $h(a) = 2(a - a^{3/2})$, and concavity
   on $(0, 1]$.
6. **Fourth-power generator $u \mapsto (u - 1)^4$**: strict admissibility and finite right
   derivative at $0$.

## Main declarations

- `PaperLib.InformationTheory.klGen`, `PaperLib.InformationTheory.klGen_def`,
  `PaperLib.InformationTheory.isStrictBregmanGenerator_klGen`,
  `PaperLib.InformationTheory.isStrictBregmanGenerator_mul_log`,
  `PaperLib.InformationTheory.not_differentiableWithinAt_zero_klGen`,
  `PaperLib.InformationTheory.not_differentiableWithinAt_zero_mul_log`,
  `PaperLib.InformationTheory.scalarBregmanDiv_klGen_of_pos`,
  `PaperLib.InformationTheory.scalarBregmanDiv_klGen_zero_right`.
- `PaperLib.InformationTheory.isStrictBregmanGenerator_sub_one_sq`,
  `PaperLib.InformationTheory.differentiableWithinAt_zero_sq`,
  `PaperLib.InformationTheory.differentiableWithinAt_zero_sub_one_sq`,
  `PaperLib.InformationTheory.scalarBregmanDiv_sq`,
  `PaperLib.InformationTheory.scalarBregmanDiv_sub_one_sq`.
- `PaperLib.InformationTheory.isStrictBregmanGenerator_rpow`,
  `PaperLib.InformationTheory.differentiableWithinAt_zero_rpow`,
  `PaperLib.InformationTheory.derivWithin_zero_rpow`.
- `PaperLib.InformationTheory.isStrictBregmanGenerator_neg_rpow`,
  `PaperLib.InformationTheory.not_differentiableWithinAt_zero_neg_rpow`.
- `PaperLib.InformationTheory.isStrictBregmanGenerator_sqrt_sub_one_sq`,
  `PaperLib.InformationTheory.not_differentiableWithinAt_zero_sqrt_sub_one_sq`.
- `PaperLib.InformationTheory.isStrictBregmanGenerator_sub_one_pow_four`.
- `PaperLib.InformationTheory.bregmanMassProfile_mul_log`,
  `PaperLib.InformationTheory.bregmanMassProfile_klGen`,
  `PaperLib.InformationTheory.bregmanMassProfile_sq`,
  `PaperLib.InformationTheory.bregmanMassProfile_sub_one_sq`,
  `PaperLib.InformationTheory.bregmanMassProfile_rpow`,
  `PaperLib.InformationTheory.bregmanMassProfile_neg_rpow`,
  `PaperLib.InformationTheory.bregmanMassProfile_sqrt_sub_one_sq`,
  `PaperLib.InformationTheory.concaveOn_bregmanMassProfile_mul_log`,
  `PaperLib.InformationTheory.concaveOn_bregmanMassProfile_klGen`,
  `PaperLib.InformationTheory.concaveOn_bregmanMassProfile_rpow`,
  `PaperLib.InformationTheory.strictConvexOn_bregmanMassProfile_rpow`,
  `PaperLib.InformationTheory.concaveOn_bregmanMassProfile_neg_rpow`,
  `PaperLib.InformationTheory.concaveOn_bregmanMassProfile_sqrt_sub_one_sq`.

## References

- L. M. Bregman, *The relaxation method of finding the common point of convex sets and its
  application to the solution of problems in convex programming*, USSR Computational Mathematics
  and Mathematical Physics (1967). DOI: `10.1016/0041-5553(67)90040-7`.
- S. Amari and H. Nagaoka, *Methods of Information Geometry*, Translations of Mathematical
  Monographs, American Mathematical Society (2007). DOI: `10.1090/mmono/191`.
* Vladimir Kostic, Saverio Salzo, Massimilano Pontil, *Convergence of Batch Greenkhorn for
  Regularized Multimarginal Optimal Transport*, arXiv:2112.00838 (2021) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace PaperLib.InformationTheory

/-! ### Relative Entropy (Kullback–Leibler) Generator -/

section KLGenerator

/-- The normalized relative-entropy (Kullback–Leibler) Bregman generator
$\phi(u) = u \log u - u + 1$ on $[0, \infty)$ (with $0 \log 0 = 0$, $\phi(1) = \phi'(1) = 0$). -/
noncomputable def klGen (u : ℝ) : ℝ := u * Real.log u - u + 1

/-- Definitional unfolding lemma for `klGen`. -/
lemma klGen_def (u : ℝ) : klGen u = u * Real.log u - u + 1 := by rfl

@[simp, grind =]
lemma klGen_zero : klGen 0 = 1 := by simp [klGen]

@[simp, grind =]
lemma klGen_one : klGen 1 = 0 := by simp [klGen]

private lemma contDiffOn_mul_log_Ioi :
    ContDiffOn ℝ 1 (fun u : ℝ ↦ u * Real.log u) (Ioi 0) :=
  contDiffOn_id.mul (Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx)

/-- The unnormalized relative-entropy generator $u \mapsto u \log u$ is a strictly convex
Bregman generator. -/
theorem isStrictBregmanGenerator_mul_log :
    IsStrictBregmanGenerator (fun u : ℝ ↦ u * Real.log u) :=
  ⟨Real.strictConvexOn_mul_log, Real.continuous_mul_log.continuousOn, contDiffOn_mul_log_Ioi⟩

/-- The normalized relative-entropy generator `klGen` ($u \mapsto u \log u - u + 1$) is a
strictly convex Bregman generator. -/
theorem isStrictBregmanGenerator_klGen : IsStrictBregmanGenerator klGen := by
  have h := isStrictBregmanGenerator_mul_log.add_affine (-1) 1
  have heq : (fun u : ℝ ↦ u * Real.log u + -1 * u + 1) = klGen := by
    ext u
    simp only [klGen]
    ring
  rwa [heq] at h

/-- The derivative of `klGen` at any positive point $v > 0$ is $\log v$. -/
lemma hasDerivAt_klGen {v : ℝ} (hv : 0 < v) : HasDerivAt klGen (Real.log v) v := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u * Real.log u) (Real.log v + 1) v :=
    Real.hasDerivAt_mul_log hv.ne'
  have h2 : HasDerivAt (fun u : ℝ ↦ u * Real.log u - u) (Real.log v + 1 - 1) v :=
    h1.sub (hasDerivAt_id v)
  have h3 : HasDerivAt (fun u : ℝ ↦ u * Real.log u - u + 1) (Real.log v + 1 - 1) v :=
    h2.add_const (1 : ℝ)
  have h4 : HasDerivAt (fun u : ℝ ↦ u * Real.log u - u + 1) (Real.log v) v := by
    simpa only [add_sub_cancel_right] using h3
  exact h4.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ klGen_def u)

@[simp]
lemma deriv_klGen_of_pos {v : ℝ} (hv : 0 < v) : deriv klGen v = Real.log v :=
  (hasDerivAt_klGen hv).deriv

/-- The unnormalized entropy generator $u \mapsto u \log u$ has infinite right derivative at $0$
(is not right-differentiable at $0$). -/
theorem not_differentiableWithinAt_zero_mul_log :
    ¬ DifferentiableWithinAt ℝ (fun u : ℝ ↦ u * Real.log u) (Ioi 0) 0 := by
  rw [not_differentiableWithinAt_zero_iff_tendsto_secant_atBot Real.convexOn_mul_log]
  have heq : (fun h : ℝ ↦ (h * Real.log h - 0 * Real.log 0) / h) =ᶠ[𝓝[>] 0] Real.log := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [mem_Ioi] at hh
    rw [zero_mul, sub_zero, mul_div_cancel_left₀ _ hh.ne']
  exact Real.tendsto_log_nhdsGT_zero.congr' heq.symm

/-- The normalized entropy generator `klGen` has infinite right derivative at $0$ (is not
right-differentiable at $0$). -/
theorem not_differentiableWithinAt_zero_klGen :
    ¬ DifferentiableWithinAt ℝ klGen (Ioi 0) 0 := by
  rw [not_differentiableWithinAt_zero_iff_tendsto_secant_atBot
    isStrictBregmanGenerator_klGen.isBregmanGenerator.1]
  have heq : (fun h : ℝ ↦ (klGen h - klGen 0) / h) =ᶠ[𝓝[>] 0] (fun h ↦ Real.log h - 1) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [mem_Ioi] at hh
    rw [klGen_def, klGen_zero]
    field_simp [hh.ne']
    ring
  exact (Filter.tendsto_atBot_add_const_right _ (-1) Real.tendsto_log_nhdsGT_zero).congr'
    (heq.symm.mono fun h hh ↦ by simpa [sub_eq_add_neg] using hh)

/-- Exact real scalar Bregman divergence for `klGen` when $v > 0$:
$B_{\mathrm{KL}}^{\mathbb{R}}(u, v) = u \log(u / v) - u + v$ for $u \ge 0, v > 0$. -/
theorem scalarBregmanDivReal_klGen_of_pos {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    scalarBregmanDivReal klGen u v = u * Real.log (u / v) - u + v := by
  rw [scalarBregmanDivReal_of_pos _ u hv, deriv_klGen_of_pos hv, klGen_def, klGen_def]
  rcases eq_or_lt_of_le hu with rfl | hupos
  · simp only [zero_mul, Real.log_zero, zero_sub, zero_add, zero_div, sub_zero, mul_neg]
    ring
  · rw [Real.log_div hupos.ne' hv.ne']
    ring

/-- Exact extended-nonnegative scalar Bregman divergence for `klGen` when $v > 0$:
$B_{\mathrm{KL}}(u, v) = \mathrm{ofReal}(u \log(u / v) - u + v)$ for $u \ge 0, v > 0$. -/
theorem scalarBregmanDiv_klGen_of_pos {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    scalarBregmanDiv klGen u v = ENNReal.ofReal (u * Real.log (u / v) - u + v) := by
  rw [scalarBregmanDiv_eq_ofReal_scalarBregmanDivReal _ (Or.inl hv),
    scalarBregmanDivReal_klGen_of_pos hu hv]

/-- At the boundary $v = 0$ with $u > 0$, the relative-entropy scalar Bregman divergence is
$\infty$. -/
theorem scalarBregmanDiv_klGen_zero_right {u : ℝ} (hu : 0 < u) :
    scalarBregmanDiv klGen u 0 = ⊤ :=
  scalarBregmanDiv_of_zero_of_not_diff klGen hu.ne' not_differentiableWithinAt_zero_klGen

/-- The unnormalized generator $u \mapsto u \log u$ induces the same scalar Bregman divergence
as `klGen` on $[0, \infty)^2$. -/
theorem scalarBregmanDiv_mul_log_eq_klGen {u v : ℝ} (hv : 0 ≤ v) :
    scalarBregmanDiv (fun t ↦ t * Real.log t) u v = scalarBregmanDiv klGen u v := by
  have h := scalarBregmanDiv_add_affine isStrictBregmanGenerator_mul_log.isBregmanGenerator
    (-1) 1 (u := u) hv
  have heq : (fun t : ℝ ↦ t * Real.log t + -1 * t + 1) = klGen := by
    ext t; simp only [klGen]; ring
  rw [heq] at h
  exact h.symm

end KLGenerator

/-! ### Quadratic Generators -/

section QuadraticGenerator

/-- The centered quadratic generator $u \mapsto (u - 1)^2$ is a strictly convex Bregman
generator. -/
theorem isStrictBregmanGenerator_sub_one_sq :
    IsStrictBregmanGenerator (fun u : ℝ ↦ (u - 1) ^ 2) := by
  have h := isStrictBregmanGenerator_sq.add_affine (-2) 1
  have heq : (fun u : ℝ ↦ u ^ 2 + -2 * u + 1) = (fun u : ℝ ↦ (u - 1) ^ 2) := by
    ext u; ring
  rwa [heq] at h

/-- $u \mapsto u^2$ is right-differentiable at $0$. -/
theorem differentiableWithinAt_zero_sq :
    DifferentiableWithinAt ℝ (fun u : ℝ ↦ u ^ 2) (Ioi 0) 0 :=
  (differentiable_pow 2 0).differentiableWithinAt

/-- $u \mapsto (u - 1)^2$ is right-differentiable at $0$. -/
theorem differentiableWithinAt_zero_sub_one_sq :
    DifferentiableWithinAt ℝ (fun u : ℝ ↦ (u - 1) ^ 2) (Ioi 0) 0 :=
  ((differentiable_id.sub (differentiable_const 1)).pow 2 0).differentiableWithinAt

private lemma hasDerivAt_sq (v : ℝ) : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * v) v := by
  have h := hasDerivAt_pow 2 v
  simpa using h

/-- Exact real scalar Bregman divergence for $u \mapsto u^2$:
$B_{u^2}^{\mathbb{R}}(u, v) = (u - v)^2$ for all $u \in \mathbb{R}, v \ge 0$. -/
theorem scalarBregmanDivReal_sq (u : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    scalarBregmanDivReal (fun t : ℝ ↦ t ^ 2) u v = (u - v) ^ 2 := by
  rcases lt_or_eq_of_le hv with hvpos | rfl
  · rw [scalarBregmanDivReal_of_pos _ u hvpos, (hasDerivAt_sq v).deriv]
    ring
  · rw [scalarBregmanDivReal_zero_right_eq,
      (hasDerivAt_sq 0).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)]
    ring

/-- Exact extended-nonnegative scalar Bregman divergence for $u \mapsto u^2$:
$B_{u^2}(u, v) = \mathrm{ofReal}((u - v)^2)$ for all $u \in \mathbb{R}, v \ge 0$. -/
theorem scalarBregmanDiv_sq (u : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    scalarBregmanDiv (fun t : ℝ ↦ t ^ 2) u v = ENNReal.ofReal ((u - v) ^ 2) := by
  rw [scalarBregmanDiv_eq_ofReal_scalarBregmanDivReal _
      (Or.inr (Or.inr differentiableWithinAt_zero_sq)),
    scalarBregmanDivReal_sq u hv]

/-- Exact real scalar Bregman divergence for $u \mapsto (u - 1)^2$:
$B_{(u-1)^2}^{\mathbb{R}}(u, v) = (u - v)^2$ for all $u \in \mathbb{R}, v \ge 0$. -/
theorem scalarBregmanDivReal_sub_one_sq (u : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    scalarBregmanDivReal (fun t : ℝ ↦ (t - 1) ^ 2) u v = (u - v) ^ 2 := by
  have h := scalarBregmanDivReal_add_affine isStrictBregmanGenerator_sq.isBregmanGenerator
    (-2) 1 (u := u) hv (Or.inr (Or.inr differentiableWithinAt_zero_sq))
  have heq : (fun t : ℝ ↦ t ^ 2 + -2 * t + 1) = (fun t : ℝ ↦ (t - 1) ^ 2) := by
    ext t; ring
  rw [heq, scalarBregmanDivReal_sq u hv] at h
  exact h

/-- Exact extended-nonnegative scalar Bregman divergence for $u \mapsto (u - 1)^2$:
$B_{(u-1)^2}(u, v) = \mathrm{ofReal}((u - v)^2)$ for all $u \in \mathbb{R}, v \ge 0$. -/
theorem scalarBregmanDiv_sub_one_sq (u : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    scalarBregmanDiv (fun t : ℝ ↦ (t - 1) ^ 2) u v = ENNReal.ofReal ((u - v) ^ 2) := by
  have h := scalarBregmanDiv_add_affine isStrictBregmanGenerator_sq.isBregmanGenerator
    (-2) 1 (u := u) hv
  have heq : (fun t : ℝ ↦ t ^ 2 + -2 * t + 1) = (fun t : ℝ ↦ (t - 1) ^ 2) := by
    ext t; ring
  rw [heq, scalarBregmanDiv_sq u hv] at h
  exact h

end QuadraticGenerator

/-! ### Power Generators ($p > 1$ and $0 < p < 1$) -/

section PowerGenerators

/-- For every $p > 1$, the power function $u \mapsto u^p$ is a strictly convex Bregman
generator on $[0, \infty)$. -/
theorem isStrictBregmanGenerator_rpow {p : ℝ} (hp : 1 < p) :
    IsStrictBregmanGenerator (fun u : ℝ ↦ u ^ p) := by
  refine ⟨strictConvexOn_rpow hp, ?_, ?_⟩
  · exact (Real.continuous_rpow_const (by linarith)).continuousOn
  · exact contDiffOn_id.rpow_const_of_ne fun _ hx ↦ ne_of_gt (mem_Ioi.mp hx)

/-- For every $p > 1$, $u \mapsto u^p$ is right-differentiable at $0$ (in fact differentiable at
$0$ with derivative $0$). -/
theorem differentiableWithinAt_zero_rpow {p : ℝ} (hp : 1 < p) :
    DifferentiableWithinAt ℝ (fun u : ℝ ↦ u ^ p) (Ioi 0) 0 :=
  (Real.hasDerivAt_rpow_const (Or.inr hp.le)).differentiableAt.differentiableWithinAt

/-- For every $p > 1$, the right derivative of $u \mapsto u^p$ at $0$ vanishes. -/
@[simp]
theorem derivWithin_zero_rpow {p : ℝ} (hp : 1 < p) :
    derivWithin (fun u : ℝ ↦ u ^ p) (Ioi 0) 0 = 0 := by
  have h : HasDerivWithinAt (fun u : ℝ ↦ u ^ p) (p * (0 : ℝ) ^ (p - 1)) (Ioi 0) 0 :=
    (Real.hasDerivAt_rpow_const (x := (0 : ℝ)) (p := p) (Or.inr hp.le)).hasDerivWithinAt
  have hp0 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  rw [Real.zero_rpow hp0, mul_zero] at h
  exact h.derivWithin (uniqueDiffWithinAt_Ioi 0)

/-- For every $0 < p < 1$, the negative fractional power $u \mapsto -u^p$ is a strictly convex
Bregman generator on $[0, \infty)$. -/
theorem isStrictBregmanGenerator_neg_rpow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsStrictBregmanGenerator (fun u : ℝ ↦ -(u ^ p)) := by
  refine ⟨(Real.strictConcaveOn_rpow hp0 hp1).neg, ?_, ?_⟩
  · exact (Real.continuous_rpow_const hp0.le).neg.continuousOn
  · exact (contDiffOn_id.rpow_const_of_ne fun _ hx ↦ ne_of_gt (mem_Ioi.mp hx)).neg

/-- For every $0 < p < 1$, $u \mapsto -u^p$ has infinite right derivative at $0$ (is not
right-differentiable at $0$). -/
theorem not_differentiableWithinAt_zero_neg_rpow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ DifferentiableWithinAt ℝ (fun u : ℝ ↦ -(u ^ p)) (Ioi 0) 0 := by
  rw [not_differentiableWithinAt_zero_iff_tendsto_secant_atBot
    (isStrictBregmanGenerator_neg_rpow hp0 hp1).isBregmanGenerator.1]
  have heq : (fun h : ℝ ↦ (-(h ^ p) - -(0 ^ p)) / h) =ᶠ[𝓝[>] 0]
      (fun h ↦ -(h ^ (p - 1))) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [mem_Ioi] at hh
    rw [Real.zero_rpow hp0.ne', neg_zero, sub_zero, neg_div,
      Real.rpow_sub hh, Real.rpow_one]
  refine Filter.Tendsto.congr' heq.symm ?_
  have hpos : 0 < 1 - p := by linarith
  have hinv : Tendsto (fun h : ℝ ↦ (h ^ (1 - p))⁻¹) (𝓝[>] 0) atTop := by
    refine Filter.Tendsto.inv_tendsto_nhdsGT_zero ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont := (Real.continuous_rpow_const hpos.le).continuousAt (x := 0)
      rw [ContinuousAt, Real.zero_rpow hpos.ne'] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact Real.rpow_pos_of_pos hh (1 - p)
  have htop : Tendsto (fun h : ℝ ↦ h ^ (p - 1)) (𝓝[>] 0) atTop := by
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [mem_Ioi] at hh
    rw [← Real.rpow_neg hh.le, neg_sub]
  exact Filter.tendsto_neg_atTop_atBot.comp htop

end PowerGenerators

/-! ### Hellinger Square-Root and Fourth-Power Generators -/

section OtherGenerators

private lemma sqrt_sub_one_sq_eq (u : ℝ) (hu : 0 ≤ u) :
    (Real.sqrt u - 1) ^ 2 = 2 * -(u ^ ((1 : ℝ) / 2)) + 1 * u + 1 := by
  rw [← Real.sqrt_eq_rpow, sub_sq, Real.sq_sqrt hu]
  ring

/-- The Hellinger / square-root generator $u \mapsto (\sqrt{u} - 1)^2$ is a strictly convex
Bregman generator on $[0, \infty)$. -/
theorem isStrictBregmanGenerator_sqrt_sub_one_sq :
    IsStrictBregmanGenerator (fun u : ℝ ↦ (Real.sqrt u - 1) ^ 2) := by
  have hbase : IsStrictBregmanGenerator (fun u : ℝ ↦ 2 * -(u ^ ((1 : ℝ) / 2)) + 1 * u + 1) :=
    ((isStrictBregmanGenerator_neg_rpow (p := (1 : ℝ) / 2) (by norm_num) (by norm_num)).const_mul
      zero_lt_two).add_affine 1 1
  refine ⟨hbase.1.congr fun u hu ↦ (sqrt_sub_one_sq_eq u hu).symm, ?_, ?_⟩
  · exact ((Real.continuous_sqrt.sub continuous_const).pow 2).continuousOn
  · refine hbase.2.2.congr fun u hu ↦ ?_
    exact sqrt_sub_one_sq_eq u (le_of_lt hu)

/-- The Hellinger generator $u \mapsto (\sqrt{u} - 1)^2$ has infinite right derivative at $0$
(is not right-differentiable at $0$). -/
theorem not_differentiableWithinAt_zero_sqrt_sub_one_sq :
    ¬ DifferentiableWithinAt ℝ (fun u : ℝ ↦ (Real.sqrt u - 1) ^ 2) (Ioi 0) 0 := by
  rw [not_differentiableWithinAt_zero_iff_tendsto_secant_atBot
    isStrictBregmanGenerator_sqrt_sub_one_sq.isBregmanGenerator.1]
  have hneg := (not_differentiableWithinAt_zero_iff_tendsto_secant_atBot
    (isStrictBregmanGenerator_neg_rpow (p := (1 : ℝ) / 2) (by norm_num)
      (by norm_num)).isBregmanGenerator.1).mp
    (not_differentiableWithinAt_zero_neg_rpow (p := (1 : ℝ) / 2) (by norm_num) (by norm_num))
  have h1 : Tendsto (fun h : ℝ ↦ 2 * ((-(h ^ ((1 : ℝ) / 2)) - -(0 ^ ((1 : ℝ) / 2))) / h) + 1)
      (𝓝[>] 0) atBot :=
    Filter.tendsto_atBot_add_const_right _ 1 (Filter.Tendsto.const_mul_atBot zero_lt_two hneg)
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp only [mem_Ioi] at hh
  rw [sqrt_sub_one_sq_eq h hh.le, Real.sqrt_zero, Real.zero_rpow (by norm_num : (1 : ℝ) / 2 ≠ 0)]
  field_simp [hh.ne']
  ring

/-- The centered fourth-power generator $u \mapsto (u - 1)^4$ is a strictly convex Bregman
generator on $[0, \infty)$. -/
theorem isStrictBregmanGenerator_sub_one_pow_four :
    IsStrictBregmanGenerator (fun u : ℝ ↦ (u - 1) ^ 4) := by
  refine ⟨?_, ?_, ?_⟩
  · have h4 : StrictConvexOn ℝ univ (fun x : ℝ ↦ x ^ 4) :=
      Even.strictConvexOn_pow (by decide : Even 4) (by norm_num)
    refine ⟨convex_Ici 0, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hxy' : x - 1 ≠ y - 1 := fun h ↦ hxy (by linarith)
    have hlt := h4.2 (mem_univ (x - 1)) (mem_univ (y - 1)) hxy' ha hb hab
    have hlin : a • (x - 1) + b • (y - 1) = (a • x + b • y) - 1 := by
      simp only [smul_eq_mul]
      linear_combination -(hab)
    rwa [hlin] at hlt
  · exact ((continuous_id.sub continuous_const).pow 4).continuousOn
  · exact ((contDiff_id.sub contDiff_const).pow 4).contDiffOn

/-- The fourth-power generator $u \mapsto (u - 1)^4$ is right-differentiable at $0$. -/
theorem differentiableWithinAt_zero_sub_one_pow_four :
    DifferentiableWithinAt ℝ (fun u : ℝ ↦ (u - 1) ^ 4) (Ioi 0) 0 :=
  ((differentiable_id.sub (differentiable_const 1)).pow 4 0).differentiableWithinAt

end OtherGenerators

/-! ### Block-Mass Profile Evaluations and Concavity / Convexity Regimes -/

section MassProfileEvaluations

/-- Block-mass profile of $u \mapsto u \log u$: $h(a) = -a \log a$ for all $a \in \mathbb{R}$
(with the convention $0 \log 0 = 0$). -/
theorem bregmanMassProfile_mul_log (a : ℝ) :
    bregmanMassProfile (fun u : ℝ ↦ u * Real.log u) a = -a * Real.log a := by
  by_cases ha : a = 0
  · subst ha; simp [bregmanMassProfile_zero]
  · rw [bregmanMassProfile_def]
    simp only [zero_mul, sub_zero, Real.log_one, mul_zero, one_div, Real.log_inv]
    field_simp [ha]
    ring

/-- Block-mass profile of `klGen`: $h_{\mathrm{KL}}(a) = -a \log a$ for all $a \in \mathbb{R}$
(with the convention $0 \log 0 = 0$). -/
theorem bregmanMassProfile_klGen (a : ℝ) :
    bregmanMassProfile klGen a = -a * Real.log a := by
  by_cases ha : a = 0
  · subst ha; simp [bregmanMassProfile_zero]
  · have h := bregmanMassProfile_add_affine (fun u : ℝ ↦ u * Real.log u) (-1) 1 ha
    have heq : (fun u : ℝ ↦ u * Real.log u + -1 * u + 1) = klGen := by
      ext u; simp only [klGen]; ring
    rw [heq] at h
    exact h.trans (bregmanMassProfile_mul_log a)

/-- Block-mass profile of $u \mapsto u^2$: $h_{u^2}(a) = 1 - a$ for $a \neq 0$. -/
theorem bregmanMassProfile_sq {a : ℝ} (ha : a ≠ 0) :
    bregmanMassProfile (fun u : ℝ ↦ u ^ 2) a = 1 - a := by
  rw [bregmanMassProfile_def]
  field_simp [ha]
  ring

/-- Block-mass profile of $u \mapsto (u - 1)^2$: $h_{(u-1)^2}(a) = 1 - a$ for $a \neq 0$. -/
theorem bregmanMassProfile_sub_one_sq {a : ℝ} (ha : a ≠ 0) :
    bregmanMassProfile (fun u : ℝ ↦ (u - 1) ^ 2) a = 1 - a := by
  have h := bregmanMassProfile_add_affine (fun u : ℝ ↦ u ^ 2) (-2) 1 ha
  have heq : (fun u : ℝ ↦ u ^ 2 + -2 * u + 1) = (fun u : ℝ ↦ (u - 1) ^ 2) := by
    ext u; ring
  rw [heq] at h
  exact h.trans (bregmanMassProfile_sq ha)

/-- Block-mass profile of $u \mapsto u^p$ for $p > 0$: $h_{u^p}(a) = a^{2 - p} - a$ for $a > 0$. -/
theorem bregmanMassProfile_rpow {p : ℝ} (hp : 0 < p) {a : ℝ} (ha : 0 < a) :
    bregmanMassProfile (fun u : ℝ ↦ u ^ p) a = a ^ (2 - p) - a := by
  rw [bregmanMassProfile_def, Real.zero_rpow hp.ne', Real.one_rpow, sub_zero, zero_sub,
    one_div, Real.inv_rpow ha.le, Real.rpow_sub ha, Real.rpow_two]
  field_simp [ha.ne', (Real.rpow_pos_of_pos ha p).ne']
  ring

/-- Block-mass profile of $u \mapsto -u^p$ for $p > 0$: $h_{-u^p}(a) = a - a^{2 - p}$ for
$a > 0$. -/
theorem bregmanMassProfile_neg_rpow {p : ℝ} (hp : 0 < p) {a : ℝ} (ha : 0 < a) :
    bregmanMassProfile (fun u : ℝ ↦ -(u ^ p)) a = a - a ^ (2 - p) := by
  rw [bregmanMassProfile_def, Real.zero_rpow hp.ne', Real.one_rpow, neg_zero, sub_zero, zero_sub,
    neg_neg, one_div, Real.inv_rpow ha.le, Real.rpow_sub ha, Real.rpow_two]
  field_simp [ha.ne', (Real.rpow_pos_of_pos ha p).ne']
  ring

/-- Block-mass profile of $u \mapsto (\sqrt{u} - 1)^2$:
$h(a) = 2 (a - a^{3/2})$ for $a > 0$. -/
theorem bregmanMassProfile_sqrt_sub_one_sq {a : ℝ} (ha : 0 < a) :
    bregmanMassProfile (fun u : ℝ ↦ (Real.sqrt u - 1) ^ 2) a = 2 * (a - a ^ ((3 : ℝ) / 2)) := by
  rw [bregmanMassProfile_def, Real.sqrt_zero, Real.sqrt_one]
  have h1 : (Real.sqrt (1 / a) - 1) ^ 2 = 1 / a - 2 * a ^ (-(1 : ℝ) / 2) + 1 := by
    rw [sub_sq, Real.sq_sqrt (one_div_nonneg.mpr ha.le), one_div, Real.sqrt_inv,
      Real.sqrt_eq_rpow, ← Real.rpow_neg ha.le]
    have hneg : -((1 : ℝ) / 2) = -(1 : ℝ) / 2 := by ring
    rw [hneg]
    ring
  rw [h1]
  have hpow : a ^ 2 * a ^ (-(1 : ℝ) / 2) = a ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add ha]
    norm_num
  calc
    a ^ 2 * (1 / a - 2 * a ^ (-(1 : ℝ) / 2) + 1 - (0 - 1) ^ 2) + a * ((0 - 1) ^ 2 - (1 - 1) ^ 2)
        = a ^ 2 * (1 / a) - 2 * (a ^ 2 * a ^ (-(1 : ℝ) / 2)) + a := by ring
    _ = a - 2 * a ^ ((3 : ℝ) / 2) + a := by
          rw [hpow]
          field_simp [ha.ne']
    _ = 2 * (a - a ^ ((3 : ℝ) / 2)) := by ring

private lemma Ioc_zero_one_subset_Ici_zero : Ioc (0 : ℝ) 1 ⊆ Ici 0 :=
  fun _ ha ↦ le_of_lt ha.1

/-- The block-mass profile of $u \mapsto u \log u$ is concave on $(0, 1]$. -/
theorem concaveOn_bregmanMassProfile_mul_log :
    ConcaveOn ℝ (Ioc 0 1) (bregmanMassProfile (fun u : ℝ ↦ u * Real.log u)) := by
  have hbase : ConcaveOn ℝ (Ioc 0 1) (fun a : ℝ ↦ -a * Real.log a) := by
    have h := (Real.strictConvexOn_mul_log.convexOn.subset Ioc_zero_one_subset_Ici_zero
      (convex_Ioc 0 1)).neg
    refine h.congr fun a _ ↦ ?_
    change -(a * Real.log a) = -a * Real.log a
    ring
  exact hbase.congr fun a _ ↦ (bregmanMassProfile_mul_log a).symm

/-- The block-mass profile of `klGen` is concave on $(0, 1]$. -/
theorem concaveOn_bregmanMassProfile_klGen :
    ConcaveOn ℝ (Ioc 0 1) (bregmanMassProfile klGen) := by
  refine concaveOn_bregmanMassProfile_mul_log.congr fun a _ ↦ ?_
  rw [bregmanMassProfile_mul_log a, bregmanMassProfile_klGen a]

/-- For $1 < p < 2$, the block-mass profile of $u \mapsto u^p$ is concave on $(0, 1]$. -/
theorem concaveOn_bregmanMassProfile_rpow {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    ConcaveOn ℝ (Ioc 0 1) (bregmanMassProfile (fun u : ℝ ↦ u ^ p)) := by
  have hq0 : 0 < 2 - p := by linarith
  have hq1 : 2 - p < 1 := by linarith
  have hpow : ConcaveOn ℝ (Ioc 0 1) (fun a : ℝ ↦ a ^ (2 - p)) :=
    (Real.concaveOn_rpow hq0.le hq1.le).subset Ioc_zero_one_subset_Ici_zero (convex_Ioc 0 1)
  have hlin : ConcaveOn ℝ (Ioc 0 1) (fun a : ℝ ↦ -a) :=
    (convexOn_id (convex_Ioc 0 1)).neg
  have hsum : ConcaveOn ℝ (Ioc 0 1) (fun a : ℝ ↦ a ^ (2 - p) - a) := by
    refine (hpow.add hlin).congr fun a _ ↦ ?_
    change a ^ (2 - p) + -a = a ^ (2 - p) - a
    ring
  exact hsum.congr fun a ha ↦ (bregmanMassProfile_rpow (by linarith) ha.1).symm

/-- For $0 < p < 1$, the block-mass profile of $u \mapsto -u^p$ is concave on $(0, 1]$. -/
theorem concaveOn_bregmanMassProfile_neg_rpow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ConcaveOn ℝ (Ioc 0 1) (bregmanMassProfile (fun u : ℝ ↦ -(u ^ p))) := by
  have hq : 1 < 2 - p := by linarith
  have hpow : ConcaveOn ℝ (Ioc 0 1) (fun a : ℝ ↦ -(a ^ (2 - p))) :=
    ((strictConvexOn_rpow hq).convexOn.subset Ioc_zero_one_subset_Ici_zero (convex_Ioc 0 1)).neg
  have hsum : ConcaveOn ℝ (Ioc 0 1) (fun a : ℝ ↦ a - a ^ (2 - p)) := by
    refine ((concaveOn_id (convex_Ioc 0 1)).add hpow).congr fun a _ ↦ ?_
    change a + -(a ^ (2 - p)) = a - a ^ (2 - p)
    ring
  exact hsum.congr fun a ha ↦ (bregmanMassProfile_neg_rpow hp0 ha.1).symm

/-- The block-mass profile of the Hellinger generator $u \mapsto (\sqrt{u} - 1)^2$ is concave
on $(0, 1]$. -/
theorem concaveOn_bregmanMassProfile_sqrt_sub_one_sq :
    ConcaveOn ℝ (Ioc 0 1) (bregmanMassProfile (fun u : ℝ ↦ (Real.sqrt u - 1) ^ 2)) := by
  have hq : (1 : ℝ) < (3 : ℝ) / 2 := by norm_num
  have hpow : ConcaveOn ℝ (Ioc 0 1) (fun a : ℝ ↦ -(a ^ ((3 : ℝ) / 2))) :=
    ((strictConvexOn_rpow hq).convexOn.subset Ioc_zero_one_subset_Ici_zero (convex_Ioc 0 1)).neg
  have hdiff : ConcaveOn ℝ (Ioc 0 1) (fun a : ℝ ↦ a - a ^ ((3 : ℝ) / 2)) := by
    refine ((concaveOn_id (convex_Ioc 0 1)).add hpow).congr fun a _ ↦ ?_
    change a + -(a ^ ((3 : ℝ) / 2)) = a - a ^ ((3 : ℝ) / 2)
    ring
  have hbase : ConcaveOn ℝ (Ioc 0 1) (fun a : ℝ ↦ 2 * (a - a ^ ((3 : ℝ) / 2))) :=
    hdiff.smul (by norm_num : (0 : ℝ) ≤ 2)
  exact hbase.congr fun a ha ↦ (bregmanMassProfile_sqrt_sub_one_sq ha.1).symm

/-- For $p > 2$, the block-mass profile of $u \mapsto u^p$ is strictly convex on $(0, 1]$. -/
theorem strictConvexOn_bregmanMassProfile_rpow {p : ℝ} (hp : 2 < p) :
    StrictConvexOn ℝ (Ioc 0 1) (bregmanMassProfile (fun u : ℝ ↦ u ^ p)) := by
  have hpow : StrictConvexOn ℝ (Ioc 0 1) (fun a : ℝ ↦ a ^ (2 - p)) := by
    refine strictConvexOn_of_deriv2_pos (convex_Ioc 0 1) ?_ ?_
    · exact continuousOn_id.rpow_const fun _ ha ↦ Or.inl ha.1.ne'
    · intro x hx
      rw [interior_Ioc] at hx
      have hxpos : 0 < x := hx.1
      have hderiv1 : deriv (fun a : ℝ ↦ a ^ (2 - p)) =ᶠ[𝓝 x]
          fun a ↦ (2 - p) * a ^ (1 - p) := by
        filter_upwards [isOpen_Ioi.mem_nhds hxpos] with a ha
        have hd := Real.hasDerivAt_rpow_const (x := a) (p := 2 - p) (Or.inl ha.ne')
        have he : 2 - p - 1 = 1 - p := by ring
        rw [he] at hd
        exact hd.deriv
      have hderiv2 : deriv (deriv (fun a : ℝ ↦ a ^ (2 - p))) x =
          (2 - p) * ((1 - p) * x ^ (-p)) := by
        rw [hderiv1.deriv_eq]
        have hd := (Real.hasDerivAt_rpow_const (x := x) (p := 1 - p)
          (Or.inl hxpos.ne')).const_mul (2 - p)
        have he : 1 - p - 1 = -p := by ring
        rw [he] at hd
        exact hd.deriv
      change 0 < deriv (deriv (fun a : ℝ ↦ a ^ (2 - p))) x
      rw [hderiv2]
      have h1 : 0 < (2 - p) * (1 - p) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      have h2 : 0 < x ^ (-p) := Real.rpow_pos_of_pos hxpos (-p)
      nlinarith
  have hlin : ConvexOn ℝ (Ioc 0 1) (fun a : ℝ ↦ -a) :=
    (concaveOn_id (convex_Ioc 0 1)).neg
  have hsum : StrictConvexOn ℝ (Ioc 0 1) (fun a : ℝ ↦ a ^ (2 - p) - a) := by
    refine (hpow.add_convexOn hlin).congr fun a _ ↦ ?_
    change a ^ (2 - p) + -a = a ^ (2 - p) - a
    ring
  exact hsum.congr fun a ha ↦ (bregmanMassProfile_rpow (by linarith) ha.1).symm

end MassProfileEvaluations

end PaperLib.InformationTheory
