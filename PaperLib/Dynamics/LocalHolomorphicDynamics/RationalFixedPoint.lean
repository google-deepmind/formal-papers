module

public import PaperLib.Analysis.Nevanlinna.RationalFunction
public import PaperLib.Dynamics.Complex.Multiplier.Defs
public import PaperLib.Dynamics.LocalHolomorphicDynamics.HolomorphicIndex
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.RiemannSurface.SphereMap
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Residue.Theorem
import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

/-!
# The Holomorphic Fixed-Point Index on the Riemann Sphere and Julia's Lemma

This module extends `Dynamics.holomorphicFixedPtIndex` from complex polynomials to rational
functions $R \in \mathbb{C}(X)$ acting as holomorphic endomorphisms $f \colon \widehat{\mathbb{C}}
\to \widehat{\mathbb{C}}$ of the Riemann sphere `OnePoint ℂ` via
`TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv`, under standard Lean axioms.

## Main declarations

- `RatFunc.sphereDegree`, `RatFunc.finiteFixedPoints`, `RatFunc.sphereFixedPoints`: projective
  degree, finite fixed-point finset, and Riemann sphere fixed-point finset.
- `Dynamics.sphereMultiplier`, `Dynamics.rationalFixedPtIndex`: multiplier and holomorphic
  fixed-point index on `OnePoint ℂ` at finite points and at $\infty$.
- `Dynamics.sum_rationalFixedPtIndex_eq_one`: the global rational fixed-point index formula
  $\sum_{x \in \mathrm{Fix}(R)} \iota(R, x) = 1$ for every $R \ne X$.
- `Dynamics.card_sphereFixedPoints_eq_sphereDegree_add_one`: cardinality $\deg(R) + 1$ when all
  fixed points are simple and $\deg(R) \ge 2$.
- `Dynamics.exists_isRepellingFixedPt_or_multiplier_eq_one_of_ratFunc`: Julia's lemma (1918),
  showing every rational map of degree at least $2$ has a fixed point on `OnePoint ℂ` that is
  either repelling ($\lVert \mu \rVert > 1$) or has multiplier $1$, together with its affine
  specialization.

## References

* Rod Halburd, Risto Korhonen, Yan Liu, Techheang Meng, *On the extension of analytic solutions
  of first-order difference equations*, arXiv:2502.03955 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Filter Topology Metric Complex OnePoint
open scoped Manifold Polynomial Real

namespace RatFunc

section SphereDegreeAndFixedPoints

/-- The degree $\deg(R) := \max(\deg P, \deg Q)$ of a rational function $R = P / Q$ as a
morphism of the projective line. -/
noncomputable def sphereDegree {𝕜 : Type*} [Field 𝕜] (R : RatFunc 𝕜) : ℕ :=
  max R.num.natDegree R.denom.natDegree

/-- Definitional equality expanding `RatFunc.sphereDegree R`. -/
theorem sphereDegree_def {𝕜 : Type*} [Field 𝕜] (R : RatFunc 𝕜) :
    R.sphereDegree = max R.num.natDegree R.denom.natDegree := by rfl

/-- The zero rational function has sphere degree `0`. -/
@[simp, grind =] theorem sphereDegree_zero {𝕜 : Type*} [Field 𝕜] :
    (0 : RatFunc 𝕜).sphereDegree = 0 := by simp [sphereDegree_def]

/-- The unit rational function has sphere degree `0`. -/
@[simp, grind =] theorem sphereDegree_one {𝕜 : Type*} [Field 𝕜] :
    (1 : RatFunc 𝕜).sphereDegree = 0 := by simp [sphereDegree_def]

/-- Constant rational functions `RatFunc.C c` have sphere degree `0`. -/
@[simp, grind =] theorem sphereDegree_C {𝕜 : Type*} [Field 𝕜] (c : 𝕜) :
    (RatFunc.C c).sphereDegree = 0 := by simp [sphereDegree_def]

/-- The coordinate rational function `RatFunc.X` has sphere degree `1`. -/
@[simp, grind =] theorem sphereDegree_X {𝕜 : Type*} [Field 𝕜] :
    (RatFunc.X : RatFunc 𝕜).sphereDegree = 1 := by simp [sphereDegree_def]

/-- A polynomial embedded into `RatFunc 𝕜` has sphere degree equal to `p.natDegree`. -/
@[simp, grind =] theorem sphereDegree_algebraMap {𝕜 : Type*} [Field 𝕜] (p : 𝕜[X]) :
    (algebraMap 𝕜[X] (RatFunc 𝕜) p).sphereDegree = p.natDegree := by simp [sphereDegree_def]

/-- A rational function has sphere degree `0` if and only if it is constant. -/
theorem sphereDegree_eq_zero_iff {𝕜 : Type*} [Field 𝕜] (R : RatFunc 𝕜) :
    R.sphereDegree = 0 ↔ ∃ c : 𝕜, R = RatFunc.C c := by
  rw [sphereDegree_def, Nat.max_eq_zero_iff, RatFunc.eq_C_iff]

/-- A rational function of sphere degree at least `1` is not constant. -/
theorem ne_C_of_one_le_sphereDegree {𝕜 : Type*} [Field 𝕜] {R : RatFunc 𝕜}
    (hdeg : 1 ≤ R.sphereDegree) (c : 𝕜) : R ≠ RatFunc.C c := fun hc ↦ by
  have h0 : R.sphereDegree = 0 := (sphereDegree_eq_zero_iff R).mpr ⟨c, hc⟩
  omega

/-- A rational function of sphere degree at least `2` is distinct from `RatFunc.X`. -/
theorem ne_X_of_two_le_sphereDegree {𝕜 : Type*} [Field 𝕜] {R : RatFunc 𝕜}
    (hdeg : 2 ≤ R.sphereDegree) : R ≠ RatFunc.X := by
  rintro rfl
  rw [sphereDegree_X] at hdeg
  omega

/-- The finite fixed-point finset of $R = P / Q$, given by the distinct roots of $X Q - P$. -/
noncomputable def finiteFixedPoints {𝕜 : Type*} [Field 𝕜] (R : RatFunc 𝕜) : Finset 𝕜 := by
  classical
  exact (Polynomial.X * R.denom - R.num).roots.toFinset

/-- Definitional equality expanding `RatFunc.finiteFixedPoints R`. -/
theorem finiteFixedPoints_def {𝕜 : Type*} [Field 𝕜] (R : RatFunc 𝕜) :
    R.finiteFixedPoints =
      @Multiset.toFinset 𝕜 (Classical.decEq 𝕜) (Polynomial.X * R.denom - R.num).roots := by rfl

private lemma fixedPoly_ne_zero {𝕜 : Type*} [Field 𝕜] {R : RatFunc 𝕜} (hR : R ≠ RatFunc.X) :
    Polynomial.X * R.denom - R.num ≠ 0 := fun h0 ↦ by
  have hmap := congrArg (algebraMap 𝕜[X] (RatFunc 𝕜)) (sub_eq_zero.mp h0)
  rw [map_mul, RatFunc.algebraMap_X] at hmap
  have hden := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero R)
  apply hR
  rw [← RatFunc.num_div_denom R, ← hmap, mul_div_cancel_right₀ _ hden]

private lemma not_num_and_denom_eval_eq_zero {𝕜 : Type*} [Field 𝕜] (R : RatFunc 𝕜) (z : 𝕜) :
    ¬ (R.num.eval z = 0 ∧ R.denom.eval z = 0) := by
  rintro ⟨hn, hd⟩
  obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom R
  have hev := congrArg (Polynomial.eval z) hab
  simp [hn, hd] at hev

/-- The reduced denominator `R.denom` never vanishes at a member of `R.finiteFixedPoints`. -/
theorem denom_eval_ne_zero_of_mem_finiteFixedPoints {𝕜 : Type*} [Field 𝕜] {R : RatFunc 𝕜}
    {z : 𝕜} (hz : z ∈ R.finiteFixedPoints) : R.denom.eval z ≠ 0 := by
  intro hdz
  rw [finiteFixedPoints_def, @Multiset.mem_toFinset 𝕜 (Classical.decEq 𝕜)] at hz
  have hroot := (Polynomial.mem_roots'.mp hz).2
  simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    hdz, mul_zero, zero_sub, neg_eq_zero] at hroot
  exact not_num_and_denom_eval_eq_zero R z ⟨hroot, hdz⟩

/-- When $R \ne X$, $z \in \mathrm{Fix}_{\mathbb{C}}(R)$ if and only if $z Q(z) = P(z)$. -/
@[simp, grind =] theorem mem_finiteFixedPoints_iff {𝕜 : Type*} [Field 𝕜] {R : RatFunc 𝕜}
    (hR : R ≠ RatFunc.X) {z : 𝕜} :
    z ∈ R.finiteFixedPoints ↔ z * R.denom.eval z = R.num.eval z := by
  rw [finiteFixedPoints_def, @Multiset.mem_toFinset 𝕜 (Classical.decEq 𝕜),
    Polynomial.mem_roots (fixedPoly_ne_zero hR), Polynomial.IsRoot.def, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_X, sub_eq_zero]

/-- At any finite point $z \in \mathbb{C}$ where `R.denom.eval z ≠ 0`, `ratFuncEquiv R` agrees
with `ValueDistribution.evalRatFunc R z`. -/
theorem ratFuncEquiv_coe_eq_coe {R : RatFunc ℂ} {z : ℂ} (hz : R.denom.eval z ≠ 0) :
    TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (z : OnePoint ℂ) =
      ↑(ValueDistribution.evalRatFunc R z) := by
  rw [TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv_apply_coe R hz,
    ValueDistribution.evalRatFunc_def, RatFunc.eval, Polynomial.eval₂_id, Polynomial.eval₂_id]

/-- A finite point $z \in \mathbb{C}$ is a pole of `ratFuncEquiv R` if and only if
`R.denom.eval z = 0`. -/
theorem ratFuncEquiv_coe_eq_infty_iff (R : RatFunc ℂ) (z : ℂ) :
    TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (z : OnePoint ℂ) = ∞ ↔
      R.denom.eval z = 0 := by
  refine ⟨fun hinf ↦ ?_, fun hdz ↦ ?_⟩
  · by_contra hne
    exact OnePoint.coe_ne_infty _ ((ratFuncEquiv_coe_eq_coe hne).symm.trans hinf)
  · by_contra hne
    obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.mp hne
    have hmul : R * algebraMap ℂ[X] (RatFunc ℂ) R.denom = algebraMap ℂ[X] (RatFunc ℂ) R.num := by
      conv_lhs => arg 1; rw [← RatFunc.num_div_denom R]
      exact div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero R))
    have hmap := congrArg TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv hmul
    rw [map_mul, TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv_algebraMap,
      TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv_algebraMap] at hmap
    have hev := congrArg (fun g ↦ g (z : OnePoint ℂ)) hmap
    rw [TauCeti.RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe hc.symm
        (TauCeti.RiemannSurface.MeromorphicFunction.aeval_coordinate_apply_coe R.denom z),
      TauCeti.RiemannSurface.MeromorphicFunction.aeval_coordinate_apply_coe R.num z,
      hdz, mul_zero] at hev
    exact not_num_and_denom_eval_eq_zero R z ⟨(OnePoint.coe_injective hev).symm, hdz⟩

/-- When $R \ne X$, $z \in \mathbb{C}$ lies in `R.finiteFixedPoints` if and only if
`(z : OnePoint ℂ)` is fixed by `ratFuncEquiv R`. -/
theorem mem_finiteFixedPoints_iff_ratFuncEquiv {R : RatFunc ℂ} (hR : R ≠ RatFunc.X) {z : ℂ} :
    z ∈ R.finiteFixedPoints ↔
      TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (z : OnePoint ℂ) =
        (z : OnePoint ℂ) := by
  rw [mem_finiteFixedPoints_iff hR]
  refine ⟨fun heq ↦ ?_, fun hfix ↦ ?_⟩
  · have hdz : R.denom.eval z ≠ 0 := fun hd0 ↦
      not_num_and_denom_eval_eq_zero R z ⟨by simpa [hd0] using heq.symm, hd0⟩
    rw [ratFuncEquiv_coe_eq_coe hdz, ValueDistribution.evalRatFunc_def]
    exact congrArg ((↑) : ℂ → OnePoint ℂ) ((div_eq_iff hdz).mpr heq.symm)
  · have hne : TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (z : OnePoint ℂ) ≠ ∞ :=
      hfix.symm ▸ OnePoint.coe_ne_infty z
    have hdz : R.denom.eval z ≠ 0 := (ratFuncEquiv_coe_eq_infty_iff R z).not.mp hne
    rw [ratFuncEquiv_coe_eq_coe hdz, ValueDistribution.evalRatFunc_def] at hfix
    exact ((div_eq_iff hdz).mp (OnePoint.coe_injective hfix)).symm

private lemma eventually_inv_eval_ne_zero {p : ℂ[X]} (hp : p ≠ 0) :
    ∀ᶠ w : ℂ in 𝓝[≠] 0, p.eval w⁻¹ ≠ 0 := by
  obtain ⟨M, hM⟩ := p.roots.toFinset.finite_toSet.isBounded.subset_ball (0 : ℂ)
  set M₀ : ℝ := max M 1
  have hM₀ : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (inv_pos.mpr hM₀)),
    self_mem_nhdsWithin] with w hw hw0 h0
  have hnorm_inv : M₀ < ‖w⁻¹‖ := by
    rw [norm_inv]
    exact lt_inv_of_lt_inv₀ (norm_pos_iff.mpr hw0) (by simpa using hw)
  have hball : ‖w⁻¹‖ < M := by
    simpa using hM (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr h0))
  linarith [le_max_left M 1]

private lemma eval_reflect_mul_inv_pow (p : ℂ[X]) {d : ℕ} (hd : p.natDegree ≤ d)
    {w : ℂ} (hw : w ≠ 0) :
    (p.reflect d).eval w * (w⁻¹) ^ d = p.eval w⁻¹ := by
  let _ : Invertible (w⁻¹ : ℂ) := invertibleOfNonzero (inv_ne_zero hw)
  simpa [invOf_eq_inv] using Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) w⁻¹ d p hd

private lemma reflect_div_reflect (p q : ℂ[X]) {d : ℕ} (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ d) {w : ℂ} (hw : w ≠ 0) :
    (p.reflect d).eval w / (q.reflect d).eval w = p.eval w⁻¹ / q.eval w⁻¹ := by
  rw [← eval_reflect_mul_inv_pow p hp hw, ← eval_reflect_mul_inv_pow q hq hw,
    mul_div_mul_right _ _ (pow_ne_zero d (inv_ne_zero hw))]

private lemma reflect_div_reflect_sphereDegree (p q : ℂ[X]) {R : RatFunc ℂ}
    (hp : p.natDegree ≤ R.sphereDegree) (hq : q.natDegree ≤ R.sphereDegree)
    {w : ℂ} (hw : w ≠ 0) :
    (p.reflect R.sphereDegree).eval w / (q.reflect R.sphereDegree).eval w =
      p.eval w⁻¹ / q.eval w⁻¹ :=
  reflect_div_reflect p q hp hq hw

private lemma eval_reflect_at_zero (p : ℂ[X]) (d : ℕ) : (p.reflect d).eval 0 = p.coeff d := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect, Polynomial.revAt_zero]

private lemma deriv_eval_reflect_at_zero (p : ℂ[X]) {d : ℕ} (hd : 1 ≤ d) :
    (p.reflect d).derivative.eval 0 = p.coeff (d - 1) := by
  simp [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative,
    Polynomial.coeff_reflect, Polynomial.revAt_le hd]

private lemma ratFuncEquiv_invChart_symm_eventuallyEq_le (R : RatFunc ℂ) :
    ∀ᶠ w : ℂ in 𝓝[≠] 0,
      TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (OnePoint.invChart.symm w) =
        ↑((R.num.reflect R.sphereDegree).eval w / (R.denom.reflect R.sphereDegree).eval w) := by
  filter_upwards [eventually_inv_eval_ne_zero (RatFunc.denom_ne_zero R),
    self_mem_nhdsWithin] with w hdw hw0
  rw [OnePoint.invChart_symm_of_ne_zero hw0, ratFuncEquiv_coe_eq_coe hdw,
    ValueDistribution.evalRatFunc_def,
    reflect_div_reflect_sphereDegree R.num R.denom
      (R.sphereDegree_def ▸ le_max_left _ _) (R.sphereDegree_def ▸ le_max_right _ _) hw0]

/-- When $\deg(R.\mathrm{num}) \le \deg(R.\mathrm{denom})$, `ratFuncEquiv R` sends $\infty$ to the
finite ratio of leading coefficients `R.num.coeff R.denom.natDegree`. -/
theorem ratFuncEquiv_infty_eq_coe_of_le {R : RatFunc ℂ}
    (hle : R.num.natDegree ≤ R.denom.natDegree) :
    TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R ∞ =
      ↑(R.num.coeff R.denom.natDegree) := by
  set f := TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R
  set d := R.sphereDegree
  have hd_eq : R.sphereDegree = R.denom.natDegree := by rw [sphereDegree_def, max_eq_right hle]
  have hden0 : (R.denom.reflect d).eval 0 = 1 := by
    rw [eval_reflect_at_zero]
    change R.denom.coeff R.sphereDegree = 1
    rw [hd_eq, ← Polynomial.leadingCoeff]
    exact R.monic_denom.leadingCoeff
  have hg_an : AnalyticAt ℂ
      (fun w : ℂ ↦ (R.num.reflect d).eval w / (R.denom.reflect d).eval w) 0 :=
    ((R.num.reflect d).differentiable.analyticAt 0).div
      ((R.denom.reflect d).differentiable.analyticAt 0) (by rw [hden0]; exact one_ne_zero)
  have heq := tendsto_nhds_unique_of_eventuallyEq
    ((f.continuous.continuousAt.comp
      OnePoint.contMDiff_invChart_symm.continuous.continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds)
    ((OnePoint.continuous_coe.continuousAt.comp hg_an.continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds)
    (ratFuncEquiv_invChart_symm_eventuallyEq_le R)
  dsimp only [Function.comp_apply] at heq
  rw [OnePoint.invChart_symm_zero, hden0, div_one, eval_reflect_at_zero] at heq
  change f ∞ = ↑(R.num.coeff R.sphereDegree) at heq
  rwa [hd_eq] at heq

private lemma invChart_reflect_data {R : RatFunc ℂ} (hlt : R.denom.natDegree < R.num.natDegree) :
    R.num ≠ 0 ∧ (R.num.reflect R.sphereDegree).eval 0 ≠ 0 ∧
      (R.denom.reflect R.sphereDegree).eval 0 = 0 ∧
      AnalyticAt ℂ
        (fun w : ℂ ↦ (R.denom.reflect R.sphereDegree).eval w /
          (R.num.reflect R.sphereDegree).eval w) 0 := by
  have hd_eq : R.sphereDegree = R.num.natDegree := by rw [sphereDegree_def, max_eq_left hlt.le]
  have hnum_ne : R.num ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hlt; omega
  have hP0 : (R.num.reflect R.sphereDegree).eval 0 ≠ 0 := by
    rw [eval_reflect_at_zero, hd_eq]
    exact Polynomial.leadingCoeff_ne_zero.mpr hnum_ne
  have hQ0 : (R.denom.reflect R.sphereDegree).eval 0 = 0 := by
    rw [eval_reflect_at_zero, hd_eq]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
  have han : AnalyticAt ℂ
      (fun w : ℂ ↦ (R.denom.reflect R.sphereDegree).eval w /
        (R.num.reflect R.sphereDegree).eval w) 0 :=
    ((R.denom.reflect R.sphereDegree).differentiable.analyticAt 0).div
      ((R.num.reflect R.sphereDegree).differentiable.analyticAt 0) hP0
  exact ⟨hnum_ne, hP0, hQ0, han⟩

private lemma ratFuncEquiv_infty_eq_infty_and_chart_nhds {R : RatFunc ℂ}
    (hlt : R.denom.natDegree < R.num.natDegree) :
    TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R ∞ = ∞ ∧
      (fun w : ℂ ↦ OnePoint.invChart
        (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (OnePoint.invChart.symm w)))
        =ᶠ[𝓝 0]
      fun w : ℂ ↦
        (R.denom.reflect R.sphereDegree).eval w / (R.num.reflect R.sphereDegree).eval w := by
  set f := TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R
  obtain ⟨hnum_ne, _, hQ0, hφ_an⟩ := invChart_reflect_data hlt
  have hev_ne : ∀ᶠ w : ℂ in 𝓝[≠] 0,
      f (OnePoint.invChart.symm w) =
        OnePoint.invChart.symm
          ((R.denom.reflect R.sphereDegree).eval w /
            (R.num.reflect R.sphereDegree).eval w) := by
    filter_upwards [eventually_inv_eval_ne_zero (RatFunc.denom_ne_zero R),
      eventually_inv_eval_ne_zero hnum_ne, self_mem_nhdsWithin] with w hdw hnw hw0
    have hquot_ne :
        (R.denom.reflect R.sphereDegree).eval w / (R.num.reflect R.sphereDegree).eval w ≠ 0 := by
      rw [reflect_div_reflect_sphereDegree R.denom R.num
        (R.sphereDegree_def ▸ le_max_right _ _) (R.sphereDegree_def ▸ le_max_left _ _) hw0]
      exact div_ne_zero hdw hnw
    rw [OnePoint.invChart_symm_of_ne_zero hw0, ratFuncEquiv_coe_eq_coe hdw,
      ValueDistribution.evalRatFunc_def, OnePoint.invChart_symm_of_ne_zero hquot_ne,
      reflect_div_reflect_sphereDegree R.denom R.num
        (R.sphereDegree_def ▸ le_max_right _ _) (R.sphereDegree_def ▸ le_max_left _ _) hw0,
      inv_div]
  have h0_eq : f ∞ = ∞ := by
    have heq := tendsto_nhds_unique_of_eventuallyEq
      ((f.continuous.continuousAt.comp
        OnePoint.contMDiff_invChart_symm.continuous.continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds)
      ((OnePoint.contMDiff_invChart_symm.continuous.continuousAt.comp
        hφ_an.continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
      hev_ne
    simpa [OnePoint.invChart_symm_zero, hQ0, zero_div] using heq
  refine ⟨h0_eq, ?_⟩
  rw [eventually_nhdsWithin_iff] at hev_ne
  filter_upwards [hev_ne] with w hw
  rcases eq_or_ne w 0 with rfl | hw0
  · simp [OnePoint.invChart_symm_zero, h0_eq, hQ0]
  · rw [hw hw0, OnePoint.invChart.right_inv (by simp)]

private lemma invChart_ratFuncEquiv_invChart_symm_eventuallyEq {R : RatFunc ℂ}
    (hlt : R.denom.natDegree < R.num.natDegree) :
    (fun w : ℂ ↦ OnePoint.invChart
      (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (OnePoint.invChart.symm w)))
      =ᶠ[𝓝 0]
      fun w : ℂ ↦
        (R.denom.reflect R.sphereDegree).eval w / (R.num.reflect R.sphereDegree).eval w :=
  (ratFuncEquiv_infty_eq_infty_and_chart_nhds hlt).2

/-- The point at infinity $\infty$ is fixed by `ratFuncEquiv R` if and only if
`R.denom.natDegree < R.num.natDegree`. -/
theorem ratFuncEquiv_infty_eq_infty_iff (R : RatFunc ℂ) :
    TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R ∞ = ∞ ↔
      R.denom.natDegree < R.num.natDegree := by
  refine ⟨fun hinf ↦ ?_, fun hlt ↦ (ratFuncEquiv_infty_eq_infty_and_chart_nhds hlt).1⟩
  by_contra hle
  exact OnePoint.coe_ne_infty _
    ((ratFuncEquiv_infty_eq_coe_of_le (not_lt.mp hle)).symm.trans hinf)

/-- The finite set of all fixed points of `ratFuncEquiv R` on the Riemann sphere `OnePoint ℂ`
(when $R \ne X$). -/
noncomputable def sphereFixedPoints (R : RatFunc ℂ) : Finset (OnePoint ℂ) := by
  classical
  exact R.finiteFixedPoints.image ((↑) : ℂ → OnePoint ℂ) ∪
    if TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R ∞ = ∞ then {∞} else ∅

/-- Definitional equality expanding `RatFunc.sphereFixedPoints R`. -/
theorem sphereFixedPoints_def (R : RatFunc ℂ) :
    R.sphereFixedPoints =
      let _ := Classical.decEq (OnePoint ℂ)
      R.finiteFixedPoints.image ((↑) : ℂ → OnePoint ℂ) ∪
        if TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R ∞ = ∞ then {∞} else ∅ := by
  rfl

/-- Membership of a finite point `(z : OnePoint ℂ)` in `R.sphereFixedPoints`. -/
@[simp, grind =] theorem coe_mem_sphereFixedPoints_iff (R : RatFunc ℂ) (z : ℂ) :
    (z : OnePoint ℂ) ∈ R.sphereFixedPoints ↔ z ∈ R.finiteFixedPoints := by
  classical
  rw [sphereFixedPoints_def, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨w, hw, hwz⟩ | hinf)
    · rwa [← OnePoint.coe_injective hwz]
    · split_ifs at hinf
      · exact absurd (Finset.mem_singleton.mp hinf) (OnePoint.coe_ne_infty z)
      · exact False.elim (Finset.notMem_empty _ hinf)
  · intro hz
    exact Or.inl ⟨z, hz, rfl⟩

/-- Membership of `∞` in `R.sphereFixedPoints`. -/
@[simp, grind =] theorem infty_mem_sphereFixedPoints_iff (R : RatFunc ℂ) :
    (∞ : OnePoint ℂ) ∈ R.sphereFixedPoints ↔
      TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R ∞ = ∞ := by
  classical
  rw [sphereFixedPoints_def, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨w, _, hw⟩ | hinf)
    · exact absurd hw (OnePoint.coe_ne_infty w)
    · split_ifs at hinf with h
      · exact h
      · exact False.elim (Finset.notMem_empty _ hinf)
  · intro hinf
    exact Or.inr (by simp [hinf])

/-- When $R \ne X$, a point $x \in \widehat{\mathbb{C}}$ lies in `R.sphereFixedPoints` if and
only if it is fixed by `ratFuncEquiv R`. -/
@[simp, grind =] theorem mem_sphereFixedPoints_iff {R : RatFunc ℂ} (hR : R ≠ RatFunc.X)
    {x : OnePoint ℂ} :
    x ∈ R.sphereFixedPoints ↔
      TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R x = x := by
  induction x using OnePoint.rec with
  | infty => exact infty_mem_sphereFixedPoints_iff R
  | coe z => rw [coe_mem_sphereFixedPoints_iff, mem_finiteFixedPoints_iff_ratFuncEquiv hR]

/-- For $R \in \mathbb{C}(X)$ of sphere degree at least $2$, $x \in \mathrm{Fix}(R)$ if and only
if `ratFuncEquiv R x = x`. -/
theorem mem_sphereFixedPoints_iff_of_two_le_sphereDegree {R : RatFunc ℂ}
    (hdeg : 2 ≤ R.sphereDegree) {x : OnePoint ℂ} :
    x ∈ R.sphereFixedPoints ↔
      TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R x = x :=
  mem_sphereFixedPoints_iff (ne_X_of_two_le_sphereDegree hdeg)

/-- When $\infty$ is fixed by `ratFuncEquiv R`, `R.sphereFixedPoints` has cardinality
`R.finiteFixedPoints.card + 1`. -/
theorem card_sphereFixedPoints_of_infty_eq_infty {R : RatFunc ℂ}
    (hinf : TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R ∞ = ∞) :
    R.sphereFixedPoints.card = R.finiteFixedPoints.card + 1 := by
  classical
  simp only [sphereFixedPoints_def, hinf, ite_true]
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ OnePoint.coe_injective, Finset.card_singleton]
  · rw [Finset.disjoint_singleton_right, Finset.mem_image]
    rintro ⟨z, _, hz⟩
    exact OnePoint.coe_ne_infty z hz

/-- When $\infty$ is not fixed by `ratFuncEquiv R`, `R.sphereFixedPoints` has the same
cardinality as `R.finiteFixedPoints`. -/
theorem card_sphereFixedPoints_of_infty_ne_infty {R : RatFunc ℂ}
    (hinf : TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R ∞ ≠ ∞) :
    R.sphereFixedPoints.card = R.finiteFixedPoints.card := by
  classical
  simp only [sphereFixedPoints_def, hinf, ite_false, Finset.union_empty,
    Finset.card_image_of_injective _ OnePoint.coe_injective]

/-- When $\infty$ is fixed by `ratFuncEquiv R`, a sum over `R.sphereFixedPoints` splits into the
sum over `R.finiteFixedPoints` plus the value at $\infty$. -/
theorem sum_sphereFixedPoints_of_infty_eq_infty {R : RatFunc ℂ}
    (hinf : TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R ∞ = ∞)
    (g : OnePoint ℂ → ℂ) :
    (∑ x ∈ R.sphereFixedPoints, g x) =
      (∑ z ∈ R.finiteFixedPoints, g (z : OnePoint ℂ)) + g ∞ := by
  classical
  simp only [sphereFixedPoints_def, hinf, ite_true]
  have hdisj : Disjoint (R.finiteFixedPoints.image ((↑) : ℂ → OnePoint ℂ)) ({∞} : Finset _) := by
    rw [Finset.disjoint_singleton_right, Finset.mem_image]
    rintro ⟨z, _, hz⟩
    exact OnePoint.coe_ne_infty z hz
  rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ OnePoint.coe_injective h),
    Finset.sum_singleton]

/-- When $\infty$ is not fixed by `ratFuncEquiv R`, a sum over `R.sphereFixedPoints` equals the
sum over `R.finiteFixedPoints`. -/
theorem sum_sphereFixedPoints_of_infty_ne_infty {R : RatFunc ℂ}
    (hinf : TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R ∞ ≠ ∞)
    (g : OnePoint ℂ → ℂ) :
    (∑ x ∈ R.sphereFixedPoints, g x) =
      ∑ z ∈ R.finiteFixedPoints, g (z : OnePoint ℂ) := by
  classical
  simp only [sphereFixedPoints_def, hinf, ite_false, Finset.union_empty]
  exact Finset.sum_image (fun _ _ _ _ h ↦ OnePoint.coe_injective h)

end SphereDegreeAndFixedPoints

end RatFunc

namespace Dynamics

section SphereMultiplierAndIndex

/-- The holomorphic multiplier $\mu(f, x) := \mathrm{d}f_x(1)$ of a self-map
$f \colon \widehat{\mathbb{C}} \to \widehat{\mathbb{C}}$ at $x \in \widehat{\mathbb{C}}$,
computed using the preferred `OnePoint` chart trivialization (`mfderiv 𝓘(ℂ) 𝓘(ℂ) f x 1`).
At an arbitrary point $x$ this value depends on the preferred charts at $x$ and $f(x)$,
whereas at a fixed point $f(x) = x$ it is coordinate-invariant. -/
noncomputable def sphereMultiplier (f : OnePoint ℂ → OnePoint ℂ) (x : OnePoint ℂ) : ℂ :=
  mfderiv 𝓘(ℂ) 𝓘(ℂ) f x (1 : ℂ)

/-- Definitional equality expanding `Dynamics.sphereMultiplier`. -/
theorem sphereMultiplier_def (f : OnePoint ℂ → OnePoint ℂ) :
    sphereMultiplier f = fun x ↦ mfderiv 𝓘(ℂ) 𝓘(ℂ) f x (1 : ℂ) := by rfl

/-- Pointwise evaluation of `Dynamics.sphereMultiplier`. -/
@[simp, grind =] theorem sphereMultiplier_apply (f : OnePoint ℂ → OnePoint ℂ) (x : OnePoint ℂ) :
    sphereMultiplier f x = mfderiv 𝓘(ℂ) 𝓘(ℂ) f x (1 : ℂ) := by rfl

private lemma evalRatFunc_eventuallyEq_div_nhds {R : RatFunc ℂ} {z₀ : ℂ}
    (hz₀ : R.denom.eval z₀ ≠ 0) :
    AnalyticAt ℂ (ValueDistribution.evalRatFunc R) z₀ ∧
      (fun z : ℂ ↦ OnePoint.affineChart
        (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (z : OnePoint ℂ))) =ᶠ[𝓝 z₀]
      ValueDistribution.evalRatFunc R := by
  have han : AnalyticAt ℂ (ValueDistribution.evalRatFunc R) z₀ := by
    rw [funext (ValueDistribution.evalRatFunc_def R)]
    exact (R.num.differentiable.analyticAt z₀).div (R.denom.differentiable.analyticAt z₀) hz₀
  refine ⟨han, (R.denom.continuous.continuousAt.eventually_ne hz₀).mono fun z hz ↦ ?_⟩
  simp [RatFunc.ratFuncEquiv_coe_eq_coe hz]

private lemma sphereMultiplier_eq_of_hasDerivAt {f : OnePoint ℂ → OnePoint ℂ} {x : OnePoint ℂ}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) {φ : ℂ → ℂ} {c : ℂ}
    (hφ : chartAt ℂ (f x) ∘ f ∘ (chartAt ℂ x).symm =ᶠ[𝓝 (chartAt ℂ x x)] φ)
    (hc : HasDerivAt φ c (chartAt ℂ x x)) :
    sphereMultiplier f x = c := by
  have hφ' : writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) x f =ᶠ[𝓝 (extChartAt 𝓘(ℂ) x x)] φ := by
    simpa [writtenInExtChartAt, mfld_simps] using hφ
  have hmf : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) f x (ContinuousLinearMap.toSpanSingleton ℂ c) :=
    ⟨hf.continuousAt, (hc.hasFDerivAt.congr_of_eventuallyEq hφ').hasFDerivWithinAt⟩
  rw [sphereMultiplier_apply, hmf.mfderiv]
  exact (ContinuousLinearMap.toSpanSingleton_apply ℂ c (1 : ℂ)).trans (one_smul ℂ c)

/-- At any finite point $z \in \mathbb{C}$ where `R.denom.eval z ≠ 0`, the sphere multiplier of
`ratFuncEquiv R` equals `deriv (ValueDistribution.evalRatFunc R) z`. -/
theorem sphereMultiplier_ratFuncEquiv_coe {R : RatFunc ℂ} {z : ℂ} (hz : R.denom.eval z ≠ 0) :
    sphereMultiplier (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R)
        (z : OnePoint ℂ) =
      deriv (ValueDistribution.evalRatFunc R) z := by
  set f := TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R
  have hfz : f (z : OnePoint ℂ) ≠ ∞ := (RatFunc.ratFuncEquiv_coe_eq_infty_iff R z).not.mpr hz
  obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.mp hfz
  obtain ⟨han, hev⟩ := evalRatFunc_eventuallyEq_div_nhds hz
  have hchart :
      chartAt ℂ (f (z : OnePoint ℂ)) ∘ f ∘ (chartAt ℂ (z : OnePoint ℂ)).symm =ᶠ[𝓝
          (chartAt ℂ (z : OnePoint ℂ) (z : OnePoint ℂ))]
        ValueDistribution.evalRatFunc R := by
    simpa [← hc, OnePoint.chartAt_coe, Function.comp_def] using hev
  have hder : HasDerivAt (ValueDistribution.evalRatFunc R)
      (deriv (ValueDistribution.evalRatFunc R) z)
      (chartAt ℂ (z : OnePoint ℂ) (z : OnePoint ℂ)) := by
    simpa [OnePoint.chartAt_coe] using han.differentiableAt.hasDerivAt
  exact sphereMultiplier_eq_of_hasDerivAt (f.mdifferentiable (z : OnePoint ℂ)) hchart hder

/-- At a fixed point at infinity (`ratFuncEquiv R ∞ = ∞`), the sphere multiplier equals
`R.denom.coeff (R.num.natDegree - 1) / R.num.leadingCoeff`. -/
theorem sphereMultiplier_ratFuncEquiv_infty {R : RatFunc ℂ}
    (hinf : TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R ∞ = ∞) :
    sphereMultiplier (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R) ∞ =
      R.denom.coeff (R.num.natDegree - 1) / R.num.leadingCoeff := by
  set f := TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R
  have hlt : R.denom.natDegree < R.num.natDegree :=
    (RatFunc.ratFuncEquiv_infty_eq_infty_iff R).mp hinf
  obtain ⟨hnum_ne, hP0, hQ0, hφ_an⟩ := RatFunc.invChart_reflect_data hlt
  set d := R.sphereDegree
  have hd_eq : R.sphereDegree = R.num.natDegree := by
    rw [RatFunc.sphereDegree_def, max_eq_left hlt.le]
  have hd_ge : 1 ≤ d := by dsimp [d]; omega
  set φ : ℂ → ℂ := fun w ↦ (R.denom.reflect d).eval w / (R.num.reflect d).eval w
  have hderiv : HasDerivAt φ (R.denom.coeff (R.num.natDegree - 1) / R.num.leadingCoeff)
      (chartAt ℂ (∞ : OnePoint ℂ) ∞) := by
    rw [OnePoint.chartAt_infty, OnePoint.invChart_infty]
    have hdiv := ((R.denom.reflect d).hasDerivAt 0).div ((R.num.reflect d).hasDerivAt 0) hP0
    have hval :
        ((R.denom.reflect d).derivative.eval 0 * (R.num.reflect d).eval 0 -
          (R.denom.reflect d).eval 0 * (R.num.reflect d).derivative.eval 0) /
          (R.num.reflect d).eval 0 ^ 2 =
          R.denom.coeff (R.num.natDegree - 1) / R.num.leadingCoeff := by
      rw [RatFunc.deriv_eval_reflect_at_zero R.denom hd_ge, hQ0, RatFunc.eval_reflect_at_zero]
      change (R.denom.coeff (R.sphereDegree - 1) * R.num.coeff R.sphereDegree - 0 * _) /
          R.num.coeff R.sphereDegree ^ 2 = _
      rw [hd_eq, zero_mul, sub_zero, sq, div_mul_eq_div_mul_one_div,
        ← Polynomial.leadingCoeff,
        mul_div_cancel_right₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hnum_ne),
        one_div, div_eq_mul_inv]
    rw [hval] at hdiv
    have hder := hφ_an.differentiableAt.hasDerivAt
    have hderiv_eq : deriv φ 0 = R.denom.coeff (R.num.natDegree - 1) / R.num.leadingCoeff :=
      (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by simp [φ])).deriv
    rwa [← hderiv_eq]
  have hchart : chartAt ℂ (f ∞) ∘ f ∘ (chartAt ℂ (∞ : OnePoint ℂ)).symm =ᶠ[𝓝
      (chartAt ℂ (∞ : OnePoint ℂ) ∞)] φ := by
    simpa [hinf, OnePoint.chartAt_infty, Function.comp_def] using
      RatFunc.invChart_ratFuncEquiv_invChart_symm_eventuallyEq hlt
  exact sphereMultiplier_eq_of_hasDerivAt (f.mdifferentiable ∞) hchart hderiv

/-- When `ratFuncEquiv R ∞ = ∞` and `R.denom.natDegree < R.num.natDegree - 1`, the multiplier
at $\infty$ vanishes. -/
theorem sphereMultiplier_ratFuncEquiv_infty_of_lt {R : RatFunc ℂ}
    (hinf : TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R ∞ = ∞)
    (hlt : R.denom.natDegree < R.num.natDegree - 1) :
    sphereMultiplier (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R) ∞ = 0 := by
  rw [sphereMultiplier_ratFuncEquiv_infty hinf,
    Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_div]

/-- When `ratFuncEquiv R ∞ = ∞` and `R.denom.natDegree = R.num.natDegree - 1`, the multiplier
at $\infty$ equals `R.num.leadingCoeff⁻¹`. -/
theorem sphereMultiplier_ratFuncEquiv_infty_of_eq {R : RatFunc ℂ}
    (hinf : TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R ∞ = ∞)
    (heq : R.denom.natDegree = R.num.natDegree - 1) :
    sphereMultiplier (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R) ∞ =
      R.num.leadingCoeff⁻¹ := by
  rw [sphereMultiplier_ratFuncEquiv_infty hinf, ← heq, ← Polynomial.leadingCoeff,
    R.monic_denom.leadingCoeff, one_div]

/-- The holomorphic fixed-point index $\iota(R, x)$ of $R \in \mathbb{C}(X)$ at $x \in
\widehat{\mathbb{C}}$: computed via `Dynamics.holomorphicFixedPtIndex` in `chartAt ℂ x` when
`ratFuncEquiv R x = x`, and `0` otherwise. -/
noncomputable def rationalFixedPtIndex (R : RatFunc ℂ) (x : OnePoint ℂ) : ℂ := by
  classical
  let f : OnePoint ℂ → OnePoint ℂ :=
    ⇑(TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R)
  exact if f x = x then
    holomorphicFixedPtIndex (fun z ↦ chartAt ℂ x (f ((chartAt ℂ x).symm z))) (chartAt ℂ x x)
  else 0

/-- Definitional equality expanding `Dynamics.rationalFixedPtIndex R`. -/
theorem rationalFixedPtIndex_def (R : RatFunc ℂ) :
    rationalFixedPtIndex R =
      let _ := Classical.propDecidable
      fun x ↦
        let f : OnePoint ℂ → OnePoint ℂ :=
          ⇑(TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R)
        if f x = x then
          holomorphicFixedPtIndex
            (fun z ↦ chartAt ℂ x (f ((chartAt ℂ x).symm z))) (chartAt ℂ x x)
        else 0 := by
  rfl

/-- At any non-fixed point $x \in \widehat{\mathbb{C}}$, `Dynamics.rationalFixedPtIndex R x = 0`.
-/
@[simp] theorem rationalFixedPtIndex_of_not_isFixedPt {R : RatFunc ℂ} {x : OnePoint ℂ}
    (h : TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R x ≠ x) :
    rationalFixedPtIndex R x = 0 := by
  classical
  rw [rationalFixedPtIndex_def]
  exact ite_eq_right_iff.mpr fun hx ↦ absurd hx h

/-- Expansion of `Dynamics.rationalFixedPtIndex R x` at a fixed point $x$ of `ratFuncEquiv R`.
-/
theorem rationalFixedPtIndex_of_isFixedPt {R : RatFunc ℂ} {x : OnePoint ℂ}
    (h : TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R x = x) :
    rationalFixedPtIndex R x =
      holomorphicFixedPtIndex
        (fun z ↦ chartAt ℂ x
          (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R ((chartAt ℂ x).symm z)))
        (chartAt ℂ x x) := by
  classical
  rw [rationalFixedPtIndex_def]
  exact ite_eq_left_iff.mpr fun hne ↦ absurd h hne

/-- At a finite fixed point `(z : OnePoint ℂ)`, `Dynamics.rationalFixedPtIndex R (z : OnePoint ℂ)`
coincides with `Dynamics.holomorphicFixedPtIndex (ValueDistribution.evalRatFunc R) z`. -/
theorem rationalFixedPtIndex_coe_of_isFixedPt {R : RatFunc ℂ} {z : ℂ}
    (hfix : TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (z : OnePoint ℂ) =
      (z : OnePoint ℂ)) :
    rationalFixedPtIndex R (z : OnePoint ℂ) =
      holomorphicFixedPtIndex (ValueDistribution.evalRatFunc R) z := by
  have hne : TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (z : OnePoint ℂ) ≠ ∞ :=
    hfix.symm ▸ OnePoint.coe_ne_infty z
  have hdz : R.denom.eval z ≠ 0 := (RatFunc.ratFuncEquiv_coe_eq_infty_iff R z).not.mp hne
  rw [rationalFixedPtIndex_of_isFixedPt hfix, OnePoint.chartAt_coe, OnePoint.affineChart_coe]
  exact holomorphicFixedPtIndex_congr
    (by simpa [OnePoint.affineChart_symm_apply] using (evalRatFunc_eventuallyEq_div_nhds hdz).2)

/-- At a fixed point at infinity (`ratFuncEquiv R ∞ = ∞`), `Dynamics.rationalFixedPtIndex R ∞`
coincides with `Dynamics.holomorphicFixedPtIndex` in `OnePoint.invChart` at $0$. -/
theorem rationalFixedPtIndex_infty_of_isFixedPt {R : RatFunc ℂ}
    (hinf : TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R ∞ = ∞) :
    rationalFixedPtIndex R ∞ =
      holomorphicFixedPtIndex
        (fun w ↦ OnePoint.invChart
          (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (OnePoint.invChart.symm w)))
        0 := by
  rw [rationalFixedPtIndex_of_isFixedPt hinf, OnePoint.chartAt_infty, OnePoint.invChart_infty]

/-- At any simple fixed point ($f(x) = x$ and $\mu(f, x) \ne 1$),
$\iota(R, x) = (1 - \mu(f, x))^{-1}$. -/
theorem rationalFixedPtIndex_of_sphereMultiplier_ne_one {R : RatFunc ℂ} {x : OnePoint ℂ}
    (hfix : TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R x = x)
    (hmul : sphereMultiplier (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R) x ≠ 1) :
    rationalFixedPtIndex R x =
      (1 - sphereMultiplier (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R) x)⁻¹ := by
  induction x using OnePoint.rec with
  | infty =>
    have hlt : R.denom.natDegree < R.num.natDegree :=
      (RatFunc.ratFuncEquiv_infty_eq_infty_iff R).mp hfix
    obtain ⟨_, _, hQ0, hφ_an⟩ := RatFunc.invChart_reflect_data hlt
    set φ : ℂ → ℂ :=
      fun w ↦ (R.denom.reflect R.sphereDegree).eval w / (R.num.reflect R.sphereDegree).eval w
    have hφ_fix : Function.IsFixedPt φ 0 := by simp [Function.IsFixedPt, φ, hQ0]
    have hev := RatFunc.invChart_ratFuncEquiv_invChart_symm_eventuallyEq hlt
    have hchart :
        chartAt ℂ (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R ∞) ∘
          TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R ∘
          (chartAt ℂ (∞ : OnePoint ℂ)).symm =ᶠ[𝓝 (chartAt ℂ (∞ : OnePoint ℂ) ∞)] φ := by
      simpa [hfix, OnePoint.chartAt_infty, Function.comp_def] using hev
    have hder : HasDerivAt φ (deriv φ 0) (chartAt ℂ (∞ : OnePoint ℂ) ∞) := by
      simpa [OnePoint.chartAt_infty] using hφ_an.differentiableAt.hasDerivAt
    have hderiv_eq : deriv φ 0 =
        sphereMultiplier (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R) ∞ :=
      (sphereMultiplier_eq_of_hasDerivAt
        ((TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R).mdifferentiable ∞)
        hchart hder).symm
    rw [rationalFixedPtIndex_infty_of_isFixedPt hfix, holomorphicFixedPtIndex_congr hev,
      holomorphicFixedPtIndex_of_deriv_ne_one hφ_an hφ_fix (hderiv_eq ▸ hmul), hderiv_eq]
  | coe z =>
    have hne : TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (z : OnePoint ℂ) ≠ ∞ :=
      hfix.symm ▸ OnePoint.coe_ne_infty z
    have hdz : R.denom.eval z ≠ 0 := (RatFunc.ratFuncEquiv_coe_eq_infty_iff R z).not.mp hne
    have hfix_coe : Function.IsFixedPt (ValueDistribution.evalRatFunc R) z := by
      have heq := RatFunc.ratFuncEquiv_coe_eq_coe hdz
      rw [hfix] at heq
      exact (OnePoint.coe_injective heq).symm
    have han := (evalRatFunc_eventuallyEq_div_nhds hdz).1
    rw [rationalFixedPtIndex_coe_of_isFixedPt hfix]
    rw [sphereMultiplier_ratFuncEquiv_coe hdz] at hmul ⊢
    exact holomorphicFixedPtIndex_of_deriv_ne_one han hfix_coe hmul

end SphereMultiplierAndIndex

section GlobalFixedPointFormula

private lemma circleIntegral_inv_change_of_vars {F : ℂ → ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀) :
    (∮ z in C(0, R₀), F z) = ∮ w in C(0, R₀⁻¹), w⁻¹ ^ 2 * F w⁻¹ := by
  have hexp (θ : ℝ) : circleMap 0 R₀ (2 * Real.pi - θ) = (circleMap 0 R₀⁻¹ θ)⁻¹ := by
    simp only [circleMap, zero_add, mul_inv_rev, Complex.ofReal_inv, inv_inv]
    rw [show ((2 * Real.pi - θ : ℝ) : ℂ) * I = (2 * Real.pi : ℂ) * I - (θ : ℂ) * I by
      push_cast; ring, Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div,
      ← Complex.exp_neg, mul_comm (Complex.exp _), mul_comm (R₀ : ℂ)]
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (circleMap 0 R₀) θ • F (circleMap 0 R₀ θ)) =
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (circleMap 0 R₀⁻¹) θ • ((circleMap 0 R₀⁻¹ θ)⁻¹ ^ 2 * F (circleMap 0 R₀⁻¹ θ)⁻¹)
  have hcomp := (intervalIntegral.integral_comp_sub_left
    (fun θ ↦ deriv (circleMap 0 R₀) θ • F (circleMap 0 R₀ θ)) (2 * Real.pi)
    (a := (0 : ℝ)) (b := 2 * Real.pi)).symm
  rw [sub_self, sub_zero] at hcomp
  rw [hcomp]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hw : circleMap 0 R₀⁻¹ θ ≠ 0 := by simp [circleMap, hR₀.ne', Complex.exp_ne_zero]
  rw [deriv_circleMap, deriv_circleMap, smul_eq_mul, smul_eq_mul, hexp θ]
  field_simp [hw]

private lemma rationalFixedPtIndex_coe_eq_residue {R : RatFunc ℂ} {z₀ : ℂ}
    (hz₀ : z₀ ∈ R.finiteFixedPoints) (hR : R ≠ RatFunc.X) :
    rationalFixedPtIndex R (z₀ : OnePoint ℂ) =
      TauCeti.Contour.residue
        (fun z ↦ R.denom.eval z / (z * R.denom.eval z - R.num.eval z)) z₀ := by
  have hfix := (RatFunc.mem_finiteFixedPoints_iff_ratFuncEquiv hR).mp hz₀
  have hdz₀ := RatFunc.denom_eval_ne_zero_of_mem_finiteFixedPoints hz₀
  rw [rationalFixedPtIndex_coe_of_isFixedPt hfix, holomorphicFixedPtIndex_def]
  refine TauCeti.Contour.residue_congr_nhdsNE ?_
  filter_upwards [nhdsWithin_le_nhds (R.denom.continuous.continuousAt.eventually_ne hdz₀)] with
    z hz
  rw [ValueDistribution.evalRatFunc_def]
  field_simp [hz]

/-- Global rational fixed-point index theorem: for every $R \in \mathbb{C}(X)$ with $R \ne X$,
the sum of `Dynamics.rationalFixedPtIndex R x` over `R.sphereFixedPoints` equals $1$. -/
theorem sum_rationalFixedPtIndex_eq_one {R : RatFunc ℂ} (hR : R ≠ RatFunc.X) :
    (∑ x ∈ R.sphereFixedPoints, rationalFixedPtIndex R x) = 1 := by
  set P := R.num
  set Q := R.denom
  set D : ℂ[X] := Polynomial.X * Q - P
  have hD_ne : D ≠ 0 := RatFunc.fixedPoly_ne_zero hR
  set F : ℂ → ℂ := fun z ↦ Q.eval z / (z * Q.eval z - P.eval z)
  set H : ℂ → ℂ := fun w ↦ w⁻¹ ^ 2 * F w⁻¹
  have hD_eval (z : ℂ) : D.eval z = z * Q.eval z - P.eval z := by simp [D]
  have hF_an_off : ∀ z : ℂ, z ∉ R.finiteFixedPoints → AnalyticAt ℂ F z := fun z hz ↦ by
    have hDz : D.eval z ≠ 0 := fun h0 ↦ hz <|
      (RatFunc.mem_finiteFixedPoints_iff hR).mpr (by simpa [D, sub_eq_zero] using h0)
    exact (Q.differentiable.analyticAt z).div
      ((analyticAt_id.mul (Q.differentiable.analyticAt z)).sub (P.differentiable.analyticAt z))
      (by rwa [← hD_eval z])
  have hF_mero : MeromorphicOn F Set.univ := fun z _ ↦
    ((Q.differentiable.analyticAt z).meromorphicAt).div
      (((analyticAt_id.mul (Q.differentiable.analyticAt z)).sub
        (P.differentiable.analyticAt z)).meromorphicAt)
  obtain ⟨R₁, hR₁⟩ := R.finiteFixedPoints.finite_toSet.isBounded.subset_ball (0 : ℂ)
  set R₀ : ℝ := max R₁ 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R₁ 1)
  have hR₁_sub : (R.finiteFixedPoints : Set ℂ) ⊆ ball (0 : ℂ) R₀ :=
    hR₁.trans (ball_subset_ball (le_max_left R₁ 1))
  have hF_res :
      ∮ z in C(0, R₀), F z =
        2 * (Real.pi : ℂ) * Complex.I *
          ∑ z ∈ R.finiteFixedPoints, TauCeti.Contour.residue F z :=
    TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg hR₀_pos
      R.finiteFixedPoints (fun z _ ↦ hF_mero z (Set.mem_univ z)) hR₁_sub fun z _ hord ↦ by
      by_contra hnot
      exact absurd hord (not_lt.mpr (hF_an_off z hnot).meromorphicOrderAt_nonneg)
  have hH_an_off : ∀ w ∈ closedBall (0 : ℂ) R₀⁻¹, w ≠ 0 → AnalyticAt ℂ H w := by
    intro w hw hw0
    have hw_inv_not_ball : w⁻¹ ∉ ball (0 : ℂ) R₀ := fun hmem ↦ by
      have h1 : ‖w⁻¹‖ < R₀ := by simpa using hmem
      have h2 : ‖w‖ ≤ R₀⁻¹ := by simpa using hw
      rw [norm_inv] at h1
      have h3 := inv_lt_of_inv_lt₀ (norm_pos_iff.mpr hw0) h1
      linarith
    have hw_inv_an := hF_an_off w⁻¹ fun hmem ↦ hw_inv_not_ball (hR₁_sub hmem)
    exact ((analyticAt_id.inv hw0).pow 2).mul (hw_inv_an.comp (analyticAt_id.inv hw0))
  classical
  have hH_res_eval :
      MeromorphicAt H 0 ∧
        TauCeti.Contour.residue H 0 =
          1 - (if TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R ∞ = ∞
               then rationalFixedPtIndex R ∞ else 0) := by
    by_cases hinf : TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R ∞ = ∞
    · have hlt : Q.natDegree < P.natDegree := (RatFunc.ratFuncEquiv_infty_eq_infty_iff R).mp hinf
      obtain ⟨hP_ne, _, _, hφ_an⟩ := RatFunc.invChart_reflect_data hlt
      set d := R.sphereDegree
      set φ : ℂ → ℂ := fun w ↦ (Q.reflect d).eval w / (P.reflect d).eval w
      have hH_eq : H =ᶠ[𝓝[≠] 0] fun w ↦ w⁻¹ - (w - φ w)⁻¹ := by
        filter_upwards [RatFunc.eventually_inv_eval_ne_zero hP_ne,
          RatFunc.eventually_inv_eval_ne_zero (RatFunc.denom_ne_zero R),
          RatFunc.eventually_inv_eval_ne_zero hD_ne, self_mem_nhdsWithin] with
          w hPw hQw hDw hw0
        have hDw' : w⁻¹ * Q.eval w⁻¹ - P.eval w⁻¹ ≠ 0 := by simpa [D] using hDw
        have hwq : w⁻¹ * Q.eval w⁻¹ - P.eval w⁻¹ = (Q.eval w⁻¹ - w * P.eval w⁻¹) / w := by
          rw [sub_div, mul_div_cancel_left₀ _ hw0, inv_mul_eq_div]
        have hqwp : Q.eval w⁻¹ - w * P.eval w⁻¹ ≠ 0 := fun h0 ↦ hDw' (by rw [hwq, h0, zero_div])
        have hφw : φ w = Q.eval w⁻¹ / P.eval w⁻¹ :=
          RatFunc.reflect_div_reflect_sphereDegree Q P
            (R.sphereDegree_def ▸ le_max_right _ _) (R.sphereDegree_def ▸ le_max_left _ _) hw0
        dsimp only [H, F]
        rw [hφw]
        calc w⁻¹ ^ 2 * (Q.eval w⁻¹ / (w⁻¹ * Q.eval w⁻¹ - P.eval w⁻¹))
            = w⁻¹ * (w⁻¹ * (Q.eval w⁻¹ / ((Q.eval w⁻¹ - w * P.eval w⁻¹) / w))) := by
              rw [hwq, sq, mul_assoc]
          _ = w⁻¹ * (Q.eval w⁻¹ / (Q.eval w⁻¹ - w * P.eval w⁻¹)) := by
              rw [div_div_eq_mul_div, ← mul_div_assoc, mul_comm (Q.eval w⁻¹) w, ← mul_assoc,
                inv_mul_cancel₀ hw0, one_mul]
          _ = (w⁻¹ * (Q.eval w⁻¹ - w * P.eval w⁻¹) + P.eval w⁻¹) /
                (Q.eval w⁻¹ - w * P.eval w⁻¹) := by
              rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul, sub_add_cancel,
                ← mul_div_assoc]
          _ = w⁻¹ + P.eval w⁻¹ / (Q.eval w⁻¹ - w * P.eval w⁻¹) := by
              rw [add_div, mul_div_cancel_right₀ _ hqwp]
          _ = w⁻¹ - (w - Q.eval w⁻¹ / P.eval w⁻¹)⁻¹ := by
              rw [show w - Q.eval w⁻¹ / P.eval w⁻¹ =
                    -(Q.eval w⁻¹ - w * P.eval w⁻¹) / P.eval w⁻¹ by
                  rw [neg_sub, sub_div, mul_div_cancel_right₀ _ hPw],
                inv_div, div_neg, sub_neg_eq_add]
      have hmero0 : MeromorphicAt H 0 :=
        MeromorphicAt.congr
          (analyticAt_id.meromorphicAt.fun_inv.sub
            (analyticAt_id.sub hφ_an).meromorphicAt.fun_inv)
          hH_eq.symm
      have hres_eq : TauCeti.Contour.residue H 0 = 1 - rationalFixedPtIndex R ∞ := by
        have hsub_fun : (fun w : ℂ ↦ w⁻¹ - (w - φ w)⁻¹) =
            (fun i : ℂ ↦ (id i)⁻¹) - (fun i : ℂ ↦ (((id : ℂ → ℂ) - φ) i)⁻¹) := rfl
        rw [TauCeti.Contour.residue_congr_nhdsNE hH_eq, hsub_fun,
          TauCeti.Contour.residue_sub
            (Filter.Eventually.mono self_mem_nhdsWithin fun z hz ↦
              (differentiableAt_id (x := z)).fun_inv hz)
            ((analyticAt_id.sub hφ_an).meromorphicAt.fun_inv.eventually_analyticAt.mono fun _ h ↦
              h.differentiableAt)]
        have hres_inv : TauCeti.Contour.residue (fun i : ℂ ↦ (id i)⁻¹) 0 = 1 := by
          simpa using TauCeti.Contour.residue_const_div_sub_pow (1 : ℂ) 0 0
        have hidx_eq : TauCeti.Contour.residue (fun i : ℂ ↦ (((id : ℂ → ℂ) - φ) i)⁻¹) 0 =
            rationalFixedPtIndex R ∞ := by
          rw [rationalFixedPtIndex_infty_of_isFixedPt hinf, holomorphicFixedPtIndex_def]
          exact (holomorphicFixedPtIndex_congr
            (RatFunc.invChart_ratFuncEquiv_invChart_symm_eventuallyEq hlt)).symm
        rw [hres_inv, hidx_eq]
      exact ⟨hmero0, by simp [hinf, hres_eq]⟩
    · have hle : P.natDegree ≤ Q.natDegree :=
        not_lt.mp ((RatFunc.ratFuncEquiv_infty_eq_infty_iff R).not.mp hinf)
      set d := R.sphereDegree
      have hd_eq : R.sphereDegree = Q.natDegree := by
        rw [RatFunc.sphereDegree_def, max_eq_right hle]
      have hQ0 : (Q.reflect d).eval 0 = 1 := by
        rw [RatFunc.eval_reflect_at_zero]
        change Q.coeff R.sphereDegree = 1
        rw [hd_eq, ← Polynomial.leadingCoeff]
        exact R.monic_denom.leadingCoeff
      set g : ℂ → ℂ := fun w ↦ (1 - w * ((P.reflect d).eval w / (Q.reflect d).eval w))⁻¹
      have hg_an : AnalyticAt ℂ g 0 :=
        (analyticAt_const.sub (analyticAt_id.mul (((P.reflect d).differentiable.analyticAt 0).div
          ((Q.reflect d).differentiable.analyticAt 0) (by rw [hQ0]; exact one_ne_zero)))).inv
          (by simp [hQ0])
      have hg0 : g 0 = 1 := by simp [g]
      have hH_eq : H =ᶠ[𝓝[≠] 0] fun w ↦ (w - 0) ^ (-1 : ℤ) • g w := by
        filter_upwards [RatFunc.eventually_inv_eval_ne_zero (RatFunc.denom_ne_zero R),
          self_mem_nhdsWithin] with w hQw hw0
        have hwq : w⁻¹ * Q.eval w⁻¹ - P.eval w⁻¹ = (Q.eval w⁻¹ - w * P.eval w⁻¹) / w := by
          rw [sub_div, mul_div_cancel_left₀ _ hw0, inv_mul_eq_div]
        have hratio : (P.reflect d).eval w / (Q.reflect d).eval w = P.eval w⁻¹ / Q.eval w⁻¹ :=
          RatFunc.reflect_div_reflect_sphereDegree P Q
            (R.sphereDegree_def ▸ le_max_left _ _) (R.sphereDegree_def ▸ le_max_right _ _) hw0
        dsimp only [H, F, g]
        rw [hratio, sub_zero, zpow_neg_one, smul_eq_mul]
        calc w⁻¹ ^ 2 * (Q.eval w⁻¹ / (w⁻¹ * Q.eval w⁻¹ - P.eval w⁻¹))
            = w⁻¹ * (w⁻¹ * (Q.eval w⁻¹ / ((Q.eval w⁻¹ - w * P.eval w⁻¹) / w))) := by
              rw [hwq, sq, mul_assoc]
          _ = w⁻¹ * (Q.eval w⁻¹ / (Q.eval w⁻¹ - w * P.eval w⁻¹)) := by
              rw [div_div_eq_mul_div, ← mul_div_assoc, mul_comm (Q.eval w⁻¹) w, ← mul_assoc,
                inv_mul_cancel₀ hw0, one_mul]
          _ = w⁻¹ * (1 - w * (P.eval w⁻¹ / Q.eval w⁻¹))⁻¹ := by
              rw [show 1 - w * (P.eval w⁻¹ / Q.eval w⁻¹) =
                    (Q.eval w⁻¹ - w * P.eval w⁻¹) / Q.eval w⁻¹ by
                  rw [sub_div, div_self hQw, ← mul_div_assoc], inv_div]
      have hmero0 : MeromorphicAt H 0 :=
        MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr ⟨-1, g, hg_an, hH_eq⟩
      have hres_eq : TauCeti.Contour.residue H 0 = 1 := by
        rw [TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul le_rfl hg_an hH_eq]
        simpa using hg0
      exact ⟨hmero0, by simp [hinf, hres_eq]⟩
  have hH_mero : MeromorphicOn H (closedBall (0 : ℂ) R₀⁻¹) := fun w hw ↦
    (eq_or_ne w 0).elim (fun h0 ↦ h0 ▸ hH_res_eval.1) fun hw0 ↦ (hH_an_off w hw hw0).meromorphicAt
  have hH_res :
      ∮ w in C(0, R₀⁻¹), H w = 2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue H 0 := by
    have hres_sum := TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
      (inv_pos.mpr hR₀_pos) ({0} : Finset ℂ) hH_mero (by simp [inv_pos.mpr hR₀_pos])
      fun w hw hord ↦ by
        rw [Finset.mem_singleton]
        by_contra hw0
        exact absurd hord (not_lt.mpr (hH_an_off w hw hw0).meromorphicOrderAt_nonneg)
    simpa using hres_sum
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hsum_fin :
      (∑ z ∈ R.finiteFixedPoints, rationalFixedPtIndex R (z : OnePoint ℂ)) =
        TauCeti.Contour.residue H 0 := by
    have hsum_res :
        (∑ z ∈ R.finiteFixedPoints, TauCeti.Contour.residue F z) =
          TauCeti.Contour.residue H 0 :=
      mul_left_cancel₀ h2pi_ne
        (hF_res.symm.trans ((circleIntegral_inv_change_of_vars (F := F) hR₀_pos).trans hH_res))
    rw [← hsum_res]
    exact Finset.sum_congr rfl fun z hz ↦ rationalFixedPtIndex_coe_eq_residue hz hR
  rw [hH_res_eval.2] at hsum_fin
  by_cases hinf : TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R ∞ = ∞
  · rw [RatFunc.sum_sphereFixedPoints_of_infty_eq_infty hinf]
    simp only [hinf, ite_true] at hsum_fin
    rw [hsum_fin, sub_add_cancel]
  · rw [RatFunc.sum_sphereFixedPoints_of_infty_ne_infty hinf]
    simp only [hinf, ite_false, sub_zero] at hsum_fin
    exact hsum_fin

/-- Global rational fixed-point index theorem for rational maps of sphere degree at least $2$. -/
theorem sum_rationalFixedPtIndex_eq_one_of_two_le_sphereDegree {R : RatFunc ℂ}
    (hdeg : 2 ≤ R.sphereDegree) :
    (∑ x ∈ R.sphereFixedPoints, rationalFixedPtIndex R x) = 1 :=
  sum_rationalFixedPtIndex_eq_one (RatFunc.ne_X_of_two_le_sphereDegree hdeg)

end GlobalFixedPointFormula

section JuliaLemma

private lemma nodup_fixedPoly_roots {R : RatFunc ℂ} (hdeg : 2 ≤ R.sphereDegree)
    (hsimple : ∀ x ∈ R.sphereFixedPoints,
      sphereMultiplier (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R) x ≠ 1) :
    (Polynomial.X * R.denom - R.num).roots.Nodup := by
  set D : ℂ[X] := Polynomial.X * R.denom - R.num
  have hR := RatFunc.ne_X_of_two_le_sphereDegree hdeg
  have hD_ne := RatFunc.fixedPoly_ne_zero hR
  rw [Multiset.nodup_iff_count_le_one]
  intro z
  rw [Polynomial.count_roots]
  by_contra hgt
  have h1lt : 1 < D.rootMultiplicity z := by omega
  rcases (Polynomial.one_lt_rootMultiplicity_iff_isRoot hD_ne).mp h1lt with ⟨hroot, hderiv0⟩
  have hz_mem : z ∈ R.finiteFixedPoints :=
    (RatFunc.mem_finiteFixedPoints_iff hR).mpr (by simpa [D, sub_eq_zero] using hroot)
  have hdz := RatFunc.denom_eval_ne_zero_of_mem_finiteFixedPoints hz_mem
  have hfix_val : R.num.eval z = z * R.denom.eval z :=
    ((RatFunc.mem_finiteFixedPoints_iff hR).mp hz_mem).symm
  have hdD : D.derivative.eval z =
      R.denom.eval z + z * R.denom.derivative.eval z - R.num.derivative.eval z := by simp [D]
  rw [Polynomial.IsRoot.def, hdD] at hderiv0
  have hnum_deriv :
      R.num.derivative.eval z - z * R.denom.derivative.eval z = R.denom.eval z := by
    linear_combination -hderiv0
  have hval_deriv : deriv (ValueDistribution.evalRatFunc R) z = 1 := by
    rw [funext (ValueDistribution.evalRatFunc_def R)]
    change deriv ((fun x ↦ R.num.eval x) / fun x ↦ R.denom.eval x) z = 1
    rw [((R.num.hasDerivAt z).div (R.denom.hasDerivAt z) hdz).deriv, hfix_val,
      show R.num.derivative.eval z * R.denom.eval z -
          z * R.denom.eval z * R.denom.derivative.eval z =
        R.denom.eval z * (R.num.derivative.eval z - z * R.denom.derivative.eval z) by ring,
      hnum_deriv, ← sq, div_self (pow_ne_zero 2 hdz)]
  exact hsimple (z : OnePoint ℂ) ((RatFunc.coe_mem_sphereFixedPoints_iff R z).mpr hz_mem)
    (by rw [sphereMultiplier_ratFuncEquiv_coe hdz, hval_deriv])

/-- When $\deg(R) \ge 2$ and no fixed point of $R$ has multiplier $1$, `R.sphereFixedPoints` has
cardinality $\deg(R) + 1$ (in particular, at least $3$). -/
theorem card_sphereFixedPoints_eq_sphereDegree_add_one {R : RatFunc ℂ}
    (hdeg : 2 ≤ R.sphereDegree)
    (hsimple : ∀ x ∈ R.sphereFixedPoints,
      sphereMultiplier (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R) x ≠ 1) :
    R.sphereFixedPoints.card = R.sphereDegree + 1 := by
  set P := R.num
  set Q := R.denom
  set D : ℂ[X] := Polynomial.X * Q - P
  have hfin_card : R.finiteFixedPoints.card = D.natDegree := by
    rw [RatFunc.finiteFixedPoints_def,
      @Multiset.toFinset_card_of_nodup ℂ (Classical.decEq ℂ) D.roots
        (nodup_fixedPoly_roots hdeg hsimple),
      ← (IsAlgClosed.splits D).natDegree_eq_card_roots]
  by_cases hinf : TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R ∞ = ∞
  · have hlt : Q.natDegree < P.natDegree := (RatFunc.ratFuncEquiv_infty_eq_infty_iff R).mp hinf
    have hd_eq : R.sphereDegree = P.natDegree := max_eq_left hlt.le
    have hcard_sphere := RatFunc.card_sphereFixedPoints_of_infty_eq_infty hinf
    have hD_deg : D.natDegree = R.sphereDegree := by
      rw [hd_eq]
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hlt) with hlt' | heq'
      · have hlt_XQ : (Polynomial.X * Q).natDegree < (-P).natDegree := by
          have h1 : (Polynomial.X * Q).natDegree ≤ 1 + Q.natDegree := by
            simpa using Polynomial.natDegree_mul_le (p := Polynomial.X) (q := Q)
          rw [Polynomial.natDegree_neg]
          omega
        rw [show D = Polynomial.X * Q + (-P) from sub_eq_add_neg _ _,
          Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt_XQ, Polynomial.natDegree_neg]
      · have hXQ_deg : (Polynomial.X * Q).natDegree = P.natDegree := by
          rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (RatFunc.denom_ne_zero R),
            Polynomial.natDegree_X, heq']
          omega
        have hP_lead_ne_one : P.leadingCoeff ≠ 1 := fun h1 ↦ by
          have hmul := hsimple ∞ ((RatFunc.infty_mem_sphereFixedPoints_iff R).mpr hinf)
          rw [sphereMultiplier_ratFuncEquiv_infty_of_eq hinf heq', h1, inv_one] at hmul
          exact hmul rfl
        have hD_le : D.natDegree ≤ P.natDegree :=
          (Polynomial.natDegree_sub_le _ _).trans (by rw [hXQ_deg, max_self])
        have hD_coeff : D.coeff P.natDegree ≠ 0 := by
          rw [show D = Polynomial.X * Q - P from rfl, Polynomial.coeff_sub,
            ← hXQ_deg, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_mul,
            Polynomial.leadingCoeff_X, R.monic_denom.leadingCoeff, one_mul, hXQ_deg,
            ← Polynomial.leadingCoeff, sub_ne_zero]
          exact hP_lead_ne_one.symm
        exact le_antisymm hD_le (Polynomial.le_natDegree_of_ne_zero hD_coeff)
    omega
  · have hle : P.natDegree ≤ Q.natDegree :=
      not_lt.mp ((RatFunc.ratFuncEquiv_infty_eq_infty_iff R).not.mp hinf)
    have hd_eq : R.sphereDegree = Q.natDegree := max_eq_right hle
    have hcard_sphere := RatFunc.card_sphereFixedPoints_of_infty_ne_infty hinf
    have hXQ_deg : (Polynomial.X * Q).natDegree = Q.natDegree + 1 := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (RatFunc.denom_ne_zero R),
        Polynomial.natDegree_X, add_comm]
    have hlt_P : (-P).natDegree < (Polynomial.X * Q).natDegree := by
      rw [Polynomial.natDegree_neg, hXQ_deg]
      omega
    have hD_deg : D.natDegree = R.sphereDegree + 1 := by
      rw [show D = Polynomial.X * Q + (-P) from sub_eq_add_neg _ _,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt_P, hXQ_deg, hd_eq]
    omega

/-- Simple-fixed-point specialization of the global rational fixed-point index theorem: if
$\deg(R) \ge 2$ and $\mu(R, x) \ne 1$ for every $x \in \mathrm{Fix}(R)$, then
$\sum_{x \in \mathrm{Fix}(R)} (1 - \mu(R, x))^{-1} = 1$. -/
theorem sum_inv_one_sub_sphereMultiplier_eq_one {R : RatFunc ℂ} (hdeg : 2 ≤ R.sphereDegree)
    (hsimple : ∀ x ∈ R.sphereFixedPoints,
      sphereMultiplier (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R) x ≠ 1) :
    (∑ x ∈ R.sphereFixedPoints,
      (1 - sphereMultiplier (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R) x)⁻¹) =
      1 := by
  have hR := RatFunc.ne_X_of_two_le_sphereDegree hdeg
  conv_rhs => rw [← sum_rationalFixedPtIndex_eq_one_of_two_le_sphereDegree hdeg]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hfix := (RatFunc.mem_sphereFixedPoints_iff hR).mp hx
  exact (rationalFixedPtIndex_of_sphereMultiplier_ne_one hfix (hsimple x hx)).symm

/-- **Julia's lemma (1918)** on the Riemann sphere: every complex rational function $R \in
\mathbb{C}(X)$ of degree $\deg(R) \ge 2$ possesses a fixed point $\gamma \in \widehat{\mathbb{C}}$
that is either repelling ($\lVert \mu \rVert > 1$) or has multiplier $1$ ($\mu = 1$). -/
theorem exists_isRepellingFixedPt_or_multiplier_eq_one_of_ratFunc {R : RatFunc ℂ}
    (hdeg : 2 ≤ R.sphereDegree) :
    let f : OnePoint ℂ → OnePoint ℂ :=
      ⇑(TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R)
    ∃ γ : OnePoint ℂ, f γ = γ ∧
      (1 < ‖sphereMultiplier f γ‖ ∨ sphereMultiplier f γ = 1) := by
  intro f
  by_contra hnot
  push Not at hnot
  have hR := RatFunc.ne_X_of_two_le_sphereDegree hdeg
  have hsimple : ∀ x ∈ R.sphereFixedPoints, sphereMultiplier f x ≠ 1 := fun x hx ↦
    (hnot x ((RatFunc.mem_sphereFixedPoints_iff hR).mp hx)).2
  have hcard : 3 ≤ R.sphereFixedPoints.card := by
    rw [card_sphereFixedPoints_eq_sphereDegree_add_one hdeg hsimple]
    omega
  have hre_ge : ∀ x ∈ R.sphereFixedPoints, (1 / 2 : ℝ) ≤ (rationalFixedPtIndex R x).re := by
    intro x hx
    have hfix := (RatFunc.mem_sphereFixedPoints_iff hR).mp hx
    obtain ⟨hmul_le, hmul_ne⟩ := hnot x hfix
    rw [rationalFixedPtIndex_of_sphereMultiplier_ne_one hfix hmul_ne,
      Complex.re_inv_one_sub hmul_ne]
    have hsq_le : ‖sphereMultiplier f x‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (sphereMultiplier f x)]
    have hden_nn : 0 ≤ 2 * ‖1 - sphereMultiplier f x‖ ^ 2 := by positivity
    linarith [div_nonneg (sub_nonneg.mpr hsq_le) hden_nn]
  have hsum_ge : (R.sphereFixedPoints.card : ℝ) * (1 / 2 : ℝ) ≤
      (∑ x ∈ R.sphereFixedPoints, rationalFixedPtIndex R x).re := by
    rw [Complex.re_sum]
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hre_ge
  rw [sum_rationalFixedPtIndex_eq_one_of_two_le_sphereDegree hdeg, Complex.one_re] at hsum_ge
  have hcard_real : (3 : ℝ) ≤ R.sphereFixedPoints.card := by exact_mod_cast hcard
  linarith

/-- Affine specialization of Julia's lemma: if $R \in \mathbb{C}(X)$ has sphere degree at least
$2$ and does not fix $\infty$, then $R$ possesses a finite fixed point $\gamma \in \mathbb{C}$
that is either repelling (`Dynamics.IsRepellingFixedPt`) or has multiplier $1$. -/
theorem exists_isRepellingFixedPt_or_multiplier_eq_one_of_evalRatFunc {R : RatFunc ℂ}
    (hdeg : 2 ≤ R.sphereDegree)
    (hinf : TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R ∞ ≠ ∞) :
    ∃ γ : ℂ, IsRepellingFixedPt (ValueDistribution.evalRatFunc R) γ ∨
      (Function.IsFixedPt (ValueDistribution.evalRatFunc R) γ ∧
        deriv (ValueDistribution.evalRatFunc R) γ = 1) := by
  obtain ⟨γ, hfix, hprop⟩ := exists_isRepellingFixedPt_or_multiplier_eq_one_of_ratFunc hdeg
  induction γ using OnePoint.rec with
  | infty => exact absurd hfix hinf
  | coe z =>
    have hne : TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (z : OnePoint ℂ) ≠ ∞ :=
      hfix.symm ▸ OnePoint.coe_ne_infty z
    have hdz : R.denom.eval z ≠ 0 := (RatFunc.ratFuncEquiv_coe_eq_infty_iff R z).not.mp hne
    have heval_fix : Function.IsFixedPt (ValueDistribution.evalRatFunc R) z :=
      (OnePoint.coe_injective (hfix ▸ RatFunc.ratFuncEquiv_coe_eq_coe hdz)).symm
    have hdiff : DifferentiableAt ℂ (ValueDistribution.evalRatFunc R) z :=
      (evalRatFunc_eventuallyEq_div_nhds hdz).1.differentiableAt
    rw [sphereMultiplier_ratFuncEquiv_coe hdz] at hprop
    exact ⟨z, hprop.elim (fun hlt ↦ Or.inl ⟨heval_fix, hdiff, hlt⟩)
      (fun heq1 ↦ Or.inr ⟨heval_fix, heq1⟩)⟩

/-- Degree-hypothesis corollary of the affine specialization: if $\deg(R) \ge 2$ and
$\deg(R.\mathrm{num}) \le \deg(R.\mathrm{denom})$, then $R$ has a finite fixed point that is
either repelling or has multiplier $1$. -/
theorem exists_isRepellingFixedPt_or_multiplier_eq_one_of_evalRatFunc_of_deg_le {R : RatFunc ℂ}
    (hdeg : 2 ≤ R.sphereDegree) (hle : R.num.natDegree ≤ R.denom.natDegree) :
    ∃ γ : ℂ, IsRepellingFixedPt (ValueDistribution.evalRatFunc R) γ ∨
      (Function.IsFixedPt (ValueDistribution.evalRatFunc R) γ ∧
        deriv (ValueDistribution.evalRatFunc R) γ = 1) :=
  exists_isRepellingFixedPt_or_multiplier_eq_one_of_evalRatFunc hdeg
    ((RatFunc.ratFuncEquiv_infty_eq_infty_iff R).not.mpr (not_lt.mpr hle))

end JuliaLemma

section Witnesses

private lemma num_denom_of_isCoprime_monic {p q : ℂ[X]} (hcop : IsCoprime p q)
    (hqm : q.Monic) :
    let R : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q
    R.num = p ∧ R.denom = q := by
  intro R
  have hmul : R.num * q = p * R.denom := RatFunc.algebraMap_injective ℂ <| by
    simpa [map_mul, R] using
      (div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero R))
        (RatFunc.algebraMap_ne_zero hqm.ne_zero)).mp (RatFunc.num_div_denom R)
  have hden := Polynomial.eq_of_monic_of_associated (RatFunc.monic_denom R) hqm
    (associated_of_dvd_dvd (RatFunc.denom_div_dvd p q)
      (hcop.symm.dvd_of_dvd_mul_left ⟨R.num, by rw [← hmul]; ring⟩))
  exact ⟨mul_right_cancel₀ hqm.ne_zero (by rw [hmul, hden]), hden⟩

/-- Witness for $R(X) = X^2$: sphere degree $2$, fixed-point set $\{0, 1, \infty\}$,
superattracting fixed points $0$ and $\infty$ of index $1$, and repelling fixed point $1$ of
index $-1$. -/
theorem sphereFixedPoints_and_index_X_sq :
    let R : RatFunc ℂ := RatFunc.X ^ 2
    R.sphereDegree = 2 ∧
      (R.sphereFixedPoints : Set (OnePoint ℂ)) =
        {((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞} ∧
      rationalFixedPtIndex R (0 : ℂ) = 1 ∧
      rationalFixedPtIndex R (1 : ℂ) = -1 ∧
      rationalFixedPtIndex R ∞ = 1 ∧
      sphereMultiplier (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R) ∞ = 0 := by
  set R : RatFunc ℂ := RatFunc.X ^ 2
  have hR_alg : R = algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X ^ 2) := by simp [R, map_pow]
  have hnum : R.num = Polynomial.X ^ 2 := by rw [hR_alg, RatFunc.num_algebraMap]
  have hden : R.denom = 1 := by rw [hR_alg, RatFunc.denom_algebraMap]
  have hdeg : R.sphereDegree = 2 := by simp [RatFunc.sphereDegree_def, hnum, hden]
  have hR_ne := RatFunc.ne_X_of_two_le_sphereDegree (R := R) (by omega)
  have hinf : TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R ∞ = ∞ := by
    rw [RatFunc.ratFuncEquiv_infty_eq_infty_iff, hnum, hden]; norm_num
  have hfin : R.finiteFixedPoints = {0, 1} := by
    ext z
    rw [RatFunc.mem_finiteFixedPoints_iff hR_ne, hnum, hden]
    simp only [Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, mul_one,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hz ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> norm_num⟩
    rcases mul_eq_zero.mp (show z * (z - 1) = 0 by linear_combination -hz) with rfl | h1
    · exact Or.inl rfl
    · exact Or.inr (sub_eq_zero.mp h1)
  have hsphere :
      (R.sphereFixedPoints : Set (OnePoint ℂ)) =
        {((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞} := by
    ext x
    induction x using OnePoint.rec with
    | infty => simp [hinf]
    | coe z => simp [hfin]
  have heval_eq : ValueDistribution.evalRatFunc R = (Polynomial.X ^ 2 : ℂ[X]).eval := by
    ext z; simp [ValueDistribution.evalRatFunc_def, hnum, hden]
  have hfix0 := (RatFunc.mem_finiteFixedPoints_iff_ratFuncEquiv hR_ne (z := 0)).mp
    (by rw [hfin]; simp)
  have hfix1 := (RatFunc.mem_finiteFixedPoints_iff_ratFuncEquiv hR_ne (z := 1)).mp
    (by rw [hfin]; simp)
  have hmul_inf :
      sphereMultiplier (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R) ∞ = 0 :=
    sphereMultiplier_ratFuncEquiv_infty_of_lt hinf (by rw [hnum, hden]; norm_num)
  have hidx_inf : rationalFixedPtIndex R ∞ = 1 := by
    rw [rationalFixedPtIndex_of_sphereMultiplier_ne_one hinf
        (by rw [hmul_inf]; exact zero_ne_one),
      hmul_inf, sub_zero, inv_one]
  have hidx0 : rationalFixedPtIndex R (0 : ℂ) = 1 := by
    rw [rationalFixedPtIndex_coe_of_isFixedPt hfix0, heval_eq]
    exact isIsolatedHolomorphicFixedPt_and_index_X_sq.2.1
  have hidx1 : rationalFixedPtIndex R (1 : ℂ) = -1 := by
    rw [rationalFixedPtIndex_coe_of_isFixedPt hfix1, heval_eq]
    exact isIsolatedHolomorphicFixedPt_and_index_X_sq.2.2.2
  exact ⟨hdeg, hsphere, hidx0, hidx1, hidx_inf, hmul_inf⟩

/-- Witness for $R(X) = X + X^2$: sphere degree $2$, fixed-point set $\{0, \infty\}$, parabolic
finite fixed point $0$ of multiplier $1$ and index $0$, and superattracting fixed point $\infty$
of index $1$. -/
theorem sphereFixedPoints_and_index_X_add_X_sq :
    let R : RatFunc ℂ := RatFunc.X + RatFunc.X ^ 2
    R.sphereDegree = 2 ∧
      (R.sphereFixedPoints : Set (OnePoint ℂ)) = {((0 : ℂ) : OnePoint ℂ), ∞} ∧
      sphereMultiplier (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R) (0 : ℂ) = 1 ∧
      rationalFixedPtIndex R (0 : ℂ) = 0 ∧
      rationalFixedPtIndex R ∞ = 1 := by
  set R : RatFunc ℂ := RatFunc.X + RatFunc.X ^ 2
  have hR_alg : R = algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X + Polynomial.X ^ 2) := by
    simp [R, map_add, map_pow]
  have hnum : R.num = Polynomial.X + Polynomial.X ^ 2 := by rw [hR_alg, RatFunc.num_algebraMap]
  have hden : R.denom = 1 := by rw [hR_alg, RatFunc.denom_algebraMap]
  have hP_deg : R.num.natDegree = 2 := by
    rw [hnum, Polynomial.natDegree_add_eq_right_of_natDegree_lt (by simp),
      Polynomial.natDegree_X_pow]
  have hdeg : R.sphereDegree = 2 := by
    rw [RatFunc.sphereDegree_def, hP_deg, hden, Polynomial.natDegree_one, max_eq_left (by omega)]
  have hR_ne := RatFunc.ne_X_of_two_le_sphereDegree (R := R) (by omega)
  have hinf : TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R ∞ = ∞ := by
    rw [RatFunc.ratFuncEquiv_infty_eq_infty_iff, hP_deg, hden, Polynomial.natDegree_one]; omega
  have hfin : R.finiteFixedPoints = {0} := by
    ext z
    rw [RatFunc.mem_finiteFixedPoints_iff hR_ne, hnum, hden]
    simp only [Polynomial.eval_one, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow,
      mul_one, Finset.mem_singleton]
    exact ⟨fun hz ↦ sq_eq_zero_iff.mp (by linear_combination -hz), fun hz ↦ by simp [hz]⟩
  have hsphere : (R.sphereFixedPoints : Set (OnePoint ℂ)) = {((0 : ℂ) : OnePoint ℂ), ∞} := by
    ext x
    induction x using OnePoint.rec with
    | infty => simp [hinf]
    | coe z => simp [hfin]
  have heval_eq : ValueDistribution.evalRatFunc R =
      (Polynomial.X + Polynomial.X ^ 2 : ℂ[X]).eval := by
    ext z; simp [ValueDistribution.evalRatFunc_def, hnum, hden]
  have hfix0 := (RatFunc.mem_finiteFixedPoints_iff_ratFuncEquiv hR_ne (z := 0)).mp
    (by rw [hfin]; simp)
  have hmul0 :
      sphereMultiplier (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R)
        (0 : ℂ) = 1 := by
    rw [sphereMultiplier_ratFuncEquiv_coe (z := 0) (by simp [hden]), heval_eq]
    simp
  have hidx0 : rationalFixedPtIndex R (0 : ℂ) = 0 := by
    rw [rationalFixedPtIndex_coe_of_isFixedPt hfix0, heval_eq]
    exact fixedPointFinset_and_index_X_add_X_sq.2.2.2
  have hmul_inf :
      sphereMultiplier (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R) ∞ = 0 :=
    sphereMultiplier_ratFuncEquiv_infty_of_lt hinf
      (by rw [hP_deg, hden, Polynomial.natDegree_one]; omega)
  have hidx_inf : rationalFixedPtIndex R ∞ = 1 := by
    rw [rationalFixedPtIndex_of_sphereMultiplier_ne_one hinf
        (by rw [hmul_inf]; exact zero_ne_one),
      hmul_inf, sub_zero, inv_one]
  exact ⟨hdeg, hsphere, hmul0, hidx0, hidx_inf⟩

/-- Witness for $R(X) = X^2 / (X + 1)$: sphere degree $2$, fixed-point set $\{0, \infty\}$ of
cardinality $2 < \deg(R) + 1$, superattracting fixed point $0$ of index $1$, and parabolic fixed
point $\infty$ of multiplier $1$ and index $0$. -/
theorem sphereFixedPoints_and_index_X_sq_div_X_add_one :
    let R : RatFunc ℂ := RatFunc.X ^ 2 / (RatFunc.X + 1)
    R.sphereDegree = 2 ∧
      (R.sphereFixedPoints : Set (OnePoint ℂ)) = {((0 : ℂ) : OnePoint ℂ), ∞} ∧
      R.sphereFixedPoints.card = 2 ∧
      rationalFixedPtIndex R (0 : ℂ) = 1 ∧
      sphereMultiplier (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R) ∞ = 1 ∧
      rationalFixedPtIndex R ∞ = 0 := by
  set R : RatFunc ℂ := RatFunc.X ^ 2 / (RatFunc.X + 1)
  have hR_alg : R =
      algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X ^ 2) /
        algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X + 1) := by
    simp [R, map_add, map_pow, map_one]
  obtain ⟨hnum, hden⟩ := num_denom_of_isCoprime_monic
    (p := Polynomial.X ^ 2) (q := Polynomial.X + 1) ⟨1, 1 - Polynomial.X, by ring⟩
    (Polynomial.monic_X_add_C (1 : ℂ))
  rw [← hR_alg] at hnum hden
  have hden_deg : R.denom.natDegree = 1 := by
    rw [hden, ← Polynomial.C_1, Polynomial.natDegree_X_add_C]
  have hdeg : R.sphereDegree = 2 := by
    rw [RatFunc.sphereDegree_def, hnum, Polynomial.natDegree_X_pow, hden_deg]
    norm_num
  have hR_ne := RatFunc.ne_X_of_two_le_sphereDegree (R := R) (by omega)
  have hinf : TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R ∞ = ∞ := by
    rw [RatFunc.ratFuncEquiv_infty_eq_infty_iff, hnum, Polynomial.natDegree_X_pow, hden_deg]
    norm_num
  have hfin : R.finiteFixedPoints = {0} := by
    ext z
    rw [RatFunc.mem_finiteFixedPoints_iff hR_ne, hnum, hden]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow,
      Finset.mem_singleton]
    exact ⟨fun hz ↦ by linear_combination hz, fun hz ↦ by simp [hz]⟩
  have hsphere : (R.sphereFixedPoints : Set (OnePoint ℂ)) = {((0 : ℂ) : OnePoint ℂ), ∞} := by
    ext x
    induction x using OnePoint.rec with
    | infty => simp [hinf]
    | coe z => simp [hfin]
  have hcard : R.sphereFixedPoints.card = 2 := by
    rw [RatFunc.card_sphereFixedPoints_of_infty_eq_infty hinf, hfin, Finset.card_singleton]
  have hfix0 := (RatFunc.mem_finiteFixedPoints_iff_ratFuncEquiv hR_ne (z := 0)).mp
    (by rw [hfin]; simp)
  have hdz0 : R.denom.eval 0 ≠ 0 := by simp [hden]
  have hmul0 :
      sphereMultiplier (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R)
        (0 : ℂ) = 0 := by
    rw [sphereMultiplier_ratFuncEquiv_coe (z := 0) hdz0,
      funext (ValueDistribution.evalRatFunc_def R)]
    have hd := (R.num.hasDerivAt 0).div (R.denom.hasDerivAt 0) hdz0
    change deriv ((fun w ↦ R.num.eval w) / fun w ↦ R.denom.eval w) 0 = 0
    rw [hd.deriv, hnum, hden]
    simp
  have hidx0 : rationalFixedPtIndex R (0 : ℂ) = 1 := by
    rw [rationalFixedPtIndex_of_sphereMultiplier_ne_one hfix0 (by rw [hmul0]; exact zero_ne_one),
      hmul0, sub_zero, inv_one]
  have hmul_inf :
      sphereMultiplier (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R) ∞ = 1 := by
    have heq : R.denom.natDegree = R.num.natDegree - 1 := by
      rw [hden_deg, hnum, Polynomial.natDegree_X_pow]
    rw [sphereMultiplier_ratFuncEquiv_infty_of_eq hinf heq, hnum, Polynomial.leadingCoeff_X_pow,
      inv_one]
  have hidx_inf : rationalFixedPtIndex R ∞ = 0 := by
    have hsum := sum_rationalFixedPtIndex_eq_one hR_ne
    rw [RatFunc.sum_sphereFixedPoints_of_infty_eq_infty hinf, hfin, Finset.sum_singleton,
      hidx0] at hsum
    linear_combination hsum
  exact ⟨hdeg, hsphere, hcard, hidx0, hmul_inf, hidx_inf⟩

end Witnesses

end Dynamics

end
