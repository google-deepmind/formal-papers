module

public import PaperLib.Dynamics.LocalHolomorphicDynamics.HolomorphicIndex
public import PaperLib.Dynamics.RationalParameterTeichmuller.FixedPointMultiplicity

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Basic
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Contour.Residue.Theorem

/-!
# The Residue Fixed-Point Index and Real Non-Attractive Multipliers

Projective residue fixed-point index `Dynamics.RatMap.residueFixedPtIndex` on
$\mathbb{P}^1(\mathbb{C})$ for degree-$d$ rational maps $f \in \mathrm{Rat}_d(\mathbb{C})$ (defined
at both simple and multiple/parabolic fixed points via Cauchy residues in the standard affine and
reciprocal holomorphic charts), small-circle contour integral representations, agreement with
$(1 - \lambda(f, z))^{-1}$ at simple fixed points, $\mathrm{GL}_2(\mathbb{C})$ and
$\mathrm{PGL}_2(\mathbb{C})$ Möbius conjugacy invariance, Milnor's unrestricted rational holomorphic
fixed-point formula $\sum_{z \in \mathrm{Fix}(f)} \iota_{\mathrm{res}}(f, z) = 1$, the
Coelho–Kalantari and Kumar–Nayak real non-attractive fixed-point theorems, dual real/imaginary
multiplier balance laws, and the sharpness counterexample $z \mapsto z^{-(n - 1)}$ ($n \ge 3$).

## Main declarations
- `Dynamics.RatMap.residueFixedPtIndex`,
  `Dynamics.RatMap.residueFixedPtIndex_mkPair_infty_eq_reciprocalChartMap`,
  `Dynamics.RatMap.residueFixedPtIndex_swapGL_infty`.
- `Dynamics.RatMap.isIsolatedHolomorphicFixedPt_eval_div_of_mem_fixedPoints`,
  `Dynamics.RatMap.eventually_residueFixedPtIndex_mkPair_finite_eq_circleIntegral`,
  `Dynamics.RatMap.residueFixedPtIndex_mkPair_finite_eq_circleIntegral`,
  `Dynamics.RatMap.IsSimpleFixedPt.residueFixedPtIndex_eq`,
  `Dynamics.RatMap.IsSuperattractingFixedPt.residueFixedPtIndex_eq_one`,
  `Polynomial.residueFixedPtIndex_toRatMap_finite`, `Polynomial.residueFixedPtIndex_toRatMap_infty`.
- `Dynamics.RatMap.residueFixedPtIndex_gl_smul`, `Dynamics.RatMap.residueFixedPtIndex_smul`,
  `Dynamics.IsMobiusConjugate.exists_pgl_residueFixedPtIndex_eq`.
- `Dynamics.RatMap.IsNotIdentity.sum_residueFixedPtIndex_eq_one`,
  `Dynamics.RatMap.sum_residueFixedPtIndex_eq_one_of_two_le`.
- `Complex.re_inv_one_sub_eq_one_sub_re_div_norm_sq`,
  `Complex.im_inv_one_sub_eq_im_div_norm_sq`,
  `Dynamics.RatMap.exists_ne_superattracting_one_le_re_projMultiplier`,
  `Dynamics.RatMap.exists_fixedPoint_one_le_re_projMultiplier`,
  `Polynomial.exists_isFixedPt_one_le_re_derivative`,
  `Dynamics.RatMap.exists_ne_superattracting_re_projMultiplier_le_one`,
  `Polynomial.exists_isFixedPt_re_derivative_le_one`,
  `Dynamics.RatMap.exists_re_projMultiplier_lt_one_of_forall_ne_one`,
  `Polynomial.exists_re_derivative_lt_one_of_one_lt_re`,
  `Dynamics.RatMap.exists_nonneg_im_projMultiplier`,
  `Dynamics.RatMap.exists_im_projMultiplier_le_zero`,
  `Polynomial.exists_isFixedPt_nonneg_im_derivative`,
  `Dynamics.RatMap.invPowRatMap`,
  `Dynamics.RatMap.re_projMultiplier_invPowRatMap_lt_one`,
  `Dynamics.RatMap.not_exists_isSuperattractingFixedPt_invPowRatMap`,
  `Dynamics.RatMap.invPowRatMap_three_witness`.

## References

* Mohd Vaseem, *Real non-attractive fixed point conjecture for complex harmonic functions*,
  arXiv:2507.18414 (2025) (source licensed under CC BY 4.0).
-/
open Filter Topology Metric Complex
open scoped Matrix MatrixGroups Pointwise Polynomial Real

public section

namespace Dynamics
namespace RatMap

section DefsAndCharts
open Polynomial
variable {d : ℕ}

private lemma analyticAt_poly_eval (P : ℂ[X]) (z : ℂ) : AnalyticAt ℂ P.eval z :=
  P.differentiable.differentiableOn.analyticAt Filter.univ_mem

private lemma analyticAt_eval_div {p q : ℂ[X]} {z : ℂ} (hqz : q.eval z ≠ 0) :
    AnalyticAt ℂ (fun w : ℂ ↦ p.eval w / q.eval w) z := by
  simp only [div_eq_mul_inv]
  exact (analyticAt_poly_eval p z).fun_mul ((analyticAt_poly_eval q z).inv hqz)

/-- Projective residue fixed-point index $\iota_{\mathrm{res}}(f, z) \in \mathbb{C}$ of
$f = [p : q]_d \in \mathrm{Rat}_d(\mathbb{C})$ at $z \in \mathbb{P}^1(\mathbb{C})$, defined via
Cauchy residues of $(w - \tilde{f}(w))^{-1}$ in the affine and $w = 1/z$ charts on $\mathrm{Fix}(f)$
and equal to $0$ outside $\mathrm{Fix}(f)$. -/
noncomputable def residueFixedPtIndex (f : RatMap d ℂ) (z : P1 ℂ) : ℂ :=
  Quotient.liftOn f
    (fun pq ↦ by
      classical
      exact match z with
      | P1.finite x =>
        if P1.finite x ∈ (mkPair pq.val.1 pq.val.2 pq.property).fixedPoints then
          Dynamics.holomorphicFixedPtIndex (fun w : ℂ ↦ pq.val.1.eval w / pq.val.2.eval w) x
        else 0
      | P1.infty =>
        if P1.infty ∈ (mkPair pq.val.1 pq.val.2 pq.property).fixedPoints then
          Dynamics.holomorphicFixedPtIndex
            (fun w : ℂ ↦ (reflect d pq.val.2).eval w / (reflect d pq.val.1).eval w) 0
        else 0)
    fun pq₁ pq₂ ⟨u, hp, hq⟩ ↦ by
      classical
      have hmk : mkPair pq₂.val.1 pq₂.val.2 pq₂.property =
          mkPair pq₁.val.1 pq₁.val.2 pq₁.property :=
        ((mkPair_eq_mkPair_iff _ _).mpr ⟨u, hp, hq⟩).symm
      cases z with
      | finite x =>
        dsimp only
        have hfn : (fun w : ℂ ↦ pq₂.val.1.eval w / pq₂.val.2.eval w) =
            fun w : ℂ ↦ pq₁.val.1.eval w / pq₁.val.2.eval w := by
          funext w; simp [hp, hq, mul_div_mul_left _ _ u.ne_zero]
        rw [hmk, hfn]
      | infty =>
        dsimp only
        have hr (r : ℂ[X]) : reflect d (C (u : ℂ) * r) = C (u : ℂ) * reflect d r := by
          ext j; simp [coeff_reflect]
        have hfn : (fun w : ℂ ↦ (reflect d pq₂.val.2).eval w / (reflect d pq₂.val.1).eval w) =
            fun w : ℂ ↦ (reflect d pq₁.val.2).eval w / (reflect d pq₁.val.1).eval w := by
          funext w; simp [hp, hq, hr, mul_div_mul_left _ _ u.ne_zero]
        rw [hmk, hfn]

/-- Formula for `RatMap.residueFixedPtIndex` at an affine fixed point `P1.finite x`. -/
lemma residueFixedPtIndex_mkPair_finite_of_mem {p q : ℂ[X]} {h : IsRationalMapPair d p q} {x : ℂ}
    (hx : P1.finite x ∈ (mkPair p q h).fixedPoints) :
    (mkPair p q h).residueFixedPtIndex (P1.finite x) =
      Dynamics.holomorphicFixedPtIndex (fun w : ℂ ↦ p.eval w / q.eval w) x := by
  classical exact ite_eq_left hx

/-- Formula for `RatMap.residueFixedPtIndex` at `P1.infty` when $\infty \in \mathrm{Fix}(f)$. -/
lemma residueFixedPtIndex_mkPair_infty_of_mem {p q : ℂ[X]} {h : IsRationalMapPair d p q}
    (hinf : P1.infty ∈ (mkPair p q h).fixedPoints) :
    (mkPair p q h).residueFixedPtIndex P1.infty =
      Dynamics.holomorphicFixedPtIndex
        (fun w : ℂ ↦ (reflect d q).eval w / (reflect d p).eval w) 0 := by
  classical exact ite_eq_left hinf

/-- Outside `f.fixedPoints`, `RatMap.residueFixedPtIndex` vanishes. -/
lemma residueFixedPtIndex_of_notMem_fixedPoints {f : RatMap d ℂ} {z : P1 ℂ}
    (hz : z ∉ f.fixedPoints) : f.residueFixedPtIndex z = 0 := by
  classical
  induction f using RatMap.induction_on with | mk p q h =>
  cases z with
  | finite x => exact ite_eq_right hz
  | infty => exact ite_eq_right hz

/-- Conjugating $f \in \mathrm{Rat}_d(\mathbb{C})$ by `swapGL ℂ` transports `residueFixedPtIndex`
at `P1.infty` to `P1.finite 0`. -/
theorem residueFixedPtIndex_swapGL_infty (f : RatMap d ℂ) :
    (swapGL ℂ • f).residueFixedPtIndex (P1.finite 0) = f.residueFixedPtIndex P1.infty := by
  induction f using RatMap.induction_on with | mk p q h =>
  have hpq := pairMobiusConj_swapGL h.natDegree_left_le h.natDegree_right_le
  by_cases hinf : P1.infty ∈ (mkPair p q h).fixedPoints
  · have h0 : P1.finite (0 : ℂ) ∈ (swapGL ℂ • mkPair p q h).fixedPoints := by
      rw [← P1.swapGL_smul_infty, fixedPoints_gl_smul]; exact Set.smul_mem_smul_set hinf
    rw [gl_smul_mkPair] at h0 ⊢
    rw [residueFixedPtIndex_mkPair_finite_of_mem h0, residueFixedPtIndex_mkPair_infty_of_mem hinf,
      congrArg Prod.fst hpq, congrArg Prod.snd hpq]
  · have h0 : P1.finite (0 : ℂ) ∉ (swapGL ℂ • mkPair p q h).fixedPoints := by
      rwa [← P1.swapGL_smul_infty, fixedPoints_gl_smul, Set.smul_mem_smul_set_iff]
    rw [residueFixedPtIndex_of_notMem_fixedPoints h0,
      residueFixedPtIndex_of_notMem_fixedPoints hinf]

/-- Reciprocal-chart bridge at `P1.infty`: when $\infty \in \mathrm{Fix}([p : q]_d)$,
`residueFixedPtIndex` at `P1.infty` agrees with `Dynamics.holomorphicFixedPtIndex` of
`Polynomial.reciprocalChartMap p q` at $0$. -/
theorem residueFixedPtIndex_mkPair_infty_eq_reciprocalChartMap {p q : ℂ[X]}
    {h : IsRationalMapPair d p q} (hinf : P1.infty ∈ (mkPair p q h).fixedPoints) :
    (mkPair p q h).residueFixedPtIndex P1.infty =
      Dynamics.holomorphicFixedPtIndex (Polynomial.reciprocalChartMap p q) 0 := by
  rw [residueFixedPtIndex_mkPair_infty_of_mem hinf]
  exact Dynamics.holomorphicFixedPtIndex_congr
    (eventuallyEq_reciprocalChartMap_nhds_zero h hinf).symm

end DefsAndCharts

section ContourAndSimple
open Polynomial
variable {d : ℕ}

/-- Every affine fixed point `P1.finite x` of a non-identity rational map `[p : q]_d` is an
isolated holomorphic fixed point of $w \mapsto p(w) / q(w)$. -/
theorem isIsolatedHolomorphicFixedPt_eval_div_of_mem_fixedPoints {p q : ℂ[X]}
    {h : IsRationalMapPair d p q} (hf : (mkPair p q h).IsNotIdentity) {x : ℂ}
    (hx : P1.finite x ∈ (mkPair p q h).fixedPoints) :
    Dynamics.IsIsolatedHolomorphicFixedPt (fun w : ℂ ↦ p.eval w / q.eval w) x := by
  have hqx := eval_right_ne_zero_of_finite_mem_fixedPoints hx
  have hev := (finite_mem_fixedPoints_mkPair_iff p q h x).mp hx
  rw [eval_fixedPtPoly, sub_eq_zero] at hev
  have hfix : Function.IsFixedPt (fun w : ℂ ↦ p.eval w / q.eval w) x := by
    change p.eval x / q.eval x = x; rw [← hev, mul_div_cancel_right₀ _ hqx]
  refine ⟨analyticAt_eval_div hqx, hfix, fun hid ↦ ?_⟩
  rw [isNotIdentity_mkPair_iff] at hf
  have hq_ne : ∀ᶠ w : ℂ in 𝓝 x, q.eval w ≠ 0 :=
    (analyticAt_poly_eval q x).continuousAt.eventually_ne hqx
  have hH_ev : (fixedPtPoly p q).eval =ᶠ[𝓝 x] (0 : ℂ[X]).eval := by
    filter_upwards [hid, hq_ne] with w hw hqw
    rw [eval_fixedPtPoly, eval_zero, (div_eq_iff hqw).mp hw, id_eq, sub_self]
  have hanH : AnalyticOnNhd ℂ (fixedPtPoly p q).eval Set.univ :=
    fun w _ ↦ analyticAt_poly_eval (fixedPtPoly p q) w
  have heqOn : Set.EqOn (fixedPtPoly p q).eval (0 : ℂ[X]).eval Set.univ :=
    hanH.eqOn_of_preconnected_of_eventuallyEq
      (fun w _ ↦ analyticAt_poly_eval 0 w) isPreconnected_univ (Set.mem_univ x) hH_ev
  exact hf (Polynomial.funext fun w ↦ heqOn (Set.mem_univ w))

/-- When $d \ge 1$ and $\infty$ is a fixed point of a non-identity map `[p : q]_d`, $0$ is an
isolated holomorphic fixed point of `Polynomial.reciprocalChartMap p q`. -/
theorem isIsolatedHolomorphicFixedPt_reciprocalChartMap_zero (hd : 1 ≤ d) {p q : ℂ[X]}
    {h : IsRationalMapPair d p q} (hf : (mkPair p q h).IsNotIdentity)
    (hinf : P1.infty ∈ (mkPair p q h).fixedPoints) :
    Dynamics.IsIsolatedHolomorphicFixedPt (Polynomial.reciprocalChartMap p q) 0 := by
  have h0 : P1.finite (0 : ℂ) ∈ (swapGL ℂ • mkPair p q h).fixedPoints := by
    rw [← P1.swapGL_smul_infty, fixedPoints_gl_smul]; exact Set.smul_mem_smul_set hinf
  have hni : (swapGL ℂ • mkPair p q h).IsNotIdentity :=
    (isNotIdentity_gl_smul_iff hd (swapGL ℂ) _).mpr hf
  have hpq := pairMobiusConj_swapGL h.natDegree_left_le h.natDegree_right_le
  rw [gl_smul_mkPair] at h0 hni
  have hiso := isIsolatedHolomorphicFixedPt_eval_div_of_mem_fixedPoints hni h0
  rw [congrArg Prod.fst hpq, congrArg Prod.snd hpq] at hiso
  exact hiso.congr (eventuallyEq_reciprocalChartMap_nhds_zero h hinf).symm

/-- Small-circle contour integral representation (eventual form) at an affine fixed point. -/
theorem eventually_residueFixedPtIndex_mkPair_finite_eq_circleIntegral {p q : ℂ[X]}
    {h : IsRationalMapPair d p q} (hf : (mkPair p q h).IsNotIdentity) {x : ℂ}
    (hx : P1.finite x ∈ (mkPair p q h).fixedPoints) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (mkPair p q h).residueFixedPtIndex (P1.finite x) =
      (2 * ↑Real.pi * Complex.I)⁻¹ * ∮ w in C(x, r), (w - p.eval w / q.eval w)⁻¹ := by
  rw [residueFixedPtIndex_mkPair_finite_of_mem hx]
  exact
    (isIsolatedHolomorphicFixedPt_eval_div_of_mem_fixedPoints hf hx).eventually_eq_circleIntegral

/-- Small-circle contour integral representation (eventual form) at `P1.infty` in the reciprocal
chart. -/
theorem eventually_residueFixedPtIndex_mkPair_infty_eq_circleIntegral (hd : 1 ≤ d) {p q : ℂ[X]}
    {h : IsRationalMapPair d p q} (hf : (mkPair p q h).IsNotIdentity)
    (hinf : P1.infty ∈ (mkPair p q h).fixedPoints) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (mkPair p q h).residueFixedPtIndex P1.infty =
      (2 * ↑Real.pi * Complex.I)⁻¹ *
        ∮ w in C(0, r), (w - Polynomial.reciprocalChartMap p q w)⁻¹ := by
  rw [residueFixedPtIndex_mkPair_infty_eq_reciprocalChartMap hinf]
  exact
    (isIsolatedHolomorphicFixedPt_reciprocalChartMap_zero hd hf hinf).eventually_eq_circleIntegral

/-- Explicit-radius contour integral representation at an affine fixed point: for any radius
$r > 0$ whose closed disc avoids poles of $p / q$ and other fixed points of $[p : q]_d$,
$\iota_{\mathrm{res}}([p : q]_d, x) = (2\pi\mathrm{i})^{-1} \oint_{\lvert w - x \rvert = r}
(w - p(w) / q(w))^{-1}\,\mathrm{d}w$. -/
theorem residueFixedPtIndex_mkPair_finite_eq_circleIntegral {p q : ℂ[X]}
    {h : IsRationalMapPair d p q} {x : ℂ} (hx : P1.finite x ∈ (mkPair p q h).fixedPoints) {r : ℝ}
    (hr : 0 < r) (hpole : ∀ w ∈ closedBall x r, q.eval w ≠ 0)
    (hiso : ∀ w ∈ closedBall x r, w ≠ x → P1.finite w ∉ (mkPair p q h).fixedPoints) :
    (mkPair p q h).residueFixedPtIndex (P1.finite x) =
      (2 * ↑Real.pi * Complex.I)⁻¹ * ∮ w in C(x, r), (w - p.eval w / q.eval w)⁻¹ := by
  have hmero : MeromorphicOn (fun w : ℂ ↦ (w - p.eval w / q.eval w)⁻¹) (closedBall x r) :=
    fun w hw ↦ ((analyticAt_id.sub (analyticAt_eval_div (hpole w hw))).meromorphicAt).fun_inv
  have hsupp : ∀ w ∈ closedBall x r,
      meromorphicOrderAt (fun u : ℂ ↦ (u - p.eval u / q.eval u)⁻¹) w < 0 →
      w ∈ ({x} : Finset ℂ) := by
    intro w hw hord
    rw [Finset.mem_singleton]
    by_contra hne
    have hqw := hpole w hw
    have hsub_ne : w - p.eval w / q.eval w ≠ 0 := fun h0 ↦ hiso w hw hne <| by
      rw [finite_mem_fixedPoints_mkPair_iff p q h w, eval_fixedPtPoly]
      have hw_eq : p.eval w / q.eval w = w := (sub_eq_zero.mp h0).symm
      rw [(div_eq_iff hqw).mp hw_eq, sub_self]
    have han : AnalyticAt ℂ (fun u : ℂ ↦ (u - p.eval u / q.eval u)⁻¹) w :=
      (analyticAt_id.sub (analyticAt_eval_div hqw)).inv hsub_ne
    exact absurd hord (not_lt.mpr han.meromorphicOrderAt_nonneg)
  have hthm := TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
    hr {x} hmero (by simp [mem_ball_self hr]) hsupp
  rw [Finset.sum_singleton] at hthm
  have h2pi_ne : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hthm' : TauCeti.Contour.residue (fun u : ℂ ↦ (u - p.eval u / q.eval u)⁻¹) x =
      (2 * ↑Real.pi * Complex.I)⁻¹ * ∮ w in C(x, r), (w - p.eval w / q.eval w)⁻¹ := by
    rw [hthm, inv_mul_cancel_left₀ h2pi_ne]
  rw [residueFixedPtIndex_mkPair_finite_of_mem hx, Dynamics.holomorphicFixedPtIndex_def, hthm']

/-- At every simple fixed point $z \in \mathbb{P}^1(\mathbb{C})$ of
$f \in \mathrm{Rat}_d(\mathbb{C})$ ($d \ge 1$), $\iota_{\mathrm{res}}(f, z) =
(1 - \lambda(f, z))^{-1}$. -/
theorem IsSimpleFixedPt.residueFixedPtIndex_eq (hd : 1 ≤ d) {f : RatMap d ℂ} {z : P1 ℂ}
    (hz : f.IsSimpleFixedPt z) :
    f.residueFixedPtIndex z = (1 - f.projMultiplier z)⁻¹ := by
  have hfin : ∀ {f₀ : RatMap d ℂ} {x : ℂ}, f₀.IsSimpleFixedPt (P1.finite x) →
      f₀.residueFixedPtIndex (P1.finite x) = (1 - f₀.projMultiplier (P1.finite x))⁻¹ := by
    intro f₀ x hx
    induction f₀ using RatMap.induction_on with | mk p q h =>
    rcases hx with ⟨hmem, hmul⟩
    have hqx := eval_right_ne_zero_of_finite_mem_fixedPoints hmem
    have hev := (finite_mem_fixedPoints_mkPair_iff p q h x).mp hmem
    rw [eval_fixedPtPoly, sub_eq_zero] at hev
    have hfp : Function.IsFixedPt (fun w : ℂ ↦ p.eval w / q.eval w) x := by
      change p.eval x / q.eval x = x; rw [← hev, mul_div_cancel_right₀ _ hqx]
    have hder := (hasDerivAt_div_projMultiplier hmem).deriv
    rw [residueFixedPtIndex_mkPair_finite_of_mem hmem,
      Dynamics.holomorphicFixedPtIndex_of_deriv_ne_one (analyticAt_eval_div hqx) hfp (hder ▸ hmul),
      hder]
  cases z with
  | finite x => exact hfin hz
  | infty =>
    have hz0 : (swapGL ℂ • f).IsSimpleFixedPt (P1.finite 0) := by
      rwa [← P1.swapGL_smul_infty, isSimpleFixedPt_gl_smul hd]
    rw [← residueFixedPtIndex_swapGL_infty, hfin hz0, ← P1.swapGL_smul_infty,
      projMultiplier_gl_smul hd]

/-- At every simple fixed point ($d \ge 1$), `residueFixedPtIndex` agrees with the algebraic
expression `RatMap.holomorphicIndex`. -/
theorem IsSimpleFixedPt.residueFixedPtIndex_eq_holomorphicIndex (hd : 1 ≤ d) {f : RatMap d ℂ}
    {z : P1 ℂ} (hz : f.IsSimpleFixedPt z) :
    f.residueFixedPtIndex z = f.holomorphicIndex z :=
  hz.residueFixedPtIndex_eq hd

/-- At every projective superattracting fixed point ($d \ge 1$), $\iota_{\mathrm{res}}(f, z) =
1$. -/
theorem IsSuperattractingFixedPt.residueFixedPtIndex_eq_one (hd : 1 ≤ d) {f : RatMap d ℂ}
    {z : P1 ℂ} (hz : f.IsSuperattractingFixedPt z) :
    f.residueFixedPtIndex z = 1 := by
  rw [hz.isSimpleFixedPt.residueFixedPtIndex_eq hd, hz.projMultiplier_eq_zero, sub_zero, inv_one]

end ContourAndSimple

end RatMap
end Dynamics

namespace Polynomial

/-- For any nonzero complex polynomial $P \in \mathbb{C}[X]$ and any $x \in \mathbb{C}$, the
residue fixed-point index of `P.toRatMap hP` at `P1.finite x` equals
`Dynamics.holomorphicFixedPtIndex P.eval x`. -/
@[simp] theorem residueFixedPtIndex_toRatMap_finite {P : ℂ[X]} (hP : P ≠ 0) (x : ℂ) :
    (P.toRatMap hP).residueFixedPtIndex (P1.finite x) =
      Dynamics.holomorphicFixedPtIndex P.eval x := by
  by_cases hx : Function.IsFixedPt P.eval x
  · have hmem : P1.finite x ∈ (P.toRatMap hP).fixedPoints :=
      (finite_mem_fixedPoints_toRatMap_iff P hP x).mpr hx
    rw [toRatMap_def] at hmem ⊢
    rw [Dynamics.RatMap.residueFixedPtIndex_mkPair_finite_of_mem hmem]
    exact Dynamics.holomorphicFixedPtIndex_congr (Eventually.of_forall fun w ↦ by simp)
  · have hmem : P1.finite x ∉ (P.toRatMap hP).fixedPoints :=
      mt (finite_mem_fixedPoints_toRatMap_iff P hP x).mp hx
    rw [Dynamics.RatMap.residueFixedPtIndex_of_notMem_fixedPoints hmem,
      Dynamics.holomorphicFixedPtIndex_of_not_isFixedPt
        (P.differentiable.differentiableOn.analyticAt Filter.univ_mem) hx]

/-- For every complex polynomial $P \in \mathbb{C}[X]$ of degree $\deg P \ge 2$, the residue
fixed-point index of `P.toRatMap hP` at $\infty$ equals $1$. -/
theorem residueFixedPtIndex_toRatMap_infty {P : ℂ[X]} (hP : P ≠ 0) (hd : 2 ≤ P.natDegree) :
    (P.toRatMap hP).residueFixedPtIndex P1.infty = 1 :=
  (Dynamics.RatMap.isSuperattractingFixedPt_toRatMap_infty hP hd).residueFixedPtIndex_eq_one
    (by omega)

end Polynomial

namespace Dynamics
namespace RatMap

section MobiusInvariance
open Polynomial
variable {d : ℕ}

private lemma residueFixedPtIndex_eq_zero_of_not_isNotIdentity (hd : 1 ≤ d) {f : RatMap d ℂ}
    (hf : ¬ f.IsNotIdentity) (z : P1 ℂ) : f.residueFixedPtIndex z = 0 := by
  induction f using RatMap.induction_on with | mk p q h =>
  rw [isNotIdentity_mkPair_iff, not_not] at hf
  have hp_eq : p = X * q := (sub_eq_zero.mp hf).symm
  obtain ⟨a, b, hab⟩ := hp_eq ▸ h.isCoprime
  have hunit : IsUnit q := .of_mul_eq_one (a * X + b) (by linear_combination hab)
  have hq0 : q.natDegree = 0 := natDegree_eq_zero_of_isUnit hunit
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hq0
  have hc0 : c ≠ 0 := fun hc ↦ hunit.ne_zero (by simp [hc])
  have hp1 : p.natDegree = 1 := by
    rw [hp_eq, natDegree_mul X_ne_zero hunit.ne_zero, natDegree_X, hq0]
  have hd1 : d = 1 := by have hmax := h.max_natDegree; rw [hp1, hq0] at hmax; omega
  subst hd1
  have hid_idx (x : ℂ) : Dynamics.holomorphicFixedPtIndex (id : ℂ → ℂ) x = 0 := by
    rw [Dynamics.holomorphicFixedPtIndex_def]
    have h0 : (fun z : ℂ ↦ (z - id z)⁻¹) = fun _ ↦ 0 := by funext w; simp
    rw [h0]; exact TauCeti.Contour.residue_eq_zero_of_analyticAt analyticAt_const
  by_cases hz : z ∈ (mkPair p (C c) h).fixedPoints
  · cases z with
    | finite x =>
      rw [residueFixedPtIndex_mkPair_finite_of_mem hz]
      have hfn : (fun w : ℂ ↦ p.eval w / (C c).eval w) = id := by
        funext w; rw [hp_eq, eval_mul, eval_X, eval_C, mul_div_cancel_right₀ _ hc0]; rfl
      rw [hfn, hid_idx]
    | infty =>
      rw [residueFixedPtIndex_mkPair_infty_of_mem hz]
      have hrC : reflect 1 (C c) = C c * X := by
        ext j; rcases j with _ | _ | j <;> simp [coeff_C]
      have hrp : reflect 1 p = C c := by
        rw [hp_eq, mul_comm]; ext j; rcases j with _ | _ | j <;> simp [coeff_C]
      have hfn : (fun w : ℂ ↦ (reflect 1 (C c)).eval w / (reflect 1 p).eval w) = id := by
        funext w; rw [hrC, hrp, eval_mul, eval_C, eval_X, mul_div_cancel_left₀ _ hc0]; rfl
      rw [hfn, hid_idx]
  · exact residueFixedPtIndex_of_notMem_fixedPoints hz

private lemma residueFixedPtIndex_gl_smul_finite_finite (g : GL (Fin 2) ℂ) {f : RatMap d ℂ}
    (hf : f.IsNotIdentity) {x y : ℂ} (hx : P1.finite x ∈ f.fixedPoints)
    (hgy : g • P1.finite x = P1.finite y) :
    (g • f).residueFixedPtIndex (P1.finite y) = f.residueFixedPtIndex (P1.finite x) := by
  induction f using RatMap.induction_on with | mk p q h =>
  have hgy_mem : P1.finite y ∈ (g • mkPair p q h).fixedPoints := by
    rw [← hgy, fixedPoints_gl_smul]; exact Set.smul_mem_smul_set hx
  rw [gl_smul_mkPair] at hgy_mem ⊢
  set p' := (pairMobiusConj d g (p, q)).1
  set q' := (pairMobiusConj d g (p, q)).2
  set h' := h.pairMobiusConj g
  set D_x : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * x + (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  have hDx : D_x ≠ 0 := fun h0 ↦ P1.infty_ne_finite y
    ((P1.smul_finite_of_eq_zero h0).symm.trans hgy)
  let φ : ℂ → ℂ := fun w ↦
    ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * w + (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) /
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * w + (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1)
  have hφx : φ x = y :=
    P1.finite_inj.mp ((P1.smul_finite_of_ne_zero hDx).symm.trans hgy)
  have hφ_an : AnalyticAt ℂ φ x := by
    simp only [φ, div_eq_mul_inv]
    exact (((analyticAt_const.fun_mul analyticAt_id).fun_add analyticAt_const).fun_mul
      (((analyticAt_const.fun_mul analyticAt_id).fun_add analyticAt_const).inv hDx))
  have hφ_hd : HasDerivAt φ ((g.det : ℂ) / D_x ^ 2) x := by
    have hd1 : HasDerivAt
        (fun w : ℂ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * w + (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
        ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) x := by
      simpa using ((hasDerivAt_id x).const_mul ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0)).add_const
        ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
    have hd2 : HasDerivAt
        (fun w : ℂ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * w + (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1)
        ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) x := by
      simpa using ((hasDerivAt_id x).const_mul ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0)).add_const
        ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1)
    convert hd1.div hd2 hDx using 1
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; dsimp only [D_x]; ring
  have hφ' : deriv φ x ≠ 0 :=
    hφ_hd.deriv ▸ div_ne_zero g.det.ne_zero (pow_ne_zero 2 hDx)
  let R₁ : ℂ → ℂ := fun w ↦ p.eval w / q.eval w
  let R₂ : ℂ → ℂ := fun w ↦ p'.eval w / q'.eval w
  have hR₁_iso : Dynamics.IsIsolatedHolomorphicFixedPt R₁ x :=
    isIsolatedHolomorphicFixedPt_eval_div_of_mem_fixedPoints hf hx
  have hq'y : q'.eval y ≠ 0 := eval_right_ne_zero_of_finite_mem_fixedPoints hgy_mem
  have hR₂_an : AnalyticAt ℂ R₂ (φ x) := hφx.symm ▸ analyticAt_eval_div hq'y
  have hqx : q.eval x ≠ 0 := eval_right_ne_zero_of_finite_mem_fixedPoints hx
  have hev_q : ∀ᶠ w : ℂ in 𝓝 x, q.eval w ≠ 0 :=
    (analyticAt_poly_eval q x).continuousAt.eventually_ne hqx
  have hev_den : ∀ᶠ w : ℂ in 𝓝 x,
      (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * w + (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousAt.eventually_ne hDx
  have hcont_denR : ContinuousAt
      (fun w : ℂ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * R₁ w +
        (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) x := by
    have hR₁_cont := hR₁_iso.analyticAt.continuousAt
    fun_prop
  have hev_denR : ∀ᶠ w : ℂ in 𝓝 x,
      (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * R₁ w + (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 :=
    hcont_denR.eventually_ne (by rw [hR₁_iso.isFixedPt.eq]; exact hDx)
  have hev_q' : ∀ᶠ w : ℂ in 𝓝 x, q'.eval (φ w) ≠ 0 :=
    ((analyticAt_poly_eval q' (φ x)).continuousAt.comp hφ_an.continuousAt).eventually_ne
      (by rw [Function.comp_apply, hφx]; exact hq'y)
  have hconj : φ ∘ R₁ =ᶠ[𝓝 x] R₂ ∘ φ := by
    filter_upwards [hev_q, hev_den, hev_denR, hev_q'] with w hqw hdw hdRw hq'w
    have heqP1 := evalP1_gl_smul_apply g (mkPair p q h) (P1.finite w)
    have hev1 : (mkPair p q h).evalP1 (P1.finite w) = P1.finite (R₁ w) := by
      rw [evalP1_mkPair, evalP1_finite h.natDegree_left_le h.natDegree_right_le, aeval_def,
        aeval_def, eval₂_eq_eval_map, eval₂_eq_eval_map, Algebra.algebraMap_self,
        Polynomial.map_id, Polynomial.map_id]
      exact P1.mkHom_of_ne_zero (p.eval w) hqw
    have hev2 : (mkPair p' q' h').evalP1 (P1.finite (φ w)) = P1.finite (R₂ (φ w)) := by
      rw [evalP1_mkPair, evalP1_finite h'.natDegree_left_le h'.natDegree_right_le, aeval_def,
        aeval_def, eval₂_eq_eval_map, eval₂_eq_eval_map, Algebra.algebraMap_self,
        Polynomial.map_id, Polynomial.map_id]
      exact P1.mkHom_of_ne_zero (p'.eval (φ w)) hq'w
    rw [gl_smul_mkPair, P1.smul_finite_of_ne_zero hdw, show
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * w + (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) /
        ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * w + (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) = φ w
      from rfl, hev2, hev1, P1.smul_finite_of_ne_zero hdRw] at heqP1
    exact (P1.finite_inj.mp heqP1).symm
  rw [residueFixedPtIndex_mkPair_finite_of_mem hgy_mem, residueFixedPtIndex_mkPair_finite_of_mem hx,
    ← hφx]
  exact Dynamics.holomorphicFixedPtIndex_eq_of_eventuallyEq_comp hR₁_iso hφ_an hφ' hR₂_an hconj

/-- $\mathrm{GL}_2(\mathbb{C})$-conjugacy invariance of `RatMap.residueFixedPtIndex` across all
points of $\mathbb{P}^1(\mathbb{C})$ (both simple and multiple fixed points) when $d \ge 1$. -/
@[simp] theorem residueFixedPtIndex_gl_smul (hd : 1 ≤ d) (g : GL (Fin 2) ℂ) (f : RatMap d ℂ)
    (z : P1 ℂ) : (g • f).residueFixedPtIndex (g • z) = f.residueFixedPtIndex z := by
  by_cases hz : z ∈ f.fixedPoints
  · by_cases hf : f.IsNotIdentity
    · have heq0 (w : P1 ℂ) : ∃ h : GL (Fin 2) ℂ, h • w = P1.finite 0 := by
        cases w with
        | infty => exact ⟨swapGL ℂ, P1.swapGL_smul_infty⟩
        | finite x => exact ⟨Matrix.GeneralLinearGroup.trans2 (-x), by simp⟩
      have h0 {h : GL (Fin 2) ℂ} {f₀ : RatMap d ℂ} (hf₀ : f₀.IsNotIdentity) {w : P1 ℂ}
          (hw_mem : w ∈ f₀.fixedPoints) (hw : h • w = P1.finite 0) :
          (h • f₀).residueFixedPtIndex (P1.finite 0) = f₀.residueFixedPtIndex w := by
        cases w with
        | finite x => exact residueFixedPtIndex_gl_smul_finite_finite h hf₀ hw_mem hw
        | infty =>
          have hj : (h * swapGL ℂ) • P1.finite (0 : ℂ) = P1.finite 0 := by
            rw [mul_smul, P1.swapGL_smul_finite_zero, hw]
          have hj_ni : (swapGL ℂ • f₀).IsNotIdentity :=
            (isNotIdentity_gl_smul_iff hd (swapGL ℂ) f₀).mpr hf₀
          have hj_mem : P1.finite (0 : ℂ) ∈ (swapGL ℂ • f₀).fixedPoints := by
            rw [← P1.swapGL_smul_infty, fixedPoints_gl_smul]; exact Set.smul_mem_smul_set hw_mem
          have h1 := residueFixedPtIndex_gl_smul_finite_finite (h * swapGL ℂ) hj_ni hj_mem hj
          rwa [← mul_smul, mul_assoc, swapGL_mul_self, mul_one,
            residueFixedPtIndex_swapGL_infty] at h1
      obtain ⟨h₁, hh₁⟩ := heq0 z; obtain ⟨h₂, hh₂⟩ := heq0 (g • z)
      have hgf_ni : (g • f).IsNotIdentity := (isNotIdentity_gl_smul_iff hd g f).mpr hf
      have hgz_mem : g • z ∈ (g • f).fixedPoints := by
        rw [fixedPoints_gl_smul]; exact Set.smul_mem_smul_set hz
      rw [← h0 hgf_ni hgz_mem hh₂, ← h0 hf hz hh₁]
      have hact : (h₂ * g * h₁⁻¹) • (h₁ • f) = h₂ • (g • f) := by
        rw [← mul_smul, mul_assoc, inv_mul_cancel, mul_one, mul_smul]
      have hpt : (h₂ * g * h₁⁻¹) • P1.finite (0 : ℂ) = P1.finite 0 := by
        calc (h₂ * g * h₁⁻¹) • P1.finite (0 : ℂ) = (h₂ * g) • (h₁⁻¹ • (h₁ • z)) := by
              rw [← mul_smul, hh₁]
          _ = P1.finite 0 := by rw [inv_smul_smul, mul_smul, hh₂]
      have hh₁_ni : (h₁ • f).IsNotIdentity := (isNotIdentity_gl_smul_iff hd h₁ f).mpr hf
      have hh₁_mem : P1.finite (0 : ℂ) ∈ (h₁ • f).fixedPoints := by
        rw [← hh₁, fixedPoints_gl_smul]; exact Set.smul_mem_smul_set hz
      rw [← hact]
      exact residueFixedPtIndex_gl_smul_finite_finite (h₂ * g * h₁⁻¹) hh₁_ni hh₁_mem hpt
    · have hgf : ¬ (g • f).IsNotIdentity := mt (isNotIdentity_gl_smul_iff hd g f).mp hf
      rw [residueFixedPtIndex_eq_zero_of_not_isNotIdentity hd hgf,
        residueFixedPtIndex_eq_zero_of_not_isNotIdentity hd hf]
  · have hgz : g • z ∉ (g • f).fixedPoints := by
      rwa [fixedPoints_gl_smul, Set.smul_mem_smul_set_iff]
    rw [residueFixedPtIndex_of_notMem_fixedPoints hgz, residueFixedPtIndex_of_notMem_fixedPoints hz]

/-- $\mathrm{PGL}_2(\mathbb{C})$-conjugacy invariance of `RatMap.residueFixedPtIndex` when
$d \ge 1$. -/
@[simp] theorem residueFixedPtIndex_smul (hd : 1 ≤ d) (γ : PGL(2, ℂ)) (f : RatMap d ℂ)
    (z : P1 ℂ) : (γ • f).residueFixedPtIndex (γ • z) = f.residueFixedPtIndex z :=
  Matrix.ProjGenLinGroup.induction_on γ fun g ↦ residueFixedPtIndex_gl_smul hd g f z

end MobiusInvariance
end RatMap

/-- Möbius-conjugate rational maps ($d \ge 1$) carry matching residue fixed-point indices along
the conjugating $\mathrm{PGL}_2(\mathbb{C})$ element. -/
theorem IsMobiusConjugate.exists_pgl_residueFixedPtIndex_eq {d : ℕ} (hd : 1 ≤ d)
    {f₁ f₂ : RatMap d ℂ} (h : IsMobiusConjugate f₁ f₂) :
    ∃ γ : PGL(2, ℂ), γ • f₁ = f₂ ∧
      ∀ z : P1 ℂ, f₂.residueFixedPtIndex (γ • z) = f₁.residueFixedPtIndex z := by
  rcases h with ⟨γ, rfl⟩
  exact ⟨γ, rfl, fun z ↦ RatMap.residueFixedPtIndex_smul hd γ f₁ z⟩

namespace RatMap
section GlobalFormula
open Polynomial
variable {d : ℕ}

/-- Milnor's rational holomorphic fixed-point formula: for every non-identity rational map
$f \in \mathrm{Rat}_d(\mathbb{C})$ of degree $d \ge 1$, the sum of the residue fixed-point indices
across $\mathrm{Fix}(f)$ equals $1$. -/
theorem IsNotIdentity.sum_residueFixedPtIndex_eq_one (hd : 1 ≤ d) {f : RatMap d ℂ}
    (hf : f.IsNotIdentity) :
    ∑ z ∈ hf.finite_fixedPoints.toFinset, f.residueFixedPtIndex z = 1 := by
  classical
  let A_bad : Finset ℂ :=
    hf.finite_fixedPoints.toFinset.biUnion fun | P1.finite x => {x} | P1.infty => ∅
  obtain ⟨x₀, hx₀⟩ := Infinite.exists_notMem_finset A_bad
  have hw₀ : P1.finite x₀ ∉ f.fixedPoints := fun hmem ↦ hx₀ <|
    Finset.mem_biUnion.mpr ⟨P1.finite x₀, hf.finite_fixedPoints.mem_toFinset.mpr hmem,
      Finset.mem_singleton_self x₀⟩
  obtain ⟨g, hg_inf⟩ := P1.exists_gl_smul_eq_infty (P1.finite x₀)
  have hgf_ni : (g • f).IsNotIdentity := (isNotIdentity_gl_smul_iff hd g f).mpr hf
  have hinf_notMem : P1.infty ∉ (g • f).fixedPoints := by
    rwa [← hg_inf, fixedPoints_gl_smul, Set.smul_mem_smul_set_iff]
  have hsum_conj : ∑ z ∈ hf.finite_fixedPoints.toFinset, f.residueFixedPtIndex z =
      ∑ w ∈ hgf_ni.finite_fixedPoints.toFinset, (g • f).residueFixedPtIndex w := by
    have hmap : hgf_ni.finite_fixedPoints.toFinset =
        hf.finite_fixedPoints.toFinset.map ⟨(g • ·), MulAction.injective g⟩ := by
      ext w
      simp only [Set.Finite.mem_toFinset, fixedPoints_gl_smul, Set.mem_smul_set_iff_inv_smul_mem,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun hw ↦ ⟨g⁻¹ • w, hw, smul_inv_smul g w⟩,
        fun ⟨z, hz, hgz⟩ ↦ by subst hgz; rwa [inv_smul_smul]⟩
    rw [hmap, Finset.sum_map]
    exact Finset.sum_congr rfl fun z _ ↦ (residueFixedPtIndex_gl_smul hd g f z).symm
  rw [hsum_conj]; clear hsum_conj
  generalize g • f = S at hgf_ni hinf_notMem ⊢
  revert hgf_ni hinf_notMem
  induction S using RatMap.induction_on with | mk A B hAB =>
  intro hS_ni hinf_notMem
  have hBd : B.coeff d ≠ 0 := mt (infty_mem_fixedPoints_mkPair_iff A B hAB).mpr hinf_notMem
  set H := fixedPtPoly A B
  have hH_ne : H ≠ 0 := hS_ni
  have hH_coeff : H.coeff (d + 1) = B.coeff d := by
    rw [show H = fixedPtPoly A B from rfl, fixedPtPoly_def, coeff_sub, coeff_X_mul,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hAB.natDegree_left_le), sub_zero]
  have hH_deg : H.natDegree = d + 1 := le_antisymm
    (natDegree_fixedPtPoly_le (hAB.natDegree_left_le.trans (Nat.le_succ d)) hAB.natDegree_right_le)
    (le_natDegree_of_ne_zero (hH_coeff ▸ hBd))
  have hH_lc : H.leadingCoeff = B.coeff d := by rw [leadingCoeff, hH_deg, hH_coeff]
  let Sfin : Finset ℂ := H.roots.toFinset
  have hfin_eq : hS_ni.finite_fixedPoints.toFinset = Sfin.image P1.finite := by
    ext z; cases z with
    | infty => simp [hinf_notMem]
    | finite x =>
      rw [Set.Finite.mem_toFinset, finite_mem_fixedPoints_mkPair_iff A B hAB x]
      simp [Sfin, H, mem_roots hH_ne, IsRoot.def]
  let F : ℂ → ℂ := fun w ↦ B.eval w / H.eval w
  have hterm : ∀ x ∈ Sfin,
      (mkPair A B hAB).residueFixedPtIndex (P1.finite x) = TauCeti.Contour.residue F x := by
    intro x hx
    have hx_root : H.eval x = 0 := (mem_roots hH_ne).mp (Multiset.mem_toFinset.mp hx)
    have hmem : P1.finite x ∈ (mkPair A B hAB).fixedPoints :=
      (finite_mem_fixedPoints_mkPair_iff A B hAB x).mpr hx_root
    have hBx : B.eval x ≠ 0 := eval_right_ne_zero_of_finite_mem_fixedPoints hmem
    have hevB : ∀ᶠ w : ℂ in 𝓝[≠] x, B.eval w ≠ 0 :=
      nhdsWithin_le_nhds ((analyticAt_poly_eval B x).continuousAt.eventually_ne hBx)
    rw [residueFixedPtIndex_mkPair_finite_of_mem hmem, Dynamics.holomorphicFixedPtIndex_def]
    refine TauCeti.Contour.residue_congr_nhdsNE (hevB.mono fun w hBw ↦ ?_)
    dsimp only [F, H]; rw [eval_fixedPtPoly]
    have hsub : w - A.eval w / B.eval w = (w * B.eval w - A.eval w) / B.eval w := by
      field_simp [hBw]
    rw [hsub, inv_div]
  rw [hfin_eq, Finset.sum_image (fun _ _ _ _ heq ↦ P1.finite_injective heq),
    Finset.sum_congr rfl hterm]
  set b : ℂ := H.leadingCoeff
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr (hH_lc ▸ hBd)
  obtain ⟨R₁, -, hR₁⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp
    (H.isEquivalent_cobounded_leading_monomial.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨R₂, hR₂_sub⟩ := Sfin.finite_toSet.isBounded.subset_ball (0 : ℂ)
  set R₀ : ℝ := max 1 (max R₁ R₂)
  set C_A : ℝ := ∑ i ∈ Finset.range (d + 1), ‖A.coeff i‖
  have hC_A_nonneg : 0 ≤ C_A := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hA_bound : ∀ {R : ℝ}, 1 ≤ R → ∀ w ∈ sphere (0 : ℂ) R, ‖A.eval w‖ ≤ C_A * R ^ d := by
    intro R hR1 w hw
    have hw_norm : ‖w‖ = R := by simpa using hw
    conv_lhs => rw [A.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hAB.natDegree_left_le)]
    rw [eval_finsetSum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow, hw_norm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 hi_le) (norm_nonneg _)
  have h2pi_ne : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have h_sum_const : ∀ᶠ R : ℝ in atTop,
      (∑ x ∈ Sfin, TauCeti.Contour.residue F x) =
        1 + (2 * ↑Real.pi * Complex.I)⁻¹ * ∮ w in C(0, R), A.eval w / (w * H.eval w) := by
    filter_upwards [eventually_gt_atTop R₀] with R hR
    have hR_gt_1 : 1 < R := lt_of_le_of_lt (le_max_left 1 _) hR
    have hR_pos : 0 < R := zero_lt_one.trans hR_gt_1
    have hR_gt_R₂ : R₂ < R := lt_of_le_of_lt ((le_max_right R₁ R₂).trans (le_max_right 1 _)) hR
    have hS_ball : (Sfin : Set ℂ) ⊆ ball 0 R := hR₂_sub.trans (ball_subset_ball hR_gt_R₂.le)
    have hF_mero : MeromorphicOn F (closedBall 0 R) := fun w _ ↦ by
      simp only [F, div_eq_mul_inv]
      exact (analyticAt_poly_eval B w).meromorphicAt.fun_mul
        (analyticAt_poly_eval H w).meromorphicAt.fun_inv
    have hF_supp : ∀ w ∈ closedBall 0 R, meromorphicOrderAt F w < 0 → w ∈ Sfin := by
      intro w _ hord
      by_contra hw_not
      have hHw : H.eval w ≠ 0 :=
        fun h0 ↦ hw_not (Multiset.mem_toFinset.mpr ((mem_roots hH_ne).mpr h0))
      have han : AnalyticAt ℂ F w := by
        simp only [F, div_eq_mul_inv]
        exact (analyticAt_poly_eval B w).fun_mul ((analyticAt_poly_eval H w).inv hHw)
      exact absurd hord (not_lt.mpr han.meromorphicOrderAt_nonneg)
    have hres_thm := TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
      hR_pos Sfin hF_mero hS_ball hF_supp
    have hsphere_H : ∀ w ∈ sphere (0 : ℂ) R, w ≠ 0 ∧ H.eval w ≠ 0 := by
      intro w hw
      have hw_norm : ‖w‖ = R := by simpa using hw
      refine ⟨norm_ne_zero_iff.mp (hw_norm.symm ▸ hR_pos.ne'), fun h0 ↦ ?_⟩
      have hwS : w ∈ (Sfin : Set ℂ) :=
        Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hH_ne).mpr h0))
      exact (mem_ball.mp (hS_ball hwS)).ne (by simpa using hw)
    have hcongr : circleIntegral F 0 R =
        circleIntegral (fun w : ℂ ↦ w⁻¹ + A.eval w / (w * H.eval w)) 0 R :=
      circleIntegral.integral_congr hR_pos.le fun w hw ↦ by
        rcases hsphere_H w hw with ⟨hw0, hHw⟩
        have hH_eq : H.eval w = w * B.eval w - A.eval w := eval_fixedPtPoly A B w
        field_simp [hw0, hHw]; rw [hH_eq]; ring
    have hint1 : CircleIntegrable (fun w : ℂ ↦ w⁻¹) 0 R :=
      ContinuousOn.circleIntegrable hR_pos.le fun w hw ↦
        continuousAt_id.inv₀ (hsphere_H w hw).1 |>.continuousWithinAt
    have hint2 : CircleIntegrable (fun w : ℂ ↦ A.eval w / (w * H.eval w)) 0 R :=
      ContinuousOn.circleIntegrable hR_pos.le fun w hw ↦ by
        have hmul_ne : w * H.eval w ≠ 0 := mul_ne_zero (hsphere_H w hw).1 (hsphere_H w hw).2
        exact ((analyticAt_poly_eval A w).continuousAt.div
          (continuousAt_id.mul (analyticAt_poly_eval H w).continuousAt)
          hmul_ne).continuousWithinAt
    have hint_inv : (∮ w in C(0, R), w⁻¹) = 2 * ↑Real.pi * Complex.I := by
      have hz0 := circleIntegral.integral_sub_inv_of_mem_ball
        (mem_ball_self hR_pos : (0 : ℂ) ∈ ball (0 : ℂ) R)
      simpa only [sub_zero] using hz0
    have hsum_eq : (∑ x ∈ Sfin, TauCeti.Contour.residue F x) =
        (2 * ↑Real.pi * Complex.I)⁻¹ * circleIntegral F 0 R := by
      rw [hres_thm, inv_mul_cancel_left₀ h2pi_ne]
    rw [hsum_eq, hcongr, circleIntegral.integral_add hint1 hint2, mul_add, hint_inv,
      inv_mul_cancel₀ h2pi_ne]
  have h_tendsto : Tendsto
      (fun R : ℝ ↦ 1 + (2 * ↑Real.pi * Complex.I)⁻¹ * ∮ w in C(0, R), A.eval w / (w * H.eval w))
      atTop (𝓝 1) := by
    suffices h0 : Tendsto
        (fun R : ℝ ↦ (2 * ↑Real.pi * Complex.I)⁻¹ * ∮ w in C(0, R), A.eval w / (w * H.eval w))
        atTop (𝓝 0) by
      simpa using h0.const_add (1 : ℂ)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero'
      (g := fun R : ℝ ↦ (2 * C_A / ‖b‖) * R⁻¹)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_gt_atTop R₀] with R hR
      rw [sub_zero]
      have hR_gt_1 : 1 < R := lt_of_le_of_lt (le_max_left 1 _) hR
      have hR_pos : 0 < R := zero_lt_one.trans hR_gt_1
      have hR_ge_R₁ : R₁ ≤ R := ((le_max_left R₁ R₂).trans (le_max_right 1 _)).trans hR.le
      have h_on_sphere : ∀ w ∈ sphere (0 : ℂ) R,
          ‖A.eval w / (w * H.eval w)‖ ≤ (2 * C_A) / (‖b‖ * R ^ 2) := by
        intro w hw
        have hw_norm : ‖w‖ = R := by simpa using hw
        have hlo_w : ‖H.eval w - b * w ^ H.natDegree‖ ≤ (1 / 2 : ℝ) * ‖b * w ^ H.natDegree‖ :=
          hR₁ (by rw [Set.mem_ofPred_eq, hw_norm]; exact hR_ge_R₁)
        have hlead_norm : ‖b * w ^ H.natDegree‖ = ‖b‖ * R ^ (d + 1) := by
          rw [norm_mul, norm_pow, hw_norm, hH_deg]
        have htri := norm_add_le (H.eval w) (b * w ^ H.natDegree - H.eval w)
        rw [add_sub_cancel, norm_sub_rev] at htri
        have hH_ge : (1 / 2 : ℝ) * (‖b‖ * R ^ (d + 1)) ≤ ‖H.eval w‖ := by
          linarith [hlo_w, hlead_norm, htri]
        have hAw := hA_bound hR_gt_1.le w hw
        rw [norm_div, norm_mul, hw_norm]
        calc ‖A.eval w‖ / (R * ‖H.eval w‖)
            ≤ (C_A * R ^ d) / (R * ((1 / 2 : ℝ) * (‖b‖ * R ^ (d + 1)))) := by
              gcongr
          _ = (2 * C_A) / (‖b‖ * R ^ 2) := by
              rw [pow_succ R d]; field_simp [hb_pos.ne', hR_pos.ne']
      have h_int_le := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
        hR_pos.le h_on_sphere
      rw [smul_eq_mul] at h_int_le
      calc ‖(2 * ↑Real.pi * Complex.I)⁻¹ * ∮ w in C(0, R), A.eval w / (w * H.eval w)‖
          ≤ R * ((2 * C_A) / (‖b‖ * R ^ 2)) := h_int_le
        _ = (2 * C_A / ‖b‖) * R⁻¹ := by field_simp [hb_pos.ne', hR_pos.ne']
    · simpa [mul_zero] using tendsto_inv_atTop_zero.const_mul (2 * C_A / ‖b‖)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' h_sum_const) h_tendsto

/-- Unconditional global residue fixed-point formula for rational maps of degree $d \ge 2$. -/
theorem sum_residueFixedPtIndex_eq_one_of_two_le (hd : 2 ≤ d) (f : RatMap d ℂ) :
    ∑ z ∈ (finite_fixedPoints_of_two_le hd f).1.toFinset, f.residueFixedPtIndex z = 1 := by
  have hf : f.IsNotIdentity := IsNotIdentity.of_two_le hd f
  have heq : (finite_fixedPoints_of_two_le hd f).1.toFinset = hf.finite_fixedPoints.toFinset := by
    ext z; simp
  rw [heq]; exact hf.sum_residueFixedPtIndex_eq_one (by omega)

end GlobalFormula
end RatMap
end Dynamics

namespace Polynomial

/-- Global polynomial residue sum via `Polynomial.toRatMap`: for every $P \in \mathbb{C}[X]$ of
degree $\deg P \ge 2$, the residue fixed-point indices of `P.toRatMap hP` across
`P.fixedPointFinset` sum to $0$. -/
theorem sum_residueFixedPtIndex_toRatMap_fixedPointFinset_eq_zero {P : ℂ[X]} (hP : P ≠ 0)
    (hdeg : 2 ≤ P.natDegree) :
    (∑ x ∈ P.fixedPointFinset, (P.toRatMap hP).residueFixedPtIndex (P1.finite x)) = 0 := by
  simp only [residueFixedPtIndex_toRatMap_finite]
  exact sum_holomorphicFixedPtIndex_fixedPointFinset_eq_zero hdeg

end Polynomial

namespace Complex

/-- For every $w \in \mathbb{C} \setminus \{1\}$,
$\mathrm{Re}((1 - w)^{-1}) = (1 - \mathrm{Re}(w)) / \lVert 1 - w \rVert^2$. -/
theorem re_inv_one_sub_eq_one_sub_re_div_norm_sq {w : ℂ} (hw : w ≠ 1) :
    ((1 - w)⁻¹).re = (1 - w.re) / ‖1 - w‖ ^ 2 := by
  have hne : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  have hmul : (1 - w)⁻¹ = starRingEnd ℂ (1 - w) / ((‖1 - w‖ ^ 2 : ℝ) : ℂ) := by
    rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))),
      inv_mul_eq_iff_eq_mul₀ hne, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  rw [hmul, div_ofReal_re, conj_re, sub_re, one_re]

/-- For every $w \in \mathbb{C} \setminus \{1\}$,
$\mathrm{Im}((1 - w)^{-1}) = \mathrm{Im}(w) / \lVert 1 - w \rVert^2$. -/
theorem im_inv_one_sub_eq_im_div_norm_sq {w : ℂ} (hw : w ≠ 1) :
    ((1 - w)⁻¹).im = w.im / ‖1 - w‖ ^ 2 := by
  have hne : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  have hmul : (1 - w)⁻¹ = starRingEnd ℂ (1 - w) / ((‖1 - w‖ ^ 2 : ℝ) : ℂ) := by
    rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))),
      inv_mul_eq_iff_eq_mul₀ hne, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  rw [hmul, div_ofReal_im, conj_im, sub_im, one_im, zero_sub, neg_neg]

end Complex

end

@[expose] public section

namespace Dynamics
namespace RatMap

section RealNonAttractiveAndBalance
open Polynomial
variable {d : ℕ}

/-- Every fixed point $z \in \mathrm{Fix}(f)$ whose multiplier satisfies
$\mathrm{Re}(\lambda(f, z)) \ge 1$ is projectively weakly repelling. -/
theorem isWeaklyRepellingFixedPt_of_one_le_re_projMultiplier {f : RatMap d ℂ} {z : P1 ℂ}
    (hz : z ∈ f.fixedPoints) (hre : 1 ≤ (f.projMultiplier z).re) :
    f.IsWeaklyRepellingFixedPt z := by
  rw [isWeaklyRepellingFixedPt_iff]
  refine ⟨hz, ?_⟩
  by_cases h1 : f.projMultiplier z = 1
  · exact Or.inr h1
  · left
    set w := f.projMultiplier z
    have him_or : 1 < w.re ∨ w.im ≠ 0 := by
      rcases lt_or_eq_of_le hre with hlt | heq
      · exact Or.inl hlt
      · right; intro him0; apply h1; apply Complex.ext <;> simp [← heq, him0]
    have hsq : 1 < ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      rcases him_or with hlt | him
      · nlinarith [sq_nonneg w.im]
      · have : 0 < w.im * w.im := mul_self_pos.mpr him
        nlinarith
    nlinarith [norm_nonneg w]

private lemma sum_erase_superattracting_eq_zero (hd : 2 ≤ d) (f : RatMap d ℂ) {z_s : P1 ℂ}
    (hz_s : f.IsSuperattractingFixedPt z_s)
    (hsimp : ∀ z ∈ f.fixedPoints, f.projMultiplier z ≠ 1) :
    let S := (finite_fixedPoints_of_two_le hd f).1.toFinset
    (S.erase z_s).Nonempty ∧
      (∀ z ∈ S.erase z_s, z ∈ f.fixedPoints ∧ z ≠ z_s ∧ f.projMultiplier z ≠ 1) ∧
      (∑ z ∈ S.erase z_s, (1 - f.projMultiplier z)⁻¹) = 0 := by
  classical
  set hfin := (finite_fixedPoints_of_two_le hd f).1
  set S := hfin.toFinset
  have hncard : f.fixedPoints.ncard = d + 1 :=
    (forall_projMultiplier_ne_one_iff_ncard_fixedPoints hd f).mp hsimp
  have hcard_S : S.card = d + 1 := (Set.ncard_eq_toFinset_card _ hfin).symm.trans hncard
  have hmem_s : z_s ∈ S := hfin.mem_toFinset.mpr hz_s.1
  have hcard_er : (S.erase z_s).card = d := by rw [Finset.card_erase_of_mem hmem_s, hcard_S]; omega
  have hne : (S.erase z_s).Nonempty := Finset.card_pos.mp (by omega)
  have hsum := sum_toFinset_holomorphicIndex_eq_one (by omega) hfin hncard
  rw [← Finset.add_sum_erase _ _ hmem_s, holomorphicIndex_apply, hz_s.2, sub_zero, inv_one] at hsum
  refine ⟨hne, fun z hz ↦ ?_, add_eq_left.mp hsum⟩
  rcases Finset.mem_erase.mp hz with ⟨hz_ne, hzS⟩
  have hzf := hfin.mem_toFinset.mp hzS
  exact ⟨hzf, hz_ne, hsimp z hzf⟩

/-- Kumar–Nayak rational real non-attractive fixed-point theorem (distinct-point form): every
$f \in \mathrm{Rat}_d(\mathbb{C})$ of degree $d \ge 2$ with a superattracting fixed point $z_s$ has
another fixed point $z_0 \neq z_s$ satisfying $\mathrm{Re}(\lambda(f, z_0)) \ge 1$. -/
theorem exists_ne_superattracting_one_le_re_projMultiplier (hd : 2 ≤ d) (f : RatMap d ℂ)
    {z_s : P1 ℂ} (hz_s : f.IsSuperattractingFixedPt z_s) :
    ∃ z₀ ∈ f.fixedPoints, z₀ ≠ z_s ∧ 1 ≤ (f.projMultiplier z₀).re := by
  by_cases hpar : ∃ z ∈ f.fixedPoints, f.projMultiplier z = 1
  · rcases hpar with ⟨z, hz, hm1⟩
    have hne : z ≠ z_s := fun heq ↦ zero_ne_one (hz_s.2.symm.trans (heq ▸ hm1))
    exact ⟨z, hz, hne, by rw [hm1, one_re]⟩
  · push Not at hpar
    classical
    obtain ⟨hne, hmem, hsum0⟩ := sum_erase_superattracting_eq_zero hd f hz_s hpar
    by_contra! hlt
    have hpos : ∀ z ∈ (finite_fixedPoints_of_two_le hd f).1.toFinset.erase z_s,
        0 < (((1 - f.projMultiplier z)⁻¹)).re := by
      intro z hz
      rcases hmem z hz with ⟨hzf, hz_ne, hne1⟩
      rw [Complex.re_inv_one_sub_eq_one_sub_re_div_norm_sq hne1]
      exact div_pos (sub_pos.mpr (hlt z hzf hz_ne))
        (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne1.symm)))
    have hsum_pos := Finset.sum_pos hpos hne
    rw [← Complex.re_sum, hsum0, zero_re] at hsum_pos
    exact lt_irrefl 0 hsum_pos

/-- Kumar–Nayak rational real non-attractive fixed-point theorem: every rational map
$f \in \mathrm{Rat}_d(\mathbb{C})$ of degree $d \ge 2$ possessing a superattracting fixed point has
a fixed point $z_0 \in \mathrm{Fix}(f)$ with $\mathrm{Re}(\lambda(f, z_0)) \ge 1$. -/
theorem exists_fixedPoint_one_le_re_projMultiplier (hd : 2 ≤ d) (f : RatMap d ℂ)
    (hsuper : ∃ z_s : P1 ℂ, f.IsSuperattractingFixedPt z_s) :
    ∃ z₀ ∈ f.fixedPoints, 1 ≤ (f.projMultiplier z₀).re := by
  rcases hsuper with ⟨z_s, hz_s⟩
  obtain ⟨z₀, hz₀, -, hre⟩ := exists_ne_superattracting_one_le_re_projMultiplier hd f hz_s
  exact ⟨z₀, hz₀, hre⟩

/-- Dual upper-bound balance law: every $f \in \mathrm{Rat}_d(\mathbb{C})$ of degree $d \ge 2$ with
a superattracting fixed point $z_s$ also has another fixed point $z_0 \neq z_s$ satisfying
$\mathrm{Re}(\lambda(f, z_0)) \le 1$. -/
theorem exists_ne_superattracting_re_projMultiplier_le_one (hd : 2 ≤ d) (f : RatMap d ℂ)
    {z_s : P1 ℂ} (hz_s : f.IsSuperattractingFixedPt z_s) :
    ∃ z₀ ∈ f.fixedPoints, z₀ ≠ z_s ∧ (f.projMultiplier z₀).re ≤ 1 := by
  by_cases hpar : ∃ z ∈ f.fixedPoints, f.projMultiplier z = 1
  · rcases hpar with ⟨z, hz, hm1⟩
    have hne : z ≠ z_s := fun heq ↦ zero_ne_one (hz_s.2.symm.trans (heq ▸ hm1))
    exact ⟨z, hz, hne, by rw [hm1, one_re]⟩
  · push Not at hpar
    classical
    obtain ⟨hne, hmem, hsum0⟩ := sum_erase_superattracting_eq_zero hd f hz_s hpar
    by_contra! hgt
    have hneg : ∀ z ∈ (finite_fixedPoints_of_two_le hd f).1.toFinset.erase z_s,
        (((1 - f.projMultiplier z)⁻¹)).re < 0 := by
      intro z hz
      rcases hmem z hz with ⟨hzf, hz_ne, hne1⟩
      rw [Complex.re_inv_one_sub_eq_one_sub_re_div_norm_sq hne1]
      exact div_neg_of_neg_of_pos (sub_neg.mpr (hgt z hzf hz_ne))
        (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne1.symm)))
    have hsum_neg := Finset.sum_neg hneg hne
    rw [← Complex.re_sum, hsum0, zero_re] at hsum_neg
    exact lt_irrefl 0 hsum_neg

private lemma sum_inv_one_sub_eq_one_of_forall_ne_one (hd : 1 ≤ d) {f : RatMap d ℂ}
    (hf : f.IsNotIdentity) (hsimp : ∀ z ∈ f.fixedPoints, f.projMultiplier z ≠ 1) :
    hf.finite_fixedPoints.toFinset.Nonempty ∧
      (∑ z ∈ hf.finite_fixedPoints.toFinset, (1 - f.projMultiplier z)⁻¹) = 1 := by
  classical
  set S := hf.finite_fixedPoints.toFinset
  have hcard : S.card = d + 1 := by
    rw [← hf.sum_fixedPtMultiplicity_eq hd, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzf := hf.finite_fixedPoints.mem_toFinset.mp hz
    exact ((fixedPtMultiplicity_eq_one_iff hd hf z).mpr ⟨hzf, hsimp z hzf⟩).symm
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hsum := sum_holomorphicIndex_eq_one hd hf.finite_fixedPoints.coe_toFinset hcard
  refine ⟨hne, ?_⟩
  simpa [holomorphicIndex_apply] using hsum

/-- Unconditional strict upper bound for simple rational maps: if $1 \le d$, $f \in
\mathrm{Rat}_d(\mathbb{C})$ is non-identity, and every fixed point of $f$ is simple, then some
$z_0 \in \mathrm{Fix}(f)$ satisfies $\mathrm{Re}(\lambda(f, z_0)) < 1$. -/
theorem exists_re_projMultiplier_lt_one_of_forall_ne_one (hd : 1 ≤ d) {f : RatMap d ℂ}
    (hf : f.IsNotIdentity) (hsimp : ∀ z ∈ f.fixedPoints, f.projMultiplier z ≠ 1) :
    ∃ z₀ ∈ f.fixedPoints, (f.projMultiplier z₀).re < 1 := by
  classical
  obtain ⟨_, hsum⟩ := sum_inv_one_sub_eq_one_of_forall_ne_one hd hf hsimp
  by_contra! hge
  have hnonpos : ∀ z ∈ hf.finite_fixedPoints.toFinset,
      (((1 - f.projMultiplier z)⁻¹)).re ≤ 0 := by
    intro z hz
    have hzf := hf.finite_fixedPoints.mem_toFinset.mp hz
    have hne1 := hsimp z hzf
    rw [Complex.re_inv_one_sub_eq_one_sub_re_div_norm_sq hne1]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hge z hzf)) (sq_nonneg _)
  have hle0 := Finset.sum_nonpos hnonpos
  have heq1 : (∑ z ∈ hf.finite_fixedPoints.toFinset, ((1 - f.projMultiplier z)⁻¹).re) = 1 := by
    rw [← Complex.re_sum, hsum, one_re]
  linarith

/-- Strict simple balance away from a superattracting fixed point ($d \ge 2$): if every fixed point
of $f$ is simple and some $z_1 \neq z_s$ has $\mathrm{Re}(\lambda(f, z_1)) > 1$, then some
$z_2 \neq z_s$ has $\mathrm{Re}(\lambda(f, z_2)) < 1$. -/
theorem exists_ne_superattracting_re_projMultiplier_lt_one (hd : 2 ≤ d) (f : RatMap d ℂ)
    {z_s : P1 ℂ} (hz_s : f.IsSuperattractingFixedPt z_s)
    (hsimp : ∀ z ∈ f.fixedPoints, f.projMultiplier z ≠ 1)
    (hgt : ∃ z₁ ∈ f.fixedPoints, z₁ ≠ z_s ∧ 1 < (f.projMultiplier z₁).re) :
    ∃ z₂ ∈ f.fixedPoints, z₂ ≠ z_s ∧ (f.projMultiplier z₂).re < 1 := by
  classical
  obtain ⟨_, hmem, hsum0⟩ := sum_erase_superattracting_eq_zero hd f hz_s hsimp
  set T := (finite_fixedPoints_of_two_le hd f).1.toFinset.erase z_s
  rcases hgt with ⟨z₁, hz₁, hz₁_ne, hz₁_gt⟩
  have hz₁T : z₁ ∈ T := Finset.mem_erase.mpr
    ⟨hz₁_ne, (finite_fixedPoints_of_two_le hd f).1.mem_toFinset.mpr hz₁⟩
  by_contra! hge
  have hnonpos : ∀ z ∈ T, (((1 - f.projMultiplier z)⁻¹)).re ≤ 0 := by
    intro z hz
    rcases hmem z hz with ⟨hzf, hz_ne, hne1⟩
    rw [Complex.re_inv_one_sub_eq_one_sub_re_div_norm_sq hne1]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hge z hzf hz_ne)) (sq_nonneg _)
  have hneg₁ : (((1 - f.projMultiplier z₁)⁻¹)).re < 0 := by
    have hne1 := hsimp z₁ hz₁
    rw [Complex.re_inv_one_sub_eq_one_sub_re_div_norm_sq hne1]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hz₁_gt)
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne1.symm)))
  have hsum_neg : (∑ z ∈ T, ((1 - f.projMultiplier z)⁻¹).re) < 0 := by
    rw [← Finset.add_sum_erase _ _ hz₁T]
    exact add_lt_of_lt_of_nonpos hneg₁
      (Finset.sum_nonpos fun z hz ↦ hnonpos z (Finset.mem_of_mem_erase hz))
  rw [← Complex.re_sum, hsum0, zero_re] at hsum_neg
  exact lt_irrefl 0 hsum_neg

/-- Imaginary-part balance law: every non-identity rational map $f \in \mathrm{Rat}_d(\mathbb{C})$
($d \ge 1$) possesses a fixed point $z_0 \in \mathrm{Fix}(f)$ with
$\mathrm{Im}(\lambda(f, z_0)) \ge 0$. -/
theorem exists_nonneg_im_projMultiplier (hd : 1 ≤ d) {f : RatMap d ℂ} (hf : f.IsNotIdentity) :
    ∃ z₀ ∈ f.fixedPoints, 0 ≤ (f.projMultiplier z₀).im := by
  by_cases hpar : ∃ z ∈ f.fixedPoints, f.projMultiplier z = 1
  · rcases hpar with ⟨z, hz, hm1⟩
    exact ⟨z, hz, by rw [hm1, one_im]⟩
  · push Not at hpar
    classical
    obtain ⟨hne, hsum⟩ := sum_inv_one_sub_eq_one_of_forall_ne_one hd hf hpar
    by_contra! hneg_all
    have hneg : ∀ z ∈ hf.finite_fixedPoints.toFinset, (((1 - f.projMultiplier z)⁻¹)).im < 0 := by
      intro z hz
      have hzf := hf.finite_fixedPoints.mem_toFinset.mp hz
      have hne1 := hpar z hzf
      rw [Complex.im_inv_one_sub_eq_im_div_norm_sq hne1]
      exact div_neg_of_neg_of_pos (hneg_all z hzf)
        (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne1.symm)))
    have hsum_neg := Finset.sum_neg hneg hne
    rw [← Complex.im_sum, hsum, one_im] at hsum_neg
    exact lt_irrefl 0 hsum_neg

/-- Imaginary-part balance law ($\mathrm{Im} \le 0$): every non-identity rational map
$f \in \mathrm{Rat}_d(\mathbb{C})$ ($d \ge 1$) possesses a fixed point $z_0 \in \mathrm{Fix}(f)$
with $\mathrm{Im}(\lambda(f, z_0)) \le 0$. -/
theorem exists_im_projMultiplier_le_zero (hd : 1 ≤ d) {f : RatMap d ℂ} (hf : f.IsNotIdentity) :
    ∃ z₀ ∈ f.fixedPoints, (f.projMultiplier z₀).im ≤ 0 := by
  by_cases hpar : ∃ z ∈ f.fixedPoints, f.projMultiplier z = 1
  · rcases hpar with ⟨z, hz, hm1⟩
    exact ⟨z, hz, by rw [hm1, one_im]⟩
  · push Not at hpar
    classical
    obtain ⟨hne, hsum⟩ := sum_inv_one_sub_eq_one_of_forall_ne_one hd hf hpar
    by_contra! hpos_all
    have hpos : ∀ z ∈ hf.finite_fixedPoints.toFinset, 0 < (((1 - f.projMultiplier z)⁻¹)).im := by
      intro z hz
      have hzf := hf.finite_fixedPoints.mem_toFinset.mp hz
      have hne1 := hpar z hzf
      rw [Complex.im_inv_one_sub_eq_im_div_norm_sq hne1]
      exact div_pos (hpos_all z hzf)
        (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne1.symm)))
    have hsum_pos := Finset.sum_pos hpos hne
    rw [← Complex.im_sum, hsum, one_im] at hsum_pos
    exact lt_irrefl 0 hsum_pos

/-- Imaginary-part balance law away from a superattracting fixed point ($d \ge 2$): there exists
$z_0 \in \mathrm{Fix}(f) \setminus \{z_s\}$ with $\mathrm{Im}(\lambda(f, z_0)) \ge 0$. -/
theorem exists_ne_superattracting_nonneg_im_projMultiplier (hd : 2 ≤ d) (f : RatMap d ℂ)
    {z_s : P1 ℂ} (hz_s : f.IsSuperattractingFixedPt z_s) :
    ∃ z₀ ∈ f.fixedPoints, z₀ ≠ z_s ∧ 0 ≤ (f.projMultiplier z₀).im := by
  by_cases hpar : ∃ z ∈ f.fixedPoints, f.projMultiplier z = 1
  · rcases hpar with ⟨z, hz, hm1⟩
    have hne : z ≠ z_s := fun heq ↦ zero_ne_one (hz_s.2.symm.trans (heq ▸ hm1))
    exact ⟨z, hz, hne, by rw [hm1, one_im]⟩
  · push Not at hpar
    classical
    obtain ⟨hne, hmem, hsum0⟩ := sum_erase_superattracting_eq_zero hd f hz_s hpar
    by_contra! hneg_all
    have hneg : ∀ z ∈ (finite_fixedPoints_of_two_le hd f).1.toFinset.erase z_s,
        (((1 - f.projMultiplier z)⁻¹)).im < 0 := by
      intro z hz
      rcases hmem z hz with ⟨hzf, hz_ne, hne1⟩
      rw [Complex.im_inv_one_sub_eq_im_div_norm_sq hne1]
      exact div_neg_of_neg_of_pos (hneg_all z hzf hz_ne)
        (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne1.symm)))
    have hsum_neg := Finset.sum_neg hneg hne
    rw [← Complex.im_sum, hsum0, zero_im] at hsum_neg
    exact lt_irrefl 0 hsum_neg

/-- Imaginary-part balance law ($\mathrm{Im} \le 0$) away from a superattracting fixed point
($d \ge 2$): there exists $z_0 \in \mathrm{Fix}(f) \setminus \{z_s\}$ with
$\mathrm{Im}(\lambda(f, z_0)) \le 0$. -/
theorem exists_ne_superattracting_im_projMultiplier_le_zero (hd : 2 ≤ d) (f : RatMap d ℂ)
    {z_s : P1 ℂ} (hz_s : f.IsSuperattractingFixedPt z_s) :
    ∃ z₀ ∈ f.fixedPoints, z₀ ≠ z_s ∧ (f.projMultiplier z₀).im ≤ 0 := by
  by_cases hpar : ∃ z ∈ f.fixedPoints, f.projMultiplier z = 1
  · rcases hpar with ⟨z, hz, hm1⟩
    have hne : z ≠ z_s := fun heq ↦ zero_ne_one (hz_s.2.symm.trans (heq ▸ hm1))
    exact ⟨z, hz, hne, by rw [hm1, one_im]⟩
  · push Not at hpar
    classical
    obtain ⟨hne, hmem, hsum0⟩ := sum_erase_superattracting_eq_zero hd f hz_s hpar
    by_contra! hpos_all
    have hpos : ∀ z ∈ (finite_fixedPoints_of_two_le hd f).1.toFinset.erase z_s,
        0 < (((1 - f.projMultiplier z)⁻¹)).im := by
      intro z hz
      rcases hmem z hz with ⟨hzf, hz_ne, hne1⟩
      rw [Complex.im_inv_one_sub_eq_im_div_norm_sq hne1]
      exact div_pos (hpos_all z hzf hz_ne)
        (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne1.symm)))
    have hsum_pos := Finset.sum_pos hpos hne
    rw [← Complex.im_sum, hsum0, zero_im] at hsum_pos
    exact lt_irrefl 0 hsum_pos

end RealNonAttractiveAndBalance
end RatMap
end Dynamics

namespace Polynomial

private lemma ne_zero_of_two_le_natDegree {P : ℂ[X]} (hdeg : 2 ≤ P.natDegree) : P ≠ 0 :=
  fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega

/-- Coelho–Kalantari and Kumar–Nayak polynomial real non-attractive fixed-point theorem: every
complex polynomial $P \in \mathbb{C}[X]$ of degree $\deg P \ge 2$ possesses an affine fixed point
$z_0 \in \mathbb{C}$ satisfying $\mathrm{Re}(P'(z_0)) \ge 1$. -/
theorem exists_isFixedPt_one_le_re_derivative {P : ℂ[X]} (hdeg : 2 ≤ P.natDegree) :
    ∃ z₀ : ℂ, Function.IsFixedPt P.eval z₀ ∧ 1 ≤ (P.derivative.eval z₀).re := by
  have hP := ne_zero_of_two_le_natDegree hdeg
  obtain ⟨z, hz, hne, hre⟩ := Dynamics.RatMap.exists_ne_superattracting_one_le_re_projMultiplier
    hdeg (P.toRatMap hP) (Dynamics.RatMap.isSuperattractingFixedPt_toRatMap_infty hP hdeg)
  cases z with
  | infty => exact absurd rfl hne
  | finite x =>
    have hfp := (finite_mem_fixedPoints_toRatMap_iff P hP x).mp hz
    rw [projMultiplier_toRatMap_finite hP hfp] at hre
    exact ⟨x, hfp, hre⟩

/-- Dual polynomial real-part upper bound: every $P \in \mathbb{C}[X]$ of degree $\deg P \ge 2$
possesses an affine fixed point $z_0 \in \mathbb{C}$ satisfying $\mathrm{Re}(P'(z_0)) \le 1$. -/
theorem exists_isFixedPt_re_derivative_le_one {P : ℂ[X]} (hdeg : 2 ≤ P.natDegree) :
    ∃ z₀ : ℂ, Function.IsFixedPt P.eval z₀ ∧ (P.derivative.eval z₀).re ≤ 1 := by
  have hP := ne_zero_of_two_le_natDegree hdeg
  obtain ⟨z, hz, hne, hre⟩ := Dynamics.RatMap.exists_ne_superattracting_re_projMultiplier_le_one
    hdeg (P.toRatMap hP) (Dynamics.RatMap.isSuperattractingFixedPt_toRatMap_infty hP hdeg)
  cases z with
  | infty => exact absurd rfl hne
  | finite x =>
    have hfp := (finite_mem_fixedPoints_toRatMap_iff P hP x).mp hz
    rw [projMultiplier_toRatMap_finite hP hfp] at hre
    exact ⟨x, hfp, hre⟩

/-- Strict simple polynomial balance: if $\deg P \ge 2$, every affine fixed point of $P$ is simple,
and some $z_1 \in \mathrm{Fix}(P)$ satisfies $\mathrm{Re}(P'(z_1)) > 1$, then some
$z_2 \in \mathrm{Fix}(P)$ satisfies $\mathrm{Re}(P'(z_2)) < 1$. -/
theorem exists_re_derivative_lt_one_of_one_lt_re {P : ℂ[X]} (hdeg : 2 ≤ P.natDegree)
    (hsimp : ∀ z ∈ P.fixedPointFinset, P.derivative.eval z ≠ 1)
    (hgt : ∃ z₁ ∈ P.fixedPointFinset, 1 < (P.derivative.eval z₁).re) :
    ∃ z₂ ∈ P.fixedPointFinset, (P.derivative.eval z₂).re < 1 := by
  have hP := ne_zero_of_two_le_natDegree hdeg
  have hsimp_rat : ∀ w ∈ (P.toRatMap hP).fixedPoints, (P.toRatMap hP).projMultiplier w ≠ 1 := by
    intro w hw; cases w with
    | infty => rw [projMultiplier_toRatMap_infty hP hdeg]; exact zero_ne_one
    | finite x =>
      have hfp := (finite_mem_fixedPoints_toRatMap_iff P hP x).mp hw
      rw [projMultiplier_toRatMap_finite hP hfp]
      exact hsimp x ((mem_fixedPointFinset_iff_of_two_le_natDegree hdeg).mpr hfp)
  rcases hgt with ⟨z₁, hz₁, hz₁_gt⟩
  have hfp₁ := (mem_fixedPointFinset_iff_of_two_le_natDegree hdeg).mp hz₁
  obtain ⟨w, hw, hw_ne, hw_lt⟩ := Dynamics.RatMap.exists_ne_superattracting_re_projMultiplier_lt_one
    hdeg (P.toRatMap hP) (Dynamics.RatMap.isSuperattractingFixedPt_toRatMap_infty hP hdeg)
    hsimp_rat ⟨P1.finite z₁, (finite_mem_fixedPoints_toRatMap_iff P hP z₁).mpr hfp₁,
      P1.finite_ne_infty z₁, by rwa [projMultiplier_toRatMap_finite hP hfp₁]⟩
  cases w with
  | infty => exact absurd rfl hw_ne
  | finite z₂ =>
    have hfp₂ := (finite_mem_fixedPoints_toRatMap_iff P hP z₂).mp hw
    rw [projMultiplier_toRatMap_finite hP hfp₂] at hw_lt
    exact ⟨z₂, (mem_fixedPointFinset_iff_of_two_le_natDegree hdeg).mpr hfp₂, hw_lt⟩

/-- Polynomial imaginary-part balance law: every $P \in \mathbb{C}[X]$ of degree $\deg P \ge 2$
possesses an affine fixed point $z_0 \in \mathbb{C}$ satisfying $\mathrm{Im}(P'(z_0)) \ge 0$. -/
theorem exists_isFixedPt_nonneg_im_derivative {P : ℂ[X]} (hdeg : 2 ≤ P.natDegree) :
    ∃ z₀ : ℂ, Function.IsFixedPt P.eval z₀ ∧ 0 ≤ (P.derivative.eval z₀).im := by
  have hP := ne_zero_of_two_le_natDegree hdeg
  obtain ⟨z, hz, hne, him⟩ := Dynamics.RatMap.exists_ne_superattracting_nonneg_im_projMultiplier
    hdeg (P.toRatMap hP) (Dynamics.RatMap.isSuperattractingFixedPt_toRatMap_infty hP hdeg)
  cases z with
  | infty => exact absurd rfl hne
  | finite x =>
    have hfp := (finite_mem_fixedPoints_toRatMap_iff P hP x).mp hz
    rw [projMultiplier_toRatMap_finite hP hfp] at him
    exact ⟨x, hfp, him⟩

/-- Polynomial imaginary-part balance law ($\mathrm{Im} \le 0$): every $P \in \mathbb{C}[X]$ of
degree $\deg P \ge 2$ possesses an affine fixed point $z_0 \in \mathbb{C}$ satisfying
$\mathrm{Im}(P'(z_0)) \le 0$. -/
theorem exists_isFixedPt_im_derivative_le_zero {P : ℂ[X]} (hdeg : 2 ≤ P.natDegree) :
    ∃ z₀ : ℂ, Function.IsFixedPt P.eval z₀ ∧ (P.derivative.eval z₀).im ≤ 0 := by
  have hP := ne_zero_of_two_le_natDegree hdeg
  obtain ⟨z, hz, hne, him⟩ := Dynamics.RatMap.exists_ne_superattracting_im_projMultiplier_le_zero
    hdeg (P.toRatMap hP) (Dynamics.RatMap.isSuperattractingFixedPt_toRatMap_infty hP hdeg)
  cases z with
  | infty => exact absurd rfl hne
  | finite x =>
    have hfp := (finite_mem_fixedPoints_toRatMap_iff P hP x).mp hz
    rw [projMultiplier_toRatMap_finite hP hfp] at him
    exact ⟨x, hfp, him⟩

end Polynomial

namespace Dynamics
namespace RatMap

section SharpnessCounterexample
open Polynomial

/-- For every $n \ge 2$, $(1, X^{n - 1}) \in \mathbb{C}[X]^2$ is a rational map pair of formal
degree $n - 1$. -/
lemma isRationalMapPair_one_X_pow {n : ℕ} (hn : 2 ≤ n) :
    IsRationalMapPair (n - 1) (1 : ℂ[X]) (X ^ (n - 1)) :=
  ⟨Or.inl one_ne_zero, by
    rw [max_eq_right_of_lt (by rw [natDegree_one, natDegree_X_pow]; omega), natDegree_X_pow],
    isCoprime_one_left⟩

/-- Kumar–Nayak sharpness family $R_n(z) = 1 / z^{n - 1}$ ($n \ge 2$), represented as
$[1 : X^{n - 1}]_{n - 1} \in \mathrm{Rat}_{n - 1}(\mathbb{C})$. -/
noncomputable def invPowRatMap (n : ℕ) (hn : 2 ≤ n) : RatMap (n - 1) ℂ :=
  mkPair 1 (X ^ (n - 1)) (isRationalMapPair_one_X_pow hn)

/-- Definitional unfolding of `Dynamics.RatMap.invPowRatMap`. -/
lemma invPowRatMap_def (n : ℕ) (hn : 2 ≤ n) :
    invPowRatMap n hn = mkPair 1 (X ^ (n - 1)) (isRationalMapPair_one_X_pow hn) := rfl

/-- Fixed points of `invPowRatMap n hn` ($n \ge 2$) are precisely the affine $n$-th roots of unity
`P1.finite w` with $w^n = 1$. -/
theorem mem_fixedPoints_invPowRatMap_iff {n : ℕ} (hn : 2 ≤ n) (z : P1 ℂ) :
    z ∈ (invPowRatMap n hn).fixedPoints ↔ ∃ w : ℂ, z = P1.finite w ∧ w ^ n = 1 := by
  rw [invPowRatMap_def]
  cases z with
  | infty =>
    rw [infty_mem_fixedPoints_mkPair_iff]
    simp [coeff_X_pow]
  | finite w =>
    rw [finite_mem_fixedPoints_mkPair_iff, eval_fixedPtPoly]
    simp only [eval_pow, eval_X, eval_one, P1.finite_inj]
    have hpow : w * w ^ (n - 1) = w ^ n := by
      conv_rhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
    rw [hpow, sub_eq_zero]
    exact ⟨fun hw ↦ ⟨w, rfl, hw⟩, fun ⟨u, hwu, hu⟩ ↦ hwu ▸ hu⟩

/-- At every $n$-th root of unity $w$ ($w^n = 1$, $n \ge 2$), the projective multiplier of
`invPowRatMap n hn` equals $1 - n$. -/
theorem projMultiplier_invPowRatMap {n : ℕ} (hn : 2 ≤ n) {w : ℂ} (hw : w ^ n = 1) :
    (invPowRatMap n hn).projMultiplier (P1.finite w) = (1 : ℂ) - n := by
  have hmem : P1.finite w ∈ (invPowRatMap n hn).fixedPoints :=
    (mem_fixedPoints_invPowRatMap_iff hn _).mpr ⟨w, rfl, hw⟩
  have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by omega)] at hw; exact zero_ne_one hw
  rw [invPowRatMap_def] at hmem ⊢
  rw [projMultiplier_mkPair_finite_of_mem hmem]
  have hsq : (w ^ (n - 1)) ^ 2 = w ^ (n - 2) := by
    rw [← pow_mul, show (n - 1) * 2 = n + (n - 2) by omega, pow_add, hw, one_mul]
  simp only [derivative_one, eval_zero, zero_mul, eval_one, one_mul, zero_sub, derivative_X_pow,
    eval_mul, eval_C, eval_pow, eval_X]
  rw [hsq, show n - 1 - 1 = n - 2 by omega, neg_div,
    mul_div_cancel_right₀ _ (pow_ne_zero (n - 2) hw0), Nat.cast_sub (by omega), Nat.cast_one]
  ring

/-- Sharpness of the superattracting hypothesis: for every $n \ge 3$, `invPowRatMap n` has degree
$n - 1 \ge 2$, yet *every* fixed point has multiplier real part $1 - n \le -2 < 1$. -/
theorem re_projMultiplier_invPowRatMap_lt_one {n : ℕ} (hn : 3 ≤ n) :
    ∀ z ∈ (invPowRatMap n (by omega)).fixedPoints,
      ((invPowRatMap n (by omega)).projMultiplier z).re < 1 := by
  intro z hz
  obtain ⟨w, rfl, hw⟩ := (mem_fixedPoints_invPowRatMap_iff (by omega) z).mp hz
  rw [projMultiplier_invPowRatMap (by omega) hw, sub_re, one_re, natCast_re]
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- For every $n \ge 3$, `invPowRatMap n` possesses no projective superattracting fixed point. -/
theorem not_exists_isSuperattractingFixedPt_invPowRatMap {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ z : P1 ℂ, (invPowRatMap n (by omega)).IsSuperattractingFixedPt z := by
  rintro ⟨z, hz, hm0⟩
  obtain ⟨w, rfl, hw⟩ := (mem_fixedPoints_invPowRatMap_iff (by omega) z).mp hz
  rw [projMultiplier_invPowRatMap (by omega) hw] at hm0
  have hre := congrArg Complex.re hm0
  simp only [sub_re, one_re, natCast_re, zero_re] at hre
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- Concrete benchmark check on `invPowRatMap 3` ($[1 : X^2]_2$, representing $z \mapsto z^{-2}$):
`P1.finite 1` is fixed with multiplier $-2$, all fixed points have real part of multiplier $< 1$,
and no fixed point is superattracting. -/
theorem invPowRatMap_three_witness :
    P1.finite (1 : ℂ) ∈ (invPowRatMap 3 (by decide)).fixedPoints ∧
      (invPowRatMap 3 (by decide)).projMultiplier (P1.finite 1) = -2 ∧
      (∀ z ∈ (invPowRatMap 3 (by decide)).fixedPoints,
        ((invPowRatMap 3 (by decide)).projMultiplier z).re < 1) ∧
      ¬ ∃ z : P1 ℂ, (invPowRatMap 3 (by decide)).IsSuperattractingFixedPt z :=
  ⟨(mem_fixedPoints_invPowRatMap_iff (by decide) _).mpr ⟨1, rfl, one_pow 3⟩,
    by rw [projMultiplier_invPowRatMap (by decide) (one_pow 3)]; norm_num,
    re_projMultiplier_invPowRatMap_lt_one (by decide),
    not_exists_isSuperattractingFixedPt_invPowRatMap (by decide)⟩

end SharpnessCounterexample
end RatMap
end Dynamics
