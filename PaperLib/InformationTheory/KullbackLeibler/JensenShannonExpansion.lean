module

public import PaperLib.InformationTheory.KullbackLeibler.JensenShannonBounds
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Infinitesimal Fisher–Rao Expansion of Finite Jensen–Shannon Divergence and Non-Functionality

Second-order and cubic Fisher–Rao Taylor expansions, mixed Hessian recovery, infinitesimal metric
speeds, and finite-distance open-simplex non-functionality for finite Jensen–Shannon divergences
(`InformationTheory.finiteJSD`, `InformationTheory.finiteJSDBase2`):

1. **Second-order Fisher–Rao expansion, mixed Hessian, and infinitesimal speed on
   $\Delta_\iota^\circ$**: first and second derivatives of
   $t \mapsto D_{\mathrm{JS}}(p, \gamma(t))$, mixed Hessian recovery
   $-4\,\partial_s\partial_t D_{\mathrm{JS}}(\gamma_1(s), \gamma_2(t))\big|_{(0,0)} =
   \sum_i u_i v_i / p_i$, infinitesimal metric speeds for $d_{\mathrm{JS}}$, $d_{\mathrm{JS}, 2}$,
   and $\arccos B$, cubic $O(t^4)$ affine Taylor expansion along `InformationTheory.simplexLine`,
   and the $O(t^3)$ (hence $O(t^2)$) agreement between $d_{\mathrm{JS}, 2}(p, p + t v)$ and
   $\arccos B(p, p + t v) / \sqrt{2 \log 2}$.
2. **Finite-distance non-functionality on the open simplex `Fin 3`**: an explicit rational witness
   on $\Delta_3^\circ$ with equal Bhattacharyya coefficient $8/9$ and distinct base-2
   Jensen–Shannon divergences and distances.

## Main declarations

- `InformationTheory.simplexLine`, `InformationTheory.simplexLine_weights_of_nonneg`,
  `InformationTheory.simplexLine_zero`, `InformationTheory.eventually_simplexLine_weights`,
  `InformationTheory.hasDerivAt_finiteJSD_right_at_zero`,
  `InformationTheory.deriv_finiteJSD_right_at_zero`,
  `InformationTheory.deriv_finiteJSDBase2_right_at_zero`,
  `InformationTheory.deriv_deriv_finiteJSD_right_at_zero`,
  `InformationTheory.deriv_deriv_finiteJSDBase2_right_at_zero`,
  `InformationTheory.mixed_hessian_finiteJSD_at_zero`,
  `InformationTheory.mixed_hessian_finiteJSDBase2_at_zero`.
- `InformationTheory.tendsto_finiteJSD_div_sq`,
  `InformationTheory.isLittleO_finiteJSD_sub_fisherRao`,
  `InformationTheory.tendsto_finiteJSDist_div_abs`,
  `InformationTheory.tendsto_finiteJSDistBase2_div_abs`,
  `InformationTheory.tendsto_arccos_simplexBhattacharyya_div_abs`,
  `InformationTheory.isBigO_finiteJSD_sub_cubic_taylor`,
  `InformationTheory.isBigO_finiteJSD_sub_fisherRao_pow_three`,
  `InformationTheory.isBigO_finiteJSDBase2_sub_fisherRao_pow_three`,
  `InformationTheory.isBigO_finiteJSD_sub_half_sq_arccos`,
  `InformationTheory.isBigO_finiteJSDistBase2_sub_arccos_pow_three`,
  `InformationTheory.isBigO_finiteJSDistBase2_sub_arccos_sq`.
- `InformationTheory.exists_open_simplex_same_bhattacharyya_ne_finiteJSDBase2`.

## References

* Brian Keith-Norambuena, *An Information-Geometric Justification for Composite Coherence in
  Event-Based Narrative Extraction*, arXiv:2606.29118 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Convexity Filter Finset Real Set
open scoped BigOperators Topology

namespace InformationTheory

section FisherRaoExpansion

/-- Affine perturbation curve $t \mapsto p + t v$ on `Convexity.StdSimplex ℝ ι` when
$\sum_i v_i = 0$, falling back to $p$ outside the positivity region
$\{t : \forall i, 0 \le p_i + t v_i\}$. -/
def simplexLine {ι : Type*} [Fintype ι] (p : Convexity.StdSimplex ℝ ι) (v : ι → ℝ)
    (hv : ∑ i : ι, v i = 0) (t : ℝ) : Convexity.StdSimplex ℝ ι :=
  if h : ∀ i : ι, 0 ≤ p.weights i + t * v i then
    { weights := Finsupp.equivFunOnFinite.symm (fun i ↦ p.weights i + t * v i)
      nonneg := fun i ↦ by simpa using h i
      total := by
        rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]; simp only [Finsupp.coe_equivFunOnFinite_symm]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, p.total_of_fintype, hv, mul_zero, add_zero] }
  else p

/-- Coordinate evaluation of `InformationTheory.simplexLine` inside the nonnegative segment. -/
theorem simplexLine_weights_of_nonneg {ι : Type*} [Fintype ι] {p : Convexity.StdSimplex ℝ ι}
    {v : ι → ℝ} (hv : ∑ i : ι, v i = 0) {t : ℝ} (ht : ∀ i : ι, 0 ≤ p.weights i + t * v i)
    (i : ι) : (simplexLine p v hv t).weights i = p.weights i + t * v i := by
  simp [simplexLine, ht]

/-- At $t = 0$, `InformationTheory.simplexLine` passes through the basepoint $p$. -/
@[simp, grind =] theorem simplexLine_zero {ι : Type*} [Fintype ι] (p : Convexity.StdSimplex ℝ ι)
    (v : ι → ℝ) (hv : ∑ i : ι, v i = 0) : simplexLine p v hv 0 = p := by
  ext i
  rw [simplexLine_weights_of_nonneg hv (fun j ↦ by simp [p.weights_nonneg j]), zero_mul, add_zero]

/-- On the open simplex $\Delta_\iota^\circ$, `InformationTheory.simplexLine` coincides with the
affine perturbation $p + t v$ on a neighborhood of $t = 0$. -/
theorem eventually_simplexLine_weights {ι : Type*} [Fintype ι] {p : Convexity.StdSimplex ℝ ι}
    (hp : ∀ i : ι, 0 < p.weights i) (v : ι → ℝ) (hv : ∑ i : ι, v i = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : ι, (simplexLine p v hv t).weights i = p.weights i + t * v i := by
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : ι, 0 < p.weights i + t * v i := by
    rw [eventually_all]
    refine fun i ↦ (Continuous.continuousAt (by fun_prop : Continuous fun t : ℝ ↦
      p.weights i + t * v i)).eventually (Ioi_mem_nhds ?_)
    simpa using hp i
  exact hpos.mono fun t ht i ↦ simplexLine_weights_of_nonneg hv (fun j ↦ (ht j).le) i

private lemma hasDerivAt_finiteJSKernel_right {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (fun z : ℝ ↦ finiteJSKernel a z) ((1 / 2) * Real.log (2 * y / (a + y))) y := by
  have hay : 0 < a + y := add_pos ha hy
  let g : ℝ → ℝ := fun z ↦ (1 / 2) * (a * Real.log a + z * Real.log z -
    (a + z) * Real.log (a + z) + (a + z) * Real.log 2)
  have heq : (fun z : ℝ ↦ finiteJSKernel a z) =ᶠ[𝓝 y] g := by
    filter_upwards [(isOpen_Ioi.mem_nhds hy)] with z hz
    have haz : 0 < a + z := add_pos ha hz
    rw [finiteJSKernel_of_add_pos haz, Real.log_div (mul_pos two_pos ha).ne' haz.ne',
      Real.log_div (mul_pos two_pos hz).ne' haz.ne', Real.log_mul two_ne_zero ha.ne',
      Real.log_mul two_ne_zero hz.ne']
    dsimp [g]; ring
  have h1 : HasDerivAt (fun z : ℝ ↦ a + z) 1 y :=
    ((hasDerivAt_const y a).add (hasDerivAt_id y)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun z : ℝ ↦ (a + z) * Real.log (a + z)) (Real.log (a + y) + 1) y :=
    ((hasDerivAt_mul_log hay.ne').comp y h1).congr_deriv (by ring)
  have h3 : HasDerivAt (fun z : ℝ ↦ (a + z) * Real.log 2) (Real.log 2) y :=
    (h1.mul_const (Real.log 2)).congr_deriv (by ring)
  have hg : HasDerivAt g ((1 / 2) * (Real.log y - Real.log (a + y) + Real.log 2)) y := by
    refine (((((hasDerivAt_const y (a * Real.log a)).add (hasDerivAt_mul_log hy.ne')).sub h2).add
      h3).const_mul (1 / 2)).congr_deriv ?_; ring
  refine (hg.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [Real.log_div (by positivity) hay.ne', Real.log_mul two_ne_zero hy.ne']; ring

private lemma hasDerivAt_half_log_two_div_add {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (fun z : ℝ ↦ (1 / 2) * Real.log (2 * z / (a + z))) (a / (2 * y * (a + y))) y := by
  have hay : 0 < a + y := add_pos ha hy
  have hnum : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 y :=
    ((hasDerivAt_id y).const_mul 2).congr_deriv (by ring)
  have hden : HasDerivAt (fun z : ℝ ↦ a + z) 1 y :=
    ((hasDerivAt_const y a).add (hasDerivAt_id y)).congr_deriv (by ring)
  have hq : HasDerivAt (fun z : ℝ ↦ 2 * z / (a + z)) (2 * a / (a + y) ^ 2) y := by
    refine (hnum.div hden hay.ne').congr_deriv ?_; field_simp [hay.ne']; ring
  refine ((hq.log (div_pos (by positivity) hay).ne').const_mul (1 / 2)).congr_deriv ?_
  field_simp [hy.ne', hay.ne']

/-- **First derivative of finite Jensen–Shannon divergence along a curve at the basepoint**:
for $p \in \Delta_\iota^\circ$ and $\gamma$ differentiable at $0$ with $\gamma(0) = p$,
$t \mapsto D_{\mathrm{JS}}(p, \gamma(t))$ has derivative $0$ at $t = 0$. -/
theorem hasDerivAt_finiteJSD_right_at_zero {ι : Type*} [Fintype ι]
    {p : Convexity.StdSimplex ℝ ι} (hp : ∀ i : ι, 0 < p.weights i)
    {γ : ℝ → Convexity.StdSimplex ℝ ι} (hγ0 : γ 0 = p) {v : ι → ℝ}
    (hγv : ∀ i : ι, HasDerivAt (fun t : ℝ ↦ (γ t).weights i) (v i) 0) :
    HasDerivAt (fun t : ℝ ↦ finiteJSD p (γ t)) 0 0 := by
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ i : ι, finiteJSKernel (p.weights i) ((γ t).weights i))
      (∑ i : ι, ((1 / 2) * Real.log (2 * p.weights i / (p.weights i + p.weights i))) * v i) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ by
      have hd : HasDerivAt (fun z ↦ finiteJSKernel (p.weights i) z)
          ((1 / 2) * Real.log (2 * p.weights i / (p.weights i + p.weights i)))
          ((γ 0).weights i) := by
        rw [hγ0]; exact hasDerivAt_finiteJSKernel_right (hp i) (hp i)
      exact hd.comp (0 : ℝ) (hγv i)
  refine (hsum.congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ finiteJSD_def p (γ t))).congr_deriv ?_
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [show 2 * p.weights i / (p.weights i + p.weights i) = 1 by field_simp [(hp i).ne']; ring,
    Real.log_one, mul_zero, zero_mul]

/-- Value of the first derivative of $t \mapsto D_{\mathrm{JS}}(p, \gamma(t))$ at $t = 0$. -/
theorem deriv_finiteJSD_right_at_zero {ι : Type*} [Fintype ι]
    {p : Convexity.StdSimplex ℝ ι} (hp : ∀ i : ι, 0 < p.weights i)
    {γ : ℝ → Convexity.StdSimplex ℝ ι} (hγ0 : γ 0 = p) {v : ι → ℝ}
    (hγv : ∀ i : ι, HasDerivAt (fun t : ℝ ↦ (γ t).weights i) (v i) 0) :
    deriv (fun t : ℝ ↦ finiteJSD p (γ t)) 0 = 0 :=
  (hasDerivAt_finiteJSD_right_at_zero hp hγ0 hγv).deriv

/-- Value of the first derivative of $t \mapsto D_{\mathrm{JS}, 2}(p, \gamma(t))$ at $t = 0$. -/
theorem deriv_finiteJSDBase2_right_at_zero {ι : Type*} [Fintype ι]
    {p : Convexity.StdSimplex ℝ ι} (hp : ∀ i : ι, 0 < p.weights i)
    {γ : ℝ → Convexity.StdSimplex ℝ ι} (hγ0 : γ 0 = p) {v : ι → ℝ}
    (hγv : ∀ i : ι, HasDerivAt (fun t : ℝ ↦ (γ t).weights i) (v i) 0) :
    deriv (fun t : ℝ ↦ finiteJSDBase2 p (γ t)) 0 = 0 := by
  have hd : HasDerivAt (fun t : ℝ ↦ finiteJSDBase2 p (γ t)) (0 / Real.log 2) 0 := by
    simpa [finiteJSDBase2_def] using (hasDerivAt_finiteJSD_right_at_zero hp hγ0 hγv).div_const
      (Real.log 2)
  simpa using hd.deriv

/-- **Second derivative of finite Jensen–Shannon divergence along a $C^2$ curve**:
for $p \in \Delta_\iota^\circ$ and a $C^2$ curve $\gamma$ with $\gamma(0) = p$ and
$\gamma'(0) = v$,
$\left.\frac{\mathrm{d}^2}{\mathrm{d}t^2}\right|_{t=0} D_{\mathrm{JS}}(p, \gamma(t)) =
\frac{1}{4}\sum_{i \in \iota} \frac{v_i^2}{p_i}$. -/
theorem deriv_deriv_finiteJSD_right_at_zero {ι : Type*} [Fintype ι]
    {p : Convexity.StdSimplex ℝ ι} (hp : ∀ i : ι, 0 < p.weights i)
    {γ : ℝ → Convexity.StdSimplex ℝ ι} (hγ0 : γ 0 = p)
    (hγ_c2 : ContDiffAt ℝ 2 (fun t i ↦ (γ t).weights i) 0) :
    deriv (deriv (fun t : ℝ ↦ finiteJSD p (γ t))) 0 =
      (1 / 4) * ∑ i : ι, (deriv (fun t : ℝ ↦ (γ t).weights i) 0) ^ 2 / p.weights i := by
  let w : ι → ℝ → ℝ := fun i t ↦ (γ t).weights i
  let v : ι → ℝ := fun i ↦ deriv (w i) 0
  have hw_c2 : ∀ i : ι, ContDiffAt ℝ 2 (w i) 0 := fun i ↦ (contDiffAt_pi.1 hγ_c2) i
  have hw_ev_diff : ∀ i : ι, ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (w i) t := fun i ↦
    ((hw_c2 i).eventually (by simp)).mono fun t ht ↦
      ht.differentiableAt (by simp)
  have hw_ev_pos : ∀ i : ι, ∀ᶠ t in 𝓝 (0 : ℝ), 0 < w i t := fun i ↦
    (hw_c2 i).continuousAt.eventually (Ioi_mem_nhds (by simpa [w, hγ0] using hp i))
  have hderiv_ev : (deriv (fun t : ℝ ↦ finiteJSD p (γ t))) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ ∑ i : ι, ((1 / 2) * Real.log (2 * w i t / (p.weights i + w i t))) *
        deriv (w i) t := by
    have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : ι, DifferentiableAt ℝ (w i) t ∧ 0 < w i t := by
      rw [eventually_all]; exact fun i ↦ (hw_ev_diff i).and (hw_ev_pos i)
    refine hall.mono fun t ht ↦ ?_
    have hd : HasDerivAt (fun s : ℝ ↦ finiteJSD p (γ s))
        (∑ i : ι, ((1 / 2) * Real.log (2 * w i t / (p.weights i + w i t))) * deriv (w i) t) t := by
      have hs := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
        (hasDerivAt_finiteJSKernel_right (hp i) (ht i).2).comp t (ht i).1.hasDerivAt
      exact hs.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ finiteJSD_def p (γ s))
    exact hd.deriv
  have hterm_d : ∀ i : ι, HasDerivAt
      (fun t : ℝ ↦ ((1 / 2) * Real.log (2 * w i t / (p.weights i + w i t))) * deriv (w i) t)
      ((1 / 4) * (v i ^ 2 / p.weights i)) 0 := fun i ↦ by
    have hwi0 : w i 0 = p.weights i := by simp [w, hγ0]
    have hlog_d : HasDerivAt (fun t : ℝ ↦ (1 / 2) * Real.log (2 * w i t / (p.weights i + w i t)))
        ((p.weights i / (2 * p.weights i * (p.weights i + p.weights i))) * v i) 0 := by
      have houter : HasDerivAt (fun z ↦ (1 / 2) * Real.log (2 * z / (p.weights i + z)))
          (p.weights i / (2 * p.weights i * (p.weights i + p.weights i))) (w i 0) := by
        rw [hwi0]; exact hasDerivAt_half_log_two_div_add (hp i) (hp i)
      exact houter.comp (0 : ℝ) ((hw_c2 i).differentiableAt (by simp)).hasDerivAt
    have hlog0 : (1 / 2 : ℝ) * Real.log (2 * w i 0 / (p.weights i + w i 0)) = 0 := by
      rw [hwi0, show 2 * p.weights i / (p.weights i + p.weights i) = 1 by
        field_simp [(hp i).ne']; ring, Real.log_one, mul_zero]
    have hdw_d : DifferentiableAt ℝ (deriv (w i)) 0 :=
      ((hw_c2 i).derivWithin (m := 1) (by exact_mod_cast (by decide : 1 + 1 ≤ 2))).differentiableAt
        (by simp)
    refine (hlog_d.mul hdw_d.hasDerivAt).congr_deriv ?_
    rw [hlog0, zero_mul, add_zero]
    have hpi : p.weights i ≠ 0 := (hp i).ne'
    dsimp [v]; field_simp [hpi]; ring
  rw [hderiv_ev.deriv_eq, (HasDerivAt.fun_sum fun i _ ↦ hterm_d i).deriv, Finset.mul_sum]

/-- **Second derivative of base-2 finite Jensen–Shannon divergence along a $C^2$ curve**. -/
theorem deriv_deriv_finiteJSDBase2_right_at_zero {ι : Type*} [Fintype ι]
    {p : Convexity.StdSimplex ℝ ι} (hp : ∀ i : ι, 0 < p.weights i)
    {γ : ℝ → Convexity.StdSimplex ℝ ι} (hγ0 : γ 0 = p)
    (hγ_c2 : ContDiffAt ℝ 2 (fun t i ↦ (γ t).weights i) 0) :
    deriv (deriv (fun t : ℝ ↦ finiteJSDBase2 p (γ t))) 0 =
      (1 / (4 * Real.log 2)) *
        ∑ i : ι, (deriv (fun t : ℝ ↦ (γ t).weights i) 0) ^ 2 / p.weights i := by
  have heq : (fun t : ℝ ↦ finiteJSDBase2 p (γ t)) =
      fun t : ℝ ↦ (Real.log 2)⁻¹ * finiteJSD p (γ t) := by
    ext t; rw [finiteJSDBase2_def, div_eq_inv_mul]
  rw [heq, show deriv (fun t : ℝ ↦ (Real.log 2)⁻¹ * finiteJSD p (γ t)) =
      fun t : ℝ ↦ (Real.log 2)⁻¹ * deriv (fun s : ℝ ↦ finiteJSD p (γ s)) t by
        ext t; exact deriv_const_mul_field (Real.log 2)⁻¹,
    deriv_const_mul_field, deriv_deriv_finiteJSD_right_at_zero hp hγ0 hγ_c2]
  ring

/-- **Mixed Hessian recovery of the Fisher–Rao metric tensor**: for $p \in \Delta_\iota^\circ$ and
curves $\gamma_1, \gamma_2$ with $\gamma_1(0) = \gamma_2(0) = p$, $\gamma_1'(0) = u$,
$\gamma_2'(0) = v$,
$-4 \left.\frac{\mathrm{d}}{\mathrm{d}s}\right|_{s=0}
\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0} D_{\mathrm{JS}}(\gamma_1(s), \gamma_2(t))
= \sum_{i \in \iota} \frac{u_i v_i}{p_i}$. -/
theorem mixed_hessian_finiteJSD_at_zero {ι : Type*} [Fintype ι]
    {p : Convexity.StdSimplex ℝ ι} (hp : ∀ i : ι, 0 < p.weights i)
    {γ₁ γ₂ : ℝ → Convexity.StdSimplex ℝ ι} (hγ₁0 : γ₁ 0 = p) (hγ₂0 : γ₂ 0 = p)
    {u v : ι → ℝ}
    (hγ₁u : ∀ i : ι, HasDerivAt (fun s : ℝ ↦ (γ₁ s).weights i) (u i) 0)
    (hγ₂v : ∀ i : ι, HasDerivAt (fun t : ℝ ↦ (γ₂ t).weights i) (v i) 0) :
    -4 * deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ finiteJSD (γ₁ s) (γ₂ t)) 0) 0 =
      ∑ i : ι, u i * v i / p.weights i := by
  have hγ₁_pos : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i : ι, 0 < (γ₁ s).weights i := by
    rw [eventually_all]
    exact fun i ↦ (hγ₁u i).continuousAt.eventually (Ioi_mem_nhds (by simpa [hγ₁0] using hp i))
  have hinner : (fun s : ℝ ↦ deriv (fun t : ℝ ↦ finiteJSD (γ₁ s) (γ₂ t)) 0) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ ↦ ∑ i : ι,
        ((1 / 2) * Real.log (2 * p.weights i / ((γ₁ s).weights i + p.weights i))) * v i := by
    refine hγ₁_pos.mono fun s hs ↦ ?_
    have hd : HasDerivAt (fun t : ℝ ↦ finiteJSD (γ₁ s) (γ₂ t))
        (∑ i : ι, ((1 / 2) * Real.log (2 * p.weights i / ((γ₁ s).weights i + p.weights i))) * v i)
        0 := by
      have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ by
        have hk : HasDerivAt (fun z ↦ finiteJSKernel ((γ₁ s).weights i) z)
            ((1 / 2) * Real.log (2 * p.weights i / ((γ₁ s).weights i + p.weights i)))
            ((γ₂ 0).weights i) := by
          rw [hγ₂0]; exact hasDerivAt_finiteJSKernel_right (hs i) (hp i)
        exact hk.comp (0 : ℝ) (hγ₂v i)
      exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ finiteJSD_def (γ₁ s) (γ₂ t))
    exact hd.deriv
  have houter : HasDerivAt
      (fun s : ℝ ↦ ∑ i : ι,
        ((1 / 2) * Real.log (2 * p.weights i / ((γ₁ s).weights i + p.weights i))) * v i)
      (∑ i : ι, (-(1 / 4 : ℝ)) * (u i * v i / p.weights i)) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have ha := hp i
    have hden : HasDerivAt (fun s : ℝ ↦ (γ₁ s).weights i + p.weights i) (u i) 0 :=
      (hγ₁u i).add_const (p.weights i)
    have hq : HasDerivAt (fun s : ℝ ↦ 2 * p.weights i / ((γ₁ s).weights i + p.weights i))
        (-(2 * p.weights i) * u i / (p.weights i + p.weights i) ^ 2) 0 := by
      have hdiv := (hasDerivAt_const (0 : ℝ) (2 * p.weights i)).div hden (by rw [hγ₁0]; positivity)
      refine hdiv.congr_deriv ?_; rw [hγ₁0]; ring
    have hlog : HasDerivAt
        (fun s : ℝ ↦ Real.log (2 * p.weights i / ((γ₁ s).weights i + p.weights i)))
        (-u i / (2 * p.weights i)) 0 := by
      have hl := hq.log (by rw [hγ₁0]; positivity)
      refine hl.congr_deriv ?_; rw [hγ₁0]; field_simp [ha.ne']; ring
    refine ((hlog.const_mul (1 / 2)).mul_const (v i)).congr_deriv ?_
    field_simp [ha.ne']; ring
  rw [hinner.deriv_eq, houter.deriv, ← Finset.mul_sum]; ring

/-- **Mixed Hessian recovery of the Fisher–Rao metric tensor for base-2 JSD**. -/
theorem mixed_hessian_finiteJSDBase2_at_zero {ι : Type*} [Fintype ι]
    {p : Convexity.StdSimplex ℝ ι} (hp : ∀ i : ι, 0 < p.weights i)
    {γ₁ γ₂ : ℝ → Convexity.StdSimplex ℝ ι} (hγ₁0 : γ₁ 0 = p) (hγ₂0 : γ₂ 0 = p)
    {u v : ι → ℝ}
    (hγ₁u : ∀ i : ι, HasDerivAt (fun s : ℝ ↦ (γ₁ s).weights i) (u i) 0)
    (hγ₂v : ∀ i : ι, HasDerivAt (fun t : ℝ ↦ (γ₂ t).weights i) (v i) 0) :
    -4 * Real.log 2 * deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ finiteJSDBase2 (γ₁ s) (γ₂ t)) 0) 0 =
      ∑ i : ι, u i * v i / p.weights i := by
  have heq : (fun s : ℝ ↦ deriv (fun t : ℝ ↦ finiteJSDBase2 (γ₁ s) (γ₂ t)) 0) =
      fun s : ℝ ↦ (Real.log 2)⁻¹ * deriv (fun t : ℝ ↦ finiteJSD (γ₁ s) (γ₂ t)) 0 := by
    ext s
    rw [show (fun t : ℝ ↦ finiteJSDBase2 (γ₁ s) (γ₂ t)) =
      fun t : ℝ ↦ (Real.log 2)⁻¹ * finiteJSD (γ₁ s) (γ₂ t) by
        ext t; rw [finiteJSDBase2_def, div_eq_inv_mul]]
    exact deriv_const_mul_field (Real.log 2)⁻¹
  rw [heq, deriv_const_mul_field, ← mul_assoc,
    show -4 * Real.log 2 * (Real.log 2)⁻¹ = -4 by
      rw [mul_assoc, mul_inv_cancel₀ (Real.log_pos one_lt_two).ne', mul_one]]
  exact mixed_hessian_finiteJSD_at_zero hp hγ₁0 hγ₂0 hγ₁u hγ₂v

private lemma nonneg_of_deriv2_nonneg_on_Icc {a b : ℝ} (hab : a ≤ b) (f f' f'' : ℝ → ℝ)
    (hfa : f a = 0) (hf'a : f' a = 0)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ Set.Icc a b, 0 ≤ f'' x) : 0 ≤ f b := by
  have hmono' : MonotoneOn f' (Set.Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun x hx ↦ (hf' x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hf' x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ hf'' x (interior_subset hx))
  have hmono : MonotoneOn f (Set.Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hf x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ hf'a ▸ hmono' (Set.left_mem_Icc.2 hab) (interior_subset hx)
        (interior_subset hx).1)
  exact hfa ▸ hmono (Set.left_mem_Icc.2 hab) (Set.right_mem_Icc.2 hab) hab

private lemma nonneg_of_deriv2_nonneg_symm {a y : ℝ} (f f' f'' : ℝ → ℝ)
    (hfa : f a = 0) (hf'a : f' a = 0)
    (hf : ∀ x ∈ Set.uIcc a y, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.uIcc a y, HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ Set.uIcc a y, 0 ≤ f'' x) : 0 ≤ f y := by
  rcases le_total a y with hay | hya
  · rw [Set.uIcc_of_le hay] at hf hf' hf''
    exact nonneg_of_deriv2_nonneg_on_Icc hay f f' f'' hfa hf'a hf hf' hf''
  · rw [Set.uIcc_of_ge hya] at hf hf' hf''
    let g : ℝ → ℝ := fun s ↦ f (a - s)
    let g' : ℝ → ℝ := fun s ↦ -f' (a - s)
    let g'' : ℝ → ℝ := fun s ↦ f'' (a - s)
    have hmap : ∀ s ∈ Set.Icc (0 : ℝ) (a - y), a - s ∈ Set.Icc y a := fun s hs ↦
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hsub : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ a - u) (-1) s := fun s ↦
      ((hasDerivAt_const s a).sub (hasDerivAt_id s)).congr_deriv (by ring)
    have hgb := nonneg_of_deriv2_nonneg_on_Icc (sub_nonneg.2 hya) g g' g''
      (by simp [g, hfa]) (by simp [g', hf'a])
      (fun s hs ↦ ((hf (a - s) (hmap s hs)).comp s (hsub s)).congr_deriv (by dsimp [g']; ring))
      (fun s hs ↦ (((hf' (a - s) (hmap s hs)).comp s (hsub s)).neg).congr_deriv
        (by dsimp [g'']; ring))
      (fun s hs ↦ hf'' (a - s) (hmap s hs))
    simpa [g] using hgb

private lemma finiteJSKernel_quadratic_bounds {a y m M : ℝ} (ha : 0 < a) (_hy : 0 < y)
    (hm : 0 < m) (hma : m ≤ a) (hmy : m ≤ y) (haM : a ≤ M) (hyM : y ≤ M) :
    a / (4 * M * (a + M)) * (y - a) ^ 2 ≤ finiteJSKernel a y ∧
      finiteJSKernel a y ≤ a / (4 * m * (a + m)) * (y - a) ^ 2 := by
  have hmem : ∀ x ∈ Set.uIcc a y, m ≤ x ∧ x ≤ M := fun x hx ↦ by
    rw [Set.mem_uIcc] at hx; rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hbound : ∀ c : ℝ,
      (∀ x ∈ Set.uIcc a y, c ≤ a / (2 * x * (a + x))) →
      (c / 2) * (y - a) ^ 2 ≤ finiteJSKernel a y := fun c hc ↦ by
    have hnn := nonneg_of_deriv2_nonneg_symm
      (fun x ↦ finiteJSKernel a x - (c / 2) * (x - a) ^ 2)
      (fun x ↦ (1 / 2) * Real.log (2 * x / (a + x)) - c * (x - a))
      (fun x ↦ a / (2 * x * (a + x)) - c)
      (by simp)
      (by rw [sub_self, mul_zero, sub_zero, show 2 * a / (a + a) = 1 by
            rw [← two_mul, div_self (by positivity)], Real.log_one, mul_zero])
      (fun x hx ↦ ((hasDerivAt_finiteJSKernel_right ha (hm.trans_le (hmem x hx).1)).sub
        ((((hasDerivAt_id x).sub_const a).pow 2).const_mul (c / 2))).congr_deriv
        (by simp only [id_eq]; ring))
      (fun x hx ↦ ((hasDerivAt_half_log_two_div_add ha (hm.trans_le (hmem x hx).1)).sub
        (((hasDerivAt_id x).sub_const a).const_mul c)).congr_deriv (by ring))
      (fun x hx ↦ sub_nonneg.2 (hc x hx))
    linarith
  have hbound_hi : ∀ c : ℝ,
      (∀ x ∈ Set.uIcc a y, a / (2 * x * (a + x)) ≤ c) →
      finiteJSKernel a y ≤ (c / 2) * (y - a) ^ 2 := fun c hc ↦ by
    have hnn := nonneg_of_deriv2_nonneg_symm
      (fun x ↦ (c / 2) * (x - a) ^ 2 - finiteJSKernel a x)
      (fun x ↦ c * (x - a) - (1 / 2) * Real.log (2 * x / (a + x)))
      (fun x ↦ c - a / (2 * x * (a + x)))
      (by simp)
      (by rw [sub_self, mul_zero, zero_sub, show 2 * a / (a + a) = 1 by
            rw [← two_mul, div_self (by positivity)], Real.log_one, mul_zero, neg_zero])
      (fun x hx ↦ (((((hasDerivAt_id x).sub_const a).pow 2).const_mul (c / 2)).sub
        (hasDerivAt_finiteJSKernel_right ha (hm.trans_le (hmem x hx).1))).congr_deriv
        (by simp only [id_eq]; ring))
      (fun x hx ↦ ((((hasDerivAt_id x).sub_const a).const_mul c).sub
        (hasDerivAt_half_log_two_div_add ha (hm.trans_le (hmem x hx).1))).congr_deriv (by ring))
      (fun x hx ↦ sub_nonneg.2 (hc x hx))
    linarith
  refine ⟨?_, ?_⟩
  · have h := hbound (a / (2 * M * (a + M))) fun x hx ↦ by
      have hx' := hmem x hx
      have hxpos : 0 < x := hm.trans_le hx'.1
      exact div_le_div_of_nonneg_left ha.le (by positivity) (by nlinarith)
    exact h.trans_eq' (by field_simp; ring)
  · have h := hbound_hi (a / (2 * m * (a + m))) fun x hx ↦ by
      have hx' := hmem x hx
      exact div_le_div_of_nonneg_left ha.le (by positivity) (by nlinarith)
    exact h.trans_eq (by field_simp; ring)

/-- **Quadratic Fisher–Rao limit of finite Jensen–Shannon divergence along any differentiable
curve**:
for $p \in \Delta_\iota^\circ$ and $\gamma$ differentiable at $0$ with $\gamma(0) = p$,
$\gamma'(0) = v$, $D_{\mathrm{JS}}(p, \gamma(t)) / t^2 \to \frac{1}{8} \sum_i v_i^2 / p_i$ as
$t \to 0$, $t \ne 0$. -/
theorem tendsto_finiteJSD_div_sq {ι : Type*} [Fintype ι]
    {p : Convexity.StdSimplex ℝ ι} (hp : ∀ i : ι, 0 < p.weights i)
    {γ : ℝ → Convexity.StdSimplex ℝ ι} (hγ0 : γ 0 = p) {v : ι → ℝ}
    (hγv : ∀ i : ι, HasDerivAt (fun t : ℝ ↦ (γ t).weights i) (v i) 0) :
    Tendsto (fun t : ℝ ↦ finiteJSD p (γ t) / t ^ 2) (𝓝[≠] 0)
      (𝓝 ((1 / 8) * ∑ i : ι, (v i) ^ 2 / p.weights i)) := by
  have hterm : ∀ i : ι, Tendsto (fun t : ℝ ↦ finiteJSKernel (p.weights i) ((γ t).weights i) / t ^ 2)
      (𝓝[≠] 0) (𝓝 ((1 / 8) * ((v i) ^ 2 / p.weights i))) := fun i ↦ by
    set a := p.weights i
    have ha : 0 < a := hp i
    have hcont : Tendsto (fun t : ℝ ↦ (γ t).weights i) (𝓝[≠] 0) (𝓝 a) := by
      have hc := (hγv i).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      simpa [hγ0, a] using hc
    have hslope : Tendsto (fun t : ℝ ↦ ((γ t).weights i - a) / t) (𝓝[≠] 0) (𝓝 (v i)) := by
      have hs := (hasDerivAt_iff_tendsto_slope_zero.1 (hγv i))
      simpa [hγ0, a, div_eq_inv_mul, smul_eq_mul] using hs
    have hslope_sq : Tendsto (fun t : ℝ ↦ (((γ t).weights i - a) / t) ^ 2) (𝓝[≠] 0)
        (𝓝 ((v i) ^ 2)) := hslope.pow 2
    let lo : ℝ → ℝ := fun t ↦ a / (4 * max a ((γ t).weights i) *
      (a + max a ((γ t).weights i))) * (((γ t).weights i - a) / t) ^ 2
    let hi : ℝ → ℝ := fun t ↦ a / (4 * min a ((γ t).weights i) *
      (a + min a ((γ t).weights i))) * (((γ t).weights i - a) / t) ^ 2
    have hmax : Tendsto (fun t : ℝ ↦ max a ((γ t).weights i)) (𝓝[≠] 0) (𝓝 a) := by
      simpa using (tendsto_const_nhds (x := a)).max hcont
    have hmin : Tendsto (fun t : ℝ ↦ min a ((γ t).weights i)) (𝓝[≠] 0) (𝓝 a) := by
      simpa using (tendsto_const_nhds (x := a)).min hcont
    have hlim_c : a / (4 * a * (a + a)) * (v i) ^ 2 = (1 / 8) * ((v i) ^ 2 / a) := by
      field_simp [ha.ne']; ring
    have hlo_t : Tendsto lo (𝓝[≠] 0) (𝓝 ((1 / 8) * ((v i) ^ 2 / a))) := by
      rw [← hlim_c]
      exact (tendsto_const_nhds.div (((tendsto_const_nhds.mul hmax).mul
        (tendsto_const_nhds.add hmax))) (by positivity)).mul hslope_sq
    have hhi_t : Tendsto hi (𝓝[≠] 0) (𝓝 ((1 / 8) * ((v i) ^ 2 / a))) := by
      rw [← hlim_c]
      exact (tendsto_const_nhds.div (((tendsto_const_nhds.mul hmin).mul
        (tendsto_const_nhds.add hmin))) (by positivity)).mul hslope_sq
    have hev_pos : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < (γ t).weights i := hcont.eventually (Ioi_mem_nhds ha)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
    · filter_upwards [hev_pos, self_mem_nhdsWithin] with t ht ht0
      have hb := (finiteJSKernel_quadratic_bounds ha ht (lt_min ha ht) (min_le_left _ _)
        (min_le_right _ _) (le_max_left _ _) (le_max_right _ _)).1
      calc lo t = (a / (4 * max a ((γ t).weights i) * (a + max a ((γ t).weights i))) *
            ((γ t).weights i - a) ^ 2) / t ^ 2 := by dsimp [lo]; rw [div_pow]; ring
        _ ≤ finiteJSKernel a ((γ t).weights i) / t ^ 2 :=
            div_le_div_of_nonneg_right hb (sq_nonneg t)
    · filter_upwards [hev_pos, self_mem_nhdsWithin] with t ht ht0
      have hb := (finiteJSKernel_quadratic_bounds ha ht (lt_min ha ht) (min_le_left _ _)
        (min_le_right _ _) (le_max_left _ _) (le_max_right _ _)).2
      calc finiteJSKernel a ((γ t).weights i) / t ^ 2
          ≤ (a / (4 * min a ((γ t).weights i) * (a + min a ((γ t).weights i))) *
              ((γ t).weights i - a) ^ 2) / t ^ 2 := div_le_div_of_nonneg_right hb (sq_nonneg t)
        _ = hi t := by dsimp [hi]; rw [div_pow]; ring
  have hsum : Tendsto (fun t : ℝ ↦ ∑ i : ι, finiteJSKernel (p.weights i) ((γ t).weights i) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (∑ i : ι, (1 / 8) * ((v i) ^ 2 / p.weights i))) := by
    classical
    induction (Finset.univ : Finset ι) using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hterm a).add ih
  rw [← Finset.mul_sum] at hsum
  refine hsum.congr fun t ↦ ?_
  rw [finiteJSD_def, Finset.sum_div]

/-- **Second-order little-$o$ Fisher–Rao Taylor expansion along any differentiable curve**:
$D_{\mathrm{JS}}(p, \gamma(t)) - \frac{t^2}{8}\sum_i \frac{v_i^2}{p_i} = o(t^2)$ as $t \to 0$. -/
theorem isLittleO_finiteJSD_sub_fisherRao {ι : Type*} [Fintype ι]
    {p : Convexity.StdSimplex ℝ ι} (hp : ∀ i : ι, 0 < p.weights i)
    {γ : ℝ → Convexity.StdSimplex ℝ ι} (hγ0 : γ 0 = p) {v : ι → ℝ}
    (hγv : ∀ i : ι, HasDerivAt (fun t : ℝ ↦ (γ t).weights i) (v i) 0) :
    (fun t : ℝ ↦ finiteJSD p (γ t) - (t ^ 2 / 8) * ∑ i : ι, (v i) ^ 2 / p.weights i) =o[𝓝 0]
      (fun t : ℝ ↦ t ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hsub : Tendsto (fun t : ℝ ↦
      (finiteJSD p (γ t) - (t ^ 2 / 8) * ∑ i : ι, (v i) ^ 2 / p.weights i) / t ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    have h0 := (tendsto_finiteJSD_div_sq hp hγ0 hγv).sub_const
      ((1 / 8) * ∑ i : ι, (v i) ^ 2 / p.weights i)
    rw [sub_self] at h0
    refine h0.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    have ht0 : t ≠ 0 := ht
    field_simp [ht0]
  have hev := Metric.tendsto_nhds.1 hsub c hc
  rw [eventually_nhdsWithin_iff] at hev
  refine hev.mono fun t ht ↦ ?_
  by_cases ht0 : t = 0
  · subst ht0; simp [hγ0]
  · have hlt := ht ht0
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (sq_nonneg t)] at hlt
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
    exact ((div_lt_iff₀ (sq_pos_of_ne_zero ht0)).1 hlt).le

/-- **Infinitesimal metric speed of `InformationTheory.finiteJSDist`**:
$d_{\mathrm{JS}}(p, \gamma(t)) / |t| \to \sqrt{\frac{1}{8}\sum_i v_i^2 / p_i}$ as $t \to 0$,
$t \ne 0$. -/
theorem tendsto_finiteJSDist_div_abs {ι : Type*} [Fintype ι]
    {p : Convexity.StdSimplex ℝ ι} (hp : ∀ i : ι, 0 < p.weights i)
    {γ : ℝ → Convexity.StdSimplex ℝ ι} (hγ0 : γ 0 = p) {v : ι → ℝ}
    (hγv : ∀ i : ι, HasDerivAt (fun t : ℝ ↦ (γ t).weights i) (v i) 0) :
    Tendsto (fun t : ℝ ↦ finiteJSDist p (γ t) / |t|) (𝓝[≠] 0)
      (𝓝 (√((1 / 8) * ∑ i : ι, (v i) ^ 2 / p.weights i))) := by
  refine ((tendsto_finiteJSD_div_sq hp hγ0 hγv).sqrt).congr'
    (eventually_nhdsWithin_of_forall fun t _ ↦ ?_)
  dsimp only
  rw [finiteJSDist_def, Real.sqrt_div (finiteJSD_nonneg p (γ t)), Real.sqrt_sq_eq_abs]

/-- **Infinitesimal metric speed of `InformationTheory.finiteJSDistBase2`**:
$d_{\mathrm{JS}, 2}(p, \gamma(t)) / |t| \to \sqrt{\frac{1}{8 \log 2}\sum_i v_i^2 / p_i}$. -/
theorem tendsto_finiteJSDistBase2_div_abs {ι : Type*} [Fintype ι]
    {p : Convexity.StdSimplex ℝ ι} (hp : ∀ i : ι, 0 < p.weights i)
    {γ : ℝ → Convexity.StdSimplex ℝ ι} (hγ0 : γ 0 = p) {v : ι → ℝ}
    (hγv : ∀ i : ι, HasDerivAt (fun t : ℝ ↦ (γ t).weights i) (v i) 0) :
    Tendsto (fun t : ℝ ↦ finiteJSDistBase2 p (γ t) / |t|) (𝓝[≠] 0)
      (𝓝 (√((1 / (8 * Real.log 2)) * ∑ i : ι, (v i) ^ 2 / p.weights i))) := by
  have hdiv := (tendsto_finiteJSDist_div_abs hp hγ0 hγv).div_const √(Real.log 2)
  refine (hdiv.congr fun t ↦ by rw [finiteJSDistBase2_eq_div, div_right_comm]).trans_eq ?_
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [← Real.sqrt_div (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
    div_nonneg (sq_nonneg _) (hp i).le))]
  congr 1; field_simp [hl2.ne']

/-- **Infinitesimal metric speed of the Bhattacharyya angle**:
$\arccos B(p, \gamma(t)) / |t| \to \sqrt{\frac{1}{4}\sum_i v_i^2 / p_i}$ as $t \to 0$,
$t \ne 0$. -/
theorem tendsto_arccos_simplexBhattacharyya_div_abs {ι : Type*} [Fintype ι]
    {p : Convexity.StdSimplex ℝ ι} (hp : ∀ i : ι, 0 < p.weights i)
    {γ : ℝ → Convexity.StdSimplex ℝ ι} (hγ0 : γ 0 = p) {v : ι → ℝ}
    (hγv : ∀ i : ι, HasDerivAt (fun t : ℝ ↦ (γ t).weights i) (v i) 0) :
    Tendsto (fun t : ℝ ↦ Real.arccos (simplexBhattacharyya p (γ t)) / |t|) (𝓝[≠] 0)
      (𝓝 (√((1 / 4) * ∑ i : ι, (v i) ^ 2 / p.weights i))) := by
  have hH_sq : Tendsto (fun t : ℝ ↦ simplexHellingerSq p (γ t) / t ^ 2) (𝓝[≠] 0)
      (𝓝 ((1 / 8) * ∑ i : ι, (v i) ^ 2 / p.weights i)) := by
    have hterm : ∀ i : ι, Tendsto
        (fun t : ℝ ↦ ((√(p.weights i) - √((γ t).weights i)) / t) ^ 2) (𝓝[≠] 0)
        (𝓝 ((v i) ^ 2 / (4 * p.weights i))) := fun i ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ √((γ t).weights i)) (v i / (2 * √(p.weights i))) 0 := by
        have hsq : HasDerivAt (fun x ↦ √x) (1 / (2 * √(p.weights i))) ((γ 0).weights i) := by
          rw [hγ0]; exact Real.hasDerivAt_sqrt (hp i).ne'
        exact (hsq.comp (0 : ℝ) (hγv i)).congr_deriv (by ring)
      have hs := hasDerivAt_iff_tendsto_slope_zero.1 hd
      have hq : Tendsto (fun t : ℝ ↦ (√(p.weights i) - √((γ t).weights i)) / t) (𝓝[≠] 0)
          (𝓝 (-(v i / (2 * √(p.weights i))))) := by
        refine (hs.neg).congr fun t ↦ ?_
        simp only [hγ0, smul_eq_mul]; field_simp; ring
      refine (hq.pow 2).trans_eq ?_
      rw [neg_sq, div_pow, mul_pow, Real.sq_sqrt (hp i).le]; ring
    have hsum : Tendsto (fun t : ℝ ↦ ∑ i : ι, ((√(p.weights i) - √((γ t).weights i)) / t) ^ 2)
        (𝓝[≠] 0) (𝓝 (∑ i : ι, (v i) ^ 2 / (4 * p.weights i))) := by
      classical
      induction (Finset.univ : Finset ι) using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hterm a).add ih
    refine ((hsum.const_mul (1 / 2)).congr fun t ↦ ?_).trans_eq ?_
    · rw [simplexHellingerSq_def, mul_div_assoc, Finset.sum_div]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [div_pow]
    · congr 1; simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hH_abs : Tendsto (fun t : ℝ ↦ simplexHellingerDist p (γ t) / |t|) (𝓝[≠] 0)
      (𝓝 (√((1 / 8) * ∑ i : ι, (v i) ^ 2 / p.weights i))) :=
    (hH_sq.sqrt).congr' (eventually_nhdsWithin_of_forall fun t _ ↦ by
      dsimp only
      rw [simplexHellingerDist_def, Real.sqrt_div (simplexHellingerSq_nonneg p (γ t)),
        Real.sqrt_sq_eq_abs])
  have hH_zero : Tendsto (fun t : ℝ ↦ simplexHellingerDist p (γ t)) (𝓝[≠] 0) (𝓝 0) := by
    have habs0 : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa using (hH_abs.mul habs0).congr' (eventually_nhdsWithin_of_forall fun t ht ↦
      div_mul_cancel₀ _ (abs_ne_zero.2 ht))
  have hL : √2 * √((1 / 8) * ∑ i : ι, (v i) ^ 2 / p.weights i) =
      √((1 / 4) * ∑ i : ι, (v i) ^ 2 / p.weights i) := by
    rw [← Real.sqrt_mul zero_le_two]; congr 1; ring
  have hlo : Tendsto (fun t : ℝ ↦ √2 * (simplexHellingerDist p (γ t) / |t|)) (𝓝[≠] 0)
      (𝓝 (√((1 / 4) * ∑ i : ι, (v i) ^ 2 / p.weights i))) := hL ▸ hH_abs.const_mul √2
  have hhi : Tendsto (fun t : ℝ ↦ √2 * (simplexHellingerDist p (γ t) / |t|) +
      (2 * √2 / 3) * (simplexHellingerDist p (γ t) / |t|) * simplexHellingerDist p (γ t) ^ 2)
      (𝓝[≠] 0) (𝓝 (√((1 / 4) * ∑ i : ι, (v i) ^ 2 / p.weights i))) := by
    simpa using hlo.add (((hH_abs.const_mul (2 * √2 / 3)).mul (hH_zero.pow 2)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (arccos_sub_sqrt_two_mul_hellinger_bounds p (γ t)).1
      (abs_nonneg t)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have h := (arccos_sub_sqrt_two_mul_hellinger_bounds p (γ t)).2
    have hdiv := div_le_div_of_nonneg_right h (abs_nonneg t)
    refine hdiv.trans_eq ?_; ring

private lemma finiteJSKernel_cubic_remainder_bound {a δ : ℝ} (ha : 0 < a) (hδ : |δ| ≤ a / 2) :
    0 ≤ finiteJSKernel a (a + δ) - δ ^ 2 / (8 * a) + δ ^ 3 / (16 * a ^ 2) ∧
      finiteJSKernel a (a + δ) - δ ^ 2 / (8 * a) + δ ^ 3 / (16 * a ^ 2) ≤ δ ^ 4 / (6 * a ^ 3) := by
  have hmem : ∀ x ∈ Set.uIcc a (a + δ), a / 2 ≤ x ∧ |x - a| ≤ a / 2 := fun x hx ↦ by
    have hδ' := abs_le.1 hδ; rw [Set.mem_uIcc] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have h2nd : ∀ x ∈ Set.uIcc a (a + δ),
      a / (2 * x * (a + x)) - 1 / (4 * a) + 3 * (x - a) / (8 * a ^ 2) =
        (x - a) ^ 2 * (4 * a + 3 * x) / (8 * a ^ 2 * x * (a + x)) := fun x hx ↦ by
    have hxpos : 0 < x := by linarith [(hmem x hx).1]
    field_simp [ha.ne', hxpos.ne', (add_pos ha hxpos).ne']; ring
  have hlow := nonneg_of_deriv2_nonneg_symm
    (fun x ↦ finiteJSKernel a x - (x - a) ^ 2 / (8 * a) + (x - a) ^ 3 / (16 * a ^ 2))
    (fun x ↦ (1 / 2) * Real.log (2 * x / (a + x)) - (x - a) / (4 * a) +
      3 * (x - a) ^ 2 / (16 * a ^ 2))
    (fun x ↦ a / (2 * x * (a + x)) - 1 / (4 * a) + 3 * (x - a) / (8 * a ^ 2))
    (by rw [finiteJSKernel_self, sub_self]; ring)
    (by rw [sub_self, zero_div, sub_zero, zero_pow two_ne_zero, mul_zero, zero_div, add_zero,
          show 2 * a / (a + a) = 1 by field_simp [ha.ne']; ring, Real.log_one, mul_zero])
    (fun x hx ↦ by
      have hxpos : 0 < x := by linarith [(hmem x hx).1]
      refine (((hasDerivAt_finiteJSKernel_right ha hxpos).sub
        ((((hasDerivAt_id x).sub_const a).pow 2).div_const (8 * a))).add
        ((((hasDerivAt_id x).sub_const a).pow 3).div_const (16 * a ^ 2))).congr_deriv ?_
      simp only [id_eq]; field_simp [ha.ne']; ring)
    (fun x hx ↦ by
      have hxpos : 0 < x := by linarith [(hmem x hx).1]
      refine (((hasDerivAt_half_log_two_div_add ha hxpos).sub
        (((hasDerivAt_id x).sub_const a).div_const (4 * a))).add
        (((((hasDerivAt_id x).sub_const a).pow 2).const_mul 3).div_const
          (16 * a ^ 2))).congr_deriv ?_
      simp only [id_eq]; field_simp [ha.ne', hxpos.ne', (add_pos ha hxpos).ne']; ring)
    (fun x hx ↦ by
      rw [h2nd x hx]; have hxpos : 0 < x := by linarith [(hmem x hx).1]
      positivity)
  have hhi := nonneg_of_deriv2_nonneg_symm
    (fun x ↦ (x - a) ^ 4 / (6 * a ^ 3) -
      (finiteJSKernel a x - (x - a) ^ 2 / (8 * a) + (x - a) ^ 3 / (16 * a ^ 2)))
    (fun x ↦ 2 * (x - a) ^ 3 / (3 * a ^ 3) -
      ((1 / 2) * Real.log (2 * x / (a + x)) - (x - a) / (4 * a) + 3 * (x - a) ^ 2 / (16 * a ^ 2)))
    (fun x ↦ 2 * (x - a) ^ 2 / a ^ 3 -
      (a / (2 * x * (a + x)) - 1 / (4 * a) + 3 * (x - a) / (8 * a ^ 2)))
    (by rw [finiteJSKernel_self, sub_self]; ring)
    (by rw [sub_self, zero_pow (by norm_num), mul_zero, zero_div, zero_div, sub_zero,
          zero_pow two_ne_zero, mul_zero, zero_div, add_zero,
          show 2 * a / (a + a) = 1 by field_simp [ha.ne']; ring, Real.log_one, mul_zero, sub_zero])
    (fun x hx ↦ by
      have hxpos : 0 < x := by linarith [(hmem x hx).1]
      refine (((((hasDerivAt_id x).sub_const a).pow 4).div_const (6 * a ^ 3)).sub
        (((hasDerivAt_finiteJSKernel_right ha hxpos).sub
          ((((hasDerivAt_id x).sub_const a).pow 2).div_const (8 * a))).add
          ((((hasDerivAt_id x).sub_const a).pow 3).div_const (16 * a ^ 2)))).congr_deriv ?_
      simp only [id_eq]; field_simp [ha.ne']; ring)
    (fun x hx ↦ by
      have hxpos : 0 < x := by linarith [(hmem x hx).1]
      refine ((((((hasDerivAt_id x).sub_const a).pow 3).const_mul 2).div_const (3 * a ^ 3)).sub
        (((hasDerivAt_half_log_two_div_add ha hxpos).sub
          (((hasDerivAt_id x).sub_const a).div_const (4 * a))).add
          (((((hasDerivAt_id x).sub_const a).pow 2).const_mul 3).div_const
            (16 * a ^ 2)))).congr_deriv ?_
      simp only [id_eq]; field_simp [ha.ne', hxpos.ne', (add_pos ha hxpos).ne']; ring)
    (fun x hx ↦ by
      rw [h2nd x hx, sub_nonneg]
      have hx1 := (hmem x hx).1; have hx2 := (abs_le.1 (hmem x hx).2).2
      have hxpos : 0 < x := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hfactor : (4 * a + 3 * x) * a ≤ 16 * x * (a + x) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hfactor (mul_nonneg (sq_nonneg a) (sq_nonneg (x - a)))])
  exact ⟨by simpa using hlow, by linarith [show 0 ≤ δ ^ 4 / (6 * a ^ 3) -
    (finiteJSKernel a (a + δ) - δ ^ 2 / (8 * a) + δ ^ 3 / (16 * a ^ 2)) by simpa using hhi]⟩

/-- **Cubic affine Fisher–Rao Taylor expansion of `InformationTheory.finiteJSD`**:
for $p \in \Delta_\iota^\circ$ and any curve $q(t)$ agreeing with $p + t v$ near $0$,
$D_{\mathrm{JS}}(p, q(t)) - \frac{t^2}{8}\sum_i \frac{v_i^2}{p_i} +
\frac{t^3}{16}\sum_i \frac{v_i^3}{p_i^2} = O(t^4)$ as $t \to 0$. -/
theorem isBigO_finiteJSD_sub_cubic_taylor {ι : Type*} [Fintype ι]
    {p : Convexity.StdSimplex ℝ ι} (hp : ∀ i : ι, 0 < p.weights i) {v : ι → ℝ}
    {q : ℝ → Convexity.StdSimplex ℝ ι}
    (hq : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : ι, (q t).weights i = p.weights i + t * v i) :
    (fun t : ℝ ↦ finiteJSD p (q t) - (t ^ 2 / 8) * (∑ i : ι, (v i) ^ 2 / p.weights i) +
        (t ^ 3 / 16) * (∑ i : ι, (v i) ^ 3 / p.weights i ^ 2)) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ 4) := by
  let C : ℝ := ∑ i : ι, (v i) ^ 4 / (6 * p.weights i ^ 3)
  refine Asymptotics.IsBigO.of_bound C ?_
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : ι, |t * v i| ≤ p.weights i / 2 := by
    rw [eventually_all]
    exact fun i ↦ (Continuous.continuousAt (by fun_prop : Continuous fun t : ℝ ↦
      |t * v i|)).eventually (Iic_mem_nhds (by simpa using half_pos (hp i)))
  filter_upwards [hq, hsmall] with t hqt hst
  have hrew : finiteJSD p (q t) - (t ^ 2 / 8) * (∑ i : ι, (v i) ^ 2 / p.weights i) +
      (t ^ 3 / 16) * (∑ i : ι, (v i) ^ 3 / p.weights i ^ 2) =
      ∑ i : ι, (finiteJSKernel (p.weights i) (p.weights i + t * v i) -
        (t * v i) ^ 2 / (8 * p.weights i) + (t * v i) ^ 3 / (16 * p.weights i ^ 2)) := by
    rw [finiteJSD_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hqt i]; ring
  rw [hrew, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ t ^ 4)]
  have hsum_nn : 0 ≤ ∑ i : ι, (finiteJSKernel (p.weights i) (p.weights i + t * v i) -
      (t * v i) ^ 2 / (8 * p.weights i) + (t * v i) ^ 3 / (16 * p.weights i ^ 2)) :=
    Finset.sum_nonneg fun i _ ↦ (finiteJSKernel_cubic_remainder_bound (hp i) (hst i)).1
  rw [abs_of_nonneg hsum_nn]
  calc ∑ i : ι, (finiteJSKernel (p.weights i) (p.weights i + t * v i) -
          (t * v i) ^ 2 / (8 * p.weights i) + (t * v i) ^ 3 / (16 * p.weights i ^ 2))
      ≤ ∑ i : ι, (t * v i) ^ 4 / (6 * p.weights i ^ 3) :=
        Finset.sum_le_sum fun i _ ↦ (finiteJSKernel_cubic_remainder_bound (hp i) (hst i)).2
    _ = C * t ^ 4 := by
        dsimp [C]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Second-order $O(t^3)$ affine Taylor remainder for `InformationTheory.finiteJSD`**. -/
theorem isBigO_finiteJSD_sub_fisherRao_pow_three {ι : Type*} [Fintype ι]
    {p : Convexity.StdSimplex ℝ ι} (hp : ∀ i : ι, 0 < p.weights i) {v : ι → ℝ}
    {q : ℝ → Convexity.StdSimplex ℝ ι}
    (hq : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : ι, (q t).weights i = p.weights i + t * v i) :
    (fun t : ℝ ↦ finiteJSD p (q t) - (t ^ 2 / 8) * (∑ i : ι, (v i) ^ 2 / p.weights i)) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ 3) := by
  have h4 : (fun t : ℝ ↦ t ^ 4) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 3) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) 3) ht.le
  have h1 := (isBigO_finiteJSD_sub_cubic_taylor hp hq).trans h4
  have h2 : (fun t : ℝ ↦ (t ^ 3 / 16) * (∑ i : ι, (v i) ^ 3 / p.weights i ^ 2)) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ 3) := by
    have hc := Asymptotics.isBigO_const_mul_self
      ((1 / 16 : ℝ) * ∑ i : ι, (v i) ^ 3 / p.weights i ^ 2) (fun t : ℝ ↦ t ^ 3) (𝓝 (0 : ℝ))
    exact hc.congr_left fun t ↦ by ring
  exact (h1.sub h2).congr_left fun t ↦ by ring

/-- **Second-order $O(t^3)$ affine Taylor remainder for `InformationTheory.finiteJSDBase2`**. -/
theorem isBigO_finiteJSDBase2_sub_fisherRao_pow_three {ι : Type*} [Fintype ι]
    {p : Convexity.StdSimplex ℝ ι} (hp : ∀ i : ι, 0 < p.weights i) {v : ι → ℝ}
    {q : ℝ → Convexity.StdSimplex ℝ ι}
    (hq : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : ι, (q t).weights i = p.weights i + t * v i) :
    (fun t : ℝ ↦ finiteJSDBase2 p (q t) -
        (t ^ 2 / (8 * Real.log 2)) * (∑ i : ι, (v i) ^ 2 / p.weights i)) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ 3) := by
  have h := (isBigO_finiteJSD_sub_fisherRao_pow_three hp hq).const_mul_left (Real.log 2)⁻¹
  refine h.congr_left fun t ↦ ?_
  rw [finiteJSDBase2_def]; ring

private lemma sqrt_one_add_cubic_bound {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |√(1 + u) - (1 + u / 2 - u ^ 2 / 8 + u ^ 3 / 16)| ≤ u ^ 4 := by
  have hu' := abs_le.1 hu
  set P := 1 + u / 2 - u ^ 2 / 8 + u ^ 3 / 16
  have hP_pos : 1 / 2 ≤ P := by dsimp [P]; nlinarith [sq_nonneg u]
  have hdiff : P ^ 2 - (1 + u) = u ^ 4 * (20 - 4 * u + u ^ 2) / 256 := by dsimp [P]; ring
  have hpoly : 0 ≤ 20 - 4 * u + u ^ 2 ∧ 20 - 4 * u + u ^ 2 ≤ 256 :=
    ⟨by nlinarith, by nlinarith⟩
  have hfac : |P - √(1 + u)| * (P + √(1 + u)) = |P ^ 2 - (1 + u)| := by
    rw [← abs_of_nonneg (add_nonneg (by linarith) (Real.sqrt_nonneg _)), ← abs_mul,
      show (P - √(1 + u)) * (P + √(1 + u)) = P ^ 2 - (√(1 + u)) ^ 2 by ring,
      Real.sq_sqrt (by linarith)]
  have hsum_ge1 : (1 : ℝ) ≤ P + √(1 + u) := by
    have hs : 1 / 2 ≤ √(1 + u) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hbd : |P ^ 2 - (1 + u)| ≤ u ^ 4 := by
    rw [hdiff, abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) hpoly.1) (by norm_num))]
    have h4 : 0 ≤ u ^ 4 := by positivity
    nlinarith
  rw [abs_sub_comm]
  calc |P - √(1 + u)| ≤ |P - √(1 + u)| * (P + √(1 + u)) :=
        le_mul_of_one_le_right (abs_nonneg _) hsum_ge1
    _ = |P ^ 2 - (1 + u)| := hfac
    _ ≤ u ^ 4 := hbd

/-- **Fourth-order agreement between `finiteJSD` and half the squared Bhattacharyya angle**:
for $p \in \Delta_\iota^\circ$ and any affine perturbation $q(t) = p + t v$ near $0$,
$D_{\mathrm{JS}}(p, q(t)) - \frac{1}{2}(\arccos B(p, q(t)))^2 = O(t^4)$ as $t \to 0$. -/
theorem isBigO_finiteJSD_sub_half_sq_arccos {ι : Type*} [Fintype ι]
    {p : Convexity.StdSimplex ℝ ι} (hp : ∀ i : ι, 0 < p.weights i) {v : ι → ℝ}
    {q : ℝ → Convexity.StdSimplex ℝ ι}
    (hq : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : ι, (q t).weights i = p.weights i + t * v i) :
    (fun t : ℝ ↦ finiteJSD p (q t) - (1 / 2) * Real.arccos (simplexBhattacharyya p (q t)) ^ 2)
      =O[𝓝 0] (fun t : ℝ ↦ t ^ 4) := by
  have hv_sum : ∑ i : ι, v i = 0 := by
    obtain ⟨t, ht0, hqt⟩ : ∃ t : ℝ, t ≠ 0 ∧ ∀ i : ι, (q t).weights i = p.weights i + t * v i := by
      have hne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ i : ι, (q t).weights i = p.weights i + t * v i :=
        hq.filter_mono nhdsWithin_le_nhds
      obtain ⟨t, ht_eq, ht_ne⟩ := (hne.and self_mem_nhdsWithin).exists
      exact ⟨t, ht_ne, ht_eq⟩
    have htot : ∑ i : ι, (p.weights i + t * v i) = 1 := by
      simpa only [← hqt] using (q t).total_of_fintype
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, p.total_of_fintype] at htot
    exact (mul_eq_zero.1 (by linarith)).resolve_left ht0
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : ι, |t * v i| ≤ p.weights i / 2 := by
    rw [eventually_all]
    exact fun i ↦ (Continuous.continuousAt (by fun_prop : Continuous fun t : ℝ ↦
      |t * v i|)).eventually (Iic_mem_nhds (by simpa using half_pos (hp i)))
  have hH_cubic : (fun t : ℝ ↦ simplexHellingerSq p (q t) -
      (t ^ 2 / 8) * (∑ i : ι, (v i) ^ 2 / p.weights i) +
      (t ^ 3 / 16) * (∑ i : ι, (v i) ^ 3 / p.weights i ^ 2)) =O[𝓝 0] (fun t : ℝ ↦ t ^ 4) := by
    refine Asymptotics.IsBigO.of_bound (∑ i : ι, (v i) ^ 4 / p.weights i ^ 3) ?_
    filter_upwards [hq, hsmall] with t hqt hst
    have hB : simplexBhattacharyya p (q t) =
        ∑ i : ι, p.weights i * √(1 + t * v i / p.weights i) := by
      rw [simplexBhattacharyya_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpi := hp i
      rw [hqt i, show p.weights i * (p.weights i + t * v i) =
          p.weights i ^ 2 * (1 + t * v i / p.weights i) by field_simp [hpi.ne'],
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpi.le]
    have hrew : simplexHellingerSq p (q t) - (t ^ 2 / 8) * (∑ i : ι, (v i) ^ 2 / p.weights i) +
        (t ^ 3 / 16) * (∑ i : ι, (v i) ^ 3 / p.weights i ^ 2) =
        ∑ i : ι, p.weights i * ((1 + (t * v i / p.weights i) / 2 -
          (t * v i / p.weights i) ^ 2 / 8 + (t * v i / p.weights i) ^ 3 / 16) -
          √(1 + t * v i / p.weights i)) := by
      rw [simplexHellingerSq_eq_one_sub_simplexBhattacharyya, hB]
      have hpoly_sum : ∑ i : ι, p.weights i * (1 + (t * v i / p.weights i) / 2 -
          (t * v i / p.weights i) ^ 2 / 8 + (t * v i / p.weights i) ^ 3 / 16) =
          1 - (t ^ 2 / 8) * (∑ i : ι, (v i) ^ 2 / p.weights i) +
          (t ^ 3 / 16) * (∑ i : ι, (v i) ^ 3 / p.weights i ^ 2) := by
        have hterm : ∀ i : ι, p.weights i * (1 + (t * v i / p.weights i) / 2 -
            (t * v i / p.weights i) ^ 2 / 8 + (t * v i / p.weights i) ^ 3 / 16) =
            p.weights i + (t / 2) * v i - (t ^ 2 / 8) * ((v i) ^ 2 / p.weights i) +
              (t ^ 3 / 16) * ((v i) ^ 3 / p.weights i ^ 2) := fun i ↦ by
          field_simp [(hp i).ne']
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        rw [p.total_of_fintype, hv_sum, mul_zero, add_zero]
      simp_rw [mul_sub, Finset.sum_sub_distrib, hpoly_sum]; ring
    rw [hrew, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ t ^ 4)]
    calc |∑ i : ι, p.weights i * _|
        ≤ ∑ i : ι, |p.weights i * ((1 + (t * v i / p.weights i) / 2 -
            (t * v i / p.weights i) ^ 2 / 8 + (t * v i / p.weights i) ^ 3 / 16) -
            √(1 + t * v i / p.weights i))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, p.weights i * (t * v i / p.weights i) ^ 4 :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_of_pos (hp i), abs_sub_comm]
            have hu : |t * v i / p.weights i| ≤ 1 / 2 := by
              rw [abs_div, abs_of_pos (hp i), div_le_iff₀ (hp i)]; linarith [hst i]
            exact mul_le_mul_of_nonneg_left (sqrt_one_add_cubic_bound hu) (hp i).le
      _ = (∑ i : ι, (v i) ^ 4 / p.weights i ^ 3) * t ^ 4 := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by
            field_simp [(hp i).ne']
  have hH_sq_O : (fun t : ℝ ↦ simplexHellingerSq p (q t)) =O[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
    have h42 : (fun t : ℝ ↦ t ^ 4) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow,
        show |t| ^ 4 = |t| ^ 2 * |t| ^ 2 by ring]
      exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [abs_nonneg t])
    have h32 : (fun t : ℝ ↦ t ^ 3) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, pow_succ]
      exact mul_le_of_le_one_right (sq_nonneg _) ht.le
    have hq2 : (fun t : ℝ ↦ (t ^ 2 / 8) * (∑ i : ι, (v i) ^ 2 / p.weights i)) =O[𝓝 0]
        (fun t : ℝ ↦ t ^ 2) :=
      (Asymptotics.isBigO_const_mul_self ((1 / 8 : ℝ) * ∑ i : ι, (v i) ^ 2 / p.weights i)
        (fun t : ℝ ↦ t ^ 2) (𝓝 0)).congr_left fun t ↦ by ring
    have hc3 : (fun t : ℝ ↦ (t ^ 3 / 16) * (∑ i : ι, (v i) ^ 3 / p.weights i ^ 2)) =O[𝓝 0]
        (fun t : ℝ ↦ t ^ 2) :=
      ((Asymptotics.isBigO_const_mul_self ((1 / 16 : ℝ) * ∑ i : ι, (v i) ^ 3 / p.weights i ^ 2)
        (fun t : ℝ ↦ t ^ 3) (𝓝 0)).congr_left fun t ↦ by ring).trans h32
    exact ((hH_cubic.trans h42).add hq2 |>.sub hc3).congr_left fun t ↦ by ring
  have harc_diff : (fun t : ℝ ↦ (1 / 2) * Real.arccos (simplexBhattacharyya p (q t)) ^ 2 -
      simplexHellingerSq p (q t)) =O[𝓝 0] (fun t : ℝ ↦ t ^ 4) := by
    have hH4 : (fun t : ℝ ↦ simplexHellingerSq p (q t) ^ 2) =O[𝓝 0] (fun t : ℝ ↦ t ^ 4) := by
      simpa [show ∀ t : ℝ, (t ^ 2) ^ 2 = t ^ 4 by intro t; ring] using hH_sq_O.pow 2
    refine (Asymptotics.IsBigO.of_bound (2 : ℝ) (Eventually.of_forall fun t ↦ ?_)).trans hH4
    obtain ⟨hlo, hhi⟩ := arccos_sub_sqrt_two_mul_hellinger_bounds p (q t)
    set H := simplexHellingerDist p (q t)
    have hH_nn : 0 ≤ H := simplexHellingerDist_nonneg p (q t)
    have hH_le1 : H ≤ 1 := by
      dsimp [H]; rw [simplexHellingerDist_def]
      exact (Real.sqrt_le_sqrt (simplexHellingerSq_le_one p (q t))).trans_eq Real.sqrt_one
    have hHsq : H ^ 2 = simplexHellingerSq p (q t) := by
      dsimp [H]; rw [simplexHellingerDist_def, Real.sq_sqrt (simplexHellingerSq_nonneg p (q t))]
    have hlo_sq : H ^ 2 ≤ (1 / 2) * Real.arccos (simplexBhattacharyya p (q t)) ^ 2 := by
      have hs := sq_le_sq' (by
        have h1 : 0 ≤ √2 * H := mul_nonneg (Real.sqrt_nonneg 2) hH_nn
        have h2 := Real.arccos_nonneg (simplexBhattacharyya p (q t))
        linarith) hlo
      rw [mul_pow, Real.sq_sqrt zero_le_two] at hs; linarith
    have hhi_sq : (1 / 2) * Real.arccos (simplexBhattacharyya p (q t)) ^ 2 ≤
        H ^ 2 + 2 * H ^ 4 := by
      have hs := sq_le_sq' (by
        have h1 : 0 ≤ √2 * H + 2 * √2 / 3 * H ^ 3 := by positivity
        have h2 := Real.arccos_nonneg (simplexBhattacharyya p (q t))
        linarith) hhi
      have hpoly : (√2 * H + (2 * √2 / 3) * H ^ 3) ^ 2 =
          2 * H ^ 2 + (8 / 3) * H ^ 4 + (8 / 9) * H ^ 6 := by
        have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
        linear_combination (H ^ 2 + 4 / 3 * H ^ 4 + 4 / 9 * H ^ 6) * h2
      have h64 : H ^ 6 ≤ H ^ 4 := by
        rw [show H ^ 6 = H ^ 4 * H ^ 2 by ring]
        exact mul_le_of_le_one_right (pow_nonneg hH_nn 4) (by nlinarith)
      linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← hHsq, abs_of_nonneg (sub_nonneg.2 hlo_sq),
      abs_of_nonneg (sq_nonneg _), show (H ^ 2) ^ 2 = H ^ 4 by ring]
    linarith
  exact (((isBigO_finiteJSD_sub_cubic_taylor hp hq).sub hH_cubic).sub harc_diff).congr_left
    fun t ↦ by ring

/-- **Third-order agreement between base-2 JSD distance and rescaled Bhattacharyya angle**:
$d_{\mathrm{JS}, 2}(p, q(t)) - \frac{\arccos B(p, q(t))}{\sqrt{2 \log 2}} = O(t^3)$ as $t \to 0$. -/
theorem isBigO_finiteJSDistBase2_sub_arccos_pow_three {ι : Type*} [Fintype ι]
    {p : Convexity.StdSimplex ℝ ι} (hp : ∀ i : ι, 0 < p.weights i) {v : ι → ℝ}
    {q : ℝ → Convexity.StdSimplex ℝ ι}
    (hq : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : ι, (q t).weights i = p.weights i + t * v i) :
    (fun t : ℝ ↦ finiteJSDistBase2 p (q t) -
        Real.arccos (simplexBhattacharyya p (q t)) / √(2 * Real.log 2)) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ 3) := by
  by_cases hv0 : v = 0
  · refine (Asymptotics.isBigO_zero (fun t : ℝ ↦ t ^ 3) (𝓝 0)).congr' ?_ EventuallyEq.rfl
    refine hq.mono fun t hqt ↦ ?_
    have hqp : q t = p := Convexity.StdSimplex.ext (Finsupp.ext fun i ↦ by simp [hqt i, hv0])
    simp [hqp]
  · have hpos_fr : 0 < ∑ i : ι, (v i) ^ 2 / p.weights i := by
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, v i₀ ≠ 0 := Function.ne_iff.1 hv0
      exact Finset.sum_pos' (fun i _ ↦ div_nonneg (sq_nonneg _) (hp i).le)
        ⟨i₀, Finset.mem_univ i₀, div_pos (sq_pos_of_ne_zero hi₀) (hp i₀)⟩
    have hq0 : q 0 = p := by
      have h0 := hq.self_of_nhds
      exact Convexity.StdSimplex.ext (Finsupp.ext fun i ↦ by simpa using h0 i)
    have hqv : ∀ i : ι, HasDerivAt (fun t : ℝ ↦ (q t).weights i) (v i) 0 := fun i ↦
      (((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p.weights i)).congr_of_eventuallyEq
        (hq.mono fun t hqt ↦ hqt i) |>.congr_deriv (by ring)
    have hL_pos : 0 < √((1 / (8 * Real.log 2)) * ∑ i : ι, (v i) ^ 2 / p.weights i) :=
      Real.sqrt_pos.2 (mul_pos (one_div_pos.2 (mul_pos (by norm_num) (Real.log_pos one_lt_two)))
        hpos_fr)
    have hlb : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        (1 / 2) * √((1 / (8 * Real.log 2)) * ∑ i : ι, (v i) ^ 2 / p.weights i) ≤
          finiteJSDistBase2 p (q t) / |t| :=
      (tendsto_finiteJSDistBase2_div_abs hp hq0 hqv).eventually (Ici_mem_nhds (by linarith))
    obtain ⟨C, hC_ev⟩ := (isBigO_finiteJSD_sub_half_sq_arccos hp hq).bound
    set c₀ := (1 / 2) * √((1 / (8 * Real.log 2)) * ∑ i : ι, (v i) ^ 2 / p.weights i)
    refine Asymptotics.IsBigO.of_bound (C / (Real.log 2 * c₀)) ?_
    rw [eventually_nhdsWithin_iff] at hlb
    filter_upwards [hC_ev, hlb] with t hCt hlbt
    by_cases ht0 : t = 0
    · subst ht0; simp [hq0]
    · have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hdenom_ge : c₀ * |t| ≤
          finiteJSDistBase2 p (q t) +
            Real.arccos (simplexBhattacharyya p (q t)) / √(2 * Real.log 2) := by
        have h1 : c₀ * |t| ≤ finiteJSDistBase2 p (q t) :=
          (le_div_iff₀ (abs_pos.2 ht0)).1 (hlbt ht0)
        have h2 : 0 ≤ Real.arccos (simplexBhattacharyya p (q t)) / √(2 * Real.log 2) :=
          div_nonneg (Real.arccos_nonneg _) (Real.sqrt_nonneg _)
        linarith
      have hdiff_sq : (finiteJSDistBase2 p (q t) -
            Real.arccos (simplexBhattacharyya p (q t)) / √(2 * Real.log 2)) *
          (finiteJSDistBase2 p (q t) +
            Real.arccos (simplexBhattacharyya p (q t)) / √(2 * Real.log 2)) =
          (finiteJSD p (q t) - (1 / 2) * Real.arccos (simplexBhattacharyya p (q t)) ^ 2) /
            Real.log 2 := by
        rw [show (finiteJSDistBase2 p (q t) - _) * (finiteJSDistBase2 p (q t) + _) =
            finiteJSDistBase2 p (q t) ^ 2 -
              (Real.arccos (simplexBhattacharyya p (q t)) / √(2 * Real.log 2)) ^ 2 by ring,
          sq_finiteJSDistBase2, finiteJSDBase2_def, div_pow,
          Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.log 2)]
        field_simp [hlog2_pos.ne']
      have hc0_pos : 0 < c₀ := by dsimp [c₀]; exact mul_pos (by norm_num) hL_pos
      have habs_t_pos : 0 < |t| := abs_pos.2 ht0
      have hmul : |finiteJSDistBase2 p (q t) -
            Real.arccos (simplexBhattacharyya p (q t)) / √(2 * Real.log 2)| * (c₀ * |t|) ≤
          C / Real.log 2 * |t| ^ 4 := by
        calc |finiteJSDistBase2 p (q t) - _| * (c₀ * |t|)
            ≤ |finiteJSDistBase2 p (q t) - _| *
                |finiteJSDistBase2 p (q t) +
                  Real.arccos (simplexBhattacharyya p (q t)) / √(2 * Real.log 2)| :=
              mul_le_mul_of_nonneg_left (hdenom_ge.trans (le_abs_self _)) (abs_nonneg _)
          _ = |(finiteJSD p (q t) - (1 / 2) * Real.arccos (simplexBhattacharyya p (q t)) ^ 2) /
                Real.log 2| := by rw [← abs_mul, hdiff_sq]
          _ = |finiteJSD p (q t) - (1 / 2) * Real.arccos (simplexBhattacharyya p (q t)) ^ 2| /
                Real.log 2 := by rw [abs_div, abs_of_pos hlog2_pos]
          _ ≤ C * |t| ^ 4 / Real.log 2 := by
              rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow] at hCt
              exact div_le_div_of_nonneg_right hCt hlog2_pos.le
          _ = C / Real.log 2 * |t| ^ 4 := by ring
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
      rw [← mul_le_mul_iff_left₀ (mul_pos hc0_pos habs_t_pos)]
      refine hmul.trans_eq ?_; field_simp [hlog2_pos.ne', hc0_pos.ne']

/-- **Second-order agreement between base-2 JSD distance and rescaled Bhattacharyya angle**:
$d_{\mathrm{JS}, 2}(p, q(t)) - \frac{\arccos B(p, q(t))}{\sqrt{2 \log 2}} = O(t^2)$ as $t \to 0$. -/
theorem isBigO_finiteJSDistBase2_sub_arccos_sq {ι : Type*} [Fintype ι]
    {p : Convexity.StdSimplex ℝ ι} (hp : ∀ i : ι, 0 < p.weights i) {v : ι → ℝ}
    {q : ℝ → Convexity.StdSimplex ℝ ι}
    (hq : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : ι, (q t).weights i = p.weights i + t * v i) :
    (fun t : ℝ ↦ finiteJSDistBase2 p (q t) -
        Real.arccos (simplexBhattacharyya p (q t)) / √(2 * Real.log 2)) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ 2) := by
  have h32 : (fun t : ℝ ↦ t ^ 3) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) ht.le
  exact (isBigO_finiteJSDistBase2_sub_arccos_pow_three hp hq).trans h32

end FisherRaoExpansion

/-! ### 3. Finite-distance non-functionality witness on the open simplex `Fin 3` -/

section NonFunctionalityWitness

private def mkSimplex3 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1) :
    Convexity.StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![a, b, c]
  nonneg i := by fin_cases i <;> simpa using ‹_›
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    simpa [Fin.sum_univ_three, add_assoc] using hsum

/-- **Finite-distance non-functionality on the open simplex $\Delta_3^\circ$**:
there exist strictly positive distributions $p_1, q_1, p_2, q_2 \in \Delta_3^\circ$ with equal
Bhattacharyya coefficients $B(p_1, q_1) = B(p_2, q_2)$ (here both equal $8/9$) yet strictly
different base-2 Jensen–Shannon divergences and distances. -/
theorem exists_open_simplex_same_bhattacharyya_ne_finiteJSDBase2 :
    ∃ p₁ q₁ p₂ q₂ : Convexity.StdSimplex ℝ (Fin 3),
      (∀ i, 0 < p₁.weights i) ∧ (∀ i, 0 < q₁.weights i) ∧
      (∀ i, 0 < p₂.weights i) ∧ (∀ i, 0 < q₂.weights i) ∧
      simplexBhattacharyya p₁ q₁ = simplexBhattacharyya p₂ q₂ ∧
      finiteJSDBase2 p₁ q₁ ≠ finiteJSDBase2 p₂ q₂ ∧
      finiteJSDistBase2 p₁ q₁ ≠ finiteJSDistBase2 p₂ q₂ := by
  let p₁ := mkSimplex3 (1 / 9) (4 / 9) (4 / 9) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  let q₁ := mkSimplex3 (4 / 9) (1 / 9) (4 / 9) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  let p₂ := mkSimplex3 (1 / 81) (16 / 81) (64 / 81) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  let q₂ := mkSimplex3 (16 / 81) (1 / 81) (64 / 81) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hB₁ : simplexBhattacharyya p₁ q₁ = 8 / 9 := by
    rw [simplexBhattacharyya_def, Fin.sum_univ_three]
    dsimp [p₁, q₁, mkSimplex3]
    rw [show (1 / 9 : ℝ) * (4 / 9) = (2 / 9) ^ 2 by norm_num,
      show (4 / 9 : ℝ) * (1 / 9) = (2 / 9) ^ 2 by norm_num,
      show (4 / 9 : ℝ) * (4 / 9) = (4 / 9) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]; norm_num
  have hB₂ : simplexBhattacharyya p₂ q₂ = 8 / 9 := by
    rw [simplexBhattacharyya_def, Fin.sum_univ_three]
    dsimp [p₂, q₂, mkSimplex3]
    rw [show (1 / 81 : ℝ) * (16 / 81) = (4 / 81) ^ 2 by norm_num,
      show (16 / 81 : ℝ) * (1 / 81) = (4 / 81) ^ 2 by norm_num,
      show (64 / 81 : ℝ) * (64 / 81) = (64 / 81) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]; norm_num
  have hne_jsd : finiteJSD p₁ q₁ ≠ finiteJSD p₂ q₂ := by
    intro heq
    have h1 : 81 * finiteJSD p₁ q₁ = Real.log ((2 : ℝ) ^ 117 / (5 : ℝ) ^ 45) := by
      rw [finiteJSD_def, Fin.sum_univ_three]; dsimp [p₁, q₁, mkSimplex3]
      rw [finiteJSKernel_self, add_zero, finiteJSKernel_comm (4 / 9) (1 / 9),
        finiteJSKernel_of_add_pos (by norm_num)]
      have harg1 : 2 * (1 / 9 : ℝ) / (1 / 9 + 4 / 9) = 2 / 5 := by norm_num
      have harg2 : 2 * (4 / 9 : ℝ) / (1 / 9 + 4 / 9) = 8 / 5 := by norm_num
      rw [harg1, harg2, Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]
      push_cast; ring
    have h2 : 81 * finiteJSD p₂ q₂ = Real.log ((2 : ℝ) ^ 81 / (17 : ℝ) ^ 17) := by
      rw [finiteJSD_def, Fin.sum_univ_three]; dsimp [p₂, q₂, mkSimplex3]
      rw [finiteJSKernel_self, add_zero, finiteJSKernel_comm (16 / 81) (1 / 81),
        finiteJSKernel_of_add_pos (by norm_num)]
      have harg1 : 2 * (1 / 81 : ℝ) / (1 / 81 + 16 / 81) = 2 / 17 := by norm_num
      have harg2 : 2 * (16 / 81 : ℝ) / (1 / 81 + 16 / 81) = 32 / 17 := by norm_num
      rw [harg1, harg2, Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, Real.log_pow]
      push_cast; ring
    have hlog_eq : Real.log ((2 : ℝ) ^ 117 / (5 : ℝ) ^ 45) =
        Real.log ((2 : ℝ) ^ 81 / (17 : ℝ) ^ 17) := by rw [← h1, ← h2, heq]
    have hval_eq : (2 : ℝ) ^ 117 / (5 : ℝ) ^ 45 = (2 : ℝ) ^ 81 / (17 : ℝ) ^ 17 :=
      Real.log_injOn_pos (by norm_num) (by norm_num) hlog_eq
    have hreal : (5 : ℝ) ^ 45 = (2 : ℝ) ^ 36 * (17 : ℝ) ^ 17 := by
      have hcross : (2 : ℝ) ^ 117 * (17 : ℝ) ^ 17 = (2 : ℝ) ^ 81 * (5 : ℝ) ^ 45 := by
        rw [div_eq_div_iff (by positivity) (by positivity)] at hval_eq; exact hval_eq
      have hsplit : (2 : ℝ) ^ 117 = (2 : ℝ) ^ 81 * (2 : ℝ) ^ 36 := by norm_num
      rw [hsplit] at hcross
      exact (mul_left_cancel₀ (by positivity : (2 : ℝ) ^ 81 ≠ 0) (by linarith)).symm
    have hnat : (5 : ℕ) ^ 45 = 2 ^ 36 * 17 ^ 17 := by exact_mod_cast hreal
    have hmod := congr_arg (· % 2) hnat
    norm_num [Nat.pow_mod, Nat.mul_mod] at hmod
  have hne_b2 : finiteJSDBase2 p₁ q₁ ≠ finiteJSDBase2 p₂ q₂ := fun h ↦
    hne_jsd (by
      rw [finiteJSDBase2_def, finiteJSDBase2_def,
        div_left_inj₀ (Real.log_pos one_lt_two).ne'] at h; exact h)
  have hne_d2 : finiteJSDistBase2 p₁ q₁ ≠ finiteJSDistBase2 p₂ q₂ := fun h ↦
    hne_b2 (by rw [← sq_finiteJSDistBase2, ← sq_finiteJSDistBase2, h])
  refine ⟨p₁, q₁, p₂, q₂,
    fun i ↦ by fin_cases i <;> dsimp [p₁, mkSimplex3] <;> norm_num,
    fun i ↦ by fin_cases i <;> dsimp [q₁, mkSimplex3] <;> norm_num,
    fun i ↦ by fin_cases i <;> dsimp [p₂, mkSimplex3] <;> norm_num,
    fun i ↦ by fin_cases i <;> dsimp [q₂, mkSimplex3] <;> norm_num,
    hB₁.trans hB₂.symm, hne_b2, hne_d2⟩

end NonFunctionalityWitness

end InformationTheory
