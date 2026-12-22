module

public import PaperLib.Analysis.PositiveTypeOperator.Interpolation
public import Mathlib.LinearAlgebra.LinearPMap
public import TauCeti.Analysis.Semigroups.Generator.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import TauCeti.Analysis.Semigroups.Resolvent.Identity
import TauCeti.Analysis.SpecialFunctions.Integrals.RationalMellin

/-!
# Operator Logarithm of a Positive-Type Bounded Operator

This module constructs the **operator logarithm** $\log G$ (`ContinuousLinearMap.posTypeLog`) of a
positive-type bounded linear operator $G \in \mathcal{L}(E)$ on a real Banach space $E$ as a
partially defined linear operator (`LinearPMap`) via the right-derivative of the Balakrishnan
fractional powers at the origin,
$$(\log G) u = \lim_{p \downarrow 0} \frac{G^p u - u}{p},$$
without assuming that $G$ has dense range (Nollau 1969; Haase 2006, Chapter 3).

We identify $\log G$ with the infinitesimal generator of the restricted strongly continuous
semigroup $(G^p|_{\overline{\mathrm{ran}(G)}})_{p \ge 0}$
(`ContinuousLinearMap.posTypePowSemigroup`), derive the Laplace-integral resolvent
representation of $(\lambda I - \log G)^{-1}$ on $\overline{\mathrm{ran}(G)}$ for
$\lambda > \max(0, \log \|G\|)$ (Pazy 1983; Engel–Nagel 2000), and establish Nollau's
algebraic range inclusion $\mathrm{ran}(G^p) \subseteq D(\log G)$ ($p > 0$) together with the
explicit resolvent integral formula
$$(\log G) u = \int_0^\infty \frac{1}{1 + s} (G + s I)^{-1} (G - I) u\,\mathrm{d}s
  \qquad (u \in \mathrm{ran}(G^p)).$$

## Main declarations

* `ContinuousLinearMap.posTypeLogDomain`, `ContinuousLinearMap.mem_posTypeLogDomain_iff`,
  `ContinuousLinearMap.posTypeLog`, `ContinuousLinearMap.posTypeLog_domain`,
  `ContinuousLinearMap.tendsto_posTypeLog`, `ContinuousLinearMap.posTypeLog_eq_of_tendsto`:
  submodule domain $D(\log G)$ and partial linear operator $\log G : E \to_{\mathrm{p}} E$.
* `ContinuousLinearMap.posTypeLogDomain_subset_closure_range`,
  `ContinuousLinearMap.posTypeLog_apply_mem_closure_range`: inclusion
  $D(\log G) \subseteq \overline{\mathrm{ran}(G)}$ and invariance
  $(\log G)(D(\log G)) \subseteq \overline{\mathrm{ran}(G)}$.
* `ContinuousLinearMap.mem_posTypeLogDomain_iff_mem_semigroup_domain`,
  `ContinuousLinearMap.posTypeLog_eq_semigroup_generator`: exact agreement of $\log G$ with the
  infinitesimal generator of `posTypePowSemigroup`.
* `ContinuousLinearMap.integrableOn_exp_neg_smul_posTypePow`,
  `ContinuousLinearMap.exists_laplace_repr_of_mem_posTypeLogDomain`,
  `ContinuousLinearMap.laplace_mem_posTypeLogDomain_and_norm_le`: Bochner integrability of
  $q \mapsto e^{-\lambda q} G^q w$ and two-sided Laplace resolvent inversion for
  $\lambda I - \log G$ on $\overline{\mathrm{ran}(G)}$ with Hille–Yosida norm bound.
* `ContinuousLinearMap.integrableOn_nollauKernel_of_mem_range_posTypePow`,
  `ContinuousLinearMap.range_posTypePow_le_posTypeLogDomain`,
  `ContinuousLinearMap.posTypeLog_eq_nollau_integral`: Nollau's range inclusion
  $\mathrm{ran}(G^p) \subseteq D(\log G)$ and improper resolvent integral formula for $p > 0$.

## References

* V. Nollau, *Über den Logarithmus beschränkter Operatoren in Banachschen Räumen*,
  Acta Sci. Math. (Szeged) **30** (1969), 161–174.
* M. Haase, *The Functional Calculus for Sectorial Operators*, Operator Theory: Advances and
  Applications, vol. 169, Birkhäuser, 2006, Section 3.5.
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer, 1983.
* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Graduate Texts in Mathematics, vol. 194, Springer, 2000.
* Bernd Hofmann, Chantal Klinkhammer, Robert Plato, *New results for variational regularization
  with oversmoothing penalty term in Banach spaces*, arXiv:2305.00232 (2023) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### 1. Operator logarithm domain and `LinearPMap` -/

section LogarithmDef

private theorem tendsto_posTypeLogQuot_add {G : E →L[ℝ] E} {u₁ u₂ v₁ v₂ : E}
    (hv₁ : Tendsto (fun p : ℝ ↦ p⁻¹ • (G.posTypePow p u₁ - u₁)) (𝓝[>] 0) (𝓝 v₁))
    (hv₂ : Tendsto (fun p : ℝ ↦ p⁻¹ • (G.posTypePow p u₂ - u₂)) (𝓝[>] 0) (𝓝 v₂)) :
    Tendsto (fun p : ℝ ↦ p⁻¹ • (G.posTypePow p (u₁ + u₂) - (u₁ + u₂)))
      (𝓝[>] 0) (𝓝 (v₁ + v₂)) := by
  refine (hv₁.add hv₂).congr fun p ↦ ?_
  rw [map_add, add_sub_add_comm, smul_add]

private theorem tendsto_posTypeLogQuot_smul {G : E →L[ℝ] E} (c : ℝ) {u v : E}
    (hv : Tendsto (fun p : ℝ ↦ p⁻¹ • (G.posTypePow p u - u)) (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun p : ℝ ↦ p⁻¹ • (G.posTypePow p (c • u) - c • u))
      (𝓝[>] 0) (𝓝 (c • v)) := by
  refine (hv.const_smul c).congr fun p ↦ ?_
  rw [map_smul, ← smul_sub, smul_comm]

/-- The domain $D(\log G)$ of the operator logarithm of $G \in \mathcal{L}(E)$, consisting of all
vectors $u \in E$ for which the right-hand difference quotient $p^{-1}(G^p u - u)$ converges in $E$
as $p \downarrow 0$. -/
def posTypeLogDomain (G : E →L[ℝ] E) : Submodule ℝ E where
  carrier := {u : E | ∃ v : E,
    Tendsto (fun p : ℝ ↦ p⁻¹ • (G.posTypePow p u - u)) (𝓝[>] 0) (𝓝 v)}
  zero_mem' := by
    refine ⟨0, ?_⟩
    have h0 : (fun p : ℝ ↦ p⁻¹ • (G.posTypePow p (0 : E) - 0)) = fun _ ↦ (0 : E) := by
      ext p; simp
    rw [h0]
    exact tendsto_const_nhds
  add_mem' := by
    rintro u₁ u₂ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩
    exact ⟨v₁ + v₂, tendsto_posTypeLogQuot_add hv₁ hv₂⟩
  smul_mem' := by
    rintro c u ⟨v, hv⟩
    exact ⟨c • v, tendsto_posTypeLogQuot_smul c hv⟩

/-- Membership in `G.posTypeLogDomain` holds if and only if `p⁻¹ • (G.posTypePow p u - u)` converges
in `E` as `p → 0⁺`. -/
@[simp, grind =]
theorem mem_posTypeLogDomain_iff {G : E →L[ℝ] E} {u : E} :
    u ∈ G.posTypeLogDomain ↔
      ∃ v : E, Tendsto (fun p : ℝ ↦ p⁻¹ • (G.posTypePow p u - u)) (𝓝[>] 0) (𝓝 v) :=
  Iff.rfl

/-- The operator logarithm $\log G$ as a partially defined linear map `E →ₗ.[ℝ] E` with domain
`G.posTypeLogDomain`, sending $u \in D(\log G)$ to $\lim_{p \downarrow 0} p^{-1}(G^p u - u)$. -/
@[expose]
def posTypeLog (G : E →L[ℝ] E) : E →ₗ.[ℝ] E where
  domain := G.posTypeLogDomain
  toFun :=
    { toFun := fun u ↦ Classical.choose (mem_posTypeLogDomain_iff.mp u.property)
      map_add' := fun u₁ u₂ ↦ by
        have h := tendsto_posTypeLogQuot_add
          (Classical.choose_spec (mem_posTypeLogDomain_iff.mp u₁.property))
          (Classical.choose_spec (mem_posTypeLogDomain_iff.mp u₂.property))
        rw [← Submodule.coe_add] at h
        exact tendsto_nhds_unique
          (Classical.choose_spec (mem_posTypeLogDomain_iff.mp (u₁ + u₂).property)) h
      map_smul' := fun c u ↦ by
        have h := tendsto_posTypeLogQuot_smul c
          (Classical.choose_spec (mem_posTypeLogDomain_iff.mp u.property))
        rw [← Submodule.coe_smul] at h
        exact tendsto_nhds_unique
          (Classical.choose_spec (mem_posTypeLogDomain_iff.mp (c • u).property)) h }

/-- The domain of `G.posTypeLog` is `G.posTypeLogDomain`. -/
@[simp, grind =]
theorem posTypeLog_domain (G : E →L[ℝ] E) : G.posTypeLog.domain = G.posTypeLogDomain :=
  rfl

/-- Defining right-derivative limit for `G.posTypeLog`: for `hu : u ∈ G.posTypeLogDomain`,
`p⁻¹ • (G.posTypePow p u - u)` tends to `G.posTypeLog ⟨u, hu⟩` as `p → 0⁺`. -/
theorem tendsto_posTypeLog {G : E →L[ℝ] E} {u : E} (hu : u ∈ G.posTypeLogDomain) :
    Tendsto (fun p : ℝ ↦ p⁻¹ • (G.posTypePow p u - u)) (𝓝[>] 0)
      (𝓝 (G.posTypeLog ⟨u, hu⟩)) :=
  Classical.choose_spec (mem_posTypeLogDomain_iff.mp hu)

/-- Uniqueness of the right-derivative limit: if `p⁻¹ • (G.posTypePow p u - u) → v` as `p → 0⁺`,
then `G.posTypeLog ⟨u, hu⟩ = v`. -/
theorem posTypeLog_eq_of_tendsto {G : E →L[ℝ] E} {u v : E} (hu : u ∈ G.posTypeLogDomain)
    (hv : Tendsto (fun p : ℝ ↦ p⁻¹ • (G.posTypePow p u - u)) (𝓝[>] 0) (𝓝 v)) :
    G.posTypeLog ⟨u, hu⟩ = v :=
  tendsto_nhds_unique (tendsto_posTypeLog hu) hv

/-- Every vector in `G.posTypeLogDomain` belongs to `closure (range G)`. -/
theorem posTypeLogDomain_subset_closure_range [CompleteSpace E] {G : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) :
    (G.posTypeLogDomain : Set E) ⊆ closure (G.range : Set E) := by
  intro u hu
  obtain ⟨v, hv⟩ := mem_posTypeLogDomain_iff.mp hu
  have hp0 : Tendsto (fun p : ℝ ↦ p) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsub : Tendsto (fun p : ℝ ↦ G.posTypePow p u - u) (𝓝[>] 0) (𝓝 0) := by
    have hsmul : Tendsto (fun p : ℝ ↦ p • (p⁻¹ • (G.posTypePow p u - u)))
        (𝓝[>] 0) (𝓝 ((0 : ℝ) • v)) := hp0.smul hv
    rw [zero_smul] at hsmul
    refine hsmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
    rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  have hpow : Tendsto (fun p : ℝ ↦ G.posTypePow p u) (𝓝[>] 0) (𝓝 u) := by
    simpa using hsub.add (tendsto_const_nhds (x := u))
  exact (tendsto_posTypePow_zero_iff_mem_closure_range hG u).mp hpow

/-- Values of `G.posTypeLog` remain inside the closed invariant subspace `closure (range G)`. -/
theorem posTypeLog_apply_mem_closure_range [CompleteSpace E] {G : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) (u : G.posTypeLogDomain) :
    G.posTypeLog u ∈ closure (G.range : Set E) := by
  have hu_cl : (u : E) ∈ G.range.topologicalClosure :=
    posTypeLogDomain_subset_closure_range hG u.property
  refine isClosed_closure.mem_of_tendsto (tendsto_posTypeLog u.property) ?_
  filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
  have hp_cl : G.posTypePow p (u : E) ∈ G.range.topologicalClosure :=
    posTypePow_apply_mem_closure_range hG hp (u : E)
  exact G.range.topologicalClosure.smul_mem p⁻¹
    (G.range.topologicalClosure.sub_mem hp_cl hu_cl)

end LogarithmDef

/-! ### 2. Semigroup generator bridge and Laplace resolvent representation -/

section SemigroupAndLaplace

private theorem tendsto_semigroupQuot_iff [CompleteSpace E] {G : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) (x : ↥G.range.topologicalClosure)
    (y : ↥G.range.topologicalClosure) :
    Tendsto (fun t : ℝ ↦ (1 / t) • ((G.posTypePowSemigroup hG).realOperator t x - x))
        (𝓝[>] 0) (𝓝 y) ↔
      Tendsto (fun p : ℝ ↦ p⁻¹ • (G.posTypePow p (x : E) - (x : E)))
        (𝓝[>] 0) (𝓝 (y : E)) := by
  rw [tendsto_subtype_rng]
  refine tendsto_congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
  rw [Submodule.coe_smul, Submodule.coe_sub, one_div,
    TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
    posTypePowSemigroup_apply, Real.coe_toNNReal p hp.le]

/-- For `u ∈ closure (range G)`, `u` belongs to `G.posTypeLogDomain` if and only if `⟨u, hu⟩`
belongs to the generator domain of the restricted `C₀`-semigroup `G.posTypePowSemigroup hG`. -/
theorem mem_posTypeLogDomain_iff_mem_semigroup_domain [CompleteSpace E] {G : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) {u : E} (hu : u ∈ closure (G.range : Set E)) :
    u ∈ G.posTypeLogDomain ↔
      (⟨u, hu⟩ : ↥G.range.topologicalClosure) ∈ (G.posTypePowSemigroup hG).domain := by
  let S := G.posTypePowSemigroup hG
  let x : ↥G.range.topologicalClosure := ⟨u, hu⟩
  rw [S.mem_domain_iff_tendsto x]
  refine ⟨fun hu_dom ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · refine ⟨⟨G.posTypeLog ⟨u, hu_dom⟩, posTypeLog_apply_mem_closure_range hG ⟨u, hu_dom⟩⟩, ?_⟩
    exact (tendsto_semigroupQuot_iff hG x _).mpr (tendsto_posTypeLog hu_dom)
  · exact mem_posTypeLogDomain_iff.mpr ⟨(y : E), (tendsto_semigroupQuot_iff hG x y).mp hy⟩

/-- The operator logarithm `G.posTypeLog` agrees with the infinitesimal generator of the
restricted `C₀`-semigroup `G.posTypePowSemigroup hG` on `closure (range G)`. -/
theorem posTypeLog_eq_semigroup_generator [CompleteSpace E] {G : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) {u : E} (hu : u ∈ G.posTypeLogDomain)
    {x : (G.posTypePowSemigroup hG).generator.domain}
    (hx : ((x : ↥G.range.topologicalClosure) : E) = u) :
    G.posTypeLog ⟨u, hu⟩ = ((G.posTypePowSemigroup hG).generator x : E) := by
  let S := G.posTypePowSemigroup hG
  let x₀ : S.domain := ⟨(x : ↥G.range.topologicalClosure), by
    rw [← S.generator_domain]; exact x.property⟩
  have hlim := (tendsto_semigroupQuot_iff hG x₀ _).mp (S.generator_tendsto x₀)
  have hx_eq : (⟨(x₀ : ↥G.range.topologicalClosure), by
      rw [S.generator_domain]; exact x₀.property⟩ : S.generator.domain) = x :=
    Subtype.ext rfl
  rw [hx_eq] at hlim
  have hlim' : Tendsto (fun p : ℝ ↦ p⁻¹ • (G.posTypePow p u - u))
      (𝓝[>] 0) (𝓝 ((S.generator x) : E)) := by
    simpa only [x₀, hx] using hlim
  exact posTypeLog_eq_of_tendsto hu hlim'

private theorem continuousOn_posTypePow_apply [CompleteSpace E] {G : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) (w : E) :
    ContinuousOn (fun q : ℝ ↦ G.posTypePow q w) (Ioi 0) := by
  intro q (hq : 0 < q)
  apply ContinuousAt.continuousWithinAt
  set q₀ : ℝ := q / 2
  have hq₀ : 0 < q₀ := half_pos hq
  have hq₀_lt : q₀ < q := half_lt_self hq
  let S := G.posTypePowSemigroup hG
  let x₀ : ↥G.range.topologicalClosure :=
    ⟨G.posTypePow q₀ w, posTypePow_apply_mem_closure_range hG hq₀ w⟩
  have hcont : ContinuousAt (fun p : ℝ ↦ ((S.realOperator (p - q₀) x₀) : E)) q :=
    (continuous_subtypeVal.comp
      ((S.continuous_realOperator_apply x₀).comp (continuous_id.sub continuous_const))).continuousAt
  refine hcont.congr ?_
  filter_upwards [Ici_mem_nhds hq₀_lt] with p (hp : q₀ ≤ p)
  have hpsub : 0 ≤ p - q₀ := sub_nonneg.mpr hp
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
    posTypePowSemigroup_apply, Real.coe_toNNReal (p - q₀) hpsub, ← comp_apply,
    posTypePow_comp_posTypePow hG hpsub hq₀.le, sub_add_cancel]

/-- For every `w ∈ E` and `lambda > max 0 (Real.log ‖G‖)`, the Laplace integrand
`q ↦ Real.exp (-(lambda * q)) • G.posTypePow q w` is Bochner integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_smul_posTypePow [CompleteSpace E] {G : E →L[ℝ] E} {κ lambda : ℝ}
    (hG : G.IsPositiveType κ) (hlambda : max 0 (Real.log ‖G‖) < lambda) (w : E) :
    IntegrableOn (fun q : ℝ ↦ Real.exp (-(lambda * q)) • G.posTypePow q w) (Ioi 0) := by
  set ω : ℝ := max 0 (Real.log ‖G‖)
  have hpos : 0 < lambda - ω := sub_pos.mpr hlambda
  have hmaj : IntegrableOn (fun q : ℝ ↦ 2 * (κ + 1) * ‖w‖ * Real.exp (-(lambda - ω) * q))
      (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hpos).const_mul (2 * (κ + 1) * ‖w‖)
  have hmeas : AEStronglyMeasurable (fun q : ℝ ↦ Real.exp (-(lambda * q)) • G.posTypePow q w)
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (by fun_prop : Continuous fun q : ℝ ↦ Real.exp (-(lambda * q))).continuousOn.smul
      (continuousOn_posTypePow_apply hG w)
  refine hmaj.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with q (hq : 0 < q)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-(lambda * q)) * ‖G.posTypePow q w‖
      ≤ Real.exp (-(lambda * q)) * (‖G.posTypePow q‖ * ‖w‖) := by
        gcongr; exact le_opNorm _ _
    _ ≤ Real.exp (-(lambda * q)) * ((2 * (κ + 1) * Real.exp (ω * q)) * ‖w‖) := by
        gcongr; exact norm_posTypePow_le_exp hG hq.le
    _ = 2 * (κ + 1) * ‖w‖ * (Real.exp (-(lambda * q)) * Real.exp (ω * q)) := by ring
    _ = 2 * (κ + 1) * ‖w‖ * Real.exp (-(lambda - ω) * q) := by
        rw [← Real.exp_add]; congr 2; ring

private theorem coe_resolvent_posTypePowSemigroup [CompleteSpace E] {G : E →L[ℝ] E}
    {κ lambda : ℝ} (hG : G.IsPositiveType κ) (hlambda : max 0 (Real.log ‖G‖) < lambda)
    (y : ↥G.range.topologicalClosure) :
    (((G.posTypePowSemigroup hG).resolvent (posTypePowSemigroup_hasGrowthBound hG)
        lambda hlambda y) : E) =
      ∫ q in Ioi (0 : ℝ), Real.exp (-(lambda * q)) • G.posTypePow q (y : E) := by
  let S := G.posTypePowSemigroup hG
  let hb := posTypePowSemigroup_hasGrowthBound hG
  let ι := G.range.topologicalClosure.subtypeL
  change ι (S.resolvent hb lambda hlambda y) = _
  rw [S.resolvent_apply,
    ← ι.integral_comp_comm (S.integrableOn_resolvent_integrand hb lambda hlambda y)]
  refine setIntegral_congr_fun measurableSet_Ioi fun q (hq : 0 < q) ↦ ?_
  change (((Real.exp (-(lambda * q)) • S.realOperator q y) : ↥G.range.topologicalClosure) : E) = _
  rw [Submodule.coe_smul, TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
    posTypePowSemigroup_apply, Real.coe_toNNReal q hq.le]

/-- Left-inverse Laplace resolvent representation: for every `u ∈ D(log G)` and
`lambda > max 0 (Real.log ‖G‖)`, setting `w = lambda • u - (log G) u` gives
`w ∈ closure (range G)` and recovers `u = ∫₀^∞ e^{-lambda q} G^q w dq`. -/
theorem exists_laplace_repr_of_mem_posTypeLogDomain [CompleteSpace E] {G : E →L[ℝ] E}
    {κ lambda : ℝ} (hG : G.IsPositiveType κ) (hlambda : max 0 (Real.log ‖G‖) < lambda)
    {u : E} (hu : u ∈ G.posTypeLogDomain) :
    ∃ w ∈ closure (G.range : Set E),
      w = lambda • u - G.posTypeLog ⟨u, hu⟩ ∧
      u = ∫ q in Ioi (0 : ℝ), Real.exp (-(lambda * q)) • G.posTypePow q w := by
  let S := G.posTypePowSemigroup hG
  let hb := posTypePowSemigroup_hasGrowthBound hG
  have hu_cl : u ∈ closure (G.range : Set E) := posTypeLogDomain_subset_closure_range hG hu
  let x : S.domain :=
    ⟨⟨u, hu_cl⟩, (mem_posTypeLogDomain_iff_mem_semigroup_domain hG hu_cl).mp hu⟩
  let xg : S.generator.domain := ⟨(x : ↥G.range.topologicalClosure), by
    rw [S.generator_domain]; exact x.property⟩
  let y : ↥G.range.topologicalClosure := lambda • (x : ↥G.range.topologicalClosure) - S.generator xg
  refine ⟨(y : E), y.property, ?_, ?_⟩
  · have hgen : G.posTypeLog ⟨u, hu⟩ = (S.generator xg : E) :=
      posTypeLog_eq_semigroup_generator hG hu rfl
    change lambda • u - (S.generator xg : E) = lambda • u - G.posTypeLog ⟨u, hu⟩
    rw [hgen]
  · have hleft : S.resolvent hb lambda hlambda y = (x : ↥G.range.topologicalClosure) :=
      S.resolventLeftInv hb lambda hlambda x
    have hcoe : ((S.resolvent hb lambda hlambda y) : E) = u :=
      congrArg Subtype.val hleft
    rw [← hcoe, coe_resolvent_posTypePowSemigroup hG hlambda y]

/-- Right-inverse Laplace resolvent representation and Hille–Yosida norm estimate: for any
`w ∈ closure (range G)` and `lambda > max 0 (Real.log ‖G‖)`, the Laplace Bochner integral
`u = ∫₀^∞ e^{-lambda q} G^q w dq` belongs to `D(log G)`, satisfies `lambda • u - (log G) u = w`,
and obeys `‖u‖ ≤ (2 * (κ + 1) / (lambda - max 0 (Real.log ‖G‖))) * ‖w‖`. -/
theorem laplace_mem_posTypeLogDomain_and_norm_le [CompleteSpace E] {G : E →L[ℝ] E}
    {κ lambda : ℝ} (hG : G.IsPositiveType κ) (hlambda : max 0 (Real.log ‖G‖) < lambda)
    {w : E} (hw : w ∈ closure (G.range : Set E)) :
    let u := ∫ q in Ioi (0 : ℝ), Real.exp (-(lambda * q)) • G.posTypePow q w
    ∃ hu : u ∈ G.posTypeLogDomain,
      lambda • u - G.posTypeLog ⟨u, hu⟩ = w ∧
      ‖u‖ ≤ (2 * (κ + 1) / (lambda - max 0 (Real.log ‖G‖))) * ‖w‖ := by
  intro u
  let S := G.posTypePowSemigroup hG
  let hb := posTypePowSemigroup_hasGrowthBound hG
  let y : ↥G.range.topologicalClosure := ⟨w, hw⟩
  let z : ↥G.range.topologicalClosure := S.resolvent hb lambda hlambda y
  have hz_eq : (z : E) = u := coe_resolvent_posTypePowSemigroup hG hlambda y
  have hz_dom : z ∈ S.domain := S.resolvent_mem_domain hb lambda hlambda y
  have hu_dom : u ∈ G.posTypeLogDomain := by
    rw [← hz_eq]
    exact (mem_posTypeLogDomain_iff_mem_semigroup_domain hG z.property).mpr hz_dom
  refine ⟨hu_dom, ?_, ?_⟩
  · let zg : S.generator.domain := ⟨z, by rw [S.generator_domain]; exact hz_dom⟩
    have hright : lambda • z - S.generator zg = y :=
      S.resolventRightInv hb lambda hlambda y
    have hcoe : lambda • (z : E) - (S.generator zg : E) = w :=
      congrArg Subtype.val hright
    have hgen : G.posTypeLog ⟨u, hu_dom⟩ = (S.generator zg : E) :=
      posTypeLog_eq_semigroup_generator hG hu_dom hz_eq
    rw [hz_eq, ← hgen] at hcoe
    exact hcoe
  · calc ‖u‖
        = ‖(z : E)‖ := by rw [hz_eq]
      _ = ‖S.resolvent hb lambda hlambda y‖ := rfl
      _ ≤ ‖S.resolvent hb lambda hlambda‖ * ‖y‖ := le_opNorm _ _
      _ ≤ (2 * (κ + 1) / (lambda - max 0 (Real.log ‖G‖))) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (S.resolvent_norm_le hb lambda hlambda) (norm_nonneg w)

end SemigroupAndLaplace

/-! ### 3. Nollau's range inclusion and resolvent integral representation -/

section NollauIntegral

private theorem posResolvent_apply_self_sub_inv_smul {G : E →L[ℝ] E} {κ s : ℝ}
    (hG : G.IsPositiveType κ) (hs : 0 < s) (u : E) :
    G.posResolvent s (G u) - (1 + s)⁻¹ • u =
      (s * (1 + s)⁻¹) • G.posResolvent s ((G - ContinuousLinearMap.id ℝ E) u) := by
  have h1s : (1 + s : ℝ) ≠ 0 := by linarith
  have hleft : (G.posResolvent s).comp ((1 + s) • G - (G + s • ContinuousLinearMap.id ℝ E)) =
      (1 + s) • ((G.posResolvent s).comp G) - ContinuousLinearMap.id ℝ E := by
    rw [comp_sub, comp_smul, posResolvent_comp_add_smul_id hG hs]
  have hmid : (1 + s) • G - (G + s • ContinuousLinearMap.id ℝ E) =
      s • (G - ContinuousLinearMap.id ℝ E) := by
    ext x; simp only [sub_apply, smul_apply, add_apply, id_apply]
    rw [add_smul, one_smul, smul_sub]; abel
  rw [hmid, comp_smul] at hleft
  have hsc := congrArg (fun T : E →L[ℝ] E ↦ ((1 + s)⁻¹ • T) u) hleft
  simp only [smul_apply, sub_apply, comp_apply, id_apply] at hsc
  rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ h1s, one_smul, mul_comm (1 + s)⁻¹ s] at hsc
  exact hsc.symm

private theorem posTypePow_sub_self_eq_integral [CompleteSpace E] {G : E →L[ℝ] E} {κ h : ℝ}
    (hG : G.IsPositiveType κ) (hh0 : 0 < h) (hh1 : h < 1) (u : E) :
    G.posTypePow h u - u =
      (Real.sin (Real.pi * h) / Real.pi) •
        ∫ s in Ioi (0 : ℝ),
          (s ^ h * (1 + s)⁻¹) • G.posResolvent s ((G - ContinuousLinearMap.id ℝ E) u) := by
  have hsin_pos : 0 < Real.sin (Real.pi * h) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hh0) (by nlinarith [Real.pi_pos])
  have hbeta : (Real.sin (Real.pi * h) / Real.pi) *
      ∫ s in Ioi (0 : ℝ), s ^ (h - 1) / (s + 1) = 1 := by
    rw [TauCeti.integral_rpow_div_add h 1 hh0 hh1 zero_lt_one, Real.one_rpow, one_mul]
    field_simp [Real.pi_ne_zero, hsin_pos.ne']
  have hint_bal : IntegrableOn (fun s : ℝ ↦ s ^ (h - 1) • G.posResolvent s (G u)) (Ioi 0) := by
    have hcomp : IntegrableOn
        (fun s : ℝ ↦ (ContinuousLinearMap.apply ℝ E u)
          (s ^ (h - 1) • ((G.posResolvent s).comp G))) (Ioi 0) :=
      (ContinuousLinearMap.apply ℝ E u).integrable_comp (integrableOn_balakrishnanPosPow hG hh0 hh1)
    exact hcomp.congr_fun (fun _ _ ↦ rfl) measurableSet_Ioi
  have hint_beta : IntegrableOn (fun s : ℝ ↦ (s ^ (h - 1) * (1 + s)⁻¹) • u) (Ioi 0) := by
    have hsmul : IntegrableOn (fun s : ℝ ↦ (s ^ (h - 1) / (s + 1)) • u) (Ioi 0) :=
      (TauCeti.integrableOn_rpow_div_add h 1 hh0 hh1 zero_lt_one).smul_const u
    refine hsmul.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    dsimp only; rw [div_eq_mul_inv, add_comm]
  have hu_eq : u = (Real.sin (Real.pi * h) / Real.pi) •
      ∫ s in Ioi (0 : ℝ), (s ^ (h - 1) * (1 + s)⁻¹) • u := by
    have hcongr : ∫ s in Ioi (0 : ℝ), (s ^ (h - 1) * (1 + s)⁻¹) • u =
        (∫ s in Ioi (0 : ℝ), s ^ (h - 1) / (s + 1)) • u := by
      rw [← integral_smul_const (f := fun s : ℝ ↦ s ^ (h - 1) / (s + 1)) (c := u)]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [div_eq_mul_inv, add_comm]
    rw [hcongr, smul_smul, hbeta, one_smul]
  have hbal : G.posTypePow h u = (Real.sin (Real.pi * h) / Real.pi) •
      ∫ s in Ioi (0 : ℝ), s ^ (h - 1) • G.posResolvent s (G u) := by
    rw [posTypePow_eq_balakrishnanPosPow G hh0 hh1, balakrishnanPosPow_apply hG hh0 hh1 u]
  have hpt : ∀ s ∈ Ioi (0 : ℝ),
      s ^ (h - 1) • G.posResolvent s (G u) - (s ^ (h - 1) * (1 + s)⁻¹) • u =
        (s ^ h * (1 + s)⁻¹) • G.posResolvent s ((G - ContinuousLinearMap.id ℝ E) u) := by
    intro s (hs : 0 < s)
    rw [mul_smul, ← smul_sub, posResolvent_apply_self_sub_inv_smul hG hs u, smul_smul]
    have hs1 : s ^ (h - 1) * s = s ^ h := by
      rw [Real.rpow_sub_one hs.ne', div_mul_cancel₀ _ hs.ne']
    have hpow : s ^ (h - 1) * (s * (1 + s)⁻¹) = s ^ h * (1 + s)⁻¹ := by
      linear_combination (1 + s)⁻¹ * hs1
    rw [hpow]
  rw [hbal]
  conv_lhs => rhs; rw [hu_eq]
  rw [← smul_sub, ← integral_sub hint_bal hint_beta]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi hpt

private theorem aestronglyMeasurable_nollau_integrand {G : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) (h : ℝ) (u : E) :
    AEStronglyMeasurable
      (fun s : ℝ ↦ (s ^ h * (1 + s)⁻¹) • G.posResolvent s ((G - ContinuousLinearMap.id ℝ E) u))
      (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  have hpow : ContinuousOn (fun s : ℝ ↦ s ^ h) (Ioi 0) :=
    fun s (hs : 0 < s) ↦ (Real.continuousAt_rpow_const s h (Or.inl hs.ne')).continuousWithinAt
  have hinv : ContinuousOn (fun s : ℝ ↦ (1 + s)⁻¹) (Ioi 0) :=
    ContinuousOn.inv₀ (continuous_const.add continuous_id).continuousOn
      fun s (hs : 0 < s) ↦ by linarith
  let ev := ContinuousLinearMap.apply ℝ E ((G - ContinuousLinearMap.id ℝ E) u)
  exact (hpow.mul hinv).smul (ev.continuous.comp_continuousOn (continuousOn_posResolvent hG))

private theorem nollau_majorant_bound [CompleteSpace E] {G : E →L[ℝ] E} {κ r : ℝ}
    (hG : G.IsPositiveType κ) (hr0 : 0 < r) (hr1 : r < 1) {u v : E}
    (huv : G.posTypePow r v = u) :
    ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioi 0) ∧
      ∀ h ∈ Icc (0 : ℝ) (1 / 2), ∀ s ∈ Ioi (0 : ℝ),
        ‖(s ^ h * (1 + s)⁻¹) • G.posResolvent s ((G - ContinuousLinearMap.id ℝ E) u)‖ ≤
          bound s := by
  have hκ : 0 < κ := hG.pos
  set c₁ : ℝ := 2 * (κ + 1) ^ 2 * ‖(G - ContinuousLinearMap.id ℝ E) v‖
  set c₂ : ℝ := κ * ‖(G - ContinuousLinearMap.id ℝ E) u‖
  let g₁ : ℝ → ℝ := (Ioc 0 1).indicator (fun s ↦ c₁ * s ^ (r - 1))
  let g₂ : ℝ → ℝ := (Ioi 1).indicator (fun s ↦ c₂ * s ^ (-3 / 2 : ℝ))
  refine ⟨fun s ↦ g₁ s + g₂ s, ?_, ?_⟩
  · have hg₁ : IntegrableOn g₁ (Ioi 0) := by
      rw [integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet,
        inter_eq_left.mpr Ioc_subset_Ioi_self]
      have hint_iv : IntervalIntegrable (fun s : ℝ ↦ s ^ (r - 1)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_iv).const_mul c₁
    have hg₂ : IntegrableOn g₂ (Ioi 0) := by
      rw [integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
        inter_eq_left.mpr (Ioi_subset_Ioi zero_le_one)]
      exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) zero_lt_one).const_mul
        c₂
    exact hg₁.add hg₂
  · intro h ⟨hh0, hh_half⟩ s (hs0 : 0 < s)
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs0.le _) (by positivity))]
    rcases le_or_gt s 1 with hs1 | hs1
    · have hs_ioc : s ∈ Ioc (0 : ℝ) 1 := ⟨hs0, hs1⟩
      have hs_not_ioi : s ∉ Ioi (1 : ℝ) := not_lt.mpr hs1
      simp only [g₁, g₂, indicator_of_mem hs_ioc, indicator_of_notMem hs_not_ioi, add_zero]
      have hsh : s ^ h ≤ 1 := Real.rpow_le_one hs0.le hs1 hh0
      have h1s : (1 + s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have hcomm : (G - ContinuousLinearMap.id ℝ E).comp G =
          G.comp (G - ContinuousLinearMap.id ℝ E) := by ext x; simp
      have hGu : (G - ContinuousLinearMap.id ℝ E) u =
          G.posTypePow r ((G - ContinuousLinearMap.id ℝ E) v) := by
        rw [← huv, ← comp_apply, posTypePow_comm_of_comm hG hcomm r, comp_apply]
      have hres_le : ‖G.posResolvent s ((G - ContinuousLinearMap.id ℝ E) u)‖ ≤
          c₁ * s ^ (r - 1) := by
        rw [hGu, ← comp_apply]
        calc ‖((G.posResolvent s).comp (G.posTypePow r)) ((G - ContinuousLinearMap.id ℝ E) v)‖
            ≤ ‖(G.posResolvent s).comp (G.posTypePow r)‖ *
                ‖(G - ContinuousLinearMap.id ℝ E) v‖ := le_opNorm _ _
          _ ≤ (2 * (κ + 1) ^ 2 * s ^ (r - 1)) * ‖(G - ContinuousLinearMap.id ℝ E) v‖ :=
                mul_le_mul_of_nonneg_right (norm_posResolvent_comp_posTypePow_le hG hr0 hr1 hs0)
                  (norm_nonneg _)
          _ = c₁ * s ^ (r - 1) := by dsimp only [c₁]; ring
      calc s ^ h * (1 + s)⁻¹ * ‖G.posResolvent s ((G - ContinuousLinearMap.id ℝ E) u)‖
          ≤ 1 * 1 * (c₁ * s ^ (r - 1)) := by gcongr
        _ = c₁ * s ^ (r - 1) := by ring
    · have hs_not_ioc : s ∉ Ioc (0 : ℝ) 1 := fun hmem ↦ (not_le_of_gt hs1) hmem.2
      have hs_ioi : s ∈ Ioi (1 : ℝ) := hs1
      simp only [g₁, g₂, indicator_of_notMem hs_not_ioc, indicator_of_mem hs_ioi, zero_add]
      have hsh : s ^ h ≤ s ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le hh_half
      have h1s : (1 + s)⁻¹ ≤ s⁻¹ := inv_anti₀ hs0 (by linarith)
      have hres_le : ‖G.posResolvent s ((G - ContinuousLinearMap.id ℝ E) u)‖ ≤
          (κ / s) * ‖(G - ContinuousLinearMap.id ℝ E) u‖ :=
        (le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_posResolvent_le hG hs0) (norm_nonneg _))
      have hrpow : s ^ (1 / 2 : ℝ) * s⁻¹ * s⁻¹ = s ^ (-3 / 2 : ℝ) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hs0, ← Real.rpow_add hs0]; ring_nf
      calc s ^ h * (1 + s)⁻¹ * ‖G.posResolvent s ((G - ContinuousLinearMap.id ℝ E) u)‖
          ≤ s ^ (1 / 2 : ℝ) * s⁻¹ * ((κ / s) * ‖(G - ContinuousLinearMap.id ℝ E) u‖) := by gcongr
        _ = c₂ * (s ^ (1 / 2 : ℝ) * s⁻¹ * s⁻¹) := by dsimp only [c₂]; rw [div_eq_mul_inv]; ring
        _ = c₂ * s ^ (-3 / 2 : ℝ) := by rw [hrpow]

/-- For every `p > 0` and `u ∈ range (G.posTypePow p)`, Nollau's resolvent kernel
`s ↦ (1 + s)⁻¹ • G.posResolvent s ((G - id) u)` is Bochner integrable on `(0, ∞)`. -/
theorem integrableOn_nollauKernel_of_mem_range_posTypePow [CompleteSpace E] {G : E →L[ℝ] E}
    {κ p : ℝ} (hG : G.IsPositiveType κ) (hp : 0 < p) {u : E}
    (hu : u ∈ LinearMap.range (G.posTypePow p : E →ₗ[ℝ] E)) :
    IntegrableOn
      (fun s : ℝ ↦ (1 + s)⁻¹ • G.posResolvent s ((G - ContinuousLinearMap.id ℝ E) u))
      (Ioi 0) := by
  set r : ℝ := min p (1 / 2)
  have hr0 : 0 < r := lt_min hp (by positivity)
  have hr1 : r < 1 := (min_le_right p (1 / 2)).trans_lt (by norm_num)
  obtain ⟨v, hv⟩ := range_posTypePow_le_range_posTypePow hG hr0 (min_le_left p (1 / 2)) hu
  obtain ⟨bound, hbound_int, hbound_le⟩ := nollau_majorant_bound hG hr0 hr1 hv
  have hmeas0 : AEStronglyMeasurable
      (fun s : ℝ ↦ (1 + s)⁻¹ • G.posResolvent s ((G - ContinuousLinearMap.id ℝ E) u))
      (volume.restrict (Ioi 0)) := by
    simpa only [Real.rpow_zero, one_mul] using aestronglyMeasurable_nollau_integrand hG 0 u
  refine hbound_int.mono' hmeas0 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  simpa only [Real.rpow_zero, one_mul] using hbound_le 0 ⟨le_rfl, by positivity⟩ s hs

private theorem tendsto_posTypeLogQuot_nollau [CompleteSpace E] {G : E →L[ℝ] E} {κ p : ℝ}
    (hG : G.IsPositiveType κ) (hp : 0 < p) {u : E}
    (hu : u ∈ LinearMap.range (G.posTypePow p : E →ₗ[ℝ] E)) :
    Tendsto (fun h : ℝ ↦ h⁻¹ • (G.posTypePow h u - u)) (𝓝[>] 0)
      (𝓝 (∫ s in Ioi (0 : ℝ),
        (1 + s)⁻¹ • G.posResolvent s ((G - ContinuousLinearMap.id ℝ E) u))) := by
  set r : ℝ := min p (1 / 2)
  have hr0 : 0 < r := lt_min hp (by positivity)
  have hr1 : r < 1 := (min_le_right p (1 / 2)).trans_lt (by norm_num)
  obtain ⟨v, hv⟩ := range_posTypePow_le_range_posTypePow hG hr0 (min_le_left p (1 / 2)) hu
  obtain ⟨bound, hbound_int, hbound_le⟩ := nollau_majorant_bound hG hr0 hr1 hv
  let F : ℝ → ℝ → E := fun h s ↦
    (s ^ h * (1 + s)⁻¹) • G.posResolvent s ((G - ContinuousLinearMap.id ℝ E) u)
  let f₀ : ℝ → E := fun s ↦
    (1 + s)⁻¹ • G.posResolvent s ((G - ContinuousLinearMap.id ℝ E) u)
  have hint_lim : Tendsto (fun h : ℝ ↦ ∫ s in Ioi (0 : ℝ), F h s) (𝓝[>] 0)
      (𝓝 (∫ s in Ioi (0 : ℝ), f₀ s)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · exact Filter.Eventually.of_forall fun h ↦ aestronglyMeasurable_nollau_integrand hG h u
    · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2)] with h hh
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact hbound_le h ⟨hh.1.le, hh.2.le⟩ s hs
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      have hp0 : Tendsto (fun h : ℝ ↦ h) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hpow : Tendsto (fun h : ℝ ↦ s ^ h) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa [Function.comp_def] using ((Real.continuous_const_rpow hs.ne').tendsto 0).comp hp0
      have hscal : Tendsto (fun h : ℝ ↦ s ^ h * (1 + s)⁻¹) (𝓝[>] 0) (𝓝 ((1 + s)⁻¹)) := by
        simpa using hpow.mul_const (1 + s)⁻¹
      exact hscal.smul_const _
  have hsinc : Tendsto (fun h : ℝ ↦ Real.sin (Real.pi * h) / (Real.pi * h)) (𝓝[>] 0) (𝓝 1) := by
    have hmul : Tendsto (fun h : ℝ ↦ Real.pi * h) (𝓝[>] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun h : ℝ ↦ Real.pi * h) := continuous_const.mul continuous_id'
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        exact mul_ne_zero Real.pi_ne_zero hh.ne'
    exact Real.tendsto_sin_div_nhdsNE_zero.comp hmul
  have hprod : Tendsto
      (fun h : ℝ ↦ (Real.sin (Real.pi * h) / (Real.pi * h)) • ∫ s in Ioi (0 : ℝ), F h s)
      (𝓝[>] 0) (𝓝 (∫ s in Ioi (0 : ℝ), f₀ s)) := by
    simpa [one_smul] using hsinc.smul hint_lim
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2)] with h ⟨hh0, hh_half⟩
  have hh1 : h < 1 := hh_half.trans (by norm_num)
  rw [posTypePow_sub_self_eq_integral hG hh0 hh1 u, smul_smul]
  congr 1
  field_simp [Real.pi_ne_zero, hh0.ne']

/-- Nollau's range inclusion: for every `p > 0`, `range (G.posTypePow p)` is contained in the
domain `G.posTypeLogDomain` of the operator logarithm. -/
theorem range_posTypePow_le_posTypeLogDomain [CompleteSpace E] {G : E →L[ℝ] E} {κ p : ℝ}
    (hG : G.IsPositiveType κ) (hp : 0 < p) :
    LinearMap.range (G.posTypePow p : E →ₗ[ℝ] E) ≤ G.posTypeLogDomain :=
  fun _ hu ↦ mem_posTypeLogDomain_iff.mpr ⟨_, tendsto_posTypeLogQuot_nollau hG hp hu⟩

/-- Nollau's resolvent integral representation of `log G` on `range (G.posTypePow p)` (`p > 0`):
`(log G) u = ∫₀^∞ (1 + s)⁻¹ (G + s I)⁻¹ (G - I) u ds`. -/
theorem posTypeLog_eq_nollau_integral [CompleteSpace E] {G : E →L[ℝ] E} {κ p : ℝ}
    (hG : G.IsPositiveType κ) (hp : 0 < p) {u : E}
    (hu : u ∈ LinearMap.range (G.posTypePow p : E →ₗ[ℝ] E)) :
    G.posTypeLog ⟨u, range_posTypePow_le_posTypeLogDomain hG hp hu⟩ =
      ∫ s in Ioi (0 : ℝ),
        (1 + s)⁻¹ • G.posResolvent s ((G - ContinuousLinearMap.id ℝ E) u) :=
  posTypeLog_eq_of_tendsto (range_posTypePow_le_posTypeLogDomain hG hp hu)
    (tendsto_posTypeLogQuot_nollau hG hp hu)

end NollauIntegral

end ContinuousLinearMap
