module

public import PaperLib.Optimization.Multiobjective.LocalCriticality

import PaperLib.Optimization.Multiobjective.ProperEfficiency
import TauCeti.Geometry.Convex.Cone.FiniteDuality
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Inequality-Constrained Multiobjective Kuhn–Tucker Optimality

This module develops inequality-constrained feasible sets, active inequality index sets, the
Kuhn–Tucker and Abadie constraint qualifications, concrete geometric constraint-qualification
criteria, multiobjective Kuhn–Tucker stationarity, first-order necessity for local weak Pareto
efficiency, and positive and hypothesis-sharpness witnesses:

- **Inequality-constrained feasible sets and active sets**: `ineqFeasibleSet` and `activeIneqSet`
  over arbitrary decision spaces, strict negativity of inactive constraints at feasible points, and
  local upper semicontinuity `eventually_activeIneqSet_subset` for finite families of continuous
  inequality constraints.
- **Kuhn–Tucker and Abadie constraint qualifications**: `HasKuhnTuckerCQ` via $C^1$-at-$0^+$
  feasible arcs (Kuhn and Tucker, 1951; Mangasarian, 1969, §7.3.3; Giorgi, Guerraggio, and
  Thierfelder, 2004, Definition 4.2.5) and `HasAbadieCQ` via the Bouligand positive tangent cone
  `tangentConeAt ℝ≥0 (ineqFeasibleSet X g) x`, their Hilbert-space gradient characterizations,
  the implication `HasKuhnTuckerCQ.hasAbadieCQ`, and unconditional domain instantiations for
  unconstrained open sets (`hasKuhnTuckerCQ_of_isEmpty`), affine inequality systems
  (`hasKuhnTuckerCQ_of_affine`), and $C^2$ active Mangasarian–Fromovitz / linearized Slater
  descent (`hasKuhnTuckerCQ_of_strictActiveDescent_c2`).
- **Multiobjective Kuhn–Tucker stationarity and first-order necessity**: `IsKuhnTuckerTriple`,
  projections, positive weight scaling, normalization into probability weights (`∑ i, lam i = 1`)
  and `stdSimplexSet`, active-constraint filter-sum and Hilbert-space gradient characterizations,
  and first-order necessity for locally weakly Pareto-efficient decisions under `HasAbadieCQ` and
  `HasKuhnTuckerCQ` (`exists_isKuhnTuckerTriple_of_isLocallyWeaklyEfficient_hasAbadieCQ`,
  `exists_isKuhnTuckerTriple_of_isLocallyWeaklyEfficient_hasKuhnTuckerCQ`).
- **Concrete witnesses and sharpness counterexample**: a nonlinear unit-disk witness on
  `EuclideanSpace ℝ (Fin 2)` satisfying `HasKuhnTuckerCQ`, global Pareto efficiency, and
  `IsKuhnTuckerTriple` with strictly positive multipliers, contrasted with the degenerate quadratic
  constraint $g_0(x) = x_0^2 \le 0$ on `EuclideanSpace ℝ (Fin 1)` where $x^* = 0$ is globally
  Pareto efficient yet fails `HasAbadieCQ`, `HasKuhnTuckerCQ`, and existence of any Kuhn–Tucker
  multiplier pair.

## Main declarations

- `Multiobjective.ineqFeasibleSet`, `Multiobjective.activeIneqSet`,
  `Multiobjective.neg_of_mem_ineqFeasibleSet_not_mem_activeIneqSet`,
  `Multiobjective.eventually_activeIneqSet_subset`.
- `Multiobjective.HasKuhnTuckerCQ`, `Multiobjective.hasKuhnTuckerCQ_iff_gradient`,
  `Multiobjective.HasAbadieCQ`, `Multiobjective.hasAbadieCQ_iff_gradient`,
  `Multiobjective.HasKuhnTuckerCQ.hasAbadieCQ`, `Multiobjective.hasKuhnTuckerCQ_of_isEmpty`,
  `Multiobjective.hasKuhnTuckerCQ_of_affine`,
  `Multiobjective.hasKuhnTuckerCQ_of_strictActiveDescent_c2`.
- `Multiobjective.IsKuhnTuckerTriple`, `Multiobjective.isKuhnTuckerTriple_iff_active_sum`,
  `Multiobjective.isKuhnTuckerTriple_iff_gradient`,
  `Multiobjective.isKuhnTuckerTriple_iff_gradient_active_sum`,
  `Multiobjective.IsKuhnTuckerTriple.smul_pos`, `Multiobjective.IsKuhnTuckerTriple.normalize`,
  `Multiobjective.exists_isKuhnTuckerTriple_of_isLocallyWeaklyEfficient_hasAbadieCQ`,
  `Multiobjective.exists_isKuhnTuckerTriple_of_isLocallyWeaklyEfficient_hasKuhnTuckerCQ`,
  `Multiobjective.exists_stdSimplexSet_isKuhnTuckerTriple_of_hasAbadieCQ`,
  `Multiobjective.exists_stdSimplexSet_isKuhnTuckerTriple_of_hasKuhnTuckerCQ`.
- `Multiobjective.hasKuhnTuckerCQ_unitDisk_negOne_zero`,
  `Multiobjective.isEfficient_unitDisk_kuhnTucker_witness`,
  `Multiobjective.isKuhnTuckerTriple_unitDisk_witness`,
  `Multiobjective.exists_hasKuhnTuckerCQ_isKuhnTuckerTriple_fin2`,
  `Multiobjective.isEfficient_cusp_sharpness_fin1`,
  `Multiobjective.not_hasAbadieCQ_cusp_sharpness_fin1`,
  `Multiobjective.not_hasKuhnTuckerCQ_cusp_sharpness_fin1`,
  `Multiobjective.not_exists_isKuhnTuckerTriple_cusp_sharpness_fin1`.

## References

* Vsevolod I. Ivanov, *Multiobjective Programming and Weighting Scalar Problem*,
  arXiv:2509.01108 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Multiobjective

open Filter Set
open scoped Topology BigOperators NNReal Gradient RealInnerProductSpace ContDiff

/-! ### 1. Inequality-Constrained Feasible Sets and Active Inequality Sets -/

section FeasibleAndActiveSets

variable {U κ : Type*}

/-- The inequality-constrained feasible set `{x ∈ X | ∀ j, g x j ≤ 0}` cut out inside a domain
`X : Set U` by an inequality family `g : U → κ → ℝ`. -/
def ineqFeasibleSet (X : Set U) (g : U → κ → ℝ) : Set U :=
  {x ∈ X | ∀ j, g x j ≤ 0}

theorem ineqFeasibleSet_def (X : Set U) (g : U → κ → ℝ) :
    ineqFeasibleSet X g = {x ∈ X | ∀ j, g x j ≤ 0} := rfl

@[simp, grind =]
theorem mem_ineqFeasibleSet_iff {X : Set U} {g : U → κ → ℝ} {x : U} :
    x ∈ ineqFeasibleSet X g ↔ x ∈ X ∧ ∀ j, g x j ≤ 0 := Iff.rfl

/-- Every point of `ineqFeasibleSet X g` belongs to the ambient domain `X`. -/
theorem ineqFeasibleSet_subset (X : Set U) (g : U → κ → ℝ) :
    ineqFeasibleSet X g ⊆ X := fun _ hx ↦ hx.1

/-- Over `Set.univ`, `ineqFeasibleSet Set.univ g` reduces to `{x | ∀ j, g x j ≤ 0}`. -/
@[simp, grind =]
theorem ineqFeasibleSet_univ (g : U → κ → ℝ) :
    ineqFeasibleSet Set.univ g = {x | ∀ j, g x j ≤ 0} := by
  ext x; simp

/-- The active inequality constraint index set `{j | g x j = 0}` at `x`. -/
def activeIneqSet (g : U → κ → ℝ) (x : U) : Set κ :=
  {j | g x j = 0}

theorem activeIneqSet_def (g : U → κ → ℝ) (x : U) :
    activeIneqSet g x = {j | g x j = 0} := rfl

@[simp, grind =]
theorem mem_activeIneqSet_iff {g : U → κ → ℝ} {x : U} {j : κ} :
    j ∈ activeIneqSet g x ↔ g x j = 0 := Iff.rfl

/-- At a feasible point `x ∈ ineqFeasibleSet X g`, every inactive constraint `j ∉ activeIneqSet g x`
is strictly negative. -/
theorem neg_of_mem_ineqFeasibleSet_not_mem_activeIneqSet {X : Set U} {g : U → κ → ℝ} {x : U}
    {j : κ} (hx : x ∈ ineqFeasibleSet X g) (hj : j ∉ activeIneqSet g x) : g x j < 0 :=
  lt_of_le_of_ne (hx.2 j) hj

/-- For finitely many inequality constraints continuous at `x`, the active constraint set is
locally non-expanding around `x`. -/
theorem eventually_activeIneqSet_subset [TopologicalSpace U] [Finite κ] {g : U → κ → ℝ} {x : U}
    (hcont : ∀ j, ContinuousAt (fun y ↦ g y j) x) :
    ∀ᶠ y in 𝓝 x, activeIneqSet g y ⊆ activeIneqSet g x := by
  have hevt : ∀ᶠ y in 𝓝 x, ∀ j : κ, g y j = 0 → g x j = 0 :=
    Filter.eventually_all.mpr fun j ↦ by
      by_cases hj : g x j = 0
      · exact Eventually.of_forall fun _ _ ↦ hj
      · filter_upwards [(hcont j).eventually (isOpen_ne.mem_nhds hj)] with y hy hz
        exact absurd hz hy
  filter_upwards [hevt] with y hy j hj using hy j hj

end FeasibleAndActiveSets

/-! ### 2. Kuhn–Tucker and Abadie Constraint Qualifications and Domain Criteria -/

section ConstraintQualifications

section NormedSpace

variable {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Kuhn–Tucker constraint qualification** at `x` for `ineqFeasibleSet X g` (Kuhn and Tucker,
1951; Mangasarian, 1969, §7.3.3; Giorgi, Guerraggio, and Thierfelder, 2004, Definition 4.2.5):
every linearized active direction `d` satisfying `fderiv ℝ (fun y ↦ g y j) x d ≤ 0` for all
`j ∈ activeIneqSet g x` is tangent at `0` to a feasible arc `ψ : ℝ → E` with `ψ 0 = x`,
`HasDerivWithinAt ψ d (Set.Ici 0) 0`, and `ψ t ∈ ineqFeasibleSet X g` for all sufficiently small
`t ≥ 0`. -/
def HasKuhnTuckerCQ (X : Set E) (g : E → κ → ℝ) (x : E) : Prop :=
  ∀ d : E, (∀ j ∈ activeIneqSet g x, fderiv ℝ (fun y ↦ g y j) x d ≤ 0) →
    ∃ ψ : ℝ → E, ψ 0 = x ∧ HasDerivWithinAt ψ d (Set.Ici 0) 0 ∧
      ∀ᶠ t in 𝓝[≥] (0 : ℝ), ψ t ∈ ineqFeasibleSet X g

theorem hasKuhnTuckerCQ_def (X : Set E) (g : E → κ → ℝ) (x : E) :
    HasKuhnTuckerCQ X g x =
      (∀ d : E, (∀ j ∈ activeIneqSet g x, fderiv ℝ (fun y ↦ g y j) x d ≤ 0) →
        ∃ ψ : ℝ → E, ψ 0 = x ∧ HasDerivWithinAt ψ d (Set.Ici 0) 0 ∧
          ∀ᶠ t in 𝓝[≥] (0 : ℝ), ψ t ∈ ineqFeasibleSet X g) := rfl

@[simp, grind =]
theorem hasKuhnTuckerCQ_iff {X : Set E} {g : E → κ → ℝ} {x : E} :
    HasKuhnTuckerCQ X g x ↔
      ∀ d : E, (∀ j ∈ activeIneqSet g x, fderiv ℝ (fun y ↦ g y j) x d ≤ 0) →
        ∃ ψ : ℝ → E, ψ 0 = x ∧ HasDerivWithinAt ψ d (Set.Ici 0) 0 ∧
          ∀ᶠ t in 𝓝[≥] (0 : ℝ), ψ t ∈ ineqFeasibleSet X g := Iff.rfl

/-- The **Abadie constraint qualification** at `x` for `ineqFeasibleSet X g`: every linearized
active direction `d` satisfying `fderiv ℝ (fun y ↦ g y j) x d ≤ 0` for all `j ∈ activeIneqSet g x`
belongs to the Bouligand positive tangent cone `tangentConeAt ℝ≥0 (ineqFeasibleSet X g) x`. -/
def HasAbadieCQ (X : Set E) (g : E → κ → ℝ) (x : E) : Prop :=
  ∀ d : E, (∀ j ∈ activeIneqSet g x, fderiv ℝ (fun y ↦ g y j) x d ≤ 0) →
    d ∈ tangentConeAt ℝ≥0 (ineqFeasibleSet X g) x

theorem hasAbadieCQ_def (X : Set E) (g : E → κ → ℝ) (x : E) :
    HasAbadieCQ X g x =
      (∀ d : E, (∀ j ∈ activeIneqSet g x, fderiv ℝ (fun y ↦ g y j) x d ≤ 0) →
        d ∈ tangentConeAt ℝ≥0 (ineqFeasibleSet X g) x) := rfl

@[simp, grind =]
theorem hasAbadieCQ_iff {X : Set E} {g : E → κ → ℝ} {x : E} :
    HasAbadieCQ X g x ↔
      ∀ d : E, (∀ j ∈ activeIneqSet g x, fderiv ℝ (fun y ↦ g y j) x d ≤ 0) →
        d ∈ tangentConeAt ℝ≥0 (ineqFeasibleSet X g) x := Iff.rfl

/-- **Constraint-qualification hierarchy**: the Kuhn–Tucker constraint qualification implies the
Abadie constraint qualification. -/
theorem HasKuhnTuckerCQ.hasAbadieCQ {X : Set E} {g : E → κ → ℝ} {x : E}
    (hkt : HasKuhnTuckerCQ X g x) : HasAbadieCQ X g x := by
  intro d hd
  obtain ⟨ψ, hψ0, hderiv, hfeas⟩ := hkt d hd
  have hcont : ContinuousWithinAt ψ (Set.Ici (0 : ℝ)) 0 := hderiv.continuousWithinAt
  have hcoe : Tendsto (fun u : ℝ≥0 ↦ (u : ℝ)) (𝓝[>] (0 : ℝ≥0)) (𝓝[>] (0 : ℝ)) := by
    rw [← NNReal.coe_zero, ← NNReal.map_coe_nhdsGT]
    exact tendsto_map
  have hd_tendsto : Tendsto (fun u : ℝ≥0 ↦ ψ (u : ℝ) - x) (𝓝[>] (0 : ℝ≥0)) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ ψ t - x) (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
      simpa [hψ0] using hcont.tendsto.sub_const x
    exact (h1.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)).comp hcoe
  have hmem : ∀ᶠ u : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), x + (ψ (u : ℝ) - x) ∈ ineqFeasibleSet X g := by
    have hfeas' : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ψ t ∈ ineqFeasibleSet X g :=
      hfeas.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    filter_upwards [hcoe.eventually hfeas'] with u hu
    simpa only [add_sub_cancel] using hu
  have hcd : Tendsto (fun u : ℝ≥0 ↦ u⁻¹ • (ψ (u : ℝ) - x)) (𝓝[>] (0 : ℝ≥0)) (𝓝 d) := by
    have hslope := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Set.Ioi (0 : ℝ))).mp
      (hderiv.mono Ioi_subset_Ici_self)
    refine (hslope.comp hcoe).congr fun u ↦ ?_
    simp [slope_def_module, hψ0, NNReal.smul_def]
  exact mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ≥0)) (fun u : ℝ≥0 ↦ u⁻¹)
    (fun u : ℝ≥0 ↦ ψ (u : ℝ) - x) hd_tendsto hmem hcd

/-- Unconstrained open domain criterion: when `κ` is empty and `X` is open, `HasKuhnTuckerCQ X g x`
holds at every `x ∈ X` via straight-line rays `ψ t = x + t • d`. -/
theorem hasKuhnTuckerCQ_of_isEmpty [IsEmpty κ] {X : Set E} {g : E → κ → ℝ} {x : E}
    (hX : IsOpen X) (hx : x ∈ X) : HasKuhnTuckerCQ X g x := by
  intro d _
  let ψ : ℝ → E := fun t ↦ x + t • d
  have hderiv : HasDerivAt ψ d 0 := by
    simpa [ψ] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hX_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ψ t ∈ X :=
    (by simpa [ψ] using hderiv.continuousAt.tendsto : Tendsto ψ (𝓝 0) (𝓝 x)).eventually
      (hX.mem_nhds hx)
  refine ⟨ψ, by simp [ψ], hderiv.hasDerivWithinAt, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hX_ev] with t htX
  exact ⟨htX, fun j ↦ IsEmpty.elim ‹IsEmpty κ› j⟩

/-- **Affine constraint qualification**: for finitely many affine inequality constraints
`g y j = L j y + c j` on an open set `X`, `HasKuhnTuckerCQ X g x` holds unconditionally at every
feasible point `x ∈ ineqFeasibleSet X g` via straight-line rays `ψ t = x + t • d`. -/
theorem hasKuhnTuckerCQ_of_affine [Finite κ] {X : Set E} {g : E → κ → ℝ} {x : E}
    (hX : IsOpen X) (hx : x ∈ ineqFeasibleSet X g)
    (haff : ∃ (L : κ → E →L[ℝ] ℝ) (c : κ → ℝ), ∀ y j, g y j = L j y + c j) :
    HasKuhnTuckerCQ X g x := by
  obtain ⟨L, c, hg_eq⟩ := haff
  intro d hd
  let ψ : ℝ → E := fun t ↦ x + t • d
  have hderiv : HasDerivAt ψ d 0 := by
    simpa [ψ] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hψ_tendsto : Tendsto ψ (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa [ψ] using hderiv.continuousAt.tendsto
  have hX_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ψ t ∈ X := hψ_tendsto.eventually (hX.mem_nhds hx.1)
  have hfderiv_L : ∀ j, fderiv ℝ (fun y ↦ g y j) x = L j := fun j ↦ by
    have hfun : (fun y ↦ g y j) = fun y ↦ L j y + c j := funext fun y ↦ hg_eq y j
    rw [hfun]
    exact ((L j).hasFDerivAt.add_const (c j)).fderiv
  have hinact : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ j : κ, j ∉ activeIneqSet g x → g (ψ t) j ≤ 0 :=
    Filter.eventually_all.mpr fun j ↦ by
      by_cases hj : j ∈ activeIneqSet g x
      · exact Eventually.of_forall fun _ hnot ↦ absurd hj hnot
      · have hneg : g x j < 0 := neg_of_mem_ineqFeasibleSet_not_mem_activeIneqSet hx hj
        have hcont_j : Continuous (fun y ↦ g y j) := by
          rw [show (fun y ↦ g y j) = fun y ↦ L j y + c j from funext fun y ↦ hg_eq y j]
          exact (L j).continuous.add continuous_const
        filter_upwards [(hcont_j.continuousAt.tendsto.comp hψ_tendsto).eventually
          (Iio_mem_nhds hneg)] with t ht _ using ht.le
  refine ⟨ψ, by simp [ψ], hderiv.hasDerivWithinAt, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hX_ev, nhdsWithin_le_nhds hinact,
    self_mem_nhdsWithin (s := Set.Ici (0 : ℝ))] with t htX htin ht0
  refine ⟨htX, fun j ↦ ?_⟩
  by_cases hj : j ∈ activeIneqSet g x
  · have hgx0 : g x j = 0 := hj
    have hcalc : g (ψ t) j = g x j + t * L j d := by
      simp only [ψ, hg_eq, map_add, map_smul, smul_eq_mul]; ring
    have hLd : L j d ≤ 0 := by rw [← hfderiv_L j]; exact hd j hj
    rw [hcalc, hgx0, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos ht0 hLd
  · exact htin j hj

/-- **$C^2$ active Mangasarian–Fromovitz / linearized Slater criterion for `HasKuhnTuckerCQ`**:
if `κ` is finite, `X` is open, `x ∈ ineqFeasibleSet X g`, every constraint `g · j` is $C^2$ at `x`,
and there exists a strict active descent direction `d₀ : E` with
`fderiv ℝ (fun y ↦ g y j) x d₀ < 0` for all `j ∈ activeIneqSet g x`, then `HasKuhnTuckerCQ X g x`
holds via quadratic feasible arcs `ψ t = x + t • d + (t ^ 2) • (M • d₀)`. -/
theorem hasKuhnTuckerCQ_of_strictActiveDescent_c2 [Finite κ] {X : Set E} {g : E → κ → ℝ} {x : E}
    (hX : IsOpen X) (hx : x ∈ ineqFeasibleSet X g)
    (hc2 : ∀ j, ContDiffAt ℝ 2 (fun y ↦ g y j) x)
    (hdesc : ∃ d₀ : E, ∀ j ∈ activeIneqSet g x, fderiv ℝ (fun y ↦ g y j) x d₀ < 0) :
    HasKuhnTuckerCQ X g x := by
  classical
  cases nonempty_fintype κ
  obtain ⟨d₀, hd₀⟩ := hdesc
  have hex_lip : ∀ j : κ, ∃ C > 0, ∃ r > 0,
      (∀ z ∈ Metric.ball x r, DifferentiableAt ℝ (fun y ↦ g y j) z) ∧
      ∀ z ∈ Metric.ball x r,
        ‖fderiv ℝ (fun y ↦ g y j) z - fderiv ℝ (fun y ↦ g y j) x‖ ≤ C * ‖z - x‖ := by
    intro j
    have hfd_c1 : ContDiffAt ℝ 1 (fderiv ℝ (fun y ↦ g y j)) x :=
      (hc2 j).fderiv_right (by norm_num)
    obtain ⟨K, V, hV, hlip⟩ := hfd_c1.exists_lipschitzOnWith
    have hdiff_ev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ (fun y ↦ g y j) z :=
      ((hc2 j).eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by norm_num)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hV hdiff_ev)
    refine ⟨(K : ℝ) + 1, by positivity, r, hr, fun z hz ↦ (hball hz).2, fun z hz ↦ ?_⟩
    have h1 : ‖fderiv ℝ (fun y ↦ g y j) z - fderiv ℝ (fun y ↦ g y j) x‖ ≤ (K : ℝ) * ‖z - x‖ := by
      simpa [dist_eq_norm] using
        hlip.dist_le_mul z (hball hz).1 x (hball (Metric.mem_ball_self hr)).1
    have h2 : (K : ℝ) * ‖z - x‖ ≤ ((K : ℝ) + 1) * ‖z - x‖ := by nlinarith [norm_nonneg (z - x)]
    exact h1.trans h2
  choose C hC_pos r hr_pos hdiff_ball hlip_ball using hex_lip
  let A : Finset κ := Finset.univ.filter fun j ↦ g x j = 0
  let Cmax : ℝ := ∑ j : κ, C j
  have hC_le_Cmax : ∀ j : κ, C j ≤ Cmax := fun j ↦
    Finset.single_le_sum (fun k _ ↦ (hC_pos k).le) (Finset.mem_univ j)
  have hCmax_nonneg : 0 ≤ Cmax := Finset.sum_nonneg fun k _ ↦ (hC_pos k).le
  intro d hd
  let M : ℝ :=
    if hA : A.Nonempty then
      A.sup' hA (fun j ↦ (Cmax * (‖d‖ + 1) ^ 2 + 1) / (-fderiv ℝ (fun y ↦ g y j) x d₀))
    else 1
  let ψ : ℝ → E := fun t ↦ x + t • d + (t ^ 2) • (M • d₀)
  have hψ0 : ψ 0 = x := by simp [ψ]
  have hderiv : HasDerivAt ψ d 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
    have h2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2) • (M • d₀)) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).fun_pow 2).smul_const (M • d₀)
    simpa [ψ] using h1.fun_add h2
  have hψ_tendsto : Tendsto ψ (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa [hψ0] using hderiv.continuousAt.tendsto
  have hX_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ψ t ∈ X := hψ_tendsto.eventually (hX.mem_nhds hx.1)
  have hball_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ j : κ, ψ t ∈ Metric.ball x (r j) :=
    Filter.eventually_all.mpr fun j ↦ hψ_tendsto.eventually (Metric.ball_mem_nhds x (hr_pos j))
  have hinact : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ j : κ, j ∉ activeIneqSet g x → g (ψ t) j ≤ 0 :=
    Filter.eventually_all.mpr fun j ↦ by
      by_cases hj : j ∈ activeIneqSet g x
      · exact Eventually.of_forall fun _ hnot ↦ absurd hj hnot
      · have hneg : g x j < 0 := neg_of_mem_ineqFeasibleSet_not_mem_activeIneqSet hx hj
        have hcont_j : ContinuousAt (fun y ↦ g y j) x := (hc2 j).continuousAt
        filter_upwards [(hcont_j.tendsto.comp hψ_tendsto).eventually (Iio_mem_nhds hneg)]
          with t ht _ using ht.le
  let δ : ℝ := (|M| * ‖d₀‖ + 1)⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr (by positivity)
  refine ⟨ψ, hψ0, hderiv.hasDerivWithinAt, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hX_ev, nhdsWithin_le_nhds hball_ev,
    nhdsWithin_le_nhds hinact, nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos),
    self_mem_nhdsWithin (s := Set.Ici (0 : ℝ))] with t htX htball htin htδ ht0
  have ht_nonneg : 0 ≤ t := ht0
  refine ⟨htX, fun j ↦ ?_⟩
  by_cases hj : j ∈ activeIneqSet g x
  · have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    have hA_ne : A.Nonempty := ⟨j, hjA⟩
    have hfd_neg : fderiv ℝ (fun y ↦ g y j) x d₀ < 0 := hd₀ j hj
    have hM_ge : (Cmax * (‖d‖ + 1) ^ 2 + 1) / (-fderiv ℝ (fun y ↦ g y j) x d₀) ≤ M := by
      have hM_eq : M = A.sup' hA_ne
          (fun k ↦ (Cmax * (‖d‖ + 1) ^ 2 + 1) / (-fderiv ℝ (fun y ↦ g y k) x d₀)) := by
        simp only [M, hA_ne, ↓reduceDIte]
      rw [hM_eq]
      exact Finset.le_sup'
        (fun k ↦ (Cmax * (‖d‖ + 1) ^ 2 + 1) / (-fderiv ℝ (fun y ↦ g y k) x d₀)) hjA
    have hM_pos : 0 < M :=
      lt_of_lt_of_le (div_pos (by positivity) (neg_pos.mpr hfd_neg)) hM_ge
    have hM_mul : Cmax * (‖d‖ + 1) ^ 2 + 1 ≤ M * (-fderiv ℝ (fun y ↦ g y j) x d₀) :=
      (div_le_iff₀ (neg_pos.mpr hfd_neg)).mp hM_ge
    have ht_step_le : t * (M * ‖d₀‖) ≤ 1 := by
      have ht_lt : t < (|M| * ‖d₀‖ + 1)⁻¹ := htδ
      have hdenom_pos : 0 < |M| * ‖d₀‖ + 1 := by positivity
      have h1 : t * (|M| * ‖d₀‖ + 1) ≤ 1 := by
        have hlt1 := mul_lt_mul_of_pos_right ht_lt hdenom_pos
        rw [inv_mul_cancel₀ hdenom_pos.ne'] at hlt1
        exact hlt1.le
      rw [abs_of_pos hM_pos] at h1
      linarith
    have hsub_eq : ψ t - x = t • d + (t ^ 2) • (M • d₀) := by dsimp [ψ]; abel
    have hnorm_sub : ‖ψ t - x‖ ≤ t * (‖d‖ + 1) := by
      rw [hsub_eq]
      calc ‖t • d + (t ^ 2) • (M • d₀)‖
          ≤ ‖t • d‖ + ‖(t ^ 2) • (M • d₀)‖ := norm_add_le _ _
        _ = t * ‖d‖ + t ^ 2 * (M * ‖d₀‖) := by
            rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg ht_nonneg,
              Real.norm_of_nonneg (sq_nonneg t), Real.norm_of_nonneg hM_pos.le]
        _ = t * (‖d‖ + t * (M * ‖d₀‖)) := by ring
        _ ≤ t * (‖d‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht_nonneg
    have hseg_sub : segment ℝ x (ψ t) ⊆ Metric.ball x (r j) :=
      (convex_ball x (r j)).segment_subset (Metric.mem_ball_self (hr_pos j)) (htball j)
    have hmv : ‖g (ψ t) j - g x j - fderiv ℝ (fun y ↦ g y j) x (ψ t - x)‖ ≤
        (C j * ‖ψ t - x‖) * ‖ψ t - x‖ := by
      refine Convex.norm_image_sub_le_of_norm_fderiv_le' (s := segment ℝ x (ψ t))
        (fun z hz ↦ hdiff_ball j z (hseg_sub hz)) (fun z hz ↦ ?_) (convex_segment x (ψ t))
        (left_mem_segment ℝ x (ψ t)) (right_mem_segment ℝ x (ψ t))
      have hz_norm : ‖z - x‖ ≤ ‖ψ t - x‖ := by
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
        have hzx : (a • x + b • ψ t) - x = b • (ψ t - x) := by
          calc (a • x + b • ψ t) - x
              = (a • x + b • ψ t) - (a + b) • x := by rw [hab, one_smul]
            _ = b • (ψ t - x) := by rw [add_smul, smul_sub]; abel
        have hb1 : b ≤ 1 := by linarith
        rw [hzx, norm_smul, Real.norm_of_nonneg hb]
        exact mul_le_of_le_one_left (norm_nonneg _) hb1
      exact (hlip_ball j z (hseg_sub hz)).trans
        (mul_le_mul_of_nonneg_left hz_norm (hC_pos j).le)
    have hrem_le : g (ψ t) j - g x j - fderiv ℝ (fun y ↦ g y j) x (ψ t - x) ≤
        Cmax * (‖d‖ + 1) ^ 2 * t ^ 2 := by
      have h1 : g (ψ t) j - g x j - fderiv ℝ (fun y ↦ g y j) x (ψ t - x) ≤
          (C j * ‖ψ t - x‖) * ‖ψ t - x‖ := (le_abs_self _).trans hmv
      have hsq : ‖ψ t - x‖ * ‖ψ t - x‖ ≤ (t * (‖d‖ + 1)) * (t * (‖d‖ + 1)) :=
        mul_self_le_mul_self (norm_nonneg _) hnorm_sub
      have h2 : (C j * ‖ψ t - x‖) * ‖ψ t - x‖ ≤ Cmax * (‖d‖ + 1) ^ 2 * t ^ 2 := by
        calc (C j * ‖ψ t - x‖) * ‖ψ t - x‖
            = C j * (‖ψ t - x‖ * ‖ψ t - x‖) := by ring
          _ ≤ Cmax * ((t * (‖d‖ + 1)) * (t * (‖d‖ + 1))) :=
              mul_le_mul (hC_le_Cmax j) hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                hCmax_nonneg
          _ = Cmax * (‖d‖ + 1) ^ 2 * t ^ 2 := by ring
      exact h1.trans h2
    have hlin : fderiv ℝ (fun y ↦ g y j) x (ψ t - x) =
        t * fderiv ℝ (fun y ↦ g y j) x d +
          t ^ 2 * (M * fderiv ℝ (fun y ↦ g y j) x d₀) := by
      rw [hsub_eq, map_add, map_smul, map_smul, map_smul]
      simp only [smul_eq_mul]
    have hgx0 : g x j = 0 := hj
    have hd_nonpos : t * fderiv ℝ (fun y ↦ g y j) x d ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht_nonneg (hd j hj)
    have hquad_nonpos : (M * fderiv ℝ (fun y ↦ g y j) x d₀ + Cmax * (‖d‖ + 1) ^ 2) * t ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [hM_mul]) (sq_nonneg t)
    linarith
  · exact htin j hj

end NormedSpace

section InnerProduct

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Hilbert-space gradient characterization of `HasKuhnTuckerCQ`. -/
theorem hasKuhnTuckerCQ_iff_gradient {X : Set E} {g : E → κ → ℝ} {x : E} :
    HasKuhnTuckerCQ X g x ↔
      ∀ d : E, (∀ j ∈ activeIneqSet g x, ⟪∇ (fun y ↦ g y j) x, d⟫ ≤ 0) →
        ∃ ψ : ℝ → E, ψ 0 = x ∧ HasDerivWithinAt ψ d (Set.Ici 0) 0 ∧
          ∀ᶠ t in 𝓝[≥] (0 : ℝ), ψ t ∈ ineqFeasibleSet X g := by
  refine forall_congr' fun d ↦ imp_congr_left (forall₂_congr fun j _ ↦ ?_)
  rw [← toDual_gradient (f := fun y ↦ g y j) (x := x), InnerProductSpace.toDual_apply_apply]

/-- Hilbert-space gradient characterization of `HasAbadieCQ`. -/
theorem hasAbadieCQ_iff_gradient {X : Set E} {g : E → κ → ℝ} {x : E} :
    HasAbadieCQ X g x ↔
      ∀ d : E, (∀ j ∈ activeIneqSet g x, ⟪∇ (fun y ↦ g y j) x, d⟫ ≤ 0) →
        d ∈ tangentConeAt ℝ≥0 (ineqFeasibleSet X g) x := by
  refine forall_congr' fun d ↦ imp_congr_left (forall₂_congr fun j _ ↦ ?_)
  rw [← toDual_gradient (f := fun y ↦ g y j) (x := x), InnerProductSpace.toDual_apply_apply]

end InnerProduct

end ConstraintQualifications

/-! ### 3. Multiobjective Kuhn–Tucker Stationarity and First-Order Necessity -/

section KuhnTuckerStationarity

private lemma sum_filter_active_eq_sum {M κ : Type*} [AddCommMonoid M] [Module ℝ M] [Fintype κ]
    {U : Type*} (g : U → κ → ℝ) (x : U) [DecidablePred fun j : κ ↦ g x j = 0]
    (mu : κ → ℝ) (v : κ → M) (hcompl : ∀ j, mu j * g x j = 0) :
    (∑ j ∈ Finset.univ.filter (fun j ↦ g x j = 0), mu j • v j) = ∑ j : κ, mu j • v j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : κ ↦ g x j = 0)]
  have hinact : ∑ j ∈ Finset.univ.filter (fun j : κ ↦ ¬ g x j = 0), mu j • v j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hmu0 : mu j = 0 := (mul_eq_zero.mp (hcompl j)).resolve_right (Finset.mem_filter.mp hj).2
      rw [hmu0, zero_smul]
  rw [hinact, add_zero]

section StationarityNormed

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [Fintype κ]

/-- A **multiobjective Kuhn–Tucker triple** `(x, lam, mu)` for minimizing `f : E → ι → ℝ` over
`ineqFeasibleSet X g`: primal feasibility `x ∈ ineqFeasibleSet X g`, nonnegativity and
nontriviality of objective multipliers `(∀ i, 0 ≤ lam i) ∧ lam ≠ 0`, nonnegativity of inequality
multipliers `∀ j, 0 ≤ mu j`, complementary slackness `∀ j, mu j * g x j = 0`, and first-order
stationarity `(∑ i, lam i • fderiv ℝ (fun y ↦ f y i) x) +
(∑ j, mu j • fderiv ℝ (fun y ↦ g y j) x) = 0`. -/
def IsKuhnTuckerTriple (X : Set E) (f : E → ι → ℝ) (g : E → κ → ℝ) (x : E)
    (lam : ι → ℝ) (mu : κ → ℝ) : Prop :=
  x ∈ ineqFeasibleSet X g ∧ (∀ i, 0 ≤ lam i) ∧ lam ≠ 0 ∧ (∀ j, 0 ≤ mu j) ∧
    (∀ j, mu j * g x j = 0) ∧
    (∑ i, lam i • fderiv ℝ (fun y ↦ f y i) x) + (∑ j, mu j • fderiv ℝ (fun y ↦ g y j) x) = 0

theorem isKuhnTuckerTriple_def (X : Set E) (f : E → ι → ℝ) (g : E → κ → ℝ) (x : E)
    (lam : ι → ℝ) (mu : κ → ℝ) :
    IsKuhnTuckerTriple X f g x lam mu =
      (x ∈ ineqFeasibleSet X g ∧ (∀ i, 0 ≤ lam i) ∧ lam ≠ 0 ∧ (∀ j, 0 ≤ mu j) ∧
        (∀ j, mu j * g x j = 0) ∧
        (∑ i, lam i • fderiv ℝ (fun y ↦ f y i) x) +
          (∑ j, mu j • fderiv ℝ (fun y ↦ g y j) x) = 0) := rfl

@[simp, grind =]
theorem isKuhnTuckerTriple_iff {X : Set E} {f : E → ι → ℝ} {g : E → κ → ℝ} {x : E}
    {lam : ι → ℝ} {mu : κ → ℝ} :
    IsKuhnTuckerTriple X f g x lam mu ↔
      x ∈ ineqFeasibleSet X g ∧ (∀ i, 0 ≤ lam i) ∧ lam ≠ 0 ∧ (∀ j, 0 ≤ mu j) ∧
        (∀ j, mu j * g x j = 0) ∧
        (∑ i, lam i • fderiv ℝ (fun y ↦ f y i) x) +
          (∑ j, mu j • fderiv ℝ (fun y ↦ g y j) x) = 0 := Iff.rfl

/-- Primal feasibility projection for `IsKuhnTuckerTriple`. -/
theorem IsKuhnTuckerTriple.mem_ineqFeasibleSet {X : Set E} {f : E → ι → ℝ} {g : E → κ → ℝ}
    {x : E} {lam : ι → ℝ} {mu : κ → ℝ} (h : IsKuhnTuckerTriple X f g x lam mu) :
    x ∈ ineqFeasibleSet X g := h.1

/-- Objective multiplier nonnegativity projection for `IsKuhnTuckerTriple`. -/
theorem IsKuhnTuckerTriple.lam_nonneg {X : Set E} {f : E → ι → ℝ} {g : E → κ → ℝ}
    {x : E} {lam : ι → ℝ} {mu : κ → ℝ} (h : IsKuhnTuckerTriple X f g x lam mu) (i : ι) :
    0 ≤ lam i := h.2.1 i

/-- Objective multiplier nontriviality projection for `IsKuhnTuckerTriple`. -/
theorem IsKuhnTuckerTriple.lam_ne_zero {X : Set E} {f : E → ι → ℝ} {g : E → κ → ℝ}
    {x : E} {lam : ι → ℝ} {mu : κ → ℝ} (h : IsKuhnTuckerTriple X f g x lam mu) :
    lam ≠ 0 := h.2.2.1

/-- Constraint multiplier nonnegativity projection for `IsKuhnTuckerTriple`. -/
theorem IsKuhnTuckerTriple.mu_nonneg {X : Set E} {f : E → ι → ℝ} {g : E → κ → ℝ}
    {x : E} {lam : ι → ℝ} {mu : κ → ℝ} (h : IsKuhnTuckerTriple X f g x lam mu) (j : κ) :
    0 ≤ mu j := h.2.2.2.1 j

/-- Complementary slackness projection for `IsKuhnTuckerTriple`. -/
theorem IsKuhnTuckerTriple.compl_slackness {X : Set E} {f : E → ι → ℝ} {g : E → κ → ℝ}
    {x : E} {lam : ι → ℝ} {mu : κ → ℝ} (h : IsKuhnTuckerTriple X f g x lam mu) (j : κ) :
    mu j * g x j = 0 := h.2.2.2.2.1 j

/-- Stationarity projection for `IsKuhnTuckerTriple`. -/
theorem IsKuhnTuckerTriple.stationarity {X : Set E} {f : E → ι → ℝ} {g : E → κ → ℝ}
    {x : E} {lam : ι → ℝ} {mu : κ → ℝ} (h : IsKuhnTuckerTriple X f g x lam mu) :
    (∑ i, lam i • fderiv ℝ (fun y ↦ f y i) x) +
      (∑ j, mu j • fderiv ℝ (fun y ↦ g y j) x) = 0 := h.2.2.2.2.2

/-- Every inactive inequality multiplier of a Kuhn–Tucker triple vanishes. -/
theorem IsKuhnTuckerTriple.mu_eq_zero_of_not_mem_activeIneqSet {X : Set E} {f : E → ι → ℝ}
    {g : E → κ → ℝ} {x : E} {lam : ι → ℝ} {mu : κ → ℝ} (h : IsKuhnTuckerTriple X f g x lam mu)
    {j : κ} (hj : j ∉ activeIneqSet g x) : mu j = 0 :=
  (mul_eq_zero.mp (h.compl_slackness j)).resolve_right hj

/-- Every Kuhn–Tucker triple has at least one strictly positive objective multiplier `0 < lam i₀`
and hence strictly positive multiplier sum `0 < ∑ i, lam i`. -/
theorem IsKuhnTuckerTriple.exists_lam_pos {X : Set E} {f : E → ι → ℝ} {g : E → κ → ℝ}
    {x : E} {lam : ι → ℝ} {mu : κ → ℝ} (h : IsKuhnTuckerTriple X f g x lam mu) :
    ∃ i₀, 0 < lam i₀ := by
  by_contra hall
  push Not at hall
  exact h.lam_ne_zero (funext fun i ↦ le_antisymm (hall i) (h.lam_nonneg i))

/-- Positive scalar rescaling of multipliers preserves `IsKuhnTuckerTriple`. -/
theorem IsKuhnTuckerTriple.smul_pos {X : Set E} {f : E → ι → ℝ} {g : E → κ → ℝ}
    {x : E} {lam : ι → ℝ} {mu : κ → ℝ} (h : IsKuhnTuckerTriple X f g x lam mu) {c : ℝ}
    (hc : 0 < c) : IsKuhnTuckerTriple X f g x (c • lam) (c • mu) := by
  refine ⟨h.mem_ineqFeasibleSet, fun i ↦ mul_nonneg hc.le (h.lam_nonneg i), ?_,
    fun j ↦ mul_nonneg hc.le (h.mu_nonneg j),
    fun j ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, h.compl_slackness j, mul_zero], ?_⟩
  · intro hzero
    obtain ⟨i₀, hi₀⟩ := h.exists_lam_pos
    have hci : c * lam i₀ = 0 := congr_fun hzero i₀
    linarith [mul_pos hc hi₀]
  · have hstat : c • ((∑ i, lam i • fderiv ℝ (fun y ↦ f y i) x) +
        (∑ j, mu j • fderiv ℝ (fun y ↦ g y j) x)) = 0 := by rw [h.stationarity, smul_zero]
    simpa only [smul_add, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul] using hstat

/-- Normalization of any Kuhn–Tucker triple `(x, lam, mu)` to unit-sum objective weights
`((∑ i, lam i)⁻¹ • lam)` alongside rescaled constraint multipliers `((∑ i, lam i)⁻¹ • mu)`. -/
theorem IsKuhnTuckerTriple.normalize {X : Set E} {f : E → ι → ℝ} {g : E → κ → ℝ}
    {x : E} {lam : ι → ℝ} {mu : κ → ℝ} (h : IsKuhnTuckerTriple X f g x lam mu) :
    ∑ i, ((∑ k, lam k)⁻¹ • lam) i = 1 ∧
      IsKuhnTuckerTriple X f g x ((∑ k, lam k)⁻¹ • lam) ((∑ k, lam k)⁻¹ • mu) := by
  obtain ⟨i₀, hi₀⟩ := h.exists_lam_pos
  have hsum_pos : 0 < ∑ k, lam k :=
    lt_of_lt_of_le hi₀ (Finset.single_le_sum (fun k _ ↦ h.lam_nonneg k) (Finset.mem_univ i₀))
  refine ⟨?_, h.smul_pos (inv_pos.mpr hsum_pos)⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hsum_pos.ne']

/-- Equivalence between the full-index stationarity sum and the active-constraint filtered sum
`∑ j ∈ Finset.univ.filter (fun j ↦ g x j = 0), mu j • fderiv ℝ (fun y ↦ g y j) x` in
`IsKuhnTuckerTriple`. -/
theorem isKuhnTuckerTriple_iff_active_sum {X : Set E} {f : E → ι → ℝ} {g : E → κ → ℝ} {x : E}
    [DecidablePred fun j : κ ↦ g x j = 0] {lam : ι → ℝ} {mu : κ → ℝ} :
    IsKuhnTuckerTriple X f g x lam mu ↔
      x ∈ ineqFeasibleSet X g ∧ (∀ i, 0 ≤ lam i) ∧ lam ≠ 0 ∧ (∀ j, 0 ≤ mu j) ∧
        (∀ j, mu j * g x j = 0) ∧
        (∑ i, lam i • fderiv ℝ (fun y ↦ f y i) x) +
          (∑ j ∈ Finset.univ.filter (fun j ↦ g x j = 0),
            mu j • fderiv ℝ (fun y ↦ g y j) x) = 0 := by
  rw [isKuhnTuckerTriple_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun hcompl ↦ ?_
  rw [sum_filter_active_eq_sum g x mu (fun j ↦ fderiv ℝ (fun y ↦ g y j) x) hcompl]

/-- **Multiobjective Kuhn–Tucker first-order necessity under the Abadie constraint qualification**:
if `xBar` is locally weakly Pareto efficient for `f` on `ineqFeasibleSet X g`, every objective
coordinate `f · i` is Fréchet differentiable at `xBar`, and `HasAbadieCQ X g xBar` holds, then
there exist probability multipliers `lam : ι → ℝ` (`∑ i, lam i = 1`) and nonnegative inequality
multipliers `mu : κ → ℝ` forming a Kuhn–Tucker triple `IsKuhnTuckerTriple X f g xBar lam mu`. -/
theorem exists_isKuhnTuckerTriple_of_isLocallyWeaklyEfficient_hasAbadieCQ [Nonempty ι]
    {X : Set E} {f : E → ι → ℝ} {g : E → κ → ℝ} {xBar : E}
    (hloc : IsLocallyWeaklyEfficient (ineqFeasibleSet X g) f xBar)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) xBar)
    (hcq : HasAbadieCQ X g xBar) :
    ∃ (lam : ι → ℝ) (mu : κ → ℝ),
      ∑ i, lam i = 1 ∧ IsKuhnTuckerTriple X f g xBar lam mu := by
  classical
  obtain ⟨hxBar, N, hN, hWN⟩ := hloc
  let C : Set E := {d : E | ∀ j ∈ activeIneqSet g xBar, fderiv ℝ (fun y ↦ g y j) xBar d ≤ 0}
  have hC_conv : Convex ℝ C := by
    intro d₁ hd₁ d₂ hd₂ a b ha hb _ j hj
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hd₁ j hj))
      (mul_nonpos_of_nonneg_of_nonpos hb (hd₂ j hj))
  have hno_desc : ¬ ∃ d ∈ C, ∀ i, fderiv ℝ (fun y ↦ f y i) xBar d < 0 := by
    rintro ⟨d, hdC, hd_lt⟩
    have htan : d ∈ tangentConeAt ℝ≥0 (ineqFeasibleSet X g) xBar := hcq d hdC
    rcases exists_fun_of_mem_tangentConeAt htan with ⟨α, l, hl, c, v, hv0, hvs, hcv⟩
    have hx_tendsto : Tendsto (fun n ↦ xBar + v n) l (𝓝 xBar) := by
      simpa using tendsto_const_nhds.add hv0
    have hev_N : ∀ᶠ n in l, xBar + v n ∈ N := hx_tendsto.eventually hN
    have hev_i : ∀ i : ι, ∀ᶠ n in l, f (xBar + v n) i < f xBar i := fun i ↦ by
      have hlim := ((hdiff i).hasFDerivAt.hasFDerivWithinAt (s := ineqFeasibleSet X g)).lim
        hv0 hvs hcv
      have hev_neg : ∀ᶠ n in l, (c n : ℝ) * (f (xBar + v n) i - f xBar i) < 0 := by
        simpa only [NNReal.smul_def, smul_eq_mul] using hlim.eventually (Iio_mem_nhds (hd_lt i))
      filter_upwards [hev_neg] with n hn
      by_contra hge
      push Not at hge
      have hnonneg : 0 ≤ (c n : ℝ) * (f (xBar + v n) i - f xBar i) :=
        mul_nonneg (c n).coe_nonneg (sub_nonneg.mpr hge)
      linarith
    have hev_all : ∀ᶠ n in l, ∀ i, f (xBar + v n) i < f xBar i :=
      Filter.eventually_all.mpr hev_i
    obtain ⟨n, hn_feas, hn_N, hn_lt⟩ := (hvs.and (hev_N.and hev_all)).exists
    exact hWN.not_stronglyDominates ⟨hn_feas, hn_N⟩ hn_lt
  have hconv_df : ∀ i : ι, ConvexOn ℝ C (fun d ↦ fderiv ℝ (fun y ↦ f y i) xBar d) := fun i ↦
    ⟨hC_conv, fun _ _ _ _ _ _ _ _ _ ↦ by simp only [map_add, map_smul, smul_eq_mul, le_rfl]⟩
  obtain ⟨lam, hlam_nn, hlam_sum, hlam_nonneg_C⟩ :=
    exists_nonneg_sum_one_forall_nonneg_of_forall_not_lt hC_conv hconv_df hno_desc
  have hlam_ne : lam ≠ 0 := by
    intro h0; simp [h0] at hlam_sum
  let A := {j : κ // g xBar j = 0}
  let ψ_obj : StrongDual ℝ E := ∑ i, lam i • fderiv ℝ (fun y ↦ f y i) xBar
  have hfarkas_hyp : ∀ d : E,
      (∀ j : A, (fderiv ℝ (fun y ↦ g y j.val) xBar).toLinearMap d ≤ 0) →
      (∀ k : Fin 0, (Fin.elim0 k : Module.Dual ℝ E) d = 0) →
      (-ψ_obj.toLinearMap) d ≤ 0 := by
    intro d hd_nonpos _
    have hdC : d ∈ C := fun j hj ↦ hd_nonpos ⟨j, hj⟩
    have hnonneg : 0 ≤ ψ_obj d := by
      simpa only [ψ_obj, sum_apply, smul_apply, smul_eq_mul] using hlam_nonneg_C d hdC
    simpa using hnonneg
  obtain ⟨c, hc_nn, _, hc_eq⟩ :=
    (TauCeti.forall_apply_nonpos_iff_exists_sum_smul_add_sum_smul_eq
      (fun j : A ↦ (fderiv ℝ (fun y ↦ g y j.val) xBar).toLinearMap)
      (Fin.elim0 : Fin 0 → Module.Dual ℝ E) (-ψ_obj.toLinearMap)).mp hfarkas_hyp
  let mu : κ → ℝ := fun j ↦ if h : g xBar j = 0 then c ⟨j, h⟩ else 0
  have hmu_nn : ∀ j, 0 ≤ mu j := fun j ↦ by
    dsimp only [mu]; split_ifs with h
    · exact hc_nn ⟨j, h⟩
    · exact le_rfl
  have hcompl : ∀ j, mu j * g xBar j = 0 := fun j ↦ by
    dsimp only [mu]; split_ifs with h <;> simp [h]
  have hsum_mu : ∑ j : κ, mu j • fderiv ℝ (fun y ↦ g y j) xBar = -ψ_obj := by
    rw [← sum_filter_active_eq_sum g xBar mu (fun j ↦ fderiv ℝ (fun y ↦ g y j) xBar) hcompl]
    have hsub : (∑ j ∈ Finset.univ.filter (fun j : κ ↦ g xBar j = 0),
        mu j • fderiv ℝ (fun y ↦ g y j) xBar) =
        ∑ j : A, c j • fderiv ℝ (fun y ↦ g y j.val) xBar := by
      rw [Finset.sum_subtype (Finset.univ.filter (fun j : κ ↦ g xBar j = 0))
        (p := fun j : κ ↦ g xBar j = 0) (fun _ ↦ by simp)
        (fun j ↦ mu j • fderiv ℝ (fun y ↦ g y j) xBar)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [mu, j.property]
    rw [hsub]
    ext d
    simpa using LinearMap.congr_fun hc_eq d
  have hstat : ψ_obj + ∑ j : κ, mu j • fderiv ℝ (fun y ↦ g y j) xBar = 0 := by
    rw [hsum_mu, add_neg_cancel]
  exact ⟨lam, mu, hlam_sum, hxBar, hlam_nn, hlam_ne, hmu_nn, hcompl, hstat⟩

/-- **Multiobjective Kuhn–Tucker first-order necessity under `HasKuhnTuckerCQ`**: immediate
corollary of `exists_isKuhnTuckerTriple_of_isLocallyWeaklyEfficient_hasAbadieCQ` via
`HasKuhnTuckerCQ.hasAbadieCQ`. -/
theorem exists_isKuhnTuckerTriple_of_isLocallyWeaklyEfficient_hasKuhnTuckerCQ [Nonempty ι]
    {X : Set E} {f : E → ι → ℝ} {g : E → κ → ℝ} {xBar : E}
    (hloc : IsLocallyWeaklyEfficient (ineqFeasibleSet X g) f xBar)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) xBar)
    (hcq : HasKuhnTuckerCQ X g xBar) :
    ∃ (lam : ι → ℝ) (mu : κ → ℝ),
      ∑ i, lam i = 1 ∧ IsKuhnTuckerTriple X f g xBar lam mu :=
  exists_isKuhnTuckerTriple_of_isLocallyWeaklyEfficient_hasAbadieCQ hloc hdiff hcq.hasAbadieCQ

end StationarityNormed

section StdSimplexSpecialization

variable {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]

/-- `Fin n` specialization of `exists_isKuhnTuckerTriple_of_isLocallyWeaklyEfficient_hasAbadieCQ`
producing `lam ∈ stdSimplexSet n`. -/
theorem exists_stdSimplexSet_isKuhnTuckerTriple_of_hasAbadieCQ
    {n : ℕ} [NeZero n] {X : Set E} {f : E → Fin n → ℝ} {g : E → κ → ℝ} {xBar : E}
    (hloc : IsLocallyWeaklyEfficient (ineqFeasibleSet X g) f xBar)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) xBar)
    (hcq : HasAbadieCQ X g xBar) :
    ∃ (lam : Fin n → ℝ) (mu : κ → ℝ),
      lam ∈ stdSimplexSet n ∧ IsKuhnTuckerTriple X f g xBar lam mu := by
  obtain ⟨lam, mu, hsum, hkt⟩ :=
    exists_isKuhnTuckerTriple_of_isLocallyWeaklyEfficient_hasAbadieCQ hloc hdiff hcq
  exact ⟨lam, mu, ⟨hkt.lam_nonneg, hsum⟩, hkt⟩

/-- `Fin n` specialization of
`exists_isKuhnTuckerTriple_of_isLocallyWeaklyEfficient_hasKuhnTuckerCQ` producing
`lam ∈ stdSimplexSet n`. -/
theorem exists_stdSimplexSet_isKuhnTuckerTriple_of_hasKuhnTuckerCQ
    {n : ℕ} [NeZero n] {X : Set E} {f : E → Fin n → ℝ} {g : E → κ → ℝ} {xBar : E}
    (hloc : IsLocallyWeaklyEfficient (ineqFeasibleSet X g) f xBar)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) xBar)
    (hcq : HasKuhnTuckerCQ X g xBar) :
    ∃ (lam : Fin n → ℝ) (mu : κ → ℝ),
      lam ∈ stdSimplexSet n ∧ IsKuhnTuckerTriple X f g xBar lam mu :=
  exists_stdSimplexSet_isKuhnTuckerTriple_of_hasAbadieCQ hloc hdiff hcq.hasAbadieCQ
end StdSimplexSpecialization

section StationarityInnerProduct

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ι] [Fintype κ]

/-- Hilbert-space gradient characterization of `IsKuhnTuckerTriple` (full constraint sum). -/
theorem isKuhnTuckerTriple_iff_gradient {X : Set E} {f : E → ι → ℝ} {g : E → κ → ℝ}
    {x : E} {lam : ι → ℝ} {mu : κ → ℝ} :
    IsKuhnTuckerTriple X f g x lam mu ↔
      x ∈ ineqFeasibleSet X g ∧ (∀ i, 0 ≤ lam i) ∧ lam ≠ 0 ∧ (∀ j, 0 ≤ mu j) ∧
        (∀ j, mu j * g x j = 0) ∧
        (∑ i, lam i • ∇ (fun y ↦ f y i) x) + (∑ j, mu j • ∇ (fun y ↦ g y j) x) = 0 := by
  rw [isKuhnTuckerTriple_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hmap : InnerProductSpace.toDual ℝ E
      ((∑ i, lam i • ∇ (fun y ↦ f y i) x) + (∑ j, mu j • ∇ (fun y ↦ g y j) x)) =
      (∑ i, lam i • fderiv ℝ (fun y ↦ f y i) x) +
        (∑ j, mu j • fderiv ℝ (fun y ↦ g y j) x) := by
    simp [map_add, map_sum, map_smul]
  rw [← hmap, map_eq_zero_iff _ (InnerProductSpace.toDual ℝ E).injective]

/-- Hilbert-space gradient characterization of `IsKuhnTuckerTriple` with the inequality sum
restricted to `Finset.univ.filter (fun j ↦ g x j = 0)`. -/
theorem isKuhnTuckerTriple_iff_gradient_active_sum {X : Set E} {f : E → ι → ℝ} {g : E → κ → ℝ}
    {x : E} [DecidablePred fun j : κ ↦ g x j = 0] {lam : ι → ℝ} {mu : κ → ℝ} :
    IsKuhnTuckerTriple X f g x lam mu ↔
      x ∈ ineqFeasibleSet X g ∧ (∀ i, 0 ≤ lam i) ∧ lam ≠ 0 ∧ (∀ j, 0 ≤ mu j) ∧
        (∀ j, mu j * g x j = 0) ∧
        (∑ i, lam i • ∇ (fun y ↦ f y i) x) +
          (∑ j ∈ Finset.univ.filter (fun j ↦ g x j = 0),
            mu j • ∇ (fun y ↦ g y j) x) = 0 := by
  rw [isKuhnTuckerTriple_iff_gradient]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun hcompl ↦ ?_
  rw [sum_filter_active_eq_sum g x mu (fun j ↦ ∇ (fun y ↦ g y j) x) hcompl]

end StationarityInnerProduct

end KuhnTuckerStationarity

/-! ### 4. Nonlinear Unit-Disk Witness and Cusp Sharpness Counterexample -/

section Witnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private noncomputable abbrev projE2 (i : Fin 2) : StrongDual ℝ E2 :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private noncomputable abbrev projE1 (i : Fin 1) : StrongDual ℝ E1 :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private def diskIneq (x : E2) (_ : Fin 1) : ℝ := (x 0) ^ 2 + (x 1) ^ 2 - 1

private def diskObj (x : E2) : Fin 2 → ℝ := ![x 0, (x 1) ^ 2]

private noncomputable def negE0 : E2 := WithLp.toLp 2 ![-1, 0]

private noncomputable def posE0 : E2 := WithLp.toLp 2 ![1, 0]

private lemma hasFDerivAt_diskIneq (x : E2) :
    HasFDerivAt (fun y : E2 ↦ diskIneq y 0)
      (((2 : ℝ) * x 0) • projE2 0 + ((2 : ℝ) * x 1) • projE2 1) x := by
  have h0 : HasFDerivAt (fun y : E2 ↦ (y 0) ^ 2) (((2 : ℝ) * x 0) • projE2 0) x := by
    simpa [pow_one] using (projE2 0).hasFDerivAt.pow 2
  have h1 : HasFDerivAt (fun y : E2 ↦ (y 1) ^ 2) (((2 : ℝ) * x 1) • projE2 1) x := by
    simpa [pow_one] using (projE2 1).hasFDerivAt.pow 2
  simpa [diskIneq] using (h0.add h1).sub_const (1 : ℝ)

private lemma contDiff_diskIneq : ContDiff ℝ 2 (fun y : E2 ↦ diskIneq y 0) :=
  (((projE2 0).contDiff.pow 2).add ((projE2 1).contDiff.pow 2)).sub contDiff_const

/-- On `EuclideanSpace ℝ (Fin 2)` with the nonlinear unit-disk constraint
`g_0(x) = x_0^2 + x_1^2 - 1 ≤ 0`, the boundary point `x^* = (-1, 0)` satisfies `HasKuhnTuckerCQ`
via `hasKuhnTuckerCQ_of_strictActiveDescent_c2` with strict descent direction `d_0 = (1, 0)`. -/
theorem hasKuhnTuckerCQ_unitDisk_negOne_zero :
    HasKuhnTuckerCQ Set.univ
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ fun _ : Fin 1 ↦ (x 0) ^ 2 + (x 1) ^ 2 - 1)
      (WithLp.toLp 2 ![-1, 0]) := by
  change HasKuhnTuckerCQ Set.univ diskIneq negE0
  refine hasKuhnTuckerCQ_of_strictActiveDescent_c2 isOpen_univ ?_ (fun j ↦ ?_) ?_
  · refine ⟨Set.mem_univ _, fun j ↦ ?_⟩
    fin_cases j
    norm_num [diskIneq, negE0]
  · fin_cases j
    exact contDiff_diskIneq.contDiffAt
  · refine ⟨posE0, fun j _ ↦ ?_⟩
    fin_cases j
    change (fderiv ℝ (fun y : E2 ↦ diskIneq y 0) negE0) posE0 < 0
    rw [(hasFDerivAt_diskIneq negE0).fderiv]
    norm_num [negE0, posE0, projE2]

/-- On `EuclideanSpace ℝ (Fin 2)` with unit-disk constraint `x_0^2 + x_1^2 - 1 ≤ 0` and
bi-objective map `f(x) = (x_0, x_1^2)`, the boundary point `x^* = (-1, 0)` is globally Pareto
efficient. -/
theorem isEfficient_unitDisk_kuhnTucker_witness :
    IsEfficient
      (ineqFeasibleSet Set.univ
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ fun _ : Fin 1 ↦ (x 0) ^ 2 + (x 1) ^ 2 - 1))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ![x 0, (x 1) ^ 2])
      (WithLp.toLp 2 ![-1, 0]) := by
  change IsEfficient (ineqFeasibleSet Set.univ diskIneq) diskObj negE0
  have hfeas : negE0 ∈ ineqFeasibleSet Set.univ diskIneq := by
    refine ⟨Set.mem_univ _, fun j ↦ ?_⟩
    fin_cases j; norm_num [diskIneq, negE0]
  refine isEfficient_iff_eq_of_le.mpr ⟨hfeas, fun y hy hle ↦ ?_⟩
  have hdisk : (y 0) ^ 2 + (y 1) ^ 2 - 1 ≤ 0 := hy.2 0
  have hy0_le : y 0 ≤ -1 := by simpa [diskObj, negE0] using hle 0
  have hy1_sq : (y 1) ^ 2 = 0 := by nlinarith [sq_nonneg (y 1)]
  have hy0_eq : y 0 = -1 := by nlinarith [sq_nonneg (y 1)]
  ext i; fin_cases i <;> simp [diskObj, negE0, hy0_eq, hy1_sq]

/-- At `x^* = (-1, 0)` on the unit disk in `EuclideanSpace ℝ (Fin 2)` for `f(x) = (x_0, x_1^2)` and
`g_0(x) = x_0^2 + x_1^2 - 1 ≤ 0`, the strictly positive multipliers `lam = (1/2, 1/2)` and
`mu = (1/4)` satisfy `IsKuhnTuckerTriple`. -/
theorem isKuhnTuckerTriple_unitDisk_witness :
    IsKuhnTuckerTriple Set.univ
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ![x 0, (x 1) ^ 2])
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ fun _ : Fin 1 ↦ (x 0) ^ 2 + (x 1) ^ 2 - 1)
      (WithLp.toLp 2 ![-1, 0]) ![1 / 2, 1 / 2] ![1 / 4] := by
  change IsKuhnTuckerTriple Set.univ diskObj diskIneq negE0 ![1 / 2, 1 / 2] ![1 / 4]
  have hfeas : negE0 ∈ ineqFeasibleSet Set.univ diskIneq :=
    isEfficient_unitDisk_kuhnTucker_witness.mem
  have hf0 : fderiv ℝ (fun y : E2 ↦ diskObj y 0) negE0 = projE2 0 :=
    (projE2 0).hasFDerivAt.fderiv
  have hf1 : fderiv ℝ (fun y : E2 ↦ diskObj y 1) negE0 = 0 := by
    have h : HasFDerivAt (fun y : E2 ↦ (y 1) ^ 2) (((2 : ℝ) * negE0 1) • projE2 1) negE0 := by
      simpa [pow_one] using (projE2 1).hasFDerivAt.pow 2
    simpa [diskObj, negE0] using h.fderiv
  have hg0 : fderiv ℝ (fun y : E2 ↦ diskIneq y 0) negE0 = (-2 : ℝ) • projE2 0 := by
    simpa [negE0] using (hasFDerivAt_diskIneq negE0).fderiv
  refine ⟨hfeas, fun i ↦ by fin_cases i <;> norm_num, ?_, fun j ↦ by fin_cases j; norm_num,
    fun j ↦ by fin_cases j; norm_num [diskIneq, negE0], ?_⟩
  · intro hzero
    have h0 : (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0 = 0 := congr_fun hzero 0
    norm_num at h0
  · ext v
    simp [Fin.sum_univ_two, hf0, hf1, hg0]
    ring

/-- Combined nonlinear positive witness on `EuclideanSpace ℝ (Fin 2)`: there exist a smooth
bi-objective map `f`, a nonlinear inequality constraint `g`, a feasible point `x^*` with active
constraint, and strictly positive multipliers `lam ∈ stdSimplexSet 2` and `mu` such that
`HasKuhnTuckerCQ`, global `IsEfficient`, and `IsKuhnTuckerTriple` all hold simultaneously. -/
theorem exists_hasKuhnTuckerCQ_isKuhnTuckerTriple_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ)
      (xStar : EuclideanSpace ℝ (Fin 2)) (lam : Fin 2 → ℝ) (mu : Fin 1 → ℝ),
      (0 : Fin 1) ∈ activeIneqSet g xStar ∧
      HasKuhnTuckerCQ Set.univ g xStar ∧
      IsEfficient (ineqFeasibleSet Set.univ g) f xStar ∧
      lam ∈ stdSimplexSet 2 ∧ (∀ i, 0 < lam i) ∧ 0 < mu 0 ∧
      IsKuhnTuckerTriple Set.univ f g xStar lam mu :=
  ⟨fun x ↦ ![x 0, (x 1) ^ 2], fun x _ ↦ (x 0) ^ 2 + (x 1) ^ 2 - 1,
    WithLp.toLp 2 ![-1, 0], ![1 / 2, 1 / 2], ![1 / 4],
    by norm_num [activeIneqSet],
    hasKuhnTuckerCQ_unitDisk_negOne_zero,
    isEfficient_unitDisk_kuhnTucker_witness,
    ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩,
    fun i ↦ by fin_cases i <;> norm_num,
    by norm_num,
    isKuhnTuckerTriple_unitDisk_witness⟩

private def cuspIneq (x : E1) (_ : Fin 1) : ℝ := (x 0) ^ 2

private def cuspObj (x : E1) (_ : Fin 1) : ℝ := x 0

private lemma ineqFeasibleSet_cuspIneq :
    ineqFeasibleSet Set.univ cuspIneq = {(0 : E1)} := by
  ext x
  simp only [mem_ineqFeasibleSet_iff, Set.mem_univ, true_and, mem_singleton_iff, cuspIneq]
  constructor
  · intro hx
    have hx0 : x 0 = 0 := by nlinarith [hx 0, sq_nonneg (x 0)]
    ext i; fin_cases i; simpa using hx0
  · rintro rfl j; simp

private lemma fderiv_cuspIneq_zero :
    fderiv ℝ (fun y : E1 ↦ cuspIneq y 0) 0 = 0 := by
  have h : HasFDerivAt (fun y : E1 ↦ (y 0) ^ 2) (((2 : ℝ) * (0 : E1) 0) • projE1 0) (0 : E1) := by
    simpa [pow_one] using ((projE1 0).hasFDerivAt (x := (0 : E1))).pow 2
  simpa [cuspIneq] using h.fderiv

/-- **Sharpness witness (global efficiency)**: on `EuclideanSpace ℝ (Fin 1)` with degenerate
quadratic constraint `g_0(x) = x_0^2 ≤ 0` and objective `f_0(x) = x_0`, the feasible set equals
`{0}` and `x^* = 0` is globally Pareto efficient. -/
theorem isEfficient_cusp_sharpness_fin1 :
    IsEfficient
      (ineqFeasibleSet Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ fun _ : Fin 1 ↦ (x 0) ^ 2))
      (fun (x : EuclideanSpace ℝ (Fin 1)) (_ : Fin 1) ↦ x 0) 0 := by
  change IsEfficient (ineqFeasibleSet Set.univ cuspIneq) cuspObj 0
  rw [ineqFeasibleSet_cuspIneq]
  exact isEfficient_singleton cuspObj 0

/-- **Sharpness witness (failure of `HasAbadieCQ`)**: for `g_0(x) = x_0^2 ≤ 0` on
`EuclideanSpace ℝ (Fin 1)` at `x^* = 0`, the Abadie constraint qualification fails because every
direction belongs to the linearized active cone whereas `tangentConeAt ℝ≥0 {0} 0 ⊆ {0}`. -/
theorem not_hasAbadieCQ_cusp_sharpness_fin1 :
    ¬ HasAbadieCQ Set.univ
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ fun _ : Fin 1 ↦ (x 0) ^ 2) 0 := by
  change ¬ HasAbadieCQ Set.univ cuspIneq 0
  intro hab
  let d : E1 := WithLp.toLp 2 ![1]
  have hd_lin : ∀ j ∈ activeIneqSet cuspIneq 0,
      fderiv ℝ (fun y : E1 ↦ cuspIneq y j) 0 d ≤ 0 := by
    intro j _
    fin_cases j
    change (fderiv ℝ (fun y : E1 ↦ cuspIneq y 0) 0) d ≤ 0
    rw [fderiv_cuspIneq_zero]
    simp
  have htan : d ∈ tangentConeAt ℝ≥0 {(0 : E1)} 0 := by
    rw [← ineqFeasibleSet_cuspIneq]
    exact hab d hd_lin
  have hnot_acc : ¬ AccPt (0 : E1) (𝓟 {(0 : E1)}) := by
    rw [accPt_iff_frequently, not_frequently]
    exact Eventually.of_forall fun y ⟨hne, hmem⟩ ↦ hne hmem
  have hd0 : d = 0 := tangentConeAt_subset_zero hnot_acc htan
  have h1 : d 0 = 0 := by rw [hd0]; simp
  norm_num [d] at h1

/-- **Sharpness witness (failure of `HasKuhnTuckerCQ`)**: for `g_0(x) = x_0^2 ≤ 0` on
`EuclideanSpace ℝ (Fin 1)` at `x^* = 0`, the Kuhn–Tucker constraint qualification fails. -/
theorem not_hasKuhnTuckerCQ_cusp_sharpness_fin1 :
    ¬ HasKuhnTuckerCQ Set.univ
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ fun _ : Fin 1 ↦ (x 0) ^ 2) 0 :=
  fun hkt ↦ not_hasAbadieCQ_cusp_sharpness_fin1 hkt.hasAbadieCQ

/-- **Sharpness witness (nonexistence of Kuhn–Tucker multipliers without CQ)**: for
`g_0(x) = x_0^2 ≤ 0` and `f_0(x) = x_0` on `EuclideanSpace ℝ (Fin 1)`, although `0` is globally
Pareto efficient, no multipliers `(lam, mu)` satisfy `IsKuhnTuckerTriple` at `0`. -/
theorem not_exists_isKuhnTuckerTriple_cusp_sharpness_fin1 :
    ¬ ∃ (lam mu : Fin 1 → ℝ),
      IsKuhnTuckerTriple Set.univ
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ fun _ : Fin 1 ↦ x 0)
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ fun _ : Fin 1 ↦ (x 0) ^ 2) 0 lam mu := by
  change ¬ ∃ (lam mu : Fin 1 → ℝ), IsKuhnTuckerTriple Set.univ cuspObj cuspIneq 0 lam mu
  rintro ⟨lam, mu, hkt⟩
  have hf0 : fderiv ℝ (fun y : E1 ↦ cuspObj y 0) 0 = projE1 0 :=
    (projE1 0).hasFDerivAt.fderiv
  have hstat := hkt.stationarity
  rw [Fin.sum_univ_one, Fin.sum_univ_one, hf0, fderiv_cuspIneq_zero, smul_zero, add_zero] at hstat
  have hlam0 : lam 0 = 0 := by
    have heval := DFunLike.congr_fun hstat (WithLp.toLp 2 ![1])
    simpa [projE1] using heval
  exact hkt.lam_ne_zero (funext fun i ↦ by fin_cases i; exact hlam0)

end Witnesses

end Multiobjective
