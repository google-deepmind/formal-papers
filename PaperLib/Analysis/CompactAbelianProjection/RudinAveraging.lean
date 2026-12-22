module

public import PaperLib.Analysis.BanachLocalTheory.ProjectionConstant
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.RepresentationTheory.Continuous.Subrepresentation

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous

/-!
# Rudin's Averaging Theorem and Minimal Equivariant Projections

This module formalizes Rudin's Haar-averaging theorem for bounded linear operators onto
$G$-invariant closed (complete) subspaces of Banach spaces carrying strongly continuous actions of
compact topological groups, together with the coincidence of relative and absolute projection
constants for finite-dimensional subspaces of $C(K, \mathbb{K})$ on compact spaces $K$.

Given a compact Borel group $G$ with normalized Haar probability measure `TauCeti.haarProb G`, a
Banach space $Y$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, a strongly continuous
representation $\pi \colon G \to \mathcal{L}_{\mathbb{K}}(Y, Y)$, a complete $G$-invariant subspace
$X \subseteq Y$, and any continuous linear map $Q \colon Y \to X$, the Banach–Steinhaus theorem
uniformly bounds $\|\pi(a)\|$ over $a \in G$ and promotes orbit continuity to joint continuity of
$(a, y) \mapsto \pi(a) y$. The Bochner integral
\[
  \mathbf{P}(y) = \int_G \pi_X(a^{-1})\bigl(Q(\pi(a) y)\bigr) \, \mathrm{d}(\mathrm{haarProb}\,G)(a)
\]
(`ContRepresentation.rudinAverage`) defines a $G$-equivariant continuous linear map $Y \to X$ of
operator norm at most $\|Q\| (\sup_{a \in G} \|\pi(a)\|)^2$ (and at most $\|Q\|$ when $\pi$ acts
isometrically), preserving the retraction property $Q|_X = \mathrm{id}_X$. When $\pi$ acts
isometrically and a unique $G$-equivariant retraction $P_0 \colon Y \to X$ exists, $P_0$ minimizes
the operator norm among all continuous linear retractions onto $X$, yielding
`X.relativeProjectionConstant = ‖P₀‖ₑ`.

## Main declarations

- `ContRepresentation.exists_norm_le_of_compactSpace`,
  `ContRepresentation.bddAbove_range_norm`,
  `ContRepresentation.continuous_uncurry_of_compactSpace`: Banach–Steinhaus uniform operator-norm
  boundedness and automatic joint continuity of strongly continuous representations of compact
  topological monoids/groups on Banach spaces.
- `ContRepresentation.rudinAverage`, `ContRepresentation.rudinAverage_def`,
  `ContRepresentation.rudinAverage_apply`, `ContRepresentation.coe_rudinAverage_apply`: Rudin's
  Haar-averaged continuous linear operator $Y \to_L[\mathbb{K}] X$.
- `ContRepresentation.rudinAverage_retraction`, `ContRepresentation.rudinAverage_equivariant`,
  `ContRepresentation.coe_rudinAverage_equivariant`, `ContRepresentation.norm_rudinAverage_le`,
  `ContRepresentation.norm_rudinAverage_le_of_bound`,
  `ContRepresentation.norm_rudinAverage_le_of_isometry`: retraction preservation, $G$-equivariance,
  and operator-norm bounds for `rudinAverage`.
- `ContRepresentation.norm_le_of_unique_equivariant_retraction`,
  `Submodule.relativeProjectionConstant_eq_of_unique_equivariant`: norm minimality of a unique
  $G$-equivariant retraction under an isometric action and exact evaluation
  `X.relativeProjectionConstant = ‖P₀‖ₑ`.
- `ContinuousMap.projectionConstant_submodule_eq_relativeProjectionConstant`: exact equality
  `NormedSpace.projectionConstant 𝕜 M = M.relativeProjectionConstant` for every finite-dimensional
  subspace $M \subseteq C(K, \mathbb{K})$ on a compact topological space $K$.
- `ContRepresentation.exists_nontrivial_rudinAverage_witness`,
  `ContRepresentation.exists_nontrivial_relativeProjectionConstant_eq_four_thirds`: active
  `[Nontrivial]` witnesses demonstrating equivariant symmetrization from a non-equivariant
  retraction ($\lambda = 1$ on $\ell_\infty^2(\mathbb{C})$) and exact non-unit relative projection
  constant ($\lambda = 4/3$ on the zero-sum hyperplane in $\ell_1^3(\mathbb{R})$).

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Projection constants for spaces of Dirichlet polynomials*, arXiv:2302.00231 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory Module Set TauCeti
open scoped ENNReal NNReal

namespace ContRepresentation

section UniformBoundAndJointContinuity

variable {𝕜 G Y : Type*} [NontriviallyNormedField 𝕜] [Monoid G] [TopologicalSpace G]
  [CompactSpace G] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- **Banach–Steinhaus uniform bound for strongly continuous compact actions.** If a compact
topological monoid `G` acts on a Banach space `Y` via `π : ContRepresentation 𝕜 G Y` with continuous
orbits `a ↦ π a y`, then the operator norms `‖π a‖` are uniformly bounded over `a : G`. -/
theorem exists_norm_le_of_compactSpace [CompleteSpace Y] (π : ContRepresentation 𝕜 G Y)
    (hcont : ∀ y : Y, Continuous fun a : G ↦ π a y) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a : G, ‖π a‖ ≤ M := by
  have hpoint : ∀ y : Y, ∃ C : ℝ, ∀ a : G, ‖π a y‖ ≤ C := fun y ↦ by
    obtain ⟨C, hC⟩ := (isCompact_univ.image (hcont y)).isBounded.exists_norm_le
    exact ⟨C, fun a ↦ hC (π a y) ⟨a, mem_univ a, rfl⟩⟩
  obtain ⟨M, hM⟩ := banach_steinhaus (g := fun a : G ↦ π a) hpoint
  exact ⟨max M 0, le_max_right M 0, fun a ↦ (hM a).trans (le_max_left M 0)⟩

/-- On a Banach space `Y`, the set of operator norms `{‖π a‖ | a : G}` of a strongly continuous
representation of a compact topological monoid `G` is bounded above in `ℝ`. -/
theorem bddAbove_range_norm [CompleteSpace Y] (π : ContRepresentation 𝕜 G Y)
    (hcont : ∀ y : Y, Continuous fun a : G ↦ π a y) :
    BddAbove (range fun a : G ↦ ‖π a‖) := by
  obtain ⟨M, -, hM⟩ := exists_norm_le_of_compactSpace π hcont
  exact ⟨M, by rintro _ ⟨a, rfl⟩; exact hM a⟩

omit [CompactSpace G] in
/-- **Automatic joint continuity from strong continuity and uniform boundedness.** If `‖π a‖ ≤ M`
for all `a : G` and every orbit `a ↦ π a y` is continuous, then `(a, y) ↦ π a y` is jointly
continuous on `G × Y`. -/
theorem continuous_uncurry_of_norm_le (π : ContRepresentation 𝕜 G Y)
    (hcont : ∀ y : Y, Continuous fun a : G ↦ π a y) {M : ℝ} (hM : ∀ a : G, ‖π a‖ ≤ M) :
    Continuous fun p : G × Y ↦ π p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a₀, y₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hM_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hδy_pos : 0 < ε / (2 * max M 1) := div_pos hε (mul_pos two_pos hM_pos)
  obtain ⟨U, hU_nhds, hU_dist⟩ :=
    Metric.tendsto_nhds.1 (hcont y₀).continuousAt (ε / 2) (half_pos hε) |>
      Filter.eventually_iff_exists_mem.1
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨U ×ˢ Metric.ball y₀ (ε / (2 * max M 1)),
    mem_nhds_prod_iff.2 ⟨U, hU_nhds, _, Metric.ball_mem_nhds y₀ hδy_pos, Subset.rfl⟩, ?_⟩
  rintro ⟨a, y⟩ ⟨ha, hy⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have ha' : ‖π a y₀ - π a₀ y₀‖ < ε / 2 := by
    simpa [dist_eq_norm] using hU_dist a ha
  rw [dist_eq_norm]
  have hsplit : π a y - π a₀ y₀ = π a (y - y₀) + (π a y₀ - π a₀ y₀) := by
    rw [map_sub, sub_add_sub_cancel]
  rw [hsplit]
  calc ‖π a (y - y₀) + (π a y₀ - π a₀ y₀)‖
      ≤ ‖π a (y - y₀)‖ + ‖π a y₀ - π a₀ y₀‖ := norm_add_le _ _
    _ ≤ ‖π a‖ * ‖y - y₀‖ + ‖π a y₀ - π a₀ y₀‖ := by gcongr; exact (π a).le_opNorm _
    _ ≤ max M 1 * ‖y - y₀‖ + ‖π a y₀ - π a₀ y₀‖ := by
        gcongr
        exact (hM a).trans (le_max_left M 1)
    _ < max M 1 * (ε / (2 * max M 1)) + ε / 2 := by gcongr
    _ = ε := by
        have hne : max M 1 ≠ 0 := ne_of_gt hM_pos
        field_simp [hne]
        ring

/-- **Automatic joint continuity on compact groups.** Any strongly continuous representation of a
compact topological monoid `G` on a Banach space `Y` is jointly continuous `G × Y → Y`. -/
theorem continuous_uncurry_of_compactSpace [CompleteSpace Y] (π : ContRepresentation 𝕜 G Y)
    (hcont : ∀ y : Y, Continuous fun a : G ↦ π a y) :
    Continuous fun p : G × Y ↦ π p.1 p.2 := by
  obtain ⟨M, -, hM⟩ := exists_norm_le_of_compactSpace π hcont
  exact continuous_uncurry_of_norm_le π hcont hM

end UniformBoundAndJointContinuity

/-! ### Rudin's Haar-averaged operator and averaging theorem -/

section RudinAverage

variable {𝕜 G Y : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace 𝕜 Y] [IsScalarTower ℝ 𝕜 Y]

omit [MeasurableSpace G] [BorelSpace G] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] in
/-- Continuity of the Rudin integrand `a ↦ π_X(a⁻¹)(Q(π(a) y))` on a compact group `G`. -/
theorem continuous_rudinIntegrand (π : ContRepresentation 𝕜 G Y)
    (hcont : ∀ y : Y, Continuous fun a : G ↦ π a y) (X : Submodule 𝕜 Y) [CompleteSpace X]
    (hX : ∀ a : G, ∀ x ∈ X, π a x ∈ X) (Q : Y →L[𝕜] X) (y : Y) :
    Continuous fun a : G ↦ π.subrepresentation X hX a⁻¹ (Q (π a y)) := by
  have hjointX : Continuous fun p : G × X ↦ π.subrepresentation X hX p.1 p.2 :=
    continuous_uncurry_of_compactSpace (π.subrepresentation X hX)
      (π.continuous_subrepresentation_apply hcont)
  exact hjointX.comp (continuous_inv.prodMk (Q.continuous.comp (hcont y)))

omit [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] in
/-- Integrability of the Rudin integrand `a ↦ π_X(a⁻¹)(Q(π(a) y))` against normalized Haar
probability measure `haarProb G`. -/
theorem integrable_rudinIntegrand (π : ContRepresentation 𝕜 G Y)
    (hcont : ∀ y : Y, Continuous fun a : G ↦ π a y) (X : Submodule 𝕜 Y) [CompleteSpace X]
    (hX : ∀ a : G, ∀ x ∈ X, π a x ∈ X) (Q : Y →L[𝕜] X) (y : Y) :
    Integrable (fun a : G ↦ π.subrepresentation X hX a⁻¹ (Q (π a y))) (haarProb G) :=
  integrable_continuousMap G ⟨_, continuous_rudinIntegrand π hcont X hX Q y⟩

/-- **Rudin's Haar-averaged operator.** Given a strongly continuous representation `π` of a compact
Borel group `G` on a Banach space `Y` preserving a complete subspace `X ⊆ Y` and a continuous linear
map `Q : Y →L[𝕜] X`, `π.rudinAverage hcont X hX Q : Y →L[𝕜] X` averages `a ↦ π_X(a⁻¹)(Q(π(a) y))`
against `haarProb G`. -/
noncomputable def rudinAverage [CompleteSpace Y] (π : ContRepresentation 𝕜 G Y)
    (hcont : ∀ y : Y, Continuous fun a : G ↦ π a y) (X : Submodule 𝕜 Y) [CompleteSpace X]
    (hX : ∀ a : G, ∀ x ∈ X, π a x ∈ X) (Q : Y →L[𝕜] X) : Y →L[𝕜] X :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ∫ a : G, π.subrepresentation X hX a⁻¹ (Q (π a y)) ∂haarProb G
      map_add' := fun y₁ y₂ ↦ by
        simp only [map_add]
        exact integral_add (integrable_rudinIntegrand π hcont X hX Q y₁)
          (integrable_rudinIntegrand π hcont X hX Q y₂)
      map_smul' := fun c y ↦ by
        simp only [map_smul, RingHom.id_apply]
        exact integral_smul c _ }
    (‖Q‖ * (⨆ a : G, ‖π a‖) ^ 2) fun y ↦ by
      have hbdd : BddAbove (range fun a : G ↦ ‖π a‖) := bddAbove_range_norm π hcont
      have hsup_nonneg : 0 ≤ ⨆ a : G, ‖π a‖ :=
        (norm_nonneg (π 1)).trans (le_ciSup hbdd (1 : G))
      refine (norm_integral_le_of_norm_le_const
        (C := ‖Q‖ * (⨆ a : G, ‖π a‖) ^ 2 * ‖y‖) ?_).trans ?_
      · refine Filter.Eventually.of_forall fun a ↦ ?_
        have ha_inv : ‖π a⁻¹‖ ≤ ⨆ g : G, ‖π g‖ := le_ciSup hbdd a⁻¹
        have ha : ‖π a‖ ≤ ⨆ g : G, ‖π g‖ := le_ciSup hbdd a
        have hsub : ‖π.subrepresentation X hX a⁻¹ (Q (π a y))‖ = ‖π a⁻¹ (Q (π a y) : Y)‖ := by
          rw [← Submodule.norm_coe, coe_subrepresentation_apply]
        rw [hsub]
        calc ‖π a⁻¹ (Q (π a y) : Y)‖
            ≤ ‖π a⁻¹‖ * ‖(Q (π a y) : Y)‖ := (π a⁻¹).le_opNorm _
          _ = ‖π a⁻¹‖ * ‖Q (π a y)‖ := rfl
          _ ≤ ‖π a⁻¹‖ * (‖Q‖ * ‖π a y‖) := by gcongr; exact Q.le_opNorm _
          _ ≤ ‖π a⁻¹‖ * (‖Q‖ * (‖π a‖ * ‖y‖)) := by gcongr; exact (π a).le_opNorm _
          _ ≤ (⨆ g : G, ‖π g‖) * (‖Q‖ * ((⨆ g : G, ‖π g‖) * ‖y‖)) := by gcongr
          _ = ‖Q‖ * (⨆ g : G, ‖π g‖) ^ 2 * ‖y‖ := by ring
      · simp

/-- Defining formula for `ContRepresentation.rudinAverage` as a continuous linear map. -/
theorem rudinAverage_def [CompleteSpace Y] (π : ContRepresentation 𝕜 G Y)
    (hcont : ∀ y : Y, Continuous fun a : G ↦ π a y) (X : Submodule 𝕜 Y) [CompleteSpace X]
    (hX : ∀ a : G, ∀ x ∈ X, π a x ∈ X) (Q : Y →L[𝕜] X) :
    (π.rudinAverage hcont X hX Q : Y → X) =
      fun y ↦ ∫ a : G, π.subrepresentation X hX a⁻¹ (Q (π a y)) ∂haarProb G :=
  (rfl)

/-- Pointwise evaluation of `ContRepresentation.rudinAverage` in `X`. -/
@[simp, grind =]
theorem rudinAverage_apply [CompleteSpace Y] (π : ContRepresentation 𝕜 G Y)
    (hcont : ∀ y : Y, Continuous fun a : G ↦ π a y) (X : Submodule 𝕜 Y) [CompleteSpace X]
    (hX : ∀ a : G, ∀ x ∈ X, π a x ∈ X) (Q : Y →L[𝕜] X) (y : Y) :
    π.rudinAverage hcont X hX Q y =
      ∫ a : G, π.subrepresentation X hX a⁻¹ (Q (π a y)) ∂haarProb G :=
  (rfl)

/-- Ambient-space evaluation of `ContRepresentation.rudinAverage` in `Y`. -/
@[grind =]
theorem coe_rudinAverage_apply [CompleteSpace Y] (π : ContRepresentation 𝕜 G Y)
    (hcont : ∀ y : Y, Continuous fun a : G ↦ π a y) (X : Submodule 𝕜 Y) [CompleteSpace X]
    (hX : ∀ a : G, ∀ x ∈ X, π a x ∈ X) (Q : Y →L[𝕜] X) (y : Y) :
    (π.rudinAverage hcont X hX Q y : Y) =
      ∫ a : G, π a⁻¹ (Q (π a y) : Y) ∂haarProb G := by
  have hcomm := X.subtypeL.integral_comp_comm (integrable_rudinIntegrand π hcont X hX Q y)
  rw [rudinAverage_apply, ← Submodule.subtypeL_apply, ← hcomm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  change (π.subrepresentation X hX a⁻¹ (Q (π a y)) : Y) = π a⁻¹ (Q (π a y) : Y)
  rw [coe_subrepresentation_apply]

/-- **Rudin's averaging theorem (retraction preservation).** If `Q : Y →L[𝕜] X` is a retraction onto
`X`, then its Haar average `π.rudinAverage hcont X hX Q` is also a retraction onto `X`. -/
theorem rudinAverage_retraction [CompleteSpace Y] (π : ContRepresentation 𝕜 G Y)
    (hcont : ∀ y : Y, Continuous fun a : G ↦ π a y) (X : Submodule 𝕜 Y) [CompleteSpace X]
    (hX : ∀ a : G, ∀ x ∈ X, π a x ∈ X) {Q : Y →L[𝕜] X} (hQ : ∀ x : X, Q x = x) (x : X) :
    π.rudinAverage hcont X hX Q x = x := by
  rw [rudinAverage_apply]
  have hconst : ∀ a : G, π.subrepresentation X hX a⁻¹ (Q (π a x)) = x := fun a ↦ by
    have hQax : Q (π a x) = π.subrepresentation X hX a x := by
      rw [← coe_subrepresentation_apply (hW := hX), hQ]
    rw [hQax]
    change (π.subrepresentation X hX a⁻¹ * π.subrepresentation X hX a) x = x
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  simp_rw [hconst]
  simp [integral_const]

/-- **Rudin's averaging theorem ($G$-equivariance in $X$).** For every `Q : Y →L[𝕜] X`, `b : G`,
and `y : Y`, `π.rudinAverage hcont X hX Q` intertwines `π` with `π.subrepresentation X hX`. -/
theorem rudinAverage_equivariant [CompleteSpace Y] (π : ContRepresentation 𝕜 G Y)
    (hcont : ∀ y : Y, Continuous fun a : G ↦ π a y) (X : Submodule 𝕜 Y) [CompleteSpace X]
    (hX : ∀ a : G, ∀ x ∈ X, π a x ∈ X) (Q : Y →L[𝕜] X) (b : G) (y : Y) :
    π.rudinAverage hcont X hX Q (π b y) =
      π.subrepresentation X hX b (π.rudinAverage hcont X hX Q y) := by
  rw [rudinAverage_apply, rudinAverage_apply]
  have hcomm := (π.subrepresentation X hX b).integral_comp_comm
    (integrable_rudinIntegrand π hcont X hX Q y)
  rw [← hcomm]
  have hrew : ∀ a : G,
      π.subrepresentation X hX b (π.subrepresentation X hX a⁻¹ (Q (π a y))) =
        π.subrepresentation X hX (a * b⁻¹)⁻¹ (Q (π (a * b⁻¹) (π b y))) := fun a ↦ by
    have h1 : π (a * b⁻¹) (π b y) = π a y := by
      change (π (a * b⁻¹) * π b) y = π a y
      rw [← map_mul, mul_assoc, inv_mul_cancel, mul_one]
    have h2 : π.subrepresentation X hX b * π.subrepresentation X hX a⁻¹ =
        π.subrepresentation X hX (a * b⁻¹)⁻¹ := by
      rw [← map_mul, mul_inv_rev, inv_inv]
    rw [h1]
    change (π.subrepresentation X hX b * π.subrepresentation X hX a⁻¹) (Q (π a y)) = _
    rw [h2]
  simp_rw [hrew]
  exact (integral_mul_right_eq_self
    (fun c : G ↦ π.subrepresentation X hX c⁻¹ (Q (π c (π b y)))) b⁻¹).symm

/-- **Rudin's averaging theorem ($G$-equivariance in $Y$).** Coerced into the ambient space `Y`,
`π.rudinAverage hcont X hX Q` commutes with every operator `π b`. -/
theorem coe_rudinAverage_equivariant [CompleteSpace Y] (π : ContRepresentation 𝕜 G Y)
    (hcont : ∀ y : Y, Continuous fun a : G ↦ π a y) (X : Submodule 𝕜 Y) [CompleteSpace X]
    (hX : ∀ a : G, ∀ x ∈ X, π a x ∈ X) (Q : Y →L[𝕜] X) (b : G) (y : Y) :
    (π.rudinAverage hcont X hX Q (π b y) : Y) =
      π b (π.rudinAverage hcont X hX Q y) := by
  rw [rudinAverage_equivariant, coe_subrepresentation_apply]

/-- **Rudin's averaging theorem (general operator-norm bound).** The operator norm of
`π.rudinAverage hcont X hX Q` is at most `‖Q‖ * (⨆ a : G, ‖π a‖) ^ 2`. -/
theorem norm_rudinAverage_le [CompleteSpace Y] (π : ContRepresentation 𝕜 G Y)
    (hcont : ∀ y : Y, Continuous fun a : G ↦ π a y) (X : Submodule 𝕜 Y) [CompleteSpace X]
    (hX : ∀ a : G, ∀ x ∈ X, π a x ∈ X) (Q : Y →L[𝕜] X) :
    ‖π.rudinAverage hcont X hX Q‖ ≤ ‖Q‖ * (⨆ a : G, ‖π a‖) ^ 2 := by
  have hbdd : BddAbove (range fun a : G ↦ ‖π a‖) := bddAbove_range_norm π hcont
  have hsup_nonneg : 0 ≤ ⨆ a : G, ‖π a‖ :=
    (norm_nonneg (π 1)).trans (le_ciSup hbdd (1 : G))
  exact LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg Q) (sq_nonneg _)) _

/-- Explicit uniform-bound form of `norm_rudinAverage_le`: if `‖π a‖ ≤ M` for all `a : G`, then
`‖π.rudinAverage hcont X hX Q‖ ≤ ‖Q‖ * M ^ 2`. -/
theorem norm_rudinAverage_le_of_bound [CompleteSpace Y] (π : ContRepresentation 𝕜 G Y)
    (hcont : ∀ y : Y, Continuous fun a : G ↦ π a y) (X : Submodule 𝕜 Y) [CompleteSpace X]
    (hX : ∀ a : G, ∀ x ∈ X, π a x ∈ X) (Q : Y →L[𝕜] X) {M : ℝ}
    (hM : ∀ a : G, ‖π a‖ ≤ M) :
    ‖π.rudinAverage hcont X hX Q‖ ≤ ‖Q‖ * M ^ 2 := by
  have hbdd : BddAbove (range fun a : G ↦ ‖π a‖) := bddAbove_range_norm π hcont
  have hsup_nonneg : 0 ≤ ⨆ a : G, ‖π a‖ :=
    (norm_nonneg (π 1)).trans (le_ciSup hbdd (1 : G))
  have hsup_le : (⨆ a : G, ‖π a‖) ≤ M := ciSup_le hM
  refine (norm_rudinAverage_le π hcont X hX Q).trans ?_
  gcongr

/-- **Rudin's averaging theorem (isometric action bound).** When `G` acts by linear isometries on
`Y`, Haar averaging does not increase the operator norm: `‖π.rudinAverage hcont X hX Q‖ ≤ ‖Q‖`. -/
theorem norm_rudinAverage_le_of_isometry [CompleteSpace Y] (π : ContRepresentation 𝕜 G Y)
    (hcont : ∀ y : Y, Continuous fun a : G ↦ π a y) (X : Submodule 𝕜 Y) [CompleteSpace X]
    (hX : ∀ a : G, ∀ x ∈ X, π a x ∈ X) (Q : Y →L[𝕜] X)
    (hiso : ∀ (a : G) (y : Y), ‖π a y‖ = ‖y‖) :
    ‖π.rudinAverage hcont X hX Q‖ ≤ ‖Q‖ := by
  refine (π.rudinAverage hcont X hX Q).opNorm_le_bound (norm_nonneg Q) fun y ↦ ?_
  rw [rudinAverage_apply]
  refine (norm_integral_le_of_norm_le_const (C := ‖Q‖ * ‖y‖) ?_).trans (by simp)
  refine Filter.Eventually.of_forall fun a ↦ ?_
  rw [← Submodule.norm_coe, coe_subrepresentation_apply, hiso a⁻¹, Submodule.norm_coe]
  calc ‖Q (π a y)‖ ≤ ‖Q‖ * ‖π a y‖ := Q.le_opNorm _
    _ = ‖Q‖ * ‖y‖ := by rw [hiso a]

end RudinAverage

section MinimalEquivariantProjection

variable {𝕜 G Y : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

/-- **Minimality of a unique equivariant projection under an isometric action.** If `G` acts
strongly continuously and isometrically on a Banach space `Y` preserving a complete subspace `X`,
and `P₀ : Y →L[𝕜] X` is the unique `G`-equivariant retraction onto `X`, then `‖P₀‖ ≤ ‖Q‖` for every
continuous linear retraction `Q : Y →L[𝕜] X`. -/
theorem norm_le_of_unique_equivariant_retraction (π : ContRepresentation 𝕜 G Y)
    (hcont : ∀ y : Y, Continuous fun a : G ↦ π a y)
    (hiso : ∀ (a : G) (y : Y), ‖π a y‖ = ‖y‖) (X : Submodule 𝕜 Y) [CompleteSpace X]
    (hX : ∀ a : G, ∀ x ∈ X, π a x ∈ X) (P₀ : Y →L[𝕜] X)
    (huniq : ∀ P : Y →L[𝕜] X, (∀ x : X, P x = x) →
      (∀ (a : G) (y : Y), (P (π a y) : Y) = π a (P y)) → P = P₀)
    (Q : Y →L[𝕜] X) (hQ : ∀ x : X, Q x = x) :
    ‖P₀‖ ≤ ‖Q‖ := by
  let : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ 𝕜 Y
  have : IsScalarTower ℝ 𝕜 Y := IsScalarTower.restrictScalars ℝ 𝕜 Y
  have heq : π.rudinAverage hcont X hX Q = P₀ :=
    huniq (π.rudinAverage hcont X hX Q)
      (π.rudinAverage_retraction hcont X hX hQ)
      (π.coe_rudinAverage_equivariant hcont X hX Q)
  rw [← heq]
  exact π.norm_rudinAverage_le_of_isometry hcont X hX Q hiso

end MinimalEquivariantProjection

end ContRepresentation

namespace Submodule

/-- **Rudin's averaging theorem for relative projection constants.** Suppose a compact Borel group
`G` acts strongly continuously and isometrically via `π : ContRepresentation 𝕜 G Y` on a Banach
space `Y` preserving a complete subspace `X`, and `P₀ : Y →L[𝕜] X` is the unique `G`-equivariant
continuous linear retraction onto `X`. Then `X.relativeProjectionConstant = ‖P₀‖ₑ`. -/
theorem relativeProjectionConstant_eq_of_unique_equivariant {𝕜 G Y : Type*} [RCLike 𝕜]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (π : ContRepresentation 𝕜 G Y) (hcont : ∀ y : Y, Continuous fun a : G ↦ π a y)
    (hiso : ∀ (a : G) (y : Y), ‖π a y‖ = ‖y‖) (X : Submodule 𝕜 Y) [CompleteSpace X]
    (hX : ∀ a : G, ∀ x ∈ X, π a x ∈ X) (P₀ : Y →L[𝕜] X) (hP₀_ret : ∀ x : X, P₀ x = x)
    (huniq : ∀ P : Y →L[𝕜] X, (∀ x : X, P x = x) →
      (∀ (a : G) (y : Y), (P (π a y) : Y) = π a (P y)) → P = P₀) :
    X.relativeProjectionConstant = ‖P₀‖ₑ := by
  refine le_antisymm (X.relativeProjectionConstant_le_of_retraction P₀ hP₀_ret) ?_
  rw [X.le_relativeProjectionConstant_iff]
  intro Q hQ
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal
    (π.norm_le_of_unique_equivariant_retraction hcont hiso X hX P₀ huniq Q hQ)

end Submodule

/-! ### Coincidence of relative and absolute projection constants in $C(K, \mathbb{K})$ -/

namespace ContinuousMap

universe u v

/-- **Coincidence of absolute and relative projection constants for finite-dimensional subspaces of
$C(K, \mathbb{K})$.** For any compact topological space `K`, `𝕜` satisfying `[RCLike 𝕜]`, and any
finite-dimensional `𝕜`-linear subspace `M ⊆ C(K, 𝕜)`, the absolute projection constant of `M`
equals its relative projection constant inside `C(K, 𝕜)`. -/
theorem projectionConstant_submodule_eq_relativeProjectionConstant {𝕜 : Type u} {K : Type v}
    [RCLike 𝕜] [TopologicalSpace K] [CompactSpace K]
    (M : Submodule 𝕜 C(K, 𝕜)) [FiniteDimensional 𝕜 M] :
    NormedSpace.projectionConstant 𝕜 M = M.relativeProjectionConstant := by
  classical
  refine le_antisymm ?_ M.relativeProjectionConstant_le_projectionConstant
  rcases subsingleton_or_nontrivial M with hsub | hM_nontriv
  · rw [NormedSpace.projectionConstant_subsingleton]
    exact bot_le
  have : Nonempty K := by
    by_contra! hK
    have : Subsingleton C(K, 𝕜) := ⟨fun f g ↦ ext fun x ↦ (hK.false x).elim⟩
    have : Subsingleton M := Subtype.coe_injective.subsingleton
    exact not_subsingleton M this
  rw [NormedSpace.projectionConstant_le_iff]
  intro Z _ _ j
  rw [M.relativeProjectionConstant_def]
  refine le_iInf fun ⟨P, hP⟩ ↦ ?_
  have hP_one : 1 ≤ ‖P‖ := by
    obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
    have hm₀_pos : 0 < ‖m₀‖ := norm_pos_iff.2 hm₀
    have hPm₀ : ‖m₀‖ ≤ ‖P‖ * ‖m₀‖ := by
      calc ‖m₀‖ = ‖P m₀‖ := by rw [hP m₀]
        _ ≤ ‖P‖ * ‖m₀‖ := P.le_opNorm m₀
    exact (le_mul_iff_one_le_left hm₀_pos).1 hPm₀
  have hP_pos : 0 < ‖P‖ := zero_lt_one.trans_le hP_one
  rw [← ofReal_norm]
  -- Bound `(range j).relativeProjectionConstant ≤ ofReal ((1 + ε) * ‖P‖)` for every `ε > 0`.
  have h_eps : ∀ ε : ℝ, 0 < ε →
      (LinearMap.range j.toLinearMap).relativeProjectionConstant ≤
        ENNReal.ofReal ((1 + ε) * ‖P‖) := by
    intro ε hε
    let d := finrank 𝕜 M
    let b : Module.Basis (Fin d) 𝕜 M := finBasis 𝕜 M
    let c : Fin d → (M →L[𝕜] 𝕜) := fun i ↦ (b.coord i).toContinuousLinearMap
    let B : ℝ := 1 + ∑ i : Fin d, ‖c i‖
    have hB_pos : 0 < B := by
      have : 0 ≤ ∑ i : Fin d, ‖c i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
      linarith
    have hsum_coord : ∀ m : M, ∑ i : Fin d, ‖b.coord i m‖ ≤ B * ‖m‖ := fun m ↦ by
      calc ∑ i : Fin d, ‖b.coord i m‖
          = ∑ i : Fin d, ‖c i m‖ := rfl
        _ ≤ ∑ i : Fin d, ‖c i‖ * ‖m‖ := Finset.sum_le_sum fun i _ ↦ (c i).le_opNorm m
        _ = (∑ i : Fin d, ‖c i‖) * ‖m‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ B * ‖m‖ := by
            gcongr
            dsimp [B]
            linarith
    let η : ℝ := ε / (1 + ε)
    have hη_pos : 0 < η := div_pos hε (by linarith)
    have hη_lt_one : η < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have h_inv_η : (1 - η)⁻¹ = 1 + ε := by
      have h1 : 1 - η = 1 / (1 + ε) := by
        dsimp [η]
        field_simp
        ring
      rw [h1, one_div, inv_inv]
    let δ : ℝ := η / (‖P‖ * B)
    have hδ_pos : 0 < δ := div_pos hη_pos (mul_pos hP_pos hB_pos)
    have hη_eq : ‖P‖ * (δ * B) = η := by
      dsimp [δ]
      field_simp [ne_of_gt hP_pos, ne_of_gt hB_pos]
    -- Continuous pseudometric `ρ x y = ∑ i : Fin d, ‖(b i) x - (b i) y‖`.
    let ρ : K → K → ℝ := fun x y ↦ ∑ i : Fin d, ‖(b i : C(K, 𝕜)) x - (b i : C(K, 𝕜)) y‖
    have hρ_cont : ∀ x : K, Continuous (ρ x) := fun x ↦ by
      change Continuous (fun y ↦ ∑ i ∈ (Finset.univ : Finset (Fin d)),
        ‖(b i : C(K, 𝕜)) x - (b i : C(K, 𝕜)) y‖)
      refine Finset.induction_on (Finset.univ : Finset (Fin d))
        (by simpa using continuous_const) fun i s hi ih ↦ ?_
      simp_rw [Finset.sum_insert hi]
      exact ((continuous_const.sub (b i : C(K, 𝕜)).continuous).norm).add ih
    have hρ_self : ∀ x : K, ρ x x = 0 := fun x ↦ by simp [ρ]
    have hρ_coord : ∀ (x y : K) (i : Fin d), ‖(b i : C(K, 𝕜)) x - (b i : C(K, 𝕜)) y‖ ≤ ρ x y :=
      fun x y i ↦ Finset.single_le_sum
        (f := fun j : Fin d ↦ ‖(b j : C(K, 𝕜)) x - (b j : C(K, 𝕜)) y‖)
        (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
    -- Finite subcover of `K` by `{y | ρ x y < δ}`.
    have hopen : ∀ x : K, IsOpen {y : K | ρ x y < δ} := fun x ↦
      isOpen_lt (hρ_cont x) continuous_const
    have hcover : (univ : Set K) ⊆ ⋃ x : K, {y : K | ρ x y < δ} := fun y _ ↦
      mem_iUnion.2 ⟨y, by simp [hρ_self, hδ_pos]⟩
    obtain ⟨F, hF_cover⟩ := isCompact_univ.elim_finite_subcover _ hopen hcover
    have : Nonempty F := by
      obtain ⟨y₀⟩ := ‹Nonempty K›
      obtain ⟨x, hxF, -⟩ : ∃ x ∈ F, ρ x y₀ < δ := by
        simpa using hF_cover (mem_univ y₀)
      exact ⟨⟨x, hxF⟩⟩
    -- Continuous partition of unity `ψ x y = max 0 (δ - ρ x y) / ∑_{x' ∈ F} max 0 (δ - ρ x' y)`.
    let w : K → K → ℝ := fun x y ↦ max 0 (δ - ρ x y)
    have hw_cont : ∀ x : K, Continuous (w x) := fun x ↦
      continuous_const.max (continuous_const.sub (hρ_cont x))
    have hw_nonneg : ∀ x y : K, 0 ≤ w x y := fun _ _ ↦ le_max_left _ _
    let W₀ : K → ℝ := fun y ↦ ∑ x ∈ F, w x y
    have hW₀_cont : Continuous W₀ := by
      change Continuous (fun y ↦ ∑ x ∈ F, w x y)
      refine Finset.induction_on F (by simpa using continuous_const) fun x s hx ih ↦ ?_
      simp_rw [Finset.sum_insert hx]
      exact (hw_cont x).add ih
    have hW₀_pos : ∀ y : K, 0 < W₀ y := fun y ↦ by
      obtain ⟨x, hxF, hxδ⟩ : ∃ x ∈ F, ρ x y < δ := by
        simpa using hF_cover (mem_univ y)
      have hwx : 0 < w x y := lt_max_of_lt_right (sub_pos.2 hxδ)
      exact lt_of_lt_of_le hwx (Finset.single_le_sum (fun x' _ ↦ hw_nonneg x' y) hxF)
    let ψ : F → C(K, ℝ) := fun x ↦
      ⟨fun y ↦ w x y / W₀ y, (hw_cont x).div hW₀_cont fun y ↦ ne_of_gt (hW₀_pos y)⟩
    have hψ_nonneg : ∀ (x : F) (y : K), 0 ≤ ψ x y := fun x y ↦
      div_nonneg (hw_nonneg x y) (hW₀_pos y).le
    have hψ_sum : ∀ y : K, ∑ x : F, ψ x y = 1 := fun y ↦ by
      have hsum_coe : (∑ x : F, w x y) = W₀ y := Finset.sum_coe_sort F (fun x ↦ w x y)
      change ∑ x : F, w x y / W₀ y = 1
      rw [← Finset.sum_div, hsum_coe, div_self (ne_of_gt (hW₀_pos y))]
    have hψ_supp : ∀ (x : F) (y : K), ψ x y ≠ 0 → ρ x y ≤ δ := fun x y hne ↦ by
      have hw_ne : w x y ≠ 0 := fun hw0 ↦ hne (by change w x y / W₀ y = 0; simp [hw0])
      have hw_gt : 0 < max 0 (δ - ρ x y) := lt_of_le_of_ne (hw_nonneg x y) hw_ne.symm
      have hlt : 0 < δ - ρ x y := by
        rcases max_choice 0 (δ - ρ x y) with h0 | h1
        · rw [h0] at hw_gt; exact (lt_irrefl 0 hw_gt).elim
        · rwa [h1] at hw_gt
      linarith
    -- Sampling operator `S : C(K, 𝕜) →L[𝕜] PiLp ∞ (fun _ : F ↦ 𝕜)` of norm `≤ 1`.
    let E_top := PiLp ∞ (fun _ : F ↦ 𝕜)
    let S : C(K, 𝕜) →L[𝕜] E_top :=
      LinearMap.mkContinuous
        { toFun := fun f ↦ WithLp.toLp ∞ (fun x : F ↦ f x)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        1 fun f ↦ by
          rw [one_mul, PiLp.norm_eq_ciSup]
          exact ciSup_le fun x ↦ f.norm_coe_le_norm x
    have hS_norm : ‖S‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    -- Interpolation operator `L : E_top →L[𝕜] C(K, 𝕜)` of norm `≤ 1`.
    let L : E_top →L[𝕜] C(K, 𝕜) :=
      LinearMap.mkContinuous
        { toFun := fun u ↦
            ⟨fun y ↦ ∑ x : F, (ψ x y : 𝕜) * u.ofLp x, by
              refine Finset.induction_on (Finset.univ : Finset F)
                (by simpa using continuous_const) fun x s hx ih ↦ ?_
              simp_rw [Finset.sum_insert hx]
              exact ((RCLike.continuous_ofReal.comp (ψ x).continuous).mul continuous_const).add ih⟩
          map_add' := fun u₁ u₂ ↦ by
            ext y
            change ∑ x : F, (ψ x y : 𝕜) * (u₁.ofLp x + u₂.ofLp x) =
              ∑ x : F, (ψ x y : 𝕜) * u₁.ofLp x + ∑ x : F, (ψ x y : 𝕜) * u₂.ofLp x
            simp_rw [mul_add, Finset.sum_add_distrib]
          map_smul' := fun r u ↦ by
            ext y
            simp only [ContinuousMap.coe_mk, RingHom.id_apply, smul_apply,
              smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            change (ψ x y : 𝕜) * (r * u.ofLp x) = r * ((ψ x y : 𝕜) * u.ofLp x)
            ring }
        1 fun u ↦ by
          rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg u)]
          intro y
          calc ‖∑ x : F, (ψ x y : 𝕜) * u.ofLp x‖
              ≤ ∑ x : F, ‖(ψ x y : 𝕜) * u.ofLp x‖ := norm_sum_le _ _
            _ = ∑ x : F, ψ x y * ‖u.ofLp x‖ := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hψ_nonneg x y)]
            _ ≤ ∑ x : F, ψ x y * ‖u‖ := by
                refine Finset.sum_le_sum fun x _ ↦ ?_
                exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u x) (hψ_nonneg x y)
            _ = (∑ x : F, ψ x y) * ‖u‖ := (Finset.sum_mul _ _ _).symm
            _ = ‖u‖ := by rw [hψ_sum y, one_mul]
    have hL_norm : ‖L‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    -- Approximation error `‖L (S m) - m‖ ≤ δ * B * ‖m‖` on `M`.
    have hLS_approx : ∀ m : M, ‖L (S m) - (m : C(K, 𝕜))‖ ≤ δ * B * ‖m‖ := fun m ↦ by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro y
      have hm_exp : (m : C(K, 𝕜)) = ∑ i : Fin d, b.coord i m • (b i : C(K, 𝕜)) := by
        have h := congrArg M.subtype (b.sum_repr m).symm
        rw [map_sum] at h
        refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [M.subtype.map_smul, Basis.coord_apply]
        rfl
      have hdiff_pt : ∀ x : F, ψ x y ≠ 0 →
          ‖(m : C(K, 𝕜)) x - (m : C(K, 𝕜)) y‖ ≤ δ * B * ‖m‖ := fun x hne ↦ by
        have hρ_le : ρ x y ≤ δ := hψ_supp x y hne
        have hval : (m : C(K, 𝕜)) x - (m : C(K, 𝕜)) y =
            ∑ i : Fin d, b.coord i m * ((b i : C(K, 𝕜)) x - (b i : C(K, 𝕜)) y) := by
          conv_lhs => rw [hm_exp]
          simp [Finset.sum_sub_distrib, mul_sub]
        rw [hval]
        calc ‖∑ i : Fin d, b.coord i m * ((b i : C(K, 𝕜)) x - (b i : C(K, 𝕜)) y)‖
            ≤ ∑ i : Fin d, ‖b.coord i m * ((b i : C(K, 𝕜)) x - (b i : C(K, 𝕜)) y)‖ :=
              norm_sum_le _ _
          _ = ∑ i : Fin d, ‖b.coord i m‖ * ‖(b i : C(K, 𝕜)) x - (b i : C(K, 𝕜)) y‖ := by
              simp_rw [norm_mul]
          _ ≤ ∑ i : Fin d, ‖b.coord i m‖ * δ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact mul_le_mul_of_nonneg_left ((hρ_coord x y i).trans hρ_le) (norm_nonneg _)
          _ = (∑ i : Fin d, ‖b.coord i m‖) * δ := (Finset.sum_mul _ _ _).symm
          _ ≤ (B * ‖m‖) * δ := mul_le_mul_of_nonneg_right (hsum_coord m) hδ_pos.le
          _ = δ * B * ‖m‖ := by ring
      have hsum1 : (m : C(K, 𝕜)) y = ∑ x : F, (ψ x y : 𝕜) * (m : C(K, 𝕜)) y := by
        rw [← Finset.sum_mul, ← RCLike.ofReal_sum, hψ_sum y, RCLike.ofReal_one, one_mul]
      have hLSm : (L (S m) - (m : C(K, 𝕜))) y =
          ∑ x : F, (ψ x y : 𝕜) * ((m : C(K, 𝕜)) x - (m : C(K, 𝕜)) y) := by
        change (∑ x : F, (ψ x y : 𝕜) * (m : C(K, 𝕜)) x) - (m : C(K, 𝕜)) y = _
        conv_lhs => rhs; rw [hsum1]
        rw [← Finset.sum_sub_distrib]
        simp_rw [mul_sub]
      rw [hLSm]
      calc ‖∑ x : F, (ψ x y : 𝕜) * ((m : C(K, 𝕜)) x - (m : C(K, 𝕜)) y)‖
          ≤ ∑ x : F, ‖(ψ x y : 𝕜) * ((m : C(K, 𝕜)) x - (m : C(K, 𝕜)) y)‖ := norm_sum_le _ _
        _ ≤ ∑ x : F, ψ x y * (δ * B * ‖m‖) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            by_cases h0 : ψ x y = 0
            · simp [h0]
            · rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hψ_nonneg x y)]
              exact mul_le_mul_of_nonneg_left (hdiff_pt x h0) (hψ_nonneg x y)
        _ = (∑ x : F, ψ x y) * (δ * B * ‖m‖) := (Finset.sum_mul _ _ _).symm
        _ = δ * B * ‖m‖ := by rw [hψ_sum y, one_mul]
    -- Invert `A = P ∘L L ∘L S ∘L M.subtypeL : M →L[𝕜] M` on finite-dimensional `M`.
    let A : M →L[𝕜] M := P.comp (L.comp (S.comp M.subtypeL))
    have hA_approx : ∀ m : M, ‖A m - m‖ ≤ η * ‖m‖ := fun m ↦ by
      have hPm : P m = m := hP m
      have hAm : A m - m = P (L (S m) - (m : C(K, 𝕜))) := by
        change P (L (S m)) - m = P (L (S m) - (m : C(K, 𝕜)))
        rw [map_sub, hPm]
      rw [hAm]
      calc ‖P (L (S m) - (m : C(K, 𝕜)))‖
          ≤ ‖P‖ * ‖L (S m) - (m : C(K, 𝕜))‖ := P.le_opNorm _
        _ ≤ ‖P‖ * (δ * B * ‖m‖) := mul_le_mul_of_nonneg_left (hLS_approx m) (norm_nonneg P)
        _ = (‖P‖ * (δ * B)) * ‖m‖ := by ring
        _ = η * ‖m‖ := by rw [hη_eq]
    have hA_coerc : ∀ m : M, (1 - η) * ‖m‖ ≤ ‖A m‖ := fun m ↦ by
      have htri : ‖m‖ ≤ ‖A m‖ + ‖A m - m‖ := by
        calc ‖m‖ = ‖A m - (A m - m)‖ := by abel_nf
          _ ≤ ‖A m‖ + ‖A m - m‖ := norm_sub_le _ _
      linarith [hA_approx m]
    have h1_sub_η_pos : 0 < 1 - η := sub_pos.2 hη_lt_one
    have hA_inj : Function.Injective A.toLinearMap := fun m₁ m₂ hm ↦ by
      have h0 : A (m₁ - m₂) = 0 := by
        change A.toLinearMap (m₁ - m₂) = 0
        rw [map_sub, hm, sub_self]
      have hle : (1 - η) * ‖m₁ - m₂‖ ≤ 0 := by simpa [h0] using hA_coerc (m₁ - m₂)
      have hnorm0 : ‖m₁ - m₂‖ ≤ 0 := nonpos_of_mul_nonpos_right hle h1_sub_η_pos
      exact sub_eq_zero.1 (norm_le_zero_iff.1 hnorm0)
    let eA : M ≃L[𝕜] M :=
      (LinearEquiv.ofBijective A.toLinearMap
        ⟨hA_inj, LinearMap.surjective_of_injective hA_inj⟩).toContinuousLinearEquiv
    have heA_apply : ∀ m : M, eA m = A m := fun _ ↦ rfl
    have heA_symm_norm : ‖(eA.symm : M →L[𝕜] M)‖ ≤ 1 + ε := by
      rw [← h_inv_η]
      refine (eA.symm : M →L[𝕜] M).opNorm_le_bound (inv_nonneg.2 h1_sub_η_pos.le) fun m ↦ ?_
      have hc := hA_coerc (eA.symm m)
      have hAe : A (eA.symm m) = m := by
        rw [← heA_apply, eA.apply_symm_apply]
      rw [hAe] at hc
      exact (le_inv_mul_iff₀ h1_sub_η_pos).2 hc
    -- Extend `S ∘ e_j⁻¹ : range j →L[𝕜] E_top` to `Z →L[𝕜] E_top` with the same norm (`≤ 1`).
    let W := LinearMap.range j.toLinearMap
    let ej : M ≃ₗᵢ[𝕜] W := j.equivRange
    let S₀ : W →L[𝕜] E_top :=
      S.comp (M.subtypeL.comp ej.symm.toLinearIsometry.toContinuousLinearMap)
    have hS₀_norm : ‖S₀‖ ≤ 1 := by
      refine S₀.opNorm_le_bound zero_le_one fun w ↦ ?_
      rw [one_mul]
      calc ‖S₀ w‖ = ‖S (ej.symm w : C(K, 𝕜))‖ := rfl
        _ ≤ ‖S‖ * ‖(ej.symm w : C(K, 𝕜))‖ := S.le_opNorm _
        _ ≤ 1 * ‖(ej.symm w : C(K, 𝕜))‖ :=
            mul_le_mul_of_nonneg_right hS_norm (norm_nonneg _)
        _ = ‖ej.symm w‖ := by rw [one_mul]; rfl
        _ = ‖w‖ := ej.symm.norm_map w
    obtain ⟨S_ext, hS_ext_on, hS_ext_norm⟩ := W.exists_extension_piLp_top S₀
    -- Assemble retraction `R : Z →L[𝕜] W`.
    let R : Z →L[𝕜] W :=
      ej.toLinearIsometry.toContinuousLinearMap.comp
        ((eA.symm : M →L[𝕜] M).comp (P.comp (L.comp S_ext)))
    have hR_ret : ∀ w : W, R w = w := fun w ↦ by
      have hw : S_ext w = S (ej.symm w) := by
        rw [hS_ext_on w]
        rfl
      change ej (eA.symm (P (L (S_ext w)))) = w
      rw [hw]
      change ej (eA.symm (A (ej.symm w))) = w
      rw [← heA_apply, eA.symm_apply_apply, ej.apply_symm_apply]
    have hR_norm : ‖R‖ ≤ (1 + ε) * ‖P‖ := by
      refine R.opNorm_le_bound (by positivity) fun z ↦ ?_
      change ‖ej (eA.symm (P (L (S_ext z))))‖ ≤ (1 + ε) * ‖P‖ * ‖z‖
      rw [ej.norm_map]
      calc ‖(eA.symm : M →L[𝕜] M) (P (L (S_ext z)))‖
          ≤ ‖(eA.symm : M →L[𝕜] M)‖ * ‖P (L (S_ext z))‖ :=
            (eA.symm : M →L[𝕜] M).le_opNorm _
        _ ≤ (1 + ε) * (‖P‖ * ‖L (S_ext z)‖) := by
            gcongr
            exact P.le_opNorm _
        _ ≤ (1 + ε) * (‖P‖ * (‖L‖ * ‖S_ext z‖)) := by
            gcongr
            exact L.le_opNorm _
        _ ≤ (1 + ε) * (‖P‖ * (1 * (‖S_ext‖ * ‖z‖))) := by
            gcongr
            exact S_ext.le_opNorm _
        _ ≤ (1 + ε) * (‖P‖ * (1 * (1 * ‖z‖))) := by
            gcongr
            exact hS_ext_norm.trans_le hS₀_norm
        _ = (1 + ε) * ‖P‖ * ‖z‖ := by ring
    refine (W.relativeProjectionConstant_le_of_retraction R hR_ret).trans ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hR_norm
  -- Let `ε → 0⁺` in `ℝ≥0∞`.
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  let ε : ℝ := (δ : ℝ) / (2 * ‖P‖)
  have hδ_pos : 0 < (δ : ℝ) := NNReal.coe_pos.2 hδ
  have hε_pos : 0 < ε := div_pos hδ_pos (mul_pos two_pos hP_pos)
  refine (h_eps ε hε_pos).trans ?_
  have heq : (1 + ε) * ‖P‖ = ‖P‖ + (δ : ℝ) / 2 := by
    dsimp [ε]
    field_simp [ne_of_gt hP_pos]
  rw [heq, ENNReal.ofReal_add (norm_nonneg P) (by positivity)]
  gcongr
  calc ENNReal.ofReal ((δ : ℝ) / 2) ≤ ENNReal.ofReal (δ : ℝ) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ = (δ : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

end ContinuousMap

/-! ### Active `[Nontrivial]` witnesses for Rudin averaging -/

namespace ContRepresentation

/-- **Active `[Nontrivial]` witness for Rudin averaging (symmetrization of a non-equivariant
retraction).** On `Y = ℓ_∞^2(ℂ)` under the coordinate-swap action of `G = Multiplicative (ZMod 2)`
preserving the diagonal `1`-dimensional subspace `X = {(z, z) | z ∈ ℂ}`, the coordinate projection
`Q(z₀, z₁) = (z₀, z₀)` is a non-equivariant retraction (`∃ a y, (Q (π a y) : Y) ≠ π a (Q y)`),
whereas its Rudin Haar average is `G`-equivariant of norm `1` and witnesses
`X.relativeProjectionConstant = 1`. -/
theorem exists_nontrivial_rudinAverage_witness :
    ∃ (G Y : Type) (_ : CommGroup G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : MeasurableSpace G) (_ : BorelSpace G)
      (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : NormedSpace ℂ Y)
      (_ : IsScalarTower ℝ ℂ Y) (_ : CompleteSpace Y)
      (π : ContRepresentation ℂ G Y) (hcont : ∀ y : Y, Continuous fun a : G ↦ π a y)
      (X : Submodule ℂ Y) (_ : Nontrivial X) (_ : CompleteSpace X)
      (hX : ∀ a : G, ∀ x ∈ X, π a x ∈ X) (Q : Y →L[ℂ] X),
      (∀ x : X, Q x = x) ∧
      (∃ (a : G) (y : Y), (Q (π a y) : Y) ≠ π a (Q y)) ∧
      (∀ (a : G) (y : Y), (π.rudinAverage hcont X hX Q (π a y) : Y) =
        π a (π.rudinAverage hcont X hX Q y)) ∧
      X.relativeProjectionConstant = 1 := by
  let G := Multiplicative (ZMod 2)
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : IsTopologicalGroup G := {}
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let Y := PiLp ∞ (fun _ : ZMod 2 ↦ ℂ)
  let perm : G → _root_.Equiv.Perm (ZMod 2) := fun g ↦ _root_.Equiv.addLeft g.toAdd
  let π : ContRepresentation ℂ G Y :=
    .ofMonoidHom
      { toFun := fun g ↦
          (LinearIsometryEquiv.piLpCongrLeft ∞ ℂ ℂ
            (perm g)⁻¹).toLinearIsometry.toContinuousLinearMap
        map_one' := by
          ext y i
          change y.ofLp ((perm 1) i) = y.ofLp i
          simp [perm]
        map_mul' := fun g h ↦ by
          dsimp only [G] at g h
          ext y i
          change y.ofLp ((perm (g * h)) i) = y.ofLp ((perm h) ((perm g) i))
          dsimp only [perm]
          rw [toAdd_mul]
          simp [add_comm, add_left_comm] }
  have hcont : ∀ y : Y, Continuous fun a : G ↦ π a y := fun _ ↦ continuous_of_discreteTopology
  let d : Y := WithLp.toLp ∞ (fun _ : ZMod 2 ↦ (1 : ℂ))
  let X : Submodule ℂ Y := ℂ ∙ d
  have hd_ne : d ≠ 0 := fun h ↦ by
    have : d.ofLp 0 = 0 := congrArg (fun v : Y ↦ v.ofLp 0) h
    exact one_ne_zero this
  have hX_nontriv : Nontrivial X := ⟨0, ⟨d, Submodule.mem_span_singleton_self d⟩,
    fun h ↦ hd_ne (congrArg Subtype.val h).symm⟩
  have hX_inv : ∀ a : G, ∀ x ∈ X, π a x ∈ X := fun a x hx ↦ by
    rw [Submodule.mem_span_singleton] at hx ⊢
    obtain ⟨c, rfl⟩ := hx
    refine ⟨c, ?_⟩
    rw [map_smul]
    exact congrArg (c • ·) (by ext i; rfl)
  let Q₀ : Y →L[ℂ] Y :=
    LinearMap.mkContinuous
      { toFun := fun y ↦ y.ofLp 0 • d
        map_add' := fun y₁ y₂ ↦ by
          rw [WithLp.ofLp_add, Pi.add_apply, add_smul]
        map_smul' := fun c y ↦ by
          rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul] }
      1 fun y ↦ by
        change ‖y.ofLp 0 • d‖ ≤ 1 * ‖y‖
        rw [one_mul, norm_smul]
        have hd_norm : ‖d‖ = 1 := by
          rw [PiLp.norm_eq_ciSup]
          simp [d]
        rw [hd_norm, mul_one]
        exact PiLp.norm_apply_le y 0
  let Q : Y →L[ℂ] X := Q₀.codRestrict X fun y ↦
    Submodule.mem_span_singleton.2 ⟨y.ofLp 0, rfl⟩
  have hQ_ret : ∀ x : X, Q x = x := by
    rintro ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    apply Subtype.ext
    change (c * 1) • d = c • d
    rw [mul_one]
  have hQ_not_equiv : ∃ (a : G) (y : Y), (Q (π a y) : Y) ≠ π a (Q y) := by
    refine ⟨Multiplicative.ofAdd (1 : ZMod 2),
      WithLp.toLp ∞ (fun i : ZMod 2 ↦ if i = 0 then (1 : ℂ) else 0), ?_⟩
    intro h
    have h0 := congrArg (fun v : Y ↦ v.ofLp 0) h
    change ((if ((1 : ZMod 2) + 0) = 0 then (1 : ℂ) else 0) * 1 : ℂ) =
      (if (0 : ZMod 2) = 0 then (1 : ℂ) else 0) * 1 at h0
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rw [add_zero] at h0
    simp [h10] at h0
  have hQ_norm_le : ‖Q‖ ≤ 1 := by
    refine Q.opNorm_le_bound zero_le_one fun y ↦ ?_
    exact Q₀.le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) y
  have hX_rel : X.relativeProjectionConstant = 1 := by
    refine le_antisymm ?_ X.one_le_relativeProjectionConstant
    refine (X.relativeProjectionConstant_le_of_retraction Q hQ_ret).trans ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 hQ_norm_le
  exact ⟨G, Y, inferInstance, ‹TopologicalSpace G›, inferInstance, inferInstance,
    ‹MeasurableSpace G›, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, π, hcont, X, hX_nontriv, inferInstance, hX_inv, Q, hQ_ret,
    hQ_not_equiv, π.coe_rudinAverage_equivariant hcont X hX_inv Q, hX_rel⟩

/-- **Active `[Nontrivial]` sharpness witness for Rudin's unique-equivariant-projection theorem.**
Under the isometric cyclic coordinate shift of `G = Multiplicative (ZMod 3)` on
`Y = ℓ_1^3(ℝ)`, the `2`-dimensional zero-sum hyperplane `M = {x | ∑ i, x i = 0}` admits a unique
`G`-equivariant continuous linear retraction `P₀(x) = x - ((∑ i, x i) / 3) • (1, 1, 1)` of exact
operator norm `4 / 3`, so Rudin's averaging theorem yields the exact value
`M.relativeProjectionConstant = ENNReal.ofReal (4 / 3) > 1`. -/
theorem exists_nontrivial_relativeProjectionConstant_eq_four_thirds :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
      (M : Submodule ℝ Y) (_ : Nontrivial M),
      M.relativeProjectionConstant = ENNReal.ofReal (4 / 3) ∧
      1 < M.relativeProjectionConstant := by
  let G := Multiplicative (ZMod 3)
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : IsTopologicalGroup G := {}
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let Y := PiLp 1 (fun _ : ZMod 3 ↦ ℝ)
  let shiftEquiv : G → _root_.Equiv.Perm (ZMod 3) := fun g ↦ _root_.Equiv.addLeft g.toAdd
  let π : ContRepresentation ℝ G Y :=
    .ofMonoidHom
      { toFun := fun g ↦
          (LinearIsometryEquiv.piLpCongrLeft 1 ℝ ℝ
            (shiftEquiv g)⁻¹).toLinearIsometry.toContinuousLinearMap
        map_one' := by
          ext y i
          change y.ofLp ((shiftEquiv 1) i) = y.ofLp i
          simp [shiftEquiv]
        map_mul' := fun g h ↦ by
          dsimp only [G] at g h
          ext y i
          change y.ofLp ((shiftEquiv (g * h)) i) = y.ofLp ((shiftEquiv h) ((shiftEquiv g) i))
          dsimp only [shiftEquiv]
          rw [toAdd_mul]
          simp [add_comm, add_left_comm] }
  have hcont : ∀ y : Y, Continuous fun a : G ↦ π a y := fun _ ↦ continuous_of_discreteTopology
  have hiso : ∀ (a : G) (y : Y), ‖π a y‖ = ‖y‖ := fun a y ↦
    (LinearIsometryEquiv.piLpCongrLeft 1 ℝ ℝ (shiftEquiv a)⁻¹).norm_map y
  let φ : Y →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ i : ZMod 3, x.ofLp i
      map_add' := fun x y ↦ Finset.sum_add_distrib
      map_smul' := fun r x ↦ by
        change ∑ i : ZMod 3, r * x.ofLp i = r * ∑ i : ZMod 3, x.ofLp i
        rw [← Finset.mul_sum] }
  have hφ_inv : ∀ (g : G) (y : Y), φ (π g y) = φ y := fun g y ↦ by
    change ∑ i : ZMod 3, y.ofLp (shiftEquiv g i) = ∑ i : ZMod 3, y.ofLp i
    exact _root_.Equiv.sum_comp (shiftEquiv g) (fun i ↦ y.ofLp i)
  let M : Submodule ℝ Y := LinearMap.ker φ
  have hM_inv : ∀ g : G, ∀ x ∈ M, π g x ∈ M := fun g x hx ↦ by
    change φ (π g x) = 0
    rw [hφ_inv]
    exact hx
  let v₀ : Y := WithLp.toLp 1 (fun i : ZMod 3 ↦ if i = 0 then 1 else if i = 1 then -1 else 0)
  have hsum_zmod3 : ∀ f : ZMod 3 → ℝ, ∑ i : ZMod 3, f i = f 0 + f 1 + f 2 := fun f ↦ by
    rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      add_assoc]
  have hv₀_mem : v₀ ∈ M := by
    change ∑ i : ZMod 3, v₀.ofLp i = 0
    rw [hsum_zmod3]
    have h10 : (1 : ZMod 3) ≠ 0 := by decide
    have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    simp [v₀, h10, h20, h21]
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ by
    have : v₀.ofLp 0 = 0 := congrArg (fun v : Y ↦ v.ofLp 0) h
    simp [v₀] at this
  have hM_nontriv : Nontrivial M := ⟨0, ⟨v₀, hv₀_mem⟩,
    fun h ↦ hv₀_ne (congrArg Subtype.val h).symm⟩
  let u : Y := WithLp.toLp 1 (fun _ : ZMod 3 ↦ (1 : ℝ))
  let P₀_amb : Y →L[ℝ] Y :=
    (LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ x - (φ x / 3) • u
        map_add' := fun x y ↦ by
          ext i
          change (x.ofLp i + y.ofLp i) - (φ (x + y) / 3) * 1 =
            (x.ofLp i - (φ x / 3) * 1) + (y.ofLp i - (φ y / 3) * 1)
          rw [map_add]
          ring
        map_smul' := fun r x ↦ by
          ext i
          change r * x.ofLp i - (φ (r • x) / 3) * 1 = r * (x.ofLp i - (φ x / 3) * 1)
          rw [map_smul, smul_eq_mul]
          ring })
  let P₀ : Y →L[ℝ] M := P₀_amb.codRestrict M fun x ↦ by
    change φ (x - (φ x / 3) • u) = 0
    have hu : φ u = 3 := by
      change ∑ i : ZMod 3, (1 : ℝ) = 3
      rw [hsum_zmod3]; norm_num
    rw [map_sub, map_smul, hu, smul_eq_mul]
    ring
  have hP₀_ret : ∀ x : M, P₀ x = x := fun x ↦ by
    have hx : φ x = 0 := x.property
    apply Subtype.ext
    ext i
    change (x : Y).ofLp i - (φ x / 3) * 1 = (x : Y).ofLp i
    rw [hx]
    ring
  -- Uniqueness of `G`-equivariant retraction onto `M`.
  have huniq : ∀ P : Y →L[ℝ] M, (∀ x : M, P x = x) →
      (∀ (a : G) (y : Y), (P (π a y) : Y) = π a (P y)) → P = P₀ := by
    intro P hPret hPeq
    have hu_fixed : ∀ a : G, π a u = u := fun a ↦ by
      ext i
      change (1 : ℝ) = 1
      rfl
    have hPu_fixed : ∀ a : G, π a (P u) = (P u : Y) := fun a ↦ by
      rw [← hPeq a u, hu_fixed a]
    have hPu_const : ∀ i : ZMod 3, (P u : Y).ofLp i = (P u : Y).ofLp 0 := fun i ↦ by
      have h := congrArg (fun v : Y ↦ v.ofLp 0)
        (hPu_fixed (Multiplicative.ofAdd i))
      change (P u : Y).ofLp (i + 0) = (P u : Y).ofLp 0 at h
      simpa using h
    have hPu_sum : ∑ i : ZMod 3, (P u : Y).ofLp i = 0 := (P u).property
    rw [hsum_zmod3, hPu_const 1, hPu_const 2] at hPu_sum
    have hPu0 : (P u : Y).ofLp 0 = 0 := by linarith
    have hPu_zero : P u = 0 := by
      apply Subtype.ext
      ext i
      rw [hPu_const i, hPu0]
      rfl
    ext y i
    have hy_decomp : y = (P₀ y : Y) + (φ y / 3) • u := by
      ext j
      change y.ofLp j = (y.ofLp j - (φ y / 3) * 1) + (φ y / 3) * 1
      ring
    have hPy : P y = P₀ y := by
      conv_lhs => rw [hy_decomp]
      rw [map_add, map_smul, hPret (P₀ y), hPu_zero, smul_zero, add_zero]
    rw [hPy]
  -- Exact norm `‖P₀‖ = 4 / 3`.
  have hP₀_norm : ‖P₀‖ = 4 / 3 := by
    refine le_antisymm ?_ ?_
    · refine P₀.opNorm_le_bound (by positivity) fun x ↦ ?_
      change ‖P₀_amb x‖ ≤ 4 / 3 * ‖x‖
      rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
      simp only [Real.norm_eq_abs]
      rw [hsum_zmod3, hsum_zmod3]
      change |x.ofLp 0 - (∑ i : ZMod 3, x.ofLp i) / 3 * 1| +
          |x.ofLp 1 - (∑ i : ZMod 3, x.ofLp i) / 3 * 1| +
          |x.ofLp 2 - (∑ i : ZMod 3, x.ofLp i) / 3 * 1| ≤
        4 / 3 * (|x.ofLp 0| + |x.ofLp 1| + |x.ofLp 2|)
      rw [hsum_zmod3 (fun i ↦ x.ofLp i)]
      have h_abs : ∀ a b c : ℝ,
          |a - (a + b + c) / 3 * 1| ≤ 2 / 3 * |a| + 1 / 3 * |b| + 1 / 3 * |c| := fun a b c ↦ by
        have heq : a - (a + b + c) / 3 * 1 = (2 / 3 * a - 1 / 3 * b) - 1 / 3 * c := by ring
        rw [heq]
        have h1 : |(2 / 3 * a - 1 / 3 * b) - 1 / 3 * c| ≤
            |2 / 3 * a - 1 / 3 * b| + |1 / 3 * c| := abs_sub _ _
        have h2 : |2 / 3 * a - 1 / 3 * b| ≤ |2 / 3 * a| + |1 / 3 * b| := abs_sub _ _
        have ha : |2 / 3 * a| = 2 / 3 * |a| := by rw [abs_mul]; norm_num
        have hb : |1 / 3 * b| = 1 / 3 * |b| := by rw [abs_mul]; norm_num
        have hc : |1 / 3 * c| = 1 / 3 * |c| := by rw [abs_mul]; norm_num
        linarith
      have h0 := h_abs (x.ofLp 0) (x.ofLp 1) (x.ofLp 2)
      have h1 : |x.ofLp 1 - (x.ofLp 0 + x.ofLp 1 + x.ofLp 2) / 3 * 1| ≤
          1 / 3 * |x.ofLp 0| + 2 / 3 * |x.ofLp 1| + 1 / 3 * |x.ofLp 2| := by
        simpa [add_comm, add_left_comm, add_assoc] using h_abs (x.ofLp 1) (x.ofLp 0) (x.ofLp 2)
      have h2 : |x.ofLp 2 - (x.ofLp 0 + x.ofLp 1 + x.ofLp 2) / 3 * 1| ≤
          1 / 3 * |x.ofLp 0| + 1 / 3 * |x.ofLp 1| + 2 / 3 * |x.ofLp 2| := by
        simpa [add_comm, add_left_comm, add_assoc] using h_abs (x.ofLp 2) (x.ofLp 0) (x.ofLp 1)
      linarith
    · let e₀ : Y := WithLp.toLp 1 (fun i : ZMod 3 ↦ if i = 0 then 1 else 0)
      have h10 : (1 : ZMod 3) ≠ 0 := by decide
      have h20 : (2 : ZMod 3) ≠ 0 := by decide
      have he₀_norm : ‖e₀‖ = 1 := by
        rw [PiLp.norm_eq_of_L1, hsum_zmod3]
        simp [e₀, h10, h20]
      have hPe₀_norm : ‖P₀ e₀‖ = 4 / 3 := by
        change ‖P₀_amb e₀‖ = 4 / 3
        rw [PiLp.norm_eq_of_L1]
        simp only [Real.norm_eq_abs]
        rw [hsum_zmod3]
        change |e₀.ofLp 0 - (∑ i : ZMod 3, e₀.ofLp i) / 3 * 1| +
            |e₀.ofLp 1 - (∑ i : ZMod 3, e₀.ofLp i) / 3 * 1| +
            |e₀.ofLp 2 - (∑ i : ZMod 3, e₀.ofLp i) / 3 * 1| = 4 / 3
        rw [hsum_zmod3 (fun i ↦ e₀.ofLp i)]
        simp only [e₀, ↓reduceIte, h10, h20]
        norm_num
      have hle := P₀.le_opNorm e₀
      rwa [he₀_norm, mul_one, hPe₀_norm] at hle
  have hrel := M.relativeProjectionConstant_eq_of_unique_equivariant π hcont hiso hM_inv P₀
    hP₀_ret huniq
  rw [← ofReal_norm, hP₀_norm] at hrel
  refine ⟨Y, inferInstance, inferInstance, inferInstance, M, hM_nontriv, hrel, ?_⟩
  rw [hrel]
  exact ENNReal.one_lt_ofReal.2 (by norm_num)

end ContRepresentation
