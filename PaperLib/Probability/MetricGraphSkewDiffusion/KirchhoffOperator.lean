module

public import PaperLib.Analysis.MetricGraph.Walk
public import PaperLib.Probability.Diffusion.Generator

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Weighted Kirchhoff–Feller Operators, Green–Lagrange Symmetry, and Maximum Principle

Weighted Kirchhoff–Feller operators on metric multigraphs, Green–Lagrange integration by parts,
flux-balance and Kolmogorov cycle criteria for $L^2$-symmetry, and the Kirchhoff maximum principle.

## Main declarations

- `MetricGraph.starRadial`, `MetricGraph.halfEdgeChart`, `MetricGraph.halfEdgeProfile`,
  `MetricGraph.outwardDeriv`,
  `MetricGraph.kirchhoffFlux`, `MetricGraph.IsSkewTransmissionWeight`,
  `MetricGraph.IsPosSkewTransmissionWeight`, `MetricGraph.SatisfiesKirchhoffAt`,
  `MetricGraph.InKirchhoffDomain`, `MetricGraph.graphDiffusionOp`
- `MetricGraph.halfEdgeWeight`, `MetricGraph.compactHalfEdgeWeight`,
  `MetricGraph.edgeDirichletBilinear`, `MetricGraph.edgeGeneratorPairing`,
  `MetricGraph.green_lagrange_identity`, `MetricGraph.ker_kirchhoff_subset_iff_exists_pos_smul`,
  `MetricGraph.exists_kirchhoffDomain_asymmetric_of_not_proportional`
- `MetricGraph.Walk.fwdWeightProd`, `MetricGraph.Walk.bwdWeightProd`,
  `MetricGraph.kolmogorov_cycle_weight_prod_eq`, `MetricGraph.unitTwoBridgeGraph`,
  `MetricGraph.eq_const_on_Icc_of_deriv_eq_zero`,
  `MetricGraph.eq_affine_on_Icc_of_second_deriv_eq_zero`,
  `MetricGraph.kirchhoff_maximum_principle`, `MetricGraph.kirchhoff_harmonic_eq_const`,
  `MetricGraph.exists_kirchhoff_witnesses_nontrivial`
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory Real
open scoped ContDiff
namespace MetricGraph
variable {V BEdge Ray : Type*}
section HalfEdgeAndKirchhoff
variable (G : MetricGraph V BEdge Ray)
/-- Radial coordinate projection $\rho : G.\mathrm{Point} \to \mathbb{R}$ measuring coordinate
distance along unbounded rays (`r.1` at `.ray _ r` and `0` elsewhere). -/
def starRadial : G.Point → ℝ | .vertex _ | .edge _ _ => 0 | .ray _ r => r.val

/-- Unfolding equation for `MetricGraph.starRadial`. -/
lemma starRadial_def (x : G.Point) : G.starRadial x =
    match x with | .vertex _ | .edge _ _ => 0 | .ray _ r => r.val := by cases x <;> rfl

/-- The radial coordinate projection `G.starRadial` vanishes at every vertex. -/
@[simp, grind =] lemma starRadial_vertex (v : V) : G.starRadial (.vertex v) = 0 := rfl

/-- The radial coordinate projection `G.starRadial` vanishes on open bounded edges. -/
@[simp, grind =] lemma starRadial_edge (e : BEdge) (t : Ioo (0 : ℝ) (G.edgeLen e)) :
    G.starRadial (.edge e t) = 0 := rfl

/-- On an open ray point `.ray i r`, `G.starRadial` returns the ray coordinate `r.1`. -/
@[simp, grind =] lemma starRadial_ray (i : Ray) (r : Ioi (0 : ℝ)) :
    G.starRadial (.ray i r) = r.val := rfl

/-- On any closed ray `[0, +∞)`, `G.starRadial (G.rayMap i r) = r`. -/
@[simp, grind =] theorem starRadial_rayMap (i : Ray) {r : ℝ} (hr : 0 ≤ r) :
    G.starRadial (G.rayMap i r) = r := by
  rcases eq_or_lt_of_le hr with rfl | hp; · simp
  rw [G.rayMap_of_pos i hp, starRadial_ray]

/-- `G.starRadial` is everywhere nonnegative. -/
theorem starRadial_nonneg (x : G.Point) : 0 ≤ G.starRadial x := by
  cases x with | vertex _ | edge _ _ => exact le_rfl | ray _ r => exact r.property.le

/-- Local half-edge chart $\gamma_{v,h} : \mathbb{R} \to G.\mathrm{Point}$ along $h$. -/
noncomputable def halfEdgeChart {v : V} (h : G.IncidHalfEdge v) (s : ℝ) : G.Point := match h with
  | .outEdge e _ => G.edgeMap e s | .inEdge e _ => G.edgeMap e (G.edgeLen e - s)
  | .ray r _ => G.rayMap r s

/-- Unfolding equation for `MetricGraph.halfEdgeChart`. -/
lemma halfEdgeChart_def {v : V} (h : G.IncidHalfEdge v) (s : ℝ) : G.halfEdgeChart h s = match h with
    | .outEdge e _ => G.edgeMap e s | .inEdge e _ => G.edgeMap e (G.edgeLen e - s)
    | .ray r _ => G.rayMap r s := by cases h <;> rfl

/-- Along an outgoing bounded half-edge `e`, `G.halfEdgeChart` coincides with `G.edgeMap e`. -/
@[simp, grind =] lemma halfEdgeChart_outEdge {v : V} (e : BEdge) (he : G.src e = v) (s : ℝ) :
    G.halfEdgeChart (.outEdge e he) s = G.edgeMap e s := rfl

/-- Along an incoming bounded half-edge `e`, `G.halfEdgeChart` traverses `G.edgeMap e` backwards
from `G.edgeLen e`. -/
@[simp, grind =] lemma halfEdgeChart_inEdge {v : V} (e : BEdge) (he : G.tgt e = v) (s : ℝ) :
    G.halfEdgeChart (.inEdge e he) s = G.edgeMap e (G.edgeLen e - s) := rfl

/-- Along an attached ray `r`, `G.halfEdgeChart` coincides with `G.rayMap r`. -/
@[simp, grind =] lemma halfEdgeChart_ray {v : V} (r : Ray) (hr : G.rayOrigin r = v) (s : ℝ) :
    G.halfEdgeChart (.ray r hr) s = G.rayMap r s := rfl

/-- For nonpositive coordinate `s ≤ 0`, `G.halfEdgeChart h s` clamps to the incident vertex `v`. -/
@[simp, grind =] theorem halfEdgeChart_of_nonpos {v : V} (h : G.IncidHalfEdge v) {s : ℝ} (hs : s ≤
    0) : G.halfEdgeChart h s = .vertex v := by
  rcases h with ⟨e, he⟩ | ⟨e, he⟩ | ⟨r, hr⟩
  · rw [halfEdgeChart_outEdge, G.edgeMap_of_le_zero e hs, he]
  · rw [halfEdgeChart_inEdge, G.edgeMap_of_ge_edgeLen e (by linarith), he]
  · rw [halfEdgeChart_ray, G.rayMap_of_le_zero r hs, hr]

/-- Evaluating `G.halfEdgeChart h` at `0` yields the incident vertex `.vertex v`. -/
lemma halfEdgeChart_zero {v : V} (h : G.IncidHalfEdge v) : G.halfEdgeChart h 0 =
    .vertex v := G.halfEdgeChart_of_nonpos h le_rfl

/-- Coordinate profile $u_{v,h}(s) = u(\gamma_{v,h}(s))$ along $h \in \mathcal{H}(v)$. -/
noncomputable def halfEdgeProfile (u : G.Point → ℝ) {v : V} (h : G.IncidHalfEdge v) (s : ℝ) : ℝ := u
    (G.halfEdgeChart h s)

/-- Unfolding equation for `MetricGraph.halfEdgeProfile`. -/
lemma halfEdgeProfile_def (u : G.Point → ℝ) {v : V} (h : G.IncidHalfEdge v) : G.halfEdgeProfile u h
    = fun s ↦ u (G.halfEdgeChart h s) := rfl

/-- Pointwise evaluation of `G.halfEdgeProfile u h` at coordinate `s`. -/
@[simp, grind =] lemma halfEdgeProfile_apply (u : G.Point → ℝ) {v : V} (h : G.IncidHalfEdge v) (s :
    ℝ) : G.halfEdgeProfile u h s = u (G.halfEdgeChart h s) := rfl

/-- The half-edge profile of a constant observable `c` is the constant function `c`. -/
@[simp] lemma halfEdgeProfile_const (c : ℝ) {v : V} (h : G.IncidHalfEdge v) : G.halfEdgeProfile (fun
    _ ↦ c) h = Function.const ℝ c := rfl

/-- Outward directional derivative $\partial_h u(v) = (D^+ u_{v,h})(0)$ within $[0, +\infty)$. -/
noncomputable def outwardDeriv (u : G.Point → ℝ) {v : V} (h : G.IncidHalfEdge v) : ℝ := derivWithin
    (G.halfEdgeProfile u h) (Ici 0) 0

/-- Unfolding equation for `MetricGraph.outwardDeriv`. -/
lemma outwardDeriv_def (u : G.Point → ℝ) {v : V} (h : G.IncidHalfEdge v) : G.outwardDeriv u h =
    derivWithin (G.halfEdgeProfile u h) (Ici 0) 0 := rfl

/-- Every constant observable has zero outward derivative along any incident half-edge. -/
@[simp] lemma outwardDeriv_const (c : ℝ) {v : V} (h : G.IncidHalfEdge v) : G.outwardDeriv (fun _ ↦
    c) h = 0 := by
  rw [outwardDeriv_def, halfEdgeProfile_const, derivWithin_const]; rfl

/-- Additivity of `G.outwardDeriv` for observables whose half-edge profiles are right-differentiable
at `0` within `[0, +∞)`. -/
lemma outwardDeriv_add {u₁ u₂ : G.Point → ℝ} {v : V} {h : G.IncidHalfEdge v} (hu₁ :
    DifferentiableWithinAt ℝ (G.halfEdgeProfile u₁ h) (Ici 0) 0) (hu₂ : DifferentiableWithinAt ℝ
    (G.halfEdgeProfile u₂ h) (Ici 0) 0) : G.outwardDeriv (u₁ + u₂) h = G.outwardDeriv u₁ h +
    G.outwardDeriv u₂ h := derivWithin_add hu₁ hu₂

/-- Scalar homogeneity of `G.outwardDeriv` along any incident half-edge. -/
lemma outwardDeriv_smul (c : ℝ) (u : G.Point → ℝ) {v : V} (h : G.IncidHalfEdge v) : G.outwardDeriv
    (c • u) h = c * G.outwardDeriv u h := derivWithin_const_mul_field c

/-- Right-hand derivative formula along an outgoing bounded half-edge. -/
theorem hasDerivWithinAt_halfEdgeProfile_outEdge {u : G.Point → ℝ} {e : BEdge} {v : V} (he : G.src e
    = v) {U : ℝ → ℝ} {d : ℝ} (hU : HasDerivAt U d 0) (hu : ∀ t ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e
    t) = U t) : HasDerivWithinAt (G.halfEdgeProfile u (.outEdge e he)) d (Ici 0) 0 := by
  refine hU.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hu 0 ⟨le_rfl, G.edgeLen_nonneg e⟩)
  filter_upwards [Icc_mem_nhdsGE (G.edgeLen_pos e)] with t ht using hu t ht

/-- Outward derivative $\partial_{\mathrm{out}(e)} u(\mathrm{src}(e)) = U'(0)$. -/
theorem outwardDeriv_outEdge_eq {u : G.Point → ℝ} {e : BEdge} {v : V} (he : G.src e = v) {U : ℝ → ℝ}
    (hU : DifferentiableAt ℝ U 0) (hu : ∀ t ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e t) = U t) :
    G.outwardDeriv u (.outEdge e he) = deriv U 0 := (G.hasDerivWithinAt_halfEdgeProfile_outEdge he
    hU.hasDerivAt hu).derivWithin (uniqueDiffWithinAt_Ici 0)

/-- Right-hand derivative formula along an incoming bounded half-edge. -/
theorem hasDerivWithinAt_halfEdgeProfile_inEdge {u : G.Point → ℝ} {e : BEdge} {w : V}
    (he : G.tgt e = w) {U : ℝ → ℝ} {d : ℝ} (hU : HasDerivAt U d (G.edgeLen e))
    (hu : ∀ t ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e t) = U t) :
    HasDerivWithinAt (G.halfEdgeProfile u (.inEdge e he)) (-d) (Ici 0) 0 := by
  have hev : G.halfEdgeProfile u (.inEdge e he) =ᶠ[𝓝[≥] 0] fun s ↦ U (G.edgeLen e - s) := by
    filter_upwards [Icc_mem_nhdsGE (G.edgeLen_pos e)] with s hs
    exact hu (G.edgeLen e - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hsub : HasDerivAt (fun s : ℝ ↦ G.edgeLen e - s) (-1) 0 := ((hasDerivAt_const (0 : ℝ)
    (G.edgeLen e)).sub (hasDerivAt_id (0 : ℝ))).congr_deriv (zero_sub 1)
  have hU0 : HasDerivAt U d (G.edgeLen e - 0) := by simpa only [sub_zero] using hU
  refine ((hU0.comp 0 hsub).congr_deriv (by ring)).hasDerivWithinAt.congr_of_eventuallyEq hev ?_
  dsimp only [halfEdgeProfile_apply, halfEdgeChart_inEdge, Function.comp_apply]; rw [sub_zero]
  exact hu (G.edgeLen e) ⟨G.edgeLen_nonneg e, le_rfl⟩

/-- Outward derivative $\partial_{\mathrm{in}(e)} u(\mathrm{tgt}(e)) = -U'(\ell_e)$. -/
theorem outwardDeriv_inEdge_eq {u : G.Point → ℝ} {e : BEdge} {w : V} (he : G.tgt e = w) {U : ℝ → ℝ}
    (hU : DifferentiableAt ℝ U (G.edgeLen e)) (hu : ∀ t ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e t) = U
    t) : G.outwardDeriv u (.inEdge e he) = -deriv U (G.edgeLen e) :=
    (G.hasDerivWithinAt_halfEdgeProfile_inEdge he hU.hasDerivAt hu).derivWithin
    (uniqueDiffWithinAt_Ici 0)

/-- Right-hand derivative formula along an attached ray. -/
theorem hasDerivWithinAt_halfEdgeProfile_ray {u : G.Point → ℝ} {r : Ray} {v : V} (hr : G.rayOrigin r
    = v) {U : ℝ → ℝ} {d : ℝ} (hU : HasDerivAt U d 0) (hu : ∀ t ≥ 0, u (G.rayMap r t) = U t) :
    HasDerivWithinAt (G.halfEdgeProfile u (.ray r hr)) d (Ici 0) 0 := by
  refine hU.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hu 0 le_rfl)
  filter_upwards [self_mem_nhdsWithin] with t ht using hu t ht

/-- Outward derivative $\partial_{\mathrm{ray}(r)} u(\mathrm{orig}(r)) = U'(0)$ along a ray. -/
theorem outwardDeriv_ray_eq {u : G.Point → ℝ} {r : Ray} {v : V} (hr : G.rayOrigin r = v) {U : ℝ → ℝ}
    (hU : DifferentiableAt ℝ U 0) (hu : ∀ t ≥ 0, u (G.rayMap r t) = U t) : G.outwardDeriv u (.ray r
    hr) = deriv U 0 := (G.hasDerivWithinAt_halfEdgeProfile_ray hr hU.hasDerivAt hu).derivWithin
    (uniqueDiffWithinAt_Ici 0)

/-- Weighted Kirchhoff flux $\mathcal{K}_\alpha(u) = \sum_{h} \alpha(h)\,\partial_h u(v)$. -/
noncomputable def kirchhoffFlux {v : V} (α : G.IncidHalfEdge v → ℝ) (u : G.Point → ℝ) : ℝ := ∑ᶠ h :
    G.IncidHalfEdge v, α h * G.outwardDeriv u h

/-- Unfolding equation for `MetricGraph.kirchhoffFlux`. -/
lemma kirchhoffFlux_def {v : V} (α : G.IncidHalfEdge v → ℝ) (u : G.Point → ℝ) : G.kirchhoffFlux α u
    = ∑ᶠ h : G.IncidHalfEdge v, α h * G.outwardDeriv u h := rfl

/-- When the incident half-edge fiber at `v` is finite, `G.kirchhoffFlux α u` equals the finite sum
$\sum_{h \in \mathcal{H}(v)} \alpha(h)\,\partial_h u(v)$. -/
@[simp, grind =] theorem kirchhoffFlux_eq_sum {v : V} [Fintype (G.IncidHalfEdge v)] (α :
    G.IncidHalfEdge v → ℝ) (u : G.Point → ℝ) : G.kirchhoffFlux α u = ∑ h : G.IncidHalfEdge v, α h *
    G.outwardDeriv u h := finsum_eq_sum_of_fintype _

/-- Every constant observable has zero weighted Kirchhoff flux at any vertex. -/
@[simp] lemma kirchhoffFlux_const {v : V} (α : G.IncidHalfEdge v → ℝ) (c : ℝ) :
    G.kirchhoffFlux α (fun _ ↦ c) = 0 := by simp [kirchhoffFlux_def]

/-- Zero half-edge weights yield zero Kirchhoff flux for every observable. -/
@[simp, grind =] lemma kirchhoffFlux_zero_weights {v : V} (u : G.Point → ℝ) :
    G.kirchhoffFlux (0 : G.IncidHalfEdge v → ℝ) u = 0 := by simp [kirchhoffFlux_def]

/-- Scalar homogeneity of `G.kirchhoffFlux` in the observable `u`. -/
lemma kirchhoffFlux_smul {v : V} (α : G.IncidHalfEdge v → ℝ) (c : ℝ) (u : G.Point → ℝ) :
    G.kirchhoffFlux α (c • u) = c * G.kirchhoffFlux α u := by
  simp_rw [kirchhoffFlux_def, G.outwardDeriv_smul, ← mul_left_comm c]
  exact (mul_finsum (fun h ↦ α h * G.outwardDeriv u h) c).symm

/-- Additivity of `G.kirchhoffFlux` at a vertex with finite incident half-edge fiber when both
observables are right-differentiable along every incident half-edge. -/
lemma kirchhoffFlux_add {v : V} [Finite (G.IncidHalfEdge v)] (α : G.IncidHalfEdge v → ℝ) {u₁ u₂ :
    G.Point → ℝ} (hu₁ : ∀ h : G.IncidHalfEdge v, DifferentiableWithinAt ℝ (G.halfEdgeProfile u₁ h)
    (Ici 0) 0) (hu₂ : ∀ h : G.IncidHalfEdge v, DifferentiableWithinAt ℝ (G.halfEdgeProfile u₂ h)
    (Ici 0) 0) : G.kirchhoffFlux α (u₁ + u₂) = G.kirchhoffFlux α u₁ + G.kirchhoffFlux α u₂ := by
  cases nonempty_fintype (G.IncidHalfEdge v)
  simp_rw [G.kirchhoffFlux_eq_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun h _ ↦ by rw [G.outwardDeriv_add (hu₁ h) (hu₂ h), mul_add]

/-- Compact bounded-edge re-indexing identity over all vertices and incident half-edges. -/
theorem sum_finsum_incidHalfEdge_eq_sum_edges [Fintype V] [Fintype BEdge] [IsEmpty Ray] (Φ : (v : V)
    → G.IncidHalfEdge v → ℝ) : ∑ v : V, ∑ᶠ h : G.IncidHalfEdge v, Φ v h = ∑ e : BEdge, (Φ (G.src e)
    (.outEdge e rfl) + Φ (G.tgt e) (.inEdge e rfl)) := by
  classical
  have : Fintype Ray := Fintype.ofIsEmpty
  let eqv : (Σ v : V, G.IncidHalfEdge v) ≃ BEdge ⊕ BEdge :=
    { toFun := fun | ⟨_, .outEdge e _⟩ => .inl e | ⟨_, .inEdge e _⟩ => .inr e
                   | ⟨_, .ray r _⟩ => IsEmpty.elim inferInstance r
      invFun := fun | .inl e => ⟨G.src e, .outEdge e rfl⟩ | .inr e => ⟨G.tgt e, .inEdge e rfl⟩
      left_inv := fun ⟨_, h⟩ ↦ by
        rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨r, _⟩ <;>
          first | rfl | exact False.elim (IsEmpty.false r)
      right_inv := fun x ↦ by cases x <;> rfl }
  have : ∀ v : V, Fintype (G.IncidHalfEdge v) := fun v ↦ Fintype.ofEquiv _ (G.incidHalfEdgeEquivSum
    v).symm
  exact ((Finset.sum_congr rfl fun _ _ ↦ finsum_eq_sum_of_fintype _).trans
    (Fintype.sum_sigma (f := fun p ↦ Φ p.1 p.2)).symm).trans <|
    (Equiv.sum_comp eqv.symm (fun p ↦ Φ p.1 p.2)).symm.trans <|
      (Fintype.sum_sum_type _).trans Finset.sum_add_distrib.symm

/-- Skew transmission weight at vertex $v$: $\alpha(h) \ge 0$ and $\sum_h \alpha(h) = 1$. -/
def IsSkewTransmissionWeight {v : V} (α : G.IncidHalfEdge v → ℝ) : Prop := (∀ h, 0 ≤ α h) ∧ ∑ᶠ h, α
    h = 1

/-- Unfolding equation for `MetricGraph.IsSkewTransmissionWeight`. -/
lemma isSkewTransmissionWeight_def {v : V} (α : G.IncidHalfEdge v → ℝ) : G.IsSkewTransmissionWeight
    α = ((∀ h, 0 ≤ α h) ∧ ∑ᶠ h, α h = 1) := rfl

/-- Characterization of `G.IsSkewTransmissionWeight α` as nonnegativity and unit `finsum`. -/
@[simp, grind =] lemma isSkewTransmissionWeight_iff {v : V} {α : G.IncidHalfEdge v → ℝ} :
    G.IsSkewTransmissionWeight α ↔ (∀ h, 0 ≤ α h) ∧ ∑ᶠ h, α h = 1 := Iff.rfl

/-- Strictly positive skew transmission weight: $\alpha(h) > 0$ and $\sum_h \alpha(h) = 1$. -/
def IsPosSkewTransmissionWeight {v : V} (α : G.IncidHalfEdge v → ℝ) : Prop := (∀ h, 0 < α h) ∧ ∑ᶠ h,
    α h = 1

/-- Unfolding equation for `MetricGraph.IsPosSkewTransmissionWeight`. -/
lemma isPosSkewTransmissionWeight_def {v : V} (α : G.IncidHalfEdge v → ℝ) :
    G.IsPosSkewTransmissionWeight α = ((∀ h, 0 < α h) ∧ ∑ᶠ h, α h = 1) := rfl

/-- Characterization of `G.IsPosSkewTransmissionWeight α` as positivity and unit `finsum`. -/
@[simp, grind =] lemma isPosSkewTransmissionWeight_iff {v : V} {α : G.IncidHalfEdge v → ℝ} :
    G.IsPosSkewTransmissionWeight α ↔ (∀ h, 0 < α h) ∧ ∑ᶠ h, α h = 1 := Iff.rfl

/-- Weighted Kirchhoff boundary condition at $v$: right-differentiability and zero flux. -/
def SatisfiesKirchhoffAt {v : V} (α : G.IncidHalfEdge v → ℝ) (u : G.Point → ℝ) : Prop := (∀ h :
    G.IncidHalfEdge v, DifferentiableWithinAt ℝ (G.halfEdgeProfile u h) (Ici 0) 0) ∧ G.kirchhoffFlux
    α u = 0

/-- Unfolding equation for `MetricGraph.SatisfiesKirchhoffAt`. -/
lemma satisfiesKirchhoffAt_def {v : V} (α : G.IncidHalfEdge v → ℝ) (u : G.Point → ℝ) :
    G.SatisfiesKirchhoffAt α u = ((∀ h : G.IncidHalfEdge v, DifferentiableWithinAt ℝ
    (G.halfEdgeProfile u h) (Ici 0) 0) ∧ G.kirchhoffFlux α u = 0) := rfl

/-- Characterization of `G.SatisfiesKirchhoffAt α u` via half-edge differentiability and zero
weighted Kirchhoff flux. -/
@[simp, grind =] lemma satisfiesKirchhoffAt_iff {v : V} {α : G.IncidHalfEdge v → ℝ} {u : G.Point →
    ℝ} : G.SatisfiesKirchhoffAt α u ↔ (∀ h : G.IncidHalfEdge v, DifferentiableWithinAt ℝ
    (G.halfEdgeProfile u h) (Ici 0) 0) ∧ G.kirchhoffFlux α u = 0 := Iff.rfl

/-- Every constant observable satisfies the $\alpha$-Kirchhoff condition at any vertex. -/
lemma satisfiesKirchhoffAt_const {v : V} (α : G.IncidHalfEdge v → ℝ) (c : ℝ) :
    G.SatisfiesKirchhoffAt α (fun _ ↦ c) := ⟨fun _ ↦ differentiableWithinAt_const c,
    G.kirchhoffFlux_const α c⟩

/-- Classical $C^2$ Kirchhoff domain $\mathcal{D}_{\mathrm{K}}(\mathcal{G}; b, a, \alpha)$. -/
def InKirchhoffDomain (bE aE : BEdge → ℝ → ℝ) (bR aR : Ray → ℝ → ℝ) (α : (v : V) → G.IncidHalfEdge v
    → ℝ) (u : G.Point → ℝ) : Prop := (∃ UE : BEdge → ℝ → ℝ, ∃ UR : Ray → ℝ → ℝ, ∃ Λ : V → ℝ, (∀ e,
    ContDiff ℝ 2 (UE e) ∧ ∀ t ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e t) = UE e t) ∧ (∀ r, ContDiff ℝ
    2 (UR r) ∧ ∀ t ≥ 0, u (G.rayMap r t) = UR r t) ∧ (∀ e, diffusionGenerator (bE e) (aE e) (UE e) 0
    = Λ (G.src e) ∧ diffusionGenerator (bE e) (aE e) (UE e) (G.edgeLen e) = Λ (G.tgt e)) ∧ (∀ r,
    diffusionGenerator (bR r) (aR r) (UR r) 0 = Λ (G.rayOrigin r))) ∧ ∀ v : V, G.kirchhoffFlux (α v)
    u = 0

/-- Unfolding equation for `MetricGraph.InKirchhoffDomain`. -/
lemma inKirchhoffDomain_def (bE aE : BEdge → ℝ → ℝ) (bR aR : Ray → ℝ → ℝ) (α : (v : V) →
    G.IncidHalfEdge v → ℝ) (u : G.Point → ℝ) : G.InKirchhoffDomain bE aE bR aR α u = ((∃ UE : BEdge
    → ℝ → ℝ, ∃ UR : Ray → ℝ → ℝ, ∃ Λ : V → ℝ, (∀ e, ContDiff ℝ 2 (UE e) ∧ ∀ t ∈ Icc 0 (G.edgeLen e),
    u (G.edgeMap e t) = UE e t) ∧ (∀ r, ContDiff ℝ 2 (UR r) ∧ ∀ t ≥ 0, u (G.rayMap r t) = UR r t) ∧
    (∀ e, diffusionGenerator (bE e) (aE e) (UE e) 0 = Λ (G.src e) ∧ diffusionGenerator (bE e) (aE e)
    (UE e) (G.edgeLen e) = Λ (G.tgt e)) ∧ (∀ r, diffusionGenerator (bR r) (aR r) (UR r) 0 = Λ
    (G.rayOrigin r))) ∧ ∀ v : V, G.kirchhoffFlux (α v) u = 0) := rfl

/-- Characterization of membership in `G.InKirchhoffDomain bE aE bR aR α` via $C^2$ edge/ray
profiles, compatible vertex generator limits, and zero Kirchhoff flux at every vertex. -/
@[simp, grind =] lemma inKirchhoffDomain_iff {bE aE : BEdge → ℝ → ℝ} {bR aR : Ray → ℝ → ℝ} {α : (v :
    V) → G.IncidHalfEdge v → ℝ} {u : G.Point → ℝ} : G.InKirchhoffDomain bE aE bR aR α u ↔ (∃ UE :
    BEdge → ℝ → ℝ, ∃ UR : Ray → ℝ → ℝ, ∃ Λ : V → ℝ, (∀ e, ContDiff ℝ 2 (UE e) ∧ ∀ t ∈ Icc 0
    (G.edgeLen e), u (G.edgeMap e t) = UE e t) ∧ (∀ r, ContDiff ℝ 2 (UR r) ∧ ∀ t ≥ 0, u (G.rayMap r
    t) = UR r t) ∧ (∀ e, diffusionGenerator (bE e) (aE e) (UE e) 0 = Λ (G.src e) ∧
    diffusionGenerator (bE e) (aE e) (UE e) (G.edgeLen e) = Λ (G.tgt e)) ∧ (∀ r, diffusionGenerator
    (bR r) (aR r) (UR r) 0 = Λ (G.rayOrigin r))) ∧ ∀ v : V, G.kirchhoffFlux (α v) u = 0 := Iff.rfl

/-- Every constant observable belongs to `G.InKirchhoffDomain bE aE bR aR α`. -/
lemma inKirchhoffDomain_const (bE aE : BEdge → ℝ → ℝ) (bR aR : Ray → ℝ → ℝ)
    (α : (v : V) → G.IncidHalfEdge v → ℝ) (c : ℝ) : G.InKirchhoffDomain bE aE bR aR α (fun _ ↦ c) :=
  ⟨⟨fun _ _ ↦ c, fun _ _ ↦ c, fun _ ↦ 0, fun _ ↦ ⟨contDiff_const, fun _ _ ↦ rfl⟩,
    fun _ ↦ ⟨contDiff_const, fun _ _ ↦ rfl⟩, fun _ ↦ by simp, fun _ ↦ by simp⟩,
   fun v ↦ G.kirchhoffFlux_const (α v) c⟩

/-- Piecewise second-order diffusion operator $\mathcal{L}_{\mathcal{G},b,a} u$. -/
noncomputable def graphDiffusionOp (bE aE : BEdge → ℝ → ℝ) (bR aR : Ray → ℝ → ℝ)
    (u : G.Point → ℝ) : G.Point → ℝ := fun
  | .vertex v => by
    classical
    exact if h : ∃ y, (∀ hd : G.IncidHalfEdge v, ∃ U : ℝ → ℝ, ContDiff ℝ 2 U ∧ match hd with
        | .outEdge e _ => (∀ t ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e t) = U t) ∧
            diffusionGenerator (bE e) (aE e) U 0 = y
        | .inEdge e _ => (∀ t ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e t) = U t) ∧
            diffusionGenerator (bE e) (aE e) U (G.edgeLen e) = y
        | .ray r _ => (∀ t ≥ 0, u (G.rayMap r t) = U t) ∧ diffusionGenerator (bR r) (aR r) U 0 = y)
      ∧ Nonempty (G.IncidHalfEdge v) then Classical.choose h else 0
  | .edge e t => diffusionGenerator (bE e) (aE e) (fun s ↦ u (G.edgeMap e s)) t.val
  | .ray r t => diffusionGenerator (bR r) (aR r) (fun s ↦ u (G.rayMap r s)) t.val

/-- Pointwise case-split unfolding equation for `MetricGraph.graphDiffusionOp`. -/
lemma graphDiffusionOp_def (bE aE : BEdge → ℝ → ℝ) (bR aR : Ray → ℝ → ℝ) (u : G.Point → ℝ)
    (x : G.Point) : G.graphDiffusionOp bE aE bR aR u x = match x with
      | .vertex v => G.graphDiffusionOp bE aE bR aR u (.vertex v)
      | .edge e t => diffusionGenerator (bE e) (aE e) (fun s ↦ u (G.edgeMap e s)) t.val
      | .ray r t => diffusionGenerator (bR r) (aR r) (fun s ↦ u (G.rayMap r s)) t.val := by
  cases x <;> rfl

/-- On an open bounded edge, `G.graphDiffusionOp` evaluates the edge diffusion generator on the
edge profile `fun s ↦ u (G.edgeMap e s)`. -/
@[simp, grind =] lemma graphDiffusionOp_edge (bE aE : BEdge → ℝ → ℝ) (bR aR : Ray → ℝ → ℝ) (u :
    G.Point → ℝ) (e : BEdge) (t : Ioo (0 : ℝ) (G.edgeLen e)) : G.graphDiffusionOp bE aE bR aR u
    (.edge e t) = diffusionGenerator (bE e) (aE e) (fun s ↦ u (G.edgeMap e s)) t.val := rfl

/-- On an open ray, `G.graphDiffusionOp` evaluates the ray diffusion generator on the ray profile
`fun s ↦ u (G.rayMap r s)`. -/
@[simp, grind =] lemma graphDiffusionOp_ray (bE aE : BEdge → ℝ → ℝ) (bR aR : Ray → ℝ → ℝ) (u :
    G.Point → ℝ) (r : Ray) (t : Ioi (0 : ℝ)) : G.graphDiffusionOp bE aE bR aR u (.ray r t) =
    diffusionGenerator (bR r) (aR r) (fun s ↦ u (G.rayMap r s)) t.val := rfl

private lemma deriv_eqOn_Ioo {U₁ U₂ : ℝ → ℝ} {l r : ℝ} (heq : EqOn U₁ U₂ (Ioo l r)) : EqOn (deriv
    U₁) (deriv U₂) (Ioo l r) := fun _ ht ↦ (heq.eventuallyEq_of_mem (Ioo_mem_nhds ht.1
    ht.2)).deriv_eq

private lemma contDiff_two_continuous_second_deriv {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) : Continuous
    (deriv (deriv U)) := (contDiff_succ_iff_deriv.mp (hU : ContDiff ℝ ((1 : WithTop ℕ∞) + 1)
    _)).2.2.continuous_deriv le_rfl

private lemma diffusionGenerator_eq_at_closure_Ioo {b a U₁ U₂ : ℝ → ℝ} {L z : ℝ} (hL : 0 < L) (hz :
    z ∈ Icc 0 L) (hU₁ : ContDiff ℝ 2 U₁) (hU₂ : ContDiff ℝ 2 U₂) (heq : EqOn U₁ U₂ (Icc 0 L)) :
    diffusionGenerator b a U₁ z = diffusionGenerator b a U₂ z := by
  have hd1 := deriv_eqOn_Ioo (l := 0) (r := L) fun t ht ↦ heq ⟨ht.1.le, ht.2.le⟩
  have hmem : z ∈ closure (Ioo 0 L) := by rwa [closure_Ioo hL.ne]
  rw [diffusionGenerator_apply, diffusionGenerator_apply, hd1.closure (hU₁.continuous_deriv
    one_le_two) (hU₂.continuous_deriv one_le_two) hmem, (deriv_eqOn_Ioo hd1).closure
    (contDiff_two_continuous_second_deriv hU₁) (contDiff_two_continuous_second_deriv hU₂) hmem]

/-- Evaluation of `G.graphDiffusionOp` on an open bounded edge when `u ∘ G.edgeMap e` agrees with
a profile `U` on `(0, G.edgeLen e)`. -/
lemma graphDiffusionOp_edge_of_eqOn (bE aE : BEdge → ℝ → ℝ) (bR aR : Ray → ℝ → ℝ) {u : G.Point → ℝ}
    {e : BEdge} {U : ℝ → ℝ} (hu : ∀ t ∈ Ioo 0 (G.edgeLen e), u (G.edgeMap e t) = U t) (t : Ioo (0 :
    ℝ) (G.edgeLen e)) : G.graphDiffusionOp bE aE bR aR u (.edge e t) = diffusionGenerator (bE e) (aE
    e) U t.val := by
  have hd1 := deriv_eqOn_Ioo (l := 0) (r := G.edgeLen e) (fun s hs ↦ hu s hs)
  rw [graphDiffusionOp_edge, diffusionGenerator_apply, diffusionGenerator_apply, hd1 t.property,
    deriv_eqOn_Ioo hd1 t.property]

/-- At any non-isolated vertex `v`, `G.graphDiffusionOp` recovers the unique common boundary value
`Λ v` of compatible $C^2$ edge and ray profiles. -/
lemma graphDiffusionOp_vertex_of_compatible (bE aE : BEdge → ℝ → ℝ) (bR aR : Ray → ℝ → ℝ) {u :
    G.Point → ℝ} {UE : BEdge → ℝ → ℝ} {UR : Ray → ℝ → ℝ} {Λ : V → ℝ} (hUE : ∀ e, ContDiff ℝ 2 (UE e)
    ∧ ∀ t ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e t) = UE e t) (hUR : ∀ r, ContDiff ℝ 2 (UR r) ∧ ∀ t ≥
    0, u (G.rayMap r t) = UR r t) (hΛE : ∀ e, diffusionGenerator (bE e) (aE e) (UE e) 0 = Λ (G.src
    e) ∧ diffusionGenerator (bE e) (aE e) (UE e) (G.edgeLen e) = Λ (G.tgt e)) (hΛR : ∀ r,
    diffusionGenerator (bR r) (aR r) (UR r) 0 = Λ (G.rayOrigin r)) {v : V} (hne : Nonempty
    (G.IncidHalfEdge v)) : G.graphDiffusionOp bE aE bR aR u (.vertex v) = Λ v := by
  classical
  dsimp only [graphDiffusionOp]
  split_ifs with hex'; swap
  · exact False.elim <| hex' ⟨Λ v, fun
      | .outEdge e hs => ⟨UE e, (hUE e).1, (hUE e).2, hs ▸ (hΛE e).1⟩
      | .inEdge e ht => ⟨UE e, (hUE e).1, (hUE e).2, ht ▸ (hΛE e).2⟩
      | .ray r hr => ⟨UR r, (hUR r).1, (hUR r).2, hr ▸ hΛR r⟩, hne⟩
  obtain ⟨h0⟩ := hne; obtain ⟨U, hU2, hUh⟩ := (Classical.choose_spec hex').1 h0
  rcases h0 with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨r, rfl⟩
  · exact hUh.2 ▸ (hΛE e).1 ▸ diffusionGenerator_eq_at_closure_Ioo (G.edgeLen_pos e)
      ⟨le_rfl, G.edgeLen_nonneg e⟩ hU2 (hUE e).1 fun t ht ↦ (hUh.1 t ht).symm.trans ((hUE e).2 t ht)
  · exact hUh.2 ▸ (hΛE e).2 ▸ diffusionGenerator_eq_at_closure_Ioo (G.edgeLen_pos e)
      ⟨G.edgeLen_nonneg e, le_rfl⟩ hU2 (hUE e).1 fun t ht ↦ (hUh.1 t ht).symm.trans ((hUE e).2 t ht)
  · exact hUh.2 ▸ hΛR r ▸ diffusionGenerator_eq_at_closure_Ioo zero_lt_one ⟨le_rfl, zero_le_one⟩
      hU2 (hUR r).1 fun t ht ↦ (hUh.1 t ht.1).symm.trans ((hUR r).2 t ht.1)

/-- The piecewise diffusion operator `G.graphDiffusionOp` annihilates every constant observable. -/
@[simp] lemma graphDiffusionOp_const (bE aE : BEdge → ℝ → ℝ) (bR aR : Ray → ℝ → ℝ) (c : ℝ) :
    G.graphDiffusionOp bE aE bR aR (fun _ ↦ c) = 0 := by
  classical
  ext x; cases x with
  | vertex v =>
    by_cases hne : Nonempty (G.IncidHalfEdge v)
    · exact G.graphDiffusionOp_vertex_of_compatible bE aE bR aR (UE := fun _ _ ↦ c)
        (UR := fun _ _ ↦ c) (Λ := fun _ ↦ 0) (fun _ ↦ ⟨contDiff_const, fun _ _ ↦ rfl⟩)
        (fun _ ↦ ⟨contDiff_const, fun _ _ ↦ rfl⟩) (fun _ ↦ by simp) (fun _ ↦ by simp) hne
    · dsimp only [graphDiffusionOp, Pi.zero_apply]; split_ifs with hex
      · exact False.elim (hne (Classical.choose_spec hex).2)
      · rfl
  | edge _ _ | ray _ _ => simp
end HalfEdgeAndKirchhoff
/-- Every strictly positive skew transmission weight is a skew transmission weight. -/
lemma IsPosSkewTransmissionWeight.isSkewTransmissionWeight {G : MetricGraph V BEdge Ray} {v : V} {α
    : G.IncidHalfEdge v → ℝ} (hα : G.IsPosSkewTransmissionWeight α) : G.IsSkewTransmissionWeight α
    := ⟨fun h ↦ (hα.1 h).le, hα.2⟩

/-- A vertex carrying a skew transmission weight has nonempty incident half-edge fiber. -/
lemma IsSkewTransmissionWeight.nonempty {G : MetricGraph V BEdge Ray} {v : V} {α : G.IncidHalfEdge v
    → ℝ} (hα : G.IsSkewTransmissionWeight α) : Nonempty (G.IncidHalfEdge v) := by
  by_contra hne; rw [not_nonempty_iff] at hne
  have : Fintype (G.IncidHalfEdge v) := Fintype.ofIsEmpty
  have h0 := hα.2; rw [finsum_eq_sum_of_fintype, Fintype.sum_empty] at h0; norm_num at h0

/-- Any observable in `G.InKirchhoffDomain` satisfies the Kirchhoff boundary condition at every
vertex `v`. -/
lemma InKirchhoffDomain.satisfiesKirchhoffAt {G : MetricGraph V BEdge Ray} {bE aE : BEdge → ℝ → ℝ}
    {bR aR : Ray → ℝ → ℝ} {α : (v : V) → G.IncidHalfEdge v → ℝ} {u : G.Point → ℝ} (hu :
    G.InKirchhoffDomain bE aE bR aR α u) (v : V) : G.SatisfiesKirchhoffAt (α v) u := by
  obtain ⟨⟨UE, UR, _, hUE, hUR, _, _⟩, hflux⟩ := hu; refine ⟨fun h ↦ ?_, hflux v⟩; cases h with
  | outEdge e he => exact (G.hasDerivWithinAt_halfEdgeProfile_outEdge he
      (((hUE e).1.differentiable two_ne_zero 0).hasDerivAt) (hUE e).2).differentiableWithinAt
  | inEdge e he => exact (G.hasDerivWithinAt_halfEdgeProfile_inEdge he
      (((hUE e).1.differentiable two_ne_zero (G.edgeLen e)).hasDerivAt)
      (hUE e).2).differentiableWithinAt
  | ray r hr => exact (G.hasDerivWithinAt_halfEdgeProfile_ray hr
      (((hUR r).1.differentiable two_ne_zero 0).hasDerivAt) (hUR r).2).differentiableWithinAt

private lemma sum_pair_support {H : Type*} [Fintype H] {h₁ h₂ : H} (hne : h₁ ≠ h₂) (f : H → ℝ)
    (hzero : ∀ x, x ≠ h₁ → x ≠ h₂ → f x = 0) : ∑ x : H, f x = f h₁ + f h₂ := by
  classical
  rw [← Finset.sum_subset (s₁ := {h₁, h₂}) (Finset.subset_univ _), Finset.sum_pair hne]
  intro x _ hx; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx; exact hzero x hx.1 hx.2

/-- Flux-balance kernel inclusion $\ker K_\alpha \subseteq \ker K_c$ iff $c = \kappa\,\alpha$. -/
theorem ker_kirchhoff_subset_iff_exists_pos_smul {H : Type*} [Fintype H] [Nonempty H] {α c : H → ℝ}
    (hα : ∀ h, 0 < α h) (hc : ∀ h, 0 < c h) : (∀ ξ : H → ℝ, ∑ h, α h * ξ h = 0 → ∑ h, c h * ξ h = 0)
    ↔ ∃ κ > 0, ∀ h, c h = κ * α h := by
  classical
  refine ⟨fun hker ↦ ?_, fun ⟨κ, _, hκ⟩ ξ hξ ↦ ?_⟩
  · obtain ⟨h₀⟩ := ‹Nonempty H›; refine ⟨c h₀ / α h₀, div_pos (hc h₀) (hα h₀), fun h ↦ ?_⟩
    by_cases hh : h = h₀; · subst hh; rw [div_mul_cancel₀ _ (hα h).ne']
    have hh' : h₀ ≠ h := Ne.symm hh
    let ξ : H → ℝ := fun x ↦ if x = h then α h₀ else if x = h₀ then -α h else 0
    have h0 (g : H → ℝ) (x : H) (hx1 : x ≠ h) (hx2 : x ≠ h₀) : g x * ξ x = 0 := by
      simp [ξ, hx1, hx2]
    have hα_sum : ∑ x, α x * ξ x = 0 := by
      rw [sum_pair_support hh _ (h0 α)]; simp only [ξ, ↓reduceIte, hh']; ring
    have hc_sum := hker ξ hα_sum
    rw [sum_pair_support hh _ (h0 c)] at hc_sum; simp only [ξ, ↓reduceIte, hh', mul_neg] at hc_sum
    have hα0_ne : α h₀ ≠ 0 := (hα h₀).ne'; field_simp [hα0_ne]; linarith
  · simp_rw [hκ, mul_assoc, ← Finset.mul_sum, hξ, mul_zero]
section GraphGreenSymmetry
variable (G : MetricGraph V BEdge Ray)
/-- Half-edge conductance weight $\tilde{c}_v : \mathcal{H}(v) \to \mathbb{R}$. -/
def halfEdgeWeight (c : BEdge → ℝ) (cR : Ray → ℝ) {v : V} : G.IncidHalfEdge v → ℝ
  | .outEdge e _ | .inEdge e _ => c e | .ray r _ => cR r

/-- Unfolding equation for `MetricGraph.halfEdgeWeight`. -/
lemma halfEdgeWeight_def (c : BEdge → ℝ) (cR : Ray → ℝ) {v : V} (h : G.IncidHalfEdge v) :
    G.halfEdgeWeight c cR h = match h with
      | .outEdge e _ | .inEdge e _ => c e | .ray r _ => cR r := by cases h <;> rfl

/-- Along an outgoing bounded half-edge `e`, `G.halfEdgeWeight c cR` equals `c e`. -/
@[simp, grind =] lemma halfEdgeWeight_outEdge (c : BEdge → ℝ) (cR : Ray → ℝ) {v : V} (e : BEdge) (he
    : G.src e = v) : G.halfEdgeWeight c cR (.outEdge e he) = c e := rfl

/-- Along an incoming bounded half-edge `e`, `G.halfEdgeWeight c cR` equals `c e`. -/
@[simp, grind =] lemma halfEdgeWeight_inEdge (c : BEdge → ℝ) (cR : Ray → ℝ) {v : V} (e : BEdge) (he
    : G.tgt e = v) : G.halfEdgeWeight c cR (.inEdge e he) = c e := rfl

/-- Along an attached ray `r`, `G.halfEdgeWeight c cR` equals `cR r`. -/
@[simp, grind =] lemma halfEdgeWeight_ray (c : BEdge → ℝ) (cR : Ray → ℝ) {v : V} (r : Ray) (hr :
    G.rayOrigin r = v) : G.halfEdgeWeight c cR (.ray r hr) = cR r := rfl

/-- Bounded-edge half-edge conductance weight $\tilde{c}_v(h)$ setting ray weights to `0`. -/
def compactHalfEdgeWeight (c : BEdge → ℝ) {v : V} : G.IncidHalfEdge v → ℝ := G.halfEdgeWeight c 0

/-- Unfolding equation for `MetricGraph.compactHalfEdgeWeight`. -/
lemma compactHalfEdgeWeight_def (c : BEdge → ℝ) {v : V} : G.compactHalfEdgeWeight (v := v) c =
    G.halfEdgeWeight c 0 := rfl

/-- Along an outgoing bounded half-edge `e`, `G.compactHalfEdgeWeight c` equals `c e`. -/
@[simp, grind =] lemma compactHalfEdgeWeight_outEdge (c : BEdge → ℝ) {v : V} (e : BEdge) (he : G.src
    e = v) : G.compactHalfEdgeWeight c (.outEdge e he) = c e := rfl

/-- Along an incoming bounded half-edge `e`, `G.compactHalfEdgeWeight c` equals `c e`. -/
@[simp, grind =] lemma compactHalfEdgeWeight_inEdge (c : BEdge → ℝ) {v : V} (e : BEdge) (he : G.tgt
    e = v) : G.compactHalfEdgeWeight c (.inEdge e he) = c e := rfl

/-- Along any attached ray `r`, `G.compactHalfEdgeWeight c` vanishes. -/
@[simp, grind =] lemma compactHalfEdgeWeight_ray (c : BEdge → ℝ) {v : V} (r : Ray) (hr : G.rayOrigin
    r = v) : G.compactHalfEdgeWeight c (.ray r hr) = 0 := rfl

/-- Weighted bounded-edge Dirichlet bilinear form $\mathcal{E}_c(u, w)$. -/
noncomputable def edgeDirichletBilinear [Fintype BEdge] (c : BEdge → ℝ) (u w : G.Point → ℝ) : ℝ := ∑
    e : BEdge, c e * ∫ t in (0 : ℝ)..G.edgeLen e, deriv (fun s ↦ u (G.edgeMap e s)) t * deriv (fun s
    ↦ w (G.edgeMap e s)) t

/-- Unfolding equation for `MetricGraph.edgeDirichletBilinear`. -/
lemma edgeDirichletBilinear_def [Fintype BEdge] (c : BEdge → ℝ) (u w : G.Point → ℝ) :
    G.edgeDirichletBilinear c u w = ∑ e : BEdge, c e * ∫ t in (0 : ℝ)..G.edgeLen e, deriv (fun s ↦ u
    (G.edgeMap e s)) t * deriv (fun s ↦ w (G.edgeMap e s)) t := rfl

/-- Symmetry $\mathcal{E}_c(u, w) = \mathcal{E}_c(w, u)$ of `G.edgeDirichletBilinear`. -/
lemma edgeDirichletBilinear_symm [Fintype BEdge] (c : BEdge → ℝ) (u w : G.Point → ℝ) :
    G.edgeDirichletBilinear c u w = G.edgeDirichletBilinear c w u := by
  simp_rw [edgeDirichletBilinear_def, mul_comm (deriv (fun s ↦ u _) _)]

/-- Nonnegativity $\mathcal{E}_c(u, u) \ge 0$ of `G.edgeDirichletBilinear` when `c ≥ 0`. -/
lemma edgeDirichletBilinear_self_nonneg [Fintype BEdge] {c : BEdge → ℝ} (hc : ∀ e, 0 ≤ c e)
    (u : G.Point → ℝ) : 0 ≤ G.edgeDirichletBilinear c u u :=
  Finset.sum_nonneg fun e _ ↦ mul_nonneg (hc e) <|
    intervalIntegral.integral_nonneg (G.edgeLen_nonneg e) fun _ _ ↦ mul_self_nonneg _

/-- Profile evaluation of `G.edgeDirichletBilinear c u w` when $u, w$ agree with $U_e, W_e$. -/
theorem edgeDirichletBilinear_eq_of_eqOn [Fintype BEdge] (c : BEdge → ℝ) {u w : G.Point → ℝ} {U W :
    BEdge → ℝ → ℝ} (hU : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e t) = U e t) (hW : ∀ e, ∀ t ∈
    Icc 0 (G.edgeLen e), w (G.edgeMap e t) = W e t) : G.edgeDirichletBilinear c u w = ∑ e : BEdge, c
    e * ∫ t in (0 : ℝ)..G.edgeLen e, deriv (U e) t * deriv (W e) t := by
  refine Finset.sum_congr rfl fun e _ ↦ congrArg (c e * ·) ?_
  rw [intervalIntegral.integral_of_le (G.edgeLen_nonneg e), intervalIntegral.integral_of_le
    (G.edgeLen_nonneg e), integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
    rw [deriv_eqOn_Ioo (l := 0) (r := G.edgeLen e) (fun s hs ↦ hU e s ⟨hs.1.le, hs.2.le⟩) ht,
      deriv_eqOn_Ioo (l := 0) (r := G.edgeLen e) (fun s hs ↦ hW e s ⟨hs.1.le, hs.2.le⟩) ht]

/-- Weighted $L^2(\mu_{c,\sigma})$ generator pairing on bounded-edge profiles. -/
noncomputable def edgeGeneratorPairing [Fintype BEdge] (c σsq : BEdge → ℝ) (U W : BEdge → ℝ → ℝ) : ℝ
    := ∑ e : BEdge, (2 * c e / σsq e) * ∫ t in (0 : ℝ)..G.edgeLen e, diffusionGenerator 0 (fun _ ↦
    σsq e) (U e) t * W e t

/-- Unfolding equation for `MetricGraph.edgeGeneratorPairing`. -/
lemma edgeGeneratorPairing_def [Fintype BEdge] (c σsq : BEdge → ℝ) :
    G.edgeGeneratorPairing c σsq = fun U W ↦ ∑ e : BEdge, (2 * c e / σsq e) *
      ∫ t in (0 : ℝ)..G.edgeLen e, diffusionGenerator 0 (fun _ ↦ σsq e) (U e) t * W e t := rfl

/-- Pointwise evaluation of `G.edgeGeneratorPairing c σsq` on edge profiles `U, W`. -/
@[simp, grind =] lemma edgeGeneratorPairing_apply [Fintype BEdge] (c σsq : BEdge → ℝ) (U W : BEdge →
    ℝ → ℝ) : G.edgeGeneratorPairing c σsq U W = ∑ e : BEdge, (2 * c e / σsq e) * ∫ t in (0 :
    ℝ)..G.edgeLen e, diffusionGenerator 0 (fun _ ↦ σsq e) (U e) t * W e t := rfl

private lemma sum_generator_antisym_eq_pairing_sub [Fintype BEdge] (c σsq : BEdge → ℝ) {U W : BEdge
    → ℝ → ℝ} (hU2 : ∀ e, ContDiff ℝ 2 (U e)) (hW2 : ∀ e, ContDiff ℝ 2 (W e)) : (∑ e : BEdge, (2 * c
    e / σsq e) * ∫ t in (0 : ℝ)..G.edgeLen e, (diffusionGenerator 0 (fun _ ↦ σsq e) (U e) t * W e t
    - U e t * diffusionGenerator 0 (fun _ ↦ σsq e) (W e) t)) = G.edgeGeneratorPairing c σsq U W -
    G.edgeGeneratorPairing c σsq W U := by
  have hc (e : BEdge) {A B : ℝ → ℝ} (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) : IntervalIntegrable
    (fun t ↦ diffusionGenerator 0 (fun _ ↦ σsq e) A t * B t) volume 0 (G.edgeLen e) := by
    simp_rw [diffusionGenerator_zero_drift]
    exact ((continuous_const.mul (contDiff_two_continuous_second_deriv hA)).mul hB.continuous)
      |>.intervalIntegrable 0 (G.edgeLen e)
  rw [edgeGeneratorPairing_apply, edgeGeneratorPairing_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp_rw [mul_comm (U e _) (diffusionGenerator 0 (fun _ ↦ σsq e) (W e) _)]
  rw [intervalIntegral.integral_sub (hc e (hU2 e) (hW2 e)) (hc e (hW2 e) (hU2 e)), mul_sub]

/-- Normalized conductance formula $\alpha(h) = c(h) / \sum_{h'} c(h')$ from kernel inclusion. -/
theorem skewWeight_eq_div_sum_of_ker_subset {v : V} [Fintype (G.IncidHalfEdge v)] {α c :
    G.IncidHalfEdge v → ℝ} (hα : G.IsPosSkewTransmissionWeight α) (hc : ∀ h, 0 < c h) (hker : ∀ ξ :
    G.IncidHalfEdge v → ℝ, ∑ h, α h * ξ h = 0 → ∑ h, c h * ξ h = 0) (h : G.IncidHalfEdge v) : α h =
    c h / ∑ᶠ h' : G.IncidHalfEdge v, c h' := by
  have : Nonempty (G.IncidHalfEdge v) := hα.isSkewTransmissionWeight.nonempty
  obtain ⟨κ, hκ_pos, hκ⟩ := (ker_kirchhoff_subset_iff_exists_pos_smul hα.1 hc).mp hker
  have hsum_c : (∑ᶠ h' : G.IncidHalfEdge v, c h') = κ := by
    rw [finsum_eq_sum_of_fintype]
    simp_rw [hκ, ← Finset.mul_sum, ← finsum_eq_sum_of_fintype, hα.2, mul_one]
  rw [hsum_c, hκ h, mul_div_cancel_left₀ _ hκ_pos.ne']
section CompactGraphGreen
variable [Fintype BEdge] [IsEmpty Ray]
/-- Edgewise Dirichlet integration by parts on a compact metric multigraph. -/
theorem integral_secondDeriv_mul_eq_neg_edgeDirichletBilinear_sub [Fintype V] (c σsq : BEdge → ℝ)
    (hσ : ∀ e, σsq e ≠ 0) {u w : G.Point → ℝ} {U W : BEdge → ℝ → ℝ} (hU2 : ∀ e, ContDiff ℝ 2 (U e))
    (hW2 : ∀ e, ContDiff ℝ 2 (W e)) (hU : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e t) = U e t)
    (hW : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), w (G.edgeMap e t) = W e t) : G.edgeGeneratorPairing c σsq
    U W = -G.edgeDirichletBilinear c u w - ∑ v : V, w (.vertex v) * G.kirchhoffFlux
    (G.compactHalfEdgeWeight (v := v) c) u := by
  have hedge (e : BEdge) : (2 * c e / σsq e) * (∫ t in (0 : ℝ)..G.edgeLen e, diffusionGenerator 0
    (fun _ ↦ σsq e) (U e) t * W e t) = -(c e * ∫ t in (0 : ℝ)..G.edgeLen e, deriv (U e) t * deriv (W
    e) t) - (w (.vertex (G.src e)) * (c e * G.outwardDeriv u (.outEdge e rfl)) + w (.vertex (G.tgt
    e)) * (c e * G.outwardDeriv u (.inEdge e rfl))) := by
    have hgen (t : ℝ) : (2 * c e / σsq e) * (diffusionGenerator 0 (fun _ ↦ σsq e) (U e) t * W e t) =
      c e * (W e t * deriv (deriv (U e)) t) := by
      rw [diffusionGenerator_zero_drift]; have hne := hσ e; field_simp [hne]
    rw [← intervalIntegral.integral_const_mul]; simp_rw [hgen]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ ((hW2 e).differentiable two_ne_zero x).hasDerivAt)
      (fun x _ ↦ ((hU2 e).differentiable_deriv_two x).hasDerivAt)
      (((hW2 e).continuous_deriv one_le_two).intervalIntegrable 0 (G.edgeLen e))
      ((contDiff_two_continuous_second_deriv (hU2 e)).intervalIntegrable 0 (G.edgeLen e)),
      G.outwardDeriv_outEdge_eq rfl ((hU2 e).differentiable two_ne_zero 0) (hU e),
      G.outwardDeriv_inEdge_eq rfl ((hU2 e).differentiable two_ne_zero (G.edgeLen e)) (hU e),
      show w (.vertex (G.src e)) = W e 0 by simpa using hW e 0 ⟨le_rfl, G.edgeLen_nonneg e⟩,
      show w (.vertex (G.tgt e)) = W e (G.edgeLen e) by
        simpa using hW e (G.edgeLen e) ⟨G.edgeLen_nonneg e, le_rfl⟩,
      intervalIntegral.integral_congr fun _ _ ↦ mul_comm (deriv (W e) _) (deriv (U e) _)]
    ring
  have hflux_reidx : (∑ v : V, w (.vertex v) * G.kirchhoffFlux (G.compactHalfEdgeWeight (v := v) c)
    u) = ∑ e : BEdge, (w (.vertex (G.src e)) * (c e * G.outwardDeriv u (.outEdge e rfl)) + w
    (.vertex (G.tgt e)) * (c e * G.outwardDeriv u (.inEdge e rfl))) := by
    simp_rw [kirchhoffFlux_def, mul_finsum]
    simpa using G.sum_finsum_incidHalfEdge_eq_sum_edges
      (fun v h ↦ w (.vertex v) * (G.compactHalfEdgeWeight c h * G.outwardDeriv u h))
  rw [edgeGeneratorPairing_apply, G.edgeDirichletBilinear_eq_of_eqOn c hU hW, hflux_reidx]
  simp_rw [hedge]; rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]

/-- Antisymmetric Green–Lagrange boundary identity on a compact metric multigraph. -/
theorem green_lagrange_identity [Fintype V] (c σsq : BEdge → ℝ) (hσ : ∀ e, σsq e ≠ 0) {u w : G.Point
    → ℝ} {U W : BEdge → ℝ → ℝ} (hU2 : ∀ e, ContDiff ℝ 2 (U e)) (hW2 : ∀ e, ContDiff ℝ 2 (W e)) (hU :
    ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e t) = U e t) (hW : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e),
    w (G.edgeMap e t) = W e t) : (∑ e : BEdge, (2 * c e / σsq e) * ∫ t in (0 : ℝ)..G.edgeLen e,
    (diffusionGenerator 0 (fun _ ↦ σsq e) (U e) t * W e t - U e t * diffusionGenerator 0 (fun _ ↦
    σsq e) (W e) t)) = ∑ v : V, (u (.vertex v) * G.kirchhoffFlux (G.compactHalfEdgeWeight (v := v)
    c) w - w (.vertex v) * G.kirchhoffFlux (G.compactHalfEdgeWeight (v := v) c) u) := by
  rw [G.sum_generator_antisym_eq_pairing_sub c σsq hU2 hW2,
    G.integral_secondDeriv_mul_eq_neg_edgeDirichletBilinear_sub c σsq hσ hU2 hW2 hU hW,
    G.integral_secondDeriv_mul_eq_neg_edgeDirichletBilinear_sub c σsq hσ hW2 hU2 hW hU,
    G.edgeDirichletBilinear_symm c w u, Finset.sum_sub_distrib]; ring

/-- Global $L^2(\mu_{c,\sigma})$-symmetry under vertexwise conductance-weight proportionality. -/
theorem symmetric_of_proportional_weights [Finite V] (c σsq : BEdge → ℝ) (hσ : ∀ e, σsq e ≠ 0) (α :
    (v : V) → G.IncidHalfEdge v → ℝ) (κ : V → ℝ) (hprop : ∀ v (h : G.IncidHalfEdge v),
    G.compactHalfEdgeWeight c h = κ v * α v h) {u w : G.Point → ℝ} {U W : BEdge → ℝ → ℝ} (hU2 : ∀ e,
    ContDiff ℝ 2 (U e)) (hW2 : ∀ e, ContDiff ℝ 2 (W e)) (hU : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), u
    (G.edgeMap e t) = U e t) (hW : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), w (G.edgeMap e t) = W e t) (huK :
    ∀ v, G.kirchhoffFlux (α v) u = 0) (hwK : ∀ v, G.kirchhoffFlux (α v) w = 0) :
    G.edgeGeneratorPairing c σsq U W = -G.edgeDirichletBilinear c u w ∧ G.edgeGeneratorPairing c σsq
    U W = G.edgeGeneratorPairing c σsq W U := by
  cases nonempty_fintype V
  have hcK (g : G.Point → ℝ) (hg : ∀ v, G.kirchhoffFlux (α v) g = 0) (v : V) : G.kirchhoffFlux
    (G.compactHalfEdgeWeight (v := v) c) g = 0 := by
    simp_rw [kirchhoffFlux_def, hprop v, mul_assoc, ← mul_finsum, ← kirchhoffFlux_def, hg v]
    exact mul_zero _
  have h1 := G.integral_secondDeriv_mul_eq_neg_edgeDirichletBilinear_sub c σsq hσ hU2 hW2 hU hW
  have h2 := G.integral_secondDeriv_mul_eq_neg_edgeDirichletBilinear_sub c σsq hσ hW2 hU2 hW hU
  simp_rw [hcK u huK, hcK w hwK, mul_zero, Finset.sum_const_zero, sub_zero] at h1 h2
  exact ⟨h1, by rw [h1, h2, G.edgeDirichletBilinear_symm]⟩

/-- Dissipativity $-\mathcal{E}_c(u, u) \le 0$ under vertexwise proportionality and $c \ge 0$. -/
theorem dissipative_of_proportional_weights [Finite V] {c : BEdge → ℝ} (hc : ∀ e, 0 ≤ c e) (σsq :
    BEdge → ℝ) (hσ : ∀ e, σsq e ≠ 0) (α : (v : V) → G.IncidHalfEdge v → ℝ) (κ : V → ℝ) (hprop : ∀ v
    (h : G.IncidHalfEdge v), G.compactHalfEdgeWeight c h = κ v * α v h) {u : G.Point → ℝ} {U : BEdge
    → ℝ → ℝ} (hU2 : ∀ e, ContDiff ℝ 2 (U e)) (hU : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e t)
    = U e t) (huK : ∀ v, G.kirchhoffFlux (α v) u = 0) : G.edgeGeneratorPairing c σsq U U ≤ 0 := by
  rw [(G.symmetric_of_proportional_weights c σsq hσ α κ hprop hU2 hU2 hU hU huK huK).1]
  exact neg_nonpos.mpr (G.edgeDirichletBilinear_self_nonneg hc u)
end CompactGraphGreen
private noncomputable def bumpCutoff (r t : ℝ) : ℝ := smoothTransition (2 - 3 * t / r)

private lemma contDiff_bumpCutoff (r : ℝ) {n : ℕ∞} : ContDiff ℝ n (bumpCutoff r) :=
    smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const
    r))

private lemma jets_of_eventuallyEq {f g : ℝ → ℝ} {z : ℝ} (hev : f =ᶠ[𝓝 z] g) : f z = g z ∧ deriv f z
    = deriv g z ∧ deriv (deriv f) z = deriv (deriv g) z := by
  obtain ⟨s, hs, hopen, hz⟩ := eventually_nhds_iff.mp hev
  have hevd : deriv f =ᶠ[𝓝 z] deriv g := eventually_nhds_iff.mpr ⟨s,
    fun t ht ↦ (EqOn.eventuallyEq_of_mem hs (hopen.mem_nhds ht)).deriv_eq, hopen, hz⟩
  exact ⟨hs z hz, hev.deriv_eq, hevd.deriv_eq⟩

private noncomputable def twoPointBump (L a b c d t : ℝ) : ℝ := (a + b * t) * bumpCutoff (L / 2) t +
    (c + d * (L - t)) * bumpCutoff (L / 2) (L - t)

private lemma twoPoint_linear_bump_jets {L a b c d : ℝ} (hL : 0 < L) :
    let f := twoPointBump L a b c d
    ContDiff ℝ 2 f ∧ f 0 = a ∧ f L = c ∧ deriv f 0 = b ∧ deriv f L = -d ∧
      deriv (deriv f) 0 = 0 ∧ deriv (deriv f) L = 0 := by
  intro f; have hr : 0 < L / 2 := half_pos hL
  have hcd : ContDiff ℝ 2 f := ((contDiff_const.add (contDiff_const.mul contDiff_id)).mul
    (contDiff_bumpCutoff _)).add ((contDiff_const.add (contDiff_const.mul (contDiff_const.sub
    contDiff_id))).mul ((contDiff_bumpCutoff _).comp (contDiff_const.sub contDiff_id)))
  have hev0 : f =ᶠ[𝓝 0] fun t ↦ a + b * t := by
    filter_upwards [Iio_mem_nhds (by positivity : (0 : ℝ) < L / 6)] with t ht
    have hle1 := (div_le_one hr).mpr (by linarith [ht.out] : 3 * t ≤ L / 2)
    have hle2 := (le_div_iff₀ hr).mpr (by linarith [ht.out] : 2 * (L / 2) ≤ 3 * (L - t))
    have h1 : bumpCutoff (L / 2) t = 1 := smoothTransition.one_of_one_le (by linarith)
    have h2 : bumpCutoff (L / 2) (L - t) = 0 := smoothTransition.zero_of_nonpos (by linarith)
    dsimp [f, twoPointBump]; rw [h1, h2]; ring
  have hevL : f =ᶠ[𝓝 L] fun t ↦ c + d * (L - t) := by
    filter_upwards [Ioi_mem_nhds (by linarith : 5 * L / 6 < L)] with t ht
    have hle1 := (le_div_iff₀ hr).mpr (by linarith [ht.out] : 2 * (L / 2) ≤ 3 * t)
    have hle2 := (div_le_one hr).mpr (by linarith [ht.out] : 3 * (L - t) ≤ L / 2)
    have h1 : bumpCutoff (L / 2) t = 0 := smoothTransition.zero_of_nonpos (by linarith)
    have h2 : bumpCutoff (L / 2) (L - t) = 1 := smoothTransition.one_of_one_le (by linarith)
    dsimp [f, twoPointBump]; rw [h1, h2]; ring
  obtain ⟨hf0, hdf0, hddf0⟩ := jets_of_eventuallyEq hev0
  obtain ⟨hfL, hdfL, hddfL⟩ := jets_of_eventuallyEq hevL
  have hd1 : deriv (fun t : ℝ ↦ a + b * t) = fun _ ↦ b := funext fun t ↦
    (((hasDerivAt_const t a).add ((hasDerivAt_id t).const_mul b)).congr_deriv (by ring)).deriv
  have hd2 : deriv (fun t : ℝ ↦ c + d * (L - t)) = fun _ ↦ -d := funext fun t ↦
    (((hasDerivAt_const t c).add (((hasDerivAt_const t L).sub (hasDerivAt_id t)).const_mul
      d)).congr_deriv (by ring)).deriv
  exact ⟨hcd, by simpa using hf0, by simpa using hfL, by rw [hdf0, hd1], by rw [hdfL, hd2],
    by rw [hddf0, hd1, deriv_const], by rw [hddfL, hd2, deriv_const]⟩

private lemma realize_kirchhoff_observable [IsEmpty Ray] (σsq : BEdge → ℝ) (α : (w : V) →
    G.IncidHalfEdge w → ℝ) (φ : V → ℝ) (ξ : (w : V) → G.IncidHalfEdge w → ℝ) (hflux : ∀ v, ∑ᶠ h, α v
    h * ξ v h = 0) : ∃ (u : G.Point → ℝ) (U : BEdge → ℝ → ℝ), G.InKirchhoffDomain (fun _ ↦ 0) (fun e
    _ ↦ σsq e) (fun _ ↦ 0) (fun _ ↦ 0) α u ∧ (∀ e, ContDiff ℝ 2 (U e) ∧ ∀ t ∈ Icc 0 (G.edgeLen e), u
    (G.edgeMap e t) = U e t) ∧ (∀ v, u (.vertex v) = φ v) ∧ (∀ v h, G.outwardDeriv u h = ξ v h) :=
    by
  let U (e : BEdge) : ℝ → ℝ := twoPointBump (G.edgeLen e) (φ (G.src e)) (ξ (G.src e) (.outEdge e
    rfl)) (φ (G.tgt e)) (ξ (G.tgt e) (.inEdge e rfl))
  let u : G.Point → ℝ := G.mkFun φ U (fun r _ ↦ False.elim (IsEmpty.false r))
  have hjets (e : BEdge) := twoPoint_linear_bump_jets (a := φ (G.src e)) (b := ξ (G.src e) (.outEdge
    e rfl)) (c := φ (G.tgt e)) (d := ξ (G.tgt e) (.inEdge e rfl)) (G.edgeLen_pos e)
  have hu_map (e : BEdge) (t : ℝ) (ht : t ∈ Icc 0 (G.edgeLen e)) : u (G.edgeMap e t) = U e t :=
    G.mkFun_edgeMap _ _ _ e (hjets e).2.1 (hjets e).2.2.1 ht
  have hu_out (v : V) (h : G.IncidHalfEdge v) : G.outwardDeriv u h = ξ v h := by
    rcases h with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨r, _⟩
    · rw [G.outwardDeriv_outEdge_eq rfl ((hjets e).1.differentiable two_ne_zero 0) (hu_map e),
        (hjets e).2.2.2.1]
    · rw [G.outwardDeriv_inEdge_eq rfl ((hjets e).1.differentiable two_ne_zero (G.edgeLen e))
        (hu_map e), (hjets e).2.2.2.2.1, neg_neg]
    · exact False.elim (IsEmpty.false r)
  refine ⟨u, U, ⟨⟨U, fun r ↦ False.elim (IsEmpty.false r), fun _ ↦ 0, fun e ↦ ⟨(hjets e).1, hu_map
    e⟩, fun r ↦ False.elim (IsEmpty.false r), fun e ↦ ?_, fun r ↦ False.elim (IsEmpty.false r)⟩, fun
    v ↦ ?_⟩, fun e ↦ ⟨(hjets e).1, hu_map e⟩, fun _ ↦ rfl, hu_out⟩
  · have h0 := (hjets e).2.2.2.2.2.1; have hL := (hjets e).2.2.2.2.2.2
    dsimp only [U]; rw [diffusionGenerator_zero_drift, diffusionGenerator_zero_drift, h0, hL]
    exact ⟨mul_zero _, mul_zero _⟩
  · rw [kirchhoffFlux_def]; simp_rw [hu_out v]; exact hflux v

/-- Smooth bump test functions in `G.InKirchhoffDomain` breaking $L^2$-symmetry. -/
theorem exists_kirchhoffDomain_asymmetric_of_not_proportional [Finite V] [Fintype BEdge] [IsEmpty
    Ray] (c σsq : BEdge → ℝ) (hσ : ∀ e, σsq e ≠ 0) (α : (v : V) → G.IncidHalfEdge v → ℝ) {v₀ : V}
    {h₁ h₂ : G.IncidHalfEdge v₀} (hne_prop : G.compactHalfEdgeWeight c h₁ * α v₀ h₂ ≠
    G.compactHalfEdgeWeight c h₂ * α v₀ h₁) : ∃ (u w : G.Point → ℝ) (U W : BEdge → ℝ → ℝ),
    G.InKirchhoffDomain (fun _ ↦ 0) (fun e _ ↦ σsq e) (fun _ ↦ 0) (fun _ ↦ 0) α u ∧
    G.InKirchhoffDomain (fun _ ↦ 0) (fun e _ ↦ σsq e) (fun _ ↦ 0) (fun _ ↦ 0) α w ∧ (∀ e, ContDiff ℝ
    2 (U e) ∧ ∀ t ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e t) = U e t) ∧ (∀ e, ContDiff ℝ 2 (W e) ∧ ∀ t
    ∈ Icc 0 (G.edgeLen e), w (G.edgeMap e t) = W e t) ∧ G.edgeGeneratorPairing c σsq U W ≠
    G.edgeGeneratorPairing c σsq W U := by
  classical
  cases nonempty_fintype V; have : Fintype Ray := Fintype.ofIsEmpty
  have hh12 : h₁ ≠ h₂ := fun heq ↦ hne_prop (by rw [heq]); have hh21 : h₂ ≠ h₁ := hh12.symm
  have : Fintype (G.IncidHalfEdge v₀) := Fintype.ofEquiv _ (G.incidHalfEdgeEquivSum v₀).symm
  let ξ₀ (h : G.IncidHalfEdge v₀) : ℝ := if h = h₁ then α v₀ h₂ else if h = h₂ then -α v₀ h₁ else 0
  have h0 (g : G.IncidHalfEdge v₀ → ℝ) (x : G.IncidHalfEdge v₀) (hx1 : x ≠ h₁) (hx2 : x ≠ h₂) :
      g x * ξ₀ x = 0 := by simp [ξ₀, hx1, hx2]
  have hξ₀_α : ∑ᶠ h, α v₀ h * ξ₀ h = 0 := by
    rw [finsum_eq_sum_of_fintype, sum_pair_support hh12 _ (h0 _)]
    simp only [ξ₀, ↓reduceIte, hh21]; ring
  have hξ₀_c : ∑ᶠ h, G.compactHalfEdgeWeight c h * ξ₀ h ≠ 0 := by
    rw [finsum_eq_sum_of_fintype, sum_pair_support hh12 _ (h0 _)]
    simp only [ξ₀, ↓reduceIte, hh21, mul_neg, ← sub_eq_add_neg]; exact sub_ne_zero.mpr hne_prop
  let ξ (v : V) (h : G.IncidHalfEdge v) : ℝ := if hv : v = v₀ then ξ₀ (hv ▸ h) else 0
  have hξ_flux (v : V) : ∑ᶠ h, α v h * ξ v h = 0 := by
    by_cases hv : v = v₀; · subst hv; simpa [ξ] using hξ₀_α
    · simp [ξ, hv]
  obtain ⟨u, U, huD, hU, huV, hu_out⟩ := G.realize_kirchhoff_observable σsq α (fun _ ↦ 0) ξ hξ_flux
  obtain ⟨w, W, hwD, hW, hwV, _⟩ := G.realize_kirchhoff_observable σsq α
    (fun v ↦ if v = v₀ then 1 else 0) (fun _ _ ↦ 0) (fun _ ↦ by simp)
  refine ⟨u, w, U, W, huD, hwD, hU, hW, fun hsym ↦ ?_⟩
  have hgl := G.green_lagrange_identity c σsq hσ (fun e ↦ (hU e).1) (fun e ↦ (hW e).1) (fun e ↦ (hU
    e).2) (fun e ↦ (hW e).2)
  rw [G.sum_generator_antisym_eq_pairing_sub c σsq (fun e ↦ (hU e).1) (fun e ↦ (hW e).1), hsym,
    sub_self] at hgl
  simp_rw [huV, zero_mul, zero_sub, Finset.sum_neg_distrib, hwV] at hgl
  rw [Finset.sum_eq_single v₀ (fun v _ hv ↦ by simp [hv])
    (fun h ↦ False.elim (h (Finset.mem_univ v₀)))] at hgl
  simp only [↓reduceIte, one_mul, kirchhoffFlux_def] at hgl
  simp_rw [hu_out v₀] at hgl; simp only [ξ, ↓reduceDIte] at hgl; exact hξ₀_c (by linarith)
end GraphGreenSymmetry
section WalkProducts
variable {G : MetricGraph V BEdge Ray}
/-- Product of forward transmission weights $\prod_{k=1}^n \alpha_{v_{k-1}}(h_k^-)$ along `p`. -/
def Walk.fwdWeightProd (α : (v : V) → G.IncidHalfEdge v → ℝ) : ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil _ => 1 | _, _, .consFwd e hs _ p => α _ (.outEdge e hs) * p.fwdWeightProd α
  | _, _, .consBwd e ht _ p => α _ (.inEdge e ht) * p.fwdWeightProd α

/-- Unfolding equation for `MetricGraph.Walk.fwdWeightProd`. -/
lemma Walk.fwdWeightProd_def (α : (v : V) → G.IncidHalfEdge v → ℝ) {u v : V} (p : G.Walk u v) :
    p.fwdWeightProd α = match p with
      | .nil _ => 1 | .consFwd e hs _ q => α _ (.outEdge e hs) * q.fwdWeightProd α
      | .consBwd e ht _ q => α _ (.inEdge e ht) * q.fwdWeightProd α := by cases p <;> rfl

/-- The forward weight product of an empty walk is `1`. -/
@[simp, grind =] lemma Walk.fwdWeightProd_nil (α : (v : V) → G.IncidHalfEdge v → ℝ) (u : V) :
    (Walk.nil (G := G) u).fwdWeightProd α = 1 := rfl

/-- Forward weight product along a forward edge step multiplies by the outgoing weight at `u`. -/
@[simp, grind =] lemma Walk.fwdWeightProd_consFwd (α : (v : V) → G.IncidHalfEdge v → ℝ) {u v w : V}
    (e : BEdge) (hs : G.src e = u) (ht : G.tgt e = v) (p : G.Walk v w) : (Walk.consFwd e hs ht
    p).fwdWeightProd α = α u (.outEdge e hs) * p.fwdWeightProd α := rfl

/-- Forward weight product along a backward edge step multiplies by the incoming weight at `u`. -/
@[simp, grind =] lemma Walk.fwdWeightProd_consBwd (α : (v : V) → G.IncidHalfEdge v → ℝ) {u v w : V}
    (e : BEdge) (ht : G.tgt e = u) (hs : G.src e = v) (p : G.Walk v w) : (Walk.consBwd e ht hs
    p).fwdWeightProd α = α u (.inEdge e ht) * p.fwdWeightProd α := rfl

/-- Product of backward transmission weights $\prod_{k=1}^n \alpha_{v_k}(h_k^+)$ along `p`. -/
def Walk.bwdWeightProd (α : (v : V) → G.IncidHalfEdge v → ℝ) : ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil _ => 1 | _, _, .consFwd e _ ht p => α _ (.inEdge e ht) * p.bwdWeightProd α
  | _, _, .consBwd e _ hs p => α _ (.outEdge e hs) * p.bwdWeightProd α

/-- Unfolding equation for `MetricGraph.Walk.bwdWeightProd`. -/
lemma Walk.bwdWeightProd_def (α : (v : V) → G.IncidHalfEdge v → ℝ) {u v : V} (p : G.Walk u v) :
    p.bwdWeightProd α = match p with
      | .nil _ => 1 | .consFwd e _ ht q => α _ (.inEdge e ht) * q.bwdWeightProd α
      | .consBwd e _ hs q => α _ (.outEdge e hs) * q.bwdWeightProd α := by cases p <;> rfl

/-- The backward weight product of an empty walk is `1`. -/
@[simp, grind =] lemma Walk.bwdWeightProd_nil (α : (v : V) → G.IncidHalfEdge v → ℝ) (u : V) :
    (Walk.nil (G := G) u).bwdWeightProd α = 1 := rfl

/-- Backward weight product along a forward edge step multiplies by the incoming weight at `v`. -/
@[simp, grind =] lemma Walk.bwdWeightProd_consFwd (α : (v : V) → G.IncidHalfEdge v → ℝ) {u v w : V}
    (e : BEdge) (hs : G.src e = u) (ht : G.tgt e = v) (p : G.Walk v w) : (Walk.consFwd e hs ht
    p).bwdWeightProd α = α v (.inEdge e ht) * p.bwdWeightProd α := rfl

/-- Backward weight product along a backward edge step multiplies by the outgoing weight at `v`. -/
@[simp, grind =] lemma Walk.bwdWeightProd_consBwd (α : (v : V) → G.IncidHalfEdge v → ℝ) {u v w : V}
    (e : BEdge) (ht : G.tgt e = u) (hs : G.src e = v) (p : G.Walk v w) : (Walk.consBwd e ht hs
    p).bwdWeightProd α = α v (.outEdge e hs) * p.bwdWeightProd α := rfl

private lemma walk_potential_fwdWeightProd_eq {c : BEdge → ℝ} {α : (v : V) → G.IncidHalfEdge v → ℝ}
    {κ : V → ℝ} (hprop : ∀ v (h : G.IncidHalfEdge v), G.compactHalfEdgeWeight c h = κ v * α v h) {u
    v : V} (p : G.Walk u v) : κ u * p.fwdWeightProd α = κ v * p.bwdWeightProd α := by
  induction p with
  | nil _ => rfl
  | @consFwd u' v' _ e hs ht q ih =>
    have h1 := hprop u' (.outEdge e hs); have h2 := hprop v' (.inEdge e ht)
    simp only [compactHalfEdgeWeight_outEdge, compactHalfEdgeWeight_inEdge] at h1 h2
    rw [Walk.fwdWeightProd_consFwd, Walk.bwdWeightProd_consFwd]
    linear_combination α v' (.inEdge e ht) * ih + q.fwdWeightProd α * (h1.symm.trans h2)
  | @consBwd u' v' _ e ht hs q ih =>
    have h1 := hprop u' (.inEdge e ht); have h2 := hprop v' (.outEdge e hs)
    simp only [compactHalfEdgeWeight_inEdge, compactHalfEdgeWeight_outEdge] at h1 h2
    rw [Walk.fwdWeightProd_consBwd, Walk.bwdWeightProd_consBwd]
    linear_combination α v' (.outEdge e hs) * ih + q.fwdWeightProd α * (h1.symm.trans h2)
end WalkProducts
/-- Kolmogorov's cycle criterion: `p.fwdWeightProd α = p.bwdWeightProd α` along closed walks. -/
theorem kolmogorov_cycle_weight_prod_eq (G : MetricGraph V BEdge Ray) {c :
    BEdge → ℝ} {α : (v : V) → G.IncidHalfEdge v → ℝ} {κ : V → ℝ} (hprop : ∀ v (h : G.IncidHalfEdge
    v), G.compactHalfEdgeWeight c h = κ v * α v h) {v₀ : V} (hκ : 0 < κ v₀) (p : G.Walk v₀ v₀) :
    p.fwdWeightProd α = p.bwdWeightProd α := mul_left_cancel₀ hκ.ne'
    (walk_potential_fwdWeightProd_eq hprop p)

/-- Converse Kolmogorov potential criterion constructing positive edge conductances from `κ`. -/
theorem exists_conductance_of_vertex_potential (G : MetricGraph V BEdge Ray) [IsEmpty Ray] {α : (v :
    V) → G.IncidHalfEdge v → ℝ} (hα_pos : ∀ v h, 0 < α v h) {κ : V → ℝ} (hκ_pos : ∀ v, 0 < κ v)
    (hbal : ∀ e : BEdge, κ (G.src e) * α (G.src e) (.outEdge e rfl) = κ (G.tgt e) * α (G.tgt e)
    (.inEdge e rfl)) : ∃ c : BEdge → ℝ, (∀ e, 0 < c e) ∧ ∀ v (h : G.IncidHalfEdge v),
    G.compactHalfEdgeWeight c h = κ v * α v h := by
  refine ⟨fun e ↦ κ (G.src e) * α (G.src e) (.outEdge e rfl), fun _ ↦ mul_pos (hκ_pos _) (hα_pos _
    _), fun v h ↦ ?_⟩
  rcases h with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨r, _⟩ <;>
    first | rfl | exact hbal e | exact False.elim (IsEmpty.false r)

/-- Unit $2$-bridge metric graph $\mathcal{G}_{\mathrm{b}}(2; 1)$ on `Bool` vertices and edges. -/
def unitTwoBridgeGraph : MetricGraph Bool Bool Empty := ofEdgeLen (fun _ ↦ false) (fun _ ↦ true)
    (fun _ ↦ 1) (fun _ ↦ zero_lt_one) Empty.elim

/-- Unfolding equation for `MetricGraph.unitTwoBridgeGraph`. -/
lemma unitTwoBridgeGraph_def : unitTwoBridgeGraph = ofEdgeLen (fun _ ↦ false) (fun _ ↦ true) (fun _
    ↦ 1) (fun _ ↦ zero_lt_one) Empty.elim := rfl

/-- Every edge of `unitTwoBridgeGraph` has source vertex `false`. -/
@[simp] lemma unitTwoBridgeGraph_src (e : Bool) : unitTwoBridgeGraph.src e = false := rfl

/-- Every edge of `unitTwoBridgeGraph` has target vertex `true`. -/
@[simp] lemma unitTwoBridgeGraph_tgt (e : Bool) : unitTwoBridgeGraph.tgt e = true := rfl

/-- Every edge of `unitTwoBridgeGraph` has unit length `1`. -/
@[simp] lemma unitTwoBridgeGraph_edgeLen (e : Bool) : unitTwoBridgeGraph.edgeLen e = 1 := rfl

/-- Asymmetric skew transmission weights $(3/4, 1/4)$ at `false` and $(1/2, 1/2)$ at `true`. -/
noncomputable def unitTwoBridgeAsymWeight : ∀ {v : Bool}, unitTwoBridgeGraph.IncidHalfEdge v → ℝ
  | _, .outEdge false _ => 3 / 4 | _, .outEdge true _ => 1 / 4
  | _, .inEdge _ _ => 1 / 2 | _, .ray r _ => Empty.elim r

/-- Unfolding equation for `MetricGraph.unitTwoBridgeAsymWeight`. -/
lemma unitTwoBridgeAsymWeight_def {v : Bool} (h : unitTwoBridgeGraph.IncidHalfEdge v) :
    unitTwoBridgeAsymWeight h = match h with
      | .outEdge false _ => 3 / 4 | .outEdge true _ => 1 / 4
      | .inEdge _ _ => 1 / 2 | .ray r _ => Empty.elim r :=
  match h with | .outEdge false _ | .outEdge true _ | .inEdge _ _ => rfl | .ray r _ => Empty.elim r

/-- The asymmetric weight on the outgoing half-edge of edge `false` equals `3 / 4`. -/
@[simp, grind =] lemma unitTwoBridgeAsymWeight_outEdge_false {v : Bool} (h : unitTwoBridgeGraph.src
    false = v) : unitTwoBridgeAsymWeight (.outEdge false h) = 3 / 4 := rfl

/-- The asymmetric weight on the outgoing half-edge of edge `true` equals `1 / 4`. -/
@[simp, grind =] lemma unitTwoBridgeAsymWeight_outEdge_true {v : Bool} (h : unitTwoBridgeGraph.src
    true = v) : unitTwoBridgeAsymWeight (.outEdge true h) = 1 / 4 := rfl

/-- The asymmetric weight on either incoming half-edge at vertex `true` equals `1 / 2`. -/
@[simp, grind =] lemma unitTwoBridgeAsymWeight_inEdge {v : Bool} (e : Bool) (h :
    unitTwoBridgeGraph.tgt e = v) : unitTwoBridgeAsymWeight (.inEdge e h) = 1 / 2 := rfl

/-- `unitTwoBridgeAsymWeight` is a strictly positive skew transmission weight at every vertex. -/
theorem isPosSkewTransmissionWeight_unitTwoBridgeAsymWeight (v : Bool) :
    unitTwoBridgeGraph.IsPosSkewTransmissionWeight (unitTwoBridgeAsymWeight (v := v)) := by
  have hsum := unitTwoBridgeGraph.sum_finsum_incidHalfEdge_eq_sum_edges (fun w h ↦ if w = v then
    unitTwoBridgeAsymWeight h else 0)
  rw [Fintype.sum_bool, Fintype.sum_bool] at hsum; refine ⟨fun h ↦ ?_, ?_⟩
  · refine match h with
      | .outEdge false _ | .outEdge true _ | .inEdge _ _ => by norm_num
      | .ray r _ => Empty.elim r
  · cases v
    · simp only [Bool.true_eq_false, ↓reduceIte, unitTwoBridgeGraph_src, unitTwoBridgeGraph_tgt,
        finsum_zero, zero_add, add_zero] at hsum
      change _ = (1 / 4 : ℝ) + 3 / 4 at hsum; linarith
    · simp only [Bool.false_eq_true, ↓reduceIte, unitTwoBridgeGraph_src, unitTwoBridgeGraph_tgt,
        finsum_zero, zero_add, add_zero] at hsum
      change _ = (1 / 2 : ℝ) + 1 / 2 at hsum; linarith

/-- Irreversible cyclic flux obstruction on `unitTwoBridgeGraph` for $c > 0$, $\sigma^2 \ne 0$. -/
theorem not_exists_symmetric_weights_unitTwoBridgeGraph (c σsq : Bool → ℝ) (hc : ∀ e, 0 < c e) (hσ :
    ∀ e, σsq e ≠ 0) : (¬ ∃ κ : Bool → ℝ, ∀ v h, unitTwoBridgeGraph.compactHalfEdgeWeight c h = κ v *
    unitTwoBridgeAsymWeight (v := v) h) ∧ ∃ (u w : unitTwoBridgeGraph.Point → ℝ) (U W : Bool → ℝ →
    ℝ), unitTwoBridgeGraph.InKirchhoffDomain (fun _ ↦ 0) (fun e _ ↦ σsq e) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun v ↦ unitTwoBridgeAsymWeight (v := v)) u ∧ unitTwoBridgeGraph.InKirchhoffDomain (fun _ ↦ 0)
    (fun e _ ↦ σsq e) (fun _ ↦ 0) (fun _ ↦ 0) (fun v ↦ unitTwoBridgeAsymWeight (v := v)) w ∧ (∀ e,
    ContDiff ℝ 2 (U e) ∧ ∀ t ∈ Icc 0 (unitTwoBridgeGraph.edgeLen e), u (unitTwoBridgeGraph.edgeMap e
    t) = U e t) ∧ (∀ e, ContDiff ℝ 2 (W e) ∧ ∀ t ∈ Icc 0 (unitTwoBridgeGraph.edgeLen e), w
    (unitTwoBridgeGraph.edgeMap e t) = W e t) ∧ unitTwoBridgeGraph.edgeGeneratorPairing c σsq U W ≠
    unitTwoBridgeGraph.edgeGeneratorPairing c σsq W U := by
  have hc0 := hc false; have hc1 := hc true; refine ⟨fun ⟨κ, hκ⟩ ↦ ?_, ?_⟩
  · let cyc : unitTwoBridgeGraph.Walk false false :=
      .consFwd false rfl rfl (.consBwd true rfl rfl (.nil false))
    have h := hκ false (.outEdge false rfl); change c false = κ false * (3 / 4 : ℝ) at h
    have hprod := unitTwoBridgeGraph.kolmogorov_cycle_weight_prod_eq hκ (by linarith) cyc
    change (3 / 4 : ℝ) * ((1 / 2) * 1) = (1 / 2) * ((1 / 4) * 1) at hprod; norm_num at hprod
  · by_cases hL : c false * (1 / 4 : ℝ) = c true * (3 / 4 : ℝ)
    · refine unitTwoBridgeGraph.exists_kirchhoffDomain_asymmetric_of_not_proportional c σsq hσ
        (fun v ↦ unitTwoBridgeAsymWeight (v := v)) (h₁ := .inEdge false rfl)
        (h₂ := .inEdge true rfl) ?_
      change c false * (1 / 2 : ℝ) ≠ c true * (1 / 2 : ℝ); linarith
    · exact unitTwoBridgeGraph.exists_kirchhoffDomain_asymmetric_of_not_proportional c σsq hσ
        (fun v ↦ unitTwoBridgeAsymWeight (v := v)) (h₁ := .outEdge false rfl)
        (h₂ := .outEdge true rfl) hL

/-- A function continuous on `[a, b]` with zero derivative on `(a, b)` is constant on `[a, b]`. -/
lemma eq_const_on_Icc_of_deriv_eq_zero {h : ℝ → ℝ} {a b : ℝ}
    (hh_cont : ContinuousOn h (Icc a b))
    (hh_diff : DifferentiableOn ℝ h (Ioo a b))
    (hh_deriv : ∀ x ∈ Ioo a b, deriv h x = 0) :
    ∀ x ∈ Icc a b, h x = h a := fun x hx ↦ by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · rfl
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope h hax
      (hh_cont.mono (Icc_subset_Icc_right hx.2)) (hh_diff.mono (Ioo_subset_Ioo_right hx.2))
    have h0 : (h x - h a) / (x - a) = 0 := hslope.symm.trans (hh_deriv c ⟨hc.1, hc.2.trans_le hx.2⟩)
    linarith [(div_eq_zero_iff.mp h0).resolve_right (sub_ne_zero.mpr hax.ne')]

/-- A function continuous on `[0, R]` (`R > 0`) with zero second derivative on `(0, R)` is
affine on `[0, R]`: `f r = f 0 + (f R - f 0) * (r / R)`. -/
lemma eq_affine_on_Icc_of_second_deriv_eq_zero {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf_cont : ContinuousOn f (Icc 0 R))
    (hf_diff : DifferentiableOn ℝ f (Ioo 0 R))
    (hf_d2_diff : DifferentiableOn ℝ (deriv f) (Ioo 0 R))
    (hf_d2 : ∀ r ∈ Ioo 0 R, deriv (deriv f) r = 0) :
    ∀ r ∈ Icc 0 R, f r = f 0 + (f R - f 0) * (r / R) := by
  let m := deriv f (R / 2)
  have hm_mid : R / 2 ∈ Ioo 0 R := ⟨by linarith, by linarith⟩
  let g : ℝ → ℝ := fun x ↦ f x - m * x
  have hg_cont : ContinuousOn g (Icc 0 R) :=
    hf_cont.sub (continuousOn_const.mul continuousOn_id)
  have hg_d1 : ∀ x ∈ Ioo 0 R, HasDerivAt g (deriv f x - m) x := fun x hx ↦
    (hf_diff.differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt.sub
      (by simpa using (hasDerivAt_id x).const_mul m)
  have hg_const := eq_const_on_Icc_of_deriv_eq_zero hg_cont
    (fun x hx ↦ (hg_d1 x hx).differentiableAt.differentiableWithinAt) fun x hx ↦ by
      rw [(hg_d1 x hx).deriv,
        isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hf_d2_diff hf_d2 hx hm_mid,
        sub_self]
  have hR_eq := hg_const R ⟨hR.le, le_rfl⟩; dsimp only [g] at hR_eq
  have hm_val : m = (f R - f 0) / R := by rw [eq_div_iff hR.ne']; linarith
  intro r hr; have hr_eq := hg_const r hr; dsimp only [g] at hr_eq
  rw [show f r = f 0 + m * r by linarith, hm_val]; ring

private lemma derivWithin_Ici_nonpos_of_max {f : ℝ → ℝ} (hf : DifferentiableWithinAt ℝ f (Ici 0) 0)
    (hmax : ∀ s ≥ 0, f s ≤ f 0) : derivWithin f (Ici 0) 0 ≤ 0 := by
  have hd := hf.hasDerivWithinAt; rw [hasDerivWithinAt_iff_tendsto_slope] at hd
  rw [show Ici (0 : ℝ) \ {0} = Ioi 0 by ext; simp [lt_iff_le_and_ne, eq_comm]] at hd
  refine le_of_tendsto hd ?_; filter_upwards [self_mem_nhdsWithin] with x hx; rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax x hx.out.le)) (sub_nonneg.mpr
    hx.out.le)

private lemma deriv_nonneg_right_of_subharmonic {b a U : ℝ → ℝ} {a₀ L t₀ : ℝ}
    (hb : Continuous b) (ha₀ : 0 < a₀) (ha_lb : ∀ t ∈ Ioo 0 L, a₀ ≤ a t)
    (hU : ContDiff ℝ 2 U) (hsub : ∀ t ∈ Ioo 0 L, 0 ≤ diffusionGenerator b a U t)
    (ht₀ : t₀ ∈ Icc 0 L) (hd0 : deriv U t₀ = 0) : ∀ s ∈ Ioo t₀ L, 0 ≤ deriv U s := by
  intro s hs; by_contra hlt; push Not at hlt
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := 0) (b := L)).bddAbove_image
    (continuous_abs.comp hb).continuousOn
  set B' := max B 0; set K := 2 * B' / a₀
  have hK0 : 0 ≤ K := div_nonneg (mul_nonneg zero_le_two (le_max_right B 0)) ha₀.le
  have hd_cont : Continuous (deriv U) := hU.continuous_deriv one_le_two
  let S : Set ℝ := Icc t₀ s ∩ {x | 0 ≤ deriv U x}
  have hS_ne : S.Nonempty := ⟨t₀, ⟨le_rfl, hs.1.le⟩, hd0.ge⟩
  have hS_bdd : BddAbove S := ⟨s, fun x hx ↦ hx.1.2⟩
  set s₀ := sSup S
  have hs₀_mem : s₀ ∈ S := (isClosed_Icc.inter (isClosed_le continuous_const hd_cont)).csSup_mem
    hS_ne hS_bdd
  have hs₀_lt : s₀ < s := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦
    not_lt_of_ge (heq ▸ hs₀_mem.2 : 0 ≤ deriv U s) hlt
  have hneg_on : ∀ x ∈ Ioo s₀ s, deriv U x < 0 := fun x hx ↦ by
    by_contra hx0; push Not at hx0
    exact not_lt_of_ge (le_csSup hS_bdd ⟨⟨hs₀_mem.1.1.trans hx.1.le, hx.2.le⟩, hx0⟩) hx.1
  let g : ℝ → ℝ := fun x ↦ Real.exp (-K * x) * deriv U x
  have hg_cont : ContinuousOn g (Icc s₀ s) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hd_cont).continuousOn
  have hg_deriv : ∀ x ∈ Ioo s₀ s,
      HasDerivAt g (Real.exp (-K * x) * (deriv (deriv U) x - K * deriv U x)) x := fun x _ ↦
    ((((hasDerivAt_id x).const_mul (-K)).exp.mul
      (hU.differentiable_deriv_two x).hasDerivAt)).congr_deriv (by simp only [id_eq]; ring)
  have hg_mono : MonotoneOn g (Icc s₀ s) := monotoneOn_of_deriv_nonneg (convex_Icc s₀ s) hg_cont
    (fun x hx ↦ by
      rw [interior_Icc] at hx; exact (hg_deriv x hx).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by
      rw [interior_Icc] at hx; rw [(hg_deriv x hx).deriv]
      have hx_Ioo : x ∈ Ioo 0 L :=
        ⟨ht₀.1.trans_lt (hs₀_mem.1.1.trans_lt hx.1), hx.2.trans_le hs.2.le⟩
      have hbx : |b x| ≤ B' :=
        (hB (mem_image_of_mem _ ⟨hx_Ioo.1.le, hx_Ioo.2.le⟩)).trans (le_max_left B 0)
      have hdx_neg : deriv U x < 0 := hneg_on x hx
      have hbd : b x * deriv U x ≤ B' * (-deriv U x) := (le_abs_self _).trans <| by
        rw [abs_mul, abs_of_neg hdx_neg]; exact mul_le_mul_of_nonneg_right hbx (by linarith)
      have hgen := hsub x hx_Ioo; rw [diffusionGenerator_apply] at hgen
      have hdd : K * deriv U x ≤ deriv (deriv U) x := by
        by_cases h2 : 0 ≤ deriv (deriv U) x
        · exact (mul_nonpos_of_nonneg_of_nonpos hK0 hdx_neg.le).trans h2
        · push Not at h2
          have hm : (1 / 2 : ℝ) * a x * deriv (deriv U) x ≤ (1 / 2) * a₀ * deriv (deriv U) x := by
            nlinarith [ha_lb x hx_Ioo]
          rw [div_mul_eq_mul_div, div_le_iff₀ ha₀]; linarith
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hdd)
  have hle_gs := hg_mono ⟨le_rfl, hs₀_lt.le⟩ ⟨hs₀_lt.le, le_rfl⟩ hs₀_lt.le
  linarith [mul_nonneg (Real.exp_pos (-K * s₀)).le hs₀_mem.2,
    mul_neg_of_pos_of_neg (Real.exp_pos (-K * s)) hlt]

private lemma const_on_Icc_of_endpoint_or_interior_max {b a U : ℝ → ℝ} {a₀ L M t₀ : ℝ}
    (hb : Continuous b) (ha₀ : 0 < a₀) (ha_lb : ∀ t ∈ Ioo 0 L, a₀ ≤ a t) (hU : ContDiff ℝ 2 U)
    (hsub : ∀ t ∈ Ioo 0 L, 0 ≤ diffusionGenerator b a U t) (hle : ∀ t ∈ Icc 0 L, U t ≤ M)
    (ht₀ : t₀ ∈ Icc 0 L) (hmax : U t₀ = M) (hd0 : deriv U t₀ = 0) : ∀ t ∈ Icc 0 L, U t = M := by
  have hdiff : Differentiable ℝ U := hU.differentiable two_ne_zero
  have hright : ∀ t ∈ Icc t₀ L, U t = M := fun t ht ↦ le_antisymm (hle t ⟨ht₀.1.trans ht.1, ht.2⟩)
    (hmax ▸ monotoneOn_of_deriv_nonneg (convex_Icc t₀ L) hdiff.continuous.continuousOn
      hdiff.differentiableOn (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact deriv_nonneg_right_of_subharmonic hb ha₀ ha_lb hU hsub ht₀ hd0 s hs)
      ⟨le_rfl, ht₀.2⟩ ht ht.1)
  intro t ht; rcases le_total t₀ t with ht₀t | htt₀
  · exact hright t ⟨ht₀t, ht.2⟩
  · let V : ℝ → ℝ := fun x ↦ U (L - x)
    have hV2 : ContDiff ℝ 2 V := hU.comp (contDiff_const.sub contDiff_id)
    have hdV : deriv V = fun x ↦ -deriv U (L - x) := funext fun x ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ L - y) (-1) x :=
        ((hasDerivAt_const x L).sub (hasDerivAt_id x)).congr_deriv (zero_sub 1)
      exact (((hdiff (L - x)).hasDerivAt.comp x h1).congr_deriv (by ring)).deriv
    have hddV : ∀ x, deriv (deriv V) x = deriv (deriv U) (L - x) := fun x ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ L - y) (-1) x :=
        ((hasDerivAt_const x L).sub (hasDerivAt_id x)).congr_deriv (zero_sub 1)
      rw [hdV]
      exact ((((hU.differentiable_deriv_two (L - x)).hasDerivAt.comp x h1).neg).congr_deriv
        (by ring)).deriv
    have hV_diff : Differentiable ℝ V := hV2.differentiable two_ne_zero
    have hV_sub : ∀ x ∈ Ioo 0 L,
        0 ≤ diffusionGenerator (fun y ↦ -b (L - y)) (fun y ↦ a (L - y)) V x := fun x hx ↦ by
      have hx' : L - x ∈ Ioo 0 L := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [diffusionGenerator_apply, hddV, congrFun hdV x]
      simpa [diffusionGenerator_apply] using hsub (L - x) hx'
    have hV_d0 : deriv V (L - t₀) = 0 := by
      rw [congrFun hdV (L - t₀), sub_sub_cancel, hd0, neg_zero]
    have hV_t₀ : L - t₀ ∈ Icc 0 L := ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩
    have hV_le : U (L - (L - t)) ≥ V (L - t₀) :=
      monotoneOn_of_deriv_nonneg (convex_Icc (L - t₀) L) hV_diff.continuous.continuousOn
        hV_diff.differentiableOn (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact deriv_nonneg_right_of_subharmonic
            ((hb.comp (continuous_const.sub continuous_id)).neg) ha₀
            (fun y hy ↦ ha_lb (L - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩)
            hV2 hV_sub hV_t₀ hV_d0 s hs)
        ⟨le_rfl, hV_t₀.2⟩ ⟨by linarith, by linarith [ht.1]⟩ (by linarith)
    dsimp only [V] at hV_le; rw [sub_sub_cancel, sub_sub_cancel, hmax] at hV_le
    exact le_antisymm (hle t ht) hV_le
section GraphMaxPrinciple
variable (G : MetricGraph V BEdge Ray) [Finite BEdge] [IsEmpty Ray]
/-- Kirchhoff elliptic maximum principle on connected compact metric multigraphs. -/
theorem kirchhoff_maximum_principle (hconn : G.IsConnected) {bE aE : BEdge → ℝ → ℝ}
    (hb : ∀ e, Continuous (bE e)) (ha_lb : ∀ e, ∃ a₀ > 0, ∀ t ∈ Ioo 0 (G.edgeLen e), a₀ ≤ aE e t)
    {α : (v : V) → G.IncidHalfEdge v → ℝ} (hα_pos : ∀ v h, 0 < α v h) {u : G.Point → ℝ}
    {U : BEdge → ℝ → ℝ} (hU2 : ∀ e, ContDiff ℝ 2 (U e))
    (hU : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e t) = U e t)
    (hsub : ∀ e, ∀ t ∈ Ioo 0 (G.edgeLen e), 0 ≤ diffusionGenerator (bE e) (aE e) (U e) t)
    (hflux : ∀ v, 0 ≤ G.kirchhoffFlux (α v) u) {xStar : G.Point}
    (hmax : ∀ x : G.Point, u x ≤ u xStar) : ∀ x : G.Point, u x = u xStar := by
  classical
  cases nonempty_fintype BEdge; set M := u xStar; have : Fintype Ray := Fintype.ofIsEmpty
  have hconst_at (e : BEdge) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 (G.edgeLen e)) (hUt₀ : U e t₀ = M) (hd0 :
    deriv (U e) t₀ = 0) : ∀ t ∈ Icc 0 (G.edgeLen e), U e t = M :=
    let ⟨a₀, ha₀, hlb⟩ := ha_lb e
    const_on_Icc_of_endpoint_or_interior_max (hb e) ha₀ hlb (hU2 e) (hsub e)
      (fun s hs ↦ hU e s hs ▸ hmax _) ht₀ hUt₀ hd0
  have hvertex_out_zero (v : V) (hv : u (.vertex v) = M) (h : G.IncidHalfEdge v) : G.outwardDeriv u
    h = 0 := by
    have : Fintype (G.IncidHalfEdge v) := Fintype.ofEquiv _ (G.incidHalfEdgeEquivSum v).symm
    have hdiff_h (h' : G.IncidHalfEdge v) : DifferentiableWithinAt ℝ (G.halfEdgeProfile u h') (Ici
      0) 0 := by
      rcases h' with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨r, _⟩
      · exact (G.hasDerivWithinAt_halfEdgeProfile_outEdge rfl
          (((hU2 e).differentiable two_ne_zero 0).hasDerivAt) (hU e)).differentiableWithinAt
      · exact (G.hasDerivWithinAt_halfEdgeProfile_inEdge rfl
          (((hU2 e).differentiable two_ne_zero (G.edgeLen e)).hasDerivAt)
          (hU e)).differentiableWithinAt
      · exact False.elim (IsEmpty.false r)
    have hterm (h' : G.IncidHalfEdge v) (_ : h' ∈ Finset.univ) :
        α v h' * G.outwardDeriv u h' ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hα_pos v h').le <|
        derivWithin_Ici_nonpos_of_max (hdiff_h h') fun s _ ↦ by simp [hv, hmax]
    have hsum0 : ∑ h' : G.IncidHalfEdge v, α v h' * G.outwardDeriv u h' = 0 :=
      le_antisymm (Finset.sum_nonpos hterm) (by simpa only [G.kirchhoffFlux_eq_sum] using hflux v)
    exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonpos hterm).mp hsum0 h (Finset.mem_univ
      h))).resolve_left (hα_pos v h).ne'
  have hedge_src (e : BEdge) (hsrc : u (.vertex (G.src e)) = M) :=
    hconst_at e ⟨le_rfl, G.edgeLen_nonneg e⟩
      ((hU e 0 ⟨le_rfl, G.edgeLen_nonneg e⟩).symm.trans (G.edgeMap_zero e ▸ hsrc))
      ((G.outwardDeriv_outEdge_eq rfl ((hU2 e).differentiable two_ne_zero 0) (hU e)).symm.trans
        (hvertex_out_zero (G.src e) hsrc (.outEdge e rfl)))
  have hedge_tgt (e : BEdge) (htgt : u (.vertex (G.tgt e)) = M) :=
    hconst_at e ⟨G.edgeLen_nonneg e, le_rfl⟩
      ((hU e _ ⟨G.edgeLen_nonneg e, le_rfl⟩).symm.trans (G.edgeMap_edgeLen e ▸ htgt))
      (neg_eq_zero.mp <| (G.outwardDeriv_inEdge_eq rfl
        ((hU2 e).differentiable two_ne_zero (G.edgeLen e)) (hU e)).symm.trans
        (hvertex_out_zero (G.tgt e) htgt (.inEdge e rfl)))
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, u (.vertex v₀) = M := by
    rcases xStar with v | ⟨e, t⟩ | ⟨r, _⟩; · exact ⟨v, rfl⟩
    · have hUt : U e t.val = M := by
        rw [← hU e t.val ⟨t.property.1.le, t.property.2.le⟩, G.edgeMap_coe_Ioo]
      have hloc : IsLocalMax (U e) t.val := by
        filter_upwards [Icc_mem_nhds t.property.1 t.property.2] with s hs; rw [hUt, ← hU e s hs];
            exact hmax _
      refine ⟨G.src e, ?_⟩; rw [← G.edgeMap_zero, hU e 0 ⟨le_rfl, G.edgeLen_nonneg e⟩]
      exact hconst_at e ⟨t.property.1.le, t.property.2.le⟩ hUt hloc.deriv_eq_zero 0 ⟨le_rfl,
          G.edgeLen_nonneg e⟩
    · exact False.elim (IsEmpty.false r)
  have hwalk {v w : V} (p : G.Walk v w) : u (.vertex v) = M → u (.vertex w) = M := by
    induction p with
    | nil _ => exact id
    | consFwd e hs ht _ ih =>
      exact fun hv ↦ ih <| ht ▸ G.edgeMap_edgeLen e ▸ (hU e _ ⟨G.edgeLen_nonneg e, le_rfl⟩).trans
        (hedge_src e (hs.symm ▸ hv) _ ⟨G.edgeLen_nonneg e, le_rfl⟩)
    | consBwd e ht hs _ ih =>
      exact fun hv ↦ ih <| hs ▸ G.edgeMap_zero e ▸ (hU e 0 ⟨le_rfl, G.edgeLen_nonneg e⟩).trans
        (hedge_tgt e (ht.symm ▸ hv) 0 ⟨le_rfl, G.edgeLen_nonneg e⟩)
  have hall_v (v : V) : u (.vertex v) = M := let ⟨p⟩ := hconn.2 v₀ v; hwalk p hv₀
  rintro (v | ⟨e, t⟩ | ⟨r, _⟩); · exact hall_v v
  · rw [← G.edgeMap_coe_Ioo e t, hU e t.val ⟨t.property.1.le, t.property.2.le⟩]
    exact hedge_src e (hall_v (G.src e)) t.val ⟨t.property.1.le, t.property.2.le⟩
  · exact False.elim (IsEmpty.false r)

/-- Classical $\alpha$-Kirchhoff harmonic functions on compact connected graphs are constant. -/
theorem kirchhoff_harmonic_eq_const (hconn : G.IsConnected) {bE aE : BEdge → ℝ → ℝ}
    (hb : ∀ e, Continuous (bE e)) (ha_lb : ∀ e, ∃ a₀ > 0, ∀ t ∈ Ioo 0 (G.edgeLen e), a₀ ≤ aE e t)
    {α : (v : V) → G.IncidHalfEdge v → ℝ} (hα_pos : ∀ v h, 0 < α v h) {u : G.Point → ℝ}
    {U : BEdge → ℝ → ℝ} (hU2 : ∀ e, ContDiff ℝ 2 (U e))
    (hU : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e t) = U e t)
    (hharm : ∀ e, ∀ t ∈ Ioo 0 (G.edgeLen e), diffusionGenerator (bE e) (aE e) (U e) t = 0)
    (hflux : ∀ v, G.kirchhoffFlux (α v) u = 0) : ∃ C : ℝ, ∀ x : G.Point, u x = C := by
  obtain ⟨v₀⟩ := hconn.1; by_cases hE : Nonempty BEdge
  · classical
    cases nonempty_fintype BEdge
    have hne (e : BEdge) := (nonempty_Icc.mpr (G.edgeLen_nonneg e)).image (U e)
    have hcp (e : BEdge) := (isCompact_Icc (a := 0) (b := G.edgeLen e)).image (hU2 e).continuous
    obtain ⟨e₀⟩ := hE
    obtain ⟨eM, _, heM⟩ := Finset.exists_max_image Finset.univ (fun e ↦ sSup (U e '' Icc 0
      (G.edgeLen e))) ⟨e₀, Finset.mem_univ e₀⟩
    obtain ⟨tM, htM, hUtM⟩ := (mem_image _ _ _).mp ((hcp eM).sSup_mem (hne eM))
    have hcov := G.univ_eq_compactCore_of_isCompactGraph hconn.2 ⟨.inl e₀⟩ ⟨inferInstance,
      inferInstance⟩
    refine ⟨u (G.edgeMap eM tM), G.kirchhoff_maximum_principle hconn hb ha_lb hα_pos hU2 hU (fun
      e t ht ↦ (hharm e t ht).ge) (fun v ↦ (hflux v).ge) fun x ↦ ?_⟩
    obtain ⟨e, hx_e⟩ := mem_iUnion.mp (hcov ▸ mem_univ x)
    obtain ⟨t, ht, rfl⟩ := (G.mem_closedEdgeSet_iff e).mp hx_e
    rw [hU e t ht, (hU eM tM htM).trans hUtM]
    exact (le_csSup (hcp e).bddAbove (mem_image_of_mem _ ht)).trans (heM e (Finset.mem_univ e))
  · rw [not_nonempty_iff] at hE; refine ⟨u (.vertex v₀), ?_⟩; rintro (v | ⟨e, _⟩ | ⟨r, _⟩)
    · obtain ⟨p⟩ := hconn.2 v₀ v; rcases p with _ | ⟨e, _⟩ | ⟨e, _⟩ <;>
        first | rfl | exact False.elim (IsEmpty.false e)
    · exact False.elim (IsEmpty.false e)
    · exact False.elim (IsEmpty.false r)
end GraphMaxPrinciple
/-- Nontrivial positive and negative witnesses on `unitTwoBridgeGraph` for the Kirchhoff API. -/
theorem exists_kirchhoff_witnesses_nontrivial : ∃ (G : MetricGraph Bool Bool Empty) (_ : Nontrivial
    G.Point) (α : (v : Bool) → G.IncidHalfEdge v → ℝ) (uPos uNeg : G.Point → ℝ), (∀ v,
    G.IsPosSkewTransmissionWeight (α v)) ∧ (¬ G.IsSkewTransmissionWeight (0 : G.IncidHalfEdge false
    → ℝ)) ∧ G.SatisfiesKirchhoffAt (α false) uPos ∧ ¬ G.SatisfiesKirchhoffAt (α false) uNeg ∧
    G.InKirchhoffDomain (fun _ ↦ 0) (fun _ _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) α uPos ∧ ¬
    G.InKirchhoffDomain (fun _ ↦ 0) (fun _ _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) α uNeg := by
  let G := unitTwoBridgeGraph
  let α : (v : Bool) → G.IncidHalfEdge v → ℝ := fun v ↦ unitTwoBridgeAsymWeight (v := v)
  let uNeg : G.Point → ℝ := G.mkFun (fun b ↦ if b then 1 else 0) (fun _ t ↦ t) Empty.elim
  have hnot_sat : ¬ G.SatisfiesKirchhoffAt (α false) uNeg := fun ⟨_, hflux0⟩ ↦ by
    have hout (e : Bool) (he : G.src e = false) : G.outwardDeriv uNeg (.outEdge e he) = 1 := by
      rw [G.outwardDeriv_outEdge_eq he differentiableAt_id
        (fun t ht ↦ G.mkFun_edgeMap _ _ _ e rfl (by simp [G]) ht), deriv_id]
    have hsum : G.kirchhoffFlux (α false) uNeg = ∑ᶠ h, α false h := by
      rw [kirchhoffFlux_def]; refine finsum_congr fun
        | .outEdge e he => by rw [hout e he, mul_one]
        | .inEdge _ he => Bool.noConfusion he | .ray r _ => Empty.elim r
    rw [hsum, (isPosSkewTransmissionWeight_unitTwoBridgeAsymWeight false).2] at hflux0
    exact one_ne_zero hflux0
  exact ⟨G, inferInstance, α, fun _ ↦ 1, uNeg, isPosSkewTransmissionWeight_unitTwoBridgeAsymWeight,
    fun h0 ↦ by have hz := h0.2; simp at hz, G.satisfiesKirchhoffAt_const (α false) 1, hnot_sat,
    G.inKirchhoffDomain_const (fun _ ↦ 0) (fun _ _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) α 1,
    fun hdom ↦ hnot_sat (hdom.satisfiesKirchhoffAt false)⟩
end MetricGraph
