module

public import PaperLib.Optimization.VariationalAnalysis.GraphicalDerivative
public import Mathlib.Order.LiminfLimsup

import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Ioffe's Primal Graphical-Derivative Criterion for the Aubin Property

This module develops the primal infinitesimal regularity theory for set-valued mappings between
real seminormed and Banach spaces, built on `VariationalAnalysis.graphicalDeriv` and
`VariationalAnalysis.HasAubinPropertyAt`
(`PaperLib.Optimization.VariationalAnalysis.GraphicalDerivative`) and Ekeland's variational
principle (`LowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist`):

1. **Inner radius norm (`innerRadiusNorm`)**: the extended-real sup-infimal outer norm
   `‖G‖⁻ := ⨆ u ∈ Metric.closedBall 0 1, Metric.infEDist 0 (G u)` of a set-valued map
   `G : X → Set Y`, with definitional/evaluation equations, antitone comparison
   (`innerRadiusNorm_anti`), and unit-ball distance bound (`infEDist_zero_le_innerRadiusNorm`).
2. **Aubin Lipschitz modulus (`aubinBound`)**: the extended-real infimum of local Aubin
   Lipschitz constants of `F : X → Set Y` around `(x₀, y₀)`, with definitional equation,
   upper-bound lemma (`aubinBound_le_ofReal`), and exact characterization of `HasAubinPropertyAt`
   under local graph closedness (`hasAubinPropertyAt_of_aubinBound_lt_top`,
   `aubinBound_lt_top_iff_hasAubinPropertyAt`).
3. **Ioffe's primal derivative criterion (`aubinBound_le_liminf_innerRadiusNorm`,
   `hasAubinPropertyAt_of_primal_criterion`)**: in real Banach spaces `X, Y`, whenever
   `(x₀, y₀) ∈ SetValuedMap.graph F` and `SetValuedMap.graph F` is locally closed around
   `(x₀, y₀)`, the Aubin modulus `aubinBound F x₀ y₀` is bounded above by the upper limit of
   `innerRadiusNorm (graphicalDeriv F p.1 p.2)` along `𝓝[SetValuedMap.graph F] (x₀, y₀)`; in
   particular, finiteness of this upper limit implies `HasAubinPropertyAt F x₀ y₀`.
4. **Concrete witnesses on `ℝ`**: the epigraphical map `x ↦ Set.Ici x` satisfies
   `innerRadiusNorm (graphicalDeriv Set.Ici p.1 p.2) ≤ 1` for every `(p.1, p.2)` in its graph and
   `aubinBound Set.Ici 0 0 ≤ 1`, whereas the isolated-point map `x ↦ if x = 0 then {0} else ∅` has
   `innerRadiusNorm (graphicalDeriv _ 0 0) = ⊤`.

## Main declarations

- `VariationalAnalysis.innerRadiusNorm`, `VariationalAnalysis.innerRadiusNorm_def`,
  `VariationalAnalysis.innerRadiusNorm_apply`, `VariationalAnalysis.innerRadiusNorm_anti`,
  `VariationalAnalysis.infEDist_zero_le_innerRadiusNorm`.
- `VariationalAnalysis.aubinBound`, `VariationalAnalysis.aubinBound_def`,
  `VariationalAnalysis.aubinBound_le_ofReal`,
  `VariationalAnalysis.hasAubinPropertyAt_of_aubinBound_lt_top`,
  `VariationalAnalysis.aubinBound_lt_top_iff_hasAubinPropertyAt`.
- `VariationalAnalysis.aubinBound_le_liminf_innerRadiusNorm`,
  `VariationalAnalysis.hasAubinPropertyAt_of_primal_criterion`.
- `VariationalAnalysis.innerRadiusNorm_graphicalDeriv_Ici_le_one`,
  `VariationalAnalysis.aubinBound_Ici_zero_le_one`,
  `VariationalAnalysis.innerRadiusNorm_graphicalDeriv_origin_singleton_eq_top`.

## References

* Amos Uderzo, *First-order approximations of multifunctions defined implicitly by "split"
  feasibility problems with applications to optimization*, arXiv:2608.28319 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology ENNReal

namespace VariationalAnalysis

/-! ### Inner radius norm of a set-valued map -/

section InnerRadiusNorm

variable {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]

/-- The inner radius norm `‖G‖⁻ := ⨆ u ∈ Metric.closedBall 0 1, Metric.infEDist 0 (G u)` of a
set-valued map `G : X → Set Y` between seminormed spaces. -/
@[expose] noncomputable def innerRadiusNorm (G : X → Set Y) : ℝ≥0∞ :=
  ⨆ u ∈ Metric.closedBall (0 : X) 1, Metric.infEDist (0 : Y) (G u)

/-- Unapplied definitional equality for `VariationalAnalysis.innerRadiusNorm`. -/
theorem innerRadiusNorm_def :
    (innerRadiusNorm : (X → Set Y) → ℝ≥0∞) =
      fun G ↦ ⨆ u ∈ Metric.closedBall (0 : X) 1, Metric.infEDist (0 : Y) (G u) :=
  rfl

/-- Pointwise evaluation formula for `VariationalAnalysis.innerRadiusNorm`. -/
@[simp, grind =]
theorem innerRadiusNorm_apply (G : X → Set Y) :
    innerRadiusNorm G = ⨆ u ∈ Metric.closedBall (0 : X) 1, Metric.infEDist (0 : Y) (G u) :=
  rfl

/-- Enlarging values on the unit closed ball does not increase `innerRadiusNorm`. -/
theorem innerRadiusNorm_anti {G₁ G₂ : X → Set Y}
    (h : ∀ u ∈ Metric.closedBall (0 : X) 1, G₂ u ⊆ G₁ u) :
    innerRadiusNorm G₁ ≤ innerRadiusNorm G₂ := by
  simp only [innerRadiusNorm_apply]
  refine iSup₂_le fun u hu ↦ ?_
  exact (Metric.infEDist_anti (h u hu)).trans
    (le_biSup (fun u ↦ Metric.infEDist (0 : Y) (G₂ u)) hu)

/-- For every `u ∈ Metric.closedBall (0 : X) 1`, the extended distance from `0` to `G u` is at
most `innerRadiusNorm G`. -/
theorem infEDist_zero_le_innerRadiusNorm (G : X → Set Y) {u : X}
    (hu : u ∈ Metric.closedBall (0 : X) 1) :
    Metric.infEDist (0 : Y) (G u) ≤ innerRadiusNorm G := by
  rw [innerRadiusNorm_apply]
  exact le_biSup (fun u ↦ Metric.infEDist (0 : Y) (G u)) hu

end InnerRadiusNorm

/-! ### Aubin Lipschitz modulus -/

section AubinBound

variable {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]

/-- The Aubin Lipschitz modulus `lip F (x₀ | y₀)` of `F : X → Set Y` at `(x₀, y₀)`, defined as
the extended-real infimum of all `ENNReal.ofReal ℓ` (`ℓ ≥ 0`) for which there exist radii
`δ > 0`, `η > 0` such that `Metric.infEDist y₁ (F x₂) ≤ ENNReal.ofReal (ℓ * ‖x₁ - x₂‖)`
whenever `x₁, x₂ ∈ Metric.closedBall x₀ δ` and `y₁ ∈ F x₁ ∩ Metric.closedBall y₀ η`. -/
@[expose] noncomputable def aubinBound (F : X → Set Y) (x₀ : X) (y₀ : Y) : ℝ≥0∞ :=
  sInf {q : ℝ≥0∞ | ∃ (ℓ δ η : ℝ), 0 ≤ ℓ ∧ 0 < δ ∧ 0 < η ∧
    (∀ x₁ ∈ Metric.closedBall x₀ δ, ∀ x₂ ∈ Metric.closedBall x₀ δ,
      ∀ y₁ ∈ F x₁ ∩ Metric.closedBall y₀ η,
        Metric.infEDist y₁ (F x₂) ≤ ENNReal.ofReal (ℓ * ‖x₁ - x₂‖)) ∧
    q = ENNReal.ofReal ℓ}

/-- Definitional unfolding of `VariationalAnalysis.aubinBound`. -/
theorem aubinBound_def (F : X → Set Y) (x₀ : X) (y₀ : Y) :
    aubinBound F x₀ y₀ =
      sInf {q : ℝ≥0∞ | ∃ (ℓ δ η : ℝ), 0 ≤ ℓ ∧ 0 < δ ∧ 0 < η ∧
        (∀ x₁ ∈ Metric.closedBall x₀ δ, ∀ x₂ ∈ Metric.closedBall x₀ δ,
          ∀ y₁ ∈ F x₁ ∩ Metric.closedBall y₀ η,
            Metric.infEDist y₁ (F x₂) ≤ ENNReal.ofReal (ℓ * ‖x₁ - x₂‖)) ∧
        q = ENNReal.ofReal ℓ} :=
  rfl

/-- Any admissible local Aubin `infEDist` modulus `ℓ ≥ 0` on closed balls bounds `aubinBound`
from above. -/
theorem aubinBound_le_ofReal {F : X → Set Y} {x₀ : X} {y₀ : Y} {ℓ δ η : ℝ}
    (hℓ : 0 ≤ ℓ) (hδ : 0 < δ) (hη : 0 < η)
    (hLip : ∀ x₁ ∈ Metric.closedBall x₀ δ, ∀ x₂ ∈ Metric.closedBall x₀ δ,
      ∀ y₁ ∈ F x₁ ∩ Metric.closedBall y₀ η,
        Metric.infEDist y₁ (F x₂) ≤ ENNReal.ofReal (ℓ * ‖x₁ - x₂‖)) :
    aubinBound F x₀ y₀ ≤ ENNReal.ofReal ℓ := by
  rw [aubinBound_def]
  exact sInf_le ⟨ℓ, δ, η, hℓ, hδ, hη, hLip, rfl⟩

/-- If `(x₀, y₀) ∈ SetValuedMap.graph F`, `SetValuedMap.graph F` is locally closed around
`(x₀, y₀)`, and `aubinBound F x₀ y₀ < ⊤`, then `F` has the Aubin property at `(x₀, y₀)`. -/
theorem hasAubinPropertyAt_of_aubinBound_lt_top {F : X → Set Y} {x₀ : X} {y₀ : Y}
    (hxy : (x₀, y₀) ∈ SetValuedMap.graph F)
    (hclosed : ∃ W ∈ 𝓝 (x₀, y₀), IsClosed (SetValuedMap.graph F ∩ W))
    (hlt : aubinBound F x₀ y₀ < ⊤) :
    HasAubinPropertyAt F x₀ y₀ := by
  rw [aubinBound_def, sInf_lt_iff] at hlt
  rcases hlt with ⟨_, ⟨ℓ, δ₀, η₀, hℓ, hδ₀, hη₀, hLip, rfl⟩, _⟩
  rcases hclosed with ⟨W, hW, hW_closed⟩
  obtain ⟨UW, hUW, VW, hVW, hUVW⟩ := mem_nhds_prod_iff.mp (interior_mem_nhds.mpr hW)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hUW
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp hVW
  let δ : ℝ := min δ₀ (r₁ / 2)
  let η : ℝ := min η₀ (r₂ / 2)
  have hδ : 0 < δ := lt_min hδ₀ (half_pos hr₁)
  have hη : 0 < η := lt_min hη₀ (half_pos hr₂)
  refine ⟨hxy, ⟨W, hW, hW_closed⟩, Metric.closedBall x₀ δ, Metric.closedBall_mem_nhds x₀ hδ,
    Metric.closedBall y₀ η, Metric.closedBall_mem_nhds y₀ hη, ℓ + 1, by positivity, ?_⟩
  intro x₁ hx₁ x₂ hx₂ y₁ ⟨hy₁F, hy₁V⟩
  have hx₁₀ : x₁ ∈ Metric.closedBall x₀ δ₀ :=
    Metric.closedBall_subset_closedBall (min_le_left _ _) hx₁
  have hx₂₀ : x₂ ∈ Metric.closedBall x₀ δ₀ :=
    Metric.closedBall_subset_closedBall (min_le_left _ _) hx₂
  have hy₁₀ : y₁ ∈ Metric.closedBall y₀ η₀ :=
    Metric.closedBall_subset_closedBall (min_le_left _ _) hy₁V
  rcases eq_or_lt_of_le (norm_nonneg (x₁ - x₂)) with hnorm0 | hnorm_pos
  · have hinf0 : Metric.infEDist y₁ (F x₂) = 0 :=
      le_antisymm (by simpa [← hnorm0] using hLip x₁ hx₁₀ x₂ hx₂₀ y₁ ⟨hy₁F, hy₁₀⟩) zero_le
    have hex : ∀ n : ℕ, ∃ y ∈ F x₂, dist y₁ y < 1 / ((n : ℝ) + 1) := fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hlt' : Metric.infEDist y₁ (F x₂) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
        hinf0 ▸ ENNReal.ofReal_pos.mpr hpos
      rcases Metric.infEDist_lt_iff.mp hlt' with ⟨y, hyF, hyd⟩
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hpos] at hyd
      exact ⟨y, hyF, hyd⟩
    choose ySeq hySeq_mem hySeq_dist using hex
    have hySeq_lim : Tendsto ySeq atTop (𝓝 y₁) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ by rw [dist_comm]; exact (hySeq_dist n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat)
    have hp_int : (x₂, y₁) ∈ interior W := hUVW ⟨hball₁ (Metric.closedBall_subset_ball
        ((min_le_right _ _).trans_lt (half_lt_self hr₁)) hx₂),
      hball₂ (Metric.closedBall_subset_ball
        ((min_le_right _ _).trans_lt (half_lt_self hr₂)) hy₁V)⟩
    have hp_lim : Tendsto (fun n ↦ (x₂, ySeq n)) atTop (𝓝 (x₂, y₁)) :=
      tendsto_const_nhds.prodMk_nhds hySeq_lim
    have hp_mem : (x₂, y₁) ∈ SetValuedMap.graph F ∩ W :=
      hW_closed.mem_of_tendsto hp_lim
        ((hp_lim.eventually (mem_interior_iff_mem_nhds.mp hp_int)).mono
          fun n hn ↦ ⟨hySeq_mem n, hn⟩)
    exact ⟨y₁, hp_mem.1, by simp [← hnorm0]⟩
  · have hpos : 0 < (ℓ + 1) * ‖x₁ - x₂‖ := mul_pos (by positivity) hnorm_pos
    have hlt' : Metric.infEDist y₁ (F x₂) < ENNReal.ofReal ((ℓ + 1) * ‖x₁ - x₂‖) :=
      (hLip x₁ hx₁₀ x₂ hx₂₀ y₁ ⟨hy₁F, hy₁₀⟩).trans_lt
        (ENNReal.ofReal_lt_ofReal_iff hpos |>.mpr (by nlinarith))
    rcases Metric.infEDist_lt_iff.mp hlt' with ⟨y₂, hy₂F, hyd⟩
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hpos, dist_eq_norm] at hyd
    exact ⟨y₂, hy₂F, hyd.le⟩

/-- Under `(x₀, y₀) ∈ SetValuedMap.graph F` and local closedness of `SetValuedMap.graph F` around
`(x₀, y₀)`, `aubinBound F x₀ y₀ < ⊤` holds if and only if `HasAubinPropertyAt F x₀ y₀`. -/
theorem aubinBound_lt_top_iff_hasAubinPropertyAt {F : X → Set Y} {x₀ : X} {y₀ : Y}
    (hxy : (x₀, y₀) ∈ SetValuedMap.graph F)
    (hclosed : ∃ W ∈ 𝓝 (x₀, y₀), IsClosed (SetValuedMap.graph F ∩ W)) :
    aubinBound F x₀ y₀ < ⊤ ↔ HasAubinPropertyAt F x₀ y₀ := by
  refine ⟨hasAubinPropertyAt_of_aubinBound_lt_top hxy hclosed, fun hA ↦ ?_⟩
  rcases hA with ⟨-, -, U, hU, V, hV, L, hL, hLip⟩
  obtain ⟨δ, hδ, hδU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  obtain ⟨η, hη, hηV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  refine (aubinBound_le_ofReal hL hδ hη fun x₁ hx₁ x₂ hx₂ y₁ ⟨hy₁F, hy₁η⟩ ↦ ?_).trans_lt
    ENNReal.ofReal_lt_top
  rcases hLip x₁ (hδU hx₁) x₂ (hδU hx₂) y₁ ⟨hy₁F, hηV hy₁η⟩ with ⟨y₂, hy₂F, hyd⟩
  refine (Metric.infEDist_le_edist_of_mem hy₂F).trans ?_
  rw [edist_dist, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal hyd

end AubinBound

/-! ### Ioffe's primal graphical-derivative criterion -/

section PrimalCriterion

private structure WeightedGraphPt (α : ℝ) {X Y : Type*} (S : Set (X × Y)) where
  fst : X
  snd : Y
  mem : (fst, snd) ∈ S

private def weightedGraphDist {α : ℝ} {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {S : Set (X × Y)} (p q : WeightedGraphPt α S) : ℝ :=
  dist p.fst q.fst + α * dist p.snd q.snd

private lemma ekeland_on_closed_graph_weighted {X Y : Type*}
    [MetricSpace X] [CompleteSpace X] [MetricSpace Y] [CompleteSpace Y]
    {S : Set (X × Y)} (hS : IsClosed S) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    {x₁ : X} {y₁ : Y} (hxy₁ : (x₁, y₁) ∈ S) (x₂ : X) :
    ∃ xBar : X, ∃ yBar : Y, (xBar, yBar) ∈ S ∧
      dist xBar x₂ + ε * (dist xBar x₁ + α * dist yBar y₁) ≤ dist x₁ x₂ ∧
      ∀ x' : X, ∀ y' : Y, (x', y') ∈ S → (x', y') ≠ (xBar, yBar) →
        dist xBar x₂ < dist x' x₂ + ε * (dist x' xBar + α * dist y' yBar) := by
  let instMetric : MetricSpace (WeightedGraphPt α S) :=
    { dist := weightedGraphDist
      dist_self := fun p ↦ by simp [weightedGraphDist]
      dist_comm := fun p q ↦ by simp [weightedGraphDist, dist_comm]
      dist_triangle := fun p q r ↦ by
        dsimp only [weightedGraphDist]
        have h1 : dist p.fst r.fst ≤ dist p.fst q.fst + dist q.fst r.fst := dist_triangle _ _ _
        have h2 : α * dist p.snd r.snd ≤ α * dist p.snd q.snd + α * dist q.snd r.snd := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hα.le
        linarith
      eq_of_dist_eq_zero := fun {p q} h ↦ by
        dsimp only [weightedGraphDist] at h
        have h1 : dist p.fst q.fst = 0 :=
          le_antisymm (by linarith [mul_nonneg hα.le (dist_nonneg (x := p.snd) (y := q.snd))])
            dist_nonneg
        have h2 : dist p.snd q.snd = 0 :=
          le_antisymm (by nlinarith [dist_nonneg (x := p.fst) (y := q.fst)]) dist_nonneg
        cases p with
        | mk px py hp =>
          cases q with
          | mk qx qy hq =>
            obtain rfl := dist_eq_zero.mp h1
            obtain rfl := dist_eq_zero.mp h2
            rfl }
  have hdist_eq : ∀ p q : WeightedGraphPt α S,
      @Dist.dist _ instMetric.toDist p q = dist p.fst q.fst + α * dist p.snd q.snd :=
    fun _ _ ↦ rfl
  have instComplete : CompleteSpace (WeightedGraphPt α S) :=
    @Metric.complete_of_cauchySeq_tendsto _ instMetric.toPseudoMetricSpace fun s hs ↦ by
      have hs_fst : CauchySeq (fun n ↦ (s n).fst) := by
        refine Metric.cauchySeq_iff.mpr fun η hη ↦ ?_
        rcases (@Metric.cauchySeq_iff _ _ instMetric.toPseudoMetricSpace _ _ s).mp
          hs η hη with ⟨N, hN⟩
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        have hle : dist (s m).fst (s n).fst ≤ @Dist.dist _ instMetric.toDist (s m) (s n) := by
          rw [hdist_eq]
          linarith [mul_nonneg hα.le (dist_nonneg (x := (s m).snd) (y := (s n).snd))]
        exact hle.trans_lt (hN m hm n hn)
      have hs_snd : CauchySeq (fun n ↦ (s n).snd) := by
        refine Metric.cauchySeq_iff.mpr fun η hη ↦ ?_
        rcases (@Metric.cauchySeq_iff _ _ instMetric.toPseudoMetricSpace _ _ s).mp
          hs (α * η) (mul_pos hα hη) with ⟨N, hN⟩
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        have hle : α * dist (s m).snd (s n).snd ≤ @Dist.dist _ instMetric.toDist (s m) (s n) := by
          rw [hdist_eq]
          linarith [dist_nonneg (x := (s m).fst) (y := (s n).fst)]
        exact (mul_lt_mul_iff_of_pos_left hα).mp (hle.trans_lt (hN m hm n hn))
      obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hs_fst
      obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hs_snd
      have hxy : (x, y) ∈ S := hS.mem_of_tendsto (hx.prodMk_nhds hy)
        (Eventually.of_forall fun n ↦ (s n).mem)
      refine ⟨⟨x, y, hxy⟩,
        (@tendsto_iff_dist_tendsto_zero _ _ instMetric.toPseudoMetricSpace _ _ _).mpr ?_⟩
      have hlim : Tendsto (fun n ↦ dist (s n).fst x + α * dist (s n).snd y) atTop
          (𝓝 (0 + α * 0)) :=
        (tendsto_iff_dist_tendsto_zero.mp hx).add
          ((tendsto_iff_dist_tendsto_zero.mp hy).const_mul α)
      simpa [hdist_eq] using hlim
  let φ : WeightedGraphPt α S → ℝ := fun p ↦ dist p.fst x₂
  have hφ_cont : @Continuous _ _ instMetric.toUniformSpace.toTopologicalSpace _ φ := by
    refine (@Metric.continuous_iff _ _ instMetric.toPseudoMetricSpace _ _).mpr
      fun p η hη ↦ ⟨η, hη, fun q hq ↦ ?_⟩
    have h1 : |dist q.fst x₂ - dist p.fst x₂| ≤ dist q.fst p.fst := abs_dist_sub_le q.fst p.fst x₂
    have h2 : dist q.fst p.fst ≤ @Dist.dist _ instMetric.toDist q p := by
      rw [hdist_eq]
      linarith [mul_nonneg hα.le (dist_nonneg (x := q.snd) (y := p.snd))]
    exact (h1.trans h2).trans_lt hq
  have hφ_bdd : BddBelow (Set.range φ) := ⟨0, by rintro _ ⟨p, rfl⟩; exact dist_nonneg⟩
  obtain ⟨pBar, hp_le, hp_strict⟩ :=
    @LowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist _ instMetric instComplete φ
      hφ_cont.lowerSemicontinuous hφ_bdd ε hε ⟨x₁, y₁, hxy₁⟩
  refine ⟨pBar.fst, pBar.snd, pBar.mem, ?_, fun x' y' hxy' hne ↦ ?_⟩
  · rw [hdist_eq] at hp_le
    exact hp_le
  · have hp_ne : (⟨x', y', hxy'⟩ : WeightedGraphPt α S) ≠ pBar := fun heq ↦
      hne (Prod.ext (congrArg WeightedGraphPt.fst heq) (congrArg WeightedGraphPt.snd heq))
    have hst := hp_strict ⟨x', y', hxy'⟩ hp_ne
    rw [hdist_eq] at hst
    exact hst

/-- **Ioffe's primal graphical-derivative criterion for the Aubin property**: let `X` and `Y` be
real Banach spaces and let `F : X → Set Y` satisfy `(x₀, y₀) ∈ SetValuedMap.graph F` with
`SetValuedMap.graph F` locally closed around `(x₀, y₀)`. Then the Aubin Lipschitz modulus
`aubinBound F x₀ y₀` is bounded above by the upper limit of
`innerRadiusNorm (graphicalDeriv F p.1 p.2)` as `p → (x₀, y₀)` within `SetValuedMap.graph F`. -/
theorem aubinBound_le_liminf_innerRadiusNorm {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {F : X → Set Y} {x₀ : X} {y₀ : Y}
    (hxy₀ : (x₀, y₀) ∈ SetValuedMap.graph F)
    (hclosed : ∃ W ∈ 𝓝 (x₀, y₀), IsClosed (SetValuedMap.graph F ∩ W)) :
    aubinBound F x₀ y₀ ≤
      Filter.limsup (fun p : X × Y ↦ innerRadiusNorm (graphicalDeriv F p.1 p.2))
        (𝓝[SetValuedMap.graph F] (x₀, y₀)) := by
  by_contra! hgt
  obtain ⟨M', hLM', hM'a⟩ := exists_between hgt
  have hM'_top : M' ≠ ⊤ := ne_top_of_lt hM'a
  have hneBot : (𝓝[SetValuedMap.graph F] (x₀, y₀)).NeBot :=
    nhdsWithin_neBot_of_mem hxy₀
  have hev_lt₀ : ∀ᶠ p : X × Y in 𝓝[SetValuedMap.graph F] (x₀, y₀),
      innerRadiusNorm (graphicalDeriv F p.1 p.2) < M' := by
    rw [Filter.limsup_eq, sInf_lt_iff] at hLM'
    rcases hLM' with ⟨b, hb_ev, hb_lt⟩
    exact hb_ev.mono fun p hp ↦ lt_of_le_of_lt hp hb_lt
  obtain ⟨p₀, hp₀⟩ := hev_lt₀.exists
  have hM'_pos : 0 < M' := lt_of_le_of_lt zero_le hp₀
  let K : ℝ := M'.toReal
  have hK_pos : 0 < K := ENNReal.toReal_pos hM'_pos.ne' hM'_top
  have hK_eq : ENNReal.ofReal K = M' := ENNReal.ofReal_toReal hM'_top
  suffices hle : aubinBound F x₀ y₀ ≤ ENNReal.ofReal K from
    not_lt_of_ge (hle.trans_eq hK_eq) hM'a
  have hev_lt : ∀ᶠ p : X × Y in 𝓝[SetValuedMap.graph F] (x₀, y₀),
      innerRadiusNorm (graphicalDeriv F p.1 p.2) < ENNReal.ofReal K := by
    rwa [hK_eq]
  rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_lt) with ⟨r₁, hr₁, hball₁⟩
  rcases hclosed with ⟨W, hW, hW_closed⟩
  rcases Metric.eventually_nhds_iff.mp hW with ⟨r₂, hr₂, hball₂⟩
  let r : ℝ := min r₁ r₂ / 4
  have hr : 0 < r := by positivity
  have h3r_r₁ : 3 * r < r₁ := by
    have : r ≤ r₁ / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith
  have h3r_r₂ : 3 * r < r₂ := by
    have : r ≤ r₂ / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  let B : Set (X × Y) := Metric.closedBall x₀ (3 * r) ×ˢ Metric.closedBall y₀ (3 * r)
  let Z : Set (X × Y) := SetValuedMap.graph F ∩ B
  have hB_sub_r₁ : ∀ p ∈ B, dist p (x₀, y₀) < r₁ := fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ by
    rw [Prod.dist_eq]
    exact max_lt ((Metric.mem_closedBall.mp hx).trans_lt h3r_r₁)
      ((Metric.mem_closedBall.mp hy).trans_lt h3r_r₁)
  have hB_sub_W : B ⊆ W := fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ hball₂ (by
    rw [Prod.dist_eq]
    exact max_lt ((Metric.mem_closedBall.mp hx).trans_lt h3r_r₂)
      ((Metric.mem_closedBall.mp hy).trans_lt h3r_r₂))
  have hZ_closed : IsClosed Z := by
    have hZ_eq : Z = (SetValuedMap.graph F ∩ W) ∩ B := by
      ext p; simp only [Z, mem_inter_iff]
      exact ⟨fun ⟨hF, hB⟩ ↦ ⟨⟨hF, hB_sub_W hB⟩, hB⟩, fun ⟨⟨hF, _⟩, hB⟩ ↦ ⟨hF, hB⟩⟩
    rw [hZ_eq]
    exact hW_closed.inter (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall)
  have hZ_radius : ∀ p ∈ Z, innerRadiusNorm (graphicalDeriv F p.1 p.2) < ENNReal.ofReal K :=
    fun p hp ↦ hball₁ (hB_sub_r₁ p hp.2) hp.1
  let δ : ℝ := r / (2 + 2 * K)
  let η : ℝ := r
  have hδ : 0 < δ := by positivity
  have hη : 0 < η := hr
  have hδ_lt_half : δ < r / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  have h4Kδ : 4 * K * δ < 2 * r := by
    have hmul : 4 * K * δ * (2 + 2 * K) = 4 * K * r := by
      dsimp only [δ]
      field_simp [show (2 + 2 * K : ℝ) ≠ 0 by positivity]
    nlinarith
  refine aubinBound_le_ofReal hK_pos.le hδ hη ?_
  intro x₁ hx₁ x₂ hx₂ y₁ ⟨hy₁F, hy₁η⟩
  by_cases hx₁₂ : x₁ = x₂
  · subst hx₁₂
    simp [Metric.infEDist_zero_of_mem hy₁F]
  · have hdx₁₂_pos : 0 < dist x₁ x₂ := dist_pos.mpr hx₁₂
    have hdx₁₂_le : dist x₁ x₂ ≤ 2 * δ := by
      calc dist x₁ x₂ ≤ dist x₁ x₀ + dist x₂ x₀ := dist_triangle_right x₁ x₂ x₀
        _ ≤ δ + δ := add_le_add (Metric.mem_closedBall.mp hx₁) (Metric.mem_closedBall.mp hx₂)
        _ = 2 * δ := by ring
    have hz₁_mem : (x₁, y₁) ∈ Z :=
      ⟨hy₁F, Metric.closedBall_subset_closedBall (by linarith) hx₁,
        Metric.closedBall_subset_closedBall (by dsimp only [η]; linarith) hy₁η⟩
    let α : ℝ := 1 / K
    have hα : 0 < α := by positivity
    obtain ⟨xBar, yBar, hzBar, hle_ek, hstrict_ek⟩ :=
      ekeland_on_closed_graph_weighted hZ_closed hα (half_pos zero_lt_one) hz₁_mem x₂
    have hxBar_x₀ : dist xBar x₀ < 3 * r := by
      have h1 : (1 / 2 : ℝ) * dist xBar x₁ ≤ dist x₁ x₂ := by
        linarith [dist_nonneg (x := xBar) (y := x₂),
          mul_nonneg hα.le (dist_nonneg (x := yBar) (y := y₁))]
      have h2 : dist xBar x₁ ≤ 4 * δ := by linarith
      calc dist xBar x₀ ≤ dist xBar x₁ + dist x₁ x₀ := dist_triangle xBar x₁ x₀
        _ ≤ 4 * δ + δ := add_le_add h2 (Metric.mem_closedBall.mp hx₁)
        _ = 5 * δ := by ring
        _ < 3 * r := by linarith
    have hyBar_y₀ : dist yBar y₀ < 3 * r := by
      have h1 : (1 / 2 : ℝ) * (α * dist yBar y₁) ≤ dist x₁ x₂ := by
        linarith [dist_nonneg (x := xBar) (y := x₂), dist_nonneg (x := xBar) (y := x₁)]
      have h2 : α * dist yBar y₁ ≤ 4 * δ := by linarith
      have h3 : dist yBar y₁ ≤ 4 * K * δ := by
        calc dist yBar y₁ = K * (α * dist yBar y₁) := by
              dsimp only [α]; field_simp [hK_pos.ne']
          _ ≤ K * (4 * δ) := mul_le_mul_of_nonneg_left h2 hK_pos.le
          _ = 4 * K * δ := by ring
      calc dist yBar y₀ ≤ dist yBar y₁ + dist y₁ y₀ := dist_triangle yBar y₁ y₀
        _ ≤ 4 * K * δ + r := add_le_add h3 (Metric.mem_closedBall.mp hy₁η)
        _ < 3 * r := by linarith
    by_cases hxBar₂ : xBar = x₂
    · subst hxBar₂
      have hyBar_F : yBar ∈ F xBar := hzBar.1
      have h1 : (1 / 2 : ℝ) * (dist xBar x₁ + α * dist yBar y₁) ≤ dist x₁ xBar := by
        simpa using hle_ek
      have h2 : α * dist yBar y₁ ≤ dist x₁ xBar := by
        rw [dist_comm xBar x₁] at h1
        linarith
      have hy₁_yBar : dist y₁ yBar ≤ K * ‖x₁ - xBar‖ := by
        rw [dist_comm, ← dist_eq_norm]
        calc dist yBar y₁ = K * (α * dist yBar y₁) := by
              dsimp only [α]; field_simp [hK_pos.ne']
          _ ≤ K * dist x₁ xBar := mul_le_mul_of_nonneg_left h2 hK_pos.le
      refine (Metric.infEDist_le_edist_of_mem hyBar_F).trans ?_
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal hy₁_yBar
    · exfalso
      let s : ℝ := ‖x₂ - xBar‖
      have hs_pos : 0 < s := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxBar₂))
      let u : X := s⁻¹ • (x₂ - xBar)
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_cancel₀ hs_pos.ne']
      have hu_ball : u ∈ Metric.closedBall (0 : X) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, hu_norm]
      have hinf_lt : Metric.infEDist (0 : Y) (graphicalDeriv F xBar yBar u) < ENNReal.ofReal K :=
        (infEDist_zero_le_innerRadiusNorm _ hu_ball).trans_lt (hZ_radius (xBar, yBar) hzBar)
      rcases Metric.infEDist_lt_iff.mp hinf_lt with ⟨v, hv_mem, hv_dist⟩
      rw [edist_dist, dist_zero_left, ENNReal.ofReal_lt_ofReal_iff hK_pos] at hv_dist
      rcases mem_posTangentConeAt_iff_exists_seq_pos.mp (mem_graphicalDeriv_iff.mp hv_mem) with
        ⟨h, w, hh_pos, hh_lim, hw_lim, hgraph⟩
      have hw₁_lim : Tendsto (fun n ↦ (w n).1) atTop (𝓝 u) :=
        (continuous_fst.tendsto (u, v)).comp hw_lim
      have hw₂_lim : Tendsto (fun n ↦ (w n).2) atTop (𝓝 v) :=
        (continuous_snd.tendsto (u, v)).comp hw_lim
      let p : ℕ → X × Y := fun n ↦ (xBar, yBar) + h n • w n
      have hp_lim : Tendsto p atTop (𝓝 (xBar, yBar)) := by
        simpa [p] using tendsto_const_nhds.add (hh_lim.smul hw_lim)
      have hp_Z : ∀ᶠ n in atTop, p n ∈ Z := by
        have hopen : IsOpen (Metric.ball x₀ (3 * r) ×ˢ Metric.ball y₀ (3 * r)) :=
          Metric.isOpen_ball.prod Metric.isOpen_ball
        have hmem_ball : (xBar, yBar) ∈ Metric.ball x₀ (3 * r) ×ˢ Metric.ball y₀ (3 * r) :=
          ⟨Metric.mem_ball.mpr hxBar_x₀, Metric.mem_ball.mpr hyBar_y₀⟩
        filter_upwards [hp_lim.eventually (hopen.mem_nhds hmem_ball)] with n hn
        exact ⟨hgraph n, Metric.ball_subset_closedBall hn.1, Metric.ball_subset_closedBall hn.2⟩
      have hp_ne : ∀ᶠ n in atTop, p n ≠ (xBar, yBar) := by
        have hu_ne : u ≠ 0 := by
          intro hu0
          rw [hu0, norm_zero] at hu_norm
          exact zero_ne_one hu_norm
        filter_upwards [hw₁_lim.eventually (isOpen_ne.mem_nhds hu_ne)] with n hwn1 heq
        have hfst : xBar + h n • (w n).1 = xBar := congrArg Prod.fst heq
        have hsmul0 : h n • (w n).1 = 0 := by simpa using congrArg (· - xBar) hfst
        have hw0 : (w n).1 = 0 := (smul_eq_zero.mp hsmul0).resolve_left (hh_pos n).ne'
        exact hwn1 hw0
      have hh_lt_s : ∀ᶠ n in atTop, h n < s := hh_lim.eventually (Iio_mem_nhds hs_pos)
      have hstep_ineq : ∀ᶠ n in atTop,
          1 < ‖(w n).1 - u‖ + (1 / 2 : ℝ) * (‖(w n).1‖ + α * ‖(w n).2‖) := by
        filter_upwards [hp_Z, hp_ne, hh_lt_s] with n hnZ hne hhs
        have hstrict := hstrict_ek (p n).1 (p n).2 hnZ hne
        have hdx_bar : dist (p n).1 xBar = h n * ‖(w n).1‖ := by
          simp [p, dist_eq_norm, norm_smul, Real.norm_of_nonneg (hh_pos n).le]
        have hdy_bar : dist (p n).2 yBar = h n * ‖(w n).2‖ := by
          simp [p, dist_eq_norm, norm_smul, Real.norm_of_nonneg (hh_pos n).le]
        have hdx_x₂ : dist (p n).1 x₂ ≤ s - h n + h n * ‖(w n).1 - u‖ := by
          rw [dist_eq_norm]
          have hdecomp : (p n).1 - x₂ = (-(s - h n)) • u + h n • ((w n).1 - u) := by
            have hsu : s • u = x₂ - xBar := smul_inv_smul₀ hs_pos.ne' (x₂ - xBar)
            calc (p n).1 - x₂ = (xBar + h n • (w n).1) - x₂ := rfl
              _ = -(x₂ - xBar) + h n • (u + ((w n).1 - u)) := by abel_nf
              _ = -(s • u) + (h n • u + h n • ((w n).1 - u)) := by rw [hsu, smul_add]
              _ = (-(s - h n)) • u + h n • ((w n).1 - u) := by
                    rw [neg_sub, sub_smul]; abel_nf
          calc ‖(p n).1 - x₂‖ = ‖(-(s - h n)) • u + h n • ((w n).1 - u)‖ := by rw [hdecomp]
            _ ≤ ‖(-(s - h n)) • u‖ + ‖h n • ((w n).1 - u)‖ := norm_add_le _ _
            _ = (s - h n) * ‖u‖ + h n * ‖(w n).1 - u‖ := by
                  rw [norm_smul (-(s - h n)) u, norm_smul (h n) ((w n).1 - u),
                    Real.norm_of_nonpos (by linarith), Real.norm_of_nonneg (hh_pos n).le]
                  ring
            _ = s - h n + h n * ‖(w n).1 - u‖ := by rw [hu_norm, mul_one]
        have hs_eq : dist xBar x₂ = s := by rw [dist_comm, dist_eq_norm]
        have hub : dist (p n).1 x₂ + (1 / 2 : ℝ) * (dist (p n).1 xBar + α * dist (p n).2 yBar) ≤
            s - h n + h n * (‖(w n).1 - u‖ + (1 / 2 : ℝ) * (‖(w n).1‖ + α * ‖(w n).2‖)) := by
          rw [hdx_bar, hdy_bar]
          calc dist (p n).1 x₂ + (1 / 2 : ℝ) * (h n * ‖(w n).1‖ + α * (h n * ‖(w n).2‖))
            _ ≤ (s - h n + h n * ‖(w n).1 - u‖) +
                  (1 / 2 : ℝ) * (h n * ‖(w n).1‖ + α * (h n * ‖(w n).2‖)) := by linarith
            _ = s - h n + h n * (‖(w n).1 - u‖ + (1 / 2 : ℝ) * (‖(w n).1‖ + α * ‖(w n).2‖)) := by
                  ring
        have hmul :
            h n * 1 < h n * (‖(w n).1 - u‖ + (1 / 2 : ℝ) * (‖(w n).1‖ + α * ‖(w n).2‖)) := by
          linarith
        exact (mul_lt_mul_iff_of_pos_left (hh_pos n)).mp hmul
      have hlim_rhs : Tendsto
          (fun n ↦ ‖(w n).1 - u‖ + (1 / 2 : ℝ) * (‖(w n).1‖ + α * ‖(w n).2‖))
          atTop (𝓝 (‖u - u‖ + (1 / 2 : ℝ) * (‖u‖ + α * ‖v‖))) :=
        (hw₁_lim.sub tendsto_const_nhds).norm.add
          (tendsto_const_nhds.mul (hw₁_lim.norm.add (tendsto_const_nhds.mul hw₂_lim.norm)))
      have hfinal := ge_of_tendsto hlim_rhs (hstep_ineq.mono fun _ h ↦ h.le)
      rw [sub_self, norm_zero, zero_add, hu_norm] at hfinal
      have hαv : α * ‖v‖ < 1 := by
        calc α * ‖v‖ < α * K := mul_lt_mul_of_pos_left hv_dist hα
          _ = 1 := by dsimp only [α]; field_simp [hK_pos.ne']
      linarith

/-- **Sufficient primal graphical-derivative criterion for the Aubin property**: in real Banach
spaces `X, Y`, if `(x₀, y₀) ∈ SetValuedMap.graph F`, `SetValuedMap.graph F` is locally closed
around `(x₀, y₀)`, and the upper limit of `innerRadiusNorm (graphicalDeriv F p.1 p.2)` along
`𝓝[SetValuedMap.graph F] (x₀, y₀)` is finite (`< ⊤`), then `HasAubinPropertyAt F x₀ y₀`. -/
theorem hasAubinPropertyAt_of_primal_criterion {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {F : X → Set Y} {x₀ : X} {y₀ : Y}
    (hxy₀ : (x₀, y₀) ∈ SetValuedMap.graph F)
    (hclosed : ∃ W ∈ 𝓝 (x₀, y₀), IsClosed (SetValuedMap.graph F ∩ W))
    (hlt : Filter.limsup (fun p : X × Y ↦ innerRadiusNorm (graphicalDeriv F p.1 p.2))
      (𝓝[SetValuedMap.graph F] (x₀, y₀)) < ⊤) :
    HasAubinPropertyAt F x₀ y₀ :=
  hasAubinPropertyAt_of_aubinBound_lt_top hxy₀ hclosed
    ((aubinBound_le_liminf_innerRadiusNorm hxy₀ hclosed).trans_lt hlt)

end PrimalCriterion

/-! ### Concrete evaluation and sharpness witnesses on `ℝ` -/

section Witnesses

/-- Positive witness: at every point `(x, y)` in the graph of `Set.Ici : ℝ → Set ℝ` (`x ≤ y`),
the graphical derivative `graphicalDeriv Set.Ici x y` has `innerRadiusNorm ≤ 1`. -/
theorem innerRadiusNorm_graphicalDeriv_Ici_le_one {x y : ℝ} (hxy : x ≤ y) :
    innerRadiusNorm (graphicalDeriv Set.Ici x y) ≤ 1 := by
  rw [innerRadiusNorm_apply]
  refine iSup₂_le fun u hu ↦ ?_
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add, mem_Icc] at hu
  have hv_mem : (1 : ℝ) ∈ graphicalDeriv Set.Ici x y u := by
    rw [mem_graphicalDeriv_iff]
    refine mem_posTangentConeAt_iff_exists_seq_pos.mpr
      ⟨fun n ↦ 1 / ((n : ℝ) + 1), fun _ ↦ (u, 1), fun _ ↦ by positivity,
        tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds, fun n ↦ ?_⟩
    change x + (1 / ((n : ℝ) + 1)) * u ≤ y + (1 / ((n : ℝ) + 1)) * 1
    have ht_nn : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    nlinarith [hu.2]
  refine (Metric.infEDist_le_edist_of_mem hv_mem).trans ?_
  rw [edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_one, ENNReal.ofReal_one]

/-- Positive witness: the epigraphical map `Set.Ici : ℝ → Set ℝ` has `aubinBound Set.Ici 0 0 ≤ 1`.
-/
theorem aubinBound_Ici_zero_le_one : aubinBound Set.Ici (0 : ℝ) 0 ≤ 1 := by
  simpa only [ENNReal.ofReal_one] using
    aubinBound_le_ofReal zero_le_one zero_lt_one zero_lt_one
      fun x₁ _ x₂ _ y₁ ⟨hy₁, _⟩ ↦ by
        refine (Metric.infEDist_le_edist_of_mem (le_max_right y₁ x₂)).trans ?_
        rw [edist_dist, Real.dist_eq, Real.norm_eq_abs, one_mul]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases le_total y₁ x₂ with hle | hle
        · rw [max_eq_right hle, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
          have hx₁y₁ : x₁ ≤ y₁ := hy₁
          exact (by linarith : x₂ - y₁ ≤ x₂ - x₁).trans (by rw [abs_sub_comm]; exact le_abs_self _)
        · rw [max_eq_left hle, sub_self, abs_zero]
          exact abs_nonneg _

/-- Sharpness witness: the isolated-point map `x ↦ if x = 0 then {(0 : ℝ)} else ∅` has
`innerRadiusNorm (graphicalDeriv G 0 0) = ⊤`. -/
theorem innerRadiusNorm_graphicalDeriv_origin_singleton_eq_top :
    innerRadiusNorm (graphicalDeriv (fun x : ℝ ↦ if x = 0 then {(0 : ℝ)} else ∅) 0 0) = ⊤ := by
  let G : ℝ → Set ℝ := fun x ↦ if x = 0 then {(0 : ℝ)} else ∅
  have h1_ball : (1 : ℝ) ∈ Metric.closedBall (0 : ℝ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_one]
  have hemp : graphicalDeriv G 0 0 1 = ∅ := by
    ext v
    simp only [mem_graphicalDeriv_iff, mem_posTangentConeAt_iff_exists_seq_pos, mem_empty_iff_false,
      iff_false]
    rintro ⟨h, w, hh_pos, -, hw_lim, hmem⟩
    have hw1 : (Prod.fst ∘ w) = fun _ ↦ (0 : ℝ) := funext fun n ↦ by
      have hm := hmem n
      change (0 + h n • (w n).2) ∈ G (0 + h n • (w n).1) at hm
      simp only [zero_add, G] at hm
      split_ifs at hm with hx0
      · exact (mul_eq_zero.mp hx0).resolve_left (hh_pos n).ne'
      · exact False.elim (mem_empty_iff_false _ |>.mp hm)
    exact one_ne_zero (tendsto_nhds_unique ((continuous_fst.tendsto (1, v)).comp hw_lim)
      (hw1 ▸ tendsto_const_nhds))
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞) = Metric.infEDist (0 : ℝ) ∅ := Metric.infEDist_empty.symm
    _ = Metric.infEDist (0 : ℝ) (graphicalDeriv G 0 0 1) := by rw [hemp]
    _ ≤ innerRadiusNorm (graphicalDeriv G 0 0) := infEDist_zero_le_innerRadiusNorm _ h1_ball

end Witnesses

end VariationalAnalysis
