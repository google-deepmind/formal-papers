/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Connected.TopologicalGraph
public import PaperLib.Topology.Connected.Decomposability
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Graphoids and $\varepsilon$-Retractions onto Topological Graphs

This module develops $\varepsilon$-retractions onto subspaces, graphoids, and connected graphoids
in pseudo-metric and metric spaces, all unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **$\varepsilon$-retractions**: `Metric.IsEpsilonRetraction`, its definitional unfolding and
   projection API (`Metric.isEpsilonRetraction_def`, `Metric.isEpsilonRetraction_iff`,
   `Metric.IsEpsilonRetraction.isEpsilonMap`, `Metric.IsEpsilonRetraction.pos`,
   `Metric.IsEpsilonRetraction.continuous`, `Metric.IsEpsilonRetraction.surjective`,
   `Metric.IsEpsilonRetraction.retraction`), the pointwise displacement bound
   (`Metric.IsEpsilonRetraction.dist_lt`), and the uniform displacement bound on compact spaces
   (`Metric.IsEpsilonRetraction.sup_dist_lt`).
2. **Graphoids and connected graphoids**: `Metric.IsGraphoid` and `Metric.IsConnectedGraphoid`
   (compact connected graphoids), projection and separation properties
   (`Metric.IsConnectedGraphoid.compactSpace`, `Metric.IsConnectedGraphoid.connectedSpace`,
   `Metric.IsConnectedGraphoid.isGraphoid`, `Metric.IsConnectedGraphoid.t2Space`,
   `Metric.IsConnectedGraphoid.nontrivial`), topological invariance between compact metric spaces
   (`Metric.IsConnectedGraphoid.of_homeomorph`, `Homeomorph.isConnectedGraphoid_iff`), inclusion of
   metric topological graphs (`TopologicalSpace.IsTopologicalGraph.isConnectedGraphoid`), and
   witnesses (`Metric.isConnectedGraphoid_unitInterval`, `Metric.not_isConnectedGraphoid_punit`).
3. **Uniform approximation by postcomposition with $\varepsilon$-retractions**:
   `Metric.exists_lambda_comp_retraction_dist_lt` and the topological-graph ball corollary
   `Metric.exists_lambda_comp_retraction_ball`.

## Main definitions

- `Metric.IsEpsilonRetraction`: predicate characterizing $\varepsilon$-retractions `r : X → G`
  (`Metric.IsEpsilonMap r ε` fixing every point of `G`).
- `Metric.IsGraphoid`: predicate for pseudo-metric spaces admitting an $\varepsilon$-retraction
  onto a topological graph subspace for every `ε > 0`.
- `Metric.IsConnectedGraphoid`: compact connected graphoids.

## Main results

- `Metric.IsEpsilonRetraction.dist_lt`, `Metric.IsEpsilonRetraction.sup_dist_lt`: pointwise and
  compact-uniform displacement bounds for $\varepsilon$-retractions.
- `Metric.IsConnectedGraphoid.nontrivial`, `Metric.IsConnectedGraphoid.of_homeomorph`,
  `Homeomorph.isConnectedGraphoid_iff`, `TopologicalSpace.IsTopologicalGraph.isConnectedGraphoid`:
  nontriviality, homeomorphism invariance between compact metric spaces, and inclusion of metric
  topological graphs.
- `Metric.isConnectedGraphoid_unitInterval`, `Metric.not_isConnectedGraphoid_punit`: positive and
  negative continuum witnesses.
- `Metric.exists_lambda_comp_retraction_dist_lt`, `Metric.exists_lambda_comp_retraction_ball`:
  uniform approximation of continuous self-maps on compact metric spaces by postcomposition with
  small-mesh retractions.

## References

- S. B. Nadler, *Continuum Theory: An Introduction*, Marcel Dekker, 1992.
- G. T. Whyburn, *Analytic Topology*, Amer. Math. Soc. Colloq. Publ. **28**, American Mathematical
  Society, 1942, `doi:10.1090/coll/028`, ISBN 978-0-8218-1028-6.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer, 1998,
  `doi:10.1007/978-1-4612-0619-4`, ISBN 978-0-387-98488-9.
* Jonathan Meddaugh, Elyssa Stephens, *Shadowing and inverse shadowing in spaces retractable
  onto graphs*, arXiv:2608.28845 (2026) (source licensed under CC BY 4.0).

## Tags

graphoid, epsilon-retraction, topological graph, continuum theory, uniform approximation
-/

public section

namespace Metric

section EpsilonRetractions

open Set

/-- A map `r : X → G` from a pseudo-metric space `X` to a subset `G ⊆ X` is an *`ε`-retraction*
if `r` is an `ε`-map (`0 < ε`, continuous, surjective, with every point fiber bounded of diameter
`< ε`) and fixes every point of `G`. -/
@[expose] def IsEpsilonRetraction {X : Type*} [PseudoMetricSpace X] (G : Set X) (r : X → G)
    (ε : ℝ) : Prop :=
  IsEpsilonMap r ε ∧ ∀ y : G, r (y : X) = y

/-- Definitional unfolding of `Metric.IsEpsilonRetraction`. -/
lemma isEpsilonRetraction_def {X : Type*} [PseudoMetricSpace X]
    (G : Set X) (r : X → G) (ε : ℝ) :
    IsEpsilonRetraction G r ε = (IsEpsilonMap r ε ∧ ∀ y : G, r (y : X) = y) :=
  rfl

@[simp, grind =]
lemma isEpsilonRetraction_iff {X : Type*} [PseudoMetricSpace X]
    {G : Set X} {r : X → G} {ε : ℝ} :
    IsEpsilonRetraction G r ε ↔ IsEpsilonMap r ε ∧ ∀ y : G, r (y : X) = y :=
  Iff.rfl

/-- Every `ε`-retraction is an `ε`-map. -/
lemma IsEpsilonRetraction.isEpsilonMap {X : Type*} [PseudoMetricSpace X]
    {G : Set X} {r : X → G} {ε : ℝ} (hr : IsEpsilonRetraction G r ε) : IsEpsilonMap r ε :=
  hr.1

/-- Every `ε`-retraction satisfies `0 < ε`. -/
lemma IsEpsilonRetraction.pos {X : Type*} [PseudoMetricSpace X]
    {G : Set X} {r : X → G} {ε : ℝ} (hr : IsEpsilonRetraction G r ε) : 0 < ε :=
  hr.1.pos

/-- Every `ε`-retraction is continuous. -/
lemma IsEpsilonRetraction.continuous {X : Type*} [PseudoMetricSpace X]
    {G : Set X} {r : X → G} {ε : ℝ} (hr : IsEpsilonRetraction G r ε) : Continuous r :=
  hr.1.2.1

/-- Every `ε`-retraction is surjective. -/
lemma IsEpsilonRetraction.surjective {X : Type*} [PseudoMetricSpace X]
    {G : Set X} {r : X → G} {ε : ℝ} (hr : IsEpsilonRetraction G r ε) :
    Function.Surjective r :=
  hr.1.2.2.1

/-- Every `ε`-retraction `r : X → G` restricts to the identity on `G`. -/
lemma IsEpsilonRetraction.retraction {X : Type*} [PseudoMetricSpace X]
    {G : Set X} {r : X → G} {ε : ℝ} (hr : IsEpsilonRetraction G r ε) (y : G) :
    r (y : X) = y :=
  hr.2 y

/-- Every `ε`-retraction `r : X → G` moves each point `x : X` by distance strictly less than
`ε`. -/
theorem IsEpsilonRetraction.dist_lt {X : Type*} [PseudoMetricSpace X]
    {G : Set X} {r : X → G} {ε : ℝ} (hr : IsEpsilonRetraction G r ε) (x : X) :
    dist x (r x : X) < ε := by
  have hx : x ∈ r ⁻¹' {r x} := rfl
  have hrx : (r x : X) ∈ r ⁻¹' {r x} :=
    mem_preimage.mpr (mem_singleton_iff.mpr (hr.retraction (r x)))
  exact (dist_le_diam_of_mem (hr.isEpsilonMap.2.2.2 (r x)).1 hx hrx).trans_lt
    (hr.isEpsilonMap.2.2.2 (r x)).2

/-- On a compact pseudo-metric space `X`, any `ε`-retraction `r : X → G` has uniform
displacement bounded above by some `δ < ε`. -/
theorem IsEpsilonRetraction.sup_dist_lt {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {G : Set X} {r : X → G} {ε : ℝ} (hr : IsEpsilonRetraction G r ε) :
    ∃ δ < ε, ∀ x : X, dist x (r x : X) ≤ δ := by
  by_cases hne : Nonempty X
  · obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      (continuous_id.dist (continuous_subtypeVal.comp hr.continuous)).continuousOn
    exact ⟨dist x₀ (r x₀ : X), hr.dist_lt x₀, fun x ↦ hx₀ (mem_univ x)⟩
  · rw [not_nonempty_iff] at hne
    exact ⟨0, hr.pos, fun x ↦ (hne.false x).elim⟩

end EpsilonRetractions

section Graphoids

open Set TopologicalSpace

variable (X : Type*) [PseudoMetricSpace X] in
/-- A pseudo-metric space `X` is a *graphoid* if for every `ε > 0`, there exist a subset `G ⊆ X`
that is a topological graph in the subspace topology and an `ε`-retraction `r : X → G`. -/
@[expose] def IsGraphoid : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (G : Set X) (r : X → G),
    TopologicalSpace.IsTopologicalGraph G ∧ IsEpsilonRetraction G r ε

variable (X : Type*) [PseudoMetricSpace X] in
/-- Definitional unfolding of `Metric.IsGraphoid`. -/
lemma isGraphoid_def :
    IsGraphoid X =
      (∀ ε : ℝ, 0 < ε → ∃ (G : Set X) (r : X → G),
        TopologicalSpace.IsTopologicalGraph G ∧ IsEpsilonRetraction G r ε) :=
  rfl

@[simp, grind =]
lemma isGraphoid_iff {X : Type*} [PseudoMetricSpace X] :
    IsGraphoid X ↔
      ∀ ε : ℝ, 0 < ε → ∃ (G : Set X) (r : X → G),
        TopologicalSpace.IsTopologicalGraph G ∧ IsEpsilonRetraction G r ε :=
  Iff.rfl

variable (X : Type*) [PseudoMetricSpace X] in
/-- A pseudo-metric space `X` is a *connected graphoid* if `X` is compact, connected, and a
graphoid. -/
@[expose] def IsConnectedGraphoid : Prop :=
  CompactSpace X ∧ ConnectedSpace X ∧ IsGraphoid X

variable (X : Type*) [PseudoMetricSpace X] in
/-- Definitional unfolding of `Metric.IsConnectedGraphoid`. -/
lemma isConnectedGraphoid_def :
    IsConnectedGraphoid X = (CompactSpace X ∧ ConnectedSpace X ∧ IsGraphoid X) :=
  rfl

@[simp, grind =]
lemma isConnectedGraphoid_iff {X : Type*} [PseudoMetricSpace X] :
    IsConnectedGraphoid X ↔ CompactSpace X ∧ ConnectedSpace X ∧ IsGraphoid X :=
  Iff.rfl

/-- Every connected graphoid is compact. -/
lemma IsConnectedGraphoid.compactSpace {X : Type*} [PseudoMetricSpace X]
    (hX : IsConnectedGraphoid X) : CompactSpace X :=
  hX.1

/-- Every connected graphoid is connected. -/
lemma IsConnectedGraphoid.connectedSpace {X : Type*} [PseudoMetricSpace X]
    (hX : IsConnectedGraphoid X) : ConnectedSpace X :=
  hX.2.1

/-- Every connected graphoid is a graphoid. -/
lemma IsConnectedGraphoid.isGraphoid {X : Type*} [PseudoMetricSpace X]
    (hX : IsConnectedGraphoid X) : IsGraphoid X :=
  hX.2.2

/-- Every metric connected graphoid is Hausdorff (`T2Space`). -/
lemma IsConnectedGraphoid.t2Space {X : Type*} [MetricSpace X] :
    IsConnectedGraphoid X → T2Space X :=
  fun _ ↦ inferInstance

/-- Every connected graphoid has at least two distinct points. -/
theorem IsConnectedGraphoid.nontrivial {X : Type*} [PseudoMetricSpace X]
    (hX : IsConnectedGraphoid X) : Nontrivial X := by
  obtain ⟨G, _, hG, _⟩ := hX.isGraphoid 1 zero_lt_one
  obtain ⟨x, y, hxy⟩ := hG.nontrivial
  exact ⟨⟨x, y, Subtype.coe_ne_coe.mpr hxy⟩⟩

/-- Transport of `Metric.IsConnectedGraphoid` along a homeomorphism between metric spaces via
uniform continuity on compact spaces. -/
theorem IsConnectedGraphoid.of_homeomorph {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (hX : IsConnectedGraphoid X) (e : X ≃ₜ Y) : IsConnectedGraphoid Y := by
  have hXc : CompactSpace X := hX.compactSpace
  have hXconn : ConnectedSpace X := hX.connectedSpace
  have hYc : CompactSpace Y := e.compactSpace
  refine ⟨hYc, e.surjective.connectedSpace e.continuous, fun ε hε ↦ ?_⟩
  -- Step 1: obtain a uniform-continuity modulus `δ > 0` for `e` at scale `ε / 2`.
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous e.continuous) (ε / 2) (half_pos hε)
  obtain ⟨G, r, hG, hr⟩ := hX.isGraphoid δ hδ
  -- Step 2: conjugate `r` by `e` to obtain a continuous retraction `r' : Y → e '' G`.
  let r' : Y → e '' G := fun y ↦ ⟨e (r (e.symm y)), mem_image_of_mem e (r (e.symm y)).property⟩
  have hr'_cont : Continuous r' :=
    (e.continuous.comp
      (continuous_subtypeVal.comp (hr.continuous.comp e.symm.continuous))).subtype_mk _
  have hr'_retr : ∀ z : e '' G, r' (z : Y) = z := by
    rintro ⟨z, x, hxG, rfl⟩
    apply Subtype.ext
    change e (r (e.symm (e x))) = e x
    rw [e.symm_apply_apply, hr.retraction ⟨x, hxG⟩]
  have hr'_surj : Function.Surjective r' := fun z ↦ ⟨(z : Y), hr'_retr z⟩
  -- Step 3: bound every fiber diameter of `r'` by `ε / 2 < ε`.
  refine ⟨e '' G, r', hG.of_homeomorph (e.image G),
    ⟨hε, hr'_cont, hr'_surj, fun z ↦ ⟨isCompact_univ.isBounded.subset (subset_univ _), ?_⟩⟩,
    hr'_retr⟩
  obtain ⟨x₀, hx₀, hzx₀⟩ := z.property
  have hy_eq : ∀ y ∈ r' ⁻¹' {z}, r (e.symm y) = ⟨x₀, hx₀⟩ := fun y hy ↦ Subtype.ext <| by
    have h1 : e (r (e.symm y)) = e x₀ :=
      (congrArg Subtype.val (mem_singleton_iff.mp (mem_preimage.mp hy))).trans hzx₀.symm
    exact e.injective h1
  refine lt_of_le_of_lt (diam_le_of_forall_dist_le (half_pos hε).le fun y₁ hy₁ y₂ hy₂ ↦ ?_)
    (half_lt_self hε)
  have hmem₁ : e.symm y₁ ∈ r ⁻¹' {⟨x₀, hx₀⟩} :=
    mem_preimage.mpr (mem_singleton_iff.mpr (hy_eq y₁ hy₁))
  have hmem₂ : e.symm y₂ ∈ r ⁻¹' {⟨x₀, hx₀⟩} :=
    mem_preimage.mpr (mem_singleton_iff.mpr (hy_eq y₂ hy₂))
  have hdist_x : dist (e.symm y₁) (e.symm y₂) < δ :=
    (dist_le_diam_of_mem (hr.isEpsilonMap.2.2.2 ⟨x₀, hx₀⟩).1 hmem₁ hmem₂).trans_lt
      (hr.isEpsilonMap.2.2.2 ⟨x₀, hx₀⟩).2
  have hdist_y : dist (e (e.symm y₁)) (e (e.symm y₂)) < ε / 2 := huc hdist_x
  rw [e.apply_symm_apply, e.apply_symm_apply] at hdist_y
  exact hdist_y.le

/-- Homeomorphisms between metric spaces preserve and reflect `Metric.IsConnectedGraphoid`. -/
theorem _root_.Homeomorph.isConnectedGraphoid_iff {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ₜ Y) : IsConnectedGraphoid X ↔ IsConnectedGraphoid Y :=
  ⟨fun h ↦ h.of_homeomorph e, fun h ↦ h.of_homeomorph e.symm⟩

/-- Every metric topological graph is a connected graphoid. -/
theorem _root_.TopologicalSpace.IsTopologicalGraph.isConnectedGraphoid
    {X : Type*} [MetricSpace X] (hX : TopologicalSpace.IsTopologicalGraph X) :
    IsConnectedGraphoid X := by
  refine ⟨hX.compactSpace, hX.connectedSpace, fun ε hε ↦ ?_⟩
  let r : X → (Set.univ : Set X) := fun x ↦ ⟨x, Set.mem_univ x⟩
  refine ⟨Set.univ, r, hX.of_homeomorph (Homeomorph.Set.univ X).symm,
    ⟨hε, continuous_id.subtype_mk _, fun ⟨x, _⟩ ↦ ⟨x, rfl⟩, fun ⟨y, _⟩ ↦ ?_⟩,
    fun ⟨_, _⟩ ↦ rfl⟩
  have hpre : r ⁻¹' {⟨y, Set.mem_univ y⟩} = {y} := by
    ext x
    simp [r]
  rw [hpre]
  exact ⟨Bornology.isBounded_singleton, by rw [diam_singleton]; exact hε⟩

/-- The closed unit interval `unitInterval` is a connected graphoid. -/
theorem isConnectedGraphoid_unitInterval : IsConnectedGraphoid unitInterval :=
  isTopologicalGraph_unitInterval.isConnectedGraphoid

/-- The one-point space `PUnit` is not a connected graphoid. -/
theorem not_isConnectedGraphoid_punit : ¬ IsConnectedGraphoid PUnit := by
  intro h
  obtain ⟨a, b, hab⟩ := h.nontrivial
  exact hab (Subsingleton.elim a b)

end Graphoids

section RetractionApproximation

/-- Uniform approximation of self-maps on a compact metric space by postcomposition with
`λ`-retractions onto subsets `G ⊆ X`. -/
theorem exists_lambda_comp_retraction_dist_lt {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : C(X, X)) {η : ℝ} (hη : 0 < η) :
    ∃ lam > 0, ∀ (G : Set X) (r : X → G) (hr : IsEpsilonRetraction G r lam) (g : C(G, X)),
      (∀ y : G, dist (g y) (f y) < lam) →
      dist (g.comp ⟨r, hr.continuous⟩) f < η := by
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (η / 3) (by positivity)
  refine ⟨min δ (η / 3), lt_min hδ (by positivity), fun G r hr g hgf ↦ ?_⟩
  have hpt : ∀ x : X, dist ((g.comp ⟨r, hr.continuous⟩) x) (f x) < 2 * η / 3 := by
    intro x
    have h1 : dist (g (r x)) (f (r x : X)) < η / 3 :=
      (hgf (r x)).trans_le (min_le_right δ (η / 3))
    have h2 : dist (f (r x : X)) (f x) < η / 3 :=
      huc (dist_comm x (r x : X) ▸ (hr.dist_lt x).trans_le (min_le_left δ (η / 3)))
    calc
      dist ((g.comp ⟨r, hr.continuous⟩) x) (f x)
          = dist (g (r x)) (f x) := rfl
      _ ≤ dist (g (r x)) (f (r x : X)) + dist (f (r x : X)) (f x) := dist_triangle _ _ _
      _ < η / 3 + η / 3 := add_lt_add h1 h2
      _ = 2 * η / 3 := by ring
  exact lt_trans ((ContinuousMap.dist_lt_iff (by positivity)).mpr hpt) (by linarith)

/-- Uniform approximation of self-maps on a compact metric space by postcomposition with
`λ`-retractions onto topological graphs `G ⊆ X` within the compact-convergence `λ`-ball. -/
theorem exists_lambda_comp_retraction_ball {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : C(X, X)) {η : ℝ} (hη : 0 < η) :
    ∃ lam > 0, ∀ (G : Set X) (hG : TopologicalSpace.IsTopologicalGraph G)
      (r : X → G) (hr : IsEpsilonRetraction G r lam) (g : C(G, X)),
      let _ : CompactSpace G := hG.compactSpace
      dist g (f.comp ⟨Subtype.val, continuous_subtypeVal⟩) < lam →
      dist (g.comp ⟨r, hr.continuous⟩) f < η := by
  obtain ⟨lam, hlam, hdist⟩ := exists_lambda_comp_retraction_dist_lt f hη
  refine ⟨lam, hlam, fun G hG r hr g hg ↦ ?_⟩
  let _ : CompactSpace G := hG.compactSpace
  refine hdist G r hr g fun y ↦ ?_
  exact (ContinuousMap.dist_apply_le_dist y).trans_lt hg

end RetractionApproximation

end Metric

end
