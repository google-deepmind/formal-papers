/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.GraphicalDerivative
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.TangentCone.Seq

/-!
# Interior Displacement Cones, Interior Graphical Derivatives, and Infimum-EDist Limits

First-order interior displacement (hypertangent / Dubovitskii–Milyutin) cones and interior
graphical derivatives of set-valued maps in real topological and seminormed vector spaces:

1. **Interior displacement cone (`VariationalAnalysis.interiorDisplacementCone`)**:
   defined as
   `{v | ∃ U ∈ 𝓝 v, ∃ δ > (0 : ℝ), ∀ v' ∈ U, ∀ t ∈ Set.Ioo (0 : ℝ) δ, x₀ + t • v' ∈ Ω}`.
   We establish the seminormed metric-ball characterization, openness, empty/universe formulas,
   monotonicity, finite intersection distributivity, translation invariance, positive scalar
   homogeneity, origin membership equivalence `0 ∈ interiorDisplacementCone Ω x₀ ↔ x₀ ∈ interior Ω`,
   inclusion into `interior (posTangentConeAt Ω x₀)` and `posTangentConeAt Ω x₀`, complement
   duality `interiorDisplacementCone Ω x₀ = (posTangentConeAt Ωᶜ x₀)ᶜ`, and convex radial-interior
   membership.
2. **Interior graphical derivative (`VariationalAnalysis.interiorGraphicalDeriv`)**:
   defined via the graph of `F : X → Set Y` by
   `{v | (u, v) ∈ interiorDisplacementCone (SetValuedMap.graph F) (x₀, y₀)}`, with graph
   identification, openness of values, inclusion in `graphicalDeriv F x₀ y₀ u`, and positive
   homogeneity.
3. **Extended-real infimum-distance (`Metric.infEDist`) characterizations**:
   exact `Filter.liminf` characterization of `v ∈ graphicalDeriv F x₀ y₀ u` and vanishing-limit
   characterization `Tendsto ... (𝓝 u ×ˢ 𝓝[>] 0) (𝓝 0)` for `v ∈ interiorGraphicalDeriv F x₀ y₀ u`
   using `Metric.infEDist` in `ℝ≥0∞` (avoiding `Metric.infDist _ ∅ = 0`).
4. **Nontrivial witnesses on `ℝ`**:
   exact computation of `interiorDisplacementCone (Set.Ici 0) 0 = Set.Ioi 0` (strictly contained in
   `posTangentConeAt (Set.Ici 0) 0 = Set.Ici 0`) and
   `interiorGraphicalDeriv Set.Ici 0 0 u = Set.Ioi u` (strictly contained in
   `graphicalDeriv Set.Ici 0 0 u = Set.Ici u`).

## Main declarations

- `VariationalAnalysis.interiorDisplacementCone`,
  `VariationalAnalysis.interiorDisplacementCone_def`,
  `VariationalAnalysis.mem_interiorDisplacementCone_iff`,
  `VariationalAnalysis.mem_interiorDisplacementCone_iff_ball`,
  `VariationalAnalysis.isOpen_interiorDisplacementCone`,
  `VariationalAnalysis.interiorDisplacementCone_empty`,
  `VariationalAnalysis.interiorDisplacementCone_univ`,
  `VariationalAnalysis.interiorDisplacementCone_mono`,
  `VariationalAnalysis.interiorDisplacementCone_inter`,
  `VariationalAnalysis.interiorDisplacementCone_translate`,
  `VariationalAnalysis.smul_mem_interiorDisplacementCone`,
  `VariationalAnalysis.zero_mem_interiorDisplacementCone_iff`,
  `VariationalAnalysis.mem_closure_of_mem_interiorDisplacementCone`,
  `VariationalAnalysis.interiorDisplacementCone_subset_posTangentConeAt`,
  `VariationalAnalysis.interiorDisplacementCone_subset_interior_posTangentConeAt`,
  `VariationalAnalysis.interiorDisplacementCone_eq_compl_posTangentConeAt_compl`,
  `VariationalAnalysis.sub_mem_interiorDisplacementCone_of_convex`,
  `VariationalAnalysis.mem_interiorDisplacementCone_of_sub_mem_interior`,
  `VariationalAnalysis.exists_pos_add_smul_mem_interior_of_mem_interiorDisplacementCone`,
  `VariationalAnalysis.mem_interiorDisplacementCone_iff_exists_pos_mem_interior_of_convex`.
- `VariationalAnalysis.interiorGraphicalDeriv`,
  `VariationalAnalysis.interiorGraphicalDeriv_def`,
  `VariationalAnalysis.mem_interiorGraphicalDeriv_iff`,
  `VariationalAnalysis.graph_interiorGraphicalDeriv`,
  `VariationalAnalysis.isOpen_interiorGraphicalDeriv`,
  `VariationalAnalysis.interiorGraphicalDeriv_subset_graphicalDeriv`,
  `VariationalAnalysis.smul_mem_interiorGraphicalDeriv`.
- `VariationalAnalysis.mem_graphicalDeriv_iff_liminf_infEDist_eq_zero`,
  `VariationalAnalysis.tendsto_infEDist_div_of_mem_interiorGraphicalDeriv`.
- `VariationalAnalysis.interiorDisplacementCone_Ici_zero`,
  `VariationalAnalysis.posTangentConeAt_Ici_zero`,
  `VariationalAnalysis.interiorDisplacementCone_Ici_zero_ssubset_posTangentConeAt`,
  `VariationalAnalysis.interiorGraphicalDeriv_Ici_zero`,
  `VariationalAnalysis.interiorGraphicalDeriv_Ici_zero_ssubset_graphicalDeriv`.

## References

* Amos Uderzo, *First-order approximations of multifunctions defined implicitly by "split"
  feasibility problems with applications to optimization*, arXiv:2608.28319 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology ENNReal

namespace VariationalAnalysis

/-! ### Interior displacement cone -/

section InteriorDisplacementCone

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The interior displacement (Dubovitskii–Milyutin) cone to `Ω : Set E` at `x₀ : E`: directions
`v` admitting a neighborhood `U ∈ 𝓝 v` and a step horizon `δ > 0` such that `x₀ + t • v' ∈ Ω`
for all `v' ∈ U` and all `t ∈ Set.Ioo (0 : ℝ) δ`. -/
@[expose] def interiorDisplacementCone (Ω : Set E) (x₀ : E) : Set E :=
  {v | ∃ U ∈ 𝓝 v, ∃ δ > (0 : ℝ), ∀ v' ∈ U, ∀ t ∈ Set.Ioo (0 : ℝ) δ, x₀ + t • v' ∈ Ω}

/-- Definitional unfolding of `VariationalAnalysis.interiorDisplacementCone`. -/
lemma interiorDisplacementCone_def (Ω : Set E) (x₀ : E) :
    interiorDisplacementCone Ω x₀ =
      {v | ∃ U ∈ 𝓝 v, ∃ δ > (0 : ℝ), ∀ v' ∈ U, ∀ t ∈ Set.Ioo (0 : ℝ) δ, x₀ + t • v' ∈ Ω} :=
  rfl

/-- Membership characterization of `VariationalAnalysis.interiorDisplacementCone`. -/
@[simp, grind =]
lemma mem_interiorDisplacementCone_iff {Ω : Set E} {x₀ v : E} :
    v ∈ interiorDisplacementCone Ω x₀ ↔
      ∃ U ∈ 𝓝 v, ∃ δ > (0 : ℝ), ∀ v' ∈ U, ∀ t ∈ Set.Ioo (0 : ℝ) δ, x₀ + t • v' ∈ Ω :=
  Iff.rfl

/-- The interior displacement cone `interiorDisplacementCone Ω x₀` is always open. -/
theorem isOpen_interiorDisplacementCone (Ω : Set E) (x₀ : E) :
    IsOpen (interiorDisplacementCone Ω x₀) := by
  refine isOpen_iff_mem_nhds.mpr fun v hv ↦ ?_
  rcases mem_interiorDisplacementCone_iff.mp hv with ⟨U, hU, δ, hδ, hmem⟩
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hV_open, hvV⟩
  exact Filter.mem_of_superset (hV_open.mem_nhds hvV) fun w hw ↦
    ⟨V, hV_open.mem_nhds hw, δ, hδ, fun v' hv' t ht ↦ hmem v' (hVU hv') t ht⟩

/-- The interior displacement cone of the empty set is empty. -/
@[simp]
theorem interiorDisplacementCone_empty (x₀ : E) :
    interiorDisplacementCone (∅ : Set E) x₀ = ∅ := by
  ext v
  simp only [mem_interiorDisplacementCone_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro U hU δ hδ hmem
  exact hmem v (mem_of_mem_nhds hU) (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩

/-- The interior displacement cone of `Set.univ` is `Set.univ`. -/
@[simp]
theorem interiorDisplacementCone_univ (x₀ : E) :
    interiorDisplacementCone (Set.univ : Set E) x₀ = Set.univ := by
  ext v
  simp only [mem_interiorDisplacementCone_iff, mem_univ, iff_true]
  exact ⟨Set.univ, Filter.univ_mem, 1, one_pos, fun _ _ _ _ ↦ trivial⟩

/-- Monotonicity of `interiorDisplacementCone` with respect to set inclusion. -/
theorem interiorDisplacementCone_mono {Ω₁ Ω₂ : Set E} (hΩ : Ω₁ ⊆ Ω₂) (x₀ : E) :
    interiorDisplacementCone Ω₁ x₀ ⊆ interiorDisplacementCone Ω₂ x₀ := by
  rintro v ⟨U, hU, δ, hδ, hmem⟩
  exact ⟨U, hU, δ, hδ, fun v' hv' t ht ↦ hΩ (hmem v' hv' t ht)⟩

/-- The interior displacement cone distributes over binary intersections. -/
theorem interiorDisplacementCone_inter (Ω₁ Ω₂ : Set E) (x₀ : E) :
    interiorDisplacementCone (Ω₁ ∩ Ω₂) x₀ =
      interiorDisplacementCone Ω₁ x₀ ∩ interiorDisplacementCone Ω₂ x₀ := by
  refine Subset.antisymm
    (subset_inter (interiorDisplacementCone_mono inter_subset_left x₀)
      (interiorDisplacementCone_mono inter_subset_right x₀)) ?_
  rintro v ⟨⟨U₁, hU₁, δ₁, hδ₁, h₁⟩, ⟨U₂, hU₂, δ₂, hδ₂, h₂⟩⟩
  refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v' hv' t ht ↦ ?_⟩
  exact ⟨h₁ v' hv'.1 t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩,
    h₂ v' hv'.2 t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩⟩

/-- Simultaneous translation of `Ω` and `x₀` by `a` preserves `interiorDisplacementCone`. -/
theorem interiorDisplacementCone_translate (Ω : Set E) (x₀ a : E) :
    interiorDisplacementCone ((· + a) '' Ω) (x₀ + a) = interiorDisplacementCone Ω x₀ := by
  ext v
  simp only [mem_interiorDisplacementCone_iff]
  refine exists_congr fun U ↦ and_congr_right fun _ ↦ exists_congr fun δ ↦
    and_congr_right fun _ ↦ forall₂_congr fun v' _ ↦ forall₂_congr fun t _ ↦ ?_
  constructor
  · rintro ⟨y, hy, hya⟩
    dsimp only at hya
    have hy_eq : y = x₀ + t • v' := add_right_cancel (by rw [hya]; abel)
    rwa [← hy_eq]
  · intro hmem
    exact ⟨x₀ + t • v', hmem, by abel_nf⟩

/-- Positive scalar homogeneity of `interiorDisplacementCone` for `c > 0`. -/
theorem smul_mem_interiorDisplacementCone [ContinuousConstSMul ℝ E] {Ω : Set E} {x₀ v : E}
    (hv : v ∈ interiorDisplacementCone Ω x₀) {c : ℝ} (hc : 0 < c) :
    c • v ∈ interiorDisplacementCone Ω x₀ := by
  rcases mem_interiorDisplacementCone_iff.mp hv with ⟨U, hU, δ, hδ, hmem⟩
  have hpre : (fun w : E ↦ c⁻¹ • w) ⁻¹' U ∈ 𝓝 (c • v) := by
    refine (continuous_const_smul c⁻¹).continuousAt.preimage_mem_nhds ?_
    simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using hU
  refine ⟨(fun w : E ↦ c⁻¹ • w) ⁻¹' U, hpre, δ / c, div_pos hδ hc, fun w hw t ht ↦ ?_⟩
  have htc : t * c ∈ Set.Ioo (0 : ℝ) δ :=
    ⟨mul_pos ht.1 hc, (lt_div_iff₀ hc).mp ht.2⟩
  have hpt : x₀ + (t * c) • (c⁻¹ • w) = x₀ + t • w := by
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
  simpa [hpt] using hmem (c⁻¹ • w) hw (t * c) htc

/-- Zero belongs to `interiorDisplacementCone Ω x₀` if and only if `x₀ ∈ interior Ω`. -/
theorem zero_mem_interiorDisplacementCone_iff [ContinuousAdd E] [ContinuousSMul ℝ E]
    (Ω : Set E) (x₀ : E) :
    (0 : E) ∈ interiorDisplacementCone Ω x₀ ↔ x₀ ∈ interior Ω := by
  constructor
  · rintro ⟨U, hU, δ, hδ, hmem⟩
    let t₀ : ℝ := δ / 2
    have ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) δ := ⟨half_pos hδ, half_lt_self hδ⟩
    let φ : E → E := fun y ↦ t₀⁻¹ • (y + (-1 : ℝ) • x₀)
    have hφ_sub : ∀ y : E, φ y = t₀⁻¹ • (y - x₀) := fun y ↦ by
      simp [φ, sub_eq_add_neg]
    have hcont : Continuous φ :=
      (continuous_id.add continuous_const).const_smul t₀⁻¹
    have hpre : φ ⁻¹' U ∈ 𝓝 x₀ := by
      refine hcont.continuousAt.preimage_mem_nhds ?_
      simpa [hφ_sub, sub_self, smul_zero] using hU
    refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hpre fun y hy ↦ ?_)
    have hpt : x₀ + t₀ • φ y = y := by
      rw [hφ_sub, smul_smul, mul_inv_cancel₀ ht₀.1.ne', one_smul, add_sub_cancel]
    simpa [hpt] using hmem (φ y) hy t₀ ht₀
  · intro hx₀
    have hΩ : Ω ∈ 𝓝 x₀ := mem_interior_iff_mem_nhds.mp hx₀
    have hcont : Continuous fun p : E × ℝ ↦ x₀ + p.2 • p.1 :=
      continuous_const.add (continuous_snd.smul continuous_fst)
    have hprod : {p : E × ℝ | x₀ + p.2 • p.1 ∈ Ω} ∈ 𝓝 ((0 : E), (0 : ℝ)) := by
      refine hcont.continuousAt.preimage_mem_nhds ?_
      simpa using hΩ
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hprod
    rcases hprod with ⟨U, hU, W, hW, hUW⟩
    rcases Metric.mem_nhds_iff.mp hW with ⟨δ, hδ, hball⟩
    refine ⟨U, hU, δ, hδ, fun v' hv' t ht ↦ ?_⟩
    have hmem_pair : (v', t) ∈ {p : E × ℝ | x₀ + p.2 • p.1 ∈ Ω} :=
      hUW ⟨hv', hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact ht.2)⟩
    exact hmem_pair

/-- Every direction in `interiorDisplacementCone Ω x₀` belongs to `posTangentConeAt Ω x₀`. -/
theorem interiorDisplacementCone_subset_posTangentConeAt [ContinuousSMul ℝ E]
    (Ω : Set E) (x₀ : E) :
    interiorDisplacementCone Ω x₀ ⊆ posTangentConeAt Ω x₀ := by
  rintro v ⟨U, hU, δ, hδ, hmem⟩
  refine mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi
    (ξ := fun t : ℝ ↦ x₀ + t • v) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    exact hmem v (mem_of_mem_nhds hU) t ht
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

/-- Since `interiorDisplacementCone Ω x₀` is open and contained in `posTangentConeAt Ω x₀`, it is
contained in `interior (posTangentConeAt Ω x₀)`. -/
theorem interiorDisplacementCone_subset_interior_posTangentConeAt [ContinuousSMul ℝ E]
    (Ω : Set E) (x₀ : E) :
    interiorDisplacementCone Ω x₀ ⊆ interior (posTangentConeAt Ω x₀) :=
  interior_maximal (interiorDisplacementCone_subset_posTangentConeAt Ω x₀)
    (isOpen_interiorDisplacementCone Ω x₀)

/-- Nonemptiness of `interiorDisplacementCone Ω x₀` implies `x₀ ∈ closure Ω`. -/
theorem mem_closure_of_mem_interiorDisplacementCone
    [ContinuousAdd E] [ContinuousSMul ℝ E] {Ω : Set E} {x₀ v : E}
    (hv : v ∈ interiorDisplacementCone Ω x₀) : x₀ ∈ closure Ω :=
  mem_closure_of_nonempty_tangentConeAt
    ⟨v, interiorDisplacementCone_subset_posTangentConeAt Ω x₀ hv⟩

end InteriorDisplacementCone

section SeminormedDisplacement

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Metric-ball characterization of `interiorDisplacementCone` in a real seminormed space:
`v ∈ interiorDisplacementCone Ω x₀` iff there exists `δ > 0` such that `x₀ + t • v' ∈ Ω` for
every `v' ∈ Metric.ball v δ` and `t ∈ Set.Ioo (0 : ℝ) δ`. -/
theorem mem_interiorDisplacementCone_iff_ball {Ω : Set E} {x₀ v : E} :
    v ∈ interiorDisplacementCone Ω x₀ ↔
      ∃ δ > (0 : ℝ), ∀ v' ∈ Metric.ball v δ, ∀ t ∈ Set.Ioo (0 : ℝ) δ, x₀ + t • v' ∈ Ω := by
  constructor
  · rintro ⟨U, hU, δ₁, hδ₁, hmem⟩
    rcases Metric.mem_nhds_iff.mp hU with ⟨r, hr, hball⟩
    refine ⟨min r δ₁, lt_min hr hδ₁, fun v' hv' t ht ↦ ?_⟩
    exact hmem v' (hball (Metric.ball_subset_ball (min_le_left _ _) hv')) t
      ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  · rintro ⟨δ, hδ, hmem⟩
    exact ⟨Metric.ball v δ, Metric.ball_mem_nhds v hδ, δ, hδ, hmem⟩

/-- Complement duality in real seminormed spaces: `interiorDisplacementCone Ω x₀` is the
complement of the positive tangent cone to `Ωᶜ` at `x₀`. -/
theorem interiorDisplacementCone_eq_compl_posTangentConeAt_compl (Ω : Set E) (x₀ : E) :
    interiorDisplacementCone Ω x₀ = (posTangentConeAt Ωᶜ x₀)ᶜ := by
  ext v
  simp only [mem_interiorDisplacementCone_iff_ball, mem_compl_iff,
    mem_posTangentConeAt_iff_exists_seq_pos]
  constructor
  · rintro ⟨δ, hδ, hmem⟩ ⟨h, w, hh_pos, hh_lim, hw_lim, hcompl⟩
    rcases eventually_atTop.mp ((hh_lim.eventually (Iio_mem_nhds hδ)).and
      (hw_lim.eventually (Metric.ball_mem_nhds v hδ))) with ⟨N, hN⟩
    have hN0 := hN N le_rfl
    exact hcompl N (hmem (w N) hN0.2 (h N) ⟨hh_pos N, hN0.1⟩)
  · intro hnot
    by_contra hno
    push Not at hno
    have hex : ∀ n : ℕ, ∃ v' ∈ Metric.ball v (1 / ((n : ℝ) + 1)),
        ∃ t ∈ Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)), x₀ + t • v' ∈ Ωᶜ := fun n ↦ by
      rcases hno (1 / ((n : ℝ) + 1)) (by positivity) with ⟨v', hv', t, ht, hnot_mem⟩
      exact ⟨v', hv', t, ht, hnot_mem⟩
    choose w hw_ball h hh_mem hcompl using hex
    refine hnot ⟨h, w, fun n ↦ (hh_mem n).1, ?_, ?_, hcompl⟩
    · exact squeeze_zero (fun n ↦ (hh_mem n).1.le) (fun n ↦ (hh_mem n).2.le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    · rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (Metric.mem_ball.mp (hw_ball n)).le)
        tendsto_one_div_add_atTop_nhds_zero_nat

end SeminormedDisplacement

section ConvexDisplacement

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]

/-- For a convex set `Ω` with `x₀ ∈ Ω` and `y ∈ interior Ω`, the chord `y - x₀` lies in
`interiorDisplacementCone Ω x₀`. -/
theorem sub_mem_interiorDisplacementCone_of_convex {Ω : Set E} (hΩ : Convex ℝ Ω)
    {x₀ y : E} (hx₀ : x₀ ∈ Ω) (hy : y ∈ interior Ω) :
    y - x₀ ∈ interiorDisplacementCone Ω x₀ := by
  have hΩy : Ω ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hy
  have hpre : (fun v' : E ↦ x₀ + v') ⁻¹' Ω ∈ 𝓝 (y - x₀) := by
    refine (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds ?_
    simpa [add_sub_cancel] using hΩy
  refine ⟨(fun v' : E ↦ x₀ + v') ⁻¹' Ω, hpre, 1, one_pos, fun v' hv' s hs ↦ ?_⟩
  have hpt : x₀ + s • v' = (1 - s) • x₀ + s • (x₀ + v') := by
    rw [sub_smul, one_smul, smul_add]
    abel
  rw [hpt]
  exact hΩ hx₀ hv' (sub_nonneg.mpr hs.2.le) hs.1.le (sub_add_cancel 1 s)

variable [ContinuousSMul ℝ E]

/-- For a convex set `Ω` with `x₀ ∈ Ω` and `y ∈ interior Ω`, every positive radial scaling
`t • (y - x₀)` (`t > 0`) lies in `interiorDisplacementCone Ω x₀`. -/
theorem mem_interiorDisplacementCone_of_sub_mem_interior {Ω : Set E} (hΩ : Convex ℝ Ω)
    {x₀ y : E} (hx₀ : x₀ ∈ Ω) (hy : y ∈ interior Ω) {t : ℝ} (ht : 0 < t) :
    t • (y - x₀) ∈ interiorDisplacementCone Ω x₀ :=
  smul_mem_interiorDisplacementCone (sub_mem_interiorDisplacementCone_of_convex hΩ hx₀ hy) ht

/-- If `v ∈ interiorDisplacementCone Ω x₀`, then for every sufficiently small `t > 0` the point
`x₀ + t • v` lies in `interior Ω`. -/
theorem exists_pos_add_smul_mem_interior_of_mem_interiorDisplacementCone
    {Ω : Set E} {x₀ v : E} (hv : v ∈ interiorDisplacementCone Ω x₀) :
    ∃ δ > (0 : ℝ), ∀ t ∈ Set.Ioo (0 : ℝ) δ, x₀ + t • v ∈ interior Ω := by
  rcases mem_interiorDisplacementCone_iff.mp hv with ⟨U, hU, δ, hδ, hmem⟩
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  let φ : E → E := fun y ↦ t⁻¹ • (y + (-1 : ℝ) • x₀)
  have hφ_sub : ∀ y : E, φ y = t⁻¹ • (y - x₀) := fun y ↦ by
    simp [φ, sub_eq_add_neg]
  have hcont : Continuous φ :=
    (continuous_id.add continuous_const).const_smul t⁻¹
  have hpre : φ ⁻¹' U ∈ 𝓝 (x₀ + t • v) := by
    refine hcont.continuousAt.preimage_mem_nhds ?_
    simpa [hφ_sub, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.1.ne'] using hU
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hpre fun y hy ↦ ?_)
  have hpt : x₀ + t • φ y = y := by
    rw [hφ_sub, smul_smul, mul_inv_cancel₀ ht.1.ne', one_smul, add_sub_cancel]
  simpa [hpt] using hmem (φ y) hy t ht

/-- For a convex set `Ω` with `x₀ ∈ Ω`, `v ∈ interiorDisplacementCone Ω x₀` if and only if
`x₀ + t • v ∈ interior Ω` for some `t > 0`. -/
theorem mem_interiorDisplacementCone_iff_exists_pos_mem_interior_of_convex
    {Ω : Set E} (hΩ : Convex ℝ Ω) {x₀ : E} (hx₀ : x₀ ∈ Ω) (v : E) :
    v ∈ interiorDisplacementCone Ω x₀ ↔ ∃ t > (0 : ℝ), x₀ + t • v ∈ interior Ω := by
  constructor
  · intro hv
    rcases exists_pos_add_smul_mem_interior_of_mem_interiorDisplacementCone hv with ⟨δ, hδ, hmem⟩
    exact ⟨δ / 2, half_pos hδ, hmem (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩⟩
  · rintro ⟨t, ht, hy⟩
    have hv : v = t⁻¹ • ((x₀ + t • v) - x₀) := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    rw [hv]
    exact mem_interiorDisplacementCone_of_sub_mem_interior hΩ hx₀ hy (inv_pos.mpr ht)

end ConvexDisplacement

/-! ### Interior graphical derivative -/

section InteriorGraphicalDerivative

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- The interior graphical derivative `D°F(x₀ | y₀)(u)` of `F : X → Set Y` at `(x₀, y₀)` in
direction `u`, defined via `interiorDisplacementCone (SetValuedMap.graph F) (x₀, y₀)`. -/
@[expose] def interiorGraphicalDeriv (F : X → Set Y) (x₀ : X) (y₀ : Y) (u : X) : Set Y :=
  {v | (u, v) ∈ interiorDisplacementCone (SetValuedMap.graph F) (x₀, y₀)}

/-- Definitional unfolding of `VariationalAnalysis.interiorGraphicalDeriv`. -/
lemma interiorGraphicalDeriv_def (F : X → Set Y) (x₀ : X) (y₀ : Y) (u : X) :
    interiorGraphicalDeriv F x₀ y₀ u =
      {v | (u, v) ∈ interiorDisplacementCone (SetValuedMap.graph F) (x₀, y₀)} :=
  rfl

/-- Membership characterization of `VariationalAnalysis.interiorGraphicalDeriv`. -/
@[simp, grind =]
lemma mem_interiorGraphicalDeriv_iff {F : X → Set Y} {x₀ u : X} {y₀ v : Y} :
    v ∈ interiorGraphicalDeriv F x₀ y₀ u ↔
      (u, v) ∈ interiorDisplacementCone (SetValuedMap.graph F) (x₀, y₀) :=
  Iff.rfl

/-- The graph of `interiorGraphicalDeriv F x₀ y₀` equals
`interiorDisplacementCone (SetValuedMap.graph F) (x₀, y₀)`. -/
theorem graph_interiorGraphicalDeriv (F : X → Set Y) (x₀ : X) (y₀ : Y) :
    SetValuedMap.graph (interiorGraphicalDeriv F x₀ y₀) =
      interiorDisplacementCone (SetValuedMap.graph F) (x₀, y₀) := by
  ext ⟨u, v⟩
  rfl

/-- Every value `interiorGraphicalDeriv F x₀ y₀ u` is an open subset of `Y`. -/
theorem isOpen_interiorGraphicalDeriv (F : X → Set Y) (x₀ : X) (y₀ : Y) (u : X) :
    IsOpen (interiorGraphicalDeriv F x₀ y₀ u) :=
  (isOpen_interiorDisplacementCone (SetValuedMap.graph F) (x₀, y₀)).preimage
    (continuous_const.prodMk continuous_id)

/-- The interior graphical derivative is contained in the Bouligand graphical derivative. -/
theorem interiorGraphicalDeriv_subset_graphicalDeriv
    [ContinuousSMul ℝ X] [ContinuousSMul ℝ Y]
    (F : X → Set Y) (x₀ : X) (y₀ : Y) (u : X) :
    interiorGraphicalDeriv F x₀ y₀ u ⊆ graphicalDeriv F x₀ y₀ u :=
  fun _ hv ↦ interiorDisplacementCone_subset_posTangentConeAt (SetValuedMap.graph F) (x₀, y₀) hv

/-- Positive scalar homogeneity of `interiorGraphicalDeriv` for `c > 0`. -/
theorem smul_mem_interiorGraphicalDeriv [ContinuousConstSMul ℝ X] [ContinuousConstSMul ℝ Y]
    {F : X → Set Y} {x₀ u : X} {y₀ v : Y}
    (hv : v ∈ interiorGraphicalDeriv F x₀ y₀ u) {c : ℝ} (hc : 0 < c) :
    c • v ∈ interiorGraphicalDeriv F x₀ y₀ (c • u) :=
  smul_mem_interiorDisplacementCone hv hc

end InteriorGraphicalDerivative

/-! ### Extended-real `Metric.infEDist` characterizations -/

section InfEDistCharacterizations

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Extended-real infimum-distance (`Metric.infEDist`) characterization of the graphical
derivative: `v ∈ graphicalDeriv F x₀ y₀ u` iff the directional quotient
`Metric.infEDist (y₀ + t • v) (F (x₀ + t • u')) / ENNReal.ofReal t` has `Filter.liminf` equal to
`0` along `𝓝 u ×ˢ 𝓝[>] (0 : ℝ)`. -/
theorem mem_graphicalDeriv_iff_liminf_infEDist_eq_zero
    {F : X → Set Y} {x₀ u : X} {y₀ v : Y} :
    v ∈ graphicalDeriv F x₀ y₀ u ↔
      Filter.liminf
        (fun p : X × ℝ ↦
          Metric.infEDist (y₀ + p.2 • v) (F (x₀ + p.2 • p.1)) / ENNReal.ofReal p.2)
        (𝓝 u ×ˢ 𝓝[>] (0 : ℝ)) = 0 := by
  let g : X × ℝ → ℝ≥0∞ := fun p ↦
    Metric.infEDist (y₀ + p.2 • v) (F (x₀ + p.2 • p.1)) / ENNReal.ofReal p.2
  let l : Filter (X × ℝ) := 𝓝 u ×ˢ 𝓝[>] (0 : ℝ)
  change v ∈ graphicalDeriv F x₀ y₀ u ↔ Filter.liminf g l = 0
  constructor
  · intro hv
    rcases mem_posTangentConeAt_iff_exists_seq_pos.mp hv with
      ⟨h, w, hh_pos, hh_lim, hw_lim, hmem⟩
    let uSeq : ℕ → X := fun n ↦ (w n).1
    let vSeq : ℕ → Y := fun n ↦ (w n).2
    have hu_lim : Tendsto uSeq atTop (𝓝 u) :=
      (continuous_fst.tendsto (u, v)).comp hw_lim
    have hv_lim : Tendsto vSeq atTop (𝓝 v) :=
      (continuous_snd.tendsto (u, v)).comp hw_lim
    have hh_gt : Tendsto h atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within h hh_lim (Eventually.of_forall hh_pos)
    let p : ℕ → X × ℝ := fun n ↦ (uSeq n, h n)
    have hp_lim : Tendsto p atTop l := hu_lim.prodMk hh_gt
    have hg_le : ∀ n : ℕ, g (p n) ≤ ENNReal.ofReal ‖v - vSeq n‖ := fun n ↦ by
      dsimp only [g, p]
      have hyn : y₀ + h n • vSeq n ∈ F (x₀ + h n • uSeq n) := hmem n
      have hinf : Metric.infEDist (y₀ + h n • v) (F (x₀ + h n • uSeq n)) ≤
          edist (y₀ + h n • v) (y₀ + h n • vSeq n) :=
        Metric.infEDist_le_edist_of_mem hyn
      have hedist : edist (y₀ + h n • v) (y₀ + h n • vSeq n) =
          ENNReal.ofReal (h n) * ENNReal.ofReal ‖v - vSeq n‖ := by
        rw [edist_dist, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (hh_pos n).le, ENNReal.ofReal_mul (hh_pos n).le]
      have hpos_e : (0 : ℝ≥0∞) < ENNReal.ofReal (h n) := ENNReal.ofReal_pos.mpr (hh_pos n)
      calc
        Metric.infEDist (y₀ + h n • v) (F (x₀ + h n • uSeq n)) / ENNReal.ofReal (h n)
          ≤ (ENNReal.ofReal (h n) * ENNReal.ofReal ‖v - vSeq n‖) / ENNReal.ofReal (h n) :=
            ENNReal.div_le_div_right (hedist ▸ hinf) _
        _ = ENNReal.ofReal ‖v - vSeq n‖ := by
            rw [mul_comm, ENNReal.mul_div_cancel_right hpos_e.ne' ENNReal.ofReal_ne_top]
    have hnorm0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ‖v - vSeq n‖) atTop (𝓝 (0 : ℝ≥0∞)) := by
      have h0 : Tendsto (fun n : ℕ ↦ ‖v - vSeq n‖) atTop (𝓝 (0 : ℝ)) := by
        simpa [sub_self] using (tendsto_const_nhds (x := v) |>.sub hv_lim).norm
      simpa using ENNReal.tendsto_ofReal h0
    have hgp0 : Tendsto (g ∘ p) atTop (𝓝 (0 : ℝ≥0∞)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm0
        (fun _ ↦ zero_le) hg_le
    refine le_antisymm ?_ zero_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    have hfreq : ∃ᶠ q in l, g q ≤ (ε : ℝ≥0∞) := by
      have hev : ∀ᶠ n in atTop, g (p n) < (ε : ℝ≥0∞) :=
        hgp0.eventually (Iio_mem_nhds (ENNReal.coe_pos.mpr hε))
      exact (hp_lim.frequently (p := fun q ↦ g q < (ε : ℝ≥0∞)) hev.frequently).mono
        fun _ hlt ↦ hlt.le
    exact Filter.liminf_le_of_frequently_le' hfreq
  · intro hlim0
    have hstep : ∀ n : ℕ, ∃ u_n ∈ Metric.ball u (1 / ((n : ℝ) + 1)),
        ∃ t_n ∈ Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)),
          g (u_n, t_n) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n ↦ by
      have hε : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      have hfreq : ∃ᶠ p in l, g p < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
        by_contra hnot
        rw [Filter.not_frequently] at hnot
        have hle : ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ Filter.liminf g l :=
          Filter.le_liminf_of_le (by isBoundedDefault)
            (hnot.mono fun _ hle ↦ not_lt.mp hle)
        rw [hlim0] at hle
        exact not_lt_of_ge hle hε
      have hnhds : Metric.ball u (1 / ((n : ℝ) + 1)) ×ˢ
          Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) ∈ l :=
        Filter.prod_mem_prod (Metric.ball_mem_nhds u (by positivity))
          (Ioo_mem_nhdsGT (by positivity))
      rcases (hfreq.and_eventually hnhds).exists with ⟨⟨u_n, t_n⟩, hlt, hu_n, ht_n⟩
      exact ⟨u_n, hu_n, t_n, ht_n, hlt⟩
    choose uSeq hu_ball h hh_mem hg_lt using hstep
    have hex_y : ∀ n : ℕ, ∃ y_n ∈ F (x₀ + h n • uSeq n),
        dist (y₀ + h n • v) y_n < (1 / ((n : ℝ) + 1)) * h n := fun n ↦ by
      have hpos_e : (0 : ℝ≥0∞) < ENNReal.ofReal (h n) := ENNReal.ofReal_pos.mpr (hh_mem n).1
      have hlt_mul : Metric.infEDist (y₀ + h n • v) (F (x₀ + h n • uSeq n)) <
          ENNReal.ofReal (1 / ((n : ℝ) + 1)) * ENNReal.ofReal (h n) :=
        (ENNReal.div_lt_iff (Or.inl hpos_e.ne') (Or.inl ENNReal.ofReal_ne_top)).mp (hg_lt n)
      rw [← ENNReal.ofReal_mul (by positivity)] at hlt_mul
      rcases Metric.infEDist_lt_iff.mp hlt_mul with ⟨y_n, hy_n, hedist⟩
      refine ⟨y_n, hy_n, ?_⟩
      rw [edist_dist] at hedist
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by positivity) (hh_mem n).1)).mp hedist
    choose ySeq hy_mem hy_dist using hex_y
    let vSeq : ℕ → Y := fun n ↦ (h n)⁻¹ • (ySeq n - y₀)
    refine mem_graphicalDeriv_iff.mpr (mem_posTangentConeAt_iff_exists_seq_pos.mpr
      ⟨h, fun n ↦ (uSeq n, vSeq n), fun n ↦ (hh_mem n).1, ?_, ?_, fun n ↦ ?_⟩)
    · exact squeeze_zero (fun n ↦ (hh_mem n).1.le) (fun n ↦ (hh_mem n).2.le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    · have hu_lim : Tendsto uSeq atTop (𝓝 u) := by
        rw [tendsto_iff_dist_tendsto_zero]
        exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (Metric.mem_ball.mp (hu_ball n)).le)
          tendsto_one_div_add_atTop_nhds_zero_nat
      have hv_lim : Tendsto vSeq atTop (𝓝 v) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hhn : 0 < h n := (hh_mem n).1
        have hdiff : vSeq n - v = (h n)⁻¹ • (ySeq n - (y₀ + h n • v)) := by
          calc
            (h n)⁻¹ • (ySeq n - y₀) - v
              = (h n)⁻¹ • (ySeq n - y₀) - (h n)⁻¹ • (h n • v) := by
                  rw [smul_smul, inv_mul_cancel₀ hhn.ne', one_smul]
            _ = (h n)⁻¹ • (ySeq n - (y₀ + h n • v)) := by
                  rw [← smul_sub, sub_sub]
        rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hhn.le), ← dist_eq_norm']
        calc
          (h n)⁻¹ * dist (y₀ + h n • v) (ySeq n)
            ≤ (h n)⁻¹ * ((1 / ((n : ℝ) + 1)) * h n) :=
              mul_le_mul_of_nonneg_left (hy_dist n).le (inv_nonneg.mpr hhn.le)
          _ = 1 / ((n : ℝ) + 1) := by field_simp [hhn.ne']
      exact hu_lim.prodMk_nhds hv_lim
    · change y₀ + h n • vSeq n ∈ F (x₀ + h n • uSeq n)
      have hpt : y₀ + h n • vSeq n = ySeq n := by
        dsimp only [vSeq]
        rw [smul_smul, mul_inv_cancel₀ (hh_mem n).1.ne', one_smul, add_sub_cancel]
      rw [hpt]
      exact hy_mem n

/-- If `v ∈ interiorGraphicalDeriv F x₀ y₀ u`, then the directional quotient
`Metric.infEDist (y₀ + t • v) (F (x₀ + t • u')) / ENNReal.ofReal t` converges to `0` along
`𝓝 u ×ˢ 𝓝[>] (0 : ℝ)`. -/
theorem tendsto_infEDist_div_of_mem_interiorGraphicalDeriv
    {F : X → Set Y} {x₀ u : X} {y₀ v : Y}
    (hv : v ∈ interiorGraphicalDeriv F x₀ y₀ u) :
    Tendsto
      (fun p : X × ℝ ↦
        Metric.infEDist (y₀ + p.2 • v) (F (x₀ + p.2 • p.1)) / ENNReal.ofReal p.2)
      (𝓝 u ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rcases mem_interiorGraphicalDeriv_iff.mp hv with ⟨W, hW, δ, hδ, hmem⟩
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hW
  rcases hW with ⟨U, hU, V, hV, hUV⟩
  have hvV : v ∈ V := mem_of_mem_nhds hV
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.prod_mem_prod hU (Ioo_mem_nhdsGT hδ)] with ⟨u', t⟩ ⟨hu', ht⟩
  have hmem_F : y₀ + t • v ∈ F (x₀ + t • u') :=
    hmem (u', v) (hUV ⟨hu', hvV⟩) t ht
  simp [Metric.infEDist_zero_of_mem hmem_F]

end InfEDistCharacterizations

/-! ### Nontrivial witnesses on `ℝ` -/

section Witnesses

/-- On `ℝ`, the interior displacement cone of `Set.Ici (0 : ℝ)` at `0` equals `Set.Ioi 0`. -/
theorem interiorDisplacementCone_Ici_zero :
    interiorDisplacementCone (Set.Ici (0 : ℝ)) 0 = Set.Ioi 0 := by
  ext v
  constructor
  · intro hv
    rcases mem_interiorDisplacementCone_iff.mp hv with ⟨U, hU, δ, hδ, hmem⟩
    have hv_nonneg : 0 ≤ v := by
      have h1 : (0 : ℝ) ≤ 0 + (δ / 2) • v :=
        hmem v (mem_of_mem_nhds hU) (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩
      rw [zero_add, smul_eq_mul] at h1
      exact nonneg_of_mul_nonneg_right h1 (half_pos hδ)
    refine lt_of_le_of_ne hv_nonneg fun hv0 ↦ ?_
    have h0_mem : (0 : ℝ) ∈ interiorDisplacementCone (Set.Ici (0 : ℝ)) 0 := hv0 ▸ hv
    have h0_int : (0 : ℝ) ∈ interior (Set.Ici (0 : ℝ)) :=
      (zero_mem_interiorDisplacementCone_iff (Set.Ici (0 : ℝ)) 0).mp h0_mem
    rw [interior_Ici] at h0_int
    exact lt_irrefl 0 h0_int
  · intro hv
    refine ⟨Set.Ioi 0, Ioi_mem_nhds hv, 1, one_pos, fun v' hv' t ht ↦ ?_⟩
    rw [mem_Ici, zero_add, smul_eq_mul]
    exact mul_nonneg ht.1.le (le_of_lt hv')

/-- On `ℝ`, the positive Bouligand tangent cone of `Set.Ici (0 : ℝ)` at `0` equals `Set.Ici 0`. -/
theorem posTangentConeAt_Ici_zero :
    posTangentConeAt (Set.Ici (0 : ℝ)) 0 = Set.Ici 0 := by
  ext v
  rw [mem_posTangentConeAt_iff_exists_seq_pos]
  constructor
  · rintro ⟨h, w, hh_pos, -, hw_lim, hmem⟩
    refine isClosed_Ici.mem_of_tendsto hw_lim (Eventually.of_forall fun n ↦ ?_)
    have h1 : (0 : ℝ) ≤ 0 + h n • w n := hmem n
    rw [zero_add, smul_eq_mul] at h1
    exact nonneg_of_mul_nonneg_right h1 (hh_pos n)
  · intro hv
    refine ⟨fun n ↦ 1 / ((n : ℝ) + 1), fun _ ↦ v, fun _ ↦ by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds, fun n ↦ ?_⟩
    rw [mem_Ici, zero_add, smul_eq_mul]
    exact mul_nonneg (by positivity) hv

/-- Strict separation witness on `ℝ`: `interiorDisplacementCone (Set.Ici 0) 0` is a proper subset
of `posTangentConeAt (Set.Ici 0) 0`. -/
theorem interiorDisplacementCone_Ici_zero_ssubset_posTangentConeAt :
    interiorDisplacementCone (Set.Ici (0 : ℝ)) 0 ⊂ posTangentConeAt (Set.Ici (0 : ℝ)) 0 := by
  rw [interiorDisplacementCone_Ici_zero, posTangentConeAt_Ici_zero]
  exact ⟨Ioi_subset_Ici_self, fun h ↦ lt_irrefl 0 (h le_rfl)⟩

/-- On `ℝ`, the epigraph map `Set.Ici : ℝ → Set ℝ` has interior graphical derivative
`Set.Ioi u` at `(0, 0)` in every direction `u : ℝ`. -/
theorem interiorGraphicalDeriv_Ici_zero (u : ℝ) :
    interiorGraphicalDeriv Set.Ici (0 : ℝ) 0 u = Set.Ioi u := by
  ext v
  constructor
  · intro hv
    rcases mem_interiorGraphicalDeriv_iff.mp hv with ⟨W, hW, δ, hδ, hmem⟩
    have huv_le : u ≤ v := by
      have h1 : (0 : ℝ) + (δ / 2) • u ≤ 0 + (δ / 2) • v :=
        hmem (u, v) (mem_of_mem_nhds hW) (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩
      simp only [zero_add, smul_eq_mul] at h1
      exact le_of_mul_le_mul_left h1 (half_pos hδ)
    refine lt_of_le_of_ne huv_le fun huv_eq ↦ ?_
    subst huv_eq
    rcases Metric.mem_nhds_iff.mp hW with ⟨r, hr, hball⟩
    have hp_ball : (u + r / 2, u - r / 2) ∈ Metric.ball (u, u) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      change ‖((u + r / 2) - u, (u - r / 2) - u)‖ < r
      rw [Prod.norm_def, add_sub_cancel_left, sub_sub_cancel_left, norm_neg, Real.norm_eq_abs,
        abs_of_pos (half_pos hr), max_self]
      exact half_lt_self hr
    have h1 : (0 : ℝ) + (δ / 2) • (u + r / 2) ≤ 0 + (δ / 2) • (u - r / 2) :=
      hmem (u + r / 2, u - r / 2) (hball hp_ball) (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩
    simp only [zero_add, smul_eq_mul] at h1
    have h2 : u + r / 2 ≤ u - r / 2 := le_of_mul_le_mul_left h1 (half_pos hδ)
    linarith
  · intro hv
    let W : Set (ℝ × ℝ) := {p | p.1 < p.2}
    have hW_open : IsOpen W := isOpen_lt continuous_fst continuous_snd
    refine ⟨W, hW_open.mem_nhds hv, 1, one_pos, fun p hp t ht ↦ ?_⟩
    simp only [SetValuedMap.mem_graph_iff, mem_Ici, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, zero_add, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (le_of_lt hp) ht.1.le

/-- Strict separation witness on `ℝ`: `interiorGraphicalDeriv Set.Ici 0 0 u` is a proper subset of
`graphicalDeriv Set.Ici 0 0 u` for every `u : ℝ`. -/
theorem interiorGraphicalDeriv_Ici_zero_ssubset_graphicalDeriv (u : ℝ) :
    interiorGraphicalDeriv Set.Ici (0 : ℝ) 0 u ⊂ graphicalDeriv Set.Ici (0 : ℝ) 0 u := by
  rw [interiorGraphicalDeriv_Ici_zero, graphicalDeriv_Ici_zero]
  exact ⟨Ioi_subset_Ici_self, fun h ↦ lt_irrefl u (h le_rfl)⟩

end Witnesses

end VariationalAnalysis
