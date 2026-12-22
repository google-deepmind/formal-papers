module

public import PaperLib.Geometry.AffineDifferentialGeometry.HyperbolicSphere.Basic

import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Cone Asymptotics, Radial Projectivization Homeomorphisms, and Legendre Duality

Positive ray and projective accumulation sets along `cocompact X`, cone-boundary asymptotics for
proper closed embeddings into sharp open convex cones, radial projectivization homeomorphisms onto
projectivized cones, pullback of compact fundamental sets for divisible convex cones, uniqueness of
asymptotic sharp cones, and the Legendre duality package for hyperbolic affine spheres.

## Main declarations

- `TauCeti.rayAccumulationSet`, `TauCeti.projectiveAccumulationSet`,
  `TauCeti.projectivizeCone_rayAccumulationSet`, `TauCeti.rayAccumulationSet_comp_cle`.
- `TauCeti.IsAsymptoticToCone`, `TauCeti.IsAsymptoticToCone.mem_cone`,
  `TauCeti.IsAsymptoticToCone.tendsto_norm_cocompact_atTop`,
  `TauCeti.rayAccumulationSet_subset_frontier_of_tendsto_infDist`,
  `TauCeti.IsAsymptoticToCone.comp_cle`, `TauCeti.IsAsymptoticToCone.smul_pos`.
- `TauCeti.exists_pos_smul_of_mk_eq_mk`, `TauCeti.isProperMap_asymptoticProj`,
  `TauCeti.asymptoticProjectiveHomeomorph`,
  `TauCeti.exists_compact_fundamentalSet_of_isDivisibleConvexCone`.
- `TauCeti.HasUniqueAsymptoticSharpCone`, `TauCeti.hasUniqueAsymptoticSharpCone_of_exists`,
  `TauCeti.HasLegendreDualInOpenDualCone`.

## References

* Pablo López-Rivera, *A uniform rate of convergence for the entropic potentials in the
  quadratic Euclidean setting*, arXiv:2502.00084 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bundle Filter Function Manifold Metric Set Topology
open scoped ContDiff LinearAlgebra.Projectivization Manifold

namespace TauCeti

/-! ### Ray accumulation, cone asymptotics, radial homeomorphisms, and Legendre duality -/

section AsymptoticsAndLegendreDuality

variable {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Positive ray accumulation set of `g : X → V` along `cocompact X`. -/
def rayAccumulationSet (g : X → V) : Set V :=
  {v : V | v ≠ 0 ∧ ∀ ⦃U : Set V⦄, U ∈ 𝓝 v → ∀ ⦃K : Set X⦄, IsCompact K →
    ∃ x : X, x ∉ K ∧ ∃ c : ℝ, 0 < c ∧ c • g x ∈ U}

/-- Definitional unfolding of `rayAccumulationSet g`. -/
lemma rayAccumulationSet_def (g : X → V) :
    rayAccumulationSet g =
      {v : V | v ≠ 0 ∧ ∀ ⦃U : Set V⦄, U ∈ 𝓝 v → ∀ ⦃K : Set X⦄, IsCompact K →
        ∃ x : X, x ∉ K ∧ ∃ c : ℝ, 0 < c ∧ c • g x ∈ U} := rfl

/-- Membership characterization for `rayAccumulationSet g`. -/
@[simp, grind =] lemma mem_rayAccumulationSet_iff {g : X → V} {v : V} :
    v ∈ rayAccumulationSet g ↔ v ≠ 0 ∧ ∀ ⦃U : Set V⦄, U ∈ 𝓝 v → ∀ ⦃K : Set X⦄, IsCompact K →
      ∃ x : X, x ∉ K ∧ ∃ c : ℝ, 0 < c ∧ c • g x ∈ U := Iff.rfl

/-- Projective accumulation set of `g : X → V` along `cocompact X`. -/
def projectiveAccumulationSet (g : X → V) : Set (ℙ ℝ V) :=
  {p : ℙ ℝ V | ∃ (v : V) (hv : v ≠ 0), Projectivization.mk ℝ v hv = p ∧
    ∀ ⦃U : Set V⦄, U ∈ 𝓝 v → ∀ ⦃K : Set X⦄, IsCompact K →
      ∃ x : X, x ∉ K ∧ ∃ c : ℝ, 0 < c ∧ c • g x ∈ U}

/-- Definitional unfolding of `projectiveAccumulationSet g`. -/
lemma projectiveAccumulationSet_def (g : X → V) :
    projectiveAccumulationSet g =
      {p : ℙ ℝ V | ∃ (v : V) (hv : v ≠ 0), Projectivization.mk ℝ v hv = p ∧
        ∀ ⦃U : Set V⦄, U ∈ 𝓝 v → ∀ ⦃K : Set X⦄, IsCompact K →
          ∃ x : X, x ∉ K ∧ ∃ c : ℝ, 0 < c ∧ c • g x ∈ U} := rfl

/-- Membership characterization for `projectiveAccumulationSet g`. -/
@[simp, grind =] lemma mem_projectiveAccumulationSet_iff {g : X → V} {p : ℙ ℝ V} :
    p ∈ projectiveAccumulationSet g ↔
      ∃ (v : V) (hv : v ≠ 0), Projectivization.mk ℝ v hv = p ∧
        ∀ ⦃U : Set V⦄, U ∈ 𝓝 v → ∀ ⦃K : Set X⦄, IsCompact K →
          ∃ x : X, x ∉ K ∧ ∃ c : ℝ, 0 < c ∧ c • g x ∈ U := Iff.rfl

/-- Projectivizing `rayAccumulationSet g` yields `projectiveAccumulationSet g`. -/
@[simp, grind =] lemma projectivizeCone_rayAccumulationSet (g : X → V) :
    projectivizeCone (rayAccumulationSet g) = projectiveAccumulationSet g :=
  Set.ext fun _ ↦ by
    simp only [mem_projectivizeCone_iff, mem_rayAccumulationSet_iff,
      mem_projectiveAccumulationSet_iff]
    exact ⟨fun ⟨v, hv, ⟨_, h⟩, hmk⟩ ↦ ⟨v, hv, hmk, h⟩, fun ⟨v, hv, hmk, h⟩ ↦ ⟨v, hv, ⟨hv, h⟩, hmk⟩⟩

/-- A continuous linear equivalence `e : V ≃L[ℝ] W` transports `rayAccumulationSet g` to
`e '' rayAccumulationSet g`. -/
lemma rayAccumulationSet_comp_cle {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : V ≃L[ℝ] W) (g : X → V) : rayAccumulationSet (e ∘ g) = e '' rayAccumulationSet g := by
  ext w; refine ⟨fun ⟨hw0, hacc⟩ ↦ ⟨e.symm w, ⟨fun h0 ↦ hw0 (by simpa using congrArg e h0),
    fun U hU K hK ↦ ?_⟩, e.apply_symm_apply w⟩, fun ⟨v, ⟨hv0, hacc⟩, hvw⟩ ↦ hvw ▸
      ⟨fun h0 ↦ hv0 (e.injective (by simpa using h0)), fun U hU K hK ↦ by
        obtain ⟨x, hxK, c, hc, hm⟩ := hacc (e.continuous.continuousAt.preimage_mem_nhds hU) hK
        exact ⟨x, hxK, c, hc, by simpa [map_smul] using hm⟩⟩⟩
  obtain ⟨x, hxK, c, hc, u, huU, heu⟩ := hacc
    (e.apply_symm_apply w ▸ e.toHomeomorph.isOpenMap.image_mem_nhds hU) hK
  exact ⟨x, hxK, c, hc, (e.injective (by rw [map_smul]; exact heu.symm) : c • g x = u).symm ▸ huU⟩

/-- A map `f : X → V` is *asymptotic to a cone* `C ⊆ V`. -/
@[mk_iff]
structure IsAsymptoticToCone (C : Set V) (f : X → V) : Prop where
  /-- The image of `f` lies inside the cone `C`. -/
  range_subset : Set.range f ⊆ C
  /-- `f` is a topological closed embedding into `V`. -/
  isClosedEmbedding : Topology.IsClosedEmbedding f
  /-- `f` is a proper map from `X` into `V`. -/
  isProperMap : IsProperMap f
  /-- Distance from `f x` to `frontier C` vanishes along `cocompact X`. -/
  tendsto_infDist : Tendsto (fun x : X ↦ Metric.infDist (f x) (frontier C)) (cocompact X) (𝓝 0)
  /-- Positive ray accumulation set of `f` coincides with `frontier C \ {0}`. -/
  rayAccumulationSet_eq : rayAccumulationSet f = {v : V | v ≠ 0 ∧ v ∈ frontier C}

/-- Every value `f x` of a map asymptotic to `C` lies in `C`. -/
lemma IsAsymptoticToCone.mem_cone {C : Set V} {f : X → V} (hf : IsAsymptoticToCone C f) (x : X) :
    f x ∈ C := hf.range_subset (mem_range_self x)

omit [NormedSpace ℝ V] in
private lemma tendsto_norm_cocompact_atTop_of_isProperMap [ProperSpace V] {f : X → V}
    (hprop : IsProperMap f) : Tendsto (fun x : X ↦ ‖f x‖) (cocompact X) atTop :=
  Filter.tendsto_atTop.mpr fun b ↦ Filter.mem_of_superset
    (hprop.isCompact_preimage (isCompact_closedBall (0 : V) b)).compl_mem_cocompact fun _ hx ↦ by
      simp only [mem_compl_iff, mem_preimage, mem_closedBall_zero_iff, not_le] at hx; exact hx.le

/-- The norm `‖f x‖` tends to `+∞` along `cocompact X` when `f` is asymptotic to `C` and `V` is
proper. -/
lemma IsAsymptoticToCone.tendsto_norm_cocompact_atTop [ProperSpace V] {C : Set V} {f : X → V}
    (hf : IsAsymptoticToCone C f) : Tendsto (fun x : X ↦ ‖f x‖) (cocompact X) atTop :=
  tendsto_norm_cocompact_atTop_of_isProperMap hf.isProperMap

/-- Any proper map whose distance to `frontier C` vanishes along `cocompact X` has positive ray
accumulation set contained in `frontier C \ {0}`. -/
theorem rayAccumulationSet_subset_frontier_of_tendsto_infDist [ProperSpace V] {C : Set V}
    (hC : IsSharpConvexCone C) {f : X → V} (hprop : IsProperMap f)
    (hdist : Tendsto (fun x : X ↦ Metric.infDist (f x) (frontier C)) (cocompact X) (𝓝 0)) :
    rayAccumulationSet f ⊆ {v : V | v ≠ 0 ∧ v ∈ frontier C} := fun v ⟨hv0, hacc⟩ ↦ by
  refine ⟨hv0, (isClosed_frontier.mem_iff_infDist_zero ⟨0, hC.zero_mem_frontier⟩).mpr <|
    le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg⟩
  rw [zero_add]
  rcases Filter.mem_cocompact.mp (((tendsto_norm_cocompact_atTop_of_isProperMap hprop).eventually
    (eventually_ge_atTop (2 * ‖v‖))).and (hdist.eventually (gt_mem_nhds (half_pos hε))))
    with ⟨K, hK, hK_sub⟩
  obtain ⟨x, hxK, c, hc_pos, hcf_ball⟩ :=
    hacc (ball_mem_nhds v (lt_min (norm_pos_iff.mpr hv0) (half_pos hε))) hK
  obtain ⟨hfx_norm, hfx_dist⟩ := hK_sub hxK; rw [mem_ball, lt_min_iff] at hcf_ball
  have hc_le : c ≤ 1 := by
    have h1 := norm_le_insert' (c • f x) v; rw [← dist_eq_norm, norm_smul,
      Real.norm_of_nonneg hc_pos.le] at h1; nlinarith [hcf_ball.1, norm_nonneg v]
  obtain ⟨w, hw_fr, hw_dist⟩ := (Metric.infDist_lt_iff ⟨0, hC.zero_mem_frontier⟩).mp hfx_dist
  refine (Metric.infDist_le_dist_of_mem (hC.frontier_smul_mem hw_fr hc_pos)).trans (le_of_lt ?_)
  calc dist v (c • w) ≤ dist (c • f x) v + c * dist (f x) w := by
        simpa [dist_comm v, dist_smul₀, Real.norm_of_nonneg hc_pos.le] using
          dist_triangle v (c • f x) (c • w)
    _ < ε / 2 + 1 * (ε / 2) := add_lt_add hcf_ball.2 ((mul_le_mul_of_nonneg_right hc_le
        dist_nonneg).trans_lt (mul_lt_mul_of_pos_left hw_dist zero_lt_one))
    _ = ε := by ring

/-- Continuous linear equivalences transport cone asymptotics. -/
theorem IsAsymptoticToCone.comp_cle {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {C : Set V} (hC : IsSharpConvexCone C) {f : X → V} (hf : IsAsymptoticToCone C f)
    (e : V ≃L[ℝ] W) : IsAsymptoticToCone (e '' C) (e ∘ f) := by
  have hfr_eq : frontier (e '' C) = e '' frontier C := (e.toHomeomorph.image_frontier C).symm
  refine ⟨by rw [range_comp]; exact image_mono hf.range_subset,
    e.toHomeomorph.isClosedEmbedding.comp hf.isClosedEmbedding,
    e.toHomeomorph.isProperMap.comp hf.isProperMap, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, ?_⟩
  · let L : ℝ := ‖(e : V →L[ℝ] W)‖ + 1; have hL : 0 < L := by positivity
    filter_upwards [hf.tendsto_infDist.eventually (gt_mem_nhds (div_pos hε hL))] with x hx
    rw [Real.dist_0_eq_abs, abs_of_nonneg Metric.infDist_nonneg]
    obtain ⟨u, hu_fr, hu_dist⟩ := (Metric.infDist_lt_iff ⟨0, hC.zero_mem_frontier⟩).mp hx
    calc Metric.infDist (e (f x)) (frontier (e '' C))
        ≤ dist (e (f x)) (e u) := Metric.infDist_le_dist_of_mem (hfr_eq ▸ ⟨u, hu_fr, rfl⟩)
      _ ≤ ‖(e : V →L[ℝ] W)‖ * dist (f x) u := by
        simpa [dist_eq_norm, ← map_sub] using (e : V →L[ℝ] W).le_opNorm (f x - u)
      _ ≤ L * dist (f x) u := by nlinarith [dist_nonneg (x := f x) (y := u)]
      _ < ε := by simpa [mul_div_cancel₀ ε hL.ne'] using mul_lt_mul_of_pos_left hu_dist hL
  · rw [rayAccumulationSet_comp_cle, hf.rayAccumulationSet_eq, hfr_eq]; ext w
    exact ⟨fun ⟨v, ⟨hv0, hfr⟩, hvw⟩ ↦ ⟨hvw ▸ fun h0 ↦ hv0 (e.injective (by simpa using h0)),
        v, hfr, hvw⟩, fun ⟨hw0, v, hfr, hvw⟩ ↦ ⟨v, ⟨fun h0 ↦ hw0 (by simp [← hvw, h0]), hfr⟩, hvw⟩⟩

/-- Positive scalar multiplication preserves asymptoticity to a sharp open convex cone. -/
theorem IsAsymptoticToCone.smul_pos {C : Set V} (hC : IsSharpConvexCone C) {f : X → V}
    (hf : IsAsymptoticToCone C f) {c : ℝ} (hc : 0 < c) :
    IsAsymptoticToCone C (fun x ↦ c • f x) := by
  let e : V ≃L[ℝ] V := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')
  have h1 := hf.comp_cle hC e
  rwa [show e '' C = C by ext v; exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ hC.smul_mem hw hc,
    fun hv ↦ ⟨c⁻¹ • v, hC.smul_mem hv (inv_pos.mpr hc), smul_inv_smul₀ hc.ne' v⟩⟩] at h1

/-- Two vectors `u ∈ C` and `v ∈ closure C` with the same projective class over a sharp open
convex cone `C` differ by a strictly positive scalar multiple. -/
lemma exists_pos_smul_of_mk_eq_mk {C : Set V} (hC : IsSharpConvexCone C) {u v : V}
    {hu0 : u ≠ 0} {hv0 : v ≠ 0} (hu : u ∈ C) (hv_cl : v ∈ closure C)
    (hmk : Projectivization.mk ℝ u hu0 = Projectivization.mk ℝ v hv0) :
    ∃ a : ℝ, 0 < a ∧ u = a • v := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ u v hu0 hv0).mp hmk
  have ha0 : a ≠ 0 := fun h0 ↦ hu0 (by rw [← ha, h0, zero_smul])
  exact ⟨a, (lt_or_gt_of_ne ha0).resolve_left fun ha_neg ↦ hC.closure_lineFree hv0 hv_cl
    (subset_closure ((show -v = (-a)⁻¹ • u by
      rw [← ha, inv_neg, neg_smul, smul_smul, inv_mul_cancel₀ ha0, one_smul]) ▸
      hC.smul_mem hu (inv_pos.mpr (neg_pos.mpr ha_neg)))), ha.symm⟩

/-- Radial projectivization `x ↦ [f x]` is a proper map into `projectivizeCone C`. -/
theorem isProperMap_asymptoticProj [FiniteDimensional ℝ V] {C : Set V} (hC : IsSharpConvexCone C)
    {f : X → V} (hf : IsAsymptoticToCone C f) :
    IsProperMap (fun x : X ↦ (⟨Projectivization.mk ℝ (f x) (hC.ne_zero (hf.mem_cone x)),
      mk_mem_projectivizeCone_of_mem (hC.ne_zero (hf.mem_cone x)) (hf.mem_cone x)⟩ :
        projectivizeCone C)) := by
  let πf : X → projectivizeCone C := fun x ↦
    ⟨Projectivization.mk ℝ (f x) (hC.ne_zero (hf.mem_cone x)),
      mk_mem_projectivizeCone_of_mem (hC.ne_zero (hf.mem_cone x)) (hf.mem_cone x)⟩
  have hπ_cont : Continuous πf :=
    (show (fun x ↦ Projectivization.mk ℝ (f x) (hC.ne_zero (hf.mem_cone x))) =
        Projectivization.mk' ℝ ∘ fun x ↦ ⟨f x, hC.ne_zero (hf.mem_cone x)⟩ by
      ext x; simp [Projectivization.mk'_eq_mk] ▸ (Projectivization.continuous_mk' (K := ℝ)).comp
      (hf.isClosedEmbedding.continuous.subtype_mk _)).subtype_mk _
  rw [isProperMap_iff_isCompact_preimage]; refine ⟨hπ_cont, fun K hK ↦ ?_⟩
  let S : Set X := πf ⁻¹' K; have hS_closed : IsClosed S := hK.isClosed.preimage hπ_cont
  by_contra hnot_comp
  have hneBot : (cocompact X ⊓ 𝓟 S).NeBot := Filter.inf_principal_neBot_iff.mpr fun A hA ↦ by
    rcases Filter.mem_cocompact.mp hA with ⟨C_X, hC_X, hC_sub⟩
    exact (by_contra fun he ↦ hnot_comp (hC_X.of_isClosed_subset hS_closed fun x hxS ↦
      by_contra fun hxC ↦ Set.notMem_empty x ((not_nonempty_iff_eq_empty.mp he) ▸ ⟨hxC, hxS⟩)) :
      (C_Xᶜ ∩ S).Nonempty).mono (inter_subset_inter_left S hC_sub)
  let K_nz : Set {v : V // v ≠ 0} :=
    {u | u.val ∈ closure C ∧
        u.val ∈ sphere (0 : V) 1} ∩ (Projectivization.mk' ℝ) ⁻¹' (Subtype.val '' K)
  have hK_vec_comp : IsCompact (Subtype.val '' K_nz) :=
    ((Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (by
      rw [Set.image_preimage_eq_iff.mpr fun v hv ↦ ⟨⟨v, fun h0 ↦ by simp [h0] at hv⟩, rfl⟩]
      exact isCompact_sphere 0 1)).of_isClosed_subset
      (((isClosed_closure.preimage continuous_subtypeVal).inter
        (isClosed_sphere.preimage continuous_subtypeVal)).inter ((hK.image
        continuous_subtypeVal).isClosed.preimage (Projectivization.continuous_mk' (K := ℝ))))
      fun _ hu ↦ hu.1.2).image continuous_subtypeVal
  let g : X → V := fun x ↦ ‖f x‖⁻¹ • f x
  have hg_maps : ∀ x ∈ S, g x ∈ Subtype.val '' K_nz := fun x hxS ↦ by
    have hfx_ne := hC.ne_zero (hf.mem_cone x); have hn : 0 < ‖f x‖ := norm_pos_iff.mpr hfx_ne
    exact ⟨⟨g x, smul_ne_zero (inv_ne_zero hn.ne') hfx_ne⟩,
      ⟨⟨hC.closure_smul_mem (subset_closure (hf.mem_cone x)) (inv_nonneg.mpr hn.le),
        by simp [g, norm_smul, inv_mul_cancel₀ hn.ne']⟩, πf x, hxS, by
        rw [Projectivization.mk'_eq_mk, Projectivization.mk_eq_mk_iff']
        exact ⟨‖f x‖, by simp [g, smul_smul, hn.ne']⟩⟩, rfl⟩
  have _ : (Filter.map g (cocompact X ⊓ 𝓟 S)).NeBot := Filter.map_neBot (hf := hneBot)
  obtain ⟨_, ⟨⟨u, hu_ne⟩, ⟨⟨hu_cl, _⟩, q, _, hq_eq⟩, rfl⟩, hcl⟩ :=
    hK_vec_comp.exists_clusterPt (f := Filter.map g (cocompact X ⊓ 𝓟 S))
      (Filter.le_principal_iff.mpr
        (Filter.mem_map.mpr (Filter.mem_inf_of_right (Filter.mem_principal.mpr hg_maps))))
  obtain ⟨w, _, hwC, hmk⟩ := mem_projectivizeCone_iff.mp q.property
  obtain ⟨a, ha_pos, ha⟩ := exists_pos_smul_of_mk_eq_mk hC hwC hu_cl
    (by rw [hmk, hq_eq, Projectivization.mk'_eq_mk])
  have hu_C : u ∈ C := (by rw [ha, smul_smul, inv_mul_cancel₀ ha_pos.ne', one_smul] : u = a⁻¹ • w) ▸
    hC.smul_mem hwC (inv_pos.mpr ha_pos)
  have hu_ray : u ∈ rayAccumulationSet f := ⟨hu_ne, fun U hU C_X hC_X ↦ by
    obtain ⟨_, hxU, x, ⟨hxC, _⟩, rfl⟩ := hcl.nonempty_of_mem (Filter.inter_mem_inf hU
      (Filter.image_mem_map (Filter.inter_mem_inf hC_X.compl_mem_cocompact (mem_principal_self S))))
    exact ⟨x, hxC, ‖f x‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr (hC.ne_zero (hf.mem_cone x))), hxU⟩⟩
  rw [hf.rayAccumulationSet_eq] at hu_ray; exact hu_ray.2.2 (by rwa [hC.isOpen.interior_eq])

/-- Radial projectivization homeomorphism `X ≃ₜ projectivizeCone C`. -/
noncomputable def asymptoticProjectiveHomeomorph [FiniteDimensional ℝ V] {C : Set V}
    (hC : IsSharpConvexCone C) {f : X → V} (hf : IsAsymptoticToCone C f)
    (hray : ∀ v ∈ C, ∃! x : X, ∃ t : ℝ, 0 < t ∧ f x = t • v) : X ≃ₜ projectivizeCone C := by
  let πf : X → projectivizeCone C := fun x ↦
    ⟨Projectivization.mk ℝ (f x) (hC.ne_zero (hf.mem_cone x)),
      mk_mem_projectivizeCone_of_mem (hC.ne_zero (hf.mem_cone x)) (hf.mem_cone x)⟩
  have hbij : Bijective πf := ⟨fun x₁ x₂ h ↦ by
      obtain ⟨a, ha_pos, ha⟩ := exists_pos_smul_of_mk_eq_mk hC (hf.mem_cone x₁)
        (subset_closure (hf.mem_cone x₂)) (congrArg Subtype.val h)
      exact (hray (f x₂) (hf.mem_cone x₂)).unique
        ⟨a, ha_pos, ha⟩ ⟨1, zero_lt_one, (one_smul ℝ _).symm⟩,
    fun q ↦ by
      obtain ⟨v, _, hvC, hmk⟩ := mem_projectivizeCone_iff.mp q.property
      obtain ⟨x, ⟨t, _, hfx⟩, -⟩ := hray v hvC
      exact ⟨x, Subtype.ext (by dsimp only [πf]; rw [← hmk, Projectivization.mk_eq_mk_iff']
                                exact ⟨t, hfx.symm⟩)⟩⟩
  have hprop := isProperMap_asymptoticProj hC hf
  exact (Equiv.ofBijective πf hbij).toHomeomorphOfContinuousClosed
    (by rw [Equiv.coe_ofBijective]; exact hprop.continuous)
    (by rw [Equiv.coe_ofBijective]; exact hprop.isClosedMap)

/-- Definitional evaluation formula for `asymptoticProjectiveHomeomorph`. -/
lemma asymptoticProjectiveHomeomorph_def [FiniteDimensional ℝ V] {C : Set V}
    (hC : IsSharpConvexCone C) {f : X → V} (hf : IsAsymptoticToCone C f)
    (hray : ∀ v ∈ C, ∃! x : X, ∃ t : ℝ, 0 < t ∧ f x = t • v) (x : X) :
    asymptoticProjectiveHomeomorph hC hf hray x =
      ⟨Projectivization.mk ℝ (f x) (hC.ne_zero (hf.mem_cone x)),
        mk_mem_projectivizeCone_of_mem (hC.ne_zero (hf.mem_cone x)) (hf.mem_cone x)⟩ := rfl

/-- Projective-space coercion formula for `asymptoticProjectiveHomeomorph hC hf hray x`. -/
@[simp, grind =] lemma coe_asymptoticProjectiveHomeomorph_apply [FiniteDimensional ℝ V]
    {C : Set V} (hC : IsSharpConvexCone C) {f : X → V} (hf : IsAsymptoticToCone C f)
    (hray : ∀ v ∈ C, ∃! x : X, ∃ t : ℝ, 0 < t ∧ f x = t • v) (x : X) :
    (asymptoticProjectiveHomeomorph hC hf hray x : ℙ ℝ V) =
      Projectivization.mk ℝ (f x) (hC.ne_zero (hf.mem_cone x)) := rfl

/-- Pulling back a compact fundamental set of a divisible convex cone `(C, Γ)` along an asymptotic
unique-ray map `f : X → V` yields a compact fundamental set `K_X ⊆ X` up to positive scaling. -/
theorem exists_compact_fundamentalSet_of_isDivisibleConvexCone [FiniteDimensional ℝ V]
    {C : Set V} {Γ : Subgroup (LinearMap.GeneralLinearGroup ℝ V)} (hCΓ : IsDivisibleConvexCone C Γ)
    {f : X → V} (hf : IsAsymptoticToCone C f)
    (hray : ∀ v ∈ C, ∃! x : X, ∃ t : ℝ, 0 < t ∧ f x = t • v) :
    ∃ K_X : Set X, IsCompact K_X ∧
      ∀ x : X, ∃ γ ∈ Γ, ∃ q ∈ K_X, ∃ t : ℝ, 0 < t ∧ f x = t • (γ • f q) := by
  have hC := hCΓ.1.1; obtain ⟨K₀, hK₀_sub, hK₀_comp, hK₀_cov⟩ := hCΓ.2
  let φ := asymptoticProjectiveHomeomorph hC hf hray
  have hK' : IsCompact (Subtype.val ⁻¹' K₀ : Set (projectivizeCone C)) := by
    rwa [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.mpr hK₀_sub]
  refine ⟨φ.symm '' (Subtype.val ⁻¹' K₀), hK'.image φ.symm.continuous, fun x ↦ ?_⟩
  obtain ⟨γ, z, hzK₀, hcov⟩ := hK₀_cov (φ x).val (φ x).property
  let q : X := φ.symm ⟨z, hK₀_sub hzK₀⟩
  have hq_val : (φ q : ℙ ℝ V) = z := congrArg Subtype.val (φ.apply_symm_apply ⟨z, hK₀_sub hzK₀⟩)
  change γ.val • z = (φ x : ℙ ℝ V) at hcov
  rw [← hq_val] at hcov
  dsimp only [φ] at hcov
  rw [coe_asymptoticProjectiveHomeomorph_apply, coe_asymptoticProjectiveHomeomorph_apply,
    Projectivization.smul_mk] at hcov
  obtain ⟨t, ht_pos, hfx⟩ := exists_pos_smul_of_mk_eq_mk hC (hf.mem_cone x)
    (subset_closure (hCΓ.1.2.1 γ.val γ.property (f q) (hf.mem_cone q))) hcov.symm
  exact ⟨γ.val, γ.property, q, ⟨⟨z, hK₀_sub hzK₀⟩, hzK₀, rfl⟩, t, ht_pos, hfx⟩

/-- Unique asymptotic sharp cone predicate. -/
def HasUniqueAsymptoticSharpCone (f : X → V) : Prop :=
  ∃! C : Set V, IsSharpConvexCone C ∧ IsAsymptoticToCone C f ∧
    ∀ v ∈ C, ∃! x : X, ∃ t : ℝ, 0 < t ∧ f x = t • v

/-- Unfolded characterization of `HasUniqueAsymptoticSharpCone f`. -/
@[simp, grind =] lemma hasUniqueAsymptoticSharpCone_iff (f : X → V) :
    HasUniqueAsymptoticSharpCone f ↔
      ∃! C : Set V, IsSharpConvexCone C ∧ IsAsymptoticToCone C f ∧
        ∀ v ∈ C, ∃! x : X, ∃ t : ℝ, 0 < t ∧ f x = t • v := Iff.rfl

/-- Any map asymptotic to a sharp open convex cone `C` that meets every ray of `C` uniquely has
`C` as its unique asymptotic sharp cone. -/
theorem hasUniqueAsymptoticSharpCone_of_exists {C : Set V} {f : X → V} (hC : IsSharpConvexCone C)
    (hf : IsAsymptoticToCone C f) (hray : ∀ v ∈ C, ∃! x : X, ∃ t : ℝ, 0 < t ∧ f x = t • v) :
    HasUniqueAsymptoticSharpCone f :=
  ⟨C, ⟨hC, hf, hray⟩, fun _ ⟨hC', hf', hray'⟩ ↦ Set.ext fun v ↦
    ⟨fun hv' ↦ by obtain ⟨x, ⟨t, ht, hfx⟩, -⟩ := hray' v hv'
                  exact (by rw [hfx, inv_smul_smul₀ ht.ne'] : v = t⁻¹ • f x) ▸
                    hC.smul_mem (hf.mem_cone x) (inv_pos.mpr ht),
     fun hv ↦ by obtain ⟨x, ⟨t, ht, hfx⟩, -⟩ := hray v hv
                 exact (by rw [hfx, inv_smul_smul₀ ht.ne'] : v = t⁻¹ • f x) ▸
                   hC'.smul_mem (hf'.mem_cone x) (inv_pos.mpr ht)⟩⟩

/-- Legendre duality conclusion for a hyperbolic affine sphere `(f, ν, lam)` on `(M, g)` in
`(V, vol)` asymptotic to a sharp open convex cone `C ⊆ V`. -/
@[mk_iff]
structure HasLegendreDualInOpenDualCone {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] [FiniteDimensional ℝ V]
    (vol : AlternatingMap ℝ V ℝ (Fin (n + 1))) (C : Set V)
    (f : M → V) (ν : M → StrongDual ℝ V) (lam : ℝ) : Prop where
  /-- The raw conormal immersion `ν` with double-dual conormal `ι ∘ f` is a hyperbolic affine
  sphere of parameter `lam`. -/
  rawDual_sphere :
    IsHyperbolicAffineSphere n ν (fun p ↦ NormedSpace.inclusionInDoubleDual ℝ V (f p)) lam
  /-- The raw Legendre dual `ν` is Blaschke-normalized with respect to
  `lam⁻¹ • dualVolumeForm vol`. -/
  rawDual_blaschke : IsBlaschkeNormalized (lam⁻¹ • dualVolumeForm vol) ν lam
  /-- The volume-normalized dual immersion `lam ^ (-(n + 1)⁻¹) • ν` is a hyperbolic affine
  sphere. -/
  normalizedDual_sphere :
    IsHyperbolicAffineSphere n (fun p ↦ lam ^ (-(((n : ℝ) + 1)⁻¹)) • ν p)
      (fun p ↦ lam ^ (((n : ℝ) + 1)⁻¹) • NormedSpace.inclusionInDoubleDual ℝ V (f p)) lam
  /-- The volume-normalized Legendre dual is Blaschke-normalized with respect to
  `dualVolumeForm vol`. -/
  normalizedDual_blaschke :
    IsBlaschkeNormalized (dualVolumeForm vol) (fun p ↦ lam ^ (-(((n : ℝ) + 1)⁻¹)) • ν p) lam
  /-- The conormal immersion `ν` is asymptotic to `openDualCone C`. -/
  dual_asymptotic : IsAsymptoticToCone (openDualCone C) ν
  /-- The conormal immersion `ν` meets every open ray in `openDualCone C` uniquely. -/
  dual_unique_ray : ∀ φ ∈ openDualCone C, ∃! p : M, ∃ t : ℝ, 0 < t ∧ ν p = t • φ
  /-- Every positive supporting pair `(v, φ)` of `C` is jointly ray-accumulated by `(f, ν)` along
  `cocompact M`. -/
  joint_supporting_acc :
    ∀ ⦃v : V⦄ ⦃φ : StrongDual ℝ V⦄, IsPosSupportingFunctionalAt C v φ →
      ∀ ⦃U : Set V⦄, U ∈ 𝓝 v → ∀ ⦃W : Set (StrongDual ℝ V)⦄, W ∈ 𝓝 φ →
        ∀ ⦃K : Set M⦄, IsCompact K →
          ∃ p : M, p ∉ K ∧ ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ c • f p ∈ U ∧ d • ν p ∈ W

end AsymptoticsAndLegendreDuality

end TauCeti
