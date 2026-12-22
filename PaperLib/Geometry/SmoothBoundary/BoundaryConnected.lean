module

public import PaperLib.Geometry.SmoothBoundary.Comparison

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Interior and Boundary Connectedness of Compact Smooth-Boundary Domains

This module establishes the topological connectedness relations between a compact smooth-boundary
domain `Ω ⊆ ℝⁿ`, its open interior `interior Ω`, its exterior complement `Ωᶜ`, and its smooth
boundary `frontier Ω` in `TauCeti.PDE`:

1. **Interior and closure connectedness (`IsCompactSmoothDomain.isPreconnected_interior_iff`,
   `IsCompactSmoothDomain.isConnected_interior_iff`)**: for any compact smooth-boundary domain
   `Ω ⊆ ℝⁿ`, `interior Ω` is preconnected (respectively connected) if and only if `Ω` is
   preconnected (respectively connected), proved by gluing local open epigraph neighborhoods in
   smooth boundary graph charts.
2. **Boundary connectedness
   (`IsCompactSmoothDomain.isConnected_frontier_of_isConnected_of_isConnected_compl`,
   `IsCompactSmoothDomain.isConnected_frontier_of_isConnected_of_isMeanConvex`,
   `IsCompactSmoothDomain.isConnected_frontier_of_isConnected_of_isStrictlyMeanConvex`)**: if `Ω`
   and `Ωᶜ` are connected, then `frontier Ω` is connected, proved under standard Lean axioms by
   constructing a
   globally smooth closed `1`-form from a smooth bump separator of any putative boundary clopen
   splitting and integrating it via the radial Poincaré primitive. Combining this with exterior
   connectedness (`isConnected_compl_of_isMeanConvex`) shows that every connected mean-convex
   compact smooth-boundary domain in `ℝⁿ` (`n ≥ 2`) has connected boundary.
3. **Disjoint-union mean convexity and sharpness counterexamples
   (`IsCompactSmoothDomain.isMeanConvex_union_of_disjoint`,
   `IsCompactSmoothDomain.isStrictlyMeanConvex_union_of_disjoint`,
   `not_isConnected_frontier_closedBall_one`, `not_isConnected_frontier_union_closedBalls`)**:
   neither the dimension bound `n ≥ 2` nor connectedness of `Ω` can be omitted: in `ℝ¹`, the
   connected interval `closedBall 0 1` has disconnected two-point boundary, while in `ℝⁿ` (`n ≥ 2`),
   the union of two strictly separated closed balls is strictly mean-convex with connected exterior
   complement yet has disconnected domain and disconnected boundary.

## Main declarations

* `TauCeti.PDE.IsCompactSmoothDomain.isPreconnected_interior_iff`
* `TauCeti.PDE.IsCompactSmoothDomain.isConnected_interior_iff`
* `TauCeti.PDE.IsCompactSmoothDomain.isConnected_frontier_of_isConnected_of_isConnected_compl`
* `TauCeti.PDE.IsCompactSmoothDomain.isConnected_frontier_of_isConnected_of_isMeanConvex`
* `TauCeti.PDE.IsCompactSmoothDomain.isConnected_frontier_of_isConnected_of_isStrictlyMeanConvex`
* `TauCeti.PDE.IsCompactSmoothDomain.isMeanConvex_union_of_disjoint`
* `TauCeti.PDE.IsCompactSmoothDomain.isStrictlyMeanConvex_union_of_disjoint`
* `TauCeti.PDE.not_isConnected_frontier_closedBall_one`
* `TauCeti.PDE.not_isConnected_frontier_union_closedBalls`

## References

* Otis Chodosh, Ian Ruohoniemi, *On minimizers in the liquid drop model*, arXiv:2401.04822
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Interval

namespace TauCeti.PDE

/-! ### Part (a): Interior and Closure Connectedness -/

section InteriorConnectedness

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- Topological gluing lemma: if `Ω` is preconnected, equals `closure (interior Ω)`, and every
point of `Ω` admits an open neighborhood `W` whose intersection with `interior Ω` is preconnected,
then `interior Ω` is preconnected. -/
private theorem isPreconnected_interior_of_forall_exists_isOpen {X : Type*} [TopologicalSpace X]
    {Ω : Set X} (hpre : IsPreconnected Ω) (hcl : closure (interior Ω) = Ω)
    (hloc : ∀ x ∈ Ω, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ IsPreconnected (W ∩ interior Ω)) :
    IsPreconnected (interior Ω) := by
  intro U₁ U₂ hU₁ hU₂ hcov hne₁ hne₂
  by_contra hdisj
  let V₁ : Set X := ⋃₀ {W : Set X | IsOpen W ∧ W ∩ interior Ω ⊆ U₁}
  let V₂ : Set X := ⋃₀ {W : Set X | IsOpen W ∧ W ∩ interior Ω ⊆ U₂}
  have hV₁ : IsOpen V₁ := isOpen_sUnion fun _ hW ↦ hW.1
  have hV₂ : IsOpen V₂ := isOpen_sUnion fun _ hW ↦ hW.1
  have hΩ_cov : Ω ⊆ V₁ ∪ V₂ := fun x hx ↦ by
    obtain ⟨W, hW_open, hxW, hW_pre⟩ := hloc x hx
    by_cases h₁ : ((W ∩ interior Ω) ∩ U₁).Nonempty
    · by_cases h₂ : ((W ∩ interior Ω) ∩ U₂).Nonempty
      · obtain ⟨w, ⟨_, hw_int⟩, hw₁, hw₂⟩ :=
          hW_pre U₁ U₂ hU₁ hU₂ (inter_subset_right.trans hcov) h₁ h₂
        exact False.elim (hdisj ⟨w, hw_int, hw₁, hw₂⟩)
      · exact Or.inl ⟨W, ⟨hW_open, fun y hy ↦ (hcov hy.2).resolve_right fun hy₂ ↦ h₂ ⟨y, hy, hy₂⟩⟩,
          hxW⟩
    · exact Or.inr ⟨W, ⟨hW_open, fun y hy ↦ (hcov hy.2).resolve_left fun hy₁ ↦ h₁ ⟨y, hy, hy₁⟩⟩,
        hxW⟩
  obtain ⟨y₁, hy₁_int, hy₁_U⟩ := hne₁
  obtain ⟨y₂, hy₂_int, hy₂_U⟩ := hne₂
  have hΩ_ne₁ : (Ω ∩ V₁).Nonempty :=
    ⟨y₁, interior_subset hy₁_int, U₁, ⟨hU₁, inter_subset_left⟩, hy₁_U⟩
  have hΩ_ne₂ : (Ω ∩ V₂).Nonempty :=
    ⟨y₂, interior_subset hy₂_int, U₂, ⟨hU₂, inter_subset_left⟩, hy₂_U⟩
  obtain ⟨z, hzΩ, ⟨W₁, ⟨hW₁_open, hW₁_sub⟩, hzW₁⟩, ⟨W₂, ⟨hW₂_open, hW₂_sub⟩, hzW₂⟩⟩ :=
    hpre V₁ V₂ hV₁ hV₂ hΩ_cov hΩ_ne₁ hΩ_ne₂
  rw [← hcl] at hzΩ
  obtain ⟨w, ⟨hwW₁, hwW₂⟩, hw_int⟩ :=
    mem_closure_iff.mp hzΩ (W₁ ∩ W₂) (hW₁_open.inter hW₂_open) ⟨hzW₁, hzW₂⟩
  exact hdisj ⟨w, hw_int, hW₁_sub ⟨hwW₁, hw_int⟩, hW₂_sub ⟨hwW₂, hw_int⟩⟩

/-- At every point `z ∈ Ω` of a compact smooth-boundary domain in `ℝⁿ` (`n ≥ 2`), there exists an
open neighborhood `W` of `z` such that `W ∩ interior Ω` is preconnected (via an open ball inside
`interior Ω` or a smooth boundary epigraph cylinder on `frontier Ω`). -/
private theorem exists_isOpen_inter_interior_isPreconnected (hn : 2 ≤ n)
    (hΩ : IsCompactSmoothDomain Ω) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ Ω) :
    ∃ W : Set (EuclideanSpace ℝ (Fin n)), IsOpen W ∧ z ∈ W ∧ IsPreconnected (W ∩ interior Ω) := by
  by_cases hz_int : z ∈ interior Ω
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz_int
    refine ⟨ball z r, isOpen_ball, mem_ball_self hr, ?_⟩
    rw [inter_eq_self_of_subset_left hball]
    exact (convex_ball z r).isPreconnected
  · have hz_fr : z ∈ frontier (interior Ω) := by
      rw [hΩ.frontier_interior, hΩ.frontier_eq_diff]
      exact ⟨hz, hz_int⟩
    obtain ⟨V, φ, hV, hzV, hφ, hφ0, hgrad, hchart⟩ :=
      (isSmoothBoundedDomain_iff.mp hΩ.isSmoothBoundedDomain_interior).2.2 z hz_fr
    obtain ⟨e, g, a, b, hez, -, ha, hb, -, -, -, -, -, hg_lt, hmem_int, -, -⟩ :=
      exists_smoothGraphChart_of_definingFunction hn isOpen_interior hV hzV hφ hφ0 hgrad hchart
    let W : Set (EuclideanSpace ℝ (Fin n)) := e.symm '' normalCylinder a b
    have hW_open : IsOpen W := e.symm.toHomeomorph.isOpenMap _ (isOpen_normalCylinder a b)
    have hzW : z ∈ W := ⟨0, zero_mem_normalCylinder ha hb, by rw [← hez, e.symm_apply_apply]⟩
    let Epi := {w ∈ normalCylinder a b | g (WithLp.ofLp w).2 < (WithLp.ofLp w).1}
    have hW_int : W ∩ interior Ω = e.symm '' Epi := by
      ext x
      simp only [W, Epi, mem_inter_iff, mem_image, mem_ofPred]
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hx_in⟩
        exact ⟨w, ⟨hw, (hmem_int w hw).mp hx_in⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hlt⟩, rfl⟩
        exact ⟨⟨w, hw, rfl⟩, (hmem_int w hw).mpr hlt⟩
    set s₀ : ℝ := 3 * a / 4
    have hw₀_mem : WithLp.toLp 2 (s₀, (0 : EuclideanSpace ℝ (Fin (n - 1)))) ∈ Epi := by
      have hcyl : WithLp.toLp 2 (s₀, (0 : EuclideanSpace ℝ (Fin (n - 1)))) ∈
          normalCylinder a b := by
        rw [mem_normalCylinder]
        exact ⟨by simp only [s₀, WithLp.toLp_fst]; linarith,
          by simp only [s₀, WithLp.toLp_fst]; linarith, by simpa using hb⟩
      have hg_b := abs_lt.mp (hg_lt _ hcyl)
      exact ⟨hcyl, by simp only [s₀]; linarith⟩
    have hjoin_vert : ∀ w ∈ Epi, JoinedIn Epi w (WithLp.toLp 2 (s₀, (WithLp.ofLp w).2)) := by
      intro w hw
      have hy'_b : ‖(WithLp.ofLp w).2‖ < b := (mem_normalCylinder.mp hw.1).2.2
      have hw_a : -a < (WithLp.ofLp w).1 := (mem_normalCylinder.mp hw.1).1
      have hw_a2 : (WithLp.ofLp w).1 < a := (mem_normalCylinder.mp hw.1).2.1
      have hg_b := abs_lt.mp (hg_lt w hw.1)
      refine JoinedIn.of_segment_subset ?_
      rintro u ⟨θ₁, θ₂, hθ₁, hθ₂, hθ_sum, rfl⟩
      have hu2 : (θ₁ • w + θ₂ • WithLp.toLp 2 (s₀, (WithLp.ofLp w).2)).snd =
          (WithLp.ofLp w).2 := by
        change θ₁ • (WithLp.ofLp w).2 + θ₂ • (WithLp.ofLp w).2 = (WithLp.ofLp w).2
        rw [← add_smul, hθ_sum, one_smul]
      have hu1 : (θ₁ • w + θ₂ • WithLp.toLp 2 (s₀, (WithLp.ofLp w).2)).fst =
          θ₁ * (WithLp.ofLp w).1 + θ₂ * s₀ := rfl
      refine ⟨?_, ?_⟩
      · rw [mem_normalCylinder, hu1, hu2]
        exact ⟨by dsimp only [s₀]; nlinarith, by dsimp only [s₀]; nlinarith, hy'_b⟩
      · change g (θ₁ • w + θ₂ • WithLp.toLp 2 (s₀, (WithLp.ofLp w).2)).snd <
          (θ₁ • w + θ₂ • WithLp.toLp 2 (s₀, (WithLp.ofLp w).2)).fst
        rw [hu1, hu2]
        have hs₀_gt : g (WithLp.ofLp w).2 < s₀ := by simp only [s₀]; linarith
        rcases hθ₁.eq_or_lt with rfl | hθ₁_pos
        · simp only [zero_add] at hθ_sum
          subst hθ_sum
          simpa using hs₀_gt
        · calc g (WithLp.ofLp w).2
              = θ₁ * g (WithLp.ofLp w).2 + θ₂ * g (WithLp.ofLp w).2 := by
                rw [← add_mul, hθ_sum, one_mul]
            _ < θ₁ * (WithLp.ofLp w).1 + θ₂ * s₀ := by
                have h1 : θ₁ * g (WithLp.ofLp w).2 < θ₁ * (WithLp.ofLp w).1 :=
                  mul_lt_mul_of_pos_left hw.2 hθ₁_pos
                have h2 : θ₂ * g (WithLp.ofLp w).2 ≤ θ₂ * s₀ :=
                  mul_le_mul_of_nonneg_left hs₀_gt.le hθ₂
                linarith
    have hjoin_horiz : ∀ y' : EuclideanSpace ℝ (Fin (n - 1)), ‖y'‖ < b →
        JoinedIn Epi (WithLp.toLp 2 (s₀, 0)) (WithLp.toLp 2 (s₀, y')) := by
      intro y' hy'
      refine JoinedIn.of_segment_subset ?_
      rintro u ⟨θ₁, θ₂, hθ₁, hθ₂, hθ_sum, rfl⟩
      have hu1 : (θ₁ • WithLp.toLp 2 (s₀, (0 : EuclideanSpace ℝ (Fin (n - 1)))) +
          θ₂ • WithLp.toLp 2 (s₀, y')).fst = s₀ := by
        change θ₁ * s₀ + θ₂ * s₀ = s₀
        rw [← add_mul, hθ_sum, one_mul]
      have hu2 : (θ₁ • WithLp.toLp 2 (s₀, (0 : EuclideanSpace ℝ (Fin (n - 1)))) +
          θ₂ • WithLp.toLp 2 (s₀, y')).snd = θ₂ • y' := by
        change θ₁ • (0 : EuclideanSpace ℝ (Fin (n - 1))) + θ₂ • y' = θ₂ • y'
        simp
      have hcyl : θ₁ • WithLp.toLp 2 (s₀, (0 : EuclideanSpace ℝ (Fin (n - 1)))) +
          θ₂ • WithLp.toLp 2 (s₀, y') ∈ normalCylinder a b := by
        rw [mem_normalCylinder, hu1, hu2, norm_smul, Real.norm_of_nonneg hθ₂]
        have hθ₂_le : θ₂ ≤ 1 := by linarith
        exact ⟨by simp only [s₀]; linarith, by simp only [s₀]; linarith,
          (mul_le_of_le_one_left (norm_nonneg y') hθ₂_le).trans_lt hy'⟩
      have hg_b := abs_lt.mp (hg_lt _ hcyl)
      refine ⟨hcyl, ?_⟩
      change _ < (θ₁ • WithLp.toLp 2 (s₀, 0) + θ₂ • WithLp.toLp 2 (s₀, y')).fst
      rw [hu1]; simp only [s₀]; linarith
    have hEpi_path : IsPathConnected Epi :=
      ⟨WithLp.toLp 2 (s₀, 0), hw₀_mem, fun w hw ↦
        (hjoin_horiz (WithLp.ofLp w).2 (mem_normalCylinder.mp hw.1).2.2).trans
          (hjoin_vert w hw).symm⟩
    refine ⟨W, hW_open, hzW, ?_⟩
    rw [hW_int]
    exact (hEpi_path.isConnected.image _ e.symm.continuous.continuousOn).isPreconnected

/-- In dimension `1`, every preconnected subset of `EuclideanSpace ℝ (Fin 1)` is convex and hence
has preconnected interior. -/
private theorem isPreconnected_interior_of_one {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hpre : IsPreconnected Ω) : IsPreconnected (interior Ω) := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let R : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 0 1)
  have hRL : R '' (L '' Ω) = Ω := by
    ext x
    simp only [mem_image]
    refine ⟨fun ⟨t, ⟨y, hy, hyt⟩, htx⟩ ↦ ?_, fun hx ↦ ⟨L x, ⟨x, hx, rfl⟩, ?_⟩⟩
    · have hxy : R t = y := by
        subst hyt
        ext i
        fin_cases i
        simp [R, L]
      exact htx ▸ hxy ▸ hy
    · ext i
      fin_cases i
      simp [R, L]
  have hconv_img : Convex ℝ (L '' Ω) := (hpre.image L L.continuous.continuousOn).convex
  have hconv_Ω : Convex ℝ Ω := hRL ▸ hconv_img.linear_image R.toLinearMap
  exact hconv_Ω.interior.isPreconnected

/-- **Interior and closure preconnectedness equivalence**: for any compact smooth-boundary domain
`Ω ⊆ ℝⁿ`, the open interior `interior Ω` is preconnected if and only if `Ω` is preconnected. -/
@[grind =]
theorem IsCompactSmoothDomain.isPreconnected_interior_iff (hΩ : IsCompactSmoothDomain Ω) :
    IsPreconnected (interior Ω) ↔ IsPreconnected Ω := by
  refine ⟨fun h ↦ hΩ.closure_interior ▸ h.closure, fun hpre ↦ ?_⟩
  rcases n with _ | _ | m
  · exact Set.Subsingleton.isPreconnected (Set.subsingleton_of_subsingleton)
  · exact isPreconnected_interior_of_one hpre
  · exact isPreconnected_interior_of_forall_exists_isOpen hpre hΩ.closure_interior
      fun z hz ↦ exists_isOpen_inter_interior_isPreconnected (by omega) hΩ hz

/-- **Interior and closure connectedness equivalence**: for any compact smooth-boundary domain
`Ω ⊆ ℝⁿ`, the open interior `interior Ω` is connected if and only if `Ω` is connected. -/
@[grind =]
theorem IsCompactSmoothDomain.isConnected_interior_iff (hΩ : IsCompactSmoothDomain Ω) :
    IsConnected (interior Ω) ↔ IsConnected Ω := by
  rw [IsConnected, IsConnected, hΩ.nonempty_interior_iff, hΩ.isPreconnected_interior_iff]

end InteriorConnectedness

/-! ### Part (b): Boundary Connectedness via Smooth Bump Separation and Radial Poincaré -/

section BoundaryConnectedness

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- Smooth separation of a compact set `K₁` from a disjoint closed set `K₂` in an inner product
space: there exist open neighborhoods `W₁ ⊇ K₁`, `W₂ ⊇ K₂` and a smooth function `χ ∈ C^∞` equal
to `1` on `W₁` and `0` on `W₂`. -/
private theorem exists_smooth_separator_of_isCompact_disjoint_isClosed {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K₁ K₂ : Set E}
    (hK₁ : IsCompact K₁) (hK₂ : IsClosed K₂) (hdisj : Disjoint K₁ K₂) :
    ∃ (χ : E → ℝ) (W₁ W₂ : Set E),
      ContDiff ℝ ∞ χ ∧ IsOpen W₁ ∧ IsOpen W₂ ∧ K₁ ⊆ W₁ ∧ K₂ ⊆ W₂ ∧
        (∀ x ∈ W₁, χ x = 1) ∧ ∀ x ∈ W₂, χ x = 0 := by
  classical
  have hball : ∀ z : E, ∃ δ : ℝ, 0 < δ ∧ (z ∈ K₁ → ball z δ ⊆ K₂ᶜ) := fun z ↦ by
    by_cases hz : z ∈ K₁
    · obtain ⟨δ, hδ, hsub⟩ :=
        Metric.isOpen_iff.mp hK₂.isOpen_compl z (Disjoint.notMem_of_mem_left hdisj hz)
      exact ⟨δ, hδ, fun _ ↦ hsub⟩
    · exact ⟨1, zero_lt_one, fun h ↦ False.elim (hz h)⟩
  choose δ hδ_pos hδ_sub using hball
  let r : E → ℝ := fun z ↦ δ z / 3
  have hr_pos : ∀ z, 0 < r z := fun z ↦ by dsimp only [r]; linarith [hδ_pos z]
  have h2r_sub : ∀ z ∈ K₁, closedBall z (2 * r z) ⊆ K₂ᶜ := fun z hz x hx ↦
    hδ_sub z hz (lt_of_le_of_lt (mem_closedBall.mp hx) (by dsimp only [r]; linarith [hδ_pos z]))
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ :=
    hK₁.elim_finite_subcover_image (fun z _ ↦ isOpen_ball (x := z) (ε := r z))
      (fun z hz ↦ mem_biUnion hz (mem_ball_self (hr_pos z)))
  let s : Finset E := hF_fin.toFinset
  let b : ∀ z : E, ContDiffBump z := fun z ↦
    ⟨r z, 2 * r z, hr_pos z, by linarith [hr_pos z]⟩
  let χ : E → ℝ := fun x ↦ 1 - ∏ z ∈ s, (1 - b z x)
  let W₁ : Set E := ⋃ z ∈ s, ball z (r z)
  let W₂ : Set E := (⋃ z ∈ s, closedBall z (2 * r z))ᶜ
  refine ⟨χ, W₁, W₂, ?_, isOpen_biUnion fun _ _ ↦ isOpen_ball,
    (s.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closedBall).isOpen_compl, ?_, ?_, ?_, ?_⟩
  · refine contDiff_const.sub ?_
    induction s using Finset.cons_induction with
    | empty => simpa using contDiff_const
    | cons z t hzt ih =>
      simp only [Finset.prod_cons]
      exact (contDiff_const.sub (b z).contDiff).mul ih
  · intro x hx
    obtain ⟨z, hzF, hxz⟩ := mem_iUnion₂.mp (hF_cov hx)
    exact mem_iUnion₂.mpr ⟨z, hF_fin.mem_toFinset.mpr hzF, hxz⟩
  · intro x hx hmem
    obtain ⟨z, hzs, hxz⟩ := mem_iUnion₂.mp hmem
    exact h2r_sub z (hF_sub (hF_fin.mem_toFinset.mp hzs)) hxz hx
  · intro x hx
    obtain ⟨z, hzs, hxz⟩ := mem_iUnion₂.mp hx
    have hb1 : b z x = 1 := (b z).one_of_mem_closedBall (ball_subset_closedBall hxz)
    have hprod : ∏ w ∈ s, (1 - b w x) = 0 :=
      Finset.prod_eq_zero hzs (by rw [hb1, sub_self])
    simp [χ, hprod]
  · intro x hx
    have hprod : ∏ z ∈ s, (1 - b z x) = 1 := by
      refine Finset.prod_eq_one fun z hzs ↦ ?_
      have hx_not : x ∉ closedBall z (2 * r z) := fun h ↦ hx (mem_iUnion₂.mpr ⟨z, hzs, h⟩)
      have hb0 : b z x = 0 := (b z).zero_of_le_dist (le_of_lt (not_le.mp hx_not))
      rw [hb0, sub_zero]
    simp [χ, hprod]

/-- **Radial Poincaré primitive**: if a smooth `1`-form `α : E → (E →L[ℝ] ℝ)` on a real normed
space `E` has symmetric Fréchet derivative everywhere, then
`ψ x := ∫ t in (0 : ℝ)..1, α (t • x) x` satisfies `HasFDerivAt ψ (α x₀) x₀` at every `x₀ : E`. -/
private theorem hasFDerivAt_radialPoincare {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : E → E →L[ℝ] ℝ} (hα : ContDiff ℝ ∞ α)
    (hsym : ∀ x u v, (fderiv ℝ α x u) v = (fderiv ℝ α x v) u) (x₀ : E) :
    HasFDerivAt (fun x ↦ ∫ t in (0 : ℝ)..1, α (t • x) x) (α x₀) x₀ := by
  let f : E → ℝ → ℝ := fun x t ↦ α (t • x) x
  have hf_cd : ContDiff ℝ ∞ f.uncurry := by
    change ContDiff ℝ ∞ (fun p : E × ℝ ↦ (α (p.2 • p.1)) p.1)
    exact (hα.comp (contDiff_snd.smul contDiff_fst)).clm_apply contDiff_fst
  have hparam : HasFDerivAt (fun x ↦ ∫ t in (0 : ℝ)..1, f x t)
      (∫ t in (0 : ℝ)..1, fderiv ℝ (fun x ↦ f x t) x₀) x₀ :=
    intervalIntegral.hasFDerivAt_integral_of_contDiffOn Filter.univ_mem
      (hf_cd.of_le (by simp)).contDiffOn
  let L : ℝ → E →L[ℝ] ℝ := fun t ↦ fderiv ℝ (fun x ↦ f x t) x₀
  have hL_eq : ∀ t : ℝ, L t = α (t • x₀) +
      t • ((ContinuousLinearMap.apply ℝ ℝ x₀).comp (fderiv ℝ α (t • x₀))) := fun t ↦ by
    have hc : HasFDerivAt (fun x ↦ α (t • x))
        ((fderiv ℝ α (t • x₀)).comp (t • ContinuousLinearMap.id ℝ E)) x₀ :=
      ((hα.differentiable (by simp) (t • x₀)).hasFDerivAt).comp x₀
        ((hasFDerivAt_id x₀).const_smul t)
    have hclm : fderiv ℝ (fun x ↦ (α (t • x)) x) x₀ =
        (α (t • x₀)).comp (ContinuousLinearMap.id ℝ E) +
          ((fderiv ℝ α (t • x₀)).comp (t • ContinuousLinearMap.id ℝ E)).flip x₀ :=
      (hc.clm_apply (hasFDerivAt_id x₀)).fderiv
    change fderiv ℝ (fun x ↦ (α (t • x)) x) x₀ = _
    rw [hclm]
    ext v
    simp
  have hL_apply : ∀ (t : ℝ) (v : E),
      L t v = α (t • x₀) v + t * (fderiv ℝ α (t • x₀) x₀) v := fun t v ↦ by
    rw [hL_eq t]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul, hsym (t • x₀) v x₀]
  have hL_cont : Continuous L := by
    rw [show L = fun t : ℝ ↦ α (t • x₀) +
      t • ((ContinuousLinearMap.apply ℝ ℝ x₀).comp (fderiv ℝ α (t • x₀))) from funext hL_eq]
    have h1 : Continuous (fun t : ℝ ↦ α (t • x₀)) :=
      hα.continuous.comp (continuous_id.smul continuous_const)
    have h2 : Continuous (fun t : ℝ ↦ fderiv ℝ α (t • x₀)) :=
      (hα.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)
    have hcomp : Continuous (fun B : E →L[ℝ] E →L[ℝ] ℝ ↦
        (ContinuousLinearMap.apply ℝ ℝ x₀).comp B) :=
      (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) ℝ (ContinuousLinearMap.apply ℝ ℝ x₀)).continuous
    exact h1.add (continuous_id.smul (hcomp.comp h2))
  have hInt_eq : ∫ t in (0 : ℝ)..1, L t = α x₀ := by
    ext v
    have hcomm :=
      ((ContinuousLinearMap.apply ℝ ℝ v).intervalIntegral_comp_comm
        (hL_cont.intervalIntegrable (μ := volume) 0 1)).symm
    change (ContinuousLinearMap.apply ℝ ℝ v) (∫ t in (0 : ℝ)..1, L t) = α x₀ v
    rw [hcomm]
    have heq_fun : (fun t : ℝ ↦ (ContinuousLinearMap.apply ℝ ℝ v) (L t)) =
        fun t : ℝ ↦ 1 * α (t • x₀) v + t * (fderiv ℝ α (t • x₀) x₀) v := by
      ext t
      simpa [one_mul] using hL_apply t v
    rw [heq_fun]
    have hderiv_g : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s * α (s • x₀) v)
        (1 * α (t • x₀) v + t * (fderiv ℝ α (t • x₀) x₀) v) t := fun t _ ↦ by
      have hd_α : HasDerivAt (fun s : ℝ ↦ α (s • x₀)) (fderiv ℝ α (t • x₀) x₀) t := by
        have h := ((hα.differentiable (by simp) (t • x₀)).hasFDerivAt).comp_hasDerivAt t
          ((hasDerivAt_id t).smul_const x₀)
        rwa [one_smul] at h
      have hd_αv : HasDerivAt (fun s : ℝ ↦ α (s • x₀) v) ((fderiv ℝ α (t • x₀) x₀) v) t := by
        have h := hd_α.clm_apply (hasDerivAt_const t v)
        rwa [map_zero, add_zero] at h
      exact (hasDerivAt_id t).mul hd_αv
    have hint_g : IntervalIntegrable
        (fun t : ℝ ↦ 1 * α (t • x₀) v + t * (fderiv ℝ α (t • x₀) x₀) v) volume 0 1 := by
      rw [← heq_fun]
      exact ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp hL_cont).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_g hint_g]
    simp
  simpa [L, hInt_eq] using hparam

/-- **Boundary connectedness from connected domain and connected complement**: if `Ω ⊆ ℝⁿ` is a
compact smooth-boundary domain such that both `Ω` and `Ωᶜ` are connected, then `frontier Ω` is
connected. -/
theorem IsCompactSmoothDomain.isConnected_frontier_of_isConnected_of_isConnected_compl
    (hΩ : IsCompactSmoothDomain Ω) (hconn : IsConnected Ω) (hcompl : IsConnected Ωᶜ) :
    IsConnected (frontier Ω) := by
  have hfr_ne : (frontier Ω).Nonempty := by
    obtain ⟨x₂, hx₂⟩ := hcompl.nonempty
    exact nonempty_frontier_iff.mpr ⟨hconn.nonempty, fun huniv ↦ hx₂ (huniv ▸ mem_univ x₂)⟩
  refine ⟨hfr_ne, ?_⟩
  by_contra hnot_pre
  rw [isPreconnected_closed_iff] at hnot_pre
  push Not at hnot_pre
  obtain ⟨t₁, t₂, ht₁, ht₂, hcov, hne₁, hne₂, hnot_inter⟩ := hnot_pre
  let K₁ : Set (EuclideanSpace ℝ (Fin n)) := frontier Ω ∩ t₁
  let K₂ : Set (EuclideanSpace ℝ (Fin n)) := frontier Ω ∩ t₂
  have hK₁_cpt : IsCompact K₁ :=
    hΩ.isCompact.of_isClosed_subset (isClosed_frontier.inter ht₁)
      (inter_subset_left.trans hΩ.frontier_subset)
  have hK₂_cl : IsClosed K₂ := isClosed_frontier.inter ht₂
  have hK_disj : Disjoint K₁ K₂ :=
    Set.disjoint_left.mpr fun x ⟨hx, hx₁⟩ ⟨_, hx₂⟩ ↦
      Set.notMem_empty x (hnot_inter ▸ ⟨hx, hx₁, hx₂⟩)
  have hfr_union : frontier Ω ⊆ K₁ ∪ K₂ := fun x hx ↦
    (hcov hx).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)
  obtain ⟨χ, W₁, W₂, hχ_cd, hW₁_open, hW₂_open, hK₁_W₁, hK₂_W₂, hχ_one, hχ_zero⟩ :=
    exists_smooth_separator_of_isCompact_disjoint_isClosed hK₁_cpt hK₂_cl hK_disj
  classical
  let α : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun x ↦ if x ∈ interior Ω then fderiv ℝ χ x else 0
  have hfderiv_χ_zero_W₁ : ∀ x ∈ W₁, fderiv ℝ χ x = 0 := fun x hx ↦ by
    have hev : χ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (hW₁_open.mem_nhds hx) fun y hy ↦ hχ_one y hy
    rw [hev.fderiv_eq]
    exact (hasFDerivAt_const (1 : ℝ) x).fderiv
  have hfderiv_χ_zero_W₂ : ∀ x ∈ W₂, fderiv ℝ χ x = 0 := fun x hx ↦ by
    have hev : χ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hW₂_open.mem_nhds hx) fun y hy ↦ hχ_zero y hy
    rw [hev.fderiv_eq]
    exact (hasFDerivAt_const (0 : ℝ) x).fderiv
  have hα_local : ∀ x : EuclideanSpace ℝ (Fin n),
      (α =ᶠ[𝓝 x] fderiv ℝ χ) ∨ (α =ᶠ[𝓝 x] 0) := fun x ↦ by
    by_cases hx_int : x ∈ interior Ω
    · left
      exact Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hx_int)
        fun y hy ↦ by simp [α, hy]
    · by_cases hxΩ : x ∈ Ω
      · have hx_fr : x ∈ frontier Ω := by
          rw [hΩ.frontier_eq_diff]
          exact ⟨hxΩ, hx_int⟩
        rcases hfr_union hx_fr with hx₁ | hx₂
        · right
          refine Filter.eventuallyEq_of_mem (hW₁_open.mem_nhds (hK₁_W₁ hx₁)) fun y hy ↦ ?_
          by_cases hy_int : y ∈ interior Ω
          · simp [α, hy_int, hfderiv_χ_zero_W₁ y hy]
          · simp [α, hy_int]
        · right
          refine Filter.eventuallyEq_of_mem (hW₂_open.mem_nhds (hK₂_W₂ hx₂)) fun y hy ↦ ?_
          by_cases hy_int : y ∈ interior Ω
          · simp [α, hy_int, hfderiv_χ_zero_W₂ y hy]
          · simp [α, hy_int]
      · right
        refine Filter.eventuallyEq_of_mem (hΩ.isClosed.isOpen_compl.mem_nhds hxΩ) fun y hy ↦ ?_
        have hy_not_int : y ∉ interior Ω := fun hy_int ↦ hy (interior_subset hy_int)
        simp [α, hy_not_int]
  have hα_cd : ContDiff ℝ ∞ α :=
    contDiff_iff_contDiffAt.mpr fun x ↦ by
      rcases hα_local x with hev | hev
      · exact ((hχ_cd.fderiv_right (by simp)).contDiffAt).congr_of_eventuallyEq hev
      · exact contDiffAt_const.congr_of_eventuallyEq hev
  have hα_sym : ∀ x u v, (fderiv ℝ α x u) v = (fderiv ℝ α x v) u := fun x u v ↦ by
    rcases hα_local x with hev | hev
    · rw [hev.fderiv_eq]
      exact (hχ_cd.contDiffAt.isSymmSndFDerivAt (by simp)) u v
    · have hev0 : α =ᶠ[𝓝 x] fun _ ↦ (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := hev
      rw [hev0.fderiv_eq, (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x).fderiv]
      simp
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∫ t in (0 : ℝ)..1, α (t • x) x
  have hψ_fderiv : ∀ x, HasFDerivAt ψ (α x) x := hasFDerivAt_radialPoincare hα_cd hα_sym
  have hψ_diff : Differentiable ℝ ψ := fun x ↦ (hψ_fderiv x).differentiableAt
  obtain ⟨c_out, hc_out⟩ : ∃ c_out : ℝ, ∀ x ∈ Ωᶜ, ψ x = c_out := by
    refine hΩ.isClosed.isOpen_compl.exists_is_const_of_fderiv_eq_zero hcompl.isPreconnected
      hψ_diff.differentiableOn fun x hx ↦ ?_
    rw [(hψ_fderiv x).fderiv]
    have hx_not_int : x ∉ interior Ω := fun hx_int ↦ hx (interior_subset hx_int)
    simp [α, hx_not_int]
  have hfr_sub_cl_compl : frontier Ω ⊆ closure Ωᶜ := by
    rw [closure_compl]
    exact fun x hx hx_int ↦ hx.2 hx_int
  have hψ_fr_out : ∀ x ∈ frontier Ω, ψ x = c_out := fun x hx ↦ by
    have hcl_sub : closure Ωᶜ ⊆ {y | ψ y = c_out} :=
      closure_minimal hc_out (isClosed_eq hψ_diff.continuous continuous_const)
    exact hcl_sub (hfr_sub_cl_compl hx)
  have hint_conn : IsConnected (interior Ω) := hΩ.isConnected_interior_iff.mpr hconn
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ψ x - χ x
  have hφ_diff : Differentiable ℝ φ := hψ_diff.sub (hχ_cd.differentiable (by simp))
  obtain ⟨c_in, hc_in⟩ : ∃ c_in : ℝ, ∀ x ∈ interior Ω, φ x = c_in := by
    refine isOpen_interior.exists_is_const_of_fderiv_eq_zero hint_conn.isPreconnected
      hφ_diff.differentiableOn fun x hx ↦ ?_
    have hfd_φ : HasFDerivAt φ (α x - fderiv ℝ χ x) x :=
      (hψ_fderiv x).sub ((hχ_cd.differentiable (by simp) x).hasFDerivAt)
    rw [hfd_φ.fderiv]
    simp [α, hx]
  have hφ_fr_in : ∀ x ∈ frontier Ω, φ x = c_in := fun x hx ↦ by
    have hcl_sub : Ω ⊆ {y | φ y = c_in} := by
      rw [← hΩ.closure_interior]
      exact closure_minimal hc_in (isClosed_eq hφ_diff.continuous continuous_const)
    exact hcl_sub (hΩ.frontier_subset hx)
  obtain ⟨x₁, hx₁⟩ := hne₁
  obtain ⟨x₂, hx₂⟩ := hne₂
  have h1 : χ x₁ = 1 := hχ_one x₁ (hK₁_W₁ hx₁)
  have h2 : χ x₂ = 0 := hχ_zero x₂ (hK₂_W₂ hx₂)
  have hφ₁ : ψ x₁ - χ x₁ = c_in := hφ_fr_in x₁ hx₁.1
  have hφ₂ : ψ x₂ - χ x₂ = c_in := hφ_fr_in x₂ hx₂.1
  have hψ₁ : ψ x₁ = c_out := hψ_fr_out x₁ hx₁.1
  have hψ₂ : ψ x₂ = c_out := hψ_fr_out x₂ hx₂.1
  linarith

/-- **Boundary connectedness of connected mean-convex domains**: for `n ≥ 2`, every connected
compact smooth-boundary domain `Ω ⊆ ℝⁿ` satisfying `IsMeanConvex Ω` has connected boundary
`frontier Ω`. -/
theorem IsCompactSmoothDomain.isConnected_frontier_of_isConnected_of_isMeanConvex
    (hn : 2 ≤ n) (hΩ : IsCompactSmoothDomain Ω) (hconn : IsConnected Ω) (hmc : IsMeanConvex Ω) :
    IsConnected (frontier Ω) :=
  hΩ.isConnected_frontier_of_isConnected_of_isConnected_compl hconn
    (isConnected_compl_of_isMeanConvex hn hΩ hmc)

/-- **Boundary connectedness of connected strictly mean-convex domains**: for `n ≥ 2`, every
connected compact smooth-boundary domain `Ω ⊆ ℝⁿ` satisfying `IsStrictlyMeanConvex Ω` has
connected boundary `frontier Ω`. -/
theorem IsCompactSmoothDomain.isConnected_frontier_of_isConnected_of_isStrictlyMeanConvex
    (hn : 2 ≤ n) (hΩ : IsCompactSmoothDomain Ω) (hconn : IsConnected Ω)
    (hsmc : IsStrictlyMeanConvex Ω) :
    IsConnected (frontier Ω) :=
  hΩ.isConnected_frontier_of_isConnected_of_isMeanConvex hn hconn hsmc.isMeanConvex

end BoundaryConnectedness

/-! ### Part (c): Disjoint-Union Mean Convexity and Sharpness Counterexamples -/

section SharpnessCounterexamples

variable {n : ℕ} {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}

private theorem interior_union_eq_of_disjoint (h₁ : IsCompactSmoothDomain Ω₁)
    (h₂ : IsCompactSmoothDomain Ω₂) (hdisj : Disjoint Ω₁ Ω₂) :
    interior (Ω₁ ∪ Ω₂) = interior Ω₁ ∪ interior Ω₂ := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (union_subset (interior_mono subset_union_left) (interior_mono subset_union_right))
  rcases (interior_subset hx : x ∈ Ω₁ ∪ Ω₂) with hx₁ | hx₂
  · left
    have hsub : interior (Ω₁ ∪ Ω₂) \ Ω₂ ⊆ Ω₁ := fun _ ⟨hy, hy₂⟩ ↦
      (interior_subset hy).resolve_right hy₂
    exact interior_maximal hsub (isOpen_interior.sdiff h₂.isClosed)
      ⟨hx, Disjoint.notMem_of_mem_left hdisj hx₁⟩
  · right
    have hsub : interior (Ω₁ ∪ Ω₂) \ Ω₁ ⊆ Ω₂ := fun _ ⟨hy, hy₁⟩ ↦
      (interior_subset hy).resolve_left hy₁
    exact interior_maximal hsub (isOpen_interior.sdiff h₁.isClosed)
      ⟨hx, Disjoint.notMem_of_mem_right hdisj hx₂⟩

private theorem frontier_union_eq_of_disjoint (h₁ : IsCompactSmoothDomain Ω₁)
    (h₂ : IsCompactSmoothDomain Ω₂) (hdisj : Disjoint Ω₁ Ω₂) :
    frontier (Ω₁ ∪ Ω₂) = frontier Ω₁ ∪ frontier Ω₂ := by
  have h₁₂ := h₁.union_of_disjoint h₂ hdisj
  rw [h₁₂.frontier_eq_diff, h₁.frontier_eq_diff, h₂.frontier_eq_diff,
    interior_union_eq_of_disjoint h₁ h₂ hdisj]
  ext x
  simp only [Set.mem_sdiff, mem_union]
  refine ⟨?_, ?_⟩
  · rintro ⟨hx₁ | hx₂, hni⟩
    · exact Or.inl ⟨hx₁, fun hi₁ ↦ hni (Or.inl hi₁)⟩
    · exact Or.inr ⟨hx₂, fun hi₂ ↦ hni (Or.inr hi₂)⟩
  · rintro (⟨hx₁, hni₁⟩ | ⟨hx₂, hni₂⟩)
    · refine ⟨Or.inl hx₁, fun h ↦ h.elim hni₁ fun hi₂ ↦ ?_⟩
      exact Disjoint.notMem_of_mem_left hdisj hx₁ (interior_subset hi₂)
    · refine ⟨Or.inr hx₂, fun h ↦ h.elim (fun hi₁ ↦ ?_) hni₂⟩
      exact Disjoint.notMem_of_mem_right hdisj hx₂ (interior_subset hi₁)

private theorem boundaryMeanCurvature_union_eq_left (hn : 2 ≤ n)
    (h₁ : IsCompactSmoothDomain Ω₁) (h₂ : IsCompactSmoothDomain Ω₂) (hdisj : Disjoint Ω₁ Ω₂)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω₁) :
    boundaryMeanCurvature (Ω₁ ∪ Ω₂) x = boundaryMeanCurvature Ω₁ x := by
  have h₁₂ := h₁.union_of_disjoint h₂ hdisj
  have hx₁ : x ∈ frontier (interior Ω₁) := h₁.frontier_interior.symm ▸ hx
  have hx₁₂ : x ∈ frontier (interior (Ω₁ ∪ Ω₂)) := by
    rw [h₁₂.frontier_interior, frontier_union_eq_of_disjoint h₁ h₂ hdisj]
    exact Or.inl hx
  obtain ⟨_, _, hcharts⟩ := isSmoothBoundedDomain_iff.mp h₁.isSmoothBoundedDomain_interior
  obtain ⟨V, φ, hV, hxV, hφ, _, hgrad, hchart⟩ := hcharts x hx₁
  have hx_not₂ : x ∉ Ω₂ := Disjoint.notMem_of_mem_left hdisj (h₁.frontier_subset hx)
  have hchart₁₂ : (V \ Ω₂) ∩ interior (Ω₁ ∪ Ω₂) = (V \ Ω₂) ∩ {y | φ y < 0} := by
    rw [interior_union_eq_of_disjoint h₁ h₂ hdisj]
    ext y
    simp only [mem_inter_iff, Set.mem_sdiff, mem_union, mem_ofPred]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hyV, hy₂⟩, hy₁ | hy₂'⟩
      · exact ⟨⟨hyV, hy₂⟩, (Set.ext_iff.mp hchart y |>.mp ⟨hyV, hy₁⟩).2⟩
      · exact False.elim (hy₂ (interior_subset hy₂'))
    · rintro ⟨⟨hyV, hy₂⟩, hyφ⟩
      exact ⟨⟨hyV, hy₂⟩, Or.inl (Set.ext_iff.mp hchart y |>.mpr ⟨hyV, hyφ⟩).2⟩
  rw [boundaryMeanCurvature_eq_of_definingFunction hn h₁₂.isSmoothBoundedDomain_interior hx₁₂
      (hV.sdiff h₂.isClosed) ⟨hxV, hx_not₂⟩ hφ hgrad hchart₁₂,
    boundaryMeanCurvature_eq_of_definingFunction hn h₁.isSmoothBoundedDomain_interior hx₁
      hV hxV hφ hgrad hchart]

/-- Disjoint unions of mean-convex compact smooth-boundary domains in `ℝⁿ` (`n ≥ 2`) remain
mean-convex. -/
theorem IsCompactSmoothDomain.isMeanConvex_union_of_disjoint (hn : 2 ≤ n)
    (h₁ : IsCompactSmoothDomain Ω₁) (h₂ : IsCompactSmoothDomain Ω₂) (hdisj : Disjoint Ω₁ Ω₂)
    (hmc₁ : IsMeanConvex Ω₁) (hmc₂ : IsMeanConvex Ω₂) :
    IsMeanConvex (Ω₁ ∪ Ω₂) := by
  rw [isMeanConvex_iff, frontier_union_eq_of_disjoint h₁ h₂ hdisj]
  rintro x (hx₁ | hx₂)
  · rw [boundaryMeanCurvature_union_eq_left hn h₁ h₂ hdisj hx₁]
    exact isMeanConvex_iff.mp hmc₁ x hx₁
  · rw [union_comm, boundaryMeanCurvature_union_eq_left hn h₂ h₁ hdisj.symm hx₂]
    exact isMeanConvex_iff.mp hmc₂ x hx₂

/-- Disjoint unions of strictly mean-convex compact smooth-boundary domains in `ℝⁿ` (`n ≥ 2`)
remain strictly mean-convex. -/
theorem IsCompactSmoothDomain.isStrictlyMeanConvex_union_of_disjoint (hn : 2 ≤ n)
    (h₁ : IsCompactSmoothDomain Ω₁) (h₂ : IsCompactSmoothDomain Ω₂) (hdisj : Disjoint Ω₁ Ω₂)
    (hsmc₁ : IsStrictlyMeanConvex Ω₁) (hsmc₂ : IsStrictlyMeanConvex Ω₂) :
    IsStrictlyMeanConvex (Ω₁ ∪ Ω₂) := by
  rw [isStrictlyMeanConvex_iff, frontier_union_eq_of_disjoint h₁ h₂ hdisj]
  rintro x (hx₁ | hx₂)
  · rw [boundaryMeanCurvature_union_eq_left hn h₁ h₂ hdisj hx₁]
    exact isStrictlyMeanConvex_iff.mp hsmc₁ x hx₁
  · rw [union_comm, boundaryMeanCurvature_union_eq_left hn h₂ h₁ hdisj.symm hx₂]
    exact isStrictlyMeanConvex_iff.mp hsmc₂ x hx₂

/-- **Dimension-`1` sharpness counterexample (`n = 1`)**: on `EuclideanSpace ℝ (Fin 1)`, the unit
closed interval `Ω = closedBall 0 1` is a connected compact smooth-boundary domain whose two-point
boundary `frontier Ω = sphere 0 1` is disconnected. -/
theorem not_isConnected_frontier_closedBall_one :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := closedBall 0 1
    IsCompactSmoothDomain Ω ∧ IsConnected Ω ∧ ¬ IsConnected (frontier Ω) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := closedBall 0 1
  refine ⟨isCompactSmoothDomain_closedBall 0 zero_lt_one,
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).isConnected
      (nonempty_closedBall.mpr zero_le_one), fun hconn ↦ ?_⟩
  have hfr : frontier Ω = sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    frontier_closedBall_eq_sphere (by decide) 0 zero_lt_one
  have hpre : IsPreconnected (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    hfr ▸ hconn.isPreconnected
  let U₁ : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 < 0}
  let U₂ : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x 0}
  have hU₁ : IsOpen U₁ := isOpen_lt (EuclideanSpace.proj 0).continuous continuous_const
  have hU₂ : IsOpen U₂ := isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous
  have hsub : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ⊆ U₁ ∪ U₂ := fun x hx ↦ by
    have hx0 : x 0 ≠ 0 := by
      intro h0
      have hxeq : x = 0 := by
        ext i
        fin_cases i
        exact h0
      rw [mem_sphere_zero_iff_norm, hxeq, norm_zero] at hx
      exact zero_ne_one hx
    exact lt_or_gt_of_ne hx0
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hne₁ : (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ∩ U₁).Nonempty :=
    ⟨-e₀, by rw [mem_sphere_zero_iff_norm, norm_neg, he₀_norm], by simp [U₁, e₀]⟩
  have hne₂ : (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ∩ U₂).Nonempty :=
    ⟨e₀, by rw [mem_sphere_zero_iff_norm, he₀_norm], by simp [U₂, e₀]⟩
  obtain ⟨z, -, hz₁, hz₂⟩ := hpre U₁ U₂ hU₁ hU₂ hsub hne₁ hne₂
  change z 0 < 0 at hz₁
  change 0 < z 0 at hz₂
  linarith

/-- **Disconnected-domain sharpness counterexample (`n ≥ 2`)**: for strictly separated closed balls
`closedBall c₁ r₁` and `closedBall c₂ r₂` (`r₁, r₂ > 0`, `r₁ + r₂ < dist c₁ c₂`) in `ℝⁿ`
(`n ≥ 2`), their union `Ω = closedBall c₁ r₁ ∪ closedBall c₂ r₂` is a nonempty strictly
mean-convex compact smooth-boundary domain with connected exterior complement `Ωᶜ`, yet both `Ω`
and `frontier Ω` are disconnected. -/
theorem not_isConnected_frontier_union_closedBalls (hn : 2 ≤ n)
    {c₁ c₂ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdist : r₁ + r₂ < dist c₁ c₂) :
    let Ω : Set (EuclideanSpace ℝ (Fin n)) := closedBall c₁ r₁ ∪ closedBall c₂ r₂
    IsCompactSmoothDomain Ω ∧ Ω.Nonempty ∧ IsStrictlyMeanConvex Ω ∧
      IsConnected Ωᶜ ∧ ¬ IsConnected Ω ∧ ¬ IsConnected (frontier Ω) := by
  let Ω₁ : Set (EuclideanSpace ℝ (Fin n)) := closedBall c₁ r₁
  let Ω₂ : Set (EuclideanSpace ℝ (Fin n)) := closedBall c₂ r₂
  let Ω : Set (EuclideanSpace ℝ (Fin n)) := Ω₁ ∪ Ω₂
  have hdisj : Disjoint Ω₁ Ω₂ := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have htri : dist c₁ c₂ ≤ dist c₁ x + dist x c₂ := dist_triangle c₁ x c₂
    rw [dist_comm c₁ x] at htri
    linarith [mem_closedBall.mp hx₁, mem_closedBall.mp hx₂]
  have h₁ : IsCompactSmoothDomain Ω₁ := isCompactSmoothDomain_closedBall c₁ hr₁
  have h₂ : IsCompactSmoothDomain Ω₂ := isCompactSmoothDomain_closedBall c₂ hr₂
  have hΩ : IsCompactSmoothDomain Ω := h₁.union_of_disjoint h₂ hdisj
  have hne : Ω.Nonempty := ⟨c₁, Or.inl (mem_closedBall_self hr₁.le)⟩
  have hsmc : IsStrictlyMeanConvex Ω :=
    h₁.isStrictlyMeanConvex_union_of_disjoint hn h₂ hdisj
      (isStrictlyMeanConvex_closedBall hn c₁ hr₁)
      (isStrictlyMeanConvex_closedBall hn c₂ hr₂)
  have hcompl : IsConnected Ωᶜ := isConnected_compl_of_isMeanConvex hn hΩ hsmc.isMeanConvex
  have hnot_Ω : ¬ IsConnected Ω := fun hconn ↦ by
    obtain ⟨z, -, hz₁, hz₂⟩ :=
      isPreconnected_closed_iff.mp hconn.isPreconnected Ω₁ Ω₂ isClosed_closedBall
        isClosed_closedBall Subset.rfl
        ⟨c₁, Or.inl (mem_closedBall_self hr₁.le), mem_closedBall_self hr₁.le⟩
        ⟨c₂, Or.inr (mem_closedBall_self hr₂.le), mem_closedBall_self hr₂.le⟩
    exact Disjoint.notMem_of_mem_left hdisj hz₁ hz₂
  have hnot_fr : ¬ IsConnected (frontier Ω) := fun hconn ↦ by
    have hfr_eq : frontier Ω = sphere c₁ r₁ ∪ sphere c₂ r₂ := by
      change frontier (Ω₁ ∪ Ω₂) = _
      rw [frontier_union_eq_of_disjoint h₁ h₂ hdisj,
        frontier_closedBall_eq_sphere (by omega) c₁ hr₁,
        frontier_closedBall_eq_sphere (by omega) c₂ hr₂]
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hp₁ : c₁ + r₁ • e₀ ∈ sphere c₁ r₁ := by
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr₁.le,
        he₀, mul_one]
    have hp₂ : c₂ + r₂ • e₀ ∈ sphere c₂ r₂ := by
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr₂.le,
        he₀, mul_one]
    have hfr_sub : frontier Ω ⊆ Ω₁ ∪ Ω₂ := hΩ.frontier_subset
    obtain ⟨z, -, hz₁, hz₂⟩ :=
      isPreconnected_closed_iff.mp hconn.isPreconnected Ω₁ Ω₂ isClosed_closedBall
        isClosed_closedBall hfr_sub
        ⟨c₁ + r₁ • e₀, hfr_eq ▸ Or.inl hp₁, sphere_subset_closedBall hp₁⟩
        ⟨c₂ + r₂ • e₀, hfr_eq ▸ Or.inr hp₂, sphere_subset_closedBall hp₂⟩
    exact Disjoint.notMem_of_mem_left hdisj hz₁ hz₂
  exact ⟨hΩ, hne, hsmc, hcompl, hnot_Ω, hnot_fr⟩

end SharpnessCounterexamples

end TauCeti.PDE
