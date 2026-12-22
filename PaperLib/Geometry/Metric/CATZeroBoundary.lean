module

public import PaperLib.Geometry.Metric.Busemann
public import PaperLib.Topology.Category.DirectedInverseLimit

import PaperLib.Geometry.Metric.HopfRinow

/-!
# Geodesic Completeness, Ideal Boundaries, and Compactifications in $\mathrm{CAT}(0)$ Spaces

This module develops geodesic completeness, radial contraction maps and geodesic radial flows, and
the inverse-limit ideal boundary and canonical compactification in $\mathrm{CAT}(0)$ spaces:

- Local unit-speed geodesics (`Metric.IsLocalGeodesic`) and geodesic completeness
  (`Metric.IsGeodesicallyComplete`), Cartan–Hadamard promotion of local geodesics in
  $\mathrm{CAT}(0)$ spaces to global isometric lines (`Metric.IsLocalGeodesic.isIsometricLine`),
  segment extension to radii $R \ge d(x, y)$
  (`Metric.IsGeodesicallyComplete.exists_catZeroGeodesic_eq_of_le`), and witnesses on $\mathbb{R}$
  and $[0, 1]$.
- Radial geodesic contractions (`Metric.catZeroContract`) and geodesic radial flows
  (`Metric.catZeroRadialFlow`): radial distances, ball and sphere invariance, semigroup composition
  (`Metric.catZeroContract_comp`), $1$-Lipschitz continuity without completeness
  (`Metric.lipschitzWith_one_catZeroContract`), agreement with `Metric.catZeroProj` under
  completeness, sphere-to-sphere surjectivity under geodesic completeness
  (`Metric.surjective_catZeroContract_sphere`), and closed/open ball preservation along radial flows
  (`Metric.catZeroRadialFlow_mem_closedBall`, `Metric.catZeroRadialFlow_mem_ball`).
- The inverse-limit ideal boundary (`Metric.CATZeroBoundary`) over concentric spheres and canonical
  compactification (`Metric.CATZeroCompactification`) over concentric closed balls indexed by
  $(0, \infty)$: ray correspondence, open interior and closed boundary embeddings, complementary
  partition, globally continuous normalized radius (`Metric.catZeroCompactificationRadius`), fiber
  homeomorphisms, and compactness for proper or complete locally compact $\mathrm{CAT}(0)$ spaces.

## Main declarations

- `Metric.IsLocalGeodesic`, `Metric.IsGeodesicallyComplete`,
  `Metric.IsLocalGeodesic.isIsometricLine`,
  `Metric.IsGeodesicallyComplete.exists_catZeroGeodesic_eq_of_le`.
- `Metric.catZeroContract`, `Metric.lipschitzWith_one_catZeroContract`,
  `Metric.surjective_catZeroContract_sphere`, `Metric.catZeroRadialFlow`,
  `Metric.catZeroRadialFlow_mem_closedBall`, `Metric.catZeroRadialFlow_mem_ball`.
- `Metric.CATZeroBoundary`, `Metric.CATZeroCompactification`, `Metric.catZeroCompactificationIncl`,
  `Metric.catZeroBoundaryToCompactification`, `Metric.catZeroCompactificationRadius`,
  `Metric.catZeroCompactificationSublevelLtOneHomeomorph`,
  `Metric.catZeroCompactificationFiberSphereHomeomorph`,
  `Metric.catZeroCompactificationFiberOneHomeomorph`.

## References

* Alexander Lytchak, Koichi Nagano, Stephan Stadler, *CAT(0) 4-manifolds are Euclidean*,
  arXiv:2109.09438 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace Metric

/-! ### 1. Local Unit-Speed Geodesics and Geodesic Completeness -/

section GeodesicCompletenessPseudo

variable {X : Type*} [PseudoMetricSpace X]

/-- A curve $\gamma : \mathbb{R} \to X$ is a local unit-speed geodesic if every $t \in \mathbb{R}$
admits $\varepsilon > 0$ such that $\gamma$ is isometric on $[t - \varepsilon, t + \varepsilon]$. -/
def IsLocalGeodesic (γ : ℝ → X) : Prop :=
  ∀ t : ℝ, ∃ ε > 0, ∀ s₁ ∈ Icc (t - ε) (t + ε), ∀ s₂ ∈ Icc (t - ε) (t + ε),
    dist (γ s₁) (γ s₂) = |s₁ - s₂|

theorem isLocalGeodesic_def (γ : ℝ → X) :
    IsLocalGeodesic γ =
      (∀ t : ℝ, ∃ ε > 0, ∀ s₁ ∈ Icc (t - ε) (t + ε), ∀ s₂ ∈ Icc (t - ε) (t + ε),
        dist (γ s₁) (γ s₂) = |s₁ - s₂|) :=
  rfl

@[grind =]
theorem isLocalGeodesic_iff {γ : ℝ → X} :
    IsLocalGeodesic γ ↔
      ∀ t : ℝ, ∃ ε > 0, ∀ s₁ ∈ Icc (t - ε) (t + ε), ∀ s₂ ∈ Icc (t - ε) (t + ε),
        dist (γ s₁) (γ s₂) = |s₁ - s₂| :=
  Iff.rfl

theorem IsIsometricLine.isLocalGeodesic {γ : ℝ → X} (hγ : IsIsometricLine γ) :
    IsLocalGeodesic γ :=
  fun _ ↦ ⟨1, zero_lt_one, fun s₁ _ s₂ _ ↦ isIsometricLine_iff.1 hγ s₁ s₂⟩

/-- Every local unit-speed geodesic satisfies $d(\gamma(s), \gamma(t)) \le |s - t|$ globally. -/
theorem IsLocalGeodesic.dist_le {γ : ℝ → X} (hγ : IsLocalGeodesic γ) (s t : ℝ) :
    dist (γ s) (γ t) ≤ |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm]; exact this t s (le_of_not_ge hst)
  rw [abs_of_nonpos (sub_nonpos.2 hst), neg_sub]
  set S : Set ℝ := {u ∈ Icc s t | dist (γ s) (γ u) ≤ u - s}
  have hsS : s ∈ S := ⟨⟨le_rfl, hst⟩, by simp⟩
  have hbdd : BddAbove S := ⟨t, fun _ hu ↦ hu.1.2⟩
  set c := sSup S
  have hsc : s ≤ c := le_csSup hbdd hsS
  have hct : c ≤ t := csSup_le ⟨s, hsS⟩ fun _ hu ↦ hu.1.2
  obtain ⟨ε, hε, hloc⟩ := hγ c
  obtain ⟨t₀, ht₀S, ht₀_gt⟩ := exists_lt_of_lt_csSup ⟨s, hsS⟩ (sub_lt_self c hε)
  have ht₀_le : t₀ ≤ c := le_csSup hbdd ht₀S
  set t₁ := min t (c + ε)
  have hc_le_t₁ : c ≤ t₁ := le_min hct (by linarith)
  have hd₀₁ : dist (γ t₀) (γ t₁) = t₁ - t₀ := by
    rw [hloc t₀ ⟨ht₀_gt.le, by linarith⟩ t₁ ⟨by linarith, min_le_right _ _⟩,
      abs_of_nonpos (sub_nonpos.2 (ht₀_le.trans hc_le_t₁)), neg_sub]
  have ht₁S : t₁ ∈ S :=
    ⟨⟨hsc.trans hc_le_t₁, min_le_left _ _⟩, by linarith [dist_triangle (γ s) (γ t₀) (γ t₁), ht₀S.2]⟩
  have ht₁_le_c : t₁ ≤ c := le_csSup hbdd ht₁S
  have hmin_eq : t₁ = t := min_eq_left (by by_contra! hgt; linarith [min_eq_right hgt.le])
  exact (hmin_eq ▸ ht₁S).2

theorem IsLocalGeodesic.lipschitzWith_one {γ : ℝ → X} (hγ : IsLocalGeodesic γ) :
    LipschitzWith 1 γ :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by simpa [Real.dist_eq] using hγ.dist_le s t

/-- Cartan–Hadamard local-to-global geodesic theorem: in a $\mathrm{CAT}(0)$ pseudometric space,
every local unit-speed geodesic is a global isometric line. -/
theorem IsLocalGeodesic.isIsometricLine [TauCeti.IsCATZeroSpace X] {γ : ℝ → X}
    (hγ : IsLocalGeodesic γ) : IsIsometricLine γ := by
  rw [isIsometricLine_iff]
  intro s t
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm]; exact this t s (le_of_not_ge hst)
  rw [abs_of_nonpos (sub_nonpos.2 hst), neg_sub]
  set T : Set ℝ := {u ∈ Icc s t | dist (γ s) (γ u) = u - s}
  have hsT : s ∈ T := ⟨⟨le_rfl, hst⟩, by simp⟩
  have hbdd : BddAbove T := ⟨t, fun _ hu ↦ hu.1.2⟩
  set c := sSup T
  have hsc : s ≤ c := le_csSup hbdd hsT
  have hct : c ≤ t := csSup_le ⟨s, hsT⟩ fun _ hu ↦ hu.1.2
  have hc_dist : dist (γ s) (γ c) = c - s := by
    refine le_antisymm
      (by simpa [abs_of_nonpos (sub_nonpos.2 hsc), neg_sub] using hγ.dist_le s c) ?_
    by_contra! hlt
    obtain ⟨u, huT, hu_gt⟩ :=
      exists_lt_of_lt_csSup ⟨s, hsT⟩ (sub_lt_self c (half_pos (sub_pos.2 hlt)))
    have hu_le : u ≤ c := le_csSup hbdd huT
    have huc : dist (γ c) (γ u) ≤ c - u := by
      simpa [abs_of_nonneg (sub_nonneg.2 hu_le)] using hγ.dist_le c u
    linarith [dist_triangle (γ s) (γ c) (γ u), huT.2]
  rcases hct.eq_or_lt with hct_eq | hct_lt
  · exact hct_eq ▸ hc_dist
  exfalso
  obtain ⟨ε, hε, hloc⟩ := hγ c
  rcases hsc.eq_or_lt with hsc_eq | hsc_lt
  · set u₁ := min t (c + ε)
    have hcu₁ : c < u₁ := lt_min hct_lt (by linarith)
    have hu₁T : u₁ ∈ T := ⟨⟨hsc.trans hcu₁.le, min_le_left _ _⟩, by
      rw [hsc_eq, hloc c ⟨by linarith, by linarith⟩ u₁ ⟨by linarith, min_le_right _ _⟩,
        abs_of_nonpos (sub_nonpos.2 hcu₁.le), neg_sub]⟩
    linarith [le_csSup hbdd hu₁T]
  · set L := c - s
    have hL : 0 < L := sub_pos.2 hsc_lt
    set δ := min (L / 2) (min (t - c) ε)
    have hδ : 0 < δ := lt_min (half_pos hL) (lt_min (sub_pos.2 hct_lt) hε)
    have hδ_eps : δ ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
    have hδ_L : δ ≤ L / 2 := min_le_left _ _
    have hδ_tc : δ ≤ t - c := (min_le_right _ _).trans (min_le_left _ _)
    have hd_ends : dist (γ (c - δ)) (γ (c + δ)) = 2 * δ := by
      rw [hloc (c - δ) ⟨by linarith, by linarith⟩ (c + δ) ⟨by linarith, by linarith⟩,
        show c - δ - (c + δ) = -(2 * δ) by ring, abs_neg, abs_of_pos (by positivity)]
    have hd_left : dist (γ (c - δ)) (γ c) = dist (γ (c - δ)) (γ (c + δ)) / 2 := by
      rw [hd_ends, hloc (c - δ) ⟨by linarith, by linarith⟩ c ⟨by linarith, by linarith⟩,
        show c - δ - c = -δ by ring, abs_neg, abs_of_pos hδ]; ring
    have hd_right : dist (γ c) (γ (c + δ)) = dist (γ (c - δ)) (γ (c + δ)) / 2 := by
      rw [hd_ends, hloc c ⟨by linarith, by linarith⟩ (c + δ) ⟨by linarith, by linarith⟩,
        show c - (c + δ) = -δ by ring, abs_neg, abs_of_pos hδ]; ring
    have hcn := TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half hd_left hd_right (γ s)
    have hprev : dist (γ s) (γ (c - δ)) ≤ L - δ := by
      have h1 := hγ.dist_le s (c - δ)
      rwa [show s - (c - δ) = -(L - δ) by simp only [L]; ring, abs_neg,
        abs_of_nonneg (by linarith)] at h1
    have hprev_sq : dist (γ s) (γ (c - δ)) ^ 2 ≤ (L - δ) ^ 2 := by
      nlinarith [dist_nonneg (x := γ s) (y := γ (c - δ))]
    rw [hc_dist, hd_ends] at hcn
    have hnext_ge : L + δ ≤ dist (γ s) (γ (c + δ)) := by
      have hsq : (L + δ) ^ 2 ≤ dist (γ s) (γ (c + δ)) ^ 2 := by nlinarith
      nlinarith [dist_nonneg (x := γ s) (y := γ (c + δ))]
    have hnext_le : dist (γ s) (γ (c + δ)) ≤ L + δ := by
      have h1 := hγ.dist_le s (c + δ)
      rwa [show s - (c + δ) = -(L + δ) by simp only [L]; ring, abs_neg,
        abs_of_pos (by positivity)] at h1
    have hcδT : c + δ ∈ T := ⟨⟨by linarith, by linarith⟩, by
      have heq : dist (γ s) (γ (c + δ)) = L + δ := le_antisymm hnext_le hnext_ge
      linarith⟩
    linarith [le_csSup hbdd hcδT]

@[simp, grind =]
theorem isLocalGeodesic_iff_isIsometricLine [TauCeti.IsCATZeroSpace X] {γ : ℝ → X} :
    IsLocalGeodesic γ ↔ IsIsometricLine γ :=
  ⟨IsLocalGeodesic.isIsometricLine, IsIsometricLine.isLocalGeodesic⟩

end GeodesicCompletenessPseudo

section GeodesicCompletenessMetric

/-- A pseudometric space is geodesically complete if every isometric map from $[a, b] \subseteq
\mathbb{R}$ ($a \le b$) extends to a local unit-speed geodesic on $\mathbb{R}$. -/
def IsGeodesicallyComplete (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ ⦃a b : ℝ⦄, a ≤ b → ∀ ⦃γ : ℝ → X⦄,
    (∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b, dist (γ s₁) (γ s₂) = |s₁ - s₂|) →
    ∃ σ : ℝ → X, IsLocalGeodesic σ ∧ EqOn σ γ (Icc a b)

theorem isGeodesicallyComplete_def (X : Type*) [PseudoMetricSpace X] :
    IsGeodesicallyComplete X =
      (∀ ⦃a b : ℝ⦄, a ≤ b → ∀ ⦃γ : ℝ → X⦄,
        (∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b, dist (γ s₁) (γ s₂) = |s₁ - s₂|) →
        ∃ σ : ℝ → X, IsLocalGeodesic σ ∧ EqOn σ γ (Icc a b)) :=
  rfl

@[grind =]
theorem isGeodesicallyComplete_iff {X : Type*} [PseudoMetricSpace X] :
    IsGeodesicallyComplete X ↔
      ∀ ⦃a b : ℝ⦄, a ≤ b → ∀ ⦃γ : ℝ → X⦄,
        (∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b, dist (γ s₁) (γ s₂) = |s₁ - s₂|) →
        ∃ σ : ℝ → X, IsLocalGeodesic σ ∧ EqOn σ γ (Icc a b) :=
  Iff.rfl

theorem IsGeodesicallyComplete.exists_isIsometricLine_through {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsCATZeroSpace X] (hgc : IsGeodesicallyComplete X) (x : X) :
    ∃ σ : ℝ → X, IsIsometricLine σ ∧ σ 0 = x := by
  obtain ⟨σ, hσ, heq⟩ := hgc (le_rfl : (0 : ℝ) ≤ 0) (γ := fun _ ↦ x) fun s₁ hs₁ s₂ hs₂ ↦ by
    obtain rfl : s₁ = 0 := le_antisymm hs₁.2 hs₁.1
    obtain rfl : s₂ = 0 := le_antisymm hs₂.2 hs₂.1; simp
  exact ⟨σ, hσ.isIsometricLine, heq ⟨le_rfl, le_rfl⟩⟩

theorem IsGeodesicallyComplete.exists_isIsometricLine_of_ne {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] (hgc : IsGeodesicallyComplete X) {x y : X} (hxy : x ≠ y) :
    ∃ σ : ℝ → X, IsIsometricLine σ ∧ σ 0 = x ∧ σ (dist x y) = y := by
  set L := dist x y
  have hL : 0 < L := dist_pos.2 hxy
  let γ₀ : ℝ → X := fun s ↦ TauCeti.catZeroGeodesic x y (s / L)
  have hγ₀ : ∀ s₁ ∈ Icc 0 L, ∀ s₂ ∈ Icc 0 L, dist (γ₀ s₁) (γ₀ s₂) = |s₁ - s₂| := fun s₁ hs₁ s₂ hs₂ ↦
    by rw [(TauCeti.isGeodesicSegment_catZeroGeodesic x y).dist_eq _
          ⟨div_nonneg hs₁.1 hL.le, (div_le_one hL).2 hs₁.2⟩ _
          ⟨div_nonneg hs₂.1 hL.le, (div_le_one hL).2 hs₂.2⟩,
        ← sub_div, abs_div, abs_of_pos hL, div_mul_cancel₀ _ hL.ne']
  obtain ⟨σ, hσ_loc, hσ_eq⟩ := hgc hL.le hγ₀
  refine ⟨σ, hσ_loc.isIsometricLine, ?_, ?_⟩
  · rw [hσ_eq ⟨le_rfl, hL.le⟩]; simp [γ₀]
  · rw [hσ_eq ⟨hL.le, le_rfl⟩]; simp [γ₀, div_self hL.ne']

/-- Segment extension in a geodesically complete $\mathrm{CAT}(0)$ metric space: for $x \ne y$ and
$R \ge d(x, y)$, there exists $z \in X$ with $d(x, z) = R$ and $[x, z](d(x, y) / R) = y$. -/
theorem IsGeodesicallyComplete.exists_catZeroGeodesic_eq_of_le {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] (hgc : IsGeodesicallyComplete X) {x y : X} (hxy : x ≠ y)
    {R : ℝ} (hR : dist x y ≤ R) :
    ∃ z : X, dist x z = R ∧ TauCeti.catZeroGeodesic x z (dist x y / R) = y := by
  have hL : 0 < dist x y := dist_pos.2 hxy
  have hR_pos : 0 < R := hL.trans_le hR
  obtain ⟨σ, hσ_line, hσ0, hσL⟩ := hgc.exists_isIsometricLine_of_ne hxy
  refine ⟨σ R, ?_, ?_⟩
  · rw [← hσ0, isIsometricLine_iff.1 hσ_line 0 R, zero_sub, abs_neg, abs_of_pos hR_pos]
  · have hseg : TauCeti.IsGeodesicSegment (fun u ↦ σ (AffineMap.lineMap 0 R u)) x (σ R) := by
      simpa only [hσ0] using hσ_line.isGeodesicSegment_comp_lineMap 0 R
    have ht : dist x y / R ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hL.le hR_pos.le, (div_le_one hR_pos).2 hR⟩
    rw [← hseg.eq_catZeroGeodesic ht, AffineMap.lineMap_apply_ring', sub_zero, add_zero,
      div_mul_cancel₀ _ hR_pos.ne', hσL]

theorem isLocalGeodesic_id : IsLocalGeodesic (id : ℝ → ℝ) := isIsometricLine_id.isLocalGeodesic

theorem not_isLocalGeodesic_abs : ¬ IsLocalGeodesic (abs : ℝ → ℝ) :=
  fun h ↦ not_isIsometricLine_abs h.isIsometricLine

/-- The Euclidean line $\mathbb{R}$ is geodesically complete (positive witness). -/
theorem isGeodesicallyComplete_real : IsGeodesicallyComplete ℝ := by
  intro a b hab γ hγ
  rcases hab.eq_or_lt with rfl | hab_lt
  · refine ⟨fun t ↦ γ a + (t - a), IsIsometricLine.isLocalGeodesic ?_, fun s hs ↦ ?_⟩
    · rw [isIsometricLine_iff]; intro s₁ s₂; rw [Real.dist_eq]; ring_nf
    · obtain rfl : s = a := le_antisymm hs.2 hs.1; ring
  · have hba : 0 < b - a := sub_pos.2 hab_lt
    have hd_ab : |γ b - γ a| = b - a := by
      simpa [Real.dist_eq, abs_of_pos hba] using hγ b ⟨hab, le_rfl⟩ a ⟨le_rfl, hab⟩
    let σ : ℝ → ℝ := fun t ↦ γ a + (γ b - γ a) / (b - a) * (t - a)
    have hσ_line : IsIsometricLine σ := by
      rw [isIsometricLine_iff]; intro s₁ s₂; dsimp only [σ]
      rw [Real.dist_eq, show γ a + (γ b - γ a) / (b - a) * (s₁ - a) -
          (γ a + (γ b - γ a) / (b - a) * (s₂ - a)) = (γ b - γ a) / (b - a) * (s₁ - s₂) by ring,
        abs_mul, abs_div, hd_ab, abs_of_pos hba, div_self hba.ne', one_mul]
    refine ⟨σ, hσ_line.isLocalGeodesic, fun s hs ↦ ?_⟩
    have hu_sq : (γ s - γ a) ^ 2 = (s - a) ^ 2 := by
      have h := congrArg (· ^ 2) (hγ s hs a ⟨le_rfl, hab⟩)
      rwa [Real.dist_eq, sq_abs, sq_abs] at h
    have hv_sq : (γ b - γ s) ^ 2 = (b - s) ^ 2 := by
      have h := congrArg (· ^ 2) (hγ b ⟨hab, le_rfl⟩ s hs)
      rwa [Real.dist_eq, sq_abs, sq_abs] at h
    have huv_sq : (γ b - γ a) ^ 2 = (b - a) ^ 2 := by
      have h := congrArg (· ^ 2) hd_ab; rwa [sq_abs] at h
    have hrel : (γ b - γ a) * (s - a) = (γ s - γ a) * (b - a) := by
      have h0 : ((γ s - γ a) * (b - a) - (γ b - γ a) * (s - a)) ^ 2 ≤ 0 := by nlinarith
      linarith [sq_eq_zero_iff.1 (le_antisymm h0 (sq_nonneg _))]
    dsimp only [σ]
    rw [div_mul_eq_mul_div, hrel, mul_div_cancel_right₀ _ hba.ne']; ring

instance instNontrivialIccZeroOne : Nontrivial (Icc (0 : ℝ) 1) :=
  ⟨⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩

/-- The compact interval $[0, 1] \subseteq \mathbb{R}$ is not geodesically complete (negative
witness on a nontrivial carrier). -/
theorem not_isGeodesicallyComplete_Icc_zero_one : ¬ IsGeodesicallyComplete (Icc (0 : ℝ) 1) := by
  intro hgc
  let γ : ℝ → Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one
  have hγ : ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1, dist (γ s₁) (γ s₂) = |s₁ - s₂| :=
    fun s₁ hs₁ s₂ hs₂ ↦ by simp only [γ, Subtype.dist_eq, projIcc_of_mem zero_le_one hs₁,
      projIcc_of_mem zero_le_one hs₂, Real.dist_eq]
  obtain ⟨σ, hσ, heq⟩ := hgc zero_le_one hγ
  obtain ⟨ε, hε, hloc⟩ := hσ 1
  set δ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  have hδ_le_one : δ ≤ 1 := min_le_right _ _
  have hδ_le_eps : δ ≤ ε := min_le_left _ _
  have hσ_sub : (σ (1 - δ) : ℝ) = 1 - δ := by
    rw [heq ⟨by linarith, by linarith⟩]
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩)
  have hσ_one : (σ 1 : ℝ) = 1 := by
    rw [heq ⟨zero_le_one, le_rfl⟩]; exact congrArg Subtype.val (projIcc_right zero_le_one)
  have hd₁ : dist (σ 1) (σ (1 + δ)) = δ := by
    rw [hloc 1 ⟨by linarith, by linarith⟩ (1 + δ) ⟨by linarith, by linarith⟩,
      show 1 - (1 + δ) = -δ by ring, abs_neg, abs_of_pos hδ]
  rw [Subtype.dist_eq, hσ_one, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (σ (1 +
      δ)).property.2)] at hd₁
  have h_eq : σ (1 - δ) = σ (1 + δ) := Subtype.ext (by linarith)
  have hd₂ := hloc (1 - δ) ⟨by linarith, by linarith⟩ (1 + δ) ⟨by linarith, by linarith⟩
  rw [h_eq, dist_self, show 1 - δ - (1 + δ) = -(2 * δ) by ring, abs_neg,
    abs_of_pos (by positivity)] at hd₂
  linarith

end GeodesicCompletenessMetric

/-! ### 2. Geodesic Contraction Maps and Geodesic Radial Flow in $\mathrm{CAT}(0)$ Spaces -/

section ContractionAndRadialFlow

variable {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]

private lemma catZeroGeodesic_of_nonpos (x y : X) {t : ℝ} (ht : t ≤ 0) :
    TauCeti.catZeroGeodesic x y t = x := by
  rw [TauCeti.catZeroGeodesic_def, projIcc_of_le_left zero_le_one ht,
    ← projIcc_left zero_le_one, ← TauCeti.catZeroGeodesic_def, TauCeti.catZeroGeodesic_zero]

/-- Radial geodesic contraction toward basepoint $o \in X$ at radius $r \in \mathbb{R}$. -/
noncomputable def catZeroContract (o : X) (r : ℝ) (x : X) : X :=
  TauCeti.catZeroGeodesic o x (if dist o x ≤ r then 1 else r / dist o x)

theorem catZeroContract_def (o : X) (r : ℝ) (x : X) :
    catZeroContract o r x =
      TauCeti.catZeroGeodesic o x (if dist o x ≤ r then 1 else r / dist o x) :=
  rfl

theorem catZeroContract_eq_base_of_nonpos (o : X) {r : ℝ} (hr : r ≤ 0) (x : X) :
    catZeroContract o r x = o := by
  rw [catZeroContract_def]
  split_ifs with h
  · obtain rfl : o = x := dist_le_zero.1 (h.trans hr); exact TauCeti.catZeroGeodesic_self o 1
  · exact catZeroGeodesic_of_nonpos o x (div_nonpos_of_nonpos_of_nonneg hr dist_nonneg)

@[simp, grind =]
theorem catZeroContract_zero (o x : X) : catZeroContract o 0 x = o :=
  catZeroContract_eq_base_of_nonpos o le_rfl x

theorem catZeroContract_of_dist_le {o x : X} {r : ℝ} (hx : dist o x ≤ r) :
    catZeroContract o r x = x := by
  simp only [catZeroContract_def, hx, ↓reduceIte, TauCeti.catZeroGeodesic_one]

@[simp, grind =]
theorem catZeroContract_self (o : X) (r : ℝ) : catZeroContract o r o = o := by
  rw [catZeroContract_def, TauCeti.catZeroGeodesic_self]

theorem catZeroContract_eq_self {o x : X} {r : ℝ} (hx : x ∈ closedBall o r) :
    catZeroContract o r x = x :=
  catZeroContract_of_dist_le (mem_closedBall'.1 hx)

@[simp, grind =]
theorem dist_catZeroContract {o : X} {r : ℝ} (hr : 0 ≤ r) (x : X) :
    dist o (catZeroContract o r x) = min (dist o x) r := by
  rw [catZeroContract_def]
  split_ifs with h
  · rw [TauCeti.catZeroGeodesic_one, min_eq_left h]
  · push Not at h
    have hd_pos : 0 < dist o x := hr.trans_lt h
    have ht : r / dist o x ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr hd_pos.le, (div_le_one hd_pos).2 h.le⟩
    rw [(TauCeti.isGeodesicSegment_catZeroGeodesic o x).dist_source_apply ht,
      div_mul_cancel₀ _ hd_pos.ne', min_eq_right h.le]

theorem dist_catZeroContract_right {o : X} {r : ℝ} (hr : 0 ≤ r) (x : X) :
    dist (catZeroContract o r x) x = dist o x - min (dist o x) r := by
  rw [catZeroContract_def]
  split_ifs with h
  · rw [TauCeti.catZeroGeodesic_one, min_eq_left h, dist_self, sub_self]
  · push Not at h
    have hd_pos : 0 < dist o x := hr.trans_lt h
    have ht : r / dist o x ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr hd_pos.le, (div_le_one hd_pos).2 h.le⟩
    rw [(TauCeti.isGeodesicSegment_catZeroGeodesic o x).dist_apply_target ht, min_eq_right h.le]
    have hne : dist o x ≠ 0 := hd_pos.ne'; field_simp

theorem catZeroContract_mem_closedBall {o : X} {r : ℝ} (hr : 0 ≤ r) (x : X) :
    catZeroContract o r x ∈ closedBall o r := by
  rw [mem_closedBall', dist_catZeroContract hr]; exact min_le_right _ _

theorem catZeroContract_eq_self_iff {o x : X} {r : ℝ} (hr : 0 ≤ r) :
    catZeroContract o r x = x ↔ x ∈ closedBall o r :=
  ⟨fun h ↦ h ▸ catZeroContract_mem_closedBall hr x, catZeroContract_eq_self⟩

theorem catZeroContract_mem_sphere {o x : X} {r : ℝ} (hr : 0 ≤ r) (hx : r ≤ dist o x) :
    catZeroContract o r x ∈ sphere o r := by
  rw [mem_sphere, dist_comm, dist_catZeroContract hr, min_eq_right hx]

/-- Semigroup composition law for radial contractions when $r_1 \le r_2$. -/
theorem catZeroContract_comp (o : X) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) (x : X) :
    catZeroContract o r₁ (catZeroContract o r₂ x) = catZeroContract o r₁ x := by
  rcases le_or_gt r₁ 0 with hr₁ | hr₁
  · rw [catZeroContract_eq_base_of_nonpos o hr₁, catZeroContract_eq_base_of_nonpos o hr₁]
  · have hr₂ : 0 < r₂ := hr₁.trans_le h
    by_cases hx₂ : dist o x ≤ r₂
    · rw [catZeroContract_of_dist_le hx₂]
    · push Not at hx₂
      rcases h.eq_or_lt with rfl | hlt
      · exact catZeroContract_eq_self (catZeroContract_mem_closedBall hr₁.le x)
      · set y := catZeroContract o r₂ x
        have hy_dist : dist o y = r₂ := by
          dsimp only [y]; rw [dist_catZeroContract hr₂.le, min_eq_right hx₂.le]
        have hy_def : y = TauCeti.catZeroGeodesic o x (r₂ / dist o x) := by
          simp only [y, catZeroContract_def, not_le.2 hx₂, ↓reduceIte]
        have hd_pos : 0 < dist o x := hr₂.trans hx₂
        have ht₂ : r₂ / dist o x ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hr₂.le hd_pos.le, (div_le_one hd_pos).2 hx₂.le⟩
        have hseg : TauCeti.IsGeodesicSegment
            (fun u ↦ TauCeti.catZeroGeodesic o x (AffineMap.lineMap 0 (r₂ / dist o x) u))
            o y := by
          simpa only [TauCeti.catZeroGeodesic_zero, hy_def] using
            (TauCeti.isGeodesicSegment_catZeroGeodesic o x).comp_lineMap
              (left_mem_Icc.2 zero_le_one) ht₂
        have hu : r₁ / r₂ ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hr₁.le hr₂.le, (div_le_one hr₂).2 hlt.le⟩
        have hny : ¬ dist o y ≤ r₁ := by linarith
        have hnx : ¬ dist o x ≤ r₁ := by linarith
        simp only [catZeroContract_def, hny, hnx, ↓reduceIte]
        rw [hy_dist, ← hseg.eq_catZeroGeodesic hu, AffineMap.lineMap_apply_ring', sub_zero,
          add_zero, div_mul_div_cancel₀ hr₂.ne']

@[simp, grind =]
theorem catZeroContract_idem (o : X) (r : ℝ) (x : X) :
    catZeroContract o r (catZeroContract o r x) = catZeroContract o r x :=
  catZeroContract_comp o le_rfl x

private lemma dist_catZeroContract_le_of_mem_closedBall {o : X} {r : ℝ} (hr : 0 ≤ r) (x : X)
    {z : X} (hz : z ∈ closedBall o r) :
    dist x (catZeroContract o r x) ≤ dist x z := by
  rw [dist_comm x (catZeroContract o r x), dist_catZeroContract_right hr]
  rw [mem_closedBall'] at hz
  by_cases h : dist o x ≤ r
  · rw [min_eq_left h, sub_self]; exact dist_nonneg
  · rw [min_eq_right (le_of_not_ge h)]
    have htri := dist_triangle o z x; rw [dist_comm z x] at htri; linarith

/-- Obtuse-angle quadratic inequality for `catZeroContract` onto $\overline{B}(o, r)$
($r \ge 0$). -/
theorem dist_catZeroContract_sq_add_dist_sq_le (o : X) {r : ℝ} (hr : 0 ≤ r) (x : X) {z : X}
    (hz : z ∈ closedBall o r) :
    dist x (catZeroContract o r x) ^ 2 + dist (catZeroContract o r x) z ^ 2 ≤ dist x z ^ 2 := by
  set p := catZeroContract o r x
  have hp_mem : p ∈ closedBall o r := catZeroContract_mem_closedBall hr x
  by_contra! hlt
  set b := dist p z ^ 2
  rcases (sq_nonneg (dist p z)).eq_or_lt with hb0 | hb_pos
  · have hle := dist_catZeroContract_le_of_mem_closedBall hr x hz
    have hsq : dist x p ^ 2 ≤ dist x z ^ 2 := by nlinarith [dist_nonneg (x := x) (y := p)]
    linarith
  set δ := dist x p ^ 2 + b - dist x z ^ 2
  have hδ : 0 < δ := sub_pos.2 hlt
  set t := min (1 / 2) (δ / (2 * b))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
  let γ := TauCeti.catZeroGeodesic p z
  have hγ : TauCeti.IsGeodesicSegment γ p z := TauCeti.isGeodesicSegment_catZeroGeodesic p z
  have hγt : γ t ∈ closedBall o r :=
    isGeodesicallyConvex_iff.1 (isGeodesicallyConvex_closedBall o r) hγ hp_mem hz t htI
  have hxp_le : dist x p ^ 2 ≤ dist x (γ t) ^ 2 := by
    have hle := dist_catZeroContract_le_of_mem_closedBall hr x hγt
    nlinarith [dist_nonneg (x := x) (y := p)]
  have hcmp := hγ.dist_sq_le x htI
  have hstep : dist x p ^ 2 + (1 - t) * b ≤ dist x z ^ 2 :=
    le_of_mul_le_mul_left (by linarith : t * (dist x p ^ 2 + (1 - t) * b) ≤ t * dist x z ^ 2) ht0
  have hb_ne : b ≠ 0 := hb_pos.ne'
  have ht_mul : t * b ≤ δ / 2 := by
    calc
      t * b ≤ (δ / (2 * b)) * b := mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ = δ / 2 := by
        rw [div_mul_eq_mul_div, mul_comm 2 b, ← div_div, mul_div_cancel_right₀ _ hb_ne]
  linarith

/-- Radial geodesic contraction `catZeroContract o r` is $1$-Lipschitz without completeness. -/
theorem lipschitzWith_one_catZeroContract (o : X) (r : ℝ) :
    LipschitzWith 1 (catZeroContract o r) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul]
  rcases le_or_gt r 0 with hr | hr
  · rw [catZeroContract_eq_base_of_nonpos o hr, catZeroContract_eq_base_of_nonpos o hr, dist_self]
    exact dist_nonneg
  · set p := catZeroContract o r x; set q := catZeroContract o r y
    have h1 : dist x p ^ 2 + dist p q ^ 2 ≤ dist x q ^ 2 :=
      dist_catZeroContract_sq_add_dist_sq_le o hr.le x (catZeroContract_mem_closedBall hr.le y)
    have h2 : dist y q ^ 2 + dist q p ^ 2 ≤ dist y p ^ 2 :=
      dist_catZeroContract_sq_add_dist_sq_le o hr.le y (catZeroContract_mem_closedBall hr.le x)
    have h3 := TauCeti.IsCATZeroSpace.dist_sq_add_dist_sq_le x y q p
    rw [dist_comm q p] at h2 h3
    rw [dist_comm p x] at h3
    nlinarith [dist_nonneg (x := p) (y := q), dist_nonneg (x := x) (y := y)]

@[continuity, fun_prop]
theorem continuous_catZeroContract (o : X) (r : ℝ) : Continuous (catZeroContract o r) :=
  (lipschitzWith_one_catZeroContract o r).continuous

theorem catZeroContract_eq_catZeroProj [CompleteSpace X] (o : X) {r : ℝ} (hr : 0 ≤ r) (x : X) :
    catZeroContract o r x =
      catZeroProj (nonempty_closedBall.2 hr) isClosed_closedBall.isComplete
        (isGeodesicallyConvex_closedBall o r) x :=
  eq_catZeroProj_of_dist_le (nonempty_closedBall.2 hr) isClosed_closedBall.isComplete
    (isGeodesicallyConvex_closedBall o r) (catZeroContract_mem_closedBall hr x)
    (fun _ hc ↦ dist_catZeroContract_le_of_mem_closedBall hr x hc)

/-- Subtype-restricted radial contraction map $S(o, r_2) \to S(o, r_1)$ for $0 \le r_1 \le r_2$. -/
noncomputable def catZeroSphereBond (o : X) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂)
    (x : sphere o r₂) : sphere o r₁ :=
  ⟨catZeroContract o r₁ x.val, catZeroContract_mem_sphere hr₁ <| by
    have hx : dist o x.val = r₂ := by rw [dist_comm, mem_sphere.1 x.property]
    exact h.trans_eq hx.symm⟩

@[simp, grind =]
theorem catZeroSphereBond_coe (o : X) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂)
    (x : sphere o r₂) : (catZeroSphereBond o hr₁ h x).val = catZeroContract o r₁ x.val := rfl

@[simp, grind =]
theorem catZeroSphereBond_id (o : X) {r : ℝ} (hr : 0 ≤ r) (x : sphere o r) :
    catZeroSphereBond o hr le_rfl x = x :=
  Subtype.ext (catZeroContract_eq_self (sphere_subset_closedBall x.property))

theorem catZeroSphereBond_comp (o : X) {r₁ r₂ r₃ : ℝ} (hr₁ : 0 ≤ r₁) (h₁₂ : r₁ ≤ r₂)
    (h₂₃ : r₂ ≤ r₃) (x : sphere o r₃) :
    catZeroSphereBond o hr₁ (h₁₂.trans h₂₃) x =
      catZeroSphereBond o hr₁ h₁₂ (catZeroSphereBond o (hr₁.trans h₁₂) h₂₃ x) :=
  Subtype.ext (catZeroContract_comp o h₁₂ x.val).symm

@[continuity, fun_prop]
theorem continuous_catZeroSphereBond (o : X) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) :
    Continuous (catZeroSphereBond o hr₁ h) :=
  ((continuous_catZeroContract o r₁).comp continuous_subtypeVal).subtype_mk _

theorem surjOn_catZeroContract_sphere (hgc : IsGeodesicallyComplete X) (o : X) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (h₁₂ : r₁ ≤ r₂) :
    SurjOn (catZeroContract o r₁) (sphere o r₂) (sphere o r₁) := by
  intro y hy
  have hy_dist : dist o y = r₁ := by rw [dist_comm, mem_sphere.1 hy]
  rcases hr₁.eq_or_lt with rfl | hr₁_pos
  · obtain rfl : o = y := dist_eq_zero.1 hy_dist
    obtain ⟨σ, hσ, hσ0⟩ := hgc.exists_isIsometricLine_through o
    refine ⟨σ r₂, ?_, catZeroContract_zero o (σ r₂)⟩
    rw [mem_sphere, ← hσ0, isIsometricLine_iff.1 hσ r₂ 0, sub_zero, abs_of_nonneg h₁₂]
  · have hoy : o ≠ y := fun h ↦ hr₁_pos.ne' (by simp [h] at hy_dist; exact hy_dist.symm)
    obtain ⟨z, hdz, hgeo⟩ := hgc.exists_catZeroGeodesic_eq_of_le hoy (hy_dist ▸ h₁₂)
    refine ⟨z, by rwa [mem_sphere, dist_comm], ?_⟩
    rcases h₁₂.eq_or_lt with rfl | hlt
    · rw [catZeroContract_of_dist_le hdz.le]
      have h1 : TauCeti.catZeroGeodesic o z 1 = y := by
        simpa [hy_dist, hdz, div_self hr₁_pos.ne'] using hgeo
      rwa [TauCeti.catZeroGeodesic_one] at h1
    · have hnr : ¬ r₂ ≤ r₁ := not_le.2 hlt
      simp only [catZeroContract_def, hdz, hnr, ↓reduceIte]
      rwa [← hy_dist]

/-- Subtype-level surjectivity of radial contraction between concentric spheres under geodesic
completeness. -/
theorem surjective_catZeroContract_sphere (hgc : IsGeodesicallyComplete X) (o : X) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (h₁₂ : r₁ ≤ r₂) :
    Function.Surjective (catZeroSphereBond o hr₁ h₁₂) := fun y ↦
  let ⟨z, hz, hzy⟩ := surjOn_catZeroContract_sphere hgc o hr₁ h₁₂ y.property
  ⟨⟨z, hz⟩, Subtype.ext hzy⟩

/-- Geodesic radial flow $\Phi_o(t, x) = [x, o](t)$ contracting $X$ toward basepoint $o$. -/
noncomputable def catZeroRadialFlow (o : X) (t : ℝ) (x : X) : X :=
  TauCeti.catZeroGeodesic x o t

theorem catZeroRadialFlow_def (o : X) (t : ℝ) (x : X) :
    catZeroRadialFlow o t x = TauCeti.catZeroGeodesic x o t := rfl

@[simp, grind =]
theorem catZeroRadialFlow_zero (o x : X) : catZeroRadialFlow o 0 x = x :=
  TauCeti.catZeroGeodesic_zero x o

@[simp, grind =]
theorem catZeroRadialFlow_one (o x : X) : catZeroRadialFlow o 1 x = o :=
  TauCeti.catZeroGeodesic_one x o

@[simp, grind =]
theorem catZeroRadialFlow_self (o : X) (t : ℝ) : catZeroRadialFlow o t o = o :=
  TauCeti.catZeroGeodesic_self o t

@[continuity, fun_prop]
theorem continuous_catZeroRadialFlow (o : X) :
    Continuous (fun p : ℝ × X ↦ catZeroRadialFlow o p.1 p.2) :=
  TauCeti.continuous_catZeroGeodesic.comp
    (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))

theorem continuous_catZeroRadialFlow_unitInterval (o : X) :
    Continuous (fun p : unitInterval × X ↦ catZeroRadialFlow o (p.1 : ℝ) p.2) :=
  (continuous_catZeroRadialFlow o).comp
    ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)

theorem dist_self_catZeroRadialFlow (o x : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist x (catZeroRadialFlow o t x) = t * dist x o :=
  (TauCeti.isGeodesicSegment_catZeroGeodesic x o).dist_source_apply ht

theorem dist_catZeroRadialFlow_base (o x : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (catZeroRadialFlow o t x) o = (1 - t) * dist x o :=
  (TauCeti.isGeodesicSegment_catZeroGeodesic x o).dist_apply_target ht

theorem dist_catZeroRadialFlow_time (o x : X) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (catZeroRadialFlow o s x) (catZeroRadialFlow o t x) = |s - t| * dist x o :=
  (TauCeti.isGeodesicSegment_catZeroGeodesic x o).dist_eq s hs t ht

theorem dist_catZeroRadialFlow_le (o : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x y : X) :
    dist (catZeroRadialFlow o t x) (catZeroRadialFlow o t y) ≤ (1 - t) * dist x y := by
  rw [catZeroRadialFlow_def, catZeroRadialFlow_def]
  simpa only [dist_self, mul_zero, add_zero] using
    (TauCeti.isGeodesicSegment_catZeroGeodesic x o).dist_le_add
      (TauCeti.isGeodesicSegment_catZeroGeodesic y o) ht

/-- Closed-ball preservation along `catZeroRadialFlow`. -/
theorem catZeroRadialFlow_mem_closedBall {o c x : X} {R : ℝ} (t : ℝ)
    (hx : x ∈ closedBall c R) (ho : o ∈ closedBall c R) :
    catZeroRadialFlow o t x ∈ closedBall c R := by
  set u : ℝ := (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
  have hu : u ∈ Icc (0 : ℝ) 1 := (projIcc (0 : ℝ) 1 zero_le_one t).property
  have hclamp : catZeroRadialFlow o t x = TauCeti.catZeroGeodesic x o u := by
    rw [catZeroRadialFlow_def, TauCeti.catZeroGeodesic_def, TauCeti.catZeroGeodesic_def,
      projIcc_of_mem zero_le_one hu]
  rw [hclamp]
  exact isGeodesicallyConvex_iff.1 (isGeodesicallyConvex_closedBall c R)
    (TauCeti.isGeodesicSegment_catZeroGeodesic x o) hx ho u hu

/-- Strict open-ball preservation along `catZeroRadialFlow` for $t \in [0, 1)$. -/
theorem catZeroRadialFlow_mem_ball {o c x : X} {R : ℝ} (hx : x ∈ ball c R)
    (ho : o ∈ closedBall c R) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    catZeroRadialFlow o t x ∈ ball c R := by
  rw [catZeroRadialFlow_def, mem_ball, dist_comm]
  rw [mem_ball, dist_comm] at hx
  rw [mem_closedBall, dist_comm] at ho
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  have h1t : 0 < 1 - t := sub_pos.2 ht.2
  have hconv := (TauCeti.isGeodesicSegment_const c).dist_le_add
    (TauCeti.isGeodesicSegment_catZeroGeodesic x o) htI
  nlinarith [ht.1]

end ContractionAndRadialFlow

/-! ### 3. Ideal Boundary and Canonical Compactification via Inverse Limits -/

section BoundaryAndCompactification

/-- Ideal boundary $\partial_\infty(X, o) = \varprojlim_{r \in (0, \infty)} S(o, r)$ of a
$\mathrm{CAT}(0)$ metric space at basepoint $o$. -/
def CATZeroBoundary (X : Type*) [MetricSpace X] [TauCeti.IsCATZeroSpace X] (o : X) : Type _ :=
  Topology.DirectedInverseLimit (fun r : Ioi (0 : ℝ) ↦ sphere o r.val)
    (fun ⦃r₁ _⦄ h ↦ catZeroSphereBond o r₁.property.le h)

theorem catZeroBoundary_def (X : Type*) [MetricSpace X] [TauCeti.IsCATZeroSpace X] (o : X) :
    CATZeroBoundary X o =
      Topology.DirectedInverseLimit (fun r : Ioi (0 : ℝ) ↦ sphere o r.val)
        (fun ⦃r₁ _⦄ h ↦ catZeroSphereBond o r₁.property.le h) :=
  rfl

namespace CATZeroBoundary

variable {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X] {o : X}

noncomputable instance instTopologicalSpace : TopologicalSpace (CATZeroBoundary X o) :=
  Topology.DirectedInverseLimit.instTopologicalSpace

noncomputable instance instT2Space : T2Space (CATZeroBoundary X o) :=
  Topology.DirectedInverseLimit.instT2Space

noncomputable instance instCoeFun :
    CoeFun (CATZeroBoundary X o) (fun _ ↦ ∀ r : Ioi (0 : ℝ), sphere o r.val) :=
  Topology.DirectedInverseLimit.instCoeFun

@[ext]
theorem ext {ξ₁ ξ₂ : CATZeroBoundary X o} (h : ∀ r : Ioi (0 : ℝ), ξ₁ r = ξ₂ r) : ξ₁ = ξ₂ :=
  Topology.DirectedInverseLimit.ext h

/-- Coordinate projection from `CATZeroBoundary X o` onto the distance sphere of radius `r`. -/
def proj (r : Ioi (0 : ℝ)) (ξ : CATZeroBoundary X o) : sphere o r.val := ξ r

@[simp, grind =]
theorem proj_apply (r : Ioi (0 : ℝ)) (ξ : CATZeroBoundary X o) : proj r ξ = ξ r := rfl

@[continuity, fun_prop]
theorem continuous_proj (r : Ioi (0 : ℝ)) : Continuous (proj (X := X) (o := o) r) :=
  Topology.DirectedInverseLimit.continuous_proj r

theorem bond_val (ξ : CATZeroBoundary X o) {r₁ r₂ : Ioi (0 : ℝ)} (h : r₁ ≤ r₂) :
    catZeroContract o r₁.val (ξ r₂).val = (ξ r₁).val :=
  congrArg Subtype.val (ξ.property h)

@[simp, grind =]
theorem dist_proj (ξ : CATZeroBoundary X o) (r : Ioi (0 : ℝ)) : dist o (ξ r).val = r.val := by
  rw [dist_comm, mem_sphere.1 (ξ r).property]

/-- Canonical isometric ray $\rho_\xi : \mathbb{R} \to X$ associated to
$\xi \in \partial_\infty(X, o)$ (clamped to $o$ on $(-\infty, 0]$). -/
noncomputable def toIsometricRay (ξ : CATZeroBoundary X o) (t : ℝ) : X :=
  if ht : 0 < t then (ξ ⟨t, ht⟩).val else o

@[simp, grind =]
theorem toIsometricRay_zero (ξ : CATZeroBoundary X o) : ξ.toIsometricRay 0 = o := by
  simp [toIsometricRay]

theorem toIsometricRay_of_pos (ξ : CATZeroBoundary X o) {t : ℝ} (ht : 0 < t) :
    ξ.toIsometricRay t = (ξ ⟨t, ht⟩).val := by
  simp only [toIsometricRay, ht, ↓reduceDIte]

theorem isIsometricRay_toIsometricRay (ξ : CATZeroBoundary X o) :
    IsIsometricRay ξ.toIsometricRay := by
  suffices h : ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a ≤ b →
      dist (ξ.toIsometricRay a) (ξ.toIsometricRay b) = b - a by
    rw [isIsometricRay_iff]
    intro s hs t ht
    rcases le_total s t with hst | hts
    · rw [abs_of_nonpos (sub_nonpos.2 hst), neg_sub]; exact h hs ht hst
    · rw [dist_comm, abs_of_nonneg (sub_nonneg.2 hts)]; exact h ht hs hts
  intro s t hs ht hst
  rcases hs.eq_or_lt with rfl | hs_pos
  · rcases ht.eq_or_lt with rfl | ht_pos
    · simp
    · rw [ξ.toIsometricRay_zero, ξ.toIsometricRay_of_pos ht_pos, ξ.dist_proj ⟨t, ht_pos⟩]; simp
  · have ht_pos : 0 < t := hs_pos.trans_le hst
    let r₁ : Ioi (0 : ℝ) := ⟨s, hs_pos⟩
    let r₂ : Ioi (0 : ℝ) := ⟨t, ht_pos⟩
    have hbond : (ξ r₁).val = catZeroContract o s (ξ r₂).val := (ξ.bond_val (r₁ := r₁) hst).symm
    rw [ξ.toIsometricRay_of_pos hs_pos, ξ.toIsometricRay_of_pos ht_pos, hbond,
      dist_catZeroContract_right hs_pos.le, ξ.dist_proj r₂, min_eq_right hst]

/-- Coherent boundary thread induced by an isometric ray $\gamma$ starting at $o$. -/
noncomputable def ofIsometricRay {γ : ℝ → X} (hγ : IsIsometricRay γ) (h0 : γ 0 = o) :
    CATZeroBoundary X o :=
  ⟨fun r ↦ ⟨γ r.val, by
      rw [mem_sphere, ← h0, isIsometricRay_iff.1 hγ r.property.le le_rfl, sub_zero, abs_of_pos
          r.property]⟩,
    fun ⦃r₁ r₂⦄ h ↦ Subtype.ext <| by
      change catZeroContract o r₁.val (γ r₂.val) = γ r₁.val
      have hdr₂ : dist o (γ r₂.val) = r₂.val := by
        rw [← h0, isIsometricRay_iff.1 hγ le_rfl r₂.property.le, zero_sub, abs_neg, abs_of_pos
            r₂.property]
      rcases (Subtype.mk_le_mk.1 h).eq_or_lt with heq | hlt
      · rw [heq, catZeroContract_of_dist_le hdr₂.le]
      · have hseg : TauCeti.IsGeodesicSegment (fun u ↦ γ (AffineMap.lineMap 0 r₂.val u))
            o (γ r₂.val) :=
          { source := by rw [AffineMap.lineMap_apply_zero, h0]
            target := by rw [AffineMap.lineMap_apply_one]
            dist_eq := fun u hu v hv ↦ by
              have hlu : 0 ≤ AffineMap.lineMap 0 r₂.val u := by
                rw [AffineMap.lineMap_apply_ring', sub_zero, add_zero]
                exact mul_nonneg hu.1 r₂.property.le
              have hlv : 0 ≤ AffineMap.lineMap 0 r₂.val v := by
                rw [AffineMap.lineMap_apply_ring', sub_zero, add_zero]
                exact mul_nonneg hv.1 r₂.property.le
              rw [isIsometricRay_iff.1 hγ hlu hlv, ← Real.dist_eq, dist_lineMap_lineMap,
                Real.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_pos r₂.property, hdr₂] }
        have hu : r₁.val / r₂.val ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg r₁.property.le r₂.property.le, (div_le_one r₂.property).2 hlt.le⟩
        have hnr : ¬ r₂.val ≤ r₁.val := not_le.2 hlt
        simp only [catZeroContract_def, hdr₂, hnr, ↓reduceIte]
        rw [← hseg.eq_catZeroGeodesic hu, AffineMap.lineMap_apply_ring', sub_zero, add_zero,
          div_mul_cancel₀ _ r₂.property.ne']⟩

@[simp, grind =]
theorem ofIsometricRay_apply {γ : ℝ → X} (hγ : IsIsometricRay γ) (h0 : γ 0 = o)
    (r : Ioi (0 : ℝ)) : (ofIsometricRay hγ h0 r).val = γ r.val :=
  rfl

/-- In a geodesically complete $\mathrm{CAT}(0)$ space, every coordinate projection
$\partial_\infty(X, o) \to S(o, r)$ is surjective. -/
theorem surjective_proj (hgc : IsGeodesicallyComplete X) (r : Ioi (0 : ℝ)) :
    Function.Surjective (proj (X := X) (o := o) r) := by
  intro y
  have hy : dist o y.val = r.val := by rw [dist_comm, mem_sphere.1 y.property]
  have hoy : o ≠ y.val := fun h ↦ r.property.ne' (by simp [h] at hy; exact hy.symm)
  obtain ⟨σ, hσ, hσ0, hσy⟩ := hgc.exists_isIsometricLine_of_ne hoy
  refine ⟨ofIsometricRay hσ.isIsometricRay hσ0, Subtype.ext ?_⟩
  change σ r.val = y.val
  exact (congrArg σ hy.symm).trans hσy

instance instCompactSpace [ProperSpace X] : CompactSpace (CATZeroBoundary X o) := by
  have _ : ∀ r : Ioi (0 : ℝ), CompactSpace (sphere o r.val) :=
    fun r ↦ isCompact_iff_compactSpace.1 (isCompact_sphere o r.val)
  exact Topology.compactSpace_directedInverseLimit fun _ _ h ↦
    continuous_catZeroSphereBond o _ h

end CATZeroBoundary

/-- Canonical compactification $\overline{X}_o = \varprojlim_{r \in (0, \infty)} \overline{B}(o, r)$
of a $\mathrm{CAT}(0)$ metric space at basepoint $o$. -/
def CATZeroCompactification (X : Type*) [MetricSpace X] [TauCeti.IsCATZeroSpace X] (o : X) :
    Type _ :=
  Topology.DirectedInverseLimit (fun r : Ioi (0 : ℝ) ↦ closedBall o r.val)
    (fun ⦃r₁ _⦄ _ x ↦ ⟨catZeroContract o r₁.val x.val, catZeroContract_mem_closedBall
        r₁.property.le x.val⟩)

theorem catZeroCompactification_def (X : Type*) [MetricSpace X] [TauCeti.IsCATZeroSpace X]
    (o : X) :
    CATZeroCompactification X o =
      Topology.DirectedInverseLimit (fun r : Ioi (0 : ℝ) ↦ closedBall o r.val)
        (fun ⦃r₁ _⦄ _ x ↦
          ⟨catZeroContract o r₁.val x.val, catZeroContract_mem_closedBall r₁.property.le x.val⟩) :=
  rfl

namespace CATZeroCompactification

variable {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X] {o : X}

noncomputable instance instTopologicalSpace : TopologicalSpace (CATZeroCompactification X o) :=
  Topology.DirectedInverseLimit.instTopologicalSpace

noncomputable instance instT2Space : T2Space (CATZeroCompactification X o) :=
  Topology.DirectedInverseLimit.instT2Space

noncomputable instance instCoeFun :
    CoeFun (CATZeroCompactification X o) (fun _ ↦ ∀ r : Ioi (0 : ℝ), closedBall o r.val) :=
  Topology.DirectedInverseLimit.instCoeFun

@[ext]
theorem ext {z₁ z₂ : CATZeroCompactification X o} (h : ∀ r : Ioi (0 : ℝ), z₁ r = z₂ r) :
    z₁ = z₂ :=
  Topology.DirectedInverseLimit.ext h

/-- Coordinate projection from `CATZeroCompactification X o` onto the closed ball of radius `r`. -/
def proj (r : Ioi (0 : ℝ)) (z : CATZeroCompactification X o) : closedBall o r.val := z r

@[simp, grind =]
theorem proj_apply (r : Ioi (0 : ℝ)) (z : CATZeroCompactification X o) : proj r z = z r := rfl

@[continuity, fun_prop]
theorem continuous_proj (r : Ioi (0 : ℝ)) : Continuous (proj (X := X) (o := o) r) :=
  Topology.DirectedInverseLimit.continuous_proj r

theorem bond_val (z : CATZeroCompactification X o) {r₁ r₂ : Ioi (0 : ℝ)} (h : r₁ ≤ r₂) :
    catZeroContract o r₁.val (z r₂).val = (z r₁).val :=
  congrArg Subtype.val (z.property h)

theorem dist_proj_le (z : CATZeroCompactification X o) (r : Ioi (0 : ℝ)) :
    dist o (z r).val ≤ r.val :=
  mem_closedBall'.1 (z r).property

theorem dist_proj_eq_min (z : CATZeroCompactification X o) {r₁ r₂ : Ioi (0 : ℝ)} (h : r₁ ≤ r₂) :
    dist o (z r₁).val = min (dist o (z r₂).val) r₁.val := by
  rw [← z.bond_val h, dist_catZeroContract r₁.property.le]

instance instCompactSpace [ProperSpace X] : CompactSpace (CATZeroCompactification X o) := by
  have _ : ∀ r : Ioi (0 : ℝ), CompactSpace (closedBall o r.val) :=
    fun r ↦ isCompact_iff_compactSpace.1 (ProperSpace.isCompact_closedBall o r.val)
  exact Topology.compactSpace_directedInverseLimit fun r₁ _ _ ↦
    ((continuous_catZeroContract o r₁.val).comp continuous_subtypeVal).subtype_mk _

end CATZeroCompactification

section CompactificationStructure

variable {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]

/-- Canonical interior embedding $\iota_o : X \to \overline{X}_o$,
$x \mapsto (c_{o, r}(x))_{r > 0}$. -/
noncomputable def catZeroCompactificationIncl (o : X) (x : X) : CATZeroCompactification X o :=
  ⟨fun r ↦ ⟨catZeroContract o r.val x, catZeroContract_mem_closedBall r.property.le x⟩,
    fun _ _ h ↦ Subtype.ext (catZeroContract_comp o h x)⟩

@[simp, grind =]
theorem catZeroCompactificationIncl_apply (o x : X) (r : Ioi (0 : ℝ)) :
    (catZeroCompactificationIncl o x r).val = catZeroContract o r.val x :=
  rfl

@[continuity, fun_prop]
theorem continuous_catZeroCompactificationIncl (o : X) :
    Continuous (catZeroCompactificationIncl o) :=
  Topology.DirectedInverseLimit.isInducing_val.continuous_iff.2 <|
    continuous_pi fun r ↦ (continuous_catZeroContract o r.val).subtype_mk _

theorem catZeroCompactificationIncl_injective (o : X) :
    Function.Injective (catZeroCompactificationIncl o) := by
  intro x y h
  let r : Ioi (0 : ℝ) :=
    ⟨dist o x + dist o y + 1, add_pos_of_nonneg_of_pos (add_nonneg dist_nonneg dist_nonneg)
      zero_lt_one⟩
  have hr := congrArg (fun z : CATZeroCompactification X o ↦ (z r).val) h
  simpa only [catZeroCompactificationIncl_apply,
    catZeroContract_of_dist_le (by linarith [dist_nonneg (x := o) (y := y)] : dist o x ≤ r.val),
    catZeroContract_of_dist_le (by linarith [dist_nonneg (x := o) (y := x)] : dist o y ≤ r.val)]
    using hr

/-- Canonical boundary embedding $j_o : \partial_\infty(X, o) \to \overline{X}_o$. -/
def catZeroBoundaryToCompactification (o : X) (ξ : CATZeroBoundary X o) :
    CATZeroCompactification X o :=
  ⟨fun r ↦ ⟨(ξ r).val, sphere_subset_closedBall (ξ r).property⟩, fun _ _ h ↦ Subtype.ext
      (ξ.bond_val h)⟩

@[simp, grind =]
theorem catZeroBoundaryToCompactification_apply (o : X) (ξ : CATZeroBoundary X o)
    (r : Ioi (0 : ℝ)) : (catZeroBoundaryToCompactification o ξ r).val = (ξ r).val :=
  rfl

@[continuity, fun_prop]
theorem continuous_catZeroBoundaryToCompactification (o : X) :
    Continuous (catZeroBoundaryToCompactification o) :=
  Topology.DirectedInverseLimit.isInducing_val.continuous_iff.2 <|
    continuous_pi fun r ↦
      (continuous_subtypeVal.comp (CATZeroBoundary.continuous_proj r)).subtype_mk _

theorem catZeroBoundaryToCompactification_injective (o : X) :
    Function.Injective (catZeroBoundaryToCompactification o) :=
  fun _ _ h ↦ CATZeroBoundary.ext fun r ↦ Subtype.ext <|
    congrArg (fun z : CATZeroCompactification X o ↦ (z r).val) h

/-- Any compactification thread strictly inside some ball $B(o, r_0)$ stabilizes to
$\iota_o(z_{r_0})$. -/
theorem eq_catZeroCompactificationIncl_of_dist_lt {o : X} {z : CATZeroCompactification X o}
    {r₀ : Ioi (0 : ℝ)} (hr₀ : dist o (z r₀).val < r₀.val) :
    z = catZeroCompactificationIncl o (z r₀).val := by
  have hstab : ∀ ⦃r : Ioi (0 : ℝ)⦄, r₀ ≤ r → (z r).val = (z r₀).val := by
    intro r hr
    have hmin := z.dist_proj_eq_min hr
    have hlt : dist o (z r).val < r₀.val := by
      by_contra! hge; rw [min_eq_right hge] at hmin; exact hr₀.ne hmin
    rw [← z.bond_val hr, catZeroContract_of_dist_le hlt.le]
  ext r
  let R : Ioi (0 : ℝ) := ⟨max r.val r₀.val, lt_max_of_lt_right r₀.property⟩
  have hR₁ : r ≤ R := le_max_left r.val r₀.val
  have hR₀ : r₀ ≤ R := le_max_right r.val r₀.val
  rw [catZeroCompactificationIncl_apply, ← hstab hR₀, z.bond_val hR₁]

theorem mem_range_catZeroCompactificationIncl_iff {o : X} {z : CATZeroCompactification X o} :
    z ∈ range (catZeroCompactificationIncl o) ↔ ∃ r : Ioi (0 : ℝ), dist o (z r).val < r.val := by
  refine ⟨?_, fun ⟨r₀, hr₀⟩ ↦ ⟨(z r₀).val, (eq_catZeroCompactificationIncl_of_dist_lt hr₀).symm⟩⟩
  rintro ⟨x, rfl⟩
  refine ⟨⟨dist o x + 1, add_pos_of_nonneg_of_pos dist_nonneg zero_lt_one⟩, ?_⟩
  rw [catZeroCompactificationIncl_apply, dist_catZeroContract (by positivity)]
  exact (min_le_left _ _).trans_lt (lt_add_one _)

theorem mem_range_catZeroBoundaryToCompactification_iff {o : X} {z : CATZeroCompactification X o} :
    z ∈ range (catZeroBoundaryToCompactification o) ↔
        ∀ r : Ioi (0 : ℝ), dist o (z r).val = r.val := by
  refine ⟨?_, fun hall ↦ ?_⟩
  · rintro ⟨ξ, rfl⟩ r; exact ξ.dist_proj r
  · refine ⟨⟨fun r ↦ ⟨(z r).val, by rw [mem_sphere, dist_comm, hall r]⟩,
      fun _ _ h ↦ Subtype.ext (z.bond_val h)⟩, ?_⟩
    ext r; rfl

theorem disjoint_range_catZeroCompactificationIncl_boundary (o : X) :
    Disjoint (range (catZeroCompactificationIncl o))
      (range (catZeroBoundaryToCompactification o)) :=
  disjoint_left.2 fun _ hz₁ hz₂ ↦ by
    obtain ⟨r, hr⟩ := mem_range_catZeroCompactificationIncl_iff.1 hz₁
    exact hr.ne (mem_range_catZeroBoundaryToCompactification_iff.1 hz₂ r)

theorem range_catZeroCompactificationIncl_union_boundary (o : X) :
    range (catZeroCompactificationIncl o) ∪ range (catZeroBoundaryToCompactification o) = univ := by
  ext z
  simp only [mem_union, mem_univ, iff_true]
  by_cases h : ∃ r : Ioi (0 : ℝ), dist o (z r).val < r.val
  · exact Or.inl (mem_range_catZeroCompactificationIncl_iff.2 h)
  · push Not at h
    exact Or.inr (mem_range_catZeroBoundaryToCompactification_iff.2 fun r ↦
      le_antisymm (z.dist_proj_le r) (h r))

/-- The interior inclusion $\iota_o : X \to \overline{X}_o$ is an open topological embedding. -/
theorem isOpenEmbedding_catZeroCompactificationIncl (o : X) :
    Topology.IsOpenEmbedding (catZeroCompactificationIncl o) := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_catZeroCompactificationIncl o) (catZeroCompactificationIncl_injective o) ?_
  intro U hU
  have heq : catZeroCompactificationIncl o '' U =
      ⋃ r : Ioi (0 : ℝ),
        {z : CATZeroCompactification X o | dist o (z r).val < r.val ∧ (z r).val ∈ U} := by
    ext z; simp only [mem_image, mem_iUnion, mem_ofPred_eq]
    refine ⟨?_, fun ⟨r, hr, hzU⟩ ↦
      ⟨(z r).val, hzU, (eq_catZeroCompactificationIncl_of_dist_lt hr).symm⟩⟩
    rintro ⟨x, hxU, rfl⟩
    let r : Ioi (0 : ℝ) := ⟨dist o x + 1, add_pos_of_nonneg_of_pos dist_nonneg zero_lt_one⟩
    refine ⟨r, ?_, ?_⟩
    · simp only [catZeroCompactificationIncl_apply, dist_catZeroContract r.property.le]
      exact (min_le_left _ _).trans_lt (lt_add_one _)
    · rw [catZeroCompactificationIncl_apply,
        catZeroContract_of_dist_le (le_add_of_nonneg_right zero_le_one)]
      exact hxU
  rw [heq]
  refine isOpen_iUnion fun r ↦ ?_
  have hcont : Continuous (fun z : CATZeroCompactification X o ↦ (z r).val) :=
    continuous_subtypeVal.comp (CATZeroCompactification.continuous_proj r)
  exact ((isOpen_lt (continuous_const.dist hcont) continuous_const).inter (hU.preimage hcont))

/-- The boundary inclusion $j_o : \partial_\infty(X, o) \to \overline{X}_o$ is a closed
embedding. -/
theorem isClosedEmbedding_catZeroBoundaryToCompactification (o : X) :
    Topology.IsClosedEmbedding (catZeroBoundaryToCompactification o) := by
  have hemb : Topology.IsEmbedding (catZeroBoundaryToCompactification o) := by
    refine Topology.IsEmbedding.of_comp (continuous_catZeroBoundaryToCompactification o)
      (continuous_pi fun r : Ioi (0 : ℝ) ↦
        continuous_subtypeVal.comp (CATZeroCompactification.continuous_proj r)) ?_
    change Topology.IsEmbedding
      ((Pi.map fun _ : Ioi (0 : ℝ) ↦ (Subtype.val : sphere o _ → X)) ∘
        (Subtype.val : CATZeroBoundary X o → ∀ r : Ioi (0 : ℝ), sphere o r.val))
    exact (Topology.IsEmbedding.piMap fun _ ↦ Topology.IsEmbedding.subtypeVal).comp
      Topology.DirectedInverseLimit.isEmbedding_val
  have hcompl : range (catZeroBoundaryToCompactification o) =
      (range (catZeroCompactificationIncl o))ᶜ := by
    ext z; rw [mem_compl_iff]
    refine ⟨fun hz h ↦ disjoint_left.1 (disjoint_range_catZeroCompactificationIncl_boundary o) h hz,
      fun h ↦ ?_⟩
    rcases ((range_catZeroCompactificationIncl_union_boundary o).symm ▸ mem_univ z :
      z ∈ range (catZeroCompactificationIncl o) ∪ range (catZeroBoundaryToCompactification o))
      with h₁ | h₂
    · exact (h h₁).elim
    · exact h₂
  exact ⟨hemb, hcompl ▸ (isOpenEmbedding_catZeroCompactificationIncl o).isOpen_range.isClosed_compl⟩

/-- Globally continuous normalized radius $f_o : \overline{X}_o \to [0, 1]$ sending $\iota_o(x)$ to
$d(o, x) / (1 + d(o, x))$ and $j_o(\xi)$ to $1$. -/
noncomputable def catZeroCompactificationRadius (o : X) (z : CATZeroCompactification X o) : ℝ :=
  sSup (range fun r : Ioi (0 : ℝ) ↦ dist o (z r).val / (1 + dist o (z r).val))

theorem catZeroCompactificationRadius_def (o : X) (z : CATZeroCompactification X o) :
    catZeroCompactificationRadius o z =
      sSup (range fun r : Ioi (0 : ℝ) ↦ dist o (z r).val / (1 + dist o (z r).val)) :=
  rfl

private lemma normRad_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    s / (1 + s) ≤ t / (1 + t) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith

private lemma bddAbove_normRad_range (o : X) (z : CATZeroCompactification X o) :
    BddAbove (range fun r : Ioi (0 : ℝ) ↦ dist o (z r).val / (1 + dist o (z r).val)) :=
  ⟨1, by rintro _ ⟨r, rfl⟩; exact (div_le_one (by positivity)).2 (by linarith)⟩

@[simp, grind =]
theorem catZeroCompactificationRadius_incl (o x : X) :
    catZeroCompactificationRadius o (catZeroCompactificationIncl o x) =
      dist o x / (1 + dist o x) := by
  have _ : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨r, rfl⟩
    dsimp only
    rw [catZeroCompactificationIncl_apply, dist_catZeroContract r.property.le]
    exact normRad_mono (le_min dist_nonneg r.property.le) (min_le_left _ _)
  · let r₀ : Ioi (0 : ℝ) := ⟨dist o x + 1, add_pos_of_nonneg_of_pos dist_nonneg zero_lt_one⟩
    have hval : dist o (catZeroCompactificationIncl o x r₀).val = dist o x := by
      rw [catZeroCompactificationIncl_apply, dist_catZeroContract r₀.property.le,
        min_eq_left (le_add_of_nonneg_right zero_le_one)]
    rw [← hval]
    exact le_csSup (bddAbove_normRad_range o _) ⟨r₀, rfl⟩

@[simp, grind =]
theorem catZeroCompactificationRadius_boundary (o : X) (ξ : CATZeroBoundary X o) :
    catZeroCompactificationRadius o (catZeroBoundaryToCompactification o ξ) = 1 := by
  have _ : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  refine le_antisymm (csSup_le (range_nonempty _) ?_) ?_
  · rintro _ ⟨r, rfl⟩; exact (div_le_one (by positivity)).2 (by linarith)
  · by_contra! hlt
    set s := catZeroCompactificationRadius o (catZeroBoundaryToCompactification o ξ)
    have hs_nonneg : 0 ≤ s := by
      refine le_trans (by positivity : (0 : ℝ) ≤ 1 / (1 + 1)) ?_
      have h1 := le_csSup (bddAbove_normRad_range o (catZeroBoundaryToCompactification o ξ))
        ⟨⟨1, zero_lt_one⟩, rfl⟩
      change _ ≤ s at h1
      simpa only [catZeroBoundaryToCompactification_apply, CATZeroBoundary.dist_proj] using h1
    have h1s : 0 < 1 - s := sub_pos.2 hlt
    let r : Ioi (0 : ℝ) := ⟨s / (1 - s) + 1, add_pos_of_nonneg_of_pos (div_nonneg hs_nonneg h1s.le)
      zero_lt_one⟩
    have hle : r.val / (1 + r.val) ≤ s := by
      have hmem := le_csSup (bddAbove_normRad_range o (catZeroBoundaryToCompactification o ξ))
        ⟨r, rfl⟩
      change _ ≤ s at hmem
      simpa only [catZeroBoundaryToCompactification_apply, CATZeroBoundary.dist_proj] using hmem
    have hgt : s < r.val / (1 + r.val) := by
      rw [lt_div_iff₀ (by positivity)]
      have hmul : s * (1 - s) / (1 - s) = s := mul_div_cancel_right₀ s h1s.ne'
      have hexp : r.val = s / (1 - s) + 1 := rfl
      rw [hexp]; field_simp at hmul ⊢; nlinarith
    linarith

theorem catZeroCompactificationRadius_mem_Icc (o : X) (z : CATZeroCompactification X o) :
    catZeroCompactificationRadius o z ∈ Icc (0 : ℝ) 1 := by
  rcases ((range_catZeroCompactificationIncl_union_boundary o).symm ▸ mem_univ z :
    z ∈ range (catZeroCompactificationIncl o) ∪ range (catZeroBoundaryToCompactification o))
    with ⟨x, rfl⟩ | ⟨ξ, rfl⟩
  · rw [catZeroCompactificationRadius_incl]
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  · rw [catZeroCompactificationRadius_boundary]; exact ⟨zero_le_one, le_rfl⟩

theorem catZeroCompactificationRadius_eq_one_iff {o : X} {z : CATZeroCompactification X o} :
    catZeroCompactificationRadius o z = 1 ↔ z ∈ range (catZeroBoundaryToCompactification o) := by
  refine ⟨fun h1 ↦ ?_, ?_⟩
  · rcases ((range_catZeroCompactificationIncl_union_boundary o).symm ▸ mem_univ z :
      z ∈ range (catZeroCompactificationIncl o) ∪ range (catZeroBoundaryToCompactification o))
      with ⟨x, rfl⟩ | hξ
    · rw [catZeroCompactificationRadius_incl] at h1
      exfalso; linarith [(div_lt_one (by positivity : 0 < 1 + dist o x)).2 (by linarith)]
    · exact hξ
  · rintro ⟨ξ, rfl⟩; exact catZeroCompactificationRadius_boundary o ξ

theorem catZeroCompactificationRadius_lt_one_iff {o : X} {z : CATZeroCompactification X o} :
    catZeroCompactificationRadius o z < 1 ↔ z ∈ range (catZeroCompactificationIncl o) := by
  refine ⟨fun hlt ↦ ?_, ?_⟩
  · rcases ((range_catZeroCompactificationIncl_union_boundary o).symm ▸ mem_univ z :
      z ∈ range (catZeroCompactificationIncl o) ∪ range (catZeroBoundaryToCompactification o))
      with hx | ⟨ξ, rfl⟩
    · exact hx
    · rw [catZeroCompactificationRadius_boundary] at hlt; exact (lt_irrefl 1 hlt).elim
  · rintro ⟨x, rfl⟩
    rw [catZeroCompactificationRadius_incl]
    exact (div_lt_one (by positivity)).2 (by linarith)

theorem catZeroCompactificationRadius_eq_zero_iff {o : X} {z : CATZeroCompactification X o} :
    catZeroCompactificationRadius o z = 0 ↔ z = catZeroCompactificationIncl o o := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by simp [h]⟩
  have hlt : catZeroCompactificationRadius o z < 1 := by linarith
  obtain ⟨x, rfl⟩ := catZeroCompactificationRadius_lt_one_iff.1 hlt
  rw [catZeroCompactificationRadius_incl, div_eq_zero_iff] at h0
  rcases h0 with hdist | hden
  · rw [dist_eq_zero.1 hdist]
  · exfalso; linarith [dist_nonneg (x := o) (y := x)]

/-- Global continuity of the normalized radius `catZeroCompactificationRadius o` on
$\overline{X}_o$ (no properness or completeness hypothesis required). -/
@[continuity, fun_prop]
theorem continuous_catZeroCompactificationRadius (o : X) :
    Continuous (catZeroCompactificationRadius o) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rcases ((range_catZeroCompactificationIncl_union_boundary o).symm ▸ mem_univ z₀ :
    z₀ ∈ range (catZeroCompactificationIncl o) ∪ range (catZeroBoundaryToCompactification o))
    with hx | hξ
  · obtain ⟨r₀, hr₀⟩ := mem_range_catZeroCompactificationIncl_iff.1 hx
    have hproj : Continuous (fun z : CATZeroCompactification X o ↦ (z r₀).val) :=
      continuous_subtypeVal.comp (CATZeroCompactification.continuous_proj r₀)
    have hU : IsOpen {z : CATZeroCompactification X o | dist o (z r₀).val < r₀.val} :=
      isOpen_lt (continuous_const.dist hproj) continuous_const
    have hg : Continuous (fun z : CATZeroCompactification X o ↦
        dist o (z r₀).val / (1 + dist o (z r₀).val)) :=
      (continuous_const.dist hproj).div (continuous_const.add (continuous_const.dist hproj))
        fun _ ↦ by positivity
    refine hg.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hr₀] with z hz
    have heq := eq_catZeroCompactificationIncl_of_dist_lt hz
    conv_lhs => rw [heq, catZeroCompactificationRadius_incl]
  · have hz₀_eq : catZeroCompactificationRadius o z₀ = 1 :=
      catZeroCompactificationRadius_eq_one_iff.2 hξ
    have hall := mem_range_catZeroBoundaryToCompactification_iff.1 hξ
    rw [ContinuousAt, hz₀_eq, Metric.tendsto_nhds]
    intro ε hε
    set δ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    set M := (1 - δ) / δ
    have hM : 0 < M := div_pos (sub_pos.2 hδ1) hδ
    let R : Ioi (0 : ℝ) := ⟨2 * M, mul_pos zero_lt_two hM⟩
    have hproj : Continuous (fun z : CATZeroCompactification X o ↦ (z R).val) :=
      continuous_subtypeVal.comp (CATZeroCompactification.continuous_proj R)
    have hV : IsOpen {z : CATZeroCompactification X o | M < dist o (z R).val} :=
      isOpen_lt continuous_const (continuous_const.dist hproj)
    filter_upwards [hV.mem_nhds (by rw [hall R]; linarith : M < dist o (z₀ R).val)] with
      z (hz : M < _)
    have hrad_ge : 1 - δ ≤ catZeroCompactificationRadius o z := by
      have h1 : M / (1 + M) = 1 - δ := by simp only [M]; field_simp; ring
      rw [← h1]
      exact (normRad_mono hM.le hz.le).trans (le_csSup (bddAbove_normRad_range o z) ⟨R, rfl⟩)
    have hrad_le := (catZeroCompactificationRadius_mem_Icc o z).2
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hrad_le), neg_sub]
    linarith [min_le_left (ε / 2) (1 / 2)]

/-- Homeomorphism $X \simeq_t f_o^{-1}([0, 1))$ induced by `catZeroCompactificationIncl o`. -/
noncomputable def catZeroCompactificationSublevelLtOneHomeomorph (o : X) :
    X ≃ₜ {z : CATZeroCompactification X o // catZeroCompactificationRadius o z < 1} where
  toFun x := ⟨catZeroCompactificationIncl o x,
    catZeroCompactificationRadius_lt_one_iff.2 ⟨x, rfl⟩⟩
  invFun z := Classical.choose (catZeroCompactificationRadius_lt_one_iff.1 z.property)
  left_inv x := catZeroCompactificationIncl_injective o <|
    Classical.choose_spec (catZeroCompactificationRadius_lt_one_iff.1
      (catZeroCompactificationRadius_lt_one_iff.2 ⟨x, rfl⟩))
  right_inv z := Subtype.ext <|
    Classical.choose_spec (catZeroCompactificationRadius_lt_one_iff.1 z.property)
  continuous_toFun := (continuous_catZeroCompactificationIncl o).subtype_mk _
  continuous_invFun := by
    rw [continuous_def]
    intro U hU
    have heq : (fun z : {z : CATZeroCompactification X o // catZeroCompactificationRadius o z < 1} ↦
        Classical.choose (catZeroCompactificationRadius_lt_one_iff.1 z.property)) ⁻¹' U =
        Subtype.val ⁻¹' (catZeroCompactificationIncl o '' U) := by
      ext z
      simp only [mem_preimage, mem_image]
      constructor
      · intro hz
        exact ⟨_, hz, Classical.choose_spec (catZeroCompactificationRadius_lt_one_iff.1 z.property)⟩
      · rintro ⟨x, hxU, hzx⟩
        have hch := Classical.choose_spec (catZeroCompactificationRadius_lt_one_iff.1 z.property)
        rwa [catZeroCompactificationIncl_injective o (hch.trans hzx.symm)]
    rw [heq]
    exact ((isOpenEmbedding_catZeroCompactificationIncl o).isOpenMap U hU).preimage
      continuous_subtypeVal

@[simp, grind =]
theorem catZeroCompactificationSublevelLtOneHomeomorph_apply_coe (o x : X) :
    (catZeroCompactificationSublevelLtOneHomeomorph o x : CATZeroCompactification X o) =
      catZeroCompactificationIncl o x :=
  rfl

/-- Stabilization radius bound for threads on the $s$-level set ($0 \le s < 1$) of
`catZeroCompactificationRadius`. -/
theorem catZeroCompactificationFiberSphere_dist_lt {o : X} {s : ℝ} (hs₀ : 0 ≤ s)
    (hs₁ : s < 1) {z : CATZeroCompactification X o}
    (hz : catZeroCompactificationRadius o z = s) :
    dist o (z ⟨s / (1 - s) + 1,
      add_pos_of_nonneg_of_pos (div_nonneg hs₀ (sub_pos.2 hs₁).le) zero_lt_one⟩).val <
      s / (1 - s) + 1 := by
  have h1s : 0 < 1 - s := sub_pos.2 hs₁
  let r₀ : Ioi (0 : ℝ) := ⟨s / (1 - s) + 1, add_pos_of_nonneg_of_pos (div_nonneg hs₀ h1s.le)
    zero_lt_one⟩
  by_contra! hge
  have heq : dist o (z r₀).val = r₀.val := le_antisymm (z.dist_proj_le r₀) hge
  have hle : r₀.val / (1 + r₀.val) ≤ s := by
    have hmem := le_csSup (bddAbove_normRad_range o z) ⟨r₀, rfl⟩
    dsimp only at hmem
    rw [heq] at hmem
    change r₀.val / (1 + r₀.val) ≤ catZeroCompactificationRadius o z at hmem
    rwa [hz] at hmem
  have hgt : s < r₀.val / (1 + r₀.val) := by
    rw [lt_div_iff₀ (by positivity)]
    change s * (1 + (s / (1 - s) + 1)) < s / (1 - s) + 1
    have hne : 1 - s ≠ 0 := h1s.ne'
    field_simp; nlinarith
  linarith

/-- Membership in $S(o, s / (1 - s))$ for the stabilization coordinate of any thread on the
$s$-level set ($0 \le s < 1$) of `catZeroCompactificationRadius`. -/
theorem catZeroCompactificationFiberSphere_inv_mem {o : X} {s : ℝ} (hs₀ : 0 ≤ s)
    (hs₁ : s < 1) {z : CATZeroCompactification X o}
    (hz : catZeroCompactificationRadius o z = s) :
    (z ⟨s / (1 - s) + 1,
      add_pos_of_nonneg_of_pos (div_nonneg hs₀ (sub_pos.2 hs₁).le) zero_lt_one⟩).val ∈
      sphere o (s / (1 - s)) := by
  have h1s : 0 < 1 - s := sub_pos.2 hs₁
  let r₀ : Ioi (0 : ℝ) := ⟨s / (1 - s) + 1, add_pos_of_nonneg_of_pos (div_nonneg hs₀ h1s.le)
    zero_lt_one⟩
  have hlt := catZeroCompactificationFiberSphere_dist_lt hs₀ hs₁ hz
  have hincl := eq_catZeroCompactificationIncl_of_dist_lt hlt
  have hrad : dist o (z r₀).val / (1 + dist o (z r₀).val) = s := by
    rw [← catZeroCompactificationRadius_incl o (z r₀).val, ← hincl, hz]
  rw [mem_sphere, dist_comm]
  have hlin : dist o (z r₀).val = s * (1 + dist o (z r₀).val) :=
    (div_eq_iff (by positivity)).1 hrad
  rw [eq_div_iff h1s.ne']; linarith

/-- Normalized radius of $\iota_o(x)$ for $x \in S(o, s / (1 - s))$ ($s < 1$). -/
theorem catZeroCompactificationFiberSphere_toFun_mem {o : X} {s : ℝ} (hs₁ : s < 1)
    {x : sphere o (s / (1 - s))} :
    catZeroCompactificationRadius o (catZeroCompactificationIncl o x.val) = s := by
  have h1s : 0 < 1 - s := sub_pos.2 hs₁
  have hx : dist o x.val = s / (1 - s) := by rw [dist_comm, mem_sphere.1 x.property]
  rw [catZeroCompactificationRadius_incl, hx]
  have hne : 1 - s ≠ 0 := h1s.ne'; field_simp; ring

/-- Stabilization identity for $\iota_o(x)$ when $x \in S(o, s / (1 - s))$
($0 \le s < 1$). -/
theorem catZeroCompactificationFiberSphere_left_inv {o : X} {s : ℝ} (hs₀ : 0 ≤ s)
    (hs₁ : s < 1) (x : sphere o (s / (1 - s))) :
    (catZeroCompactificationIncl o x.val ⟨s / (1 - s) + 1,
      add_pos_of_nonneg_of_pos (div_nonneg hs₀ (sub_pos.2 hs₁).le) zero_lt_one⟩).val = x.val := by
  have hx : dist o x.val = s / (1 - s) := by rw [dist_comm, mem_sphere.1 x.property]
  rw [catZeroCompactificationIncl_apply]
  exact catZeroContract_of_dist_le (by linarith)

/-- Explicit fiber homeomorphism $S(o, \frac{s}{1 - s}) \simeq_t f_o^{-1}(\{s\})$ for
$0 \le s < 1$. -/
noncomputable def catZeroCompactificationFiberSphereHomeomorph (o : X) {s : ℝ} (hs₀ : 0 ≤ s)
    (hs₁ : s < 1) :
    sphere o (s / (1 - s)) ≃ₜ
      {z : CATZeroCompactification X o // catZeroCompactificationRadius o z = s} where
  toFun x := ⟨catZeroCompactificationIncl o x.val,
    catZeroCompactificationFiberSphere_toFun_mem hs₁⟩
  invFun z := ⟨(z.val ⟨s / (1 - s) + 1,
    add_pos_of_nonneg_of_pos (div_nonneg hs₀ (sub_pos.2 hs₁).le) zero_lt_one⟩).val,
    catZeroCompactificationFiberSphere_inv_mem hs₀ hs₁ z.property⟩
  left_inv x := Subtype.ext (catZeroCompactificationFiberSphere_left_inv hs₀ hs₁ x)
  right_inv z := Subtype.ext (eq_catZeroCompactificationIncl_of_dist_lt
    (catZeroCompactificationFiberSphere_dist_lt hs₀ hs₁ z.property)).symm
  continuous_toFun := ((continuous_catZeroCompactificationIncl o).comp
    continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((continuous_subtypeVal.comp
    ((CATZeroCompactification.continuous_proj
      ⟨s / (1 - s) + 1,
        add_pos_of_nonneg_of_pos (div_nonneg hs₀ (sub_pos.2 hs₁).le) zero_lt_one⟩).comp
      continuous_subtypeVal)).subtype_mk _)

@[simp, grind =]
theorem catZeroCompactificationFiberSphereHomeomorph_apply_coe (o : X) {s : ℝ} (hs₀ : 0 ≤ s)
    (hs₁ : s < 1) (x : sphere o (s / (1 - s))) :
    (catZeroCompactificationFiberSphereHomeomorph o hs₀ hs₁ x : CATZeroCompactification X o) =
      catZeroCompactificationIncl o x.val :=
  rfl

/-- Explicit fiber homeomorphism $\partial_\infty(X, o) \simeq_t f_o^{-1}(\{1\})$. -/
def catZeroCompactificationFiberOneHomeomorph (o : X) :
    CATZeroBoundary X o ≃ₜ
      {z : CATZeroCompactification X o // catZeroCompactificationRadius o z = 1} where
  toFun ξ := ⟨catZeroBoundaryToCompactification o ξ, catZeroCompactificationRadius_boundary o ξ⟩
  invFun z := ⟨fun r ↦ ⟨(z.val r).val, by
      rw [mem_sphere, dist_comm]
      exact mem_range_catZeroBoundaryToCompactification_iff.1
        (catZeroCompactificationRadius_eq_one_iff.1 z.property) r⟩,
    fun _ _ h ↦ Subtype.ext (z.val.bond_val h)⟩
  left_inv ξ := by ext r; rfl
  right_inv z := by ext r; rfl
  continuous_toFun := (continuous_catZeroBoundaryToCompactification o).subtype_mk _
  continuous_invFun := (continuous_pi fun r ↦
    (continuous_subtypeVal.comp
      ((CATZeroCompactification.continuous_proj r).comp continuous_subtypeVal)).subtype_mk
      _).subtype_mk _

@[simp, grind =]
theorem catZeroCompactificationFiberOneHomeomorph_apply_coe (o : X) (ξ : CATZeroBoundary X o) :
    (catZeroCompactificationFiberOneHomeomorph o ξ : CATZeroCompactification X o) =
      catZeroBoundaryToCompactification o ξ :=
  rfl

/-- Compactness of $\partial_\infty(X, o)$ when $X$ is complete and locally compact (via
Hopf–Rinow). -/
theorem compactSpace_catZeroBoundary_of_locallyCompactSpace [LocallyCompactSpace X]
    [CompleteSpace X] (o : X) : CompactSpace (CATZeroBoundary X o) := by
  have _ : ProperSpace X := TauCeti.IsLengthSpace.properSpace_of_locallyCompactSpace
  infer_instance

/-- Compactness of $\overline{X}_o$ when $X$ is complete and locally compact (via Hopf–Rinow). -/
theorem compactSpace_catZeroCompactification_of_locallyCompactSpace [LocallyCompactSpace X]
    [CompleteSpace X] (o : X) : CompactSpace (CATZeroCompactification X o) := by
  have _ : ProperSpace X := TauCeti.IsLengthSpace.properSpace_of_locallyCompactSpace
  infer_instance

end CompactificationStructure

/-- Nontriviality witness for `CATZeroBoundary ℝ 0`: the forward and backward rays are distinct. -/
instance instNontrivialCATZeroBoundaryReal : Nontrivial (CATZeroBoundary ℝ 0) := by
  have hneg : IsIsometricRay (fun t : ℝ ↦ -t) := by
    rw [isIsometricRay_iff]; intro s _ t _; rw [Real.dist_eq, neg_sub_neg, abs_sub_comm]
  refine ⟨CATZeroBoundary.ofIsometricRay isIsometricLine_id.isIsometricRay rfl,
    CATZeroBoundary.ofIsometricRay hneg neg_zero, fun h ↦ ?_⟩
  have h1 := congrArg (fun ξ : CATZeroBoundary ℝ 0 ↦ (ξ ⟨1, zero_lt_one⟩).val) h
  norm_num at h1

/-- Nontriviality witness for `CATZeroCompactification ℝ 0`. -/
instance instNontrivialCATZeroCompactificationReal : Nontrivial (CATZeroCompactification ℝ 0) :=
  ⟨catZeroCompactificationIncl 0 0, catZeroCompactificationIncl 0 1,
    fun h ↦ zero_ne_one (catZeroCompactificationIncl_injective 0 h)⟩

end BoundaryAndCompactification

end Metric
