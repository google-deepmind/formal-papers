module

public import PaperLib.Probability.SpinGlassConformalKPZ.SmirnovGeometry

/-!
# Schoenflies Collars, Bumped Domains, and Hexagonal Jordan Approximations

This module defines `CardyChart`, which packages a Jordan domain `Ω`, a conformal bijection
`φ : Ω → equilateralTriangle` extending to a homeomorphism `closure Ω ≃ₜ closure T`, a
modulus `x ∈ (0, 1)`, and an arc shrinkage `ε ∈ (0, min x (1 - x) / 8)`. It constructs:
1. The Schoenflies homeomorphism `schoenflies : ℂ ≃ₜ ℂ` and inverse map `φInv`.
2. Explicit piecewise-linear bumps `psi1`, `psi2`, `chi = psi1 + psi2`, disjoint closed collars
   `collar1`, `collar2`, star-shaped bumped domains `bumpedDom r`, and adaptive radii
   `bumpR δ → 0⁺` and `innerR δ → 0⁺`.
3. The approximating hexagonal Jordan domain `approxDom δ`
   (`primalComp (approxSites δ) (baseSite δ)`) together with `isHexJordanDomain_approxDom`,
   uniform boundary radial localization `bdry_norm_eventually_close`, and the collar-exit
   criteria `center_mem_collar1_sdiff` and `center_mem_collar2_sdiff`.
-/

@[expose] public section
noncomputable section

namespace ProbabilityTheory

open Complex Filter Metric Set Topology

private lemma sqrt3_pos_sa : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

private lemma isCompact_segment_sa (a b : ℂ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)

/-- Bundled chart for proving Smirnov's Cardy formula on a Jordan domain `Ω` with conformal map
`φ : Ω → equilateralTriangle`, modulus `x ∈ (0, 1)`, and arc shrinkage
`ε ∈ (0, min x (1 - x) / 8)`. -/
structure CardyChart where
  /-- Underlying Jordan domain `Ω ⊆ ℂ`. -/ Ω : Set ℂ
  hΩ : TauCeti.IsJordanDomain Ω
  /-- Conformal bijection `φ : Ω → equilateralTriangle`. -/ φ : ℂ → ℂ
  hφ_diff : DifferentiableOn ℂ φ Ω
  hφ_cont : ContinuousOn φ (closure Ω)
  hφ_bij : Set.BijOn φ Ω equilateralTriangle
  hφ_cl : Set.BijOn φ (closure Ω) (closure equilateralTriangle)
  /-- Cardy crossing modulus `x ∈ (0, 1)`. -/ x : ℝ
  hx : x ∈ Set.Ioo (0 : ℝ) 1
  /-- Positive arc-shrinkage parameter `ε ∈ (0, min x (1 - x) / 8)`. -/ ε : ℝ
  hε0 : 0 < ε
  hε1 : ε < min x (1 - x) / 8

namespace CardyChart

variable (S : CardyChart)

theorem hε_lt_quarter : S.ε < min S.x (1 - S.x) / 4 := by
  have := S.hε0; have := S.hε1; linarith

theorem hε_lt_x_div_8 : S.ε < S.x / 8 :=
  lt_of_lt_of_le S.hε1 (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))

theorem hε_lt_one_sub_x_div_8 : S.ε < (1 - S.x) / 8 :=
  lt_of_lt_of_le S.hε1 (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))

/-- Schoenflies homeomorphism `e : ℂ ≃ₜ ℂ` mapping `sphere 0 1 ↦ frontier Ω`, `ball 0 1 ↦ Ω`,
and `closedBall 0 1 ↦ closure Ω`. -/
def schoenflies : ℂ ≃ₜ ℂ :=
  Classical.choose S.hΩ.isJordanCurve_frontier.exists_homeomorph_image_sphere

theorem schoenflies_spec :
    S.schoenflies '' sphere (0 : ℂ) 1 = frontier S.Ω ∧
    S.schoenflies '' ball (0 : ℂ) 1 = S.Ω ∧
    S.schoenflies '' closedBall (0 : ℂ) 1 = closure S.Ω := by
  have h := Classical.choose_spec S.hΩ.isJordanCurve_frontier.exists_homeomorph_image_sphere
  have hΩ_sub : S.Ω ⊆ TauCeti.filledHull (frontier S.Ω) \ frontier S.Ω := by
    intro z hz
    refine ⟨TauCeti.subset_filledHull_of_frontier_subset S.hΩ.isBounded subset_rfl hz, ?_⟩
    rw [S.hΩ.isOpen.frontier_eq]
    exact fun hfr ↦ hfr.2 hz
  have hΩ_eq : S.Ω = TauCeti.filledHull (frontier S.Ω) \ frontier S.Ω := by
    refine subset_antisymm hΩ_sub ?_
    have hconn : IsPreconnected (TauCeti.filledHull (frontier S.Ω) \ frontier S.Ω) := by
      rw [← h.2.1]
      exact (convex_ball (0 : ℂ) 1).isPreconnected.image _ S.schoenflies.continuous.continuousOn
    have hdisj : Disjoint S.Ω (closure S.Ω)ᶜ :=
      Disjoint.mono_left subset_closure disjoint_compl_right
    have hcov : TauCeti.filledHull (frontier S.Ω) \ frontier S.Ω ⊆ S.Ω ∪ (closure S.Ω)ᶜ := by
      intro z hz
      by_cases hcl : z ∈ closure S.Ω
      · left; by_contra hno
        exact hz.2 (S.hΩ.isOpen.frontier_eq ▸ ⟨hcl, hno⟩)
      · exact Or.inr hcl
    obtain ⟨z₀, hz₀⟩ := S.hΩ.isConnected.nonempty
    exact hconn.subset_left_of_subset_union S.hΩ.isOpen isClosed_closure.isOpen_compl hdisj
      hcov ⟨z₀, hΩ_sub hz₀, hz₀⟩
  have hball : S.schoenflies '' ball (0 : ℂ) 1 = S.Ω := h.2.1.trans hΩ_eq.symm
  have hcl : S.schoenflies '' closedBall (0 : ℂ) 1 = closure S.Ω := by
    rw [← closure_ball (0 : ℂ) one_ne_zero, S.schoenflies.image_closure, hball]
  exact ⟨h.1, hball, hcl⟩

@[simp] theorem schoenflies_image_sphere : S.schoenflies '' sphere (0 : ℂ) 1 = frontier S.Ω :=
  S.schoenflies_spec.1

@[simp] theorem schoenflies_image_ball : S.schoenflies '' ball (0 : ℂ) 1 = S.Ω :=
  S.schoenflies_spec.2.1

@[simp] theorem schoenflies_image_closedBall :
    S.schoenflies '' closedBall (0 : ℂ) 1 = closure S.Ω :=
  S.schoenflies_spec.2.2

theorem isCompact_closure_Ω : IsCompact (closure S.Ω) := by
  rw [← S.schoenflies_image_closedBall]
  exact (isCompact_closedBall (0 : ℂ) 1).image S.schoenflies.continuous

/-- Homeomorphism `closure Ω ≃ₜ closure equilateralTriangle` induced by `φ`. -/
def φHomeo : closure S.Ω ≃ₜ closure equilateralTriangle :=
  @Continuous.homeoOfEquivCompactToT2 (closure S.Ω) (closure equilateralTriangle) _ _
    (isCompact_iff_compactSpace.mp S.isCompact_closure_Ω) _ S.hφ_cl.equiv
    (S.hφ_cont.domRestrict.codRestrict fun z ↦ S.hφ_cl.mapsTo z.property)

@[simp] theorem φHomeo_apply (z : closure S.Ω) : (S.φHomeo z : ℂ) = S.φ z := rfl

/-- Totalized inverse `φInv : ℂ → ℂ` of `φ` on `closure equilateralTriangle`. -/
def φInv (w : ℂ) : ℂ :=
  @dite ℂ (w ∈ closure equilateralTriangle) (Classical.propDecidable _)
    (fun hw ↦ (S.φHomeo.symm ⟨w, hw⟩ : ℂ)) (fun _ ↦ 0)

theorem φInv_def (w : ℂ) :
    S.φInv w =
      @dite ℂ (w ∈ closure equilateralTriangle) (Classical.propDecidable _)
        (fun hw ↦ (S.φHomeo.symm ⟨w, hw⟩ : ℂ)) (fun _ ↦ 0) :=
  rfl

theorem φInv_mem_closure {w : ℂ} (hw : w ∈ closure equilateralTriangle) :
    S.φInv w ∈ closure S.Ω := by
  simp only [φInv, hw, ↓reduceDIte]
  exact (S.φHomeo.symm ⟨w, hw⟩).property

theorem φ_φInv {w : ℂ} (hw : w ∈ closure equilateralTriangle) : S.φ (S.φInv w) = w := by
  simp only [φInv, hw, ↓reduceDIte]
  exact congrArg Subtype.val (S.φHomeo.apply_symm_apply ⟨w, hw⟩)

theorem φInv_φ {z : ℂ} (hz : z ∈ closure S.Ω) : S.φInv (S.φ z) = z := by
  have hφz : S.φ z ∈ closure equilateralTriangle := S.hφ_cl.mapsTo hz
  simp only [φInv, hφz, ↓reduceDIte]
  exact congrArg Subtype.val (S.φHomeo.symm_apply_apply ⟨z, hz⟩)

theorem continuousOn_φInv : ContinuousOn S.φInv (closure equilateralTriangle) := by
  have hc : Continuous (fun w : closure equilateralTriangle ↦ (S.φHomeo.symm w : ℂ)) :=
    continuous_subtypeVal.comp S.φHomeo.symm.continuous
  rw [continuousOn_iff_continuous_domRestrict]
  refine hc.congr fun ⟨w, hw⟩ ↦ ?_
  simp only [Set.domRestrict_apply, φInv, hw, ↓reduceDIte]

theorem φInv_mapsTo_interior : MapsTo S.φInv equilateralTriangle S.Ω := by
  intro w hw
  obtain ⟨z, hz, rfl⟩ := S.hφ_bij.surjOn hw
  rw [S.φInv_φ (subset_closure hz)]
  exact hz

theorem φInv_mapsTo_frontier :
    MapsTo S.φInv (frontier equilateralTriangle) (frontier S.Ω) := by
  intro w hw
  rw [isOpen_equilateralTriangle.frontier_eq] at hw
  rw [S.hΩ.isOpen.frontier_eq]
  refine ⟨S.φInv_mem_closure hw.1, fun hΩ ↦ hw.2 ?_⟩
  rw [← S.φ_φInv hw.1]
  exact S.hφ_bij.mapsTo hΩ

theorem φ_mapsTo_frontier : MapsTo S.φ (frontier S.Ω) (frontier equilateralTriangle) := by
  intro z hz
  rw [S.hΩ.isOpen.frontier_eq] at hz
  rw [isOpen_equilateralTriangle.frontier_eq]
  refine ⟨S.hφ_cl.mapsTo hz.1, fun hT ↦ hz.2 ?_⟩
  obtain ⟨z', hz', hEq⟩ := S.hφ_bij.surjOn hT
  have : z = z' := S.hφ_cl.injOn hz.1 (subset_closure hz') hEq.symm
  rwa [this]

/-- Continuous boundary map `sphere 0 1 → frontier equilateralTriangle` given by `φ ∘ e`. -/
def circleToTriangle (u : ℂ) : ℂ := S.φ (S.schoenflies u)

theorem circleToTriangle_def (u : ℂ) : S.circleToTriangle u = S.φ (S.schoenflies u) := rfl

theorem continuousOn_circleToTriangle : ContinuousOn S.circleToTriangle (sphere (0 : ℂ) 1) :=
  S.hφ_cont.comp S.schoenflies.continuous.continuousOn fun _ hu ↦
    S.schoenflies_image_closedBall ▸ ⟨_, sphere_subset_closedBall hu, rfl⟩

theorem circleToTriangle_mapsTo :
    MapsTo S.circleToTriangle (sphere (0 : ℂ) 1) (frontier equilateralTriangle) := fun u hu ↦
  S.φ_mapsTo_frontier (S.schoenflies_image_sphere ▸ ⟨u, hu, rfl⟩)

/-- Explicit piecewise-linear bump `ψ₁ : ℂ → [0, 1]` equal to `1` on
`shrunkBottomArc (2 * ε)` and supported on `frontier T` inside `shrunkBottomArc (3 * ε / 2)`. -/
def psi1 (w : ℂ) : ℝ :=
  max 0 (min 1 (min ((w.re - 3 * S.ε / 2) / (S.ε / 2))
    ((1 - 3 * S.ε / 2 - w.re) / (S.ε / 2)))) *
  min 1 (max 0 (1 - |w.im| / (S.ε * Real.sqrt 3 / 4)))

/-- Explicit piecewise-linear bump `ψ₂ : ℂ → [0, 1]` equal to `1` on
`shrunkUpperLeftArc x (2 * ε)` and supported on `frontier T` inside
`shrunkUpperLeftArc x (3 * ε / 2)`. -/
def psi2 (w : ℂ) : ℝ :=
  max 0 (min 1 (min ((2 * w.im / Real.sqrt 3 - (1 - S.x + 3 * S.ε / 2)) / (S.ε / 2))
    (((1 - 3 * S.ε / 2) - 2 * w.im / Real.sqrt 3) / (S.ε / 2)))) *
  min 1 (max 0 (1 - |w.re - w.im / Real.sqrt 3| / (S.ε / 2)))

theorem psi1_def (w : ℂ) : S.psi1 w =
    max 0 (min 1 (min ((w.re - 3 * S.ε / 2) / (S.ε / 2))
      ((1 - 3 * S.ε / 2 - w.re) / (S.ε / 2)))) *
    min 1 (max 0 (1 - |w.im| / (S.ε * Real.sqrt 3 / 4))) := rfl

theorem psi2_def (w : ℂ) : S.psi2 w =
    max 0 (min 1 (min ((2 * w.im / Real.sqrt 3 - (1 - S.x + 3 * S.ε / 2)) / (S.ε / 2))
      (((1 - 3 * S.ε / 2) - 2 * w.im / Real.sqrt 3) / (S.ε / 2)))) *
    min 1 (max 0 (1 - |w.re - w.im / Real.sqrt 3| / (S.ε / 2))) := rfl

theorem continuous_psi1 : Continuous S.psi1 := by
  unfold psi1; fun_prop

theorem continuous_psi2 : Continuous S.psi2 := by
  unfold psi2; fun_prop

theorem psi1_mem_Icc (w : ℂ) : S.psi1 w ∈ Icc 0 1 := by
  unfold psi1
  have h1 : 0 ≤ max 0 (min 1 (min ((w.re - 3 * S.ε / 2) / (S.ε / 2))
      ((1 - 3 * S.ε / 2 - w.re) / (S.ε / 2)))) := le_max_left _ _
  have h2 : max 0 (min 1 (min ((w.re - 3 * S.ε / 2) / (S.ε / 2))
      ((1 - 3 * S.ε / 2 - w.re) / (S.ε / 2)))) ≤ 1 :=
    max_le zero_le_one (min_le_left _ _)
  have h3 : 0 ≤ min 1 (max 0 (1 - |w.im| / (S.ε * Real.sqrt 3 / 4))) :=
    le_min zero_le_one (le_max_left _ _)
  have h4 : min 1 (max 0 (1 - |w.im| / (S.ε * Real.sqrt 3 / 4))) ≤ 1 := min_le_left _ _
  exact ⟨mul_nonneg h1 h3, by nlinarith⟩

theorem psi2_mem_Icc (w : ℂ) : S.psi2 w ∈ Icc 0 1 := by
  unfold psi2
  have h1 : 0 ≤ max 0 (min 1 (min
      ((2 * w.im / Real.sqrt 3 - (1 - S.x + 3 * S.ε / 2)) / (S.ε / 2))
      (((1 - 3 * S.ε / 2) - 2 * w.im / Real.sqrt 3) / (S.ε / 2)))) := le_max_left _ _
  have h2 : max 0 (min 1 (min
      ((2 * w.im / Real.sqrt 3 - (1 - S.x + 3 * S.ε / 2)) / (S.ε / 2))
      (((1 - 3 * S.ε / 2) - 2 * w.im / Real.sqrt 3) / (S.ε / 2)))) ≤ 1 :=
    max_le zero_le_one (min_le_left _ _)
  have h3 : 0 ≤ min 1 (max 0 (1 - |w.re - w.im / Real.sqrt 3| / (S.ε / 2))) :=
    le_min zero_le_one (le_max_left _ _)
  have h4 : min 1 (max 0 (1 - |w.re - w.im / Real.sqrt 3| / (S.ε / 2))) ≤ 1 := min_le_left _ _
  exact ⟨mul_nonneg h1 h3, by nlinarith⟩

theorem psi1_eq_one_on {w : ℂ} (hw : w ∈ shrunkBottomArc (2 * S.ε)) : S.psi1 w = 1 := by
  rw [shrunkBottomArc_def] at hw
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
  have hre : (a • ((2 * S.ε : ℝ) : ℂ) + b • ((1 - 2 * S.ε : ℝ) : ℂ)).re =
      a * (2 * S.ε) + b * (1 - 2 * S.ε) := by simp [Complex.real_smul]
  have him : (a • ((2 * S.ε : ℝ) : ℂ) + b • ((1 - 2 * S.ε : ℝ) : ℂ)).im = 0 := by
    simp [Complex.real_smul]
  have hεp : 0 < S.ε / 2 := half_pos S.hε0
  have hε8 := S.hε_lt_x_div_8
  have hx1 := S.hx.2
  have hlo : 2 * S.ε ≤ a * (2 * S.ε) + b * (1 - 2 * S.ε) := by nlinarith
  have hhi : a * (2 * S.ε) + b * (1 - 2 * S.ε) ≤ 1 - 2 * S.ε := by nlinarith
  have h1 : 1 ≤ (a * (2 * S.ε) + b * (1 - 2 * S.ε) - 3 * S.ε / 2) / (S.ε / 2) :=
    (one_le_div hεp).mpr (by linarith)
  have h2 : 1 ≤ (1 - 3 * S.ε / 2 - (a * (2 * S.ε) + b * (1 - 2 * S.ε))) / (S.ε / 2) :=
    (one_le_div hεp).mpr (by linarith)
  unfold psi1
  rw [hre, him, abs_zero, zero_div, sub_zero, max_eq_right zero_le_one, min_self, mul_one,
    min_eq_left (le_min h1 h2), max_eq_right zero_le_one]

theorem psi2_eq_one_on {w : ℂ} (hw : w ∈ shrunkUpperLeftArc S.x (2 * S.ε)) : S.psi2 w = 1 := by
  rw [shrunkUpperLeftArc_def] at hw
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
  set t : ℝ := a * (1 - S.x + 2 * S.ε) + b * (1 - 2 * S.ε)
  have hre : (a • (((1 - S.x + 2 * S.ε : ℝ) : ℂ) * equilateralTopVertex) +
      b • (((1 - 2 * S.ε : ℝ) : ℂ) * equilateralTopVertex)).re = t / 2 := by
    simp only [Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im, re_equilateralTopVertex,
      im_equilateralTopVertex, zero_mul, sub_zero, t]; ring
  have him : (a • (((1 - S.x + 2 * S.ε : ℝ) : ℂ) * equilateralTopVertex) +
      b • (((1 - 2 * S.ε : ℝ) : ℂ) * equilateralTopVertex)).im = t * (Real.sqrt 3 / 2) := by
    simp only [Complex.real_smul, add_im, mul_im, mul_re, ofReal_re, ofReal_im,
      re_equilateralTopVertex, im_equilateralTopVertex, zero_mul, add_zero, sub_zero, t]; ring
  have hdiv : 2 * (t * (Real.sqrt 3 / 2)) / Real.sqrt 3 = t := by
    field_simp [sqrt3_pos_sa.ne']
  have hdiv2 : t * (Real.sqrt 3 / 2) / Real.sqrt 3 = t / 2 := by
    field_simp [sqrt3_pos_sa.ne']
  have hεp : 0 < S.ε / 2 := half_pos S.hε0
  have hε8 := S.hε_lt_x_div_8
  have hlo : 1 - S.x + 2 * S.ε ≤ t := by nlinarith
  have hhi : t ≤ 1 - 2 * S.ε := by nlinarith
  have h1 : 1 ≤ (t - (1 - S.x + 3 * S.ε / 2)) / (S.ε / 2) := (one_le_div hεp).mpr (by linarith)
  have h2 : 1 ≤ ((1 - 3 * S.ε / 2) - t) / (S.ε / 2) := (one_le_div hεp).mpr (by linarith)
  unfold psi2
  rw [hre, him, hdiv, hdiv2, sub_self, abs_zero, zero_div, sub_zero, max_eq_right zero_le_one,
    min_self, mul_one, min_eq_left (le_min h1 h2), max_eq_right zero_le_one]

theorem mem_shrunkBottomArc_of_psi1_pos {w : ℂ} (hw : w ∈ frontier equilateralTriangle)
    (hpos : 0 < S.psi1 w) : w ∈ shrunkBottomArc (3 * S.ε / 2) := by
  rw [isOpen_equilateralTriangle.frontier_eq, closure_equilateralTriangle, Set.mem_sdiff,
    mem_equilateralTriangle] at hw
  have hε0 := S.hε0
  have hεp : 0 < S.ε / 2 := half_pos hε0
  have hεs : 0 < S.ε * Real.sqrt 3 / 4 := by positivity
  unfold psi1 at hpos
  have hf1 : 0 < max 0 (min 1 (min ((w.re - 3 * S.ε / 2) / (S.ε / 2))
      ((1 - 3 * S.ε / 2 - w.re) / (S.ε / 2)))) :=
    pos_of_mul_pos_left hpos (le_min zero_le_one (le_max_left _ _))
  have hf2 : 0 < min 1 (max 0 (1 - |w.im| / (S.ε * Real.sqrt 3 / 4))) :=
    pos_of_mul_pos_right hpos (le_max_left _ _)
  have hmin1 := (lt_max_iff.mp hf1).resolve_left (lt_irrefl 0)
  have hre1 : 3 * S.ε / 2 < w.re := by
    have := (div_pos_iff_of_pos_right hεp).mp (lt_min_iff.mp (lt_min_iff.mp hmin1).2).1; linarith
  have hre2 : w.re < 1 - 3 * S.ε / 2 := by
    have := (div_pos_iff_of_pos_right hεp).mp (lt_min_iff.mp (lt_min_iff.mp hmin1).2).2; linarith
  have him_lt : w.im < S.ε * Real.sqrt 3 / 4 := by
    have := (lt_max_iff.mp (lt_min_iff.mp hf2).2).resolve_left (lt_irrefl 0)
    have habs := (div_lt_one hεs).mp (by linarith : |w.im| / (S.ε * Real.sqrt 3 / 4) < 1)
    rwa [abs_of_nonneg hw.1.1] at habs
  have him_div : w.im / Real.sqrt 3 < S.ε / 4 := (div_lt_iff₀ sqrt3_pos_sa).mpr (by linarith)
  have him0 : w.im = 0 := by
    by_contra hne
    exact hw.2 ⟨lt_of_le_of_ne hw.1.1 (Ne.symm hne), by linarith, by linarith⟩
  rw [shrunkBottomArc_def]
  have hden : 0 < 1 - 3 * S.ε := by linarith [S.hε_lt_x_div_8, S.hx.2]
  let b : ℝ := (w.re - 3 * S.ε / 2) / (1 - 3 * S.ε)
  refine ⟨1 - b, b, ?_, div_nonneg (by linarith) hden.le, sub_add_cancel 1 b, ?_⟩
  · have : b ≤ 1 := (div_le_one hden).mpr (by linarith); linarith
  · have hb : b * (1 - 3 * S.ε) = w.re - 3 * S.ε / 2 := div_mul_cancel₀ _ hden.ne'
    apply Complex.ext
    · simp only [Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      linarith
    · simp [Complex.real_smul, him0]

theorem mem_shrunkUpperLeftArc_of_psi2_pos {w : ℂ} (hw : w ∈ frontier equilateralTriangle)
    (hpos : 0 < S.psi2 w) : w ∈ shrunkUpperLeftArc S.x (3 * S.ε / 2) := by
  rw [isOpen_equilateralTriangle.frontier_eq, closure_equilateralTriangle, Set.mem_sdiff,
    mem_equilateralTriangle] at hw
  have hεp : 0 < S.ε / 2 := half_pos S.hε0
  unfold psi2 at hpos
  have hf1 : 0 < max 0 (min 1 (min
      ((2 * w.im / Real.sqrt 3 - (1 - S.x + 3 * S.ε / 2)) / (S.ε / 2))
      (((1 - 3 * S.ε / 2) - 2 * w.im / Real.sqrt 3) / (S.ε / 2)))) :=
    pos_of_mul_pos_left hpos (le_min zero_le_one (le_max_left _ _))
  have hf2 : 0 < min 1 (max 0 (1 - |w.re - w.im / Real.sqrt 3| / (S.ε / 2))) :=
    pos_of_mul_pos_right hpos (le_max_left _ _)
  have hmin1 := (lt_max_iff.mp hf1).resolve_left (lt_irrefl 0)
  have ht1 : 1 - S.x + 3 * S.ε / 2 < 2 * w.im / Real.sqrt 3 := by
    have := (div_pos_iff_of_pos_right hεp).mp (lt_min_iff.mp (lt_min_iff.mp hmin1).2).1; linarith
  have ht2 : 2 * w.im / Real.sqrt 3 < 1 - 3 * S.ε / 2 := by
    have := (div_pos_iff_of_pos_right hεp).mp (lt_min_iff.mp (lt_min_iff.mp hmin1).2).2; linarith
  have hdiff_lt : w.re - w.im / Real.sqrt 3 < S.ε / 2 := by
    have := (lt_max_iff.mp (lt_min_iff.mp hf2).2).resolve_left (lt_irrefl 0)
    have habs := (div_lt_one hεp).mp (by linarith : |w.re - w.im / Real.sqrt 3| / (S.ε / 2) < 1)
    rwa [abs_of_nonneg hw.1.2.1] at habs
  have him_pos : 0 < w.im := by
    have := (div_pos_iff_of_pos_right sqrt3_pos_sa).mp
      (by linarith [S.hx.2, S.hε0] : 0 < 2 * w.im / Real.sqrt 3)
    linarith
  have hsideC : w.re - w.im / Real.sqrt 3 = 0 := by
    by_contra hne
    have h2eq : 2 * w.im / Real.sqrt 3 = 2 * (w.im / Real.sqrt 3) := mul_div_assoc 2 _ _
    exact hw.2 ⟨him_pos, lt_of_le_of_ne hw.1.2.1 (Ne.symm hne), by linarith [S.hε0]⟩
  rw [shrunkUpperLeftArc_def]
  set t : ℝ := 2 * w.im / Real.sqrt 3
  have hden : 0 < S.x - 3 * S.ε := by linarith [S.hε_lt_x_div_8, S.hx.1]
  let b : ℝ := (t - (1 - S.x + 3 * S.ε / 2)) / (S.x - 3 * S.ε)
  refine ⟨1 - b, b, ?_, div_nonneg (by linarith) hden.le, sub_add_cancel 1 b, ?_⟩
  · have : b ≤ 1 := (div_le_one hden).mpr (by linarith); linarith
  · have hb' : b * (S.x - 3 * S.ε) = t - (1 - S.x + 3 * S.ε / 2) := div_mul_cancel₀ _ hden.ne'
    have hcomb : (1 - b) * (1 - S.x + 3 * S.ε / 2) + b * (1 - 3 * S.ε / 2) = t := by linarith
    apply Complex.ext
    · simp only [Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im,
        re_equilateralTopVertex, im_equilateralTopVertex, zero_mul, sub_zero]
      have h1 : (1 - b) * ((1 - S.x + 3 * S.ε / 2) * (1 / 2)) +
          b * ((1 - 3 * S.ε / 2) * (1 / 2)) = t / 2 := by linarith
      have ht_half : t / 2 = w.im / Real.sqrt 3 := by dsimp only [t]; ring
      linarith [h1, ht_half, hsideC]
    · simp only [Complex.real_smul, add_im, mul_im, mul_re, ofReal_re, ofReal_im,
        re_equilateralTopVertex, im_equilateralTopVertex, zero_mul, add_zero, sub_zero]
      have h1 : (1 - b) * ((1 - S.x + 3 * S.ε / 2) * (Real.sqrt 3 / 2)) +
          b * ((1 - 3 * S.ε / 2) * (Real.sqrt 3 / 2)) = t * (Real.sqrt 3 / 2) := by
        linear_combination hcomb * (Real.sqrt 3 / 2)
      rw [h1]; dsimp only [t]; field_simp [sqrt3_pos_sa.ne']

theorem shrunkBottomArc_mono {ε₁ ε₂ : ℝ} (h1 : 0 < ε₁) (h12 : ε₁ ≤ ε₂) (h2 : ε₂ < 1 / 2) :
    shrunkBottomArc ε₂ ⊆ shrunkBottomArc ε₁ := by
  intro w hw
  rw [shrunkBottomArc_def] at hw ⊢
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
  have hden : 0 < 1 - 2 * ε₁ := by linarith
  set r : ℝ := a * ε₂ + b * (1 - ε₂)
  let b' : ℝ := (r - ε₁) / (1 - 2 * ε₁)
  refine ⟨1 - b', b', ?_, div_nonneg (by nlinarith) hden.le, sub_add_cancel 1 b', ?_⟩
  · have : b' ≤ 1 := (div_le_one hden).mpr (by nlinarith); linarith
  · have hb' : b' * (1 - 2 * ε₁) = r - ε₁ := div_mul_cancel₀ _ hden.ne'
    apply Complex.ext
    · simp only [Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      linarith
    · simp [Complex.real_smul]

theorem shrunkUpperLeftArc_mono {x ε₁ ε₂ : ℝ} (h1 : 0 < ε₁) (h12 : ε₁ ≤ ε₂) (h2 : ε₂ < x / 2) :
    shrunkUpperLeftArc x ε₂ ⊆ shrunkUpperLeftArc x ε₁ := by
  intro w hw
  rw [shrunkUpperLeftArc_def] at hw ⊢
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
  have hden : 0 < x - 2 * ε₁ := by linarith
  set r : ℝ := a * (1 - x + ε₂) + b * (1 - ε₂)
  let b' : ℝ := (r - (1 - x + ε₁)) / (x - 2 * ε₁)
  refine ⟨1 - b', b', ?_, div_nonneg (by nlinarith) hden.le, sub_add_cancel 1 b', ?_⟩
  · have : b' ≤ 1 := (div_le_one hden).mpr (by nlinarith); linarith
  · have hb' : b' * (x - 2 * ε₁) = r - (1 - x + ε₁) := div_mul_cancel₀ _ hden.ne'
    have hcomb : (1 - b') * (1 - x + ε₁) + b' * (1 - ε₁) = r := by linarith
    have hcombC : (((1 - b' : ℝ) : ℂ) * ((1 - x + ε₁ : ℝ) : ℂ) +
        (b' : ℂ) * ((1 - ε₁ : ℝ) : ℂ)) =
        ((a : ℂ) * ((1 - x + ε₂ : ℝ) : ℂ) + (b : ℂ) * ((1 - ε₂ : ℝ) : ℂ)) := by
      exact_mod_cast hcomb
    simp only [Complex.real_smul]
    linear_combination hcombC * equilateralTopVertex

theorem disjoint_shrunkBottom_upperLeft :
    Disjoint (shrunkBottomArc S.ε) (shrunkUpperLeftArc S.x S.ε) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a1, b1, _, _, _, rfl⟩ ⟨a2, b2, ha2, hb2, hab2, hEq⟩
  have h2 := congrArg Complex.im hEq
  simp only [Complex.real_smul, add_im, mul_im, ofReal_re, ofReal_im,
    re_equilateralTopVertex, im_equilateralTopVertex, zero_mul, add_zero] at h2
  have hpos : 0 < a2 * (1 - S.x + S.ε) + b2 * (1 - S.ε) := by
    nlinarith [S.hx.2, S.hε0, S.hε_lt_x_div_8]
  nlinarith [h2, hpos, sqrt3_pos_sa]

/-- Combined continuous bump `χ : ℂ → ℝ` on `sphere 0 1` (`ψ₁ + ψ₂` pulled back via
`φ ∘ e`). -/
def chi (u : ℂ) : ℝ := S.psi1 (S.circleToTriangle u) + S.psi2 (S.circleToTriangle u)

theorem chi_def (u : ℂ) :
    S.chi u = S.psi1 (S.circleToTriangle u) + S.psi2 (S.circleToTriangle u) := rfl

theorem continuousOn_chi : ContinuousOn S.chi (sphere (0 : ℂ) 1) :=
  (S.continuous_psi1.comp_continuousOn S.continuousOn_circleToTriangle).add
    (S.continuous_psi2.comp_continuousOn S.continuousOn_circleToTriangle)

theorem chi_mem_Icc {u : ℂ} (hu : u ∈ sphere (0 : ℂ) 1) : S.chi u ∈ Icc 0 1 := by
  have h1 := S.psi1_mem_Icc (S.circleToTriangle u)
  have h2 := S.psi2_mem_Icc (S.circleToTriangle u)
  refine ⟨add_nonneg h1.1 h2.1, ?_⟩
  by_cases hp1 : 0 < S.psi1 (S.circleToTriangle u)
  · have hm1 := shrunkBottomArc_mono S.hε0 (by linarith [S.hε0])
      (by linarith [S.hε_lt_x_div_8, S.hx.2])
      (S.mem_shrunkBottomArc_of_psi1_pos (S.circleToTriangle_mapsTo hu) hp1)
    have hp2 : S.psi2 (S.circleToTriangle u) = 0 := by
      by_contra hne
      have hp2' : 0 < S.psi2 (S.circleToTriangle u) := lt_of_le_of_ne h2.1 (Ne.symm hne)
      have hm2 := shrunkUpperLeftArc_mono S.hε0 (by linarith [S.hε0])
        (by linarith [S.hε_lt_x_div_8, S.hx.1])
        (S.mem_shrunkUpperLeftArc_of_psi2_pos (S.circleToTriangle_mapsTo hu) hp2')
      exact Set.disjoint_left.mp S.disjoint_shrunkBottom_upperLeft hm1 hm2
    unfold chi; linarith [h1.2]
  · have h10 : S.psi1 (S.circleToTriangle u) = 0 := le_antisymm (not_lt.mp hp1) h1.1
    unfold chi; linarith [h2.2]

/-- Closed angular support on `sphere 0 1` for collar 1 (shrunk bottom arc). -/
def arcSphere1 : Set ℂ :=
  {u ∈ sphere (0 : ℂ) 1 | S.circleToTriangle u ∈ shrunkBottomArc S.ε}

/-- Closed angular support on `sphere 0 1` for collar 2 (shrunk upper-left arc). -/
def arcSphere2 : Set ℂ :=
  {u ∈ sphere (0 : ℂ) 1 | S.circleToTriangle u ∈ shrunkUpperLeftArc S.x S.ε}

theorem arcSphere1_def :
    S.arcSphere1 = {u ∈ sphere (0 : ℂ) 1 | S.circleToTriangle u ∈ shrunkBottomArc S.ε} := rfl

theorem arcSphere2_def :
    S.arcSphere2 = {u ∈ sphere (0 : ℂ) 1 | S.circleToTriangle u ∈ shrunkUpperLeftArc S.x S.ε} :=
  rfl

/-- Closed collar around the shrunk bottom arc. -/
def collar1 : Set ℂ :=
  S.schoenflies ''
    {w : ℂ | 3 / 4 ≤ ‖w‖ ∧ ‖w‖ ≤ 3 / 2 ∧ (‖w‖⁻¹ : ℝ) • w ∈ S.arcSphere1}

/-- Closed collar around the shrunk upper-left arc. -/
def collar2 : Set ℂ :=
  S.schoenflies ''
    {w : ℂ | 3 / 4 ≤ ‖w‖ ∧ ‖w‖ ≤ 3 / 2 ∧ (‖w‖⁻¹ : ℝ) • w ∈ S.arcSphere2}

theorem collar1_def : S.collar1 =
    S.schoenflies ''
      {w : ℂ | 3 / 4 ≤ ‖w‖ ∧ ‖w‖ ≤ 3 / 2 ∧ (‖w‖⁻¹ : ℝ) • w ∈ S.arcSphere1} := rfl

theorem collar2_def : S.collar2 =
    S.schoenflies ''
      {w : ℂ | 3 / 4 ≤ ‖w‖ ∧ ‖w‖ ≤ 3 / 2 ∧ (‖w‖⁻¹ : ℝ) • w ∈ S.arcSphere2} := rfl

private lemma isClosed_arcSphere_helper {K : Set ℂ} (hK : IsClosed K) :
    IsClosed {u ∈ sphere (0 : ℂ) 1 | S.circleToTriangle u ∈ K} :=
  S.continuousOn_circleToTriangle.preimage_isClosed_of_isClosed isClosed_sphere hK

private lemma isClosed_collar_helper {A : Set ℂ} (hA : IsClosed A) :
    IsClosed (S.schoenflies ''
      {w : ℂ | 3 / 4 ≤ ‖w‖ ∧ ‖w‖ ≤ 3 / 2 ∧ (‖w‖⁻¹ : ℝ) • w ∈ A}) := by
  let B : Set ℂ := {w : ℂ | 3 / 4 ≤ ‖w‖ ∧ ‖w‖ ≤ 3 / 2}
  have hBc : IsClosed B :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hnorm_cont : ContinuousOn (fun w : ℂ ↦ (‖w‖⁻¹ : ℝ) • w) B :=
    (continuous_norm.continuousOn.inv₀ fun w hw ↦ by linarith [hw.1]).smul continuousOn_id
  let C : Set ℂ := {w : ℂ | 3 / 4 ≤ ‖w‖ ∧ ‖w‖ ≤ 3 / 2 ∧ (‖w‖⁻¹ : ℝ) • w ∈ A}
  have hset_closed : IsClosed C := by
    have heq : C = B ∩ (fun w : ℂ ↦ (‖w‖⁻¹ : ℝ) • w) ⁻¹' A := by
      ext w; simp only [C, B, mem_inter_iff, mem_ofPred_eq, mem_preimage, and_assoc]
    rw [heq]
    exact hnorm_cont.preimage_isClosed_of_isClosed hBc hA
  have hcomp : IsCompact C :=
    (isCompact_closedBall (0 : ℂ) (3 / 2)).of_isClosed_subset hset_closed
      fun w hw ↦ mem_closedBall_zero_iff.mpr hw.2.1
  exact (hcomp.image S.schoenflies.continuous).isClosed

theorem isClosed_collar1 : IsClosed S.collar1 :=
  S.isClosed_collar_helper (S.isClosed_arcSphere_helper (by
    rw [shrunkBottomArc_def]; exact (isCompact_segment_sa _ _).isClosed))

theorem isClosed_collar2 : IsClosed S.collar2 :=
  S.isClosed_collar_helper (S.isClosed_arcSphere_helper (by
    rw [shrunkUpperLeftArc_def]; exact (isCompact_segment_sa _ _).isClosed))

theorem disjoint_collars : Disjoint S.collar1 S.collar2 := by
  rw [Set.disjoint_left]
  rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hEq⟩
  have heq : w₁ = w₂ := S.schoenflies.injective hEq.symm
  subst heq
  exact Set.disjoint_left.mp S.disjoint_shrunkBottom_upperLeft hw₁.2.2.2 hw₂.2.2.2

theorem collar1_inter_frontier_subset :
    S.collar1 ∩ frontier S.Ω ⊆ closure S.Ω ∩ S.φ ⁻¹' shrunkBottomArc S.ε := by
  rintro z ⟨⟨w, hw, rfl⟩, hfr⟩
  rw [← S.schoenflies_image_sphere] at hfr
  obtain ⟨u, hu, huEq⟩ := hfr
  have hwu : w = u := S.schoenflies.injective huEq.symm
  subst hwu
  have hn : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hmem := hw.2.2.2
  simp only [hn, inv_one, one_smul, circleToTriangle] at hmem
  exact ⟨S.schoenflies_image_closedBall ▸ ⟨w, sphere_subset_closedBall hu, rfl⟩, hmem⟩

theorem collar2_inter_frontier_subset :
    S.collar2 ∩ frontier S.Ω ⊆ closure S.Ω ∩ S.φ ⁻¹' shrunkUpperLeftArc S.x S.ε := by
  rintro z ⟨⟨w, hw, rfl⟩, hfr⟩
  rw [← S.schoenflies_image_sphere] at hfr
  obtain ⟨u, hu, huEq⟩ := hfr
  have hwu : w = u := S.schoenflies.injective huEq.symm
  subst hwu
  have hn : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hmem := hw.2.2.2
  simp only [hn, inv_one, one_smul, circleToTriangle] at hmem
  exact ⟨S.schoenflies_image_closedBall ▸ ⟨w, sphere_subset_closedBall hu, rfl⟩, hmem⟩

/-- Star-shaped bumped unit ball `{w | w = 0 ∨ ‖w‖ < 1 + r * χ(w / ‖w‖)}`. -/
def bumpedBall (r : ℝ) : Set ℂ :=
  {w : ℂ | w = 0 ∨ ‖w‖ < 1 + r * S.chi ((‖w‖⁻¹ : ℝ) • w)}

/-- Schoenflies image of `bumpedBall r`. -/
def bumpedDom (r : ℝ) : Set ℂ := S.schoenflies '' S.bumpedBall r

theorem bumpedBall_def (r : ℝ) :
    S.bumpedBall r =
      {w : ℂ | w = 0 ∨ ‖w‖ < 1 + r * S.chi ((‖w‖⁻¹ : ℝ) • w)} := rfl

@[simp] theorem bumpedDom_def (r : ℝ) : S.bumpedDom r = S.schoenflies '' S.bumpedBall r := rfl

theorem unit_dir_mem_sphere {w : ℂ} (hw : w ≠ 0) :
    (‖w‖⁻¹ : ℝ) • w ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hw)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

theorem ball_subset_bumpedBall {r : ℝ} (hr : 0 ≤ r) : ball (0 : ℂ) 1 ⊆ S.bumpedBall r := by
  intro w hw
  by_cases hw0 : w = 0
  · exact Or.inl hw0
  · right
    have hchi := (S.chi_mem_Icc (unit_dir_mem_sphere hw0)).1
    have hnorm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    nlinarith

theorem bumpedBall_subset_closedBall {r : ℝ} (hr : 0 ≤ r) :
    S.bumpedBall r ⊆ closedBall (0 : ℂ) (1 + r) := by
  intro w hw
  rw [mem_closedBall_zero_iff]
  rcases hw with rfl | hlt
  · simp; linarith
  · by_cases hw0 : w = 0
    · simp [hw0]; linarith
    · have hchi := (S.chi_mem_Icc (unit_dir_mem_sphere hw0)).2
      nlinarith

theorem Ω_subset_bumpedDom {r : ℝ} (hr : 0 ≤ r) : S.Ω ⊆ S.bumpedDom r := by
  rw [← S.schoenflies_image_ball]
  exact Set.image_mono (S.ball_subset_bumpedBall hr)

theorem bumpedDom_subset_union_collars {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 4) :
    S.bumpedDom r ⊆ S.Ω ∪ S.collar1 ∪ S.collar2 := by
  rintro _ ⟨w, hw, rfl⟩
  by_cases hlt1 : ‖w‖ < 1
  · exact Or.inl (Or.inl (S.schoenflies_image_ball ▸ ⟨w, mem_ball_zero_iff.mpr hlt1, rfl⟩))
  · push Not at hlt1
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hlt1; linarith
    have hw_lt : ‖w‖ < 1 + r * S.chi ((‖w‖⁻¹ : ℝ) • w) := hw.resolve_left hw0
    have hunit : (‖w‖⁻¹ : ℝ) • w ∈ sphere (0 : ℂ) 1 := unit_dir_mem_sphere hw0
    have hchi_le := (S.chi_mem_Icc hunit).2
    have hchi_pos : 0 < S.chi ((‖w‖⁻¹ : ℝ) • w) := by nlinarith
    have hnorm32 : ‖w‖ ≤ 3 / 2 := by nlinarith
    have hnorm34 : 3 / 4 ≤ ‖w‖ := by linarith
    have hfr := S.circleToTriangle_mapsTo hunit
    unfold chi at hchi_pos
    rcases lt_or_ge 0 (S.psi1 (S.circleToTriangle ((‖w‖⁻¹ : ℝ) • w))) with hp1 | hp1
    · left; right
      refine ⟨w, ⟨hnorm34, hnorm32, hunit, ?_⟩, rfl⟩
      exact shrunkBottomArc_mono S.hε0 (by linarith [S.hε0])
        (by linarith [S.hε_lt_x_div_8, S.hx.2])
        (S.mem_shrunkBottomArc_of_psi1_pos hfr hp1)
    · right
      have hp2 : 0 < S.psi2 (S.circleToTriangle ((‖w‖⁻¹ : ℝ) • w)) := by linarith
      refine ⟨w, ⟨hnorm34, hnorm32, hunit, ?_⟩, rfl⟩
      exact shrunkUpperLeftArc_mono S.hε0 (by linarith [S.hε0])
        (by linarith [S.hε_lt_x_div_8, S.hx.1])
        (S.mem_shrunkUpperLeftArc_of_psi2_pos hfr hp2)

/-- Minimum Euclidean distance from `e '' {1 + r ≤ ‖w‖ ≤ 3/2}` to `closure Ω`. -/
def bumpDist (r : ℝ) : ℝ :=
  sInf ((fun w : ℂ ↦ Metric.infDist (S.schoenflies w) (closure S.Ω)) ''
    {w : ℂ | 1 + r ≤ ‖w‖ ∧ ‖w‖ ≤ 3 / 2})

/-- Minimum Euclidean distance from `e '' closedBall 0 (1 - r)` to `Ωᶜ`. -/
def innerDist (r : ℝ) : ℝ :=
  sInf ((fun w : ℂ ↦ Metric.infDist (S.schoenflies w) S.Ωᶜ) '' closedBall (0 : ℂ) (1 - r))

theorem bumpDist_def (r : ℝ) : S.bumpDist r =
    sInf ((fun w : ℂ ↦ Metric.infDist (S.schoenflies w) (closure S.Ω)) ''
      {w : ℂ | 1 + r ≤ ‖w‖ ∧ ‖w‖ ≤ 3 / 2}) := rfl

theorem innerDist_def (r : ℝ) : S.innerDist r =
    sInf ((fun w : ℂ ↦ Metric.infDist (S.schoenflies w) S.Ωᶜ) ''
      closedBall (0 : ℂ) (1 - r)) := rfl

theorem bumpDist_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 4) : 0 < S.bumpDist r := by
  let K : Set ℂ := {w : ℂ | 1 + r ≤ ‖w‖ ∧ ‖w‖ ≤ 3 / 2}
  have hKcl : IsClosed K :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hKcpt : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) (3 / 2)).of_isClosed_subset hKcl
      fun w hw ↦ mem_closedBall_zero_iff.mpr hw.2
  have hKne : K.Nonempty := ⟨((1 + r : ℝ) : ℂ), by
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith⟩
  let f : ℂ → ℝ := fun w ↦ Metric.infDist (S.schoenflies w) (closure S.Ω)
  have hf : Continuous f :=
    Metric.continuous_infDist_pt (closure S.Ω) |>.comp S.schoenflies.continuous
  obtain ⟨w₀, hw₀, hmin⟩ := hKcpt.exists_isMinOn hKne hf.continuousOn
  have hle : f w₀ ≤ S.bumpDist r :=
    le_csInf (hKne.image f) (by rintro _ ⟨w, hw, rfl⟩; exact hmin hw)
  have hpos : 0 < f w₀ := by
    have hnot : S.schoenflies w₀ ∉ closure S.Ω := by
      rw [← S.schoenflies_image_closedBall]
      rintro ⟨u, hu, hEq⟩
      have hwu : w₀ = u := S.schoenflies.injective hEq.symm
      rw [hwu] at hw₀
      have := mem_closedBall_zero_iff.mp hu
      linarith [hw₀.1]
    have hne_cl : (closure S.Ω).Nonempty := S.hΩ.isConnected.nonempty.closure
    exact (isClosed_closure.notMem_iff_infDist_pos hne_cl).mp hnot
  exact lt_of_lt_of_le hpos hle

theorem bumpDist_le_infDist {r : ℝ} {w : ℂ} (h1 : 1 + r ≤ ‖w‖) (h2 : ‖w‖ ≤ 3 / 2) :
    S.bumpDist r ≤ Metric.infDist (S.schoenflies w) (closure S.Ω) :=
  csInf_le ⟨0, by rintro _ ⟨u, _, rfl⟩; exact Metric.infDist_nonneg⟩
    ⟨w, ⟨h1, h2⟩, rfl⟩

theorem bumpDist_mono {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (hr₂ : r₂ ≤ 1 / 4) :
    S.bumpDist r₁ ≤ S.bumpDist r₂ := by
  have hne : ({w : ℂ | 1 + r₂ ≤ ‖w‖ ∧ ‖w‖ ≤ 3 / 2}).Nonempty :=
    ⟨((1 + max r₂ 0 : ℝ) : ℂ), by
      refine ⟨?_, ?_⟩ <;>
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [le_max_right r₂ 0])]
      · linarith [le_max_left r₂ 0]
      · have : max r₂ 0 ≤ 1 / 4 := max_le hr₂ (by norm_num); linarith⟩
  exact csInf_le_csInf ⟨0, by rintro _ ⟨u, _, rfl⟩; exact Metric.infDist_nonneg⟩
    (hne.image _) (Set.image_mono fun w hw ↦ ⟨by linarith [hw.1], hw.2⟩)

theorem innerDist_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) : 0 < S.innerDist r := by
  have hKcpt : IsCompact (closedBall (0 : ℂ) (1 - r)) := isCompact_closedBall 0 (1 - r)
  have hKne : (closedBall (0 : ℂ) (1 - r)).Nonempty :=
    ⟨0, mem_closedBall_zero_iff.mpr (by simp; linarith)⟩
  let f : ℂ → ℝ := fun w ↦ Metric.infDist (S.schoenflies w) S.Ωᶜ
  have hf : Continuous f := Metric.continuous_infDist_pt S.Ωᶜ |>.comp S.schoenflies.continuous
  obtain ⟨w₀, hw₀, hmin⟩ := hKcpt.exists_isMinOn hKne hf.continuousOn
  have hle : f w₀ ≤ S.innerDist r :=
    le_csInf (hKne.image f) (by rintro _ ⟨w, hw, rfl⟩; exact hmin hw)
  have hpos : 0 < f w₀ := by
    have hΩw : S.schoenflies w₀ ∈ S.Ω := S.schoenflies_image_ball ▸
      ⟨w₀, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw₀]), rfl⟩
    have hcompl_ne : S.Ωᶜ.Nonempty := by
      refine ⟨S.schoenflies 2, fun h ↦ ?_⟩
      rw [← S.schoenflies_image_ball] at h
      obtain ⟨u, hu, hEq⟩ := h
      have h2u : (2 : ℂ) = u := S.schoenflies.injective hEq.symm
      rw [← h2u, mem_ball_zero_iff] at hu; norm_num at hu
    exact (S.hΩ.isOpen.isClosed_compl.notMem_iff_infDist_pos hcompl_ne).mp (not_not.mpr hΩw)
  exact lt_of_lt_of_le hpos hle

theorem innerDist_le_infDist {r : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 1 - r) :
    S.innerDist r ≤ Metric.infDist (S.schoenflies w) S.Ωᶜ :=
  csInf_le ⟨0, by rintro _ ⟨u, _, rfl⟩; exact Metric.infDist_nonneg⟩
    ⟨w, mem_closedBall_zero_iff.mpr hw, rfl⟩

theorem innerDist_mono {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (hr₂ : r₂ ≤ 1 / 2) :
    S.innerDist r₁ ≤ S.innerDist r₂ := by
  have hne : (closedBall (0 : ℂ) (1 - r₂)).Nonempty :=
    ⟨0, mem_closedBall_zero_iff.mpr (by simp; linarith)⟩
  exact csInf_le_csInf ⟨0, by rintro _ ⟨u, _, rfl⟩; exact Metric.infDist_nonneg⟩
    (hne.image _) (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith)))

/-- Adaptive bump radius `bumpR δ → 0⁺` satisfying `3 * δ ≤ bumpDist (bumpR δ)` for
small `δ`. -/
def bumpR (δ : ℝ) : ℝ :=
  @ite ℝ (∃ r ∈ Ioc (0 : ℝ) (1 / 4), 3 * δ ≤ S.bumpDist r) (Classical.propDecidable _)
    (min (1 / 4) (2 * sInf {r ∈ Ioc (0 : ℝ) (1 / 4) | 3 * δ ≤ S.bumpDist r})) (1 / 4)

/-- Adaptive inner margin `innerR δ → 0⁺` satisfying `3 * δ ≤ innerDist (innerR δ)` for
small `δ`. -/
def innerR (δ : ℝ) : ℝ :=
  @ite ℝ (∃ r ∈ Ioc (0 : ℝ) (1 / 2), 3 * δ ≤ S.innerDist r) (Classical.propDecidable _)
    (min (1 / 2) (2 * sInf {r ∈ Ioc (0 : ℝ) (1 / 2) | 3 * δ ≤ S.innerDist r})) (1 / 2)

theorem bumpR_def (δ : ℝ) : S.bumpR δ =
    @ite ℝ (∃ r ∈ Ioc (0 : ℝ) (1 / 4), 3 * δ ≤ S.bumpDist r) (Classical.propDecidable _)
      (min (1 / 4) (2 * sInf {r ∈ Ioc (0 : ℝ) (1 / 4) | 3 * δ ≤ S.bumpDist r})) (1 / 4) := rfl

theorem innerR_def (δ : ℝ) : S.innerR δ =
    @ite ℝ (∃ r ∈ Ioc (0 : ℝ) (1 / 2), 3 * δ ≤ S.innerDist r) (Classical.propDecidable _)
      (min (1 / 2) (2 * sInf {r ∈ Ioc (0 : ℝ) (1 / 2) | 3 * δ ≤ S.innerDist r})) (1 / 2) := rfl

private lemma adaptive_radius_props {Rmax : ℝ} (hRmax : 0 < Rmax) {g : ℝ → ℝ}
    (hg_pos : ∀ r ∈ Ioc 0 Rmax, 0 < g r)
    (hg_mono : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ ≤ Rmax → g r₁ ≤ g r₂)
    (hg_zero : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    let rad : ℝ → ℝ := fun δ ↦
      @ite ℝ (∃ r ∈ Ioc 0 Rmax, 3 * δ ≤ g r) (Classical.propDecidable _)
        (min Rmax (2 * sInf {r ∈ Ioc 0 Rmax | 3 * δ ≤ g r})) Rmax
    Tendsto rad (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ δ in 𝓝[>] 0, 0 < rad δ ∧ rad δ ≤ Rmax ∧ 3 * δ ≤ g (rad δ) := by
  intro rad
  have h1 : Tendsto rad (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    let r₀ : ℝ := min Rmax (η / 3)
    have hr₀_pos : 0 < r₀ := lt_min hRmax (by positivity)
    have hr₀_le : r₀ ≤ Rmax := min_le_left _ _
    have hg₀ : 0 < g r₀ := hg_pos r₀ ⟨hr₀_pos, hr₀_le⟩
    filter_upwards [Ioo_mem_nhdsGT (div_pos hg₀ three_pos)] with δ hδ
    have hδ3 : 3 * δ ≤ g r₀ := by linarith [hδ.2]
    have hex : ∃ r ∈ Ioc 0 Rmax, 3 * δ ≤ g r := ⟨r₀, ⟨hr₀_pos, hr₀_le⟩, hδ3⟩
    have hinf_nonneg : 0 ≤ sInf {r ∈ Ioc 0 Rmax | 3 * δ ≤ g r} :=
      le_csInf ⟨r₀, ⟨hr₀_pos, hr₀_le⟩, hδ3⟩ fun _ hr ↦ hr.1.1.le
    have hinf_le : sInf {r ∈ Ioc 0 Rmax | 3 * δ ≤ g r} ≤ r₀ :=
      csInf_le ⟨0, fun _ hr ↦ hr.1.1.le⟩ ⟨⟨hr₀_pos, hr₀_le⟩, hδ3⟩
    have hrad_eq : rad δ = min Rmax (2 * sInf {r ∈ Ioc 0 Rmax | 3 * δ ≤ g r}) := by
      simp only [rad, hex, ↓reduceIte]
    rw [Real.dist_eq, sub_zero, hrad_eq, abs_of_nonneg (le_min hRmax.le (by linarith))]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith [min_le_right Rmax (η / 3)])
  have h2 : ∀ᶠ δ in 𝓝[>] 0, 0 < rad δ ∧ rad δ ≤ Rmax ∧ 3 * δ ≤ g (rad δ) := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos (hg_pos Rmax ⟨hRmax, le_rfl⟩) three_pos)] with δ hδ
    have hδ3 : 3 * δ ≤ g Rmax := by linarith [hδ.2]
    have hex : ∃ r ∈ Ioc 0 Rmax, 3 * δ ≤ g r := ⟨Rmax, ⟨hRmax, le_rfl⟩, hδ3⟩
    have hrad_eq : rad δ = min Rmax (2 * sInf {r ∈ Ioc 0 Rmax | 3 * δ ≤ g r}) := by
      simp only [rad, hex, ↓reduceIte]
    rw [hrad_eq]
    have hS_ne : ({r ∈ Ioc 0 Rmax | 3 * δ ≤ g r}).Nonempty := ⟨Rmax, ⟨hRmax, le_rfl⟩, hδ3⟩
    set s := sInf {r ∈ Ioc 0 Rmax | 3 * δ ≤ g r}
    have hs_pos : 0 < s := by
      have hev := (Metric.tendsto_nhds.mp hg_zero) (3 * δ) (by linarith [hδ.1])
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨c, hcpos, hc⟩ := hev
      have hc' : 0 < min c Rmax := lt_min hcpos hRmax
      refine lt_of_lt_of_le (half_pos hc') (le_csInf hS_ne fun r hr ↦ ?_)
      by_contra hlt
      push Not at hlt
      have hr_ball : dist r 0 < c := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr.1.1]
        linarith [min_le_left c Rmax]
      have hgr := hc hr_ball hr.1.1
      rw [Real.dist_eq, sub_zero, abs_of_pos (hg_pos r hr.1)] at hgr
      linarith [hr.2]
    refine ⟨lt_min hRmax (by linarith), min_le_left _ _, ?_⟩
    rcases le_or_gt Rmax (2 * s) with hle | hgt
    · rw [min_eq_left hle]; exact hδ3
    · rw [min_eq_right hgt.le]
      obtain ⟨r, hr, hr_lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : s < 2 * s)
      exact hr.2.trans (hg_mono r (2 * s) hr_lt.le hgt.le)
  exact ⟨h1, h2⟩

theorem tendsto_bumpDist_zero : Tendsto S.bumpDist (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨c, hcpos, hc⟩ :=
    Metric.continuousAt_iff.mp S.schoenflies.continuous.continuousAt η hη
  filter_upwards [Ioo_mem_nhdsGT (lt_min hcpos (show (0 : ℝ) < 1 / 4 by norm_num))] with r hr
  have hr4 : r ≤ 1 / 4 := (lt_of_lt_of_le hr.2 (min_le_right _ _)).le
  have hr_c : r < c := lt_of_lt_of_le hr.2 (min_le_left _ _)
  rw [Real.dist_eq, sub_zero, abs_of_pos (S.bumpDist_pos hr.1 hr4)]
  have hle := S.bumpDist_le_infDist (r := r) (w := ((1 + r : ℝ) : ℂ))
    (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1])])
    (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1])]; linarith)
  have h1mem : S.schoenflies 1 ∈ closure S.Ω :=
    S.schoenflies_image_closedBall ▸ ⟨1, mem_closedBall_zero_iff.mpr (by simp), rfl⟩
  have hinf := Metric.infDist_le_dist_of_mem (x := S.schoenflies ((1 + r : ℝ) : ℂ)) h1mem
  have hdist : dist (((1 + r : ℝ) : ℂ)) 1 < c := by
    rw [Complex.dist_eq, show (((1 + r : ℝ) : ℂ) - 1) = (r : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr_c
  exact lt_of_le_of_lt (hle.trans hinf) (hc hdist)

theorem tendsto_innerDist_zero : Tendsto S.innerDist (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨c, hcpos, hc⟩ :=
    Metric.continuousAt_iff.mp S.schoenflies.continuous.continuousAt η hη
  filter_upwards [Ioo_mem_nhdsGT (lt_min hcpos (show (0 : ℝ) < 1 / 2 by norm_num))] with r hr
  have hr2 : r ≤ 1 / 2 := (lt_of_lt_of_le hr.2 (min_le_right _ _)).le
  have hr_c : r < c := lt_of_lt_of_le hr.2 (min_le_left _ _)
  rw [Real.dist_eq, sub_zero, abs_of_pos (S.innerDist_pos hr.1 hr2)]
  have hle := S.innerDist_le_infDist (r := r) (w := ((1 - r : ℝ) : ℂ))
    (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)])
  have h1mem : S.schoenflies 1 ∈ S.Ωᶜ := by
    intro hΩ
    rw [← S.schoenflies_image_ball] at hΩ
    obtain ⟨u, hu, hEq⟩ := hΩ
    have h1u : (1 : ℂ) = u := S.schoenflies.injective hEq.symm
    rw [← h1u, mem_ball_zero_iff] at hu; norm_num at hu
  have hinf := Metric.infDist_le_dist_of_mem (x := S.schoenflies ((1 - r : ℝ) : ℂ)) h1mem
  have hdist : dist (((1 - r : ℝ) : ℂ)) 1 < c := by
    rw [Complex.dist_eq, show (((1 - r : ℝ) : ℂ) - 1) = (-r : ℂ) by push_cast; ring,
      norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr_c
  exact lt_of_le_of_lt (hle.trans hinf) (hc hdist)

theorem bumpR_props :
    Tendsto S.bumpR (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ δ in 𝓝[>] 0,
      0 < S.bumpR δ ∧ S.bumpR δ ≤ 1 / 4 ∧ 3 * δ ≤ S.bumpDist (S.bumpR δ) :=
  adaptive_radius_props (by norm_num) (fun _ hr ↦ S.bumpDist_pos hr.1 hr.2)
    (fun _ _ h1 h2 ↦ S.bumpDist_mono h1 h2) S.tendsto_bumpDist_zero

theorem innerR_props :
    Tendsto S.innerR (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ δ in 𝓝[>] 0,
      0 < S.innerR δ ∧ S.innerR δ ≤ 1 / 2 ∧ 3 * δ ≤ S.innerDist (S.innerR δ) :=
  adaptive_radius_props (by norm_num) (fun _ hr ↦ S.innerDist_pos hr.1 hr.2)
    (fun _ _ h1 h2 ↦ S.innerDist_mono h1 h2) S.tendsto_innerDist_zero

/-- Finite set of lattice sites whose `δ`-Voronoi cell is contained in `bumpedDom (bumpR δ)`. -/
def approxSites (δ : ℝ) : Finset (ℤ × ℤ) :=
  if hδ : 0 < δ then
    @Finset.filter (ℤ × ℤ)
      (fun q ↦ triangularVoronoiCell δ q ⊆ S.bumpedDom (S.bumpR δ))
      (fun _ ↦ Classical.propDecidable _)
      (finite_triangularVoronoiCell_inter_of_isBounded hδ
        (((isCompact_closedBall (0 : ℂ) (3 / 2)).image
          S.schoenflies.continuous).isBounded)).toFinset
  else ∅

theorem mem_approxSites_iff {δ : ℝ} (hδ : 0 < δ)
    (hb0 : 0 ≤ S.bumpR δ) (hb1 : S.bumpR δ ≤ 1 / 4) {q : ℤ × ℤ} :
    q ∈ S.approxSites δ ↔ triangularVoronoiCell δ q ⊆ S.bumpedDom (S.bumpR δ) := by
  simp only [approxSites, hδ, ↓reduceDIte, Finset.mem_filter, Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq, and_iff_right_iff_imp]
  intro hsub
  have hc_mem : (δ : ℂ) * triangularEmbed q ∈ triangularVoronoiCell δ q := by simp
  obtain ⟨w, hw, hEq⟩ := hsub hc_mem
  have hw32 : w ∈ closedBall (0 : ℂ) (3 / 2) :=
    Metric.closedBall_subset_closedBall (by linarith) (S.bumpedBall_subset_closedBall hb0 hw)
  exact ⟨(δ : ℂ) * triangularEmbed q, hc_mem, ⟨w, hw32, hEq⟩⟩

/-- Base site containing the interior point `e 0 ∈ Ω`. -/
def baseSite (δ : ℝ) : ℤ × ℤ :=
  if hδ : 0 < δ then
    Classical.choose (Set.mem_iUnion.mp
      ((iUnion_triangularVoronoiCell hδ).symm ▸ Set.mem_univ (S.schoenflies 0)))
  else (0, 0)

theorem baseSite_spec {δ : ℝ} (hδ : 0 < δ) :
    S.schoenflies 0 ∈ triangularVoronoiCell δ (S.baseSite δ) := by
  simp only [baseSite, hδ, ↓reduceDIte]
  exact Classical.choose_spec (Set.mem_iUnion.mp
    ((iUnion_triangularVoronoiCell hδ).symm ▸ Set.mem_univ (S.schoenflies 0)))

/-- Approximating hexagonal Jordan domain
`approxDom δ := primalComp (approxSites δ) (baseSite δ)`. -/
def approxDom (δ : ℝ) : Finset (ℤ × ℤ) :=
  primalComp (S.approxSites δ) (S.baseSite δ)

theorem approxDom_def (δ : ℝ) :
    S.approxDom δ = primalComp (S.approxSites δ) (S.baseSite δ) := rfl

theorem approxDom_subset_approxSites (δ : ℝ) : S.approxDom δ ⊆ S.approxSites δ := fun _ h ↦
  (mem_primalComp_iff.mp h).1

/-- Every site whose Voronoi cell meets `e '' closedBall 0 (1 - innerR δ)` lies in
`approxDom δ`. -/
theorem mem_approxDom_of_inner {δ : ℝ} (hδ : 0 < δ)
    (hb0 : 0 ≤ S.bumpR δ) (hb1 : S.bumpR δ ≤ 1 / 4)
    (hi0 : 0 < S.innerR δ) (hi1 : S.innerR δ ≤ 1 / 2)
    (hi3 : 3 * δ ≤ S.innerDist (S.innerR δ))
    {q : ℤ × ℤ} (hq : (triangularVoronoiCell δ q ∩
      S.schoenflies '' closedBall (0 : ℂ) (1 - S.innerR δ)).Nonempty) :
    q ∈ S.approxDom δ := by
  have hall_in : ∀ p : ℤ × ℤ, (triangularVoronoiCell δ p ∩
      S.schoenflies '' closedBall (0 : ℂ) (1 - S.innerR δ)).Nonempty →
      p ∈ S.approxSites δ := by
    rintro p ⟨z₀, hz₀p, ⟨w₀, hw₀, rfl⟩⟩
    rw [S.mem_approxSites_iff hδ hb0 hb1]
    intro z hzp
    have hinf := S.innerDist_le_infDist (mem_closedBall_zero_iff.mp hw₀)
    have hdiam : dist z (S.schoenflies w₀) < 3 * δ := by
      have h1 := dist_le_div_sqrt_three_of_mem_triangularVoronoiCell hδ hzp
      have h2 := dist_le_div_sqrt_three_of_mem_triangularVoronoiCell hδ hz₀p
      have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      have hsqrt : (1 : ℝ) ≤ Real.sqrt 3 := by nlinarith [hsq3, sqrt3_pos_sa]
      have hdiv : δ / Real.sqrt 3 ≤ δ := (div_le_iff₀ sqrt3_pos_sa).mpr (by nlinarith)
      calc dist z (S.schoenflies w₀)
          ≤ dist z ((δ : ℂ) * triangularEmbed p) +
            dist ((δ : ℂ) * triangularEmbed p) (S.schoenflies w₀) := dist_triangle _ _ _
        _ = dist z ((δ : ℂ) * triangularEmbed p) +
            dist (S.schoenflies w₀) ((δ : ℂ) * triangularEmbed p) := by
              rw [dist_comm _ (S.schoenflies w₀)]
        _ ≤ δ / Real.sqrt 3 + δ / Real.sqrt 3 := add_le_add h1 h2
        _ < 3 * δ := by linarith
    have hzΩ : z ∈ S.Ω := by
      by_contra hnot
      have hle := Metric.infDist_le_dist_of_mem (x := S.schoenflies w₀) (Set.mem_compl hnot)
      rw [dist_comm] at hle; linarith
    exact S.Ω_subset_bumpedDom hb0 hzΩ
  obtain ⟨z₁, hz₁q, ⟨w₁, hw₁, rfl⟩⟩ := hq
  let γ : ℝ → ℂ := fun t ↦ S.schoenflies (t • w₁)
  have hγc : ContinuousOn γ (Icc 0 1) :=
    (S.schoenflies.continuous.comp (continuous_id.smul continuous_const)).continuousOn
  have hγ0 : γ 0 ∈ triangularVoronoiCell δ (S.baseSite δ) := by simpa [γ] using S.baseSite_spec hδ
  have hγ1 : γ 1 ∈ triangularVoronoiCell δ q := by simpa [γ] using hz₁q
  obtain ⟨w, hw⟩ := exists_walk_along_path hδ hγc hγ0 hγ1
  refine mem_primalComp_iff.mpr
    ⟨hall_in q ⟨S.schoenflies w₁, hz₁q, ⟨w₁, hw₁, rfl⟩⟩, w, fun p hp ↦ hall_in p ?_⟩
  obtain ⟨y, hyp, t, ht, rfl⟩ := hw p hp
  refine ⟨γ t, hyp, t • w₁, ?_, rfl⟩
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
  have hw₁' : ‖w₁‖ ≤ 1 - S.innerR δ := mem_closedBall_zero_iff.mp hw₁
  nlinarith [ht.2, norm_nonneg w₁]

/-- For all small `δ > 0`, `approxDom δ` is a hexagonal Jordan domain! -/
theorem isHexJordanDomain_approxDom :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsHexJordanDomain (S.approxDom δ) := by
  filter_upwards [self_mem_nhdsWithin, S.bumpR_props.2, S.innerR_props.2] with δ hδ hb hi
  have hb0 : 0 ≤ S.bumpR δ := hb.1.le
  have hb1 : S.bumpR δ ≤ 1 / 4 := hb.2.1
  have hbase_in : S.baseSite δ ∈ S.approxSites δ :=
    (S.approxDom_subset_approxSites δ) (S.mem_approxDom_of_inner hδ hb0 hb1 hi.1 hi.2.1 hi.2.2
      ⟨S.schoenflies 0, S.baseSite_spec hδ, 0,
        mem_closedBall_zero_iff.mpr (by simp; linarith [hi.2.1]), rfl⟩)
  let M : ℕ := (S.approxSites δ).sup (fun p ↦ max p.1.natAbs p.2.natAbs) + 1
  let B : Finset (ℤ × ℤ) := (hexRhombus (2 * M)).image (· + (-(M : ℤ), -(M : ℤ)))
  have hB : IsHexJordanDomain B :=
    isHexJordanDomain_translate (isHexJordanDomain_hexRhombus (2 * M)) _
  have hQ_sub_B : S.approxSites δ ⊆ B := by
    intro p hp
    have hle := Finset.le_sup (f := fun q : ℤ × ℤ ↦ max q.1.natAbs q.2.natAbs) hp
    have h1 : p.1.natAbs ≤ M := le_trans (le_max_left _ _) (le_trans hle (Nat.le_succ _))
    have h2 : p.2.natAbs ≤ M := le_trans (le_max_right _ _) (le_trans hle (Nat.le_succ _))
    refine Finset.mem_image.mpr
      ⟨(p.1 + M, p.2 + M), ?_, Prod.ext (by dsimp; ring) (by dsimp; ring)⟩
    rw [mem_hexRhombus_iff]; omega
  let P : Finset (ℤ × ℤ) := B \ S.approxSites δ
  have hBP : B \ P = S.approxSites δ := Finset.sdiff_sdiff_eq_self hQ_sub_B
  have hB_bdd :
      Bornology.IsBounded (S.schoenflies.symm '' ⋃ p ∈ B, triangularVoronoiCell δ p) := by
    have hK : IsCompact (⋃ p ∈ B, triangularVoronoiCell δ p) :=
      B.finite_toSet.isCompact_biUnion fun p _ ↦
        (isCompact_closedBall ((δ : ℂ) * triangularEmbed p) δ).of_isClosed_subset
          (isClosed_triangularVoronoiCell δ p)
          fun z hz ↦ mem_closedBall.mpr (dist_le_of_mem_triangularVoronoiCell hδ hz)
    exact (hK.image S.schoenflies.symm.continuous).isBounded
  obtain ⟨R, hR⟩ := hB_bdd.subset_closedBall (0 : ℂ)
  have hP_reach : ∀ u ∈ P, ∃ v ∉ B, ∃ w : SimpleGraph.triangularLatticeGraph.Walk u v,
      ∀ x ∈ w.support, x ∈ P ∨ x ∉ B := by
    intro u hu
    have hu_notQ : u ∉ S.approxSites δ := (Finset.mem_sdiff.mp hu).2
    rw [S.mem_approxSites_iff hδ hb0 hb1, Set.not_subset] at hu_notQ
    obtain ⟨z₀, hz₀u, hz₀_out⟩ := hu_notQ
    set w₀ : ℂ := S.schoenflies.symm z₀
    have hw₀_out : w₀ ∉ S.bumpedBall (S.bumpR δ) := fun h ↦
      hz₀_out ⟨w₀, h, S.schoenflies.apply_symm_apply z₀⟩
    have hw₀_ne : w₀ ≠ 0 := fun h ↦ hw₀_out (Or.inl h)
    have hw₀_ge : 1 + S.bumpR δ * S.chi ((‖w₀‖⁻¹ : ℝ) • w₀) ≤ ‖w₀‖ := by
      by_contra hlt; push Not at hlt; exact hw₀_out (Or.inr hlt)
    have hnorm0 : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
    let L : ℝ := max 1 ((max R 0 + 1) / ‖w₀‖)
    let γ : ℝ → ℂ := fun t ↦ S.schoenflies ((1 + L * t) • w₀)
    have hγc : ContinuousOn γ (Icc 0 1) :=
      (S.schoenflies.continuous.comp ((continuous_const.add
        (continuous_const.mul continuous_id)).smul continuous_const)).continuousOn
    have hγ0 : γ 0 ∈ triangularVoronoiCell δ u := by simpa [γ, w₀] using hz₀u
    obtain ⟨v, hv⟩ :=
      Set.mem_iUnion.mp ((iUnion_triangularVoronoiCell hδ).symm ▸ Set.mem_univ (γ 1))
    have hv_notB : v ∉ B := by
      intro hvB
      have hmem : S.schoenflies.symm (γ 1) ∈ closedBall (0 : ℂ) R :=
        hR ⟨γ 1, Set.mem_biUnion hvB hv, rfl⟩
      rw [mem_closedBall_zero_iff] at hmem
      have heq : S.schoenflies.symm (γ 1) = (1 + L) • w₀ := by simp [γ]
      rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)] at hmem
      have hL_ge : (max R 0 + 1) / ‖w₀‖ ≤ L := le_max_right _ _
      have hmul : max R 0 + 1 ≤ L * ‖w₀‖ := (div_le_iff₀ hnorm0).mp hL_ge
      linarith [le_max_left R 0]
    obtain ⟨w, hw⟩ := exists_walk_along_path hδ hγc hγ0 hv
    refine ⟨v, hv_notB, w, fun x hx ↦ ?_⟩
    by_cases hxB : x ∈ B
    · left
      refine Finset.mem_sdiff.mpr ⟨hxB, fun hxQ ↦ ?_⟩
      obtain ⟨y, hyx, t, ht, rfl⟩ := hw x hx
      have hy_in := (S.mem_approxSites_iff hδ hb0 hb1).mp hxQ hyx
      obtain ⟨w₁, hw₁, hEq⟩ := hy_in
      have hw₁_eq : w₁ = (1 + L * t) • w₀ := S.schoenflies.injective hEq
      have hpos : 0 < 1 + L * t := by
        have hL0 : 0 ≤ L := le_trans zero_le_one (le_max_left _ _)
        nlinarith [ht.1]
      have hge1 : 1 ≤ 1 + L * t := by
        have hL0 : 0 ≤ L := le_trans zero_le_one (le_max_left _ _)
        nlinarith [ht.1]
      have hw₁_ne : w₁ ≠ 0 := by rw [hw₁_eq]; exact smul_ne_zero hpos.ne' hw₀_ne
      have hdir : (‖w₁‖⁻¹ : ℝ) • w₁ = (‖w₀‖⁻¹ : ℝ) • w₀ := by
        rw [hw₁_eq, norm_smul, Real.norm_of_nonneg hpos.le, mul_inv, smul_smul]
        congr 1; field_simp [hpos.ne', hnorm0.ne']
      have hlt := hw₁.resolve_left hw₁_ne
      rw [hdir, hw₁_eq, norm_smul, Real.norm_of_nonneg hpos.le] at hlt
      nlinarith
    · exact Or.inr hxB
  rw [approxDom_def, ← hBP]
  exact isHexJordanDomain_primalComp hB Finset.sdiff_subset hP_reach (hBP.symm ▸ hbase_in)

theorem voronoi_subset_union_collars {δ : ℝ} (hδ : 0 < δ)
    (hb0 : 0 < S.bumpR δ) (hb1 : S.bumpR δ ≤ 1 / 4)
    {q : ℤ × ℤ} (hq : q ∈ S.approxDom δ) :
    triangularVoronoiCell δ q ⊆ S.Ω ∪ S.collar1 ∪ S.collar2 :=
  ((S.mem_approxSites_iff hδ hb0.le hb1).mp (S.approxDom_subset_approxSites δ hq)).trans
    (S.bumpedDom_subset_union_collars hb0 hb1)

/-- For any boundary edge `e` of `approxDom δ`, its exterior face `hexRight e` is NOT in
`approxSites δ` (so `cell δ (hexRight e)` contains a point outside `bumpedDom (bumpR δ)`). -/
theorem hexRight_notMem_approxSites {δ : ℝ} {e : HexDirEdge}
    (he : e ∈ bdryEdges (S.approxDom δ)) :
    hexRight e ∉ S.approxSites δ := by
  intro hRQ
  have hL : hexLeft e ∈ S.approxDom δ := (mem_bdryEdges_iff.mp he).1
  have hR : hexRight e ∉ S.approxDom δ := (mem_bdryEdges_iff.mp he).2
  obtain ⟨_, w, hw⟩ := mem_primalComp_iff.mp hL
  apply hR
  refine mem_primalComp_iff.mpr
    ⟨hRQ, w.append (.cons (hexLeft_adj_hexRight e) .nil), fun p hp ↦ ?_⟩
  rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
    SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton] at hp
  rcases hp with hp1 | rfl
  · exact hw p hp1
  · exact hRQ

/-- Uniform boundary radial localization: for every `η > 0`, eventually as `δ → 0⁺`, EVERY
boundary edge `e ∈ bdryEdges (approxDom δ)` has `|‖e.symm (δ * e(hexLeft e))‖ - 1| < η`. -/
theorem bdry_norm_eventually_close {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ e ∈ bdryEdges (S.approxDom δ),
      |‖S.schoenflies.symm ((δ : ℂ) * triangularEmbed (hexLeft e))‖ - 1| < η := by
  have hK : IsCompact (S.schoenflies '' closedBall (0 : ℂ) 2) :=
    (isCompact_closedBall (0 : ℂ) 2).image S.schoenflies.continuous
  have huc := hK.uniformContinuousOn_of_continuous S.schoenflies.symm.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨c, hcpos, hc⟩ := huc η hη
  let K1 : Set ℂ := S.schoenflies '' closedBall (0 : ℂ) (3 / 2)
  let U2 : Set ℂ := S.schoenflies '' ball (0 : ℂ) 2
  have hK1 : IsCompact K1 :=
    (isCompact_closedBall (0 : ℂ) (3 / 2)).image S.schoenflies.continuous
  have hK1ne : K1.Nonempty :=
    ⟨S.schoenflies 0, 0, mem_closedBall_zero_iff.mpr (by norm_num), rfl⟩
  have hU2o : IsOpen U2 := S.schoenflies.isOpenMap _ isOpen_ball
  have hsub : K1 ⊆ U2 := Set.image_mono (Metric.closedBall_subset_ball (by norm_num))
  have hne_c : U2ᶜ.Nonempty := by
    refine ⟨S.schoenflies 3, ?_⟩
    rintro ⟨u, hu, hEq⟩
    have h3u : (3 : ℂ) = u := S.schoenflies.injective hEq.symm
    rw [← h3u, mem_ball_zero_iff] at hu; norm_num at hu
  obtain ⟨z₀, hz₀, hmin⟩ :=
    hK1.exists_isMinOn hK1ne (Metric.continuous_infDist_pt U2ᶜ).continuousOn
  set gap : ℝ := Metric.infDist z₀ U2ᶜ
  have hgap : 0 < gap :=
    (hU2o.isClosed_compl.notMem_iff_infDist_pos hne_c).mp (not_not.mpr (hsub hz₀))
  have hb_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), S.bumpR δ < η :=
    (Metric.tendsto_nhds.mp S.bumpR_props.1 η hη).mono fun δ h ↦ by
      rw [Real.dist_eq, sub_zero] at h; exact lt_of_le_of_lt (le_abs_self _) h
  filter_upwards [self_mem_nhdsWithin, S.bumpR_props.2, hb_ev,
    Ioo_mem_nhdsGT (half_pos (lt_min hcpos hgap))] with δ hδ hb hbη hδ_small
  intro e he
  have hL_Q : hexLeft e ∈ S.approxSites δ :=
    S.approxDom_subset_approxSites δ (mem_bdryEdges_iff.mp he).1
  have hR_notQ : hexRight e ∉ S.approxSites δ := S.hexRight_notMem_approxSites he
  have hL_sub := (S.mem_approxSites_iff hδ hb.1.le hb.2.1).mp hL_Q
  obtain ⟨wL, hwL, hwL_eq⟩ := hL_sub (by simp : (δ : ℂ) * triangularEmbed (hexLeft e) ∈ _)
  have hwL_symm : S.schoenflies.symm ((δ : ℂ) * triangularEmbed (hexLeft e)) = wL := by
    rw [← hwL_eq, S.schoenflies.symm_apply_apply]
  have hnorm_upper : ‖wL‖ ≤ 1 + S.bumpR δ :=
    mem_closedBall_zero_iff.mp (S.bumpedBall_subset_closedBall hb.1.le hwL)
  rw [S.mem_approxSites_iff hδ hb.1.le hb.2.1, Set.not_subset] at hR_notQ
  obtain ⟨z_out, hz_outR, hz_out_not⟩ := hR_notQ
  have hdist_z : dist ((δ : ℂ) * triangularEmbed (hexLeft e)) z_out < 2 * δ :=
    dist_hexLeft_lt_two_mul_of_mem_hexRight_cell hδ e hz_outR
  have hL_K1 : (δ : ℂ) * triangularEmbed (hexLeft e) ∈ K1 :=
    ⟨wL, mem_closedBall_zero_iff.mpr (by linarith [hb.2.1]), hwL_eq⟩
  have hL_K2 :
      (δ : ℂ) * triangularEmbed (hexLeft e) ∈ S.schoenflies '' closedBall (0 : ℂ) 2 :=
    ⟨wL, mem_closedBall_zero_iff.mpr (by linarith [hb.2.1]), hwL_eq⟩
  have hz_U2 : z_out ∈ U2 := by
    by_contra hnot
    have h1 : gap ≤ Metric.infDist ((δ : ℂ) * triangularEmbed (hexLeft e)) U2ᶜ := hmin hL_K1
    have h2 := Metric.infDist_le_dist_of_mem
      (x := (δ : ℂ) * triangularEmbed (hexLeft e)) (Set.mem_compl hnot)
    have hlt_gap : 2 * δ < gap := by have := hδ_small.2; linarith [min_le_right c gap]
    linarith
  have hz_K2 : z_out ∈ S.schoenflies '' closedBall (0 : ℂ) 2 :=
    (Set.image_mono Metric.ball_subset_closedBall) hz_U2
  have hw_out_ge : 1 ≤ ‖S.schoenflies.symm z_out‖ := by
    by_contra hlt
    push Not at hlt
    exact hz_out_not (S.Ω_subset_bumpedDom hb.1.le
      (S.schoenflies_image_ball ▸ ⟨S.schoenflies.symm z_out, mem_ball_zero_iff.mpr hlt,
        S.schoenflies.apply_symm_apply z_out⟩))
  have hd_lt_c : dist ((δ : ℂ) * triangularEmbed (hexLeft e)) z_out < c := by
    have := hδ_small.2; linarith [min_le_left c gap]
  have hsymm_d := hc _ hL_K2 _ hz_K2 hd_lt_c
  rw [hwL_symm, Complex.dist_eq] at hsymm_d
  have hnorm_diff : ‖S.schoenflies.symm z_out‖ - ‖wL‖ < η := by
    have := norm_sub_norm_le (S.schoenflies.symm z_out) wL
    rw [norm_sub_rev] at this
    linarith
  rw [hwL_symm, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

private lemma center_notMem_Ω_of_chi_eq_one {δ : ℝ} (hδ : 0 < δ)
    (hb3 : 3 * δ ≤ S.bumpDist (S.bumpR δ))
    {e : HexDirEdge} {z_out : ℂ} (hz_outR : z_out ∈ triangularVoronoiCell δ (hexRight e))
    (hz_out_not : z_out ∉ S.bumpedDom (S.bumpR δ))
    (hnorm_le : ‖S.schoenflies.symm z_out‖ ≤ 3 / 2)
    (hchi1 : S.chi ((‖S.schoenflies.symm z_out‖⁻¹ : ℝ) • S.schoenflies.symm z_out) = 1) :
    (δ : ℂ) * triangularEmbed (hexLeft e) ∉ S.Ω := by
  have hdz := dist_hexLeft_lt_two_mul_of_mem_hexRight_cell hδ e hz_outR
  have hw_out_ge : 1 + S.bumpR δ ≤ ‖S.schoenflies.symm z_out‖ := by
    by_contra hlt
    push Not at hlt
    exact hz_out_not ⟨S.schoenflies.symm z_out,
      Or.inr (by rw [hchi1, mul_one]; exact hlt),
      S.schoenflies.apply_symm_apply z_out⟩
  have hinf := S.bumpDist_le_infDist hw_out_ge hnorm_le
  rw [S.schoenflies.apply_symm_apply] at hinf
  intro hΩ
  have hle := Metric.infDist_le_dist_of_mem (x := z_out) (subset_closure hΩ)
  rw [dist_comm] at hle
  linarith

/-- Collar-exit criterion for `approxDom δ`: if `e ∈ bdryEdges (approxDom δ)` has its center
near `φ⁻¹(shrunkBottomArc (3 * ε))`, then `δ * e(hexLeft e) ∈ collar1 \ Ω`. -/
theorem center_mem_collar1_sdiff :
    ∃ η > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ e ∈ bdryEdges (S.approxDom δ),
      (∃ w ∈ shrunkBottomArc (3 * S.ε),
        dist ((δ : ℂ) * triangularEmbed (hexLeft e)) (S.φInv w) < η) →
      (δ : ℂ) * triangularEmbed (hexLeft e) ∈ S.collar1 \ S.Ω := by
  let K : Set ℂ := S.φInv '' shrunkBottomArc (3 * S.ε)
  have hKcpt : IsCompact K := by
    have hseg_cpt : IsCompact (shrunkBottomArc (3 * S.ε)) := by
      rw [shrunkBottomArc_def]; exact isCompact_segment_sa _ _
    exact hseg_cpt.image_of_continuousOn (S.continuousOn_φInv.mono fun w hw ↦
      segment_zero_one_subset_closure_equilateralTriangle
        ((shrunkArcs_subset_sides S.hx S.hε0 S.hε_lt_quarter).1
          (shrunkBottomArc_mono S.hε0 (by linarith [S.hε0])
            (by linarith [S.hε_lt_x_div_8, S.hx.2]) hw)))
  let g : ℂ → ℂ := fun z ↦
    S.circleToTriangle ((‖S.schoenflies.symm z‖⁻¹ : ℝ) • S.schoenflies.symm z)
  let U : Set ℂ :=
    {z : ℂ | 3 / 4 < ‖S.schoenflies.symm z‖ ∧ ‖S.schoenflies.symm z‖ < 3 / 2 ∧
      (g z).re > 2 * S.ε ∧ (g z).re < 1 - 2 * S.ε ∧
      (g z).im < S.ε * Real.sqrt 3 / 4} ∩ S.collar2ᶜ
  have hUo : IsOpen U := by
    let B0 : Set ℂ :=
      {z : ℂ | 3 / 4 < ‖S.schoenflies.symm z‖ ∧ ‖S.schoenflies.symm z‖ < 3 / 2}
    have hB0o : IsOpen B0 :=
      (isOpen_lt continuous_const (continuous_norm.comp S.schoenflies.symm.continuous)).inter
        (isOpen_lt (continuous_norm.comp S.schoenflies.symm.continuous) continuous_const)
    have hgc : ContinuousOn g B0 := by
      refine S.continuousOn_circleToTriangle.comp ?_ fun z hz ↦
        unit_dir_mem_sphere fun h ↦ by
          have h1 : 3 / 4 < ‖S.schoenflies.symm z‖ := hz.1
          rw [h, norm_zero] at h1; linarith
      exact ((continuous_norm.comp S.schoenflies.symm.continuous).continuousOn.inv₀
        fun z hz ↦ by dsimp only [Function.comp_apply]; linarith [hz.1]).smul
          S.schoenflies.symm.continuous.continuousOn
    have h1 : IsOpen {z ∈ B0 | (g z).re > 2 * S.ε} :=
      (Complex.continuous_re.comp_continuousOn hgc).isOpen_inter_preimage hB0o isOpen_Ioi
    have h2 : IsOpen {z ∈ B0 | (g z).re < 1 - 2 * S.ε} :=
      (Complex.continuous_re.comp_continuousOn hgc).isOpen_inter_preimage hB0o isOpen_Iio
    have h3 : IsOpen {z ∈ B0 | (g z).im < S.ε * Real.sqrt 3 / 4} :=
      (Complex.continuous_im.comp_continuousOn hgc).isOpen_inter_preimage hB0o isOpen_Iio
    have heq : U = ({z ∈ B0 | (g z).re > 2 * S.ε} ∩ {z ∈ B0 | (g z).re < 1 - 2 * S.ε} ∩
        {z ∈ B0 | (g z).im < S.ε * Real.sqrt 3 / 4}) ∩ S.collar2ᶜ := by
      ext z; simp only [U, B0, g, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]; tauto
    rw [heq]
    exact ((h1.inter h2).inter h3).inter S.isClosed_collar2.isOpen_compl
  have hKU : K ⊆ U := by
    rintro _ ⟨w, hw, rfl⟩
    have hw_fr : w ∈ frontier equilateralTriangle := by
      have h1 := shrunkBottomArc_mono S.hε0 (by linarith [S.hε0])
        (by linarith [S.hε_lt_x_div_8, S.hx.2]) hw
      have hseg := (shrunkArcs_subset_sides S.hx S.hε0 S.hε_lt_quarter).1 h1
      rw [isOpen_equilateralTriangle.frontier_eq]
      refine ⟨segment_zero_one_subset_closure_equilateralTriangle hseg, fun hT ↦ ?_⟩
      obtain ⟨a, b, _, _, _, hEq⟩ := hseg
      have him : w.im = 0 := by rw [← hEq]; simp [Complex.real_smul]
      linarith [hT.1]
    have hφ_fr : S.φInv w ∈ frontier S.Ω := S.φInv_mapsTo_frontier hw_fr
    rw [← S.schoenflies_image_sphere] at hφ_fr
    obtain ⟨u, hu, huEq⟩ := hφ_fr
    have hsymm : S.schoenflies.symm (S.φInv w) = u := by
      rw [← huEq, S.schoenflies.symm_apply_apply]
    have hun : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hct : g (S.φInv w) = w := by
      simp only [g, hsymm, hun, inv_one, one_smul, circleToTriangle_def, huEq]
      exact S.φ_φInv (isOpen_equilateralTriangle.frontier_eq ▸ hw_fr).1
    obtain ⟨a, b, ha, hb, hab, hweq⟩ := (shrunkBottomArc_def (3 * S.ε) ▸ hw)
    have hre : w.re = a * (3 * S.ε) + b * (1 - 3 * S.ε) := by
      rw [← hweq]; simp [Complex.real_smul]
    have him : w.im = 0 := by rw [← hweq]; simp [Complex.real_smul]
    have hlo : 3 * S.ε ≤ w.re := by nlinarith [S.hε_lt_x_div_8, S.hx.2]
    have hhi : w.re ≤ 1 - 3 * S.ε := by nlinarith [S.hε_lt_x_div_8, S.hx.2]
    refine ⟨⟨by rw [hsymm, hun]; norm_num, by rw [hsymm, hun]; norm_num, ?_, ?_, ?_⟩, ?_⟩
    · rw [hct]; linarith [S.hε0]
    · rw [hct]; linarith [S.hε0]
    · rw [hct, him]; have hε0 := S.hε0; positivity
    · intro hc2
      have hmem2 := S.collar2_inter_frontier_subset
        ⟨hc2, S.schoenflies_image_sphere ▸ ⟨u, hu, huEq⟩⟩
      have hw2 : w ∈ shrunkUpperLeftArc S.x S.ε := by
        simpa [S.φ_φInv (isOpen_equilateralTriangle.frontier_eq ▸ hw_fr).1] using hmem2.2
      have hw1 := shrunkBottomArc_mono S.hε0 (by linarith [S.hε0])
        (by linarith [S.hε_lt_x_div_8, S.hx.2]) hw
      exact Set.disjoint_left.mp S.disjoint_shrunkBottom_upperLeft hw1 hw2
  obtain ⟨r0, hr0_pos, hr0_sub⟩ := hKcpt.exists_thickening_subset_open hUo hKU
  refine ⟨r0 / 2, half_pos hr0_pos, ?_⟩
  filter_upwards [self_mem_nhdsWithin, S.bumpR_props.2,
    Ioo_mem_nhdsGT (show 0 < r0 / 4 by positivity)] with δ hδ hb hδr
  intro e he ⟨w, hw, hdist⟩
  have hR_notQ := S.hexRight_notMem_approxSites he
  rw [S.mem_approxSites_iff hδ hb.1.le hb.2.1, Set.not_subset] at hR_notQ
  obtain ⟨z_out, hz_outR, hz_out_not⟩ := hR_notQ
  have hdz := dist_hexLeft_lt_two_mul_of_mem_hexRight_cell hδ e hz_outR
  have hL_U : (δ : ℂ) * triangularEmbed (hexLeft e) ∈ U :=
    hr0_sub (Metric.mem_thickening_iff.mpr ⟨S.φInv w, ⟨w, hw, rfl⟩, by linarith⟩)
  have hz_U : z_out ∈ U :=
    hr0_sub (Metric.mem_thickening_iff.mpr ⟨S.φInv w, ⟨w, hw, rfl⟩, by
      calc dist z_out (S.φInv w)
          ≤ dist z_out ((δ : ℂ) * triangularEmbed (hexLeft e)) +
            dist ((δ : ℂ) * triangularEmbed (hexLeft e)) (S.φInv w) := dist_triangle _ _ _
        _ < 2 * δ + r0 / 2 := by rw [dist_comm z_out]; linarith
        _ < r0 := by linarith [hδr.2]⟩)
  set w_out := S.schoenflies.symm z_out
  have hw_out_ne : w_out ≠ 0 := fun h ↦ by have := hz_U.1.1; simp [w_out, h] at this; linarith
  set u_out := (‖w_out‖⁻¹ : ℝ) • w_out
  have hu_out : u_out ∈ sphere (0 : ℂ) 1 := unit_dir_mem_sphere hw_out_ne
  have hct_fr := S.circleToTriangle_mapsTo hu_out
  have hct_im0 : (S.circleToTriangle u_out).im = 0 := by
    rw [isOpen_equilateralTriangle.frontier_eq, closure_equilateralTriangle, Set.mem_sdiff,
      mem_equilateralTriangle] at hct_fr
    by_contra hne
    have hp : 0 < (S.circleToTriangle u_out).im := lt_of_le_of_ne hct_fr.1.1 (Ne.symm hne)
    have him_lt : (S.circleToTriangle u_out).im < S.ε * Real.sqrt 3 / 4 := hz_U.1.2.2.2.2
    have hdiv : (S.circleToTriangle u_out).im / Real.sqrt 3 < S.ε / 4 := by
      rw [div_lt_iff₀ sqrt3_pos_sa]; linarith
    have hre1 : 2 * S.ε < (S.circleToTriangle u_out).re := hz_U.1.2.2.1
    have hre2 : (S.circleToTriangle u_out).re < 1 - 2 * S.ε := hz_U.1.2.2.2.1
    exact hct_fr.2 ⟨hp, by linarith [S.hε0], by linarith [S.hε0]⟩
  have hct_arc : S.circleToTriangle u_out ∈ shrunkBottomArc (2 * S.ε) := by
    rw [shrunkBottomArc_def]
    have hden : 0 < 1 - 4 * S.ε := by linarith [S.hε_lt_x_div_8, S.hx.2]
    let b : ℝ := ((S.circleToTriangle u_out).re - 2 * S.ε) / (1 - 4 * S.ε)
    refine ⟨1 - b, b, ?_, div_nonneg (by linarith [hz_U.1.2.2.1]) hden.le,
      sub_add_cancel 1 b, ?_⟩
    · have : b ≤ 1 := (div_le_one hden).mpr (by linarith [hz_U.1.2.2.2.1]); linarith
    · have hb' : b * (1 - 4 * S.ε) = (S.circleToTriangle u_out).re - 2 * S.ε :=
        div_mul_cancel₀ _ hden.ne'
      apply Complex.ext
      · simp only [Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        linarith
      · simp [Complex.real_smul, hct_im0]
  have hchi1 : S.chi u_out = 1 := by
    have h1 := S.psi1_eq_one_on hct_arc
    have hle := (S.chi_mem_Icc hu_out).2
    have h2 := (S.psi2_mem_Icc (S.circleToTriangle u_out)).1
    unfold chi at hle ⊢; linarith
  have hnotΩ := S.center_notMem_Ω_of_chi_eq_one hδ hb.2.2 hz_outR hz_out_not hz_U.1.2.1.le hchi1
  have hin_union := S.voronoi_subset_union_collars hδ hb.1 hb.2.1
    (mem_bdryEdges_iff.mp he).1 (by simp : (δ : ℂ) * triangularEmbed (hexLeft e) ∈ _)
  rcases hin_union with (hΩ | hc1) | hc2
  · exact absurd hΩ hnotΩ
  · exact ⟨hc1, hnotΩ⟩
  · exact absurd hc2 hL_U.2

/-- Collar-exit criterion for `approxDom δ`: if `e ∈ bdryEdges (approxDom δ)` has its center
near `φ⁻¹(shrunkUpperLeftArc x (3 * ε))`, then `δ * e(hexLeft e) ∈ collar2 \ Ω`. -/
theorem center_mem_collar2_sdiff :
    ∃ η > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ e ∈ bdryEdges (S.approxDom δ),
      (∃ w ∈ shrunkUpperLeftArc S.x (3 * S.ε),
        dist ((δ : ℂ) * triangularEmbed (hexLeft e)) (S.φInv w) < η) →
      (δ : ℂ) * triangularEmbed (hexLeft e) ∈ S.collar2 \ S.Ω := by
  let K : Set ℂ := S.φInv '' shrunkUpperLeftArc S.x (3 * S.ε)
  have hseg_cl : segment ℝ (((1 - S.x : ℝ) : ℂ) * equilateralTopVertex) equilateralTopVertex ⊆
      closure equilateralTriangle :=
    convex_equilateralTriangle.closure.segment_subset
      (segment_zero_top_subset_closure_equilateralTriangle ⟨S.x, 1 - S.x, S.hx.1.le,
        by linarith [S.hx.2], by ring, by simp [Complex.real_smul]⟩)
      equilateralTopVertex_mem_closure
  have hKcpt : IsCompact K := by
    have hseg_cpt : IsCompact (shrunkUpperLeftArc S.x (3 * S.ε)) := by
      rw [shrunkUpperLeftArc_def]; exact isCompact_segment_sa _ _
    exact hseg_cpt.image_of_continuousOn (S.continuousOn_φInv.mono fun w hw ↦
      hseg_cl ((shrunkArcs_subset_sides S.hx S.hε0 S.hε_lt_quarter).2.1
        (shrunkUpperLeftArc_mono S.hε0 (by linarith [S.hε0])
          (by linarith [S.hε_lt_x_div_8, S.hx.1]) hw)))
  let g : ℂ → ℂ := fun z ↦
    S.circleToTriangle ((‖S.schoenflies.symm z‖⁻¹ : ℝ) • S.schoenflies.symm z)
  let U : Set ℂ :=
    {z : ℂ | 3 / 4 < ‖S.schoenflies.symm z‖ ∧ ‖S.schoenflies.symm z‖ < 3 / 2 ∧
      1 - S.x + 2 * S.ε < 2 * (g z).im / Real.sqrt 3 ∧
      2 * (g z).im / Real.sqrt 3 < 1 - 2 * S.ε ∧
      |(g z).re - (g z).im / Real.sqrt 3| < S.ε / 2} ∩ S.collar1ᶜ
  have hUo : IsOpen U := by
    let B0 : Set ℂ :=
      {z : ℂ | 3 / 4 < ‖S.schoenflies.symm z‖ ∧ ‖S.schoenflies.symm z‖ < 3 / 2}
    have hB0o : IsOpen B0 :=
      (isOpen_lt continuous_const (continuous_norm.comp S.schoenflies.symm.continuous)).inter
        (isOpen_lt (continuous_norm.comp S.schoenflies.symm.continuous) continuous_const)
    have hgc : ContinuousOn g B0 := by
      refine S.continuousOn_circleToTriangle.comp ?_ fun z hz ↦
        unit_dir_mem_sphere fun h ↦ by
          have h1 : 3 / 4 < ‖S.schoenflies.symm z‖ := hz.1
          rw [h, norm_zero] at h1; linarith
      exact ((continuous_norm.comp S.schoenflies.symm.continuous).continuousOn.inv₀
        fun z hz ↦ by dsimp only [Function.comp_apply]; linarith [hz.1]).smul
          S.schoenflies.symm.continuous.continuousOn
    have ht_cont : ContinuousOn (fun z ↦ 2 * (g z).im / Real.sqrt 3) B0 :=
      ((continuous_const.mul Complex.continuous_im).div_const _).comp_continuousOn hgc
    have hd_cont : ContinuousOn (fun z ↦ |(g z).re - (g z).im / Real.sqrt 3|) B0 :=
      (Complex.continuous_re.sub (Complex.continuous_im.div_const _)).abs.comp_continuousOn hgc
    have h1 := ht_cont.isOpen_inter_preimage hB0o (isOpen_Ioi (a := 1 - S.x + 2 * S.ε))
    have h2 := ht_cont.isOpen_inter_preimage hB0o (isOpen_Iio (a := 1 - 2 * S.ε))
    have h3 := hd_cont.isOpen_inter_preimage hB0o (isOpen_Iio (a := S.ε / 2))
    have heq : U = ({z ∈ B0 | 1 - S.x + 2 * S.ε < 2 * (g z).im / Real.sqrt 3} ∩
        {z ∈ B0 | 2 * (g z).im / Real.sqrt 3 < 1 - 2 * S.ε} ∩
        {z ∈ B0 | |(g z).re - (g z).im / Real.sqrt 3| < S.ε / 2}) ∩ S.collar1ᶜ := by
      ext z; simp only [U, B0, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]; tauto
    rw [heq]
    exact ((h1.inter h2).inter h3).inter S.isClosed_collar1.isOpen_compl
  have hKU : K ⊆ U := by
    rintro _ ⟨w, hw, rfl⟩
    have hw_fr : w ∈ frontier equilateralTriangle := by
      have h1 := shrunkUpperLeftArc_mono S.hε0 (by linarith [S.hε0])
        (by linarith [S.hε_lt_x_div_8, S.hx.1]) hw
      have hseg := (shrunkArcs_subset_sides S.hx S.hε0 S.hε_lt_quarter).2.1 h1
      rw [isOpen_equilateralTriangle.frontier_eq]
      refine ⟨hseg_cl hseg, fun hT ↦ ?_⟩
      obtain ⟨a, b, _, _, _, hEq⟩ := hseg
      have h0 : w.re - w.im / Real.sqrt 3 = 0 := by
        rw [← hEq]; simp [Complex.real_smul]; field_simp [sqrt3_pos_sa.ne']; ring
      linarith [hT.2.1]
    have hφ_fr : S.φInv w ∈ frontier S.Ω := S.φInv_mapsTo_frontier hw_fr
    rw [← S.schoenflies_image_sphere] at hφ_fr
    obtain ⟨u, hu, huEq⟩ := hφ_fr
    have hsymm : S.schoenflies.symm (S.φInv w) = u := by
      rw [← huEq, S.schoenflies.symm_apply_apply]
    have hun : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hct : g (S.φInv w) = w := by
      simp only [g, hsymm, hun, inv_one, one_smul, circleToTriangle_def, huEq]
      exact S.φ_φInv (isOpen_equilateralTriangle.frontier_eq ▸ hw_fr).1
    obtain ⟨a, b, ha, hb, hab, hweq⟩ := (shrunkUpperLeftArc_def S.x (3 * S.ε) ▸ hw)
    set t : ℝ := a * (1 - S.x + 3 * S.ε) + b * (1 - 3 * S.ε)
    have hre : w.re = t / 2 := by
      rw [← hweq]; simp only [Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im,
        re_equilateralTopVertex, im_equilateralTopVertex, zero_mul, sub_zero, t]; ring
    have him : w.im = t * (Real.sqrt 3 / 2) := by
      rw [← hweq]; simp only [Complex.real_smul, add_im, mul_im, mul_re, ofReal_re, ofReal_im,
        re_equilateralTopVertex, im_equilateralTopVertex, zero_mul, add_zero, sub_zero, t]; ring
    have h2im : 2 * w.im / Real.sqrt 3 = t := by rw [him]; field_simp [sqrt3_pos_sa.ne']
    have hdiff0 : w.re - w.im / Real.sqrt 3 = 0 := by
      rw [hre, him]; field_simp [sqrt3_pos_sa.ne']; ring
    have hlo : 1 - S.x + 3 * S.ε ≤ t := by nlinarith [S.hε_lt_x_div_8, S.hx.1]
    have hhi : t ≤ 1 - 3 * S.ε := by nlinarith [S.hε_lt_x_div_8, S.hx.1]
    refine ⟨⟨by rw [hsymm, hun]; norm_num, by rw [hsymm, hun]; norm_num, ?_, ?_, ?_⟩, ?_⟩
    · rw [hct, h2im]; linarith [S.hε0]
    · rw [hct, h2im]; linarith [S.hε0]
    · rw [hct, hdiff0, abs_zero]; exact half_pos S.hε0
    · intro hc1
      have hmem1 := S.collar1_inter_frontier_subset
        ⟨hc1, S.schoenflies_image_sphere ▸ ⟨u, hu, huEq⟩⟩
      have hw1 : w ∈ shrunkBottomArc S.ε := by
        simpa [S.φ_φInv (isOpen_equilateralTriangle.frontier_eq ▸ hw_fr).1] using hmem1.2
      have hw2 := shrunkUpperLeftArc_mono S.hε0 (by linarith [S.hε0])
        (by linarith [S.hε_lt_x_div_8, S.hx.1]) hw
      exact Set.disjoint_left.mp S.disjoint_shrunkBottom_upperLeft hw1 hw2
  obtain ⟨r0, hr0_pos, hr0_sub⟩ := hKcpt.exists_thickening_subset_open hUo hKU
  refine ⟨r0 / 2, half_pos hr0_pos, ?_⟩
  filter_upwards [self_mem_nhdsWithin, S.bumpR_props.2,
    Ioo_mem_nhdsGT (show 0 < r0 / 4 by positivity)] with δ hδ hb hδr
  intro e he ⟨w, hw, hdist⟩
  have hR_notQ := S.hexRight_notMem_approxSites he
  rw [S.mem_approxSites_iff hδ hb.1.le hb.2.1, Set.not_subset] at hR_notQ
  obtain ⟨z_out, hz_outR, hz_out_not⟩ := hR_notQ
  have hdz := dist_hexLeft_lt_two_mul_of_mem_hexRight_cell hδ e hz_outR
  have hL_U : (δ : ℂ) * triangularEmbed (hexLeft e) ∈ U :=
    hr0_sub (Metric.mem_thickening_iff.mpr ⟨S.φInv w, ⟨w, hw, rfl⟩, by linarith⟩)
  have hz_U : z_out ∈ U :=
    hr0_sub (Metric.mem_thickening_iff.mpr ⟨S.φInv w, ⟨w, hw, rfl⟩, by
      calc dist z_out (S.φInv w)
          ≤ dist z_out ((δ : ℂ) * triangularEmbed (hexLeft e)) +
            dist ((δ : ℂ) * triangularEmbed (hexLeft e)) (S.φInv w) := dist_triangle _ _ _
        _ < 2 * δ + r0 / 2 := by rw [dist_comm z_out]; linarith
        _ < r0 := by linarith [hδr.2]⟩)
  set w_out := S.schoenflies.symm z_out
  have hw_out_ne : w_out ≠ 0 := fun h ↦ by have := hz_U.1.1; simp [w_out, h] at this; linarith
  set u_out := (‖w_out‖⁻¹ : ℝ) • w_out
  have hu_out : u_out ∈ sphere (0 : ℂ) 1 := unit_dir_mem_sphere hw_out_ne
  have hct_fr := S.circleToTriangle_mapsTo hu_out
  have hg_eq : g z_out = S.circleToTriangle u_out := rfl
  have hsideC :
      (S.circleToTriangle u_out).re - (S.circleToTriangle u_out).im / Real.sqrt 3 = 0 := by
    rw [isOpen_equilateralTriangle.frontier_eq, closure_equilateralTriangle, Set.mem_sdiff,
      mem_equilateralTriangle] at hct_fr
    by_contra hne
    have hp : 0 < (S.circleToTriangle u_out).re - (S.circleToTriangle u_out).im / Real.sqrt 3 :=
      lt_of_le_of_ne hct_fr.1.2.1 (Ne.symm hne)
    have h2im1 : 1 - S.x + 2 * S.ε < 2 * (S.circleToTriangle u_out).im / Real.sqrt 3 :=
      hz_U.1.2.2.1
    have h2im2 : 2 * (S.circleToTriangle u_out).im / Real.sqrt 3 < 1 - 2 * S.ε := hz_U.1.2.2.2.1
    have habs : (S.circleToTriangle u_out).re - (S.circleToTriangle u_out).im / Real.sqrt 3 <
        S.ε / 2 := by
      have := hz_U.1.2.2.2.2; rw [hg_eq, abs_of_pos hp] at this; exact this
    have him_pos : 0 < (S.circleToTriangle u_out).im := by
      have : 0 < 2 * (S.circleToTriangle u_out).im / Real.sqrt 3 := by linarith [S.hx.2, S.hε0]
      have : 0 < 2 * (S.circleToTriangle u_out).im :=
        (div_pos_iff_of_pos_right sqrt3_pos_sa).mp this
      linarith
    have h2eq : 2 * (S.circleToTriangle u_out).im / Real.sqrt 3 =
        2 * ((S.circleToTriangle u_out).im / Real.sqrt 3) := mul_div_assoc 2 _ _
    exact hct_fr.2 ⟨him_pos, hp, by linarith [S.hε0]⟩
  have hct_arc : S.circleToTriangle u_out ∈ shrunkUpperLeftArc S.x (2 * S.ε) := by
    rw [shrunkUpperLeftArc_def]
    set t := 2 * (S.circleToTriangle u_out).im / Real.sqrt 3
    have hden : 0 < S.x - 4 * S.ε := by linarith [S.hε_lt_x_div_8, S.hx.1]
    let b : ℝ := (t - (1 - S.x + 2 * S.ε)) / (S.x - 4 * S.ε)
    refine ⟨1 - b, b, ?_, div_nonneg (by linarith [hz_U.1.2.2.1]) hden.le,
      sub_add_cancel 1 b, ?_⟩
    · have : b ≤ 1 := (div_le_one hden).mpr (by linarith [hz_U.1.2.2.2.1]); linarith
    · have hb' : b * (S.x - 4 * S.ε) = t - (1 - S.x + 2 * S.ε) := div_mul_cancel₀ _ hden.ne'
      have hcomb : (1 - b) * (1 - S.x + 2 * S.ε) + b * (1 - 2 * S.ε) = t := by linarith
      apply Complex.ext
      · simp only [Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im,
          re_equilateralTopVertex, im_equilateralTopVertex, zero_mul, sub_zero]
        have h1 : (1 - b) * ((1 - S.x + 2 * S.ε) * (1 / 2)) +
            b * ((1 - 2 * S.ε) * (1 / 2)) = t / 2 := by linarith
        have ht_half : t / 2 = (S.circleToTriangle u_out).im / Real.sqrt 3 := by
          dsimp only [t]; ring
        linarith [h1, ht_half, hsideC]
      · simp only [Complex.real_smul, add_im, mul_im, mul_re, ofReal_re, ofReal_im,
          re_equilateralTopVertex, im_equilateralTopVertex, zero_mul, add_zero, sub_zero]
        have h1 : (1 - b) * ((1 - S.x + 2 * S.ε) * (Real.sqrt 3 / 2)) +
            b * ((1 - 2 * S.ε) * (Real.sqrt 3 / 2)) = t * (Real.sqrt 3 / 2) := by
          linear_combination hcomb * (Real.sqrt 3 / 2)
        rw [h1]; dsimp only [t]; field_simp [sqrt3_pos_sa.ne']
  have hchi1 : S.chi u_out = 1 := by
    have h2 := S.psi2_eq_one_on hct_arc
    have hle := (S.chi_mem_Icc hu_out).2
    have h1 := (S.psi1_mem_Icc (S.circleToTriangle u_out)).1
    unfold chi at hle ⊢; linarith
  have hnotΩ := S.center_notMem_Ω_of_chi_eq_one hδ hb.2.2 hz_outR hz_out_not hz_U.1.2.1.le hchi1
  have hin_union := S.voronoi_subset_union_collars hδ hb.1 hb.2.1
    (mem_bdryEdges_iff.mp he).1 (by simp : (δ : ℂ) * triangularEmbed (hexLeft e) ∈ _)
  rcases hin_union with (hΩ | hc1) | hc2
  · exact absurd hΩ hnotΩ
  · exact absurd hc1 hL_U.2
  · exact ⟨hc2, hnotΩ⟩

end CardyChart

end ProbabilityTheory
