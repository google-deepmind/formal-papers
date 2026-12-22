module

public import PaperLib.Analysis.Sobolev.WkpCone
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.Wkp.Extension

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.Sobolev.Wkp.Density

/-!
# Domains with Continuous Boundary and Strong Continuity of Affine Pullbacks

This module develops two general pieces of Sobolev-domain infrastructure on top of `TauCeti`:

1. **Domains with continuous boundary**: a set `Ω ⊆ F` has a continuous boundary chart
   (`Set.IsContinuousChartWith`) if, after an affine isometry `e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)`,
   `Ω` coincides inside `TauCeti.normalCylinder a b` with the strict epigraph
   `{z | φ z.snd < z.fst}` of a continuous function `φ : E → ℝ`. Every frontier point sent to `0`
   automatically satisfies `φ 0 = 0`, every Lipschitz domain has continuous boundary, and we
   establish canonical witnesses (bounded open intervals, half-spaces, balls), the
   punctured-interval counterexample `(0, 1) ∪ (1, 2)`, and the complete one-dimensional
   continuous boundary as finite unions of bounded open intervals with pairwise disjoint closures.
2. **Affine pullbacks on `L^p` and `W^{k,p}` and whole-space zero extension**: for `1 ≤ p < ∞`,
   every order `k : ℕ`, and invertible affine maps `x ↦ B x + b` (`B : E ≃L[ℝ] E`, `b : E`),
   precomposition defines positive bounded linear operators `TauCeti.affinePullbackLp` and
   `TauCeti.affinePullbackWkp` that converge strongly to the identity whenever `B_n → id` and
   `b_n → 0`. We also provide `TauCeti.tsupport_comp_affine_subset` and the isometric whole-space
   zero-extension map `TauCeti.Wkp0.extendByZeroTop`.

## Main declarations

* `Set.IsContinuousChartWith`, `Set.isContinuousChartWith_def`, `Set.isContinuousChartWith_iff`,
  `Set.IsContinuousChartWith.of_isLipschitzChartWith`, `Set.IsContinuousChartWith.mono_radii`,
  `Set.IsContinuousChartWith.apply_zero_of_mem_frontier`,
  `Set.IsContinuousChartWith.image_frontier_inter_normalCylinder`,
  `Set.IsContinuousChartWith.image_closure_inter_normalCylinder`.
* `Set.HasContinuousBoundaryAt`, `Set.hasContinuousBoundaryAt_def`,
  `Set.hasContinuousBoundaryAt_iff`, `Set.HasContinuousBoundary`, `Set.hasContinuousBoundary_def`,
  `Set.hasContinuousBoundary_iff`, `Set.IsLipschitzDomain.hasContinuousBoundary`,
  `Set.HasContinuousBoundary.image_affineIsometryEquiv`.
* `Set.hasContinuousBoundary_Ioo`, `Set.hasContinuousBoundary_halfSpace`,
  `Set.hasContinuousBoundary_ball`, `Set.not_hasContinuousBoundary_punctured_Ioo`,
  `Set.hasContinuousBoundary_real_iff_finite_disjoint_Ioo`.
* `TauCeti.tsupport_comp_affine_subset`, `TauCeti.Wkp0.extendByZeroTop`,
  `TauCeti.Wkp0.extendByZeroTop_ofTestFunctionₗ`, `TauCeti.Wkp0.value_extendByZeroTop`,
  `TauCeti.Wkp0.restrictL_extendByZeroTop`, `TauCeti.Wkp0.extendByZeroTop_nonneg_iff`.
* `TauCeti.affinePullbackLp`, `TauCeti.affinePullbackLp_ae`,
  `TauCeti.affinePullbackLp_nonneg`, `TauCeti.tendsto_affinePullbackLp`,
  `TauCeti.affinePullbackWkp`, `TauCeti.value_affinePullbackWkp_ae`,
  `TauCeti.affinePullbackWkp_nonneg`, `TauCeti.tendsto_affinePullbackWkp`,
  `TauCeti.tendsto_continuousLinearEquiv_symm_of_tendsto_id`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal NNReal Pointwise

/-! ### Continuous Boundary Charts and Continuous-Boundary Domains -/

namespace Set

open TauCeti

section ContinuousBoundaryDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A **continuous boundary chart** of `Omega ⊆ F`: in the rigid coordinates given by an affine
isometry `e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)`, the intersection of `e '' Omega` with the open cylinder
`normalCylinder a b` is the strict epigraph `{z | φ z.snd < z.fst}` of a continuous function
`φ : E → ℝ`. -/
def IsContinuousChartWith (Omega : Set F) (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (φ : E → ℝ) (a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ Continuous φ ∧
    e '' Omega ∩ normalCylinder a b = {z | φ z.snd < z.fst} ∩ normalCylinder a b

theorem isContinuousChartWith_def (Omega : Set F) (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (φ : E → ℝ) (a b : ℝ) :
    Omega.IsContinuousChartWith e φ a b =
      (0 < a ∧ 0 < b ∧ Continuous φ ∧
        e '' Omega ∩ normalCylinder a b = {z | φ z.snd < z.fst} ∩ normalCylinder a b) := by rfl

/-- Pointwise characterization of a continuous boundary chart inside its cylinder. -/
theorem isContinuousChartWith_iff (Omega : Set F) (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (φ : E → ℝ) (a b : ℝ) :
    Omega.IsContinuousChartWith e φ a b ↔
      0 < a ∧ 0 < b ∧ Continuous φ ∧
        ∀ z ∈ normalCylinder a b, (e.symm z ∈ Omega ↔ φ z.snd < z.fst) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h z hz
    have hmem : z ∈ e '' Omega ∩ normalCylinder a b ↔
        z ∈ {w : WithLp 2 (ℝ × E) | φ w.snd < w.fst} ∩ normalCylinder a b := by rw [h]
    simp only [mem_inter_iff, mem_ofPred_eq, hz, and_true] at hmem
    rw [← hmem]
    exact ⟨fun hx ↦ ⟨e.symm z, hx, e.apply_symm_apply z⟩,
      fun ⟨x, hx, hxz⟩ ↦ by rwa [← hxz, e.symm_apply_apply]⟩
  · intro h
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq]
    refine and_congr_left fun hz ↦ ?_
    rw [← h z hz]
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ by rwa [← hxz, e.symm_apply_apply],
      fun hx ↦ ⟨e.symm z, hx, e.apply_symm_apply z⟩⟩

namespace IsContinuousChartWith

variable {Omega : Set F} {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}

theorem height_pos (h : Omega.IsContinuousChartWith e φ a b) : 0 < a := h.1

theorem radius_pos (h : Omega.IsContinuousChartWith e φ a b) : 0 < b := h.2.1

theorem continuous (h : Omega.IsContinuousChartWith e φ a b) : Continuous φ := h.2.2.1

theorem image_inter_normalCylinder (h : Omega.IsContinuousChartWith e φ a b) :
    e '' Omega ∩ normalCylinder a b = {z | φ z.snd < z.fst} ∩ normalCylinder a b := h.2.2.2

/-- Membership in `Omega` inside the chart cylinder in chart coordinates. -/
theorem symm_mem_iff (h : Omega.IsContinuousChartWith e φ a b) {z : WithLp 2 (ℝ × E)}
    (hz : z ∈ normalCylinder a b) : e.symm z ∈ Omega ↔ φ z.snd < z.fst :=
  ((isContinuousChartWith_iff Omega e φ a b).mp h).2.2.2 z hz

/-- Membership in `Omega` for a point whose chart image lies in the cylinder. -/
theorem mem_iff (h : Omega.IsContinuousChartWith e φ a b) {x : F}
    (hx : e x ∈ normalCylinder a b) : x ∈ Omega ↔ φ (e x).snd < (e x).fst := by
  simpa using h.symm_mem_iff hx

/-- Every Lipschitz boundary chart (`Set.IsLipschitzChart`) is a continuous boundary chart. -/
theorem of_isLipschitzChart {K : ℝ≥0} (h : Omega.IsLipschitzChart e φ K a b) :
    Omega.IsContinuousChartWith e φ a b :=
  ⟨h.height_pos, h.radius_pos, h.lipschitzWith.continuous, h.image_inter_normalCylinder⟩

/-- Every centered Lipschitz boundary chart (`Set.IsLipschitzChartWith`) is a continuous boundary
chart. -/
theorem of_isLipschitzChartWith {L : ℝ≥0} (h : Omega.IsLipschitzChartWith L e φ a b) :
    Omega.IsContinuousChartWith e φ a b :=
  of_isLipschitzChart h.toIsLipschitzChart

/-- Restricting a continuous boundary chart to any smaller cylinder with positive radii preserves
the chart property. -/
theorem mono_radii (h : Omega.IsContinuousChartWith e φ a b) {a' b' : ℝ}
    (ha' : 0 < a') (hb' : 0 < b') (haa' : a' ≤ a) (hbb' : b' ≤ b) :
    Omega.IsContinuousChartWith e φ a' b' := by
  refine ⟨ha', hb', h.continuous, ?_⟩
  have hsub := normalCylinder_mono (E := E) haa' hbb'
  rw [← inter_eq_right.2 hsub, ← inter_assoc, h.image_inter_normalCylinder, inter_assoc]

/-- Inside the chart cylinder, the frontier of `Omega` coincides with the graph of `φ`. -/
theorem image_frontier_inter_normalCylinder (h : Omega.IsContinuousChartWith e φ a b) :
    e '' frontier Omega ∩ normalCylinder a b = {z | z.fst = φ z.snd} ∩ normalCylinder a b := by
  have hC := isOpen_normalCylinder (E := E) a b
  rw [← e.coe_toHomeomorph, e.toHomeomorph.image_frontier, e.coe_toHomeomorph,
    ← frontier_inter_open_inter hC, h.image_inter_normalCylinder, frontier_inter_open_inter hC,
    frontier_setOf_lt_fst h.continuous]

/-- Inside the chart cylinder, the closure of `Omega` is the closed epigraph
`{z | φ z.snd ≤ z.fst}`. -/
theorem image_closure_inter_normalCylinder (h : Omega.IsContinuousChartWith e φ a b) :
    e '' closure Omega ∩ normalCylinder a b = {z | φ z.snd ≤ z.fst} ∩ normalCylinder a b := by
  rw [closure_eq_self_union_frontier, image_union, union_inter_distrib_right,
    h.image_inter_normalCylinder, h.image_frontier_inter_normalCylinder,
    ← union_inter_distrib_right]
  congr 1
  ext z
  simp [le_iff_lt_or_eq, eq_comm]

/-- Any frontier point inside the chart cylinder lies on the graph `z.fst = φ z.snd`. -/
theorem fst_apply_eq_of_mem_frontier (h : Omega.IsContinuousChartWith e φ a b) {x : F}
    (hx : x ∈ frontier Omega) (hxC : e x ∈ normalCylinder a b) : (e x).fst = φ (e x).snd :=
  (h.image_frontier_inter_normalCylinder.subset ⟨mem_image_of_mem e hx, hxC⟩).1

/-- Automatic vanishing `φ 0 = 0` for any continuous boundary chart centered at a frontier point
`z ∈ frontier Omega` with `e z = 0`. -/
theorem apply_zero_of_mem_frontier (h : Omega.IsContinuousChartWith e φ a b) {z : F}
    (hz : z ∈ frontier Omega) (hez : e z = 0) : φ 0 = 0 := by
  have h0 := h.fst_apply_eq_of_mem_frontier hz
    (hez ▸ zero_mem_normalCylinder h.height_pos h.radius_pos)
  simpa [hez] using h0.symm

/-- Transporting a continuous boundary chart along an affine isometry `g : F ≃ᵃⁱ[ℝ] G`. -/
theorem image_affineIsometryEquiv (h : Omega.IsContinuousChartWith e φ a b) (g : F ≃ᵃⁱ[ℝ] G) :
    (g '' Omega).IsContinuousChartWith (g.symm.trans e) φ a b :=
  ⟨h.height_pos, h.radius_pos, h.continuous, by
    simpa only [image_image, AffineIsometryEquiv.coe_trans, Function.comp_apply,
      AffineIsometryEquiv.symm_apply_apply] using h.image_inter_normalCylinder⟩

end IsContinuousChartWith

end ContinuousBoundaryDefs

section HasContinuousBoundaryDefs

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A set `Omega ⊆ F` has a **continuous boundary at `z`** (modelled on `ℝ × E`) if there exists a
continuous boundary chart centered at `z`. -/
def HasContinuousBoundaryAt (Omega : Set F) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (z : F) : Prop :=
  ∃ (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (a b : ℝ),
    e z = 0 ∧ Omega.IsContinuousChartWith e φ a b

theorem hasContinuousBoundaryAt_def (Omega : Set F) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (z : F) :
    Omega.HasContinuousBoundaryAt E z =
      ∃ (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (a b : ℝ),
        e z = 0 ∧ Omega.IsContinuousChartWith e φ a b := by rfl

@[simp, grind =]
theorem hasContinuousBoundaryAt_iff (Omega : Set F) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (z : F) :
    Omega.HasContinuousBoundaryAt E z ↔
      ∃ (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (a b : ℝ),
        e z = 0 ∧ Omega.IsContinuousChartWith e φ a b := Iff.rfl

/-- An open set `Omega ⊆ F` has **continuous boundary** (modelled on `ℝ × E`) if it is open and
admits a continuous boundary chart centered at every point of `frontier Omega`. -/
def HasContinuousBoundary (Omega : Set F) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  IsOpen Omega ∧ ∀ z ∈ frontier Omega, Omega.HasContinuousBoundaryAt E z

theorem hasContinuousBoundary_def (Omega : Set F) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Omega.HasContinuousBoundary E =
      (IsOpen Omega ∧ ∀ z ∈ frontier Omega, Omega.HasContinuousBoundaryAt E z) := by rfl

@[simp, grind =]
theorem hasContinuousBoundary_iff (Omega : Set F) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Omega.HasContinuousBoundary E ↔
      IsOpen Omega ∧ ∀ z ∈ frontier Omega, Omega.HasContinuousBoundaryAt E z := Iff.rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every Lipschitz domain (`Set.IsLipschitzDomain`) has continuous boundary. -/
theorem IsLipschitzDomain.hasContinuousBoundary {Omega : Set F}
    (h : Omega.IsLipschitzDomain E) : Omega.HasContinuousBoundary E := by
  refine ⟨h.isOpen, fun z hz ↦ ?_⟩
  obtain ⟨e, γ, K, a, b, hchart, hzC⟩ :=
    isLipschitzDomain_iff_exists_mem_normalCylinder.mp h z hz
  obtain ⟨e', γ', a', b', hchart', hez⟩ := hchart.exists_isLipschitzChart_eq_zero hzC
  exact ⟨e', γ', a', b', hez, IsContinuousChartWith.of_isLipschitzChart hchart'⟩

/-- Transporting `HasContinuousBoundaryAt` along an affine isometry. -/
theorem HasContinuousBoundaryAt.image_affineIsometryEquiv {Omega : Set F} {z : F}
    (h : Omega.HasContinuousBoundaryAt E z) (g : F ≃ᵃⁱ[ℝ] G) :
    (g '' Omega).HasContinuousBoundaryAt E (g z) := by
  obtain ⟨e, φ, a, b, hez, hchart⟩ := h
  exact ⟨g.symm.trans e, φ, a, b, by simp [hez], hchart.image_affineIsometryEquiv g⟩

/-- Transporting `HasContinuousBoundary` along an affine isometry. -/
theorem HasContinuousBoundary.image_affineIsometryEquiv {Omega : Set F}
    (h : Omega.HasContinuousBoundary E) (g : F ≃ᵃⁱ[ℝ] G) :
    (g '' Omega).HasContinuousBoundary E := by
  refine ⟨g.toHomeomorph.isOpenMap _ h.1, fun y hy ↦ ?_⟩
  rw [← g.coe_toHomeomorph, ← g.toHomeomorph.image_frontier, g.coe_toHomeomorph] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact (h.2 x hx).image_affineIsometryEquiv g

/-- Invariance of `HasContinuousBoundary` under affine isometries. -/
theorem hasContinuousBoundary_image_affineIsometryEquiv_iff {Omega : Set F} (g : F ≃ᵃⁱ[ℝ] G) :
    (g '' Omega).HasContinuousBoundary E ↔ Omega.HasContinuousBoundary E :=
  ⟨fun h ↦ by simpa [image_image] using h.image_affineIsometryEquiv g.symm,
    fun h ↦ h.image_affineIsometryEquiv g⟩

/-- Equivalence between `HasContinuousBoundaryAt` (normal cylinder charts) and the Euclidean-ball
chart formulation `e '' (Omega ∩ ball z r) = {w ∈ ball 0 r | φ w.snd < w.fst}`. -/
theorem hasContinuousBoundaryAt_iff_ball {Omega : Set F} {z : F} :
    Omega.HasContinuousBoundaryAt E z ↔
      ∃ (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (r : ℝ),
        0 < r ∧ Continuous φ ∧ e z = 0 ∧
        e '' (Omega ∩ ball z r) = {w : WithLp 2 (ℝ × E) | φ w.snd < w.fst} ∩ ball 0 r := by
  have hball_eq : ∀ (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (r : ℝ), e z = 0 →
      e '' (Omega ∩ ball z r) = e '' Omega ∩ ball 0 r := fun e r hez ↦ by
    ext w
    constructor
    · rintro ⟨x, ⟨hxΩ, hxb⟩, rfl⟩
      exact ⟨⟨x, hxΩ, rfl⟩, by rw [mem_ball, ← hez, e.isometry.dist_eq]; exact hxb⟩
    · rintro ⟨⟨x, hxΩ, rfl⟩, hwb⟩
      exact ⟨x, ⟨hxΩ, by rw [mem_ball, ← e.isometry.dist_eq, hez]; exact hwb⟩, rfl⟩
  constructor
  · rintro ⟨e, φ, a, b, hez, hchart⟩
    let r := min a b
    have hr : 0 < r := lt_min hchart.height_pos hchart.radius_pos
    refine ⟨e, φ, r, hr, hchart.continuous, hez, ?_⟩
    rw [hball_eq e r hez]
    have hsub : ball (0 : WithLp 2 (ℝ × E)) r ⊆ normalCylinder a b := fun w hw ↦ by
      rw [mem_ball_zero_iff] at hw
      rw [mem_normalCylinder]
      have h1 : |w.fst| ≤ ‖w‖ := by
        rw [WithLp.prod_norm_eq_of_L2, ← Real.norm_eq_abs]
        exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
      have h2 : ‖w.snd‖ ≤ ‖w‖ := by
        rw [WithLp.prod_norm_eq_of_L2]
        exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
      have hlt1 : |w.fst| < a := h1.trans_lt (hw.trans_le (min_le_left a b))
      exact ⟨(abs_lt.mp hlt1).1, (abs_lt.mp hlt1).2, h2.trans_lt (hw.trans_le (min_le_right a b))⟩
    rw [← inter_eq_right.mpr hsub, ← inter_assoc, hchart.image_inter_normalCylinder, inter_assoc]
  · rintro ⟨e, φ, r, hr, hφ, hez, hEq⟩
    rw [hball_eq e r hez] at hEq
    refine ⟨e, φ, r / 2, r / 2, hez, half_pos hr, half_pos hr, hφ, ?_⟩
    have hsub : normalCylinder (E := E) (r / 2) (r / 2) ⊆ ball (0 : WithLp 2 (ℝ × E)) r := by
      intro w hw
      rw [mem_normalCylinder] at hw
      rw [mem_ball_zero_iff]
      have h1 : ‖w.fst‖ < r / 2 := by rw [Real.norm_eq_abs, abs_lt]; exact ⟨hw.1, hw.2.1⟩
      have h2 : ‖w.snd‖ < r / 2 := hw.2.2
      rw [WithLp.prod_norm_eq_of_L2]
      have hsq : ‖w.fst‖ ^ 2 + ‖w.snd‖ ^ 2 < r ^ 2 := by
        nlinarith [norm_nonneg w.fst, norm_nonneg w.snd]
      calc Real.sqrt (‖w.fst‖ ^ 2 + ‖w.snd‖ ^ 2) < Real.sqrt (r ^ 2) :=
            Real.sqrt_lt_sqrt (by positivity) hsq
        _ = r := Real.sqrt_sq hr.le
    rw [← inter_eq_right.mpr hsub, ← inter_assoc, hEq, inter_assoc]

end HasContinuousBoundaryDefs

/-! ### Canonical Witnesses, Counterexample, and One-Dimensional Characterization -/

section ExamplesAnd1D

/-- Canonical linear isometry equivalence `ℝ ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E)` for any subsingleton real
normed space `E` (such as `EuclideanSpace ℝ (Fin 0)`). -/
def realToWithLpProdLIE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Subsingleton E] :
    ℝ ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E) where
  toFun t := WithLp.toLp 2 (t, (0 : E))
  invFun z := z.fst
  map_add' _ _ := WithLp.ofLp_injective 2 (Prod.ext rfl (Subsingleton.elim _ _))
  map_smul' _ _ := WithLp.ofLp_injective 2 (Prod.ext rfl (Subsingleton.elim _ _))
  left_inv _ := rfl
  right_inv _ := WithLp.ofLp_injective 2 (Prod.ext rfl (Subsingleton.elim _ _))
  norm_map' t := by
    rw [WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖t‖ ^ 2 + ‖(0 : E)‖ ^ 2) = ‖t‖
    simp [Real.sqrt_sq_eq_abs]

@[simp, grind =]
theorem realToWithLpProdLIE_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Subsingleton E] (t : ℝ) : (realToWithLpProdLIE E t).fst = t := by rfl

@[simp, grind =]
theorem realToWithLpProdLIE_symm_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Subsingleton E] (z : WithLp 2 (ℝ × E)) : (realToWithLpProdLIE E).symm z = z.fst := by rfl

/-- The half-space `{z : WithLp 2 (ℝ × E) | 0 < z.fst}` has continuous boundary. -/
theorem hasContinuousBoundary_halfSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ({z : WithLp 2 (ℝ × E) | 0 < z.fst}).HasContinuousBoundary E :=
  (isLipschitzDomain_setOf_lt_fst (E := E) (γ := fun _ ↦ (0 : ℝ)) (K := 0)
    (LipschitzWith.const 0)).hasContinuousBoundary

/-- Every open ball of positive radius in `WithLp 2 (ℝ × E)` (for an inner product space `E`) has
continuous boundary. -/
theorem hasContinuousBoundary_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : WithLp 2 (ℝ × E)) {r : ℝ} (hr : 0 < r) :
    (ball c r).HasContinuousBoundary E :=
  (TauCeti.isLipschitzDomainWith_ball c hr zero_lt_one).isLipschitzDomain.hasContinuousBoundary

private lemma hasContinuousBoundaryAt_real_of_right_side {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Subsingleton E] {Omega : Set ℝ} {z r : ℝ} (hr : 0 < r)
    (h : ∀ t ∈ Ioo (z - r) (z + r), t ∈ Omega ↔ z < t) :
    Omega.HasContinuousBoundaryAt E z := by
  let e : ℝ ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E) :=
    (AffineIsometryEquiv.constVAdd ℝ ℝ (-z)).trans (realToWithLpProdLIE E).toAffineIsometryEquiv
  refine ⟨e, fun _ ↦ 0, r, r, by simp [e], (isContinuousChartWith_iff ..).mpr
    ⟨hr, hr, continuous_const, fun w hw ↦ ?_⟩⟩
  rw [mem_normalCylinder] at hw
  have he_symm : e.symm w = w.fst + z := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply WithLp.ofLp_injective 2
    exact Prod.ext (by simp [e, vadd_eq_add]) (Subsingleton.elim _ _)
  rw [he_symm]
  simpa [sub_lt_iff_lt_add, lt_add_iff_pos_left] using
    h (w.fst + z) ⟨by linarith [hw.1], by linarith [hw.2.1]⟩

private lemma hasContinuousBoundaryAt_real_of_left_side {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Subsingleton E] {Omega : Set ℝ} {z r : ℝ} (hr : 0 < r)
    (h : ∀ t ∈ Ioo (z - r) (z + r), t ∈ Omega ↔ t < z) :
    Omega.HasContinuousBoundaryAt E z := by
  let negL : ℝ ≃ₗᵢ[ℝ] ℝ := LinearIsometryEquiv.neg ℝ
  let e : ℝ ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E) :=
    ((AffineIsometryEquiv.constVAdd ℝ ℝ (-z)).trans negL.toAffineIsometryEquiv).trans
      (realToWithLpProdLIE E).toAffineIsometryEquiv
  refine ⟨e, fun _ ↦ 0, r, r, by simp [e, negL], (isContinuousChartWith_iff ..).mpr
    ⟨hr, hr, continuous_const, fun w hw ↦ ?_⟩⟩
  rw [mem_normalCylinder] at hw
  have he_symm : e.symm w = z - w.fst := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply WithLp.ofLp_injective 2
    exact Prod.ext (by simp [e, negL, vadd_eq_add]) (Subsingleton.elim _ _)
  rw [he_symm]
  have hmem := h (z - w.fst) ⟨by linarith [hw.2.1], by linarith [hw.1]⟩
  simpa [sub_lt_self_iff] using hmem

/-- Every open interval `Ioo a b ⊆ ℝ` has continuous boundary (with any subsingleton tangential
space `E`, e.g. `EuclideanSpace ℝ (Fin 0)`). -/
theorem hasContinuousBoundary_Ioo (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Subsingleton E] (a b : ℝ) : (Ioo a b).HasContinuousBoundary E := by
  refine ⟨isOpen_Ioo, fun z hz ↦ ?_⟩
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba] at hz
  · rw [frontier_Ioo hab] at hz
    rcases hz with rfl | rfl
    · exact hasContinuousBoundaryAt_real_of_right_side (sub_pos.mpr hab) fun t ht ↦
        ⟨fun h ↦ h.1, fun h ↦ ⟨h, by linarith [ht.2]⟩⟩
    · exact hasContinuousBoundaryAt_real_of_left_side (sub_pos.mpr hab) fun t ht ↦
        ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith [ht.1], h⟩⟩

/-- In dimension 1, any continuous boundary chart at a frontier point `z ∈ frontier Omega` forces
`Omega` to lie strictly on one side of `z` inside a small interval `(z - r, z + r)`. -/
private lemma exists_one_sided_nhds_of_hasContinuousBoundaryAt_real {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Subsingleton E] {Omega : Set ℝ} {z : ℝ}
    (hz : z ∈ frontier Omega) (h : Omega.HasContinuousBoundaryAt E z) :
    ∃ r > 0, (∀ t ∈ Ioo (z - r) (z + r), t ∈ Omega ↔ z < t) ∨
      (∀ t ∈ Ioo (z - r) (z + r), t ∈ Omega ↔ t < z) := by
  obtain ⟨e, φ, a, b, hez, hchart⟩ := h
  have hφ0 : φ 0 = 0 := hchart.apply_zero_of_mem_frontier hz hez
  have hφ_zero : ∀ y : E, φ y = 0 := fun y ↦ by rw [Subsingleton.elim y 0, hφ0]
  let α : ℝ := (e.linear (1 : ℝ)).fst
  have hα_abs : |α| = 1 := by
    have hnorm := e.linearIsometryEquiv.norm_map (1 : ℝ)
    have hsnd : (e.linear (1 : ℝ)).snd = 0 := Subsingleton.elim _ 0
    have h1 : ‖e.linear (1 : ℝ)‖ = |α| := by
      rw [WithLp.prod_norm_eq_of_L2, hsnd, norm_zero, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
    change ‖e.linear (1 : ℝ)‖ = ‖(1 : ℝ)‖ at hnorm
    rw [h1, norm_one] at hnorm
    exact hnorm
  have he_fst : ∀ t : ℝ, (e t).fst = α * (t - z) := fun t ↦ by
    have h1 : e t = e.linear (t - z) := by
      simpa [hez, vsub_eq_sub] using (e.map_vsub t z).symm
    have h2 : e.linear (t - z) = (t - z) • e.linear 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [h1, h2]
    change (t - z) * α = α * (t - z)
    ring
  have hcyl : ∀ t ∈ Ioo (z - a) (z + a), e t ∈ normalCylinder a b := fun t ht ↦ by
    rw [mem_normalCylinder, he_fst t, Subsingleton.elim (e t).snd (0 : E), norm_zero]
    have habs : |α * (t - z)| < a := by
      rw [abs_mul, hα_abs, one_mul, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨(abs_lt.mp habs).1, (abs_lt.mp habs).2, hchart.radius_pos⟩
  refine ⟨a, hchart.height_pos, ?_⟩
  rcases eq_or_eq_neg_of_abs_eq hα_abs with hα | hα
  · left
    intro t ht
    rw [hchart.mem_iff (hcyl t ht), hφ_zero, he_fst t, hα, one_mul, sub_pos]
  · right
    intro t ht
    rw [hchart.mem_iff (hcyl t ht), hφ_zero, he_fst t, hα, neg_one_mul, neg_sub, sub_pos]

/-- Negative witness: the punctured open interval `(0, 1) ∪ (1, 2)` does not have continuous
boundary at `1` (hence does not have continuous boundary). -/
theorem not_hasContinuousBoundary_punctured_Ioo (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Subsingleton E] :
    ¬ (Ioo (0 : ℝ) 1 ∪ Ioo 1 2).HasContinuousBoundary E := by
  intro h
  set Ω : Set ℝ := Ioo (0 : ℝ) 1 ∪ Ioo 1 2
  have h1_mem_cl : (1 : ℝ) ∈ closure Ω := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨1 - min (ε / 2) (1 / 2), Or.inl ⟨?_, ?_⟩, ?_⟩
    · linarith [min_le_right (ε / 2) (1 / 2)]
    · linarith [lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 2)]
    · rw [Real.dist_eq, sub_sub_cancel, abs_of_pos (lt_min (half_pos hε) (by norm_num))]
      linarith [min_le_left (ε / 2) (1 / 2)]
  have h1_notMem : (1 : ℝ) ∉ Ω := by simp [Ω]
  have h1_fr : (1 : ℝ) ∈ frontier Ω := ⟨h1_mem_cl, by rwa [h.1.interior_eq]⟩
  obtain ⟨r, hr, hside⟩ := exists_one_sided_nhds_of_hasContinuousBoundaryAt_real h1_fr (h.2 1 h1_fr)
  let δ := min (r / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hr) (by norm_num)
  have hδ_lt : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
  have hleft : 1 - δ ∈ Ω := Or.inl ⟨by linarith, by linarith⟩
  have hright : 1 + δ ∈ Ω := Or.inr ⟨by linarith, by linarith⟩
  rcases hside with hrside | hlside
  · have := (hrside (1 - δ) ⟨by linarith, by linarith⟩).mp hleft; linarith
  · have := (hlside (1 + δ) ⟨by linarith, by linarith⟩).mp hright; linarith

/-- **One-dimensional characterization of bounded open sets with continuous boundary**: a bounded
open set `Omega ⊆ ℝ` has continuous boundary if and only if it is a finite union of bounded open
intervals `(a_i, b_i)` (`a_i < b_i`) whose closures `[a_i, b_i]` are pairwise disjoint. -/
theorem hasContinuousBoundary_real_iff_finite_disjoint_Ioo (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Subsingleton E] {Omega : Set ℝ}
    (hopen : IsOpen Omega) (hbdd : Bornology.IsBounded Omega) :
    Omega.HasContinuousBoundary E ↔
      ∃ (n : ℕ) (a b : Fin n → ℝ), (∀ i, a i < b i) ∧
        Pairwise (fun i j ↦ Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))) ∧
        Omega = ⋃ i, Ioo (a i) (b i) := by
  classical
  constructor
  · intro hcb
    -- Step 1: Each frontier point is isolated in `frontier Omega` via one-sided neighborhoods.
    have hisol : ∀ z ∈ frontier Omega, ∃ r > 0, frontier Omega ∩ Ioo (z - r) (z + r) = {z} := by
      intro z hz
      obtain ⟨r, hr, hside⟩ := exists_one_sided_nhds_of_hasContinuousBoundaryAt_real hz (hcb.2 z hz)
      refine ⟨r, hr, subset_antisymm (fun t ⟨htfr, htr⟩ ↦ ?_)
        (singleton_subset_iff.mpr ⟨hz, by linarith, by linarith⟩)⟩
      by_contra htz
      have hnotMem : t ∉ Omega := by rw [← hopen.interior_eq]; exact htfr.2
      rcases hside with hR | hL
      · have ht_lt : t < z := lt_of_le_of_ne (not_lt.mp fun hgt ↦ hnotMem ((hR t htr).mpr hgt)) htz
        have hdisj : Disjoint (Ioo (z - r) z) Omega := disjoint_left.mpr fun s hs hsΩ ↦
          not_lt.mpr hs.2.le ((hR s ⟨hs.1, hs.2.trans (by linarith)⟩).mp hsΩ)
        have hopen_nhds : Ioo (z - r) z ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨htr.1, ht_lt⟩
        obtain ⟨s, hs, hsΩ⟩ := mem_closure_iff_nhds.mp htfr.1 (Ioo (z - r) z) hopen_nhds
        exact Set.disjoint_left.mp hdisj hs hsΩ
      · have ht_gt : z < t := lt_of_le_of_ne (not_lt.mp fun hlt ↦ hnotMem ((hL t htr).mpr hlt))
          (Ne.symm htz)
        have hdisj : Disjoint (Ioo z (z + r)) Omega := disjoint_left.mpr fun s hs hsΩ ↦
          not_lt.mpr hs.1.le ((hL s ⟨by linarith [hs.1], hs.2⟩).mp hsΩ)
        have hopen_nhds : Ioo z (z + r) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨ht_gt, htr.2⟩
        obtain ⟨s, hs, hsΩ⟩ := mem_closure_iff_nhds.mp htfr.1 (Ioo z (z + r)) hopen_nhds
        exact Set.disjoint_left.mp hdisj hs hsΩ
    -- Step 2: `frontier Omega` is compact and discrete, hence finite.
    have hfr_comp : IsCompact (frontier Omega) :=
      isCompact_of_isClosed_isBounded isClosed_frontier
        (hbdd.closure.subset frontier_subset_closure)
    choose r_fr hr_fr hfr_isol using hisol
    obtain ⟨t_fr, ht_fr_sub, hfr_cover⟩ := hfr_comp.elim_nhds_subcover
      (fun z ↦ if hz : z ∈ frontier Omega then Ioo (z - r_fr z hz) (z + r_fr z hz) else univ)
      fun z hz ↦ by
        simp only [hz, ↓reduceDIte]
        exact isOpen_Ioo.mem_nhds ⟨by linarith [hr_fr z hz], by linarith [hr_fr z hz]⟩
    have hfr_eq : frontier Omega = (t_fr : Set ℝ) := subset_antisymm (fun z hz ↦ by
      obtain ⟨w, hwt, hzw⟩ := mem_iUnion₂.mp (hfr_cover hz)
      have hw : w ∈ frontier Omega := ht_fr_sub w hwt
      simp only [hw, ↓reduceDIte] at hzw
      have : z = w := mem_singleton_iff.mp (hfr_isol w hw ▸ ⟨hz, hzw⟩)
      exact this ▸ hwt) (fun z hz ↦ ht_fr_sub z hz)
    have hfr_fin : (frontier Omega).Finite := hfr_eq ▸ t_fr.finite_toSet
    -- Step 3: For each `x ∈ Omega`, define the maximal open interval `(L x, R x) ⊆ Omega`.
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
    have hM_out : ∀ t : ℝ, M + 1 ≤ |t| → t ∉ Omega := fun t ht htΩ ↦ by
      have := hM t htΩ; rw [Real.norm_eq_abs] at this; linarith
    let L : ℝ → ℝ := fun x ↦ sSup {t : ℝ | t < x ∧ t ∉ Omega}
    let R : ℝ → ℝ := fun x ↦ sInf {t : ℝ | x < t ∧ t ∉ Omega}
    have hL_ne : ∀ x : ℝ, {t : ℝ | t < x ∧ t ∉ Omega}.Nonempty := fun x ↦
      ⟨min (x - 1) (-(max M 0 + 1)), min_lt_of_left_lt (by linarith),
        hM_out _ (by
          have h1 : min (x - 1) (-(max M 0 + 1)) ≤ -(max M 0 + 1) := min_le_right _ _
          have h2 : max M 0 + 1 ≤ |min (x - 1) (-(max M 0 + 1))| := by
            rw [abs_of_nonpos (by linarith [le_max_right M 0])]; linarith
          linarith [le_max_left M 0])⟩
    have hR_ne : ∀ x : ℝ, {t : ℝ | x < t ∧ t ∉ Omega}.Nonempty := fun x ↦
      ⟨max (x + 1) (max M 0 + 1), lt_max_of_lt_left (by linarith),
        hM_out _ (by
          have h1 : max M 0 + 1 ≤ max (x + 1) (max M 0 + 1) := le_max_right _ _
          rw [abs_of_nonneg (by linarith [le_max_right M 0])]
          linarith [le_max_left M 0])⟩
    have hL_bdd : ∀ x : ℝ, BddAbove {t : ℝ | t < x ∧ t ∉ Omega} :=
      fun x ↦ ⟨x, fun _ ht ↦ ht.1.le⟩
    have hR_bdd : ∀ x : ℝ, BddBelow {t : ℝ | x < t ∧ t ∉ Omega} :=
      fun x ↦ ⟨x, fun _ ht ↦ ht.1.le⟩
    have hLR : ∀ x ∈ Omega, L x < x ∧ x < R x ∧ Ioo (L x) (R x) ⊆ Omega ∧
        L x ∈ frontier Omega ∧ R x ∈ frontier Omega := by
      intro x hx
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x hx
      have hLx : L x ≤ x - δ := csSup_le (hL_ne x) fun t ht ↦ by
        by_contra hgt; push Not at hgt
        exact ht.2 (hball (by
          rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith [ht.1]⟩))
      have hRx : x + δ ≤ R x := le_csInf (hR_ne x) fun t ht ↦ by
        by_contra hlt; push Not at hlt
        exact ht.2 (hball (by
          rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith⟩))
      have hsub : Ioo (L x) (R x) ⊆ Omega := fun t ht ↦ by
        by_contra htΩ
        rcases lt_trichotomy t x with htx | rfl | hxt
        · exact absurd (le_csSup (hL_bdd x) ⟨htx, htΩ⟩) (not_le.mpr ht.1)
        · exact htΩ hx
        · exact absurd (csInf_le (hR_bdd x) ⟨hxt, htΩ⟩) (not_le.mpr ht.2)
      have hL_notMem : L x ∉ Omega := fun hLΩ ↦ by
        obtain ⟨ε, hε, hLball⟩ := Metric.isOpen_iff.mp hopen (L x) hLΩ
        have hle : L x ≤ L x - ε := csSup_le (hL_ne x) fun t ht ↦ by
          have htL : t ≤ L x := le_csSup (hL_bdd x) ht
          by_contra hgt; push Not at hgt
          exact ht.2 (hLball (by
            rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩))
        linarith
      have hR_notMem : R x ∉ Omega := fun hRΩ ↦ by
        obtain ⟨ε, hε, hRball⟩ := Metric.isOpen_iff.mp hopen (R x) hRΩ
        have hge : R x + ε ≤ R x := le_csInf (hR_ne x) fun t ht ↦ by
          have hRt : R x ≤ t := csInf_le (hR_bdd x) ht
          by_contra hlt; push Not at hlt
          exact ht.2 (hRball (by
            rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩))
        linarith
      have hL_cl : L x ∈ closure Omega := Metric.mem_closure_iff.mpr fun ε hε ↦ by
        let s := min (L x + ε / 2) x
        refine ⟨s, hsub ⟨lt_min (by linarith) (by linarith),
          (min_le_right _ _).trans_lt (by linarith)⟩, ?_⟩
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_min (by linarith) (by linarith)))]
        linarith [min_le_left (L x + ε / 2) x]
      have hR_cl : R x ∈ closure Omega := Metric.mem_closure_iff.mpr fun ε hε ↦ by
        let s := max (R x - ε / 2) x
        refine ⟨s, hsub ⟨(by linarith : L x < x).trans_le (le_max_right _ _),
          max_lt (by linarith) (by linarith)⟩, ?_⟩
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (max_le (by linarith) (by linarith)))]
        linarith [le_max_left (R x - ε / 2) x]
      exact ⟨by linarith, by linarith, hsub, ⟨hL_cl, by rwa [hopen.interior_eq]⟩,
        ⟨hR_cl, by rwa [hopen.interior_eq]⟩⟩
    -- Step 4: Collect the finite set of endpoint pairs `(L x, R x)` from `frontier Omega`.
    let P : Set (ℝ × ℝ) := (fun x ↦ (L x, R x)) '' Omega
    have hP_sub : P ⊆ frontier Omega ×ˢ frontier Omega := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨(hLR x hx).2.2.2.1, (hLR x hx).2.2.2.2⟩
    have hP_fin : P.Finite := (hfr_fin.prod hfr_fin).subset hP_sub
    let pf : Finset (ℝ × ℝ) := hP_fin.toFinset
    let eqv := pf.equivFin
    refine ⟨pf.card, fun i ↦ (eqv.symm i).val.1, fun i ↦ (eqv.symm i).val.2, ?_, ?_, ?_⟩
    · intro i
      have hi : (eqv.symm i).val ∈ P := hP_fin.mem_toFinset.mp (eqv.symm i).property
      obtain ⟨x, hx, hEq⟩ := hi
      have h1 := (hLR x hx).1; have h2 := (hLR x hx).2.1
      dsimp only; rw [← hEq]; exact h1.trans h2
    · intro i j hij
      have hiP : (eqv.symm i).val ∈ P := hP_fin.mem_toFinset.mp (eqv.symm i).property
      have hjP : (eqv.symm j).val ∈ P := hP_fin.mem_toFinset.mp (eqv.symm j).property
      obtain ⟨x, hx, hxEq⟩ := hiP
      obtain ⟨y, hy, hyEq⟩ := hjP
      have hne_pair : (L x, R x) ≠ (L y, R y) := fun h ↦
        hij (eqv.symm.injective (Subtype.ext (hxEq.symm.trans (h.trans hyEq))))
      dsimp only; rw [← hxEq, ← hyEq]; dsimp only
      have hIoo_disj : Disjoint (Ioo (L x) (R x)) (Ioo (L y) (R y)) := by
        rw [Set.disjoint_iff]
        rintro t ⟨htx, hty⟩
        have hLxLy : L x = L y := le_antisymm
          (csSup_le (hL_ne x) fun s hs ↦ by
            have hs_le : s ≤ L x := le_csSup (hL_bdd x) hs
            have hsy : s < y := by
              by_contra hys; push Not at hys
              exact hs.2 ((hLR y hy).2.2.1 ⟨(hLR y hy).1.trans_le hys,
                hs_le.trans_lt (htx.1.trans hty.2)⟩)
            exact le_csSup (hL_bdd y) ⟨hsy, hs.2⟩)
          (csSup_le (hL_ne y) fun s hs ↦ by
            have hs_le : s ≤ L y := le_csSup (hL_bdd y) hs
            have hsx : s < x := by
              by_contra hxs; push Not at hxs
              exact hs.2 ((hLR x hx).2.2.1 ⟨(hLR x hx).1.trans_le hxs,
                hs_le.trans_lt (hty.1.trans htx.2)⟩)
            exact le_csSup (hL_bdd x) ⟨hsx, hs.2⟩)
        have hRxRy : R x = R y := le_antisymm
          (le_csInf (hR_ne y) fun s hs ↦ by
            have hRs : R y ≤ s := csInf_le (hR_bdd y) hs
            have hxs : x < s := by
              by_contra hsx; push Not at hsx
              exact hs.2 ((hLR x hx).2.2.1 ⟨(htx.1.trans hty.2).trans_le hRs,
                hsx.trans_lt (hLR x hx).2.1⟩)
            exact csInf_le (hR_bdd x) ⟨hxs, hs.2⟩)
          (le_csInf (hR_ne x) fun s hs ↦ by
            have hRs : R x ≤ s := csInf_le (hR_bdd x) hs
            have hys : y < s := by
              by_contra hsy; push Not at hsy
              exact hs.2 ((hLR y hy).2.2.1 ⟨(hty.1.trans htx.2).trans_le hRs,
                hsy.trans_lt (hLR y hy).2.1⟩)
            exact csInf_le (hR_bdd y) ⟨hys, hs.2⟩)
        exact hne_pair (Prod.ext hLxLy hRxRy)
      rw [Set.disjoint_iff]
      rintro t ⟨htx, hty⟩
      -- If `t ∈ [L x, R x] ∩ [L y, R y]` while `(L x, R x) ∩ (L y, R y) = ∅`, then `t` is a
      -- shared endpoint `R x = L y` or `R y = L x`, violating the one-sided boundary condition.
      have hRx_lt_Ly_or : R x ≤ L y ∨ R y ≤ L x := by
        by_contra h; push Not at h
        have hmid : max (L x) (L y) < min (R x) (R y) :=
          max_lt (lt_min ((hLR x hx).1.trans (hLR x hx).2.1) h.2)
            (lt_min h.1 ((hLR y hy).1.trans (hLR y hy).2.1))
        let m := (max (L x) (L y) + min (R x) (R y)) / 2
        have hm1 : max (L x) (L y) < m := by dsimp only [m]; linarith
        have hm2 : m < min (R x) (R y) := by dsimp only [m]; linarith
        exact Set.disjoint_left.mp hIoo_disj
          ⟨(le_max_left _ _).trans_lt hm1, hm2.trans_le (min_le_left _ _)⟩
          ⟨(le_max_right _ _).trans_lt hm1, hm2.trans_le (min_le_right _ _)⟩
      have hcontradict : ∀ (u v : ℝ), u ∈ Omega → v ∈ Omega → R u = L v → False := by
        intro u v hu hv hEq
        let z := R u
        have hzfr : z ∈ frontier Omega := (hLR u hu).2.2.2.2
        obtain ⟨r, hr, hside⟩ :=
          exists_one_sided_nhds_of_hasContinuousBoundaryAt_real hzfr (hcb.2 z hzfr)
        have hLu : L u < z := (hLR u hu).1.trans (hLR u hu).2.1
        have hRv : z < R v := by
          rw [show z = L v from hEq]
          exact (hLR v hv).1.trans (hLR v hv).2.1
        let δ := min (r / 2) (min ((z - L u) / 2) ((R v - z) / 2))
        have hδ : 0 < δ := lt_min (half_pos hr)
          (lt_min (half_pos (sub_pos.mpr hLu)) (half_pos (sub_pos.mpr hRv)))
        have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
        have hδu : δ < z - L u :=
          (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr hLu)))
        have hδv : δ < R v - z :=
          (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hRv)))
        have hleft_mem : z - δ ∈ Omega := (hLR u hu).2.2.1 ⟨by linarith, by linarith⟩
        have hright_mem : z + δ ∈ Omega := (hLR v hv).2.2.1 ⟨by linarith, by linarith⟩
        rcases hside with hR' | hL'
        · linarith [(hR' (z - δ) ⟨by linarith, by linarith⟩).mp hleft_mem]
        · linarith [(hL' (z + δ) ⟨by linarith, by linarith⟩).mp hright_mem]
      rcases hRx_lt_Ly_or with h1 | h2
      · exact hcontradict x y hx hy (le_antisymm h1 (hty.1.trans htx.2))
      · exact hcontradict y x hy hx (le_antisymm h2 (htx.1.trans hty.2))
    · ext x
      simp only [mem_iUnion]
      constructor
      · intro hx
        have hmem : (L x, R x) ∈ pf := hP_fin.mem_toFinset.mpr ⟨x, hx, rfl⟩
        refine ⟨eqv ⟨(L x, R x), hmem⟩, ?_⟩
        simpa using ⟨(hLR x hx).1, (hLR x hx).2.1⟩
      · rintro ⟨i, hi⟩
        obtain ⟨y, hy, hEq⟩ := hP_fin.mem_toFinset.mp (eqv.symm i).property
        rw [← hEq] at hi
        exact (hLR y hy).2.2.1 hi
  · rintro ⟨n, a, b, hab, hdisj, rfl⟩
    refine ⟨isOpen_iUnion fun _ ↦ isOpen_Ioo, fun z hz ↦ ?_⟩
    have hcl_eq : closure (⋃ i, Ioo (a i) (b i)) = ⋃ i, Icc (a i) (b i) := by
      rw [closure_iUnion_of_finite]
      exact iUnion_congr fun i ↦ closure_Ioo (hab i).ne
    have hzcl : z ∈ ⋃ i, Icc (a i) (b i) := hcl_eq ▸ hz.1
    obtain ⟨i, hi⟩ := mem_iUnion.mp hzcl
    have hnot : z ∉ Ioo (a i) (b i) := fun h ↦
      hz.2 (by rw [(isOpen_iUnion fun _ ↦ isOpen_Ioo).interior_eq]; exact mem_iUnion.mpr ⟨i, h⟩)
    -- Choose `r > 0` separating `z` from each other interval `[a j, b j]` (`j ≠ i`).
    have hsep : ∀ j : Fin n, j ≠ i → ∃ r > 0, Disjoint (Ioo (z - r) (z + r)) (Ioo (a j) (b j)) := by
      intro j hji
      have hzj : z ∉ Icc (a j) (b j) := Set.disjoint_left.mp (hdisj hji.symm) hi
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isClosed_Icc.isOpen_compl z hzj
      refine ⟨r, hr, disjoint_left.mpr fun t ht htI ↦ ?_⟩
      exact hball (by
        rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (Ioo_subset_Icc_self htI)
    choose rj hrj hdj using hsep
    -- Construct a single positive radius separating `z` from all other intervals.
    have hex_r : ∃ r > 0, r ≤ b i - a i ∧
        ∀ j : Fin n, j ≠ i → Disjoint (Ioo (z - r) (z + r)) (Ioo (a j) (b j)) := by
      have hfin : ∀ s : Finset (Fin n), (∀ j ∈ s, j ≠ i) →
          ∃ r > 0, r ≤ b i - a i ∧
            ∀ j ∈ s, Disjoint (Ioo (z - r) (z + r)) (Ioo (a j) (b j)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; exact ⟨b i - a i, sub_pos.mpr (hab i), le_rfl, by simp⟩
        | insert j s _ ih =>
          intro hs
          have hji : j ≠ i := hs j (Finset.mem_insert_self j s)
          obtain ⟨r₁, hr₁, hr₁le, hr₁d⟩ := ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)
          refine ⟨min r₁ (rj j hji), lt_min hr₁ (hrj j hji), (min_le_left _ _).trans hr₁le,
            fun k hk ↦ ?_⟩
          rcases Finset.mem_insert.mp hk with hkj | hks
          · rw [hkj]
            exact (hdj j hji).mono_left (Ioo_subset_Ioo (by linarith [min_le_right r₁ (rj j hji)])
              (by linarith [min_le_right r₁ (rj j hji)]))
          · exact (hr₁d k hks).mono_left (Ioo_subset_Ioo (by linarith [min_le_left r₁ (rj j hji)])
              (by linarith [min_le_left r₁ (rj j hji)]))
      obtain ⟨r₀, hr₀, hr₀le, hr₀d⟩ :=
        hfin (Finset.univ.erase i) fun j hj ↦ (Finset.mem_erase.mp hj).1
      exact ⟨r₀, hr₀, hr₀le, fun j hji ↦ hr₀d j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)⟩
    obtain ⟨r₀, hr₀, hr₀le, hr₀d⟩ := hex_r
    have hlocal : ∀ t ∈ Ioo (z - r₀) (z + r₀),
        (t ∈ ⋃ j, Ioo (a j) (b j)) ↔ t ∈ Ioo (a i) (b i) := fun t ht ↦ by
      simp only [mem_iUnion]
      refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun h ↦ ⟨i, h⟩⟩
      by_cases hji : j = i
      · exact hji ▸ hj
      · exact (Set.disjoint_left.mp (hr₀d j hji) ht hj).elim
    have hzb : z = a i ∨ z = b i := by
      rcases hi.1.eq_or_lt with h1 | h1
      · exact Or.inl h1.symm
      · rcases hi.2.eq_or_lt with h2 | h2
        · exact Or.inr h2
        · exact (hnot ⟨h1, h2⟩).elim
    rcases hzb with rfl | rfl
    · exact hasContinuousBoundaryAt_real_of_right_side hr₀ fun t ht ↦ by
        rw [hlocal t ht]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by linarith [ht.2]⟩⟩
    · exact hasContinuousBoundaryAt_real_of_left_side hr₀ fun t ht ↦ by
        rw [hlocal t ht]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith [ht.1], h⟩⟩

end ExamplesAnd1D

end Set

/-! ### Support under Affine Precomposition, Whole-Space Zero Extension, and Affine Pullbacks -/

namespace TauCeti

section SupportAndExtendByZero

/-- The topological support of `f ∘ (x ↦ B x + b)` is the preimage of `tsupport f` under
`x ↦ B x + b` (stated as inclusion for convenience in cutoff arguments). -/
theorem tsupport_comp_affine_subset {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Zero F] (B : E ≃L[ℝ] E) (b : E) (f : E → F) :
    tsupport (fun x ↦ f (B x + b)) ⊆ (fun x ↦ B x + b) ⁻¹' tsupport f := by
  let h : E ≃ₜ E := B.toHomeomorph.trans (Homeomorph.addRight b)
  change tsupport (f ∘ h) ⊆ h ⁻¹' tsupport f
  rw [tsupport, tsupport, Function.support_comp_eq_preimage, h.preimage_closure]

/-- Exact preimage identity for `tsupport (fun x ↦ f (B x + b))`. -/
theorem tsupport_comp_affine_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Zero F] (B : E ≃L[ℝ] E) (b : E) (f : E → F) :
    tsupport (fun x ↦ f (B x + b)) = (fun x ↦ B x + b) ⁻¹' tsupport f := by
  let h : E ≃ₜ E := B.toHomeomorph.trans (Homeomorph.addRight b)
  change tsupport (f ∘ h) = h ⁻¹' tsupport f
  rw [tsupport, tsupport, Function.support_comp_eq_preimage, h.preimage_closure]

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Linear isometry extending `W^{k,p}_0(Ω, μ)` by zero into the whole-space Sobolev space
`W^{k,p}(E, μ)`. -/
def Wkp0.extendByZeroTop (k : ℕ) : Wkp0 mu Omega p k →ₗᵢ[ℝ] Wkp mu ⊤ p k :=
  (wkp0Submodule mu ⊤ p k).toSubmodule.subtypeₗᵢ.comp (Wkp0.extendByZeroₗᵢ le_top k)

theorem Wkp0.extendByZeroTop_def (k : ℕ) (u : Wkp0 mu Omega p k) :
    Wkp0.extendByZeroTop k u = (Wkp0.extendByZeroₗᵢ le_top k u : Wkp mu ⊤ p k) := by rfl

@[simp]
theorem Wkp0.extendByZeroTop_ofTestFunctionₗ (k : ℕ) (φ : 𝓓(Omega, ℝ)) :
    Wkp0.extendByZeroTop (mu := mu) (p := p) k (Wkp0.ofTestFunctionₗ k φ) =
      Wkp.ofTestFunctionₗ (mu := mu) (Omega := ⊤) (p := p) k (TestFunction.monoCLM ℝ φ) := by
  simp [Wkp0.extendByZeroTop_def]

@[simp]
theorem Wkp0.value_extendByZeroTop (k : ℕ) (u : Wkp0 mu Omega p k) :
    Wkp.value k (Wkp0.extendByZeroTop k u) =
      extendByZeroLpₗᵢ ℝ mu Omega.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr le_top)
        (Wkp.value k (u : Wkp mu Omega p k)) :=
  Wkp0.value_extendByZeroₗᵢ le_top k u

@[simp]
theorem Wkp0.restrictL_extendByZeroTop (k : ℕ) (u : Wkp0 mu Omega p k) :
    Wkp.restrictL le_top k (Wkp0.extendByZeroTop k u) = (u : Wkp mu Omega p k) :=
  Wkp0.restrictL_extendByZeroₗᵢ le_top k u

/-- Whole-space zero extension is bipositive: `0 ≤ extendByZeroTop k u ↔ 0 ≤ u`. -/
@[grind =]
theorem Wkp0.extendByZeroTop_nonneg_iff (k : ℕ) (u : Wkp0 mu Omega p k) :
    0 ≤ Wkp0.extendByZeroTop k u ↔ 0 ≤ u := by
  rw [Wkp.nonneg_iff_ae, Wkp0.nonneg_iff_ae, Wkp0.value_extendByZeroTop]
  constructor
  · intro h
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (le_top : Omega ≤ ⊤)) h,
      coeFn_extendByZeroLpₗᵢ_restrict ℝ Omega.isOpen.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr le_top) (Wkp.value k (u : Wkp mu Omega p k))] with x hx hEq
    rwa [hEq] at hx
  · intro h
    filter_upwards [coeFn_extendByZeroLpₗᵢ ℝ Omega.isOpen.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr le_top) (Wkp.value k (u : Wkp mu Omega p k)),
      ae_restrict_of_ae ((ae_restrict_iff' Omega.isOpen.measurableSet).mp h)] with x hEq hx
    rw [hEq]
    by_cases hxΩ : x ∈ (Omega : Set E)
    · rw [indicator_of_mem hxΩ]; exact hx hxΩ
    · rw [indicator_of_notMem hxΩ]

end SupportAndExtendByZero

section AffinePullbacks

/-- If a sequence of continuous linear equivalences `B n : E ≃L[ℝ] E` converges to `id` in operator
norm, then their inverses `(B n).symm` also converge to `id` in operator norm. -/
theorem tendsto_continuousLinearEquiv_symm_of_tendsto_id {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {B : ℕ → E ≃L[ℝ] E}
    (hB : Tendsto (fun n ↦ (B n : E →L[ℝ] E)) atTop (𝓝 (ContinuousLinearMap.id ℝ E))) :
    Tendsto (fun n ↦ ((B n).symm : E →L[ℝ] E)) atTop (𝓝 (ContinuousLinearMap.id ℝ E)) := by
  rw [Metric.tendsto_nhds] at hB ⊢
  intro ε hε
  filter_upwards [hB (min (1 / 2) (ε / 2)) (lt_min (by norm_num) (half_pos hε))] with n hn
  rw [dist_eq_norm] at hn ⊢
  have hhalf : ‖(B n : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 :=
    hn.le.trans (min_le_left _ _)
  have hnorm_symm : ‖((B n).symm : E →L[ℝ] E)‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have h1 : ‖(B n).symm x‖ ≤
        ‖x‖ + ‖((B n : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E) ((B n).symm x)‖ := by
      have htri := norm_sub_le (B n ((B n).symm x))
        (((B n : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E) ((B n).symm x))
      simpa [sub_apply] using htri
    have h2 : ‖((B n : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E) ((B n).symm x)‖ ≤
        (1 / 2) * ‖(B n).symm x‖ :=
      ((B n : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_right hhalf (norm_nonneg _))
    change ‖(B n).symm x‖ ≤ 2 * ‖x‖
    linarith
  have hfac : ((B n).symm : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E =
      ((B n).symm : E →L[ℝ] E).comp (ContinuousLinearMap.id ℝ E - (B n : E →L[ℝ] E)) := by
    ext x; simp
  rw [hfac]
  calc ‖((B n).symm : E →L[ℝ] E).comp (ContinuousLinearMap.id ℝ E - (B n : E →L[ℝ] E))‖
      ≤ ‖((B n).symm : E →L[ℝ] E)‖ * ‖ContinuousLinearMap.id ℝ E - (B n : E →L[ℝ] E)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖((B n).symm : E →L[ℝ] E)‖ * ‖(B n : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ := by
        rw [norm_sub_rev]
    _ ≤ 2 * ‖(B n : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ :=
        mul_le_mul_of_nonneg_right hnorm_symm (norm_nonneg _)
    _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left (hn.trans_le (min_le_right _ _)) (by norm_num)
    _ = ε := mul_div_cancel₀ ε two_ne_zero

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Every invertible affine map `x ↦ B x + b` is a `TauCeti.Wkp.IsChangeOfVariables` of every
order `k : ℕ` on `⊤` with constants `‖(B : E →L[ℝ] E)‖` and `|(B : E →L[ℝ] E).det|`. -/
theorem Wkp.isChangeOfVariables_affine (k : ℕ) (B : E ≃L[ℝ] E) (b : E) :
    Wkp.IsChangeOfVariables k (⊤ : Opens E) (⊤ : Opens E) (fun x ↦ B x + b)
      ‖(B : E →L[ℝ] E)‖ |(B : E →L[ℝ] E).det| where
  contDiffOn := (B.contDiff.add contDiff_const).contDiffOn
  differentiableOn := (B.differentiable.add_const b).differentiableOn
  injOn := ((add_left_injective b).comp B.injective).injOn
  mapsTo _ _ := trivial
  norm_iteratedFDeriv_le i hi _ x _ := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [← norm_iteratedFDeriv_fderiv]
    have hd : fderiv ℝ (fun y : E ↦ B y + b) = fun _ ↦ (B : E →L[ℝ] E) :=
      funext fun y ↦ by
        have h1 : HasFDerivAt (fun z : E ↦ B z + b) (B : E →L[ℝ] E) y :=
          B.hasFDerivAt.add_const b
        exact h1.fderiv
    rcases n with _ | n
    · simp [hd]
    · rw [hd, iteratedFDeriv_const_of_ne n.succ_ne_zero]; simp
  pos := abs_pos.mpr (LinearEquiv.isUnit_det' B.toLinearEquiv).ne_zero
  le_abs_det x _ := by
    have h1 : HasFDerivAt (fun z : E ↦ B z + b) (B : E →L[ℝ] E) x := B.hasFDerivAt.add_const b
    rw [h1.fderiv]

private lemma map_restrict_top_affine_le (mu : Measure E) [mu.IsAddHaarMeasure]
    (B : E ≃L[ℝ] E) (b : E) :
    (mu.restrict ((⊤ : Opens E) : Set E)).map (fun x ↦ B x + b) ≤
      (ENNReal.ofReal |(B : E →L[ℝ] E).det|)⁻¹ • mu.restrict ((⊤ : Opens E) : Set E) :=
  (Wkp.isChangeOfVariables_affine 0 B b).map_restrict_le mu

/-- Precomposition `f ↦ f ∘ (x ↦ B x + b)` on `L^p(E, μ)` (`1 ≤ p ≤ ∞`) for an invertible affine
map `x ↦ B x + b`. -/
def affinePullbackLp (mu : Measure E) [mu.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (B : E ≃L[ℝ] E) (b : E) :
    Lp ℝ p (mu.restrict ((⊤ : Opens E) : Set E)) →L[ℝ]
      Lp ℝ p (mu.restrict ((⊤ : Opens E) : Set E)) :=
  Lp.compOfMapLeSmul ℝ (B.continuous.add continuous_const).measurable.aemeasurable
    (ENNReal.inv_ne_top.mpr
      (ENNReal.ofReal_pos.mpr (Wkp.isChangeOfVariables_affine 0 B b).pos).ne')
    (map_restrict_top_affine_le mu B b)

/-- Almost-everywhere evaluation formula for `affinePullbackLp`. -/
theorem affinePullbackLp_ae {mu : Measure E} [mu.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (B : E ≃L[ℝ] E) (b : E) (f : Lp ℝ p (mu.restrict ((⊤ : Opens E) : Set E))) :
    affinePullbackLp mu p B b f =ᵐ[mu.restrict ((⊤ : Opens E) : Set E)] fun x ↦ f (B x + b) :=
  Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ)
    (B.continuous.add continuous_const).measurable.aemeasurable _ _ f

/-- Positivity of `affinePullbackLp`. -/
theorem affinePullbackLp_nonneg {mu : Measure E} [mu.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (B : E ≃L[ℝ] E) (b : E) {f : Lp ℝ p (mu.restrict ((⊤ : Opens E) : Set E))} (hf : 0 ≤ f) :
    0 ≤ affinePullbackLp mu p B b f := by
  rw [← Lp.coeFn_nonneg] at hf ⊢
  filter_upwards [affinePullbackLp_ae B b f,
    (Wkp.isChangeOfVariables_affine 0 B b).ae_comp hf] with x h1 h2
  rw [h1]; exact h2

/-- Precomposition `u ↦ u ∘ (x ↦ B x + b)` on `W^{k,p}(E, μ)` (`1 ≤ p < ∞`, all `k : ℕ`). -/
def affinePullbackWkp (mu : Measure E) [mu.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (_hp : p ≠ ⊤) (k : ℕ) (B : E ≃L[ℝ] E) (b : E) :
    Wkp mu ⊤ p k →L[ℝ] Wkp mu ⊤ p k :=
  Wkp.compL (Wkp.isChangeOfVariables_affine k B b)

/-- Almost-everywhere value formula for `affinePullbackWkp`. -/
theorem value_affinePullbackWkp_ae {mu : Measure E} [mu.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (k : ℕ) (B : E ≃L[ℝ] E) (b : E) (u : Wkp mu ⊤ p k) :
    (Wkp.value k (affinePullbackWkp mu p hp k B b u) : E → ℝ) =ᵐ[mu.restrict
        ((⊤ : Opens E) : Set E)]
      fun x ↦ Wkp.value k u (B x + b) :=
  Wkp.value_compL_ae (Wkp.isChangeOfVariables_affine k B b) u

/-- Compatibility of `affinePullbackWkp` with `affinePullbackLp` on values. -/
theorem value_affinePullbackWkp {mu : Measure E} [mu.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (k : ℕ) (B : E ≃L[ℝ] E) (b : E) (u : Wkp mu ⊤ p k) :
    Wkp.value k (affinePullbackWkp mu p hp k B b u) =
      affinePullbackLp mu p B b (Wkp.value k u) :=
  Lp.ext ((value_affinePullbackWkp_ae hp k B b u).trans (affinePullbackLp_ae B b _).symm)

/-- Positivity of `affinePullbackWkp`. -/
theorem affinePullbackWkp_nonneg {mu : Measure E} [mu.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (k : ℕ) (B : E ≃L[ℝ] E) (b : E) {u : Wkp mu ⊤ p k} (hu : 0 ≤ u) :
    0 ≤ affinePullbackWkp mu p hp k B b u := by
  rw [Wkp.nonneg_iff_value_nonneg, value_affinePullbackWkp]
  exact affinePullbackLp_nonneg B b ((Wkp.nonneg_iff_value_nonneg k).mp hu)

/-- Operator norm bound for `affinePullbackWkp`. -/
theorem opNorm_affinePullbackWkp_le {mu : Measure E} [mu.IsAddHaarMeasure] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) (k : ℕ) (B : E ≃L[ℝ] E) (b : E) :
    ‖affinePullbackWkp mu p hp k B b‖ ≤
      Wkp.compLBound p k ‖(B : E →L[ℝ] E)‖ |(B : E →L[ℝ] E).det| :=
  Wkp.opNorm_compL_le (Wkp.isChangeOfVariables_affine k B b)

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma norm_compContinuousLinearMap_sub_self {i : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ E) ℝ) (B : E →L[ℝ] E) :
    ‖M.compContinuousLinearMap (fun _ ↦ B) - M‖ ≤
      (i : ℝ) * ‖M‖ * (max 1 ‖B‖) ^ i * ‖B - ContinuousLinearMap.id ℝ E‖ := by
  have hmax : (1 : ℝ) ≤ max 1 ‖B‖ := le_max_left 1 ‖B‖
  have hmax0 : 0 ≤ max 1 ‖B‖ := zero_le_one.trans hmax
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
  rw [sub_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  let v : ℕ → Fin i → E := fun r j ↦ if j.val < r then B (m j) else m j
  have hv0 : v 0 = m := by ext j; simp [v]
  have hvi : v i = fun j ↦ B (m j) := by ext j; simp [v, j.isLt]
  have htelesc : M (fun j ↦ B (m j)) - M m =
      ∑ r ∈ Finset.range i, (M (v (r + 1)) - M (v r)) := by
    rw [Finset.sum_range_sub (fun r ↦ M (v r)) i, hv0, hvi]
  rw [htelesc]
  refine (norm_sum_le _ _).trans ?_
  have hstep : ∀ r ∈ Finset.range i,
      ‖M (v (r + 1)) - M (v r)‖ ≤
        ‖M‖ * (max 1 ‖B‖) ^ i * ‖B - ContinuousLinearMap.id ℝ E‖ * ∏ j : Fin i, ‖m j‖ := by
    intro r hr
    have hri : r < i := Finset.mem_range.mp hr
    let idx : Fin i := ⟨r, hri⟩
    have hv_upd : v (r + 1) = Function.update (v r) idx (B (m idx)) := by
      ext j
      by_cases hji : j = idx
      · subst hji; simp [v, idx]
      · rw [Function.update_of_ne hji]
        have hne : j.val ≠ r := fun h ↦ hji (Fin.ext h)
        simp only [v, Nat.lt_succ_iff]
        by_cases hlt : j.val < r
        · simp [hlt, hlt.le]
        · have hnot : ¬ j.val ≤ r := fun h ↦ hlt (lt_of_le_of_ne h hne)
          simp [hlt, hnot]
    have hv_idx : v r idx = m idx := by simp [v, idx]
    have hv_self : v r = Function.update (v r) idx (m idx) := by
      rw [← hv_idx, Function.update_eq_self]
    have hsub_eq : M (v (r + 1)) - M (v r) =
        M (Function.update (v r) idx ((B - ContinuousLinearMap.id ℝ E) (m idx))) := by
      rw [hv_upd]
      conv_lhs => rhs; rw [hv_self]
      rw [← M.map_update_sub]
      rfl
    rw [hsub_eq]
    refine (M.le_opNorm _).trans ?_
    have hprod_le : ∏ j : Fin i,
          ‖Function.update (v r) idx ((B - ContinuousLinearMap.id ℝ E) (m idx)) j‖ ≤
        (max 1 ‖B‖) ^ i * ‖B - ContinuousLinearMap.id ℝ E‖ * ∏ j : Fin i, ‖m j‖ := by
      have hfactor : ∀ j : Fin i,
          ‖Function.update (v r) idx ((B - ContinuousLinearMap.id ℝ E) (m idx)) j‖ ≤
            (if j = idx then ‖B - ContinuousLinearMap.id ℝ E‖ else max 1 ‖B‖) * ‖m j‖ := by
        intro j
        by_cases hji : j = idx
        · subst hji; simp only [Function.update_self, ↓reduceIte]
          exact (B - ContinuousLinearMap.id ℝ E).le_opNorm (m idx)
        · rw [Function.update_of_ne hji]
          simp only [hji, ↓reduceIte]
          dsimp only [v]
          split_ifs
          · exact (B.le_opNorm (m j)).trans
              (mul_le_mul_of_nonneg_right (le_max_right 1 ‖B‖) (norm_nonneg _))
          · simpa only [one_mul] using mul_le_mul_of_nonneg_right hmax (norm_nonneg (m j))
      calc ∏ j : Fin i,
              ‖Function.update (v r) idx ((B - ContinuousLinearMap.id ℝ E) (m idx)) j‖
          ≤ ∏ j : Fin i,
              ((if j = idx then ‖B - ContinuousLinearMap.id ℝ E‖ else max 1 ‖B‖) * ‖m j‖) := by
            gcongr with j _
            exact hfactor j
        _ = (∏ j : Fin i, if j = idx then ‖B - ContinuousLinearMap.id ℝ E‖ else max 1 ‖B‖) *
              ∏ j : Fin i, ‖m j‖ := Finset.prod_mul_distrib
        _ = (‖B - ContinuousLinearMap.id ℝ E‖ * (max 1 ‖B‖) ^ (i - 1)) * ∏ j : Fin i, ‖m j‖ := by
            congr 1
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
            simp only [↓reduceIte]
            congr 1
            have hrest : ∀ j ∈ Finset.univ.erase idx,
                (if j = idx then ‖B - ContinuousLinearMap.id ℝ E‖ else max 1 ‖B‖) =
                  max 1 ‖B‖ := fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
            rw [Finset.prod_congr rfl hrest, Finset.prod_const,
              Finset.card_erase_of_mem (Finset.mem_univ idx), Finset.card_univ, Fintype.card_fin]
        _ ≤ (‖B - ContinuousLinearMap.id ℝ E‖ * (max 1 ‖B‖) ^ i) * ∏ j : Fin i, ‖m j‖ := by
            gcongr; exact Nat.sub_le i 1
        _ = (max 1 ‖B‖) ^ i * ‖B - ContinuousLinearMap.id ℝ E‖ * ∏ j : Fin i, ‖m j‖ := by ring
    calc ‖M‖ * ∏ j : Fin i,
            ‖Function.update (v r) idx ((B - ContinuousLinearMap.id ℝ E) (m idx)) j‖
        ≤ ‖M‖ * ((max 1 ‖B‖) ^ i * ‖B - ContinuousLinearMap.id ℝ E‖ * ∏ j : Fin i, ‖m j‖) :=
          mul_le_mul_of_nonneg_left hprod_le (norm_nonneg M)
      _ = ‖M‖ * (max 1 ‖B‖) ^ i * ‖B - ContinuousLinearMap.id ℝ E‖ * ∏ j : Fin i, ‖m j‖ := by ring
  calc ∑ r ∈ Finset.range i, ‖M (v (r + 1)) - M (v r)‖
      ≤ ∑ _r ∈ Finset.range i,
          (‖M‖ * (max 1 ‖B‖) ^ i * ‖B - ContinuousLinearMap.id ℝ E‖ * ∏ j : Fin i, ‖m j‖) :=
        Finset.sum_le_sum hstep
    _ = (i : ℝ) * ‖M‖ * (max 1 ‖B‖) ^ i * ‖B - ContinuousLinearMap.id ℝ E‖ *
          ∏ j : Fin i, ‖m j‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma iteratedFDeriv_comp_affine {i : ℕ} {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (B : E ≃L[ℝ] E) (b x : E) :
    iteratedFDeriv ℝ i (fun y ↦ φ (B y + b)) x =
      (iteratedFDeriv ℝ i φ (B x + b)).compContinuousLinearMap (fun _ ↦ (B : E →L[ℝ] E)) := by
  have hcont : ContDiff ℝ ∞ (fun z : E ↦ φ (z + b)) := hφ.comp (contDiff_id.add contDiff_const)
  have h1 : (fun y : E ↦ φ (B y + b)) = (fun z : E ↦ φ (z + b)) ∘ (B : E →L[ℝ] E) := rfl
  rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_right (B : E →L[ℝ] E) hcont x (by simp)]
  congr 1
  exact iteratedFDeriv_comp_add_right i b (B x)

private lemma tendsto_affinePullbackWkp_ofTestFunction {mu : Measure E} [mu.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (k : ℕ) {B : ℕ → E ≃L[ℝ] E} {b : ℕ → E}
    (hB : Tendsto (fun n ↦ (B n : E →L[ℝ] E)) atTop (𝓝 (ContinuousLinearMap.id ℝ E)))
    (hb : Tendsto b atTop (𝓝 0)) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    Tendsto (fun n ↦ affinePullbackWkp mu p hp k (B n) (b n) (Wkp.ofTestFunctionₗ k φ))
      atTop (𝓝 (Wkp.ofTestFunctionₗ k φ)) := by
  let ψ : ℕ → 𝓓((⊤ : Opens E), ℝ) := fun n ↦
    { toFun := fun x ↦ φ (B n x + b n)
      contDiff' := φ.contDiff.comp ((B n).contDiff.add contDiff_const)
      hasCompactSupport' := by
        have hsub := tsupport_comp_affine_subset (B n) (b n) (φ : E → ℝ)
        let h : E ≃ₜ E := (B n).toHomeomorph.trans (Homeomorph.addRight (b n))
        exact (h.isClosedEmbedding.isCompact_preimage φ.hasCompactSupport).of_isClosed_subset
          (isClosed_tsupport _) hsub
      tsupport_subset' := subset_univ _ }
  have hact : ∀ n, affinePullbackWkp mu p hp k (B n) (b n) (Wkp.ofTestFunctionₗ k φ) =
      Wkp.ofTestFunctionₗ k (ψ n) := fun n ↦ by
    refine (Wkp.compL_eq_iff _ _ _).mpr ?_
    rw [Wkp.value_ofTestFunctionₗ, Wkp.value_ofTestFunctionₗ]
    filter_upwards [testFunctionLp_apply_ae (mu := mu) p (ψ n),
      (Wkp.isChangeOfVariables_affine k (B n) (b n)).ae_comp
        (testFunctionLp_apply_ae (mu := mu) p φ)] with x h1 h2
    rw [h1, h2]; rfl
  simp_rw [hact]
  refine Wkp.tendsto_ofTestFunctionₗ_of_contDiffOn k (Wkp.ofTestFunctionₗ k φ)
    (φ.contDiff.of_le (by simp)).contDiffOn
    (by rw [Wkp.value_ofTestFunctionₗ]; exact testFunctionLp_apply_ae p φ) ψ fun i _ ↦ ?_
  -- Find a fixed compact ball `K` containing `tsupport φ` and eventually all `tsupport (ψ n)`.
  obtain ⟨R, hR⟩ := (isBounded_iff_forall_norm_le.mp φ.hasCompactSupport.isBounded)
  let R₀ : ℝ := max R 0
  let K : Set E := closedBall 0 (2 * (R₀ + 1))
  have hK_comp : IsCompact K := isCompact_closedBall _ _
  have hK_fin : mu K < ⊤ := hK_comp.measure_lt_top
  have hB_symm := tendsto_continuousLinearEquiv_symm_of_tendsto_id hB
  have hB_norm : ∀ᶠ n in atTop, ‖(B n : E →L[ℝ] E)‖ ≤ 2 := by
    filter_upwards [(Metric.tendsto_nhds.mp hB 1 zero_lt_one)] with n hn
    rw [dist_eq_norm] at hn
    calc ‖(B n : E →L[ℝ] E)‖
        ≤ ‖ContinuousLinearMap.id ℝ E‖ + ‖(B n : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ :=
          norm_le_insert' _ _
      _ ≤ 1 + 1 := add_le_add ContinuousLinearMap.norm_id_le hn.le
      _ = 2 := by norm_num
  have hBs_norm : ∀ᶠ n in atTop, ‖((B n).symm : E →L[ℝ] E)‖ ≤ 2 := by
    filter_upwards [(Metric.tendsto_nhds.mp hB_symm 1 zero_lt_one)] with n hn
    rw [dist_eq_norm] at hn
    calc ‖((B n).symm : E →L[ℝ] E)‖
        ≤ ‖ContinuousLinearMap.id ℝ E‖ +
            ‖((B n).symm : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ := norm_le_insert' _ _
      _ ≤ 1 + 1 := add_le_add ContinuousLinearMap.norm_id_le hn.le
      _ = 2 := by norm_num
  have hb_norm : ∀ᶠ n in atTop, ‖b n‖ ≤ 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hb 1 zero_lt_one] with n hn
    rw [dist_zero_right] at hn; exact hn.le
  have hsupp_K : ∀ᶠ n in atTop, tsupport (ψ n : E → ℝ) ⊆ K := by
    filter_upwards [hBs_norm, hb_norm] with n hBs hbn x hx
    have hx' : B n x + b n ∈ tsupport (φ : E → ℝ) := tsupport_comp_affine_subset (B n) (b n) _ hx
    have hnorm_y : ‖B n x + b n‖ ≤ R₀ := (hR _ hx').trans (le_max_left R 0)
    have hx_eq : x = (B n).symm ((B n x + b n) - b n) := by simp
    rw [mem_closedBall_zero_iff, hx_eq]
    calc ‖(B n).symm ((B n x + b n) - b n)‖
        ≤ ‖((B n).symm : E →L[ℝ] E)‖ * ‖(B n x + b n) - b n‖ :=
          ((B n).symm : E →L[ℝ] E).le_opNorm _
      _ ≤ 2 * (R₀ + 1) := mul_le_mul hBs
          ((norm_sub_le _ _).trans (add_le_add hnorm_y hbn)) (norm_nonneg _) (by norm_num)
  have hφ_supp_K : tsupport (φ : E → ℝ) ⊆ K := fun x hx ↦ by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖x‖ ≤ R₀ := (hR x hx).trans (le_max_left R 0)
    linarith [le_max_right R 0]
  -- Uniform bound on `‖iteratedFDeriv ℝ i φ‖` and uniform continuity of `iteratedFDeriv ℝ i φ`.
  let F : E → ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ E) ℝ := iteratedFDeriv ℝ i (φ : E → ℝ)
  have hF_cont : Continuous F := φ.contDiff.continuous_iteratedFDeriv (by simp)
  have hF_cpt : HasCompactSupport F := φ.hasCompactSupport.iteratedFDeriv i
  have hF_ucont : UniformContinuous F := hF_cpt.uniformContinuous_of_continuous hF_cont
  obtain ⟨M₀, hM₀⟩ := hF_cpt.isCompact.exists_bound_of_continuousOn hF_cont.continuousOn
  let M : ℝ := max M₀ 0
  have hF_bdd : ∀ y : E, ‖F y‖ ≤ M := fun y ↦ by
    by_cases hy : y ∈ tsupport F
    · exact (hM₀ y hy).trans (le_max_left M₀ 0)
    · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]; exact le_max_right M₀ 0
  -- Show `eLpNorm (iteratedFDeriv ℝ i (ψ n) - F) p (mu.restrict ⊤) → 0`.
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨η, hη_pos, hη_le⟩ : ∃ η : ℝ, 0 < η ∧
      ENNReal.ofReal η * (mu K) ^ (1 / p.toReal) ≤ ε := by
    let Ck : ℝ≥0∞ := (mu K) ^ (1 / p.toReal)
    have hCk_ne_top : Ck ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hK_fin.ne
    rcases eq_or_ne Ck 0 with hCk0 | hCk_pos
    · refine ⟨1, zero_lt_one, ?_⟩
      change ENNReal.ofReal 1 * Ck ≤ ε
      rw [hCk0, mul_zero]
      exact bot_le
    · have hdiv : 0 < ε / Ck := ENNReal.div_pos hε.ne' hCk_ne_top
      obtain ⟨η, _, hηlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hdiv
      refine ⟨η, ENNReal.ofReal_pos.mp hηlt.1, ?_⟩
      exact (ENNReal.le_div_iff_mul_le (Or.inl hCk_pos) (Or.inl hCk_ne_top)).mp hηlt.2.le
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hF_ucont (η / 2) (half_pos hη_pos)
  let Rk : ℝ := 2 * (R₀ + 1)
  have hRk_pos : 0 < Rk := by dsimp only [Rk, R₀]; linarith [le_max_right R 0]
  let cB : ℝ := (i : ℝ) * M * (2 : ℝ) ^ i + 1
  have hcB_pos : 0 < cB := by dsimp only [cB, M]; positivity
  filter_upwards [hB_norm, hsupp_K,
    Metric.tendsto_nhds.mp hB (min (η / (2 * cB)) (δ / (2 * Rk)))
      (lt_min (div_pos hη_pos (by positivity)) (div_pos hδ_pos (by positivity))),
    Metric.tendsto_nhds.mp hb (δ / 2) (half_pos hδ_pos)] with n hBn hsupp hBclose hbclose
  rw [dist_eq_norm] at hBclose
  rw [dist_zero_right] at hbclose
  have hpt : ∀ x : E,
      ‖iteratedFDeriv ℝ i (ψ n : E → ℝ) x - F x‖ ≤ K.indicator (fun _ ↦ η) x := by
    intro x
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK]
      change ‖iteratedFDeriv ℝ i (fun y ↦ φ (B n y + b n)) x - F x‖ ≤ η
      rw [iteratedFDeriv_comp_affine φ.contDiff (B n) (b n) x]
      have h1 : ‖(F (B n x + b n)).compContinuousLinearMap (fun _ ↦ (B n : E →L[ℝ] E)) -
            F (B n x + b n)‖ ≤ η / 2 := by
        have hstep := norm_compContinuousLinearMap_sub_self (F (B n x + b n)) (B n : E →L[ℝ] E)
        have hmax2 : max 1 ‖(B n : E →L[ℝ] E)‖ ≤ 2 := max_le (by norm_num) hBn
        have hbd1 : (i : ℝ) * ‖F (B n x + b n)‖ * (max 1 ‖(B n : E →L[ℝ] E)‖) ^ i ≤ cB := by
          calc (i : ℝ) * ‖F (B n x + b n)‖ * (max 1 ‖(B n : E →L[ℝ] E)‖) ^ i
              ≤ (i : ℝ) * M * (2 : ℝ) ^ i := by gcongr; exact hF_bdd _
            _ ≤ cB := by dsimp only [cB]; linarith
        calc ‖(F (B n x + b n)).compContinuousLinearMap (fun _ ↦ (B n : E →L[ℝ] E)) -
                F (B n x + b n)‖
            ≤ (i : ℝ) * ‖F (B n x + b n)‖ * (max 1 ‖(B n : E →L[ℝ] E)‖) ^ i *
                ‖(B n : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ := hstep
          _ ≤ cB * (η / (2 * cB)) := mul_le_mul hbd1 (hBclose.le.trans (min_le_left _ _))
              (norm_nonneg _) hcB_pos.le
          _ = η / 2 := by field_simp [hcB_pos.ne']
      have h2 : ‖F (B n x + b n) - F x‖ ≤ η / 2 := by
        rw [← dist_eq_norm]
        refine (hδ ?_).le
        rw [dist_eq_norm]
        have hxR : ‖x‖ ≤ Rk := mem_closedBall_zero_iff.mp hxK
        have hdiff : B n x + b n - x =
            ((B n : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E) x + b n := by
          simp [add_sub_right_comm]
        rw [hdiff]
        calc ‖((B n : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E) x + b n‖
            ≤ ‖((B n : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E) x‖ + ‖b n‖ := norm_add_le _ _
          _ ≤ ‖(B n : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ * ‖x‖ + ‖b n‖ := by
              gcongr; exact ((B n : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E).le_opNorm x
          _ < (δ / (2 * Rk)) * Rk + δ / 2 := by
              have hlt1 : ‖(B n : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ * ‖x‖ ≤
                  (δ / (2 * Rk)) * Rk :=
                mul_le_mul (hBclose.le.trans (min_le_right _ _)) hxR (norm_nonneg x) (by positivity)
              linarith
          _ = δ := by field_simp [hRk_pos.ne']; ring
      calc ‖(F (B n x + b n)).compContinuousLinearMap (fun _ ↦ (B n : E →L[ℝ] E)) - F x‖
          ≤ ‖(F (B n x + b n)).compContinuousLinearMap (fun _ ↦ (B n : E →L[ℝ] E)) -
              F (B n x + b n)‖ + ‖F (B n x + b n) - F x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ η / 2 + η / 2 := add_le_add h1 h2
        _ = η := add_halves η
    · rw [indicator_of_notMem hxK]
      have hψ0 : iteratedFDeriv ℝ i (ψ n : E → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦
          hxK (hsupp (tsupport_iteratedFDeriv_subset i h))
      have hφ0 : F x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦
          hxK (hφ_supp_K (tsupport_iteratedFDeriv_subset i h))
      rw [hψ0, hφ0, sub_self, norm_zero]
  have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ i (ψ n : E → ℝ) - F)
      (mu.restrict ((⊤ : Opens E) : Set E)) :=
    (((ψ n).contDiff.continuous_iteratedFDeriv (by simp)).sub hF_cont).aestronglyMeasurable
  calc eLpNorm (iteratedFDeriv ℝ i (ψ n : E → ℝ) - F) p (mu.restrict ((⊤ : Opens E) : Set E))
      ≤ eLpNorm (K.indicator fun _ : E ↦ η) p (mu.restrict ((⊤ : Opens E) : Set E)) :=
        eLpNorm_mono_ae_real hmeas (.of_forall hpt)
    _ = ENNReal.ofReal η * (mu K) ^ (1 / p.toReal) := by
        rw [Opens.coe_top, Measure.restrict_univ,
          eLpNorm_indicator_const hK_comp.measurableSet.nullMeasurableSet hp0 hp,
          Real.eNorm_eq_ofReal hη_pos.le, mul_comm]
    _ ≤ ε := hη_le

/-- **Strong continuity of affine pullbacks on `W^{k,p}(E, μ)`**: for `1 ≤ p < ∞` and every order
`k : ℕ`, if `B_n → id` in `E →L[ℝ] E` and `b_n → 0` in `E`, then
`affinePullbackWkp mu p hp k (B n) (b n) u → u` in `W^{k,p}(E, μ)` for every `u`. -/
theorem tendsto_affinePullbackWkp {mu : Measure E} [mu.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (k : ℕ) {B : ℕ → E ≃L[ℝ] E} {b : ℕ → E}
    (hB : Tendsto (fun n ↦ (B n : E →L[ℝ] E)) atTop (𝓝 (ContinuousLinearMap.id ℝ E)))
    (hb : Tendsto b atTop (𝓝 0)) (u : Wkp mu ⊤ p k) :
    Tendsto (fun n ↦ affinePullbackWkp mu p hp k (B n) (b n) u) atTop (𝓝 u) := by
  -- Step 1: Uniform operator norm bound on `affinePullbackWkp` for large `n`.
  have hdet : Tendsto (fun n ↦ |(B n : E →L[ℝ] E).det|) atTop (𝓝 1) := by
    have h1 := (ContinuousLinearMap.continuous_det.abs.tendsto
      (ContinuousLinearMap.id ℝ E)).comp hB
    have hdet_id : |(ContinuousLinearMap.id ℝ E).det| = 1 := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id, abs_one]
    simpa [hdet_id, Function.comp_def] using h1
  have hB_norm : ∀ᶠ n in atTop, ‖(B n : E →L[ℝ] E)‖ ≤ 2 := by
    filter_upwards [Metric.tendsto_nhds.mp hB 1 zero_lt_one] with n hn
    rw [dist_eq_norm] at hn
    calc ‖(B n : E →L[ℝ] E)‖
        ≤ ‖ContinuousLinearMap.id ℝ E‖ + ‖(B n : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ :=
          norm_le_insert' _ _
      _ ≤ 1 + 1 := add_le_add ContinuousLinearMap.norm_id_le hn.le
      _ = 2 := by norm_num
  have hdet_ge : ∀ᶠ n in atTop, (1 / 2 : ℝ) ≤ |(B n : E →L[ℝ] E).det| := by
    filter_upwards [Metric.tendsto_nhds.mp hdet (1 / 2) (by norm_num)] with n hn
    rw [Real.dist_eq, abs_lt] at hn; linarith
  let M : ℝ := Wkp.compLBound p k 2 (1 / 2)
  have hM_nonneg : 0 ≤ M := Wkp.compLBound_nonneg p k 2 (by norm_num)
  have h_unif : ∀ᶠ n in atTop, ‖affinePullbackWkp mu p hp k (B n) (b n)‖ ≤ M := by
    filter_upwards [hB_norm, hdet_ge] with n hBn hdn
    have hcov2 : Wkp.IsChangeOfVariables k (⊤ : Opens E) (⊤ : Opens E)
        (fun x ↦ B n x + b n) 2 (1 / 2) :=
      { Wkp.isChangeOfVariables_affine k (B n) (b n) with
        norm_iteratedFDeriv_le := fun i hi hu x hx ↦
          ((Wkp.isChangeOfVariables_affine k (B n) (b n)).norm_iteratedFDeriv_le i hi hu x hx).trans
            hBn
        pos := by norm_num
        le_abs_det := fun x hx ↦
          hdn.trans ((Wkp.isChangeOfVariables_affine k (B n) (b n)).le_abs_det x hx) }
    have heq : affinePullbackWkp mu p hp k (B n) (b n) = Wkp.compL hcov2 :=
      ContinuousLinearMap.ext fun v ↦
        ((Wkp.compL_eq_iff hcov2 v _).mpr (value_affinePullbackWkp_ae hp k (B n) (b n) v)).symm
    rw [heq]
    exact Wkp.opNorm_compL_le hcov2
  -- Step 2: 3-ε approximation from the dense subspace of test functions.
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_, ⟨φ, rfl⟩, hφ⟩ := Metric.mem_closure_iff.mp
    (Wkp.denseRange_ofTestFunctionₗ_top (mu := mu) hp k u)
    (ε / (2 * (M + 1))) (div_pos hε (by linarith))
  have hφ_lim := Metric.tendsto_nhds.mp
    (tendsto_affinePullbackWkp_ofTestFunction (mu := mu) hp k hB hb φ) (ε / 2) (half_pos hε)
  filter_upwards [h_unif, hφ_lim] with n hMn hφn
  rw [dist_eq_norm] at hφ hφn ⊢
  have hdecomp : affinePullbackWkp mu p hp k (B n) (b n) u - u =
      affinePullbackWkp mu p hp k (B n) (b n) (u - Wkp.ofTestFunctionₗ k φ) +
        (affinePullbackWkp mu p hp k (B n) (b n) (Wkp.ofTestFunctionₗ k φ) -
          Wkp.ofTestFunctionₗ k φ) +
        (Wkp.ofTestFunctionₗ k φ - u) := by
    rw [map_sub]; abel
  rw [hdecomp]
  have h1 : ‖affinePullbackWkp mu p hp k (B n) (b n) (u - Wkp.ofTestFunctionₗ k φ)‖ ≤
      M * ‖u - Wkp.ofTestFunctionₗ k φ‖ :=
    ((affinePullbackWkp mu p hp k (B n) (b n)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hMn (norm_nonneg _))
  have h2 : ‖Wkp.ofTestFunctionₗ (mu := mu) (p := p) k φ - u‖ =
      ‖u - Wkp.ofTestFunctionₗ k φ‖ := norm_sub_rev _ _
  have h3 : (M + 1) * ‖u - Wkp.ofTestFunctionₗ (mu := mu) (p := p) k φ‖ < ε / 2 := by
    calc (M + 1) * ‖u - Wkp.ofTestFunctionₗ (mu := mu) (p := p) k φ‖
        < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left hφ (by linarith)
      _ = ε / 2 := by field_simp [show M + 1 ≠ 0 by linarith]
  have htri : ‖affinePullbackWkp mu p hp k (B n) (b n) (u - Wkp.ofTestFunctionₗ k φ) +
      (affinePullbackWkp mu p hp k (B n) (b n) (Wkp.ofTestFunctionₗ k φ) -
        Wkp.ofTestFunctionₗ k φ) + (Wkp.ofTestFunctionₗ k φ - u)‖ ≤
      ‖affinePullbackWkp mu p hp k (B n) (b n) (u - Wkp.ofTestFunctionₗ k φ)‖ +
      ‖affinePullbackWkp mu p hp k (B n) (b n) (Wkp.ofTestFunctionₗ k φ) -
        Wkp.ofTestFunctionₗ k φ‖ + ‖Wkp.ofTestFunctionₗ k φ - u‖ :=
    (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
  linarith

/-- **Strong continuity of affine pullbacks on `L^p(E, μ)`**: for `1 ≤ p < ∞`, if `B_n → id` in
`E →L[ℝ] E` and `b_n → 0` in `E`, then `affinePullbackLp mu p (B n) (b n) f → f` in `L^p(E, μ)`. -/
theorem tendsto_affinePullbackLp {mu : Measure E} [mu.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {B : ℕ → E ≃L[ℝ] E} {b : ℕ → E}
    (hB : Tendsto (fun n ↦ (B n : E →L[ℝ] E)) atTop (𝓝 (ContinuousLinearMap.id ℝ E)))
    (hb : Tendsto b atTop (𝓝 0)) (f : Lp ℝ p (mu.restrict ((⊤ : Opens E) : Set E))) :
    Tendsto (fun n ↦ affinePullbackLp mu p (B n) (b n) f) atTop (𝓝 f) := by
  have h0 := tendsto_affinePullbackWkp (mu := mu) (p := p) hp 0 hB hb f
  refine h0.congr fun n ↦ ?_
  have hv := value_affinePullbackWkp (mu := mu) (p := p) hp 0 (B n) (b n) f
  simpa only [Wkp.value_zero] using hv

end AffinePullbacks

end TauCeti

end
