module

public import PaperLib.Geometry.SubRiemannian.CarnotNilpotency
public import PaperLib.MeasureTheory.Covering.DoublingMetricMeasure

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Group.Measure

/-!
# Carnot Haar Ball Scaling, Doubling Measure, and Pansu Blow-Up Calculus

This module establishes Haar measure scaling on metric balls, the global
`IsDoublingMetricMeasure` instance on arbitrary stratified Carnot groups (`CarnotGroup`),
unit-ball Carnot homomorphism extension, and the quantitative calculus of Pansu
difference-quotient blow-ups (`CarnotGroup.pansuBlowup`), under standard Lean axioms.

## Main declarations

- `CarnotGroup.haarMeasure_closedBall`, `CarnotGroup.haarMeasure_ball`
- `CarnotGroup.isDoublingMetricMeasureWith_haarMeasure`,
  `CarnotGroup.isDoublingMetricMeasure_haarMeasure`
- `CarnotGroup.exists_carnotHom_of_unitBall_laws`
- `CarnotGroup.pansuBlowup`, `CarnotGroup.pansuBlowup_def`, `CarnotGroup.pansuBlowup_one`,
  `CarnotGroup.lipschitzWith_pansuBlowup`, `CarnotGroup.homNorm_pansuBlowup_le`,
  `CarnotGroup.pansuBlowup_dilation`, `CarnotGroup.pansuBlowup_mul`,
  `CarnotGroup.continuous_pansuBlowup_left`, `CarnotGroup.continuousOn_dilation_prod`,
  `CarnotGroup.continuousOn_pansuBlowup_scale`,
  `CarnotGroup.hasPansuDerivWithinAt_of_blowup_unif`

## References

* Gareth Speight, Scott Zimmerman, *Directional Pliability, Whitney Extension, and Lusin
  Approximation for Curves in Carnot Groups*, arXiv:2505.14678 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace CarnotGroup

section HaarDoubling

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- Scaling of Haar measure of closed metric balls:
`haarMeasure G (closedBall x r) = (r ^ homDim G) * haarMeasure G (closedBall 1 1)`. -/
theorem haarMeasure_closedBall (x : G) {r : ℝ} (hr : 0 < r) :
    HomogeneousGroup.haarMeasure G (closedBall x r) =
      ENNReal.ofReal (r ^ HomogeneousGroup.homDim G) *
        HomogeneousGroup.haarMeasure G (closedBall (1 : G) 1) := by
  have himg : closedBall x r = (fun y : G ↦ x * y) ''
      (HomogeneousGroup.dilation r '' closedBall (1 : G) 1) := by
    ext y
    constructor
    · intro hy
      refine ⟨HomogeneousGroup.dilation r (HomogeneousGroup.dilation r⁻¹ (x⁻¹ * y)),
        ⟨HomogeneousGroup.dilation r⁻¹ (x⁻¹ * y), ?_, rfl⟩, ?_⟩
      · rw [mem_closedBall, dist_one_right, homNorm_dilation (inv_pos.mpr hr).le,
          ← dist_eq_homNorm, dist_comm]
        rw [mem_closedBall] at hy
        rw [inv_mul_le_iff₀ hr, mul_one]; exact hy
      · dsimp; rw [HomogeneousGroup.dilation_dilation_inv hr, mul_inv_cancel_left]
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [mem_closedBall] at hz ⊢
      dsimp only
      rw [show dist (x * HomogeneousGroup.dilation r z) x =
          dist (x * HomogeneousGroup.dilation r z) (x * 1) by rw [mul_one],
        ← dist_mul_left x⁻¹ (x * HomogeneousGroup.dilation r z) (x * 1),
        inv_mul_cancel_left, inv_mul_cancel_left, dist_one_right, homNorm_dilation hr.le]
      rw [dist_one_right] at hz
      simpa using mul_le_mul_of_nonneg_left hz hr.le
  have himg_pre : (fun y : G ↦ x * y) '' (HomogeneousGroup.dilation r '' closedBall (1 : G) 1) =
      (fun y : G ↦ x⁻¹ * y) ⁻¹' (HomogeneousGroup.dilation r '' closedBall (1 : G) 1) := by
    ext y
    exact ⟨by rintro ⟨z, hz, rfl⟩; simpa using hz, fun hy ↦ ⟨x⁻¹ * y, hy, mul_inv_cancel_left x y⟩⟩
  rw [himg, himg_pre, MeasureTheory.measure_preimage_mul,
    HomogeneousGroup.haarMeasure_image_dilation hr]

/-- Scaling of Haar measure of open metric balls. -/
theorem haarMeasure_ball (x : G) {r : ℝ} (hr : 0 < r) :
    HomogeneousGroup.haarMeasure G (ball x r) =
      ENNReal.ofReal (r ^ HomogeneousGroup.homDim G) *
        HomogeneousGroup.haarMeasure G (ball (1 : G) 1) := by
  have himg : ball x r = (fun y : G ↦ x * y) ''
      (HomogeneousGroup.dilation r '' ball (1 : G) 1) := by
    ext y
    constructor
    · intro hy
      refine ⟨HomogeneousGroup.dilation r (HomogeneousGroup.dilation r⁻¹ (x⁻¹ * y)),
        ⟨HomogeneousGroup.dilation r⁻¹ (x⁻¹ * y), ?_, rfl⟩, ?_⟩
      · rw [mem_ball, dist_one_right, homNorm_dilation (inv_pos.mpr hr).le,
          ← dist_eq_homNorm, dist_comm]
        rw [mem_ball] at hy
        rw [inv_mul_lt_iff₀ hr, mul_one]; exact hy
      · dsimp; rw [HomogeneousGroup.dilation_dilation_inv hr, mul_inv_cancel_left]
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [mem_ball] at hz ⊢
      dsimp only
      rw [show dist (x * HomogeneousGroup.dilation r z) x =
          dist (x * HomogeneousGroup.dilation r z) (x * 1) by rw [mul_one],
        ← dist_mul_left x⁻¹ (x * HomogeneousGroup.dilation r z) (x * 1),
        inv_mul_cancel_left, inv_mul_cancel_left, dist_one_right, homNorm_dilation hr.le]
      rw [dist_one_right] at hz
      simpa using mul_lt_mul_of_pos_left hz hr
  have himg_pre : (fun y : G ↦ x * y) '' (HomogeneousGroup.dilation r '' ball (1 : G) 1) =
      (fun y : G ↦ x⁻¹ * y) ⁻¹' (HomogeneousGroup.dilation r '' ball (1 : G) 1) := by
    ext y
    exact ⟨by rintro ⟨z, hz, rfl⟩; simpa using hz, fun hy ↦ ⟨x⁻¹ * y, hy, mul_inv_cancel_left x y⟩⟩
  rw [himg, himg_pre, MeasureTheory.measure_preimage_mul,
    HomogeneousGroup.haarMeasure_image_dilation hr]

/-- Global doubling metric measure instance with constant `2 ^ homDim G`. -/
theorem isDoublingMetricMeasureWith_haarMeasure :
    MeasureTheory.IsDoublingMetricMeasureWith (2 ^ HomogeneousGroup.homDim G)
      (HomogeneousGroup.haarMeasure G) := by
  have hQ_nn : 0 ≤ HomogeneousGroup.homDim G := HomogeneousGroup.homDim_nonneg (G := G)
  have hγ_ge1 : 1 ≤ (2 : ℝ) ^ HomogeneousGroup.homDim G :=
    Real.one_le_rpow one_le_two hQ_nn
  have h1_pos : 0 < HomogeneousGroup.haarMeasure G (closedBall (1 : G) 1) := by
    have hball_pos : 0 < HomogeneousGroup.haarMeasure G (ball (1 : G) 1) :=
      isOpen_ball.measure_pos _ ⟨1, mem_ball_self zero_lt_one⟩
    exact hball_pos.trans_le (measure_mono ball_subset_closedBall)
  have h1_lt : HomogeneousGroup.haarMeasure G (closedBall (1 : G) 1) < ⊤ :=
    (isCompact_closedBall (1 : G) 1).measure_lt_top
  refine ⟨hγ_ge1, fun x {r} hr ↦ ?_⟩
  rw [haarMeasure_closedBall x (mul_pos zero_lt_two hr), haarMeasure_closedBall x hr]
  refine ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (mul_pos zero_lt_two hr)
      _)).ne' h1_pos.ne', ?_, ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1_lt⟩
  rw [Real.mul_rpow zero_le_two hr.le, ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
    mul_assoc]

/-- Global doubling metric measure instance on any Carnot group. -/
instance isDoublingMetricMeasure_haarMeasure :
    MeasureTheory.IsDoublingMetricMeasure (HomogeneousGroup.haarMeasure G) :=
  (isDoublingMetricMeasureWith_haarMeasure (G := G)).isDoublingMetricMeasure

end HaarDoubling

section PansuProof

variable {G₁ G₂ : Type*}
  [Group G₁] [MetricSpace G₁] [IsTopologicalGroup G₁]
  [MeasurableSpace G₁] [BorelSpace G₁] [CarnotGroup G₁]
  [Group G₂] [MetricSpace G₂] [IsTopologicalGroup G₂]
  [MeasurableSpace G₂] [BorelSpace G₂] [CarnotGroup G₂]

/-- Homogeneous extension of a continuous map on `closedBall (1 : G₁) 1` satisfying the Carnot
homomorphism identities on the closed unit ball to a global `CarnotHom G₁ G₂`. -/
theorem exists_carnotHom_of_unitBall_laws {L₀ : G₁ → G₂}
    (hcont : ContinuousOn L₀ (closedBall (1 : G₁) 1)) (hone : L₀ 1 = 1)
    (hdil : ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 → ∀ u ∈ closedBall (1 : G₁) 1,
      L₀ (HomogeneousGroup.dilation θ u) = HomogeneousGroup.dilation θ (L₀ u))
    (hmul : ∀ u ∈ closedBall (1 : G₁) 1, ∀ v ∈ closedBall (1 : G₁) 1,
      u * v ∈ closedBall (1 : G₁) 1 → L₀ (u * v) = L₀ u * L₀ v) :
    ∃ L : CarnotHom G₁ G₂, ∀ u ∈ closedBall (1 : G₁) 1, L u = L₀ u := by
  have hscaled_mem : ∀ (x : G₁) {R : ℝ}, 0 < R → homNorm x ≤ R →
      HomogeneousGroup.dilation R⁻¹ x ∈ closedBall (1 : G₁) 1 := fun x {R} hR hxR ↦ by
    rw [mem_closedBall, dist_one_right, homNorm_dilation (inv_pos.mpr hR).le,
      inv_mul_le_iff₀ hR, mul_one]
    exact hxR
  let F_scale : G₁ → ℝ → G₂ := fun x R ↦
    HomogeneousGroup.dilation R (L₀ (HomogeneousGroup.dilation R⁻¹ x))
  have hle_case : ∀ (x : G₁) {R₁ R₂ : ℝ}, 0 < R₁ → homNorm x ≤ R₁ → R₁ ≤ R₂ →
      F_scale x R₁ = F_scale x R₂ := fun x {R₁ R₂} hR₁ hx₁ hle ↦ by
    have hR₂ : 0 < R₂ := hR₁.trans_le hle
    let θ : ℝ := R₁ / R₂
    have hθ_pos : 0 < θ := div_pos hR₁ hR₂
    have hθ_le : θ ≤ 1 := (div_le_one hR₂).mpr hle
    have hd_eq : HomogeneousGroup.dilation R₂⁻¹ x =
        HomogeneousGroup.dilation θ (HomogeneousGroup.dilation R₁⁻¹ x) := by
      rw [HomogeneousGroup.dilation_dilation hθ_pos (inv_pos.mpr hR₁)]
      dsimp [θ]; rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hR₁.ne', one_mul]
    dsimp [F_scale]
    rw [hd_eq, hdil hθ_pos hθ_le _ (hscaled_mem x hR₁ hx₁),
      HomogeneousGroup.dilation_dilation hR₂ hθ_pos]
    dsimp [θ]; rw [mul_div_cancel₀ _ hR₂.ne']
  let R_of : G₁ → ℝ := fun x ↦ max 1 (homNorm x + 1)
  have hR_pos : ∀ x : G₁, 0 < R_of x := fun x ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_ge : ∀ x : G₁, homNorm x ≤ R_of x := fun x ↦
    (le_add_of_nonneg_right zero_le_one).trans (le_max_right 1 _)
  let F : G₁ → G₂ := fun x ↦ F_scale x (R_of x)
  have hF_eq : ∀ (x : G₁) {R : ℝ}, 0 < R → homNorm x ≤ R → F x = F_scale x R :=
    fun x {R} hR hxR ↦ by
      rcases le_total (R_of x) R with hle | hge
      · exact hle_case x (hR_pos x) (hR_ge x) hle
      · exact (hle_case x hR hxR hge).symm
  have hF_on_B : ∀ u ∈ closedBall (1 : G₁) 1, F u = L₀ u := fun u hu ↦ by
    rw [hF_eq u zero_lt_one (by rwa [mem_closedBall, dist_one_right] at hu)]
    simp [F_scale]
  have hF_mul : ∀ x y : G₁, F (x * y) = F x * F y := fun x y ↦ by
    let R : ℝ := homNorm x + homNorm y + 1
    have hR : 0 < R := by linarith [homNorm_nonneg x, homNorm_nonneg y]
    have hxR : homNorm x ≤ R := by linarith [homNorm_nonneg y]
    have hyR : homNorm y ≤ R := by linarith [homNorm_nonneg x]
    have hxyR : homNorm (x * y) ≤ R := (homNorm_mul_le x y).trans (by linarith)
    rw [hF_eq (x * y) hR hxyR, hF_eq x hR hxR, hF_eq y hR hyR]
    dsimp [F_scale]
    rw [HomogeneousGroup.dilation_mul (inv_pos.mpr hR),
      hmul _ (hscaled_mem x hR hxR) _ (hscaled_mem y hR hyR)
        (HomogeneousGroup.dilation_mul (inv_pos.mpr hR) x y ▸ hscaled_mem (x * y) hR hxyR),
      HomogeneousGroup.dilation_mul hR]
  have hF_dil : ∀ {r : ℝ}, 0 < r → ∀ x : G₁,
      F (HomogeneousGroup.dilation r x) = HomogeneousGroup.dilation r (F x) := fun {r} hr x ↦ by
    let R : ℝ := homNorm x + 1
    have hR : 0 < R := by linarith [homNorm_nonneg x]
    have hxR : homNorm x ≤ R := by linarith
    have hrxR : homNorm (HomogeneousGroup.dilation r x) ≤ r * R := by
      rw [homNorm_dilation hr.le]; exact mul_le_mul_of_nonneg_left hxR hr.le
    rw [hF_eq (HomogeneousGroup.dilation r x) (mul_pos hr hR) hrxR, hF_eq x hR hxR]
    dsimp [F_scale]
    have hd_eq : HomogeneousGroup.dilation (r * R)⁻¹ (HomogeneousGroup.dilation r x) =
        HomogeneousGroup.dilation R⁻¹ x := by
      rw [HomogeneousGroup.dilation_dilation (inv_pos.mpr (mul_pos hr hR)) hr,
        mul_inv, mul_right_comm, inv_mul_cancel₀ hr.ne', one_mul]
    rw [hd_eq, HomogeneousGroup.dilation_dilation hr hR]
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]; intro x₀
    let R : ℝ := homNorm x₀ + 2
    have hR : 0 < R := by linarith [homNorm_nonneg x₀]
    have hon : ContinuousOn (fun z ↦ F_scale z R) (ball (1 : G₁) R) :=
      (HomogeneousGroup.continuous_dilation R).continuousOn.comp
        (hcont.comp (HomogeneousGroup.continuous_dilation R⁻¹).continuousOn fun z hz ↦
          hscaled_mem z hR (by rw [mem_ball, dist_one_right] at hz; exact hz.le))
        (mapsTo_univ _ _)
    have heq : EqOn F (fun z ↦ F_scale z R) (ball (1 : G₁) R) := fun z hz ↦
      hF_eq z hR (by rw [mem_ball, dist_one_right] at hz; exact hz.le)
    exact (hon.congr heq).continuousAt
      (isOpen_ball.mem_nhds (by rw [mem_ball, dist_one_right]; linarith))
  exact ⟨⟨⟨⟨F, (hF_on_B 1 (mem_closedBall_self zero_le_one)).trans hone⟩, hF_mul⟩,
    hF_dil, hF_cont⟩, hF_on_B⟩

/-- Pansu difference-quotient blow-up `δ_{r⁻¹}((f x)⁻¹ * f (x * δ_r u))`. -/
noncomputable def pansuBlowup (f : G₁ → G₂) (x : G₁) (r : ℝ) (u : G₁) : G₂ :=
  HomogeneousGroup.dilation r⁻¹ ((f x)⁻¹ * f (x * HomogeneousGroup.dilation r u))

/-- Definitional unfolding of `CarnotGroup.pansuBlowup`. -/
theorem pansuBlowup_def (f : G₁ → G₂) (x : G₁) (r : ℝ) (u : G₁) :
    pansuBlowup f x r u =
      HomogeneousGroup.dilation r⁻¹ ((f x)⁻¹ * f (x * HomogeneousGroup.dilation r u)) := rfl

/-- The Pansu blow-up fixes the identity element `1`. -/
@[simp]
theorem pansuBlowup_one (f : G₁ → G₂) (x : G₁) (r : ℝ) :
    pansuBlowup f x r 1 = 1 := by
  simp [pansuBlowup]

/-- The Pansu blow-up of a `K`-Lipschitz map is `K`-Lipschitz at every positive scale. -/
theorem lipschitzWith_pansuBlowup {K : ℝ≥0} {f : G₁ → G₂} (hf : LipschitzWith K f)
    (x : G₁) {r : ℝ} (hr : 0 < r) : LipschitzWith K (pansuBlowup f x r) :=
  LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ by
    dsimp [pansuBlowup]
    rw [dist_dilation (inv_pos.mpr hr).le, dist_mul_left, inv_mul_le_iff₀ hr]
    calc dist (f (x * HomogeneousGroup.dilation r u₁)) (f (x * HomogeneousGroup.dilation r u₂))
      _ ≤ (K : ℝ) * dist (x * HomogeneousGroup.dilation r u₁)
            (x * HomogeneousGroup.dilation r u₂) := hf.dist_le_mul _ _
      _ = r * ((K : ℝ) * dist u₁ u₂) := by
          rw [dist_mul_left, dist_dilation hr.le]; ring

/-- Homogeneous norm bound for the Pansu blow-up of a `K`-Lipschitz map. -/
theorem homNorm_pansuBlowup_le {K : ℝ≥0} {f : G₁ → G₂} (hf : LipschitzWith K f)
    (x : G₁) {r : ℝ} (hr : 0 < r) (u : G₁) :
    homNorm (pansuBlowup f x r u) ≤ (K : ℝ) * homNorm u := by
  have hd := (lipschitzWith_pansuBlowup hf x hr).dist_le_mul u 1
  simpa [dist_one_right] using hd

/-- Scale-dilation equivariance of `pansuBlowup`. -/
theorem pansuBlowup_dilation (f : G₁ → G₂) (x : G₁) {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ)
    (u : G₁) :
    pansuBlowup f x r (HomogeneousGroup.dilation θ u) =
      HomogeneousGroup.dilation θ (pansuBlowup f x (θ * r) u) := by
  dsimp [pansuBlowup]
  rw [HomogeneousGroup.dilation_dilation hr hθ, mul_comm r θ,
    HomogeneousGroup.dilation_dilation hθ (inv_pos.mpr (mul_pos hθ hr)),
    mul_inv, mul_inv_cancel_left₀ hθ.ne']

/-- Cocycle multiplication identity for `pansuBlowup`. -/
theorem pansuBlowup_mul (f : G₁ → G₂) (x : G₁) {r : ℝ} (hr : 0 < r) (u v : G₁) :
    pansuBlowup f x r (u * v) =
      pansuBlowup f x r u * pansuBlowup f (x * HomogeneousGroup.dilation r u) r v := by
  dsimp [pansuBlowup]
  rw [HomogeneousGroup.dilation_mul hr, ← mul_assoc x,
    ← HomogeneousGroup.dilation_mul (inv_pos.mpr hr),
    mul_assoc ((f x)⁻¹) (f (x * HomogeneousGroup.dilation r u)),
    mul_inv_cancel_left]

/-- Base-point continuity of `pansuBlowup` for a continuous map `f`. -/
theorem continuous_pansuBlowup_left {f : G₁ → G₂} (hf : Continuous f) (r : ℝ) (u : G₁) :
    Continuous (fun x ↦ pansuBlowup f x r u) :=
  (HomogeneousGroup.continuous_dilation r⁻¹).comp
    ((continuous_inv.comp hf).mul (hf.comp (continuous_mul_const _)))

/-- Joint continuity of `(r, x) ↦ dilation r x` on `(0, ∞) × G`. -/
theorem continuousOn_dilation_prod {G : Type*} [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CarnotGroup G] :
    ContinuousOn (fun p : ℝ × G ↦ HomogeneousGroup.dilation p.1 p.2) (Ioi 0 ×ˢ univ) := by
  have hpoly : Continuous (fun p : ℝ × G ↦
      HomogeneousGroup.coords.symm (polyDil p.1 (HomogeneousGroup.coords p.2))) :=
    HomogeneousGroup.coords.symm.continuous.comp
      (continuous_pi fun j ↦ ((continuous_pow (natWeight (G := G) j)).comp continuous_fst).mul
        ((continuous_apply j).comp (HomogeneousGroup.coords.continuous.comp continuous_snd)))
  refine hpoly.continuousOn.congr fun p hp ↦ ?_
  have hr : 0 < p.1 := hp.1
  dsimp only
  rw [polyDil_eq_dilationCLM hr, HomogeneousGroup.dilationCLM_coords, Homeomorph.symm_apply_apply]

/-- Scale continuity of `r ↦ pansuBlowup f x r u` on `(0, ∞)`. -/
theorem continuousOn_pansuBlowup_scale {f : G₁ → G₂} (hf : Continuous f) (x u : G₁) :
    ContinuousOn (fun r ↦ pansuBlowup f x r u) (Ioi 0) := by
  have h_in : ContinuousOn (fun r : ℝ ↦ (f x)⁻¹ * f (x * HomogeneousGroup.dilation r u)) (Ioi 0) :=
    continuousOn_const.mul (hf.continuousOn.comp
      (continuousOn_const.mul ((continuousOn_dilation_prod (G := G₁)).comp
        (continuousOn_id.prodMk continuousOn_const) fun r hr ↦ ⟨hr, trivial⟩))
      (mapsTo_univ _ _))
  exact (continuousOn_dilation_prod (G := G₂)).comp
    ((continuousOn_id.inv₀ fun r hr ↦ ne_of_gt hr).prodMk h_in)
    fun r (hr : 0 < r) ↦ ⟨inv_pos.mpr hr, trivial⟩

/-- Uniform convergence of `pansuBlowup` on the closed unit ball implies `HasPansuDerivWithinAt`. -/
theorem hasPansuDerivWithinAt_of_blowup_unif {f : G₁ → G₂} {L : CarnotHom G₁ G₂} {x : G₁}
    (hunif : ∀ ε > 0, ∃ r₀ > 0, ∀ {r : ℝ}, 0 < r → r < r₀ →
      ∀ u ∈ closedBall (1 : G₁) 1, dist (pansuBlowup f x r u) (L u) < ε) :
    HasPansuDerivWithinAt f L Set.univ x := by
  rw [hasPansuDerivWithinAt_def, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r₀, hr₀, hbd⟩ := hunif ε hε
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds x hr₀)] with
    y ⟨_, hy_ne⟩ hy_ball
  let r : ℝ := dist y x
  have hr_pos : 0 < r := dist_pos.mpr hy_ne
  have hr_lt : r < r₀ := mem_ball.mp hy_ball
  let u : G₁ := HomogeneousGroup.dilation r⁻¹ (x⁻¹ * y)
  have hu_mem : u ∈ closedBall (1 : G₁) 1 := by
    rw [mem_closedBall, dist_one_right, homNorm_dilation (inv_pos.mpr hr_pos).le,
      ← dist_eq_homNorm, dist_comm, inv_mul_cancel₀ hr_pos.ne']
  have hy_eq : x * HomogeneousGroup.dilation r u = y := by
    dsimp [u]; rw [HomogeneousGroup.dilation_dilation_inv hr_pos, mul_inv_cancel_left]
  have hxy_eq : x⁻¹ * y = HomogeneousGroup.dilation r u := by
    dsimp [u]; exact (HomogeneousGroup.dilation_dilation_inv hr_pos (x⁻¹ * y)).symm
  have hquot : dist (f y) (f x * L (x⁻¹ * y)) / dist y x = dist (pansuBlowup f x r u) (L u) := by
    change dist (f y) (f x * L (x⁻¹ * y)) / r = _
    dsimp [pansuBlowup]
    rw [hy_eq, hxy_eq, L.map_dilation hr_pos.le]
    conv_rhs => rw [← HomogeneousGroup.dilation_inv_dilation hr_pos (L u)]
    rw [dist_dilation (inv_pos.mpr hr_pos).le,
      ← dist_mul_left (f x)⁻¹ (f y) (f x * HomogeneousGroup.dilation r (L u)),
      inv_mul_cancel_left, div_eq_inv_mul]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg dist_nonneg dist_nonneg), hquot]
  exact hbd hr_pos hr_lt u hu_mem


end PansuProof

end CarnotGroup
