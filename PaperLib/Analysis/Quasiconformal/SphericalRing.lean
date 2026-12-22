module

public import PaperLib.Analysis.Quasiconformal.Modulus
public import TauCeti.Geometry.Euclidean.Volume.Polar

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Exact Moduli of Planar Rectangles, Concentric Spherical Rings, and Punctures

This module establishes the Euclidean modulus evaluations anchoring geometric quasiconformal
mapping theory (J. Väisälä, *Lectures on $n$-Dimensional Quasiconformal Mappings*, §7):
axis-aligned planar rectangles and Rengel's formula $M_p(\Gamma_{\mathrm{rect}}(a, b)) =
b / a^{p - 1}$; metric open spherical rings $R(r_1, r_2, x_0)$, unit-sphere surface area
$\omega_{n - 1} = 2\pi^{n / 2} / \Gamma(n / 2)$, spherical surface integrals bridged to `TauCeti`
normalized Hausdorff measure $\mathcal{H}^{n - 1}$, Kuratowski entrance minorization, and Tonelli's
polar coarea formula; and exact conformal moduli $\omega_{n - 1} / (\log(r_2 / r_1))^{n - 1}$ of
concentric spherical rings and ball condensers ($n \ge 2$) together with vanishing modulus for
isolated punctures.

## Main declarations

- `Metric.planarRect`, `Metric.planarRectCurves`, `Metric.planarHorizSeg`, `Metric.planarJumpCurve`,
  `MeasureTheory.conformalPModulusExt_planarRectCurves`,
  `MeasureTheory.conformalPModulus_planarRectCurves`,
  `MeasureTheory.conformalModulus_planarRectCurves`: planar rectangles and Rengel's formula.
- `Metric.sphericalRing`, `MeasureTheory.unitSphereArea`, `MeasureTheory.sphericalSurfaceLIntegral`,
  `Metric.curveFamilyMinorized_sphericalRing_entrance`,
  `MeasureTheory.setLIntegral_sphericalRing_eq_lintegral_sphericalSurfaceLIntegral`,
  `MeasureTheory.sphericalSurfaceLIntegral_eq_setLIntegral_euclideanHausdorffMeasure`: spherical
  rings, surface integrals, entrance minorization, and polar coarea.
- `MeasureTheory.conformalModulusExt_sphericalRing`, `MeasureTheory.conformalModulus_sphericalRing`,
  `MeasureTheory.conformalModulusExt_ballCondenser`, `MeasureTheory.conformalModulus_ballCondenser`,
  `MeasureTheory.conformalModulusExt_puncturedBall`, `MeasureTheory.conformalModulus_puncturedBall`:
  conformal moduli of spherical rings, ball condensers, and isolated punctures.
-/

@[expose] public section

open Set Filter Module
open PaperLib.MeasureTheory
open scoped ENNReal Topology

namespace Metric

/-- The closed axis-aligned planar rectangle $[0, a] \times [0, b]$ in $\mathbb{R}^2$. -/
def planarRect (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Icc 0 a ∧ x 1 ∈ Icc 0 b}

/-- Definitional equation for `Metric.planarRect`. -/
lemma planarRect_def (a b : ℝ) : planarRect a b = {x | x 0 ∈ Icc 0 a ∧ x 1 ∈ Icc 0 b} := rfl

/-- Membership characterization for `Metric.planarRect`. -/
@[simp, grind =] lemma mem_planarRect_iff {a b : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarRect a b ↔ x 0 ∈ Icc 0 a ∧ x 1 ∈ Icc 0 b := Iff.rfl

/-- The vertical left edge $\{0\} \times [0, b]$ of `Metric.planarRect a b`. -/
def planarRectLeftEdge (b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0 ∧ x 1 ∈ Icc 0 b}

/-- Definitional equation for `Metric.planarRectLeftEdge`. -/
lemma planarRectLeftEdge_def (b : ℝ) : planarRectLeftEdge b = {x | x 0 = 0 ∧ x 1 ∈ Icc 0 b} := rfl

/-- Membership characterization for `Metric.planarRectLeftEdge`. -/
@[simp, grind =] lemma mem_planarRectLeftEdge_iff {b : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarRectLeftEdge b ↔ x 0 = 0 ∧ x 1 ∈ Icc 0 b := Iff.rfl

/-- The vertical right edge $\{a\} \times [0, b]$ of `Metric.planarRect a b`. -/
def planarRectRightEdge (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = a ∧ x 1 ∈ Icc 0 b}

/-- Definitional equation for `Metric.planarRectRightEdge`. -/
lemma planarRectRightEdge_def (a b : ℝ) :
    planarRectRightEdge a b = {x | x 0 = a ∧ x 1 ∈ Icc 0 b} := rfl

/-- Membership characterization for `Metric.planarRectRightEdge`. -/
@[simp, grind =] lemma mem_planarRectRightEdge_iff {a b : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarRectRightEdge a b ↔ x 0 = a ∧ x 1 ∈ Icc 0 b := Iff.rfl

/-- The curve family $\Gamma_{\mathrm{rect}}(a, b)$ joining the left and right edges inside
`Metric.planarRect a b`. -/
def planarRectCurves (a b : ℝ) : Set (ℝ → EuclideanSpace ℝ (Fin 2)) :=
  connectingCurves (planarRectLeftEdge b) (planarRectRightEdge a b) (planarRect a b)

/-- Definitional equation for `Metric.planarRectCurves`. -/
lemma planarRectCurves_def (a b : ℝ) : planarRectCurves a b =
    connectingCurves (planarRectLeftEdge b) (planarRectRightEdge a b) (planarRect a b) := rfl

/-- Membership characterization for `Metric.planarRectCurves`. -/
@[simp, grind =] lemma mem_planarRectCurves_iff {a b : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} :
    γ ∈ planarRectCurves a b ↔
      γ ∈ connectingCurves (planarRectLeftEdge b) (planarRectRightEdge a b) (planarRect a b) :=
  Iff.rfl

/-- The horizontal segment $\eta_{a, y}(t) = (at, y)$ in $\mathbb{R}^2$. -/
noncomputable def planarHorizSeg (a y t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a * t, y]

/-- Pointwise evaluation of `Metric.planarHorizSeg`. -/
@[simp, grind =] lemma planarHorizSeg_apply (a y t : ℝ) :
    planarHorizSeg a y t = WithLp.toLp 2 ![a * t, y] := rfl

/-- The canonical discontinuous jump curve $\gamma_* : \mathbb{R} \to \mathbb{R}^2$ equal to
$(1, 0)$ at $0$ and $(0, 0)$ elsewhere. -/
noncomputable def planarJumpCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t = 0 then WithLp.toLp 2 ![1, 0] else 0

/-- Definitional equation for `Metric.planarJumpCurve`. -/
lemma planarJumpCurve_def (t : ℝ) :
    planarJumpCurve t = if t = 0 then WithLp.toLp 2 ![1, 0] else 0 := rfl

private lemma planarHorizSeg_eq_affineSubcurve (a y : ℝ) :
    planarHorizSeg a y = affineSubcurve (fun s : ℝ ↦ WithLp.toLp 2 ![s, y]) 0 a := by
  ext t i; fin_cases i <;> simp [AffineMap.lineMap_apply_ring', mul_comm]

private lemma hasDerivAt_horizLine (y s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (WithLp.toLp 2 ![u, y] : EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![1, 0]) s := by
  have heq : (fun u : ℝ ↦ (WithLp.toLp 2 ![u, y] : EuclideanSpace ℝ (Fin 2))) =
      fun u ↦ WithLp.toLp 2 ![0, y] + u • WithLp.toLp 2 ![1, 0] := by ext u i; fin_cases i <;> simp
  rw [heq]
  simpa [one_smul] using ((hasDerivAt_id s).smul_const
    (WithLp.toLp 2 ![1, (0 : ℝ)])).const_add (WithLp.toLp 2 ![(0 : ℝ), y])

private lemma horizLine_props {a : ℝ} (ha : 0 < a) (y : ℝ) :
    ContinuousOn (fun s : ℝ ↦ (WithLp.toLp 2 ![s, y] : EuclideanSpace ℝ (Fin 2))) (uIcc 0 a) ∧
      (∀ s ∈ uIoo 0 a,
        DifferentiableAt ℝ (fun u : ℝ ↦ (WithLp.toLp 2 ![u, y] : EuclideanSpace ℝ (Fin 2))) s) ∧
      (∀ s : ℝ,
        ‖deriv (fun u : ℝ ↦ (WithLp.toLp 2 ![u, y] : EuclideanSpace ℝ (Fin 2))) s‖ = 1) ∧
      (∫⁻ s in uIcc 0 a, ENNReal.ofReal
        ‖deriv (fun u : ℝ ↦ (WithLp.toLp 2 ![u, y] : EuclideanSpace ℝ (Fin 2))) s‖) < ⊤ := by
  have hnorm : ∀ s : ℝ,
      ‖deriv (fun u : ℝ ↦ (WithLp.toLp 2 ![u, y] : EuclideanSpace ℝ (Fin 2))) s‖ = 1 :=
    fun s ↦ by simp [(hasDerivAt_horizLine y s).deriv, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  exact ⟨fun s _ ↦ (hasDerivAt_horizLine y s).continuousAt.continuousWithinAt,
    fun s _ ↦ (hasDerivAt_horizLine y s).differentiableAt, hnorm,
    by simp [hnorm, uIcc_of_le ha.le, Real.volume_Icc]⟩

/-- For $a > 0$ and $y \in \mathbb{R}$, the horizontal segment $\eta_{a, y}$ is rectifiable on
$[0, 1]$. -/
theorem isRectifiableCurve_planarHorizSeg {a : ℝ} (ha : 0 < a) (y : ℝ) :
    IsRectifiableCurve (planarHorizSeg a y) :=
  let ⟨hc, hd, _, hl⟩ := horizLine_props ha y
  planarHorizSeg_eq_affineSubcurve a y ▸
    MeasureTheory.isRectifiableCurve_affineSubcurve_of_differentiableOn hc hd hl

/-- For $a > 0$ and $y \in [0, b]$, $\eta_{a, y}$ belongs to $\Gamma_{\mathrm{rect}}(a, b)$. -/
theorem planarHorizSeg_mem_planarRectCurves {a b y : ℝ} (ha : 0 < a) (hy : y ∈ Icc 0 b) :
    planarHorizSeg a y ∈ planarRectCurves a b := by
  rw [mem_planarRectCurves_iff, mem_connectingCurves_iff]
  refine ⟨(isRectifiableCurve_iff.mp (isRectifiableCurve_planarHorizSeg ha y)).1,
    by simp [hy], by simp [hy], fun t ht ↦ ?_⟩
  simp only [planarHorizSeg_apply, mem_planarRect_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  exact ⟨⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, hy⟩

/-- The discontinuous jump curve `Metric.planarJumpCurve` is not rectifiable on $[0, 1]$. -/
theorem not_isRectifiableCurve_planarJumpCurve : ¬ IsRectifiableCurve planarJumpCurve := by
  rw [isRectifiableCurve_iff]
  rintro ⟨hcont, _⟩
  let g : ℝ → ℝ := fun t ↦ planarJumpCurve t 0
  have hmem : (1 / 2 : ℝ) ∈ g '' Icc 0 1 := intermediate_value_Icc' zero_le_one
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn hcont)
    (by simp [planarJumpCurve_def]; norm_num)
  rcases hmem with ⟨t, _, ht⟩
  by_cases ht0 : t = 0 <;> simp [g, planarJumpCurve_def, ht0] at ht

/-- The open spherical ring (spherical annulus) $\{x \in X : r_1 < \mathrm{dist}(x, x_0) < r_2\}$
centered at $x_0$ with inner radius $r_1$ and outer radius $r_2$. -/
def sphericalRing {X : Type*} [PseudoMetricSpace X] (r₁ r₂ : ℝ) (x₀ : X) : Set X :=
  {x | r₁ < dist x x₀ ∧ dist x x₀ < r₂}

/-- Definitional equation for `Metric.sphericalRing`. -/
lemma sphericalRing_def {X : Type*} [PseudoMetricSpace X] (r₁ r₂ : ℝ) (x₀ : X) :
    sphericalRing r₁ r₂ x₀ = {x | r₁ < dist x x₀ ∧ dist x x₀ < r₂} := rfl

/-- Membership characterization for `Metric.sphericalRing`. -/
@[simp, grind =] lemma mem_sphericalRing_iff {X : Type*} [PseudoMetricSpace X]
    {r₁ r₂ : ℝ} {x₀ x : X} :
    x ∈ sphericalRing r₁ r₂ x₀ ↔ r₁ < dist x x₀ ∧ dist x x₀ < r₂ := Iff.rfl

/-- An open spherical ring equals the open outer ball minus the closed inner ball. -/
theorem sphericalRing_eq_ball_diff_closedBall {X : Type*} [PseudoMetricSpace X] (r₁ r₂ : ℝ)
    (x₀ : X) : sphericalRing r₁ r₂ x₀ = ball x₀ r₂ \ closedBall x₀ r₁ := by
  ext x; simp [mem_ball, mem_closedBall, and_comm]

/-- Every spherical ring in a pseudometric space is open. -/
theorem isOpen_sphericalRing {X : Type*} [PseudoMetricSpace X] (r₁ r₂ : ℝ) (x₀ : X) :
    IsOpen (sphericalRing r₁ r₂ x₀) :=
  sphericalRing_eq_ball_diff_closedBall r₁ r₂ x₀ ▸ isOpen_ball.sdiff isClosed_closedBall

/-- Norm characterization of membership in `Metric.sphericalRing` on a seminormed group. -/
theorem mem_sphericalRing_iff_norm {E : Type*} [SeminormedAddCommGroup E] {r₁ r₂ : ℝ} {x₀ x : E} :
    x ∈ sphericalRing r₁ r₂ x₀ ↔ r₁ < ‖x - x₀‖ ∧ ‖x - x₀‖ < r₂ := by simp [dist_eq_norm]

/-- Nontrivial positive witness on $\mathbb{R}$ for `Metric.sphericalRing`. -/
theorem exists_mem_sphericalRing_real : ∃ x : ℝ, x ∈ sphericalRing 1 3 0 :=
  ⟨2, by norm_num [mem_sphericalRing_iff_norm]⟩

/-- Nontrivial negative witness on $\mathbb{R}$ for `Metric.sphericalRing`. -/
theorem exists_not_mem_sphericalRing_real : ∃ x : ℝ, x ∉ sphericalRing 1 3 0 :=
  ⟨0, by norm_num [mem_sphericalRing_iff_norm]⟩

/-- Kuratowski entrance minorization from the ball condenser
$\Gamma(\overline{B(x_0, r_1)}, S(x_0, r_2), B(x_0, r_2))$ onto the concentric spherical ring
$\Gamma(S(x_0, r_1), S(x_0, r_2), R(r_1, r_2, x_0))$ for $n \ge 1$ and $0 < r_1 < r_2$. -/
theorem curveFamilyMinorized_sphericalRing_entrance {n : ℕ} (hn : 0 < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    CurveFamilyMinorized (connectingCurves (closedBall x₀ r₁) (sphere x₀ r₂) (ball x₀ r₂))
      (connectingCurves (sphere x₀ r₁) (sphere x₀ r₂) (sphericalRing r₁ r₂ x₀)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hn)
  have hent := curveFamilyMinorized_connectingCurves_entrance
    (E := closedBall x₀ r₁) (F := sphere x₀ r₂) (D := ball x₀ r₂) (A := (closedBall x₀ r₁)ᶜ)
    isClosed_closedBall.isOpen_compl disjoint_compl_right
    (fun x hx ↦ mem_compl (by rw [mem_closedBall, mem_sphere.mp hx]; exact hr.not_ge))
  have hfront : frontier (closedBall x₀ r₁)ᶜ = sphere x₀ r₁ := by
    rw [frontier_compl, frontier_closedBall x₀ hr₁.ne']
  have hinter : (closedBall x₀ r₁)ᶜ ∩ ball x₀ r₂ = sphericalRing r₁ r₂ x₀ := by
    rw [sphericalRing_eq_ball_diff_closedBall, sdiff_eq_compl_inter]
  rwa [hfront, hinter] at hent

end Metric

namespace MeasureTheory

open Metric

private noncomputable def planeProdEquiv : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma planeProdEquiv_apply (z : ℝ × ℝ) :
    planeProdEquiv z = WithLp.toLp 2 ![z.1, z.2] := by ext i; fin_cases i <;> rfl

private lemma volume_preserving_planeProdEquiv :
    MeasurePreserving planeProdEquiv volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private lemma measurableSet_planarRect (a b : ℝ) : MeasurableSet (planarRect a b) :=
  ((isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
    (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)).measurableSet

private lemma volume_planarRect {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    volume (planarRect a b) = ENNReal.ofReal (a * b) := by
  have hpre : planeProdEquiv ⁻¹' planarRect a b = Icc 0 a ×ˢ Icc 0 b := by
    ext ⟨x₁, x₂⟩
    simp only [mem_preimage, planeProdEquiv_apply, mem_planarRect_iff, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_prod]
  rw [← volume_preserving_planeProdEquiv.measure_preimage
      (measurableSet_planarRect a b).nullMeasurableSet,
    hpre, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    sub_zero, sub_zero, ENNReal.ofReal_mul ha]

/-- For $a > 0$ and $y \in \mathbb{R}$, the extended-real arc-length line integral along
$\eta_{a, y}$ equals $\int_{[0, a]} \rho(x_1, y) \, dx_1$. -/
theorem curveELIntegral_planarHorizSeg {a : ℝ} (ha : 0 < a) (y : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) :
    curveELIntegral ρ (planarHorizSeg a y) = ∫⁻ x₁ in Icc 0 a, ρ (WithLp.toLp 2 ![x₁, y]) := by
  obtain ⟨hcont, hdiff, hnorm, hlen⟩ := Metric.horizLine_props ha y
  rw [Metric.planarHorizSeg_eq_affineSubcurve,
    curveELIntegral_affineSubcurve_eq_of_differentiableOn hcont hdiff hlen ρ, uIcc_of_le ha.le]
  simp [hnorm]

/-- Real-density arc-length line integral along $\eta_{a, y}$ for $a > 0$. -/
theorem curveLIntegral_planarHorizSeg {a : ℝ} (ha : 0 < a) (y : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ) : curveLIntegral ρ (planarHorizSeg a y) =
      ∫⁻ x₁ in Icc 0 a, ENNReal.ofReal (ρ (WithLp.toLp 2 ![x₁, y])) := by
  rw [curveLIntegral_apply, curveELIntegral_planarHorizSeg ha y]

/-- Because `Metric.planarJumpCurve` is not rectifiable on $[0, 1]$, its extended-real arc-length
line integral vanishes for every density $\rho$. -/
@[simp] theorem curveELIntegral_planarJumpCurve (ρ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) :
    curveELIntegral ρ planarJumpCurve = 0 :=
  curveELIntegral_of_not_isRectifiableCurve not_isRectifiableCurve_planarJumpCurve ρ

/-- For $a > 0$ and $b \in \mathbb{R}$, the scaled indicator $a^{-1} \mathbf{1}_{Q_{a, b}}$
belongs to $\mathrm{Adm}(\Gamma_{\mathrm{rect}}(a, b))$. -/
theorem indicator_planarRect_mem_admissibleDensities {a b : ℝ} (ha : 0 < a) :
    (planarRect a b).indicator (fun _ ↦ ENNReal.ofReal a⁻¹) ∈
      admissibleDensities (planarRectCurves a b) := by
  rw [mem_admissibleDensities_iff]
  refine ⟨measurable_const.indicator (measurableSet_planarRect a b), fun γ hγ hrect ↦ ?_⟩
  rw [mem_planarRectCurves_iff, mem_connectingCurves_iff] at hγ
  rcases hγ with ⟨_, hγ0, hγ1, hγint⟩
  rw [mem_planarRectLeftEdge_iff] at hγ0; rw [mem_planarRectRightEdge_iff] at hγ1
  set L := (eVariationOn γ (Icc 0 1)).toReal
  have hL_ge : a ≤ L := by
    have hdist := hrect.dist_le_variationOnFromTo_sub
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    have hvar : variationOnFromTo γ (Icc 0 1) 0 1 - variationOnFromTo γ (Icc 0 1) 0 0 = L := by
      rw [variationOnFromTo.self, sub_zero, variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self]
    have hcoord : a ≤ dist (γ 1) (γ 0) := by
      simpa [dist_eq_norm, hγ1.1, hγ0.1, abs_of_pos ha] using PiLp.norm_apply_le (γ 1 - γ 0) 0
    exact hcoord.trans (hvar ▸ hdist)
  have hmem_rect : ∀ s ∈ Icc 0 L, naturalParameterization γ (Icc 0 1) 0 s ∈ planarRect a b :=
    fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · have h0 : naturalParameterization γ (Icc 0 1) 0 0 = γ 0 := by
          simpa [variationOnFromTo.self] using
            hrect.naturalParameterization_variationOnFromTo (left_mem_Icc.mpr zero_le_one)
        rw [h0, mem_planarRect_iff, hγ0.1]; exact ⟨⟨le_rfl, ha.le⟩, hγ0.2⟩
      · rcases eq_or_lt_of_le hs.2 with rfl | hsL
        · have h1 : naturalParameterization γ (Icc 0 1) 0 L = γ 1 := by
            have hv1 : variationOnFromTo γ (Icc 0 1) 0 1 = L := by
              rw [variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self]
            simpa [hv1] using
              hrect.naturalParameterization_variationOnFromTo (right_mem_Icc.mpr zero_le_one)
          rw [h1, mem_planarRect_iff, hγ1.1]; exact ⟨⟨ha.le, le_rfl⟩, hγ1.2⟩
        · obtain ⟨t, ht, _, hβs⟩ := hrect.exists_mem_Ioo_naturalParameterization_eq ⟨hs0, hsL⟩
          exact hβs ▸ hγint t ht
  rw [curveELIntegral_of_isRectifiableCurve hrect]
  have hcongr : ∫⁻ s in Icc 0 L,
      (planarRect a b).indicator (fun _ ↦ ENNReal.ofReal a⁻¹)
        (naturalParameterization γ (Icc 0 1) 0 s) =
      ENNReal.ofReal a⁻¹ * ENNReal.ofReal L :=
    (setLIntegral_congr_fun measurableSet_Icc fun s hs ↦
      indicator_of_mem (hmem_rect s hs) _).trans (by simp [Real.volume_Icc])
  rw [hcongr, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ ha).mpr (by linarith))

/-- On the planar unit square $Q = [0, 1]^2$, the indicator $\mathbf{1}_Q$ belongs to
$\mathrm{Adm}(\Gamma_{\mathrm{sq}})$. -/
theorem indicator_unitSquare_mem_admissibleDensities :
    (planarRect 1 1).indicator 1 ∈ admissibleDensities (planarRectCurves 1 1) := by
  have h := indicator_planarRect_mem_admissibleDensities (b := 1) zero_lt_one
  rwa [inv_one, ENNReal.ofReal_one] at h

/-- For $a > 0$ and $b \ge 0$, the zero density does not belong to
$\mathrm{Adm}(\Gamma_{\mathrm{rect}}(a, b))$. -/
theorem zero_not_mem_admissibleDensities_planarRectCurves {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (0 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) ∉ admissibleDensities (planarRectCurves a b) := by
  rw [mem_admissibleDensities_iff]; rintro ⟨_, hadm⟩
  have hseg := hadm (planarHorizSeg a 0)
    (planarHorizSeg_mem_planarRectCurves ha ⟨le_rfl, hb⟩) (isRectifiableCurve_planarHorizSeg ha 0)
  exact (zero_lt_one (α := ℝ≥0∞)).not_ge (curveELIntegral_zero (planarHorizSeg a 0) ▸ hseg)

private lemma rpow_lintegral_Icc_le_mul_lintegral_rpow {a p : ℝ} (ha : 0 < a) (hp : 1 ≤ p)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x in Icc 0 a, g x) ^ p ≤
      ENNReal.ofReal (a ^ (p - 1)) * ∫⁻ x in Icc 0 a, g x ^ p := by
  rcases hp.eq_or_lt with rfl | hp_lt
  · simp
  · have hp0 : 0 < p := zero_lt_one.trans hp_lt
    have hq0 : 0 < p - 1 := sub_pos.mpr hp_lt
    let q := p / (p - 1)
    have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr
      ⟨hp_lt, by dsimp [q]; field_simp [hp0.ne', hq0.ne']; ring⟩
    have hmul := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Icc 0 a)) hpq
      hg.aemeasurable aemeasurable_one
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
      MeasurableSet.univ, Measure.restrict_apply, univ_inter, Real.volume_Icc, sub_zero] at hmul
    have hpow := ENNReal.rpow_le_rpow hmul hp0.le
    have hexp : 1 / q * p = p - 1 := by dsimp [q]; field_simp [hp0.ne', hq0.ne']
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one, hexp, ENNReal.ofReal_rpow_of_pos ha,
      mul_comm] at hpow
    exact hpow

/-- Rengel's rectangle $p$-modulus formula in $[0, \infty]$: for $a > 0$, $b \in \mathbb{R}$, and
$p \ge 1$, $M_p(\Gamma_{\mathrm{rect}}(a, b)) = \mathrm{ofReal}(b / a^{p - 1})$. -/
theorem conformalPModulusExt_planarRectCurves {a b p : ℝ} (ha : 0 < a) (hp : 1 ≤ p) :
    conformalPModulusExt 2 p (planarRectCurves a b) = ENNReal.ofReal (b / a ^ (p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [conformalPModulusExt_def, curvePModulus_def]
  refine le_antisymm ?_ (le_sInf ?_)
  · let ρ₀ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
      (planarRect a b).indicator (fun _ ↦ ENNReal.ofReal a⁻¹)
    refine (sInf_le (mem_image_of_mem _
      (indicator_planarRect_mem_admissibleDensities ha))).trans_eq ?_
    have hpow_ind : (fun x ↦ ρ₀ x ^ p) =
        (planarRect a b).indicator (fun _ ↦ ENNReal.ofReal (a⁻¹ ^ p)) := by
      ext x; by_cases hx : x ∈ planarRect a b
      · simp [ρ₀, hx, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr ha)]
      · simp [ρ₀, hx, ENNReal.zero_rpow_of_pos hp0]
    rw [hpow_ind, lintegral_indicator (measurableSet_planarRect a b), lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, volume_planarRect ha.le b,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr ha.le) p)]
    congr 1; rw [Real.inv_rpow ha.le, Real.rpow_sub ha, Real.rpow_one]
    field_simp [ha.ne', (Real.rpow_pos_of_pos ha p).ne']
  · rintro _ ⟨ρ, hρ, rfl⟩
    rw [mem_admissibleDensities_iff] at hρ
    rcases hρ with ⟨hρ_meas, hρ_adm⟩
    have hslice : ∀ y ∈ Icc 0 b, 1 ≤ ENNReal.ofReal (a ^ (p - 1)) *
        ∫⁻ x₁ in Icc 0 a, ρ (WithLp.toLp 2 ![x₁, y]) ^ p := fun y hy ↦ by
      have h1 : 1 ≤ ∫⁻ x₁ in Icc 0 a, ρ (WithLp.toLp 2 ![x₁, y]) :=
        curveELIntegral_planarHorizSeg ha y ρ ▸ hρ_adm _
          (planarHorizSeg_mem_planarRectCurves ha hy) (isRectifiableCurve_planarHorizSeg ha y)
      have hmeas_y : Measurable (fun x₁ : ℝ ↦ ρ (WithLp.toLp 2 ![x₁, y])) :=
        hρ_meas.comp (planeProdEquiv.measurable.comp (measurable_id.prodMk measurable_const))
      exact (ENNReal.one_rpow p ▸ ENNReal.rpow_le_rpow h1 hp0.le).trans
        (rpow_lintegral_Icc_le_mul_lintegral_rpow ha hp hmeas_y)
    have hint_b : ENNReal.ofReal b ≤ ENNReal.ofReal (a ^ (p - 1)) *
        ∫⁻ y in Icc 0 b, ∫⁻ x₁ in Icc 0 a, ρ (WithLp.toLp 2 ![x₁, y]) ^ p := by
      have hconst : ENNReal.ofReal b = ∫⁻ _ in Icc (0 : ℝ) b, (1 : ℝ≥0∞) := by
        rw [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter,
          Real.volume_Icc, sub_zero]
      rw [hconst, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_mono' measurableSet_Icc hslice
    have htonelli : (∫⁻ y in Icc 0 b, ∫⁻ x₁ in Icc 0 a, ρ (WithLp.toLp 2 ![x₁, y]) ^ p) ≤
        ∫⁻ x, ρ x ^ p := by
      have hf_meas : Measurable (fun z : ℝ × ℝ ↦ (ρ (planeProdEquiv z)) ^ p) :=
        (hρ_meas.comp planeProdEquiv.measurable).pow_const p
      have hprod : (∫⁻ y in Icc 0 b, ∫⁻ x₁ in Icc 0 a, ρ (WithLp.toLp 2 ![x₁, y]) ^ p) =
          ∫⁻ z in Icc 0 a ×ˢ Icc 0 b, (ρ (planeProdEquiv z)) ^ p := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
          lintegral_prod_symm _ hf_meas.aemeasurable]; rfl
      rw [hprod, ← volume_preserving_planeProdEquiv.lintegral_comp_emb
        planeProdEquiv.measurableEmbedding]
      exact setLIntegral_le_lintegral _ _
    have hmul_le := hint_b.trans (mul_le_mul_right htonelli _)
    have hap_pos : 0 < a ^ (p - 1) := Real.rpow_pos_of_pos ha _
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hap_pos.le)]
    calc ENNReal.ofReal (a ^ (p - 1))⁻¹ * ENNReal.ofReal b
        ≤ ENNReal.ofReal (a ^ (p - 1))⁻¹ * (ENNReal.ofReal (a ^ (p - 1)) * ∫⁻ x, ρ x ^ p) :=
          mul_le_mul_right hmul_le _
      _ = ∫⁻ x, ρ x ^ p := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hap_pos.le),
            inv_mul_cancel₀ hap_pos.ne', ENNReal.ofReal_one, one_mul]

/-- Rengel's real-valued rectangle $p$-modulus formula: for $a > 0$, $b \ge 0$, and $p \ge 1$,
$M_p(\Gamma_{\mathrm{rect}}(a, b)) = b / a^{p - 1}$. -/
theorem conformalPModulus_planarRectCurves {a b p : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    conformalPModulus 2 p (planarRectCurves a b) = b / a ^ (p - 1) := by
  rw [conformalPModulus_def, conformalPModulusExt_planarRectCurves ha hp,
    ENNReal.toReal_ofReal (div_nonneg hb (Real.rpow_nonneg ha.le _))]

/-- Rengel's conformal ($p = 2$) rectangle modulus formula in $[0, \infty]$ for $a > 0$. -/
theorem conformalModulusExt_planarRectCurves {a b : ℝ} (ha : 0 < a) :
    conformalModulusExt 2 (planarRectCurves a b) = ENNReal.ofReal (b / a) := by
  rw [conformalModulusExt_def, Nat.cast_ofNat, conformalPModulusExt_planarRectCurves ha one_le_two]
  norm_num [Real.rpow_one]

/-- Rengel's real-valued conformal ($p = 2$) rectangle modulus formula: for $a > 0$ and $b \ge 0$,
$M(\Gamma_{\mathrm{rect}}(a, b)) = b / a$. -/
theorem conformalModulus_planarRectCurves {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    conformalModulus 2 (planarRectCurves a b) = b / a := by
  rw [conformalModulus_eq_toReal, conformalModulusExt_planarRectCurves ha,
    ENNReal.toReal_ofReal (div_nonneg hb ha.le)]

/-- For every $p \ge 1$, the planar unit square has extended-real $p$-modulus $1$. -/
theorem conformalPModulusExt_unitSquare {p : ℝ} (hp : 1 ≤ p) :
    conformalPModulusExt 2 p (planarRectCurves 1 1) = 1 := by
  simp [conformalPModulusExt_planarRectCurves zero_lt_one hp]

/-- For every $p \ge 1$, the planar unit square has real $p$-modulus $1$. -/
theorem conformalPModulus_unitSquare {p : ℝ} (hp : 1 ≤ p) :
    conformalPModulus 2 p (planarRectCurves 1 1) = 1 := by
  simp [conformalPModulus_planarRectCurves zero_lt_one zero_le_one hp]

/-- The planar unit square has extended-real conformal modulus $1$. -/
theorem conformalModulusExt_unitSquare : conformalModulusExt 2 (planarRectCurves 1 1) = 1 := by
  rw [conformalModulusExt_planarRectCurves zero_lt_one, div_one, ENNReal.ofReal_one]

/-- The planar unit square has real conformal modulus $1$. -/
theorem conformalModulus_unitSquare : conformalModulus 2 (planarRectCurves 1 1) = 1 := by
  rw [conformalModulus_planarRectCurves zero_lt_one zero_le_one, div_one]

/-- Surface area $\omega_{n - 1} = 2\pi^{n / 2} / \Gamma(n / 2)$ of the unit sphere
$\mathbb{S}^{n - 1} \subset \mathbb{R}^n$ (vanishing at $n = 0$). -/
noncomputable def unitSphereArea (n : ℕ) : ℝ :=
  2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)

/-- Definitional equation for `MeasureTheory.unitSphereArea`. -/
lemma unitSphereArea_def (n : ℕ) :
    unitSphereArea n = 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := rfl

/-- At dimension $n = 0$, `MeasureTheory.unitSphereArea 0` vanishes. -/
@[simp] lemma unitSphereArea_zero : unitSphereArea 0 = 0 := by
  simp [unitSphereArea_def, Real.Gamma_zero]

/-- For $n = m + 1$, `MeasureTheory.unitSphereArea (m + 1)` coincides with
`TauCeti.roundSphereVolume m`. -/
theorem unitSphereArea_succ (m : ℕ) : unitSphereArea (m + 1) = TauCeti.roundSphereVolume m := by
  rw [unitSphereArea_def, TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, Nat.cast_add,
    Nat.cast_one]

/-- For $n \ge 1$, the unit sphere $\mathbb{S}^{n - 1} \subset \mathbb{R}^n$ has positive surface
area. -/
theorem unitSphereArea_pos {n : ℕ} (hn : 0 < n) : 0 < unitSphereArea n := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m => exact unitSphereArea_succ m ▸ TauCeti.roundSphereVolume_pos m

/-- The unit-sphere surface area `MeasureTheory.unitSphereArea n` is nonnegative for all $n$. -/
theorem unitSphereArea_nonneg (n : ℕ) : 0 ≤ unitSphereArea n :=
  n.eq_zero_or_pos.elim (fun h ↦ by simp [h]) fun hn ↦ (unitSphereArea_pos hn).le

/-- Total spherical surface measure of $\mathbb{S}^{n - 1} \subset \mathbb{R}^n$ equals
$\mathrm{ofReal}(\omega_{n - 1})$. -/
theorem toSphere_volume_univ_eq_unitSphereArea (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ =
      ENNReal.ofReal (unitSphereArea n) := by
  rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin, unitSphereArea_def]

/-- Spherical surface integral $\int_{S(x_0, r)} f \, d\mathcal{A}$ in $\mathbb{R}^n$, defined via
the induced polar surface measure on $\mathbb{S}^{n - 1}$ for $r > 0$ and $0$ for $r \le 0$. -/
noncomputable def sphericalSurfaceLIntegral {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) : ℝ≥0∞ :=
  if 0 < r then
    ENNReal.ofReal (r ^ (n - 1)) *
      ∫⁻ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f (x₀ + r • (ω : EuclideanSpace ℝ (Fin n)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  else 0

/-- Definitional equation for `MeasureTheory.sphericalSurfaceLIntegral`. -/
lemma sphericalSurfaceLIntegral_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) : sphericalSurfaceLIntegral f x₀ r =
      if 0 < r then ENNReal.ofReal (r ^ (n - 1)) * ∫⁻ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f (x₀ + r • (ω : EuclideanSpace ℝ (Fin n)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere else 0 := rfl

/-- Evaluation of `MeasureTheory.sphericalSurfaceLIntegral` at positive radius $r > 0$. -/
theorem sphericalSurfaceLIntegral_of_pos {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) : sphericalSurfaceLIntegral f x₀ r =
      ENNReal.ofReal (r ^ (n - 1)) * ∫⁻ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f (x₀ + r • (ω : EuclideanSpace ℝ (Fin n)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  simp [sphericalSurfaceLIntegral_def, hr]

/-- At nonpositive radius $r \le 0$, `MeasureTheory.sphericalSurfaceLIntegral` vanishes. -/
theorem sphericalSurfaceLIntegral_of_nonpos {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : r ≤ 0) :
    sphericalSurfaceLIntegral f x₀ r = 0 := by simp [sphericalSurfaceLIntegral_def, hr]

/-- For $n \ge 1$ and $r > 0$, `MeasureTheory.sphericalSurfaceLIntegral` coincides with integration
against normalized $(n - 1)$-dimensional Hausdorff measure $\mu\mathrm{HE}[n - 1]$ on
$S(x_0, r)$. -/
theorem sphericalSurfaceLIntegral_eq_setLIntegral_euclideanHausdorffMeasure {n : ℕ} (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    sphericalSurfaceLIntegral f x₀ r = ∫⁻ x in sphere x₀ r, f x ∂μHE[n - 1] := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m =>
    have hrest : (μHE[m] : Measure (EuclideanSpace ℝ (Fin (m + 1)))).restrict (sphere 0 1) =
        (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere.map (↑) := by
      simpa [finrank_euclideanSpace_fin] using
        TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := EuclideanSpace ℝ (Fin (m + 1)))
    rw [sphericalSurfaceLIntegral_of_pos f x₀ hr, Nat.add_sub_cancel,
      TauCeti.setLIntegral_sphere_eq_mul_setLIntegral_sphere_zero_one m x₀ hr f, hrest,
      (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).lintegral_map,
      ENNReal.ofReal_pow hr.le]

/-- Normalized $(n - 1)$-dimensional Hausdorff measure of $S(x_0, r) \subset \mathbb{R}^n$
($n \ge 1$, $r > 0$) equals $\omega_{n - 1} r^{n - 1}$. -/
theorem euclideanHausdorffMeasure_sphere_eq_unitSphereArea {n : ℕ} (hn : 0 < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    μHE[n - 1] (sphere x₀ r) = ENNReal.ofReal (unitSphereArea n * r ^ (n - 1)) := by
  have h1 := sphericalSurfaceLIntegral_eq_setLIntegral_euclideanHausdorffMeasure
    hn (fun _ ↦ 1) x₀ hr
  rw [sphericalSurfaceLIntegral_of_pos _ x₀ hr, lintegral_const, one_mul,
    toSphere_volume_univ_eq_unitSphereArea,
    ← ENNReal.ofReal_mul (pow_nonneg hr.le _), mul_comm (r ^ (n - 1))] at h1
  simpa using h1.symm

/-- Tonelli's polar coarea formula on an open spherical ring: for $n \ge 1$, $r_1 \ge 0$, and
measurable $f : \mathbb{R}^n \to [0, \infty]$,
$\int_{R(r_1, r_2, x_0)} f \, dm = \int_{(r_1, r_2)} (\int_{S(x_0, r)} f \, d\mathcal{A}) \, dr$. -/
theorem setLIntegral_sphericalRing_eq_lintegral_sphericalSurfaceLIntegral {n : ℕ} (hn : 0 < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₁ : ℝ} (hr₁ : 0 ≤ r₁) (r₂ : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in sphericalRing r₁ r₂ x₀, f x =
      ∫⁻ r in Ioo r₁ r₂, sphericalSurfaceLIntegral f x₀ r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hn)
  have hmeas_ring : MeasurableSet (sphericalRing r₁ r₂ x₀) :=
    (isOpen_sphericalRing r₁ r₂ x₀).measurableSet
  rw [← lintegral_indicator hmeas_ring,
    TauCeti.lintegral_eq_lintegral_Ioi_setLIntegral_sphere x₀ (hf.indicator hmeas_ring),
    finrank_euclideanSpace_fin]
  have hsub : Ioo r₁ r₂ = Ioi (0 : ℝ) ∩ Ioo r₁ r₂ :=
    (inter_eq_right.mpr fun _ (hr : _ ∈ Ioo r₁ r₂) ↦ hr₁.trans_lt hr.1).symm
  rw [hsub, inter_comm (Ioi 0), ← Measure.restrict_restrict measurableSet_Ioo,
    ← lintegral_indicator measurableSet_Ioo]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr_pos ↦ ?_
  by_cases hr_mem : r ∈ Ioo r₁ r₂
  · rw [indicator_of_mem hr_mem,
      sphericalSurfaceLIntegral_eq_setLIntegral_euclideanHausdorffMeasure hn f x₀ hr_pos]
    exact setLIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦
      indicator_of_mem (mem_sphericalRing_iff.mpr (mem_sphere.mp hx ▸ hr_mem)) f
  · rw [indicator_of_notMem hr_mem]
    refine (setLIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦
      indicator_of_notMem ?_ f).trans lintegral_zero
    simpa [mem_sphere.mp hx] using hr_mem

/-- Radial Tonelli polar coarea formula on an open spherical ring: for $n \ge 1$, $r_1 \ge 0$, and
measurable $\Phi : \mathbb{R} \to [0, \infty]$,
$\int_{R(r_1, r_2, x_0)} \Phi(\|x - x_0\|) \, dm = \omega_{n - 1} \int_{(r_1, r_2)} r^{n - 1}
\Phi(r) \, dr$. -/
theorem setLIntegral_sphericalRing_radial {n : ℕ} (hn : 0 < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₁ : ℝ} (hr₁ : 0 ≤ r₁) (r₂ : ℝ)
    {Φ : ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ x in sphericalRing r₁ r₂ x₀, Φ ‖x - x₀‖ =
      ENNReal.ofReal (unitSphereArea n) *
        ∫⁻ r in Ioo r₁ r₂, ENNReal.ofReal (r ^ (n - 1)) * Φ r := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ Φ ‖x - x₀‖) :=
    hΦ.comp (continuous_id.sub continuous_const).norm.measurable
  rw [setLIntegral_sphericalRing_eq_lintegral_sphericalSurfaceLIntegral hn x₀ hr₁ r₂ hmeas,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr_mem ↦ ?_
  have hr_pos : 0 < r := hr₁.trans_lt hr_mem.1
  rw [sphericalSurfaceLIntegral_of_pos _ x₀ hr_pos]
  have hcongr : (∫⁻ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Φ ‖x₀ + r • (ω : EuclideanSpace ℝ (Fin n)) - x₀‖
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
      Φ r * ENNReal.ofReal (unitSphereArea n) := by
    have hpt : ∀ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Φ ‖x₀ + r • (ω : EuclideanSpace ℝ (Fin n)) - x₀‖ = Φ r := fun ω ↦ by
      rw [add_sub_cancel_left, norm_smul, mem_sphere_zero_iff_norm.mp ω.property, mul_one,
        Real.norm_of_nonneg hr_pos.le]
    simp_rw [hpt]; rw [lintegral_const, toSphere_volume_univ_eq_unitSphereArea]
  rw [hcongr]; ac_rfl

private lemma lintegral_inv_Ioo {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    ∫⁻ r in Ioo r₁ r₂, ENNReal.ofReal r⁻¹ = ENNReal.ofReal (Real.log (r₂ / r₁)) := by
  have hint : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioo r₁ r₂) :=
    (continuousOn_inv₀.mono fun r (hr' : r ∈ Icc r₁ r₂) ↦
      (hr₁.trans_le hr'.1).ne').integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo r₁ r₂)] fun r : ℝ ↦ r⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr' using
      inv_nonneg.mpr (hr₁.trans hr'.1).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr.le, integral_inv_of_pos hr₁ (hr₁.trans hr)]

private lemma sphericalRing_admissible_upper {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    (sphericalRing r₁ r₂ x₀).indicator
        (fun x ↦ ENNReal.ofReal ((Real.log (r₂ / r₁) * ‖x - x₀‖)⁻¹)) ∈
      admissibleDensities
        (connectingCurves (sphere x₀ r₁) (sphere x₀ r₂) (sphericalRing r₁ r₂ x₀)) := by
  rw [mem_admissibleDensities_iff]
  have hmeas_dens : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal ((Real.log (r₂ / r₁) * ‖x - x₀‖)⁻¹)) :=
    ((measurable_const.mul (continuous_id.sub continuous_const).norm.measurable).inv).ennreal_ofReal
  refine ⟨hmeas_dens.indicator (isOpen_sphericalRing r₁ r₂ x₀).measurableSet, fun γ hγ hrect ↦ ?_⟩
  rw [mem_connectingCurves_iff] at hγ; rcases hγ with ⟨_, hγ0, hγ1, hγint⟩
  set L := (eVariationOn γ (Icc 0 1)).toReal
  set β := naturalParameterization γ (Icc 0 1) 0
  have hβ_lip : LipschitzOnWith 1 β (Icc 0 L) := hrect.lipschitzOnWith_naturalParameterization
  have hβ0 : β 0 = γ 0 := by
    simpa [variationOnFromTo.self] using
      hrect.naturalParameterization_variationOnFromTo (left_mem_Icc.mpr zero_le_one)
  have hβL : β L = γ 1 := by
    have h1 : variationOnFromTo γ (Icc 0 1) 0 1 = L := by
      rw [variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self]
    simpa [h1] using hrect.naturalParameterization_variationOnFromTo (right_mem_Icc.mpr zero_le_one)
  let u : ℝ → ℝ := fun s ↦ ‖β s - x₀‖
  have hu0 : u 0 = r₁ := by simpa [u, hβ0, dist_eq_norm] using mem_sphere.mp hγ0
  have huL : u L = r₂ := by simpa [u, hβL, dist_eq_norm] using mem_sphere.mp hγ1
  have hL_pos : 0 < L := lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦
    hr.ne (hu0.symm.trans ((congrArg u h0).trans huL))
  have hu_int : ∀ s ∈ Ioo 0 L, β s ∈ sphericalRing r₁ r₂ x₀ := fun s hs ↦ by
    obtain ⟨t, ht, _, hβs⟩ := hrect.exists_mem_Ioo_naturalParameterization_eq hs
    change naturalParameterization γ (Icc 0 1) 0 s ∈ _; rw [hβs]; exact hγint t ht
  have hu_mem : ∀ s ∈ Icc 0 L, r₁ ≤ u s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · exact hu0.ge
    · rcases eq_or_lt_of_le hs.2 with rfl | hsL
      · exact hr.le.trans huL.ge
      · exact ((mem_sphericalRing_iff_norm.mp (hu_int s ⟨hs0, hsL⟩)).1).le
  have hu_lip : LipschitzOnWith 1 u (Icc 0 L) := by
    refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact (abs_norm_sub_norm_le _ _).trans
      (by simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hβ_lip.dist_le_mul s₁ hs₁ s₂ hs₂)
  have hlog_lip : LipschitzOnWith (Real.toNNReal r₁⁻¹) Real.log (Ici r₁) := by
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (𝕜 := ℝ)
      (fun x hx ↦ Real.differentiableAt_log (hr₁.trans_le hx).ne') (fun x hx ↦ ?_) (convex_Ici r₁)
    rw [Real.deriv_log, ← NNReal.coe_le_coe, coe_nnNorm,
      Real.coe_toNNReal _ (inv_nonneg.mpr hr₁.le),
      Real.norm_of_nonneg (inv_nonneg.mpr (hr₁.trans_le hx).le)]
    exact inv_anti₀ hr₁ hx
  let g : ℝ → ℝ := fun s ↦ Real.log (u s)
  have hg_lip : LipschitzOnWith (Real.toNNReal r₁⁻¹ * 1) g (Icc 0 L) := hlog_lip.comp hu_lip hu_mem
  have hu_ac : AbsolutelyContinuousOnInterval u 0 L :=
    (uIcc_of_le hL_pos.le ▸ hu_lip).absolutelyContinuousOnInterval
  have hg_ac : AbsolutelyContinuousOnInterval g 0 L :=
    (uIcc_of_le hL_pos.le ▸ hg_lip).absolutelyContinuousOnInterval
  have hu_inv_int : IntervalIntegrable (fun s ↦ (u s)⁻¹) volume 0 L :=
    ContinuousOn.intervalIntegrable_of_Icc hL_pos.le
      (hu_lip.continuousOn.inv₀ fun s hs ↦ (hr₁.trans_le (hu_mem s hs)).ne')
  have hae_le : deriv g ≤ᵐ[volume.restrict (Icc 0 L)] fun s ↦ (u s)⁻¹ := by
    rw [← restrict_Ioo_eq_restrict_Icc, EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hu_ac.ae_differentiableAt] with s hdu hs_oo
    have hs_cc : s ∈ Icc 0 L := ⟨hs_oo.1.le, hs_oo.2.le⟩
    have hdus : DifferentiableAt ℝ u s := hdu (uIcc_of_le hL_pos.le ▸ hs_cc)
    have hus_pos : 0 < u s := hr₁.trans_le (hu_mem s hs_cc)
    have hdg : HasDerivAt g ((u s)⁻¹ * deriv u s) s :=
      (Real.hasDerivAt_log hus_pos.ne').comp s hdus.hasDerivAt
    have hdu_norm : ‖deriv u s‖ ≤ 1 := by
      simpa using norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hs_oo.1 hs_oo.2) hu_lip
    have hdu_le : deriv u s ≤ 1 := (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at hdu_norm)
    rw [hdg.deriv]
    exact (mul_le_mul_of_nonneg_left hdu_le (inv_nonneg.mpr hus_pos.le)).trans_eq (mul_one _)
  have hint_le : Real.log (r₂ / r₁) ≤ ∫ s in (0 : ℝ)..L, (u s)⁻¹ := by
    have hsub : g L - g 0 = Real.log (r₂ / r₁) := by
      dsimp [g]; rw [huL, hu0, Real.log_div (hr₁.trans hr).ne' hr₁.ne']
    rw [← hsub, ← hg_ac.integral_deriv_eq_sub]
    exact intervalIntegral.integral_mono_ae_restrict hL_pos.le
      hg_ac.intervalIntegrable_deriv hu_inv_int hae_le
  have hlog_pos : 0 < Real.log (r₂ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr hr)
  rw [curveELIntegral_of_isRectifiableCurve hrect, ← restrict_Ioo_eq_restrict_Icc]
  have hcongr : ∫⁻ s in Ioo 0 L,
      (sphericalRing r₁ r₂ x₀).indicator
        (fun x ↦ ENNReal.ofReal ((Real.log (r₂ / r₁) * ‖x - x₀‖)⁻¹)) (β s) =
      ENNReal.ofReal (Real.log (r₂ / r₁))⁻¹ * ∫⁻ s in Ioo 0 L, ENNReal.ofReal (u s)⁻¹ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [indicator_of_mem (hu_int s hs), mul_inv, ENNReal.ofReal_mul (inv_nonneg.mpr hlog_pos.le)]
  rw [hcongr]
  have hu_int_on : IntegrableOn (fun s ↦ (u s)⁻¹) (Ioo 0 L) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL_pos.le).mp hu_inv_int).mono_set
      Ioo_subset_Ioc_self
  have hu_nn : 0 ≤ᵐ[volume.restrict (Ioo 0 L)] fun s ↦ (u s)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using
      inv_nonneg.mpr (hr₁.trans_le (hu_mem s ⟨hs.1.le, hs.2.le⟩)).le
  rw [← ofReal_integral_eq_lintegral_ofReal hu_int_on hu_nn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hL_pos.le,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hlog_pos.le), ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ hlog_pos).mpr (by linarith))

private lemma radialRay_props {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    IsRectifiableCurve
        (affineSubcurve (fun r : ℝ ↦ x₀ + r • (ω : EuclideanSpace ℝ (Fin n))) r₁ r₂) ∧
      affineSubcurve (fun r : ℝ ↦ x₀ + r • (ω : EuclideanSpace ℝ (Fin n))) r₁ r₂ ∈
        connectingCurves (sphere x₀ r₁) (sphere x₀ r₂) (sphericalRing r₁ r₂ x₀) ∧
      curveELIntegral ρ
        (affineSubcurve (fun r : ℝ ↦ x₀ + r • (ω : EuclideanSpace ℝ (Fin n))) r₁ r₂) =
        ∫⁻ r in Ioo r₁ r₂, ρ (x₀ + r • (ω : EuclideanSpace ℝ (Fin n))) := by
  let ψ : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ x₀ + r • (ω : EuclideanSpace ℝ (Fin n))
  have hω : ‖(ω : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp ω.property
  have hderiv : ∀ r : ℝ, HasDerivAt ψ (ω : EuclideanSpace ℝ (Fin n)) r := fun r ↦ by
    simpa [ψ, one_smul] using
      ((hasDerivAt_id r).smul_const (ω : EuclideanSpace ℝ (Fin n))).const_add x₀
  have hcont : ContinuousOn ψ (uIcc r₁ r₂) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have hdiff : ∀ r ∈ uIoo r₁ r₂, DifferentiableAt ℝ ψ r := fun r _ ↦ (hderiv r).differentiableAt
  have hnorm : ∀ r : ℝ, ‖deriv ψ r‖ = 1 := fun r ↦ by rw [(hderiv r).deriv, hω]
  have hlen : (∫⁻ r in uIcc r₁ r₂, ENNReal.ofReal ‖deriv ψ r‖) < ⊤ := by
    simp [hnorm, uIcc_of_le hr.le, Real.volume_Icc]
  have hrect := isRectifiableCurve_affineSubcurve_of_differentiableOn hcont hdiff hlen
  refine ⟨hrect, ?_, ?_⟩
  · rw [mem_connectingCurves_iff]
    refine ⟨(isRectifiableCurve_iff.mp hrect).1,
      by simp [affineSubcurve_apply, mem_sphere_iff_norm, norm_smul, hω, abs_of_pos hr₁],
      by simp [affineSubcurve_apply, mem_sphere_iff_norm, norm_smul, hω, abs_of_pos (hr₁.trans hr)],
      fun t ht ↦ ?_⟩
    have hl1 : r₁ < AffineMap.lineMap r₁ r₂ t := by
      rw [AffineMap.lineMap_apply_ring']; nlinarith [ht.1]
    have hl2 : AffineMap.lineMap r₁ r₂ t < r₂ := by
      rw [AffineMap.lineMap_apply_ring']; nlinarith [ht.2]
    rw [mem_sphericalRing_iff_norm, affineSubcurve_apply, add_sub_cancel_left, norm_smul, hω,
      mul_one, Real.norm_of_nonneg (hr₁.trans hl1).le]
    exact ⟨hl1, hl2⟩
  · rw [curveELIntegral_affineSubcurve_eq_of_differentiableOn hcont hdiff hlen ρ,
      uIcc_of_le hr.le, ← restrict_Ioo_eq_restrict_Icc]
    exact setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
      rw [hnorm, ENNReal.ofReal_one, mul_one]

private lemma sphericalRing_radial_holder {n : ℕ} (hn : 2 ≤ n) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr : r₁ < r₂) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ r in Ioo r₁ r₂, g r) ^ (n : ℝ) ≤
      (∫⁻ r in Ioo r₁ r₂, ENNReal.ofReal (r ^ (n - 1)) * g r ^ (n : ℝ)) *
        ENNReal.ofReal (Real.log (r₂ / r₁) ^ (n - 1)) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn1
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr hn1
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (one_le_two.trans hn), Nat.cast_one]
  let q : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  have hpq : (n : ℝ).HolderConjugate q := Real.holderConjugate_iff.mpr
    ⟨hn1, by dsimp [q]; field_simp [hn0.ne', hsub_pos.ne']; ring⟩
  let μ := (volume : Measure ℝ).restrict (Ioo r₁ r₂)
  let F : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (r ^ (((n : ℝ) - 1) / (n : ℝ))) * g r
  let G : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (r ^ (-(((n : ℝ) - 1) / (n : ℝ))))
  have hF_meas : Measurable F := ((measurable_id.pow_const _).ennreal_ofReal).mul hg
  have hG_meas : Measurable G := (measurable_id.pow_const _).ennreal_ofReal
  have hint_eq : ∫⁻ r in Ioo r₁ r₂, g r = ∫⁻ r, (F * G) r ∂μ :=
    setLIntegral_congr_fun measurableSet_Ioo fun r hr_mem ↦ by
      have hr_pos : 0 < r := hr₁.trans hr_mem.1
      dsimp [F, G]
      rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr_pos.le _),
        ← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  have hmul := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hF_meas.aemeasurable hG_meas.aemeasurable
  have hpow := ENNReal.rpow_le_rpow (le_of_eq_of_le hint_eq hmul) hn0.le
  have hexp : 1 / q * (n : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    rw [hcast]; dsimp [q]; field_simp [hn0.ne', hsub_pos.ne']
  rw [ENNReal.mul_rpow_of_nonneg _ _ hn0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hn0.ne', ENNReal.rpow_one, hexp] at hpow
  have hF_int : ∫⁻ r, F r ^ (n : ℝ) ∂μ =
      ∫⁻ r in Ioo r₁ r₂, ENNReal.ofReal (r ^ (n - 1)) * g r ^ (n : ℝ) :=
    setLIntegral_congr_fun measurableSet_Ioo fun r hr_mem ↦ by
      have hr_pos : 0 < r := hr₁.trans hr_mem.1
      dsimp [F]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hn0.le,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr_pos _),
        ← Real.rpow_mul hr_pos.le, div_mul_cancel₀ _ hn0.ne', ← hcast, Real.rpow_natCast]
  have hG_int : ∫⁻ r, G r ^ q ∂μ = ENNReal.ofReal (Real.log (r₂ / r₁)) := by
    refine (setLIntegral_congr_fun measurableSet_Ioo fun r hr_mem ↦ ?_).trans
      (lintegral_inv_Ioo hr₁ hr)
    have hr_pos : 0 < r := hr₁.trans hr_mem.1; dsimp [G]
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr_pos _), ← Real.rpow_mul hr_pos.le,
      show -(((n : ℝ) - 1) / (n : ℝ)) * q = -1 by dsimp [q]; field_simp [hn0.ne', hsub_pos.ne'],
      Real.rpow_neg_one]
  have hlog_pos : 0 < Real.log (r₂ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr hr)
  rw [hF_int, hG_int, ENNReal.ofReal_rpow_of_pos hlog_pos, Real.rpow_natCast] at hpow
  exact hpow

/-- Extended-real conformal modulus of a concentric spherical ring in $\mathbb{R}^n$ ($n \ge 2$,
$0 < r_1 < r_2$): $M(\Gamma(S(x_0, r_1), S(x_0, r_2), R(r_1, r_2, x_0))) =
\omega_{n - 1} / (\log(r_2 / r_1))^{n - 1}$. -/
theorem conformalModulusExt_sphericalRing {n : ℕ} (hn : 2 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    conformalModulusExt n
        (connectingCurves (sphere x₀ r₁) (sphere x₀ r₂) (sphericalRing r₁ r₂ x₀)) =
      ENNReal.ofReal (unitSphereArea n / Real.log (r₂ / r₁) ^ (n - 1)) := by
  have hn_pos : 0 < n := Nat.zero_lt_two.trans_le hn
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hlog_pos : 0 < Real.log (r₂ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr hr)
  have hpow_pos : 0 < Real.log (r₂ / r₁) ^ (n - 1) := pow_pos hlog_pos (n - 1)
  rw [conformalModulusExt_def, conformalPModulusExt_def, curvePModulus_def]
  refine le_antisymm ?_ (le_sInf ?_)
  · let ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
      (sphericalRing r₁ r₂ x₀).indicator
        (fun x ↦ ENNReal.ofReal ((Real.log (r₂ / r₁) * ‖x - x₀‖)⁻¹))
    refine (sInf_le (mem_image_of_mem _ (sphericalRing_admissible_upper x₀ hr₁ hr))).trans_eq ?_
    have hpow_ind : (fun x ↦ ρ₀ x ^ (n : ℝ)) =
        (sphericalRing r₁ r₂ x₀).indicator
          (fun x ↦ ENNReal.ofReal (((Real.log (r₂ / r₁) * ‖x - x₀‖)⁻¹) ^ n)) := by
      ext x; by_cases hx : x ∈ sphericalRing r₁ r₂ x₀
      · have hx_pos : 0 < ‖x - x₀‖ := hr₁.trans (mem_sphericalRing_iff_norm.mp hx).1
        dsimp [ρ₀]
        rw [indicator_of_mem hx, indicator_of_mem hx, ENNReal.rpow_natCast,
          ENNReal.ofReal_pow (inv_nonneg.mpr (mul_nonneg hlog_pos.le hx_pos.le))]
      · dsimp [ρ₀]; rw [indicator_of_notMem hx, indicator_of_notMem hx,
          ENNReal.zero_rpow_of_pos hn_rpos]
    have hΦ_meas : Measurable (fun r : ℝ ↦ ENNReal.ofReal (((Real.log (r₂ / r₁) * r)⁻¹) ^ n)) :=
      (((measurable_const.mul measurable_id).inv).pow_const n).ennreal_ofReal
    rw [hpow_ind, lintegral_indicator (isOpen_sphericalRing r₁ r₂ x₀).measurableSet,
      setLIntegral_sphericalRing_radial hn_pos x₀ hr₁.le r₂ hΦ_meas]
    have hrad_congr : (∫⁻ r in Ioo r₁ r₂,
        ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (((Real.log (r₂ / r₁) * r)⁻¹) ^ n)) =
        ENNReal.ofReal ((Real.log (r₂ / r₁) ^ n)⁻¹) *
          ∫⁻ r in Ioo r₁ r₂, ENNReal.ofReal r⁻¹ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr_mem ↦ ?_
      have hr_pos : 0 < r := hr₁.trans hr_mem.1
      rw [← ENNReal.ofReal_mul (pow_nonneg hr_pos.le _),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hlog_pos.le n))]
      congr 1
      have hpow_r : r ^ n = r ^ (n - 1) * r := by
        rw [← pow_succ, Nat.sub_add_cancel (one_le_two.trans hn)]
      rw [inv_pow, mul_pow, hpow_r]; field_simp [hlog_pos.ne', hr_pos.ne']
    rw [hrad_congr, lintegral_inv_Ioo hr₁ hr, ← mul_assoc,
      ← ENNReal.ofReal_mul (unitSphereArea_nonneg n),
      ← ENNReal.ofReal_mul (mul_nonneg (unitSphereArea_nonneg n)
        (inv_nonneg.mpr (pow_nonneg hlog_pos.le n)))]
    congr 1
    have hpow_l : Real.log (r₂ / r₁) ^ n = Real.log (r₂ / r₁) ^ (n - 1) * Real.log (r₂ / r₁) := by
      rw [← pow_succ, Nat.sub_add_cancel (one_le_two.trans hn)]
    rw [hpow_l]; field_simp [hlog_pos.ne', hpow_pos.ne']
  · rintro _ ⟨ρ, hρ, rfl⟩
    rw [mem_admissibleDensities_iff] at hρ; rcases hρ with ⟨hρ_meas, hρ_adm⟩
    have hω_bound : ∀ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        1 ≤ (∫⁻ r in Ioo r₁ r₂,
            ENNReal.ofReal (r ^ (n - 1)) * ρ (x₀ + r • (ω : EuclideanSpace ℝ (Fin n))) ^ (n : ℝ)) *
          ENNReal.ofReal (Real.log (r₂ / r₁) ^ (n - 1)) := fun ω ↦ by
      obtain ⟨hrect, hmem, hint⟩ := radialRay_props x₀ ω hr₁ hr ρ
      have hg_meas : Measurable (fun r : ℝ ↦ ρ (x₀ + r • (ω : EuclideanSpace ℝ (Fin n)))) :=
        hρ_meas.comp (continuous_const.add (continuous_id.smul continuous_const)).measurable
      exact (ENNReal.one_rpow (n : ℝ) ▸ ENNReal.rpow_le_rpow (hint ▸ hρ_adm _ hmem hrect)
        hn_rpos.le).trans (sphericalRing_radial_holder hn hr₁ hr hg_meas)
    let μS := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    have hS_int : ENNReal.ofReal (unitSphereArea n) ≤
        (∫⁻ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (∫⁻ r in Ioo r₁ r₂,
            ENNReal.ofReal (r ^ (n - 1)) *
              ρ (x₀ + r • (ω : EuclideanSpace ℝ (Fin n))) ^ (n : ℝ)) ∂μS) *
          ENNReal.ofReal (Real.log (r₂ / r₁) ^ (n - 1)) := by
      have hu : ENNReal.ofReal (unitSphereArea n) = ∫⁻ _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (1 : ℝ≥0∞) ∂μS := by rw [lintegral_const, one_mul, toSphere_volume_univ_eq_unitSphereArea]
      rw [hu, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono hω_bound
    have hswap : (∫⁻ ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫⁻ r in Ioo r₁ r₂,
          ENNReal.ofReal (r ^ (n - 1)) *
            ρ (x₀ + r • (ω : EuclideanSpace ℝ (Fin n))) ^ (n : ℝ)) ∂μS) =
        ∫⁻ x in sphericalRing r₁ r₂ x₀, ρ x ^ (n : ℝ) := by
      have hjoint : Measurable (fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦
          ENNReal.ofReal (p.2 ^ (n - 1)) *
            ρ (x₀ + p.2 • (p.1 : EuclideanSpace ℝ (Fin n))) ^ (n : ℝ)) :=
        ((measurable_snd.pow_const (n - 1)).ennreal_ofReal).mul
          ((hρ_meas.comp (continuous_const.add
            (continuous_snd.smul
              (continuous_subtypeVal.comp continuous_fst))).measurable).pow_const _)
      rw [lintegral_lintegral_swap hjoint.aemeasurable,
        setLIntegral_sphericalRing_eq_lintegral_sphericalSurfaceLIntegral hn_pos x₀ hr₁.le r₂
          (hρ_meas.pow_const _)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr_mem ↦ ?_
      rw [sphericalSurfaceLIntegral_of_pos _ x₀ (hr₁.trans hr_mem.1),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hmul_le : ENNReal.ofReal (unitSphereArea n) ≤
        (∫⁻ x, ρ x ^ (n : ℝ)) * ENNReal.ofReal (Real.log (r₂ / r₁) ^ (n - 1)) :=
      (hswap ▸ hS_int).trans (mul_le_mul_left (setLIntegral_le_lintegral _ _) _)
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (unitSphereArea_nonneg n)]
    calc ENNReal.ofReal (unitSphereArea n) * ENNReal.ofReal ((Real.log (r₂ / r₁) ^ (n - 1))⁻¹)
        ≤ ((∫⁻ x, ρ x ^ (n : ℝ)) * ENNReal.ofReal (Real.log (r₂ / r₁) ^ (n - 1))) *
            ENNReal.ofReal ((Real.log (r₂ / r₁) ^ (n - 1))⁻¹) :=
          mul_le_mul_left hmul_le _
      _ = ∫⁻ x, ρ x ^ (n : ℝ) := by
          rw [mul_assoc, ← ENNReal.ofReal_mul hpow_pos.le, mul_inv_cancel₀ hpow_pos.ne',
            ENNReal.ofReal_one, mul_one]

/-- Real conformal modulus of a concentric spherical ring ($n \ge 2$, $0 < r_1 < r_2$). -/
theorem conformalModulus_sphericalRing {n : ℕ} (hn : 2 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) : conformalModulus n
      (connectingCurves (sphere x₀ r₁) (sphere x₀ r₂) (sphericalRing r₁ r₂ x₀)) =
      unitSphereArea n / Real.log (r₂ / r₁) ^ (n - 1) := by
  have hlog_pos : 0 < Real.log (r₂ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr hr)
  rw [conformalModulus_eq_toReal, conformalModulusExt_sphericalRing hn x₀ hr₁ hr,
    ENNReal.toReal_ofReal (div_nonneg (unitSphereArea_nonneg n) (pow_nonneg hlog_pos.le _))]

/-- Extended-real conformal modulus of the ball condenser
$\Gamma(\overline{B(x_0, r_1)}, S(x_0, r_2), B(x_0, r_2))$ in $\mathbb{R}^n$ ($n \ge 2$,
$0 < r_1 < r_2$). -/
theorem conformalModulusExt_ballCondenser {n : ℕ} (hn : 2 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    conformalModulusExt n (connectingCurves (closedBall x₀ r₁) (sphere x₀ r₂) (ball x₀ r₂)) =
      ENNReal.ofReal (unitSphereArea n / Real.log (r₂ / r₁) ^ (n - 1)) := by
  rw [← conformalModulusExt_sphericalRing hn x₀ hr₁ hr]
  exact le_antisymm
    (conformalModulusExt_le_of_minorized
      (curveFamilyMinorized_sphericalRing_entrance (Nat.zero_lt_two.trans_le hn) x₀ hr₁ hr))
    (conformalModulusExt_mono (connectingCurves_mono sphere_subset_closedBall Subset.rfl
      (by rw [sphericalRing_eq_ball_diff_closedBall]; exact sdiff_subset)))

/-- Real conformal modulus of the ball condenser ($n \ge 2$, $0 < r_1 < r_2$). -/
theorem conformalModulus_ballCondenser {n : ℕ} (hn : 2 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    conformalModulus n (connectingCurves (closedBall x₀ r₁) (sphere x₀ r₂) (ball x₀ r₂)) =
      unitSphereArea n / Real.log (r₂ / r₁) ^ (n - 1) := by
  have hlog_pos : 0 < Real.log (r₂ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr hr)
  rw [conformalModulus_eq_toReal, conformalModulusExt_ballCondenser hn x₀ hr₁ hr,
    ENNReal.toReal_ofReal (div_nonneg (unitSphereArea_nonneg n) (pow_nonneg hlog_pos.le _))]

/-- Extended-real conformal modulus of the punctured ball curve family
$\Gamma(\{x_0\}, S(x_0, r_2), B(x_0, r_2))$ in $\mathbb{R}^n$ ($n \ge 2$, $r_2 > 0$) is zero. -/
theorem conformalModulusExt_puncturedBall {n : ℕ} (hn : 2 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₂ : ℝ} (hr₂ : 0 < r₂) :
    conformalModulusExt n (connectingCurves {x₀} (sphere x₀ r₂) (ball x₀ r₂)) = 0 := by
  rw [← nonpos_iff_eq_zero]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  have hε_pos : (0 : ℝ) < ε := by exact_mod_cast hε
  let B : ℝ := max 1 (unitSphereArea n / ε + 1)
  have hB_pos : 0 < B := lt_max_of_lt_left zero_lt_one
  let r₁ : ℝ := r₂ * Real.exp (-B)
  have hr₁_pos : 0 < r₁ := mul_pos hr₂ (Real.exp_pos _)
  have hr₁_lt : r₁ < r₂ := mul_lt_of_lt_one_right hr₂ (Real.exp_lt_one_iff.mpr (by linarith))
  have hsub : connectingCurves {x₀} (sphere x₀ r₂) (ball x₀ r₂) ⊆
      connectingCurves (closedBall x₀ r₁) (sphere x₀ r₂) (ball x₀ r₂) :=
    connectingCurves_mono (singleton_subset_iff.mpr (mem_closedBall_self hr₁_pos.le))
      Subset.rfl Subset.rfl
  have hlog_eq : Real.log (r₂ / r₁) = B := by
    have hdiv : r₂ / r₁ = Real.exp B := by
      dsimp [r₁]; rw [div_mul_eq_div_div, div_self hr₂.ne', one_div, ← Real.exp_neg, neg_neg]
    rw [hdiv, Real.log_exp]
  calc conformalModulusExt n (connectingCurves {x₀} (sphere x₀ r₂) (ball x₀ r₂))
      ≤ conformalModulusExt n (connectingCurves (closedBall x₀ r₁) (sphere x₀ r₂) (ball x₀ r₂)) :=
        conformalModulusExt_mono hsub
    _ = ENNReal.ofReal (unitSphereArea n / B ^ (n - 1)) := by
        rw [conformalModulusExt_ballCondenser hn x₀ hr₁_pos hr₁_lt, hlog_eq]
    _ ≤ ε := by
        have hB_pow : B ≤ B ^ (n - 1) := le_self_pow₀ (le_max_left _ _) (by omega)
        have h1 : unitSphereArea n / B ^ (n - 1) ≤ unitSphereArea n / B :=
          div_le_div_of_nonneg_left (unitSphereArea_nonneg n) hB_pos hB_pow
        have h2 : unitSphereArea n / B ≤ (ε : ℝ) := by
          rw [div_le_iff₀ hB_pos]
          have hB_gt : unitSphereArea n / (ε : ℝ) < B :=
            lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
          linarith [(div_lt_iff₀ hε_pos).mp hB_gt]
        simpa [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal (h1.trans h2)

/-- Real conformal modulus of the punctured ball curve family
$\Gamma(\{x_0\}, S(x_0, r_2), B(x_0, r_2))$ in $\mathbb{R}^n$ ($n \ge 2$, $r_2 > 0$) is zero. -/
theorem conformalModulus_puncturedBall {n : ℕ} (hn : 2 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₂ : ℝ} (hr₂ : 0 < r₂) :
    conformalModulus n (connectingCurves {x₀} (sphere x₀ r₂) (ball x₀ r₂)) = 0 := by
  rw [conformalModulus_eq_toReal, conformalModulusExt_puncturedBall hn x₀ hr₂, ENNReal.toReal_zero]

end MeasureTheory
