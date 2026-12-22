/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.TwoEndsFurstenberg.TubeGeometry
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Planar Kakeya Tubes and Córdoba's $L^2$ Kakeya Maximal Inequality

This module develops planar unit directions, $1 \times \delta$ Kakeya tubes in
`EuclideanSpace ℝ (Fin 2)`, single-tube and transverse two-tube Lebesgue volume estimates, and
Córdoba's planar $L^2$ Kakeya maximal inequality under standard Lean axioms.

## Main declarations

* `MeasureTheory.unitVec2`, `MeasureTheory.perpVec2`, `MeasureTheory.planarKakeyaTube`,
  `MeasureTheory.planarKakeyaMaximal`.
* `MeasureTheory.volume_planarKakeyaTube_eq`, `MeasureTheory.volume_planarKakeyaTube_le`,
  `MeasureTheory.volume_inter_planarKakeyaTube_le`,
  `MeasureTheory.volume_inter_planarKakeyaTube_le_min`.
* `MeasureTheory.cordoba_kakeya_tubes_l2`, `MeasureTheory.cordoba_kakeya_indicator_bound`,
  `MeasureTheory.integrableOn_sq_planarKakeyaMaximal`, `MeasureTheory.cordoba_kakeya_maximal_l2_le`,
  `MeasureTheory.cordoba_kakeya_maximal_l2`,
  `MeasureTheory.planarKakeyaMaximal_indicator_closedBall_eq_one`.

## References and TeX correspondence

References: A. Córdoba, *Amer. J. Math.* **99** (1977), 1–22;
P. Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge Univ. Press, 2015, §22.1.

Corresponds to:
* `MeasureTheory.unitVec2`, `MeasureTheory.perpVec2`,
  `MeasureTheory.planarKakeyaTube`.
* `MeasureTheory.perpVec2_perpVec2`,
  `MeasureTheory.norm_unitVec2`, `MeasureTheory.norm_perpVec2`,
  `MeasureTheory.inner_self_perpVec2`, `MeasureTheory.inner_unitVec2`,
  `MeasureTheory.abs_inner_perpVec2_eq_dirSine`, `MeasureTheory.dirSine_unitVec2`,
  `MeasureTheory.norm_sub_unitVec2_eq`, `MeasureTheory.norm_sub_unitVec2_le`,
  `MeasureTheory.continuous_unitVec2`.
* `MeasureTheory.measurableSet_planarKakeyaTube`,
  `MeasureTheory.isCompact_planarKakeyaTube`, `MeasureTheory.volume_planarKakeyaTube_eq`,
  `MeasureTheory.volumeReal_planarKakeyaTube_eq`, `MeasureTheory.volume_planarKakeyaTube_le`,
  `MeasureTheory.volume_inter_planarKakeyaTube_le`,
  `MeasureTheory.volume_inter_planarKakeyaTube_le_min`.
* `MeasureTheory.planarKakeyaMaximal`.
* `MeasureTheory.cordoba_kakeya_tubes_l2`,
  `MeasureTheory.cordoba_kakeya_indicator_bound`.
* `MeasureTheory.integrableOn_sq_planarKakeyaMaximal`,
  `MeasureTheory.cordoba_kakeya_maximal_l2_le`, `MeasureTheory.cordoba_kakeya_maximal_l2`.
*
  `MeasureTheory.planarKakeyaMaximal_indicator_closedBall_eq_one`.
* Pablo Shmerkin, Han Yu, *On sets containing a unit distance in every direction*,
  arXiv:1912.01523 (2019) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal InnerProductSpace NNReal Topology
open EuclideanSpace Filter Metric Set

namespace MeasureTheory

section PlanarDirections

/-- The planar unit vector $(\cos\theta, \sin\theta)$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitVec2 (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- Function-level definitional unfolding of `MeasureTheory.unitVec2`. -/
theorem unitVec2_def : unitVec2 = fun θ : ℝ ↦ WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by rfl

@[simp, grind =] theorem unitVec2_ofLp_zero (θ : ℝ) : (unitVec2 θ).ofLp 0 = Real.cos θ := by rfl

@[simp, grind =] theorem unitVec2_ofLp_one (θ : ℝ) : (unitVec2 θ).ofLp 1 = Real.sin θ := by rfl

/-- The counterclockwise quarter-turn $(-v_1, v_0)$ of a planar vector $v \in \mathbb{R}^2$. -/
def perpVec2 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(v.ofLp 1), v.ofLp 0]

/-- Function-level definitional unfolding of `MeasureTheory.perpVec2`. -/
theorem perpVec2_def :
    perpVec2 = fun v : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![-(v.ofLp 1), v.ofLp 0] := by rfl

@[simp, grind =] theorem perpVec2_ofLp_zero (v : EuclideanSpace ℝ (Fin 2)) :
    (perpVec2 v).ofLp 0 = -(v.ofLp 1) := by rfl

@[simp, grind =] theorem perpVec2_ofLp_one (v : EuclideanSpace ℝ (Fin 2)) :
    (perpVec2 v).ofLp 1 = v.ofLp 0 := by rfl

@[simp] theorem perpVec2_zero : perpVec2 0 = 0 := by ext i; fin_cases i <;> simp [perpVec2]

@[simp] theorem perpVec2_perpVec2 (v : EuclideanSpace ℝ (Fin 2)) : perpVec2 (perpVec2 v) = -v := by
  ext i; fin_cases i <;> simp [perpVec2]

/-- `perpVec2` distributes over vector subtraction in $\mathbb{R}^2$. -/
theorem perpVec2_sub (v w : EuclideanSpace ℝ (Fin 2)) :
    perpVec2 (v - w) = perpVec2 v - perpVec2 w := by
  ext i; fin_cases i
  · simp [perpVec2]; ring
  · simp [perpVec2]

private lemma real_inner_fin2 (v w : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, w⟫_ℝ = v.ofLp 0 * w.ofLp 0 + v.ofLp 1 * w.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, real_inner_fin2]; ring

private lemma inner_sq_add_inner_perpVec2_sq (v w : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, w⟫_ℝ ^ 2 + ⟪v, perpVec2 w⟫_ℝ ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  rw [real_inner_fin2, real_inner_fin2, norm_sq_fin2, norm_sq_fin2,
    perpVec2_ofLp_zero, perpVec2_ofLp_one]; ring

/-- Every planar direction vector `unitVec2 θ` has Euclidean norm `1`. -/
@[simp] theorem norm_unitVec2 (θ : ℝ) : ‖unitVec2 θ‖ = 1 := by
  have hsq : ‖unitVec2 θ‖ ^ 2 = 1 := by
    rw [norm_sq_fin2, unitVec2_ofLp_zero, unitVec2_ofLp_one, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (unitVec2 θ)]

/-- The quarter-turn `perpVec2` preserves the Euclidean norm on $\mathbb{R}^2$. -/
@[simp] theorem norm_perpVec2 (v : EuclideanSpace ℝ (Fin 2)) : ‖perpVec2 v‖ = ‖v‖ := by
  have hsq : ‖perpVec2 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_fin2, norm_sq_fin2, perpVec2_ofLp_zero, perpVec2_ofLp_one]; ring
  nlinarith [norm_nonneg (perpVec2 v), norm_nonneg v]

/-- Every planar vector $v$ is orthogonal to `perpVec2 v`. -/
@[simp] theorem inner_self_perpVec2 (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, perpVec2 v⟫_ℝ = 0 := by
  rw [real_inner_fin2, perpVec2_ofLp_zero, perpVec2_ofLp_one]; ring

@[simp] theorem inner_perpVec2_self (v : EuclideanSpace ℝ (Fin 2)) : ⟪perpVec2 v, v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_self_perpVec2]

/-- The inner product of `unitVec2 θ₁` and `unitVec2 θ₂` equals $\cos(\theta_1 - \theta_2)$. -/
theorem inner_unitVec2 (θ₁ θ₂ : ℝ) : ⟪unitVec2 θ₁, unitVec2 θ₂⟫_ℝ = Real.cos (θ₁ - θ₂) := by
  rw [real_inner_fin2, unitVec2_ofLp_zero, unitVec2_ofLp_one, unitVec2_ofLp_zero,
    unitVec2_ofLp_one, Real.cos_sub]

/-- For unit vectors $s_1, s_2 \in \mathbb{R}^2$,
$|\langle s_1, \mathrm{perpVec2}(s_2) \rangle_{\mathbb{R}}| = \mathrm{dirSine}(s_1, s_2)$. -/
theorem abs_inner_perpVec2_eq_dirSine {s₁ s₂ : EuclideanSpace ℝ (Fin 2)}
    (hs₁ : ‖s₁‖ = 1) (hs₂ : ‖s₂‖ = 1) : |⟪s₁, perpVec2 s₂⟫_ℝ| = Metric.dirSine s₁ s₂ := by
  have hlag := inner_sq_add_inner_perpVec2_sq s₁ s₂; rw [hs₁, hs₂, one_pow, mul_one] at hlag
  rw [Metric.dirSine_of_norm_eq_one hs₁ hs₂, show 1 - ⟪s₁, s₂⟫_ℝ ^ 2 = ⟪s₁, perpVec2 s₂⟫_ℝ ^ 2 by
    linarith, Real.sqrt_sq_eq_abs]

/-- The projective sine between `unitVec2 θ₁` and `unitVec2 θ₂` is $|\sin(\theta_1 - \theta_2)|$. -/
theorem dirSine_unitVec2 (θ₁ θ₂ : ℝ) :
    Metric.dirSine (unitVec2 θ₁) (unitVec2 θ₂) = |Real.sin (θ₁ - θ₂)| := by
  rw [Metric.dirSine_of_norm_eq_one (norm_unitVec2 θ₁) (norm_unitVec2 θ₂), inner_unitVec2,
    show 1 - Real.cos (θ₁ - θ₂) ^ 2 = Real.sin (θ₁ - θ₂) ^ 2 by
      linarith [Real.cos_sq_add_sin_sq (θ₁ - θ₂)], Real.sqrt_sq_eq_abs]

/-- Chord-length identity: `‖unitVec2 θ₁ - unitVec2 θ₂‖ = 2 * |Real.sin ((θ₁ - θ₂) / 2)|`. -/
theorem norm_sub_unitVec2_eq (θ₁ θ₂ : ℝ) :
    ‖unitVec2 θ₁ - unitVec2 θ₂‖ = 2 * |Real.sin ((θ₁ - θ₂) / 2)| := by
  have hsq : ‖unitVec2 θ₁ - unitVec2 θ₂‖ ^ 2 = (2 * Real.sin ((θ₁ - θ₂) / 2)) ^ 2 := by
    rw [norm_sub_sq_real, norm_unitVec2, norm_unitVec2, inner_unitVec2]
    conv_lhs => rw [show θ₁ - θ₂ = 2 * ((θ₁ - θ₂) / 2) by ring, Real.cos_two_mul']
    linarith [Real.cos_sq_add_sin_sq ((θ₁ - θ₂) / 2)]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs, abs_mul]; norm_num

/-- Chord-to-arc Lipschitz bound: `‖unitVec2 θ₁ - unitVec2 θ₂‖ ≤ |θ₁ - θ₂|`. -/
theorem norm_sub_unitVec2_le (θ₁ θ₂ : ℝ) : ‖unitVec2 θ₁ - unitVec2 θ₂‖ ≤ |θ₁ - θ₂| := by
  rw [norm_sub_unitVec2_eq]; have hsin := @Real.abs_sin_le_abs ((θ₁ - θ₂) / 2)
  rw [abs_div, show |(2 : ℝ)| = 2 by norm_num] at hsin; linarith

/-- Continuity of the planar unit direction map `unitVec2`. -/
theorem continuous_unitVec2 : Continuous unitVec2 :=
  continuous_iff_continuousAt.mpr fun θ₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun {θ} hθ ↦ by
      rw [dist_eq_norm]; rw [Real.dist_eq] at hθ; exact (norm_sub_unitVec2_le θ θ₀).trans_lt hθ⟩

end PlanarDirections

section PlanarTubes

/-- The closed planar $1 \times \delta$ Kakeya tube centered at $x \in \mathbb{R}^2$ along $s$. -/
def planarKakeyaTube (δ : ℝ) (s x : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | |⟪y - x, s⟫_ℝ| ≤ 1 / 2 ∧ |⟪y - x, perpVec2 s⟫_ℝ| ≤ δ / 2}

/-- Definitional unfolding of `MeasureTheory.planarKakeyaTube`. -/
theorem planarKakeyaTube_def (δ : ℝ) (s x : EuclideanSpace ℝ (Fin 2)) :
    planarKakeyaTube δ s x = {y | |⟪y - x, s⟫_ℝ| ≤ 1 / 2 ∧ |⟪y - x, perpVec2 s⟫_ℝ| ≤ δ / 2} := by
  rfl

@[simp, grind =] theorem mem_planarKakeyaTube_iff {δ : ℝ} {s x y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ planarKakeyaTube δ s x ↔
      |⟪y - x, s⟫_ℝ| ≤ 1 / 2 ∧ |⟪y - x, perpVec2 s⟫_ℝ| ≤ δ / 2 := Iff.rfl

private lemma norm_sub_sq_le_of_mem_tube {δ : ℝ} {s x y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ planarKakeyaTube δ s x) : ‖y - x‖ ^ 2 * ‖s‖ ^ 2 ≤ (1 + δ ^ 2) / 4 := by
  have hlag := inner_sq_add_inner_perpVec2_sq (y - x) s
  nlinarith [hy.1, hy.2, sq_abs ⟪y - x, s⟫_ℝ, abs_nonneg ⟪y - x, s⟫_ℝ,
    sq_abs ⟪y - x, perpVec2 s⟫_ℝ, abs_nonneg ⟪y - x, perpVec2 s⟫_ℝ]

/-- Every `planarKakeyaTube` is a closed subset of $\mathbb{R}^2$. -/
theorem isClosed_planarKakeyaTube (δ : ℝ) (s x : EuclideanSpace ℝ (Fin 2)) :
    IsClosed (planarKakeyaTube δ s x) := by
  have hc₁ : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ |⟪y - x, s⟫_ℝ| :=
    continuous_abs.comp ((continuous_id.sub continuous_const).inner continuous_const)
  have hc₂ : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ |⟪y - x, perpVec2 s⟫_ℝ| :=
    continuous_abs.comp ((continuous_id.sub continuous_const).inner continuous_const)
  exact (isClosed_le hc₁ continuous_const).inter (isClosed_le hc₂ continuous_const)

/-- Every `planarKakeyaTube` is Borel measurable in $\mathbb{R}^2$. -/
theorem measurableSet_planarKakeyaTube (δ : ℝ) (s x : EuclideanSpace ℝ (Fin 2)) :
    MeasurableSet (planarKakeyaTube δ s x) := (isClosed_planarKakeyaTube δ s x).measurableSet

/-- For any nonzero direction $s \neq 0$, `planarKakeyaTube δ s x` is compact in $\mathbb{R}^2$. -/
theorem isCompact_planarKakeyaTube {s : EuclideanSpace ℝ (Fin 2)} (hs : s ≠ 0)
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : IsCompact (planarKakeyaTube δ s x) := by
  rcases lt_or_ge δ 0 with hδ | hδ
  · convert isCompact_empty; ext y
    simp only [mem_planarKakeyaTube_iff, mem_empty_iff_false, iff_false, not_and]
    intro _ hp; linarith [abs_nonneg ⟪y - x, perpVec2 s⟫_ℝ]
  · refine Metric.isCompact_of_isClosed_isBounded (isClosed_planarKakeyaTube δ s x) ?_
    have hs_pos : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs)
    refine (isBounded_iff_subset_closedBall x).mpr ⟨√((1 + δ ^ 2) / ‖s‖ ^ 2), fun y hy ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hs_pos).mpr
      (by linarith [norm_sub_sq_le_of_mem_tube hy, sq_nonneg δ]))

private noncomputable def frameEquiv {s : EuclideanSpace ℝ (Fin 2)} (hs : ‖s‖ = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun y := WithLp.toLp 2 ![⟪y, s⟫_ℝ, ⟪y, perpVec2 s⟫_ℝ]
  map_add' y₁ y₂ := by ext i; fin_cases i <;> simp [inner_add_left]
  map_smul' c y := by ext i; fin_cases i <;> simp [real_inner_smul_left]
  invFun z := z.ofLp 0 • s + z.ofLp 1 • perpVec2 s
  left_inv y := by
    have hs_sq : s.ofLp 0 ^ 2 + s.ofLp 1 ^ 2 = 1 := by
      have h := norm_sq_fin2 s; rw [hs, one_pow] at h; exact h.symm
    ext i; fin_cases i
    · simp [real_inner_fin2]; linear_combination y.ofLp 0 * hs_sq
    · simp [real_inner_fin2]; linear_combination y.ofLp 1 * hs_sq
  right_inv z := by
    have hp : ‖perpVec2 s‖ = 1 := by rw [norm_perpVec2, hs]
    ext i; fin_cases i <;> simp [inner_add_left, real_inner_smul_left, hs, hp]
  norm_map' y := by
    change ‖WithLp.toLp 2 ![⟪y, s⟫_ℝ, ⟪y, perpVec2 s⟫_ℝ]‖ = ‖y‖
    have hsq : ‖WithLp.toLp 2 ![⟪y, s⟫_ℝ, ⟪y, perpVec2 s⟫_ℝ]‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [norm_sq_fin2]; simpa [hs] using inner_sq_add_inner_perpVec2_sq y s
    nlinarith [norm_nonneg (WithLp.toLp 2 ![⟪y, s⟫_ℝ, ⟪y, perpVec2 s⟫_ℝ]), norm_nonneg y]

private lemma volume_frame_rect {s : EuclideanSpace ℝ (Fin 2)} (hs : ‖s‖ = 1)
    (x : EuclideanSpace ℝ (Fin 2)) (a₁ b₁ a₂ b₂ : ℝ) :
    volume {y : EuclideanSpace ℝ (Fin 2) |
        ⟪y - x, s⟫_ℝ ∈ Set.Icc a₁ b₁ ∧ ⟪y - x, perpVec2 s⟫_ℝ ∈ Set.Icc a₂ b₂} =
      ENNReal.ofReal (b₁ - a₁) * ENNReal.ofReal (b₂ - a₂) := by
  have hmp₁ : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have hmp₂ : MeasurePreserving (fun y ↦ frameEquiv hs (y - x)) volume volume :=
    (frameEquiv hs).measurePreserving.comp (measurePreserving_sub_right volume x)
  let R : Set (Fin 2 → ℝ) := Set.univ.pi ![Set.Icc a₁ b₁, Set.Icc a₂ b₂]
  have hR : MeasurableSet R :=
    MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Icc
  have hpre : ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ∘ fun y ↦ frameEquiv hs (y - x)) ⁻¹' R =
      {y | ⟪y - x, s⟫_ℝ ∈ Set.Icc a₁ b₁ ∧ ⟪y - x, perpVec2 s⟫_ℝ ∈ Set.Icc a₂ b₂} := by
    ext y; simp only [Set.mem_preimage, Function.comp_apply, R, Set.mem_univ_pi,
      Fin.forall_fin_two, Set.mem_ofPred_eq]; rfl
  rw [← hpre, (hmp₁.comp hmp₂).measure_preimage hR.nullMeasurableSet, volume_pi, Measure.pi_pi,
    Fin.prod_univ_two]; simp [Real.volume_Icc]

/-- Exact Lebesgue volume of a planar $1 \times \delta$ Kakeya tube along a unit direction $s$. -/
theorem volume_planarKakeyaTube_eq {s : EuclideanSpace ℝ (Fin 2)} (hs : ‖s‖ = 1)
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    volume (planarKakeyaTube δ s x) = ENNReal.ofReal δ := by
  have heq : planarKakeyaTube δ s x = {y | ⟪y - x, s⟫_ℝ ∈ Set.Icc (-(1 / 2)) (1 / 2) ∧
      ⟪y - x, perpVec2 s⟫_ℝ ∈ Set.Icc (-(δ / 2)) (δ / 2)} := by
    ext y; simp [planarKakeyaTube, abs_le]
  rw [heq, volume_frame_rect hs x (-(1 / 2)) (1 / 2) (-(δ / 2)) (δ / 2),
    show (1 / 2 : ℝ) - -(1 / 2) = 1 by ring, show δ / 2 - -(δ / 2) = δ by ring,
    ENNReal.ofReal_one, one_mul]

/-- Real-valued Lebesgue volume of a planar $1 \times \delta$ Kakeya tube for $\delta \ge 0$. -/
theorem volumeReal_planarKakeyaTube_eq {s : EuclideanSpace ℝ (Fin 2)} (hs : ‖s‖ = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (x : EuclideanSpace ℝ (Fin 2)) :
    volume.real (planarKakeyaTube δ s x) = δ := by
  rw [Measure.real, volume_planarKakeyaTube_eq hs δ x, ENNReal.toReal_ofReal hδ]

/-- Single-tube Lebesgue volume upper bound along a unit direction $s$. -/
theorem volume_planarKakeyaTube_le {s : EuclideanSpace ℝ (Fin 2)} (hs : ‖s‖ = 1)
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    volume (planarKakeyaTube δ s x) ≤ ENNReal.ofReal δ := (volume_planarKakeyaTube_eq hs δ x).le

/-- Transverse two-tube intersection volume bound $2\delta^2 / \mathrm{dirSine}(s_1, s_2)$. -/
theorem volume_inter_planarKakeyaTube_le {s₁ s₂ : EuclideanSpace ℝ (Fin 2)}
    (hs₁ : ‖s₁‖ = 1) (hs₂ : ‖s₂‖ = 1) {δ : ℝ} (hδ : 0 < δ)
    (hsin : 0 < Metric.dirSine s₁ s₂) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    volume (planarKakeyaTube δ s₁ x₁ ∩ planarKakeyaTube δ s₂ x₂) ≤
      ENNReal.ofReal (2 * δ ^ 2 / Metric.dirSine s₁ s₂) := by
  set a : ℝ := ⟪s₁, perpVec2 s₂⟫_ℝ; set b : ℝ := ⟪perpVec2 s₁, perpVec2 s₂⟫_ℝ
  set c : ℝ := ⟪x₁ - x₂, perpVec2 s₂⟫_ℝ
  have ha_abs : |a| = Metric.dirSine s₁ s₂ := abs_inner_perpVec2_eq_dirSine hs₁ hs₂
  have ha_ne : a ≠ 0 := abs_ne_zero.mp (ha_abs.trans_ne hsin.ne')
  have hb_le : |b| ≤ 1 := by
    simpa [norm_perpVec2, hs₁, hs₂] using abs_real_inner_le_norm (perpVec2 s₁) (perpVec2 s₂)
  set u₀ : ℝ := -c / a; set r : ℝ := δ / Metric.dirSine s₁ s₂
  have hr_pos : 0 < r := div_pos hδ hsin
  have hsub : planarKakeyaTube δ s₁ x₁ ∩ planarKakeyaTube δ s₂ x₂ ⊆
      {y | ⟪y - x₁, s₁⟫_ℝ ∈ Set.Icc (u₀ - r) (u₀ + r) ∧
        ⟪y - x₁, perpVec2 s₁⟫_ℝ ∈ Set.Icc (-(δ / 2)) (δ / 2)} := fun y ⟨hy₁, hy₂⟩ ↦ by
    refine ⟨?_, abs_le.mp hy₁.2⟩
    set u : ℝ := ⟪y - x₁, s₁⟫_ℝ; set v : ℝ := ⟪y - x₁, perpVec2 s₁⟫_ℝ
    have hyx₁ : y - x₁ = u • s₁ + v • perpVec2 s₁ := by
      simpa [frameEquiv] using ((frameEquiv hs₁).left_inv (y - x₁)).symm
    have hdecomp : ⟪y - x₂, perpVec2 s₂⟫_ℝ = a * u + b * v + c := by
      rw [show y - x₂ = (y - x₁) + (x₁ - x₂) by abel, hyx₁, inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left]; ring
    have hbv : |b * v| ≤ δ / 2 := by
      rw [abs_mul]; exact (mul_le_mul hb_le hy₁.2 (abs_nonneg v) zero_le_one).trans_eq (one_mul _)
    have htri : |a * u + c| ≤ |a * u + b * v + c| + |b * v| := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        abs_sub (a * u + b * v + c) (b * v)
    have hu_dist : |u - u₀| ≤ r := by
      rw [show u - u₀ = (a * u + c) / a by simp only [u₀]; field_simp [ha_ne]; ring,
        abs_div, ha_abs]
      exact div_le_div_of_nonneg_right (by linarith [hdecomp ▸ hy₂.2]) hsin.le
    exact abs_sub_le_iff.mp hu_dist |> fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
  calc volume (planarKakeyaTube δ s₁ x₁ ∩ planarKakeyaTube δ s₂ x₂)
      ≤ ENNReal.ofReal ((u₀ + r) - (u₀ - r)) * ENNReal.ofReal (δ / 2 - -(δ / 2)) :=
        (measure_mono hsub).trans_eq (volume_frame_rect hs₁ x₁ _ _ _ _)
    _ = ENNReal.ofReal (2 * δ ^ 2 / Metric.dirSine s₁ s₂) := by
        rw [show (u₀ + r) - (u₀ - r) = 2 * r by ring, show δ / 2 - -(δ / 2) = δ by ring,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * r)]
        congr 1; simp only [r]; ring

/-- Combined two-tube intersection volume bound
$\min(\delta, 2\delta^2 / \mathrm{dirSine}(s_1, s_2))$ for transverse planar unit directions. -/
theorem volume_inter_planarKakeyaTube_le_min {s₁ s₂ : EuclideanSpace ℝ (Fin 2)}
    (hs₁ : ‖s₁‖ = 1) (hs₂ : ‖s₂‖ = 1) {δ : ℝ} (hδ : 0 < δ)
    (hsin : 0 < Metric.dirSine s₁ s₂) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    volume (planarKakeyaTube δ s₁ x₁ ∩ planarKakeyaTube δ s₂ x₂) ≤
      ENNReal.ofReal (min δ (2 * δ ^ 2 / Metric.dirSine s₁ s₂)) := by
  rw [ENNReal.ofReal_min]
  exact le_min ((measure_mono Set.inter_subset_left).trans (volume_planarKakeyaTube_le hs₁ δ x₁))
    (volume_inter_planarKakeyaTube_le hs₁ hs₂ hδ hsin x₁ x₂)

end PlanarTubes

section CordobaDiscrete

private lemma integrable_sum_finset {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) {g : β → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun y ↦ ∑ i ∈ s, g i y) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) {g : β → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ y, (∑ i ∈ s, g i y) ∂μ = ∑ i ∈ s, ∫ y, g i y ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma half_abs_le_abs_sin {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    (1 / 2) * |x| ≤ |Real.sin x| := by
  have h0 : 0 ≤ |x| := abs_nonneg x
  have hpi : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
    rw [div_le_div_iff₀ zero_lt_two Real.pi_pos]; linarith [Real.pi_lt_four]
  have hnn := Real.sin_nonneg_of_nonneg_of_le_pi h0 (hx.trans (by linarith [Real.pi_pos]))
  have habs : |Real.sin x| = |Real.sin (|x|)| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.sin_neg, abs_neg]
  rw [habs, abs_of_nonneg hnn]
  exact (mul_le_mul_of_nonneg_right hpi h0).trans (Real.mul_le_sin h0 hx)

private lemma log_two_div_gt_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    1 < Real.log (2 / δ) ∧ Real.log 2 ≤ (1 / 2) * Real.log (2 / δ) := by
  have h4 : (4 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hlog4 : 2 * Real.log 2 ≤ Real.log (2 / δ) :=
    (show Real.log (4 : ℝ) = 2 * Real.log 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num) ▸
      Real.log_le_log (by norm_num) h4
  have hl2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  exact ⟨by linarith, by linarith⟩

private lemma inv_le_log_sub_log {k : ℕ} (hk : 2 ≤ k) :
    1 / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := (Nat.cast_sub (by omega)).trans (by simp)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    rw [hk1_eq]; exact sub_pos.mpr (by exact_mod_cast (by omega : 1 < k))
  have hdiv : ((k - 1 : ℕ) : ℝ) / (k : ℝ) = -(1 / (k : ℝ)) + 1 := by
    rw [hk1_eq]; field_simp [hk_pos.ne']; ring
  have hlog := Real.log_le_log (div_pos hk1_pos hk_pos)
    (hdiv ▸ Real.add_one_le_exp (-(1 / (k : ℝ))))
  rw [Real.log_exp, Real.log_div hk1_pos.ne' hk_pos.ne'] at hlog; linarith

private lemma sum_inv_Ico_le_log : ∀ {n : ℕ}, 1 ≤ n →
    ∑ k ∈ Finset.Ico 2 (n + 1), (1 / (k : ℝ)) ≤ Real.log (n : ℝ)
  | 1, _ => by simp [Real.log_one]
  | n + 2, _ => by
    rw [Finset.sum_Ico_succ_top (by omega)]
    have hsub := inv_le_log_sub_log (by omega : 2 ≤ n + 2)
    rw [show n + 2 - 1 = n + 1 by omega] at hsub
    linarith [sum_inv_Ico_le_log (by omega : 1 ≤ n + 1)]

private lemma sq_sub_eq_of_decide {a b : ℝ} (h : decide (0 ≤ a) = decide (0 ≤ b)) :
    (a - b) ^ 2 = (|a| - |b|) ^ 2 := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
  · simp [ha, hb] at h
  · simp [ha, hb] at h
  · rw [abs_of_neg (not_le.mp ha), abs_of_neg (not_le.mp hb)]; ring

private lemma sum_volumeReal_inter_le {ι : Type*} [Fintype ι] {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) {s : ι → EuclideanSpace ℝ (Fin 2)} (hs : ∀ j, ‖s j‖ = 1)
    (hsep : ∀ j₁ j₂, j₁ ≠ j₂ → δ / 2 ≤ ‖s j₁ - s j₂‖) (x : ι → EuclideanSpace ℝ (Fin 2)) (i : ι) :
    ∑ j : ι, volume.real (planarKakeyaTube δ (s i) (x i) ∩ planarKakeyaTube δ (s j) (x j)) ≤
      64 * δ * Real.log (2 / δ) := by
  classical
  set h : ℝ := δ / 2; have hh : 0 < h := half_pos hδ0
  let w : ι → EuclideanSpace ℝ (Fin 2) := fun j ↦ frameEquiv (hs i) (s j)
  let F : ι → ℝ := fun j ↦
    volume.real (planarKakeyaTube δ (s i) (x i) ∩ planarKakeyaTube δ (s j) (x j))
  have hw_norm : ∀ j, ‖w j‖ = 1 := fun j ↦ ((frameEquiv (hs i)).norm_map (s j)).trans (hs j)
  have hw1_le : ∀ j, |(w j).ofLp 1| ≤ 1 := fun j ↦ by
    have hsq := norm_sq_fin2 (w j); rw [hw_norm j, one_pow] at hsq
    nlinarith [sq_nonneg ((w j).ofLp 0), sq_abs ((w j).ofLp 1), abs_nonneg ((w j).ofLp 1)]
  let t : ι → ℝ := fun j ↦ Real.arcsin |(w j).ofLp 1|
  have ht0 : ∀ j, 0 ≤ t j := fun _ ↦ Real.arcsin_nonneg.mpr (abs_nonneg _)
  have ht1 : ∀ j, t j ≤ Real.pi / 2 := fun _ ↦ Real.arcsin_le_pi_div_two _
  have hsin_t : ∀ j, Real.sin (t j) = |(w j).ofLp 1| := fun j ↦
    Real.sin_arcsin (by linarith [abs_nonneg ((w j).ofLp 1)]) (hw1_le j)
  have hcos_t : ∀ j, Real.cos (t j) = |(w j).ofLp 0| := fun j ↦ by
    have hsq := norm_sq_fin2 (w j); rw [hw_norm j, one_pow] at hsq
    rw [Real.cos_arcsin, sq_abs, show 1 - (w j).ofLp 1 ^ 2 = (w j).ofLp 0 ^ 2 by linarith,
      Real.sqrt_sq_eq_abs]
  let b : ι → (Bool × Bool) × ℕ := fun j ↦
    ((decide (0 ≤ (w j).ofLp 0), decide (0 ≤ (w j).ofLp 1)), ⌊t j / h⌋₊)
  have hb_lo : ∀ j, ((b j).2 : ℝ) * h ≤ t j := fun j ↦
    (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (ht0 j) hh.le))
  have hinj : Function.Injective b := fun j₁ j₂ hbeq ↦ by
    by_contra hne
    have hbk : ⌊t j₁ / h⌋₊ = ⌊t j₂ / h⌋₊ := congrArg Prod.snd hbeq
    have hw_sep : h ≤ ‖w j₁ - w j₂‖ := by simpa [w, ← map_sub] using hsep j₁ j₂ hne
    have hw_sq : ‖w j₁ - w j₂‖ ^ 2 = ‖unitVec2 (t j₁) - unitVec2 (t j₂)‖ ^ 2 := by
      rw [norm_sq_fin2, norm_sq_fin2]
      simp only [PiLp.sub_apply, unitVec2_ofLp_zero, unitVec2_ofLp_one, hcos_t, hsin_t,
        sq_sub_eq_of_decide (congrArg (Prod.fst ∘ Prod.fst) hbeq),
        sq_sub_eq_of_decide (congrArg (Prod.snd ∘ Prod.fst) hbeq)]
    have hn : ‖w j₁ - w j₂‖ = ‖unitVec2 (t j₁) - unitVec2 (t j₂)‖ := by
      nlinarith [norm_nonneg (w j₁ - w j₂), norm_nonneg (unitVec2 (t j₁) - unitVec2 (t j₂))]
    have hdiff : h ≤ |t j₁ - t j₂| := hw_sep.trans (hn.trans_le (norm_sub_unitVec2_le _ _))
    have hlo₁ := hb_lo j₁; have hlo₂ := hb_lo j₂
    have hhi₁ : t j₁ < ((⌊t j₁ / h⌋₊ : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
    have hhi₂ : t j₂ < ((⌊t j₂ / h⌋₊ : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
    dsimp only [b] at hlo₁ hlo₂; rw [hbk] at hlo₁ hhi₁
    rcases le_total (t j₁) (t j₂) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hdiff; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdiff; linarith
  set M : ℕ := ⌊4 / δ⌋₊
  have hM2 : 2 ≤ M :=
    Nat.le_floor (by rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, le_div_iff₀ hδ0]; linarith)
  let Bset : Finset ((Bool × Bool) × ℕ) := Finset.univ ×ˢ Finset.range (M + 1)
  have hb_mem : Finset.univ.image b ⊆ Bset := Finset.image_subset_iff.mpr fun j _ ↦ by
    rw [Finset.mem_product]; refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have hpi : t j ≤ 2 := (ht1 j).trans (by linarith [Real.pi_lt_four])
    exact Nat.floor_mono ((show t j / h = 2 * t j / δ by simp only [h]; ring).trans_le
      (div_le_div_of_nonneg_right (by linarith) hδ0.le))
  let g : ℕ → ℝ := fun k ↦ if k < 2 then δ else 8 * δ / (k : ℝ)
  have hFg : ∀ j, F j ≤ g (b j).2 := fun j ↦ by
    dsimp only [g]; split_ifs with hk
    · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((measure_mono Set.inter_subset_left).trans (volume_planarKakeyaTube_le (hs i) δ (x i)))
      ).trans_eq (ENNReal.toReal_ofReal hδ0.le)
    · push Not at hk
      have hbj_pos : (0 : ℝ) < (b j).2 := by exact_mod_cast (by omega : 0 < (b j).2)
      have htj_pos : 0 < t j := (mul_pos hbj_pos hh).trans_le (hb_lo j)
      have hpi : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
        rw [div_le_div_iff₀ zero_lt_two Real.pi_pos]; linarith [Real.pi_lt_four]
      have hhalf : (1 / 2) * t j ≤ Metric.dirSine (s i) (s j) := by
        have hsin_eq : |(w j).ofLp 1| = Metric.dirSine (s i) (s j) := by
          change |⟪s j, perpVec2 (s i)⟫_ℝ| = Metric.dirSine (s i) (s j)
          rw [abs_inner_perpVec2_eq_dirSine (hs j) (hs i), Metric.dirSine_comm]
        rw [← hsin_eq, ← hsin_t j]
        exact (mul_le_mul_of_nonneg_right hpi (ht0 j)).trans (Real.mul_le_sin (ht0 j) (ht1 j))
      have hsin_pos : 0 < Metric.dirSine (s i) (s j) :=
        (mul_pos (by norm_num) htj_pos).trans_le hhalf
      have hvol := (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (volume_inter_planarKakeyaTube_le (hs i) (hs j) hδ0 hsin_pos (x i) (x j))).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
      have hbound : 2 * δ ^ 2 / Metric.dirSine (s i) (s j) ≤ 8 * δ * h / t j :=
        (div_le_div_of_nonneg_left (by positivity) (mul_pos (by norm_num) htj_pos) hhalf).trans_eq
          (by simp only [h]; field_simp [htj_pos.ne']; ring)
      exact (hvol.trans hbound).trans <|
        (div_le_div_of_nonneg_left (by positivity) (mul_pos hbj_pos hh) (hb_lo j)).trans_eq
          (by field_simp [hh.ne'])
  have hsum_le : ∑ j : ι, F j ≤ 4 * ∑ k ∈ Finset.range (M + 1), g k := by
    calc ∑ j : ι, F j ≤ ∑ j : ι, g (b j).2 := Finset.sum_le_sum fun j _ ↦ hFg j
      _ = ∑ p ∈ Finset.univ.image b, g p.2 :=
          (Finset.sum_image (f := fun p ↦ g p.2) fun _ _ _ _ h ↦ hinj h).symm
      _ ≤ ∑ p ∈ Bset, g p.2 := Finset.sum_le_sum_of_subset_of_nonneg hb_mem
          fun _ _ _ ↦ by dsimp only [g]; split_ifs <;> positivity
      _ = 4 * ∑ k ∈ Finset.range (M + 1), g k := by
          rw [Finset.sum_product]; simp only [Finset.sum_const, Finset.card_univ,
            Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]; push_cast; ring
  have hsplit := (Finset.sum_range_add_sum_Ico g (by omega : 2 ≤ M + 1)).symm
  have hr2 : ∑ k ∈ Finset.range 2, g k = 2 * δ := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [g, zero_lt_two, one_lt_two, ↓reduceIte]; ring
  have hIco : ∑ k ∈ Finset.Ico 2 (M + 1), g k ≤ 8 * δ * Real.log (M : ℝ) := by
    have heq : ∑ k ∈ Finset.Ico 2 (M + 1), g k =
        8 * δ * ∑ k ∈ Finset.Ico 2 (M + 1), (1 / (k : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [g, not_lt.mpr (Finset.mem_Ico.mp hk).1, ↓reduceIte]; ring
    rw [heq]; exact mul_le_mul_of_nonneg_left (sum_inv_Ico_le_log (by omega)) (by positivity)
  have hlogM : Real.log (M : ℝ) ≤ (3 / 2) * Real.log (2 / δ) := by
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < M))
      ((Nat.floor_le (by positivity : 0 ≤ 4 / δ)).trans_eq (by ring : 4 / δ = 2 * (2 / δ)))
    rw [Real.log_mul two_ne_zero (by positivity)] at h1; linarith [(log_two_div_gt_one hδ0 hδ1).2]
  nlinarith [(log_two_div_gt_one hδ0 hδ1).1]

private lemma aestronglyMeasurable_abs_of_memLp {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : MemLp f 2 volume) : AEStronglyMeasurable (fun y ↦ |f y|) volume := by
  simpa only [Real.norm_eq_abs] using hf.aestronglyMeasurable.norm

private lemma integrableOn_abs_of_memLp_two {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : MemLp f 2 volume) {S : Set (EuclideanSpace ℝ (Fin 2))} (hSv : volume S ≠ ⊤) :
    IntegrableOn (fun y ↦ |f y|) S volume := by
  have hdom : IntegrableOn (fun y ↦ (1 / 2 : ℝ) * f y ^ 2 + 1 / 2) S volume :=
    Integrable.add (hf.integrable_sq.integrableOn.const_mul (1 / 2))
      (integrableOn_const (C := (1 / 2 : ℝ)) (hs := hSv))
  refine hdom.mono' (aestronglyMeasurable_abs_of_memLp hf).restrict
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]; nlinarith [sq_nonneg (|f y| - 1), sq_abs (f y)]

/-- **Córdoba's discrete finite-tube $L^2$ inequality.** For $0 < \delta \le 1 / 2$,
$(\delta / 2)$-separated unit directions $s_i \in \mathbb{R}^2$, centers $x_i \in \mathbb{R}^2$,
and $f \in L^2(\mathbb{R}^2)$,
$\sum_i (\int_{T_\delta(s_i, x_i)} |f|)^2 \le 64\delta \log(2 / \delta) \int_{\mathbb{R}^2} f^2$.
-/
theorem cordoba_kakeya_tubes_l2 {ι : Type*} [Fintype ι] {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) {s : ι → EuclideanSpace ℝ (Fin 2)} (hs : ∀ i, ‖s i‖ = 1)
    (hsep : ∀ i j, i ≠ j → δ / 2 ≤ ‖s i - s j‖) (x : ι → EuclideanSpace ℝ (Fin 2))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : MemLp f 2 volume) :
    ∑ i, (∫ y in planarKakeyaTube δ (s i) (x i), |f y|) ^ 2 ≤
      64 * δ * Real.log (2 / δ) * ∫ y, f y ^ 2 := by
  let T : ι → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦ planarKakeyaTube δ (s i) (x i)
  have hTm : ∀ i, MeasurableSet (T i) := fun i ↦ measurableSet_planarKakeyaTube δ (s i) (x i)
  have hTv : ∀ i, volume (T i) ≠ ⊤ := fun i ↦
    ((volume_planarKakeyaTube_le (hs i) δ (x i)).trans_lt ENNReal.ofReal_lt_top).ne
  let a : ι → ℝ := fun i ↦ ∫ y in T i, |f y|
  set S : ℝ := ∑ i, a i ^ 2; set B : ℝ := 64 * δ * Real.log (2 / δ)
  have hB_pos : 0 < B := by have hl := (log_two_div_gt_one hδ0 hδ1).1; positivity
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ∑ i, (T i).indicator (fun _ ↦ a i) y
  have h_ind : ∀ i, (fun y ↦ |f y| * (T i).indicator (fun _ ↦ a i) y) =
      (T i).indicator (fun y ↦ a i * |f y|) := fun i ↦ by
    ext y; by_cases hy : y ∈ T i <;> simp [hy, mul_comm]
  have hfG_int : ∀ i, Integrable (fun y ↦ |f y| * (T i).indicator (fun _ ↦ a i) y) volume :=
    fun i ↦ by rw [h_ind i, integrable_indicator_iff (hTm i)]; exact
      (integrableOn_abs_of_memLp_two hf (hTv i)).const_mul (a i)
  have hFG : (fun y ↦ |f y| * G y) = fun y ↦ ∑ i, |f y| * (T i).indicator (fun _ ↦ a i) y := by
    ext y; simp [G, Finset.mul_sum]
  have hS_eq : S = ∫ y, |f y| * G y := by
    rw [hFG, integral_sum_finset Finset.univ fun i _ ↦ hfG_int i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h_ind i, integral_indicator (hTm i), integral_const_mul]; ring
  have h_pair : ∀ i j,
      (fun y ↦ (T i).indicator (fun _ ↦ a i) y * (T j).indicator (fun _ ↦ a j) y) =
        (T i ∩ T j).indicator (fun _ ↦ a i * a j) := fun i j ↦ by
    ext y; by_cases hi : y ∈ T i <;> by_cases hj : y ∈ T j <;> simp [hi, hj]
  have hG2_pair : ∀ i j, Integrable
      (fun y ↦ (T i).indicator (fun _ ↦ a i) y * (T j).indicator (fun _ ↦ a j) y) volume :=
    fun i j ↦ by
      rw [h_pair i j, integrable_indicator_iff ((hTm i).inter (hTm j))]
      exact integrableOn_const (C := a i * a j)
        (hs := ((measure_mono Set.inter_subset_left).trans_lt (hTv i).lt_top).ne)
  have hG2_eq : (fun y ↦ G y ^ 2) = fun y ↦ ∑ i, ∑ j,
      (T i).indicator (fun _ ↦ a i) y * (T j).indicator (fun _ ↦ a j) y := by
    ext y; simp only [G, sq, Finset.sum_mul_sum]
  have hG2_int : Integrable (fun y ↦ G y ^ 2) volume := by
    rw [hG2_eq]
    exact integrable_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦ hG2_pair i j
  have hG2_le : ∫ y, G y ^ 2 ≤ B * S := by
    rw [hG2_eq, integral_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦ hG2_pair i j]
    calc ∑ i, ∫ y, ∑ j, (T i).indicator (fun _ ↦ a i) y * (T j).indicator (fun _ ↦ a j) y
        = ∑ i, ∑ j, a i * a j * volume.real (T i ∩ T j) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [integral_sum_finset _ fun j _ ↦ hG2_pair i j]
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [h_pair i j, integral_indicator ((hTm i).inter (hTm j)), setIntegral_const,
                smul_eq_mul, mul_comm]
      _ ≤ ∑ i, ∑ j, ((a i ^ 2 + a j ^ 2) / 2) * volume.real (T i ∩ T j) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (a i - a j)]) ENNReal.toReal_nonneg
      _ = ∑ i, a i ^ 2 * ∑ j, volume.real (T i ∩ T j) := by
          have hsymm : ∑ i, ∑ j, a j ^ 2 * volume.real (T i ∩ T j) =
              ∑ i, ∑ j, a i ^ 2 * volume.real (T i ∩ T j) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [inter_comm]
          have hlin : ∑ i, ∑ j, ((a i ^ 2 + a j ^ 2) / 2) * volume.real (T i ∩ T j) =
              (1 / 2) * (∑ i, ∑ j, a i ^ 2 * volume.real (T i ∩ T j)) +
              (1 / 2) * (∑ i, ∑ j, a j ^ 2 * volume.real (T i ∩ T j)) := by
            simp_rw [add_div, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hlin, hsymm]; simp_rw [← Finset.mul_sum]; ring
      _ ≤ ∑ i, a i ^ 2 * B := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (sum_volumeReal_inter_le hδ0 hδ1 hs hsep x i) (sq_nonneg _)
      _ = B * S := by rw [← Finset.sum_mul, mul_comm]
  have hfG_tot : Integrable (fun y ↦ |f y| * G y) volume := by
    rw [hFG]; exact integrable_sum_finset _ fun i _ ↦ hfG_int i
  have hrhs_int : Integrable (fun y ↦ B * f y ^ 2 + B⁻¹ * G y ^ 2) volume :=
    (hf.integrable_sq.const_mul B).add (hG2_int.const_mul B⁻¹)
  have hmono := integral_mono (hfG_tot.const_mul 2) hrhs_int fun y ↦ by
    dsimp only
    have hexp : B * (|f y| - B⁻¹ * G y) ^ 2 =
        B * |f y| ^ 2 - 2 * (|f y| * G y) + B⁻¹ * G y ^ 2 := by field_simp [hB_pos.ne']; ring
    rw [sq_abs] at hexp; linarith [mul_nonneg hB_pos.le (sq_nonneg (|f y| - B⁻¹ * G y))]
  rw [integral_const_mul, ← hS_eq, integral_add (hf.integrable_sq.const_mul B)
    (hG2_int.const_mul B⁻¹), integral_const_mul, integral_const_mul] at hmono
  linarith [(mul_le_mul_of_nonneg_left hG2_le (inv_nonneg.mpr hB_pos.le)).trans_eq
    (inv_mul_cancel_left₀ hB_pos.ne' S)]

/-- Measurable-set indicator specialization of Córdoba's discrete finite-tube $L^2$ bound. -/
theorem cordoba_kakeya_indicator_bound {ι : Type*} [Fintype ι] {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) {s : ι → EuclideanSpace ℝ (Fin 2)} (hs : ∀ i, ‖s i‖ = 1)
    (hsep : ∀ i j, i ≠ j → δ / 2 ≤ ‖s i - s j‖) (x : ι → EuclideanSpace ℝ (Fin 2))
    {E : Set (EuclideanSpace ℝ (Fin 2))} (hE : MeasurableSet E) (hEvol : volume E ≠ ⊤) :
    ∑ i, (volume.real (planarKakeyaTube δ (s i) (x i) ∩ E)) ^ 2 ≤
      64 * δ * Real.log (2 / δ) * volume.real E := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := E.indicator fun _ ↦ 1
  have hmain := cordoba_kakeya_tubes_l2 hδ0 hδ1 hs hsep x
    (memLp_indicator_const 2 hE.nullMeasurableSet (1 : ℝ) (Or.inr hEvol))
  have hlhs : ∀ i, ∫ y in planarKakeyaTube δ (s i) (x i), |f y| =
      volume.real (planarKakeyaTube δ (s i) (x i) ∩ E) := fun i ↦ by
    rw [show (fun y ↦ |f y|) = f by ext y; by_cases hy : y ∈ E <;> simp [f, hy],
      setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  have hrhs : ∫ y, f y ^ 2 = volume.real E := by
    rw [show (fun y ↦ f y ^ 2) = f by ext y; by_cases hy : y ∈ E <;> simp [f, hy],
      integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
  calc ∑ i, (volume.real (planarKakeyaTube δ (s i) (x i) ∩ E)) ^ 2
      = ∑ i, (∫ y in planarKakeyaTube δ (s i) (x i), |f y|) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hlhs]
    _ ≤ 64 * δ * Real.log (2 / δ) * ∫ y, f y ^ 2 := hmain
    _ = 64 * δ * Real.log (2 / δ) * volume.real E := by rw [hrhs]

end CordobaDiscrete

section CordobaMaximal

/-- The planar Kakeya maximal operator at scale $\delta$. -/
noncomputable def planarKakeyaMaximal (δ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (s : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⨆ x : EuclideanSpace ℝ (Fin 2), δ⁻¹ * ∫ y in planarKakeyaTube δ s x, |f y|

/-- Definitional unfolding of `MeasureTheory.planarKakeyaMaximal`. -/
theorem planarKakeyaMaximal_def (δ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (s : EuclideanSpace ℝ (Fin 2)) :
    planarKakeyaMaximal δ f s =
      ⨆ x : EuclideanSpace ℝ (Fin 2), δ⁻¹ * ∫ y in planarKakeyaTube δ s x, |f y| := by rfl

private lemma setIntegral_le_sum_of_subset {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {S : Set α} (hSm : MeasurableSet S) {U : ι → Set α}
    (hUm : ∀ i, MeasurableSet (U i)) (hcov : S ⊆ ⋃ i, U i) {g : α → ℝ} (hg0 : ∀ a, 0 ≤ g a)
    (hgS : IntegrableOn g S μ) (hgU : ∀ i, IntegrableOn g (U i) μ) :
    ∫ a in S, g a ∂μ ≤ ∑ i : ι, ∫ a in U i, g a ∂μ := by
  have hU_int : ∀ i, Integrable ((U i).indicator g) μ := fun i ↦
    (integrable_indicator_iff (hUm i)).mpr (hgU i)
  have hpt : ∀ a, S.indicator g a ≤ ∑ i : ι, (U i).indicator g a := fun a ↦ by
    by_cases ha : a ∈ S
    · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov ha)
      exact (show S.indicator g a = (U i₀).indicator g a by simp [ha, hi₀]).trans_le
        (Finset.single_le_sum (f := fun i ↦ (U i).indicator g a)
          (fun _ _ ↦ Set.indicator_nonneg (fun x _ ↦ hg0 x) a) (Finset.mem_univ i₀))
    · simp only [ha, not_false_eq_true, Set.indicator_of_notMem]
      exact Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun x _ ↦ hg0 x) a
  have hmono := integral_mono ((integrable_indicator_iff hSm).mpr hgS)
    (integrable_sum_finset Finset.univ fun i _ ↦ hU_int i) hpt
  rw [integral_indicator hSm, integral_sum_finset Finset.univ fun i _ ↦ hU_int i] at hmono
  exact hmono.trans_eq (Finset.sum_congr rfl fun i _ ↦ integral_indicator (hUm i))

private lemma bddAbove_tubeAvg {δ : ℝ} (hδ : 0 < δ) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : MemLp f 2 volume) {s : EuclideanSpace ℝ (Fin 2)} (hs : ‖s‖ = 1) :
    (∀ x, δ⁻¹ * ∫ y in planarKakeyaTube δ s x, |f y| ≤
      δ⁻¹ * ((1 / 2) * (∫ y, f y ^ 2) + δ / 2)) ∧
      BddAbove (Set.range fun x ↦ δ⁻¹ * ∫ y in planarKakeyaTube δ s x, |f y|) := by
  have hbound : ∀ x, δ⁻¹ * ∫ y in planarKakeyaTube δ s x, |f y| ≤
      δ⁻¹ * ((1 / 2) * (∫ y, f y ^ 2) + δ / 2) := fun x ↦ by
    let T := planarKakeyaTube δ s x
    have hTv : volume T ≠ ⊤ :=
      ((volume_planarKakeyaTube_le hs δ x).trans_lt ENNReal.ofReal_lt_top).ne
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ.le)
    have h1 : IntegrableOn (fun y ↦ (1 / 2 : ℝ) * f y ^ 2) T volume :=
      hf.integrable_sq.integrableOn.const_mul (1 / 2)
    have h2 : IntegrableOn (fun _ ↦ (1 / 2 : ℝ)) T volume :=
      integrableOn_const (C := (1 / 2 : ℝ)) (hs := hTv)
    have h12 : IntegrableOn (fun y ↦ (1 / 2 : ℝ) * f y ^ 2 + 1 / 2) T volume := h1.add h2
    have hmono := setIntegral_mono (integrableOn_abs_of_memLp_two hf hTv)
      h12 fun y ↦ by dsimp only; nlinarith [sq_nonneg (|f y| - 1), sq_abs (f y)]
    rw [integral_add h1 h2, integral_const_mul, setIntegral_const, smul_eq_mul,
      volumeReal_planarKakeyaTube_eq hs hδ.le x] at hmono
    linarith [setIntegral_le_integral (s := T) hf.integrable_sq
      (Eventually.of_forall fun y ↦ sq_nonneg (f y))]
  exact ⟨hbound, ⟨_, Set.forall_mem_range.mpr hbound⟩⟩

/-- For $\delta \ge 0$, `planarKakeyaMaximal δ f s` is nonnegative. -/
theorem planarKakeyaMaximal_nonneg {δ : ℝ} (hδ : 0 ≤ δ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (s : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ planarKakeyaMaximal δ f s := by
  rw [planarKakeyaMaximal_def]
  exact Real.iSup_nonneg fun x ↦ mul_nonneg (inv_nonneg.mpr hδ)
    (setIntegral_nonneg (measurableSet_planarKakeyaTube δ s x) fun _ _ ↦ abs_nonneg _)

private lemma volume_frame_line_zero {s : EuclideanSpace ℝ (Fin 2)} (hs : ‖s‖ = 1)
    (x : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    volume {y : EuclideanSpace ℝ (Fin 2) | ⟪y - x, s⟫_ℝ = c} = 0 := by
  refine measure_mono_null (fun y hy ↦ ?_) (measure_iUnion_null fun n : ℕ ↦ by
    rw [volume_frame_rect hs x c c (-(n : ℝ)) (n : ℝ)]; simp)
  obtain ⟨n, hn⟩ := exists_nat_ge |⟪y - x, perpVec2 s⟫_ℝ|
  exact Set.mem_iUnion.mpr ⟨n, ⟨by simp [hy.out], abs_le.mp hn⟩⟩

private lemma continuous_tubeAvg_unitVec2 {δ : ℝ} (hδ : 0 < δ)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : MemLp f 2 volume) (x : EuclideanSpace ℝ (Fin 2)) :
    Continuous fun θ : ℝ ↦ δ⁻¹ * ∫ y in planarKakeyaTube δ (unitVec2 θ) x, |f y| := by
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun θ₀ ↦ ?_)
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall x (1 + δ)
  have hKv : volume K ≠ ⊤ := (isCompact_closedBall x (1 + δ)).measure_lt_top.ne
  have hsubK : ∀ θ, planarKakeyaTube δ (unitVec2 θ) x ⊆ K := fun θ y hy ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq := norm_sub_sq_le_of_mem_tube hy
    rw [norm_unitVec2, one_pow, mul_one] at hsq; nlinarith [norm_nonneg (y - x)]
  change Tendsto (fun θ ↦ ∫ y in planarKakeyaTube δ (unitVec2 θ) x, |f y|) (𝓝 θ₀)
    (𝓝 (∫ y in planarKakeyaTube δ (unitVec2 θ₀) x, |f y|))
  simp_rw [← integral_indicator (measurableSet_planarKakeyaTube δ (unitVec2 _) x)]
  refine tendsto_integral_filter_of_dominated_convergence (K.indicator fun y ↦ |f y|)
    (Eventually.of_forall fun θ ↦ (aestronglyMeasurable_abs_of_memLp hf).indicator
      (measurableSet_planarKakeyaTube δ (unitVec2 θ) x))
    (Eventually.of_forall fun θ ↦ Eventually.of_forall fun y ↦ ?_)
    ((integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_abs_of_memLp_two hf hKv)) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) y)]
    exact Set.indicator_le_indicator_of_subset (hsubK θ) (fun _ ↦ abs_nonneg _) y
  · let s₀ := unitVec2 θ₀; have hs₀ := norm_unitVec2 θ₀
    have hp₀ : ‖perpVec2 s₀‖ = 1 := by rw [norm_perpVec2, hs₀]
    have hnull : volume ({y | ⟪y - x, s₀⟫_ℝ = 1 / 2} ∪ {y | ⟪y - x, s₀⟫_ℝ = -(1 / 2)} ∪
        {y | ⟪y - x, perpVec2 s₀⟫_ℝ = δ / 2} ∪
        {y | ⟪y - x, perpVec2 s₀⟫_ℝ = -(δ / 2)}) = 0 :=
      measure_union_null (measure_union_null (measure_union_null
        (volume_frame_line_zero hs₀ x (1 / 2)) (volume_frame_line_zero hs₀ x (-(1 / 2))))
        (volume_frame_line_zero hp₀ x (δ / 2))) (volume_frame_line_zero hp₀ x (-(δ / 2)))
    rw [ae_iff]; refine measure_mono_null (fun y hy ↦ ?_) hnull
    by_contra hnotB; apply hy; clear hy
    have hc_perp : Continuous perpVec2 := by
      rw [perpVec2_def]; refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)).neg
      · exact (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
    let φ : ℝ → ℝ := fun θ ↦ max (|⟪y - x, unitVec2 θ⟫_ℝ| - 1 / 2)
      (|⟪y - x, perpVec2 (unitVec2 θ)⟫_ℝ| - δ / 2)
    have hcφ : Continuous φ :=
      ((continuous_abs.comp (continuous_const.inner continuous_unitVec2)).sub continuous_const).max
        ((continuous_abs.comp (continuous_const.inner (hc_perp.comp continuous_unitVec2))).sub
          continuous_const)
    have hmem : ∀ θ, y ∈ planarKakeyaTube δ (unitVec2 θ) x ↔ φ θ ≤ 0 := fun θ ↦ by
      simp only [mem_planarKakeyaTube_iff, φ, max_le_iff, sub_nonpos]
    have hne₀ : φ θ₀ ≠ 0 := fun hz ↦ by
      rcases max_choice (|⟪y - x, s₀⟫_ℝ| - 1 / 2) (|⟪y - x, perpVec2 s₀⟫_ℝ| - δ / 2) with h | h
      · have heq : |⟪y - x, s₀⟫_ℝ| = 1 / 2 := by linarith [h.symm.trans hz]
        exact hnotB ((eq_or_eq_neg_of_abs_eq heq).elim (Or.inl ∘ Or.inl ∘ Or.inl)
          (Or.inl ∘ Or.inl ∘ Or.inr))
      · have heq : |⟪y - x, perpVec2 s₀⟫_ℝ| = δ / 2 := by linarith [h.symm.trans hz]
        exact hnotB ((eq_or_eq_neg_of_abs_eq heq).elim (Or.inl ∘ Or.inr) Or.inr)
    refine tendsto_const_nhds.congr' ?_
    rcases hne₀.lt_or_gt with hlt | hgt
    · exact (hcφ.continuousAt.eventually (gt_mem_nhds hlt)).mono fun θ hθ ↦ by
        simp only [(hmem θ₀).mpr hlt.le, (hmem θ).mpr hθ.le, Set.indicator_of_mem]
    · exact (hcφ.continuousAt.eventually (lt_mem_nhds hgt)).mono fun θ hθ ↦ by
        simp only [(hmem θ₀).not.mpr (not_le.mpr hgt), (hmem θ).not.mpr (not_le.mpr hθ),
          not_false_eq_true, Set.indicator_of_notMem]

private lemma integrableOn_sq_planarKakeyaMaximal_of_vol {δ : ℝ} (hδ : 0 < δ)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : MemLp f 2 volume) {S : Set ℝ} (hSv : volume S ≠ ⊤) :
    IntegrableOn (fun θ ↦ (planarKakeyaMaximal δ f (unitVec2 θ)) ^ 2) S volume := by
  have hlsc : LowerSemicontinuous fun θ ↦ planarKakeyaMaximal δ f (unitVec2 θ) :=
    lowerSemicontinuous_ciSup (fun θ ↦ (bddAbove_tubeAvg hδ hf (norm_unitVec2 θ)).2)
      (fun x ↦ (continuous_tubeAvg_unitVec2 hδ hf x).lowerSemicontinuous)
  set U : ℝ := δ⁻¹ * ((1 / 2) * (∫ y, f y ^ 2) + δ / 2)
  refine (integrableOn_const (C := U ^ 2) (hs := hSv)).mono'
    (hlsc.measurable.pow_const 2).aestronglyMeasurable.restrict (Eventually.of_forall fun θ ↦ ?_)
  have h0 := planarKakeyaMaximal_nonneg hδ.le f (unitVec2 θ)
  have hU : planarKakeyaMaximal δ f (unitVec2 θ) ≤ U := by
    rw [planarKakeyaMaximal_def]
    exact ciSup_le fun x ↦ (bddAbove_tubeAvg hδ hf (norm_unitVec2 θ)).1 x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith

/-- For $\delta > 0$ and $f \in L^2(\mathbb{R}^2)$, $\theta \mapsto
f_\delta^*(\mathrm{unitVec2}(\theta))^2$ is Lebesgue integrable on $(0, 2\pi)$. -/
theorem integrableOn_sq_planarKakeyaMaximal {δ : ℝ} (hδ : 0 < δ)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : MemLp f 2 volume) :
    IntegrableOn (fun θ ↦ (planarKakeyaMaximal δ f (unitVec2 θ)) ^ 2)
      (Set.Ioo 0 (2 * Real.pi)) volume :=
  integrableOn_sq_planarKakeyaMaximal_of_vol hδ hf
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

private lemma abs_sub_signed_half {t r : ℝ} (ht : |t| ≤ 2 * r) :
    |t - if decide (0 ≤ t) then r else -r| ≤ r := by
  by_cases h0 : 0 ≤ t <;> simp only [h0, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    <;> (rw [abs_le] at ht ⊢; constructor <;> linarith)

private lemma planarKakeyaMaximal_unitVec2_le_four_mul {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : MemLp f 2 volume) {θ θ₀ : ℝ} (hθ : |θ - θ₀| ≤ δ / 2) :
    planarKakeyaMaximal δ f (unitVec2 θ) ≤ 4 * planarKakeyaMaximal δ f (unitVec2 θ₀) := by
  let u := unitVec2 θ₀; let v := perpVec2 u
  have hu : ‖u‖ = 1 := norm_unitVec2 θ₀; have hv_norm : ‖v‖ = 1 := by simp [v, hu]
  have hbdd := (bddAbove_tubeAvg hδ0 hf hu).2
  refine ciSup_le fun x ↦ ?_
  let c : Bool × Bool → EuclideanSpace ℝ (Fin 2) := fun q ↦
    x + (if q.1 then (1 / 2 : ℝ) else -(1 / 2)) • u + (if q.2 then (δ / 2 : ℝ) else -(δ / 2)) • v
  have hcov : planarKakeyaTube δ (unitVec2 θ) x ⊆
      ⋃ q : Bool × Bool, planarKakeyaTube δ u (c q) := fun y hy ↦ by
    have hsq := norm_sub_sq_le_of_mem_tube hy; rw [norm_unitVec2, one_pow, mul_one] at hsq
    have hyx : ‖y - x‖ ≤ 1 := by nlinarith [norm_nonneg (y - x)]
    have hdu : ‖u - unitVec2 θ‖ ≤ δ / 2 :=
      (norm_sub_unitVec2_le θ₀ θ).trans (abs_sub_comm θ θ₀ ▸ hθ)
    have hdv : ‖v - perpVec2 (unitVec2 θ)‖ ≤ δ / 2 := by
      rw [← perpVec2_sub, norm_perpVec2]; exact hdu
    have hcs_add : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 2), ‖w₁ - w₂‖ ≤ δ / 2 →
        |⟪y - x, w₁⟫_ℝ| ≤ |⟪y - x, w₂⟫_ℝ| + δ / 2 := fun w₁ w₂ hw ↦ by
      rw [show ⟪y - x, w₁⟫_ℝ = ⟪y - x, w₂⟫_ℝ + ⟪y - x, w₁ - w₂⟫_ℝ by
        rw [← inner_add_right, add_sub_cancel]]
      have hcs := (abs_real_inner_le_norm (y - x) (w₁ - w₂)).trans
        (by nlinarith [norm_nonneg (w₁ - w₂)] : ‖y - x‖ * ‖w₁ - w₂‖ ≤ δ / 2)
      linarith [abs_add_le ⟪y - x, w₂⟫_ℝ ⟪y - x, w₁ - w₂⟫_ℝ]
    have ha : |⟪y - x, u⟫_ℝ| ≤ 2 * (1 / 2) := by linarith [hcs_add u (unitVec2 θ) hdu, hy.1]
    have hb : |⟪y - x, v⟫_ℝ| ≤ 2 * (δ / 2) := by
      linarith [hcs_add v (perpVec2 (unitVec2 θ)) hdv, hy.2]
    let q : Bool × Bool := (decide (0 ≤ ⟪y - x, u⟫_ℝ), decide (0 ≤ ⟪y - x, v⟫_ℝ))
    refine Set.mem_iUnion.mpr ⟨q, ?_⟩
    rw [mem_planarKakeyaTube_iff, show y - c q = (y - x) -
        (if q.1 then (1 / 2 : ℝ) else -(1 / 2)) • u -
        (if q.2 then (δ / 2 : ℝ) else -(δ / 2)) • v by simp only [c]; abel]
    refine ⟨?_, ?_⟩
    · rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hu, inner_perpVec2_self, mul_zero, sub_zero, one_pow, mul_one]
      exact abs_sub_signed_half ha
    · change |⟪_, v⟫_ℝ| ≤ δ / 2
      rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hv_norm, inner_self_perpVec2, mul_zero, sub_zero, one_pow,
        mul_one]
      exact abs_sub_signed_half hb
  have hsum := setIntegral_le_sum_of_subset (measurableSet_planarKakeyaTube δ (unitVec2 θ) x)
    (fun q ↦ measurableSet_planarKakeyaTube δ u (c q)) hcov (fun _ ↦ abs_nonneg _)
    (integrableOn_abs_of_memLp_two hf
      ((volume_planarKakeyaTube_le (norm_unitVec2 θ) δ x).trans_lt ENNReal.ofReal_lt_top).ne)
    (fun q ↦ integrableOn_abs_of_memLp_two hf
      ((volume_planarKakeyaTube_le hu δ (c q)).trans_lt ENNReal.ofReal_lt_top).ne)
  calc δ⁻¹ * ∫ y in planarKakeyaTube δ (unitVec2 θ) x, |f y|
      ≤ ∑ q : Bool × Bool, δ⁻¹ * ∫ y in planarKakeyaTube δ u (c q), |f y| :=
        (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hδ0.le)).trans_eq (Finset.mul_sum _ _ _)
    _ ≤ ∑ _ : Bool × Bool, planarKakeyaMaximal δ f u :=
        Finset.sum_le_sum fun q _ ↦ le_ciSup hbdd (c q)
    _ = 4 * planarKakeyaMaximal δ f u := by simp [Finset.sum_const]

private lemma integral_quarter_sq_planarKakeyaMaximal_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : MemLp f 2 volume) (A : ℝ) :
    ∫ θ in Set.Icc A (A + Real.pi / 2), (planarKakeyaMaximal δ f (unitVec2 θ)) ^ 2 ≤
      4096 * Real.log (2 / δ) * ∫ y, f y ^ 2 := by
  set K : ℕ := ⌊(Real.pi / 2) / δ⌋₊ + 1
  let θk : Fin K → ℝ := fun k ↦ A + ((k.val : ℝ) + 1 / 2) * δ
  let Ik : Fin K → Set ℝ := fun k ↦ Set.Icc (A + (k.val : ℝ) * δ) (A + ((k.val : ℝ) + 1) * δ)
  have hcov : Set.Icc A (A + Real.pi / 2) ⊆ ⋃ k : Fin K, Ik k := fun θ hθ ↦ by
    let m : ℕ := ⌊(θ - A) / δ⌋₊
    have hm_lt : m < K := Nat.lt_succ_of_le <| Nat.floor_mono <|
      div_le_div_of_nonneg_right (by linarith [hθ.2]) hδ0.le
    have hlo : (m : ℝ) * δ ≤ θ - A :=
      (le_div_iff₀ hδ0).mp (Nat.floor_le (div_nonneg (by linarith [hθ.1]) hδ0.le))
    have hhi : θ - A < ((m : ℝ) + 1) * δ := (div_lt_iff₀ hδ0).mp (Nat.lt_floor_add_one _)
    exact Set.mem_iUnion.mpr ⟨⟨m, hm_lt⟩, ⟨by dsimp [Ik]; linarith, by dsimp [Ik]; linarith⟩⟩
  have hIcc_vol : ∀ a b : ℝ, volume (Set.Icc a b) ≠ ⊤ := fun a b ↦ by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hsum := setIntegral_le_sum_of_subset measurableSet_Icc (fun _ ↦ measurableSet_Icc) hcov
    (fun _ ↦ sq_nonneg _) (integrableOn_sq_planarKakeyaMaximal_of_vol hδ0 hf (hIcc_vol _ _))
    (fun _ ↦ integrableOn_sq_planarKakeyaMaximal_of_vol hδ0 hf (hIcc_vol _ _))
  have hIk_le : ∀ k : Fin K, ∫ θ in Ik k, (planarKakeyaMaximal δ f (unitVec2 θ)) ^ 2 ≤
      16 * δ * (planarKakeyaMaximal δ f (unitVec2 (θk k))) ^ 2 := fun k ↦ by
    refine (setIntegral_mono_on
      (integrableOn_sq_planarKakeyaMaximal_of_vol hδ0 hf (hIcc_vol _ _))
      (integrableOn_const (C := 16 * (planarKakeyaMaximal δ f (unitVec2 (θk k))) ^ 2)
        (hs := hIcc_vol _ _)) measurableSet_Icc fun θ hθ ↦ ?_).trans_eq ?_
    · have hdist : |θ - θk k| ≤ δ / 2 := by
        dsimp only [Ik, θk] at hθ ⊢; exact abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      nlinarith [planarKakeyaMaximal_unitVec2_le_four_mul hδ0 hδ1 hf hdist,
        planarKakeyaMaximal_nonneg hδ0.le f (unitVec2 θ)]
    · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        show A + ((k.val : ℝ) + 1) * δ - (A + (k.val : ℝ) * δ) = δ by ring,
        ENNReal.toReal_ofReal hδ0.le]; ring
  have hchoose : ∀ k : Fin K, ∃ x : EuclideanSpace ℝ (Fin 2),
      (planarKakeyaMaximal δ f (unitVec2 (θk k))) ^ 2 ≤
        4 * δ⁻¹ ^ 2 * (∫ y in planarKakeyaTube δ (unitVec2 (θk k)) x, |f y|) ^ 2 := fun k ↦ by
    set Mk := planarKakeyaMaximal δ f (unitVec2 (θk k))
    have hMk0 : 0 ≤ Mk := planarKakeyaMaximal_nonneg hδ0.le f (unitVec2 (θk k))
    rcases hMk0.eq_or_lt with h0 | hpos
    · exact ⟨0, by rw [← h0, zero_pow two_ne_zero]; exact mul_nonneg (by positivity) (sq_nonneg _)⟩
    · have hlt : Mk / 2 < ⨆ x, δ⁻¹ * ∫ y in planarKakeyaTube δ (unitVec2 (θk k)) x, |f y| := by
        rw [← planarKakeyaMaximal_def]; exact half_lt_self hpos
      obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup hlt
      have hsq : (Mk / 2) ^ 2 ≤
          (δ⁻¹ * ∫ y in planarKakeyaTube δ (unitVec2 (θk k)) x, |f y|) ^ 2 := by nlinarith
      rw [mul_pow] at hsq; exact ⟨x, by linarith⟩
  choose xk hxk using hchoose
  have hsep : ∀ k₁ k₂ : Fin K, k₁ ≠ k₂ →
      δ / 2 ≤ ‖unitVec2 (θk k₁) - unitVec2 (θk k₂)‖ := fun k₁ k₂ hne ↦ by
    rw [norm_sub_unitVec2_eq]
    have hdiff_eq : θk k₁ - θk k₂ = ((k₁.val : ℝ) - (k₂.val : ℝ)) * δ := by simp only [θk]; ring
    have hk_ge1 : (1 : ℝ) ≤ |(k₁.val : ℝ) - (k₂.val : ℝ)| := by
      have hne' : (k₁.val : ℤ) ≠ k₂.val := fun h ↦ hne (Fin.ext (Int.ofNat.inj h))
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne')
    have hlo : δ ≤ |θk k₁ - θk k₂| := by rw [hdiff_eq, abs_mul, abs_of_pos hδ0]; nlinarith
    have hk_le : ∀ k : Fin K, (k.val : ℝ) * δ ≤ Real.pi / 2 := fun k ↦
      (le_div_iff₀ hδ0).mp ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.isLt)).trans
        (Nat.floor_le (by positivity)))
    have hhi : |(θk k₁ - θk k₂) / 2| ≤ Real.pi / 2 := by
      rw [abs_div, show |(2 : ℝ)| = 2 by norm_num, hdiff_eq, sub_mul]
      have habs : |(k₁.val : ℝ) * δ - (k₂.val : ℝ) * δ| ≤ Real.pi / 2 := abs_le.mpr
        ⟨by linarith [hk_le k₂, mul_nonneg (Nat.cast_nonneg k₁.val) hδ0.le],
         by linarith [hk_le k₁, mul_nonneg (Nat.cast_nonneg k₂.val) hδ0.le]⟩
      linarith [Real.pi_pos]
    have hjord := half_abs_le_abs_sin hhi
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num] at hjord; linarith
  have hcord := cordoba_kakeya_tubes_l2 hδ0 hδ1 (fun k ↦ norm_unitVec2 (θk k)) hsep xk hf
  calc ∫ θ in Set.Icc A (A + Real.pi / 2), (planarKakeyaMaximal δ f (unitVec2 θ)) ^ 2
      ≤ 16 * δ * ∑ k : Fin K, (planarKakeyaMaximal δ f (unitVec2 (θk k))) ^ 2 :=
        (hsum.trans (Finset.sum_le_sum fun k _ ↦ hIk_le k)).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ 64 * δ⁻¹ * ∑ k : Fin K,
          (∫ y in planarKakeyaTube δ (unitVec2 (θk k)) (xk k), |f y|) ^ 2 := by
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hxk k)
          (by positivity)).trans_eq ?_
        rw [← Finset.mul_sum]; field_simp [hδ0.ne']; ring
    _ ≤ 4096 * Real.log (2 / δ) * ∫ y, f y ^ 2 :=
        (mul_le_mul_of_nonneg_left hcord (by positivity)).trans_eq
          (by field_simp [hδ0.ne']; ring)

/-- **Córdoba's planar $L^2$ Kakeya maximal inequality** with explicit universal constant. -/
theorem cordoba_kakeya_maximal_l2_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : MemLp f 2 volume) :
    ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), (planarKakeyaMaximal δ f (unitVec2 θ)) ^ 2 ≤
      16384 * Real.log (2 / δ) * ∫ y, f y ^ 2 := by
  let A : Fin 4 → ℝ := fun i ↦ (i.val : ℝ) * (Real.pi / 2)
  have hcov : Set.Ioo (0 : ℝ) (2 * Real.pi) ⊆ ⋃ i : Fin 4, Set.Icc (A i) (A i + Real.pi / 2) := by
    intro θ hθ; have hq : 0 < Real.pi / 2 := by positivity
    let m : ℕ := ⌊θ / (Real.pi / 2)⌋₊
    have hm_lt : m < 4 := (Nat.floor_lt (div_nonneg hθ.1.le hq.le)).mpr
      ((div_lt_iff₀ hq).mpr (by linarith [hθ.2]))
    have hlo : (m : ℝ) * (Real.pi / 2) ≤ θ :=
      (le_div_iff₀ hq).mp (Nat.floor_le (div_nonneg hθ.1.le hq.le))
    have hhi : θ < ((m : ℝ) + 1) * (Real.pi / 2) :=
      (div_lt_iff₀ hq).mp (Nat.lt_floor_add_one (θ / (Real.pi / 2)))
    rw [add_mul, one_mul] at hhi
    exact Set.mem_iUnion.mpr ⟨⟨m, hm_lt⟩, hlo, by dsimp [A]; linarith⟩
  calc ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), (planarKakeyaMaximal δ f (unitVec2 θ)) ^ 2
      ≤ ∑ i : Fin 4, ∫ θ in Set.Icc (A i) (A i + Real.pi / 2),
          (planarKakeyaMaximal δ f (unitVec2 θ)) ^ 2 :=
        setIntegral_le_sum_of_subset measurableSet_Ioo (fun _ ↦ measurableSet_Icc) hcov
          (fun _ ↦ sq_nonneg _) (integrableOn_sq_planarKakeyaMaximal hδ0 hf)
          (fun _ ↦ integrableOn_sq_planarKakeyaMaximal_of_vol hδ0 hf
            (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    _ ≤ ∑ _ : Fin 4, (4096 * Real.log (2 / δ) * ∫ y, f y ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ integral_quarter_sq_planarKakeyaMaximal_le hδ0 hδ1 hf (A i)
    _ = 16384 * Real.log (2 / δ) * ∫ y, f y ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- **Córdoba's planar $L^2$ Kakeya maximal inequality.** -/
theorem cordoba_kakeya_maximal_l2 :
    ∃ C > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
      ∀ {f : EuclideanSpace ℝ (Fin 2) → ℝ}, MemLp f 2 volume →
        ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), (planarKakeyaMaximal δ f (unitVec2 θ)) ^ 2 ≤
          C * Real.log (2 / δ) * ∫ y, f y ^ 2 :=
  ⟨16384, by positivity, fun {_} hδ0 hδ1 {_} hf ↦ cordoba_kakeya_maximal_l2_le hδ0 hδ1 hf⟩

/-- Unit-disk normalization benchmark: for any planar unit direction $s$ and $0 < \delta \le 1$,
the Kakeya maximal function of the unit closed ball indicator equals $1$. -/
theorem planarKakeyaMaximal_indicator_closedBall_eq_one
    {s : EuclideanSpace ℝ (Fin 2)} (hs : ‖s‖ = 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    planarKakeyaMaximal δ
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator fun _ ↦ 1) s = 1 := by
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := B.indicator fun _ ↦ 1
  have hBv : volume B ≠ ⊤ := (isCompact_closedBall 0 1).measure_lt_top.ne
  have hf : MemLp f 2 volume :=
    memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet (1 : ℝ) (Or.inr hBv)
  have hub : ∀ x, δ⁻¹ * ∫ y in planarKakeyaTube δ s x, |f y| ≤ 1 := fun x ↦ by
    have hTv : volume (planarKakeyaTube δ s x) ≠ ⊤ :=
      ((volume_planarKakeyaTube_le hs δ x).trans_lt ENNReal.ofReal_lt_top).ne
    have hle : ∫ y in planarKakeyaTube δ s x, |f y| ≤ δ :=
      (setIntegral_mono (integrableOn_abs_of_memLp_two hf hTv)
        (integrableOn_const (C := (1 : ℝ)) (hs := hTv))
        fun y ↦ by by_cases hy : y ∈ B <;> simp [f, hy]).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, mul_one,
          volumeReal_planarKakeyaTube_eq hs hδ0.le x])
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hδ0.le)).trans_eq (inv_mul_cancel₀ hδ0.ne')
  refine le_antisymm (ciSup_le hub) ?_
  have hsub : planarKakeyaTube δ s 0 ⊆ B := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq := norm_sub_sq_le_of_mem_tube hy
    rw [sub_zero, hs, one_pow, mul_one] at hsq; nlinarith [norm_nonneg y]
  have h0_eq : δ⁻¹ * ∫ y in planarKakeyaTube δ s 0, |f y| = 1 := by
    have heq : ∫ y in planarKakeyaTube δ s 0, |f y| = ∫ _ in planarKakeyaTube δ s 0, (1 : ℝ) :=
      setIntegral_congr_fun (measurableSet_planarKakeyaTube δ s 0) fun y hy ↦ by simp [f, hsub hy]
    rw [heq, setIntegral_const, smul_eq_mul, mul_one,
      volumeReal_planarKakeyaTube_eq hs hδ0.le 0, inv_mul_cancel₀ hδ0.ne']
  exact h0_eq.symm.trans_le (le_ciSup (bddAbove_tubeAvg hδ0 hf hs).2 0)

end CordobaMaximal

end MeasureTheory
