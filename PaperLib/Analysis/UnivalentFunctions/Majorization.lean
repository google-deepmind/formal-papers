module

public import PaperLib.Analysis.Complex.BohrPhenomenon.Basic
public import PaperLib.Analysis.UnivalentFunctions.Subordination

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz

/-!
# Majorization, Nehari's Derivative Bound, and MacGregor's Majorization Theorem

This module develops the theory of majorization for holomorphic functions on the open unit disc
`Metric.ball (0 : ℂ) 1`: `Complex.IsMajorizedBy f g` (`f = ψ * g` on `Metric.ball (0 : ℂ) 1` for
some disk Schur multiplier `ψ` in `Complex.IsDiskSchur`), its structural API and characterization
against the identity map, Nehari's derivative inequality, MacGregor's 1967 Majorization Theorem
on closed discs of radius `r ≤ Real.sqrt 2 - 1`, and the Carathéodory–Dieudonné Theorem B
derivative bound together with sharpness of the critical radius `Real.sqrt 2 - 1`.

## Main declarations

- `Complex.IsMajorizedBy`, `Complex.isMajorizedBy_def`, `Complex.isMajorizedBy_iff`: majorization
  predicate on `Metric.ball (0 : ℂ) 1` and its definitional API.
- `Complex.IsMajorizedBy.differentiableOn_left`, `Complex.IsMajorizedBy.differentiableOn_right`,
  `Complex.IsMajorizedBy.of_isDiskSchur_mul`, `Complex.IsMajorizedBy.refl_of_differentiableOn`,
  `Complex.IsMajorizedBy.trans`, `Complex.IsMajorizedBy.congr_left`,
  `Complex.IsMajorizedBy.congr_right`, `Complex.IsMajorizedBy.norm_le_norm`,
  `Complex.IsMajorizedBy.map_zero_eq_zero`, `Complex.isMajorizedBy_id_iff`: structural
  properties, transitivity, pointwise modulus bound, origin vanishing, and identity equivalence.
- `Complex.isMajorizedBy_sq_id`, `Complex.not_isMajorizedBy_one_id`,
  `Complex.exists_isMajorizedBy`, `Complex.exists_not_isMajorizedBy`: positive and negative
  witnesses.
- `Complex.IsMajorizedBy.exists_isDiskSchur_deriv_bound`: Nehari-majorization derivative bound
  combining the product rule with `Complex.IsDiskSchur.norm_deriv_le`.
- `Complex.IsMajorizedBy.norm_deriv_le_sup_sphere`,
  `Complex.IsMajorizedBy.sup_sphere_norm_deriv_le`: MacGregor's 1967 Majorization Theorem for
  `0 ≤ r ≤ Real.sqrt 2 - 1` when `g 0 = 0`.
- `Complex.norm_deriv_le_one_of_norm_le_one_of_map_zero`,
  `Complex.exists_norm_deriv_gt_one_of_sqrt_two_sub_one_lt`: Carathéodory–Dieudonné Theorem B and
  sharpness of `Real.sqrt 2 - 1`.

## References

* M. M. Motamedinezhad, Rahim Kargar, *A note on the paper "Tang et al. [Bull Iran Math Soc
  (2019) doi:10.1007/s41980-019-00262-y]"*, arXiv:1908.01306 (2019) (source licensed under CC BY
  4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Majorization on `Metric.ball (0 : ℂ) 1` and basic API -/

section MajorizationBasic

/-- A function `f : ℂ → ℂ` is *majorized by* `g : ℂ → ℂ` on `Metric.ball (0 : ℂ) 1` if both are
complex differentiable on `Metric.ball (0 : ℂ) 1` and there exists a disk Schur multiplier
`ψ` (`Complex.IsDiskSchur ψ`) such that `f z = ψ z * g z` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
def IsMajorizedBy (f g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧ DifferentiableOn ℂ g (Metric.ball 0 1) ∧
    ∃ ψ : ℂ → ℂ, IsDiskSchur ψ ∧ Set.EqOn f (fun z ↦ ψ z * g z) (Metric.ball 0 1)

/-- Explicit definitional formula for `Complex.IsMajorizedBy`. -/
theorem isMajorizedBy_def (f g : ℂ → ℂ) :
    IsMajorizedBy f g ↔
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧ DifferentiableOn ℂ g (Metric.ball 0 1) ∧
        ∃ ψ : ℂ → ℂ, IsDiskSchur ψ ∧ Set.EqOn f (fun z ↦ ψ z * g z) (Metric.ball 0 1) := by
  rfl

/-- Definitional characterization of `Complex.IsMajorizedBy`. -/
@[simp, grind =]
theorem isMajorizedBy_iff {f g : ℂ → ℂ} :
    IsMajorizedBy f g ↔
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧ DifferentiableOn ℂ g (Metric.ball 0 1) ∧
        ∃ ψ : ℂ → ℂ, IsDiskSchur ψ ∧ Set.EqOn f (fun z ↦ ψ z * g z) (Metric.ball 0 1) := by
  rfl

/-- If `IsMajorizedBy f g`, then `f` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem IsMajorizedBy.differentiableOn_left {f g : ℂ → ℂ} (h : IsMajorizedBy f g) :
    DifferentiableOn ℂ f (Metric.ball 0 1) := h.1

/-- If `IsMajorizedBy f g`, then `g` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem IsMajorizedBy.differentiableOn_right {f g : ℂ → ℂ} (h : IsMajorizedBy f g) :
    DifferentiableOn ℂ g (Metric.ball 0 1) := h.2.1

/-- Constructor for `Complex.IsMajorizedBy` from a disk Schur multiplier `ψ` and holomorphicity of
`g` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsMajorizedBy.of_isDiskSchur_mul {ψ g : ℂ → ℂ} (hψ : IsDiskSchur ψ)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    IsMajorizedBy (fun z ↦ ψ z * g z) g :=
  ⟨hψ.differentiableOn.mul hg, hg, ψ, hψ, fun _ _ ↦ rfl⟩

/-- Any function complex differentiable on `Metric.ball (0 : ℂ) 1` is majorized by itself. -/
theorem IsMajorizedBy.refl_of_differentiableOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) : IsMajorizedBy f f :=
  ⟨hf, hf, 1, isDiskSchur_one, fun _ _ ↦ by simp⟩

/-- Majorization is transitive on `Metric.ball (0 : ℂ) 1`. -/
theorem IsMajorizedBy.trans {f g h : ℂ → ℂ} (hfg : IsMajorizedBy f g) (hgh : IsMajorizedBy g h) :
    IsMajorizedBy f h := by
  obtain ⟨hf, -, ψ₁, hψ₁, heq₁⟩ := hfg
  obtain ⟨-, hh, ψ₂, hψ₂, heq₂⟩ := hgh
  refine ⟨hf, hh, ψ₁ * ψ₂, hψ₁.mul hψ₂, fun z hz ↦ ?_⟩
  change f z = (ψ₁ * ψ₂) z * h z
  rw [heq₁ hz]
  dsimp only
  rw [heq₂ hz, Pi.mul_apply, mul_assoc]

/-- Left congruence for `Complex.IsMajorizedBy` under agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsMajorizedBy.congr_left {f₁ f₂ g : ℂ → ℂ} (h : IsMajorizedBy f₁ g)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsMajorizedBy f₂ g := by
  obtain ⟨hf₁, hg, ψ, hψ, hmul⟩ := h
  exact ⟨hf₁.congr heq.symm, hg, ψ, hψ, heq.symm.trans hmul⟩

/-- Right congruence for `Complex.IsMajorizedBy` under agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsMajorizedBy.congr_right {f g₁ g₂ : ℂ → ℂ} (h : IsMajorizedBy f g₁)
    (heq : Set.EqOn g₁ g₂ (Metric.ball 0 1)) : IsMajorizedBy f g₂ := by
  obtain ⟨hf, hg₁, ψ, hψ, hmul⟩ := h
  refine ⟨hf, hg₁.congr heq.symm, ψ, hψ, fun z hz ↦ ?_⟩
  change f z = ψ z * g₂ z
  rw [hmul hz]
  dsimp only
  rw [heq hz]

/-- Pointwise modulus domination: if `IsMajorizedBy f g`, then `‖f z‖ ≤ ‖g z‖` for all
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsMajorizedBy.norm_le_norm {f g : ℂ → ℂ} (h : IsMajorizedBy f g) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖f z‖ ≤ ‖g z‖ := by
  obtain ⟨-, -, ψ, hψ, heq⟩ := h
  rw [heq hz, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg (g z)) (hψ.norm_le_one hz)

/-- Origin vanishing transfer: if `IsMajorizedBy f g` and `g 0 = 0`, then `f 0 = 0`. -/
theorem IsMajorizedBy.map_zero_eq_zero {f g : ℂ → ℂ} (h : IsMajorizedBy f g) (hg0 : g 0 = 0) :
    f 0 = 0 := by
  obtain ⟨-, -, ψ, -, heq⟩ := h
  have h0 := heq (mem_ball_self one_pos)
  dsimp only at h0
  rw [h0, hg0, mul_zero]

/-- Characterization of majorization by the identity map `id` on `Metric.ball (0 : ℂ) 1`: a
holomorphic function `f` on `Metric.ball (0 : ℂ) 1` is majorized by `id` if and only if
`f 0 = 0` and `‖f z‖ ≤ 1` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem isMajorizedBy_id_iff {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    IsMajorizedBy f id ↔ f 0 = 0 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1 := by
  refine ⟨fun h ↦ ⟨h.map_zero_eq_zero rfl, fun z hz ↦ ?_⟩, fun ⟨hf0, hnorm⟩ ↦ ?_⟩
  · exact (h.norm_le_norm hz).trans (mem_ball_zero_iff.mp hz).le
  · let ψ : ℂ → ℂ := dslope f 0
    have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
      (_root_.Complex.differentiableOn_dslope
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hf
    have hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall (f 0) 1) := by
      rw [hf0]
      exact fun z hz ↦ mem_closedBall_zero_iff.mpr (hnorm z hz)
    have hψ_schur : IsDiskSchur ψ := isDiskSchur_iff.mpr ⟨hψ_diff, fun z hz ↦ by
      simpa [ψ] using norm_dslope_le_div_of_mapsTo_ball hf hmaps hz⟩
    refine ⟨hf, differentiableOn_id, ψ, hψ_schur, fun z _ ↦ ?_⟩
    have hmul := sub_smul_dslope f 0 z
    rw [sub_zero, smul_eq_mul, hf0, sub_zero, mul_comm] at hmul
    exact hmul.symm

/-- Positive witness: `z ↦ z ^ 2` is majorized by `id` on `Metric.ball (0 : ℂ) 1`. -/
theorem isMajorizedBy_sq_id : IsMajorizedBy (fun z : ℂ ↦ z ^ 2) id := by
  have hf : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ 2) (Metric.ball 0 1) := differentiableOn_id.pow 2
  rw [isMajorizedBy_id_iff hf]
  refine ⟨by simp, fun z hz ↦ ?_⟩
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le

/-- Negative witness: the constant function `1` is not majorized by `id`. -/
theorem not_isMajorizedBy_one_id : ¬ IsMajorizedBy (fun _ : ℂ ↦ (1 : ℂ)) id := fun h ↦
  one_ne_zero (h.map_zero_eq_zero rfl)

/-- Positive non-vacuity witness for `Complex.IsMajorizedBy`. -/
theorem exists_isMajorizedBy : ∃ f g : ℂ → ℂ, IsMajorizedBy f g :=
  ⟨fun z ↦ z ^ 2, id, isMajorizedBy_sq_id⟩

/-- Negative non-tautology witness for `Complex.IsMajorizedBy`. -/
theorem exists_not_isMajorizedBy : ∃ f g : ℂ → ℂ, ¬ IsMajorizedBy f g :=
  ⟨fun _ ↦ 1, id, not_isMajorizedBy_one_id⟩

end MajorizationBasic

/-! ### Nehari derivative bound, MacGregor's 1967 Majorization Theorem, and Theorem B -/

section NehariAndMacGregor

private lemma sqrt_two_sub_one_lt_one : Real.sqrt 2 - 1 < 1 := by
  have h : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

private lemma two_mul_le_one_sub_sq_of_le_sqrt_two_sub_one {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ Real.sqrt 2 - 1) : 2 * r ≤ 1 - r ^ 2 := by
  have h1 : r + 1 ≤ Real.sqrt 2 := by linarith
  have hsq : (r + 1) ^ 2 ≤ 2 := by
    calc (r + 1) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by nlinarith
      _ = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- **Nehari-majorization derivative bound.** If `IsMajorizedBy f g`, then there exists a disk
Schur multiplier `ψ` (`Complex.IsDiskSchur ψ`) such that `f w = ψ w * g w` on
`Metric.ball (0 : ℂ) 1` and for every `z ∈ Metric.ball (0 : ℂ) 1`,
`‖deriv f z‖ ≤ ((1 - ‖ψ z‖ ^ 2) / (1 - ‖z‖ ^ 2)) * ‖g z‖ + ‖ψ z‖ * ‖deriv g z‖`. -/
theorem IsMajorizedBy.exists_isDiskSchur_deriv_bound {f g : ℂ → ℂ} (h : IsMajorizedBy f g) :
    ∃ ψ : ℂ → ℂ, IsDiskSchur ψ ∧ Set.EqOn f (fun w ↦ ψ w * g w) (Metric.ball 0 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖deriv f z‖ ≤ ((1 - ‖ψ z‖ ^ 2) / (1 - ‖z‖ ^ 2)) * ‖g z‖ + ‖ψ z‖ * ‖deriv g z‖ := by
  obtain ⟨-, hg, ψ, hψ, heq⟩ := h
  refine ⟨ψ, hψ, heq, fun z hz ↦ ?_⟩
  have hopen : Metric.ball (0 : ℂ) 1 ∈ 𝓝 z := isOpen_ball.mem_nhds hz
  have hψd : HasDerivAt ψ (deriv ψ z) z :=
    (hψ.differentiableOn.differentiableAt hopen).hasDerivAt
  have hgd : HasDerivAt g (deriv g z) z := (hg.differentiableAt hopen).hasDerivAt
  have hmul : HasDerivAt (fun w ↦ ψ w * g w) (deriv ψ z * g z + ψ z * deriv g z) z :=
    hψd.mul hgd
  have hfd : deriv f z = deriv ψ z * g z + ψ z * deriv g z :=
    (heq.eventuallyEq_of_mem hopen).deriv_eq.trans hmul.deriv
  rw [hfd]
  have htri : ‖deriv ψ z * g z + ψ z * deriv g z‖ ≤ ‖deriv ψ z‖ * ‖g z‖ + ‖ψ z‖ * ‖deriv g z‖ := by
    simpa only [norm_mul] using norm_add_le (deriv ψ z * g z) (ψ z * deriv g z)
  have hsp : ‖deriv ψ z‖ * ‖g z‖ ≤ ((1 - ‖ψ z‖ ^ 2) / (1 - ‖z‖ ^ 2)) * ‖g z‖ :=
    mul_le_mul_of_nonneg_right (hψ.norm_deriv_le hz) (norm_nonneg (g z))
  linarith

/-- **MacGregor's 1967 Majorization Theorem (pointwise closed-disc form).** If `IsMajorizedBy f g`,
`g 0 = 0`, `0 ≤ r`, `r ≤ Real.sqrt 2 - 1`, and `z ∈ Metric.closedBall (0 : ℂ) r`, then
`‖deriv f z‖ ≤ sSup ((fun w ↦ ‖deriv g w‖) '' Metric.sphere (0 : ℂ) r)`. -/
theorem IsMajorizedBy.norm_deriv_le_sup_sphere {f g : ℂ → ℂ} (h : IsMajorizedBy f g)
    (hg0 : g 0 = 0) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ Real.sqrt 2 - 1) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    ‖deriv f z‖ ≤ sSup ((fun w ↦ ‖deriv g w‖) '' Metric.sphere (0 : ℂ) r) := by
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := h.differentiableOn_left
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := h.differentiableOn_right
  obtain ⟨ψ, hψ, -, hnehari⟩ := h.exists_isDiskSchur_deriv_bound
  have hr_lt_one : r < 1 := hr.trans_lt sqrt_two_sub_one_lt_one
  rcases hr0.eq_or_lt with rfl | hr_pos
  · have hz0 : z = 0 := by simpa using hz
    subst hz0
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hbound0 := hnehari 0 h0
    rw [hg0, norm_zero, mul_zero, zero_add] at hbound0
    have hsph : Metric.sphere (0 : ℂ) 0 = ({0} : Set ℂ) := by
      ext w
      simp
    rw [hsph, Set.image_singleton, csSup_singleton]
    exact hbound0.trans (mul_le_of_le_one_left (norm_nonneg (deriv g 0)) (hψ.norm_le_one h0))
  · set M : ℝ := sSup ((fun w ↦ ‖deriv g w‖) '' Metric.sphere (0 : ℂ) r)
    have hcl_sub_ball : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
      closedBall_subset_ball hr_lt_one
    have hf'_diff : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
      hf_diff.deriv isOpen_ball
    have hg'_diff : DifferentiableOn ℂ (deriv g) (Metric.ball 0 1) :=
      hg_diff.deriv isOpen_ball
    have hf'_dc : DiffContOnCl ℂ (deriv f) (Metric.ball 0 r) :=
      hf'_diff.diffContOnCl_ball hcl_sub_ball
    have hg'_dc : DiffContOnCl ℂ (deriv g) (Metric.ball 0 r) :=
      hg'_diff.diffContOnCl_ball hcl_sub_ball
    have hbdd_g : BddAbove ((fun w ↦ ‖deriv g w‖) '' Metric.sphere (0 : ℂ) r) :=
      (isCompact_sphere (0 : ℂ) r).bddAbove_image
        ((hg'_diff.continuousOn.mono (sphere_subset_closedBall.trans hcl_sub_ball)).norm)
    have hfront_g : ∀ w ∈ frontier (Metric.ball (0 : ℂ) r), ‖deriv g w‖ ≤ M := fun w hw ↦
      le_csSup hbdd_g ⟨w, frontier_ball_subset_sphere hw, rfl⟩
    have hg'_le : ∀ w ∈ Metric.closedBall (0 : ℂ) r, ‖deriv g w‖ ≤ M := fun w hw ↦
      norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg'_dc hfront_g
        (closure_ball (0 : ℂ) hr_pos.ne' ▸ hw)
    have hM_nn : 0 ≤ M :=
      (norm_nonneg (deriv g 0)).trans (hg'_le 0 (mem_closedBall_self hr_pos.le))
    have hg_le : ∀ w ∈ Metric.closedBall (0 : ℂ) r, ‖g w‖ ≤ r * M := fun w hw ↦ by
      have hmv := (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_deriv_le
        (fun u hu ↦ hg_diff.differentiableAt (isOpen_ball.mem_nhds (hcl_sub_ball hu)))
        hg'_le (mem_closedBall_self hr_pos.le) hw
      rw [hg0, sub_zero, sub_zero] at hmv
      exact hmv.trans ((mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hw) hM_nn).trans_eq
        (mul_comm M r))
    have hfront_f : ∀ w ∈ frontier (Metric.ball (0 : ℂ) r), ‖deriv f w‖ ≤ M := fun w hw ↦ by
      have hw_sph : w ∈ Metric.sphere (0 : ℂ) r := frontier_ball_subset_sphere hw
      have hw_cl : w ∈ Metric.closedBall (0 : ℂ) r := sphere_subset_closedBall hw_sph
      have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := hcl_sub_ball hw_cl
      have hw_norm : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw_sph
      have hneh_w := hnehari w hw_ball
      rw [hw_norm] at hneh_w
      have hden_pos : 0 < 1 - r ^ 2 := by nlinarith
      have h1_mul : ((1 - ‖ψ w‖ ^ 2) / (1 - r ^ 2)) * ‖g w‖ ≤
          ((1 - ‖ψ w‖ ^ 2) / (1 - r ^ 2)) * (r * M) :=
        mul_le_mul_of_nonneg_left (hg_le w hw_cl)
          (div_nonneg (by nlinarith [hψ.norm_le_one hw_ball, norm_nonneg (ψ w)]) hden_pos.le)
      have h2_mul : ‖ψ w‖ * ‖deriv g w‖ ≤ ‖ψ w‖ * M :=
        mul_le_mul_of_nonneg_left (hg'_le w hw_cl) (norm_nonneg (ψ w))
      have h2r : 2 * r ≤ 1 - r ^ 2 := two_mul_le_one_sub_sq_of_le_sqrt_two_sub_one hr_pos.le hr
      have hβ_le : ‖ψ w‖ ≤ 1 := hψ.norm_le_one hw_ball
      have hβ_nn : 0 ≤ ‖ψ w‖ := norm_nonneg (ψ w)
      have hnum : (1 - ‖ψ w‖ ^ 2) * r + ‖ψ w‖ * (1 - r ^ 2) ≤ 1 - r ^ 2 := by
        have hfac : (1 - r ^ 2) - ((1 - ‖ψ w‖ ^ 2) * r + ‖ψ w‖ * (1 - r ^ 2)) =
            (1 - ‖ψ w‖) * ((1 - r ^ 2) - (1 + ‖ψ w‖) * r) := by ring
        have h2 : (1 + ‖ψ w‖) * r ≤ 1 - r ^ 2 := by nlinarith
        nlinarith [mul_nonneg (show 0 ≤ 1 - ‖ψ w‖ by linarith)
          (show 0 ≤ (1 - r ^ 2) - (1 + ‖ψ w‖) * r by linarith)]
      have hfrac : ((1 - ‖ψ w‖ ^ 2) / (1 - r ^ 2)) * r + ‖ψ w‖ ≤ 1 := by
        rw [div_mul_eq_mul_div, div_add' _ _ _ hden_pos.ne', div_le_one hden_pos]
        exact hnum
      have hcomb : ((1 - ‖ψ w‖ ^ 2) / (1 - r ^ 2)) * (r * M) + ‖ψ w‖ * M ≤ M := by
        calc ((1 - ‖ψ w‖ ^ 2) / (1 - r ^ 2)) * (r * M) + ‖ψ w‖ * M
            = (((1 - ‖ψ w‖ ^ 2) / (1 - r ^ 2)) * r + ‖ψ w‖) * M := by ring
          _ ≤ 1 * M := mul_le_mul_of_nonneg_right hfrac hM_nn
          _ = M := one_mul M
      linarith
    exact norm_le_of_forall_mem_frontier_norm_le isBounded_ball hf'_dc hfront_f
      (closure_ball (0 : ℂ) hr_pos.ne' ▸ hz)

/-- **MacGregor's 1967 Majorization Theorem (sphere supremum form).** If `IsMajorizedBy f g`,
`g 0 = 0`, `0 ≤ r`, and `r ≤ Real.sqrt 2 - 1`, then
`sSup ((fun w ↦ ‖deriv f w‖) '' Metric.sphere (0 : ℂ) r) ≤`
`sSup ((fun w ↦ ‖deriv g w‖) '' Metric.sphere (0 : ℂ) r)`. -/
theorem IsMajorizedBy.sup_sphere_norm_deriv_le {f g : ℂ → ℂ} (h : IsMajorizedBy f g)
    (hg0 : g 0 = 0) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ Real.sqrt 2 - 1) :
    sSup ((fun w ↦ ‖deriv f w‖) '' Metric.sphere (0 : ℂ) r) ≤
      sSup ((fun w ↦ ‖deriv g w‖) '' Metric.sphere (0 : ℂ) r) := by
  have hne : ((fun w ↦ ‖deriv f w‖) '' Metric.sphere (0 : ℂ) r).Nonempty := by
    refine ⟨‖deriv f (r : ℂ)‖, (r : ℂ), ?_, rfl⟩
    rw [mem_sphere_zero_iff_norm, norm_real, Real.norm_of_nonneg hr0]
  refine csSup_le hne ?_
  rintro _ ⟨w, hw, rfl⟩
  exact h.norm_deriv_le_sup_sphere hg0 hr0 hr (sphere_subset_closedBall hw)

/-- **Carathéodory–Dieudonné Theorem B.** If `f : ℂ → ℂ` is complex differentiable on
`Metric.ball (0 : ℂ) 1` with `f 0 = 0` and `‖f z‖ ≤ 1` for all `z ∈ Metric.ball (0 : ℂ) 1`, then
`‖deriv f z‖ ≤ 1` whenever `‖z‖ ≤ Real.sqrt 2 - 1`. -/
theorem norm_deriv_le_one_of_norm_le_one_of_map_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0)
    (hnorm : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) {z : ℂ}
    (hz : ‖z‖ ≤ Real.sqrt 2 - 1) : ‖deriv f z‖ ≤ 1 := by
  have hmaj : IsMajorizedBy f id := (isMajorizedBy_id_iff hf).mpr ⟨hf0, hnorm⟩
  have hbound := hmaj.norm_deriv_le_sup_sphere rfl (norm_nonneg z) hz
    (mem_closedBall_zero_iff.mpr le_rfl)
  have hsup : sSup ((fun w ↦ ‖deriv (id : ℂ → ℂ) w‖) '' Metric.sphere (0 : ℂ) ‖z‖) = 1 := by
    have himg :
        ((fun w ↦ ‖deriv (id : ℂ → ℂ) w‖) '' Metric.sphere (0 : ℂ) ‖z‖) = {(1 : ℝ)} := by
      ext x
      simp only [deriv_id, norm_one, mem_image, mem_sphere_zero_iff_norm, mem_singleton_iff]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl
        exact ⟨((‖z‖ : ℝ) : ℂ), by simp [norm_real], rfl⟩
    rw [himg, csSup_singleton]
  exact hbound.trans_eq hsup

/-- **Sharpness of `Real.sqrt 2 - 1` in Carathéodory–Dieudonné Theorem B and MacGregor's
majorization theorem.** For every real `r` with `Real.sqrt 2 - 1 < r` and `r < 1`, there exists
`f : ℂ → ℂ` complex differentiable on `Metric.ball (0 : ℂ) 1` with `f 0 = 0` and `‖f z‖ ≤ 1` on
`Metric.ball (0 : ℂ) 1` (hence `IsMajorizedBy f id`) such that `1 < ‖deriv f (r : ℂ)‖`. -/
theorem exists_norm_deriv_gt_one_of_sqrt_two_sub_one_lt {r : ℝ} (hr_lo : Real.sqrt 2 - 1 < r)
    (hr_hi : r < 1) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) ∧ f 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) ∧ 1 < ‖deriv f (r : ℂ)‖ := by
  have hr_pos : 0 < r := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith
  have hquad : 0 < r ^ 2 + 2 * r - 1 := by
    have h1 : Real.sqrt 2 < r + 1 := by linarith
    have hsq : 2 < (r + 1) ^ 2 := by
      calc 2 = (Real.sqrt 2) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
        _ < (r + 1) ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
    linarith
  let δ : ℝ := min (1 / 2) ((r ^ 2 + 2 * r - 1) / (2 * r ^ 2))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hquad (by positivity))
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  let a : ℝ := 1 - δ
  have ha_mem : a ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have ha_pos : 0 < a := by linarith
  have hψ : IsDiskSchur (diskMoebiusAdd a) := isDiskSchur_diskMoebiusAdd ha_mem
  let f : ℂ → ℂ := fun z ↦ z * diskMoebiusAdd a z
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    differentiableOn_id.mul hψ.differentiableOn
  have hf0 : f 0 = 0 := by simp [f]
  have hf_norm : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1 := fun z hz ↦ by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp hz).le).trans
      (hψ.norm_le_one hz)
  have har_pos : 0 < 1 + a * r := by positivity
  have hden_ne : 1 + (a : ℂ) * (r : ℂ) ≠ 0 := by exact_mod_cast har_pos.ne'
  have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr_pos.le]
    exact hr_hi
  have hψ_at : HasDerivAt (diskMoebiusAdd a) (deriv (diskMoebiusAdd a) (r : ℂ)) (r : ℂ) :=
    (hψ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hr_mem)).hasDerivAt
  have hf_at : HasDerivAt f (diskMoebiusAdd a (r : ℂ) + (r : ℂ) *
      deriv (diskMoebiusAdd a) (r : ℂ)) (r : ℂ) :=
    ((hasDerivAt_id' (r : ℂ)).fun_mul hψ_at).congr_deriv (by rw [one_mul])
  have hfd_eq : deriv f (r : ℂ) =
      (((a + 2 * r + a * r ^ 2) / (1 + a * r) ^ 2 : ℝ) : ℂ) := by
    rw [hf_at.deriv, deriv_diskMoebiusAdd hden_ne, diskMoebiusAdd_apply]
    push_cast
    field_simp [hden_ne]
    ring
  have hδ_le_quad : δ ≤ (r ^ 2 + 2 * r - 1) / (2 * r ^ 2) := min_le_right _ _
  have hquad_a : 0 < a * r ^ 2 + 2 * r - 1 := by
    have hmul : δ * r ^ 2 ≤ (r ^ 2 + 2 * r - 1) / 2 := by
      have h1 := mul_le_mul_of_nonneg_right hδ_le_quad (sq_nonneg r)
      have hr2_ne : r ^ 2 ≠ 0 := (sq_pos_of_pos hr_pos).ne'
      calc δ * r ^ 2 ≤ ((r ^ 2 + 2 * r - 1) / (2 * r ^ 2)) * r ^ 2 := h1
        _ = (r ^ 2 + 2 * r - 1) / 2 := by field_simp [hr2_ne]
    dsimp [a]
    linarith
  have hnum_gt : (1 + a * r) ^ 2 < a + 2 * r + a * r ^ 2 := by
    have hfac : (a + 2 * r + a * r ^ 2) - (1 + a * r) ^ 2 =
        (1 - a) * (a * r ^ 2 + 2 * r - 1) := by ring
    have hpos : 0 < (1 - a) * (a * r ^ 2 + 2 * r - 1) :=
      mul_pos (by dsimp [a]; linarith) hquad_a
    linarith
  have hval_gt : 1 < (a + 2 * r + a * r ^ 2) / (1 + a * r) ^ 2 :=
    (one_lt_div (sq_pos_of_pos har_pos)).mpr hnum_gt
  refine ⟨f, hf_diff, hf0, hf_norm, ?_⟩
  rw [hfd_eq, norm_real, Real.norm_of_nonneg (by positivity)]
  exact hval_gt

end NehariAndMacGregor

end Complex
