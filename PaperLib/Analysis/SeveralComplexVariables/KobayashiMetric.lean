/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Infinitesimal Kobayashi–Royden Metric on Open Domains and Balls

This module defines the infinitesimal Kobayashi–Royden metric `Complex.kobayashiMetric` on subsets
of an arbitrary complex normed space `E`, establishes its fundamental functorial, monotonicity,
biholomorphic invariance, and complex-homogeneity properties, constructs Rudin's explicit
automorphisms `Complex.ballAutomorphism` of the unit ball on arbitrary complex inner product spaces,
and computes the exact Kobayashi–Royden metric of arbitrary Euclidean balls
(`Complex.kobayashiMetric_ball`) together with the upper bound `Complex.kobayashiMetric_ball_le`.

## Main declarations

* `Complex.kobayashiMetric`, `Complex.kobayashiMetric_def`, `Complex.kobayashiMetric_nonneg`,
  `Complex.kobayashiMetric_zero`, `Complex.kobayashiMetric_le_of_ball_subset`.
* `Complex.kobayashiMetric_mono`, `Complex.kobayashiMetric_comp_le`,
  `Complex.kobayashiMetric_biholomorph_eq`, `Complex.kobayashiMetric_smul`,
  `Complex.kobayashiMetric_univ`.
* `Complex.ballProjCLM`, `Complex.ballAutomorphism`: Rudin's explicit ball automorphism fixing the
  origin-shift point `w` inside `ball (0 : E) 1` on any complex inner product space.
* `Complex.kobayashiMetric_ball_zero_one`, `Complex.kobayashiMetric_ball`,
  `Complex.kobayashiMetric_ball_le`, `Complex.kobayashiMetric_ball_zero_one_complex`.
* `Complex.kobayashiMetric_ball_finTwo_radial_ne_tangential`: anisotropy of the Kobayashi–Royden
  metric on the unit ball in `ℂ²`.

## References

* P. V. Dovbush, *Generalization of Lohwater-Pommerenke's Theorem*, arXiv:2303.10246 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set
open scoped ComplexConjugate InnerProductSpace Topology

namespace Complex

section GeneralMetric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The **infinitesimal Kobayashi–Royden metric** `K_U(z, v)` of a subset `U ⊆ E` at `z ∈ U`
in the tangent direction `v ∈ E`: the infimum of `α > 0` for which there exists a holomorphic disc
`g : B(0, 1) → U` with `g 0 = z` and `g' 0 = α⁻¹ • v`. Outside `U` (when the admissible set is
empty) the infimum defaults to `0` by completeness of `ℝ`. -/
noncomputable def kobayashiMetric (U : Set E) (z v : E) : ℝ :=
  sInf {α : ℝ | 0 < α ∧ ∃ g : ℂ → E, DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
    MapsTo g (ball (0 : ℂ) 1) U ∧ g 0 = z ∧ deriv g 0 = α⁻¹ • v}

theorem kobayashiMetric_def (U : Set E) (z v : E) :
    kobayashiMetric U z v =
      sInf {α : ℝ | 0 < α ∧ ∃ g : ℂ → E, DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
        MapsTo g (ball (0 : ℂ) 1) U ∧ g 0 = z ∧ deriv g 0 = α⁻¹ • v} :=
  rfl

/-- The infinitesimal Kobayashi–Royden metric is always nonnegative. -/
theorem kobayashiMetric_nonneg (U : Set E) (z v : E) : 0 ≤ kobayashiMetric U z v := by
  rw [kobayashiMetric_def]
  exact Real.sInf_nonneg fun α hα ↦ hα.1.le

/-- When `z ∈ U`, the admissible set for `(U, z, 0)` is all `α > 0`, so `K_U(z, 0) = 0`. -/
@[simp]
theorem kobayashiMetric_zero {U : Set E} {z : E} (hz : z ∈ U) :
    kobayashiMetric U z 0 = 0 := by
  rw [kobayashiMetric_def]
  refine le_antisymm ?_ (Real.sInf_nonneg fun α hα ↦ hα.1.le)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hmem : (ε / 2) ∈ {α : ℝ | 0 < α ∧ ∃ g : ℂ → E, DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      MapsTo g (ball (0 : ℂ) 1) U ∧ g 0 = z ∧ deriv g 0 = α⁻¹ • (0 : E)} := by
    refine ⟨half_pos hε, fun _ ↦ z, differentiableOn_const z, fun _ _ ↦ hz, rfl, ?_⟩
    simp
  have hbd : BddBelow {α : ℝ | 0 < α ∧ ∃ g : ℂ → E, DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      MapsTo g (ball (0 : ℂ) 1) U ∧ g 0 = z ∧ deriv g 0 = α⁻¹ • (0 : E)} :=
    ⟨0, fun _ hα ↦ hα.1.le⟩
  linarith [csInf_le hbd hmem]

/-- If `ball z r ⊆ U` with `0 < r`, then `z` has a nonempty admissible disc family and
`K_U(z, v) ≤ ‖v‖ / r`. -/
theorem kobayashiMetric_admissible_nonempty_and_le {U : Set E} {z : E} {r : ℝ} (hr : 0 < r)
    (hball : ball z r ⊆ U) (v : E) :
    {α : ℝ | 0 < α ∧ ∃ g : ℂ → E, DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
        MapsTo g (ball (0 : ℂ) 1) U ∧ g 0 = z ∧ deriv g 0 = α⁻¹ • v}.Nonempty ∧
      kobayashiMetric U z v ≤ ‖v‖ / r := by
  by_cases hv : v = 0
  · subst hv
    refine ⟨⟨1, one_pos, fun _ ↦ z, differentiableOn_const z,
        fun _ _ ↦ hball (mem_ball_self hr), rfl, by simp⟩, ?_⟩
    rw [kobayashiMetric_zero (hball (mem_ball_self hr)), norm_zero, zero_div]
  · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let c : ℝ := r / ‖v‖
    have hc : 0 < c := div_pos hr hvpos
    let α : ℝ := ‖v‖ / r
    have hα : 0 < α := div_pos hvpos hr
    have hc_eq : c = α⁻¹ := (inv_div ‖v‖ r).symm
    let g : ℂ → E := fun ζ ↦ z + ((c : ℂ) * ζ) • v
    have hgd : Differentiable ℂ g :=
      ((differentiable_id.const_mul (c : ℂ)).smul_const v).const_add z
    have hmaps : MapsTo g (ball (0 : ℂ) 1) U := fun ζ hζ ↦ hball <| by
      rw [mem_ball_zero_iff] at hζ
      rw [mem_ball, dist_eq_norm, show g ζ - z = ((c : ℂ) * ζ) • v by simp [g], norm_smul,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, mul_assoc, mul_comm ‖ζ‖ ‖v‖,
        ← mul_assoc]
      have hcv : c * ‖v‖ = r := div_mul_cancel₀ r hvpos.ne'
      rw [hcv]
      exact (mul_lt_mul_of_pos_left hζ hr).trans_eq (mul_one r)
    have hder : HasDerivAt g (c • v) 0 := by
      have hlin : HasDerivAt (fun ζ : ℂ ↦ ((c : ℂ) * ζ) • v) (c • v) 0 := by
        simpa [Complex.coe_smul] using ((hasDerivAt_id (0 : ℂ)).const_mul (c : ℂ)).smul_const v
      exact hlin.const_add z
    have hmem : α ∈ {α : ℝ | 0 < α ∧ ∃ g : ℂ → E, DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
        MapsTo g (ball (0 : ℂ) 1) U ∧ g 0 = z ∧ deriv g 0 = α⁻¹ • v} :=
      ⟨hα, g, hgd.differentiableOn, hmaps, by simp [g], by rw [hder.deriv, ← hc_eq]⟩
    have hbd : BddBelow {α : ℝ | 0 < α ∧ ∃ g : ℂ → E, DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
        MapsTo g (ball (0 : ℂ) 1) U ∧ g 0 = z ∧ deriv g 0 = α⁻¹ • v} :=
      ⟨0, fun _ h ↦ h.1.le⟩
    exact ⟨⟨α, hmem⟩, (csInf_le hbd hmem).trans_eq rfl⟩

/-- If `ball z r ⊆ U` with `0 < r`, then `K_U(z, v) ≤ ‖v‖ / r`. -/
theorem kobayashiMetric_le_of_ball_subset {U : Set E} {z : E} {r : ℝ} (hr : 0 < r)
    (hball : ball z r ⊆ U) (v : E) : kobayashiMetric U z v ≤ ‖v‖ / r :=
  (kobayashiMetric_admissible_nonempty_and_le hr hball v).2

/-- When `U` is a neighborhood of `z`, the admissible disc family for `(U, z, v)` is nonempty. -/
theorem kobayashiMetric_admissible_nonempty {U : Set E} {z : E} (hU : U ∈ 𝓝 z) (v : E) :
    {α : ℝ | 0 < α ∧ ∃ g : ℂ → E, DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      MapsTo g (ball (0 : ℂ) 1) U ∧ g 0 = z ∧ deriv g 0 = α⁻¹ • v}.Nonempty := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  exact (kobayashiMetric_admissible_nonempty_and_le hr hball v).1

/-- **Monotonicity of `Complex.kobayashiMetric`**: enlarging the domain decreases the Kobayashi
metric at every interior point. -/
theorem kobayashiMetric_mono {U V : Set E} {z : E} (hU : U ∈ 𝓝 z) (hUV : U ⊆ V) (v : E) :
    kobayashiMetric V z v ≤ kobayashiMetric U z v := by
  rw [kobayashiMetric_def, kobayashiMetric_def]
  refine csInf_le_csInf ⟨0, fun _ h ↦ h.1.le⟩ (kobayashiMetric_admissible_nonempty hU v) ?_
  rintro α ⟨hα, g, hg, hmaps, hg0, hder⟩
  exact ⟨hα, g, hg, hmaps.mono_right hUV, hg0, hder⟩

/-- **Distance-decreasing property of `Complex.kobayashiMetric`**: holomorphic maps contract the
infinitesimal Kobayashi–Royden metric. -/
theorem kobayashiMetric_comp_le {U : Set E} {V : Set F} {f : E → F} {z : E}
    (hU : IsOpen U) (hz : z ∈ U) (hf : DifferentiableOn ℂ f U) (hmaps : MapsTo f U V) (v : E) :
    kobayashiMetric V (f z) (fderiv ℂ f z v) ≤ kobayashiMetric U z v := by
  rw [kobayashiMetric_def, kobayashiMetric_def]
  refine csInf_le_csInf ⟨0, fun _ h ↦ h.1.le⟩
    (kobayashiMetric_admissible_nonempty (hU.mem_nhds hz) v) ?_
  rintro α ⟨hα, g, hg, hgmaps, hg0, hder⟩
  refine ⟨hα, f ∘ g, hf.comp hg hgmaps, hmaps.comp hgmaps, by simp [hg0], ?_⟩
  have hf_at : HasFDerivAt f (fderiv ℂ f z) z := (hf.differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  have hg_at : HasDerivAt g (α⁻¹ • v) 0 := by
    rw [← hder]
    exact (hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
  rw [← hg0] at hf_at
  have hcomp : HasDerivAt (f ∘ g) (fderiv ℂ f (g 0) (α⁻¹ • v)) 0 := hf_at.comp_hasDerivAt 0 hg_at
  simpa [hg0, map_smul] using hcomp.deriv

/-- **Biholomorphic invariance of `Complex.kobayashiMetric`**: mutually inverse holomorphic maps
between open sets preserve the infinitesimal Kobayashi–Royden metric. -/
theorem kobayashiMetric_biholomorph_eq {U : Set E} {V : Set F} {f : E → F} {g : F → E} {z : E}
    (hU : IsOpen U) (hV : IsOpen V) (hz : z ∈ U)
    (hf : DifferentiableOn ℂ f U) (hfm : MapsTo f U V)
    (hg : DifferentiableOn ℂ g V) (hgm : MapsTo g V U)
    (hgf : LeftInvOn g f U) (v : E) :
    kobayashiMetric V (f z) (fderiv ℂ f z v) = kobayashiMetric U z v := by
  refine le_antisymm (kobayashiMetric_comp_le hU hz hf hfm v) ?_
  have hcomp_eq : (g ∘ f) =ᶠ[𝓝 z] id :=
    eventuallyEq_of_mem (hU.mem_nhds hz) fun y hy ↦ hgf hy
  have hf_at : HasFDerivAt f (fderiv ℂ f z) z := (hf.differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  have hg_at : HasFDerivAt g (fderiv ℂ g (f z)) (f z) :=
    (hg.differentiableAt (hV.mem_nhds (hfm hz))).hasFDerivAt
  have hderiv_id : (fderiv ℂ g (f z)).comp (fderiv ℂ f z) = ContinuousLinearMap.id ℂ E := by
    have hd := (hg_at.comp z hf_at).fderiv
    rw [hcomp_eq.fderiv_eq, fderiv_id] at hd
    exact hd.symm
  have hvec : fderiv ℂ g (f z) (fderiv ℂ f z v) = v := by
    simpa [ContinuousLinearMap.comp_apply] using congrFun (congrArg DFunLike.coe hderiv_id) v
  have hback := kobayashiMetric_comp_le hV (hfm hz) hg hgm (fderiv ℂ f z v)
  rwa [hgf hz, hvec] at hback

private lemma kobayashiMetric_smul_le {U : Set E} {z : E} (hU : U ∈ 𝓝 z) {c : ℂ}
    (hc : c ≠ 0) (v : E) :
    kobayashiMetric U z (c • v) ≤ ‖c‖ * kobayashiMetric U z v := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rw [← div_le_iff₀' hc_pos, kobayashiMetric_def]
  refine le_csInf (kobayashiMetric_admissible_nonempty hU v) ?_
  rintro α ⟨hα, g, hg, hmaps, hg0, hder⟩
  rw [div_le_iff₀ hc_pos, mul_comm α ‖c‖]
  let u : ℂ := c / (‖c‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    simp [u, div_self hc_pos.ne']
  have hrot_maps : MapsTo (fun ζ ↦ g (u * ζ)) (ball (0 : ℂ) 1) U := fun ζ hζ ↦ hmaps <| by
    simpa [mem_ball_zero_iff, norm_mul, hu_norm] using hζ
  have hrot_diff : DifferentiableOn ℂ (fun ζ ↦ g (u * ζ)) (ball (0 : ℂ) 1) :=
    hg.comp (differentiable_id.const_mul u).differentiableOn fun ζ hζ ↦ by
      simpa [mem_ball_zero_iff, norm_mul, hu_norm] using hζ
  have hrot_der : HasDerivAt (fun ζ ↦ g (u * ζ)) (u • deriv g 0) 0 := by
    have hg0_at : DifferentiableAt ℂ g (u * 0) := by
      simpa using hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hd_g : HasDerivAt g (deriv g 0) (u * 0) := by simpa using hg0_at.hasDerivAt
    have hd_mul : HasDerivAt (fun ζ : ℂ ↦ u * ζ) u 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul u
    exact hd_g.scomp 0 hd_mul
  have hsmul_inv : (‖c‖ * α)⁻¹ • (c • v) = u • (α⁻¹ • v) := by
    rw [← Complex.coe_smul (‖c‖ * α)⁻¹, ← Complex.coe_smul α⁻¹, smul_smul, smul_smul]
    congr 1
    have hnormc : ((‖c‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have hαc : ((α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    simp only [u, Complex.ofReal_mul, Complex.ofReal_inv]
    field_simp
  refine csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨mul_pos hc_pos hα, fun ζ ↦ g (u * ζ),
    hrot_diff, hrot_maps, by simp [hg0], ?_⟩
  rw [hrot_der.deriv, hder, hsmul_inv]

/-- **Complex homogeneity of `Complex.kobayashiMetric`**: `K_U(z, c • v) = ‖c‖ * K_U(z, v)`. -/
theorem kobayashiMetric_smul {U : Set E} {z : E} (hU : U ∈ 𝓝 z) (c : ℂ) (v : E) :
    kobayashiMetric U z (c • v) = ‖c‖ * kobayashiMetric U z v := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, norm_zero, zero_mul, kobayashiMetric_zero (mem_of_mem_nhds hU)]
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hle := kobayashiMetric_smul_le hU hc v
    have hrev := kobayashiMetric_smul_le hU (inv_ne_zero hc) (c • v)
    rw [inv_smul_smul₀ hc, norm_inv] at hrev
    have hmul : ‖c‖ * kobayashiMetric U z v ≤ kobayashiMetric U z (c • v) := by
      have := mul_le_mul_of_nonneg_left hrev hc_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at this
    exact le_antisymm hle hmul

/-- On the entire ambient space `E`, the infinitesimal Kobayashi–Royden metric vanishes
identically. -/
@[simp]
theorem kobayashiMetric_univ (z v : E) : kobayashiMetric (Set.univ : Set E) z v = 0 := by
  refine le_antisymm ?_ (kobayashiMetric_nonneg _ _ _)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hle := kobayashiMetric_le_of_ball_subset (U := (Set.univ : Set E)) (z := z)
    (r := (‖v‖ + 1) / (ε / 2)) (by positivity) (subset_univ _) v
  have hbd : ‖v‖ / ((‖v‖ + 1) / (ε / 2)) < ε := by
    rw [div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  linarith

end GeneralMetric

section BallAutomorphism

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Rank-one orthogonal projection along `w` in a complex inner product space (evaluated as `0`
when `w = 0`). -/
noncomputable def ballProjCLM (w : E) : E →L[ℂ] E :=
  ((((‖w‖ ^ 2 : ℝ) : ℂ)⁻¹ • innerSL ℂ w)).smulRight w

theorem ballProjCLM_apply (w u : E) :
    ballProjCLM w u = ((((‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) * ⟪w, u⟫_ℂ) • w := by
  simp [ballProjCLM, innerSL_apply_apply]

@[simp]
theorem ballProjCLM_zero : ballProjCLM (0 : E) = 0 := by
  ext u
  simp [ballProjCLM_apply]

@[simp]
theorem ballProjCLM_self (w : E) : ballProjCLM w w = w := by
  by_cases hw : w = 0
  · subst hw; simp
  · rw [ballProjCLM_apply, inner_self_eq_norm_sq_to_K]
    simp [norm_ne_zero_iff.mpr hw]

@[simp]
theorem ballProjCLM_idem (w u : E) : ballProjCLM w (ballProjCLM w u) = ballProjCLM w u := by
  calc
    ballProjCLM w (ballProjCLM w u)
        = ballProjCLM w ((((‖w‖ ^ 2 : ℝ) : ℂ)⁻¹ * ⟪w, u⟫_ℂ) • w) := by
          rw [ballProjCLM_apply (u := u)]
    _ = (((‖w‖ ^ 2 : ℝ) : ℂ)⁻¹ * ⟪w, u⟫_ℂ) • ballProjCLM w w := map_smul _ _ _
    _ = (((‖w‖ ^ 2 : ℝ) : ℂ)⁻¹ * ⟪w, u⟫_ℂ) • w := by rw [ballProjCLM_self]
    _ = ballProjCLM w u := (ballProjCLM_apply w u).symm

/-- `Complex.ballProjCLM w u` is orthogonal to `v - Complex.ballProjCLM w v`. -/
theorem inner_ballProjCLM_sub (w u v : E) : ⟪ballProjCLM w u, v - ballProjCLM w v⟫_ℂ = 0 := by
  by_cases hw : w = 0
  · subst hw; simp
  · have hnorm : ((‖w‖ : ℂ) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))
    rw [ballProjCLM_apply, inner_sub_right, inner_smul_left, inner_smul_left,
      ballProjCLM_apply, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp only [Complex.ofReal_pow]
    simp [mul_assoc, mul_left_comm, hnorm]

private lemma inner_self_sub_ballProjCLM (w v : E) :
    ⟪w, v - ballProjCLM w v⟫_ℂ = 0 := by
  calc
    ⟪w, v - ballProjCLM w v⟫_ℂ
        = ⟪ballProjCLM w w, v - ballProjCLM w v⟫_ℂ := by rw [ballProjCLM_self]
    _ = 0 := inner_ballProjCLM_sub w w v

/-- Orthogonal decomposition of inner products relative to `Complex.ballProjCLM w`. -/
theorem inner_sub_ballProjCLM_sub (w u v : E) :
    ⟪u - ballProjCLM w u, v - ballProjCLM w v⟫_ℂ =
      ⟪u, v⟫_ℂ - ⟪ballProjCLM w u, ballProjCLM w v⟫_ℂ := by
  rw [inner_sub_left, inner_ballProjCLM_sub w u v, sub_zero, inner_sub_right]
  have h1 : ⟪u, ballProjCLM w v⟫_ℂ = ⟪ballProjCLM w u, ballProjCLM w v⟫_ℂ := by
    have h0 := inner_ballProjCLM_sub w v u
    have h0c := congrArg (starRingEnd ℂ) h0
    rw [inner_conj_symm, map_zero, inner_sub_left, sub_eq_zero] at h0c
    exact h0c
  rw [h1]

/-- Squared-norm scaling identity `‖w‖ ^ 2 * ‖ballProjCLM w v‖ ^ 2 = ‖⟪w, v⟫_ℂ‖ ^ 2`. -/
theorem norm_sq_mul_norm_ballProjCLM_sq (w v : E) :
    ‖w‖ ^ 2 * ‖ballProjCLM w v‖ ^ 2 = ‖⟪w, v⟫_ℂ‖ ^ 2 := by
  by_cases hw : w = 0
  · subst hw; simp
  · have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    rw [ballProjCLM_apply, norm_smul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), mul_pow, mul_pow, inv_pow]
    field_simp

/-- Squared norm of `Complex.ballProjCLM w v` when `w ≠ 0`. -/
theorem norm_ballProjCLM_sq {w : E} (hw : w ≠ 0) (v : E) :
    ‖ballProjCLM w v‖ ^ 2 = ‖⟪w, v⟫_ℂ‖ ^ 2 / ‖w‖ ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)), mul_comm]
  exact norm_sq_mul_norm_ballProjCLM_sq w v

/-- Pythagorean identity for `v - Complex.ballProjCLM w v`. -/
theorem norm_sub_ballProjCLM_sq (w v : E) :
    ‖v - ballProjCLM w v‖ ^ 2 = ‖v‖ ^ 2 - ‖ballProjCLM w v‖ ^ 2 := by
  have hortho : ⟪ballProjCLM w v, v - ballProjCLM w v⟫_ℂ = 0 := inner_ballProjCLM_sub w v v
  have hsq : ‖v‖ ^ 2 = ‖ballProjCLM w v + (v - ballProjCLM w v)‖ ^ 2 := by
    congr 1; abel_nf
  rw [hsq, norm_add_sq (𝕜 := ℂ), hortho]
  simp

/-- Rudin's explicit holomorphic automorphism of the open unit ball `ball (0 : E) 1` on any
complex inner product space, swapping `w` and `0`. -/
noncomputable def ballAutomorphism (w z : E) : E :=
  (1 - ⟪w, z⟫_ℂ)⁻¹ •
    (w - ballProjCLM w z - (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) • (z - ballProjCLM w z))

theorem ballAutomorphism_def (w z : E) :
    ballAutomorphism w z = (1 - ⟪w, z⟫_ℂ)⁻¹ •
      (w - ballProjCLM w z - (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) • (z - ballProjCLM w z)) :=
  rfl

/-- `Complex.ballAutomorphism w` maps `0` to `w`. -/
@[simp]
theorem ballAutomorphism_zero (w : E) : ballAutomorphism w 0 = w := by
  simp [ballAutomorphism_def]

/-- `Complex.ballAutomorphism w` maps `w` to `0`. -/
@[simp]
theorem ballAutomorphism_self (w : E) : ballAutomorphism w w = 0 := by
  simp [ballAutomorphism_def]

private lemma one_sub_inner_ne_zero_of_lt_one {w z : E} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    1 - ⟪w, z⟫_ℂ ≠ 0 := by
  intro h
  have h1 : ‖⟪w, z⟫_ℂ‖ = 1 := by
    have : ⟪w, z⟫_ℂ = 1 := (sub_eq_zero.mp h).symm
    simp [this]
  have hle : ‖⟪w, z⟫_ℂ‖ ≤ ‖w‖ * ‖z‖ := norm_inner_le_norm w z
  nlinarith [norm_nonneg w, norm_nonneg z]

/-- Exact Möbius ball defect identity for `Complex.ballAutomorphism`. -/
theorem one_sub_norm_sq_ballAutomorphism {w z : E} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    1 - ‖ballAutomorphism w z‖ ^ 2 =
      (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - ⟪w, z⟫_ℂ‖ ^ 2 := by
  have hden : 1 - ⟪w, z⟫_ℂ ≠ 0 := one_sub_inner_ne_zero_of_lt_one hw hz
  have hden_pos : 0 < ‖1 - ⟪w, z⟫_ℂ‖ ^ 2 := pow_pos (norm_pos_iff.mpr hden) 2
  let s : ℝ := Real.sqrt (1 - ‖w‖ ^ 2)
  have hs_nn : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hs_sq : s ^ 2 = 1 - ‖w‖ ^ 2 := Real.sq_sqrt hs_nn
  let N : E := w - ballProjCLM w z - (s : ℂ) • (z - ballProjCLM w z)
  have hnorm_phi : ‖ballAutomorphism w z‖ ^ 2 = ‖N‖ ^ 2 / ‖1 - ⟪w, z⟫_ℂ‖ ^ 2 := by
    rw [ballAutomorphism_def, norm_smul, norm_inv, mul_pow, inv_pow, inv_mul_eq_div]
  have hN_sq :
      ‖N‖ ^ 2 = ‖w - ballProjCLM w z‖ ^ 2 + s ^ 2 * ‖z - ballProjCLM w z‖ ^ 2 := by
    have hortho : ⟪w - ballProjCLM w z, -((s : ℂ) • (z - ballProjCLM w z))⟫_ℂ = 0 := by
      rw [inner_neg_right, inner_smul_right, inner_sub_left, inner_self_sub_ballProjCLM,
        inner_ballProjCLM_sub, sub_self, mul_zero, neg_zero]
    have hN_eq : N = (w - ballProjCLM w z) + -((s : ℂ) • (z - ballProjCLM w z)) := by
      dsimp [N]; abel
    rw [hN_eq, norm_add_sq (𝕜 := ℂ), hortho]
    simp [norm_smul, mul_pow]
  have hdiff_w :
      ‖w - ballProjCLM w z‖ ^ 2 = ‖w‖ ^ 2 - 2 * (⟪w, z⟫_ℂ).re + ‖ballProjCLM w z‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ)]
    have him : ⟪w, ballProjCLM w z⟫_ℂ = ⟪w, z⟫_ℂ :=
      (sub_eq_zero.mp (by simpa [inner_sub_right] using inner_self_sub_ballProjCLM w z)).symm
    rw [him]
    rfl
  have hden_sq : ‖1 - ⟪w, z⟫_ℂ‖ ^ 2 = 1 - 2 * (⟪w, z⟫_ℂ).re + ‖⟪w, z⟫_ℂ‖ ^ 2 := by
    have h := norm_sub_sq (𝕜 := ℂ) (1 : ℂ) ⟪w, z⟫_ℂ
    simpa [Complex.inner] using h
  have hcross :
      (1 - ‖w‖ ^ 2) * ‖ballProjCLM w z‖ ^ 2 = ‖ballProjCLM w z‖ ^ 2 - ‖⟪w, z⟫_ℂ‖ ^ 2 := by
    have hP := norm_sq_mul_norm_ballProjCLM_sq w z
    linarith [hP]
  rw [hnorm_phi, one_sub_div hden_pos.ne', hN_sq, hs_sq, norm_sub_ballProjCLM_sq, hdiff_w,
    hden_sq]
  congr 1
  linarith [hcross]

/-- `Complex.ballAutomorphism w` maps `ball 0 1` into `ball 0 1` whenever `w ∈ ball 0 1`. -/
theorem mapsTo_ballAutomorphism {w : E} (hw : w ∈ ball (0 : E) 1) :
    MapsTo (ballAutomorphism w) (ball (0 : E) 1) (ball (0 : E) 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at hw hz ⊢
  have hdef := one_sub_norm_sq_ballAutomorphism hw hz
  have hpos : 0 < 1 - ‖ballAutomorphism w z‖ ^ 2 := by
    rw [hdef]
    have h1 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have h2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have h3 : 0 < ‖1 - ⟪w, z⟫_ℂ‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr (one_sub_inner_ne_zero_of_lt_one hw hz)) 2
    positivity
  nlinarith [norm_nonneg (ballAutomorphism w z)]

private lemma hasFDerivAt_ballAutomorphism_aux {w z : E} (hden : 1 - ⟪w, z⟫_ℂ ≠ 0) :
    HasFDerivAt (ballAutomorphism w)
      ((1 - ⟪w, z⟫_ℂ)⁻¹ •
          (-ballProjCLM w -
            (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) • (ContinuousLinearMap.id ℂ E - ballProjCLM w)) +
        ((ContinuousLinearMap.toSpanSingleton ℂ (-((1 - ⟪w, z⟫_ℂ) ^ 2)⁻¹)).comp
          (-innerSL ℂ w)).smulRight
          (w - ballProjCLM w z - (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) • (z - ballProjCLM w z))) z := by
  have hD : HasFDerivAt (fun x ↦ 1 - ⟪w, x⟫_ℂ) (-innerSL ℂ w) z := by
    have h : HasFDerivAt (fun x ↦ 1 - innerSL ℂ w x) (-innerSL ℂ w) z :=
      ((innerSL ℂ w).hasFDerivAt (x := z)).const_sub (1 : ℂ)
    simpa only [innerSL_apply_apply] using h
  have hDinv : HasFDerivAt (fun x ↦ (1 - ⟪w, x⟫_ℂ)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℂ (-((1 - ⟪w, z⟫_ℂ) ^ 2)⁻¹)).comp (-innerSL ℂ w)) z :=
    (hasFDerivAt_inv hden).comp z hD
  have hN : HasFDerivAt
      (fun x ↦ w - ballProjCLM w x - (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) • (x - ballProjCLM w x))
      (-ballProjCLM w -
        (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) • (ContinuousLinearMap.id ℂ E - ballProjCLM w)) z := by
    have h1 : HasFDerivAt (fun x ↦ w - ballProjCLM w x) (-ballProjCLM w) z :=
      (ballProjCLM w).hasFDerivAt.const_sub w
    have h2 : HasFDerivAt (fun x ↦ (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) • (x - ballProjCLM w x))
        ((Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) • (ContinuousLinearMap.id ℂ E - ballProjCLM w)) z :=
      ((hasFDerivAt_id z).fun_sub (ballProjCLM w).hasFDerivAt).const_smul _
    exact h1.fun_sub h2
  exact hDinv.fun_smul hN

/-- `Complex.ballAutomorphism w` is complex differentiable on `ball (0 : E) 1` when
`w ∈ ball 0 1`. -/
theorem differentiableOn_ballAutomorphism {w : E} (hw : w ∈ ball (0 : E) 1) :
    DifferentiableOn ℂ (ballAutomorphism w) (ball (0 : E) 1) := by
  rw [mem_ball_zero_iff] at hw
  intro z hz
  rw [mem_ball_zero_iff] at hz
  exact (hasFDerivAt_ballAutomorphism_aux
    (one_sub_inner_ne_zero_of_lt_one hw hz)).differentiableAt.differentiableWithinAt

private lemma hasFDerivAt_ballAutomorphism_self {w : E} (hw : ‖w‖ < 1) :
    HasFDerivAt (ballAutomorphism w)
      ((1 - ‖w‖ ^ 2 : ℝ)⁻¹ •
        (-ballProjCLM w -
          (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) • (ContinuousLinearMap.id ℂ E - ballProjCLM w))) w := by
  have hden : 1 - ⟪w, w⟫_ℂ ≠ 0 := one_sub_inner_ne_zero_of_lt_one hw hw
  have hden_eq : (1 - ⟪w, w⟫_ℂ)⁻¹ = (((1 - ‖w‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have haux := hasFDerivAt_ballAutomorphism_aux hden
  have hzero :
      w - ballProjCLM w w - (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) • (w - ballProjCLM w w) = 0 := by
    simp
  rw [hzero, ContinuousLinearMap.smulRight_zero, add_zero, hden_eq,
    Complex.coe_smul (1 - ‖w‖ ^ 2 : ℝ)⁻¹] at haux
  exact haux

private lemma hasFDerivAt_ballAutomorphism_zero {w : E} :
    HasFDerivAt (ballAutomorphism w)
      (-(1 - ‖w‖ ^ 2 : ℝ) • ballProjCLM w -
        (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) • (ContinuousLinearMap.id ℂ E - ballProjCLM w)) 0 := by
  have hden : 1 - ⟪w, (0 : E)⟫_ℂ ≠ 0 := by simp
  have haux := hasFDerivAt_ballAutomorphism_aux hden
  refine haux.congr_fderiv ?_
  ext v
  simp only [inner_zero_right, sub_zero, inv_one, one_smul, map_zero, smul_zero,
    one_pow, add_apply, sub_apply, smul_apply, neg_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, smul_eq_mul, mul_neg]
  by_cases hw0 : w = 0
  · subst hw0; simp
  · have hnorm : ((‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw0))
    have hP : ⟪w, v⟫_ℂ • w = ((‖w‖ ^ 2 : ℝ) : ℂ) • ballProjCLM w v := by
      rw [ballProjCLM_apply, smul_smul, ← mul_assoc, mul_inv_cancel₀ hnorm, one_mul]
    simp only [neg_neg, mul_one, ← Complex.coe_smul, Complex.ofReal_pow, hP]
    module

/-- Norm of the Fréchet derivative of `Complex.ballAutomorphism w` at `w`. -/
theorem norm_fderiv_ballAutomorphism_self {w : E} (hw : ‖w‖ < 1) (v : E) :
    ‖fderiv ℂ (ballAutomorphism w) w v‖ =
      Real.sqrt ((1 - ‖w‖ ^ 2) * ‖v‖ ^ 2 + ‖⟪w, v⟫_ℂ‖ ^ 2) / (1 - ‖w‖ ^ 2) := by
  have hden_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  rw [(hasFDerivAt_ballAutomorphism_self hw).fderiv]
  simp only [smul_apply, sub_apply, neg_apply, ContinuousLinearMap.id_apply, norm_smul, norm_inv,
    Real.norm_of_nonneg hden_pos.le, inv_mul_eq_div]
  congr 1
  have hortho :
      ⟪-ballProjCLM w v, -((Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) • (v - ballProjCLM w v))⟫_ℂ = 0 := by
    rw [inner_neg_left, inner_neg_right, neg_neg, inner_smul_right, inner_ballProjCLM_sub, mul_zero]
  have hsq :
      ‖-ballProjCLM w v - (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) • (v - ballProjCLM w v)‖ ^ 2 =
        (1 - ‖w‖ ^ 2) * ‖v‖ ^ 2 + ‖⟪w, v⟫_ℂ‖ ^ 2 := by
    rw [sub_eq_add_neg, norm_add_sq (𝕜 := ℂ), hortho]
    simp only [map_zero, mul_zero, add_zero, norm_neg, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hden_pos.le,
      norm_sub_ballProjCLM_sq]
    linarith [norm_sq_mul_norm_ballProjCLM_sq w v]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

end BallAutomorphism

section BallFormula

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Exact infinitesimal Kobayashi–Royden metric on the unit ball** of any complex inner product
space. -/
theorem kobayashiMetric_ball_zero_one {w : E} (hw_mem : w ∈ ball (0 : E) 1) (v : E) :
    kobayashiMetric (ball (0 : E) 1) w v =
      Real.sqrt ((1 - ‖w‖ ^ 2) * ‖v‖ ^ 2 + ‖⟪w, v⟫_ℂ‖ ^ 2) / (1 - ‖w‖ ^ 2) := by
  have hw : ‖w‖ < 1 := mem_ball_zero_iff.mp hw_mem
  have hden_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  let rhs : ℝ := Real.sqrt ((1 - ‖w‖ ^ 2) * ‖v‖ ^ 2 + ‖⟪w, v⟫_ℂ‖ ^ 2) / (1 - ‖w‖ ^ 2)
  have hlow : rhs ≤ kobayashiMetric (ball (0 : E) 1) w v := by
    rw [kobayashiMetric_def]
    refine le_csInf (kobayashiMetric_admissible_nonempty (isOpen_ball.mem_nhds hw_mem) v) ?_
    rintro α ⟨hα, g, hg, hgmaps, hg0, hder⟩
    let h : ℂ → E := ballAutomorphism w ∘ g
    have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) :=
      (differentiableOn_ballAutomorphism hw_mem).comp hg hgmaps
    have hh_maps : MapsTo h (ball (0 : ℂ) 1) (closedBall (h 0) 1) := by
      have h0 : h 0 = 0 := by simp [h, hg0]
      rw [h0]
      exact fun ζ hζ ↦ ball_subset_closedBall (mapsTo_ballAutomorphism hw_mem (hgmaps hζ))
    have hschwarz : ‖deriv h 0‖ ≤ 1 :=
      Complex.norm_deriv_le_one_of_mapsTo_ball hh_diff hh_maps zero_lt_one
    have hf_at : HasFDerivAt (ballAutomorphism w) (fderiv ℂ (ballAutomorphism w) w) w :=
      ((differentiableOn_ballAutomorphism hw_mem).differentiableAt
        (isOpen_ball.mem_nhds hw_mem)).hasFDerivAt
    have hg_at : HasDerivAt g (α⁻¹ • v) 0 := by
      rw [← hder]
      exact (hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    rw [← hg0] at hf_at
    have hh_der : deriv h 0 = α⁻¹ • fderiv ℂ (ballAutomorphism w) w v := by
      simpa [h, hg0, map_smul] using (hf_at.comp_hasDerivAt 0 hg_at).deriv
    rw [hh_der, norm_smul, norm_inv, Real.norm_of_nonneg hα.le,
      norm_fderiv_ballAutomorphism_self hw v] at hschwarz
    exact (inv_mul_le_iff₀ hα).mp hschwarz |>.trans_eq (mul_one α)
  by_cases hv : v = 0
  · subst hv
    rw [kobayashiMetric_zero hw_mem]
    simp
  · have hupp : kobayashiMetric (ball (0 : E) 1) w v ≤ rhs := by
      let s : ℝ := Real.sqrt (1 - ‖w‖ ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hden_pos
      let ξ₀ : E := -((1 - ‖w‖ ^ 2 : ℝ)⁻¹ : ℂ) • ballProjCLM w v -
        (s⁻¹ : ℂ) • (v - ballProjCLM w v)
      have hTξ₀ : fderiv ℂ (ballAutomorphism w) 0 ξ₀ = v := by
        rw [hasFDerivAt_ballAutomorphism_zero.fderiv]
        have hP_ξ₀ :
            ballProjCLM w ξ₀ = -((1 - ‖w‖ ^ 2 : ℝ)⁻¹ : ℂ) • ballProjCLM w v := by
          simp only [ξ₀, map_sub, map_smul, ballProjCLM_idem]
          rw [sub_self, smul_zero, sub_zero]
        have h1 : (((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) * (((1 - ‖w‖ ^ 2 : ℝ)⁻¹ : ℂ)) = 1 :=
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hden_pos.ne')
        have h2 : (s : ℂ) * (s⁻¹ : ℂ) = 1 :=
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs_pos.ne')
        simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, hP_ξ₀]
        have hleft :
            -(1 - ‖w‖ ^ 2 : ℝ) • (-((1 - ‖w‖ ^ 2 : ℝ)⁻¹ : ℂ) • ballProjCLM w v) =
              ballProjCLM w v := by
          simp only [neg_smul, smul_neg, neg_neg, ← Complex.coe_smul, smul_smul, h1, one_smul]
        have hdiff :
            ξ₀ - -((1 - ‖w‖ ^ 2 : ℝ)⁻¹ : ℂ) • ballProjCLM w v =
              -((s⁻¹ : ℂ) • (v - ballProjCLM w v)) := by
          dsimp [ξ₀]
          abel
        have hright :
            (s : ℂ) • (ξ₀ - -((1 - ‖w‖ ^ 2 : ℝ)⁻¹ : ℂ) • ballProjCLM w v) =
              -(v - ballProjCLM w v) := by
          rw [hdiff, smul_neg, smul_smul, h2, one_smul]
        rw [hleft, hright]
        abel
      have hξ₀_ne : ξ₀ ≠ 0 := fun h ↦ by
        rw [h, map_zero] at hTξ₀
        exact hv hTξ₀.symm
      have hξ₀_norm : ‖ξ₀‖ = rhs := by
        have hortho : ⟪-((1 - ‖w‖ ^ 2 : ℝ)⁻¹ : ℂ) • ballProjCLM w v,
            -((s⁻¹ : ℂ) • (v - ballProjCLM w v))⟫_ℂ = 0 := by
          rw [neg_smul, inner_neg_left, inner_neg_right, neg_neg, inner_smul_left,
            inner_smul_right, inner_ballProjCLM_sub, mul_zero, mul_zero]
        have hsq :
            ‖ξ₀‖ ^ 2 =
              ((1 - ‖w‖ ^ 2) * ‖v‖ ^ 2 + ‖⟪w, v⟫_ℂ‖ ^ 2) / (1 - ‖w‖ ^ 2) ^ 2 := by
          have hξ₀' : ξ₀ = -((1 - ‖w‖ ^ 2 : ℝ)⁻¹ : ℂ) • ballProjCLM w v +
              -((s⁻¹ : ℂ) • (v - ballProjCLM w v)) := by dsimp [ξ₀]; abel
          rw [hξ₀', norm_add_sq (𝕜 := ℂ), hortho]
          have hs_sq : s ^ 2 = 1 - ‖w‖ ^ 2 := Real.sq_sqrt hden_pos.le
          have hn1 : ‖-((1 - ‖w‖ ^ 2 : ℝ)⁻¹ : ℂ) • ballProjCLM w v‖ ^ 2 =
              (1 - ‖w‖ ^ 2)⁻¹ ^ 2 * ‖ballProjCLM w v‖ ^ 2 := by
            rw [norm_smul, norm_neg, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg hden_pos.le, mul_pow]
          have hn2 : ‖-((s⁻¹ : ℂ) • (v - ballProjCLM w v))‖ ^ 2 =
              s⁻¹ ^ 2 * (‖v‖ ^ 2 - ‖ballProjCLM w v‖ ^ 2) := by
            rw [norm_neg, norm_smul, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg hs_pos.le, mul_pow, norm_sub_ballProjCLM_sq]
          rw [hn1, hn2]
          simp only [map_zero, mul_zero, add_zero]
          rw [inv_pow s, hs_sq]
          field_simp [hden_pos.ne']
          linarith [norm_sq_mul_norm_ballProjCLM_sq w v]
        have hrhs_sq : rhs ^ 2 = ‖ξ₀‖ ^ 2 := by
          rw [hsq, div_pow, Real.sq_sqrt (by positivity)]
        have hrhs_nn : 0 ≤ rhs := by positivity
        nlinarith [norm_nonneg ξ₀]
      have hξ₀_pos : 0 < ‖ξ₀‖ := norm_pos_iff.mpr hξ₀_ne
      let ξhat : E := (‖ξ₀‖⁻¹ : ℝ) • ξ₀
      have hξhat_norm : ‖ξhat‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξ₀_pos.le),
          inv_mul_cancel₀ hξ₀_pos.ne']
      let g : ℂ → E := fun ζ ↦ ballAutomorphism w (ζ • ξhat)
      have hgmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : E) 1) := fun ζ hζ ↦
        mapsTo_ballAutomorphism hw_mem <| by
          rw [mem_ball_zero_iff] at hζ ⊢
          simpa [norm_smul, hξhat_norm] using hζ
      have hline : Differentiable ℂ (fun ζ : ℂ ↦ ζ • ξhat) := differentiable_id.smul_const ξhat
      have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
        (differentiableOn_ballAutomorphism hw_mem).comp hline.differentiableOn fun ζ hζ ↦ by
          rw [mem_ball_zero_iff] at hζ ⊢
          simpa [norm_smul, hξhat_norm] using hζ
      have hg_der : HasDerivAt g (‖ξ₀‖⁻¹ • v) 0 := by
        have h0 : HasDerivAt (fun ζ : ℂ ↦ ζ • ξhat) ξhat 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).smul_const ξhat
        have hbase : HasFDerivAt (ballAutomorphism w)
            (-(1 - ‖w‖ ^ 2 : ℝ) • ballProjCLM w -
              (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) • (ContinuousLinearMap.id ℂ E - ballProjCLM w))
            ((0 : ℂ) • ξhat) := by
          simpa using hasFDerivAt_ballAutomorphism_zero (w := w)
        have hcomp := hbase.comp_hasDerivAt 0 h0
        have heval : fderiv ℂ (ballAutomorphism w) 0 ξhat = (‖ξ₀‖⁻¹ : ℝ) • v := by
          dsimp [ξhat]
          rw [← Complex.coe_smul, map_smul, hTξ₀, Complex.coe_smul]
        rwa [← hasFDerivAt_ballAutomorphism_zero.fderiv, heval] at hcomp
      have hbd : BddBelow {α : ℝ | 0 < α ∧ ∃ g : ℂ → E, DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
          MapsTo g (ball (0 : ℂ) 1) (ball (0 : E) 1) ∧ g 0 = w ∧ deriv g 0 = α⁻¹ • v} :=
        ⟨0, fun _ h ↦ h.1.le⟩
      have hmem : ‖ξ₀‖ ∈ {α : ℝ | 0 < α ∧ ∃ g : ℂ → E, DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
          MapsTo g (ball (0 : ℂ) 1) (ball (0 : E) 1) ∧ g 0 = w ∧ deriv g 0 = α⁻¹ • v} :=
        ⟨hξ₀_pos, g, hg_diff, hgmaps, by simp [g], hg_der.deriv⟩
      rw [kobayashiMetric_def, ← hξ₀_norm]
      exact csInf_le hbd hmem
    exact le_antisymm hupp hlow

/-- **Exact infinitesimal Kobayashi–Royden metric on an arbitrary Euclidean ball `ball a r`**. -/
theorem kobayashiMetric_ball {a z : E} {r : ℝ} (hr : 0 < r) (hz : z ∈ ball a r) (v : E) :
    kobayashiMetric (ball a r) z v =
      Real.sqrt ((r ^ 2 - ‖z - a‖ ^ 2) * ‖v‖ ^ 2 + ‖⟪z - a, v⟫_ℂ‖ ^ 2) /
        (r ^ 2 - ‖z - a‖ ^ 2) := by
  let f : E → E := fun x ↦ ((r⁻¹ : ℝ) : ℂ) • (x - a)
  let g : E → E := fun y ↦ a + ((r : ℝ) : ℂ) • y
  have hfz : f z ∈ ball (0 : E) 1 := by
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_ball_zero_iff, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact (inv_mul_lt_one₀ hr).mpr hz
  have hf_diff : Differentiable ℂ f := ((differentiable_id.sub_const a).const_smul _)
  have hg_diff : Differentiable ℂ g := (differentiable_id.const_smul _).const_add a
  have hfm : MapsTo f (ball a r) (ball (0 : E) 1) := fun x hx ↦ by
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_ball_zero_iff, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact (inv_mul_lt_one₀ hr).mpr hx
  have hgm : MapsTo g (ball (0 : E) 1) (ball a r) := fun y hy ↦ by
    rw [mem_ball_zero_iff] at hy
    rw [mem_ball, dist_eq_norm, show g y - a = ((r : ℝ) : ℂ) • y by simp [g],
      norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    nlinarith [mul_lt_mul_of_pos_left hy hr]
  have hgf : LeftInvOn g f (ball a r) := fun x _ ↦ by
    simp only [f, g, smul_smul]
    norm_cast
    rw [mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hf_at : HasFDerivAt f (((r⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ E) z :=
    ((hasFDerivAt_id z).sub_const a).const_smul ((r⁻¹ : ℝ) : ℂ)
  have hinv := kobayashiMetric_biholomorph_eq isOpen_ball isOpen_ball hz
    hf_diff.differentiableOn hfm hg_diff.differentiableOn hgm hgf v
  rw [← hinv, hf_at.fderiv]
  change kobayashiMetric (ball 0 1) (f z) (((r⁻¹ : ℝ) : ℂ) • v) = _
  rw [kobayashiMetric_ball_zero_one hfz]
  have hnorm_fz : ‖f z‖ ^ 2 = ‖z - a‖ ^ 2 / r ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      mul_pow, inv_pow, inv_mul_eq_div]
  have hnorm_fv : ‖((r⁻¹ : ℝ) : ℂ) • v‖ ^ 2 = ‖v‖ ^ 2 / r ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      mul_pow, inv_pow, inv_mul_eq_div]
  have hinner : ‖⟪f z, ((r⁻¹ : ℝ) : ℂ) • v⟫_ℂ‖ ^ 2 = ‖⟪z - a, v⟫_ℂ‖ ^ 2 / r ^ 4 := by
    rw [inner_smul_left, inner_smul_right]
    simp only [Complex.conj_ofReal, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le), mul_pow, inv_pow]
    ring
  have hden : 0 < r ^ 2 - ‖z - a‖ ^ 2 := by
    rw [mem_ball, dist_eq_norm] at hz
    nlinarith [norm_nonneg (z - a)]
  rw [hnorm_fz, hnorm_fv, hinner]
  have hrad :
      (1 - ‖z - a‖ ^ 2 / r ^ 2) * (‖v‖ ^ 2 / r ^ 2) + ‖⟪z - a, v⟫_ℂ‖ ^ 2 / r ^ 4 =
        ((r ^ 2 - ‖z - a‖ ^ 2) * ‖v‖ ^ 2 + ‖⟪z - a, v⟫_ℂ‖ ^ 2) / (r ^ 2) ^ 2 := by
    field_simp [hr.ne']
  rw [hrad, Real.sqrt_div (by positivity), Real.sqrt_sq (pow_pos hr 2).le]
  have hden_eq : 1 - ‖z - a‖ ^ 2 / r ^ 2 = (r ^ 2 - ‖z - a‖ ^ 2) / r ^ 2 := by
    field_simp [hr.ne']
  rw [hden_eq]
  field_simp [hr.ne', hden.ne']

/-- **Cauchy–Schwarz upper bound for the Kobayashi–Royden metric on a ball**:
`K_{B(a, r)}(z, v) ≤ r * ‖v‖ / (r ^ 2 - ‖z - a‖ ^ 2)`. -/
theorem kobayashiMetric_ball_le {a z : E} {r : ℝ} (hr : 0 < r) (hz : z ∈ ball a r) (v : E) :
    kobayashiMetric (ball a r) z v ≤ r * ‖v‖ / (r ^ 2 - ‖z - a‖ ^ 2) := by
  rw [kobayashiMetric_ball hr hz v]
  have hden : 0 < r ^ 2 - ‖z - a‖ ^ 2 := by
    rw [mem_ball, dist_eq_norm] at hz
    nlinarith [norm_nonneg (z - a)]
  refine div_le_div_of_nonneg_right ?_ hden.le
  have hcs : ‖⟪z - a, v⟫_ℂ‖ ^ 2 ≤ ‖z - a‖ ^ 2 * ‖v‖ ^ 2 := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (z - a) v
    nlinarith [norm_nonneg ⟪z - a, v⟫_ℂ, norm_nonneg (z - a), norm_nonneg v]
  have hsq : (r ^ 2 - ‖z - a‖ ^ 2) * ‖v‖ ^ 2 + ‖⟪z - a, v⟫_ℂ‖ ^ 2 ≤ (r * ‖v‖) ^ 2 := by
    nlinarith [hcs]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

/-- On the planar unit disc `ball (0 : ℂ) 1`, the infinitesimal Kobayashi–Royden metric equals the
Poincaré metric `‖v‖ / (1 - ‖z‖ ^ 2)`. -/
theorem kobayashiMetric_ball_zero_one_complex {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (v : ℂ) :
    kobayashiMetric (ball (0 : ℂ) 1) z v = ‖v‖ / (1 - ‖z‖ ^ 2) := by
  rw [kobayashiMetric_ball_zero_one hz v]
  have hnorm : ‖⟪z, v⟫_ℂ‖ ^ 2 = ‖z‖ ^ 2 * ‖v‖ ^ 2 := by
    simp [mul_pow, mul_comm]
  rw [hnorm, show (1 - ‖z‖ ^ 2) * ‖v‖ ^ 2 + ‖z‖ ^ 2 * ‖v‖ ^ 2 = ‖v‖ ^ 2 by ring,
    Real.sqrt_sq (norm_nonneg v)]

end BallFormula

section Witnesses

/-- **Concrete `[Nontrivial]` anisotropy witness on `ℂ²`**: on
`ball (0 : EuclideanSpace ℂ (Fin 2)) 1`, at `z = (1 / 2, 0)`, the Kobayashi–Royden metric
distinguishes the radial direction `e₀` (norm `4 / 3`) from the complex-tangential direction `e₁`
(norm `2 / √3`), demonstrating the strict factor `√(1 - |z|²)` in higher dimensions. -/
theorem kobayashiMetric_ball_finTwo_radial_ne_tangential :
    let z : EuclideanSpace ℂ (Fin 2) := (1 / 2 : ℂ) • EuclideanSpace.single 0 1
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    z ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) 1 ∧
      kobayashiMetric (ball (0 : EuclideanSpace ℂ (Fin 2)) 1) z e₀ = 4 / 3 ∧
      kobayashiMetric (ball (0 : EuclideanSpace ℂ (Fin 2)) 1) z e₁ = 2 / Real.sqrt 3 ∧
      kobayashiMetric (ball (0 : EuclideanSpace ℂ (Fin 2)) 1) z e₀ ≠
        kobayashiMetric (ball (0 : EuclideanSpace ℂ (Fin 2)) 1) z e₁ := by
  let z : EuclideanSpace ℂ (Fin 2) := (1 / 2 : ℂ) • EuclideanSpace.single 0 1
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hz_norm : ‖z‖ = 1 / 2 := by
    simp [z, norm_smul]
  have hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
    rw [mem_ball_zero_iff, hz_norm]; norm_num
  have hin₀ : ⟪z, e₀⟫_ℂ = 1 / 2 := by
    simp only [z, e₀, inner_smul_left, EuclideanSpace.inner_single_left,
      PiLp.single_eq_same, mul_one, map_div₀, map_one, map_ofNat]
  have hin₁ : ⟪z, e₁⟫_ℂ = 0 := by
    simp [z, e₁, inner_smul_left, EuclideanSpace.inner_single_left]
  have hk0 : kobayashiMetric (ball (0 : EuclideanSpace ℂ (Fin 2)) 1) z e₀ = 4 / 3 := by
    rw [kobayashiMetric_ball_zero_one hz e₀, hz_norm, he₀_norm, hin₀]
    norm_num
  have hk1 : kobayashiMetric (ball (0 : EuclideanSpace ℂ (Fin 2)) 1) z e₁ = 2 / Real.sqrt 3 := by
    rw [kobayashiMetric_ball_zero_one hz e₁, hz_norm, he₁_norm, hin₁]
    norm_num
    rw [show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  refine ⟨hz, hk0, hk1, fun h ↦ ?_⟩
  rw [hk0, hk1] at h
  have hsqrt3 : Real.sqrt 3 = 3 / 2 := by
    have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    field_simp at h
    linarith
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hsqrt3
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end Witnesses

end Complex
