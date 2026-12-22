module

public import PaperLib.Geometry.Convex.SupportFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.BoundedVariation.Perimeter

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Smooth Constant-Width Approximation and Ball Measurements in Three Dimensions

This module provides foundational constant-width properties, exact three-dimensional ball volume
and perimeter formulas, and smooth strictly convex constant-width approximation in
`EuclideanSpace ℝ (Fin 3)`:

1. **Constant-width properties**: nonnegativity of constant width (`HasConstantWidth.nonneg`),
   the inner-support width identity `h_K(u) + h_K(-u) = w ‖u‖`
   (`HasConstantWidth.innerSupportFun_add_neg_eq`), the singleton characterization for `w = 0`
   (`HasConstantWidth.exists_singleton_of_zero`), and the inscribed ball `closedBall c (w / 6) ⊆ K`
   for `w > 0` (`HasConstantWidth.exists_closedBall_subset_fin_three`).
2. **Exact 3D ball measurements**: `volume.real (closedBall c r) = (4 * π / 3) * r ^ 3`
   (`volume_real_closedBall_fin_three`) and `(perimeter volume ⊤ (closedBall c r)).toReal =
   4 * π * r ^ 2` (`perimeter_closedBall_fin_three`).
3. **Smooth strictly convex constant-width approximation**: for any constant-width body `K` of
   width `w > 0` containing `closedBall 0 r₀` (`r₀ > 0`) and any `η ∈ (0, 1 / 2)`, homogeneous
   radial mollification
   $h_\varepsilon(x) = C_\varepsilon^{-1} \int_{\mathbb{R}^3}
   h_K(x + \|x\| y)\,\psi_\varepsilon(y)\,dy$
   preserves positive `1`-homogeneity, subadditivity, and constant width `w`, while producing a
   function that is $C^\infty$ on $\mathbb{R}^3 \setminus \{0\}$ via
   `TauCeti.contDiffOn_integral_smul_of_contDiffOn`. Blending with `(w / 2) * ‖·‖` yields a
   strictly convex `C²` support function `h₀ + α * ‖·‖` (`α > 0`) of constant width `w` sandwiched
   within `(1 ± η) * h_K` (`HasConstantWidth.exists_smooth_approx_fin_three`).

## Main declarations

- `ConvexBody.HasConstantWidth.nonneg`: constant width in a nontrivial space is nonnegative.
- `ConvexBody.HasConstantWidth.innerSupportFun_add_neg_eq`: on a complete inner product space,
  `K.innerSupportFun u + K.innerSupportFun (-u) = w * ‖u‖`.
- `ConvexBody.HasConstantWidth.exists_singleton_of_zero`: a body of constant width `0` is a
  singleton.
- `ConvexBody.HasConstantWidth.exists_closedBall_subset_fin_three`: every body of constant width
  `w > 0` in `ℝ³` contains a closed ball of radius `w / 6`.
- `ConvexBody.volume_real_closedBall_fin_three`,
  `ConvexBody.perimeter_closedBall_fin_three`: exact volume and perimeter of closed balls in `ℝ³`.
- `ConvexBody.HasConstantWidth.exists_smooth_approx_fin_three`: smooth strictly convex
  constant-width support-function approximation sandwiched between `(1 - η) * h_K` and
  `(1 + η) * h_K`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Pointwise RealInnerProductSpace

namespace ConvexBody

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### Preliminary constant-width lemmas and 3D ball measurements -/

section Preliminaries

/-- In a nontrivial real normed space, the constant width of a convex body is nonnegative. -/
theorem HasConstantWidth.nonneg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] {K : ConvexBody V} {w : ℝ} (hw : K.HasConstantWidth w) : 0 ≤ w := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨f, hfnorm, _⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
  rw [← (hasConstantWidth_iff.mp hw) f hfnorm]
  exact K.width_nonneg f

/-- On a complete real inner product space, a convex body of constant width `w` satisfies
`K.innerSupportFun u + K.innerSupportFun (-u) = w * ‖u‖` for every vector `u`. -/
theorem HasConstantWidth.innerSupportFun_add_neg_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ConvexBody E} {w : ℝ}
    (hw : K.HasConstantWidth w) (u : E) :
    K.innerSupportFun u + K.innerSupportFun (-u) = w * ‖u‖ := by
  by_cases hu : u = 0
  · subst hu; simp
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set e : E := ‖u‖⁻¹ • u
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hpos.ne']
  have htoDual_norm : ‖InnerProductSpace.toDual ℝ E e‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, he_norm]
  have heq : u = ‖u‖ • e := by simp [e, smul_smul, mul_inv_cancel₀ hpos.ne']
  have h1 : K.innerSupportFun u = ‖u‖ * K.innerSupportFun e := by
    conv_lhs => rw [heq]
    exact K.innerSupportFun_smul_of_nonneg e hpos.le
  have h2 : K.innerSupportFun (-u) = ‖u‖ * K.innerSupportFun (-e) := by
    conv_lhs => rw [heq, ← smul_neg]
    exact K.innerSupportFun_smul_of_nonneg (-e) hpos.le
  rw [h1, h2, ← mul_add, K.innerSupportFun_eq_supportFun_toDual e,
    K.innerSupportFun_eq_supportFun_toDual (-e), map_neg, ← width_def,
    (hasConstantWidth_iff.mp hw) _ htoDual_norm, mul_comm]

/-- A convex body of constant width `0` in a real normed space is a singleton. -/
theorem HasConstantWidth.exists_singleton_of_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {K : ConvexBody V} (hw : K.HasConstantWidth 0) :
    ∃ x₀ : V, (K : Set V) = {x₀} := by
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  refine ⟨x₀, Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.mpr hx₀)⟩
  rw [mem_singleton_iff]
  by_contra hne
  have hsub : x - x₀ ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨f, hf_norm, hf_val⟩ := exists_dual_vector ℝ (x - x₀) (norm_ne_zero_iff.mpr hsub)
  have hw0 := (hasConstantWidth_iff.mp hw) f hf_norm
  have h1 := K.apply_le_supportFun f hx
  have h2 := K.apply_le_supportFun (-f) hx₀
  rw [width_def] at hw0
  rw [neg_apply] at h2
  have hle : ‖x - x₀‖ ≤ 0 := by
    calc ‖x - x₀‖ = f (x - x₀) := hf_val.symm
      _ = f x - f x₀ := map_sub f x x₀
      _ ≤ K.supportFun f + K.supportFun (-f) := by linarith
      _ = 0 := hw0
  exact hne (sub_eq_zero.mp (norm_le_zero_iff.mp hle))

private lemma toSphere_volume_fin_three_real :
    (volume : Measure E3).toSphere.real univ = 4 * Real.pi := by
  rw [Measure.real, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
    ENNReal.toReal_ofReal (by positivity)]
  have hG : Real.Gamma ((3 : ℝ) / 2) = (1 / 2 : ℝ) * √Real.pi := by
    rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hP : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * √Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by ring, Real.rpow_add Real.pi_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hs : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num, hG, hP]
  field_simp [hs]
  ring

private lemma volume_real_ball_zero_one_fin_three :
    volume.real (Metric.ball (0 : E3) 1) = 4 * Real.pi / 3 := by
  have h := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ (E := E3) (μ := volume) (R := 1)
  rw [finrank_euclideanSpace_fin, toSphere_volume_fin_three_real] at h
  have hint : ∫ s in Ioo (0 : ℝ) 1, s ^ (3 - 1) = 1 / 3 := by
    rw [show (3 - 1 : ℕ) = 2 by rfl, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    norm_num
  rw [hint] at h
  linarith

/-- Exact volume of a closed ball of radius `r ≥ 0` in `EuclideanSpace ℝ (Fin 3)`:
`volume.real (closedBall c r) = (4 * π / 3) * r ^ 3`. -/
theorem volume_real_closedBall_fin_three (c : E3) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall c r) = (4 * Real.pi / 3) * r ^ 3 := by
  rw [Measure.addHaar_real_closedBall volume c hr, finrank_euclideanSpace_fin,
    volume_real_ball_zero_one_fin_three]
  ring

/-- Exact distributional perimeter of a closed ball of radius `r ≥ 0` in
`EuclideanSpace ℝ (Fin 3)`: `(perimeter volume ⊤ (closedBall c r)).toReal = 4 * π * r ^ 2`. -/
theorem perimeter_closedBall_fin_three (c : E3) {r : ℝ} (hr : 0 ≤ r) :
    (TauCeti.perimeter volume ⊤ (Metric.closedBall c r)).toReal = 4 * Real.pi * r ^ 2 := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp only [sq, mul_zero, Metric.closedBall_zero]
    have hae : ({c} : Set E3) =ᵐ[volume] (∅ : Set E3) :=
      ae_eq_empty.mpr (measure_singleton c)
    rw [TauCeti.perimeter_congr_ae (ae_restrict_of_ae hae), TauCeti.perimeter_empty,
      ENNReal.toReal_zero]
  · rw [TauCeti.perimeter_closedBall hr_pos, finrank_euclideanSpace_fin]
    have hball : volume (Metric.ball (0 : E3) 1) = ENNReal.ofReal (4 * Real.pi / 3) := by
      rw [← volume_real_ball_zero_one_fin_three,
        MeasureTheory.ofReal_measureReal measure_ball_lt_top.ne]
    rw [hball, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    ring

/-- Every convex body `K` of positive constant width `w > 0` in `EuclideanSpace ℝ (Fin 3)`
contains a closed ball of radius `w / 6`. -/
theorem HasConstantWidth.exists_closedBall_subset_fin_three {K : ConvexBody E3} {w : ℝ}
    (hw : K.HasConstantWidth w) (hw_pos : 0 < w) :
    ∃ c : E3, Metric.closedBall c (w / 6) ⊆ (K : Set E3) := by
  have hdiff : K + (-1 : ℝ) • K = closedBall (0 : E3) _ hw_pos.le := by
    rw [eq_iff_supportFun_eq]
    ext f
    rw [supportFun_add, supportFun_smul, neg_one_smul, ← width_def, supportFun_closedBall,
      map_zero, zero_add]
    by_cases hf : f = 0
    · subst hf; simp
    have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
    set g : StrongDual ℝ E3 := ‖f‖⁻¹ • f
    have hg : ‖g‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hpos.ne']
    have hf_eq : f = ‖f‖ • g := by simp [g, smul_smul, mul_inv_cancel₀ hpos.ne']
    rw [hf_eq, width_def, supportFun_smul_of_nonneg _ _ hpos.le, ← smul_neg,
      supportFun_smul_of_nonneg _ _ hpos.le, ← mul_add, ← width_def,
      (hasConstantWidth_iff.mp hw) g hg, norm_smul, Real.norm_of_nonneg hpos.le, hg, mul_one,
      mul_comm]
  have hbasis : ∀ i : Fin 3,
      ∃ a b : E3, a ∈ K ∧ b ∈ K ∧ a - b = w • EuclideanSpace.single i 1 := by
    intro i
    have hmem : w • EuclideanSpace.single i (1 : ℝ) ∈ closedBall (0 : E3) _ hw_pos.le := by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hw_pos.le,
        PiLp.norm_single, norm_one, mul_one]
    rw [← hdiff] at hmem
    obtain ⟨a, ha, y, ⟨b, hb, rfl⟩, hab⟩ := hmem
    refine ⟨a, b, ha, hb, ?_⟩
    dsimp only at hab
    rw [sub_eq_add_neg, ← neg_one_smul ℝ b]
    exact hab
  choose a b ha hb hab using hbasis
  let c : E3 := (1 / 6 : ℝ) • ∑ i : Fin 3, (a i + b i)
  refine ⟨c, fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  let t : Fin 3 → ℝ := fun i ↦ (y - c) i / w
  have ht_abs : ∀ i : Fin 3, |t i| ≤ 1 / 6 := fun i ↦ by
    have hi : |(y - c) i| ≤ ‖y - c‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - c) i
    rw [abs_div, abs_of_pos hw_pos, div_le_iff₀ hw_pos]
    linarith [hi.trans hy]
  let p : Fin 3 → E3 := fun i ↦ ((1 / 6 + t i) * 3) • a i + ((1 / 6 - t i) * 3) • b i
  have hpair (i : Fin 3) : p i ∈ (K : Set E3) := by
    have h1 : 0 ≤ (1 / 6 + t i) * 3 := by linarith [(abs_le.mp (ht_abs i)).1]
    have h2 : 0 ≤ (1 / 6 - t i) * 3 := by linarith [(abs_le.mp (ht_abs i)).2]
    exact K.convex (ha i) (hb i) h1 h2 (by ring)
  have hp_mem : (1 / 3 : ℝ) • (p 0 + p 1 + p 2) ∈ (K : Set E3) := by
    have h01 : (1 / 2 : ℝ) • p 0 + (1 / 2 : ℝ) • p 1 ∈ (K : Set E3) :=
      K.convex (hpair 0) (hpair 1) (by norm_num) (by norm_num) (by norm_num)
    have h012 := K.convex h01 (hpair 2) (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
    have hcomb : (1 / 3 : ℝ) • (p 0 + p 1 + p 2) =
        (2 / 3 : ℝ) • ((1 / 2 : ℝ) • p 0 + (1 / 2 : ℝ) • p 1) + (1 / 3 : ℝ) • p 2 := by
      module
    rwa [hcomb]
  have hsum : (1 / 3 : ℝ) • (p 0 + p 1 + p 2) = y := by
    have hcoord : (1 / 3 : ℝ) • (p 0 + p 1 + p 2) =
        c + ∑ i : Fin 3, t i • (w • EuclideanSpace.single i (1 : ℝ)) := by
      simp only [p, c, Fin.sum_univ_three]
      simp_rw [← hab]
      module
    rw [hcoord]
    ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    fin_cases j <;> simp [t, mul_comm _ w, mul_div_cancel₀ _ hw_pos.ne']
  rwa [← hsum]

end Preliminaries

/-! ### Radial smooth bump and homogeneous mollification -/

section Mollification

private def radialBump (ε : ℝ) (y : E3) : ℝ :=
  Real.smoothTransition (1 - ‖y‖ ^ 2 / ε ^ 2)

private lemma contDiff_radialBump {ε : ℝ} : ContDiff ℝ (⊤ : ℕ∞) (radialBump ε) := by
  unfold radialBump
  have hnormsq : ContDiff ℝ (⊤ : ℕ∞) (fun y : E3 ↦ ‖y‖ ^ 2) := contDiff_norm_sq ℝ
  exact (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_const.sub (hnormsq.div_const (ε ^ 2)))

private lemma radialBump_nonneg (ε : ℝ) (y : E3) : 0 ≤ radialBump ε y :=
  Real.smoothTransition.nonneg _

private lemma radialBump_zero_of_le_norm {ε : ℝ} (hε : 0 < ε) {y : E3} (hy : ε ≤ ‖y‖) :
    radialBump ε y = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : ε ^ 2 ≤ ‖y‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg y]) hy
  rw [sub_nonpos, le_div_iff₀ (sq_pos_of_pos hε)]
  linarith

private lemma radialBump_linearIsometry (ε : ℝ) (Q : E3 ≃ₗᵢ[ℝ] E3) (y : E3) :
    radialBump ε (Q y) = radialBump ε y := by
  simp [radialBump, Q.norm_map]

private lemma radialBump_neg (ε : ℝ) (y : E3) : radialBump ε (-y) = radialBump ε y := by
  simp [radialBump]

private lemma hasCompactSupport_radialBump {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (radialBump ε) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) ε) ?_
  intro y hy
  rw [Function.mem_support] at hy
  by_contra hnot
  rw [mem_closedBall_zero_iff, not_le] at hnot
  exact hy (radialBump_zero_of_le_norm hε hnot.le)

private lemma integrable_mul_radialBump {g : E3 → ℝ} (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun y : E3 ↦ g y * radialBump ε y) volume := by
  have hcont : Continuous (fun y : E3 ↦ g y * radialBump ε y) :=
    hg.mul contDiff_radialBump.continuous
  have hsupp : HasCompactSupport (fun y : E3 ↦ g y * radialBump ε y) :=
    (hasCompactSupport_radialBump hε).mul_left
  exact hcont.integrable_of_hasCompactSupport hsupp

private lemma integral_radialBump_pos {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ y : E3, radialBump ε y := by
  have hint : Integrable (radialBump ε) volume :=
    contDiff_radialBump.continuous.integrable_of_hasCompactSupport (hasCompactSupport_radialBump hε)
  have h0 : 0 < radialBump ε 0 := by
    simp [radialBump, Real.smoothTransition.one_of_one_le le_rfl]
  exact (integral_pos_iff_support_of_nonneg (radialBump_nonneg ε) hint).mpr <|
    (isOpen_ne.preimage contDiff_radialBump.continuous).measure_pos volume ⟨0, h0.ne'⟩

private def mollifyNormConst (ε : ℝ) : ℝ :=
  ∫ y : E3, ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + y‖ * radialBump ε y

private lemma integral_norm_add_radialBump_eq (ε : ℝ) {u : E3} (hu : ‖u‖ = 1) :
    ∫ y : E3, ‖u + y‖ * radialBump ε y = mollifyNormConst ε := by
  set e₀ : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let Q : E3 ≃ₗᵢ[ℝ] E3 := (ℝ ∙ (u - e₀))ᗮ.reflection
  have hQu : Q u = e₀ := Submodule.reflection_sub (hu.trans he₀.symm)
  have hmp : MeasurePreserving Q volume volume := Q.measurePreserving
  have hemb : MeasurableEmbedding Q := Q.toHomeomorph.measurableEmbedding
  have h := hmp.integral_comp hemb (fun z : E3 ↦ ‖e₀ + z‖ * radialBump ε z)
  rw [mollifyNormConst, ← h]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [← hQu, ← map_add, Q.norm_map, radialBump_linearIsometry]

private lemma mollifyNormConst_bounds {ε : ℝ} (hε : 0 < ε) :
    (1 - ε) * (∫ y : E3, radialBump ε y) ≤ mollifyNormConst ε ∧
      mollifyNormConst ε ≤ (1 + ε) * (∫ y : E3, radialBump ε y) := by
  set e₀ : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hint_ψ : Integrable (radialBump ε) volume :=
    contDiff_radialBump.continuous.integrable_of_hasCompactSupport (hasCompactSupport_radialBump hε)
  have hint_c : Integrable (fun y : E3 ↦ ‖e₀ + y‖ * radialBump ε y) volume :=
    integrable_mul_radialBump (by fun_prop) hε
  constructor
  · rw [mollifyNormConst, ← integral_const_mul]
    refine integral_mono (hint_ψ.const_mul _) hint_c fun y ↦ ?_
    by_cases hy : ‖y‖ ≤ ε
    · have hnorm : 1 - ε ≤ ‖e₀ + y‖ := by
        have := norm_add_le (e₀ + y) (-y)
        simp only [add_neg_cancel_right, norm_neg] at this
        linarith [he₀]
      exact mul_le_mul_of_nonneg_right hnorm (radialBump_nonneg ε y)
    · rw [radialBump_zero_of_le_norm hε (not_le.mp hy).le, mul_zero, mul_zero]
  · rw [mollifyNormConst, ← integral_const_mul]
    refine integral_mono hint_c (hint_ψ.const_mul _) fun y ↦ ?_
    by_cases hy : ‖y‖ ≤ ε
    · have hnorm : ‖e₀ + y‖ ≤ 1 + ε := by linarith [norm_add_le e₀ y, he₀]
      exact mul_le_mul_of_nonneg_right hnorm (radialBump_nonneg ε y)
    · rw [radialBump_zero_of_le_norm hε (not_le.mp hy).le, mul_zero, mul_zero]

private lemma mollifyNormConst_pos {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    0 < mollifyNormConst ε :=
  lt_of_lt_of_le (mul_pos (sub_pos.mpr hε1) (integral_radialBump_pos hε))
    (mollifyNormConst_bounds hε).1

private def homogeneousMollify (h : E3 → ℝ) (ε : ℝ) (x : E3) : ℝ :=
  (mollifyNormConst ε)⁻¹ * ∫ y : E3, h (x + ‖x‖ • y) * radialBump ε y

private lemma homogeneousMollify_zero {h : E3 → ℝ} (h0 : h 0 = 0) (ε : ℝ) :
    homogeneousMollify h ε 0 = 0 := by
  simp [homogeneousMollify, h0]

private lemma homogeneousMollify_smul_of_nonneg {h : E3 → ℝ}
    (hhom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x) (ε : ℝ) (x : E3) {c : ℝ} (hc : 0 ≤ c) :
    homogeneousMollify h ε (c • x) = c * homogeneousMollify h ε x := by
  unfold homogeneousMollify
  have heq : (fun y : E3 ↦ h (c • x + ‖c • x‖ • y) * radialBump ε y) =
      fun y : E3 ↦ c * (h (x + ‖x‖ • y) * radialBump ε y) := by
    ext y
    rw [norm_smul, Real.norm_of_nonneg hc, mul_smul, ← smul_add, hhom _ c hc]
    ring
  rw [heq, integral_const_mul]
  ring

private lemma homogeneousMollify_add_le {h : E3 → ℝ} (hcont : Continuous h)
    (hhom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x)
    (hsub : ∀ x y, h (x + y) ≤ h x + h y)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (x₁ x₂ : E3) :
    homogeneousMollify h ε (x₁ + x₂) ≤
      homogeneousMollify h ε x₁ + homogeneousMollify h ε x₂ := by
  have h0 : h 0 = 0 := by simpa using hhom 0 0 le_rfl
  by_cases h1 : x₁ = 0
  · subst h1; simp [homogeneousMollify_zero h0]
  by_cases h2 : x₂ = 0
  · subst h2; simp [homogeneousMollify_zero h0]
  have hpos_sum : 0 < ‖x₁‖ + ‖x₂‖ := add_pos (norm_pos_iff.mpr h1) (norm_pos_iff.mpr h2)
  set t : ℝ := ‖x₁ + x₂‖ / (‖x₁‖ + ‖x₂‖)
  have ht0 : 0 ≤ t := div_nonneg (norm_nonneg _) hpos_sum.le
  have ht1 : t ≤ 1 := (div_le_one hpos_sum).mpr (norm_add_le x₁ x₂)
  have hscale : ‖x₁ + x₂‖ = t * ‖x₁‖ + t * ‖x₂‖ := by
    simp only [t]; field_simp [hpos_sum.ne']
  have hshrink (x : E3) :
      ∫ y : E3, h (x + (t * ‖x‖) • y) * radialBump ε y ≤
        ∫ y : E3, h (x + ‖x‖ • y) * radialBump ε y := by
    have hpt (y : E3) :
        h (x + (t * ‖x‖) • y) * radialBump ε y ≤
          ((1 + t) / 2 * (h (x + ‖x‖ • y) * radialBump ε y)) +
          ((1 - t) / 2 * (h (x - ‖x‖ • y) * radialBump ε y)) := by
      have hcomb : x + (t * ‖x‖) • y =
          ((1 + t) / 2) • (x + ‖x‖ • y) + ((1 - t) / 2) • (x - ‖x‖ • y) := by
        module
      have hle : h (x + (t * ‖x‖) • y) ≤
          (1 + t) / 2 * h (x + ‖x‖ • y) + (1 - t) / 2 * h (x - ‖x‖ • y) := by
        rw [hcomb]
        exact (hsub _ _).trans (by
          rw [hhom _ _ (by linarith), hhom _ _ (by linarith)])
      have hmul := mul_le_mul_of_nonneg_right hle (radialBump_nonneg ε y)
      linarith
    have hint_l : Integrable (fun y : E3 ↦ h (x + (t * ‖x‖) • y) * radialBump ε y) volume :=
      integrable_mul_radialBump (hcont.comp (by fun_prop)) hε
    have hint_p : Integrable (fun y : E3 ↦ h (x + ‖x‖ • y) * radialBump ε y) volume :=
      integrable_mul_radialBump (hcont.comp (by fun_prop)) hε
    have hint_m : Integrable (fun y : E3 ↦ h (x - ‖x‖ • y) * radialBump ε y) volume :=
      integrable_mul_radialBump (hcont.comp (by fun_prop)) hε
    have hneg_eq : ∫ y : E3, h (x - ‖x‖ • y) * radialBump ε y =
        ∫ y : E3, h (x + ‖x‖ • y) * radialBump ε y := by
      rw [← integral_neg_eq_self (fun y : E3 ↦ h (x + ‖x‖ • y) * radialBump ε y) volume]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp [sub_eq_add_neg, smul_neg, radialBump_neg]
    calc ∫ y : E3, h (x + (t * ‖x‖) • y) * radialBump ε y
        ≤ ∫ y : E3, ((1 + t) / 2 * (h (x + ‖x‖ • y) * radialBump ε y) +
            (1 - t) / 2 * (h (x - ‖x‖ • y) * radialBump ε y)) :=
          integral_mono hint_l ((hint_p.const_mul _).add (hint_m.const_mul _)) hpt
      _ = (1 + t) / 2 * (∫ y : E3, h (x + ‖x‖ • y) * radialBump ε y) +
          (1 - t) / 2 * (∫ y : E3, h (x - ‖x‖ • y) * radialBump ε y) := by
          rw [integral_add (hint_p.const_mul _) (hint_m.const_mul _),
            integral_const_mul, integral_const_mul]
      _ = ∫ y : E3, h (x + ‖x‖ • y) * radialBump ε y := by rw [hneg_eq]; ring
  have hint_t (x : E3) : Integrable (fun y : E3 ↦ h (x + (t * ‖x‖) • y) * radialBump ε y) volume :=
    integrable_mul_radialBump (hcont.comp (by fun_prop)) hε
  have hint_s : Integrable (fun y : E3 ↦ h (x₁ + x₂ + ‖x₁ + x₂‖ • y) * radialBump ε y) volume :=
    integrable_mul_radialBump (hcont.comp (by fun_prop)) hε
  have hmain : ∫ y : E3, h (x₁ + x₂ + ‖x₁ + x₂‖ • y) * radialBump ε y ≤
      (∫ y : E3, h (x₁ + (t * ‖x₁‖) • y) * radialBump ε y) +
      (∫ y : E3, h (x₂ + (t * ‖x₂‖) • y) * radialBump ε y) := by
    rw [← integral_add (hint_t x₁) (hint_t x₂)]
    refine integral_mono hint_s ((hint_t x₁).add (hint_t x₂)) fun y ↦ ?_
    have hsplit : x₁ + x₂ + ‖x₁ + x₂‖ • y =
        (x₁ + (t * ‖x₁‖) • y) + (x₂ + (t * ‖x₂‖) • y) := by
      rw [hscale, add_smul]; abel
    rw [hsplit, ← add_mul]
    exact mul_le_mul_of_nonneg_right (hsub _ _) (radialBump_nonneg ε y)
  have hC : 0 ≤ (mollifyNormConst ε)⁻¹ := inv_nonneg.mpr (mollifyNormConst_pos hε hε1).le
  unfold homogeneousMollify
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hmain.trans (add_le_add (hshrink x₁) (hshrink x₂))) hC

private lemma homogeneousMollify_add_neg_eq {h : E3 → ℝ} (hcont : Continuous h)
    {w : ℝ} (hw : ∀ x : E3, h x + h (-x) = w * ‖x‖)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (x : E3) :
    homogeneousMollify h ε x + homogeneousMollify h ε (-x) = w * ‖x‖ := by
  by_cases hx : x = 0
  · subst hx
    have h0 : h 0 = 0 := by have := hw 0; simp at this; linarith
    simp [homogeneousMollify_zero h0]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hneg_int : ∫ y : E3, h (-x + ‖-x‖ • y) * radialBump ε y =
      ∫ y : E3, h (-(x + ‖x‖ • y)) * radialBump ε y := by
    rw [← integral_neg_eq_self (fun y : E3 ↦ h (-x + ‖-x‖ • y) * radialBump ε y) volume]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have heq : -x + ‖-x‖ • (-y) = -(x + ‖x‖ • y) := by
      rw [norm_neg, smul_neg, neg_add_rev, add_comm]
    rw [heq, radialBump_neg]
  have hint1 : Integrable (fun y : E3 ↦ h (x + ‖x‖ • y) * radialBump ε y) volume :=
    integrable_mul_radialBump (hcont.comp (by fun_prop)) hε
  have hint2 : Integrable (fun y : E3 ↦ h (-(x + ‖x‖ • y)) * radialBump ε y) volume :=
    integrable_mul_radialBump (hcont.comp (by fun_prop)) hε
  set u : E3 := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hxpos.ne']
  unfold homogeneousMollify
  rw [← mul_add, hneg_int, ← integral_add hint1 hint2]
  have hsum : ∫ y : E3, (h (x + ‖x‖ • y) * radialBump ε y +
      h (-(x + ‖x‖ • y)) * radialBump ε y) =
      (w * ‖x‖) * mollifyNormConst ε := by
    have hpt : (fun y : E3 ↦ h (x + ‖x‖ • y) * radialBump ε y +
        h (-(x + ‖x‖ • y)) * radialBump ε y) =
        fun y : E3 ↦ (w * ‖x‖) * (‖u + y‖ * radialBump ε y) := by
      ext y
      rw [← add_mul, hw (x + ‖x‖ • y)]
      have heq : x + ‖x‖ • y = ‖x‖ • (u + y) := by
        simp [u, smul_add, smul_smul, mul_inv_cancel₀ hxpos.ne']
      rw [heq, norm_smul, Real.norm_of_nonneg hxpos.le]
      ring
    rw [hpt, integral_const_mul, integral_norm_add_radialBump_eq ε hu]
  rw [hsum, mul_comm (w * ‖x‖) (mollifyNormConst ε),
    inv_mul_cancel_left₀ (mollifyNormConst_pos hε hε1).ne']

private lemma homogeneousMollify_eq_change_var {h : E3 → ℝ}
    {ε : ℝ} {x : E3} (hx : x ≠ 0) :
    homogeneousMollify h ε x =
      (mollifyNormConst ε)⁻¹ * ‖x‖⁻¹ ^ 3 *
        ∫ z : E3, h z * radialBump ε (‖x‖⁻¹ • (z - x)) := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  unfold homogeneousMollify
  let f : E3 → ℝ := fun z ↦ h z * radialBump ε (‖x‖⁻¹ • (z - x))
  have h1 : ∫ y : E3, h (x + ‖x‖ • y) * radialBump ε y = ∫ y : E3, f (x + ‖x‖ • y) := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp [f, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hxpos.ne']
  have h2 : ∫ y : E3, f (x + ‖x‖ • y) = ‖x‖⁻¹ ^ 3 * ∫ z : E3, f z := by
    have hsm := (volume : Measure E3).integral_comp_smul_of_nonneg (hR := hxpos.le)
      (fun z ↦ f (x + z)) ‖x‖
    have hadd := integral_add_left_eq_self (μ := (volume : Measure E3)) f x
    rw [hsm, hadd, finrank_euclideanSpace_fin, smul_eq_mul, inv_pow]
  rw [h1, h2]
  ring

private lemma contDiffOn_homogeneousMollify {h : E3 → ℝ} (hcont : Continuous h)
    {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ (⊤ : ℕ∞) (homogeneousMollify h ε) ({0}ᶜ : Set E3) := by
  intro x₀ hx₀
  have hx₀_ne : x₀ ≠ 0 := hx₀
  have hr₀ : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
  set δ : ℝ := ‖x₀‖ / 2
  have hδ : 0 < δ := half_pos hr₀
  set R₀ : ℝ := (3 / 2 : ℝ) * (1 + ε) * ‖x₀‖
  let U : Set E3 := Metric.ball x₀ δ
  have hU_open : IsOpen U := isOpen_ball
  have hx₀U : x₀ ∈ U := Metric.mem_ball_self hδ
  have hU_sub : U ⊆ ({0}ᶜ : Set E3) := by
    intro x hx h0
    have hx0 : x = 0 := Set.mem_singleton_iff.mp h0
    rw [hx0, Metric.mem_ball, dist_zero_left] at hx
    linarith [show δ = ‖x₀‖ / 2 from rfl]
  let α := Metric.closedBall (0 : E3) R₀
  have : CompactSpace α := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 R₀)
  let μ : Measure α := volume.comap Subtype.val
  have hg_int : Integrable (fun z : α ↦ h z.val) μ := by
    have h1 : IntegrableOn h (Metric.closedBall (0 : E3) R₀) volume :=
      hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R₀)
    exact (integrableOn_iff_comap_subtypeVal measurableSet_closedBall).mp h1
  let W : Set (E3 × E3) := ({0}ᶜ : Set E3) ×ˢ Set.univ
  have hW_open : IsOpen W := isClosed_singleton.isOpen_compl.prod isOpen_univ
  let F : E3 × E3 → ℝ := fun p ↦ radialBump ε (‖p.1‖⁻¹ • (p.2 - p.1))
  have hF_smooth : ContDiffOn ℝ (⊤ : ℕ∞) F W := by
    have hnorm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : E3 × E3 ↦ ‖p.1‖) W := by
      intro p hp
      exact ((contDiffAt_norm ℝ (by exact hp.1)).comp p contDiffAt_fst).contDiffWithinAt
    have hinv : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : E3 × E3 ↦ ‖p.1‖⁻¹) W :=
      hnorm.inv (fun p hp ↦ norm_ne_zero_iff.mpr hp.1)
    have harg : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : E3 × E3 ↦ ‖p.1‖⁻¹ • (p.2 - p.1)) W :=
      hinv.smul (contDiffOn_snd.sub contDiffOn_fst)
    exact contDiff_radialBump.comp_contDiffOn harg
  have hUW : ∀ x ∈ U, ∀ z : α, (x, z.val) ∈ W := fun x hx _ ↦ ⟨hU_sub hx, mem_univ _⟩
  have hint_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x ↦ ∫ z : α, (h z.val) • F (x, z.val) ∂μ) U :=
    TauCeti.contDiffOn_integral_smul_of_contDiffOn hg_int continuous_subtypeVal hW_open
      hF_smooth hUW
  have hpref : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : E3 ↦ (mollifyNormConst ε)⁻¹ * ‖x‖⁻¹ ^ 3) U := by
    refine contDiffOn_const.mul ((ContDiffOn.inv (fun x hx ↦ ?_) fun x hx ↦
      norm_ne_zero_iff.mpr (hU_sub hx)).pow 3)
    exact (contDiffAt_norm ℝ (hU_sub hx)).contDiffWithinAt
  have hprod := hpref.mul hint_smooth
  have heq : ∀ x ∈ U, homogeneousMollify h ε x =
      ((mollifyNormConst ε)⁻¹ * ‖x‖⁻¹ ^ 3) * ∫ z : α, (h z.val) • F (x, z.val) ∂μ := by
    intro x hx
    rw [homogeneousMollify_eq_change_var (hU_sub hx)]
    congr 1
    have hsub_supp : ∀ z : E3, z ∉ Metric.closedBall (0 : E3) R₀ →
        h z * radialBump ε (‖x‖⁻¹ • (z - x)) = 0 := by
      intro z hz
      rw [mem_closedBall_zero_iff, not_le] at hz
      have hxnorm : ‖x‖ ≤ (3 / 2 : ℝ) * ‖x₀‖ := by
        have hdx : ‖x - x₀‖ < δ := by simpa [U, dist_eq_norm] using hx
        have htri := norm_add_le (x - x₀) x₀
        rw [sub_add_cancel] at htri
        have hδeq : δ = ‖x₀‖ / 2 := rfl
        linarith
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr (hU_sub hx)
      have hzx : ε * ‖x‖ < ‖z - x‖ := by
        have h1 : ‖z‖ - ‖x‖ ≤ ‖z - x‖ := by
          have := norm_add_le (z - x) x
          rw [sub_add_cancel] at this
          linarith
        have h2 : (1 + ε) * ‖x‖ ≤ R₀ := by
          change (1 + ε) * ‖x‖ ≤ (3 / 2 : ℝ) * (1 + ε) * ‖x₀‖
          nlinarith [hxnorm]
        linarith
      have hscaled : ε ≤ ‖‖x‖⁻¹ • (z - x)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le),
          le_inv_mul_iff₀ hxpos, mul_comm]
        exact hzx.le
      rw [radialBump_zero_of_le_norm hε hscaled, mul_zero]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsub_supp,
      ← MeasureTheory.integral_subtype_comap measurableSet_closedBall
        (fun z : E3 ↦ h z * radialBump ε (‖x‖⁻¹ • (z - x)))]
    rfl
  exact ((hprod.congr fun x hx ↦ heq x hx).contDiffAt (hU_open.mem_nhds hx₀U)).contDiffWithinAt

private lemma abs_homogeneousMollify_sub_le {h : E3 → ℝ} (hcont : Continuous h)
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y : E3, |h x - h y| ≤ L * ‖x - y‖)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {u : E3} (hu : ‖u‖ = 1) :
    |homogeneousMollify h ε u - h u| ≤ (L + |h u|) * ε / (1 - ε) := by
  set I : ℝ := ∫ y : E3, radialBump ε y
  have hI : 0 < I := integral_radialBump_pos hε
  set C : ℝ := mollifyNormConst ε
  have hCb := mollifyNormConst_bounds hε
  have hCpos : 0 < C := mollifyNormConst_pos hε hε1
  have hint_ψ : Integrable (radialBump ε) volume :=
    contDiff_radialBump.continuous.integrable_of_hasCompactSupport (hasCompactSupport_radialBump hε)
  have hint_u : Integrable (fun y : E3 ↦ h (u + y) * radialBump ε y) volume :=
    integrable_mul_radialBump (hcont.comp (by fun_prop)) hε
  have hdiff_int : |(∫ y : E3, h (u + ‖u‖ • y) * radialBump ε y) - h u * I| ≤ L * ε * I := by
    have h1 : (∫ y : E3, h (u + ‖u‖ • y) * radialBump ε y) - h u * I =
        ∫ y : E3, (h (u + y) - h u) * radialBump ε y := by
      simp only [I, hu, one_smul, ← integral_const_mul]
      rw [← integral_sub hint_u (hint_ψ.const_mul (h u))]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      ring
    rw [h1]
    calc |∫ y : E3, (h (u + y) - h u) * radialBump ε y|
        ≤ ∫ y : E3, |(h (u + y) - h u) * radialBump ε y| := abs_integral_le_integral_abs
      _ ≤ ∫ y : E3, (L * ε) * radialBump ε y := by
          refine integral_mono ?_ (hint_ψ.const_mul _) fun y ↦ ?_
          · exact (integrable_mul_radialBump
              ((hcont.comp (by fun_prop)).sub continuous_const) hε).abs
          · by_cases hy : ‖y‖ ≤ ε
            · rw [abs_mul, abs_of_nonneg (radialBump_nonneg ε y)]
              have hhy : |h (u + y) - h u| ≤ L * ε := by
                have := hlip (u + y) u
                rw [add_sub_cancel_left] at this
                exact this.trans (mul_le_mul_of_nonneg_left hy hL)
              exact mul_le_mul_of_nonneg_right hhy (radialBump_nonneg ε y)
            · rw [radialBump_zero_of_le_norm hε (not_le.mp hy).le, mul_zero, abs_zero, mul_zero]
      _ = L * ε * I := integral_const_mul _ _
  have hCI : |I - C| ≤ ε * I := by
    rw [abs_le]
    constructor <;> linarith [hCb.1, hCb.2]
  have hrew : homogeneousMollify h ε u - h u =
      C⁻¹ * (((∫ y : E3, h (u + ‖u‖ • y) * radialBump ε y) - h u * I) + h u * (I - C)) := by
    change C⁻¹ * (∫ y : E3, h (u + ‖u‖ • y) * radialBump ε y) - h u = _
    field_simp [hCpos.ne']
    ring
  rw [hrew, abs_mul, abs_inv, abs_of_pos hCpos]
  calc C⁻¹ * |((∫ y : E3, h (u + ‖u‖ • y) * radialBump ε y) - h u * I) + h u * (I - C)|
      ≤ C⁻¹ * (L * ε * I + |h u| * (ε * I)) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hCpos.le)
        refine (abs_add_le _ _).trans (add_le_add hdiff_int ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hCI (abs_nonneg _)
    _ = ((L + |h u|) * ε) * (I / C) := by ring
    _ ≤ ((L + |h u|) * ε) * (1 - ε)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1e : 0 < 1 - ε := sub_pos.mpr hε1
        have hle : I / C ≤ 1 / (1 - ε) := by
          rw [div_le_div_iff₀ hCpos h1e, one_mul, mul_comm I (1 - ε)]
          exact hCb.1
        simpa [one_div] using hle
    _ = (L + |h u|) * ε / (1 - ε) := by rw [div_eq_mul_inv]

/-- **Smooth strictly convex constant-width approximation**: for any convex body `K` of constant
width `w > 0` in `EuclideanSpace ℝ (Fin 3)` containing `closedBall 0 r₀` (`r₀ > 0`) and any
`η ∈ (0, 1 / 2)`, there exist a `C²` (on `{0}ᶜ`) positively `1`-homogeneous subadditive function
`h₀ : E3 → ℝ` and `α > 0` such that `h := h₀ + α * ‖·‖` has constant width `w`, satisfies
`(1 - η) * r₀ ≤ h u` on the unit sphere, and is sandwiched between `(1 - η) * K.innerSupportFun`
and `(1 + η) * K.innerSupportFun`. -/
theorem HasConstantWidth.exists_smooth_approx_fin_three {K : ConvexBody E3} {w r₀ η : ℝ}
    (hw : K.HasConstantWidth w) (hw_pos : 0 < w)
    (hr₀ : 0 < r₀) (hball : Metric.closedBall (0 : E3) r₀ ⊆ (K : Set E3))
    (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∃ (h₀ : E3 → ℝ) (α : ℝ), 0 < α ∧
      ContDiffOn ℝ 2 h₀ ({0}ᶜ : Set E3) ∧
      (∀ x (c : ℝ), 0 ≤ c → h₀ (c • x) = c * h₀ x) ∧
      (∀ x y : E3, h₀ (x + y) ≤ h₀ x + h₀ y) ∧
      (∀ x : E3, (h₀ x + α * ‖x‖) + (h₀ (-x) + α * ‖-x‖) = w * ‖x‖) ∧
      (∀ u : E3, ‖u‖ = 1 → (1 - η) * r₀ ≤ h₀ u + α * ‖u‖) ∧
      (∀ x : E3, (1 - η) * K.innerSupportFun x ≤ h₀ x + α * ‖x‖ ∧
        h₀ x + α * ‖x‖ ≤ (1 + η) * K.innerSupportFun x) := by
  let h : E3 → ℝ := K.innerSupportFun
  have h0_mem : (0 : E3) ∈ K := hball (Metric.mem_closedBall_self hr₀.le)
  have hhom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x := fun x _ hc ↦
    K.innerSupportFun_smul_of_nonneg x hc
  have hsub : ∀ x y : E3, h (x + y) ≤ h x + h y := fun x y ↦ by
    simp only [h, innerSupportFun_eq_supportFun_toDual, map_add]
    exact K.supportFun_add_le _ _
  have hcw : ∀ x : E3, h x + h (-x) = w * ‖x‖ := fun x ↦ hw.innerSupportFun_add_neg_eq x
  have hlower : ∀ u : E3, ‖u‖ = 1 → r₀ ≤ h u := fun u hu ↦ by
    have hru : r₀ • u ∈ K := hball (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr₀.le, hu, mul_one])
    have := K.inner_le_innerSupportFun u hru
    rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at this
  have hupper : ∀ u : E3, ‖u‖ = 1 → h u ≤ w := fun u hu ↦ by
    have hneg : 0 ≤ h (-u) := by
      simpa using K.inner_le_innerSupportFun (-u) h0_mem
    have hsum := hcw u
    rw [hu, mul_one] at hsum
    linarith
  have hnonneg : ∀ x : E3, 0 ≤ h x := fun x ↦ by
    simpa using K.inner_le_innerSupportFun x h0_mem
  have hlip : ∀ x y : E3, |h x - h y| ≤ w * ‖x - y‖ := fun x y ↦ by
    have hle (a b : E3) : h a - h b ≤ w * ‖a - b‖ := by
      have h1 := hsub b (a - b)
      rw [add_sub_cancel] at h1
      have h2 : h (a - b) ≤ w * ‖a - b‖ := by
        linarith [hcw (a - b), hnonneg (-(a - b))]
      linarith
    rw [abs_le]
    refine ⟨?_, hle x y⟩
    have := hle y x
    rw [norm_sub_rev] at this
    linarith
  have hcont : Continuous h :=
    (LipschitzWith.of_dist_le_mul (K := ⟨w, hw_pos.le⟩) fun x y ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      exact hlip x y).continuous
  set δ : ℝ := min (1 / 2) (η * r₀ / (2 * w))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδw : δ * w ≤ η * r₀ / 2 := by
    calc δ * w ≤ (η * r₀ / (2 * w)) * w := mul_le_mul_of_nonneg_right (min_le_right _ _) hw_pos.le
      _ = η * r₀ / 2 := by field_simp [hw_pos.ne']
  set ε : ℝ := min (1 / 2) (η * r₀ / (8 * w))
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hεhalf : ε ≤ 1 / 2 := min_le_left _ _
  have hε_bound : 2 * w * ε / (1 - ε) ≤ η * r₀ / 2 := by
    have h1e : 1 / 2 ≤ 1 - ε := by linarith
    have hnum : 2 * w * ε ≤ η * r₀ / 4 := by
      calc 2 * w * ε ≤ 2 * w * (η * r₀ / (8 * w)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = η * r₀ / 4 := by field_simp [hw_pos.ne']; ring
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - ε)]
    have hηr : 0 < η * r₀ := mul_pos hη0 hr₀
    nlinarith
  have hclose : ∀ u : E3, ‖u‖ = 1 →
      |((1 - δ) * homogeneousMollify h ε u + δ * (w / 2) * ‖u‖) - h u| ≤ η * r₀ := by
    intro u hu
    have hmb := abs_homogeneousMollify_sub_le hcont hw_pos.le hlip hε0 hε1 hu
    have habs_hu : |h u| ≤ w := by rw [abs_of_nonneg (hnonneg u)]; exact hupper u hu
    have hm1 : |homogeneousMollify h ε u - h u| ≤ η * r₀ / 2 := by
      calc |homogeneousMollify h ε u - h u|
          ≤ (w + |h u|) * ε / (1 - ε) := hmb
        _ ≤ (w + w) * ε / (1 - ε) := by gcongr
        _ = 2 * w * ε / (1 - ε) := by ring
        _ ≤ η * r₀ / 2 := hε_bound
    have hrew : (1 - δ) * homogeneousMollify h ε u + δ * (w / 2) * ‖u‖ - h u =
        (1 - δ) * (homogeneousMollify h ε u - h u) + δ * (w / 2 - h u) := by
      rw [hu, mul_one]; ring
    rw [hrew]
    have hterm1 : |(1 - δ) * (homogeneousMollify h ε u - h u)| ≤ η * r₀ / 2 := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - δ)]
      nlinarith [abs_nonneg (homogeneousMollify h ε u - h u)]
    have hterm2 : |δ * (w / 2 - h u)| ≤ η * r₀ / 2 := by
      rw [abs_mul, abs_of_pos hδ0]
      have hdiff_le : |w / 2 - h u| ≤ w := by
        rw [abs_le]; constructor <;> linarith [hnonneg u, hupper u hu]
      nlinarith [hδw]
    exact (abs_add_le _ _).trans (by linarith)
  refine ⟨fun x ↦ (1 - δ) * homogeneousMollify h ε x, δ * (w / 2), by positivity, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact contDiffOn_const.mul
      ((contDiffOn_homogeneousMollify hcont hε0).of_le (by simp))
  · intro x c hc
    dsimp only
    rw [homogeneousMollify_smul_of_nonneg hhom ε x hc]
    ring
  · intro x y
    dsimp only
    have := homogeneousMollify_add_le hcont hhom hsub hε0 hε1 x y
    nlinarith
  · intro x
    dsimp only
    have hm := homogeneousMollify_add_neg_eq hcont hcw hε0 hε1 x
    rw [norm_neg]
    linear_combination (1 - δ) * hm
  · intro u hu
    dsimp only
    have hdiff := (abs_le.mp (hclose u hu)).1
    have hlo := hlower u hu
    nlinarith
  · intro x
    dsimp only
    by_cases hx : x = 0
    · subst hx
      have h0 : h 0 = 0 := K.innerSupportFun_zero
      simp [homogeneousMollify_zero h0]
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set u : E3 := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hxpos.ne']
    have hxu : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hxpos.ne']
    have hcl := abs_le.mp (hclose u hu)
    have hlo := hlower u hu
    have h_u1 : (1 - η) * h u ≤ (1 - δ) * homogeneousMollify h ε u + δ * (w / 2) * ‖u‖ := by
      nlinarith
    have h_u2 : (1 - δ) * homogeneousMollify h ε u + δ * (w / 2) * ‖u‖ ≤ (1 + η) * h u := by
      nlinarith
    have hscale_m : homogeneousMollify h ε x = ‖x‖ * homogeneousMollify h ε u := by
      conv_lhs => rw [hxu]
      exact homogeneousMollify_smul_of_nonneg hhom ε u hxpos.le
    have hscale_h : K.innerSupportFun x = ‖x‖ * h u := by
      conv_lhs => rw [hxu]
      exact K.innerSupportFun_smul_of_nonneg u hxpos.le
    rw [hscale_m, hscale_h]
    constructor
    · have := mul_le_mul_of_nonneg_left h_u1 hxpos.le
      rw [hu, mul_one] at this
      linarith
    · have := mul_le_mul_of_nonneg_left h_u2 hxpos.le
      rw [hu, mul_one] at this
      linarith

end Mollification

end ConvexBody
