module

public import PaperLib.Dynamics.Circle.ProjectiveCover
public import PaperLib.Dynamics.Circle.HomeomorphLift

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Topology.Order.Monotone

/-!
# Projective Line Identification and Commuting Circle Fixed Points

This module establishes the equivariant homeomorphism between `UnitAddCircle`
($\mathbb{S}^1 = \mathbb{R}/\mathbb{Z}$) and the real projective line `OnePoint ℝ`
($\mathbb{R}P^1$), together with the commuting common-fixed-point theorem for
orientation-preserving circle homeomorphisms:

1. **Equivariant identification $\mathbb{S}^1 \simeq_t \mathbb{R}P^1$**:
   `Dynamics.unitAddCircleEquivOnePointReal` sends $0 \in \mathbb{S}^1$ to $\infty \in
   \mathbb{R}P^1$ and $(t : \mathbb{S}^1)$ ($t \in (0, 1)$) to $\cot(\pi t)$, intertwining
   `Matrix.ProjectiveSpecialLinearGroup.circleActionHom` with the standard Möbius action of
   $\mathrm{PSL}(2, \mathbb{R})$ on `OnePoint ℝ`.
2. **Commuting common-fixed-point lemma**:
   if $f, g \in \mathrm{Homeo}_+(\mathbb{S}^1)$ commute and each fixes a point, then their lifts
   commute on $\mathbb{R}$, and any commuting family of orientation-preserving circle
   homeomorphisms each having a fixed point admits a common fixed point inside any nonempty closed
   invariant subset (`Dynamics.exists_fixedPt_in_isClosed_of_zero_translationNumber`,
   `Dynamics.exists_common_fixedPt_of_comm_of_exists_fixedPt`).

## Main declarations

- `Dynamics.onePointToCircleFun`, `Dynamics.circleToOnePointFun`,
  `Dynamics.unitAddCircleEquivOnePointReal`,
  `Dynamics.unitAddCircleEquivOnePointReal_zero`,
  `Dynamics.unitAddCircleEquivOnePointReal_coe_of_mem_Ioo`,
  `Dynamics.unitAddCircleEquivOnePointReal_circleActionHom`: equivariant homeomorphism
  $\mathbb{S}^1 \simeq_t \mathbb{R}P^1$.
- `Dynamics.unitTranslationNumber_mul_intShiftHom`,
  `Dynamics.existsUnique_lift_zero_translationNumber`,
  `Dynamics.commute_lifts_of_commute`,
  `Dynamics.exists_fixedPt_in_isClosed_of_zero_translationNumber`,
  `Dynamics.exists_common_fixedPt_of_comm_of_exists_fixedPt`: translation-number shift formula,
  commuting lifts, and common fixed-point theorem on `UnitAddCircle`.

## References

* Shengkui Ye, Yanxin Zhao, *The group of quasi-isometries of the real line cannot act
  effectively on the line*, arXiv:2202.04911 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Matrix Set
open scoped MatrixGroups OnePoint Topology

namespace Dynamics

section OnePointEquivariance

/-- Forward map of `unitAddCircleEquivOnePointReal.symm`. -/
noncomputable def onePointToCircleFun : OnePoint ℝ → UnitAddCircle
  | (∞ : OnePoint ℝ) => (0 : UnitAddCircle)
  | (x : ℝ) => ((1 / 2 - Real.arctan x / Real.pi : ℝ) : UnitAddCircle)

/-- Forward map of `unitAddCircleEquivOnePointReal`. -/
noncomputable def circleToOnePointFun (z : UnitAddCircle) : OnePoint ℝ :=
  if z = 0 then (∞ : OnePoint ℝ)
  else
    let t : ℝ := Int.fract (Quotient.out z)
    ((Real.cos (Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : OnePoint ℝ)

private lemma half_sub_arctan_div_pi_mem_Ioo (x : ℝ) :
    1 / 2 - Real.arctan x / Real.pi ∈ Ioo (0 : ℝ) 1 := by
  have h1 : -(Real.pi / 2) < Real.arctan x := Real.neg_pi_div_two_lt_arctan x
  have h2 : Real.arctan x < Real.pi / 2 := Real.arctan_lt_pi_div_two x
  have hpi := Real.pi_pos
  constructor
  · have h : Real.arctan x / Real.pi < (Real.pi / 2) / Real.pi := div_lt_div_of_pos_right h2 hpi
    have hsimp : (Real.pi / 2) / Real.pi = 1 / 2 := by field_simp [hpi.ne']
    linarith
  · have h : (-(Real.pi / 2)) / Real.pi < Real.arctan x / Real.pi :=
      div_lt_div_of_pos_right h1 hpi
    have hsimp : (-(Real.pi / 2)) / Real.pi = -(1 / 2) := by field_simp [hpi.ne']
    linarith

private lemma coe_ne_zero_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (t : UnitAddCircle) ≠ 0 := by
  intro h0
  rw [QuotientAddGroup.eq_zero_iff] at h0
  obtain ⟨k, hk⟩ := h0
  have hkt : (k : ℝ) = t := by simpa using hk
  have hk0 : (0 : ℤ) < k := by
    have : ((0 : ℤ) : ℝ) < (k : ℝ) := by simpa [hkt] using ht.1
    exact_mod_cast this
  have hk1 : k < (1 : ℤ) := by
    have : (k : ℝ) < ((1 : ℤ) : ℝ) := by simpa [hkt] using ht.2
    exact_mod_cast this
  omega

private lemma fract_out_eq_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Int.fract (Quotient.out (t : UnitAddCircle)) = t := by
  set y : ℝ := Quotient.out (t : UnitAddCircle)
  have hy : (y : UnitAddCircle) = (t : UnitAddCircle) := QuotientAddGroup.out_eq' _
  have hsub : -t + y ∈ AddSubgroup.zmultiples (1 : ℝ) := QuotientAddGroup.eq.mp hy.symm
  obtain ⟨k, hk⟩ := hsub
  have hy_eq : y = t + (k : ℝ) := by
    have hk' : (k : ℝ) = -t + y := by simpa using hk
    linarith
  rw [hy_eq, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨ht.1.le, ht.2⟩]

private lemma cot_pi_mul_half_sub_arctan_div_pi (x : ℝ) :
    Real.cos (Real.pi * (1 / 2 - Real.arctan x / Real.pi)) /
      Real.sin (Real.pi * (1 / 2 - Real.arctan x / Real.pi)) = x := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hang : Real.pi * (1 / 2 - Real.arctan x / Real.pi) =
      Real.pi / 2 - Real.arctan x := by field_simp [hpi]
  rw [hang, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, ← Real.tan_eq_sin_div_cos,
    Real.tan_arctan]

private lemma half_sub_arctan_cot_div_pi {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    1 / 2 - Real.arctan (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) / Real.pi = t := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have htan : Real.tan (Real.pi / 2 - Real.pi * t) =
      Real.cos (Real.pi * t) / Real.sin (Real.pi * t) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  have hmem : Real.pi / 2 - Real.pi * t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by nlinarith [Real.pi_pos, ht.2], by nlinarith [Real.pi_pos, ht.1]⟩
  rw [← htan, Real.arctan_tan hmem.1 hmem.2]
  field_simp [hpi]
  ring

/-- Left inverse identity for `circleToOnePointFun` and `onePointToCircleFun`. -/
theorem circleToOnePointFun_onePointToCircleFun (ξ : OnePoint ℝ) :
    circleToOnePointFun (onePointToCircleFun ξ) = ξ := by
  cases ξ with
  | infty => simp [onePointToCircleFun, circleToOnePointFun]
  | coe x =>
    have hmem := half_sub_arctan_div_pi_mem_Ioo x
    have hne : ((1 / 2 - Real.arctan x / Real.pi : ℝ) : UnitAddCircle) ≠ 0 :=
      coe_ne_zero_of_mem_Ioo hmem
    simp only [onePointToCircleFun, circleToOnePointFun, hne, ↓reduceIte,
      fract_out_eq_of_mem_Ioo hmem, cot_pi_mul_half_sub_arctan_div_pi]

/-- Right inverse identity for `onePointToCircleFun` and `circleToOnePointFun`. -/
theorem onePointToCircleFun_circleToOnePointFun (z : UnitAddCircle) :
    onePointToCircleFun (circleToOnePointFun z) = z := by
  by_cases hz : z = 0
  · subst hz; simp [circleToOnePointFun, onePointToCircleFun]
  · set t : ℝ := Int.fract (Quotient.out z)
    have ht_nonneg : 0 ≤ t := Int.fract_nonneg _
    have ht_lt : t < 1 := Int.fract_lt_one _
    have ht_coe : (t : UnitAddCircle) = z := by
      have hout : ((Quotient.out z : ℝ) : UnitAddCircle) = z := QuotientAddGroup.out_eq' z
      rw [← hout]
      have hdiff : t = Quotient.out z - (⌊Quotient.out z⌋ : ℝ) := rfl
      rw [hdiff, QuotientAddGroup.mk_sub]
      have hint : ((⌊Quotient.out z⌋ : ℝ) : UnitAddCircle) = 0 := by
        rw [QuotientAddGroup.eq_zero_iff]
        exact ⟨⌊Quotient.out z⌋, by simp⟩
      rw [hint, sub_zero]
    have ht_pos : 0 < t := by
      rcases eq_or_lt_of_le ht_nonneg with h0 | hpos
      · exfalso; apply hz; rw [← ht_coe, ← h0]; rfl
      · exact hpos
    have hmem : t ∈ Ioo (0 : ℝ) 1 := ⟨ht_pos, ht_lt⟩
    simp only [circleToOnePointFun, hz, ↓reduceIte, onePointToCircleFun]
    rw [half_sub_arctan_cot_div_pi hmem, ht_coe]

/-- Continuity of `onePointToCircleFun`. -/
theorem continuous_onePointToCircleFun : Continuous onePointToCircleFun := by
  rw [continuous_iff_continuousAt]
  intro ξ
  cases ξ with
  | coe x =>
    have hcomp : ContinuousAt (fun y : ℝ ↦ onePointToCircleFun (y : OnePoint ℝ)) x := by
      change ContinuousAt (fun y : ℝ ↦ ((1 / 2 - Real.arctan y / Real.pi : ℝ) : UnitAddCircle)) x
      exact (QuotientAddGroup.continuous_mk.comp
        (continuous_const.sub (Real.continuous_arctan.div_const Real.pi))).continuousAt
    exact (OnePoint.isOpenEmbedding_coe.continuousAt_iff (x := x)).mp hcomp
  | infty =>
    have hcont_at : Tendsto onePointToCircleFun (𝓝 (∞ : OnePoint ℝ)) (𝓝 (0 : UnitAddCircle)) := by
      rw [OnePoint.nhds_infty_eq, Filter.tendsto_sup]
      refine ⟨?_, tendsto_pure_nhds _ _⟩
      rw [Filter.tendsto_map'_iff]
      have hpos : Tendsto (fun x : ℝ ↦ ((1 / 2 - Real.arctan x / Real.pi : ℝ) : UnitAddCircle))
          atTop (𝓝 (0 : UnitAddCircle)) := by
        have hlim : Tendsto (fun x : ℝ ↦ 1 / 2 - Real.arctan x / Real.pi) atTop (𝓝 0) := by
          have h1 : Tendsto (fun x : ℝ ↦ Real.arctan x / Real.pi)
              atTop (𝓝 (Real.pi / 2 / Real.pi)) :=
            (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).div_const Real.pi
          have hsimp : Real.pi / 2 / Real.pi = 1 / 2 := by field_simp [Real.pi_ne_zero]
          rw [hsimp] at h1
          have h2 := tendsto_const_nhds (x := (1 / 2 : ℝ)).sub h1
          simpa using h2
        exact (QuotientAddGroup.continuous_mk.tendsto 0).comp hlim
      have hneg : Tendsto (fun x : ℝ ↦ ((1 / 2 - Real.arctan x / Real.pi : ℝ) : UnitAddCircle))
          atBot (𝓝 (0 : UnitAddCircle)) := by
        have hlim : Tendsto (fun x : ℝ ↦ 1 / 2 - Real.arctan x / Real.pi) atBot (𝓝 1) := by
          have h1 : Tendsto (fun x : ℝ ↦ Real.arctan x / Real.pi)
              atBot (𝓝 (-(Real.pi / 2) / Real.pi)) :=
            (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).div_const Real.pi
          have hsimp : -(Real.pi / 2) / Real.pi = -(1 / 2) := by field_simp [Real.pi_ne_zero]
          rw [hsimp] at h1
          have h2 := tendsto_const_nhds (x := (1 / 2 : ℝ)).sub h1
          norm_num at h2
          exact h2
        have h10 : ((1 : ℝ) : UnitAddCircle) = (0 : UnitAddCircle) := by
          rw [QuotientAddGroup.eq_zero_iff]
          exact ⟨1, by simp⟩
        rw [← h10]
        exact (QuotientAddGroup.continuous_mk.tendsto 1).comp hlim
      have hcocompact : coclosedCompact ℝ = atBot ⊔ atTop := by
        rw [coclosedCompact_eq_cocompact, cocompact_eq_atBot_atTop]
      rw [hcocompact, Filter.tendsto_sup]
      exact ⟨hneg, hpos⟩
    exact hcont_at

/-- Canonical homeomorphism `UnitAddCircle ≃ₜ OnePoint ℝ` sending `0` to `∞` and
`(t : UnitAddCircle)` (`t ∈ (0, 1)`) to `cot (π t)`, intertwining `PSL(2, ℝ).circleActionHom`
with the Möbius action on `OnePoint ℝ`. -/
noncomputable def unitAddCircleEquivOnePointReal : UnitAddCircle ≃ₜ OnePoint ℝ :=
  (Continuous.homeoOfEquivCompactToT2
    (f := ⟨onePointToCircleFun, circleToOnePointFun,
      circleToOnePointFun_onePointToCircleFun, onePointToCircleFun_circleToOnePointFun⟩)
    continuous_onePointToCircleFun).symm

/-- `unitAddCircleEquivOnePointReal` sends `0` to `∞`. -/
@[simp, grind =] theorem unitAddCircleEquivOnePointReal_zero :
    unitAddCircleEquivOnePointReal 0 = (∞ : OnePoint ℝ) := by
  change circleToOnePointFun 0 = ∞
  simp [circleToOnePointFun]

/-- Inverse of `unitAddCircleEquivOnePointReal` at `∞` is `0`. -/
@[simp, grind =] theorem unitAddCircleEquivOnePointReal_symm_infty :
    unitAddCircleEquivOnePointReal.symm (∞ : OnePoint ℝ) = 0 := rfl

/-- Evaluation of `unitAddCircleEquivOnePointReal.symm` on finite points `x : ℝ`. -/
@[simp, grind =] theorem unitAddCircleEquivOnePointReal_symm_coe (x : ℝ) :
    unitAddCircleEquivOnePointReal.symm (x : OnePoint ℝ) =
      ((1 / 2 - Real.arctan x / Real.pi : ℝ) : UnitAddCircle) := rfl

/-- Evaluation of `unitAddCircleEquivOnePointReal` on `(t : UnitAddCircle)` for `t ∈ (0, 1)`. -/
theorem unitAddCircleEquivOnePointReal_coe_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    unitAddCircleEquivOnePointReal (t : UnitAddCircle) =
      ((Real.cos (Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : OnePoint ℝ) := by
  change circleToOnePointFun (t : UnitAddCircle) = _
  simp only [circleToOnePointFun, coe_ne_zero_of_mem_Ioo ht, ↓reduceIte,
    fract_out_eq_of_mem_Ioo ht]

/-- `unitAddCircleEquivOnePointReal` intertwines `PSL(2, ℝ).circleActionHom` with the Möbius action
of `PSL(2, ℝ)` on `OnePoint ℝ`. -/
theorem unitAddCircleEquivOnePointReal_circleActionHom (q : PSL(2, ℝ)) (z : UnitAddCircle) :
    unitAddCircleEquivOnePointReal (Matrix.ProjectiveSpecialLinearGroup.circleActionHom q z) =
      q • unitAddCircleEquivOnePointReal z := by
  obtain ⟨γ, rfl⟩ := UniversalCoverPSL2.surjective_toPSL2 q
  obtain ⟨g, rfl⟩ := UniversalCoverPSL2.surjective_ofGL2Cover γ
  rw [Matrix.ProjectiveSpecialLinearGroup.circleActionHom_toPSL2,
    UniversalCoverPSL2.coe_ofGL2Cover, UniversalCoverPSL2.toPSL2_ofGL2Cover]
  -- Pick `φ : ℝ` representing `z` with `0 ≤ φ < 1`.
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective z
  set t : ℝ := Int.fract φ
  have ht_coe : (t : UnitAddCircle) = (φ : UnitAddCircle) := by
    have hdiff : t = φ - (⌊φ⌋ : ℝ) := rfl
    rw [hdiff, QuotientAddGroup.mk_sub]
    have hint : ((⌊φ⌋ : ℝ) : UnitAddCircle) = 0 := by
      rw [QuotientAddGroup.eq_zero_iff]; exact ⟨⌊φ⌋, by simp⟩
    rw [hint, sub_zero]
  rw [← ht_coe, CircleDeg1Lift.toUnitAddCircleHomeo_coe,
    Complex.UniversalCoverGL2Pos.toUnitsCircleDeg1Lift_apply]
  -- Compute the matrix entries `M = linEquivToSL2 g.linEquiv g.realDet_pos`.
  set s : ℝ := Real.sqrt (Complex.realDet g.linEquiv.toLinearMap)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr g.realDet_pos
  set M : SL(2, ℝ) := UniversalCoverPSL2.linEquivToSL2 g.linEquiv g.realDet_pos
  have hgl : UniversalCoverPSL2.gl2CoverToPSL2 g = (M : PSL(2, ℝ)) := rfl
  rw [hgl, OnePoint.pslMk_smul]
  have hM00 : (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = s⁻¹ * (g.linEquiv 1).re := by
    change (s⁻¹ • LinearMap.toMatrix Complex.basisOneI Complex.basisOneI g.linEquiv.toLinearMap)
      0 0 = _
    simp [Matrix.smul_apply, LinearMap.toMatrix_apply, Complex.coe_basisOneI,
      Complex.coe_basisOneI_repr]
  have hM01 : (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = s⁻¹ * (g.linEquiv Complex.I).re := by
    change (s⁻¹ • LinearMap.toMatrix Complex.basisOneI Complex.basisOneI g.linEquiv.toLinearMap)
      0 1 = _
    simp [Matrix.smul_apply, LinearMap.toMatrix_apply, Complex.coe_basisOneI,
      Complex.coe_basisOneI_repr]
  have hM10 : (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = s⁻¹ * (g.linEquiv 1).im := by
    change (s⁻¹ • LinearMap.toMatrix Complex.basisOneI Complex.basisOneI g.linEquiv.toLinearMap)
      1 0 = _
    simp [Matrix.smul_apply, LinearMap.toMatrix_apply, Complex.coe_basisOneI,
      Complex.coe_basisOneI_repr]
  have hM11 : (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = s⁻¹ * (g.linEquiv Complex.I).im := by
    change (s⁻¹ • LinearMap.toMatrix Complex.basisOneI Complex.basisOneI g.linEquiv.toLinearMap)
      1 1 = _
    simp [Matrix.smul_apply, LinearMap.toMatrix_apply, Complex.coe_basisOneI,
      Complex.coe_basisOneI_repr]
  -- Evaluate `g.linEquiv (exp (π t I))` using both ray compatibility and `ℝ`-linearity.
  obtain ⟨r, hr_pos, hray⟩ := g.exists_pos_linEquiv_exp t
  have hlin_exp : g.linEquiv (Complex.exp (Real.pi * (t : ℂ) * Complex.I)) =
      Real.cos (Real.pi * t) • g.linEquiv 1 + Real.sin (Real.pi * t) • g.linEquiv Complex.I := by
    have hexp : Complex.exp (Real.pi * (t : ℂ) * Complex.I) =
        Real.cos (Real.pi * t) • (1 : ℂ) + Real.sin (Real.pi * t) • Complex.I := by
      rw [show Real.pi * (t : ℂ) * Complex.I = ((Real.pi * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp [Complex.real_smul]
    rw [hexp, map_add, map_smul, map_smul]
  have hre_eq : r * Real.cos (Real.pi * g.phaseMap t) =
      Real.cos (Real.pi * t) * (g.linEquiv 1).re +
        Real.sin (Real.pi * t) * (g.linEquiv Complex.I).re := by
    have h := congr_arg Complex.re (hray.symm.trans hlin_exp)
    have hexp_g : Complex.exp (Real.pi * (g.phaseMap t : ℂ) * Complex.I) =
        ((Real.cos (Real.pi * g.phaseMap t) : ℝ) : ℂ) +
        ((Real.sin (Real.pi * g.phaseMap t) : ℝ) : ℂ) * Complex.I := by
      rw [show Real.pi * (g.phaseMap t : ℂ) * Complex.I =
          ((Real.pi * g.phaseMap t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hexp_g] at h
    simpa [Complex.mul_re, Complex.add_re, Complex.smul_re, ← Complex.ofReal_mul,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin] using h
  have him_eq : r * Real.sin (Real.pi * g.phaseMap t) =
      Real.cos (Real.pi * t) * (g.linEquiv 1).im +
        Real.sin (Real.pi * t) * (g.linEquiv Complex.I).im := by
    have h := congr_arg Complex.im (hray.symm.trans hlin_exp)
    have hexp_g : Complex.exp (Real.pi * (g.phaseMap t : ℂ) * Complex.I) =
        ((Real.cos (Real.pi * g.phaseMap t) : ℝ) : ℂ) +
        ((Real.sin (Real.pi * g.phaseMap t) : ℝ) : ℂ) * Complex.I := by
      rw [show Real.pi * (g.phaseMap t : ℂ) * Complex.I =
          ((Real.pi * g.phaseMap t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hexp_g] at h
    simpa [Complex.mul_im, Complex.add_im, Complex.smul_im, ← Complex.ofReal_mul,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin] using h
  -- Rewrite the LHS in terms of `cos(π g.phaseMap t)` and `sin(π g.phaseMap t)`.
  have hlhs_case : unitAddCircleEquivOnePointReal ((g.phaseMap t : ℝ) : UnitAddCircle) =
      if Real.sin (Real.pi * g.phaseMap t) = 0 then (∞ : OnePoint ℝ)
      else ((Real.cos (Real.pi * g.phaseMap t) / Real.sin (Real.pi * g.phaseMap t) : ℝ) :
        OnePoint ℝ) := by
    set u : ℝ := Int.fract (g.phaseMap t)
    set n : ℤ := ⌊g.phaseMap t⌋
    have hu_coe : (u : UnitAddCircle) = ((g.phaseMap t : ℝ) : UnitAddCircle) := by
      have hdiff : u = g.phaseMap t - (n : ℝ) := rfl
      rw [hdiff, QuotientAddGroup.mk_sub]
      have hint : ((n : ℝ) : UnitAddCircle) = 0 := by
        rw [QuotientAddGroup.eq_zero_iff]; exact ⟨n, by simp⟩
      rw [hint, sub_zero]
    rw [← hu_coe]
    have hgu : Real.pi * g.phaseMap t = Real.pi * u + (n : ℤ) * Real.pi := by
      have hfl : g.phaseMap t = u + (n : ℝ) := by
        dsimp only [u, n]; linarith [Int.floor_add_fract (g.phaseMap t)]
      calc Real.pi * g.phaseMap t = Real.pi * (u + (n : ℝ)) := by rw [hfl]
        _ = Real.pi * u + (n : ℤ) * Real.pi := by ring
    have hsin_eq : Real.sin (Real.pi * g.phaseMap t) =
        (-1 : ℝ) ^ n * Real.sin (Real.pi * u) := by
      rw [hgu, Real.sin_add_int_mul_pi]
    have hcos_eq : Real.cos (Real.pi * g.phaseMap t) =
        (-1 : ℝ) ^ n * Real.cos (Real.pi * u) := by
      rw [hgu, Real.cos_add_int_mul_pi]
    have hsign_ne : ((-1 : ℝ) ^ n) ≠ 0 := zpow_ne_zero _ (by norm_num)
    rcases eq_or_lt_of_le (Int.fract_nonneg (g.phaseMap t)) with hu0 | hu_pos
    · have hu0' : u = 0 := hu0.symm
      rw [hu0'] at hsin_eq ⊢
      simp [hsin_eq]
    · have hu_mem : u ∈ Ioo (0 : ℝ) 1 := ⟨hu_pos, Int.fract_lt_one _⟩
      have hsin_u : 0 < Real.sin (Real.pi * u) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu_mem.1)
          (by nlinarith [Real.pi_pos, hu_mem.2])
      have hsin_ne : Real.sin (Real.pi * g.phaseMap t) ≠ 0 := by
        rw [hsin_eq]; exact mul_ne_zero hsign_ne hsin_u.ne'
      simp only [hsin_ne, ↓reduceIte]
      rw [unitAddCircleEquivOnePointReal_coe_of_mem_Ioo hu_mem, hcos_eq, hsin_eq,
        mul_div_mul_left _ _ hsign_ne]
  rw [hlhs_case]
  -- Split on `t = 0` (`z = 0`, `∞`) vs `t ∈ (0, 1)` (`x = cot (π t)`).
  rcases eq_or_lt_of_le (Int.fract_nonneg φ) with ht0 | ht_pos
  · have ht0' : t = 0 := ht0.symm
    rw [ht0'] at hre_eq him_eq ⊢
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero] at hre_eq him_eq
    have hcoe0 : ((0 : ℝ) : UnitAddCircle) = 0 := rfl
    rw [hcoe0, unitAddCircleEquivOnePointReal_zero, OnePoint.smul_infty_eq_ite]
    have hM10_zero : ((M : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 ↔
        Real.sin (Real.pi * g.phaseMap 0) = 0 := by
      change (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 ↔ _
      rw [hM10, mul_eq_zero, or_iff_right (inv_ne_zero hs_pos.ne'), ← him_eq, mul_eq_zero,
        or_iff_right hr_pos.ne']
    split_ifs with hsin h10 h10
    · rfl
    · exfalso; exact h10 (hM10_zero.mpr hsin)
    · exfalso; exact hsin (hM10_zero.mp h10)
    · congr 1
      change _ = (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 / (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0
      rw [hM00, hM10, mul_div_mul_left _ _ (inv_ne_zero hs_pos.ne'), ← hre_eq, ← him_eq,
        mul_div_mul_left _ _ hr_pos.ne']
  · have ht_mem : t ∈ Ioo (0 : ℝ) 1 := ⟨ht_pos, Int.fract_lt_one _⟩
    have hsin_t : 0 < Real.sin (Real.pi * t) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht_mem.1)
        (by nlinarith [Real.pi_pos, ht_mem.2])
    rw [unitAddCircleEquivOnePointReal_coe_of_mem_Ioo ht_mem, OnePoint.smul_some_eq_ite]
    set x : ℝ := Real.cos (Real.pi * t) / Real.sin (Real.pi * t)
    have hnum : ((M : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * x +
        ((M : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
        (s * Real.sin (Real.pi * t))⁻¹ * (r * Real.cos (Real.pi * g.phaseMap t)) := by
      change (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * x + (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = _
      rw [hM00, hM01, hre_eq]
      dsimp only [x]
      field_simp [hs_pos.ne', hsin_t.ne']
    have hden : ((M : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x +
        ((M : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
        (s * Real.sin (Real.pi * t))⁻¹ * (r * Real.sin (Real.pi * g.phaseMap t)) := by
      change (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x + (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = _
      rw [hM10, hM11, him_eq]
      dsimp only [x]
      field_simp [hs_pos.ne', hsin_t.ne']
    have hden_zero : ((M : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x +
        ((M : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 ↔
        Real.sin (Real.pi * g.phaseMap t) = 0 := by
      rw [hden, mul_eq_zero, mul_eq_zero,
        or_iff_right (inv_ne_zero (mul_ne_zero hs_pos.ne' hsin_t.ne')),
        or_iff_right hr_pos.ne']
    split_ifs with hsin hden0 hden0
    · rfl
    · exfalso; exact hden0 (hden_zero.mpr hsin)
    · exfalso; exact hsin (hden_zero.mp hden0)
    · congr 1
      rw [hnum, hden]
      have hfactor : (s * Real.sin (Real.pi * t))⁻¹ ≠ 0 :=
        inv_ne_zero (mul_ne_zero hs_pos.ne' hsin_t.ne')
      rw [mul_div_mul_left _ _ hfactor, mul_div_mul_left _ _ hr_pos.ne']

end OnePointEquivariance

section CommutingFixedPoints

/-- Multiplying a unit degree-one lift by the integer shift `intShiftHom m` adds `m` to its
translation number. -/
theorem unitTranslationNumber_mul_intShiftHom (F : Units CircleDeg1Lift)
    (m : Multiplicative ℤ) :
    CircleDeg1Lift.unitTranslationNumber (F * CircleDeg1Lift.intShiftHom m) =
      CircleDeg1Lift.unitTranslationNumber F + ((Multiplicative.toAdd m : ℤ) : ℝ) := by
  have hc : Commute (F : CircleDeg1Lift) (CircleDeg1Lift.intShiftHom m : CircleDeg1Lift) := by
    have hcm : F * CircleDeg1Lift.intShiftHom m = CircleDeg1Lift.intShiftHom m * F :=
      Subgroup.mem_center_iff.mp (CircleDeg1Lift.intShiftHom_mem_center m) F
    exact congr_arg Units.val hcm
  rw [CircleDeg1Lift.unitTranslationNumber_apply, Units.val_mul,
    CircleDeg1Lift.translationNumber_mul_of_commute hc,
    ← CircleDeg1Lift.unitTranslationNumber_apply,
    show (CircleDeg1Lift.intShiftHom m : CircleDeg1Lift).translationNumber =
      ((Multiplicative.toAdd m : ℤ) : ℝ) by
      simpa [CircleDeg1Lift.unitTranslationNumber_apply] using
        CircleDeg1Lift.unitTranslationNumber_intShiftHom (Multiplicative.toAdd m)]

/-- Every orientation-preserving circle homeomorphism fixing a point has a unique lift in
`Units CircleDeg1Lift` with `unitTranslationNumber = 0`. -/
theorem existsUnique_lift_zero_translationNumber {f : UnitAddCircle ≃ₜ UnitAddCircle}
    (hf : IsOrientationPreservingCircleHomeo f) (hfix : ∃ p : UnitAddCircle, f p = p) :
    ∃! F : Units CircleDeg1Lift,
      CircleDeg1Lift.toUnitAddCircleHomeo F = f ∧ CircleDeg1Lift.unitTranslationNumber F = 0 := by
  obtain ⟨F₀, hF₀⟩ := (CircleDeg1Lift.mem_range_toUnitAddCircleHomeo_iff f).mpr hf
  obtain ⟨p, hp⟩ := hfix
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective p
  have hFx : (((F₀ : CircleDeg1Lift) x : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
    rw [← CircleDeg1Lift.toUnitAddCircleHomeo_coe, hF₀, hp]
  have hsub : -x + (F₀ : CircleDeg1Lift) x ∈ AddSubgroup.zmultiples (1 : ℝ) :=
    QuotientAddGroup.eq.mp hFx.symm
  obtain ⟨k, hk⟩ := hsub
  have hFx_eq : (F₀ : CircleDeg1Lift) x = x + k := by
    have hk' : (k : ℝ) = -x + (F₀ : CircleDeg1Lift) x := by simpa using hk
    linarith
  let F : Units CircleDeg1Lift :=
    F₀ * CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd (-k))
  have hFtau : CircleDeg1Lift.unitTranslationNumber F = 0 := by
    have h0 : CircleDeg1Lift.unitTranslationNumber F = ((0 : ℤ) : ℝ) := by
      refine (CircleDeg1Lift.unitTranslationNumber_eq_int_iff F 0).mpr ⟨x, ?_⟩
      simp only [Int.cast_zero, add_zero, F, Units.val_mul, CircleDeg1Lift.mul_apply,
        CircleDeg1Lift.intShiftHom_apply, Int.cast_neg]
      have hshift : (F₀ : CircleDeg1Lift) (-(k : ℝ) + x) = (F₀ : CircleDeg1Lift) x - (k : ℝ) := by
        have h1 : (F₀ : CircleDeg1Lift) (x + ((-k : ℤ) : ℝ)) =
            (F₀ : CircleDeg1Lift) x + ((-k : ℤ) : ℝ) := (F₀ : CircleDeg1Lift).map_add_int x (-k)
        have harg : (-(k : ℝ) + x) = x + ((-k : ℤ) : ℝ) := by push_cast; ring
        rw [harg, h1]; push_cast; ring
      rw [hshift, hFx_eq]; ring
    simpa using h0
  refine ⟨F, ⟨?_, hFtau⟩, ?_⟩
  · rw [map_mul, hF₀,
      (CircleDeg1Lift.toUnitAddCircleHomeo_eq_one_iff _).mpr ⟨-k, rfl⟩, mul_one]
  · rintro G ⟨hG, hGtau⟩
    have hker : G * F⁻¹ ∈ CircleDeg1Lift.toUnitAddCircleHomeo.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hG,
        show CircleDeg1Lift.toUnitAddCircleHomeo F = f by
          rw [map_mul, hF₀, (CircleDeg1Lift.toUnitAddCircleHomeo_eq_one_iff _).mpr ⟨-k, rfl⟩,
            mul_one],
        mul_inv_cancel]
    rw [CircleDeg1Lift.ker_toUnitAddCircleHomeo_eq_range_intShiftHom] at hker
    obtain ⟨m, hm⟩ := hker
    have hGF : G = F * CircleDeg1Lift.intShiftHom m := by
      calc G = (G * F⁻¹) * F := by group
        _ = CircleDeg1Lift.intShiftHom m * F := by rw [hm]
        _ = F * CircleDeg1Lift.intShiftHom m :=
            (Subgroup.mem_center_iff.mp (CircleDeg1Lift.intShiftHom_mem_center m) F).symm
    have htau_eq : CircleDeg1Lift.unitTranslationNumber G =
        CircleDeg1Lift.unitTranslationNumber F + ((Multiplicative.toAdd m : ℤ) : ℝ) := by
      rw [hGF, unitTranslationNumber_mul_intShiftHom]
    rw [hGtau, hFtau, zero_add] at htau_eq
    have hm0 : Multiplicative.toAdd m = 0 := by exact_mod_cast htau_eq.symm
    have hm1 : m = 1 := Multiplicative.toAdd.injective hm0
    rw [hGF, hm1, map_one, mul_one]

/-- If `f` and `g` are commuting orientation-preserving circle homeomorphisms with lifts `F`, `G`
having zero translation number, then `F` and `G` commute on `ℝ`. -/
theorem commute_lifts_of_commute {F G : Units CircleDeg1Lift}
    (hcomm : CircleDeg1Lift.toUnitAddCircleHomeo F * CircleDeg1Lift.toUnitAddCircleHomeo G =
      CircleDeg1Lift.toUnitAddCircleHomeo G * CircleDeg1Lift.toUnitAddCircleHomeo F) :
    F * G = G * F := by
  have hker : (F * G) * (G * F)⁻¹ ∈ CircleDeg1Lift.toUnitAddCircleHomeo.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, hcomm, mul_inv_cancel]
  rw [CircleDeg1Lift.ker_toUnitAddCircleHomeo_eq_range_intShiftHom] at hker
  obtain ⟨m, hm⟩ := hker
  have hFG : F * G = (G * F) * CircleDeg1Lift.intShiftHom m := by
    calc F * G = ((F * G) * (G * F)⁻¹) * (G * F) := by group
      _ = CircleDeg1Lift.intShiftHom m * (G * F) := by rw [hm]
      _ = (G * F) * CircleDeg1Lift.intShiftHom m :=
          (Subgroup.mem_center_iff.mp (CircleDeg1Lift.intShiftHom_mem_center m) (G * F)).symm
  have hconj : G * F = G * (F * G) * G⁻¹ := by group
  have htau_conj : CircleDeg1Lift.unitTranslationNumber (G * F) =
      CircleDeg1Lift.unitTranslationNumber (F * G) := by
    rw [hconj, CircleDeg1Lift.unitTranslationNumber_apply, Units.val_mul, Units.val_mul,
      CircleDeg1Lift.translationNumber_conj_eq G ((F * G : Units CircleDeg1Lift) : CircleDeg1Lift)]
    rfl
  have htau_shift : CircleDeg1Lift.unitTranslationNumber (F * G) =
      CircleDeg1Lift.unitTranslationNumber (G * F) + ((Multiplicative.toAdd m : ℤ) : ℝ) := by
    rw [hFG, unitTranslationNumber_mul_intShiftHom]
  rw [htau_conj] at htau_shift
  have hm0 : Multiplicative.toAdd m = 0 := by
    have : ((Multiplicative.toAdd m : ℤ) : ℝ) = 0 := by linarith
    exact_mod_cast this
  have hm1 : m = 1 := Multiplicative.toAdd.injective hm0
  rw [hFG, hm1, map_one, mul_one]

/-- If `f ∈ Homeo⁺(S¹)` fixes some point of `S¹` and preserves a nonempty closed subset `K ⊆ S¹`
(`f '' K = K`), then `f` fixes a point inside `K`. -/
theorem exists_fixedPt_in_isClosed_of_zero_translationNumber
    {f : UnitAddCircle ≃ₜ UnitAddCircle} (hf : IsOrientationPreservingCircleHomeo f)
    (hfix : ∃ p : UnitAddCircle, f p = p) {K : Set UnitAddCircle}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_inv : ∀ z ∈ K, f z ∈ K ∧ f.symm z ∈ K) :
    ∃ p ∈ K, f p = p := by
  obtain ⟨F, ⟨hF, hFtau⟩, _⟩ := existsUnique_lift_zero_translationNumber hf hfix
  obtain ⟨y₀, hy₀⟩ :=
    (CircleDeg1Lift.unitTranslationNumber_eq_int_iff F 0).mp (by simpa using hFtau)
  rw [Int.cast_zero, add_zero] at hy₀
  let E : Set ℝ := ((↑) : ℝ → UnitAddCircle) ⁻¹' K
  have hE_closed : IsClosed E := hK_closed.preimage QuotientAddGroup.continuous_mk
  have hE_inv : ∀ x ∈ E, (F : CircleDeg1Lift) x ∈ E ∧ ((F⁻¹ : Units CircleDeg1Lift) :
      CircleDeg1Lift) x ∈ E := by
    intro x hx
    constructor
    · change (((F : CircleDeg1Lift) x : ℝ) : UnitAddCircle) ∈ K
      rw [← CircleDeg1Lift.toUnitAddCircleHomeo_coe, hF]
      exact (hK_inv _ hx).1
    · change ((((F⁻¹ : Units CircleDeg1Lift) : CircleDeg1Lift) x : ℝ) : UnitAddCircle) ∈ K
      rw [← CircleDeg1Lift.toUnitAddCircleHomeo_coe, map_inv, hF]
      exact (hK_inv _ hx).2
  let S : Set ℝ := {x ∈ E | x ≤ y₀}
  have hS_ne : S.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hK_ne
    obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective p₀
    let n : ℤ := ⌈x₀ - y₀⌉
    refine ⟨x₀ - n, ?_, ?_⟩
    · change ((x₀ - (n : ℝ) : ℝ) : UnitAddCircle) ∈ K
      rw [QuotientAddGroup.mk_sub]
      have hint : ((n : ℝ) : UnitAddCircle) = 0 := by
        rw [QuotientAddGroup.eq_zero_iff]; exact ⟨n, by simp⟩
      rw [hint, sub_zero]
      exact hp₀
    · linarith [Int.le_ceil (x₀ - y₀)]
  have hS_bdd : BddAbove S := ⟨y₀, fun _ hx ↦ hx.2⟩
  set x₁ : ℝ := sSup S
  have hx₁_mem : x₁ ∈ S := (hE_closed.inter isClosed_Iic).csSup_mem hS_ne hS_bdd
  have hFx₁_le : (F : CircleDeg1Lift) x₁ ≤ x₁ := by
    have hmem : (F : CircleDeg1Lift) x₁ ∈ S :=
      ⟨(hE_inv x₁ hx₁_mem.1).1, ((F : CircleDeg1Lift).mono hx₁_mem.2).trans_eq hy₀⟩
    exact le_csSup hS_bdd hmem
  have hFinv_y₀ : ((F⁻¹ : Units CircleDeg1Lift) : CircleDeg1Lift) y₀ = y₀ := by
    have h1 : (((F⁻¹ * F : Units CircleDeg1Lift) : CircleDeg1Lift) y₀) = y₀ := by simp
    rw [Units.val_mul, CircleDeg1Lift.mul_apply, hy₀] at h1
    exact h1
  have hFinvx₁_le : ((F⁻¹ : Units CircleDeg1Lift) : CircleDeg1Lift) x₁ ≤ x₁ := by
    have hmem : ((F⁻¹ : Units CircleDeg1Lift) : CircleDeg1Lift) x₁ ∈ S :=
      ⟨(hE_inv x₁ hx₁_mem.1).2,
        (((F⁻¹ : Units CircleDeg1Lift) : CircleDeg1Lift).mono hx₁_mem.2).trans_eq hFinv_y₀⟩
    exact le_csSup hS_bdd hmem
  have hx₁_le : x₁ ≤ (F : CircleDeg1Lift) x₁ := by
    have h := (F : CircleDeg1Lift).mono hFinvx₁_le
    have hcancel : (F : CircleDeg1Lift) (((F⁻¹ : Units CircleDeg1Lift) : CircleDeg1Lift) x₁) =
        x₁ := by
      change ((F * F⁻¹ : Units CircleDeg1Lift) : CircleDeg1Lift) x₁ = x₁
      simp
    rwa [hcancel] at h
  have hFx₁ : (F : CircleDeg1Lift) x₁ = x₁ := le_antisymm hFx₁_le hx₁_le
  refine ⟨(x₁ : UnitAddCircle), hx₁_mem.1, ?_⟩
  rw [← hF, CircleDeg1Lift.toUnitAddCircleHomeo_coe, hFx₁]

/-- Any commuting family of orientation-preserving circle homeomorphisms, each admitting a fixed
point and preserving a nonempty closed subset `K ⊆ S¹`, has a common fixed point inside `K`. -/
theorem exists_common_fixedPt_of_comm_of_exists_fixedPt {ι : Type*}
    (f : ι → (UnitAddCircle ≃ₜ UnitAddCircle))
    (horient : ∀ i, IsOrientationPreservingCircleHomeo (f i))
    (hfix : ∀ i, ∃ p : UnitAddCircle, f i p = p)
    (hcomm : ∀ i j, f i * f j = f j * f i)
    {K : Set UnitAddCircle} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_inv : ∀ i, ∀ z ∈ K, f i z ∈ K ∧ (f i).symm z ∈ K) :
    ∃ p ∈ K, ∀ i, f i p = p := by
  classical
  -- Show every finite subset `s : Finset ι` has a common fixed point in `K`.
  have hfin : ∀ s : Finset ι, (K ∩ ⋂ i ∈ s, {z : UnitAddCircle | f i z = z}).Nonempty := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hK_ne
    | @insert a s ha ih =>
      set L : Set UnitAddCircle := K ∩ ⋂ i ∈ s, {z : UnitAddCircle | f i z = z}
      have hL_closed : IsClosed L :=
        hK_closed.inter (isClosed_biInter fun i _ ↦ isClosed_eq (f i).continuous continuous_id)
      have hL_inv : ∀ z ∈ L, f a z ∈ L ∧ (f a).symm z ∈ L := by
        intro z hz
        constructor
        · refine ⟨(hK_inv a z hz.1).1, Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
          have hzi : f i z = z := Set.mem_iInter₂.mp hz.2 i hi
          have hci := congr_arg (fun h : UnitAddCircle ≃ₜ UnitAddCircle ↦ h z) (hcomm i a)
          change f i (f a z) = f a (f i z) at hci
          exact hci.trans (by rw [hzi])
        · refine ⟨(hK_inv a z hz.1).2, Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
          have hzi : f i z = z := Set.mem_iInter₂.mp hz.2 i hi
          have hcomm_inv : f i * (f a)⁻¹ = (f a)⁻¹ * f i := by
            calc f i * (f a)⁻¹ = (f a)⁻¹ * (f a * f i) * (f a)⁻¹ := by group
              _ = (f a)⁻¹ * (f i * f a) * (f a)⁻¹ := by rw [hcomm a i]
              _ = (f a)⁻¹ * f i := by group
          have hci := congr_arg (fun h : UnitAddCircle ≃ₜ UnitAddCircle ↦ h z) hcomm_inv
          change f i ((f a).symm z) = (f a).symm (f i z) at hci
          exact hci.trans (by rw [hzi])
      obtain ⟨p, hpL, hpa⟩ := exists_fixedPt_in_isClosed_of_zero_translationNumber
        (horient a) (hfix a) ih hL_closed hL_inv
      refine ⟨p, hpL.1, Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hpa
      · exact Set.mem_iInter₂.mp hpL.2 i his
  -- Apply compactness of `K` via the finite intersection property.
  let Fset : ι → Set UnitAddCircle := fun i ↦ {z : UnitAddCircle | f i z = z}
  have hFclosed : ∀ i, IsClosed (Fset i) := fun i ↦ isClosed_eq (f i).continuous continuous_id
  have hK_compact : IsCompact K := hK_closed.isCompact
  have hne_inter : (K ∩ ⋂ i, Fset i).Nonempty :=
    hK_compact.inter_iInter_nonempty Fset hFclosed hfin
  obtain ⟨p, hpK, hpall⟩ := hne_inter
  exact ⟨p, hpK, fun i ↦ Set.mem_iInter.mp hpall i⟩

end CommutingFixedPoints

end Dynamics

