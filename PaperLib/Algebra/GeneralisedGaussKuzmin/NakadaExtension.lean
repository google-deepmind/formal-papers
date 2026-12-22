module

public import PaperLib.Algebra.GeneralisedGaussKuzmin.InvariantMeasure

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nakada's Natural Extension of the Gauss Map and Its Invariant Probability Measure

This module constructs Nakada's planar natural extension `(\Omega, \bar\nu_G, \mathcal{G})` of the
classical Gauss continued-fraction dynamical system `([0, 1), \nu_G, G)` over `ℝ × ℝ`, proves the
exact rectangular integration formula `\bar\nu_G([0, a] × [0, b]) = \log(1 + ab) / \log 2`,
establishes that both coordinate projections are measure-preserving factors onto
`(ℝ, gaussMeasure)`, and proves exact Borel measure invariance of `\bar\nu_G` under `\mathcal{G}`.

## Main declarations

- **Domain and Markov rectangles**: `GenContFract.nakadaDomain`,
  `GenContFract.measurableSet_nakadaDomain`, `GenContFract.closure_nakadaDomain`,
  `GenContFract.nakadaVerticalRect`, `GenContFract.nakadaHorizontalRect`.
- **Planar natural extension map**: `GenContFract.nakadaMap`, `GenContFract.nakadaMap_zero_left`,
  `GenContFract.nakadaMap_of_ne_zero`, `GenContFract.nakadaMap_fst`,
  `GenContFract.iterate_nakadaMap_fst`, `GenContFract.nakadaMap_snd_eq_gaussBranch`,
  `GenContFract.mapsTo_nakadaMap_nakadaDomain`,
  `GenContFract.iterate_nakadaMap_mem_nakadaDomain`, `GenContFract.measurable_nakadaMap`,
  `GenContFract.bijOn_nakadaMap_open_rect`.
- **Invariant density and probability measure**: `GenContFract.nakadaDensity`,
  `GenContFract.nakadaDensity_pole_witness`, `GenContFract.nakadaDensity_pos_of_nonneg`,
  `GenContFract.nakadaDensity_bounds`, `GenContFract.continuousOn_nakadaDensity`,
  `GenContFract.setIntegral_nakadaDensity_Icc_prod_Icc`,
  `GenContFract.setIntegral_nakadaDensity_nakadaDomain`, `GenContFract.nakadaMeasure`,
  `GenContFract.instIsProbabilityMeasureNakadaMeasure`,
  `GenContFract.nakadaMeasure_apply`, `GenContFract.nakadaMeasure_real_apply`,
  `GenContFract.nakadaMeasure_eq_zero_iff`, `GenContFract.ae_nakadaMeasure_eq`,
  `GenContFract.nakadaMeasure_real_Icc_prod_Icc`, `GenContFract.nakadaMeasure_real_Ico_prod_Icc`.
- **Coordinate marginals and measure preservation**:
  `GenContFract.measurePreserving_fst_nakadaMeasure`,
  `GenContFract.measurePreserving_snd_nakadaMeasure`,
  `GenContFract.measurePreserving_nakadaMap`, `GenContFract.nakadaMeasure_preimage_nakadaMap`.
- **Concrete witnesses**: `GenContFract.nakadaMap_eval_witness`,
  `GenContFract.nakadaMeasure_Icc_witness`.

## References

* Slade Sanderson, *Superoptimal continued fractions*, arXiv:2508.19743 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Matrix Topology

namespace GenContFract

/-! ### 1. Nakada Domain, Map, Density, and Invariant Measure -/

section NakadaBasic

/-- Nakada's planar natural extension domain `Ω = [0, 1) × [0, 1] ⊆ ℝ × ℝ`. -/
def nakadaDomain : Set (ℝ × ℝ) :=
  Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

/-- Definitional unfolding of `GenContFract.nakadaDomain`. -/
theorem nakadaDomain_def : nakadaDomain = Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := rfl

@[simp, grind =]
theorem mem_nakadaDomain_iff {z : ℝ × ℝ} :
    z ∈ nakadaDomain ↔ (0 ≤ z.1 ∧ z.1 < 1) ∧ (0 ≤ z.2 ∧ z.2 ≤ 1) := by
  simp [nakadaDomain]

/-- Borel measurability of `nakadaDomain`. -/
theorem measurableSet_nakadaDomain : MeasurableSet nakadaDomain :=
  measurableSet_Ico.prod measurableSet_Icc

/-- Topological closure of `nakadaDomain` is `[0, 1] × [0, 1]`. -/
theorem closure_nakadaDomain : closure nakadaDomain = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  rw [nakadaDomain_def, closure_prod_eq, closure_Ico zero_lt_one.ne, isClosed_Icc.closure_eq]

/-- `nakadaDomain` is a subset of the compact square `[0, 1] × [0, 1]`. -/
theorem nakadaDomain_subset_Icc_prod_Icc :
    nakadaDomain ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
  prod_mono Ico_subset_Icc_self Subset.rfl

/-- Vertical partition rectangle `Vₐ = ((1 / (a + 1), 1 / a] × [0, 1]) ∩ Ω`. -/
noncomputable def nakadaVerticalRect (a : ℕ) : Set (ℝ × ℝ) :=
  (Ioc (1 / ((a : ℝ) + 1)) (1 / (a : ℝ)) ×ˢ Icc (0 : ℝ) 1) ∩ nakadaDomain

/-- Definitional unfolding of `GenContFract.nakadaVerticalRect`. -/
theorem nakadaVerticalRect_def (a : ℕ) :
    nakadaVerticalRect a =
      (Ioc (1 / ((a : ℝ) + 1)) (1 / (a : ℝ)) ×ˢ Icc (0 : ℝ) 1) ∩ nakadaDomain := rfl

/-- Horizontal partition rectangle `Hₐ = [0, 1) × (1 / (a + 1), 1 / a]`. -/
noncomputable def nakadaHorizontalRect (a : ℕ) : Set (ℝ × ℝ) :=
  Ico (0 : ℝ) 1 ×ˢ Ioc (1 / ((a : ℝ) + 1)) (1 / (a : ℝ))

/-- Definitional unfolding of `GenContFract.nakadaHorizontalRect`. -/
theorem nakadaHorizontalRect_def (a : ℕ) :
    nakadaHorizontalRect a =
      Ico (0 : ℝ) 1 ×ˢ Ioc (1 / ((a : ℝ) + 1)) (1 / (a : ℝ)) := rfl

/-- Nakada's planar natural extension map `𝒢 : ℝ × ℝ → ℝ × ℝ`, fixing `(0, y)` and sending
`(x, y)` with `x ≠ 0` to `(gaussMap x, (⌊1 / x⌋ + y)⁻¹)`. -/
noncomputable def nakadaMap (z : ℝ × ℝ) : ℝ × ℝ :=
  if z.1 = 0 then z else (gaussMap z.1, ((gaussDigit z.1 : ℝ) + z.2)⁻¹)

/-- Definitional unfolding of `GenContFract.nakadaMap`. -/
theorem nakadaMap_def (z : ℝ × ℝ) :
    nakadaMap z = if z.1 = 0 then z else (gaussMap z.1, ((gaussDigit z.1 : ℝ) + z.2)⁻¹) := rfl

/-- `nakadaMap` fixes the vertical boundary line `{0} × ℝ`. -/
@[simp, grind =]
theorem nakadaMap_zero_left (y : ℝ) : nakadaMap (0, y) = (0, y) := by
  simp [nakadaMap]

/-- Formula for `nakadaMap (x, y)` when `x ≠ 0`. -/
theorem nakadaMap_of_ne_zero {x y : ℝ} (hx : x ≠ 0) :
    nakadaMap (x, y) = (gaussMap x, ((gaussDigit x : ℝ) + y)⁻¹) := by
  simp [nakadaMap, hx]

/-- The first coordinate of `nakadaMap z` unconditionally equals `gaussMap z.1`. -/
@[simp, grind =]
theorem nakadaMap_fst (z : ℝ × ℝ) : (nakadaMap z).1 = gaussMap z.1 := by
  by_cases hx : z.1 = 0 <;> simp [nakadaMap, hx]

/-- Iterates of `nakadaMap` project to iterates of `gaussMap` on the first coordinate. -/
@[simp, grind =]
theorem iterate_nakadaMap_fst (n : ℕ) (z : ℝ × ℝ) :
    (nakadaMap^[n] z).1 = gaussMap^[n] z.1 := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, nakadaMap_fst]

/-- When `z.1 ≠ 0`, the second coordinate of `nakadaMap z` is `gaussBranch (gaussDigit z.1) z.2`. -/
theorem nakadaMap_snd_eq_gaussBranch {z : ℝ × ℝ} (hz : z.1 ≠ 0) :
    (nakadaMap z).2 = gaussBranch (gaussDigit z.1 : ℝ) z.2 := by
  simp [nakadaMap, hz, gaussBranch_eq_inv]

/-- `nakadaMap` maps `nakadaDomain` into itself. -/
theorem mapsTo_nakadaMap_nakadaDomain : MapsTo nakadaMap nakadaDomain nakadaDomain := by
  rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  by_cases hx : x = 0
  · subst hx
    simpa [nakadaMap_zero_left] using And.intro (And.intro hx0 hx1) (And.intro hy0 hy1)
  · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
    have hdig : (1 : ℝ) ≤ gaussDigit x := by
      have h1 : (1 : ℤ) ≤ gaussDigit x := by
        rw [gaussDigit_eq_floor_inv, Int.le_floor]
        exact_mod_cast ((one_lt_inv₀ hx_pos).mpr hx1).le
      exact_mod_cast h1
    rw [nakadaMap_of_ne_zero hx, mem_nakadaDomain_iff]
    refine ⟨gaussMap_mem_Ico x, inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩

/-- All forward iterates of `nakadaMap` preserve `nakadaDomain`. -/
theorem iterate_nakadaMap_mem_nakadaDomain {z : ℝ × ℝ} (hz : z ∈ nakadaDomain) (n : ℕ) :
    nakadaMap^[n] z ∈ nakadaDomain :=
  mapsTo_nakadaMap_nakadaDomain.iterate n hz

/-- `nakadaMap` is Borel measurable on `ℝ × ℝ`. -/
theorem measurable_nakadaMap : Measurable nakadaMap := by
  have h1 : Measurable fun z : ℝ × ℝ ↦ (gaussMap z.1, ((gaussDigit z.1 : ℝ) + z.2)⁻¹) := by
    refine Measurable.prodMk (measurable_gaussMap.comp measurable_fst) ?_
    refine ((Measurable.comp (by fun_prop) (measurable_gaussDigit.comp measurable_fst)).add
      measurable_snd).inv
  exact Measurable.ite (measurable_fst (measurableSet_singleton 0)) measurable_id h1

/-- On the open cylinder rectangle `(1 / (a + 2), 1 / (a + 1)) × (0, 1)`, `nakadaMap` is a
bijection onto `(0, 1) × (1 / (a + 2), 1 / (a + 1))`. -/
theorem bijOn_nakadaMap_open_rect (a : ℕ) :
    BijOn nakadaMap
      (Ioo (1 / ((a : ℝ) + 2)) (1 / ((a : ℝ) + 1)) ×ˢ Ioo (0 : ℝ) 1)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (1 / ((a : ℝ) + 2)) (1 / ((a : ℝ) + 1))) := by
  have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have himg : (fun t : ℝ ↦ 1 / ((a : ℝ) + 1 + t)) '' Ioo (0 : ℝ) 1 =
      Ioo (1 / ((a : ℝ) + 2)) (1 / ((a : ℝ) + 1)) := by
    have hgb := image_genGaussBranch_Ioo (α := (1 : ℝ)) (b := (a : ℝ) + 1) zero_lt_one ha1
    convert hgb using 1
    · ext x; simp [genGaussBranch_def, add_assoc]
    · rw [add_assoc, one_add_one_eq_two]
  have hbranch : ∀ t ∈ Ioo (0 : ℝ) 1,
      gaussMap (1 / ((a : ℝ) + 1 + t)) = t ∧
        gaussDigit (1 / ((a : ℝ) + 1 + t)) = ((a + 1 : ℕ) : ℤ) := fun t ht ↦ by
    have hgm := gaussMap_gaussBranch ((a + 1 : ℕ) : ℤ) ht.1.le ht.2
    have hgd := gaussDigit_gaussBranch ((a + 1 : ℕ) : ℤ) ht.1.le ht.2
    rw [gaussBranch_eq_inv] at hgm hgd
    push_cast at hgm hgd
    simpa [one_div] using And.intro hgm hgd
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [← himg] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨hgm, hgd⟩ := hbranch u hu
    have hpos : (0 : ℝ) < (a : ℝ) + 1 + u := by linarith [hu.1]
    have hne : (1 : ℝ) / ((a : ℝ) + 1 + u) ≠ 0 := div_ne_zero one_ne_zero hpos.ne'
    rw [nakadaMap_of_ne_zero hne, hgm, hgd]
    refine ⟨hu, ?_⟩
    rw [← himg]
    refine ⟨y, hy, ?_⟩
    push_cast
    ring_nf
  · rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩ heq
    rw [← himg] at hx₁ hx₂
    obtain ⟨u₁, hu₁, rfl⟩ := hx₁
    obtain ⟨u₂, hu₂, rfl⟩ := hx₂
    obtain ⟨hgm₁, hgd₁⟩ := hbranch u₁ hu₁
    obtain ⟨hgm₂, hgd₂⟩ := hbranch u₂ hu₂
    have hpos₁ : (0 : ℝ) < (a : ℝ) + 1 + u₁ := by linarith [hu₁.1]
    have hpos₂ : (0 : ℝ) < (a : ℝ) + 1 + u₂ := by linarith [hu₂.1]
    have hne₁ : (1 : ℝ) / ((a : ℝ) + 1 + u₁) ≠ 0 := div_ne_zero one_ne_zero hpos₁.ne'
    have hne₂ : (1 : ℝ) / ((a : ℝ) + 1 + u₂) ≠ 0 := div_ne_zero one_ne_zero hpos₂.ne'
    rw [nakadaMap_of_ne_zero hne₁, nakadaMap_of_ne_zero hne₂, hgm₁, hgd₁, hgm₂, hgd₂] at heq
    have hu_eq : u₁ = u₂ := (Prod.ext_iff.mp heq).1
    have hv_eq : (((((a + 1 : ℕ) : ℤ) : ℝ) + y₁)⁻¹) = (((((a + 1 : ℕ) : ℤ) : ℝ) + y₂)⁻¹) :=
      (Prod.ext_iff.mp heq).2
    have hy_eq : y₁ = y₂ := by
      have hinv := congrArg Inv.inv hv_eq
      rw [inv_inv, inv_inv] at hinv
      push_cast at hinv
      linarith
    simp [hu_eq, hy_eq]
  · rintro ⟨u, v⟩ ⟨hu, hv⟩
    rw [← himg] at hv
    obtain ⟨y, hy, rfl⟩ := hv
    have hx_mem : 1 / ((a : ℝ) + 1 + u) ∈ Ioo (1 / ((a : ℝ) + 2)) (1 / ((a : ℝ) + 1)) := by
      rw [← himg]; exact ⟨u, hu, rfl⟩
    obtain ⟨hgm, hgd⟩ := hbranch u hu
    have hpos : (0 : ℝ) < (a : ℝ) + 1 + u := by linarith [hu.1]
    have hne : (1 : ℝ) / ((a : ℝ) + 1 + u) ≠ 0 := div_ne_zero one_ne_zero hpos.ne'
    refine ⟨(1 / ((a : ℝ) + 1 + u), y), ⟨hx_mem, hy⟩, ?_⟩
    rw [nakadaMap_of_ne_zero hne, hgm, hgd]
    push_cast
    simp [one_div]

/-- Nakada's invariant probability density `ρ̄_G(x, y) = 1 / (log 2 * (1 + xy)^2)`.
Defaults to `0` at poles where `1 + xy = 0`. -/
noncomputable def nakadaDensity (z : ℝ × ℝ) : ℝ :=
  1 / (Real.log 2 * (1 + z.1 * z.2) ^ 2)

/-- Definitional unfolding of `GenContFract.nakadaDensity`. -/
theorem nakadaDensity_def (z : ℝ × ℝ) :
    nakadaDensity z = 1 / (Real.log 2 * (1 + z.1 * z.2) ^ 2) := rfl

/-- Totalized pole guard: at `(1, -1)`, `1 + x * y = 0` so `nakadaDensity (1, -1) = 0`. -/
@[simp, grind =]
theorem nakadaDensity_pole_witness : nakadaDensity (1, -1) = 0 := by
  simp [nakadaDensity]

/-- On the first quadrant `{0 ≤ x, 0 ≤ y}`, `nakadaDensity` is strictly positive. -/
theorem nakadaDensity_pos_of_nonneg {z : ℝ × ℝ} (hx : 0 ≤ z.1) (hy : 0 ≤ z.2) :
    0 < nakadaDensity z := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 0 < 1 + z.1 * z.2 := by nlinarith
  rw [nakadaDensity_def]
  positivity

/-- Uniform positive two-sided bounds `1 / (4 * log 2) ≤ nakadaDensity z ≤ 1 / log 2` on the
unit square `[0, 1] × [0, 1]`. -/
theorem nakadaDensity_bounds {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    1 / (4 * Real.log 2) ≤ nakadaDensity z ∧ nakadaDensity z ≤ 1 / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hxy_lo : 0 ≤ z.1 * z.2 := mul_nonneg hz.1.1 hz.2.1
  have hxy_hi : z.1 * z.2 ≤ 1 := by
    calc z.1 * z.2 ≤ 1 * 1 := mul_le_mul hz.1.2 hz.2.2 hz.2.1 zero_le_one
      _ = 1 := one_mul 1
  have h1 : 1 ≤ 1 + z.1 * z.2 := by linarith
  have h2 : 1 + z.1 * z.2 ≤ 2 := by linarith
  rw [nakadaDensity_def]
  refine ⟨?_, ?_⟩
  · refine one_div_le_one_div_of_le (by positivity) ?_
    calc Real.log 2 * (1 + z.1 * z.2) ^ 2
        ≤ Real.log 2 * 2 ^ 2 := by gcongr
      _ = 4 * Real.log 2 := by ring
  · refine one_div_le_one_div_of_le hlog2 ?_
    calc Real.log 2 = Real.log 2 * 1 ^ 2 := by ring
      _ ≤ Real.log 2 * (1 + z.1 * z.2) ^ 2 := by gcongr

/-- Continuity of `nakadaDensity` on the unit square `[0, 1] × [0, 1]`. -/
theorem continuousOn_nakadaDensity :
    ContinuousOn nakadaDensity (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  rw [funext nakadaDensity_def]
  refine continuousOn_const.div ?_ fun z hz ↦ ?_
  · exact continuousOn_const.mul
      ((continuousOn_const.add (continuous_fst.continuousOn.mul continuous_snd.continuousOn)).pow 2)
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : 0 < 1 + z.1 * z.2 := by nlinarith [hz.1.1, hz.2.1]
    positivity

/-- Global Borel measurability of `nakadaDensity`. -/
theorem measurable_nakadaDensity : Measurable nakadaDensity := by
  rw [funext nakadaDensity_def]
  exact measurable_const.div
    (measurable_const.mul ((measurable_const.add (measurable_fst.mul measurable_snd)).pow_const 2))

private lemma integrableOn_nakadaDensity_Icc_prod_Icc (a b : ℝ) :
    IntegrableOn nakadaDensity (Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) b) volume := by
  have hcont : ContinuousOn nakadaDensity (Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) b) := by
    rw [funext nakadaDensity_def]
    refine continuousOn_const.div ?_ fun z hz ↦ ?_
    · exact continuousOn_const.mul
        ((continuousOn_const.add
          (continuous_fst.continuousOn.mul continuous_snd.continuousOn)).pow 2)
    · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h1 : 0 < 1 + z.1 * z.2 := by nlinarith [hz.1.1, hz.2.1]
      positivity
  exact hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private lemma hasDerivAt_div_one_add_mul {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) :
    HasDerivAt (fun t : ℝ ↦ t / (1 + x * t)) (1 / (1 + x * b) ^ 2) b := by
  have hden : 1 + x * b ≠ 0 := by nlinarith
  have hd := (hasDerivAt_id b).div
    ((hasDerivAt_const b 1).add ((hasDerivAt_id b).const_mul x)) hden
  convert hd using 1
  · ext t; simp
  · simp only [Pi.add_apply, id_eq]; field_simp [hden]; ring

private lemma setIntegral_one_div_one_add_mul_sq {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) :
    ∫ y in Icc (0 : ℝ) b, 1 / (1 + x * y) ^ 2 = b / (1 + x * b) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y : ℝ ↦ y / (1 + x * y)) (f' := fun y : ℝ ↦ 1 / (1 + x * y) ^ 2)
    (fun y hy ↦ by
      rw [uIcc_of_le hb] at hy
      exact hasDerivAt_div_one_add_mul hx hy.1)
    (ContinuousOn.intervalIntegrable_of_Icc hb (by
      refine continuousOn_const.div ?_ fun y hy ↦ ?_
      · exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2
      · exact pow_ne_zero 2 (by nlinarith [hy.1])))
  simpa using hftc

private lemma setIntegral_div_one_add_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ x in Icc (0 : ℝ) a, b / (1 + x * b) = Real.log (1 + a * b) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ ↦ Real.log (1 + x * b)) (f' := fun x : ℝ ↦ b / (1 + x * b))
    (fun x hx ↦ by
      rw [uIcc_of_le ha] at hx
      have hpos : 0 < 1 + x * b := by nlinarith [hx.1]
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t * b) (0 + 1 * b) x :=
        (hasDerivAt_const x 1).add ((hasDerivAt_id x).mul_const b)
      convert hlin.log hpos.ne' using 1
      ring)
    (ContinuousOn.intervalIntegrable_of_Icc ha (by
      refine continuousOn_const.div ?_ fun x hx ↦ ?_
      · exact continuousOn_const.add (continuousOn_id.mul continuousOn_const)
      · nlinarith [hx.1]))
  simpa using hftc

/-- Exact integral of `nakadaDensity` on any rectangle `[0, a] × [0, b]` (`0 ≤ a`, `0 ≤ b`):
`∫ z in [0, a] × [0, b], ρ̄_G(z) = log(1 + ab) / log 2`. -/
theorem setIntegral_nakadaDensity_Icc_prod_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ z in Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) b, nakadaDensity z =
      Real.log (1 + a * b) / Real.log 2 := by
  have hint : IntegrableOn nakadaDensity (Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) b)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact integrableOn_nakadaDensity_Icc_prod_Icc a b
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint]
  have hinner : ∀ x ∈ Icc (0 : ℝ) a,
      (∫ y in Icc (0 : ℝ) b, nakadaDensity (x, y)) = (Real.log 2)⁻¹ * (b / (1 + x * b)) := by
    intro x hx
    have heq : (fun y : ℝ ↦ nakadaDensity (x, y)) =
        fun y : ℝ ↦ (Real.log 2)⁻¹ * (1 / (1 + x * y) ^ 2) := by
      ext y; simp [nakadaDensity_def]; ring
    rw [heq, integral_const_mul, setIntegral_one_div_one_add_mul_sq hx.1 hb]
  rw [setIntegral_congr_fun measurableSet_Icc hinner, integral_const_mul,
    setIntegral_div_one_add_mul ha hb, div_eq_inv_mul]

private lemma volume_singleton_prod_Icc (a b : ℝ) :
    (volume : Measure (ℝ × ℝ)) ({a} ×ˢ Icc (0 : ℝ) b) = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma setIntegral_nakadaDensity_Ico_prod_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ z in Ico (0 : ℝ) a ×ˢ Icc (0 : ℝ) b, nakadaDensity z =
      Real.log (1 + a * b) / Real.log 2 := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp
  · have hunion : (Ico (0 : ℝ) a ×ˢ Icc (0 : ℝ) b) ∪ ({a} ×ˢ Icc (0 : ℝ) b) =
        Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) b := by
      rw [← union_prod, Ico_union_right ha_pos.le]
    have hdisj : Disjoint (Ico (0 : ℝ) a ×ˢ Icc (0 : ℝ) b) ({a} ×ˢ Icc (0 : ℝ) b) := by
      rw [disjoint_left]
      rintro ⟨x, _⟩ ⟨hx, _⟩ ⟨hx', _⟩
      exact hx.2.ne (mem_singleton_iff.mp hx')
    have hint1 : IntegrableOn nakadaDensity (Ico (0 : ℝ) a ×ˢ Icc (0 : ℝ) b) volume :=
      (integrableOn_nakadaDensity_Icc_prod_Icc a b).mono_set
        (prod_mono Ico_subset_Icc_self Subset.rfl)
    have hint2 : IntegrableOn nakadaDensity ({a} ×ˢ Icc (0 : ℝ) b) volume :=
      (integrableOn_nakadaDensity_Icc_prod_Icc a b).mono_set
        (prod_mono (singleton_subset_iff.mpr (right_mem_Icc.mpr ha_pos.le)) Subset.rfl)
    have hadd := setIntegral_union hdisj ((measurableSet_singleton a).prod measurableSet_Icc)
      hint1 hint2
    have hzero : ∫ z in {a} ×ˢ Icc (0 : ℝ) b, nakadaDensity z = 0 := by
      rw [Measure.restrict_eq_zero.mpr (volume_singleton_prod_Icc a b), integral_zero_measure]
    rw [hunion, setIntegral_nakadaDensity_Icc_prod_Icc ha_pos.le hb, hzero, add_zero] at hadd
    exact hadd.symm

/-- `nakadaDensity` integrates to `1` over `nakadaDomain`. -/
theorem setIntegral_nakadaDensity_nakadaDomain :
    ∫ z in nakadaDomain, nakadaDensity z = 1 := by
  rw [nakadaDomain_def, setIntegral_nakadaDensity_Ico_prod_Icc zero_le_one zero_le_one]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  norm_num [hlog2]

/-- Nakada's invariant Borel probability measure `ν̄_G` on `ℝ × ℝ`, supported on `nakadaDomain`
with Lebesgue density `nakadaDensity`. -/
noncomputable def nakadaMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict nakadaDomain).withDensity fun z ↦ ENNReal.ofReal (nakadaDensity z)

/-- Definitional unfolding of `GenContFract.nakadaMeasure`. -/
theorem nakadaMeasure_def :
    nakadaMeasure =
      (volume.restrict nakadaDomain).withDensity fun z ↦ ENNReal.ofReal (nakadaDensity z) := rfl

/-- Evaluation of `nakadaMeasure` on measurable sets via the Lebesgue integral of
`nakadaDensity` over `B ∩ nakadaDomain`. -/
theorem nakadaMeasure_apply {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    nakadaMeasure B = ENNReal.ofReal (∫ z in B ∩ nakadaDomain, nakadaDensity z) := by
  rw [nakadaMeasure_def, withDensity_apply _ hB, Measure.restrict_restrict hB]
  have hint : Integrable nakadaDensity (volume.restrict (B ∩ nakadaDomain)) :=
    (integrableOn_nakadaDensity_Icc_prod_Icc 1 1).mono_set
      (inter_subset_right.trans nakadaDomain_subset_Icc_prod_Icc)
  have hnn : 0 ≤ᵐ[volume.restrict (B ∩ nakadaDomain)] nakadaDensity :=
    ae_restrict_of_forall_mem (hB.inter measurableSet_nakadaDomain) fun _ hz ↦
      (nakadaDensity_pos_of_nonneg hz.2.1.1 hz.2.2.1).le
  exact (ofReal_integral_eq_lintegral_ofReal hint hnn).symm

/-- Real-valued evaluation `nakadaMeasure.real B = ∫ z in B ∩ nakadaDomain, nakadaDensity z` on
measurable sets. -/
theorem nakadaMeasure_real_apply {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    nakadaMeasure.real B = ∫ z in B ∩ nakadaDomain, nakadaDensity z := by
  rw [measureReal_def, nakadaMeasure_apply hB]
  refine ENNReal.toReal_ofReal (setIntegral_nonneg (hB.inter measurableSet_nakadaDomain) ?_)
  intro z hz
  exact (nakadaDensity_pos_of_nonneg hz.2.1.1 hz.2.2.1).le

/-- Lower `ENNReal` comparison `ENNReal.ofReal (1 / (4 * log 2)) * volume (B ∩ Ω) ≤ nakadaMeasure B`
valid for every set `B : Set (ℝ × ℝ)`. -/
theorem le_nakadaMeasure (B : Set (ℝ × ℝ)) :
    ENNReal.ofReal (1 / (4 * Real.log 2)) * volume (B ∩ nakadaDomain) ≤ nakadaMeasure B := by
  have hle : (volume.restrict nakadaDomain).withDensity
      (fun _ ↦ ENNReal.ofReal (1 / (4 * Real.log 2))) ≤ nakadaMeasure := by
    rw [nakadaMeasure_def]
    refine withDensity_mono ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_nakadaDomain]
    exact Eventually.of_forall fun z hz ↦ ENNReal.ofReal_le_ofReal
      (nakadaDensity_bounds (nakadaDomain_subset_Icc_prod_Icc hz)).1
  simpa [withDensity_const, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_nakadaDomain] using hle B

/-- Upper `ENNReal` comparison `nakadaMeasure B ≤ ENNReal.ofReal (1 / log 2) * volume (B ∩ Ω)`
valid for every set `B : Set (ℝ × ℝ)`. -/
theorem nakadaMeasure_le (B : Set (ℝ × ℝ)) :
    nakadaMeasure B ≤ ENNReal.ofReal (1 / Real.log 2) * volume (B ∩ nakadaDomain) := by
  have hle : nakadaMeasure ≤ (volume.restrict nakadaDomain).withDensity
      (fun _ ↦ ENNReal.ofReal (1 / Real.log 2)) := by
    rw [nakadaMeasure_def]
    refine withDensity_mono ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_nakadaDomain]
    exact Eventually.of_forall fun z hz ↦ ENNReal.ofReal_le_ofReal
      (nakadaDensity_bounds (nakadaDomain_subset_Icc_prod_Icc hz)).2
  simpa [withDensity_const, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_nakadaDomain] using hle B

/-- `nakadaMeasure` assigns measure `0` to `nakadaDomainᶜ`. -/
@[simp, grind =]
theorem nakadaMeasure_compl_nakadaDomain : nakadaMeasure nakadaDomainᶜ = 0 := by
  simpa using nakadaMeasure_le nakadaDomainᶜ

/-- `nakadaMeasure nakadaDomain = 1`. -/
@[simp, grind =]
theorem nakadaMeasure_nakadaDomain : nakadaMeasure nakadaDomain = 1 := by
  rw [nakadaMeasure_apply measurableSet_nakadaDomain, inter_self,
    setIntegral_nakadaDensity_nakadaDomain, ENNReal.ofReal_one]

/-- `nakadaMeasure` is a Borel probability measure on `ℝ × ℝ`. -/
instance instIsProbabilityMeasureNakadaMeasure : IsProbabilityMeasure nakadaMeasure where
  measure_univ := by
    have hadd := measure_inter_add_sdiff univ measurableSet_nakadaDomain (μ := nakadaMeasure)
    rw [univ_inter, ← Set.compl_eq_univ_sdiff, nakadaMeasure_nakadaDomain,
      nakadaMeasure_compl_nakadaDomain, add_zero] at hadd
    exact hadd.symm

/-- Null sets of `nakadaMeasure` coincide with sets whose intersection with `nakadaDomain` is
Lebesgue-null. -/
theorem nakadaMeasure_eq_zero_iff {B : Set (ℝ × ℝ)} :
    nakadaMeasure B = 0 ↔ volume (B ∩ nakadaDomain) = 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (4 * Real.log 2)) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ nonpos_iff_eq_zero.mp ?_⟩
  · have hle := (le_nakadaMeasure B).trans_eq h0
    rw [nonpos_iff_eq_zero, mul_eq_zero] at hle
    exact hle.resolve_left hc_pos.ne'
  · exact (nakadaMeasure_le B).trans_eq (by simp [h0])

/-- The almost-everywhere filters of `nakadaMeasure` and `volume.restrict nakadaDomain` coincide. -/
theorem ae_nakadaMeasure_eq : ae nakadaMeasure = ae (volume.restrict nakadaDomain) := by
  ext s
  rw [mem_ae_iff, mem_ae_iff, nakadaMeasure_eq_zero_iff,
    Measure.restrict_apply' measurableSet_nakadaDomain]

/-- `nakadaMeasure.real` of `[0, a] × [0, b] ⊆ [0, 1]^2` is `Real.log (1 + a * b) / Real.log 2`. -/
theorem nakadaMeasure_real_Icc_prod_Icc {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    nakadaMeasure.real (Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) b) =
      Real.log (1 + a * b) / Real.log 2 := by
  rw [nakadaMeasure_real_apply (measurableSet_Icc.prod measurableSet_Icc)]
  by_cases h : a = 1
  · subst h
    have heq : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) b ∩ nakadaDomain =
        Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) b := by
      ext ⟨x, y⟩
      simp only [mem_inter_iff, mem_prod, mem_Icc, mem_nakadaDomain_iff, mem_Ico]
      exact ⟨fun ⟨⟨_, hy⟩, hx, _⟩ ↦ ⟨hx, hy⟩,
        fun ⟨hx, hy⟩ ↦ ⟨⟨⟨hx.1, hx.2.le⟩, hy⟩, hx, ⟨hy.1, hy.2.trans hb1⟩⟩⟩
    rw [heq, setIntegral_nakadaDensity_Ico_prod_Icc zero_le_one hb0]
  · have hlt : a < 1 := lt_of_le_of_ne ha1 h
    have heq : Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) b ∩ nakadaDomain =
        Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) b := by
      refine inter_eq_left.mpr (prod_mono ?_ (Icc_subset_Icc_right hb1))
      exact fun x hx ↦ ⟨hx.1, hx.2.trans_lt hlt⟩
    rw [heq, setIntegral_nakadaDensity_Icc_prod_Icc ha0 hb0]

/-- `nakadaMeasure.real` of `[0, a) × [0, b] ⊆ [0, 1)^2` is `Real.log (1 + a * b) / Real.log 2`. -/
theorem nakadaMeasure_real_Ico_prod_Icc {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    nakadaMeasure.real (Ico (0 : ℝ) a ×ˢ Icc (0 : ℝ) b) =
      Real.log (1 + a * b) / Real.log 2 := by
  rw [nakadaMeasure_real_apply (measurableSet_Ico.prod measurableSet_Icc), nakadaDomain_def,
    inter_eq_left.mpr (prod_mono (Ico_subset_Ico_right ha1) (Icc_subset_Icc_right hb1)),
    setIntegral_nakadaDensity_Ico_prod_Icc ha0 hb0]

/-- The first coordinate projection `Prod.fst` is a measure-preserving factor from
`(ℝ × ℝ, nakadaMeasure)` onto `(ℝ, gaussMeasure)`. -/
theorem measurePreserving_fst_nakadaMeasure :
    MeasurePreserving Prod.fst nakadaMeasure gaussMeasure := by
  refine ⟨measurable_fst, ?_⟩
  symm
  refine Measure.ext_of_Iic _ _ fun a ↦ ?_
  rw [Measure.map_apply measurable_fst measurableSet_Iic]
  rcases lt_or_ge a 0 with ha_neg | ha0
  · have hpre : Prod.fst ⁻¹' Iic a ∩ nakadaDomain = ∅ := by
      ext ⟨x, y⟩
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_nakadaDomain_iff, mem_empty_iff_false,
        iff_false, not_and]
      intro hxa hx01
      linarith [hx01.1]
    rw [gaussMeasure_def, genGaussMeasure_Iic_of_neg 1 ha_neg,
      nakadaMeasure_apply (measurableSet_Iic.preimage measurable_fst),
      hpre, setIntegral_empty, ENNReal.ofReal_zero]
  rcases le_or_gt 1 a with ha1 | ha_lt1
  · have hsub : nakadaDomain ⊆ Prod.fst ⁻¹' Iic a := fun ⟨x, y⟩ hz ↦ by
      simp only [mem_preimage, mem_Iic]
      exact (mem_nakadaDomain_iff.mp hz).1.2.le.trans ha1
    rw [gaussMeasure_def, genGaussMeasure_Iic_of_one_le zero_lt_one ha1,
      nakadaMeasure_apply (measurableSet_Iic.preimage measurable_fst), inter_eq_right.mpr hsub,
      setIntegral_nakadaDensity_nakadaDomain, ENNReal.ofReal_one]
  · have haIcc : a ∈ Icc (0 : ℝ) 1 := ⟨ha0, ha_lt1.le⟩
    have hpre : Prod.fst ⁻¹' Iic a ∩ nakadaDomain = Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) 1 := by
      ext ⟨x, y⟩
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_nakadaDomain_iff, mem_prod, mem_Icc]
      exact ⟨fun ⟨hxa, ⟨hx0, _⟩, hy⟩ ↦ ⟨⟨hx0, hxa⟩, hy⟩,
        fun ⟨⟨hx0, hxa⟩, hy⟩ ↦ ⟨hxa, ⟨hx0, hxa.trans_lt ha_lt1⟩, hy⟩⟩
    rw [gaussMeasure_def, genGaussMeasure_Iic zero_lt_one haIcc,
      nakadaMeasure_apply (measurableSet_Iic.preimage measurable_fst), hpre,
      setIntegral_nakadaDensity_Icc_prod_Icc ha0 zero_le_one]
    simp [genGaussCDF_def, one_add_one_eq_two]

/-- The second coordinate projection `Prod.snd` is a measure-preserving factor from
`(ℝ × ℝ, nakadaMeasure)` onto `(ℝ, gaussMeasure)`. -/
theorem measurePreserving_snd_nakadaMeasure :
    MeasurePreserving Prod.snd nakadaMeasure gaussMeasure := by
  refine ⟨measurable_snd, ?_⟩
  symm
  refine Measure.ext_of_Iic _ _ fun b ↦ ?_
  rw [Measure.map_apply measurable_snd measurableSet_Iic]
  rcases lt_or_ge b 0 with hb_neg | hb0
  · have hpre : Prod.snd ⁻¹' Iic b ∩ nakadaDomain = ∅ := by
      ext ⟨x, y⟩
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_nakadaDomain_iff, mem_empty_iff_false,
        iff_false, not_and]
      intro hyb _ hy0 _
      linarith
    rw [gaussMeasure_def, genGaussMeasure_Iic_of_neg 1 hb_neg,
      nakadaMeasure_apply (measurableSet_Iic.preimage measurable_snd),
      hpre, setIntegral_empty, ENNReal.ofReal_zero]
  rcases le_or_gt 1 b with hb1 | hb_lt1
  · have hsub : nakadaDomain ⊆ Prod.snd ⁻¹' Iic b := fun ⟨x, y⟩ hz ↦ by
      simp only [mem_preimage, mem_Iic]
      exact (mem_nakadaDomain_iff.mp hz).2.2.trans hb1
    rw [gaussMeasure_def, genGaussMeasure_Iic_of_one_le zero_lt_one hb1,
      nakadaMeasure_apply (measurableSet_Iic.preimage measurable_snd), inter_eq_right.mpr hsub,
      setIntegral_nakadaDensity_nakadaDomain, ENNReal.ofReal_one]
  · have hbIcc : b ∈ Icc (0 : ℝ) 1 := ⟨hb0, hb_lt1.le⟩
    have hpre : Prod.snd ⁻¹' Iic b ∩ nakadaDomain = Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) b := by
      ext ⟨x, y⟩
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_nakadaDomain_iff, mem_prod, mem_Ico,
        mem_Icc]
      exact ⟨fun ⟨hyb, hx, hy0, _⟩ ↦ ⟨hx, hy0, hyb⟩,
        fun ⟨hx, hy0, hyb⟩ ↦ ⟨hyb, hx, hy0, hyb.trans hb_lt1.le⟩⟩
    rw [gaussMeasure_def, genGaussMeasure_Iic zero_lt_one hbIcc,
      nakadaMeasure_apply (measurableSet_Iic.preimage measurable_snd), hpre,
      setIntegral_nakadaDensity_Ico_prod_Icc zero_le_one hb0]
    simp [genGaussCDF_def, one_add_one_eq_two]

private lemma nakadaOpenInt_pairwiseDisjoint :
    Pairwise (Disjoint on fun n : ℕ ↦ Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) := by
  intro m n hmn
  wlog hlt : m < n
  · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
  dsimp only [Function.onFun]
  rw [disjoint_left]
  intro x hxm hxn
  have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : m + 2 ≤ n + 1)
  have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 2) := one_div_le_one_div_of_le hm2 hle
  linarith [hxm.1, hxn.2]

private lemma nakadaMeasure_diff_iUnion_open_eq_zero :
    let I : ℕ → Set ℝ := fun n ↦ Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))
    nakadaMeasure (nakadaDomain \ ⋃ n : ℕ, I n ×ˢ Ioo (0 : ℝ) 1) = 0 ∧
      nakadaMeasure (nakadaDomain \ ⋃ n : ℕ, Ioo (0 : ℝ) 1 ×ˢ I n) = 0 := by
  intro I
  let Q : Set ℝ := insert (0 : ℝ) (insert (1 : ℝ) (Set.range fun k : ℕ ↦ 1 / ((k : ℝ) + 1)))
  have hQ_count : Q.Countable := (Set.countable_range _).insert 1 |>.insert 0
  have hQ_vol : volume Q = 0 := hQ_count.measure_zero volume
  have hI_cover : ∀ x ∈ Ico (0 : ℝ) 1, x ∉ (⋃ n : ℕ, I n) → x ∈ Q := by
    intro x hx hxU
    by_cases hx0 : x = 0
    · simp [Q, hx0]
    have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hinv_gt : 1 < 1 / x := (one_lt_div hx_pos).mpr hx.2
    let k : ℕ := Nat.floor (1 / x)
    have hk1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast hinv_gt.le)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hk_le : (k : ℝ) ≤ 1 / x := Nat.floor_le (by positivity)
    have h_lt_k1 : 1 / x < (k : ℝ) + 1 := Nat.lt_floor_add_one (1 / x)
    have hlo : 1 / ((n : ℝ) + 2) < x := by
      have hk1' : (k : ℝ) + 1 = (n : ℝ) + 2 := by rw [hn]; push_cast; ring
      rw [← hk1', div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1), mul_comm,
        ← div_lt_iff₀ hx_pos]
      exact h_lt_k1
    have hhi : x ≤ 1 / ((n : ℝ) + 1) := by
      have hk' : (k : ℝ) = (n : ℝ) + 1 := by rw [hn]; push_cast; ring
      rw [← hk', le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ)), mul_comm,
        ← le_div_iff₀ hx_pos]
      exact hk_le
    rcases hhi.eq_or_lt with rfl | hlt
    · right; right; exact ⟨n, by push_cast; ring⟩
    · exfalso; exact hxU (mem_iUnion.mpr ⟨n, hlo, hlt⟩)
  have hsub1 : nakadaDomain \ (⋃ n : ℕ, I n ×ˢ Ioo (0 : ℝ) 1) ⊆
      (Q ×ˢ Icc (0 : ℝ) 1) ∪ (Ico (0 : ℝ) 1 ×ˢ {0, 1}) := by
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hnot⟩
    by_cases hy_in : y ∈ Ioo (0 : ℝ) 1
    · left
      refine ⟨hI_cover x hx fun hxU ↦ ?_, hy⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp hxU
      exact hnot (mem_iUnion.mpr ⟨n, hn, hy_in⟩)
    · right
      refine ⟨hx, ?_⟩
      rcases hy.1.eq_or_lt with rfl | hy0
      · simp
      rcases hy.2.eq_or_lt with rfl | hy1
      · simp
      exact absurd ⟨hy0, hy1⟩ hy_in
  have hsub2 : nakadaDomain \ (⋃ n : ℕ, Ioo (0 : ℝ) 1 ×ˢ I n) ⊆
      ({0} ×ˢ Icc (0 : ℝ) 1) ∪ (Ico (0 : ℝ) 1 ×ˢ Q) := by
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hnot⟩
    by_cases hx0 : x = 0
    · left; exact ⟨hx0, hy⟩
    have hx_in : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩
    right
    refine ⟨hx, ?_⟩
    rcases hy.2.eq_or_lt with rfl | hy1
    · simp [Q]
    refine hI_cover y ⟨hy.1, hy1⟩ fun hyU ↦ ?_
    obtain ⟨n, hn⟩ := mem_iUnion.mp hyU
    exact hnot (mem_iUnion.mpr ⟨n, hx_in, hn⟩)
  have hvol01 : (volume : Measure ℝ) {0, 1} = 0 := by
    have h01 : ({0, 1} : Set ℝ).Countable := (Set.countable_singleton 1).insert 0
    exact h01.measure_zero volume
  have hnull1 : volume ((Q ×ˢ Icc (0 : ℝ) 1) ∪ (Ico (0 : ℝ) 1 ×ˢ {0, 1})) = 0 := by
    refine measure_union_null ?_ ?_
    · rw [Measure.volume_eq_prod, Measure.prod_prod, hQ_vol, zero_mul]
    · rw [Measure.volume_eq_prod, Measure.prod_prod, hvol01, mul_zero]
  have hnull2 : volume (({0} ×ˢ Icc (0 : ℝ) 1) ∪ (Ico (0 : ℝ) 1 ×ˢ Q)) = 0 := by
    refine measure_union_null ?_ ?_
    · exact volume_singleton_prod_Icc 0 1
    · rw [Measure.volume_eq_prod, Measure.prod_prod, hQ_vol, mul_zero]
  refine ⟨nakadaMeasure_eq_zero_iff.mpr (measure_mono_null (inter_subset_left.trans hsub1) hnull1),
    nakadaMeasure_eq_zero_iff.mpr (measure_mono_null (inter_subset_left.trans hsub2) hnull2)⟩

private lemma nakadaMeasure_preimage_open_rect_eq {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) (n : ℕ) :
    let I : Set ℝ := Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))
    nakadaMeasure (nakadaMap ⁻¹' B ∩ (I ×ˢ Ioo (0 : ℝ) 1)) =
      nakadaMeasure (B ∩ (Ioo (0 : ℝ) 1 ×ˢ I)) := by
  intro I
  let V : Set (ℝ × ℝ) := I ×ˢ Ioo (0 : ℝ) 1
  let H : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ I
  let ψ : ℝ → ℝ := fun t ↦ 1 / ((n : ℝ) + 1 + t)
  have hV_sub : V ⊆ nakadaDomain :=
    prod_mono (Ioo_subset_Ico_self.trans (by
      refine Ico_subset_Ico ?_ ?_
      · positivity
      · exact div_le_one_of_le₀ (by linarith) (by positivity))) Ioo_subset_Icc_self
  have hH_sub : H ⊆ nakadaDomain :=
    prod_mono Ioo_subset_Ico_self (Ioo_subset_Icc_self.trans (by
      refine Icc_subset_Icc ?_ ?_
      · positivity
      · exact div_le_one_of_le₀ (by linarith) (by positivity)))
  have hV_meas : MeasurableSet V := measurableSet_Ioo.prod measurableSet_Ioo
  have hH_meas : MeasurableSet H := measurableSet_Ioo.prod measurableSet_Ioo
  rw [nakadaMeasure_apply ((measurable_nakadaMap hB).inter hV_meas),
    nakadaMeasure_apply (hB.inter hH_meas),
    inter_assoc, inter_eq_left.mpr hV_sub, inter_assoc, inter_eq_left.mpr hH_sub]
  congr 1
  let f : ℝ × ℝ → ℝ := fun z ↦ B.indicator (fun _ ↦ (1 : ℝ)) (nakadaMap z) * nakadaDensity z
  let g : ℝ × ℝ → ℝ := fun w ↦ B.indicator (fun _ ↦ (1 : ℝ)) w * nakadaDensity w
  have hf_eq : ∫ z in V ∩ nakadaMap ⁻¹' B, nakadaDensity z = ∫ z in V, f z := by
    rw [← setIntegral_indicator (measurable_nakadaMap hB)]
    refine setIntegral_congr_fun hV_meas fun z _ ↦ ?_
    by_cases hzB : nakadaMap z ∈ B
    · simp [f, hzB]
    · simp [f, hzB]
  have hg_eq : ∫ w in H ∩ B, nakadaDensity w = ∫ w in H, g w := by
    rw [← setIntegral_indicator hB]
    refine setIntegral_congr_fun hH_meas fun w _ ↦ ?_
    by_cases hwB : w ∈ B
    · simp [g, hwB]
    · simp [g, hwB]
  rw [inter_comm (nakadaMap ⁻¹' B) V, inter_comm B H, hf_eq, hg_eq]
  have himg : ψ '' Ioo (0 : ℝ) 1 = I := by
    have hgb := image_genGaussBranch_Ioo (α := (1 : ℝ)) (b := (n : ℝ) + 1)
      zero_lt_one (by positivity)
    convert hgb using 1
    · ext x; simp [ψ, genGaussBranch_def, add_assoc]
    · rw [add_assoc, one_add_one_eq_two]
  have hψ_inj : InjOn ψ (Ioo (0 : ℝ) 1) := by
    refine ((strictAntiOn_genGaussBranch (α := (1 : ℝ)) (b := (n : ℝ) + 1)
      zero_lt_one (by positivity)).injOn.mono Ioo_subset_Icc_self).congr fun t _ ↦ ?_
    rw [genGaussBranch_def]
  have hψ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt ψ (-(((n : ℝ) + 1 + t)⁻¹ ^ 2)) (Ioo (0 : ℝ) 1) t := fun t ht ↦ by
    have hpos : 0 < (n : ℝ) + 1 + t := by linarith [ht.1]
    have hadd : HasDerivAt (fun s : ℝ ↦ (n : ℝ) + 1 + s) (0 + 1) t :=
      (hasDerivAt_const t ((n : ℝ) + 1)).add (hasDerivAt_id t)
    convert (hadd.inv hpos.ne').hasDerivWithinAt using 1
    · ext s; simp [ψ, one_div]
    · field_simp [hpos.ne']; ring
  have hsq_fin : volume (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) < ⊤ :=
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hfinV : IsFiniteMeasure (volume.restrict V) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono (hV_sub.trans nakadaDomain_subset_Icc_prod_Icc)).trans_lt hsq_fin⟩
  have hfinH : IsFiniteMeasure (volume.restrict H) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono (hH_sub.trans nakadaDomain_subset_Icc_prod_Icc)).trans_lt hsq_fin⟩
  have hf_int : IntegrableOn f V (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    refine Integrable.of_mem_Icc (0 : ℝ) (1 / Real.log 2) ?_ ?_
    · exact (((measurable_const.indicator hB).comp measurable_nakadaMap).mul
        measurable_nakadaDensity).aemeasurable
    · rw [ae_restrict_iff' hV_meas]
      refine Eventually.of_forall fun z hz ↦ ?_
      have hbd := nakadaDensity_bounds (nakadaDomain_subset_Icc_prod_Icc (hV_sub hz))
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      by_cases hzB : nakadaMap z ∈ B
      · refine ⟨?_, ?_⟩
        · simp [f, hzB, (nakadaDensity_pos_of_nonneg (hV_sub hz).1.1 (hV_sub hz).2.1).le]
        · simpa [f, hzB] using hbd.2
      · simp only [f, hzB, not_false_eq_true, indicator_of_notMem, zero_mul, mem_Icc]
        exact ⟨le_rfl, by positivity⟩
  have hg_int : IntegrableOn g H (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    refine Integrable.of_mem_Icc (0 : ℝ) (1 / Real.log 2) ?_ ?_
    · exact ((measurable_const.indicator hB).mul measurable_nakadaDensity).aemeasurable
    · rw [ae_restrict_iff' hH_meas]
      refine Eventually.of_forall fun w hw ↦ ?_
      have hbd := nakadaDensity_bounds (nakadaDomain_subset_Icc_prod_Icc (hH_sub hw))
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      by_cases hwB : w ∈ B
      · refine ⟨?_, ?_⟩
        · simp [g, hwB, (nakadaDensity_pos_of_nonneg (hH_sub hw).1.1 (hH_sub hw).2.1).le]
        · simpa [g, hwB] using hbd.2
      · simp only [g, hwB, not_false_eq_true, indicator_of_notMem, zero_mul, mem_Icc]
        exact ⟨le_rfl, by positivity⟩
  rw [Measure.volume_eq_prod, setIntegral_prod f hf_int, setIntegral_prod g hg_int, ← himg]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hψ_deriv hψ_inj]
  have hrhs : (∫ u in Ioo (0 : ℝ) 1, ∫ v in ψ '' Ioo (0 : ℝ) 1, g (u, v)) =
      ∫ u in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1,
        (((n : ℝ) + 1 + y)⁻¹ ^ 2) * g (u, ψ y) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hψ_deriv hψ_inj]
    refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
    rw [smul_eq_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
  rw [hrhs]
  have hlhs_simp : (∫ u in Ioo (0 : ℝ) 1,
      |-(((n : ℝ) + 1 + u)⁻¹ ^ 2)| • ∫ y in Ioo (0 : ℝ) 1, f (ψ u, y)) =
      ∫ u in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1,
        (((n : ℝ) + 1 + u)⁻¹ ^ 2) * f (ψ u, y) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [smul_eq_mul, abs_neg, abs_of_nonneg (sq_nonneg _), ← integral_const_mul]
  rw [hlhs_simp]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
  have hgm : gaussMap (ψ u) = u := by
    have h := gaussMap_gaussBranch ((n + 1 : ℕ) : ℤ) hu.1.le hu.2
    rw [gaussBranch_eq_inv] at h
    push_cast at h
    simpa [ψ, one_div] using h
  have hgd : gaussDigit (ψ u) = ((n + 1 : ℕ) : ℤ) := by
    have h := gaussDigit_gaussBranch ((n + 1 : ℕ) : ℤ) hu.1.le hu.2
    rw [gaussBranch_eq_inv] at h
    push_cast at h
    simpa [ψ, one_div] using h
  have hne : ψ u ≠ 0 := div_ne_zero one_ne_zero (by linarith [hu.1])
  have hmap : nakadaMap (ψ u, y) = (u, ψ y) := by
    rw [nakadaMap_of_ne_zero hne, hgm, hgd]
    ext
    · rfl
    · push_cast; simp [ψ, one_div]
  have hden : (((n : ℝ) + 1 + u)⁻¹ ^ 2) * nakadaDensity (ψ u, y) =
      (((n : ℝ) + 1 + y)⁻¹ ^ 2) * nakadaDensity (u, ψ y) := by
    have hu0 : 0 < u := hu.1
    have hy0 : 0 < y := hy.1
    have hpos1 : (n : ℝ) + 1 + u ≠ 0 := by linarith
    have hpos2 : (n : ℝ) + 1 + y ≠ 0 := by linarith
    have hpos3 : 1 + ((n : ℝ) + 1 + u)⁻¹ * y ≠ 0 := by positivity
    have hpos4 : 1 + u * ((n : ℝ) + 1 + y)⁻¹ ≠ 0 := by positivity
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp only [nakadaDensity_def, ψ, one_div]
    field_simp [hpos1, hpos2, hpos3, hpos4, hlog2]
    ring
  simp only [f, g, hmap]
  calc (((n : ℝ) + 1 + u)⁻¹ ^ 2) *
        (B.indicator (fun _ ↦ (1 : ℝ)) (u, ψ y) * nakadaDensity (ψ u, y))
      = B.indicator (fun _ ↦ (1 : ℝ)) (u, ψ y) *
          ((((n : ℝ) + 1 + u)⁻¹ ^ 2) * nakadaDensity (ψ u, y)) := by ring
    _ = B.indicator (fun _ ↦ (1 : ℝ)) (u, ψ y) *
          ((((n : ℝ) + 1 + y)⁻¹ ^ 2) * nakadaDensity (u, ψ y)) := by rw [hden]
    _ = (((n : ℝ) + 1 + y)⁻¹ ^ 2) *
          (B.indicator (fun _ ↦ (1 : ℝ)) (u, ψ y) * nakadaDensity (u, ψ y)) := by ring

/-- `nakadaMap` preserves `nakadaMeasure`. -/
theorem measurePreserving_nakadaMap :
    MeasurePreserving nakadaMap nakadaMeasure nakadaMeasure := by
  refine ⟨measurable_nakadaMap, ?_⟩
  ext B hB
  rw [Measure.map_apply measurable_nakadaMap hB]
  let I : ℕ → Set ℝ := fun n ↦ Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))
  let V : ℕ → Set (ℝ × ℝ) := fun n ↦ I n ×ˢ Ioo (0 : ℝ) 1
  let H : ℕ → Set (ℝ × ℝ) := fun n ↦ Ioo (0 : ℝ) 1 ×ˢ I n
  obtain ⟨hnullV, hnullH⟩ := nakadaMeasure_diff_iUnion_open_eq_zero
  have hsplit : ∀ (S : Set (ℝ × ℝ)), MeasurableSet S →
      ∀ (U : ℕ → Set (ℝ × ℝ)), (∀ n, MeasurableSet (U n)) → Pairwise (Disjoint on U) →
      nakadaMeasure (nakadaDomain \ ⋃ n : ℕ, U n) = 0 →
      nakadaMeasure S = ∑' n : ℕ, nakadaMeasure (S ∩ U n) := fun S hS U hUm hUd hU0 ↦ by
    have hcompl : nakadaMeasure (⋃ n : ℕ, U n)ᶜ = 0 := by
      have hsub : (⋃ n : ℕ, U n)ᶜ ⊆ nakadaDomainᶜ ∪ (nakadaDomain \ ⋃ n : ℕ, U n) := by
        intro z hz; by_cases hzD : z ∈ nakadaDomain <;> [right; left] <;> simp_all
      exact measure_mono_null hsub (measure_union_null nakadaMeasure_compl_nakadaDomain hU0)
    have hdiff : nakadaMeasure (S \ ⋃ n : ℕ, U n) = 0 :=
      measure_mono_null (fun _ hz ↦ hz.2) hcompl
    have hinter : nakadaMeasure S = nakadaMeasure (S ∩ ⋃ n : ℕ, U n) := by
      have h1 := measure_inter_add_sdiff S (MeasurableSet.iUnion hUm) (μ := nakadaMeasure)
      rw [hdiff, add_zero] at h1
      exact h1.symm
    rw [hinter, inter_iUnion]
    exact measure_iUnion (hUd.mono fun m n hd ↦ hd.mono inter_subset_right inter_subset_right)
      fun n ↦ hS.inter (hUm n)
  have hV_meas : ∀ n, MeasurableSet (V n) := fun _ ↦ measurableSet_Ioo.prod measurableSet_Ioo
  have hH_meas : ∀ n, MeasurableSet (H n) := fun _ ↦ measurableSet_Ioo.prod measurableSet_Ioo
  have hV_disj : Pairwise (Disjoint on V) := fun m n hmn ↦ by
    dsimp only [Function.onFun]
    rw [disjoint_left]
    rintro ⟨x, y⟩ ⟨hx1, _⟩ ⟨hx2, _⟩
    exact (nakadaOpenInt_pairwiseDisjoint hmn).notMem_of_mem_left hx1 hx2
  have hH_disj : Pairwise (Disjoint on H) := fun m n hmn ↦ by
    dsimp only [Function.onFun]
    rw [disjoint_left]
    rintro ⟨x, y⟩ ⟨_, hy1⟩ ⟨_, hy2⟩
    exact (nakadaOpenInt_pairwiseDisjoint hmn).notMem_of_mem_left hy1 hy2
  rw [hsplit (nakadaMap ⁻¹' B) (measurable_nakadaMap hB) V hV_meas hV_disj hnullV,
    hsplit B hB H hH_meas hH_disj hnullH]
  exact tsum_congr (nakadaMeasure_preimage_open_rect_eq hB)

/-- Preimage invariance `nakadaMeasure (nakadaMap ⁻¹' B) = nakadaMeasure B` for measurable
sets. -/
theorem nakadaMeasure_preimage_nakadaMap {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    nakadaMeasure (nakadaMap ⁻¹' B) = nakadaMeasure B :=
  measurePreserving_nakadaMap.measure_preimage hB.nullMeasurableSet

end NakadaBasic

/-! ### 2. Concrete Evaluation and Measure Witnesses -/

section Witnesses

/-- Concrete evaluation witness: `(2 / 5, 1 / 3) ∈ nakadaDomain` has `gaussDigit (2 / 5) = 2`,
`gaussMap (2 / 5) = 1 / 2`, and `nakadaMap (2 / 5, 1 / 3) = (1 / 2, 3 / 7)`, while the fixed
boundary point `(0, 1 / 2)` is mapped to `(0, 1 / 2)`. -/
theorem nakadaMap_eval_witness :
    ((2 / 5 : ℝ), (1 / 3 : ℝ)) ∈ nakadaDomain ∧
      nakadaMap (2 / 5, 1 / 3) = (1 / 2, 3 / 7) ∧
      nakadaMap (0, 1 / 2) = (0, 1 / 2) := by
  have hmem : ((2 / 5 : ℝ), (1 / 3 : ℝ)) ∈ nakadaDomain := by
    rw [mem_nakadaDomain_iff]; norm_num
  have hdig : gaussDigit (2 / 5 : ℝ) = 2 := by
    rw [gaussDigit_eq_floor_inv, Int.floor_eq_iff]; norm_num
  have hgm : gaussMap (2 / 5 : ℝ) = 1 / 2 := by
    rw [gaussMap_eq_fract_inv, Int.fract_eq_iff]
    exact ⟨by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
  refine ⟨hmem, ?_, nakadaMap_zero_left _⟩
  rw [nakadaMap_of_ne_zero (by norm_num), hgm, hdig]
  ext <;> norm_num

/-- Quantitative measure witness: `[0, 1 / 2] × [0, 1 / 2]` has strictly positive `nakadaMeasure`
equal to `Real.log (5 / 4) / Real.log 2 < 1`, whereas the boundary segment
`[0, 1 / 2] × {0}` has `nakadaMeasure` zero. -/
theorem nakadaMeasure_Icc_witness :
    nakadaMeasure.real (Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2)) =
        Real.log (5 / 4) / Real.log 2 ∧
      0 < nakadaMeasure.real (Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2)) ∧
      nakadaMeasure.real (Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2)) < 1 ∧
      nakadaMeasure (Icc (0 : ℝ) (1 / 2) ×ˢ ({0} : Set ℝ)) = 0 := by
  have hval : nakadaMeasure.real (Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2)) =
      Real.log (5 / 4) / Real.log 2 := by
    rw [nakadaMeasure_real_Icc_prod_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < Real.log (5 / 4) / Real.log 2 := div_pos (Real.log_pos (by norm_num)) hlog2
  have hlt1 : Real.log (5 / 4) / Real.log 2 < 1 :=
    (div_lt_one hlog2).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  have hnull : nakadaMeasure (Icc (0 : ℝ) (1 / 2) ×ˢ ({0} : Set ℝ)) = 0 := by
    rw [nakadaMeasure_eq_zero_iff]
    refine measure_mono_null inter_subset_left ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  exact ⟨hval, hval ▸ hpos, hval ▸ hlt1, hnull⟩

end Witnesses

end GenContFract
