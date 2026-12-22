/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.GagliardoHilbert.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hilbertian Gagliardo--Slobodeckij Spaces `H^s(Ω)`: Bilinear Form and Integral Formulas

This module develops the real-valued quadratic Gagliardo seminorm square `gagliardoSeminormSq`,
the symmetric Gagliardo bilinear form `gagliardoBilin` and its bundled continuous bilinear map
`gagliardoBilinCLM`, the contractive inclusion `GagliardoH.toLpCLM : H^s(Ω) →L[ℝ] L²(Ω)`, norm
and inner-product decompositions agreeing with `TauCeti.wspNorm 2 s Ω`, and Bochner
product-measure and Fubini iterated-integral representations.

## Main declarations

* `MeasureTheory.gagliardoSeminormSq`, `MeasureTheory.gagliardoBilin`: quadratic seminorm square
  and symmetric Gagliardo bilinear form on `H^s(Ω)`.
* `MeasureTheory.GagliardoH.norm_sq_eq`, `MeasureTheory.GagliardoH.norm_eq_wspNorm`,
  `MeasureTheory.GagliardoH.inner_eq`: explicit norm and inner-product formulas on `H^s(Ω)`.
* `MeasureTheory.GagliardoH.toLpCLM`, `MeasureTheory.GagliardoH.diffLpCLM`,
  `MeasureTheory.gagliardoBilinCLM`: contractive `L²(Ω)` inclusion, difference operator, and
  continuous bilinear Gagliardo form.
* `MeasureTheory.integrable_gagliardoBilin_prod`, `MeasureTheory.gagliardoBilin_eq_integral`,
  `MeasureTheory.integrable_gagliardoSeminormSq_prod`,
  `MeasureTheory.gagliardoSeminormSq_eq_integral`: Bochner integrability and Fubini
  iterated-integral formulas.

## References

* Hafida Abbas, Abdelhalim Azzouz, Gauhar Rahman, Khidir Shaib Mohamed, *A fractional
  variational problem on a continuous-discrete time scale: coercivity and weak solvability*,
  arXiv:2603.14178 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

section BilinearAndIntegrals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The real-valued quadratic Gagliardo seminorm square
`[u]_{H^s(Ω)}^2 = (gagliardoEnergy 2 s Ω u.toLp).toReal`. -/
def gagliardoSeminormSq (s : ℝ) (Ω : Set E) (u : GagliardoH s Ω) : ℝ :=
  (gagliardoEnergy 2 s Ω u.toLp).toReal

/-- Unfolding lemma for `MeasureTheory.gagliardoSeminormSq`. -/
theorem gagliardoSeminormSq_def (s : ℝ) (Ω : Set E) (u : GagliardoH s Ω) :
    gagliardoSeminormSq s Ω u = (gagliardoEnergy 2 s Ω u.toLp).toReal := by rfl

/-- Nonnegativity of `MeasureTheory.gagliardoSeminormSq`. -/
theorem gagliardoSeminormSq_nonneg (s : ℝ) (Ω : Set E) (u : GagliardoH s Ω) :
    0 ≤ gagliardoSeminormSq s Ω u :=
  ENNReal.toReal_nonneg

@[simp, grind =]
theorem gagliardoSeminormSq_zero (s : ℝ) (Ω : Set E) : gagliardoSeminormSq s Ω 0 = 0 := by
  rw [gagliardoSeminormSq_def, GagliardoH.toLp_zero,
    gagliardoEnergy_congr_ae (Lp.coeFn_zero ℝ 2 (volume.restrict Ω)),
    gagliardoEnergy_zero two_pos, ENNReal.toReal_zero]

@[simp, grind =]
theorem gagliardoSeminormSq_neg (s : ℝ) (Ω : Set E) (u : GagliardoH s Ω) :
    gagliardoSeminormSq s Ω (-u) = gagliardoSeminormSq s Ω u := by
  rw [gagliardoSeminormSq_def, GagliardoH.toLp_neg,
    gagliardoEnergy_congr_ae (Lp.coeFn_neg u.toLp), gagliardoEnergy_neg, gagliardoSeminormSq_def]

/-- Quadratic homogeneity of `MeasureTheory.gagliardoSeminormSq` under scalar multiplication. -/
theorem gagliardoSeminormSq_smul (s : ℝ) (Ω : Set E) (c : ℝ) (u : GagliardoH s Ω) :
    gagliardoSeminormSq s Ω (c • u) = c ^ 2 * gagliardoSeminormSq s Ω u := by
  rw [gagliardoSeminormSq_def, GagliardoH.toLp_smul,
    gagliardoEnergy_congr_ae (Lp.coeFn_smul c u.toLp), gagliardoEnergy_smul zero_le_two,
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_eNorm, Real.norm_eq_abs, Real.rpow_two,
    sq_abs, gagliardoSeminormSq_def]

/-- `MeasureTheory.gagliardoSeminormSq` equals the square of
`TauCeti.gagliardoSeminorm 2 s Ω u.toLp`. -/
theorem gagliardoSeminormSq_eq_gagliardoSeminorm_sq (s : ℝ) (Ω : Set E) (u : GagliardoH s Ω) :
    gagliardoSeminormSq s Ω u = gagliardoSeminorm 2 s Ω u.toLp ^ 2 := by
  rw [gagliardoSeminorm_def, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul ENNReal.toReal_nonneg, Nat.cast_ofNat, one_div_mul_cancel two_ne_zero,
    Real.rpow_one, gagliardoSeminormSq_def]

/-- `MeasureTheory.gagliardoSeminormSq` equals the squared `L²(gagliardoProdMeasure s Ω)` norm of
`GagliardoH.diffLp u`. -/
theorem gagliardoSeminormSq_eq_norm_diffLp_sq (s : ℝ) (Ω : Set E) (u : GagliardoH s Ω) :
    gagliardoSeminormSq s Ω u = ‖GagliardoH.diffLp u‖ ^ 2 := by
  have hnorm : ‖GagliardoH.diffLp u‖ₑ ^ (2 : ℝ) = gagliardoEnergy 2 s Ω u.toLp := by
    rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable (GagliardoH.diffLp u)),
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
    have hcongr : ∫⁻ z : E × E, ‖(GagliardoH.diffLp u : E × E → ℝ) z‖ₑ ^ (2 : ℝ)
          ∂gagliardoProdMeasure s Ω =
        ∫⁻ z : E × E, ‖u.toLp z.1 - u.toLp z.2‖ₑ ^ (2 : ℝ) ∂gagliardoProdMeasure s Ω := by
      refine lintegral_congr_ae ?_
      filter_upwards [GagliardoH.coeFn_diffLp u] with z hz
      rw [hz]
    rw [hcongr,
      lintegral_enorm_sub_sq_gagliardoProdMeasure (Lp.aestronglyMeasurable u.toLp).aemeasurable]
  rw [gagliardoSeminormSq_def, ← hnorm, ← ENNReal.toReal_rpow, toReal_eNorm, Real.rpow_two]

/-- The symmetric Gagliardo bilinear form on `GagliardoH s Ω`, defined as the
`L²(gagliardoProdMeasure s Ω)` inner product of pairwise differences. -/
def gagliardoBilin (s : ℝ) (Ω : Set E) (u v : GagliardoH s Ω) : ℝ :=
  ⟪GagliardoH.diffLp u, GagliardoH.diffLp v⟫_ℝ

/-- Unfolding lemma for `MeasureTheory.gagliardoBilin`. -/
theorem gagliardoBilin_def (s : ℝ) (Ω : Set E) (u v : GagliardoH s Ω) :
    gagliardoBilin s Ω u v = ⟪GagliardoH.diffLp u, GagliardoH.diffLp v⟫_ℝ := by rfl

@[simp, grind =]
theorem gagliardoBilin_self (s : ℝ) (Ω : Set E) (u : GagliardoH s Ω) :
    gagliardoBilin s Ω u u = gagliardoSeminormSq s Ω u := by
  rw [gagliardoBilin_def, real_inner_self_eq_norm_sq, gagliardoSeminormSq_eq_norm_diffLp_sq]

/-- Symmetry of `MeasureTheory.gagliardoBilin`. -/
theorem gagliardoBilin_comm (s : ℝ) (Ω : Set E) (u v : GagliardoH s Ω) :
    gagliardoBilin s Ω u v = gagliardoBilin s Ω v u := by
  rw [gagliardoBilin_def, gagliardoBilin_def, real_inner_comm]

@[simp, grind =] theorem gagliardoBilin_zero_left (s : ℝ) (Ω : Set E) (v : GagliardoH s Ω) :
    gagliardoBilin s Ω 0 v = 0 := by simp [gagliardoBilin_def]

@[simp, grind =] theorem gagliardoBilin_zero_right (s : ℝ) (Ω : Set E) (u : GagliardoH s Ω) :
    gagliardoBilin s Ω u 0 = 0 := by simp [gagliardoBilin_def]

/-- Left additivity of `MeasureTheory.gagliardoBilin`. -/
theorem gagliardoBilin_add_left (s : ℝ) (Ω : Set E) (u₁ u₂ v : GagliardoH s Ω) :
    gagliardoBilin s Ω (u₁ + u₂) v = gagliardoBilin s Ω u₁ v + gagliardoBilin s Ω u₂ v := by
  rw [gagliardoBilin_def, map_add, inner_add_left, gagliardoBilin_def, gagliardoBilin_def]

/-- Right additivity of `MeasureTheory.gagliardoBilin`. -/
theorem gagliardoBilin_add_right (s : ℝ) (Ω : Set E) (u v₁ v₂ : GagliardoH s Ω) :
    gagliardoBilin s Ω u (v₁ + v₂) = gagliardoBilin s Ω u v₁ + gagliardoBilin s Ω u v₂ := by
  rw [gagliardoBilin_def, map_add, inner_add_right, gagliardoBilin_def, gagliardoBilin_def]

/-- Left scalar homogeneity of `MeasureTheory.gagliardoBilin`. -/
theorem gagliardoBilin_smul_left (s : ℝ) (Ω : Set E) (c : ℝ) (u v : GagliardoH s Ω) :
    gagliardoBilin s Ω (c • u) v = c * gagliardoBilin s Ω u v := by
  rw [gagliardoBilin_def, map_smul, real_inner_smul_left, gagliardoBilin_def]

/-- Right scalar homogeneity of `MeasureTheory.gagliardoBilin`. -/
theorem gagliardoBilin_smul_right (s : ℝ) (Ω : Set E) (c : ℝ) (u v : GagliardoH s Ω) :
    gagliardoBilin s Ω u (c • v) = c * gagliardoBilin s Ω u v := by
  rw [gagliardoBilin_def, map_smul, real_inner_smul_right, gagliardoBilin_def]

@[simp, grind =] theorem gagliardoBilin_neg_left (s : ℝ) (Ω : Set E) (u v : GagliardoH s Ω) :
    gagliardoBilin s Ω (-u) v = -gagliardoBilin s Ω u v := by
  rw [gagliardoBilin_def, map_neg, inner_neg_left, gagliardoBilin_def]

@[simp, grind =] theorem gagliardoBilin_neg_right (s : ℝ) (Ω : Set E) (u v : GagliardoH s Ω) :
    gagliardoBilin s Ω u (-v) = -gagliardoBilin s Ω u v := by
  rw [gagliardoBilin_def, map_neg, inner_neg_right, gagliardoBilin_def]

/-- Left subtraction linearity of `MeasureTheory.gagliardoBilin`. -/
theorem gagliardoBilin_sub_left (s : ℝ) (Ω : Set E) (u₁ u₂ v : GagliardoH s Ω) :
    gagliardoBilin s Ω (u₁ - u₂) v = gagliardoBilin s Ω u₁ v - gagliardoBilin s Ω u₂ v := by
  rw [gagliardoBilin_def, map_sub, inner_sub_left, gagliardoBilin_def, gagliardoBilin_def]

/-- Right subtraction linearity of `MeasureTheory.gagliardoBilin`. -/
theorem gagliardoBilin_sub_right (s : ℝ) (Ω : Set E) (u v₁ v₂ : GagliardoH s Ω) :
    gagliardoBilin s Ω u (v₁ - v₂) = gagliardoBilin s Ω u v₁ - gagliardoBilin s Ω u v₂ := by
  rw [gagliardoBilin_def, map_sub, inner_sub_right, gagliardoBilin_def, gagliardoBilin_def]

/-- Squared `H^s(Ω)` norm decomposition: `‖u‖ ^ 2 = ‖u.toLp‖ ^ 2 + gagliardoSeminormSq s Ω u`. -/
theorem GagliardoH.norm_sq_eq (s : ℝ) (Ω : Set E) (u : GagliardoH s Ω) :
    ‖u‖ ^ 2 = ‖u.toLp‖ ^ 2 + gagliardoSeminormSq s Ω u := by
  rw [GagliardoH.norm_eq_jetₗ, WithLp.prod_norm_sq_eq_of_L2, GagliardoH.fst_jetₗ,
    GagliardoH.snd_jetₗ, gagliardoSeminormSq_eq_norm_diffLp_sq]

/-- Explicit square-root formula for the `H^s(Ω)` norm. -/
theorem GagliardoH.norm_eq_sqrt (s : ℝ) (Ω : Set E) (u : GagliardoH s Ω) :
    ‖u‖ = √(‖u.toLp‖ ^ 2 + gagliardoSeminormSq s Ω u) := by
  rw [← GagliardoH.norm_sq_eq, Real.sqrt_sq (norm_nonneg u)]

/-- The Hilbert norm on `GagliardoH s Ω` agrees with `TauCeti.wspNorm 2 s Ω u.toLp`. -/
theorem GagliardoH.norm_eq_wspNorm (s : ℝ) (Ω : Set E) (u : GagliardoH s Ω) :
    ‖u‖ = wspNorm 2 s Ω u.toLp := by
  have hlp : ∫⁻ x in Ω, ‖u.toLp x‖ₑ ^ (2 : ℝ) ∂volume = ‖u.toLp‖ₑ ^ (2 : ℝ) := by
    rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable u.toLp),
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
  have hfin : ‖u.toLp‖ₑ ^ (2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg zero_le_two eNorm_lt_top.ne
  rw [wspNorm_def, hlp, ENNReal.toReal_add hfin u.gagliardoEnergy_ne_top',
    ← ENNReal.toReal_rpow, toReal_eNorm, Real.rpow_two, ← Real.sqrt_eq_rpow,
    ← gagliardoSeminormSq_def, ← GagliardoH.norm_eq_sqrt]

/-- Inner product decomposition on `GagliardoH s Ω`:
`⟪u, v⟫_ℝ = ⟪u.toLp, v.toLp⟫_ℝ + gagliardoBilin s Ω u v`. -/
theorem GagliardoH.inner_eq (s : ℝ) (Ω : Set E) (u v : GagliardoH s Ω) :
    ⟪u, v⟫_ℝ = ⟪u.toLp, v.toLp⟫_ℝ + gagliardoBilin s Ω u v := by
  rw [GagliardoH.inner_eq_jetₗ, WithLp.prod_inner_apply]
  change ⟪(GagliardoH.jetₗ s Ω u).fst, (GagliardoH.jetₗ s Ω v).fst⟫_ℝ +
      ⟪(GagliardoH.jetₗ s Ω u).snd, (GagliardoH.jetₗ s Ω v).snd⟫_ℝ =
    ⟪u.toLp, v.toLp⟫_ℝ + gagliardoBilin s Ω u v
  simp only [GagliardoH.fst_jetₗ, GagliardoH.snd_jetₗ, gagliardoBilin_def]

/-- Contractive bound `‖u.toLp‖ ≤ ‖u‖` for the `L²(Ω)` projection. -/
theorem GagliardoH.norm_toLp_le {s : ℝ} {Ω : Set E} (u : GagliardoH s Ω) : ‖u.toLp‖ ≤ ‖u‖ := by
  rw [GagliardoH.norm_eq_sqrt]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (gagliardoSeminormSq_nonneg s Ω u))

/-- Contractive bound `‖GagliardoH.diffLp u‖ ≤ ‖u‖` for the pairwise difference operator. -/
theorem GagliardoH.norm_diffLp_le {s : ℝ} {Ω : Set E} (u : GagliardoH s Ω) :
    ‖GagliardoH.diffLp u‖ ≤ ‖u‖ := by
  rw [GagliardoH.norm_eq_sqrt, gagliardoSeminormSq_eq_norm_diffLp_sq]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

/-- Cauchy--Schwarz inequality for `MeasureTheory.gagliardoBilin` in terms of
`gagliardoSeminormSq`. -/
theorem abs_gagliardoBilin_le (s : ℝ) (Ω : Set E) (u v : GagliardoH s Ω) :
    |gagliardoBilin s Ω u v| ≤ √(gagliardoSeminormSq s Ω u) * √(gagliardoSeminormSq s Ω v) := by
  rw [gagliardoBilin_def, gagliardoSeminormSq_eq_norm_diffLp_sq,
    gagliardoSeminormSq_eq_norm_diffLp_sq, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm _ _

/-- Norm bound `|gagliardoBilin s Ω u v| ≤ ‖u‖ * ‖v‖`. -/
theorem abs_gagliardoBilin_le_norm_mul (s : ℝ) (Ω : Set E) (u v : GagliardoH s Ω) :
    |gagliardoBilin s Ω u v| ≤ ‖u‖ * ‖v‖ :=
  (abs_real_inner_le_norm _ _).trans
    (mul_le_mul u.norm_diffLp_le v.norm_diffLp_le (norm_nonneg _) (norm_nonneg u))

/-- Continuous linear inclusion `GagliardoH s Ω →L[ℝ] Lp ℝ 2 (volume.restrict Ω)`. -/
def GagliardoH.toLpCLM (s : ℝ) (Ω : Set E) :
    GagliardoH s Ω →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  (GagliardoH.toLpₗ s Ω).mkContinuous 1 fun u ↦ by
    simpa only [GagliardoH.toLpₗ_apply, one_mul] using u.norm_toLp_le

/-- Unfolding lemma for `MeasureTheory.GagliardoH.toLpCLM`. -/
theorem GagliardoH.toLpCLM_def (s : ℝ) (Ω : Set E) (u : GagliardoH s Ω) :
    GagliardoH.toLpCLM s Ω u = u.toLp := by
  rw [GagliardoH.toLpCLM, LinearMap.mkContinuous_apply, GagliardoH.toLpₗ_apply]

@[simp, grind =]
theorem GagliardoH.toLpCLM_apply (s : ℝ) (Ω : Set E) (u : GagliardoH s Ω) :
    GagliardoH.toLpCLM s Ω u = u.toLp :=
  GagliardoH.toLpCLM_def s Ω u

/-- `MeasureTheory.GagliardoH.toLpCLM` is contractive: `‖GagliardoH.toLpCLM s Ω u‖ ≤ ‖u‖`. -/
theorem GagliardoH.norm_toLpCLM_apply_le (s : ℝ) (Ω : Set E) (u : GagliardoH s Ω) :
    ‖GagliardoH.toLpCLM s Ω u‖ ≤ ‖u‖ := by
  rw [GagliardoH.toLpCLM_apply]; exact u.norm_toLp_le

/-- Operator norm bound `‖GagliardoH.toLpCLM s Ω‖ ≤ 1`. -/
theorem GagliardoH.norm_toLpCLM_le (s : ℝ) (Ω : Set E) : ‖GagliardoH.toLpCLM s Ω‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Continuous linear pairwise difference operator
`GagliardoH s Ω →L[ℝ] Lp ℝ 2 (gagliardoProdMeasure s Ω)`. -/
def GagliardoH.diffLpCLM (s : ℝ) (Ω : Set E) :
    GagliardoH s Ω →L[ℝ] Lp ℝ 2 (gagliardoProdMeasure s Ω) :=
  GagliardoH.diffLp.mkContinuous 1 fun u ↦ by simpa only [one_mul] using u.norm_diffLp_le

@[simp, grind =]
theorem GagliardoH.diffLpCLM_apply (s : ℝ) (Ω : Set E) (u : GagliardoH s Ω) :
    GagliardoH.diffLpCLM s Ω u = GagliardoH.diffLp u := by
  rw [GagliardoH.diffLpCLM, LinearMap.mkContinuous_apply]

/-- Bundled continuous bilinear Gagliardo form
`GagliardoH s Ω →L[ℝ] GagliardoH s Ω →L[ℝ] ℝ`. -/
def gagliardoBilinCLM (s : ℝ) (Ω : Set E) :
    GagliardoH s Ω →L[ℝ] GagliardoH s Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ gagliardoBilin s Ω u v
          map_add' := gagliardoBilin_add_right s Ω u
          map_smul' := fun c v ↦ by
            simp only [RingHom.id_apply, smul_eq_mul, gagliardoBilin_smul_right] }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ gagliardoBilin_add_left s Ω u₁ u₂ v
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by
        simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
          smul_eq_mul, gagliardoBilin_smul_left] }
    1 (fun u v ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, one_mul] using
        abs_gagliardoBilin_le_norm_mul s Ω u v)

/-- Unfolding lemma for `MeasureTheory.gagliardoBilinCLM`. -/
theorem gagliardoBilinCLM_def (s : ℝ) (Ω : Set E) (u v : GagliardoH s Ω) :
    gagliardoBilinCLM s Ω u v = gagliardoBilin s Ω u v := by rfl

@[simp, grind =]
theorem gagliardoBilinCLM_apply (s : ℝ) (Ω : Set E) (u v : GagliardoH s Ω) :
    gagliardoBilinCLM s Ω u v = gagliardoBilin s Ω u v := by rfl

/-- Operator norm bound `‖gagliardoBilinCLM s Ω‖ ≤ 1`. -/
theorem norm_gagliardoBilinCLM_le (s : ℝ) (Ω : Set E) : ‖gagliardoBilinCLM s Ω‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

/-- Product-measure Bochner integrability of the polarized Gagliardo kernel
`(x, y) ↦ (u.toLp x - u.toLp y) * (v.toLp x - v.toLp y) / ‖x - y‖ ^ (finrank ℝ E + 2 * s)` on
`(volume.restrict Ω).prod (volume.restrict Ω)`. -/
theorem integrable_gagliardoBilin_prod (s : ℝ) (Ω : Set E) (u v : GagliardoH s Ω) :
    Integrable
      (fun z : E × E ↦
        (u.toLp z.1 - u.toLp z.2) * (v.toLp z.1 - v.toLp z.2) /
          ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))
      ((volume.restrict Ω).prod (volume.restrict Ω)) := by
  have hint_prod_μ : Integrable
      (fun z : E × E ↦ (u.toLp z.1 - u.toLp z.2) * (v.toLp z.1 - v.toLp z.2))
      (gagliardoProdMeasure s Ω) := by
    refine (L2.integrable_inner (GagliardoH.diffLp u) (GagliardoH.diffLp v)).congr ?_
    filter_upwards [GagliardoH.coeFn_diffLp u, GagliardoH.coeFn_diffLp v] with z hzu hzv
    rw [hzu, hzv, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      mul_comm]
  rw [gagliardoProdMeasure_def,
    integrable_withDensity_iff_integrable_smul₀' (measurable_gagliardoWeight s).aemeasurable
      (ae_of_all _ (gagliardoWeight_lt_top s))] at hint_prod_μ
  refine hint_prod_μ.congr (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [toReal_gagliardoWeight, smul_eq_mul, mul_comm, Real.rpow_neg (norm_nonneg _),
    ← div_eq_mul_inv]

/-- Fubini iterated-integral representation of `MeasureTheory.gagliardoBilin`:
`gagliardoBilin s Ω u v = ∫ x in Ω, ∫ y in Ω, (u.toLp x - u.toLp y) * (v.toLp x - v.toLp y) /
  ‖x - y‖ ^ (finrank ℝ E + 2 * s)`. -/
theorem gagliardoBilin_eq_integral (s : ℝ) (Ω : Set E) (u v : GagliardoH s Ω) :
    gagliardoBilin s Ω u v =
      ∫ x in Ω, ∫ y in Ω,
        (u.toLp x - u.toLp y) * (v.toLp x - v.toLp y) /
          ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) ∂volume ∂volume := by
  rw [gagliardoBilin_def, L2.inner_def]
  have hcongr_μ : ∫ z : E × E,
        ⟪(GagliardoH.diffLp u : E × E → ℝ) z, (GagliardoH.diffLp v : E × E → ℝ) z⟫_ℝ
          ∂gagliardoProdMeasure s Ω =
      ∫ z : E × E, (u.toLp z.1 - u.toLp z.2) * (v.toLp z.1 - v.toLp z.2)
          ∂gagliardoProdMeasure s Ω := by
    refine integral_congr_ae ?_
    filter_upwards [GagliardoH.coeFn_diffLp u, GagliardoH.coeFn_diffLp v] with z hzu hzv
    rw [hzu, hzv, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      mul_comm]
  rw [hcongr_μ, gagliardoProdMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀ (measurable_gagliardoWeight s).aemeasurable
      (ae_of_all _ (gagliardoWeight_lt_top s))]
  have hcongr_prod : ∫ z : E × E,
        (gagliardoWeight s z).toReal • ((u.toLp z.1 - u.toLp z.2) * (v.toLp z.1 - v.toLp z.2))
          ∂((volume.restrict Ω).prod (volume.restrict Ω)) =
      ∫ z : E × E,
        (u.toLp z.1 - u.toLp z.2) * (v.toLp z.1 - v.toLp z.2) /
          ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)
          ∂((volume.restrict Ω).prod (volume.restrict Ω)) := by
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [toReal_gagliardoWeight, smul_eq_mul, mul_comm, Real.rpow_neg (norm_nonneg _),
      ← div_eq_mul_inv]
  rw [hcongr_prod, integral_prod _ (integrable_gagliardoBilin_prod s Ω u v)]

/-- Product-measure Bochner integrability of the quadratic Gagliardo kernel on
`(volume.restrict Ω).prod (volume.restrict Ω)`. -/
theorem integrable_gagliardoSeminormSq_prod (s : ℝ) (Ω : Set E) (u : GagliardoH s Ω) :
    Integrable
      (fun z : E × E ↦
        (u.toLp z.1 - u.toLp z.2) ^ 2 / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))
      ((volume.restrict Ω).prod (volume.restrict Ω)) := by
  simpa only [sq] using integrable_gagliardoBilin_prod s Ω u u

/-- Fubini iterated-integral representation of `MeasureTheory.gagliardoSeminormSq`:
`gagliardoSeminormSq s Ω u = ∫ x in Ω, ∫ y in Ω, (u.toLp x - u.toLp y) ^ 2 /
  ‖x - y‖ ^ (finrank ℝ E + 2 * s)`. -/
theorem gagliardoSeminormSq_eq_integral (s : ℝ) (Ω : Set E) (u : GagliardoH s Ω) :
    gagliardoSeminormSq s Ω u =
      ∫ x in Ω, ∫ y in Ω,
        (u.toLp x - u.toLp y) ^ 2 /
          ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) ∂volume ∂volume := by
  simpa only [gagliardoBilin_self, sq] using gagliardoBilin_eq_integral s Ω u u

end BilinearAndIntegrals

end MeasureTheory
