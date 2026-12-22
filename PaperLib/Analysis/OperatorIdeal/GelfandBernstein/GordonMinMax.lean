/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.GaussianComparison

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gordon's Finite Gaussian Min-Max Comparison Inequality

This module introduces the smooth $\beta$-soft-min-max approximation `softMinMax` and proves
Gordon's finite Gaussian min-max comparison theorem (1985) via `gaussian_interpolation_le`, under
standard Lean axioms.

## Main definitions

* `PaperLib.NormedSpace.softMinMax`: smooth $\beta$-soft-min-max functional on `ι × κ → ℝ`.

## Main results

* `PaperLib.NormedSpace.gordon_gaussian_minmax`: Gordon's finite Gaussian min-max inequality.

*:
  * `softMinMax`, `gordon_gaussian_minmax`.

## References

* Y. Gordon, *Some inequalities for Gaussian processes and applications* (1985), Israel J. Math.
  50(4), 265–289, Theorem 1.1, doi:10.1007/BF02759761.
* R. Vershynin, *High-Dimensional Probability* (2018), Cambridge University Press, Chapter 7,
  Theorem 7.2.1, ISBN 9781108415194, doi:10.1017/9781108231596.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators

namespace PaperLib.NormedSpace

section SoftMinMax

/-- Smooth `β`-soft-min-max functional on `ι × κ → ℝ`:
`softMinMax β z = -(1 / β) * log (∑ i, (∑ j, exp (β * z (i, j)))⁻¹)`. -/
def softMinMax {ι κ : Type*} [Fintype ι] [Fintype κ] (β : ℝ) (z : ι × κ → ℝ) : ℝ :=
  -(1 / β) * Real.log (∑ i : ι, (∑ j : κ, Real.exp (β * z (i, j)))⁻¹)

/-- Definitional unfolding of `PaperLib.NormedSpace.softMinMax`. -/
theorem softMinMax_def {ι κ : Type*} [Fintype ι] [Fintype κ] (β : ℝ) (z : ι × κ → ℝ) :
    softMinMax β z = -(1 / β) * Real.log (∑ i : ι, (∑ j : κ, Real.exp (β * z (i, j)))⁻¹) := (rfl)

private def softRowSum {ι κ : Type*} [Fintype κ] (β : ℝ) (z : ι × κ → ℝ) (i : ι) : ℝ :=
  ∑ j : κ, Real.exp (β * z (i, j))

private def softTotal {ι κ : Type*} [Fintype ι] [Fintype κ] (β : ℝ) (z : ι × κ → ℝ) : ℝ :=
  ∑ i : ι, (softRowSum β z i)⁻¹

private def softWeightI {ι κ : Type*} [Fintype ι] [Fintype κ] (β : ℝ) (z : ι × κ → ℝ) (i : ι) :
    ℝ :=
  (softRowSum β z i)⁻¹ / softTotal β z

private def softWeightJ {ι κ : Type*} [Fintype κ] (β : ℝ) (z : ι × κ → ℝ) (i : ι) (j : κ) : ℝ :=
  Real.exp (β * z (i, j)) / softRowSum β z i

private def softMinMaxDeriv {ι κ : Type*} [Fintype ι] [Fintype κ] (β : ℝ)
    (k : ι × κ) (z : ι × κ → ℝ) : ℝ :=
  softWeightI β z k.1 * softWeightJ β z k.1 k.2

private def softMinMaxHess {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (β : ℝ) (k l : ι × κ) (z : ι × κ → ℝ) : ℝ :=
  let pi := softWeightI β z k.1
  let qij := softWeightJ β z k.1 k.2
  if k.1 = l.1 then
    β * pi * qij * ((if k.2 = l.2 then 1 else 0) + (pi - 2) * softWeightJ β z k.1 l.2)
  else
    β * pi * softWeightI β z l.1 * qij * softWeightJ β z l.1 l.2

private lemma softRowSum_pos {ι κ : Type*} [Fintype κ] [Nonempty κ] (β : ℝ) (z : ι × κ → ℝ)
    (i : ι) : 0 < softRowSum β z i :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

private lemma softTotal_pos {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (β : ℝ) (z : ι × κ → ℝ) : 0 < softTotal β z :=
  Finset.sum_pos (fun i _ ↦ inv_pos.mpr (softRowSum_pos β z i)) Finset.univ_nonempty

private lemma softWeightI_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (β : ℝ) (z : ι × κ → ℝ) (i : ι) : 0 ≤ softWeightI β z i :=
  div_nonneg (inv_nonneg.mpr (softRowSum_pos β z i).le) (softTotal_pos β z).le

private lemma softWeightI_le_one {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (β : ℝ) (z : ι × κ → ℝ) (i : ι) : softWeightI β z i ≤ 1 := by
  refine (div_le_one (softTotal_pos β z)).mpr ?_
  exact Finset.single_le_sum (f := fun i' ↦ (softRowSum β z i')⁻¹)
    (fun i' _ ↦ inv_nonneg.mpr (softRowSum_pos β z i').le) (Finset.mem_univ i)

private lemma softWeightJ_nonneg {ι κ : Type*} [Fintype κ] [Nonempty κ]
    (β : ℝ) (z : ι × κ → ℝ) (i : ι) (j : κ) : 0 ≤ softWeightJ β z i j :=
  div_nonneg (Real.exp_pos _).le (softRowSum_pos β z i).le

private lemma softWeightJ_le_one {ι κ : Type*} [Fintype κ] [Nonempty κ]
    (β : ℝ) (z : ι × κ → ℝ) (i : ι) (j : κ) : softWeightJ β z i j ≤ 1 := by
  refine (div_le_one (softRowSum_pos β z i)).mpr ?_
  exact Finset.single_le_sum (f := fun j' ↦ Real.exp (β * z (i, j')))
    (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j)

private lemma continuous_softRowSum {ι κ : Type*} [Fintype κ] (β : ℝ) (i : ι) :
    Continuous (fun z : ι × κ → ℝ ↦ softRowSum β z i) :=
  continuous_finsetSum _ fun j _ ↦
    Real.continuous_exp.comp (continuous_const.mul (continuous_apply (i, j)))

private lemma continuous_softTotal {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] (β : ℝ) :
    Continuous (fun z : ι × κ → ℝ ↦ softTotal β z) :=
  continuous_finsetSum _ fun i _ ↦
    (continuous_softRowSum β i).inv₀ fun z ↦ (softRowSum_pos β z i).ne'

private lemma continuous_softWeightI {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    [Nonempty κ] (β : ℝ) (i : ι) :
    Continuous (fun z : ι × κ → ℝ ↦ softWeightI β z i) :=
  ((continuous_softRowSum β i).inv₀ fun z ↦ (softRowSum_pos β z i).ne').div
    (continuous_softTotal β) fun z ↦ (softTotal_pos β z).ne'

private lemma continuous_softWeightJ {ι κ : Type*} [Fintype κ] [Nonempty κ] (β : ℝ) (i : ι)
    (j : κ) : Continuous (fun z : ι × κ → ℝ ↦ softWeightJ β z i j) :=
  (Real.continuous_exp.comp (continuous_const.mul (continuous_apply (i, j)))).div
    (continuous_softRowSum β i) fun z ↦ (softRowSum_pos β z i).ne'

private lemma hasFDerivAt_softTotal {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (β : ℝ) (z : ι × κ → ℝ) :
    HasFDerivAt (fun w : ι × κ → ℝ ↦ softTotal β w)
      (∑ k : ι × κ,
        (-β * (softRowSum β z k.1)⁻¹ * softWeightJ β z k.1 k.2) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × κ ↦ ℝ) k) z := by
  have hrow : ∀ i : ι, HasFDerivAt (fun w : ι × κ → ℝ ↦ softRowSum β w i)
      (∑ j : κ, (β * Real.exp (β * z (i, j))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × κ ↦ ℝ) (i, j)) z := by
    intro i
    have hterm : ∀ j : κ, HasFDerivAt (fun w : ι × κ → ℝ ↦ Real.exp (β * w (i, j)))
        ((β * Real.exp (β * z (i, j))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × κ ↦ ℝ) (i, j)) z := by
      intro j
      have hproj : HasFDerivAt (fun w : ι × κ → ℝ ↦ w (i, j))
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × κ ↦ ℝ) (i, j)) z :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × κ ↦ ℝ) (i, j)).hasFDerivAt
      have hp := hproj.const_mul β
      refine ((Real.hasDerivAt_exp (β * z (i, j))).comp_hasFDerivAt z hp).congr_fderiv ?_
      ext v; simp; ring
    simpa [softRowSum] using HasFDerivAt.fun_sum fun j _ ↦ hterm j
  have hterm : ∀ i : ι, HasFDerivAt (fun w : ι × κ → ℝ ↦ (softRowSum β w i)⁻¹)
      (∑ j : κ, (-β * (softRowSum β z i)⁻¹ * softWeightJ β z i j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × κ ↦ ℝ) (i, j)) z := by
    intro i
    have hpos : softRowSum β z i ≠ 0 := (softRowSum_pos β z i).ne'
    have hinv := (hasDerivAt_inv hpos).comp_hasFDerivAt z (hrow i)
    refine hinv.congr_fderiv ?_
    ext v
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, softWeightJ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hpos]
  have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  refine hsum.congr_fderiv ?_
  ext v
  simp only [sum_apply, Fintype.sum_prod_type]

private lemma hasFDerivAt_softMinMax {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    [Nonempty κ] {β : ℝ} (hβ : β ≠ 0) (z : ι × κ → ℝ) :
    HasFDerivAt (softMinMax β)
      (∑ k : ι × κ, softMinMaxDeriv β k z •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × κ ↦ ℝ) k) z := by
  have ht : softTotal β z ≠ 0 := (softTotal_pos β z).ne'
  have hlog := (Real.hasDerivAt_log ht).comp_hasFDerivAt z (hasFDerivAt_softTotal β z)
  have hmul := hlog.const_mul (-(1 / β))
  refine hmul.congr_fderiv ?_
  ext v
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    softMinMaxDeriv, softWeightI, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  field_simp [hβ, ht]

private lemma hasFDerivAt_softMinMaxDeriv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] [DecidableEq ι] [DecidableEq κ]
    (β : ℝ) (k : ι × κ) (z : ι × κ → ℝ) :
    HasFDerivAt (softMinMaxDeriv β k)
      (∑ l : ι × κ, softMinMaxHess β k l z •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × κ ↦ ℝ) l) z := by
  have heq : softMinMaxDeriv β k =
      fun w ↦ Real.exp (β * w k) * ((softRowSum β w k.1) ^ 2)⁻¹ * (softTotal β w)⁻¹ := by
    funext w
    simp only [softMinMaxDeriv, softWeightI, softWeightJ]
    field_simp [(softRowSum_pos β w k.1).ne', (softTotal_pos β w).ne']
  rw [heq]
  have hs : softRowSum β z k.1 ≠ 0 := (softRowSum_pos β z k.1).ne'
  have ht : softTotal β z ≠ 0 := (softTotal_pos β z).ne'
  have h1 : HasFDerivAt (fun w : ι × κ → ℝ ↦ Real.exp (β * w k))
      ((β * Real.exp (β * z k)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × κ ↦ ℝ) k) z := by
    have hproj : HasFDerivAt (fun w : ι × κ → ℝ ↦ w k)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × κ ↦ ℝ) k) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × κ ↦ ℝ) k).hasFDerivAt
    refine ((Real.hasDerivAt_exp (β * z k)).comp_hasFDerivAt z (hproj.const_mul β)).congr_fderiv ?_
    ext v; simp; ring
  have hrow : HasFDerivAt (fun w : ι × κ → ℝ ↦ softRowSum β w k.1)
      (∑ j : κ, (β * Real.exp (β * z (k.1, j))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × κ ↦ ℝ) (k.1, j)) z := by
    have hterm : ∀ j : κ, HasFDerivAt (fun w : ι × κ → ℝ ↦ Real.exp (β * w (k.1, j)))
        ((β * Real.exp (β * z (k.1, j))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × κ ↦ ℝ) (k.1, j)) z := by
      intro j
      have hproj : HasFDerivAt (fun w : ι × κ → ℝ ↦ w (k.1, j))
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × κ ↦ ℝ) (k.1, j)) z :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × κ ↦ ℝ) (k.1, j)).hasFDerivAt
      refine ((Real.hasDerivAt_exp (β * z (k.1, j))).comp_hasFDerivAt z
        (hproj.const_mul β)).congr_fderiv ?_
      ext v; simp; ring
    simpa [softRowSum] using HasFDerivAt.fun_sum fun j _ ↦ hterm j
  have hsq : HasFDerivAt (fun w : ι × κ → ℝ ↦ (softRowSum β w k.1) ^ 2)
      ((2 * softRowSum β z k.1) •
        (∑ j : κ, (β * Real.exp (β * z (k.1, j))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × κ ↦ ℝ) (k.1, j))) z := by
    refine ((hasDerivAt_pow 2 (softRowSum β z k.1)).comp_hasFDerivAt z hrow).congr_fderiv ?_
    ext v; simp [pow_one]
  have h2 := (hasDerivAt_inv (pow_ne_zero 2 hs)).comp_hasFDerivAt z hsq
  have h3 := (hasDerivAt_inv ht).comp_hasFDerivAt z (hasFDerivAt_softTotal β z)
  have h123 := (h1.mul h2).mul h3
  refine h123.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Function.comp_apply, Pi.mul_apply]
  have hterm1 : β * Real.exp (β * z k) * v k =
      ∑ l : ι × κ, (if k.1 = l.1 then if k.2 = l.2 then β * Real.exp (β * z k) else 0 else 0) *
        v l := by
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_ite_eq]
  have hterm2 : ∑ j : κ, β * Real.exp (β * z (k.1, j)) * v (k.1, j) =
      ∑ l : ι × κ, (if k.1 = l.1 then β * Real.exp (β * z (k.1, l.2)) else 0) * v l := by
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_ite_eq]
  rw [hterm1, hterm2]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hsl : softRowSum β z l.1 ≠ 0 := (softRowSum_pos β z l.1).ne'
  by_cases hkl1 : k.1 = l.1
  · by_cases hkl2 : k.2 = l.2
    · have hkl : k = l := Prod.ext hkl1 hkl2
      subst hkl
      simp only [softMinMaxHess, softWeightI, softWeightJ, ↓reduceIte]
      field_simp [hs, ht]
      ring
    · simp only [softMinMaxHess, softWeightI, softWeightJ, hkl1, hkl2, ↓reduceIte]
      have hs' : softRowSum β z l.1 ≠ 0 := hsl
      rw [← hkl1] at hs' ⊢
      field_simp [hs, ht]
      ring
  · simp only [softMinMaxHess, softWeightI, softWeightJ, hkl1, ↓reduceIte]
    field_simp [hs, hsl, ht]
    ring

private lemma softMinMax_bounds {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {β : ℝ} (hβ : 0 < β) (z : ι × κ → ℝ) :
    let m := Finset.univ.inf' Finset.univ_nonempty fun i : ι ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦ z (i, j)
    m - Real.log (Fintype.card ι) / β ≤ softMinMax β z ∧
      softMinMax β z ≤ m + Real.log (Fintype.card κ) / β := by
  intro m
  let M : ι → ℝ := fun i ↦ Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦ z (i, j)
  have hrow_ge : ∀ i : ι, Real.exp (β * M i) ≤ softRowSum β z i := by
    intro i
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun j : κ ↦ z (i, j)
    dsimp [M]; rw [hj₀]
    change Real.exp (β * z (i, j₀)) ≤ ∑ j : κ, Real.exp (β * z (i, j))
    exact Finset.single_le_sum (f := fun j : κ ↦ Real.exp (β * z (i, j)))
      (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀)
  have hrow_le : ∀ i : ι, softRowSum β z i ≤ Fintype.card κ * Real.exp (β * M i) := by
    intro i
    calc ∑ j : κ, Real.exp (β * z (i, j))
        ≤ ∑ _j : κ, Real.exp (β * M i) :=
          Finset.sum_le_sum fun j _ ↦ Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j' ↦ z (i, j')) (Finset.mem_univ j))
              hβ.le)
      _ = Fintype.card κ * Real.exp (β * M i) := by simp
  have hcardι : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcardκ : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have htot_le : softTotal β z ≤ Fintype.card ι * Real.exp (-β * m) := by
    calc ∑ i : ι, (softRowSum β z i)⁻¹
        ≤ ∑ i : ι, (Real.exp (β * M i))⁻¹ :=
          Finset.sum_le_sum fun i _ ↦ inv_anti₀ (Real.exp_pos _) (hrow_ge i)
      _ ≤ ∑ _i : ι, Real.exp (-β * m) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← Real.exp_neg]
          refine Real.exp_le_exp.mpr ?_
          have hm : m ≤ M i := Finset.inf'_le M (Finset.mem_univ i)
          nlinarith
      _ = Fintype.card ι * Real.exp (-β * m) := by simp
  have htot_ge : (Fintype.card κ : ℝ)⁻¹ * Real.exp (-β * m) ≤ softTotal β z := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty M
    have hm_eq : m = M i₀ := hi₀
    calc (Fintype.card κ : ℝ)⁻¹ * Real.exp (-β * m)
        = (Fintype.card κ * Real.exp (β * M i₀))⁻¹ := by
          rw [hm_eq, mul_inv, ← Real.exp_neg]; ring_nf
      _ ≤ (softRowSum β z i₀)⁻¹ := inv_anti₀ (softRowSum_pos β z i₀) (hrow_le i₀)
      _ ≤ softTotal β z :=
          Finset.single_le_sum (fun i _ ↦ inv_nonneg.mpr (softRowSum_pos β z i).le)
            (Finset.mem_univ i₀)
  have hneg : -(1 / β) ≤ 0 := neg_nonpos.mpr (one_div_nonneg.mpr hβ.le)
  constructor
  · have hlog := Real.log_le_log (softTotal_pos β z) htot_le
    rw [Real.log_mul hcardι.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonpos_left hlog hneg
    have hrhs : -(1 / β) * (Real.log ↑(Fintype.card ι) + -β * m) =
        m - Real.log ↑(Fintype.card ι) / β := by field_simp [hβ.ne']; ring
    change m - Real.log ↑(Fintype.card ι) / β ≤ -(1 / β) * Real.log (softTotal β z)
    linarith
  · have hlog := Real.log_le_log (by positivity) htot_ge
    rw [Real.log_mul (inv_ne_zero hcardκ.ne') (Real.exp_pos _).ne', Real.log_inv,
      Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonpos_left hlog hneg
    have hlhs : -(1 / β) * (-Real.log ↑(Fintype.card κ) + -β * m) =
        m + Real.log ↑(Fintype.card κ) / β := by field_simp [hβ.ne']; ring
    change -(1 / β) * Real.log (softTotal β z) ≤ m + Real.log ↑(Fintype.card κ) / β
    linarith

end SoftMinMax

section GordonMinMax

private lemma continuous_finset_sup' {γ X : Type*} [TopologicalSpace X] (s : Finset γ)
    (hs : s.Nonempty) (f : γ → X → ℝ) (hf : ∀ c ∈ s, Continuous (f c)) :
    Continuous (fun z ↦ s.sup' hs fun c ↦ f c z) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_cons_self a t)
    have h2 : Continuous (fun z ↦ t.sup' ht fun c ↦ f c z) :=
      ih fun c hc ↦ hf c (Finset.mem_cons_of_mem hc)
    have heq : (fun z ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) fun c ↦ f c z) =
        fun z ↦ max (f a z) (t.sup' ht fun c ↦ f c z) := by
      funext z; exact Finset.sup'_cons ht (fun c ↦ f c z)
    rw [heq]; exact h1.sup h2

private lemma continuous_finset_inf' {γ X : Type*} [TopologicalSpace X] (s : Finset γ)
    (hs : s.Nonempty) (f : γ → X → ℝ) (hf : ∀ c ∈ s, Continuous (f c)) :
    Continuous (fun z ↦ s.inf' hs fun c ↦ f c z) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_cons_self a t)
    have h2 : Continuous (fun z ↦ t.inf' ht fun c ↦ f c z) :=
      ih fun c hc ↦ hf c (Finset.mem_cons_of_mem hc)
    have heq : (fun z ↦ (Finset.cons a t hat).inf' (Finset.cons_nonempty hat) fun c ↦ f c z) =
        fun z ↦ min (f a z) (t.inf' ht fun c ↦ f c z) := by
      funext z; exact Finset.inf'_cons ht (fun c ↦ f c z)
    rw [heq]; exact h1.inf h2

/-- **Gordon's finite Gaussian min-max comparison theorem (1985)**: for finite nonempty subsets
`x : ι → Fin N → ℝ` and `u : κ → Fin m → ℝ` of the Euclidean unit spheres, an `m × N` standard
Gaussian matrix `G`, and independent standard Gaussian vectors `g : Fin N → ℝ` and
`h : Fin m → ℝ`,
`𝔼[min_i max_j ⟨G x_i, u_j⟩] ≥ 𝔼[max_j ⟨h, u_j⟩] - 𝔼[max_i ⟨g, x_i⟩]`. -/
theorem gordon_gaussian_minmax {N m : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ]
    (x : ι → Fin N → ℝ) (u : κ → Fin m → ℝ)
    (hx : ∀ i, ∑ r : Fin N, (x i r) ^ 2 = 1)
    (hu : ∀ j, ∑ s : Fin m, (u j s) ^ 2 = 1) :
    (∫ h, Finset.univ.sup' Finset.univ_nonempty (fun j : κ ↦ ∑ s : Fin m, h s * u j s)
        ∂(stdGaussianPi (Fin m))) -
      (∫ g, Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ ∑ r : Fin N, g r * x i r)
        ∂(stdGaussianPi (Fin N))) ≤
    ∫ G, Finset.univ.inf' Finset.univ_nonempty (fun i : ι ↦
      Finset.univ.sup' Finset.univ_nonempty (fun j : κ ↦
        ∑ s : Fin m, ∑ r : Fin N, G (s, r) * u j s * x i r))
      ∂(stdGaussianPi (Fin m × Fin N)) := by
  classical
  let α := (Fin m × Fin N) ⊕ Unit
  let β := Fin N ⊕ Fin m
  let A : ι × κ → α → ℝ := fun k a ↦
    Sum.elim (fun sr ↦ u k.2 sr.1 * x k.1 sr.2) (fun _ ↦ 1) a
  let B : ι × κ → β → ℝ := fun k b ↦
    Sum.elim (fun r ↦ x k.1 r) (fun s ↦ u k.2 s) b
  -- Covariance difference: (1 - ⟨x_i, x_{i'}⟩)(1 - ⟨u_j, u_{j'}⟩)
  have hcov : ∀ k l : ι × κ,
      (∑ a : α, A k a * A l a) - (∑ b : β, B k b * B l b) =
        (1 - ∑ r : Fin N, x k.1 r * x l.1 r) * (1 - ∑ s : Fin m, u k.2 s * u l.2 s) := by
    intro k l
    simp only [α, β, A, B, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_unique, mul_one, Fintype.sum_prod_type]
    have hprod : (∑ s : Fin m, ∑ r : Fin N, u k.2 s * x k.1 r * (u l.2 s * x l.1 r)) =
        (∑ s : Fin m, u k.2 s * u l.2 s) * (∑ r : Fin N, x k.1 r * x l.1 r) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hprod]
    ring
  -- Cauchy-Schwarz for unit vectors: ⟨x_i, x_{i'}⟩ ≤ 1 and ⟨u_j, u_{j'}⟩ ≤ 1
  have hcs_x : ∀ i i' : ι, ∑ r : Fin N, x i r * x i' r ≤ 1 := by
    intro i i'
    have h : ∑ r : Fin N, (x i r - x i' r) ^ 2 ≥ 0 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ r : Fin N, (x i r - x i' r) ^ 2 =
        (∑ r : Fin N, (x i r) ^ 2) + (∑ r : Fin N, (x i' r) ^ 2) -
          2 * ∑ r : Fin N, x i r * x i' r := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hexp, hx i, hx i'] at h
    linarith
  have hcs_u : ∀ j j' : κ, ∑ s : Fin m, u j s * u j' s ≤ 1 := by
    intro j j'
    have h : ∑ s : Fin m, (u j s - u j' s) ^ 2 ≥ 0 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ s : Fin m, (u j s - u j' s) ^ 2 =
        (∑ s : Fin m, (u j s) ^ 2) + (∑ s : Fin m, (u j' s) ^ 2) -
          2 * ∑ s : Fin m, u j s * u j' s := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hexp, hu j, hu j'] at h
    linarith
  -- Apply Kahane–Gordon interpolation to softMinMax t for every t > 0
  have hsoft_ineq : ∀ t : ℝ, 0 < t →
      ∫ y, softMinMax t (fun k ↦ ∑ b : β, B k b * y b) ∂(stdGaussianPi β) ≤
        ∫ a, softMinMax t (fun k ↦ ∑ c : α, A k c * a c) ∂(stdGaussianPi α) := by
    intro t ht
    refine gaussian_interpolation_le A B (softMinMax t) (softMinMaxDeriv t) (softMinMaxHess t)
      (C₁ := 1) (C₂ := 3 * t) ?_ ?_ ?_
      (fun z ↦ hasFDerivAt_softMinMax ht.ne' z)
      (fun k z ↦ hasFDerivAt_softMinMaxDeriv t k z)
      (fun k z ↦ ?_) (fun k l z ↦ ?_) (fun z ↦ ?_)
    · exact continuous_const.mul
        ((continuous_softTotal t).log fun z ↦ (softTotal_pos t z).ne')
    · intro k
      exact (continuous_softWeightI t k.1).mul (continuous_softWeightJ t k.1 k.2)
    · intro k l
      by_cases h1 : k.1 = l.1
      · by_cases h2 : k.2 = l.2
        · have heq : softMinMaxHess t k l = fun z ↦
              t * softWeightI t z k.1 * softWeightJ t z k.1 k.2 *
                (1 + (softWeightI t z k.1 - 2) * softWeightJ t z k.1 l.2) := by
            funext z; simp [softMinMaxHess, h1, h2]
          rw [heq]
          exact ((continuous_const.mul (continuous_softWeightI t k.1)).mul
            (continuous_softWeightJ t k.1 k.2)).mul
              (continuous_const.add
                (((continuous_softWeightI t k.1).sub continuous_const).mul
                  (continuous_softWeightJ t k.1 l.2)))
        · have heq : softMinMaxHess t k l = fun z ↦
              t * softWeightI t z k.1 * softWeightJ t z k.1 k.2 *
                (0 + (softWeightI t z k.1 - 2) * softWeightJ t z k.1 l.2) := by
            funext z; simp [softMinMaxHess, h1, h2]
          rw [heq]
          exact ((continuous_const.mul (continuous_softWeightI t k.1)).mul
            (continuous_softWeightJ t k.1 k.2)).mul
              (continuous_const.add
                (((continuous_softWeightI t k.1).sub continuous_const).mul
                  (continuous_softWeightJ t k.1 l.2)))
      · have heq : softMinMaxHess t k l = fun z ↦
            t * softWeightI t z k.1 * softWeightI t z l.1 *
              softWeightJ t z k.1 k.2 * softWeightJ t z l.1 l.2 := by
          funext z; simp [softMinMaxHess, h1]
        rw [heq]
        exact (((continuous_const.mul (continuous_softWeightI t k.1)).mul
          (continuous_softWeightI t l.1)).mul (continuous_softWeightJ t k.1 k.2)).mul
            (continuous_softWeightJ t l.1 l.2)
    · dsimp [softMinMaxDeriv]
      have hpi0 := softWeightI_nonneg t z k.1
      have hpi1 := softWeightI_le_one t z k.1
      have hqij0 := softWeightJ_nonneg t z k.1 k.2
      have hqij1 := softWeightJ_le_one t z k.1 k.2
      rw [abs_of_nonneg (mul_nonneg hpi0 hqij0)]
      nlinarith
    · dsimp [softMinMaxHess]
      have hpi0 := softWeightI_nonneg t z k.1
      have hpi1 := softWeightI_le_one t z k.1
      have hqij0 := softWeightJ_nonneg t z k.1 k.2
      have hqij1 := softWeightJ_le_one t z k.1 k.2
      split_ifs with h1 h2
      · simp only [abs_mul, abs_of_pos ht, abs_of_nonneg hpi0, abs_of_nonneg hqij0]
        have hqil0 := softWeightJ_nonneg t z k.1 l.2
        have hqil1 := softWeightJ_le_one t z k.1 l.2
        have hbr : |1 + (softWeightI t z k.1 - 2) * softWeightJ t z k.1 l.2| ≤ 3 := by
          rw [abs_le]; constructor <;> nlinarith
        have hpq : softWeightI t z k.1 * softWeightJ t z k.1 k.2 ≤ 1 := by nlinarith
        have htpq : t * softWeightI t z k.1 * softWeightJ t z k.1 k.2 ≤ t := by nlinarith
        have htpq0 : 0 ≤ t * softWeightI t z k.1 * softWeightJ t z k.1 k.2 := by positivity
        nlinarith
      · simp only [abs_mul, abs_of_pos ht, abs_of_nonneg hpi0, abs_of_nonneg hqij0]
        have hqil0 := softWeightJ_nonneg t z k.1 l.2
        have hqil1 := softWeightJ_le_one t z k.1 l.2
        have hbr : |0 + (softWeightI t z k.1 - 2) * softWeightJ t z k.1 l.2| ≤ 3 := by
          rw [abs_le]; constructor <;> nlinarith
        have hpq : softWeightI t z k.1 * softWeightJ t z k.1 k.2 ≤ 1 := by nlinarith
        have htpq : t * softWeightI t z k.1 * softWeightJ t z k.1 k.2 ≤ t := by nlinarith
        have htpq0 : 0 ≤ t * softWeightI t z k.1 * softWeightJ t z k.1 k.2 := by positivity
        nlinarith
      · have hpl0 := softWeightI_nonneg t z l.1
        have hpl1 := softWeightI_le_one t z l.1
        have hql0 := softWeightJ_nonneg t z l.1 l.2
        have hql1 := softWeightJ_le_one t z l.1 l.2
        rw [abs_of_nonneg (by positivity)]
        have hprod1 : softWeightI t z k.1 * softWeightI t z l.1 ≤ 1 := by nlinarith
        have hprod2 : softWeightJ t z k.1 k.2 * softWeightJ t z l.1 l.2 ≤ 1 := by nlinarith
        have hprod : softWeightI t z k.1 * softWeightI t z l.1 *
            softWeightJ t z k.1 k.2 * softWeightJ t z l.1 l.2 ≤ 1 := by
          nlinarith [mul_nonneg hpi0 hpl0, mul_nonneg hqij0 hql0]
        nlinarith
    · refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ ?_
      rw [hcov k l]
      by_cases hkl : k.1 = l.1
      · have hx1 : ∑ r : Fin N, x k.1 r * x l.1 r = 1 := by
          rw [hkl]; simpa [sq] using hx l.1
        rw [hx1, sub_self, zero_mul, zero_mul]
      · have h1 : 0 ≤ 1 - ∑ r : Fin N, x k.1 r * x l.1 r := sub_nonneg.mpr (hcs_x k.1 l.1)
        have h2 : 0 ≤ 1 - ∑ s : Fin m, u k.2 s * u l.2 s := sub_nonneg.mpr (hcs_u k.2 l.2)
        have h3 : 0 ≤ softMinMaxHess t k l z := by
          simp only [softMinMaxHess, hkl, ↓reduceIte]
          have := softWeightI_nonneg t z k.1
          have := softWeightI_nonneg t z l.1
          have := softWeightJ_nonneg t z k.1 k.2
          have := softWeightJ_nonneg t z l.1 l.2
          positivity
        exact mul_nonneg (mul_nonneg h1 h2) h3
  -- Relate the expectations of minmax(X') and minmax(Y) to the target expectations
  let mm : (ι × κ → ℝ) → ℝ := fun z ↦
    Finset.univ.inf' Finset.univ_nonempty fun i : ι ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦ z (i, j)
  have hmm_cont : Continuous mm :=
    continuous_finset_inf' Finset.univ Finset.univ_nonempty
      (fun i (z : ι × κ → ℝ) ↦ Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦ z (i, j))
      fun i _ ↦ continuous_finset_sup' Finset.univ Finset.univ_nonempty
        (fun j (z : ι × κ → ℝ) ↦ z (i, j)) fun j _ ↦ continuous_apply (i, j)
  have hmm_abs : ∀ z : ι × κ → ℝ, |mm z| ≤ ∑ k : ι × κ, |z k| := by
    intro z
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i : ι ↦ Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦ z (i, j))
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : κ ↦ z (i₀, j))
    dsimp [mm]; rw [hi₀, hj₀]
    exact Finset.single_le_sum (f := fun k : ι × κ ↦ |z k|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (i₀, j₀))
  let X' : (α → ℝ) → (ι × κ → ℝ) := fun a k ↦ ∑ c : α, A k c * a c
  let Y' : (β → ℝ) → (ι × κ → ℝ) := fun y k ↦ ∑ b : β, B k b * y b
  have hX'_cont : Continuous X' := continuous_pi fun k ↦
    continuous_finsetSum _ fun c _ ↦ continuous_const.mul (continuous_apply c)
  have hY'_cont : Continuous Y' := continuous_pi fun k ↦
    continuous_finsetSum _ fun b _ ↦ continuous_const.mul (continuous_apply b)
  have hint_mmX : Integrable (fun a : α → ℝ ↦ mm (X' a)) (stdGaussianPi α) := by
    let M : ℝ := ∑ k : ι × κ, ∑ c : α, |A k c|
    have hdom : Integrable (fun a : α → ℝ ↦ M * ∑ c : α, |a c|) (stdGaussianPi α) :=
      (integrable_sum_abs_stdGaussianPi α).const_mul M
    refine hdom.mono' (hmm_cont.comp hX'_cont).aestronglyMeasurable (ae_of_all _ fun a ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |mm (X' a)| ≤ ∑ k : ι × κ, |∑ c : α, A k c * a c| := hmm_abs (X' a)
      _ ≤ ∑ k : ι × κ, ∑ c : α, |A k c| * |a c| :=
          Finset.sum_le_sum fun k _ ↦ by
            simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun c ↦ A k c * a c) _
      _ ≤ ∑ k : ι × κ, ∑ c : α, |A k c| * (∑ c' : α, |a c'|) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun c _ ↦
            mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun c' : α ↦ |a c'|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ c)) (abs_nonneg _)
      _ = M * ∑ c : α, |a c| := by simp [M, Finset.sum_mul]
  have hint_mmY : Integrable (fun y : β → ℝ ↦ mm (Y' y)) (stdGaussianPi β) := by
    let M : ℝ := ∑ k : ι × κ, ∑ b : β, |B k b|
    have hdom : Integrable (fun y : β → ℝ ↦ M * ∑ b : β, |y b|) (stdGaussianPi β) :=
      (integrable_sum_abs_stdGaussianPi β).const_mul M
    refine hdom.mono' (hmm_cont.comp hY'_cont).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |mm (Y' y)| ≤ ∑ k : ι × κ, |∑ b : β, B k b * y b| := hmm_abs (Y' y)
      _ ≤ ∑ k : ι × κ, ∑ b : β, |B k b| * |y b| :=
          Finset.sum_le_sum fun k _ ↦ by
            simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun b ↦ B k b * y b) _
      _ ≤ ∑ k : ι × κ, ∑ b : β, |B k b| * (∑ b' : β, |y b'|) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun b _ ↦
            mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun b' : β ↦ |y b'|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ b)) (abs_nonneg _)
      _ = M * ∑ b : β, |y b| := by simp [M, Finset.sum_mul]
  -- Pass from softMinMax β to mm via ε-argument
  have hmm_ineq : ∫ y, mm (Y' y) ∂(stdGaussianPi β) ≤ ∫ a, mm (X' a) ∂(stdGaussianPi α) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let L : ℝ := Real.log (Fintype.card ι) + Real.log (Fintype.card κ) + 1
    have hL_pos : 0 < L := by
      have h1 : (0 : ℝ) ≤ Real.log (Fintype.card ι) :=
        Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := ι))
      have h2 : (0 : ℝ) ≤ Real.log (Fintype.card κ) :=
        Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := κ))
      linarith
    let r : ℝ := L / ε
    have hr_pos : 0 < r := div_pos hL_pos hε
    have hint_sX : Integrable (fun a : α → ℝ ↦ softMinMax r (X' a)) (stdGaussianPi α) := by
      refine (hint_mmX.abs.add (integrable_const
        (max (Real.log (Fintype.card ι) / r) (Real.log (Fintype.card κ) / r)))).mono'
        (((continuous_const.mul ((continuous_softTotal r).log fun z ↦ (softTotal_pos r z).ne')).comp
          hX'_cont).aestronglyMeasurable) (ae_of_all _ fun a ↦ ?_)
      obtain ⟨hlo, hhi⟩ := softMinMax_bounds hr_pos (X' a)
      change mm (X' a) - Real.log (Fintype.card ι) / r ≤ softMinMax r (X' a) at hlo
      change softMinMax r (X' a) ≤ mm (X' a) + Real.log (Fintype.card κ) / r at hhi
      rw [Real.norm_eq_abs, abs_le]
      simp only [Pi.add_apply]
      have h1 := le_max_left (Real.log (Fintype.card ι) / r) (Real.log (Fintype.card κ) / r)
      have h2 := le_max_right (Real.log (Fintype.card ι) / r) (Real.log (Fintype.card κ) / r)
      constructor <;> linarith [neg_abs_le (mm (X' a)), le_abs_self (mm (X' a))]
    have hint_sY : Integrable (fun y : β → ℝ ↦ softMinMax r (Y' y)) (stdGaussianPi β) := by
      refine (hint_mmY.abs.add (integrable_const
        (max (Real.log (Fintype.card ι) / r) (Real.log (Fintype.card κ) / r)))).mono'
        (((continuous_const.mul ((continuous_softTotal r).log fun z ↦ (softTotal_pos r z).ne')).comp
          hY'_cont).aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
      obtain ⟨hlo, hhi⟩ := softMinMax_bounds hr_pos (Y' y)
      change mm (Y' y) - Real.log (Fintype.card ι) / r ≤ softMinMax r (Y' y) at hlo
      change softMinMax r (Y' y) ≤ mm (Y' y) + Real.log (Fintype.card κ) / r at hhi
      rw [Real.norm_eq_abs, abs_le]
      simp only [Pi.add_apply]
      have h1 := le_max_left (Real.log (Fintype.card ι) / r) (Real.log (Fintype.card κ) / r)
      have h2 := le_max_right (Real.log (Fintype.card ι) / r) (Real.log (Fintype.card κ) / r)
      constructor <;> linarith [neg_abs_le (mm (Y' y)), le_abs_self (mm (Y' y))]
    have hY_le : ∫ y, mm (Y' y) ∂(stdGaussianPi β) - Real.log (Fintype.card ι) / r ≤
        ∫ y, softMinMax r (Y' y) ∂(stdGaussianPi β) := by
      have h := integral_mono (hint_mmY.sub (integrable_const _)) hint_sY
        fun y ↦ (softMinMax_bounds hr_pos (Y' y)).1
      simpa [integral_sub hint_mmY (integrable_const _), integral_const, probReal_univ] using h
    have hX_le : ∫ a, softMinMax r (X' a) ∂(stdGaussianPi α) ≤
        ∫ a, mm (X' a) ∂(stdGaussianPi α) + Real.log (Fintype.card κ) / r := by
      have h := integral_mono hint_sX (hint_mmX.add (integrable_const _))
        fun a ↦ (softMinMax_bounds hr_pos (X' a)).2
      simpa [integral_add hint_mmX (integrable_const _), integral_const, probReal_univ] using h
    have hmid := hsoft_ineq r hr_pos
    have herr : Real.log (Fintype.card ι) / r + Real.log (Fintype.card κ) / r ≤ ε := by
      have heq : Real.log (Fintype.card ι) / r + Real.log (Fintype.card κ) / r =
          (Real.log (Fintype.card ι) + Real.log (Fintype.card κ)) / L * ε := by
        dsimp [r]; field_simp [hL_pos.ne', hε.ne']
      rw [heq]
      have hle1 : (Real.log (Fintype.card ι) + Real.log (Fintype.card κ)) / L ≤ 1 := by
        rw [div_le_one hL_pos]; dsimp [L]; linarith
      nlinarith
    linarith
  -- Split stdGaussianPi α = (stdGaussianPi (Fin m × Fin N)) × (gaussianReal 0 1)
  let eα : (α → ℝ) ≃ᵐ ((Fin m × Fin N → ℝ) × (Unit → ℝ)) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : α ↦ ℝ)
  have hmpα : MeasurePreserving eα (stdGaussianPi α)
      ((stdGaussianPi (Fin m × Fin N)).prod (stdGaussianPi Unit)) := by
    rw [stdGaussianPi_def, stdGaussianPi_def, stdGaussianPi_def]
    exact measurePreserving_sumPiEquivProdPi (fun _ : α ↦ gaussianReal 0 1)
  have hRHS_eq : ∫ a, mm (X' a) ∂(stdGaussianPi α) =
      ∫ G, Finset.univ.inf' Finset.univ_nonempty (fun i : ι ↦
        Finset.univ.sup' Finset.univ_nonempty (fun j : κ ↦
          ∑ s : Fin m, ∑ r : Fin N, G (s, r) * u j s * x i r))
        ∂(stdGaussianPi (Fin m × Fin N)) := by
    rw [← hmpα.symm.integral_comp' (g := fun a ↦ mm (X' a))]
    have hsplit : ∀ p : (Fin m × Fin N → ℝ) × (Unit → ℝ),
        mm (X' (eα.symm p)) =
          (Finset.univ.inf' Finset.univ_nonempty fun i : ι ↦
            Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦
              ∑ s : Fin m, ∑ r : Fin N, p.1 (s, r) * u j s * x i r) + p.2 () := by
      intro p
      have hXpt : ∀ i j, X' (eα.symm p) (i, j) =
          (∑ s : Fin m, ∑ r : Fin N, p.1 (s, r) * u j s * x i r) + p.2 () := by
        intro i j
        simp only [X', A, α, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Fintype.sum_unique, one_mul, Fintype.sum_prod_type]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        change u j s * x i r * p.1 (s, r) = p.1 (s, r) * u j s * x i r
        ring
      dsimp [mm]
      simp_rw [hXpt]
      have hsup_add : ∀ i : ι,
          (Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦
            (∑ s : Fin m, ∑ r : Fin N, p.1 (s, r) * u j s * x i r) + p.2 ()) =
          (Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦
            ∑ s : Fin m, ∑ r : Fin N, p.1 (s, r) * u j s * x i r) + p.2 () := fun i ↦ by
        refine le_antisymm ?_ ?_
        · exact Finset.sup'_le _ _ fun j _ ↦
            add_le_add_left (Finset.le_sup' (fun j' ↦
              ∑ s : Fin m, ∑ r : Fin N, p.1 (s, r) * u j' s * x i r) (Finset.mem_univ j)) _
        · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
            (fun j : κ ↦ ∑ s : Fin m, ∑ r : Fin N, p.1 (s, r) * u j s * x i r)
          rw [hj₀]
          exact Finset.le_sup' (fun j ↦
            (∑ s : Fin m, ∑ r : Fin N, p.1 (s, r) * u j s * x i r) + p.2 ()) (Finset.mem_univ j₀)
      simp_rw [hsup_add]
      refine le_antisymm ?_ ?_
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun i : ι ↦ Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦
            ∑ s : Fin m, ∑ r : Fin N, p.1 (s, r) * u j s * x i r)
        rw [hi₀]
        exact Finset.inf'_le (fun i ↦
          (Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦
            ∑ s : Fin m, ∑ r : Fin N, p.1 (s, r) * u j s * x i r) + p.2 ()) (Finset.mem_univ i₀)
      · exact Finset.le_inf' _ _ fun i _ ↦
          add_le_add_left (Finset.inf'_le (fun i' ↦
            Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦
              ∑ s : Fin m, ∑ r : Fin N, p.1 (s, r) * u j s * x i' r) (Finset.mem_univ i)) _
    simp_rw [hsplit]
    have hint1' : Integrable (fun G : Fin m × Fin N → ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty fun i : ι ↦
          Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦
            ∑ s : Fin m, ∑ r : Fin N, G (s, r) * u j s * x i r)
        (stdGaussianPi (Fin m × Fin N)) := by
      let fG : (Fin m × Fin N → ℝ) → (ι × κ → ℝ) :=
        fun G k ↦ ∑ s : Fin m, ∑ r : Fin N, G (s, r) * u k.2 s * x k.1 r
      have hfG_cont : Continuous fG := continuous_pi fun k ↦
        continuous_finsetSum _ fun s _ ↦ continuous_finsetSum _ fun r _ ↦
          ((continuous_apply (s, r)).mul continuous_const).mul continuous_const
      let C : ℝ := ∑ k : ι × κ, ∑ sr : Fin m × Fin N, |u k.2 sr.1 * x k.1 sr.2|
      refine ((integrable_sum_abs_stdGaussianPi (Fin m × Fin N)).const_mul C).mono'
        (hmm_cont.comp hfG_cont).aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
      rw [Real.norm_eq_abs]
      calc |mm (fG G)| ≤ ∑ k : ι × κ, |fG G k| := hmm_abs (fG G)
        _ ≤ ∑ k : ι × κ, ∑ sr : Fin m × Fin N, |u k.2 sr.1 * x k.1 sr.2| * |G sr| := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have heq : fG G k = ∑ sr : Fin m × Fin N, (u k.2 sr.1 * x k.1 sr.2) * G sr := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
            rw [heq]
            simpa [abs_mul] using Finset.abs_sum_le_sum_abs
              (fun sr : Fin m × Fin N ↦ (u k.2 sr.1 * x k.1 sr.2) * G sr) _
        _ ≤ ∑ k : ι × κ, ∑ sr : Fin m × Fin N,
              |u k.2 sr.1 * x k.1 sr.2| * (∑ sr' : Fin m × Fin N, |G sr'|) :=
            Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun sr _ ↦
              mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (f := fun sr' : Fin m × Fin N ↦ |G sr'|)
                  (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ sr)) (abs_nonneg _)
        _ = C * ∑ sr : Fin m × Fin N, |G sr| := by simp [C, Finset.sum_mul]
    have hint_unit : Integrable (fun q : Unit → ℝ ↦ q ()) (stdGaussianPi Unit) := by
      rw [stdGaussianPi_def]
      exact (measurePreserving_eval (fun _ : Unit ↦ gaussianReal 0 1) ())
        |>.integrable_comp_of_integrable
        ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl)
    have hmean_unit : ∫ q : Unit → ℝ, q () ∂(stdGaussianPi Unit) = 0 := by
      rw [stdGaussianPi_def]
      have hm := measurePreserving_eval (fun _ : Unit ↦ gaussianReal 0 1) ()
      have h : ∫ x, x ∂(Measure.map (Function.eval ())
          (Measure.pi fun _ : Unit ↦ gaussianReal 0 1)) = 0 := by
        rw [hm.map_eq]; exact integral_id_gaussianReal
      rw [integral_map hm.measurable.aemeasurable (hm.map_eq.symm ▸ aestronglyMeasurable_id)] at h
      exact h
    rw [integral_add (hint1'.comp_fst _) (hint_unit.comp_snd _),
      integral_prod _ (hint1'.comp_fst _), integral_prod_symm _ (hint_unit.comp_snd _)]
    simp [integral_const, probReal_univ, hmean_unit]
  -- Split stdGaussianPi β = (stdGaussianPi (Fin N)) × (stdGaussianPi (Fin m))
  let eβ : (β → ℝ) ≃ᵐ ((Fin N → ℝ) × (Fin m → ℝ)) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : β ↦ ℝ)
  have hmpβ : MeasurePreserving eβ (stdGaussianPi β)
      ((stdGaussianPi (Fin N)).prod (stdGaussianPi (Fin m))) := by
    rw [stdGaussianPi_def, stdGaussianPi_def, stdGaussianPi_def]
    exact measurePreserving_sumPiEquivProdPi (fun _ : β ↦ gaussianReal 0 1)
  have hLHS_eq : ∫ y, mm (Y' y) ∂(stdGaussianPi β) =
      (∫ h, Finset.univ.sup' Finset.univ_nonempty (fun j : κ ↦ ∑ s : Fin m, h s * u j s)
        ∂(stdGaussianPi (Fin m))) -
      (∫ g, Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ ∑ r : Fin N, g r * x i r)
        ∂(stdGaussianPi (Fin N))) := by
    rw [← hmpβ.symm.integral_comp' (g := fun y ↦ mm (Y' y))]
    have hsplit : ∀ p : (Fin N → ℝ) × (Fin m → ℝ),
        mm (Y' (eβ.symm p)) =
          (Finset.univ.inf' Finset.univ_nonempty fun i : ι ↦ ∑ r : Fin N, p.1 r * x i r) +
          (Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦ ∑ s : Fin m, p.2 s * u j s) := by
      intro p
      have hYpt : ∀ i j, Y' (eβ.symm p) (i, j) =
          (∑ r : Fin N, p.1 r * x i r) + (∑ s : Fin m, p.2 s * u j s) := by
        intro i j
        simp only [Y', B, β, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
        congr 1
        · refine Finset.sum_congr rfl fun r _ ↦ by change x i r * p.1 r = p.1 r * x i r; ring
        · refine Finset.sum_congr rfl fun s _ ↦ by change u j s * p.2 s = p.2 s * u j s; ring
      dsimp [mm]; simp_rw [hYpt]
      have hsup : ∀ i : ι,
          (Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦
            (∑ r : Fin N, p.1 r * x i r) + (∑ s : Fin m, p.2 s * u j s)) =
          (∑ r : Fin N, p.1 r * x i r) +
            (Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦ ∑ s : Fin m, p.2 s * u j s) := by
        intro i; refine le_antisymm ?_ ?_
        · exact Finset.sup'_le _ _ fun j _ ↦
            add_le_add_right (Finset.le_sup' (fun j' ↦ ∑ s : Fin m, p.2 s * u j' s)
              (Finset.mem_univ j)) _
        · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
            (fun j : κ ↦ ∑ s : Fin m, p.2 s * u j s)
          rw [hj₀]
          exact Finset.le_sup' (fun j ↦
            (∑ r : Fin N, p.1 r * x i r) + (∑ s : Fin m, p.2 s * u j s)) (Finset.mem_univ j₀)
      simp_rw [hsup]
      refine le_antisymm ?_ ?_
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun i : ι ↦ ∑ r : Fin N, p.1 r * x i r)
        rw [hi₀]
        exact Finset.inf'_le (fun i ↦
          (∑ r : Fin N, p.1 r * x i r) +
            (Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦ ∑ s : Fin m, p.2 s * u j s))
          (Finset.mem_univ i₀)
      · exact Finset.le_inf' _ _ fun i _ ↦
          add_le_add_left (Finset.inf'_le (fun i' ↦ ∑ r : Fin N, p.1 r * x i' r)
            (Finset.mem_univ i)) _
    simp_rw [hsplit]
    have hint_g : Integrable (fun g : Fin N → ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty fun i : ι ↦ ∑ r : Fin N, g r * x i r)
        (stdGaussianPi (Fin N)) := by
      let C : ℝ := ∑ i : ι, ∑ r : Fin N, |x i r|
      refine ((integrable_sum_abs_stdGaussianPi (Fin N)).const_mul C).mono'
        (continuous_finset_inf' Finset.univ Finset.univ_nonempty
          (fun i (g : Fin N → ℝ) ↦ ∑ r : Fin N, g r * x i r)
          (fun i _ ↦ continuous_finsetSum _ fun r _ ↦
            (continuous_apply r).mul continuous_const)).aestronglyMeasurable
        (ae_of_all _ fun g ↦ ?_)
      rw [Real.norm_eq_abs]
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun i : ι ↦ ∑ r : Fin N, g r * x i r)
      rw [hi₀]
      calc |∑ r : Fin N, g r * x i₀ r|
          ≤ ∑ r : Fin N, |x i₀ r| * |g r| := by
            simpa [abs_mul, mul_comm] using Finset.abs_sum_le_sum_abs (fun r ↦ g r * x i₀ r) _
        _ ≤ ∑ r : Fin N, |x i₀ r| * (∑ r' : Fin N, |g r'|) :=
            Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun r' : Fin N ↦ |g r'|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)) (abs_nonneg _)
        _ ≤ C * ∑ r' : Fin N, |g r'| := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (f := fun i : ι ↦ ∑ r : Fin N, |x i r|)
                (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀))
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hint_h : Integrable (fun h : Fin m → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦ ∑ s : Fin m, h s * u j s)
        (stdGaussianPi (Fin m)) := by
      let C : ℝ := ∑ j : κ, ∑ s : Fin m, |u j s|
      refine ((integrable_sum_abs_stdGaussianPi (Fin m)).const_mul C).mono'
        (continuous_finset_sup' Finset.univ Finset.univ_nonempty
          (fun j (h : Fin m → ℝ) ↦ ∑ s : Fin m, h s * u j s)
          (fun j _ ↦ continuous_finsetSum _ fun s _ ↦
            (continuous_apply s).mul continuous_const)).aestronglyMeasurable
        (ae_of_all _ fun h ↦ ?_)
      rw [Real.norm_eq_abs]
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j : κ ↦ ∑ s : Fin m, h s * u j s)
      rw [hj₀]
      calc |∑ s : Fin m, h s * u j₀ s|
          ≤ ∑ s : Fin m, |u j₀ s| * |h s| := by
            simpa [abs_mul, mul_comm] using Finset.abs_sum_le_sum_abs (fun s ↦ h s * u j₀ s) _
        _ ≤ ∑ s : Fin m, |u j₀ s| * (∑ s' : Fin m, |h s'|) :=
            Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun s' : Fin m ↦ |h s'|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)) (abs_nonneg _)
        _ ≤ C * ∑ s' : Fin m, |h s'| := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (f := fun j : κ ↦ ∑ s : Fin m, |u j s|)
                (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j₀))
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    rw [integral_add (hint_g.comp_fst _) (hint_h.comp_snd _),
      integral_prod _ (hint_g.comp_fst _), integral_prod_symm _ (hint_h.comp_snd _)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    -- Symmetry -g =ᵈ g turns ∫ inf_i ⟨g, x_i⟩ into -∫ sup_i ⟨g, x_i⟩
    have hneg_mp : MeasurePreserving (MeasurableEquiv.neg (Fin N → ℝ))
        (stdGaussianPi (Fin N)) (stdGaussianPi (Fin N)) := by
      have h1d : MeasurePreserving (fun t : ℝ ↦ -t) (gaussianReal 0 1) (gaussianReal 0 1) :=
        ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩
      rw [stdGaussianPi_def]
      exact measurePreserving_pi _ _ fun _ ↦ h1d
    have hsym : ∫ g, Finset.univ.inf' Finset.univ_nonempty (fun i : ι ↦ ∑ r : Fin N, g r * x i r)
          ∂(stdGaussianPi (Fin N)) =
        -(∫ g, Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ ∑ r : Fin N, g r * x i r)
          ∂(stdGaussianPi (Fin N))) := by
      rw [← hneg_mp.integral_comp' (g := fun g : Fin N → ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty fun i : ι ↦ ∑ r : Fin N, g r * x i r), ← integral_neg]
      congr 1; funext g
      have hpt : (fun i : ι ↦ ∑ r : Fin N, (-g) r * x i r) =
          fun i ↦ -(∑ r : Fin N, g r * x i r) := by
        funext i; simp [Pi.neg_apply, Finset.sum_neg_distrib]
      change (Finset.univ.inf' Finset.univ_nonempty fun i : ι ↦ ∑ r : Fin N, (-g) r * x i r) = _
      rw [hpt]
      refine le_antisymm ?_ ?_
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun i : ι ↦ ∑ r : Fin N, g r * x i r)
        rw [hi₀]
        exact Finset.inf'_le (fun i ↦ -(∑ r : Fin N, g r * x i r)) (Finset.mem_univ i₀)
      · exact Finset.le_inf' _ _ fun i _ ↦
          neg_le_neg (Finset.le_sup' (fun i' ↦ ∑ r : Fin N, g r * x i' r) (Finset.mem_univ i))
    linarith
  linarith

end GordonMinMax

end PaperLib.NormedSpace
