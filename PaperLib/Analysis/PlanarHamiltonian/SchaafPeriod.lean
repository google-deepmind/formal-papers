/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PlanarHamiltonian.ChiconePeriod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import PaperLib.Analysis.PlanarHamiltonian.SeparablePeriod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Schaaf's Monotonicity Criterion for Hamiltonian Period Functions

Reusable theory of Schaaf's fourth-order condition (Schaaf 1985, *J. Reine Angew. Math.* 363,
96–146) for strict monotonicity of the period function of a `C⁴` scalar Hamiltonian system
`(1 / 2) * (v') ^ 2 + W v = E` around a nondegenerate center `v₀`, proved via a direct
derivative-comparison bridge to Chicone's third-order criterion under standard Lean axioms.

## Main declarations

* **Schaaf's fourth-order invariant**: `ODE.schaafQuantity`, `ODE.schaafQuantity_def`,
  `ODE.schaafQuantity_apply`.
* **Schaaf-to-Chicone numerator bridge**: `ODE.chiconeNumerator_pos_of_schaaf_pos`,
  `ODE.chiconeNumerator_neg_of_schaaf_neg`.
* **Schaaf's period monotonicity theorems**: `ODE.schaaf_hasDerivAt_pos`,
  `ODE.schaaf_strictMonoOn`, `ODE.schaaf_hasDerivAt_neg`, `ODE.schaaf_strictAntiOn`,
  `ODE.schaaf_hasDerivAt_pos_shifted`, `ODE.schaaf_strictMonoOn_shifted`.
* **Non-vacuity and sharpness witnesses**: `ODE.schaaf_exponential_witness`,
  `ODE.schaaf_harmonic_zero_witness`, `ODE.schaaf_quartic_neg_witness`.

## References

* Michael Borinsky, Jury Radkovski, Suriyah Rajalingam Kannagi, *Tropical QFT and the
  sine-Gordon model*, arXiv:2610.12653 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology

namespace ODE

/-! ### Section 1: Schaaf's fourth-order invariant -/

/-- Schaaf's fourth-order quantity `5 * (W''' v) ^ 2 - 3 * W'' v * W'''' v`, whose sign on a
strictly convex potential well determines the sign of `chiconeNumerator`. -/
def schaafQuantity (W'' W''' W'''' : ℝ → ℝ) (v : ℝ) : ℝ :=
  5 * (W''' v) ^ 2 - 3 * W'' v * W'''' v

theorem schaafQuantity_def (W'' W''' W'''' : ℝ → ℝ) :
    schaafQuantity W'' W''' W'''' = fun v ↦ 5 * (W''' v) ^ 2 - 3 * W'' v * W'''' v := by
  rfl

@[simp, grind =]
theorem schaafQuantity_apply (W'' W''' W'''' : ℝ → ℝ) (v : ℝ) :
    schaafQuantity W'' W''' W'''' v = 5 * (W''' v) ^ 2 - 3 * W'' v * W'''' v := by
  rfl

/-! ### Section 2: Direct derivative-comparison bridge from Schaaf to Chicone -/

private lemma schaaf_well_signs {W W' W'' : ℝ → ℝ} {v_lo v_hi v₀ : ℝ}
    (hlo : v_lo < v₀) (hhi : v₀ < v_hi) (hW0 : W v₀ = 0) (hW'0 : W' v₀ = 0)
    (hW : ∀ u ∈ Ioo v_lo v_hi, HasDerivAt W (W' u) u)
    (hW' : ∀ u ∈ Ioo v_lo v_hi, HasDerivAt W' (W'' u) u)
    (hW''_pos : ∀ u ∈ Ioo v_lo v_hi, 0 < W'' u) :
    StrictMonoOn W' (Ioo v_lo v_hi) ∧
      (∀ u ∈ Ioo v_lo v₀, W' u < 0) ∧
      (∀ u ∈ Ioo v₀ v_hi, 0 < W' u) ∧
      (∀ u ∈ Ioo v_lo v_hi, u ≠ v₀ → 0 < W u) := by
  have hW'_mono : StrictMonoOn W' (Ioo v_lo v_hi) :=
    strictMonoOn_of_deriv_pos (convex_Ioo v_lo v_hi)
      (fun u hu ↦ (hW' u hu).continuousAt.continuousWithinAt)
      fun u hu ↦ by
        rw [interior_Ioo] at hu
        rw [(hW' u hu).deriv]
        exact hW''_pos u hu
  have hneg : ∀ u ∈ Ioo v_lo v₀, W' u < 0 := fun u hu ↦ by
    simpa [hW'0] using hW'_mono ⟨hu.1, hu.2.trans hhi⟩ ⟨hlo, hhi⟩ hu.2
  have hpos : ∀ u ∈ Ioo v₀ v_hi, 0 < W' u := fun u hu ↦ by
    simpa [hW'0] using hW'_mono ⟨hlo, hhi⟩ ⟨hlo.trans hu.1, hu.2⟩ hu.1
  have hW_cont : ContinuousOn W (Ioo v_lo v_hi) :=
    fun u hu ↦ (hW u hu).continuousAt.continuousWithinAt
  have hW_anti : StrictAntiOn W (Ioc v_lo v₀) :=
    strictAntiOn_of_deriv_neg (convex_Ioc v_lo v₀)
      (hW_cont.mono fun _ hu ↦ ⟨hu.1, hu.2.trans_lt hhi⟩) fun u hu ↦ by
        rw [interior_Ioc] at hu
        rw [(hW u ⟨hu.1, hu.2.trans hhi⟩).deriv]
        exact hneg u hu
  have hW_mono : StrictMonoOn W (Ico v₀ v_hi) :=
    strictMonoOn_of_deriv_pos (convex_Ico v₀ v_hi)
      (hW_cont.mono fun _ hu ↦ ⟨hlo.trans_le hu.1, hu.2⟩) fun u hu ↦ by
        rw [interior_Ico] at hu
        rw [(hW u ⟨hlo.trans hu.1, hu.2⟩).deriv]
        exact hpos u hu
  refine ⟨hW'_mono, hneg, hpos, fun u hu hne ↦ ?_⟩
  rw [← hW0]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hW_anti ⟨hu.1, hlt.le⟩ ⟨hlo, le_rfl⟩ hlt
  · exact hW_mono ⟨le_rfl, hhi⟩ ⟨hgt.le, hu.2⟩ hgt

private lemma hasDerivAt_schaafRatio {W'' W''' W'''' : ℝ → ℝ} {b u : ℝ}
    (hW'' : HasDerivAt W'' (W''' u) u) (hW''' : HasDerivAt W''' (W'''' u) u)
    (hpos : 0 < W'' u) :
    HasDerivAt (fun t ↦ b - W''' t * (W'' t) ^ (-5 / 3 : ℝ) / 3)
      ((W'' u) ^ (-8 / 3 : ℝ) / 9 * schaafQuantity W'' W''' W'''' u) u := by
  have hp : HasDerivAt (fun t ↦ (W'' t) ^ (-5 / 3 : ℝ))
      ((-5 / 3 : ℝ) * (W'' u) ^ (-5 / 3 - 1 : ℝ) * W''' u) u :=
    (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).comp u hW''
  have hmul : HasDerivAt (fun t ↦ W''' t * (W'' t) ^ (-5 / 3 : ℝ))
      (W'''' u * (W'' u) ^ (-5 / 3 : ℝ) +
        W''' u * ((-5 / 3 : ℝ) * (W'' u) ^ (-5 / 3 - 1 : ℝ) * W''' u)) u :=
    hW'''.fun_mul hp
  refine ((hasDerivAt_const u b).fun_sub (hmul.div_const 3)).congr_deriv ?_
  have hpow : (W'' u) ^ (-5 / 3 : ℝ) = W'' u * (W'' u) ^ (-8 / 3 : ℝ) := by
    calc (W'' u) ^ (-5 / 3 : ℝ)
        = (W'' u) ^ ((1 : ℝ) + (-8 / 3 : ℝ)) := by norm_num
      _ = (W'' u) ^ (1 : ℝ) * (W'' u) ^ (-8 / 3 : ℝ) := Real.rpow_add hpos 1 (-8 / 3)
      _ = W'' u * (W'' u) ^ (-8 / 3 : ℝ) := by rw [Real.rpow_one]
  have hsub : (-5 / 3 - 1 : ℝ) = -8 / 3 := by norm_num
  rw [hsub, hpow, schaafQuantity_apply]
  ring

private lemma hasDerivAt_schaafGap {W' W'' W''' : ℝ → ℝ} {a b u : ℝ}
    (hW' : HasDerivAt W' (W'' u) u) (hW'' : HasDerivAt W'' (W''' u) u) (hpos : 0 < W'' u) :
    HasDerivAt (fun t ↦ a + b * W' t - (W'' t) ^ (1 / 3 : ℝ))
      ((b - W''' u * (W'' u) ^ (-5 / 3 : ℝ) / 3) * W'' u) u := by
  have hL : HasDerivAt (fun t ↦ a + b * W' t) (b * W'' u) u :=
    (hW'.const_mul b).const_add a
  have hr : HasDerivAt (fun t ↦ (W'' t) ^ (1 / 3 : ℝ))
      ((1 / 3 : ℝ) * (W'' u) ^ (1 / 3 - 1 : ℝ) * W''' u) u :=
    (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).comp u hW''
  refine (hL.fun_sub hr).congr_deriv ?_
  have hpow : (W'' u) ^ (1 / 3 - 1 : ℝ) = (W'' u) ^ (-5 / 3 : ℝ) * W'' u := by
    calc (W'' u) ^ (1 / 3 - 1 : ℝ)
        = (W'' u) ^ ((-5 / 3 : ℝ) + (1 : ℝ)) := by norm_num
      _ = (W'' u) ^ (-5 / 3 : ℝ) * (W'' u) ^ (1 : ℝ) := Real.rpow_add hpos (-5 / 3) 1
      _ = (W'' u) ^ (-5 / 3 : ℝ) * W'' u := by rw [Real.rpow_one]
  rw [hpow]
  ring

private lemma hasDerivAt_schaafCompare {W W' W'' : ℝ → ℝ} {a b u : ℝ}
    (hW : HasDerivAt W (W' u) u) (hW' : HasDerivAt W' (W'' u) u)
    (ha : a ≠ 0) (hL : a + b * W' u ≠ 0) :
    HasDerivAt (fun t ↦ W t - (W' t) ^ 2 / (2 * a * (a + b * W' t) ^ 2))
      (W' u * ((a + b * W' u) ^ 3 - W'' u) / (a + b * W' u) ^ 3) u := by
  have hL_d : HasDerivAt (fun t ↦ a + b * W' t) (b * W'' u) u :=
    (hW'.const_mul b).const_add a
  have hnum : HasDerivAt (fun t ↦ (W' t) ^ 2) (2 * W' u * W'' u) u := by
    simpa using hW'.fun_pow 2
  have hden : HasDerivAt (fun t ↦ 2 * a * (a + b * W' t) ^ 2)
      (4 * a * (a + b * W' u) * (b * W'' u)) u :=
    ((hL_d.fun_pow 2).const_mul (2 * a)).congr_deriv (by ring)
  have hden_ne : 2 * a * (a + b * W' u) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero ha) (pow_ne_zero 2 hL)
  refine (hW.fun_sub (hnum.fun_div hden hden_ne)).congr_deriv ?_
  set L : ℝ := a + b * W' u
  have hfac : (2 * W' u * W'' u * (2 * a * L ^ 2) - W' u ^ 2 * (4 * a * L * (b * W'' u))) /
      (2 * a * L ^ 2) ^ 2 = (4 * a ^ 2 * L * (W' u * W'' u)) / (4 * a ^ 2 * L * L ^ 3) := by
    congr 1 <;> [dsimp only [L]; skip] <;> ring
  have hcancel : 4 * a ^ 2 * L ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha)) hL
  rw [hfac, mul_div_mul_left _ _ hcancel, sub_div' (pow_ne_zero 3 hL)]
  ring

private lemma rpow_one_third_cube {x : ℝ} (hx : 0 ≤ x) :
    ((x ^ (1 / 3 : ℝ)) ^ 3) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma chiconeNumerator_eq_mul_schaafDefect {W W' W'' W''' : ℝ → ℝ} {v : ℝ}
    (hpos : 0 < W'' v) :
    chiconeNumerator W W' W'' W''' v =
      3 * W'' v * (2 * ((W'' v) ^ (1 / 3 : ℝ) -
        W''' v * (W'' v) ^ (-5 / 3 : ℝ) / 3 * W' v) *
        ((W'' v) ^ (1 / 3 : ℝ)) ^ 2 * W v - (W' v) ^ 2) := by
  have hrpow3 : ((W'' v) ^ (1 / 3 : ℝ)) ^ 3 = W'' v := rpow_one_third_cube hpos.le
  have hrpow_inv : ((W'' v) ^ (1 / 3 : ℝ)) ^ 2 * (W'' v) ^ (-5 / 3 : ℝ) = (W'' v)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
    norm_num [Real.rpow_neg_one]
  rw [chiconeNumerator_apply]
  calc 6 * W v * (W'' v) ^ 2 - 3 * (W' v) ^ 2 * W'' v - 2 * W v * W' v * W''' v
      = 6 * W v * W'' v * ((W'' v) ^ (1 / 3 : ℝ)) ^ 3 - 3 * (W' v) ^ 2 * W'' v -
          2 * W v * W' v * W''' v * (W'' v * (W'' v)⁻¹) := by
        rw [hrpow3, mul_inv_cancel₀ hpos.ne', mul_one]; ring
    _ = 6 * W v * W'' v * ((W'' v) ^ (1 / 3 : ℝ)) ^ 3 - 3 * (W' v) ^ 2 * W'' v -
          2 * W v * W' v * W''' v *
            (W'' v * (((W'' v) ^ (1 / 3 : ℝ)) ^ 2 * (W'' v) ^ (-5 / 3 : ℝ))) := by
        rw [hrpow_inv]
    _ = _ := by ring

private lemma schaaf_gap_signed {W' W'' W''' W'''' : ℝ → ℝ} {v_lo v_hi v s : ℝ}
    (hv : v ∈ Ioo v_lo v_hi)
    (hW' : ∀ u ∈ Ioo v_lo v_hi, HasDerivAt W' (W'' u) u)
    (hW'' : ∀ u ∈ Ioo v_lo v_hi, HasDerivAt W'' (W''' u) u)
    (hW''' : ∀ u ∈ Ioo v_lo v_hi, HasDerivAt W''' (W'''' u) u)
    (hW''_pos : ∀ u ∈ Ioo v_lo v_hi, 0 < W'' u)
    (hschaaf : ∀ u ∈ Ioo v_lo v_hi, 0 < s * schaafQuantity W'' W''' W'''' u) :
    let b : ℝ := W''' v * (W'' v) ^ (-5 / 3 : ℝ) / 3
    let a : ℝ := (W'' v) ^ (1 / 3 : ℝ) - b * W' v
    ∀ u ∈ Ioo v_lo v_hi, u ≠ v → 0 < s * (a + b * W' u - (W'' u) ^ (1 / 3 : ℝ)) := by
  intro b a u hu huv
  let f : ℝ → ℝ := fun t ↦ s * (b - W''' t * (W'' t) ^ (-5 / 3 : ℝ) / 3)
  let δ : ℝ → ℝ := fun t ↦ s * (a + b * W' t - (W'' t) ^ (1 / 3 : ℝ))
  have hf_d : ∀ t ∈ Ioo v_lo v_hi,
      HasDerivAt f ((W'' t) ^ (-8 / 3 : ℝ) / 9 * (s * schaafQuantity W'' W''' W'''' t)) t :=
    fun t ht ↦ ((hasDerivAt_schaafRatio (hW'' t ht) (hW''' t ht)
      (hW''_pos t ht)).const_mul s).congr_deriv (by ring)
  have hf_mono : StrictMonoOn f (Ioo v_lo v_hi) :=
    strictMonoOn_of_deriv_pos (convex_Ioo v_lo v_hi)
      (fun t ht ↦ (hf_d t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
        rw [interior_Ioo] at ht
        rw [(hf_d t ht).deriv]
        exact mul_pos (div_pos (Real.rpow_pos_of_pos (hW''_pos t ht) _) (by norm_num))
          (hschaaf t ht)
  have hfv : f v = 0 := by dsimp only [f, b]; ring
  have hδ_d : ∀ t ∈ Ioo v_lo v_hi, HasDerivAt δ (f t * W'' t) t := fun t ht ↦
    ((hasDerivAt_schaafGap (hW' t ht) (hW'' t ht) (hW''_pos t ht)).const_mul s).congr_deriv
      (by dsimp only [f]; ring)
  have hδ_cont : ContinuousOn δ (Ioo v_lo v_hi) :=
    fun t ht ↦ (hδ_d t ht).continuousAt.continuousWithinAt
  have hδ_anti : StrictAntiOn δ (Ioc v_lo v) :=
    strictAntiOn_of_deriv_neg (convex_Ioc v_lo v)
      (hδ_cont.mono fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hv.2⟩) fun t ht ↦ by
        rw [interior_Ioc] at ht
        have ht_m : t ∈ Ioo v_lo v_hi := ⟨ht.1, ht.2.trans hv.2⟩
        rw [(hδ_d t ht_m).deriv]
        exact mul_neg_of_neg_of_pos (by simpa [hfv] using hf_mono ht_m hv ht.2) (hW''_pos t ht_m)
  have hδ_mono : StrictMonoOn δ (Ico v v_hi) :=
    strictMonoOn_of_deriv_pos (convex_Ico v v_hi)
      (hδ_cont.mono fun _ ht ↦ ⟨hv.1.trans_le ht.1, ht.2⟩) fun t ht ↦ by
        rw [interior_Ico] at ht
        have ht_m : t ∈ Ioo v_lo v_hi := ⟨hv.1.trans ht.1, ht.2⟩
        rw [(hδ_d t ht_m).deriv]
        exact mul_pos (by simpa [hfv] using hf_mono hv ht_m ht.1) (hW''_pos t ht_m)
  have hδv : δ v = 0 := by dsimp only [δ, a]; ring
  rw [← hδv]
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact hδ_anti ⟨hu.1, hlt.le⟩ ⟨hv.1, le_rfl⟩ hlt
  · exact hδ_mono ⟨le_rfl, hv.2⟩ ⟨hgt.le, hu.2⟩ hgt

private lemma schaaf_defect_signed {W W' W'' W''' : ℝ → ℝ} {v_lo v_hi v₀ v s : ℝ}
    (hlo : v_lo < v₀) (hhi : v₀ < v_hi) (hW0 : W v₀ = 0) (hW'0 : W' v₀ = 0)
    (hW : ∀ u ∈ Ioo v_lo v_hi, HasDerivAt W (W' u) u)
    (hW' : ∀ u ∈ Ioo v_lo v_hi, HasDerivAt W' (W'' u) u)
    (hneg : ∀ u ∈ Ioo v_lo v₀, W' u < 0) (hpos : ∀ u ∈ Ioo v₀ v_hi, 0 < W' u)
    (hW''_pos : 0 < W'' v) (hv : v ∈ Ioo v_lo v_hi) (hne : v ≠ v₀)
    (ha_pos : 0 < (W'' v) ^ (1 / 3 : ℝ) - W''' v * (W'' v) ^ (-5 / 3 : ℝ) / 3 * W' v)
    (hL_pos : ∀ u, (v₀ ≤ u ∧ u ≤ v) ∨ (v ≤ u ∧ u ≤ v₀) →
      0 < (W'' v) ^ (1 / 3 : ℝ) - W''' v * (W'' v) ^ (-5 / 3 : ℝ) / 3 * W' v +
        W''' v * (W'' v) ^ (-5 / 3 : ℝ) / 3 * W' u)
    (hgap : ∀ u, (v₀ < u ∧ u < v) ∨ (v < u ∧ u < v₀) →
      0 < s * (((W'' v) ^ (1 / 3 : ℝ) - W''' v * (W'' v) ^ (-5 / 3 : ℝ) / 3 * W' v +
        W''' v * (W'' v) ^ (-5 / 3 : ℝ) / 3 * W' u) ^ 3 - W'' u)) :
    0 < s * chiconeNumerator W W' W'' W''' v := by
  let b : ℝ := W''' v * (W'' v) ^ (-5 / 3 : ℝ) / 3
  let a : ℝ := (W'' v) ^ (1 / 3 : ℝ) - b * W' v
  let L : ℝ → ℝ := fun u ↦ a + b * W' u
  let H : ℝ → ℝ := fun u ↦ s * (W u - (W' u) ^ 2 / (2 * a * (L u) ^ 2))
  have hHv0 : H v₀ = 0 := by simp [H, hW0, hW'0]
  have hHv_pos : 0 < H v := by
    rw [← hHv0]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : Icc v v₀ ⊆ Ioo v_lo v_hi :=
        fun u hu ↦ ⟨hv.1.trans_le hu.1, hu.2.trans_lt hhi⟩
      have hH_d : ∀ u ∈ Icc v v₀,
          HasDerivAt H (W' u * (s * (L u ^ 3 - W'' u)) / L u ^ 3) u := fun u hu ↦
        ((hasDerivAt_schaafCompare (hW u (hsub hu)) (hW' u (hsub hu)) ha_pos.ne'
          (hL_pos u (Or.inr hu)).ne').const_mul s).congr_deriv (by ring)
      have hH_anti : StrictAntiOn H (Icc v v₀) :=
        strictAntiOn_of_deriv_neg (convex_Icc v v₀)
          (fun u hu ↦ (hH_d u hu).continuousAt.continuousWithinAt) fun u hu ↦ by
            rw [interior_Icc] at hu
            have hu_m := hsub (Ioo_subset_Icc_self hu)
            rw [(hH_d u (Ioo_subset_Icc_self hu)).deriv]
            exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (hneg u ⟨hu_m.1, hu.2⟩)
              (hgap u (Or.inr hu))) (pow_pos (hL_pos u (Or.inr (Ioo_subset_Icc_self hu))) 3)
      exact hH_anti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
    · have hsub : Icc v₀ v ⊆ Ioo v_lo v_hi :=
        fun u hu ↦ ⟨hlo.trans_le hu.1, hu.2.trans_lt hv.2⟩
      have hH_d : ∀ u ∈ Icc v₀ v,
          HasDerivAt H (W' u * (s * (L u ^ 3 - W'' u)) / L u ^ 3) u := fun u hu ↦
        ((hasDerivAt_schaafCompare (hW u (hsub hu)) (hW' u (hsub hu)) ha_pos.ne'
          (hL_pos u (Or.inl hu)).ne').const_mul s).congr_deriv (by ring)
      have hH_mono : StrictMonoOn H (Icc v₀ v) :=
        strictMonoOn_of_deriv_pos (convex_Icc v₀ v)
          (fun u hu ↦ (hH_d u hu).continuousAt.continuousWithinAt) fun u hu ↦ by
            rw [interior_Icc] at hu
            have hu_m := hsub (Ioo_subset_Icc_self hu)
            rw [(hH_d u (Ioo_subset_Icc_self hu)).deriv]
            exact div_pos (mul_pos (hpos u ⟨hu.1, hu_m.2⟩) (hgap u (Or.inl hu)))
              (pow_pos (hL_pos u (Or.inl (Ioo_subset_Icc_self hu))) 3)
      exact hH_mono ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt
  have hden_pos : 0 < 2 * a * ((W'' v) ^ (1 / 3 : ℝ)) ^ 2 :=
    mul_pos (mul_pos two_pos ha_pos) (sq_pos_of_pos (Real.rpow_pos_of_pos hW''_pos _))
  have hLv : L v = (W'' v) ^ (1 / 3 : ℝ) := by dsimp only [L, a]; ring
  have hdef : 0 < s * (2 * a * ((W'' v) ^ (1 / 3 : ℝ)) ^ 2 * W v - (W' v) ^ 2) := by
    have hmul := mul_pos hden_pos hHv_pos
    have hid : 2 * a * ((W'' v) ^ (1 / 3 : ℝ)) ^ 2 * H v =
        s * (2 * a * ((W'' v) ^ (1 / 3 : ℝ)) ^ 2 * W v - (W' v) ^ 2) := by
      dsimp only [H]
      rw [hLv, mul_left_comm _ s, mul_sub, mul_div_cancel₀ _ hden_pos.ne']
    rwa [hid] at hmul
  rw [chiconeNumerator_eq_mul_schaafDefect hW''_pos, mul_left_comm]
  exact mul_pos (mul_pos (by norm_num) hW''_pos) hdef

/-- **Core Schaaf-to-Chicone Bridge (Positive Sign)**: if `0 < W''` and `0 < schaafQuantity`
everywhere on `(v_lo, v_hi)` around a critical point `W v₀ = 0`, `W' v₀ = 0`, then
`0 < chiconeNumerator W W' W'' W''' v` for all `v ∈ (v_lo, v_hi) \ {v₀}`. -/
theorem chiconeNumerator_pos_of_schaaf_pos {W W' W'' W''' W'''' : ℝ → ℝ}
    {v_lo v_hi v₀ v : ℝ}
    (hlo : v_lo < v₀) (hhi : v₀ < v_hi)
    (hW0 : W v₀ = 0) (hW'0 : W' v₀ = 0)
    (hW : ∀ u ∈ Ioo v_lo v_hi, HasDerivAt W (W' u) u)
    (hW' : ∀ u ∈ Ioo v_lo v_hi, HasDerivAt W' (W'' u) u)
    (hW'' : ∀ u ∈ Ioo v_lo v_hi, HasDerivAt W'' (W''' u) u)
    (hW''' : ∀ u ∈ Ioo v_lo v_hi, HasDerivAt W''' (W'''' u) u)
    (hW''_pos : ∀ u ∈ Ioo v_lo v_hi, 0 < W'' u)
    (hschaaf : ∀ u ∈ Ioo v_lo v_hi, 0 < schaafQuantity W'' W''' W'''' u)
    (hv : v ∈ Ioo v_lo v_hi) (hne : v ≠ v₀) :
    0 < chiconeNumerator W W' W'' W''' v := by
  obtain ⟨_, hneg, hpos, _⟩ := schaaf_well_signs hlo hhi hW0 hW'0 hW hW' hW''_pos
  have hgap := schaaf_gap_signed (s := 1) hv hW' hW'' hW''' hW''_pos
    (fun u hu ↦ by simpa only [one_mul] using hschaaf u hu)
  let b : ℝ := W''' v * (W'' v) ^ (-5 / 3 : ℝ) / 3
  let a : ℝ := (W'' v) ^ (1 / 3 : ℝ) - b * W' v
  have hrpow_lt : ∀ u ∈ Ioo v_lo v_hi, u ≠ v → (W'' u) ^ (1 / 3 : ℝ) < a + b * W' u :=
    fun u hu huv ↦ by have h := hgap u hu huv; rw [one_mul] at h; dsimp only [a, b]; linarith
  have ha_pos : 0 < a := by
    have h0 := hrpow_lt v₀ ⟨hlo, hhi⟩ hne.symm
    rw [hW'0, mul_zero, add_zero] at h0
    exact (Real.rpow_pos_of_pos (hW''_pos v₀ ⟨hlo, hhi⟩) _).trans h0
  have hL_pos : ∀ u ∈ Ioo v_lo v_hi, 0 < a + b * W' u := fun u hu ↦ by
    rcases eq_or_ne u v with rfl | huv
    · rw [show a + b * W' u = (W'' u) ^ (1 / 3 : ℝ) by dsimp only [a]; ring]
      exact Real.rpow_pos_of_pos (hW''_pos u hu) _
    · exact (Real.rpow_pos_of_pos (hW''_pos u hu) _).trans (hrpow_lt u hu huv)
  have hmem_seg : ∀ {u}, (v₀ ≤ u ∧ u ≤ v) ∨ (v ≤ u ∧ u ≤ v₀) → u ∈ Ioo v_lo v_hi :=
    fun {u} h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨hlo.trans_le h1, h2.trans_lt hv.2⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨hv.1.trans_le h1, h2.trans_lt hhi⟩)
  simpa using schaaf_defect_signed (s := 1) hlo hhi hW0 hW'0 hW hW' hneg hpos
    (hW''_pos v hv) hv hne ha_pos (fun u hu ↦ hL_pos u (hmem_seg hu))
    fun u hu ↦ by
      have hu_m : u ∈ Ioo v_lo v_hi := hmem_seg (hu.elim (fun h ↦ Or.inl ⟨h.1.le, h.2.le⟩)
        (fun h ↦ Or.inr ⟨h.1.le, h.2.le⟩))
      have huv : u ≠ v := hu.elim (fun h ↦ h.2.ne) (fun h ↦ h.1.ne')
      have hr0 : 0 ≤ (W'' u) ^ (1 / 3 : ℝ) := (Real.rpow_pos_of_pos (hW''_pos u hu_m) _).le
      have h3 : W'' u < (a + b * W' u) ^ 3 := calc
        W'' u = ((W'' u) ^ (1 / 3 : ℝ)) ^ 3 := (rpow_one_third_cube (hW''_pos u hu_m).le).symm
        _ < (a + b * W' u) ^ 3 := pow_lt_pow_left₀ (hrpow_lt u hu_m huv) hr0 (by positivity)
      dsimp only [a, b] at h3; linarith

/-- **Core Schaaf-to-Chicone Bridge (Negative Sign)**: if `0 < W''` and `schaafQuantity < 0`
everywhere on `(v_lo, v_hi)` around a critical point `W v₀ = 0`, `W' v₀ = 0`, then
`chiconeNumerator W W' W'' W''' v < 0` for all `v ∈ (v_lo, v_hi) \ {v₀}`. -/
theorem chiconeNumerator_neg_of_schaaf_neg {W W' W'' W''' W'''' : ℝ → ℝ}
    {v_lo v_hi v₀ v : ℝ}
    (hlo : v_lo < v₀) (hhi : v₀ < v_hi)
    (hW0 : W v₀ = 0) (hW'0 : W' v₀ = 0)
    (hW : ∀ u ∈ Ioo v_lo v_hi, HasDerivAt W (W' u) u)
    (hW' : ∀ u ∈ Ioo v_lo v_hi, HasDerivAt W' (W'' u) u)
    (hW'' : ∀ u ∈ Ioo v_lo v_hi, HasDerivAt W'' (W''' u) u)
    (hW''' : ∀ u ∈ Ioo v_lo v_hi, HasDerivAt W''' (W'''' u) u)
    (hW''_pos : ∀ u ∈ Ioo v_lo v_hi, 0 < W'' u)
    (hschaaf : ∀ u ∈ Ioo v_lo v_hi, schaafQuantity W'' W''' W'''' u < 0)
    (hv : v ∈ Ioo v_lo v_hi) (hne : v ≠ v₀) :
    chiconeNumerator W W' W'' W''' v < 0 := by
  obtain ⟨hW'_mono, hneg, hpos, hW_pos⟩ := schaaf_well_signs hlo hhi hW0 hW'0 hW hW' hW''_pos
  let b : ℝ := W''' v * (W'' v) ^ (-5 / 3 : ℝ) / 3
  let a : ℝ := (W'' v) ^ (1 / 3 : ℝ) - b * W' v
  rcases le_or_gt a 0 with ha_le | ha_pos
  · have hW'v_ne : W' v ≠ 0 :=
      (lt_or_gt_of_ne hne).elim (fun h ↦ (hneg v ⟨hv.1, h⟩).ne) (fun h ↦ (hpos v ⟨h, hv.2⟩).ne')
    have h1 : 2 * a * ((W'' v) ^ (1 / 3 : ℝ)) ^ 2 * W v ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos two_pos.le ha_le)
          (sq_nonneg _))
        (hW_pos v hv hne).le
    rw [chiconeNumerator_eq_mul_schaafDefect (hW''_pos v hv)]
    dsimp only [a, b] at h1
    exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (hW''_pos v hv))
      (by linarith [sq_pos_of_ne_zero hW'v_ne])
  · have hgap := schaaf_gap_signed (s := -1) hv hW' hW'' hW''' hW''_pos
      (fun u hu ↦ by simpa using neg_pos.mpr (hschaaf u hu))
    have hlt_rpow : ∀ u ∈ Ioo v_lo v_hi, u ≠ v → a + b * W' u < (W'' u) ^ (1 / 3 : ℝ) :=
      fun u hu huv ↦ by have h := hgap u hu huv; rw [neg_one_mul] at h; dsimp only [a, b]; linarith
    have hmem_seg : ∀ {u}, (v₀ ≤ u ∧ u ≤ v) ∨ (v ≤ u ∧ u ≤ v₀) → u ∈ Ioo v_lo v_hi :=
      fun {u} h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨hlo.trans_le h1, h2.trans_lt hv.2⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨hv.1.trans_le h1, h2.trans_lt hhi⟩)
    have hLv_pos : 0 < (W'' v) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (hW''_pos v hv) _
    have hL_pos : ∀ u, (v₀ ≤ u ∧ u ≤ v) ∨ (v ≤ u ∧ u ≤ v₀) → 0 < a + b * W' u := fun u hu ↦ by
      have hu_m := hmem_seg hu
      have hLeq : a + b * W' u = (W'' v) ^ (1 / 3 : ℝ) + b * (W' u - W' v) := by
        dsimp only [a]; ring
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hw1 : 0 ≤ W' u := by rw [← hW'0]; exact hW'_mono.monotoneOn ⟨hlo, hhi⟩ hu_m h1
        have hw2 : W' u - W' v ≤ 0 := sub_nonpos.mpr (hW'_mono.monotoneOn hu_m hv h2)
        rcases le_total 0 b with hb | hb
        · linarith [mul_nonneg hb hw1]
        · linarith [mul_nonneg_of_nonpos_of_nonpos hb hw2]
      · have hw1 : W' u ≤ 0 := by rw [← hW'0]; exact hW'_mono.monotoneOn hu_m ⟨hlo, hhi⟩ h2
        have hw2 : 0 ≤ W' u - W' v := sub_nonneg.mpr (hW'_mono.monotoneOn hv hu_m h1)
        rcases le_total 0 b with hb | hb
        · linarith [mul_nonneg hb hw2]
        · linarith [mul_nonneg_of_nonpos_of_nonpos hb hw1]
    have hres := schaaf_defect_signed (s := -1) hlo hhi hW0 hW'0 hW hW' hneg hpos
      (hW''_pos v hv) hv hne ha_pos hL_pos fun u hu ↦ by
        have hu_seg : (v₀ ≤ u ∧ u ≤ v) ∨ (v ≤ u ∧ u ≤ v₀) :=
          hu.elim (fun h ↦ Or.inl ⟨h.1.le, h.2.le⟩) (fun h ↦ Or.inr ⟨h.1.le, h.2.le⟩)
        have hu_m := hmem_seg hu_seg
        have huv : u ≠ v := hu.elim (fun h ↦ h.2.ne) (fun h ↦ h.1.ne')
        have h3 : (a + b * W' u) ^ 3 < W'' u := calc
          (a + b * W' u) ^ 3 < ((W'' u) ^ (1 / 3 : ℝ)) ^ 3 :=
            pow_lt_pow_left₀ (hlt_rpow u hu_m huv) (hL_pos u hu_seg).le (by positivity)
          _ = W'' u := rpow_one_third_cube (hW''_pos u hu_m).le
        dsimp only [a, b] at h3; linarith
    linarith

/-! ### Section 3: Schaaf's period monotonicity theorems -/

/-- **Schaaf's Period Monotonicity Criterion (Positive Derivative Form)**:
If `0 < W'' v` and `0 < schaafQuantity W'' W''' W'''' v` for all `v ∈ (v_lo, v_hi)`, then at
every `E ∈ (0, E_max)` the Hamiltonian period function has strictly positive derivative
`chiconePeriodDeriv > 0`. -/
theorem schaaf_hasDerivAt_pos {W W' W'' W''' W'''' : ℝ → ℝ} {v_lo v_hi v₀ E_max : ℝ}
    (hw : IsHamiltonianWell W W' W'' W''' v_lo v_hi v₀ E_max)
    (hW''' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt W''' (W'''' v) v)
    (hW''_pos : ∀ v ∈ Ioo v_lo v_hi, 0 < W'' v)
    (hschaaf : ∀ v ∈ Ioo v_lo v_hi, 0 < schaafQuantity W'' W''' W'''' v)
    {E : ℝ} (hE : E ∈ Ioo 0 E_max) :
    HasDerivAt (fun E' ↦ hamiltonianPeriod W E' (chiconeInv W v_lo v_hi v₀ (-Real.sqrt E'))
        (chiconeInv W v_lo v_hi v₀ (Real.sqrt E')))
      (chiconePeriodDeriv W W' W'' W''' v_lo v_hi v₀ E) E ∧
      0 < chiconePeriodDeriv W W' W'' W''' v_lo v_hi v₀ E :=
  chicone_hasDerivAt_pos hw
    (fun _ hv hne ↦ chiconeNumerator_pos_of_schaaf_pos hw.v_lo_lt hw.v₀_lt hw.pot_center
      hw.deriv1_center hw.hasDerivAt_pot hw.hasDerivAt_deriv1 hw.hasDerivAt_deriv2 hW'''
      hW''_pos hschaaf hv hne)
    hE

/-- **Schaaf's Period Monotonicity Criterion (Strict Monotonicity Form)**:
If `0 < W'' v` and `0 < schaafQuantity W'' W''' W'''' v` for all `v ∈ (v_lo, v_hi)`, then the
Hamiltonian period function is strictly increasing on `(0, E_max)`. -/
theorem schaaf_strictMonoOn {W W' W'' W''' W'''' : ℝ → ℝ} {v_lo v_hi v₀ E_max : ℝ}
    (hw : IsHamiltonianWell W W' W'' W''' v_lo v_hi v₀ E_max)
    (hW''' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt W''' (W'''' v) v)
    (hW''_pos : ∀ v ∈ Ioo v_lo v_hi, 0 < W'' v)
    (hschaaf : ∀ v ∈ Ioo v_lo v_hi, 0 < schaafQuantity W'' W''' W'''' v) :
    StrictMonoOn (fun E ↦ hamiltonianPeriod W E (chiconeInv W v_lo v_hi v₀ (-Real.sqrt E))
        (chiconeInv W v_lo v_hi v₀ (Real.sqrt E))) (Ioo 0 E_max) :=
  chicone_strictMonoOn hw fun _ hv hne ↦
    chiconeNumerator_pos_of_schaaf_pos hw.v_lo_lt hw.v₀_lt hw.pot_center hw.deriv1_center
      hw.hasDerivAt_pot hw.hasDerivAt_deriv1 hw.hasDerivAt_deriv2 hW''' hW''_pos hschaaf hv hne

/-- **Schaaf's Period Monotonicity Criterion (Negative Derivative Form)**:
If `0 < W'' v` and `schaafQuantity W'' W''' W'''' v < 0` for all `v ∈ (v_lo, v_hi)`, then at
every `E ∈ (0, E_max)` the Hamiltonian period function has strictly negative derivative
`chiconePeriodDeriv < 0`. -/
theorem schaaf_hasDerivAt_neg {W W' W'' W''' W'''' : ℝ → ℝ} {v_lo v_hi v₀ E_max : ℝ}
    (hw : IsHamiltonianWell W W' W'' W''' v_lo v_hi v₀ E_max)
    (hW''' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt W''' (W'''' v) v)
    (hW''_pos : ∀ v ∈ Ioo v_lo v_hi, 0 < W'' v)
    (hschaaf : ∀ v ∈ Ioo v_lo v_hi, schaafQuantity W'' W''' W'''' v < 0)
    {E : ℝ} (hE : E ∈ Ioo 0 E_max) :
    HasDerivAt (fun E' ↦ hamiltonianPeriod W E' (chiconeInv W v_lo v_hi v₀ (-Real.sqrt E'))
        (chiconeInv W v_lo v_hi v₀ (Real.sqrt E')))
      (chiconePeriodDeriv W W' W'' W''' v_lo v_hi v₀ E) E ∧
      chiconePeriodDeriv W W' W'' W''' v_lo v_hi v₀ E < 0 :=
  chicone_hasDerivAt_neg hw
    (fun _ hv hne ↦ chiconeNumerator_neg_of_schaaf_neg hw.v_lo_lt hw.v₀_lt hw.pot_center
      hw.deriv1_center hw.hasDerivAt_pot hw.hasDerivAt_deriv1 hw.hasDerivAt_deriv2 hW'''
      hW''_pos hschaaf hv hne)
    hE

/-- **Schaaf's Period Monotonicity Criterion (Strict Antitonicity Form)**:
If `0 < W'' v` and `schaafQuantity W'' W''' W'''' v < 0` for all `v ∈ (v_lo, v_hi)`, then the
Hamiltonian period function is strictly decreasing on `(0, E_max)`. -/
theorem schaaf_strictAntiOn {W W' W'' W''' W'''' : ℝ → ℝ} {v_lo v_hi v₀ E_max : ℝ}
    (hw : IsHamiltonianWell W W' W'' W''' v_lo v_hi v₀ E_max)
    (hW''' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt W''' (W'''' v) v)
    (hW''_pos : ∀ v ∈ Ioo v_lo v_hi, 0 < W'' v)
    (hschaaf : ∀ v ∈ Ioo v_lo v_hi, schaafQuantity W'' W''' W'''' v < 0) :
    StrictAntiOn (fun E ↦ hamiltonianPeriod W E (chiconeInv W v_lo v_hi v₀ (-Real.sqrt E))
        (chiconeInv W v_lo v_hi v₀ (Real.sqrt E))) (Ioo 0 E_max) :=
  chicone_strictAntiOn hw fun _ hv hne ↦
    chiconeNumerator_neg_of_schaaf_neg hw.v_lo_lt hw.v₀_lt hw.pot_center hw.deriv1_center
      hw.hasDerivAt_pot hw.hasDerivAt_deriv1 hw.hasDerivAt_deriv2 hW''' hW''_pos hschaaf hv hne

private lemma schaaf_shifted_well {V V' V'' V''' V'''' : ℝ → ℝ} {v_lo v_hi v₀ E_max : ℝ}
    (hlo : v_lo < v₀) (hhi : v₀ < v_hi) (hE_max : V v₀ < E_max) (hV'0 : V' v₀ = 0)
    (hV : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt V (V' v) v)
    (hV' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt V' (V'' v) v)
    (hV'' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt V'' (V''' v) v)
    (hV''' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt V''' (V'''' v) v)
    (hV''_pos : ∀ v ∈ Ioo v_lo v_hi, 0 < V'' v)
    (hleft : ∀ E ∈ Ioo (V v₀) E_max, ∃ y ∈ Ioo v_lo v₀, V y = E)
    (hright : ∀ E ∈ Ioo (V v₀) E_max, ∃ z ∈ Ioo v₀ v_hi, V z = E) :
    IsHamiltonianWell (fun x ↦ V x - V v₀) V' V'' V''' v_lo v_hi v₀ (E_max - V v₀) :=
  isHamiltonianWell_of_deriv2_pos hlo hhi (sub_pos.mpr hE_max) (sub_self (V v₀)) hV'0
    (fun v hv ↦ (hV v hv).sub_const (V v₀)) hV' hV''
    (fun v hv ↦ (hV''' v hv).continuousAt.continuousWithinAt) hV''_pos
    (fun d hd ↦
      let ⟨y, hy, hVy⟩ := hleft (d + V v₀) ⟨by linarith [hd.1], by linarith [hd.2]⟩
      ⟨y, hy, by linarith⟩)
    (fun d hd ↦
      let ⟨z, hz, hVz⟩ := hright (d + V v₀) ⟨by linarith [hd.1], by linarith [hd.2]⟩
      ⟨z, hz, by linarith⟩)

/-- Direct Schaaf derivative positivity theorem for an unshifted potential `V` on energy levels
`E ∈ Ioo (V v₀) E_max`, delegating to `chicone_hasDerivAt_pos_shifted`. -/
theorem schaaf_hasDerivAt_pos_shifted {V V' V'' V''' V'''' : ℝ → ℝ} {v_lo v_hi v₀ E_max : ℝ}
    (hlo : v_lo < v₀) (hhi : v₀ < v_hi) (hE_max : V v₀ < E_max) (hV'0 : V' v₀ = 0)
    (hV : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt V (V' v) v)
    (hV' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt V' (V'' v) v)
    (hV'' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt V'' (V''' v) v)
    (hV''' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt V''' (V'''' v) v)
    (hV''_pos : ∀ v ∈ Ioo v_lo v_hi, 0 < V'' v)
    (hleft : ∀ E ∈ Ioo (V v₀) E_max, ∃ y ∈ Ioo v_lo v₀, V y = E)
    (hright : ∀ E ∈ Ioo (V v₀) E_max, ∃ z ∈ Ioo v₀ v_hi, V z = E)
    (hschaaf : ∀ v ∈ Ioo v_lo v_hi, 0 < schaafQuantity V'' V''' V'''' v)
    {E : ℝ} (hE : E ∈ Ioo (V v₀) E_max) :
    HasDerivAt (fun E' ↦ hamiltonianPeriod V E'
        (chiconeInv (fun x ↦ V x - V v₀) v_lo v_hi v₀ (-Real.sqrt (E' - V v₀)))
        (chiconeInv (fun x ↦ V x - V v₀) v_lo v_hi v₀ (Real.sqrt (E' - V v₀))))
      (chiconePeriodDeriv (fun x ↦ V x - V v₀) V' V'' V''' v_lo v_hi v₀ (E - V v₀)) E ∧
      0 < chiconePeriodDeriv (fun x ↦ V x - V v₀) V' V'' V''' v_lo v_hi v₀ (E - V v₀) :=
  let hw := schaaf_shifted_well hlo hhi hE_max hV'0 hV hV' hV'' hV''' hV''_pos hleft hright
  chicone_hasDerivAt_pos_shifted hlo hhi hE_max hV'0 hw.deriv2_center_pos hV hV' hV''
    hw.continuousOn_deriv3 hw.deriv1_neg hw.deriv1_pos hleft hright
    (fun _ hv hne ↦ chiconeNumerator_pos_of_schaaf_pos hlo hhi (sub_self _) hV'0
      hw.hasDerivAt_pot hV' hV'' hV''' hV''_pos hschaaf hv hne)
    hE

/-- Direct Schaaf strict monotonicity theorem for an unshifted potential `V` on
`Ioo (V v₀) E_max`, delegating to `chicone_strictMonoOn_shifted`. -/
theorem schaaf_strictMonoOn_shifted {V V' V'' V''' V'''' : ℝ → ℝ} {v_lo v_hi v₀ E_max : ℝ}
    (hlo : v_lo < v₀) (hhi : v₀ < v_hi) (hE_max : V v₀ < E_max) (hV'0 : V' v₀ = 0)
    (hV : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt V (V' v) v)
    (hV' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt V' (V'' v) v)
    (hV'' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt V'' (V''' v) v)
    (hV''' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt V''' (V'''' v) v)
    (hV''_pos : ∀ v ∈ Ioo v_lo v_hi, 0 < V'' v)
    (hleft : ∀ E ∈ Ioo (V v₀) E_max, ∃ y ∈ Ioo v_lo v₀, V y = E)
    (hright : ∀ E ∈ Ioo (V v₀) E_max, ∃ z ∈ Ioo v₀ v_hi, V z = E)
    (hschaaf : ∀ v ∈ Ioo v_lo v_hi, 0 < schaafQuantity V'' V''' V'''' v) :
    StrictMonoOn (fun E ↦ hamiltonianPeriod V E
        (chiconeInv (fun x ↦ V x - V v₀) v_lo v_hi v₀ (-Real.sqrt (E - V v₀)))
        (chiconeInv (fun x ↦ V x - V v₀) v_lo v_hi v₀ (Real.sqrt (E - V v₀))))
      (Ioo (V v₀) E_max) :=
  let hw := schaaf_shifted_well hlo hhi hE_max hV'0 hV hV' hV'' hV''' hV''_pos hleft hright
  chicone_strictMonoOn_shifted hlo hhi hE_max hV'0 hw.deriv2_center_pos hV hV' hV''
    hw.continuousOn_deriv3 hw.deriv1_neg hw.deriv1_pos hleft hright
    (fun _ hv hne ↦ chiconeNumerator_pos_of_schaaf_pos hlo hhi (sub_self _) hV'0
      hw.hasDerivAt_pot hV' hV'' hV''' hV''_pos hschaaf hv hne)

/-! ### Section 4: Non-vacuity and sharpness witnesses -/

/-- Exponential well witness `V(x) = exp x - x - 1`: `schaafQuantity = 2 * exp (2 * x) > 0`
everywhere, `chiconeNumerator > 0` away from `0`, and the period function is strictly increasing
on `(0, 1)`. -/
theorem schaaf_exponential_witness :
    (∀ v : ℝ, schaafQuantity Real.exp Real.exp Real.exp v = 2 * Real.exp (2 * v) ∧
      0 < schaafQuantity Real.exp Real.exp Real.exp v) ∧
    (∀ v : ℝ, v ≠ 0 → 0 < chiconeNumerator (fun x ↦ Real.exp x - x - 1)
      (fun x ↦ Real.exp x - 1) Real.exp Real.exp v) ∧
    StrictMonoOn (fun E ↦ hamiltonianPeriod (fun x ↦ Real.exp x - x - 1) E
      (chiconeInv (fun x ↦ Real.exp x - x - 1) (-2) 2 0 (-Real.sqrt E))
      (chiconeInv (fun x ↦ Real.exp x - x - 1) (-2) 2 0 (Real.sqrt E))) (Ioo 0 1) := by
  let V : ℝ → ℝ := fun x ↦ Real.exp x - x - 1
  let V' : ℝ → ℝ := fun x ↦ Real.exp x - 1
  have hsq : ∀ v : ℝ, schaafQuantity Real.exp Real.exp Real.exp v = 2 * Real.exp (2 * v) :=
    fun v ↦ by
      have hexp2 : Real.exp v * Real.exp v = Real.exp (2 * v) := by
        rw [← Real.exp_add, two_mul]
      rw [schaafQuantity_apply, sq, mul_assoc (3 : ℝ), hexp2]
      ring
  have hschaaf : ∀ v : ℝ, 0 < schaafQuantity Real.exp Real.exp Real.exp v := fun v ↦ by
    rw [hsq v]; exact mul_pos two_pos (Real.exp_pos _)
  have hV_d : ∀ v : ℝ, HasDerivAt V (V' v) v := fun v ↦
    (((Real.hasDerivAt_exp v).fun_sub (hasDerivAt_id v)).sub_const 1).congr_deriv (by ring)
  have hV'_d : ∀ v : ℝ, HasDerivAt V' (Real.exp v) v := fun v ↦
    (Real.hasDerivAt_exp v).sub_const 1
  have hV0 : V 0 = 0 := by simp [V]
  have hV'0 : V' 0 = 0 := by simp [V']
  refine ⟨fun v ↦ ⟨hsq v, hschaaf v⟩, fun v hv0 ↦ ?_, ?_⟩
  · let R : ℝ := |v| + 1
    have hR : 0 < R := by dsimp only [R]; positivity
    have hv_mem : v ∈ Ioo (-R) R :=
      ⟨by dsimp only [R]; linarith [neg_abs_le v], by dsimp only [R]; linarith [le_abs_self v]⟩
    exact chiconeNumerator_pos_of_schaaf_pos (neg_lt_zero.mpr hR) hR hV0 hV'0
      (fun u _ ↦ hV_d u) (fun u _ ↦ hV'_d u) (fun u _ ↦ Real.hasDerivAt_exp u)
      (fun u _ ↦ Real.hasDerivAt_exp u) (fun u _ ↦ Real.exp_pos u) (fun u _ ↦ hschaaf u)
      hv_mem hv0
  · have hV_cont : Continuous V := (Real.continuous_exp.sub continuous_id).sub continuous_const
    have hV_neg2 : 1 < V (-2) := by
      have : 0 < Real.exp (-2) := Real.exp_pos (-2)
      dsimp only [V]
      linarith
    have hV_2 : 1 < V 2 := by
      have h1 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      have h2 : 4 < Real.exp 2 := by
        calc (4 : ℝ) = 2 * 2 := by norm_num
          _ < Real.exp 1 * Real.exp 1 := mul_lt_mul' h1.le h1 (by norm_num) (by linarith)
          _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      dsimp only [V]
      linarith
    have hw : IsHamiltonianWell V V' Real.exp Real.exp (-2) 2 0 1 :=
      isHamiltonianWell_of_deriv2_pos (by norm_num) (by norm_num) one_pos hV0 hV'0
        (fun u _ ↦ hV_d u) (fun u _ ↦ hV'_d u) (fun u _ ↦ Real.hasDerivAt_exp u)
        Real.continuous_exp.continuousOn (fun u _ ↦ Real.exp_pos u)
        (fun E hE ↦ intermediate_value_Ioo' (a := (-2 : ℝ)) (b := 0) (by norm_num)
          hV_cont.continuousOn
          ⟨by simp only [V]; norm_num; exact hE.1, by linarith [hE.2, hV_neg2]⟩)
        (fun E hE ↦ intermediate_value_Ioo (a := (0 : ℝ)) (b := 2) (by norm_num)
          hV_cont.continuousOn
          ⟨by simp only [V]; norm_num; exact hE.1, by linarith [hE.2, hV_2]⟩)
    exact schaaf_strictMonoOn hw (fun u _ ↦ Real.hasDerivAt_exp u) (fun u _ ↦ Real.exp_pos u)
      fun u _ ↦ hschaaf u

/-- Isochronous harmonic oscillator sharpness witness `W(x) = x ^ 2 / 2`: `schaafQuantity = 0`
everywhere. -/
theorem schaaf_harmonic_zero_witness (v : ℝ) :
    schaafQuantity (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) v = 0 := by
  rw [schaafQuantity_apply]
  ring

/-- Hardening quartic Duffing witness `W(x) = x ^ 2 / 2 + x ^ 4 / 4` on `(-1 / 3, 1 / 3)`:
`schaafQuantity(x) = 18 * (7 * x ^ 2 - 1) < 0` and the period function is strictly decreasing on
`(0, 1 / 18)`. -/
theorem schaaf_quartic_neg_witness :
    (∀ v ∈ Ioo (-1 / 3 : ℝ) (1 / 3),
      schaafQuantity (fun x ↦ 1 + 3 * x ^ 2) (fun x ↦ 6 * x) (fun _ ↦ 6) v =
        18 * (7 * v ^ 2 - 1) ∧
        schaafQuantity (fun x ↦ 1 + 3 * x ^ 2) (fun x ↦ 6 * x) (fun _ ↦ 6) v < 0) ∧
    StrictAntiOn (fun E ↦ hamiltonianPeriod (fun x ↦ x ^ 2 / 2 + x ^ 4 / 4) E
      (chiconeInv (fun x ↦ x ^ 2 / 2 + x ^ 4 / 4) (-1 / 3) (1 / 3) 0 (-Real.sqrt E))
      (chiconeInv (fun x ↦ x ^ 2 / 2 + x ^ 4 / 4) (-1 / 3) (1 / 3) 0 (Real.sqrt E)))
      (Ioo 0 (1 / 18)) := by
  let W : ℝ → ℝ := fun x ↦ x ^ 2 / 2 + x ^ 4 / 4
  let W' : ℝ → ℝ := fun x ↦ x + x ^ 3
  let W'' : ℝ → ℝ := fun x ↦ 1 + 3 * x ^ 2
  let W''' : ℝ → ℝ := fun x ↦ 6 * x
  let W'''' : ℝ → ℝ := fun _ ↦ 6
  have hsq : ∀ v : ℝ, schaafQuantity W'' W''' W'''' v = 18 * (7 * v ^ 2 - 1) := fun v ↦ by
    rw [schaafQuantity_apply]
    dsimp only [W'', W''', W'''']
    ring
  have hneg : ∀ v ∈ Ioo (-1 / 3 : ℝ) (1 / 3), schaafQuantity W'' W''' W'''' v < 0 := fun v hv ↦ by
    rw [hsq v]
    have hv2 : v ^ 2 < 1 / 9 := by nlinarith [hv.1, hv.2]
    nlinarith
  have hW_cont : Continuous W := by fun_prop
  have hw : IsHamiltonianWell W W' W'' W''' (-1 / 3) (1 / 3) 0 (1 / 18) :=
    isHamiltonianWell_of_deriv2_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num [W])
      (by norm_num [W'])
      (fun v _ ↦ ((((hasDerivAt_id v).fun_pow 2).div_const 2).fun_add
        (((hasDerivAt_id v).fun_pow 4).div_const 4)).congr_deriv (by dsimp [W']; ring))
      (fun v _ ↦ ((hasDerivAt_id v).fun_add ((hasDerivAt_id v).fun_pow 3)).congr_deriv
        (by dsimp [W'']; ring))
      (fun v _ ↦ ((hasDerivAt_const v 1).fun_add (((hasDerivAt_id v).fun_pow 2).const_mul 3)
        ).congr_deriv (by dsimp [W''']; ring))
      (continuous_const.mul continuous_id).continuousOn
      (fun v _ ↦ by dsimp only [W'']; positivity)
      (fun E hE ↦
        intermediate_value_Ioo' (a := (-1 / 3 : ℝ)) (b := 0) (by norm_num) hW_cont.continuousOn
          (by simp only [W]; norm_num; exact ⟨hE.1, by linarith [hE.2]⟩))
      (fun E hE ↦
        intermediate_value_Ioo (a := (0 : ℝ)) (b := 1 / 3) (by norm_num) hW_cont.continuousOn
          (by simp only [W]; norm_num; exact ⟨hE.1, by linarith [hE.2]⟩))
  refine ⟨fun v hv ↦ ⟨hsq v, hneg v hv⟩, ?_⟩
  exact schaaf_strictAntiOn hw
    (fun v _ ↦ ((hasDerivAt_id v).const_mul 6).congr_deriv (by dsimp [W'''']; ring))
    (fun v _ ↦ by dsimp only [W'']; positivity) hneg

end ODE
