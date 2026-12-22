/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Circle.DenjoyKoksma

import PaperLib.NumberTheory.DiophantineApproximation.VinogradovBootstrap
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Smooth-Derivative Birkhoff Bounds for Circle Rotations

This module proves the uniform $O_\alpha(1)$ centered Birkhoff-sum bound (both in quantitative
Diophantine series form and for Lebesgue-almost every $\alpha$) for $1$-periodic continuous
observables $\psi : \mathbb{R} \to \mathbb{R}$ whose derivative off a finite break set has
bounded variation on $[0, 1)$. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `Dynamics.abs_periodicBirkhoffSum_le_of_bv_deriv_Ico`,
  `Dynamics.abs_periodicBirkhoffSum_le_of_bv_deriv`: quantitative Diophantine series bounds
  $|S_N(\psi, \alpha, q)| \le C(\psi) \sum_{m=1}^{\infty} m^{-2} \|m\alpha\|^{-1}$ for
  irrational $\alpha$ with convergent Diophantine series (respectively in half-open $[0, 1)$
  variation and $[0, 1]$ supremum-plus-variation forms).
- `Dynamics.ae_restrict_Ico_summable_inv_sq_mul_distInt`,
  `Dynamics.ae_volume_summable_inv_sq_mul_distInt`: Lebesgue-almost everywhere convergence of
  $\sum_{m=1}^{\infty} m^{-2} \|m\alpha\|^{-1}$ on $[0, 1)$ and on $\mathbb{R}$.
- `Dynamics.ae_restrict_Ico_exists_abs_periodicBirkhoffSum_le_of_bv_deriv_Ico`,
  `Dynamics.ae_volume_exists_abs_periodicBirkhoffSum_le_of_bv_deriv_Ico`,
  `Dynamics.ae_restrict_Ico_exists_abs_periodicBirkhoffSum_le_of_bv_deriv`,
  `Dynamics.ae_volume_exists_abs_periodicBirkhoffSum_le_of_bv_deriv`: Lebesgue-almost everywhere
  uniform $O_\alpha(1)$ Birkhoff-sum bounds across all horizons $N \in \mathbb{N}$ and phases
  $q \in \mathbb{R}$.

## Implementation notes

- Fourier coefficients $\hat{\psi}(m)$ ($m \neq 0$) of the lifted observable $\Psi$ on
  `UnitAddCircle` are estimated via one integration by parts off the finite singular set $S$,
  followed by a half-period shift $x \mapsto x + 1 / (2|m|)$ and a $2|m|$-interval Riemann-sum
  variation bound for the $1$-periodic BV extension $g(x) = h(\{x\})$.
- Almost-everywhere summability of $\sum_{m=1}^{\infty} m^{-2} \|m\alpha\|^{-1}$ avoids
  continued-fraction partial-quotient metrical machinery by combining Borel–Cantelli against the
  exceptional set $\|m\alpha\| \le m^{-3/2}$ with a dyadic layer-cake decomposition on
  $2^{-(j+1)} < \|m\alpha\| \le 2^{-j}$ up to logarithmic scale
  $J(m) = 2(\lfloor \log_2 m \rfloor + 1)$.

## References

- Michael R. Herman, *Sur la conjugaison différentiable des difféomorphismes du cercle à des
  rotations*, Publ. Math. IHÉS **49** (1979), 5–233, DOI `10.1007/bf02684798`.
- Jean-Christophe Yoccoz, *Conjugaison différentiable des difféomorphismes du cercle dont le
  nombre de rotation vérifie une condition diophantienne*, Ann. Sci. Éc. Norm. Supér. **17**
  (1984), 333–359, DOI `10.24033/asens.1475`.
- Anzelm Iwanik, Mariusz Lemańczyk, and Daniel Rudolph, *Absolutely continuous cocycles over
  irrational rotations*, Israel J. Math. **83** (1993), 73–95, DOI `10.1007/bf02764637`.
- Anatole Katok and Boris Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995, DOI `10.1017/cbo9780511809187`.
- Welington de Melo and Sebastian van Strien, *One-Dimensional Dynamics*, Springer, 1993,
  DOI `10.1007/978-3-642-78043-1`.
* Lorenz Frühwirth, Manuel Hauke, *On the metric upper density of Birkhoff sums for irrational
  rotations*, arXiv:2303.15992 (2023) (source licensed under CC BY 4.0).

## Tags

circle rotation, Birkhoff sum, bounded variation, Fourier decay, Diophantine approximation
-/

public section

open Finset Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Dynamics

section SmoothDerivBirkhoff

/-! ### Helper Lemmas: Fourier Decay of Periodic BV Derivatives -/

private lemma fourier_neg_add_half_inv_natAbs {m : ℤ} (hm : m ≠ 0) (x : ℝ) :
    AddCircle.fourier (-m) (((x + 1 / (2 * (m.natAbs : ℝ)) : ℝ)) : UnitAddCircle) =
      -AddCircle.fourier (-m) (x : UnitAddCircle) := by
  rw [AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply]
  simp only [Complex.ofReal_one, div_one, Int.cast_neg]
  have hkC : (m.natAbs : ℂ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mpr hm
  rcases Int.natAbs_eq m with hm_eq | hm_eq
  · have hmC : (m : ℂ) = (m.natAbs : ℂ) := by rw [← Int.cast_natCast, ← hm_eq]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * -(m : ℂ) *
        (((x + 1 / (2 * (m.natAbs : ℝ)) : ℝ)) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * -(m : ℂ) * (x : ℂ) + (-(Real.pi : ℂ) * Complex.I) := by
      push_cast; rw [hmC]; field_simp [hkC]; ring
    rw [harg, Complex.exp_add, show -(Real.pi : ℂ) * Complex.I = -(Real.pi * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]
  · have hmC : (m : ℂ) = -(m.natAbs : ℂ) := by
      rw [← Int.cast_natCast, ← Int.cast_neg, ← hm_eq]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * -(m : ℂ) *
        (((x + 1 / (2 * (m.natAbs : ℝ)) : ℝ)) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * -(m : ℂ) * (x : ℂ) + ((Real.pi : ℂ) * Complex.I) := by
      push_cast; rw [hmC]; field_simp [hkC]
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

private lemma intervalIntegrable_of_periodic_bv {g : ℝ → ℝ} (hg_per : Function.Periodic g 1)
    (hg_bv : BoundedVariationOn g (Set.Icc (0 : ℝ) 1)) (a b : ℝ) :
    IntervalIntegrable g volume a b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this b a (le_of_not_ge hab)).symm
  let N : ℕ := ⌈b - a⌉₊ + 1
  have hsub : Set.uIcc a b ⊆ Set.Icc a (a + (N : ℝ)) := by
    rw [Set.uIcc_of_le hab]
    refine Set.Icc_subset_Icc le_rfl ?_
    have hceil : b - a ≤ (⌈b - a⌉₊ : ℝ) := Nat.le_ceil _
    dsimp only [N]; push_cast; linarith
  have hbvN : BoundedVariationOn g (Set.Icc a (a + (N : ℝ))) := by
    induction N with
    | zero => simp [BoundedVariationOn]
    | succ n ihn =>
      have hsplit := eVariationOn.Icc_add_Icc g (s := Set.univ) (a := a) (b := a + (n : ℝ))
        (c := a + ((n + 1 : ℕ) : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        (by push_cast; linarith) (Set.mem_univ _)
      simp only [Set.univ_inter] at hsplit
      have hstep : eVariationOn g (Set.Icc (a + (n : ℝ)) (a + ((n + 1 : ℕ) : ℝ))) =
          eVariationOn g (Set.Icc (0 : ℝ) 1) := by
        rw [show a + ((n + 1 : ℕ) : ℝ) = (a + (n : ℝ)) + 1 by push_cast; ring]
        exact hg_per.eVariationOn_Icc_add (a + (n : ℝ))
      rw [BoundedVariationOn, ← hsplit, hstep]
      exact ENNReal.add_ne_top.mpr ⟨ihn, hg_bv⟩
  exact hbvN.intervalIntegrable hsub

private lemma intervalIntegrable_ofReal_of_periodic_bv {g : ℝ → ℝ} (hg_per : Function.Periodic g 1)
    (hg_bv : BoundedVariationOn g (Set.Icc (0 : ℝ) 1)) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ (g x : ℂ)) volume a b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this b a (le_of_not_ge hab)).symm
  have hIoc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    (intervalIntegrable_of_periodic_bv hg_per hg_bv a b)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (Complex.ofRealCLM.integrable_comp hIoc)

private lemma setIntegral_Ico_eq_intervalIntegral_C (g : ℝ → ℂ) (a b : ℝ) (hab : a ≤ b) :
    ∫ x in Set.Ico a b, g x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.setIntegral_congr_set Ico_ae_eq_Ioc]

private lemma sum_abs_diff_shift_le_eVariationOn {g : ℝ → ℝ} (hg_per : Function.Periodic g 1)
    (hg_bv : BoundedVariationOn g (Set.Icc (0 : ℝ) 1)) {k : ℕ} (hk_pos : 1 ≤ k) (u : ℝ) :
    ∑ j ∈ Finset.range (2 * k),
        |g (u + (j : ℝ) * (1 / (2 * (k : ℝ)))) -
          g (u + ((j + 1 : ℕ) : ℝ) * (1 / (2 * (k : ℝ))))| ≤
      (eVariationOn g (Set.Icc (0 : ℝ) 1)).toReal := by
  let δ : ℝ := 1 / (2 * (k : ℝ))
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hδ_pos : 0 < δ := by positivity
  have h2kδ : ((2 * k : ℕ) : ℝ) * δ = 1 := by dsimp only [δ]; push_cast; field_simp [hkR.ne']
  let v : ℕ → ℝ := fun j ↦ if j ≤ 2 * k then u + (j : ℝ) * δ else u + 1
  have hv_mono : Monotone v := monotone_nat_of_le_succ fun j ↦ by
    dsimp only [v]
    by_cases hj : j + 1 ≤ 2 * k
    · rw [ite_eq_left (Nat.le_of_succ_le hj), ite_eq_left hj]; push_cast; linarith
    · by_cases hj0 : j ≤ 2 * k
      · rw [ite_eq_left hj0, ite_eq_right hj, show j = 2 * k by omega, h2kδ]
      · rw [ite_eq_right hj0, ite_eq_right hj]
  have hv_mem : ∀ j, v j ∈ Set.Icc u (u + 1) := fun j ↦ by
    dsimp only [v]; split_ifs with hj
    · exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg j) hδ_pos.le],
        by have : (j : ℝ) * δ ≤ ((2 * k : ℕ) : ℝ) * δ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hδ_pos.le; linarith⟩
    · exact ⟨by linarith, le_rfl⟩
  have hterm : ∀ j ∈ Finset.range (2 * k),
      ENNReal.ofReal |g (u + (j : ℝ) * δ) - g (u + ((j + 1 : ℕ) : ℝ) * δ)| =
        edist (g (v (j + 1))) (g (v j)) := fun j hj ↦ by
    have hlt := Finset.mem_range.mp hj
    rw [edist_dist, Real.dist_eq, abs_sub_comm]
    simp only [v, show j + 1 ≤ 2 * k by omega, show j ≤ 2 * k by omega, ↓reduceIte]
  have hof : ENNReal.ofReal
      (∑ j ∈ Finset.range (2 * k), |g (u + (j : ℝ) * δ) - g (u + ((j + 1 : ℕ) : ℝ) * δ)|) ≤
      eVariationOn g (Set.Icc (0 : ℝ) 1) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _, Finset.sum_congr rfl hterm,
      ← hg_per.eVariationOn_Icc_add u]
    exact eVariationOn.sum_le hv_mono hv_mem
  exact (ENNReal.ofReal_le_iff_le_toReal hg_bv).mp hof

private lemma norm_fourier_integral_le_of_periodic_bv {g : ℝ → ℝ} (hg_per : Function.Periodic g 1)
    (hg_bv : BoundedVariationOn g (Set.Icc (0 : ℝ) 1)) {m : ℤ} (hm : m ≠ 0) :
    ‖∫ x in (0 : ℝ)..1, AddCircle.fourier (-m) (x : UnitAddCircle) * (g x : ℂ)‖ ≤
      (eVariationOn g (Set.Icc (0 : ℝ) 1)).toReal / (4 * (m.natAbs : ℝ)) := by
  -- Step 1: cancel the character sign via the half-period shift `δ = 1 / (2 |m|)`.
  let k : ℕ := m.natAbs
  have hk_pos : 1 ≤ k := Int.natAbs_pos.mpr hm
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  let δ : ℝ := 1 / (2 * (k : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hg_loc := intervalIntegrable_of_periodic_bv hg_per hg_bv
  have hgC_loc := intervalIntegrable_ofReal_of_periodic_bv hg_per hg_bv
  let F : ℝ → ℂ := fun x ↦ AddCircle.fourier (-m) (x : UnitAddCircle) * (g x : ℂ)
  have hcont_four : Continuous fun x : ℝ ↦ AddCircle.fourier (-m) (x : UnitAddCircle) :=
    (map_continuous (AddCircle.fourier (-m))).comp (AddCircle.continuous_mk' 1)
  have hF_per : Function.Periodic F 1 := fun x ↦ by
    dsimp only [F]
    rw [show (((x + 1 : ℝ)) : UnitAddCircle) = (x : UnitAddCircle) by simp, hg_per x]
  have hshift : ∫ x in (0 : ℝ)..1, F x =
      -∫ x in (0 : ℝ)..1, AddCircle.fourier (-m) (x : UnitAddCircle) * (g (x + δ) : ℂ) := by
    have hp := hF_per.intervalIntegral_add_eq 0 δ
    simp only [zero_add] at hp
    rw [hp, show (∫ x in δ..δ + 1, F x) = ∫ x in 0 + δ..1 + δ, F x by
      rw [zero_add, add_comm 1 δ], ← intervalIntegral.integral_comp_add_right F δ]
    have hcongr : (fun x : ℝ ↦ F (x + δ)) =
        fun x : ℝ ↦ -(AddCircle.fourier (-m) (x : UnitAddCircle) * (g (x + δ) : ℂ)) := by
      ext x; dsimp only [F]; rw [fourier_neg_add_half_inv_natAbs hm x, neg_mul]
    rw [hcongr, intervalIntegral.integral_neg]
  have hF01 : IntervalIntegrable F volume 0 1 :=
    (hgC_loc 0 1).continuousOn_mul hcont_four.continuousOn
  have hFδ : IntervalIntegrable
      (fun x : ℝ ↦ AddCircle.fourier (-m) (x : UnitAddCircle) * (g (x + δ) : ℂ)) volume 0 1 := by
    have hsh : IntervalIntegrable (fun x : ℝ ↦ (g (x + δ) : ℂ)) volume 0 1 := by
      simpa [add_sub_cancel_right] using (hgC_loc (0 + δ) (1 + δ)).comp_add_right δ
    exact hsh.continuousOn_mul hcont_four.continuousOn
  have htwo : (2 : ℂ) * (∫ x in (0 : ℝ)..1, F x) =
      ∫ x in (0 : ℝ)..1,
        AddCircle.fourier (-m) (x : UnitAddCircle) * ((g x - g (x + δ) : ℝ) : ℂ) := by
    have hsub_eq :
        (fun x : ℝ ↦ AddCircle.fourier (-m) (x : UnitAddCircle) * ((g x - g (x + δ) : ℝ) : ℂ)) =
        fun x : ℝ ↦ F x - AddCircle.fourier (-m) (x : UnitAddCircle) * (g (x + δ) : ℂ) := by
      ext x; dsimp only [F]; push_cast; ring
    rw [hsub_eq, intervalIntegral.integral_sub hF01 hFδ, hshift]; ring
  have hnorm_two : 2 * ‖∫ x in (0 : ℝ)..1, F x‖ ≤ ∫ x in (0 : ℝ)..1, |g x - g (x + δ)| := by
    have hdoub : 2 * ‖∫ x in (0 : ℝ)..1, F x‖ =
        ‖∫ x in (0 : ℝ)..1,
          AddCircle.fourier (-m) (x : UnitAddCircle) * ((g x - g (x + δ) : ℝ) : ℂ)‖ := by
      rw [← htwo, norm_mul, Complex.norm_ofNat]
    rw [hdoub, ← setIntegral_Ico_eq_intervalIntegral_C _ 0 1 zero_le_one]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun x _ ↦ by
        rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real,
          Real.norm_eq_abs],
      intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.setIntegral_congr_set Ico_ae_eq_Ioc]
  -- Step 2: partition `[0, 1]` into `2 |m|` intervals of length `δ` and bound by `Var(g)`.
  have hdiff_loc : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ ↦ |g x - g (x + δ)|) volume a b := by
    intro a b
    have hshift_loc : IntervalIntegrable (fun x : ℝ ↦ g (x + δ)) volume a b := by
      simpa [add_sub_cancel_right] using (hg_loc (a + δ) (b + δ)).comp_add_right δ
    exact ((hg_loc a b).sub hshift_loc).abs
  have hsplit_int : ∫ x in (0 : ℝ)..1, |g x - g (x + δ)| =
      ∫ u in Set.Ico (0 : ℝ) δ,
        ∑ j ∈ Finset.range (2 * k), |g (u + (j : ℝ) * δ) - g (u + ((j + 1 : ℕ) : ℝ) * δ)| := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ ↦ (j : ℝ) * δ) (n := 2 * k)
      (fun j _ ↦ hdiff_loc ((j : ℝ) * δ) (((j + 1 : ℕ) : ℝ) * δ))
    have h2kδ : ((2 * k : ℕ) : ℝ) * δ = 1 := by dsimp only [δ]; push_cast; field_simp [hkR.ne']
    rw [Nat.cast_zero, zero_mul, h2kδ] at hadj; rw [← hadj]
    have hshift_j : ∀ j ∈ Finset.range (2 * k),
        ∫ x in ((j : ℝ) * δ)..(((j + 1 : ℕ) : ℝ) * δ), |g x - g (x + δ)| =
          ∫ u in (0 : ℝ)..δ, |g (u + (j : ℝ) * δ) - g (u + ((j + 1 : ℕ) : ℝ) * δ)| := by
      intro j _
      rw [show (fun u : ℝ ↦ |g (u + (j : ℝ) * δ) - g (u + ((j + 1 : ℕ) : ℝ) * δ)|) =
          fun u : ℝ ↦ |g (u + (j : ℝ) * δ) - g (u + (j : ℝ) * δ + δ)| by
          ext u; congr 3; push_cast; ring,
        intervalIntegral.integral_comp_add_right (fun x : ℝ ↦ |g x - g (x + δ)|), zero_add,
        show δ + (j : ℝ) * δ = ((j + 1 : ℕ) : ℝ) * δ by push_cast; ring]
    rw [Finset.sum_congr rfl hshift_j, ← intervalIntegral.integral_finsetSum,
      intervalIntegral.integral_of_le hδ_pos.le,
      ← MeasureTheory.setIntegral_congr_set Ico_ae_eq_Ioc]
    intro j _
    have hcomp := (hdiff_loc ((j : ℝ) * δ) (δ + (j : ℝ) * δ)).comp_add_right ((j : ℝ) * δ)
    simp only [sub_self, add_sub_cancel_right] at hcomp
    refine hcomp.congr fun u _ ↦ ?_
    congr 3; push_cast; ring
  have hvar_bound : ∫ u in Set.Ico (0 : ℝ) δ,
        (∑ j ∈ Finset.range (2 * k), |g (u + (j : ℝ) * δ) - g (u + ((j + 1 : ℕ) : ℝ) * δ)|) ≤
      δ * (eVariationOn g (Set.Icc (0 : ℝ) 1)).toReal := by
    have hpt : ∀ u ∈ Set.Ico (0 : ℝ) δ,
        ‖∑ j ∈ Finset.range (2 * k), |g (u + (j : ℝ) * δ) - g (u + ((j + 1 : ℕ) : ℝ) * δ)|‖ ≤
          (eVariationOn g (Set.Icc (0 : ℝ) 1)).toReal := fun u _ ↦ by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      exact sum_abs_diff_shift_le_eVariationOn hg_per hg_bv hk_pos u
    calc ∫ u in Set.Ico (0 : ℝ) δ,
            ∑ j ∈ Finset.range (2 * k), |g (u + (j : ℝ) * δ) - g (u + ((j + 1 : ℕ) : ℝ) * δ)|
        ≤ ‖∫ u in Set.Ico (0 : ℝ) δ,
            ∑ j ∈ Finset.range (2 * k), |g (u + (j : ℝ) * δ) - g (u + ((j + 1 : ℕ) : ℝ) * δ)|‖ :=
          Real.le_norm_self _
      _ ≤ (eVariationOn g (Set.Icc (0 : ℝ) 1)).toReal * volume.real (Set.Ico (0 : ℝ) δ) :=
          MeasureTheory.norm_setIntegral_le_of_norm_le_const (by simp) hpt
      _ = δ * (eVariationOn g (Set.Icc (0 : ℝ) 1)).toReal := by
          rw [Real.volume_real_Ico, sub_zero, max_eq_left hδ_pos.le, mul_comm]
  have hdiv : δ / 2 = 1 / (4 * (k : ℝ)) := by dsimp only [δ]; field_simp [hkR.ne']; ring
  linarith [hnorm_two, hsplit_int, hvar_bound,
    show (δ / 2) * (eVariationOn g (Set.Icc (0 : ℝ) 1)).toReal =
      (eVariationOn g (Set.Icc (0 : ℝ) 1)).toReal / (4 * (k : ℝ)) by rw [hdiv]; ring]

private noncomputable def liftPeriodicCont {ψ : ℝ → ℝ} (hψ_per : Function.Periodic ψ 1)
    (hψ_cont : Continuous ψ) : C(UnitAddCircle, ℂ) :=
  ⟨AddCircle.liftIco 1 0 (fun x : ℝ ↦ (ψ x : ℂ)),
    AddCircle.liftIco_zero_continuous (by simp [show ψ 1 = ψ 0 by simpa using hψ_per 0])
      (Complex.continuous_ofReal.comp hψ_cont).continuousOn⟩

private lemma liftPeriodicCont_coe {ψ : ℝ → ℝ} (hψ_per : Function.Periodic ψ 1)
    (hψ_cont : Continuous ψ) (x : ℝ) :
    liftPeriodicCont hψ_per hψ_cont (x : UnitAddCircle) = (ψ x : ℂ) := by
  have hcoe : (x : UnitAddCircle) = ((Int.fract x : ℝ) : UnitAddCircle) := by
    have hx : x = (Int.fract x + (⌊x⌋ : ℝ) * 1) := by linarith [Int.fract_add_floor x]
    conv_lhs => rw [hx]
    have hper : Function.Periodic (fun y : ℝ ↦ (y : UnitAddCircle)) 1 :=
      fun y ↦ AddCircle.coe_add_period (1 : ℝ) y
    exact hper.int_mul ⌊x⌋ (Int.fract x)
  rw [hcoe]
  change AddCircle.liftIco 1 0 (fun y : ℝ ↦ (ψ y : ℂ)) ↑(Int.fract x) = (ψ x : ℂ)
  rw [AddCircle.liftIco_zero_coe_apply ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩]
  congr 1
  have h := hψ_per.int_mul (-⌊x⌋) x
  rwa [Int.cast_neg, mul_one, ← sub_eq_add_neg, ← Int.fract] at h

private lemma fourierCoeff_mul_eq_integral_deriv {ψ : ℝ → ℝ} (hψ_per : Function.Periodic ψ 1)
    (hψ_cont : Continuous ψ) {S : Finset ℝ} {h : ℝ → ℝ}
    (hh_bv : BoundedVariationOn h (Set.Ico (0 : ℝ) 1))
    (hderiv : ∀ x ∈ Set.Ico (0 : ℝ) 1 \ (S : Set ℝ), DifferentiableAt ℝ ψ x ∧ deriv ψ x = h x)
    (m : ℤ) :
    (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) *
        AddCircle.fourierCoeff (liftPeriodicCont hψ_per hψ_cont) m =
      ∫ x in (0 : ℝ)..1, AddCircle.fourier (-m) (x : UnitAddCircle) * (h (Int.fract x) : ℂ) := by
  let Ψ := liftPeriodicCont hψ_per hψ_cont
  let g : ℝ → ℝ := fun x ↦ h (Int.fract x)
  have hg_per : Function.Periodic g 1 := fun x ↦ by simp [g]
  have hg_eq : Set.EqOn g h (Set.Ico (0 : ℝ) 1) := fun x hx ↦ by
    dsimp only [g]; rw [Int.fract_eq_self.mpr hx]
  have hg_bv_Ico : BoundedVariationOn g (Set.Ico (0 : ℝ) 1) := by
    rwa [BoundedVariationOn, eVariationOn.congr hg_eq]
  have hg_bv_Icc := (boundedVariationOn_Icc_iff_Ico_of_periodic hg_per).mpr hg_bv_Ico
  let Φ : ℝ → ℂ := fun x ↦ AddCircle.fourier (-m) (x : UnitAddCircle) * (ψ x : ℂ)
  let Φ' : ℝ → ℂ := fun x ↦
    (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) *
        AddCircle.fourier (-m) (x : UnitAddCircle) * (ψ x : ℂ) +
      AddCircle.fourier (-m) (x : UnitAddCircle) * (g x : ℂ)
  have hΦ_cont : Continuous Φ :=
    ((map_continuous (AddCircle.fourier (-m))).comp (AddCircle.continuous_mk' 1)).mul
      (Complex.continuous_ofReal.comp hψ_cont)
  have hΦ_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1 \ (S : Set ℝ), HasDerivAt Φ (Φ' x) x := fun x hx ↦ by
    have hx_Ico : x ∈ Set.Ico (0 : ℝ) 1 \ (S : Set ℝ) := ⟨⟨hx.1.1.le, hx.1.2⟩, hx.2⟩
    obtain ⟨hd_at, hd_eq⟩ := hderiv x hx_Ico
    have hd_ψC : HasDerivAt (fun y : ℝ ↦ (ψ y : ℂ)) (g x : ℂ) x := by
      rw [hg_eq hx_Ico.1, ← hd_eq]
      exact hd_at.hasDerivAt.ofReal_comp
    have hd_four : HasDerivAt (fun y : ℝ ↦ AddCircle.fourier (-m) (y : UnitAddCircle))
        ((-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) *
          AddCircle.fourier (-m) (x : UnitAddCircle)) x := by
      simpa [div_one] using AddCircle.hasDerivAt_fourier_neg (1 : ℝ) m x
    have hder_eq : (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) *
        AddCircle.fourier (-m) (x : UnitAddCircle) * (ψ x : ℂ) +
        AddCircle.fourier (-m) (x : UnitAddCircle) * (g x : ℂ) = Φ' x := rfl
    rw [← hder_eq]
    convert hd_four.mul hd_ψC using 1
  have hgC_int : IntervalIntegrable (fun x : ℝ ↦ (g x : ℂ)) volume 0 1 :=
    (Complex.isometry_ofReal.lipschitzWith.comp_boundedVariationOn hg_bv_Icc).intervalIntegrable
      (by rw [Set.uIcc_of_le zero_le_one])
  have hΦ'_int : IntervalIntegrable Φ' volume 0 1 := by
    have hmul_int : IntervalIntegrable
        (fun x : ℝ ↦ (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * Φ x) volume 0 1 :=
      Continuous.intervalIntegrable (continuous_const.mul hΦ_cont) 0 1
    have hfg_int : IntervalIntegrable
        (fun x : ℝ ↦ AddCircle.fourier (-m) (x : UnitAddCircle) * (g x : ℂ)) volume 0 1 :=
      hgC_int.continuousOn_mul
        ((map_continuous (AddCircle.fourier (-m))).comp (AddCircle.continuous_mk' 1)).continuousOn
    exact (hmul_int.add hfg_int).congr fun x _ ↦ by dsimp only [Φ, Φ']; ring
  have hftc := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le Φ Φ' zero_le_one
    S.countable_toSet hΦ_cont.continuousOn hΦ_deriv hΦ'_int
  have hΦ_per : Φ 1 = Φ 0 := by
    dsimp only [Φ]
    have hcoe : (((1 : ℝ)) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by simp
    rw [hcoe, show ψ 1 = ψ 0 by simpa using hψ_per 0]
  rw [hΦ_per, sub_self] at hftc
  have hsplit := intervalIntegral.integral_add
    (Continuous.intervalIntegrable
      (continuous_const.mul hΦ_cont :
        Continuous fun x ↦ (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * Φ x) 0 1)
    (hgC_int.continuousOn_mul
      ((map_continuous (AddCircle.fourier (-m))).comp (AddCircle.continuous_mk' 1)).continuousOn)
  have hΦ'_eq : ∫ x in (0 : ℝ)..1, Φ' x =
      ∫ x in (0 : ℝ)..1, ((-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * Φ x +
        AddCircle.fourier (-m) (x : UnitAddCircle) * (g x : ℂ)) :=
    intervalIntegral.integral_congr fun x _ ↦ by dsimp only [Φ, Φ']; ring
  rw [hΦ'_eq] at hftc
  change (∫ x in (0 : ℝ)..1, (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * Φ x +
      AddCircle.fourier (-m) (x : UnitAddCircle) * (g x : ℂ)) = _ at hsplit
  rw [hsplit] at hftc
  have hcoeff : AddCircle.fourierCoeff Ψ m = ∫ x in (0 : ℝ)..1, Φ x := by
    rw [AddCircle.fourierCoeff_eq_intervalIntegral Ψ m 0, zero_add, div_one, one_smul]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      simp [Ψ, Φ, liftPeriodicCont_coe hψ_per hψ_cont x]
  have hcmul : (∫ x in (0 : ℝ)..1,
      ((fun _ : ℝ ↦ (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))) * Φ) x) =
      (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * AddCircle.fourierCoeff Ψ m := by
    rw [show (fun x ↦ ((fun _ : ℝ ↦ (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))) * Φ) x) =
        fun x ↦ (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * Φ x from rfl,
      intervalIntegral.integral_const_mul, ← hcoeff]
  rw [hcmul] at hftc
  change (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * AddCircle.fourierCoeff Ψ m +
      ∫ x in (0 : ℝ)..1, AddCircle.fourier (-m) (x : UnitAddCircle) * (g x : ℂ) = 0 at hftc
  linear_combination -hftc

private lemma norm_fourierCoeff_le_of_bv_deriv_Ico {ψ : ℝ → ℝ} (hψ_per : Function.Periodic ψ 1)
    (hψ_cont : Continuous ψ) {S : Finset ℝ} {h : ℝ → ℝ}
    (hh_bv : BoundedVariationOn h (Set.Ico (0 : ℝ) 1))
    (hderiv : ∀ x ∈ Set.Ico (0 : ℝ) 1 \ (S : Set ℝ), DifferentiableAt ℝ ψ x ∧ deriv ψ x = h x)
    {m : ℤ} (hm : m ≠ 0) :
    ‖AddCircle.fourierCoeff (liftPeriodicCont hψ_per hψ_cont) m‖ ≤
      (eVariationOn h (Set.Ico (0 : ℝ) 1)).toReal / (4 * Real.pi * (m : ℝ) ^ 2) := by
  let Ψ := liftPeriodicCont hψ_per hψ_cont
  let g : ℝ → ℝ := fun x ↦ h (Int.fract x)
  have hg_per : Function.Periodic g 1 := fun x ↦ by simp [g]
  have hg_eq : Set.EqOn g h (Set.Ico (0 : ℝ) 1) := fun x hx ↦ by
    dsimp only [g]; rw [Int.fract_eq_self.mpr hx]
  have hg_var_Ico : eVariationOn g (Set.Ico (0 : ℝ) 1) = eVariationOn h (Set.Ico (0 : ℝ) 1) :=
    eVariationOn.congr hg_eq
  have hg_bv_Ico : BoundedVariationOn g (Set.Ico (0 : ℝ) 1) := by
    rwa [BoundedVariationOn, hg_var_Ico]
  have hg_bv_Icc := (boundedVariationOn_Icc_iff_Ico_of_periodic hg_per).mpr hg_bv_Ico
  have hrel := fourierCoeff_mul_eq_integral_deriv hψ_per hψ_cont hh_bv hderiv m
  have habs : |(m : ℝ)| = (m.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hnorm_rel : (2 * Real.pi * (m.natAbs : ℝ)) * ‖AddCircle.fourierCoeff Ψ m‖ =
      ‖∫ x in (0 : ℝ)..1, AddCircle.fourier (-m) (x : UnitAddCircle) * (g x : ℂ)‖ := by
    rw [← hrel, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast, habs]
  have hk_pos : (0 : ℝ) < (m.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hm
  have hpi_pos : 0 < 2 * Real.pi * (m.natAbs : ℝ) := by positivity
  have hsq : (m.natAbs : ℝ) ^ 2 = (m : ℝ) ^ 2 := by rw [← habs, sq_abs]
  have hmul_le : (2 * Real.pi * (m.natAbs : ℝ)) * ‖AddCircle.fourierCoeff Ψ m‖ ≤
      (2 * (eVariationOn h (Set.Ico (0 : ℝ) 1)).toReal) / (4 * (m.natAbs : ℝ)) := by
    rw [hnorm_rel]
    have hg_toReal : (eVariationOn g (Set.Icc (0 : ℝ) 1)).toReal ≤
        2 * (eVariationOn h (Set.Ico (0 : ℝ) 1)).toReal := by
      rw [← hg_var_Ico]; exact toReal_eVariationOn_Icc_le_two_mul_Ico_of_periodic hg_per hg_bv_Ico
    exact (norm_fourier_integral_le_of_periodic_bv hg_per hg_bv_Icc hm).trans
      (div_le_div_of_nonneg_right hg_toReal (by positivity))
  calc ‖AddCircle.fourierCoeff Ψ m‖
      ≤ ((2 * (eVariationOn h (Set.Ico (0 : ℝ) 1)).toReal) / (4 * (m.natAbs : ℝ))) /
          (2 * Real.pi * (m.natAbs : ℝ)) := (le_div_iff₀' hpi_pos).mpr hmul_le
    _ = (eVariationOn h (Set.Ico (0 : ℝ) 1)).toReal / (4 * Real.pi * (m.natAbs : ℝ) ^ 2) := by
          field_simp [Real.pi_pos.ne', hk_pos.ne']
    _ = (eVariationOn h (Set.Ico (0 : ℝ) 1)).toReal / (4 * Real.pi * (m : ℝ) ^ 2) := by rw [hsq]

/-! ### Helper Lemmas: Exponential Sums Over Irrational Rotations -/

private lemma two_mul_distInt_le_abs_sin_pi_mul (y : ℝ) :
    2 * Real.distInt y ≤ |Real.sin (Real.pi * y)| := by
  obtain ⟨z, hz⟩ := Real.exists_int_distInt_eq y
  have hhalf : Real.distInt y ≤ 1 / 2 := Real.distInt_le_half y
  have hnn : 0 ≤ Real.distInt y := Real.distInt_nonneg y
  have hsin_shift : |Real.sin (Real.pi * y)| = |Real.sin (Real.pi * (y - (z : ℝ)))| := by
    have hsplit : Real.pi * y = Real.pi * (y - (z : ℝ)) + (z : ℝ) * Real.pi := by ring
    rw [hsplit, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have habs_sin : |Real.sin (Real.pi * (y - (z : ℝ)))| = Real.sin (Real.pi * |y - (z : ℝ)|) := by
    have hpi_gt : 0 < Real.pi := Real.pi_pos
    rcases le_total 0 (y - (z : ℝ)) with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg]
      have hle : y - (z : ℝ) ≤ 1 / 2 := (le_abs_self _).trans (hz ▸ hhalf)
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpi_gt.le h0)
        (mul_le_of_le_one_right hpi_gt.le (by linarith))
    · rw [abs_of_nonpos h0, show Real.pi * (y - (z : ℝ)) = -(Real.pi * -(y - (z : ℝ))) by ring,
        Real.sin_neg, abs_neg, abs_of_nonneg]
      have hle : -(y - (z : ℝ)) ≤ 1 / 2 := (neg_le_abs _).trans (hz ▸ hhalf)
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpi_gt.le (neg_nonneg.mpr h0))
        (mul_le_of_le_one_right hpi_gt.le (by linarith))
  rw [hsin_shift, habs_sin, ← hz]
  have hpi_dist : Real.pi * Real.distInt y ≤ Real.pi / 2 :=
    (mul_le_mul_of_nonneg_left hhalf Real.pi_pos.le).trans_eq (by ring)
  have hjord := Real.mul_le_sin (x := Real.pi * Real.distInt y) (mul_nonneg Real.pi_pos.le hnn)
    hpi_dist
  rwa [show 2 / Real.pi * (Real.pi * Real.distInt y) = 2 * Real.distInt y by
    field_simp [Real.pi_pos.ne']] at hjord

private lemma norm_exp_two_pi_I_sub_one (x : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) - 1‖ =
      2 * |Real.sin (Real.pi * x)| := by
  let θ : ℝ := Real.pi * x
  let epos : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let eneg : ℂ := Complex.exp (-((θ : ℂ) * Complex.I))
  have hprod : epos * eneg = 1 := by
    dsimp only [epos, eneg]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = 2 * ((θ : ℂ) * Complex.I) := by
    dsimp only [θ]; push_cast; ring
  have hexp2 : Complex.exp (2 * ((θ : ℂ) * Complex.I)) = epos * epos := by
    dsimp only [epos]; rw [← Complex.exp_add]; ring_nf
  have hfact : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) - 1 =
      epos * ((2 : ℂ) * Complex.I * (Real.sin θ : ℂ)) := by
    rw [h2, hexp2, Complex.ofReal_sin, Complex.sin]
    have hneg_eq : -((θ : ℂ) * Complex.I) = -(θ : ℂ) * Complex.I := by ring
    change epos * epos - 1 =
      epos * (2 * Complex.I * ((Complex.exp (-((θ : ℂ)) * Complex.I) - epos) * Complex.I / 2))
    rw [← hneg_eq]
    calc epos * epos - 1 = epos * epos - epos * eneg := by rw [hprod]
      _ = epos * (2 * Complex.I * ((eneg - epos) * Complex.I / 2)) := by
          rw [show 2 * Complex.I * ((eneg - epos) * Complex.I / 2) =
              (eneg - epos) * (Complex.I * Complex.I) by ring, Complex.I_mul_I]
          ring
  rw [hfact, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_sum_fourier_orbit_le {α : ℝ} (hα : Irrational α) {m : ℤ} (hm : m ≠ 0)
    (q : ℝ) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, AddCircle.fourier m ((((n : ℝ) * α + q : ℝ)) : UnitAddCircle)‖ ≤
      1 / (2 * Real.distInt ((m.natAbs : ℝ) * α)) := by
  let z : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ))
  let w : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((α + q : ℝ) : ℂ))
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((α + q : ℝ) : ℂ) =
      (((2 * Real.pi * (m : ℝ) * (α + q) : ℝ)) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hz_norm : ‖z‖ = 1 := by
    dsimp only [z]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ) =
      (((2 * Real.pi * (m : ℝ) * α : ℝ)) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hgeom_eq :
      (∑ n ∈ Finset.Icc 1 N, AddCircle.fourier m ((((n : ℝ) * α + q : ℝ)) : UnitAddCircle)) =
      w * ∑ j ∈ Finset.range N, z ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun n _ ↦ n - 1)
      (fun n hn ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega))
      (fun n₁ hn₁ n₂ hn₂ h ↦ by
        have := Finset.mem_Icc.mp hn₁; have := Finset.mem_Icc.mp hn₂; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
        by omega⟩) (fun n hn ↦ ?_)
    have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel (Finset.mem_Icc.mp hn).1
    rw [AddCircle.fourier_coe_apply, Complex.ofReal_one, div_one, ← Complex.exp_natCast_mul]
    dsimp only [w, z]; rw [← Complex.exp_add]; congr 1
    have hnR : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast hn1
    push_cast; linear_combination 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ) * hnR.symm
  have hz_sub : ‖z - 1‖ = 2 * |Real.sin (Real.pi * ((m : ℝ) * α))| := by
    have hz_arg : z = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m : ℝ) * α : ℝ) : ℂ)) := by
      dsimp only [z]; push_cast; ring_nf
    rw [hz_arg, norm_exp_two_pi_I_sub_one]
  have hsin_abs : |Real.sin (Real.pi * ((m : ℝ) * α))| =
      |Real.sin (Real.pi * ((m.natAbs : ℝ) * α))| := by
    rcases Int.natAbs_eq m with hm_eq | hm_eq
    · have hmR : (m : ℝ) = (m.natAbs : ℝ) := by rw [← Int.cast_natCast, ← hm_eq]
      rw [hmR]
    · have hmR : (m : ℝ) = -(m.natAbs : ℝ) := by
        rw [← Int.cast_natCast, ← Int.cast_neg, ← hm_eq]
      have harg : Real.pi * ((m : ℝ) * α) = -(Real.pi * ((m.natAbs : ℝ) * α)) := by
        rw [hmR]; ring
      rw [harg, Real.sin_neg, abs_neg]
  have hdist_pos : 0 < Real.distInt ((m.natAbs : ℝ) * α) :=
    PaperLib.Irrational.distInt_pos
      (hα.ratCast_mul (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hm)))
  have hfour_dist : 4 * Real.distInt ((m.natAbs : ℝ) * α) ≤ ‖z - 1‖ := by
    rw [hz_sub, hsin_abs]; linarith [two_mul_distInt_le_abs_sin_pi_mul ((m.natAbs : ℝ) * α)]
  have hz_ne : z ≠ 1 := fun h1 ↦ by
    rw [h1, sub_self, norm_zero] at hfour_dist
    linarith
  have hgeom_sum : ‖∑ j ∈ Finset.range N, z ^ j‖ ≤ 2 / ‖z - 1‖ := by
    rw [geom_sum_eq hz_ne, norm_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz_norm, one_pow, norm_one]; norm_num
  rw [hgeom_eq, norm_mul, hw_norm, one_mul]
  calc ‖∑ j ∈ Finset.range N, z ^ j‖
      ≤ 2 / ‖z - 1‖ := hgeom_sum
    _ ≤ 2 / (4 * Real.distInt ((m.natAbs : ℝ) * α)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hfour_dist
    _ = 1 / (2 * Real.distInt ((m.natAbs : ℝ) * α)) := by field_simp [hdist_pos.ne']; ring

private def intNeZeroEquivBoolNat : {m : ℤ // m ≠ 0} ≃ Bool × ℕ where
  toFun m := (decide (0 < m.val), m.val.natAbs - 1)
  invFun p :=
    if p.1 then ⟨((p.2 + 1 : ℕ) : ℤ), by omega⟩ else ⟨-((p.2 + 1 : ℕ) : ℤ), by omega⟩
  left_inv m := by
    apply Subtype.ext
    have hpos_abs : 1 ≤ m.val.natAbs := Int.natAbs_pos.mpr m.property
    rcases Int.natAbs_eq m.val with hm_eq | hm_eq
    · have hpos : 0 < m.val := by omega
      simp only [hpos, decide_true, ↓reduceIte, ← hm_eq, Nat.sub_add_cancel hpos_abs]
    · have hnneg : ¬ (0 < m.val) := by omega
      simp only [hnneg, decide_false, Bool.false_eq_true, ↓reduceIte,
        Nat.sub_add_cancel hpos_abs, ← hm_eq]
  right_inv p := by
    rcases p with ⟨b, k⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast,
        Nat.add_sub_cancel, Prod.mk.injEq, and_true, decide_eq_false_iff_not, not_lt]
      exact Int.neg_nonpos_of_nonneg (Nat.cast_nonneg _)
    · simp only [↓reduceIte, Int.natAbs_natCast, Nat.add_sub_cancel, Prod.mk.injEq, and_true,
        decide_eq_true_eq]
      exact_mod_cast Nat.succ_pos k

private lemma summable_fourierCoeff_of_bv_deriv_Ico {ψ : ℝ → ℝ} (hψ_per : Function.Periodic ψ 1)
    (hψ_cont : Continuous ψ) {S : Finset ℝ} {h : ℝ → ℝ}
    (hh_bv : BoundedVariationOn h (Set.Ico (0 : ℝ) 1))
    (hderiv : ∀ x ∈ Set.Ico (0 : ℝ) 1 \ (S : Set ℝ), DifferentiableAt ℝ ψ x ∧ deriv ψ x = h x) :
    Summable (AddCircle.fourierCoeff (liftPeriodicCont hψ_per hψ_cont)) := by
  let Ψ := liftPeriodicCont hψ_per hψ_cont
  let V : ℝ := (eVariationOn h (Set.Ico (0 : ℝ) 1)).toReal
  refine Summable.of_norm_bounded (g := fun m : ℤ ↦
    if m = 0 then ‖AddCircle.fourierCoeff Ψ 0‖
    else V / (4 * Real.pi) * (1 / |(m : ℝ)| ^ (2 : ℝ))) ?_ ?_
  · have hp : Summable (fun m : ℤ ↦ 1 / |(m : ℝ) + (0 : ℝ)| ^ (2 : ℝ)) :=
      (Real.summable_one_div_int_add_rpow 0 2).mpr one_lt_two
    have hp' : Summable (fun m : ℤ ↦ V / (4 * Real.pi) * (1 / |(m : ℝ)| ^ (2 : ℝ))) := by
      simpa [add_zero] using hp.mul_left (V / (4 * Real.pi))
    refine hp'.congr_cofinite ?_
    change Filter.Eventually (fun m : ℤ ↦
        V / (4 * Real.pi) * (1 / |(m : ℝ)| ^ (2 : ℝ)) =
          if m = 0 then ‖AddCircle.fourierCoeff Ψ 0‖
          else V / (4 * Real.pi) * (1 / |(m : ℝ)| ^ (2 : ℝ)))
      Filter.cofinite
    rw [Filter.eventually_cofinite]
    refine (Set.finite_singleton (0 : ℤ)).subset fun m hm ↦ ?_
    rw [Set.mem_ofPred_eq] at hm
    by_contra h0
    have hm0 : m ≠ 0 := fun h ↦ h0 (by simp [h])
    exact hm (by simp [hm0])
  · intro m; by_cases hm : m = 0
    · simp [hm, Ψ]
    · rw [ite_eq_right hm, Real.rpow_two, sq_abs]
      simpa [Ψ, V, div_mul_eq_div_mul_one_div, mul_div_assoc] using
        norm_fourierCoeff_le_of_bv_deriv_Ico hψ_per hψ_cont hh_bv hderiv hm

/-! ### Quantitative Diophantine Series Birkhoff Bounds -/

/-- **Quantitative Diophantine series Birkhoff bound (`[0, 1)` variation form)**:
if `ψ : ℝ → ℝ` is `1`-periodic, continuous, and differentiable off a finite set `S` on `[0, 1)`
with derivative `h` of bounded variation on `[0, 1)`, then for every irrational `α` with
`∑_{m=1}^∞ 1 / (m^2 * ‖m α‖) < ∞`, every `N : ℕ`, and every `q : ℝ`,
`|S_N(ψ, α, q)| ≤ (Var_{[0, 1)}(h) / (4 * π)) * ∑' m : ℕ, 1 / ((m + 1)^2 * ‖(m + 1) α‖)`. -/
theorem abs_periodicBirkhoffSum_le_of_bv_deriv_Ico {ψ : ℝ → ℝ} (hψ_per : Function.Periodic ψ 1)
    (hψ_cont : Continuous ψ) {S : Finset ℝ} {h : ℝ → ℝ}
    (hh_bv : BoundedVariationOn h (Set.Ico (0 : ℝ) 1))
    (hderiv : ∀ x ∈ Set.Ico (0 : ℝ) 1 \ (S : Set ℝ), DifferentiableAt ℝ ψ x ∧ deriv ψ x = h x)
    {α : ℝ} (hα : Irrational α)
    (hsum : Summable fun m : ℕ ↦
      1 / (((m + 1 : ℕ) : ℝ) ^ 2 * Real.distInt (((m + 1 : ℕ) : ℝ) * α)))
    (N : ℕ) (q : ℝ) :
    |periodicBirkhoffSum ψ α q N| ≤
      ((eVariationOn h (Set.Ico (0 : ℝ) 1)).toReal / (4 * Real.pi)) *
        ∑' m : ℕ, 1 / (((m + 1 : ℕ) : ℝ) ^ 2 * Real.distInt (((m + 1 : ℕ) : ℝ) * α)) := by
  -- Step 1: expand `ψ` in its absolutely convergent Fourier series and subtract the `m = 0` mean.
  let Ψ := liftPeriodicCont hψ_per hψ_cont
  let V : ℝ := (eVariationOn h (Set.Ico (0 : ℝ) 1)).toReal
  have hcoeff_sum : Summable (AddCircle.fourierCoeff Ψ) :=
    summable_fourierCoeff_of_bv_deriv_Ico hψ_per hψ_cont hh_bv hderiv
  have hpt : ∀ x : ℝ,
      HasSum (fun m : ℤ ↦ AddCircle.fourierCoeff Ψ m * AddCircle.fourier m (x : UnitAddCircle))
        (ψ x : ℂ) := fun x ↦ by
    have hs := AddCircle.hasSum_fourier_series_apply_of_summable hcoeff_sum (x : UnitAddCircle)
    rw [liftPeriodicCont_coe hψ_per hψ_cont x] at hs; simpa [smul_eq_mul] using hs
  let term : ℤ → ℂ := fun m ↦ AddCircle.fourierCoeff Ψ m *
    ∑ n ∈ Finset.Icc 1 N, AddCircle.fourier m ((((n : ℝ) * α + q : ℝ)) : UnitAddCircle)
  have hsum_orbit : HasSum term (∑ n ∈ Finset.Icc 1 N, (ψ ((n : ℝ) * α + q) : ℂ)) := by
    have hs := hasSum_sum (s := Finset.Icc 1 N) fun n _ ↦ hpt ((n : ℝ) * α + q)
    exact hs.congr_fun fun m ↦ by simp [term, Finset.mul_sum]
  have hterm0 : term 0 = ((N : ℝ) * ∫ x in Set.Ico (0 : ℝ) 1, ψ x : ℂ) := by
    dsimp only [term]
    have hf0 : AddCircle.fourierCoeff Ψ 0 = (∫ x in Set.Ico (0 : ℝ) 1, ψ x : ℂ) := by
      rw [AddCircle.fourierCoeff_eq_intervalIntegral Ψ 0 0, zero_add, div_one, one_smul]
      have hcongr : (∫ x in (0 : ℝ)..1,
            AddCircle.fourier (-0) (x : UnitAddCircle) • Ψ (x : UnitAddCircle)) =
          ∫ x in (0 : ℝ)..1, (ψ x : ℂ) := intervalIntegral.integral_congr fun x _ ↦ by
        simp [Ψ, liftPeriodicCont_coe hψ_per hψ_cont x]
      rw [hcongr, intervalIntegral.integral_of_le zero_le_one,
        ← MeasureTheory.setIntegral_congr_set Ico_ae_eq_Ioc, integral_complex_ofReal]
    have hsum1 : (∑ n ∈ Finset.Icc 1 N,
        AddCircle.fourier 0 ((((n : ℝ) * α + q : ℝ)) : UnitAddCircle)) = (N : ℂ) := by
      simp [Nat.card_Icc]
    rw [hf0, hsum1, mul_comm]; norm_cast
  -- Step 2: majorize each `m ≠ 0` Fourier-sum term by `(V / (8π)) / (|m|^2 * ‖|m| α‖)` and sum.
  let maj : {m : ℤ // m ≠ 0} → ℝ := fun m ↦
    (V / (8 * Real.pi)) *
      (1 / (((m.val.natAbs : ℝ)) ^ 2 * Real.distInt ((m.val.natAbs : ℝ) * α)))
  have hterm_le : ∀ m : {m : ℤ // m ≠ 0}, ‖term m.val‖ ≤ maj m := fun m ↦ by
    dsimp only [term, maj]; rw [norm_mul]
    have hfc := norm_fourierCoeff_le_of_bv_deriv_Ico hψ_per hψ_cont hh_bv hderiv m.property
    have horb := norm_sum_fourier_orbit_le hα m.property q N
    have hsq : (m.val : ℝ) ^ 2 = (m.val.natAbs : ℝ) ^ 2 := by
      have : |(m.val : ℝ)| = (m.val.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [← sq_abs, this]
    have hk_pos : (0 : ℝ) < (m.val.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr m.property
    have hd_pos : 0 < Real.distInt ((m.val.natAbs : ℝ) * α) :=
      PaperLib.Irrational.distInt_pos
        (hα.ratCast_mul (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr m.property)))
    calc ‖AddCircle.fourierCoeff Ψ m.val‖ *
            ‖∑ n ∈ Finset.Icc 1 N,
              AddCircle.fourier m.val ((((n : ℝ) * α + q : ℝ)) : UnitAddCircle)‖
        ≤ (V / (4 * Real.pi * (m.val : ℝ) ^ 2)) *
            (1 / (2 * Real.distInt ((m.val.natAbs : ℝ) * α))) :=
          mul_le_mul hfc horb (norm_nonneg _) (by positivity)
      _ = (V / (8 * Real.pi)) *
            (1 / ((m.val.natAbs : ℝ) ^ 2 * Real.distInt ((m.val.natAbs : ℝ) * α))) := by
          rw [hsq]; field_simp [Real.pi_pos.ne', hk_pos.ne', hd_pos.ne']; ring
  let majBool : Bool × ℕ → ℝ := fun p ↦
    (V / (8 * Real.pi)) *
      (1 / (((p.2 + 1 : ℕ) : ℝ) ^ 2 * Real.distInt (((p.2 + 1 : ℕ) : ℝ) * α)))
  have hmaj_comp : maj = majBool ∘ intNeZeroEquivBoolNat := by
    ext ⟨m, hm⟩
    change (V / (8 * Real.pi)) * (1 / (((m.natAbs : ℝ)) ^ 2 * Real.distInt ((m.natAbs : ℝ) * α))) =
      (V / (8 * Real.pi)) *
        (1 / (((m.natAbs - 1 + 1 : ℕ) : ℝ) ^ 2 * Real.distInt (((m.natAbs - 1 + 1 : ℕ) : ℝ) * α)))
    rw [Nat.sub_add_cancel (Int.natAbs_pos.mpr hm)]
  have hmajBool_sum : Summable majBool := by
    rw [summable_prod_of_nonneg fun p ↦ by
      dsimp only [majBool]; exact mul_nonneg (by positivity) (div_nonneg zero_le_one
        (mul_nonneg (sq_nonneg _) (Real.distInt_nonneg _)))]
    exact ⟨fun _ ↦ hsum.mul_left _, (hasSum_fintype _).summable⟩
  have hmaj_sum : Summable maj := hmaj_comp ▸ intNeZeroEquivBoolNat.summable_iff.mpr hmajBool_sum
  have hsub_norm : Summable (fun m : {m : ℤ // m ≠ 0} ↦ ‖term m.val‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj_sum
  have hsplit_zero : (∑' m : ℤ, term m) = term 0 + ∑' m : {m : ℤ // m ≠ 0}, term m.val := by
    refine (hsum_orbit.summable.tsum_eq_add_tsum_ite 0).trans ?_
    congr 1
    rw [← Equiv.tsum_eq (Equiv.refl {m : ℤ // m ≠ 0}) (fun m : {m : ℤ // m ≠ 0} ↦ term m.val)]
    change (∑' m : ℤ, if m = 0 then 0 else term m) = ∑' m : {m : ℤ | m ≠ 0}, term m.val
    rw [tsum_subtype {m : ℤ | m ≠ 0} term]
    refine tsum_congr fun m ↦ ?_
    by_cases hm0 : m = 0 <;> simp [hm0]
  have hbirk_eq :
      ((periodicBirkhoffSum ψ α q N : ℝ) : ℂ) = ∑' m : {m : ℤ // m ≠ 0}, term m.val := by
    rw [periodicBirkhoffSum_def, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_sum]
    have hterm0' : (((N : ℝ) * ∫ x in Set.Ico (0 : ℝ) 1, ψ x : ℝ) : ℂ) = term 0 := by
      rw [hterm0, Complex.ofReal_mul]
    rw [hterm0', ← hsum_orbit.tsum_eq, hsplit_zero, add_sub_cancel_left]
  have htsum_maj : (∑' m : {m : ℤ // m ≠ 0}, maj m) =
      (V / (4 * Real.pi)) *
        ∑' m : ℕ, 1 / (((m + 1 : ℕ) : ℝ) ^ 2 * Real.distInt (((m + 1 : ℕ) : ℝ) * α)) := by
    rw [hmaj_comp]
    change (∑' m : {m : ℤ // m ≠ 0}, majBool (intNeZeroEquivBoolNat m)) = _
    rw [intNeZeroEquivBoolNat.tsum_eq majBool,
      hmajBool_sum.tsum_prod' (fun _ ↦ hsum.mul_left _), tsum_fintype]
    simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton, majBool, tsum_mul_left]; ring
  calc |periodicBirkhoffSum ψ α q N|
      = ‖((periodicBirkhoffSum ψ α q N : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
    _ = ‖∑' m : {m : ℤ // m ≠ 0}, term m.val‖ := by rw [hbirk_eq]
    _ ≤ ∑' m : {m : ℤ // m ≠ 0}, ‖term m.val‖ := norm_tsum_le_tsum_norm hsub_norm
    _ ≤ ∑' m : {m : ℤ // m ≠ 0}, maj m := hsub_norm.tsum_le_tsum hterm_le hmaj_sum
    _ = (V / (4 * Real.pi)) *
          ∑' m : ℕ, 1 / (((m + 1 : ℕ) : ℝ) ^ 2 * Real.distInt (((m + 1 : ℕ) : ℝ) * α)) :=
        htsum_maj

/-- **Quantitative Diophantine series Birkhoff bound**: for `1`-periodic continuous `ψ : ℝ → ℝ`
differentiable off a finite set `S` on `[0, 1)` with derivative `h` of bounded variation on
`[0, 1]`, irrational `α`, and summable `∑_{m=1}^∞ 1 / (m^2 * ‖m α‖)`,
`|S_N(ψ, α, q)| ≤ ((sup_{t ∈ [0, 1]} |h(t)| + Var_{[0, 1]}(h)) / π^2) *`
`∑_{m=1}^∞ 1 / (m^2 * ‖m α‖)`. -/
theorem abs_periodicBirkhoffSum_le_of_bv_deriv {ψ : ℝ → ℝ} (hψ_per : Function.Periodic ψ 1)
    (hψ_cont : Continuous ψ) {S : Finset ℝ} {h : ℝ → ℝ}
    (hh_bv : BoundedVariationOn h (Set.Icc (0 : ℝ) 1))
    (hderiv : ∀ x ∈ Set.Ico (0 : ℝ) 1 \ (S : Set ℝ), DifferentiableAt ℝ ψ x ∧ deriv ψ x = h x)
    {α : ℝ} (hα : Irrational α)
    (hsum : Summable fun m : ℕ ↦
      1 / (((m + 1 : ℕ) : ℝ) ^ 2 * Real.distInt (((m + 1 : ℕ) : ℝ) * α)))
    (N : ℕ) (q : ℝ) :
    |periodicBirkhoffSum ψ α q N| ≤
      ((sSup ((|h ·|) '' Set.Icc (0 : ℝ) 1) + (eVariationOn h (Set.Icc (0 : ℝ) 1)).toReal) /
          Real.pi ^ 2) *
        ∑' m : ℕ, 1 / (((m + 1 : ℕ) : ℝ) ^ 2 * Real.distInt (((m + 1 : ℕ) : ℝ) * α)) := by
  have hbase := abs_periodicBirkhoffSum_le_of_bv_deriv_Ico hψ_per hψ_cont
    (hh_bv.mono Set.Ico_subset_Icc_self) hderiv hα hsum N q
  have hvar_le : (eVariationOn h (Set.Ico (0 : ℝ) 1)).toReal ≤
      (eVariationOn h (Set.Icc (0 : ℝ) 1)).toReal :=
    ENNReal.toReal_mono hh_bv (eVariationOn.mono h Set.Ico_subset_Icc_self)
  have hbdd : BddAbove ((|h ·|) '' Set.Icc (0 : ℝ) 1) := by
    refine ⟨|h 0| + (eVariationOn h (Set.Icc (0 : ℝ) 1)).toReal, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hd := hh_bv.dist_le ht ⟨le_rfl, zero_le_one⟩; rw [Real.dist_eq] at hd
    linarith [abs_sub_abs_le_abs_sub (h t) (h 0)]
  have hsup_nonneg : 0 ≤ sSup ((|h ·|) '' Set.Icc (0 : ℝ) 1) :=
    (abs_nonneg (h 0)).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hpi_sq_lt : Real.pi ^ 2 ≤ 4 * Real.pi := by nlinarith [Real.pi_pos, Real.pi_le_four]
  have htsum_nonneg : 0 ≤ ∑' m : ℕ,
      1 / (((m + 1 : ℕ) : ℝ) ^ 2 * Real.distInt (((m + 1 : ℕ) : ℝ) * α)) :=
    tsum_nonneg fun _ ↦ div_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (Real.distInt_nonneg _))
  have hcoeff_le : (eVariationOn h (Set.Ico (0 : ℝ) 1)).toReal / (4 * Real.pi) ≤
      (sSup ((|h ·|) '' Set.Icc (0 : ℝ) 1) + (eVariationOn h (Set.Icc (0 : ℝ) 1)).toReal) /
        Real.pi ^ 2 :=
    (div_le_div_of_nonneg_left ENNReal.toReal_nonneg (sq_pos_of_pos Real.pi_pos) hpi_sq_lt).trans
      (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
  exact hbase.trans (mul_le_mul_of_nonneg_right hcoeff_le htsum_nonneg)

/-! ### Metric Diophantine Convergence and Almost-Everywhere Birkhoff Bounds -/

private lemma nat_le_two_mul_pow_div_two (n : ℕ) : n ≤ 2 * 2 ^ (n / 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · decide
    · decide
    · decide
    · have hdiv : (n + 3) / 2 = (n + 1) / 2 + 1 := by omega
      have hprev := ih (n + 1) (by omega); rw [hdiv, pow_succ]; omega

private lemma nat_log_two_le_two_mul_rpow_half (k : ℕ) (hk : 1 ≤ k) :
    (Nat.log 2 k : ℝ) ≤ 2 * (k : ℝ) ^ (1 / 2 : ℝ) := by
  let n := Nat.log 2 k
  have hpow_le : (2 ^ (n / 2)) ^ 2 ≤ k :=
    ((pow_mul 2 (n / 2) 2).symm.trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.div_mul_le_self n 2))).trans (Nat.pow_log_le_self 2 (by omega))
  have hpowR : ((2 ^ (n / 2) : ℕ) : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by exact_mod_cast hpow_le)
  have hn : (n : ℝ) ≤ 2 * ((2 ^ (n / 2) : ℕ) : ℝ) := by
    exact_mod_cast nat_le_two_mul_pow_div_two n
  linarith

private lemma lintegral_dyadic_layer_cake_bound (m : ℕ) :
    (∫⁻ α, ∑ j ∈ Finset.range (2 * (Nat.log 2 (m + 1) + 1)),
        ({θ ∈ Set.Icc (0 : ℝ) 1 | Real.distInt (θ * ((m + 1 : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) ^ j} :
          Set ℝ).indicator
          (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (j + 1) / ((m + 1 : ℕ) : ℝ) ^ 2)) α) ≤
      ENNReal.ofReal
        (16 * ((m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) + 16 * ((m + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) := by
  let J : ℕ := 2 * (Nat.log 2 (m + 1) + 1)
  let A : ℕ → Set ℝ := fun j ↦
    {θ ∈ Set.Icc (0 : ℝ) 1 | Real.distInt (θ * ((m + 1 : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) ^ j}
  have hA_meas : ∀ j, MeasurableSet (A j) := fun j ↦ measurableSet_Icc.inter
    (isClosed_le (Real.continuous_distInt.comp (continuous_id.mul continuous_const))
      continuous_const |>.measurableSet)
  let k : ℝ := ((m + 1 : ℕ) : ℝ)
  have hk_pos : 0 < k := by positivity
  rw [lintegral_finsetSum _ fun j _ ↦ measurable_const.indicator (hA_meas j)]
  have hterm_le : ∀ j ∈ Finset.range J,
      (∫⁻ α, (A j).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (j + 1) / k ^ 2)) α) ≤
        ENNReal.ofReal (4 / k ^ 2) := fun j _ ↦ by
    rw [lintegral_indicator (hA_meas j), setLIntegral_const]
    have hvol := Real.volume_setOf_distInt_mul_le (m + 1) (Nat.succ_pos m)
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j)
    calc ENNReal.ofReal ((2 : ℝ) ^ (j + 1) / k ^ 2) * volume (A j)
        ≤ ENNReal.ofReal ((2 : ℝ) ^ (j + 1) / k ^ 2) *
            ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ j) := mul_le_mul_of_nonneg_left hvol bot_le
      _ = ENNReal.ofReal (((2 : ℝ) ^ (j + 1) / k ^ 2) * (2 * (1 / 2 : ℝ) ^ j)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (4 / k ^ 2) := by
          congr 1; rw [one_div_pow, pow_succ]
          field_simp [hk_pos.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) j).ne']; ring
  calc (∑ j ∈ Finset.range J,
          ∫⁻ α, (A j).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (j + 1) / k ^ 2)) α)
      ≤ ∑ _ ∈ Finset.range J, ENNReal.ofReal (4 / k ^ 2) := Finset.sum_le_sum hterm_le
    _ = ENNReal.ofReal ((J : ℝ) * (4 / k ^ 2)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (16 * k ^ (-(3 / 2 : ℝ)) + 16 * k ^ (-(2 : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hlog := nat_log_two_le_two_mul_rpow_half (m + 1) (Nat.succ_pos m)
        have hJ_le : (J : ℝ) ≤ 4 * k ^ (1 / 2 : ℝ) + 4 := by
          have hJ_nat : (J : ℝ) = 2 * ((Nat.log 2 (m + 1) : ℝ) + 1) := by
            dsimp only [J]; push_cast; ring
          rw [hJ_nat]
          change _ ≤ 4 * ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) + 4
          linarith
        have hbound := mul_le_mul_of_nonneg_right hJ_le (by positivity : 0 ≤ 4 / k ^ 2)
        rw [show (4 * k ^ (1 / 2 : ℝ) + 4) * (4 / k ^ 2) =
            16 * (k ^ (1 / 2 : ℝ) / k ^ 2) + 16 * (1 / k ^ 2) by ring,
          show k ^ (1 / 2 : ℝ) / k ^ 2 = k ^ (-(3 / 2 : ℝ)) by
            rw [← Real.rpow_two, ← Real.rpow_sub hk_pos]; norm_num,
          show 1 / k ^ 2 = k ^ (-(2 : ℝ)) by
            rw [one_div, Real.rpow_neg hk_pos.le, Real.rpow_two]] at hbound
        exact hbound

private lemma ofReal_inv_sq_mul_distInt_le_layer_cake {m : ℕ} {α : ℝ}
    (hα_Icc : α ∈ Set.Icc (0 : ℝ) 1)
    (hgt : ((m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) < Real.distInt (α * ((m + 1 : ℕ) : ℝ))) :
    ENNReal.ofReal (1 / (((m + 1 : ℕ) : ℝ) ^ 2 * Real.distInt (((m + 1 : ℕ) : ℝ) * α))) ≤
      ∑ j ∈ Finset.range (2 * (Nat.log 2 (m + 1) + 1)),
        ({θ ∈ Set.Icc (0 : ℝ) 1 | Real.distInt (θ * ((m + 1 : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) ^ j} :
          Set ℝ).indicator
          (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (j + 1) / ((m + 1 : ℕ) : ℝ) ^ 2)) α := by
  let J : ℕ := 2 * (Nat.log 2 (m + 1) + 1)
  let A : ℕ → Set ℝ := fun j ↦
    {θ ∈ Set.Icc (0 : ℝ) 1 | Real.distInt (θ * ((m + 1 : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) ^ j}
  let d : ℝ := Real.distInt (α * ((m + 1 : ℕ) : ℝ))
  have hd_comm : Real.distInt (((m + 1 : ℕ) : ℝ) * α) = d := by dsimp [d]; rw [mul_comm]
  have hpow_J : (1 / 2 : ℝ) ^ J < d := by
    have hp1 : m + 1 < 2 ^ (Nat.log 2 (m + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) (m + 1)
    have hp2N : (m + 1) ^ 2 < 2 ^ J := by
      rw [show 2 ^ J = (2 ^ (Nat.log 2 (m + 1) + 1)) ^ 2 by
        dsimp only [J]; rw [mul_comm, pow_mul]]
      exact Nat.pow_lt_pow_left hp1 (by decide)
    have hp2 : ((m + 1 : ℕ) : ℝ) ^ 2 < ((2 ^ J : ℕ) : ℝ) := by exact_mod_cast hp2N
    have hinv1 : (1 / 2 : ℝ) ^ J < 1 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
      rw [one_div_pow]; exact one_div_lt_one_div_of_lt (by positivity) (by simpa using hp2)
    have hinv2 : 1 / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have hk1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      rw [one_div, ← Real.rpow_two, ← Real.rpow_neg (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
    exact (hinv1.trans_le hinv2).trans hgt
  have hex_j : ∃ j : ℕ, (1 / 2 : ℝ) ^ (j + 1) < d := by
    refine ⟨J - 1, ?_⟩
    rwa [Nat.sub_add_cancel (by dsimp [J]; omega : 1 ≤ J)]
  classical
  let j₀ := Nat.find hex_j
  have hj₀_spec : (1 / 2 : ℝ) ^ (j₀ + 1) < d := Nat.find_spec hex_j
  have hj₀_lt : j₀ < J := by
    by_contra hge
    have hle_pow : (1 / 2 : ℝ) ^ j₀ ≤ (1 / 2 : ℝ) ^ J :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_of_not_lt hge)
    rcases eq_zero_or_pos j₀ with hj0 | hjpos
    · dsimp [J] at hge; omega
    · have hmin : ¬ ((1 / 2 : ℝ) ^ ((j₀ - 1) + 1) < d) :=
        Nat.find_min hex_j (Nat.sub_lt hjpos zero_lt_one)
      rw [Nat.sub_add_cancel hjpos] at hmin; linarith
  have hd_le_pow : d ≤ (1 / 2 : ℝ) ^ j₀ := by
    rcases eq_zero_or_pos j₀ with hj0 | hjpos
    · rw [hj0, pow_zero]; exact (Real.distInt_le_half _).trans (by norm_num)
    · have hmin : ¬ ((1 / 2 : ℝ) ^ ((j₀ - 1) + 1) < d) :=
        Nat.find_min hex_j (Nat.sub_lt hjpos zero_lt_one)
      rw [Nat.sub_add_cancel hjpos] at hmin; exact not_lt.mp hmin
  have hinv_d : 1 / d ≤ (2 : ℝ) ^ (j₀ + 1) := by
    have hpow_eq : (1 / 2 : ℝ) ^ (j₀ + 1) = ((2 : ℝ) ^ (j₀ + 1))⁻¹ := by
      rw [one_div, inv_pow]
    have hspec' : ((2 : ℝ) ^ (j₀ + 1))⁻¹ < d := hpow_eq ▸ hj₀_spec
    rw [one_div]
    exact inv_le_of_inv_le₀ (by positivity) hspec'.le
  have hval_le : 1 / (((m + 1 : ℕ) : ℝ) ^ 2 * d) ≤
      (2 : ℝ) ^ (j₀ + 1) / ((m + 1 : ℕ) : ℝ) ^ 2 := by
    rw [show 1 / (((m + 1 : ℕ) : ℝ) ^ 2 * d) = (1 / d) / ((m + 1 : ℕ) : ℝ) ^ 2 by ring]
    exact div_le_div_of_nonneg_right hinv_d (sq_nonneg _)
  rw [hd_comm]
  have hmemA : α ∈ A j₀ := ⟨hα_Icc, hd_le_pow⟩
  calc ENNReal.ofReal (1 / (((m + 1 : ℕ) : ℝ) ^ 2 * d))
      ≤ ENNReal.ofReal ((2 : ℝ) ^ (j₀ + 1) / ((m + 1 : ℕ) : ℝ) ^ 2) :=
        ENNReal.ofReal_le_ofReal hval_le
    _ = (A j₀).indicator
          (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (j₀ + 1) / ((m + 1 : ℕ) : ℝ) ^ 2)) α :=
        (Set.indicator_of_mem hmemA
          (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (j₀ + 1) / ((m + 1 : ℕ) : ℝ) ^ 2))).symm
    _ ≤ ∑ j ∈ Finset.range J, (A j).indicator
          (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (j + 1) / ((m + 1 : ℕ) : ℝ) ^ 2)) α := by
        let fG : ℕ → ℝ≥0∞ := fun j ↦
          (A j).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (j + 1) / ((m + 1 : ℕ) : ℝ) ^ 2)) α
        exact Finset.single_le_sum (f := fG) (fun _ _ ↦ bot_le) (Finset.mem_range.mpr hj₀_lt)

/-- **Metric Diophantine series convergence on `[0, 1)`**: for Lebesgue-almost every `α ∈ [0, 1)`,
`∑_{m=1}^∞ 1 / (m^2 * ‖m α‖) < ∞`. -/
theorem ae_restrict_Ico_summable_inv_sq_mul_distInt :
    ∀ᵐ α ∂volume.restrict (Set.Ico (0 : ℝ) 1),
      Summable fun m : ℕ ↦
        1 / (((m + 1 : ℕ) : ℝ) ^ 2 * Real.distInt (((m + 1 : ℕ) : ℝ) * α)) := by
  -- Step 1: discard the Borel–Cantelli null set where `‖m α‖ ≤ m^(-3/2)` infinitely often.
  let B : ℕ → Set ℝ := fun m ↦
    {α ∈ Set.Icc (0 : ℝ) 1 |
      Real.distInt (α * ((m + 1 : ℕ) : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))}
  have hB_sum : (∑' m : ℕ, volume (B m)) ≠ ⊤ := by
    have hrpow : Summable (fun m : ℕ ↦ 2 * ((m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
      ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))).mul_left 2
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun m ↦
      Real.volume_setOf_distInt_mul_le (m + 1) (Nat.succ_pos m) (by positivity))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hrpow]; exact ENNReal.ofReal_ne_top
  have hB_null : volume (limsup B atTop) = 0 := measure_limsup_atTop_eq_zero hB_sum
  -- Step 2: integrate the dyadic layer-cake majorant `G m` and conclude by Tonelli.
  let J : ℕ → ℕ := fun m ↦ 2 * (Nat.log 2 (m + 1) + 1)
  let A : ℕ → ℕ → Set ℝ := fun m j ↦
    {θ ∈ Set.Icc (0 : ℝ) 1 | Real.distInt (θ * ((m + 1 : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) ^ j}
  have hA_meas : ∀ m j, MeasurableSet (A m j) := fun m j ↦ measurableSet_Icc.inter
    (isClosed_le (Real.continuous_distInt.comp (continuous_id.mul continuous_const))
      continuous_const |>.measurableSet)
  let G : ℕ → ℝ → ℝ≥0∞ := fun m α ↦
    ∑ j ∈ Finset.range (J m),
      (A m j).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (j + 1) / ((m + 1 : ℕ) : ℝ) ^ 2)) α
  have hG_meas : ∀ m, Measurable (G m) := fun m ↦
    Finset.measurable_sum _ fun j _ ↦ measurable_const.indicator (hA_meas m j)
  have htsum_G_lt_top : (∫⁻ α, ∑' m : ℕ, G m α) < ⊤ := by
    rw [lintegral_tsum (fun m ↦ (hG_meas m).aemeasurable)]
    have hmaj_sum : Summable (fun m : ℕ ↦
        16 * ((m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) + 16 * ((m + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) :=
      (((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))).mul_left 16).add
        (((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))).mul_left 16)
    refine lt_of_le_of_lt (tsum_le_tsum lintegral_dyadic_layer_cake_bound) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hmaj_sum]
    exact ENNReal.ofReal_lt_top
  have hae_G : ∀ᵐ α : ℝ, (∑' m : ℕ, G m α) < ⊤ :=
    ae_lt_top (Measurable.tsum hG_meas) htsum_G_lt_top.ne
  have hae_B : ∀ᵐ α : ℝ, α ∉ limsup B atTop := by simpa [ae_iff] using hB_null
  -- Step 3: for a.e. `α ∈ [0, 1)`, majorize the tail `m ≥ M` pointwise by `G m α`.
  rw [ae_restrict_iff' measurableSet_Ico]
  filter_upwards [hae_G, hae_B] with α hα_G hα_B hα_Ico
  rw [mem_limsup_iff_frequently_mem, Filter.not_frequently, Filter.eventually_atTop] at hα_B
  obtain ⟨M, hM⟩ := hα_B
  rw [← summable_nat_add_iff M]
  have hα_Icc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα_Ico.1, hα_Ico.2.le⟩
  have hpt_le : ∀ r : ℕ, ENNReal.ofReal (1 / (((r + M + 1 : ℕ) : ℝ) ^ 2 *
      Real.distInt (((r + M + 1 : ℕ) : ℝ) * α))) ≤ G (r + M) α := fun r ↦ by
    have hnotB := hM (r + M) (Nat.le_add_left M r)
    have hgt : (((r + M + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) <
        Real.distInt (α * ((r + M + 1 : ℕ) : ℝ)) := by
      by_contra hle; exact hnotB ⟨hα_Icc, not_lt.mp hle⟩
    rw [show r + M + 1 = (r + M) + 1 by omega]
    exact ofReal_inv_sq_mul_distInt_le_layer_cake hα_Icc hgt
  have htsum_ne : (∑' r : ℕ, ENNReal.ofReal
      (1 / (((r + M + 1 : ℕ) : ℝ) ^ 2 * Real.distInt (((r + M + 1 : ℕ) : ℝ) * α)))) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hpt_le)
    have hinj : Function.Injective (fun r : ℕ ↦ r + M) := fun _ _ h ↦ by
      dsimp only at h; omega
    exact ((tsum_comp_le_tsum_of_injective hinj (fun k ↦ G k α)).trans_lt hα_G).ne
  exact (ENNReal.summable_toReal htsum_ne).congr fun r ↦ ENNReal.toReal_ofReal
    (div_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (Real.distInt_nonneg _)))

/-- **Metric Diophantine series convergence on `ℝ`**: for Lebesgue-almost every `α : ℝ`,
`∑_{m=1}^∞ 1 / (m^2 * ‖m α‖) < ∞`. -/
theorem ae_volume_summable_inv_sq_mul_distInt :
    ∀ᵐ α : ℝ,
      Summable fun m : ℕ ↦
        1 / (((m + 1 : ℕ) : ℝ) ^ 2 * Real.distInt (((m + 1 : ℕ) : ℝ) * α)) := by
  let S : Set ℝ := {α : ℝ | ¬ Summable fun m : ℕ ↦
    1 / (((m + 1 : ℕ) : ℝ) ^ 2 * Real.distInt (((m + 1 : ℕ) : ℝ) * α))}
  rw [ae_iff]; change volume S = 0
  have hIco_null : volume (S ∩ Set.Ico (0 : ℝ) 1) = 0 := by
    have h := ae_restrict_Ico_summable_inv_sq_mul_distInt
    rw [ae_restrict_iff' measurableSet_Ico, ae_iff] at h
    have hset : S ∩ Set.Ico (0 : ℝ) 1 =
        {a | ¬ (a ∈ Set.Ico (0 : ℝ) 1 → Summable fun m : ℕ ↦
          1 / (((m + 1 : ℕ) : ℝ) ^ 2 * Real.distInt (((m + 1 : ℕ) : ℝ) * a)))} := by
      ext α; simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Classical.not_imp, and_comm]
    rwa [hset]
  have hsub : S ⊆ ⋃ z : ℤ, (· + (z : ℝ)) ⁻¹' (S ∩ Set.Ico (0 : ℝ) 1) := fun α hα ↦ by
    refine Set.mem_iUnion.mpr ⟨-⌊α⌋, ?_⟩
    rw [Set.mem_preimage, Int.cast_neg, ← sub_eq_add_neg, ← Int.fract]
    refine ⟨fun hsum ↦ hα (hsum.congr fun m ↦ ?_), Int.fract_nonneg α, Int.fract_lt_one α⟩
    congr 2
    rw [show ((m + 1 : ℕ) : ℝ) * Int.fract α =
        ((m + 1 : ℕ) : ℝ) * α + (-((m + 1 : ℤ) * ⌊α⌋) : ℤ) by rw [Int.fract]; push_cast; ring,
      Real.distInt_add_intCast]
  refine measure_mono_null hsub (measure_iUnion_null_iff.mpr fun z ↦ ?_)
  rwa [measure_preimage_add_right]

private lemma ae_irrational_volume : ∀ᵐ α : ℝ, Irrational α := by
  have hset : {a : ℝ | ¬ Irrational a} = Set.range ((↑) : ℚ → ℝ) := by
    ext α; simp [Irrational]
  simpa [ae_iff, hset] using (Set.countable_range ((↑) : ℚ → ℝ)).measure_zero volume

/-- **Almost-everywhere uniform `O(1)` Birkhoff bound on `[0, 1)` (`[0, 1)` variation form)**:
if `ψ : ℝ → ℝ` is `1`-periodic, continuous, and differentiable off a finite set `S` on `[0, 1)`
with derivative `h` of bounded variation on `[0, 1)`, then for Lebesgue-almost every `α ∈ [0, 1)`
there exists `C > 0` such that `|S_N(ψ, α, q)| ≤ C` for all `N : ℕ` and `q : ℝ`. -/
theorem ae_restrict_Ico_exists_abs_periodicBirkhoffSum_le_of_bv_deriv_Ico {ψ : ℝ → ℝ}
    (hψ_per : Function.Periodic ψ 1) (hψ_cont : Continuous ψ) {S : Finset ℝ} {h : ℝ → ℝ}
    (hh_bv : BoundedVariationOn h (Set.Ico (0 : ℝ) 1))
    (hderiv : ∀ x ∈ Set.Ico (0 : ℝ) 1 \ (S : Set ℝ), DifferentiableAt ℝ ψ x ∧ deriv ψ x = h x) :
    ∀ᵐ α ∂volume.restrict (Set.Ico (0 : ℝ) 1),
      ∃ C > 0, ∀ (N : ℕ) (q : ℝ), |periodicBirkhoffSum ψ α q N| ≤ C := by
  filter_upwards [ae_restrict_of_ae ae_irrational_volume,
    ae_restrict_Ico_summable_inv_sq_mul_distInt] with α hα hsum
  refine ⟨max 1 (((eVariationOn h (Set.Ico (0 : ℝ) 1)).toReal / (4 * Real.pi)) *
    ∑' m : ℕ, 1 / (((m + 1 : ℕ) : ℝ) ^ 2 * Real.distInt (((m + 1 : ℕ) : ℝ) * α))),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun N q ↦
      (abs_periodicBirkhoffSum_le_of_bv_deriv_Ico hψ_per hψ_cont hh_bv hderiv hα hsum N q).trans
        (le_max_right _ _)⟩

/-- **Almost-everywhere uniform `O(1)` Birkhoff bound on `ℝ` (`[0, 1)` variation form)**:
if `ψ : ℝ → ℝ` is `1`-periodic, continuous, and differentiable off a finite set `S` on `[0, 1)`
with derivative `h` of bounded variation on `[0, 1)`, then for Lebesgue-almost every `α : ℝ`
there exists `C > 0` such that `|S_N(ψ, α, q)| ≤ C` for all `N : ℕ` and `q : ℝ`. -/
theorem ae_volume_exists_abs_periodicBirkhoffSum_le_of_bv_deriv_Ico {ψ : ℝ → ℝ}
    (hψ_per : Function.Periodic ψ 1) (hψ_cont : Continuous ψ) {S : Finset ℝ} {h : ℝ → ℝ}
    (hh_bv : BoundedVariationOn h (Set.Ico (0 : ℝ) 1))
    (hderiv : ∀ x ∈ Set.Ico (0 : ℝ) 1 \ (S : Set ℝ), DifferentiableAt ℝ ψ x ∧ deriv ψ x = h x) :
    ∀ᵐ α : ℝ, ∃ C > 0, ∀ (N : ℕ) (q : ℝ), |periodicBirkhoffSum ψ α q N| ≤ C := by
  filter_upwards [ae_irrational_volume, ae_volume_summable_inv_sq_mul_distInt] with α hα hsum
  refine ⟨max 1 (((eVariationOn h (Set.Ico (0 : ℝ) 1)).toReal / (4 * Real.pi)) *
    ∑' m : ℕ, 1 / (((m + 1 : ℕ) : ℝ) ^ 2 * Real.distInt (((m + 1 : ℕ) : ℝ) * α))),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun N q ↦
      (abs_periodicBirkhoffSum_le_of_bv_deriv_Ico hψ_per hψ_cont hh_bv hderiv hα hsum N q).trans
        (le_max_right _ _)⟩

/-- **Almost-everywhere uniform `O(1)` Birkhoff bound on `[0, 1)`**: if `ψ : ℝ → ℝ` is
`1`-periodic, continuous, and differentiable off a finite set `S` on `[0, 1)` with derivative `h`
of bounded variation on `[0, 1]`, then for Lebesgue-almost every `α ∈ [0, 1)` there exists `C > 0`
such that `|S_N(ψ, α, q)| ≤ C` for all `N : ℕ` and `q : ℝ`. -/
theorem ae_restrict_Ico_exists_abs_periodicBirkhoffSum_le_of_bv_deriv {ψ : ℝ → ℝ}
    (hψ_per : Function.Periodic ψ 1) (hψ_cont : Continuous ψ) {S : Finset ℝ} {h : ℝ → ℝ}
    (hh_bv : BoundedVariationOn h (Set.Icc (0 : ℝ) 1))
    (hderiv : ∀ x ∈ Set.Ico (0 : ℝ) 1 \ (S : Set ℝ), DifferentiableAt ℝ ψ x ∧ deriv ψ x = h x) :
    ∀ᵐ α ∂volume.restrict (Set.Ico (0 : ℝ) 1),
      ∃ C > 0, ∀ (N : ℕ) (q : ℝ), |periodicBirkhoffSum ψ α q N| ≤ C :=
  ae_restrict_Ico_exists_abs_periodicBirkhoffSum_le_of_bv_deriv_Ico hψ_per hψ_cont
    (hh_bv.mono Set.Ico_subset_Icc_self) hderiv

/-- **Almost-everywhere uniform `O(1)` Birkhoff bound on `ℝ`**: if `ψ : ℝ → ℝ` is `1`-periodic,
continuous, and differentiable off a finite set `S` on `[0, 1)` with derivative `h` of bounded
variation on `[0, 1]`, then for Lebesgue-almost every `α : ℝ` there exists `C > 0` such that
`|S_N(ψ, α, q)| ≤ C` for all `N : ℕ` and `q : ℝ`. -/
theorem ae_volume_exists_abs_periodicBirkhoffSum_le_of_bv_deriv {ψ : ℝ → ℝ}
    (hψ_per : Function.Periodic ψ 1) (hψ_cont : Continuous ψ) {S : Finset ℝ} {h : ℝ → ℝ}
    (hh_bv : BoundedVariationOn h (Set.Icc (0 : ℝ) 1))
    (hderiv : ∀ x ∈ Set.Ico (0 : ℝ) 1 \ (S : Set ℝ), DifferentiableAt ℝ ψ x ∧ deriv ψ x = h x) :
    ∀ᵐ α : ℝ, ∃ C > 0, ∀ (N : ℕ) (q : ℝ), |periodicBirkhoffSum ψ α q N| ≤ C :=
  ae_volume_exists_abs_periodicBirkhoffSum_le_of_bv_deriv_Ico hψ_per hψ_cont
    (hh_bv.mono Set.Ico_subset_Icc_self) hderiv

end SmoothDerivBirkhoff

end Dynamics
