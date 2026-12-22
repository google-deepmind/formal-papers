/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic.Push
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Discrete Exterior-Sphere Barriers and Five-Point Dirichlet Convergence

On bounded open planar domains `U ⊆ ℂ` satisfying the exterior sphere condition, grid functions
solving the five-point discrete Laplace equation on `{p : ℤ × ℤ | ⟨p.1 * h, p.2 * h⟩ ∈ U}` whose
exterior-neighbor values approach a continuous harmonic trace `g` on `frontier U` converge
uniformly on the interior grid to `g` as `h → 0⁺` (Courant, Friedrichs, and Lewy 1928; Bramble
and Hubbard 1962; Thomée 1964).

## Main definitions

* `PaperLib.NumericalAnalysis.planarRationalBarrier`: the exterior-sphere rational barrier
  `w_{y, R}(z) = 1 / R ^ 2 - 1 / ‖z - y‖ ^ 2` on `ℂ`.

## Main results

* `PaperLib.NumericalAnalysis.planarRationalBarrier_fivePoint_pos`: exact algebraic discrete
  superharmonicity of `planarRationalBarrier y R` at every `z ∈ ℂ` with `0 < h < ‖z - y‖`.
* `PaperLib.NumericalAnalysis.abs_planarRationalBarrier_sub_le`: explicit `16 / R ^ 3` Lipschitz
  estimate on `{z : ℂ | R / 2 ≤ ‖z - y‖}`.
* `PaperLib.NumericalAnalysis.quadraticTorsion_fivePoint_eq`: exact identity
  `4 Ψ_R(z_{h,p}) - ∑_{±} (Ψ_R(z_{h,p} ± h) + Ψ_R(z_{h,p} ± i h)) = 4 * h ^ 2` for
  `Ψ_R(z) = R ^ 2 - ‖z‖ ^ 2`.
* `PaperLib.NumericalAnalysis.exists_frontier_mem_segment_of_mem_of_notMem`: segment boundary
  crossing witness between an interior point `z_in ∈ U` and an exterior point `z_out ∉ U`.
* `PaperLib.NumericalAnalysis.discreteHarmonic_uniform_tendsto_of_exteriorSphere`: uniform
  convergence of five-point discrete harmonic grid functions to continuous Dirichlet harmonic
  solutions under the exterior sphere condition.

## References

* R. Courant, K. Friedrichs, and H. Lewy, *Über die partiellen Differenzengleichungen der
  mathematischen Physik*, Math. Ann. **100** (1928), 32–74.
* J. H. Bramble and B. E. Hubbard, *On the formulation of finite difference analogues of the
  Dirichlet problem for Poisson's equation*, Numer. Math. **4** (1962), 313–327.
* V. Thomée, *Elliptic difference operators and Dirichlet's problem*, Contrib. Differential
  Equations **3** (1964), 301–324.
* Akif Ibragimov, Ernest Zakirov, Ilya Indrupskiy, Daniil Anikeev, *Fundamentals in Peaceman
  Model for Well-Block radius For Non-Linear Flows Near Well*, arXiv:2203.10140 (2022) (source
  licensed under CC BY 4.0).

## Tags

finite difference, discrete harmonic function, discrete barrier, exterior sphere condition,
maximum principle
-/

public section

noncomputable section

open Complex Filter InnerProductSpace Laplacian Metric Set Topology
open scoped ContDiff Real

namespace PaperLib.NumericalAnalysis

/-! ### 1. Algebraic Rational and Quadratic Discrete Superharmonic Barriers -/

/-- Exterior-sphere rational barrier `w_{y, R}(z) = 1 / R ^ 2 - 1 / ‖z - y‖ ^ 2` centered at
`y ∈ ℂ` with radius `R : ℝ`. -/
@[expose]
def planarRationalBarrier (y : ℂ) (R : ℝ) (z : ℂ) : ℝ :=
  1 / R ^ 2 - 1 / ‖z - y‖ ^ 2

private lemma planarRationalBarrier_eq_normSq (y : ℂ) (R : ℝ) (z : ℂ) :
    planarRationalBarrier y R z = 1 / R ^ 2 - 1 / Complex.normSq (z - y) := by
  rw [planarRationalBarrier, Complex.normSq_eq_norm_sq]

private lemma rational_fivePoint_pos_aux {u v h R : ℝ} (hh : 0 < h)
    (hsq : h ^ 2 < u ^ 2 + v ^ 2) :
    0 < 4 * (1 / R ^ 2 - 1 / (u ^ 2 + v ^ 2)) -
      ((1 / R ^ 2 - 1 / ((u + h) ^ 2 + v ^ 2)) +
        (1 / R ^ 2 - 1 / ((u - h) ^ 2 + v ^ 2)) +
        (1 / R ^ 2 - 1 / (u ^ 2 + (v + h) ^ 2)) +
        (1 / R ^ 2 - 1 / (u ^ 2 + (v - h) ^ 2))) := by
  have hs_pos : 0 < u ^ 2 + v ^ 2 := lt_trans (sq_pos_of_pos hh) hsq
  have hxp : 0 < (u + h) ^ 2 + v ^ 2 := by
    by_contra hle
    have : u + h = 0 := by nlinarith [sq_nonneg (u + h), sq_nonneg v]
    have : v = 0 := by nlinarith [sq_nonneg (u + h), sq_nonneg v]
    linarith [show u ^ 2 + v ^ 2 = h ^ 2 by nlinarith]
  have hxm : 0 < (u - h) ^ 2 + v ^ 2 := by
    by_contra hle
    have : u - h = 0 := by nlinarith [sq_nonneg (u - h), sq_nonneg v]
    have : v = 0 := by nlinarith [sq_nonneg (u - h), sq_nonneg v]
    linarith [show u ^ 2 + v ^ 2 = h ^ 2 by nlinarith]
  have hyp : 0 < u ^ 2 + (v + h) ^ 2 := by
    by_contra hle
    have : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg (v + h)]
    have : v + h = 0 := by nlinarith [sq_nonneg u, sq_nonneg (v + h)]
    linarith [show u ^ 2 + v ^ 2 = h ^ 2 by nlinarith]
  have hym : 0 < u ^ 2 + (v - h) ^ 2 := by
    by_contra hle
    have : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg (v - h)]
    have : v - h = 0 := by nlinarith [sq_nonneg u, sq_nonneg (v - h)]
    linarith [show u ^ 2 + v ^ 2 = h ^ 2 by nlinarith]
  have hcancel :
      4 * (1 / R ^ 2 - 1 / (u ^ 2 + v ^ 2)) -
        ((1 / R ^ 2 - 1 / ((u + h) ^ 2 + v ^ 2)) +
          (1 / R ^ 2 - 1 / ((u - h) ^ 2 + v ^ 2)) +
          (1 / R ^ 2 - 1 / (u ^ 2 + (v + h) ^ 2)) +
          (1 / R ^ 2 - 1 / (u ^ 2 + (v - h) ^ 2))) =
      (1 / ((u + h) ^ 2 + v ^ 2) + 1 / ((u - h) ^ 2 + v ^ 2)) +
        (1 / (u ^ 2 + (v + h) ^ 2) + 1 / (u ^ 2 + (v - h) ^ 2)) -
        4 / (u ^ 2 + v ^ 2) := by ring
  rw [hcancel,
    div_add_div _ _ hxp.ne' hxm.ne',
    div_add_div _ _ hyp.ne' hym.ne',
    div_add_div _ _ (mul_pos hxp hxm).ne' (mul_pos hyp hym).ne',
    div_sub_div _ _ (mul_pos (mul_pos hxp hxm) (mul_pos hyp hym)).ne' hs_pos.ne']
  refine div_pos ?_ (by positivity)
  have hnum :
      ((1 * ((u - h) ^ 2 + v ^ 2) + ((u + h) ^ 2 + v ^ 2) * 1) *
          ((u ^ 2 + (v + h) ^ 2) * (u ^ 2 + (v - h) ^ 2)) +
        (((u + h) ^ 2 + v ^ 2) * ((u - h) ^ 2 + v ^ 2)) *
          (1 * (u ^ 2 + (v - h) ^ 2) + (u ^ 2 + (v + h) ^ 2) * 1)) *
          (u ^ 2 + v ^ 2) -
        (((u + h) ^ 2 + v ^ 2) * ((u - h) ^ 2 + v ^ 2) *
          ((u ^ 2 + (v + h) ^ 2) * (u ^ 2 + (v - h) ^ 2))) * 4 =
      4 * h ^ 2 * ((u ^ 2 + v ^ 2 - h ^ 2) * ((u ^ 2 + v ^ 2) ^ 2 + h ^ 4) +
        4 * h ^ 2 * (u ^ 2 - v ^ 2) ^ 2) := by ring
  rw [hnum]
  have hdiff : 0 < u ^ 2 + v ^ 2 - h ^ 2 := sub_pos.mpr hsq
  positivity

/-- **Exact algebraic discrete superharmonicity** of `planarRationalBarrier y R`: whenever
`0 < h` and `h < ‖z - y‖`, the five-point stencil of `planarRationalBarrier y R` at spacing `h`
is strictly positive. -/
theorem planarRationalBarrier_fivePoint_pos (y : ℂ) (R : ℝ) {z : ℂ} {h : ℝ}
    (hh : 0 < h) (hzy : h < ‖z - y‖) :
    0 < 4 * planarRationalBarrier y R z -
      (planarRationalBarrier y R (z + h) + planarRationalBarrier y R (z - h) +
        planarRationalBarrier y R (z + Complex.I * h) +
        planarRationalBarrier y R (z - Complex.I * h)) := by
  simp only [planarRationalBarrier_eq_normSq]
  let u : ℝ := (z - y).re
  let v : ℝ := (z - y).im
  have hr_eq : Complex.normSq (z - y) = u ^ 2 + v ^ 2 := by
    simp [Complex.normSq_apply, u, v, sq]
  have hxp : Complex.normSq (z + h - y) = (u + h) ^ 2 + v ^ 2 := by
    have hre : (z + h - y).re = u + h := by simp [u]; ring
    have him : (z + h - y).im = v := by simp [v]
    simp [Complex.normSq_apply, hre, him, sq]
  have hxm : Complex.normSq (z - h - y) = (u - h) ^ 2 + v ^ 2 := by
    have hre : (z - h - y).re = u - h := by simp [u]; ring
    have him : (z - h - y).im = v := by simp [v]
    simp [Complex.normSq_apply, hre, him, sq]
  have hyp : Complex.normSq (z + Complex.I * h - y) = u ^ 2 + (v + h) ^ 2 := by
    have hre : (z + Complex.I * h - y).re = u := by simp [u]
    have him : (z + Complex.I * h - y).im = v + h := by simp [v]; ring
    simp [Complex.normSq_apply, hre, him, sq]
  have hym : Complex.normSq (z - Complex.I * h - y) = u ^ 2 + (v - h) ^ 2 := by
    have hre : (z - Complex.I * h - y).re = u := by simp [u]
    have him : (z - Complex.I * h - y).im = v - h := by simp [v]; ring
    simp [Complex.normSq_apply, hre, him, sq]
  rw [hr_eq, hxp, hxm, hyp, hym]
  have hsq_lt : h ^ 2 < u ^ 2 + v ^ 2 := by
    have h1 : h ^ 2 < ‖z - y‖ ^ 2 := pow_lt_pow_left₀ hzy hh.le two_ne_zero
    rwa [← Complex.normSq_eq_norm_sq, hr_eq] at h1
  exact rational_fivePoint_pos_aux hh hsq_lt

/-- Explicit Lipschitz bound for `planarRationalBarrier y R` outside `ball y (R / 2)`. -/
theorem abs_planarRationalBarrier_sub_le (y : ℂ) {R : ℝ} (hR : 0 < R) {z₁ z₂ : ℂ}
    (hz₁ : R / 2 ≤ ‖z₁ - y‖) (hz₂ : R / 2 ≤ ‖z₂ - y‖) :
    |planarRationalBarrier y R z₁ - planarRationalBarrier y R z₂| ≤
      (16 / R ^ 3) * ‖z₁ - z₂‖ := by
  set r₁ : ℝ := ‖z₁ - y‖
  set r₂ : ℝ := ‖z₂ - y‖
  have hr₁ : 0 < r₁ := lt_of_lt_of_le (half_pos hR) hz₁
  have hr₂ : 0 < r₂ := lt_of_lt_of_le (half_pos hR) hz₂
  have hsub : planarRationalBarrier y R z₁ - planarRationalBarrier y R z₂ =
      (r₁ + r₂) * (r₁ - r₂) / (r₁ ^ 2 * r₂ ^ 2) := by
    change (1 / R ^ 2 - 1 / r₁ ^ 2) - (1 / R ^ 2 - 1 / r₂ ^ 2) = _
    have hcancel : (1 / R ^ 2 - 1 / r₁ ^ 2) - (1 / R ^ 2 - 1 / r₂ ^ 2) =
        1 / r₂ ^ 2 - 1 / r₁ ^ 2 := by ring
    rw [hcancel]
    have hr₁_ne : r₁ ≠ 0 := hr₁.ne'
    have hr₂_ne : r₂ ≠ 0 := hr₂.ne'
    field_simp
    ring
  rw [hsub, abs_div, abs_mul, abs_of_pos (add_pos hr₁ hr₂),
    abs_of_pos (mul_pos (sq_pos_of_pos hr₁) (sq_pos_of_pos hr₂))]
  have htri : |r₁ - r₂| ≤ ‖z₁ - z₂‖ := by
    simpa [r₁, r₂, sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (z₁ - y) (z₂ - y)
  have h1 : 1 / (r₁ * r₂ ^ 2) ≤ 8 / R ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : (R / 2) ^ 2 ≤ r₂ ^ 2 := pow_le_pow_left₀ (by positivity) hz₂ 2
    nlinarith
  have h2 : 1 / (r₁ ^ 2 * r₂) ≤ 8 / R ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : (R / 2) ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ (by positivity) hz₁ 2
    nlinarith
  have hsplit : (r₁ + r₂) / (r₁ ^ 2 * r₂ ^ 2) = 1 / (r₁ * r₂ ^ 2) + 1 / (r₁ ^ 2 * r₂) := by
    field_simp
  calc (r₁ + r₂) * |r₁ - r₂| / (r₁ ^ 2 * r₂ ^ 2)
      = ((r₁ + r₂) / (r₁ ^ 2 * r₂ ^ 2)) * |r₁ - r₂| := by ring
    _ = (1 / (r₁ * r₂ ^ 2) + 1 / (r₁ ^ 2 * r₂)) * |r₁ - r₂| := by rw [hsplit]
    _ ≤ (8 / R ^ 3 + 8 / R ^ 3) * ‖z₁ - z₂‖ := by
      exact mul_le_mul (add_le_add h1 h2) htri (abs_nonneg _) (by positivity)
    _ = (16 / R ^ 3) * ‖z₁ - z₂‖ := by ring

/-- Exact five-point stencil identity for the quadratic torsion function `z ↦ R ^ 2 - ‖z‖ ^ 2`
on the lattice `(p.1 * h, p.2 * h)`. -/
theorem quadraticTorsion_fivePoint_eq (R h : ℝ) (p : ℤ × ℤ) :
    let ψ : ℂ → ℝ := fun z ↦ R ^ 2 - ‖z‖ ^ 2
    let z : ℂ := ⟨(p.1 : ℝ) * h, (p.2 : ℝ) * h⟩
    4 * ψ z - (ψ (z + h) + ψ (z - h) + ψ (z + Complex.I * h) + ψ (z - Complex.I * h)) =
      4 * h ^ 2 := by
  intro ψ z
  simp only [ψ, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, z]
  ring

/-! ### 2. Discrete Comparison Principle and Boundary Segment Crossing -/

private def isGridNeighbor (p q : ℤ × ℤ) : Prop :=
  |p.1 - q.1| + |p.2 - q.2| = 1

private lemma grid_comparison_nonneg (S : Finset (ℤ × ℤ)) {v : ℤ × ℤ → ℝ}
    (hL : ∀ p ∈ S,
      0 ≤ 4 * v p - (v (p.1 + 1, p.2) + v (p.1 - 1, p.2) + v (p.1, p.2 + 1) + v (p.1, p.2 - 1)))
    (hbdry : ∀ p ∈ S, ∀ q ∉ S, isGridNeighbor p q → 0 ≤ v q) :
    ∀ p ∈ S, 0 ≤ v p := by
  by_contra hneg
  push Not at hneg
  obtain ⟨p₀, hp₀S, hp₀_neg⟩ := hneg
  obtain ⟨m_pt, hmS, hm_min⟩ := S.exists_min_image v ⟨p₀, hp₀S⟩
  set m : ℝ := v m_pt
  have hm_neg : m < 0 := (hm_min p₀ hp₀S).trans_lt hp₀_neg
  let T : Finset (ℤ × ℤ) := S.filter fun p ↦ v p = m
  have hT_ne : T.Nonempty := ⟨m_pt, Finset.mem_filter.mpr ⟨hmS, rfl⟩⟩
  obtain ⟨p, hpT, hp_max⟩ := T.exists_max_image Prod.fst hT_ne
  have hpS : p ∈ S := (Finset.mem_filter.mp hpT).1
  have hvp : v p = m := (Finset.mem_filter.mp hpT).2
  have hnbr_ge : ∀ q : ℤ × ℤ, isGridNeighbor p q → m ≤ v q := fun q hnbr ↦ by
    by_cases hqS : q ∈ S
    · exact hm_min q hqS
    · exact hm_neg.le.trans (hbdry p hpS q hqS hnbr)
  have hright_gt : m < v (p.1 + 1, p.2) := by
    have hnbr : isGridNeighbor p (p.1 + 1, p.2) := by
      simp [isGridNeighbor]
    by_cases hr : (p.1 + 1, p.2) ∈ S
    · have hnotT : (p.1 + 1, p.2) ∉ T := fun hmem ↦ by
        have := hp_max (p.1 + 1, p.2) hmem
        omega
      have hne : v (p.1 + 1, p.2) ≠ m := fun heq ↦
        hnotT (Finset.mem_filter.mpr ⟨hr, heq⟩)
      exact lt_of_le_of_ne (hm_min _ hr) (Ne.symm hne)
    · exact hm_neg.trans_le (hbdry p hpS _ hr hnbr)
  have h1 : m ≤ v (p.1 - 1, p.2) := hnbr_ge _ (by simp [isGridNeighbor])
  have h2 : m ≤ v (p.1, p.2 + 1) := hnbr_ge _ (by simp [isGridNeighbor])
  have h3 : m ≤ v (p.1, p.2 - 1) := hnbr_ge _ (by simp [isGridNeighbor])
  have hLp := hL p hpS
  linarith

private lemma grid_abs_le_of_comparison (S : Finset (ℤ × ℤ)) {e w : ℤ × ℤ → ℝ}
    (hw_L : ∀ p ∈ S,
      |4 * e p - (e (p.1 + 1, p.2) + e (p.1 - 1, p.2) + e (p.1, p.2 + 1) + e (p.1, p.2 - 1))| ≤
        4 * w p - (w (p.1 + 1, p.2) + w (p.1 - 1, p.2) + w (p.1, p.2 + 1) + w (p.1, p.2 - 1)))
    (hw_bdry : ∀ p ∈ S, ∀ q ∉ S, isGridNeighbor p q → |e q| ≤ w q) :
    ∀ p ∈ S, |e p| ≤ w p := by
  have hplus : ∀ p ∈ S, 0 ≤ (w - e) p :=
    grid_comparison_nonneg S
      (fun p hp ↦ by
        have h := (abs_le.mp (hw_L p hp)).2
        simp only [Pi.sub_apply]
        linarith)
      (fun p hp q hq hnbr ↦ by
        have h := (abs_le.mp (hw_bdry p hp q hq hnbr)).2
        simp only [Pi.sub_apply]
        linarith)
  have hminus : ∀ p ∈ S, 0 ≤ (w + e) p :=
    grid_comparison_nonneg S
      (fun p hp ↦ by
        have h := (abs_le.mp (hw_L p hp)).1
        simp only [Pi.add_apply]
        linarith)
      (fun p hp q hq hnbr ↦ by
        have h := (abs_le.mp (hw_bdry p hp q hq hnbr)).1
        simp only [Pi.add_apply]
        linarith)
  intro p hp
  have h1 := hplus p hp
  have h2 := hminus p hp
  simp only [Pi.sub_apply, Pi.add_apply] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Segment boundary crossing**: for an open set `U ⊆ ℂ`, if `z_in ∈ U` and `z_out ∉ U`, there
exists `ξ ∈ frontier U` on the closed segment between `z_in` and `z_out` satisfying
`‖z_out - ξ‖ ≤ ‖z_out - z_in‖`. -/
theorem exists_frontier_mem_segment_of_mem_of_notMem {U : Set ℂ} (hU : IsOpen U)
    {z_in z_out : ℂ} (hin : z_in ∈ U) (hout : z_out ∉ U) :
    ∃ ξ ∈ frontier U, ‖z_out - ξ‖ ≤ ‖z_out - z_in‖ := by
  let γ : ℝ → ℂ := fun t ↦ (1 - t) • z_in + t • z_out
  have hγ_cont : Continuous γ := by fun_prop
  let A : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∈ U}
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, zero_le_one⟩, by simpa [γ] using hin⟩
  have hA_bdd : BddAbove A := ⟨1, fun t ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup A
  have ht₀_lo : 0 ≤ t₀ := le_csSup hA_bdd h0A
  have ht₀_hi : t₀ ≤ 1 := csSup_le ⟨0, h0A⟩ fun t ht ↦ ht.1.2
  have ht₀_cl : t₀ ∈ closure A := csSup_mem_closure ⟨0, h0A⟩ hA_bdd
  have hγ_cl : γ t₀ ∈ closure U := by
    have hsub : A ⊆ γ ⁻¹' closure U := fun _ ht ↦ subset_closure ht.2
    exact closure_minimal hsub (isClosed_closure.preimage hγ_cont) ht₀_cl
  have hγ_notU : γ t₀ ∉ U := by
    intro hmem
    have ht₀_lt : t₀ < 1 := by
      rcases eq_or_lt_of_le ht₀_hi with heq1 | hlt
      · exfalso; apply hout; rw [heq1] at hmem; simpa [γ] using hmem
      · exact hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hγ_cont) t₀ hmem
    let t₁ : ℝ := t₀ + min (δ / 2) ((1 - t₀) / 2)
    have ht₁_gt : t₀ < t₁ := by
      have : 0 < min (δ / 2) ((1 - t₀) / 2) := lt_min (half_pos hδ) (by linarith)
      linarith
    have ht₁_A : t₁ ∈ A := by
      refine ⟨⟨by linarith, ?_⟩, hball ?_⟩
      · have : min (δ / 2) ((1 - t₀) / 2) ≤ (1 - t₀) / 2 := min_le_right _ _
        linarith
      · rw [Metric.mem_ball, Real.dist_eq]
        have hpos : 0 < min (δ / 2) ((1 - t₀) / 2) := lt_min (half_pos hδ) (by linarith)
        have hle : min (δ / 2) ((1 - t₀) / 2) ≤ δ / 2 := min_le_left _ _
        rw [show t₁ - t₀ = min (δ / 2) ((1 - t₀) / 2) by ring, abs_of_pos hpos]
        linarith
    exact (le_csSup hA_bdd ht₁_A).not_gt ht₁_gt
  refine ⟨γ t₀, ⟨hγ_cl, fun hint ↦ hγ_notU (hU.interior_eq ▸ hint)⟩, ?_⟩
  have hdiff : z_out - γ t₀ = (1 - t₀) • (z_out - z_in) := by
    simp only [γ]
    module
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by linarith)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

/-! ### 3. Directional Iterated Derivatives of Harmonic Functions -/

private def dirIterDeriv (v : ℂ) : ℕ → (ℂ → ℝ) → ℂ → ℝ
  | 0, f => f
  | k + 1, f => fun z ↦ fderiv ℝ (dirIterDeriv v k f) z v

private lemma contDiffOn_dirIterDeriv (v : ℂ) {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ ⊤ f U) : ∀ k : ℕ, ContDiffOn ℝ ⊤ (dirIterDeriv v k f) U
  | 0 => hf
  | k + 1 => by
    have ih := contDiffOn_dirIterDeriv v hU hf k
    have hdf : ContDiffOn ℝ ⊤ (fderiv ℝ (dirIterDeriv v k f)) U :=
      ih.fderiv_of_isOpen hU (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn hdf

private lemma iteratedDeriv_line_eq_dirIterDeriv (v : ℂ) {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ ⊤ f U) :
    ∀ (k : ℕ) {z₀ : ℂ} {s : ℝ}, z₀ + s • v ∈ U →
      iteratedDeriv k (fun t : ℝ ↦ f (z₀ + t • v)) s = dirIterDeriv v k f (z₀ + s • v)
  | 0, _, _, _ => rfl
  | k + 1, z₀, s, hmem => by
    rw [iteratedDeriv_succ]
    have hnhds : {t : ℝ | z₀ + t • v ∈ U} ∈ 𝓝 s :=
      (hU.preimage (by fun_prop : Continuous fun t : ℝ ↦ z₀ + t • v)).mem_nhds hmem
    have hev : (iteratedDeriv k fun t : ℝ ↦ f (z₀ + t • v)) =ᶠ[𝓝 s]
        fun t : ℝ ↦ dirIterDeriv v k f (z₀ + t • v) :=
      Filter.eventually_of_mem hnhds fun t ht ↦ iteratedDeriv_line_eq_dirIterDeriv v hU hf k ht
    rw [hev.deriv_eq]
    have hcd : ContDiffAt ℝ ⊤ (dirIterDeriv v k f) (z₀ + s • v) :=
      ((contDiffOn_dirIterDeriv v hU hf k) _ hmem).contDiffAt (hU.mem_nhds hmem)
    have hline : HasDerivAt (fun t : ℝ ↦ z₀ + t • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add z₀
    exact ((hcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hline).deriv

private lemma taylorWithinEval_three_eq_sum {f : ℝ → ℝ} {a x : ℝ} (hx : a ≠ x)
    (hf : ContDiffAt ℝ 4 f a) :
    taylorWithinEval f 3 (Set.uIcc a x) a x =
      f a + iteratedDeriv 1 f a * (x - a) +
        (1 / 2 : ℝ) * iteratedDeriv 2 f a * (x - a) ^ 2 +
        (1 / 6 : ℝ) * iteratedDeriv 3 f a * (x - a) ^ 3 := by
  have hu : UniqueDiffOn ℝ (Set.uIcc a x) := uniqueDiffOn_uIcc hx
  have hmem : a ∈ Set.uIcc a x := Set.left_mem_uIcc
  have hid : ∀ k ≤ 3, iteratedDerivWithin k f (Set.uIcc a x) a = iteratedDeriv k f a := by
    intro k hk
    have hfk : ContDiffAt ℝ k f a := hf.of_le (by exact_mod_cast Nat.le_succ_of_le hk)
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv hu hfk hmem]
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [smul_eq_mul, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, inv_one, mul_one,
    hid 0 (by omega), hid 1 (by omega), hid 2 (by omega), hid 3 (by omega), iteratedDeriv_zero]
  norm_num [Nat.factorial]
  ring

private lemma centeredSecondDiff_sub_iteratedDeriv_two_le {f : ℝ → ℝ} {a h M₄ : ℝ}
    (hh : 0 < h) (hf : ContDiffOn ℝ 4 f (Set.Icc (a - h) (a + h)))
    (hM : ∀ t ∈ Set.Icc (a - h) (a + h), |iteratedDeriv 4 f t| ≤ M₄) :
    |(f (a + h) - 2 * f a + f (a - h)) / h ^ 2 - iteratedDeriv 2 f a| ≤
      (M₄ / 12) * h ^ 2 := by
  have hfa : ContDiffAt ℝ 4 f a :=
    hf.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  have hsub_p : Set.uIcc a (a + h) ⊆ Set.Icc (a - h) (a + h) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc (by linarith) le_rfl
  have hsub_m : Set.uIcc a (a - h) ⊆ Set.Icc (a - h) (a + h) := by
    rw [Set.uIcc_of_ge (by linarith)]
    exact Set.Icc_subset_Icc le_rfl (by linarith)
  have hne_p : a ≠ a + h := by linarith
  have hne_m : a ≠ a - h := by linarith
  obtain ⟨ξ₁, hξ₁_mem, hξ₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hne_p
    (hf.mono hsub_p)
  obtain ⟨ξ₂, hξ₂_mem, hξ₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hne_m
    (hf.mono hsub_m)
  rw [taylorWithinEval_three_eq_sum hne_p hfa] at hξ₁
  rw [taylorWithinEval_three_eq_sum hne_m hfa] at hξ₂
  have hξ₁_bound : |iteratedDeriv 4 f ξ₁| ≤ M₄ :=
    hM ξ₁ (hsub_p (Set.Ioo_subset_Icc_self hξ₁_mem))
  have hξ₂_bound : |iteratedDeriv 4 f ξ₂| ≤ M₄ :=
    hM ξ₂ (hsub_m (Set.Ioo_subset_Icc_self hξ₂_mem))
  have hh_ne : h ≠ 0 := hh.ne'
  have hdiff_eq :
      (f (a + h) - 2 * f a + f (a - h)) / h ^ 2 - iteratedDeriv 2 f a =
        (iteratedDeriv 4 f ξ₁ + iteratedDeriv 4 f ξ₂) * h ^ 2 / 24 := by
    have hrem1 :
        f (a + h) - (f a + iteratedDeriv 1 f a * h +
            (1 / 2 : ℝ) * iteratedDeriv 2 f a * h ^ 2 +
            (1 / 6 : ℝ) * iteratedDeriv 3 f a * h ^ 3) =
          iteratedDeriv 4 f ξ₁ * h ^ 4 / 24 := by
      have hfac : ((3 + 1 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
      simpa only [add_sub_cancel_left, hfac] using hξ₁
    have hrem2 :
        f (a - h) - (f a - iteratedDeriv 1 f a * h +
            (1 / 2 : ℝ) * iteratedDeriv 2 f a * h ^ 2 -
            (1 / 6 : ℝ) * iteratedDeriv 3 f a * h ^ 3) =
          iteratedDeriv 4 f ξ₂ * h ^ 4 / 24 := by
      have hfac : ((3 + 1 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
      have hsub : (a - h) - a = -h := by ring
      rw [hsub] at hξ₂
      calc f (a - h) - (f a - iteratedDeriv 1 f a * h +
              (1 / 2 : ℝ) * iteratedDeriv 2 f a * h ^ 2 -
              (1 / 6 : ℝ) * iteratedDeriv 3 f a * h ^ 3)
          = f (a - h) - (f a + iteratedDeriv 1 f a * (-h) +
              (1 / 2 : ℝ) * iteratedDeriv 2 f a * (-h) ^ 2 +
              (1 / 6 : ℝ) * iteratedDeriv 3 f a * (-h) ^ 3) := by ring
        _ = iteratedDeriv 4 f ξ₂ * (-h) ^ (3 + 1) / ((3 + 1 : ℕ).factorial : ℝ) := hξ₂
        _ = iteratedDeriv 4 f ξ₂ * h ^ 4 / 24 := by rw [hfac]; ring
    have hsum :
        f (a + h) - 2 * f a + f (a - h) - iteratedDeriv 2 f a * h ^ 2 =
          (iteratedDeriv 4 f ξ₁ + iteratedDeriv 4 f ξ₂) * h ^ 4 / 24 := by
      linarith
    field_simp
    linarith
  have h24 : (0 : ℝ) < 24 := by norm_num
  rw [hdiff_eq, abs_div, abs_mul, abs_pow, abs_of_pos hh, abs_of_pos h24]
  calc |iteratedDeriv 4 f ξ₁ + iteratedDeriv 4 f ξ₂| * h ^ 2 / 24
      ≤ (|iteratedDeriv 4 f ξ₁| + |iteratedDeriv 4 f ξ₂|) * h ^ 2 / 24 := by
        gcongr
        exact abs_add_le _ _
    _ ≤ (M₄ + M₄) * h ^ 2 / 24 := by gcongr
    _ = (M₄ / 12) * h ^ 2 := by ring

private lemma harmonic_fivePoint_truncation_le {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℝ}
    (hg_harm : HarmonicOnNhd g U) {z : ℂ} {h M₄ : ℝ} (hh : 0 < h)
    (hseg_x : ∀ t ∈ Icc (z.re - h) (z.re + h), (⟨t, z.im⟩ : ℂ) ∈ U)
    (hseg_y : ∀ t ∈ Icc (z.im - h) (z.im + h), (⟨z.re, t⟩ : ℂ) ∈ U)
    (hMx : ∀ t ∈ Icc (z.re - h) (z.re + h), |dirIterDeriv 1 4 g ⟨t, z.im⟩| ≤ M₄)
    (hMy : ∀ t ∈ Icc (z.im - h) (z.im + h), |dirIterDeriv Complex.I 4 g ⟨z.re, t⟩| ≤ M₄) :
    |4 * g z - (g (z + h) + g (z - h) + g (z + Complex.I * h) + g (z - Complex.I * h))| ≤
      (M₄ / 6) * h ^ 4 := by
  have hg_smooth : ContDiffOn ℝ ⊤ g U := hg_harm.analyticOnNhd.contDiffOn hU.uniqueDiffOn
  have hzU : z ∈ U := by simpa using hseg_x z.re ⟨by linarith, by linarith⟩
  let fx : ℝ → ℝ := fun t ↦ g (⟨0, z.im⟩ + t • (1 : ℂ))
  let fy : ℝ → ℝ := fun t ↦ g (⟨z.re, 0⟩ + t • Complex.I)
  have hpt_x : ∀ t : ℝ, (⟨0, z.im⟩ : ℂ) + t • (1 : ℂ) = ⟨t, z.im⟩ := fun t ↦ by
    apply Complex.ext <;> simp
  have hpt_y : ∀ t : ℝ, (⟨z.re, 0⟩ : ℂ) + t • Complex.I = ⟨z.re, t⟩ := fun t ↦ by
    apply Complex.ext <;> simp
  have hfx_cd : ContDiffOn ℝ 4 fx (Icc (z.re - h) (z.re + h)) := by
    refine (hg_smooth.of_le (by simp)).comp ?_ fun t ht ↦ by rw [hpt_x]; exact hseg_x t ht
    fun_prop
  have hfy_cd : ContDiffOn ℝ 4 fy (Icc (z.im - h) (z.im + h)) := by
    refine (hg_smooth.of_le (by simp)).comp ?_ fun t ht ↦ by rw [hpt_y]; exact hseg_y t ht
    fun_prop
  have hfx_4 : ∀ t ∈ Icc (z.re - h) (z.re + h), |iteratedDeriv 4 fx t| ≤ M₄ := fun t ht ↦ by
    have hm : (⟨0, z.im⟩ : ℂ) + t • (1 : ℂ) ∈ U := by rw [hpt_x]; exact hseg_x t ht
    rw [iteratedDeriv_line_eq_dirIterDeriv 1 hU hg_smooth 4 hm, hpt_x]
    exact hMx t ht
  have hfy_4 : ∀ t ∈ Icc (z.im - h) (z.im + h), |iteratedDeriv 4 fy t| ≤ M₄ := fun t ht ↦ by
    have hm : (⟨z.re, 0⟩ : ℂ) + t • Complex.I ∈ U := by rw [hpt_y]; exact hseg_y t ht
    rw [iteratedDeriv_line_eq_dirIterDeriv Complex.I hU hg_smooth 4 hm, hpt_y]
    exact hMy t ht
  have herr_x := centeredSecondDiff_sub_iteratedDeriv_two_le hh hfx_cd hfx_4
  have herr_y := centeredSecondDiff_sub_iteratedDeriv_two_le hh hfy_cd hfy_4
  have hd2_sum : iteratedDeriv 2 fx z.re + iteratedDeriv 2 fy z.im = 0 := by
    have hmx : (⟨0, z.im⟩ : ℂ) + z.re • (1 : ℂ) ∈ U := by rw [hpt_x]; exact hzU
    have hmy : (⟨z.re, 0⟩ : ℂ) + z.im • Complex.I ∈ U := by rw [hpt_y]; exact hzU
    rw [iteratedDeriv_line_eq_dirIterDeriv 1 hU hg_smooth 2 hmx,
      iteratedDeriv_line_eq_dirIterDeriv Complex.I hU hg_smooth 2 hmy, hpt_x, hpt_y]
    have hz_eq : (⟨z.re, z.im⟩ : ℂ) = z := rfl
    rw [hz_eq]
    have hdf_diff : DifferentiableAt ℝ (fderiv ℝ g) z :=
      (((hg_smooth z hzU).contDiffAt (hU.mem_nhds hzU)).fderiv_right (m := 1)
        (by simp)).differentiableAt (by simp)
    have hlap := TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hdf_diff
    have hΔ0 : Δ g z = 0 := (hg_harm z hzU).2.self_of_nhds
    change fderiv ℝ (fun w ↦ fderiv ℝ g w 1) z 1 +
      fderiv ℝ (fun w ↦ fderiv ℝ g w Complex.I) z Complex.I = 0
    rw [← hlap, hΔ0]
  have hval_z : fx z.re = g z ∧ fy z.im = g z :=
    ⟨by simp only [fx, hpt_x], by simp only [fy, hpt_y]⟩
  have hval_xp : fx (z.re + h) = g (z + h) := by
    simp only [fx, hpt_x]
    congr 1; apply Complex.ext <;> simp
  have hval_xm : fx (z.re - h) = g (z - h) := by
    simp only [fx, hpt_x]
    congr 1; apply Complex.ext <;> simp
  have hval_yp : fy (z.im + h) = g (z + Complex.I * h) := by
    simp only [fy, hpt_y]
    congr 1; apply Complex.ext <;> simp
  have hval_ym : fy (z.im - h) = g (z - Complex.I * h) := by
    simp only [fy, hpt_y]
    congr 1; apply Complex.ext <;> simp
  rw [hval_xp, hval_xm, hval_z.1] at herr_x
  rw [hval_yp, hval_ym, hval_z.2] at herr_y
  have hcomb :
      4 * g z - (g (z + h) + g (z - h) + g (z + Complex.I * h) + g (z - Complex.I * h)) =
      -h ^ 2 * (((g (z + h) - 2 * g z + g (z - h)) / h ^ 2 - iteratedDeriv 2 fx z.re) +
        ((g (z + Complex.I * h) - 2 * g z + g (z - Complex.I * h)) / h ^ 2 -
          iteratedDeriv 2 fy z.im) +
        (iteratedDeriv 2 fx z.re + iteratedDeriv 2 fy z.im)) := by
    have hh_ne : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
    field_simp
    ring
  rw [hcomb, hd2_sum, add_zero, abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos hh)]
  calc h ^ 2 * |((g (z + h) - 2 * g z + g (z - h)) / h ^ 2 - iteratedDeriv 2 fx z.re) +
          ((g (z + Complex.I * h) - 2 * g z + g (z - Complex.I * h)) / h ^ 2 -
            iteratedDeriv 2 fy z.im)|
      ≤ h ^ 2 * (|(g (z + h) - 2 * g z + g (z - h)) / h ^ 2 - iteratedDeriv 2 fx z.re| +
          |(g (z + Complex.I * h) - 2 * g z + g (z - Complex.I * h)) / h ^ 2 -
            iteratedDeriv 2 fy z.im|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg h)
    _ ≤ h ^ 2 * ((M₄ / 12) * h ^ 2 + (M₄ / 12) * h ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add herr_x herr_y) (sq_nonneg h)
    _ = (M₄ / 6) * h ^ 4 := by ring

/-! ### 4. Bramble–Hubbard–Thomée Discrete Dirichlet Convergence -/

private lemma gridSupport_finite {U : Set ℂ} (hb : Bornology.IsBounded U) {h : ℝ} (hh : 0 < h) :
    {p : ℤ × ℤ | (⟨(p.1 : ℝ) * h, (p.2 : ℝ) * h⟩ : ℂ) ∈ U}.Finite := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℂ)
  let N : ℤ := ⌈R / h⌉
  refine ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).subset fun p hp ↦ ?_
  have hmem : ‖(⟨(p.1 : ℝ) * h, (p.2 : ℝ) * h⟩ : ℂ)‖ ≤ R :=
    mem_closedBall_zero_iff.mp (hR hp)
  have hre : |(p.1 : ℝ) * h| ≤ R := (Complex.abs_re_le_norm _).trans hmem
  have him : |(p.2 : ℝ) * h| ≤ R := (Complex.abs_im_le_norm _).trans hmem
  rw [abs_mul, abs_of_pos hh] at hre him
  have hp1 : |(p.1 : ℝ)| ≤ (N : ℝ) := ((le_div_iff₀ hh).mpr hre).trans (Int.le_ceil _)
  have hp2 : |(p.2 : ℝ)| ≤ (N : ℝ) := ((le_div_iff₀ hh).mpr him).trans (Int.le_ceil _)
  rw [abs_le] at hp1 hp2
  exact ⟨⟨by exact_mod_cast hp1.1, by exact_mod_cast hp1.2⟩,
    ⟨by exact_mod_cast hp2.1, by exact_mod_cast hp2.2⟩⟩

private lemma norm_gridStep_eq {h : ℝ} (hh : 0 < h) {p q : ℤ × ℤ} (hnbr : isGridNeighbor p q) :
    ‖(⟨(p.1 : ℝ) * h, (p.2 : ℝ) * h⟩ : ℂ) - ⟨(q.1 : ℝ) * h, (q.2 : ℝ) * h⟩‖ = h := by
  have hcases : (|p.1 - q.1| = 1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ |p.2 - q.2| = 1) := by
    have h1 : 0 ≤ |p.1 - q.1| := abs_nonneg _
    have h2 : 0 ≤ |p.2 - q.2| := abs_nonneg _
    rw [isGridNeighbor] at hnbr
    by_cases hp1 : |p.1 - q.1| = 0
    · right
      exact ⟨sub_eq_zero.mp (abs_eq_zero.mp hp1), by omega⟩
    · left
      have hge1 : 1 ≤ |p.1 - q.1| := by omega
      have hp2 : |p.2 - q.2| = 0 := by omega
      exact ⟨by omega, sub_eq_zero.mp (abs_eq_zero.mp hp2)⟩
  have hsq : ‖(⟨(p.1 : ℝ) * h, (p.2 : ℝ) * h⟩ : ℂ) - ⟨(q.1 : ℝ) * h, (q.2 : ℝ) * h⟩‖ ^ 2 =
      h ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have habs : |(p.1 : ℝ) - (q.1 : ℝ)| = 1 := by exact_mod_cast ha
      have hsq1 : ((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 = 1 := by
        rw [← sq_abs, habs, one_pow]
      rw [hb]
      calc ((p.1 : ℝ) * h - (q.1 : ℝ) * h) * ((p.1 : ℝ) * h - (q.1 : ℝ) * h) +
            ((q.2 : ℝ) * h - (q.2 : ℝ) * h) * ((q.2 : ℝ) * h - (q.2 : ℝ) * h)
          = ((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 * h ^ 2 := by ring
        _ = h ^ 2 := by rw [hsq1, one_mul]
    · have habs : |(p.2 : ℝ) - (q.2 : ℝ)| = 1 := by exact_mod_cast hb
      have hsq2 : ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2 = 1 := by
        rw [← sq_abs, habs, one_pow]
      rw [ha]
      calc ((q.1 : ℝ) * h - (q.1 : ℝ) * h) * ((q.1 : ℝ) * h - (q.1 : ℝ) * h) +
            ((p.2 : ℝ) * h - (q.2 : ℝ) * h) * ((p.2 : ℝ) * h - (q.2 : ℝ) * h)
          = ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2 * h ^ 2 := by ring
        _ = h ^ 2 := by rw [hsq2, one_mul]
  have hnn : 0 ≤ ‖(⟨(p.1 : ℝ) * h, (p.2 : ℝ) * h⟩ : ℂ) - ⟨(q.1 : ℝ) * h, (q.2 : ℝ) * h⟩‖ :=
    norm_nonneg _
  nlinarith

private lemma finset_fold_min_pos {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a : α, 0 < f a) : 0 < s.fold min 1 f := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a _ _ ih =>
    rw [Finset.fold_cons]
    exact lt_min (hf a) ih

private lemma finset_fold_min_le {α : Type*} (s : Finset α) (f : α → ℝ)
    {x : α} (hx : x ∈ s) : s.fold min 1 f ≤ f x := by
  induction s using Finset.cons_induction with
  | empty => simp at hx
  | cons a _ _ ih =>
    rw [Finset.fold_cons]
    rcases Finset.mem_cons.mp hx with rfl | ht
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih ht)

/-- **Bramble–Hubbard–Thomée Discrete Dirichlet Convergence Theorem**:
Let `U ⊆ ℂ` be a bounded open domain satisfying the exterior sphere condition, let `g : ℂ → ℝ` be
harmonic on `U` and continuous on `closure U`, and let `u : ℝ → ℤ × ℤ → ℝ` be a family of grid
functions solving the five-point discrete Laplace equation on `{p | ⟨p.1 * h, p.2 * h⟩ ∈ U}` whose
exterior-neighbor values approach `g|_{frontier U}` uniformly as `h → 0⁺`. Then `u h` converges
uniformly on `{p | ⟨p.1 * h, p.2 * h⟩ ∈ U}` to `p ↦ g ⟨p.1 * h, p.2 * h⟩` as `h → 0⁺`. -/
theorem discreteHarmonic_uniform_tendsto_of_exteriorSphere
    {U : Set ℂ} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hext : ∀ ξ ∈ frontier U, ∃ y : ℂ, y ≠ ξ ∧ ∀ x ∈ closure U, x ≠ ξ → dist ξ y < dist x y)
    {g : ℂ → ℝ} (hg_harm : HarmonicOnNhd g U) (hg_cont : ContinuousOn g (closure U))
    {u : ℝ → ℤ × ℤ → ℝ}
    (hu_harm : ∀ h > 0, ∀ p : ℤ × ℤ, (⟨(p.1 : ℝ) * h, (p.2 : ℝ) * h⟩ : ℂ) ∈ U →
      4 * u h p - (u h (p.1 + 1, p.2) + u h (p.1 - 1, p.2) +
        u h (p.1, p.2 + 1) + u h (p.1, p.2 - 1)) = 0)
    (hu_bdry : ∀ ε > 0, ∃ h₀ > 0, ∀ h, 0 < h → h < h₀ →
      ∀ p q : ℤ × ℤ, (⟨(p.1 : ℝ) * h, (p.2 : ℝ) * h⟩ : ℂ) ∈ U →
        (⟨(q.1 : ℝ) * h, (q.2 : ℝ) * h⟩ : ℂ) ∉ U →
        |p.1 - q.1| + |p.2 - q.2| = 1 →
        ∀ ξ ∈ frontier U, ‖(⟨(q.1 : ℝ) * h, (q.2 : ℝ) * h⟩ : ℂ) - ξ‖ ≤ h →
          |u h q - g ξ| < ε) :
    ∀ ε > 0, ∃ h₁ > 0, ∀ h, 0 < h → h < h₁ →
      ∀ p : ℤ × ℤ, (⟨(p.1 : ℝ) * h, (p.2 : ℝ) * h⟩ : ℂ) ∈ U →
        |u h p - g ⟨(p.1 : ℝ) * h, (p.2 : ℝ) * h⟩| < ε := by
  classical
  intro ε hε
  let zGrid : ℝ → ℤ × ℤ → ℂ := fun h p ↦ ⟨(p.1 : ℝ) * h, (p.2 : ℝ) * h⟩
  -- Step 1: Uniform bound `M_u` on `|u h|` at all exterior boundary-neighbor nodes.
  obtain ⟨M_g, hMg⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hg_cont
  obtain ⟨h_b1, hh_b1, hbdry1⟩ := hu_bdry 1 one_pos
  let M_u : ℝ := |M_g| + 2
  have hMu_pos : 0 < M_u := by positivity
  have hu_bound : ∀ h, 0 < h → h < h_b1 → ∀ p q : ℤ × ℤ,
      zGrid h p ∈ U → zGrid h q ∉ U → isGridNeighbor p q → |u h q| ≤ M_u := by
    intro h hh hh_lt p q hp hq hnbr
    have hstep : ‖zGrid h q - zGrid h p‖ = h := by
      rw [norm_sub_rev]
      exact norm_gridStep_eq hh hnbr
    obtain ⟨ξ, hξ_fr, hξ_dist⟩ := exists_frontier_mem_segment_of_mem_of_notMem hU hp hq
    have hξ_le : ‖zGrid h q - ξ‖ ≤ h := hξ_dist.trans_eq hstep
    have hdiff := hbdry1 h hh hh_lt p q hp hq hnbr ξ hξ_fr hξ_le
    have hgξ : |g ξ| ≤ M_g := by
      simpa [Real.norm_eq_abs] using hMg ξ (frontier_subset_closure hξ_fr)
    have hleM : M_g ≤ |M_g| := le_abs_self M_g
    dsimp [M_u]
    rw [abs_lt] at hdiff
    rw [abs_le] at hgξ ⊢
    constructor <;> linarith
  -- Step 2: Local discrete barrier estimate around every boundary point `ξ ∈ frontier U`.
  have hlocal : ∀ ξ ∈ frontier U, ∃ r_ξ > 0, ∃ h_ξ > 0,
      ∀ h, 0 < h → h < h_ξ → ∀ p : ℤ × ℤ, zGrid h p ∈ U → zGrid h p ∈ ball ξ r_ξ →
        |u h p - g (zGrid h p)| < 3 * ε / 4 := by
    intro ξ hξ
    obtain ⟨y, hyξ, hy_ext⟩ := hext ξ hξ
    let R : ℝ := dist ξ y
    have hR_pos : 0 < R := dist_pos.mpr hyξ.symm
    have hcl_ge : ∀ x ∈ closure U, R ≤ ‖x - y‖ := fun x hx ↦ by
      rcases eq_or_ne x ξ with heq | hxξ
      · rw [heq]; exact (dist_eq_norm ξ y).le
      · exact (hy_ext x hx hxξ).le.trans_eq (dist_eq_norm x y)
    have hg_ξ : ContinuousWithinAt g (closure U) ξ := hg_cont ξ (frontier_subset_closure hξ)
    obtain ⟨η₁, hη₁_pos, hη₁_g⟩ := Metric.continuousWithinAt_iff.mp hg_ξ (ε / 8) (by positivity)
    obtain ⟨h_bε, hh_bε, hbdryε⟩ := hu_bdry (ε / 8) (by positivity)
    let η : ℝ := min (η₁ / 4) (R / 4)
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    let F_far : Set ℂ := closure U \ ball ξ η
    have hF_cpt : IsCompact F_far := hb.isCompact_closure.diff isOpen_ball
    have hw_cont_F : ContinuousOn (planarRationalBarrier y R) F_far := by
      intro x hx
      have hne : x - y ≠ 0 := by
        intro h0
        have : ‖x - y‖ = 0 := by rw [h0, norm_zero]
        linarith [hcl_ge x hx.1]
      have hn_cont : ContinuousAt (fun w : ℂ ↦ ‖w - y‖ ^ 2) x := by fun_prop
      exact (continuousAt_const.sub (continuousAt_const.div hn_cont
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)))).continuousWithinAt
    have hw_pos_F : ∀ x ∈ F_far, 0 < planarRationalBarrier y R x := fun x hx ↦ by
      have hxξ : x ≠ ξ := fun heq ↦ hx.2 (by rw [heq]; exact mem_ball_self hη_pos)
      have hgt : R < ‖x - y‖ := by simpa [R, dist_eq_norm] using hy_ext x hx.1 hxξ
      have hsq : R ^ 2 < ‖x - y‖ ^ 2 := pow_lt_pow_left₀ hgt hR_pos.le two_ne_zero
      rw [planarRationalBarrier]
      exact sub_pos.mpr (one_div_lt_one_div_of_lt (sq_pos_of_pos hR_pos) hsq)
    obtain ⟨m_ξ, hm_pos, hm_le⟩ :
        ∃ m_ξ > 0, ∀ x ∈ F_far, m_ξ ≤ planarRationalBarrier y R x := by
      rcases F_far.eq_empty_or_nonempty with hF_emp | hF_ne
      · exact ⟨1, one_pos, fun x hx ↦ False.elim (by rw [hF_emp] at hx; exact hx)⟩
      · obtain ⟨x_min, hx_min, hmin⟩ := hF_cpt.exists_isMinOn hF_ne hw_cont_F
        exact ⟨planarRationalBarrier y R x_min, hw_pos_F x_min hx_min, fun x hx ↦ hmin hx⟩
    let k_ξ : ℝ := (2 * M_u + |g ξ|) / m_ξ
    have hk_nn : 0 ≤ k_ξ := by positivity
    let L_w : ℝ := 16 / R ^ 3
    have hw_ξ0 : planarRationalBarrier y R ξ = 0 := by
      simp [planarRationalBarrier, R, dist_eq_norm]
    have hw_cont_ξ : ContinuousAt (planarRationalBarrier y R) ξ := by
      have hne : ξ - y ≠ 0 := sub_ne_zero.mpr hyξ.symm
      have hn_cont : ContinuousAt (fun w : ℂ ↦ ‖w - y‖ ^ 2) ξ := by fun_prop
      exact continuousAt_const.sub (continuousAt_const.div hn_cont
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)))
    obtain ⟨r₁, hr₁_pos, hr₁_w⟩ :=
      Metric.continuousAt_iff.mp hw_cont_ξ (ε / (8 * (k_ξ + 1))) (by positivity)
    let r_ξ : ℝ := min η₁ r₁
    have hr_ξ_pos : 0 < r_ξ := lt_min hη₁_pos hr₁_pos
    let h_ξ : ℝ := min (min h_b1 h_bε)
      (min (min (R / 2) η) (ε / (8 * (k_ξ + 1) * (L_w + 1))))
    have hh_ξ_pos : 0 < h_ξ := by
      refine lt_min (lt_min hh_b1 hh_bε) (lt_min (lt_min (half_pos hR_pos) hη_pos) ?_)
      positivity
    refine ⟨r_ξ, hr_ξ_pos, h_ξ, hh_ξ_pos, fun h hh hh_lt p hp_in hp_ball ↦ ?_⟩
    have hh_b1' : h < h_b1 := hh_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hh_bε' : h < h_bε := hh_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hh_R2 : h < R / 2 :=
      hh_lt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hh_η : h < η :=
      hh_lt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hh_L : h < ε / (8 * (k_ξ + 1) * (L_w + 1)) :=
      hh_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    let S : Finset (ℤ × ℤ) := (gridSupport_finite hb hh).toFinset
    have hmem_S : ∀ q : ℤ × ℤ, q ∈ S ↔ zGrid h q ∈ U :=
      fun _ ↦ (gridSupport_finite hb hh).mem_toFinset
    let W_h : ℤ × ℤ → ℝ := fun q ↦ planarRationalBarrier y R (zGrid h q) + L_w * h
    let err : ℤ × ℤ → ℝ := fun q ↦ u h q - g ξ
    let maj : ℤ × ℤ → ℝ := fun q ↦ ε / 4 + k_ξ * W_h q
    have hcomp : ∀ q ∈ S, |err q| ≤ maj q := by
      refine grid_abs_le_of_comparison S (fun q hqS ↦ ?_) (fun q hqS r hrS hnbr ↦ ?_)
      · have hqU : zGrid h q ∈ U := (hmem_S q).mp hqS
        have he_L : 4 * err q -
            (err (q.1 + 1, q.2) + err (q.1 - 1, q.2) +
              err (q.1, q.2 + 1) + err (q.1, q.2 - 1)) = 0 := by
          have hu0 := hu_harm h hh q hqU
          simp only [err]
          linarith
        rw [he_L, abs_zero]
        have hz_gt : h < ‖zGrid h q - y‖ :=
          hh_R2.trans_le ((by linarith : R / 2 ≤ R).trans (hcl_ge _ (subset_closure hqU)))
        have hw_super := planarRationalBarrier_fivePoint_pos y R hh hz_gt
        have h1 : zGrid h (q.1 + 1, q.2) = zGrid h q + h := by
          apply Complex.ext <;> simp [zGrid]; ring
        have h2 : zGrid h (q.1 - 1, q.2) = zGrid h q - h := by
          apply Complex.ext <;> simp [zGrid]; ring
        have h3 : zGrid h (q.1, q.2 + 1) = zGrid h q + Complex.I * h := by
          apply Complex.ext <;> simp [zGrid]; ring
        have h4 : zGrid h (q.1, q.2 - 1) = zGrid h q - Complex.I * h := by
          apply Complex.ext <;> simp [zGrid]; ring
        have hmaj_eq :
            4 * maj q - (maj (q.1 + 1, q.2) + maj (q.1 - 1, q.2) +
              maj (q.1, q.2 + 1) + maj (q.1, q.2 - 1)) =
            k_ξ * (4 * planarRationalBarrier y R (zGrid h q) -
              (planarRationalBarrier y R (zGrid h q + h) +
                planarRationalBarrier y R (zGrid h q - h) +
                planarRationalBarrier y R (zGrid h q + Complex.I * h) +
                planarRationalBarrier y R (zGrid h q - Complex.I * h))) := by
          simp only [maj, W_h, h1, h2, h3, h4]
          ring
        rw [hmaj_eq]
        exact mul_nonneg hk_nn hw_super.le
      · have hqU : zGrid h q ∈ U := (hmem_S q).mp hqS
        have hrU : zGrid h r ∉ U := fun hm ↦ hrS ((hmem_S r).mpr hm)
        have hstep : ‖zGrid h q - zGrid h r‖ = h := norm_gridStep_eq hh hnbr
        have hqy_ge : R ≤ ‖zGrid h q - y‖ := hcl_ge _ (subset_closure hqU)
        have hry_ge : R / 2 ≤ ‖zGrid h r - y‖ := by
          have htri := norm_sub_norm_le (zGrid h q - y) (zGrid h q - zGrid h r)
          have hsub_eq : (zGrid h q - y) - (zGrid h q - zGrid h r) = zGrid h r - y := by abel
          rw [hsub_eq, hstep] at htri
          linarith
        have hlip := abs_planarRationalBarrier_sub_le y hR_pos
          (le_trans (by linarith) hqy_ge) hry_ge
        rw [hstep] at hlip
        have hWh_ge : planarRationalBarrier y R (zGrid h q) ≤ W_h r := by
          have h1 := (abs_le.mp hlip).2
          dsimp [W_h, L_w] at h1 ⊢
          linarith
        have hwq_nn : 0 ≤ planarRationalBarrier y R (zGrid h q) := by
          rw [planarRationalBarrier]
          exact sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos hR_pos)
            (pow_le_pow_left₀ hR_pos.le hqy_ge 2))
        by_cases hnear : zGrid h q ∈ ball ξ η
        · obtain ⟨ξ', hξ'_fr, hξ'_dist⟩ := exists_frontier_mem_segment_of_mem_of_notMem hU hqU hrU
          have hξ'_le : ‖zGrid h r - ξ'‖ ≤ h := by
            refine hξ'_dist.trans_eq ?_
            rw [norm_sub_rev]
            exact hstep
          have hu_ξ' := hbdryε h hh hh_bε' q r hqU hrU hnbr ξ' hξ'_fr hξ'_le
          have hξ'_near : ξ' ∈ ball ξ η₁ := by
            rw [mem_ball, dist_eq_norm]
            have hqξ : ‖zGrid h q - ξ‖ < η := by simpa [mem_ball, dist_eq_norm] using hnear
            have h1 : ‖ξ' - ξ‖ ≤ ‖ξ' - zGrid h r‖ + ‖zGrid h r - zGrid h q‖ +
                ‖zGrid h q - ξ‖ := by
              have ha := norm_add_le
                ((ξ' - zGrid h r) + (zGrid h r - zGrid h q)) (zGrid h q - ξ)
              have hb := norm_add_le (ξ' - zGrid h r) (zGrid h r - zGrid h q)
              have heq : (ξ' - zGrid h r) + (zGrid h r - zGrid h q) + (zGrid h q - ξ) =
                  ξ' - ξ := by abel
              rw [heq] at ha
              linarith
            rw [norm_sub_rev ξ' (zGrid h r), norm_sub_rev (zGrid h r) (zGrid h q), hstep] at h1
            have hη_le : η ≤ η₁ / 4 := min_le_left _ _
            linarith
          have hg_ξ' := hη₁_g (frontier_subset_closure hξ'_fr) hξ'_near
          rw [Real.dist_eq] at hg_ξ'
          have herr_lt : |err r| < ε / 4 := by
            calc |u h r - g ξ| = |(u h r - g ξ') + (g ξ' - g ξ)| := by ring_nf
              _ ≤ |u h r - g ξ'| + |g ξ' - g ξ| := abs_add_le _ _
              _ < ε / 8 + ε / 8 := add_lt_add hu_ξ' hg_ξ'
              _ = ε / 4 := by ring
          have hW_nn : 0 ≤ k_ξ * W_h r := mul_nonneg hk_nn (hwq_nn.trans hWh_ge)
          dsimp [maj]
          linarith
        · have hq_far : zGrid h q ∈ F_far := ⟨subset_closure hqU, hnear⟩
          have hm_W : m_ξ ≤ W_h r := (hm_le _ hq_far).trans hWh_ge
          have hkW : 2 * M_u + |g ξ| ≤ k_ξ * W_h r := by
            calc 2 * M_u + |g ξ| = k_ξ * m_ξ := by
                  dsimp [k_ξ]; exact (div_mul_cancel₀ _ hm_pos.ne').symm
              _ ≤ k_ξ * W_h r := mul_le_mul_of_nonneg_left hm_W hk_nn
          have hur_le : |u h r| ≤ M_u := hu_bound h hh hh_b1' q r hqU hrU hnbr
          have herr_le : |err r| ≤ M_u + |g ξ| := by
            have ha := abs_sub (u h r) (g ξ)
            dsimp [err]
            linarith
          dsimp [maj]
          linarith
    have hpS : p ∈ S := (hmem_S p).mpr hp_in
    have hp_err : |u h p - g ξ| ≤ ε / 4 + k_ξ * W_h p := hcomp p hpS
    have hp_r₁ : dist (zGrid h p) ξ < r₁ :=
      (mem_ball.mp hp_ball).trans_le (min_le_right _ _)
    have hp_η₁ : zGrid h p ∈ ball ξ η₁ :=
      mem_ball.mpr ((mem_ball.mp hp_ball).trans_le (min_le_left _ _))
    have hw_p := hr₁_w hp_r₁
    rw [Real.dist_eq, hw_ξ0, sub_zero] at hw_p
    have hk_wp : k_ξ * planarRationalBarrier y R (zGrid h p) < ε / 8 := by
      have h1 : planarRationalBarrier y R (zGrid h p) ≤ |planarRationalBarrier y R (zGrid h p)| :=
        le_abs_self _
      have h2 : k_ξ * |planarRationalBarrier y R (zGrid h p)| <
          (k_ξ + 1) * (ε / (8 * (k_ξ + 1))) := by
        have hlt1 : k_ξ < k_ξ + 1 := lt_add_one k_ξ
        calc k_ξ * |planarRationalBarrier y R (zGrid h p)|
            ≤ k_ξ * (ε / (8 * (k_ξ + 1))) := mul_le_mul_of_nonneg_left hw_p.le hk_nn
          _ < (k_ξ + 1) * (ε / (8 * (k_ξ + 1))) :=
            mul_lt_mul_of_pos_right hlt1 (by positivity)
      have h3 : (k_ξ + 1) * (ε / (8 * (k_ξ + 1))) = ε / 8 := by
        have hne : k_ξ + 1 ≠ 0 := by positivity
        field_simp
      linarith [mul_le_mul_of_nonneg_left h1 hk_nn]
    have hk_Lh : k_ξ * (L_w * h) < ε / 8 := by
      have hLw_nn : 0 ≤ L_w := by dsimp [L_w]; positivity
      have h1 : k_ξ * (L_w * h) < (k_ξ + 1) * ((L_w + 1) * (ε / (8 * (k_ξ + 1) * (L_w + 1)))) := by
        calc k_ξ * (L_w * h)
            ≤ k_ξ * (L_w * (ε / (8 * (k_ξ + 1) * (L_w + 1)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh_L.le hLw_nn) hk_nn
          _ ≤ k_ξ * ((L_w + 1) * (ε / (8 * (k_ξ + 1) * (L_w + 1)))) := by
              gcongr; linarith
          _ < (k_ξ + 1) * ((L_w + 1) * (ε / (8 * (k_ξ + 1) * (L_w + 1)))) := by
              refine mul_lt_mul_of_pos_right (lt_add_one k_ξ) ?_
              positivity
      have h2 : (k_ξ + 1) * ((L_w + 1) * (ε / (8 * (k_ξ + 1) * (L_w + 1)))) = ε / 8 := by
        have hne1 : k_ξ + 1 ≠ 0 := by positivity
        have hne2 : L_w + 1 ≠ 0 := by positivity
        field_simp
      linarith
    have hg_p := hη₁_g (subset_closure hp_in) hp_η₁
    rw [Real.dist_eq] at hg_p
    dsimp [W_h] at hp_err
    calc |u h p - g (zGrid h p)|
        = |(u h p - g ξ) - (g (zGrid h p) - g ξ)| := by ring_nf
      _ ≤ |u h p - g ξ| + |g (zGrid h p) - g ξ| := abs_sub _ _
      _ < (ε / 4 + ε / 8 + ε / 8) + ε / 8 := by linarith
      _ < 3 * ε / 4 := by linarith
  -- Step 3: Finite subcover of the compact boundary `frontier U`.
  let r_fn : frontier U → ℝ := fun ξ ↦ (hlocal ξ.val ξ.property).choose
  have hr_fn_pos : ∀ ξ : frontier U, 0 < r_fn ξ := fun ξ ↦ (hlocal ξ.val ξ.property).choose_spec.1
  let h_fn : frontier U → ℝ := fun ξ ↦ (hlocal ξ.val ξ.property).choose_spec.2.choose
  have hh_fn_pos : ∀ ξ : frontier U, 0 < h_fn ξ :=
    fun ξ ↦ (hlocal ξ.val ξ.property).choose_spec.2.choose_spec.1
  have hh_fn_est : ∀ (ξ : frontier U) (h : ℝ), 0 < h → h < h_fn ξ →
      ∀ p : ℤ × ℤ, zGrid h p ∈ U → zGrid h p ∈ ball ξ.val (r_fn ξ) →
        |u h p - g (zGrid h p)| < 3 * ε / 4 :=
    fun ξ ↦ (hlocal ξ.val ξ.property).choose_spec.2.choose_spec.2
  have hfr_cpt : IsCompact (frontier U) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨F_cov, hF_sub⟩ := hfr_cpt.elim_finite_subcover (fun ξ : frontier U ↦ ball ξ.val (r_fn ξ))
    (fun _ ↦ isOpen_ball) (fun ξ hξ ↦ mem_iUnion.mpr ⟨⟨ξ, hξ⟩, mem_ball_self (hr_fn_pos ⟨ξ, hξ⟩)⟩)
  let V : Set ℂ := ⋃ ξ ∈ F_cov, ball ξ.val (r_fn ξ)
  have hV_open : IsOpen V := isOpen_biUnion fun _ _ ↦ isOpen_ball
  let h_strip : ℝ := F_cov.fold min 1 h_fn
  have hh_strip_pos : 0 < h_strip := finset_fold_min_pos F_cov hh_fn_pos
  have hh_strip_le : ∀ ξ ∈ F_cov, h_strip ≤ h_fn ξ :=
    fun _ hξ ↦ finset_fold_min_le F_cov h_fn hξ
  have hstrip_est : ∀ h, 0 < h → h < h_strip → ∀ p : ℤ × ℤ,
      zGrid h p ∈ U → zGrid h p ∈ V → |u h p - g (zGrid h p)| < 3 * ε / 4 := by
    intro h hh hh_lt p hpU hpV
    obtain ⟨ξ, hξF, hp_ball⟩ := mem_iUnion₂.mp hpV
    exact hh_fn_est ξ h hh (hh_lt.trans_le (hh_strip_le ξ hξF)) p hpU hp_ball
  -- Step 4: Compact interior core `K = closure U \ V ⊆ U` and quadratic torsion comparison.
  let K : Set ℂ := closure U \ V
  have hK_cpt : IsCompact K := hb.isCompact_closure.diff hV_open
  have hK_sub_U : K ⊆ U := fun x hx ↦ by
    by_contra hxU
    have hx_fr : x ∈ frontier U := ⟨hx.1, fun hint ↦ hxU (hU.interior_eq ▸ hint)⟩
    exact hx.2 (hF_sub hx_fr)
  rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
  · refine ⟨h_strip, hh_strip_pos, fun h hh hh_lt p hpU ↦ ?_⟩
    have hpV : zGrid h p ∈ V := by
      by_contra hnV
      have hmemK : zGrid h p ∈ K := ⟨subset_closure hpU, hnV⟩
      rw [hK_emp] at hmemK
      exact hmemK
    exact (hstrip_est h hh hh_lt p hpU hpV).trans (by linarith)
  · have hex_ρ : ∀ x : K, ∃ ρ > 0, closedBall x.val (3 * ρ) ⊆ U := fun x ↦ by
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x.val (hK_sub_U x.property)
      refine ⟨r / 4, by positivity, fun w hw ↦ hsub ?_⟩
      rw [mem_ball]
      exact (mem_closedBall.mp hw).trans_lt (by linarith)
    let ρ_fn : K → ℝ := fun x ↦ (hex_ρ x).choose
    have hρ_pos : ∀ x : K, 0 < ρ_fn x := fun x ↦ (hex_ρ x).choose_spec.1
    have hρ_sub : ∀ x : K, closedBall x.val (3 * ρ_fn x) ⊆ U := fun x ↦ (hex_ρ x).choose_spec.2
    obtain ⟨K_cov, hK_sub_cov⟩ := hK_cpt.elim_finite_subcover
      (fun x : K ↦ ball x.val (ρ_fn x)) (fun _ ↦ isOpen_ball)
      (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hρ_pos ⟨x, hx⟩)⟩)
    let δ : ℝ := K_cov.fold min 1 ρ_fn
    have hδ_pos : 0 < δ := finset_fold_min_pos K_cov hρ_pos
    have hδ_le : ∀ x ∈ K_cov, δ ≤ ρ_fn x := fun _ hx ↦ finset_fold_min_le K_cov ρ_fn hx
    let U' : Set ℂ := ⋃ x ∈ K_cov, ball x.val (2 * ρ_fn x)
    let K_box : Set ℂ := ⋃ x ∈ K_cov, closedBall x.val (3 * ρ_fn x)
    have hU'_bdd : Bornology.IsBounded U' :=
      hb.subset (iUnion₂_subset fun x _ ↦
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hρ_pos x]))).trans
          (hρ_sub x))
    have hK_box_cpt : IsCompact K_box :=
      K_cov.isCompact_biUnion fun x _ ↦ isCompact_closedBall x.val (3 * ρ_fn x)
    have hK_box_sub : K_box ⊆ U := iUnion₂_subset fun x _ ↦ hρ_sub x
    have hK_sub_U' : K ⊆ U' := fun z hz ↦ by
      obtain ⟨x, hxK, hz_ball⟩ := mem_iUnion₂.mp (hK_sub_cov hz)
      exact mem_iUnion₂.mpr ⟨x, hxK, ball_subset_ball (by linarith [hρ_pos x]) hz_ball⟩
    have hthick_sub : ∀ z ∈ U', ∀ w : ℂ, ‖w - z‖ ≤ δ → w ∈ K_box := by
      intro z hz w hwz
      obtain ⟨x, hxK, hz_ball⟩ := mem_iUnion₂.mp hz
      refine mem_iUnion₂.mpr ⟨x, hxK, mem_closedBall.mpr ?_⟩
      rw [dist_eq_norm]
      have hzx : ‖z - x.val‖ < 2 * ρ_fn x := by simpa [mem_ball, dist_eq_norm] using hz_ball
      have hδx : δ ≤ ρ_fn x := hδ_le x hxK
      calc ‖w - x.val‖ = ‖(w - z) + (z - x.val)‖ := by abel_nf
        _ ≤ ‖w - z‖ + ‖z - x.val‖ := norm_add_le _ _
        _ ≤ 3 * ρ_fn x := by linarith
    -- Bound 4th partial derivatives of `g` on `K_box ⊆ U`.
    have hg_smooth : ContDiffOn ℝ ⊤ g U := hg_harm.analyticOnNhd.contDiffOn hU.uniqueDiffOn
    have hDx4_cont : ContinuousOn (dirIterDeriv 1 4 g) K_box :=
      (contDiffOn_dirIterDeriv 1 hU hg_smooth 4).continuousOn.mono hK_box_sub
    have hDy4_cont : ContinuousOn (dirIterDeriv Complex.I 4 g) K_box :=
      (contDiffOn_dirIterDeriv Complex.I hU hg_smooth 4).continuousOn.mono hK_box_sub
    obtain ⟨Mx, hMx⟩ := hK_box_cpt.exists_bound_of_continuousOn hDx4_cont
    obtain ⟨My, hMy⟩ := hK_box_cpt.exists_bound_of_continuousOn hDy4_cont
    let M₄ : ℝ := max (max Mx My) 0 + 1
    have hM₄_pos : 0 < M₄ := by positivity
    obtain ⟨R_dom, hR_dom_sub⟩ := hb.subset_ball (0 : ℂ)
    let R_b : ℝ := max R_dom 1
    have hRb_pos : 0 < R_b := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hU_sub_Rb : ∀ z ∈ U, ‖z‖ ≤ R_b := fun z hz ↦ by
      have hlt : ‖z‖ < R_dom := by simpa [mem_ball_zero_iff] using hR_dom_sub hz
      exact hlt.le.trans (le_max_left _ _)
    let h₁ : ℝ := min (min h_strip δ)
      (Real.sqrt ((ε / 8) / ((M₄ / 24) * R_b ^ 2)))
    have hh₁_pos : 0 < h₁ := by
      refine lt_min (lt_min hh_strip_pos hδ_pos) (Real.sqrt_pos.mpr ?_)
      positivity
    refine ⟨h₁, hh₁_pos, fun h hh hh_lt p hpU ↦ ?_⟩
    have hh_strip' : h < h_strip := hh_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hh_δ : h < δ := hh_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hh_sq_lt : (M₄ / 24) * R_b ^ 2 * h ^ 2 < ε / 8 := by
      have hh_rt : h < Real.sqrt ((ε / 8) / ((M₄ / 24) * R_b ^ 2)) :=
        hh_lt.trans_le (min_le_right _ _)
      have hsq : h ^ 2 < (ε / 8) / ((M₄ / 24) * R_b ^ 2) := by
        calc h ^ 2 < Real.sqrt ((ε / 8) / ((M₄ / 24) * R_b ^ 2)) ^ 2 :=
              pow_lt_pow_left₀ hh_rt hh.le two_ne_zero
          _ = (ε / 8) / ((M₄ / 24) * R_b ^ 2) := Real.sq_sqrt (by positivity)
      have hmul := (lt_div_iff₀ (by positivity : 0 < (M₄ / 24) * R_b ^ 2)).mp hsq
      linarith
    by_cases hpU' : zGrid h p ∈ U'
    · let S' : Finset (ℤ × ℤ) := (gridSupport_finite hU'_bdd hh).toFinset
      have hmem_S' : ∀ q : ℤ × ℤ, q ∈ S' ↔ zGrid h q ∈ U' :=
        fun _ ↦ (gridSupport_finite hU'_bdd hh).mem_toFinset
      let err' : ℤ × ℤ → ℝ := fun q ↦ u h q - g (zGrid h q)
      let maj' : ℤ × ℤ → ℝ := fun q ↦
        3 * ε / 4 + (M₄ / 24) * h ^ 2 * (R_b ^ 2 - ‖zGrid h q‖ ^ 2)
      have hcomp' : ∀ q ∈ S', |err' q| ≤ maj' q := by
        refine grid_abs_le_of_comparison S' (fun q hqS' ↦ ?_) (fun q hqS' r hrS' hnbr ↦ ?_)
        · have hqU' : zGrid h q ∈ U' := (hmem_S' q).mp hqS'
          have hqU : zGrid h q ∈ U :=
            hK_box_sub (hthick_sub _ hqU' _ (by rw [sub_self, norm_zero]; exact hδ_pos.le))
          have hu0 := hu_harm h hh q hqU
          have h1 : zGrid h (q.1 + 1, q.2) = zGrid h q + h := by
            apply Complex.ext <;> simp [zGrid]; ring
          have h2 : zGrid h (q.1 - 1, q.2) = zGrid h q - h := by
            apply Complex.ext <;> simp [zGrid]; ring
          have h3 : zGrid h (q.1, q.2 + 1) = zGrid h q + Complex.I * h := by
            apply Complex.ext <;> simp [zGrid]; ring
          have h4 : zGrid h (q.1, q.2 - 1) = zGrid h q - Complex.I * h := by
            apply Complex.ext <;> simp [zGrid]; ring
          have herr'_L :
              4 * err' q - (err' (q.1 + 1, q.2) + err' (q.1 - 1, q.2) +
                err' (q.1, q.2 + 1) + err' (q.1, q.2 - 1)) =
              -(4 * g (zGrid h q) -
                (g (zGrid h q + h) + g (zGrid h q - h) +
                  g (zGrid h q + Complex.I * h) + g (zGrid h q - Complex.I * h))) := by
            simp only [err', h1, h2, h3, h4]
            linarith
          have hseg_x_K : ∀ t ∈ Icc ((zGrid h q).re - h) ((zGrid h q).re + h),
              (⟨t, (zGrid h q).im⟩ : ℂ) ∈ K_box := fun t ht ↦ by
            refine hthick_sub _ hqU' _ ?_
            have hn : ‖(⟨t, (zGrid h q).im⟩ : ℂ) - zGrid h q‖ = |t - (zGrid h q).re| := by
              have hsub_eq : (⟨t, (zGrid h q).im⟩ : ℂ) - zGrid h q = (t - (zGrid h q).re : ℝ) := by
                apply Complex.ext <;> simp
              rw [hsub_eq, Complex.norm_real, Real.norm_eq_abs]
            rw [hn, abs_le]
            exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have hseg_y_K : ∀ t ∈ Icc ((zGrid h q).im - h) ((zGrid h q).im + h),
              (⟨(zGrid h q).re, t⟩ : ℂ) ∈ K_box := fun t ht ↦ by
            refine hthick_sub _ hqU' _ ?_
            have hn : ‖(⟨(zGrid h q).re, t⟩ : ℂ) - zGrid h q‖ = |t - (zGrid h q).im| := by
              have hsub_eq : (⟨(zGrid h q).re, t⟩ : ℂ) - zGrid h q =
                  ((t - (zGrid h q).im : ℝ) : ℂ) * Complex.I := by
                apply Complex.ext <;> simp
              rw [hsub_eq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
            rw [hn, abs_le]
            exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have htrunc := harmonic_fivePoint_truncation_le (M₄ := M₄) hU hg_harm hh
            (fun t ht ↦ hK_box_sub (hseg_x_K t ht))
            (fun t ht ↦ hK_box_sub (hseg_y_K t ht))
            (fun t ht ↦ by
              have hb1 : |dirIterDeriv 1 4 g ⟨t, (zGrid h q).im⟩| ≤ Mx := by
                simpa [Real.norm_eq_abs] using hMx _ (hseg_x_K t ht)
              have : Mx ≤ max (max Mx My) 0 := (le_max_left _ _).trans (le_max_left _ _)
              dsimp [M₄]; linarith)
            (fun t ht ↦ by
              have hb2 : |dirIterDeriv Complex.I 4 g ⟨(zGrid h q).re, t⟩| ≤ My := by
                simpa [Real.norm_eq_abs] using hMy _ (hseg_y_K t ht)
              have : My ≤ max (max Mx My) 0 := (le_max_right _ _).trans (le_max_left _ _)
              dsimp [M₄]; linarith)
          have htors := quadraticTorsion_fivePoint_eq R_b h q
          dsimp only at htors
          have hmaj'_L :
              4 * maj' q - (maj' (q.1 + 1, q.2) + maj' (q.1 - 1, q.2) +
                maj' (q.1, q.2 + 1) + maj' (q.1, q.2 - 1)) = (M₄ / 6) * h ^ 4 := by
            simp only [maj', h1, h2, h3, h4]
            calc 4 * (3 * ε / 4 + M₄ / 24 * h ^ 2 * (R_b ^ 2 - ‖zGrid h q‖ ^ 2)) -
                  (3 * ε / 4 + M₄ / 24 * h ^ 2 * (R_b ^ 2 - ‖zGrid h q + h‖ ^ 2) +
                    (3 * ε / 4 + M₄ / 24 * h ^ 2 * (R_b ^ 2 - ‖zGrid h q - h‖ ^ 2)) +
                    (3 * ε / 4 + M₄ / 24 * h ^ 2 * (R_b ^ 2 - ‖zGrid h q + Complex.I * h‖ ^ 2)) +
                    (3 * ε / 4 + M₄ / 24 * h ^ 2 * (R_b ^ 2 - ‖zGrid h q - Complex.I * h‖ ^ 2)))
                = (M₄ / 24) * h ^ 2 *
                    (4 * (R_b ^ 2 - ‖zGrid h q‖ ^ 2) -
                      ((R_b ^ 2 - ‖zGrid h q + h‖ ^ 2) + (R_b ^ 2 - ‖zGrid h q - h‖ ^ 2) +
                        (R_b ^ 2 - ‖zGrid h q + Complex.I * h‖ ^ 2) +
                        (R_b ^ 2 - ‖zGrid h q - Complex.I * h‖ ^ 2))) := by ring
              _ = (M₄ / 24) * h ^ 2 * (4 * h ^ 2) := by rw [htors]
              _ = (M₄ / 6) * h ^ 4 := by ring
          rw [herr'_L, abs_neg, hmaj'_L]
          exact htrunc
        · have hqU' : zGrid h q ∈ U' := (hmem_S' q).mp hqS'
          have hr_notU' : zGrid h r ∉ U' := fun hm ↦ hrS' ((hmem_S' r).mpr hm)
          have hstep : ‖zGrid h r - zGrid h q‖ = h := by
            rw [norm_sub_rev]
            exact norm_gridStep_eq hh hnbr
          have hrU : zGrid h r ∈ U :=
            hK_box_sub (hthick_sub _ hqU' _ (hstep.trans_lt hh_δ).le)
          have hrV : zGrid h r ∈ V := by
            by_contra hnV
            exact hr_notU' (hK_sub_U' ⟨subset_closure hrU, hnV⟩)
          have herr_r := hstrip_est h hh hh_strip' r hrU hrV
          have hr_norm : ‖zGrid h r‖ ^ 2 ≤ R_b ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hU_sub_Rb _ hrU) 2
          have htors_nn : 0 ≤ (M₄ / 24) * h ^ 2 * (R_b ^ 2 - ‖zGrid h r‖ ^ 2) :=
            mul_nonneg (by positivity) (sub_nonneg.mpr hr_norm)
          dsimp [err', maj']
          linarith
      have hp_le := hcomp' p ((hmem_S' p).mpr hpU')
      dsimp [err', maj'] at hp_le
      have hcoeff_nn : 0 ≤ (M₄ / 24) * h ^ 2 := by positivity
      have htors_le : (M₄ / 24) * h ^ 2 * (R_b ^ 2 - ‖zGrid h p‖ ^ 2) ≤
          (M₄ / 24) * R_b ^ 2 * h ^ 2 := by
        nlinarith [mul_nonneg hcoeff_nn (sq_nonneg ‖zGrid h p‖)]
      linarith
    · have hpV : zGrid h p ∈ V := by
        by_contra hnV
        exact hpU' (hK_sub_U' ⟨subset_closure hpU, hnV⟩)
      exact (hstrip_est h hh hh_strip' p hpU hpV).trans (by linarith)

end PaperLib.NumericalAnalysis

end
