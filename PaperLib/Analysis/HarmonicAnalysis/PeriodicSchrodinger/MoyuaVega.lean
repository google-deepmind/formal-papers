/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.PeriodicSchrodinger.Basic

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.ExponentialSum.KusminLandau
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
import TauCeti.MeasureTheory.Integral.RieszPotential.Bounded
import TauCeti.MeasureTheory.Integral.RieszPotential.FiniteMeasure

/-!
# Moyua–Vega Local-in-Time $L^4$ Maximal Estimate for Periodic Linear Schrödinger Evolutions

This module proves **Moyua–Vega's local-in-time $L^4$ maximal estimate** for 1D periodic linear
Schrödinger evolutions on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ (`UnitAddCircle`) and $[0, 1]$
under standard Lean axioms, both with the sharp logarithmic factor $(1 + \log N)^{1/4}$ and with
polynomial loss $N^{\varepsilon}$ ($\varepsilon > 0$):

1. **Symmetric quadratic Dirichlet–Schrödinger kernel** (`AddCircle.periodicSchrodingerKernel`):
   $K_N(z, s) = \sum_{n = -N}^{N} e^{2 \pi i (n z + n^2 s)}$, spatial $1$-periodicity
   (`AddCircle.periodicSchrodingerKernel_add_int_left`), trivial bound $2 N + 1$
   (`AddCircle.norm_periodicSchrodingerKernel_le`), and short-time oscillatory decay
   $|K_N(z, s)| \le 4 \sqrt{1 + \log N} \sqrt{N} |z|^{-1/2}$ for $0 < |z| \le 1 / 2$ and
   $|s| \le 1 / (8 N)$ (`AddCircle.norm_periodicSchrodingerKernel_le_sqrt_log_div_sqrt_abs`),
   proved via Weyl squaring + Jordan's sine inequality and discrete Kusmin–Landau
   (`CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau`).
2. **1D Hardy–Littlewood–Sobolev + $T T^*$ linearized $L^4$ estimate**
   (`AddCircle.integral_norm_periodicSchrodingerSum_pow_four_le_of_measurable`):
   combining `TauCeti.exists_eLpNorm_rieszPotential_le` ($\alpha = 1 / 2$, $p = 4 / 3$, $q = 4$)
   with `AddCircle.norm_periodicSchrodingerKernel_sub_le` bounds $L^4([0, 1])$ uniformly along
   measurable stopping times $t : \mathbb{R} \to [-1 / (16 N), 1 / (16 N)]$.
3. **Short-time and general-time Moyua–Vega $L^4$ maximal theorems**:
   finite-grid measurable argmax selection (`Nat.findGreatest`) + Heine–Cantor uniform continuity
   yield the short-time bound (`AddCircle.moyuaVega_shortTime_L4_le`), and covering
   $(t_0, t_0 + \eta)$ by $\lceil 8 N \eta \rceil$ short subintervals yields the general local
   $L^4$ maximal estimates on `[0, 1]` and `UnitAddCircle` (`AddCircle.moyuaVega_local_L4_log_le`,
   `AddCircle.moyuaVega_local_L4_le`, `AddCircle.moyuaVega_local_L4_Icc_le`,
   `AddCircle.moyuaVega_local_L4_one_le`, `AddCircle.moyuaVega_local_L4_circle_le`).

## Main declarations

* Oscillatory kernel & pointwise decay: `AddCircle.periodicSchrodingerKernel`,
  `AddCircle.periodicSchrodingerKernel_def`, `AddCircle.periodicSchrodingerKernel_zero_left_zero`,
  `AddCircle.periodicSchrodingerKernel_add_int_left`,
  `AddCircle.norm_periodicSchrodingerKernel_le`,
  `AddCircle.norm_periodicSchrodingerKernel_le_sqrt_log_div_sqrt_abs`,
  `AddCircle.norm_periodicSchrodingerKernel_sub_le`.
* Linearized measurable stopping-time $L^4$ bound:
  `AddCircle.integral_norm_periodicSchrodingerSum_pow_four_le_of_measurable`.
* Short-time & general-time Moyua–Vega maximal theorems:
  `AddCircle.moyuaVega_shortTime_L4_le`, `AddCircle.moyuaVega_local_L4_log_le`,
  `AddCircle.moyuaVega_local_L4_Icc_log_le`, `AddCircle.moyuaVega_local_L4_le`,
  `AddCircle.moyuaVega_local_L4_Icc_le`, `AddCircle.moyuaVega_local_L4_one_log_le`,
  `AddCircle.moyuaVega_local_L4_one_le`, `AddCircle.moyuaVega_local_L4_circle_log_le`,
  `AddCircle.moyuaVega_local_L4_circle_le`.

## References

* Alex Barron, *An $L^4$ maximal estimate for quadratic Weyl sums*, arXiv:2011.09885 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace AddCircle

/-! ### Part 1: Symmetric Quadratic Dirichlet–Schrödinger Kernel -/

/-- Symmetric quadratic Dirichlet–Schrödinger kernel of frequency cutoff `N`:
`K_N(z, s) = ∑ n ∈ Finset.Icc (-N) N, exp (2 π i (n z + n² s))`. -/
def periodicSchrodingerKernel (N : ℕ) (z s : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
    Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (z : ℂ) + (n : ℂ) ^ 2 * (s : ℂ)))

theorem periodicSchrodingerKernel_def (N : ℕ) (z s : ℝ) :
    periodicSchrodingerKernel N z s =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (z : ℂ) + (n : ℂ) ^ 2 * (s : ℂ))) :=
  (rfl)

/-- `periodicSchrodingerKernel N` coincides with `periodicSchrodingerSum` for unit coefficients on
`Finset.Icc (-N) N`. -/
theorem periodicSchrodingerKernel_eq_periodicSchrodingerSum (N : ℕ) (z s : ℝ) :
    periodicSchrodingerKernel N z s =
      periodicSchrodingerSum (fun _ ↦ 1) (Finset.Icc (-(N : ℤ)) N) z s := by
  simp [periodicSchrodingerKernel_def, periodicSchrodingerSum_def]

@[simp, grind =] theorem periodicSchrodingerKernel_zero (z s : ℝ) :
    periodicSchrodingerKernel 0 z s = 1 := by simp [periodicSchrodingerKernel_def]

@[simp, grind =] theorem periodicSchrodingerKernel_zero_left_zero (N : ℕ) :
    periodicSchrodingerKernel N 0 0 = 2 * (N : ℂ) + 1 := by
  have hcard : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by rw [Int.card_Icc]; omega
  simp [periodicSchrodingerKernel_def, hcard]

/-- Spatial `ℤ`-periodicity of `periodicSchrodingerKernel` in its first real argument. -/
@[simp, grind =] theorem periodicSchrodingerKernel_add_int_left (N : ℕ) (z : ℝ) (k : ℤ) (s : ℝ) :
    periodicSchrodingerKernel N (z + k) s = periodicSchrodingerKernel N z s := by
  rw [periodicSchrodingerKernel_eq_periodicSchrodingerSum,
    periodicSchrodingerKernel_eq_periodicSchrodingerSum]
  exact periodicSchrodingerSum_add_int_left (fun _ ↦ 1) _ z k s

/-- Spatial `1`-periodicity of `periodicSchrodingerKernel`. -/
theorem periodicSchrodingerKernel_periodic_left (N : ℕ) (s : ℝ) :
    Function.Periodic (fun z ↦ periodicSchrodingerKernel N z s) 1 := fun z ↦ by
  simpa using periodicSchrodingerKernel_add_int_left N z 1 s

/-- Trivial triangle-inequality upper bound `‖periodicSchrodingerKernel N z s‖ ≤ 2 * N + 1`. -/
theorem norm_periodicSchrodingerKernel_le (N : ℕ) (z s : ℝ) :
    ‖periodicSchrodingerKernel N z s‖ ≤ 2 * (N : ℝ) + 1 := by
  rw [periodicSchrodingerKernel_eq_periodicSchrodingerSum]
  have hcard : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by rw [Int.card_Icc]; omega
  simpa [hcard] using norm_periodicSchrodingerSum_le (fun _ ↦ 1) (Finset.Icc (-(N : ℤ)) N) z s

private lemma periodicSchrodingerKernel_eq_sum_stdExp (N : ℕ) (z s : ℝ) :
    periodicSchrodingerKernel N z s =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, CircleMethod.stdExp ((n : ℝ) * z + (n : ℝ) ^ 2 * s) := by
  rw [periodicSchrodingerKernel_def]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [CircleMethod.stdExp_def]; congr 1; push_cast; ring

/-! ### Part 2: Short-Time Oscillatory Kernel Bound (3 Regimes) -/

private lemma distInt_eq_abs_of_le_half {β : ℝ} (h : |β| ≤ 1 / 2) : Real.distInt β = |β| := by
  refine le_antisymm (by simpa using Real.distInt_le_abs_sub_int β 0) ?_
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq β; rw [hm]
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases lt_trichotomy m 0 with hlt | rfl | hgt
  · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    have hpos : 0 < β - (m : ℝ) := by linarith
    have hge : |β| ≤ β - (m : ℝ) := by
      rcases le_total 0 β with h0 | h0 <;> [rw [abs_of_nonneg h0]; rw [abs_of_nonpos h0]] <;>
        linarith
    rwa [abs_of_pos hpos]
  · simp
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hgt
    have hneg : β - (m : ℝ) < 0 := by linarith
    have hge : |β| ≤ -(β - (m : ℝ)) := by
      rcases le_total 0 β with h0 | h0 <;> [rw [abs_of_nonneg h0]; rw [abs_of_nonpos h0]] <;>
        linarith
    rwa [abs_of_neg hneg]

private lemma norm_sq_periodicSchrodingerKernel_le_of_pos_abs {N : ℕ} (hN : 1 ≤ N) (z : ℝ)
    {s : ℝ} (hs_pos : 0 < |s|) (hs_le : |s| ≤ 1 / (8 * (N : ℝ))) :
    ‖periodicSchrodingerKernel N z s‖ ^ 2 ≤ 3 * (1 + Real.log N) / |s| := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN)
  set S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  have hcardS : (S.card : ℝ) = 2 * (N : ℝ) + 1 := by
    exact_mod_cast (show S.card = 2 * N + 1 by dsimp [S]; rw [Int.card_Icc]; omega)
  have hexpand : ((‖periodicSchrodingerKernel N z s‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ S ×ˢ S, CircleMethod.stdExp (((p.1 - p.2 : ℤ) : ℝ) * z +
        (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * s)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', periodicSchrodingerKernel_eq_sum_stdExp,
      map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [show (starRingEnd ℂ) (CircleMethod.stdExp ((p.2 : ℝ) * z + (p.2 : ℝ) ^ 2 * s)) =
      CircleMethod.stdExp (-((p.2 : ℝ) * z + (p.2 : ℝ) ^ 2 * s)) from CircleMethod.star_stdExp _,
      ← CircleMethod.stdExp_add]; congr 1; push_cast; ring
  set D : Finset ℤ := Finset.Icc (-2 * (N : ℤ)) (2 * (N : ℤ))
  have hmaps : ∀ p ∈ S ×ˢ S, p.1 - p.2 ∈ D := fun p hp ↦ by
    simp only [S, D, Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega
  have hfiber := Finset.sum_fiberwise_of_maps_to hmaps fun p : ℤ × ℤ ↦
    CircleMethod.stdExp (((p.1 - p.2 : ℤ) : ℝ) * z + (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * s))
  have hnorm_le : ‖periodicSchrodingerKernel N z s‖ ^ 2 ≤
      ∑ d ∈ D, ‖∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 - p.2 = d),
        CircleMethod.stdExp (((p.1 - p.2 : ℤ) : ℝ) * z +
          (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * s))‖ := by
    rw [show ‖periodicSchrodingerKernel N z s‖ ^ 2 =
      ‖((‖periodicSchrodingerKernel N z s‖ ^ 2 : ℝ) : ℂ)‖ by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)], hexpand, ← hfiber]
    exact norm_sum_le _ _
  have hfiber_bound (d : ℤ) (hd : d ∈ D) :
      ‖∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 - p.2 = d),
        CircleMethod.stdExp (((p.1 - p.2 : ℤ) : ℝ) * z +
          (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * s))‖ ≤
        if d = 0 then 2 * (N : ℝ) + 1 else 1 / (2 * |(d : ℝ)| * |s|) := by
    by_cases hd0 : d = 0
    · subst hd0; rw [ite_eq_left rfl]
      have hcard0 : ((S ×ˢ S).filter (fun p ↦ p.1 - p.2 = 0)).card = S.card :=
        Finset.card_bij (fun p _ ↦ p.2)
          (fun p hp ↦ (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).2)
          (fun _ hp₁ _ hp₂ _ ↦ by
            have := (Finset.mem_filter.1 hp₁).2; have := (Finset.mem_filter.1 hp₂).2; ext <;> omega)
          (fun m hm ↦ ⟨(m, m), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hm, hm⟩, sub_self m⟩,
            rfl⟩)
      exact ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦
        CircleMethod.norm_stdExp _)).trans_eq (by simp [hcard0, hcardS])
    · rw [ite_eq_right hd0]
      set A : ℤ := max (-(N : ℤ)) (-(N : ℤ) - d) - 1
      set B : ℤ := min (N : ℤ) ((N : ℤ) - d)
      have hAB : A ≤ B := by simp only [D, Finset.mem_Icc] at hd; dsimp [A, B]; omega
      have hbij : ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 - p.2 = d),
            CircleMethod.stdExp (((p.1 - p.2 : ℤ) : ℝ) * z +
              (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * s)) =
          CircleMethod.stdExp ((d : ℝ) * z + (d : ℝ) ^ 2 * s) *
            ∑ m ∈ Finset.Ioc A B, CircleMethod.stdExp ((m : ℝ) * (2 * (d : ℝ) * s)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun p _ ↦ p.2)
          (fun p hp ↦ by
            obtain ⟨hpS, _⟩ := Finset.mem_filter.1 hp; obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hpS
            simp only [S, Finset.mem_Icc] at hp1 hp2; rw [Finset.mem_Ioc]; dsimp [A, B]; omega)
          (fun _ hp₁ _ hp₂ _ ↦ by
            have := (Finset.mem_filter.1 hp₁).2; have := (Finset.mem_filter.1 hp₂).2; ext <;> omega)
          (fun m hm ↦ by
            rw [Finset.mem_Ioc] at hm; dsimp [A, B] at hm
            refine ⟨(m + d, m),
              Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, by omega⟩, rfl⟩ <;>
              (simp only [S, Finset.mem_Icc]; omega))
          fun p hp ↦ by
            have hdiff : p.1 = p.2 + d := by have := (Finset.mem_filter.1 hp).2; omega
            rw [← CircleMethod.stdExp_add]; congr 1
            rw [show p.1 - p.2 = d from (Finset.mem_filter.1 hp).2, hdiff]; push_cast; ring
      have hd_abs_pos : (0 : ℝ) < |(d : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hd0)
      have hd_abs_le : |(d : ℝ)| ≤ 2 * (N : ℝ) := by
        simp only [D, Finset.mem_Icc] at hd
        exact abs_le.2 ⟨by exact_mod_cast hd.1, by exact_mod_cast hd.2⟩
      set β : ℝ := 2 * (d : ℝ) * s
      have hβ_abs_pos : 0 < |β| := by
        dsimp [β]; rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]; positivity
      have hdist_β : Real.distInt β = |β| := distInt_eq_abs_of_le_half <| by
        dsimp [β]; rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hd_abs_le zero_le_two) hs_le (abs_nonneg s)
          (by positivity)).trans_eq (by field_simp [hN_pos.ne']; ring)
      rw [hbij, norm_mul, CircleMethod.norm_stdExp, one_mul]
      refine (CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap hAB β).trans ?_
      refine (Real.expSumCap_le_inv_distInt (hdist_β ▸ hβ_abs_pos)).trans_eq ?_
      rw [hdist_β]; dsimp [β]; rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, one_div]
  have hsum_D : ∑ d ∈ D, (if d = 0 then 2 * (N : ℝ) + 1 else 1 / (2 * |(d : ℝ)| * |s|)) =
      (2 * (N : ℝ) + 1) + (harmonic (2 * N) : ℝ) / |s| := by
    have hdisj1 : Disjoint ({0} : Finset ℤ)
        (Finset.Icc (1 : ℤ) (2 * (N : ℤ)) ∪ Finset.Icc (-2 * (N : ℤ)) (-1)) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]; omega
    have hdisj2 : Disjoint (Finset.Icc (1 : ℤ) (2 * (N : ℤ)))
        (Finset.Icc (-2 * (N : ℤ)) (-1)) :=
      Finset.disjoint_left.2 fun _ h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
    have hsplit : D = {0} ∪ (Finset.Icc (1 : ℤ) (2 * (N : ℤ)) ∪
        Finset.Icc (-2 * (N : ℤ)) (-1)) := by
      ext d; simp only [D, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton,
      ite_eq_left rfl]
    have hpos_eq : ∑ d ∈ Finset.Icc (1 : ℤ) (2 * (N : ℤ)),
        (if d = 0 then 2 * (N : ℝ) + 1 else 1 / (2 * |(d : ℝ)| * |s|)) =
        (harmonic (2 * N) : ℝ) / (2 * |s|) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.sum_div]
      refine Finset.sum_bij' (fun d _ ↦ d.toNat) (fun k _ ↦ (k : ℤ))
        (fun d hd ↦ by rw [Finset.mem_Icc] at hd ⊢; omega)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
        (fun d hd ↦ by rw [Finset.mem_Icc] at hd; omega) (fun _ _ ↦ by simp) fun d hd ↦ ?_
      rw [Finset.mem_Icc] at hd
      have hd_nn : (0 : ℝ) ≤ d := by exact_mod_cast (show (0 : ℤ) ≤ d by omega)
      have hcast : ((d.toNat : ℕ) : ℝ) = (d : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [ite_eq_right (by omega), abs_of_nonneg hd_nn, Rat.cast_inv, Rat.cast_natCast, hcast]
      field_simp [hs_pos.ne']
    have hneg_eq : ∑ d ∈ Finset.Icc (-2 * (N : ℤ)) (-1),
        (if d = 0 then 2 * (N : ℝ) + 1 else 1 / (2 * |(d : ℝ)| * |s|)) =
        ∑ d ∈ Finset.Icc (1 : ℤ) (2 * (N : ℤ)),
          (if d = 0 then 2 * (N : ℝ) + 1 else 1 / (2 * |(d : ℝ)| * |s|)) :=
      Finset.sum_bij (fun d _ ↦ -d) (fun _ hd ↦ by rw [Finset.mem_Icc] at hd ⊢; omega)
        (fun _ _ _ _ h ↦ by omega) (fun d hd ↦ ⟨-d, by rw [Finset.mem_Icc] at hd ⊢; omega,
          neg_neg d⟩)
        fun d hd ↦ by rw [Finset.mem_Icc] at hd; simp [show d ≠ 0 by omega, show -d ≠ 0 by omega]
    rw [hneg_eq, hpos_eq]; ring
  have hdiag_le : 2 * (N : ℝ) + 1 ≤ (1 / 2) / |s| := by
    have hNs : |s| * (8 * (N : ℝ)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hs_le
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [le_div_iff₀ hs_pos]; linarith [mul_le_mul_of_nonneg_right hN1 hs_pos.le]
  have hharm_le : (harmonic (2 * N) : ℝ) ≤ 2 + Real.log N := by
    have hh := harmonic_le_one_add_log (2 * N)
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero hN_pos.ne'] at hh
    linarith [(Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num : (2 : ℝ) - 1 ≤ 1)]
  calc ‖periodicSchrodingerKernel N z s‖ ^ 2
      ≤ (2 * (N : ℝ) + 1) + (harmonic (2 * N) : ℝ) / |s| :=
        (hnorm_le.trans (Finset.sum_le_sum hfiber_bound)).trans_eq hsum_D
    _ ≤ (1 / 2) / |s| + (2 + Real.log N) / |s| :=
        add_le_add hdiag_le (div_le_div_of_nonneg_right hharm_le hs_pos.le)
    _ ≤ 3 * (1 + Real.log N) / |s| := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith [Real.log_natCast_nonneg N]) hs_pos.le

private lemma norm_periodicSchrodingerKernel_le_three_div_abs {N : ℕ}
    {z s : ℝ} (hz_gt : 4 * (N : ℝ) * |s| < |z|) (hz_le : |z| ≤ 1 / 2) :
    ‖periodicSchrodingerKernel N z s‖ ≤ 3 / |z| := by
  have hz_pos : 0 < |z| := lt_of_le_of_lt (by positivity) hz_gt
  set φ : ℕ → ℝ := fun j ↦ ((j : ℤ) - ((N : ℤ) + 1) : ℝ) * z +
    ((j : ℤ) - ((N : ℤ) + 1) : ℝ) ^ 2 * s
  have hsum_eq : periodicSchrodingerKernel N z s =
      ∑ j ∈ Finset.Ioc 0 (2 * N + 1), CircleMethod.stdExp (φ j) := by
    rw [periodicSchrodingerKernel_eq_sum_stdExp]
    refine Finset.sum_bij' (fun n _ ↦ (n + ((N : ℤ) + 1)).toNat)
      (fun j _ ↦ (j : ℤ) - ((N : ℤ) + 1))
      (fun n hn ↦ by rw [Finset.mem_Icc] at hn; rw [Finset.mem_Ioc]; omega)
      (fun j hj ↦ by rw [Finset.mem_Ioc] at hj; rw [Finset.mem_Icc]; omega)
      (fun n hn ↦ by rw [Finset.mem_Icc] at hn; omega)
      (fun j hj ↦ by rw [Finset.mem_Ioc] at hj; omega) fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    have hcast : ((n + ((N : ℤ) + 1)).toNat : ℝ) = (n : ℝ) + ((N : ℝ) + 1) := by
      exact_mod_cast (show (((n + ((N : ℤ) + 1)).toNat : ℕ) : ℤ) = n + ((N : ℤ) + 1) by omega)
    dsimp [φ]; congr 1; push_cast; rw [hcast]; ring
  have hdiff (j : ℕ) : φ (j + 1) - φ j = z + (2 * ((j : ℝ) - ((N : ℝ) + 1)) + 1) * s := by
    dsimp [φ]; push_cast; ring
  have hmono : (∀ j₁ ∈ Finset.Ico 1 (2 * N + 1), ∀ j₂ ∈ Finset.Ico 1 (2 * N + 1),
      j₁ ≤ j₂ → φ (j₁ + 1) - φ j₁ ≤ φ (j₂ + 1) - φ j₂) ∨
    (∀ j₁ ∈ Finset.Ico 1 (2 * N + 1), ∀ j₂ ∈ Finset.Ico 1 (2 * N + 1),
      j₁ ≤ j₂ → φ (j₂ + 1) - φ j₂ ≤ φ (j₁ + 1) - φ j₁) := by
    rcases le_or_gt 0 s with hs0 | hs0
    · exact Or.inl fun j₁ _ j₂ _ hle ↦ by
        rw [hdiff j₁, hdiff j₂]; nlinarith [(by exact_mod_cast hle : (j₁ : ℝ) ≤ j₂)]
    · exact Or.inr fun j₁ _ j₂ _ hle ↦ by
        rw [hdiff j₁, hdiff j₂]; nlinarith [(by exact_mod_cast hle : (j₁ : ℝ) ≤ j₂)]
  have hpert (j : ℕ) (hj : j ∈ Finset.Ico 1 (2 * N + 1)) :
      |(2 * ((j : ℝ) - ((N : ℝ) + 1)) + 1) * s| ≤ |z| / 2 := by
    rw [Finset.mem_Ico] at hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj.1
    have hj2 : (j : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (show j ≤ 2 * N by omega)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩ :
      |(2 * ((j : ℝ) - ((N : ℝ) + 1)) + 1)| ≤ 2 * (N : ℝ)) (abs_nonneg s)).trans (by linarith)
  have hkl : ‖∑ j ∈ Finset.Ioc 0 (2 * N + 1), CircleMethod.stdExp (φ j)‖ ≤ 1 + 1 / (|z| / 2) := by
    rcases lt_trichotomy z 0 with hz_lt | rfl | hz_gt0
    · refine CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau (k := -1) (by positivity)
        (by linarith) (fun j hj ↦ ?_) hmono
      rw [hdiff j]; obtain ⟨hp1, hp2⟩ := abs_le.1 (hpert j hj)
      have := abs_of_neg hz_lt; push_cast; exact ⟨by linarith, by linarith⟩
    · simp at hz_pos
    · refine CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau (k := 0) (by positivity)
        (by linarith) (fun j hj ↦ ?_) hmono
      rw [hdiff j]; obtain ⟨hp1, hp2⟩ := abs_le.1 (hpert j hj)
      have := abs_of_pos hz_gt0; push_cast; exact ⟨by linarith, by linarith⟩
  rw [hsum_eq]; refine hkl.trans ?_
  rw [show 1 / (|z| / 2) = 2 / |z| by field_simp [hz_pos.ne']]
  have hone_le : 1 ≤ 1 / |z| := (one_le_div hz_pos).2 (hz_le.trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
  linarith [show 1 / |z| + 2 / |z| = 3 / |z| by ring]

/-- **Short-time oscillatory decay of the quadratic Dirichlet–Schrödinger kernel**:
for all `N ≥ 1`, `0 < |z| ≤ 1 / 2`, and `|s| ≤ 1 / (8 N)`,
`‖periodicSchrodingerKernel N z s‖ ≤ 4 * √(1 + log N) * √N * |z| ^ (-1 / 2)`. -/
theorem norm_periodicSchrodingerKernel_le_sqrt_log_div_sqrt_abs {N : ℕ} (hN : 1 ≤ N)
    {z s : ℝ} (hz0 : z ≠ 0) (hz_le : |z| ≤ 1 / 2) (hs_le : |s| ≤ 1 / (8 * (N : ℝ))) :
    ‖periodicSchrodingerKernel N z s‖ ≤
      4 * Real.sqrt (1 + Real.log N) * Real.sqrt N * |z| ^ (-(1 / 2 : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN1
  have hz_pos : 0 < |z| := abs_pos.2 hz0
  have hc_ge : 3 ≤ 4 * Real.sqrt (1 + Real.log N) := by
    linarith [Real.one_le_sqrt.2 (by linarith [Real.log_natCast_nonneg N] : 1 ≤ 1 + Real.log N)]
  rw [Real.rpow_neg hz_pos.le, ← Real.sqrt_eq_rpow, ← one_div]
  rcases le_or_gt |z| (1 / (N : ℝ)) with hz_small | hz_med
  · have hsqrt_z : Real.sqrt |z| ≤ 1 / Real.sqrt N := by
      simpa [Real.sqrt_div zero_le_one] using Real.sqrt_le_sqrt hz_small
    have hinv_z : Real.sqrt N ≤ 1 / Real.sqrt |z| := by
      rw [le_div_iff₀ (Real.sqrt_pos.2 hz_pos), mul_comm]
      exact (le_div_iff₀ (Real.sqrt_pos.2 hN_pos)).1 hsqrt_z
    calc ‖periodicSchrodingerKernel N z s‖
        ≤ 3 * (Real.sqrt N * Real.sqrt N) := by
          rw [Real.mul_self_sqrt hN_pos.le]; linarith [norm_periodicSchrodingerKernel_le N z s]
      _ ≤ 3 * Real.sqrt N * (1 / Real.sqrt |z|) := by rw [mul_assoc]; gcongr
      _ ≤ (4 * Real.sqrt (1 + Real.log N)) * Real.sqrt N * (1 / Real.sqrt |z|) := by gcongr
  · rcases le_or_gt |z| (4 * (N : ℝ) * |s|) with hz_quad | hz_lin
    · have hs_pos : 0 < |s| := by
        by_contra! hs0; rw [le_antisymm hs0 (abs_nonneg s), mul_zero] at hz_quad; linarith
      have hsq := norm_sq_periodicSchrodingerKernel_le_of_pos_abs hN z hs_pos hs_le
      have hinv_s : 1 / |s| ≤ 4 * (N : ℝ) / |z| := by
        rw [div_le_div_iff₀ hs_pos hz_pos, one_mul]; linarith
      have hsq' : ‖periodicSchrodingerKernel N z s‖ ^ 2 ≤
          (4 * Real.sqrt (1 + Real.log N) * Real.sqrt N * (1 / Real.sqrt |z|)) ^ 2 := by
        have hsq1 : ‖periodicSchrodingerKernel N z s‖ ^ 2 ≤ 3 * (1 + Real.log N) * (1 / |s|) := by
          simpa [div_eq_mul_inv, mul_assoc] using hsq
        calc ‖periodicSchrodingerKernel N z s‖ ^ 2
            ≤ 3 * (1 + Real.log N) * (4 * (N : ℝ) / |z|) :=
              hsq1.trans (mul_le_mul_of_nonneg_left hinv_s (by positivity))
          _ ≤ 16 * (1 + Real.log N) * (N : ℝ) / |z| := by
              rw [show 3 * (1 + Real.log N) * (4 * (N : ℝ) / |z|) =
                12 * (1 + Real.log N) * (N : ℝ) / |z| by ring]; gcongr; norm_num
          _ = (4 * Real.sqrt (1 + Real.log N) * Real.sqrt N * (1 / Real.sqrt |z|)) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, one_div, inv_pow, Real.sq_sqrt (by positivity),
                Real.sq_sqrt hN_pos.le, Real.sq_sqrt hz_pos.le]; ring
      rw [← Real.sqrt_sq (norm_nonneg (periodicSchrodingerKernel N z s))]
      exact (Real.sqrt_le_sqrt hsq').trans_eq (Real.sqrt_sq (by positivity))
    · have h1_le : 1 / Real.sqrt |z| ≤ Real.sqrt N := by
        have hlt := Real.sqrt_lt_sqrt (by positivity) hz_med
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one] at hlt
        rw [div_le_iff₀ (Real.sqrt_pos.2 hz_pos), mul_comm]
        exact ((div_lt_iff₀ (Real.sqrt_pos.2 hN_pos)).1 hlt).le
      calc ‖periodicSchrodingerKernel N z s‖
          ≤ 3 * (1 / Real.sqrt |z|) * (1 / Real.sqrt |z|) :=
            (norm_periodicSchrodingerKernel_le_three_div_abs hz_lin hz_le).trans_eq (by
              rw [div_eq_mul_inv, ← Real.mul_self_sqrt (inv_nonneg.2 hz_pos.le), Real.sqrt_inv]
              ring)
        _ ≤ 3 * Real.sqrt N * (1 / Real.sqrt |z|) := by gcongr
        _ ≤ (4 * Real.sqrt (1 + Real.log N)) * Real.sqrt N * (1 / Real.sqrt |z|) := by gcongr

/-- **Periodic three-branch Riesz-kernel majorant** on `[0, 1] × [0, 1]`: for `N ≥ 1`,
`x, y ∈ [0, 1]` avoiding `y = x`, `y = x + 1`, `y = x - 1`, and `|s| ≤ 1 / (8 N)`,
`‖K_N(x - y, s)‖` is bounded by `4 √(1 + log N) √N` times the three-pole Riesz sum. -/
theorem norm_periodicSchrodingerKernel_sub_le {N : ℕ} (hN : 1 ≤ N) {x y s : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hxy0 : x ≠ y) (hxy1 : x + 1 ≠ y) (hxy_neg1 : x - 1 ≠ y)
    (hs_le : |s| ≤ 1 / (8 * (N : ℝ))) :
    ‖periodicSchrodingerKernel N (x - y) s‖ ≤
      4 * Real.sqrt (1 + Real.log N) * Real.sqrt N *
        (|x - y| ^ (-(1 / 2 : ℝ)) + |x + 1 - y| ^ (-(1 / 2 : ℝ)) +
          |x - 1 - y| ^ (-(1 / 2 : ℝ))) := by
  have hrpow_nn (u : ℝ) : 0 ≤ |u| ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg u) _
  have hC_nn : 0 ≤ 4 * Real.sqrt (1 + Real.log N) * Real.sqrt N := by positivity
  rcases le_or_gt |x - y| (1 / 2) with hmid | hwrap
  · have hb := norm_periodicSchrodingerKernel_le_sqrt_log_div_sqrt_abs hN
      (sub_ne_zero.2 hxy0) hmid hs_le
    nlinarith [hrpow_nn (x + 1 - y), hrpow_nn (x - 1 - y)]
  · rcases lt_or_gt_of_ne hxy0 with hlt | hgt
    · have habs : y - x > 1 / 2 := by rwa [abs_of_neg (sub_neg.2 hlt), neg_sub] at hwrap
      have hshift : periodicSchrodingerKernel N (x - y) s =
          periodicSchrodingerKernel N (x + 1 - y) s := by
        rw [show x + 1 - y = (x - y) + (1 : ℤ) by push_cast; ring,
          periodicSchrodingerKernel_add_int_left]
      have hb := norm_periodicSchrodingerKernel_le_sqrt_log_div_sqrt_abs hN (sub_ne_zero.2 hxy1)
        (abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.1, hy.2, habs]⟩) hs_le
      rw [hshift]; nlinarith [hrpow_nn (x - y), hrpow_nn (x - 1 - y)]
    · have habs : x - y > 1 / 2 := by rwa [abs_of_pos (sub_pos.2 hgt)] at hwrap
      have hshift : periodicSchrodingerKernel N (x - y) s =
          periodicSchrodingerKernel N (x - 1 - y) s := by
        rw [show x - 1 - y = (x - y) + (-1 : ℤ) by push_cast; ring,
          periodicSchrodingerKernel_add_int_left]
      have hb := norm_periodicSchrodingerKernel_le_sqrt_log_div_sqrt_abs hN (sub_ne_zero.2 hxy_neg1)
        (abs_le.2 ⟨by linarith [hx.2, hy.1, habs], by linarith [hx.2, hy.1]⟩) hs_le
      rw [hshift]; nlinarith [hrpow_nn (x - y), hrpow_nn (x + 1 - y)]

/-! ### Part 3: 1D Hardy–Littlewood–Sobolev and $T T^*$ Linearized Stopping-Time Bound -/

private lemma exists_lintegral_rieszPotential_half_shift_le :
    ∃ C : ℝ≥0, ∀ (g : ℝ → ℂ) (_ : Measurable g) (δ : ℝ),
      ∫⁻ x, ‖g x‖ₑ * TauCeti.rieszPotential volume (1 / 2) g (x + δ) ≤
        (C : ℝ≥0∞) * eLpNorm g (4 / 3 : ℝ≥0) volume ^ (2 : ℝ) := by
  have hpq_hls :
      ((4 : ℝ≥0) : ℝ)⁻¹ = ((4 / 3 : ℝ≥0) : ℝ)⁻¹ - (1 / 2 : ℝ) / Module.finrank ℝ ℝ := by
    rw [Module.finrank_self, Nat.cast_one, div_one]; push_cast; norm_num
  obtain ⟨C, hC⟩ := TauCeti.exists_eLpNorm_rieszPotential_le (E := ℝ) (F := ℂ)
    (volume : Measure ℝ) (α := 1 / 2) (by norm_num) (p := (4 / 3 : ℝ≥0)) (q := (4 : ℝ≥0))
    (by norm_num) hpq_hls
  refine ⟨C, fun g hg δ ↦ ?_⟩
  set I := TauCeti.rieszPotential volume (1 / 2) g
  have hI_meas : AEMeasurable I volume := TauCeti.aemeasurable_rieszPotential hg.eNorm.aemeasurable
  have hI_shift_meas : AEMeasurable (fun x ↦ I (x + δ)) volume :=
    hI_meas.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume δ).quasiMeasurePreserving
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume
    (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩ : Real.HolderConjugate (4 / 3) 4)
    hg.eNorm.aemeasurable hI_shift_meas
  have hnorm_g : (∫⁻ x, ‖g x‖ₑ ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3 : ℝ)) =
      eLpNorm g (4 / 3 : ℝ≥0) volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.coe_ne_top
      hg.aestronglyMeasurable]; simp
  have hnorm_I : (∫⁻ x, I (x + δ) ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) = eLpNorm I (4 : ℝ≥0) volume := by
    rw [lintegral_add_right_eq_self (fun x ↦ I x ^ (4 : ℝ)) δ,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.coe_ne_top
        hI_meas.aestronglyMeasurable]; simp
  calc ∫⁻ x, ‖g x‖ₑ * I (x + δ)
      ≤ eLpNorm g (4 / 3 : ℝ≥0) volume * eLpNorm I (4 : ℝ≥0) volume := by
        rw [← hnorm_g, ← hnorm_I]; simpa only [Pi.mul_apply] using hholder
    _ ≤ eLpNorm g (4 / 3 : ℝ≥0) volume * ((C : ℝ≥0∞) * eLpNorm g (4 / 3 : ℝ≥0) volume) := by
        gcongr; exact hC g
    _ = (C : ℝ≥0∞) * eLpNorm g (4 / 3 : ℝ≥0) volume ^ (2 : ℝ) := by
        rw [ENNReal.rpow_two, sq]; ring

private lemma sum_norm_sq_integral_eq_prod_kernel (N : ℕ) {t : ℝ → ℝ} (ht_meas : Measurable t)
    {g : ℝ → ℂ} (hg_int : Integrable g volume) :
    ((∑ n ∈ Finset.Icc (-(N : ℤ)) N,
      ‖∫ x : ℝ, Complex.exp (-(2 * Real.pi * Complex.I *
        ((n : ℂ) * (x : ℂ) + (n : ℂ) ^ 2 * (t x : ℂ)))) * g x‖ ^ 2 : ℝ) : ℂ) =
      ∫ p : ℝ × ℝ, periodicSchrodingerKernel N (p.2 - p.1) (t p.2 - t p.1) *
        g p.1 * (starRingEnd ℂ) (g p.2) ∂(volume.prod volume) := by
  set S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  have hterm_int (n : ℤ) : Integrable (fun x : ℝ ↦
      Complex.exp (-(2 * Real.pi * Complex.I *
        ((n : ℂ) * (x : ℂ) + (n : ℂ) ^ 2 * (t x : ℂ)))) * g x) volume :=
    hg_int.bdd_mul (c := 1) ((by fun_prop : Measurable _).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [show -(2 * (Real.pi : ℂ) * Complex.I *
            ((n : ℂ) * (x : ℂ) + (n : ℂ) ^ 2 * (t x : ℂ))) =
          ((-2 * Real.pi * ((n : ℝ) * x + (n : ℝ) ^ 2 * t x) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I])
  have hsingle (n : ℤ) : ((‖∫ x : ℝ, Complex.exp (-(2 * Real.pi * Complex.I *
      ((n : ℂ) * (x : ℂ) + (n : ℂ) ^ 2 * (t x : ℂ)))) * g x‖ ^ 2 : ℝ) : ℂ) =
      ∫ p : ℝ × ℝ, (Complex.exp (-(2 * Real.pi * Complex.I *
          ((n : ℂ) * (p.1 : ℂ) + (n : ℂ) ^ 2 * (t p.1 : ℂ)))) * g p.1) *
        (starRingEnd ℂ) (Complex.exp (-(2 * Real.pi * Complex.I *
          ((n : ℂ) * (p.2 : ℂ) + (n : ℂ) ^ 2 * (t p.2 : ℂ)))) * g p.2)
        ∂(volume.prod volume) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← integral_conj, ← integral_prod_mul]
  have hprod_int (n : ℤ) : Integrable (fun p : ℝ × ℝ ↦
      (Complex.exp (-(2 * Real.pi * Complex.I *
          ((n : ℂ) * (p.1 : ℂ) + (n : ℂ) ^ 2 * (t p.1 : ℂ)))) * g p.1) *
        (starRingEnd ℂ) (Complex.exp (-(2 * Real.pi * Complex.I *
          ((n : ℂ) * (p.2 : ℂ) + (n : ℂ) ^ 2 * (t p.2 : ℂ)))) * g p.2))
      (volume.prod volume) :=
    (hterm_int n).mul_prod (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hterm_int n))
  rw [Complex.ofReal_sum]; simp_rw [hsingle]
  rw [← integral_finsetSum S fun n _ ↦ hprod_int n]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only; rw [periodicSchrodingerKernel_def, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_mul, ← Complex.exp_conj,
    show (starRingEnd ℂ) (-(2 * (Real.pi : ℂ) * Complex.I *
        ((n : ℂ) * (p.2 : ℂ) + (n : ℂ) ^ 2 * (t p.2 : ℂ)))) =
      2 * (Real.pi : ℂ) * Complex.I *
        ((n : ℂ) * (p.2 : ℂ) + (n : ℂ) ^ 2 * (t p.2 : ℂ)) by
      simp only [map_neg, map_mul, map_add, map_pow, Complex.conj_ofReal, Complex.conj_I,
        map_intCast, map_ofNat]; ring,
    mul_mul_mul_comm, ← Complex.exp_add, ← mul_assoc]
  congr 3; push_cast; ring

private lemma sum_norm_sq_integral_le_riesz {N : ℕ} (hN : 1 ≤ N) {t : ℝ → ℝ}
    (ht_meas : Measurable t) (ht_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, |t x| ≤ 1 / (16 * (N : ℝ)))
    {g : ℝ → ℂ} (hg_meas : Measurable g) (hg_supp : ∀ x, x ∉ Set.Icc (0 : ℝ) 1 → g x = 0)
    {M : ℝ} (hg_bd : ∀ x, ‖g x‖ ≤ M) {C_hls : ℝ≥0}
    (hC_hls : ∀ (f : ℝ → ℂ) (_ : Measurable f) (δ : ℝ),
      ∫⁻ x, ‖f x‖ₑ * TauCeti.rieszPotential volume (1 / 2) f (x + δ) ≤
        (C_hls : ℝ≥0∞) * eLpNorm f (4 / 3 : ℝ≥0) volume ^ (2 : ℝ)) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
      ‖∫ x : ℝ, Complex.exp (-(2 * Real.pi * Complex.I *
        ((n : ℂ) * (x : ℂ) + (n : ℂ) ^ 2 * (t x : ℂ)))) * g x‖ ^ 2 ≤
      12 * (C_hls : ℝ) * Real.sqrt (1 + Real.log N) * Real.sqrt N *
        (∫ x : ℝ, ‖g x‖ ^ (4 / 3 : ℝ)) ^ ((3 : ℝ) / 2) := by
  set S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  have hg_ind : g = (Set.Icc (0 : ℝ) 1).indicator g :=
    funext fun x ↦ by by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx, hg_supp]
  have hg_int : Integrable g volume := by
    rw [hg_ind, integrable_indicator_iff measurableSet_Icc]
    exact Measure.integrableOn_of_bounded measure_Icc_lt_top.ne hg_meas.aestronglyMeasurable
      (ae_of_all _ hg_bd)
  have hexpand := sum_norm_sq_integral_eq_prod_kernel N ht_meas hg_int
  set K₀ : ℝ := 4 * Real.sqrt (1 + Real.log N) * Real.sqrt N
  have hK₀_nn : 0 ≤ K₀ := by positivity
  have hker_meas : Measurable (fun p : ℝ × ℝ ↦
      ‖periodicSchrodingerKernel N (p.2 - p.1) (t p.2 - t p.1) *
        g p.1 * (starRingEnd ℂ) (g p.2)‖ₑ) := by
    have hK_meas : Measurable (fun p : ℝ × ℝ ↦
        periodicSchrodingerKernel N (p.2 - p.1) (t p.2 - t p.1)) := by
      rw [show (fun p : ℝ × ℝ ↦ periodicSchrodingerKernel N (p.2 - p.1) (t p.2 - t p.1)) =
        fun p ↦ periodicSchrodingerSum (fun _ ↦ 1) S (p.2 - p.1) (t p.2 - t p.1) from
        funext fun _ ↦ periodicSchrodingerKernel_eq_periodicSchrodingerSum N _ _]
      exact (continuous_periodicSchrodingerSum (fun _ ↦ 1) S).measurable.comp
        ((measurable_snd.sub measurable_fst).prodMk
          ((ht_meas.comp measurable_snd).sub (ht_meas.comp measurable_fst)))
    exact ((hK_meas.mul (hg_meas.comp measurable_fst)).mul
      (Complex.conjCLE.continuous.measurable.comp (hg_meas.comp measurable_snd))).eNorm
  set Ihalf := TauCeti.rieszPotential volume (1 / 2) g
  have hrow (x : ℝ) :
      ∫⁻ y, ‖periodicSchrodingerKernel N (x - y) (t x - t y) *
          g y * (starRingEnd ℂ) (g x)‖ₑ ≤
        ENNReal.ofReal K₀ * ‖g x‖ₑ * (Ihalf x + Ihalf (x + 1) + Ihalf (x - 1)) := by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · have hae : ∀ᵐ y : ℝ, y ≠ x ∧ y ≠ x + 1 ∧ y ≠ x - 1 := by
        filter_upwards [compl_mem_ae_iff.2 (measure_singleton x),
          compl_mem_ae_iff.2 (measure_singleton (x + 1)),
          compl_mem_ae_iff.2 (measure_singleton (x - 1))] with y hy1 hy2 hy3 using ⟨hy1, hy2, hy3⟩
      have hmono : ∫⁻ y, ‖periodicSchrodingerKernel N (x - y) (t x - t y) *
            g y * (starRingEnd ℂ) (g x)‖ₑ ≤
          ∫⁻ y, ENNReal.ofReal K₀ * ‖g x‖ₑ *
            ((‖x - y‖ₑ ^ ((1 / 2 : ℝ) - Module.finrank ℝ ℝ) * ‖g y‖ₑ +
              ‖(x + 1) - y‖ₑ ^ ((1 / 2 : ℝ) - Module.finrank ℝ ℝ) * ‖g y‖ₑ) +
              ‖(x - 1) - y‖ₑ ^ ((1 / 2 : ℝ) - Module.finrank ℝ ℝ) * ‖g y‖ₑ) := by
        refine lintegral_mono_ae (hae.mono fun y ⟨hy0, hy1, hy_1⟩ ↦ ?_)
        by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
        · have hs_le : |t x - t y| ≤ 1 / (8 * (N : ℝ)) :=
            (abs_sub _ _).trans ((add_le_add (ht_le x hx) (ht_le y hy)).trans_eq (by ring))
          have hsub := norm_periodicSchrodingerKernel_sub_le hN hx hy
            hy0.symm hy1.symm hy_1.symm hs_le
          have hexp_eq : (1 / 2 : ℝ) - Module.finrank ℝ ℝ = -(1 / 2 : ℝ) := by
            rw [Module.finrank_self, Nat.cast_one]; norm_num
          have hterm_eq (z : ℝ) (hz : z ≠ y) :
              ENNReal.ofReal (|z - y| ^ (-(1 / 2 : ℝ))) =
                ‖z - y‖ₑ ^ ((1 / 2 : ℝ) - Module.finrank ℝ ℝ) := by
            rw [hexp_eq, ← ENNReal.ofReal_rpow_of_pos (abs_pos.2 (sub_ne_zero.2 hz)),
              ← Real.norm_eq_abs, ofReal_norm]
          rw [eNorm_mul, eNorm_mul, RCLike.eNorm_conj]
          have hk_le : ‖periodicSchrodingerKernel N (x - y) (t x - t y)‖ₑ ≤
              ENNReal.ofReal K₀ *
                ((‖x - y‖ₑ ^ ((1 / 2 : ℝ) - Module.finrank ℝ ℝ) +
                  ‖(x + 1) - y‖ₑ ^ ((1 / 2 : ℝ) - Module.finrank ℝ ℝ)) +
                  ‖(x - 1) - y‖ₑ ^ ((1 / 2 : ℝ) - Module.finrank ℝ ℝ)) := by
            rw [← ofReal_norm]
            refine (ENNReal.ofReal_le_ofReal hsub).trans_eq ?_
            rw [ENNReal.ofReal_mul hK₀_nn, ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_add (by positivity) (by positivity),
              hterm_eq x hy0.symm, hterm_eq (x + 1) hy1.symm, hterm_eq (x - 1) hy_1.symm]
          calc ‖periodicSchrodingerKernel N (x - y) (t x - t y)‖ₑ * ‖g y‖ₑ * ‖g x‖ₑ
              ≤ (ENNReal.ofReal K₀ *
                  ((‖x - y‖ₑ ^ ((1 / 2 : ℝ) - Module.finrank ℝ ℝ) +
                    ‖(x + 1) - y‖ₑ ^ ((1 / 2 : ℝ) - Module.finrank ℝ ℝ)) +
                    ‖(x - 1) - y‖ₑ ^ ((1 / 2 : ℝ) - Module.finrank ℝ ℝ))) *
                ‖g y‖ₑ * ‖g x‖ₑ := by gcongr
            _ = _ := by ring
        · simp [hg_supp y hy]
      refine hmono.trans_eq ?_
      have hm1 : Measurable fun y : ℝ ↦
          ‖x - y‖ₑ ^ ((1 / 2 : ℝ) - Module.finrank ℝ ℝ) * ‖g y‖ₑ := by fun_prop
      have hm2 : Measurable fun y : ℝ ↦
          ‖(x + 1) - y‖ₑ ^ ((1 / 2 : ℝ) - Module.finrank ℝ ℝ) * ‖g y‖ₑ := by fun_prop
      have hm3 : Measurable fun y : ℝ ↦
          ‖(x - 1) - y‖ₑ ^ ((1 / 2 : ℝ) - Module.finrank ℝ ℝ) * ‖g y‖ₑ := by fun_prop
      have hl1 := lintegral_const_mul (μ := volume) (ENNReal.ofReal K₀ * ‖g x‖ₑ)
        ((hm1.add hm2).add hm3)
      have hl2 := lintegral_add_left (μ := volume) (hm1.add hm2)
        (fun y ↦ ‖(x - 1) - y‖ₑ ^ ((1 / 2 : ℝ) - Module.finrank ℝ ℝ) * ‖g y‖ₑ)
      have hl3 := lintegral_add_left (μ := volume) hm1
        (fun y ↦ ‖(x + 1) - y‖ₑ ^ ((1 / 2 : ℝ) - Module.finrank ℝ ℝ) * ‖g y‖ₑ)
      dsimp only [Pi.add_apply] at hl1 hl2 hl3
      rw [hl1, hl2, hl3]; dsimp only [Ihalf]
      rw [TauCeti.rieszPotential_def, TauCeti.rieszPotential_def, TauCeti.rieszPotential_def]
    · simp [hg_supp x hx]
  have hI_meas : AEMeasurable Ihalf volume :=
    TauCeti.aemeasurable_rieszPotential hg_meas.eNorm.aemeasurable
  have hI1_meas : AEMeasurable (fun x ↦ Ihalf (x + 1)) volume :=
    hI_meas.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume 1).quasiMeasurePreserving
  have hI_1_meas : AEMeasurable (fun x ↦ Ihalf (x - 1)) volume :=
    (hI_meas.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume (-1)).quasiMeasurePreserving).congr
      (ae_of_all _ fun x ↦ by dsimp [Function.comp]; rw [sub_eq_add_neg])
  have hlint_le :
      ∫⁻ p : ℝ × ℝ, ‖periodicSchrodingerKernel N (p.2 - p.1) (t p.2 - t p.1) *
          g p.1 * (starRingEnd ℂ) (g p.2)‖ₑ ∂(volume.prod volume) ≤
        ENNReal.ofReal K₀ *
          (3 * (C_hls : ℝ≥0∞) * eLpNorm g (4 / 3 : ℝ≥0) volume ^ (2 : ℝ)) := by
    rw [lintegral_prod_symm _ hker_meas.aemeasurable]
    have ha0 : AEMeasurable (fun x ↦ ‖g x‖ₑ * Ihalf x) volume :=
      hg_meas.eNorm.aemeasurable.mul hI_meas
    have ha1 : AEMeasurable (fun x ↦ ‖g x‖ₑ * Ihalf (x + 1)) volume :=
      hg_meas.eNorm.aemeasurable.mul hI1_meas
    have ha2 : AEMeasurable (fun x ↦ ‖g x‖ₑ * Ihalf (x - 1)) volume :=
      hg_meas.eNorm.aemeasurable.mul hI_1_meas
    have hb0 : ∫⁻ x, ‖g x‖ₑ * Ihalf x ≤
        (C_hls : ℝ≥0∞) * eLpNorm g (4 / 3 : ℝ≥0) volume ^ (2 : ℝ) := by
      simpa [Ihalf] using hC_hls g hg_meas 0
    have hb1 : ∫⁻ x, ‖g x‖ₑ * Ihalf (x + 1) ≤
        (C_hls : ℝ≥0∞) * eLpNorm g (4 / 3 : ℝ≥0) volume ^ (2 : ℝ) := hC_hls g hg_meas 1
    have hb2 : ∫⁻ x, ‖g x‖ₑ * Ihalf (x - 1) ≤
        (C_hls : ℝ≥0∞) * eLpNorm g (4 / 3 : ℝ≥0) volume ^ (2 : ℝ) := by
      simpa [Ihalf, sub_eq_add_neg] using hC_hls g hg_meas (-1)
    have h1 := lintegral_const_mul'' (ENNReal.ofReal K₀) ((ha0.add ha1).add ha2)
    have h2 := lintegral_add_left' (ha0.add ha1) (fun x ↦ ‖g x‖ₑ * Ihalf (x - 1))
    have h3 := lintegral_add_left' ha0 (fun x ↦ ‖g x‖ₑ * Ihalf (x + 1))
    dsimp only [Pi.add_apply] at h1 h2 h3
    calc ∫⁻ x, ∫⁻ y, ‖periodicSchrodingerKernel N (x - y) (t x - t y) *
            g y * (starRingEnd ℂ) (g x)‖ₑ
        ≤ ∫⁻ x, ENNReal.ofReal K₀ *
            ((‖g x‖ₑ * Ihalf x + ‖g x‖ₑ * Ihalf (x + 1)) + ‖g x‖ₑ * Ihalf (x - 1)) :=
          lintegral_mono fun x ↦ (hrow x).trans_eq (by ring)
      _ = ENNReal.ofReal K₀ *
            (((∫⁻ x, ‖g x‖ₑ * Ihalf x) + ∫⁻ x, ‖g x‖ₑ * Ihalf (x + 1)) +
              ∫⁻ x, ‖g x‖ₑ * Ihalf (x - 1)) := by rw [h1, h2, h3]
      _ ≤ ENNReal.ofReal K₀ *
            (3 * (C_hls : ℝ≥0∞) * eLpNorm g (4 / 3 : ℝ≥0) volume ^ (2 : ℝ)) :=
          (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hb0 hb1) hb2) zero_le).trans_eq
            (by ring)
  have hg_memLp : MemLp g (4 / 3 : ℝ≥0) volume := by
    rw [hg_ind, memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
    have : Fact (volume (Set.Icc (0 : ℝ) 1) < ∞) := ⟨measure_Icc_lt_top⟩
    exact MemLp.of_bound hg_meas.aestronglyMeasurable.restrict M (ae_of_all _ hg_bd)
  have hel_eq : eLpNorm g (4 / 3 : ℝ≥0) volume ^ (2 : ℝ) =
      ENNReal.ofReal ((∫ x : ℝ, ‖g x‖ ^ (4 / 3 : ℝ)) ^ ((3 : ℝ) / 2)) := by
    have h1 := hg_memLp.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.coe_ne_top
    have hint_nn : 0 ≤ ∫ x : ℝ, ‖g x‖ ^ (4 / 3 : ℝ) :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    rw [h1, show ((4 / 3 : ℝ≥0) : ℝ≥0∞).toReal = (4 / 3 : ℝ) by simp,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hint_nn _) zero_le_two,
      ← Real.rpow_mul hint_nn, show (4 / 3 : ℝ)⁻¹ * 2 = (3 : ℝ) / 2 by norm_num]
  have hsum_nn : 0 ≤ ∑ n ∈ S,
      ‖∫ x : ℝ, Complex.exp (-(2 * Real.pi * Complex.I *
        ((n : ℂ) * (x : ℂ) + (n : ℂ) ^ 2 * (t x : ℂ)))) * g x‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hint_nn : 0 ≤ (∫ x : ℝ, ‖g x‖ ^ (4 / 3 : ℝ)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
  calc ENNReal.ofReal (∑ n ∈ S,
          ‖∫ x : ℝ, Complex.exp (-(2 * Real.pi * Complex.I *
            ((n : ℂ) * (x : ℂ) + (n : ℂ) ^ 2 * (t x : ℂ)))) * g x‖ ^ 2)
      = ‖∫ p : ℝ × ℝ, periodicSchrodingerKernel N (p.2 - p.1) (t p.2 - t p.1) *
          g p.1 * (starRingEnd ℂ) (g p.2) ∂(volume.prod volume)‖ₑ := by
        rw [← hexpand, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hsum_nn]
    _ ≤ ENNReal.ofReal K₀ *
          (3 * (C_hls : ℝ≥0∞) * eLpNorm g (4 / 3 : ℝ≥0) volume ^ (2 : ℝ)) :=
        (eNorm_integral_le_lintegral_eNorm _).trans hlint_le
    _ = ENNReal.ofReal (12 * (C_hls : ℝ) * Real.sqrt (1 + Real.log N) * Real.sqrt N *
          (∫ x : ℝ, ‖g x‖ ^ (4 / 3 : ℝ)) ^ ((3 : ℝ) / 2)) := by
        rw [hel_eq, show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul zero_le_three, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hK₀_nn]
        congr 1; dsimp [K₀]; ring

/-- **Linearized $L^4([0, 1])$ bound along measurable short stopping times**: there exists an
absolute constant `C > 0` such that for every `N ≥ 1`, every `a : ℤ → ℂ`, and every measurable
`t : ℝ → ℝ` satisfying `|t x| ≤ 1 / (16 N)` on `[0, 1]`,
`(∫ x in 0..1, ‖periodicSchrodingerSum a (Icc (-N) N) x (t x)‖ ^ 4) ^ (1 / 4) ≤
  C * (1 + log N) ^ (1 / 4) * N ^ (1 / 4) * (∑_{|n| ≤ N} ‖a n‖ ^ 2) ^ (1 / 2)`. -/
theorem integral_norm_periodicSchrodingerSum_pow_four_le_of_measurable :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (a : ℤ → ℂ) (t : ℝ → ℝ),
      1 ≤ N → Measurable t → (∀ x ∈ Set.Icc (0 : ℝ) 1, |t x| ≤ 1 / (16 * (N : ℝ))) →
      (∫ x in (0 : ℝ)..1,
        ‖periodicSchrodingerSum a (Finset.Icc (-(N : ℤ)) N) x (t x)‖ ^ 4) ^ ((1 : ℝ) / 4) ≤
        C * (1 + Real.log N) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) *
          (∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖a n‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  classical
  obtain ⟨C_hls, hC_hls⟩ := exists_lintegral_rieszPotential_half_shift_le
  set C₁ : ℝ := Real.sqrt (12 * ((C_hls : ℝ) + 1))
  have hC₁_pos : 0 < C₁ := Real.sqrt_pos.2 (by positivity)
  refine ⟨C₁, hC₁_pos, fun N a t hN ht_meas ht_le ↦ ?_⟩
  set S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  set u : ℝ → ℂ := fun x ↦ periodicSchrodingerSum a S x (t x)
  have hu_meas : Measurable u := by simp only [u, periodicSchrodingerSum_def]; fun_prop
  set A₁ : ℝ := ∑ n ∈ S, ‖a n‖
  have hu_bd (x : ℝ) : ‖u x‖ ≤ A₁ := norm_periodicSchrodingerSum_le a S x (t x)
  set g : ℝ → ℂ := (Set.Icc (0 : ℝ) 1).indicator fun x ↦ ((‖u x‖ ^ 2 : ℝ) : ℂ) * u x
  have hg_meas : Measurable g := Measurable.indicator (by fun_prop) measurableSet_Icc
  have hg_supp (x : ℝ) (hx : x ∉ Set.Icc (0 : ℝ) 1) : g x = 0 := Set.indicator_of_notMem hx _
  have hA₁_nn : 0 ≤ A₁ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hg_norm_le (x : ℝ) : ‖g x‖ ≤ A₁ ^ 3 := by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp only [g, Set.indicator_of_mem hx, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _), ← pow_succ]
      exact pow_le_pow_left₀ (norm_nonneg _) (hu_bd x) 3
    · rw [hg_supp x hx, norm_zero]; positivity
  set I₄ : ℝ := ∫ x in (0 : ℝ)..1, ‖u x‖ ^ 4
  have hI₄_nn : 0 ≤ I₄ :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ pow_nonneg (norm_nonneg _) 4
  have hI₄_eq_Icc : I₄ = ∫ x in Set.Icc (0 : ℝ) 1, ‖u x‖ ^ 4 := by
    dsimp [I₄]; rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  have hg43_eq : ∫ x : ℝ, ‖g x‖ ^ (4 / 3 : ℝ) = I₄ := by
    rw [hI₄_eq_Icc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp only [g, Set.indicator_of_mem hx, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _), ← pow_succ]
      rw [← Real.rpow_natCast (‖u x‖) 3, ← Real.rpow_mul (norm_nonneg _),
        show ((3 : ℕ) : ℝ) * (4 / 3 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    · simp [g, hx]
  set c : ℤ → ℂ := fun n ↦ ∫ x : ℝ,
    Complex.exp (-(2 * Real.pi * Complex.I *
      ((n : ℂ) * (x : ℂ) + (n : ℂ) ^ 2 * (t x : ℂ)))) * g x
  have hg_int : Integrable g volume := by
    rw [show g = (Set.Icc (0 : ℝ) 1).indicator g from
      funext fun x ↦ by by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx, hg_supp],
      integrable_indicator_iff measurableSet_Icc]
    exact Measure.integrableOn_of_bounded measure_Icc_lt_top.ne hg_meas.aestronglyMeasurable
      (ae_of_all _ hg_norm_le)
  have hterm_int (n : ℤ) : Integrable (fun x : ℝ ↦
      a n * Complex.exp (2 * Real.pi * Complex.I *
        ((n : ℂ) * (x : ℂ) + (n : ℂ) ^ 2 * (t x : ℂ))) * (starRingEnd ℂ) (g x)) volume :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp hg_int).bdd_mul (c := ‖a n‖)
      ((by fun_prop : Measurable _).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [norm_mul, show 2 * (Real.pi : ℂ) * Complex.I *
            ((n : ℂ) * (x : ℂ) + (n : ℂ) ^ 2 * (t x : ℂ)) =
          ((2 * Real.pi * ((n : ℝ) * x + (n : ℝ) ^ 2 * t x) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one])
  have hpair : ((I₄ : ℝ) : ℂ) = ∑ n ∈ S, a n * (starRingEnd ℂ) (c n) := by
    rw [hI₄_eq_Icc, ← integral_complex_ofReal, ← integral_indicator measurableSet_Icc]
    have hpt (x : ℝ) : (Set.Icc (0 : ℝ) 1).indicator (fun x ↦ ((‖u x‖ ^ 4 : ℝ) : ℂ)) x =
        ∑ n ∈ S, a n * Complex.exp (2 * Real.pi * Complex.I *
          ((n : ℂ) * (x : ℂ) + (n : ℂ) ^ 2 * (t x : ℂ))) * (starRingEnd ℂ) (g x) := by
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · simp only [Set.indicator_of_mem hx, g]
        rw [← Finset.sum_mul, ← periodicSchrodingerSum_def]
        change ((‖u x‖ ^ 4 : ℝ) : ℂ) = u x * (starRingEnd ℂ) (((‖u x‖ ^ 2 : ℝ) : ℂ) * u x)
        rw [map_mul, Complex.conj_ofReal, ← mul_assoc, mul_comm (u x) _, mul_assoc,
          Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← pow_add]
      · simp [hx, hg_supp x hx]
    simp_rw [hpt]; rw [integral_finsetSum S fun n _ ↦ hterm_int n]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp [c]; rw [← integral_conj]; simp_rw [mul_assoc, integral_const_mul]
    congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [map_mul, ← Complex.exp_conj]; congr 2
    simp only [map_neg, map_mul, map_add, map_pow, Complex.conj_ofReal, Complex.conj_I,
      map_intCast, map_ofNat]; ring
  have hcs_sum : I₄ ≤ (∑ n ∈ S, ‖a n‖ ^ 2) ^ ((1 : ℝ) / 2) *
      (∑ n ∈ S, ‖c n‖ ^ 2) ^ ((1 : ℝ) / 2) := by
    have h3 := Real.sqrt_le_sqrt
      (Finset.sum_mul_sq_le_sq_mul_sq S (fun n ↦ ‖a n‖) (fun n ↦ ‖c n‖))
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow] at h3
    rw [show I₄ = ‖((I₄ : ℝ) : ℂ)‖ by rw [Complex.norm_real, Real.norm_of_nonneg hI₄_nn], hpair]
    exact ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ by
      rw [norm_mul, RCLike.norm_conj])).trans h3
  have httstar := sum_norm_sq_integral_le_riesz hN ht_meas ht_le hg_meas hg_supp hg_norm_le hC_hls
  rw [hg43_eq] at httstar
  have hc_bound : (∑ n ∈ S, ‖c n‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
      C₁ * (1 + Real.log N) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) * I₄ ^ ((3 : ℝ) / 4) := by
    have hle : ∑ n ∈ S, ‖c n‖ ^ 2 ≤
        C₁ ^ 2 * Real.sqrt (1 + Real.log N) * Real.sqrt N * I₄ ^ ((3 : ℝ) / 2) :=
      httstar.trans (by
        have hC₁_sq : 12 * (C_hls : ℝ) ≤ C₁ ^ 2 := by
          dsimp [C₁]; rw [Real.sq_sqrt (by positivity)]; linarith
        gcongr)
    refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hle
      (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)).trans_eq ?_
    have hlog_nn : 0 ≤ 1 + Real.log N := by linarith [Real.log_natCast_nonneg N]
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hI₄_nn _),
      Real.mul_rpow (by positivity) (Real.sqrt_nonneg _),
      Real.mul_rpow (sq_nonneg _) (Real.sqrt_nonneg _),
      ← Real.rpow_natCast C₁ 2, ← Real.rpow_mul hC₁_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hlog_nn, ← Real.rpow_mul (Nat.cast_nonneg N), ← Real.rpow_mul hI₄_nn]
    norm_num
  rcases hI₄_nn.eq_or_lt with hI₄0 | hI₄_pos
  · rw [← hI₄0, Real.zero_rpow (by norm_num)]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC₁_pos.le
      (Real.rpow_nonneg (by linarith [Real.log_natCast_nonneg N]) _))
      (Real.rpow_nonneg (Nat.cast_nonneg N) _))
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
  · have hcomb : I₄ ≤ (C₁ * (1 + Real.log N) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) *
        (∑ n ∈ S, ‖a n‖ ^ 2) ^ ((1 : ℝ) / 2)) * I₄ ^ ((3 : ℝ) / 4) :=
      (hcs_sum.trans (mul_le_mul_of_nonneg_left hc_bound
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _))).trans_eq (by ring)
    have hI₄_split : I₄ ^ ((1 : ℝ) / 4) * I₄ ^ ((3 : ℝ) / 4) = I₄ := by
      rw [← Real.rpow_add hI₄_pos, show (1 : ℝ) / 4 + (3 : ℝ) / 4 = 1 by norm_num, Real.rpow_one]
    exact le_of_mul_le_mul_right (hI₄_split.trans_le hcomb) (Real.rpow_pos_of_pos hI₄_pos _)

/-! ### Part 4: Finite-Grid Measurable Argmax and Short-Time Moyua–Vega Estimate -/

private lemma integral_pow_four_le_of_forall_max_sub_le {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ x, 0 ≤ f x) {K B : ℝ} (hK_pos : 0 < K) (hf_bd : ∀ x, f x ≤ K)
    (happrox : ∀ δ > 0, ∫ x in (0 : ℝ)..1, (max 0 (f x - δ)) ^ 4 ≤ B) :
    ∫ x in (0 : ℝ)..1, (f x) ^ 4 ≤ B := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := ε / (4 * K ^ 3)
  have hδ_pos : 0 < δ := by positivity
  have hpt (x : ℝ) : (f x) ^ 4 ≤ (max 0 (f x - δ)) ^ 4 + ε := by
    set u : ℝ := f x; set v : ℝ := max 0 (u - δ)
    have hu_nn : 0 ≤ u := hf_nn x; have hv_nn : 0 ≤ v := le_max_left _ _
    have hv_le_u : v ≤ u := max_le hu_nn (by linarith)
    have huv_diff : u - v ≤ δ := by linarith [le_max_right 0 (u - δ)]
    have hu_K : u ≤ K := hf_bd x; have hv_K : v ≤ K := hv_le_u.trans hu_K
    have hfac : u ^ 4 - v ^ 4 = (u - v) * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3) := by ring
    have hsum_K : u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3 ≤ 4 * K ^ 3 := by
      have h1 := pow_le_pow_left₀ hu_nn hu_K 3
      have h2 := mul_le_mul (pow_le_pow_left₀ hu_nn hu_K 2) hv_K hv_nn (sq_nonneg K)
      have h3 := mul_le_mul hu_K (pow_le_pow_left₀ hv_nn hv_K 2) (sq_nonneg v) hK_pos.le
      have h4 := pow_le_pow_left₀ hv_nn hv_K 3
      linarith [show K ^ 2 * K = K ^ 3 by ring, show K * K ^ 2 = K ^ 3 by ring]
    have hprod := mul_le_mul huv_diff hsum_K (by positivity) hδ_pos.le
    have hδ_eq : δ * (4 * K ^ 3) = ε := by dsimp [δ]; field_simp [hK_pos.ne']
    linarith
  have hc1 : Continuous (fun x ↦ (f x) ^ 4) := hf_cont.pow 4
  have hc2 : Continuous (fun x ↦ (max 0 (f x - δ)) ^ 4) := by fun_prop
  have hc2_add : Continuous (fun x ↦ (max 0 (f x - δ)) ^ 4 + ε) := hc2.add continuous_const
  have hint := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hc1.intervalIntegrable 0 1) (hc2_add.intervalIntegrable 0 1) fun x _ ↦ hpt x
  rw [intervalIntegral.integral_add (hc2.intervalIntegrable 0 1) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, one_smul] at hint
  linarith [happrox δ hδ_pos]

/-- **Short-time Moyua–Vega $L^4$ maximal estimate** (`0 < η ≤ 1 / (8 N)`): there exists an
absolute constant `C > 0` such that for all `N ≥ 1`, `t₀ : ℝ`, `0 < η ≤ 1 / (8 N)`, and
`a : ℤ → ℂ`,
`‖sup_{t ∈ (t₀, t₀ + η)} |∑_{|n| ≤ N} a_n e^{2πi (n x + n² t)}|‖_{L^4([0, 1])} ≤
  C (1 + log N)^{1/4} N^{1/4} (∑_{|n| ≤ N} |a_n|²)^{1/2}`. -/
theorem moyuaVega_shortTime_L4_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (t₀ η : ℝ) (a : ℤ → ℂ),
      1 ≤ N → 0 < η → η ≤ 1 / (8 * (N : ℝ)) →
      (∫ x in (0 : ℝ)..1,
        (periodicSchrodingerMaxOn a (Finset.Icc (-(N : ℤ)) N)
          (Set.Ioo t₀ (t₀ + η)) x) ^ 4) ^ ((1 : ℝ) / 4) ≤
        C * (1 + Real.log N) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) *
          (∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖a n‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  classical
  obtain ⟨C, hC_pos, hstop⟩ := integral_norm_periodicSchrodingerSum_pow_four_le_of_measurable
  refine ⟨C, hC_pos, fun N t₀ η a hN hη_pos hη_le ↦ ?_⟩
  set S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  set t_mid : ℝ := t₀ + η / 2
  set b : ℤ → ℂ := fun n ↦
    a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) ^ 2 * (t_mid : ℂ))
  have hb_l2 : ∑ n ∈ S, ‖b n‖ ^ 2 = ∑ n ∈ S, ‖a n‖ ^ 2 :=
    Finset.sum_congr rfl fun n _ ↦ by
      dsimp [b]
      rw [norm_mul, show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (t_mid : ℂ) =
        ((2 * Real.pi * (n : ℝ) ^ 2 * t_mid : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  have himg_eq : (· + t_mid) '' Set.Icc (-(η / 2)) (η / 2) = Set.Icc t₀ (t₀ + η) := by
    ext τ; simp only [Set.mem_image, Set.mem_Icc]
    exact ⟨by rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩; dsimp [t_mid]; exact ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨τ - t_mid, ⟨by dsimp [t_mid]; linarith, by dsimp [t_mid]; linarith⟩,
        sub_add_cancel τ t_mid⟩⟩
  simp_rw [show ∀ x, periodicSchrodingerMaxOn a S (Set.Ioo t₀ (t₀ + η)) x =
      periodicSchrodingerMaxOn b S (Set.Icc (-(η / 2)) (η / 2)) x from fun x ↦ by
    rw [periodicSchrodingerMaxOn_Ioo_eq_Icc a S (by linarith) x, ← himg_eq,
      periodicSchrodingerMaxOn_time_shift]]
  set R : ℝ := C * (1 + Real.log N) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) *
    (∑ n ∈ S, ‖a n‖ ^ 2) ^ ((1 : ℝ) / 2)
  set M_fn : ℝ → ℝ := periodicSchrodingerMaxOn b S (Set.Icc (-(η / 2)) (η / 2))
  have hM_cont : Continuous M_fn := continuous_periodicSchrodingerMaxOn_Icc b S _ _
  have hM_nn (x : ℝ) : 0 ≤ M_fn x := periodicSchrodingerMaxOn_nonneg b S _ x
  have hR_nn : 0 ≤ R := mul_nonneg (mul_nonneg (mul_nonneg hC_pos.le
    (Real.rpow_nonneg (by linarith [Real.log_natCast_nonneg N]) _))
    (Real.rpow_nonneg (Nat.cast_nonneg N) _))
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
  have happrox_le (δ : ℝ) (hδ : 0 < δ) :
      ∫ x in (0 : ℝ)..1, (max 0 (M_fn x - δ)) ^ 4 ≤ R ^ 4 := by
    have huc := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := -(η / 2)) (b := η / 2)))
      |>.uniformContinuousOn_of_continuous (continuous_periodicSchrodingerSum b S).norm.continuousOn
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuousOn_iff.1 huc δ hδ
    set m : ℕ := Nat.ceil (η / ρ) + 1
    have hmR_pos : (0 : ℝ) < m := by exact_mod_cast Nat.succ_pos (Nat.ceil (η / ρ))
    have hmesh : η / (m : ℝ) < ρ := by
      rw [div_lt_iff₀ hmR_pos, mul_comm ρ]
      calc η = (η / ρ) * ρ := by field_simp [hρ_pos.ne']
        _ < (m : ℝ) * ρ := mul_lt_mul_of_pos_right
            ((Nat.le_ceil _).trans_lt (by dsimp [m]; push_cast; linarith)) hρ_pos
    set grid : ℕ → ℝ := fun k ↦ -(η / 2) + ((min k m : ℕ) : ℝ) / (m : ℝ) * η
    have hgrid_mem (k : ℕ) : grid k ∈ Set.Icc (-(η / 2)) (η / 2) := by
      dsimp [grid]
      have hk_le := (div_le_one hmR_pos).2 (by exact_mod_cast min_le_right k m :
        ((min k m : ℕ) : ℝ) ≤ m)
      have hk_nn : 0 ≤ ((min k m : ℕ) : ℝ) / (m : ℝ) := by positivity
      exact ⟨by nlinarith, by nlinarith⟩
    have hgrid_abs (k : ℕ) : |grid k| ≤ 1 / (16 * (N : ℝ)) := by
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN)
      exact (abs_le.2 (hgrid_mem k)).trans
        ((div_le_div_of_nonneg_right hη_le zero_le_two).trans_eq
          (by field_simp [hN_pos.ne']; ring))
    set G : ℝ → ℝ := fun x ↦
      (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
        fun k ↦ ‖periodicSchrodingerSum b S x (grid k)‖
    let P : ℝ → ℕ → Prop := fun x k ↦ ‖periodicSchrodingerSum b S x (grid k)‖ = G x
    have hG_cont : Continuous G := Continuous.finset_sup'_apply _ fun k _ ↦
      ((continuous_periodicSchrodingerSum b S).comp (.prodMk_left (grid k))).norm
    have hP_meas (k : ℕ) (_ : k ≤ m) : MeasurableSet {x : ℝ | P x k} :=
      (isClosed_eq (((continuous_periodicSchrodingerSum b S).comp
        (.prodMk_left (grid k))).norm) hG_cont).measurableSet
    set idx : ℝ → ℕ := fun x ↦ Nat.findGreatest (P x) m
    set tm : ℝ → ℝ := fun x ↦ grid (idx x)
    have htm_meas : Measurable tm :=
      (measurable_of_countable grid).comp (measurable_findGreatest hP_meas)
    have htm_eq_G (x : ℝ) : ‖periodicSchrodingerSum b S x (tm x)‖ = G x := by
      obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ := Finset.exists_mem_eq_sup'
        Finset.nonempty_range_add_one fun k ↦ ‖periodicSchrodingerSum b S x (grid k)‖
      exact Nat.findGreatest_spec (P := P x) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk₀_mem))
        hk₀_eq.symm
    have hpt_dom : ∀ x ∈ Set.Icc (0 : ℝ) 1, max 0 (M_fn x - δ) ≤ G x := fun x hx ↦ by
      refine max_le ((norm_nonneg _).trans
        (Finset.le_sup' (fun k ↦ ‖periodicSchrodingerSum b S x (grid k)‖)
          (Finset.mem_range.2 (Nat.zero_lt_succ m)))) ?_
      dsimp only [M_fn]; rw [periodicSchrodingerMaxOn_def, sub_le_iff_le_add]
      refine csSup_le ((Set.nonempty_Icc.2 (show -(η / 2) ≤ η / 2 by linarith)).image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      set k : ℕ := min m ⌊(s + η / 2) * (m : ℝ) / η⌋₊
      have hk_le : k ≤ m := min_le_left _ _
      have hdist_lt : |s - grid k| < ρ := by
        have hgk : grid k = -(η / 2) + (k : ℝ) * (η / (m : ℝ)) := by
          dsimp [grid]; rw [min_eq_left hk_le]; ring
        have hs_nn : 0 ≤ (s + η / 2) * (m : ℝ) / η :=
          div_nonneg (mul_nonneg (by linarith [hs.1]) hmR_pos.le) hη_pos.le
        by_cases hfl : ⌊(s + η / 2) * (m : ℝ) / η⌋₊ ≤ m
        · have hk_eq : k = ⌊(s + η / 2) * (m : ℝ) / η⌋₊ := min_eq_right hfl
          have hlo := (le_div_iff₀ hη_pos).1 (hk_eq ▸ Nat.floor_le hs_nn)
          have hhi := (div_lt_iff₀ hη_pos).1
            (hk_eq ▸ Nat.lt_floor_add_one ((s + η / 2) * (m : ℝ) / η))
          have h1 : grid k ≤ s := by
            rw [hgk]; have : (k : ℝ) * (η / (m : ℝ)) ≤ s + η / 2 := by
              rw [mul_div_assoc', div_le_iff₀ hmR_pos]; linarith
            linarith
          have h2 : s < grid k + η / (m : ℝ) := by
            rw [hgk]; have : s + η / 2 < ((k : ℝ) + 1) * (η / (m : ℝ)) := by
              rw [mul_div_assoc', lt_div_iff₀ hmR_pos]; linarith
            linarith
          exact abs_lt.2 ⟨by linarith, by linarith⟩
        · push Not at hfl
          have hk_eq : k = m := min_eq_left hfl.le
          have hs_eq : s = η / 2 := by
            have hge := (le_div_iff₀ hη_pos).1
              ((by exact_mod_cast hfl.le : (m : ℝ) ≤ _).trans (Nat.floor_le hs_nn))
            nlinarith [hs.2, hmR_pos]
          rw [hs_eq, hgk, hk_eq, mul_div_cancel₀ _ hmR_pos.ne']; ring_nf; rwa [abs_zero]
      have hclose := hρ (x, s) ⟨hx, hs⟩ (x, grid k) ⟨hx, hgrid_mem k⟩
        (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨by simp [hρ_pos], by simpa [Real.dist_eq]⟩)
      have hk_sup : ‖periodicSchrodingerSum b S x (grid k)‖ ≤ G x :=
        Finset.le_sup' (fun j ↦ ‖periodicSchrodingerSum b S x (grid j)‖)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hk_le))
      rw [Real.dist_eq] at hclose; linarith [(abs_lt.1 hclose).2]
    have hc1 : Continuous (fun x ↦ (max 0 (M_fn x - δ)) ^ 4) := by fun_prop
    have hc2 : Continuous (fun x ↦ (G x) ^ 4) := hG_cont.pow 4
    have hint_mono : ∫ x in (0 : ℝ)..1, (max 0 (M_fn x - δ)) ^ 4 ≤
        ∫ x in (0 : ℝ)..1, ‖periodicSchrodingerSum b S x (tm x)‖ ^ 4 := by
      simp_rw [htm_eq_G]
      exact intervalIntegral.integral_mono_on zero_le_one (hc1.intervalIntegrable 0 1)
        (hc2.intervalIntegrable 0 1) fun x hx ↦
          pow_le_pow_left₀ (le_max_left _ _) (hpt_dom x hx) 4
    have hstop_tm := hstop N b tm hN htm_meas (fun x _ ↦ hgrid_abs (idx x))
    rw [hb_l2] at hstop_tm
    have hint_tm_nn : 0 ≤ ∫ x in (0 : ℝ)..1, ‖periodicSchrodingerSum b S x (tm x)‖ ^ 4 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ pow_nonneg (norm_nonneg _) 4
    have hp4 := pow_le_pow_left₀ (Real.rpow_nonneg hint_tm_nn _) hstop_tm 4
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hint_tm_nn,
      show ((1 : ℝ) / 4) * (4 : ℕ) = 1 by norm_num, Real.rpow_one] at hp4
    exact hint_mono.trans hp4
  have hint_M4_le : ∫ x in (0 : ℝ)..1, (M_fn x) ^ 4 ≤ R ^ 4 :=
    integral_pow_four_le_of_forall_max_sub_le hM_cont hM_nn
      (by linarith [Finset.sum_nonneg fun n (_ : n ∈ S) ↦ norm_nonneg (b n)] :
        0 < ∑ n ∈ S, ‖b n‖ + 1)
      (fun x ↦ (periodicSchrodingerMaxOn_le_sum_norm b S _ x).trans (by linarith)) happrox_le
  have h4root := Real.rpow_le_rpow
    (intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ pow_nonneg (hM_nn x) 4)
    hint_M4_le (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
  rwa [← Real.rpow_natCast R 4, ← Real.rpow_mul hR_nn,
    show (4 : ℕ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at h4root

/-! ### Part 5: General-Time Moyua–Vega Theorem and Circle / One-Sided Specializations -/

/-- **Moyua–Vega local-in-time $L^4$ maximal estimate (sharp logarithmic form)**:
there exists an absolute constant `C > 0` such that for all `N ≥ 1`, `t₀ : ℝ`, `η > 0`, and
`a : ℤ → ℂ`,
`(∫ x in 0..1, (periodicSchrodingerMaxOn a (Icc (-N) N) (Ioo t₀ (t₀ + η)) x) ^ 4) ^ (1 / 4) ≤
  C (1 + log N)^{1/4} N^{1/2} max(N⁻¹, η)^{1/4} (∑_{|n| ≤ N} ‖a n‖²)^{1/2}`. -/
theorem moyuaVega_local_L4_log_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (t₀ η : ℝ) (a : ℤ → ℂ),
      1 ≤ N → 0 < η →
      (∫ x in (0 : ℝ)..1,
        (periodicSchrodingerMaxOn a (Finset.Icc (-(N : ℤ)) N)
          (Set.Ioo t₀ (t₀ + η)) x) ^ 4) ^ ((1 : ℝ) / 4) ≤
        C * (1 + Real.log N) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 2) *
          max ((N : ℝ)⁻¹) η ^ ((1 : ℝ) / 4) *
          (∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖a n‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  obtain ⟨C₀, hC₀_pos, hshort⟩ := moyuaVega_shortTime_L4_le
  refine ⟨2 * C₀, by positivity, fun N t₀ η a hN hη ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN)
  set S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  have hquarter_split : (N : ℝ) ^ ((1 : ℝ) / 4) * ((N : ℝ)⁻¹) ^ ((1 : ℝ) / 4) = 1 := by
    rw [← Real.mul_rpow hN_pos.le (inv_nonneg.2 hN_pos.le), mul_inv_cancel₀ hN_pos.ne',
      Real.one_rpow]
  have hhalf_split : (N : ℝ) ^ ((1 : ℝ) / 2) =
      (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_add hN_pos]; norm_num
  rcases le_or_gt η (1 / (8 * (N : ℝ))) with hη_short | hη_long
  · refine (hshort N t₀ η a hN hη hη_short).trans ?_
    have hmax_rpow : ((N : ℝ)⁻¹) ^ ((1 : ℝ) / 4) ≤ max ((N : ℝ)⁻¹) η ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (inv_nonneg.2 hN_pos.le) (le_max_left ((N : ℝ)⁻¹) η) (by norm_num)
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * max ((N : ℝ)⁻¹) η ^ ((1 : ℝ) / 4) :=
      hquarter_split.symm.trans_le (mul_le_mul_of_nonneg_left hmax_rpow
        (Real.rpow_nonneg hN_pos.le _))
    have hlog_nn : 0 ≤ (1 + Real.log N) ^ ((1 : ℝ) / 4) :=
      Real.rpow_nonneg (by linarith [Real.log_natCast_nonneg N]) _
    have hl2_nn : 0 ≤ (∑ n ∈ S, ‖a n‖ ^ 2) ^ ((1 : ℝ) / 2) :=
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
    rw [hhalf_split]
    calc C₀ * (1 + Real.log N) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) *
            (∑ n ∈ S, ‖a n‖ ^ 2) ^ ((1 : ℝ) / 2)
        ≤ (2 * C₀) * (1 + Real.log N) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) *
            1 * (∑ n ∈ S, ‖a n‖ ^ 2) ^ ((1 : ℝ) / 2) := by
          have : C₀ ≤ 2 * C₀ := by linarith
          rw [mul_one]; gcongr
      _ ≤ (2 * C₀) * (1 + Real.log N) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) *
            ((N : ℝ) ^ ((1 : ℝ) / 4) * max ((N : ℝ)⁻¹) η ^ ((1 : ℝ) / 4)) *
            (∑ n ∈ S, ‖a n‖ ^ 2) ^ ((1 : ℝ) / 2) := by gcongr
      _ = _ := by ring
  · set M : ℕ := Nat.ceil (8 * (N : ℝ) * η)
    have h8Nη_gt : 1 < 8 * (N : ℝ) * η := by
      linarith [(div_lt_iff₀ (show (0 : ℝ) < 8 * N by positivity)).1 hη_long]
    have hM_pos : 0 < M := Nat.ceil_pos.2 (by positivity)
    have hMR_pos : (0 : ℝ) < M := by exact_mod_cast hM_pos
    have hM_le : (M : ℝ) ≤ 16 * (N : ℝ) * η := by
      linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 8 * N * η by positivity)]
    set δ : ℝ := η / (M : ℝ)
    have hδ_pos : 0 < δ := div_pos hη hMR_pos
    have hδ_le : δ ≤ 1 / (8 * (N : ℝ)) := by
      dsimp [δ]; rw [div_le_div_iff₀ hMR_pos (by positivity), one_mul]
      linarith [Nat.le_ceil (8 * (N : ℝ) * η)]
    have hpt_pow4 (x : ℝ) :
        (periodicSchrodingerMaxOn a S (Set.Ioo t₀ (t₀ + η)) x) ^ 4 ≤
          ∑ j ∈ Finset.range M,
            (periodicSchrodingerMaxOn a S
              (Set.Icc (t₀ + (j : ℝ) * δ) (t₀ + (j : ℝ) * δ + δ)) x) ^ 4 := by
      rw [periodicSchrodingerMaxOn_Ioo_eq_Icc a S (by linarith) x]
      have hle_sup : periodicSchrodingerMaxOn a S (Set.Icc t₀ (t₀ + η)) x ≤
          (Finset.range M).sup' (Finset.nonempty_range_iff.2 hM_pos.ne') fun j ↦
            periodicSchrodingerMaxOn a S
              (Set.Icc (t₀ + (j : ℝ) * δ) (t₀ + (j : ℝ) * δ + δ)) x := by
        rw [periodicSchrodingerMaxOn_def]
        refine csSup_le ((Set.nonempty_Icc.2 (by linarith)).image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        set j : ℕ := min (M - 1) ⌊(t - t₀) / δ⌋₊
        have hj_lt : j < M := Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM_pos zero_lt_one)
        have ht_mem : t ∈ Set.Icc (t₀ + (j : ℝ) * δ) (t₀ + (j : ℝ) * δ + δ) := by
          have ht0_nn : 0 ≤ (t - t₀) / δ := div_nonneg (by linarith [ht.1]) hδ_pos.le
          by_cases hfl : ⌊(t - t₀) / δ⌋₊ ≤ M - 1
          · have hj_eq : j = ⌊(t - t₀) / δ⌋₊ := min_eq_right hfl
            have h1 := (le_div_iff₀ hδ_pos).1 (hj_eq ▸ Nat.floor_le ht0_nn)
            have h2 := (div_lt_iff₀ hδ_pos).1 (hj_eq ▸ Nat.lt_floor_add_one ((t - t₀) / δ))
            exact ⟨by linarith, by linarith⟩
          · push Not at hfl
            have hj_eq : j = M - 1 := min_eq_left hfl.le
            have hge' := (le_div_iff₀ hδ_pos).1
              ((by exact_mod_cast (show M ≤ ⌊(t - t₀) / δ⌋₊ by omega) : (M : ℝ) ≤ _).trans
                (Nat.floor_le ht0_nn))
            have hMδ : (M : ℝ) * δ = η := mul_div_cancel₀ η hMR_pos.ne'
            have hjR : (j : ℝ) * δ + δ = η := by
              rw [hj_eq, Nat.cast_sub hM_pos, Nat.cast_one]; linarith
            exact ⟨by linarith [ht.2], by linarith [ht.2]⟩
        exact (norm_periodicSchrodingerSum_le_maxOn a S x ht_mem).trans
          (Finset.le_sup' (fun k : ℕ ↦ periodicSchrodingerMaxOn a S
            (Set.Icc (t₀ + (k : ℝ) * δ) (t₀ + (k : ℝ) * δ + δ)) x)
            (Finset.mem_range.2 hj_lt))
      obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_sup'
        (Finset.nonempty_range_iff.2 hM_pos.ne') fun j ↦
          periodicSchrodingerMaxOn a S
            (Set.Icc (t₀ + (j : ℝ) * δ) (t₀ + (j : ℝ) * δ + δ)) x
      exact (pow_le_pow_left₀ (periodicSchrodingerMaxOn_nonneg a S _ x)
        (hle_sup.trans_eq hj₀_eq) 4).trans (Finset.single_le_sum
          (f := fun j : ℕ ↦ (periodicSchrodingerMaxOn a S
            (Set.Icc (t₀ + (j : ℝ) * δ) (t₀ + (j : ℝ) * δ + δ)) x) ^ 4)
          (fun _ _ ↦ pow_nonneg (periodicSchrodingerMaxOn_nonneg a S _ x) 4) hj₀_mem)
    set B_short : ℝ := C₀ * (1 + Real.log N) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) *
      (∑ n ∈ S, ‖a n‖ ^ 2) ^ ((1 : ℝ) / 2)
    have hB_nn : 0 ≤ B_short := mul_nonneg (mul_nonneg (mul_nonneg hC₀_pos.le
      (Real.rpow_nonneg (by linarith [Real.log_natCast_nonneg N]) _))
      (Real.rpow_nonneg hN_pos.le _))
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
    have hblock_le (j : ℕ) :
        ∫ x in (0 : ℝ)..1,
          (periodicSchrodingerMaxOn a S
            (Set.Icc (t₀ + (j : ℝ) * δ) (t₀ + (j : ℝ) * δ + δ)) x) ^ 4 ≤ B_short ^ 4 := by
      have hs := hshort N (t₀ + (j : ℝ) * δ) δ a hN hδ_pos hδ_le
      simp_rw [← periodicSchrodingerMaxOn_Ioo_eq_Icc a S (by linarith :
        t₀ + (j : ℝ) * δ < t₀ + (j : ℝ) * δ + δ)]
      have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..1,
          (periodicSchrodingerMaxOn a S
            (Set.Ioo (t₀ + (j : ℝ) * δ) (t₀ + (j : ℝ) * δ + δ)) x) ^ 4 :=
        intervalIntegral.integral_nonneg zero_le_one fun x _ ↦
          pow_nonneg (periodicSchrodingerMaxOn_nonneg a S _ x) 4
      have hp4 := pow_le_pow_left₀ (Real.rpow_nonneg hint_nn _) hs 4
      rwa [← Real.rpow_natCast _ 4, ← Real.rpow_mul hint_nn,
        show ((1 : ℝ) / 4) * (4 : ℕ) = 1 by norm_num, Real.rpow_one] at hp4
    have hcL : Continuous (fun x ↦ (periodicSchrodingerMaxOn a S (Set.Ioo t₀ (t₀ + η)) x) ^ 4) :=
      (continuous_periodicSchrodingerMaxOn_Ioo a S _ _).pow 4
    have hcR (j : ℕ) : Continuous (fun x ↦
        (periodicSchrodingerMaxOn a S
          (Set.Icc (t₀ + (j : ℝ) * δ) (t₀ + (j : ℝ) * δ + δ)) x) ^ 4) :=
      (continuous_periodicSchrodingerMaxOn_Icc a S _ _).pow 4
    have hcR_sum : Continuous (fun x ↦ ∑ j ∈ Finset.range M,
        (periodicSchrodingerMaxOn a S
          (Set.Icc (t₀ + (j : ℝ) * δ) (t₀ + (j : ℝ) * δ + δ)) x) ^ 4) := by fun_prop
    have hint_sum_le :
        ∫ x in (0 : ℝ)..1, (periodicSchrodingerMaxOn a S (Set.Ioo t₀ (t₀ + η)) x) ^ 4 ≤
          (M : ℝ) * B_short ^ 4 :=
      ((intervalIntegral.integral_mono_on zero_le_one (hcL.intervalIntegrable 0 1)
        (hcR_sum.intervalIntegrable 0 1) fun x _ ↦ hpt_pow4 x).trans_eq
        (intervalIntegral.integral_finsetSum fun j _ ↦ (hcR j).intervalIntegrable 0 1)).trans
        ((Finset.sum_le_sum fun j _ ↦ hblock_le j).trans_eq (by simp))
    refine (Real.rpow_le_rpow
      (intervalIntegral.integral_nonneg zero_le_one fun x _ ↦
        pow_nonneg (periodicSchrodingerMaxOn_nonneg a S _ x) 4)
      hint_sum_le (by norm_num)).trans ?_
    have hM_rpow : (M : ℝ) ^ ((1 : ℝ) / 4) ≤
        2 * (N : ℝ) ^ ((1 : ℝ) / 4) * max ((N : ℝ)⁻¹) η ^ ((1 : ℝ) / 4) := by
      have h16 : (16 * (N : ℝ) * η) ^ ((1 : ℝ) / 4) =
          2 * (N : ℝ) ^ ((1 : ℝ) / 4) * η ^ ((1 : ℝ) / 4) := by
        rw [Real.mul_rpow (by positivity) hη.le, Real.mul_rpow (by norm_num) hN_pos.le,
          show (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 by
            rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul zero_le_two]; norm_num]
      exact (Real.rpow_le_rpow hMR_pos.le hM_le (by norm_num)).trans
        (h16.trans_le (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hη.le (le_max_right ((N : ℝ)⁻¹) η) (by norm_num)) (by positivity)))
    rw [Real.mul_rpow hMR_pos.le (pow_nonneg hB_nn 4), ← Real.rpow_natCast B_short 4,
      ← Real.rpow_mul hB_nn, show (4 : ℕ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one]
    exact (mul_le_mul_of_nonneg_right hM_rpow hB_nn).trans_eq
      (by dsimp [B_short]; rw [hhalf_split]; ring)

/-- Closed-interval `Set.Icc t₀ (t₀ + η)` form of `moyuaVega_local_L4_log_le`. -/
theorem moyuaVega_local_L4_Icc_log_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (t₀ η : ℝ) (a : ℤ → ℂ),
      1 ≤ N → 0 < η →
      (∫ x in (0 : ℝ)..1,
        (periodicSchrodingerMaxOn a (Finset.Icc (-(N : ℤ)) N)
          (Set.Icc t₀ (t₀ + η)) x) ^ 4) ^ ((1 : ℝ) / 4) ≤
        C * (1 + Real.log N) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 2) *
          max ((N : ℝ)⁻¹) η ^ ((1 : ℝ) / 4) *
          (∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖a n‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  obtain ⟨C, hC, h⟩ := moyuaVega_local_L4_log_le
  refine ⟨C, hC, fun N t₀ η a hN hη ↦ ?_⟩
  simp_rw [← periodicSchrodingerMaxOn_Ioo_eq_Icc a _ (by linarith : t₀ < t₀ + η)]
  exact h N t₀ η a hN hη

private lemma one_add_log_rpow_quarter_le {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 1 ≤ N) :
    (1 + Real.log N) ^ ((1 : ℝ) / 4) ≤ (1 + 1 / (4 * ε)) * (N : ℝ) ^ ε := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN1
  have hlog_le : Real.log N ≤ ((N : ℝ) ^ (4 * ε) - 1) / (4 * ε) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos (4 * ε))
    rw [Real.log_rpow hN_pos] at h
    exact (le_div_iff₀ (by positivity)).2 (by linarith)
  have hc1 : 1 ≤ 1 + 1 / (4 * ε) := le_add_of_nonneg_right (by positivity)
  have hbase_le : 1 + Real.log N ≤ (1 + 1 / (4 * ε)) ^ (4 : ℕ) * (N : ℝ) ^ (4 * ε) := by
    have hc_ge : 1 + 1 / (4 * ε) ≤ (1 + 1 / (4 * ε)) ^ (4 : ℕ) := le_self_pow₀ hc1 (by decide)
    have hNrpow_ge : 1 ≤ (N : ℝ) ^ (4 * ε) := Real.one_le_rpow hN1 (by positivity)
    calc 1 + Real.log N
        ≤ 1 + (N : ℝ) ^ (4 * ε) / (4 * ε) := by
          linarith [div_le_div_of_nonneg_right
            (by linarith : (N : ℝ) ^ (4 * ε) - 1 ≤ (N : ℝ) ^ (4 * ε))
            (by positivity : 0 ≤ 4 * ε)]
      _ ≤ (1 + 1 / (4 * ε)) * (N : ℝ) ^ (4 * ε) := by
          rw [add_mul, one_mul, one_div_mul_eq_div]; gcongr
      _ ≤ (1 + 1 / (4 * ε)) ^ (4 : ℕ) * (N : ℝ) ^ (4 * ε) := by gcongr
  refine (Real.rpow_le_rpow (by linarith [Real.log_natCast_nonneg N]) hbase_le
    (by norm_num)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast _ 4,
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul hN_pos.le,
    show (4 : ℕ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one,
    show (4 * ε) * ((1 : ℝ) / 4) = ε by ring]

/-- **Moyua–Vega local-in-time $L^4$ maximal estimate (`ε`-form)**:
for every `ε > 0`, there exists `C > 0` such that for all `N ≥ 1`, `t₀ : ℝ`, `η > 0`, and
`a : ℤ → ℂ`,
`(∫ x in 0..1, (periodicSchrodingerMaxOn a (Icc (-N) N) (Ioo t₀ (t₀ + η)) x) ^ 4) ^ (1 / 4) ≤
  C N^{1/2 + ε} max(N⁻¹, η)^{1/4} (∑_{|n| ≤ N} ‖a n‖²)^{1/2}`. -/
theorem moyuaVega_local_L4_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (t₀ η : ℝ) (a : ℤ → ℂ),
      1 ≤ N → 0 < η →
      (∫ x in (0 : ℝ)..1,
        (periodicSchrodingerMaxOn a (Finset.Icc (-(N : ℤ)) N)
          (Set.Ioo t₀ (t₀ + η)) x) ^ 4) ^ ((1 : ℝ) / 4) ≤
        C * (N : ℝ) ^ ((1 : ℝ) / 2 + ε) * max ((N : ℝ)⁻¹) η ^ ((1 : ℝ) / 4) *
          (∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖a n‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  obtain ⟨C₀, hC₀, hlog⟩ := moyuaVega_local_L4_log_le
  refine ⟨C₀ * (1 + 1 / (4 * ε)), by positivity, fun N t₀ η a hN hη ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN)
  refine (hlog N t₀ η a hN hη).trans ?_
  have h1 := one_add_log_rpow_quarter_le hε hN
  have hmax_nn : 0 ≤ max ((N : ℝ)⁻¹) η ^ ((1 : ℝ) / 4) :=
    Real.rpow_nonneg (hη.le.trans (le_max_right _ _)) _
  have hl2_nn : 0 ≤ (∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖a n‖ ^ 2) ^ ((1 : ℝ) / 2) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
  rw [Real.rpow_add hN_pos]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC₀.le)
      (Real.rpow_nonneg hN_pos.le _)) hmax_nn) hl2_nn).trans_eq (by ring)

/-- Closed-interval `Set.Icc t₀ (t₀ + η)` `ε`-form of Moyua–Vega's local-in-time $L^4$ estimate. -/
theorem moyuaVega_local_L4_Icc_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (t₀ η : ℝ) (a : ℤ → ℂ),
      1 ≤ N → 0 < η →
      (∫ x in (0 : ℝ)..1,
        (periodicSchrodingerMaxOn a (Finset.Icc (-(N : ℤ)) N)
          (Set.Icc t₀ (t₀ + η)) x) ^ 4) ^ ((1 : ℝ) / 4) ≤
        C * (N : ℝ) ^ ((1 : ℝ) / 2 + ε) * max ((N : ℝ)⁻¹) η ^ ((1 : ℝ) / 4) *
          (∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖a n‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  obtain ⟨C, hC, h⟩ := moyuaVega_local_L4_le ε hε
  refine ⟨C, hC, fun N t₀ η a hN hη ↦ ?_⟩
  simp_rw [← periodicSchrodingerMaxOn_Ioo_eq_Icc a _ (by linarith : t₀ < t₀ + η)]
  exact h N t₀ η a hN hη

private lemma periodicSchrodingerMaxOn_Icc_one_eq_symm (N : ℕ) (a : ℤ → ℂ) (I : Set ℝ) (x : ℝ) :
    periodicSchrodingerMaxOn a (Finset.Icc (1 : ℤ) N) I x =
      periodicSchrodingerMaxOn (fun n ↦ if 1 ≤ n then a n else 0)
        (Finset.Icc (-(N : ℤ)) N) I x := by
  have hsub : Finset.Icc (1 : ℤ) N ⊆ Finset.Icc (-(N : ℤ)) N := fun _ hm ↦ by
    rw [Finset.mem_Icc] at hm ⊢; omega
  simp only [periodicSchrodingerMaxOn_def]
  congr 1; refine Set.image_congr fun t _ ↦ congrArg norm ?_
  simp only [periodicSchrodingerSum_def]
  exact (Finset.sum_congr rfl fun n hn ↦ by simp [(Finset.mem_Icc.1 hn).1]).trans
    (Finset.sum_subset hsub fun m hm1 hm2 ↦ by
      rw [Finset.mem_Icc] at hm1 hm2; simp [show ¬ (1 ≤ m) by omega])

private lemma sum_norm_sq_Icc_one_eq_symm (N : ℕ) (a : ℤ → ℂ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖(if 1 ≤ n then a n else 0 : ℂ)‖ ^ 2 =
      ∑ n ∈ Finset.Icc (1 : ℤ) N, ‖a n‖ ^ 2 := by
  have hsub : Finset.Icc (1 : ℤ) N ⊆ Finset.Icc (-(N : ℤ)) N := fun _ hm ↦ by
    rw [Finset.mem_Icc] at hm ⊢; omega
  exact ((Finset.sum_congr rfl fun n hn ↦ by simp [(Finset.mem_Icc.1 hn).1]).trans
    (Finset.sum_subset hsub fun m hm1 hm2 ↦ by
      rw [Finset.mem_Icc] at hm1 hm2; simp [show ¬ (1 ≤ m) by omega])).symm

/-- One-sided frequency window `Finset.Icc 1 N` specialization of `moyuaVega_local_L4_log_le`. -/
theorem moyuaVega_local_L4_one_log_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (t₀ η : ℝ) (a : ℤ → ℂ),
      1 ≤ N → 0 < η →
      (∫ x in (0 : ℝ)..1,
        (periodicSchrodingerMaxOn a (Finset.Icc (1 : ℤ) N)
          (Set.Ioo t₀ (t₀ + η)) x) ^ 4) ^ ((1 : ℝ) / 4) ≤
        C * (1 + Real.log N) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 2) *
          max ((N : ℝ)⁻¹) η ^ ((1 : ℝ) / 4) *
          (∑ n ∈ Finset.Icc (1 : ℤ) N, ‖a n‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  obtain ⟨C, hC, h⟩ := moyuaVega_local_L4_log_le
  refine ⟨C, hC, fun N t₀ η a hN hη ↦ ?_⟩
  simp_rw [periodicSchrodingerMaxOn_Icc_one_eq_symm N a, ← sum_norm_sq_Icc_one_eq_symm N a]
  exact h N t₀ η _ hN hη

/-- One-sided frequency window `Finset.Icc 1 N` specialization of `moyuaVega_local_L4_le`. -/
theorem moyuaVega_local_L4_one_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (t₀ η : ℝ) (a : ℤ → ℂ),
      1 ≤ N → 0 < η →
      (∫ x in (0 : ℝ)..1,
        (periodicSchrodingerMaxOn a (Finset.Icc (1 : ℤ) N)
          (Set.Ioo t₀ (t₀ + η)) x) ^ 4) ^ ((1 : ℝ) / 4) ≤
        C * (N : ℝ) ^ ((1 : ℝ) / 2 + ε) * max ((N : ℝ)⁻¹) η ^ ((1 : ℝ) / 4) *
          (∑ n ∈ Finset.Icc (1 : ℤ) N, ‖a n‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  obtain ⟨C, hC, h⟩ := moyuaVega_local_L4_le ε hε
  refine ⟨C, hC, fun N t₀ η a hN hη ↦ ?_⟩
  simp_rw [periodicSchrodingerMaxOn_Icc_one_eq_symm N a, ← sum_norm_sq_Icc_one_eq_symm N a]
  exact h N t₀ η _ hN hη

/-- Normalized Haar-integral form on `UnitAddCircle` of `moyuaVega_local_L4_log_le`. -/
theorem moyuaVega_local_L4_circle_log_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (t₀ η : ℝ) (a : ℤ → ℂ),
      1 ≤ N → 0 < η →
      (∫ x : UnitAddCircle,
        (periodicSchrodingerMaxCircle a (Finset.Icc (-(N : ℤ)) N)
          (Set.Ioo t₀ (t₀ + η)) x) ^ 4 ∂AddCircle.haarAddCircle) ^ ((1 : ℝ) / 4) ≤
        C * (1 + Real.log N) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 2) *
          max ((N : ℝ)⁻¹) η ^ ((1 : ℝ) / 4) *
          (∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖a n‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  obtain ⟨C, hC, h⟩ := moyuaVega_local_L4_log_le
  refine ⟨C, hC, fun N t₀ η a hN hη ↦ ?_⟩
  rw [integral_haarAddCircle_eq_intervalIntegral]
  simp_rw [periodicSchrodingerMaxCircle_coe]
  exact h N t₀ η a hN hη

/-- Normalized Haar-integral form on `UnitAddCircle` of `moyuaVega_local_L4_le`. -/
theorem moyuaVega_local_L4_circle_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (t₀ η : ℝ) (a : ℤ → ℂ),
      1 ≤ N → 0 < η →
      (∫ x : UnitAddCircle,
        (periodicSchrodingerMaxCircle a (Finset.Icc (-(N : ℤ)) N)
          (Set.Ioo t₀ (t₀ + η)) x) ^ 4 ∂AddCircle.haarAddCircle) ^ ((1 : ℝ) / 4) ≤
        C * (N : ℝ) ^ ((1 : ℝ) / 2 + ε) * max ((N : ℝ)⁻¹) η ^ ((1 : ℝ) / 4) *
          (∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖a n‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  obtain ⟨C, hC, h⟩ := moyuaVega_local_L4_le ε hε
  refine ⟨C, hC, fun N t₀ η a hN hη ↦ ?_⟩
  rw [integral_haarAddCircle_eq_intervalIntegral]
  simp_rw [periodicSchrodingerMaxCircle_coe]
  exact h N t₀ η a hN hη

end AddCircle
end
end
