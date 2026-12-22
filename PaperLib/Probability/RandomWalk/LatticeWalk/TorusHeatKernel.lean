module

public import PaperLib.Probability.RandomWalk.DiscreteTorus.Basic
public import PaperLib.Probability.RandomWalk.LatticeWalk.HeatKernel
public import PaperLib.Probability.SingularSPDE.DiscreteHeatRosenthal.FourierKernel

import PaperLib.Probability.SingularSPDE.DiscreteHeatRosenthal.HolderLocalLimit
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete Torus Heat Kernel, Exact $\ell^1$ Gradient Bound, and Discrete Duhamel Formula

Develops under standard Lean axioms the continuous-time simple symmetric random walk heat kernel
on the discrete $d$-dimensional torus $(\mathbb{Z}/N\mathbb{Z})^d$:
1. Identification of `discreteHeatKernel` with `TauCeti.Probability.contSrw1D`, 1D spatial
   unimodality, exact $\ell^1(\mathbb{Z})$ total variation `2 * contSrw1D s 0`, and Nash-type
   gradient decay.
2. Periodized circle kernel `discreteCircleHeatKernel` and canonical unrescaled $d$-dimensional
   torus heat kernel `discreteTorusHeatKernel` on `Fin d → ZMod N`, discrete torus Laplacian
   `discreteTorusLaplacian`, Markov semigroup, continuity on `[0, ∞)`, and forward heat ODE
   with generator `(α / 2) * discreteTorusLaplacian`.
3. Damped and undamped discrete Duhamel variation-of-constants formulas on `Fin d → ZMod N`,
   arbitrary-rate and diffusive `N ^ 2 * t` scaling corollaries, and exact $\ell^1$ nearest-neighbor
   discrete gradient bounds.

## Main declarations

- `PaperLib.Probability.discreteHeatKernel_eq_contSrw1D`,
  `PaperLib.Probability.contSrw1D_antitone_nat`,
  `PaperLib.Probability.tsum_abs_contSrw1D_sub_succ`,
  `PaperLib.Probability.tsum_abs_discreteHeatKernel_sub_succ_le`.
- `PaperLib.Probability.discreteTorusLaplacian`,
  `PaperLib.Probability.sum_mul_discreteTorusLaplacian`,
  `PaperLib.Probability.discreteCircleHeatKernel`,
  `PaperLib.Probability.discreteCircleHeatKernel_mul_time`,
  `PaperLib.Probability.discreteTorusHeatKernel`,
  `PaperLib.Probability.discreteTorusHeatKernel_mul_time`,
  `PaperLib.Probability.discreteTorusHeatKernel_semigroup`,
  `PaperLib.Probability.hasDerivAt_discreteTorusHeatKernel`.
- `PaperLib.Probability.discreteTorus_damped_duhamel`,
  `PaperLib.Probability.discreteTorus_duhamel`,
  `PaperLib.Probability.discreteTorus_damped_duhamel_rate`,
  `PaperLib.Probability.discreteTorus_duhamel_rate`,
  `PaperLib.Probability.hasDerivAt_discreteTorusHeatKernel_diffusive`,
  `PaperLib.Probability.discreteTorus_damped_duhamel_diffusive`,
  `PaperLib.Probability.discreteTorus_duhamel_diffusive`,
  `PaperLib.Probability.sum_abs_discreteTorusHeatKernel_sub_step_le`,
  `PaperLib.Probability.sum_abs_discreteTorusHeatKernel_diffusive_sub_step_le`.

## References

- E. W. Montroll and G. H. Weiss, *Random Walks on Lattices. II*, J. Math. Phys. **6** (1965),
  167–181, `DOI: 10.1063/1.1704269`.
- P. Diaconis and L. Saloff-Coste, *Nash inequalities for finite Markov chains*, J. Theor. Probab.
  **9** (1996), 459–510, `DOI: 10.1007/bf02214660`.
- P. Diaconis and L. Saloff-Coste, *Logarithmic Sobolev inequalities for finite Markov chains*,
  Ann. Appl. Probab. **6** (1996), 695–750, `DOI: 10.1214/aoap/1034968224`.
- D. A. Levin, Y. Peres, and E. L. Wilmer, *Markov Chains and Mixing Times*, AMS, 2008,
  `DOI: 10.1090/mbk/058`.
- A. Grigor'yan, *Heat Kernel and Analysis on Manifolds*, AMS/IP Studies in Advanced Mathematics
  **47**, AMS, 2009/2012, `DOI: 10.1090/amsip/047`.
* Florent Barret, Niccolo Torri, *Hydrodynamic limit of the Schelling model with spontaneous
  Glauber and Kawasaki dynamics*, arXiv:2302.09866 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory.DiscreteHeat Filter Set
open scoped Topology Finset Real

namespace PaperLib.Probability

/-! ### 1. Identification with `contSrw1D`, 1D Unimodality, and Exact `ℓ¹(ℤ)` Gradient Bound -/

/-- Identification of `discreteHeatKernel α τ k` with `contSrw1D (α * τ) k` for `0 < α, 0 ≤ τ`. -/
theorem discreteHeatKernel_eq_contSrw1D {α τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (k : ℤ) :
    discreteHeatKernel α τ k = TauCeti.Probability.contSrw1D (α * τ) k := by
  rw [discreteHeatKernel_of_pos_of_nonneg hα hτ k, TauCeti.Probability.contSrw1D_def]; congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦ by
    rw [mul_comm θ (k : ℝ), show -α * τ * (1 - Real.cos θ) = -(α * τ) * (1 - Real.cos θ) by ring]

private def lazyStep (p : ℝ) (f : ℤ → ℝ) (k : ℤ) : ℝ :=
  (1 - 2 * p) * f k + p * f (k + 1) + p * f (k - 1)

private lemma lazyStep_preserves {p : ℝ} (hp0 : 0 ≤ p) (hp3 : p ≤ 1 / 3) {f : ℤ → ℝ}
    (hsym : ∀ k : ℤ, f (-k) = f k) (hanti : Antitone fun n : ℕ ↦ f n) :
    (∀ k : ℤ, lazyStep p f (-k) = lazyStep p f k) ∧ Antitone (fun n : ℕ ↦ lazyStep p f n) := by
  refine ⟨fun k ↦ by
    simp only [lazyStep, show -k + 1 = -(k - 1) by omega, show -k - 1 = -(k + 1) by omega,
      hsym k, hsym (k - 1), hsym (k + 1)]; ring,
    antitone_nat_of_succ_le fun n ↦ ?_⟩
  cases n with
  | zero =>
    simp only [lazyStep, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    have h01 : f 1 ≤ f 0 := by simpa using hanti (Nat.zero_le 1)
    have h12 : f 2 ≤ f 1 := by simpa using hanti (show (1 : ℕ) ≤ 2 by omega)
    rw [show (0 : ℤ) + 1 - 1 = 0 by omega, show (0 : ℤ) - 1 = -1 by omega,
      show (0 : ℤ) + 1 + 1 = 2 by omega, zero_add, hsym 1]; nlinarith
  | succ m =>
    simp only [lazyStep, Nat.cast_add, Nat.cast_one]
    have h1 : f ((m : ℤ) + 1) ≤ f (m : ℤ) := by
      simpa [Nat.cast_add, Nat.cast_one] using hanti (Nat.le_succ m)
    have h2 : f ((m : ℤ) + 2) ≤ f ((m : ℤ) + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using hanti (show m + 1 ≤ m + 2 by omega)
    have h3 : f ((m : ℤ) + 3) ≤ f ((m : ℤ) + 2) := by
      simpa [Nat.cast_add, Nat.cast_one] using hanti (show m + 2 ≤ m + 3 by omega)
    rw [show ((m : ℤ) + 1 + 1 + 1) = (m : ℤ) + 3 by omega,
      show ((m : ℤ) + 1 + 1 - 1) = (m : ℤ) + 1 by omega,
      show ((m : ℤ) + 1 + 1) = (m : ℤ) + 2 by omega,
      show ((m : ℤ) + 1 - 1) = (m : ℤ) by omega]; nlinarith

private lemma lazyStep_iterate_preserves {p : ℝ} (hp0 : 0 ≤ p) (hp3 : p ≤ 1 / 3) (m : ℕ) :
    (∀ k : ℤ, (lazyStep p)^[m] (fun z : ℤ ↦ if z = 0 then (1 : ℝ) else 0) (-k) =
        (lazyStep p)^[m] (fun z : ℤ ↦ if z = 0 then (1 : ℝ) else 0) k) ∧
      Antitone (fun n : ℕ ↦ (lazyStep p)^[m] (fun z : ℤ ↦ if z = 0 then (1 : ℝ) else 0) n) := by
  induction m with
  | zero =>
    refine ⟨fun k ↦ by simp [neg_eq_zero], antitone_nat_of_succ_le fun n ↦ ?_⟩
    cases n <;> simp [show ∀ m : ℕ, ((m : ℤ) + 1 + 1) ≠ 0 by omega,
      show ∀ m : ℕ, ((m : ℤ) + 1) ≠ 0 by omega]
  | succ m ih => rw [Function.iterate_succ_apply']; exact lazyStep_preserves hp0 hp3 ih.1 ih.2

private lemma lazyStep_iterate_eq_fourier (p : ℝ) (m : ℕ) (k : ℤ) :
    (lazyStep p)^[m] (fun z : ℤ ↦ if z = 0 then (1 : ℝ) else 0) k = (2 * π)⁻¹ *
      ∫ θ in (-π)..π, (1 - 2 * p * (1 - Real.cos θ)) ^ m * Real.cos ((k : ℝ) * θ) := by
  induction m generalizing k with
  | zero =>
    have h := discreteHeatFourier_zero_time 1 k
    rw [discreteHeatFourier_def] at h; simpa [mul_comm (k : ℝ)] using h.symm
  | succ m ih =>
    rw [Function.iterate_succ_apply', lazyStep, ih k, ih (k + 1), ih (k - 1)]
    have hint (z : ℤ) : IntervalIntegrable
        (fun θ : ℝ ↦ (1 - 2 * p * (1 - Real.cos θ)) ^ m * Real.cos ((z : ℝ) * θ))
        volume (-π) π := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hlin {a b c I₀ I₁ I₂ : ℝ} : a * ((2 * π)⁻¹ * I₀) + b * ((2 * π)⁻¹ * I₁) +
        c * ((2 * π)⁻¹ * I₂) = (2 * π)⁻¹ * (a * I₀ + b * I₁ + c * I₂) := by ring
    rw [hlin, ← intervalIntegral.integral_const_mul (1 - 2 * p),
      ← intervalIntegral.integral_const_mul p, ← intervalIntegral.integral_const_mul p,
      ← intervalIntegral.integral_add ((hint k).const_mul _) ((hint (k + 1)).const_mul _),
      ← intervalIntegral.integral_add (((hint k).const_mul _).add ((hint (k + 1)).const_mul _))
        ((hint (k - 1)).const_mul _)]
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hcos : Real.cos (((k + 1 : ℤ) : ℝ) * θ) + Real.cos (((k - 1 : ℤ) : ℝ) * θ) =
        2 * Real.cos ((k : ℝ) * θ) * Real.cos θ := by
      rw [show ((k + 1 : ℤ) : ℝ) * θ = (k : ℝ) * θ + θ by push_cast; ring,
        show ((k - 1 : ℤ) : ℝ) * θ = (k : ℝ) * θ - θ by push_cast; ring]
      linarith [Real.cos_add ((k : ℝ) * θ) θ, Real.cos_sub ((k : ℝ) * θ) θ]
    rw [pow_succ]; linear_combination p * (1 - 2 * p * (1 - Real.cos θ)) ^ m * hcos

/-- Spatial unimodality: for `0 ≤ s`, `n ↦ contSrw1D s (n : ℤ)` is antitone on `ℕ`. -/
theorem contSrw1D_antitone_nat {s : ℝ} (hs : 0 ≤ s) :
    Antitone (fun n : ℕ ↦ TauCeti.Probability.contSrw1D s (n : ℤ)) := by
  intro a b hab; obtain ⟨M, hM⟩ := exists_nat_ge (3 * s)
  have htend (k : ℤ) : Tendsto (fun m : ℕ ↦ (2 * π)⁻¹ * ∫ θ in (-π)..π,
      (1 - 2 * (s / (2 * (m : ℝ))) * (1 - Real.cos θ)) ^ m * Real.cos ((k : ℝ) * θ))
      atTop (𝓝 (TauCeti.Probability.contSrw1D s k)) := by
    rw [TauCeti.Probability.contSrw1D_def]; refine Tendsto.const_mul (2 * π)⁻¹ ?_
    simp_rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
    let μ : Measure ℝ := volume.restrict (Ioc (-π) π)
    have hfin : IsFiniteMeasure μ :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Filter.Eventually.of_forall fun m ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
      ?_ (@integrable_const _ _ _ _ _ hfin _) ?_
    · filter_upwards [eventually_ge_atTop (max M 1)] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right M 1).trans hm))
      have h3s : 3 * s ≤ (m : ℝ) := hM.trans (Nat.cast_le.mpr ((le_max_left M 1).trans hm))
      refine ae_of_all _ fun θ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      have h1cos0 : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
      have h1cos2 : 1 - Real.cos θ ≤ 2 := by linarith [Real.neg_one_le_cos θ]
      have harg_le1 : 1 - 2 * (s / (2 * (m : ℝ))) * (1 - Real.cos θ) ≤ 1 := by
        linarith [show 0 ≤ 2 * (s / (2 * (m : ℝ))) * (1 - Real.cos θ) by positivity]
      have harg_nn : 0 ≤ 1 - 2 * (s / (2 * (m : ℝ))) * (1 - Real.cos θ) := by
        rw [show 2 * (s / (2 * (m : ℝ))) * (1 - Real.cos θ) =
          (s / (m : ℝ)) * (1 - Real.cos θ) by field_simp [hm_pos.ne']]
        have : s / (m : ℝ) ≤ 1 / 3 := by
          rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 3)]; linarith
        nlinarith
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans <| by
        rw [abs_of_nonneg (pow_nonneg harg_nn m)]; exact pow_le_one₀ harg_nn harg_le1
    · refine ae_of_all _ fun θ ↦ ((Real.tendsto_one_add_div_pow_exp
        (-s * (1 - Real.cos θ))).mul_const (Real.cos ((k : ℝ) * θ))).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      congr 2; field_simp [(Nat.cast_pos.mpr hm).ne']; ring
  refine le_of_tendsto_of_tendsto (htend b) (htend a) ?_
  filter_upwards [eventually_ge_atTop (max M 1)] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right M 1).trans hm))
  have h3s : 3 * s ≤ (m : ℝ) := hM.trans (Nat.cast_le.mpr ((le_max_left M 1).trans hm))
  have hp3 : s / (2 * (m : ℝ)) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]; linarith
  have hstep := (lazyStep_iterate_preserves (p := s / (2 * (m : ℝ))) (by positivity) hp3 m).2 hab
  dsimp only at hstep; rw [lazyStep_iterate_eq_fourier, lazyStep_iterate_eq_fourier] at hstep
  simpa only [Int.cast_natCast] using hstep

/-- Exact $\ell^1(\mathbb{Z})$ total variation of `contSrw1D` for `0 ≤ s`. -/
theorem tsum_abs_contSrw1D_sub_succ {s : ℝ} (hs : 0 ≤ s) :
    (∑' k : ℤ,
      |TauCeti.Probability.contSrw1D s (k + 1) - TauCeti.Probability.contSrw1D s k|) =
      2 * TauCeti.Probability.contSrw1D s 0 := by
  let q : ℤ → ℝ := TauCeti.Probability.contSrw1D s
  have hanti : Antitone fun n : ℕ ↦ q (n : ℤ) := contSrw1D_antitone_nat hs
  have hpos_term (n : ℕ) : |q ((n : ℤ) + 1) - q (n : ℤ)| =
      q (n : ℤ) - q ((n + 1 : ℕ) : ℤ) := by
    have hle : q ((n + 1 : ℕ) : ℤ) ≤ q (n : ℤ) := hanti (Nat.le_succ n)
    rw [Nat.cast_add, Nat.cast_one] at hle ⊢
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  have hneg_term (n : ℕ) : |q (Int.negSucc n + 1) - q (Int.negSucc n)| =
      q (n : ℤ) - q ((n + 1 : ℕ) : ℤ) := by
    rw [show Int.negSucc n + 1 = -(n : ℤ) by omega,
      show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega]
    dsimp only [q]
    rw [TauCeti.Probability.contSrw1D_neg_int, TauCeti.Probability.contSrw1D_neg_int]
    exact abs_of_nonneg (sub_nonneg.mpr (hanti (Nat.le_succ n)))
  have hzero_lim : Tendsto (fun n : ℕ ↦ q (n : ℤ)) atTop (𝓝 0) :=
    (((summable_discreteHeatKernel 1 s).congr fun k ↦ by
      rw [discreteHeatKernel_eq_contSrw1D zero_lt_one hs k, one_mul]).comp_injective
      Nat.cast_injective).tendsto_atTop_zero
  have htel : HasSum (fun n : ℕ ↦ q (n : ℤ) - q ((n + 1 : ℕ) : ℤ)) (q 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ sub_nonneg.mpr (hanti (Nat.le_succ n)))]
    have hpart (N : ℕ) : ∑ n ∈ Finset.range N, (q (n : ℤ) - q ((n + 1 : ℕ) : ℤ)) =
        q 0 - q (N : ℤ) := by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; ring
    simp_rw [hpart]; simpa using tendsto_const_nhds.sub hzero_lim
  have hrec : (fun k : ℤ ↦ |q (k + 1) - q k|) =
      Int.rec (fun n : ℕ ↦ |q ((n : ℤ) + 1) - q (n : ℤ)|)
        (fun n : ℕ ↦ |q (Int.negSucc n + 1) - q (Int.negSucc n)|) := by
    ext (n | n) <;> rfl
  change (∑' k : ℤ, |q (k + 1) - q k|) = 2 * q 0
  rw [hrec, tsum_int_rec (htel.summable.congr fun n ↦ (hpos_term n).symm)
    (htel.summable.congr fun n ↦ (hneg_term n).symm)]
  simp_rw [hpos_term, hneg_term, htel.tsum_eq]; ring

/-- Nash-type $\ell^1(\mathbb{Z})$ discrete gradient decay bound for `discreteHeatKernel`. -/
theorem tsum_abs_discreteHeatKernel_sub_succ_le {α τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) :
    (∑' k : ℤ, |discreteHeatKernel α τ (k + 1) - discreteHeatKernel α τ k|) ≤
      4 / Real.sqrt (1 + α * τ) := by
  have heq : (∑' k : ℤ, |discreteHeatKernel α τ (k + 1) - discreteHeatKernel α τ k|) =
      2 * discreteHeatKernel α τ 0 := by
    simp_rw [discreteHeatKernel_eq_contSrw1D hα hτ]
    exact tsum_abs_contSrw1D_sub_succ (mul_nonneg hα.le hτ)
  have hnash := discreteHeatKernel_le_nash hα hτ 0
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow] at hnash
  rw [heq, div_eq_mul_inv]; linarith

/-! ### 2. Discrete Torus Laplacian, Periodized Heat Kernel, Semigroup, and Forward Heat ODE -/

/-- Nearest-neighbor discrete Laplacian on `Fin d → ZMod N`, backed canonically by
`ProbabilityTheory.discreteTorusSrwLaplacian`. -/
@[expose] def discreteTorusLaplacian {d N : ℕ} (u : (Fin d → ZMod N) → ℝ)
    (i : Fin d → ZMod N) : ℝ :=
  ProbabilityTheory.discreteTorusSrwLaplacian u i

/-- Definitional bridge between `discreteTorusLaplacian` and
`ProbabilityTheory.discreteTorusSrwLaplacian`. -/
theorem discreteTorusLaplacian_eq_discreteTorusSrwLaplacian {d N : ℕ}
    (u : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N) :
    discreteTorusLaplacian u i = ProbabilityTheory.discreteTorusSrwLaplacian u i := rfl

/-- Definitional expansion of `discreteTorusLaplacian`. -/
theorem discreteTorusLaplacian_def {d N : ℕ} (u : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N) :
    discreteTorusLaplacian u i =
      ∑ k : Fin d, (u (i + Pi.single k 1) + u (i - Pi.single k 1) - 2 * u i) := by rfl

@[simp, grind =] theorem discreteTorusLaplacian_zero {d N : ℕ} (i : Fin d → ZMod N) :
    discreteTorusLaplacian (0 : (Fin d → ZMod N) → ℝ) i = 0 :=
  ProbabilityTheory.discreteTorusSrwLaplacian_zero i

@[simp, grind =] theorem discreteTorusLaplacian_add {d N : ℕ} (u v : (Fin d → ZMod N) → ℝ)
    (i : Fin d → ZMod N) :
    discreteTorusLaplacian (u + v) i =
      discreteTorusLaplacian u i + discreteTorusLaplacian v i :=
  ProbabilityTheory.discreteTorusSrwLaplacian_add u v i

@[simp, grind =] theorem discreteTorusLaplacian_smul {d N : ℕ} (c : ℝ)
    (u : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N) :
    discreteTorusLaplacian (c • u) i = c * discreteTorusLaplacian u i :=
  ProbabilityTheory.discreteTorusSrwLaplacian_smul c u i

/-- Self-adjointness of `discreteTorusLaplacian` on `Fin d → ZMod N`. -/
theorem sum_mul_discreteTorusLaplacian {d N : ℕ} [NeZero N] (u v : (Fin d → ZMod N) → ℝ) :
    (∑ i : Fin d → ZMod N, u i * discreteTorusLaplacian v i) =
      ∑ i : Fin d → ZMod N, discreteTorusLaplacian u i * v i :=
  ProbabilityTheory.sum_mul_discreteTorusSrwLaplacian u v

/-- Periodized one-dimensional discrete heat kernel on `ZMod N`, backed canonically by
`ProbabilityTheory.discreteTorusSrwKernel1D N (α / 2) τ` for `N ≠ 0`, `0 < α`, and `0 ≤ τ`. -/
@[expose] def discreteCircleHeatKernel (N : ℕ) (α τ : ℝ) (i j : ZMod N) : ℝ :=
  if h : N ≠ 0 ∧ 0 < α ∧ 0 ≤ τ then
    let : NeZero N := ⟨h.1⟩
    ProbabilityTheory.discreteTorusSrwKernel1D N (α / 2) τ i j
  else 0

/-- Bridge between `discreteCircleHeatKernel` and `ProbabilityTheory.discreteTorusSrwKernel1D`
for `[NeZero N]`, `0 < α`, and `0 ≤ τ`. -/
theorem discreteCircleHeatKernel_eq_discreteTorusSrwKernel1D {N : ℕ} [NeZero N] {α τ : ℝ}
    (hα : 0 < α) (hτ : 0 ≤ τ) (i j : ZMod N) :
    discreteCircleHeatKernel N α τ i j =
      ProbabilityTheory.discreteTorusSrwKernel1D N (α / 2) τ i j := by
  dsimp only [discreteCircleHeatKernel]
  split_ifs with h
  · rfl
  · exact absurd ⟨NeZero.ne N, hα, hτ⟩ h

private lemma shift_mul_injective (N : ℕ) [NeZero N] (a : ℤ) :
    Function.Injective fun z : ℤ ↦ a + (N : ℤ) * z := fun _ _ h ↦
  mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)) (add_left_cancel h)

private lemma summable_discreteHeatKernel_shift_mul (N : ℕ) [NeZero N] (α τ : ℝ) (a : ℤ) :
    Summable fun z : ℤ ↦ discreteHeatKernel α τ (a + (N : ℤ) * z) :=
  (summable_discreteHeatKernel α τ).comp_injective (shift_mul_injective N a)

private lemma tsum_periodize_congr (N : ℕ) (f : ℤ → ℝ) {a b : ℤ}
    (hab : (a : ZMod N) = (b : ZMod N)) :
    (∑' z : ℤ, f (a + (N : ℤ) * z)) = ∑' z : ℤ, f (b + (N : ℤ) * z) := by
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub b a N).mp hab.symm
  rw [← (Equiv.subRight q).tsum_eq fun z : ℤ ↦ f (a + (N : ℤ) * z)]
  exact tsum_congr fun z ↦
    congrArg f (by change a + (N : ℤ) * (z - q) = b + (N : ℤ) * z; linarith)

private lemma discreteHeatKernel_mul_time (α : ℝ) {c : ℝ} (hc : 0 < c) (τ : ℝ) (k : ℤ) :
    discreteHeatKernel α (c * τ) k = discreteHeatKernel (c * α) τ k := by
  rw [discreteHeatKernel_def, discreteHeatKernel_def]
  have hcond : (0 < α ∧ 0 ≤ c * τ) ↔ (0 < c * α ∧ 0 ≤ τ) :=
    and_congr (mul_pos_iff_of_pos_left hc).symm (mul_nonneg_iff_of_pos_left hc)
  by_cases h : 0 < α ∧ 0 ≤ c * τ
  · simp only [h, hcond.mp h, discreteHeatFourier_def]
    congr 2
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      rw [show -α * (c * τ) * (1 - Real.cos θ) = -(c * α) * τ * (1 - Real.cos θ) by ring]
  · simp only [h, mt hcond.mpr h, ↓reduceIte]

private def circleLiftEquiv (N : ℕ) [NeZero N] (i : ZMod N) : ZMod N × ℤ ≃ ℤ where
  toFun p := (i.val : ℤ) - (p.1.val : ℤ) + (N : ℤ) * p.2
  invFun k := (i - (k : ZMod N), (k - (i.val : ℤ) + ((i - (k : ZMod N)).val : ℤ)) / (N : ℤ))
  left_inv := fun ⟨j, z⟩ ↦ by
    dsimp only
    have hmod : i - (((i.val : ℤ) - (j.val : ℤ) + (N : ℤ) * z : ℤ) : ZMod N) = j := by simp
    refine Prod.ext hmod ?_
    rw [hmod, show (i.val : ℤ) - (j.val : ℤ) + (N : ℤ) * z - (i.val : ℤ) + (j.val : ℤ) =
      (N : ℤ) * z by ring, Int.mul_ediv_cancel_left z (Nat.cast_ne_zero.mpr (NeZero.ne N))]
  right_inv k := by
    dsimp only; set j : ZMod N := i - (k : ZMod N)
    have hc : ((k + (j.val : ℤ) : ℤ) : ZMod N) = ((i.val : ℤ) : ZMod N) := by simp [j]
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (i.val : ℤ) (k + (j.val : ℤ)) N).mp hc.symm
    have hdiv : (N : ℤ) ∣ (k - (i.val : ℤ) + (j.val : ℤ)) := by
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hd
    linarith [Int.mul_ediv_cancel' hdiv]

@[simp] private lemma circleLiftEquiv_apply (N : ℕ) [NeZero N] (i j : ZMod N) (z : ℤ) :
    circleLiftEquiv N i (j, z) = (i.val : ℤ) - (j.val : ℤ) + (N : ℤ) * z := rfl

private lemma summable_exp_neg_abs_int : Summable fun x : ℤ ↦ Real.exp (-|(x : ℝ)|) := by
  have hpos : Summable fun n : ℕ ↦ (Real.exp (-1)) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  have heq : (fun x : ℤ ↦ Real.exp (-|(x : ℝ)|)) =
      Int.rec (fun n : ℕ ↦ (Real.exp (-1)) ^ n)
        (fun n : ℕ ↦ Real.exp (-1) * (Real.exp (-1)) ^ n) := by
    ext (n | n)
    · change Real.exp (-|((n : ℤ) : ℝ)|) = (Real.exp (-1)) ^ n
      rw [Int.cast_natCast, abs_of_nonneg
          (Nat.cast_nonneg _), ← Real.exp_natCast_mul]; congr 1; ring
    · change Real.exp (-|((Int.negSucc n) : ℝ)|) = Real.exp (-1) * (Real.exp (-1)) ^ n
      rw [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, abs_neg, abs_of_nonneg (by positivity),
        ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
  rw [heq]; exact Summable.int_rec hpos (hpos.mul_left _)

private lemma abs_discreteHeatFourier_le_on_Ioo (α τ : ℝ) {s : ℝ}
    (hs : s ∈ Ioo (τ - 1) (τ + 1)) (x : ℤ) :
    |discreteHeatFourier α s x| ≤
      Real.exp ((|α| * (|τ| + 1) + 1) + (|α| * (|τ| + 1) + 1) * Real.exp 1) *
        Real.exp (-|(x : ℝ)|) := by
  set R : ℝ := |α| * (|τ| + 1) + 1
  have hR_pos : 0 < R := by positivity
  have hs_abs : |s| ≤ |τ| + 1 :=
    abs_le.mpr ⟨by linarith [hs.1, neg_abs_le τ], by linarith [hs.2, le_abs_self τ]⟩
  have hαs_le : |α * s| ≤ R := by
    rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left hs_abs (abs_nonneg α)]
  have hterm_le (n : ℕ) :
      ‖((α * s) ^ n / (n.factorial : ℝ)) * ssrwProb n x‖ ≤
        ((R * Real.exp 1) ^ n / (n.factorial : ℝ)) * Real.exp (-|(x : ℝ)|) := by
    rw [Real.norm_eq_abs]
    by_cases hnx : n < x.natAbs
    · rw [ssrwProb_eq_zero_of_natAbs_gt hnx, mul_zero, abs_zero]; positivity
    · push Not at hnx
      have hcast : |(x : ℝ)| ≤ (n : ℝ) := by
        cases x with
        | ofNat m => rw [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.abs_cast]; exact_mod_cast hnx
        | negSucc m =>
          rw [Int.cast_negSucc, show (-(m + 1 : ℕ) : ℝ) = -((m + 1 : ℕ) : ℝ) from rfl,
            abs_neg, Nat.abs_cast]; exact_mod_cast hnx
      have hexp1 : 1 ≤ (Real.exp 1) ^ n * Real.exp (-|(x : ℝ)|) := by
        rw [← Real.exp_natCast_mul, mul_one, ← Real.exp_add]; exact Real.one_le_exp (by linarith)
      have hprob_nn := ssrwProb_nonneg n x
      have hprob_le : ssrwProb n x ≤ 1 := by
        rw [← tsum_ssrwProb n]
        exact (summable_ssrwProb n).le_tsum x fun y _ ↦ ssrwProb_nonneg n y
      rw [abs_mul, abs_div, abs_pow, Nat.abs_cast n.factorial, abs_of_nonneg hprob_nn]
      exact ((mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hαs_le n)
          (Nat.cast_nonneg _)) hprob_le hprob_nn (by positivity)).trans
        (mul_le_mul_of_nonneg_left hexp1 (by positivity))).trans_eq (by rw [mul_pow]; ring)
  have hexp_sum : HasSum (fun n : ℕ ↦ ((R * Real.exp 1) ^ n / (n.factorial : ℝ)) *
      Real.exp (-|(x : ℝ)|)) (Real.exp (R * Real.exp 1) * Real.exp (-|(x : ℝ)|)) :=
    (by simpa [Real.exp_eq_exp_ℝ] using
      NormedSpace.expSeries_div_hasSum_exp (R * Real.exp 1) : HasSum _ _).mul_right _
  rw [discreteHeatFourier_eq_poisson_tsum, abs_mul, abs_of_pos (Real.exp_pos _)]
  have htsum_le : |∑' n : ℕ, ((α * s) ^ n / (n.factorial : ℝ)) * ssrwProb n x| ≤
      Real.exp (R * Real.exp 1) * Real.exp (-|(x : ℝ)|) := by
    rw [← Real.norm_eq_abs]; exact tsum_of_norm_bounded hexp_sum hterm_le
  have hexp_le : Real.exp (-α * s) ≤ Real.exp R :=
    Real.exp_le_exp.mpr (by linarith [neg_le_abs (α * s)])
  exact (mul_le_mul hexp_le htsum_le (abs_nonneg _) (Real.exp_pos _).le).trans_eq
    (by rw [← mul_assoc, ← Real.exp_add])

private lemma summable_discreteHeatFourier_shift_mul (N : ℕ) [NeZero N] (α s : ℝ) (a : ℤ) :
    Summable fun z : ℤ ↦ discreteHeatFourier α s (a + (N : ℤ) * z) :=
  Summable.of_norm_bounded
    ((summable_exp_neg_abs_int.comp_injective (shift_mul_injective N a)).mul_left _) fun _ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_discreteHeatFourier_le_on_Ioo α s ⟨by linarith, by linarith⟩ _

private lemma hasDerivAt_discreteCircleHeatKernel_fourier (N : ℕ) [NeZero N] (α τ : ℝ)
    (i j : ZMod N) :
    HasDerivAt
      (fun s ↦ ∑' z : ℤ, discreteHeatFourier α s ((i.val : ℤ) - (j.val : ℤ) + (N : ℤ) * z))
      ((α / 2) *
        ((∑' z : ℤ, discreteHeatFourier α τ (((i + 1).val : ℤ) - (j.val : ℤ) + (N : ℤ) * z)) +
         (∑' z : ℤ, discreteHeatFourier α τ (((i - 1).val : ℤ) - (j.val : ℤ) + (N : ℤ) * z)) -
         2 * ∑' z : ℤ, discreteHeatFourier α τ ((i.val : ℤ) - (j.val : ℤ) + (N : ℤ) * z)))
      τ := by
  let a : ℤ := (i.val : ℤ) - (j.val : ℤ)
  set C : ℝ := Real.exp ((|α| * (|τ| + 1) + 1) + (|α| * (|τ| + 1) + 1) * Real.exp 1)
  have hC_pos : 0 < C := Real.exp_pos _
  let u : ℤ → ℝ := fun z ↦ 2 * |α| * Real.exp 1 * C * Real.exp (-|((a + (N : ℤ) * z : ℤ) : ℝ)|)
  have hu_sum : Summable u :=
    (summable_exp_neg_abs_int.comp_injective (shift_mul_injective N a)).mul_left _
  have hderiv_bound (z : ℤ) (s : ℝ) (hs : s ∈ Ioo (τ - 1) (τ + 1)) :
      ‖(α / 2) * discreteLaplacian (discreteHeatFourier α s) (a + (N : ℤ) * z)‖ ≤ u z := by
    set x : ℤ := a + (N : ℤ) * z
    have hb_sh (δ : ℤ) (hδ : |(δ : ℝ)| ≤ 1) :
        |discreteHeatFourier α s (x + δ)| ≤ C * Real.exp 1 * Real.exp (-|(x : ℝ)|) := by
      have htri := abs_add_le ((x : ℝ) + (δ : ℝ)) (-(δ : ℝ))
      rw [add_neg_cancel_right, abs_neg] at htri
      have hexp : Real.exp (-|((x + δ : ℤ) : ℝ)|) ≤ Real.exp 1 * Real.exp (-|(x : ℝ)|) := by
        rw [← Real.exp_add, Int.cast_add]; exact Real.exp_le_exp.mpr (by linarith)
      exact (abs_discreteHeatFourier_le_on_Ioo α τ hs (x + δ)).trans (by nlinarith)
    have hb0 := hb_sh 0 (by simp); have hb1 := hb_sh 1 (by simp); have hb2 := hb_sh (-1) (by simp)
    rw [add_zero] at hb0; rw [← sub_eq_add_neg] at hb2
    have hlap : |discreteLaplacian (discreteHeatFourier α s) x| ≤
        4 * Real.exp 1 * C * Real.exp (-|(x : ℝ)|) := by
      linarith [abs_discreteLaplacian_le (discreteHeatFourier α s) x]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    change (|α| / 2) * |discreteLaplacian (discreteHeatFourier α s) x| ≤ _
    nlinarith [abs_nonneg α]
  have hτ_mem : τ ∈ Ioo (τ - 1) (τ + 1) := ⟨by linarith, by linarith⟩
  refine (hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
    (fun z s _ ↦ hasDerivAt_discreteHeatFourier α s (a + (N : ℤ) * z))
    hderiv_bound hτ_mem (summable_discreteHeatFourier_shift_mul N α τ a) hτ_mem).congr_deriv ?_
  rw [tsum_mul_left]; congr 1
  have hs0 := summable_discreteHeatFourier_shift_mul N α τ a
  have hsp := summable_discreteHeatFourier_shift_mul N α τ (a + 1)
  have hsm := summable_discreteHeatFourier_shift_mul N α τ (a - 1)
  have hlap_eq : (fun z : ℤ ↦ discreteLaplacian (discreteHeatFourier α τ) (a + (N : ℤ) * z)) =
      fun z : ℤ ↦ (discreteHeatFourier α τ (a + 1 + (N : ℤ) * z) +
          discreteHeatFourier α τ (a - 1 + (N : ℤ) * z)) -
        2 * discreteHeatFourier α τ (a + (N : ℤ) * z) := by
    ext z; rw [discreteLaplacian_def]; congr 2 <;> ring_nf
  have hcong_p : (∑' z : ℤ, discreteHeatFourier α τ (a + 1 + (N : ℤ) * z)) =
      ∑' z : ℤ, discreteHeatFourier α τ (((i + 1).val : ℤ) - (j.val : ℤ) + (N : ℤ) * z) :=
    tsum_periodize_congr N (discreteHeatFourier α τ) (by dsimp [a]; simp; ring)
  have hcong_m : (∑' z : ℤ, discreteHeatFourier α τ (a - 1 + (N : ℤ) * z)) =
      ∑' z : ℤ, discreteHeatFourier α τ (((i - 1).val : ℤ) - (j.val : ℤ) + (N : ℤ) * z) :=
    tsum_periodize_congr N (discreteHeatFourier α τ) (by dsimp [a]; simp; ring)
  rw [hlap_eq, (hsp.add hsm).tsum_sub (hs0.mul_left 2), hsp.tsum_add hsm, tsum_mul_left,
    hcong_p, hcong_m]

/-- Definitional expansion of `discreteCircleHeatKernel` as the $N\mathbb{Z}$-periodized lattice
heat kernel. -/
theorem discreteCircleHeatKernel_def (N : ℕ) (α τ : ℝ) (i j : ZMod N) :
    discreteCircleHeatKernel N α τ i j =
      ∑' z : ℤ, discreteHeatKernel α τ ((i.val : ℤ) - (j.val : ℤ) + (N : ℤ) * z) := by
  by_cases h : N ≠ 0 ∧ 0 < α ∧ 0 ≤ τ
  · have : NeZero N := ⟨h.1⟩
    rw [discreteCircleHeatKernel_eq_discreteTorusSrwKernel1D h.2.1 h.2.2]
    let u : ℝ → ZMod N → ℝ := fun s k ↦
      ∑' z : ℤ, discreteHeatFourier α s ((k.val : ℤ) - (j.val : ℤ) + (N : ℤ) * z)
    have hu_deriv : ∀ s k, HasDerivAt (fun r ↦ u r k)
        (ProbabilityTheory.jumpGenerator (ProbabilityTheory.torusStepRate1D N (α / 2))
          (u s) k) s := fun s k ↦ by
      rw [ProbabilityTheory.jumpGenerator_torusStepRate1D]
      exact hasDerivAt_discreteCircleHeatKernel_fourier N α s k j
    have hu0 : u 0 = fun k : ZMod N ↦ if k = j then 1 else 0 := by
      ext k; simp only [u, discreteHeatFourier_zero_time]
      by_cases hkj : k = j
      · subst hkj; simp only [↓reduceIte]
        have heq : (fun z : ℤ ↦
            if (k.val : ℤ) - (k.val : ℤ) + (N : ℤ) * z = 0 then (1 : ℝ) else 0) =
            fun z : ℤ ↦ if z = 0 then (1 : ℝ) else 0 := by ext z; simp [NeZero.ne N]
        rw [heq, tsum_ite_eq]
      · rw [ite_eq_right_iff.mpr fun heq ↦ (hkj heq).elim]
        have hzero (z : ℤ) (h0 : (k.val : ℤ) - (j.val : ℤ) + (N : ℤ) * z = 0) : k = j := by
          have hdvd : (N : ℤ) ∣ (k.val : ℤ) - (j.val : ℤ) := ⟨-z, by linarith⟩
          simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
            ((ZMod.intCast_eq_intCast_iff_dvd_sub (j.val : ℤ) (k.val : ℤ) N).mpr hdvd).symm
        simp_rw [ite_eq_right_iff.mpr fun h0 ↦ (hkj (hzero _ h0)).elim]; exact tsum_zero
    have heq := congrFun (ProbabilityTheory.eq_jumpSemigroup_of_hasDerivAt
      (ProbabilityTheory.torusStepRate1D N (α / 2)) u hu_deriv τ) i
    rw [hu0, ← ProbabilityTheory.heatKernelMatrix_apply_eq_jumpSemigroup,
      ← ProbabilityTheory.discreteTorusSrwKernel1D_def] at heq
    rw [← heq]
    exact (tsum_congr fun z ↦ discreteHeatKernel_eq_discreteHeatFourier h.2.1 h.2.2 _).symm
  · dsimp only [discreteCircleHeatKernel]
    split_ifs
    by_cases hN : N = 0
    · subst hN
      simp only [Nat.cast_zero, zero_mul, add_zero]
      by_cases hc : discreteHeatKernel α τ ((i.val : ℤ) - (j.val : ℤ)) = 0
      · simp [hc]
      · have hpos : 0 < discreteHeatKernel α τ ((i.val : ℤ) - (j.val : ℤ)) :=
          lt_of_le_of_ne (discreteHeatKernel_nonneg α τ _) (Ne.symm hc)
        exact (tsum_eq_zero_of_not_summable fun hs ↦
          @not_finite ℤ _ (Finite.of_summable_const hpos hs)).symm
    · have hnot : ¬ (0 < α ∧ 0 ≤ τ) := fun h2 ↦ h ⟨hN, h2⟩
      simp [discreteHeatKernel_def, hnot]

/-- Re-centering identity for `discreteCircleHeatKernel` along any integer lift of `i - j`. -/
theorem discreteCircleHeatKernel_eq_tsum_of_cast {N : ℕ} [NeZero N] (α τ : ℝ) {i j : ZMod N}
    {a : ℤ} (ha : (a : ZMod N) = i - j) :
    discreteCircleHeatKernel N α τ i j = ∑' z : ℤ, discreteHeatKernel α τ (a + (N : ℤ) * z) := by
  rw [discreteCircleHeatKernel_def]
  exact tsum_periodize_congr N (discreteHeatKernel α τ) (by simp [ha])

/-- Nonnegativity of `discreteCircleHeatKernel`. -/
theorem discreteCircleHeatKernel_nonneg (N : ℕ) (α τ : ℝ) (i j : ZMod N) :
    0 ≤ discreteCircleHeatKernel N α τ i j := by
  dsimp only [discreteCircleHeatKernel]
  split_ifs with h
  · have : NeZero N := ⟨h.1⟩
    exact ProbabilityTheory.discreteTorusSrwKernel1D_nonneg (by linarith [h.2.1]) h.2.2 i j
  · exact le_rfl

/-- Strict positivity of `discreteCircleHeatKernel` for `0 < α` and `0 < τ`. -/
theorem discreteCircleHeatKernel_pos {N : ℕ} [NeZero N] {α τ : ℝ} (hα : 0 < α) (hτ : 0 < τ)
    (i j : ZMod N) : 0 < discreteCircleHeatKernel N α τ i j := by
  rw [discreteCircleHeatKernel_def]
  exact (discreteHeatKernel_pos hα hτ ((i.val : ℤ) - (j.val : ℤ) + (N : ℤ) * 0)).trans_le <|
    (summable_discreteHeatKernel_shift_mul N α τ _).le_tsum 0 fun _ _ ↦
      discreteHeatKernel_nonneg α τ _

/-- Initial Dirac-delta value of `discreteCircleHeatKernel` at `τ = 0` for `0 < α`. -/
@[simp, grind =] theorem discreteCircleHeatKernel_zero {N : ℕ} [NeZero N] {α : ℝ} (hα : 0 < α)
    (i j : ZMod N) : discreteCircleHeatKernel N α 0 i j = if i = j then 1 else 0 := by
  rw [discreteCircleHeatKernel_eq_discreteTorusSrwKernel1D hα le_rfl,
    ProbabilityTheory.discreteTorusSrwKernel1D_zero]

/-- Symmetry of `discreteCircleHeatKernel` in its spatial arguments. -/
theorem discreteCircleHeatKernel_symm (N : ℕ) (α τ : ℝ) (i j : ZMod N) :
    discreteCircleHeatKernel N α τ i j = discreteCircleHeatKernel N α τ j i := by
  dsimp only [discreteCircleHeatKernel]
  split_ifs with h
  · have : NeZero N := ⟨h.1⟩
    exact ProbabilityTheory.discreteTorusSrwKernel1D_symm (α / 2) τ i j
  · rfl

/-- Translation invariance of `discreteCircleHeatKernel`. -/
theorem discreteCircleHeatKernel_add_right (N : ℕ) [NeZero N] (α τ : ℝ) (i j z : ZMod N) :
    discreteCircleHeatKernel N α τ (i + z) (j + z) = discreteCircleHeatKernel N α τ i j := by
  dsimp only [discreteCircleHeatKernel]
  split_ifs with h
  · exact ProbabilityTheory.discreteTorusSrwKernel1D_add_right (α / 2) τ i j z
  · rfl

/-- Time-rate scaling identity
`discreteCircleHeatKernel N α (c * τ) = discreteCircleHeatKernel N (c * α) τ` for `0 < c`. -/
theorem discreteCircleHeatKernel_mul_time (N : ℕ) (α : ℝ) {c : ℝ} (hc : 0 < c) (τ : ℝ)
    (i j : ZMod N) :
    discreteCircleHeatKernel N α (c * τ) i j = discreteCircleHeatKernel N (c * α) τ i j := by
  have hcond : (N ≠ 0 ∧ 0 < α ∧ 0 ≤ c * τ) ↔ (N ≠ 0 ∧ 0 < c * α ∧ 0 ≤ τ) :=
    and_congr Iff.rfl (and_congr (mul_pos_iff_of_pos_left hc).symm
      (mul_nonneg_iff_of_pos_left hc))
  by_cases h : N ≠ 0 ∧ 0 < α ∧ 0 ≤ c * τ
  · have : NeZero N := ⟨h.1⟩
    have h' := hcond.mp h
    rw [discreteCircleHeatKernel_eq_discreteTorusSrwKernel1D h.2.1 h.2.2,
      discreteCircleHeatKernel_eq_discreteTorusSrwKernel1D h'.2.1 h'.2.2,
      ProbabilityTheory.discreteTorusSrwKernel1D_mul_time, mul_div_assoc']
  · have h' := mt hcond.mpr h
    simp [discreteCircleHeatKernel, h, h']

/-- Total mass conservation `∑ j : ZMod N, discreteCircleHeatKernel N α τ i j = 1`. -/
theorem sum_discreteCircleHeatKernel_eq_one {N : ℕ} [NeZero N] {α τ : ℝ} (hα : 0 < α)
    (hτ : 0 ≤ τ) (i : ZMod N) : (∑ j : ZMod N, discreteCircleHeatKernel N α τ i j) = 1 := by
  simp_rw [discreteCircleHeatKernel_eq_discreteTorusSrwKernel1D hα hτ]
  exact ProbabilityTheory.sum_discreteTorusSrwKernel1D_row (α / 2) τ i

/-- Chapman–Kolmogorov semigroup identity for `discreteCircleHeatKernel`. -/
theorem discreteCircleHeatKernel_semigroup {N : ℕ} [NeZero N] {α τ₁ τ₂ : ℝ} (hα : 0 < α)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (i j : ZMod N) :
    (∑ k : ZMod N, discreteCircleHeatKernel N α τ₁ i k * discreteCircleHeatKernel N α τ₂ k j) =
      discreteCircleHeatKernel N α (τ₁ + τ₂) i j := by
  simp_rw [discreteCircleHeatKernel_eq_discreteTorusSrwKernel1D hα hτ₁,
    discreteCircleHeatKernel_eq_discreteTorusSrwKernel1D hα hτ₂,
    discreteCircleHeatKernel_eq_discreteTorusSrwKernel1D hα (add_nonneg hτ₁ hτ₂)]
  exact ProbabilityTheory.discreteTorusSrwKernel1D_semigroup (α / 2) τ₁ τ₂ i j

/-- Continuity of `τ ↦ discreteCircleHeatKernel N α τ i j` on `[0, ∞)` for `0 < α`. -/
theorem continuousOn_discreteCircleHeatKernel_Ici {N : ℕ} [NeZero N] {α : ℝ} (hα : 0 < α)
    (i j : ZMod N) : ContinuousOn (fun τ ↦ discreteCircleHeatKernel N α τ i j) (Ici 0) :=
  (ProbabilityTheory.continuous_discreteTorusSrwKernel1D (α / 2) i j).continuousOn.congr
    fun _ hτ ↦ discreteCircleHeatKernel_eq_discreteTorusSrwKernel1D hα hτ i j

/-- Right-hand time derivative of `discreteCircleHeatKernel` on `[0, ∞)`. -/
theorem hasDerivWithinAt_discreteCircleHeatKernel_Ici {N : ℕ} [NeZero N] {α τ : ℝ}
    (hα : 0 < α) (hτ : 0 ≤ τ) (i j : ZMod N) :
    HasDerivWithinAt (fun s ↦ discreteCircleHeatKernel N α s i j)
      ((α / 2) * (discreteCircleHeatKernel N α τ (i + 1) j +
        discreteCircleHeatKernel N α τ (i - 1) j - 2 * discreteCircleHeatKernel N α τ i j))
      (Ici 0) τ := by
  have hf := (ProbabilityTheory.hasDerivAt_discreteTorusSrwKernel1D (α / 2) τ i j).hasDerivWithinAt
    (s := Ici 0)
  rw [← discreteCircleHeatKernel_eq_discreteTorusSrwKernel1D hα hτ (i + 1) j,
    ← discreteCircleHeatKernel_eq_discreteTorusSrwKernel1D hα hτ (i - 1) j,
    ← discreteCircleHeatKernel_eq_discreteTorusSrwKernel1D hα hτ i j] at hf
  exact hf.congr (fun _ hs ↦ discreteCircleHeatKernel_eq_discreteTorusSrwKernel1D hα hs i j)
    (discreteCircleHeatKernel_eq_discreteTorusSrwKernel1D hα hτ i j)

/-- Forward discrete heat ODE for `discreteCircleHeatKernel` on `(0, ∞)`. -/
theorem hasDerivAt_discreteCircleHeatKernel {N : ℕ} [NeZero N] {α τ : ℝ}
    (hα : 0 < α) (hτ : 0 < τ) (i j : ZMod N) :
    HasDerivAt (fun s ↦ discreteCircleHeatKernel N α s i j)
      ((α / 2) * (discreteCircleHeatKernel N α τ (i + 1) j +
        discreteCircleHeatKernel N α τ (i - 1) j - 2 * discreteCircleHeatKernel N α τ i j)) τ :=
  (hasDerivWithinAt_discreteCircleHeatKernel_Ici hα hτ.le i j).hasDerivAt (Ici_mem_nhds hτ)

/-- Nash-type $\ell^1(\mathbb{Z}/N\mathbb{Z})$ gradient bound for `discreteCircleHeatKernel`. -/
theorem sum_abs_discreteCircleHeatKernel_sub_succ_le {N : ℕ} [NeZero N] {α τ : ℝ}
    (hα : 0 < α) (hτ : 0 ≤ τ) (i : ZMod N) :
    (∑ r : ZMod N, |discreteCircleHeatKernel N α τ (i + 1) r -
      discreteCircleHeatKernel N α τ i r|) ≤ 4 / Real.sqrt (1 + α * τ) := by
  let e := circleLiftEquiv N i
  let g : ℤ → ℝ := fun ℓ ↦ |discreteHeatKernel α τ (ℓ + 1) - discreteHeatKernel α τ ℓ|
  have hdom : Summable fun ℓ : ℤ ↦ discreteHeatKernel α τ (ℓ + 1) + discreteHeatKernel α τ ℓ :=
    (((summable_discreteHeatKernel α τ).comp_injective (add_left_injective 1)).congr
      fun _ ↦ rfl).add (summable_discreteHeatKernel α τ)
  have hg_sum : Summable g := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun ℓ ↦ (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg (discreteHeatKernel_nonneg _ _ _),
        abs_of_nonneg (discreteHeatKernel_nonneg _ _ _)])) hdom
  have hprod_sum : Summable fun p : ZMod N × ℤ ↦ g (e p) := e.summable_iff.mpr hg_sum
  have hterm_le (r : ZMod N) :
      |discreteCircleHeatKernel N α τ (i + 1) r - discreteCircleHeatKernel N α τ i r| ≤
        ∑' z : ℤ, g (e (r, z)) := by
    have hshift : discreteCircleHeatKernel N α τ (i + 1) r =
        ∑' z : ℤ, discreteHeatKernel α τ (e (r, z) + 1) := by
      rw [discreteCircleHeatKernel_eq_tsum_of_cast α τ
        (a := (i.val : ℤ) - (r.val : ℤ) + 1) (by simp; ring)]
      exact tsum_congr fun z ↦ by simp [e]; ring_nf
    rw [hshift, discreteCircleHeatKernel_def]
    have hs1 : Summable fun z : ℤ ↦ discreteHeatKernel α τ (e (r, z) + 1) :=
      (summable_discreteHeatKernel_shift_mul N α τ ((i.val : ℤ) - (r.val : ℤ) + 1)).congr
        fun z ↦ congrArg (discreteHeatKernel α τ) (by simp [e]; ring)
    have hs0 := summable_discreteHeatKernel_shift_mul N α τ ((i.val : ℤ) - (r.val : ℤ))
    rw [show (∑' z : ℤ, discreteHeatKernel α τ (e (r, z) + 1)) -
          (∑' z : ℤ, discreteHeatKernel α τ ((i.val : ℤ) - (r.val : ℤ) + (N : ℤ) * z)) =
        ∑' z : ℤ, (discreteHeatKernel α τ (e (r, z) + 1) - discreteHeatKernel α τ (e (r, z))) from
      (hs1.tsum_sub hs0).symm, ← Real.norm_eq_abs]
    exact tsum_of_norm_bounded (hprod_sum.prod_factor r).hasSum fun z ↦ by rw [Real.norm_eq_abs]
  have hsum_eq : (∑ r : ZMod N, ∑' z : ℤ, g (e (r, z))) = ∑' ℓ : ℤ, g ℓ := by
    rw [← tsum_fintype (L := .unconditional _), ← hprod_sum.tsum_prod, e.tsum_eq g]
  exact (Finset.sum_le_sum fun r _ ↦ hterm_le r).trans
    (hsum_eq.trans_le (tsum_abs_discreteHeatKernel_sub_succ_le hα hτ))

/-- Canonical $d$-dimensional continuous-time simple symmetric random walk heat kernel on
`Fin d → ZMod N` with generator `(α / 2) * discreteTorusLaplacian`, backed canonically by
`ProbabilityTheory.discreteTorusSrwKernel d N (α / 2) τ` for `N ≠ 0`, `0 < α`, and `0 ≤ τ`. -/
@[expose] def discreteTorusHeatKernel (d N : ℕ) (α τ : ℝ) (i j : Fin d → ZMod N) : ℝ :=
  if h : N ≠ 0 ∧ 0 < α ∧ 0 ≤ τ then
    let : NeZero N := ⟨h.1⟩
    ProbabilityTheory.discreteTorusSrwKernel d N (α / 2) τ i j
  else if d = 0 then 1 else 0

/-- Bridge between `discreteTorusHeatKernel` and `ProbabilityTheory.discreteTorusSrwKernel` for
`[NeZero N]`, `0 < α`, and `0 ≤ τ`. -/
theorem discreteTorusHeatKernel_eq_discreteTorusSrwKernel {d N : ℕ} [NeZero N] {α τ : ℝ}
    (hα : 0 < α) (hτ : 0 ≤ τ) (i j : Fin d → ZMod N) :
    discreteTorusHeatKernel d N α τ i j =
      ProbabilityTheory.discreteTorusSrwKernel d N (α / 2) τ i j := by
  dsimp only [discreteTorusHeatKernel]
  split_ifs with h
  · rfl
  · exact absurd ⟨NeZero.ne N, hα, hτ⟩ h
  · exact absurd ⟨NeZero.ne N, hα, hτ⟩ h

/-- Bridge between `discreteTorusHeatKernel` and `ProbabilityTheory.heatKernelMatrix (torusSrwRate)`
for `3 ≤ N`, `0 < α`, and `0 ≤ τ`. -/
theorem discreteTorusHeatKernel_eq_heatKernelMatrix_torusSrwRate {d N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {α τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (i j : Fin d → ZMod N) :
    discreteTorusHeatKernel d N α τ i j =
      ProbabilityTheory.heatKernelMatrix (ProbabilityTheory.torusSrwRate d N) (α * τ) i j := by
  rw [discreteTorusHeatKernel_eq_discreteTorusSrwKernel hα hτ,
    ProbabilityTheory.discreteTorusSrwKernel_eq_heatKernelMatrix_torusSrwRate hN]
  ring_nf

/-- Definitional product expansion of `discreteTorusHeatKernel`. -/
theorem discreteTorusHeatKernel_def (d N : ℕ) (α τ : ℝ) (i j : Fin d → ZMod N) :
    discreteTorusHeatKernel d N α τ i j =
      ∏ m : Fin d, discreteCircleHeatKernel N α τ (i m) (j m) := by
  by_cases h : N ≠ 0 ∧ 0 < α ∧ 0 ≤ τ
  · have : NeZero N := ⟨h.1⟩
    rw [discreteTorusHeatKernel_eq_discreteTorusSrwKernel h.2.1 h.2.2,
      ProbabilityTheory.discreteTorusSrwKernel_eq_prod]
    exact Finset.prod_congr rfl fun m _ ↦
      (discreteCircleHeatKernel_eq_discreteTorusSrwKernel1D h.2.1 h.2.2 (i m) (j m)).symm
  · cases d <;> simp [discreteTorusHeatKernel, discreteCircleHeatKernel, h]

/-- Time-rate scaling identity
`discreteTorusHeatKernel d N α (c * τ) = discreteTorusHeatKernel d N (c * α) τ` for `0 < c`. -/
theorem discreteTorusHeatKernel_mul_time (d N : ℕ) (α : ℝ) {c : ℝ} (hc : 0 < c) (τ : ℝ)
    (i j : Fin d → ZMod N) :
    discreteTorusHeatKernel d N α (c * τ) i j = discreteTorusHeatKernel d N (c * α) τ i j := by
  simp_rw [discreteTorusHeatKernel_def, discreteCircleHeatKernel_mul_time N α hc τ]

/-- Nonnegativity of `discreteTorusHeatKernel`. -/
theorem discreteTorusHeatKernel_nonneg (d N : ℕ) (α τ : ℝ) (i j : Fin d → ZMod N) :
    0 ≤ discreteTorusHeatKernel d N α τ i j := by
  rw [discreteTorusHeatKernel_def]
  exact Finset.prod_nonneg fun m _ ↦ discreteCircleHeatKernel_nonneg N α τ (i m) (j m)

/-- Strict positivity of `discreteTorusHeatKernel` for `0 < α` and `0 < τ`. -/
theorem discreteTorusHeatKernel_pos {d N : ℕ} [NeZero N] {α τ : ℝ} (hα : 0 < α) (hτ : 0 < τ)
    (i j : Fin d → ZMod N) : 0 < discreteTorusHeatKernel d N α τ i j := by
  rw [discreteTorusHeatKernel_def]
  exact Finset.prod_pos fun m _ ↦ discreteCircleHeatKernel_pos hα hτ (i m) (j m)

/-- Initial Dirac-delta value of `discreteTorusHeatKernel` at `τ = 0` for `0 < α`. -/
@[simp, grind =] theorem discreteTorusHeatKernel_zero {d N : ℕ} [NeZero N] {α : ℝ} (hα : 0 < α)
    (i j : Fin d → ZMod N) : discreteTorusHeatKernel d N α 0 i j = if i = j then 1 else 0 := by
  rw [discreteTorusHeatKernel_eq_discreteTorusSrwKernel hα le_rfl,
    ProbabilityTheory.discreteTorusSrwKernel_zero]

/-- Spatial symmetry of `discreteTorusHeatKernel`. -/
theorem discreteTorusHeatKernel_symm (d N : ℕ) (α τ : ℝ) (i j : Fin d → ZMod N) :
    discreteTorusHeatKernel d N α τ i j = discreteTorusHeatKernel d N α τ j i := by
  dsimp only [discreteTorusHeatKernel]
  split_ifs with h
  · have : NeZero N := ⟨h.1⟩
    exact ProbabilityTheory.discreteTorusSrwKernel_symm (α / 2) τ i j
  · rfl
  · rfl

/-- Spatial shift invariance of `discreteTorusHeatKernel`. -/
theorem discreteTorusHeatKernel_add_right (d N : ℕ) [NeZero N] (α τ : ℝ)
    (i j z : Fin d → ZMod N) :
    discreteTorusHeatKernel d N α τ (i + z) (j + z) = discreteTorusHeatKernel d N α τ i j := by
  dsimp only [discreteTorusHeatKernel]
  split_ifs with h
  · exact ProbabilityTheory.discreteTorusSrwKernel_add_right (α / 2) τ i j z
  · rfl
  · rfl

/-- Total mass conservation `∑ j, discreteTorusHeatKernel d N α τ i j = 1`. -/
theorem sum_discreteTorusHeatKernel_eq_one {d N : ℕ} [NeZero N] {α τ : ℝ}
    (hα : 0 < α) (hτ : 0 ≤ τ) (i : Fin d → ZMod N) :
    (∑ j : Fin d → ZMod N, discreteTorusHeatKernel d N α τ i j) = 1 := by
  simp_rw [discreteTorusHeatKernel_eq_discreteTorusSrwKernel hα hτ]
  exact ProbabilityTheory.sum_discreteTorusSrwKernel_row (α / 2) τ i

/-- Chapman–Kolmogorov semigroup identity for `discreteTorusHeatKernel`. -/
theorem discreteTorusHeatKernel_semigroup {d N : ℕ} [NeZero N] {α τ₁ τ₂ : ℝ}
    (hα : 0 < α) (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (i j : Fin d → ZMod N) :
    (∑ k : Fin d → ZMod N,
        discreteTorusHeatKernel d N α τ₁ i k * discreteTorusHeatKernel d N α τ₂ k j) =
      discreteTorusHeatKernel d N α (τ₁ + τ₂) i j := by
  simp_rw [discreteTorusHeatKernel_eq_discreteTorusSrwKernel hα hτ₁,
    discreteTorusHeatKernel_eq_discreteTorusSrwKernel hα hτ₂,
    discreteTorusHeatKernel_eq_discreteTorusSrwKernel hα (add_nonneg hτ₁ hτ₂)]
  exact ProbabilityTheory.discreteTorusSrwKernel_semigroup (α / 2) τ₁ τ₂ i j

/-- Continuity of `τ ↦ discreteTorusHeatKernel d N α τ i j` on `[0, ∞)` for `0 < α`. -/
theorem continuousOn_discreteTorusHeatKernel_Ici {d N : ℕ} [NeZero N] {α : ℝ} (hα : 0 < α)
    (i j : Fin d → ZMod N) :
    ContinuousOn (fun τ ↦ discreteTorusHeatKernel d N α τ i j) (Ici 0) :=
  (ProbabilityTheory.continuous_discreteTorusSrwKernel (α / 2) i j).continuousOn.congr
    fun _ hτ ↦ discreteTorusHeatKernel_eq_discreteTorusSrwKernel hα hτ i j

/-- Right-hand time derivative of `discreteTorusHeatKernel` on `[0, ∞)`. -/
theorem hasDerivWithinAt_discreteTorusHeatKernel_Ici {d N : ℕ} [NeZero N] {α τ : ℝ}
    (hα : 0 < α) (hτ : 0 ≤ τ) (i j : Fin d → ZMod N) :
    HasDerivWithinAt (fun s ↦ discreteTorusHeatKernel d N α s i j)
      ((α / 2) *
        discreteTorusLaplacian (fun k ↦ discreteTorusHeatKernel d N α τ k j) i)
      (Ici 0) τ := by
  have hf := (ProbabilityTheory.hasDerivAt_discreteTorusSrwKernel (α / 2) τ i j).hasDerivWithinAt
    (s := Ici 0)
  have heq : (fun k ↦ ProbabilityTheory.discreteTorusSrwKernel d N (α / 2) τ k j) =
      fun k ↦ discreteTorusHeatKernel d N α τ k j :=
    funext fun k ↦ (discreteTorusHeatKernel_eq_discreteTorusSrwKernel hα hτ k j).symm
  rw [heq] at hf
  exact hf.congr (fun _ hs ↦ discreteTorusHeatKernel_eq_discreteTorusSrwKernel hα hs i j)
    (discreteTorusHeatKernel_eq_discreteTorusSrwKernel hα hτ i j)

/-- Forward discrete heat ODE for `discreteTorusHeatKernel` on `(0, ∞)`. -/
theorem hasDerivAt_discreteTorusHeatKernel {d N : ℕ} [NeZero N] {α τ : ℝ}
    (hα : 0 < α) (hτ : 0 < τ) (i j : Fin d → ZMod N) :
    HasDerivAt (fun s ↦ discreteTorusHeatKernel d N α s i j)
      ((α / 2) *
        discreteTorusLaplacian (fun k ↦ discreteTorusHeatKernel d N α τ k j) i) τ :=
  (hasDerivWithinAt_discreteTorusHeatKernel_Ici hα hτ.le i j).hasDerivAt (Ici_mem_nhds hτ)

/-! ### 3. Discrete Duhamel Formulas, Scaling Corollaries, and Exact `ℓ¹` Gradient Bounds -/

/-- Damped discrete Duhamel variation-of-constants formula on `Fin d → ZMod N` for the canonical
generator `(α / 2) * discreteTorusLaplacian`. -/
theorem discreteTorus_damped_duhamel {d N : ℕ} [NeZero N] {α τ : ℝ} (hα : 0 < α)
    (lam : ℝ) {u F : ℝ → (Fin d → ZMod N) → ℝ}
    (hu_cont : ∀ i, ContinuousOn (fun s ↦ u s i) (Icc 0 τ))
    (hF_cont : ∀ i, ContinuousOn (fun s ↦ F s i) (Icc 0 τ))
    (hode : ∀ s ∈ Ioo 0 τ, ∀ i, HasDerivAt (fun r ↦ u r i)
      ((α / 2) * discreteTorusLaplacian (u s) i - lam * u s i + F s i) s)
    {t : ℝ} (ht : t ∈ Icc 0 τ) (i : Fin d → ZMod N) :
    u t i = Real.exp (-lam * t) * (∑ j, discreteTorusHeatKernel d N α t i j * u 0 j) +
      ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) *
        (∑ j, discreteTorusHeatKernel d N α (t - s) i j * F s j) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [discreteTorusHeatKernel_zero hα]
  · let S : ℝ → ℝ := fun s ↦ ∑ j, discreteTorusHeatKernel d N α (t - s) i j * u s j
    let Φ : ℝ → ℝ := fun s ↦ Real.exp (-lam * (t - s)) * S s
    let Φ' : ℝ → ℝ := fun s ↦
      Real.exp (-lam * (t - s)) * ∑ j, discreteTorusHeatKernel d N α (t - s) i j * F s j
    have hK_cont (j : Fin d → ZMod N) :
        ContinuousOn (fun s ↦ discreteTorusHeatKernel d N α (t - s) i j) (Icc 0 t) :=
      (continuousOn_discreteTorusHeatKernel_Ici hα i j).comp
        (continuous_const.sub continuous_id).continuousOn fun _ hs ↦ sub_nonneg.mpr hs.2
    have hexp_cont : ContinuousOn (fun s ↦ Real.exp (-lam * (t - s))) (Icc 0 t) :=
      (by fun_prop : Continuous _).continuousOn
    have hΦ_cont : ContinuousOn Φ (Icc 0 t) :=
      hexp_cont.mul <| continuousOn_finsetSum Finset.univ fun j _ ↦
        (hK_cont j).mul ((hu_cont j).mono (Icc_subset_Icc_right ht.2))
    have hΦ'_cont : ContinuousOn Φ' (Icc 0 t) :=
      hexp_cont.mul <| continuousOn_finsetSum Finset.univ fun j _ ↦
        (hK_cont j).mul ((hF_cont j).mono (Icc_subset_Icc_right ht.2))
    have hΦ_deriv (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt Φ (Φ' s) s := by
      have hts_pos : 0 < t - s := sub_pos.mpr hs.2
      have hsub_d : HasDerivAt (fun r ↦ t - r) (-1) s :=
        ((hasDerivAt_const s t).sub (hasDerivAt_id s)).congr_deriv (by ring)
      have hexp_d : HasDerivAt (fun r ↦ Real.exp (-lam * (t - r)))
          (Real.exp (-lam * (t - s)) * lam) s :=
        ((hsub_d.const_mul (-lam)).exp).congr_deriv (by ring)
      let P : (Fin d → ZMod N) → ℝ := fun k ↦ discreteTorusHeatKernel d N α (t - s) i k
      have hK_d (j : Fin d → ZMod N) :
          HasDerivAt (fun r ↦ discreteTorusHeatKernel d N α (t - r) i j)
            (-((α / 2) * discreteTorusLaplacian P j)) s := by
        have h1 := (hasDerivAt_discreteTorusHeatKernel (d := d) (N := N) hα hts_pos j i).comp
          s hsub_d
        have hsym_P : (fun k ↦ discreteTorusHeatKernel d N α (t - s) k i) = P := by
          ext k; exact discreteTorusHeatKernel_symm d N α (t - s) k i
        rw [hsym_P] at h1
        exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦
          discreteTorusHeatKernel_symm d N α (t - r) i j)).congr_deriv (by ring)
      have hS_d : HasDerivAt S (-lam * S s + ∑ j, P j * F s j) s := by
        refine (HasDerivAt.fun_sum fun j _ ↦
          (hK_d j).mul (hode s ⟨hs.1, hs.2.trans_le ht.2⟩ j)).congr_deriv ?_
        have hexpand : (∑ j : Fin d → ZMod N,
              (-((α / 2) * discreteTorusLaplacian P j) * u s j +
                P j * ((α / 2) * discreteTorusLaplacian (u s) j -
                  lam * u s j + F s j))) =
            -(α / 2) * (∑ j, discreteTorusLaplacian P j * u s j) +
              (α / 2) * (∑ j, P j * discreteTorusLaplacian (u s) j) -
              lam * (∑ j, P j * u s j) + ∑ j, P j * F s j := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hexpand, sum_mul_discreteTorusLaplacian P (u s)]; dsimp [S, P]; ring
      exact (hexp_d.mul hS_d).congr_deriv (by dsimp [Φ', P]; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hΦ_cont hΦ_deriv
      (hΦ'_cont.intervalIntegrable_of_Icc ht.1)
    have hΦt : Φ t = u t i := by simp [Φ, S, discreteTorusHeatKernel_zero hα]
    have hΦ0 : Φ 0 = Real.exp (-lam * t) * ∑ j, discreteTorusHeatKernel d N α t i j * u 0 j := by
      simp [Φ, S]
    linarith

/-- Undamped discrete Duhamel variation-of-constants formula on `Fin d → ZMod N` for the canonical
generator `(α / 2) * discreteTorusLaplacian`. -/
theorem discreteTorus_duhamel {d N : ℕ} [NeZero N] {α τ : ℝ} (hα : 0 < α)
    {u F : ℝ → (Fin d → ZMod N) → ℝ}
    (hu_cont : ∀ i, ContinuousOn (fun s ↦ u s i) (Icc 0 τ))
    (hF_cont : ∀ i, ContinuousOn (fun s ↦ F s i) (Icc 0 τ))
    (hode : ∀ s ∈ Ioo 0 τ, ∀ i, HasDerivAt (fun r ↦ u r i)
      ((α / 2) * discreteTorusLaplacian (u s) i + F s i) s)
    {t : ℝ} (ht : t ∈ Icc 0 τ) (i : Fin d → ZMod N) :
    u t i = (∑ j, discreteTorusHeatKernel d N α t i j * u 0 j) +
      ∫ s in (0 : ℝ)..t, ∑ j, discreteTorusHeatKernel d N α (t - s) i j * F s j := by
  simpa using discreteTorus_damped_duhamel hα 0 hu_cont hF_cont
    (fun s hs j ↦ by simpa using hode s hs j) ht i

/-- Damped discrete Duhamel formula for arbitrary generator rate `κ > 0`, solving
`∂_s u = κ Δ_disc u - λ u + F` via `discreteTorusHeatKernel d N (2 * κ)`. -/
theorem discreteTorus_damped_duhamel_rate {d N : ℕ} [NeZero N] {κ τ : ℝ} (hκ : 0 < κ)
    (lam : ℝ) {u F : ℝ → (Fin d → ZMod N) → ℝ}
    (hu_cont : ∀ i, ContinuousOn (fun s ↦ u s i) (Icc 0 τ))
    (hF_cont : ∀ i, ContinuousOn (fun s ↦ F s i) (Icc 0 τ))
    (hode : ∀ s ∈ Ioo 0 τ, ∀ i, HasDerivAt (fun r ↦ u r i)
      (κ * discreteTorusLaplacian (u s) i - lam * u s i + F s i) s)
    {t : ℝ} (ht : t ∈ Icc 0 τ) (i : Fin d → ZMod N) :
    u t i = Real.exp (-lam * t) * (∑ j, discreteTorusHeatKernel d N (2 * κ) t i j * u 0 j) +
      ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) *
        (∑ j, discreteTorusHeatKernel d N (2 * κ) (t - s) i j * F s j) :=
  discreteTorus_damped_duhamel (show 0 < 2 * κ by positivity) lam hu_cont hF_cont
    (fun s hs j ↦ by simpa [show (2 * κ) / 2 = κ by ring] using hode s hs j) ht i

/-- Undamped discrete Duhamel formula for arbitrary generator rate `κ > 0`. -/
theorem discreteTorus_duhamel_rate {d N : ℕ} [NeZero N] {κ τ : ℝ} (hκ : 0 < κ)
    {u F : ℝ → (Fin d → ZMod N) → ℝ}
    (hu_cont : ∀ i, ContinuousOn (fun s ↦ u s i) (Icc 0 τ))
    (hF_cont : ∀ i, ContinuousOn (fun s ↦ F s i) (Icc 0 τ))
    (hode : ∀ s ∈ Ioo 0 τ, ∀ i, HasDerivAt (fun r ↦ u r i)
      (κ * discreteTorusLaplacian (u s) i + F s i) s)
    {t : ℝ} (ht : t ∈ Icc 0 τ) (i : Fin d → ZMod N) :
    u t i = (∑ j, discreteTorusHeatKernel d N (2 * κ) t i j * u 0 j) +
      ∫ s in (0 : ℝ)..t, ∑ j, discreteTorusHeatKernel d N (2 * κ) (t - s) i j * F s j := by
  simpa using discreteTorus_damped_duhamel_rate hκ 0 hu_cont hF_cont
    (fun s hs j ↦ by simpa using hode s hs j) ht i

/-- Right-hand time derivative for the diffusively rescaled kernel
`t ↦ discreteTorusHeatKernel d N α ((N : ℝ) ^ 2 * t)` on `[0, ∞)`. -/
theorem hasDerivWithinAt_discreteTorusHeatKernel_diffusive_Ici {d N : ℕ} [NeZero N] {α t : ℝ}
    (hα : 0 < α) (ht : 0 ≤ t) (i j : Fin d → ZMod N) :
    HasDerivWithinAt (fun s ↦ discreteTorusHeatKernel d N α ((N : ℝ) ^ 2 * s) i j)
      ((α / 2) * (N : ℝ) ^ 2 *
        discreteTorusLaplacian
          (fun k ↦ discreteTorusHeatKernel d N α ((N : ℝ) ^ 2 * t) k j) i)
      (Ici 0) t := by
  have hinner : HasDerivWithinAt (fun s : ℝ ↦ (N : ℝ) ^ 2 * s) ((N : ℝ) ^ 2 * 1) (Ici 0) t :=
    ((hasDerivAt_id t).const_mul ((N : ℝ) ^ 2)).hasDerivWithinAt
  exact ((hasDerivWithinAt_discreteTorusHeatKernel_Ici (d := d) (N := N) hα
    (mul_nonneg (sq_nonneg _) ht) i j).comp t hinner
    (fun _ (hs : 0 ≤ _) ↦ mul_nonneg (sq_nonneg _) hs)).congr_deriv (by ring)

/-- Forward discrete heat ODE for the diffusively rescaled kernel
`t ↦ discreteTorusHeatKernel d N α ((N : ℝ) ^ 2 * t)` on `(0, ∞)`. -/
theorem hasDerivAt_discreteTorusHeatKernel_diffusive {d N : ℕ} [NeZero N] {α t : ℝ}
    (hα : 0 < α) (ht : 0 < t) (i j : Fin d → ZMod N) :
    HasDerivAt (fun s ↦ discreteTorusHeatKernel d N α ((N : ℝ) ^ 2 * s) i j)
      ((α / 2) * (N : ℝ) ^ 2 *
        discreteTorusLaplacian
          (fun k ↦ discreteTorusHeatKernel d N α ((N : ℝ) ^ 2 * t) k j) i) t :=
  (hasDerivWithinAt_discreteTorusHeatKernel_diffusive_Ici hα ht.le i j).hasDerivAt
    (Ici_mem_nhds ht)

/-- Damped discrete Duhamel formula under diffusive time rescaling `τ = N ^ 2 * t` for generator
rate `κ * N ^ 2` (`κ > 0`). -/
theorem discreteTorus_damped_duhamel_diffusive {d N : ℕ} [NeZero N] {κ τ : ℝ} (hκ : 0 < κ)
    (lam : ℝ) {u F : ℝ → (Fin d → ZMod N) → ℝ}
    (hu_cont : ∀ i, ContinuousOn (fun s ↦ u s i) (Icc 0 τ))
    (hF_cont : ∀ i, ContinuousOn (fun s ↦ F s i) (Icc 0 τ))
    (hode : ∀ s ∈ Ioo 0 τ, ∀ i, HasDerivAt (fun r ↦ u r i)
      (κ * (N : ℝ) ^ 2 * discreteTorusLaplacian (u s) i - lam * u s i + F s i) s)
    {t : ℝ} (ht : t ∈ Icc 0 τ) (i : Fin d → ZMod N) :
    u t i = Real.exp (-lam * t) *
        (∑ j, discreteTorusHeatKernel d N (2 * κ) ((N : ℝ) ^ 2 * t) i j * u 0 j) +
      ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) *
        (∑ j, discreteTorusHeatKernel d N (2 * κ) ((N : ℝ) ^ 2 * (t - s)) i j * F s j) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  have hduh := discreteTorus_damped_duhamel_rate (show 0 < κ * (N : ℝ) ^ 2 by positivity) lam
    hu_cont hF_cont (fun s hs j ↦ by simpa [mul_assoc] using hode s hs j) ht i
  have hmul_ker (r : ℝ) (j : Fin d → ZMod N) :
      discreteTorusHeatKernel d N (2 * (κ * (N : ℝ) ^ 2)) r i j =
        discreteTorusHeatKernel d N (2 * κ) ((N : ℝ) ^ 2 * r) i j := by
    rw [discreteTorusHeatKernel_mul_time d N (2 * κ) hN2_pos r i j]
    congr 1; ring
  simpa only [hmul_ker] using hduh

/-- Undamped discrete Duhamel formula under diffusive time rescaling `τ = N ^ 2 * t` for generator
rate `κ * N ^ 2` (`κ > 0`). -/
theorem discreteTorus_duhamel_diffusive {d N : ℕ} [NeZero N] {κ τ : ℝ} (hκ : 0 < κ)
    {u F : ℝ → (Fin d → ZMod N) → ℝ}
    (hu_cont : ∀ i, ContinuousOn (fun s ↦ u s i) (Icc 0 τ))
    (hF_cont : ∀ i, ContinuousOn (fun s ↦ F s i) (Icc 0 τ))
    (hode : ∀ s ∈ Ioo 0 τ, ∀ i, HasDerivAt (fun r ↦ u r i)
      (κ * (N : ℝ) ^ 2 * discreteTorusLaplacian (u s) i + F s i) s)
    {t : ℝ} (ht : t ∈ Icc 0 τ) (i : Fin d → ZMod N) :
    u t i = (∑ j, discreteTorusHeatKernel d N (2 * κ) ((N : ℝ) ^ 2 * t) i j * u 0 j) +
      ∫ s in (0 : ℝ)..t,
        ∑ j, discreteTorusHeatKernel d N (2 * κ) ((N : ℝ) ^ 2 * (t - s)) i j * F s j := by
  simpa using discreteTorus_damped_duhamel_diffusive hκ 0 hu_cont hF_cont
    (fun s hs j ↦ by simpa using hode s hs j) ht i

/-- Exact $\ell^1$ nearest-neighbor discrete gradient bound on `Fin d → ZMod N`. -/
theorem sum_abs_discreteTorusHeatKernel_sub_step_le {d N : ℕ} [NeZero N] {α τ : ℝ}
    (hα : 0 < α) (hτ : 0 ≤ τ) (k : Fin d) (i : Fin d → ZMod N) :
    (∑ j : Fin d → ZMod N, |discreteTorusHeatKernel d N α τ (i + Pi.single k 1) j -
      discreteTorusHeatKernel d N α τ i j|) ≤ 4 / Real.sqrt (1 + α * τ) := by
  let φ : Fin d → ZMod N → ℝ := fun m r ↦
    if m = k then
      |discreteCircleHeatKernel N α τ (i k + 1) r - discreteCircleHeatKernel N α τ (i k) r|
    else discreteCircleHeatKernel N α τ (i m) r
  have hterm (j : Fin d → ZMod N) :
      |discreteTorusHeatKernel d N α τ (i + Pi.single k 1) j -
          discreteTorusHeatKernel d N α τ i j| = ∏ m : Fin d, φ m (j m) := by
    let P_rest : ℝ := ∏ m ∈ Finset.univ.erase k, discreteCircleHeatKernel N α τ (i m) (j m)
    have he1 : discreteTorusHeatKernel d N α τ (i + Pi.single k 1) j =
        discreteCircleHeatKernel N α τ (i k + 1) (j k) * P_rest := by
      rw [discreteTorusHeatKernel_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      congr 1; · simp
      · exact Finset.prod_congr rfl fun m hm ↦ by
          simp [Pi.add_apply, Pi.single_eq_of_ne (Finset.mem_erase.mp hm).1]
    have he0 : discreteTorusHeatKernel d N α τ i j =
        discreteCircleHeatKernel N α τ (i k) (j k) * P_rest := by
      rw [discreteTorusHeatKernel_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have heφ : (∏ m : Fin d, φ m (j m)) = φ k (j k) * P_rest := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      congr 1; exact Finset.prod_congr rfl fun m hm ↦ by simp [φ, (Finset.mem_erase.mp hm).1]
    have hnn : 0 ≤ P_rest :=
      Finset.prod_nonneg fun _ _ ↦ discreteCircleHeatKernel_nonneg N _ _ _ _
    rw [he1, he0, heφ, ← sub_mul, abs_mul, abs_of_nonneg hnn]; simp [φ]
  simp_rw [hterm]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    Finset.prod_eq_one fun m hm ↦ by
      simp only [φ, ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hm).1 h).elim]
      exact sum_discreteCircleHeatKernel_eq_one hα hτ (i m),
    mul_one]
  simp only [φ, ↓reduceIte]
  exact sum_abs_discreteCircleHeatKernel_sub_succ_le (N := N) hα hτ (i k)

/-- Diffusively rescaled $\ell^1$ nearest-neighbor discrete gradient bound on `Fin d → ZMod N`. -/
theorem sum_abs_discreteTorusHeatKernel_diffusive_sub_step_le {d N : ℕ} [NeZero N] {α t : ℝ}
    (hα : 0 < α) (ht : 0 < t) (k : Fin d) (i : Fin d → ZMod N) :
    (∑ j : Fin d → ZMod N,
      |discreteTorusHeatKernel d N α ((N : ℝ) ^ 2 * t) (i + Pi.single k 1) j -
        discreteTorusHeatKernel d N α ((N : ℝ) ^ 2 * t) i j|) ≤
      4 / ((N : ℝ) * Real.sqrt (α * t)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hsqrt_le : (N : ℝ) * Real.sqrt (α * t) ≤
      Real.sqrt (1 + α * ((N : ℝ) ^ 2 * t)) := by
    have hsq : Real.sqrt ((N : ℝ) ^ 2 * (α * t)) = (N : ℝ) * Real.sqrt (α * t) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN_pos.le]
    rw [← hsq]; exact Real.sqrt_le_sqrt (by linarith)
  exact (sum_abs_discreteTorusHeatKernel_sub_step_le (d := d) (N := N) hα
    (mul_nonneg (sq_nonneg _) ht.le) k i).trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt_le)

end PaperLib.Probability
